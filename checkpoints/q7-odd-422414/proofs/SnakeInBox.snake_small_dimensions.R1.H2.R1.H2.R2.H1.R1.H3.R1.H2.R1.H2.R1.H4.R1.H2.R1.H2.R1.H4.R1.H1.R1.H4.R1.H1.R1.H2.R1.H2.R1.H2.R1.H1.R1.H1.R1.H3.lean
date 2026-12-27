import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128657222615126) (lf 155655) (lf 155655)) (lf 10847144912192706764806) (lf 1630345) (lf 15906611389)) (node (lf 87420906365067) (lf 1450033) (lf 133605361377491) (lf 3424567)) (node (lf 118207768879239) (lf 16443154581) (lf 6375989279) (lf 3309929)) (node (lf 51131384569877) (lf 1548349) (lf 131957302050988) (lf 1245208))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 12175328513094859710474) (lf 3285391)) (node (lf 7674566190327676371080) (lf 132504104607913) (lf 1761367) (lf 3473729)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 1612345298024710182) (lf 3482023)) (node (lf 18144022421519) (lf 12953559221) (lf 132506722107568) (lf 136349911810076))) (node (node (lf 2885902347) (lf 58827831861259) (lf 44535523106831) (lf 3408159)) (node (lf 10403111059) (lf 63225878437907) (lf 118211594469526) (lf 3440975)) (node (lf 1269787) (lf 136901614297269) (lf 16175145191) (lf 3539321)) (node (lf 35736342749213) (lf 35738222010401) (lf 134156727763122) (lf 119858981978166))) (node (node (lf 95117487743115) (lf 15906218155) (lf 62127843418129) (lf 3309863)) (node (lf 47832447000599) (lf 1482805) (lf 121510733439131) (lf 3490139)) (node (lf 120407194837147) (lf 9150449853405433495704) (lf 130307900334251) (lf 105562780467216)) (node (lf 106113677861009) (lf 47834057990151) (lf 13872528070710125199448) (lf 119859653066816)))) (node (node (node (node (lf 1204363) (lf 1785946) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 1908953) (lf 15839494332)) (node (lf 113810124972175) (lf 7583703081) (lf 133055538446547) (lf 3359035)) (node (lf 118208171532423) (lf 31339772796951) (lf 194621209362531) (lf 3441003)) (node (lf 121506840682637) (lf 33539064504349) (lf 62129722499121) (lf 136349643374616))) (node (node (node (lf 7305658333200028598407) (lf 136355146301546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 129207314768011) (lf 3449251)) (node (lf 7674638256168252833928) (lf 1080969475564863656) (lf 47834326425623) (lf 3178821)) (node (lf 101715094462613) (lf 35737953558569) (lf 1044962122311188646) (lf 3424627)) (node (lf 10551960966121102950414) (lf 12685058205) (lf 64329148555315) (lf 113260301500446))) (node (node (lf 10403029131) (lf 129205167022219) (lf 12322848423588720590862) (lf 3522847)) (node (lf 14161436819) (lf 133602945179827) (lf 1549287205854937112) (lf 3277139)) (node (lf 50029859676187) (lf 136901614297241) (lf 16712081641) (lf 3359103)) (node (lf 35736342732825) (lf 11806492703664571351072) (lf 66528306159701) (lf 131953610063926))) (node (node (lf 94568470126730) (lf 12684992653) (lf 132505178595473) (lf 3359023)) (node (lf 30238650327047) (lf 4094107701) (lf 120960977617050) (lf 3318163)) (node (lf 120407060603019) (lf 33539064422427) (lf 129758144512170) (lf 1179664)) (node (lf 160532187676712) (lf 14430101703) (lf 136905641238745) (lf 131954281152576)))) (node (node (node (node (lf 2617368583) (lf 133055537627226) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 1663051) (lf 8658034801)) (node (lf 927820697673220230) (lf 62126769446957) (lf 1089990970954113170) (lf 3506491)) (node (lf 7895918115861830975622) (lf 1396146674501828630) (lf 16242229475) (lf 3178861)) (node (lf 8117288054694580748428) (lf 11658630518499183001628) (lf 13577380161132188794928) (lf 105563585773596))) (node (node (lf 9731907719) (lf 8560118009301034123400) (lf 128657491845258) (lf 3383707)) (node (lf 3422740499) (lf 1466419) (lf 12617996332616565440534) (lf 3342661)) (node (lf 119309428007061) (lf 66524279136281) (lf 66528037642343) (lf 3178869)) (node (lf 10805829775) (lf 1581239) (lf 1666395641519685682) (lf 126454441230366))) (node (node (lf 11476787339) (lf 3288703019) (lf 114363102478534) (lf 3178789)) (node (lf 86321931657363) (lf 133603213631667) (lf 16711884953) (lf 3473751)) (node (lf 32437673615371) (lf 106115288604825) (lf 1925227) (lf 3473791)) (node (lf 88521357631641) (lf 12953559217) (lf 16712114419) (lf 119859250413626))) (node (node (lf 5301739535) (lf 3288686631) (lf 50033618231379) (lf 3506479)) (node (lf 84023517438318590189256710) (lf 12685058227) (lf 1567303803253391388) (lf 3309923)) (node (lf 120409073901723) (lf 1414163272302936090) (lf 62129722712141) (lf 136349106503696)) (node (lf 12081004712) (lf 14430036103) (lf 136905574121656) (lf 1687630)))) (node (node (node (node (lf 10134560903) (lf 1966192) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 50033081278475) (lf 3187075)) (node (lf 79724190736521) (lf 106114751766673) (lf 6241853525) (lf 3309885)) (node (lf 7896026205551422750854) (lf 12416639143) (lf 57731273252903) (lf 3285391)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 132506789224625) (lf 1277980))) (node (node (lf 1138699) (lf 58827831877675) (lf 7315529805) (lf 3277079)) (node (lf 10134659219) (lf 63225475784723) (lf 118211661586583) (lf 3342663)) (node (lf 7969822190145161576596) (lf 66524816023593) (lf 1621357445551800360) (lf 3252619)) (node (lf 720663361889681550) (lf 1499295) (lf 134706483585203) (lf 102266795671606))) (node (node (lf 13624500363) (lf 7315365933) (lf 113813011087502) (lf 3309861)) (node (lf 1237015) (lf 1089973376620331187) (lf 12765570287955625000986) (lf 3359067)) (node (lf 50031738707979) (lf 7084382990303170461848) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 106113677910161) (lf 869298094524989600) (lf 136355885498548) (lf 131953878499386))) (node (node (lf 2080497671) (lf 166029477363750) (lf 50033618214931) (lf 3277107)) (node (lf 118207768879251) (lf 12416622741) (lf 6376087631) (lf 3457383)) (node (lf 8043618172539944263818) (lf 12685107355) (lf 16175177963) (lf 105563317338136)) (node (lf 56628540153895) (lf 127008023044231) (lf 1121530463204868280) (lf 136353267253326))))) (node (node (node (node (node (lf 141838208024582) (lf 131955757547606) (lf 141838208024582) (lf 141838208024582)) (lf 100616656707719) (lf 1777873) (lf 16376496348)) (node (lf 113809185431691) (lf 4362477613) (lf 120410953375891) (lf 3473719)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 1859683) (lf 3342697)) (node (lf 121506840682651) (lf 35738222026805) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 133056342933606) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 129207314800843) (lf 3293443)) (node (lf 7674638247921714299016) (lf 132503030800529) (lf 48934106587207) (lf 3506497)) (node (lf 84628054252200188107210760) (lf 35737953558581) (lf 128108608413863) (lf 3539313)) (node (lf 17044242358287) (lf 106115557073053) (lf 1085497268139327664) (lf 100066161770526))) (node (node (lf 5033385995) (lf 10994736881380184383498) (lf 43435743043599) (lf 3440927)) (node (lf 12013723795) (lf 11289668611578937106450) (lf 1777753) (lf 3457359)) (node (lf 17044376608787) (lf 136902151184567) (lf 132506789404841) (lf 3187075)) (node (lf 18144022437905) (lf 35738221944865) (lf 1099011914909499570) (lf 1490998))) (node (node (lf 95118293049483) (lf 12685025453) (lf 1513254010252525584) (lf 3162411)) (node (lf 30238650327059) (lf 3825639475) (lf 121510733373595) (lf 3539291)) (node (lf 102814874558611) (lf 1531963) (lf 130307900137643) (lf 113259361976336)) (node (lf 864779649745649816) (lf 56630687883271) (lf 13872528070710125199416) (lf 1572928)))) (node (node (node (node (lf 9799024774) (lf 126458467762266) (lf 9799024774) (lf 9799024774)) (lf 100066833784966) (lf 1777801) (lf 134156258083004)) (node (lf 113810124955787) (lf 4362477585) (lf 119861130453138) (lf 3391803)) (node (lf 118209782210711) (lf 31339772698647) (lf 194621209395299) (lf 3457387)) (node (lf 121506572181645) (lf 33539064438813) (lf 62129454063665) (lf 86871887822876))) (node (node (node (lf 1188972292932182022) (lf 136355548954736) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 12416524425) (lf 128657491869899) (lf 3482023)) (node (lf 1204243) (lf 1080961228892078224) (lf 12617996333166656897094) (lf 3195205)) (node (lf 101715631349911) (lf 35737953558553) (lf 127558852591782) (lf 3473779)) (node (lf 10551960965571011592206) (lf 12684992669) (lf 63228563054643) (lf 117658348077086))) (node (node (lf 11476770955) (lf 102266125508746) (lf 12322848423038629232654) (lf 3178785)) (node (lf 7748434236364146507923) (lf 102816485367955) (lf 16711885015) (lf 3342675)) (node (lf 50031738724379) (lf 106115288703129) (lf 136905372803241) (lf 3383707)) (node (lf 35736342732817) (lf 11806492703664571285536) (lf 66528306159669) (lf 136351656640566))) (node (node (lf 1171471) (lf 15906349229) (lf 16174948497) (lf 3408175)) (node (lf 47830836371463) (lf 7852204085) (lf 120960977551514) (lf 3514795)) (node (lf 120409073885339) (lf 32439015923739) (lf 129758144315562) (lf 126453501706256)) (node (lf 1417385) (lf 15503843527) (lf 136905641238713) (lf 133053792796736)))) (node (node (node (node (lf 4764852231) (lf 136354072559706) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 50033081294923) (lf 8658034753)) (node (lf 927828394254614662) (lf 62126769446953) (lf 5973385299) (lf 3522875)) (node (lf 7896026205551489900690) (lf 1396146674501730326) (lf 16242262243) (lf 3244397)) (node (lf 8117414157133615939732) (lf 12953559227) (lf 13577380161131920359472) (lf 113260167282716))) (node (node (lf 10268778631) (lf 1400875) (lf 6241755211) (lf 3211529)) (node (lf 5570224147) (lf 32439284441139) (lf 119311441748167) (lf 3162439)) (node (lf 119309428007049) (lf 35737953542169) (lf 62129454243881) (lf 3277173)) (node (lf 10671579287) (lf 1581215) (lf 1666395090623021106) (lf 128653464518686))) (node (node (lf 13624270987) (lf 4094009387) (lf 936862535504150670) (lf 3195173)) (node (lf 99516339658901) (lf 133602945163411) (lf 1794139) (lf 3490135)) (node (lf 50029859659787) (lf 136902151184553) (lf 59930565173323) (lf 3506559)) (node (lf 88521357631633) (lf 12953526449) (lf 136905641320629) (lf 1523770))) (node (node (lf 2080497675) (lf 3288686607) (lf 63227757764691) (lf 3522863)) (node (lf 84023517546404981246148614) (lf 12148170901) (lf 14832853149) (lf 3342691)) (node (lf 120409073868947) (lf 1414162721943142426) (lf 62129722712109) (lf 85772107743256)) (node (lf 1368103) (lf 127008023109831) (lf 136905573990584) (lf 126457662455886)))) (node (node (node (node (lf 11208302727) (lf 1982578) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 58829174300683) (lf 3195139)) (node (lf 97316511015053) (lf 132504104607917) (lf 7852466261) (lf 3350935)) (node (lf 1253401) (lf 12416639127) (lf 1612345848116297798) (lf 3375473)) (node (lf 1302559) (lf 12685107373) (lf 132506990739664) (lf 126454307012636))) (node (node (lf 1812062219) (lf 3959775243) (lf 7315628109) (lf 3522841)) (node (lf 10403094675) (lf 32439284424723) (lf 118761685926086) (lf 3244363)) (node (lf 7969822186296669536392) (lf 66524816023577) (lf 1621361843598311464) (lf 3375481)) (node (lf 1318945) (lf 105565600006302) (lf 133605898215603) (lf 105565330604086))) (node (node (lf 7453250302387237781643) (lf 11879686315) (lf 1712209) (lf 3326245)) (node (lf 17044108140563) (lf 1089971177462849682) (lf 12765570287955624935450) (lf 3391835)) (node (lf 85231410240267290920763402) (lf 9150449853405433594024) (lf 1630362445917274154) (lf 86871082516496)) (node (lf 88521223381137) (lf 21743960140) (lf 2039929) (lf 136351925076026))) (node (node (lf 43432789794823) (lf 166029477363726) (lf 63227757748243) (lf 3309875)) (node (lf 87421443301511) (lf 16443187381) (lf 6376087583) (lf 3539303)) (node (lf 8043618172539877081226) (lf 12550824107) (lf 132507057873069) (lf 113259898847256)) (node (lf 3691307015) (lf 1712327) (lf 16443613405) (lf 119861129461846))))) (node (node (node (node (node (lf 1138823) (lf 133055269191766) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 1908945) (lf 16376496316)) (node (lf 87420906365063) (lf 7583703085) (lf 133605092909203) (lf 3506487)) (node (lf 118208171532435) (lf 1499191) (lf 63229100089443) (lf 3359083)) (node (lf 86322065875085) (lf 35738222026797) (lf 70926084186217) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 120410416439435) (lf 3326211)) (node (lf 7674638256168252850316) (lf 132504104607889) (lf 48934106587159) (lf 3522881)) (node (lf 88520954929301) (lf 31339772813337) (lf 127558852821190) (lf 3359091)) (node (lf 10551960966121102983190) (lf 12953559213) (lf 1990771) (lf 102265185058846))) (node (node (lf 5033517067) (lf 102815948431499) (lf 12322848423588720623686) (lf 3473695)) (node (lf 14161207443) (lf 11289920813158069854226) (lf 66526426882133) (lf 3490127)) (node (lf 17044376608779) (lf 101717107875993) (lf 16712016103) (lf 3219847)) (node (lf 35736342749209) (lf 35737953509409) (lf 133605831098546) (lf 126456051843126))) (node (node (lf 95118293082253) (lf 11879686285) (lf 16174948559) (lf 3244331)) (node (lf 47830836371475) (lf 4094074931) (lf 120410684874907) (lf 3178845)) (node (lf 120407060603027) (lf 33539064487979) (lf 129207851638955) (lf 117657408552976)) (node (lf 864779649745649808) (lf 1468220762757849094) (lf 13872528070710125068344) (lf 126456722931776)))) (node (node (node (node (lf 1105927) (lf 128657491050586) (lf 1105927) (lf 1105927)) (lf 126456052383911) (lf 1908873) (lf 1056863)) (node (lf 113810124955783) (lf 7583834161) (lf 133055269986450) (lf 3440955)) (node (lf 118209782145159) (lf 30239992635415) (lf 133606435250403) (lf 3506539)) (node (lf 121508719730837) (lf 35738221977629) (lf 13577380161132188991568) (lf 100066027552796))) (node (node (lf 84122371432583) (lf 15637881001) (lf 119860593516682) (lf 3514795)) (node (lf 3422724115) (lf 1080969475564863632) (lf 12617996333166656897046) (lf 3227973)) (node (lf 101715094462601) (lf 66524816023607) (lf 127008761233574) (lf 3506547)) (node (lf 10805829787) (lf 7084401006900703232156) (lf 1666395641519816786) (lf 119857371365406))) (node (node (lf 13624254603) (lf 128654404575370) (lf 114912858300559) (lf 3244321)) (node (lf 1220629) (lf 133603213615283) (lf 14564384921) (lf 3359063)) (node (lf 32437673615379) (lf 136902151184565) (lf 16175145129) (lf 3408255)) (node (lf 35736342700049) (lf 11806492703664302850080) (lf 1675403390463148084) (lf 105565599039546))) (node (node (lf 2080514063) (lf 15906218125) (lf 131955422773392) (lf 3440943)) (node (lf 47832447049751) (lf 7852236853) (lf 120410617757850) (lf 3162467)) (node (lf 120407194820755) (lf 1414163272303001642) (lf 129207784521898) (lf 128652524994576)) (node (lf 1482921) (lf 13893165191) (lf 136905641107641) (lf 136352327729216)))) (node (node (node (node (lf 2617434119) (lf 1884262) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 58829979623499) (lf 8657969217)) (node (lf 1187857) (lf 62126769446929) (lf 6241820755) (lf 3244349)) (node (lf 7896026202252887867526) (lf 1396146124410372118) (lf 1892455) (lf 3309933)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 132507057856689) (lf 117658213859356))) (node (node (lf 92919001391241) (lf 3959791659) (lf 7315497035) (lf 3277077)) (node (lf 3422773267) (lf 63225610018867) (lf 119311441748119) (lf 3211591)) (node (lf 6789122479188201341064) (lf 66524816023605) (lf 66527500754985) (lf 3309941)) (node (lf 10671579279) (lf 1532087) (lf 134706483716307) (lf 131951999451166))) (node (node (lf 11476885643) (lf 4094042157) (lf 114363102478478) (lf 3227941)) (node (lf 98966248267922) (lf 133603213598867) (lf 51133398278219) (lf 3539287)) (node (lf 50031738740763) (lf 136902151184537) (lf 59930564976683) (lf 3539327)) (node (lf 88521357598865) (lf 12953460897) (lf 16443662517) (lf 126456320278586))) (node (node (lf 43432789794827) (lf 3288653839) (lf 63227623530515) (lf 3244337)) (node (lf 87421443301523) (lf 16443154611) (lf 14832844956) (lf 3359079)) (node (lf 120409073868939) (lf 12685107379) (lf 1639370194860736556) (lf 86871619387416)) (node (lf 3691323431) (lf 118211393151111) (lf 1121530463204868280) (lf 128656685744206)))) (node (node (node (node (lf 10134610055) (lf 2031736) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 58829979607051) (lf 3227907)) (node (lf 114910844559497) (lf 132503030833297) (lf 7852499029) (lf 3375425)) (node (lf 31338296188951) (lf 12282290327) (lf 1612345848116297766) (lf 3408241)) (node (lf 18144022454295) (lf 12685107357) (lf 132506990739632) (lf 128653330300956))) (node (node (lf 2885804043) (lf 7181131819) (lf 100344827939109294114947084) (lf 3244315)) (node (lf 12013707411) (lf 63225878470707) (lf 118761685926038) (lf 3342667)) (node (lf 7969822190145161576584) (lf 66524279021593) (lf 1621361844068098088) (lf 3424633)) (node (lf 18144022470681) (lf 1581121) (lf 134156727894226) (lf 113261912113206))) (node (node (lf 42333143965709) (lf 12684992683) (lf 62127843434573) (lf 3162407)) (node (lf 30238650343447) (lf 1089973376486105234) (lf 12765570287405265141786) (lf 3440987)) (node (lf 87421711769747) (lf 9150449853405433594008) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 106113677893785) (lf 1630279) (lf 66528305946681) (lf 113262583201856))) (node (node (lf 5301723143) (lf 166029477330958) (lf 63228026183699) (lf 3359031)) (node (lf 118208171548823) (lf 12685058197) (lf 6376054863) (lf 3178857)) (node (lf 1286173) (lf 12550758555) (lf 15906726061) (lf 117657945423896)) (node (lf 6912663591) (lf 1777863) (lf 16443613373) (lf 1753174))))) (node (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 1712265) (lf 16376365244)) (node (lf 113809185431687) (lf 4362477609) (lf 133605361344659) (lf 3522871)) (node (lf 118209782145171) (lf 31339772796967) (lf 194620672491619) (lf 3391851)) (node (lf 121506572230797) (lf 35738222026781) (lf 62129722695729) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 129206509461643) (lf 3350935)) (node (lf 7674638256168252850312) (lf 864788446778294416) (lf 48934106488855) (lf 3547567)) (node (lf 84122774184073) (lf 66524279136309) (lf 127558852821158) (lf 3391859)) (node (lf 10551960966121102983182) (lf 12953559197) (lf 64329148555347) (lf 105563719991326))) (node (node (lf 9597722763) (lf 129205167038635) (lf 12322848423588720623630) (lf 3490079)) (node (lf 14161240211) (lf 11289920815357093109778) (lf 66526426882073) (lf 3244369)) (node (lf 32437673631771) (lf 136901614297257) (lf 136904835915945) (lf 3416479)) (node (lf 35736342749201) (lf 11806492703664571351088) (lf 2007157) (lf 128655075131446))) (node (node (lf 94567664820362) (lf 15906250925) (lf 14027448465) (lf 3309867)) (node (lf 47832446984211) (lf 7852171315) (lf 120960977617098) (lf 3244381)) (node (lf 102814874558603) (lf 33539064487963) (lf 129758144512202) (lf 119856431841296)) (node (lf 368681) (lf 1468229558850871302) (lf 13872528070709319761976) (lf 128655746220096)))) (node (node (node (node (lf 1543626759) (lf 131956025983066) (lf 1543626759) (lf 1543626759)) (lf 126455112851590) (lf 1044953874766020744) (lf 25636634718)) (node (lf 711647915559436422) (lf 7583703057) (lf 133055538421906) (lf 3473723)) (node (lf 6715326495144419672198) (lf 1396146674501828646) (lf 15705358563) (lf 3539307)) (node (lf 6936696433977169445004) (lf 11658617006051033448476) (lf 13577380161132188991536) (lf 102265050841116))) (node (node (lf 92918464454791) (lf 15637749897) (lf 128656686538890) (lf 3547567)) (node (lf 1812127763) (lf 1080969475564830864) (lf 12617996333166656798742) (lf 3293509)) (node (lf 101715094446217) (lf 66524279136297) (lf 1908841) (lf 3539315)) (node (lf 10805829783) (lf 1581243) (lf 1666395641519816754) (lf 1294366))) (node (node (lf 10403045515) (lf 1417261) (lf 113813078204559) (lf 3293473)) (node (lf 10182981059645553156114) (lf 133602810945683) (lf 136903762043033) (lf 3424599)) (node (lf 50029859659795) (lf 136901614280857) (lf 16712016041) (lf 3441023)) (node (lf 10625473221738958618640) (lf 12953559225) (lf 1675405039931916340) (lf 113262180548666))) (node (node (lf 43432789811215) (lf 8707709976289488486540) (lf 1728595) (lf 3457327)) (node (lf 47832446984199) (lf 12416622771) (lf 1810525) (lf 3260771)) (node (lf 120407194820747) (lf 1414163272303001626) (lf 1941613) (lf 131951059927056)) (node (lf 1482925) (lf 15503909063) (lf 136905574121688) (lf 119860592590926)))) (node (node (node (node (lf 4764917767) (lf 1917034) (lf 4764917767) (lf 4764917767)) (lf 3825606697) (lf 58829979639883) (lf 3162371)) (node (lf 44533509398537) (lf 91882494649641645356941328) (lf 7852433491) (lf 3277117)) (node (lf 7896026205551489900678) (lf 12416639155) (lf 57731273482279) (lf 3342701)) (node (lf 8117414155484147122316) (lf 12685107381) (lf 132507057660081) (lf 119857237147676))) (node (node (lf 10268844169) (lf 7181017131) (lf 6241787981) (lf 3211543)) (node (lf 5570256915) (lf 63225878454323) (lf 119311441649815) (lf 3293511)) (node (lf 7969714099905612644488) (lf 35737953443865) (lf 66528037642281) (lf 3342709)) (node (lf 10671546511) (lf 1532063) (lf 134706483716275) (lf 136350046027806))) (node (node (lf 13624369291) (lf 7315267629) (lf 114363102445710) (lf 3260709)) (node (lf 98966516703378) (lf 837769598330101906) (lf 12765570287955625001034) (lf 3211609)) (node (lf 50031738707987) (lf 136901614182553) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 106113677910169) (lf 106115288670369) (lf 16712114357) (lf 128655343566906))) (node (node (lf 5301723147) (lf 2886000655) (lf 63228026216531) (lf 3162419)) (node (lf 100615582834835) (lf 12685090997) (lf 6376087639) (lf 3424615)) (node (lf 8043618172539944263826) (lf 12685107371) (lf 1639371844329504812) (lf 100065759117336)) (node (lf 6912548903) (lf 127007486173319) (lf 136904768684216) (lf 131955220676686)))) (node (node (node (node (lf 11208351879) (lf 128658296356966) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 12175256455500821782538) (lf 3260675)) (node (lf 6493974569610265067656) (lf 106114751733905) (lf 7852433429) (lf 3440961)) (node (lf 48932092911641) (lf 828762948696850582) (lf 1612345848116068390) (lf 3457393)) (node (lf 18144022454287) (lf 106115557138589) (lf 132506990543024) (lf 131951865233436))) (node (node (lf 5033287691) (lf 7181000715) (lf 1695823) (lf 3359007)) (node (lf 14161191059) (lf 63225610002451) (lf 118761685827734) (lf 3375437)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 136905372803303) (lf 3449251)) (node (lf 18144022470673) (lf 35738222010417) (lf 134156727894194) (lf 117659958689846))) (node (node (lf 86321394720907) (lf 11611234445) (lf 62127843434513) (lf 3211559)) (node (lf 47830836387863) (lf 1089973376620322962) (lf 121510733439179) (lf 3473755)) (node (lf 87421711769739) (lf 9150418326558640242840) (lf 130307900334283) (lf 102264245534736)) (node (lf 106113677893777) (lf 56630687948871) (lf 66527500640313) (lf 117660629778496))) (node (node (lf 5301854223) (lf 166029074677774) (lf 12470512453668838203410) (lf 3408183)) (node (lf 100615582834823) (lf 16443220149) (lf 6376054815) (lf 3211625)) (node (lf 51131384602653) (lf 846779546229620890) (lf 16175177901) (lf 119856968712216)) (node (lf 6912532487) (lf 1908935) (lf 16443482301) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1da2416c4810975 0xa343b0482f851e 0xfec22a4831851e 0x1b413d483388b2) (w 0x20de3a586f4906b 0x1a7431fc74b0c7d 0x20ee39f866c9073 0x14c440e483d8dee)) (q (w 0x1d2c34e483f902a 0x210e0aa81a49083 0x1a92422c051011d 0x18b435146a58c5e) (w 0x1cf2351c647079a 0x211e34f873d8e7e 0x1f4a424c3cd0bc6 0x1434292484b82aa))) (q (q (w 0x19a63a58668909b 0x1f52427c5310bc1 0x183a428c80b02aa 0x1cea318c6310e92) (w 0x1d2c3a448538e96 0x1a263a5868890ab 0x148442bc62b0df1 0x215642a873a90b3)) (q (w 0x139a429c8530cf9 0x7422b485b8846 0x217e201845690bb 0x1d24430c74b0e35) (w 0x2196317864890c7 0x1954433c7390e25 0x1ab2434c1e90aea 0x15d61ed857510ce)))) (q (q (q (w 0xf32433c1fd04f1 0x1d4c307486b851a 0x183c317875490db 0x1c8432246498c92) (w 0xf7422b486f8cde 0x21ce08084be90e3 0x21d63fe84f71011 0x9ba43bc155034d)) (q (w 0x1440418047055e 0x13c275487983e2 0x202427d87ae90f7 0x21fe11e827a90fb) (w 0x71c3b448818f4a 0x177e2ef85929107 0x19da442c2d50015 0x7a416286510e86))) (q (q (w 0x221e196830e8cef 0x222614485370b1d 0x222e1fd8403097d 0xb5a37ac8610de9) (w 0x984302486185de 0x15e42cd488d84ba 0x22461d38194911f 0x17da449c7390d59)) (q (w 0x17442e04895899e 0x22662bc8566912f 0x4da44dc5490bdd 0x1b0a44ec0fd099a) (w 0x1bac36246c38e42 0x1a0244fc6710d8b 0x1d2c36c48a18c52 0x1a2e3a3868a8db3))))) (q (q (q (q (w 0xfcc22848a38c82 0x1d3e3a7860e914b 0x9f4453c62b0cdd 0x22c3f848a98d42) (w 0x13f43fe48ab8016 0x22be1908312915b 0x5de0bc800902ed 0x5be0b6816f0015)) (q (w 0xc4a0bcc74b0cf9 0x5e434e467d90a6 0x1a12459c3131163 0x191c18988b58c5a) (w 0x1b3e39f86ce916f 0x1d2c36648b98c86 0x190a45dc73b0d9b 0x18bc39148bd9142))) (q (q (w 0x22d418a48bf8b26 0x19b413e48c18c8e 0x19bc39087509187 0x231613e866f8c1e) (w 0x201a463c62f0ce5 0x1f7e3ef87bf065a 0x17ca316c62d0c8d 0xcb440e4647899e)) (q (w 0x19e2464c7c30fc6 0x188632b82c70c42 0x196a465c6a907b5 0x13aa313c1e90c4e) (w 0x17442f9465b884a 0x233e27f87ae919b 0x16fa468c68b0cfd 0x14342b448d38ba2)))) (q (q (q (w 0x235e45483ca91ab 0x115a46cc7470db5 0x1bdc28f48db87d2 0x237e2e885ee91bb) (w 0x238630886150fd9 0x2372471c6c30c89 0x14fc3ff46298c52 0x184440e47ff9006)) (q (w 0x1f8c309881c9007 0x1a0641d868091bb 0x63617e818d01ad 0x115c2288053011d) (w 0x239623b880a9077 0x21043a448239046 0x1e6a3a4c60f0796 0x147a420c7d5070e))) (q (q (w 0x1a8c0d448e78a62 0x1bd637a85928d47 0x1eca467c8cf0ff9 0x141440b48e98a0a) (w 0x2022476c81b11d7 0x6a2477c7990292 0x1682478c27d10de 0x1672479c21d0446)) (q (w 0x1e6a47ac59f080a 0x23de3ea87b1028e 0x6a23a9c6eb0ea5 0x200c40c48f98c92) (w 0x100c20485a09007 0x23f6315871e91f7 0x23fe12e826b0ad5 0x115a382c74b0e09)))))) (q (q (q (q (q (w 0x7b41ae490187ee 0x7bc1af435d86c2 0xa2c1e6435f83d6 0xa2c45483cc86c3) (w 0x1cfc39449038c1a 0x27a483c68d120b 0x1c92025c04b00a2 0x7bc1ad47258e96)) (q (w 0x894153474b83d6 0x242e10f820c9213 0x24363e081fd1015 0x19fa487c1fd1205) (w 0x179a488c7270e8e 0x116c22b49138e76 0x245e340827e922b 0x24663f884f91011))) (q (q (w 0x194448dc7430c2d 0x8fc48ec1e90006 0x1d1c393491f846e 0x248e392873a9243) (w 0x24962d789110621 0x1f9a493c23d04fd 0xa494c829065a 0x115a30bc6190c2e)) (q (w 0x214c2f34619804a 0x1d1c33548538626 0xcac19687889257 0x24be11e87da925b) (w 0x1a4a498c17109d1 0xcac3be462f8c5e 0x7f429046938fc6 0x24d631586829267)))) (q (q (q (w 0x24de02a80570ad9 0x232419881d70f01 0x116249cc81d060a 0x14c2b6493b8846) (w 0x108c3f8493d80a2 0xf3249fc8ad10ea 0x14c42f34941865a 0x25162bc85689287)) (q (w 0x1eba315c62b0d41 0x108c350c7f10a02 0x18ac38f494790fa 0x171c1c086068c57) (w 0x2346468830e8e3f 0x1e9a4a4c5790c05 0xaf42d9494b865a 0x22b645687f0929b))) (q (q (w 0x181a4a7c8b10621 0x24ac393495185ea 0x254e2e386068e4f 0x1c2a4aac17309d1) (w 0x256634789578e42 0x256e30482ff0c05 0xc3c37cc9350df1 0xaf41b749358a42)) (q (w 0x257e11e855a92bb 0x25662ad895906e1 0x19fc4b0c7470e0d 0xcc40eb877c92c7) (w 0x115a0ebc3050fbe 0x165c2c047df88ca 0x25962b786088b2f 0x7543b249678702))))) (q (q (q (q (w 0x1ca439f87088ecb 0x25a62d685570e53 0x166a4b5c62f06d9 0x24ac383496d8a82) (w 0x24ae2ae827b0e0f 0x246421f808d1155 0x25c62b7859a92df 0x25ce146828b0edd)) (q (w 0x1fb24a1c60d1285 0xfac22b49758662 0x25e624084ec92ef 0x116237bc73f0ded) (w 0x19f42f1473f87e6 0x8c01384c092f7 0x25fe1f4845092fb 0x9e24c0c3f50981))) (q (q (w 0x260e18986818d02 0xab24c2c23d0f99 0x1f9a156c2af03d6 0xc4a157c7e50a0a) (w 0x262628f89878df2 0xd624c5c5c70bdd 0x10a4276498d85de 0x26464ab855a931f)) (q (w 0x19ca4c9c8a704f5 0x246c3544673917e 0x2472354c3db0006 0x147245fc2b30576) (w 0x1bd629881fd0dea 0x246e03183a3031d 0x16fa37ac60d0de9 0x14bc2f849958a06)))) (q (q (q (w 0x1a063408314932f 0x20643e1828d03fa 0x266e24084bc9333 0x1142439c4cd10e5) (w 0x132c2f7499d8846 0x8b42f9499f8a9e 0xff425e49a18bde 0x22c41e649a38982)) (q (w 0x1b43ae49a58622 0x188631081e8934f 0x26a627f80df0349 0x17923a3c7470c81) (w 0x1d3242ac60f10aa 0x183c26b89ab91b2 0x104c20c86a8935b 0x10141fd852a935f))) (q (q (w 0x26ce28685bc9363 0x13a42738057085d 0xc4445e81a8936b 0x15741b585b2936f) (w 0x26ee150859c9373 0x1b6a4dec53f0b41 0x224c36346db8e8e 0x1aa2231c46307b6)) (q (w 0x1682363c47908e2 0xf342f382810a5e 0x52426d47478676 0x1c8436f4893882e) (w 0x51c0d246df8e16 0x1c861f984c08e17 0x26fe22b801f1075 0x270602b804f08a9))))))) (q (q (q (q (q (q (w 0x1b842d686eb0e59 0x189434d86bc9387 0x1b4a210c0030842 0x150c29346bd916a) (w 0x87410748b5840a 0x183c3a986d2938b 0x192632488428ea7 0xf6a3a6c74d0c1d)) (q (w 0xb409a46b18d62 0x1b4e37586d29087 0xdcc4e3c62f0ea9 0x1a9c34349c98c1e) (w 0x183c18887550d0f 0x273607083311397 0x273e25d80250979 0x274622a802108a1))) (q (q (w 0x27224e9c6870629 0x3b40d249d582aa 0x218e431860e93af 0x17da4ecc5310a35) (w 0x276e2a38527043e 0x27762e982c90b7d 0x17ba356c6ad07b5 0x7c22b49df8a7e)) (q (w 0x278e2e885bc93c3 0x15aa4f2c5d10c05 0xdca4f3c2330822 0x140c28d49e982aa) (w 0x27b60aa84da93d7 0x183a357c6af07b5 0x95c2ba47518ea2 0x1b8637586e08aeb)))) (q (q (q (w 0x183a375c17509d9 0x14bc28d49c7938e 0x27c6076831093df 0xdba4f9c067032d) (w 0x16421649c7938e 0x13624fac5690ace 0x11124d5c60f1356 0xfcc25d49f787be)) (q (w 0x27ee29f859a93f3 0x17ca4fec32b0799 0x25bc43e49ff8686 0x213e308884e92df) (w 0x201a444c6111111 0x24e435041d783ae 0x188e3118002900f 0xa312c6250005))) (q (q (w 0x1874001461b8c36 0xe30f80028c3b 0x7a230fc65103d1 0x19540f446518ca6) (w 0x195632b81e88ca7 0xf6a0f4c65903d1 0x1afc21e43db8d56 0x183e3aa860e887b)) (q (w 0x1bb231dc6a70c75 0x1d0c35946578e86 0x19763a1865c8cb3 0x186a331c7430cc5) (w 0x1d14328461b8e8a 0xf6e3a283da8ca3 0x194a30ec7390c39 0x1ce435646538e72))))) (q (q (q (q (w 0x1aae38c86ee8d4f 0x1952001c7190005 0x1ba432746558e32 0x1ab637486b68c9f) (w 0x1aba311c6e90c45 0x1a6c31246af8dd2 0x1a6e27f89d68c4b 0x1142359c4c50d5d)) (q (w 0x105c4fb46b787ba 0x1ba600d820e8d7f 0x1a72376c3870791 0x188c33d46ef8c62) (w 0x179445d84ac8e33 0x1d0e34383108e73 0x69a3a2c1490d35 0x10c23aac44b11c6))) (q (q (w 0x115c228893980a6 0x181c135858093af 0x28061f086a893ef 0x14aa501c8d90e99) (w 0x3242454a05937e 0x282631286f2940f 0xf32505c0510499 0x211c2f34a0d8dde)) (q (w 0xa042978a0f879a 0x1702508c59f0b36 0x6e2509c2b108de 0xac44ca4a1581b2) (w 0x285e4b08556932b 0x2866436862d0349 0x1ce2360c9050d81 0x1bbc1e4473981c2)))) (q (q (q (w 0x28761ce86069437 0x1ce250fc01f0015 0xf844d747398662 0x140c2e385ac9443) (w 0x289635787009447 0x14e2513c57913e9 0x1b4229cc6510dfe 0x1414255855712ae)) (q (w 0x1bfe23b841707be 0x180a514c17109d5 0x104427349f793ee 0x11bc25e4a2b88de) (w 0xf343158592945b 0x28be17f86088c57 0x135a17fc2ff0bb1 0x2ec06a49c39386))) (q (q (w 0x130205dc199032a 0x14bc2cd4a318042 0x180c17f86089467 0x28d620b84d685ff) (w 0x12f24d6c4171359 0x189c38b4a3781fa 0x12ec062848e9473 0x28f61f78a3b897e)) (q (w 0x28fe1f785410a49 0x12fa520c5030b5d 0xfbc25f4a438206 0xffc1fd859a948b) (w 0x292607e84be948f 0x159a525c2a50b41 0xbac2e64a4d8a1a 0xf622f0c5e10bce)))))) (q (q (q (q (q (w 0xfbc2954a4f874e 0x294e2ea85be94a3 0x15e44da42c98592 0x10dc219844494ab) (w 0x2966131859c94af 0x7c252dc5030a49 0x10ec2ba4a5d873e 0x15d6298858d0b26)) (q (w 0x155a52fc3dd097d 0xf62530c43b0866 0x189c3814a63854a 0x299e1f784ba94cb) (w 0x15044d1831d0a55 0x5a44bc4a6987de 0x5d421484ea94d7 0x29b601a823082eb))) (q (q (w 0x29be29683ff0a4d 0x16f2538ca330a35 0x14344fa4a738bf6 0x29de1fc84be94eb) (w 0x223a53cca470975 0xc4253dc4030812 0x29ec53c4a7d8562 0xb342df4a798af2)) (q (w 0x16d43024a7f8baa 0x2a0e34e83cc9503 0x27d2542c0d10195 0x31c2464a819502) (w 0xf7c2554a8789d6 0x2a2e1fd8a3a9513 0x16c2546c0d91459 0x10442754a8f88de)))) (q (q (q (w 0x31c21784ea9523 0x2a4e4da848d0012 0x4f409f80b901ad 0x215438f83c8952b) (w 0x2a660848a76952f 0x149c29280270415 0xc8426185f29537 0x17dc18c8a9a953b)) (q (w 0x12c254fc52713b6 0x1492550c47b01ca 0xff42924aa38a8a 0x2a1e54384e6954b) (w 0x23fe2be88ff0c11 0x13a2553c3550bed 0x14fc54f4aa982ca 0x2aae1d38608953f))) (q (q (w 0x2ab62eb83410be1 0x175c557c3970c0d 0x2ace03580a29563 0x2ad63a789050b59) (w 0x15f455bc3ab0c11 0x2aee1a385f69573 0x167455ec2250bed 0x2b062bc854b157f)) (q (w 0xa9a561c0350279 0x116c2d04ac584b6 0x2a2623b8a88958f 0x121c2e247538ea6) (w 0x2b2e14e85a29593 0x1812566c26b0c0d 0x3740d24acf8ade 0x174c16685c095a3))))) (q (q (q (q (w 0x2b56032809e95a7 0x2794302839d09e9 0x15fc3024ad78ba2 0x16f450385be95b3) (w 0x1ade20886b6940f 0x149256dc5c70be1 0xff42284add87e6 0x2b86130824a95bf)) (q (w 0x21761fa885d097d 0x1812571c08308b1 0x17ec2f74ae58afa 0x2ba61f48a3a95cf) (w 0x189a575c3db0d69 0x1472576c2910526 0x6a20fcc53503f2 0x104422a4aef81da))) (q (q (w 0x2bce035845495e3 0x2bd6243817309d9 0x12f257bc46512fd 0x8942d04af9890a) (w 0x229449c845695f7 0xbc416b493987e6 0x2bfe208845895fb 0x23d24ddc5431375)) (q (w 0x19e41614b018af2 0x24561ee89149607 0x2aa2582c2410ab9 0x3144fc4aa9890e) (w 0x1492583c3f3097e 0x1b4c3964b098812 0x151c1ab85f68e5b 0x2a8e1f58aa29617)))) (q (q (q (w 0x82a586c38706e1 0xd1c2f84b0f843a 0xfb422b4b118a8e 0x2c5623b84ac9627) (w 0x6e2524c4cd1491 0xfa425d4b1782ba 0x275a58dc4811633 0x17ca58ec3fd14f6)) (q (w 0x3744db4b1f8bae 0x2c8e2ea86069643 0x1c32592c5d50c09 0x18bc1b8470d8d8a) (w 0x2ca61a985f6964f 0x1362595c2670c09 0x23242f14b2d8296 0x2cc6062800a965f))) (q (q (w 0xfd425f4b338046 0x187c3318242966b 0x2ce619d87ca966f 0x12fa59dc50d0ad9) (w 0x2cfe1fa8b3d90be 0x2d060a681510c49 0x2d0e14182870c3d 0x2d160a781530c45)) (q (w 0x2d1e1c183330791 0x2d26141828703d1 0x2bfa587c01f161d 0xfc2104aff80d6) (w 0x13ac06384e69697 0x2d3e1d48606969b 0x29725a8c4010141 0x14c45074b538746)))))))) (q (q (q (q (q (q (q (w 0x10340544a0f851a 0x98c133860896ab 0xb342e985be96af 0x2d6e131859e96b3) (w 0x6440c9826900cd 0x2d761a881f084d3 0x13ec0d34b5f8696 0x133c3c04b618292)) (q (w 0x26725b1c32b1192 0xed43e14b659116 0x29c25b4c1fd16cf 0x21c22b4a7190ae) (w 0x7cc13e4b6b87ea 0x4340054b6d8a56 0x2dbe4678107820e 0x11425b8c6f70a39))) (q (q (w 0x2dd62128b738806 0x233a5bbc5c70be9 0x12ea5bcc6a107d2 0xfa45bdc99d0806) (w 0x74028800a96fb 0x15b45bc8b6508b2 0x2df424184810a22 0x21f435088cf128e)) (q (w 0x2de617a82da96cb 0xb9c35dc6530d75 0x7dc2b88573083e 0x15642ae85ad0b66) (w 0x231c382872504f2 0x16425bec7230e36 0x24441894b7f8ade 0x17dc2e383210b5a)))) (q (q (q (w 0x1c6c5bf49118bde 0x12fa5bfc6690ad6 0x9f25c0c4bb1666 0x7cc33e4b7f96fe) (w 0x207429583310bca 0x17042e384cb0812 0x1f0c26180d90c1a 0x3e43c080c316de)) (q (w 0x2dd442f801d0016 0x1c8443e83f313f2 0x2c222f2c6a1119e 0x27e45bd85e50a26) (w 0x21f435088cf07e6 0x233c5b984ba8bcb 0x7f41894b838d42 0x179c3a08687170b))) (q (q (w 0x130c40a860d0a5e 0x166c40c4741903a 0x1cec2ab89430ade 0x2e14341817912ae) (w 0x205447687410806 0x130c5bd88170bca 0x2074198841101b2 0x2dd45b787c30996)) (q (w 0x2e0c26687810982 0x233c25d887d0d42 0x250e00e800a8e83 0x1d042e2885f0186) (w 0x12ec260850f16ea 0x21f435088cf16f6 0x1be429045e58bca 0x17923a0c3130df3))))) (q (q (q (q (w 0x179635088cf07d2 0x248e42789230b59 0x2dca5bac3b50fa5 0x12cc43e86a109ca) (w 0x13aa5b9c5e5119e 0x9f25bdc87d128e 0x12cc58446738ce6 0x1a825c1c5e5119e)) (q (w 0x196e5b9887d0cb6 0x20743e986f516cd 0x104449584cb047a 0x12cc350840308a2) (w 0x2e0c40a88ed102e 0x21f42f284810a26 0x20bc5b98b7b119e 0xcf450787e28deb))) (q (q (w 0x172c3588627075e 0x1f4c0e189230b92 0x8f411b8781103a 0x104449584cd0996) (w 0x1bd422d846108a2 0x2c0438769105e 0x11bc350860d0cb6 0x12cc261881b0906)) (q (w 0x2e0c40a88ed102e 0x179424087af0a26 0x2dcc5bd88cf10fa 0x12cc350885f00d6) (w 0x155a19ec5e5119e 0xf443f1446192e2 0x171c47d87470c0e 0x1a9439e89050b5a)))) (q (q (q (w 0x11bc306870f0e12 0x132c40e84c31036 0x100c5b587690386 0x1e0424184250016) (w 0x28fc40a88ed099a 0x144c19e88190d42 0x21f42f284810f5e 0x23b42308947119e)) (q (w 0x144c51f8409102a 0x10444a38403102e 0x21f419e88190902 0x206457b85e5119e) (w 0xcf646786a1067a 0x116400e887b0015 0x120c35083e9097e 0xcf443e88cf0bca))) (q (q (w 0x1b4195890e87a3 0x2dbc3e183af0fc6 0x2e044d88815097e 0x119c3b481c3067a) (w 0x109400588730f02 0xf442f283e90906 0x1ebc467887d0d42 0xcc42fb881c88c3)) (q (w 0x1cbc34383110642 0x11843e982bd0b66 0x21cc3c0881b08de 0x1f0c06c84830016) (w 0x23b420284bf16de 0xfa45c089b1102a 0x120419e86a1084a 0x251c467887d0bca)))))) (q (q (q (q (q (w 0x1094005885d07a2 0x120c350833d07a2 0xcf6467887d0bca 0x2dbc2fd85ff10f1) (w 0x12fc2f78343068e 0x20fc2658aad0bee 0x1a8419e83e90a5e 0x1a821a1c819119e)) (q (w 0x179419e84df12fe 0x2dfa1e8c8cf10fa 0x14944d8851303e6 0x1f4a230c40508b6) (w 0x231c11e827d16d2 0x134c21f872316fa 0x2c01c881b08de 0x2d9447688170906))) (q (q (w 0x744228461102a 0x20bc3b4806d1116 0xfa4232881908ce 0xcf426f83d10d42) (w 0x233c43e85e50902 0x244232dc60d0f5e 0x20fc1a187c303fa 0x2d94476865b0b26)) (q (w 0x744228461102a 0x120440d846f0c1a 0xfa4201845b09be 0x20bc44580d9080a) (w 0x1da403684651032 0x233c2f2833d08ce 0x1ebc35083d110fa 0xcf41f484df08b2)))) (q (q (q (w 0x1a8443e88cf0bca 0xd0e19589a4867b 0xb5a1e8c8b30799 0x11862e285bd05ea) (w 0x206c2f2c4810b89 0x1a8615882bd0cb7 0x12042de82f50b89 0x1c8e129891c8deb)) (q (w 0x120437a82d70b89 0xd0e30683428deb 0x1d1e48c816f0679 0x82a1e8c32b07a1) (w 0x88e292852d0446 0xaf4422ca090a15 0x8f411d800f0162 0x9f4189830f0a42))) (q (q (w 0x19a40bc883704f2 0x7f430683cd0d3a 0x14bc2d08818906f 0x21ee11e881690f3) (w 0xf2a43ec3b30679 0x4e2459c3870396 0xcac3c084cf01a2 0x233e3e183211192)) (q (w 0x206c3c084851509 0x240c15882bd039a 0x22cc3cc88cf061e 0x19b433488a10d3a) (w 0xee43e1860d04fa 0x21d408283b70fa6 0x1da414581b500d6 0x1f8c19e89190112))))) (q (q (q (q (w 0x102429548cf90fa 0x20541f98b0711db 0x246446781f303fa 0x21d419e83b90f86) (w 0x24465b187c2919f 0x233c0dc80c71345 0x233e19e8875020a 0x115c4e083f50015)) (q (w 0x25bc19e81b91116 0xfd643a8919119e 0x248e43a83e91231 0x2064495c4690ed1) (w 0x24aa4a3c28d0516 0x164c1e68819039a 0x1c3c4b0871d0d4a 0x14ac281852f0aba))) (q (q (w 0x7cc0fe88150446 0x205c11e89471306 0x116422d8411084e 0x1e04195892308ae) (w 0x36408480fd0016 0x1f4c467896f07ea 0x1f8c1dc83b70f86 0x183448c887510fa)) (q (w 0x26c440a43f5867a 0x21f60f981fd0e3b 0x1f4a467c3b90679 0x21f43e14923876e) (w 0x21ec3e9487d919e 0x205c1f5899c92df 0x140c5374971847a 0x121c40d82bd0b66)))) (q (q (q (w 0x15724bfc3f508de 0x205c29689838a06 0x13b42088423089e 0x19ac4b0892112fe) (w 0xedc3e9897104f6 0x2343b488ab0516 0xfd419e806b0112 0x7f440a81f3087e)) (q (w 0x25dc43e88cf0f86 0x233c3e181fd102a 0x234480497190fa 0x205443e897102de) (w 0x1f0c1fa833d03fa 0xa3443c487d919e 0x215c13c851f0502 0x8f41b8868f114e))) (q (q (w 0x115c21183dd102e 0xe1c0a0887d13a2 0x5c43e981610f32 0x5bc0468901102a) (w 0x205243cc33d07ea 0x143419483dd106e 0x108c2b681e908b2 0xaf440b86231036)) (q (w 0x8d411d82bb0566 0x9e41b78233047a 0xf2c34e86690d12 0x119c3b448378c1a) (w 0x21e44a388370396 0x1e64006808d070e 0x5c40b0816f0fa6 0x1f0c1fa833d0282))))))) (q (q (q (q (q (q (w 0x17da0b8c87d119e 0xcac3c084d1080a 0x1f0c1de83211192 0x1ac50a4837919e) (w 0x19a40bc827d0626 0x2c07d80d490f3 0x113405f83010372 0x13ac0c98607084a)) (q (w 0xe1c3cc84f309d2 0x21e434e83c70702 0xcf43068947106e 0x21f446787c307ea) (w 0xa8c053444d82e2 0x19c2c0808d006e 0x9b400580d503e2 0x108c21280bf0602))) (q (q (w 0x64c0ca86070c12 0x1e6427984e909d6 0x18341e38381070e 0x11340b883f5067a) (w 0x25c6212800a906f 0x6e422a80fb01ea 0x4e24bfc3f5067a 0x22cc3cc80d109a2)) (q (w 0x2340db87691156 0xcac3c0897f0112 0x183441b83211192 0x1f0c21f83bd067a) (w 0x20de2268171119e 0xcac035897f0f01 0x1a74334887904fa 0x233c3e1833d106e)))) (q (q (q (w 0x5c6226817110fa 0x224053840108ad 0x5c4140828b0ed2 0xedc3e9833d089a) (w 0x120c4d14171867a 0x214040800b089b 0x20de19e81b7115a 0x206c23785031299)) (q (w 0x22b44bc84ed0ada 0x844768a7690f3 0x205c43c80530122 0x1c9413d8233047a) (w 0x7cc34e88150cd2 0x73448183cd121e 0x1f0c456860d0656 0x1ac1db87d30772))) (q (q (w 0x1da4145833d036e 0x84439487d906e 0x5c443e8781115a 0x13cc3cc487d87ea) (w 0x1f4c30688b3119f 0x240e145833d076e 0x1c9413d887910f5 0x13ac481869d0cd2)) (q (w 0x21f4048805300a2 0x1ac41b87690516 0x5c41dc87c307ea 0x20de19e83b70fa6) (w 0x21e411985791331 0x141440b84290ace 0x16cc2818223102a 0xaf4188867f1242))))) (q (q (q (q (w 0x11bc24084b91036 0x2c06c83b70fa6 0x1e041958109020a 0xee43e188ad01fa) (w 0xfbc1114879867a 0x1574282881510fb 0xaf4188868312ae 0x1f0c456881b0a26)) (q (w 0x1f4c40b823d0772 0xf1a481c33d076e 0x188c5a481e9070a 0x7d40fd82bb0566) (w 0x1a9434383130622 0x1bd4281855d0e1e 0x10a440b823d1206 0xe443c84ed0822))) (q (q (w 0x4143c0800b0656 0x6e406c810901fa 0x22b41fa860d106e 0x1f4c0b883b90f86) (w 0x188a41bc33d076e 0xf1c1b88b490476 0xaec15986a50c5e 0x183429089350df6)) (q (w 0x23441b7487983fa 0x7f443c85030d42 0xf741fc8911102a 0x22b41de84c1097a) (w 0x14b2350c00d0f86 0x7cc0fe881507f2 0x232448885f290f3 0x171c43c830f0642)))) (q (q (q (w 0x24142d985b10a06 0xaf41b7868d1142 0x1a8423784811036 0x1d1c0d98799070e) (w 0x1f4c41b814102c2 0xcf41dc83b70f86 0x5c445683bd07ea 0x15b4570856682e3)) (q (w 0xfd6383855a8367 0x5c4350c3b30fc5 0xa2c1a14171867a 0x1d1e1f9852c8687) (w 0x26c241bc3dd0a41 0xfcc111487983e6 0x240e211856c91a3 0x20bc14681d90fc5))) (q (q (w 0x24720ecc171067a 0x181a487c1ff03ee 0x241c2d8493589ea 0xb7417a85f0920f) (w 0x25fe147875e929b 0x187a4ccc2bd0b61 0x2bac1f246638cc6 0x27061dc87c2934b)) (q (w 0x9e2504c9210b61 0x6bc0b84a0f918e 0x29de59f800a942b 0x27f2570c2bd061d) (w 0xfcc59e49fd851a 0x268c259885e95d7 0x2d8c1f484be96c7 0x2d961f9852a96c7)))))) (q (q (q (q (q (w 0x2d8e19e8a1516c5 0x2d9e20483ff097d 0x2da634e8179061d 0xc8440389110bed) (w 0x1f8c1dc87c302e2 0x2052403c33d0766 0x7cc0fe85030a4e 0x5e4392830f0b66)) (q (w 0x183440383cd0d3a 0xecc3f181710376 0x1f0c1db87d3057a 0x11bc5b3833d0772) (w 0x24644d184811036 0x201e138836c8e4b 0x1a740bc8689061e 0x1e6419583870792))) (q (q (w 0x1da40ea81d30f02 0x1f4c15e87250516 0x1f0c1db81bb0c1a 0x206c1d987e30772) (w 0xcf40b889a30902 0x141a0eacb631232 0xbc44a8472583fa 0xcf450a81d49233)) (q (w 0x25462618a5e83ab 0x5c419e81b103a9 0x7c010852c83ab 0x297e27984ea942b) (w 0x2408a4b6382c2 0x24fc4194b6f800a 0x247249fc1d5115a 0xec05a82b30ae6)))) (q (q (q (w 0x18344fe89c096e7 0x2dee0b881bb067a 0x1a7438289650ab5 0x108c40b823d16f6) (w 0x13cc5b187810822 0xcf41c3879903a2 0x75443a88ad02e2 0x1a8619e86a10702)) (q (w 0x8f4035893f102d 0x1a74334827904fa 0x5c40dd81d90796 0x156a4b2c60d0d42) (w 0x9ec1b6837116e6 0x8f433486890e0a 0x205c34e81fb03ea 0x24fc1e589650822))) (q (q (w 0xecc0d887e31066 0x6ec19e860d0f86 0x7640ea88ad02e2 0x248c19e83b90d42) (w 0x1a8640c81d9867a 0x1672491c1fd1029 0x15bc14081d70ffe 0x156c1e583c90a0a)) (q (w 0x1a244ab869d0aba 0xaf40dd836d0d1e 0x15fc05f89f283af 0x13cc2748609091a) (w 0xe041c3879503a6 0x27ca0ebc80503ae 0x2aa42ea857f01aa 0x74c27986070c12))))) (q (q (q (q (w 0xe041c3879503a2 0xa2c3b286928f2b 0x6ec30683cb0792 0x1efc1d987e302e2) (w 0x1a4e0ea833d0772 0x2c3b2c3ed0fbd 0xac428185c5090e 0x1a24382836d0aba)) (q (w 0x8f40eb86930d3a 0x1044212893f1002 0xee43df81b11066 0xecc3f183b70fa6) (w 0x76435088ad035a 0xcf40b881d510ea 0x8f40eb87950c1a 0x24fc20884251002))) (q (q (w 0x76430687bf1066 0x6c41dc88ad0d42 0xedc3e983b30fc6 0x21d419e8171035a) (w 0x29cc27441d783aa 0xfac52384870a1e 0x11943b284570016 0x1a844198425127e)) (q (w 0xcf40b881ad0362 0x6b60ea88ad10ea 0x15bc14089470b3d 0x255c34e855b0796) (w 0x18341b6868f0d12 0x10441d987e30376 0x8f445686a11066 0x5c40d8893f102e)))) (q (q (q (w 0x1f4c0d6881b057a 0xee43e181d5076e 0x3841a141b1867a 0x7440e987810ed2) (w 0xaf40d883870f32 0x75c3e181ad1036 0xecc1db87e30fa6 0x5c40dd833d0772)) (q (w 0x6b629f852682e3 0x20320d8c3eb11d9 0x14142d741d58a0a 0x7662a4859a83af) (w 0xdec2b4857d03e1 0x17cc4d0886105de 0xd0e2658a06867b 0xdd42b6860709be))) (q (q (w 0x17442de85bf06f6 0x183620485f086f7 0x32419e837b10c2 0xcf62e885bf0b7a) (w 0xdee038807f0eb5 0xdec3d4806d0ec5 0x1a4e03f88f886f7 0x12b2350c9230f85)) (q (w 0x51c3c9470581da 0x1e7a3cac7cf0f52 0x1ffe3ec87b5028e 0x1a8a400c1470f31) (w 0x220c3f1480581ba 0x1f7243ac1bb0152 0x25ac30748ad851a 0x1f7403f87a6927f))))))))) (q (q (q (q (q (q (q (q (w 0x25963118666928f 0x14b24b5c4e1091d 0x143429349f38a1a 0x2b36566860294e7) (w 0x16725b9c57d0ad1 0x1bcc2844b7b8af2 0x2dfe20b844496fb 0x7c25c1c4851345)) (q (w 0x18125c2c34d06a6 0x14143e24b878ba2 0x2e2e034809e9713 0x43a5c6c5810c09) (w 0x13aa5c7c4bd139e 0x163a5c8c42902d2 0x2e561468b938a62 0x149c29283fb11e5))) (q (q (w 0xa8c0f84b978a9a 0xdc09b4b99853a 0xf625cec1e11737 0x25225cfc21f043a) (w 0x1672517c579145e 0x15fc5ad4ba18a7e 0x175c1cb86049747 0x2e9e48285b2974b)) (q (w 0x181257dc54b15f5 0xd4c2f84ba98af2 0x2eb620b84da9757 0x15625d7c4cb0915) (w 0xff44264bb1847a 0x131c39c4bb38812 0xc7618e84be8e73 0x216628288590ea1)))) (q (q (q (w 0x2ed640e84c70f01 0xbd42dc80c905b9 0x2ee65da87fc976f 0x7c25ddc3ff0975) (w 0x1240334bbd8bae 0x7c25dfc1930332 0x7c25e0c2a10536 0x1cb42d94bc3869a)) (q (w 0x2b42396c477162a 0xffc2fb4ad1837a 0x220c3d74bc58976 0x2f1e2ea8b4e9107) (w 0x7c25e4c04d00d1 0x4f25e5c299053e 0x34c09f4bcd81b2 0x2f4603f87bc979f))) (q (q (w 0x2f4e204840d027d 0x25aa2cbc2670b2d 0x134033496b818e 0x2f5e1d887c297ab) (w 0x27b2441c8830fc5 0x11940ec49ed89f6 0x1c1627f870497b3 0x224a58ac4f71629)) (q (w 0x13e435f489389f2 0x2a2e2018a8a8d7f 0x2a2243bc4fb10ed 0x13fc5504a8989f2) (w 0x2c762018b1c9543 0x244227fc4ff15dd 0x18445ca4911877a 0x2e562658bc495df))))) (q (q (q (q (w 0x28423a9c4f90ea5 0x1c08b4a118c26 0x132c57441138226 0x27f630a89fc822f) (w 0x1bfa4d6c4f91359 0x18442ba46ff89fa 0x2ba61c387488aeb 0x1472518c01d1461)) (q (w 0x108c4194bc58a0a 0x2f761ef851e97b7 0x92a5efc5d10be1 0x2f862b4856700b2) (w 0x1fc25f1ca650a75 0x20a25f2c76908be 0x20ca5f3c81f0a62 0x16ec2764be9884e))) (q (q (w 0x2c543fe4beb8a26 0x13725f6c81b1012 0x105c2ae4bef882e 0x1b7e36f855c97e3) (w 0x1a5a5f9c5d915b1 0x12042de46978caa 0x2fde24089ce97eb 0x1baa5fcc16b09d5)) (q (w 0x176430246eb8852 0x2ff62ec8b8c97f7 0x2ffe20284030bed 0x13b2600c28f0eb5) (w 0x3844294c038822 0xc42429c331098e 0x2eac5e14c05857a 0xd1c0f84bab8be2)))) (q (q (q (w 0x1b1422543478682 0x241c1b94c0790da 0x13ac273814108de 0x1fcc0fe87bc920f) (w 0x269624b89a49813 0x302e2fb84030b41 0x302a606c2a10a96 0x16542f84c0b8a92)) (q (w 0x51c3cb4c0f8c0a 0x30460d388770f2f 0x304e13c87071761 0xfd611e83f510fd) (w 0x16ba607cc0f1815 0xaf42828bb10e52 0x305629f8a9a8e53 0x1c9e2d7872704f1))) (q (q (w 0xa6c6068bbd181d 0x14bc56d4c0b9816 0xe940f84adb8b5e 0x302e6058c0f8742) (w 0xdbc11e81470f39 0x3044320868b06da 0x302e6068c0a9823 0x2562606c4d10bf1)) (q (w 0x105c4044959847a 0x5543cb4c178fe2 0x2ec44b1830e8f2f 0x15fc0f8496383fa) (w 0x3066605834d06a6 0x258e15e850512c5 0x14f421a84971449 0x15742d985af0432)))))) (q (q (q (q (q (w 0x8f44b182790a3a 0x255c42b88a70a0a 0xc3c33f89210d06 0x302a4b1c1fd057a) (w 0x17ac56c4a25970a 0xe9414d8c0b0b3a 0x1df2512cc19144a 0x26223bec0ed01ba)) (q (w 0x5543c5498983fa 0x37c3df4b858296 0x1e0a3bec77d0eee 0x1da23dfc1fd01ba) (w 0x21bc43b41c38386 0x227c2234c0b84f6 0x10442ad4c1984f6 0x1b46054c1b8ade))) (q (q (w 0x283e507860e9817 0x30763e581fd1049 0x268a60fc4690b41 0x10244164c218902) (w 0x100c4164c2387fe 0x14043aa4c2587f6 0xf7c03f844a8eab 0x30a60768312984f)) (q (w 0x9f413c803d0e45 0x30b619083d89857 0x2652568c14715a1 0x178c443851d0b8e) (w 0x265639e88a10dee 0xf2a123c24716e5 0x3644d14b73851a 0x30c615d8314985f)))) (q (q (q (w 0x30ce10a82eb03d1 0x3e461ac1010015 0x2ca62a38b28986f 0x1fc261cc5d711b9) (w 0x1fc4784c3b80fe 0xa2c03686a2987b 0x266623b8998987f 0x1fa2620c465111d)) (q (w 0x207a418c9731062 0x9f443f87c703fa 0x310e11282a892e7 0x311630a86131055) (w 0x29405082270551 0x28361968a0c988f 0x12f2624c35703e1 0xf7c2244c4b8186))) (q (q (w 0x302e11e8c0a989b 0x1a74627c1710c61 0x2bb6576873698a3 0x9e413e803d0485) (w 0x9ec008820098a7 0xc9c3134c5584f2 0x197462a4c57865e 0xe5c0f8465d8c3e)) (q (w 0x1ac22b4c558736 0x316e243895498b3 0x2bc262ec0871201 0x255c2ac4af180d6) (w 0x31862118b4c98bf 0x2742631c4251665 0x54430b49d18846 0x319e29f85f098cb))))) (q (q (q (q (w 0x17ca593cb270c1d 0x185a634c5d3069a 0x150c5bd4c6b81d2 0x31be2bf88f498db) (w 0x462638c0250231 0x1b6c4494c7381a2 0x31de2338b1298eb 0x141a24bc4970b9d)) (q (w 0x5c43a64c798de6 0x31f61b7868b18f7 0x183a547c5c7151d 0x171c4a44c7f82e2) (w 0x314662883c89903 0x2ec2641c5d10c0d 0x14f428e4c858a06 0x32261528c1e990f))) (q (q (w 0x322e19781f5061d 0x323613f81a30629 0x187c632c14d18c9 0x31ae0718c6a991f) (w 0x16ca49fc23d127d 0x141c24bc5af092e 0x187c31386570e6e 0x324e286833c9923)) (q (w 0x25b264ac5731761 0x172c2d74c979362 0x326637881e90a0e 0x188a5d5c5471755) (w 0x9e264dc07900e6 0x32416b4c9d846a 0x96429d858e993f 0x15e42cf453b84aa)))) (q (q (q (w 0x328e2868a6e9943 0x7a2652c77d0f55 0x21bc13d4ca79936 0x32ae49e88329953) (w 0x32b612d82670ad5 0x11ac657c5490b41 0x32ce11e836c9963 0x181265ac29d03e1)) (q (w 0x16ca65bc2fb05ee 0x3dc0054cb98a0a 0x23342048bde9977 0x32fe01b813a997b) (w 0x36413e81f3063d 0x330e28682c89983 0x1d22662c46b12d9 0x126c2e64cc782e2))) (q (q (w 0x15da2e6c5e30bce 0x10d42bb4a399472 0x150423585a09993 0x333620884529997) (w 0x125a667c3fd0a55 0x2e32668c2c10e6e 0x13442fb4cd38bae 0x335e1a48cd58a8a)) (q (w 0x14143a689610ab9 0x336e3818c8699b3 0x2d2266ec07f10ed 0xb4c5644cdf9936) (w 0x257e20b895e9593 0x2f3a670caf10ab5 0xcb43c64ce3867e 0x1c6638c82c699cb))))))) (q (q (q (q (q (q (w 0x9fa673c543183d 0x1c62437c1a910de 0x1a5c1c74719816a 0x1a5e1ef8932871f) (w 0x33a613582631741 0x33ae3d3894711f1 0x17ca676c0791689 0xa8c2d04cef8c1a)) (q (w 0x1e8a678c4690a96 0x2ce43bb4bd197a2 0x25d43bc4777925a 0x3843ba4975925a) (w 0x6a259cc4a10efa 0xa343a44cf380fe 0x33d61a785f28e93 0x17445034cf78bae))) (q (q (w 0x218e431859299f3 0x231267dc4330841 0x87454d48c583fa 0x33fe35a83e699fb) (w 0x1d724a9c9530b61 0xa2c680c771065a 0x1682681c3cb0792 0x14bc5634d058a9a)) (q (w 0x1642b1842e958f 0x34262a781f09a0f 0x342e3ee80710ec1 0x1c42686c28d128d) (w 0x31d45b04d0f8c2e 0x31d61b4827a96c3 0x1edc3d1832d1435 0x344629f85f69437)))) (q (q (q (w 0x1fee3fd80ed0f81 0x652458c8b11851 0xbd40f84d1380ca 0x345e0aa87b89a2b) (w 0x4d2689c3ab1a25 0xa2c6054d1981a6 0x34c1d481929817 0x24be49788289a37)) (q (w 0x168268ec21d014d 0xb944434d1f8a86 0xd145614d21871e 0x3ce31b80f29a47) (w 0x18de2be83ab170d 0x2832692c0d30271 0x339a693c613051a 0x153460f4ce78546))) (q (q (w 0x58c0054d298546 0x8c09e4d2b82ce 0x245e48b83149a5b 0x1d22697c05f0141) (w 0xaf44e347498c2a 0x34c601a8134938f 0x56e30e863d02b5 0x18f61a785d30be5)) (q (w 0x1e825eec1fd17b9 0xcb43fc4ce599ca 0xea40f84d338f7a 0x13cc3044d358756) (w 0xaf423b85b29a6f 0x1ba611086e89a73 0x4f269dc1590c45 0x55c69d435b86b6))))) (q (q (q (q (w 0x34f61cd81f09a77 0x275269fc4730d51 0xac416887cd047a 0x275611e89e885a3) (w 0x1b7e11e86df13d9 0x11dc58a819d09b1 0x54c20e84dc93d3 0x350e12d81f09a83)) (q (w 0x2fca6a2c1fd1789 0xe845c64d47874a 0x30043da4d4983de 0x1f6411e88269803) (w 0x25fe4bf87d89a97 0x26ea0dfc1bf0f31 0xf7c41049bb8af2 0x204c0aa87da9a9b))) (q (q (w 0x2cec1308a4c9a9f 0x354606a818e949b 0x354e0ef829907b1 0x2f7a6aac4230365) (w 0x7bc6a3454f8a9e 0x355e2bc8be09a8f 0x6626acc93d17d1 0xe8c031826f07ae)) (q (w 0xf5e1d18d5284df 0x65a6a9cb09097d 0x9bc02a83a300c6 0x1d9c0aa875e80ab) (w 0x9be0d481a500da 0x22921d1c3f31aa5 0x10144fc8a3d18c6 0x29bc1f98add1612)))) (q (q (q (w 0x2c261f984be95bb 0x2e32489c6311225 0xe945724b2b9656 0x318e298891295cb) (w 0x7a26a9c3f310bd 0x99c1554d5b850a 0x7745a983d89abb 0x358604980a49abf)) (q (w 0x218a013c027041d 0x326c33d48638a62 0x359613680689ac7 0x313259cc3051671) (w 0x13e45bf4c4d89fa 0x350627d8d4096ff 0x309a6a3ca251a8d 0x140461e44fd89fa))) (q (q (w 0x21ae30a886a984f 0x2fca5c9c6111725 0x71c61f4bf383de 0x79e0f3853a987b) (w 0x301a280c5010d25 0x13dc4f4453b89f2 0x13e627c8bac8d27 0x283227bc4f70e59)) (q (w 0xa74658472d8c26 0xb4627d82d093d3 0x1e7227dc26103e1 0xa3c3b64a0d8296) (w 0x1c2a5d6c23d1a96 0x52c4054c07837a 0xc5814c3f8f36 0x1da40df87ae9607)))))) (q (q (q (q (q (w 0x32c64178818837f 0x2cb26b3c1bd0f31 0x1a2436c836f1426 0xe8e56e83a28d13) (w 0x19dc32f80010401 0x22043d940018ca2 0x220615889d48cbf 0x78a509cacf1725)) (q (w 0x2b3e05380a300be 0x2b7613c8d0d04fd 0x4d2686c08317d1 0x17326b4c0d103b6) (w 0x76c0c74aed95da 0x35b627984e89ad7 0x1f9c3f08bef0fb9 0x35be01b80a097df))) (q (q (w 0xd826b8c3830589 0x11dc65c43618dde 0x1fac42c87e68ddf 0x123c4d14cb98fca) (w 0x251412e8bf29ae7 0x1a7454b4d759aae 0x9746ab4a978c62 0x180447a4d77928a)) (q (w 0x35ee23284509af3 0x35f63d984f90f51 0x34fa6bfc46908ad 0x14c22b4d3f88f6) (w 0x21ac14688a89b03 0x2c1e583800a9153 0x32923a1c7430e1d 0x6c1054ca59672)))) (q (q (q (w 0x1504295840f11e6 0x360e0fe88868037 0x20826c2c2b5110d 0x2be26c1c7c91b06) (w 0x9940344af9820a 0x20b2132c0a1014e 0x26342df4d8787de 0x2a924c6c5f31342)) (q (w 0xbe406b4d898a7e 0x1eea6c5c137027a 0x7425f4d8d92ea 0x55426c40218042) (w 0x70c3d74d8f82e2 0x2c433b4d918f02 0x1de40de87a68cef 0x7143b941bd8f22))) (q (q (w 0x1e040e687688ee7 0x7f4337827e839b 0x152c55d466f82e2 0x364e24282d69577) (w 0x16fa6cac0810015 0x1b8c281862f1102 0x55420b84f90dbe 0x16fc1a68d928dbf)) (q (w 0x22064ff85f30b7a 0x1ea44ffca031b1d 0x1dce0e087729b27 0x1eca6cbc24b0ad5) (w 0x42c2304a35946a 0x6a57ccaf9097a 0x15041f7852b063a 0x238462287e8863b))))) (q (q (q (q (w 0x31161f8887291c3 0x20246ccc9ad102d 0x299c23787f111ba 0x13bc6cc4d9b89de) (w 0x11bc3f888dd1012 0x1e6257cc50f15f2 0x366c57c4d998296 0x7043d74af986c6)) (q (w 0x1eba6cdc7e30f32 0x367640b8c1713da 0x12f423080c30b89 0x1d3446c8d9c9b3f) (w 0x2be446e84ef1b43 0x368257cc80902e2 0x363c51a4da182e2 0x692501ca0302e2))) (q (q (w 0x4da51ac171116e 0x2a6d1c0d101f2 0xee443e4da580be 0x2bb26d3c50d1532) (w 0xa045808819107e 0x20741e483cd0706 0x2bb41dc88c895db 0x183c31886a50e76)) (q (w 0x237457c85a51b4e 0x363a576c1710fc6 0x286446c80d9145a 0x2bb43d781550e9a) (w 0x28b60b884ef11ba 0x17ec4d9846f13fd 0x29d60b884ef14ea 0x1eba516ca2d1011)))) (q (q (q (w 0x232253acda714ea 0x363c1e387af0216 0x11bc14084bf0702 0x29e45808a471502) (w 0x239a576c7e30af2 0x23140fe88630882 0x1bdc1dc87c3051a 0x367a220c1710e9e)) (q (w 0x12ec08183dd13d6 0x7142378781097a 0x20fc22087af1b1e 0x1b8437b8aed1032) (w 0x18c4436874f0d3a 0x20743f18a75102a 0x2be41b184ef0fe2 0x23744048171145a))) (q (q (w 0x27ae14683c68883 0x206430a8be50c55 0x7343f1462b8fc6 0x17c418862b145b) (w 0xea417c815f031e 0x4240d783590016 0x12141908a490216 0x1ebc30a89fe835f)) (q (w 0x5c440487e31032 0x15241ff8b67035e 0x13bc5dd846f09ea 0x17bc29789a1119a) (w 0x1eba0d7c4410ba2 0x205c40487f10dbe 0x1b7e1d083d88883 0x6bc1d984ef0881)))))))) (q (q (q (q (q (q (q (w 0x228e45183728883 0x27fe6cf8a670a1d 0x19ac46c8d8f1011 0x1fc0fe887b04fe) (w 0x1ebc40a87f10f86 0x364c3f7487b947e 0x200c5014a7582e2 0x200c53a880902e2)) (q (w 0x11bc2da83b310f6 0xd8c0d784ef13fe 0xa6c2d144418882 0x6bc1d8844090f7) (w 0x12fc01182228883 0x27fe28683ef14de 0x280e2bc8a8114f1 0x1edc3da89d90f61))) (q (q (w 0x1fdc4ec87f294eb 0x5540d5807f0ff2 0x1d3c31686f714ea 0xecc404817110da) (w 0x367c06c83dd0a06 0x200c1b184bd0976 0x13d41d389ff1406 0x1eba53ac441035e)) (q (w 0x200c43686e11b1e 0x21845e74a8182e2 0x2a044044aed85ae 0x280c53a846f0766) (w 0x110427784f5074e 0x11060d783b1035e 0x55403f80dd0355 0x5c43e187af0f02)))) (q (q (q (w 0x2b942a2850e94eb 0x2684440834d03e2 0x11042e888cd0bde 0x260a0d7c363035e) (w 0x11bc2e385bd047a 0x1d344d6885512c2 0x5c440b8c170fe2 0x1f8c26687810676)) (q (w 0x6bc26184ef103a 0x6bc53d880911ba 0xac44e587c28883 0x268c2e080d90216) (w 0x26b442a846f0b8e 0x205c3f884ef1b42 0x20743c0833b02e2 0x2ecc63188148e9b))) (q (q (w 0x13343c0833b0e9a 0x130c40e87e31032 0x5c422088e1035e 0x1ddc1e644419012) (w 0x7c414d859e8e9b 0x367436d8a749103 0x21ea470c7f10766 0xec4470487b8afe)) (q (w 0x11040d784cd09de 0x318c1988bd691c3 0x13345d98781102a 0x207453d88031032) (w 0x11040d784c311c2 0x1a22220c80902e2 0x1102344c1710296 0x1e2a0d7c1af0996))))) (q (q (q (q (w 0x6f43b987750392 0x1dac0fe875c837b 0x1f9433787ba8883 0x312c5c74773928e) (w 0xa3403f880491c3 0x206448887af0f02 0x7140b887e30f86 0x20163f187af0f02)) (q (w 0x26524c1c5030365 0x1efc3d84995865a 0x7f43e44a7583fa 0x6bc3e94a819042) (w 0x27fe5d989fe95f3 0x33ca625c2b10b89 0x1f9a45bc171116e 0x29f25b0c79116c2))) (q (q (w 0x268c2e2868701b2 0x13bc4d6846f0c1e 0x265434f4a7d82e2 0x14c43de8c0910d6) (w 0x14c44ca4d938fe6 0x34cc6c987f69b3b 0x7f44ca4d938ff2 0x21ac40a883f0d3e)) (q (w 0x11bc6174d9f865a 0x23243d789ad116e 0x23742778809102e 0x1eb40ad8d7c985f) (w 0xf403f807d0162 0x9e413e88870626 0x1a7433481790db2 0x30ba0adc32d079a)))) (q (q (q (w 0xedc2a0852b03e6 0x2062334c7f107de 0x1b660b8881d1a4e 0x19a63e18af90cd2) (w 0x1a743438d210791 0x18c430782870506 0x1fe46998c090e5a 0x29f440b460f82e2)) (q (w 0x2d9c2d046319012 0xa0406c888b185f 0x207c0fe815b116e 0x3486196817d0f66) (w 0x12146228da50151 0x268c3bf81db006e 0x36406e87671116 0x56c45b82810516))) (q (q (w 0x29f440587ad03fa 0x13bc19683b71a42 0x143c46e817d035e 0x5f40d7860f103a) (w 0x2be433484f511ba 0x360a0adc7c30db2 0x1bc4158850b0df2 0x9240b3862306fe)) (q (w 0x12fc00583dd0072 0x1e1c24284cd188a 0x37407480e31346 0x1ed40fe88b701b2) (w 0x16941968d9f1042 0xedc40e87c30aa2 0x56c50189ff1b26 0x13d457c839d11ba)))))) (q (q (q (q (q (w 0x2840c5830282b7 0x133420582cd06ba 0x874587831d03e2 0x332c23585fb0afe) (w 0x15042958883198a 0xe741f781bb076e 0x299c2668804835f 0x205c4d683b708de)) (q (w 0x1fc457c84ef1012 0x56c57c88dd035e 0x143c318415b89ea 0xcb43f888dd02b6) (w 0x230a0adc81d0f86 0x7f4146807f1b3a 0x27fc40a88190f5e 0x20743e1815b1406))) (q (q (w 0x2be41ce83b70fe2 0x56e3f184f511ba 0x56a0d7c1711355 0x32f20adcaf9075e) (w 0x152c2cd431d844a 0x2c0b3818e8c1f 0x2d9c62281290256 0x9b4469898d05aa)) (q (w 0x152465e8b8d0a1e 0xe7426585ef0a8a 0x20c4315412b8ba2 0x60c0c38b551106) (w 0xb34621837f076e 0xcf42be856103e2 0x32f4190899f0256 0x17bc2a484050a5e)))) (q (q (q (w 0xebc1ce85d10996 0x2be40ad84f515ae 0x692095caf9076a 0x5c40d4415b82e2) (w 0x61e0b884aa8307 0x6aa0d2c171034d 0x5c426d41a782e2 0x6ae0b884d88353)) (q (w 0x12ba255c17109ad 0x5c425844af82e2 0x12b60b884ac8963 0x111a26bc17109b9) (w 0x5c4224444782e2 0x11160b884448893 0x23e2225c1710895 0x5c447844d982e2))) (q (q (w 0x13760b886a289b7 0x1c2a315c171136d 0x5c44e5463182e2 0x1a8e0b889cc8cd3) (w 0x1d3a37cc17110a9 0x5c4436470b82e2 0x1d460b887508e9f 0x1ce2402c1711385)) (q (w 0x5c44e4473982e2 0x21b60b88a1890ab 0x2cb2461c17114ad 0x5c442c48f182e2) (w 0x23e60b88ab490b3 0x30624c6c17115d1 0x5c4568499f82e2 0x1cb60b8872c9357))))) (q (q (q (q (w 0x24fa4dbc1711821 0x5c466c493f82e2 0x27260b88a0e9387 0x23124e5c1711435) (w 0x5c467548c582e2 0x27fe0b88b26939b 0x349a501c1711879 0x5c45904a0f82e2)) (q (w 0x1d260b887489433 0x318a4e3c171138d 0x5c44374a1b82e2 0x9be0b8826e90df) (w 0x244a52bc171180d 0x5c41b0491382e2 0x299e0b88cb886c3 0x218a53ec17117dd))) (q (q (w 0x5c4324486382e2 0x2ad60b88cf28c93 0x1d3a0b8c171152d 0x274c37d4a978dc2) (w 0x2b5e36984ae95a3 0x1df63be8ca50f45 0x245a18bc31710c1 0x174444d486183fa)) (q (w 0x15ec656859e9137 0x2ba645c84b08af7 0x64257cc06f0305 0xbec1ac4b2180be) (w 0x22cc41c81a4964f 0x20c22b4839828e 0x4360868b349167 0x17cc18f83b5176d)))) (q (q (q (w 0x2cd64718448965b 0x60a5c6c1470349 0x9e25dbc06d1952 0x8543914bef842a) (w 0x9ec0578041002a 0x231c0c181a504fa 0x1c82391c2e910ca 0xd145364c078906)) (q (w 0x26f2536c2050a86 0x2f8a608c9fb04ce 0x2fbc32e4be38436 0x30665b385f68cbb) (w 0x1a941e687230795 0x133c1a48c188e47 0xc8c1c183c69833 0x8d411d862303d2))) (q (q (w 0x9f413d81f503f6 0x35ba61ec6a5118e 0x100c0544c4388d6 0x219463f4c63826e) (w 0x34ba654c1a7194b 0x57c0c84cb98106 0x8f442a4cd980be 0x190c4508c2899d7)) (q (w 0x100c1fe899c99e7 0x20d614788349a43 0x1162693c8d909ad 0x4140054d7d8862) (w 0x11dc0d74d838212 0x367657481a69b27 0x20a26cfc47709ad 0x1b6c26b4da18a0a))))))) (q (q (q (q (q (q (w 0x343e68785768db7 0x1be0378b3515f1 0x1154051804d1ac9 0x2be62a485f68147) (w 0x15fc2f78c3903e1 0x7c259acbd90a92 0x89459a4d65996e 0x119465788dd15f2)) (q (w 0x18543f14b3591ba 0x2cd659a8da59032 0x205c40d89630f85 0x2e8c0f84da7902a) (w 0x36ae2658b349b53 0x34f65d28d3d0c09 0x36926d5cdab11b9 0x152c69e4dad88ca))) (q (q (w 0xbde17b81f09b5f 0xbda6d8c34f03e1 0x30e42f74db39746 0x1564282881a9b6b) (w 0x18244ad8da89b6f 0x36e615e87d89b53 0x26842f98acd05ed 0x1df40c14acd8c0e)) (q (w 0x17e26ddc8830f5e 0x36ea6decc39069e 0x1c3c1db83b510ca 0x14141fa85570fa6) (w 0x144c40d8aa3102a 0x23ec1408dab1906 0x1ac204859b0ade 0x205c2088da510be)))) (q (q (q (w 0x13441fe8403133a 0x17c26d5cb3511ba 0x23746d585fb1212 0x23ec201859b0afe) (w 0x36ae59a84091b4a 0x36ee46e8afb1b65 0x23746d585fd0be2 0x100c6d284090b36)) (q (w 0x36946bd8b1d166a 0x12b26d5cb3507fa 0x256c0f848b99172 0x20346598a0c9b7f) (w 0x13a40a08958941b 0x2243be49598ade 0xf74204885f155a 0x130c2378187095a))) (q (q (w 0x37044ac8b1c9b83 0x10442ab87090d9e 0x134426587fd15be 0xe0455887d30ade) (w 0x143c469881b0a0a 0x20542bc88171232 0x30e43038dbb18ce 0x33c46d4857f03e2)) (q (w 0x17cc46e8dab1b4a 0x7c461c86071b76 0x36946788da90afe 0xeea4accdab11ba) (w 0xb2c1bf4dbb86fe 0x282c00583f50fa6 0x1044271806b010e 0x2c746bd885f1166))))) (q (q (q (q (w 0x15e4300881707fa 0x27a40f882810ade 0x2cd447d88dd19e2 0x36946d58dad12b2) (w 0xb2e46e8da517b2 0x29c436843f58fe2 0xf7c37f8a890ade 0x8e468744e38a0a)) (q (w 0x132c3fe42418482 0x23746d284c309c6 0x17441a144e387ea 0x237440484e31036) (w 0x32418b860c8687 0x138e2e888d30b7a 0x8940f88aad1b4d 0x16842f8857f0642))) (q (q (w 0x138c2c185db0b36 0x23746d283630a1e 0x7642658a930bf6 0x143c1a184e30812) (w 0x369446e82cb102e 0x369453d8363102a 0x183c2f48d3c8687 0x369446e8579111e)) (q (w 0x166c2f48dae89c7 0x206a307cda511ba 0x202437f86d199f2 0x1ff41fa88dd0986) (w 0x21940de8ab48dff 0x12bc30386d509e6 0x8943d7877d1b66 0x23741da85f1076e)))) (q (q (q (w 0x6f63fe83f51b4a 0x17c62e885fb1525 0x1bfc47d8409037a 0x134426587fd07be) (w 0x205c287860f0ade 0x20541a187d309c6 0x369446e84c30596 0x8f460941bd87ea)) (q (w 0x122c270837f0fa6 0x82c0028007049a 0x17041fe852b03e6 0x36cc0f8860705de) (w 0x17445ef8225068e 0x132c55285030a26 0x223c140856f102e 0x14fc4de89fb1822))) (q (q (w 0x6f66d288dd037a 0xd0e0fe82bd0e4d 0xd1e1fa80710ed1 0x9fa0dec4030379) (w 0x1ddc6c644e3913e 0x1bfe15e83148c1f 0xee4393c21f0415 0x10141fd852b17fe)) (q (w 0x1be06f806e913f 0x1d02048c0910371 0x2054195850503fa 0x1d063c087c3102e) (w 0x2e542908321130d 0x2a7c3f281fd0a0a 0xf742d287e70a26 0x6f425e80d90976)))))) (q (q (q (q (q (w 0x261e5dd85ee92b3 0x29e451e874112b1 0x36425d83dd0b4a 0x12f40858a370f86) (w 0x11dc46e87fd037a 0x42e269846f1b4a 0xc5c2b580090859 0x7c42bc888d076e)) (q (w 0x14fc2e0850f05de 0x237c2e885bd0a96 0x6f4165881b119a 0x134c08588dd0e83) (w 0x23d2085c46f1b4a 0x256c30483ad04c6 0x13a4498816114aa 0x32dc2fc43ad8596))) (q (q (w 0x2af2446c1bd1872 0x24c66d28549037a 0x8f440a85050685 0x6f42898817153e) (w 0x1b0422349599036 0x15ac28184110b5e 0xd1c2e38959128a 0x7c4131825b0c0a)) (q (w 0x11ac14082bd1262 0x76447a87c308b6 0x237c40d87d30772 0x23742a4888d037a) (w 0x2b9c1a3c3b71b4a 0x20241d6c3ad0a92 0x6f4237810b11ba 0x6f41d6410b9b4a)))) (q (q (q (w 0x25a21d6c8dd1b4a 0x17bc40a85c70a0a 0x205c2b7848d147e 0x6f446f85131036) (w 0x10bc004841111ba 0x17ba360c2cb0af2 0x1f0a498c8dd037a 0x2aec3e988150e52)) (q (w 0x17c40f88a29147e 0x24c42e385d70bf6 0x237c40d85130d82 0x15bc46e81bd0596) (w 0x15242bc88170afe 0xeb446e810b1b4a 0x282e2a488dc92b7 0x17ba514ca590c11))) (q (q (w 0x32b44ac4a598bfe 0xee447a87c30502 0x137c52c86050b8e 0x23740de88df1452) (w 0x2afc0f849598fa6 0x237444681bd12b2 0x36941d6895b1416 0x291c51d43ad876e)) (q (w 0x6f446f8489111b 0x15241d68da511ba 0x36924acc8dd1b4a 0x25a24adc8dd0a92) (w 0x206c20b85051316 0x262e46e81bd11be 0x205429283ef0911 0x256c46f85131316))))) (q (q (q (q (w 0x25642b78579102e 0x23740858da5037a 0x2a7a244c3ad1012 0x282e2bc89598a26) (w 0x12243a085a512b1 0x36940de88dd075a 0x10b4002889e92b3 0x7c412d89590ad6)) (q (w 0x282c4fd8ba1044a 0x277c29f85d70bee 0x1d042d281bd0596 0x36941d688dd0912) (w 0x25661658a26913f 0x146c1ef89870ff9 0x14bc2e387090dee 0x14144c589690aae))) (q (q (w 0x15bc2bc8817082e 0x1d0444f8815068e 0x23741d688090912 0x42e0858da5037a) (w 0x206a1a3c1490f41 0x1fc3d743ad8b7a 0x15fc0ec44898216 0x152457381d88a37)) (q (w 0x1d0646e81bd1b4a 0x3b444fc88b0ff9 0x1ebc0fe88b701b2 0x23745ff83210216) (w 0x1be1ef806e92d3 0x36944c5c5490b39 0x2de46dd4a0b91ba 0x12ec062831b12d6)))) (q (q (q (w 0xc6e2ff81bd097e 0x3b440a8879184d 0x25a608587af12d2 0x1e04295806f1029) (w 0x25a43e183490632 0x894562831b0ffa 0x17bc2fd8a0b0502 0x11ac1fd876917fe)) (q (w 0x152446f874108b6 0x6f427987af1b36 0x1be46e810b1b4a 0x2a4c0f88b571601) (w 0xb2c2a4889b155a 0x6f446e8abb00de 0x1744246431b9b4a 0x20545a684e713be))) (q (q (w 0x1b0c2238c4d0822 0xc6c3e184ff0c8a 0x23746d281bd08b6 0x42c3d7806f0912) (w 0x223c2f847418942 0x17c64ef853f13f6 0x1b0c2588a2b0895 0x3b432186450d9e)) (q (w 0xc6c3e1464389fe 0x17c440a83df0c86 0x6f416584a10e82 0x1bc24488dd1b4a) (w 0x282a18dc10b0f5e 0x7c42bf860904c6 0x6f455d8549155a 0x17c603788dd1b4a)))))))))) (q (q (q (q (w 0x13ac1ee84110895 0x69406c8141097e 0x1cac43286c30306 0x226440b46438e5e) (w 0x140c54f88150a0a 0x23746d281bd0b5a 0x22660de8acc8e83 0x7c440a8ac111d5)) (q (w 0x36940de839b153e 0x16c244dc50311ba 0x2e3a4b4c62b151a 0x16b41ab846f12aa) (w 0x1f4c1cd889b03e2 0x1f0c1908969057a 0x42c3d786430be2 0x175c2e381bd0912))) (q (q (w 0x1ff444c85d11036 0x16b646e806f0636 0x23740de8af91b49 0x11bc36087408be3) (w 0x17ac2d6860914aa 0x171c2e8881b0be2 0xc6c3fe86431132 0x23746d281bd0596)) (q (w 0x42c3d7806f0912 0xc6e2bf8ab68597 0x1ebc3c081c50fc5 0x4f40118c728b5b) (w 0xd444a8231027e 0x152c55d82a306ae 0x7c461c8b4e8bd7 0x366c18d85ad0bd6)))) (q (q (q (w 0x6f416581bb1106 0x1bc46e810b1b4a 0x122427f87c280df 0x42c3d781bd1576) (w 0x205a165c8dd1b4a 0x116c4478809082e 0x19143618c4d0896 0x1bc24483df0596)) (q (w 0xb2e46e8da50a96 0x237c4ed8ac10a25 0xb2c40a45f18a96 0x369446e85f10ffa) (w 0x238c22542cb837a 0x205c06e84170306 0x1e041ee88090f86 0x2b042fb83571476))) (w 0x2aec03784890596 0x152c46f810b0f5e 0xb2e46e81bd1b4a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(13,8892371093803142529206),(16,118761685377159),(19,126457193234599),(37,6494024117452704669832),(42,584374196584054767858239045771),(55,120409409200207),(72,510079659085119510680716787846),(81,586846450401634976841080094856),(93,66497856865312223794495628),(121,118477903405421912725274630),(131,118209782145162),(133,105563787632719),(134,972895730905047175),(137,963870386419859607),(139,1121529362753708239),(149,1094496220117393614),(173,1288047087694594070),(183,120407194820742),(184,66495642990271412040040480),(186,1058466873409495179),(187,981886983952629915),(188,3383607),(193,1288047087694561294),(195,1540279456911474758),(198,121508719665298),(210,1288047087694594062),(211,1288046537603203086),(212,1558296054712582170),(213,1558296054712647706),(214,1121528813870399654),(215,576511335945879578),(216,127008157327526),(217,1058470170803519626),(222,14564196481),(223,86871888756769),(225,79167052046361),(230,83572547919905),(234,8634058074443668545626),(235,13651113095330943262770),(236,136905372827856),(243,911232676960712175905661231149),(244,222104838832168),(252,13208413748962376736809),(273,1040455772025569414),(288,277331515976455218006417620998),(291,129207784399021),(306,62870046280705570134638728),(308,66496823744058005491155082),(311,86446239720610821031845910),(342,131954281685136),(343,8634112159971199967296),(356,133605830877365),(357,864784045845372960),(360,4929100957977402257311998371430431),(379,103916265373864),(383,136355684122844),(395,102266997989522),(397,132505916514461),(398,136905506562217),(414,1121529913650462902),(417,287236849531992808752303964202),(419,9150287688078612226075),(429,41210449345230768672792641907717226632),(430,1116998273120780440),(431,1116994424628682904),(432,576496490189684753),(445,113260302041103),(455,2250764014361208225820),(465,1089998118585032911),(470,134155586912370),(488,316932297130984129881297854486),(491,869295894763380881),(493,26374471756),(506,12885958734),(528,32039412254177976394006534),(542,124523344331401877609070604),(544,1035927979517337616),(546,1504246261309063238),(547,1504246261309063182),(548,1504246261309030414),(549,1504245711217672206),(550,120410952876179),(560,8966135548799832473746),(561,378346904155160592),(580,105561773957135),(587,112443752355270242096021554),(597,1558296054712647754),(598,1540279456911474710),(599,1540279456911376406),(600,1540278906820018198),(619,1558295504352788506),(620,576478346570022926),(621,1771058585456223633422),(622,316932297167877614730114940942),(625,184171016536078),(635,34760233285634986286137366),(636,12765628834750780792858),(637,130304208887976),(638,12322888959833657655327),(639,10551929453568162258958),(640,576504185160458262),(653,136905372598445),(668,4132543606550396502056),(669,4722776353871411855374),(679,136905506619561),(698,911160443089524823708240871504),(701,1085496716772851885),(715,130307833077937),(726,105563720712225),(742,931043344366741608341088698420),(751,911162559004888571988586995760),(752,931043344366741608341088960596),(754,1094498968963571890),(757,5050916743696431468205068545892497),(774,136905573998776),(775,1116998272919207993),(779,213856219643910),(780,936862532081139847),(781,216055242899462),(782,218254266155014),(783,213308745809960),(784,34456525915544702910005266),(785,222652312666118),(786,224851335921670),(787,224853617901608),(788,1896072624640409638),(789,16926990841650492131688462),(790,3514655),(791,3547451),(792,10551803340134145040406),(795,1121529913650028701),(797,3547417),(798,1121529912375025817),(799,3383583),(803,1121530462063755417),(804,4722776342873476685846),(807,3318049),(808,216057524879400),(809,218256548134952),(810,220455571390504),(811,3187043),(812,3187015),(813,1017933926738837618),(814,747746613439941906456316837930),(815,91282533294887394091450382),(817,164380478373928),(820,576491542320398358),(823,576517380843585550),(825,38689795660247136882442254),(827,34456378341592113233592343),(830,1697887849535553558),(832,2029367054480517152790),(835,3547447),(836,1022612225890252600466699935773),(837,3416379),(841,7018560508610361091499881717309471),(843,13208332681419566997559),(845,10551929453568162258970),(848,15436529703),(849,4722911466257004249113),(850,3547457),(851,26642907212),(852,378344151349018630),(853,3285347),(854,3318087),(855,27179778124),(856,27381104716),(857,1824024375511933004),(859,114363101438023),(861,181972664418344),(862,2810167),(863,100949254004974105169363023),(865,3481935),(866,3514703),(867,3357699280217552535558),(870,3383639),(871,3449175),(872,1121520566660677746),(873,3514711),(876,1117024653345742880),(877,1292583126337929242),(879,869295895300407456),(880,3514715),(884,15436406921),(885,1058466323049701515),(886,96718788228419618752167965),(887,111829881547431942942285874),(890,73450582456316567458594962),(891,3449191),(892,576527280542253112),(895,11437499272096353927190),(898,12617969311018801094687),(899,2973999),(901,3440768),(902,2974031),(908,34456525915544701768908806),(910,14027112550),(911,14764908605),(912,1040449725517127830),(913,130870942632526844013043726),(914,1594332548849655847),(915,101717040750726),(916,35063092006408789804146743),(918,544971292731113504),(924,38690090862199362336251929),(926,3449209),(927,1040449725315760270),(929,1634837454752464918),(930,86441553801710807428620317),(931,1040455773166624934),(932,62126769537056),(933,1116998273120780461),(934,792356585258758943291015036960),(935,3506304),(936,3473536),(937,38689869442725882091987023),(938,23879015370781403396653070),(946,132505043845255),(953,569514684835354546162752815146),(955,1116992773347090489),(958,963870386419859479),(970,7600896314770914394139),(971,981870484633411611),(991,8486186851288941322263),(1007,132505044304014),(1021,8043744286519219970071),(1023,8855274911783164182555),(1024,85765866643483),(1025,16644964481),(1026,35063091961364546388115530),(1027,11584825526706189508647),(1041,8929260079443331440723),(1046,1094495120471548102),(1047,9664602161),(1048,131954281414705),(1049,13893189774),(1050,1360149212691685393),(1051,1612398074918617126),(1052,2596309379305947784580073947013134),(1053,7674777888648294695046),(1054,2941231),(1055,136354877808745),(1056,8486340029205837258813),(1057,55616491349509745386070151),(1058,4206335084793312657414),(1059,3088705),(1060,316949224343213728106459562016),(1061,102260688543771),(1062,1094503917638443206),(1063,13872496542763753201752),(1064,8486484160886587252763),(1065,38690090808156164995727385),(1066,576493191252230170),(1067,3481959),(1068,4722884455657577693222),(1069,1058466873409683663),(1070,972895730972352647),(1071,119310904770702),(1072,3800277004654282457102),(1073,4722911480553876881456),(1074,3547423),(1075,1360143716006101034),(1076,4021867631414115401768),(1077,1441214007528063008),(1078,576478346570055702),(1079,1549697656571709014030),(1080,114363101986887),(1081,118210788794503),(1082,62871226962395530910769183),(1083,10551947470165694996494),(1084,15503859751),(1085,1085495067505336493),(1086,1040455773166420102),(1087,1360145915297792014),(1088,8892393607402226090152),(1089,105563720646689),(1090,1094477525801844870),(1091,11437526296992653131814),(1092,1657391190910009385),(1093,14430118038),(1094,8929309628942622851287),(1095,132506923630800),(1096,8117436675131752792204),(1097,104576031414278396255133725),(1098,1121523864993988761),(1099,136905506832562),(1102,7932820615056929751176),(1103,14026981462),(1104,3449143),(1105,1292565532004139034),(1106,1040449725382910154),(1107,3481903),(1108,4169256925423013724174),(1109,716152614698401870),(1110,927847083938529329),(1111,1396217593001721878),(1112,11843201539279130247199),(1113,936862535235281035),(1114,1085494518957400233),(1115,23878351220444054044270614),(1116,1292581477406097430),(1117,3088727),(1118,2547999),(1119,17833685210871661313736710),(1120,1292563332980850710),(1121,1504253408134668358),(1122,576517380843634702),(1123,3547439),(1124,136352328237113),(1125,26038927436),(1126,136905506881720),(1127,14832853020),(1128,8523413693780991590534),(1129,136905506963634),(1130,1094504467595583658),(1131,38688024574640084304003086),(1132,3416411),(1133,118211460325518),(1134,16644571265),(1135,136905507012824),(1136,65289927304997659861041304),(1138,8486484121853924925523),(1139,13208413754460270542886),(1140,8633787858466026315806),(1141,128650578813027),(1142,127008157253798),(1143,119857236664347),(1144,12765561280206010277917),(1145,132505111175335),(1146,16175169712),(1147,8486340030308973068315),(1148,576524531696156754),(1149,16175014064),(1150,3481969),(1151,129207381868717),(1152,1040445877024571527),(1153,1058470171944542378),(1154,3449203),(1155,544759813427198308464242081834),(1156,864792845160382608),(1157,126456253825191),(1158,1035947773277192231),(1159,3800263490556664102922),(1160,977399328853729337),(1161,576527279736946744),(1162,113808983597127),(1163,2029367051181713702926),(1164,14765433011),(1165,58337054090517623562469515),(1166,1918659564040838266886),(1167,3947837442596651810822),(1168,3416435),(1169,15435489319),(1170,35063091961344752762634262),(1171,1360145915297710094),(1172,9150639008432972570679),(1173,132505178595344),(1174,1116976274834137143),(1175,1117021362931564587),(1176,134155989418113),(1177,1612345298024710199),(1178,134155049861276),(1179,129207784136843),(1180,8634116677871190278351),(1181,1058466322848465038),(1182,129207784038539),(1183,576519580202524722),(1184,96718788480624496352821280),(1185,83022926962826),(1186,132506923581610),(1187,927847086958313487),(1188,134156593750236),(1189,7084261359569871495198),(1190,75264561540079722029277330),(1191,1445686270402904086),(1192,118207567044679),(1193,13651581509824900907058),(1195,3481963),(1196,8892389113699881189505),(1197,15637938305),(1198,11585073225236054728730),(1199,13355929156955451023419),(1200,3416427),(1201,297140370178357800864439533623),(1202,164378196393990),(1203,14764843069),(1206,132506990731472),(1207,15704997931),(1208,986402131471908998),(1209,91282533493058972573630478),(1210,1116998270905163831),(1211,127007553347726),(1212,1094495120404332698),(1213,316949224343213723158590046230),(1214,118211594215559),(1215,1080966174814453809),(1216,968389382498336903),(1217,1058456975589851235),(1218,864793390217691179),(1219,1121530462131118290),(1220,3837386676579871416342),(1221,136905372827824),(1222,4722659249284238802973),(1223,1058466323049431179),(1224,1914089222441615402),(1225,233649442471950),(1226,8539496120686536751460355525763110),(1227,136905573728361),(1228,111829918476942290041921591),(1229,1094495120471548054),(1230,1058466322915647686),(1231,2951834876849242325006),(1232,136905573990569),(1233,14430126230),(1234,35364253437550236529123334),(1235,819734300642762767),(1236,10551929440923711389721),(1237,10551803352778528759833),(1238,4722848418613416312911),(1239,3357685767219580125190),(1240,15503859878),(1241,1099011915513651410),(1242,1053963273782313166),(1243,4746623636261940145002763732115470),(1244,7505387856700126030729720984199195),(1245,1085496718316282025),(1246,1121528813870252208),(1247,7674777888648898789520),(1248,1302582),(1249,4722884455657577725994),(1250,126455716831366),(1251,4722884429816101527578),(1252,70371965747238),(1253,614073271440088705760091176990),(1254,62266763971516821129134102),(1255,118761685926023),(1256,1058466322915647623),(1257,1950088878576943126),(1258,11585037213481465954335),(1259,1053962173532463302),(1260,13208413754460270772294),(1261,1121523315976634537),(1262,1121529913046130869),(1263,1121530463808970968),(1264,936862535235461255),(1265,136905506963666),(1266,136905507045596),(1267,129758143275051),(1268,136905372311697),(1269,11806492730053185994808),(1270,12765561280205473407007),(1271,1612416766616289350),(1272,11437373169657520209951),(1273,1094503917571063974),(1274,1062978719844090062),(1275,134156526633180),(1276,1040450275608510671),(1277,1121528814205984976),(1278,11806425149669825052697),(1279,576493741612023834),(1280,26297235985448724523532298),(1281,4722659247633830428689),(1282,70126220870273081181192336),(1283,1099011914909565142),(1284,1878064824006098994),(1286,6369256037377223101650926905475099),(1287,544997681681326112),(1288,596758433233301074223644999712),(1289,111230178262397112317435952),(1290,127008760782983),(1291,1878060425422848074),(1292,16926990841650492131713038),(1293,4722911480553876947000),(1294,134155184070813),(1295,91819019985034),(1296,27506272508047443628711954),(1297,1666466567536140370),(1298,16712081601),(1299,1085496717980942542),(1302,105563317993505),(1303,132506923532469),(1304,118211594018951),(1305,132506990542953),(1306,16926990787607296603275286),(1307,972895731106177177),(1308,4132561606655254822952),(1309,1089990971088363718),(1310,1089998118048170199),(1311,132506655146199),(1312,1666456664482406450),(1313,972895730301067417),(1314,127008090284182),(1315,16175169735),(1316,118210788843673),(1317,1085495067505336465),(1318,1094503917571096749),(1319,869295894964732061),(1320,127558852731046),(1321,133605830860978),(1323,10551803339584254976022),(1325,127558852591715),(1326,869298643475431581),(1327,120410080518298),(1328,1630361895557636173),(1329,8892199941622528737425),(1330,198465338834984),(1331,599233709660938544266187636774),(1332,1085494518219423927),(1333,8966104026352293486731),(1334,72846303851798961763590289),(1335,15503999142),(1337,1094503917638443174),(1338,8486213926214093299735),(1339,7933032279291144028298),(1340,132506923491538),(1341,16175161561),(1342,856725237389638869256136818714),(1343,133605830910133),(1344,1080990366620844071),(1345,15200693613226860347424),(1346,63475173277808086433841299),(1347,1089992070801309898),(1349,133055538454737),(1350,118761684885527),(1351,1666466566462398514),(1352,120960977158219),(1353,8929278094949205328078),(1354,65288783471745004876275848),(1355,2842752),(1356,1040450275608092807),(1357,1044962122311057576),(1358,136905572950073),(1359,1121528813870399704),(1360,12618090908207934595091),(1361,136904701657295),(1362,127558852821209),(1363,1121523865061171353),(1364,1094495670428213395),(1365,129757137608861),(1366,136904768413877),(1367,134155184070837),(1368,136903963140277),(1369,7674638247921580048399),(1370,1288072926284996630),(1372,129207381631133),(1377,65288783422205408773849233),(1378,864788446711185552),(1379,132502963167313),(1380,1094498968963309715),(1381,8892393620597372199057),(1383,4219216619733198953004432920502408),(1384,1616822506151526422),(1385,1121529911972421813),(1386,53199119357155448965939336),(1387,1932092624492609558),(1388,134156593365165),(1389,111834825621627466419028018),(1390,91281500304240868482957350),(1391,119310971953354),(1392,11437499272096421175334),(1393,932356186828841099),(1394,134156190752941),(1396,1292580927314640918),(1397,1040449725315334286),(1398,4381461043096104420541146531512456),(1399,13577348635934797389889),(1400,114363101437967),(1401,114363102478351),(1402,1094495119531794579),(1403,132505581248714),(1405,1121528812326559913),(1406,851282596369686674),(1407,113812741644303),(1408,16175161520),(1409,17531416866987303042629638),(1410,13355924648406880313355),(1411,8523368657784717525126),(1412,1040450275608486038),(1413,1121523315305160857),(1414,11584848044703789326362),(1415,100067437764751),(1416,1121530463137489065),(1417,114363101986951),(1418,12618090910408166268950),(1419,5903674262249538740366),(1420,118761685926095),(1421,1094495120471548111),(1422,132505782657231),(1423,136903694680245),(1424,66496823744058005491163275),(1425,133605428265141),(1426,133606502006965),(1427,9039769388963176186008),(1428,1121523315305357481),(1429,1099010266178748593),(1430,75263602214811197378969750),(1431,931005870027791523546487750760),(1432,116008611299462),(1433,116009685147786),(1435,32038674276311596202786826),(1436,711652309847171095),(1437,1094503917571096746),(1438,968387732626915470),(1439,968387729405624455),(1440,1842004685268148230),(1441,213309618290737),(1442,1824007878944710662),(1443,96718788228419618550841369),(1444,222105711312945),(1445,32039412254177976394047494),(1447,134155184021661),(1448,7674741838959682371724),(1449,106115557032093),(1450,8597119583838905966732),(1451,14765400237),(1452,1121529913046163637),(1453,1085497266528559277),(1454,869296444989079705),(1455,106115288629401),(1456,38883813485617791311710777597212483598),(1457,120410080534685),(1458,1044962121573064870),(1459,15638126742),(1460,1445686270402904102),(1461,968388282986668167),(1462,11142878382641000087566),(1463,963870386017198219),(1464,1896072624640639014),(1465,11806492730053185994784),(1466,1499194),(1467,1121523865061097589),(1469,132506923630768),(1470,224308023312483),(1471,12322906976431257542726),(1472,972895730300936330),(1473,133605092409491),(1474,711654509138894875),(1475,136905507045564),(1476,8486321992267675230262),(1477,435806883542358030672054009992),(1478,10551803340134145040398),(1480,1058466873409249419),(1481,13577348635934797389872),(1483,132506655146153),(1484,132503232192657),(1485,7969714099905612644497),(1486,7969862718693315870865),(1487,869298093518282912),(1488,1121528814205984944),(1489,132505111339181),(1490,136905036882101),(1491,1896078671618916402),(1492,134156593750204),(1493,9187577554022981533865),(1494,72544183090852946040463403),(1495,1121516168547033234),(1496,1630362445917470779),(1497,133606435250393),(1498,136349643120727),(1499,1771076599854733115409),(1500,136353804386393),(1501,128107601912018),(1502,136905640738984),(1503,66497856829283426775498896),(1504,132504104632497),(1505,1121502422503882920),(1506,13208386729564038815782),(1507,133605428207773),(1508,111611974221965),(1509,106114953126033),(1510,7969822190145161461783),(1511,65288783476248604570755208),(1512,927841589400092687),(1513,1049439878985752724),(1514,111611974123661),(1515,1581110),(1516,136905372827855),(1517,129207314800782),(1518,13208337187767973437495),(1519,136905507012792),(1520,1062978719843827884),(1521,4427691511730084937772),(1522,113259362263121),(1523,9150639029324163661929),(1524,129206508961931),(1525,8634098664021563957402),(1526,12618662937388286410774),(1527,1360118426768850985),(1528,13355924648408021327914),(1529,1117025764669620397),(1530,1099011914909573335),(1531,1094495120471548039),(1532,990912328102273181),(1533,1117025764334076084),(1534,74962330121231250302075052),(1535,16711819448),(1536,1080950781651591198),(1537,120410617364555),(1538,11437499272096421175318),(1539,8523382168583599734931),(1540,1035941176207327271),(1541,32342123274879159081623569),(1542,1121530463204606105),(1543,12953559208),(1544,1121528813870252205),(1546,9187564043226314096808),(1547,119860592730187),(1548,1121514516997415062),(1549,1630433370859986986),(1550,1117019163639873575),(1551,1085495067438088337),(1552,133605361377430),(1553,133606300934359),(1554,133605361377489),(1556,11437373169657520111647),(1557,747734221765796387574675292166),(1558,869298093987987513),(1559,1085485721656361110),(1560,11437247068317056942099),(1561,1819518574713471015),(1562,968358042658816138),(1563,118207768879242),(1564,134703060787329),(1565,13824679951),(1566,1072094762045709458396279881742),(1567,8486484144393913065499),(1568,132506923630799),(1569,8892051303590754631820),(1570,14429659271),(1571,594274090083926924079702065292),(1572,1121498024121827481),(1573,133605831098419),(1574,12322888959833724805134),(1575,3383424),(1576,576496490458316832),(1577,91284894117785883143143462),(1578,12685107368),(1579,1842038771873669164),(1580,114363102445583),(1581,1094495670428459155),(1582,1040445877024596103),(1583,1914089222441812010),(1584,1058466873409659027),(1585,435803256506617749804300730504),(1586,1751932692720738310),(1587,1121530463808970936),(1588,1121529912375124149),(1589,1751930493697449994),(1590,1085496718316142761),(1591,16174678189),(1592,7896102779939697385618),(1594,11142108172536653242382),(1595,113809185423495),(1596,224307486441571),(1597,3408000),(1598,576493741612089370),(1599,3539072),(1600,132506923532405),(1601,136905506914492),(1602,1630427866926506043),(1603,891425031574052344718489354278),(1604,1085495067438227601),(1605,1396182408629731369),(1606,767614100285683726121861111835),(1607,17833574498879822037737478),(1608,7504788693721075031186426613301288),(1609,1121529913650503862),(1610,13355951674954057474093),(1611,132506990731430),(1612,8195009592078595304595239553302568),(1613,222653185146895),(1614,1360119526280503334),(1615,950361788171845811),(1616,132506923434160),(1617,133606435250342),(1618,2351232),(1619,1918659564041710747663),(1620,576477796478664718),(1621,1058470171139195019),(1622,129206173704365),(1623,136905372598448),(1624,16107307057),(1625,1414189110893436978),(1626,1085466478122434705),(1627,15839207605),(1628,62871780292669494613074056),(1629,824242854582894726),(1630,16712097976),(1631,7969822186296669536401),(1632,91280688606980219370397710),(1633,1094503917570941109),(1634,132506990731409),(1635,576496490458251296),(1636,1639371844329496620),(1637,132506654736529),(1638,936862535235256395),(1639,127558852747430),(1640,1010270902122921203043815292947),(1641,9187559541273404022956),(1642,136904701313177),(1643,136904701304985),(1644,66496823753066854013345931),(1645,1010267275345448851108805279782),(1646,10551947481162623221791),(1647,2398310943702980378639),(1648,109415461452963107158966287),(1649,65288746582760457151651976),(1650,9150404801458388541468),(1651,1085494517682217105),(1652,1121528813870096557),(1653,576519580135342106),(1654,1824007878944710671),(1655,16712106168),(1656,1121528812259319953),(1657,10588822942266880737311),(1658,1121530462130839705),(1659,136903694655641),(1661,32039965665507386935296006),(1662,8560329705972183736487),(1663,1765467134257324038),(1664,9150404794861318774800),(1665,792356585258722914493996171296),(1666,132505111232681),(1667,130305953980587),(1668,136904835498156),(1669,927847086018789391),(1670,129206508986507),(1672,1121528813870317752),(1673,8117346603139205382289),(1674,134702188298408),(1675,6863008500583537827867),(1676,55617266144289887205113992),(1677,8117382631936224346265),(1678,62870378371646739346210952),(1679,1085494517749383337),(1680,129207314882767),(1681,65288746528717261354746001),(1682,65288783476248604570755222),(1683,1878051077896093722),(1684,132505044066449),(1685,102814874558598),(1686,65288783413198209518993543),(1687,62870046285209169762017416),(1688,55616823422429918951276689),(1689,9150512902143969075257),(1690,12684951709),(1691,129757070459037),(1692,111829881506892948957519927),(1693,1824007880823758854),(1695,4243142995755611013126),(1696,12765628834200420605963),(1697,98967926169768),(1698,13208386729564038815799),(1699,133057081778349),(1700,1099010266178789557),(1701,1080992565912535083),(1702,8855473044873370263623),(1703,9150566947541339070491),(1704,465519862336850895076083253388),(1705,1040450825364299918),(1706,8670987648569691291786),(1707,1085496717980680364),(1708,129207784562827),(1709,1819516375354712104),(1710,1080994214576455824),(1711,7121271971551621914777),(1712,4219251282054372757650022564184198),(1713,168777115385871),(1714,129754788626600),(1715,85764121813017),(1716,55616380669045303061651592),(1717,56825306493165181198278796),(1718,120410617389210),(1719,7674566194725924225164),(1720,757653760826863226768471777298),(1721,1089990971020722322),(1722,9150675064176684843194),(1723,1085496717980704954),(1724,132505983754416),(1725,132505044336838),(1726,8634058125027579117706),(1727,1085481322938507406),(1728,936862535571259531),(1729,118208171532426),(1730,93696215650149293718151206),(1731,1094501717742649559),(1732,1121528813870399705),(1733,65287897919939227067498632),(1735,12765561280206010277919),(1736,86871620321313),(1737,4722884447410435317786),(1738,716152614832693382),(1739,8707921659766498492554),(1740,85768014356507),(1741,105563720744993),(1742,26297162157915291007500302),(1743,12765664862997775466522),(1744,9150638968851158327395),(1745,65289927079803932852248712),(1746,16107700353),(1748,1085497267334021288),(1752,1121498023584923801),(1754,9187523502581048844417),(1755,13356532639856348422186),(1756,8855274888140710928435),(1758,75264192533143952133660801),(1759,129757137436840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220c6cd85eb0b59 0x23740858da5037a 0x1682165c2cb0376 0x15242358dbd196a) (w 0xb2c46e8da5037a 0x17ae08585ad1106 0x285a2f8c31b03e1 0x206c2b786410a0a)) (q (w 0x320c305841710ee 0x2ac41d488170fa6 0x20540f88c39145e 0x23746d2853f0636) (w 0x1ebc2f582cb0912 0x182e03788090216 0x182c2f881bd1b69 0x17c616588dd1b4a))) (q (q (w 0x182e23b8a3b0ff9 0x20243aa83dd09ae 0x6f44ad88df1036 0x69432088d911ba) (w 0x122403785f111de 0x17c608587af0bd6 0x104420b88ff102d 0x17c603788090be2)) (q (w 0x1f4c19082bd1431 0x2ac42fc87810f86 0x7c461c8dbd155a 0x256c46f881b0be2) (w 0xb2c24488dd037a 0x42e08587af0bd6 0x23746d285491261 0x104430588048913)))) (q (q (q (w 0x25645238cad0a06 0x1bc40481bd16f6 0x42c2fd85c709de 0x206c16585d703e2) (w 0x23742a484890ba2 0x22343fe42cb9b4a 0x2054282880508ee 0x17ec2e381bd153e)) (q (w 0x17442898da51036 0x205c20b88dd0912 0x202408584ef0596 0x2a0a037c3f500de) (w 0x2bec5de410b989e 0x166c2fb85ef0afe 0xb2e03681a4837b 0x25cc3ea88c50f71))) (q (q (w 0x6ae23b81aa87eb 0x12c20dec5490379 0x11940de448988ee 0x1f4c3768798837b) (w 0x1fc22f5c06f0fc6 0x241438545f1837a 0x7141e845f98b5e 0xfec29243d181ba)) (q (w 0x190e47e87508c17 0x1f72322c6010ad5 0xa542c846c19a66 0x42c47e85de8e83) (w 0x7144d445df8ea2 0x1d5636984b0838b 0x1b140d384a90895 0x22365048c7a900b))))) (q (q (q (q (w 0x12c244cc07f034d 0x110e26b81a70886 0x1d4244dc4690b3d 0x1c8c63f48dd9322) (w 0x23be012840e91c7 0xaa60f681ef0551 0x23fe2f78b270bed 0xc4a498c9570ea1)) (q (w 0x1344466495584ea 0x256e146810a92b3 0x256a4b4c46712ed 0xb94310495b8c2a) (w 0x25ae0f78cd28c43 0x321a29cc2190a71 0x1b143a74973860e 0xa04297884892ef))) (q (q (w 0x115a424c59f0b36 0x18124c8c529161e 0x22422b4a0998aa 0x237620b88dc9417) (w 0x138627080c70915 0x266250bc41709ad 0x3b43828c050bba 0x241436786e30d0e)) (q (w 0x287a2eec4770dba 0x1b7627689b1090e 0x2c0b68467011d 0x5b622884590dba) (w 0x11640b6801f1361 0x136c3d3416d88a2 0x220c4188b3911ae 0xe040c683af0276)))) (q (q (q (w 0x229c3a8413b86fe 0x9fc5d6897e8dbb 0x4ec36e86e384fa 0x82c10f85f51006) (w 0x101c20289b103e6 0x16d43fe811908ca 0x2cec4bc84ed17d6 0x13c3e182230806)) (q (w 0x24028808b0106 0x1ac228816d000a 0x25dc35f413b88b2 0x17d622e86b082db) (w 0x1b761ef8ad70e9d 0x115a46bc6c7030d 0x1bc63d497f87fa 0x24c6498855c9433))) (q (q (w 0x287e3ed832d0f99 0x28a640781550fb1 0x31fa515c5ff09d1 0x16945f949d393a6) (w 0x296615e885494ab 0x17c2538c28d04f1 0x124c23f4a8394f6 0x15a223fc4af0962)) (q (w 0x1822249c60904ba 0x1bc471426d84da 0x329443b48e3877a 0x2a2665281a490ef) (w 0x1922558c4231955 0x76c5cd4ab781ba 0x3284114888e9577 0x2afe119899e957b)))))) (q (q (q (q (q (w 0x4e2560c0ff1975 0x31b2566c1350816 0x58c0c74ad78502 0x2be61fe85f695cf) (w 0x3032593c06d09b5 0xc4a59ac34f0bae 0x7840544b398656 0x3b457484fe969b)) (q (w 0x2dc65b8870a95d3 0xab22fcc5050bf1 0x20520ecc26703b2 0xf7c244426791d6) (w 0x23ae14687a68913 0x204640881d71019 0x1d3a0ebc1d70f39 0x11dc4084b7980de))) (q (q (w 0x8bc54a48118b62 0x22b645687f6971f 0x366c44181671641 0x2f9440c4b958376) (w 0x6ec04f88829737 0x20bc6c88b26975b 0x2d825dec19b0ed2 0x2d863ee87a7128e)) (q (w 0xd061a085d318cd 0x12ba2e9c8fb1a21 0x136c3d74be581c2 0x2caa5f5c819105e) (w 0x9c4f04bf38ba2 0x17e43f54027841e 0x83e03787e70fca 0x21aa2fcc1e30151)))) (q (q (q (w 0x21c3b247eb96d2 0x2da6459883a93c3 0x352a606c4f31b35 0x304e13f827d051a) (w 0xf62613cd6d1b35 0x30e60f0829f06a2 0x29b230ac61516e5 0x74c66c4a6d8546)) (q (w 0x20e60e0883896e7 0x218a5b4c00516d1 0x76c62148638c22 0x265630989949887) (w 0x5c2424c6131091 0x1bc1e541718c26 0x184450d43cb877a 0x184e0378a668c23))) (q (q (w 0x1dca4e6c06f1399 0x40c60c477380de 0xb4603782d09437 0x462533c69b0ff9) (w 0x14c0dc40b98172 0x252c3d14c1996c6 0x2a4654884469297 0x2daa633c51907cd)) (q (w 0xde45154b6b88ce 0x146a98b8086f3 0x23443a38a1507e6 0x156c383827e942b) (w 0x194c33a82969457 0x19d61d08b22852f 0x205440d826716e1 0x248440888229647))))) (q (q (q (q (w 0x359c3c04811911a 0x1dfc06e87c09047 0xcc406e866896e3 0x31b63d78781103a) (w 0x5ec0bb80490331 0x1fbc0aa87ce82ef 0x55450b4c738f52 0x31b663687c2942f)) (q (w 0x1f0c3c08ab70fa5 0x171255bc7af1012 0x5ea652c48505aa 0x3744364cab809e) (w 0x1c6265ac7c30f02 0xc541898cbb85c6 0x6ec0ca8d9a99a7 0xa5614a85de99b3))) (q (q (w 0x206440e883f165d 0x252c3db45df9006 0x287e50f87b8965f 0x1f243f4832d1055) (w 0x343e1fd85a099f3 0x9ae641826b13c9 0x155c386c70d088d 0x34f607c8d689a67)) (q (w 0x1eba6a9c4cd1b45 0x1fc3fb4c3b9876 0x3e40654d678f6a 0x5de0bb81928197) (w 0x363624382d50b81 0x13b20c3c3df030d 0x13ec2b64da5891a 0xf7428f44fb8ace)))) (q (q (q (w 0x7f4035858b08a6 0x162e22d866f10ce 0x1af618a86bd0961 0x12b26d3c3b91105) (w 0x35343fb4dab9772 0x1f1407687b09a9b 0x36be1dc87ae9b5b 0x1e643f181cb0ed1)) (q (w 0x29ae2148a6a8397 0xfa42328d8115ed 0x2b9e0688ae69b03 0x2cb26d9c0c305bd) (w 0xd2425f84bd0a46 0x3b44c445238206 0x2504414498987be 0x13e24a0c7e70f8e))) (q (q (w 0xbe409b4a97952e 0x2e143c74b2d827a 0x5263cb87d10292 0x26823cbc57f12d9) (w 0xe1c3ee4b858ba2 0x18b44024db58f26 0x36ee11e89fe900b 0x26626dec2a11a3d)) (q (w 0x2484345895d0e3e 0x1dfc19587e08e3f 0x345e68b87c09b83 0x349a6e1cb8503e1) (w 0x105c50c8b79100a 0x117c3a0480580fe 0x349e14685908e83 0x37163db84c70ee9))))))) (q (q (q (q (q (q (w 0xe1c2378c4b18f9 0x1d3c370814b11e2 0x115c0298b0691e3 0x187a452c85d114a) (w 0xc8c1948b43193a 0x8ec03b866e960f 0x30c60738c309897 0x85610d82150a39)) (q (w 0x32ba249c57d0925 0x20e43e94c9d88ca 0x20e63cc87af0fc6 0x320c4668b8505ed) (w 0x2ecc5c08a6e85ef 0x4aa5c0c50d07de 0x29a41054caf9272 0x181c657848112fa))) (q (q (w 0x14ac47981f10baa 0x29ec1f785410f2e 0x7243cc47978806 0x1f520e4c7810fc6) (w 0x1f1a479c7d70a0a 0x8f4433497d9712 0x32be362844a9713 0x13626e3c6670485)) (q (w 0x3726037806b0b5a 0xc4a17bc26b05ed 0x1bcc62b8913094e 0x1d4442b851d0a16) (w 0x3512253cc7f0d0e 0xbf40ca4c578a62 0xbf6004805f01aa 0x135a6e5c3b10fc5)))) (q (q (q (w 0x164a6e6c47702aa 0x1aec20f46438c86 0x1c8a20fc43504b2 0x42a35dc28b00da) (w 0x204463d4dcf8502 0x1dbc03687b49023 0x33de2688cf68edf 0x1c67b895905b9)) (q (w 0x374635d8c7e92b3 0x3fc1da8959063d 0x2ffc01349598692 0x256410182090692) (w 0x1ed463281c4804f 0x1f645a383b91686 0x18b4352828d0f0e 0x1bc5bc8c7f0216))) (q (q (w 0x26a20e2c00d0762 0xe1430f8daf18ca 0x20645a383370e92 0x341d8806f0f02) (w 0x1ff46e58b75038a 0x1a945bc862d004e 0xed41d8806f18fe 0xec41dc85ac838b)) (q (w 0xc7c2a7894c92b3 0x26fc00e82a71212 0x15243b289e103b2 0xec40038c9d07da) (w 0x7430c41d9876a 0x7661dc81d88a9f 0x76230cc4cb0219 0x18640e241d988ca))))) (q (q (q (q (w 0x9c4ac41c583b2 0xec46d34027838a 0x76619f8d18838b 0xcfe03284670141) (w 0x7c410183ed0051 0xee46cd81d9067e 0x6ec0e28087005a 0x275a0e2c0ff0762)) (q (w 0xcc20741d988ca 0x7144ac403387da 0x80e1d88d9a838b 0xcfe1ee806b15d1) (w 0x18660af80810371 0x24e24a6c59514a1 0x4ac1f988a51766 0x28da1f9c12b08ca))) (q (q (w 0x74c30c4959899e 0x1e04429881c9353 0x2a5c3f849bf8f86 0x2ac46aa49e1902e) (w 0x13644ab8ce0946f 0x13cc5fc4a978ea2 0xa1c19b810a95d3 0x21b405984d6866f)) (q (w 0x2d1e3a786e1029e 0x21a25bac0ed10dd 0x341c30448698872 0x3276198831297f3) (w 0x110a5f2c4c717c9 0x182a221c47901ca 0x19a223ccc110a7e 0x1bc4368c5106ce)))) (q (q (q (w 0x131c0b84ce1877a 0x5540d3433b8676 0x26e620889b89a0f 0x35b4279846f09d6) (w 0xae423a85b29a33 0x1c4438986170d4e 0x8642c385771472 0x272401f801304ae)) (q (w 0x31fc4638bc504fe 0x31ec490875110ae 0xae62828931086a 0x284a23ac97716fd) (w 0x164a388c381077e 0x363a389c5e3078a 0x15bc4af497789de 0x284e2b78c8492bf))) (q (q (w 0x27224f9c9f31035 0x2dca5bfc9ff0786 0x282a17ec15f05fa 0x206a5b9c46707d2) (w 0x201c5704c85867a 0x13cc4484807857a 0x35562658d869123 0x1eba6d3c2e90c3d)) (q (w 0x245a5dec6a1177a 0x2ef43b787c91502 0x1da45db87ae8edf 0x206429889be976f) (w 0x200c40e86a1102a 0x1e1c07087c8937f 0x1e040708bec977b 0x3b40368bea97db)))))) (q (q (q (q (q (w 0x36be3e186a10ed2 0x25ba6e5c4770ff9 0x1ba4b7c06f075e 0x20f46a24dd3875e) (w 0x265e4cb883d90ce 0x1ebc06e8acd0f01 0xec43e183b307aa 0x375617980d900de)) (q (w 0x3b46ebc3b30f5d 0x376603783b10f86 0xa6c0f882ef1ba9 0x31c26eac06f0542) (w 0x36442898acd059e 0x16545db85270a56 0xbbc1d983d50c0a 0x20540f982f305ea))) (q (q (w 0x1f0c158868103fa 0xa6c0f88dd50762 0x1bc152896f0542 0x253430243d58502) (w 0x7cc0fe881507aa 0x7c417a8dd50d02 0xac44b783b10f86 0x1bc14d82a10502)) (q (w 0xb645f9880287ab 0xf541d78b2b05ea 0x1d0a1eac06f0762 0xc841aa85590efa) (w 0x268c2de8cbd0a06 0x2e1c06180c90ade 0x25ac16c82d70ba2 0xac41d888030f86)))) (q (q (q (w 0x205c03783b3075e 0x1a1c43c83148d03 0x36f42ac80ed0e1e 0x7c4281850f0ffa) (w 0x2b642de856f1346 0x32406182b10c0a 0x1d0e03783b105ae 0x21e6232846b06f5)) (q (w 0x153440a85a110c2 0x1ff468a80ed172e 0x16dc47a89a30afe 0x205c1ea82b10e86) (w 0x25bc34087af0f86 0xb5c06480c30766 0xb5e03783b1075e 0x245c43081f30e39))) (q (q (w 0x153603783b10f86 0x153406c8dd9113d 0x1536235846506f6 0x16de41689d70255) (w 0x137c1ef84510fe1 0x1ff450380ed0d7a 0x16f40fe846f0b6e 0x15041ff850f102a)) (q (w 0x246447d854d0b42 0xf5415882d705ea 0x1a043d783b10f86 0xb5e03783b312de) (w 0x14bc0fe8ad11a89 0x153453785a1102a 0x3b403783b10f86 0x32410589a30ffa))))) (q (q (q (q (w 0xb7c6d981ed000e 0xb5c40d851305b2 0x205c34087c30f5e 0x1bc1d883af0766) (w 0xb5e1ea82b112de 0x7c46828bc100dd 0xb5c178806f074a 0x13fc3fe42df90f2)) (q (w 0x1a4431689b71842 0xb5c1c0896f06da 0xd4469843d58562 0xf540dd8823037e) (w 0x1ebc06180bd0fa6 0x2bf416c81f10f86 0xec41c983a7074a 0xb7c16b82f100de))) (q (q (w 0x143c5d581f0817b 0x3242e889e305bf 0xe4c1d28afd05b2 0xbc403783b11006) (w 0xb661d9806e8193 0x2f616b80c9017a 0x1a1c3178c8d06e5 0x171440d40c9918e)) (q (w 0x1684289899085af 0x7c42a083eb0cea 0xec46de8da90afe 0x19d46db43d580de) (w 0xa6c6d481f10ade 0x28aa2a6c06f0542 0x14bc2b7851f0d6e 0x1bdc2a685a10b3e)))) (q (q (q (w 0x9fc335866d12c2 0x25bc1ea881503fa 0x1bc1d887c3102e 0x1b4232854d8fe2) (w 0x16de3f887af0ed2 0x171c39483d51029 0x205c33a86071036 0x15bc23483b10f86)) (q (w 0xa9444d83af0fa6 0x16dc03783a10fe2 0x29c0ef80a287ab 0x7c4117854d00d6) (w 0x226c234857f07aa 0x1bc2db82a51912 0x175440d40a38fe2 0x15361ff81d887ab))) (q (q (w 0x28a2dbcc0f00dd 0x3222051c06f0766 0x1bec3b48d450a5e 0x7f443080c900da) (w 0x1bc1d887c3057a 0xfac4c885a08b7b 0xec42e2c4650a82 0x10d44d2468180de)) (q (w 0x15642ae85af0b66 0x1bec387872f0a42 0x16f406480ed01d2 0x1a0440a81fd0a0a) (w 0x1bc1d887c3057a 0xebc3e940c98fe2 0x169428980c90b7b 0xb643d7881712de)))))))) (q (q (q (q (q (q (q (w 0x17ec44040c980de 0x1bc2df8a5308ca 0xfac6448a048d03 0x1ade03784650a82) (w 0x32440d86810a1e 0x28c3f880bd05b2 0x1bc1d986b68193 0x11942fd859e85b3)) (q (w 0xa8416c850f0b7e 0xa8447a42d980de 0x119468f468180de 0x375a35bc06f0542) (w 0x14bc644876900da 0x231c37b827f1a8a 0x14142ac870f0e12 0x15bc35b881503fa))) (q (q (w 0x1bc1d887c3102e 0x28c06482d91036 0x1a044b780bd0fe2 0x1fc6eb40a38192) (w 0x313216cc06f0193 0x17943fe8bdd158e 0x105c37b86c51012 0x9fc515866d0ce2)) (q (w 0x28c05e896f05b2 0x1a042b782a1102e 0x1bc1d887c303fa 0x2022338c5150a1e) (w 0x1ade208841709d6 0x50435b80c91a65 0x1564387862f06e2 0x18042fe85bf0a06)))) (q (q (q (w 0x205c05180bd12de 0x347c22d86810ade 0x20546e987d30542 0x156a064c06f0ce2) (w 0x6ec43746b78e1a 0x7cc5cf87fd1bb2 0xecc3d789b1184a 0xb6435b84171012)) (q (w 0x15bc40b80a312de 0x205468f845b0d02 0x19c603782a10ce2 0x32633883810191) (w 0x19c603782a11a1d 0x141413f87070ab1 0x19c429246bd83fa 0xb6435e88150a86))) (q (q (w 0x15bc064881b0a26 0x205c051896f0d02 0x32603783b10f86 0xebc3e982bd120d) (w 0x181c33a85c71036 0x19c603783b10f86 0x1af42898a9b1029 0x25bc1d887c30b4a)) (q (w 0x19d6064806f102e 0x7cc3d781bf16e9 0x1ff43e189b10766 0x1a0603783b1184a) (w 0x20540fe84e31899 0x206c61287fd0d02 0x7c433884f30cea 0x16dc1d887c30afe))))) (q (q (q (q (w 0x105c404846b0822 0x28c4b7845b0d6e 0x138e064806f102e 0x3764338c6ff0fa5) (w 0x14a43fe83af03e6 0x144c35e8815147e 0x19b42ea88a11036 0xa0414d827b03e2)) (q (w 0x1f0c271860511ea 0x25bc1fd85b70762 0x1014064806f102e 0x11bc6ec84b089c7) (w 0x21ec0f885d50b86 0x1ff41ef8bdd0a5e 0x1b3c37b88090bca 0x28ac40d866d082e))) (q (q (w 0x20540fe86bd04fe 0x28c05e896f0a1e 0x3241d887c3102e 0x2a6a294c4e300de) (w 0x19ac4b085590a06 0x15042d0828104f6 0x3241d8881712de 0x138e29484e300de)) (q (w 0x25b440a8a331079 0xa041d887c3102e 0x7c4592881b12de 0xb64271856f0536) (w 0x1bc06485b70146 0x16bc15e85bc8a53 0x154c30285c70b87 0x206c294845b133e)))) (q (q (q (w 0x7c43358921164a 0x25bc140829b04f6 0x15bc1d887c3102e 0x3242db82d909c6) (w 0x15bc47a806f0146 0x28e05182d909c6 0xb5a064c8bf06d9 0x138e23785030b56)) (q (w 0x1da2294c3a112d5 0x1ba2a9c7af00da 0x171c4cb45ab9796 0x16144b183430642) (w 0x20f433589610ab2 0xd0e2ed88670a0a 0x29ba2c2ccfd0a4d 0x154c3b7886f03e6))) (q (q (w 0x1ebc4b783b103be 0x6ec051806f0766 0x26ac0a388a28bcb 0x46c06e85e50f32) (w 0x144c1d987af12de 0xebc3e9881b057a 0x228c5c645e580de 0x7843cc8553028e)) (q (w 0x6ec2f2878103ba 0xaf41d987af12de 0x1bc1d787d31036 0x51c46788088bcb) (w 0x7c41b989d516ae 0x161433585470d16 0xd0c2a9881504f6 0x25bc1d882810b56)))))) (q (q (q (q (q (w 0x144c1d987af0a52 0xebc3e9881b057a 0x22421a1c0a300de 0x50440484f304da) (w 0x26ac1b989d50f32 0x1a1433f862d0d16 0x7c43c080dd180a 0xf64190835306aa)) (q (w 0x206c15e85e50686 0xebc3e9852912de 0x28c03783b30f5e 0x132c38287fc84db) (w 0x1c242f786cf0986 0x15bc23785590a8a 0x174444b85030a1e 0x1ebc13688d3170e))) (q (q (w 0x1bc1d980bd12de 0x1bc1d887c3102e 0xd0e5eb806e84db 0xb7e46985d105bd) (w 0x3512294c4d113b5 0x14a440a850515b6 0x18b448289ab0f02 0x1a3c348868d10ae)) (q (w 0x144c3d782bd06da 0xd4c16f83b31036 0x205c3e981f10f32 0xe941c080bd12de) (w 0x9b41d383930742 0x352205ec34300de 0x2f4401426d8baa 0x241464840a38146)))) (q (q (q (w 0xb7e1d78be0817b 0x159c2b48411157d 0xe4e277871e8687 0x350c2b485450a21) (w 0x17ec2ff83d90452 0x28c03785d7119a 0x8a41ec45298be6 0x1bc2be85fd03e2)) (q (w 0x2e3c0f845ab8146 0x16ac30483a5074e 0x2a9c2f985290bae 0x14a6268806f06aa) (w 0x140c2b4857d1a11 0x24841b985af0466 0x206c32082bd0d16 0x2c7c4668147171a))) (q (q (w 0x1f4c3d785530f32 0xebc1d983b10f86 0x7740f081bb0146 0x17cc2e38aa70a52) (w 0xdce037835509a2 0x171c19085031249 0xec42f785f71536 0xaf42a2806f1652)) (q (w 0x1f4c0518c931036 0xecc3d780dd075e 0x1e0403783b10f86 0x26845e1452986e6) (w 0x28c0378ae50be6 0x13cc2498d088aa7 0x12ec3fe84771012 0xcf440d85b108de))))) (q (q (q (q (w 0x26ac28183dd0f32 0x18b4490851d0a3e 0x1a0c342867f10ae 0xebc3e980a3062a) (w 0x1e041d987af01ba 0x14a440a81fd06e6 0x171c03783b10f86 0xcf629785530bae)) (q (w 0x13bc27989ed1011 0x7c43cc84110926 0x1b841a989ab09f6 0xcf434285f70c5a) (w 0x206c28882bd062a 0x7f42a985d70ba2 0x1ebc06e8529102a 0x28c1d887c30fa6))) (q (q (w 0x1e0403783b3075e 0x2acc3b7433d86e6 0x350c12f840b10c2 0x145428885690466) (w 0xec43e187af01ba 0x7c4051857d0f02 0x70c137425f80de 0x26ac3cc83d709e6)) (q (w 0x140c2d7872f10ca 0xaf412f88151536 0x17a42e886091036 0x15f420185c70bda) (w 0x28c0f883a515ca 0x3741d787d3067a 0xec43e183b30f5e 0x70e1b9878100de)))) (q (q (q (w 0x1bc1a685d70c19 0xc540f98cce84bf 0x14442d7872f0d0e 0x206c16f82bd0a06) (w 0x171c2f485d10bf6 0x1ebc06e87d319de 0x1e041d887c30766 0x70c1a981eb06e6)) (q (w 0x28c1d7833d04be 0x219452b44fb80de 0xe9c2d787990e5e 0x28c16f86090a06) (w 0xaf41d987af01ba 0xec43e183af0fa6 0x2a1c404452980de 0x28c281855f09ee))) (q (q (w 0x1fc227bc7fd1036 0x20241ef846f10b6 0x1b4c58a84af0e0a 0x20540fe83150d0a) (w 0x2be43fe84f70a4a 0x206c15e85290996 0x130c2e385e90ba2 0xecc3d780dd0fa6)) (q (w 0xdcc3c083b10f86 0x97c0e1835303d6 0x1bc05183af067a 0x225c40d437389f6) (w 0xd4c1b9860c89ef 0xcf4037825f0386 0x6ec5318d908387 0x1bc51281c284bf))))))) (q (q (q (q (q (q (w 0xcf603f8d068387 0x111a1b9c12b13c9 0x231c361827b13ce 0x116c140872f0e56) (w 0x31043f882d912da 0x28c2bc8b010a82 0x1f0a27dc1c31006 0x2ea42e383b10b86)) (q (w 0xa6c0f88b251036 0x1bc4dd85b71602 0x70c40180a30af2 0x140c1a144fb89f6) (w 0x116c3f882d909f6 0xa042a0896d1882 0x200c05185791602 0xa6c16f42d98386))) (q (q (w 0x200c2bc806f1602 0x2c0216fc0a30386 0x200c0518c0f0542 0x2f021a1c06f0386) (w 0x14441a18b01164a 0x200c2bc82d905be 0x1be03780a30386 0x206a051c4cb163d)) (q (w 0x1fc54441c39706 0x3843c042d980de 0xd0e03789ea85bf 0x209a27dc06f0c85) (w 0x106426b452997ce 0x53c221441982a6 0x154e51084468887 0x296415e827713a5)))) (q (q (q (w 0x235440d45ab80de 0x16de1d98c3a8b63 0xb72240c4811035 0xb3440d42dd8b4a) (w 0xb3e167881a859b 0x206a2dfc5bf1035 0x143440d45c18b82 0x170e2d285d88a1b)) (q (w 0x144a2eac8851035 0x16ec40d45138b4a 0x16d62da881a8b77 0xf1a1e6c06f0799) (w 0x169416d43c780de 0x123e2d2848e85b7 0x179a2e8c5d11035 0x1bc2f145d980de))) (q (q (w 0x12362d2848c8bc7 0x206a248c5a50921 0x121440d4487890e 0x16e62dc881a890b) (w 0x16322c8c06f0b21 0x1bc2c7458d80de 0xb5616a881a8b1f 0xf22169c2d31035)) (q (w 0x1bc2c943c980de 0x136603784d88b27 0x206a26ec06f09b9 0x169428845e592f2) (w 0x179e03786688a23 0xbfa2f4c06f0d45 0x169451d42ff8b4a 0x17f6426881a8bdb))))) (q (q (q (q (w 0x1be22ffc06f189d 0x1bc63f460d80de 0x190e037870a8c83 0x1d3a334c06f18f5) (w 0x1bc3a8466b80de 0x19d603789ac8cdb 0x1ce22f0c06f0bc1 0x1bc42a467f80de)) (q (w 0x1a36037886c8d03 0x2a4a347c5a51479 0x169454346918b4a 0x1ade2d28a8a8d47) (w 0x1d4a35ecaf51035 0x2c6c40d46f980de 0x45e2d281168df7 0x206a383caa91035))) (q (q (w 0x2d6440d46f58dea 0x1c2e03788588e13 0x206a386c06f11f1 0x1bc4c6470f91a6) (w 0x1c7e5fb881a8e3b 0x206a394cbf51035 0x294c40d472b970e 0x1ce603788528e5f)) (q (w 0x2ff23a1c5a517f5 0x2f7c40d474f8b4a 0x1d4e569881a8ea3 0x31f2230c4611035) (w 0x309440d476f80de 0x20b6610881a9007 0x14ea41eca7f1035 0x308c40d453b80de)))) (q (q (q (w 0x214e037893e909b 0x206a42ac06f198d 0x233440d48599906 0x218665e881a90b7) (w 0x206a436ccc31035 0x277440d42c98592 0x21e6649881a90df 0x79a2e6c06f0b99)) (q (w 0x2cec40d41e780de 0x220662d881a90f7 0x206a442c06f1385 0x1bc4e448979946) (w 0x228e03789ca913f 0x1402462c06f1189 0x1bc4ff450180de 0x234e0378a02919b))) (q (q (w 0x206a168c2d11035 0x1bc4e348d5949a 0xe8e2d283a291f3 0x351a483c9b31035) (w 0x1bc48949178b4a 0xd8603783609227 0x206a309c5a50c25 0x16946ba49259592)) (q (w 0x19260378648927f 0x206a4a6c5a51ae5 0x1bc337412b8256 0x1d36037874c8cdf) (w 0x206a344c6891035 0x361c40d46378c6e 0x25be4ca881a92c7 0x206a0d7c06f035d)))))) (q (q (q (q (q (w 0x1bc339431d863a 0x1c8e03787228ce7 0x42a4bcc06f1b25 0x1bc1e8410b80de) (w 0x26360378c3c87a3 0x206a1fac06f07e9 0x237c40d499193c6 0x2656634881a91bf)) (q (w 0x1bb24cbc06f14b1 0x1bc68146ed80de 0x2696539881a9343 0x25ea36ec06f0db9) (w 0x1bc498497b80de 0x4ee09d881a9263 0x5b246ec06f11b9 0x1bc654416d80de))) (q (q (w 0xd061a0881a9357 0x2c8a107c5a5041d 0x22324d6c06f0b4a 0x16946d2488d80de) (w 0x9ae135881a9367 0x162a4dbcdc31035 0x2f1c40d458b80de 0x270e0378c509377)) (q (w 0x1d0214ac06f0529 0x1bc675474180de 0x27260378c6c938f 0x206a43bc06f10ed) (w 0x1bc41c49cb970a 0x274e535881a9073 0x32d24eec06f156d 0x329440d49e380de)))) (q (q (q (w 0x279e6c6881a93cb 0x23c603788f11035 0x312a4a0c06f1281 0xfcc40d49eb80de) (w 0x1e5e3cb881a87e7 0xcda4ffc06f1b9d 0x1bc6e8433780de 0x28165c0881a9407)) (q (w 0x206a503c06f1b75 0x1bc4f04a219766 0x1694037881093c3 0xbde17b881a9023) (w 0x1aea4cdc99b1035 0x1bc69346bb80de 0x28ce0378a969457 0x129a51dc06f168d))) (q (q (w 0x1bc15c44a780de 0x11d603784748573 0x2dfa389c06f0e25 0x355440d406f80de) (w 0x16962d28bec947b 0x206a526cb251035 0xdcc40d426d84da 0x18f631e881a86e7)) (q (w 0x32fa40dcd010ec1 0x148c44a4a5389a2 0x12cc20580288a47 0x11bc53e44b39346) (w 0x29662828bf094af 0x317a3bbc7770215 0x21ba531c66d0a0a 0x1f52437c3410a1e))))) (q (q (q (q (w 0x2ec2535c7d70e16 0x29ce3d887b311d2 0xadc65982ed1119 0x2f1253fc6410c5e) (w 0x2f8c2c74a878a62 0x1f546a287b89513 0xaf41074a8b8fae 0x35143dd4a938f76)) (q (w 0x2aa63998496952f 0x2a5e3f28a970fcd 0x271a559c2bd0bcd 0x1ec0d34ab7857a) (w 0x18241c08854957f 0x2b263678642958f 0x346c0f84ad1962a 0x2b6e15885c095a7))) (q (q (w 0x1362572c46f0759 0x21943204af580d6 0x2c6e08587e295fb 0x9ac39582631af1) (w 0x166a591c57f163f 0x1a72426c84d1006 0x1cb43f14b258bfe 0x7cc64b8c1c9653)) (q (w 0xedc3db80ed164e 0x1dc43f6871d0fb6 0xa6c0e58b290f42 0x15fc1828281053a) (w 0x15fc3fe88f509e6 0x31ba426c57f109a 0x26843f14b2b84c6 0xe9418d81cb0702)))) (q (q (q (w 0x18241828ba308d6 0x1904352857f109a 0x2312426c57f163e 0x23d44d0c28100e2) (w 0x205428d846b0ed2 0x27fa58fc57f0be2 0x168c3c087e30656 0x152458f840309a2)) (q (w 0x2c7e42689170afe 0x2c7a565c46b1595 0x15fc2a48acb0396 0x2c7e426891709e6) (w 0xa042fb83211635 0x2c7c4fd8ba10806 0x15fc2a48acb0396 0x245e426891709e6))) (q (q (w 0x245c30482631315 0x2cac52a49178afe 0x1f4a426c84d122e 0x245e06c85e7057a) (w 0x262e0f7839b0e85 0x2052565cc050fa5 0x268403883fb16da 0x178c29787690b36)) (q (w 0x190432188c70e7a 0x1ac462473d8502 0x291c22b88151637 0x1cf43f8846512da) (w 0xa042bf86050b8e 0x23d239ecc6f103a 0x2c7e2bf896d8536 0x1cf639e829d18dd))))))))) (q (q (q (q (q (q (q (q (w 0xe940e5846b16b5 0x23242bf873d0756 0x1a5a39ec305163e 0x1e6440a88f10a06) (w 0x13bc3fe87e31012 0x190c37b826b06e6 0x214c50643738fe2 0x144415e88f91aee)) (q (w 0x190431787d306e6 0x21342bf81cb1136 0xeac6748381144a 0xdce39e839b04c6) (w 0x168c40886b70ff9 0x15243958ba11602 0x1a3c6e545498b8e 0x15244d08815111a))) (q (q (w 0x13442f886050b8e 0x20243e981cd057a 0x220c1db87690fc6 0xdcc3958a2513d2) (w 0xdce426873d0afe 0x1ff22a4c1eb1829 0x11d435f83dd0bda 0x1b0c4048817102a)) (q (w 0x1cac2888a270cda 0x17c421f83ab0afe 0x82c002842c88eb 0x15242898c97195a) (w 0x146c22d84751742 0x7ac18285f1087e 0xeac2bf872b109a 0x190c36785a483d7)))) (q (q (q (w 0x130c26584d10ffa 0x21342bf872b03d6 0x2e2441241eb8756 0x1b446244758fb6) (w 0x23d41408b288a37 0x15fc0f58373103a 0x169642b866c83d7 0x25b40f546b78a3a)) (q (w 0x2b843d241eb8afe 0x25cc24b46bf9852 0x195431387330e06 0x23d2408c3230652) (w 0x160c40888f193fe 0x1bdc1b9857f049e 0x2a0a4b6c643120a 0x27fe5138973887e))) (q (q (w 0x28362bf8bd90fe9 0x23d44f489a10ed9 0x25b42828a0d0afe 0x213428889ff0bb6) (w 0x10fc1db8b6092db 0x17c4201859a9343 0x13bc54b852f1342 0x1f843e6839b0c12)) (q (w 0x15fc18289ff12da 0x1bdc28881eb06e6 0x25b64268b1f0c86 0x287c1c089c30f99) (w 0x26862bf8a551316 0x1ff2478c57f11e1 0x11bc47287b112b2 0x224e40586751126))))) (q (q (q (q (w 0x1e0c4498bd90fe5 0x182427788f10656 0x207c3cd87e50736 0x26844ff896d0faa) (w 0x15fc182866911b2 0x213458f81eb06e6 0xe1c47c48938a22 0x239661f879b0fca)) (q (w 0x8cc4a281d51021 0x25741b6832d0296 0x93c2c183870dda 0x1a9415e851106e6) (w 0x241437b86410c5e 0x2c7c44988e50c86 0x2a4a0eac84d03d6 0xe044a286050b8e))) (q (q (w 0x52c4cb88f90466 0x15fc18281d50fc2 0x224c288884d163e 0x756282879c8297) (w 0x29542e389ff03ad 0x20420ebc57f0c0a 0x270c4a2832d03aa 0x1e440eb838104ba)) (q (w 0x1bdc48288e50296 0x144444982bd0c86 0x7ac1b9824f0b06 0x15220a5c84d163e) (w 0x181452a85c71482 0x23242f541d58afe 0x75e18286410d4a 0xd8c15e81d519d2)))) (q (q (q (w 0x52c0f58373060a 0x75658f8643120a 0x33a412ec4f50c11 0x366440445498afe) (w 0x178c42383c88f3b 0x262c0ea87d2908f 0x21342bf814b0a92 0xcb4423414b83d6)) (q (w 0x1674297881d0fc6 0x75658f83730afe 0x15262bf8ba30e55 0x21340ea84f504d5) (w 0x13d20eac14b03d6 0x98c30481eb109a 0x1f4a0eac57f03aa 0xe6c0eb426b8736))) (q (q (w 0x7542e38ad903d6 0x216a0ebc373163e 0x1a7420185eb0642 0x20243cc86890a92) (w 0x15fc30184ef04d6 0x171c0eb8ad90736 0x7ac1b9884d03aa 0x9720a5c14b163e)) (q (w 0x21340f5814b0702 0x21dc3d1414b8afe 0x2b420eac7b90f82 0x35a43fe84c301b2) (w 0x32dc5268d3d179e 0x75e1d480370376 0x7ae3f88675102d 0x11bc23b82cf0b81)))))) (q (q (q (q (q (w 0x75c2bc85fb03d6 0x1ff4279880909de 0x6ec44180371aa6 0x26c2d041d78b5a) (w 0x3040c788330a9a 0x10c40f88b1d165a 0x242bc857f0c02 0xdc068846b09e6)) (q (w 0x35945e9409b9a52 0x26c44d859b053a 0x220c23581bb1a52 0x26e0eb85ad01a2) (w 0x75e14e80650151 0x75c0f882a31a09 0x16b423580370136 0x29a04dc1bb1106))) (q (q (w 0x292c206854d0126 0x1c1528b0108d6 0x2d7c56641eb8012 0x19c068818f0182) (w 0x1f0c39e81eb1b22 0x26c1d88a25074e 0x26e00481bb09e6 0xa9423580371699)) (q (w 0x240df80691046 0xec43e18a250e7a 0x26e3d7809b1b36 0x16740f8822f027d) (w 0x18040c683a111f6 0x208c060cb5f07b2 0xa943e1873d0f5e 0x366c0df83b1144a)))) (q (q (q (w 0xf620c6c09b0376 0xf620f5c2a516be 0x34c5af81f10542 0x5ec0f58067031e) (w 0xe9c279809b0376 0x289439e818d075e 0x17b20bdc3b10f86 0x360409f812b0802)) (q (w 0x34c5668119099a 0x2d7c06082a103e2 0x26c0dd817b000a 0x289439e818d09e6) (w 0x1ff2060c3b10f86 0x7f42f686870d7e 0x20541ff85bf0c82 0x332c52585fb0a1e))) (q (q (w 0xc8423588f511f6 0x2c0412f809b062e 0x36441d784f3054a 0xec43e1818d074e) (w 0x30d409b40c18182 0x32aa0bdc18b00be 0x2cb40c781011a56 0xa8c0f883a901a6)) (q (w 0x13cc0bd88751886 0x6ec2d6803703ae 0x63404d888308d6 0x1654477417b8182) (w 0x2cb45e78cb70232 0x26c15181f119c6 0x6ec0c6803703ae 0x17c4a1813683d7))))) (q (q (q (q (w 0x7ac43a80a70316 0x16b401b81bb02f6 0x63404d888308d6 0xb342e0417b8182) (w 0x1a4c0aa83d50fa6 0x2c7436986e113c2 0x23ec15181f116f2 0x29ec266848b0ffa)) (q (w 0xdc0eb817b0986 0x220c2d6880908d6 0x26c27781bb0182 0x26e3d7818d09e6) (w 0x7cc0fe8a6f0f61 0x5ee5cf820a8183 0x5ea0c6c00510f9 0xff4476417b8762))) (q (q (w 0x7ae2d589aa83af 0x13cc40487d302aa 0xec43e180dd075e 0x1e040cd88230b5a) (w 0xecc56887ac845f 0xec43e180e1023e 0x38432086871596 0x1e041d883af0f86)) (q (w 0x97611784f30ffa 0x30146e0811f15a1 0x97e3438640823f 0x27043fe82df023e) (w 0x16b427987810fa6 0xedc2d6411f84ba 0x12ea08fc11f04ba 0x9760508b510816)))) (q (q (q (w 0x179a117c22f1bad 0x2532135c61901b2 0xf0c403429d9b06 0x1a1c317898d059f) (w 0x5740dc806b0c82 0x9ac6c1829d0156 0x27040dd832b057a 0x1f8c0e683b70fa6)) (q (w 0x47c11785ad0f02 0x47e11781c909e6 0x187c0fa828904f9 0x7ac117c1a118d6) (w 0x231c1c583890476 0x51c32088f9132e 0xec43e188190fa6 0x95413d426b875e))) (q (q (w 0xa761b482e90722 0xb7e2838c330b5d 0xa741b68853046a 0x7ec31186f10d32) (w 0x5440cf814d03fa 0xaf40f585e7062a 0x19043178687118e 0x16ba14ec643120a)) (q (w 0xba41768ae10e4a 0x8ec311822f0de2 0x271c47c8997046a 0xa7407480e3033a) (w 0x190c4638687120a 0x1e7c117c2bd0c82 0x1f0c1de826b0f1e 0xc52135c3af0762))))))) (q (q (q (q (q (q (w 0x9ac3d7429d83f6 0x60a18bcd9b0136 0x30c41643899172 0x2b6a1c5c6f50cb6) (w 0x127438645498b8e 0x2414321447388e6 0x15fe12f83148a9b 0x19a22cac3851921)) (q (w 0xcb41e4459d91b2 0x190435283c68b57 0x146e147851a8c03 0x180e44180830015) (w 0x176230ccac90959 0x22ca33ac4ad1176 0x116c2c8468988ce 0xec406c8dc88b23))) (q (q (w 0x1a4e22c87af0206 0x1d7c13781550db5 0x2c21283b50ece 0x1b426c46998822) (w 0x220c23786990d7f 0x12d408686930762 0x1a4e06c80c50f5e 0x1a663ec895b0f99)) (q (w 0x1362349c6890d25 0x1a4c00546db98b2 0x43606284b5021a 0x1ff432186cf1b55) (w 0x11bc06c8111004e 0x446560810d018a 0x642349c9b10a9d 0x122a367c04d00ae)))) (q (q (q (w 0x9ba086c0c5021a 0x20e43b4426f95fa 0x35ec418845900d6 0x297a37ac42515c6) (w 0xec437a872582d2 0x4440868425076a 0x4463aa866a821b 0x1ff237ac1db1641)) (q (w 0x3641ee846f0222 0x436086873d8972 0x1d743b58d450ed9 0xbdc062848c8eab) (w 0x116426f811309a2 0x31408c801d004a 0xa543b4478f821a 0x12b440c87e3103a))) (q (q (w 0x220c3fe866b0da6 0x116c23780d908ca 0x43406281190a9e 0x1afc3b442958f1e) (w 0xf6235fc0d90f5e 0x22441d3806716ae 0x6ec0df82690252 0x1408982950d7e)) (q (w 0x9422c84df09ca 0x4340628119003a 0x31408c854f08ce 0x19e062848b021a) (w 0x119c5b588b30015 0x9a603384b9018a 0x19ca14ac50d0445 0x206441f86a1105e))))) (q (q (q (q (w 0x23c41d8d8108b6 0x12e4080829504d2 0xa56035810d00ce 0xa5441d840511bd) (w 0x40413484b9096a 0x109c005429580ce 0x314080829508b2 0x277214ac0670972)) (q (w 0x91c0f844279b22 0x20f4156835d0462 0x13966428427075e 0xab41ae82311411) (w 0x109c2da855f075e 0x6413488df09ca 0x101423284590046 0x43c42e84b9003a))) (q (q (w 0x12d4062810d052a 0x12d425c85ed00ce 0x256c3f1401980ce 0x12d425c85ec8047) (w 0x13cc0df8bea8463 0x144427589b103e6 0x1ac2118ab1009e 0x119c005899d1276)) (q (w 0x108c4ce801d1af6 0x36400c84811276 0x6603384b9018a 0x1164134c0c51285) (w 0x1dc214ac0670972 0x2a1c297870d16ee 0x146c3b687550a0a 0x22bc0fe86430dee)))) (q (q (q (w 0xab6320868703fa 0x1f0a213c9a709b1 0x1ebc40c8815055a 0xa540028ae311a2) (w 0x43423780d91af6 0x120428984b9096a 0x109a14ac01900ce 0x206408082ad1b22)) (q (w 0x11bc06c800b102a 0x2ccc3a384b5018a 0x642898295084a 0xab60338481021a) (w 0xab4232854f0015 0xab614a8425018a 0xab4233826908ad 0x19c14a84250972))) (q (q (w 0x1c342e389f684d3 0x1ec400e88e90eca 0x2ccc3a382690016 0x144c14a84df084a) (w 0x19c062846f0902 0x746be42698032 0x9a425c80c50016 0x19b200ec01900ce)) (q (w 0xcb46704295914e 0x6ec3678d9a855b 0x13960238458884f 0x8c603382690461) (w 0x1b403c844119a5 0x19ce1b18039134e 0x1cfc026839d032d 0x1364343806b0ce6)))))) (q (q (q (q (q (w 0x1bd40b386410d1a 0x19c3d780d902ce 0x3140868005021e 0x1a1c33941978462) (w 0x19ce320868d09b2 0x26c42038727027d 0xebc0f288a5000a 0x3640cb86890ce6)) (q (w 0x12e411887af096a 0x434002810f00ce 0x10142954197818a 0x7b433988a50416) (w 0x35e00280d70d12 0x6540318bd509c9 0x32e2203c167073a 0x49c06b840708ce))) (q (q (w 0x12d406c8197024a 0x19c11887af0972 0x3140868005021e 0x17c0ed8d6e81af) (w 0xdfa092c4670106 0x1cfc0c680590b76 0x2bd40b3839d0ce6 0x36406b84f5024a)) (q (w 0x19c11887af04d2 0x3140868005021e 0x63606c86da81af 0x35c0c6846704dd) (w 0x12e43d7826901b2 0x165c1ec40d780ce 0xe9c0bb86090252 0x9a42338883037e)))) (q (q (q (w 0x314002810f0032 0x63608680d70376 0x20c571804d1add 0x12e40c68b68809b) (w 0x49427a418d80ce 0x1d7c6c78766824b 0x205c43f87d2832f 0x20640cb806d051e)) (q (w 0x19ac32086e1118e 0x11bc0c684ef024a 0x36043d7801904d2 0x434002810f00ce) (w 0xebc4414019818a 0x136233804c824b 0x6ec02681250031 0x314002810f01ae))) (q (q (w 0x6603384b9021a 0x72033c4650a9d 0x2cbc4ad40198032 0x12c200ec7b50f4e) (w 0x227c27d86d30a32 0x2054146823d0cd6 0x1f8c40c88170fa6 0x4361dc801881af)) (q (w 0x10f4163856f0e85 0x1741c38181012e 0x18cc35880cf0056 0x189c18186350cf2) (w 0xac405686550ca2 0x95417680cd093e 0x48418882190702 0x1a1c3a685ab0246))))) (q (q (q (q (w 0x1b342e386a50c76 0x12b433f86750daa 0x3645da835d103a 0x1e043f1832b08de) (w 0x128408a800d0f86 0x137c245402b818a 0x122c21189f680bb 0x174033848d0ba2)) (q (w 0x128408a802b018a 0xae0868411018a 0x115c23483610ed1 0x12e4455895b1032) (w 0xcac01587fd0212 0x10fc3e187e30f02 0xecc0868019018a 0x3f4245402b8032))) (q (q (w 0x25c406280190056 0x64062802b01f6 0x640db88328057 0x12e425887fc80bb) (w 0x19e23780d907ba 0xac39e81b708b1 0x1b4c033402b8032 0x2cc4599869280cf)) (q (w 0x143c49d848a812f 0x4346428bb8815b 0x186400c80fb0212 0x12443fe846f01b2) (w 0x10c406280190212 0x28b423480d6819b 0x3345ed83b3076e 0x1ff422d8097015a)))) (q (q (q (w 0x42407d854f08b2 0x364598808d004a 0xac00c80c508de 0xecc2338a2c804b) (w 0x4345b784b908ae 0x64012808b0056 0x3f4062848a8057 0x17200cc0190056)) (q (w 0x660128019084a 0x217a012c8a30f4d 0x6458c402b896e 0x1f0c0fe867080bb) (w 0x23632188a1102a 0xec4002805d0231 0x140878119099a 0x133408c405d8762))) (q (q (w 0x25e1d88005021e 0x4b40ee8227149d 0x2b61d88005021e 0xaaa062c48f0255) (w 0x2d4c0c7806300be 0x77409680ad1abe 0x2b61d88005021e 0x2b409f891b16bd)) (q (w 0xec4002810f03ba 0x1a3c04640ad812e 0x22441d8812b075e 0x2360ee8063032a) (w 0x231c2248c0904f9 0xfbc33586410d8a 0x11b45cd840f07ba 0x7c461c822906f6)))))))) (q (q (q (q (q (q (q (w 0x3641ec8281011a 0x25c02e81dd0232 0x2b406981270252 0x2361d88005021e) (w 0x2b654082711069 0x197a046c3a70119 0x231c1bd89ab1802 0x23143d840cd8c82)) (q (w 0x11243d440cf9356 0xf7433589ab0d8a 0xec43e180cf0a56 0xf64140837b1736) (w 0xf64114821d01af 0x5040ee83511872 0x179c15e87a4821b 0x15408ac12b1356))) (q (q (w 0x50406c83210252 0x357406b816702d2 0x82c0a081dd0556 0xec406c810d000a) (w 0x4a408a817680ab 0xf6206bc0d90642 0x5040ee80d700aa 0x2340b48167074e)) (q (w 0x1408c810f00ba 0x1561d887c30762 0x33c34788d50199 0x1542068bcf03e2) (w 0x1f0c06b83d90502 0x4340ee814106f6 0x1741d3811900ae 0x2340b4816701b2)))) (q (q (q (w 0xec4002810f012e 0x2745e781f080ab 0x15e0ee83d907ae 0x27609683d3013d) (w 0x15404e80571add 0x434024804f03ba 0x17404b808d074e 0x3641d88005021e)) (q (w 0x15e2a5889480ab 0x7741a882a1149d 0x12ec27980c4811b 0x13345df813f0802) (w 0xa9414d81f101a6 0x25e5a981dd1abe 0x27c1bd80d70f85 0x63c0a0804f02d2))) (q (q (w 0x2d7c14d83af00c6 0x2d4c04b8129025a 0x77402e8055011a 0xec40028119021e) (w 0xc4a02ecc3500ab 0x38464e406384be 0x1e640a389e2811b 0x6ec1d881df03c2)) (q (w 0x27646489f0812f 0xac4256846f09ed 0x38433585e70da6 0x33e2a98448819b) (w 0x1464297852b0f61 0x2f9448981f307ba 0x1a1c3ba8331011a 0x371433586d30c82))))) (q (q (q (q (w 0x42a046c5db0f56 0x8f449840d78616 0x27e400c8b0881c3 0x2c02087c4cb021b) (w 0xcb41e681158502 0x48e07681108243 0x2cda092ca7b0219 0x81c4f9418184a6)) (q (w 0x65e2868a36831b 0x1bea0dbc50d1429 0x350c65041e19a42 0x143445a886d128a) (w 0x8a626582f6843b 0x1f8a118c1410d19 0x37c26e4269875e 0xc841a485ad0f02))) (q (q (w 0x2a7206fc7af077a 0x22342f38ad10b8e 0x1544157893084df 0x11bc16882d6851f) (w 0x1dcc0aa859d14fa 0x143c269843f0f4e 0x105c11e828f0aa2 0x11ac2cf429b8772)) (q (w 0xe0409586088543 0xa240b680c90ffa 0x134c15087e90b12 0x1f421f8d0b13d6) (w 0x15bc320862f0cde 0x227c14088dd04ae 0x1f9414d87bb03fa 0x5b620b823d051e)))) (q (q (q (w 0x32ea147c5410a55 0x13fc18a8c290076 0xa6e43286870d36 0x95c14682871471) (w 0xb465108a44858f 0x270a181c0051409 0x17fc34e861519f2 0x1fdc360895a86bb)) (q (w 0x190403f872287a7 0x103e464895a880f 0x1dc30b4431877a 0x104635407d80fa) (w 0xedc3da443d85b2 0x9fc1b287d9087a 0x2c41728b4300fa 0x33e4189830f0e5a))) (q (q (w 0x10c43e48a811056 0x229c32188a107a6 0x10c61de835d0cda 0x1ff421ec0d915d5) (w 0x11b60e98b168893 0x42c03c82750535 0x124607684d90c82 0x127e0c18ced02b5)) (q (w 0x16fa25bc3d5120d 0x1aa2272c2b10b8e 0x12ac26b803b1186 0x11dc26289af0a76) (w 0xc4445e815a89eb 0x14ae5b38a508623 0x13da291c3490a45 0x3b426c453b890e)))))) (q (q (q (q (q (w 0x2f6c19f899c8a97 0xa5614a887e867f 0x229c4938cdf113d 0x3e44d1454f8cda) (w 0x162628288268aa7 0xb3a2cbc38106d9 0x6e4035898d078a 0xe9c61c42cf8376)) (q (w 0x32e24280ca8b3f 0x16fe3e48a8100c5 0x152630685490bcd 0x80a0a4c19b0291) (w 0x2402a42038336 0x186641187ae80ab 0x2e32062c0c50915 0x1f343c8863395fa))) (q (q (w 0x280c3ac46358f4e 0x18cc501875e8c77 0xa2c38e46338c76 0x18cc3ad87a50f16) (w 0xf2a319cd9b0c6a 0x231c0d2863598ea 0x2de4320862d0d4a 0x19462128a5e8c77)) (q (w 0xed41d8806b0c65 0x197e21288328c67 0x194432f80830c65 0x13c32f46338772) (w 0x2332319c633009f 0x20c3714651828e 0x36bc3d7467180d6 0x180c44881be8ce7)))) (q (q (q (w 0x11c0418009000a 0x19d60dd865f0116 0x109400c888b08a1 0x2b4220467f87d2) (w 0x22c04186711802 0x109433f84ec815b 0x35ec1ff85a08883 0xfd414080ad08ca)) (q (w 0x197c0358641118e 0x4ea056c4250c66 0x26cc31980ad07d6 0x109427584410012) (w 0x2ed41c487ae815b 0x100446f8d8b0efa 0x19d403583ff07fa 0x18cc00281190ffa))) (q (q (w 0x244d9865f0116 0x13cc276846f0882 0x19ca08cc42509d6 0x79408c8d7b0276) (w 0x22c04184f3075e 0x18cc3fe86750cbe 0x13ac22080091366 0xcfa056c0ad084a)) (q (w 0x1ebc3e1867308ca 0x26cc23780ad10f6 0x19d422087fd09da 0x197c04180510116) (w 0x13c31984250012 0x20e15f8314809f 0x2b60278c610015 0x9ea08cc48109d1))))) (q (q (q (q (w 0x2f1209dc28b00e2 0x145c2c741e58b4a 0xcfe2ff889f0e36 0x213c0c385c715c9) (w 0x110620d8b04884b 0x145e1b6804106dd 0x1f9a2d2cb6711bd 0xcc43bd4633930a)) (q (w 0x2744056465f8ff2 0x19c61f5801a815b 0x662230c50d08c1 0xdb233ac0650756) (w 0x22843178c050782 0x19fe15e86430c82 0x19aa344c2b914c5 0x1f22349c3df195e))) (q (q (w 0xa8c68f46a99b72 0xccc17283c88d7f 0x5543e642c38586 0x186c07943338fc2) (w 0x1b3e06e850081e7 0x1b6e080802d1659 0xaf4570811d0629 0x274c38f8d60823b)) (q (w 0x28f428784cb1006 0x2ee05d812b0716 0xec43e183bd045d 0xec41af83d68dc7) (w 0xbec17785c086bf 0x8d411d88be85f7 0x1904317836f119a 0x20244bb817686df)))) (q (q (q (w 0x1b8423784850902 0x1ebc559866b05f6 0xe7c1ec82f90fa6 0x20741af833103e2) (w 0xebc3c087af01ba 0xf641eb8a5c85f3 0x2d5420588de85f7 0x2acc05d84670152)) (q (w 0xd341e781f100ca 0x1f4c17c82fb0642 0x1ebc06e81bb075e 0xec43e187810766) (w 0x95c1b380c88177 0x156444c844104f6 0x2d9428187f11876 0xc4c35081fb0a4e))) (q (q (w 0x231c343862f12ae 0x19ac320866d0c5a 0xebc3e9823d1392 0x1e043d780dd0762) (w 0x8b410f8353102e 0x6ec52782110642 0x2ec1d983b10f86 0xbe6350857e84af)) (q (w 0x18a1a6c1bb149d 0x2acc4d280638d42 0x8b410f85bd0762 0x2ec12b834d0642) (w 0xec43e187af01ba 0x18a05dc3b30f02 0xc0c13640638762 0xa943e98ab300c6))))))) (q (q (q (q (w 0x95e14c829f03e2 0x207437184cb1329 0x5f412b83318662 0x7c43d780dd1032) (w 0xa7c14c83af0fa6 0x1e041d980bb054a 0x1f0a12bc3b10f86 0x1ebc3c083b10662)) (q (w 0xcc63e988190766 0x12dc16884b913e5 0xcc4559806304da 0xebc3e982570416) (w 0xa643d781f101ba 0x5f405d82a5053e 0xecc3c083b10f86 0x2ee2868a9a80c7))) (q (q (w 0x18e1d980630c31 0x3642105c61b0d69 0x167c031c3b300c6 0x4a444580a684af) (w 0xa7e1ec8177025e 0xcc6068867503e1 0x65402f83e90125 0x4a40108cab097e)) (q (w 0xcc40bb829f0262 0x861d383d90696 0xf641a5825703e1 0x4a603181bb074e) (w 0x2a20bbcc450015 0x5a40c7812f1116 0x4a4032817700aa 0x6ec1d383d900c6)))) (w 0x253 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,14161666199),(13,8892371093803142529206),(14,74962256118053584033284126),(16,2453378733789240956249081478381814356976541841),(17,105560700026912),(18,74960485185573310926422046),(19,136903090692231),(21,977399330532155534),(25,8560262142083846054023),(37,6494024117452704669832),(38,7637843847213172793483),(39,14698537099),(42,869281600038428811),(43,9187564034427402395801),(46,64986883959153833083592850),(49,118210453241889),(51,235859405758615),(55,2398342465052551159834),(62,213860313350159),(65,11437499269896189689875),(70,7895918115859816964126),(72,510079659085119510680716787846),(75,869283248499810335),(77,132505983500321),(78,767597784842121304715385258015),(81,136903627571381),(86,1058466873409667279),(92,7896026205551422775430),(93,8671014676762847412338),(94,8539191583507310222807736428888104),(96,1017900380895633438),(98,995415378577965202),(100,6368825186185023938097789209231366),(101,64986330538815023928729714),(102,75259838525024071626186777),(103,826971452515142071626267508750),(107,2398324453952643661847),(111,616550059135496501051032731662),(112,58830449360955),(121,25993897478173524536410118),(131,118209782145162),(133,35737886392352),(134,127008090284239),(135,136904701567183),(136,47834259308566),(137,963870386419859607),(138,16175161393),(139,1121516168412782707),(140,990912328974418034),(142,93695994037013331371630617),(143,121506236358689),(144,96722957958226299228446752),(145,391858252256043039),(146,1085496718316462287),(148,4442380075753773298337520683196449),(149,995415378846400626),(157,1360130522537607185),(164,981886983817388059),(165,16174653495),(173,1288047087694594070),(182,69520318659500675223257147),(183,120407194820742),(184,8117112376369988698144),(186,1058466873409495179),(188,3383607),(189,869298093384007814),(192,32038784983802034270830602),(193,1288047087694561294),(195,12618036865563303231567),(198,8671010155020405497970),(203,8671010166567828144242),(210,1288047087694594062),(211,1288046537603203086),(212,1558296054712582170),(213,12765664863547799822362),(214,1121528813870399654),(215,50583642456090),(216,127008157327526),(217,1058470170803519626),(219,8671010164368804855922),(222,136905372664015),(223,86871888756769),(225,118207567519858),(226,113811735502881),(228,105563586494497),(229,105563586428961),(230,83572547919905),(234,65893320177534707198853134),(235,15503925414),(236,1085496167688167622),(240,1058466323385409650),(242,517972787999858726),(243,111234457600773039487164461),(244,222104838832168),(245,4243016879569862082582),(252,13208413748962376736809),(257,100615783194655),(261,179771359182854),(263,70730646814484620961644594),(266,1612345298024603689),(270,8892389116447989096562),(273,1040455772025569414),(276,136903963369586),(279,284760363551490560552606097436),(280,85214298890262),(288,277331515976455218006417620998),(291,129207784399021),(299,7932969239342459527201),(302,64987511373633969307369612),(303,311),(306,62870046280705570134638728),(307,128658296430691),(308,1531968),(309,8855306435878292037663),(310,1080992566382862450),(311,616528899539132577154924429334),(327,132506654916774),(330,58827831902222),(331,33852284366665173325643792),(333,71946777681972486200700469567958466566),(334,1396146124410241031),(336,132506990280849),(340,131954281717937),(342,36572404385814731508932630),(343,8634112159971199967296),(348,34760639186070447197601830),(353,6491128712119761822664052644716562),(355,490934145187741745),(356,124257096343666),(357,1288047087694594065),(358,102816485367922),(359,4828538781645542729975934756331812396978151442),(360,1058472920454709362),(361,100617327632498),(362,102816350888050),(363,124258908258418),(364,43432857034778),(365,819754100241612915),(366,837768498751094899),(367,67133519155187911042231414372339908647),(379,136903963377778),(380,1035927973544738838),(381,58337459990950886927212689),(382,66496823753066854281781387),(383,136355281338483),(385,1058472920454586482),(392,16926990841650492131721238),(395,995382389537398817),(397,132505916514461),(398,136901077311602),(408,544748025146276650297196699793),(409,8043645209524696244251),(411,35736879628313),(413,8117112375820232687641),(414,10551947481162623213590),(415,4169450606049607680042),(416,9187564043223428407410),(417,1441214007528095800),(419,9150287688078612226075),(429,41210449345230768672792641907717226632),(430,74962256118053577792389152),(432,35737886261265),(439,2213875031462415384582),(441,132502761431073),(444,1103502319323422907),(445,113260302041103),(452,26599578134303431016497166),(453,8338914727845095194738),(455,2250764014361208225820),(457,1032476752812825342963425402906),(465,1040455773166624883),(470,134155586912370),(483,1441187618913452080),(484,1441187618913452064),(485,1441187618913386528),(486,1441187618644951072),(488,2398324453952576544793),(489,614090802635648843658031538208),(490,16443154546),(493,26374471756),(505,8892371096552592826482),(506,91282533493061179851276302),(515,355820107911659551),(519,9150449851751534698528),(524,12765556771658379026443),(527,269898132273184108093777444874),(528,32039412254177976394006534),(530,62480652945560966867165760774480781391),(531,66498410321676530493775905),(536,74962256289203565623779360),(542,1040449725315268631),(545,856757880895007686586643243027),(546,1504246261309063238),(547,1504246261309063182),(548,1040445322906222615),(549,1504245711217672206),(550,120410952876179),(560,71032915243979706371031154),(561,378346904155160592),(566,5866771763054372855950),(569,517967839459205205),(570,747790745615525802462866235440),(572,1121528813870399661),(575,846853145309220564801958363154),(576,120410953375858),(578,118211661160562),(579,120410684416114),(580,103367400792108542871592982),(582,117661905338483),(583,119860928594035),(584,282276625491981290012196208671),(585,129207784669357),(587,112443752355270242096021554),(591,14943150779228091572246),(595,20106885893416393068330141798646513702),(597,1558296054712647754),(598,1540279456911474710),(599,1540279456911376406),(600,1540278906820018198),(601,8006855293179362656391),(619,1558295504352788506),(620,17594266599438),(621,1771058585456223633422),(622,19647110820264355939139598),(624,121510397894811),(625,97863179329587),(626,124252666609715),(634,471006293541859169428238257925715126272006),(635,136903291977842),(636,12765628834750780792858),(637,62129386946608),(638,12322888959833657655327),(639,10551929453568162258958),(640,43432857034774),(646,129208120270962),(648,15436898419),(649,15705333875),(651,1414163272303001611),(653,508963386432938001),(657,9187518998982964994201),(660,9150666053128802877545),(661,127008022773910),(668,4132543606550396543020),(669,1121516715685077106),(676,63473070155292609173970966),(677,391843406298734606),(678,371),(679,264938815628590127523146489874),(681,118211594100883),(698,911160443089524823708240871504),(701,1085496716772851885),(703,30239925518358),(706,1044962122311057585),(708,8855491060922825105507),(709,7261850416460390540085381659287594),(710,1657386792527921232),(711,1657386792527921200),(712,1657439569421631536),(713,1657386792259289136),(714,503637843795665278202165327131776219758632),(715,1414234190802993194),(718,347),(722,1121515068900687986),(725,11806461178467179749408),(726,105563720712225),(728,1062978720179241074),(730,134705409843314),(731,13826007055),(732,134704335839346),(733,124808731189362),(735,8855473083357954768918),(736,134154512908402),(737,136355884990579),(738,1085494518957596854),(742,113652751966364216383176756),(744,16712114290),(745,1121528813870055600),(746,842271545871089778),(748,1693419987324829752),(750,859166961513258265664530341919),(751,113648177709826069652488308),(752,113652751966364216383438932),(753,1693419988130267192),(754,986406529451376754),(755,30790016974870),(756,544983387359035417),(757,11806781000567618994208),(758,981903480452595827),(760,136905372663886),(762,1837530776011939919),(764,4219216619733198971022679922016392),(766,1058473471284658290),(767,413),(768,35738154893360),(769,62568995426430379329896481),(773,127558852821201),(774,66528238829624),(775,1116998272919207993),(776,544997684231733304),(777,70730646814484068185931814),(778,1441214007528095776),(779,213856219643910),(781,216055242899462),(782,218254266155014),(783,213308745809960),(784,34456636623030742931537938),(785,222652312666118),(786,224851335921670),(787,224853617901608),(788,1896072624640409638),(789,16926990841650492131688462),(790,3514655),(791,3547451),(792,10551803340134145040406),(793,1053947878403735595),(794,792372901440366748788813160462),(795,1121525511442636914),(797,58030837683970551069270030),(798,1121515066619011186),(799,3383583),(800,432),(801,420),(802,1058467422024474794),(803,1121530462063755417),(804,409860003831472150),(807,3318049),(808,270248416054075421),(809,218256548134952),(810,220455571390504),(811,3187043),(812,3187015),(813,1017933926738837618),(814,747746613439941906456316837930),(815,9150512885651294593079),(817,164380478373928),(820,416),(821,428),(822,424),(823,56628540162062),(824,8892371093803142602934),(825,72544035498893660140527648),(827,34456378341592113233592343),(830,1697887849535553558),(831,34759015656392788417978390),(832,32438948806682),(835,3547447),(836,4243233078742939418662),(837,3416379),(838,17594266632214),(839,1040451375187288179),(840,8634067138824977891443),(841,463918595677175822),(843,13208332681419566997559),(844,8855301948767514066976),(845,10551929453568162258970),(848,15436529703),(849,990912328907702387),(850,3547457),(851,26642907212),(852,8855274924974552252467),(853,3285347),(854,3318087),(855,27179778124),(856,27381104716),(857,1824024375511933004),(859,57181517660198),(861,1950094374927065105),(862,986399381619105906),(863,1085494517749325969),(864,9150512907648506642489),(865,3481935),(866,3514703),(867,3357699280217552535558),(870,3383639),(871,355814609279770649),(872,1121520566660677746),(873,3514711),(876,1117024653345742880),(877,65289927174381174294454407),(878,463919145969901590),(879,869295895300407456),(880,3514715),(884,15436406921),(885,1058466323049701515),(886,11806208973589243494429),(887,111829881547431942942285874),(891,3449191),(892,4243215057748501389391),(895,11437499272096353927190),(898,12617969311018801094687),(899,990912325082046578),(900,1121520564580032626),(901,517972787932479526),(902,63779392733266),(903,136904365719666),(904,911197617853657403930228269113),(905,7627097171416228316218063256559649),(908,34456525915544701768908806),(912,1040449725517127830),(913,15975173128198677585934),(914,120410080518283),(916,1099002568590942322),(917,136905036890226),(918,544971292731113504),(919,124256962101362),(924,4464580488031405129753),(928,13577312604387052888081),(929,1117022462577901683),(930,86441553801710807428620317),(931,1040455773166624934),(932,62126769537056),(933,1116998273120780461),(934,96723215973969593341706272),(935,74962256307208068395270259),(936,136904768422002),(937,1121511768487010418),(951,32989308665882),(953,69520835551190740497858602),(955,9150404799259365212192),(958,963870386419859479),(970,7600896314770914394139),(971,8892371094353368023154),(974,119857236893723),(991,8486186851288941322263),(1007,132505044304014),(1013,34154552733074675485425696),(1021,8043744286519219970071),(1023,8855274911783164182555),(1024,85765866643483),(1025,120410953359474),(1026,58032387354609374378319898),(1032,503677388429974213412066372579163946541100),(1037,9150449851753615007760),(1046,120410952876146),(1047,9664602161),(1048,131954281414705),(1049,13893189774),(1050,1360149212691685393),(1051,1612398074918617126),(1054,124257364779122),(1055,136354877808745),(1056,8486340029205837258813),(1057,55616491349509745386070151),(1058,4206335084793312657414),(1060,596758433233301089616807788576),(1061,102260688543771),(1062,132505849405495),(1063,13872496542763753201752),(1064,8486484160886587252763),(1065,58827899101234),(1066,35738154827808),(1067,3481959),(1068,136903963148402),(1069,136903694680178),(1071,119310904770702),(1072,16711614578),(1073,544997684231667760),(1074,3547423),(1075,1360143716006101034),(1076,4021867634162894471208),(1077,1441214007528063008),(1078,1058472918307479666),(1079,9187564044872695849074),(1080,114363101986887),(1081,118210788794503),(1082,62871226962395530910769183),(1083,409860003831472142),(1084,1121525515335155826),(1085,1058472919582457970),(1086,1040455773166420102),(1087,1360145915297792014),(1088,990912327095312498),(1089,105563720646689),(1090,517972787932512298),(1091,11437526296992653131814),(1092,1657391190910009385),(1093,14430118038),(1094,63779392602162),(1095,132506923630800),(1098,1121523864993988761),(1099,129208119771250),(1100,1288072926217846806),(1101,1085497266461343889),(1102,7932820615056929751176),(1103,3221569574),(1104,3449143),(1107,3481903),(1108,4169256925423013724174),(1110,1080977173152120881),(1112,11843201539279130247199),(1115,23878351220444054044270614),(1119,17833685210871661313736710),(1120,1292563332980850710),(1121,1504253408134668358),(1122,56628540211214),(1123,3547439),(1124,136352328237113),(1125,26038927436),(1126,32989308600346),(1127,14832853020),(1129,292764764185214993),(1131,846778493180615152771327410182),(1132,3416411),(1133,118211460325518),(1134,486447589735653418),(1135,136904768684146),(1136,65289927304997659861041304),(1137,292760366205886478),(1139,13208413754460270542886),(1140,8633787858466026315806),(1141,864777997457432606),(1145,8634112156672665083962),(1146,16175169712),(1147,8486340030308973068315),(1148,517946946456313882),(1149,16175014064),(1150,3481969),(1151,75264192533143952200892568),(1152,1040445877024571527),(1153,1058470171944542378),(1154,3449203),(1156,864792845160382608),(1157,126456253825191),(1158,1035947773277192231),(1159,3800263490556664102922),(1160,977399328853729337),(1161,66527433523256),(1162,113808983597127),(1163,837752551536787511),(1164,14765433011),(1166,1918659564040838266886),(1167,3947837442596651810822),(1168,3416435),(1169,15435489319),(1170,1017933924591100018),(1171,1360145915297710094),(1172,9150639008432972570679),(1173,132505178595344),(1174,1116976274834137143),(1175,1117021362931564587),(1176,58830449360938),(1177,1612345298024710199),(1178,134155049861276),(1179,129207784136843),(1180,8634116677871190278351),(1181,1058466322848465038),(1182,129207784038539),(1183,9150670557277918281843),(1184,792356587177400500631468638240),(1186,132506923581610),(1187,927847086958313487),(1188,134156593750236),(1189,7084369466306188484638),(1190,981902926334279795),(1191,1445686270402904086),(1192,118207567044679),(1193,13651581509824900907058),(1194,11437233557518913028111),(1195,3481963),(1197,62126769504288),(1199,13356510121307381817403),(1200,3416427),(1201,1040451924943102066),(1202,164378196393990),(1203,14764843069),(1204,127007485730958),(1205,1121528264315601077),(1207,1042382087290659613793833115686),(1209,136905372819663),(1210,1116998270905163831),(1212,517964540790104090),(1213,36574286156372784414244886),(1214,8634112154473641828406),(1215,119310971953294),(1216,968389382498336903),(1217,1058456975589851235),(1219,1121530462131118290),(1220,31435871731116144759070751),(1222,130868618315755808209649678),(1223,1058466323049431179),(1224,136904365981810),(1225,233649442471950),(1227,517946396431958042),(1228,111829918476942290041921591),(1229,986407080079573106),(1230,1058466322915647686),(1231,2951834876849242325006),(1233,14430126230),(1234,1058473471284396146),(1235,819734300642762767),(1236,716158662482206859),(1237,17044175241230),(1238,1053968764360261670),(1239,3357685767219580125190),(1241,8080637785666051260531),(1242,1053963273782313166),(1243,1121515066552057970),(1244,7505387883296789250697935456788507),(1245,120958427046002),(1246,1121528813870252208),(1247,9150666050926558773335),(1248,1302582),(1249,35738154893344),(1250,126455716831366),(1251,58827831918618),(1253,136903694557298),(1254,7600923336362504224790),(1255,118761685926023),(1257,8670956121169920614514),(1258,11585037213481465954335),(1259,1053962173532463302),(1260,13208413754460270772294),(1261,1121523315976634537),(1263,1121530463808970968),(1264,1053955568677117978),(1266,1017931725836279922),(1267,1098998718152204402),(1268,136905372311697),(1269,463914196288331787),(1270,12765561280205473407007),(1271,1612416766616289350),(1272,11437373169657520209951),(1273,1058472919313989746),(1274,1062978719844090062),(1275,134156526633180),(1277,1121528814205984976),(1278,11806425149669825052697),(1280,26297235985448724523532298),(1281,35736275640337),(1283,58827899101210),(1285,936862535235395729),(1287,544997681681326112),(1288,596758433233301074223644999712),(1289,1630433372470599739),(1291,104576031409769848825667615),(1292,3408064),(1293,136903627563161),(1294,134155184070813),(1296,129208120189042),(1297,1666466567536140370),(1299,1085496717980942542),(1300,8855419042361449373723),(1301,1657386792527724609),(1302,105563317993505),(1303,132506923532469),(1304,118211594018951),(1305,515045622238861879591110434838),(1306,16926990787607296603275286),(1307,1058470171944542394),(1309,409868250168680467),(1311,132506655146199),(1313,972895730301067417),(1314,127008090284182),(1315,16175169735),(1316,118210788843673),(1318,129754990026866),(1321,9187307295161499943057),(1322,1117025211356913779),(1323,856725237389661394958237040666),(1324,109412029908202684592807978),(1325,127558852591715),(1328,1630361895557636173),(1329,517973337956999210),(1330,198465338834984),(1331,10552501410720838311962),(1332,1085494518219423927),(1333,70730646787462470421659686),(1334,8892371075658583056529),(1335,15503999142),(1336,1360149214235279398),(1337,896339319089276680710371368990),(1338,8486213926214093299735),(1339,7933032279291144028298),(1340,132506923491538),(1341,16175161561),(1343,517972786523103285),(1344,1080990366620844071),(1345,136905372819534),(1346,63475173277808086433841299),(1347,108203325485551235583762470),(1348,7464223873909382567510261274902572),(1349,886435798775119776134854410298),(1350,118761684885527),(1351,1666466566462398514),(1352,100953423491586954449510414),(1354,65288783471745004876275848),(1355,886435798775146797732618633280),(1356,1040450275608092807),(1357,1044962122311057576),(1359,1121528813870399704),(1360,12618090908207934595091),(1361,136904701657295),(1362,127558852821209),(1363,1121523865061171353),(1364,120906233092572646318964786),(1365,129757137608861),(1366,136904768413877),(1367,134155184070837),(1369,517946396499173398),(1370,1288072926284996630),(1371,517972784979566618),(1372,129207381631133),(1373,7969700589106730533009),(1374,132506923434153),(1375,10551893411576601034759),(1377,65288783422205408773849233),(1378,864788446711185552),(1379,1062970462700961824),(1383,4219216619733198953004432920502408),(1384,517963990832963606),(1385,66497266515458669560414361),(1386,53199119357155448965939336),(1387,1085496718316085297),(1390,91281500304240868482957350),(1391,119310971953354),(1392,11437499272096421175334),(1395,56826413324833400894414988),(1396,120410080764061),(1397,1040449725315334286),(1398,4381461043096104420541146531512456),(1399,13577348635934797389889),(1400,114363101437967),(1401,114363102478351),(1403,132505581248714),(1404,136904768544952),(1405,1121528812326559913),(1407,113812741644303),(1408,16175161520),(1409,17531416866987303042629638),(1411,117276946628805965713432614),(1413,1121523315305160857),(1414,11584848044703789326362),(1415,100067437764751),(1416,1121530463137489065),(1417,114363101986951),(1418,12618090910408166268950),(1421,78621994049584),(1422,132505782657231),(1425,136905372311666),(1426,321),(1427,1771058585456223633425),(1430,7969808679346279465096),(1431,9150449851754554531870),(1433,116009685147786),(1434,136904768397465),(1436,11437274089914821189654),(1438,968387732626915470),(1439,968387729405624455),(1440,1842004685268148230),(1441,213309618290737),(1442,1824007878944710662),(1444,222105711312945),(1445,32039412254177976394047494),(1447,134155184021661),(1454,869296444989079705),(1457,120410080534685),(1459,15638126742),(1464,8043600154838469697559),(1465,118211392823441),(1467,1121523865061097589),(1468,3506368),(1469,132506923630768),(1470,224308023312483),(1476,11142315362309506523184),(1477,435806883542358030672054009992),(1478,10551803340134145040398),(1480,1058466873409249419),(1481,13577348635934797389872),(1482,66498004470788910746787873),(1483,132506655146153),(1484,132503232192657),(1486,7969862718693315870865),(1487,869298093518282912),(1488,1121528814205984944),(1490,136905036882101),(1491,1896078671618916402),(1492,134156593750204),(1494,58034933307062961994530849),(1495,1121516168547033234),(1496,1630362445917470779),(1500,136353804386393),(1501,128107601912018),(1502,8855256894083166822423),(1503,66497856829283426775498896),(1504,132504104632497),(1508,111611974221965),(1510,7969822190145161461783),(1512,927841589400092687),(1515,1581110),(1516,136905372827855),(1517,129207314800782),(1524,129206508961931),(1527,1360118426768850985),(1528,13355924648408021327914),(1532,990905181343809707),(1535,16711819448),(1537,120410617364555),(1538,11437499272096421175318),(1539,8523382168583599734931),(1540,1035941176207327271),(1541,32342123274879159081623569),(1542,995415927058317345),(1544,1121528813870252205),(1545,91282754872004455023558670),(1546,9187564043226314096808),(1547,119860592730187),(1548,66194592298163197122363531),(1549,1630433370859986986),(1550,1117019163639873575),(1551,1085495067438088337),(1555,8080619765770252140577),(1556,11437373169657520111647),(1557,747734221765796387574675292166),(1558,869298093987987513),(1559,1085485721656361110),(1560,11437373171306787553299),(1561,1819518574713471015),(1563,118207768879242),(1564,869298093518168209),(1565,13825720335),(1568,132506923630799),(1570,14429659271),(1571,594274090083926924079702065292),(1572,1121498024121827481),(1574,12322888959833724805134),(1577,91284894117785883143143462),(1578,12685107368),(1579,108203325485551235583762487),(1582,1040445877024596103),(1585,435803256506617749804300730504),(1586,1751932692720738310),(1587,12027750056905220087814),(1589,1751930493697449994),(1591,16174678189),(1593,8043708259925788049435),(1594,11142108172536653242382),(1595,113809185423495),(1596,224307486441571),(1600,132506923532405),(1602,1121525514999611506),(1603,891425031574052344718489354278),(1604,1085495067438227601),(1605,1396182408629731369),(1606,767614100285683726121861111835),(1607,17833574498879822037737478),(1608,7504788693721075031186426613301288),(1610,13355951674954057474093),(1611,132506990731430),(1612,8195009592078595304595239553302568),(1613,222653185146895),(1615,950361788171845811),(1616,132506923434160),(1619,1918659564041710747663),(1621,8043618172539877081231),(1624,16107307057),(1625,1414189110893436978),(1628,62871780292669494613074056),(1632,91280688606980219370397710),(1634,132506990731409),(1636,1639371844329496620),(1637,132506654736529),(1638,936862535235256395),(1640,1010270902122921203043815292947),(1641,6287829244992428595538186706436102),(1642,136904701313177),(1643,136904701304985),(1644,66498004475292510776819745),(1645,1010267275345448851108805279782),(1646,10551947481162623221791),(1650,9150404801458388541468),(1651,1085494517682217105),(1655,16712106168),(1656,1121528812259319953),(1657,10588822942266880737311),(1658,1121530462130839705),(1659,16711590041),(1660,9150666030035837517881),(1661,32039965665507386935296006),(1663,1765467134257324038),(1664,9150404794861318774800),(1670,129206508986507),(1672,1121528813870317752),(1673,8117346603139205382289),(1675,8043618185727237677083),(1676,61484137579594074254026127533993844763),(1677,8117382631936224346265),(1678,62870378371646739346210952),(1681,65288746528717261354746001),(1682,65288783476248604570755222),(1684,132505044066449),(1686,65288783413198209518993543),(1687,62870046285209169762017416),(1690,12684951709),(1691,129757070459037),(1692,111829881506892948957519927),(1693,1824007880823758854),(1694,64986551913254707258335368),(1695,4243142995755611013126),(1696,12765628834200420605963),(1698,13208386729564038815799),(1701,1080992565912535083),(1702,8855473096552094556231),(1703,9150566947541339070491),(1704,465519862336850895076083253388),(1705,7932820613957418115208),(1707,1085496717980680364),(1708,129207784562827),(1709,1819516375354712104),(1713,168777115385871),(1715,1080977170870697999),(1716,55616380669045303061651592),(1717,56825306493165181198278796),(1718,120410617389210),(1719,7674566194725924225164),(1720,757653760826863226768471777298),(1727,1085481322938507406),(1729,118208171532426),(1730,93696215650149293718151206),(1732,1121528813870399705),(1735,12765561280206010277919),(1738,716152614832693382),(1739,8707921659766498492554),(1741,105563720744993),(1742,26297162157915291007500302),(1743,12765664862997775466522),(1744,9150638968851158327395),(1745,65289927079803932852248712),(1747,1747430194349965352),(1750,8486322015906839584791),(1752,1121498023584923801),(1754,7600923335263932358715),(1759,129757137436840),(1763,14905446625006609326090),(1766,104576326557677776622018591),(1771,1581086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e406884cd1739 0x12f2094c0630252 0x35ac63180c70266 0x3e406881f100ca) (w 0x5de2668aba8267 0x62c06284670151 0x4c409784bd0042 0xf641a5813302ee)) (q (w 0x4be02a800a8043 0xd2c099805d0041 0x95c0dd806307b2 0x861d783a70252) (w 0x4e202ec1011085 0x34c07c8129899a 0x2c02a81288263 0xd2c069805d0262))) (q (q (w 0x95c0dd806303e2 0x12f2010c0210532 0xdcc1358485099a 0x18c1d887c301f2) (w 0x1841fd80a880ab 0x12f425d800b025a 0x281c40b405d939e 0x16d4277817f0926)) (q (w 0x12044048935035e 0x9ac266805d08de 0x18c1d887c306e6 0xf641d787d3028e) (w 0x7c402a81bb0532 0x15603180211872 0x1ebc02a80210f31 0xd442668a9480ab)))) (q (q (q (w 0x18c0dd81f1006a 0x15602a83a50042 0xd2c0dd82a50dbd 0x1b7a02ec06300aa) (w 0x18c02a834b0376 0x14bc4d2883e80c3 0x17fc0bd871b0b1e 0x191c2b784cd0db6)) (q (w 0x9ac1ea8a4d04da 0x18c1a581bb0742 0x17440c828100aa 0x863d780610042) (w 0x43202ac6a1113d 0x2efa015caeb0056 0x7bc0f682ab0136 0x6fc1cf83d901a6))) (q (q (w 0x6ec031834b0042 0x18c07c812e80bb 0xf62030c021037e 0x6ec1d3837316ba) (w 0x2f040df83b10f86 0x176010806300ba 0x186031810100c1 0xb441d7822f0fa5)) (q (w 0x5f41d887c3077a 0x20643d78061037e 0x1f4a030c02100ba 0x1b4031c817052a) (w 0x1da2094c769105e 0x4a403088150a36 0xec43e183af0f5e 0xecc02e88190042))))) (q (q (q (q (w 0x17624784c08043 0x186001863901e1 0x6ec0dc81610391 0x21451640f18042) (w 0x311401080f10253 0x1c08483f900ba 0x305c2ce84d681e3 0x6d459f88171012)) (q (w 0x1204168846f0282 0x3c408483f90982 0x3c409481b881e3 0x311408480210376) (w 0x102c68e820c81e3 0x6ec1dc80f10966 0x222c08484bf010a 0x311451683f10212))) (q (q (w 0x842d640f18042 0x4b601088828253 0x840788c450b59 0x120c0b28c2681e3) (w 0x2a097c0211b36 0x366c078812f0e4a 0x3042bf41318042 0x267c3e1807f057a)) (q (w 0x4f411e80d90206 0x27c22d8281044a 0x13340f880370142 0x1fc468988170a26) (w 0x10a4029811901a6 0x17c213804f02d2 0x6ec097800b09e6 0x220c6cd85ad01e2)))) (q (q (q (w 0x4c420880210fa6 0x4be082844c8183 0x30409780f10015 0x6ec07e8c188263) (w 0xc842a285f68267 0x1f940eb8ab312ea 0x1a1c08e81f303fa 0x36455986410656)) (q (w 0x4763c08a2d1352 0x200c4b1840b0141 0x4741c589d30a1e 0xee4040805f0f86) (w 0x4c40998a2d0fa6 0x47606081bb0042 0x72c07e8d950371 0x3c4010811d0392))) (q (q (w 0x5bc06081bb025e 0x70a060c0f10182 0x1e643ce838711f2 0x3f407887e30016) (w 0xee43e180210392 0x115208ec7d30182 0x222c6b7413188ce 0x47404081b90092)) (q (w 0x6ec0e480fd0396 0x11b400540498042 0x47604480f11352 0x1904343862f059d) (w 0x4ce15e88530fce 0x6cc3218503174d 0xaf40c983810266 0x268c2378485017e)))))) (q (q (q (q (q (w 0x840dd80ab02ba 0x30421683b90f86 0xdc44e41339352 0x4cc24280bf023e) (w 0x4740dd87d31346 0x12407889a90016 0x2dcc559812a817f 0x360c3c082fd0656)) (q (w 0x1f8c05f80d901fa 0x6ec1dc87c30fa6 0x2fe02480c10042 0x24208ec4cd0219) (w 0x2c07881bb02ba 0x8451680fd01e2 0xa042d088308123 0x2d9c1f78815118a))) (q (q (w 0x1f0c0358a491116 0x2440af83b90372 0x8451680fd0376 0x2922024c049017e) (w 0x2fc516804907d2 0xf0455940498042 0x133c17b409191f2 0x12426685ac817f)) (q (w 0x290c1dd41338042 0x8402481330b5a 0x843f1413387f6 0x31c04c81908273) (w 0x115430180d11b46 0x363c26b84ef0822 0x12f43d7846f02aa 0x3c40dd83bb0206)))) (q (q (q (w 0x1f4c6cd8133025a 0x8402480c11012 0x31e24284bc8133 0x133433586e10131) (w 0x26602480210b5a 0x1ac2094c0490251 0x16bc2e585c90c4e 0x290c3e182bd03f2)) (q (w 0x15c42b989d907ba 0x155c32186f70a0a 0x1b5a096c505082e 0x178c24d84c907b6) (w 0x1f8c1e2845d0c22 0x27d42b78b930b1a 0x1284298812d102e 0x207440485110236))) (q (q (w 0x25842ff873b0e36 0x1fc440a8a191242 0x26409480210fa6 0xbfa096c8190182) (w 0x141420b85570ade 0x144404d8a27102e 0x205450c89611012 0x1334096415d8fe2)) (q (w 0x124060802102ba 0x70a096c1290132 0x344c0f8415d81f2 0x28459682251956) (w 0x12fc200813d0152 0x4ac09981bb099a 0x574005805f0182 0x366c07880990252))))) (q (q (q (q (w 0x840248883025a 0x2841408b1a82df 0x5fe02f81270152 0x32ac05080351a69) (w 0x5fc0c5c1910332 0x17c0b781030f86 0x6ec44188150016 0x846cd813301e2)) (q (w 0x574060812b0092 0x26604c8129025a 0x16b40dd80371971 0x31a094c8831b36) (w 0x4ac094800b01f2 0x842d684cf01e2 0xc8455987c2818f 0x25342fb80d90206))) (q (q (w 0xdc2f68d5307fe 0x133c4418d9b018e 0x31e01081bb0b5a 0xc842478bbb1129) (w 0x36408187c31566 0x2aea094c4cf129a 0x366c09480f901a2 0x842d684cf1106)) (q (w 0x30402480990fa6 0x1f4c06080c705ee 0x12409985ad099e 0x5da04cc0990042) (w 0x220c063c0d101f2 0x846cd80490042 0x1a3c09541298092 0x4b604c810d0182)))) (q (q (q (w 0x3640aec48f0979 0x34d40ca416f8122 0x1f0c09c816f0282 0x3040dd8b0b0a46) (w 0x4a4005805f0fa6 0x4b44418d9b01e2 0x5de02480990042 0x5540ab801500c1)) (q (w 0xcb40b78887180a 0x12843e18139057a 0x2c01c87d30236 0x190434380f10252) (w 0x57200ac0c11012 0x18609480c10206 0x1840bb80151039 0x4cc0dd818a802b))) (q (q (w 0x4a4005805f0182 0x1244418d9b01e2 0x18a030c12d0042 0x1ac029805110f6) (w 0x49c05480a10502 0x17c04c81330376 0x220c07881290016 0x846cd8061002a)) (q (w 0x89409e40158092 0x5469a80350152 0x2c02f81330376 0x366c44180f10252) (w 0x35ba00ac0490042 0x4b400a8cd91956 0x366c441800b00be 0x30407880210376))))))) (q (q (q (q (q (q (w 0x133409481330092 0x5601080490b5a 0xdc40180531a5d 0x12042f285530016) (w 0x16b407881bb02d6 0x5401088831b36 0x17c09581948093 0x540dd81671a1a)) (q (w 0x58c06880ca80c3 0x54078800b0baa 0x2660108d9b0b5a 0x220c024839d00c1) (w 0x540108d9b0132 0x4ac1ce8cd880c3 0x3c402d86030183 0x17c0b380490012))) (q (q (w 0x366c00a88830132 0xe540c740cb8042 0x119c06040d381a6 0x1440f880350142) (w 0x17c0698049048a 0x366c04c81671106 0x6ec00a80210b5a 0x284233842a8183)) (q (w 0xfa4026411b806a 0x7c41cc81950256 0x30406580530236 0x59c02f806101a6) (w 0x540dd80490132 0x844418d9b0b5a 0x14e16d837e8093 0x59c1228061876a)))) (q (q (q (w 0x1941cc8ae70016 0x5407881bb03de 0x844418d9b0b5a 0x34c03040998092) (w 0x348a030c1bb002a 0xe7403040c18206 0x366c0b380090092 0x18600a80210b5a)) (q (w 0x7f440a8ae90d1d 0x100c06087c3113e 0x366c2d680150376 0xa0402480211106) (w 0x164028804b0142 0x7c401a80610466 0x540dd816701a6 0x844418d9b0b5a))) (q (q (w 0x89463140498132 0x34c0f880351a7a 0x2c0b180f901a2 0x5407881bb0092) (w 0x844418d9b0b5a 0x31c00540498132 0x366c441804900be 0xedc07880210b5a)) (q (w 0xb406a4015802a 0xa041c08ad50332 0x74c00a83cd0792 0x7c45928065010a) (w 0x29c23584308043 0x42c1c0828110b2 0x8401785151386 0x54570812b1376))))) (q (q (q (q (w 0x4240dc81610772 0x97c0fe808503a6 0x92c216856a8043 0x17da017c14b0af2) (w 0x2d9c024c3211222 0x1e12025c0150862 0xefc5c48941112a 0x12c0178b6706de)) (q (w 0x50400683b3002a 0xca419583210a2a 0x190446385ff0d3a 0xedc1dc8b3f0042) (w 0x74c08481b902c2 0xee43e1800b010a 0x295a010c3b30fc6 0x1b8402e84c10606))) (q (q (w 0x4243f2866b07f2 0x1e5c42c83d2805f 0x5420b8a070702 0xee426b88170256) (w 0x19ac37081410766 0x6e40b08b3f1532 0x1304237808503a6 0x174404810907f2)) (q (w 0x4240dc816107f2 0x259a025c08503a6 0x8f446e8a070256 0x1fcc405881f156e) (w 0x5040b0802f0096 0x21459f81d30372 0x10c2025c3b30212 0xe0430488590af2)))) (q (q (q (w 0x2ae40f8821106de 0x3400a812b1376 0x144421681b280a3 0x174168405180a2) (w 0xee4025805107f2 0x5040b08021005e 0x21459f81d30372 0xedc1d9800b0212)) (q (w 0xedc3e983b90f86 0xbe2358c2e8043 0x2314140828d0fb2 0x12e3e687b90faa) (w 0x1f743f0816d0fcd 0xa040178819051a 0x12c21681b307ea 0x70c2888641118e))) (q (q (w 0x224035812f0772 0x14aa025c10508da 0x1f8c146827d03e6 0xecc40c8641118e) (w 0x146082846d00d6 0x1440178b0f0a55 0x12c082846d0772 0x861db83b30042)) (q (w 0x23fa017c2f1031d 0x12e20685f70456 0x284151859911fd 0x245a025c04b013e) (w 0xecc1dc80fd0c1e 0xedc4e080211352 0x1660e982fc80a3 0x16402884810189)))))) (q (q (q (q (q (w 0x26a407e80090032 0x11ac12e40518042 0x17c04081d300a2 0x100c12e40518042) (w 0x17c04081d3096a 0x12c028405d9352 0x2041d983b903a6 0x1744d480fd00be)) (q (w 0x98c6a8404b8042 0x1460528c470552 0x6402c84f30189 0x12ea02cc9a90012) (w 0x14402e805907f6 0x3f4004815f0102 0x12c02f81d31352 0x243a010c3b30042))) (q (q (w 0x1a7444f86350076 0x12e32088c70bfe 0x190a028c28d11c5 0xdb202cc4a70c52) (w 0x187c5838235060e 0xc8c1e0898d00fa 0x17646383c50652 0x1863468a8d035d)) (q (w 0xf9a032c1011301 0x1a32040c8cb0cb2 0x4c3854085829e 0x10c49840998022) (w 0x85c5f7409f8082 0x3062a288de8143 0x138a062c50313dd 0x7f434b83150562)))) (q (q (q (w 0x32e1c2865c818f 0x2022069c50d144d 0xd3c69240d59096 0x3e607686fe81e3) (w 0x33fa080c6af1865 0x35434d41038c36 0x1ff4335862d0f86 0x42607687c2820b)) (q (w 0x46e1ea83a91751 0x2a12093c7450f41 0x121c16980f702ca 0x4b667984fe8253) (w 0x33142e181ed054d 0x15e452a8b011752 0xf2c56b81f0825f 0x4bc1c083a90756))) (q (q (w 0x4ce18d8dbe825f 0x1c3209cc0d505b1 0x189437985071902 0x106407584ef102e) (w 0x110c19e8d8f142e 0x543fe87d308ee 0x286446c85150272 0x202433586d30c5a)) (q (w 0x576402881682af 0x543fe843f01a6 0x55c09c87d302aa 0x1ac21e41399012) (w 0x39467d8d9e82af 0x1e457587fd12f2 0x1b8406c806b00e6 0x554335864910ee))))) (q (q (q (q (w 0x1fc42a887d302bf 0xce408541618272 0xe1464d81e91692 0x275450382c1056e) (w 0x1fd432088770c5e 0x1f743e78c730ff2 0x11520b3c1390336 0x367c0b6c4111256)) (q (w 0x1ac0368aeb0ffa 0x192443b88d901b2 0x59c3e981551432 0x4843de416182c2) (w 0x21da0b3c7dd0ff2 0x7c20abc64902ae 0x5de18d816f9376 0xb120bfc1390fe1))) (q (q (w 0x2c74338418b9ac6 0x119410e418f88ca 0x6561f589d68323 0x6520ccc3391239) (w 0x11940b0817f0322 0x2c40c5416182fe 0x66c1dd417f85ca 0x249a0b0c1610323)) (q (w 0x14b422b81f300d6 0x5860b08808832b 0x4ca0dac3dd08fd 0x2bc443f41338af2) (w 0x1b8446383c309ae 0x205c3358641140e 0x1f4c04d80d50266 0x1fc4101846919ce)))) (q (q (q (w 0x11dc0cd88830272 0x58400a87fd1012 0x26c0bb41c38fc6 0x220c101817799ce) (w 0x5843f881c30336 0x35404841c38272 0x70c3e180ed0fa6 0x74e0b080150ffa)) (q (w 0x114403583dd1b39 0x17746cf841108aa 0x74c19987cd0fda 0x1fc4234880908ee) (w 0x3b40cd88830272 0x543fe81c30f86 0x5dc6cd41c382c2 0x220c09c87f10386))) (q (q (w 0x1fc209cc1610336 0x20240aa816185b2 0x187a0e1c7d302ef 0x8f432e41d398d6) (w 0x57c19a838503f3 0x231c4358615051a 0x10fc28a86410d4a 0x4e440e8819060a)) (q (w 0x57e40487d30386 0x70c08281570fa5 0x2062082c80902be 0x330444c415f8272) (w 0xf143b782b11876 0x231c0cd83210782 0x16ca106c64110ca 0x3ac1b2862518f2)))))))) (q (q (q (q (q (q (q (w 0xa3444c834304f6 0x14540cd820d1876 0x219446386a50ffa 0x24210ec0150c82) (w 0x106410e87c301da 0x1b844908443142e 0x19ac50c88650da6 0x202406a84770c82)) (q (w 0x543fe87f10fa6 0x202048c15f020a 0x2b440d38013098a 0x190443288990222) (w 0x19ac37084d70866 0x1082009c97908ee 0x39443f827b008a 0xa3400981a101d6))) (q (q (w 0x231c37084d70866 0x1454320866b12f2 0x10fc00a87fd08ee 0x35440c881d0fa6) (w 0x24408281391012 0xae035802a8027 0x2072009c0130fc5 0xb443fe80e50332)) (q (w 0xe1403c807301b2 0x1d2443b864905d2 0x2022c7d312b6 0x227c05083850706) (w 0x185443589d5051a 0x1a94463862f125e 0xc1428a88290c82 0x1ff4072891c8103)))) (q (q (q (w 0xe1403580d915d6 0x1cc32483350672 0x1d24146863b00f2 0x1143e9808112b6) (w 0x70c00981391032 0x256c14681f8808b 0x231c30a83850706 0x2022040c6410d4a)) (q (w 0x3b43244045808a 0x70c0ab87fd0f86 0x1f02048c7d3008a 0x244409880f141e) (w 0x1163f18139008a 0x231c13e81f3112d 0x2064146807f0c82 0x5743f840918fe2))) (q (q (w 0x2440aa80150ffa 0x11400981390fa6 0x15f42d840919012 0x81453881f10466) (w 0x231c44b886d03e6 0x4c09c88190c82 0x15c42628462820b 0x14dc444891309f6)) (q (w 0xf041c283830002 0x8f44e38a0700de 0x205c2ff871b051a 0x1f4c40e881901aa) (w 0x543fe81390a2a 0x10fc02281c70026 0x4e0828091060a 0x1cc0fa8385117d))))) (q (q (q (q (w 0x1a1c61480110686 0x26ac32085e70d4a 0x1f4c40c80d51192 0x543fe87c301da) (w 0x1f8c02281390026 0x18ec14587688027 0x1160cd87d306f6 0x11602285791989)) (q (w 0x2064037c07f00a1 0x41650787c28123 0x11409cc0910fe1 0x11942bd8d96808b) (w 0x55e02784230af2 0x20ca0aec0450026 0x2064028815f80d6 0x4c022842302ba))) (q (q (w 0x5760828818808b 0x2802022c0450fc5 0x11bc08884ad098a 0x5040a8814d09d2) (w 0x19ac369862d1132 0x29b404d81328333 0x66c4418d9b0b5a 0x11745484133808a)) (q (w 0x18b444c81990282 0x244a0ccc66b0d8a 0x8042d98537094a 0x1bc433083650a0e) (w 0x3ac1068623078e 0x8ec0cc819d01ca 0x30ec146827b04fa 0x1a7448288c7181a)))) (q (q (q (w 0x20642ff86430c82 0x154428a83050266 0x20743e987fd0026 0x1140cd87f1002a) (w 0x23240768ab28267 0x1ff409981998f86 0x4ce02280150fa6 0x71e1f5846708a1)) (q (w 0x220c00981330846 0x225a099c19b008a 0x1cbc1ad42018412 0x225c5768b33040e) (w 0x804230850d1442 0x2e44383800b005a 0x16b40dd8013181a 0x1140cd88831b36))) (q (q (w 0xb62022c7e30266 0x1f4c3f881339002 0x66c606801309e6 0x28fc34842018026) (w 0x30ec02842058a26 0x1f4c0cc87fc8413 0xa340314199802a 0x81440c807f041b)) (q (w 0x11400982010fe2 0xfac0ca42018fc6 0xdb2102c469032b 0x8143b4421d8472) (w 0x1f4c40b88c70d76 0x11410086410a26 0xe140fc8816840b 0xa343a482e90fa6)))))) (q (q (q (q (q (w 0x1454182881912b6 0x1141028641118e 0x232415e89f0840b 0x228410287d30f86) (w 0x144c1d187fd0c86 0x652102c201008a 0x1f4c2898641118e 0x8044418469102e)) (q (w 0x65610280450336 0x21fc1c0819f140d 0x3440b2828d0326 0x303446381c50016) (w 0x65440c86410332 0x16b43e98d9b102e 0x1140cd82050376 0x1f8c0098201009e))) (q (q (w 0x6662408a68832b 0x13c24081070e41 0x6540cc8012820f 0x1e0453687688333) (w 0xc6c19d8a0303e2 0x1e64100c4f31376 0x1ff43f882d9028e 0x20740ca80130332)) (q (w 0x66c10441998fa6 0x6660cc8138840b 0x41708c6f03e1 0xf0c143828310a6) (w 0x30ec03189270502 0x231c182851514da 0x30ec10640018c82 0x220c40b80011032)))) (q (q (q (w 0x66c0cc85ad0fa6 0x6a000c195008a 0x6661f788030f2e 0xab2104c0e90305) (w 0x20b43fe420d81da 0x60008190845f 0x1e6411e81471619 0x1ff4320862f0402)) (q (w 0x11440b8013020e 0x65440e80010fa6 0x2060408818820f 0x145408388170fa6) (w 0x2a083c305008a 0x16b46cd81c50252 0x13c0ca819b020e 0x1522083c0130002))) (q (q (w 0x130c196872101b2 0x4a608687c30902 0x6e1f584650035 0x1f0c094820d0ff9) (w 0x207408380010fa6 0x3172083c013032a 0x3034383800b08ce 0x13c0838d9b1106)) (q (w 0x66c00981950002 0xdac18a40018fc6 0x1fe4037882a8027 0x18d46328b4280df) (w 0x27844044107834a 0xb646da8a06832b 0x203466e87f48403 0x902106c66b0c5a))))) (q (q (q (q (w 0x2fc451d855700f6 0x1fc40ca8a6110ee 0x99c40480d5182e 0x14445138583041a) (w 0x1f4c0008a1912c2 0x8361c38650832b 0x8ee0008511127d 0x66c3fa87950401)) (q (w 0x4ce11d87d30266 0x29fc49381ff020d 0x11bc40b88151876 0x66c09984f3136a) (w 0x19ac31685ff0d3a 0x8ec3e98641118e 0x482099c001032a 0x28ec1204195964a))) (q (q (w 0x21dc00789310aae 0x155c4f6843b0c92 0x11a4605876883ff 0x25840ff841108aa) (w 0x21dc50c86e100d6 0x99c40488170cd6 0x8ec09980010b06 0x104407041ff8fa6)) (q (w 0x11bc4dc40e195ee 0x51c68c87988403 0x1c542bb42418282 0x326c4988385086a) (w 0x39411e8a071762 0x205c2c180e10ffa 0x6943468a1912c2 0x2584120866b0c5a)))) (q (q (q (w 0x205c3218a19120a 0x8ec3e981ff04ce 0x2d2a070c0010266 0x25e46e680e50866) (w 0xbd418f4133801e 0x7cc38883210b86 0xf74473874912b6 0x1bdc2ff871b167a)) (q (w 0x1ff4082806b0c86 0x21dc32480d90266 0x35440e88151032 0x1b840bb843f1012) (w 0x154407080010cd6 0x28dc03741058fa6 0x68c349406f8a22 0x13ac23784110222))) (q (q (w 0x51c3cc84f31ada 0x4e2099c3df0282 0x13cc056413981c2 0x1634106845b0f32) (w 0x159c2b6856f0466 0x14c438d81390846 0x1f4c40a88190bfe 0x384000851100de)) (q (w 0xb04487406f820a 0x275403985730706 0x21dc5438aef0e92 0x1f4c40e88151032) (w 0x17fc38d8809102e 0x190431786430dee 0x2b600080e100de 0x1f12082c1f9103d))))))) (q (q (q (q (q (q (w 0x107a09cc821141e 0x7dc498838300e6 0x1c6c577823d0e92 0x299c3e141778bfe) (w 0x81421f817683f3 0x20641208a87034a 0x205c3e9881d102a 0x258405684d304ce)) (q (w 0x286431686f7120a 0x384037866b0c86 0x243c2a7406f8002 0x15646648930815b) (w 0x1c5c39b849706ca 0x24141c183850c4e 0x84c0f240e18c86 0x270c08580e10432))) (q (q (w 0xfc31141778a0a 0x1a340d28931001e 0x125c160836706ca 0xe1431381e90e6e) (w 0x2414335862d0706 0x96443441ff8c86 0xefc5c98593040b 0x83629883350672)) (q (w 0x8ee0a084eb0665 0x8ea037c06f0fc5 0x1e442798d6d0402 0x1f340a08333028e) (w 0x28644b08643120a 0x1d24106895a8403 0x8ee2ff871b0aa2 0x9161c183850095)))) (q (q (q (w 0x1da2125cd6d0f31 0x1fc40f88a031a52 0x13f43cc89bb0636 0x104440a866b0d8a) (w 0x12043fe88cf09d6 0x50403780010496 0x95e06a87d3028e 0x1d24146823d0489)) (q (w 0x4cc3f88423102e 0x13ac0a68819102a 0x40a08147119e 0x92c03784810ffa) (w 0x3543e98141028e 0x3b4117424584ae 0x119c46d422f81b2 0x189c39b85cc8497))) (q (q (w 0x7661f481d884af 0x243c615850b0429 0x326c1c183850de2 0xa343a4895b00e6) (w 0x231c32186f70aa2 0xffc22b425d8c82 0x9ae2348263911e 0x1682136c06b0ed2)) (q (w 0x11a44eb83ff1732 0x9b428782c90ed2 0x19ac31681a50596 0x4037819102c2) (w 0x206411d88148323 0xe1419c86768477 0x1d244ad89c70706 0x8ec40c8305102e))))) (q (q (q (q (w 0xe1419c8ca68477 0x9b63a4895b0706 0x1bc000823b0d19 0x9143e9881d0322) (w 0x2074122819102ba 0x289c062888e82bb 0x646589800a818b 0x271c503867b1ae1)) (q (w 0xa56414823b9936 0x1ac3b484690321 0x19ac31681a50596 0x13c0ab850f124a) (w 0x364416415782c2 0x97440c41618d1a 0xc1414a425d902a 0x9b411d8826852b))) (q (q (w 0x1ff4072825d052a 0x18b40d2800f02c2 0xc140ab866b0d1a 0x91403780010fa6) (w 0x20b40fc415782ba 0x18b406c806f02ba 0x9140ab868d0cd6 0x55e2408a7880df)) (q (w 0x1f8a0aec06b17b5 0x3ac27a406f80de 0x1be41ef84430912 0x1b8436986c50c5a) (w 0x34340d941618cd6 0x3ac0d341f99106 0x13c437286170132 0x1bbc6a084730582)))) (q (q (q (w 0x1fc40fc881704ce 0x367c208843302c2 0x25e431686e1120a 0x14440e0866b0c86) (w 0x20743e98001102a 0x543fe84770336 0x58640480d500de 0x205c03584170d25)) (q (w 0x190c37b80c5014e 0xd423587f107be 0xc6c4dd81f10546 0x543fe81bb0136) (w 0x220c2d688091b36 0x1ec03a86c6814f 0x543fe84d70d26 0x29e0cd80a6818b))) (q (q (w 0x11c420986b30bc1 0x17fc39d81af0352 0x1ccc378866b0dc2 0x13540c341f98d56) (w 0x7e446180c50d66 0x1b8436986c50de2 0x543fe83df0cd6 0x105c46180c4830f)) (q (w 0x543fe83df09f2 0x3140c3850a818b 0x29c40c853113b2 0x543fe87f107be) (w 0x19ac37086c51012 0x7c2053c6430dee 0x26c18d89bb1a52 0x207405388831b36)))))) (q (q (q (q (q (w 0x15d2062c19b102a 0x1a9c3734187886e 0x12540c381f989e2 0x27620c3c4d70352) (w 0x119c22883dd1306 0x154468681870822 0x1b842ff871b0382 0x61e32186f70cd6)) (q (w 0x7e42b884370b19 0x1c6c26b81a9092a 0x6a633586e10bfe 0x69c363801111cd) (w 0xeb211dc4a50946 0x11bc11d884f0b8e 0x91626281f88477 0x914427849d03f1))) (q (q (w 0x105420e823b035e 0x61c28788170352 0x1cec44181c10ffa 0x1bdc335862d0bfe) (w 0x207429880150c86 0x66c0378001102a 0x58405380c51032 0x207400088151012)) (q (w 0x2a053c06f01aa 0x34411684670066 0x642618137027a 0x1fc42568035009e) (w 0x344c099846f03e2 0x6ec4678c271a36 0x19ac36980150ffa 0x66c4418d9b0b5a)))) (q (q (q (w 0x20540e0819d0282 0x31631688988067 0x68434984110d45 0xcc33580c5026f) (w 0x29c0e088cf0fa6 0x1ff400088150fe2 0x26d2062c06f002a 0x1ff4258846f1602)) (q (w 0x4d20b0c6d3002a 0xd1443a84eb030a 0x1a4c3e1845b0822 0x3640d080ed189a) (w 0x7c401a82a302c2 0x6ec18d80c51376 0x366c2d6866b0d8a 0x29c0e088cf1106))) (q (q (w 0x440a87f107be 0x1bc00a87fd0336 0x169c22e8712818b 0x2afc25880751a7e) (w 0x1c6c00a87fd034e 0x1b4c31685ff0e76 0x70446781370cd6 0x190c37b89d90a62)) (q (w 0x543fe881507be 0x1bc42a8850a80eb 0x111422e86b3136a 0x12c423784e70822) (w 0x19ac36986c50dba 0xf7c32186f713b2 0x142a09bc0150ffa 0x17d437886250836))))) (q (q (q (q (w 0x117421284c50d66 0x3ac0728c4d0d26 0x140c03a81370342 0xf7c062881913b2) (w 0x17fc39d87fd0fe2 0x1bdc33586d30d8a 0x207440a80150c86 0x233c00087d30066)) (q (w 0xce053806f0382 0x346c09a83450661 0x594068803701ee 0x16b40dd81c50016) (w 0x1d602788831b36 0x2324062c6a11851 0x233c01980750f86 0x190c45081c10ffa))) (q (q (w 0x1bc053819b002a 0x2ffa000c7e30002 0x2dec140810b0642 0x11ac4474033911e) (w 0x26f44848d1080df 0x14fc30584791b12 0x7c45568c1480eb 0x11ac29f8c110d7e)) (q (w 0x3ae14983cc814f 0x3aa05fc12b017d 0x1ec10440eb8652 0x4d60a581f080f7) (w 0x7c203ac0a700e9 0xd042e88b231622 0xcc2898074826f 0x132c06040758a7e)))) (q (q (q (w 0x59651080c082c3 0x25146ab825b1601 0x17442658986830b 0x1d404841878902) (w 0x90203ac7f10002 0x61416c881704ce 0x190c48285110fa6 0x28644b080910fe2)) (q (w 0x1d63f880750386 0xa3406f85450ea1 0x20640b087fd1876 0xb62048c19b026e) (w 0x1f4c0c387fd0266 0x1d404888150fe2 0x29a03ac0010386 0x24629f806f0a26))) (q (q (w 0x35b41d3846f12a5 0x2e340a08799119e 0x1f4c15e807f05b2 0x19ac321862d120a) (w 0x326c64c40a78386 0x265c0d28ab7046a 0x322c482866b0c5a 0x37e15e86431142)) (q (w 0x13cc3038d1b0b85 0x5043ca83a703ba 0x38c06e877b01be 0x1fe40e185150336) (w 0x2b4a06fc0a70f9e 0xdec1d384f31872 0x185c0ee861f049e 0xcbc193865f0022))))))))) (q (q (q (q (q (q (q (q (w 0xec0a0814d0f2a 0x136434685e7062a 0xaf432188a101be 0x66c05387f90f9e) (w 0x20b40e140a78386 0x36407687fd014e 0x81c0f840a78a02 0x29e05387f081bf)) (q (w 0x133c3238a8f0979 0x1e0415e813386aa 0x3b406e87fd0fa6 0x29c321890501b2) (w 0x4cc3bd41378a02 0x36407680dd0ffa 0x1362099c7cf057a 0x241409b81330b6e))) (q (q (w 0x1ff209bc0a70c86 0x4dc05380ed02c2 0x1f0c3f8807f09b2 0x3540d240a78762) (w 0x2bac035866b0c5a 0x29c06c80ed0ffa 0x2c00f81b0826f 0x2bac09b804f180e)) (q (w 0x36407687fd021a 0x25a43b4401f814e 0x29c26c806b00da 0x2df200fcbd7003e) (w 0x29e11e89310c4a 0x4362a08b970175 0x2a9a09bc50d0309 0x13cc18b419d899e)))) (q (q (q (w 0x9c42cb83d88343 0x171c44641a78502 0x188c37982de8353 0xdb40a68b41046a) (w 0xaf447c8cb30a2e 0x19043178643120a 0x67c63a41af83f6 0x69c0d781eb0387)) (q (w 0x231c317832101f2 0x190c32085e71142 0x543fe80ed0376 0x69e1d887c3057a) (w 0x6be3e98515003e 0x3246328da713e1 0x84c14281fb117e 0x67c0a8827b124e))) (q (q (w 0x18bc46386431142 0x8f400a87fd0c82 0x26ac03589688193 0x206440b80c9038b) (w 0x1ff40d7819701da 0xec400f87c3002a 0x67c658806283bb 0x82620880a683d7)) (q (w 0x271c109c2bb1066 0x1e4039806d0eda 0x7740f589ab00d6 0x1f0c0768515032e) (w 0xec400f80150ffa 0xc844f84197835e 0xa140fd83d9117e 0x249c1d382810512))))) (q (q (q (q (w 0x67c0a88a2900c6 0x231c32188a10376 0x1f0c00a87fd0c82 0x4c20eec8170762) (w 0x1e403982bb0412 0x7744d589c700d6 0x1ff43e180ed0a2a 0xec40d78197002a)) (q (w 0x7120f5c01f102e 0x65c07681eb0292 0x7c3e180150ffa 0x113c11141c58762) (w 0x34340d98969010e 0xec40d781c50a1a 0x1e40398212838b 0x7744d589c700d6))) (q (q (w 0x1f0c0768515102e 0x6bc0cb80150ffa 0x66c0e281bf0762 0x101448041eb803e) (w 0x225c5cf817b0176 0x6ec4d5806b074e 0x543fe87c301da 0x7c0cd81bf0762)) (q (w 0x7140f580d5035e 0x32440c40bb832e 0x5ee61d89aa8193 0x2ec076819b0192) (w 0x1f0c00a87fd102e 0x52205dc3b1003e 0x1034696414983ba 0xf745dc85fd0446)))) (q (q (q (w 0xb5c23781110e0a 0xc5418982b10642 0x21e45108a6f03e6 0x19ac32186d31142) (w 0x1ff43e180ed0376 0x2ec00f850d002a 0x5ea05dc3b1035e 0x6d422c419781aa)) (q (w 0x29c00184110d92 0x1ac03c80730576 0x1b4c07689ab138e 0x23ec00d41b58cd6) (w 0x6d40cf80630502 0x2ec0d7851509a6 0x1f0c00a87fd102e 0x29a00dc3b1003e))) (q (q (w 0x1cc03682bb02da 0x26ac4e3806b00f2 0x6c06a80ed0a2a 0xec43e180150ffa) (w 0x7c40b80bb035e 0x11fc1ee828e8037 0x7cc0fd8b410d96 0x3b40cf814d124e)) (q (w 0x231c33586d3102e 0x134c00a87fd0c82 0x6bc076819b02f6 0x1f0c00a87fd0176) (w 0x65c00d83b1003e 0x1f0c076819b0036 0x7c00a87fd0762 0x7e286810c8037)))))) (q (q (q (q (q (w 0x2ec0d781370035 0x13cc555401b8fa6 0x9942008452814f 0x1e345c6806b08ce) (w 0x15bc208875d014e 0x1f24531855d106a 0x18b411e87c512fa 0x258432088c70cd6)) (q (w 0x13c1d8801b0cd2 0x1dac68985808177 0x1e6c41a84f3014e 0x5040a38a8103fa) (w 0x2ec15e8ab7191a 0x231c32188a1047a 0x2ee1d8801b0c82 0x1e6c41a81df0ed5))) (q (q (w 0x32340a38a8103fa 0x2ec5eb82bd156e 0x190c4508817047a 0x6c1d88641118e) (w 0x15bc053878c8177 0x1f145e88a63171a 0x43611e819b0762 0xaf455b86a11919)) (q (w 0x18b411e80bb021a 0x231c32188a10cd6 0xec400d88170c82 0x69c0fe80f88177) (w 0xec400a87fd0f86 0x27544868c8c821b 0x2ec5eb82bd156e 0x2284463862f021a)))) (q (q (q (w 0x6c1d886430c82 0x13aa05dc817047a 0x29e27980a71836 0x4de1448285117d) (w 0x2e240fe83150ffe 0x54403c80a70f36 0x1a6c27f86310282 0x8f40cd8bd701da)) (q (w 0x2ec1c587fd102e 0x190c450866b0c5a 0x19a44b08641118e 0x5b600d83b10a1e) (w 0x7f41408c2d0625 0xf9c23f41979712 0x186c0cb86c90d6a 0x1cc15d83810006))) (q (q (w 0x26ac4e38a0700f2 0x1f0c07680c91132 0x2284463816d0376 0x190c320862d0da6) (w 0x134c1c587fd0cd6 0x205c00d850f0762 0x5fc50340c98176 0x66c0ea8649138e)) (q (w 0x205c1d88d170f82 0x4da0b6c0c90176 0x7f43378c8d00f2 0x21440a88a291712) (w 0x231c32188a1047a 0x86445f417f8c82 0x1cd412a881d0b9a 0x1cc64d870f113e))))) (q (q (q (q (w 0xac4159830d0612 0x281c0d280e301d2 0x18b40bf868d138e 0x5b42ff866b0e76) (w 0x205c11e801b0a1e 0x205205dc0c90176 0xe0445088c7032e 0x3b450386430c82)) (q (w 0x543fe87c30292 0xec406480bb0376 0x1fc205dc8170036 0xc52064c06b17b6) (w 0x2cf20a4c5011812 0x3640998b6715f2 0x4dc43341338642 0x1fcc3fb816d86d6))) (q (q (w 0x1ac03c8bdb0292 0x54411784d90a02 0x190446386431142 0x353c297819c8293) (w 0x323c28583270a3a 0x8d414486f3061e 0x19bc4628b4106d6 0x68c07487fb16e2)) (q (w 0x214432186f71142 0x5541d8801b121a 0xc5403c816c82ff 0x28a4486817f09b2) (w 0xec40aa815110a2 0x190446386431142 0x2b0c17d416d8036 0x1e644628281099a)))) (q (q (q (w 0x1da404b81470346 0xc8440a88190a36 0x3743c080d915c2 0x3e43fe82bd05f2) (w 0x190c45083b10d42 0x322c40e40978036 0x8d463581330c3e 0x265c035807305d2)) (q (w 0x25c16c81a511f2 0x3e457082f90ffa 0x2284335862d057a 0x6c3508643120a) (w 0x5240b640978762 0x4ce2a8801b0762 0x1fc4035824b0ff9 0x4cc16c81a50d36))) (q (q (w 0x206428d8769012e 0x2ec335862d102a 0x25e1d887c30036 0x19ba086c25f0219) (w 0x3b40cf81fd0026 0x24ea009c0150ffa 0x1cc61d8845106e 0x4c4d5806b00f2)) (q (w 0x43417c86a10576 0x205432188a10dee 0x6c05d85510336 0x1f0c00a87fd01da) (w 0x25a099c3b1012e 0x954615410d821a 0x8d410a88be8293 0xaec189889f108a))))))) (q (q (q (q (q (q (w 0x1a8403c8073026e 0x26ac45086f705f2 0x206406a8643021a 0x2ec2a88133102a) (w 0x543fe80ed0036 0x25e1d880970f86 0x24340fe80a711ed 0xaf40a08155191a)) (q (w 0x8f40cd83b1156e 0x190446386431142 0x2ee00d866912c2 0x2c4172818b0349) (w 0x271c503868d0c5a 0x14440c2410d8cd6 0x1f0c05d88168267 0x6c09940bb8762))) (q (q (w 0x29a05dc0970176 0x205c3348961047a 0x50406a81470f32 0x140406484d8814f) (w 0x1f0c06a822f014e 0x3222053c0bb0762 0x1ff43f8876916ce 0x36407682d90596)) (q (w 0x25c335868d0c5a 0x25e05383b10f86 0x326c0f4814906dd 0xc4c42282b3042a) (w 0x20540fe8c31062a 0x1bdc463807900e6 0x190c32089ab1142 0x1f0c00a87fd01da)))) (q (q (q (w 0xe0446640a78762 0x231c11e8013032e 0x205c32186411142 0x543fe80ed0376) (w 0x2ee40a83b10f86 0xec43e1825f0025 0x4e00d8097102a 0x4c17c82bd014d)) (q (w 0x1f0c07680bb0aa2 0xec404b80150ffa 0x82c1f240138036 0x6e07680e901c6) (w 0x1e415f82b5123d 0x190c45084d9062a 0x1a241f1891e812f 0x29e29982bf056a))) (q (q (w 0x7f4545831514d6 0x22843eb87b90faa 0x1f4a05dc6430dee 0x1e466940138026) (w 0x371a064c03b03fa 0x231402082510c46 0x38c07481a30cde 0x56c06481828083)) (q (w 0x24ca064c8650d0e 0x291c4ce41378572 0x2ec20a3c4650af2 0x31c0884137826e) (w 0x27ac618884501de 0x15440fe83df0d2e 0x190c37b86410d0e 0x4e0098dd6818f))))) (q (q (q (q (w 0x5263878c9f1321 0x16cc2378c031261 0x1ce20aac643120a 0x3534499416d8a62) (w 0x62e1c9897882ff 0x2fa20cbc0150ff9 0x11dc137408b8116 0x140c69c850c8337)) (q (w 0x4c00087ae833b 0x6be1ee88e6834f 0x221a0dac0130fc5 0xaf432086871246) (w 0x6fe40e81b50fa6 0x231c11a828504f1 0x7f4298864100b2 0xa441c1825680b3))) (q (q (w 0x1cb44e1873b0526 0x20620e2c32d0bfe 0x7760da81d5941e 0x65c40a80591031) (w 0x1f4c0df855103ba 0x6540da4059903a 0x1a5c3f841df80b2 0x3102104c81503d7)) (q (w 0x190c37b851d0a5e 0xa04563420b904a 0x1ff45bd81570256 0x1bdc28e86970a5e) (w 0x84e3fc85790c86 0x77c4128c1d0416 0x140c0df8305036a 0x98a0efc059030a)))) (q (q (q (w 0xc4a105c4690112 0x2dec1128227179a 0x1adc320852f0d0e 0x72c0fe811b03e2) (w 0x4c1058815039a 0x140c0a581bf034e 0x77c53d81bb030a 0x82208dc1b500b2)) (q (w 0xcb408d86430dee 0x65c02c81850a06 0x16640e81b503be 0x19ba02ecc3100b9) (w 0x5041b581b900d6 0xc4c06c80ef06de 0x190434381fd110e 0x46e1968601050e))) (q (q (w 0x2eea0dfc4e5061d 0x7362fb85f3151e 0x77e31b863d136d 0x61e11481870255) (w 0x30aa0efc4d103bd 0x3bc615420980f2 0x82e0fe83151862 0x4c1dd422586ca)) (q (w 0x173a114c305044f 0xbac07786170e62 0x30c40ac84ab093a 0x11dc4cc830f062a) (w 0x1f8415e81fd0316 0x19a400987cd0fca 0x19ac37086410d0e 0x6020acc643120a)))))) (q (q (q (q (q (w 0x1f544628867007a 0xe141058c908303 0x256c1748181057a 0x1a74146874901d6) (w 0x190434388c70bfe 0x20640c0c643120a 0x22c0d9841102b2 0x144451b81170ffa)) (q (w 0x22e02c85db0aa2 0x62e4ad832110c1 0x8a404587e31032 0x163a045c0590026) (w 0x12429784fb040a 0xa342ff871b060a 0x6043fe404985d2 0x1d24075895b0092))) (q (q (w 0x6d42ff869d0bb6 0x73626781cc8093 0x30c4102c0ef0c2d 0xcac3c381cd0ffa) (w 0xc5458389eb0642 0x2a043fb86a915c2 0x6d402488210fb2 0x190434388c7060a)) (q (w 0x1f72024c643120a 0x4c3e687e5018e 0x62c0bf8820818f 0x140c0c387fd018e) (w 0xc140458049190a 0x16432186f70aa2 0x90c05889648093 0xc4c01e800f04a6)))) (q (q (q (w 0x23144338ae1061e 0x7d4648408b83fa 0xaf41c28ae10706 0xa341a1808b0faa) (w 0x14bc57c845682ff 0x15bc515858f08b6 0x219c03582330ad2 0x32420e6c28d118a)) (q (w 0xaf4105c36d046a 0xca419181cd0faa 0x15440bf83210782 0x231c2ff871b0d3a) (w 0x2414320862f0d0e 0x6cc20881590c86 0x28dc02481971ab2 0x206402c85db0a22))) (q (q (w 0xc84066878082b3 0x237c3a884c309a2 0x7f435b40cd832e 0x334116c52f102a) (w 0xc140ac8c850a06 0xd0a0acc04900b2 0x187a045c28d0116 0x30c411a8315040a)) (q (w 0xca419187d3057a 0x2314433803d0116 0x816146855103fa 0xf0419483230415) (w 0x8143ea82bd02fe 0x65c02c85db0aa2 0x1fdc02e8ae0840b 0x6d410287d91502))))) (q (q (q (q (w 0x231c2ff869d060a 0x2414320862f0d0e 0x56402481970c86 0x190c37b81ea80bb) (w 0x7ae2818815032e 0x17402c8305190a 0x185a024c04902b2 0x23146188315001e)) (q (w 0x8d4648861f03fa 0xca4191851706da 0x65c146817f0782 0x14bc5bb405d857a) (w 0xf74237851f111a 0xc5406c84bf097a 0x190c37b86410d0e 0x8163fe8159899e))) (q (q (w 0x65c06c80e7059d 0x162105c62f0d0e 0x8ee21f80491506 0x219c17483290449) (w 0x1a1c46388550216 0x27a40f842258c82 0x4ce0998048848b 0x8ec06381870ff9)) (q (w 0x8b2063c0590266 0x31c0c280330a06 0x612019c0590092 0x8ec019804903d6) (w 0x188c01d89968067 0x322c4c681e904ee 0x39c1c2838315c2 0x65c300868701de)))) (q (q (q (w 0xa3415e86410bce 0x1ed43d287a712b6 0xc1400987b71296 0x1f3450787d88093) (w 0x2f202cc0130fb6 0x190c1948323070a 0x20ac05ec95b0e92 0x14542a881b503ba)) (q (w 0x16602c82bd0066 0x265c1e182771319 0x2b8416781410ede 0x1a1c31780d901ce) (w 0xaf40cb86410bce 0x124099c7d3018f 0x1640098033008a 0x16ca0f5c1b5065a))) (q (q (w 0x7ec283862308f6 0x7a430f83150cae 0x145c0a082350416 0x18bc482876f06da) (w 0xf0419483230d0e 0xaf406386410c86 0x65c0da81eb0fb6 0x14542a8804900b2)) (q (w 0x1260098033008a 0x6d402481951039 0x656077829c80b3 0x188c40e8c8b1931) (w 0xdb428b8235032a 0x11ec2e38ba90702 0x18bc48285b30b5e 0x154432086430d0e)))))))) (q (q (q (q (w 0x140c15e81970a2a 0x12402c87d3030a 0x6140ee40498066 0x207401980490a1a) (w 0x183434381be80b3 0x14bc4d241858c82 0x14340c2891303e6 0x26941108a9a830b)) (q (w 0x7c20dfc50d081a 0x4f4596874b043e 0x88c033868483bb 0x3d407d831308c2) (w 0x1ebc0f981dd01b2 0x1640dd8013008a 0xcc024850d037e 0x1242868a6f060a))) (q (q (w 0x2ee40c240458066 0x54510832d008a 0x6d4024803300b2 0x2a944ed4045903a) (w 0xa342c740498a8e 0x206415e80bc80b3 0x154400987d30fc6 0x11401985db0a2a)) (q (w 0x2f64848bfe80cf 0x52c5bd888f00de 0x11400980670a7e 0x2ae462440678066) (w 0x1be67b81a119aa 0x33dc0e4811f169d 0xc8466a40fb8bae 0x124c1dd811f018e)))) (q (q (w 0xc1407d804903e2 0x1f4c0338033008a 0x366a024c0130fc6 0x1e02037c5ad00de) (w 0x31c190832b19aa 0x19c019804500de 0x1be00987e30fa6 0x1bc404854d0339)) (w 0x65c01987d30092 0x4980ce 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,220453289410566),(9,1581242),(10,1761313),(12,14161666199),(13,2878011861310883684362),(14,74962256118053584033284126),(15,1085496718316191858),(16,118208171581585),(17,105560700026912),(18,74960485185573310926422046),(19,136903090692231),(21,127008023109647),(23,54710497992602620552970380),(25,129208052826167),(32,32040334510305874335195159),(34,136355213951031),(36,129205099454519),(37,17115128948447671664629547641424011282),(38,7637843847213172793483),(39,14698537099),(40,508942494168506382),(41,465521978768795551508016021619),(42,126456051400746),(43,9187564034427402395801),(44,1657386792527921217),(46,2268332881595202464728532426437509550483444934869984403489),(48,65289926773522866186215450),(49,128655343091726),(50,968389382498361479),(58,62266764097647847332380703),(61,10551893424771143294983),(62,213860313350159),(64,72539497239512424405975072),(65,11437499269896189689875),(66,409845160357314579),(69,53175408126124311449108911535027585079),(70,7895918115859816964126),(72,1121528813869736051),(75,2332742040212665789989130447609878),(76,517972787932028935),(77,132505983500321),(78,767597784842121304715385258015),(79,58830448975883),(80,166030081343529),(81,136903627571381),(83,19109944616644284822007526763276951590),(86,17780513692762464603740402656567509002),(92,7896026205551422775430),(93,4746653355894327899029282692218902),(94,9187419906594473083024),(95,9187460451637449138290),(96,136904701575282),(98,93700237342110632129257503),(99,48059044373584878022090785),(100,1072090532207288853195393327126),(101,50180425807610790075323053543805812778),(102,1121523858214936609),(103,826971452515142071626267508750),(105,8892389116448660373618),(106,119859249930267),(107,2398324453952643661847),(111,1040430481513177223),(112,60150000983179944355979436267078639656),(117,11806425149669825126432),(120,75263602079690012673384598),(121,25993897478173524536410118),(124,93695994163116321102151711),(128,4316916457402001621031),(129,3763487110841554255878),(130,50183103494211076549645555246727299116),(131,53175245827218287413376574920107081734),(132,100061396852759),(133,35737886392352),(134,34458333727990772299718682),(135,136904701567183),(136,47834259308566),(137,963870386419859607),(138,16175161393),(139,1121516168412782707),(140,990912328974418034),(141,3245579238090566483229600565911607),(142,127008023109785),(143,121506236358689),(144,96722957958226299228446752),(145,391858252256043039),(146,1085496718316462287),(147,5801383212056397883288890477117471),(148,571994494771501884832362676289),(149,995415378846400626),(150,26296202859673312393682958),(151,53174150465736472381133612796573392928),(152,113813010653326),(153,56220917194645391295307809),(154,132503232118839),(155,60154828196664102148691861537802240038),(156,72544035498873316356661280),(157,1360130522537607185),(163,132506923524303),(164,9187496464489939107954),(165,16174653495),(170,66194370739048437453832234),(171,1085496717511155826),(172,5050852361142391573011155040747558),(173,1288047087694594070),(174,129207314800655),(175,13893189647),(176,136904701567090),(178,136904970133618),(179,6490985164274471613622610211487776),(182,36574175471421784959795225),(183,990886487297073266),(184,8117112376369988698144),(186,1058466873409495179),(187,60150000983179944356001954265081249824),(188,3383607),(189,927828386737504278),(191,33800793904509212887382191546790508010297641861175),(192,38219077704142980771930083788339994656),(193,1288047087694561294),(195,136903627751538),(197,1121458986961870880),(198,8671010155020405497970),(199,1085494518420725942),(200,936862531745595530),(202,1396163716932059143),(203,704545),(204,72846304013949990100975730),(205,75259875432023017860251670),(210,1288047087694594062),(211,16644522142),(212,134697892593714),(213,12765664863547799822362),(214,1121528813870399654),(215,13208765039629923311654),(216,127008157327526),(217,1058470170803519626),(218,1523776),(219,8671010164368804855922),(222,136905372664015),(223,1058472918240010354),(225,91276150149420263764385819),(226,299615948062353614214760161312),(227,127007486197905),(229,105563586428961),(230,500945827515364190231966194145681430028343),(233,16624648679265192862998538),(234,1080930435384926240),(235,15503925414),(236,1085496167688233167),(238,5030572429837740257951814373261448),(239,1121525510368862322),(240,1058466323385409650),(242,517972787999858726),(243,111234457600773039487164461),(244,222104838832168),(252,51132928458780),(255,19940752678826947523659278679084892191),(256,475425194379431181811578036251),(257,100615783194655),(258,5050775599489378770818591887867942),(260,6125438744705404007011740865937423),(261,8782677069861553143563169214767127),(262,911160443089524823706361634873),(263,70730646814484620961644594),(265,2765620475869759903929531384407577173535539232),(266,1612345298024603689),(270,11585037196439035723821),(273,1040455772025569414),(274,31133049881311941774147616),(275,12483739806),(276,12483543095),(279,986350994248163351),(280,85214298890262),(288,7505387888132492529156450611879963),(290,1121528810447372433),(291,129207784399021),(293,118211392708750),(307,128658296430691),(308,1531968),(309,1085496716705276046),(331,33852284366665173325643792),(333,71946777681972486200700469567958466566),(336,132506990280849),(343,8634112159971199967296),(353,6491128712119761822664052644716562),(355,490934145187741745),(357,1288047087694594065),(358,102816485367922),(361,100617327632498),(362,102816350888050),(364,43432857034778),(366,837768498751094899),(379,136903963377778),(385,1058472920454586482),(392,16926990841650492131721238),(398,136901077311602),(409,8043645209524696244251),(411,35736879628313),(415,4169450606049607680042),(417,1441214007528095800),(419,9150287688078612226075),(430,74962256118053577792389152),(432,35737886261265),(444,1103502319323422907),(445,113260302041103),(452,26599578134303431016497166),(453,8338914727845095194738),(455,2250764014361208225820),(465,1040455773166624883),(483,1441187618913452080),(484,1441187618913452064),(485,1441187618913386528),(486,1441187618644951072),(488,2398324453952576544793),(489,614090802635648843658031538208),(505,8892371096552592826482),(515,355820107911659551),(519,9150449851751534698528),(527,269898132273184108093777444874),(536,74962256289203565623779360),(547,1504246261309063182),(548,1040445322906222615),(549,1504245711217672206),(561,378346904155160592),(570,747790745615525802462866235440),(576,120410953375858),(578,118211661160562),(580,103367400792108542871592982),(582,117661905338483),(584,282276625491981290012196208671),(587,112443752355270242096021554),(591,14943150779228091572246),(597,1558296054712647754),(598,1540279456911474710),(599,1540279456911376406),(619,1558295504352788506),(620,17594266599438),(621,1771058585456223633422),(622,19647110820264355939139598),(624,121510397894811),(635,136903291977842),(639,10551929453568162258958),(640,43432857034774),(646,129208120270962),(648,15436898419),(649,15705333875),(651,1414163272303001611),(660,9150666053128802877545),(668,4132543606550396543020),(669,1121516715685077106),(677,391843406298734606),(706,1044962122311057585),(708,8855491060922825105507),(709,7261850416460390540085381659287594),(710,1657386792527921232),(712,1657439569421631536),(713,1657386792259289136),(714,503637843795665278202165327131776219758632),(722,1121515068900687986),(725,11806461178467179749408),(726,105563720712225),(730,134705409843314),(732,134704335839346),(733,124808731189362),(735,8855473083357954768918),(736,134154512908402),(738,1085494518957596854),(742,113652751966364216383176756),(744,16712114290),(745,1121528813870055600),(746,842271545871089778),(748,1693419987324829752),(751,113648177709826069652488308),(755,30790016974870),(756,544983387359035417),(757,11806781000567618994208),(760,136905372663886),(764,4219216619733198971022679922016392),(767,413),(768,35738154893360),(775,1116998272919207993),(777,70730646814484068185931814),(778,1441214007528095776),(779,213856219643910),(782,218254266155014),(783,213308745809960),(784,34456636623030742931537938),(785,222652312666118),(786,224851335921670),(787,224853617901608),(789,16926990841650492131688462),(790,3514655),(791,3547451),(793,1053947878403735595),(797,58030837683970551069270030),(798,1121515066619011186),(799,3383583),(800,432),(801,420),(802,1058467422024474794),(807,3318049),(809,218256548134952),(810,220455571390504),(811,3187043),(813,1017933926738837618),(817,164380478373928),(820,416),(821,428),(822,424),(823,56628540162062),(825,72544035498893660140527648),(830,1697887849535553558),(831,34759015656392788417978390),(832,32438948806682),(835,3547447),(836,4243233078742939418662),(837,3416379),(838,17594266632214),(844,8855301948767514066976),(845,10551929453568162258970),(848,15436529703),(850,3547457),(853,3285347),(854,3318087),(857,1824024375511933004),(859,57181517660198),(861,1950094374927065105),(862,986399381619105906),(863,1085494517749325969),(864,9150512907648506642489),(865,3481935),(866,3514703),(870,3383639),(871,355814609279770649),(872,1121520566660677746),(873,3514711),(876,1117024653345742880),(880,3514715),(884,15436406921),(885,1058466323049701515),(886,11806208973589243494429),(887,111829881547431942942285874),(891,3449191),(898,12617969311018801094687),(900,1121520564580032626),(901,517972787932479526),(902,63779392733266),(903,136904365719666),(908,34456525915544701768908806),(913,15975173128198677585934),(916,1099002568590942322),(917,136905036890226),(918,544971292731113504),(919,124256962101362),(928,13577312604387052888081),(929,1117022462577901683),(931,1040455773166624934),(932,62126769537056),(934,96723215973969593341706272),(935,74962256307208068395270259),(936,136904768422002),(937,1121511768487010418),(953,69520835551190740497858602),(955,9150404799259365212192),(958,963870386419859479),(971,8892371094353368023154),(991,8486186851288941322263),(1007,132505044304014),(1013,34154552733074675485425696),(1032,503677388429974213412066372579163946541100),(1037,9150449851753615007760),(1048,131954281414705),(1050,1360149212691685393),(1054,124257364779122),(1055,136354877808745),(1056,8486340029205837258813),(1060,596758433233301089616807788576),(1062,132505849405495),(1065,58827899101234),(1066,35738154827808),(1067,3481959),(1068,136903963148402),(1069,136903694680178),(1071,119310904770702),(1072,16711614578),(1073,544997684231667760),(1074,3547423),(1075,1360143716006101034),(1077,1441214007528063008),(1079,9187564044872695849074),(1080,114363101986887),(1081,118210788794503),(1084,1121525515335155826),(1086,1040455773166420102),(1087,1360145915297792014),(1088,990912327095312498),(1089,105563720646689),(1090,517972787932512298),(1091,11437526296992653131814),(1094,63779392602162),(1095,132506923630800),(1099,129208119771250),(1100,1288072926217846806),(1101,1085497266461343889),(1103,3221569574),(1104,3449143),(1107,3481903),(1108,4169256925423013724174),(1110,1080977173152120881),(1112,11843201539279130247199),(1115,23878351220444054044270614),(1119,17833685210871661313736710),(1120,1292563332980850710),(1122,56628540211214),(1123,3547439),(1124,136352328237113),(1126,32989308600346),(1129,292764764185214993),(1131,846778493180615152771327410182),(1132,3416411),(1135,136904768684146),(1136,65289927304997659861041304),(1139,13208413754460270542886),(1140,8633787858466026315806),(1141,864777997457432606),(1145,8634112156672665083962),(1146,16175169712),(1149,16175014064),(1150,3481969),(1153,1058470171944542378),(1154,3449203),(1157,126456253825191),(1158,1035947773277192231),(1159,3800263490556664102922),(1161,66527433523256),(1162,113808983597127),(1164,14765433011),(1166,1918659564040838266886),(1167,3947837442596651810822),(1168,3416435),(1169,15435489319),(1170,1017933924591100018),(1171,1360145915297710094),(1172,9150639008432972570679),(1173,132505178595344),(1174,1116976274834137143),(1176,58830449360938),(1177,1612345298024710199),(1178,134155049861276),(1179,129207784136843),(1180,8634116677871190278351),(1182,129207784038539),(1184,792356587177400500631468638240),(1186,132506923581610),(1187,927847086958313487),(1188,134156593750236),(1189,7084369466306188484638),(1191,1445686270402904086),(1192,118207567044679),(1194,11437233557518913028111),(1195,3481963),(1197,62126769504288),(1199,13356510121307381817403),(1200,3416427),(1201,1040451924943102066),(1205,1121528264315601077),(1207,1042382087290659613793833115686),(1209,136905372819663),(1213,36574286156372784414244886),(1214,8634112154473641828406),(1215,119310971953294),(1216,968389382498336903),(1220,31435871731116144759070751),(1223,1058466323049431179),(1224,136904365981810),(1225,233649442471950),(1227,517946396431958042),(1229,986407080079573106),(1234,1058473471284396146),(1235,819734300642762767),(1236,716158662482206859),(1237,17044175241230),(1238,1053968764360261670),(1239,3357685767219580125190),(1241,8080637785666051260531),(1243,1121515066552057970),(1245,120958427046002),(1247,9150666050926558773335),(1248,1302582),(1249,35738154893344),(1250,126455716831366),(1251,58827831918618),(1253,136903694557298),(1254,7600923336362504224790),(1260,13208413754460270772294),(1263,1121530463808970968),(1266,1017931725836279922),(1267,1098998718152204402),(1272,11437373169657520209951),(1273,1058472919313989746),(1275,134156526633180),(1277,1121528814205984976),(1278,11806425149669825052697),(1280,26297235985448724523532298),(1281,35736275640337),(1283,58827899101210),(1285,936862535235395729),(1287,544997681681326112),(1288,596758433233301074223644999712),(1289,1630433372470599739),(1292,3408064),(1293,136903627563161),(1294,134155184070813),(1296,129208120189042),(1297,1666466567536140370),(1299,1085496717980942542),(1300,8855419042361449373723),(1301,1657386792527724609),(1303,132506923532469),(1304,118211594018951),(1305,515045622238861879591110434838),(1306,16926990787607296603275286),(1307,1058470171944542394),(1314,127008090284182),(1315,16175169735),(1321,9187307295161499943057),(1324,109412029908202684592807978),(1325,127558852591715),(1329,517973337956999210),(1330,198465338834984),(1335,15503999142),(1336,1360149214235279398),(1337,896339319089276680710371368990),(1338,8486213926214093299735),(1339,7933032279291144028298),(1340,132506923491538),(1341,16175161561),(1344,1080990366620844071),(1345,136905372819534),(1347,108203325485551235583762470),(1348,7464223873909382567510261274902572),(1349,886435798775119776134854410298),(1355,886435798775146797732618633280),(1359,1121528813870399704),(1360,12618090908207934595091),(1361,136904701657295),(1364,120906233092572646318964786),(1367,134155184070837),(1370,1288072926284996630),(1371,517972784979566618),(1374,132506923434153),(1378,864788446711185552),(1383,4219216619733198953004432920502408),(1384,517963990832963606),(1390,91281500304240868482957350),(1391,119310971953354),(1392,11437499272096421175334),(1396,120410080764061),(1397,1040449725315334286),(1399,13577348635934797389889),(1401,114363102478351),(1404,136904768544952),(1405,1121528812326559913),(1407,113812741644303),(1408,16175161520),(1409,17531416866987303042629638),(1411,117276946628805965713432614),(1413,1121523315305160857),(1418,12618090910408166268950),(1422,132505782657231),(1427,1771058585456223633425),(1431,9150449851754554531870),(1434,136904768397465),(1436,11437274089914821189654),(1438,968387732626915470),(1441,213309618290737),(1442,1824007878944710662),(1444,222105711312945),(1457,120410080534685),(1459,15638126742),(1468,3506368),(1476,11142315362309506523184),(1477,435806883542358030672054009992),(1481,13577348635934797389872),(1482,66498004470788910746787873),(1488,1121528814205984944),(1490,136905036882101),(1492,134156593750204),(1494,58034933307062961994530849),(1495,1121516168547033234),(1496,1630362445917470779),(1500,136353804386393),(1502,8855256894083166822423),(1508,111611974221965),(1512,927841589400092687),(1516,136905372827855),(1517,129207314800782),(1532,990905181343809707),(1538,11437499272096421175318),(1540,1035941176207327271),(1544,1121528813870252205),(1545,91282754872004455023558670),(1546,9187564043226314096808),(1547,119860592730187),(1550,1117019163639873575),(1551,1085495067438088337),(1556,11437373169657520111647),(1557,747734221765796387574675292166),(1560,11437373171306787553299),(1563,118207768879242),(1565,13825720335),(1577,91284894117785883143143462),(1578,12685107368),(1579,108203325485551235583762487),(1582,1040445877024596103),(1587,12027750056905220087814),(1589,1751930493697449994),(1595,113809185423495),(1602,1121525514999611506),(1603,891425031574052344718489354278),(1606,767614100285683726121861111835),(1608,7504788693721075031186426613301288),(1610,13355951674954057474093),(1611,132506990731430),(1613,222653185146895),(1616,132506923434160),(1625,1414189110893436978),(1634,132506990731409),(1637,132506654736529),(1638,936862535235256395),(1640,1010270902122921203043815292947),(1642,136904701313177),(1643,136904701304985),(1644,66498004475292510776819745),(1645,1010267275345448851108805279782),(1650,9150404801458388541468),(1651,1085494517682217105),(1655,16712106168),(1656,1121528812259319953),(1658,1121530462130839705),(1660,9150666030035837517881),(1664,9150404794861318774800),(1670,129206508986507),(1672,1121528813870317752),(1691,129757070459037),(1693,1824007880823758854),(1698,13208386729564038815799),(1701,1080992565912535083),(1708,129207784562827),(1709,1819516375354712104),(1715,1080977170870697999),(1716,55616380669045303061651592),(1718,120410617389210),(1727,1085481322938507406),(1730,93696215650149293718151206),(1741,105563720744993),(1743,12765664862997775466522),(1744,9150638968851158327395),(1750,8486322015906839584791),(1752,1121498023584923801),(1766,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1652033c4d119e9 0x256c3a480eb0646 0x34445858db080df 0x21e402240fb89a2) (w 0xce02483050066 0x2aa2022c5891041 0x12648f8655057e 0x304c53882530132)) (q (w 0x14c429986150646 0x1f343ec869903fa 0x1f544798a8b0fae 0x17fc34e83050026) (w 0x241437b8641118e 0x2ec20c2c0330c86 0xabc54b8b890b0e 0xc143f287e90fce))) (q (q (w 0x7f41908204833b 0x207c0bf87850302 0x1a1c2ff869d104e 0x6140ce8905057a) (w 0x190c37b866912c2 0x4c0198641118e 0x283c4fe88290bb6 0x6742ff869d104e)) (q (w 0x1bdc3348961030a 0xcc32088c70c86 0xefc570417f8026 0xaf442981fd1712) (w 0x34ec69b890c8303 0x2a240f481fb0ade 0xa344ad80eb14e2 0x60441081391082)))) (q (q (q (w 0x214c1c08383070a 0x6740bf823d156e 0xc140098185057a 0x231c2ff871b0d3a) (w 0x190c37b86410d0e 0x4e6019866912c2 0x231c009819d0f99 0x258432186f70c82)) (q (w 0x1c320bfc0330cd2 0x12a448f85b305ce 0x14cc07780e714e2 0x1f6405d81fd1266) (w 0x1f544798a8b0fae 0x1bdc32088c7060a 0x5fc0198643120a 0x174196808a8177))) (q (q (w 0x17fc34e8827103e 0x19043178687118e 0x5fc0198643120a 0x17609c81970176) (w 0x19fc0a0820b1b59 0x17411e8ab70302 0xc1409c81970176 0x5fc3208687118e)) (q (w 0x209c146894080bb 0x4e6182840e8177 0x4e40bfc1d51055 0x1a7403788268273) (w 0x190c48282bd0bfe 0x2dc0d4860480df 0x7ec01d856f0c2e 0x29c443f861f1512))))) (q (q (q (q (w 0x1a7414680eb10d6 0x190446385ff0e36 0xe0c1c08ab7047a 0x61615e8853070a) (w 0x20620cec48d1ad9 0x4e42ed806f030a 0x17400981b50a2a 0x123202ec7d30066)) (q (w 0x13cc6b6819301a2 0x39c0fa891c80df 0x19fc5388383070a 0x8f455b88530076) (w 0x654463881700c6 0xcc3208687057a 0x1ed201dc28d032e 0x5041e181c30416))) (q (q (w 0x352c55b88530cfe 0x1f4c15e803b104e 0xcc32088c7036a 0xbc44b5403b80ba) (w 0xcc182870f0292 0x1514066405d8076 0x117c2aa84468273 0x1c609d874100e2)) (q (w 0x4ee29481c51051 0x283c09d828d08e9 0x231c3e9803b0fc6 0x206400980330c82) (w 0x1f8c14680548277 0x1f4c11e8013060a 0x2e220c2c033102e 0x1fa4415811b0786)))) (q (q (q (w 0x205c3d781851042 0x231c09d81bb032e 0x4c00087d30c82 0x283c40e413b8066) (w 0x5fc3f44185836a 0x32520bfc013030a 0x193432b86530a12 0x39c03e41858c96)) (q (w 0x1acc46b841e81cf 0x15746338571007e 0x1cdc28485cd1762 0x189c0f486f30d72) (w 0x258433586d30e76 0x7d4146887f0cd2 0x231c11e8a7103f6 0xd0c1c283830c82))) (q (q (w 0xfe2ff869d065a 0x61445f85e9039d 0xe1401f807100ee 0x7d40fd83870706) (w 0xa34538834310fe 0x65c28a87e3065a 0x231c2ff871b0d3a 0x258433586c50c82)) (q (w 0x207440b823d0cd2 0x4ec00980010fa6 0xfe019817f0076 0xa0c65982b30a71) (w 0x190431789130786 0x187c07385e680e3 0xfc40c40e7917e 0xf1c183889e807f)))))) (q (q (q (q (q (w 0x32cc15987e3058e 0x15bc21a872b0702 0x1a7431789611762 0x17fc32086691262) (w 0x1742818817047a 0xec0198013007e 0x284c293403b8fa6 0x11a41ff8a0a807f)) (q (w 0x13cc0c7405d983e 0xe3c0fe8d848277 0x1a84570417f8faa 0xcb44e1830502fe) (w 0xa1c14186410d0e 0x5fe0be81b50e5a 0x2d8a0c2c3050b89 0xe40c28809085e))) (q (q (w 0x265c0578d3b0c2e 0x7ec1388b4303d2 0x1f4c1c18c0515c2 0x1904343822902fe) (w 0x270c39682870506 0x144c0da832d0076 0x4c19685eb0066 0xe60da85ff0d3a)) (q (w 0xd84114805d0ed1 0x1cb4140803b065a 0x257c30440af836a 0x4ac3b687630ece) (w 0xcc18280210716 0x30c403e40218452 0x1a843f88b43124e 0x2bc01087fd102e)))) (q (q (q (w 0x1cb401983050a1e 0x25843208687118e 0x1f4c1c183810cd2 0xcb44e183610072) (w 0x296c5d84021836a 0x332c2d0876d07f6 0x8447a856f0a82 0x25841b080330fa6)) (q (w 0xec39682810cd2 0x1a742f581b5065a 0x6d419680130bfe 0x46c40a4021903a) (w 0x15201cc1970376 0x8f418280390786 0x205c0da82290fa6 0x39a01cc0330042))) (q (q (w 0x156008807703ea 0x1c432784c7039d 0xa0c14382b303d2 0x65c30088530516) (w 0x325a038c32d102e 0x227c0f98541007e 0x160c0be80710786 0x8f428a866912c2)) (q (w 0xe0c2e6403f902e 0x1aac300852f0e66 0x15bc28482810b36 0x2f242ad8931014a) (w 0x11a404484550822 0x19a44b085ff0e76 0x1de1408cca80e3 0x227a03ec32d0c02))))) (q (q (q (q (w 0xe141c1887f00aa 0x1c43f8807d0786 0x8f4063803f0396 0xcb401c85150fa6) (w 0x8a40da80010296 0x4c40b81970376 0x8401d8641118e 0x339c0b740018066)) (q (w 0x440e40218276 0xe615a838e8003 0x1c3c0a482ef10c1 0x156532853c807f) (w 0xc3c12a82870071 0x190434389c30216 0x8dc14188668073 0x161410f85d280e3))) (q (q (w 0x1f629f8527182a 0x1414070821d1021 0x258437b86410c5e 0x190c48282bd0cd2) (w 0x7f409b40898652 0x1f9c3f282af047a 0x190c33489610dee 0x2d8c02e842e814b)) (q (w 0x34ec3d7880b1352 0x9d45a48997020e 0x1e6c1c1828104e2 0x7f40fd80d90ed6) (w 0xd8437689c30216 0x17fc34e8ae1180a 0x19043438865118e 0xcc3e9803b014a)))) (q (q (q (w 0x8143c2405d8026 0x231c0fe818101f2 0x2be15e86410d0e 0x32341c281fb1239) (w 0x271c429814d02a2 0x231c057881f047a 0x2be15e86410d0e 0x89430b83bf0a2d)) (q (w 0x5643fe80ef1862 0x60418a8785160e 0x18bc34388c703fa 0xcac19082bd0c82) (w 0x3d40ce880a818f 0x440dc8d3b01fa 0x21fc44f81d100d6 0xe141df884103d2))) (q (q (w 0x8f44e388530282 0x1ebc063881f0f06 0xc8c1958329015e 0xaf4052805d0642) (w 0x190446380330026 0x143c01f80010fa6 0x460008033060a 0xd8408580770ed1)) (q (w 0x144c3a883210fc6 0x4c008853f00fa 0x401d8033060a 0xc14289807c8023) (w 0x17601d80010066 0x237c61481f303ad 0x1ff429f87510642 0x9641b6407782c2))))))) (q (q (q (q (q (q (w 0x1ccc32a823914c6 0xabc1758497042a 0x18bc3f3820f0fca 0x190c48286f70c82) (w 0x31e0388810815f 0x1f4c00980330149 0x1a1c4f887af0266 0xaf400881970c82)) (q (w 0x22440a40a58fa6 0x1f4c15e80a5015e 0x176c01d85830026 0xfc01988170002) (w 0x401983050a1e 0x14fc066805d0067 0xec00080110066 0x4600c85a48003))) (q (q (w 0x832019c0010f85 0x17fc1ae895b0e36 0xee40d3403b8f8a 0x4c319403f8066) (w 0x231c1c180ca80bb 0xa34320874912b6 0x205c04087e28113 0xca040c0010026)) (q (w 0xda402540a58772 0x367c0558383070a 0x1eb4005828d0e92 0x2022025c7b50f62) (w 0x2364208804b1b9a 0x1ff46ac8a190366 0x89c0138013022e 0x1f4c2888a37007e)))) (q (q (q (w 0x62c01f404b836a 0x32e2af8ade815f 0x6d402580af1031 0x2f6c0e3808e8097) (w 0x1dfa047c04f0846 0xcdc20887751b9a 0x15bc648856b19aa 0x224544823306ca)) (q (w 0xc8446c89210e36 0x28642ff8383070a 0x4c3a4895b051a 0x14542a885db0002) (w 0x9c08787fd011e 0x1f4c40c803f044e 0x2a8a044c04b036a 0xfc02580890a1a))) (q (q (w 0x3dc01b8d688097 0x366c0138d0d0016 0xde2d683491106 0x4c025803f044e) (w 0x1d8403581308097 0x231c1008835034a 0x24c431686410822 0x1f9c02e82af0cd6)) (q (w 0x206402580130f4e 0x2c0c39a849680bb 0x22603c80731936 0x1d24028892105d2) (w 0x1a6400580ab1432 0x176c000801311e6 0xfc01388190096 0x2be2047c04f044e))))) (q (q (q (q (w 0x2be233845707fe 0x2c11e80ab0159 0x1cc08280af0eda 0xe14190806b00da) (w 0x256c31d88c70706 0x400986410e92 0x13c0138819051a 0x23c01f804b044e)) (q (w 0x34dc3c5408f80ba 0x1e9453983870ade 0x1d2404789610702 0x206402580131432) (w 0x2c42d9405d80ba 0xba4044808508fa 0x28643a480511242 0x1e9447986990fa2))) (q (q (w 0x176c00080130fb2 0x26b2047c04b007e 0x326c48781e90a66 0x286c3c240ad80e6) (w 0x1a3407280db0ffa 0xfc160814d138e 0xe140568104815f 0x1d244ad863b05d2)) (q (w 0x231c0008013051a 0x7fc1b840ad8c82 0x11451481770142 0x2b44108d4b104e) (w 0x1a2c4b088c7015e 0x176c0098a190c82 0x23c0258227007e 0x243a056c05d036a)))) (q (q (q (w 0x248420e862719a2 0x24c4174838503ee 0x42c42a889f1432 0x1eb43d9828d047a) (w 0x2b43da87b111d2 0x176c00981b5011e 0x17602e804b007e 0x9c02789250015)) (q (w 0x432047c50f007e 0x4c3e687e70666 0x62c3ec40ad8002 0x28a434040af807e) (w 0x1c3c158818b1a96 0x23c05680af0a1e 0xa240f4408f807e 0x243c49382791936))) (q (q (w 0x12c0478226815b 0x62c3da408f80ba 0x4c02e808f0f4e 0xb4c29d405d807e) (w 0x145404087d2811f 0x2a02ec04b00ba 0x9e013804f011e 0x8f428280a103fd)) (q (w 0x9fa040c641118e 0x1a54039865303ee 0xb0415b8391015a 0x4c10089c7140e) (w 0x15cc2828641118e 0x18a047c23d14c6 0x1044047828d02be 0x80c0be8815110a)))))) (q (q (q (q (q (w 0x1f4c40b823d044e 0x2a8c02e88190096 0x12e0258513007e 0x16b4025834910c1) (w 0x89c02e803f0026 0xfc4b9804b8f5e 0x90404088cc80bb 0x8f440a826702ee)) (q (w 0x258449081b5102e 0x1742c185db1432 0x1f4c01f804b0026 0x17602e881680c7) (w 0x3540bb8081140d 0x25840da805d102a 0x4c2c185db1432 0x18c3e9803f0096))) (q (q (w 0x149418c8af880bb 0x14fc0a38513035a 0xfc02e81bd163a 0x2c7202ec04b044e) (w 0xfc11381bd004e 0x9e3d7805d0096 0x176531856f17b1 0x8f402e886f0489)) (q (w 0x33c440a8037102e 0x16b43e98cd71106 0xfc02582270026 0x1eba013c0a5004e) (w 0x4c01981b500ea 0xce00089c1004e 0xde37489c51759 0x444404846f131d)))) (q (q (q (w 0x19ac36983df0912 0xbcc017404b832e 0x12c06c831f05ba 0x6ec49b893d006e) (w 0x20546cd80270fe2 0x43e185ad0692 0xbe009800b0a22 0x202420881691365)) (q (w 0x205c11e8a59110a 0x54005805f005e 0x1f4c6cd80270fe2 0x4c40a866d12ae) (w 0xb4268813c804f 0xd240dd802701fe 0xcc3e180130b5a 0x294a013c03f0002))) (q (q (w 0x366c01380f701a2 0x1f0c00985ad0692 0x218401f80010066 0x1f0c00985ad0692) (w 0x9e01f80010066 0xb601980131105 0x16b40168cd7004d 0x401987c30026)) (q (w 0xb1a000c0a5007e 0x122c4c84013866a 0xb61b18000804f 0xbe3f48b930fd9) (w 0x2019c3af0001 0xe5c0004037859a 0x12e1248000807f 0x202ec5d50001))))) (q (q (q (q (w 0x5ac000406382e6 0x2060b1800080eb 0x2047c37f0001 0xb412140a1873a) (w 0x2b61da8000814b 0x2057c3b70001 0xdd400040cd86fa 0x3561bb800081a3)) (q (w 0x206dc2d50001 0x5d400040e18736 0x3be35e800081cf 0x207ac7090001) (w 0x1bac00040f7974a 0x3f60168c5281f3 0x207fc7530001 0x22040004105907a))) (q (q (w 0x436016838e820f 0x208dc02d0e31 0x2e54000413186f2 0x4de62a80008267) (w 0x209dc2470001 0x279c000413d93ca 0x53650e80008293 0x20a8c2690001)) (q (w 0xb414d415995d2 0x586016849082bf 0x20b1caaf0001 0xb4161400180a6) (w 0x106016804080a7 0x3220b4c02d0c41 0xb401c40c9805a 0xb601680888073)))) (q (q (q (w 0x2840ac84f317f1 0x2cc4be85b28113 0x2092058c0e30162 0x1ec360416b9b42) (w 0x3b43438c2902be 0x694007868c80f7 0x48a007c66b0c5a 0x1ff440487c308ee)) (q (w 0x27604e87c28247 0x366a0afc8b10791 0x29d42f3416f80ea 0x5ce32188a1061e) (w 0x1eec3b9815d0cdd 0xd743f1415d8fca 0x5d61c080a11b36 0x1dcc298858b0b19))) (q (q (w 0x5de3f287ed0f76 0x256c60e832d0075 0xee33688a714e2 0xf7422c85630e85) (w 0x7f433788e700d6 0x1f943f687bb0ee6 0x215c2a882330076 0x206401981750cda)) (q (w 0x606433881482ff 0x158c0bb8185851a 0x1c6c11987430ade 0x19b442b88a70bfe) (w 0x5de01981750f86 0x1ed45408cf91851 0x65c3e18177031f 0xcc32188a102fe)))))))) (q (q (q (q (q (q (q (w 0x1d0c130874e82ef 0x5d6019817702ea 0x6920bbc4310ee5 0x1f943dd80418082) (w 0x240c21889cd128e 0x2de4316801d0aa2 0x147c48a858c82ff 0x19bc29881fd00d6)) (q (w 0xec3f287ed0f76 0x19b442b85ff0e36 0x5dc2b4856f1032 0x10426c403b8aa2) (w 0x15a42b7802e8083 0x1f943dd804104e6 0x2de4316801d0aa2 0x822017c5ff0e36))) (q (q (w 0xa3402882e904ee 0x2ac108881912b6 0xe04000813b03e2 0x229c01d802f06ba) (w 0xcc288866d003a 0x315c3f3403b82ea 0x64e3f287ed0f76 0x15bc0f4821b00b1)) (q (w 0x188c3a78743049e 0x403c80730156 0x256c1c082e900a2 0x17fc38d819306ba) (w 0x7440c866d10ae 0x760ba80330076 0xc5435b85a90bbd 0x1fb407681fd0a62)))) (q (q (q (w 0x17fc39d87a70fca 0x22a01dc6431142 0xec3e188151192 0x190c34e88a71142) (w 0x1f0c0cb85ff0cda 0x205441f8d4482eb 0x215c450818f02ea 0x65c3e1866d0c86)) (q (w 0x23a00ec033003a 0x2ac61541958562 0x8cc13b819d8002 0x1a7407581850343) (w 0x1d244ad82e90702 0x229c320872300f2 0x5442ff828d0cda 0x1464550802c830b))) (q (q (w 0x17fc38d8059067e 0x19b44538a71051a 0x243c072849e834f 0x29c40d3825903d2) (w 0x256c174866d114e 0x190439180730e92 0x1ff410881a1051a 0x4ec08b87c103e2)) (q (w 0x6143e287bd17b6 0x101c391806b00f2 0x190400e85db0a22 0x24845bc86d30c5a) (w 0x19b445380331432 0x1d244ad82e90702 0x3f2072c151051a 0x3ac07ec2530cc6))))) (q (q (q (q (w 0x1ec43d181fd10ce 0x229c34e855101ca 0x1d244ad82e90cda 0x3962ff8151051a) (w 0x19b445382330301 0x7f40f34181851a 0x188c615870103d2 0x3ac0c080010156)) (q (w 0xe0434e801d0bb6 0x1e43a4895b05d2 0x229c320872300e6 0x17fc38d828d0cda) (w 0x2d40aa418182a2 0x434687c10466 0xb405580b1010a 0x1c8c0c0897d0f8e))) (q (q (w 0x2484320801d0bb6 0xba41c080331432 0x544146874912b6 0x2640ce402d81ca) (w 0x219c46280eb0466 0x1ec43d187b303fa 0xe0417480e5005a 0x5443a4895b051a)) (q (w 0x17fc336869d114e 0x39609d81f0805b 0xc8c5a48c2b10a9 0x3b4614849f010a) (w 0x45c0f887fd0422 0x1e45ed813b101e 0x2284020806b1ace 0x19b4321862d114e)))) (q (q (q (w 0x1ed400e851116f2 0x1fa454088210f92 0x2162a88033005a 0x2c4074838d123d) (w 0x42c2df89c3050e 0x1a2403888110072 0x1c2c49088a710ae 0x1144138a190cda)) (q (w 0x208454087e9010a 0xcc01687b50f92 0xc3a016c01d0bb6 0x1f8a01cc2b50646) (w 0x122419087f1039a 0x65c28880ed1852 0x1c6c5bc86d31032 0x228433688a70bfe))) (q (q (w 0x202440a81fd0c86 0x546cd80a100de 0x35a2042c1bb0b5a 0x23c00080350186) (w 0x22c119832101ca 0x154404287a714e2 0x17fc34e88190a22 0x190c450866d114e)) (q (w 0x366c05085ad1106 0xd63e1881503fa 0x1c2c0f280a70ddd 0x7f44048035102e) (w 0x16b440a80a100de 0x65c00a81bb1b36 0x286449088190f86 0x7600e8033005a)))))) (q (q (q (q (q (w 0x366c2d680a100dd 0x1d0a016c0150376 0x14444a2857901aa 0x172c1074035803a) (w 0x2c4074891f056a 0x14d43858689012e 0x1eec3f38a9703fa 0x215c3d387e50fda)) (q (w 0x22e32189050cda 0x2d2444382bf1935 0x1a2438540a79052 0x19bc43380a70187) (w 0x228401c866d114e 0xa1c48f40a78c86 0x231402080b101d2 0x2414335862d09b2))) (q (q (w 0x35632188a10072 0x1cb4129816b1021 0x354139810b10aa 0x19b442b8583014e) (w 0x9fa053c643120a 0x2d24074891f1936 0x1cb41088313057e 0x207c0f8832d110e)) (q (w 0x248c01c80a7104a 0x228433688a70296 0x4c1e440e58c86 0x10d43a1838110aa) (w 0x1a7453189310ade 0x9c439140138bfe 0x14c2d7415584ee 0xc07985cb0cf2)))) (q (q (q (w 0x2c400b83df123e 0x9cc60f84d90f7a 0x24142ff869d0502 0x8fc35d875d0c86) (w 0x14d429785210f8e 0x25f432081550a3a 0xe3e2866d10ae 0x1c8c3de806b1afd)) (q (w 0x14841ee8003080e 0x1aec3ae801302aa 0x1f144be87cb0f8e 0x19b442b864101ca) (w 0x14e11981948007 0x7f4009830f0702 0x1ecc4a5802511d2 0xc3d887a30f6e))) (q (q (w 0xd432188a10116 0x101a001c01d0066 0x8cc541815d022a 0x25cc4a28a270f5e) (w 0x321c63586fc8027 0x1a241088097047e 0x7f40a5893303e2 0x1f943dd87e7055e)) (q (w 0x19b442b85830f4e 0x7c467887f4804b 0x1b406180358eda 0x3960fe866f00fe) (w 0xd40858505018d 0x35403f806d04e6 0x176c2c181fd01ca 0x24143368857114e))))) (q (q (q (q (w 0xd5c02b40358c86 0x1b3c07687830ffa 0x1dac67887f30a02 0x52c01a81f10d76) (w 0x943d787c30c82 0xcc00185db0026 0x102001c01d0a22 0xc4a009c66b0c5a)) (q (w 0xe43968b4318d6 0x190c45089470d82 0x336a012c07300fe 0x3a410c823f0c4a) (w 0x1364462866f0162 0x7f428e8643120a 0x21c201ac66d10ae 0xcb440d861308d2))) (q (q (w 0xf9410d8c288083 0x7f4499851d190e 0x4c282803480af 0x86411b8054806b) (w 0xa5a02ac8c50cde 0x19bc1e2821704a2 0xf7409140c7918a 0x1fc42348bdb08ae)) (q (w 0x254063806b00fe 0x542c180331106 0x228418a82b50626 0x7f40cb80ed0c86) (w 0x205400e80030f86 0x220c04a80c681ab 0x321a063c5830066 0x1b042828041042a)))) (q (q (q (w 0x4d2020c5831252 0x220c3f8804119e2 0x1b464d87010066 0xad4063806b00fe) (w 0x7f41898315057e 0x215c0cb87c301da 0x205432188a10cda 0x1ebc001801d01aa)) (q (w 0x9cc12581768007 0x18200ec06b1062 0x133427781e9168a 0x246412980eb1026) (w 0xd7440c872d0eee 0x8cc0bf802f011e 0xb84288801d113e 0xfc01985ff0d3a))) (q (q (w 0x4c03c81fd0006 0xa34615401d8aa2 0x3ac18a80b506ba 0x63c076869b0076) (w 0x7f403c801d0ffa 0x18b400182e10026 0x229c2ff869d0cd6 0x154432188a10cda)) (q (w 0x283c412401d8066 0xcc00e88210fca 0xc4c06c8b66803b 0x28c26583210bde) (w 0xc84677402f8bae 0xbc3fe8c290077 0x175c32188a103fa 0x1e0c2978b34805f))))))) (q (q (q (q (q (q (w 0x20843f289fd00b2 0x7407b856f005e 0x17fc38d869d0006 0xa1c3f4401d8066) (w 0xbe0fa889f0512 0x21ac19480fd14e1 0x7f4020c28d0e92 0x743d887b50f4e)) (q (w 0x1a7400182e10066 0x154433688a70bfe 0x8fc00d401d8f86 0x29c421f80970e16) (w 0x206443583290176 0xfc4b5808b0862 0x19b445385ff0d3a 0x25ac412405983fa))) (q (q (w 0x1d24435832d0702 0xcc02c88210fca 0x16ca02cc5ff0d3a 0x247c15f83150166) (w 0xa3453888c50132 0x351429980330f4e 0x1ed43d988e903fa 0x229c17080590f62)) (q (w 0x2414450866d10ae 0x333449840598c86 0x218c13b83dd08b6 0x19b442b8a8713b2) (w 0x25ac3e5406180d6 0xa341c08bd100c2 0xcc3dd874900a2 0x1e8c3e4897d0f8e)))) (q (q (q (w 0xc00e80590f8a 0x1660fe889e803b 0x3da030c9930cd9 0x28e00e80030af2) (w 0x2b142e3846b1091 0x25142bc8b011752 0x28c412832d007e 0xc0f685110fca)) (q (w 0x20a051c033003a 0xa0402c408381c6 0x28c4a28b010466 0x1f7a051c01d0a22) (w 0x9ec0358bd1148e 0x15e458082330502 0x28c33688a7128a 0x74a051c01d0a22))) (q (q (w 0x136411b823f03ea 0x19b4453806104fa 0x1e6c0ed80f08167 0x1ff43c18145099e) (w 0x69406c80dd18d6 0x19ac31684d909fe 0x9d40418c9a818f 0x3964bf85f081ab)) (q (w 0x209439680330fc9 0x1fcc3b5846901ca 0x2cc035807f00da 0x4342d540b385c2) (w 0x31c6358825028a 0x1dac06a84d9034a 0x2d245a182870506 0x2cc01987e51406))))) (q (q (q (q (w 0xc17087b1103e 0x1a74335862d003a 0x28c32188a10bfe 0x94c1e587e68167) (w 0x15c28280a50066 0x189433286b90e06 0x20c03c807f0c3a 0xf42ed81fd0b06)) (q (w 0x29c045403d8f5e 0xac4187803d165e 0x23141198033011e 0x215c2ff869d00b2) (w 0x7f432188a10cda 0x23ec2f8403d807e 0x176c3d7803500fe 0x1eba01ac2810b06))) (q (q (w 0xcc01a808b014e 0xc05981fd007a 0x243a01ac0a3003a 0x136411f82370162) (w 0x19b4453806104fa 0x1c2a01ec643120a 0x10441ee855d02aa 0x1eec234845508ae)) (q (w 0xcc0358bd1134e 0x255c32082e1007a 0x25f43d187c50cda 0x5c290403d8f8e) (w 0x2c404f8623121e 0x19ac31684d9034a 0x190c482866d10ae 0x9cc344852080af)))) (q (q (q (w 0xa0c5a4805704ea 0x1f1c01e80330f76 0xd43e287a312fa 0x74051866d10ae) (w 0x93200ec00305c2 0x58c04783010266 0xcc04d8a2f1232 0x7400181ef007e)) (q (w 0x47c0338174806b 0x23c17a89191032 0xc01f8551006a 0x63a01ec01d0066) (w 0x15443e1819702ea 0x190c450801d0066 0x2144754057806a 0x8cc02c80571032))) (q (q (w 0xcc01a87c3007a 0x188a01ec01d102a 0x7a41f187b70106 0x1c2c11f8a870a66) (w 0x64c5388d4500e2 0x25ac0fe818f02ea 0x228401f8033102a 0x19b432188a710ae)) (q (w 0x65c3e18035007a 0xe00182e1003a 0x7628880cd1289 0x3ac191830b1855) (w 0x21ac30a828d007b 0x29da02bc8210fca 0x144449b811700c6 0x1fb40d78b3c80b3)))))) (q (q (q (q (q (w 0x3ac61540638fd2 0x20641ae8039051a 0x15c0fe805900c6 0x17fc34e800f0066) (w 0x22843368857114e 0x1ff407180d90c86 0x694035868d01da 0x50400e866b0c5a)) (q (w 0x94c052400f8006 0xcc4a38add0c2a 0x30246b38c9b0cce 0x38c0d28073001e) (w 0x1a34316869d114e 0x7433585ff0cda 0x1544001814105b2 0x1c2a007c7c30f5e))) (q (q (w 0x6c499401d8036 0x6e3368857008a 0x29a022c01d0fe9 0x1db43f3846901ca) (w 0x15e0fe801d03fa 0x72022c1fd0089 0xe4020401d83fa 0x15c00d801d0fce)) (q (w 0x20540fe8033008a 0xb640d2806b00e6 0x1a740a0868d0596 0x1a1c43288c70bfe) (w 0x86c024401b8c82 0x264139872d0216 0x190c37b8d45120a 0x7f401c80c3046e)))) (q (q (q (w 0x188a00ec6410d0e 0x221c18982bf002e 0xa345a48055065a 0x231c01c801d04fa) (w 0x30c11f86410d0e 0x1c2c32186f71a8a 0xcc3d3401783fa 0x1ec43d988e9002e)) (q (w 0x1f0c00780030036 0x21ac01e8748801f 0x2bac3ee87f7115a 0x1a6c06c80e30ffa) (w 0x1fc03c806b0d1a 0x231c43285ff0d3a 0x84409b40178c82 0xac41198097011e))) (q (q (w 0x6e3208687062a 0x6c0178d5b04f1 0xc541898c9b05c6 0x190446386870106) (w 0x1c6c2c88a328037 0x33543f6401d8bfe 0xc9419383230ef2 0x247415a85e70642)) (q (w 0x7d40d1807900e6 0x223424d8100805f 0x2d405b85e7095a 0x742b98571005e) (w 0x1b4c00d827504ee 0x20640d181410cd6 0x5c28983a30ffa 0x79c0f4401b801e))))) (q (q (q (q (w 0x2243c9401d8e02 0x2ac0a187ef0002 0x25ac00e8c9b093e 0x1d2407583230702) (w 0x1fdc1e9886b141e 0x1c6c34e807f0fba 0x50432088650bfe 0x2a8c05d40018346)) (q (w 0x5c000801b0fce 0x1a74289800f0a2a 0x2d2413c40018bfe 0xc4c01c8329123e) (w 0x11a412c8a32802f 0x1cb442a8771005e 0x326c00b827504ee 0x1a1c463806d00f2))) (q (q (w 0x68c289807d0c82 0x1bc40940178fc6 0x340405081db0e8e 0x33940f9832d125a) (w 0x53c0a180830bce 0x68c3f18017016a 0x1904343806d0282 0x112200bc51300fa)) (q (w 0x1904432868d0d36 0x5e03580170037 0x1fe401282750e59 0x2552012c07f0fba) (w 0x5c0d189411252 0x403e80250036 0x17fc320869d0d0e 0xcc0358513001e)))) (q (q (q (w 0x1f8c01c8b488003 0x9fc13e823f0c46 0x136407480e30d0e 0x206200bc641118e) (w 0x5c18587e310d6 0x5e26c85ff0d3a 0x5c41380510fcd 0x21cc11140178066)) (q (w 0xcc289877907de 0x136407687fd01ba 0xbe06b827c8037 0x10c48e82e103e1) (w 0x150c47a856f0ab6 0x52c0f982710a4e 0xf614382830502 0xf413f8039123d))) (q (q (w 0x5c00d802f050e 0x19a44b086870a26 0x69446380e901c6 0x205c26c864110ca) (w 0x1f0c3d7800f0002 0x18fc34e81668003 0x291200bc1830a02 0x36407687fd14f6)) (q (w 0x137200bc033002e 0x5c007401b822a 0xdea00bc0010f5e 0x15e40078017198a) (w 0x24405e40178002 0x15e400b8ba113f6 0x3c00080330296 0xbc1468818802f))))))))) (q (q (q (q (q (q (q (w 0xbe32084d9118e 0xcc3f180170f5e 0x1ebc01980250073 0xf62a587fc804b) (w 0xc841958cd50ef5 0x251c6b3807f12b6 0xcc00b80250072 0x2a8200bc7af001e)) (q (w 0x743568c9b07ce 0xca419186d30e36 0x256c3a4866b0bfe 0xf440c801d80f2) (w 0x43c3fe897302a2 0x3c00085150bb6 0x9600b843f0f5e 0x4940a8802b005d))) (q (q (w 0x5c3d7800f0002 0xbe3d7803d0057 0xbc40c8a0f0039 0x10fc3d7800f0a2a) (w 0x54401587fd002e 0x204c0978346803b 0x190434686a50242 0x54400e81470066)) (q (w 0x9401587fd01da 0x3c00087af002e 0x158404740018f86 0x2a7c51189de801f) (w 0x5e23b8b150986 0x200ec03f12d5 0x5bc0164001815a 0x92015c001004b)))) (q (q (q (w 0x14a012c0010066 0x22640cd80610282 0x1fc440480a11876 0x19ac31680ed1b36) (w 0x94c086402d832e 0xbe15a81f500c2 0x274614828d0686 0x1f0c46488191876)) (q (w 0x1a1c35281c1077a 0xb201cc1970c82 0x41de8819051a 0x1f0c0a880250072) (w 0x10dc255402d8002 0xf8450089af019e 0xe4262881c8073 0x53c0a98111002e))) (q (q (w 0x1b1436986e1120a 0x190c4d5847715a2 0x1fc01288090cd6 0x1f0c076802d0fe2) (w 0x5ea00bc001032e 0x40cb87c301da 0x2b400b80030282 0x144c2b2808e802f)) (q (w 0x114400582230102 0xac4026846718ba 0x220c0dd80a10336 0xf743e185ad1b36) (w 0x40cb84770222 0x26ac57f84d6805b 0xb201cc66b0dc2 0x202400b87c301da))))) (q (q (q (q (w 0x2b40128001032e 0xd0c0cf802e805b 0xcb401c809d1852 0x1f8c1ee8819051a) (w 0x190409186a50d0e 0x11dc6cd817d002a 0x1f0c076881d1012 0x401680ad032e)) (q (w 0xb60198017004a 0xbe08883dd0071 0x367c24c843303f1 0xc38281410356) (w 0x19ac37086d30f86 0x40cb8477005a 0x5f40128809015a 0xe01980011b36))) (q (q (w 0x962348c1101f5 0x54c0a781fb0205 0xf7419680391852 0x190409186870fc6) (w 0x11dc40e843f002a 0x14540cb87c301da 0x5c44185ad004a 0x4001802b1012)) (q (w 0x11dc0174025815a 0x3b40a080751012 0x5c0cb87c3006a 0xc00080251b36) (w 0x63d78033015a 0xe6048b390ef5 0x23a000c0af0001 0x10a407385bb0c8a)))) (q (q (q (w 0x524005804b01f2 0xc742058b8a802f 0xfc0708137136e 0x1812012c5d1126a) (w 0x24c01280a1001e 0x1744642801700ba 0x11c054400f8002 0x272c1158403159e)) (q (w 0x3fc6778359063a 0x61c00780090916 0x42e88c85002e 0x3e31587c28013) (w 0xac402e805b00d6 0xc842af8561011e 0x53467786050312 0x1ebc2e881e30142))) (q (q (w 0x61c2d6877d190a 0x1372004c0090002 0x17441bd88310076 0x5e00085ad0f5e) (w 0x1a7440c803b10d5 0x240a0815b0c7e 0x1f8c00b87af0ba2 0x40c3877d0b5a)) (q (w 0x13b42dd808e8013 0x1744302855f0ac2 0xc7420185f8804b 0x28409b89b700d2) (w 0xc4012803f01c2 0x3a002c0050002 0x33bc19087f100fe 0x16b43be87af0ba2)))))) (q (q (q (q (q (w 0x61c00084f70562 0x8c4002400f8002 0x24003800f0916 0x61c3be87e3002e) (w 0x42d687af190a 0x1584270808e800b 0xd64302803701fe 0x216c4e582f7026e)) (q (w 0x12003cc850ba2 0x2b40c3800714f6 0x143443e40058002 0x10c43f140098002) (w 0x16b40028009001f 0x24181800e8013 0x2600085ad000a 0x219403d8bd10305))) (q (q (w 0x7cc1ee84af0daa 0x14343d788970446 0x1fe2007c7fd0002 0x219439d8ab50bb2) (w 0xf7425786d50d9a 0x81c4d289f30a5e 0x3c082813b03e2 0x2ee44df850d0f5e)) (q (w 0x400487fd0efa 0x262d680050c1e 0x4ac4a485b514f1 0x3e0008157144e) (w 0x5e3f8807f0035 0x3c3be87e30f5e 0x1430785ad0012 0x2f4403f8002800b)))) (q (q (q (w 0xa3434e84dd02f2 0x2b4002400390d6 0x1dec19587bc800b 0x273428083d28013) (w 0x1b3c3d3401b8f5e 0x16b43bc87dd0f76 0xae0008186804b 0x2912016c40f1031)) (q (w 0x14041c080d90f2e 0xac307802d1386 0x582016c7f10002 0x1df428087bd0012) (w 0x16b4000802d0ffa 0x1efc4544009804a 0xb9448f40038006 0x8444e1866f02e6))) (q (q (w 0x3a43c1878503e2 0x52c28080e301ba 0x143c08280031032 0x1fc00080050012) (w 0x16b4012802b0c1e 0x32432040038f86 0x1fcc012c0dd000b 0x4001877b0f7a)) (q (w 0x1402001c0090b5a 0x16b400187f10efa 0xe05780ad0f5e 0x205440e883f12dd) (w 0x2600087c30d42 0xae14680150215 0xb64ad8bbd0b7d 0x642428baf0b49))))) (q (q (q (q (w 0x2382017c00103c2 0x2b401784f70996 0x2434f402f8002 0x2b4017874d036e) (w 0x1f8c0008819051a 0x21ac3da40098006 0x1d4403583210712 0x100c20486a508ae)) (q (w 0x11bc25686d507fa 0x4056877d0ffa 0x100c065402f8986 0xbc27b80d10e56) (w 0x40568c85000e 0x1e00487e30006 0xfac53780df0445 0x2b4286872f0276))) (q (q (w 0xb43fe402f8002 0x7c41fb818c8063 0x4146ac813b00ba 0xbe000850d005e) (w 0x1f8c003860f0061 0x24001802f015a 0x1fb40fe816c800f 0x1de43dd87e90fca)) (q (w 0x2d9a004c60f005a 0x11944478a790032 0x1f2c60e83d08033 0x15e46508a110502) (w 0x11a4508402d9256 0x234c01687890eae 0x15e45dc87e30f5e 0x644b9860f0efa)))) (q (q (q (w 0xc056802f000e 0x206401587e2800f 0xc08780ad0c1e 0x1eec01287e48057) (w 0x405687a70ef2 0x401588190316 0x2b43078022804b 0x2072011c819004a)) (q (w 0x408780ad0252 0x119400387e31272 0x172012c0030046 0x120432d81911462) (w 0x4f423281d9009e 0x401180250a1e 0x272a011c0070006 0x21841ac821f0362))) (q (q (w 0x400e8003015a 0x256c3da4025800e 0x1ff43f187c302c2 0x2b401180250c1e) (w 0x21c33940258002 0x242c1ac822b0052 0x13c02e83ed10c2 0x1c3c4c880db0916)) (q (w 0x143c08987fd003a 0xc0568025000e 0x9400480230002 0x2605680230ffa) (w 0x12bc03583dd10bd 0x1a1431686d30306 0x1dc3e1401d8986 0xc3fe80ad003a))))))) (q (q (q (q (q (q (w 0x1df40de87af0002 0xc00480ad0046 0x1f0c0008160803b 0x2343db4025815a) (w 0x1ff43f180250f46 0x8c00e860f004b 0x119457d401d815a 0x2b407a886106b2)) (q (w 0x143c00480010006 0x92001c007003a 0x2b4001860f0046 0xe01980af0b5a) (w 0x190428080c90fe5 0x1ac31540078002 0x137c2f984530642 0x12004c2b10b72))) (q (q (w 0x40b240058002 0xc0c07c805c803b 0x428684810cb6 0xbc084801a8047) (w 0x6e01187fd0f5e 0x7400d8001003d 0x15f4395401b815a 0x18f44e589b7026e)) (q (w 0x134400ec0030002 0xa3426d401f8006 0x1f8c3508c3b1032 0x30dc4cd40238f5e) (w 0x424080f90006 0x8a012c003099a 0x943d787fd01da 0x782011c7c30036)))) (q (q (q (w 0x1cc08d40298002 0x28d44bd800d05da 0x2c0af812d0fd6 0x232440e8819107e) (w 0x13c07686a10fc6 0x1ff4000842301de 0x8c3d787c30052 0x1fc2006c01f0036)) (q (w 0x3b446486a1116e 0x6c00f80250ffa 0xa843ae401b8f5e 0x15e420382810516) (w 0x6c3d187bb0f7a 0x2b40068147001a 0x1f8c00f840e801b 0x2af200dc0ad1032))) (q (q (w 0x1cac00e81370806 0x34a00ec5790002 0x4a00fc001005e 0x1f943dd8551128e) (w 0x4e006801b003e 0x643fe80ed0009 0x7c3dd87e50026 0x84a009c01b001a)) (q (w 0x43e58825183a 0x7c00e8a270a06 0x3b419680168047 0x3c3fe80230f86) (w 0xa2c44d8770801f 0x1ac13540178502 0x5c59384db0ee2 0x15e43e58c1d01da))))) (q (q (q (q (w 0x1a740bc80c4802f 0x5c3e1832d0242 0x4c00780190ffa 0x6c00e800d003e) (w 0x3072006c0ad0f5e 0x40ef400f865a 0x19f42ec40138006 0x15e404d8608802f)) (q (w 0x6e00088968033 0x87c0ee80b9027d 0x4140f8801b040e 0x143451081bf0276) (w 0x4c00a81bb0006 0x6e000800d1b36 0x2bbc2c9843908c5 0x262434184c511fa))) (q (q (w 0x1a8441f8313002e 0xcb4146801b102a 0x220c04a80ed0fc6 0x4c40e81970f86) (w 0x366c05080191032 0x3605687af001a 0xc00084d10181 0x237c20280088027)) (q (w 0x213426889b68013 0x5e00080f50006 0x2200cc94f0799 0x17426889f707da) (w 0x42e88003009e 0x1c3c4c8822f000e 0x5c009850f0002 0x2600680130a1e)))) (q (q (q (w 0x5e05084f310b1 0x2fa004c0090f85 0x36c01384cf0022 0xc000870f1322) (w 0x3400480130a1e 0x1b643f140098f5e 0x662008c7c30012 0x1afa009c00101a2)) (q (w 0x1e5c4b1401b88d6 0x120400985c10262 0xfac3ef40138002 0x140426c806b0fe2) (w 0x4400987fd01da 0x1b044aa872c8027 0x228428084d90ff2 0x2544225401d8c86))) (q (q (w 0x1fc461d8c1702e2 0x36440b881d1192 0x1f8c33686c3003a 0x4c1f9800d0012) (w 0xa00fc0010022 0x49a00fc01f023a 0xcb440d88130042 0x45bc81610c5a)) (q (w 0x136400e806d0296 0x4c00f87fd01da 0x1f0c00880090fc6 0x4e4608ab48023) (w 0x761588001045e 0x13c61b89810015 0x1f940fe801d0fba 0x7600084810006)))))) (q (q (q (q (w 0x1fc009800f0c55 0x4642fd85a2801f 0x504140852f08d6 0xc4400c897b06f6) (w 0x1b0460487f90c56 0xac439485c7001e 0x3428780010cb6 0x742188001045e)) (q (w 0x143c000813d0cb6 0x3e008800d0012 0x3c027806500b9 0xc00084810cb6) (w 0xe00680110a1e 0x1ff407680051029 0xe3e180110006 0x5a2007c32d1049))) (q (q (w 0x1c444385ab0422 0x2054350881d03e2 0x10c4071814b102e 0x22842ff869d000e) (w 0x41433688a70c86 0x74a003c50f0002 0xc8c039800500e2 0x256c02880eb104a)) (q (w 0x76440c80bb141e 0x229c2ff869d000e 0x32400740058cda 0x143fe80ed02c2) (w 0x3400087e30c82 0x1f0c00180090022 0x1b42001c0ad0f5e 0x400b81390a1e)))) (q (q (q (w 0x1f0c0068d9b002a 0x21c63b40058006 0x336402f800b085e 0x2842798159020e) (w 0x366c03a8883001a 0x305a003c0010006 0x18422d841115e6 0x96411b8a2b0ab6)) (q (w 0xa341a182e5021a 0x262ff871b0d3a 0x26c4dd801b03e1 0x1a8400488190296) (w 0xcb404e8c2903ea 0x5f444188170fc6 0x1440e80011b36 0x190c4508a1912c2))) (w 0xc0cb87c3001a 0x2bc05687af000e 0x66 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h48 h55 h59 h61 h95 h97 h100 h112 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u114 := (R u100 (R u98 Z1737 98) 100)
  have u36 := (R u100 Z1799 100)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4119,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z941 u17 17),(R u100 (R u98 Z1829 98) 100),(R u126 Z3223 126)⟩,⟨Z328,Z1182,Z2102,Z3575⟩,⟨Z547,(R u82 Z1334 82),(R u63 Z2402 63),Z3799⟩,⟨Z690,Z1500,(R (R Z2802 u102 102) u114 114),(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),(R Z1875 u33 33),Z3324⟩,⟨Z401,Z1226,Z2170,Z3617⟩,⟨Z588,Z1394,(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨Z729,(R u126 Z1539 126),(R (R Z2910 u119 119) u128 128),Z3959⟩⟩,⟨⟨(R u1 Z211 1),Z1043,Z1965,Z3462⟩,⟨(R u65 Z443 65),Z1254,(R (R Z2222 u111 111) u123 123),Z3683⟩,⟨Z618,Z1424,(R u100 Z2679 100),Z3864⟩,⟨Z780,Z1618,(R (R Z2961 u123 123) u125 125),Z4040⟩⟩,⟨⟨Z276,(R u82 Z1109 82),Z2027,Z3505⟩,⟨Z522,Z1288,Z2309,Z3739⟩,⟨Z648,Z1445,Z2733,Z3903⟩,⟨Z820,Z1764,(R Z3092 u59 59),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4124 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,(R u100 (R u98 Z1839 98) 100),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z335,(R u23 Z1189 23),(R (R Z2111 u97 97) u106 106),Z3589⟩,⟨Z556,Z1344,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3805⟩,⟨Z712,Z1506,Z2875,Z3938⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,(R u82 Z1009 82),Z1898,Z3333⟩,⟨Z405,(R Z1230 u87 87),Z2185,Z3632⟩,⟨Z594,Z1399,(R Z2643 u119 119),Z3837⟩,⟨(R Z749 u31 31),(R u126 Z1545 126),Z2921,Z3969⟩⟩,⟨⟨(R u65 Z225 65),Z1069,(R Z1983 u55 55),Z3467⟩,⟨(R u65 Z452 65),Z1265,(R (R Z2245 u36 36) u48 48),Z3703⟩,⟨Z622,Z1430,(R u100 Z2690 100),Z3880⟩,⟨Z789,(R Z1629 u31 31),Z2968,Z4046⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R u82 Z1119 82),Z2047,Z3536⟩,⟨Z529,(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z3756⟩,⟨Z653,Z1455,(R (R Z2748 u119 119) u125 125),(R (R Z3909 u48 48) u112 112)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u100 Z1777 100),Z3111,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,Z1852,(R u63 Z3269 63)⟩,⟨(R Z349 u87 87),Z1197,(R Z2116 u97 97),Z3595⟩,⟨Z560,(R (R Z1364 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3810⟩,⟨Z719,(R Z1526 u62 62),(R Z2883 u55 55),Z3946⟩⟩,⟨⟨(R u100 Z174 100),Z1021,(R (R Z1903 u97 97) u102 102),Z3341⟩,⟨(R u1 Z420 1),Z1235,(R Z2196 u59 59),Z3641⟩,⟨Z607,Z1404,Z2652,Z3842⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1586 95) 127),(R (R Z2935 u59 59) u61 61),Z3975⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),Z3488⟩,⟨Z486,Z1274,(R u100 Z2269 100),Z3721⟩,⟨Z632,Z1437,Z2700,Z3884⟩,⟨Z804,(R u95 Z1634 95),(R u126 Z2992 126),Z4055⟩⟩,⟨⟨(R u23 Z310 23),(R u23 Z1130 23),Z2065,Z3542⟩,⟨Z534,(R u82 Z1319 82),(R (R Z2355 u48 48) u62 62),Z3773⟩,⟨Z660,(R (R Z1471 u31 31) u61 61),Z2756,Z3916⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u100 Z1781 100),(R (R Z3119 u123 123) u128 128),(R (R Z4105 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4137 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),Z1867,Z3318⟩,⟨Z380,Z1222,(R u34 Z2128 34),Z3603⟩,⟨Z564,(R u95 Z1372 95),Z2604,Z3823⟩,⟨Z723,Z1534,Z2904,(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨Z194,Z1032,(R u34 Z1917 34),Z3427⟩,⟨(R u65 Z434 65),Z1245,Z2211,Z3651⟩,⟨Z614,Z1412,(R (R Z2670 u36 36) u50 50),Z3854⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1598 95) 127),Z2948,Z4034⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),Z3495⟩,⟨Z512,(R Z1283 u81 81),(R Z2299 u61 61),Z3733⟩,⟨Z638,Z1441,(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨Z811,(R Z1658 u128 128),(R (R Z3015 u106 106) u114 114),Z4061⟩⟩,⟨⟨(R u23 Z317 23),(R (R (R u23 Z1151 23) u31 31) u55 55),Z2077,Z3559⟩,⟨Z542,(R u82 Z1328 82),(R u63 Z2396 63),Z3789⟩,⟨Z668,(R u95 Z1476 95),(R u126 Z2781 126),Z3925⟩,⟨Z926,Z1792,(R Z3123 u128 128),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4120,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z951,(R u100 (R u98 Z1836 98) 100),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z330,(R u23 Z1184 23),Z2103,Z3577⟩,⟨Z548,Z1337,Z2488,Z3800⟩,⟨Z701,Z1501,Z2859,Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z1892,Z3325⟩,⟨Z402,Z1227,Z2172,Z3618⟩,⟨Z590,Z1395,Z2630,Z3832⟩,⟨Z735,Z1540,(R Z2911 u128 128),Z3964⟩⟩,⟨⟨(R u1 Z212 1),(R Z1048 u17 17),Z1971,Z3463⟩,⟨(R u65 Z446 65),(R Z1256 u17 17),Z2223,Z3684⟩,⟨Z619,Z1427,Z2680,Z3866⟩,⟨Z782,Z1620,(R Z2963 u125 125),(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨Z281,(R u82 Z1113 82),(R (R Z2033 u36 36) u48 48),Z3517⟩,⟨Z524,(R u18 Z1290 18),Z2311,Z3741⟩,⟨Z650,Z1447,Z2736,Z3906⟩,⟨(R Z826 u112 112),Z1766,(R Z3093 u59 59),(R (R Z4070 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4127,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z964 u81 81) u87 87),(R u100 (R u98 Z1840 98) 100),(R (R u126 Z3229 126) u128 128)⟩,⟨Z341,(R u23 Z1190 23),(R (R Z2112 u97 97) u106 106),Z3591⟩,⟨Z557,Z1349,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3806⟩,⟨Z715,Z1508,Z2878,Z3940⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u36 36),Z4163,(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,(R u82 Z1010 82),(R (R Z1899 u97 97) u102 102),Z3335⟩,⟨Z406,(R Z1231 u87 87),(R Z2191 u59 59),Z3633⟩,⟨Z597,Z1400,(R (R Z2645 u119 119) u123 123),Z3839⟩,⟨(R Z750 u31 31),(R u126 Z1546 126),Z2932,Z3970⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1070 u81 81) u87 87),(R Z1984 u55 55),Z3469⟩,⟨Z455,Z1267,(R u100 Z2257 100),Z3706⟩,⟨Z628,Z1432,Z2691,Z3881⟩,⟨Z791,(R Z1630 u31 31),Z2969,Z4048⟩⟩,⟨⟨Z300,(R u82 Z1120 82),(R u100 Z2056 100),Z3538⟩,⟨Z530,(R u18 Z1303 18),(R (R Z2326 u111 111) u125 125),Z3763⟩,⟨Z654,Z1464,(R (R Z2750 u119 119) u125 125),Z3912⟩,⟨(R u82 Z906 82),(R u100 Z1778 100),Z3112,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4131,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),Z1854,(R u63 Z3271 63)⟩,⟨(R Z352 u87 87),Z1200,(R u34 Z2119 34),Z3596⟩,⟨Z561,(R (R Z1366 u31 31) u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3813⟩,⟨Z720,(R u126 Z1530 126),(R Z2884 u55 55),Z3949⟩⟩,⟨⟨(R u100 Z176 100),Z1023,(R u34 Z1910 34),Z3352⟩,⟨(R u1 Z421 1),Z1236,Z2198,Z3642⟩,⟨Z611,Z1406,Z2654,Z3847⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1589 95) 127),(R (R Z2938 u59 59) u61 61),Z3976⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1081 18),(R Z2006 u111 111),Z3489⟩,⟨Z497,Z1277,Z2276,Z3722⟩,⟨Z633,Z1438,Z2706,Z3885⟩,⟨Z805,(R u95 Z1637 95),Z2995,(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨(R u23 Z314 23),(R u23 Z1132 23),Z2067,Z3543⟩,⟨Z536,(R u82 Z1322 82),(R u126 Z2365 126),Z3774⟩,⟨Z663,(R (R Z1473 u31 31) u61 61),Z2757,Z3918⟩,⟨Z917,Z1789,(R (R Z3120 u123 123) u128 128),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4138 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z1868,Z3319⟩,⟨Z382,Z1223,(R u34 Z2131 34),Z3613⟩,⟨Z565,(R u95 Z1373 95),(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨Z724,(R u126 Z1535 126),(R (R Z2906 u119 119) u128 128),Z3955⟩⟩,⟨⟨(R u1 Z205 1),(R u23 Z1037 23),(R u34 Z1922 34),Z3439⟩,⟨(R u65 Z437 65),Z1247,(R (R Z2217 u111 111) u123 123),Z3665⟩,⟨Z615,Z1413,(R (R Z2671 u36 36) u50 50),Z3858⟩,⟨Z777,(R u95 (R Z1600 u87 87) 95),Z2958,Z4035⟩⟩,⟨⟨Z244,(R u82 Z1103 82),Z2011,Z3496⟩,⟨Z513,(R Z1285 u81 81),(R Z2300 u61 61),Z3735⟩,⟨Z639,Z1442,(R (R Z2724 u55 55) u61 61),Z3897⟩,⟨Z814,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),Z3071,Z4063⟩⟩,⟨⟨Z318,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2080,Z3560⟩,⟨Z543,(R u82 Z1329 82),(R u63 Z2398 63),Z3792⟩,⟨Z670,(R u95 Z1484 95),Z2783,Z3928⟩,⟨(R u23 Z934 23),(R u100 (R u98 Z1826 98) 100),(R u126 Z3220 126),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4121,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,(R u100 (R u98 Z1837 98) 100),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z331,(R u23 Z1186 23),Z2106,Z3578⟩,⟨Z551,Z1341,Z2499,Z3801⟩,⟨Z702,Z1502,Z2870,Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),Z1893,Z3327⟩,⟨Z403,Z1228,Z2174,Z3619⟩,⟨Z592,Z1397,(R (R Z2641 u119 119) u123 123),Z3833⟩,⟨(R Z747 u31 31),(R u126 Z1541 126),Z2912,Z3965⟩⟩,⟨⟨(R u1 Z213 1),Z1057,(R Z1979 u55 55),Z3464⟩,⟨(R u65 Z447 65),(R Z1259 u17 17),Z2226,Z3686⟩,⟨Z620,Z1428,(R u100 Z2681 100),Z3868⟩,⟨Z783,Z1623,(R (R Z2964 u123 123) u125 125),Z4044⟩⟩,⟨⟨Z287,(R u82 Z1114 82),(R u100 Z2043 100),Z3521⟩,⟨Z525,(R u18 Z1293 18),Z2320,Z3742⟩,⟨Z651,Z1452,Z2745,Z3907⟩,⟨(R Z827 u112 112),(R (R Z1768 u33 33) u36 36),(R Z3094 u59 59),Z4073⟩⟩⟩,⟨⟨⟨⟨Z88,Z4128,Z88,Z88⟩,(R (R Z965 u81 81) u87 87),(R u100 (R u98 Z1841 98) 100),(R u63 Z3235 63)⟩,⟨Z344,(R u23 Z1191 23),(R (R Z2114 u97 97) u106 106),Z3593⟩,⟨Z558,Z1355,Z2525,Z3808⟩,⟨Z716,Z1512,(R Z2880 u55 55),Z3944⟩⟩,⟨⟨Z172,(R u82 Z1011 82),(R (R Z1900 u97 97) u102 102),Z3337⟩,⟨(R u1 Z414 1),(R Z1232 u87 87),(R Z2193 u59 59),Z3635⟩,⟨Z599,Z1401,(R (R Z2646 u119 119) u123 123),Z3840⟩,⟨(R u95 Z753 95),Z1547,(R (R Z2933 u59 59) u61 61),Z3971⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1072 u81 81) u87 87),Z1988,Z3471⟩,⟨Z459,Z1268,(R u100 Z2258 100),Z3716⟩,⟨Z630,Z1433,(R u100 Z2692 100),Z3882⟩,⟨Z794,(R Z1631 u31 31),(R (R Z2990 u50 50) u62 62),Z4050⟩⟩,⟨⟨(R u23 Z308 23),(R u82 Z1121 82),(R (R Z2061 u102 102) u112 112),Z3539⟩,⟨Z531,(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z657,(R (R Z1469 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z3913⟩,⟨(R u82 Z907 82),(R u100 Z1779 100),Z3113,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4135 u48 48) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),Z1860,(R u63 Z3273 63)⟩,⟨Z353,Z1202,(R u34 Z2122 34),Z3601⟩,⟨Z562,(R (R Z1367 u31 31) u59 59),Z2594,Z3816⟩,⟨Z721,Z1532,Z2898,Z3950⟩⟩,⟨⟨Z184,(R u23 Z1025 23),(R u34 Z1911 34),Z3417⟩,⟨(R u1 Z423 1),Z1239,Z2200,Z3644⟩,⟨Z612,Z1407,Z2656,Z3848⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1592 95) 127),Z2946,Z3977⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),Z3491⟩,⟨(R (R Z509 u66 66) u106 106),Z1280,Z2281,Z3724⟩,⟨Z634,Z1439,Z2710,Z3886⟩,⟨Z808,(R u95 Z1640 95),(R u126 Z2998 126),Z4059⟩⟩,⟨⟨Z315,(R u23 Z1135 23),Z2074,Z3547⟩,⟨Z539,(R u82 Z1323 82),(R (R (R Z2377 u102 102) u106 106) u112 112),Z3784⟩,⟨Z664,(R u95 Z1474 95),(R (R Z2778 u50 50) u62 62),Z3919⟩,⟨(R u23 Z922 23),Z1790,(R Z3121 u123 123),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4139 u48 48) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),Z1872,Z3321⟩,⟨Z398,Z1224,(R u34 Z2134 34),Z3614⟩,⟨Z571,(R u95 Z1384 95),(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨Z725,(R u126 Z1536 126),(R (R Z2907 u119 119) u128 128),Z3956⟩⟩,⟨⟨(R u1 Z206 1),(R u23 Z1038 23),Z1929,Z3445⟩,⟨(R u65 Z440 65),Z1248,(R (R Z2219 u111 111) u123 123),Z3670⟩,⟨Z616,Z1414,(R (R Z2673 u36 36) u50 50),Z3860⟩,⟨Z778,Z1606,(R (R Z2959 u123 123) u125 125),Z4038⟩⟩,⟨⟨Z262,(R u82 Z1107 82),Z2014,Z3498⟩,⟨Z518,(R Z1286 u81 81),(R Z2302 u61 61),Z3737⟩,⟨Z645,Z1443,(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨Z815,Z1746,Z3087,Z4067⟩⟩,⟨⟨(R u23 Z319 23),(R (R (R u23 Z1154 23) u31 31) u55 55),Z2083,Z3572⟩,⟨Z545,(R u82 Z1331 82),(R u63 Z2399 63),Z3793⟩,⟨Z671,(R u95 Z1487 95),(R u126 Z2788 126),Z3929⟩,⟨(R u23 Z935 23),(R u100 (R u98 Z1827 98) 100),(R u126 Z3221 126),(R (R Z4115 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,Z953,(R u100 (R u98 Z1838 98) 100),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z333,(R u23 Z1187 23),Z2109,Z3579⟩,⟨Z554,Z1343,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3803⟩,⟨Z706,Z1503,Z2872,Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),Z1894,Z3328⟩,⟨Z404,(R Z1229 u87 87),Z2179,Z3620⟩,⟨Z593,Z1398,(R (R Z2642 u119 119) u123 123),Z3835⟩,⟨(R Z748 u31 31),(R u126 Z1542 126),Z2920,Z3966⟩⟩,⟨⟨(R u65 Z221 65),Z1058,(R Z1982 u55 55),Z3465⟩,⟨(R u65 Z450 65),(R Z1260 u17 17),Z2233,Z3691⟩,⟨Z621,Z1429,Z2682,Z3875⟩,⟨Z785,(R Z1628 u31 31),Z2965,Z4045⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R u82 Z1115 82),(R u100 Z2044 100),Z3524⟩,⟨Z528,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z652,Z1453,(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨(R u18 Z890 18),(R (R Z1769 u33 33) u36 36),(R Z3096 u59 59),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4129,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z966 u81 81) u87 87),(R u100 Z1850 100),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z347 u87 87),(R u23 Z1192 23),(R (R Z2115 u97 97) u106 106),Z3594⟩,⟨Z559,(R (R Z1363 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3809⟩,⟨Z718,(R Z1525 u62 62),(R Z2881 u55 55),Z3945⟩⟩,⟨⟨Z173,(R u82 Z1012 82),(R (R Z1901 u97 97) u102 102),Z3339⟩,⟨(R u1 Z417 1),(R Z1233 u87 87),(R Z2195 u59 59),Z3639⟩,⟨Z605,Z1403,Z2647,Z3841⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1583 95) 127),(R (R Z2934 u59 59) u61 61),(R (R Z3972 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z1076,Z1997,Z3473⟩,⟨(R Z484 u2 2),Z1271,Z2259,Z3719⟩,⟨Z631,Z1436,(R u100 Z2693 100),Z3883⟩,⟨(R Z799 u48 48),(R u95 Z1633 95),(R (R Z2991 u50 50) u62 62),Z4053⟩⟩,⟨⟨Z309,Z1126,Z2064,Z3540⟩,⟨Z532,(R u82 Z1316 82),Z2329,Z3771⟩,⟨Z659,(R (R Z1470 u31 31) u61 61),Z2753,Z3914⟩,⟨(R u82 Z910 82),(R u100 Z1780 100),(R (R Z3118 u123 123) u128 128),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4136 u48 48) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z981 18),Z1866,Z3317⟩,⟨Z372,Z1208,(R u34 Z2125 34),Z3602⟩,⟨Z563,(R u95 Z1368 95),Z2598,Z3817⟩,⟨Z722,(R u126 Z1533 126),Z2901,Z3951⟩⟩,⟨⟨(R u100 Z185 100),(R u23 Z1027 23),(R u34 Z1916 34),Z3424⟩,⟨(R u1 Z424 1),Z1242,Z2205,Z3649⟩,⟨Z613,Z1411,Z2665,Z3849⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1595 95) 127),Z2947,Z3979⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),Z3493⟩,⟨(R (R Z510 u66 66) u106 106),(R Z1282 u81 81),(R Z2297 u61 61),Z3726⟩,⟨Z637,Z1440,(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨Z809,Z1649,(R u126 Z3004 126),Z4060⟩⟩,⟨⟨(R u23 Z316 23),(R u23 Z1141 23),Z2076,Z3553⟩,⟨Z541,(R u82 Z1325 82),(R u63 Z2394 63),Z3787⟩,⟨Z667,(R u95 Z1475 95),(R (R Z2779 u50 50) u62 62),Z3923⟩,⟨(R u23 Z924 23),Z1791,(R (R Z3122 u123 123) u128 128),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R Z1874 u33 33),Z3323⟩,⟨Z400,Z1225,(R u34 Z2137 34),Z3616⟩,⟨Z584,(R Z1391 u123 123),(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨Z726,Z1538,(R (R Z2909 u119 119) u128 128),Z3957⟩⟩,⟨⟨(R u1 Z207 1),(R u23 Z1039 23),Z1958,Z3460⟩,⟨(R u65 Z441 65),Z1251,(R (R Z2221 u111 111) u123 123),Z3671⟩,⟨Z617,Z1423,Z2678,Z3861⟩,⟨Z779,Z1617,(R (R Z2960 u123 123) u125 125),Z4039⟩⟩,⟨⟨Z275,(R u82 Z1108 82),Z2021,Z3500⟩,⟨Z519,(R Z1287 u81 81),Z2307,Z3738⟩,⟨Z646,Z1444,Z2732,Z3902⟩,⟨Z817,Z1763,Z3091,Z4068⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2089 u33 33),Z3574⟩,⟨Z546,(R u82 Z1332 82),(R u63 Z2401 63),Z3794⟩,⟨Z687,(R Z1498 u125 125),(R u126 Z2794 126),Z3930⟩,⟨(R u23 Z936 23),(R u100 (R u98 Z1828 98) 100),(R u126 Z3222 126),Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
