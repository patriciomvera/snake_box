import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s390224 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136901614297269) (lf 3424599) (lf 9518817198302440800262)) (node (lf 1204243) (lf 15638143177) (lf 117657945423896) (lf 1204243)) (node (lf 87971601793174) (lf 66526963769431) (lf 1491011) (lf 87971601793174)) (node (lf 11879686315) (lf 1657386792259289136) (lf 11879686315) (lf 11879686315))) (node (node (lf 13355901063) (lf 106115557138589) (lf 3424615) (lf 13355901063)) (node (lf 954862087519248530) (lf 1504246261309030414) (lf 131951865233436) (lf 954862087519248530)) (node (lf 106113677861009) (lf 53332555767837) (lf 1876160) (lf 106113677861009)) (node (lf 96768768655502) (lf 2039929) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11476885643) (lf 811075) (lf 3375481) (lf 11476885643)) (node (lf 84628054252200188107210772) (lf 132505178595529) (lf 1294450) (lf 84628054252200188107210772)) (node (lf 1026919682631073954) (lf 1941733) (lf 13825359950) (lf 1026919682631073954)) (node (lf 132504104607913) (lf 3326211) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 113811198697611) (lf 118211393167559) (lf 113259361976336) (lf 113811198697611)) (node (lf 86871888846994) (lf 14564368595) (lf 16644333688) (lf 86871888846994)) (node (lf 11342766217) (lf 108807751456828358694338600) (lf 15435874400) (lf 11342766217)) (node (lf 12685090997) (lf 3350935) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 1204363) (lf 136901614297241) (lf 3391835) (lf 1204363)) (node (lf 14161191059) (lf 43435877294091) (lf 126454038577176) (lf 14161191059)) (node (lf 1318945) (lf 136903762043093) (lf 1491040) (lf 1318945)) (node (lf 12685025453) (lf 132506722107568) (lf 12685025453) (lf 12685025453))) (node (node (lf 40133852274697) (lf 12953559197) (lf 3309929) (lf 40133852274697)) (node (lf 100615985504407) (lf 114363102478534) (lf 1491102) (lf 100615985504407)) (node (lf 811043) (lf 1585320401323098144) (lf 1572978) (lf 811043)) (node (lf 106114751783085) (lf 1693419987324829752) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 24740957921293) (lf 1876169) (lf 3539321) (lf 24740957921293)) (node (lf 119307817394327) (lf 1080978823225868432) (lf 1490979) (lf 119307817394327)) (node (lf 127005338443943) (lf 1612345848116297766) (lf 14362124374) (lf 127005338443943)) (node (lf 7717953587) (lf 3522833) (lf 7717953587) (lf 7717953587))) (node (node (lf 113811198828687) (lf 1035941177416278150) (lf 15369109520) (lf 113811198828687)) (node (lf 85835946946058649289785356) (lf 16443416725) (lf 13825851470) (lf 85835946946058649289785356)) (node (lf 15637815465) (lf 9150666052578913616040) (lf 16643981408) (lf 15637815465)) (node (lf 101717107957927) (lf 3293509) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 1543626759) (lf 136902151184553) (lf 3408225) (lf 1543626759)) (node (lf 12013756563) (lf 7315497035) (lf 10604478492) (lf 12013756563)) (node (lf 53328528744465) (lf 136903762043033) (lf 1491050) (lf 53328528744465)) (node (lf 15906349229) (lf 1666395641519685682) (lf 15906349229) (lf 15906349229))) (node (node (lf 5033271307) (lf 106115557105825) (lf 3342701) (lf 5033271307)) (node (lf 100615985488019) (lf 1712209) (lf 14362591318) (lf 100615985488019)) (node (lf 1859747) (lf 106994141370980030466244642) (lf 16643981379) (lf 1859747)) (node (lf 97318524493969) (lf 1121530463204868280) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 1171471) (lf 1630279) (lf 3383707) (lf 1171471)) (node (lf 7969822190145161576584) (lf 63228026200147) (lf 14362001443) (lf 7969822190145161576584)) (node (lf 8486285992611741450374) (lf 127558852821190) (lf 14362230870) (lf 8486285992611741450374)) (node (lf 4094107701) (lf 3195173) (lf 4094107701) (lf 4094107701))) (node (node (lf 26939175837705) (lf 7047028745) (lf 136349106503696) (lf 26939175837705)) (node (lf 8117414157133615939724) (lf 1540279456911376406) (lf 1425509) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 1941613) (lf 16644874360) (lf 96218878664843)) (node (lf 101167352135830) (lf 3408207) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 10134610055) (lf 1414163271698956314) (lf 3514795) (lf 10134610055)) (node (lf 29139004497941) (lf 14832771277) (lf 113260167282716) (lf 29139004497941)) (node (lf 88521357598865) (lf 1558296054712582170) (lf 13825998926) (lf 88521357598865)) (node (lf 96218744414351) (lf 66528306159669) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13624254603) (lf 106115490054304) (lf 3482023) (lf 13624254603)) (node (lf 118208171532423) (lf 62127843434513) (lf 1876126) (lf 118208171532423)) (node (lf 1482921) (lf 893029) (lf 15369617486) (lf 1482921)) (node (lf 132503030849681) (lf 134156258083004) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 96217938927759) (lf 56630687948871) (lf 10939924496) (lf 96217938927759)) (node (lf 1946378251) (lf 14228807826) (lf 15436374118) (lf 1946378251)) (node (lf 7046897705) (lf 1908841) (lf 16107044954) (lf 7046897705)) (node (lf 12416622771) (lf 3211569) (lf 12416622771) (lf 12416622771))) (node (node (lf 114909770817679) (lf 15638012103) (lf 11678187544) (lf 114909770817679)) (node (lf 88521357615247) (lf 118761685926038) (lf 16107552880) (lf 88521357615247)) (node (lf 7315234859) (lf 16175177901) (lf 136354877866086) (lf 7315234859)) (node (lf 66524279119897) (lf 3539279) (lf 66524279119897) (lf 66524279119897))))) (node (node (node (node (lf 1138823) (lf 106115288719529) (lf 3473751) (lf 1138823)) (node (lf 5570256915) (lf 15638012041) (lf 10201284632) (lf 5570256915)) (node (lf 87971601793166) (lf 53332287348761) (lf 13825917006) (lf 87971601793166)) (node (lf 12684992683) (lf 132506789224625) (lf 12684992683) (lf 12684992683))) (node (node (lf 13356032135) (lf 12953559221) (lf 3457383) (lf 13356032135)) (node (lf 1237015) (lf 1504245711217672206) (lf 136349911810076) (lf 1237015)) (node (lf 725166411895472272) (lf 53332555702301) (lf 15436611686) (lf 725166411895472272)) (node (lf 96218677297294) (lf 66528306077753) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13624369291) (lf 11953940565911115726914) (lf 3424633) (lf 13624369291)) (node (lf 84628054252200188107210760) (lf 941365585509941392) (lf 16644292728) (lf 84628054252200188107210760)) (node (lf 1368103) (lf 2007269) (lf 136353267253326) (lf 1368103)) (node (lf 132504104607889) (lf 3350935) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 96217938911367) (lf 127008023109831) (lf 117657408552976) (lf 96217938911367)) (node (lf 86871888846986) (lf 14295916693) (lf 1491118) (lf 86871888846986)) (node (lf 15637749927) (lf 136905372803303) (lf 868448) (lf 15637749927)) (node (lf 16443187381) (lf 3547567) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 1335435) (lf 106115288703129) (lf 3473755) (lf 1335435)) (node (lf 10403111059) (lf 58829979639883) (lf 131951596797976) (lf 10403111059)) (node (lf 18143888220177) (lf 119311441764505) (lf 1491045) (lf 18143888220177)) (node (lf 11879686285) (lf 64329148555347) (lf 11879686285) (lf 11879686285))) (node (node (lf 900812294115631238) (lf 12684992669) (lf 3342697) (lf 900812294115631238)) (node (lf 118208171548823) (lf 114363102478478) (lf 1573022) (lf 118208171548823)) (node (lf 1368227) (lf 1585320401323032608) (lf 16644571256) (lf 1368227)) (node (lf 97318524526737) (lf 136905641238713) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 112711552966797) (lf 1745101) (lf 3187075) (lf 112711552966797)) (node (lf 119309428072601) (lf 1728595) (lf 1491107) (lf 119309428072601)) (node (lf 127005875314855) (lf 1612345848116068390) (lf 15369683030) (lf 127005875314855)) (node (lf 100617462112403) (lf 3522841) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 7600770206283894702214) (lf 1035945575462789254) (lf 126453501706256) (lf 7600770206283894702214)) (node (lf 85837127537679366701088780) (lf 1761367) (lf 14362722390) (lf 85837127537679366701088780)) (node (lf 12416524425) (lf 59930565173291) (lf 15436914790) (lf 12416524425)) (node (lf 101717107859607) (lf 3342661) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 4765048839) (lf 136902151184537) (lf 3440993) (lf 4765048839)) (node (lf 14161240211) (lf 7315496973) (lf 11678220316) (lf 14161240211)) (node (lf 88521357631641) (lf 977398781112287384) (lf 16107618416) (lf 88521357631641)) (node (lf 8707709976289488486540) (lf 1666395090623021106) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 5033287691) (lf 106115288670369) (lf 3375473) (lf 5033287691)) (node (lf 118208171532435) (lf 62127843434573) (lf 1294426) (lf 118208171532435)) (node (lf 10773348927599370633250) (lf 15302680738) (lf 117661569302606) (lf 10773348927599370633250)) (node (lf 132503030849705) (lf 136904768684216) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 43431850270731) (lf 47834058006599) (lf 83572547584016) (lf 43431850270731)) (node (lf 7969822190145161560200) (lf 63228026216531) (lf 14362632278) (lf 7969822190145161560200)) (node (lf 8486322021408760414342) (lf 127558852821158) (lf 136353804124246) (lf 8486322021408760414342)) (node (lf 3825639445) (lf 3309861) (lf 3825639445) (lf 3825639445))) (node (node (lf 82209907429036952849072140) (lf 99135754527527676485877768) (lf 85772107743256) (lf 82209907429036952849072140)) (node (lf 8117414155484147122316) (lf 1540278906820018198) (lf 1876142) (lf 8117414155484147122316)) (node (lf 94569476931722) (lf 62129722712141) (lf 15435907174) (lf 94569476931722)) (node (lf 101167352037526) (lf 3440975) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 11208351879) (lf 1548349) (lf 3539297) (lf 11208351879)) (node (lf 46731190542357) (lf 1695823) (lf 117658213859356) (lf 46731190542357)) (node (lf 106113677910169) (lf 1558295504352788506) (lf 14362869846) (lf 106113677910169)) (node (lf 792729753094504590) (lf 16712114357) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 10403045515) (lf 106115489988768) (lf 3506545) (lf 10403045515)) (node (lf 118209782210711) (lf 62128917192721) (lf 15436333158) (lf 118209782210711)) (node (lf 1482925) (lf 958565) (lf 126457662455886) (lf 1482925)) (node (lf 106114751766673) (lf 3162371) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 113811198713999) (lf 47834057990151) (lf 11678122000) (lf 113811198713999)) (node (lf 6107144219) (lf 14363025554) (lf 16107044899) (lf 6107144219)) (node (lf 7046766601) (lf 66528037642343) (lf 16643981402) (lf 7046766601)) (node (lf 12685058227) (lf 3506485) (lf 12685058227) (lf 12685058227))) (node (node (lf 114910844690577) (lf 13490512009) (lf 12215058456) (lf 114910844690577)) (node (lf 88521357582479) (lf 118761685827734) (lf 1425522) (lf 88521357582479)) (node (lf 7315267629) (lf 1974385) (lf 136355548954736) (lf 7315267629)) (node (lf 66524279021593) (lf 3391829) (lf 66524279021593) (lf 66524279021593))))) (node (node (node (node (lf 1204359) (lf 106115288719513) (lf 3490135) (lf 1204359)) (node (lf 10403094675) (lf 1663051) (lf 10201333784) (lf 10403094675)) (node (lf 87971601760398) (lf 66526426882073) (lf 14362787926) (lf 87971601760398)) (node (lf 11611234445) (lf 132506990739632) (lf 11611234445) (lf 11611234445))) (node (node (lf 1122313) (lf 106115557073053) (lf 3506535) (lf 1122313)) (node (lf 47830433718291) (lf 114912858300615) (lf 1335454) (lf 47830433718291)) (node (lf 864779649611399312) (lf 14832738461) (lf 1572970) (lf 864779649611399312)) (node (lf 1450033) (lf 1693419988130267224) (lf 1450033) (lf 1450033))) (node (node (lf 13624500363) (lf 1679561) (lf 3449251) (lf 13624500363)) (node (lf 84628054252200188107194376) (lf 1080978823360118928) (lf 1425443) (lf 84628054252200188107194376)) (node (lf 1324080283297005574) (lf 1892455) (lf 14362034262) (lf 1324080283297005574)) (node (lf 8855234388183685070992) (lf 3482023) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 113810124955783) (lf 118211393151111) (lf 9664413712) (lf 113810124955783)) (node (lf 85772310036618) (lf 14832836821) (lf 1573038) (lf 85772310036618)) (node (lf 12416589993) (lf 8855486620552901755048) (lf 16107044960) (lf 12416589993)) (node (lf 12685058197) (lf 3178821) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 1335443) (lf 136902151184565) (lf 3318163) (lf 1335443)) (node (lf 12013723795) (lf 113813212455051) (lf 10201481240) (lf 12013723795)) (node (lf 53328528777241) (lf 136903762043081) (lf 1876150) (lf 53328528777241)) (node (lf 15906250925) (lf 64329148424243) (lf 15906250925) (lf 15906250925))) (node (node (lf 900812294652502150) (lf 106115557171377) (lf 3359083) (lf 900812294652502150)) (node (lf 100615582834823) (lf 114363102445710) (lf 1294403) (lf 100615582834823)) (node (lf 1400995) (lf 1585320401054597152) (lf 786499) (lf 1400995)) (node (lf 132503030849709) (lf 136905574121656) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 918820095555379338) (lf 1876181) (lf 3219847) (lf 918820095555379338)) (node (lf 7969822190145161576596) (lf 50033618231379) (lf 1573027) (lf 7969822190145161576596)) (node (lf 100617059360903) (lf 1612345298024710182) (lf 126458199326806) (lf 100617059360903)) (node (lf 98968060313746) (lf 3522845) (lf 98968060313746) (lf 98968060313746))) (node (node (lf 7600842263877932630150) (lf 1646665) (lf 131951059927056) (lf 7600842263877932630150)) (node (lf 85837127663781805736280084) (lf 1540279456911474758) (lf 1425498) (lf 85837127663781805736280084)) (node (lf 8560118009301034123400) (lf 1630362445917470762) (lf 16108003440) (lf 8560118009301034123400)) (node (lf 828762948696850582) (lf 3490121) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 11208302727) (lf 9150418326558640242840) (lf 3473761) (lf 11208302727)) (node (lf 14161436819) (lf 14027432139) (lf 12215091228) (lf 14161436819)) (node (lf 88521357631633) (lf 1117012018828214424) (lf 1491058) (lf 88521357631633)) (node (lf 97318524510375) (lf 2007157) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 10403029131) (lf 869298094524989600) (lf 3441009) (lf 10403029131)) (node (lf 118209782145171) (lf 62128917192783) (lf 1294432) (lf 118209782145171)) (node (lf 1482915) (lf 827491) (lf 13825163342) (lf 1482915)) (node (lf 106114751783057) (lf 2007229) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 43431850270727) (lf 56630151028807) (lf 85771570872336) (lf 43431850270727)) (node (lf 1269787) (lf 50033618214931) (lf 786467) (lf 1269787)) (node (lf 2751782921) (lf 127558852591782) (lf 786522) (lf 2751782921)) (node (lf 7852204085) (lf 3326245) (lf 7852204085) (lf 7852204085))) (node (node (lf 82209907429036952849072136) (lf 14027399367) (lf 10604445720) (lf 82209907429036952849072136)) (node (lf 8117414157133615890572) (lf 119311441649815) (lf 15436464230) (lf 8117414157133615890572)) (node (lf 95668988559498) (lf 62129722712109) (lf 131956831289446) (lf 95668988559498)) (node (lf 100617260679318) (lf 3457359) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 13355835527) (lf 4094074909) (lf 3342691) (lf 13355835527)) (node (lf 99516339658901) (lf 1504246261309063238) (lf 10469769244) (lf 99516339658901)) (node (lf 106113677910161) (lf 1810525) (lf 1572954) (lf 106113677910161)) (node (lf 96768768688294) (lf 136905641074869) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 11476787339) (lf 106115221553312) (lf 3359091) (lf 11476787339)) (node (lf 31337759301641) (lf 132505178595533) (lf 1294442) (lf 31337759301641)) (node (lf 1876141) (lf 1876195) (lf 13825294414) (lf 1876141)) (node (lf 132504104607917) (lf 3195139) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 96217938911371) (lf 56630151012359) (lf 12214992912) (lf 96217938911371)) (node (lf 87421711769747) (lf 7852433491) (lf 16107462768) (lf 87421711769747)) (node (lf 11879653543) (lf 66528037642313) (lf 827488) (lf 11879653543)) (node (lf 12148170901) (lf 3211577) (lf 12148170901) (lf 12148170901))) (node (node (lf 7674638247921714299016) (lf 14564335817) (lf 12886147096) (lf 7674638247921714299016)) (node (lf 87421577519247) (lf 118211594469526) (lf 16644423800) (lf 87421577519247)) (node (lf 7315365933) (lf 1657386792527921232) (lf 16643981426) (lf 7315365933)) (node (lf 1405154423310975000) (lf 3359063) (lf 1405154423310975000) (lf 1405154423310975000))))) (node (node (node (node (lf 1335431) (lf 136902151184567) (lf 3359067) (lf 1335431)) (node (lf 12013707411) (lf 50033081294923) (lf 15369175064) (lf 12013707411)) (node (lf 87421510402190) (lf 66526963769369) (lf 1491034) (lf 87421510402190)) (node (lf 15906218155) (lf 132506990543024) (lf 15906218155) (lf 15906218155))) (node (node (lf 13745036271623) (lf 12953559213) (lf 3211625) (lf 13745036271623)) (node (lf 87421443301511) (lf 114912858267791) (lf 1425566) (lf 87421443301511)) (node (lf 319523) (lf 1585320401323098192) (lf 16107700336) (lf 319523)) (node (lf 1369121227708629008) (lf 1693419988130136120) (lf 1369121227708629008) (lf 1369121227708629008))) (node (node (lf 15944059559947) (lf 1745097) (lf 3506553) (lf 15944059559947)) (node (lf 88520954929289) (lf 1080978823360086160) (lf 1425571) (lf 88520954929289)) (node (lf 100617059377319) (lf 1612345848116297798) (lf 14362083414) (lf 100617059377319)) (node (lf 1466419) (lf 3547567) (lf 1466419) (lf 1466419))) (node (node (lf 113811198697607) (lf 963883583378350214) (lf 9664462864) (lf 113811198697607)) (node (lf 86871821664394) (lf 16443449557) (lf 1425475) (lf 86871821664394)) (node (lf 11879653513) (lf 9150634525732254580904) (lf 933984) (lf 11879653513)) (node (lf 16443220149) (lf 3195205) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 89070240874630) (lf 106115288604825) (lf 3375457) (lf 89070240874630)) (node (lf 14161207443) (lf 13691871370) (lf 136349643374616) (lf 14161207443)) (node (lf 53328528777233) (lf 119311441666201) (lf 15436529766) (lf 53328528777233)) (node (lf 12684992653) (lf 1666395641519816786) (lf 12684992653) (lf 12684992653))) (node (node (lf 1138699) (lf 106115557171361) (lf 3457387) (lf 1138699)) (node (lf 118209782161559) (lf 113813011087502) (lf 13825720398) (lf 118209782161559)) (node (lf 1466531) (lf 63229100089443) (lf 16107044931) (lf 1466531)) (node (lf 106114751783081) (lf 136905573990584) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 918828891648401546) (lf 125358554317000) (lf 3416479) (lf 918828891648401546)) (node (lf 7969822186296669536392) (lf 63227757764691) (lf 13825761358) (lf 7969822186296669536392)) (node (lf 127005875364007) (lf 128108608413863) (lf 131955757547606) (lf 127005875364007)) (node (lf 1482805) (lf 3178789) (lf 1482805) (lf 1482805))) (node (node (lf 1187857) (lf 4899528713) (lf 9664610320) (lf 1187857)) (node (lf 103914654638235) (lf 1540279456911474710) (lf 1425504) (lf 103914654638235)) (node (lf 1400875) (lf 1630361895557480490) (lf 16643981413) (lf 1400875)) (node (lf 101167352135846) (lf 3359055) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 13355786375) (lf 9150449853405299277976) (lf 3490145) (lf 13355786375)) (node (lf 15944596496403) (lf 13758980237) (lf 12886179868) (lf 15944596496403)) (node (lf 106113677910173) (lf 1558296054712647706) (lf 16644489336) (lf 106113677910173)) (node (lf 97318524477583) (lf 66528306159701) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 11476770955) (lf 106115490054320) (lf 3457393) (lf 11476770955)) (node (lf 100615985488007) (lf 53331750412305) (lf 1294437) (lf 100615985488007)) (node (lf 1417385) (lf 860261) (lf 13825212494) (lf 1417385)) (node (lf 132504104607919) (lf 1941693) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 96216999387271) (lf 56630687899719) (lf 10604380176) (lf 96216999387271)) (node (lf 1946378259) (lf 118211795902611) (lf 1335392) (lf 1946378259)) (node (lf 3825606697) (lf 127008761233574) (lf 15435874394) (lf 3825606697)) (node (lf 93091568025198314593337364) (lf 3211559) (lf 93091568025198314593337364) (lf 93091568025198314593337364))) (node (node (lf 82209907429036952849055752) (lf 14564270279) (lf 10939990040) (lf 82209907429036952849055752)) (node (lf 88521357615255) (lf 118761685926086) (lf 1425514) (lf 88521357615255)) (node (lf 1417261) (lf 13429720636300764741676) (lf 15435972710) (lf 1417261)) (node (lf 1515577) (lf 3490127) (lf 1515577) (lf 1515577)))) (node (node (node (lf 11208417415) (lf 4094009373) (lf 3359079) (lf 11208417415)) (node (lf 954862087250813074) (lf 1504246261309063182) (lf 126454307012636) (lf 954862087250813074)) (node (lf 106113677893785) (lf 53332555816989) (lf 1572960) (lf 106113677893785)) (node (lf 96768768688270) (lf 1117027413064843444) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 13624270987) (lf 581699) (lf 3424627) (lf 13624270987)) (node (lf 84628054144109948558278664) (lf 114912858316945) (lf 16107421808) (lf 84628054144109948558278664)) (node (lf 1876149) (lf 1908965) (lf 131955220676686) (lf 1876149)) (node (lf 106114751733905) (lf 3293443) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 113810124955787) (lf 56630687883271) (lf 12886081552) (lf 113810124955787)) (node (lf 87421711769739) (lf 102762974726248130400632852) (lf 16643981347) (lf 87421711769739)) (node (lf 12416524455) (lf 66528037642281) (lf 1876064) (lf 12416524455)) (node (lf 16443154611) (lf 3522875) (lf 16443154611) (lf 16443154611))) (node (node (lf 7674638256168252850316) (lf 15638077641) (lf 113259898847256) (lf 7674638256168252850316)) (node (lf 720663361889681550) (lf 1777753) (lf 1573046) (lf 720663361889681550)) (node (lf 7315234829) (lf 1657386792527724592) (lf 7315234829) (lf 7315234829)) (node (lf 106115288719541) (lf 3408215) (lf 106115288719541) (lf 106115288719541))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a19cc33906ed 0xd221bbc23f0482 0x93a2bfc1270252 0x9d4155458184fa) (w 0x114420f4583855e 0x15841ad85688b0b 0x162618384888b0f 0x15ec2b283070915)) (q (w 0x15e42c485608b17 0x163622284428b13 0x163e22184450869 0x9f418a45918702) (w 0xc3e187824e8b27 0x110e22184450825 0xd6c1d24595865a 0x1666228840e8b2f))) (q (q (w 0x11aa2cdc5850881 0xf4a2cec5750576 0x90c09983e9081a 0x108e1e284228b3f) (w 0xa542c045a1869a 0x168e22884328b03 0xcb22c8c5910b2d 0x126a2d2c2bb0222)) (q (w 0x1514240831f0226 0xcb41958301060e 0x2ec08345a78212 0x9e41a783668b53) (w 0x5600a802c8b57 0x16b613a827d05f5 0x16022d1c5a3083d 0x134c007458185c2)))) (q (q (q (w 0x138c03485028b5f 0x132c02e800e8b63 0x12aa2dac4e30b67 0x106420b45b78452) (w 0xfd621c83f48b73 0x101a1fbc41907ed 0x16ee207840788a2 0x3a266c4cd001d)) (q (w 0xc2c18744d789ae 0xc3e0a7819c8617 0x16f627680690a69 0x16fe29b806909dd) (w 0x386071800901c1 0xff2071c4450801 0x132c007440188a2 0x38e07183f28997))) (q (q (w 0x142428283010a2d 0x170e200840e8b83 0x171616583170a39 0x5022e3c1a90281) (w 0xf52269c54b09a6 0xbc21e1c1330786 0x6bc2e343d587fa 0x17c02e84e887fb)) (q (w 0x4ac09781f48a97 0x172603481068b8f 0xfba2e5c1b7046d 0x173620783ef88a2) (w 0x113c20445cf8542 0xc5c1ffc3ff0813 0x100a2e8c2d305e6 0x17561a585d38846))))) (q (q (q (q (w 0x4bc0f745d785e2 0x76c0f745d98256 0x177622283f28bb7 0x17640a785db07f9) (w 0xd560a7835487fb 0x1142ecc14f0345 0x18415682ab04d6 0x15dc16985568bb7)) (q (w 0x178616985288bbf 0x12fc2f1c35b0695 0x168c1c045e58976 0x12ec25f835b0bca) (w 0x131e263800e8b47 0x3a2e3c5c7001d 0xcbc25e44cf899e 0xcbc2b145e58982))) (q (q (w 0x2860ee80a08ac7 0x3ca2d1c5a30985 0x542079c3250456 0x9fc1b341518256) (w 0x732115c387070a 0x6bc0d0432583be 0xd0c1d645e7828e 0xa041c445e9867e)) (q (w 0xa5416445eb84fa 0x17b615682af04fa 0xb221e2c3c5086d 0x10b221bc2470496) (w 0x163c1d4442d88a2 0x17be2c3837d0b1f 0x17c609b813b0429 0x10f221fc445087d)))) (q (q (q (w 0x112c1dd443d88a2 0x4cc00083cf0777 0x112e13a826a879f 0xaaa010c0210559) (w 0x17ce157844b8896 0x93a2fac18102e5 0xf1c1ef45f78582 0xf7e0518106878f)) (q (w 0xe022fcc0650209 0xb9c1cf458f8b1e 0x17ee0db84be873f 0x67a217c439085d) (w 0x67a21cc1830312 0x1a426345fd82ba 0xd641d4406580ca 0x111622284208bff))) (q (q (w 0x40a300c263055d 0x8c17e46038082 0xb941274605803e 0xa6614c85ad05f2) (w 0x1682303c0690555 0x160417d4609865e 0x182e13282fc8b03 0xaba306c32f0a49)) (q (w 0x57c0a8460f80d2 0x3a308c1f503e2 0x78411d447788ee 0xeec1f24613847a) (w 0x9c1ddc2430002 0x30c04d80970052 0xcb2014c10b0182 0x106421d40c18576)))))) (q (q (q (q (q (w 0x18560e581f087cb 0x5ac00b827b0059 0xbc42e1832c802f 0xc1c2ca83a8805b) (w 0x98c17e416b86b6 0x17f62fe81a28b2b 0x185e021803b0555 0x186618b85bb0651)) (q (w 0x8e21f2c3e5082d 0x11441ea44178452 0xfae1f5824287ab 0xd6c1a3859b0751) (w 0x101620c840488a3 0xcaa30dc1f70479 0x187e18b861d8b76 0xc9a310c16306c9))) (q (q (w 0x90a2e1c2f10b86 0x110c1d243e987d2 0xa7c2e6832a8887 0x173e2e7832c8b9b) (w 0x107a210c5dd0841 0x96414e441f8b32 0x177612882a08b33 0x52311c207075d)) (q (w 0x21c050401582c2 0x58609781cc8143 0x5ca098c1310665 0x4ac0a94173825a) (w 0x73619f85aa82a7 0xd920bac12d02e9 0xcfc1b44333867e 0xd9e19f836686cb)))) (q (q (q (w 0x192192c12f0649 0xd0c1cf405f80be 0xd0e09685f480cb 0x5121b0c33706c1) (w 0x4a41984127824e 0x12e02580f2828b 0x2079c22d07f9 0xf04000422d877e)) (q (w 0x61de80008663 0x4ca1b4c3d10265 0xf6c0eb413387a6 0x90e1f3824283af) (w 0xb7a139c3ed04e5 0x9ca16fc44f07f6 0xf8c1e442738832 0xef61f183ca873f))) (q (q (w 0x21dfc3e30799 0x11341b44001889a 0x90e226824286d3 0xfa2116c40d0459) (w 0xf8419843c1881a 0x4ae095800e8663 0x3a09ac135001d 0x4bc007412d825a)) (q (w 0xf26252800e825f 0x3a1e5c4d9001d 0x138400743cd89ba 0x3e22c800e87a3) (w 0x502003c0070281 0x340a0400b8016 0xcd41208144801b 0x4c619e81308283))))) (q (q (q (q (w 0x176a0a2c1630399 0x3542e241cd8006 0xf6e145859887a7 0x138a1f0c40907e1) (w 0x138a1f1c4e5040e 0x1c09743e78176 0x38c15143e98016 0xaa401f828e87db)) (q (w 0xb2c2ca403f855a 0xf861f0831a8553 0x2c0068007098d 0xe3c21f83f287e3) (w 0x15412e82a0871f 0xf9e1f384a684bb 0xfee05b80b1098d 0x10a21fec01b0255))) (q (q (w 0x6941c043c18782 0xea40fb83a3047a 0x11041d284330882 0x10361de80288813) (w 0xbe21f8c4f307e1 0x8a411d44198156 0xbdc04782d88853 0x9fc1c2443f85f6)) (q (w 0x2ac17d444d870e 0xcc0088330889f 0x10aa019c2a1053a 0x28406743318786) (w 0xd5c13c83528857 0x129604881f088b3 0x10fa263c25905d9 0xd8221fc24704ea)))) (q (q (q (w 0x81c11b43c18782 0x7cc0ec816089b3 0x1442ee44dd83ea 0x93a270c10705f6) (w 0xeca184c30d0612 0x8041d642138426 0x16ec18c44f38736 0xb4c26345998652)) (q (w 0xd461318350898f 0xdfa2d5c13106ad 0x43c22d45bb87ca 0x89c11183f08b8b) (w 0x177615e85f68bb7 0xcb22fac261007d 0xb622fbc37d07ca 0x22c2ca462585c2))) (q (q (w 0xa5414746278126 0x110e221832c852b 0xbba314c37907e1 0xc2c227462b85a6) (w 0x18b616982ec889f 0x8da317c0b10201 0x16ec06046318bb6 0xd6c2c845bb8576)) (q (w 0x13e14b804e8b23 0x7ee1af81fb0751 0x4aa319c0db062d 0x492047c01f011e) (w 0x374265463580f6 0x11ea31cc03b0c6f 0x43c24a40ab8156 0x170418380aa8c77))))))) (q (q (q (q (q (q (w 0xad428440ab8a2e 0x18de06f86368b83 0x1434006800b0995 0x18fe15b845c8c7b) (w 0x18f2320c31f0c31 0xcb42844643800e 0x2e405984ca8c8b 0x54c0d1464785fa)) (q (w 0xd0c0d146498bfa 0x5cc0ce464b8342 0x193e0c381728c9b 0xab2328c58d0749) (w 0xadc284465380d2 0xfb4263465588ba 0xffc17643ed84b2 0x143432143ff8636))) (q (q (w 0x894110863c8c87 0x195e11082388c7b 0x196611282210c85 0x166e1d4859b0695) (w 0x21407a465b86b6 0x58c0a9408581e2 0x5260a4819c81e3 0x138c2d880590c7d)) (q (w 0x144c15c845c8c7f 0x9442e885148cbb 0x2ac10984fe8ba3 0xe04193835905fe) (w 0x101c1e2840f056a 0x140c14583190816 0x67c0d285d1055e 0x132a109c31f0146)))) (q (q (q (w 0x138a2e8c08b0c2e 0x10c02084950426 0x11ec05384cb0c6e 0x40c04580d50606) (w 0x100431585148117 0x28c0458327081e 0x83c321408b8a22 0x89c11e80a78416)) (q (w 0xa441be420b8476 0x10941fb82b3053a 0x68a109c5850866 0x23c17d42b38286) (w 0x6b4115408f85ee 0x189417d42f7826e 0x197e046812e8c4b 0x19240a9813702e5))) (q (q (w 0x192402086618c96 0x183c14a82ac8c93 0x198e1038124852b 0x824332c2330249) (w 0x68c020864a8ccf 0x16062c082ac8cd3 0x996132860b0c1e 0xbe4335c27704d1)) (q (w 0x534325466d85fa 0x19c60a781f28cdf 0x19ce096812b0345 0x99603480b904c9) (w 0x5c18a807d0cc5 0x7c412582970196 0xa94330828f0686 0x32c332429784c2))))) (q (q (q (q (w 0x19860db81248687 0x1140a982630c1d 0x1a40d0819f02be 0x19961ad855a8cc7) (w 0x7d40f981ff02c1 0x19de0b081f08ceb 0x165233cc5e90ae1 0x160613186010b02)) (q (w 0x9061208335079d 0xcd6140827905f5 0xbf417c801d0cd5 0x19ee18a82f8803b) (w 0x16b612285ad0be9 0x7cc0f780b70cbd 0xb06160826a8beb 0xf3a13cc27904d5))) (q (q (w 0x1182024c0470092 0xad42fb467d856a 0x9f413f83b08bef 0x19fe30e83188763) (w 0x6a40034681863e 0x6a41f44683835e 0x4ac0ce4685835e 0x1a1e0058007025a)) (q (w 0xff2344c3010c31 0xff60cf819d0076 0x82a345c2d30c31 0x82e10284a90236) (w 0x81405381a909c5 0x3434340a78416 0x1c00583c8840b 0x82e25c800d0972)))) (q (q (q (w 0x1332343c0a70955 0x1484003800b001a 0x1a3e03184cc8d1b 0x1a02348c28b0a39) (w 0x1a3a349c28b056e 0x1a56083868f80ba 0x40408280930d1d 0xbf433584188d2f)) (q (w 0x1a6606d86928cd7 0x46424b845f0a3e 0x54234dc1090226 0x4142fc869d80d2) (w 0x1a7600d869c8bf3 0x139234fc3010a35 0x1732350c4ff029e 0x99a2e6c2b70516))) (q (q (w 0x57c0ce46a388b2 0x1a52353c1650d4b 0x16aa334c68f0cd2 0x1a8e29186958d46) (w 0x18bc15180d507c1 0xa8e34d828b05a6 0x102a1f0c2d30d11 0xf4c12885a18b42)) (q (w 0xf8428d841905f6 0x35424b851f063e 0x41c08481130196 0x14941978687020a) (w 0x96415140cb814e 0x1a6c34b866b0a36 0x144034868f0a32 0x53c0a685230196)))))) (q (q (q (q (q (w 0x1a1c05485250286 0x29c27282090a56 0x1a434d85188197 0x24048864b0202) (w 0x1394065866903ea 0x1a1c05485290a3a 0x29c27f80a70a4a 0x32e1bc82f6814f)) (q (w 0x66a104c063020d 0x14fa151c16502be 0x6821e9c2b70576 0x6640ba43e180c6) (w 0x2ec2e3809103ea 0xa5c21b86068c5f 0x57c103822b062a 0x53c1348195020a))) (q (q (w 0x4f413b80bb03ea 0x2ec0828125030e 0x85c15f8308852f 0x61414b811d00fa) (w 0x5c0af813b027a 0x53c1348195020a 0x5cc13b80bb03ea 0xbf417c80dd02ea)) (q (w 0x171c048862f0126 0xd0a0bac0bb014e 0x149a14bc2f90372 0x80429582970cb6) (w 0x3740fb85230d1a 0xbe417f815f0286 0x53c04982fd04a2 0x414119809103ea)))) (q (q (q (w 0x6ac09242978176 0x29c0cf8233052e 0x4140ba85c701ba 0x19f419641758176) (w 0x1a4c27b42978182 0x13b424984e908b6 0x474184c4ef057f 0x5d430886a10c4e)) (q (w 0x37406a81050212 0x2ec2e3809103ea 0x740a7806c82eb 0x189e2ca869c8687) (w 0xac415a838909f1 0xca420783ef0542 0x13b424984e9063e 0x43423c462f80a2))) (q (q (w 0x6ec31786698926 0xbfc18a824d001a 0x81c0ff814509de 0x94417c827701ba) (w 0x740a78343014e 0x7d40ba815f0c4e 0x171c04982fd0122 0x189c00e86a10176)) (q (w 0x24c0fa815f02ea 0x51605d85c70122 0x5d605d86a10c21 0xbfc126c6410a3d) (w 0x147424b82cb0212 0x14ac100868c8c4f 0x190403e83070356 0x9a413a851f024a))))) (q (q (q (q (w 0x147431382fb002e 0x354053847d092e 0x414084803501be 0xb2c0af81450076) (w 0x7a40ba814f0cda 0x18d41fe40178176 0x29c0ba80170c2e 0x41406f80410012)) (q (w 0x7a405d81450076 0xd61ad85f6802f 0x128c24f84a10932 0x156401a855682eb) (w 0x5d4320855b0a6a 0x13bc30082be806b 0x47408480d50c22 0x150a15fc0bb020a))) (q (q (w 0xd2c195835b056a 0x102c2038423081e 0xc1c2394317862e 0xc7c18b440b8946) (w 0x1040cf82be862f 0x8cc0f480df0086 0x51401d8105002e 0x181c33640178176)) (q (w 0x137215fc0bb029e 0x2ec0a28009002e 0x51615c816a802f 0x173a239c33506cd) (w 0x18341a64535856e 0x173e08b85290a46 0x162c18f86650695 0x81c1c4840b0b12)))) (q (q (q (w 0x103c19585cf024a 0x13841f983ef088a 0x14405382b70a6a 0x94408081090b52) (w 0x2540fa814305f6 0x1382195c0bb05f2 0xd6c15c834b0842 0x81c1c485690aca)) (q (w 0x94419585610a3e 0x2540fa814305f6 0x14fa195c0bb05f2 0xe241e9854302d6) (w 0x11fc29d85bf040e 0x29c0fb832b0a32 0x2ec08081090b52 0x11b406d83168657))) (q (q (w 0x45c103838908aa 0x117c233846508d6 0x9a421f83350656 0x7d40a1814f032e) (w 0xbec165809504a2 0x164080810905f2 0x16a402e85c700d2 0x36c32043178176)) (q (w 0xcd616584650657 0x61c17382e50771 0xd0c13b819d062a 0x1154006833505fa) (w 0x7fc1018233045e 0x119c2348117040e 0x40408480a708be 0x1742e3806900b2)))))))) (q (q (q (q (q (q (q (w 0xc5c17f80bb0b52 0x61c1dc4335802e 0xc54006819d05ca 0x80c119822f00ca) (w 0x14d428c8539040e 0x25417e825104ee 0x29c0a781f503b2 0x120a032c2ff0212)) (q (w 0x16f42ac8557028a 0xd40ba80db0ab6 0x134006819306e2 0x45c0ff822f0712) (w 0xd608480a703ee 0x14ac0a285eb0a4d 0xd423e85190a46 0x11cc2c982450492))) (q (q (w 0x42405381f7062a 0xb5c16582ff0202 0x7404a81f502be 0x93a01ac0bb0b52) (w 0x494290868d0096 0xd41038201061a 0x7d40af8199032e 0x7416b80950112)) (q (w 0x40402880a700ca 0x17403480590176 0xae42f740358b52 0xe240c9856506e2) (w 0x7d41228199009a 0xb5c04a83150b26 0x29c0fb801d08e6 0x81c2b4853705fe)))) (q (q (q (w 0x80c2af81ff001a 0x92c1618386803b 0x9dc1a9831506ca 0x2540c382fd0262) (w 0x740a781f5033a 0x80c119822f001a 0x147c08b820703fe 0xc5c19a80350abe)) (q (w 0x1a402c8101014e 0x5c2d4805d0b8e 0x5cc0a4401d8176 0x76410b813702ca) (w 0xcaa01ac14f03ea 0x124c23c84ef060e 0x14d2025c4fd09da 0x2540b0404d860e))) (q (q (w 0x13bc026854a80cb 0x1b427e847908b6 0x944032861104c6 0x14405d82f905f6) (w 0x1b6165804a809b 0x1b417e40898b2a 0x144274853504a2 0x1b6277845b014e)) (q (w 0x13e40a2c2bb02d5 0x25417e82a70712 0x224308847309ea 0x116c277806d00be) (w 0x29c0fb84fd08f2 0xbfc10182070176 0x7fc119811d009a 0x742728117040e))))) (q (q (q (q (w 0x5c2d481010212 0x7d200bc0bb014e 0x139410b814d03b2 0xf84272401d814e) (w 0x136101816502be 0x13e402fc1110289 0x11e422d84f509de 0x1433a406d89fa)) (q (w 0x2ec00b804d003a 0x42408b804a8113 0x6c30281050596 0x29c00e8089029a) (w 0x12e00b804d0176 0x81c272814d09b9 0x2ec00b80050096 0x12e03185b2802f))) (q (q (w 0x13fc08282330341 0x132c05c80170096 0x190c0d4819b02e2 0x13fc10682110096) (w 0x24325404d802e 0x51609883528113 0x140c28485cd08b9 0xc7c24a41498a22)) (q (w 0x1a428381490a12 0x45c08e808900a2 0x6a40c1823b0212 0x674026801709fe) (w 0x83410886430352 0x14d2026c01709fe 0xbe417e82ff04a2 0x36c18f861e8113)))) (q (q (q (w 0x18fc04482cb0a0e 0x42408b84950a12 0x16c402880b309fe 0x42c04485088293) (w 0x40431c8093092a 0x1642d8845d0292 0x14059819f00a2 0x224025819e8113)) (q (w 0x190c0d480a708f6 0x5c27f820d0422 0x7c07281068113 0x1a64281401f825a) (w 0x54c2838581025b 0x142400f80050166 0x45c08e849508ba 0x60c288823b0212))) (q (q (w 0x6a404481710332 0x834108850d0c86 0xf8c026801709fe 0xa1c206841a803f) (w 0x142418386810b4a 0x54c30085030572 0x145c264850b0a02 0x117408585130146)) (q (w 0x6dc0da81a3092a 0x10c151819f0a0e 0x18dc265802f0082 0x40c05980b901aa) (w 0x11ec27f81f7020a 0x5c271801f014e 0x7ec0138048809b 0xe7c2c6807300ea)))))) (q (q (q (q (q (w 0xbfc15083f907e6 0xae432382f904a2 0x8ec0d281b70a26 0x140427f81cf03c2) (w 0x7c28b84c90a16 0x2042d8805d00a2 0x18e424a810b0126 0x18c2da80b30202)) (q (w 0x16422e80a708f6 0x12600b84e3009a 0x8540d781730d49 0x13fc026805d0092) (w 0x138c00f80a70be2 0x18c0cf4049802e 0x67c0a485b4809b 0x47422e8233009a))) (q (q (w 0x5c271804909fe 0xc331812c809b 0x17c428381730a22 0x142408b84950466) (w 0x42427f811d08ba 0x29c00f84e30092 0x3a00fc04d002e 0x3e031805900ba)) (q (w 0x19ea024c0b90411 0x136122824b05b2 0x1882044c3030a3d 0x2ce1d683af0502) (w 0x2e61628245058d 0x4b60d0803d02e5 0x5940af81370d4e 0xbb4071829c8293)))) (q (q (q (w 0x54e16984b081c7 0x129c25582230b95 0x11d20b8c4a903fe 0x82c248820f021a) (w 0x8ec0f085b7044e 0x197a0bac4ab047a 0x6840f981ef00ae 0x132c10381ee80af)) (q (w 0x64e097812b0d1a 0x190a066c0a70199 0x6660d781a90736 0x141400f83b5075d) (w 0xebc0cc82370952 0x14241818505003e 0x12a427184ff05fe 0x145c18385088333))) (q (q (w 0x8f20ccc47b0332 0x5c08281f3032e 0x81c1d9419b8176 0x83609585f48413) (w 0x1a0c105800b001a 0x8e411e81e70312 0x83e10385e9075e 0x8462af83010cf1)) (q (w 0x85618083050909 0x85424783030ad1 0x130c0cd8552842b 0x151c1838480845f) (w 0x12d418384748493 0x85411782490336 0x8be0cc82ff041e 0x8bc0d782030479))))) (q (q (q (q (w 0x22428d422f8332 0x2ec34b82f88113 0x8bc255847d0112 0x192117c19905fe) (w 0xe0c0cf406583be 0xf6a127c27f0666 0x9fe19782d3071e 0x11f2143c60f0a31)) (q (w 0xc1c28f40898112 0x7c403283af0a56 0x22405d801705f2 0x66417f84ab08fa) (w 0x39408b80e6802f 0x22604983fd0082 0x24e10a82490aa5 0x2440f880e7840e))) (q (q (w 0x67c17c804101ca 0xbfc08b80f901ee 0x81c26140898112 0x3bc25a8237060e) (w 0x226044847501c2 0xc1c261839b0c45 0x38623a820b096a 0x187431940ef85fe)) (q (w 0x128c2b4831f0576 0x10dc3038268853b 0xbe417d82d9048e 0x8542c5829d0492) (w 0x39419280430c46 0x7c40a7814d0122 0x3bc08b80f703e6 0x6dc0d7810905fe)))) (q (q (q (w 0x8bc04481a90466 0x1be03780170332 0x24419286230125 0xbfc07b81f105f2) (w 0x1bc16580e101cb 0x6a411981af05fe 0x5c0cc822f0112 0xc1c311847080df)) (q (w 0x39423381f100ca 0x6d4229845701ee 0xbfc044823300de 0x1be00b822f0332) (w 0x19617c806503e1 0x156c2a282070c46 0x3dc2aa83070606 0xbfc03784b30906))) (q (q (w 0x1be00b822f0332 0x171a044c01f01cd 0xbe40f8805d012a 0x12605d85a90092) (w 0x7cc0cb83b5046d 0x64a070c623020e 0xed411b81a90016 0x7bc0a3839b0bd2)) (q (w 0x38405880b7064a 0x22402480930c46 0xbfc0cc801700de 0x6a411382368093) (w 0xf601e819c80df 0x82c0a385e700ae 0x8c42db82270246 0x6bc0d4820a80af))))))) (q (q (q (q (q (q (w 0x81c1cd8057046e 0x12d418384c30c46 0x58202bc47505fe 0x2260f981ef011a) (w 0x24e04481470415 0x8bc00b804900ad 0x2ec03240178332 0x13f427583e30c46)) (q (w 0x11e427783070606 0x66400b84e5094e 0x59c1f8401785fe 0x8e411e818903ca) (w 0x46c05480cd01a2 0x29c17f84e509c6 0x21c02e812a8093 0x146a02bc0cd020a))) (q (q (w 0xecc2958301089e 0xac122828304f6 0xbfc0f98147029a 0x14aa032c0a90a42) (w 0xba420c83af0d3e 0x19406780a105c6 0x7c417f81190226 0x7c40a680570152)) (q (w 0x13fc28f80a903e6 0x1a1202bc0a705fe 0x77404384d30422 0x2a40cd80cd03e2) (w 0x8f40d481af05fe 0x2aa032c0a70236 0x7940f380cd075e 0xbfc03285090c86)))) (q (q (q (w 0x8f40d481af0472 0x12402b80a70236 0x8242614049802e 0xac25882830602) (w 0x33406980ad015e 0x6a40da820b03ca 0x29c11c823d035e 0x12c202bc2ff096a)) (q (w 0x824261830105f6 0xbfc25a828304f6 0x12ac2538057018e 0x19600b80490952) (w 0x7cc0a3814d0055 0x48405380c700ca 0x5c25584a700ae 0x12c2032c0490952))) (q (q (w 0x188c261830105f2 0x33c05082e305d2 0x82a043c2ff03e2 0x82a050c1e700de) (w 0x28411b81a90736 0x4e409b80928143 0xc0426186230142 0x19404380af0962)) (q (w 0xbfc25a8057023e 0x12ac2548017014e 0x82a00bc049094e 0x682024c2250442) (w 0x58c0d0403d807a 0x93c156405782d2 0xc2c330406584f2 0x160a043c07b0592))))) (q (q (q (q (w 0x19fa050c245051e 0x183c15682850562 0x168418d40ab80d2 0xbca056c28b065e) (w 0xcbc169834d0ba6 0x8fc12983c0818f 0x92c18940cd866e 0xe601c804e81a3)) (q (w 0xfa2027c33f0c41 0x4f406540d3801a 0x12e02584a88197 0x2ca072c1290481) (w 0x43c34c40b38bd2 0x33612c80cc81cf 0xbda00dc01b0685 0x1a414a40ef827a))) (q (q (w 0x1962fe80648227 0x47e00b81090c89 0x8f411c81af0c79 0x43c23d8495014e) (w 0x47c00b832d0222 0x16422e806309fe 0x10a2090c4a909c6 0x43422e8495036a)) (q (w 0x196431d410d8222 0x8e40da81af08ba 0x43423d80a7047a 0x103c08f8509065a) (w 0x43627184ff002e 0x29c08fc2230471 0x138c0d481af0c86 0x88c321412389fe)))) (q (q (q (w 0x13fc27181a9035e 0x41404585068253 0x78c28283b9063a 0xdc40948239003e) (w 0x48c23d81110b76 0x6bc22e85130c86 0x6940da81b70352 0x12a427184ff002e)) (q (w 0x4a621c86428117 0x784094815f0341 0x13fc045823d0476 0x524271408b89c6) (w 0x4dc1138642826f 0x13fc11e823b03c2 0xc40bf83ce826f 0x1cc013803182b6))) (q (q (w 0xe040e7811100ea 0x144c321847b06fe 0x6dc0d481af0246 0xe7c1e28137034a) (w 0x20422e841b082a 0x12c02c8121053e 0x142404580510b62 0x140427184a909fe)) (q (w 0x4341f7850b0992 0x1d401880728097 0x15412d82a08063 0x1424073851080ab) (w 0x47422e8117092a 0x1ce25484ff0096 0x14d4016805107bd 0x1ce03985068117)))))) (q (q (q (q (q (w 0x167a090c1e70409 0x3a4190832302fa 0x3a606b809701d6 0x6dc28b835b0a25) (w 0x50c1ac81a10766 0x41c1a6834705ea 0x9442878649065e 0xc6414282af0c02)) (q (w 0x141c288831f01b6 0x143400f82650a2a 0x14240868585080e 0x13fc0258117092a) (w 0x1cc28184a90b62 0x36c345407389c6 0x141c28a831f01d7 0x12542848109002e))) (q (q (w 0x12a427f804b022e 0x3aa025c0730a0a 0xdcc2cf4073802e 0x43615d850881d7) (w 0x6d40db845d0a26 0x6dc32e41238342 0x48c27f4137836a 0x12a091c04b09c6)) (q (w 0x47432a41498b82 0x61c02b86430c26 0x144c1c38389033e 0x138c27f81370292) (w 0x15e02582b10952 0x3c6011834f01e1 0x43608e810d08b9 0x8ec309815f0251)))) (q (q (q (w 0xe24289810d047a 0x138c15680f109fe 0x15c281804b0562 0x40a078c1230952) (w 0x144c08681050ba2 0xab401180f1036e 0x13fc09180570a06 0x12c15884e30952)) (q (w 0x8c31f85088047 0xfc2011c4a90096 0xe1c19f8191040a 0x7fc314404b8712) (w 0x8da02bc0230406 0xac41c38057076e 0x51c02e864c80af 0x88c11b40f18bce))) (q (q (w 0x48e102810d83fe 0x193a078c37901e2 0x1a4303819f008a 0xcfc07880568253) (w 0xac40118389070e 0x67401e864e80af 0x80c0ff8204826f 0x4dc0a382048293)) (q (w 0x12e41c3837902e2 0xac40118057094e 0xa0c08c801480af 0x5cc01b807d00fe) (w 0xadc22f8059033e 0x4dc1bc85190a3e 0xac41c383890252 0x5602b84e50956))))) (q (q (q (q (w 0x50201bc0b10c29 0xcc263834d083a 0x103c1f784010b0a 0xfb202bc3270b86) (w 0x14403485190516 0x14641fb83da80fb 0x9e41a48113084a 0x148c175852506b2)) (q (w 0x1419783850a3a 0x6840a185250012 0x5cc0c385290a46 0x540d0819f029e) (w 0x8c255800909ca 0x1f603e851c8233 0x139425581190a4a 0x4a62918529002e))) (q (q (w 0x16ac133813108b1 0x1a4094814f0283 0x1427282eb0232 0x19b208cc0230956) (w 0x2440a7810700d2 0x7c0f885f5012a 0x2405881190a36 0x13942558023000a)) (q (w 0x4a608384aa8233 0x14720afc02d0a3d 0xbc420183f507b6 0x5c12c81290146) (w 0x53c2918525002a 0x133402085a90a36 0x8c0cf81a1029a 0x12ac27281190d1e)))) (q (q (q (w 0x181c160860e82cf 0x5cc0b3851882e7 0x133402080450b52 0x6840cf814f029a) (w 0x12ac27281190d1e 0x39c2ab41198046 0x15cc2b0846b093e 0x5fe0ed81f082cf)) (q (w 0x61c21c84d90455 0x53c2f3819f027a 0x80c2ed413d8342 0x19b20c9c23d0476) (w 0x7c0f885c7012a 0x81c1d484fc8333 0x7fc1f8419b83ee 0x2440b041cf8406))) (q (q (w 0x8ec11281ce82c3 0x17fa0f0c117047a 0xde420983850b1a 0x73c33484fd065a) (w 0x5c0fb80a7040e 0x78e08c80150046 0x4620f2c2270231 0x58c04442118c62)) (q (w 0x78c1c282110272 0x8c08c81e109de 0x7840f18237076e 0x846011811909de) (w 0x85619f83410709 0x8442f3813d0246 0x8a091c1190046 0x382086c119021a))))))))) (q (q (q (q (q (q (q (q (w 0x3ec161819901a2 0x81c11e811b01f2 0xe14226814f06ce 0x12c0c18191033a) (w 0x17403180690046 0x434102812300b2 0x16aa025c119042a 0x11340778267029e)) (q (w 0x8dc00f820701e2 0x8c08682050096 0x18c0348119042a 0x3ec0f9404b8246) (w 0x51c070c23d01a3 0x48c011804b0406 0x78c070404b8232 0x8c08c81e10246))) (q (q (w 0xedc1c240e18096 0x78c11b83f102c6 0x78c11b81e50232 0x8dc07d817f0232) (w 0x13bc0f180e1047a 0x464011804b03c2 0x17941a6404b8246 0x4dc1f98143088a)) (q (w 0xd1412c822b0542 0x4f40288203002a 0x12c25384b90292 0xe1a070c0230232) (w 0x61c035823b00f2 0x53c0ce803d0306 0x12bc07084bb00d7 0x129c25c8149027a)))) (q (q (q (w 0x1e601181190096 0xe1c09882a706ad 0x3860a7819d030e 0x4f425880790196) (w 0x12c25384b90292 0x23a03cc0230232 0xa9c2ee82fd05c2 0x8ac2398389026e)) (q (w 0x23e25c806101c2 0x129c25c80cb0291 0x1ac01181190096 0x4f41018079011e) (w 0x12c25384b90292 0x12d2035c0230232 0xea422385b9065a 0x8ec1c2810906b2))) (q (q (w 0x1e60ce8183030e 0x5400b806b029a 0x12e40a481f70986 0x8c08c804b094e) (w 0x1ac0f5807880d7 0x8c00b81f70292 0x129c25c8119002a 0x3ba035c04b0986)) (q (w 0x1e60c88183061e 0x23e0a781470455 0x672065c01903e5 0x1e425c808f025a) (w 0x129c0358237026e 0x23e01181190096 0x23c0a381710409 0x8c035823700f2))))) (q (q (q (q (w 0x12c25384b90232 0x1e62f2834880d7 0x53c1c284bb06b2 0x24c04481910286) (w 0x103c2c28237094e 0x5c02584b5065a 0x81c11e8109002a 0x23e08c802300d6)) (q (w 0xd8c0a180790975 0x76c1d681ef06b2 0x103c2c2808f03ce 0x5400b84b5065a) (w 0x8f408482370096 0x464011806b040e 0x7bc0a7804e802b 0x79c0ed83ad0762))) (q (q (w 0x32c04683c88097 0x68401e81f303de 0x1ae0a780b2809f 0x23e03580d10341) (w 0x24e20785a50a3d 0x146c12c82a107de 0x29c00f852308fa 0x5c0fa81f1029e)) (q (w 0x8c34780b100a2 0x146402c845f0572 0x32e27284ab00d2 0x12ac03ec01700f9) (w 0x4c435180d189ca 0x7c0f4851b0a4a 0x4040318069011e 0x32c04880230162)))) (q (q (q (w 0x1a3c00a85270a52 0x1492070c4ab09ca 0x6c28d851d04fe 0x2c402e814f0a46) (w 0x146402c845f0572 0x32c04a802300d2 0x139434785270a52 0x344291401b8956)) (q (w 0x146c292813106a6 0x72c044801f0756 0x149c29480cb0046 0x12ac272868f002a) (w 0x96404540cb81c2 0xe5400d80ca81a3 0x58200dc01501c2 0x32e08381f103be))) (q (q (w 0xb426681090c05 0x8c00b80a30162 0x1492070c51b0956 0x35428e82d3015a) (w 0x9640a184ab020e 0x1394011814f0a46 0x100c304852481df 0x96407780a305e2)) (q (w 0x148c0a18529002e 0x8c00d81a1029e 0x1040cc40ef89ca 0x3bc28d80bb0b52) (w 0x53c0cf84ab0536 0x8c00d81a1029a 0x28413540ef89ca 0x7c400f81130143)))))) (q (q (q (q (q (w 0x41c02084cd0122 0x8c0a6814f0956 0x1142f940f189ca 0x3c405880bb099a) (w 0x67c25580ef0a32 0x6c0d0814d029e 0x48200dc4e50046 0x13c03585e70872)) (q (w 0x19e426c8015094e 0xe84011801b040e 0x10e4090808e81df 0xe8433c84d90bce) (w 0xeb2078c207047a 0x88c1da808902c6 0x5407780f10bb6 0x6c011820709b2))) (q (q (w 0xed40a580b281df 0x129c07d81f30bb6 0x23a078c023040e 0x81c11e84d9076a) (w 0x79c113820a811f 0x23c027806b028e 0x136411e80ef01e2 0x8c00a801b040e)) (q (w 0x13e18f80728037 0x13bc27d84eb09da 0xf4c23640738926 0x125a047c32d052e) (w 0x1042e340ef849a 0x7cc048814d07fa 0x4ba078c01f03e2 0x6840cf814d0082)))) (q (q (q (w 0x147a048c0910d1e 0x194c2fc82b10b4e 0xd2c12882590a32 0x110422385850b72) (w 0x7dc291835b0752 0x7c40a186a1028e 0x244295801703ea 0x5429380f10a36)) (q (w 0x8c25584e50036 0x9642ea84c68123 0x133402083fc81f3 0x8c04880b70162) (w 0xa1a048c4e50956 0xd6c2eb825104b2 0x50c0a780450a46 0x1a3c26681a1033e))) (q (q (w 0x2dc05d80b10a36 0x12ac01180170146 0x54293852b09ca 0x107c1a5410d8036) (w 0xad41ad8259065a 0x50c0a7851f0a46 0x3fc0d0851b0212 0x14ac01180170b52)) (q (w 0x146400d80150a4e 0x1394048810d0b92 0x29c01a40ff8956 0x3fc02e802303e6) (w 0x139400d84ab021a 0x964045851e8233 0x5c29181990a36 0x172428c82b90046))))) (q (q (q (q (w 0x12ac080810909ca 0x22c0a781188117 0x164031805d08be 0x1394048810d01fe) (w 0x5401184ab0a4e 0xd4c22c83648117 0x80c07fc1310123 0x6c00a81f3021b)) (q (w 0x7ba08cc0230116 0x46400c865f021a 0x5401181a1007a 0x90a086c08b0036) (w 0x12c41eb82ef059e 0x55413780b5024e 0x28c00c80c30792 0x12dc2568023002e))) (q (q (w 0x54c25940138026 0x71c04a839305fa 0x42400981f509ba 0xdbc1b682910476) (w 0x1614216843d0692 0x112422083bd0802 0xd6c22883a904a2 0x12ec26085e5097a)) (q (w 0x5c25f84c308ea 0x22c00d80150046 0x151a009c0a703ee 0xae4150809584b2) (w 0x42414b84670b7e 0x22c02880170476 0x111c1f785b9003e 0x5c1ad83a90882)))) (q (q (q (w 0x45c0b3411983ee 0x22c08c853b0476 0x103c2d285688233 0xae412c82a107de) (w 0x150c2bc855308e2 0x6c00b8119091e 0x46600f80a700a2 0x8ec2b281090a69)) (q (w 0x14fc2a7857504b2 0x1a400f811908da 0x5c0c1801300b2 0xf4086808b002a) (w 0x6740b781a100a2 0x11a402f855e8027 0x15b42b5857100b2 0x4c0a4820b090e))) (q (q (w 0x7dc053820303fe 0x22c00d80150046 0x8d2009c1a1021a 0x2340ed83c901f6) (w 0x7cc0f780890032 0x68404580230026 0x3442a74013807a 0x8c00b80f70176)) (q (w 0x12d200cc2b70212 0x5d4196403d856a 0x5c01e84b5011b 0x5425f84470b72) (w 0x12d400b808c81a3 0xd6c1d484470b72 0x53c25d8015097e 0x130c00b80230026))))))) (q (q (q (q (q (q (w 0x61403f408d8036 0x169422b805b033e 0x12bc04682b1096a 0x7fc23a820b01a2) (w 0x16e40a3808b014e 0xd6c00b83a9088e 0x5425f801b0986 0x8c009814f0976)) (q (w 0x22c30d808b047a 0x34601b800c811b 0x11da07bc23d0115 0xf341e583d100be) (w 0x404082803b001e 0x41401d84d6801f 0x134a007c00f0202 0x89c102403b844e))) (q (q (w 0xd2c01d82590a72 0x8ec1ad84090b0a 0x89c0a4856d0ae2 0x7c2fc8143002e) (w 0x6c0a3814f03fe 0x8c07b81eb002a 0x22c11d8013011a 0xec0b3853a8077)) (q (w 0x3c08080dd0bf2 0x5340a781f7014e 0x16400a801b028e 0x4c07b81eb020a) (w 0x15a201dc08d0046 0x17e2bd8543056a 0x16403f818f0475 0x159415b846d00ff)))) (q (q (q (w 0xac42b6853f001a 0x25604a853681ef 0x14e4230807f0019 0x166c04a82b50576) (w 0x5c00780f706b6 0x7dc158814d0286 0x17e402f801f03fe 0x8f40f5814f028e)) (q (w 0x23401d80230026 0x17e00a801b0116 0x3dc29d82b50ac1 0x17e4053800f00be) (w 0x8f40fb81ff03d6 0x6c00a808d0076 0x53c0a681470116 0x1552007c0230026))) (q (q (w 0x172407885470c5a 0x109405884050ace 0x944022834b0256 0x16fc3298607033e) (w 0x158423382b90a6e 0x50c00d80170b0e 0x8c009814f029a 0xac4007808b023a)) (q (w 0xca418f84648077 0x9441a584250b72 0x118422a835b0ca6 0x167415a82bb08e2) (w 0x6c00a80170076 0x8c009814f0286 0x22c08e81170212 0x28201dc2b1001e))))) (q (q (q (q (w 0x17e05885c901e2 0x181c0cf8045079a 0x11b41e980690ca6 0x54158803b0aca) (w 0x8c009814f029a 0xee007808b023a 0x1a0405582850895 0x3540788559063e)) (q (w 0x1fe05880690b92 0xafc2a7825900ad 0xc7c34082cb050a 0x5c07380db0c82) (w 0x14bc26d814d0286 0x15e011814f0aea 0x1fc05c853f0ab2 0x4c0a7814d0102))) (q (q (w 0x11b408b84a10046 0x540458565023a 0x1fe01d800f0212 0xa1416a82bf0a9d) (w 0x190434080570596 0x2e429f855901b6 0x8c084814d002e 0x9aa02bc46d0aca)) (q (w 0x10415785830b52 0x15c0cf808d808a 0x128403f83cd00ba 0x4c0a7814d002a) (w 0x22c08e81170046 0x4aa03fc03b001e 0x1a40cf808d00be 0x8c009814d029e)))) (q (q (q (w 0x1a40cf808d0226 0x8c009814f029a 0x2c4004819880bf 0xbb416783ea812b) (w 0x101413985670066 0x109410980bd07ee 0x9642cd834b0bae 0x158424285370a8e)) (q (w 0x161c26a852d0aba 0xce04080170ad2 0x100417685e30bbd 0x286196840f0b0a) (w 0x2e62bb804f0aad 0xd242a0832f0a79 0x28405c835b04b2 0x5c196840f0b0a))) (q (q (w 0x15f4263855a8143 0x100405085790a86 0x254019832d081e 0x46c03f805f029a) (w 0x50c011814f0116 0x42400b801b0026 0xce2050c03b001e 0x10c4197829f0512)) (q (w 0x3941e1855100a6 0xe041be81f902f6 0xd6c0b5825d0692 0x14cc2a9846303f6) (w 0x13442a484810a9a 0x16141e2858d0142 0x103c20a841307de 0x20404a8033065a)))))) (q (q (q (q (q (w 0x5340a1801b002e 0x4240118013029e 0x3c045811d0236 0xce02f807f0076) (w 0x8b41f5829301d1 0x16bc2a8802f072e 0x189433640538676 0x2060a7814d0176)) (q (w 0x14cc12a825d00a5 0xf740d381fd0102 0x4cc1e1836907b2 0x9440bd815703aa) (w 0x15fc1c0837d0752 0xf142c685e306ee 0xcec1df83ef0b0a 0x106c20784150826))) (q (q (w 0x50c00b832d0886 0x14e1ad8023029a 0x204134824705b1 0x151c05d866d0143) (w 0x16a205ec14f029a 0x153402e80bb01e2 0x4c0a7814d0796 0xa742ad40e58046)) (q (w 0x11c405d866d0596 0x2f407280530aa6 0x4c0a7814d0036 0x47408b81090046) (w 0x1fc01d800f0116 0x156a029c03300be 0x2f62b4857d009e 0xbc11680a505dd)))) (q (q (q (w 0x150426781330716 0x5ec0ab81d508fe 0x15fc12c825f0676 0xe041be83a906ee) (w 0xd6c2f185970692 0xf1420785850802 0x2e4209858d082a 0x5340a18017065a)) (q (w 0x155205cc023029e 0x158429b856701f2 0x14c05e80b90b0e 0x6c0a78143002e) (w 0x8c009811b0212 0x22c02f807f0076 0x2fa019c033001e 0x25c07480a500e2))) (q (q (w 0x7540bd8133045a 0x110c1c0837d0752 0xf1420d83bf077a 0x104c2c681fb082a) (w 0x202029c017065a 0x94412c849b012a 0xcb420785850bc6 0x128c24f8499093a)) (q (w 0xec03f805f0066 0x22c00d8017022e 0x4c0a7814d0286 0xce00781090046) (w 0x1bc11b82230415 0x16341d4803b83ee 0x51c00b832d0826 0x6c261835b0212))))) (q (q (q (q (w 0x8c009814f0976 0x5425f800f007a 0x12bc25a808b0066 0x16c156403d8066) (w 0xcb406082b108ae 0x166c22382510b72 0xd6c08480170752 0x50c04584b50076)) (q (w 0x6c261800f028e 0x8c009814f0976 0xf400a8033097e 0x129c0f08072801f) (w 0x8c04581930212 0x28c0614013801e 0x52c0b681f3004a 0x64c08482370bb6))) (q (q (w 0x9400f8012804b 0xd6420d83bd09ea 0x1694209858d0752 0x46c23c811d08b6) (w 0x13bc00a84f9094e 0x64c00b801b09fa 0x5ac011808b001e 0x13bc23c845b0576)) (q (w 0x64c084811b023a 0x13e4253808b0046 0x6c00784fd002a 0x97c12b80528027) (w 0x28c1fd802d005e 0x139c27884c5002e 0x11e40f084930212 0x47422d82bb0236)))) (q (q (q (w 0x22c0c984ef094e 0x6c27e835b0046 0x9600a800f09f2 0xdac02980d90431) (w 0x178c1a4825f04ae 0x7cc0f88143038e 0x139c27884c5004a 0x86c0f084930212)) (q (w 0xf1c00981f7046e 0xdf420785850836 0xaec00d84fd06b6 0x116c2d28415078a) (w 0x46c23c8017023a 0x13bc00a84f9094e 0x3c011808b0326 0xd2419784fa804b))) (q (q (w 0x13ac05d81f30286 0x161400981f7004a 0x47422d85a5081e 0x129c08d8479002e) (w 0x8c045819309de 0x13e400d84fd06b6 0x13dc27a8015001e 0x88c01180890296)) (q (w 0x4c0fb82370bb6 0x13ea007c00f0116 0x26c16f84ed05a2 0x11e427b837307d6) (w 0xf0c08b811b0926 0x86c0be81d10472 0x13c426284a7002e 0x4e27281f709ce)))))))) (q (q (q (q (q (q (w 0x7e400ac09b0b3d 0x46c249847901da 0x13c42628109022e 0x74c00a401b89ce) (w 0x43c05480ed08f2 0x6fc0ae845b03e6 0x8e411485db0926 0x139c27884c50036)) (q (w 0x7e4018401583ee 0xa7c06b845b00aa 0x13ac2a584790cd2 0x2a40288493037e) (w 0x8a42ed83e707f6 0x8c11c81010206 0x1314253800f034a 0x13940fb84e709e2))) (q (q (w 0x36c276401b81aa 0x129c00d81170926 0xdcc1ba801509ca 0xe7c01184e5094e) (w 0xe8c009841b077e 0xf141bf835f06ba 0xfbc00781a5082a 0x5c1938411081e)) (q (w 0x6e08b8416802b 0x86200ac01509ed 0xe341e1821f02f2 0xa441f584fb0732) (w 0x1314319831905ba 0x13b406d84e709e2 0x101c20d83c70926 0x104c2c683a7081e)))) (q (q (q (w 0xc9c20a83c506fe 0x9600781a5002e 0x13dc1cb839901d5 0x6c0e7817709f6) (w 0xd7400a83a7004a 0x1394253802306be 0x163427384f1098a 0x10541e2837f0826)) (q (w 0x3c0d28017064e 0x87404c81d6802b 0xcc41b040258392 0x11c00883ba8063) (w 0x1d404d80970526 0x56c06280c300ee 0x2fa012c0250062 0x401380750022))) (q (q (w 0xe44076808301b2 0xc421381c903a6 0x940ac801306c2 0x13c426281a5002e) (w 0x13ec1ca834509ce 0x4240bb801b0926 0x3c1f881bb08b6 0x176c11c811b08f2)) (q (w 0x13cc1d680890296 0x13f41f1802306b2 0x32a000c4e5094e 0xc4c03a80bb00a2) (w 0x116c000826d04e2 0x8e40dd81090236 0x2240a585db07e2 0x8241d682e709e6))))) (q (q (q (q (w 0xdfc00a84fd07c6 0xef41df843d078a 0x105420885b9073e 0x5c193841b081e) (w 0x1394253800f034a 0x8e2000c3590046 0x6ec008c5db039e 0x116c009c11d037e)) (q (w 0x57404440158576 0xdec0e781c50272 0x96011800f09ca 0x21405382e9013d) (w 0x124c08b801b01ea 0xc741dc84ed063e 0x4ec0c4818b031a 0x540008013004a))) (q (q (w 0x1394253800f0046 0x44011400189de 0x427c81bd0382 0xc22008c00f09ca) (w 0x13b403980db06a2 0x3c0e183590262 0x124c084800109f2 0x13942538011022e)) (q (w 0x4608b86568003 0x69401180150701 0x427284a7001e 0x8c00b819a804b) (w 0x4c2e2402789ca 0x9421d85b9065a 0x8c00b84f9002a 0x5627284a7001e)))) (q (q (q (w 0xc22018c31f09d9 0x36c30c80bb0552 0x43c00b84ed00e6 0x5401881c308b6) (w 0x1394011849309de 0x9a00ac00f094e 0x9400d84350b1a 0x427284a709de)) (q (w 0xfc2000c4f9002a 0x6f40e081cf0022 0x3c01180150002 0x7b2000c4e5094e) (w 0x5440f940158396 0xb2c03980bb0c16 0xc7c06d86190612 0x43c000801709da))) (q (q (w 0xfc4008849309de 0x8c0de81cf0382 0x129c00781c308b6 0x81c036402589ca) (w 0x139401181f7014e 0x2dc33b40278002 0x2240ae8151000a 0xd641ad84fd09e6)) (q (w 0x30420a83c50702 0x9c00d8493021e 0x13bc009845b0576 0x3c0d28023002e) (w 0x427a84e5094e 0x832000c02509f2 0x40c0828043016e 0x17d40a6812a8027)))))) (q (q (q (w 0x9618f85988037 0x125c28e802781b6 0xdc0098109022a 0x12ac02c8023002e) (w 0x40d881ab0d1a 0x68a018c285001e 0x1142e4803383d6 0x7201dc6070c2e)) (q (w 0x762558023016e 0xd40a1865b0a45 0x7426680b103ea 0x12ac0008023002e) (w 0xec29580a703ee 0x164011820103b2 0x3c0d881ab0d1a 0x12ac000865304a2))) (q (q (w 0x2c405b8672806b 0x181c01a8030807b 0x4255845f0a32 0x115401384648063) (w 0x3440098109022e 0x6bc0d48023002e 0x115c230806908d2 0xa14000800f036a)) (q (w 0xec01e8104806b 0x1a430380350466 0xc40da845708c2 0x3c01182bb056a) (w 0x18c2b10002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,176),(8,869295895300268189),(9,61359774571508259141861518),(10,6789226077373867409555),(11,89),(12,4868176969629423545047417430335505),(13,6789226074074862731402),(14,1116998273120665735),(15,14429921439),(16,936862532081139847),(17,182),(18,29319808829433623911571482),(19,3579078226249221668893),(20,3122240455364105195389349438561857214248787978),(22,29319698144468883111936022),(24,7584096337),(25,6826119562223020073102),(27,828762948898119827),(28,111611974123661),(30,6752296548333794738314),(31,114363102494918),(36,869298643206914205),(37,616566682824886558957763993775),(38,9150553447189965881490),(39,4243188036150669606941),(43,39881018483255320774641295172494295069),(50,576949579437753854169768378502),(53,75264635363083714307678375),(60,1612375534997397542),(62,475421871456902859003108581463),(67,37887399695131485584201279670016286876),(70,569514986734718517448069439622),(71,106394327491063442544721952),(72,9150666051479267508390),(73,15200981869993438421009),(80,38219666119354079465562783784392343686),(83,1515673),(85,4198949065107823898001154597191706),(86,2332742054721546701969483549163546),(89,9187577558973266985127),(99,284758551601751309140934049814),(102,297137346941367964621597106216),(104,68915560944106289157628051),(105,1026919683100868776),(112,4340911075843693401570751418073158),(113,26599578134329822517215302),(119,58034195135529147871526938),(121,69823878667341090608521391),(127,1117024664486740134),(143,106115221594272),(148,105563452260494),(152,227),(154,99515601338502),(160,1040449175492542598),(162,15571148966),(175,58031686360316326011207702),(179,1035913685866692687),(185,596756620066319953411897024646),(204,569517405434962017293123534982),(230,64685206127272410331078795),(260,1121523865061171383),(261,98967590600862),(263,75263602133745853793632416),(295,70428415436174596618125454),(332,8412710711340798976150),(334,614065412020241121369246662673),(345,96218677100583),(351,4361238062473204929685562686955654),(409,1080992019110232232),(426,1044962120432017583),(478,3547417),(482,3481969),(484,86871217619078),(485,1035908187906162790),(486,1080944184179867760),(488,1116972981198831736),(490,1860035030454681622),(498,3023201),(511,27506309415048039130251290),(512,3383639),(529,3481959),(533,534854176828931903333271257224),(535,3481963),(539,131955691233424),(556,127008761258150),(594,828762947153215635),(614,105562915291270),(617,963869287847886934),(622,100616455241874),(633,136904768413877),(689,63228831621216),(705,113813011112078),(706,3383655),(707,1117019159009239136),(710,3449209),(711,36574175475925936020848688),(712,36574286196931021798768688),(713,1117012018828288152),(721,614090803520939380733129392166),(722,12987016787981636935697),(724,968374535870169230),(726,118211393167510),(732,3514721),(733,34156139337730741036646417),(735,87420771762254),(737,29319845722928921377816598),(740,932341340804694166),(747,31435871735624143372337174),(748,1040432130981970062),(751,126450683011155),(752,105559223885907),(756,16711983288),(758,8855414550312466382990),(761,8486466158039661658246),(762,828762947891486858),(765,869292046606909552),(766,96218677321870),(771,936862535503962271),(775,932356186829086879),(779,114363102093451),(785,1121530462130938039),(789,12618090910408166268950),(790,12618090910408166268998),(800,29319808829438021958082586),(805,96218408665226),(808,1896081971361939544),(809,936862535235526815),(819,75262458390573988053221520),(822,8486470663288824971398),(823,824254948606820487),(824,1040432681274695830),(825,788210208669253766),(827,828762948830937234),(832,29319808793404826892607514),(833,8412584591307564245127),(838,105565197271208),(839,864787346394071183),(840,105560297562187),(842,8523413693231168536710),(849,68312204942537183554748518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s390224,get4 s390224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s390224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x8cc01ac0d10035 0x16fc2af803d020a 0xae428f81a9035e 0x4007802308ce) (w 0x6d428f403b8062 0xc4000800f0076 0x11e018851e8077 0x161a028c1e70759)) (q (w 0x50c13b85d70412 0x151c0e680650ac2 0x16a42ec81a30146 0x185c12880450b92) (w 0xae429b86530c0e 0x17402381b508ce 0x8c00b803b0006 0xc41588001001e))) (q (q (w 0x11e0ff81ec8077 0xf22029c2d307fd 0x8202ac06700c2 0xec25a402180ce) (w 0xacc2d140318062 0xf241998209008a 0x2d4130826305ea 0xc41bd81a50046)) (q (w 0x400784ab035e 0x72c0f7403b84a2 0x82c0ff819700aa 0x3c00081af0352) (w 0x3d202cc4ab0046 0x124423a8049013a 0x4240878111063a 0xec258802d0b86)))) (q (q (q (w 0xab415582510072 0x28c01084b500b2 0x6d422b8031002e 0x12ac0d781a90416) (w 0x168a010c001001e 0x7c40a181df0166 0xc41bd81a503e6 0x6a410581ff0ce2)) (q (w 0x4255800f035e 0x8415682510046 0x65c00a80548073 0x82c0ff80210072) (w 0x3c00081af0352 0x130a00ac4ab0046 0x13ca010c35b09e6 0x12411c403986b2))) (q (q (w 0xcb418f81090922 0x82c0ff8017064e 0x3c00081af0352 0x12ea01dc4ab0046) (w 0x126128825906aa 0xd64024862d0981 0x105420083c50702 0x8c00b803b081e)) (q (w 0xc4000800f034a 0x8425d40498966 0xf141c0835906aa 0x2bc23a85a5082a) (w 0x115c01881a5002e 0x6bc0d4820b036a 0x8c255800f0002 0xd6c1d684c28043))))) (q (q (q (q (w 0x161403c405586b2 0x15402cc3810866 0x7cc25d81df0286 0xc40d2867103e2) (w 0x6bc0d4820b03fe 0x8c255800f0002 0x12ec0a7814480ab 0xd6410484c306b6)) (q (w 0x169420a83c50702 0x2bc010847505ea 0x5c02484b100aa 0x6d422b8031034a) (w 0x12ac011800f0002 0x5600a84af096a 0xbbc1a4838b0749 0x10d420085850b1a))) (q (q (w 0x841c084b10866 0x168c25d825106b6 0x8c00b8143029e 0xdec000800f034a) (w 0x12605184c30062 0x12d4018803b0965 0xd6c07f84ba8077 0xec20a83c50702)) (q (w 0x130c01881a50092 0x3c25584b5035e 0x126260800106f6 0x12ec0a1835b00b1) (w 0x694024867103e6 0x6a410581ff0062 0x12ac2618023035e 0x82024c001001e)))) (q (q (q (w 0x32425a831305ea 0x93c1ce820904fa 0x65c0a7819500d6 0x12c11c81f103de) (w 0x7fc1bd8049002a 0x40d781a90416 0x562558023001e 0xd641c083e50075)) (q (w 0x12400a81df075a 0x82c0ff8031034a 0x3c00081af0352 0x10d200ac4ab0046) (w 0xd6c2be40218ca2 0xcb428f403b8aee 0x3433940498212 0x6a40d786830016))) (q (q (w 0x69400b85908097 0xe0202ac031001e 0x3c0d280170042 0x341e540218062) (w 0x6bc0d486830016 0x69400b858e80b3 0x16202dc031001e 0x1662b5852303fe)) (q (w 0xf4202fc1ff0019 0x15c4003800b001a 0x5940d481ff040e 0x53405b84dc800f) (w 0x540008023099a 0x8c019810680c3 0x2b2019c0150002 0x1494169851904b2)))))) (q (q (q (q (q (w 0x354021851d0be6 0x16403080030066 0x50c00f851b0bb2 0x5434781810346) (w 0x80434685290002 0xce00781650046 0x149400a807d0001 0x1a428d81310d46)) (q (w 0x7c29480150002 0xcc004864b000a 0x199a002c0150002 0x65c083810501ba) (w 0x6ac01980b1000a 0x1c29582010d1a 0x4007802302ca 0x2c42524005802a))) (q (q (w 0x6c01e85c9000f 0xc44215403380d2 0x1ec09284370056 0x16b4082861701be) (w 0x17f405d81f10b52 0xcc0348003011a 0xdec2f683b280c3 0x1ec00a800100d2)) (q (w 0x57a033c2a5001e 0x28c033803f04a2 0x4c14681070212 0x146c2f980650086) (w 0xc004808d00c2 0x5c28c80690066 0xdec000800f0046 0x38a009c0150062)))) (q (q (q (w 0xc400b82590bc2 0xb2c077403f8516 0x19b406a810901be 0x5342d481050332) (w 0x5c05d81f3032e 0x54000800f0046 0x146c01f852480c3 0x4c1a2829b00c2)) (q (w 0x502009c51d068a 0x4011814f0536 0x944070851e807f 0x11401f8519055e) (w 0x2dc05d805d0bb2 0x148c0a786710bea 0xc400080230026 0x4e002852b002a))) (q (q (w 0xd201fc5710069 0x54011803f0bd2 0x4c0d781a9000a 0xc4a01ac00f0002) (w 0x2a410483ad05ce 0x18ac2a3403f8176 0xcb4030c5670aaa 0x10042dc80658212)) (q (w 0x3cc219843b0472 0xfc1ac83330702 0x28c01881a5002e 0x6bc2f480150176) (w 0xdec0098005001e 0xe0201fc0230002 0x105401cc3c50072 0xc40d28017065a))))) (q (q (q (q (w 0xd42f4800b0046 0x40d48005035e 0x19e0098109001e 0x19c03080390805) (w 0x28c01881a5002e 0x17a400580230176 0x40d780350352 0x540098005001e)) (q (w 0x8e414080508073 0x2c01f8039041e 0x6a400280230bd2 0x3c0008013035e) (w 0x1408f4039806a 0x6a401c85710016 0x400981af006a 0x564066403f801e))) (q (q (w 0x2ac01483810a86 0x94414883bd078a 0xc7c340841b082a 0x169401685bb01b6) (w 0xa742b484a3059a 0x154c01f8109022e 0x15bc238855b091e 0x2ec01c84df0a62)) (q (w 0x8c00b80a30152 0x6d400a8031034a 0xbc000800f0026 0x10dc2c94029806a) (w 0x154c14282bf05f2 0xb2c16980db0d02 0x45c08d829d0946 0xc018837b0212)))) (q (q (q (w 0x156c0da847103e6 0xd42be80150ad2 0xa400780010026 0x17408280050046) (w 0xa400a8001006a 0x1ac0ef800a805b 0x7cc0f8802d0bd2 0x6a40d780350052)) (q (w 0x3c01180050026 0xd22002c37b0002 0xe0421985850ac6 0x6942b385870ac2) (w 0x141d08031001e 0xee414c82be8027 0x13c320854d0596 0xec1b8849f0aae))) (q (q (w 0xf141c0837f06b6 0x10c009832d082a 0x8e4084810701aa 0x7c40a181df03b6) (w 0x7fc008867103e6 0x6940118017027e 0x141d08031001e 0x54000805d0006)) (q (w 0x2433b80228027 0x8cc08240138026 0x400a805d0026 0xcf40694013801e) (w 0x1640a781f506a6 0x7dc02d835906b6 0x6bc0d480050046 0x41a014c00f0002))))))) (q (q (q (q (q (q (w 0x7cc00d8197000e 0x400a80230052 0xdc00d4007801e 0x4c003802983fe) (w 0x1e00080150046 0x10ec2dc80490209 0x148c0cb835b0702 0x8c00b867103e6)) (q (w 0xc4000800f034a 0x4e0028007002a 0xd6c0fa814f0a45 0x59410b805b03b2) (w 0x1c00981f7014e 0xe84000800f0046 0x10040494007800a 0x117c1aa825105e2))) (q (q (w 0x5c07f81b102d2 0x11f4051837b001e 0xe8405d851b0152 0x8c00a8007000a) (w 0xf5421940138002 0xd6c28c838104b2 0x68c0098523011a 0xc400781a5002e)) (q (w 0x434780050146 0x146c05880b7099a 0x5401180070176 0xd241c585288027) (w 0x10cc200858505de 0x148c02a835b0702 0x146c0098143029e 0x400781a5002e)))) (q (q (q (w 0x2ec05180050062 0x4e00a8023000e 0x123423785a50acd 0x5405483490716) (w 0x3c0a18013036a 0x16e42c280230002 0x10cc20082ef0876 0x8400b80070146)) (q (w 0x16942b04021800a 0x2a4010846b0912 0x53c00981b5002a 0x16e40118001001e) (w 0x8600b80070876 0x1224016c5a50b0d 0x16e4010835b08d6 0x141d080170876))) (q (q (w 0x4c0da80150152 0x1c000800f029e 0xd6c2ef40218046 0x1004207802c805f) (w 0x11ac244802f05de 0x5c010838106b6 0x141d08031034a 0x6d400a80a90146)) (q (w 0x4007814f0026 0x151a010c0070046 0xe0421d85b90b4a 0x118c240854d06b6) (w 0x69400b814f0042 0x2ec05480050062 0x6d400a8023000e 0x8600780010026))))) (q (q (q (q (w 0x5c0ed80650471 0x5400380bb0146 0x16e421984010026 0x3c0d283810876) (w 0x16c0fb81ef0062 0xb60108023000a 0x9640d1808d0a71 0x6c2b582f100ba)) (q (w 0x5c01680d309a6 0x2ec05b80b10146 0x6bc0d48015000e 0x10cc20080010026) (w 0xc400781a50702 0x1402d81f703de 0xdec07f80210046 0x400981af0742))) (q (q (w 0xb60108005001e 0x2c0da801102cd 0x4c0d781a90ad6 0x23429d800f00b2) (w 0xf2c02e80210346 0x400380b1016e 0xb41ad8023002a 0x6bc01080ff000a)) (q (w 0xdec00283a10026 0xc4a002c001001e 0x1a543118607086e 0x77c09884590122) (w 0x19c40f785a90152 0x68c0ff80450082 0x53c001805d0016 0x6c0ff8682800f)))) (q (q (q (w 0x2e0db856d079a 0x1c005805f0be9 0x6dc0d481af0ada 0x4d2003c14f036a) (w 0x8040fa801d0162 0x1a3401185f503b2 0x1429381b3035a 0x181a005c00f0002)) (q (w 0x4c41a986950706 0x68c02280410b52 0x149c005800300ba 0x3c011814f000e) (w 0xdba003c0050002 0x50c0d1816f0d22 0x100c211842f069a 0x964000801705e2))) (q (q (w 0xcbc01185a90a36 0x4a2005c0070a46 0x14a4292800b0146 0x40b985190017) (w 0x16a400380050a4e 0x31c29440118046 0x14a2009c51d0a36 0xcb420784010c56)) (q (w 0x94432982b10a3e 0x40c28e81090026 0x68c0a1800b0a32 0x28c01e80450a4a) (w 0x16a428d8011020e 0x1c2918023002e 0x424340400b8002 0x374082851d092e)))))) (q (q (q (q (q (w 0xac4339803d0a3e 0x183c32982850086 0x2c06a80010046 0x49404380ce8023) (w 0xcc08281dd01be 0xac00f80bb03e2 0xa9413a82bd02e6 0x6e429080070046)) (q (w 0x149c0d981ad0d1a 0x2c0078001000a 0x7c0f840118022 0x424012851e8027) (w 0x374082851d092e 0x181c339803d050a 0x5c28c80110c2e 0x2c06a80010046))) (q (q (w 0x14c14585248023 0x9642948015802e 0x66400dc51b0a3a 0x35400385230046) (w 0x76008829b0016 0x401180a105b5 0x5612c8014803f 0x7c00a866d0a35)) (q (w 0x1040d1851d0a52 0x148c000801d0012 0xa6c00580d5000e 0x2ec00d40158022) (w 0x2c06a8011002a 0x2e00385230046 0x65c05881cb03e9 0x1a34011800b0d1e)))) (q (q (q (w 0x1429381b3035a 0x19ba005c00f0002 0x8c005800300c6 0x7fc019400b8002) (w 0x6dc2b680690096 0x8c0078001000a 0x1ac02640118016 0x4140ef82c90236)) (q (w 0x68c2f980bb0026 0x10402186170b06 0x1c00880030012 0x1a402581ff036a) (w 0x400281b70ada 0xe0058023001e 0x128414280270ab1 0x42408b85f30aca))) (q (q (w 0x16a40838103016e 0x8c00b80690006 0x2c0db8007000a 0x1592001c00f0002) (w 0x11b408381030032 0x14fc0038575036a 0x400581b70006 0x174004c005001e)) (q (w 0x72c02340118002 0xf34058800d801a 0x440048063032e 0x15b40d781a90046) (w 0x3c000800b036e 0x341e64009800a 0x6a4031819701fa 0x360db856d035e))))) (q (q (q (w 0x8c00680290095 0x400581b70ada 0x360048005001e 0x159415b80570209) (w 0xc29f81b508da 0x128402e80410346 0x6dc004800d01be 0x1400780010016)) (q (w 0x103c04785648023 0x42c12c82f10802 0x2a405d848b0a9e 0x37c25080110146) (w 0xc29f8009001a 0x6d40db846d0aea 0x8c00b80070016 0xe0028001001e))) (w 0x1400185fb0955 0xf0002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h29 h31 h55 h59 h95 h97 h112 h125 h126
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s390224 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1424,Z3719,(R (R u1 Z18 1) u2 2)⟩,⟨Z406,(R u98 Z1839 98),Z3929,Z406⟩,⟨(R (R Z773 u95 95) u111 111),Z2229,(R Z4036 u27 27),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2884 u55 55) u64 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1538,Z3787,(R u65 Z129 65)⟩,⟨(R Z510 u66 66),(R (R Z1983 u47 47) u55 55),Z3957,(R Z510 u66 66)⟩,⟨Z820,Z2342,(R Z4072 u32 32),Z820⟩,⟨(R (R Z1180 u95 95) u119 119),Z3071,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1669 1) 34),Z3858,(R u65 Z237 65)⟩,⟨Z588,Z2043,(R (R Z3978 u15 15) u121 121),Z588⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u82 Z2586 82) 98),(R Z4111 u121 121),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1226,Z3327,Z1226,Z1226⟩⟩,⟨⟨Z342,Z1777,Z3906,Z342⟩,⟨(R (R Z667 u93 93) u109 109),(R u98 Z2145 98),Z4014,(R (R Z667 u93 93) u109 109)⟩,⟨(R u82 Z999 82),Z2671,(R Z4135 u112 112),(R u82 Z999 82)⟩,⟨(R u82 Z1325 82),Z3613,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1430,Z3735,(R u65 Z28 65)⟩,⟨(R u65 Z441 65),Z1856,Z3934,(R u65 Z441 65)⟩,⟨Z777,Z2252,(R (R Z4041 u27 27) u112 112),Z777⟩,⟨(R u82 Z1113 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z159,(R u126 Z1542 126),Z3799,Z159⟩,⟨Z544,(R (R Z2005 u111 111) u119 119),(R (R Z3964 u15 15) u27 27),Z544⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2458 u47 47) u64 64),(R (R Z4076 u32 32) u121 121),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1210,(R (R Z3096 u59 59) u64 64),Z1210,Z1210⟩⟩,⟨⟨Z261,(R u98 Z1737 98),Z3864,Z261⟩,⟨Z598,(R Z2063 u112 112),(R Z3983 u27 27),Z598⟩,⟨Z950,(R (R Z2616 u55 55) u59 59),Z4116,Z950⟩,⟨(R u29 Z1242 29),Z3399,(R u29 Z1242 29),(R u29 Z1242 29)⟩⟩,⟨⟨Z346,(R Z1795 u97 97),Z3911,Z346⟩,⟨Z692,(R u98 Z2163 98),(R Z4022 u23 23),Z692⟩,⟨(R u82 Z1009 82),Z2699,(R Z4139 u112 112),(R u82 Z1009 82)⟩,⟨Z1369,Z3639,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1438,Z3759,(R u1 Z99 1)⟩,⟨(R u65 Z449 65),(R u34 Z1911 34),(R Z3940 u15 15),(R u65 Z449 65)⟩,⟨Z795,Z2259,(R (R Z4045 u27 27) u117 117),Z795⟩,⟨(R u82 Z1120 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z201 1),Z1646,Z3817,(R u1 Z201 1)⟩,⟨Z550,Z2011,(R Z3970 u15 15),Z550⟩,⟨(R u82 (R u65 Z866 65) 82),Z2513,Z4099,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1214,(R Z3121 u123 123),Z1214,Z1214⟩⟩,⟨⟨Z300,Z1746,Z3881,Z300⟩,⟨Z616,Z2070,Z3995,Z616⟩,⟨Z966,(R (R Z2641 u119 119) u123 123),(R Z4121 u121 121),Z966⟩,⟨(R u18 Z1299 18),Z3489,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z365,(R u34 Z1815 34),Z3916,Z365⟩,⟨Z721,(R (R Z2195 u47 47) u59 59),(R Z4026 u23 23),Z721⟩,⟨Z1052,Z2753,Z4150,Z1052⟩,⟨(R (R Z1390 u95 95) u123 123),Z3682,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u29 Z1472 29) u61 61),Z3763,(R u65 Z125 65)⟩,⟨Z471,(R u98 Z1942 98),Z3949,Z471⟩,⟨Z808,(R (R Z2300 u47 47) u61 61),(R Z4067 u32 32),Z808⟩,⟨Z1167,Z2969,Z1167,Z1167⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1655 u95 95) u128 128),Z3830,(R u65 Z227 65)⟩,⟨Z556,Z2021,(R Z3974 u15 15),Z556⟩,⟨(R u82 Z907 82),(R u34 (R u18 Z2560 18) 34),Z4107,(R u82 Z907 82)⟩,⟨Z1218,(R (R u126 Z3229 126) u128 128),Z1218,Z1218⟩⟩,⟨⟨Z334,Z1763,Z3899,Z334⟩,⟨(R u29 Z626 29),(R (R (R Z2115 u97 97) u109 109) u121 121),Z4006,(R u29 Z626 29)⟩,⟨(R u18 Z985 18),Z2647,(R Z4129 u109 109),(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),Z3546,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z388,(R u98 Z1828 98),(R Z3922 u23 23),Z388⟩,⟨Z752,(R (R Z2219 u111 111) u123 123),(R Z4030 u23 23),Z752⟩,⟨(R u18 Z1083 18),(R u126 Z2794 126),Z4156,(R u18 Z1083 18)⟩,⟨Z1410,Z3688,Z1410,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1425,Z3721,(R u65 Z24 65)⟩,⟨(R u1 Z424 1),(R u98 Z1841 98),(R Z3930 u109 109),(R u1 Z424 1)⟩,⟨(R (R Z774 u95 95) u111 111),Z2230,(R Z4038 u27 27),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2904,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u126 Z1539 126),Z3789,(R u65 Z130 65)⟩,⟨Z512,(R (R Z1984 u47 47) u55 55),Z3959,Z512⟩,⟨(R Z825 u112 112),Z2344,(R Z4073 u32 32),(R Z825 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3086,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R Z1729 u2 2) 34),Z3860,(R u65 Z238 65)⟩,⟨Z590,(R Z2059 u112 112),(R Z3979 u15 15),Z590⟩,⟨Z917,(R u98 (R u82 Z2587 82) 98),Z4112,Z917⟩,⟨Z1228,Z3328,Z1228,Z1228⟩⟩,⟨⟨Z343,Z1789,Z3907,Z343⟩,⟨(R (R Z668 u93 93) u109 109),(R u98 Z2152 98),(R (R Z4017 u23 23) u27 27),(R (R Z668 u93 93) u109 109)⟩,⟨(R u82 Z1000 82),Z2678,(R (R Z4136 u112 112) u117 117),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),Z3620,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1432,Z3738,(R u65 Z29 65)⟩,⟨(R u65 Z443 65),Z1866,Z3936,(R u65 Z443 65)⟩,⟨Z788,Z2253,(R Z4042 u27 27),Z788⟩,⟨(R u82 Z1114 82),Z2920,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u126 Z1546 126),Z3800,(R Z190 u66 66)⟩,⟨Z545,(R (R Z2008 u111 111) u119 119),(R (R Z3966 u15 15) u32 32),Z545⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2459 u47 47) u64 64),(R Z4077 u32 32),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1211,Z3112,Z1211,Z1211⟩⟩,⟨⟨Z293,(R u98 Z1739 98),Z3866,Z293⟩,⟨Z610,Z2064,(R Z3984 u27 27),Z610⟩,⟨Z952,(R (R Z2619 u55 55) u59 59),Z4117,Z952⟩,⟨Z1264,Z3439,Z1264,Z1264⟩⟩,⟨⟨Z348,(R Z1796 u97 97),Z3912,Z348⟩,⟨Z693,Z2170,(R Z4023 u23 23),Z693⟩,⟨(R u82 Z1010 82),Z2707,Z4142,(R u82 Z1010 82)⟩,⟨Z1375,Z3641,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1439,Z3760,(R u1 Z104 1)⟩,⟨(R u65 Z450 65),(R u34 Z1924 34),(R Z3943 u23 23),(R u65 Z450 65)⟩,⟨Z804,(R Z2271 u112 112),(R Z4046 u27 27),Z804⟩,⟨Z1126,(R (R Z2938 u59 59) u61 61),Z1126,Z1126⟩⟩,⟨⟨(R u1 Z207 1),Z1649,Z3826,(R u1 Z207 1)⟩,⟨Z551,Z2014,(R (R Z3971 u15 15) u109 109),Z551⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2539 u97 97) u117 117) u121 121),Z4103,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1215,(R (R Z3122 u123 123) u128 128),Z1215,Z1215⟩⟩,⟨⟨Z304,Z1751,Z3895,Z304⟩,⟨Z617,Z2076,Z3996,Z617⟩,⟨Z967,(R (R Z2642 u119 119) u123 123),Z4122,Z967⟩,⟨(R u18 Z1302 18),Z3495,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨Z377,Z1824,Z3918,Z377⟩,⟨Z722,(R (R Z2196 u47 47) u59 59),(R Z4027 u23 23),Z722⟩,⟨(R (R Z1074 u93 93) u117 117),Z2756,(R Z4153 u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3683,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1500,Z3764,(R u65 Z126 65)⟩,⟨Z472,Z1958,Z3950,Z472⟩,⟨Z809,(R (R Z2302 u47 47) u61 61),(R Z4068 u32 32),Z809⟩,⟨(R Z1176 u95 95),(R u126 Z3004 126),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1656 u95 95) u128 128),Z3831,(R u65 Z231 65)⟩,⟨Z557,Z2031,(R Z3975 u15 15),Z557⟩,⟨(R u82 Z910 82),(R u34 (R u18 Z2561 18) 34),Z4108,(R u82 Z910 82)⟩,⟨Z1222,Z3317,Z1222,Z1222⟩⟩,⟨⟨Z336,Z1764,(R Z3900 u23 23),Z336⟩,⟨(R u29 Z628 29),(R (R (R Z2116 u97 97) u109 109) u121 121),Z4009,(R u29 Z628 29)⟩,⟨(R u18 Z986 18),Z2652,(R Z4131 u109 109),(R u18 Z986 18)⟩,⟨(R u82 Z1319 82),Z3569,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z399,(R u98 Z1829 98),(R Z3923 u27 27),Z399⟩,⟨Z755,(R (R Z2221 u111 111) u123 123),(R (R Z4031 u23 23) u121 121),Z755⟩,⟨(R u18 Z1089 18),Z2859,Z4163,(R u18 Z1089 18)⟩,⟨Z1414,Z3708,Z1414,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1426,Z3722,(R u65 Z25 65)⟩,⟨(R u65 Z437 65),Z1852,(R Z3931 u112 112),(R u65 Z437 65)⟩,⟨(R (R Z775 u95 95) u111 111),Z2233,(R Z4039 u27 27),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1108 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨Z141,Z1540,Z3791,Z141⟩,⟨Z516,Z1985,(R Z3962 u15 15),Z516⟩,⟨(R Z829 u112 112),(R u126 Z2375 126),(R (R Z4074 u32 32) u117 117),(R Z829 u112 112)⟩,⟨Z1182,(R (R Z3092 u59 59) u64 64),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1735 98),Z3861,(R u65 Z239 65)⟩,⟨Z591,(R Z2061 u112 112),(R Z3981 u23 23),Z591⟩,⟨(R (R Z938 u23 23) u27 27),Z2594,(R Z4114 u109 109),(R (R Z938 u23 23) u27 27)⟩,⟨Z1231,Z3335,Z1231,Z1231⟩⟩,⟨⟨Z344,Z1790,(R Z3908 u109 109),Z344⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z2154 98),(R (R Z4019 u23 23) u32 32),(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1007 82),Z2696,(R Z4137 u112 112),(R u82 Z1007 82)⟩,⟨(R u82 Z1331 82),Z3632,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1433,Z3756,(R u65 Z31 65)⟩,⟨(R u65 Z446 65),Z1882,(R Z3937 u121 121),(R u65 Z446 65)⟩,⟨Z790,Z2257,(R Z4043 u27 27),Z790⟩,⟨(R u82 Z1115 82),Z2922,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1643,Z3801,(R Z191 u66 66)⟩,⟨Z546,(R (R Z2009 u111 111) u119 119),(R Z3967 u15 15),Z546⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2460 u47 47) u64 64),(R Z4085 u112 112),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,(R (R Z3119 u123 123) u128 128),Z1212,Z1212⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1742 98),Z3868,(R Z295 u66 66)⟩,⟨Z614,Z2065,(R Z3988 u32 32),Z614⟩,⟨Z960,(R (R Z2620 u55 55) u59 59),Z4118,Z960⟩,⟨(R (R Z1286 u93 93) u121 121),Z3458,(R (R Z1286 u93 93) u121 121),(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨Z349,Z1799,Z3914,Z349⟩,⟨Z694,(R (R Z2191 u47 47) u59 59),(R (R Z4024 u23 23) u109 109),Z694⟩,⟨Z1021,(R (R Z2722 u55 55) u61 61),Z4146,Z1021⟩,⟨(R Z1388 u95 95),Z3658,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1444,Z3761,(R u65 Z117 65)⟩,⟨(R u65 Z452 65),(R u98 Z1932 98),(R Z3944 u27 27),(R u65 Z452 65)⟩,⟨Z805,(R Z2275 u112 112),(R (R Z4047 u27 27) u121 121),Z805⟩,⟨Z1156,Z2965,Z1156,Z1156⟩⟩,⟨⟨(R u65 Z225 65),(R Z1653 u95 95),Z3828,(R u65 Z225 65)⟩,⟨Z554,Z2019,(R (R Z3972 u15 15) u112 112),Z554⟩,⟨(R u82 Z903 82),(R u34 (R u18 Z2551 18) 34),(R Z4104 u109 109),(R u82 Z903 82)⟩,⟨Z1216,(R u126 (R u125 Z3210 125) 126),Z1216,Z1216⟩⟩,⟨⟨Z307,Z1752,Z3896,Z307⟩,⟨Z618,Z2077,(R Z3999 u112 112),Z618⟩,⟨(R u18 Z973 18),(R (R Z2645 u119 119) u123 123),(R (R Z4124 u109 109) u112 112),(R u18 Z973 18)⟩,⟨(R u18 Z1303 18),Z3496,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z378,(R u98 Z1826 98),(R Z3919 u15 15),Z378⟩,⟨Z723,Z2205,(R Z4028 u23 23),Z723⟩,⟨(R (R Z1075 u93 93) u117 117),Z2757,Z4154,(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3684,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u29 Z1506 29),Z3774,(R u65 Z127 65)⟩,⟨Z497,(R (R Z1979 u47 47) u55 55),(R Z3952 u112 112),Z497⟩,⟨Z811,Z2329,(R (R Z4069 u32 32) u109 109),Z811⟩,⟨(R (R Z1177 u95 95) u119 119),Z3007,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1657 u95 95) u128 128),Z3833,(R u65 Z232 65)⟩,⟨Z573,Z2040,(R (R Z3976 u15 15) u117 117),Z573⟩,⟨(R u82 Z912 82),(R u98 (R u82 Z2577 82) 98),(R Z4109 u117 117),(R u82 Z912 82)⟩,⟨Z1223,Z3319,Z1223,Z1223⟩⟩,⟨⟨Z340,Z1765,(R Z3901 u27 27),Z340⟩,⟨Z645,(R u34 Z2125 34),Z4010,Z645⟩,⟨(R u82 Z997 82),Z2664,(R Z4133 u112 112),(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),Z3582,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z402,(R u98 Z1836 98),(R Z3925 u32 32),Z402⟩,⟨Z761,(R (R Z2222 u111 111) u123 123),(R Z4032 u23 23),Z761⟩,⟨(R u18 Z1094 18),(R (R Z2880 u55 55) u64 64),(R Z4165 u121 121),(R u18 Z1094 18)⟩,⟨(R (R Z1415 u27 27) u32 32),Z3716,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1427,Z3733,(R u65 Z26 65)⟩,⟨(R u65 Z440 65),Z1854,Z3933,(R u65 Z440 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z2242,(R (R Z4040 u27 27) u109 109),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z146,(R u126 Z1541 126),Z3794,Z146⟩,⟨Z543,Z1991,(R (R Z3963 u15 15) u23 23),Z543⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2456 u47 47) u64 64),(R Z4075 u32 32),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z3094 u59 59) u64 64),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩⟩,⟨⟨Z249,(R u98 Z1736 98),Z3863,Z249⟩,⟨Z596,(R Z2062 u112 112),(R Z3982 u23 23),Z596⟩,⟨Z948,(R (R Z2615 u55 55) u59 59),(R Z4115 u112 112),Z948⟩,⟨Z1235,Z3339,Z1235,Z1235⟩⟩,⟨⟨Z345,(R Z1794 u97 97),(R Z3909 u112 112),Z345⟩,⟨(R (R Z670 u93 93) u109 109),(R u98 Z2157 98),(R Z4020 u23 23),(R (R Z670 u93 93) u109 109)⟩,⟨(R u82 Z1008 82),Z2697,(R (R Z4138 u112 112) u121 121),(R u82 Z1008 82)⟩,⟨(R u82 Z1332 82),Z3633,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1437,Z3758,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z447 65),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3938,(R u65 Z447 65)⟩,⟨Z792,Z2258,(R Z4044 u27 27),Z792⟩,⟨(R u82 Z1119 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z194,Z1644,Z3806,Z194⟩,⟨Z548,(R (R Z2010 u111 111) u119 119),(R Z3969 u15 15),Z548⟩,⟨(R u82 (R u65 Z864 65) 82),Z2499,Z4095,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1213,(R (R Z3120 u123 123) u128 128),Z1213,Z1213⟩⟩,⟨⟨(R Z296 u66 66),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3875,(R Z296 u66 66)⟩,⟨Z615,Z2067,Z3994,Z615⟩,⟨Z961,Z2630,Z4120,Z961⟩,⟨Z1288,Z3488,Z1288,Z1288⟩⟩,⟨⟨Z353,(R u34 Z1803 34),(R Z3915 u121 121),Z353⟩,⟨Z700,(R (R Z2193 u47 47) u59 59),(R (R Z4025 u23 23) u112 112),Z700⟩,⟨Z1023,(R (R Z2726 u55 55) u61 61),Z4149,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),Z3680,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1446,Z3762,(R u65 Z118 65)⟩,⟨Z460,(R u98 Z1938 98),(R Z3946 u32 32),Z460⟩,⟨Z806,(R (R Z2299 u47 47) u61 61),(R Z4048 u27 27),Z806⟩,⟨Z1161,Z2968,Z1161,Z1161⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1654 u95 95) u128 128),Z3829,(R u65 Z226 65)⟩,⟨Z555,Z2020,(R Z3973 u15 15),Z555⟩,⟨(R u82 Z906 82),(R u34 (R u18 Z2557 18) 34),(R Z4105 u112 112),(R u82 Z906 82)⟩,⟨Z1217,(R u126 (R u125 Z3212 125) 126),Z1217,Z1217⟩⟩,⟨⟨Z332,Z1754,(R Z3897 u15 15),Z332⟩,⟨(R u29 Z624 29),Z2094,(R Z4000 u112 112),(R u29 Z624 29)⟩,⟨(R u18 Z981 18),(R (R Z2646 u119 119) u123 123),(R Z4127 u109 109),(R u18 Z981 18)⟩,⟨Z1311,Z3500,Z1311,Z1311⟩⟩,⟨⟨Z379,(R u98 Z1827 98),Z3921,Z379⟩,⟨Z751,(R (R Z2217 u111 111) u123 123),(R (R Z4029 u23 23) u117 117),Z751⟩,⟨Z1076,(R Z2778 u62 62),(R Z4155 u121 121),Z1076⟩,⟨Z1394,Z3686,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u29 Z1508 29),Z3784,(R u65 Z128 65)⟩,⟨(R Z509 u66 66),(R (R Z1982 u47 47) u55 55),Z3955,(R Z509 u66 66)⟩,⟨Z815,Z2333,(R (R Z4070 u32 32) u112 112),Z815⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3015 u121 121),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1663 1) 34),Z3837,(R u65 Z233 65)⟩,⟨Z587,Z2041,(R Z3977 u15 15),Z587⟩,⟨(R u82 Z914 82),(R u98 (R u82 Z2583 82) 98),Z4110,(R u82 Z914 82)⟩,⟨Z1225,Z3325,Z1225,Z1225⟩⟩,⟨⟨Z341,Z1766,(R Z3903 u32 32),Z341⟩,⟨Z646,Z2140,Z4013,Z646⟩,⟨(R u82 Z998 82),Z2665,(R Z4134 u112 112),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),Z3596,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z403,(R u98 Z1837 98),Z3928,Z403⟩,⟨(R Z771 u95 95),Z2223,(R (R Z4035 u27 27) u32 32),(R Z771 u95 95)⟩,⟨(R u18 Z1095 18),(R (R Z2883 u55 55) u64 64),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1421,Z3718,Z1421,Z1421⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
