import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1689675 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101167352135846) (lf 66528037642281) (lf 1982499)) (node (lf 936845489248256140) (lf 1581121) (lf 136905641074869) (lf 128657222615126)) (node (lf 85837127663781805736280084) (lf 1504246261309063238) (lf 3178821) (lf 85837127663781805736280084)) (node (lf 11879686315) (lf 16711885013) (lf 86871082516496) (lf 11879686315))) (node (node (lf 11208417415) (lf 136901614297241) (lf 1630362445917470762) (lf 136351119769646)) (node (lf 954862087519248530) (lf 14228750536) (lf 136904768684216) (lf 16242311280)) (node (lf 10671538318) (lf 16174948497) (lf 3424599) (lf 10671538318)) (node (lf 96768768688270) (lf 51133398294557) (lf 126454038577176) (lf 96768768688270))) (node (node (lf 13624270987) (lf 846779546229620890) (lf 139104396091565) (lf 12482797626)) (node (lf 118209782210711) (lf 15638012103) (lf 16980549853) (lf 118209782210711)) (node (lf 98967590600866) (lf 7852433491) (lf 3457383) (lf 98967590600866)) (node (lf 132504104607917) (lf 1802448) (lf 10940039198) (lf 132504104607917))) (node (node (lf 87420906365067) (lf 139101174472861) (lf 1085497268139327664) (lf 126456722931776)) (node (lf 50029725442059) (lf 129207314768011) (lf 3408153) (lf 50029725442059)) (node (lf 11879653513) (lf 118761685926086) (lf 3375481) (lf 11879653513)) (node (lf 7852204085) (lf 1612345848116068390) (lf 11678277678) (lf 7852204085)))) (node (node (node (lf 1204363) (lf 1515577) (lf 136904835915977) (lf 100067235512366)) (node (lf 10403094675) (lf 106115490054320) (lf 66528306077753) (lf 138552827412566)) (node (lf 121508719730837) (lf 1712209) (lf 3211591) (lf 121508719730837)) (node (lf 12685025453) (lf 16711884953) (lf 102264245534736) (lf 12685025453))) (node (node (lf 13745036271623) (lf 136902151184553) (lf 15906726059) (lf 12214362166)) (node (lf 47832447000599) (lf 56630687948871) (lf 2072763) (lf 16913416316)) (node (lf 811043) (lf 47834460741651) (lf 3391835) (lf 811043)) (node (lf 62125695688745) (lf 14832853205) (lf 10940022812) (lf 62125695688745))) (node (node (lf 7453250302387237781643) (lf 68723570860085) (lf 1974385) (lf 12483076154)) (node (lf 1253401) (lf 14027399305) (lf 139104664395965) (lf 1253401)) (node (lf 127005875314855) (lf 14832836821) (lf 3457387) (lf 127005875314855)) (node (lf 8855234388183685070992) (lf 13060754226330580041762) (lf 105563719991326) (lf 8855234388183685070992))) (node (node (lf 96217938911371) (lf 9298010295745849426076) (lf 16309313715) (lf 136352327729216)) (node (lf 87421711769739) (lf 7315497035) (lf 3244315) (lf 87421711769739)) (node (lf 15637749897) (lf 118211594469526) (lf 3473785) (lf 15637749897)) (node (lf 16443154611) (lf 127008828350631) (lf 12483584058) (lf 16443154611)))) (node (node (node (lf 4764852231) (lf 106115288719541) (lf 136904835670185) (lf 11677581358)) (node (lf 12013756563) (lf 581699) (lf 1693419987324829752) (lf 136354072559706)) (node (lf 990895282651873420) (lf 44535523123217) (lf 3359055) (lf 990895282651873420)) (node (lf 15906349229) (lf 1558296054712647706) (lf 16241524752) (lf 15906349229))) (node (node (lf 900812294652502150) (lf 4094124075) (lf 68727060930667) (lf 12214640694)) (node (lf 100615985504407) (lf 127008023044231) (lf 1925339) (lf 100615985504407)) (node (lf 1859747) (lf 118211795902611) (lf 3539291) (lf 1859747)) (node (lf 132503030849709) (lf 16980353237) (lf 105563585773596) (lf 132503030849709))) (node (node (lf 42334217707533) (lf 106115557187765) (lf 1657386792259289136) (lf 16241868858)) (node (lf 828746454143238280) (lf 1663051) (lf 3227907) (lf 828746454143238280)) (node (lf 127005875298439) (lf 14832803989) (lf 3408241) (lf 127005875298439)) (node (lf 133602945179827) (lf 133056343859362) (lf 119857371365406) (lf 133602945179827))) (node (node (lf 1187857) (lf 532527) (lf 68727597867093) (lf 16107044931)) (node (lf 120407194820755) (lf 14832738507) (lf 3178789) (lf 120407194820755)) (node (lf 129204227498123) (lf 66526426882073) (lf 3219847) (lf 129204227498123)) (node (lf 12685058197) (lf 127558852591782) (lf 14362001443) (lf 12685058197)))) (node (node (node (lf 13355786375) (lf 106115288719513) (lf 1117024664621220008) (lf 126455514972206)) (node (lf 46731190542357) (lf 11953940565911115726914) (lf 136905574121688) (lf 131956831289446)) (node (lf 87421577519247) (lf 132505178579089) (lf 3490127) (lf 87421577519247)) (node (lf 97318524477583) (lf 121510733439131) (lf 100065759117336) (lf 97318524477583))) (node (node (lf 9597722763) (lf 12685107371) (lf 68727060930605) (lf 16241836086)) (node (lf 118208171532435) (lf 7047094345) (lf 2072701) (lf 118208171532435)) (node (lf 1482915) (lf 981902380739747986) (lf 3309923) (lf 1482915)) (node (lf 106114751783057) (lf 9298154428528259072156) (lf 16241623068) (lf 106114751783057))) (node (node (lf 1171471) (lf 106115557138589) (lf 132506990739664) (lf 12885540928)) (node (lf 972878684850651272) (lf 50033081278475) (lf 3547567) (lf 972878684850651272)) (node (lf 11879653543) (lf 1540279456911376406) (lf 3506545) (lf 11879653543)) (node (lf 133602945163411) (lf 893029) (lf 16241639454) (lf 133602945163411))) (node (node (lf 82209907429036952849055752) (lf 483359) (lf 136905641320661) (lf 1982542)) (node (lf 8043618171440365453450) (lf 14027432077) (lf 3211577) (lf 8043618171440365453450)) (node (lf 8633913990596238000266) (lf 14564384969) (lf 3441021) (lf 8633913990596238000266)) (node (lf 101717107957911) (lf 62129454243913) (lf 15436374118) (lf 101717107957911))))) (node (node (node (node (lf 1138823) (lf 101167352135830) (lf 136905372803303) (lf 1982627)) (node (lf 936845489248239752) (lf 11806208974138999439392) (lf 1135041812513849524) (lf 131955757547606)) (node (lf 85837127663781805736280076) (lf 1504246261309063182) (lf 3195205) (lf 85837127663781805736280076)) (node (lf 12684992683) (lf 14564368537) (lf 10939924496) (lf 12684992683))) (node (node (lf 13355901063) (lf 106115288703129) (lf 1630362445917274154) (lf 138550143057966)) (node (lf 1237015) (lf 1630279) (lf 2072819) (lf 136355548954736)) (node (lf 87421510402190) (lf 1080978823225868432) (lf 3473751) (lf 87421510402190)) (node (lf 96768768655502) (lf 68725718605901) (lf 131951596797976) (lf 96768768655502))) (node (node (lf 11476885643) (lf 1548349) (lf 132507057627309) (lf 12482887738)) (node (lf 118209782145159) (lf 13490512009) (lf 16980549821) (lf 118209782145159)) (node (lf 1368103) (lf 7852433429) (lf 3359083) (lf 1368103)) (node (lf 106114751733905) (lf 1769680) (lf 95668115193886) (lf 106114751733905))) (node (node (lf 87420906365063) (lf 9298023808194401697964) (lf 16443662515) (lf 128655746220096)) (node (lf 50031738724379) (lf 128657491853515) (lf 3473689) (lf 50031738724379)) (node (lf 15637815465) (lf 972895731106496662) (lf 3408249) (lf 15637815465)) (node (lf 7852171285) (lf 1612345298024710182) (lf 12214255651) (lf 7852171285)))) (node (node (node (lf 1335435) (lf 66524816023577) (lf 136904835915945) (lf 102266258800686)) (node (lf 10403111059) (lf 12953551032) (lf 1693419988130267224) (lf 126458467762266)) (node (lf 846763051944411276) (lf 62127843434573) (lf 3490121) (lf 846763051944411276)) (node (lf 11879686285) (lf 9150562459341049888920) (lf 105562780467216) (lf 11879686285))) (node (node (lf 22541666230281) (lf 9150418326558640242840) (lf 15772442795) (lf 12214452278)) (node (lf 87421443301523) (lf 47834057990151) (lf 1990891) (lf 138555109113976)) (node (lf 1368227) (lf 50033618214931) (lf 3440987) (lf 1368227)) (node (lf 62125695672337) (lf 14832853197) (lf 95667980976156) (lf 62125695672337))) (node (node (lf 15944059559947) (lf 33539064438813) (lf 1657386792527921232) (lf 126456320278586)) (node (lf 84628054144109948558278664) (lf 15638143177) (lf 1139544861982818492) (lf 84628054144109948558278664)) (node (lf 100617059360903) (lf 16443449557) (lf 3506539) (lf 100617059360903)) (node (lf 8855301943827363070096) (lf 13060772240729089523746) (lf 10603749406) (lf 8855301943827363070096))) (node (node (lf 96217938911367) (lf 9298023808193998979228) (lf 16309182643) (lf 138551351017536)) (node (lf 102815008792731) (lf 7315496973) (lf 3326235) (lf 102815008792731)) (node (lf 1400875) (lf 1777753) (lf 3506553) (lf 1400875)) (node (lf 12685090997) (lf 127558852821190) (lf 12885426211) (lf 12685090997)))) (node (node (node (lf 79187223900077411688054791) (lf 101717107974297) (lf 1117024664621465768) (lf 117659421818926)) (node (lf 14161240211) (lf 614467) (lf 136905641238713) (lf 16107044965)) (node (lf 8117414155484147122316) (lf 62127843434513) (lf 3408207) (lf 8117414155484147122316)) (node (lf 1433647) (lf 1558296054712582170) (lf 86871619387416) (lf 1433647))) (node (node (lf 1138699) (lf 3959775259) (lf 62129722712109) (lf 126456051843126)) (node (lf 100615582834823) (lf 117661167575174) (lf 1925307) (lf 100615582834823)) (node (lf 10773348927599370633250) (lf 133605361377491) (lf 3318163) (lf 10773348927599370633250)) (node (lf 106114751783081) (lf 14832803997) (lf 117658213859356) (lf 106114751783081))) (node (node (lf 95117487743115) (lf 106115557187757) (lf 132507057856721) (lf 136351925076026)) (node (lf 972861642219094152) (lf 50033081294923) (lf 3350935) (lf 972861642219094152)) (node (lf 8486285992611741450374) (lf 1761367) (lf 3441009) (lf 8486285992611741450374)) (node (lf 102816485367955) (lf 133056612294818) (lf 126454441230366) (lf 102816485367955))) (node (node (lf 9346855575561) (lf 532511) (lf 68727597867061) (lf 14362001486)) (node (lf 102815008776331) (lf 15906480331) (lf 3195173) (lf 102815008776331)) (node (lf 102816082649227) (lf 66526426865689) (lf 3375485) (lf 102816082649227)) (node (lf 16443220149) (lf 127008761233574) (lf 14362632278) (lf 16443220149)))) (node (node (node (lf 10134610055) (lf 136902151184567) (lf 1925227) (lf 128654538260526)) (node (lf 99516339626131) (lf 1679561) (lf 136905574121656) (lf 16242229350)) (node (lf 87421510402190) (lf 16174948553) (lf 3539279) (lf 87421510402190)) (node (lf 96218744414351) (lf 14832853147) (lf 102264782405656) (lf 96218744414351))) (node (node (lf 10403029131) (lf 12685107355) (lf 132507057873101) (lf 136351656640566)) (node (lf 118209782145171) (lf 99135754527527676485877768) (lf 1711436585663037500) (lf 118209782145171)) (node (lf 1417385) (lf 1089990970819895442) (lf 3342691) (lf 1417385)) (node (lf 132504104607919) (lf 14832836817) (lf 136349911810076) (lf 132504104607919))) (node (node (lf 43431850270731) (lf 139101174472885) (lf 132506990739632) (lf 117660629778496)) (node (lf 1269787) (lf 58829174300683) (lf 3522823) (lf 1269787)) (node (lf 12416524455) (lf 1540278906820018198) (lf 3539313) (lf 12416524455)) (node (lf 8929043885775664726162) (lf 958565) (lf 136350046027806) (lf 8929043885775664726162))) (node (node (lf 97316511015049) (lf 450607) (lf 136905641320629) (lf 16912449614)) (node (lf 1286173) (lf 15906611405) (lf 3350935) (lf 1286173)) (node (lf 1417261) (lf 16711885015) (lf 3473789) (lf 1417261)) (node (lf 101717107859607) (lf 66527500755017) (lf 15704809578) (lf 101717107859607))))) (node (node (node (node (lf 1204359) (lf 101167352037526) (lf 132506789404873) (lf 16644333688)) (node (lf 1204243) (lf 106115557171377) (lf 1135043461982617780) (lf 16242098262)) (node (lf 103914386186389) (lf 1504246261309030414) (lf 3293509) (lf 103914386186389)) (node (lf 11611234445) (lf 16711885001) (lf 95667175669776) (lf 11611234445))) (node (node (lf 13356032135) (lf 136902151184565) (lf 1630361895557480490) (lf 102266795671606)) (node (lf 47830836387863) (lf 47834058006599) (lf 2072811) (lf 138554572243056)) (node (lf 18143888220177) (lf 1728595) (lf 3539287) (lf 18143888220177)) (node (lf 96218677297294) (lf 68725718605853) (lf 16241590296) (lf 96218677297294))) (node (node (lf 13624369291) (lf 35738222026781) (lf 1135037413930401964) (lf 117660227125306)) (node (lf 7895918115861830975622) (lf 14564335817) (lf 16980353213) (lf 7895918115861830975622)) (node (lf 100617059377319) (lf 14564368595) (lf 3391851) (lf 100617059377319)) (node (lf 132504104607913) (lf 14765719760) (lf 100066161770526) (lf 132504104607913))) (node (node (lf 96216999387271) (lf 9298023808194401697948) (lf 134706483716275) (lf 131954281152576)) (node (lf 85231410240267290920763402) (lf 119860459298954) (lf 3490073) (lf 85231410240267290920763402)) (node (lf 12416524425) (lf 118761685926038) (lf 3424633) (lf 12416524425)) (node (lf 12416622771) (lf 128108608643239) (lf 12215148598) (lf 12416622771)))) (node (node (node (lf 1335443) (lf 66524279021593) (lf 136905372803273) (lf 105564793733166)) (node (lf 12013723795) (lf 12953551024) (lf 1693419988130267192) (lf 131956025983066)) (node (lf 990878240020267148) (lf 44535523155985) (lf 3162443) (lf 990878240020267148)) (node (lf 15906250925) (lf 1794139) (lf 117657408552976) (lf 15906250925))) (node (node (lf 40133852274697) (lf 9150449853405299277976) (lf 1062978719843958954) (lf 117659958689846)) (node (lf 100615582834835) (lf 98531217821732469624815622) (lf 1990875) (lf 100615582834835)) (node (lf 1400995) (lf 120410953392339) (lf 3473755) (lf 1400995)) (node (lf 62126769446929) (lf 16980353243) (lf 100066027552796) (lf 62126769446929))) (node (node (lf 24740957921293) (lf 68723570860061) (lf 1657386792527921200) (lf 128655343566906)) (node (lf 84628054252200188107210772) (lf 14564270217) (lf 3162371) (lf 84628054252200188107210772)) (node (lf 127005875364007) (lf 14564368533) (lf 3539307) (lf 127005875364007)) (node (lf 102816619602099) (lf 133606435250403) (lf 10603839518) (lf 102816619602099))) (node (node (lf 783705509597364358) (lf 532539) (lf 1099011914909499570) (lf 14362001475)) (node (lf 120407194837147) (lf 100344827939109294114947084) (lf 3391773) (lf 120407194837147)) (node (lf 96218878664843) (lf 48934106603545) (lf 3539321) (lf 96218878664843)) (node (lf 12416622741) (lf 127558852821158) (lf 12886237248) (lf 12416622741)))) (node (node (node (lf 9597689991) (lf 136901614297269) (lf 1080992019110232232) (lf 119858445107246)) (node (lf 14161436819) (lf 680003) (lf 136905641107641) (lf 1982565)) (node (lf 990895282651824268) (lf 16174948557) (lf 3440975) (lf 990895282651824268)) (node (lf 97318524510375) (lf 1558295504352788506) (lf 10939990040) (lf 97318524510375))) (node (node (lf 1006739467) (lf 12685107379) (lf 68726792478797) (lf 128655075131446)) (node (lf 118209782161559) (lf 126457260597382) (lf 1794235) (lf 118209782161559)) (node (lf 1384611) (lf 120410953375891) (lf 3514795) (lf 1384611)) (node (lf 97318524493969) (lf 16980353229) (lf 126454307012636) (lf 97318524493969))) (node (node (lf 112711552868493) (lf 106115557187741) (lf 132507057660081) (lf 138550948364346)) (node (lf 972878684850667668) (lf 58829979623499) (lf 3449251) (lf 972878684850667668)) (node (lf 8486322021408760414342) (lf 1540279456911474758) (lf 3457393) (lf 8486322021408760414342)) (node (lf 102816619585683) (lf 827491) (lf 128653464518686) (lf 102816619585683))) (node (node (lf 82209907429036952849072140) (lf 483383) (lf 13724918087123332661300) (lf 15435874382)) (node (lf 120407194820747) (lf 14832771277) (lf 3309861) (lf 120407194820747)) (node (lf 129204361715851) (lf 66526426767385) (lf 3391869) (lf 129204361715851)) (node (lf 9002857885867424759956) (lf 1908841) (lf 14631067738) (lf 9002857885867424759956)))) (node (node (node (lf 11208351879) (lf 101717107875993) (lf 59930565173323) (lf 131953073193006)) (node (lf 954848893111279762) (lf 1745097) (lf 136905573990584) (lf 138553901154406)) (node (lf 10671571094) (lf 14027399313) (lf 3359063) (lf 10671571094)) (node (lf 792729753094504590) (lf 990912328639266970) (lf 105563317338136) (lf 792729753094504590))) (node (node (lf 10403045515) (lf 12550824091) (lf 132507057873069) (lf 138550679928886)) (node (lf 100615985488007) (lf 14027399367) (lf 1711436585662906428) (lf 100615985488007)) (node (lf 1482921) (lf 1744981) (lf 3359079) (lf 1482921)) (node (lf 132503030849681) (lf 14765719760) (lf 138548935098396) (lf 132503030849681))) (node (node (lf 43431850270727) (lf 106115557073053) (lf 132506990543024) (lf 119859653066816)) (node (lf 50029859676187) (lf 99740291233316286277107722) (lf 3457297) (lf 50029859676187)) (node (lf 15637749927) (lf 119311441748119) (lf 3309941) (lf 15637749927)) (node (lf 8929061900174174208146) (lf 1892455) (lf 138549069316126) (lf 8929061900174174208146))) (node (node (lf 792713258540826760) (lf 450591) (lf 139104933028053) (lf 119861129461846)) (node (lf 85835946946058649289785356) (lf 14832738445) (lf 3522881) (lf 85835946946058649289785356)) (node (lf 4094009387) (lf 14564384921) (lf 3539325) (lf 4094009387)) (node (lf 100617327796375) (lf 66527500754985) (lf 16107044899) (lf 100617327796375))))) (node (node (node (node (lf 1335431) (lf 100617260679318) (lf 132506789404841) (lf 16912769148)) (node (lf 10134659219) (lf 106115490054320) (lf 2039929) (lf 136353804124246)) (node (lf 121508719730843) (lf 1504245711217672206) (lf 3342661) (lf 121508719730843)) (node (lf 15906218155) (lf 14564270233) (lf 100065222246416) (lf 15906218155))) (node (node (lf 7305658333200028598407) (lf 106115288604825) (lf 15906726091) (lf 105565330604086)) (node (lf 47830433718279) (lf 56630151028807) (lf 2072795) (lf 16644980856)) (node (lf 35736342732825) (lf 50033618231379) (lf 3359067) (lf 35736342732825)) (node (lf 1450033) (lf 68725718556701) (lf 86871887822876) (lf 1450033))) (node (node (lf 13624500363) (lf 68723839311931) (lf 1135039063399170220) (lf 119859250413626)) (node (lf 7896026202252887867526) (lf 15638077641) (lf 139104664527069) (lf 7896026202252887867526)) (node (lf 100616656707719) (lf 14832804051) (lf 3441003) (lf 100616656707719)) (node (lf 132504104607889) (lf 1859683) (lf 102265185058846) (lf 132504104607889))) (node (node (lf 96217938927759) (lf 9298023808194401632412) (lf 134706483585203) (lf 16241918016)) (node (lf 87421711769747) (lf 1679437) (lf 3522841) (lf 87421711769747)) (node (lf 15637881001) (lf 118761685827734) (lf 3449251) (lf 15637881001)) (node (lf 12685058227) (lf 128108608413863) (lf 12482723875) (lf 12685058227)))) (node (node (node (lf 89070240874630) (lf 94300641436780481776877608) (lf 136905372803241) (lf 11677491246)) (node (lf 14161207443) (lf 12953518256) (lf 1693419988130136120) (lf 16242131034)) (node (lf 990895282651873428) (lf 62127843434569) (lf 3457357) (lf 990895282651873428)) (node (lf 12684992653) (lf 1558296054712647754) (lf 131951059927056) (lf 12684992653))) (node (node (lf 900812294115631238) (lf 1531963) (lf 1941613) (lf 119858981978166)) (node (lf 87421443301511) (lf 127008023060679) (lf 1990843) (lf 87421443301511)) (node (lf 1466531) (lf 133605092925651) (lf 3490139) (lf 1466531)) (node (lf 106114751783085) (lf 14832853149) (lf 102265050841116) (lf 106114751783085))) (node (node (lf 42333143965709) (lf 68723839311901) (lf 1657386792527724592) (lf 131953878499386)) (node (lf 84628054252200188107210760) (lf 15638012041) (lf 3187075) (lf 84628054252200188107210760)) (node (lf 127005338427527) (lf 16443482325) (lf 3375473) (lf 127005338427527)) (node (lf 100617462112403) (lf 128658297348258) (lf 117658348077086) (lf 100617462112403))) (node (node (lf 783713206178758790) (lf 532535) (lf 2007157) (lf 15435874371)) (node (lf 102815008776339) (lf 14027432139) (lf 3522845) (lf 102815008776339)) (node (lf 129204361732267) (lf 48934106505241) (lf 3187075) (lf 129204361732267)) (node (lf 16443187381) (lf 1044962122311188646) (lf 1335374) (lf 16443187381)))) (node (node (node (lf 11208302727) (lf 106115288719529) (lf 1117020816129196200) (lf 11677769774)) (node (lf 15944596496403) (lf 811075) (lf 136904835801273) (lf 128658296356966)) (node (lf 1302559) (lf 14027432081) (lf 3457359) (lf 1302559)) (node (lf 97318524510351) (lf 14832853203) (lf 95667712540696) (lf 97318524510351))) (node (node (lf 5033287691) (lf 103916399583387) (lf 68727060930637) (lf 131953610063926)) (node (lf 100615985488019) (lf 7047028807) (lf 1135040162709586106) (lf 100615985488019)) (node (lf 1417379) (lf 133605092909203) (lf 3162467) (lf 1417379)) (node (lf 132503030849705) (lf 14832738461) (lf 131951865233436) (lf 132503030849705))) (node (node (lf 918828891648401546) (lf 139101174472891) (lf 132506789224625) (lf 12885450816)) (node (lf 972878684850667656) (lf 58829979639883) (lf 3482023) (lf 972878684850667656)) (node (lf 7046897705) (lf 1540279456911474710) (lf 3482023) (lf 7046897705)) (node (lf 133603213631667) (lf 860261) (lf 131951999451166) (lf 133603213631667))) (node (node (lf 82209907429036952849072136) (lf 483375) (lf 139104933028083) (lf 16107044942)) (node (lf 120409073901723) (lf 15906513101) (lf 3326245) (lf 120409073901723)) (node (lf 8633859947400709554314) (lf 14564384981) (lf 3416479) (lf 8633859947400709554314)) (node (lf 101717107957927) (lf 66528037642343) (lf 15435874339) (lf 101717107957927)))) (node (node (node (lf 13355835527) (lf 136901614297257) (lf 1630362445917470794) (lf 16241770542)) (node (lf 954862087250813074) (lf 1745101) (lf 1121530463204868280) (lf 16242262122)) (node (lf 10671571086) (lf 132505178546321) (lf 3408215) (lf 10671571086)) (node (lf 96768768688294) (lf 1810525) (lf 117657945423896) (lf 96768768688294))) (node (node (lf 11476787339) (lf 12550758555) (lf 139104396091597) (lf 105565599039546)) (node (lf 118208171532423) (lf 14564270279) (lf 1711436585126035516) (lf 118208171532423)) (node (lf 1482925) (lf 6241820755) (lf 3424615) (lf 1482925)) (node (lf 106114751766673) (lf 1802456) (lf 10603487262) (lf 106114751766673))) (node (node (lf 43433863553039) (lf 139101174472877) (lf 132506722107568) (lf 12885729344)) (node (lf 50029725442067) (lf 120410282221707) (lf 3522833) (lf 50029725442067)) (node (lf 12416589993) (lf 119311441649815) (lf 3252619) (lf 12416589993)) (node (lf 1482805) (lf 1612345848116297766) (lf 11677319203) (lf 1482805))) (node (node (lf 936828446616682632) (lf 385055) (lf 139104933028021) (lf 126458199326806)) (node (lf 85837127537679366701088780) (lf 15906480269) (lf 3547567) (lf 85837127537679366701088780)) (node (lf 7315234829) (lf 136903762043081) (lf 3383707) (lf 7315234829)) (node (lf 828762948696850582) (lf 66528037642313) (lf 16107462768) (lf 828762948696850582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f2356c2c50541 0x136427e46af8afe 0x13f62b3856489b3 0x1ac62b285670aa5) (w 0x9bc30446b388a2 0xfdc24546b584e2 0x1ae62bf85608d6f 0x10622a0c4d70a81)) (q (w 0xbbc35646bb82ba 0x1afe2bf854e8d7b 0x1832359c6b30d6d 0x9f42e446c184ee) (w 0x9bc31246c38c4e 0x9b430546c584da 0x30409146c784e2 0xb041f384168d93))) (q (q (w 0x1b2e0f7848487cf 0x92623982490975 0x1b3615e82c506cd 0x113229ec6bf0a79) (w 0x10c41fb84910d62 0x1b46201845a8d9f 0x3a369c2230281 0x1a400746d58be6)) (q (w 0x1b6630485e50daf 0x1b5e30386d70c45 0xa3a28bc5570a2d 0xc6c1e146db838a) (w 0x146629a85188dbb 0x149a36fc2750b8d 0x17d400745278afe 0x1b8629385728beb)))) (q (q (q (w 0x3a371c607001d 0x17a400745ed8bda 0xa3c0c482688dcb 0x134c28346e78516) (w 0xa82374c4f70532 0xa321dac3b50762 0x89c36946eb831a 0x14862b385208da7)) (q (w 0x1722376c57f0a39 0x3a377c26d04f2 0x2c406846f18bca 0x148428a46f38432) (w 0x68237ac30506b2 0x6bc14646f782da 0x81a37dc25f0df3 0x15dc2ba46fd829a))) (q (q (w 0x17b407a865c8aeb 0x1bfe19280930722 0x182412881b30281 0x1c060c486250bca) (w 0x188c381c1af0281 0x94c36947058c0e 0x182a383c6250bca 0x1894369827b035e)) (q (w 0x6cc31146d38bd2 0x17cc0a047058e0a 0x1c2628082988be7 0x89c25486070281) (w 0x97c14646078446 0x1b4c32a81410e17 0x17a611182270bd2 0x134e09984d309ed))))) (q (q (q (q (w 0x171227bc51d06b1 0x1a408f451d84de 0x9ec079860d0e1b 0x1c3e31f86270bda) (w 0x3bc388c0ab0239 0x1c3e31f870f0e27 0x1c0a38ac4770939 0x1c4c00747038366)) (q (w 0x18422f2c6250bca 0x4bc103471780d2 0x3bc2fa47198256 0x48a38dc0f701e6) (w 0x183238ec0f300d2 0x9bc378471f84f6 0x1c8607980ef0bda 0x472391c1bb0511))) (q (q (w 0x15fc288472581e2 0x14a62bb85288e4f 0x150429147298a3e 0x502395c35907c2) (w 0x127425081f302c6 0x704146472d8312 0x802398c25f0e5f 0x1cb4399c12b025e)) (q (w 0x864145828f0712 0xd4408480a08e5b 0x79c100410983e2 0x42604381088e6b) (w 0x1cde06c80d7077e 0x1ce62e182790c15 0x1ce413f82770b8d 0x53439a87028e73)))) (q (q (q (w 0x41405047038e66 0x4741a681f10112 0xa2c05886f30e6e 0x5341f840a18432) (w 0x1bce0a681a4820b 0x91612382450b79 0x199a123c4af0bb1 0x12ac33345bd895e)) (q (w 0x1cde1fb83e08e67 0x114239dc5d30bae 0x175c1fb873b0a7a 0x1784007473b8ba6) (w 0x1c6638c800e8bc3 0x176a2f7c5ef001d 0x5cc0d0473b8e76 0x54e09581528e7b))) (q (q (w 0x117422d82c7082d 0xb14165845e8e7f 0x135e26b85548e83 0x150a223c2f7088d) (w 0x1ac424845558afe 0x4ec09f822a8d63 0x150e35f85428e87 0x117c22d82f50889)) (q (w 0x1d1e217845a8e8b 0x117c22d82f70889 0x1d2e0f582688e93 0x108a3a6c5610921) (w 0x15e2211c44f0a86 0x13562b284bd09aa 0x13322a1c5750ac5 0x427885658ade)))))) (q (q (q (q (q (w 0x1334000474f8266 0x15d42a844cd899e 0x1d460c08178899f 0x7143a9c2690511) (w 0x48a3aac13b027a 0x4c41e847578146 0x1afe35f851087a3 0x175a358c6b108a1)) (q (w 0x155c2a447598376 0x60c0c481a08eb7 0x15162bb85448ebb 0x14323afc40508b1) (w 0xfd4248450d8ade 0x1d8e16680828ec3 0x132a3b2c431097d 0x10c4227476783de))) (q (q (w 0x14fe2b3853e8ed3 0xefa2b3c3ab0541 0xd24150476b86ee 0x1dbe02181a08edb) (w 0xd8a288c6b90a21 0x105a198c33106ee 0xd8e22c845d02c6 0xa8235cc4a30ccd)) (q (w 0xa823b8c37706f2 0x7bc2414385870a 0x19aa3b9c4990942 0x24408e47758d72) (w 0x18fa3bcc2070eef 0x14f41f045bd8b7a 0x58c250453d88a2 0x1df6021811e8ef7)))) (q (q (q (w 0x1baa3bfc1750349 0x3a223c4470322 0x7ac14645958b2a 0xc403f46eb851e) (w 0x1e0603080810386 0xa6400085650a01 0x25c01680290acb 0x49406680cf0132)) (q (w 0x1e160f3828a8f07 0x3a3c3c347077d 0xc6c1504135826a 0x1e2e030811e8f13) (w 0xefa3c6c1d7040d 0xe2c3c7c3c305ea 0x4823c8c29b053e 0x4ca3c9c11f0116))) (q (q (w 0x62414546e98dd2 0xf0416283be8f2b 0x19f407185b28f2f 0x1e6e1d284be8f33) (w 0x12723cec2bf0565 0x80a3cfc49902ce 0xc5c1e047a1839e 0xac10680ce8f47)) (q (w 0xb4c16c85648f4b 0xb1c15e83f085a7 0x1ea61bd83648f4f 0x107a3d5c2fb0889) (w 0xb0c018441f8862 0x159200cc1650032 0xa820b2c32b064e 0xe12161c3870706))))) (q (q (q (q (w 0xc543c443858702 0xb5c06e83928f13 0x11640c687aa8f5b 0x155c29647ab88be) (w 0xb5c212838f0a92 0xa8417b842c8a93 0xc235ec2c50d7a 0x2060418081002a)) (q (w 0x54a3d7c0ed023d 0x98414547b182b2 0x13de2bf84f684c3 0x1822283c5070531) (w 0x114c24c457f84fa 0xd8401183648f67 0x1ede104828e8f6b 0xd823dcc167051d))) (q (q (w 0xef23ddc7b5056a 0x840a947bd86f6 0x18223dfc2010406 0x1f0639c827d03ae) (w 0x14023d9c7b30779 0x140614c85370ade 0xfb23e1c2170401 0x1f1e20587c58292)) (q (w 0xfac1f680250565 0xfac35d83f28f93 0x1f2e20184988d77 0xf023e6c15d0829) (w 0x141414c47cf8612 0x1f461bd87ba8a0b 0x170a297c5350a5d 0x9d430547c18f82)))) (q (q (q (w 0x1eee1bb87ba8fa7 0x1f5636381d70d69 0xf0a2bfc57f0b85 0xc022e1c3c10692) (w 0x86c24e47d78552 0xf3e09883ce8fb3 0xf4a0eec12f03b9 0x4bc0ed43d38262)) (q (w 0x5e6096817883b7 0x5520bbc12d02ed 0x4b43a841558256 0xa4614882ac8ea3) (w 0x11d2156c29305b9 0x4a41e442dd87b6 0xf2e09483ca8793 0x1dfa23ac2190e0d))) (q (q (w 0x864369470780d2 0x1c0e14287028da7 0x1b0a3bfc3b3077d 0x8642f4470f8e1e) (w 0xa4e14982d28bd3 0x20b2c29502c9 0x136c009400189a2 0xb4e27881328027)) (q (w 0x4ca268c4f30265 0x140c14c413389ea 0xaee28582ba8533 0x13b2176c50f05d9) (w 0x155c26e44db8aee 0xbb62ab82ec89bb 0xaea272c53509c9 0x13fc26f42bb8a6a))))))) (q (q (q (q (q (q (w 0x139e27f84e689bf 0x4a276c4ff09dd 0x15bc29b401389fe 0x13462b884d089df) (w 0x214cc5710531 0x14cc28240018abe 0x13ae27d84ea89e3 0x3a095c12b001d)) (q (w 0x4c400741398272 0x4b6096800e8263 0x3a097c12f001d 0x17040074137826e) (w 0x13d62fc800e89e7 0x3a27dc603001d 0x16a400744ff8bfe 0x1416302800e8a07))) (q (q (w 0x3a285c5fb001d 0x1c0a0400f8b06 0x2e0058140800f 0xf22006c00d0281) (w 0xa5c1e54141852e 0x5061ea8140852f 0xf9a14bc3d5052d 0x36c37f43c982ba)) (q (w 0xf5616b87d68797 0xe4c1f3c5290a25 0xc2430882d707aa 0x38c1e184ab0c36) (w 0xe7c1a483b30b56 0xff40bd86e88a1f 0x1244003847307f6 0x8141048217091e)))) (q (q (q (w 0xe4c09783a3003a 0x48408e80db007a 0x148427e83590146 0xf5428985150a52) (w 0x76430882d70552 0x18241b5830903a2 0x9d430683bf0782 0x183c30b87c10faa)) (q (w 0x188c255861b0bbe 0x105c22f45338c16 0xd8c222818d0276 0x1884287853286c7) (w 0x182c30a82a1067a 0x1822287c6190c26 0x14ce13a860d0436 0xe0424e85358faa))) (q (q (w 0x143e30582a10a1e 0x14de13a80c10c11 0x1eec28745578f82 0x12bc251846d0542) (w 0xefa287c4ab079e 0xa84287834b069e 0x143c1a287868a1f 0x54a287c4ad0542)) (q (w 0x8141478161002e 0x5e10c80b10142 0x4841b4801f0569 0x182400b838b0aae) (w 0x1f54305860d04ea 0x11b4257878f0f82 0x143c14f84ab079e 0x12bc08e8738802f))))) (q (q (q (q (w 0x81a2abc08f0126 0xf430485e1003a 0x1ce40908275023a 0xd74257846b0c16) (w 0xa7c00b85570672 0x4ba00bc50f0f1e 0x6242afc00b000e 0x126c0e881d902c6)) (q (w 0x14d4304828b051e 0x1f54305860d04ea 0xce229ac46d095e 0x5c1bd85350aae) (w 0xa7c25583cf0f1e 0x1e3c28740178a1e 0x1b1c145860c8a6b 0xfec1fe86e88aaf))) (q (q (w 0x1b2c0f9855687f7 0xa7c25184af090a 0x1ec21fec0170a1e 0xa3c1018201017a) (w 0x1ce413a860d0c12 0x14d424a860b0d8e 0x5c1fe84af08c6 0x36c08f4017895a)) (q (w 0x117c0c6844487fb 0xdc42cb446388b2 0x59405180b106ae 0xa9402c805b0242) (w 0xc0418185850556 0xf0c30483090642 0x185c309873904ea 0x143e310860b0bbe)))) (q (q (q (w 0xc0429ac3090785 0x1f2c28783610546 0x12fc21884350c3a 0x149c28b85210ae6) (w 0x38c1c9852d0a56 0xd1c1a785ab049a 0x182c1cf83490766 0x1b841c9450f85ae)) (q (w 0xe9407184bf0aaf 0x7ec147456f849a 0xfd40d3812107e2 0x112c22782a300b2) (w 0x14642a883010606 0x4822a2c54b0a8a 0x1aec3ce801f0046 0x18242a2841f078e))) (q (q (w 0x1844305873904ea 0x9b4306861d0862 0x1f3c3bf8377070a 0x1874218856f0b56) (w 0x184428782d70c16 0x128c31184ad0c2a 0x186c00b82a1095e 0xa942b245458956)) (q (w 0xc0c04b80350556 0x145c08081030602 0xe4c298852d09da 0x9341d280e3024a) (w 0x39c0a8812a806b 0x48408e8207007a 0x47c01c810c8acb 0x2dc098457181d2)))))) (q (q (q (q (q (w 0x15962348565017a 0x115c003825d0519 0x7440ec812f080e 0x15c42b2846d0f92) (w 0x10d401a45778782 0x16142bb85ab0ade 0x183430483090642 0x9b439c82750782)) (q (w 0x5c2ef860f0c2e 0x12bc30584a30c46 0x12b430a861105ae 0x165c30984ab0c36) (w 0xd341a283830696 0x143c2a283bf06ee 0x5c255861b0c22 0x128c31182a1067a))) (q (q (w 0xd62568615095e 0xce21c1c3a50f59 0x7c404f450f811e 0x4740868111010e) (w 0x2f40a88204821b 0x9d430686090436 0x39c30586c70bc2 0xe2408680eb01d2)) (q (w 0x15de16b86108a8b 0x2c00680070bc1 0x89c11181c10b07 0x186a2d4c28b051a) (w 0x1e422bbc4ab0aee 0x1eaa2e0c0c10162 0x187427e82090ec2 0x764218852b0406)))) (q (q (q (w 0x16ac07c856f0726 0xe7c1db82f50aee 0x188c255861b071a 0x1e3c1b586210946) (w 0x47406d8121007a 0x182c13a86090b82 0x14ae2578739006a 0x7c07c85650d75)) (q (w 0x1e8c18a806d000a 0x47401e852b0782 0x9d430485c10242 0xe3401a80170e72) (w 0x80a295c4af0c16 0x9a22b2c1d9016e 0xc542a281c9027a 0xa7c18b82f505f2))) (q (q (w 0x8022a2c1890e72 0x79c236849b07ca 0xf041db826908f6 0x6242b283390a8a) (w 0xdec10d828b051e 0x9d43c7860d0c12 0x182c14f87390d8e 0x12bc00b838d0a56)) (q (w 0x1eaa00bc4a3006a 0x12b430a40358806 0xac41b44017802e 0x14ae1f3838e8563) (w 0x15161c8872906ad 0x187a29bc5370e71 0x14dc305456f802e 0x15de28b83068a6f))))) (q (q (q (q (w 0x14ce30586c70a65 0x17822e0c43d08b9 0x4aa2fcc0bd016e 0x135424745fb803a) (w 0xaac152829289ab 0x180e0b187b88bff 0x181621c84370dd1 0xa3c14581890391)) (q (w 0x1aee121828a8c1f 0x704370c2530519 0x3741d283908dd3 0x1bfe273878281bb) (w 0xa3c0c481610391 0x1d8605082190516 0xa423bfc01f06d1 0xc0428480118022))) (q (q (w 0x187a148c2990606 0xd823c3c6230946 0xcea3d5c2a3064a 0x1eb61b38361011e) (w 0x1ec625283d307d5 0x1ee622e82c708b5 0x4618180110601 0x187a3ddc4ab0c3d)) (q (w 0x9642c147c1895a 0x1f2e3dd861a8f93 0xc1418080370559 0xab606182b0806f) (w 0xac61f982c107d9 0xf023eac0910405 0x13bc0a047d78f12 0x1f6e257861e89df)))) (q (q (q (w 0xa2c06b810901b1 0x4263b587d681af 0x1eb23b5c31b0add 0x1eb23eec29d057a) (w 0x118a3efc29d055e 0x8023f0c29b080a 0x1afc22747e383ae 0x1f9e10d82888fcb)) (q (w 0x81c10281e503b9 0x1fae05e81510fd3 0x1ab61a482f50d59 0x1fb623f82150935) (w 0x12723f7c1d5040d 0x87c25047f1842a 0x1fd614e856e8fe7 0x117a3fbc555083d))) (q (q (w 0x11ec3f847f98612 0x1fee16287e08fe3 0xa2214bc501052d 0x58c20a450184a6) (w 0x10ee21d82a08ffb 0x1ffe12f825b0b05 0xb72400c21b0515 0x1db216ec4f10aba)) (q (w 0xfd41f842f185e2 0xcdc05d83648abb 0xbce17984588edb 0x472401c1910519) (w 0x1ca41ad4805816e 0x1ffc145435b871e 0x202623f849c900f 0x1dca405c34f0541)))))))) (q (q (q (q (q (q (q (w 0xd2c2414773895a 0x126a407c49b101b 0x2c4090481183e6 0x1ace1fb86b29027) (w 0x106240ac7db0e71 0x181240bc2cb02c6 0x124240cc47308e2 0xe4240dc401041a)) (q (w 0x39c378439181c6 0xc1240fc03d103b 0x100430248218e4e 0x3a440e482387fe) (w 0x3400586f0903b 0x1ec625187b0904b 0x2092213c42708b1 0x12ac31c4827800e))) (q (q (w 0x20ae252863c9053 0xda405f80b90de1 0x20be1a28338905b 0x16b2418c8290c69) (w 0xd242b34833874a 0x68c3a881a48acf 0x20de0bc819e906b 0x11720dec1bd0345)) (q (w 0x122a214c19f0852 0x3ac08f483989fa 0x143e1a2850e9077 0xd523a6c6ed0e99) (w 0x1bc2394c3950e52 0x209241ec0f301de 0xa2a412c25d04b2 0x964413483f84b2)))) (q (q (q (w 0x5740aa484184ba 0x211625786389087 0xd243fd80350715 0x18dc1898586806b) (w 0x88c11388268ff7 0x169e12685a6908f 0x2126046801b025d 0x212e09d81b10e7d)) (q (w 0x4ba426c4b11069 0x10c41a484f811a 0x2e43924851834a 0xad615f82b48e4b) (w 0x4ca429c36906ca 0x53410241ab8356 0x4b409581a490ab 0x2fc05c85f490af))) (q (q (w 0x11543a5828c90b3 0x772223c447087a 0x115610382050422 0x80a42dc0b90239) (w 0x54c09e815b03ba 0xf44216485d8fd2 0xb041b343d18956 0x7c15a485f8596)) (q (w 0x1fa215ac36906ca 0xfca42ec85d003a 0x193a430c01d003e 0x2dc36a486388ba) (w 0x240634865817a 0x2f442748678006 0x12ea434c2050402 0xf4c1f945438a86))))) (q (q (q (q (w 0x4ec0ac875290d7 0x80405e8153027a 0xbc41e047538406 0x2dc3bb820285e3) (w 0x10ee3a0843a90db 0x1d3a437c23f0349 0x402025c04b009a 0x114206fc0df012e)) (q (w 0x1c7c31348718626 0x9ec2e246b58d6a 0xb1c24f471f84fe 0x1c27d42c5858a) (w 0x6bc003449f8016 0x60c0bc48738366 0x1be44234875833e 0x86413e827908ea))) (q (q (w 0x1c096819e90ef 0x2c003812b0016 0x2c00386e490f3 0x9ec43c858290f7) (w 0x89c10c8827001a 0x9d4372487d8446 0x2bc03486d910ff 0x22060c9811d023e)) (q (w 0x2bc441c06b0241 0x21fe43f86f0910b 0x221e32382750c5d 0x220444280f510fd) (w 0x171636f85c49113 0x171444480f10e21 0x1f4a36fc21910ee 0x9dc304471184f6)))) (q (q (q (w 0x1f4e10c871108ea 0xc24189845d0c6d 0xe4c1f383029117 0x20c616b883087cf) (w 0x1640c8888b07ce 0xe9407181830342 0x16b431e862b0b0e 0x19c12f825d08ea)) (q (w 0x1f4c10c81830342 0xf9a23ac28d04a6 0x218a445c2d70626 0x1942431c3090626) (w 0xf9c16b864d0956 0x4741d280db10c6 0x17a42d786430b12 0x11d443f82750156))) (q (q (w 0x68402c806900ce 0x1b7c2e28887110a 0x60c0c887d310ee 0xa3410c825304ba) (w 0xf42fd447590fa 0x21122f4c1a1033e 0x1b7e12385fb84fa 0x1f4e13e82790c49)) (q (w 0x1822431c00d10f5 0x9d413b8847035e 0x4bc12048478432 0x221408f819700d2) (w 0x222c2f748778e26 0x12cc42b850b00b2 0x13fc0078503074a 0x3ac07980db0e36)))))) (q (q (q (q (q (w 0x1c4c43b88850a07 0x13ca38dc1b90376 0x1c6c439800b001a 0x6bc413860704fa) (w 0xa1411382230432 0x181e23a88470da6 0x76a2bfc71f0afd 0x18420edc241095e)) (q (w 0x186c02c83a51116 0x12a425981210e0a 0x18542f085ab015e 0x36c07b80f301d6) (w 0x16a430e857f03b6 0x6040df85850e26 0x21120edc57f0b06 0x1b4c30381db04f6))) (q (q (w 0x86423a8285108e 0x17120edc2270446 0x3443c42238fa6 0x1b0c139851c844f) (w 0xe641a3833a88eb 0x1c00584f28a3b 0x1da435f83028aff 0x171a2d4c31305ae)) (q (w 0x342bf45ab848e 0xb5c2ab87648aff 0x12362a1848c8aaf 0x150e0ed86ef0b55) (w 0x1c005800d0bd9 0x52c05982068c0f 0x76c37785bc8c2b 0x12322a1c54304e6)))) (q (q (q (w 0x17b2246c43107ee 0x9d42de46c380d6 0x199a369c1db0c4e 0x76c369871b83b2) (w 0x1b4c2a180b1040e 0x1b0e03486c28e3f 0x9dc31f878d0ccd 0x1c7c09086c30c1a)) (q (w 0x150c369c6d30162 0x24c361471f83b6 0x5523c6c11d0242 0x150c423c6b5110a) (w 0x21de38f815b03b6 0xa741a5802f01a5 0x19c23680890d96 0x474090878d0d86))) (q (q (w 0x18fc13b860d0296 0x121c0ad8667095e 0x21dc0fb85430162 0x76c20d83cf0e3e) (w 0x88442340d38972 0x1c7c0ad80d30cd2 0x17b2069c1db0a86 0x1c3a20dc0ef01e6)) (q (w 0x1ad4313814f04ea 0x106c13b863e8e1f 0x1c7e0a681510c1a 0x53c13a841b0c7d) (w 0x1ad638f86b50c4e 0x1c3e0ed870f01a5 0x53430682770b79 0x34e06981db0e1e))))) (q (q (q (q (w 0xf4a360c6c10c7d 0x1b0c1f9820703b2 0x9d413b86270c1a 0x1c7e15882b28e1f) (w 0x150c0ed80d30da5 0x1b4e399866281a7 0x67a069c1db01a6 0x21de0af884782b6)) (q (w 0x34e0ed80d30ee9 0x20d20edc11d0a85 0x1b1a43cc1a502de 0x1f6e06982710fb6) (w 0x47a220c4411095 0x2c405780ab0db2 0x9bc138854303b6 0x211431240af81a6))) (q (q (w 0x76e069826f04da 0x21f60af815b0339 0x76a445c14b0349 0x1cfa446c5431026) (w 0xc4c29e488f887a 0x223c32783f7035a 0x192c15a86450552 0x81c0a1814d0332)) (q (w 0x14f613686430ca6 0xfdc32a84410c9d 0x14fc1c983e1074a 0xc1c28985150a52) (w 0x192c15a86450552 0x2c406d8143029a 0x88432980af00b2 0x9b42a1864303b6)))) (q (q (q (w 0x193416b820701a6 0x190c2d786470a7a 0x24407880930b12 0x87411080ef01ce) (w 0x22340ed80b100ce 0x150c069826d015e 0x22340358069026e 0xab415a42218a86)) (q (w 0x88611087da855b 0x1c62220c06b0e31 0x3443d80f3000e 0x2bc069826d0442) (w 0x76c058821d0426 0x1ac0d140af8a86 0x84e19980f881a7 0x1b210ec0c10241))) (q (q (w 0x20a110c2b5029a 0x1dc40df831700aa 0x641b28211001a 0x8740ad8221015e) (w 0x24c1b48091040e 0x1ad202ac0c10e32 0xad40a680550d8e 0x2440498207043a)) (q (w 0x181a02ac0c10e32 0xf40904083842a 0x1b0202ac0c100aa 0x217c20b42218d8e) (w 0x1b063c4845e8a7b 0x472363c02b0095 0x81a02ac0c100aa 0x884116814b03ca))))))) (q (q (q (q (q (q (w 0x34c11047db815e 0x34e10b815f02b6 0xab242fc25d10f5 0x81c22a812108d6) (w 0x15406987db000a 0x7409042ad8182 0xab602a80c1055a 0x21e443d826d0c0d)) (q (w 0x854110814b00d6 0x1406982ad0436 0x189a02ac0550006 0x34e362863f04ea) (w 0xab6035806910fd 0x209a235c0550242 0x11aa31fc87b04ea 0x6740b6887f017e))) (q (q (w 0x8a4156863f035e 0x11ae02a80d3044a 0x6bc43dc1830519 0x6bc0cf805501a6) (w 0x894114846b001a 0x1ea2235c05501a6 0xab405c811d0126 0x21fc0d786f68f53)) (q (w 0x48405c80210c7e 0x894114846b0f52 0x1892235c05501a6 0x11ac388853304ee) (w 0x1ec431e446b80aa 0x123c40d83ff1032 0x135c2b5844f08a2 0xb9c3c184e309ca)))) (q (q (q (w 0xdac1af88170ee2 0x18ec2f186310c52 0x139631b81a70146 0xa743ef84a30771) (w 0xefc3c783c30646 0x18ac18985ad09ca 0x6940aa85870c6e 0x21f40d081bb0372)) (q (w 0x21fc019804301ea 0x47c05c80bf103a 0x166406982090242 0x9dc304846b015e) (w 0x12a272c27500aa 0x1dc40d85338052 0x145426f84fd00ea 0xa8c1b583050a36))) (q (q (w 0x18dc189882d06ca 0x7ac14681a70376 0x18c431480d303be 0x164235863b0bc6) (w 0x24c042862b00d2 0x47440f85ad024a 0x166403586d90172 0x13940338587015e)) (q (w 0x15413a82770c12 0x211c25281788ad7 0x8ac0d9828d04d2 0x2e408e881f0ad6) (w 0x139403586d900d2 0x11ac057874301a6 0x9d402a82770c12 0x1ac0ad815489cb))))) (q (q (q (q (w 0x19422b5c1a1033e 0x2e415646f78946 0xc9406d8365023e 0x193416a838f0726) (w 0x1c4425684ab110e 0x1dc41df839f0c4a 0xfdc327438f85ce 0xed43ef831b0c96)) (q (w 0xa4218dc3bf0786 0x190c1fb83ff05ae 0x190418483150c9e 0x13c40d542918c92) (w 0x6ae40d83ff0ed2 0xc560dd87450211 0x5f41df839f0ec9 0x50414884210ee2))) (q (q (w 0x4cc39385550aea 0x13c42a785510a72 0x192432083530356 0xffc1fb881b0bce) (w 0x14ec0a0417d8612 0x14420f814189a6 0xb5429682ed0eb6 0xc240be838f0746)) (q (w 0x12b444385e70c92 0x206c32884ab0c9a 0x1f94008405187ee 0x14240d3831305ae) (w 0x1d2c14c828d0c86 0xf043b883b705ce 0xffc40c80510786 0xc54327881b07ee)))) (q (q (q (w 0x12b425588870c9a 0x12e423984710ca2 0x1924320874306a6 0x1c44057859b0bce) (w 0x123c02a80d30c4a 0x194c104849107ea 0x132a008c46b09ca 0xf0411582f703d6)) (q (w 0x1dc41f683b502b6 0x129418d83d306f2 0xfd432984a70946 0x4241d886c080a3) (w 0x192c1fb864f0376 0x11bc008865500a2 0x824248848f07ea 0x1c442358653015e))) (q (q (w 0x15406984e50c4a 0x14627286f68023 0xcf415084b10fbd 0x1934411864b0956) (w 0x11443b4844f07ee 0x77c0f5828d034e 0x4262f386490c82 0x9a4156810710b5)) (q (w 0x6cc0ad828d0346 0xf0c18481090456 0x2bc3a183bf0f1e 0x1894388846b0ca6) (w 0x139432a805501a6 0xab4073885a8213 0x56c14681a304d2 0x11ac3a1822b0366)))))) (q (q (q (q (q (w 0x13943128711015e 0x1d3a0bec05501a6 0xb6420084390052 0x221c228844f00ee) (w 0x21439283130606 0x190402c82ad0c86 0x189438885e70c92 0x3a43c185ae8357)) (q (w 0x2e405f86e50066 0x6ac090811f0146 0x824084877105ce 0x166c2f386490c82) (w 0x137c2358653015e 0x135c393856d09ce 0x69c0ef86550ad2 0x1440be81eb051a))) (q (q (w 0x34c27280110ac2 0x6ec327401180aa 0x5f40f5828d0022 0x1394312871100a2) (w 0xc8a008c05501a6 0x3d407483b9053a 0x47c05c80bf0dca 0xa4c44341ab8242)) (q (w 0x21439280290606 0x16415680770c86 0x153c26f87270356 0x6ec32781090ab6) (w 0x5f40f5828d034e 0x189438885e70c92 0x194c1ba837300e2 0xefc057859b08d6)))) (q (q (q (w 0xdac1e183090f1e 0x139402a80d30022 0xeb43ee83b48213 0xefc1e181090946) (w 0x452008c01106d6 0x4261db83c105f2 0xab402b80e70215 0xefc1e181ab00d2)) (q (w 0xa340dd81090ee2 0x1440be81ed03d6 0x34c00881250b5e 0x2bc2cd846b0e86) (w 0x15427286250e22 0x10c0bc401180e2 0x2fc3b786e480a3 0x19c090811f0172))) (q (q (w 0x1c4400885890372 0x15406984e50c4a 0x68411b828c8023 0x3c137841b0372) (w 0x2e405f80f3107a 0x4260088121023e 0x3a08ac0ef10b5 0x5f6035806700d2)) (q (w 0x5f409080c10211 0x1642084c011022a 0x15dc29641ab895e 0xa46060871883db) (w 0x1ac361826f0db1 0x2fc39042998326 0x45414c8121023e 0x304220812085ab))))) (q (q (q (q (w 0x65c11c828c85db 0x45417682d505ef 0x8fc08f42f982e6 0x215a11fc01105f2) (w 0x48408f80bf01e6 0x140a17cc011022a 0x8ec371828d0376 0x1ac08480710952)) (q (w 0x4408a82f900d2 0x8ee095819e80e3 0x69c0dd85a909fd 0x1b8c28588590476) (w 0x42425484b3096a 0x1ac2f78059047e 0x4408a82f900d2 0x472038c071023a))) (q (q (w 0xb5406082ed01e6 0x1c6008811500e2 0x30403080630e31 0xd14257833a80c3) (w 0x48400f836906ce 0x18e25a8115017e 0x1bc2084c52b060d 0x8ee14885e104f6)) (q (w 0xee2031c0630021 0x18e211fc3bf0f1e 0xa46257861f04f6 0x8ec079811d0182) (w 0x1c4008811500c6 0x904259817680c7 0x47c424824082ef 0xb5602f85a88477)))) (q (q (q (w 0xee20f6c1ed0725 0x12bc2d242ed8692 0x94414542f9910a 0xbe617c8290862b) (w 0x150c1458701051d 0x64c117831b8b32 0xcf617c84750522 0x150c147831510e5)) (q (w 0x11d419e827d0b26 0x11d217cc29105f2 0x15fa19ec543051e 0xcf40d981af062a) (w 0x11d414885930a86 0xc5413e831a862b 0xa440c9822f08ea 0xc5603485e484fb))) (q (q (w 0xa4418a883d023d 0x9f417c8599045e 0xc6e079811e862b 0x46a19ec29110ae) (w 0x46e19e80ef0156 0x12d428585a90be9 0x16412b86d70966 0x69c0dd84ff0516)) (q (w 0x1a42f7817d0326 0x76c14c8373851e 0x46e08d87130522 0x3412881d30481) (w 0x74e0cb81af0366 0x94c006823910ed 0x74c147828d03d6 0xa44034859501de))))))))) (q (q (q (q (q (q (q (q (w 0xc54137811b0b3a 0x47a0edc2f904fa 0xc6c2ca423981de 0x76c17c827d0236) (w 0x46e13e81db0472 0x42c08782fd00ad 0x43e14c811e80af 0x474063807106e5)) (q (w 0x46c064829100d6 0x326148810f023e 0x43e090802110dd 0xa4208dc291107a) (w 0x46c13785ed021e 0x32407982910532 0x142c035810e8237 0x32407982910966))) (q (q (w 0xb5c189842283b7 0x1ac08780c884fb 0x46419e410f8522 0x1b5a14cc0c9021e) (w 0x1642f785a90952 0x6ec00784ff0242 0xa440c981a70372 0x43c2fa81db0236)) (q (w 0xa6406480f301ee 0x94443b8226821f 0xa3c146823704a6 0xa44064811b021e) (w 0xa3c0ad800c8193 0x8e4064410f84a2 0x18e413786668237 0xee211bc4af03b7)))) (q (q (q (w 0x1e5c11cc29b053a 0x74c087819e8533 0x46c004823b04a6 0x3bc08e82370522) (w 0x46c11b82f70192 0x8a414740c98522 0x17ec0648246821f 0x12bc1e983ec8193)) (q (w 0xc74150411b8966 0x840d141d3862e 0xb2c3e642378036 0x5e211dc49b093a) (w 0x4ec43b81a3007e 0x11320adc15f02b6 0x95c144424787ee 0xa743c487e084af))) (q (q (w 0xbde3c483bc8523 0x132a17cc3610b9d 0xe4a18ac3b50f66 0x86c147431785ae) (w 0x169a18ec6ef0637 0x4fc13341138226 0x86c280426584ca 0xcf610d820084cf)) (q (w 0x166a06ac0af01a9 0x16621b9c65306e2 0x209a1bac63b06e2 0x8a411288410df2) (w 0xecc15082c70942 0x13243b98238871f 0x89441381af051a 0xb1c25084990452))))) (q (q (q (q (w 0xf0c1df838f053a 0x19c191438f8f1e 0x15ac3ae84030747 0x209c0d7828d0306) (w 0x1e7c24c849d044a 0xefc1c782a1069e 0xdac1c7c78f0786 0x182413686270446)) (q (w 0xec613a822f04ee 0x2e41cc82ad023d 0xaf4366823906c2 0x209c12d83230446) (w 0x6ec0c481b91082 0xefc145828f0366 0x18b4008878f0786 0x182411183b106ea))) (q (q (w 0x9b4117836b0c4e 0xa3a008c27504ee 0x15409082050332 0x111c1e840558182) (w 0x81c340814d0336 0x6ec04882d7051e 0x19cc191880507ce 0x19c36a886505ca)) (q (w 0xc2402c806b00d2 0x6720cdc0550cfa 0xc8a172c28f03f6 0xb941bac1bb0372) (w 0x47c43283998086 0xecc3cc819b0242 0xe7c15083b50752 0x3e20cdc22f00aa)))) (q (q (q (w 0x2dc1cc81070736 0x1e3c1e18121023e 0x1412083c36b077e 0x1cfa1ccc59506e2) (w 0x1d2c0a683b18322 0x201404880e7040e 0x86c2628399016e 0x19c19181bb051e)) (q (w 0xf0c083806b00d2 0x41e1b583bf0f1e 0x66c08383750519 0x1e3c1e18011045e) (w 0x1cd2083c36b077e 0x1c0c39d857f0286 0xa3c0d381bb0312 0x5b4172419b8516))) (q (q (w 0x7ec0c1819e85cb 0x15fc0d7828d06ca 0xd84151819b0422 0x1f642ed83710b9e) (w 0x164c150834f068e 0x1e3c0088279020e 0xdac1e18309077e 0x8e41cb8360820f)) (q (w 0xdc412e825f0b9e 0x86c10885db0afe 0x66e1b5828f051a 0x8e41b8839705f1) (w 0x128412c825b0bb6 0x6bc2bf82110516 0x66e1b585930336 0x8e41cd8199023d)))))) (q (q (q (q (q (w 0x79c12c825b0402 0x128211cc2110516 0x341cc42f98436 0x8e4439800b0be6) (w 0xdd6145828f0312 0x1ac05e814b004d 0x6bc3858298804f 0x201400680e701e2)) (q (w 0x4840d782e48737 0x1b52172c0690016 0x9c1cd82e50732 0x15417c83750422) (w 0xb1c15e82c90336 0xdac1e183bf020e 0x9e0088279045e 0x2c006812b10d1))) (q (q (w 0x7cc0c488730afe 0x86c24e828b051e 0x66e10b828e820f 0x4401382bd8366) (w 0x10443c782a0804f 0x19a424e87f308f2 0x3040ee865b06e2 0xdac1028201016e)) (q (w 0xdc43344375827a 0xdd4038821f0cb6 0x2dc3bc4375828a 0x17b40b681a48733) (w 0xe643618121017a 0x29c01480128767 0xf9c18282930a36 0x2142c5865d0552)))) (q (q (q (w 0x19c06d80f10cb2 0x48408e80590d86 0x50c0a681fb0cc2 0xefc184839f0766) (w 0x19a410a86070786 0x196c1b8836d06de 0x197c2f5836b00e2 0xefc163880a8027)) (q (w 0xd92038c3c30f1e 0x1282053c0c10f1a 0xdc4334849d00e2 0xdd400980a70cb6) (w 0xdac01386ef0b3a 0x4e008826d045e 0x7a4233809503b9 0x1c62b28666804f))) (q (q (w 0xef417b82c70f99 0xdb638d8206814f 0xef414e829f0645 0xece136866686eb) (w 0x38c1d285570cb1 0x12b4255865d0cc6 0x1994333824d04da 0x20821dbc26d0cd6)) (q (w 0x684154857300b2 0x10bc0c386590976 0x6c422f845b0612 0x196c335824d076e) (w 0xede237826d0cc2 0x4aa1f3c26d0d71 0x13ca208c0f101ea 0x106e1b287b50176))))) (q (q (q (q (w 0x13cc0a580c308a9 0xcce20d8333066a 0xe7219ac2790bb1 0x1f4216fc3ab05be) (w 0xe7402380410de6 0xb7c16082a10752 0x29a16fc2f906c2 0x9c100814d072e)) (q (w 0x86c19982df065a 0xa22053c2f90fb2 0x89a16fc1af04be 0xfc0cf432d8322) (w 0x80404681dc807f 0x53439f4333840a 0x4ec0c18191033e 0xc043d58394872f))) (q (q (w 0x1b321d4c7270a4e 0x18841b886130182 0xf0c15082c705f2 0x165c1b587f50f1e) (w 0x4400982210e72 0xba008c277045e 0x35c0d981b90592 0x2243614013851e)) (q (w 0x2c409080d5023a 0x4c1df408981a6 0x2bc44280890786 0x22616483c28027) (w 0x1fd43c780a10542 0xdac00982210c12 0x9d413b826d045e 0x22401740d78022)))) (q (q (q (w 0x7c406a80d90166 0x6cc0d781b90afe 0x226057828b051e 0x17242e2801106d6) (w 0x35c39c826d04f2 0xfc0d14011845e 0xa6c16186dc807f 0x126c1a5843a81ab)) (q (w 0x80206bc4a10e92 0x1c62161c333046a 0x30436480f301de 0xb262078748858f) (w 0xd861b082c10941 0x4aa20dc0690e79 0x72220fc0f301de 0x143a211c78903a6))) (q (q (w 0x17ec3e9435d86ba 0x1106049851c8877 0x157a223c0c110c9 0xab4111444d801a) (w 0x1156006863e855b 0x1faa1b0c37f06c1 0xf6c16e437f800a 0xb2609d82c885bb)) (q (w 0x1812233c0030f01 0xf5c411446b87b2 0xf661ec881888e3 0x1dfa1ebc3d707f5) (w 0x157422843fb8036 0x18f223ac1a70332 0x12ac25186350862 0x69c0dd8637089e))))))) (q (q (q (q (q (q (w 0x1d944128832891f 0x18bc31a815b0c7a 0x90c25684ab0946 0x64424b845a8993) (w 0x56c1158455071e 0x7ac26484ab0c6e 0x123c147828d015e 0x9dc304806b0c72)) (q (w 0x88c2b9854f04ea 0x142247c22f01a6 0xa340d084ab0eba 0x8426440518376) (w 0x69c147828d0346 0x128c31a863d0ed2 0x182402886370956 0x15cc2a7827504ee))) (q (q (w 0x88c0698121023e 0x31a028c48f045e 0xa3c0d180af0042 0x47c045828f00c6) (w 0x123e11180d30242 0x14613a80510c71 0xb6431a84b1110d 0xb6613a822f05b6)) (q (w 0x1dc014802b0e9d 0x18f42ad843909be 0xb641e884a508ea 0x18c42f18629032e) (w 0x18dc0dc8587034e 0x6cc22a81df0376 0x9d413b8609035e 0xc14151822f01a6)))) (q (q (q (w 0x144393830305a2 0x39c02b4197885e 0x15e00482590136 0x137c03b86c700e9) (w 0xaac31984750ab6 0x88c05c862d0552 0x69c31885e30c52 0x11540ef81bb0c6e)) (q (w 0x49404281af0366 0x8bc06981b90b0e 0xa8c13a82770c12 0x26e0288727060a) (w 0x1dc03a80290d8d 0x65c227855b09be 0x3c431782d70c6a 0x18a4181809b023a))) (q (q (w 0x14439386310bc6 0x77c0dd8637034e 0x16b40928793010a 0x6bc0d9845500ae) (w 0x34c0dc85870446 0x9d413b8609045e 0x8bc111879300b2 0x1c2417383228053)) (q (w 0xe7c04c87970782 0x1e408180fd005a 0x15e09284df09da 0x10cc21c882b0c69) (w 0x92c02b855b089e 0x178c31482d30096 0x6e42c381a70c62 0x11540ef81bb0c6e))))) (q (q (q (q (w 0x36c06981af0366 0x182401482ad023e 0x8bc111827504ee 0x15e408828a8097) (w 0x206c1fa863b044a 0x442ad856d08a2 0x11540dd8637034e 0x9dc30481af0366)) (q (w 0x26e11780d304ea 0xa94316837b071d 0x21c438485590576 0x13c0ab863b0132) (w 0x1e406787a50196 0xac04d84df09ce 0x18a400884cd0096 0x18dc0d386310bc6))) (q (q (w 0xab409080a30376 0x16c02e82230052 0x34c0dc8587024a 0x9d413b8609045e) (w 0x26c27380ca8097 0x6e42c380110056 0x9dc304822f01a6 0x1aec07e402b84ea)) (q (w 0x32c06680730412 0x26609284e709da 0x13e425e83d9041d 0x10e423584d1074e) (w 0xa2c121825b0c7a 0x178c314826d0412 0x77c0dd86370c62 0x18240d781b308aa)))) (q (q (q (w 0x8bc069827504ee 0xa2c3b3863c8137 0x3f41cf8243049a 0x33427084db01fe) (w 0x115401680730136 0x15f409281af0366 0x18240dc85870132 0x8bc069827504ee)) (q (w 0x13c2016c42f0022 0x18ec1ab83ff0652 0x4403182250c5a 0x18dc31886290446) (w 0x6bc0d984550376 0x34c13a82770c12 0xadc2834073845e 0x1da41d283a7006e))) (q (q (w 0x90c12d81010c7a 0x134c28680730516 0x13c02682d30266 0x138426e84db00f2) (w 0x114401680cb09c6 0xac04c855b089e 0x44092804b012e 0x1c9c31885e30c52)) (q (w 0x161c0d380510dda 0x77c0dd86370372 0x28c0d781b308aa 0x47c06d80d30242) (w 0x9dc3048029055a 0xae117822304ea 0x3a401088291069 0x9d413b8609103a)))))) (q (q (q (q (q (w 0x8bc1118121023e 0x8442680f8805b 0x47c1a980c710ce 0xab401682230242) (w 0x9dc30485990052 0x18ba01bc275045e 0x2fc43f80f51062 0x47c09080370c5a)) (q (w 0x16b401583030446 0xa439382ad005a 0x9dc30480510b32 0x9d43158275045e) (w 0x18ac2ff83928053 0x36c193832b074a 0xd6444488810c5e 0x18f405180ab06ae))) (q (q (w 0x96c31685ad01a2 0xe1c017825903e2 0x4c442828b06fa 0x6cc22a8029015e) (w 0x9b400881b9035e 0x178c13b860901a6 0x149c37682750c62 0xa6117822300a2)) (q (w 0xe3a015c3270525 0x56c1d5822b070a 0xac44384b1073a 0x28c045808f06ae) (w 0x1bb431885e30022 0xa94057828d03d6 0xb4415680850556 0x1c9c02c83050606)))) (q (q (q (w 0x18b4247862b00a2 0x34c014828f00c6 0x9dc304822f0446 0xe841c8402d84ea) (w 0x16b431782930056 0xb408e80e701e2 0xc0c15282ab010a 0x18ac156862d060a)) (q (w 0xa3c247806300b2 0x9dc30480d30052 0x8bc11186310bc6 0x144293872704ea) (w 0xae02c87568053 0xb60dc81bb0ff5 0x9dc3048029091e 0x18ac13a822f01a6))) (q (q (w 0x59c196403784ea 0xa34375845d08be 0x161c1898637051e 0xdc3158067005a) (w 0x88c30480290612 0x9d413b822f01a6 0x64411385828053 0x1bac10b802d88ba)) (q (w 0xa413b828f051a 0x96c14440378612 0x61c0bc404b8422 0x1742026c19f007e) (w 0x844113404f895a 0xe143ec4051842e 0x1e614d844480e7 0x682042c03707cd))))) (q (q (q (q (w 0x80a04bc0690efa 0xa6c0e78417042a 0xf0a04cc4450c0e 0x5140a68417070a) (w 0x26e014822f0442 0x1034009822d00e1 0x4fc221809b0596 0x25c2f680b70132)) (q (w 0x1340a681450296 0xc24014845f08ba 0x21411782210dde 0x10a2009c03704da) (w 0x4c11782210612 0x1d041e14071806e 0x1c40a68145082e 0x8bc11083090052))) (q (q (w 0x2dc3d04071806e 0x52c0ba85ec810b 0x25e36181a30342 0x80c0a285c10899) (w 0x2dc004808510d2 0x26421e80828133 0x1fe4038840f08ba 0x1bbc1108013012e)) (q (w 0x9b41178309006e 0x9b41b640138052 0x9b43994037816e 0x11b4049812280e3) (w 0x8b422d84930107 0x2dc2b281d9015e 0xf3c09f81870cce 0x6840a6814502f2)))) (q (q (q (w 0x8bc110826d0346 0x1c401486ef0012 0x11e424986c08133 0x2bc0ad81ef045a) (w 0x199c2b281d908da 0x14542908355064a 0x19841e782a9060a 0x1c400980290022)) (q (w 0x1bbc04c865900b2 0x26e136822f0442 0xacc0ec83d30561 0x26c0a6870f040e) (w 0x88413683530132 0x1bbc05b8005045e 0x214a038c0710052 0x80c4348095029a))) (q (q (w 0x2dc038865b00c6 0xa413680050012 0x1c611782210dde 0x1d2204ac1230ddd) (w 0xf8432e83f5094e 0x148c28b854107aa 0xaa404a80a306b2 0x25c33180130022)) (q (w 0x5b40a686610286 0x17b402186c90cb6 0xa40d081a30296 0x8bc11080710d86) (w 0x9b432c826d0dde 0x1c60fd81208027 0x82410d84910c41 0x85c1088582812b)))))))) (q (q (q (q (q (q (w 0xa3c146825d012f 0x77400281528133 0x2ae37580128137 0x1ee40a6831b082d) (w 0x60c0c8819f08b6 0x4c05582270052 0x5bc23483d28157 0x19ec154869c8173)) (q (w 0x4c055828c817f 0x2ae00980290336 0x1bac10b876b0059 0xa413b828f051a) (w 0x812009c0ab0026 0x1e420b402d8036 0x8040a687cc80f3 0x7cc0f3849b058a))) (q (q (w 0x32e18e80288157 0x10c421b833f052d 0xfe433584bb097a 0x14fc1aa83e107c6) (w 0x144c28a85750a42 0x198432d82a9060a 0x50c0a6831300c6 0x67c32c858b0aca)) (q (w 0x60c02c80670d86 0x88432f82630eba 0x7cc18d86570cca 0x44117846f08ee) (w 0x32c009802904da 0x87c00640cd8486 0x21a43618183042a 0x5340d1819f007e)))) (q (q (q (w 0x4840fd823a819f 0x39c40240d18346 0x99406886c301fb 0x8bc11080cf0946) (w 0x32c014801304da 0x53411d40cd819a 0xa418d80cc819f 0x11ec0b68606819b)) (q (w 0x5140a580cf0bda 0x159436181a30342 0x8bc110807101a3 0x4c06580cd0fce) (w 0x472038c02904da 0x1b0c1db85b101ce 0x18c0a681fb00e2 0x11dc10f82150c0e))) (q (q (w 0x8bc11080d10926 0x4c06580cd0fce 0x81a038c26d0052 0x1b0c07fc0b703b2) (w 0xf1c23641338346 0x14fc1aa83e3064a 0xc4c18285150a42 0x19c32c858b0552)) (q (w 0x884136801100b2 0x20c2f64157845e 0x6840b7816d079e 0x7dc0fd807102ae) (w 0x85410f865b0c0e 0x4c33280d100c6 0x534330814b0286 0x8bc11080cb0266))))) (q (q (q (q (w 0x9b401480cd0fce 0x181c0b6813680e3 0xeca041c1d103b2 0x1c6014831b00e2) (w 0x4aa065c2770c3d 0x33c10240cd8016 0x17a4021871881a3 0x80c10280910296)) (q (w 0x10c097413380c6 0x1b0c0d181a10296 0xaa432c40918122 0x158435783e1026f) (w 0x82433083f70922 0x81c10181430d6a 0x196c04886690022 0x1c400986650266))) (q (q (w 0xa4377822f0442 0x10c2f4409184da 0x24405e80b70bda 0x8bc11086ef0052) (w 0x4dc395409184da 0x50c0a6866107ee 0x2dc32d86c30346 0xa400880a30182)) (q (w 0x19a411782210dde 0x1c4009826d0cca 0x4cc08e86ee8267 0xac420c40918122) (w 0x2e4028413387da 0x81410382170266 0xa404880710026 0xa8c08240b9833e)))) (q (q (q (w 0x1484248835907ea 0x10c4210854709fa 0xf4c2ea84a30bba 0x173c099816f078e) (w 0x8442eb85db0afe 0x2dc05d8209042e 0x6c427812d0402 0xfc0b580b90146)) (q (w 0x4413c81a3033e 0x24403880130052 0x81442482008173 0xf3c0b780510177) (w 0x4de01f819f0346 0x2ee01f80bb0345 0x1c9c18182d7009d 0xfdc18984910ac2))) (q (q (w 0x176c2e985d50b9a 0x19403585810bae 0x1c4009801104f2 0x1440b7812d00b2) (w 0x13e10480910052 0x1214246834f0225 0x128c23785d50bba 0x11b40b78183030a)) (q (w 0x175c2ed857f0ba6 0x2dc045808f010e 0x84402781d9040e 0x9e405d8209042e) (w 0x67c0d180710026 0x24405c8137007e 0x1ddc0ee404f8052 0xa4108822f03f2)))))) (q (q (q (q (q (w 0xaa42f740658122 0x28c05b844706b2 0x15843768065040e 0xa400883f70922) (w 0x1412032c69b0412 0x1c401480650732 0x1941cc84fe80cb 0x4c014833500d6)) (q (w 0x13c0d1803f0172 0xccc0f3828680cb 0x8bc02780650402 0xd62027c0910052) (w 0x19615483f70e9a 0x202043c39f0f9d 0xa341b3818f06f2 0x2e618483130b02))) (q (q (w 0x175435e82f10859 0xde41bb85dd0862 0xa341b3818304be 0x173c05c844b085e) (w 0xf1c2b484d70552 0x1abc1f082a307be 0x176c1fb81430ac2 0x174c00985d700e2)) (q (w 0x15fc05781fb029a 0x13c0a280910422 0x12442e682790052 0x1c42ed83f70022) (w 0x5342e980130bae 0xa3c13c8029009e 0x2e604887b70122 0x1aaa042c0850019)))) (q (q (q (w 0x24205dc69d07ee 0xf40954113851e 0xbb209bc11d0242 0xc8c1e083c3098a) (w 0x3c4146839b0f22 0x18c09b811d01ce 0x5140a580af0422 0x19c00980710122)) (q (w 0x13c08981fb0242 0x19e2009c0b90052 0xef2027c69b0552 0xa7414f83470646) (w 0x2e6058811c80e3 0x2642b787c10531 0x4c04880290972 0x128c065409184ee))) (q (q (w 0x24431180130133 0xa2a009c2770026 0x13bc2104091812e 0x12fc124823105a6) (w 0x153c2a885550aea 0x4c0d384310ed2 0x32e13b86170bbe 0x1842089c2770f75)) (q (w 0x44c30d80cb0626 0x1e5c1cf862107ba 0x1834014821b0ade 0x10043c3827704da) (w 0xa2c2c2821b0c42 0x4c0bd8189037e 0x9dc136860d0052 0x44e25183328197))))) (q (q (q (q (w 0x1ffc12d813782b2 0x8bc14580290026 0x55e13b826d0c1a 0xfc414c81490f91) (w 0xa2c00b82bf095a 0x5b618483c3012e 0xfac25b82bf0acd 0xf0c1e0816d07a6)) (q (w 0x15ec26b844f0612 0x69c30d84310eca 0x8bc14582430026 0x183404b81570c46) (w 0x5b613b802904da 0x5b20b7c1590585 0x15ba0b6c2770f76 0x32c0b6839f0f2e))) (q (q (w 0xee2065c3f504ee 0x1e243eb84630962 0x80c29b80b10f22 0x7cc0f382590936) (w 0x1ce43fa88070516 0xa404b83f5045e 0x18740e081c50b06 0x4c136860d0196)) (q (w 0x74430f40cb84ee 0xd63dd803482eb 0xb2c0c2c03b08cd 0x9a20c3c16d0f16) (w 0x4c145818902ae 0x9dc136860d045e 0xa4008809482af 0x25613b826d0c1a)))) (q (q (q (w 0x2c429b88070069 0x80c21183c10786 0x4c014828b03ce 0x55c09e813f0fea) (w 0x1ce413b826d0c1a 0x61c0e44035845e 0xf041cf80350c3a 0x17e405884230786)) (q (w 0x1fd414581e70406 0x4c0ab813d027e 0x9b4306822f0e72 0x184201ac02904ee) (w 0x18740abc4d710e2 0x6fc0e085690b0a 0x69c01a8097012a 0xa4136860d0026))) (q (w 0x17e201ac2770196 0x81404f839f0ae2 0x58c0ac80a102da 0xa2c0c4858302c2) (w 0xa4009883f10da 0x1874136860d006a 0x9dc3fa822f0e72 0x2db))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,729147),(9,1441851),(11,133604085973038),(12,109413823348873),(19,134704335896755),(20,1491003),(21,87421509361679),(22,828762947891355783),(26,127005271228475),(27,7084373974306413240379),(31,96768768655499),(37,1139516820879220912),(38,8744810635517526139046),(39,133056342712391),(40,7121276479000077000876),(42,7932969248690053439647),(43,1121523863517593781),(48,7932924197847889485967),(49,14429921439),(50,299615645461891783585207615510),(56,1080982672120635536),(57,1121530461325631671),(60,623996741945458426917663637672),(64,62871522110316104501043340),(65,4929100957977402469016370397888576),(66,6789226072426199376019),(67,761937),(68,65289115526657377001742366),(72,7121289989798824869934),(74,1693455176394670139),(75,7121276478999942758446),(76,16979968059),(77,599232499111751435999570624679),(80,869295344068010120),(83,338957629451172168624729185267356527706142),(85,616566682824886558957763993775),(87,1515673),(92,100615985512601),(93,9298276032309361516649),(95,1135033558256771143),(100,1532086),(101,127005270810683),(102,6641602578041531416710),(103,75264635363083714307678375),(104,75264635363083714307678358),(105,12886425782),(106,16174882969),(107,623997044324500793410673049772),(110,12765709898993713274909),(111,703177750965524787600633831443),(126,100615985537171),(127,1094475325906346131),(130,1044962120432017583),(131,75263602133745853793632286),(132,27808651527896491276943374),(134,66498742214450520209424524),(135,136902151110825),(137,9334890271995076182182),(138,118210050646163),(141,127558852501670),(149,91819019944070),(150,94018043199622),(151,98416089710726),(152,124804368777350),(153,9150666051479267508390),(154,92918531571846),(155,76471421108183664084525225),(156,99515601338502),(160,30831298194872739230449698),(169,1035923583082487942),(170,1035927981128999046),(171,128454788309955936455606289),(173,1053944579802652841),(178,2028466291749516060052333485178886),(182,1080990916511383611),(183,73146985784707876111392937),(186,824258249625026606),(187,56826413405907541311045770),(188,1053944578930204810),(190,788217355763310608),(194,515043509754858295831762706571),(205,106115154444457),(213,12550537232),(222,1085463728604979342),(233,14228791441),(237,16241918134),(238,1089973376486105234),(246,27808651514382943346966542),(265,601703846640862854327546560650),(270,118209782210702),(272,12886425774),(273,12483739806),(275,810744701695393960),(283,96768768532615),(284,547230253007841187322819633311),(285,9187577558973266985127),(287,1135026967362044060),(290,1134992872366907451),(291,13577348635934797389872),(299,1139516821147680944),(304,139101174431901),(307,9187347846252058771629),(318,279807093823638639888784769041),(328,1135039612953878729),(332,138553096478876),(346,1035946125889290383),(350,106115154436265),(353,8929075413172348158118),(355,7932942225441410891910),(356,9298280541963685331113),(362,309519165923762284772832174097),(366,36272091504896278249619508),(367,1139516820946280621),(370,58337423115480986845175947),(377,1085495067505434827),(379,132505916866772),(380,1121523865061171383),(394,76473745668184817383571644),(395,12765628834750780792858),(408,968391031161798803),(409,8929061902373466046630),(414,1121502422369714342),(429,27808651550416138681237526),(430,119861331779735),(432,1121514518809747640),(433,623996742093032377856596476104),(441,9150422813659485626426),(442,1080984871345234064),(447,8929264565456209174663),(449,104576695564619044209549341),(450,16711885004),(459,74962292998031483535220909),(460,100616455315603),(465,72543260834744847966658703),(468,1022603762376493120289075970074),(472,74962293182682366792278184),(474,16980353224),(484,136355079839911),(485,856718285106733703785523937344),(487,15705358563),(488,1062978720112394410),(489,16242262243),(490,100949254004974105169363023),(491,2454431560583041301546289728946210),(492,2535600817311215543840439949131810),(499,16980115515),(509,118211594018951),(510,10671472667),(520,986380138286637190),(525,842269899086880907),(527,842264950210781318),(529,7822360836893427728552),(531,1085496718383513803),(541,1490975),(544,133055739748507),(550,98968060395688),(554,837769598330044584),(561,9298244509318241714380),(563,515043509754858294182025461899),(565,2535581007851665260734022372622370),(568,2535600816102142132265419658395682),(591,1089970077414260882),(615,3121521),(618,37783396497491139636985912),(619,3481969),(620,3547457),(623,3547409),(627,3547417),(629,3350811),(630,3547421),(634,1035908187906162790),(635,1860035030454681622),(637,133050705985670),(638,3449209),(639,1080944184179867760),(640,869297544769175725),(642,1116972981198831736),(643,15052993570294320398402),(645,1053922586415644778),(648,3088719),(651,3481935),(652,3514703),(656,3449175),(659,3383643),(660,3416411),(663,3514715),(665,136123913954124955811270482328714163101705),(666,1769553),(667,968376186144219182),(670,9150634525731381903510),(671,3449191),(672,3481959),(674,27808651554922487624187926),(676,32342381650910976496230442),(682,3383659),(683,309519165923766794971609792538),(690,1094475876803010707),(695,13423198254),(696,990879339733221515),(698,3416445),(703,810742502202261534),(705,810743601982406702),(714,684627416971264024),(724,309519165923762284772831928334),(725,10603675678),(734,12885426234),(737,1745104),(758,864771402066083904),(759,80273610948686),(761,963869287847886934),(764,6752292044734167334958),(769,15637946537),(771,864790096045736000),(775,8855306451275415355536),(778,824256600088977543),(854,14832836817),(855,3383655),(856,36574175475925936020848688),(857,36574286196931021798768688),(859,13872496542763753201752),(863,3023183),(865,7084337941660231131200),(866,12483739713),(868,968374535870169230),(869,1135043461982617785),(870,118211527385238),(871,309521583996834513706558095408),(872,1121528814205984944),(873,12885770304),(874,963850593868234838),(877,132504104665257),(879,12550848670),(880,106115422879917),(882,837749804301860922),(883,9298028310144627409052),(884,132504104689837),(885,12953493680),(886,3383639),(887,12886196283),(889,1040432130981970062),(890,26599578125322072902254606),(892,106115489980589),(893,139101174358189),(894,1040432131183337622),(895,4828247463051697865716831886419456869456289802),(897,8523265060698026549423),(898,9298028306845622304814),(899,1058442130840871051),(902,96217939001483),(906,1139547611231617208),(907,716150965162065966),(908,824241204979908742),(910,842269348257251467),(911,8523413693230698774662),(913,1085473625686343855),(915,3383631),(916,27506309415048039130251290),(917,31435871735624143372337174),(918,136902151168153),(919,132504104698029),(920,139104395731117),(923,13208413754460270542886),(924,12483674270),(925,5030631862443535406965795980623902),(927,9150670557827942449320),(929,1116994424628682904),(931,132506721845357),(932,9298244509318241452204),(936,1053944579265749130),(937,41875347299334766884662372359449338012),(938,76171218835662161023672476),(940,7121240445803803050014),(941,3481963),(942,103915594293390),(943,1085497268072218825),(944,72542670444344602361274512),(945,8006823787225169404044),(946,14020088508102268911676),(948,13577366650333239574576),(950,1094493471136735379),(954,12885917760),(957,1121515066820534441),(958,94018915647627),(961,3122240455364105195389349438561857214248787978),(962,106115221594291),(965,87421510361227),(967,1769677),(968,136353804820632),(969,10671513742),(970,106115221561517),(971,1802441),(973,14020088505352415838237),(974,119311374540934),(976,828762948898046099),(977,14765629585),(978,693282995252667918627511648273),(979,127007620407462),(982,8929206035155875692742),(983,120407194837134),(990,136903963369680),(991,8486331036855090659496),(993,869295345343209638),(994,1044962122311065769),(995,1121523315976364201),(997,11677810734),(1002,828762947153215635),(1003,16175038676),(1004,1121530462130938039),(1005,614076294787912180517957714055),(1009,1094477526137757862),(1011,1121502422705299632),(1012,8929061901822569136274),(1014,1139547610493149365),(1015,842273746773524627),(1016,1121529912375042229),(1018,14295613486),(1019,15237573616967099367498),(1022,1080992019110232241),(1024,136902151209143),(1025,130305081344173),(1026,100615985512595),(1027,9334921797191863697454),(1028,1139547609419415733),(1030,1135041812513890484),(1031,76171514204269013099806900),(1032,1121523863249158325),(1033,100615985504398),(1034,11678236718),(1037,13872496541112807530521),(1047,981904030141407378),(1050,8633913992245169733770),(1051,70729023428980979902234762),(1052,1896081971361939544),(1053,102815008792718),(1055,106115221594269),(1057,1049465169229701254),(1058,12550848566),(1061,9150670557827942441133),(1063,98416425255046),(1064,8633913992245169840270),(1065,1035946125889290374),(1066,1040432681274695830),(1067,788210208669253766),(1070,599232499111764944048062873743),(1071,477901983772133113061960728634),(1072,127008760782983),(1073,837768498281513018),(1076,828762947891486858),(1077,1089999768187879590),(1078,101167351980179),(1079,842269348727054478),(1080,13577312602188029493265),(1081,869293696008708231),(1082,70729134154481968390389898),(1084,6862977020473640075402),(1085,106114684657835),(1089,96217938968711),(1093,824254950485901447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1689675,get4 s1689675 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1689675 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fc2b481570b09 0x18740b68097012a 0x32c00981a70052 0x32e13b826d0c1a) (w 0x71404b883f0b05 0xa401a80cb0382 0x9dc136860d0026 0xa2c0f38752806b)) (q (w 0x5d43a940cb900e 0x7142c1883f006a 0x4c01481c1012e 0x9b4306822f0e72) (w 0x32a04cc09904ee 0x32e09e8211107e 0x9b43068035026e 0x9dc01480130e72))) (q (q (w 0xccc00b8299045e 0x183401a80cb02b2 0xa4009873904da 0x160a00bc277045e) (w 0xd406580170f2a 0x4c39c826d0c1a 0x5e11782770052 0x4de18982a90de9)) (q (w 0x184c08f80590e2e 0x21a4051853701d2 0x70c0ac8585040a 0x5c14581890b06) (w 0x32c30e86190022 0x9b430680350132 0x9dc01480130e72 0x55c2b44017845e)))) (q (q (q (w 0x6fc1fb8585012a 0x5c10d80970c42 0x183400981a70052 0x187401a861904da) (w 0x1b200bc2770132 0x284086802d0072 0x5641d780ed0f5e 0x160c13481c302c2)) (q (w 0xa2c25380cb0312 0x188c36787ca812b 0x18842b78797075a 0x1fd404a82090436) (w 0x4404c861d002e 0x1ce400981a70052 0x1864136860d045e 0x4aa00bc277006a))) (q (q (w 0x69201ac8690296 0x2f43ed409583f6 0x25e3778029045e 0x26605b80bd10ad) (w 0x4843c980bd001d 0x5f40cc8398801f 0xe642f7400f801e 0x17ba065c06b0332)) (q (w 0x32c0908793017a 0x4c014800f0626 0x2f42f6400f802e 0x6e40338121016e) (w 0x4c014826d001e 0xb341e1400f802e 0x162c0da807f0062 0xec05886590626))))) (q (q (q (q (w 0xc184811f0242 0x4c014826d00d2 0x20441c5403b802e 0x84411c828b082a) (w 0x1bcc17283490366 0x15408f80b10086 0x8bc09083c30782 0x1a418484490052)) (q (w 0x5c007803b0366 0x8440ff400f8026 0x15603381208077 0x844033c7030515) (w 0x6cc0d7857f0197 0x55e0e885d881db 0x6e42c083130b99 0x4c13c800f0dde))) (q (q (w 0x8ec39d400f802e 0x814101814303d2 0x21540078449034e 0x6cc0d7857f0422) (w 0x5c37782790026 0x4142e941618052 0x5820b6c2a30552 0x5b40b0c3590146)) (q (w 0x55e0ab820082db 0x176a0bac5d3029a 0x5f61fa83f70936 0x5a0c3c1d107a5) (w 0xa413c801301da 0x11ec2ec40ed8dde 0x174c1fb817d0bb6 0x6bc2bf821101da)))) (q (q (q (w 0xa400980170366 0x5b20bec6ef04f2 0x173400b80290022 0x11442a786ed04f2) (w 0x3c00981a702fa 0x65e0e8820082db 0x8441f0814302ad 0x5c0d981af0afe)) (q (w 0x1bbc01482790026 0x9f4119839482af 0x17541ec832505ae 0x12ac2ee846d0ba2) (w 0x128c40d83c7095a 0x2d40a1859307be 0x172c0e882030402 0x8440dc85810b7e))) (q (q (w 0x149c01481af0afe 0x173c0ab82a708de 0x6cc224841302da 0x1adc1ee80170dde) (w 0x442a984fd0bb6 0x69c228854f0d5e 0x17340be800f0026 0x2d613c85d904f2)) (q (w 0xb043d68441014d 0x1fc420a848106c2 0x1ef41bd82f90fb2 0xaa40b040a78422) (w 0xf7405a80a70b9e 0x11240148011045e 0x1bbc0d981af0afe 0x1bb413c85cd002e)))))) (q (q (q (q (q (w 0x69c0be84510a9e 0x8440ba800f0026 0x5c0d981af0afe 0x1bbc01482790026) (w 0x2d612d828a814f 0xb5c13e82330751 0x23c04480c50b9a 0x160400781a706ba)) (q (w 0x744100814b0372 0x6cc0d7857f0422 0x5c01486ef0026 0x10c410182790ba2) (w 0x11b425684ab0baa 0x8040a183df078e 0x2d42ee85d903a2 0x1abc27e848b08de))) (q (q (w 0xfdc228854f0aa6 0x69c00880ed0ba6 0x6bc2bf8211001e 0xa400980170366) (w 0x22613c85db0dde 0x112404480ab0515 0x6cc0d7857f0422 0xa413c8013002e)) (q (w 0x154a044c0a70dde 0x3442b408f9072 0x6bc0d988730016 0x69c00886b2814f) (w 0x1142055c00f0026 0x4c0d38011011e 0x3427a408f801e 0x6cc0d788730016)))) (q (q (q (w 0x69c00886b081db 0x3b20abc00f0026 0x32076c6610422 0x3428241618422) (w 0x84410d80070016 0x21e20b6c15f035e 0xa411785ed0296 0x22413680170d86)) (q (w 0xe943b286d282eb 0x3d42d8865d049a 0x5f62a8857501d2 0x5c01480950245) (w 0x5f43ba41b58112 0x6043618175036a 0xa410a8607002e 0x9b4044801302be))) (q (q (w 0xf44022812282fb 0xf9c33587690cc6 0x5d40c6800f034e 0x5c0c086c30de6) (w 0x57c01482150c0e 0x5f413680890026 0x22400b86c3012a 0xa410a86070302)) (q (w 0x116009826d02be 0xfca04ac7690cd5 0xdc02241758e3e 0x25201bc0290112) (w 0x1c9c333854f0946 0x4c0d3826d07aa 0x196413686d3001e 0x3b409180f10cba))))) (q (q (q (q (w 0x2dc01b8199029a 0x5b4334865b008a 0x4c014826d00c6 0x1f5201bc089002e) (w 0x9b432c4045816e 0x19ac23b80d0812b 0x199c1ac87690146 0x145439385210a9e)) (q (w 0x9b400882a907aa 0x5c00981a70052 0x33a068c00f0892 0x8140a58853004e) (w 0xa411780c10406 0x9e0448449002e 0x9c32d80d10da5 0x9b432e83dd012a))) (q (q (w 0x1a43be86f2804f 0x9c330814d10d2 0x22400b802904da 0x34607a811e804f) (w 0x12b40e5813d0665 0x6043a880430f16 0x224013822f032a 0xa400980170892)) (q (w 0xc0420e83e282fb 0x135c28b8541089e 0x50c05183590a46 0x1a407a81a50246) (w 0x5c00981a70022 0x6361548089001e 0x10440dac0b70245 0x7fe434812b0332)))) (q (q (q (w 0x7fc107c0050069 0x1bcc0c6866083ff 0x1b2432d865902fa 0x9c0ff806901ea) (w 0x22400b80290026 0x9c258826d0cc6 0x9e01b826d0cd2 0x22400b806901a1)) (q (w 0x216042803481a3 0x2240d9803701a2 0x4c00b8027035e 0x21401440d18052) (w 0x6cc0d780370112 0x2160098017004e 0x2c02b80670829 0x4c0d98085035e))) (q (q (w 0x5c2248027006e 0xb2c40840578052 0x2c02b81070516 0x6bc01b802904f2) (w 0x4c00b80270366 0x12ac1e74057810a 0xc94353806788da 0x38c35583a50a8a)) (q (w 0x1c0c0f981e704b6 0x4441f828b0b76 0x34434880a3006e 0x22401480c10d0e) (w 0x2140d780570016 0x4c00b80270366 0x2c0e886a680af 0x9c0d98085035e))))))) (q (q (q (q (q (q (w 0x15c1018013002e 0x2a068c0370052 0x80c06880cf03d2 0x6cc0428057040a) (w 0xa401b8027035e 0x9e22480170026 0x5c01bc0690241 0x113410340578112)) (q (w 0x55c1fb80ed029a 0x9c014826d0412 0x4c00b81b3035e 0x6640228122810b) (w 0xa40428205006a 0x11600980170112 0x21610281990241 0xa402b80450422))) (q (q (w 0x11600b80130112 0x5c00980850051 0x53433040578112 0x55c0f283f7040e) (w 0x824057815f045a 0xa4136804500ae 0x9c24380170026 0x72c021878a808b)) (q (w 0x8b40fd813f034a 0x121c224801302be 0x5c36180b1004e 0x11405b80bd0bda) (w 0x15e13680890052 0x20e04183d30265 0x58c0ee846907d9 0x4c1178083027a)))) (q (q (q (w 0x69402b82010892 0x1c1c3618027090e 0x11405b80bd0bda 0x9b400b80290112) (w 0xaa427b854e80af 0x19841fb865908a2 0x4c0d3801100ae 0x196c01380a3001e)) (q (w 0x22401480450182 0x11b4333405784da 0xd5c1ef8325078e 0x11442a786ed0d5e) (w 0x198405583f708de 0x15c0a1814d03fa 0x69c13680110cb6 0x9c00780170026))) (q (q (w 0xa402280c10146 0x11b433c40578112 0x50c15483df078e 0xc94357802903fa) (w 0x153c376835906ae 0x11bc00880450146 0x12fa041c027011e 0x1a2c15283a508d6)) (q (w 0x96c07a8675017e 0xa2c08f85b50486 0x17dc40d80a7107e 0x78404185a109ea) (w 0x9c04781570682 0x22405e80b70162 0x4c0a6819900ae 0x15d401481fb002e))))) (q (q (q (q (w 0xa542a984fd0aa2 0x153c376835906ae 0x20e00880450146 0xe9425e83d9097d) (w 0x96c07a80bf0d16 0xa2c08f85b50486 0x13d42fb80a7107e 0x20c1fb83ff0802)) (q (w 0x15d41ab8359052a 0x442a785510dda 0x2f405b80a3004e 0x5340cc80570112) (w 0x1140fd80170026 0xd4404e40838052 0x98412d84cb03ea 0x121c23783d90176))) (q (q (w 0x19bc217840107fe 0x1a6a042c3f70bee 0xb84345408f8946 0x11c434b832707a2) (w 0x17dc337842f0ed2 0x23c05d409d87ee 0x77c1fb8487013a 0x11c41d084bc811f)) (q (w 0x96c07a80bb0d16 0xa2c08f85b50486 0xd5c28f8575107e 0x29c0ef8085011e) (w 0xfdc27a866f0bee 0x440418451089e 0x9c243800f034e 0x2f405b80b10146)))) (q (q (q (w 0x5340cc80570112 0x7ec00b8013032a 0x20e022802903fa 0x19f415383d90f35) (w 0x96c07a86730d12 0xa2c08f85b30486 0x1abc2ba8737107e 0x55c2a78551041a)) (q (w 0x19fc05583f708a2 0x1b542cf85f10cda 0x5340fd80830be6 0x3c0d381430332) (w 0x2f405b80b1004e 0x22401480450182 0x5c02b81b3035e 0x13c1ac40838026))) (q (q (w 0x30405180110d0a 0x1bb40448029008a 0x4c0d384510a9e 0x82410081d1001e) (w 0x20c014802702ae 0x15c0d981af089a 0x8241008013002e 0x20c014802702ae)) (q (w 0x1c1c0c3800a801f 0x11240078133006a 0x22402280b7090e 0x5c02b81b3035e) (w 0x55c10482010026 0x3e0418029004e 0x6cc0d787850015 0x4c076820100ae)))))) (q (q (q (q (q (w 0x2f427a808304da 0x22400b8045016e 0x9c00783f70052 0x8440cb83d2801f) (w 0x4cc098800b0e0e 0x6bc0d98083001e 0x11405b80bd00ae 0x11240448027090e)) (q (w 0x3e00b80130052 0x1b240e883d302e9 0x69410880430402 0xc03487070016) (w 0x8444394027829a 0x1160dd84ff006a 0x9c022816110d1 0x9e0a681af0366))) (q (q (w 0x81c04b80b70271 0xa443481e5042a 0x19940db81b10c0e 0x9b40098017001e) (w 0x1e9c1598104808b 0x1d7a027c14d08ae 0x148c3ad8421085e 0x4415182b306b2)) (q (w 0x1b2432d800f0cca 0x109202bc26d0052 0x19742aa808385ae 0xfd424884ad0ac2) (w 0x198c0088057020a 0x5d41e3816b0e0e 0x28c10a86690412 0x794103804f0cb2)))) (q (q (q (w 0x1b240db81b10c0e 0xc03481a50086 0x9c332814d008a 0x4c00b800f04da) (w 0xf4c0e882010052 0x69402186c902ea 0x11400180690e0e 0x19940d881b70c0e)) (q (w 0xa4136814d004e 0x9e00780170026 0x13e22c82ff08c5 0x198c027830907a9) (w 0x128c256865d0956 0xd641fa85230a2e 0x654051872b0092 0x17b410082030286))) (q (q (w 0x181c008856503a2 0xaa400981b70362 0x3c33280170cb2 0x1b2432d80270cc2) (w 0x9b4333826d0052 0xf5418483628093 0xce432e829d053e 0x145c23684a3095a)) (q (w 0x2dc1ac85230cce 0x198c1e781230146 0x198432c82a90022 0x794364865b004e) (w 0xa4024821503de 0x19940db81b10c0e 0x9b40098017001e 0x2640fd8706809f))))) (q (q (q (q (w 0x5c024804f0246 0xc2421340498052 0x148c1fa85170602 0x196415483590e56) (w 0x199400887070286 0x1b2432d8017001e 0xb4409180a30052 0x13e13680270cc2)) (q (w 0x12b417182ef05e5 0xaa4395866707ea 0x196c00786650022 0x50c02780a30d92) (w 0x5c04c8047034a 0x9c33080490246 0x9b432c802904da 0x1260318202808f))) (q (q (w 0x73c2b281ef00cd 0xa442b86670126 0x6dc0d88607004e 0x4c00b800f0cca) (w 0x1ca2027c04704da 0xf3c16b846d064a 0x196c15484ab0cc6 0x744101804903de)) (q (w 0x9c33080290022 0x19940db81b10c0e 0x9b40098017001e 0x13c07a865d0cce) (w 0x25402380db04da 0xf2c237846c809f 0x19ac12683a5097a 0x15d41f183c70946)))) (q (q (q (w 0x7f433385410a52 0x16c4291851f0286 0xaa41ac81a50cba 0x196c02180f501d2) (w 0x13c05180c10132 0xa40088047012a 0x9b400b80270cc2 0x2dc0e78206808f)) (q (w 0xa402386c30332 0x19940db81b10c0e 0x9b40098017001e 0xc0a58044808f) (w 0x11600b8029008e 0xea023c70d002d 0x2dc01dc00d039e 0x47c035819909fe))) (q (q (w 0x6cc0d78029008e 0x4c00b80450376 0xec27f4047801e 0x6bc03581990232) (w 0x1a8201dc1bb0366 0x29c10884ff0aca 0x3c0dd80470076 0x1140148013002e)) (q (w 0xec0538211041e 0x4c00b80450052 0xdc01dc047001e 0xba43c14037802e) (w 0x12f425f83930912 0x33c35286a3074a 0xa2c12181f304b6 0x147c27385290aea)))))))) (q (q (q (q (q (q (q (w 0xaa41ac872b0a4a 0x2c406085a30d06 0x16dc0a180370146 0x3a410881a50d1a) (w 0x1a4005804301ea 0x11c06d803b0066 0x19c434986990cee 0x6bc0d9858f0bfa)) (q (w 0x9c02281b90376 0x5c00980290022 0x1d643774011801e 0x4c00b800f0022) (w 0x462d5800f84f2 0xe5a009c6df0445 0xa3421d80510436 0xc200bc1bb051e))) (q (q (w 0x5c0084027859e 0xa60e08266802f 0xde004808b02ed 0x187a01dc4b307a5) (w 0x1ce425785d904fe 0xaa43954017802e 0x3424f404386e2 0x1140d786e0808b)) (q (w 0x20541088217095e 0x2c0068130808f 0x534099404f800e 0x15e0e6844c80a3) (w 0x19e005800d0255 0x19e2042c1af0a01 0x1da2044c5910626 0x812045c765099e)))) (q (q (q (w 0x15c101408f8046 0xfca010c021028e 0x7401640938076 0xdec1c480c4805b) (w 0x75c0e68482812b 0x266189808a812f 0x15a03cc0790e91 0x27610182050292)) (q (w 0x103c053c80f05f1 0x126c40684a08157 0x2fe06088548177 0x1c005800d0b29) (w 0x2c003850a81a3 0x1c09640e3801a 0x3c30540f5801a 0x34251849e820b))) (q (q (w 0xa2c12d825f020f 0x103c261849a8233 0x126a08cc1190516 0x9ec312412d88ee) (w 0xed41df4139801e 0xa1422d840d092e 0x125c18a41478232 0x11620abc493081a)) (q (w 0x58624c84cb0776 0x58424a84c1077d 0x46608c814702ae 0x126423e84c705ed) (w 0x51e08c843f070a 0x103422983b50789 0x46421f8385028e 0x171c05286448233))))) (q (q (q (q (w 0xd2c36540a58b36 0x55e1398010828f 0xa320b0c27f0021 0x11cc0a04177837e) (w 0x5f6201849a8283 0x1d1a0c3c3890939 0x3c322418d87ea 0x65e0d68870832b)) (q (w 0x210a0e5c225107d 0x8dc42741cf803a 0x53442a8201007e 0x78601f883683bb) (w 0x1c5409682cb0ff9 0x1054165849c83d3 0x1f120f7c7ed08fe 0xc7c22f416782ce))) (q (q (w 0x7ac10041f5880a 0x51419941ff83ce 0x35e06b845a841b 0x86c20181bb0f7d) (w 0x6440c486d0841f 0x88e1a78096843f 0x80207ac00b01e9 0x524199422d8256)) (q (w 0x8c620184a0845f 0x362119c0570f7d 0x4bc11640d9805e 0x8b604b849c825f) (w 0x600084e901c9 0x2c003800d09fd 0x116c0c88748846f 0x9260c8845a8473)))) (q (q (q (w 0x412125c18101e9 0xc0a09cc0c90272 0x94c0bb424d8a22 0x5de12f817684b7) (w 0x5640b187e3014d 0x1b6a130c217027a 0x7fc1994263842e 0x4441a8809e84cb)) (q (w 0x544062409f8216 0x42e3df82010406 0xd92088c1bf050d 0x97408842678696) (w 0xa2c12c80cc84db 0xb341b340cd84da 0x10b200cc0310032 0x116c1f2807d0082))) (q (q (w 0x2c0298171087a 0xcc41504031838e 0x117422d83190792 0xc4095800d087a) (w 0x8440a881f50032 0x54438c4019838e 0x4f411740318fd2 0x14e12880448083)) (q (w 0x1f610d80290465 0xa2409e81490585 0x2aa0b8c217038a 0xa22055c217027a) (w 0x101c3a441f5846a 0xcf209dc13b038a 0x1e72095c00d0256 0x1e82117c02306be)))))) (q (q (q (q (q (w 0x26c19940ad815a 0x744226409b8f7e 0x8d6007864a8467 0xfb2136c00f0ca5) (w 0x442139c14902c6 0x217c145411184a6 0x3c3284275907e 0x9ce234827284ef)) (q (w 0x4be097815110d1 0xa3210ec0610439 0x1b2124c1c10492 0x54c1cc406d807a) (w 0xf407c4153800a 0x9e612e872e81f3 0x30408e806d0241 0x54c42e812080db))) (q (q (w 0x2dc27d427b8182 0x81c11e8122850f 0x9a149c15110c2 0x304024402782d2) (w 0xde04680368093 0x2aa046c40f041d 0x58402340ab8232 0x1c61a28070808f)) (q (w 0x29a08cc1290281 0xf6c08c40a78436 0x4a610880448233 0x1c620a0c0530515) (w 0x45408e829301e6 0x2f414341698182 0x183c128816e841f 0x7220b7c28b051e)))) (q (q (q (w 0x3f404f828d0316 0x84410b80eb04aa 0x5dc022409f8432 0x66e0e1819a8317) (w 0x21b205ac2110169 0x48413d885d042e 0xb438c41c38182 0x474090803d10da)) (q (w 0x9fc2ec42558182 0x4be436812e84f7 0x9fe1e185c30715 0x5bc04f82990646) (w 0x64c3b08791096a 0xd342b88134813f 0x4d61df87970716 0x9da143c3730c89))) (q (q (w 0x4440a0409f813e 0x27c12d819b0252 0x48403d828e813f 0x1ee05882190142) (w 0x44632383a50b5d 0x50204fc09f04ed 0x1ec01741298252 0x3540508121002a)) (q (w 0x4a200ac2630162 0x482017c2630dd2 0x9da016c0bd005a 0x9fa04fc09f005e) (w 0x2861e184610596 0x11206ac19b0089 0x27c0b04129842e 0x5061298052813f))))) (q (q (q (q (w 0x1134003800b0255 0x62412882610017 0x4f40b180a68257 0x1c00680cc84b7) (w 0x1fa003c2690666 0x74c3d182fd00de 0x9c085800900e6 0x12741c0872d0936)) (q (w 0x6143c540098436 0x2443684fb03a6 0x12740a884090702 0x7cc0ff87bf0936) (w 0x1cb4307800703ce 0x200409581890326 0x27c10d828f04b6 0x7cc046849a800f))) (q (q (w 0x26a004c21b03ce 0x1c00480a70806 0x2004147812b04b6 0x1e0c9809f0436) (w 0x1e00384a904ed 0x218a013c2170515 0x1ce108806f801e 0x193432382d50c85)) (q (w 0x162432784ad001e 0x3c32a84ab001e 0x12bc0d38073037e 0x1c013828d0516) (w 0x8440e0806e80e7 0x1cc257828b051a 0x4d2013c007004e 0x1ce43b2802d073e)))) (q (q (q (w 0x10c412385510aea 0x3c12186550c9a 0x4f413481a7046a 0x1f0c13681d90312) (w 0x1c14284af02b2 0x1f0c13980270326 0x193a016c00702b2 0x1d840b04073801e)) (q (w 0x12bc0cd8073005a 0x9fa016c193000e 0x44414c808b0612 0x1ec0b0407f8caa) (w 0x193412c84ad00fe 0x6240d3824310c6 0x3c0038027095e 0x64c142802d0c1e))) (q (q (w 0x1c2578073004e 0x1fa016c0070956 0x193c03dc243095a 0x218c12e82190c9a) (w 0xa3c25786eb042e 0x1fe0038027005a 0x12b42ba81110ec9 0x195410484910ac6)) (q (w 0x46416b87f6811b 0x1d9426a86430ae6 0x82425686470222 0x6a404683f70caa) (w 0xdcc0bd825d00fe 0x194c32788630c9a 0x85c37582430c8a 0xb414784af0432))))))) (q (q (q (q (q (q (w 0xb60078007004e 0x1fe1e187630101 0xb600384ab0059 0x1d43d280df0a65) (w 0x137c27384ed00ee 0x17c16b83030a36 0x9fc09283090c86 0x194c322859b06e6)) (q (w 0x1d62f386410c92 0x44403a801502c1 0x12b405182910c8e 0x96410187bf0b5e) (w 0x218c2c481df03a2 0xa3c0d38189038e 0x193432a80270486 0xb413184af0956))) (q (q (w 0x124200ac193000e 0x191c1fa82d7049a 0x190c02f84ad0492 0x28418483210b12) (w 0xa1443183730322 0x5410482110432 0x9c32286530c9a 0xb413184af0956)) (q (w 0x1c251800f000e 0x562598276800f 0x41412882530b05 0xb603c873e804f) (w 0xa3414782530251 0x6cc02940758dd6 0x46c301813280a7 0x1de259814d07a6)))) (q (q (q (w 0x6cc02880cb009d 0x1c30f4079835e 0x17cc1b886ce8103 0x38c38280d1046e) (w 0x824108816d01da 0x69c140828b0966 0x6cc0a081af0366 0x187a040c0070102)) (q (w 0x1de003808100ee 0x1c013819b02dd 0x112040c2190516 0x62412880810366) (w 0x1d403b82190516 0x9c048404584ee 0x1d63758226804f 0x9e13180270376))) (q (q (w 0x1ba414683970209 0x1c02280270382 0x50c0218642808b 0x2940e883f70402) (w 0x193c431864b0b36 0x1ea021c00f0c8a 0x1934147828b034e 0x21c22540778956)) (q (w 0x15d426b82430eca 0x69c2b18569051a 0xfdc21886cf0922 0x10c436827480f7) (w 0xa3c03b81b3035e 0x1954329807b0412 0x12ac32682870c9e 0x12bc082800f0c96))))) (q (q (q (q (w 0x218a021c007008a 0xa340cf82170306 0x1e40a681dd0dd6 0x12bc082800f0086) (w 0x1be2021c007008a 0xfc43a407784ba 0x1e403dc14d051a 0x20bc14e80d88103)) (q (w 0x185423684ad0672 0x7cc0e881f1015a 0xa3c0dc81b30516 0x6cc0d7806f0432) (w 0xf3c0218219051e 0x12bc08284ab0102 0xb2021c045000e 0x6ec39187550762))) (q (q (w 0x89c401873e810f 0x6ec0438211042e 0xb40ae81e0811b 0x9e4046402d8e92) (w 0x12bc08281bb005a 0x11402184ab000e 0x4140dd807a811b 0x12ac003808d095e)) (q (w 0xb2021c0450086 0x6ec391808704ba 0x11625584af020a 0x1ee021825502c1) (w 0x1ec043c063008d 0xcea03dc61f0086 0x18415a80f700e2 0x304090811d022a)))) (q (q (q (w 0x12bc03d40618086 0x52c03482c680e3 0x18c0ea8205006a 0xa3a03dc0c10092) (w 0x1c4042828b00a6 0x11e2578061008e 0x14e0d781b300dd 0x1ce2030c04704ed)) (q (w 0x95439c407180c6 0x12fc2568110810b 0x214029828e811b 0x190a048c043008e) (w 0x20fc32385af0706 0x69c123854f0a4e 0x149c06e409f8862 0x2342368573064a))) (q (q (w 0x90c12c81f30b5e 0x191c008809f0512 0x2440e884ad0092 0x19342188061079e) (w 0x10c023800f0caa 0x11c0398047046a 0x1261b585348023 0x11c021805300e1)) (q (w 0x232029c0110422 0x184146824304ba 0x844431843100a6 0x14e0238011042e) (w 0x13f422580490921 0x14c2bd857909ae 0x10c41fb80110412 0x3c3264011801e)))))) (q (q (q (q (q (w 0x1952008c0470022 0x8d40238011001e 0x9b40238073008e 0xc8c1e14011808e) (w 0x442558060808f 0x12609e820c8023 0x14e12e81af0511 0x11a020c2170081)) (q (w 0xfbc157835f0f1e 0x183c0a48163013a 0x354145828f0312 0xa2c128828f0312) (w 0x10c00884b307a6 0x11c13d8104808f 0x21c023c04304aa 0x3c425b40618086))) (q (q (w 0x30408e806d043a 0x184038408786fe 0xfea023c043008e 0x1601e80050426) (w 0xda41f4814708d9 0xcdc1cc876d03b2 0x48401e80050e32 0x212002c0c1023a)) (q (w 0x10c02384af00e2 0x85c0d981dc808f 0x10ac03c819e80c3 0x534030805107a6) (w 0x202038c0470022 0x14403883cd095e 0x46008804700c2 0x42023c37f00d9)))) (q (q (q (w 0x84441f402f805e 0x70c00b801080db 0x5a2017c043005e 0xe62038c4b307a6) (w 0x21c02380310032 0x48410c803d00e2 0x5c40608255023a 0x44021802f002e)) (q (w 0x54c25680f88033 0x5c060811d0242 0x98c00c84af0086 0x1b4037402f8022) (w 0x12bc131802f04f2 0x2182017c0110032 0xf413c8719009e 0x484108800501ce))) (q (q (w 0x4ec0608255023a 0xbc25780170956 0x1600880430032 0x64c00886e9004d) (w 0x85c0244017800a 0x1cfc40180268033 0x6ec0c980170032 0x11b200bc011000a)) (q (w 0x1b34150832f04ce 0x7ec0fb853d08be 0x85c4258443009a 0x12bc02283cf005a) (w 0x64c02180170956 0x5e00880050376 0x774108887b044d 0x5c0a6819f00c2))))) (q (q (q (q (w 0x1600880050376 0x70c39c40118952 0x128c0088105000e 0x6cc1474011800a) (w 0x2d415e8106802f 0x4600280110df6 0x1c05a818b008d 0x440208005020a)) (q (w 0x128c00284a90e72 0x640284007800a 0x1c25184a907a6 0x660028011094a) (w 0x6ec0258731044d 0x642518171000e 0x952002c0050022 0x5140cf400780c6))) (q (q (w 0x2f44414011836e 0x9e25786848033 0x1d92016c1ad0115 0x9c0ca402f849e) (w 0xb6127802c8063 0xf62cd81270b5d 0x43a021c1c5021d 0xb2022c2290ef6)) (q (w 0x57c0f4402d8626 0x6e00d888a808f 0xc3402d805d02c9 0xaa416b83d5060e) (w 0x96012808e8093 0x68200ec01d02a9 0xda026c19f039e 0x31400682510e46)))) (q (q (q (w 0x15c101833d0042 0x3610d80290156 0x60400d803b02e9 0x53442a81dd0666) (w 0x8625986508037 0xfca014c00f0b79 0x21bc0914037829a 0x13e0e983c08077)) (q (w 0x2042028c1570051 0x740cf405783d6 0x2034118401d8342 0xc2c283405b82fa) (w 0x12bc3504061861e 0x1be43086f280db 0x86c400812b051d 0xdec0c380c480e3))) (q (q (w 0x20612d81f480f3 0x105414e82cb0459 0x2160e681d70176 0x440cf81b10899) (w 0xdd404b4011839a 0x6c1bd849d0446 0x7340eb844d010a 0x7f40b981f90022)) (q (w 0x7540eb84fa8037 0x1f6055807c810f 0x212045c1f903e9 0x22c254825b0126) (w 0x2f40fe81d7001a 0x21c01180c30166 0x21c05e805103f2 0x460b98010801b))))))))) (q (q (q (q (q (q (q (w 0xa203cc0790939 0x1f430f808784e2 0x16c00681fd0022 0x12a40eb81f9039a) (w 0x12a40ba80848023 0x4400181fd03f2 0x20202dc00d0182 0x75c1e9805b03f2)) (q (w 0x12a405d405b8952 0x58c254801a80fb 0x1e2c0fe8173033a 0xf5200dc00d01e6) (w 0x164404481970d7e 0x19e434786a10cce 0x3cc3c5869b0d3e 0x4402d807d07ea))) (q (q (w 0x75c0e681f9001a 0x3041e9800302ea 0x2060eb81fd001a 0x16402f801b0c25) (w 0xc4c2a787270606 0x19f42c682d7032e 0x1a04341865b0ce6 0x16c03e83f50102)) (q (w 0x7e40e681d70f16 0x3407980c10022 0xefa008c4b50966 0x75403c80950446) (w 0x44006800303f2 0x12a4038400d8952 0x56402383328023 0x11e23486fc8037)))) (q (q (q (w 0x5d4001886110f1 0x6e4147405b829a 0x190c257867880e3 0x6240334079801e) (w 0x8ca033c19b051e 0x200414782650312 0x1f619e821b0336 0x66c0bb80b50899)) (q (w 0x2d403388008103 0x130c11d40678436 0x8440ff828a810b 0x22e0dd828e8113) (w 0x812046c0110009 0x3610d833d001a 0x1e2047c0bd0245 0x42403c409183da))) (q (q (w 0x1f6008807c8127 0x1e204ac27d00f1 0x107c02840978b52 0x1960328078813b) (w 0x7ba033c06700f9 0x1d74146407d842a 0x86c00d409f835e 0x44a00dc13d000a)) (q (w 0x4b402040a18436 0x106002821b0816 0x6a005c00b0009 0x12c050401b8082) (w 0x4fc08940a1800a 0x36002800d0436 0x1f40e8822f10d5 0x81419e813d1012))))) (q (q (q (q (w 0x119a052c0050436 0x4bc211838505fa 0x443968739009e 0x1f641c080570596) (w 0xa3c0c4800b03e6 0x183c00288010436 0x2240f9823b019e 0x86c14781890016)) (q (w 0x4da02bc0051002 0x1624325864500be 0x11943e38073001e 0xcf4102849b0146) (w 0x58c082836b06f6 0xaf4022815904b6 0x4414780570336 0x46002821b00f2))) (q (q (w 0x1f9c12b80850141 0x11600280110436 0x1f400582df0135 0x1410d81e90036) (w 0x11600880450952 0x86c0a880670c1d 0x23400d8045000a 0x2040e440578022)) (q (w 0x1402b833d001a 0x36008808d0036 0x53400584a50149 0x23400d800d05be) (w 0x11400880050436 0x97c020800a801b 0x343f3804b04ae 0x1410d8011008a)))) (q (q (q (w 0x624004800a801b 0x86c4008043051e 0x194a002c00d000a 0x4a004c59b0416) (w 0x1952005c051000a 0x3612285af049e 0x142008c46f02f9 0x6ac2c4401380c6)) (q (w 0x210c01f401b801e 0x60c0bc80d70006 0x1c8c0dd82c9003a 0xbd417d84608007) (w 0x106257800c803b 0x7c011803b06fd 0xee0a6803702ea 0xa4137884501a5))) (q (q (w 0x24008864e8087 0xa0c01784bd0412 0x15342aa84d90ae6 0x16bc088803d0106) (w 0x1bcc0b581730c9a 0xfc0348041034e 0xe3405e80b10262 0x3fc1e38079001e)) (q (w 0x12e4005814d07a6 0x2601483d3008e 0x3c00483cd0041 0x12bc11040098086) (w 0x21c00480118c3e 0x4604380108013 0x59c07a81d10df9 0x16c012806f0046)))))) (q (q (q (q (q (w 0x8601b814d02ea 0x92a009c013017d 0x59c0d186fd03ca 0x94037801f0046) (w 0x53401b801302ea 0x2c02180090022 0xf4c009803a8013 0x8e25984af003f)) (q (w 0x96098806b1069 0x17432781bd0b11 0xaac180830700c2 0xc5c072800109d6) (w 0xcac2a585190a5e 0x5ac2a48083064e 0x9401980690de6 0xb5c07f8021078e))) (q (q (w 0x45c03c864d003e 0x190432485e7029a 0x60098195001e 0x432883cd0041) (w 0x3ec00780130046 0x10c004800b0022 0x43401c85f88003 0x1fd441d80b9023a)) (q (w 0x4e043822101d6 0x47c386806b0dc9 0x3a400c86e4803f 0x8c1cc801f0033) (w 0x41cf8013029a 0x2c00780090086 0x39c00780188003 0x23c37240098016)))) (q (q (q (w 0x24007800b036a 0x1ac07e86e48027 0x1b14007800b0026 0x1b14004870d0052) (w 0x20ea004c0290016 0x2f427d401380d2 0x474107800a8033 0x4c00580eb095e)) (q (w 0x22009c00b0012 0x1a6a004c0130192 0xd6a009c4af0002 0xf82010c0930056) (w 0x50c0cc84bf031a 0x1fbc03685750a7e 0x13ec01685130a2a 0x1640358591060e))) (q (q (w 0x1e438e812300aa 0xb72011c24f0016 0xd64105843506de 0x148414184bf097a) (w 0x144c28a84d90aea 0xc4402440258a36 0x9ac0ef802507aa 0x16440fe82410eba)) (q (w 0x106c3c581a5034e 0x2f427d806902e6 0x180401180a3016e 0x8414a83270d2a) (w 0x2425c800b05ae 0x49c12783a5095e 0x1e400982a90052 0x4e25984af0d3e))))) (q (q (q (q (w 0x86005807b004d 0x242d280130b71 0x8400580b9095e 0x81c0a5809c8027) (w 0x3bc079823d0032 0x76c00584af0026 0xf5c16e4013895e 0x78c175817f0572)) (q (w 0xf8425f84bd0686 0x15cc080810307aa 0x149c27685170a82 0xaa418b85310a5a) (w 0x201400f401980f2 0x50c02c8850803f 0x193416b80190122 0x7c06d86510956))) (q (q (w 0x16bc32085e7007a 0x24006838d0222 0x2c00381950552 0x192c01486c50972) (w 0x1e400780010026 0xd403488128003 0x9dc36280af0aca 0xa400580130002)) (q (w 0x1409c40018022 0x12ac00a40078002 0x8fc1a784988013 0x1bfc2be400d877e) (w 0x6c2ab876501c2 0x7403f80118c9e 0x19242f380790d5a 0x824004864d0c82)))) (q (q (q (w 0x166c03180310152 0x4442d78625015e 0xb9c1b5818f0486 0x6bc146800d070a) (w 0x8a4112845500ee 0x40058007000a 0x4e00784b9071a 0x4c02787d70021)) (q (w 0xdac1c0838505ce 0x19242f38079001a 0x824004864d0c82 0x166c03180310152) (w 0x4442d78625015e 0x90c1c6800f00ee 0x6bc25c800b051a 0x1c114822508aa))) (q (q (w 0x132006c001000a 0x27a008c183043e 0x1e3c1e180110746 0xa3414c800d092e) (w 0x12e4005838d00ee 0x8a41128455035e 0x360008007000a 0x12e409f80530dcd)) (q (w 0x460068001000e 0x4e002801708a9 0x6c0d382430131 0x1e4038828f0516) (w 0x1c00680090c9a 0x72c088800f0002 0x3c1c680110026 0x5600680070002))))))) (q (q (q (q (w 0x193c0dd82390e45 0x1c00784b9002a 0x5600680010012 0xe00284030005) (w 0x6e412180990b11 0x444147828b034e 0x193c00880130396 0xe3400680150006)) (q (w 0x1c00084b900f2 0xe00780090c9a 0xe4a006c28f0001 0x149c41f811107fa) (w 0x25c3b480590a9e 0x6e443185890626 0x340d381b3035e 0x1c000800b071a))) (q (q (w 0x3c004864d05ae 0x22c327400d80f2 0x3c0008007001a 0x6ec0ad8074801b) (w 0x56c375822a8023 0x1405780070012 0x4e00680030002 0x1e4c0d2814f018d)) (q (w 0x25402c816b0242 0x69c0dc8589012e 0x10c4032864b0026 0x166c05480110c9e) (w 0x2bc3a18031050e 0x194c006820900c6 0x3c312864d0006 0x1c00080050016)))) (q (q (w 0x1406480038012 0x12a434786a90002 0x60078651096a 0x12b40004005895e) (w 0x62518000800f 0x3c32380030ca9 0x280070002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h57 h80 h97 h103 h112 h114 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1689675 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1389 u95 95) u123 123),Z2665,(R Z4011 u57 57)⟩,⟨(R Z403 u80 80),Z1606,Z3007,Z4119⟩,⟨Z694,(R (R Z1979 u47 47) u55 55),Z3632,Z694⟩,⟨(R u82 Z1103 82),(R u112 Z2261 112),Z3897,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1430,(R (R Z2722 u55 55) u61 61),Z4032⟩,⟨(R Z510 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3122 u123 123) u128 128),(R Z4162 u57 57)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u112 Z2057 112),Z3719,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2336,Z3934,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1494 u95 95),Z2794,Z4051⟩,⟨Z557,(R u98 Z1828 98),(R u125 Z3209 125),Z557⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z2125 34),Z3789,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1223,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3962,Z1223⟩⟩,⟨⟨Z328,Z1542,(R Z2911 u128 128),Z4073⟩,⟨Z627,Z1898,Z3433,Z627⟩,⟨(R u82 Z1008 82),(R (R Z2217 u111 111) u123 123),Z3858,(R u82 Z1008 82)⟩,⟨(R u18 Z1303 18),(R (R Z2619 u55 55) u59 59),Z3982,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1394,Z2681,Z4017⟩,⟨(R u65 Z437 65),(R (R Z1654 u95 95) u128 128),Z3086,Z4123⟩,⟨Z716,Z2011,Z3644,Z716⟩,⟨(R u82 Z1113 82),(R u112 Z2268 112),Z3902,(R u82 Z1113 82)⟩⟩,⟨⟨Z146,Z1438,(R u125 Z2735 125),Z4036⟩,⟨Z522,Z1763,(R u127 (R u125 Z3154 125) 127),(R Z4166 u57 57)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2068,Z3735,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1189,(R u112 Z2356 112),Z3942,Z1189⟩⟩,⟨⟨Z244,Z1507,Z2859,Z4057⟩,⟨Z565,(R u98 Z1838 98),Z3222,Z565⟩,⟨Z952,(R u98 Z2154 98),Z3806,Z952⟩,⟨Z1231,(R Z2512 u57 57),Z3966,Z1231⟩⟩,⟨⟨Z340,Z1551,(R u125 Z2956 125),Z4077⟩,⟨Z646,(R u34 Z1911 34),Z3445,Z646⟩,⟨(R u82 Z1012 82),(R (R Z2222 u111 111) u123 123),Z3862,(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),Z2636,Z3986,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1421,Z2693,(R Z4022 u103 103)⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),(R (R Z3096 u59 59) u64 64),Z4131⟩,⟨(R Z721 u80 80),Z2018,Z3680,(R Z721 u80 80)⟩,⟨(R u82 Z1120 82),(R (R Z2299 u47 47) u61 61),(R Z3915 u57 57),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u31 Z1449 31),Z2755,Z4042⟩,⟨Z544,Z1792,(R u127 (R u125 Z3164 125) 127),Z544⟩,⟨(R u82 (R u65 Z866 65) 82),Z2094,Z3741,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1212,(R u112 Z2367 112),Z3946,Z1212⟩⟩,⟨⟨Z263,Z1527,(R (R Z2884 u55 55) u64 64),(R Z4062 u57 57)⟩,⟨(R Z612 u80 80),Z1852,Z3321,(R Z612 u80 80)⟩,⟨Z963,(R u98 Z2161 98),Z3827,Z963⟩,⟨Z1265,(R (R Z2538 u97 97) u114 114),Z3971,Z1265⟩⟩,⟨⟨Z353,(R u63 (R u31 Z1562 31) 63),Z2977,Z4095⟩,⟨Z657,(R u98 Z1936 98),Z3488,Z657⟩,⟨Z1059,Z2233,Z3868,Z1059⟩,⟨(R u82 Z1331 82),(R (R Z2645 u119 119) u123 123),Z3995,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1426,(R Z2699 u114 114),Z4028⟩,⟨Z472,(R u34 (R Z1729 u2 2) 34),(R (R Z3118 u123 123) u128 128),Z4154⟩,⟨Z761,Z2053,Z3686,Z761⟩,⟨Z1161,Z2309,Z3923,Z1161⟩⟩,⟨⟨(R u65 Z221 65),(R u125 Z1482 125),Z2768,(R Z4047 u57 57)⟩,⟨Z551,(R u34 Z1811 34),Z3177,Z551⟩,⟨(R u82 Z903 82),(R Z2112 u97 97),Z3773,(R u82 Z903 82)⟩,⟨Z1216,Z2380,(R Z3958 u57 57),Z1216⟩⟩,⟨⟨Z300,Z1538,(R (R Z2906 u119 119) u128 128),(R Z4067 u103 103)⟩,⟨(R Z617 u80 80),Z1867,Z3339,(R Z617 u80 80)⟩,⟨(R u82 Z997 82),(R (R Z2195 u47 47) u59 59),Z3831,(R u82 Z997 82)⟩,⟨Z1277,(R u34 (R u18 Z2560 18) 34),(R Z3978 u57 57),Z1277⟩⟩,⟨⟨Z379,(R u63 (R u31 Z1569 31) 63),Z2994,(R (R Z4111 u57 57) u103 103)⟩,⟨Z669,(R u98 Z1944 98),Z3582,Z669⟩,⟨Z1074,(R u112 Z2254 112),Z3876,Z1074⟩,⟨Z1370,Z2653,Z4006,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1390 u95 95) u123 123),Z2678,(R Z4012 u57 57)⟩,⟨(R Z405 u80 80),(R Z1632 u64 64),(R Z3016 u114 114),Z4120⟩,⟨Z695,(R (R Z1982 u47 47) u55 55),Z3633,Z695⟩,⟨(R u82 Z1107 82),(R u112 Z2262 112),Z3899,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1432,(R (R Z2724 u55 55) u61 61),Z4033⟩,⟨Z512,Z1746,(R u127 (R u125 Z3151 125) 127),Z4163⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2060 u103 103),Z3721,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2337,Z3936,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1500,Z2795,(R Z4053 u103 103)⟩,⟨Z558,(R u98 Z1829 98),(R u125 Z3210 125),Z558⟩,⟨Z917,(R u34 Z2137 34),Z3801,Z917⟩,⟨Z1225,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3963,Z1225⟩⟩,⟨⟨Z331,Z1548,(R u125 Z2945 125),Z4074⟩,⟨Z628,(R (R Z1899 u97 97) u103 103),Z3436,Z628⟩,⟨(R u82 Z1009 82),(R Z2218 u111 111),Z3859,(R u82 Z1009 82)⟩,⟨(R u18 Z1308 18),(R (R Z2620 u55 55) u59 59),Z3983,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1413,Z2682,Z4018⟩,⟨(R u65 Z443 65),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z3092 u59 59) u64 64),Z4127⟩,⟨(R Z718 u80 80),Z2014,Z3658,(R Z718 u80 80)⟩,⟨(R u82 Z1114 82),Z2273,Z3903,(R u82 Z1114 82)⟩⟩,⟨⟨Z158,Z1444,(R u125 Z2744 125),(R Z4038 u103 103)⟩,⟨Z539,Z1764,(R u127 (R u125 Z3161 125) 127),Z4167⟩,⟨(R u82 (R u65 Z859 65) 82),Z2077,Z3737,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1198,(R u112 Z2357 112),Z3943,Z1198⟩⟩,⟨⟨Z249,Z1508,(R (R Z2880 u55 55) u64 64),Z4059⟩,⟨Z587,(R u98 Z1839 98),(R Z3229 u128 128),Z587⟩,⟨Z960,(R u98 Z2157 98),Z3808,Z960⟩,⟨Z1234,(R Z2513 u57 57),Z3967,Z1234⟩⟩,⟨⟨Z343,Z1552,(R u125 Z2957 125),Z4078⟩,⟨Z647,(R u34 Z1924 34),Z3449,Z647⟩,⟨Z1023,Z2223,Z3863,Z1023⟩,⟨(R u82 Z1325 82),(R (R Z2641 u119 119) u123 123),Z3987,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z113,Z1423,(R Z2695 u114 114),Z4023⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),Z3112,Z4145⟩,⟨Z722,Z2021,Z3682,Z722⟩,⟨Z1129,(R (R Z2300 u47 47) u61 61),Z3919,Z1129⟩⟩,⟨⟨Z194,(R u31 Z1461 31),Z2757,Z4044⟩,⟨Z546,(R (R Z1794 u97 97) u103 103),(R u127 (R u125 Z3165 125) 127),Z546⟩,⟨(R u18 (R Z900 u2 2) 18),Z2102,Z3756,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1213,(R u112 Z2368 112),Z3950,Z1213⟩⟩,⟨⟨Z276,Z1528,Z2897,Z4063⟩,⟨(R Z613 u80 80),Z1854,Z3328,(R Z613 u80 80)⟩,⟨Z966,Z2170,Z3828,Z966⟩,⟨Z1267,(R (R Z2539 u97 97) u114 114),Z3975,Z1267⟩⟩,⟨⟨Z354,(R u63 (R u31 Z1563 31) 63),Z2978,(R Z4103 u103 103)⟩,⟨Z658,(R u98 Z1937 98),Z3489,Z658⟩,⟨Z1063,Z2239,Z3873,Z1063⟩,⟨(R u82 Z1332 82),(R (R Z2646 u119 119) u123 123),Z3996,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1427,Z2700,Z4029⟩,⟨Z491,(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),(R Z4155 u57 57)⟩,⟨(R (R Z771 u80 80) u95 95),(R u112 Z2054 112),Z3688,(R (R Z771 u80 80) u95 95)⟩,⟨Z1167,(R u125 Z2312 125),Z3924,Z1167⟩⟩,⟨⟨(R u65 Z225 65),(R u125 Z1483 125),Z2782,Z4048⟩,⟨Z554,Z1824,(R (R Z3199 u61 61) u64 64),Z554⟩,⟨(R u82 Z906 82),(R Z2115 u97 97),Z3774,(R u82 Z906 82)⟩,⟨Z1217,(R u112 Z2472 112),Z3959,Z1217⟩⟩,⟨⟨Z304,Z1539,(R (R Z2907 u119 119) u128 128),Z4068⟩,⟨Z618,Z1868,Z3349,Z618⟩,⟨(R u82 Z998 82),(R (R Z2196 u47 47) u59 59),Z3832,(R u82 Z998 82)⟩,⟨Z1285,(R u34 (R u18 Z2561 18) 34),Z3979,Z1285⟩⟩,⟨⟨Z385,(R u63 (R u31 Z1571 31) 63),Z2995,(R Z4113 u103 103)⟩,⟨Z671,(R u98 Z1948 98),Z3613,Z671⟩,⟨Z1076,(R u112 Z2255 112),Z3877,Z1076⟩,⟨Z1375,Z2655,Z4008,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1392 u95 95) u123 123),Z2679,Z4014⟩,⟨Z406,Z1643,(R Z3017 u114 114),(R Z4121 u57 57)⟩,⟨Z703,(R (R Z1983 u47 47) u55 55),Z3639,Z703⟩,⟨(R u82 Z1108 82),(R u112 Z2266 112),Z3900,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1433,(R (R Z2726 u55 55) u61 61),Z4034⟩,⟨Z519,Z1751,(R u127 (R u125 Z3152 125) 127),Z4164⟩,⟨Z788,Z2064,Z3724,Z788⟩,⟨(R (R Z1181 u95 95) u119 119),Z2339,(R Z3937 u57 57),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1503,(R Z2804 u114 114),Z4054⟩,⟨Z560,(R u98 Z1836 98),(R u125 Z3213 125),Z560⟩,⟨Z948,(R u98 Z2145 98),Z3803,Z948⟩,⟨Z1226,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3964,Z1226⟩⟩,⟨⟨Z332,Z1549,Z2947,Z4075⟩,⟨Z639,(R (R Z1900 u97 97) u103 103),Z3437,Z639⟩,⟨(R u82 Z1010 82),(R (R Z2219 u111 111) u123 123),Z3860,(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),Z2624,Z3984,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1414,Z2690,Z4019⟩,⟨(R u65 Z446 65),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z3093 u59 59) u64 64),Z4129⟩,⟨(R Z719 u80 80),Z2015,Z3661,(R Z719 u80 80)⟩,⟨(R u82 Z1115 82),Z2276,Z3907,(R u82 Z1115 82)⟩⟩,⟨⟨Z159,Z1446,(R Z2749 u119 119),Z4039⟩,⟨Z541,Z1770,(R u127 (R u125 Z3162 125) 127),Z541⟩,⟨(R u82 (R u65 Z862 65) 82),Z2091,Z3738,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1202,(R u112 Z2358 112),Z3944,Z1202⟩⟩,⟨⟨Z261,Z1510,(R (R Z2881 u55 55) u64 64),Z4060⟩,⟨Z588,(R u98 Z1840 98),Z3317,Z588⟩,⟨Z961,(R u98 Z2158 98),Z3809,Z961⟩,⟨Z1262,Z2525,(R Z3969 u103 103),Z1262⟩⟩,⟨⟨(R Z349 u103 103),(R u63 (R u31 Z1557 31) 63),(R Z2962 u123 123),Z4081⟩,⟨Z648,Z1929,Z3452,Z648⟩,⟨Z1052,Z2227,Z3864,Z1052⟩,⟨(R u82 Z1328 82),(R (R Z2642 u119 119) u123 123),Z3988,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1424,(R Z2696 u114 114),Z4024⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),Z3113,(R Z4147 u57 57)⟩,⟨(R Z723 u80 80),(R u112 Z2051 112),Z3683,(R Z723 u80 80)⟩,⟨Z1156,(R (R Z2302 u47 47) u61 61),Z3921,Z1156⟩⟩,⟨⟨(R u1 Z195 1),(R u125 Z1480 125),Z2761,Z4045⟩,⟨Z548,(R (R Z1795 u97 97) u103 103),(R u127 (R u125 Z3166 125) 127),Z548⟩,⟨(R u82 Z901 82),Z2103,Z3763,(R u82 Z901 82)⟩,⟨Z1214,(R u112 Z2369 112),Z3955,Z1214⟩⟩,⟨⟨Z289,Z1529,Z2901,Z4064⟩,⟨(R Z614 u80 80),Z1860,Z3333,(R Z614 u80 80)⟩,⟨Z967,(R (R Z2191 u47 47) u59 59),Z3829,Z967⟩,⟨Z1273,(R u34 (R u18 Z2551 18) 34),Z3976,Z1273⟩⟩,⟨⟨Z377,(R u63 (R u31 Z1566 31) 63),(R Z2989 u57 57),(R Z4108 u103 103)⟩,⟨Z659,(R u98 Z1942 98),Z3495,Z659⟩,⟨Z1065,Z2243,Z3874,Z1065⟩,⟨Z1337,Z2647,Z3998,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1428,Z2706,Z4030⟩,⟨(R Z507 u66 66),(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),Z4157⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u112 Z2055 112),Z3716,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R Z1176 u95 95),(R Z2324 u111 111),Z3925,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R u125 Z1492 125),Z2783,Z4049⟩,⟨Z555,(R u98 Z1826 98),(R (R Z3200 u61 61) u64 64),Z555⟩,⟨(R u82 Z907 82),Z2117,Z3784,(R u82 Z907 82)⟩,⟨Z1218,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3960,Z1218⟩⟩,⟨⟨Z307,Z1540,(R (R Z2909 u119 119) u128 128),Z4069⟩,⟨Z622,Z1877,Z3395,Z622⟩,⟨(R u82 Z1000 82),Z2200,Z3848,(R u82 Z1000 82)⟩,⟨Z1286,Z2594,Z3980,Z1286⟩⟩,⟨⟨(R Z400 u80 80),(R u63 (R u31 Z1572 31) 63),Z3003,Z4114⟩,⟨Z692,(R u98 Z1949 98),Z3619,Z692⟩,⟨(R u18 Z1081 18),(R u112 Z2256 112),Z3879,(R u18 Z1081 18)⟩,⟨Z1381,Z2656,Z4009,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1393 u95 95) u123 123),Z2680,Z4016⟩,⟨(R u65 Z434 65),(R (R Z1653 u80 80) u95 95),Z3071,Z4122⟩,⟨Z707,(R (R Z1984 u47 47) u55 55),Z3641,Z707⟩,⟨(R u82 Z1109 82),(R u112 Z2267 112),Z3901,(R u82 Z1109 82)⟩⟩,⟨⟨Z139,Z1437,(R u125 Z2734 125),Z4035⟩,⟨Z521,Z1752,(R u127 (R u125 Z3153 125) 127),(R Z4165 u57 57)⟩,⟨Z789,Z2065,Z3733,Z789⟩,⟨Z1182,Z2348,Z3940,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1504,(R Z2805 u114 114),Z4055⟩,⟨Z562,(R u98 Z1837 98),Z3220,Z562⟩,⟨Z951,(R u98 Z2148 98),Z3805,Z951⟩,⟨Z1228,Z2488,Z3965,Z1228⟩⟩,⟨⟨Z334,Z1550,Z2948,(R Z4076 u57 57)⟩,⟨Z645,Z1905,Z3439,Z645⟩,⟨(R u82 Z1011 82),(R (R Z2221 u111 111) u123 123),Z3861,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),Z2630,Z3985,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1416,Z2691,Z4020⟩,⟨(R u65 Z447 65),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z3094 u59 59) u64 64),(R Z4130 u57 57)⟩,⟨(R Z720 u80 80),Z2017,Z3675,(R Z720 u80 80)⟩,⟨(R u82 Z1119 82),(R (R Z2297 u47 47) u61 61),Z3914,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1447,Z2753,Z4040⟩,⟨Z543,Z1780,(R u127 (R u125 Z3163 125) 127),Z543⟩,⟨(R u82 (R u65 Z864 65) 82),Z2093,Z3739,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1210,(R u112 Z2359 112),Z3945,Z1210⟩⟩,⟨⟨Z262,Z1516,(R (R Z2883 u55 55) u64 64),Z4061⟩,⟨Z590,(R u98 Z1841 98),Z3318,Z590⟩,⟨Z962,(R u98 Z2160 98),Z3826,Z962⟩,⟨Z1264,(R (R Z2537 u97 97) u114 114),Z3970,Z1264⟩⟩,⟨⟨(R Z352 u103 103),(R u63 (R u31 Z1560 31) 63),Z2965,Z4091⟩,⟨Z656,(R u98 Z1932 98),Z3458,Z656⟩,⟨Z1053,Z2232,Z3866,Z1053⟩,⟨(R u82 Z1329 82),(R Z2644 u123 123),(R Z3994 u103 103),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1425,(R Z2697 u114 114),Z4026⟩,⟨Z460,(R u34 (R u1 Z1669 1) 34),Z3117,Z4153⟩,⟨Z724,(R u112 Z2052 112),Z3684,Z724⟩,⟨Z1158,(R u125 Z2308 125),Z3922,Z1158⟩⟩,⟨⟨(R u1 Z207 1),Z1481,Z2767,Z4046⟩,⟨Z550,(R u34 Z1802 34),(R u125 Z3175 125),Z550⟩,⟨(R u82 Z902 82),Z2106,Z3765,(R u82 Z902 82)⟩,⟨Z1215,(R u112 Z2370 112),Z3957,Z1215⟩⟩,⟨⟨(R Z296 u66 66),Z1530,Z2904,Z4065⟩,⟨(R Z616 u80 80),Z1866,Z3335,(R Z616 u80 80)⟩,⟨(R u18 Z985 18),(R (R Z2193 u47 47) u59 59),Z3830,(R u18 Z985 18)⟩,⟨Z1274,(R u34 (R u18 Z2557 18) 34),Z3977,Z1274⟩⟩,⟨⟨Z378,(R u63 (R u31 Z1568 31) 63),Z2992,(R Z4110 u103 103)⟩,⟨Z660,(R u98 Z1943 98),Z3496,Z660⟩,⟨Z1072,(R u112 Z2250 112),Z3875,Z1072⟩,⟨Z1369,Z2652,Z4005,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1429,(R (R Z2721 u55 55) u61 61),(R Z4031 u57 57)⟩,⟨(R Z509 u66 66),(R u98 Z1739 98),(R Z3121 u123 123),(R Z4159 u57 57)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2056,Z3718,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2329,Z3929,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u125 Z1493 125),Z2793,Z4050⟩,⟨Z556,(R u98 Z1827 98),(R (R Z3201 u61 61) u64 64),Z556⟩,⟨(R u82 Z910 82),(R u34 Z2122 34),Z3787,(R u82 Z910 82)⟩,⟨Z1222,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3961,Z1222⟩⟩,⟨⟨Z310,Z1541,(R (R Z2910 u119 119) u128 128),Z4071⟩,⟨Z625,Z1887,Z3399,Z625⟩,⟨(R u82 Z1007 82),Z2205,Z3854,(R u82 Z1007 82)⟩,⟨Z1288,(R (R Z2616 u55 55) u59 59),Z3981,Z1288⟩⟩,⟨⟨(R Z401 u80 80),(R u63 (R u31 Z1573 31) 63),Z3004,Z4118⟩,⟨Z693,(R u98 Z1950 98),Z3620,Z693⟩,⟨(R u18 Z1095 18),Z2257,Z3881,(R u18 Z1095 18)⟩,⟨(R Z1388 u95 95),Z2664,Z4010,(R Z1388 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
