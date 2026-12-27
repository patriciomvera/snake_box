import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2386730 : Store4 := (node (node (node (node (node (lf 90119) (lf 1466519) (lf 7047274567) (lf 3277173)) (node (lf 113809185431687) (lf 126457260597382) (lf 1657386792259289136) (lf 128653330300956)) (node (lf 12684861595) (lf 62127843434569) (lf 139104664527037) (lf 524346)) (node (lf 90068884532266470469812234) (lf 1558296054712647706) (lf 3522875) (lf 133055537627226))) (node (node (lf 4764852231) (lf 1414163272303001642) (lf 136905372803303) (lf 3383707)) (node (lf 5570256915) (lf 58829979607051) (lf 134706483716307) (lf 1875998)) (node (lf 352291) (lf 123709085573265) (lf 3482023) (lf 704576)) (node (lf 12685025453) (lf 68725718605901) (lf 3195211) (lf 16242221170))) (node (node (lf 1138699) (lf 103915929829532) (lf 1630361895557480490) (lf 126453501706256)) (node (lf 17044108140563) (lf 5436448843) (lf 139104664576181) (lf 1335382)) (node (lf 1482925) (lf 133605361344659) (lf 3359007) (lf 15704342595)) (node (lf 62125695688721) (lf 139103053766813) (lf 3490139) (lf 138554572243056))) (node (node (lf 112709673787531) (lf 11953940565911115726914) (lf 132507057873069) (lf 10201374744)) (node (lf 50029859676187) (lf 1695823) (lf 2039929) (lf 16912769148)) (node (lf 3288670217) (lf 16443482325) (lf 3195179) (lf 14630469718)) (node (lf 3825639475) (lf 1859683) (lf 3309929) (lf 3825639475)))) (node (node (node (lf 9518817198302440800262) (lf 35737953542169) (lf 128108608643271) (lf 3252619)) (node (lf 10035389090457605750792) (lf 7047094345) (lf 132506990739632) (lf 138548935098396)) (node (lf 157232243359758) (lf 62128917192781) (lf 139104597409980) (lf 14630469690)) (node (lf 128654337392778) (lf 121510733439131) (lf 3408193) (lf 126458870415456))) (node (node (lf 11208351879) (lf 1548349) (lf 136904835915945) (lf 9663963152)) (node (lf 10403111059) (lf 129206509478091) (lf 134156727894226) (lf 16241279006)) (node (lf 1400995) (lf 132505178579089) (lf 3178761) (lf 1876032)) (node (lf 8707709976289488486540) (lf 68725987057741) (lf 3408207) (lf 16913309820))) (node (node (lf 5033385995) (lf 175926223011896) (lf 129758144512170) (lf 136349106503696)) (node (lf 47830836371463) (lf 7315496973) (lf 139104664330421) (lf 1876131)) (node (lf 1368103) (lf 1744981) (lf 3490079) (lf 16912449603)) (node (lf 132503030800529) (lf 123709890863261) (lf 3375457) (lf 132503030800529))) (node (node (lf 1171471) (lf 1745101) (lf 139104396091597) (lf 133051108442136)) (node (lf 32437673615371) (lf 1504246261309063182) (lf 1693419988130267192) (lf 13825065006)) (node (lf 11342766217) (lf 1540278906820018198) (lf 3408175) (lf 15435874390)) (node (lf 7852204085) (lf 1053968771944571042) (lf 3441003) (lf 7852204085)))) (node (node (node (lf 1204363) (lf 66524816023577) (lf 127558852821158) (lf 3424633)) (node (lf 14027202705) (lf 13490512009) (lf 1085497268139327664) (lf 475166)) (node (lf 15100780697) (lf 101553310987325458780586000) (lf 1139544861982818492) (lf 15435874362)) (node (lf 7315234859) (lf 120960977551514) (lf 3522881) (lf 136354475212896))) (node (node (lf 13356032135) (lf 68723839311931) (lf 136904835670185) (lf 9664200720)) (node (lf 14161240211) (lf 129207314800843) (lf 2007157) (lf 1335342)) (node (lf 434217) (lf 8265082710607389065360) (lf 3522833) (lf 16241279040)) (node (lf 1360113478899384334) (lf 123709890978005) (lf 3293521) (lf 136354877866086))) (node (node (lf 13624270987) (lf 614467) (lf 68727060930667) (lf 10200924184)) (node (lf 83573018345606) (lf 13758980237) (lf 9298276040562678857908) (lf 15704809578)) (node (lf 15503532199) (lf 7852433429) (lf 3227941) (lf 13825253454)) (node (lf 131953274978448) (lf 8265136760400524181660) (lf 3514795) (lf 131953274978448))) (node (node (lf 25840603750411) (lf 1630279) (lf 9298240007368016167116) (lf 10469359644)) (node (lf 120407060603027) (lf 936862535504150670) (lf 16712016057) (lf 827438)) (node (lf 15637881001) (lf 16711950537) (lf 3162419) (lf 16643981398)) (node (lf 12685058227) (lf 860261) (lf 3244397) (lf 12685058227)))) (node (node (node (lf 1105927) (lf 16711622809) (lf 66528037642281) (lf 3375485)) (node (lf 1812127763) (lf 15638012041) (lf 7718330451) (lf 704542)) (node (lf 15033663640) (lf 123709085573321) (lf 3260675) (lf 16643981370)) (node (lf 11879686315) (lf 53332555817037) (lf 3227973) (lf 15704342629))) (node (node (lf 9740205152083120300038) (lf 68723839311901) (lf 59930564976683) (lf 119856431841296)) (node (lf 86321931657363) (lf 981897982156300426) (lf 139104933028083) (lf 1335360)) (node (lf 1482915) (lf 50033618214931) (lf 3244315) (lf 704579)) (node (lf 35737416622121) (lf 139103053766869) (lf 3539287) (lf 136355146301546))) (node (node (lf 7453250302387237781643) (lf 630851) (lf 110016824868412175078228012) (lf 113259898847256)) (node (lf 1253527) (lf 15906611405) (lf 942183) (lf 16241680498)) (node (lf 3825541159) (lf 14295916693) (lf 3162407) (lf 131955220676686)) (node (lf 133602810945683) (lf 23623114844) (lf 3309923) (lf 133602810945683))) (node (node (lf 43433863536647) (lf 113812943986823) (lf 1974385) (lf 10469687324)) (node (lf 1286173) (lf 1712209) (lf 1711436585663037500) (lf 16107044910)) (node (lf 58827831877675) (lf 123159531028632) (lf 3359035) (lf 15369715802)) (node (lf 1515699) (lf 1908965) (lf 3457393) (lf 1515699))))) (node (node (node (node (lf 155655) (lf 1368215) (lf 7047274535) (lf 3309941)) (node (lf 79174434898054) (lf 1646665) (lf 132507057856721) (lf 131951865233436)) (node (lf 8117414155484147122316) (lf 62128917192783) (lf 139104664395965) (lf 548922)) (node (lf 129204227498123) (lf 1558296054712582170) (lf 3277117) (lf 136354072559706))) (node (node (lf 2617434119) (lf 1414163272303001626) (lf 132506789404873) (lf 83572547584016)) (node (lf 5570453523) (lf 99739700883462732043010058) (lf 134706483716275) (lf 15435874334)) (node (lf 417827) (lf 132505178595473) (lf 3514795) (lf 14630469696)) (node (lf 15906250925) (lf 68725718605853) (lf 3244363) (lf 16643981413))) (node (node (lf 1812062219) (lf 138551150149804) (lf 130307900334283) (lf 128652524994576)) (node (lf 17044108140551) (lf 6241755211) (lf 134706483601589) (lf 15033172003)) (node (lf 1876141) (lf 119860996235410) (lf 3408159) (lf 16107044931)) (node (lf 62126769446957) (lf 139103322218709) (lf 3539291) (lf 136355683172466))) (node (node (lf 112710479126669) (lf 1679561) (lf 139104127639757) (lf 15369175064)) (node (lf 32437539397651) (lf 44535523139655) (lf 8121131113) (lf 475182)) (node (lf 7046832169) (lf 5839151175) (lf 3244331) (lf 15033172054)) (node (lf 4094074931) (lf 63229100089443) (lf 3342697) (lf 4094074931)))) (node (node (node (lf 1138823) (lf 66524816023605) (lf 128108608643239) (lf 3277175)) (node (lf 11879456911) (lf 14027399367) (lf 1085497268139327664) (lf 286750)) (node (lf 157232243326990) (lf 62127843418129) (lf 139104597278908) (lf 15033172026)) (node (lf 1417261) (lf 120410684874907) (lf 3440961) (lf 128657893703776))) (node (node (lf 13355835527) (lf 35738222026805) (lf 136905372803273) (lf 10939924496)) (node (lf 12013723795) (lf 113813212455051) (lf 134156727894194) (lf 16643981342)) (node (lf 1466531) (lf 132506252353737) (lf 3293453) (lf 15435874368)) (node (lf 26941189349391) (lf 53332555702301) (lf 3457359) (lf 128658296356966))) (node (node (lf 11476770955) (lf 175926223011888) (lf 129758144315562) (lf 138548129792016)) (node (lf 10256777027746147745798) (lf 14027432139) (lf 9298276040563618513076) (lf 15435874339)) (node (lf 56628003282983) (lf 6241820755) (lf 3522847) (lf 13825130574)) (node (lf 97318323159184) (lf 139103322218653) (lf 3408225) (lf 97318323159184))) (node (node (lf 25840603766799) (lf 1876173) (lf 139104396091565) (lf 136349643374616)) (node (lf 50029859659787) (lf 1504246261309030414) (lf 16712114409) (lf 704558)) (node (lf 15637749927) (lf 16711950549) (lf 3457327) (lf 15704342614)) (node (lf 4094074901) (lf 1089997568963535010) (lf 3457387) (lf 4094074901)))) (node (node (node (lf 1335435) (lf 11511308765289616048152) (lf 127558852591782) (lf 3449251)) (node (lf 7674638247921714299016) (lf 1712329) (lf 1990771) (lf 524318)) (node (lf 15100780689) (lf 123709085573325) (lf 3162371) (lf 15704342586)) (node (lf 4094042157) (lf 120410617757850) (lf 3547567) (lf 138553498501216))) (node (node (lf 7305658333200028598407) (lf 68723570860061) (lf 8855486620552901755048) (lf 9664225296)) (node (lf 14161436819) (lf 120410416439435) (lf 68727597867123) (lf 475171)) (node (lf 10773348927599370633250) (lf 8855446076609772716176) (lf 3277079) (lf 16643981376)) (node (lf 1360112928808026126) (lf 123709890977997) (lf 3342675) (lf 138553901154406))) (node (node (lf 11476885643) (lf 680003) (lf 62129722712141) (lf 10201022488)) (node (lf 1261038683667218452) (lf 14832771277) (lf 991347) (lf 16107044899)) (node (lf 15503515783) (lf 1745107) (lf 3260709) (lf 15369617486)) (node (lf 1466419) (lf 9298167940976408625308) (lf 3539297) (lf 1466419))) (node (node (lf 43432789794827) (lf 47834058006599) (lf 8855504637150434525356) (lf 10469457948)) (node (lf 120407060603019) (lf 114363102478478) (lf 136905574121656) (lf 1876014)) (node (lf 8560118009301034123400) (lf 15101141145) (lf 3309875) (lf 16912449622)) (node (lf 16443154611) (lf 893029) (lf 3342701) (lf 16443154611)))) (node (node (node (lf 1006706695) (lf 136901614280857) (lf 62129453998121) (lf 3391869)) (node (lf 3422740499) (lf 1663051) (lf 7718330419) (lf 14630469662)) (node (lf 15033663632) (lf 132505178595529) (lf 3293443) (lf 16912449594)) (node (lf 12684992683) (lf 68725987057755) (lf 3293509) (lf 16107044965))) (node (node (lf 84122371432583) (lf 95509714816837451367415836) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 954862087250813074) (lf 1053955576194228362) (lf 136905641320661) (lf 1335363)) (node (lf 1417385) (lf 102158438002440724053245970) (lf 3277083) (lf 14630469699)) (node (lf 62125695688745) (lf 121510733455517) (lf 3359067) (lf 138554169589866))) (node (node (lf 9887797121270329483274) (lf 696387) (lf 110016824881924623227781164) (lf 10201251864)) (node (lf 1269787) (lf 14832738445) (lf 942167) (lf 16643981347)) (node (lf 2751782921) (lf 1810645) (lf 3211559) (lf 133054732320846)) (node (lf 16308920467) (lf 193520556802128) (lf 3342691) (lf 16308920467))) (node (node (lf 43433863667727) (lf 127007083520135) (lf 1657386792527921232) (lf 119857237147676)) (node (lf 10478020865789331144716) (lf 53331750412365) (lf 1711436585662906428) (lf 16241279022)) (node (lf 32438747488267) (lf 136353670561944) (lf 3391803) (lf 126458467762266)) (node (lf 12416606375) (lf 1941733) (lf 3482023) (lf 12416606375))))) (node (node (node (node (lf 548871) (lf 101167016493206) (lf 6913024039) (lf 3342709)) (node (lf 1187857) (lf 5436416071) (lf 132507057660081) (lf 133051376877596)) (node (lf 17044242358287) (lf 53331750412305) (lf 139104127525053) (lf 13825065018)) (node (lf 94569476931722) (lf 1558295504352788506) (lf 3350935) (lf 138553095848026))) (node (node (lf 4764917767) (lf 1414163272302936090) (lf 132506789404841) (lf 85771570872336)) (node (lf 10134659219) (lf 99740291179273090748661770) (lf 134706483585203) (lf 15704342558)) (node (lf 811043) (lf 132506252353741) (lf 3547567) (lf 15033172032)) (node (lf 15906349229) (lf 68725987057749) (lf 3342667) (lf 16644874360))) (node (node (lf 2885804043) (lf 35738222010417) (lf 130307900137643) (lf 131951059927056)) (node (lf 47830836387863) (lf 7315497035) (lf 139104933028053) (lf 15033720928)) (node (lf 1876149) (lf 133055135768722) (lf 3440927) (lf 16241279043)) (node (lf 62126769446929) (lf 123709890928797) (lf 3244381) (lf 138554706460786))) (node (node (lf 112711552868493) (lf 1745097) (lf 139104127639725) (lf 126454038577176)) (node (lf 50031738724379) (lf 44535523139599) (lf 8121131065) (lf 524334)) (node (lf 7046897705) (lf 5839151127) (lf 3326251) (lf 827478)) (node (lf 7852171315) (lf 106994141352965631956762658) (lf 3359083) (lf 7852171315)))) (node (node (node (lf 1204359) (lf 35737953443865) (lf 127008828350631) (lf 3309943)) (node (lf 114908697043081) (lf 1646791) (lf 132506990543024) (lf 1335326)) (node (lf 1288046537603203086) (lf 62128917192777) (lf 139104060407996) (lf 827450)) (node (lf 3288703019) (lf 120960977617098) (lf 3473729) (lf 131956428636256))) (node (node (lf 11208417415) (lf 35738222026797) (lf 136905372803241) (lf 9664053264)) (node (lf 14161207443) (lf 129207314784459) (lf 134156727763122) (lf 16912449566)) (node (lf 1859747) (lf 132505178546321) (lf 3244303) (lf 15704342592)) (node (lf 1360113478899417126) (lf 68725987057693) (lf 3490127) (lf 131956831289446))) (node (node (lf 10403045515) (lf 175926222979120) (lf 129207784521898) (lf 85772107743256)) (node (lf 10268893331) (lf 14832738507) (lf 9150688575524852891828) (lf 15436374118)) (node (lf 56628003266567) (lf 7852433491) (lf 3178789) (lf 119860592590926)) (node (lf 131953275011240) (lf 139103053717661) (lf 3473761) (lf 131953275011240))) (node (node (lf 43432789811215) (lf 1876181) (lf 132507057627309) (lf 138548666662936)) (node (lf 50031738740763) (lf 1504245711217672206) (lf 136905641238713) (lf 14630469678)) (node (lf 12416589993) (lf 15101239449) (lf 3506479) (lf 16107044950)) (node (lf 7852236853) (lf 1089999767986790562) (lf 3506539) (lf 7852236853)))) (node (node (node (lf 1335443) (lf 16711622837) (lf 127008761233574) (lf 3187075)) (node (lf 1204243) (lf 15638077641) (lf 7852679219) (lf 548894)) (node (lf 15100747921) (lf 132505178595533) (lf 3187075) (lf 16107044922)) (node (lf 7315365933) (lf 1810525) (lf 3178821) (lf 15435874405))) (node (node (lf 13745036271623) (lf 68723839311925) (lf 9150666052578913616040) (lf 113259361976336)) (node (lf 7748434236364146507923) (lf 129206509461643) (lf 68727597867061) (lf 1335354)) (node (lf 1384611) (lf 1728595) (lf 3375385) (lf 16912449600)) (node (lf 1450033) (lf 139103322218715) (lf 3359063) (lf 131957099724906))) (node (node (lf 13624369291) (lf 811075) (lf 62129722712109) (lf 10201071640)) (node (lf 1261038683667218440) (lf 15906513101) (lf 991335) (lf 16107462768)) (node (lf 1384489) (lf 14832804051) (lf 3309861) (lf 126457662455886)) (node (lf 11289920812058490978322) (lf 1843297) (lf 3162467) (lf 11289920812058490978322))) (node (node (lf 43433863536651) (lf 47834057990151) (lf 9298226494919463764140) (lf 10469507100)) (node (lf 85772310036618) (lf 114363102445710) (lf 2072701) (lf 15435874350)) (node (lf 1400875) (lf 16711950489) (lf 3326259) (lf 123159932829786)) (node (lf 12685090997) (lf 958565) (lf 3285391) (lf 12685090997)))) (node (node (node (lf 1543626759) (lf 136901614182553) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 5570224147) (lf 58829979639883) (lf 7718199347) (lf 15033171998)) (node (lf 15033630864) (lf 114912858284177) (lf 3326211) (lf 548928)) (node (lf 11611234445) (lf 53332555816989) (lf 3342661) (lf 16108003440))) (node (node (lf 92918464454791) (lf 139100905971869) (lf 1630362445917470762) (lf 9664503824)) (node (lf 954862087519273109) (lf 1053962173263995018) (lf 136905641320629) (lf 13825761358)) (node (lf 1482921) (lf 133605361361107) (lf 3375389) (lf 15033172035)) (node (lf 35737416622097) (lf 139103053766861) (lf 3391835) (lf 133057014022256))) (node (node (lf 9887797121271134789642) (lf 630857) (lf 139104396091627) (lf 119856968712216)) (node (lf 17044376608779) (lf 15906480269) (lf 843863) (lf 16644333688)) (node (lf 7046766631) (lf 2007253) (lf 3309863) (lf 136353267253326)) (node (lf 1089970077883973778) (lf 23623114832) (lf 3178857) (lf 1089970077883973778))) (node (node (lf 81605370651179753903570950) (lf 127007486173319) (lf 1657386792527921200) (lf 123155772080156)) (node (lf 10478164998020038606868) (lf 62127843434573) (lf 1711436585126035516) (lf 16643981358)) (node (lf 58827831894059) (lf 1794139) (lf 3473723) (lf 128657491050586)) (node (lf 1515687) (lf 2007269) (lf 3506545) (lf 1515687))))) (node (node (node (node (lf 155659) (lf 1515577) (lf 6912794663) (lf 3211639)) (node (lf 10035244958226898321416) (lf 4899528713) (lf 132506990739664) (lf 136349911810076)) (node (lf 157232243359766) (lf 62127843434513) (lf 139104597410012) (lf 704570)) (node (lf 128654404575394) (lf 121510733439179) (lf 3375425) (lf 15033213024))) (node (node (lf 10134610055) (lf 1414162721943142426) (lf 136904835915977) (lf 9663922192)) (node (lf 14161191059) (lf 120410416455883) (lf 133605898215603) (lf 16107044894)) (node (lf 1368227) (lf 123709085556881) (lf 3383707) (lf 827456)) (node (lf 15906218125) (lf 53332555767837) (lf 3359055) (lf 16912449637))) (node (node (lf 2885902347) (lf 1441187618913452080) (lf 129758144512202) (lf 133050571571216)) (node (lf 47830836371475) (lf 7315628109) (lf 139104933028021) (lf 1335397)) (node (lf 1026919682631073954) (lf 133055538421906) (lf 3473695) (lf 16643981379)) (node (lf 132503030833297) (lf 139103322218701) (lf 3318163) (lf 138555109113976))) (node (node (lf 112711552966797) (lf 1876169) (lf 130307900154029) (lf 131951596797976)) (node (lf 32437673615379) (lf 1504246261309063238) (lf 8121032761) (lf 548910)) (node (lf 11879653543) (lf 5839052823) (lf 3359023) (lf 1876054)) (node (lf 4094107701) (lf 133606435250403) (lf 3391851) (lf 4094107701)))) (node (node (node (lf 1335431) (lf 66524816023593) (lf 127558852821190) (lf 3342711)) (node (lf 114910844559497) (lf 15638012103) (lf 132506722107568) (lf 376862)) (node (lf 10537345169) (lf 62128917192721) (lf 1139544861982818492) (lf 1876026)) (node (lf 4094009387) (lf 120960977617050) (lf 3506497) (lf 133055940280416))) (node (node (lf 13355901063) (lf 35738222026781) (lf 132506789159081) (lf 9664151568)) (node (lf 12013756563) (lf 120410282221707) (lf 133605831098546) (lf 376867)) (node (lf 368681) (lf 132506252353681) (lf 3457297) (lf 16107044928)) (node (lf 1360113478899417102) (lf 105180088500219139439820828) (lf 3539279) (lf 133056342933606))) (node (node (lf 11476787339) (lf 581699) (lf 1941613) (lf 10200793112)) (node (lf 10268893319) (lf 15906480331) (lf 9298262528114529304756) (lf 15704342563)) (node (lf 10847144904496058220550) (lf 7852499029) (lf 3195173) (lf 123159127523406)) (node (lf 131953275011216) (lf 139103053652125) (lf 3490145) (lf 131953275011216))) (node (node (lf 43433863553039) (lf 125358554317000) (lf 139104127393965) (lf 10469228572)) (node (lf 85232590957988797898440714) (lf 114363102478534) (lf 16712114361) (lf 15033172014)) (node (lf 15637815465) (lf 16711852185) (lf 3522863) (lf 16241279062)) (node (lf 7852171285) (lf 827491) (lf 3539307) (lf 7852171285)))) (node (node (node (lf 89070240874630) (lf 16711622825) (lf 1908841) (lf 3219847)) (node (lf 1812111379) (lf 1908937) (lf 64329148424243) (lf 13825064990)) (node (lf 10470228112) (lf 114912858316945) (lf 3227907) (lf 16241279034)) (node (lf 7315234829) (lf 53332555817045) (lf 3195205) (lf 15436914790))) (node (node (lf 40134926082057) (lf 68723839311917) (lf 1925227) (lf 9664380944)) (node (lf 15944596496403) (lf 129207314768011) (lf 112434528969722038816768052) (lf 524323)) (node (lf 1417379) (lf 50033618231379) (lf 3522841) (lf 13825065027)) (node (lf 35737416622125) (lf 123709890977949) (lf 3424599) (lf 133056611369066))) (node (node (lf 13624500363) (lf 598083) (lf 68726792478765) (lf 10201096216)) (node (lf 1261038683667202056) (lf 14027432077) (lf 991319) (lf 16241279011)) (node (lf 3288670247) (lf 16443416787) (lf 3326245) (lf 128656685744206)) (node (lf 16308936883) (lf 193520556802128) (lf 3195235) (lf 16308936883))) (node (node (lf 25840603750407) (lf 127007486189767) (lf 9298240007367613317292) (lf 113260167282716)) (node (lf 119857170497674) (lf 113813011087502) (lf 1711436585663037532) (lf 15704342574)) (node (lf 32438747504683) (lf 16711753881) (lf 3211577) (lf 14630559834)) (node (lf 16443220149) (lf 1876195) (lf 3375473) (lf 16443220149)))) (node (node (node (lf 2617368583) (lf 33539064422427) (lf 108807751456828358694338600) (lf 3539325)) (node (lf 3422773267) (lf 58829174300683) (lf 63228563054643) (lf 827422)) (node (lf 319523) (lf 132506252353743) (lf 3350935) (lf 13825065024)) (node (lf 15906218155) (lf 68725718605909) (lf 3162443) (lf 16241279077))) (node (node (lf 92919001391241) (lf 139100905906333) (lf 1630362445917274154) (lf 15369109520)) (node (lf 1237015) (lf 1679437) (lf 139104664576213) (lf 704547)) (node (lf 1876137) (lf 133604958691475) (lf 3391773) (lf 15435874371)) (node (lf 62126769446959) (lf 121510733389981) (lf 3473755) (lf 136355548954736))) (node (node (lf 86321394720907) (lf 696393) (lf 132507057873101) (lf 123155503644696)) (node (lf 32437673631771) (lf 8707854109071898132620) (lf 1684412238985478230) (lf 16912449571)) (node (lf 3825606697) (lf 1745045) (lf 3162411) (lf 138552290541646)) (node (lf 1482805) (lf 15101305041) (lf 3211625) (lf 1482805))) (node (node (lf 113809185431691) (lf 113263121064070) (lf 1657386792527724592) (lf 126454307012636)) (node (lf 10478164998020038606860) (lf 53331750412361) (lf 139104664527069) (lf 16912449582)) (node (lf 90067113590792198824411146) (lf 1558296054712647754) (lf 3506491) (lf 131956025983066)) (node (lf 1466535) (lf 1892455) (lf 3539313) (lf 1466535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b923e4c3f308b1 0x18c23e5c1c1038a 0x1f363e5862d037e 0x9ba3e7c30305cd) (w 0xa2c17947d18526 0x13743b847d385ee 0x1f5e31085408fab 0x18842c347d98b0e)) (q (w 0x1f763ec824a8fb7 0x1c643efc0ed020d 0xbca3f0c7830d56 0x14942c847e3862e) (w 0x163a3f3c24d0fcb 0x1fa62a4824d0a46 0x1c2a308c6130c21 0xf9c20747eb81da))) (q (q (w 0x1fbe31085668fdb 0x42c3f8c7d70b91 0x1fc41ee47f387ba 0x15e631085788feb) (w 0xc3c32047f78b92 0xc3c31347f98f5a 0x171c2aa47fb8d4e 0x1ff613081330b36)) (q (w 0x3b43ffc7f5020d 0x159e3ed85669003 0x10d23edc2b10719 0xb2c3e8480382d6) (w 0x17da402c2f50fa3 0xc7413748078c42 0x135c3dc431d862e 0x152e292854a9013)))) (q (q (q (w 0x11642cc86090be1 0x1fbc2fb445984c2 0x20360df824c9017 0x203e3bf839d0d05) (w 0x20462b585fb0a8d 0x19ea409c22f0d05 0x1efa40ac249045e 0x135c3c8481789ae)) (q (w 0x206e26e87109033 0x1cca40ec30f07b9 0x135c3b4481f89ae 0x1f543d8482189aa) (w 0x3b408447d59042 0x208e26b86ea9043 0x201417b48258dfa 0x209e0be81ae900b))) (q (q (w 0x15c2414c68f0d22 0x4cc0ea854d0c2a 0x20ae11882468ae3 0x6ee0dd841908f9) (w 0x142220cc8110211 0x161a416c19b033e 0x924110882f8af2 0xed439a48318462)) (q (w 0x121a419c7230e4a 0x15ac0d8483588ba 0x20de08585470a42 0x9842e286090b31) (w 0x12e425643af875e 0x92c3ec810a8b8b 0x186c30e85ca9073 0x1b0400b483b87b6))))) (q (q (q (q (w 0x20fe2938618907b 0x163c420c5d10b9d 0x92c422c3db1087 0x16ae2fd85aa908f) (w 0x15b42d6c5d10b59 0x212e0d882eb1093 0xf6a2a0c83f0a81 0x18742c4483f8fe2)) (q (w 0x163c125484d8c36 0x5a427c5cf0a46 0x16ea428c0f101e6 0x214e2e485bb8c42) (w 0x15ea42ac5230afd 0x21662a188578c3a 0x1c2242ac8550b81 0x1862428c6b510a2))) (q (q (w 0x1b8400b485b8b76 0x1ae635c801690bb 0x5a362c6c5002d 0xc6413746b58d6a) (w 0xf0c137485f8766 0x136c34c4861878e 0xef4153839090c7 0x15ae290856a90cb)) (q (w 0xfec1fe82410a11 0x9ba433c143028a 0x1b2400b48698626 0x74c11146c984de) (w 0xfec1fe850690d7 0x16de30985b690db 0x1f1a2dac6210b69 0x17fa309c77309ae)))) (q (q (q (w 0x16462c884810a4a 0x9ba2b7c5250add 0x16d42e4486f877a 0x21ce30e861a90e3) (w 0x1d8a291c5230a91 0x1b040a345499032 0x165413046c18ece 0x1ea437081469033)) (q (w 0x1c1c26b87188dc3 0x1a6426b86aa8f53 0x4cc28f855690eb 0xfdc1fe84aa8a3f) (w 0x149c2d382ea8aaf 0x1cc243bc5c90a4f 0x12aa43cc72109b6 0xf9c224487b8972))) (q (q (w 0x169e31085a690fb 0x18742de487f8b92 0x220e2d585469103 0x22163b684210ed1) (w 0x104a443c4690919 0x1440414889884a 0xe32445c2f505de 0x8bc344488d8566)) (q (w 0x8bc33f488f8462 0x8bc38b48918e22 0x8e437f48938d0a 0x1fa408548958ce2) (w 0x22663588016912f 0x123a35ec6bd002d 0x1dba44dc16702d6 0x19fa44ec4dd09b2)))))) (q (q (q (q (q (w 0x227e38886a301be 0x22861fc83fd09e5 0x228e1498297091d 0xbdc14982cb0665) (w 0x14842fc48a585ea 0x1e4c1d18774914f 0x69422548a98cfa 0xb5423b48ab8336)) (q (w 0x18842f248ad87f6 0x22be13e82f48c43 0x22c6119817d0449 0x11f2459c1bd0499) (w 0x201c2f248b59016 0x72a2f2c43d08fa 0x188430c480782da 0x22e617c82f4916f))) (q (q (w 0x92245dc3fb08e9 0x185428948bd8b0e 0x4cc004854d117f 0x230e0be81b29183) (w 0x23160d785670495 0x23260de88c78462 0x144e28a85130011 0xbd228ac28b0501)) (q (w 0x145417948cb805e 0x18742b4451585ee 0x8922bdc57b119b 0x5f437e482f905e) (w 0xc6c13748cf8e32 0x1496292858091a3 0xfae09683f707d5 0x11322c0c5790c31)))) (q (q (q (w 0x1122469c05300aa 0xac417b48d5889e 0x13c028844c91af 0x236e22e844891b3) (w 0x14862fc85210b19 0x21ba46ec45d0a0d 0x22d40d7486f8772 0x23862fd85ea91bf)) (q (w 0x238e28681f70a0d 0xbd2472c61d0bcd 0x113c28648e78636 0x23ae211848691d3) (w 0x179a405c80b035d 0x113c24345e7919a 0x23b61b0850c919b 0x16542cfc6150b3d))) (q (q (w 0x217a477c2610546 0xac41c9485f8762 0x23ce262850a91e3 0x23d6148828f02e5) (w 0x23de37c81bd0c89 0x1f3447b48f9837e 0x23ee22884fc91ef 0x11fa47ec27705e9)) (q (w 0x22d40d848ff88a2 0x24061d9826e916b 0x9ba481c2330ce9 0xb4c149890586b6) (w 0x24261ae826e920f 0x9ba485c37104dd 0x5f4380490d851a 0x24461aa826e921f))))) (q (q (q (q (w 0x73a480c3b11201 0x21a20e7c1d10276 0x202c23f41d18632 0x2445f859490d3) (w 0x4d400b459584c2 0xcae195826e826b 0x141a45fc41709e5 0x39433c491386ba)) (q (w 0xfdc1f449158ec2 0x245e146827e87d3 0x17f248cc84f07b1 0xd84254491b8ba2) (w 0x247e19e838f123b 0x142a490c2b105dd 0x110c2394923876a 0x141c25482cf034a))) (q (q (w 0x1fc41ec49258a16 0xe4c166838e924f 0x24ae06281069253 0x422496c61d0a85) (w 0x24be118822310b2 0x24c614a828b0825 0x892499c3e70951 0x37c495893590b2)) (q (w 0x24e60d28506926f 0xe3c1c680550575 0x24ee11c82488577 0xf5a23ac2d908e9) (w 0x10ea49ec2e910fe 0x1084247493f88a2 0x16f649685bc9283 0xcde19c83370b29)))) (q (q (q (w 0xdb61b9836d04dd 0xcaa1b9c36b1215 0x3841c1432b864a 0x68c23a4595853a) (w 0x16fa23ac48f090e 0x9ba2f5c5eb0bf6 0x242e451848908da 0xc14496c7f50211)) (q (w 0x37c083494380da 0x13b40fe8410928b 0x251e1cd838289db 0x252617a80291115) (w 0x252e02a804d05e5 0x214e1c0885307b1 0xa9428e85850b49 0x118c223494d8012))) (q (q (w 0x173e48d85ce929f 0x246e0a884250821 0x1bd24a8c2ff07b9 0x2556375895389ba) (w 0xf624abc0c50ffd 0x186e30d861d0b96 0x25661ec85cf08f5 0xf622cec59d04c1)) (q (w 0x213427e495b872a 0x257e034810a92bb 0x1b944b0c2310dc5 0x1fc63f8810692c7) (w 0xbba4b2c2f905dd 0x88a4b3c2f30056 0xd7425449698466 0x25b64aa83e712d7))))))) (q (q (q (q (q (q (w 0xa024b7c30307ad 0x11fa4b8c2ef12ce 0x54420849738606 0x51c26889758852) (w 0xf9c25484af03e6 0x9bc231846712aa 0x25b637986b112da 0xf6a41dc83b09f9)) (q (w 0x25de2fc85fb0b9a 0x17e42fd85cd07b9 0x214a4bcc47b0bf3 0x25ee371868f01da) (w 0x6124bec3350736 0x119c226839100a6 0xcf413782cf05b2 0xd4c137497f87ce))) (q (q (w 0x1bcc358897e9303 0x11324bfc95512da 0xb3c2338011030a 0x25fc1a9826f0686) (w 0xf9c4b686f30d62 0x75c255496d92aa 0x1664130497f897a 0x1044018827e8b33)) (q (w 0x10524c2c40f1307 0xbd2401c40f1006 0x12e428349878052 0x5d414d844a9313) (w 0x263607682269317 0x7444c7c2a912e1 0xecc1c6499184de 0x5ac2194993855a)))) (q (q (q (w 0xc1c089862c932b 0x12f40eb84ac932f 0x266e10c83789333 0x3b41c1499d89e6) (w 0x166e2cd8260933f 0x12a425781f309a1 0x268e290824a9343 0x2696182806d1279)) (q (w 0xf724d3c0ed0dc5 0x17442e0487790ee 0x17461ca83da8b83 0x141a4d4c0e50dc5) (w 0x15c15c49ab8772 0x141a4d6c449088e 0x26c625f89af8786 0xe541cd85070dfd))) (q (q (w 0x26d60e982209367 0x6124dbc8610a0d 0x13ac4c249b98336 0xaa428689a11377) (w 0x1bcc4b5826f059a 0x111c02b89b90952 0x25b44aa887d07ce 0x160427d46b18d62)) (q (w 0x25ae21084868b03 0x7721f4c12d07d1 0xff426641dd8256 0x133e1fe84ce899b) (w 0x6121f6c12d07d9 0x4a40c341858252 0x132e1fe84ca830f 0x622268c3fd09a1))))) (q (q (q (q (w 0xfec23941898252 0x10ce1fc843288e7 0x11da21ac3f90869 0xfec238447787f6) (w 0x26e609589b888e3 0xa9220ec3f10839 0x94415142a584a2 0x60609081808547)) (q (w 0x12da20fc3f1083d 0x48c0ea44b787ea 0x116e1f9845a83ab 0x5fa19dc2530675) (w 0x47c0a7417f8242 0x49609283e4829f 0x25321f2c1230ae1 0x94c19b457184a2))) (q (q (w 0x146e28d8008866f 0x2228ec51d0011 0x146400445178a2e 0x14662a681328013) (w 0x4ca2a6c54f0265 0x154c099454f8aa2 0x4ce2aa81328aa3 0x137a130c59704c1)) (q (w 0x181c26f45538c16 0x165e30684de8aab 0x14fa26fc60f09bd 0x17ec297453f8c3a) (w 0x14c62c985308a5f 0x175229bc5930a6d 0x18542ac45938c2a 0x157e30a855e8ab3)))) (q (q (q (w 0x15822eac6170bad 0x185c2d045618c2e 0x153630b854c8b43 0x145a130c61704c1) (w 0x18242a745178c12 0x166630485988a9f 0x1542004c5f50011 0x171c29545518bea)) (q (w 0x16c62e385b08a57 0x166a28dc5c70a35 0x16142b2459b8b8e 0x15d62c285748acb) (w 0x5a28ec5850a39 0x4e400b4127824e 0x4b609680168273 0x5a094c129002d))) (q (q (w 0x4dc00b412b8256 0x161635d8016826f 0x5a2e3c6c7002d 0x1b3400b45d78d1a) (w 0x17ee36c80168beb 0x5a303c6d5002d 0x1b4400b46098dba 0x5e31580168c17)) (q (w 0x51a007c00f028d 0x540a340138026 0xfbc12a8124802b 0x51e1fb83ec824b) (w 0xfb613e81530829 0xcf419f82b90252 0xd0a306c05704de 0x26ec412460f8166)))))) (q (q (q (q (q (w 0xaa4134860f0956 0x1ac443e860d055a 0x25b41f384470de6 0x3944b4460d92aa) (w 0x4c007812a8c2b 0x1a3c076892a8c2f 0x92230ec1110ca2 0x11fa315c211045e)) (q (w 0x15ca346c24b0a42 0xe4235dc1d50a36 0x1b437442af855e 0xe4408982a70c5a) (w 0x42c4a280db0ce2 0x1b1e1d980c51256 0x2472366c2a712e1 0xd5c25746d186aa))) (q (q (w 0x220c08446d58956 0x1a3a36ec2ed0db3 0x14415e48838212 0x2092028c2f505de) (w 0x22ea48ec6f306e6 0x2536243848f0346 0x11ca4b4c5bd0709 0x26bc4ddc50b034a)) (q (w 0x26f63e6847e935f 0x92a4dfc2370a3d 0x216c1c149c1912a 0x8cc1d180e509fa) (w 0x268e11889a290b7 0xd0a4e1c95d0495 0x14742ed49c5815a 0x216c37149c7824a)))) (q (q (q (w 0x26f24e5c29d1393 0x1bdc22885a70bee 0x1b434749bd8c1a 0x44c31689bd05d2) (w 0xa744e58671132e 0x183437b86f908a2 0x13f42a08108932f 0x26a434786e30466)) (q (w 0x258441c45418746 0x1b943478651018a 0x44c31681110f96 0x1bac03485410ce2) (w 0x1f722a0c31305e6 0x1b8c30e89a98462 0x44c3e686e50dd6 0x150414d89c90ce2))) (q (q (w 0x114448e89970dd2 0x150630686f70df2 0x1b8c11887dd0fbd 0x1b943478651018a) (w 0x10841ba848f036a 0xc944aa86eb104a 0x22622a0c541123a 0x18760098015001e)) (q (w 0xf924cbc3350959 0x16c11180fb016e 0x10ec21e82a102fe 0x157c2958671024a) (w 0x146409981130b26 0x1f343e581c30412 0x161c125824902be 0x1f5c29f885711ca))))) (q (q (q (q (w 0x3144d381070a86 0x1b9411486af0de2 0x1be41ba86510d1e 0x2624285844f08d2) (w 0x124c37588250972 0x1bdc15f895507fe 0x150437f83c70c1a 0x1b64174405b923a)) (q (w 0x2da07dc06d016f 0x11d2036c06d060e 0x6d44e142a18842 0x1084243848f089e) (w 0x10940d081ca8a7f 0x11a4243848d0a1a 0x157e4b082488a83 0x1b6606d892b0d1d))) (q (q (w 0x1b6432881111381 0x11fc2ff87e50a96 0xe4437c88f708a2 0xbe419382cb064a) (w 0xc9e37f83b30dee 0x13e40bc834f0ff9 0x9cc118822509fa 0x83417786e90dc6)) (q (w 0xda42af82710412 0x215c43985b70b0e 0x24ac2a185450fae 0x1abc37386f1018a) (w 0xe341c8833501b6 0x13e425884a88abf 0x44c49f889507c2 0x150c31688e510e6)))) (q (q (q (w 0x24a406d892b00da 0x2062036c6ff08a2 0x13f427c8593069e 0xda409282730462) (w 0x239443985b7127e 0x1bc436385430a8a 0x31422882bf0dce 0x1ba403683350dc6)) (q (w 0x1a3c2af829b054e 0x1bdc24986f908a2 0xecc37f82bf07fe 0xb3c2af868e80db) (w 0x1b42108487089e 0x1b9419383750ca2 0x1bdc37f83b3057e 0x10ec171831080db))) (q (q (w 0x164c23d8125050a 0x4cc28c84170b62 0x82410681c309e6 0xda4124824b040e) (w 0x23942db88a70b0e 0x15142a387d7010a 0x31449581170a86 0xdd432886e50d1e)) (q (w 0x8a4080833501b6 0x142c37c838d0722 0x12e42278469059e 0x2094375806d1312) (w 0x1bc402d86ed0766 0x1bdc24983d50d5e 0xafc4aa83ff0c1a 0x136c375405b923a)))))))) (q (q (q (q (q (q (q (w 0x185424b838080db 0x1f64124410189f6 0x67c23b41c3820e 0x11ea15fc44d050b) (w 0x2262171c507089e 0xc461c5894b12ce 0x1314193c9bb0a0d 0xa6c06d83908717)) (q (w 0xe8c072810088f7 0x157e2c8824c8203 0x164607083a30701 0x13322c9c1f70a19) (w 0x16c6283850d03ee 0x116a306c2cd088d 0xf720c8c43b0322 0x187230ac58f1082))) (q (q (w 0x2464372461d8de6 0xb4c114848d036a 0x194623485070a12 0x9ba363c2490dc9) (w 0x14341e7c3cd079e 0x1f2e1ad89128db3 0x18723fec33512f5 0x1f2c2d84895838e)) (q (w 0x247622884f69227 0x121a494c423081d 0x12224d3c28f0516 0x1b924ddc48d052a) (w 0x26824dec1b5049a 0x2844e349a187ce 0xdfc21d80430042 0x188417382e90706)))) (q (q (q (w 0xf5c2e485a70b76 0x21041ec4021853a 0x111a173c5ed0143 0x54420949c187ce) (w 0x75c26084aa9387 0x9bc19e86b0938f 0xab422349c98de6 0xc0c1ee49cb88be)) (q (w 0x178e28f85e2939b 0xf624e7c61b09f5 0x11da4e8c2491086 0x11344b6819f04c6) (w 0x10524e9c3e71382 0x12c425549d584f6 0x27560a989d493af 0xf9c0ed89d99132))) (q (q (w 0x1054147841093b7 0x277e117891893bb 0xf9c4e082cd1359 0x278e41f810693c3) (w 0x279614982971069 0x279e1c880b10689 0x9a41d982ad1326 0x12b406d886a93d3)) (q (w 0x441a149eb871e 0x108c4a642b98572 0xa6c1c849ed84c6 0x26b421183ea93df) (w 0x275a4f8c45d106a 0x147c30249d787c2 0x27d6103824893e7 0xefe1df83bb04dd))))) (q (q (q (q (w 0x111c22682d90509 0x81c25884f2850b 0x1f94439824909f6 0xbe41ed85d30b96) (w 0x20ea29fc4210a7e 0x93241dc3ad0466 0x225419849f7840e 0x2256244848702da)) (q (w 0x111a4fcc20709e5 0x10ac13749fb88be 0x27fe03686fa93fb 0x2612500c427081d) (w 0x27da501c40f051a 0xdbc13749f78fca 0x117c2434a0586ee 0x279e4f3838c940f))) (q (q (w 0x26f610389bd1375 0xe3a504c2310491 0x8c41254a0b81e2 0x283e2108a02941b) (w 0xb8e20b84eb05c5 0x2846263821509e5 0x253a509c51b0ab9 0x7dc267494f855a)) (q (w 0x133e11f850c83ef 0x85c30e4a1588ca 0x268e4d18480942f 0x286611e823f0c39) (w 0x281a50dc2311231 0x25f43584a078656 0x270437a497d852e 0x1bb415686eb09ba)))) (q (q (q (w 0x25b41a9826f12fa 0x25f637982970d62 0x28764aa83e71405 0x25f64ff82e112fa) (w 0x1bfa50fc341095d 0x1ff24bec6ef12fa 0xa5c358896d1366 0x1bbc25c82e1143a)) (q (w 0x287643789888ffb 0x25524b6c6f312da 0x25b414682970fda 0x27fc4be87fd0dda) (w 0x11444ac47fd904a 0x71c248496d8606 0x1144010449188da 0x14fa010c39b0606))) (q (q (w 0x258429f497d8462 0x288641289618dca 0xa4c4f64a238736 0x8451186f8944b) (w 0x1b9c35784930dee 0x1bac26e86f513fe 0x8637787fd0dfe 0xe742858a190ce1)) (q (w 0x18541244a19872a 0x1f3c1b1837e9447 0xf5c2e485a70b76 0x1be450c8a278606) (w 0x137437a84210852 0x1f944de88949453 0x1be42e9865108d6 0x18741708a2707b2)))))) (q (q (q (q (q (w 0x28a427982171422 0x27fc25c86f7053a 0x1ff401086eb104a 0x69428548958dde) (w 0x187444a83951366 0x28a42798a11042e 0x27fc01084b90dd6 0x1bdc14e86ef104a)) (q (w 0x97c20f40218ffa 0x18042ef83ff096e 0x12a42a8854d07d2 0x58c25881ed0326) (w 0x21cc23f84f709fa 0xf5c2e685cb114e 0x124c181845112da 0xb64167838c84bf))) (q (q (w 0x724248861c912b 0x25b437c44918c5a 0x107a4d9c4170842 0x8642ef83790506) (w 0x12c40f684f30a9a 0x13dc27e81630326 0x172c453887308fe 0x97c1eb83530b9a)) (q (w 0x1384181845112da 0x1be451086fe82c7 0x27fc35786f102c6 0x137437a86ff1366) (w 0x1bbc3fe86f70dd6 0x113c4ac4163904a 0x21bc37c89890606 0x1bcc20b82970842)))) (q (q (q (w 0x142c1e0811883db 0x174c3f282490452 0x81c10c86e507b2 0x58c25c81ed09e6) (w 0x209437584dd0dea 0x27fc01086ed0dde 0xc0c20b89788233 0x1ff437b84510dde)) (q (w 0x1b8c1188a2282c7 0x209427982070dca 0x8142518a0283db 0xde444c80cf02a6) (w 0xe3c13180f301e2 0x7b427784bb0576 0x137437a82e103db 0xe541d686710dd6))) (q (q (w 0x1ff401086ed0232 0x1bbc181882513fe 0xa7c0bf425f82c6 0x92449f843d0462) (w 0x172409287e50c42 0xf742b285d90ba6 0xa0c0c5859d0b36 0x85c1bc86e50c3a)) (q (w 0x1bc410382150432 0xea41d284930dce 0x27fc08c86eb09ba 0x11443778303104a) (w 0x280a0bfc7fd0dee 0xd4c0bf84f30942 0x137437a82e104be 0x58c41289ff0dd6))))) (q (q (q (q (w 0xf7442085ec82c7 0x1be421081ec82ff 0x1bac26e86f502c6 0x4641ca83ad0ce2) (w 0x1bbc3fe80210dda 0x86170882513fe 0xc144a68491091d 0x10844cc802105f2)) (q (w 0x137437a81630df2 0x1bbc3fe86ff0dd6 0x2672010c82513fe 0x289401083530942) (w 0x58c37c84211406 0x1bfc37584dd0dea 0x1ff441289ff05c2 0xc0c2fc82e28043))) (q (q (w 0x13ca0b1c4210df2 0x1bd40b18a11142e 0x142c0d286eb09ba 0xe5401084b91312) (w 0x27fc37788250232 0x466169826e8043 0x9220b1c2f91199 0x11ac28441ed846a)) (q (w 0x9bc234898884bf 0xa7e19e886f0507 0xb8e254860f0955 0x16a248c0c5112d) (w 0x20944ff802106e2 0x40611981008043 0x25c2277c45f04dd 0x1f6a27bc2ef051a)))) (q (q (q (w 0x1a4441456586a6 0x183e15389e68bf3 0xa92357c19f0309 0x1f6a2cfc8190b3e) (w 0x9ba378c36106ae 0x9a4307438b8716 0x1ff61df83908c1f 0x1134027c04f05e5)) (q (w 0xd6c2b24883856a 0x233613b82ee8acb 0xc424acc2a913f5 0x7841f243118162) (w 0x1ac44ed84ae92db 0xad4376837f066a 0xf9c4e9829b0562 0x1ba437584dd0dea))) (q (q (w 0x17242dd89ff0042 0x1ac619f826e86ff 0xdfe377837f07b1 0x172c439896309f9) (w 0x172e37f86f708a2 0x180e2cd8603096d 0x1bbc1bf85cb07b1 0xd943ef437f8df2)) (q (w 0x172e34786e312f6 0x109c43789250719 0x12e425681f909e6 0x104c0fe84f28dc7) (w 0xc42492c42704ee 0x2624432896385aa 0xcf4492886f04de 0x1bcc2e586ed0dc6))))))) (q (q (q (q (q (q (w 0x1ba42e9854b0972 0x24122e5c9530042 0x172c1ec4905859a 0x1bbc37e837f0dd6) (w 0xac44e9437f93fe 0x200e14b88028b97 0x9dc3f6829505dd 0xf9c158894f1392)) (q (w 0xdfe411837e92f3 0x12da4bdc06905e5 0xa3c177499d93e6 0x26f615a82f29367) (w 0x1f8a4e4c4bb0951 0xb3c24347e38552 0x13744b086f493a7 0x1bfc1bf86ef0dd6))) (q (q (w 0x234618a88d092c3 0x9bc18d842b1299 0x263e131898e93b7 0x1bf24f9c33d0951) (w 0x1f2c137496192c2 0x174a4fdc45d13ca 0x81c1ec86e50fce 0x10ac45184f3036a)) (q (w 0x285e0b6848e8fcf 0xfa430e842109e6 0x12b4254846b03e2 0xd6c1a987cb0a16) (w 0x1bcc32889fb04de 0x81c36346518972 0x120c11487e509e6 0xf5c4c4850b0ba6)))) (q (q (q (w 0x1f9c32882f9120e 0x1bf44b084b90de6 0x208c1bf89ff0dde 0xf5e4e9894c86ff) (w 0x12b2328c29b05ed 0x187444c84c103b2 0x104c235889b0052 0x24420ecc423090e)) (q (w 0xd4c17146c7859a 0xbdc2a5895e8dfb 0x208e151843a8fcf 0x8437485cb12a5) (w 0x1bfc1cd86ed13fe 0x172e37586ef06fe 0xa9c1a089d904dd 0xe441c7891f0566))) (q (q (w 0xfb444c495f8de6 0x257e4af80f301e2 0x109c13c81530825 0xcf41a0826f1132) (w 0xe441c782b3054e 0x22e41ee49618de6 0x17b42a588410bf2 0x22e601086e90bde)) (q (w 0xbdc17c87f50bf1 0x22e449f829b12ce 0x3cc078889904fa 0x257c1f0896101b6) (w 0xe5441284dd0dea 0xe6c37683ad0ce2 0x1ba4377837f0dfe 0x1be437589ff0042))))) (q (q (q (q (w 0x282a2e5c5cb0dee 0x9f420945f98682 0x3cc44c86f582a6 0x20942e5842112c2) (w 0x1bb41d686710bf2 0xe5437786ff0736 0x27fc01086e906fe 0x108c4c384128b97)) (q (w 0x2264137827d0636 0xe3c15982a7067a 0x254a338c6f30722 0x6122e5c6eb0b96) (w 0x200c20746f7856a 0x1bfe02682f68df3 0x9ba3fac2771401 0x85c279480385aa))) (q (q (w 0x28644afc4291173 0xdfc37788250972 0x255437685cb13fe 0x1b8c4b1838a8ddb) (w 0x12e44c48961124a 0x1b8e4bc86f3104a 0xa9c43283110719 0xdfc1ca86e28ddf)) (q (w 0x1ba437689ff0b96 0x54c44446e38042 0x226430e888984fa 0xe3c25680af03e2) (w 0xc6c188461d911a 0xcf41a0826f0ce2 0x142c23584690c3a 0x762188c6f30a0e)))) (q (q (q (w 0xbd420782b30942 0x9bc13b842305de 0x234425f86f30dde 0x1bcc3718311097e) (w 0x1bb42e5837f072a 0x864ff80210dd2 0x20740ecc5cf0901 0x844a94311861e)) (q (w 0xdc441240218dd6 0x8403686fb00b6 0x16e42a82248043 0x98c14689e500a1) (w 0xdfe16c850880db 0x121a2e5c9070a0d 0xdca30ec26f05b2 0x7641ee46718626))) (q (q (w 0x1b8e072838083b3 0xb601680ad024d 0x2462374c39b1435 0x174c1ee46ed8736) (w 0x8e41d689188ddf 0x2096117824a8de7 0x21161cd88451419 0x13f242ac3e70899)) (q (w 0x257450648998466 0x107620e84e8924b 0x13a607380e90a39 0x13ea0f6c20b03d9) (w 0x7a611a824903d2 0x254e0db81b90a31 0x2556118882f1419 0xf161e483c504dd)))))) (q (q (q (q (q (w 0x9221e4c39d13bd 0x221a4b0c22b0412 0x6e409948878652 0xd4c2544963836e) (w 0x6f4422497986ba 0x274e1f38978930f 0x142a4ecc3530685 0x2c41c649df83e2)) (q (w 0x281c1b949ff8722 0xd4c4e24a0186d6 0x27041f382be938b 0x281e0708108857f) (w 0x2194505c27704dd 0x2866437838e90cb 0x202a50dc31b05dd 0x92a405c8ff02fa))) (q (q (w 0x2ac0954a21905e 0xe441aa81188157 0x63c46041198726 0x15ee2bd82249447) (w 0x1abe22686af088d 0x104a513c5e7087d 0xa2c08c4a29852e 0x2302515c2f705e6)) (q (w 0x23fa0a5c14d0296 0x7cc279414d92ee 0x113c225497783ba 0x28be2b381ac945b) (w 0x7da518c29b0881 0x6f450641f78a06 0x11fc0ba8a2c8a07 0x239e13c88e6945b)))) (q (q (q (w 0x2866137833d1431 0x28a2519c4210821 0x9dc4304a3584ee 0x28e645184ee946f) (w 0x121a51dc28d0501 0xb3c2264a3d8856 0x6fc46f4a3f8892 0x290626e872a91bf)) (q (w 0x290e3b684dd0f59 0x2916037807b0c4d 0x291434b806b0c69 0x1a5c06f8676948f) (w 0x37c3414a498e0a 0x1122525c7150d4e 0xc0c1744a4d88c2 0x294626e8754949f))) (q (q (w 0x1d8a529ca4f0e95 0x9a41714a5589ba 0xa14223839108ee 0x1a4a52bc05700a6) (w 0x17ea52cc71f00f6 0x17ee3d08013001e 0x1c3c009800f0d69 0x4c2eb4a5b802a)) (q (w 0x1a8400a86a1001e 0x4c00a86b894bb 0x22ea52fc729001e 0x22ee244848f05aa) (w 0x9fa530c27d0065 0xf9c20a4a6393ba 0x299e1aa834294cb 0x132e26588ed0999))))) (q (q (q (q (w 0x13361cd839d0d11 0x19ca344c32b091d 0x1222476c70b073a 0x176c0924a6988ba) (w 0x1e12536c51f14d7 0x1336266867b075a 0x1772537c4b90a11 0xb642394a718ab2)) (q (w 0x29ce20b841088e7 0x22a24cbc4b1132d 0x114435244cd899a 0x1424239850a9153) (w 0x29d60cf8a5c88e7 0xb4c430886f07a1 0x26521e8c361079e 0xcc24cac4f3052e))) (q (q (w 0x86443a4a7784d2 0x71c0e48a5c94f3 0x29f625183ea94f7 0x29fe132832b13d9) (w 0x123c235816714b9 0x164c46e4a81890e 0xf44286459388ba 0x108424443d18a12)) (q (w 0x2a1602a80f49507 0x1a84483842d142d 0x13cc27f8486942f 0x10b43508907142e) (w 0x285e22e850889ff 0x2a1e35184dd0d31 0x7d42794a898842 0x284427f8a5c83eb)))) (q (q (q (w 0x227435144ff9512 0x12e40a38a810822 0xf7245cc8351172 0x8a4195869d109e) (w 0xbe435083d10f96 0x6d424286930526 0x27e412444859172 0x1a4c1ee85d30fca)) (q (w 0x1a74262850b0452 0x1224234837304de 0xa4c17c86a1090a 0x13fc5448a5d1172) (w 0x131c0fa850a890b 0x7d654484ff090a 0x9ba242c29d0705 0x8f428544ff865a))) (q (q (w 0x1bf622186fc909f 0x13c40b882970869 0x53c09881d482e3 0x27c28d855d0ae6) (w 0x6bc1108225003e 0x161c3f78579035a 0x892278c17d048e 0x1fbc2bc81af0086)) (q (w 0x91c27885871173 0x5f445c44f182fa 0x27e60be843c9173 0x13ac25583e7150d) (w 0xa5c14687ec9503 0x12f40a88a5c9513 0x2a361f384a91517 0x2cc2528a570bad))))))))) (q (q (q (q (q (q (q (q (w 0x295c54584aa94af 0x119c1f38a3f151a 0x9bc15489c108c6 0x12aa545c6a113a6) (w 0x104252bc4a914ae 0x118c52b84eb1516 0x9bc4ac82a91382 0x9f41f386a113a6)) (q (w 0xaa43584a5784ee 0x67c0c189c10bae 0x9dc13e86a114ae 0x9bc19f85d68d63) (w 0x1ac42268a3f056a 0x9dc13e83e70d42 0x297421484108d63 0xaa44e08467151a))) (q (q (w 0x12a425d84bd04de 0x9dc1f386a10d62 0x694081866e88cf 0x113c23b885b034e) (w 0x119c43a46b18d5a 0x9fc006834288cf 0x295e13782ad10b7 0xae41a082b70bad)) (q (w 0x291c0da80928573 0x1a9a545c1b3035a 0x29141758307091e 0x29d2522c0930c4e) (w 0x261451f89c10852 0x1a84146826f14ae 0x12f425d846707ce 0x76c2eb4a7590ea)))) (q (q (q (w 0x21d427584110062 0x29d653a83e7095e 0x12a435789d314ad 0x2cc2eb827b07ce) (w 0x1a8453a84a90956 0x21f213dc46707ce 0x25d452e8465105a 0xf9c25c84ab03ae)) (q (w 0xadc37e84a8905b 0x9ec0c18449089a 0x12ec48646fd87ce 0x29740c18a3f0dfa) (w 0x9ec35081d712ea 0x2a2a37ec3e710ea 0x59c0b48a451092 0x12c52e88ad0d1e))) (q (q (w 0x52434b8175033e 0x113451f82b88097 0x12bc13d800b08ce 0x5a61f386fd0daa) (w 0x236423382710095 0x10a420880571382 0x9ec0b4818314ba 0x1bf425584bd105a)) (q (w 0x59c51c83e710ea 0x270452e84290822 0x12f40b480570306 0x9ec37e84ab0daa) (w 0x12e1f386a110ea 0x5a622f842304dd 0x5a421a8263057d 0x12ac36a84bd0982))))) (q (q (q (q (w 0x60c4e08a5d03ae 0x10540b586a100ae 0x60e02587ed07ce 0x60c13dc1410309) (w 0x129454084d08573 0x12c3f682b906ae 0xd5e0a985d68573 0xae425544678166)) (q (w 0x105427a818308ce 0xd5a15cc04b07ce 0x14321abc41503b6 0x12e443a4467872a) (w 0x12bc25582b90d5a 0x12c1f3818306ae 0x11944e38a5c8307 0x12c3f6841502d6))) (q (q (w 0xae61f381830892 0x189c52381c11169 0xd5c46c82b50126 0x10540a487ed082e) (w 0x1124227844d0096 0x12ac34783e70306 0x99414a829909a2 0x1fb420a816b086a)) (q (w 0x68c0a086a70096 0xae451f8477034e 0xa661f381830892 0x1a441ab80550d61) (w 0x12a419e83590d36 0x9bc25d86d10daa 0x1fb43508299084e 0xa6c51f84490096)))) (q (q (q (w 0xae41f38183089a 0x29740eb86d48533 0x1a8414c8a4d02d2 0x12c3f6841502d6) (w 0x12e1f381830892 0xbca02ac05501ed 0x8fc28841838562 0x2cc0ee4299879e)) (q (w 0x1eea15cc1f3094a 0x7441794357853a 0x1ac602586a88d1f 0x22ec279835d1471) (w 0x98c15e87d28dfb 0x22b621688ba905b 0x22d6133826d06f1 0x15641308005029d))) (q (q (w 0x57420f85dd0bbe 0xb44179400587e2 0x28e6231850c8bbb 0x9ba522c2d50895) (w 0xb5448444c98992 0xa4c48383d10a16 0x211e11788469213 0xb7403182410a19)) (q (w 0x98c134837885bb 0x7de1b081f6949b 0x185a1b0c4bf1355 0xc6c51e4617802a) (w 0x1b6149806c9357 0x180a0b4c3fb02d1 0x9442cf460387ea 0x265645089948b3f)))))) (q (q (q (q (q (w 0x22b214cc1430531 0x50c48548ad8276 0x1b3613186cc9217 0xb720a5c11f0295) (w 0x98c4f8406580ca 0x19616d806485bb 0x12aa16dc70f14b5 0x3d2268c6d509a2)) (q (w 0x260a4f8c00b001a 0x28aa4c1c7ed07ce 0x277421a4a578562 0x21bc1574a5b8822) (w 0x15c0c242af9432 0x61250cc449088e 0x21f44e080570332 0x178e2f1841e94bb))) (q (q (w 0x29d62248a3f08ed 0x3c00980150c11 0x298c20a47a58f4a 0x2c15a851494c7) (w 0x2a0614e83848a2b 0x1102545c29d0881 0x132c12f45eb8bd6 0x540964a8d88d6)) (q (w 0x2a3e1fb800f0026 0x160a548c015024d 0xa6c1c145838aa2 0x10cc14a89b29527) (w 0x10ce2e788fe852b 0x11f24d9c37501a1 0x265c27d4a95889e 0x12c35249978702)))) (q (q (q (w 0x85c5474a978d52 0xd9c0854a99842a 0x24e649c850a9537 0x91e0d78567048d) (w 0x2a7600a800f0251 0x54009800f0d79 0x13643bd46bd8ea6 0x2a7e06f867a8ea7)) (q (w 0x1c42550c1091042 0x289c4134aa389b2 0x13643b44a2782fa 0x2a9e25c84f2954b) (w 0x2aa63a7829d0ee9 0x1eaa555c40705d5 0x3b454f4aad89b2 0x394076866e953f))) (q (q (w 0x2ac60708672955f 0x194c34880c50e0d 0x6bc40888209567 0x5e0098016956b) (w 0x4c00a800f0be9 0x542fd4ab78f2e 0x6bc42482e88bf7 0x2ae614d843e9093)) (q (w 0x2ad255dc4d30e31 0x1ac4104abd80d6 0x2b060be8abc957f 0x92a561c323091d) (w 0xbb2562c63b037a 0x6fc1254ac780f6 0x100c0ae841e9593 0x2b3603d874e9597))))) (q (q (q (q (w 0x225a567c07b0215 0x9ba568c1bd00d6 0x15d43024ad38fea 0x15d60f281d5096e) (w 0x2b5647c87cd0e5d 0x27e24aec95d1055 0x16c1c14ad788a2 0x8ac10584f095b3)) (q (w 0x296a56dc4d309aa 0x6140d6813b0292 0x270443e805702ea 0x28343b94add87ce) (w 0x174c33c87e5079e 0x1d9c1ca83db108e 0x2b7e1d2859a908f 0x196a4dfc235137d))) (q (q (w 0x44c33c4ae18222 0x2b962c38a0c95c7 0x2b9e1d483a50b39 0x29b256fc3a915bd) (w 0x12ce27c84b3096a 0x178a536c10f0c6d 0x7c0a74ae982ca 0x18da575c1ad035e)) (q (w 0xc341ee4aed8226 0xe9418188ee95df 0x23fc577839b0752 0x21cc453884111f6) (w 0x92c2c4858d0b1e 0x2bc64ee826e91df 0x2bce28c855915d5 0x1f5426983e70edd)))) (q (q (q (w 0x2044574af58ee2 0xb1e163845895ef 0xeb43b085f90cf1 0x20f222cc3950736) (w 0x13944e84af992ce 0x11ec22049cf939e 0x27462bc8621044a 0x2bee03f82b305e5)) (q (w 0x13ca57ec0e90a25 0x1ff44ec4aff8842 0x2c063b384f3084e 0x2c0e31b832f0919) (w 0xac43b080ed128d 0x3cc57c49478536 0x1d841ca84590722 0xcf44688af98736))) (q (q (w 0xeb425687610cf2 0x13e427e84b10736 0x21cc4a3844b089e 0x9242c385890b76) (w 0x20aa582c2310ece 0xa2c3f2848f036a 0x5a427c87ed0c3e 0x12ac36a84b104de)) (q (w 0x21f41f3844f08be 0xaa4225482b8462 0x1f944fa4b0788be 0x117c156844a93eb) (w 0x25ac167894c9613 0x19e421084f515f2 0xbe41ee4b0b875a 0x2c2e29f8b0b161b))))))) (q (q (q (q (q (q (w 0x2c3e57b82b31079 0xd0a423c8470fb5 0xcaa588c4af0daa 0x22044cb4b1386d6) (w 0xc4c366499790e6 0x89442c810c962b 0x8f411f86c0821b 0x2c662128a68962f)) (q (w 0x11ac28689bb079d 0xf6c22784669637 0x163c453884108fe 0x16f42ca44678b1a) (w 0x16f64dd886e8b2b 0x36c07683910ec1 0x2c7e1ce86e2963b 0x142a590c0df0445))) (q (q (w 0x10a45534b238972 0x113c17c896a964b 0x2bfc25884f907ba 0x123a593c7690eda) (w 0x2c363b68885161a 0x1bf4594c35d1215 0x1db44428a8315fe 0x1d2a37ec7690ece)) (q (w 0xdac3444b2b80f6 0x2cb63b3876d110a 0x1ec3a589471455 0x1d8406d876700d2) (w 0x275c27c4b2f81da 0x28c451549d793f2 0x2bf60738afc9663 0x9ba599c39b09f5)))) (q (q (q (w 0x13144684b3588d2 0xb9e17389f8966f 0xb8c1f083e70ed6 0x113c1ca83cd0782) (w 0x1d8c25c8a6f1646 0x14c3574b398ed2 0x1d2c15888551456 0x1bac3b3806900f6)) (q (w 0xac45294b3b87ce 0x1b441c54a538536 0x142a368c26504d2 0x1c428d4b3d90de) (w 0x12fc2854b3f80ee 0x2d0e22e848c9683 0x6f43b68637065e 0x2bb25a2c1b5037e))) (q (q (w 0x12fc5784b47837a 0xf2c33c4af187ce 0x2d26114822f1646 0x265a5a5c811035d) (w 0x20f25a6c39b01da 0xab415b826f13aa 0x42406d8b1d123e 0x1c1c3b38af51676)) (q (w 0x77c1f249d58faa 0x74c07383e109a2 0x8944e881b9036e 0x1dac0be84f11062) (w 0xe6c22c876113aa 0x1ce426a89cf072a 0x124c3b886bf0eca 0x161c2bc87d70dd6))))) (q (q (q (q (w 0x1c1c3b982310492 0xa7456c4b4f8ec6 0x2d3e5a7869896a3 0x1dba5a9c4d30ee1) (w 0x2d4c3b74b5589a6 0x28aa5a7cb4f16a7 0x2d5e22688d900a6 0x18dc1918b0f15f1)) (q (w 0x19e40df81bd0eda 0x11641cd8761075a 0x115c0be8af295f3 0x21cc4ea84f90ed6) (w 0x161c2c487d70fde 0xffc57c824b09ca 0x83c35f87650faa 0x1d841ca86eb0416))) (q (q (w 0x1a644e784590736 0x1d8c38382310ee2 0x258a272c773169e 0x28344a88af995be) (w 0xf92587c5870b92 0x5f44138221036e 0x42c084876b0132 0x1f5c3f7857913aa)) (q (w 0x13943a5807b161e 0x1afc3b2873908b2 0x1bac249820b041e 0x273c1cd8761072a) (w 0x8c43b88699169e 0x2d4c3b987630e0e 0x3b44358b4c88b3 0x161c2c4857909cb)))) (q (q (q (w 0x85410b86c090d7 0x1b0419e8998961f 0x117c216842b04de 0x1d9c246848f08c2) (w 0x18642dd899e885b 0x113c4b884fd0536 0xc8c561848d0856 0x283428181b50c6e)) (q (w 0x8c41cd886b12fa 0x66458249718ec6 0x2c1638381f9161e 0xffc27b856511a1) (w 0x2d3623c8767164e 0x251c5a682071609 0x162443985870b76 0x6d4125858f1082))) (q (q (w 0x2cc24a3c7070462 0x6b403480db080a 0x5f4413876912aa 0x21044a3876b1616) (w 0x161c2c787ef0c42 0x8c43b381b50496 0x1bac4b887610ec6 0x1c1c3b984590d32)) (q (w 0xcf40de8846928f 0xc8c468831b0c6e 0x1c1c3b3842d05f2 0x247c46848478ec6) (w 0x113c06d83e9091a 0x21044eb82251616 0x74c2bc862110e6 0x20c42c385890b1e)))))) (q (q (q (q (q (w 0x1d8c11887670492 0x1dac0be89710ec2 0x52c0dc81ac9063 0x78407480e707ca) (w 0x1fbc2bc8221044a 0x27ca582c17d0462 0x10ac13789f38976 0x18dc1918ac30d9a)) (q (w 0x62c58285870a06 0xffc1f4897f0d82 0x22b441882070dfa 0x1d844a388470ed6) (w 0x1d9439c847912e2 0x11643b987070ece 0x20c637586990926 0x211e0cc81a30895))) (q (q (w 0x114445c88ef087d 0x92c2c3862102fa 0x2572477c231037e 0x2c742258395089e) (w 0x1f5c123810902ea 0x91e118824b0b0e 0x60c4aa82f91459 0x161c2dd8069165e)) (q (w 0x6fc125858d114e 0x23c24a3c2b10462 0x81c2268205094e 0x5240ba80bf01b6) (w 0x23140858109048e 0x1dac15889470362 0x1f5c3f7876111de 0x6fc125858710d6)))) (q (q (q (w 0x1d9439c88310eda 0x1a6438387730462 0x15d2418c6eb0ec6 0xe0427d834d0146) (w 0x215c44088730446 0xe6c07688210a86 0xbb414d82468147 0x32c0a584070412)) (q (w 0x8c00485330aa6 0x169c08481b101ce 0x5ec0bb87d70fde 0x92c46288390b0e) (w 0x1ec35f87650e72 0x1a6437588310e96 0x8c422c84e10926 0x27aa073c7070ee6))) (q (q (w 0xcf41ad83dd0fee 0xca4196826f0976 0x6f4216863705f2 0x1d843b380e7036a) (w 0x20c43a5807b0146 0x138424986990dd6 0x1d8c3b9823108b2 0xefc4e840e78e0e)) (q (w 0x113c20286791376 0x6cc4eb8b0d01be 0x188443988410212 0x16242c787d70fde) (w 0x81c0fc82490b0e 0x23140da84790ece 0x1d84073876b02fa 0x20c43a5807b0146))))) (q (q (q (q (w 0x138424986990dd6 0x1d8c3b9823108b2 0x11b44fe414b8e0e 0x13fa0bdc48d091e) (w 0x5ee0bd84058652 0xfa44bf86c112f2 0x52c37e83ff085b 0x11e422c8767115a)) (q (w 0x18dc11888c5036a 0x39c3b5817d1192 0x1d2c03d87070ee6 0x39e37586991062) (w 0x25bc0a5c3951639 0x169c420810914a6 0x161c2c7876b0fae 0x6fc181824b1016))) (q (q (w 0x28c3b080e70eda 0x1bac418874b00f6 0x116427084930d32 0x1c1c3b187730462) (w 0x39e0be82208147 0x18dc0e481c70d81 0x11b60da88c500de 0x894110809f12d9)) (q (w 0x154e26c8b2689ff 0x163c42084d91619 0x227437e45758ec6 0x4723fbc2070dfb) (w 0x116410c8b0f038e 0x21cc42085530e42 0x6d412585890b1e 0x1c1c3b982310ec6)))) (q (q (q (w 0x1c84051876f08b2 0x2a0c55245538eda 0x1dbc22c8b0f08c2 0x1db42a986fd0146) (w 0x154e39080a308b2 0x1c404d83090ae1 0x267c4b7822300ee 0x3b441087df108a)) (q (w 0x16ec2bc87d70736 0x92c2c788410b0e 0x294a2b8c231037e 0x91a418c2b11656) (w 0x81c4e6874b128e 0x1d84418858f1082 0x169c35f84370ae2 0x8c40df824b0b0e))) (q (q (w 0x1d8c37587070ee6 0x2cc15c8b00848f 0x52410288f10cf2 0x6c405f80db01be) (w 0x11644a3810b0212 0x22743b487ef0fae 0x161c2d388310146 0x15c43b082310496)) (q (w 0x1c1c3b18773086e 0x42215cc1bf0d7e 0x1d2c03d896f0296 0x1d8441882470572) (w 0x1f5c2d388410ae2 0x6fc12585870b1e 0x1d8c35f84370aa6 0x1bac38387730462)))))))) (q (q (q (q (q (q (q (w 0x18da0a5c6990e42 0x6d40e3882700d6 0x9242c385750fde 0x1dcc1188207161e) (w 0x28c3b784590e0e 0x210459342478eda 0x16242c7889d10e6 0xae611887630496)) (q (w 0x1bf221bc29b1639 0x1dcc12382b9036a 0x1c1c3b580a308b2 0x52c3b588ef0dd6) (w 0x1c1c3b287390d32 0x1c8437587730ec6 0x228c14f83428147 0x12ac254897903b6))) (q (q (w 0x20f20a5c7670972 0xa5c1e74247819a 0x227214fcaa71646 0xf9c4e342b994de) (w 0x8944c5838288b3 0x92c2c385790b76 0x1d8448a8679045e 0xe543b3886f079e)) (q (w 0x15c619688ea8aa7 0x15d6051845916a9 0x26ec360819b07a1 0x297443e8b431632) (w 0x15d45aa845d0ece 0x15d605187710faa 0x1d2c43e86f71381 0x185423e8303089e)))) (q (q (q (w 0x2bc237bc58d114e 0xf3c286850b08c6 0x92c114822f0cf2 0x10444ee84170dee) (w 0x1c1c3b386c102a2 0x1bde22c83e7037e 0x14342b683950141 0x5240ba819b035a)) (q (w 0x4ec2328a5b10fa 0x1db40df83e70dee 0x1d8c2ba87d516aa 0x1dc437580a30e42) (w 0x15d603586988143 0xb0417285a10545 0xf741e484410ab6 0x188445c884115d6))) (q (q (w 0x161c2c7820f0fde 0x92c46284f10cf2 0x1afc39c8229162e 0xb9a160c70702fa) (w 0x1424285844f072a 0x13044e383e10582 0xb062498707027a 0x21041ee816313f1)) (q (w 0x92c2c3858f0c42 0x1104162845a82c7 0x15a447282c593f2 0x15342f9855b15d6) (w 0xf840b1822d0a3e 0x55421281510822 0x1ce456d82c10d82 0x13d43b186bf0eca))))) (q (q (q (q (w 0xffc383817d0ee2 0x15e427f416388f2 0x92c2788587041e 0xa7442442c182fa) (w 0xc6c31b874b0aea 0x23ac3b081c705f2 0x19e41e783c11636 0xb04114822f0a1a)) (q (w 0x124c0b1818b08d6 0x1afc3b387650e72 0xffc383817d0ee2 0xf920b1c77116aa) (w 0x38e110822501c6 0x38c2be88e10589 0x147c1f086790be6 0x1d940ef89c7047a))) (q (q (w 0x1c1c0be84f50d7e 0x27d40b940e38926 0xf844fc803d0bde 0x104c227893104fe) (w 0x12242478ac30822 0x123a01ec42502a2 0x244213fc423065a 0x12b4284850b08d2)) (q (w 0x1b040eb84c101c6 0x11e43838767007a 0x12fc13740e384fe 0xf3c286850b08d2) (w 0x1d9c114822f0cf2 0x24541ca8b50858b 0x12fc1b085070ec2 0xca411f874b04de)))) (q (q (q (w 0x11ac24683d10646 0x5f43b382c501c6 0x2d54071c27f0e0e 0x6f40dc81b70c6e) (w 0x1dac3b88163036a 0x139c23e41638faa 0x229c16084f108aa 0x6fc125858d09a6)) (q (w 0xb964ad850c858b 0x21044fc82e7889e 0x2bac2b4856d11ca 0x15342ed855b024a) (w 0xcb6249817d0a3e 0x110413b829b05e1 0x296c28683e1079e 0x1d2c0348149089e))) (q (q (w 0xc0c41381ad0376 0x1fbc31088a705f2 0x9342c3858d08ce 0x1d9c1968155041e) (w 0x8b411481bf02fa 0xb1411786790456 0x1c1c3b8876d07fe 0x2d5439c87650d7e)) (q (w 0x2843b587d502c6 0x28c3b187210ee2 0xe5448c40a18dd6 0x117453789890452) (w 0x27ea0b1c769113a 0x6f45a186370652 0x58e3b38163036a 0x22742bc89b510f5)))))) (q (q (q (q (q (w 0x2c3a0ddc24b0b0e 0x1d9c25c829f04be 0x8a41178679113a 0x97e383817d0376) (w 0x97c0da814b1139 0x58c3b583e90297 0x1f4422541638ed2 0x1d2c114846d02ea)) (q (w 0xf4212fc76711a2 0x172c262825f0526 0x1d9c22e883514d2 0x97e0b184211422) (w 0x14740a3849309bd 0x52400f809f0822 0x22e40d682250442 0x23142c387ef0af2))) (q (q (w 0xca60be83ff0496 0x18dc235803d0d81 0xca40da81bd1506 0x138438386bf0e72) (w 0xf63b584211422 0x269c4c28b370531 0x103c360846b12d6 0x19e459c814712ea)) (q (w 0x97c01e8229045e 0x58c1ff84211422 0x58e3b187070ece 0x11f41ca844f1311) (w 0x97e55384171232 0x2c3c232895b1311 0x1da426c876f04be 0x21042c688a70eda)))) (q (q (q (w 0x1d8c114824b0b1e 0x11940cd887c8533 0x1634453825f161e 0x1d2a196c2290496) (w 0xc0c03282df0552 0xa341ee826f05f2 0x13cc20987cb03ee 0x73409e842902a2)) (q (w 0x163c4208767039e 0xa6419682290496 0x1bac0b1876d037e 0x2c3c39087630146) (w 0xfc31b40658142 0x1f2c47a881d06f2 0x10a40a8841302e6 0x154c283403f8ec6))) (q (q (w 0x1b0450884c7084e 0x163c4208065007e 0x6fc14c82290496 0x28c37581630eda) (w 0x28458787070e42 0x140445f847c807f 0x229c587803f089e 0x6fc114824b0b1a)) (q (w 0x28c05081630eda 0x1a6201fc7210dd6 0x19633c870701be 0x2c7c3b088310d31) (w 0x19e40328223093a 0x1dbc01f823f1156 0x169c2dd8299065a 0x8a412585870af2))))) (q (q (q (q (w 0x1db40df87630e0e 0x1bac39080a102c6 0x97c3b7403f8146 0x92c2c684d9114e) (w 0x19e414f889c82e7 0x1d9c5878173045e 0x5ce3b487630e0e 0x1da40b984650571)) (q (w 0x5ce0b1876d037e 0x28140a88a3506f1 0x284427986c1098a 0x113c231847d082e) (w 0x2104181874b05ca 0x16342c78467114e 0x73658787630ece 0x5440fbc28d0825))) (q (q (w 0x131c2a986c1084e 0x97e38385090a1a 0x28140a881f706f1 0x284427986c1098a) (w 0x23ca0fbcb0f0ece 0x109c14cc26f079e 0x19e412f846303ee 0x1d9c0e6824b045e)) (q (w 0x6fc48c41cd8e0e 0x87c549844a83ef 0x15bc2dd81ad02ea 0x104c2e985c90292) (w 0xf043b0828d07b2 0x109c0fb822f0cf2 0x119428683950aa6 0x1c1c01f8173039a)))) (q (q (q (w 0x58c3b681bf0ec6 0x1bac39080a30142 0x1da41f481ba807f 0x19e407282a282e7) (w 0x2c5c22084530606 0x10a424d847d0902 0xffc1948597082e 0x146c28b85a302e6)) (q (w 0x894110801f013e 0x188445c88a7035a 0x161c2c687ef0af2 0x1ce4114824b118a) (w 0x5f40df84e10d7e 0xb8a0ddc7070ed6 0x12e43688b230782 0x5cc1178679113a))) (q (q (w 0x6fc3b3876907d2 0x5ce3b5817d0eda 0x229c42082e708f9 0xca42c6858f082e) (w 0x138435f87390496 0x6ec383876b037e 0x7de2638472839b 0x2ce40a389750d82)) (q (w 0xffc0e6822f0cf2 0x58c3b681bb02e6 0xa8a0e6c7070ec6 0x126c03e844101da) (w 0x145c2cb852d0b46 0x114c181830f0a36 0x11f4240801f013e 0x229c0d682250442))))))) (q (q (q (q (q (w 0x1fbc2bc86211172 0xca42c3858d082e 0x5f40df824b118a 0x2074536407d87fe) (w 0x13cc262828d06f2 0x21042c3824d040e 0x5240d6856d0fde 0x6fc3b18411081e)) (q (w 0x1b6212fc1630eda 0x97e3b3825f084e 0x93423e8aef15d1 0x1fbc42085870bee) (w 0x277414c42b98ada 0x11bc15c81ad0292 0x2ce40a3825f089e 0x1f4117822b0cf2))) (q (q (w 0x5cc1ff81cd0316 0xfc3b5817d0376 0x13840b1876d037e 0x1d9439c86eb0142) (w 0x1d8c38386bf0ece 0x1b6201fc0a30e42 0x82c0ea407d8ae2 0x5d40e985731056)) (q (w 0x894111809b167e 0x8c407687df1042 0x2862bc87d70926 0x247c051ca8904dd) (w 0x272c59d810901b6 0x1ce43eb80a10ec2 0x1c8438386bf0ece 0x1232050c69907ce)))) (q (q (q (w 0xcbc13f897909de 0x283428181b50c6e 0x1c1c3b380a10b0e 0x2861f3803f0e42) (w 0x113c27c84e308f9 0x1fbc43988a715ba 0x28342c385890b1a 0x8c4050876d037e)) (q (w 0x1f543b887210e0e 0x6d40de8b028143 0x1ce422784570582 0x8c401f86bf0eca) (w 0x27e20b1c7210e0e 0x6dc47086190966 0x25542be85790372 0x5ce0be8231044a))) (q (q (w 0xe3c088833d06f5 0x37c3b08679077e 0x5cc06d869901da 0xb143b68a7f02c6) (w 0x1ce424980a10ed6 0xfc35f87670eca 0x1dc439087070462 0x1dcc37587d507fe)) (q (w 0x2082050c77116aa 0x2afc576416380f6 0xc7c4c7837282e7 0x117c1b941bb8ece) (w 0x73631b832f091a 0x161c5068503036a 0x1ec3b388210fae 0xbb20eac1bb0e96))))) (q (q (q (q (w 0x19420383b7086e 0x1fbc2d381090362 0x1c1c50685870fae 0x1ec3b9803f0e42) (w 0x732032c6eb0d32 0x1d8403281b5037a 0x1da40dd874b03aa 0xfc39087070ece)) (q (w 0x1a6437580a10ee6 0x7362108a008377 0x28401f87670376 0x74c1d189968377) (w 0x3b40b982230cf2 0x74419e87da83ab 0x2c541b9425f90be 0x1943a542998ece))) (q (q (w 0x22740ea87610532 0x284118803f0ed2 0x15e43eb85890d32 0x1db40df8a0d0b0e) (w 0x1c1c3b986eb0376 0xe8c37140658e42 0x88c33c876f093a 0x756076817303aa)) (q (w 0x4240d8802309d1 0x124c59d84df1072 0x1bac38386bf0e72 0x27a41b9429987fe) (w 0x7543b082990573 0x1fbc2bc85bb00ca 0x28342c385890fae 0x1a640dd876d037e)))) (q (q (w 0x1dcc118803f0ece 0x28427087210e0e 0x1ac41340658dd6 0x19e40898637168e) (w 0x1fbc2bc822501be 0x22b421641bb82fa 0x18dc596876d07fe 0x283428181b5037e)) (w 0xfc3b381bb0b0e 0x1c8438387730462 0x756032876b0142 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,564555065922452710034360025104),(16,46),(22,116009685147786),(30,5132066196709851485022255470575663),(31,1835094),(37,133606435250206),(39,936862535503929483),(40,8634058125577939419334),(42,119860391796882),(45,1562782060006162458),(50,16913358934),(54,1139543211507310793),(62,626470506366937860168507170961),(80,16913465430),(81,8966176092744169717964),(85,98416425255046),(91,2951834876848101343246),(113,2821375062122450025028510306109025066355621928),(115,11585037196439035723823),(125,2951834876848101343249),(128,940939013525403965817992208413),(134,18136064199188363872485390),(140,8412701700842472407194),(146,194621209362531),(147,91819019944070),(148,94018043199622),(149,98416089710726),(150,124804368777350),(153,14905419600110310195234),(154,92918531571846),(155,95117554827398),(156,99515601338502),(163,16242262243),(165,5132066196709555778680069581971503),(166,37783101309056312685494320),(167,1324114368224616454),(177,10551947481162623344671),(180,8892398125847945208020),(184,16108036281),(185,708169710341278354127226003487),(189,75264524628591469214933137),(191,24361312336),(192,10994736881380184383498),(193,1058466322915647630),(194,11544125578),(195,15704883371),(196,15704875146),(200,7383693401798483610300883088785451),(221,8377192271667757113652892941017119),(225,2398346976348290105366),(230,9187564045425673273569),(231,16107577488),(232,1026944424327389391),(234,1135040702531887135),(236,508963939007725616),(238,133052988022930),(244,14020966716625669070901),(246,1441220608355999797),(250,1139547611097038878),(251,76473745650166568704188588),(291,689133765377704022),(303,73450914538247790649811151),(304,14499591248083033849922),(317,12148105354),(319,1085494517279621265),(321,626472924476876542457211945160),(322,9298240006267967611082),(330,8855486620551492485288),(335,76473745663674069051441309),(336,623997044324487282064988283088),(337,12175256455500821782538),(338,12175328513094859710474),(343,76473524235186243129000075),(348,9187568549025099292891),(349,8634067138824709456076),(351,76171292834334579537576138),(355,2515288693821595332952751874785324),(365,98967590600762),(366,626470808782878213465190285513),(369,1099011914909565140),(392,508963939007463441),(398,1026937277300465809),(403,9335151511563212128460),(404,21377048646848332356327996027207152134279357915170),(405,1085492869623087313),(411,2028466291749516060052333485178886),(413,12470512451469814947858),(427,9298212923638247186507),(438,125359426732185),(441,136904500322508),(447,1139544860976062652),(453,626472924366164552817562976456),(471,2028478672963555933725056765018140),(479,1026942225773822109),(482,1026944424931295389),(484,3579078213603831447581),(487,1139536064882999453),(488,9335115476167445512380),(491,9298244509318241714379),(498,34458075442046894512341010),(500,15705358563),(501,16242229475),(502,127008761307271),(514,1085492868750647441),(524,166578092195854),(526,7627077364375599745628965194629160),(527,13282196222757367775272),(537,13023964328121953026096),(538,1117024664621220008),(556,1139544312159985845),(568,1135039063399416012),(570,76171219020335037466517712),(571,1135039063399170220),(573,120960976511003),(578,12765628834750780792858),(584,26296534905575736283963406),(603,13724918087124272185396),(612,9335156008563756302517),(613,9150688575525389566132),(614,1135030266030686301),(615,1139540462862180509),(616,9298276039463032750258),(626,8458542304514273450104985848602655),(628,123615100291544634567647238),(630,1121531012893655225),(632,155186539809360769894013406616960666820642),(635,126457797533898),(639,6368958896100940945220405467365416),(641,11806479192865622056977),(649,14351864145614343323654),(650,1058472370161959051),(651,14647012050793696149510),(652,14315123789751604543522),(653,14942159955973048975366),(654,15089733908562725388294),(655,15089887040847405711394),(656,3023169),(657,3514655),(658,3547451),(659,1860030631871299598),(661,3318029),(663,3481873),(664,3547409),(667,3547417),(671,616566985867709923647262564412),(672,76473450461721297466007696),(676,16644833376),(677,3547423),(678,14499591230488700059682),(679,14647165183078376472610),(680,14794739135668052885538),(682,1765477032278147158),(683,16309330098),(684,3186983),(687,4169432579004432842800),(688,3219755),(690,129207314849999),(691,2629935),(693,3481903),(695,3547439),(700,3383611),(701,1364623676401860634),(704,1418702609883824188),(705,11695686131284848214050),(706,80273610948675),(712,12765709898993713274909),(713,1139543212648267957),(714,86744375574962615928217629),(716,14647165200672710262850),(717,14942313105852063088706),(718,15052993570294320398402),(719,262473514573395310948597170186),(723,3383631),(725,3481935),(726,3514703),(728,9335169527061367455956),(730,3383639),(731,3449175),(733,3383643),(734,76473450484243694521901232),(736,3514715),(738,1139547611231568050),(739,80273610948709),(741,1139544861982884049),(743,3023201),(744,193528878342224),(746,3219811),(747,80273610948638),(750,936862535705018509),(753,2434149150677748454006948261855266),(754,34156139382775536758947882),(755,2973999),(757,1562807901146923050),(762,1035908187906162790),(764,1094495670428213395),(765,8929251051358054056050),(769,297140974714950986839901093940),(771,1080944184179867760),(772,1116972981198831736),(773,1053922586415644778),(774,1062978719844114637),(775,1089992070801252557),(776,3449209),(777,16913465468),(778,21542740048),(779,1026919683100868776),(781,25569271900),(782,72846340947973834312122568),(784,3383659),(789,11806461178467112427545),(808,113812742193227),(824,1121521666642026703),(836,8892375604000980631728),(838,4169450593402942357552),(839,8412728724089839632526),(855,129207784521866),(856,129208119345182),(858,80273610948666),(860,80273610948672),(861,282270278151781429998077952006),(862,927840490828922958),(864,98967590600790),(866,1008886590141939808),(867,1026942225236975816),(868,7822338331537795268742),(870,1035948324778795213),(874,133605831123122),(878,2914918868503522131982),(880,1135006073687965820),(884,4612122917623384465456),(886,4612122917623384473648),(887,28991823952),(888,1103511116020621519),(889,563003284097728541),(890,127558852665479),(892,9150666051479402201286),(895,932356186828923019),(937,126458467868762),(978,1116991675178483832),(980,2031674),(996,13429788191944845393964),(998,9664602161),(999,12322934001327489499206),(1001,113813011112078),(1002,2031846),(1003,3383583),(1004,2629919),(1005,1058466873409683663),(1006,157784281153584),(1007,1288079525166702614),(1008,1288165847500521494),(1009,1058459725644046478),(1010,3547457),(1011,15975812724019299606550),(1012,157784281120816),(1013,1008859099196284955),(1014,1094503917638443206),(1015,3383599),(1016,194065882890262),(1017,436893146400604174),(1018,1121523315976560841),(1019,76171514204238219726995513),(1020,8855473062466563088465),(1021,1080943081916342302),(1022,8412701696994047139994),(1023,436893146400636950),(1024,3579078221850168516630),(1025,1067478470241165512),(1026,1026937277166174350),(1027,101716705247376),(1028,136355146186839),(1029,309519165923712734181814820878),(1030,1441214007528063023),(1031,8855419025868775497821),(1032,2482463),(1033,8855139778499468304443),(1034,96722109052197495596605496),(1035,136355548889175),(1036,14315123807345938333762),(1037,15435751482),(1038,193521630584849),(1039,16643711040),(1040,1288079525166702606),(1041,7343049349592778218679346689310730),(1042,1441187618846277661),(1043,11142315338119512449038),(1044,1360145914559447054),(1046,8634058125027780444298),(1047,1445688469694529562),(1049,995363693812990016),(1051,1771099121151404851214),(1052,2398346971950243561486),(1053,4612172460518827057181),(1055,157786428899408),(1056,3514721),(1057,2892097),(1058,37782510941179012280967216),(1059,129206173704365),(1060,24181431311148993462222862),(1061,24181431293134594952708110),(1062,3121473),(1063,1139544860908757149),(1064,707150362641645626),(1065,436899747497394202),(1066,1094503917571096746),(1067,3416379),(1068,2580767),(1069,8043735295270669844679),(1070,1134987379708313724),(1071,8412728729038447321295),(1072,1139536065151606984),(1073,942110),(1074,626467483757186866425871523994),(1075,16980418716),(1076,34156139261147557071765518),(1078,16980418780),(1079,1139536064883155144),(1080,2892119),(1081,3416445),(1082,2031646),(1083,436893149622222862),(1084,1982528),(1085,1139547611231699122),(1086,1094504467595583658),(1087,2892111),(1088,3416411),(1089,1058470171206344843),(1090,1121524407836917846),(1091,1139543210634641553),(1092,1085494517682217095),(1093,936862535235272838),(1094,990912328639307915),(1095,1134992872366907451),(1096,1035913683047817277),(1097,1089956879381569597),(1098,130306826453197),(1099,2398328957551734079502),(1100,14020088505352482938909),(1101,132505111175335),(1102,1982567),(1103,126454307012635),(1104,16711983288),(1106,8855446075509857976462),(1107,3481969),(1108,1053911039865626654),(1109,129206173802669),(1111,1040445877024571527),(1112,94905289007684416478355482),(1113,1441187618644942865),(1114,15369765016),(1115,3121515),(1117,9298244509318241452204),(1118,226503757889592),(1120,2028404384168011861222355525255174),(1121,11142315338119445266446),(1122,2398346971951317467150),(1123,37781330205425513399664654),(1125,936862532081139847),(1126,1040445877025063113),(1127,136347495784491),(1128,1085492868750647503),(1129,129207784136843),(1130,129207784259693),(1131,1058466322848465038),(1132,129207784038539),(1133,1139543212648317098),(1134,1139544862318485724),(1135,34156139369243293977493518),(1136,3481963),(1137,139104060407989),(1138,3416427),(1139,1085481323139809415),(1140,139102986403949),(1142,1008892084679827514),(1143,2535581007247792759327058047754287),(1144,1058466323049865370),(1147,131951059542065),(1148,1080943079768596527),(1149,14020088508102268911676),(1150,1040445877025054862),(1151,13577366650333239574576),(1152,1026944424931451080),(1153,702630265642000443),(1154,125359158288584),(1155,15302631633),(1156,139103523446972),(1157,1085495067773632685),(1158,125358554316999),(1159,58828167438379),(1161,1139547061408858332),(1163,13826056326),(1164,436899745752383536),(1165,132506655146153),(1166,14020088509751939129436),(1168,1058466322915647686),(1169,1139544861244612796),(1170,37782916774043986845720624),(1171,19261038684),(1172,1085494518957547718),(1173,1288077324264357913),(1174,436893146400636942),(1175,37781330205426611837419534),(1176,127007620407462),(1177,1099011915513651410),(1178,1292566082363932698),(1179,26296350451642499535708185),(1180,139104597278893),(1181,1441220604597829661),(1182,3579082725451138416654),(1183,13356005721448725102666),(1184,1121528813870252208),(1185,436892596644823057),(1186,1288061931101593622),(1188,936862535235461264),(1189,114363102093451),(1190,9298244509318241714380),(1191,1139539913509396685),(1192,193520556695625),(1193,117269494144196338226946082),(1194,4611978784841981575194),(1195,3579060207449779945497),(1196,1085496717980852429),(1199,136905574113449),(1200,1441187618846318617),(1201,122105197422654854925770786),(1202,113813011087441),(1203,114363102478471),(1204,1292583126337929242),(1205,1121528814205984976),(1207,1585329197751697487),(1209,13577312604388260962352),(1210,136904701657257),(1211,9187568547372878684306),(1212,16309305557),(1213,114363102478351),(1214,616566985867709923647262564411),(1215,136905506963637),(1216,125358487208136),(1217,8966176093294126809288),(1218,1044962122311254216),(1219,309514329630138468605683425297),(1220,1139547611231781084),(1222,11584965138294637936671),(1223,1058472370229600461),(1224,71032878431577794735104200),(1225,1058469622188753101),(1226,9187577558973266985127),(1228,136905506832565),(1229,1121519466746282169),(1230,2434178864865468816020628893401122),(1231,12765561280205473407007),(1232,623996742166823858302160109778),(1233,37783101295536166142435376),(1234,3579082724901046706193),(1235,132506990485703),(1236,1292601816894627888),(1237,1121528814205788361),(1238,8707921672962785788108),(1239,626471413208890032881827225804),(1240,1139544312227045589),(1241,1121520012408012934),(1243,9335151509363786260680),(1244,103915862712458),(1245,132506990485680),(1246,1058460275534053515),(1247,123617277192009961460531234),(1248,1094504467595583690),(1249,127558852591785),(1250,14631461015),(1251,139104530219189),(1252,1121529913046376658),(1253,1085496717980950733),(1254,193521630584911),(1255,4612231007314788229180),(1256,1022604971449958754996294475818),(1257,133606435250389),(1258,5801383238354777792080954029424671),(1260,14631461010),(1261,623997044324487280414646984908),(1262,127008761258150),(1263,1139544860908757171),(1264,73450951463264434129682638),(1265,3579082725447916797974),(1266,139104396075209),(1267,1089992070801293514),(1270,9298244509318174605513),(1271,120960977158219),(1272,10470252679),(1273,1121529913046425813),(1275,238056683085872),(1276,13355929156955920621615),(1277,1139543212648333516),(1279,120960977551507),(1280,9187564045425740382433),(1281,127558852821198),(1282,136904500150425),(1283,1288079523287638030),(1284,1441220604597854264),(1285,8523422699330979070151),(1286,1441220604597854256),(1287,1121528813870399694),(1288,139104932921525),(1289,10883876259756947619846),(1290,1139539913106366621),(1291,1139544862318485692),(1292,129758144512172),(1293,1085481323207401670),(1294,76473745663678469782593736),(1295,1094498968963268755),(1296,2398346977998698528794),(1297,16616688737389691836617105506075492358),(1298,1135039612953878729),(1299,32644945066125572801159182),(1300,127007083511974),(1301,8412701699742960402574),(1303,1445681871819456550),(1304,1630414672719790122),(1305,1121528813870399654),(1306,127007486189734),(1307,76473081513331774044364999),(1308,1139539913106628796),(1309,15436669062),(1310,1121528814205796553),(1311,129207784546474),(1312,15435751488),(1313,16108011632),(1314,1058460825156141226),(1315,113259361722383),(1316,113260167282715),(1317,131951865233435),(1318,15034065048),(1319,12322934001327489499150),(1320,126457662333006),(1322,15033229408),(1323,8670996655768945770638),(1324,113253993013263),(1325,9150666051479267508390),(1327,98967590600768),(1328,69823103782471361639809159),(1329,1040455772562309254),(1330,1094503917571063974),(1331,121510666330258),(1333,224308023312483),(1335,1139547611231781052),(1336,2957607),(1337,127008760971369),(1338,9298240006267967209642),(1339,8265100726655300206736),(1340,12416393246),(1341,1085466478122246174),(1342,134705611301043),(1343,76171219020334487710736585),(1344,12765628834200420999194),(1345,1121528814205984944),(1346,111610900471954),(1347,1884190),(1349,13355924648408021327914),(1350,76473708765689468830515373),(1351,124806650757288),(1352,68915413320611904489603206),(1354,1657454962584387632),(1355,127001244287006),(1356,136904432885932),(1357,1288077326948753422),(1358,8412526040113959207050),(1359,981870484633411611),(1360,10552519480646496935950),(1361,15435980858),(1363,1139547611231748280),(1364,8265123242997524987979),(1365,12322888955985366671374),(1366,128658296430698),(1367,85768014356507),(1368,702611573541429275),(1369,10201022487),(1370,27505239328232134907518990),(1371,1035926881885814886),(1372,1630414672786972714),(1373,16643940410),(1374,27505239328232134907518993),(1375,10551947470166701629457),(1376,32342123247851515010080785),(1377,1085495067438088337),(1378,96722330359086483117670447),(1379,12322780866295170981919),(1380,1441214007528095791),(1381,1621361843598065703),(1382,8265069139324829949967),(1383,1288072927291629590),(1384,2398328957001978265617),(1385,75264155693717694021492940),(1386,131951059410991),(1387,109412398870107956040917039),(1388,27808651491857247890653210),(1391,122408351372412926619615298),(1392,123705594920984),(1393,123704789614620),(1394,1855551770315939888),(1395,123315045737123898500644930),(1397,91284746525813397331984424),(1399,193521630584905),(1401,50180425894263872336332128754988285986),(1402,136355214286934),(1403,1040445877024596103),(1404,170157800778040553344717729201773397532706),(1405,986402681496150155),(1406,117570471193471488694116358),(1407,1121530463808970936),(1411,1085496716705767594),(1412,1085496717511073962),(1416,1094498968896159890),(1417,1121528813669064913),(1419,1139514620849135702),(1420,9335137998015349260457),(1424,11584825526706189361181),(1425,1139547611231649980),(1426,9335174031210414801065),(1428,1103514415427616941),(1430,9187491955388055339094),(1433,14020088509750865256508),(1434,9335137999114659856584),(1435,76473745672688417816322255),(1438,9335151504965135564988),(1439,122406174417886809864421391),(1440,1139544311153205436),(1441,1139543212648169648),(1442,76473229073697138310258735),(1443,8301741945594157867055),(1444,626472924476804406787445334075),(1445,1292559484488859662),(1449,16644980822),(1451,71032804635591001771688075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386730,get4 s2386730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221454181b50651 0x13e456b844f0eda 0x8843b484950936 0x15e431084d910e6) (w 0x1afc39c85870b12 0x1c1c0be84e10462 0x6fc3fb42998ed6 0xa645068249036a)) (q (w 0x1c1c3b982310ede 0x19603280a10e42 0x1bac03281d50d31 0x844570867880cb) (w 0x286125824d045e 0x14742d984d30675 0xe144cf834b013a 0x1d2c19082f30536))) (q (q (w 0x1c403d80770c6e 0x20843ef8abf00d2 0x1f5c35f873901da 0x2842c386990b76) (w 0x1dc4032803f168a 0x27638386eb0e42 0x1dc115809b0d75 0x1f7c112822700e2)) (q (w 0x134c34c80ed1042 0x1afc39c87d70af2 0x2b8a04dc70702fa 0x2af41258637045e) (w 0x1b04217826e83ab 0x11ac1f489c712f2 0x1234247888701c6 0x6dc3b68637065e)))) (q (q (q (w 0x6d40df81bd0372 0x1d9c269876f03aa 0x161c383817d007e 0x1bac04e876b0136) (w 0x1a6439080650ee2 0x2760ed8a1e8137 0x134c57a876f13aa 0x1f5c01f83b50ee2)) (q (w 0x19404d87610b0e 0x1ec347874a81c7 0x10fc413829b00d2 0x19e425f844f168e) (w 0x8a411789230a1a 0x5f4269876f0376 0x1c1c3b380e30ed6 0xed437587210ee2))) (q (q (w 0x19401f809b0ec2 0x1a642c386210fde 0x196c31586788137 0x18dc443836d0226) (w 0x6d40df81bd0eda 0x1dc4375809b0142 0xfc39087070ece 0x1f8c1b9409b80ca)) (q (w 0x1ec035874b0c6e 0x1a6441086eb00d2 0x2863eb87070ece 0x5cc112822f0cf1) (w 0x1bac0be869901da 0x1c1c2bc87d70e42 0x26c3b080a10ed6 0x118c1b940a1807e))))) (q (q (q (q (w 0xae41da87671312 0x2d240dd40e38ece 0x113c55c89e68377 0xed4491850d098a) (w 0x1da44ba8b1683ab 0x274406f83e30cf2 0x51c0ea8229044a 0x1dac0be81bb0ede)) (q (w 0xed434c86eb01c6 0x1c1c2bc86210142 0x26c032803f0e42 0xf2c51c83728143) (w 0x92c114822f0cf2 0x1c1c3758b450ece 0x38e032803f0e42 0x1db40a5803d0ed1))) (q (q (w 0xf63b5824b037e 0x744360806705bd 0x144426284c704de 0x1d2c3fa83cb0ece) (w 0x25d414d829d089e 0x126c3b4838513f2 0x2394113889d093a 0x3b42a188571102)) (q (w 0x8bc33c869902e6 0x1dbc0a3803d0452 0x1943b0803f0e42 0x1dac38386eb02fa) (w 0x26c050858701c6 0xfa457f876c80cf 0x92401e81bf040e 0x19c25c8b490496)))) (q (q (q (w 0x19401f87210e0e 0x26c050858701c6 0x11a41b940678dd6 0xffc596414b8ece) (w 0xf40da81bf07d2 0x38c01f87210496 0x19437580a10b0e 0xa242f1403d8136)) (q (w 0x6b423e847f02b2 0x15bc3b6824d113a 0x17bc227814b168e 0x2d240ea850d0cf2) (w 0x8a4116822f0456 0x1c8435f8765007a 0xfc1da85f709c2 0x19403386eb02fa))) (q (q (w 0x161c071876b0e0e 0x209a01ec09b0142 0x6ba01fc17d0af6 0x1f0a032c1bd00de) (w 0x1e0a033c4d709b6 0x135c324409b89ae 0x38e2128ac28143 0x52e28b853901dd)) (q (w 0x5ce08588110365 0x4220ddc4d90f61 0xd943f841d58fb2 0xbaa14cc85307b2) (w 0x17242a585a71536 0x8ea15cc3dd0ba6 0x1ac41c423b8b06 0xb161f38a3e8583)))))) (q (q (q (q (q (w 0xb960d281a11505 0xde2160c1bd0581 0x13cc1ad8297852e 0xca60628ace85cf) (w 0xb8a196c0131539 0x148423e433b8972 0xd863d085fa8697 0xf8e0de806f1189)) (q (w 0x25ba216c1bf12e5 0x2962217c42d0b9e 0xe6c31c4437837e 0x8e43e044578c96) (w 0x3843bf445b8d06 0x210c40644678d06 0x1654503446d92de 0xeac1d3859c88df))) (q (q (w 0x1256076829888e7 0x190224dc4dd0ef5 0x39433b449d89ba 0x13743c444b38e9a) (w 0xe7426b868689bf 0x92c0d5822489c7 0x29820d5c58f0afe 0xec067808102a6)) (q (w 0x3c00a80168077 0x13be0f98616802f 0x3de005800d01ed 0x2b02280c9550f81) (w 0xe6c24a4509837a 0x145e46787b88a23 0x14b6232823f14dd 0x258a071c1c901c5)))) (q (q (q (w 0x19c5a9453983be 0x154e06685d680cf 0x15c63ab84510eb1 0x15ce11f823d05b5) (w 0x22743b484db0f5d 0x15ee22f896a8aeb 0x160e24481a51175 0x16563dd839b0ef9)) (q (w 0x26322cbc4bd09e5 0xe7433a45a182fa 0x173e234896a8b67 0xdbc50288d10af5) (w 0x175e0cc832c8af7 0x37c08445db82de 0x185c00a8b108bf7 0x1a9455f86428c57))) (q (q (w 0x20fc503465b8e26 0x185c588468f873a 0x1c540be87b48d33 0x1c1403d86908d7f) (w 0x5d422788688da3 0x196e32d877c8db3 0x138c24a8ab10531 0x5454786988533)) (q (w 0x135c062866a89c7 0x1d5426c875a8d33 0x1d7426b874a8dc7 0x1e9426b86c08dd7) (w 0x26e04d87608def 0x270200bc63f002d 0x24aa37ec855033e 0x2512383c6591492))))) (q (q (q (q (w 0xeb4341474b818a 0x28431b47638f82 0x126e24d87608143 0x1dcc3b0c4dd0f65) (w 0x1a1c26b86788ecb 0x1dc640b876c8ecf 0x1dce3af857109f9 0xde23e5c61710f5)) (q (w 0x10c655389790862 0x1e123e8c45d1431 0x1eba3f1c71b01da 0x192226ac4d309aa) (w 0xc1432347af89a6 0x5f43dd47f18eb6 0x6ec3e147f78e36 0xc0c3f941bb89aa))) (q (q (w 0xfe420747f380f6 0x205e26c87ac9023 0x2a42415c4d90f65 0x2652418c013001e) (w 0x23b438448358972 0x20fe0178916907b 0x210e33980e10e11 0x1e0a434c1091542)) (q (w 0x215c45842998532 0x2aac0d8486b8a86 0x17fc2fb856f0b4e 0x221e15886ae910b) (w 0x1042451c1c10621 0x1132456c15102de 0x10640d748b18252 0x1eac26e876a8833)))) (q (q (q (w 0x19fc26e86788ed7 0x20ee228883a8cf3 0x26ba45cc26714fd 0xfc42f148bf8786) (w 0x23260a08a8c8bc7 0x5ea163c3f3058d 0x12fc45f417b8286 0x5ee0e3817a917f)) (q (w 0xcb2467c26514ed 0x11443c5432d833e 0x23b61da82e291d7 0x202a435c86b0211) (w 0x49c531480b860e 0x23ce0078013002a 0xff413688ed10d9 0x1a9c3a5868284db))) (q (q (w 0x1d2c35148ed8cce 0x1da438886650cfe 0x1db4476871491eb 0x24461cd83d891db) (w 0x1902151c5a50545 0x202a48ac7ad0382 0x8cc590480b8382 0x247e0358418922f)) (q (w 0xf942ad8003029d 0x27e2001c1230a9a 0x55c00183ef07e6 0x8940d9819303c6) (w 0x48e0be88270b42 0x151c42b88e50ad6 0x1a920abc0ed0a86 0x1c1c34b41e39052))))))) (q (q (q (q (q (q (w 0x2abc54f869a87df 0x1ec0ab816287e7 0x20a60948a748e0f 0x10de0d684370365) (w 0x2cca491c2b113fd 0x1ff230dc39b0c36 0x113c28747fd81e6 0x251e517824a928b)) (q (w 0x26f24adc7e51019 0x139c4ad495d80fe 0x6fc1ee81d90ba6 0xe041a6859e89cf) (w 0x16cc391434d8706 0x16ce08786668b3f 0x212a4adc5170449 0x19aa200c4010806))) (q (q (w 0x15c027466b821e 0x212e0878668809f 0x1f424b2c29b12c9 0x16f23e8c8db0336) (w 0x7b457c45058a0a 0x16f60f989de83db 0x12ba4b6c8d105dd 0x2bea4b8c0af0162)) (q (w 0xa9c1b949738646 0x5f441788249317 0x98c23189b6905f 0xfe41fd8486931b) (w 0xacc4a58390932b 0x1be640886f8932f 0x204615d82b70719 0xc7c18988bf03a1)))) (q (q (q (w 0x202e037880a933f 0xaee134833d0575 0xaf2414c1371051 0x4b441449af8016) (w 0x26d64ca89da9053 0xbda4dec2b113cd 0x1e7413749d5857a 0x275e48082ba8f3b)) (q (w 0xe024efc45d1359 0x8cc56c49e781da 0x5f414e80e581ca 0x27ae0b1802093d3) (w 0x3b424285c30a96 0x161c3eb8162890b 0x16c4f345c38042 0x1ec010405b81da))) (q (q (w 0x139642b84e493eb 0x22a435349fd8a86 0x281e0df80209153 0x1e3250fc1130c95) (w 0x61422548eb91d6 0x1d34181877e945b 0x28e614e893e945f 0x26ea45ec22f1179)) (q (w 0x18844fc49bb88ba 0x204e409872e9493 0x2692529c84d1591 0x72416d49a5853a) (w 0x22dc47d4a5d838e 0x23ae4758792916f 0x6ba529ca5311f5 0x1b440d74a61948e))))) (q (q (q (q (w 0x2a3c3e54a63837e 0x29a63ec8ac88f97 0x262a141c86d0505 0x29b618f84f7132a) (w 0x1232072c3a301c9 0xdca230c461108e 0xf1c1da82e307ee 0x19ca1e1c4b90786)) (q (w 0x1c24382871308de 0x1a8c49b867e88df 0x120c4d648478e22 0x211c3324a75864a) (w 0x29de0ca85e2908f 0x13ea53fc48108fe 0x5f44244a898472 0x22c0e54a8d853a))) (q (q (w 0x246c0d182f31523 0x1a244b583d7141e 0x28041b58325028e 0x280621087a106e6) (w 0x28041b983250b9d 0x1c5a192c5750f42 0xdd4334474b8e96 0x1dbc2c387d70e96)) (q (w 0x823a5c6850d52 0x224c3a58a019592 0x1d2e19287bd0e62 0x172549c2c10041) (w 0xd404480870616 0x1564295814f0002 0x6bc0c785190266 0x8342a3852f0ad6)))) (q (q (q (w 0x2b44085883703ce 0x71454986fb00d6 0x1cc43348647018a 0x1d2c07c81110226) (w 0x1b5c3cf876f113a 0xd635483250f7a 0x209202ec7e51401 0xbd2043c0df03aa)) (q (w 0xd403340f980fe 0x7560df8730806b 0xbaa185c16514ed 0x2d2c085432580f6) (w 0x342297c06b0a57 0x6b23a5c00b0022 0x8b438b482582b2 0x8c0ac8a22913b))) (q (q (w 0x6c40d78099008e 0x152c2b7810b0212 0x31c3b74a2383ce 0x1d143cf85190a26) (w 0x2274398476f8dae 0x236c2bd83ea913b 0x28340be87c50f6e 0x5d437d87310f42)) (q (w 0x19a40d687c30e2e 0x1bec1068159041e 0x1cc43f2824d0ade 0x29de57e87168af7) (w 0x15ec3b785190ffe 0x1ec038875b113a 0x92c0f38a2300ee 0x1b5c3a2879f049a)))))) (q (q (q (q (q (w 0x174c3f286fb0e62 0x15ee01a878f07ba 0x15d403384211585 0x1bec0de8647036a) (w 0xa1c01c46478e62 0x82412481eb01ae 0x14a44a985330196 0x9402485130012)) (q (w 0xba408480991536 0x1d6c03d8acf064a 0x15ec0de81b90c8e 0x1f942a585370b4e) (w 0x1e7c1ee85d30b92 0xd43c786d70e8a 0x1c5a012c6fb0e62 0xbb201cc7310456))) (q (q (w 0x2b9c20383d910fe 0x1240d9823b029e 0x2bf428d804701ba 0x2b3c04c856f00f6) (w 0x1262ac851f0a96 0x8c0d9821f0e2d 0xe44b189530092 0x1b5c3a2879f0492)) (q (w 0x1e3c01282ff00f6 0x1cc40db81b9006a 0x1bec2a58acf0ade 0x2b9c4e740398eb6) (w 0x123413f8b348093 0x1e8426a80490f8a 0xd43c787450f3e 0x30c53b40498e62)))) (q (q (q (w 0x15dc1a480490426 0x254c28f854d0b36 0x1b5c3a2879f12c6 0x1bec0db81b9036a) (w 0x15d2024c731048a 0x82c3e180c39282 0x152c56780390092 0x1bec3f882f90e62)) (q (w 0x943ad82fb05fe 0xe60da80350f1e 0x14e2024c1b50185 0x10941a483610b36) (w 0x123c235846904de 0x1f14061c48d04fe 0x1240dd87c303da 0x1e8401c85d307b2))) (q (q (w 0x1cc436b87450f3e 0xbfc3f882f90df6 0x1e3c012875b05f6 0x30a01cc1b5006a) (w 0x1b5c3a2879f0f42 0x30e0da86fb0e62 0x178410584b50839 0x1f145738adf0a3e)) (q (w 0x6ec3e183ff0186 0x1e3c36b87450f3e 0x6dc0dc8479006a 0xf6402487310df6) (w 0x163c30888410093 0x1fc417c80390b16 0x943ad82fb05fe 0x12201cc0350f1e))))) (q (q (q (q (w 0x15143eb86110b92 0x1fc417c80390212 0xbec17f86fb00f6 0xd43c780250eb6) (w 0x289c23d84188073 0xe5c11d878102fa 0x1e3c28f859d08e6 0x79c27a8395006a)) (q (w 0x1bec398824d0496 0x1263cf87450dae 0x83c3348a050f85 0x30e39887a1041a) (w 0xa6c14e83910f01 0x63c20c843f01b6 0x288c2f780c30092 0x1d143cf824d0496))) (q (q (w 0x1bec03d87310dae 0xe5c0774049872a 0x147429d859d08e6 0x26401180470012) (w 0x4240d881af104e 0x161c3eb87ef159e 0x117423487b70092 0x1e3c36b87450f3e)) (q (w 0x113c37d807b006a 0x8c023851c8013 0x4240d881af0132 0x1ec3eb87ef159e) (w 0x161c50687168093 0x243e28ae70092 0x1cc436b87450f3e 0x1d6c17d82ff0df6)))) (q (q (q (w 0xe401a878f004a 0x1a14106884a8013 0x1b5c3cf86f3137e 0x93412580350f1e) (w 0x14343e28ae70e62 0x1d143cf824b0452 0xe5439880350f1e 0x236c4b583ea8187)) (q (w 0x52c41387b70b62 0x11c1a483970f8a 0x2b9c04c802302ea 0x6c40d7859d08e6) (w 0x1fbc0248acf0212 0x2406185870fae 0x1b5c3a2879f072a 0x1bec03d87f105f2))) (q (q (w 0x943ad82fb05fe 0x2601c80350f1e 0x174c3f28a230499 0x24024c3d91232) (w 0x1e7c3ad807b0072 0xd43c786d70e8a 0x2b4a004c6fb0e62 0x1f1422e8469028e)) (q (w 0x2bfc1ae8717141a 0x93410387a112d6 0x9417c80670e62 0xe62ba86a90012) (w 0x28440a3897506c1 0x25ac210845d08d6 0x85410b83608187 0x8c427c84b115fe)))))))) (q (q (q (q (q (q (q (w 0x113c0d187c50e2e 0x19c4b589410186 0xe42c488730aea 0x1aa401282f90e62) (w 0x2635480090c8e 0x2502012c42b091d 0x2bfa01cc96b0346 0xf741ae85d313ee)) (q (w 0x1f22061c2f911a2 0x1c5c065c17d141a 0x29fc28f825d0be6 0x79c0b2819515e6) (w 0x229c126824b08fe 0x174c2e687e50ade 0x1b5c3cf81d907ba 0x75439880350f1e))) (q (q (w 0x35e37d80090f7a 0x11f206ec1650bc5 0x93406e80ef91d2 0x1cc436b87ef0b0e) (w 0x1bec00487bd03aa 0x5542f1414b87fe 0x131c227836108fa 0x75436b850b0a1a)) (q (w 0x5963e183ff0df6 0x2bcc0d6815d01dd 0x59450a87b702fa 0x1bec0ea86d70f3e) (w 0x52c077c71707fe 0x1e3c1ff80d7061a 0x8a400487bd006a 0x1f14115822d1126)))) (q (q (q (w 0xe5439887170462 0x5964128af28297 0xd8413781511469 0x143426384c508c6) (w 0x5f43db8a150a16 0x1f942b7824d02ca 0x1e841ca814b0bfe 0x1bec0ea86d70f3e)) (q (w 0xffc06b83030eb6 0x243de80350f1e 0x8ac11688930452 0x1cc438b82310f8a) (w 0x8342a7414b8f86 0x32c1bb85f10cd2 0x594077847d079e 0x15bc453824d01ba))) (q (q (w 0xf642e985cd0fca 0x8b411587c50296 0x8a438b88930462 0x1cc436b879f0f42) (w 0xc343e186fb03aa 0x1e3c1ff80d70612 0x32e00487bd006a 0x112c1cb82b10f01)) (q (w 0x1edc3a284f5058e 0xac422540ef889e 0x3bc3e286e90f02 0x1cc401a878f089e) (w 0x5d400487bd03aa 0x3be37d817d0f6e 0x1a145088a1506c1 0x1e0437483c90f8a))))) (q (q (q (q (w 0x5540d880690306 0x11f420b85e302ba 0x1b5c0be87b701de 0x1f0c37d81d50e62) (w 0xc0c3ad830d05f2 0x1ef401a878f01ae 0x1aea0a5c3950012 0x2314021809f003e)) (q (w 0x52c1128221128e 0x1e3c48c86d70e8a 0x15e43f781d5006a 0x2b242c688a70b0e) (w 0x1bec00487bd0e62 0x27c00f8a128297 0x251c4628aeb0086 0x1e02021c2250442))) (q (q (w 0x9841a48397137a 0x1edc23e841f0bbe 0x4c4021817d01de 0x1b5c3a2879f0296) (w 0xc0c3ad8309061a 0x1e3c48c839501ae 0x15e43f781d5006a 0x2b242c688a70b0e)) (q (w 0x1bec00487bd0e62 0x4bc0bb8042806b 0x75436b8745006a 0x2b242c385790fde) (w 0x1bec00487bd0e62 0x261ff80cb0e2e 0x2600484e100cd 0x1f941268a230495)))) (q (q (q (w 0x34c04b8106806b 0x242ba40438182 0x25e03d86dc8013 0x92c21682291289) (w 0x174c2e687e5114e 0x30618181bf07ba 0x2482065c2391591 0x17fa06bc293051a)) (q (w 0xc7c01c40ef806a 0x4c60898630825f 0x2b0434e414b8cea 0x1420aac63b0f16) (w 0x25ac4c7418f946e 0x6564d588d104de 0x14451d89af09ed 0x21841ef82dc8377))) (q (q (w 0x10844c241d5876a 0x7b623584ce83cf 0x82e07689691041 0xf42107c3fd166d) (w 0xb2c4d6421388ba 0x71423f421f888e 0x8ee1b28106838b 0x11b2122c425091d)) (q (w 0x20f4237425d840e 0xbd41538a0a84c3 0xe2a143c31d05e6 0xee413482650aca) (w 0xb7618783da858f 0xbba0fbc14103ed 0x52449842ed859a 0xf6c2e9856f0362)))))) (q (q (q (q (q (w 0xd2640a8722864b 0x6c0c981eb1181 0x93402180d302c2 0x241200dc10b01aa) (w 0x10e17982f5051a 0x34e1c68a85071d 0x1c2200dc01b0491 0x3b438a41618692)) (q (w 0x6fc0d641938efe 0x65622f819483d7 0x23721a4c5210859 0xc6c468886f0de2) (w 0xd861588b5686bb 0x91a1a4c3491591 0x6d458c4247819e 0xf4617c88ae8793))) (q (q (w 0xf7e27984c51219 0x73a203c31d11f9 0x29820d1c1a3147a 0x136c004441d95aa) (w 0x92c4268b32883f 0x11b60df88fe885b 0x2912237c4db0e41 0x116c12544738596)) (q (w 0x6fc219445b8e5e 0xb04320443387b6 0x2da23dc72b0d46 0x12d63a7878b053a) (w 0x1dd2262c39b1349 0x131e385815582aa 0x1e4c3a789e90cf9 0x133438587750f16)))) (q (q (q (w 0x38411d8590899f 0x22a211dc5bb0fae 0x21cc27e823b0096 0xe8c20f85870b12) (w 0xdac195848689ab 0x13f4210869d089e 0x1a8c11c84d50a7e 0x21cc35586930d42)) (q (w 0x13742c385890476 0x22ea26ac3a309ae 0x1a9c2108aff1652 0x6d420f804b1402) (w 0x2804369404b8496 0x12dc57f86010aa2 0x65c1a883f50962 0x3f454481e909fa))) (q (q (w 0x8ec29e861901fe 0x135c26d804b01c2 0x57c10383a309ea 0x12e49d82390496) (w 0x6dc290c3511339 0x8407e8a8903d2 0x38411d853d0c32 0x12c35587a30db6)) (q (w 0x57c1d184d709b6 0x12e49d82390496 0x7a427e81970a41 0x186407f80fd1512) (w 0x1e54070823b0a7a 0x57c02586cb0d46 0x136c11c893b0496 0x12e1d184d709ba))))) (q (q (q (q (w 0x5d414d80e50e01 0x352072c87d1382 0x86432a80c5006e 0x11443978aff040e) (w 0x18042a880e50e5a 0x113c25884b70c06 0x65c164835103de 0x3fc07e84fd09f6)) (q (w 0x1c7435b87330746 0x1c0201bc0e10e4e 0x14f430c80370466 0x1a4c395823b0a6a) (w 0x136c20f84d50096 0x40a01bc4d709ba 0xd6419f835500aa 0x12e1f3893305c6))) (q (q (w 0x296408187f50d8d 0xd0c10580b1014e 0x1a4c394837d066a 0xd941c240a78536) (w 0x15fc29185c1020e 0x29c25781d3044e 0x1c04076804b0976 0x5d40ce819b0042)) (q (w 0x18ac37e829b0d26 0xf9c4bf89750e52 0x1cac1be84d70e66 0x82053c41f09ba) (w 0x1fb438f8271012e 0x3b413784270fea 0x69402587010976 0x29c2248a3f034e)))) (q (q (q (w 0x25fc31586fd0536 0xdf420f83e712ea 0x1a4c39484d70e66 0x42204bc4dd0e56) (w 0x4c2053c0ed02ae 0x136c26e80a700d6 0x1cb428887250dca 0x19d434980970e02)) (q (w 0x2c4c01c4097806e 0xc1c17540b18286 0x11f414480dc81ab 0x604228846d01bb) (w 0x156c2b1814f0002 0x8d40ac854d0a9e 0x2034564852b106e 0x161c2a388a7037e))) (q (q (w 0x2a3a000c10b0fae 0x2a640a8840b0b2e 0x3964e2820481c3 0x39207ec1d71332) (w 0x36406840e5894e 0x20c2ee810281ff 0xde408983c503a2 0x4406680a50152)) (q (w 0x20fc146826f01fe 0x12b425d8413005e 0xbc07f40a58e1e 0x10a405281db0826) (w 0x81425184f281ff 0x10a407280ff0263 0x1c3c07e824309c6 0x1c2a070c0e11532))))))) (q (q (q (q (q (q (w 0x186c31780e58226 0x13ac05282290582 0xdf44e284ad0962 0x8410280bf0d22) (w 0x1c6426e8711083e 0x194449f40a589ae 0xd431080690da2 0x6fc23e85ff0bee)) (q (w 0x4c401084170812 0x2bfc38a84510402 0x1acc34880a50946 0x1c3438184d70e32) (w 0x107c1f3871307c2 0x10f2052c4dd0e22 0x1884085801b008a 0x17243f2854b0a6e))) (q (q (w 0x1acc1cd83d90ba6 0x116329870d0e06 0x840898ad10c5d 0x81c22880450e16) (w 0x1c4c05282191566 0x1c641f0841f07ce 0xdc339869109ae 0x3f604b84dd0e22)) (q (w 0x1f942a585370035 0xf6c4f185d301d6 0x2c417c870b0736 0x1c3438186b30072) (w 0x3f438a401b8ca6 0x81c10c8ab30036 0x3843488097014a 0xdc33984d70e32)))) (q (q (q (w 0xdf427a84dd0e22 0x11407240a5883e 0x2b4438a862f08a2 0x81c10c8ab30036) (w 0x1c4c1f08691012e 0x135c38c80e107ce 0xdf427a80370ce6 0x13743888021083e)) (q (w 0xbd417c84328037 0x18bc089870b0736 0x1374000806900d6 0x8438684d70d66) (w 0x28e401a85ee808b 0x1acc34887050da2 0x3960df870d0e06 0x1c2c034839b0091))) (q (q (w 0x13cc25d8375100a 0x6fc07280451566 0x135c38c86b30d22 0xf84387870d0e06) (w 0x1c4420f83e70e26 0xd2022c02109ba 0x23440da85d3148e 0x12ec48583dd080a)) (q (w 0x2c457f82f90e16 0x6c02287150072 0x294205840d0042 0xdf420f80e10316) (w 0x1374388809709ea 0x1acc34880370ce6 0x1c3438184d70e32 0x12f457f401b8e1e))))) (q (q (q (q (w 0x6f40614045842a 0x2c4191870b0c5e 0x283c02282db0072 0x126387891b0042) (w 0x53423f88d50e25 0x2961ec85cd114e 0xcdc1b4810510a5 0x5d40528309061a)) (q (w 0x9340b2807700e2 0x1f942b780350b6a 0x24642e985c9046a 0x1c0c359839b07b2) (w 0x6fc20782710e1a 0x1c6402487150042 0x107c26e871109ae 0x18bc0358000814b))) (q (q (w 0x1c2c1ba81131566 0x1c343598691014a 0x135c38c80490e2a 0x13743888021083e) (w 0x25d40c582da814b 0x25fc26e8711014a 0x29620f84d70e32 0x6fc36880ef08f9)) (q (w 0x1c3438186b30d22 0x44c488870a8187 0xd4420806b0c5e 0x1acc23e85ff0bfa) (w 0x1c540df870d0e06 0x9bc25d804a81c3 0x1124154819d0336 0x113c22887130dfa)))) (q (q (q (w 0x384010404b8e1e 0x12438a86910096 0x10a416d8427082e 0x25fc26e8711014a) (w 0x107c1be84d70e32 0x2b1c14d86fc8097 0x11442d783670e26 0x1b4406180350002)) (q (w 0x12c3828021037e 0x105c21482db0316 0x12438a897f014a 0x1c64381870d0036) (w 0x1c4433986910d66 0xdc26b84dd083e 0x9cc1524001812e 0x167427c843906d2))) (q (q (w 0xe141cf83a1096e 0x1814003833913ce 0x63428f83e50b4a 0x2824506896102be) (w 0x220443985b70b0e 0x24ac2a185450fae 0x3b426b84db018a 0x215c11282230462)) (q (w 0x444332892b0a86 0x1cac01b82310cf2 0x1b2c07685110f12 0x13743ca86a30e7e) (w 0x1e26e849b0f66 0x6e17b82cb05e9 0x1894340817d0a5d 0x192c29786ac8093)))))) (q (q (q (q (q (w 0x37c48f404b8fee 0x279c24b8b32812f 0x215c44088730446 0xe6c41080ed0a86) (w 0x30e1de860e814b 0xcb2070c08111cd 0x3e444540e587f6 0x3e60df86be81df)) (q (w 0x12a207ec0cf0aa5 0x9a445f40ff8972 0x4c61fb826c820b 0x20420a6c26b1319) (w 0x265423a418b911a 0x65e1328406831b 0xd32077c00b01dd 0x99c0cb419b87ea))) (q (q (w 0x67618f8a74832f 0x422091c0ed0245 0x7a603581bd0fba 0xfa20f7c1bd0a5d) (w 0x200c17942338852 0x37c49a42358fa6 0x127c545423b8bf6 0x31432e4243870a)) (q (w 0x2aa407680fa84d7 0x19ca07dc2e10eea 0xe541d6839110a2 0xf74562426d86fa) (w 0x15fc2bc88410b0e 0x1e2c4c3877c854b 0xb0607387bb0c86 0x18bc38481bd0dd9)))) (q (q (q (w 0xa94160870b0e36 0xb06003881a854b 0xb2633280c508f5 0x18ea16dc4dd0be9) (w 0x16f430b40fb81f6 0x8c44fe8820865b 0x12342ed8486866f 0x87e51f845f043e)) (q (w 0x1eec3c287070e35 0x2a0219cc75f0d5a 0xcdc397434d81da 0xd463e0877f0e2a) (w 0x1e321aac87f12dd 0xa74105435186a2 0x1ab43c2871b0f76 0x3ec385420b8ebe))) (q (q (w 0x3ee34e874f0f16 0x185a1abc3570f09 0x21ec5918989034a 0xe7e10f89de86cb) (w 0xe8634e84b50ee9 0x11a4202828b0661 0x1062145c489091e 0x2622198ca4715aa)) (q (w 0x1a9a0d2cb23034a 0x2b3434e435186a2 0x1a9c03d87588747 0x19cc11c871a877b) (w 0x13044274239911e 0x46e03f811a878b 0x24821fac2311249 0x394226425f84be))))) (q (q (q (q (w 0xacc3fe40e5888e 0x101e26e872087f7 0x10ce1ad89070c39 0x11261e0886710dd) (w 0x11d639783030e3d 0x119623288ab14dd 0x147a23ec3030e29 0x2604256448783c2)) (q (w 0x1b2224bc4c10b7a 0x3c54780150daa 0x4e24b80130c2e 0xf641ee82ff15cd) (w 0xdde1bb80a0802b 0xf224bca9f1085 0x8bc38f449f89b6 0x5f43ab44b58cee))) (q (q (w 0x135620f803c896f 0x11fa0e2c3070389 0x115421e44fd837e 0x5643f7862115e6) (w 0xffc50089470b0e 0x18a431e863309e2 0x19140ef83ff0926 0x18c402288f707c2)) (q (w 0xf9c321862d02fa 0x8c40fb864a82b3 0x25fc1f381590452 0x18b20acc631008a) (w 0xb8c2e483e11492 0x5c296864307b2 0xf041e582170c76 0xa7c2278395079a)))) (q (q (q (w 0x189425c8a6f1646 0x18fc118822f0c96 0x5e31782290c62 0x6943e58a991649) (w 0x18bc31f80a102b2 0x271c4ba836483bf 0x277443789d883ef 0x3fc0fb81ff03b6)) (q (w 0x7de31f80a110f6 0xddc31289370c45 0x56400b84490782 0x5f405380a10c72) (w 0x7dc1f381df0c86 0x189c317849307fe 0x291a00bc6370c5a 0x231a0acc069100a))) (q (q (w 0x5c321864b02fa 0x18bc3188391055a 0xb1432140178c5a 0x18b4317817502fa) (w 0x18e406d801683bf 0x18bc0ef8ab50832 0x250200bc62d0c4e 0x6520efca8305aa)) (q (w 0x2344012419584d2 0x21c385402584de 0x21e33e869d0e4a 0x22f20fbc3e712e1) (w 0xb1611782250af2 0x87a1bbc3cd1681 0x904591421f9396 0x9ba120c9c7034a))))))))) (q (q (q (q (q (q (q (q (w 0x89206bc56501ae 0x134c39943cd8b02 0x101c532872a88ab 0x1ae2203c0290056) (w 0x1cac1f388d9013a 0x101e390840709ba 0x148622e860d13bd 0x12e4502837305cd)) (q (w 0x1e5c1d983728a53 0x111c36c844c8767 0x28e4e980a2888f 0x17dc22089650901) (w 0x209c2b487ef11ca 0x843e6806b02fa 0x1cb420b86310e02 0x54c20a83e114ca))) (q (q (w 0x1bd4210872f04fa 0x135c39984dd0e56 0x1c940bf8440889b 0xbe4190829b02fa) (w 0x2bdc17b87010042 0x9f40a9841507c2 0x1cb4349844d0102 0x1cac0a9827d14ca)) (q (w 0x1ae4390887909ba 0x27c41df87da82ff 0x11361328a57067a 0xd21c2c0ed0709) (w 0xcb2296c1bd00d6 0x1e54296432d90da 0x14ce320873f0d96 0x281229ac1110cc9)))) (q (q (q (w 0x7cc0f885bd06fe 0x7ce166896683e3 0xb3c4b3437f920e 0x12e41bf850705aa) (w 0x340f881dd140a 0xc4426341f19142 0x56447b8351002e 0xfa4204803b15fe)) (q (w 0x5fc27982e3082e 0x22840058021001a 0x864067820503e2 0x5e15482a704d2) (w 0xfb401dc2c10079 0xa9c00b84a302b3 0x86410281f112ce 0x6a40074017819e))) (q (q (w 0xec11486f50852 0x84006817f054a 0x1afa152c00b0312 0x105c3b089551346) (w 0x12941f684f31036 0x4641c680db094e 0x74c010803d054a 0x8140eb81f11142)) (q (w 0x73c10c82f9019e 0x2c006817f11ee 0x13cc09d8294839f 0x112c4e08a7d030a) (w 0xb5c16a81cf0d5e 0x5c18b82cb11a2 0x33c45082050016 0x5e13482630432))))) (q (q (q (q (w 0x5620e7c2a90d5d 0x11cc4b34159828e 0x5040c281590552 0x3400b81dd0c1e) (w 0x33c10281f10016 0x8644508a050432 0x50616981f2802f 0x8644508017140a)) (q (w 0xf426e8796802f 0x54c014801b140a 0x1eca00bc0170062 0x1e543c4871111de) (w 0x290c3b584dd0e7e 0x24ac3334029807a 0x1bd20acc6a70326 0xf440ec41dd8842))) (q (q (w 0x7c60df86f5082e 0x84005800d02fe 0x141c4538a9483e7 0x2a9c1ca8547082e) (w 0x1c24a87df0972 0xa5a14ac41f0936 0x11ea14bcaa7058e 0x60c2268231063a)) (q (w 0xa5414b80290f66 0x11e40df81f30f2e 0x107c005800d02fe 0xf54010801709ba) (w 0x2c8a14ac03d018a 0x55c1ca81ab0452 0x840ac84950a46 0x340bf80170f1a)))) (q (q (q (w 0x1c5426e84db0016 0x54c13e8a650f6a 0x64c3bf803d083e 0xb3c3ce415783ba) (w 0x4144db81d105de 0x77421384b902ae 0x107c0a9827d14ca 0x55e37a83f9007a)) (q (w 0x1a447b803f0041 0x9f4189801b15ee 0xfe11887b506e6 0x1f0401f85110f19) (w 0x340bf819302ae 0x54c13e8a650016 0x1bd41fc803d083e 0x1a9c0ee877f0e2a))) (q (q (w 0x12ec256403f83ba 0x80400d826f067a 0xfe4213827d004e 0x255c33341578dea) (w 0x1a320acc6a70f1a 0x5640df81f311d6 0x23406d81a90452 0x241c452838f011e)) (q (w 0xb1c238837306de 0x9bc19e8999001e 0xcc0bf803d05f2 0x109c00688af0036) (w 0x8437a83f90852 0x9f40a98a650312 0x3e0ab81dd0016 0x1c2c34e892f0f25)))))) (q (q (q (q (q (w 0x18cc477864a8067 0x228c31786430c7a 0x1c5435f8500811b 0xe3c06d8033011a) (w 0x74c163837306b6 0x9bc19e84bb095a 0x157c0ac403395aa 0x129c00b8205040e)) (q (w 0xe3417c831301b6 0x50415389670722 0x2b540bf803d0066 0x55c00780690102) (w 0xfb4006800b0042 0xfe420b81dd084e 0x1bd413e815314ca 0x20417b400f89aa))) (q (q (w 0x9a415e80510666 0x9f4005801706f2 0x77400786f5084e 0x188449f865a8067) (w 0xfc2c387f70fae 0x40c114824b118a 0x185c05d88f7034a 0x10a4102802103ae)) (q (w 0x3dc0bf83ed07c2 0x45c0a0836b001e 0x3400581dd02e2 0x22bc0348af706ea) (w 0x19c44b382d10536 0x54c532803306e6 0x9c37a83f904fa 0xfe40198671115e)))) (q (q (q (w 0x9f40a98a650dea 0xb02007c03d083e 0xdc44c883e90676 0xce1b5803d001e) (w 0x81c50487d90fbd 0x4c43bc86e1018a 0x1c3c33188a10d42 0xcc0a2813f0286)) (q (w 0x2c006817f06ea 0x3c2ba4033807a 0x19e2019c033007f 0x7bc04b80c50a6a) (w 0x2244423408d89ba 0x23432081150226 0x1c44010817d037e 0x13745438a430ed6))) (q (q (w 0x259c158808d807a 0x340bf8033001e 0xac226408f8016 0x2343cb825f1322) (w 0x23c18c841f09ba 0x2c006817f001e 0xcc5368033007a 0x10c44bb402b801e)) (q (w 0x9c0e58807040a 0x239c07081a31292 0x9bc01282790856 0x5c4ca800d136a) (w 0xac41f486cd0056 0x232a012c00f12ce 0x27cc20f4033804e 0xac41f4803d004a))))) (q (q (q (q (w 0x6ea012c00f12ce 0x1b41bc826913f6 0x5c012803b132a 0x1272012c02b001e) (w 0x3c2e987e51166 0x340bf80250646 0xf74010803d0016 0x9417c800f09be)) (q (w 0x1eca046c02b007a 0x13cc28184831312 0x137425d864105ce 0x174c3f2881b083e) (w 0x23410384df07ba 0x5c45a802111a2 0xbe4191817f007a 0x3c006800b004a))) (q (q (w 0x14cc35140258056 0x943fc83dd0ba6 0x137401e408d801e 0x126a046c08d011f) (w 0x1ecc01489110306 0xf6417c8395034a 0x163c55b884107ba 0x290c01e880d09ba)) (q (w 0x20400780250056 0xfc10b8215011a 0xa54351403f840e 0xf426e86650e22) (w 0xac00780171486 0x23401f8081004a 0x9652a8788802f 0x3c010802b002e)))) (q (q (q (w 0x36005800d02fe 0x112a007c1bf03b1 0x16200bc2b5009e 0x252c1558061009e) (w 0x2a3c519402b80fe 0x11840c2403f9062 0x18618a8b070552 0x161430588ef0d71)) (q (w 0x20642e86070b8e 0x24f2046c361110d 0xe4c1c7829b072a 0x17242e8838c812f) (w 0x42405b87d70536 0x84a04bc09701b6 0x286a05dcb431376 0x299400440e184ee))) (q (q (w 0xe5c1cc881881ef 0x50627280088263 0x19ca0abc3b5031d 0xff427740498092) (w 0x2a9c11980fe82b3 0x5fe035823a82e3 0x220c1c31f05e5 0x275c0044189895e)) (q (w 0x68e4f08008831f 0x55a0d4c5c50011 0x130c4994157878e 0x8c405241ab9342) (w 0x21bc1c587b08377 0x1c4441d87b309ae 0xbc417c83210f12 0x1da428a82810f56))))))) (q (q (q (q (q (q (w 0x2c3cb826504d2 0x25cc3d682b300fe 0x2c18e82f28017 0x1fc15987970cfe) (w 0x21f4004400b8eaa 0x7ce1f3897e83bb 0x220ebc1d70011 0x13040044201897a)) (q (w 0x8ee25580088467 0x2212fc4a90011 0xf9c0044265895a 0x51e249814684f3) (w 0x2213ec4a30011 0x12e400442818942 0xa5e25f8008852b 0x22152c33d0011))) (q (q (w 0x124c1a242ab867e 0xb062498346857b 0x22165c3410011 0x76c00442d18976) (w 0xb5e24983ea83b7 0x22173c9890011 0x26c400443119332 0x41608280088627)) (q (w 0x2218bc9a10011 0x1b5400443198fda 0xcce4e080088643 0x244a171c2e30011) (w 0x25e4004433d8926 0xd064e98008867f 0x221a2c5f90011 0x124c26542bf857e)))) (q (q (q (w 0xd4643d8008868f 0x221bfc4d10011 0xabc00443c79306 0xf4624988c8855f) (w 0x221f3ca6f0011 0x287400443eb954e 0x107e4bf800887fb 0x22214cb230011)) (q (w 0x1164004429f853e 0x11364e380088863 0x2222ccb110011 0x124c033447190aa) (w 0x11ce249857480cf 0x22241c4930dc5 0x20d400444a19266 0x27604e80088947))) (q (q (w 0x22252c9710011 0x138c00442bb8576 0xcee19d8008894f 0x2207fc0ff0011) (w 0xa0c00443c38786 0x75624981d48507 0x30a022c0450011 0x155c00440c38926)) (q (w 0x12a64e480088927 0x220d2c1a50011 0x1f2c004446588ca 0xf161e280088957) (w 0x221b2c3650011 0xcdc00440138026 0xdde1bb8008866f 0x22256c5290011))))) (q (q (q (q (w 0x28c00441f783ee 0x101e20380088147 0x22257c99f0011 0x5c400442418482) (w 0x6ae0d5800882e3 0x1c52004c1f30011 0xa7412141f39026 0x142c23484c88487)) (q (w 0x11fa25cc1450a1a 0xcd412f40dd81ba 0x6d422783f488ff 0xf9c0d085048977) (w 0x6862358143034a 0x28a225ec9a71251 0x6fc1a5428d851a 0x27941fe434b9592))) (q (q (w 0xfe44c243fd88ba 0x23ca133c3f704ce 0x99c10b82151532 0x8e44818734842b) (w 0x4fc26d86c084cf 0x104225fc143028a 0x1374450879703f6 0x1b041fc83f70dee)) (q (w 0x124c09f81450286 0xe544b7413f897e 0x12c14f866e8287 0x23141148231045e) (w 0x1ac454b869102fa 0x6f4431887514f2 0x34409f86930c4e 0x9c0568069017e)))) (q (q (q (w 0x21d20a2ca870042 0x7ee05680d1001a 0x3bc17b831d0289 0x271415280fd0566) (w 0xfde09f886303f6 0x6f451580db1441 0x5f41598627028a 0x19bc1178a970042)) (q (w 0x2a1c1fb827707f6 0x1a4434989c510c6 0x51609f81fb01fa 0xa940a2807f050d) (w 0x7ec07e8a87138a 0xbc207ec13f10c6 0x1f520a2c07f063a 0x34605680d1001a))) (q (q (w 0x34406782db048d 0xa9413740cf815a 0xcc00d81471262 0x4fc013841511ae) (w 0x9a407b89d48067 0x9c01983430582 0x2b40678415025a 0x224423d4027805a)) (q (w 0xf6c04340338e56 0xbdc17c81d100d2 0x25b40108ad501de 0x4fc0a24087827e) (w 0x21c3f385d2819f 0x33c37f8391072a 0xa4c07740878566 0x2fc152808707f6)))))) (q (q (q (q (q (w 0x4fc01389c501fa 0x7ba013c03d09b6 0x28439984710a2e 0x21e01e84d70faa) (w 0x42c2a285b706d1 0xf4138833500d2 0x4fc1c482b31456 0xce005803281a3)) (q (w 0x12c47f80cb0e59 0xb9c56a845b0092 0x8d404382f911a2 0xcc1438471132e) (w 0x1f5c453858709ba 0x3cc01081070a8e 0xe4406d804d00a6 0xacc17082a501a2))) (q (q (w 0xf426d813f007a 0xce01380fd017e 0x92a024c95b0f51 0xcc4ec404b91ee) (w 0xb042534033815a 0xcc09c8137026a 0x4fc0568027005e 0x4dc09a86f6810f)) (q (w 0xb1c15e40cb8272 0x4dc09a80810956 0x28ea068c13f0272 0x221c01080d11466) (w 0x4b436280cb0d6a 0xcc01680871366 0x1bdc0568027005e 0xcc09a81370272)))) (q (q (q (w 0x9e0568027005e 0xb613382390e01 0xbe26684970701 0x9c41ee887106d1) (w 0x21e1c38a668067 0x32e4ac813f043d 0x2182068c13f04dd 0x4fc48340fd827e)) (q (w 0x4de09f81d0826b 0xdca09cc13f0655 0x4fc1b64145827e 0x74609f8316837b) (w 0x276a0f7c13f0541 0x4fc1c541fb827e 0x91e09f89fa843f 0x172a133c13f077d))) (q (q (w 0x4fc502426f827e 0xa8609f83ce84e3 0x28aa08cc13f0231 0x4fc30b42bd827e) (w 0xb1e09f88648583 0x234216dc13f10bd 0x4fc3444317827e 0xabe09f82ae8657)) (q (w 0xa7a1b6c13f1211 0x4fc03e429f827e 0xdce09f896c80fb 0x24021c0c13f1315) (w 0x4fc2024387827e 0xefe09f8b3c8717 0x84a1e7c13f094d 0x4fc0ea4213827e))))) (q (q (q (q (w 0x10e09f804283ab 0xc721fbc13f0bad 0x4fc143431d827e 0xd7609f835c850f) (w 0x20c21b0c13f06c1 0x4fc1ef43f9827e 0x8d609f823487bf 0xd92202c13f0955)) (q (w 0x4fc2194365827e 0xa2e09f828a8823 0xfea0e6c13f0399 0x4fc0ca43fb827e) (w 0x4e09f8012832b 0x12b21cfc13f073d 0x4fc0514415827e 0xfe09f803e8147))) (q (q (w 0x232219c13f095d 0x4fc06b408d827e 0x63e09f818e81af 0x2ea0d5c13f0355) (w 0x4fc0ab40bb827e 0x4fe09f83fc82af 0x1cb21fec2b313b1 0xe5416e85d30a5a)) (q (w 0x1e6436787410722 0x1574201814e85bb 0x8c04c815b0a36 0x4240448481023e) (w 0x14c445381b10216 0x174c2e6856f0a96 0x2072011c1c1103a 0x1c0a044c56d1082)))) (q (q (q (w 0x8c0448099904e 0x5f438140238382 0x9442b488e50882 0x472044c09904aa) (w 0x256405140998646 0x9441c2415b84f2 0x272c05141c184a6 0x9e4046438584f2)) (q (w 0x1cf41aa87ce88b7 0x9441278395076a 0x124e26b874686ab 0x54c4ee80d105a2) (w 0x12844c9818b0b0a 0x62e13c809d0e72 0x277406882ad0d5d 0x9e404e858502a6))) (q (q (w 0xadc4698390894f 0x62c15284a70957 0x107c249418b84f2 0x129c0a882b701ca) (w 0x62c1c383b113ba 0x24fa0c5c73904f2 0x1d2411c8743116e 0xe1c1da83b71172)) (q (w 0x1c7412a8251072a 0xb9c3a444938e82 0x142f2844f08a2 0x11042f7856f03d6) (w 0x9440df870302fa 0x96c12b825904aa 0x1d1c3a086e70e3a 0x85c14084f2800b)))))))) (q (q (q (q (q (q (w 0x25ac01f88951236 0x2c409c8421008a 0x5141b580050e86 0x62c24984d70e8e) (w 0x1ce2002c73907fe 0x16002873f09ba 0x11c404e83610251 0x17ba094c2790562)) (q (w 0x944118893f00ba 0x1763a1871d04aa 0x65c13483b9043d 0x1a40358633050e) (w 0x1a5437381bf0112 0x4a43a0805d0e92 0x1c7439b800d0e06 0x137439f84d70e8e))) (q (q (w 0xb9a02ec7390e86 0x10ec3a4844f06aa 0x16a44728255127e 0x944002873d0f9e) (w 0xa942544089849e 0x54c4ee80d10253 0x39415682b70b0a 0x9e404e8975083e)) (q (w 0x1cfc02e80890e82 0x1ce426b84dd0e8e 0x17244e6405d8e86 0x4e649381088113) (w 0x22520c5c4d70e71 0x25ac2c282710596 0x31417c89970cae 0xf641b483dd072a)))) (q (q (q (w 0x16dc002873d04a6 0x1cdc00688410bd2 0x11042f685ad158e 0xe143a0870302fa) (w 0x17439c84dd0e7e 0x94412786e704aa 0x160c587470d2a 0x10c446d83f71685)) (q (w 0x70202ec2791236 0x1c0c34a817d0bd6 0x1439d825504a2 0x3440ed83208317) (w 0x39415a82a90b0a 0x9e420f87f512ea 0x1cfc373818b0e82 0x135c3a3800d09ba))) (q (q (w 0x1b9a0c5c7370e72 0x7042df85ab158e 0x62c38180050e76 0x1634a8251049e) (w 0x2c820c5c4db0e71 0x62c00241c1845e 0x864248865e800b 0x12a20c5c69d040e)) (q (w 0x28fc051421f8556 0xafa128c279049f 0xc840b4843504c6 0x3940eb841f089a) (w 0x9e412880570666 0x5a607b831902d6 0x8ea0b5c2790df1 0x75e13c81ff09d6))))) (q (q (q (q (w 0x7fc02e827b06fd 0x9e40eb816b033a 0x93c0b4831901ee 0xad41e3416984f2) (w 0x296c21a8031024e 0xc613c84770276 0x216a0b5c4630145 0x5ac18989ad04c6)) (q (w 0x3420cec27902d2 0x6220ebc2770552 0x68c0ce850d1372 0xc4c199805703ae) (w 0x9440b4827902d6 0x74427583c680af 0x5a413c885b04be 0x26b4131816b80ae))) (q (q (w 0xccc0b4827903ae 0x5aa0cec279067e 0x440c2416b8682 0xb8c0b3815908b2) (w 0x277414782bf0656 0x15c0b4827904c6 0x9440ce819f088a 0x220c0e740578682)) (q (w 0x5ac13c80d105aa 0x15e1a0819d00ae 0x1ce03980eb0211 0x3d2075c7e90211) (w 0x41a07ac39113fe 0xcea083c0ed126a 0xa7c3e04159867e 0x5ae290859282d3)))) (q (q (q (w 0x6160d582330941 0xf20cec2d104c9 0x5ac1cf419f89ae 0x68e18e895c82d7) (w 0xef20d5c6bf0881 0x103414d806905ee 0x148c10284410bf6 0x15f42bf820711c2)) (q (w 0x1afc1f08225058a 0x36c0fb84a50f6a 0x1c5435380af0152 0x3c439781f30d06) (w 0x136c3b640a98042 0x2a652180a9015f 0x8c41e686bf0041 0xe5425882950f82))) (q (q (w 0xe3c132877104f2 0x2a416581db013a 0x75e057872f0e2a 0x186431081ab0041) (w 0xe4c1ca829b09f6 0x1ed425883e1068a 0x8c4521809d04f2 0x76c13282950f82)) (q (w 0x1cbc05487710596 0x57c27f40a98e2a 0x1f94292824b0492 0x7de0da88c48357) (w 0x75c52580af0151 0x7a401040a99486 0x23dc03580ea83af 0x81c0c980eb8042)))))) (q (q (q (q (q (w 0x191439786a70152 0x844075424f8226 0x64c32286670f7e 0x5a2075c0a90d4e) (w 0x3ac0eb82290462 0x1a9c05487150326 0x44c322872f0222 0x1dc2075c0af049e)) (q (w 0x644545416986ea 0xf940e04191853a 0x5e442b820d0412 0x31449b85430386) (w 0x1c540f9876d11da 0x1cbc52180570f6a 0x1e6c04a81690cce 0x1a9c07584670d06))) (q (q (w 0xfaa057c0af0152 0x128c075c3510816 0x1f04288876c82d3 0x864102871502d2) (w 0x1e3435380a90efe 0x1dc406681db015e 0x5a60b48204819b 0xd4405681799532)) (q (w 0x1f043b881a9034a 0x17241ec8911072a 0x199c3b6892b0fae 0x2a43bf81db019a) (w 0x2b6057878d0d4e 0x1662057c0050a39 0x142cd40cd800a 0x826002859c83af)))) (q (q (q (w 0x180a106c0050a25 0x141d74211800a 0x94600284e8849f 0x2b7a129c00509e1) (w 0x144774255800a 0x9660028b3e84af 0x5201ac0050069 0x142964015800a)) (q (w 0x16002813084b7 0x252a003c0070079 0x7cc0f48645063a 0x8406d872f0d4e) (w 0x224441787aa8263 0x19fc0058515122a 0x36c17087110e56 0x2e010804d01e6))) (q (q (w 0x12417383dd11d5 0x161c2c785791082 0x135c0108ac90d1a 0x143411c425f807a) (w 0x8a11cc25f0452 0x1cb4349872500d6 0x2b5411c80238c62 0x8d414382f9026e)) (q (w 0x1374005847105e6 0x36c01e82b30082 0x4c41c4804d00a6 0x2e01082a501e6) (w 0x134005831705e5 0x7a2005c2a50566 0x21d405087a901be 0x4c601080538ece))))) (q (q (q (q (w 0x1c0433a817d02fd 0x4c4318872d0d26 0x7bc13b83fb005a 0x25cc1c88471058e) (w 0xa941b98317009e 0x13e15980210726 0x37c11781e90939 0x2a1c01e86791036)) (q (w 0x84098c03d1482 0x13c18b84f682ff 0x13e1598393054a 0x101c318830f0045) (w 0x1c9437282bd00fe 0x13c39782b30082 0x135c1b887328047 0xf41c8838703df))) (q (q (w 0x61a011c0230566 0xa4402c80930332 0xc740d180cf00be 0xaf202cc2b300fe) (w 0xbe419240938566 0xa6014827705de 0x23ac38583f50f25 0x35c47b80210052)) (q (w 0xf0402c809300d2 0xa94011804f072a 0x98c15983910726 0xa408d80928053) (w 0x190c16e878a8053 0x1fdc3f78a5303c6 0x12c46285870d7e 0xe54034807f11ee)))) (q (q (w 0xaf401082b30722 0x34401682d9002e 0xa4157811907f6 0xe4c1528023009e) (w 0x3ba011c2b30722 0x24c03f817f04ee 0x8c1db8137070e 0xacc1c98391054a)) (w 0x47 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,68725584355386),(1,282281160255049905683988545575),(2,14315123814493904920648),(3,138553901924411),(4,1121525515335147634),(5,8080624277616015270002),(6,16711803015),(7,4169432588351288385583),(9,76472675576862014193336434),(10,15054128499942016950351),(11,1062978718636040331),(13,113813212414094),(16,46),(17,986402128183517298),(18,15436873824),(19,14161666199),(21,936862535705043083),(22,16912711741),(23,856730677777242087376860889119),(24,2810231495004491473314439260366349970583994482),(25,7342241038334515871766),(26,1072086299564922611997169934350),(27,68725584355357),(28,1121528813870252205),(29,16913318106),(30,86),(31,9187564043223227007144),(33,121509995208846),(34,1121528813870030962),(36,11585672299648100302874),(40,8634058125577939419334),(41,9150287701271007166511),(42,119860391796882),(43,1058472921126355058),(45,27808651527886044909617183),(46,9335137998015349522546),(48,1085496716705767562),(50,11142189240628413808657),(51,2031731),(54,1139543211507310793),(57,1288079526508879883),(62,76473450484245341574242449),(64,5111761502066625447662411179319343),(67,121510196502674),(68,226506979418191),(70,129207784661199),(71,103),(75,66196436693305054948745230),(76,1085490669526048920),(77,16644784218),(78,124259511984242),(80,16644177936),(81,129208120082546),(82,309519770017737200168606097422),(83,282282671486287045049010348046),(84,131956093378672),(85,98416425255046),(86,1080944732324888602),(87,1841990940500246534),(88,1121528813870391469),(91,2951834876848101343246),(93,1139543212648005808),(96,626471412470475264000325591087),(97,1139531116141191283),(101,1085496717980836020),(102,1787984033285242952),(103,7822351843439678726283),(104,14228750536),(105,990912328638890130),(106,12322933991431280402446),(107,129207314800844),(110,61146921975065661993044060364001869858),(112,1085494517682487497),(113,1085494517682217105),(114,1058470170803470504),(115,11585037196439035723823),(117,76473745609606683595956338),(122,990912328102019210),(123,1058472919313989746),(124,8855491033430806093867),(125,70730425570698806728327248),(126,139103322218696),(127,1139547610090717298),(128,940939013525403965817992208413),(130,9335133493865563725938),(131,3357577669831192469526),(134,18136064199188363872485390),(145,492781045625923436017268661065435272437774),(146,194621209362531),(147,91819019944070),(148,1121520566727778418),(149,98416089710726),(150,124804368777350),(151,9187564043226247192749),(152,126454307356719),(153,14905419600110310195234),(154,1810641),(156,436899743470403598),(159,9335174030111171895410),(160,1032479775902164654429017956383),(161,1585388572453380175),(162,16711950540),(163,15705333875),(165,123699353321488),(166,1139544861915750605),(167,1324114368224616454),(170,579423646274885375150797488175),(171,76473192207307015183794383),(172,1139547610090782834),(173,1085496718316396658),(176,1441271737995706424),(177,10551947481162623344671),(178,50180425894265383641185104880162127906),(180,76473745650139080242151538),(181,9335137998015014060238),(184,76473745623131776531898482),(185,1734183115005848895502),(188,626472924366133000129159020658),(189,1121528812594897041),(192,10994736881380184383498),(193,1085491219147604110),(194,9150643533480057020530),(196,124258908258418),(197,616561846235745496803427352590),(198,9298244509318241820880),(199,70730462468694406227099762),(200,7383693401798483610300884095459404),(201,1080983764852793371),(202,1121528814138679501),(203,1040445326866129038),(205,57491484122092335728539755907505143818),(206,1121513419297931378),(207,121),(208,9335174030110097776754),(210,1139547609687761010),(212,1139547609016713330),(213,1072090532096639916701118726186),(221,309519770017737202917385166862),(222,15101165721),(224,11584848044704326213661),(225,2398346976348290105366),(226,13577312604387052888081),(230,1121528814138876129),(231,1058470171139219594),(232,76171477279255118197964914),(234,76473450479738445626982515),(235,1824012830304206920),(236,508963939007725616),(237,12013690994),(238,1062978720179241074),(239,1121528813870227632),(241,1360215733547810830),(243,9187564043226314293448),(244,2398346971400487780369),(245,11142342363015744405542),(246,1139543211641249949),(247,123708547719232),(248,571990865300494109075311173679),(249,131951865233469),(250,1139547611097038878),(251,6530440169057463648270),(253,76171514199766512648708300),(256,136905640812658),(260,1837523629186318408),(261,76170960693846110863245326),(262,1751918947952836614),(263,9335174032310597722319),(264,36272091640008665385730100),(265,9335137998013873062076),(266,1121523314634203308),(271,1121520566324584562),(281,139104664068210),(282,1067469673812541582),(285,134155586650226),(288,9335174021863827538034),(289,7343088965789655503642497999257626),(290,1085494517749383337),(291,139104396075212),(295,247617025508246573941046968348),(296,15089702383366206349318),(297,18943669410322057190275958781101072418),(298,14942425704640249831496),(299,309519165923802827066224107567),(300,14942074387581001416719),(301,130869909614858166656557073),(302,55916988558237004380774447),(304,579423646275164631312976044046),(306,134154512908402),(307,121510733349021),(309,8043465012764586795031),(310,66196141712057802028720186),(311,139104597410001),(316,129208120270962),(318,134705409581170),(319,1085494517279621265),(320,134705409843314),(321,76473745654662473360932978),(322,9298240006267967611082),(323,8523382166934332252302),(325,626470506219332373586554446000),(326,15503794342),(330,139104933027954),(331,139104664330354),(332,74961444299150665274023967),(336,139103053611165),(337,15052948530999511834634),(338,120410819158130),(341,117112149532786),(348,3579060207453001211918),(349,8634067138824910782578),(352,98968060395688),(356,569498362565541990585361358879),(357,120410684416114),(360,136905641074802),(363,15436898419),(365,1013431426891784399),(369,1099002568523808882),(370,1121528813870096557),(371,1139547610761887858),(374,995409880751382726),(389,2434159055104830888741362848923682),(392,136903292002418),(395,132505379938511),(398,116562259992721),(403,9335151511563212128460),(404,10551929466763308425241),(405,1085495068646342832),(406,1139531664017686696),(408,72543149883980306501066778),(411,309519467786282299260091490318),(412,623992510003987340193853915183),(413,9335174021863693779058),(414,1139547061006073971),(415,15168348274),(418,990912325082046578),(419,9150688572223633391731),(420,34156139337725794375401519),(421,4169450606597081890863),(422,104576031409769848825667615),(424,1139547610090455154),(427,9298212975317508284491),(430,9335137998014544224463),(434,76473745587108476802629746),(438,16980254908),(443,1139527816330846322),(448,1121520016971915467),(450,1085496718316494962),(451,123709890977992),(453,132505379938449),(464,579423646275164598329103564814),(465,1008919572671488015),(473,9187514500331542896742),(478,1080977167783157775),(479,1139544860841803964),(481,1139547610023698546),(482,1139531664151781490),(484,9335137998015349202993),(486,37783211921946417352228890),(487,981883686357368946),(488,9335169526508390031475),(491,9298244509318241714379),(495,9335174025161289031864),(497,2914878330610391531537),(499,1139547610761625714),(500,15705358563),(501,1139547610493157490),(502,127008761307271),(503,10552465437457210073166),(505,119857236893723),(508,98967590600871),(510,950373334452945035),(512,31738103154494604124217358),(514,9335173996571838972018),(515,1058466318552809536),(520,132506722214088),(522,9335174019113974956146),(524,1771099123350428139534),(526,11142914397690499817514),(527,136904365744242),(532,1139547609687883890),(534,37783211944481458322112560),(535,34156139337732942140547119),(537,9335106467318923386994),(539,11142761224169368928294),(547,581900130225930512271197724686),(548,139103053766856),(550,139103388999794),(554,16643940416),(555,9298140877039728304144),(556,1017933374499733618),(557,1058472920723611762),(560,1085496716772851885),(562,9335174026810422042738),(566,111225787599529898595065903),(567,942144),(569,1884275),(570,1080977166776803392),(573,8486150848331855028246),(574,1080917242319331386),(575,134155586125907),(577,126457662562382),(578,3948017612972643278879),(579,123616354661143794283773986),(586,3579082731498989117471),(587,119857236664347),(589,15436824666),(591,115),(592,1099007517198532722),(597,1058470172011749515),(601,8043708243427744768027),(602,927827290380279867),(603,8634004010904221769771),(604,9335137989766931775669),(605,8744553896798023327803),(606,1085497268072366281),(610,37782879903088132489469969),(614,1135030266030686301),(615,623992510225402357356692242479),(627,4464621025927287545903),(630,1121531012893655225),(638,13577312604387119996975),(641,11806479192865622056977),(644,32342123274879160088256529),(648,4612122917624860860447),(651,136355146301483),(652,14315123789751604543522),(655,15089887040847405711394),(659,1860030631871299598),(661,1771099123350428106766),(663,1771099123350428106769),(671,616566985867709923647262564412),(672,76473450461721297466007696),(676,16644833376),(677,3547423),(682,1765477032278147158),(688,3219755),(691,2629935),(693,3481903),(695,3547439),(696,8855491110951476633678),(697,1139514620849135674),(700,3383611),(705,9298244509318241558704),(714,9298212975316300472413),(719,981870487184056384),(720,94904624852840169098043423),(725,3481935),(726,3514703),(729,1080950231963402264),(733,3383643),(737,1445705513467076639),(743,9335174030110903369933),(746,3219811),(755,2973999),(762,1035908187906162790),(765,1288061931101593614),(771,1080944184179867760),(772,1116972981198831736),(773,1053922586415644778),(777,16913465468),(778,21542740048),(784,3383659),(813,10552591572331100192815),(821,1116979028982431768),(828,15436316700),(838,4169450593402942357552),(839,3579078221848289452046),(844,1116976276310319127),(855,129207784521866),(856,129208119345182),(858,80273610948666),(860,80273610948672),(862,927840490828922958),(863,1080992560945946667),(866,1008886590141939808),(870,1035948324778795213),(872,113253590360079),(878,2914918868503522131982),(885,16644685902),(887,28991823952),(890,127558852665479),(891,136351522848936),(892,1117024664487215302),(899,282282671486287056044932063263),(933,10201784459),(937,126458467868762),(945,9298239962829606887517),(946,16913318012),(947,16644276252),(952,16644964464),(953,940910601039015841510602686524),(978,1116991675178483832),(980,2031674),(983,136349106462736),(1000,1139543212648317117),(1002,2031846),(1003,3383583),(1004,2629919),(1008,1288165847500521494),(1009,1135026961186545691),(1010,3547457),(1013,1008859099196284955),(1015,3383599),(1017,4169401053256077271062),(1018,1121523315976560841),(1019,1135035757279698987),(1021,1080943081916342302),(1023,436893146400636950),(1024,3579078221850168516630),(1028,136355146186839),(1029,37783101309046414865981457),(1030,1441214007528063023),(1031,8855419025868775497821),(1035,131956831314032),(1037,15435751482),(1039,16643711040),(1040,1288079525166702606),(1041,7343049349592778218679346689310730),(1044,9298240006262598221958),(1045,138553901154419),(1046,8634058125027780444298),(1049,995363693812990016),(1052,2398346971950243561486),(1055,13826056343),(1056,3514721),(1058,37782510941179012280967216),(1060,24181431311148993462222862),(1067,3416379),(1068,2580767),(1073,942110),(1076,1288149350664626190),(1077,309517350763947246979794550798),(1081,3416445),(1082,2031646),(1083,436893149622222862),(1088,3416411),(1090,111527207249060129654824974),(1092,1085494517682217095),(1098,130306826453197),(1099,2398328957551734079502),(1100,14020088505352482938909),(1101,132505111175335),(1103,126454307012635),(1107,3481969),(1108,1080992561818869790),(1110,127008761061545),(1112,8670987639219748421766),(1116,9298244509318174744777),(1117,9298244509318241452204),(1121,11142315338119445266446),(1122,2398346971951317467150),(1126,1040445877025063113),(1127,1008923428546789520),(1134,1139544862318485724),(1135,34156139369243293977493518),(1136,3481963),(1137,139104060407989),(1138,3416427),(1141,9298240005718076661856),(1144,1058466323049865370),(1146,1288155947735384166),(1148,1080943079768596527),(1149,14020088508102268911676),(1157,1085495067773632685),(1159,58828167438379),(1163,11585118260681968443421),(1164,436899745752383536),(1165,132506655146153),(1166,14020088509751939129436),(1169,1058466873409659027),(1171,19261038684),(1174,436893146400636942),(1179,26296350451642499535708185),(1180,139104597278893),(1183,13356005721448725102666),(1184,1121528813870252208),(1185,436892596644823057),(1187,2398346971951317467174),(1188,936862535235461264),(1189,114363102093451),(1190,9298244509318241714380),(1191,1139539913509396685),(1192,193520556695625),(1194,4611978784841981575194),(1197,94909827478717237681414170),(1199,136905574113449),(1200,1441187618846318617),(1201,122105197422654854925770786),(1205,1121528814205984976),(1210,136904701657257),(1213,114363102478351),(1214,616566985867709923647262564411),(1218,1044962122311254216),(1223,1058472370229600461),(1229,1121519466746282169),(1233,37783101295536166142435376),(1236,1292601816894627888),(1249,127558852591785),(1254,193521630584911),(1256,1022604971449958754996294475818),(1260,14631461010),(1262,127008761258150),(1269,1288079526509109279),(1270,9298244509318174605513),(1271,120960977158219),(1274,5301854223),(1276,13355929156955920621615),(1279,120960977551507),(1280,175929444278332),(1281,127558852821198),(1283,7583834161),(1286,1441220604597854256),(1287,1121528813870399694),(1288,139104932921525),(1291,1139544862318485692),(1292,129758144512172),(1295,1135030811692597264),(1296,2398346977998698528794),(1298,1135039612953878729),(1302,1062978718233100426),(1303,8855419053355559501905),(1304,1630414672719790122),(1305,1121528813870399654),(1306,127007486189734),(1308,109412398870107956041179215),(1309,15436669062),(1310,1121528814205796553),(1313,16108011632),(1315,113259361722383),(1317,131951865233435),(1318,15034065048),(1319,12322934001327489499150),(1320,126457662333006),(1321,37783101309053562094321711),(1324,113253993013263),(1325,9150666051479267508390),(1326,1085466478122246202),(1327,98967590600768),(1329,91281499948405366939050026),(1332,1292595219824869423),(1333,224308023312483),(1336,2957607),(1337,127008760971369),(1341,1085466478122246174),(1345,1121528814205984944),(1347,1884190),(1350,264946674421302480245042307086),(1351,124806650757288),(1352,97318323159183),(1355,127001244287006),(1356,136904432885932),(1357,1288077326948753422),(1361,15435980858),(1366,128658296430698),(1369,10201022487),(1370,27505239328232134907518990),(1371,1035926881885814886),(1373,16643940410),(1375,10551947470166701629457),(1380,1441214007528095791),(1381,1621361843598065703),(1383,1288072927291629590),(1386,131951059410991),(1387,109412398870107956040917039),(1394,1855551770315939888),(1399,193521630584905),(1403,1040445877024596103),(1407,1121530463808970936),(1412,1085496717511073962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2386730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1a9432181e90e59 0x34c09a82f28053 0x8c079804d0016 0x2e24f82b30022) (w 0x4b400589231161 0x1b72011c9ff0016 0x182025c3570fc6 0x5e18a845f002e)) (q (w 0x13644284010901 0x1c1434883290ca5 0x166258847e809f 0x11e11080470445) (w 0x6b4030c90f0e59 0x1f942b78207049a 0x105c20185d309e6 0x12e203fc1d907ba))) (q (q (w 0x912049c23d0542 0x258c01040d38392 0xd42e989cc81df 0x2a32079c07b037e) (w 0x118c1734119860e 0x4de23480d08237 0x104a0bfc3a30741 0x520b7c16702de)) (q (w 0x161c2e489610a3e 0x20e43eb81b70372 0x8c4062807b0652 0x66613c816a830f) (w 0x12e10583630095 0x1c54369879b030d 0x20d1c0c50fe6 0x1fac3ba41ad8a22)))) (q (q (q (w 0x7644aa879283b3 0x2a6054860683b3 0x82e3be85950929 0x886090811f0365) (w 0xf426b82990a91 0x9361b388768473 0x3e60d980f90361 0x1a1c1ce892713d5)) (q (w 0x134c3c187910e32 0x1e2c1ce89268363 0x215c13081230d02 0x151c2b5854311ca) (w 0x614072412390d2 0xe0c19a891b0536 0x9e40cc84cd005e 0x8424b83ff0246))) (q (q (w 0xbe43485431102 0xeac0eb80ef0495 0xe9c11781c103c2 0x19ec0b0892712a2) (w 0x1ddc3ba87090e46 0x161c2e48221005e 0x151c3eb88570ad6 0x8403d88690a86)) (q (w 0x1f1a017c1b105c2 0x4f40e540ef8376 0x2ec50b807d068e 0x1e9203ec45d07a2) (w 0x8f411f824b0792 0x168203ec07d0452 0x3b43dc85170486 0x3ba05dc0210e32))))) (q (q (q (q (w 0x23942c380bb00fa 0x150c3eb88571102 0x1c64010807b02c6 0x134c22a87830f22) (w 0x67c3dc402f805e 0x6643d4807d8e0e 0x8401782e107fe 0x1ccc19b87c681df)) (q (w 0x1ec3d48549033e 0xbe017802101de 0x1434244822903ed 0xbe017809a81df) (w 0x2ec22e81d50679 0x150c42b888111ca 0xb84269802102c6 0x1a1a05dcabb005e))) (q (q (w 0x220443981130202 0x7a42a187af10ae 0x1f1c118802102c6 0x2ec07684d308aa) (w 0x8205dc02f1576 0x15c1ff87a900fa 0xbe04d802f0176 0x1f60f683c5151d)) (q (w 0x270a017c02f0dd5 0x1f4410940bb884a 0x17602e82790636 0x8e2080c2ed00a1) (w 0x40413b81238542 0x71c1e7413d82ae 0x11a42a0848d11c6 0x1a62028c0bb00a2)))) (q (q (q (w 0x41c0298161822a 0x135c3b38517045e 0x17411c803d0042 0x616033802f0f52) (w 0x8a4510817d0051 0x15040da80d106ee 0x7b41e780e3048a 0x14413b81850126)) (q (w 0x1ea401080ed027a 0xa6033802f00ba 0x142c11481e90141 0xc8c18b82970246) (w 0x3b4014831f0636 0x19c01787a90042 0x1522014c03d103e 0x8c4288810702c2))) (q (q (w 0x5f428480a10c26 0xf40108809103e 0xa4017815b0f52 0x2802014c09b00ce) (w 0xc0c400402f8b86 0xf44fa824c80a3 0x287c016405180a2 0x24e284802080bb)) (q (w 0x3740ba844f03b9 0x2034116822b02ca 0x229c2b585871402 0x6fc1ff85470fae) (w 0x8e4087869881bb 0x1f8455f8649007a 0x1e8c36d802101ba 0xa403387710f52)))))) (q (q (q (q (q (w 0x59440640e3833e 0x8428b81bf020f 0x161c500822d0456 0xffc2a387d70ad6) (w 0x3a091c6db0f46 0x146409ec30d0836 0x834116822b000a 0x31c0df80711442)) (q (w 0xf40108517092a 0x48c3f08821003a 0x3b43d186db0f22 0x38c01487710f52) (w 0x24c3244005833e 0x7611786870226 0x28042c3857912b5 0x3b43dc801d0127))) (q (q (w 0x15c3b887a9033e 0x26c0338029000a 0x760cf8732800b 0x21044e64005800a) (w 0xe1400240298b1e 0x16bc527409b80ce 0x6fc22380350536 0x1e8c36d87bf0606)) (q (w 0x253c05140c780f6 0x67c06340e384f2 0x26c03382790042 0x28b2063c6eb0a92) (w 0xac422e835d08c2 0x19c22d41238016 0x31e00e8005018e 0xec4142808703a1)))) (q (q (q (w 0x4ec50c408784f2 0x3dc4ee8a5b0062 0x1abc41482ad02a6 0x21c2558279013a) (w 0x31c04e809b01c6 0xc60338279000a 0x21e1c382db1199 0x1c6406f822f0125)) (q (w 0x2243f781ae8127 0x1efc28b807b037e 0x26e010875d0f22 0x8bc2fd88590091) (w 0x17ba063c71901be 0x113c0da843d006a 0x109405d80ef0516 0x1a1c1e082bb00fa))) (q (q (w 0x8428b807b018e 0x1d743dc86db0f46 0x18c16f40bb87c2 0x108c13382bb01a2) (w 0xbe4227829b0916 0x17bc1ee89f90882 0x6d40db81ab0ba6 0x31c46280a10d0e)) (q (w 0x8428b807b07c6 0x1e8c05d87c70462 0x1d743dc87910e32 0x14018806707c2) (w 0x11240f6868680c7 0x11ac03d84bd018e 0x246c22686f70042 0x1a1c0c3866a8177))))) (q (q (q (q (w 0xf8c03d80a1018e 0x1f1c11880210a2e 0x1c6436d87a30176 0x19c01e80630eba) (w 0x26c0188791000a 0x238451840638062 0x1a42be832305e6 0x8bc063804900a6)) (q (w 0x1ee438c868701be 0x1822024c5170042 0xf041a2807d1112 0x14e1f0800b0092) (w 0x110403485e71185 0x104c14d82f50292 0x9dc21180e10636 0x2841918af68137))) (q (q (w 0x274430485870a06 0x12404d8267068a 0x1c6402987c70462 0x145c1f0800b0f72) (w 0x26e01880050042 0x2c04e83ed0c11 0x944151844081c3 0xd420c85ef01d2)) (q (w 0x7c403488df08a6 0x182400c86f5082e 0x95c3e383c1068a 0x1a1c0108517037e) (w 0xf8404d87bf0126 0x18c170800b01c2 0x1e8c033800506fa 0x1ee43c887190db6)))) (q (q (q (w 0xe8c43540198062 0x18e33e80df0042 0x288200cc19f0031 0x7ac369409b837e) (w 0x6400e40df823e 0x544146837a8033 0x2ec343807d0222 0x1bac26b807b018e)) (q (w 0xc41da82bb007a 0x1403380190042 0x444063868680fb 0x1bac1bd84d700f6) (w 0x1f445c818f007a 0x19c00c80310042 0x44434c407d800a 0x145c063852b0d0e))) (q (q (w 0x1dc426b807b037e 0xc4010803d0dd6 0x7600e807d0032 0x38203ec1130d01) (w 0xc401e84d700a6 0x14e002801d00ce 0x161c08985030141 0x8c41f089d10092)) (q (w 0x1ea43dc80e10a2e 0x8401e84d70c26 0xc402988b9070e 0x7400c800500ce) (w 0x28d2024c03d103e 0x44c1bd82771292 0x3e40f740538222 0x36c08485470ad6))))))) (q (q (q (q (q (q (w 0x1a40938281016a 0x1be40a4820303fe 0x9dc51a819715ee 0x3441198117017a) (w 0x3d41538327037a 0x10cc082802100a6 0x2c00c8031076a 0x14033801d007a)) (q (w 0x24c3b340538092 0xedc01e84d70ee2 0x12400280190062 0x161c28b89d08033) (w 0x3841188a0107c2 0x184c3d487710f72 0x12400c803d09ae 0x14018801d00ce))) (q (q (w 0x1f5401e881f00a6 0x6600b8246800b 0x760df807b0099 0x1e2433281150c81) (w 0x192c3f189428063 0x72a024c7930ebe 0x14e01c89411136 0x28a033c147141d)) (q (w 0x2600482790196 0x5b414684110025 0xe44a085cf00a6 0x4da009c42107d6) (w 0x4c467826f0526 0x86c2794013852a 0x9f410240538402 0x2bfc41f81e70127)))) (q (q (q (w 0xfc10e816f02ce 0x27b44a0811d00a6 0x4c00484210072 0x13143894053800a) (w 0x283431787090e0a 0x174c0ef87e5036a 0x289402483dd01a2 0x14c17c88cf01f6)) (q (w 0x1424f80090026 0x34c022803e8027 0x4c002849f0072 0x13cc49c82148093) (w 0x14fc26740538842 0x9aa050c4cd005a 0x36c0bf87ff035a 0x8419c80a10206))) (q (q (w 0x2a0c45d8583034e 0xd7c01e80530122 0xe2c168835b06de 0x24009804905f2) (w 0xffc0028421093e 0x15bc11080348027 0x1e34118802e8093 0x1c2c3a787750f26)) (q (w 0x14e23e8704805f 0x1014250821702e1 0x203c0d283c513b2 0x2b401e8495072a) (w 0x1012048c0ed052a 0xe740d28677078a 0xf4050c495072a 0x28bc02980910606))))) (q (q (q (q (w 0x1e2a05dc29512be 0x1e340b1870701ba 0x1b0c3c3874f0eea 0x10a205ec3ff0e16) (w 0x174c2b983db072a 0x6fc34780490ce6 0x1c3438487150da2 0x246048877e818f)) (q (w 0x3b4010807b1259 0x28614a895f0142 0x1ec3eb824d159d 0xf4050874d0112) (w 0x2f405d80c70122 0xa54270895f0042 0x841de83368123 0x5042c440a18f82))) (q (q (w 0xc0c3af82311402 0x2ee51780530142 0x8dc0c08a630041 0x188450080731472) (w 0x4943f2856f0a96 0x17542b085d30b92 0xe6c000855507b6 0x138438d87050e2a)) (q (w 0x2112039c3ff000a 0x1443af40bd940e 0x14603980a1017a 0x1dfc11886151401) (w 0x2ec02887090f0a 0x4c24f8091005e 0x12640c84013800a 0xbe44088e5069a)))) (q (q (q (w 0x17c4017854313d5 0x1e542428397019a 0xbfc23c84d9155a 0x27d405b402f85f6) (w 0xbc0768aad053a 0x13d40b58aa30906 0x27d4241402f85ae 0x2a8c4158231014a)) (q (w 0xfa40ac402f805e 0x12541ca88dd00a3 0xec14a803d1036 0x126c0028013005e) (w 0x22440b402f8026 0x2a8c01081630fae 0x1d4c01780130906 0x6fc02640738026))) (q (q (w 0x13638a87050da2 0x14e38880530042 0x290a048c5110ec9 0x24414a80210182) (w 0xf45288495072a 0xbc009800500a6 0x74010405380e6 0x1dec517874d0efe)) (q (w 0x76009802f00a6 0x4e00e80130049 0xe1200ec45d05cd 0xbe41eb402f893e) (w 0x12029c097071a 0xfa033c02f00ce 0x11414a81a112be 0x108409a818c80e7)))))) (q (q (q (q (q (w 0x174c18283dc8123 0x6d452e80350c5e 0x22ea04bc6b30e1a 0x24415d80971216) (w 0x11401086d100e6 0x14210802f00ce 0x3cc010402f8e0a 0x1c5438286b30e1a)) (q (w 0x4e2017c013005e 0x19e1ca83c11496 0x12043d380490bfd 0x25e03d81bf1346) (w 0x25c1f880490ddd 0x1d8c09c4097837e 0xab405140a19496 0x9e44ba841f01ca))) (q (q (w 0x293410c8afe8147 0xaec4c280d10502 0x8403d809100a6 0x2894051842100e6) (w 0x812029c0a300e6 0xcb410c80eb01b2 0x112415d81a506f2 0x1414a895f0146)) (q (w 0xe5412e80668123 0x98c213832707d6 0xa54010807b0122 0x16ca033c0050146) (w 0x8c41f186450346 0x1ec3e086bf0142 0xc0c04b40918042 0xf4010807b0122)))) (q (q (q (w 0x1402980670146 0x19e009802f093e 0x77c4e881b515c9 0x8c40f380d107c2) (w 0x5f41ca82bb144a 0x1cc3af802112fa 0x2462048c0a30eae 0x25e1ca83c1096a)) (q (w 0x113c50884170695 0x10a417386bd0452 0x840df8097034a 0x208a04bc29512be) (w 0x168c0f28125008e 0x95406682110bb2 0x13e457783a9074a 0x188443988410ee6))) (q (q (w 0x161c2c4858f0af2 0x1d7c11885711402 0x1d440488759012e 0x127c05180670eae) (w 0x1427083ff005e 0x4e2017c01306fa 0xeb433f4047913e 0x543d94067808e)) (q (w 0xbc23940158f2a 0xe541e080468123 0x25e0478710808f 0x10ac1b2821707d5) (w 0xaec1208283047a 0x4fc023850b07d2 0x72455b4047852a 0x10ac050c48f02f6))))) (q (q (q (q (w 0xbe426e83bb04ce 0x88c2438014814b 0x215c2e4817702be 0x1f5c08681c31072) (w 0x1b7408483670a86 0xe341c7829b01b6 0x1b2c3ca8311014a 0x1ec15c83050c82)) (q (w 0x123a052c23109ba 0x99c2158a3d0976 0x110c20f40b7872a 0x3442158a3d0142) (w 0x28605b8391055a 0x94413a80c906d1 0x6ac2dc85d3002a 0x1eac0be88c5036e))) (q (q (w 0x1b2c3ca80db0142 0xae4182864105f2 0x28611884dd00f6 0x540bb81b9090d) (w 0x88c112824b0492 0x1f5c42b85870b92 0xa9405081090a86 0x8c403380a5066a)) (q (w 0xc0c52180470eca 0x137415c87950d96 0x8401e809700f6 0x4c048802f000a) (w 0x540478754802b 0x99c15d4015805e 0x18ec4a0827f0716 0x5f446283e3036a)))) (q (q (q (w 0x8411880630746 0x1e2c3a780730f26 0x109c1df402f8146 0x62c46283eb0452) (w 0x841d181bf02fa 0x11e051878b052a 0x84412781e5122d 0x18e1a7830105fa)) (q (w 0x13e4031846d0041 0x15e443988a711f6 0x28042c385890b1a 0x11c3c988eb0462) (w 0x1e2c017878d007a 0x1c2c1be84e10146 0x127c012874f0f0e 0x4e00a80050026))) (q (q (w 0x62200ac0af14d5 0x2262012c0270156 0xe54193402f875a 0xbe228802e808f) (w 0x18e005838101e9 0x46a021c1350085 0x72033c98f05a6 0x21c011401d8786)) (q (w 0x1c040098690810f 0x2861cd897c8123 0x4410f81cf01a1 0x2ae09080de814b) (w 0x113c420814305cd 0x2de56483490b1e 0xf9c1ca844f085d 0x2de05b82290852)))))))) (q (q (q (q (q (q (q (w 0x1bc183843905d1 0x297a032c065038a 0x1a5a037c1a5078a 0x1a4c34e86a7016e) (w 0x23e40898682816f 0x1eec032864a8177 0x30613b80d0817b 0x4a418b86cd03f5)) (q (w 0x4b40938a32818f 0x1c6c00087088193 0x42c410826a8003 0x3362fd864c8197) (w 0x21d2069c2ab0339 0x23c3954005800a 0x19c54c841481b3 0x234158802308ca))) (q (q (w 0x1a32033c005001a 0x113c22182ef05f2 0xb9c0ac8a3b0452 0x1e2424a83950852) (w 0x2a1c24d84dd037e 0x364033803d1486 0x11cc0108005001a 0x26c2034067812e)) (q (w 0xb4c22582f302ea 0x3c401683d3112a 0xb2c06988f101b6 0x8c054882903b6) (w 0x34010800b0562 0x25c2398007000a 0x4ac22c406780ce 0x107c05280e5056a)))) (q (q (q (w 0x9e422d89750fea 0x140068067093e 0xa540a6814480cf 0x236239800500ce) (w 0xac4011808f0765 0x8e0338005001a 0xea04dc06b0295 0x21a011c023011a)) (q (w 0x21e002800d0562 0x8c043849f00ad 0x23c2fa402380ce 0x14006800b013a) (w 0x19e239802307d2 0x1e2c321830f00fd 0x2ad2043c0050042 0xc3c178863900d2))) (q (q (w 0x14010807f05f2 0x21e010808702fa 0x1dec3d585090c81 0xff40678155010e) (w 0xcfc0ed812b1476 0x3414a80ff06a2 0x19c04b83e9000a 0x3640df802308e6)) (q (w 0x16ec0cd40878042 0x161c216830d0612 0x8c4422804101da 0x182c2ca877d141a) (w 0xea020c78b0f76 0x33a043c067010e 0x3fc19f8a3b07fa 0x16402d408d801a))))) (q (q (q (q (w 0x1f04118839b079a 0x2b43228607011a 0x1ed43bf81930a12 0x25c043878d0d7e) (w 0x34010806701b2 0x11cc01183e9000a 0x2343fd807e80b3 0xa541a881db0256)) (q (w 0x1a9412b81bf0d5a 0x1a4c353869d0d46 0x11cc02c86910d3e 0x8c002800d07d2) (w 0xe541a240598042 0x1864017891d0cea 0x1cd42588ad70c42 0xb2c1f081a904ca))) (q (q (w 0x2c35c81db013a 0x257c037402f801a 0xe542cf8735052a 0x1c8c01e8495035a) (w 0x1cb4392846f005e 0x8c00287010e5e 0x9b2017c0590042 0x187c49f891d0536)) (q (w 0xa1c317405b8bde 0x16c024825b00d2 0x99438d84b105a2 0x27416583e10352) (w 0x3400586b503b6 0x1acc01081bf000a 0x266c102405b8e1a 0x20b4068801b081a)))) (q (q (q (w 0x6e0d4802706a2 0x81c10c8ab3112d 0xaac00d816900d2 0x1ad40ed81a9004e) (w 0x8c24f8005001a 0x1012037c059005e 0xf641888395034a 0x8401a85d313b2)) (q (w 0xd638686b3000a 0xc4420280430349 0x4401a806913b2 0x1414a895f00de) (w 0x1c2c24f8059005e 0xd4000803c806b 0x8c389870b00b6 0xbc0df849f00b2))) (q (q (w 0xb2c0d440358042 0x4ac11d404383b6 0x2c021805b825a 0xbba021c295001a) (w 0x105416681350812 0x10140fc81a507d6 0x276407f83110352 0x10c02c829512be)) (q (w 0x32a037c005093e 0x864034880d0fb2 0xaac0b4801b040e 0x76c01e81a9004e) (w 0x84021806f0022 0xbc02c8023000a 0x1b12037c035093e 0xd14340407f8102)))))) (q (q (q (q (q (w 0x21cc27d8395075a 0x1eec1188a0d0b12 0x2e433640818f16 0xb411880db016a) (w 0x231420c80bf018a 0x95c31d40878a56 0x1ac143863d0c96 0x2040be808700d2)) (q (w 0xf413284b105a2 0x2c03f81db0596 0x840df8005001a 0x1f8c3bb82568103) (w 0x314019408781da 0x252c33682f705f2 0xd64081810f00aa 0x17c01e83350686))) (q (q (w 0xbd401580c08067 0x140ce802b863a 0x15ac2c3810680ab 0x74c113857d0af2) (w 0x192c1ca803300aa 0xb4115822d092a 0xf4034806b0452 0x288436f87a70f0a)) (q (w 0x76404389550832 0xb84020807f02fa 0x6fc1ff8005001a 0xd403780810042) (w 0x8c02c802f093e 0x106105878a8067 0xe641cb813d0411 0x8b424a80af0266)))) (q (q (q (w 0x1dc03882590456 0x288436f87a70f0a 0x76404389550832 0x25401e804102fa) (w 0xd403780810066 0x1640108023037e 0x1252019c49f005e 0xac01e8269008e)) (q (w 0x29c303864500d2 0x64c3bf80ad0a12 0x1400682950086 0x1ed438a83ff0042) (w 0x144401e402b8046 0xd638a800b0efe 0x181c05481930159 0x1e3401587c1006a))) (q (q (w 0x34017849f0066 0x402015c059000a 0xfac0d28409026a 0x6a418881f90582) (w 0xa544af804301fe 0x20342b381e2805f 0x5a400d820700d2 0x276400881db0556)) (q (w 0x218c021802f004e 0x1a9412b81bf0d5a 0x1a7c34986a70d3a 0x1402c802b0d22) (w 0x196a008c0210046 0x44011802100fa 0x4141f482e28037 0x6940bc402b852a))))) (q (q (q (q (w 0xcec01389d90166 0x10cc015802f02ae 0xec013c1050086 0x140118011093e) (w 0xd14031402b80ce 0x13b41024033800a 0x16c0958127004a 0x2c1c38033025a)) (q (w 0x960028371001a 0xf401180270001 0x127c0158025000a 0xdc04d40018022) (w 0x1cb439a8723014e 0xffc01180270042 0xac0128005007a 0xce0008011093e))) (q (q (w 0x1eec510850900b9 0x843f187850fee 0x1df401b801a806b 0xac012803d0046) (w 0x84200dc011093e 0xb0c0f08289069e 0x94c1a5843f09f2 0x114452980e708da)) (q (w 0x229c055801b02fa 0x1fbc2bc862110e6 0x161c2c4858d0fae 0x138401a8231141a) (w 0xffc0028023004e 0x4424f802b004a 0x8401981bf0002 0x255401b80ba8037)))) (q (q (q (w 0x1afc0c9877f0f82 0x9400080330036 0x127c013802b007a 0x440108023000a) (w 0x53c5388aca8003 0x574144801f0806 0xd2c34688c5128e 0x9c35688a90462)) (q (w 0x1a940df817d093e 0x434886930d4e 0x8c00284e10022 0x7f41ef40018042) (w 0x30c0a38a33081e 0x91a008c4210246 0x83c287401b832a 0xfe4235803905ca))) (q (q (w 0x6c0a38a3312ea 0x2844008806d0822 0x6400040118842 0xa0c18b81008033) (w 0x641f4833f1476 0x14006804300da 0x35c01d80198002 0x5e24f8001002e)) (q (w 0x6401d83e9018d 0x40028017093e 0xc5c44a896a802f 0xb2c13282d103f6) (w 0x2c064807303b6 0xd4c4cd400b801a 0x108401783eb00da 0x6b438440198016))))))) (q (q (q (q (q (q (w 0xbca00dc70b0e36 0x1a422b832307ae 0x1e1405384950a12 0x10401087350f26) (w 0x1444391401f8036 0xdbc04c40238e4a 0x56c00c81fb129a 0x40028421093e)) (q (w 0x25ec4624025802e 0x77c18a81b507ae 0x8c11880250842 0x6c020817d003e) (w 0xf40ad800b0032 0x127c00b83ff0842 0x6e00280010042 0x284356401f950e))) (q (q (w 0x1ac400580190d36 0x1a4c34e801f10c6 0x4002801b0d22 0x22b454881828017) (w 0x250400883d7028e 0x11cc210812f039a 0x4005831f000a 0x20c3a580928023)) (q (w 0x246c10b815112be 0xb3c11a803f0116 0xdac0228375028a 0x5c097896b1282) (w 0xc7c002800d0022 0x218a000c0010016 0x2e000846f0026 0x11d452c82b90079)))) (q (q (q (w 0x1a4c006c71f0e4a 0x2832008c0010042 0x1f5405b86ad0052 0x1a9c34e86b1037e) (w 0x4400986910d2e 0x2e00080210016 0xc0c0a38a73001d 0x2243f784370292)) (q (w 0x840be84d90d46 0x1a5c353869d0d4a 0x2c048846f0026 0x4c006400f8002) (w 0x1aaa006c0210002 0x95c27386ad016e 0x1a9c34e86a50606 0x1a4434f86930d2e))) (q (q (w 0x2c0078021001a 0x12dc382400b8002 0x12d4510400d8002 0x438284b3001a) (w 0x18bc183804c801f 0x438a87050e22 0x137416440118042 0x10a41ba803d0452)) (q (w 0x5e3ea8113076e 0x11ec2c383670a4d 0x6626e8231141a 0x6454380170f65) (w 0x13743aa8641060e 0x291c008803d1486 0x11cc06c811315aa 0x4600580010042))))) (q (q (q (q (w 0x13741178a6911e9 0x4c200cc03d0cf2 0x3645218019022a 0x25c008800b0042) (w 0x31403d88388023 0x6fc018822f0eaa 0xf4521867909ba 0xf5400080850226)) (q (w 0x36404b80210016 0x142c11481e88033 0x3b414a83cb0c82 0xf424d800709ba) (w 0x25c00c81310faa 0x44010800b08e6 0x1df2003ca8701b2 0x5f43eb86a502c6))) (q (q (w 0x6fc5648a210b0e 0x6605180568023 0x195403089370ce9 0x33200dc7010d26) (w 0xb200fc32900f6 0x52011c2290852 0x39c51089d1013e 0x1a9403a807902fa)) (q (w 0x13c055801f03c6 0x1f5c3f7857907de 0x6c0df8ac90b0e 0x4541b883870046) (w 0xf41ff80010226 0x1c00280210032 0x27ba00ac49f0016 0x202c42480db1066)))) (q (q (q (w 0x18439683070662 0x1c04349871f0c62 0x2b541be800b07aa 0x14ba00dc001148e) (w 0x3432c8635018a 0x15ac032400d8002 0x1242a385af0bfe 0x1c34027862f0e26)) (q (w 0x7e0068001148e 0x188c02485af01a9 0x9654d83290cc2 0x283411484290179) (w 0x15ac2d585871402 0x942a387d7114e 0x4523800d003e 0x2584139830a804b))) (q (q (w 0x13f424088c5101a 0x16b42c385f705d6 0x15b43f7830702fa 0x193c0f186270d4a) (w 0x94348868b0d2e 0x6c1b88375070e 0x400a8ad5148e 0x6401e84e107fe)) (q (w 0x1c0028021093e 0x29c39640158016 0x1c043498a590e46 0x3f4011401b8002) (w 0xfcc0084027805a 0x2b242c387d7009e 0x4541b8800f004e 0x6fc01e80010226)))))) (q (q (q (q (w 0x1400c80150036 0x1c1ff849f0016 0x26a4065400f8042 0x452381bf003e) (w 0x189c08c86a48023 0x291c34886970d36 0x3f4025401f8002 0x7c00680250022)) (q (w 0x3c523837106ea 0x6400a801b037e 0x4010849f007a 0x1400383ff0016) (w 0xc0f980e6801b 0x25840db81b90226 0x161c2958173083a 0x1afc3da88570ad6))) (q (q (w 0x642a185470fae 0x199c26d80c50652 0xffc0058375007a 0x1cbc3cd8005000e) (w 0xef435387590e2a 0xe000800d0042 0x364003c0010025 0x3600283750017)) (q (w 0x5c32085030ec9 0x161c38884730226 0x1d5433283290fae 0x400584dd0e56) (w 0x3e01e800d0042 0x5f43d58b090289 0x19e4011893702ea 0xc00283b3001e)))) (q (q (q (w 0x1374332871108e6 0x3401e80210016 0xec00e8050801b 0xc0058473001a) (w 0x11ba005ca87000a 0x2400d400d800e 0x1c9402983ff0006 0x3401080070e3e)) (q (w 0x2c00280030002 0x9f441f8204800f 0xfc57f816702de 0xcac5018045042a) (w 0x1c24f836b0162 0x2c00284210002 0xb941b640078006 0x1a6a004c1f50072))) (q (q (w 0x1a741ad82bb0142 0x29ec4a0832f0716 0x1ab411883e30c4e 0x114010817d0012) (w 0x1a5c24f8a970d62 0x2c00386910d26 0x280030002 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h59 h80 h91 h95 h97 h107 h108 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2386730 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u95 (R u91 Z1379 91) 95),(R u59 Z2602 59),Z3847⟩,⟨Z333,(R (R Z1796 u97 97) u107 107),(R (R Z2884 u55 55) u64 64),Z3956⟩,⟨(R u80 Z700 80),Z2017,Z3221,(R (R Z4050 u93 93) u96 96)⟩,⟨Z1048,(R (R Z2299 u47 47) u61 61),Z3596,Z4130⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1469 u31 31) u61 61),Z2678,Z3881⟩,⟨(R u1 Z424 1),Z1872,Z2946,(R Z3974 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2046,Z3335,(R (R Z4068 u96 96) u107 107)⟩,⟨(R u82 Z1113 82),Z2337,Z3663,Z4148⟩⟩,⟨⟨Z194,(R (R Z1547 u93 93) u96 96),(R (R Z2726 u55 55) u61 61),Z3912⟩,⟨Z513,(R u34 Z1906 34),Z2998,(R Z3996 u107 107)⟩,⟨(R u82 Z910 82),Z2109,Z3460,Z4093⟩,⟨Z1192,Z2365,Z3739,Z4164⟩⟩,⟨⟨Z277,(R u34 (R Z1729 u2 2) 34),Z2783,Z3932⟩,⟨Z622,Z1958,Z3071,Z4016⟩,⟨(R u18 Z982 18),(R u98 Z2160 98),Z3519,(R Z4114 u107 107)⟩,⟨(R u18 Z1290 18),Z2488,Z3799,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1406,Z2623,Z3854⟩,⟨(R Z378 u16 16),(R u34 Z1811 34),(R (R Z2907 u119 119) u128 128),Z3960⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2025,(R (R Z3225 u125 125) u128 128),(R Z4055 u93 93)⟩,⟨(R (R Z1075 u87 87) u93 93),Z2309,Z3615,Z4135⟩⟩,⟨⟨(R u65 Z126 65),Z1500,Z2682,Z3898⟩,⟨(R u65 Z443 65),Z1881,(R (R Z2959 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,Z3351,(R Z4072 u96 96)⟩,⟨Z1126,Z2343,Z3682,Z4152⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3916⟩,⟨Z530,(R u34 Z1924 34),Z3010,Z4004⟩,⟨Z917,Z2117,Z3465,Z4101⟩,⟨Z1227,Z2370,Z3758,Z1227⟩⟩,⟨⟨Z300,(R u98 Z1739 98),Z2793,Z3937⟩,⟨Z632,(R (R Z1982 u47 47) u55 55),(R (R Z3097 u44 44) u64 64),(R Z4022 u87 87)⟩,⟨(R u82 Z999 82),(R (R Z2192 u44 44) u47 47),Z3538,(R Z4118 u107 107)⟩,⟨(R u18 Z1303 18),(R Z2537 u97 97),Z3805,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1413,(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨(R u80 Z399 80),(R u98 Z1829 98),(R Z2911 u128 128),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u80 Z816 80),Z2033,(R Z3229 u128 128),(R Z4059 u93 93)⟩,⟨(R u18 Z1083 18),(R (R Z2326 u111 111) u125 125),Z3619,Z4139⟩⟩,⟨⟨(R u65 Z130 65),Z1504,Z2693,(R Z3903 u96 96)⟩,⟨(R u65 Z450 65),Z1892,Z2965,(R Z3982 u87 87)⟩,⟨(R u18 Z891 18),Z2059,Z3399,(R Z4076 u96 96)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2356,Z3694,Z4156⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1666 1) 34),Z2755,(R Z3922 u87 87)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1938 98),Z3017,Z4008⟩,⟨(R u91 Z952 91),(R u34 Z2137 34),Z3491,Z4106⟩,⟨(R (R Z1233 u87 87) u96 96),Z2377,Z3763,(R (R Z1233 u87 87) u96 96)⟩⟩,⟨⟨Z314,Z1746,Z2800,(R Z3943 u87 87)⟩,⟨Z651,(R Z2006 u111 111),(R u108 Z3117 108),(R Z4026 u87 87)⟩,⟨(R u82 Z1011 82),(R u108 Z2266 108),Z3553,(R Z4122 u107 107)⟩,⟨(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),Z3813,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z88,(R u91 Z1430 91),Z2665,Z3873⟩,⟨(R u1 Z417 1),(R u98 Z1841 98),(R u59 Z2926 59),(R (R Z3970 u79 79) u107 107)⟩,⟨(R (R u80 (R Z826 u79 79) 80) u96 96),Z2042,Z3323,(R Z4063 u93 93)⟩,⟨(R u82 Z1103 82),Z2331,Z3635,Z4143⟩⟩,⟨⟨(R Z164 u2 2),Z1516,Z2710,Z3908⟩,⟨Z486,(R Z1900 u97 97),Z2992,(R Z3988 u96 96)⟩,⟨(R u82 Z903 82),Z2077,Z3445,(R Z4081 u107 107)⟩,⟨Z1187,Z2361,Z3724,Z4160⟩⟩,⟨⟨Z244,(R u34 Z1715 34),Z2778,Z3928⟩,⟨(R u108 (R u80 Z598 80) 108),(R u98 Z1948 98),(R u63 (R u59 Z3029 59) 63),Z4012⟩,⟨(R u18 Z972 18),(R u98 Z2152 98),Z3498,Z4110⟩,⟨Z1271,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3773,Z1271⟩⟩,⟨⟨Z319,Z1779,Z2859,(R Z3950 u107 107)⟩,⟨Z671,Z2011,(R (R Z3199 u61 61) u64 64),(R Z4030 u87 87)⟩,⟨Z1032,(R u108 (R Z2271 u107 107) 108),Z3589,Z4126⟩,⟨(R u95 (R u91 Z1368 91) 95),(R u98 (R u82 Z2583 82) 98),Z3829,(R u95 (R u91 Z1368 91) 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u95 (R u91 Z1384 91) 95),(R u59 Z2603 59),Z3848⟩,⟨(R (R Z347 u79 79) u87 87),Z1799,Z2897,Z3957⟩,⟨Z722,Z2019,Z3222,(R Z4051 u93 93)⟩,⟨Z1059,(R (R Z2300 u47 47) u61 61),Z3602,Z4131⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1470 u31 31) u61 61),Z2679,Z3895⟩,⟨(R u1 Z426 1),Z1874,Z2947,(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2047,Z3337,(R Z4069 u96 96)⟩,⟨(R u82 Z1115 82),Z2339,Z3665,Z4149⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1548 u93 93) u96 96),Z2732,Z3913⟩,⟨Z517,(R u34 Z1910 34),Z3001,Z3999⟩,⟨(R u82 Z912 82),(R (R Z2112 u97 97) u107 107),Z3462,Z4095⟩,⟨Z1197,Z2367,Z3741,Z4165⟩⟩,⟨⟨Z288,(R u98 Z1735 98),Z2787,Z3933⟩,⟨Z624,Z1959,(R u59 Z3073 59),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u18 Z983 18),(R u59 Z2184 59),Z3521,(R Z4115 u107 107)⟩,⟨(R u18 Z1293 18),Z2499,Z3800,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1407,Z2624,Z3855⟩,⟨(R u80 Z387 80),(R u98 Z1826 98),(R Z2908 u119 119),(R Z3961 u79 79)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2027,(R (R Z3226 u125 125) u128 128),(R Z4056 u93 93)⟩,⟨Z1076,Z2320,Z3616,Z4136⟩⟩,⟨⟨(R u65 Z127 65),Z1501,Z2690,Z3899⟩,⟨(R u65 Z446 65),Z1882,(R (R Z2960 u123 123) u125 125),(R Z3979 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2054,Z3378,(R Z4073 u96 96)⟩,⟨Z1132,Z2344,Z3684,Z4153⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3917⟩,⟨(R Z536 u27 27),(R u98 Z1932 98),Z3013,Z4005⟩,⟨Z924,(R u34 Z2122 34),Z3467,(R Z4103 u107 107)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2371,Z3759,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z308,(R u98 Z1740 98),Z2794,Z3938⟩,⟨Z633,(R (R Z1983 u47 47) u55 55),(R u108 Z3111 108),(R (R Z4023 u87 87) u107 107)⟩,⟨(R u82 Z1000 82),(R u108 Z2261 108),Z3540,(R Z4119 u107 107)⟩,⟨(R u18 Z1305 18),(R Z2538 u97 97),Z3806,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1418 u27 27),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨Z402,(R u108 (R u98 Z1836 98) 108),Z2912,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u80 Z818 80),Z2039,Z3317,(R Z4060 u93 93)⟩,⟨(R u18 Z1087 18),(R (R Z2328 u111 111) u125 125),Z3620,Z4140⟩⟩,⟨⟨Z139,Z1510,Z2696,Z3904⟩,⟨(R u65 Z452 65),Z1893,Z2966,(R Z3985 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2063,Z3427,(R Z4077 u96 96)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2357,Z3706,Z4157⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1668 1) 34),Z2756,(R Z3924 u93 93)⟩,⟨(R (R Z588 u16 16) u44 44),(R u98 Z1942 98),(R u63 (R u59 Z3019 59) 63),Z4009⟩,⟨(R u91 Z963 91),(R u108 (R u98 Z2145 98) 108),Z3493,Z4107⟩,⟨Z1235,Z2381,Z3764,Z1235⟩⟩,⟨⟨Z315,Z1751,Z2802,(R Z3945 u93 93)⟩,⟨Z653,(R (R Z2008 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),(R Z4027 u87 87)⟩,⟨Z1021,(R u108 Z2267 108),Z3560,(R Z4123 u107 107)⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),Z3817,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1436,Z2666,Z3874⟩,⟨(R u1 Z420 1),Z1852,(R u59 Z2927 59),(R Z3971 u79 79)⟩,⟨(R (R u80 (R Z827 u79 79) 80) u96 96),Z2043,Z3325,(R Z4064 u93 93)⟩,⟨(R u82 Z1107 82),Z2332,Z3639,Z4145⟩⟩,⟨⟨Z172,Z1525,(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨(R Z509 u66 66),(R Z1901 u97 97),Z2994,Z3991⟩,⟨(R u82 Z906 82),Z2088,Z3446,Z4083⟩,⟨Z1189,Z2362,Z3733,Z4161⟩⟩,⟨⟨(R Z270 u2 2),(R u34 Z1716 34),Z2779,(R Z3929 u107 107)⟩,⟨Z618,(R u98 Z1949 98),(R u63 (R u59 Z3030 59) 63),Z4013⟩,⟨(R u18 Z973 18),(R u108 (R u98 Z2154 98) 108),Z3500,Z4111⟩,⟨(R u91 Z1277 91),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3774,(R u91 Z1277 91)⟩⟩,⟨⟨Z320,Z1782,(R (R Z2880 u55 55) u64 64),Z3951⟩,⟨(R Z692 u16 16),Z2013,(R (R Z3200 u61 61) u64 64),(R Z4031 u87 87)⟩,⟨Z1037,(R u108 (R Z2273 u107 107) 108),Z3591,Z4127⟩,⟨(R u91 Z1369 91),(R u98 (R u82 Z2586 82) 98),Z3830,(R u91 Z1369 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R u91 Z1391 91) u123 123),(R u59 Z2609 59),Z3849⟩,⟨Z353,(R u34 Z1800 34),Z2901,Z3958⟩,⟨Z735,Z2020,Z3223,(R Z4053 u93 93)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z2302 u47 47) u61 61),Z3613,Z4132⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1471 u31 31) u61 61),Z2680,Z3896⟩,⟨(R u65 Z434 65),Z1875,Z2948,(R Z3976 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2051,Z3339,(R Z4070 u96 96)⟩,⟨(R u82 Z1120 82),Z2341,Z3670,Z4150⟩⟩,⟨⟨(R u1 Z206 1),Z1617,Z2736,Z3914⟩,⟨Z519,(R u34 Z1911 34),Z3003,Z4000⟩,⟨(R u82 Z914 82),(R (R Z2114 u97 97) u107 107),Z3463,Z4097⟩,⟨Z1202,Z2368,Z3745,Z4166⟩⟩,⟨⟨Z289,(R u98 Z1736 98),Z2788,Z3934⟩,⟨Z628,Z1962,(R u59 Z3075 59),(R (R Z4019 u87 87) u96 96)⟩,⟨(R u18 Z985 18),(R u59 Z2186 59),Z3525,(R Z4116 u107 107)⟩,⟨(R u18 Z1297 18),Z2512,Z3801,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1411,Z2636,Z3856⟩,⟨Z392,(R u108 (R u98 Z1827 98) 108),(R (R Z2909 u119 119) u128 128),(R Z3962 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),Z2028,(R (R Z3227 u125 125) u128 128),(R Z4057 u93 93)⟩,⟨(R u18 Z1077 18),(R (R Z2323 u111 111) u125 125),Z3617,Z4137⟩⟩,⟨⟨(R u65 Z128 65),Z1502,Z2691,(R Z3900 u87 87)⟩,⟨(R u65 Z447 65),Z1886,(R (R Z2961 u123 123) u125 125),(R Z3980 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,Z3385,(R Z4074 u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2345,Z3686,Z4154⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3918⟩,⟨(R u91 Z541 91),(R u98 Z1936 98),Z3015,Z4006⟩,⟨Z936,(R u34 Z2125 34),Z3488,Z4104⟩,⟨(R (R Z1230 u87 87) u96 96),Z2374,Z3761,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨Z309,(R u98 Z1742 98),Z2795,Z3939⟩,⟨Z634,(R (R Z1984 u47 47) u55 55),Z3112,(R Z4024 u87 87)⟩,⟨(R u82 Z1007 82),(R u108 Z2262 108),Z3542,(R Z4120 u107 107)⟩,⟨(R u18 Z1306 18),(R Z2539 u97 97),Z3808,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1424 91),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨Z406,(R u98 Z1837 98),(R u59 Z2916 59),(R Z3967 u79 79)⟩,⟨(R u80 Z821 80),Z2040,Z3318,(R Z4061 u93 93)⟩,⟨(R u18 Z1094 18),Z2329,Z3632,Z4141⟩⟩,⟨⟨Z146,Z1513,Z2699,Z3906⟩,⟨Z455,Z1894,Z2978,(R Z3986 u93 93)⟩,⟨(R u82 Z901 82),Z2064,Z3432,(R Z4078 u96 96)⟩,⟨Z1182,Z2358,Z3716,Z4158⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1669 1) 34),Z2757,(R Z3925 u96 96)⟩,⟨(R (R Z590 u16 16) u44 44),(R u98 Z1943 98),(R u63 (R u59 Z3023 59) 63),Z4010⟩,⟨Z970,(R u98 Z2148 98),Z3495,Z4108⟩,⟨(R Z1259 u27 27),Z2435,Z3765,(R Z1259 u27 27)⟩⟩,⟨⟨Z316,Z1764,Z2804,(R Z3946 u96 96)⟩,⟨(R (R Z665 u79 79) u93 93),(R (R Z2009 u111 111) u119 119),Z3177,(R Z4028 u87 87)⟩,⟨Z1023,(R u108 Z2268 108),Z3561,Z4124⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),Z3823,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1440,Z2670,Z3875⟩,⟨(R u1 Z421 1),Z1866,(R u59 Z2928 59),(R Z3972 u79 79)⟩,⟨(R (R u80 (R Z828 u79 79) 80) u96 96),Z2044,Z3327,(R Z4065 u96 96)⟩,⟨(R u82 Z1108 82),Z2333,Z3641,Z4146⟩⟩,⟨⟨Z173,Z1545,(R (R Z2722 u55 55) u61 61),Z3910⟩,⟨(R Z511 u66 66),(R Z1903 u97 97),Z2995,Z3994⟩,⟨(R u82 Z907 82),Z2096,Z3451,Z4085⟩,⟨Z1190,Z2363,Z3735,Z4162⟩⟩,⟨⟨(R Z272 u2 2),(R u34 Z1719 34),Z2781,Z3930⟩,⟨Z620,(R u98 Z1950 98),(R u63 (R u59 Z3035 59) 63),Z4014⟩,⟨(R u18 Z974 18),(R u108 (R u98 Z2157 98) 108),Z3505,Z4112⟩,⟨(R Z1286 u93 93),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3793,(R Z1286 u93 93)⟩⟩,⟨⟨Z322,Z1791,(R (R Z2881 u55 55) u64 64),Z3952⟩,⟨(R Z694 u16 16),Z2014,(R (R Z3201 u61 61) u64 64),(R Z4032 u87 87)⟩,⟨Z1038,Z2276,Z3594,Z4128⟩,⟨(R u95 (R u91 Z1372 91) 95),(R u98 (R u82 Z2587 82) 98),Z3831,(R u95 (R u91 Z1372 91) 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1394,(R u59 Z2614 59),Z3852⟩,⟨(R Z374 u16 16),(R u34 Z1803 34),(R (R Z2906 u119 119) u128 128),Z3959⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2021,(R (R Z3224 u125 125) u128 128),(R (R Z4054 u93 93) u107 107)⟩,⟨(R (R Z1071 u87 87) u93 93),Z2307,Z3614,Z4133⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1473 u31 31) u61 61),Z2681,(R Z3897 u79 79)⟩,⟨(R u65 Z441 65),Z1880,Z2958,(R Z3977 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2052,Z3341,(R Z4071 u96 96)⟩,⟨(R u82 Z1121 82),Z2342,Z3680,Z4151⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1628 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z3915⟩,⟨Z525,(R u34 Z1922 34),Z3004,Z4003⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2116 u97 97) u107 107),Z3464,Z4099⟩,⟨Z1224,Z2369,Z3756,Z4167⟩⟩,⟨⟨Z293,(R u98 Z1737 98),Z2789,Z3936⟩,⟨Z630,(R (R Z1979 u47 47) u55 55),(R u59 Z3080 59),(R Z4020 u87 87)⟩,⟨(R u82 Z997 82),(R u59 Z2190 59),Z3536,(R Z4117 u107 107)⟩,⟨(R u18 Z1299 18),Z2525,Z3803,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1412,(R (R Z2641 u119 119) u123 123),Z3857⟩,⟨Z398,(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),(R (R Z3963 u79 79) u87 87)⟩,⟨(R u80 Z814 80),Z2031,(R Z3228 u125 125),(R Z4058 u93 93)⟩,⟨(R u18 Z1081 18),(R (R Z2325 u111 111) u125 125),Z3618,Z4138⟩⟩,⟨⟨(R u65 Z129 65),Z1503,Z2692,(R Z3902 u93 93)⟩,⟨(R u65 Z449 65),Z1887,(R (R Z2964 u123 123) u125 125),(R Z3981 u87 87)⟩,⟨(R u18 Z890 18),Z2057,Z3395,(R Z4075 u96 96)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2351,Z3688,Z4155⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1663 1) 34),Z2753,(R Z3919 u79 79)⟩,⟨(R u91 Z546 91),(R u98 Z1937 98),Z3016,Z4007⟩,⟨(R Z941 u27 27),(R u34 Z2134 34),Z3489,Z4105⟩,⟨(R (R Z1232 u87 87) u96 96),Z2375,Z3762,(R (R Z1232 u87 87) u96 96)⟩⟩,⟨⟨Z310,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2799,(R Z3940 u79 79)⟩,⟨Z643,(R (R Z2005 u111 111) u119 119),(R u108 Z3113 108),(R Z4025 u87 87)⟩,⟨(R u82 Z1009 82),(R u108 Z2265 108),Z3543,(R Z4121 u107 107)⟩,⟨(R u18 Z1308 18),(R u34 (R u18 Z2551 18) 34),Z3809,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u91 Z1429 91),Z2647,Z3868⟩,⟨(R u1 Z411 1),(R u108 (R u98 Z1839 98) 108),Z2922,(R Z3969 u79 79)⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),Z2041,Z3321,(R Z4062 u93 93)⟩,⟨(R u18 Z1095 18),Z2330,Z3633,Z4142⟩⟩,⟨⟨Z161,Z1515,Z2700,(R Z3907 u107 107)⟩,⟨Z460,Z1898,Z2989,(R Z3987 u96 96)⟩,⟨(R u82 Z902 82),Z2065,Z3439,Z4079⟩,⟨Z1184,Z2359,Z3719,Z4159⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1714 34),Z2762,Z3926⟩,⟨(R (R Z591 u16 16) u44 44),(R u98 Z1944 98),(R u63 (R u59 Z3024 59) 63),Z4011⟩,⟨(R u18 Z971 18),(R u98 Z2151 98),Z3496,Z4109⟩,⟨(R u91 Z1265 91),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3767,(R u91 Z1265 91)⟩⟩,⟨⟨Z317,Z1778,Z2805,Z3949⟩,⟨(R (R Z670 u79 79) u93 93),(R (R Z2010 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),(R Z4029 u87 87)⟩,⟨Z1025,(R u108 Z2269 108),Z3582,Z4125⟩,⟨(R u82 Z1332 82),(R u98 (R u82 Z2577 82) 98),Z3826,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1455,Z2671,Z3879⟩,⟨(R u1 Z423 1),Z1868,Z2932,(R Z3973 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2045,Z3328,(R Z4067 u96 96)⟩,⟨(R u82 Z1109 82),Z2335,Z3661,Z4147⟩⟩,⟨⟨Z184,Z1546,(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨Z512,Z1905,Z2997,(R Z3995 u107 107)⟩,⟨(R u82 Z909 82),Z2100,Z3452,Z4091⟩,⟨Z1191,Z2364,Z3738,Z4163⟩⟩,⟨⟨Z275,(R u34 Z1720 34),Z2782,Z3931⟩,⟨Z621,Z1955,(R u59 (R Z3042 u27 27) 59),Z4015⟩,⟨(R u18 Z981 18),(R u108 (R u98 Z2158 98) 108),Z3517,Z4113⟩,⟨Z1288,(R u80 Z2476 80),Z3794,Z1288⟩⟩,⟨⟨Z330,(R (R Z1794 u97 97) u107 107),(R (R Z2883 u55 55) u64 64),Z3955⟩,⟨(R Z695 u16 16),Z2016,Z3220,(R Z4033 u87 87)⟩,⟨Z1044,(R (R Z2297 u47 47) u61 61),Z3595,Z4129⟩,⟨(R u95 (R u91 Z1378 91) 95),Z2594,Z3832,(R u95 (R u91 Z1378 91) 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
