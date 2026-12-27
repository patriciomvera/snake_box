import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s2394416 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737953558569) (lf 7584161873) (lf 141838208024582)) (node (lf 14027202705) (lf 14564335817) (lf 3350935) (lf 14027202705)) (node (lf 8117414155484147122316) (lf 14363025554) (lf 105562780467216) (lf 8117414155484147122316)) (node (lf 12685025453) (lf 123160135106716) (lf 12685025453) (lf 12685025453))) (node (node (lf 13355835527) (lf 136902151184565) (lf 991349) (lf 13355835527)) (node (lf 117108525703317) (lf 14027432139) (lf 3162443) (lf 117108525703317)) (node (lf 15101075615) (lf 119311441748167) (lf 117658213859356) (lf 15101075615)) (node (lf 62125695688721) (lf 6913024071) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13624500363) (lf 12953559225) (lf 208914994659388) (lf 13624500363)) (node (lf 87421443301511) (lf 114363102478534) (lf 3490145) (lf 87421443301511)) (node (lf 1482925) (lf 66526963769429) (lf 1490998) (lf 1482925)) (node (lf 132504104607889) (lf 136904835915977) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 113810124972175) (lf 127008023109831) (lf 3391773) (lf 113810124972175)) (node (lf 10330573028832560988168) (lf 123709085573321) (lf 3506553) (lf 10330573028832560988168)) (node (lf 12416524455) (lf 136903761928345) (lf 136353267253326) (lf 12416524455)) (node (lf 16443187381) (lf 1663147) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 9799024774) (lf 66524279136281) (lf 132506789224625) (lf 9799024774)) (node (lf 1812127763) (lf 15638012041) (lf 3473729) (lf 1812127763)) (node (lf 157232243359758) (lf 14564368595) (lf 131951059927056) (lf 157232243359758)) (node (lf 8707709976289488486540) (lf 1585320401323098192) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 40133315338247) (lf 7084382990303170461848) (lf 16443408564) (lf 40133315338247)) (node (lf 17044108140563) (lf 15906611405) (lf 3424599) (lf 17044108140563)) (node (lf 15100780689) (lf 118761685926086) (lf 1294366) (lf 15100780689)) (node (lf 62126769446929) (lf 127558852821190) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 918828892453707914) (lf 630857) (lf 3195139) (lf 918828892453707914)) (node (lf 118209782161559) (lf 113813011087502) (lf 3244397) (lf 118209782161559)) (node (lf 127005338443943) (lf 123709622509781) (lf 1687630) (lf 127005338443943)) (node (lf 3691421747) (lf 1080992019110232232) (lf 3691421747) (lf 3691421747))) (node (node (lf 113811198697611) (lf 963883583378350214) (lf 3490079) (lf 113811198697611)) (node (lf 14564139161) (lf 123709085573265) (lf 3375485) (lf 14564139161)) (node (lf 15637815465) (lf 1558296054108602394) (lf 136353804124246) (lf 15637815465)) (node (lf 1396146674501828630) (lf 16175177933) (lf 1396146674501828630) (lf 1396146674501828630)))) (node (node (node (lf 2617368583) (lf 101717107974297) (lf 132506990543024) (lf 2617368583)) (node (lf 14161207443) (lf 13893214411) (lf 3178821) (lf 14161207443)) (node (lf 10671595673) (lf 16443449557) (lf 113259898847256) (lf 10671595673)) (node (lf 97318524477583) (lf 1585320401323098192) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 1812062219) (lf 4362575917) (lf 1693419988130136120) (lf 1812062219)) (node (lf 30238650327059) (lf 5436465223) (lf 3359067) (lf 30238650327059)) (node (lf 15101075601) (lf 1777753) (lf 123155906297886) (lf 15101075601)) (node (lf 106114751783081) (lf 1908841) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 25840603766799) (lf 1745101) (lf 3449251) (lf 25840603766799)) (node (lf 100615985488007) (lf 53331750412305) (lf 3482023) (lf 100615985488007)) (node (lf 127005338427527) (lf 136904298930391) (lf 1966192) (lf 127005338427527)) (node (lf 7852171315) (lf 15906660555) (lf 7852171315) (lf 7852171315))) (node (node (lf 113811198828687) (lf 7047094345) (lf 3227941) (lf 113811198828687)) (node (lf 1946378251) (lf 132506252353737) (lf 3506557) (lf 1946378251)) (node (lf 11611234443) (lf 6510321741) (lf 131956831289446) (lf 11611234443)) (node (lf 828762948696850582) (lf 925775) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 11208302727) (lf 136902151184567) (lf 203417436569682) (lf 11208302727)) (node (lf 10182981059645553156114) (lf 5436448843) (lf 3342661) (lf 10182981059645553156114)) (node (lf 12953313433) (lf 1540279456911474758) (lf 131951596797976) (lf 12953313433)) (node (lf 96218677297294) (lf 1884387) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11476787339) (lf 103915929829532) (lf 136905573990584) (lf 11476787339)) (node (lf 47832446984199) (lf 5302181903) (lf 3318163) (lf 47832446984199)) (node (lf 1008911880117485712) (lf 53332287348761) (lf 1425454) (lf 1008911880117485712)) (node (lf 132503030849681) (lf 13282160193960348811304) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 96216999387275) (lf 12027736546106405347334) (lf 3277077) (lf 96216999387275)) (node (lf 6715326495144419672198) (lf 62128917192721) (lf 3375481) (lf 6715326495144419672198)) (node (lf 1035927981128999046) (lf 136904298930389) (lf 131954281152576) (lf 1035927981128999046)) (node (lf 12685058227) (lf 15906463915) (lf 12685058227) (lf 12685058227))) (node (node (lf 114908697059465) (lf 99135754527527676485877768) (lf 3359031) (lf 114908697059465)) (node (lf 87421711769739) (lf 1728595) (lf 85771570872336) (lf 87421711769739)) (node (lf 7315234829) (lf 6510321693) (lf 7315234829) (lf 7315234829)) (node (lf 100617260679318) (lf 647215) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1138823) (lf 35737953558553) (lf 7584161841) (lf 1138823)) (node (lf 7674638247921714299016) (lf 15638077641) (lf 3375425) (lf 7674638247921714299016)) (node (lf 1302559) (lf 5973385299) (lf 113259361976336) (lf 1302559)) (node (lf 11879686285) (lf 123160135041180) (lf 11879686285) (lf 11879686285))) (node (node (lf 11208417415) (lf 136901614280857) (lf 8121131093) (lf 11208417415)) (node (lf 117110136316053) (lf 15906480331) (lf 3342667) (lf 117110136316053)) (node (lf 12953297049) (lf 119311441748119) (lf 126454307012636) (lf 12953297049)) (node (lf 35737416605713) (lf 128108608643239) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 95117487743115) (lf 12953559217) (lf 208914457788476) (lf 95117487743115)) (node (lf 118208171548823) (lf 936862535504150670) (lf 3514795) (lf 118208171548823)) (node (lf 12081004712) (lf 66526963769417) (lf 123157516910646) (lf 12081004712)) (node (lf 7084346957107568115856) (lf 136904835915945) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 113811198713999) (lf 118211393151111) (lf 3359007) (lf 113811198713999)) (node (lf 12416393367) (lf 132505178595529) (lf 3539321) (lf 12416393367)) (node (lf 11342766217) (lf 8265118743802991411352) (lf 123159664394326) (lf 11342766217)) (node (lf 12685058197) (lf 129757540335786) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 1006706695) (lf 66524816023593) (lf 132506990739664) (lf 1006706695)) (node (lf 5570224147) (lf 8560262142083443769480) (lf 3506497) (lf 5570224147)) (node (lf 157232243326990) (lf 14832804051) (lf 136349106503696) (lf 157232243326990)) (node (lf 1433647) (lf 193520556802136) (lf 1433647) (lf 1433647))) (node (node (lf 756688309946753158) (lf 9150449853405299277976) (lf 2039929) (lf 756688309946753158)) (node (lf 30238650343447) (lf 8707854109071898132620) (lf 3490135) (lf 30238650343447)) (node (lf 15101075613) (lf 118761685926038) (lf 105563719991326) (lf 15101075613)) (node (lf 91882494582086001678942224) (lf 127558852821158) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 1171471) (lf 178126521466952) (lf 3293443) (lf 1171471)) (node (lf 100615985488019) (lf 1712209) (lf 3309933) (lf 100615985488019)) (node (lf 127005875314855) (lf 136903762043093) (lf 1753174) (lf 127005875314855)) (node (lf 3691405331) (lf 1117020816129196200) (lf 3691405331) (lf 3691405331))) (node (node (lf 96217938911367) (lf 1035941177416278150) (lf 3522847) (lf 96217938911367)) (node (lf 7969822186296669536392) (lf 132505178595473) (lf 3391869) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 190221686292506) (lf 126458870415456) (lf 15637881001)) (node (lf 1396146674501730326) (lf 16175177901) (lf 1396146674501730326) (lf 1396146674501730326)))) (node (node (node (lf 4764917767) (lf 136901614297269) (lf 132506722107568) (lf 4764917767)) (node (lf 12013756563) (lf 13893197963) (lf 3195205) (lf 12013756563)) (node (lf 12953313437) (lf 16443482325) (lf 117657945423896) (lf 12953313437)) (node (lf 96768768688294) (lf 15101272273) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 5033287691) (lf 4362575901) (lf 1693419987324829752) (lf 5033287691)) (node (lf 47832446984211) (lf 5436465167) (lf 3391835) (lf 47832446984211)) (node (lf 864778000343957648) (lf 53332287348821) (lf 126454441230366) (lf 864778000343957648)) (node (lf 132503030849705) (lf 66528037642343) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 43432789811215) (lf 14228750536) (lf 3514795) (lf 43432789811215)) (node (lf 118208171532423) (lf 62128917192781) (lf 3359091) (lf 118208171532423)) (node (lf 127005875298439) (lf 136903762043081) (lf 2031736) (lf 127005875298439)) (node (lf 7852204085) (lf 15906660523) (lf 7852204085) (lf 7852204085))) (node (node (lf 6420178585566483398790) (lf 5436416009) (lf 3309861) (lf 6420178585566483398790)) (node (lf 2080595987) (lf 132505178546321) (lf 3539325) (lf 2080595987)) (node (lf 11745452171) (lf 794717) (lf 136354877866086) (lf 11745452171)) (node (lf 101167352135846) (lf 925743) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 13355786375) (lf 101717107875993) (lf 203417436569650) (lf 13355786375)) (node (lf 117108257235091) (lf 7315497035) (lf 3211591) (lf 117108257235091)) (node (lf 15100797081) (lf 1540279456911474710) (lf 136349643374616) (lf 15100797081)) (node (lf 1450033) (lf 1892455) (lf 1450033) (lf 1450033))) (node (node (lf 13624270987) (lf 175926223011896) (lf 136904768684216) (lf 13624270987)) (node (lf 87421443301523) (lf 114912858300615) (lf 3375457) (lf 87421443301523)) (node (lf 160532187676712) (lf 66526426882121) (lf 105564793733166) (lf 160532187676712)) (node (lf 132504104607917) (lf 136905372803303) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 113809185431691) (lf 118211393167559) (lf 3375385) (lf 113809185431691)) (node (lf 7895918115861830975622) (lf 123709085573325) (lf 3408249) (lf 7895918115861830975622)) (node (lf 3288670217) (lf 136903762026649) (lf 117661569302606) (lf 3288670217)) (node (lf 12148170901) (lf 1859787) (lf 12148170901) (lf 12148170901))) (node (node (lf 11879456911) (lf 14027399367) (lf 3424567) (lf 11879456911)) (node (lf 85772310036618) (lf 712787) (lf 86871082516496) (lf 85772310036618)) (node (lf 11879686315) (lf 123709890928797) (lf 11879686315) (lf 11879686315)) (node (lf 1515577) (lf 1974385) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1204359) (lf 66524816023607) (lf 7583965233) (lf 1204359)) (node (lf 1812111379) (lf 14027399305) (lf 3408193) (lf 1812111379)) (node (lf 17044242358287) (lf 6241820693) (lf 123154966773776) (lf 17044242358287)) (node (lf 15906250925) (lf 121510263619740) (lf 15906250925) (lf 15906250925))) (node (node (lf 13355901063) (lf 136902151184553) (lf 958549) (lf 13355901063)) (node (lf 954862087250813074) (lf 14832771277) (lf 3359063) (lf 954862087250813074)) (node (lf 15100780697) (lf 119311441649815) (lf 131951865233436) (lf 15100780697)) (node (lf 35737416572945) (lf 128108608413863) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 112709673787531) (lf 12953526449) (lf 3162371) (lf 112709673787531)) (node (lf 100615582834823) (lf 114363102478478) (lf 3539297) (lf 100615582834823)) (node (lf 1368103) (lf 66526963769369) (lf 131953610063926) (lf 1368103)) (node (lf 8855234388183685070992) (lf 136905372803273) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 96217938911371) (lf 127007486173319) (lf 3408159) (lf 96217938911371)) (node (lf 14563877015) (lf 114912858284177) (lf 3187075) (lf 14563877015)) (node (lf 15637749927) (lf 9150593986187708924056) (lf 126458199326806) (lf 15637749927)) (node (lf 16443220149) (lf 1941613) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 2617319431) (lf 66524816023577) (lf 132506990739632) (lf 2617319431)) (node (lf 10403111059) (lf 1663051) (lf 3522881) (lf 10403111059)) (node (lf 10671546511) (lf 16443416787) (lf 86871619387416) (lf 10671546511)) (node (lf 97318524510375) (lf 193520556802128) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 900812294115631238) (lf 1548349) (lf 1693419988130267224) (lf 900812294115631238)) (node (lf 47830836387863) (lf 1695823) (lf 3539287) (lf 47830836387863)) (node (lf 12953264273) (lf 118761685827734) (lf 113260301500446) (lf 12953264273)) (node (lf 97318524526737) (lf 127558852591782) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 17043571204107) (lf 1679561) (lf 3326211) (lf 17043571204107)) (node (lf 118208171532435) (lf 53331750412365) (lf 3342701) (lf 118208171532435)) (node (lf 100617059360903) (lf 119311441764505) (lf 1835104) (lf 100617059360903)) (node (lf 100617462112403) (lf 1117024664621220008) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 113810124955783) (lf 1035945575462789254) (lf 3178789) (lf 113810124955783)) (node (lf 1269787) (lf 132506252353741) (lf 3416479) (lf 1269787)) (node (lf 15637749897) (lf 190221686226970) (lf 131956428636256) (lf 15637749897)) (node (lf 101717107859607) (lf 131957301805228) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 4765048839) (lf 106115288719529) (lf 1085497268139327664) (lf 4765048839)) (node (lf 14161240211) (lf 113263389532298) (lf 3260741) (lf 14161240211)) (node (lf 15100797085) (lf 16443416725) (lf 123155503644696) (lf 15100797085)) (node (lf 96768768688270) (lf 123709823844560) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 5033385995) (lf 106115557138589) (lf 136905574121688) (lf 5033385995)) (node (lf 30238650327047) (lf 5302214727) (lf 3440987) (lf 30238650327047)) (node (lf 1008893188419813520) (lf 53332287348809) (lf 131951999451166) (lf 1008893188419813520)) (node (lf 106114751783057) (lf 66527500755017) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 1630279) (lf 3547567) (lf 43433863553039)) (node (lf 118209782210711) (lf 53331750395921) (lf 3506547) (lf 118209782210711)) (node (lf 819750800968704134) (lf 119311441666201) (lf 113262583201856) (lf 819750800968704134)) (node (lf 4094074901) (lf 1941707) (lf 4094074901) (lf 4094074901))) (node (node (lf 7600770206283894702214) (lf 7047159881) (lf 3326245) (lf 7600770206283894702214)) (node (lf 2080595979) (lf 8265082710607389065360) (lf 3383707) (lf 2080595979)) (node (lf 4094042157) (lf 6510321693) (lf 136355548954736) (lf 4094042157)) (node (lf 101167352135830) (lf 843855) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 10134610055) (lf 136901614297257) (lf 203416228479026) (lf 10134610055)) (node (lf 99516339626131) (lf 6241787981) (lf 3342663) (lf 99516339626131)) (node (lf 12953313425) (lf 1540279456911376406) (lf 1277980) (lf 12953313425)) (node (lf 35737416622097) (lf 7047274595) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 11476885643) (lf 175926223011888) (lf 208914994790492) (lf 11476885643)) (node (lf 100615582834835) (lf 114912858300559) (lf 3408225) (lf 100615582834835)) (node (lf 1417385) (lf 48934106505241) (lf 126455514972206) (lf 1417385)) (node (lf 132503030833297) (lf 132506789404873) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 113809185431687) (lf 127007486189767) (lf 3490073) (lf 113809185431687)) (node (lf 1253401) (lf 132505178595533) (lf 3424633) (lf 1253401)) (node (lf 7046832169) (lf 136904298930377) (lf 123159127523406) (lf 7046832169)) (node (lf 16443154611) (lf 1859755) (lf 16443154611) (lf 16443154611))) (node (node (lf 14026940559) (lf 14564270279) (lf 3506487) (lf 14026940559)) (node (lf 10478164998020038606860) (lf 118211795902611) (lf 95667175669776) (lf 10478164998020038606860)) (node (lf 12684992683) (lf 123709890863261) (lf 12684992683) (lf 12684992683)) (node (lf 35737953558581) (lf 7584194665) (lf 35737953558581) (lf 35737953558581))))) (node (node (node (node (lf 1204363) (lf 66524279136297) (lf 132507057660081) (lf 1204363)) (node (lf 3422724115) (lf 15638143177) (lf 3440961) (lf 3422724115)) (node (lf 157232243359766) (lf 7852433429) (lf 126453501706256) (lf 157232243359766)) (node (lf 15906349229) (lf 1843297) (lf 15906349229) (lf 15906349229))) (node (node (lf 13356032135) (lf 136901614182553) (lf 136905641074869) (lf 13356032135)) (node (lf 1237015) (lf 15906513101) (lf 3408215) (lf 1237015)) (node (lf 12953297041) (lf 118211661586583) (lf 136349911810076) (lf 12953297041)) (node (lf 62126769446953) (lf 127008828350631) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 918828891648401546) (lf 106115490054320) (lf 3187075) (lf 918828891648401546)) (node (lf 118207768879239) (lf 114363102445710) (lf 3211625) (lf 118207768879239)) (node (lf 100617059377319) (lf 103972048106303450790821912) (lf 1572928) (lf 100617059377319)) (node (lf 1466419) (lf 136905372803241) (lf 1466419) (lf 1466419))) (node (node (lf 113810124955787) (lf 127008023044231) (lf 3440927) (lf 113810124955787)) (node (lf 12416393353) (lf 132506252353743) (lf 3219847) (lf 12416393353)) (node (lf 12416589993) (lf 190221686292554) (lf 131955757547606) (lf 12416589993)) (node (lf 1499191) (lf 1639371844329504812) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1543626759) (lf 106115288719541) (lf 1085497268139327664) (lf 1543626759)) (node (lf 12013723795) (lf 1486230763086635018) (lf 3547567) (lf 12013723795)) (node (lf 87421510402190) (lf 14832836821) (lf 1245208) (lf 87421510402190)) (node (lf 97318524510351) (lf 193520556769360) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 900812294652502150) (lf 4362575925) (lf 1693419988130267192) (lf 900812294652502150)) (node (lf 47832447000599) (lf 5436465227) (lf 3211609) (lf 47832447000599)) (node (lf 15101075609) (lf 118211594469526) (lf 117658348077086) (lf 15101075609)) (node (lf 132503030849709) (lf 127008761233574) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 17043571204103) (lf 1745097) (lf 3350935) (lf 17043571204103)) (node (lf 118209782145171) (lf 62128917192783) (lf 3285391) (lf 118209782145171)) (node (lf 127005875364007) (lf 123709622509769) (lf 1884262) (lf 127005875364007)) (node (lf 12081062034) (lf 1941731) (lf 12081062034) (lf 12081062034))) (node (node (lf 113811198697607) (lf 5973352521) (lf 3195173) (lf 113811198697607)) (node (lf 2080612379) (lf 132505178579089) (lf 3441021) (lf 2080612379)) (node (lf 11745468587) (lf 1810525) (lf 136354475212896) (lf 11745468587)) (node (lf 100617327796375) (lf 925799) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 9597689991) (lf 106115288719513) (lf 7852417075) (lf 9597689991)) (node (lf 14161436819) (lf 1679437) (lf 3293509) (lf 14161436819)) (node (lf 10671562897) (lf 9003002018649834406036) (lf 126454038577176) (lf 10671562897)) (node (lf 96768768655502) (lf 1859683) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 10403045515) (lf 106115557073053) (lf 136905574121656) (lf 10403045515)) (node (lf 47832447049751) (lf 5302214671) (lf 3539291) (lf 47832447049751)) (node (lf 1008911880251703440) (lf 66526963769431) (lf 136350046027806) (lf 1008911880251703440)) (node (lf 132504104607919) (lf 66527500754985) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 43433863667727) (lf 56630687883271) (lf 3178773) (lf 43433863667727)) (node (lf 118209782145159) (lf 53331750363153) (lf 3252619) (lf 118209782145159)) (node (lf 1035923583082487942) (lf 136903762043033) (lf 123158187999296) (lf 1035923583082487942)) (node (lf 12416622771) (lf 1941675) (lf 12416622771) (lf 12416622771))) (node (node (lf 9731956873) (lf 7047028745) (lf 3211569) (lf 9731956873)) (node (lf 87421711769747) (lf 8855446076609772716176) (lf 83572547584016) (lf 87421711769747)) (node (lf 7315365933) (lf 761885) (lf 7315365933) (lf 7315365933)) (node (lf 101167352037526) (lf 843823) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 11208351879) (lf 136901614297241) (lf 2007157) (lf 11208351879)) (node (lf 117108525670547) (lf 7315529805) (lf 3457353) (lf 117108525670547)) (node (lf 15100797073) (lf 1540278906820018198) (lf 113260167282716) (lf 15100797073)) (node (lf 62126769446959) (lf 7047274567) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13624369291) (lf 175926222979120) (lf 208914994790460) (lf 13624369291)) (node (lf 118207768879251) (lf 114912858267791) (lf 3440993) (lf 118207768879251)) (node (lf 1482921) (lf 66526426882073) (lf 131953073193006) (lf 1482921)) (node (lf 132504104607913) (lf 132506789404841) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 96217938927759) (lf 127008023060679) (lf 3522841) (lf 96217938927759)) (node (lf 10330573028832560988180) (lf 114912858316945) (lf 3449251) (lf 10330573028832560988180)) (node (lf 11879653543) (lf 136904298930329) (lf 131955220676686) (lf 11879653543)) (node (lf 12685090997) (lf 15235375275) (lf 12685090997) (lf 12685090997))) (node (node (lf 14026940557) (lf 15638012103) (lf 3522871) (lf 14026940557)) (node (lf 14832345243) (lf 14228807826) (lf 1179664) (lf 14832345243)) (node (lf 15906218155) (lf 123160135106764) (lf 15906218155) (lf 15906218155)) (node (lf 66524279136309) (lf 7584194641) (lf 66524279136309) (lf 66524279136309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6860d081a90a75 0x68427e819f0a01 0x13f614082528343 0x14062b883f30a79) (w 0x14041f783f70a7d 0x118e27a84628a03 0xd1428b453b8906 0x15b41a285188a7b)) (q (w 0xb7c162456d8aea 0x1154246457180c6 0x15cc29e856a891b 0x8fc229848a8a7b) (w 0x137c26e457788d2 0x10bc2bdc4870af3 0xa041b2457d847e 0xd561aa82528aff))) (q (q (w 0x13742c0c4df097d 0xece1d9842c89bb 0x42c2c1c4630975 0xe3a2c3c38f0b0b) (w 0x12e423945898b06 0x162e125813b092e 0xb1a2c6c1650799 0xa8427e458f803a)) (q (w 0x94a2c9c2c70b23 0x11aa16fc2df05ca 0xdd429242e588aa 0x11ae12a82c888ab) (w 0xb22292c0c70659 0x35408745938b26 0x9fc1d283ca8b2b 0x104c153840c8b2f)))) (q (q (q (w 0x6600c802e8b33 0xbe13d82810659 0x9ec13582dd04a5 0x1676055810a8b37) (w 0x10322cfc4670215 0x13b425e45a18776 0x130c26045a389d6 0x11ea2d2c48b0983)) (q (w 0x160c1c6445188a2 0x13ac27684848b4f 0x12c22d5c23d0b53 0x16b625d84b189ea) (w 0x22274c4b109d1 0xb0207cc0f701f2 0xd341aa45af84c2 0x16c616d825286ab))) (q (q (w 0x10c223cc4f508f1 0x11e424145b38af6 0x137c25445b583d6 0xc742dcc4670b6f) (w 0x129627a84a48b77 0x114423345bd89b2 0x16fe0a781f888a3 0x13aa2e0c4a50975)) (q (w 0x114c23445c389da 0x155c102856e88a7 0x1c40ca44698a86 0x1716248824a8a87) (w 0x171e29a83f10a59 0x113e09d844f08e9 0x91a23ac071021d 0x13b425945c9836e))))) (q (q (q (q (w 0xeb22e6c4a70b97 0x167a2e7c149077e 0x1ca23dc47b09be 0x137e16382c10076) (w 0x6622cfc5bb0215 0xfd429645bb829e 0x8cc28e45d18a66 0x15561fc85548ba7)) (q (w 0x171a2bbc5770215 0x15922e3c5d10776 0xcaa2adc55b07ea 0x175e1a685d585fa) (w 0x104420682830795 0x176e0ee81ce8bb3 0x17760a381b1032d 0x177e14082870825))) (q (q (w 0xb2414082a105ed 0xa9c1f645e1858e 0x93c12882f687db 0x17960ce823e8bc7) (w 0x8ea269c4f509a5 0xe4227ac4410b52 0x170c26d439189ba 0x17a6146846a8bcf)) (q (w 0x11b42f5c4e50889 0x10c2236c13b0002 0xd1421844238846 0x17be21085368bdb) (w 0x111622384450001 0xb1a223c27b04d9 0x111c16245f1804a 0x8e412344478592)))) (q (q (q (w 0x4f409f85f3837e 0x17de10185408beb 0x17b22fcc2e304a5 0xd141c885ed8412) (w 0x17ee1bc843c8723 0x6522fec4dd0865 0x6522ffc17d0302 0x854123460182be)) (q (w 0x18161de840a8c07 0xe52250c4e50941 0x67428444e585ce 0x67e0c5819f0a7e) (w 0x94a29fc1c703e9 0xcbc195825b0692 0xd3c12d832c8c0f 0xe5415d832c8c13))) (q (q (w 0x181c12983090616 0x5840fa42bb8c12 0x984164460982ae 0x183601b82c48c17) (w 0x183e0118027065d 0xb12308c30f04a5 0x96c160461380e2 0x10440b483ca8c2b)) (q (w 0xd3c12941698816 0x98c19746178692 0x186e1ae82528c33 0x10a230ec13d0455) (w 0x187e21a843b03c2 0x1084310c33f0861 0x10e40b583c88c47 0x5cc0cc4625886a)))))) (q (q (q (q (q (w 0x16c617085b08c4f 0xb02314c0710591 0x18240fc462b85ce 0x42f584908c13) (w 0xbc412944918496 0xe04128838285e3 0xe0e1aa85248703 0x41c292c5830715)) (q (w 0x18b605681068bd7 0x7d21d3c3a70731 0x13b4232462f839a 0xa0c13d83ac8c63) (w 0x11ee23d81e884f7 0xc5a2d9c5b30475 0x103218bc327064a 0xeec2094633837e))) (q (q (w 0xc742e0838e8c6b 0x12ce31884b28c6f 0xbc230dc3590c35 0x98419742f185da) (w 0x180630081988c63 0x18e6163801f09bd 0xe2a306c03f0c19 0x18f61b5863b8b5a)) (q (w 0xa3c22684810945 0x11440f444a38002 0x16041c54451820e 0x16e408544a98952) (w 0xefc1d545818636 0x12f41c5463f8296 0x3aa275c4eb09da 0x126412540a38146)))) (q (q (q (w 0x16a62d484428933 0x11fa255c4c30955 0x94195447f891e 0x8416046418652) (w 0x941644643858a 0x190413583288c8b 0xb04321826c8c83 0xe342c181088c87)) (q (w 0x19261a883948c8f 0x7cc0fa802302ad 0x193616c838c8c97 0x41a327c5ad0719) (w 0x16dc18d4651816e 0x195604881f48ca7 0xd9a32bc14b0755 0x16341d7463b8c76))) (q (q (w 0xeec21a458d8752 0x19661488642886b 0x92a32dc1650791 0xd443204497892e) (w 0x197e1d8840c8cbb 0x102a330c2610651 0x86421c46638776 0x660b180188ccb)) (q (w 0x189a0b1c0bf0bad 0x112c00045d780ca 0x113622680008897 0x4ea000c4490001) (w 0x11c409d444988de 0x4ee239813a88df 0x92a238c4930495 0x127c13c424b892a))))) (q (q (q (q (w 0x1186276846084f3 0x117213cc4d104f1 0x123c22f445d8986 0x6273800088bf) (w 0x11c2224c4e70891 0x135c237447189ce 0x92e267824a88df 0x125a225c4b90895)) (q (w 0x120422644738972 0x12060b28596889b 0xed61da83b70b15 0x113a247c4b30211) (w 0x16a411e44938462 0x8fc2bd8432892b 0x127e00280fa892f 0x104c1f2819b0929))) (q (q (w 0x194a24ac3bb0816 0x7ca25cc467067e 0x12cc1b5415f82be 0x8cc2d584408967) (w 0x12e2261c42106ee 0x2bc18d44b9815a 0xf9c23984ca899f 0x131c1dc447382ee)) (q (w 0xe8420c44d18892 0xec00443a18632 0x139e1bb836a89af 0x10fa276c29b0945) (w 0x86421d457b8b86 0x139e07784e68b17 0xe222cbc021065d 0x16dc25e83190562)))) (q (q (q (w 0xc6225ac4b50b96 0xabc15a83890b82 0xad617d84b506ce 0xbfa061c0c30655) (w 0xcb419484b58122 0x132626483e68b53 0xeaa275c4eb0881 0xe2a2d5c3af04fe)) (q (w 0x99c196462786f2 0x199e2d381068ca7 0x1062334c09303e9 0x97c2d4466b872e) (w 0x107c21b425f849e 0x170c11d844103f6 0xe3426284bd091a 0x12561dd84950596))) (q (q (w 0x110a336c219048d 0x9c0aa466f8b46 0x73a338c3ab0752 0x19ce0fc81f703ae) (w 0x164233ac0d102a6 0xd2c12945918612 0x35c329467786a6 0xd841ad82528ca7)) (q (w 0x10d4189861e86c3 0xa9427e46798776 0xf1430f44fd861e 0xfa4205467b849e) (w 0x19fe1f581428cfb 0x10a20e1c17b0385 0x19f2340c3c9027e 0x193c1b3467d85e2))))))) (q (q (q (q (q (q (w 0x1a0e10f84388c9f 0x190a342c3e904a5 0x962343c2c104fa 0x1134251849d0492) (w 0xdac00980350112 0x4e18d831906ce 0x10e201ac0cd0ba9 0x112423b4089884e)) (q (w 0x163c19640cd8356 0x16c16441ab84c6 0x113618682528493 0x11de02e805b0011) (w 0xa3a24ec28d0c9d 0x55a147c5c50942 0x133a250c3c70776 0x12c23544cf8672))) (q (q (w 0x6ac26b82c688d7 0x3aa26bc2610b5e 0x6e13680250036 0x98426b80910659) (w 0xff421e44d78cc2 0x4a2c7c421085a 0x15e42c7401385f6 0xe2425e84bf0b86)) (q (w 0x93c12d85a88713 0x10cc201823e8b1f 0x106e29f841a8807 0xe2a29fc4210881) (w 0x179c21644dd89ba 0xe241ff8401087a 0x2dc08543898842 0x193e14982c48bcf)))) (q (q (q (w 0xeec2d782a30815 0xa44160468985ba 0x17e616e85f88d17 0x196230ac2e30c29) (w 0x12c40094659849a 0x4e1c584bb094a 0x9960a982650759 0xbfa346c30905fd)) (q (w 0xa1c2c6468f8696 0x12ac26a458d8752 0xf0c113843a8957 0x135617d831a844f) (w 0x16ca18cc2fb0631 0xbec2c045b38842 0x173418f4581815a 0xc4c12945cd86ce))) (q (q (w 0x11ee055847a8d23 0xaa612982a90815 0x10ea349c3bb0751 0x19bc1c54695844a) (w 0x1a5e18884288cdf 0x79421b4699886e 0x1a761bc84ea8d37 0x1a7e01180910011)) (q (w 0x1102350c2630659 0x74e117823b03a6 0x1a8e07980f50895 0xda61c685ad06d1) (w 0xe541be837b04a5 0xdf6148857086f7 0xad22b8c3730025 0x6e40ca42b586e6))))) (q (q (q (q (w 0x1a9620381948b5b 0xb22353c1af0329 0x5640cc46a980d2 0x1ab60b986ab8c02) (w 0x167a357c0270331 0x19f430d459f815a 0x6e40cb46b186b2 0x1ad61eb84108d67)) (q (w 0x56235bc071058d 0x3bc08446b982ca 0x98c02e82c68d77 0x187c340862480bb) (w 0x1af617182c08d03 0xca6194869f0659 0xbd235fc4090329 0x16d411f46c18542))) (q (q (w 0x1b0e346832c8b6b 0x22362c2630c32 0x164419646c7811e 0x18643148591858e) (w 0x9f413546c984c6 0x7da365c32f0656 0x34c36446cd829e 0x6dc09c46c980e2)) (q (w 0x16d610185b48d9f 0xea41d7816502a9 0x1864184832c82ab 0x9841d743a984c6) (w 0x1b4613081548c33 0x4fc0b081cf03e9 0xf8a369c67302ae 0x164431846d58732)))) (q (q (q (w 0x164a2c8c2610c16 0xeb2190c3090642 0x9fc19646d784c2 0x7c33946d9850e) (w 0x841d746db8da6 0xd9419546dd803e 0x34406580088dbf 0x1b1a371c10f0dc3)) (q (w 0x1b960fb81f301a2 0x1a12373c2e304d9 0x9fc13646e98bbe 0x1bae13e826c84ff) (w 0x13ea376c3c50815 0x140a02ac05500ae 0x15602a852d00a2 0xe1218dc0b70635))) (q (q (w 0x18f207fc39501fe 0x3a4061452d85f6 0x137626e84308187 0x43a377c5ab04d1) (w 0xb642af46f180d6 0xfac2ec46f385a2 0x1b6636c83ca8deb 0x147237bc2f10825)) (q (w 0xe4237cc54d06ea 0xe461bc82d10842 0xaaa37dc14d03f1 0x12a426a42ab8702) (w 0x93412783848703 0x740118196849b 0x6cc0d78142870b 0x10e4143865a8953)))))) (q (q (q (q (q (w 0x196c21d46fd886e 0x1bf42148311049e 0x1bfe12882f48cb7 0x129a178c2f10729) (w 0x1413544a78b86 0xeaa380c2ff0b52 0x18c16247038786 0x8640f9470585d2)) (q (w 0x173617d85cc8e0f 0x1c262a9833f0a1d 0x1452194c0270651 0x15ba28ac337067e) (w 0x145628a851b0672 0x144e2b183450a25 0x146e0ee8097039d 0x158e14186bf0791))) (q (q (w 0x144e28a85130ad1 0x2228ac1dd03e5 0xe40c94569819e 0x1c2e04781ce8d7f) (w 0x65a386c1f703e6 0xc4437446bf8d7e 0x1072374c43b086e 0x107617d84d50956)) (q (w 0x12ae13f8563058d 0x1a9a171c2e30dd9 0x35c37d46ed82de 0x19d600286748df7) (w 0x163a37ac13d0de9 0x1804255458f86a6 0x165e00e85968957 0x13d2300c14d0ce5)))) (q (q (q (w 0xc24f470f8466 0x9c1d286b8893f 0x1c4e10782468e23 0xbc238ac61b0cc9) (w 0x36c0fa42f1849a 0x1c66065862e8e2f 0x1b9e30986e70c51 0x55a38dc1d903e9)) (q (w 0x1c7638681cf000a 0x9ac196471f83b2 0x1c8600e81f684d7 0xf32391c14f0df9) (w 0xb1a1d5c3ab0b56 0xeec21b43cd80c6 0x1b940a680088b57 0x1c9603480088dcb))) (q (q (w 0x7340f9472780de 0x10dc0ee81f48e53 0x1bbe37783ae8e57 0x111a334c0cb0cd1) (w 0x11d2396c0030526 0x19a637286e10cd2 0x64a372c5e306c5 0x13a4220472f82de)) (q (w 0xd2c33244e989ce 0xbac17381348e63 0x20e03180828e67 0x7d2301c1bf0c05) (w 0x53c1d547358192 0x1ce618684288e6f 0x36a39dc027058d 0x9f4308473d864a))))) (q (q (q (q (w 0x1352308c32b065e 0x1bec2b4473f867e 0x1bee00f87208ad3 0xa0614182810875) (w 0xa0e1a8835f01b5 0x7d2390c0c90a19 0x53c0f94741819e 0xe402082c48e87)) (q (w 0x10634c858a8073 0x1a5c21d4745878e 0x8941e18697886e 0xca600183288e8f) (w 0x152a3a4c0ef0a39 0x1d2e2878529015a 0x7aa3a6c2eb0825 0x80c11d474f816e))) (q (q (w 0xee613a83b88ea3 0x1d4e0ce80510aed 0x1e614280790059 0x67e0cf81a10ab1) (w 0x686119837709d1 0xf9a274c1410c39 0x8bc24944cb8996 0x54c06281f68927)) (q (w 0x81c0ff844e8c3b 0x81e0b9819483ff 0x652227c3730719 0x15ec242475580d2) (w 0xd7e1af84388af7 0x1322381c1490e05 0x12c0cb446f88de 0x1d5e16c844e8993)))) (q (q (q (w 0x17223acc0b50889 0x104a3adc1d903ae 0x1ae2142c289050a 0xfbc2b2475d803e) (w 0x1d861b8838c8ebf 0x1d3237bc3c50ded 0x2c43ac474d8382 0x1d8e17384128eb3)) (q (w 0xd1a3b2c3f30acd 0x1b1a1a3c471095e 0x1b340f986bf070a 0x77432d4385829e) (w 0x2f400444718dfa 0x5ae0b58656895f 0xbce1de82f30825 0xef60ec81df03e5))) (q (q (w 0x103232bc1470e19 0x65c29c46e98dd2 0x8040d2823e8dfb 0x61c0c085a08ecf) (w 0x1da603781988303 0x1422144c2890059 0x1bce3798503059e 0x13e419b80ef0a59)) (q (w 0x3bc2f544f98a16 0x14b61f9853481df 0xe021e1c3c30759 0xfdc009438186e6) (w 0x9622f5c3f906e6 0x95418c42598936 0x3be1ba80ee8937 0x157e1fc83f30abd)))))))) (q (q (q (q (q (q (q (w 0x10ea3b5c14b0e19 0xa7c239476d8776 0x62214fc43d0882 0x5943864473845a) (w 0x1dc61f486628edf 0x1dc224dc3310935 0x10ec1ad83610bf2 0x10321adc21f0776)) (q (w 0x5ec0a14771830e 0xdd42d386ba8ee7 0x4fc0a081c486eb 0x152402b85288eeb) (w 0x1aee35d851c8eef 0x144628883450ac1 0x13da3bcc3450aa5 0x1444168850b068a))) (q (q (w 0x13fa27bc38b071a 0x1aea285c10b00a2 0x143a3bbc5290eee 0xde4293477b8ef2) (w 0x1df61bc851e8a4f 0x13da3bfc3730715 0xb3c2b644f786e6 0xe1c1c5838d0a22)) (q (w 0x1e0619c85168adb 0xd8a3c1c3bd0e19 0x1bcc2c34785884e 0xfe42a4458780aa) (w 0xab419c85708de7 0x1b2a3c3c3f70de6 0x1e260fb832f004e 0x1e2e08580570a91)))) (q (q (q (w 0x199421b83530791 0xb943c5478d8432 0x60c080478f898a 0x15b23c8c237048e) (w 0x1e3e1c386f90f1e 0x1e3c093877b0b0d 0x118c25d877e8b0f 0x1542c284f68f1f)) (q (w 0x16161d2832e89ef 0x1dc60dd8771048d 0x1e4e06780d70011 0x4d43cac2350e25) (w 0x162a0e2c141038a 0x1e5e1dd86890cee 0x50c05282a50f21 0x71417b85e3026a))) (q (q (w 0x16bc305805b006e 0x163c3cb80090526 0xe1c2a587410de6 0x62c325878701ba) (w 0xde38380230432 0x11404081270555 0x19dc1ed83cf038a 0x8641d785ab0012)) (q (w 0x1e3c08540458cca 0x70420484df00aa 0x35c19280450f1a 0x29c1c3818b0a96) (w 0x19941988219086e 0x73c0ec81dd0cda 0x37401b808f03de 0x1dec1c540378f0e))))) (q (q (q (q (w 0x1be408584630976 0x13dc2a4812700ae 0x1622022c0dd070e 0x12c165810b0ef6) (w 0xa4c02bc60b0b5e 0x62c32580450012 0xdc2a580d7019e 0x29606e8787014e)) (q (w 0x15e30c83db00ad 0xa96053878f0a15 0x17641e583d50c29 0x1de415281c10e9a) (w 0x29c06e804500ae 0x3741fc8510854b 0x161c02b85008557 0x152c05281ed054a))) (q (q (w 0x29c3c380dd0316 0x1a140b440a5806e 0xb2c26f825b062e 0x7b61c5838f06de) (w 0x7b4152c3f70a79 0x142c02b84630976 0xe1c0c581c1008a 0x1152022c0a701ba)) (q (w 0xaac3be838f059e 0x1e2c23184bb0ada 0xa4c004405781ba 0x49c02b82c503db) (w 0x1140e2808100f6 0xe1c0c5854b01ae 0xdc053878701ba 0xef438981db03ba)))) (q (q (q (w 0x29404781cf03de 0x1c7c1dd8040806f 0x1e22022c21903b2 0x9c2a586390d1e) (w 0x19942d586d30812 0x50c0ee81cd0e56 0x11433681bb0382 0x8640fa81f70316)) (q (w 0xd2c17f832e808b 0x1cac33283a50a96 0x7d40fb81dd039a 0xcbc2a540578432) (w 0x1040e783a5012e 0x7dc022847100ae 0x102022c21903ea 0x1b0a02bc2190e56))) (q (q (w 0x152c03dc63104c2 0x18c2040c1f5039a 0x2040e7854b012e 0xea42fc408183ea) (w 0x55c01386390a96 0x1e1c0c586f30102 0xcba040c03703ee 0x152c3b880970902)) (q (w 0x91c0ec8143039e 0x1e1c02280810382 0x20601b81f503ee 0x49c26282e50eed) (w 0x18c416582f5071e 0x6ec1f585d90822 0xcc41b282510286 0x25c197832b04fa)))))) (q (q (q (q (q (w 0x152c1c3867303f2 0xdc0228081041e 0x17e2052c78701ba 0x98431c832d0612) (w 0xea417f41c58c62 0x7140ab80050c1e 0x6220edc18b0de6 0x10c0b883eb0482)) (q (w 0xcba021c1c10286 0xbbc240825305fa 0x50c1f58411081a 0x54c17980430012) (w 0x1762021c1c1041e 0x70402181538cfe 0x1142a580a503b6 0x2041078787006e))) (q (q (w 0x152c318855e8087 0x19cc0fc80970a02 0x10c3c380370316 0x296021855e8103) (w 0xc241ed857f0b5d 0x18c4130832d0b1a 0x1141c38765014a 0x10c06e8787006e)) (q (w 0x2963af8566808b 0x9c05286c30c1d 0x2040228157000a 0x10c3c380370316) (w 0xde1498248804f 0x19cc36d873b0da5 0x11609f876a8087 0x170c040c421087d)))) (q (q (q (w 0xf941c78553097a 0x10420986330596 0x8b409f870d02ca 0x9c10a81bf048e) (w 0x8540c580450a02 0x162c1524041804e 0x11409f870d02ca 0x9c0208331042a)) (q (w 0x112013c0dd070e 0x4fc3a24041842a 0x98419640dd842a 0xcbc13e836482cb) (w 0x1cc417f41718656 0x14ca0c4c0970a36 0x9c29441bf87ee 0x15c072850e804f))) (q (q (w 0x14620edc3bb0b16 0x1542124c02707e6 0x9c0ed82a587e6 0x15602a86ba83b7) (w 0x152c27c80510d75 0x29c0fb8055038a 0xe2c26282e50a16 0xe1c0c581230df2)) (q (w 0x4b4013850f03b6 0x15615280270a1e 0x162a0edc0bd0c5d 0x7142a442ab8776) (w 0xcdc2a580c903ee 0x143c09683f90aa6 0xcc415580270316 0x92612481c580aa))))) (q (q (q (q (w 0xb3e3ba81e50cd9 0xe942f186390abd 0x62c167870d0852 0xe1c19884390b16) (w 0x9240968055038a 0xb405181ce859f 0xcac12f809705fe 0x1d9406487350ca6)) (q (w 0x1141988553066e 0xb3c02a81c50492 0x1c3202ac249025a 0xfdc2a740a38cb6) (w 0x192a02ac055038b 0x15429442498e3a 0x15410b850e80ab 0xcdc34e4027804e))) (q (q (w 0x15629185650842 0x1b8a12fc113004d 0x3ee00186fb01f6 0x1a4a167c13d0be5) (w 0xa0413e8605079e 0x15c18880d506c6 0x9f615583bb0b56 0xa061fc80130a95)) (q (w 0x9f437c839b0a26 0xbfa13ec387004e 0x18c41968309012e 0x7d437982f384c2) (w 0x9c089827d01aa 0x624021878884fb 0x17ac2a542f781aa 0xcc420482f7062f)))) (q (q (q (w 0x176c1238665086e 0x924325871903b2 0x9f4013818b01ba 0xe1c289831681bb) (w 0x55c38c80fa85ef 0xbdc06a81f70492 0x62c06e81130bea 0x152a06ec27d004e)) (q (w 0x161207dc50f0672 0x7d40fb80570312 0xfe4009405781aa 0xe1c37c828082af) (w 0xe6c013805701f6 0x55c3b2405784be 0x7d4179855e82af 0x62606e802701aa))) (q (q (w 0x15c0c4851302ad 0x3741c3839b0df2 0x3740c5850104be 0x164202bc0270232) (w 0x17f42a940dd80ce 0x1dec1c386f9071a 0x104420682cb0762 0x83c0fd814307d6)) (q (w 0x91410a8219042e 0xa94013811300ae 0x15e1078152804f 0x67a03cc01700f1) (w 0x84c39541538316 0x62609f874682af 0x1bda0cfc1df0e35 0x93c37f4217849e))))))) (q (q (q (q (q (q (w 0x165c01086c284bf 0x4fc10a876e8043 0xfd42ae427d8db2 0xbce1fb856a8503) (w 0xbde01381210a99 0x135218bc0270a99 0x1d2c28584670b6e 0xf6c1d743a58a52)) (q (w 0xea6173862b0c72 0x4bc2a587090749 0xe9617b83170262 0x15441dd86b10555) (w 0xc5c1d283f3038a 0x10fe384854a874b 0x14e222ac3770a39 0x8541d2813f0cae))) (q (q (w 0xa06140856a89ef 0x13e62ba83ef0ae5 0x15441f883ef0ae1 0x152c19b854c8a33) (w 0x146628c80a48a37 0x153428c83370149 0xcdc20e40a589f2 0x71c2a9854b0a9a)) (q (w 0x91436681f3014e 0xeac1cb83dd0326 0xe9429c80a5029e 0x129426a40a589ee) (w 0xcfc21083b309b2 0x152c2a8854f0e96 0x48409785530a1e 0x23c06d41c7814a)))) (q (q (q (w 0x91436681f30df6 0x1cdc1ee85bb0326 0x4840e38539029e 0x13dc1d280a5025e) (w 0x71e0a78782814b 0x14e42e481b700ad 0x15e1d280a50c06 0x10441d782bf0ddd)) (q (w 0x50c0bf83dd0dba 0x6dc1078193032e 0x15c29c85c9029e 0x15e05283a50c06) (w 0x1540bfc3f50a91 0x65403880558502 0xafe1d2853907ae 0xcfe2b785270cdd))) (q (q (w 0x174215fc3e5057e 0xeae27982e50216 0xece0c383bd0471 0xac41fa859f0a2d) (w 0x13042a4838f0566 0x17442ad808109e2 0xf64223841d8a9a 0x107226cc3e5032a)) (q (w 0x4d41f284d900c6 0xcfc15f83b3029a 0x90c11685d907ca 0x17d428983a50a72) (w 0xafe05280570482 0x8d411b86570285 0xe9429c81c7057e 0x12ba11bc0570482))))) (q (q (q (q (w 0x65c35f81f10df6 0x6541ec844683e3 0x1a40ed8008857f 0x7c40a68055057e) (w 0x8e41f2822d067e 0x1560e385d9030e 0xeaa016c2850059 0x12c004844300d2)) (q (w 0x2f41eb81950df2 0x53401680eb014e 0x78c02a833103e2 0xf940c382390eb6) (w 0x46409185f50bb2 0x14e40e38237025a 0x15c11682410486 0x104a016c0a5074a))) (q (q (w 0x1d4315873304fe 0x65c35f83d90df6 0x177c17840558326 0x104c096c3cb049e) (w 0xfd428341e38e66 0x1c38b41f180a6 0x78c1eb819500ea 0x8e43ad8055029a)) (q (w 0x71c2fa85d9030e 0x14e40db80570482 0x4ac09781210262 0xb61d280a5005a) (w 0xb1202ac0690e59 0x154202bc6d5031e 0x195a052c54f07de 0xdcc1c4418f827e)))) (q (q (q (w 0x8de1f98538838f 0x1a4120c3f10a91 0x1b340f986fb0d8e 0xf742dd8193048a) (w 0x10411b814f0e6e 0xe12020c551014a 0x154211bc2150362 0x71429c42418482)) (q (w 0x9fe17b85388487 0xea2142c3170a71 0x4c41fc854904c2 0x90c016827f050a) (w 0xb3a13fc5390082 0x652142c13f042a 0xbc17a807107ae 0x47413e84130b32))) (q (q (w 0xbe0db80d50242 0x1cd409a80590011 0x1d6c107814d0e82 0xf5c0a18193032a) (w 0xa142ec802f07d6 0x104016827f036e 0xeac040855284fb 0x12c0fa822d014e)) (q (w 0x1d6c107871303c6 0x1bd41eb8143032a 0xf94017827d025e 0x9fc0db82850bb2) (w 0x63a016c02d0082 0x1e540a1402f842a 0xbc2ec802d07d6 0xb6020827f036e)))))) (q (q (q (q (q (w 0xe14107816f0285 0xb40a78193046e 0xb6020827f036e 0x154a017c15f0c95) (w 0x16410340418a36 0x57e1b984ea8103 0x78e0fc80970ce5 0xcc419b832b0a95)) (q (w 0x83e0468008840f 0x100a10ac0c90ef5 0x131425f848d0af2 0x10142008496846f) (w 0x165211bc237071e 0xc24135427d80ca 0x16b2135c2ff049e 0x9ac365427f80b2))) (q (q (w 0x5fe0bf854e84d7 0x1a941f142bf80aa 0x5cc1498069058a 0xb940f8810a859f) (w 0x1dfc2e884c50a92 0x14f41fa851083e3 0x9ac05380c903e2 0x9fc15f827d059e)) (q (w 0xe1c1cc824302e6 0x10b213ec007014a 0x12942bc8319073e 0xdcc1c584bb097e) (w 0x152c19b854f0842 0xe740fd841a857f 0x134c2bc842d0862 0x10841c584bb097e)))) (q (q (q (w 0x33c178c54f06e6 0xbd615f827d0012 0x50c0d783eb081d 0x12043bd859b0422) (w 0x25c0f18741028e 0xcc4103832d05fa 0xafc00480cf05ea 0x9f6052824304fa)) (q (w 0xbd60d981470325 0x195217bc3f70a71 0x17e41604097812e 0x85610a826a85fb) (w 0x9ac05380d503e1 0xafc121827f059e 0xe64052803d000e 0xb3c10a41f184fa))) (q (q (w 0x7c419b854b0486 0x7c60528399000e 0x7c4004808d05e1 0x254004408d84fa) (w 0x7c4046820f040e 0x14362408d84fa 0x86002802083e3 0x112103c0670c9d)) (q (w 0xa4430b404582d6 0x5a41f4861682d7 0x13941a7816b0b5e 0x8cc21084f482d3) (w 0x1b6036810e841f 0x36210ac3f10aa1 0x5241e142338246 0x99c0a883ae8293))))) (q (q (q (q (w 0xc2c187864084cf 0x9f605585b484d7 0x1c0213fc3c70815 0x191a135c64104d6) (w 0xe32157c2b7055e 0xb9425d81090566 0xabc1b684b70962 0xade2b481f8855f)) (q (w 0x89434c83c70d29 0xc7a15fc13f078e 0x1c7c32542cf8b72 0x7e00f815885e3) (w 0x88611282210285 0x8960c9875d0329 0x42a18bc749020d 0x160c2ce431980a6))) (q (q (w 0x8600e80208657 0x10d43b681e10e71 0xcfe2d2838e866f 0xd3e10985150871) (w 0x17521cec05b058d 0x35c35040cf819e 0x10e41e2844c873f 0xb343b043a58876)) (q (w 0x84c28a85aa859b 0xc1404284908753 0x198c0c28634860b 0xcfe19f85e48757) (w 0x41a1d9c3eb0b41 0x21605480df010a 0x1c92054c58b0059 0x16f431043c38ed2)))) (q (q (q (w 0x10d21e5c73f0842 0x50a1ebc3bb0d62 0x198c32c43d98dda 0xfc617185f904a6) (w 0x19ca200c2fb06d5 0x1d2201c00501a2 0x51e2ee81470d7e 0x1a6a207c2eb0821)) (q (w 0x7c0c941df83be 0x574268401f832a 0x66c1d8857c82bb 0x1352205c4110816) (w 0x106e19c838f0b82 0x2c0ba81d508d9 0x8fc04280df02b6 0x1712042c10b01c2))) (q (q (w 0x9aa0adc2d505ae 0xaa0bac64906a2 0x58403b801701ce 0x10ec14583ad058e) (w 0x5e1ae83c104ba 0x12e2015c0850475 0x8142a3407785f6 0xf42b140858aa6)) (q (w 0x15201ec0710c1a 0x84c334803d0b2a 0x106a01ec13f00e2 0x39e2a6850f015e) (w 0x10dc09f82870791 0xae418e413f8146 0x7561f483f082c3 0x9ae10180ab0aed))))))))) (q (q (q (q (q (q (q (q (w 0x36a145c20308f5 0x178216bc35106be 0xbfa1aec2c70726 0x1a3421c83ad861a) (w 0xb5e16b84388793 0x9b21f8c2930c15 0x44c24f441b864a 0x9b412780fe883b)) (q (w 0x5cc2dd40ff8dd6 0x3543708055085b 0xc442c9444d80e2 0xf405484370dd6) (w 0x864334800300e2 0x1cf41ae4481805a 0x163c255449781ca 0x6d424b80a90d02))) (q (q (w 0xb4011814f0322 0x7d43668470895f 0x11c6016821903ee 0x28a25cc5690a5d) (w 0x91c3c1872303ca 0x91e0168219070a 0x164a240c0d50901 0x2a625580a90dd6)) (q (w 0x12040548741095d 0x6340c880a3084e 0x8c0f7814f0e46 0x1b92051c02d0432) (w 0x2424b80390242 0x6641ae802504c2 0x74392403981ca 0x10dc09f82870072)))) (q (q (q (w 0x1c34047834f03ba 0xb410c80a30e0e 0x11c42a48247036a 0xb2415082c68073) (w 0x2a615285388147 0xd6437d80250b25 0x8642ed866505ae 0x2a209fc08f005a)) (q (w 0x48414140398072 0x43420d82c68153 0x4fc179418d8806 0xef43368409031a) (w 0x199421b83c50e16 0x7dc04785db0b56 0xb401382190e0e 0x102402140278072))) (q (q (w 0x7340ee81570b56 0x137a021c21903de 0x2410380db064a 0xb12047c5f901ca) (w 0x1c065807307aa 0x109c2fc8663011e 0xbc01182ab0b56 0x8640e0804303ea)) (q (w 0x7942d5864a805f 0x864017866d03b2 0x50c0c082f0805f 0x50a021c2190cda) (w 0xb401780430376 0x9e01c8539004e 0xe401382bf0059 0x86401640278a92))))) (q (q (q (q (w 0x1ccc1e68134805f 0xf433280e50836 0x8d40a681f5078a 0xef43ad81df03ca) (w 0x6dc01783850b92 0xaf436a403d805a 0x5f42ff81870822 0xe142e4803d0286)) (q (w 0xbc0c781b7005e 0xfa438a812c807b 0x79417384110ec6 0x10440c382850286) (w 0xe1401e82e70256 0x6dc2a4802f0b92 0x104a013c039004e 0xe7426f402f878e))) (q (q (w 0xf6128867c8073 0x76a00bc2e1002d 0x1b8425c40438422 0x4b61738168811f) (w 0xf8a01cc0030071 0xec36a840d0746 0x5bc0c983eb0d4e 0x10ac046413f835e)) (q (w 0x51e0d88146811b 0x1bc20abc3bb0dd1 0x150c29c40c18182 0x61e0cd84c882d3) (w 0xeba0c6c20909b9 0xfe429c419187ba 0x6d610a80268363 0x1b020e6c3f9004d)))) (q (q (q (w 0x10441f1829505de 0xf141f5816f027e 0x9c15686970286 0x6dc1c28399057e) (w 0x8640e68539036a 0xab4140413f805a 0x14e40db8385004e 0xb410c81b5039a)) (q (w 0x7760a0813e83b7 0x243a086270a41 0x23c08584630976 0x12c0ed81cd0a72) (w 0x8640fa80a70df6 0x129c221408f805a 0xf9404786f909aa 0x4d402c807d0822))) (q (q (w 0x1994053833101ca 0x8e43ad81e503ea 0x14e40db85c9045a 0x6d40168219039a) (w 0x51c0a1405983ba 0x1bec02c8127046a 0x14e42e48027055a 0xb410c81b5039a)) (q (w 0xc5c2e3405983ba 0x1be41c584c505ca 0x7d433280a70662 0x1d6c11a81df03ca) (w 0x77402c85dd0286 0x14e42e48027055a 0xb410c81b5039a 0x97c35a405983b6)))))) (q (q (q (q (q (w 0xf1433280d506c6 0x1d6c0ef81e503ea 0xab40ca85ff0286 0x46408e85c9004e) (w 0x6dc02c81130bea 0xb410c81cd0a72 0x1d6c09f407d836a 0x16403e810d03ea)) (q (w 0x6d410c81cd0a72 0x1d6c0e74059805a 0xbb41d2407d836a 0x2a406d81750cba) (w 0x1d4003807d03ea 0x4c410b83850242 0x6d401382ad036e 0x86437d8059025e))) (q (q (w 0x6dc0d8407d805a 0x1a9a013c1b5004e 0x19b40be81b500fa 0x922047c02d004e) (w 0x8e404782190bea 0xb433681d90256 0x6040da8059004e 0x4ac0da81d90472)) (q (w 0xb4013866d00b2 0x162c1c984128153 0xb40138059036a 0x19941c986b481b7) (w 0x50c03e81e5032a 0x6d406d83c70942 0x8c013866d00b2 0x86405481f503e6)))) (q (q (q (w 0x23c3254023805a 0x2a40ab8023027a 0xb410c81b5004e 0x9e247836a8047) (w 0xb6287820d0aa5 0x1d200fc16f003d 0x150202cc005000e 0x8142ba4075810a)) (q (w 0x66203ec5450ab2 0x2f436381730786 0x2163668743029e 0x1ac400b86910729) (w 0xeec173803d07ae 0xc3c27e82a8802f 0xbe0d9802e807b 0x14da047c3e904fd))) (q (q (w 0x1c82054c50d041a 0x15c29c40db81aa 0xeec01e867880af 0x3961f78534807b) (w 0x14ca093c21f06bd 0x12cc08340e581ca 0xc74158838e8263 0x118c25d84670b6e)) (q (w 0x16841538634826b 0x51e12881d4827f 0xa220bac2730609 0xa4c354416d82da) (w 0x606359853882fb 0x9920cac0230a8d 0xfdc2a8854f0776 0x1e4c0f841b187e6))))) (q (q (q (q (w 0x49c09941b58006 0x1430041278626 0x4cc1f086448267 0x1be037814d0ed2) (w 0x1be03781b10a71 0x11ca0d8c01d0be1 0x73611f823b0336 0x94a0e7c0610b21)) (q (w 0x19ca051c2610146 0x6443778005004a 0x1e042b5400587ba 0x75608d843e8323) (w 0x43e069841d021d 0x7661068345067d 0x1b3a0edc345046d 0x7a0eec1970d66))) (q (q (w 0x75c2df401f827a 0x65c38882c683bf 0x61420383ec83cb 0x18a430983a707c6) (w 0x7960f28412830b 0x1a2a0f7c25d0d79 0xb9c26b41f385b6 0x7de0fd838483eb)) (q (w 0x81e1b3804b0bd1 0xb12108c0ab0a1d 0x704207421585ce 0x12940b085e68383) (w 0x2dc26284bb05ca 0xae4159863682c3 0x2b419c81350216 0x85e0d7872e815b)))) (q (q (q (w 0x86616885a70631 0x83a0abc1b702ad 0x194356420f840a 0x27408040658006) (w 0x8d60978210813b 0x143a03bc0770c59 0x15242a684ff0722 0x66211cc5530a3a)) (q (w 0x50a035c06b02a2 0x5463b6843503c2 0x8a20d9c1b3035e 0x169411f422981d2) (w 0x92606b8132848f 0x24439381bf0a71 0x9760488300837f 0xe1c19b85e305fd))) (q (q (w 0x13ec06d81d90a6e 0x2401d85af0596 0x97419185390a56 0x24439381bf003a) (w 0x1c9c216403b8046 0x14d407283f30a72 0x2425a830b09ca 0x24412e8323073e)) (q (w 0x6fe1f8862481cb 0x2a40ed41d980b6 0xec0df40a98a6e 0x14ac29a80a903b2) (w 0x324011853101b6 0x24072824f061a 0x9741918091073e 0x8c07281368077))))))) (q (q (q (q (q (q (w 0xe72054c25d0192 0x2419380a905d6 0x24412e8323073e 0xe7c0f6403b8076) (w 0x36e12e80910646 0x2a402d82df0585 0xc9c004803b01b6 0x24412e8323073e)) (q (w 0x24423b82c88077 0xb042d8813680b7 0x2a602d80c90046 0x15d206dc023026d) (w 0x15dc0fd820d05ae 0x36c287862b0ab2 0x32401180a707e6 0xc8c1cf80910a72))) (q (q (w 0xc34025803b00b6 0x4da01dc6a90152 0x14e401d81530c56 0x16c06480230d52) (w 0xc8c1cf80910012 0xc8c1cf81ed0592 0x1cda01dc25d0122 0xc9c12e4045808a)) (q (w 0x151a01dc03b00b7 0x113c28240a98ba6 0xb24165849c81b7 0xdcc00e80250362) (w 0x24401d80d90a9a 0x113c234402585f2 0x155a072c1fb074a 0x3942bb4153889e)))) (q (q (q (w 0x118c25d8153033a 0x14426f810b0596 0x1d241b540518316 0x36c02881230df2) (w 0x118c16585cb0976 0x62c28584df08ca 0x5f4004405185f2 0x16a412880510a72)) (q (w 0x178c0f682c080a3 0x19aa028c5a900a2 0x134c21a81550bde 0xe341fb84bb0a66) (w 0xb0429c82cb0bc6 0xdcc004829302fa 0x16a417c80510a62 0x29c01280c7075a))) (q (q (w 0xc8c19380910076 0x31c004402584ba 0x31e12e809100a3 0x9402e82eb0149) (w 0x24401d80c701b2 0xf6c30c405d84ba 0xb2434f805d01b7 0xec06380d9003a)) (q (w 0xdc12e83270122 0x9612e8327004a 0xde048801d0011 0x17616483e10331) (w 0x1402063c7530ab1 0xb24173805d01b6 0xc9c34f8037058e 0x31a01bc02504ba))))) (q (q (q (q (w 0x14b41f9850900fa 0xe429c82e905ce 0x3640978327014e 0x24401d80370006) (w 0xf22012c25d004a 0xc06c802501c6 0x5f4048803b006e 0x9612e8327006e)) (q (w 0x7b201bc44d0a71 0x94048825d01a6 0x16c08682c88073 0x8ca012c0250072) (w 0x382001c0230006 0xe614e80df02ea 0x16bc20882a306a9 0x940b2403b89ae))) (q (q (w 0x16e33b80258cc2 0xecc110405d8d12 0x9203ec1b702ae 0x7cc30b409186a2) (w 0x10cc0fd86cc818f 0xcc40be83b10f26 0x53c13080250dae 0x8fc0c3810a81a7)) (q (w 0x164a06cc48d05ca 0x36e13080250692 0x8ea071c16b0b5d 0x94a072c1070a76) (w 0xc2c308410d884e 0x17dc287415386fe 0x1dfc262848d047e 0x1dfc2d1843c82ab)))) (q (q (q (w 0x91c326415786e6 0x5ae0c8856482cb 0x5d631a825f0c3d 0x132a0bec7290e19) (w 0xa6c01981790896 0x3f4221808b001e 0x170c08384e706da 0x121423184b108c2)) (q (w 0x272007c3770906 0x117c0154033833e 0x12b4026848d05ca 0x422015c4d50b02) (w 0x1c001408b88c6 0x2dc16786508007 0x3f61bc84f4813b 0x7a421181cb0921))) (q (q (w 0x5e60a783a88213 0x5d61dd81b302e9 0x5fa00ec01d0265 0x188a002c06f000a) (w 0xb42a980d909c6 0x534294850f000a 0x35c06281990a96 0x7409980a701a2)) (q (w 0xc12002c195029a 0xe3c139800b06e2 0x130407080df0716 0x1144018847d08ba) (w 0x76055847b03d2 0xe3c00580f50071 0x384083859d0716 0x2ac22e84530982)))))) (q (q (q (q (q (w 0xdc420b863c8017 0x1164222824b01ea 0x21c183809908ae 0x38406f8277001a) (w 0x9c4084400d83a2 0xe3c07a801106e2 0x1314083859d0716 0x3422d845f08c6)) (q (w 0x11f42f6843303d6 0x2ac00e800b09c2 0x77c366400b868a 0x1dec0c6850e801b) (w 0x1d64085401d8aa6 0xb341c685c50566 0x10ba018c4530982 0x122c270823f02ba))) (q (q (w 0x59c3b940318062 0x14e201cc1970332 0x6e429c408780c6 0xcb4190832e8133) (w 0x3460ff842e818b 0xca435c869502b1 0x6bc29c40d78046 0x3860a4853881bf)) (q (w 0xbec21083a10025 0x12ec26984a506e6 0xacc1c741098efe 0x4ce09a81610216) (w 0x4d62d587850ed9 0x153200fc1af003d 0xbc29c41498702 0x152402082b4805f)))) (q (q (q (w 0x412c414d8a96 0x1d2437c81308003 0x2920b3c12302c3 0xe4366401f803e) (w 0x61e0d784108073 0xe60a7800d0071 0x50a0c6c19b03ed 0xadc1ee81d70c7e)) (q (w 0x6e404083850326 0x19ca040c14f042e 0x864053803900b2 0x53c156810309fe) (w 0x15340a683730102 0x5361fc8539055a 0x3d41a183410061 0xabc26e822f0462))) (q (q (w 0x1d4210837309ea 0x15342a385530a82 0xc60a683fb0736 0x9d4029815d0aed) (w 0x204217843109fe 0xf2c06c854b09c6 0x10840a783fb0736 0x16206cc231045e)) (q (w 0x1d2c01c86730102 0xc6202cc14f014e 0x20424184ff08c6 0xf2c06c854b0476) (w 0x40c287802d00b2 0x1c3a02cc553055a 0x147422a84c3031a 0x154c2108059024a))))) (q (q (q (q (w 0xc41fc8539032a 0x10c426383b880b3 0x6942bc8449085e 0x15dc23381c90346) (w 0x13fc02983190516 0x49428782110252 0x1154107405387f6 0x108402980818a3a)) (q (w 0x151c2a9854100ea 0xc602c80310736 0x14e17380e303e9 0x82c1aa829708dd) (w 0x5dc26e822f005a 0x15340ab837302be 0xfec01280530662 0x1042b840598aa6))) (q (q (w 0xf2a06cc54b0a9a 0x143c01680e38e96 0x68428e80d9024a 0x40c02c854b05f6) (w 0x151c2a984210736 0x392018c0310a92 0x90202cc7490152 0x9402040d98062)) (q (w 0x187404240e58662 0x39411b81fb005a 0x15442a683f30a72 0xf7c2dd414d8aa6) (w 0x55e382804500c6 0x2160fd80850059 0x106406982fb0a95 0x120c24384d30af2)))) (q (q (q (w 0x6a42108085047e 0x1140ab839709fe 0x5341f98539000a 0x36401885530aa2) (w 0xc60188550808b 0x154c03a82370a99 0x11406c803101ca 0x9413080c6810b)) (q (w 0x5419d8000818f 0xc6c07a80f3063e 0xbec32880b70e9e 0x11e425280c70a96) (w 0x6a411f848308c6 0x1d2200ac2ad0736 0x152c17d809d0252 0x18c16380db04aa))) (q (q (w 0x14e400a84ff05d2 0x154c2a0807507e6 0x36402280850062 0xe429c40158a8e) (w 0x53c0be80088063 0x116124808c8073 0x2163a486f906d9 0x5fa046c1a902c9)) (q (w 0x104084409d802a 0x197c21740418a96 0xf941c684bf0af2 0xd041fd843d053e) (w 0x34e1b984dd0686 0xedc1da82d50199 0x13042bc838d085e 0x66c06984f109de)))))))) (q (q (q (q (q (q (q (w 0x13741a083f707f6 0xa7c1c640cd86e6 0x121424585c30982 0xd041a180cd047e) (w 0x13d426e822f0462 0xdcc020804500ea 0xfdc29c842107f6 0xab400a80458a9e)) (q (w 0x2762a6809d0aa6 0x27604e80150149 0x152a066c57b0475 0x10f4310836f025a) (w 0x121424385c30af2 0x4b4071854a81a7 0x136c2e1843d06de 0x66c3b183b1085e))) (q (q (w 0x102c1f280d3047e 0xb9c210802d0a1e 0xfa4064860681a7 0xbe417d84110a96) (w 0x1d426181a10336 0x49428e82e70842 0x102c1f280cc8193 0x34c09280a90192)) (q (w 0x54081817f05ce 0x2942a98421013a 0xa7a04ec547002a 0x3261c6838b04de) (w 0x8ec241800f0115 0x402007c0a90a3a 0x69c11f407f80fe 0xd4c33c408b8402)))) (q (q (q (w 0xd4c33d403d807a 0x34e10e818e819b 0x143a06cc12b0e91 0x2ac2a5802506ae) (w 0xd2c05140db816e 0x2fc02840a3804a 0x3940e3855080a3 0x149205fc3870aa6)) (q (w 0x38e1c383170df2 0xe02080c0230a81 0x152c08080b701ca 0xf440e040e5870e) (w 0x1c368807305fa 0x18c403d81f10612 0x98401280230b22 0x17e401d8364800f))) (q (q (w 0x942ef86310612 0x7400180508077 0x29c210837301c6 0xcc405f8103000e) (w 0x8c07280250a82 0x82400540038aa6 0x3bc28e81230a1e 0xc0db803b014e)) (q (w 0x9419885410aa6 0x2fc1c3802301ca 0x7409187488007 0x15241b98421055e) (w 0xe00181010aa6 0x4bc28780d900ed 0x154c2a680c70a96 0x2e12080078006))))) (q (q (q (q (w 0x103426683b101a1 0xa6c1f2817707ce 0x15e41b6843d0882 0x119423385cb0b86) (w 0x4ac3a48455062e 0x14e40db8421046a 0x15242a0854d07f2 0x8c00583fb0aa6)) (q (w 0x3ea001c0070006 0x2dc0a482fb02ce 0x153401185410a96 0x1dfc195850e800f) (w 0x28c19883570096 0x153400380250b1e 0x1e00180230a82 0x1d2428e83770261))) (q (q (w 0x150409582fb016e 0x8c00380910a96 0x2e12080078006 0xee379807d0a71) (w 0xe001800b000e 0x1e16486af0d55 0x2e175806303c9 0x17ea028c0030149)) (q (w 0x108406440638842 0xa641378303068e 0x2141ba836b0716 0x170c25d87490df2) (w 0x1aec23284630b96 0x147405b83fb0a9a 0x1504055850f0246 0x18a039c0510046)))) (q (q (q (w 0x170c1b684a30536 0xe3425d84bd0962 0xd3406b85530df2 0x7940cb82cb0bf2) (w 0x1cc0258105009a 0x152c28781230a3a 0x2dc05a80ab0162 0x13fc1fa854d0a82)) (q (w 0x14e40bf81b70016 0x144001854f07ee 0x8842a9400b8046 0x10f411684210b92) (w 0xb2c20883e50886 0x170c25d8373071a 0x6dc2a6846508c6 0xfdc29c801f00a2))) (q (q (w 0x7e01180030a9e 0x8242a9867701ad 0xe34262847f03d6 0x143c07383730a96) (w 0xb740a283170246 0x12c0f281970596 0x6dc005801f0216 0x153c1fb817f0a72)) (q (w 0x153401185410006 0x1ad4112400b80a2 0xb9c01181b70ec6 0x144005854f05ee) (w 0xc0bf400b8006 0x1d5c2a840038016 0x84087400b89fe 0xe0018528803f)))))) (q (q (q (q (q (w 0x15442a983790711 0x28a010c51d0ef6 0xb64073854b0b1e 0x14e403880a509fe) (w 0x464010855107e6 0x15340018113023a 0x108400e40218482 0x46428e855306f2)) (q (w 0x772028c0030226 0xfdc29c806380e2 0x46407d854f01ae 0xc01083310226) (w 0x18c121407380a2 0x8c15f801f02b2 0xc08981190042 0x2bc1c0401f80a2))) (q (q (w 0x1cc00f854b0a1e 0x7e0bf80030232 0x9140dd81350285 0xf6c1e781ef0b42) (w 0x1f40c4805d0ce2 0x46401180510776 0x1460018021003e 0x44c08e81190471)) (q (w 0x14401d800300a2 0x7e2a68021003e 0x14e2010c1730a71 0x53c29c403b82de) (w 0x17e02f853880a3 0x14e2031c0690a71 0x6b429c406980e2 0x1ce2eb853880e3)))) (q (q (q (w 0x14e203bc5cf0a71 0x62c369407d86fa 0x28e0c58608810b 0x14e2058c6c90a71) (w 0x19a429c40b588ea 0x31e35b8538817f 0x14e2041c0830a71 0x16ec29c40c98dce)) (q (w 0x35e255853881a3 0x14e206cc2f50a71 0x1c0c29c405580aa 0x396133853881c7) (w 0x14e2073c18b0385 0x1d5429c40ef87b2 0x30606085388203 0x14e2081c4a90a71))) (q (q (w 0x79429c4105830a 0x43e10b85388213 0x14e2089c1b30a71 0x1ac29c406580ca) (w 0x4660ba853880d7 0x14e208ec1790a71 0x3429c4123830e 0x160028538801b)) (q (w 0x14e2069c0d30a71 0xe429c412b879a 0x1e00385388073 0x1502033c0670e59) (w 0xa00fc023003e 0x14a2001c01f0242 0x151a00fc003013a 0xc02240238006))))) (q (q (q (q (w 0x5fc01180a5055a 0x14fa022c5530a9a 0x170c08a85d308aa 0x4240cd823f090a) (w 0x79c0bf82e700d2 0x7c0528023040a 0x1162a981c5008a 0x276101811b0a1d)) (q (w 0x58c00482630705 0x8c4027846c8213 0x1d443b3859d03a6 0x3cc24682e50b86) (w 0x199c26284bd01ea 0x2ae0558373071a 0xa4c0318021000d 0xbac05584fe800f))) (q (q (w 0x2ae00185470596 0x56409b80870301 0x143c055802f0356 0x79c33b82530212) (w 0x2ae29480030a9a 0xb7414880570821 0x1c055405787d2 0xfdc02b81e7019a)) (q (w 0x2ae02280a50a9e 0x12c40858207063d 0x131425d82e5094a 0x11140ad84fe8213) (w 0x173400d82570256 0x94c0508643051a 0x48a00dc2cb0a9e 0xbc111814307d6)))) (q (q (q (w 0x3cc1c682cb0036 0x4c4084867b01ea 0xcc407d833302c2 0x2dc0a4837305f6) (w 0xfdc02b80ab0a96 0x2942a6854f0a52 0xb2c1b4401b808a 0x9b406480c7051a)) (q (w 0x22017c0ed093e 0xbc05a80c10176 0x2bc0a4402f8222 0x15342a5850f01f6) (w 0x2401a82528143 0xd605880cd0cee 0xbec1b0867b005d 0x152c2a680a106e6))) (q (q (w 0x79c0328057006a 0x71400d8045014a 0xc00785468037 0xc4c21c81fb0e92) (w 0x19ec294837b04a6 0x15c30d84e507f6 0x114052801b05ce 0x6c424f806c801f)) (q (w 0xbc01a826c805f 0x3c08a80c7049a 0x139417381e7000e 0x6c02280570c36) (w 0x1e0bf81c5014a 0xc00380150a51 0x1cc0828100801f 0x7200ac03f0042))))))) (q (q (q (q (q (q (w 0x6e2a6811106e6 0x6c05480fd0a39 0x154c2a380750842 0x3c00181e70a9a) (w 0x6c08a800e8037 0xc2a985470102 0x38424d8226801f 0x761e0810c8037)) (q (w 0xcc4017c22702a1 0x2b405b81330a1e 0x1c2a685490a52 0x124c11e4035801e) (w 0xccc16984050932 0x22c009838d066a 0xfe24684bb06e6 0xbec1b384b70962))) (q (q (w 0x151c2a8854d06e6 0x116003839b0006 0x12942f3846b063d 0xe3426284bb05ca) (w 0x4c407a828f05a6 0x10e2032c2ad016e 0x50c111843b003a 0x133c28783610036)) (q (w 0x153402d854b05f6 0xfa00dc007001e 0x153400d84ad094a 0xe6c00185470aa2) (w 0x3c02d854b055a 0x1a8a00dc241000e 0x36c333810b009e 0x8c4088813b0a52)))) (q (q (q (w 0xb94287823d0152 0x7f41018201091a 0xb6404681a9098a 0x153427f83730016) (w 0x1c00185470aa2 0x6c03e800b801e 0xba00dc2a50482 0x1740a380a106c2)) (q (w 0x76003800f0036 0x46431a831500fd 0x19dc1298113086a 0x552017c0cd007a) (w 0x187c0cd833106ae 0xeec0178251027e 0xdcc24a80a9045a 0xd42a5402f8006))) (q (q (w 0x14a415780ed005e 0x6c007800703ce 0x742a480030a8e 0x1aa01ac54d06e6) (w 0xbc07c80e507ba 0x15341b984950152 0x462017c0030a8e 0x28415a81170662)) (q (w 0x152401a802f0a96 0x3c00d81e70a9a 0x1bca00dc01d000e 0x19200dc01b003a) (w 0x11419a8333051a 0x14a42a582fb0026 0x1c403e816900b6 0x15442a6800b06e6))))) (q (q (q (q (w 0xab400780070736 0x2e152801b0076 0x13140fd848d0399 0xdcc1b0838d0eda) (w 0xc2a3854d0142 0xb2c02e814707d6 0xecc0bd81830756 0x6c003800f0016)) (q (w 0x16aa00ec2410017 0x97c30f84290452 0xeec1d583b3037a 0x79c001800b003a) (w 0x4f40a08007001e 0x68428e400b8036 0x143c1af8125083e 0x151c00781fb0406))) (q (q (w 0x3cc000401b8006 0x118c2528107063e 0x8fc008804d0906 0xac13e833d04d6) (w 0x49427f850f0352 0x2dc00d80590252 0xc2a382ad0736 0x2c048854b05f6)) (q (w 0x13b2000c007001e 0x110c05980b901e2 0x170c0f4840106ce 0x120c24284790962) (w 0x151a008c2fb0476 0x143a00dc003013a 0x9540148279067a 0x128c14784ff0236)))) (q (q (q (w 0xff41ff811f0592 0x110c078828d0536 0x12c42e1840106ce 0x121424484250396) (w 0x8ec27a80110906 0x2a422a851d0036 0x4294811500d2 0xc2a3855105f6)) (q (w 0x2c048854b055a 0x5c1528007001e 0x6005800f000e 0xf3c07140118482) (w 0x44c1d985a10286 0x1ac41eb876d03c2 0x3c00883bb0016 0x600086f3000e))) (q (q (w 0xdc01840078a82 0x1dcc10980388017 0x34c06886fd0042 0x78c318400f80a2) (w 0x6a42bb80a70e96 0x87c2a8852909fe 0x21c031803903f6 0x65400f800f0096)) (q (w 0x2940038051000a 0x2e034800a801f 0x3e00380a5001e 0x33433b808904a5) (w 0x10c07d863a8023 0x111c17d8009051a 0x84c008854b00aa 0x34c02b806f01de)))))) (q (q (q (w 0x6e003800f06e6 0x33433b80cf04a5 0x87c1b080ea803b 0x27c08480a70e96) (w 0xb2c2fc8079071a 0x50a010c54b0a52 0x18ec09180fb0086 0xa61b9828d07aa)) (q (w 0xa4343867b0c85 0xbec01387490042 0x18c004801d0a96 0x14a41b9801b0096) (w 0x34c02b806f0a9a 0x6e003800f003e 0x10dc21d831104a5 0xf841ea80d705c6))) (q (q (w 0x3bc1098011088e 0x3aa008c05700de 0x1a5c214816d0136 0xd843418043017a) (w 0x49c1294021843e 0x186c33d84e506f6 0x44043801b05ce 0xc00f805701a6)) (q (w 0x20a00dc007001e 0x4e4024809905d6 0x3dc0fc801909d2 0x2fc004809302c6) (w 0x31412d8253016a 0x540da8069006e 0xcc037016a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,55),(1,193),(2,12282028078),(3,182),(5,1040445325658284078),(6,1040432131384459310),(7,16107823150),(8,616566985831185777953388740654),(9,3763572690784044638286),(10,932332544443113518),(11,1121528813870391503),(12,41210956484708997113115726034335162414),(13,126457730023470),(14,9187564034428744687763),(15,2031774),(16,75263159366835593937027206),(17,64),(18,127008090284239),(22,136349642924089),(25,544748932320243194737175191692),(27,932345738851180590),(28,8523224524999825080366),(32,9150593984532333731918),(40,127005875298350),(41,1085494518890553551),(46,1121528813870309583),(47,87420906364974),(51,1035945575932223627),(52,113810124955694),(55,136903090692231),(57,91270136553518),(59,1085494517078237230),(61,1040449725315334290),(66,8486326515111373619247),(71,1121528812326723753),(75,116010826260627),(81,8486326530504804843567),(84,12886179901),(90,932332544376094766),(95,7637780809463175921710),(97,968389381022015641),(98,968387732626915470),(99,936862535235395630),(105,136901479964718),(108,1085468126920122414),(110,8523364149783822516363),(111,132503030833198),(115,7084346955458032042031),(125,117657945514073),(127,569520428044771573778397487238),(129,132503232192558),(135,132502762340398),(142,9187564043223428407342),(163,1121528812729393357),(169,1008927826995937430),(181,8486511197880870289497),(184,74961665925842512922214550),(191,1884366),(192,1085458779393343534),(218,118211393020039),(226,1884207),(231,8523364149783822516369),(234,1117016417008607321),(241,116010759012502),(266,1085491219147604110),(288,1966286),(303,1008923428546789520),(317,127007620407462),(338,1966127),(349,8302003220902328230038),(429,9187564043225039036569),(448,53332220239894),(473,1121528813869990061),(609,66524815949853),(628,1116998273120706712),(682,113262583087151),(696,459420494212030542),(714,968374535870169230),(729,544983937786019896),(764,132505379938511),(792,1040449725517127830),(799,1085494518957400233),(826,127005875232903),(837,114363102503110),(874,129757808771242),(879,614085967264501865862002835606),(889,1687599),(903,522468138672390173),(933,117658348617751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2394416,get4 s2394416 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2394416 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x9e2a980410a99 0x30c36f4029855a 0x2fc12d809504a2 0x6d406280090032) (w 0x1a400780030052 0x6c01b80b5002a 0xaec07f4015800e 0x1410a80c70522)) (q (w 0xdc05a801505ce 0x6c0348007001e 0x140698010800b 0x1c007801b00d2) (w 0x1c005801e800b 0x37c1d9400b800a 0x4608e80d30286 0x1c002800f0016))) (q (q (w 0x28c0498084800b 0x12005c0d50b2a 0xa94002400f838a 0x8ac0238032802b) (w 0x3a40a9813909d2 0x2542fc814b0d16 0x73c03d81e3012e 0x354318830901ba)) (q (w 0x3c0018261004a 0x541568027003e 0x75400f4019800e 0x6c01685b28037) (w 0x2a400c80030a8e 0x54029811b022a 0x3c00c801f0006 0x3ec1c040198aa6)))) (q (q (q (w 0xd6c2a5854d0e96 0x1c00a800f00ba 0x5c007401b8032 0x6e00a801b0032) (w 0x23c20880e70da9 0x7414883e905ba 0x354005808500c2 0x1bc002800300ba)) (q (w 0x82005c0190036 0xdcc009816b022e 0x19c1fb8009028e 0x152c0378005055a) (w 0x54003801b0016 0x3ec2b840058032 0x141cd835b0a96 0x54003800b055a))) (q (q (w 0x3c00b854d0032 0x904002c0150032 0x3e002817e8017 0x2c00080110a81) (w 0x7c00286f30023 0x1442a04013801e 0x2c000805f0302 0x5c413440018026)) (q (w 0xf4c20a825f04f6 0x1dc1df821b0c7e 0x78c0a1810301b2 0xe400480cb001a) (w 0x2c002810f00e6 0x1c02880130cea 0x1bca000c00f0002 0x60008009800a))))) (q (q (w 0x2e000811f0025 0x3600081150025 0x10841bb81fb0e1d 0x8c28e80730072) (w 0x3c02880130cea 0x1e2a9800d000e 0x67426181150a3d 0x15541fc85610a06)) (q (w 0xc000800b000e 0x5fa000c013000a 0x2400080050022 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h45 h55 h59 h62 h80 h117 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u109 := (R u45 Z2276 45)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have good : Claims4 f s2394416 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1399,(R u55 Z2865 55),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u80 Z399 80),(R u98 Z1836 98),Z3613,(R u80 Z399 80)⟩,⟨Z722,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3903,Z722⟩,⟨(R u82 Z1113 82),(R (R Z2378 u109 109) u126 126),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1433,(R u62 (R u57 Z2966 57) 62),(R u65 Z127 65)⟩,⟨Z498,(R u98 Z1932 98),Z3661,Z498⟩,⟨(R u80 Z813 80),Z2198,Z3950,(R u80 Z813 80)⟩,⟨Z1192,(R u55 Z2606 55),Z1192,Z1192⟩⟩,⟨⟨(R u65 Z239 65),(R u80 Z1644 80),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u65 Z239 65)⟩,⟨Z543,(R (R Z2005 u111 111) u119 119),Z3762,Z543⟩,⟨(R u82 Z910 82),Z2235,(R (R Z4034 u29 29) u93 93),(R u82 Z910 82)⟩,⟨Z1228,Z2681,Z1228,Z1228⟩⟩,⟨⟨Z335,Z1789,Z3452,Z335⟩,⟨(R Z590 u16 16),Z2042,Z3863,(R Z590 u16 16)⟩,⟨(R u82 Z998 82),Z2269,Z4112,(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),(R u125 (R u117 Z2746 117) 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1404,Z2904,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z417 1),(R u98 Z1841 98),Z3617,(R u1 Z417 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z2145 98),Z3914,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1126,(R (R Z2456 u47 47) u64 64),Z1126,Z1126⟩⟩,⟨⟨Z148,Z1441,(R (R (R Z3016 u114 114) u121 121) u126 126),Z148⟩,⟨Z513,(R u98 Z1948 98),Z3719,Z513⟩,⟨(R u80 Z818 80),(R (R Z2217 u111 111) u123 123),(R (R Z3965 u29 29) u93 93),(R u80 Z818 80)⟩,⟨Z1202,(R (R Z2641 u119 119) u123 123),Z1202,Z1202⟩⟩,⟨⟨(R Z298 u66 66),(R u34 Z1719 34),Z3319,(R Z298 u66 66)⟩,⟨Z548,(R (R Z2010 u111 111) u119 119),Z3813,Z548⟩,⟨Z950,Z2250,(R (R Z4053 u29 29) u93 93),Z950⟩,⟨(R u57 Z1239 57),(R Z2696 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z342,(R Z1794 u97 97),Z3465,Z342⟩,⟨(R u80 Z610 80),Z2046,Z3873,(R u80 Z610 80)⟩,⟨(R u82 Z1009 82),(R (R u45 Z2298 45) u47 47),Z4122,(R u82 Z1009 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u117 Z2782 117),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1423,(R (R Z2909 u119 119) u128 128),(R u1 Z100 1)⟩,⟨(R u65 Z447 65),(R u117 Z1881 117),Z3632,(R u65 Z447 65)⟩,⟨(R u80 Z804 80),(R u98 Z2157 98),Z3928,(R u80 Z804 80)⟩,⟨Z1161,(R (R Z2461 u16 16) u64 64),Z1161,Z1161⟩⟩,⟨⟨(R u1 Z205 1),(R u62 Z1515 62),(R (R Z3094 u59 59) u64 64),(R u1 Z205 1)⟩,⟨Z524,(R u55 Z1964 55),Z3733,Z524⟩,⟨(R u80 Z823 80),Z2223,Z3972,(R u80 Z823 80)⟩,⟨Z1213,Z2647,Z1213,Z1213⟩⟩,⟨⟨Z308,(R u98 Z1739 98),Z3333,Z308⟩,⟨Z555,Z2020,Z3830,Z555⟩,⟨Z962,Z2255,(R (R Z4061 u29 29) u93 93),Z962⟩,⟨(R u18 Z1297 18),(R u117 Z2732 117),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z346,(R u34 Z1811 34),Z3491,Z346⟩,⟨(R u45 Z627 45),Z2054,Z3878,(R u45 Z627 45)⟩,⟨(R u117 Z1059 117),(R u45 Z2331 45),Z4154,(R u117 Z1059 117)⟩,⟨(R Z1388 u95 95),(R u63 (R u55 Z2814 55) 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1427,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z117 65)⟩,⟨(R Z484 u2 2),(R u34 Z1906 34),Z3641,(R Z484 u2 2)⟩,⟨(R u80 Z809 80),(R (R Z2191 u47 47) u59 59),Z3936,(R u80 Z809 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1551 u93 93) u126 126),(R (R Z3120 u123 123) u128 128),(R u65 Z232 65)⟩,⟨Z532,(R u55 Z1977 55),Z3756,Z532⟩,⟨(R u80 Z829 80),Z2230,(R (R Z4018 u29 29) u93 93),(R u80 Z829 80)⟩,⟨Z1218,(R Z2670 u50 50),Z1218,Z1218⟩⟩,⟨⟨Z329,(R Z1769 u33 33),Z3417,Z329⟩,⟨Z559,Z2031,Z3858,Z559⟩,⟨(R Z967 u81 81),Z2261,Z4075,(R Z967 u81 81)⟩,⟨(R u82 Z1319 82),(R u117 Z2736 117),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z386,Z1824,Z3572,Z386⟩,⟨Z646,Z2064,Z3896,Z646⟩,⟨(R u18 Z1095 18),(R u62 Z2345 62),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R u55 Z2826 55) 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1400,(R u55 Z2866 55),(R u65 Z24 65)⟩,⟨Z402,(R u98 Z1837 98),Z3614,Z402⟩,⟨Z724,(R u34 Z2119 34),Z3906,Z724⟩,⟨(R u82 Z1114 82),(R (R Z2379 u109 109) u126 126),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1436,(R u57 Z2968 57),(R u65 Z128 65)⟩,⟨Z501,(R u98 Z1937 98),Z3670,Z501⟩,⟨(R u80 Z815 80),Z2200,Z3955,(R u80 Z815 80)⟩,⟨Z1196,Z2624,Z1196,Z1196⟩⟩,⟨⟨Z276,(R u80 Z1646 80),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z276⟩,⟨Z545,(R Z2006 u111 111),Z3763,Z545⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2240,Z4041,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1229,Z2682,Z1229,Z1229⟩⟩,⟨⟨Z336,Z1790,Z3460,Z336⟩,⟨(R u80 Z597 80),Z2043,Z3864,(R u80 Z597 80)⟩,⟨(R u82 Z999 82),Z2271,Z4115,(R u82 Z999 82)⟩,⟨(R u82 Z1331 82),(R (R u117 Z2749 117) u119 119),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1412,(R (R Z2906 u119 119) u128 128),(R u1 Z89 1)⟩,⟨(R u1 Z421 1),Z1850,Z3618,(R u1 Z421 1)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z2148 98),Z3916,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1129,(R (R (R Z2458 u16 16) u47 47) u64 64),Z1129,Z1129⟩⟩,⟨⟨(R Z188 u66 66),Z1446,Z3071,(R Z188 u66 66)⟩,⟨Z518,Z1955,Z3722,Z518⟩,⟨(R u80 Z819 80),(R (R Z2219 u111 111) u123 123),Z3966,(R u80 Z819 80)⟩,⟨Z1205,(R (R Z2642 u119 119) u123 123),Z1205,Z1205⟩⟩,⟨⟨Z300,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3325,Z300⟩,⟨Z550,Z2011,Z3816,Z550⟩,⟨Z952,Z2252,(R (R Z4054 u29 29) u93 93),Z952⟩,⟨(R u57 Z1251 57),(R Z2697 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z343,(R Z1795 u97 97),Z3467,Z343⟩,⟨Z615,Z2047,Z3874,Z615⟩,⟨(R u82 Z1011 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z4135,(R u82 Z1011 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u117 Z2783 117),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1424,(R (R Z2910 u119 119) u128 128),(R u1 Z103 1)⟩,⟨(R u65 Z449 65),(R u117 Z1894 117),Z3633,(R u65 Z449 65)⟩,⟨(R u80 Z806 80),(R u98 Z2160 98),Z3929,(R u80 Z806 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u80 Z2479 80),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R u62 Z1516 62),(R (R Z3096 u59 59) u64 64),(R u1 Z207 1)⟩,⟨Z528,(R u55 Z1968 55),Z3735,Z528⟩,⟨(R u80 Z824 80),Z2224,Z3975,(R u80 Z824 80)⟩,⟨Z1215,Z2652,Z1215,Z1215⟩⟩,⟨⟨Z309,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3337,Z309⟩,⟨Z556,Z2025,Z3833,Z556⟩,⟨Z963,Z2257,(R (R Z4063 u29 29) u93 93),Z963⟩,⟨(R u18 Z1303 18),(R u117 Z2733 117),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z347,(R u34 Z1812 34),Z3495,Z347⟩,⟨(R u45 Z631 45),Z2056,Z3879,(R u45 Z631 45)⟩,⟨(R u117 Z1065 117),(R u62 (R u45 Z2332 45) 62),Z4156,(R u117 Z1065 117)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u55 Z2815 55) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1428,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z118 65)⟩,⟨Z489,(R u34 Z1911 34),Z3644,Z489⟩,⟨(R u80 Z810 80),(R (R Z2193 u47 47) u59 59),Z3938,(R u80 Z810 80)⟩,⟨Z1182,Z2594,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z3122 u123 123) u128 128),(R u65 Z233 65)⟩,⟨Z539,Z1985,Z3758,Z539⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2231,Z4019,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1223,Z2678,Z1223,Z1223⟩⟩,⟨⟨Z330,Z1777,Z3432,Z330⟩,⟨Z560,Z2039,Z3859,Z560⟩,⟨(R u18 Z982 18),Z2265,Z4103,(R u18 Z982 18)⟩,⟨(R u82 Z1322 82),(R u125 (R u117 Z2743 117) 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u80 Z387 80),(R u98 Z1826 98),Z3575,(R u80 Z387 80)⟩,⟨(R (R Z669 u93 93) u109 109),(R u57 (R u45 Z2076 45) 57),Z3897,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1103 82),Z2368,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1394,Z2859,Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1401,(R u55 Z2869 55),(R u65 Z25 65)⟩,⟨(R u1 Z411 1),(R u98 Z1838 98),Z3615,(R u1 Z411 1)⟩,⟨Z735,(R u34 Z2135 34),Z3909,Z735⟩,⟨(R u82 Z1115 82),(R (R Z2380 u109 109) u126 126),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1438,(R u62 (R u57 Z2971 57) 62),(R u65 Z129 65)⟩,⟨(R Z509 u66 66),(R u98 Z1942 98),Z3716,(R Z509 u66 66)⟩,⟨(R u80 Z816 80),Z2205,Z3957,(R u80 Z816 80)⟩,⟨Z1199,Z2630,Z1199,Z1199⟩⟩,⟨⟨Z277,(R u80 Z1649 80),Z3317,Z277⟩,⟨Z546,(R (R Z2008 u111 111) u119 119),Z3764,Z546⟩,⟨Z917,Z2242,Z4046,Z917⟩,⟨Z1231,Z2690,Z1231,Z1231⟩⟩,⟨⟨Z340,Z1791,Z3462,Z340⟩,⟨(R u80 Z598 80),Z2044,Z3866,(R u80 Z598 80)⟩,⟨(R u82 Z1000 82),Z2275,Z4118,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),Z2753,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1413,(R (R Z2907 u119 119) u128 128),(R u1 Z91 1)⟩,⟨(R u65 Z443 65),Z1852,Z3619,(R u65 Z443 65)⟩,⟨(R u80 Z755 80),(R u98 Z2151 98),Z3919,(R u80 Z755 80)⟩,⟨Z1156,(R (R (R Z2459 u16 16) u47 47) u64 64),Z1156,Z1156⟩⟩,⟨⟨(R Z190 u66 66),Z1500,(R (R Z3092 u59 59) u64 64),(R Z190 u66 66)⟩,⟨Z519,Z1958,Z3724,Z519⟩,⟨(R u80 Z820 80),(R (R Z2221 u111 111) u123 123),Z3969,(R u80 Z820 80)⟩,⟨Z1211,(R (R Z2645 u119 119) u123 123),Z1211,Z1211⟩⟩,⟨⟨Z302,(R u98 Z1735 98),Z3327,Z302⟩,⟨Z551,Z2013,Z3817,Z551⟩,⟨Z960,Z2253,(R (R Z4056 u29 29) u93 93),Z960⟩,⟨Z1264,(R Z2699 u114 114),Z1264,Z1264⟩⟩,⟨⟨Z344,(R Z1796 u97 97),Z3488,Z344⟩,⟨Z618,Z2051,Z3875,Z618⟩,⟨(R u82 Z1012 82),(R (R (R u45 Z2300 45) u47 47) u61 61),Z4137,(R u82 Z1012 82)⟩,⟨Z1375,(R (R Z2805 u114 114) u126 126),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1425,(R Z2911 u128 128),(R u1 Z104 1)⟩,⟨(R u65 Z450 65),(R (R Z1900 u97 97) u109 109),Z3637,(R u65 Z450 65)⟩,⟨(R u80 Z807 80),(R u98 Z2163 98),Z3931,(R u80 Z807 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2482 u111 111) u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),Z1538,(R (R Z3118 u123 123) u128 128),(R u1 Z212 1)⟩,⟨Z529,(R u55 Z1970 55),Z3737,Z529⟩,⟨(R u80 Z825 80),Z2228,Z3977,(R u80 Z825 80)⟩,⟨Z1216,Z2655,Z1216,Z1216⟩⟩,⟨⟨Z310,Z1746,Z3339,Z310⟩,⟨Z557,Z2026,Z3840,Z557⟩,⟨(R Z964 u81 81),Z2258,Z4067,(R Z964 u81 81)⟩,⟨(R u18 Z1305 18),(R u125 (R u117 Z2734 117) 125),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨Z348,(R u34 Z1813 34),Z3496,Z348⟩,⟨(R u45 Z633 45),Z2059,Z3881,(R u45 Z633 45)⟩,⟨(R u18 Z1087 18),(R u45 Z2333 45),Z4163,(R u18 Z1087 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u55 Z2823 55) 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1429,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z125 65)⟩,⟨Z491,(R u34 Z1916 34),Z3651,Z491⟩,⟨(R u80 Z811 80),(R (R Z2195 u47 47) u59 59),(R (R Z3945 u29 29) u93 93),(R u80 Z811 80)⟩,⟨Z1190,(R u55 Z2595 55),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u65 Z237 65)⟩,⟨Z541,Z1988,Z3759,Z541⟩,⟨(R u82 Z906 82),Z2232,Z4028,(R u82 Z906 82)⟩,⟨Z1224,Z2679,Z1224,Z1224⟩⟩,⟨⟨Z333,Z1778,Z3437,Z333⟩,⟨Z565,Z2040,Z3860,Z565⟩,⟨(R u18 Z983 18),Z2266,Z4105,(R u18 Z983 18)⟩,⟨(R u82 Z1323 82),(R u125 (R u117 Z2744 117) 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1827 98),Z3578,(R u80 Z388 80)⟩,⟨(R Z695 u16 16),Z2094,Z3900,(R Z695 u16 16)⟩,⟨(R u82 Z1107 82),Z2370,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1395,(R u55 Z2860 55),Z1395,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1403,Z2901,(R u65 Z28 65)⟩,⟨(R u1 Z414 1),(R u98 Z1839 98),Z3616,(R u1 Z414 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z2137 34),Z3912,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),Z2435,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1440,Z3007,(R u65 Z130 65)⟩,⟨Z512,(R u98 Z1943 98),Z3718,Z512⟩,⟨(R u80 Z817 80),Z2211,Z3959,(R u80 Z817 80)⟩,⟨Z1200,Z2636,Z1200,Z1200⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1654 u95 95) u128 128),Z3318,(R Z296 u66 66)⟩,⟨Z547,(R (R Z2009 u111 111) u119 119),Z3794,Z547⟩,⟨Z948,Z2247,(R (R Z4050 u29 29) u93 93),Z948⟩,⟨Z1235,Z2691,Z1235,Z1235⟩⟩,⟨⟨Z341,Z1792,Z3463,Z341⟩,⟨(R u80 Z608 80),Z2045,Z3868,(R u80 Z608 80)⟩,⟨(R u82 Z1007 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z4120,(R u82 Z1007 82)⟩,⟨Z1341,(R (R Z2776 u50 50) u53 53),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1421,(R Z2908 u119 119),(R u1 Z99 1)⟩,⟨(R u65 Z446 65),(R (R Z1875 u33 33) u53 53),Z3620,(R u65 Z446 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2154 98),(R (R Z3924 u29 29) u93 93),(R (R Z776 u95 95) u111 111)⟩,⟨Z1158,(R (R (R Z2460 u16 16) u47 47) u64 64),Z1158,Z1158⟩⟩,⟨⟨(R Z191 u66 66),(R u62 Z1513 62),(R (R Z3093 u59 59) u64 64),(R Z191 u66 66)⟩,⟨Z522,(R u55 Z1961 55),Z3726,Z522⟩,⟨(R u80 Z822 80),(R (R Z2222 u111 111) u123 123),Z3970,(R u80 Z822 80)⟩,⟨Z1212,(R (R Z2646 u119 119) u123 123),Z1212,Z1212⟩⟩,⟨⟨Z305,(R u98 Z1736 98),Z3328,Z305⟩,⟨Z554,Z2019,Z3823,Z554⟩,⟨Z961,Z2254,(R (R Z4059 u29 29) u93 93),Z961⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R u125 (R u117 Z2731 117) 125),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨Z345,(R u34 Z1810 34),Z3489,Z345⟩,⟨(R u45 Z622 45),Z2053,Z3876,(R u45 Z622 45)⟩,⟨(R u117 Z1053 117),Z2329,Z4139,(R u117 Z1053 117)⟩,⟨Z1381,(R u63 (R u55 Z2811 55) 63),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1426,(R u57 Z2922 57),(R u65 Z115 65)⟩,⟨(R u65 Z452 65),Z1905,Z3639,(R u65 Z452 65)⟩,⟨(R u80 Z808 80),Z2166,Z3934,(R u80 Z808 80)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2488,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1540,(R (R Z3119 u123 123) u128 128),(R u65 Z231 65)⟩,⟨Z531,(R u55 Z1974 55),Z3741,Z531⟩,⟨(R u80 Z828 80),Z2229,Z3979,(R u80 Z828 80)⟩,⟨Z1217,Z2656,Z1217,Z1217⟩⟩,⟨⟨Z320,Z1766,Z3412,Z320⟩,⟨Z558,Z2029,Z3854,Z558⟩,⟨(R Z966 u81 81),Z2259,Z4070,(R Z966 u81 81)⟩,⟨(R u82 Z1316 82),(R u125 (R u117 Z2735 117) 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u80 Z384 80),(R u34 Z1815 34),Z3546,(R u80 Z384 80)⟩,⟨Z645,Z2063,Z3895,Z645⟩,⟨(R u18 Z1094 18),(R u62 (R u45 Z2339 45) 62),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u55 Z2824 55) 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1430,Z2965,(R u65 Z126 65)⟩,⟨Z492,(R u34 Z1917 34),Z3656,Z492⟩,⟨(R u80 Z812 80),(R (R Z2196 u47 47) u59 59),Z3949,(R u80 Z812 80)⟩,⟨Z1191,(R u55 Z2600 55),Z1191,Z1191⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u65 Z238 65)⟩,⟨Z542,Z1991,Z3760,Z542⟩,⟨(R u82 Z907 82),Z2233,Z4030,(R u82 Z907 82)⟩,⟨Z1226,Z2680,Z1226,Z1226⟩⟩,⟨⟨Z334,Z1780,Z3439,Z334⟩,⟨(R Z588 u16 16),Z2041,Z3861,(R Z588 u16 16)⟩,⟨(R u82 Z997 82),Z2268,Z4110,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R u117 Z2745 117),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u80 Z394 80),(R u98 Z1828 98),Z3579,(R u80 Z394 80)⟩,⟨(R u80 Z701 80),(R (R (R Z2115 u97 97) u109 109) u121 121),(R (R Z3902 u29 29) u93 93),(R u80 Z701 80)⟩,⟨(R u82 Z1109 82),(R (R Z2376 u109 109) u126 126),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1398,(R u55 Z2862 55),Z1398,Z1398⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
