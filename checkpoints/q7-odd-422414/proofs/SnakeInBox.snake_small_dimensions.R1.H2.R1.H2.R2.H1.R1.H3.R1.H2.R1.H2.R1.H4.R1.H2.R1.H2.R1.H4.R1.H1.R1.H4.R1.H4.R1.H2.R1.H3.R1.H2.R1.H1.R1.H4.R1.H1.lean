import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2557794 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 133053121708086) (lf 548875) (lf 548875)) (lf 11879653543) (lf 5436465167) (lf 139104664527069)) (node (node (lf 87420906365067) (lf 15436914790) (lf 87420906365067) (lf 87420906365067)) (lf 132504104607919) (lf 16711950489) (lf 3277117)) (node (lf 1253401) (lf 136901614297269) (lf 958565) (lf 3187075)) (node (lf 35736342749209) (lf 12953460897) (lf 647215) (lf 102265185058846))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (lf 129205167022219) (lf 132506252353737) (lf 3514795)) (node (node (lf 7674638247921714299016) (lf 133056611369066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92484965266054652776169490) (lf 53332555817037) (lf 3342667)) (node (lf 50031738724379) (lf 12685107371) (lf 62129454243913) (lf 105562780467216)) (node (lf 123705863954577) (lf 125358554317000) (lf 1085497268139327664) (lf 12215148598))) (node (node (node (lf 1812045835) (lf 15435874371) (lf 1812045835) (lf 1812045835)) (lf 15906349229) (lf 133605361344659) (lf 3408159)) (node (lf 10403111059) (lf 7852236853) (lf 121510733389981) (lf 3440993)) (node (lf 6862900449933387776138) (lf 106115557187741) (lf 59930564976683) (lf 105563317338136)) (node (lf 811043) (lf 15638077641) (lf 68727329415253) (lf 16107462768))) (node (node (node (lf 95118293049483) (lf 15369715802) (lf 95118293049483) (lf 95118293049483)) (lf 792729753094504590) (lf 14161600663) (lf 3211569)) (node (lf 1237015) (lf 12282388647) (lf 193520556802080) (lf 3309935)) (node (lf 8117414155484147122316) (lf 1581231) (lf 139104127639725) (lf 102265050841116)) (node (lf 1368103) (lf 1679437) (lf 9298262528114529304756) (lf 128654538260526)))) (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 53331750412365) (lf 139104597409980)) (node (node (lf 96217938911367) (lf 16108003440) (lf 96217938911367) (lf 96217938911367)) (lf 132503030833297) (lf 1558296054712647754) (lf 3440961)) (node (lf 10330428900450345598984) (lf 106115288703129) (lf 2007269) (lf 3416479)) (node (lf 53330676293663) (lf 614467) (lf 7584194609) (lf 119857371365406))) (node (node (node (lf 13355835527) (lf 12885729344) (lf 13355835527) (lf 13355835527)) (lf 3020251149) (lf 1008921229187940496) (lf 3522833)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 133603213615283) (lf 68725987057749) (lf 3162451)) (node (lf 50031738740763) (lf 846779546229620890) (lf 132506789404841) (lf 123154966773776)) (node (lf 123705863938201) (lf 15503777927) (lf 1666395641519816754) (lf 12886237248))) (node (node (node (lf 2885902347) (lf 16912449603) (lf 2885902347) (lf 2885902347)) (lf 3288719399) (lf 7852433429) (lf 3522847)) (node (lf 14161240211) (lf 12685090997) (lf 139103322218701) (lf 3162467)) (node (lf 1286173) (lf 139100906021021) (lf 129758144512202) (lf 123155503644696)) (node (lf 1859747) (lf 1663051) (lf 139104933028083) (lf 16912449571))) (node (node (node (lf 774704907479523466) (lf 133055537627226) (lf 774704907479523466) (lf 774704907479523466)) (lf 35737416622097) (lf 1745049) (lf 3326259)) (node (lf 30238650327047) (lf 1515577) (lf 15101304993) (lf 3424627)) (node (lf 17044242358287) (lf 1532063) (lf 132507057627309) (lf 119857237147676)) (node (lf 127005875314855) (lf 7315628109) (lf 1693419988130267192) (lf 138550143057966)))) (node (node (node (node (lf 89070240874630) (lf 12483076154) (lf 89070240874630) (lf 89070240874630)) (lf 1400875) (lf 53331750412305) (lf 3162371)) (node (node (lf 44533509398537) (lf 16912449637) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607889) (lf 121510733439131) (lf 3547567)) (node (lf 101715094446217) (lf 136902151184537) (lf 128108608643271) (lf 3383707)) (node (lf 35736342732817) (lf 696397) (lf 132507057856721) (lf 128653464518686))) (node (node (node (lf 13745036271623) (lf 131954281152576) (lf 13745036271623) (lf 13745036271623)) (lf 7315365933) (lf 12470404363979179180050) (lf 3375385)) (node (node (lf 3422740499) (lf 138555109113976) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 68725987057693) (lf 3359067)) (node (lf 120407194837147) (lf 35738222026781) (lf 136905372803241) (lf 133050571571216)) (node (lf 106113677861009) (lf 7047094345) (lf 134156727894194) (lf 15033172003))) (node (node (node (lf 10403045515) (lf 1876046) (lf 10403045515) (lf 10403045515)) (lf 3154436111) (lf 1810645) (lf 3260709)) (node (lf 46731190542357) (lf 16443154581) (lf 139103053652125) (lf 3228009)) (node (lf 103914386186389) (lf 139101174472877) (lf 1062978719843958954) (lf 131951596797976)) (node (lf 1482915) (lf 99740291179273090748661770) (lf 139104664576181) (lf 105564793733166))) (node (node (node (lf 25840603766799) (lf 15369764960) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 2040009) (lf 3506487)) (node (lf 10268893319) (lf 35737953558553) (lf 106993846205060452603936802) (lf 3342709)) (node (lf 1288046537603203086) (lf 864793395251757214) (lf 925799) (lf 128653330300956)) (node (lf 127005875298439) (lf 13758980237) (lf 16712114409) (lf 12214452278)))) (node (node (node (node (lf 1543626759) (lf 131953878499386) (lf 1543626759) (lf 1543626759)) (lf 129205167038635) (lf 101553901283135817486237712) (lf 3293443)) (node (node (lf 97316510998665) (lf 133056342933606) (lf 97316510998665) (lf 97316510998665)) (lf 63225878454323) (lf 120960977551514) (lf 3260741)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 127558852821158) (lf 10939924496)) (node (lf 53328528744465) (lf 1876169) (lf 132506990739632) (lf 138549069316126))) (node (node (node (lf 92919001391241) (lf 639043) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 133605361361107) (lf 3244315)) (node (lf 10134659219) (lf 3825639475) (lf 123709890977949) (lf 3539291)) (node (lf 120407194820755) (lf 68723839311925) (lf 9150666052578913616040) (lf 86871619387416)) (node (lf 1335331) (lf 14027399367) (lf 2007157) (lf 15436374118))) (node (node (node (lf 13624369291) (lf 16241279054) (lf 13624369291) (lf 13624369291)) (lf 11879702695) (lf 16443416725) (lf 3309863)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 9298167940976811278492) (lf 3244397)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 139104396091627) (lf 86871887822876)) (node (lf 1482925) (lf 129207314768011) (lf 139104664330421) (lf 123156980039726))) (node (node (node (lf 43432789794827) (lf 133055940280416) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849709) (lf 15101239449) (lf 3440955)) (node (lf 10671546503) (lf 66524816023605) (lf 1089999767986790562) (lf 3424633)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 876623) (lf 138548935098396)) (node (lf 7046766631) (lf 14832738445) (lf 1711436585663037532) (lf 15369420854))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136351656640566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 5302214671) (lf 139104664527037)) (node (node (lf 96216999387275) (lf 15704342629) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849681) (lf 16711753881) (lf 3350935)) (node (lf 31337759285257) (lf 136902151184567) (lf 1876195) (lf 3219847)) (node (lf 53328528793625) (lf 106115557171377) (lf 13503521123394619293742) (lf 105563719991326))) (node (node (node (lf 11208302727) (lf 12885540928) (lf 11208302727) (lf 11208302727)) (lf 6862972516324592599178) (lf 123709085524113) (lf 3547567)) (node (node (lf 7674638256168252850316) (lf 136355146301546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 92487031301390908245950482) (lf 68725987057755) (lf 3359055)) (node (lf 32437673615379) (lf 103916399648939) (lf 108807456308923179341512744) (lf 9664225296)) (node (lf 123708011454623) (lf 56630151028807) (lf 1990771) (lf 12482723875))) (node (node (node (lf 1812062219) (lf 15704342595) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 1089990970819895442) (lf 3440927)) (node (lf 12013723795) (lf 12416622771) (lf 139103053766813) (lf 3490145)) (node (lf 8043618172539944263826) (lf 139101174472891) (lf 7181262891) (lf 10201096216)) (node (lf 1368227) (lf 1908937) (lf 112434528969722038816768052) (lf 16241680498))) (node (node (node (lf 112710479093899) (lf 126458467762266) (lf 112710479093899) (lf 112710479093899)) (lf 1450033) (lf 14094483606) (lf 3162419)) (node (lf 17044108140563) (lf 100617327796375) (lf 1585320401323032608) (lf 3482023)) (node (lf 8117414157133615890572) (lf 1581215) (lf 130307900154029) (lf 105563585773596)) (node (lf 30239724216359) (lf 7315497035) (lf 9298276040562678857908) (lf 131953073193006)))) (node (node (node (node (lf 1204363) (lf 12482887738) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 53331750412361) (lf 139104597278908)) (node (node (lf 711647915559436422) (lf 16242221170) (lf 711647915559436422) (lf 711647915559436422)) (lf 106114751733905) (lf 1558296054712647706) (lf 3473729)) (node (lf 84122774184073) (lf 136902151184565) (lf 1892455) (lf 3441021)) (node (lf 18143888220177) (lf 680003) (lf 7584161873) (lf 123155906297886))) (node (node (node (lf 11208417415) (lf 15369502784) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 1728595) (lf 3178773)) (node (node (lf 1812111379) (lf 138554572243056) (lf 1812111379) (lf 1812111379)) (lf 133602810945683) (lf 53332555767837) (lf 3277139)) (node (lf 85232590957988797898440714) (lf 1548349) (lf 136904835915977) (lf 15369109520)) (node (lf 106113677893777) (lf 126457260597382) (lf 1666395641519685682) (lf 639011))) (node (node (node (lf 9597722763) (lf 14630469710) (lf 9597722763) (lf 9597722763)) (lf 3288719375) (lf 1745107) (lf 3178789)) (node (lf 14161436819) (lf 16443187381) (lf 123709890863261) (lf 3309923)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 129758144512170) (lf 15369175064)) (node (lf 434221) (lf 50033081294923) (lf 136905641320661) (lf 16912769148))) (node (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 1843401) (lf 3359031)) (node (lf 100615582834835) (lf 35737953558581) (lf 15101206689) (lf 3506547)) (node (lf 1288047087694594070) (lf 1499311) (lf 9298226494919463764140) (lf 123155772080156)) (node (lf 127004935774343) (lf 14027432139) (lf 206716307144760) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 15369453626) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 62127843434513) (lf 3187075)) (node (node (lf 82209907429036952849072140) (lf 16913309820) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7084346957107568115856) (lf 120960977617098) (lf 3178821)) (node (lf 10268876937) (lf 7084382990303170461848) (lf 128108608643239) (lf 83572547584016)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 132507057856689) (lf 131951999451166))) (node (node (node (lf 40133852274697) (lf 133053792796736) (lf 40133852274697) (lf 40133852274697)) (lf 7315234829) (lf 14698586323) (lf 3424537)) (node (lf 5570224147) (lf 6863008549520194945170) (lf 123709890978005) (lf 3391835)) (node (lf 120407060603027) (lf 68723839311931) (lf 132506789159081) (lf 136349106503696)) (node (lf 123705863905425) (lf 5436416009) (lf 134156727763122) (lf 15033720928))) (node (node (node (lf 11476787339) (lf 15435874382) (lf 11476787339) (lf 11476787339)) (lf 11142049619144025096206) (lf 2007253) (lf 3309861)) (node (lf 10182981059645553156114) (lf 9002857885867424759956) (lf 9298167940976811344076) (lf 3309929)) (node (lf 103914386186381) (lf 139101174472861) (lf 129207784521898) (lf 133051108442136)) (node (lf 1417385) (lf 129207314784459) (lf 134706483601589) (lf 11677491246))) (node (node (node (lf 43432789811215) (lf 126458870415456) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446953) (lf 1646745) (lf 3522871)) (node (lf 12282175639) (lf 66524816023607) (lf 133606435250403) (lf 3252619)) (node (lf 720663361889681550) (lf 1581121) (lf 925775) (lf 131951865233436)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 136905641238713) (lf 119858981978166)))) (node (node (node (node (lf 2617368583) (lf 133053390143546) (lf 2617368583) (lf 2617368583)) (lf 129204227498123) (lf 132506252353741) (lf 3326211)) (node (node (lf 97317584773261) (lf 136354877866086) (lf 97317584773261) (lf 97317584773261)) (lf 63225878470707) (lf 120410617757850) (lf 3293509)) (node (lf 1269787) (lf 1414163272303001626) (lf 127558852591782) (lf 95667175669776)) (node (lf 53330676293657) (lf 1745101) (lf 1085497268139327664) (lf 11677319203))) (node (node (node (lf 110511187435657) (lf 14630469699) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 16309248211) (lf 3375389)) (node (lf 10403094675) (lf 4094074931) (lf 139103053766869) (lf 3318163)) (node (lf 120407194820747) (lf 68723839311917) (lf 1925227) (lf 95667712540696)) (node (lf 319523) (lf 1646791) (lf 68727597867123) (lf 15704342563))) (node (node (node (lf 13624500363) (lf 16643981390) (lf 13624500363) (lf 13624500363)) (lf 11879702671) (lf 1728711) (lf 3244331)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 9298154428528259072156) (lf 3309933)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 132507057873101) (lf 10940022812)) (node (lf 1876141) (lf 119860459298954) (lf 9298276040563618513108) (lf 11677769774))) (node (node (node (lf 25840603750407) (lf 136354475212896) (lf 25840603750407) (lf 25840603750407)) (lf 97318524493969) (lf 16711852185) (lf 3473723)) (node (lf 12282224791) (lf 66524816023577) (lf 827491) (lf 3449251)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 876591) (lf 10940039198)) (node (lf 3825606697) (lf 15906480269) (lf 1711436585663037500) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 138550679928886) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 12322785372643846045710) (lf 139104127525053)) (node (node (lf 87420906365063) (lf 15705350250) (lf 87420906365063) (lf 87420906365063)) (lf 106114751766673) (lf 1117015867118911640) (lf 3375425)) (node (lf 10330428900450345598996) (lf 101717107875993) (lf 1908965) (lf 3375485)) (node (lf 35736342749201) (lf 869298094524989600) (lf 1974385) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 119859653066816) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 132505178546321) (lf 3178765)) (node (node (lf 7674638256168252850312) (lf 138554169589866) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92487031319405306755432466) (lf 53332555816989) (lf 3457359)) (node (lf 32437673615371) (lf 12550824107) (lf 136905372803303) (lf 9664315408)) (node (lf 88521223381137) (lf 43435608825863) (lf 64329148424243) (lf 12483584058))) (node (node (node (lf 2885804043) (lf 16107044931) (lf 2885804043) (lf 2885804043)) (lf 1433647) (lf 7852433491) (lf 3473695)) (node (lf 14161207443) (lf 12685058227) (lf 139103322218709) (lf 3514795)) (node (lf 8043618172539944263818) (lf 139100906021045) (lf 130307900334283) (lf 10201186328)) (node (lf 1400995) (lf 1646729) (lf 112434676543674628493180980) (lf 16643981347))) (node (node (node (lf 95118293082253) (lf 128657491050586) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 1843413) (lf 3277107)) (node (lf 30238650343447) (lf 12282290327) (lf 193520556703776) (lf 3359091)) (node (lf 1302559) (lf 1532087) (lf 139104396091597) (lf 10469531676)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 2039929) (lf 133052584837166)))) (node (node (node (node (lf 1335435) (lf 119859250413626) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 62127843434569) (lf 139104060407996)) (node (node (lf 783713206178758790) (lf 16643981413) (lf 783713206178758790) (lf 783713206178758790)) (lf 132504104607913) (lf 1558296054712582170) (lf 3506497)) (node (lf 101715094462613) (lf 106115288604825) (lf 7047274595) (lf 3506557)) (node (lf 35736342732825) (lf 811075) (lf 7584161841) (lf 15369224222))) (node (node (node (lf 13355901063) (lf 126456722931776) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 63228026200147) (lf 3227925)) (node (node (lf 3422724115) (lf 136355683172466) (lf 3422724115) (lf 3422724115)) (lf 133603213631667) (lf 68725987057741) (lf 3293523)) (node (lf 87421711769747) (lf 35738222026805) (lf 136904835915945) (lf 128652524994576)) (node (lf 123705863938193) (lf 1646665) (lf 1666395090623021106) (lf 1335374))) (node (node (node (lf 10403029131) (lf 15033172046) (lf 10403029131) (lf 10403029131)) (lf 3154468903) (lf 14832804051) (lf 3195173)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 139103322218653) (lf 3342691)) (node (lf 85837127663781805736280076) (lf 139101174472885) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 136905641320629) (lf 100067235512366))) (node (node (node (lf 17043571204107) (lf 138553095848026) (lf 17043571204107) (lf 17043571204107)) (lf 35737416605713) (lf 2040033) (lf 3408183)) (node (lf 10268893331) (lf 66524279136309) (lf 123709823778976) (lf 3539315)) (node (lf 1288047087694594062) (lf 1499295) (lf 9298240007367613317292) (lf 15369207836)) (node (lf 127005875364007) (lf 14832738507) (lf 206716307046456) (lf 105565330604086)))) (node (node (node (node (lf 1006706695) (lf 126456320278586) (lf 1006706695) (lf 1006706695)) (lf 90068884478223274941366282) (lf 53331750363153) (lf 3227907)) (node (node (lf 82209907429036952849072136) (lf 128658296356966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1466419) (lf 990912328639266970) (lf 3195205)) (node (lf 12416393365) (lf 1531963) (lf 128108608413863) (lf 85771570872336)) (node (lf 53330676293661) (lf 1679561) (lf 132507057660081) (lf 133051511095326))) (node (node (node (lf 40134926082057) (lf 136352327729216) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 16309199059) (lf 3490073)) (node (lf 3422773267) (lf 8929061901273753084066) (lf 123709890977997) (lf 3440987)) (node (lf 120407060603019) (lf 68723570860077) (lf 8855486620552901755048) (lf 138548129792016)) (node (lf 123708011454617) (lf 7047028745) (lf 1099011914909499570) (lf 1876131))) (node (node (node (lf 13624270987) (lf 15704342606) (lf 13624270987) (lf 13624270987)) (lf 97318524510375) (lf 16443482325) (lf 3326245)) (node (lf 86321931657363) (lf 1499191) (lf 8265136760400524181660) (lf 3342697)) (node (lf 103914386137229) (lf 139100905971869) (lf 1941613) (lf 136349643374616)) (node (lf 1482921) (lf 120410282221707) (lf 139104933028053) (lf 11677581358))) (node (node (node (lf 43433863553039) (lf 128657893703776) (lf 43433863553039) (lf 43433863553039)) (lf 91882494582086001678942224) (lf 2039961) (lf 3359035)) (node (lf 10671546515) (lf 66524279136297) (lf 1053968771944571042) (lf 3375481)) (node (lf 1318945) (lf 35738222010417) (lf 925743) (lf 133051376877596)) (node (lf 1384489) (lf 15906513101) (lf 136905574121656) (lf 123157516910646)))) (node (node (node (node (lf 2617434119) (lf 136351925076026) (lf 2617434119) (lf 2617434119)) (lf 129205167055019) (lf 123709085556881) (lf 3350935)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225610002451) (lf 1810525) (lf 3342661)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 127008761233574) (lf 100065222246416)) (node (lf 53330676293649) (lf 1876173) (lf 132506990543024) (lf 11678277678))) (node (node (node (lf 900812294652502150) (lf 15033172035) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906250925) (lf 14698569875) (lf 3391773)) (node (lf 12013707411) (lf 7852171315) (lf 121510733455517) (lf 3375457)) (node (lf 120409073868947) (lf 68723839311901) (lf 7315742795) (lf 100065759117336)) (node (lf 352291) (lf 15638012103) (lf 66528306159701) (lf 15704809578))) (node (node (node (lf 9887797121271134789642) (lf 16912449614) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11745452199) (lf 1728663) (lf 3309867)) (node (lf 954862087250813074) (lf 1396146674501730326) (lf 1843297) (lf 3342701)) (node (lf 8117414157133615939732) (lf 1581243) (lf 132507057873069) (lf 95667980976156)) (node (lf 1876149) (lf 128656552321162) (lf 9298276040563618513076) (lf 15369355310))) (node (node (node (lf 43432789794823) (lf 138553498501216) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849705) (lf 16711950537) (lf 3506491)) (node (lf 12282159239) (lf 66524279021593) (lf 860261) (lf 3506553)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 843855) (lf 95668115193886)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 1711436585662906428) (lf 128655075131446))))) (node (node (node (node (node (lf 1204359) (lf 105565599039546) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 1712209) (lf 139104597410012)) (node (node (lf 96216999387271) (lf 16107044965) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607917) (lf 1794139) (lf 3408193)) (node (lf 10330428896601853558792) (lf 136901614297257) (lf 1941733) (lf 3391869)) (node (lf 53328528793617) (lf 581699) (lf 7584194665) (lf 10603839518))) (node (node (node (lf 11208351879) (lf 123158187999296) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 132506252353681) (lf 3457297)) (node (node (lf 7674638256168252833928) (lf 133057014022256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602945179827) (lf 68725718605853) (lf 3244369)) (node (lf 50029859659787) (lf 12550758555) (lf 132506789404873) (lf 119856431841296)) (node (lf 106113677893785) (lf 15503794375) (lf 1666395641519816786) (lf 12885426211))) (node (node (node (lf 5033287691) (lf 16643981379) (lf 5033287691) (lf 5033287691)) (lf 3288719403) (lf 6241820693) (lf 3490079)) (node (lf 12013756563) (lf 16443154611) (lf 123709890928797) (lf 3539297)) (node (lf 8043618172539877081226) (lf 139100906021037) (lf 130307900137643) (lf 119856968712216)) (node (lf 1466531) (lf 15638012041) (lf 112434676557187076642734132) (lf 16644333688))) (node (node (node (lf 112710479126669) (lf 131956025983066) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 2040021) (lf 3309875)) (node (lf 30238650327059) (lf 828762948696850582) (lf 15101305041) (lf 3391859)) (node (lf 18144022454295) (lf 1532079) (lf 139104396091565) (lf 10469621788)) (node (lf 127005338443943) (lf 7315529805) (lf 206716307144808) (lf 136351119769646)))) (node (node (node (node (lf 1335443) (lf 123157785346106) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 62128917192783) (lf 1139544861982818492)) (node (node (lf 1187857) (lf 16644874360) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 121510733439179) (lf 3522881)) (node (lf 101715094462601) (lf 136902151184553) (lf 7047274535) (lf 3539325)) (node (lf 53328528777241) (lf 630857) (lf 7583965233) (lf 126454441230366))) (node (node (node (lf 13356032135) (lf 128655746220096) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 63228026183699) (lf 3277077)) (node (node (lf 1812127763) (lf 138554706460786) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 53332555702301) (lf 3342675)) (node (lf 87421711769739) (lf 35738222026797) (lf 136905372803273) (lf 131951059927056)) (node (lf 123708011454621) (lf 4899528713) (lf 134156727894226) (lf 14631067738))) (node (node (node (lf 13624254603) (lf 827470) (lf 13624254603) (lf 13624254603)) (lf 3154468879) (lf 16443416787) (lf 3227941)) (node (lf 29139004497941) (lf 16443220149) (lf 139103053717661) (lf 3211625)) (node (lf 88521223397517) (lf 106115557073053) (lf 129758144315562) (lf 128653061865496)) (node (lf 1384611) (lf 50033081278475) (lf 139104664576213) (lf 102266258800686))) (node (node (node (lf 17043571204103) (lf 15033213024) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446957) (lf 1843353) (lf 3424567)) (node (lf 10671562903) (lf 35737953558569) (lf 1859683) (lf 3309941)) (node (lf 1288047087694561294) (lf 1433759) (lf 925803) (lf 126454307012636)) (node (lf 127005338427527) (lf 15906480331) (lf 1693419988130267192) (lf 12214362166)))) (node (node (node (node (lf 2617319431) (lf 128655343566906) (lf 2617319431) (lf 2617319431)) (lf 129204361732267) (lf 62128917192721) (lf 3260675)) (node (node (lf 97316511015053) (lf 131956831289446) (lf 97316511015053) (lf 97316511015053)) (lf 63225610018867) (lf 120960977617050) (lf 3227973)) (node (lf 12416393353) (lf 32439015923739) (lf 127558852821190) (lf 86871082516496)) (node (lf 35736342700049) (lf 1745097) (lf 132506990739664) (lf 136350046027806))) (node (node (node (lf 84122371432583) (lf 138551351017536) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 14295916691) (lf 3522841)) (node (lf 5570453523) (lf 8929061901273685835922) (lf 139103322218715) (lf 3490139)) (node (lf 120409073885339) (lf 68723570860061) (lf 9150634525732254580904) (lf 85772107743256)) (node (lf 123708011454609) (lf 12101532530700077023240) (lf 133605831098546) (lf 15435874339))) (node (node (node (lf 11476885643) (lf 16107044942) (lf 11476885643) (lf 11476885643)) (lf 11879702699) (lf 14832803989) (lf 3162407)) (node (lf 117108525670547) (lf 31339772796951) (lf 9298167940976811344028) (lf 3178861)) (node (lf 121508719730837) (lf 139100905906333) (lf 110016382146554406048989228) (lf 138548666662936)) (node (lf 1876137) (lf 129206375243915) (lf 139104933028021) (lf 119858445107246))) (node (node (node (lf 25840603750411) (lf 131956428636256) (lf 25840603750411) (lf 25840603750411)) (lf 97318524526737) (lf 16711950549) (lf 3391803)) (node (lf 12282159251) (lf 66524279136281) (lf 1089997568963535010) (lf 3408249)) (node (lf 18144022470681) (lf 1441187618913452080) (lf 876647) (lf 136349911810076)) (node (lf 3288670247) (lf 15906611405) (lf 2072701) (lf 12214640694)))) (node (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (lf 129204361715851) (lf 132505178579089) (lf 3449251)) (node (node (lf 7674566190327676371080) (lf 131957099724906) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878437907) (lf 53332555817045) (lf 3375433)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 1908841) (lf 102264245534736)) (node (lf 88521357631633) (lf 1876181) (lf 132506722107568) (lf 12214255651))) (node (node (node (lf 1138699) (lf 827459) (lf 1138699) (lf 1138699)) (lf 12684992653) (lf 16309182611) (lf 3359007)) (node (lf 14161191059) (lf 4094107701) (lf 139103053766861) (lf 3408225)) (node (lf 120409073868939) (lf 95509714816837451367415836) (lf 7315742763) (lf 102264782405656)) (node (lf 417827) (lf 1712329) (lf 66528306159669) (lf 16107044899))) (node (node (node (lf 86321394720907) (lf 123159932829786) (lf 86321394720907) (lf 86321394720907)) (lf 11745452175) (lf 1630359) (lf 3359023)) (node (lf 954862087519248530) (lf 1396146124410372118) (lf 193520556802128) (lf 3285391)) (node (lf 8117414157133615939724) (lf 1581239) (lf 139104127639757) (lf 100066027552796)) (node (lf 1026919682631073954) (lf 128657491845258) (lf 9150688575524852891828) (lf 126455514972206))) (node (node (node (lf 43433863667727) (lf 15435874405) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783057) (lf 15101141145) (lf 3522875)) (node (lf 6715326495144419672198) (lf 101717107974297) (lf 893029) (lf 3539321)) (node (lf 18144022437905) (lf 12953559201) (lf 843823) (lf 100066161770526)) (node (lf 7046897705) (lf 5436465227) (lf 1711436585126035516) (lf 131953610063926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ce454857310b5 0x22d62b8857310a5 0x1f7a45bc3bf0741 0x1f8a45cc8970aea) (w 0x22e645c85710afe 0x1a1431fc7110c7d 0x1a1245ec16b1177 0x4a40b548bf8e22)) (q (w 0x1a3e311868e9183 0x188434648c386fa 0x1be2462c64706fa 0x232634488c78df6) (w 0x23361be88cb8bd2 0x145a467c3bf0909 0x11cc1d048d189e6 0x197e388865e91a7))) (q (q (w 0x1be637c86fb0d81 0x235e2f588d589ca 0x1af246cc18909c9 0x1c4437a48db8c7e) (w 0x237e388867491bb 0x23241be48e18d7a 0x19aa472c5eb11c7 0x80c29c48dd91ba)) (q (w 0x23a621d849291cf 0x16da475c3eb116d 0x188c32448ed818e 0x219c25287728c93) (w 0x23c6198877291df 0x1ca2479c12902d9 0x4247ac189030a 0x198a47bc1c70562)))) (q (q (q (w 0xbcc16c46638e02 0x23ee16585e291f3 0x23f60c180e502dd 0x1a12161c2c30565) (w 0xde418c88ff91be 0x165a480c1890666 0x1bcc31649038ab2 0x241622588ea8c5b)) (q (w 0x241e24c849709da 0x5ba484c5c90b65 0x1afa485c37b1176 0x1df2486c7070e12) (w 0x1b0a487c36306c2 0x244634686c38d8a 0x24561bd891389c6 0x19ba352c6e30d49))) (q (q (w 0x236c271461f8c3e 0x1c1c38486868cdf 0x246638886b0922f 0x188433e491b8d7a) (w 0x19de3848676923b 0x247435b491f8c82 0x1ebe3d78010923b 0x42490c9190e09)) (q (w 0x1ea400849238f96 0x1ece3d980108f53 0xe823d2c7a50021 0x234a492c4c9098a) (w 0x24441bd492788d2 0x14241ac86089253 0x24ae0ed81dd0a0e 0x50e0a2800b0285))))) (q (q (q (q (w 0x5161d087b50021 0xb72335c7110cd5 0x23242f547b591ba 0x24b6335868491bb) (w 0xa5418d492f85ba 0xb7431086709263 0x142430349338c8e 0x187c32149358a0e)) (q (w 0x1e863d08010926f 0x1c1a49cc4bf0741 0x188432347078e12 0x209c179887a8c43) (w 0x1a4c1c946478fea 0x141c28486089277 0x224c3e581de927b 0x1e4c2b987868f97))) (q (q (w 0x15d42bf8522927f 0x20c42b988229283 0x73430e86549287 0x87610e854e8c3b) (w 0x152a32ac5c90b61 0x1c44351494589e6 0x251e21089248d47 0x146a359c7090d65)) (q (w 0x1f8a4a4c1e70a52 0x37a4a5c7df0a4a 0x37e166845702ae 0x55e3c7857d0f0d) (w 0x25363c385790f21 0x253e19983310ef1 0x25463ae833d0fd1 0x254e3b8833d1149)))) (q (q (q (w 0x1f444aac5811045 0x2566462816e92af 0x424adc79d0021 0x14242d747ad8f5a) (w 0x80c2cf495d8a06 0xf0429b495f8402 0x17d24b0c59d0b32 0x167a4b1c5050a12)) (q (w 0x1f8a4b2c3bf0786 0x1f824b3c89f0af6 0x259e4b385750ade 0x25a602c854f09f1) (w 0x25ae11b82410a9d 0x25b619b82130639 0x19e4374c6fb0dd1 0x1b9638886e492df))) (q (q (w 0xe824b8c91706f1 0x1c2433649738866 0x141c2b549758dce 0x25e6380861092ef) (w 0x25ee0e680030c96 0x1b9a2dec5bd0bd5 0x98c2ce46e78e12 0x228c179882e92fb)) (q (w 0x184c308800292ff 0x184e2dd85aa8c23 0x1d524c0c1390f65 0xde24c1c2f105e6) (w 0x23fc18e498591fe 0x1f3417987d0930f 0x262e17887ea9313 0x17fa311c6230cfd)))))) (q (q (q (q (q (w 0xbdc2f5467f8aaa 0x72428184f6931b 0x263e46f870489ef 0x264602b80590aa5) (w 0x16642ce83c10851 0x2656179837c9327 0x16a24cbc5590a95 0x181a4ccc6090b72)) (q (w 0xbcc3c1499b8ab2 0x267e14d85ac933b 0x124c49cc4bb1271 0x268e22985de9343) (w 0x269630682cf0c0d 0x2724d3c29b0635 0x149c2cb49a98516 0x26b62aa85969357))) (q (q (w 0x1aa24d7c4550c19 0x16ec42e46a98e02 0x26ce17b88349363 0x126a4dac4650741) (w 0x12d41d049b78876 0x26ee25a84929373 0x17a24dec3370ec5 0xbc23147b58f6a)) (q (w 0x11441d049bf8056 0x270e1f983bf1383 0x125a1d5c3bb0755 0x82429b49c587da) (w 0xe824e3c5970b3a 0x11ac1d049c988a6 0x114424b49cb88ca 0x11f41d049cd8742)))) (q (q (q (w 0x27461dd83a0939f 0x26e24e9c55512f9 0x25e434944b38966 0x42349c3930006) (w 0x10841d041cf839e 0x26e6229860692f3 0x27563e682f10e75 0x138227ac50309e9)) (q (w 0xe6c26c49d79252 0x11542d744d789ae 0x276621c849709b3 0x118a4edc4b9092d) (w 0x236c27049dd8776 0x271424d49df82d6 0xc6c48f816c938b 0x13b24f0c333030a))) (q (q (w 0x1a4a4f1c1b7083a 0x146a1e5c3cb079e 0x16ba1e7c3c10772 0x90430349e589e6) (w 0x124c02c83dc93cf 0x24dc0b743dd892e 0xcf41bc49e985b6 0x237646e837893d7)) (q (w 0x16622b5c3f70ad5 0x14942cf49ed851a 0x11fc23c83a093df 0x98c28f859e93e3) (w 0x273a4fac5ed13e7 0x106c4bc49cf88ee 0x165c11e856a92f3 0x236c272456b8b3e))))) (q (q (q (q (w 0x10444fcc16d13ef 0x4740b549fb80e6 0xe8421983da93fb 0x1c4c0bc873693ff) (w 0x28c00f803c9403 0x128c246401f814e 0x122c48d84e09407 0x186c34186a0940b)) (q (w 0x15221e8c00307a2 0x24dc16d46a18abe 0x27dc0b5493782d6 0x7a4294851893ef) (w 0x282620584e4940f 0xe4a505c6bf09c1 0xdc08c469d8d3a 0x245e48b85fe941b))) (q (q (w 0x1f3a507c90f0fa1 0x1f7a508c7d10666 0x88447b4a138afa 0xacc0058222942b) (w 0x286650987d4942f 0x27aa50dc4530b5d 0x19ca4f5c6c70d1e 0xda450846738d22)) (q (w 0xc6a508c77d121e 0x13cc50d4a1d866e 0x236c0b64a1f9432 0x156c45c48db89c6) (w 0x28863ee8a1f0742 0xbc0f48a15142d 0x178c29685170a32 0x16dc2a982c703be)))) (q (q (q (w 0x158c51084f30b5e 0x287c1d083ef0abe 0xe822b1c7dd0f3a 0x1bba50bc55b086a) (w 0xe4c2e2869b0d76 0x14b40f485188b8b 0x173415385b08ddf 0x1f8c2b987d49443)) (q (w 0x1a5e34b83929447 0x239e28b88e70a39 0x158c3ee8a171445 0xbdc0da873a8ac7) (w 0x284250bc7cd1312 0x17243034a258252 0x1f3c094831e944f 0x26ee1e989ba9453))) (q (q (w 0xe4a515c5b90bf9 0xf4c249469b8d36 0x16dc16385e2945b 0x1be42f34a2f8b5e) (w 0x12742dc84df1463 0x283a519c60d0c12 0x1c6a507c1830336 0x6240c387d10522)) (q (w 0x28de36286b6946b 0x1df209fc13f0935 0x1ac251cc7cf06d2 0xc9451446b1917e) (w 0xc6245fc2950422 0xc9445f87cf1422 0x28e245fc2950422 0x181a514c11f0242))))))) (q (q (q (q (q (q (w 0x238418d4a398976 0x27ac27048e189c2 0x152402d83da93d7 0x23241bc4a3b8a96) (w 0x181a51fc5ed147b 0x28fa520c5cf098a 0x28fe3e88989032a 0x88a521c9250c0d)) (q (w 0x28ba522c323046e 0xe841f6860d08da 0x16c52287dd1436 0x251427985b70a92) (w 0x286e3ce85631432 0x1adc2fe8a251405 0x19f438886c50e0a 0xc9445f87cf0cea))) (q (q (w 0x1f5c30687e90946 0x287c1d083d307da 0x16e43ee8a1b0fb2 0x16c52283c90b5e) (w 0x251427985b70a92 0x19d63ce85631432 0x5b235bc5250b2d 0x28a43ae471180e6)) (q (w 0x72427a479d8916 0x7ce0e181f289eb 0x177a2edc5090bb5 0x14242f045df8a12) (w 0x13e60e484f88bc3 0xada111c1c50445 0x14242ee42b7838e 0xad60e382b48bbb)))) (q (q (q (w 0x23ea159c1c70565 0x14242f148bf8a12 0x14d628285348bc7 0x15b229cc5050a71) (w 0x141429b456d8a0e 0xb0e0e382c28a6f 0x291247dc5091345 0x6f410a49a3838e)) (q (w 0x148e27e8522842b 0x170a2e3c5010b8d 0x6fc15245018a02 0xa8e0df82a2854b) (w 0x155a150c1bf0541 0xe2c218455789fe 0x6ee0dd81e48863 0x25020e0c1c109e1))) (q (q (w 0xe241e841e589fa 0x13c60e4896887a3 0xa1e5c3890795 0x186c00145c38c32) (w 0x185630a80028c33 0x732001c6170005 0x19340e646178c96 0x192e32781cc8c37)) (q (w 0x732326c6510399 0x1a541c941cd8ca6 0xe4e34c83928c9f 0x160a1dbc69f076d) (w 0x1c2431e45838dc2 0x18ce37d86328c7b 0x18d2313c6e30c4d 0x1a4431446358d8a))))) (q (q (q (q (w 0x18de34886368c53 0x195a328c7010d91 0x1c0c30d46538e02 0x193e381864e8c37) (w 0x185232bc6f30da1 0x1bcc32546158de6 0x1a4637986968c97 0x1932001c6df0005)) (q (w 0x1b7c1c9464d8dbe 0x1a5635d86ac8727 0x1a6a2e1c6bb0b85 0x1a0c33446978d76) (w 0x186634186188cd3 0x420e1c1c30021 0x72400841d183a2 0x6e60dc80108393))) (q (q (w 0x420e2c1c50021 0x1dec00841c7838e 0x1a663dc80108d07 0x4234dc7c30021) (w 0x1d6c008469f8f82 0x1aee3e380108d5b 0x42362c7bd0021 0x240ef40118e32)) (q (w 0x3600681de8013 0x702007c00f03bd 0x13e20e0c4fb071a 0x15c27841df8a06) (w 0x13e60c389fa89e3 0x13ee24e84cb0f39 0xe82364c2870445 0x7c415946d18896)))) (q (q (q (w 0x88c28e81d90dbf 0x32c0e383250752 0x17a447187d08dc3 0x167450b82630702) (w 0x1474473851f03e2 0x10fc22d81c50a2e 0x16c42dc846d0fce 0x16c27681750dc2)) (q (w 0x251436883ed07d6 0x13cc2a487dd0cea 0x71a368ca190ac6 0x167a371c0cb0752) (w 0x25dc11e81d30a6e 0x1bee0908a1c8de7 0x71a07dc0fb0f99 0x13b2380c00d0012))) (q (q (w 0xcc41bc470387ea 0x1c661fb859c8e13 0xdf23adc5651485 0x15944e3477b85f6) (w 0x1ee6347837a8f3b 0x199a3dec36d0ef9 0x113426c46678b86 0x16c422785b689b3)) (q (w 0x1f0e514848c8f83 0x25da3e3c5790fc1 0x238e2cb859f047a 0x12324a0c7dd1369) (w 0x129c09085ff1242 0x3ec3be4921866e 0x245e48b837a81f7 0x132c20e81ad09d9)))))) (q (q (q (q (q (w 0xdf446485ec92d3 0x165c131851f136b 0x15e43ea49fb8b3a 0x256a368c6d10fc2) (w 0x2866006800f0012 0xa5450dc42b0b65 0x287e292856a943b 0x167c2aa8263122d)) (q (w 0x1f3a48bc5250b2e 0x118a512c333026e 0x10bc1e54a458752 0xc2c1878a18948f) (w 0x5c407d4a498fba 0x123437d84030536 0x1c1432486231232 0xcdc09085fd0e1e))) (q (q (w 0x3ee07085bb0f9e 0x17f437d85a50915 0x293645d83789497 0x394527c29b126d) (w 0x1cec3e68a170f9e 0x6d4487835f06ba 0xd243054a1782ea 0x154c11c856c94a3)) (q (w 0x29562ac87c694a7 0x1d743be811f142d 0x5ba0d1c1af0346 0x1b3c2914a1780e6) (w 0x3ea52cc61b14af 0xf8c1e840fb894e 0x296e2b987e287a3 0x292a52ec5d50c0d)))) (q (q (q (w 0x122a525c4a70242 0x183252fc11f094e 0x106c52d4a61859e 0xb3e16785de94c7) (w 0x165a532c02908c5 0x1ad446385e70a3e 0x16ec52d84fb0d6b 0x1df227dc3f307ee)) (q (w 0x3ec324836902e2 0x179c23186ff01c2 0x123428f85110806 0x28a435a85970a92) (w 0x15e43ef87e30fc2 0x13ec215857d0ae6 0xfb426583f30eba 0x3ee2dd849d07ee))) (q (q (w 0x1f5407d8a6309d9 0x1f9c36887e51282 0x181c167860c81f7 0x2504264870282e3) (w 0x1324368839b02e2 0x1f5c07d87e91282 0xb3e1f6854881f7 0x275a27dc7dd1431)) (q (w 0x174427d4703832a 0x271c2cb899b0a52 0x152c1f583ed0432 0x158c3ee8a3b0a92) (w 0x165c14784289433 0xd5c27d85290b32 0x148a514c5d90736 0x13441d04a6383fe))))) (q (q (q (q (w 0x29a63068a67899e 0x6243ae87d106a6 0x1222535c7dd02fa 0x13cc21585490792) (w 0x8ec3064a6d8cea 0xfac1f682230b3a 0x28642a5854907ae 0x1f8427985631476)) (q (w 0x15cc2bc87df0fc6 0x1f9450cc7d50afa 0x29c652a87e894df 0xb9a4dcc4511371) (w 0xb141a68a3f01e6 0x1f0a079c32b0592 0x28cc2dc83ff0d6a 0x3cc2cb851f0c12))) (q (q (w 0x8d428f852909f6 0x153c2ce85970a26 0xfb41f9875d0a92 0xe840b8848509a2) (w 0x15e43ef87e11372 0x1f742d18a710afa 0x29bc3f487e70fb2 0x1f5c51187e90faa)) (q (w 0x1f0e4dc817081e7 0x127453785a314aa 0x1fa43ea8a2301e6 0x288e0cd837881e7) (w 0x17e42fe82310aad 0x28fe36c85569467 0x29be1d385270a2d 0x179c2fc851f1359)))) (q (q (q (w 0x137423980f2935b 0x233c4d540f3890e 0x137407989b9090a 0x15cc3f187e90ab2) (w 0x15f43ef85790fc2 0x7fc3278a5681e7 0x12242f385eb085a 0x1c143858919118e)) (q (w 0x1a442168488919f 0x28cc2aa86d90d6a 0x102c20488cf0bf2 0x15e42be840707fe) (w 0xe3c51946b58b76 0x187436a86dd0a46 0x17ac11881ff057e 0x231c2fc85fd0bce))) (q (q (w 0x137c35f86c10e0e 0x1f6c07985bb0d6a 0x1f8c3f3879b0fa6 0x3ce2bc857d0ae6) (w 0x28a21c7c1c10b51 0x5c4303860d072e 0x15e43ef87e10ab2 0x12943f4875d0afa)) (q (w 0x1f8c079849d0946 0x3ce26e85a30ae6 0x284c35ac4f314dd 0x1f843f285630dab) (w 0xee42cb45638af2 0xf042cc48cf877a 0xdf43e843c18b3a 0x295e148859e9453)))))))) (q (q (q (q (q (q (q (w 0x1c6c0138023013d 0xea420881750a3a 0x1afc4ad84df09c2 0x1acc1eb83f107d6) (w 0x1f7c2798a6d0a92 0x10d421f83a10afa 0x1f942b187dd0cea 0x1b542b987e301e6)) (q (w 0x3cc2b987e30fca 0x13cc51745638f8e 0x15cc52a87e28dab 0x152252ac4a30fd2) (w 0xf3c50c4a6d89e6 0x14a42cb85990402 0xd5c1aa84fb1426 0x29542b987e30c1a))) (q (q (w 0x12943ae849d090e 0x3cc3f284a30fd2 0x10d42d740f38ac6 0xe8450cc4530ac7) (w 0x29c60f4851a94ab 0x158a539c6b50fc1 0x17442d84a758b9e 0x298c2f54a77854e)) (q (w 0x193c3678a638bce 0x169c05b84308c9f 0x1bd437280b78b52 0x24ec35485bb0c9e) (w 0x10ec35a86748d53 0x1aa436581c08d9f 0xf4c49346a98d2e 0x152253cc7dd0926)))) (q (q (q (w 0x13bc53dc55b07a6 0x10ac21985a70742 0x1394507873b14f2 0x1bd437e86e50d86) (w 0x26fc28d4a798fba 0xf64099895b0752 0x166a4dfc493092e 0x13e411a871b083e)) (q (w 0x4c409b877d0446 0x153c24c80570236 0x10cc1d0855b07a6 0x29e42f3851f137e) (w 0x1d7435483ad0816 0x1f7425884ad0b76 0x1f9424e87d30fb6 0x1f8c2bc87e10d9e))) (q (q (w 0x1f5c2be87df0ae6 0x266c22981708b37 0x12a42cd46a98ab2 0x1f8436786a90fd2) (w 0x15cc2bc87df0fc6 0x3cc3eb87e70afa 0xd2c006459b893a 0x29f61f8809e94f3)) (q (w 0x1f824adc43d12b5 0x15cc2bc87e30d52 0x298c32b86d88d53 0x1ef44c446579466) (w 0x147c2cf8a57146a 0x1c1c46386568f7b 0x195e2dd86bf0d82 0x1ef62f387bd0bd5))))) (q (q (q (q (w 0x28442aa8a350b39 0x1bdc38385fd0bf2 0x1c6c32b84e10f7a 0x101c20584090822) (w 0x2da32bc5bb0fc6 0x1b640e08a330722 0x185c32586950ca2 0x8c40ff82bf039a)) (q (w 0x17f42fc85e70bd6 0x1b043728707118e 0x195c26f86bd0d7e 0x1f943cd87db0b76) (w 0x1f7c2bc87e10d9e 0x7fe3eb87e30afa 0x24e429383bf1205 0x1b3c0ff87e90d52))) (q (q (w 0x15f42bc87df0fc2 0x1f8c3eb87e70fba 0xafe300859683ff 0x3cc2cd857303fd) (w 0x7fe48684e081e7 0xf0c46843918bfa 0x1b6c519459b874e 0x8dc11146018d2e)) (q (w 0x83e01c820e8caf 0xef628e83bd0a31 0x165a34ac3310e05 0xfb451d46a9880e) (w 0x5aa367c4f314da 0xf0c48147038cde 0x25e427647bd877e 0x16cc08d89309313)))) (q (q (q (w 0x11944c44a63892e 0x26c11a806894ff 0x16742a484f1029e 0x156c24c83fd0a9e) (w 0x29fc4e5841b07a6 0x1f6452d80698fba 0x272a04dc7c701e6 0x1f7404d814f896a)) (q (w 0x27ea04dc0f30fb2 0x15e417d87e10ab6 0x13ac4e5846f0e76 0x1f643ee8a7f02ea) (w 0x1f4452d87e701e6 0x13a423580fa9503 0x2a0407987d901f7 0x29cc3ef409b8136))) (q (q (w 0x238a274c57d0af2 0x1b42539c3950a4e 0x3cc3ec809b09d2 0x1a43e3409b94b6) (w 0x26b2034c0f30fb2 0x1f5a274c707118e 0x1f7453f80690346 0x1f6404d87e70fca)) (q (w 0x12d407d406981e6 0x3cc3ec894100d2 0x296c07987d908d6 0x19043598a5e80d3) (w 0x1a423586d08137 0x2492034c0f30fb2 0x15940b840f388d6 0x1f84293890281f7)))))) (q (q (q (q (q (w 0x1f8c2be85790fbe 0x120c1d041a38ae6 0x1cec3ae84c1097a 0x243c3e88a0f032a) (w 0x12f41d047e78fba 0x11c41d049418982 0x10cc24c83d3135b 0x14943ee89bf0262)) (q (w 0xba42dc85f4937f 0x1a3c38383790bfa 0x101c27186c70d7e 0x1d742588917922e) (w 0x26fe3f48525137e 0x2a06325865b0429 0x1f4450889bf1425 0x1a43f4877d121e))) (q (q (w 0x11d439d49bf94b6 0x26fe03489bf141e 0x284c48bc525122d 0x1a44878a110fa2) (w 0x12743f48a5b1423 0x1a2541c7d9137e 0x1f644df8a830fce 0x4c447584988fcf)) (q (w 0x17542eb823b06b2 0x149430685970b32 0xda43ee85591336 0x1a43be890f14b6) (w 0x24524dfc7d71426 0x240c1e0840704c6 0x1f3c1988a5b0ab2 0x14ac3e88369032a)))) (q (q (q (w 0x284c034877d121e 0x127449c84c30eba 0x1f643ee87e7137e 0x24342ff475d8fae) (w 0xbc0f947cf89c6 0x24362b286068fcf 0x1f9e28c87e70a2d 0x145a3aec75d0f8d)) (q (w 0x12642a2891588b6 0x28944a849bf892e 0x5b431f868506f6 0xa443e889bf0236) (w 0x167c38d8263146a 0x101c20084110b2e 0x15cc3f185250fd2 0x25462be87df00d2))) (q (q (w 0x145c28c802f12b5 0x1514482859692b7 0x125c24c83d912b6 0xe82482c5250fba) (w 0x116c233849307a6 0x17d24adc5170776 0x1f44229837d05d2 0x165c131829111d6)) (q (w 0x26fe3ee85450b32 0x28962ad841f0b2d 0x28d42728911137d 0x26b2488c5450b32) (w 0x289448884930896 0x46c4ad84f90e36 0x1f8c2928951120a 0x1f742be85730fbe))))) (q (q (q (q (w 0xe823efc7d900d2 0x2446238890588ce 0x1f7e3eb87df0eb9 0x11ee241847b0741) (w 0x101c2cb83f71221 0x120e03485250fba 0x98c1748a491451 0xe842dc89650bea)) (q (w 0x15541fb855d0bf2 0x2546228849d0fba 0x254245bc3f3116d 0x270c2cb859f146a) (w 0x1b1c35f868f0e0e 0x1f74292848309be 0x284c034849d0fd2 0x25462ad85968907))) (q (q (w 0x1f7c3ec848314b5 0x25ac30644838eba 0x157c1d047df8ac2 0x1b1c3dc87d092b7) (w 0x101c27d84e513da 0x29ac19582630476 0x18342cc85970bae 0x15644cd85250f7a)) (q (w 0x284c0348a5b0f73 0x1d76241875d0fb2 0x1d7449c847100d1 0x120e3eb87dd0906) (w 0x125a3aec33306f1 0xccc1bd47d78266 0x1f414f897a935b 0xde40b6831b0572)))) (q (q (q (w 0xa7e34786490c46 0xae62eb83010be9 0x1a82241c4830f8d 0xd1430546a187a6) (w 0x120a4dfc5d712f7 0x1832241c06908da 0x28d62b08a2986ae 0xa4a524c51f1205)) (q (w 0x15cc4a54a5b846a 0x14442a4494b8afa 0x2a0e4a5806894d7 0x2842542c9791205) (w 0x6642b987e300e6 0x120c25184750e76 0x1043494a1180d2 0x10140498031075e))) (q (q (w 0x10b42178a11012a 0x1f4c3ed8a030912 0x1f7448883e10f36 0x1f9423a873b0332) (w 0x1a8c363862900d2 0x128c26f86bd1232 0x10b452340418906 0x1f744758548875f)) (q (w 0x170405a83ca9423 0xf2e1d785a70b5a 0x122c1e584ef1421 0x2540188033075e) (w 0x246437280410806 0x1b1c35e81990c52 0x107c13184df0e36 0x156c2cb8599080e))))))) (q (q (q (q (q (q (w 0x1e6c3ed85790fc2 0x24442b987e30a4a 0x11d439d84670fba 0x1a43f284830946) (w 0xce19989d68063 0x1f8c48189c30f71 0x2a0c03487dd0ae6 0x1f8a020c0310fd2)) (q (w 0xdf42b982630b32 0x1f8a04ac6c70d1e 0xebe203840f1206 0x2754507809509c9) (w 0x244423a855f0e76 0x1f441d780690fba 0x1043be890f06da 0x1f1c54180310fd2))) (q (q (w 0x2542018ca130fb2 0x11b4018404192f2 0x116c33a403180d2 0x17f204ac8d10776) (w 0xa242d043af92e2 0x120e19989168797 0x124a2e0c0e502d5 0x289a314c3f707de)) (q (w 0x18a44884675897e 0xfcc1d0471b8876 0x252c04a8a128f37 0xc601880690f8e) (w 0x1a6488871b0ce9 0x135204ac0650139 0x172451386090692 0x1c6e2b386088ceb)))) (q (q (q (w 0xe823dcc3371495 0xc43ea47c78ab6 0x1f564e186068063 0x19823ecc2390445) (w 0x182213ac2750c36 0x29741d0461b8ac2 0x250424c46619272 0xe842af81708fb7)) (q (w 0x1afc27486c08fbb 0xdf23f0c4e109d3 0x17f22c6c5ed0b1a 0x1be427047e38b76) (w 0x243e1cb84d48fd3 0x9be13782730c39 0x239a139c3ed1381 0x172c2d749178786))) (q (q (w 0xfbc2cb494b886a 0x1ef44dc83a092a3 0x230c36349718ab2 0x1bce1f786f293ab) (w 0x238a507c2c50565 0x1bcc4e348e392a2 0x254629489ec8de7 0x146a508c5590781)) (q (w 0x11043eb4a1383e2 0x291e22584428faf 0x145a525c2010a35 0x28c42724917922e) (w 0x3ee1cd80fa9463 0x272a52ec12d02e5 0x16ec46e4a8392d2 0x2a261a58158950f))))) (q (q (q (q (w 0x2a2e0cb82fb11c9 0x1f7248ec91d0639 0x15944884a8d924a 0x11f623e8924951f) (w 0x3944f44a9189da 0xe841fb85969527 0x181c2f88596952b 0x114c2f04a978aca)) (q (w 0x82429c45e18bea 0x4842454a998786 0x239e27988e69537 0x2a763fe85790fe1) (w 0xca54fc3330fd5 0x12c44f540338946 0x2a8617d880293d7 0x1862551c3370bfd))) (q (q (w 0xde2552c123024a 0x26b217cc2f90672 0xe82553c333130e 0x1a52263c4cb098e) (w 0x99c0e64695894a 0x343d04aa984ca 0x1c3a3d0c7f9001e 0x17e417d81971186)) (q (w 0xa0c2aa87ed0e3a 0x165c2dd82630502 0x11fc401873d12ca 0x1f341ca87f9139e) (w 0x1fec46888010b02 0x240c40283bb0afa 0x15e43fe85730ffe 0x1c72461c3c3077e)))) (q (q (q (w 0x13a414184df0822 0x1fd42c087cd12ca 0x240c40285bb1186 0x20041df85730ffe) (w 0x1fec2bc87fd11a2 0x13a61e183bb0afa 0x13a627484711005 0x67420888d50c9d)) (q (w 0x15cc2be84ad0952 0x11fc545873c8c9f 0x1fb438e864f0fea 0x1fbc13182810506) (w 0x16043e683ad0fee 0x11c440185bb09d2 0x15cc3ff8903100a 0x1ff44688801077e))) (q (q (w 0xeec2be87fb0af2 0x15cc3ff859f0786 0x146a1d6c3bf0786 0xeb43f844e984b2) (w 0x16ec25187e0875b 0x1e8600487a08c9f 0x152c3f0c2570f99 0x14943fd84f70afe)) (q (w 0x2442461c5970b3a 0x2a743fc88c30ab6 0x1c7452b87ec9187 0x249c39e81990336) (w 0x1c2c46385e70a3e 0x1fe4251864f0bf2 0x272c3fa464f8b76 0x156c2ac88050c9e)))))) (q (q (q (q (q (w 0x200454e87f90aaa 0x1cf43bd87ec8c9f 0x13b423781af02ea 0x128c25387f50ebe) (w 0x34c083470b893a 0x3843dc82fd006a 0x118c30082a10c96 0x10ac217842d0576)) (q (w 0x18b40e085a70b52 0x1b5c36c86510cc6 0x11bc1f0873d1466 0x1e7c3f787f91396) (w 0x17f42fc82310fee 0xa443f640358b76 0xa8420a83330e3a 0x10bc21682bb0c02))) (q (q (w 0x198c0e085a70b52 0xf9c51986d70ca2 0x17f401a87f509be 0x1c1c361870b0bf2) (w 0x18dc31189190dca 0x1bd437b86fd0d1e 0x1fbc2dd85e70dfe 0x161454e853b0fee)) (q (w 0x98c2cb851f1002 0x193c4e3850b0b3a 0xeb43fc88c31006 0x1fc42c087e0806b) (w 0x25c407d83ed0a9e 0x193c2ce8035100a 0x2a743fc88c31006 0x1fac0c289ac806b)))) (q (q (q (w 0x41e1b783670efe 0xa0414187ed0e3a 0x16043e6859d04c6 0xd9c54f87ec8543) (w 0xa842aa85fb06c2 0x1bfc37b868f0e0e 0x16043e685bb0bce 0x24e407d42a18a3e)) (q (w 0x13a42cf42bb92e2 0xbf21f3c52505fb 0x200c15d88050542 0x16043fd87cd07ce) (w 0xd43f987f10afa 0x2a741d687f91002 0x13cc53d8a54806b 0x1fec2be87f08577))) (q (q (w 0x9542c087cc85fb 0x156c2ce89450fe2 0x13cc28e8a190742 0xeb43fc803505fa) (w 0x15cc3f84035953a 0xd601a82fd8ffe 0x1dfa1f3c7f91395 0x46c27c842d86de)) (q (w 0x10be2c087cd0932 0x1fcc216812909f1 0x1c743fc89c3085e 0x1ffc20d87f5083e) (w 0xfac10e87eb0ae6 0x16043e6803507ea 0x1fe41d68905085f 0x200419987e28c03))))) (q (q (q (q (w 0xd9c4f287ed0fd6 0x1c1c300880306c2 0x101c25184df0d7e 0x16043e6857d0ff6) (w 0x1ffc4cd88050896 0x10bc1d084530ae6 0x1fe401a89c3075a 0x1e4113829e8c03)) (q (w 0xde40b6831d03f6 0x1a3c3248623135a 0x62446c83330d8e 0xd9c3f6877f0fd6) (w 0x125c08d836106de 0x1f343fb879f0fde 0x266c40287f50b02 0x1fec15d880108a6))) (q (q (w 0x112c2b987ff0afa 0x270c1d6842f0742 0x272c01a84070ff2 0x1fd201ac7f9085e) (w 0xd43f983e70c02 0x13cc50c4035885e 0xd601a87f0853f 0x2a7215dc5bb0bcd)) (q (w 0xb143054035806a 0x180612b859c885f 0x124a316c53f0bf5 0x273a327c4990192) (w 0x201235fc4770082 0xdec4d6832b0c1a 0x67427286c70d1e 0x87438e87ed0fd6)))) (q (q (q (w 0xfac20f82630502 0x1adc2cc84071386 0x1fd42c087cd0ab6 0x15f43fd85250d7e) (w 0x15e43fe85730ffe 0x1fe448887f90fe2 0x1b1c34781068d7f 0x1c74208819d09ca)) (q (w 0x98c14082830fda 0x240c402859f020f 0x15cc3ff85790ffa 0x1b5e3f885810f9a) (w 0x17ac17d89270e79 0x1ff414f88010b76 0x200c2be87fb0af2 0x1fe41d683a10d7e))) (q (q (w 0x201446c86f90fe2 0xe8422884531336 0x1ff42b987ff0ff2 0xeb420387f10af2) (w 0x1b641b087ec8db3 0x1fc42c087cd0dae 0x1be60f385188daf 0x16043e686d70859)) (q (w 0x1b643f6442d8fe2 0x1f341b783610efe 0x200236bc7f10b02 0x15f43fd89e50542) (w 0x10b422586bf1006 0x1144229899b100a 0x1ffc3fc83ad0742 0x1fc42bc87fd0ae6))))))))) (q (q (q (q (q (q (q (q (w 0x156c2ce42a18dae 0x15e43fe85730ffe 0x144412b854a885b 0x10b408388051206) (w 0x16043e6857d0ff6 0x1ff42b987ff0ab6 0x29b43ee442d8af2 0x41e3fc8107100a)) (q (w 0xfac0838a6b0b31 0xd421687f91386 0x1afc150839b0ab6 0x15cc3ff85810f9a) (w 0x15e43fe857d0ff6 0x1662083c3ad0fe2 0x15242a7851104ae 0xeb61f583e68543))) (q (q (w 0x95c2a585110b2e 0x1fec2bc87fd006a 0x1ffc08387f50afa 0x1fc42c087cd0ae6) (w 0xf9c1d6859c87cf 0x15cc3ff81070fea 0x16043e682a10fe2 0x15f43fd85730ffe)) (q (w 0xd43f885790ffa 0xd42ad89ca806b 0x1ff43ff81070fea 0x1fe43f885790ae6) (w 0x138448d8488806b 0xa863fc87a0820f 0x2ee0af80bb02c5 0x29c10683c7003d)))) (q (q (q (w 0x29b42798a52803f 0xf1e1e183a0875b 0xf9e15485cd0b61 0x25b2216c23b0b39) (w 0x47c0b6444b8242 0x1b5e0c987588d7f 0x258236cc939092d 0x10a2385c1d304f2)) (q (w 0x261c1bd477b87d6 0x1ee6497837c8f43 0x1e6a3e6c0c3038d 0x126e24d8499089a) (w 0x16dc2d782c70565 0x1f7621f88ec8f37 0x16da3f0c3ab08c5 0xb1c2db47f78876))) (q (q (w 0x16da3fcc43b0b5e 0x1fe621d87f90566 0x1ee2461c9c51399 0x80c0f947b985e2) (w 0xdea46ac5170a3a 0x260246cc3310322 0x277446148ed8276 0x154c3ec8548920b)) (q (w 0x246e1e1851a8fb3 0x1352497c3a70741 0x25b6305860907ee 0x223a4b7c96f0b55) (w 0xa6c16c498192c6 0x118c01483aa939b 0x9c014851c8757 0x118c1d388c2804f))))) (q (q (q (q (w 0x230e1e989fe8053 0x1462519c2691359 0x25943e34a538a4a 0x7741e385f494ab) (w 0xaca1e3c2b30586 0xfb416285510646 0x295e2af86070c12 0x182424783230aa1)) (q (w 0x295c48843238c0e 0x17242d885af0196 0x19d42378312891f 0xacc30483230686) (w 0x7740eb85071302 0x295c2f28a19091e 0x17242d885af0196 0x8142cf856c8647))) (q (q (w 0xf0c2fa831303a6 0x141c23d83a111d6 0xf9c1ae854b0aa6 0x32c19183c7064a) (w 0xc4e50c85b10b5e 0xd0e2a583ef0aa5 0x1410f845b11a9 0x7bc371851c878f)) (q (w 0xacc0ec8223038a 0x14d41e380cb064a 0xacc0ea83950ab6 0xf1e0658343064a) (w 0x9742ce851d0a69 0xfac111845b04ae 0x17d41e3854907ae 0xacc16181d503b2)))) (q (q (q (w 0xc4c1ca8343064a 0xb0e2d885af0196 0x1d603a807f0e2d 0x1d43c380710e49) (w 0xc4e03380a680eb 0x209c3c181870e41 0x1e1c08e8766878f 0x4743b9448f9016)) (q (w 0x138229ac8190f26 0x3944ac45518962 0x1b8e2ae854a8ceb 0x1e0a4a5c94b0741) (w 0x1a6a52bc82300fe 0x29ae445800d0012 0x204c00680090f49 0x11342214a8b801e))) (q (q (w 0x34341444d8922 0x1e34007878d0012 0x3400787a88923 0x22fa54fc82b0012) (w 0x25da45fc5b10f82 0x2aae2cc859f07ea 0x14723f4c7e90bd5 0x13cc28c4aad89e6)) (q (w 0x26be4d785de955f 0x1772558c5610a95 0x105c42b45dd935e 0x25e42cf44178822) (w 0x2ace2ac8598935f 0x216255ac43f0fc1 0x172430449b19362 0x286e2dc8a1a956f)))))) (q (q (q (q (q (w 0x2ae61ca839709b5 0x108e20e84230741 0xfcc492893909a9 0x1b8a55dc45514ce) (w 0x4d424c4abd842e 0x10a2560c3d9157f 0xee44af4ac38736 0xee629985190a2e)) (q (w 0x257e144828f0921 0x2b161cb897914e5 0x29862ac8a611335 0x2aee3048abb0c19) (w 0x10b2563c5250b31 0x16043be442d8ace 0xf043c382791593 0x16043c34acb8ace))) (q (q (w 0x1c0a086d8959b 0x98402a808b07b6 0x8dc371896b0a26 0x8ec2cc8357068e) (w 0x1c2c227841b1576 0x249430389790baa 0x159c566877d1596 0x2532045c94d0f1a)) (q (w 0x10a43bd83f30fbe 0x25aa045cacb0116 0x24644a6848d0792 0x129409084e30d7a) (w 0x147c518444f832a 0x16e43cb85990a27 0x1e2433084bb0c0e 0x1e2c1d08195089e)))) (q (q (q (w 0x1e0c0458427083e 0x8ec1a887810eb2 0x2b2c55d834706ae 0x22e2b3878d080e) (w 0x113e2eb83450c11 0x121c518c45109a9 0x1e2a0a4c14909ba 0x1e243ac8149124a)) (q (w 0x167c297893914ce 0x113c4df83f70f1a 0x2b2e3c689c28293 0x1e0c0cd89d509c1) (w 0x11ec174830b0e72 0x12742eb878d0bea 0x2b3c23e878a959f 0x2b2c0a482630b26))) (q (q (w 0x1e344df844f07ee 0x81454785a08293 0x8163c689c30a62 0x270c10282bf0be9) (w 0x181a102c5310f1a 0x2a3a15fc78d151e 0x1aa4272444f8f1a 0x166223ec68d0d86)) (q (w 0x65423e837b04c6 0x183419583490eb2 0x11f61028531089e 0x11f623e835d0f05) (w 0x1e2c4e7841b152d 0x1244102878d08fa 0x156430441498292 0x1e343ad89ce840b))))) (q (q (q (q (w 0xafe2f882be88fb 0xd343c1897d0d29 0x1d641d085650c12 0x299c4e184510f12) (w 0x11f43c582bf1272 0x14c429785f10922 0x5260a487810f1a 0x1e344e1844f0b2d)) (q (w 0x2a5c48842bf8292 0x24a4272444f8f1a 0xcac4bc878b033a 0x101c3c68abb1372) (w 0x165438b8783077e 0x113c131895f051a 0x113c5478598889f 0xafc0a484910f1a))) (q (q (w 0x113e2eb86068293 0x1e3415f8149151e 0xafe1e6848c8293 0x182a23ec4250741) (w 0xfbc488459586aa 0x1d6e25f86068d53 0x1f624afc5750ef9 0x7a40f382b30016)) (q (w 0x173450a84910fb3 0x25f627985af0b6e 0x124429487d90a31 0x154c1d68239142a) (w 0x1d623ecc4f314da 0x2484121824102c2 0x5863cc85550ada 0x74c10b85390fcd)))) (q (q (q (w 0x1464294893e8487 0x13cc248822303ce 0xe6c517492180b6 0xa436783db0c1a) (w 0x31c0618921046e 0x13cc3c680cb0556 0x1a0a490c05b0a8e 0x16c49089bf8752)) (q (w 0x24841d488f69243 0x10fc341492180b6 0x16dc547c3a9139f 0x2486279805b1242) (w 0x26fc06380c30051 0xe843e083d90872 0x1e344908343074e 0xab43f349bf89e6))) (q (q (w 0x14e40b0878106ce 0x13642a584910dc6 0x1e341a183a10f82 0x79c564416189e6) (w 0x74c2b685290a32 0x16bc2e9845902c2 0xf6c02c843514ea 0xe9c1d089bf0f12)) (q (w 0xf24490854b0686 0x5863c384f30f1a 0x29d42d785d30fb1 0x13cc1cd87c1086a) (w 0x1e1c10f8ac8855b 0x10d627981610aa6 0x2a3c156895b145d 0x29b4279878d0752))))))) (q (q (q (q (q (q (w 0x5861d3843502c2 0x14b428c802f12f9 0x13cc53682390922 0x1adc49f402f82c2) (w 0xd0c01783eb07de 0x17342e5878d0742 0x2a3c1d384f302c2 0xbc54785ae805f)) (q (w 0x1e34354402f89e6 0xbc10d854b0aa6 0x1bbc24884f302c2 0xab62798161054e) (w 0xacc50a834313a1 0x13cc3c685cb0b9a 0x584017800b000a 0x13cc15682c3055a))) (q (q (w 0xd0c49742ad82c2 0x13cc15687c10f1a 0x10d64b283a0874f 0x14641008a55127d) (w 0x86c53684910a5a 0x1f042e683a700b6 0x58401782ad0b62 0xe82017c4f30f1a)) (q (w 0xeb20b0c55b0a4e 0x17440b08539072a 0x16c43e085cd055b 0x29b446a8491054e) (w 0x1402d821f0436 0x13cc28e82030f1a 0x1a0a1d3c02f11a2 0x16c411180cb03de)))) (q (q (q (w 0xf9e2e683e70b5e 0xaa434181ef0445 0xaa62d785b10196 0xf9c15485d30559) (w 0x1e3411c85470922 0x2344279851d0406 0x88a156c3a7005e 0x1df222cc1ed06ca)) (q (w 0x7bc4e74547959a 0x174c2e88a2f0a8e 0x1e340ec83e70552 0xe9c01784f30a3a) (w 0xf9e36f86828553 0x17c42f146a98196 0xe9c35485b10f82 0xaa424885f70432))) (q (q (w 0x2344279851d0406 0xabc46a46a9805e 0xf9e28e83e7000e 0x167236fc43f0b6d) (w 0x15d43c9408b8116 0x16dc35487990116 0x85c10c877d07ce 0xab41548491046a)) (q (w 0x13cc28e8203074e 0x24fa045c02f11a2 0x13cc045854b0ab2 0x7b41b382b2842f) (w 0x178c2d8895f03b2 0x14741018539072e 0x7643c9802f11a2 0x152c10b83430ada))))) (q (q (q (q (w 0x252a0f6c4f30116 0x23443c681ed0a56 0x13cc0458343005e 0x12442e9856283db) (w 0x1e340f686e302c2 0xbc468851d0406 0x7b6279808b0a96 0x58424882ab0f81)) (q (w 0x1474101878d0dc6 0x22c2a5802f11a2 0x239a10bc1ed09e6 0xe82154c3970b96) (w 0x15841548a2f0a56 0x32c15585af0922 0x234428e82030f1a 0x22c1a1854b005e))) (q (q (w 0x32e10b81ed09e6 0x7b624885610bc5 0x7b40ec85d10ad9 0x16c43e083a10a56) (w 0x152c1a182170196 0x234428e82030116 0xbe3c684f3005e 0x22e25a83d50929)) (q (w 0x32e2158a371535 0x7b61a7834b0921 0x1e5210bc39513e1 0x5dc2e042a9805e) (w 0x1c5c0ce878a855b 0x157c30643a791ea 0x12d62bf87fa87cf 0x153a25cc4b9120d)))) (q (q (q (w 0xe82295c3eb07ea 0xfd44e445638bb2 0xefc4e18abb0c16 0x17060d084ec8adb) (w 0xf1a064c0c90899 0x173c51c43a7874e 0x68e2c081a2878f 0x13c2226c00f0e01)) (q (w 0x141c0b044f18a06 0x172e0ee847a82c3 0x1c2a173c45905cd 0x204c545445983b6) (w 0x1f042f185b08bb3 0x1c060128a648d53 0x1c2e00280070281 0x1df642e84110e69))) (q (q (w 0x1f6638a84110ecd 0xe7447ac5071475 0x141c2cc49078a06 0x63c3b149218a0a) (w 0x14641de8538925f 0x152402d8222877b 0x104c426494b8a96 0xcdc3f144138e52)) (q (w 0x3400786ba92b7 0x1c6a4afc88f0012 0x272a4bec5670bba 0x16ec44949bf8996) (w 0x29aa447c88f1116 0x3c35d89230b76 0x1aee4478009001a 0x24006800f0391)))))) (q (q (q (q (q (w 0x3c0e1488f8a06 0x22ac2dd88a68387 0x1ddc253886a9127 0x193632686809247) (w 0x4fa340c1370931 0x1774304413f87b2 0x118c1dd89c09393 0x122c50d85fc939f)) (q (w 0x1e540178790942b 0x28be14d82da9437 0xc061808307111d 0xc7a183c9e70c15) (w 0x124c08d842b12de 0x24362496f8932 0x279e442800f001a 0x28e600780090389))) (q (q (w 0x3c00680090f59 0x180c2cc4a5590a2 0x15b42cf46038bea 0x75c14685310adb) (w 0x17944c0856c94cb 0x159455d859c8adb 0x2702545c5d50742 0x2a2c304860b0aca)) (q (w 0x17944c0856d0a5e 0x18242c985f48adb 0x15fc2bd88949517 0x2a5e08e8768951f) (w 0x15b2564c16d11e6 0x14943f34a8b9516 0xa1c2bd84fa9597 0x240e2899713ce)))) (q (q (q (w 0x175c447800f001a 0x29941b08a8b0a12 0x13ea2b6c56d050e 0x279c2bd84fb86c2) (w 0x2444781c5132e 0x17944c0800f001a 0x26062b6834d06a2 0x299642683cd10bd)) (q (w 0x180a545c129152d 0x15b44c0828d0a62 0xc2c2b384fa8adb 0x279c2bd856d061e) (w 0xc3c18585590ace 0x15fc34c46038ada 0x2a5e2bf88809303 0xc3c18589810012))) (q (q (w 0x2a5c00649818ada 0x15b4185830f1302 0x14141c185989303 0xc3c3018981001e) (w 0x1424304856d0616 0xc2c3018981001e 0x914565856d061e 0xc2c187888f0606)) (q (w 0xc3c18584fb0ada 0x17cc38d43038ada 0xd44143856d0b32 0x1eca181c6030606) (w 0xc2e006800f0012 0xe0e09081290eb1 0x1ca227dc11f0ec1 0x422b6c17f0306))))) (q (q (q (q (w 0x21c41854011801a 0x3c00486988617 0x29aa2f9c881001a 0x10ec4824603801e) (w 0x26dc1e182728e37 0xab2139c43b092e 0x8645584981823a 0xbc40c08378936f)) (q (w 0x176e22985da94d7 0x2566134807112b1 0xa8c28086690de1 0x15ec42a4501857a) (w 0x2c15946698b02 0x2ac648e848c952f 0x288a36dc6db0aad 0x12a434b4acf8d1e))) (q (q (w 0x2b4e17d8a2295a3 0xdde2f688c906ed 0x232625684a90d39 0x6ea568c4ad15a1) (w 0x740dd4ad583ee 0xbd4176861c8377 0x232e2dc88ca95af 0x28fa56cc1250c21)) (q (w 0x274c1bd464b8c96 0x109c2ce49d38bfe 0x10c621885ac947f 0x2b6e2ad83d30a9d) (w 0x12324b4c96913e1 0x28522a0c5ff0a82 0x184250ac7070d66 0x8441304add81d2)))) (q (q (q (w 0x2b8636184e095bf 0xcdc08e84b111c1 0x4a4251870291c3 0x2b8e2948ab28e07) (w 0x159c30683c114cd 0x2b9e1e0893895cb 0x171a56fc06b15bd 0x194c30b45c7888a)) (q (w 0x11de23b89888ca7 0x108a574c5b91335 0x182a575c4ed08f2 0x237c4d34aed8b92) (w 0x188c4d34aef8d0a 0xfdc1d04af18d8e 0xb62579c59d12ca 0x2b620f1c2f503c6))) (q (q (w 0x39c56e4ad98246 0x185c32881c095bb 0x16a42e385ac95eb 0x187432886f10382) (w 0x13cc19145c78c2e 0xf3e1e789aa8c3b 0x7340e085bf0b51 0x173c30546518d96)) (q (w 0x2bde2ac859c8de3 0x2852579c45115e5 0x4a449884a30252 0x8d411e854e9263) (w 0x11f620f847c942b 0x182257cc0650145 0x1982164c2cb0592 0x13cc53b42cb94f6)))))))) (q (q (q (q (q (q (q (w 0x2bee21289aa8cc3 0x2bf629384250b3d 0x1672534cafb14d1 0x1fc47947c78f8e) (w 0x2bae0d98aea95ff 0x2286450857910b1 0xa92580c2f30ebd 0x128c43546678cce)) (q (w 0x18e40954b039162 0x22ec0b6412b8c2a 0x6fc05a86668c73 0xbbc138837c816b) (w 0xcfe326833e8ccf 0x242a326c4a30bf9 0xcf43b34b0580e2 0x25340178156960f))) (q (q (w 0x90411d8ac6805f 0x2c161348b049613 0x215a585c5811099 0x1cba2b7c5790ade) (w 0x105e20b8725081e 0x2c362c0857f10a5 0x146a4efc11f13bd 0x2a8439e452d8a5a)) (q (w 0x26cc3a0473d9306 0x15e43a749839306 0x28e2550c7451367 0x12944ef4a39801a) (w 0x180e445860293bf 0x2c3e2c0857510ad 0x2b8a588c3d90a9d 0x29544298b13851e)))) (q (q (q (w 0x1604334857f161e 0x1dcc08f8866962b 0xc74123837a962f 0x190431f86770d0a) (w 0x212c09087669633 0x92c1278aa69637 0xccc0948b1911e6 0x29265248830963b)) (q (w 0x27257cc28915f1 0x101c0534b1f8072 0x2400780109643 0x2c8e163844c8023) (w 0x12f625e80db02b5 0x1eb2592c0d90231 0x462593c1350266 0x67438a4b298072))) (q (q (w 0x270c0ad4b2b832a 0x2c065808776965b 0x2cbe3f882f310b5 0xa8615082f312bd) (w 0x34004800f0d59 0x24007869e9663 0x6543b34b33801a 0x16641208aaa966b)) (q (w 0x229425188649557 0xd6c11f815a966f 0xd6e3bd86b6847f 0x28e259cc17d0ec5) (w 0x2cf61048b3b846a 0xd361a8834d111d 0x2cfe0be81870e29 0x1b5e59f86d70e2d))))) (q (q (q (q (w 0x2cfe405807f0f01 0x20c25a0c1790ed5 0x1d025a1c7510336 0x1ce25a2c1890306) (w 0x1eba5a3c1890336 0x1ebe007800d0012 0x2d260c1817d0e6d 0x2d2439c818f0eb1)) (q (w 0x25462ac8950831f 0x1eba599c8891665 0x1cac00847af90c2 0x1d9c258885c8023) (w 0xa141488b328e57 0x61c0cc87389693 0x1c5c0c187129697 0xa141c24b4b9696))) (q (q (w 0xd2c3014b4d8356 0xd3c1a587ae969f 0x2d4e2ac894a96a3 0x21b25a6c34f1699) (w 0x12125aac81f0252 0xd3c53c4b578736 0xfbe1f7849894f3 0x70a5acc5050a2d)) (q (w 0x212a0e1c00d0012 0x5ac03f8b3f0252 0xd4430d4b3f82de 0x118c1dd84848c37) (w 0x6ae0d5815c96b7 0x2d760d38a790709 0x27f64fe88c10ed1 0xe12598c76d1661)))) (q (q (q (w 0x9ca1a0c341034e 0xa2c5a442738a0a 0x2b161cc8ac49693 0x2582020c39d0081) (w 0x7644be49619242 0x192e27f864a92fb 0x2562582c1851609 0x5f44704959830a)) (q (w 0x2b960ed8ae491c3 0x2bca10bc399042d 0x5f44ef4af39242 0x27ae0ca89ea93bf) (w 0x2b0a572c35715c9 0x291c3804ac3872e 0x8e611c8a388e03 0x1d825afc22b0631))) (q (q (w 0x1c525b0c80d094e 0x280439c4b6382fe 0x1e640bb87789403 0x1e4c0bb877296cb) (w 0x2da61a5830a96cf 0x2d8a5b5c34b0709 0x26225b1ca0102ee 0x4844314b6d88f2)) (q (w 0x15f442b4b6f8ede 0x213244bc8b5112e 0x217245ac8730afa 0x2d043c54b718afa) (w 0x205236bc6d70e52 0x1d425a0c8170aee 0x5dc3b54b6796ce 0x2dd6251886296e7)))))) (q (q (q (q (q (w 0x246418d8a1d1535 0x47418d4b7791be 0x1dd25bdc33716f3 0x256a5bec75302ee) (w 0x15e4429495b894e 0x22765b8889c96ff 0x223c283844d0b61 0x1c5a304c61b0c12)) (q (w 0x2d8c50087590316 0x21dc2b888728c37 0xe0c54587889403 0x2dc6145838496c7) (w 0x2e0645485711135 0x2e0e5a28b470f05 0x1a620ccc1990e41 0x22e234cc69f0ae2))) (q (q (w 0x7fc3264b8586d6 0x6643a041ff8946 0x3540d28118970f 0x2ce659c87829713) (w 0x16325c5c1a502b1 0x1b1c360868f118e 0x163c2c589b48b1b 0x1d622c6c58d09ca)) (q (w 0x26d659c81950312 0x2ce641181890f0d 0x1e3a5c6c4c3092d 0x1a0a5c7c82d0312) (w 0x1dda341c7a90312 0x1e741d047778986 0x1b7e15786de8f3b 0x2d4c4cb823712f9)))) (q (q (q (w 0x71c4cb86a89723 0x2e4e0e481c503a2 0x2e564cb823716a5 0x2b9a1c8c5bb0721) (w 0x15f440546058c0a 0xb1c2174ae7902a 0x22565bf8894885f 0xe425bfc36b0061)) (q (w 0x15f442a4b97866e 0x1c4a2bbc8950aee 0x1e1a44ac19d0336 0x1ab25ccc791057e) (w 0x13642694195832a 0x1d8c0c987209737 0x62441541939656 0xccc4984b2b8f1a))) (q (q (w 0x3dc38d4b9d8cee 0x1c060038700973f 0x290e1ca855f1485 0x238a5d0c3d50925) (w 0x165a379c6f30a0a 0x245a471c5050a0e 0x2e841ee491796b2 0x29160708a4496b3)) (q (w 0x1c4a5d0c56513f5 0x10ec4dd4ba38322 0x119449a8a8d1396 0xe6c21c83dc9377) (w 0x6340cb8714974b 0x2e8e5d18736974f 0xcf45d4c5bb075d 0x2eb62b988189757))))) (q (q (q (q (w 0x12cc5d24baf9016 0x2ece2ac8a3a9763 0x205a5d1cba71745 0x1fb25d3c80b0af2) (w 0x15e441149839306 0x15cc44f4bb5905e 0x261418e4bb78ade 0x219457f8854930b)) (q (w 0x2a9c34282130c7e 0x253c4e94aa786f6 0x18fc34286410e0e 0x6140bd871493a7) (w 0x2ee6094848a8e2b 0x22125ddc0730e69 0x1e2a5dec8510af2 0x15b65a587490ada))) (q (q (w 0x20ba59ccb391099 0x20925a5c8750312 0x6743924bbf8312 0x1e225e0c84d1046) (w 0x2d2c3c84bbf977e 0x246438385409787 0x26143ae86850d0e 0x1d1426382fb1636)) (q (w 0x11bc235833310b6 0x2144425882308da 0x1274426885510ba 0xc4141872085f7) (w 0x1d8c3c1844b0e22 0x112e1c18263135a 0x1de441b833106f5 0x1a3c32486230896)))) (q (q (q (w 0x98c1c182bf0d72 0xc41418726857f 0xccc4e98aa70e22 0x1e2443688251516) (w 0xa0c396444b84c6 0x274c55387110062 0x1e44452882f0666 0x98c2258383057e)) (q (w 0x11ac4718af3098e 0x1d9a15fc49d09ce 0x11ac2638745031a 0x2134428882308de) (w 0xf341c18ab08897 0x1e240bd87688e4f 0x1c9e4a787270e5b 0x1d8c3a081770f05))) (q (q (w 0x1c9e1098726930b 0x1c9c3c8817b0ee1 0x186c1418031130a 0x11ac4718af3098e) (w 0x1c9e24e84e708de 0x2ac414182130061 0xfcc199812915e6 0x209c532878b074e)) (q (w 0x134c43e885f10ea 0x112c228849d0e4e 0x1c9e0c087368427 0x212c4118b390065) (w 0xc24e9c4dd10ba 0x2a9e1b78a658cd2 0x13cc1fb84d909b5 0x2c745bf44d98d9e))))))) (q (q (q (q (q (q (w 0x2f161b08a649563 0x22f653580e51179 0x20b247ac50311e9 0x15f44314bc78afa) (w 0x2f2e2c080309793 0x2f361ca839709a5 0x22543a481970e51 0x2f3e1b78956912b)) (q (w 0x212a5e8c36f1795 0x1d725e9c8650af2 0x2cbc5ce8bd58d0e 0x2efc42f4bd7909a) (w 0x2e741798bd4977f 0x15e443a87fd1146 0x19a4018836b17ae 0x13cc1fb8b9a97ab))) (q (q (w 0xfcc38c4b9b8d9e 0x2f1e5e388228e33 0x2ee25e4cbc91095 0x2d2a5ebc129123a) (w 0x2ed45ea8b390af2 0xd84018402f805e 0xfcc1fb89c697ab 0xfb450a871897b3)) (q (w 0x2f6e1af82b28e33 0x2e6c5eecb0d17a9 0x21742bc88a497bf 0x2f8e1b687f097c3) (w 0x15be2b78bb710a9 0x2ede0ee85030d51 0x2f9643385731095 0x7a498c6771261)))) (q (q (q (w 0x217200fc3f307f2 0x22aa1fcc8ab0ae6 0x112c17d4be78ae6 0x137426c8bd105f7) (w 0xbec10982be8897 0x1364225856f09ba 0x141448a895c8427 0x84e10989bf0a06)) (q (w 0xafe235846d138d 0x225a17dc17b0e4d 0x136c1ce83f7057e 0x84e10984e708a2) (w 0x21442bc88f51109 0x84e10989bf0996 0xd8401884d90cd1 0x10fc5ed42bf8426))) (q (q (w 0x7744ae8bb70897 0x1c9e4e3889689b7 0x26fc4e582bf07ee 0x11b4235821309b6) (w 0x274a109c31509ce 0x15bc5798263154e 0x114426983f3109a 0xc215fc2131736)) (q (w 0x160401784db86de 0x2f4c15f82131736 0x15ba017c2131736 0xe745cd802f143e) (w 0x84c22884d307e6 0xfcc1ce8726805f 0x2e7450542bf87ee 0x22a2273c7871672))))) (q (q (q (q (w 0x2f3415f47278ae6 0xbc109845109a6 0x212c2738822922b 0xbc2bb44e7909a) (w 0x288c1788be293a7 0x66c27086c70d1e 0x213441187450666 0x287e12b80309417)) (q (w 0x225c2c0854f15e6 0x127423a8a0b1447 0xfb4017891513a6 0x84c26983f307ee) (w 0x288c273491588a2 0x127401789d3122a 0x134c1f683f707e6 0x21d2017c4510426))) (q (q (w 0xba273c84d0af2 0x84c0178bdf178a 0x217c57f878a805f 0x2f845cd889c90eb) (w 0x1e2a017c02f0426 0x26d4413876b02f6 0x2456499816a8427 0xc2499c28315f9)) (q (w 0x274e1b789b5961a 0x13cc1fb8a7509a9 0x15cc43b4a0b8d9e 0x243e1ca890e9447) (w 0x225a15fc2bf09a9 0x209a57fca670f7a 0x16c25c3c895170e 0x774281895d0896)))) (q (q (q (w 0x14241d0444b924a 0x112e26284c90896 0x7740eb85090c11 0x2e761c1831a8c13) (w 0x2ed420186950ecd 0x24645cc848d1592 0x138436386bd0c92 0x2b261c1821309ce)) (q (w 0x20943f982f313f5 0x1e743678ac910d6 0xdac57982630426 0x24ac4e1849d06de) (w 0x13541fb890f062a 0x2cd44114ac988a2 0x243c5058bd8966b 0x2b2401886691733))) (q (q (w 0xc5449580f309aa 0xc2564c02f08a2 0x19a4579851b04b2 0xf0c1dd89c30aee) (w 0x2b240178bbd14ce 0x2ef647a8970976f 0xbc56484d1176e 0x24ae49580f29593)) (q (w 0x15ba478c8f11061 0x282c44b4bb79592 0xbc4958ac9176e 0x15cc426492b862a) (w 0x166c44b4bdb90ee 0x2222242c48517bf 0x249c5f1c8510ae6 0x2b242288bb7090a)))))) (q (q (q (q (q (w 0xbc49584d1099a 0x24ae39e837c890b 0x112a564cbc50909 0x13445cc444b88d6) (w 0x21344388a2312e2 0xbc2428ac90896 0x15cc3b9444b862a 0x282c48782be9447)) (q (w 0x112c26e8451005e 0x2f7c53342bf9592 0x13441a98bbd0c12 0x12140178ac9057e) (w 0xd6411d8af2857f 0x1adc27a8655058a 0xbc2e4896d062a 0x114426a83f707e6))) (q (q (w 0x2d0a225c2bf08da 0x138426f8b35081e 0x2e7450e848a890b 0x246436386230706) (w 0x112c2b744df8d7a 0x13d60908b768897 0xbc22583030add 0x2b3c35c444b857e)) (q (w 0xcac1a984891056 0x24f421582e9079a 0x25744b188850e96 0x299c438886110a2) (w 0x11b4017849d0896 0xba615f847108ea 0xc742d980cb0cf9 0x25ac1858211058a)))) (q (q (q (w 0x172448185310a9e 0xeda065c1210656 0x1a7420683a30a42 0xdec1bc826f0206) (w 0x33c06880cb10ee 0x2ddc342863b0296 0x21cc4138121031a 0x1ec442687490ed6)) (q (w 0x1724236886f107a 0x2a6a065c32b08ea 0x275c3b18121123a 0x20402b817302ea) (w 0x52412b82930446 0x16cc215845d17ae 0x98c4478211058a 0x14c42a4854f12d6))) (q (q (w 0x172418a890315ee 0x2ddc3b340cf8656 0x66c4eb40d19636 0x1cdc3b1877304d6) (w 0x137c1b7803109ea 0x32c06784850d7a 0x32e19584750b92 0x1acc5ce8a1d1771)) (q (w 0x5dc43a86410cee 0x213401883630f16 0x17243a483610ed6 0x34427a8a22819f) (w 0xd8c0c784e081a3 0xc0c06780d10d7a 0x11d42e4846d0196 0xfdc1f68bc90656))))) (q (q (q (q (w 0x13544b683e107e6 0x11b4228849d1416 0xba415f802f0b92 0x134447a8a668197) (w 0xafc23882e90196 0x19a4368402f805e 0x2ae426b8ba706ce 0x6343ac40cb805e)) (q (w 0x33e4c282fb0e72 0x272a068cb0710b9 0x136444b890717b2 0x11b455c84d70196) (w 0xd9c5d340cb89ae 0x2e9a081ca65005e 0xa3c2ec4149805e 0x79c296414b8512))) (q (q (w 0xea40f7851c84d7 0xafe186834084df 0x2b9a174c813137d 0x40c06582e91736) (w 0xfb410e42e9805e 0x23d44df42fb87ee 0x32e06584cb0206 0x134c17482fb1369)) (q (w 0x40c0658b9b08a2 0x32c40980f28197 0x16044054103805e 0xbee018802f05d3) (w 0x202c4098b991759 0x40c518802f0196 0x1ad45d641038292 0xbc4098a671016)))) (q (w 0x204c57f43158196 0x52408183150196 0x4340ac4103805e 0xd061b08bca862b) (w 0x187457343a39016 0x32c01781490206 0xbc1b38a64805f 0x5262bc88a28207))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(15,70428083376767420421308561),(19,127008760782983),(20,8523422703179470684310),(23,1094496220117156022),(24,1425454),(25,37782510941170765541015584),(26,1490998),(32,8892389116998885998797),(52,1139547611231715547),(58,86871082655759),(69,8302021236950171861131),(74,53199119357155448965939336),(77,10588994098295986184221),(90,282270278373146871828672757766),(91,111838108835827811588194388),(93,8117414157133615882380),(100,133055739748507),(101,138554774364378),(103,864778000343957537),(104,1134992873239355453),(111,121508719665298),(121,139103523578077),(125,9335169527061703000269),(129,1094503367144325302),(131,3579082731498653696032),(149,1825580289944514897476308764278790),(159,1058466323049701515),(161,981886983952629915),(162,7822338331537795268742),(164,136355146301519),(165,8892168412026620747834),(167,125359426871515),(171,15436333086),(176,8892398125847945208020),(184,9335169527061367455956),(199,711654513232846881),(201,864776900026572833),(202,47153494035810483368894497),(204,7084198295981418356761),(209,1139525068424331343),(213,66498041368780108440174737),(220,80273610948643),(221,10847144907794660253719),(224,194620672491619),(225,1026919682631073959),(226,94018043199622),(227,98416089710726),(228,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,99515601338502),(239,16242262243),(241,11437526291494759424041),(242,1621353595046060072),(246,7121294485151041167390),(249,819750800968704134),(255,4612208489316584226848),(258,1139544862318485692),(263,70124486732194071539032209),(265,1008911880251736097),(266,10994736874783114616842),(267,15101141145),(270,1062978718233223343),(273,837765199746654346),(284,1067478468093370536),(287,41875144472763757057525538908229812372),(289,5030631863957386563715866889134251),(309,1121523314097250473),(311,127008761045127),(313,133606300934298),(314,2271877479334687806636249575604240),(335,133606435250389),(336,74960116241692341310070841),(337,11289920813158069854226),(338,11289920815357093109778),(340,1058472916629209118),(342,10551785325185745502233),(345,837769598330101906),(346,1089973376620331187),(347,1089973376620322962),(348,1139547610493149365),(349,1693422187489157224),(351,7121285482350571135129),(353,9187577560622870315190),(356,139104060121269),(357,5132066196709925290091024949665992),(359,1062978719844114637),(371,571983915489858026226276548746),(372,12482723887),(380,11806479223652350337056),(381,1094496220117156014),(382,16107618358),(384,1121521114201645228),(385,139104932995265),(387,139104597278893),(389,1008905284121591904),(393,62871706577752443885592712),(394,465521373494125413362618785932),(401,9335174031210683580598),(415,2515266397298923014271456770277404),(416,1581135),(417,129207784546474),(422,1139535513248047272),(429,616566986052654815771297906832),(443,4464580475937112916016),(449,711654509138894875),(455,111838699131638170830815282),(456,37783396492990289057120288),(457,14794739153262386675778),(465,12953534522),(467,1008911880251637793),(469,126457931284623),(470,76171292834334579537576138),(471,37783211921949166198521888),(476,1085494518957547689),(478,9150666051479267508390),(480,132506990485680),(483,1139544312226996437),(485,8892393620597372199057),(487,1085497268072161446),(488,269902967976462551764787347462),(494,1053963273782313164),(499,1139539913106628796),(503,1067474072664383642),(508,16913399932),(521,1008885488952279121),(523,131951059804241),(529,1026944424327389329),(534,1139543210836074669),(535,139102986346675),(536,916177787546131378790954582034),(538,1085492868750606512),(550,1026919683100868776),(551,1139547610761887925),(556,9150670557827942441133),(571,9187564041576979857568),(573,136904500150425),(574,1085492868750647441),(577,5050916748228279694518374927654944),(583,837756402579128347),(584,810742502202261534),(589,8412701700842472407194),(601,1026944424931451080),(602,126456051449903),(604,8412728727934975844506),(606,66196547657538609962229900),(611,1026944424931295389),(621,1302574),(627,15705309280),(628,1044962120431968431),(632,1090000867430719627),(635,16242229475),(636,436892596644823057),(637,6862891406993494630427),(640,36272091640008663909163026),(649,8596727737681747509280),(657,13282160193960348811304),(661,129206643695786),(666,8855274911783164182555),(667,1117020816129196200),(668,1117024664621220008),(672,7708172341677700124820318760296474),(675,11678236702),(680,1585335794820972573),(683,13429734148749316948012),(689,9335156008563756302517),(693,76171219020335037466517712),(694,1008893188151312417),(695,1966314),(699,1917158),(705,14905473672996545216558),(710,4464621025926280839200),(714,1139544860908757149),(717,133606435250377),(734,1693419988063002680),(736,1013430876397363345),(737,14942159955973048975366),(738,2515308503280075497729613917339700),(739,4125806661722910743014263376384913609589063714),(741,136902889349273),(748,837768498281513018),(749,138555110105330),(750,9150688575525389566132),(751,1117027414004367540),(752,9298280542513306992820),(753,1135043461982617780),(761,1035926881885814886),(768,1085497266528444587),(769,1089970077414260850),(770,76473450448211049077776560),(776,14351864145614343323654),(777,13651153631026661179442),(778,14647012050793696149510),(779,14315123789751604543522),(780,15089733908562725388294),(781,711654513233231905),(782,9335174031210683621558),(783,3449143),(784,3514655),(785,3547451),(787,3481873),(788,130306826453197),(790,14020088509751536091179),(793,3449113),(794,3514649),(795,3547417),(796,1445673074652561422),(798,3416349),(799,3383583),(803,9150593972441799458873),(804,3547423),(805,277331515939561726010775109666),(806,14020088509750865256508),(807,120960977551507),(808,549957784193497929607120731413282958934050),(809,10884029392041627942946),(811,851282595832750218),(815,3383599),(816,9335147005214604058805),(817,3186995),(819,11806208971389213605905),(820,1916975),(821,3383607),(823,1292586425543950368),(825,3547447),(826,160949132097932079029763121166),(827,3416379),(831,1711498158918041660),(832,990912328102273181),(833,58034269170230913495998497),(839,3547457),(840,14647165200672710262850),(841,2028448957264014187361744988487686),(842,3579078213603831447581),(843,14942313105852063088706),(844,1080990364205138054),(845,1089951383434608754),(847,1080944184179867760),(848,1139539913509396685),(849,3383631),(850,3481935),(852,9298276039463032750258),(854,702641815480746012),(856,2842945),(857,3416411),(858,1094507216374653129),(859,1121528814205984976),(861,76171477310752275358351477),(863,10551947455322220896270),(865,3514721),(866,1053922586415644778),(868,72844901912760708811284618),(871,8966180598543021744346),(872,1094498417932353582),(874,623996742166823858302160109778),(875,1008893188419747873),(876,9335079442422691332250),(877,14905473674646081077292),(879,133605830877331),(880,69823804961424090900816010),(881,1085496717980573866),(882,3383667),(883,3416435),(884,3449203),(887,1121523315976364201),(888,1139544311153205436),(889,623996742093032377856596467912),(892,1044962122311000233),(893,11585118278274758623261),(896,133055537864839),(897,309514329630138465305336471574),(899,3416445),(900,11806208973589243494429),(901,837756402579759239),(904,10551893412126692425745),(906,702640711069343775),(908,1085496717645291693),(909,1094500068474699926),(915,136355548954703),(917,1134992874514653262),(918,8043492070646436339745),(926,1116992773347090489),(941,1139544861982810317),(942,11806479192865622130720),(955,9335169515515353694236),(957,1008921229120831632),(958,1134986279256858705),(973,8966135548799832473746),(974,626472622171585122908642083016),(976,19647258443765338347929626),(978,837749804301860922),(980,864771402066083904),(982,80273610948686),(983,981883686357368922),(985,1008886590141939808),(986,36574286156372784414244886),(988,19647073926779507122053142),(990,139104396075209),(992,133605831123122),(993,1139547061408858332),(995,72846451628433328498606256),(997,1135006073687965820),(998,98416425255046),(999,37782916796576829731733536),(1002,1139544861982884049),(1003,1094495670428213395),(1004,702640713217220636),(1005,8412701696994047139994),(1006,133605830647955),(1007,1139539913106604205),(1008,126457931284614),(1009,14020088512500852293692),(1011,8560329705972183711912),(1012,4464634536726974890016),(1019,133605831172274),(1020,8966135553747634798738),(1095,124806650757288),(1097,9298249016208954138736),(1098,1008889889078911009),(1099,1966310),(1102,16913318012),(1104,16242262130),(1113,16644964472),(1114,15436873824),(1115,125359158362321),(1116,16108011694),(1117,2629919),(1118,19647258425742143007178777),(1119,9298276039463032791218),(1120,10551947470165694996502),(1121,71032804604061406065131658),(1122,1292568830941724704),(1123,3449209),(1124,123315045737123898500644930),(1125,1445790178681356344),(1126,36574286156377732283760672),(1127,132506990485703),(1128,1094503917638443206),(1129,125358554316953),(1130,8523413684433464967302),(1131,4464634536726169583648),(1132,11806208973588706598929),(1133,29319845686869884500393998),(1134,4464634519132641361952),(1135,3383611),(1136,4612122900030191558685),(1137,16175112400),(1138,4464634519132372860960),(1139,614091710584585833374241325254),(1140,133605428519114),(1141,125358554357963),(1142,8265127720761850642528),(1143,8855419025868775497821),(1144,8855301932278463569979),(1145,10551947470165694996494),(1147,1094477525801844870),(1148,11437526296992653131814),(1149,136355885498548),(1150,10551974489564368805902),(1151,2629947),(1152,309514328670813196232205615135),(1153,1139543212648366288),(1154,1026941125657837718),(1156,1139547611231568050),(1157,19647258394216945615552526),(1158,1139544862318362829),(1159,1008927827197239452),(1160,16711975116),(1161,1445708812874547232),(1162,16926990787607296603275286),(1163,1117024664487215302),(1164,3383643),(1165,127007083511974),(1167,2580767),(1168,16175112368),(1169,9150566931049000927325),(1170,1139536065151606984),(1171,15302492313),(1172,1589806406616612896),(1173,96723215973969593341706272),(1174,2629943),(1175,7084252339176946802713),(1176,1032515439619671655611281924127),(1177,1085494517279613073),(1178,16980418780),(1179,16926990841650492131721238),(1180,1139536064883155144),(1181,14315123807345938333762),(1182,16980418748),(1183,16107421726),(1184,1026942225773822109),(1185,16107700288),(1186,1094504467595583658),(1187,9335137994166656278737),(1188,1085494517078286505),(1189,8707921672960638042284),(1190,15704768542),(1191,1134992872366907451),(1192,9335137998015349399721),(1193,9298212941231439749181),(1194,12885426223),(1195,12886327360),(1196,2398328957001978265617),(1197,114852565094406981922807837),(1199,1116991675178483832),(1200,9150670557827942449320),(1202,16174882992),(1203,16108044462),(1204,1026944420635943057),(1207,544759813427198308464242081834),(1208,1139543212648333516),(1209,1026941125725356232),(1210,3039543),(1211,1135037413930401964),(1212,1085492869623087313),(1213,1139544860908806325),(1214,9335169527061702738093),(1215,9150639008432972570679),(1216,10551803352778528759833),(1217,9150449851754151936057),(1219,1445688469694529562),(1220,8892357587952868163744),(1221,6863008486290155315225),(1222,1693419988129865753),(1223,3121467),(1224,129207784136843),(1225,8892393616199057277072),(1226,11806461178466844147744),(1227,1139543212648317098),(1228,111834973429807369564209202),(1229,1139544862318485724),(1230,7084261359569871495198),(1231,13651108582383788974135),(1232,9335079442422691348680),(1233,851278747542053002),(1234,139104060407989),(1235,11585073225236054728730),(1236,58336906516558436010918024),(1237,1085497268072218825),(1238,11806479192865622065184),(1239,8892375604000980631728),(1240,1135040155125456974),(1241,128653061644312),(1242,1884334),(1243,1139539913509134509),(1244,16980476117),(1245,76473708734155477493702856),(1246,7084252354570109820987),(1247,125359426871453),(1248,125359158296776),(1249,15302631633),(1250,120410617782426),(1251,74962293209726508034818248),(1252,9335169527061367193780),(1253,15302664396),(1254,11437499272096421175334),(1255,1026942225169875094),(1256,125358554316999),(1257,1884319),(1258,1589806406348177440),(1259,3579082717203525926944),(1260,1094498968963555482),(1261,1013430326775750810),(1262,14094508182),(1263,436899193714614294),(1264,309504657042854804172140847118),(1265,1013430876196315281),(1266,1099011915513651410),(1267,1053941280395296874),(1268,16926990841650492131688462),(1269,563003284097794077),(1270,1085497268139204777),(1271,1121528813870252208),(1272,125359426732185),(1273,132505110650929),(1274,13873037025297109024817),(1275,3579028655864109285398),(1276,3579028655864109285390),(1277,72846488431799445993488416),(1278,86446239585456102966550550),(1279,8412665669296741482634),(1280,131956832206944),(1281,12765709902292852490266),(1282,3579082731498653351962),(1283,1085494518957400233),(1284,1585320400450560032),(1285,626471110792954177138867257500),(1286,55616491349509745386070151),(1287,851282596369686674),(1288,1139543212648112304),(1289,1044962120432017543),(1290,129206173704365),(1291,10551893412126692392977),(1292,16309305557),(1293,1040418382992457758),(1295,11879669806),(1296,1121529913046130869),(1298,1085496718383489169),(1299,1139547611231781084),(1300,1139540462862180509),(1301,1711502556964552764),(1302,1058466873409683661),(1303,11437499272096421175318),(1305,96718677547955175890878481),(1306,1139539913106366621),(1307,3514715),(1308,1026919682631098536),(1309,1062978719844090060),(1310,1697892797673570336),(1311,1085497267669303441),(1312,1139544312227045589),(1313,9335151508814030446797),(1314,127007686975511),(1315,133055538421906),(1316,76473228997194221915807808),(1317,1044962120431968425),(1318,1292568831210225696),(1319,284744042757759830836367278102),(1320,1139544860908806301),(1321,1121528813870399654),(1322,98967590600782),(1323,864777994169081871),(1324,2271889873848535090615370251567138),(1325,7084346957107501006992),(1326,5903674262249538740366),(1327,12765709898993713274909),(1328,1139543212648267957),(1329,777500098112323837167787278395),(1331,1139536064882999453),(1332,626470506366937860168507170961),(1333,11806208974138932191257),(1334,1094504467595583690),(1335,132506655146185),(1336,1044962120432017577),(1337,9298244509318174605513),(1338,139104530219221),(1339,1139544311555612853),(1340,8412584596254762442891),(1341,1085496717980950733),(1342,62871706699349633019265160),(1343,1085492869623152800),(1344,2150183021712667094620374800023562),(1345,125359426347153),(1346,76473450479742294387597524),(1347,37783396492972694723559456),(1348,58337349238422802915295372),(1349,981870484633411611),(1350,626472622208501129055070486728),(1351,15705358383),(1352,9335174022963675136160),(1353,16926990841650492131713038),(1354,72846340947973834312122568),(1355,837769598330101899),(1356,136355549880497),(1358,15704965174),(1359,864790096045736000),(1360,15704719384),(1361,14020088505352482938909),(1362,123615100291544634567647238),(1363,1917087),(1364,122105197422654854925770786),(1365,9298244509318241558704),(1366,1094503917571063974),(1367,1094503917638443174),(1368,55312968343251016309014559),(1369,1139543212648366256),(1370,1094501163355758726),(1371,1139547611231781052),(1373,9335115476167445512380),(1374,1085496717980590253),(1375,990912328102027403),(1376,1058466873409249419),(1377,123159598211216),(1378,9298244509318174744777),(1379,1121528814205984944),(1381,75264524642109965081100456),(1382,10603585566),(1384,122408351372412926619615298),(1385,11806461196059701379097),(1386,10847144909444330348550),(1387,123617129618052973334986786),(1388,117570471193471488694116358),(1389,1085496717511073962),(1390,117570471175457090184601610),(1391,792729752825061391),(1392,235851754471456),(1393,9335137998015349260457),(1394,1139543208688459933),(1395,15436562490),(1396,1139543212648267893),(1397,1026944424863801489),(1398,1139547611231649980),(1399,11843327642267988451354),(1400,13023919262985399754778),(1401,132505983910064),(1402,262474119626695491017844785186),(1403,1139543212648169648),(1404,72845455256526777952116878),(1405,1085497268072161425),(1406,1085494517279621265),(1408,9150404801458388541468),(1409,9298276025712023183453),(1410,2398346971400487747601),(1412,1121528813870096557),(1413,15033172015),(1414,1884207),(1415,1966127),(1416,1062978719373934731),(1417,9335137998015349203089),(1418,1139509673315147823),(1419,8855419025868774957083),(1420,86742825904327641916506138),(1422,37782289463144991374442527),(1423,53198971783200660266270860),(1424,6493974569610130817105),(1425,1103507265045233832),(1426,55617266144289887205113992),(1427,986374640459890766),(1428,55616823422429918951276689),(1429,1031429878388105249),(1430,68916483177718935928864908),(1431,1116992768381034553),(1432,810742502202245148),(1433,1080962878159519856),(1434,864776896872300577),(1435,9298212975316300472413),(1436,1008911880251097121),(1437,1026919682966642856),(1438,1049464069583937707),(1439,708167595791306904534069272598),(1440,128658297012282),(1442,864774697848676383),(1443,711652310518341665),(1444,869293696008462448),(1445,8634085138372831223839),(1446,869295894763380881),(1447,73147133381172415805235314),(1448,8043649714780571410522),(1449,76473450479738993033724076),(1450,9298140900131283918875),(1451,1117015866649149592),(1452,1053963273782313099),(1453,9150593983438795243670),(1454,564558995374124356240726499467),(1455,11585046203638290464813),(1456,8043618171438351753274),(1457,981871590654828571),(1458,9297870667660967288857),(1459,8855148809893817745441),(1460,67706967192906584519057504),(1461,7121271974300937879709),(1462,8892357587952867737753),(1463,8486484144393913065499),(1464,7121289990348245041297),(1465,8264843959342521901081),(1466,8486484127351483146333),(1468,11584825526706189361181),(1469,11585118260681968443421),(1470,8928926776787827171359),(1471,1499182),(1472,136355549855864),(1473,864778000075071521),(1474,16108011703),(1475,1008911879848984609),(1476,55616380669045303061651592),(1477,56825306493165181198278796),(1478,1139531116342124698),(1479,8486367051903113371681),(1480,626472622208528154501192302766),(1481,74962367019223544285446278),(1482,76473450479738993235148974),(1483,309521584070576447955862290461),(1487,8966144560946687983763),(1488,626470505333803039618333343776),(1489,702645114417717281),(1490,1094503367077224661),(1491,15704997946),(1492,309521584070553915114385768480),(1493,309521584070553915114117136413),(1495,16107651130),(1496,73450877644759643230740680),(1497,9335137998015014060236),(1498,15705047104),(1500,12765561280206010277919),(1501,9297807599670978142223),(1503,8265123235304366096417),(1504,1008911879311573025),(1505,8634085138376321482785),(1506,1917121),(1507,15436611648),(1508,15436824666),(1509,1425487),(1510,1135030266232520905),(1511,12886204480),(1512,1302607),(1513,15705260122),(1514,1581102),(1515,27808651527886044909617183),(1517,16107962464),(1518,1884353),(1520,16913350780),(1521,1966309),(1522,16107913306),(1523,138554572243023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2557794,get4 s2557794 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2557794 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141c1dbc59b0741 0x282c3678a750992 0x1c5a1e6c0cb09e6 0x26d2206c7590322) (w 0x40c1e6802f06ce 0x112e59a884c879b 0xd9c018859b1619 0xd2449e8a670206)) (q (w 0xbe06583cd005e 0x32e43d81890f2d 0xd94017836b05f5 0x1c54206402f805e) (w 0xbee4d8885a8207 0x1bea0a4c14910b5 0x1f8a1e6c95b131e 0x236a206c31b131e))) (q (q (w 0x138a1ffc40307fe 0x192435e816d0802 0xffc24686b91232 0x14c418785e087ff) (w 0xc2187c30303aa 0x28542ce445d8502 0x164451d44858aba 0x1acc24544898836)) (q (w 0x230427d448b8c82 0x17c0ad44cb82d6 0x135e1b3803089ab 0x20ca26cc3611065) (w 0x22ec3ae44df86c6 0x18e446c44f591e6 0x4740b644fb823a 0x111c05586928a3b)))) (q (q (q (w 0x14a4182820e888f 0x8f44f741e983d2 0x2ac0b5420f8d6e 0x2162055c0e3020a) (w 0xdbc071c7e50b02 0x624182c795047b 0x14b623e809e8a43 0x14b2298c575114d)) (q (w 0x137a296c10b01b6 0x26a430144df8a42 0x54e1a7834b02a6 0x2745a6828b0c05) (w 0x42e085810d01b2 0x14c641982910a61 0x27401c810f16b9 0x14426c87e50a62))) (q (q (w 0x1d4c419888b00be 0xc24301410f8e62 0x27c4e1816289b3 0x2162298c88b0216) (w 0x15c444c45918ae6 0x180c2e58a990a36 0x194148828b114e 0x13622e5c77500ce)) (q (w 0x172c1c284d9861a 0xb40a9853100ca 0x1a6c012802b0042 0x1d4c41980c1021e) (w 0x1a6a010c7750e62 0x17c078802d81da 0xa2c58f40c18eea 0x5641a7834b0c06))))) (q (q (q (q (w 0x3063ba80c10216 0x11f40418b0f0fc9 0x2cb405c80db0d36 0x2e6012888b014e) (w 0xe405c804b0059 0x941c2834b0c06 0x364544402589b2 0x9404b828b0c06)) (q (w 0xd3c18a8b4c804b 0x84060802500ca 0x5f43a987310eea 0x137c3ca8183030e) (w 0x86290883302ea 0x115c08888b7014d 0xd3c5a6815f02b2 0x96445828500ca))) (q (q (w 0x11f4016c591114d 0x180c1458039014e 0x9444580db01b2 0x56401c8b4e8173) (w 0x9426c80b90232 0x5545b886028173 0x180a060c4d901b2 0x46401c809916d6)) (q (w 0x9426c80b90182 0x61c0be87310eea 0x20cc0ba83630f2a 0x29a012c0210a42) (w 0x58c08b80b99386 0xd3c5a681151116 0x180a060c28500ca 0x13641a581511652)))) (q (q (q (w 0xe14148802c8217 0x1dd406084d90216 0x5d40c3817d0e62 0x9401085211066) (w 0x961b187948043 0x8629088330042 0x843a981830049 0x2a0a010c5211066)) (q (w 0x30601088791116 0x304398817f0049 0x2df401240c18ea6 0x5e401240c18182) (w 0x1dd457982910e62 0x85c44584ed098e 0x304010887902ea 0x9423c8978804b))) (q (q (w 0x30401088791116 0x3062ba87e4804b 0x9601288a706c2 0x21e4445847f1249) (w 0x11fc263410b8042 0x21e444581910eea 0x1cc401288330042 0x1e541b780c0821f)) (q (w 0x222c4b4877502f6 0x94419802110f2 0xbcc1bb40c1821e 0x165c40082630a3e) (w 0x27c41fb836d0b3a 0x109c19e8481115a 0x5ec3ca810b115e 0x30445389690eea)))))) (q (q (q (q (q (w 0x20cc445802110f2 0x29a060c10f004a 0xb2085c15b0226 0x21e444589f10836) (w 0x21e40ba84ed0042 0xc12010c0c10042 0x20cc01087530302 0x4bc0ad4021804a)) (q (w 0x3d43d4402580be 0xfb41ed402d81f2 0x43e14d88188183 0x3ea0a9c73d1305) (w 0x108c27642858992 0x156416541a18342 0xc162b38a288597 0x209c40787090ed5))) (q (q (w 0x27f4265880c862b 0x115e2ac8aba86ef 0x132e2a483eb1475 0x265c38c82370c19) (w 0x6043dc44d98ace 0x60445e44df81ca 0x14c659788228a43 0x172e2b784f3112d)) (q (w 0x292156c11f0559 0x2db22f0c087006e 0x1382301c217098e 0x14a42cf46098946) (w 0x19c20f80a68c77 0x195606a815a883f 0x24942628527135d 0x1a4e0fe8a58898b)))) (q (q (q (w 0x2332301c1a90c05 0x16742cb82630a3e 0x15644e1860c8d37 0x77c27b85291206) (w 0x17fc29e848c8d3b 0x1bee57984ec8a7b 0x1c2238ac46b1375 0x3f434f471982f6)) (q (w 0x1cb441240fd81ee 0x207417988068e5b 0x219c09488188e6f 0x1ec65a288268e7b) (w 0xc621f4c3e90c95 0x18b633b87070c5a 0x1ee60e9856712c1 0x2dea04dc09b0559))) (q (q (w 0xab614d8981123e 0x204e517892d0eb9 0x1f6a3e3c47d0f8d 0x22843ba886907a6) (w 0x14844f5811b0252 0x244443c875305e2 0x222c236847508e2 0xdac4008bd10f2a)) (q (w 0x1f941b088330666 0x8dc2a547e58b02 0x15ec01848618c1a 0x1d4c23d88ac90df) (w 0x21d644582f105e6 0x1f9617987e51159 0x21e6457836b1002 0x1d4e07289270ea5))))) (q (q (q (q (w 0x21a431f8adb02de 0x21e43ae84f50d0a 0x1e54010888b115e 0x1ac1b58801047a) (w 0x232c4cd406b84be 0xf6c25d8379115a 0xe841958875158e 0xfac22b84f700aa)) (q (w 0x2bdc4cb854f0a3e 0x1ac2ac8a111566 0x84445825b04be 0x1ae1b5880110b2) (w 0x5c212dc5591371 0xe841f583ed0d6e 0x15642a7888b04b6 0x13a212dc99709ee))) (q (q (w 0x15644678a110a4e 0x96e4cb84f704b6 0x2b1c27b82cb0995 0x2bdc50885591116) (w 0x21a449c899a8597 0xc742f481290b72 0x1a1434488df118e 0xb2c45682f306f2)) (q (w 0x2bdc28f84570656 0x84412b8a111566 0x1e54010888b04b6 0x96e1b58801047a) (w 0x25043ed88c3092d 0x4a408e88690eea 0x222c46f831d0236 0xb2e108823d0f2a)))) (q (q (q (w 0x8434287e50eb9 0xb2e10f82ca8977 0x21a44828adb12e5 0x1c4447980e10236) (w 0x844458073142e 0xb72274c23d0f2a 0x9841cd81e10ea6 0x13a439882830f8e)) (q (w 0x1e5444582cb10f2 0x1ac1b58801047a 0x18fc12d88af0666 0x285a035c8590cd6) (w 0xe5449987310ea6 0x18fc2be889900d6 0x200412d88af0976 0x1e54010888b06d6))) (q (q (w 0x2f2c42c88a7047a 0x206c2c888a110b2 0x20cc1a088588043 0x18e41bd40218042) (w 0x8f61f58a7c80d7 0x96e57b82091205 0x19d2130c395124d 0x6a427642cb85e2)) (q (w 0x284422b41a9899a 0xf144e044bb95ee 0x11fc54643c58232 0x17544e8447988f2) (w 0x270c57944e98bea 0x17d60c087b08b23 0x18e65c187490f16 0x104e20b841310ed))))))) (q (q (q (q (q (q (w 0x1b6207dc4bf01f5 0x8e21cbc3970866 0x10e42d942398a0e 0x2e3410944178b9e) (w 0xa2c18683848ceb 0x1e0c0bc87208db3 0x102081c1030ec6 0x4042fa40418736)) (q (w 0x86610c86e28beb 0x7a20d8c1b10db1 0x67c01241e9851e 0x1b661ce8a42804b) (w 0x1642165c1810595 0xe7c1cb45919242 0xe7e471856a872f 0x2aea2b5c8e3138d))) (q (q (w 0x59459f46e3927a 0x6f60de8a808e23 0x1a4a27dc17b09f5 0x120423c44fd89fa) (w 0x1206281869c88f3 0x982296c1a50a59 0x11b438a42618732 0x1c4134806a8d27)) (q (w 0xc34184800880d7 0xd1c1a2888e80e3 0x1c564ce877e8d3b 0x1672398c1210ed5) (w 0x2eec3cc45698ad2 0x63c5b987488ea7 0x1e5608f83fe8eeb 0x2d2a217c42f0899)))) (q (q (q (w 0xd9c40b444d86c2 0x15e45e983ff0252 0x1dc23d8c5810062 0x1ec459b84a515ca) (w 0x16040188279089a 0x139c2bc8bd30ade 0x167459e8596889b 0x1ec61a1855b0996)) (q (w 0x51c0a1804d02c5 0x50e11f815c809b 0x1e1c42581291015 0x1f1e54b8222847f) (w 0xac621f82b10b6d 0x1faa065c0cb1069 0xbcc45447378e6e 0x2eca3f2c7ff1062))) (q (q (w 0x114c2f148018f62 0x2bb41208a2688a7 0x178e179875c8483 0x217240dc0ed1711) (w 0x3b406648338946 0x1d8419e881e90b3 0x17442ca4869929e 0x136026815c8b2b)) (q (w 0x226a419c8331095 0x154a43ac85b0afa 0x15aa2a4c5490472 0x4e43d4455388d6) (w 0xa6c45748798276 0x221618e831f0666 0x2a5232bc6570a9d 0x1ca2228c4511386))))) (q (q (q (q (w 0x64c3b588270322 0x20c420788228323 0x173451082c28327 0x139420588c8881f) (w 0x89c0de45cd89c2 0x222e18d83190092 0x114244cc3610c71 0xa6c1e648a18a4a)) (q (w 0x229e2ba8030879b 0x228a358c6b10919 0x22b641787fd132a 0x1d82457c5790ee1) (w 0x2a2c406811f0706 0xe0e245816a823f 0x208a245c8af0ecd 0x1d52457c7670662))) (q (q (w 0x279a45bc83514d6 0x9f457148bd8af2 0x1e4c0bd87729187 0x232e02089ca82f7) (w 0x2182466c0071569 0xfd44f745618ac2 0x13ec4074861958e 0x233e3b5878b104e)) (q (w 0x1c6246dc4f30fb9 0x1bc2471c331130e 0x29ec3d846f1899e 0x23d60c6876a8f63) (w 0x201a483c0fb12e1 0x1924460891d86ce 0x13942c585ec923f 0x54c48f86c70dfe)))) (q (q (q (w 0x24b62ba8031106a 0x24b42038a49106d 0x1bfc27286090bda 0x54c41a891f0d8e) (w 0x1fb407284dd0bea 0x10c095491f8e82 0x2ac16e8a2f0036 0x18dc33988fd02d6)) (q (w 0x15442f586ff0c92 0x101c48188370b76 0x17d43d3882109ca 0x2472055c0e509ba) (w 0x15460728673145e 0x17b428f80ab0325 0x154436386ff09ca 0x54c3f68835123e))) (q (q (w 0x2ae3a084dd0bea 0x20dc481858b1061 0x26342f685bb0a3e 0x111a2a8c4070dfe) (w 0x6c03b858b8766 0x5ac084810505ba 0x192431b867311fa 0x139427083e50aa2)) (q (w 0x17d43d388211052 0xb7203bc0e509ba 0x192433988fd04a2 0x2ac01880770d8e) (w 0x1fb441a874101ca 0xdbc1d3407782a6 0x2bdc12d82928157 0x11fe23f84b28aa3)))))) (q (q (q (q (q (w 0xb3e2ac82cf1765 0x294c56382011595 0x1cbc0c287928403 0xa7c1db45f59062) (w 0x1e9e22b8902876f 0x10a43bd83f30925 0x57a414c3bf0876 0x2c02f80dd059a)) (q (w 0xb3649a842e81bb 0x10be3ae88bb1181 0x1e3e3c78b1d10c5 0x168217fc2ff1649) (w 0x33a45dc3f307ee 0x153a48ec21308de 0x82c1de455d8aba 0x1bd42f543bd8a32))) (q (q (w 0x16242c787ce923f 0x4bc04081728b13 0x2354230879a8b1f 0x248443089108f9f) (w 0x70c4478a52925b 0x163e0cf858e926b 0x253e1a5834f001d 0x16cc28880c308c5)) (q (w 0x2b62288c5f10b5e 0x1be0b7816b00de 0x256e24e8a611605 0x2db2010c3670041) (w 0x42210bc2170966 0x159c30640918122 0x694085495d868e 0x1544216897c8217)))) (q (q (q (w 0x8601080e28aa3 0x1f42071c2091495 0x285a3e8c35f06d6 0x4843b1496182fe) (w 0x25ae2b9875092c7 0x1d2c4bc896d8e8a 0x26060208aa092e7 0x1d0419983670e7d)) (q (w 0x1d142c080310502 0x1c1c2fc85550b3a 0x260428f85e70dee 0x11944b9874b1396) (w 0x15c43a6497392da 0x25e42ad85529303 0x272c23689810ea2 0x1b422a9c4650e96))) (q (q (w 0x156c4a282570b02 0xe0449587408da3 0x24ae0ba826306ca 0x26b42c0845d0e81) (w 0x1bfc347892b0e7e 0x2a343ab85bb0bce 0x29fc0ba86d10042 0x1d14236875508d6)) (q (w 0x167413180410a3e 0x11944bc89cb0ab6 0x1f8a22ec5530e96 0x179c37b870712e6) (w 0x1d5c01780210b76 0x117424e89250966 0x272c23580410a3e 0x25ac23687550e96))))) (q (q (q (q (w 0x10ec53140418e8a 0x26ca22ec0210b72 0xc72020c7450082 0x16043a241bd837a) (w 0x154e1b7846b8e76 0x24ea368caad0041 0x9237bc49f0942 0xc8c010402581ba)) (q (w 0x1d242a98b4681bb 0x11ae1b0846a8647 0x1d022a9c7f70041 0x8239dc32308d6) (w 0x1043a447f79262 0x1c7403987f0924b 0x1ccc039885a8e3b 0x1e1c4fc884c9257))) (q (q (w 0x3ce0798a7e9263 0x102284c5091645 0x12dc24b496b81ca 0x16de2db802092e7) (w 0x1b8e2ce83c10dc5 0x824c0cbb10041 0x13cc4a546cf8d9e 0x2424010498386ba)) (q (w 0x26160178a269213 0x14f2466c8cd0041 0x202a29ec6b30e0e 0x160442e884b163a) (w 0x263e1918740930f 0x1fc440582ad0ecd 0xab63c3885d0e8a 0x1c4e38b81810e25)))) (q (q (q (w 0x1c4c0cb81850e71 0x4a4199831a830b 0x1b542e989e4832f 0xa6c175888a8ba7) (w 0x19bc50b471383f6 0x2514010466f8822 0x103e279840e8e2f 0x1ce617d88330fd1)) (q (w 0x8221dc43b0041 0xaac01042a7854e 0x17462e880208557 0x822d8c5b10041) (w 0x16cc01045af8b5e 0x16d62da80208b67 0x177a279c4f30041 0x23dc01045df8b46))) (q (q (w 0x77e2d181de9117 0x82221c5a30885 0x173c01045c98b92 0x10e621c80208b9f) (w 0x82220c4410041 0x168c15b443f887e 0xad62d182b4856f 0x13c2157c2af0041)) (q (w 0x168c27b44f18b46 0x23de2d188fa89ef 0x8247dc9d90041 0x29040104945944e) (w 0x1b5636a8020932b 0x820b8c5a302e1 0x234401046b58d6a 0x1f063e0802091a3)))))))) (q (q (q (q (q (q (q (w 0x821e3c3c70041 0x1a4010499d94da 0x26a62d18a8c80d3 0x823e1c5a30f85) (w 0x286401048e791ce 0xa7e14f80209363 0x823ebc7d70041 0xb0c01047f98ff2)) (q (w 0xeb61d680208587 0x3222eec5a30bb9 0x22fc01040c98b46 0x1aa63548020917f) (w 0x224a4bec5a312f9 0x168c35d48938b46 0x26ce55b80208d77 0x824dcc5a31391))) (q (q (w 0x9cc010479b8f36 0x1c6e38d802084e7 0x824ddcaed0041 0x29dc01046618cc2) (w 0x271e51080209383 0x8230ec61d0041 0x1b7c01049c993ca 0x27462d18b908dbf)) (q (w 0x1c0207dc5a301f5 0x2e4c01047018b46 0x27965cf802093b3 0x823eec7dd0041) (w 0x2e94010402f805e 0x23a6474802093e3 0xc3a17dc5a305f5 0x168c142430f8b46)))) (q (q (q (w 0x27e65578020850b 0x176a240c5a30901 0x168c52345db8b46 0x11e62d1847893fb) (w 0x8220bc4170041 0x165401042418482 0x22162d188848b2b 0x82158c2b10041)) (q (w 0x166c01046f18de2 0x236e46d80208b37 0x15421dbc3b70041 0x1f3c01045518b46) (w 0x20a641480208f9f 0x82483c5a3120d 0x260c01045118a22 0x26164c280209307))) (q (q (w 0x822e5c5cb0041 0x103c01045d38ba6 0x103e2d187388043 0x206223fc47f15d5) (w 0x66c0cc45a391e2 0x1ce61798baa8333 0x282e2b785250aed 0x129c19b85410639)) (q (w 0x9dc00643378242 0x10f4014427784f6 0x19ac517427b8272 0x15942b145418d0a) (w 0x158e0ee860d0c16 0x51e05d814702bd 0x26a2191c19b0645 0x26a61cd839508da))))) (q (q (q (q (w 0x299a50ac39516ad 0x16043f84a1988e6 0x28860ba84ec943b 0x288e3fd85710ffd) (w 0x122a513c7070bf5 0x165a245cbd3094a 0x24e42b383c3077e 0x1dec4744a2983b6)) (q (w 0xf04216847d12f2 0x76c514860d0476 0xf2a514c567078e 0x270c2cb43cb884a) (w 0x159c0ed89390a5e 0x28c62f88598884b 0xc1c2b3860d0476 0x18143e14307884a))) (q (q (w 0x25f411d856703b6 0x26e2183ca29060e 0x112a1a3c1d9068e 0xd5c109836f1796) (w 0x5d40ed80f306a2 0x159c14386e2884b 0x26e6017860c8c0b 0xc1c212856712fa)) (q (w 0x11dc4a38a909453 0x2b1c2bb447782ea 0x76c0c882890976 0x159c5148303084a) (w 0xf2e29783ca8513 0x76c1e58a670609 0x15ec26d43cb8ace 0x14be268847a884b)))) (q (q (q (w 0x66c4c78947860a 0x28a4181828903b6 0x263c0ed852e9483 0xc0c14483cb0332) (w 0x109441741999452 0xe9c5208199146a 0x28a418182890796 0x209c4a388948333)) (q (w 0x76c14483cb0332 0x28a423b8a290606 0x9e4565419983b6 0x2442144c1d3158e) (w 0xf2e0ed830509a2 0xf2e1e5835712f9 0xc1c1ab85671371 0xd4430243cb8796))) (q (q (w 0x1c241988aee86a3 0x1dc441788170242 0x147c2f6442590ca 0x26dc54784d688ef) (w 0xd9c5a0452f902a 0x14bc2bf8031157a 0x1f542ce452f89ee 0xc413c84591462)) (q (w 0x18162b381db0afe 0x226c2cc853b1415 0xbbc17982630b8e 0x1a14384837b05d6) (w 0x269c33c88df0dd2 0x20b43db887f0662 0x17dc3028b6f0ede 0xf2c0cc8567044a)))))) (q (q (q (q (q (w 0x14bc14d830706a2 0xbbe4b18824844b 0x1e9c3068421121d 0x149435b8b0903be) (w 0xa262b381db0512 0x127426284e3101d 0x1b0c2f485b90c0e 0xde4344868d118e)) (q (w 0x147c40e8737100e 0x1cc442f44218b32 0x237c36189a709c6 0x2bc2297c6850d1a) (w 0x20943b184e30242 0xc562978379062a 0x2c04179812110d5 0x1b1c31189a705de))) (q (q (w 0xb5418a864709c6 0x101c210849d098a 0x25f4195823b085a 0xc1c1e58289068e) (w 0x159c0cc8351044a 0x17a2090c2d503b6 0x216c41182ef947a 0x4843e143158a62)) (q (w 0x159c16a82250512 0xbba090c3cb060e 0x5245da822585e6 0x166428f83510332) (w 0x1ee437182370e2e 0x26ca0ccc1210ace 0x9044e18567085a 0x66609081db0332)))) (q (q (q (w 0x18341838121005d 0x6662b381990476 0x181c11bc307005d 0x4840cc85b90ace) (w 0xcac11b860c8333 0x48609085670332 0x66616d81bb05b1 0x6ee184830d0019)) (q (w 0x1b5c11bc2910b21 0x15ec36242418426 0xb6650c82408513 0x8de16c82370ad9) (w 0x133c11b88d30c71 0x24f211bc24109a2 0x8dc4388b2b06a6 0x90649f82378482))) (q (q (w 0x229a16cc3bb1235 0x18e443b82ef86c2 0xd1e0b284cd046e 0x272c3a581770ed9) (w 0x5de0b287750992 0xd1e0bb8183068d 0x8dc1a385750ea1 0x133431c83610062)) (q (w 0x18e20bbc16502ee 0x90211bc4cd179e 0x906266817706c6 0x21341b783bf0345) (w 0x8dc0cd88710742 0x13441208639131e 0x23d20d1c4cd099e 0x24bc41342378336))))) (q (q (q (q (w 0x272a11bc98f046e 0x68c11b84c91056 0x1d2c0c6876c8483 0x8dc26482411396) (w 0xd1e1b182418346 0x13241a3878d1395 0x63c3c5434782ee 0x68c1a38363031f)) (q (w 0x19d20bbc24102ee 0x30c38d41a392e6 0x9063fc85530fba 0x21821a3c57d0ff5) (w 0xb1415a43518506 0x6560ca87a8856b 0x29521e5cb0310f5 0x10862b7827d117a))) (q (q (w 0x20da262c2f306f1 0x2142264c869137a 0x109c14944cf8afa 0x76c0eb85971242) (w 0x22220ebc5070a0a 0x75e01881d70aea 0x140c26785191101 0x152c21044cf8a0a)) (q (w 0x75c5f1892104aa 0x76c28181dd099e 0x160442841d78a0e 0xa0c21441db8062) (w 0xe741cc85971242 0x76c0eb85070a0a 0xa040ed41d797c6 0x75e0eb8be31242)))) (q (q (q (w 0x1eca0edc46f12d5 0x1640ad41dd8d06 0x69426a404f809e 0xe660c4883084ab) (w 0xe762648869100d 0x1326433857110c5 0x84a03bc0770f05 0x2f52027c175009e)) (q (w 0x2c3c01844cf961e 0x140e0eb8a7889ab 0x1352221c443005d 0x75c54145058106) (w 0x2aac2ad89268a0f 0xa341c2835313da 0xa360eb81a7061a 0xc414685291619))) (q (q (w 0x4d4017428d86c2 0x23540ac816309e2 0x249c239853700c6 0x142c9845f08ea) (w 0x58a22fc1d701b2 0x364493845100c6 0x3422f847303ae 0x69c1af8b5d050e)) (q (w 0x18e0eb850306c2 0x16402b855d0cd1 0x4340dd806102b2 0xc4146850300c6) (w 0x3fc0d384cf06c2 0x15e0eb835f000a 0x15a202cc1d70f61 0x75c1d04061850e))))))) (q (q (q (q (q (q (w 0x4360eb88ea80c7 0x270a143c1d7124d 0x75c49c428d83ae 0x117e0eb89ca8743) (w 0x25e2297c1d713fd 0x75c36a453783ae 0x3e0eb800e8a97 0x22006c1d70019)) (q (w 0x75c488400983ae 0x15a60eb89708abb 0x1a22b8c1d714fd 0x75c542406983ae) (w 0x165e0eb89888b27 0x1f522e3c1d71281 0x75c23d460583ae 0x181e0eb88e688f7))) (q (q (w 0x299a33ac1d71209 0x75c24d468383ae 0x1b560eb89a08937 0x108a014c1d70051) (w 0x75c4d7442383ae 0x1b8e0eb89ce8daf 0x29a238dc1d70e35 0x75c4b4473183ae)) (q (w 0x1db60eb8a388e97 0x1e723c6c1d70fb5 0x75c4f2479d83ae 0x12ce0eb84b28f63) (w 0x131a3dbc1d7137d 0x75c23e44c783ae 0x2e60eb80b888fb 0x14b222bc1d708ad)))) (q (q (q (w 0x75c0d0452d83ae 0x180e0eb86028343 0xf123dcc1d71675 0x75c0e143c583ae) (w 0x13a60eb84e88387 0x11e225cc1d70971 0x75c038447983ae 0x11460eb845080e3)) (q (w 0x20023e1c1d71195 0x75c45047d583ae 0xede0eb83b68fb7 0x24d23d3c1d70f4d) (w 0x75c4a747dd83ae 0x85e0eb82168ff3 0x3ca400c1d7120d 0x75c23f40f383ae))) (q (q (w 0x20560eb898088ff 0x174a21ac1d70869 0x75c25d45d383ae 0x9de0eb82768977) (w 0x26a213dc1d704f5 0x75c0dd482b83ae 0x9060eb82408377 0xe7a0a7c1d7029d)) (q (w 0x131c2cb41d787e6 0x4221cfc39b072a 0x162e1f281050b16 0x5722cbc5791071) (w 0x1bea416c5c70266 0x214621381ad0506 0x208416582f10121 0x18cc352840506c2))))) (q (q (q (q (w 0x5fc4b086430c8a 0x25ac428872300e6 0xe241c386030e86 0x9b417581bc8123) (w 0x236433387190662 0xd8433b86851042 0x47428e86410c7e 0x1cc0bc83671012)) (q (w 0x61228001107e 0x12cc0bcc433092d 0x26c290883b0236 0x21244108743067a) (w 0x2bdc0db81b302c2 0x24cc37d8a3f0b3e 0x439184270506 0x210c1c580910eca))) (q (q (w 0x16ec4e440918b2e 0x212411284330b72 0x2bdc423851f02c2 0x210c4f7859f0b3a) (w 0x11a423e409b8b2e 0xcc429087430136 0xa0c0be83611042 0x1d941b38809023a)) (q (w 0x20ec25287948137 0x24441e817d0136 0x165c3b280010e46 0x128c1088bd68003) (w 0x18c41d83330686 0xd844d882411042 0x20241c584f30d6a 0xd84410409b86ce)))) (q (q (q (w 0x1d7438989ac8367 0x188c1b088210666 0xa6c2d686ed0d1e 0xe2c41f838d0136) (w 0xd9c404824505aa 0x165c4218091107a 0x14ac16c84288137 0x1adc141825704b2)) (q (w 0x12ea0dbc559158e 0xdf426282630656 0x2ba411241bd85e6 0x284428f832b0d06) (w 0xe1e2ac85990976 0xe1c12b899f0e2d 0x211c0de86850dca 0x15641b08821036e))) (q (q (w 0xd9c404809b1092 0x165c421838b071a 0x6ca000c0010122 0x24441e80010312) (w 0x160441c40019072 0x13cc53d83b68123 0x6ce04887d28137 0xdbc0d940018002)) (q (w 0x20e2000c0010f0a 0x600088410afa 0x442285731071 0x13cc1b382408003) (w 0x41b587ee8367 0x265c3dc8af68003 0x6de2798a070cc2 0x76415388bf05cd)))))) (q (q (q (q (q (w 0x1724486855c85cf 0xe2e1988b788713 0xe361e9852f092d 0x604880010fa5) (w 0xc942a4834307b5 0x16bc2db879b058e 0x1c00288d10406 0x24636881f109e6)) (q (w 0x16044ab80d10629 0xa4c2d881ad0b72 0x1b8411a81750702 0x106c2b881610b3a) (w 0x166c03186070686 0x147c048829f005e 0x1427988d10406 0x1b440f881ef0062))) (q (q (w 0x29840e1400588da 0xbc2cd85610c0e 0x13cc0f880050c3a 0x1636888d10406) (w 0x974048c343076d 0x1427988d50da2 0xb1e2798090800b 0x58429c83950759)) (q (w 0xa9c4e389c10f82 0xb1c02d899d0a92 0x1b44468820309e6 0x13cc48b4203800a) (w 0xb842f885b0854f 0xb9c354432589e6 0x122417282e1036e 0x1b442798325054e)))) (q (q (q (w 0x244101800511a2 0x157c1db400589e6 0x6de22d80048123 0x5ac11f85730e79) (w 0x1a142f788b68407 0x80c321863f118e 0x54c28f82a912d6 0x1be41b780350352)) (q (w 0x1f540ba835906d6 0xcac190837f1346 0x13b42db85b90a12 0x18344a28561134a) (w 0x28ec36781b70db2 0x2444ce805b0996 0x152a048c2c709e6 0x244002845b08da))) (q (q (w 0x49c0b64005853e 0xbc1c4409180f2 0x6de23e859c8353 0x5b2101ca4d02d5) (w 0x16fc27e42a7918a 0x19d2163c5ed0bd6 0x10cc03142e1887a 0x1264327814085cb)) (q (w 0xb9e13080628283 0x1e0a192c2e50dc5 0x6143a0872102fe 0xdf44c5873e830b) (w 0x1824363868f0066 0x128424f85c48067 0x278c22f437f8002 0x21f428387348703))))) (q (q (q (q (w 0x1e645b2818302fe 0x13cc35083b68713 0x20cc083884a875b 0x260a083cb0b0b02) (w 0x1672030c55b00c2 0x41c0ba823d14b6 0x267426583c900c2 0x13cc1a186070ab6)) (q (w 0xb0a030c031000a 0xc845ca41078be2 0x181c03085590c1a 0x10ac21d8443020e) (w 0xd0c0f8802303d6 0xedc46886d108c6 0x9c137859b053e 0x8e27980070752))) (q (q (w 0x90c4a581e70ed9 0x17ba013c5151206 0x231c18c88b30e6e 0x18636386c10c46) (w 0xcac03084e517b5 0x84405083e70826 0x136412140618686 0x97c03040a1872a)) (q (w 0x824105811902ea 0x1db41b08529041a 0x27e428f80a11296 0xaac05e85b9004e) (w 0x16dc23189c9052a 0x285421f82b10dbe 0xf5c1f68985038a 0x157c4ce83eb07e2)))) (q (q (q (w 0xedc00283950686 0x9e01184f3075a 0x10fc030c9b10a95 0x156c58740a189e6) (w 0x16c10f899d0062 0xd0c01180a1038a 0x3202dc4f3076e 0x2f627986ef138e)) (q (w 0x2f446a845b0f35 0x2c10f821b0442 0x13cc1db83430046 0x1f1a05ec02700b6) (w 0xaac12e81f303a6 0x1b7c28885b713f2 0x2f40e2843f0562 0xedc1a1802300b6))) (q (q (w 0x2972013c02709e6 0xb3c530405b833e 0x174c2e889c8817b 0x67e2dc85b0820f) (w 0x1f520e9c4b1172d 0xea436840bd817a 0x1b6a011c0230056 0xf8c02382330b86)) (q (w 0x5342ff80b30032 0x1c1c0b58a5f091a 0x1a1c31f89190c7a 0xae00084a70d0a) (w 0x11e41885a30a41 0x1f92059c79306c2 0x237c342871908ea 0x1d441b088310716))))))))) (q (q (q (q (q (q (q (q (w 0x4e43c9811b0166 0x206414d81330ee6 0x15ba09ec7ff027a 0x4f20a6c89711b6) (w 0x4f60a684d506d6 0x60c3f4414d8f62 0x53c454887705ee 0x18c0f3c49d08e2)) (q (w 0x1d442d985b908aa 0x3d407680c30f26 0x4f424b89c50e36 0x16ca0f5c7ff0882) (w 0x5340f541f188a6 0x7ae2c084d6829b 0x204a0f9c8931151 0x82617880e50302))) (q (q (w 0x1b8a059c5350165 0x7ac42b420b81da 0x86e5878b7e841b 0x8ce18683091665) (w 0x171c23881f303cd 0x1d443ff80b3171a 0x2714014820b01fa 0x225c5878031092e)) (q (w 0x53409e800b087a 0x1c22059c793041a 0x9ec44b40fd8a82 0x2ce05980f50166) (w 0x4f64b380051171 0x9a0a6c36f09a9 0x142b741e781ea 0x82e05981f3912e)))) (q (q (q (w 0x2062106c95909ad 0xd7c418833306ca 0xa6c10e8818847b 0x15e45498031113e) (w 0xfd442b80730b02 0x22a427682f7021a 0x11b422f84650f6e 0x86c3ff820b02fe)) (q (w 0x1e4c23787510e5e 0x293a086c507029a 0x1cba0bfc8190e7a 0xbc40bf81ad041a) (w 0x5d43a881af1062 0x1ffc237896b021a 0x5343c9820b0436 0x23c44d3410d8166))) (q (q (w 0x2c5c1b3881906c2 0x2cc0a68793021a 0x2c5c0b586410cee 0x5343c980b3021a) (w 0x11bc5b341ad89aa 0x76c0a6810d035a 0x20620d6c14d0f26 0x1e4c4338b7f163a)) (q (w 0xd7c41888ab02f6 0x1ffc1b280b3029a 0x15ba0d6c10d035a 0x6b60d6845f1056) (w 0x11a105c3610279 0x4f41b587ff06ce 0x11bc1058751162e 0x4340d680b30f26))))) (q (q (q (q (w 0x15ec44f4047829a 0xdac5c28031004e 0x8f445540eb81d6 0x188c280831a821b) (w 0x7fc50286c7088a 0x22ac08684a30c12 0x17941b288191212 0xb5405988670152)) (q (w 0xd7c4188189055e 0x11c43b814d0f26 0xdac4b340a9887e 0x2a45ad8b85053e) (w 0x3ac023843f01ee 0x31406181f08153 0x6c401c83531712 0xec41bf40c383aa))) (q (q (w 0x17b42708609057a 0x18fc46386bd0bd6 0x5ac4fb89370c86 0xb0418d8818818b) (w 0x16cc1bf82951116 0x17b427285b90762 0x19dc46386bd0bd6 0x1c32086430c7e)) (q (w 0x22a421f88870016 0x219c02388770946 0x1b420c40eb8166 0x1a4456e86a70122) (w 0x1b6000849f0dee 0x13940368a0910ad 0xf8443388870f7e 0x16e42e585ae80db)))) (q (q (q (w 0x1b436088c70bd6 0x10fc14380eb02da 0x22a406280e50ea2 0x2cc433804710ee) (w 0x1ffc0a68793110e 0xffc42b406d8152 0x21dc0a6879310ce 0xa1a075c0b3008e)) (q (w 0xd740d3814707f6 0xbdc1a9860d0ea2 0x128c03688ab0fca 0x2c075849d11de) (w 0x21dc0a680b310ce 0x2a445487ff008e 0x2cc01780ba80db 0xa1c0c3872f00ce))) (q (q (w 0x5f43b981830ea2 0x11c43b814d0f26 0x30a075c06d02ea 0x3ac1a787f90466) (w 0x20c43a8872f0ee6 0x6240c1818702fa 0x21dc0a6879300da 0x1484418406d808e)) (q (w 0x22ac4dd832b06a6 0x1af42708609093a 0x5ac4ef863f0ee6 0x1d42061c18301ca) (w 0x1b406180eb88ea 0x2cc43380a90ffe 0x11c43b814d0f26 0x1b60008614808f)))))) (q (q (q (q (q (w 0x170a001c0010005 0x430c40a98002 0x3de00083928187 0x24ea086c0010d2d) (w 0x4308413d8002 0x7c60008aa4835b 0x23220ffc00115a1 0x456e420b8002)) (q (w 0x4ae000812a841b 0x111a05ac0010169 0x42e6421d8002 0x1be000806e8467) (w 0x162a11ec0010ded 0xd9c26a40018002 0x9760b287748487 0x15a08fc165023d))) (q (q (w 0x9740c740578016 0x97626e8322831f 0x1a4a12fc1870cdd 0x5f43ca426f829e) (w 0x205c2f188a284f7 0xa7e45287fd105e 0x125a155c0790185 0x6b409e42af8876)) (q (w 0x4f616d85bd053a 0x1d5a14ec58110b9 0x20da160c38908de 0x1e6443e81890682) (w 0x284a160c85d0582 0x275427242c38752 0xb3e047877d033a 0x12618c80490635)))) (q (q (q (w 0x60443b874b0ea1 0x1e4c0bd85f50312 0x2bbc1bd43239062 0x168c29a817b06ff) (w 0x5fa0bdc8191062 0x3ac0bfc2f101ca 0xde41b982d50fca 0x20644d388df0d0a)) (q (w 0x128410e40eb8e7a 0x138427283b3002a 0x18d43618109020a 0xb6c49b80430ce2) (w 0x10e07281831526 0x139400a81270001 0x4240b588fd09c2 0x60c31a86210d86))) (q (q (w 0x1694502400181ca 0x3dc15281270942 0x18ac3178663035a 0x5c056844901a6) (w 0x60c0848105076a 0x4f405a4015857a 0x49c00d84a10762 0x5ac47e84e109ca)) (q (w 0x18c431b863f0d8e 0x17b416e82bd002a 0x437e8671131a 0x60c180e50086) (w 0x40426e836f1131 0x5e1b18546802b 0x66c4ab8183002a 0x15cc34f4015802a))))) (q (q (q (q (w 0xd8400b401b8f5a 0x5c0c38724802f 0x5e1b080310b02 0x10e18c824d0061) (w 0x2ac01885810e49 0xe9a055c4dd002e 0x5c055819d179e 0x2f443d640ab89ba)) (q (w 0x2d6279879a815b 0x1e02069c3990f25 0x20da082c8070312 0x58a084c7990312) (w 0x2c42093c06506ae 0x43c3ff413d843e 0x4a41ff8822821f 0x39449b41838666))) (q (q (w 0x22742be8b74830f 0x2f9c41941899066 0x61a0cdcbe50946 0x13120cec29b05ee) (w 0x8f20d6c9a711fe 0x1b0c0488a09041a 0x128c3e488910c42 0x8762528ae08123)) (q (w 0x12742518a61103d 0xd543418562843f 0xa960ef8a6e847b 0x201a147c28f0c75) (w 0x1cea15ec8250252 0x5423542f7802a 0xdce585803086af 0xe261c28b4d16d1)))) (q (q (q (w 0xd5c1c9c36106e5 0x118436843578a0e 0x1f9a1d9c0270733 0x7c45d43b589e6) (w 0xbbc5b3829108be 0x5d41ab818f0702 0x1edc30d401f86c6 0x63e1b1801f0ada)) (q (w 0x63c177c571161d 0xd84018801f0ada 0x11bc00fc17506c6 0x3c402b81ce831f) (w 0x1c0428281ce80af 0x27405383eb0936 0x11cc1438067083e 0x172c2d841cf8072))) (q (q (w 0x11d423e81cf08a6 0x36c06f81550216 0xacc02b811902a2 0xc3415f83531036) (w 0x75414581b10072 0xe60ba835f003e 0x1c403383bf0289 0x25404e80a50376)) (q (w 0xe1402680db0222 0x354093800e80af 0x25408a804c812b 0x2561a983850612) (w 0x2961a5834f0f95 0x7c01c80950581 0x14402b409582ea 0x1940af81470176))))))) (q (q (q (q (q (q (w 0xe1418487af00a3 0xd3c028405796a2 0x128c1c483090616 0x7c0c7809500ae) (w 0x14624e803902ea 0x15e032811502c5 0x29c23e83bd0d31 0x2560b180db0222)) (q (w 0x70c04a8067050d 0xc4402b888f00e2 0x4d409983850612 0x5d4028849d0072) (w 0x4540d54071803e 0x5d400f838500e2 0x8ac3254071893a 0xbb417a853f0b0e))) (q (q (w 0xc642f585e70bf6 0x1b9431186f50e0a 0x257c35d86130dda 0x25621584750536) (w 0x147c28685190be5 0x257c35d85e70b52 0x19e446386e908ea 0x25424b811b134e)) (q (w 0x12b4120829b0372 0x176400481c30616 0x140c3fc80a5111e 0xcac1a9834b069e) (w 0xd424e805100e2 0xe40c7801f06be 0xb7c1b080428013 0x1c3c0b386730c46)))) (q (q (q (w 0xa6c021c7e3081a 0x257a028c35f006a 0x90414d84750086 0x7b4052888f0bb2) (w 0xcac1a9834b069e 0xe41af8035003e 0x160452a40438012 0xc2401c83610062)) (q (w 0x7c0ba8043070a 0x9842e3805680e3 0x10c1c2801f00e2 0x45c05c404382ea) (w 0x2c0078065028e 0x45c1468312801f 0x3c08a804d050e 0x5d400f83850612))) (q (q (w 0x1932007c0430072 0x188c38289a7033e 0x223c5dc86b91232 0x16d2026c5d90252) (w 0x11d4229895f00a2 0x1764185804d0856 0x2d4450780a5111e 0xd2c1a781ed0ff2)) (q (w 0x10c007832b06a6 0x7c1af80350012 0x261ae8039031e 0xba007c0f11419) (w 0x134406382d30bb6 0xa1c41680bb02b2 0x206c01d809908ea 0x176c169403981b2))))) (q (q (q (q (w 0x4d4341802f056e 0x5640b1847508e6 0x3c01c81d100be 0x3e1af830901b2) (w 0x3c01cc5751691 0xc40ba801f06ba 0x16da007c00904fe 0xd2c01c401f8856)) (q (w 0x2413f8031001e 0x63c0be83928013 0xe62c08766801f 0x2400783610062) (w 0x3e1b085468013 0x2bd42d440098012 0x63c1b9404383c6 0x261b08009002e))) (q (q (w 0x5e01880ab1615 0xa1a026c4730b8d 0x22028c43b0c52 0x16045e0400986c6) (w 0x24042846f00af 0x118a038c36f0062 0xdbc00b409593fa 0xc40138668802f)) (q (w 0x3e44e9809986de 0x29e2c0844a814b 0xea405280950262 0x1c40b9846f13a6) (w 0x240ba836f0062 0x8da038c0f9000e 0x324098803105de 0x240ba817306de)))) (q (q (q (w 0xc40a782ee814b 0x2940428089170e 0x118c038800902ea 0x1c07c83a9012a) (w 0x1e4e980f90132 0x2e8c390818b0ec5 0x2165c7887280e3 0x2f2a044c105101d)) (q (w 0xdc04f8b39010e 0x84c143806702ea 0x1c2378009074e 0x21e2838184806f) (w 0x26631c8095819e 0xde0038009006e 0x252052c46f074d 0x2ae23780070012))) (q (q (w 0x11f459c85730645 0x2e631c83a708d2 0x2400380370156 0x10f40998494800f) (w 0xdc55f81dc806f 0x2ae0048213000e 0x84c055804d0c71 0x68c16040ab8012)) (q (w 0x24109843d0266 0x31e084887c8177 0xec04e82771795 0x36406d8b3900c6) (w 0x17c027805507aa 0x2ec06381dd0986 0x84c31c800702ea 0x1560558009074e)))))) (q (q (q (q (q (w 0x2431c83d5050d 0x5741628142813b 0x35421e8859009a 0x1c0ba809d03ba) (w 0x17dc00482130c72 0x4d409981dc813b 0x84c0558055013a 0x11bc02ac0070012)) (q (w 0x21e02a8009010e 0x24067847f0205 0xb8202ac055010e 0x1ea2043c0f50272) (w 0x53c0d0808b1746 0x21c003846508be 0x2433a80ef13b6 0x27623780408117))) (q (q (w 0x4c443c86ad031a 0x1c004808b0276 0x15c400d408b810e 0x21c003813b0192) (w 0x6e045843b02ea 0x2ae211814f0b81 0x1c8205dc46f1746 0x11bc020818b0156)) (q (w 0x12e400480bb0ec6 0x5d404584330036 0x21c00380ac8037 0x163c02b408b80aa) (w 0xdbc018800901de 0x263c00a8b0a80af 0x22c02b836f0062 0x15e02a801b0012)))) (q (q (q (w 0x5cc04081950f65 0x15c11b819101de 0x5d404380070012 0x23b202bc0550036) (w 0x15c09d8131032a 0x2402a80870036 0x24053401b800e 0xdca02ac36f0062)) (q (w 0x974016405786de 0x572016c00901de 0xeac37181e7056a 0x4b421b80d7019a) (w 0x11a412e87a900b6 0x240ba802d154e 0xe6c02a836d000e 0x544c7408780ae))) (q (q (w 0x24043858f01de 0xf200ac05700aa 0xf604f80a3040e 0xf2012c12f0049) (w 0x5dc2698bcd07e6 0xb4040805f004a 0x96003817501de 0x1b12016c12d0ca9)) (q (w 0x7143d683430af2 0x1c0ba802d0392 0xa22016c0670b1e 0xf60e481c50a9a) (w 0x3545c586570cd1 0x3041fb803d025a 0xbdc1b78031005a 0x54012858f000e))))) (q (q (q (q (w 0xb602a80670036 0x56c04b859f161d 0xefc1e18031017e 0x4b4031836f13ba) (w 0x18a01ec17500b6 0xf4056405b93ba 0x54012858f000e 0x9601680550036)) (q (w 0x94269828702ed 0x15c00a801b005a 0xe7c5874015802e 0x5d4237804100e2) (w 0xdbc01880150012 0xe200bc01508be 0x28843db8957031a 0x1041b780310012))) (q (q (w 0x107422f402588de 0x5600b8015004a 0x141c00a80091239 0x5c2378184802f) (w 0x2f2a00bc009002a 0x15e45e1402586d6 0xe62bc8b38805b 0x242b980d317b5)) (q (w 0x5400b80b8807b 0x15cc41840418012 0x2ce42be808480ab 0x5e00a8009002e) (w 0x164202bc0ed1199 0x2ce42b983230506 0x2ce4038cbcb0012 0x20600a8009098e)))) (q (q (q (w 0xb659c88db0059 0x15e401e855b1785 0x2459c80858012 0x31c28f82ba810f) (w 0x231c1418af70b42 0xd44d38679007a 0xf7c2c0803106d6 0x2ce4016808707fa)) (q (w 0x46c19580890196 0x56c0b1846f08ea 0x11cc031808100ce 0x5400d800902ea) (w 0x5c234800b0082 0x5400480a501aa 0x2e00a8009123a 0x7740418bcb1671))) (q (q (w 0x11bc1d380070016 0xff200bc009002a 0xe9c109805f009e 0x2ce4089808500e2) (w 0x18c02f8017013e 0x11cc10983a703ba 0x5d4005846f08d2 0x10400a80070012)) (q (w 0x1e00480150132 0x2400381eb1671 0x2c08080948017 0xda4005809d0012) (w 0x2b5c2f44007800e 0x182c19584c48013 0x235c36385b90d1e 0x2944452400b89ca)))))))) (q (q (q (q (q (q (q (w 0x7fa00ac5b90b76 0x73419f8275082a 0x8b414b824903ee 0x19cc45682db05ba) (w 0x17ac46b86ff0d1e 0x1eec40b801511ba 0x179424e82d51106 0x2f1441780070b1a)) (q (w 0x101c4f940158ee2 0x1bd427288ad0bda 0x19c433586c30d0a 0x227c2f282d5145e) (w 0x2f1441780070b1a 0x1bd44fa88ac802f 0x17945e280070d0a 0xb7412484d68037))) (q (q (w 0xb616a801b0cd6 0x143c08686d30a45 0x231c2f683b103f2 0xb74016837d0d12) (w 0x2c203801b0cd6 0x27ac25584af114a 0x220c00b8817002a 0x163444f849d05aa)) (q (w 0x565e2882f000e 0x7d413e81e50061 0x7e42878522802f 0x279c4bd8817139a) (w 0x484369859f002e 0x101c1f288a5021a 0x16e42dd851f0762 0x17ac2f685bd09ca)))) (q (q (q (w 0x1a3433588c70d86 0x127444186850d12 0x20bc003858d113e 0x101c2724017978a) (w 0x19c433586c30036 0x25942b1401b800e 0x20bc003858d113e 0x25da016c263178a)) (q (w 0x235c20389fb07de 0x254c14f85bb026e 0x76401688a5166e 0xcac2c6889f093a) (w 0x5c456882f098a 0x2f1400385e505aa 0x8e414a8328805b 0x1b944fd857f0086))) (q (q (w 0xd9c37a84070062 0xce409b85eb11ae 0x2cdc4a9829f0b76 0x1eec4f38121114a) (w 0x1314116832b1106 0x6c2f28017115a 0x20bc003858d113e 0x6e01682d5178a)) (q (w 0x254c14f86f30d01 0x2f144178007166e 0x1594143402d893a 0x1e44072874f005a) (w 0x14cc547803106de 0x98c2cf89fb0c76 0x13142f282d5115a 0xb65e2882f000e))))) (q (q (q (q (w 0x235c2dd800b1149 0x127400d802d080e 0x5c00a858d113e 0x565e2882f000e) (w 0x209a00bc26b0061 0xccc543401b80ee 0xf627980bc805b 0x10624e85950915)) (q (w 0x13e018898712ad 0x1c4a038c7bd0f4d 0x6b401a407786ea 0x1fdc32040818666) (w 0xa0c0db40858666 0x1e5c4f08732810f 0x101c5394089903a 0x22e24e85c709c6))) (q (q (w 0x171c271803b1641 0x66204ac1a5093a 0x38401340978ca6 0x17740ea82928133) (w 0x25f425d82050e62 0x2694447409d8ab2 0xccc4d3409f860a 0x28e41a88031162)) (q (w 0x1d1a052c60312d5 0x59439681810c06 0xf2c1ff40a7904a 0x2cdc1ff40ab90f6) (w 0x87c57040ad89ce 0x230c0de85d90d1a 0x205c2c080310242 0x128c3f440b98af2)))) (q (q (q (w 0x1cdc05c881f0b76 0x203c403881d0fd6 0x4844ad895e8173 0x52440183ff1186) (w 0x2ee2c0803110f6 0x27c59881210ebd 0xffc24e84a514c2 0x11cc11e40bf8ab2)) (q (w 0xcc43a4888f0ed6 0x1fd40d6819d0242 0xc405e88c3017e 0x5205fc1290b02) (w 0x139c54e83ff05e6 0x560948579017e 0x230c54f849d1349 0x2ed409083ff0ab2))) (q (q (w 0x2ec00a87ed104e 0x2e409485810062 0x7dc04b4015804a 0x1a34338837d139a) (w 0x24dc197832d0122 0x201414d82f3035a 0xffc25187c91122 0x6b2048c1290b02)) (q (w 0x21f43fa80978666 0xffa048c1290122 0x209c41b80bf8946 0x5405580910183) (w 0x142c01280b90252 0xa142b44015800e 0x190c46385ea8173 0x25ac283871f142e)))))) (q (q (q (q (q (w 0x2d8439c40c78c06 0x207c2dd80c70ec2 0x205c3f587370172 0x542bc8807103a) (w 0x2e40a440c7804a 0x1094301874e8193 0x2e454e897f033a 0x1232064c5790192)) (q (w 0x180c47989230806 0x19f43aa8621146e 0x200c45880a30412 0x2012065c129106a) (w 0x20609482f30102 0x20143af802b09e9 0xe740d683790f3e 0x29449b40cd8252))) (q (q (w 0x20406680350536 0x32c09485790b0a 0x1d0430187628103 0x1fb441b819d079a) (w 0x4a406480cb0102 0x1c00a8025018e 0x95402f852c802b 0x97c4ec871f0106)) (q (w 0x9c01180e101da 0x47c000873f005e 0x128c1ff827b0236 0x1fac39b803d103e) (w 0x20443d1881d102e 0x2dfc0188579101e 0x2a000c581002a 0x1084005c63b080e)))) (q (q (q (w 0x25fc24e804113ce 0x139c5da8a9d07fe 0x15e401e80bb089a 0x160400a8b7f0062) (w 0x2012020c0010252 0x21f202fc7f5017e 0x2642178891018a 0x2b2040c2f30252)) (q (w 0x20406040838af2 0x104055805f0106 0x545bf80010252 0x76c10140018b02) (w 0x1b5a020c1290662 0x1484294832b0de2 0x16543a789e70842 0x1043b884cd0c06))) (q (q (w 0x1065d381290242 0x25ac01586030ee1 0xa7c199842f09ea 0x25fc094804117c2) (w 0x2ed45d387bb153a 0x16145bf8001000a 0x542c080310af2 0xb6411e4001800e)) (q (w 0x27341c581e10ed2 0x223c342866b11be 0x2f409088c3037a 0x563f982f30536) (w 0xbcc00a802d10d9 0x21ac406836b0fe6 0x5940538bbe802b 0x7841cc80b48083))))) (q (q (q (q (w 0x19ac16e80270142 0x131417980990d0a 0x21b41b583330fe6 0x21ac0208015007a) (w 0x4406882517a6 0x1fc2000c5810062 0x56411885b037a 0x216c3f885e310b9)) (q (w 0x22ba020c8231016 0x2c642a8832b0e62 0x59449888f3080e 0x17e01885591046) (w 0x1e843b3832b0139 0x17c125824f0d2a 0xdac018884d1046 0x40b2823f1016))) (q (q (w 0x2063348b7e80bf 0x2e4334405f80be 0x17e02f836b0062 0x183412c83cf0d05) (w 0x20e2ac8387013a 0x1a0c305823d11ed 0x22bc04181df14de 0x216c3f881ad0656)) (q (w 0x594411880b047e 0x1fc202fc05f0002 0x13c199836b035a 0x202c11f885b10ba) (w 0x402f81651046 0xc142ca888e80bf 0x1c642a186b0813b 0x2154245876711c6)))) (q (q (q (w 0x10840058a548143 0x216c42680a10b2a 0x48401e885510de 0x2e8422f400b805e) (w 0x216c00580f309d6 0x19a45bf87f10a62 0x208c405823f007a 0x2e02f800102ca)) (q (w 0x2172050c27d0c75 0x2132052c8231562 0x14f43b388330c06 0x24643838855066e) (w 0x1a1c3a2809911be 0x104290842f0d0a 0xccc05287f10a62 0x208c405823f10ba))) (q (q (w 0x2c02f800102ca 0x2742000c0011096 0x2005c559013e 0x17e10d8001800e) (w 0x183c0b182d10bbd 0xa1c234855f00ce 0x127427c872f034a 0x1d4419588f107fe)) (q (w 0x1ffc0bf81ad0ade 0x15cc00087270252 0x428587270122 0x246298858c80cf) (w 0x2ebc033885710b6 0x45ed800100be 0x202a033c00117ca 0x11e4455409f804a))))))) (q (q (q (q (w 0x5fc04b856f0ea2 0x17c5d781290ffe 0x1c9c2b9800100ce 0x11bc3a240a58002) (w 0x29442d87f1033a 0x402f8baf0252 0x1c0008be500ce 0xeca02fc0011286)) (q (w 0x26405a891503c2 0x943ff87e50ade 0x439e804710ae 0x19e2b9804780be) (w 0x19c42d80911099 0x7cc00080470436 0x44a1805f0002 0x19fc2a74001800e))) (q (q (w 0x14c56083d9093a 0x12b42714047811a 0x12f423e40538812 0x17e0d2806515f2) (w 0x252032c39702e1 0x11c560870d0d86 0xa1a023c08d0096 0xee01d878d07a6)) (q (w 0x15442618ac302e1 0x74054404b8ab2 0xc5c0e082530d96 0x125c21585ab0b4e) (w 0x1c1c3f1849d00cf 0x494091865f0dca 0x2c1434286870236 0x21741998a3300d6)))) (q (q (q (w 0x13ec3b3804b05f6 0x1eac42d872504d2 0xdac018858100ea 0x429d850b02ca) (w 0x101c289404b813e 0x2c5411d842d1566 0x266c530860d0b72 0x216c2ac8afb0742)) (q (w 0x48c033406b8b02 0x5b4485811b024a 0x1b9432f863f0a76 0x2da033c37b0d0a) (w 0x1b34357808d8382 0x1ec127831d03e2 0x17f424e84a900ce 0x1a1c46f86e50e0e))) (w 0x14ec243837b0d0a 0x678666 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150625511933514039327),(1,1805962143481282566),(2,1058472921126355058),(3,33),(4,8296436495377361965758123587502114),(5,42041866001037801539708846796757508211),(6,98967590600843),(7,12953305118),(8,810742502202146832),(10,6490997545790706143284233966829600),(11,1121523314097201198),(13,5030619481231008661753662960197696),(15,124256760250451),(16,1121525515335147634),(17,129208119517298),(18,1499215),(19,129208119640178),(20,1040451924539949206),(21,3579439764158967585178246059538173872339894287),(22,37783396492972694656450592),(23,14832844914),(24,1425454),(25,3772978842397303845547784043626528),(26,1490998),(27,990912328102027411),(28,1008911880251334689),(29,71032472283413562958946441),(30,9335137998015349604466),(32,792357796619728951528634564640),(33,276895188119542529707702894009510433681369394770706466),(35,175867883270017646105469715547627354535161410039021600),(36,1414163272303001611),(37,22655962938329229080041291477418999329508632559647),(38,121510732996761),(39,76170370280931170084716575),(40,130306825986162),(41,12987070831176561827872),(42,131954280882240),(43,126454106054770),(44,1085496717980836020),(45,116562327077014),(47,596753294007457792766359249038),(48,76171477279255119137489010),(49,14228750536),(50,76473708738656328274362483),(51,175867882701269690888097019169353361147183765047738399),(52,139104932814962),(53,42041866001037801945685819258386636832),(54,1787947744971800582),(55,963203790936997240536834424849),(56,1139543212648366268),(58,86871082655759),(59,52174531574135881825906638357912756270),(64,1917111),(65,23112760260770772661238221772779503024629979996192),(66,710615365687965782955581202463),(67,1085497266796880017),(68,41209840788751249626629652695998480398),(69,58491143578514248248106271646279278624),(70,7505368117057444026128615544143956),(72,5030513005691289264656034185093152),(75,309521584070432314625576140826),(76,129208119345175),(77,1085496718316494962),(78,76473450443706896271777906),(79,12483747898),(80,1085494517749375145),(81,6369300612286909530330409959120922),(84,1823976541990764550),(89,131956093378672),(90,71032915243979706371031154),(92,9335169526511544574067),(94,1139543212648317146),(95,37782510941178460310331418),(97,1841990940500246534),(104,1134992873239355453),(110,9335174026812032729202),(113,127006882013353),(117,39881261899389527615105454636196429855),(123,1805998431794724936),(125,9335169526510470668403),(126,284745856257174233466464870422),(131,9150643533480057020530),(134,1824012830304206920),(135,8855274924974552252467),(143,981886983817388059),(144,139104395567159),(149,222846737750257574251306500102),(158,1062978719373975691),(159,1058466323049701515),(160,66499000662538279307149450),(164,16644915320),(165,8892168412026620747834),(166,1966239),(167,15101305051),(169,1116998272919207993),(171,15436333086),(176,8892398125847945208020),(184,9335169523761758765171),(188,120960977641626),(189,4868253730072366973605221719531568),(193,3894532158230787802892022227140639),(195,16926990841650492131721241),(196,1135033564565086301),(201,1080969470195408960),(203,94905288935630121780789279),(204,767611684168065468537604784168),(205,1135039062123225181),(206,299616248301339463385859964953),(212,1139547611097415794),(214,299616248522722925113529073690),(217,8671010166566150332530),(222,792358098593123057195991621664),(224,194620672491619),(227,98416089710726),(228,124804368777350),(233,37783396492990286842298397),(235,9298244509318241820877),(237,123698749366295),(239,15705333875),(243,1058472916696588402),(244,8892371075658583056529),(248,15089702383366206349318),(249,131956496613490),(255,14942425704640249831496),(256,75264524664630714949877934),(257,19647258430245742634549270),(258,1139544862318485692),(260,37783174906860529969782809),(261,15053106169082507141192),(262,14351814606019314769930),(263,1121528813870252205),(266,10994736874783114616842),(267,1085491219952566425),(268,1085496717980688557),(269,1966263),(270,1932097572563058717),(273,837765199746654346),(274,36574286156377732552253472),(281,123323420671525002857275424),(286,1139543210299138205),(287,981886983951990811),(288,1017933924792713330),(289,1966267),(301,1139543212648169641),(311,139103993340123),(313,128107802738802),(314,2271877479334687806636249575604240),(323,1671321),(326,1810641),(327,1085494517749325969),(334,16912449583),(336,74960116241692341310070841),(337,11289920813158069854226),(338,1085496168560533619),(339,19647110820264355939172366),(340,1058472916629209118),(341,123615579794298910191771654),(342,623978001565770236149292228686),(343,120960977158258),(344,124257364500594),(348,1139547610493149365),(350,8043645209524696244251),(353,127558852468871),(355,62476170258213150600646983293805625378),(356,139104060121269),(357,2398324453952106733582),(358,1139531664017686696),(359,76166901865136819716620305),(364,15503794342),(370,120410684883144),(371,14228750489),(372,12482723887),(380,11806479223652350337056),(381,1135043453391888462),(382,16107618358),(383,55315034689386229911437448),(384,1121521114201645228),(385,139104932995265),(387,139104395944109),(389,1008905284121591904),(391,1121528811319795827),(394,614076294640027436117242904608),(402,995415927863967894),(416,1581135),(419,126456051654710),(422,1139535513248047272),(424,9187564043224904753297),(429,616566986052654815771297906832),(443,86446239720617418101612566),(447,284745856294081232413839851546),(449,27808651527870649867649046),(451,5132046387853694033956232042569760),(453,11584848044704326213661),(454,71032509456151828464091274),(455,111838699131638170830815282),(456,37783396492990289057120288),(457,15033966688),(462,1135012671697158205),(464,139103053766856),(465,12953534522),(470,1139539913844940914),(471,37783211921949166198521888),(474,71032952232041246404968562),(475,129208120082546),(476,1085494518957547689),(480,132506990485680),(482,66800678634040638034854036),(483,1139540462795399282),(488,269902967976462551764787347462),(494,1053963273782313164),(499,1139539913106628796),(500,277331515939638287204440408098),(508,16913399932),(511,29319845736435318991872026),(519,5111781304270628294481473719173152),(523,1139531116543623282),(534,1139543210836074669),(535,309512515282083774287235506198),(536,916177787546131378790954582034),(538,132505379897520),(540,120410819158130),(541,14698569842),(551,1139547610761887925),(552,132506722214088),(555,9335137998013873062076),(556,9150670557827942441133),(558,94908794393493469892411451),(559,1843404),(571,206723823378488),(573,16711778457),(574,132505379938449),(576,9335137993614417010803),(577,5050916748228279694518374927654944),(578,1085496716772851885),(583,837756402579128347),(584,810742502202261534),(601,123709890977992),(602,126456051449903),(605,1139543212648005808),(610,11806461178467179749408),(612,131956832157786),(615,1966273),(619,1531950),(621,1302574),(623,2398324453952576544793),(627,15705309280),(628,9335174025161289031864),(632,1062974317032202355),(633,129208120270962),(634,309512515282083774287235506190),(635,15436898419),(636,436892596644823057),(637,19647221500728248306376718),(654,10551803340134145040398),(656,2398346975798534291481),(661,129206643695786),(664,1116998272918601785),(666,8855274911783164182555),(667,132506252378321),(676,1058470170803470504),(681,124259512238194),(683,13429734148749316948012),(686,2040012),(693,9150670557827942711496),(695,1966314),(696,132506252443808),(699,1917158),(705,14905473672996545216558),(708,37783101264017565484982304),(713,9335137998015416770772),(729,134154512908402),(731,124258908258418),(739,121510733349021),(743,139104664330354),(744,139104664068210),(748,837768498281513018),(752,62870636662092568835793031),(753,96718677800160054364004384),(768,1085497266528444587),(769,132506251927705),(770,139104597410001),(772,1585335794821455904),(779,14315123789751604543522),(782,9335174026812368273522),(783,3449143),(784,3514655),(785,3547451),(787,3481873),(788,130306826453197),(790,126035128903319903525101618),(799,3383583),(803,9150593972441799458873),(804,3547423),(807,120960977551507),(808,549957784193497929607120731413282958934050),(820,1916975),(821,3383607),(825,3547447),(827,3416379),(845,596758433233301089616807788576),(846,1139535512979595432),(847,1080944184179867760),(848,1139539913509396685),(849,3383631),(850,3481935),(857,3416411),(859,1121528814205984976),(863,10551947455322220896270),(865,3514721),(868,72844901912760708811284618),(874,1139531116342493384),(882,3383667),(883,3416435),(884,3449203),(887,1121523315976364201),(892,1044962122311000233),(897,309514329630138465305336471574),(899,3416445),(900,11806208973589243494429),(901,837756402579759239),(904,86446239720557494717898774),(906,7084369466306188484638),(907,1062978720179241074),(909,120406859235442),(910,819734300642762767),(915,136355548954703),(917,1134992874514653262),(923,9150449853955188408377),(937,9297870661063897899023),(941,1139544861982810317),(942,11806479192865622130720),(955,9335169515515353694236),(957,1008921229120831632),(966,986399382491603098),(967,4665493998454194643506903682244640),(974,76473708761179823500034248),(978,837749804301860922),(982,80273610948686),(986,36574286156372784414244886),(987,15101304989),(990,139104396075209),(993,132506923630817),(998,98416425255046),(999,4685796223563058870448514441199730),(1000,12281446446),(1003,990912325082046578),(1004,702640713217220636),(1005,1121528813870358728),(1006,9187564043223227007144),(1007,1139539913106604205),(1008,126457931284614),(1009,14020088512500852293692),(1010,9150666030035837517881),(1011,8560329705972183711912),(1019,1032479775902164654429017956383),(1024,9335169526511544524915),(1033,309519768837001462063827255318),(1034,8634089656823047585906),(1044,1008926727081164914),(1049,1135026959375114318),(1072,1121528813870227632),(1079,1425515),(1082,16644882552),(1090,777502511240898437642916806682),(1093,842271545871089778),(1095,124806650757288),(1099,1966310),(1102,16913318012),(1111,864776895597092923),(1113,16644964472),(1114,15436873824),(1120,10551947470165694996502),(1121,9335137998015349252265),(1123,3449209),(1127,4543735176413940246811616043212814),(1130,8523413684433464967302),(1131,4464634536726169583648),(1133,1058472916428152946),(1134,4464634519132641361952),(1135,3383611),(1136,4612122900030191558685),(1137,19647221536763092773609498),(1138,4464634519132372860960),(1140,120960977551474),(1144,8855301932278463569979),(1148,11437526296992653131814),(1149,1017933926604423282),(1152,309514328670813196232205615135),(1153,1139543212648366288),(1157,19647258394216945615552526),(1158,1139544862318362829),(1161,1445708812874547232),(1167,226507516444728),(1170,10201333784),(1172,1589806406616612896),(1173,1116971880478400527),(1174,136905372786864),(1176,67705675429877379292676110),(1179,16926990841650492131721238),(1183,16107421726),(1185,16107700288),(1186,1139547610761887858),(1188,1085494517078286505),(1190,15704768542),(1192,9335137998015349399721),(1194,12885426223),(1198,1139543211641364653),(1199,1116991675178483832),(1205,1013393482733314071),(1206,16107372568),(1207,544759813427198308464242081834),(1210,3039543),(1224,129207784136843),(1225,8892393616199057277072),(1226,1139540463198052466),(1227,1139543212648317098),(1228,111834973429807369564209202),(1229,1139544862318485724),(1234,139104060407989),(1237,1085497268072218825),(1238,11806479192865622065184),(1241,1139547610761625714),(1242,1884334),(1252,1099007517198532722),(1254,11437499272096421175334),(1259,3579082717203525926944),(1260,74962293205176722878677106),(1262,14094508182),(1268,16926990841650492131688462),(1271,1121528813870252208),(1272,1053963273782337650),(1276,1058473471284396146),(1277,72846488431799445993488416),(1280,131956832206944),(1281,12765709902292852490266),(1284,1585320400450560032),(1293,1040418382992457758),(1294,12214255663),(1295,11879669806),(1297,131956831862838),(1298,1085496718383489169),(1299,1878069771875745852),(1301,1711502556964552764),(1302,1058466873409683661),(1303,11437499272096421175318),(1307,3514715),(1314,127007686975511),(1322,98967590600782),(1323,864777994169081871),(1325,7084346957107501006992),(1328,1139543212648267957),(1335,132506655146185),(1336,1044962120432017577),(1341,1085496717980950733),(1347,37783396492972694723559456),(1358,15704965174),(1360,15704719384),(1361,14020088505352482938909),(1364,122105197422654854925770786),(1369,1139543212648366256),(1376,1058466873409249419),(1378,9298244509318174744777),(1379,1121528814205984944),(1381,75264524642109965081100456),(1382,10603585566),(1385,11806461196059701379097),(1386,10847144909444330348550),(1387,123617129618052973334986786),(1389,1085496717511073962),(1391,792729752825061391),(1393,9335137998015349260457),(1395,15436562490),(1405,1085497268072161425),(1406,1085494517279621265),(1413,15033172015),(1414,1884207),(1415,1966127),(1417,9335137998015349203089),(1427,986374640459890766),(1431,1116992768381034553),(1449,76473450479738993033724076),(1450,9298140900131283918875),(1452,1053963273782313099),(1455,11585046203638290464813),(1456,8043618171438351753274),(1457,981871590654828571),(1471,1499182),(1472,136355549855864),(1478,1139531116342124698),(1482,76473450479738993235148974),(1491,15704997946),(1492,309521584070553915114385768480),(1495,16107651130),(1498,15705047104),(1505,8634085138376321482785),(1506,1917121),(1507,15436611648),(1508,15436824666),(1509,1425487),(1513,15705260122),(1514,1581102),(1517,16107962464),(1518,1884353),(1520,16913350780),(1522,16107913306),(1523,138554572243023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2557794 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17ec2fe82f907d1 0x190431f87070d0a 0x295401d82fe80f7 0x694009804700be) (w 0x2aa43a280a903d2 0xc40b282f915a6 0x98c19987ab109e 0xa641f4403b81c2)) (q (w 0x1c1c18c85fb0bfa 0xec342868711be 0x46c0928123091e 0x91c03d816d02de) (w 0x19c13382650496 0x1ac17d885d0666 0x16043d5885b109a 0x27c025836b0062))) (q (q (w 0x429d850b02ca 0x1274271403b8b0a 0x1a342ec86c314c2 0x11e0de88c3060e) (w 0x207440f85bb11ad 0x203c40584110e6e 0x12c0238bca8097 0x1fac407871f0822)) (q (w 0xec000880b103a 0x13ec3bb8a60808f 0x12e399892b12be 0x1d7c3ec89130379) (w 0xcc4306849d0986 0x4202fc5590656 0x10443ec89ab047a 0x12740324011880e)))) (q (q (q (w 0x147408d801109c6 0x5a416d401182da 0x1c7414d82f3035a 0x1ae07480a880cb) (w 0x4943d585830fe2 0x242c0b68011015e 0x18fc33586c300ca 0x17c1bd86850d1a)) (q (w 0x15642c2853b0a16 0x130c53040118096 0x1ca41858073119e 0x230c13c8011109a) (w 0x11c01d8165048a 0x3ec2ac899304c6 0xec0b283710002 0x1894114805c8023))) (q (q (w 0x83418c809300a6 0x49446f86270d86 0x242c342868b0d1a 0x13ec19989ad0112) (w 0x24ac458829b0822 0x5943e288030e66 0x1cd417982ce8097 0x1b2c046405d900a)) (q (w 0x13fc07b810d0d56 0x17ec0298a090952 0x1b9438386c30fc6 0x26b434286870d1a) (w 0x12c02e83330b76 0x14e091806a8097 0xccc2c188df0092 0x1a1414d80971026))))) (q (q (q (q (w 0x1043f8853110ba 0x142c02587ab10b6 0x1ba024c001090e 0x19f430b8621041a) (w 0x9c4136807705d6 0x854054865c8097 0x240402fc0e900bb 0x494091804b1026)) (q (w 0x22c414d826d0112 0x1f1440187331256 0x662025c165111a 0x19632c865112ea) (w 0x194054812509f1 0x9c44f480e701d2 0x1cd414d82f304da 0x142c40287c91122))) (q (q (w 0x1be01d803480d7 0x1bc039c2f3150d 0x124025806b0666 0xec02380110b0a) (w 0x5a4409406b8a76 0x1c743a982f3012e 0x124025816500d6 0xec02380110b0a)) (q (w 0x494029406b8a76 0x217404b88130b06 0x1ac3d587f10a62 0x14ec28580490096) (w 0x44023803b0b0a 0x21f4323802c8093 0x9a4033404b90f6 0x1eac39282fb10ba)))) (q (q (q (w 0x4402580490b02 0xec000850b008e 0x52c57185d88023 0xc1c57d83a114c2) (w 0x16ec47240478ab2 0x11f42f04049903a 0xa421e84330f4a 0xcf40d2812b007e)) (q (w 0x207c3d18487073a 0x82c27140298236 0x1e420080c3007f 0x282439f802902da) (w 0x38407380e901ca 0x231c3da86430d82 0x9d40fe81f70bd2 0x204404785850062))) (q (q (w 0xcec19c82630f46 0x1245438581103e 0x203c023881f0b76 0x202c40e87eb0e6e) (w 0xa6008803b0002 0x1f420583a50809 0x70436580a903fe 0x126421583c90b5a)) (q (w 0x11e29d849d092e 0x48c35186e513ae 0xdfc342811b024a 0x126199829b135a) (w 0x1c1411780470bfd 0x237c13a86a50dd2 0x1dc175867b0cf2 0xccc14d853b03f6)))))) (q (q (q (q (q (w 0x11e09181250236 0x2404409822700bd 0x14ec0928123008e 0x10c2023c0490536) (w 0x1b3435784a90382 0x100407380c309c6 0x5b40b5807900fa 0x19e431086c30dd2)) (q (w 0x121c02380a30cfa 0x22c43e2888d0a76 0x216c2c088030536 0x10040f8803e808f) (w 0xe343c6403f80fa 0x2b7c44240499582 0x171c024811b054e 0xe2c0f0877905b2))) (q (q (w 0x1a1433588df11f2 0x14e179829b06fa 0x1b0c37a8a09058d 0x7dc4e686710cd6) (w 0x142c197832d04ea 0x1f24179808f0b0a 0x2a4032405f9122 0xc6400e81f7044e)) (q (w 0x19ac46f88f9145e 0x48c02f84c50d0a 0xa6c29d850b024a 0x7644887c905e6) (w 0x5b4442807900b9 0x19c433686210cee 0x3a413a81f7139a 0x24dc197832d01ce)))) (q (q (q (w 0x2244029801d035a 0x23c2c2853b0f92 0xbcc14d80310506 0x160401a82f3005a) (w 0x23c0148801008e 0x42c2803b0022 0xb442e401d8a16 0x142c023801d0a62)) (q (w 0xa4400808f0b0a 0x12c000803b0022 0x401d80291002 0x146a00ecbaf0023) (w 0x231c0f783a908ee 0x2c3c344869f0062 0x5ec1be84c31582 0x2b52014c0b302ca))) (q (q (w 0x1bb433988f9161e 0x1b3432c81c10b5a 0x1a7c00981f10152 0x2e342618ac10856) (w 0x46c09281230a6a 0x2cc3df853b02ca 0x130c1f382868027 0x67419588f10ea2)) (q (w 0x1f940148013035a 0x1c9c000810f0ffe 0x4401285730a16 0xdac0484013803a) (w 0x215c42d8b0f0062 0x22aa009c0110026 0x15cc39387e5005a 0x4c00e80110436))))) (q (q (q (q (w 0x1a1c2c38a26804b 0xc41b58041062a 0xbec42e8b0f0666 0x44009802510ae) (w 0x460088bdb003a 0x182009c3ad0001 0x400984f30876 0x264413940118022)) (q (w 0x154c17187cd13f2 0x427980270046 0x153c12b83c08027 0x1d8a00ec5590742) (w 0x7441b88e1009a 0x7640387ed0536 0xb9a012c55902e1 0x16ec4b7821115b6))) (q (q (w 0x124c2198025106e 0xa6c41a8001003a 0x1f4400d88070fda 0x209c0b289550062) (w 0xa1c00d401d8022 0x741e989550fa2 0x26c008800102ca 0x4441180550002)) (q (w 0x13c424282228023 0x58429b8a7b15b6 0x1f0c232845f0932 0x117a00dc36b029e) (w 0x4410d801b07a6 0x180456d401b8002 0x14dc3e1845f02c2 0x4400ec37108ca)))) (q (q (q (w 0x9600d81650002 0x204c5f34029975e 0x4401a82f303b6 0x8942c385fa8077) (w 0x217434383330e0e 0x215c3f8804105f6 0x44014826f0076 0x6c01288b30002)) (q (w 0x2d2009c0130037 0x13cc47d843911b6 0x13cc0098240804b 0x2554009c0010036) (w 0x4400e80548037 0x1f4400981650002 0x1c00988230036 0x2ea2009c0810023))) (q (q (w 0x2a740a48be105e6 0x77c53783a1073a 0x4c000849d0022 0xa9200dc0110ade) (w 0x6c2e3856f0022 0x2f0a00dc0110002 0x440b2801b0072 0x7621980008037)) (q (w 0xf7400e8a6f00c5 0x440ef800101f6 0xf7453782e4803b 0x2f82014c1df01f6) (w 0x2a741798029005a 0x15bc0a48ba70102 0x1c00d80110002 0x52200dc011176a))))))) (q (q (q (q (q (q (w 0x252404e40398022 0x2e9a01dc4c306e2 0x7242a940478022 0x130c3eb8b59038e) (w 0x1004272404b8876 0x1a3431f86c30a3a 0xbcc3b887090d0a 0xea401d404d8af2)) (q (w 0x1b5201dc2410096 0x277414389fb07d6 0x80c3a280e100a2 0x59424788af0a42) (w 0xec02682f30876 0x5ba01dc03502ca 0xfe01f81f101d2 0x5b407480e70555))) (q (q (w 0x1eec119803f0406 0xbcc2bc8a091106 0x1b0c342863f0666 0x238a01fc5e30d1a) (w 0x123c3958aa30a7e 0xaba025c1650ece 0x2914101404d8116 0x12c026811b164e)) (q (w 0x1c1c361803f10aa 0xccc2f186870d1a 0x10ec179803b17c2 0x440008047006a) (w 0x139c00980390036 0x1c008856f0022 0x159c2e882a08037 0x18a01cc60d0c16)))) (q (q (q (w 0xa8420b85d1121a 0x28401c842d059a 0x445da40398742 0x12dc00e401b8036) (w 0x12ca00ec01b0002 0x6c00084b7158a 0x18b43b8403b8022 0x6b42dd8687023a)) (q (w 0x2a745f0829b098a 0x741ce8149174e 0x2f8200ec0130022 0x25ac0148ba71026) (w 0x7401a860302a6 0x4c008801b0002 0x76008856f0076 0x10d4031825905b1))) (q (q (w 0x27ec216895e8053 0x159401c89a50c1a 0x14dc0508029072a 0x18a2014c4b713e2) (w 0x2a7417989fb0876 0x205403185370292 0x441b88029158a 0x400e80130036)) (q (w 0x2ed4008856f02ca 0x2f2000c0070022 0x15dc00084f71002 0x444b40138002) (w 0x2dfa009c0130037 0x1cc3fd401d961a 0x23e2014c3330afa 0x1a1414d850f0cd6))))) (q (q (q (q (w 0x10442987f1062a 0x16ec199801d0052 0x4573889d10ea 0x1b0c30440138026) (w 0x180c3a640298cfa 0x457340398ede 0x3a402283d08077 0x5b418f8a030bf2)) (q (w 0x188c51b870502d6 0x1bb437586e50c92 0x45e3403f8946 0x15aa009c013008f) (w 0x20a4025c5590f7a 0x9f41c38034809b 0x2984306888f06b2 0x2c340188559005e))) (q (q (w 0x14c2028c577017a 0x142029c2f3068e 0x2c342ac803108b2 0x4009801d0aee) (w 0x164c1e1879c803b 0x1462ac89950a6e 0x443a801d0035 0x13200dc001113a)) (q (w 0x14401883c7010e 0x42bb8b0d0ab2 0x444b80130036 0x10200dc001113a) (w 0xccc1b587f70d0e 0x4a41ff8013009e 0x40c4803b1792 0x1d9a00ec01b0bee)))) (q (q (q (w 0x25ac01c86030afa 0x8540e582a30a42 0x1b4001865b0cca 0x6fc05880450056) (w 0x6446f8197063a 0x1d7427a842f0d0a 0x7445a836b00a6 0x13c29d8bc90252)) (q (w 0x42bb8875161a 0x6c19985f70026 0x1e3a001c5850076 0x1fdc34340198afe) (w 0x28041b58a230bc6 0x6c00c80310666 0x2e0426481650076 0x7600980010006))) (q (q (w 0x288c17981db085d 0x13245c0801d06d6 0x59400c80310006 0xe00d803b0002) (w 0xabc2d9849d1455 0x80c16d811b052a 0x117446e40198876 0x27743f0870b0b8e)) (q (w 0xd400c80e10e36 0x19ac19981650876 0x1a1c383868511be 0x21d41b580530eba) (w 0x4c01d801b0006 0x11c00089b50002 0x2d5427c4001800e 0xe43e885d0e6a)))))) (q (q (q (q (q (w 0x240c30285d508f9 0xae456540138ab2 0x27bc14787dd0506 0x11f200cc525041e) (w 0xeda00cc01908ce 0x84279801b80b2 0x16742ad855c803b 0xe6141847d0057)) (q (w 0x157201dc4710fb5 0xec24c804587a6 0x11c1618b26808f 0x157c3ad40478a4a) (w 0x29c2028c55d0be2 0x2954180855f09d2 0xf6424c87df09e2 0x11432740538572))) (q (q (w 0x14c3778548808b 0xae402287ad07b2 0xe82022c0510586 0x123a022c04508e2) (w 0x12ea024c11b0092 0x2e544cb8b53046a 0x4c0ef801880a3 0x1a842ae40138a4a)) (q (w 0x23a41a8835a8033 0x15740eb83710c52 0x11c4034843b0a4a 0x85a029c24109e6) (w 0xee41da4055836a 0x9453d80630a4e 0xd84018866909e6 0x17ea012c35f099e)))) (q (q (q (w 0x19dc383833516be 0x5bc4f4864115ae 0xf4c108896e80b3 0x1d9c2608bc515b6) (w 0x3ec17d885d03a6 0x216c0728745050e 0x1761af87f10536 0x190436686e7071d)) (q (w 0x16614d816f00b2 0x171c310804902d5 0xa4416f8afd0ce2 0x1d9c02c807504a2) (w 0x142c17d885d03a6 0xa6c42d87ab109e 0x133c02e835f0fe2 0x19a44378165004a))) (q (q (w 0xc433488010062 0x202c1b084cf004a 0x6bc2b840498682 0x67424780598f6e) (w 0x216c4268055124a 0x124267835f0fe2 0xe8c1a08165004a 0xcd43398042804b)) (q (w 0xe4401f82ed0d8e 0xbec42e840f09c2 0x216c3d5884f1066 0xf1201fc29b1096) (w 0x2c16480d909a2 0x4842ac895114aa 0x142c07080e7007e 0x1d140d3866910de))))) (q (q (q (q (w 0x940b2823f033a 0x202c42d835f0fe2 0x2e0188581161e 0x187c18f824d05bd) (w 0x1c4432086430cee 0x5942c0823f1016 0xd3437589988087 0x254405e821d09de)) (q (w 0x2c01f87670ab2 0x212c334886f0a16 0x39c5878165047e 0x94405829b0086) (w 0xd7c01885810fe2 0x7c1c1400b86c2 0xf40218833052a 0x212c11f84f30132))) (q (q (w 0x160458786690fe2 0xd7c0058bd502ca 0x7e1c9800b804a 0xfe1af83410fe1) (w 0xa6c5ea81db0085 0x7e012801f007e 0x166436e851f0011 0xf8c2aa82310aae)) (q (w 0x231c24685f90bfa 0x190432186b30e0e 0x16408f8b6106ee 0x2e440f85bb03b6) (w 0x15e42c080310502 0x202c3f5880f174e 0x20443d1881d101a 0xd7c2678585003e)))) (q (q (q (w 0x2f6a004c00b004a 0x145e2401f83e6 0x9400580090726 0xefc148877a800b) (w 0x262a286b7158e 0x18c43086c915b5 0x124c3b384331582 0x2174426800911c2)) (q (w 0x202c1af87f10536 0x2618184710076 0x2402a80590559 0xc43f385810cd2) (w 0x1494181816506be 0xd8400284cf061e 0x2e23a87448013 0xa6c021802581ca))) (q (q (w 0xd7c2c0880b0fe2 0x26002800917aa 0xc400ec01d0cd1 0xec140892c8077) (w 0x1c0028009099e 0x914149400597ba 0xee12283708013 0x14201fc24511a9)) (q (w 0x91452d4043848a 0x14637c80308093 0x1f3a02ac2450401 0xd440184059848a) (w 0x17e0d9803080bb 0xc2027c245009d 0x230c0184061827a 0xc601c803080cb)))))))) (q (q (q (q (q (q (q (w 0x161b18005001d 0x136c002800102ad 0x13423e804a801f 0x3a01cc559078e) (w 0x16241bf400f961a 0x13617881868097 0x13dc53d855d001d 0x145e34067912e)) (q (w 0x2274014819680d7 0x1ac45a81571792 0x19c05e8ae70536 0x19e003889709ee) (w 0x19a035c32b0409 0x2b6c2ae406789b6 0xc4414802b143e 0x3c44b806708ce))) (q (q (w 0x1d7416b816a8057 0x1fdc18d86870c82 0x6a444e83330052 0x55c0158bc90252) (w 0x1445a8bc715ce 0x3c44b806709b6 0x3a014cb0d000e 0x24fa007c02908da)) (q (w 0x136c00780050022 0x20c1aa84908053 0x1e0c3cb812100ca 0xac01687988057) (w 0x1e0c16a87970e2a 0xc940bc80628057 0x78410882d915b6 0x19ac46f88f90632)))) (q (q (q (w 0x1a14070811b16c6 0xcc438480fd035a 0x1e5c38a802b0eb2 0x1c14d878305aa) (w 0x1400780110f02 0x2c3c014c4db0052 0x144aa80288057 0x16e40358318805b)) (q (w 0x1b9447c85a9049a 0x6f4342866b11be 0x10c277885b0536 0xac2c0880b005a) (w 0x93447c402b8052 0xccc33588df0632 0x14020885d0d0a 0xa414d858105aa))) (q (q (w 0xc42c0885a8063 0x1604016880b0056 0x12741d740298052 0xa600380288057) (w 0x1400884db0551 0x162016c029001e 0x13cc011802703ce 0x44154802d0063)) (q (w 0xa416a800f000a 0x250a00cc0190023 0x1344b64029800a 0x2ebc23a81290536) (w 0x24fc016c01117ca 0x4200cc0290032 0xea400b40418aba 0xdc3ef81c9111e))))) (q (q (q (q (w 0xf4c03089a50282 0xec020855f097e 0xb540028011001e 0x11d44b640178032) (w 0x5c01680288033 0x175c3024017927e 0x156403289030fba 0xec00b85250242)) (q (w 0x3c00882d5000a 0x2552014c14d002f 0xcac58584e51252 0x240c131840700e2) (w 0x136c01485251566 0x3c0088005002e 0x5e008846d000e 0x250c49f82090031))) (q (q (w 0x1426d83f9175e 0x6658780170022 0x124516845b01c5 0x218451287db143e) (w 0xe5400c852515b6 0x3c00880050082 0x3ac094804a8033 0x250c49f819b0306)) (q (w 0x145f28bdb07f2 0x1c26d8017175e 0xca014cb0f0032 0x1574430826308ea) (w 0xa4008800f05aa 0x207c4078005100e 0xb600c880d002e 0x209441182bd017d)))) (q (q (q (w 0x143c18827106e 0x11ec02e80028067 0x1e645aa804d0eae 0xb414d800f0052) (w 0x4400b80190066 0x82423a87468007 0x128c24140378f12 0x82423a87488077)) (q (w 0xc01b803b0f16 0xa400c80170066 0x136c0168011001e 0x5c14e4003800e) (w 0x20cc241402d8006 0x25541748581109a 0x440078005005a 0xc0148019002e))) (q (q (w 0xe008846d000e 0x64c381805f1049 0x17a00bc827106e 0x6616a800f0006) (w 0x2f941fc80851181 0x1400b8019003e 0x26416a80110c3a 0xc29d8a1b175e)) (q (w 0x136c00bcb0f001e 0x3c00180170062 0x1c008846d05aa 0x5c010801a802f) (w 0x3c008800309e6 0x2532007c56f0007 0x136c00280010006 0x4400186688023)))))) (q (q (q (q (q (w 0x5e2b2855c8023 0x1a40d4401980aa 0x7e00185768037 0xeec2288017089d) (w 0x6428b80510fba 0x48400182d503be 0x6c00780110a4a 0x5e008800f003e)) (q (w 0x4410484751541 0x2ed44a6801717c2 0x14c0018ba7000a 0x139c5d3803b17a6) (w 0xb540028be1176a 0x7c00b800f0006 0x19a400384db0022 0xe008846d0006))) (q (q (w 0x40018b7f0efd 0xc01a400f800a 0x12d200bcb7f0023 0x4200dc0170006) (w 0xc17e401186da 0x3a00fcb0f16fe 0x1400087870b02 0x2c345bf801a8003)) (q (w 0x5c0028954801f 0x11411f89308037 0x160448187f1080e 0x1d429280030cd2) (w 0x3c00b801f0026 0x11c39540218002 0x1fc4426885d0906 0x84334804f0b02)))) (q (q (q (w 0x1400b82e90036 0x7c00780010006 0xc00e80168007 0x11b40078001003e) (w 0x160400b40018002 0x4400380010f0e 0x2001c35d0003 0x90c000400589ae)) (q (w 0x461a28000801f 0x200bc2210001 0xd24000401b9116 0x7e1b28000803b) (w 0x2010c3690001 0xc840004029864e 0xc609f8000805b 0x2019c69d0001))) (q (q (w 0xac400040378432 0x64ae80008077 0x247a020cb0d0009 0x92416e404385e6) (w 0x11607282f10596 0x12021c5bb0085 0x2b3400240478cd2 0x1d9c00e80828093)) (q (w 0x212c342863f0d7e 0x1604001885b002a 0x144aa80051002 0x11c02480410006) (w 0x115c2dc869a802b 0x295200ec559040a 0x2bec00e80111626 0x295c03a885b0a62))))) (q (q (q (q (w 0xc002801500fe 0x156409080490082 0xb42954011808e 0x175424083bf00c6) (w 0x1adc00986050012 0x15640088019158e 0x11c00180050242 0xd40028b0f0082)) (q (w 0x187c022800a8013 0x5ba005c5810c86 0x142c0800b004a 0x2e002800312aa) (w 0x46002800312a9 0x5bc009c63f0085 0x1264068802a802b 0xa1c1ca83d30f1a))) (q (q (w 0x103c426401990ba 0x212c35f87670c06 0x46c42d82fb0032 0x3943a2801302da) (w 0x2174597885b002a 0x1400580110b02 0x14566800f0012 0x137c23d87448017)) (q (w 0x149451282510496 0x1040018823161e 0x2c002807f00ea 0x208c29888e48023) (w 0x92c03f885b0006 0x2403f801105f6 0x1456680050016 0x1c00f8035008e)))) (q (q (q (w 0xec07f40038042 0x1dea003c4f3004e 0x96c3de854f08fa 0x183444785cf005a) (w 0xbc53080011336 0xc2ac8039017a 0xc01180068003 0x16c0148ada800f)) (q (w 0x2c32004c43b0e36 0x19a400f8005000e 0x6a003c021000a 0x10ec2a980230062) (w 0x1a005c00309e6 0x2c44b401188ea 0x3c423480088027 0x10ec02b803113b2))) (q (q (w 0x4400580070006 0xa3412d40098026 0x3744d989450066 0xf2005c5590006) (w 0x2c00040138006 0x6004800f0026 0x213442e88330bf1 0xb7c33687070b02)) (q (w 0x155429489f903c2 0x1c5c2dc800d052a 0x5c4e481070b6e 0x38401f89d908c2) (w 0x1401380230076 0x2400184f3006e 0x28740088001001e 0x600f8041000a))))))) (w 0x11c000846f000d 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h55 h59 h95 h97 h103 h107 h108
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2557794 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4047,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z997 82),(R u55 Z1968 55),Z3220⟩,⟨⟨Z328,Z4142,Z328,Z328⟩,Z1217,(R u108 Z2268 108),Z3602⟩,⟨Z565,Z1424,(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z783,(R u95 Z1640 95),(R u63 (R u55 Z2826 55) 63),Z3965⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4065,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1069,Z2054,Z3337⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,Z1256,Z2331,Z3670⟩,⟨Z628,(R u95 Z1475 95),Z2653,Z3903⟩,⟨Z812,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2911 u128 128),Z3984⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4091,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1120 82),Z2109,Z3462⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),Z2364,Z3760⟩,⟨Z665,Z1529,Z2710,Z3925⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),Z2971,Z4010⟩⟩,⟨⟨⟨Z281,Z4126,Z281,Z281⟩,(R Z1178 u119 119),(R u107 Z2211 107),Z3546⟩,⟨Z512,(R u95 Z1378 95),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3824⟩,⟨Z722,(R u127 (R u95 Z1588 95) 127),Z2788,Z3945⟩,⟨Z917,Z1905,Z3016,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),Z2013,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z343,Z4146,Z343,Z343⟩,Z1224,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨(R Z590 u44 44),Z1432,(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z787,(R u34 (R u1 Z1666 1) 34),(R u55 Z2863 55),Z3971⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4071,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1082 18),(R Z2059 u103 103),Z3399⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,Z1268,Z2341,Z3697⟩,⟨Z634,(R Z1498 u125 125),Z2680,Z3909⟩,⟨Z816,(R u107 Z1792 107),(R (R Z2934 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4101,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u55 Z1136 55),(R u34 Z2137 34),Z3467⟩,⟨(R u65 Z450 65),(R u82 Z1325 82),Z2369,Z3765⟩,⟨Z671,Z1536,(R (R Z2747 u119 119) u125 125),Z3931⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2992,Z4015⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4130,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1190,(R u108 (R u107 Z2253 107) 108),Z3561⟩,⟨Z529,Z1394,(R u108 Z2474 108),Z3837⟩,⟨Z735,(R u127 (R u95 Z1595 95) 127),Z2795,Z3951⟩,⟨Z952,(R u34 Z1922 34),(R (R Z3093 u59 59) u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4057,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1023,Z2020,Z3317⟩,⟨⟨Z372,Z4151,Z372,Z372⟩,Z1228,Z2309,Z3620⟩,⟨Z605,Z1439,Z2623,Z3881⟩,⟨Z791,(R u34 Z1723 34),Z2897,Z3976⟩⟩,⟨⟨⟨Z146,Z4075,Z146,Z146⟩,(R u18 Z1094 18),(R Z2086 u43 43),Z3432⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,Z2345,Z3733⟩,⟨Z648,Z1503,Z2691,Z3915⟩,⟨Z820,(R u34 Z1811 34),(R (R Z2960 u123 123) u125 125),Z3999⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4107 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u55 Z1148 55),(R u108 (R u98 Z2154 98) 108),Z3493⟩,⟨Z472,(R u82 Z1334 82),Z2375,Z3795⟩,⟨Z703,Z1541,(R Z2751 u125 125),Z3936⟩,⟨(R u82 Z903 82),Z1875,Z2998,Z4019⟩⟩,⟨⟨⟨Z308,Z4134,Z308,Z308⟩,Z1199,(R u108 (R u107 Z2257 107) 108),Z3578⟩,⟨(R u107 Z547 107),Z1400,Z2511,Z3849⟩,⟨(R (R Z750 u31 31) u47 47),(R u95 Z1600 95),(R u63 (R u55 Z2811 55) 63),Z3956⟩,⟨Z963,(R u98 Z1938 98),(R u108 Z3111 108),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1058,Z2034,Z3325⟩,⟨⟨Z391,Z4155,Z391,Z391⟩,Z1242,(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3899⟩,⟨Z795,(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128),Z3980⟩⟩,⟨⟨⟨Z184,(R Z4079 u103 103),Z184,Z184⟩,(R u82 Z1109 82),Z2096,Z3445⟩,⟨(R u65 Z434 65),(R u18 Z1290 18),Z2359,Z3741⟩,⟨Z657,Z1513,Z2699,Z3919⟩,⟨Z830,(R u98 Z1826 98),Z2965,Z4006⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4111 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1160 95),(R u98 Z2163 98),Z3505⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),Z2379,Z3813⟩,⟨Z718,Z1547,Z2781,Z3940⟩,⟨(R u82 Z910 82),Z1898,Z3010,Z4025⟩⟩,⟨⟨⟨Z315,Z4138,Z315,Z315⟩,Z1212,(R u108 Z2262 108),Z3593⟩,⟨(R u107 Z556 107),Z1407,(R Z2539 u97 97),Z3860⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),(R u63 (R u55 Z2820 55) 63),Z3960⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),(R (R Z3198 u61 61) u64 64),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4048,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),(R u55 Z1974 55),Z3221⟩,⟨⟨Z329,Z4143,Z329,Z329⟩,Z1218,(R u108 Z2269 108),Z3613⟩,⟨Z579,Z1427,(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨Z784,Z1643,(R u55 Z2829 55),Z3966⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4067 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1070,Z2055,Z3339⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,Z1259,Z2332,Z3680⟩,⟨Z630,Z1478,Z2670,Z3904⟩,⟨Z813,Z1752,Z2912,Z3985⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4093,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),(R Z2115 u97 97),Z3463⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),Z2365,Z3762⟩,⟨Z667,Z1530,(R u55 Z2716 55),Z3926⟩,⟨(R u82 (R u65 Z859 65) 82),(R u108 (R u98 Z1839 98) 108),Z2989,Z4012⟩⟩,⟨⟨⟨Z282,Z4127,Z282,Z282⟩,Z1182,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3553⟩,⟨Z513,Z1381,(R (R Z2459 u47 47) u64 64),Z3830⟩,⟨Z723,(R u127 (R u95 Z1589 95) 127),Z2789,Z3946⟩,⟨Z922,(R u34 Z1911 34),Z3017,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4053 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),Z2016,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z348 u103 103),Z4148,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1225,(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨Z593,Z1433,Z2594,Z3876⟩,⟨Z788,(R u34 (R u1 Z1668 1) 34),(R u55 Z2865 55),Z3972⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),Z2064,Z3412⟩,⟨⟨(R u1 Z411 1),Z4164,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1271,Z2342,Z3703⟩,⟨Z643,Z1500,Z2681,Z3911⟩,⟨Z817,(R (R Z1795 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4104 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u55 Z1139 55),(R u108 (R u98 Z2145 98) 108),Z3488⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),Z2370,Z3773⟩,⟨Z694,Z1538,(R (R Z2748 u119 119) u125 125),Z3933⟩,⟨(R u18 Z894 18),Z1854,Z2994,Z4016⟩⟩,⟨⟨⟨Z300,Z4131,Z300,Z300⟩,Z1191,(R u108 (R u107 Z2254 107) 108),Z3572⟩,⟨Z541,Z1395,(R u108 Z2479 108),Z3840⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1597 95) 127),Z2804,Z3952⟩,⟨Z953,(R u98 Z1932 98),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4058,Z88,Z88⟩,Z1038,Z2021,Z3318⟩,⟨⟨Z377,Z4152,Z377,Z377⟩,Z1229,(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨(R u108 Z606 108),Z1441,Z2624,Z3895⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),Z2898,Z3977⟩⟩,⟨⟨⟨Z159,Z4076,Z159,Z159⟩,(R u18 Z1095 18),(R u107 Z2091 107),Z3434⟩,⟨(R u1 Z421 1),Z1282,Z2356,Z3735⟩,⟨Z651,Z1504,Z2692,Z3916⟩,⟨Z821,(R u34 Z1812 34),(R (R Z2961 u123 123) u125 125),Z4000⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4108 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1150 u31 31),(R u108 (R u98 Z2157 98) 108),Z3495⟩,⟨(R Z484 u2 2),Z1337,Z2376,Z3799⟩,⟨Z705,Z1542,(R (R Z2752 u119 119) u125 125),Z3937⟩,⟨(R u82 Z906 82),Z1886,Z3001,Z4020⟩⟩,⟨⟨⟨Z309,Z4135,Z309,Z309⟩,Z1200,(R u108 (R u107 Z2258 107) 108),Z3579⟩,⟨(R u107 Z548 107),Z1401,Z2525,Z3854⟩,⟨(R Z772 u111 111),Z1606,(R u63 (R u55 Z2814 55) 63),Z3957⟩,⟨Z964,(R u98 Z1942 98),Z3112,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1059,Z2051,Z3327⟩,⟨⟨Z393,Z4156,Z393,Z393⟩,Z1248,(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3900⟩,⟨Z796,(R u98 Z1739 98),(R Z2908 u119 119),Z3981⟩⟩,⟨⟨⟨Z185,Z4083,Z185,Z185⟩,(R u82 Z1113 82),(R u107 Z2102 107),Z3451⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),Z2361,Z3756⟩,⟨Z659,Z1515,Z2700,Z3922⟩,⟨(R u18 (R u1 Z833 1) 18),(R u108 (R u98 Z1827 98) 108),Z2966,Z4007⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4112 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1163 95),(R u108 (R u107 Z2198 107) 108),Z3521⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),Z2380,Z3816⟩,⟨Z719,Z1548,Z2782,Z3942⟩,⟨(R u82 Z912 82),(R (R Z1900 u97 97) u103 103),Z3012,Z4026⟩⟩,⟨⟨⟨Z317,Z4139,Z317,Z317⟩,Z1214,(R u108 Z2265 108),Z3594⟩,⟨(R u107 Z557 107),Z1413,(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2821 55) 63),Z3962⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R (R Z3199 u61 61) u64 64),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4049,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),(R Z1980 u47 47),Z3223⟩,⟨⟨Z331,Z4144,Z331,Z331⟩,Z1222,(R u108 Z2275 108),Z3614⟩,⟨(R Z588 u44 44),Z1428,(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨Z785,(R Z1658 u128 128),Z2859,Z3967⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4069,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z2056,Z3372⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,Z1260,Z2333,Z3684⟩,⟨Z632,(R u95 Z1484 95),Z2678,(R Z3906 u103 103)⟩,⟨Z814,Z1753,Z2922,Z3986⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4095,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1129,(R u34 Z2125 34),Z3464⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),Z2367,Z3763⟩,⟨Z668,Z1533,Z2732,(R Z3928 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 (R u98 Z1840 98) 108),Z2990,Z4013⟩⟩,⟨⟨⟨Z287,Z4128,Z287,Z287⟩,Z1184,(R u108 (R u107 Z2250 107) 108),Z3559⟩,⟨Z518,(R u95 Z1384 95),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3833⟩,⟨Z724,(R u127 (R u95 Z1592 95) 127),Z2793,Z3947⟩,⟨Z940,(R u34 Z1916 34),Z3071,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4055,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),Z2017,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z352 u103 103),Z4149,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1226,(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨Z594,Z1437,(R u55 Z2595 55),Z3878⟩,⟨Z789,(R u34 (R u1 Z1669 1) 34),(R u55 Z2866 55),Z3974⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4073,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),Z2070,Z3415⟩,⟨⟨(R u1 Z414 1),Z4165,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1274,Z2343,Z3704⟩,⟨Z645,Z1501,Z2682,Z3913⟩,⟨Z818,Z1799,(R (R Z2938 u59 59) u61 61),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4105 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u55 Z1142 55),(R u98 Z2148 98),Z3489⟩,⟨Z455,(R u82 Z1331 82),Z2371,Z3774⟩,⟨Z695,Z1539,(R Z2749 u119 119),Z3934⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,Z2995,Z4017⟩⟩,⟨⟨⟨Z302,Z4132,Z302,Z302⟩,Z1196,(R u108 (R u107 Z2255 107) 108),Z3574⟩,⟨(R u107 Z542 107),Z1398,(R (R Z2485 u111 111) u128 128),Z3841⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1598 95) 127),Z2805,Z3954⟩,⟨Z961,(R u98 Z1936 98),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4059,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1046,Z2029,Z3321⟩,⟨⟨Z378,Z4153,Z378,Z378⟩,Z1235,(R Z2324 u111 111),Z3633⟩,⟨(R u108 Z607 108),Z1447,Z2630,Z3896⟩,⟨Z793,(R u98 Z1735 98),Z2901,Z3978⟩⟩,⟨⟨⟨Z161,Z4077,Z161,Z161⟩,(R u82 Z1103 82),(R u107 Z2093 107),Z3437⟩,⟨(R u1 Z423 1),Z1283,Z2357,Z3737⟩,⟨Z653,Z1509,Z2696,Z3917⟩,⟨Z822,(R u34 Z1815 34),(R Z2963 u125 125),Z4004⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4109 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1156,(R u98 Z2160 98),Z3496⟩,⟨Z486,Z1341,Z2377,Z3800⟩,⟨Z714,Z1545,Z2753,Z3938⟩,⟨(R u82 Z907 82),Z1887,Z3003,(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z310,Z4136,Z310,Z310⟩,Z1205,(R u108 (R u107 Z2259 107) 108),Z3589⟩,⟨(R u107 Z551 107),Z1403,(R Z2537 u97 97),Z3858⟩,⟨Z777,Z1617,(R u63 (R u55 Z2815 55) 63),Z3958⟩,⟨Z970,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4063,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1064,Z2052,Z3328⟩,⟨⟨Z400,Z4157,Z400,Z400⟩,Z1251,Z2329,Z3641⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3901⟩,⟨Z797,(R u98 Z1740 98),(R (R Z2909 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4085,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1115 82),(R u107 Z2103 107),Z3452⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),Z2362,Z3758⟩,⟨Z663,Z1516,(R u55 Z2703 55),Z3923⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2968,Z4008⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4113 u103 103),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u95 Z1166 95),(R u108 (R u107 Z2200 107) 108),Z3524⟩,⟨(R Z509 u66 66),(R (R Z1366 u31 31) u59 59),Z2435,Z3817⟩,⟨Z720,(R u127 (R u95 Z1583 95) 127),Z2783,Z3943⟩,⟨(R u82 Z914 82),(R (R Z1901 u97 97) u103 103),Z3013,Z4027⟩⟩,⟨⟨⟨Z318,Z4140,Z318,Z318⟩,Z1215,(R u108 Z2266 108),Z3595⟩,⟨(R u107 Z558 107),Z1414,(R u34 (R u18 Z2557 18) 34),Z3863⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2823 55) 63),Z3963⟩,⟨(R u18 Z983 18),Z1955,(R (R Z3200 u61 61) u64 64),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),Z2011,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z332,Z4145,Z332,Z332⟩,Z1223,Z2276,Z3615⟩,⟨(R Z589 u44 44),Z1429,(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),(R u55 Z2860 55),(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4070,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),Z2057,Z3395⟩,⟨⟨Z405,Z4162,Z405,Z405⟩,Z1265,Z2339,Z3691⟩,⟨Z633,(R u95 Z1487 95),Z2679,Z3908⟩,⟨Z815,(R u107 Z1780 107),(R (R Z2933 u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4099,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u55 Z1133 55),(R u34 Z2135 34),Z3465⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2368,Z3764⟩,⟨Z670,Z1535,Z2736,Z3930⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z2991,Z4014⟩⟩,⟨⟨⟨Z288,Z4129,Z288,Z288⟩,Z1187,(R u108 (R u107 Z2252 107) 108),Z3560⟩,⟨Z524,(R Z1391 u123 123),(R u108 Z2472 108),Z3835⟩,⟨Z725,(R u127 (R u95 Z1594 95) 127),Z2794,(R Z3949 u103 103)⟩,⟨Z950,(R u34 Z1917 34),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,Z2019,(R Z3228 u125 125)⟩,⟨⟨Z353,Z4150,Z353,Z353⟩,Z1227,Z2307,Z3619⟩,⟨Z599,Z1438,(R u55 Z2601 55),Z3879⟩,⟨Z790,(R u34 Z1719 34),(R u55 Z2869 55),Z3975⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2083,Z3417⟩,⟨⟨(R u1 Z417 1),Z4166,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,Z2344,Z3706⟩,⟨Z646,Z1502,Z2690,Z3914⟩,⟨Z819,(R u34 Z1803 34),(R (R Z2959 u123 123) u125 125),Z3998⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4106 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u55 Z1145 55),(R u98 Z2151 98),Z3491⟩,⟨Z471,(R u82 Z1332 82),Z2374,Z3794⟩,⟨Z699,Z1540,(R (R Z2750 u119 119) u125 125),Z3935⟩,⟨(R u82 Z901 82),Z1867,Z2997,Z4018⟩⟩,⟨⟨⟨Z305,Z4133,Z305,Z305⟩,Z1197,(R u108 (R u107 Z2256 107) 108),Z3575⟩,⟨(R u107 Z545 107),Z1399,Z2488,Z3848⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1599 95) 127),(R u63 (R u55 Z2808 55) 63),Z3955⟩,⟨Z962,(R u98 Z1937 98),(R (R Z3097 u44 44) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4060,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1053,Z2031,Z3323⟩,⟨⟨Z382,Z4154,Z382,Z382⟩,Z1239,(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨(R u108 Z611 108),Z1464,(R (R Z2641 u119 119) u123 123),Z3897⟩,⟨Z794,(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨Z172,Z4078,Z172,Z172⟩,(R u82 Z1107 82),(R u107 Z2094 107),Z3439⟩,⟨(R u1 Z426 1),Z1287,Z2358,Z3739⟩,⟨Z654,Z1510,Z2697,Z3918⟩,⟨Z823,(R Z1824 u44 44),(R (R Z2964 u123 123) u125 125),Z4005⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4110 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1157 95),(R u98 Z2161 98),Z3498⟩,⟨Z492,Z1344,Z2378,Z3810⟩,⟨Z716,Z1546,Z2776,Z3939⟩,⟨(R u82 Z909 82),Z1888,Z3004,Z4024⟩⟩,⟨⟨⟨Z314,Z4137,Z314,Z314⟩,Z1211,(R u108 Z2261 108),Z3591⟩,⟨(R u107 Z554 107),Z1404,(R Z2538 u97 97),Z3859⟩,⟨Z778,(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2817 55) 63),Z3959⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),Z3177,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1065,Z2053,Z3333⟩,⟨⟨Z401,Z4158,Z401,Z401⟩,Z1254,Z2330,Z3652⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),Z2647,Z3902⟩,⟨Z805,(R u98 Z1742 98),(R (R Z2910 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨Z194,Z4087,Z194,Z194⟩,(R u82 Z1119 82),(R u107 Z2106 107),Z3460⟩,⟨(R u65 Z441 65),(R u18 Z1299 18),Z2363,Z3759⟩,⟨Z664,Z1525,(R u55 Z2704 55),Z3924⟩,⟨(R u18 (R u1 Z838 1) 18),(R u108 (R u98 Z1836 98) 108),Z2969,Z4009⟩⟩,⟨⟨⟨Z275,Z4124,Z275,Z275⟩,(R u95 Z1169 95),(R u108 (R u107 Z2205 107) 108),Z3536⟩,⟨(R Z510 u66 66),(R (R Z1367 u31 31) u59 59),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3823⟩,⟨Z721,(R u127 (R u95 Z1586 95) 127),Z2787,Z3944⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1904 u97 97) u103 103),Z3015,Z4028⟩⟩,⟨⟨⟨Z320,Z4141,Z320,Z320⟩,Z1216,(R u108 Z2267 108),Z3596⟩,⟨Z559,Z1423,(R u34 (R u18 Z2560 18) 34),Z3864⟩,⟨Z782,(R u95 Z1635 95),(R u63 (R u55 Z2824 55) 63),Z3964⟩,⟨(R u18 Z985 18),(R u55 Z1961 55),(R (R Z3201 u61 61) u64 64),Z4046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
