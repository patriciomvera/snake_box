import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483076154) (lf 90119) (lf 90119)) (lf 3825541159) (lf 113813011087502) (lf 3178789)) (node (node (lf 113810124955783) (lf 126458467762266) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446959) (lf 972895731106496662) (lf 3539287)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 1876195) (lf 133050571571216)) (node (lf 53330676293663) (lf 1679555) (lf 1099011914909499570) (lf 1335360))) (node (node (node (lf 10134560903) (lf 15704342592) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 7583899665) (lf 3506479)) (node (node (lf 3422724115) (lf 1876080) (lf 3422724115) (lf 3422724115)) (lf 63225878470707) (lf 119311374647448) (lf 3359079)) (node (lf 102815008792731) (lf 101717040758936) (lf 1908841) (lf 128653061865496)) (node (lf 88521156264080) (lf 113812943986823) (lf 942171) (lf 15435874339))) (node (node (node (lf 110512261111943) (lf 15435874371) (lf 110512261111943) (lf 110512261111943)) (lf 3288703019) (lf 1089990970819895490) (lf 3350935)) (node (lf 17044108140551) (lf 3825639445) (lf 1810525) (lf 3178869)) (node (lf 121506840682651) (lf 103366643761306) (lf 130307900334283) (lf 10469810204)) (node (lf 1482915) (lf 598025) (lf 3162371) (lf 117659421818926))) (node (node (node (lf 43433863553039) (lf 128656685744206) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417102) (lf 14564368533) (lf 3293511)) (node (lf 118207768879239) (lf 30239992635415) (lf 6510321753) (lf 85771570872336)) (node (lf 87421577519247) (lf 35738222010417) (lf 7852679267) (lf 117658348077086)) (node (lf 100617059377319) (lf 981897982156300482) (lf 3293461) (lf 119858981978166)))) (node (node (node (node (lf 9518817198302440800262) (lf 12483166266) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046897705) (lf 6510207053) (lf 3309861)) (node (node (lf 927837191354318991) (lf 14630715482) (lf 927837191354318991) (lf 927837191354318991)) (lf 35737416572945) (lf 66526426882133) (lf 3244381)) (node (lf 7969822190145161560200) (lf 35737953558553) (lf 1892455) (lf 10939990040)) (node (lf 53328528777233) (lf 1876169) (lf 66528306159669) (lf 1597603))) (node (node (node (lf 11208351879) (lf 13825065027) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 1728595) (lf 3309875)) (node (node (lf 3422773267) (lf 1876088) (lf 3422773267) (lf 3422773267)) (lf 102816619602099) (lf 6241869907) (lf 3539303)) (node (lf 102265185861787) (lf 4094124075) (lf 66528037642313) (lf 86871887822876)) (node (lf 417827) (lf 127008023109831) (lf 745531) (lf 917539))) (node (node (node (lf 1812062219) (lf 917571) (lf 1812062219) (lf 1812062219)) (lf 3288702989) (lf 7852433491) (lf 3473729)) (node (lf 30238650327059) (lf 7852171285) (lf 51133398229021) (lf 3252619)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 129758144512202) (lf 10469900316)) (node (lf 1482925) (lf 15638012103) (lf 3260675) (lf 15369355310))) (node (node (node (lf 25840603750407) (lf 119861129461846) (lf 25840603750407) (lf 25840603750407)) (lf 97318524477583) (lf 48934106587159) (lf 3457359)) (node (lf 118209782210711) (lf 1396146124410372118) (lf 63229100089443) (lf 100065222246416)) (node (lf 87971601760398) (lf 1441187618644951072) (lf 64329148424243) (lf 15369224222)) (node (lf 127005875314855) (lf 761933) (lf 3424537) (lf 126456051843126)))) (node (node (node (node (lf 1105927) (lf 1597504) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 7584096335) (lf 3309863)) (node (node (lf 6493974569610265067656) (lf 15704342624) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 66526426882073) (lf 3490145)) (node (lf 32437673631771) (lf 66524279136281) (lf 1612345848116068390) (lf 10201071640)) (node (lf 53330676293657) (lf 1026937276964864194) (lf 16443416757) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 14630469699) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 63227757748243) (lf 3473719)) (node (node (lf 46731190542357) (lf 15436021862) (lf 46731190542357) (lf 46731190542357)) (lf 837769598330101922) (lf 121510733439179) (lf 3244397)) (node (lf 33537051025429) (lf 3959775259) (lf 108807751488355205353373736) (lf 102265050841116)) (node (lf 1466531) (lf 7896134315035445444742) (lf 2007229) (lf 983075))) (node (node (node (lf 24740957888523) (lf 983107) (lf 24740957888523) (lf 24740957888523)) (lf 11611234445) (lf 6241820693) (lf 3178821)) (node (lf 47830836371463) (lf 16443154611) (lf 14832853205) (lf 3506553)) (node (lf 17044242358287) (lf 35738221912093) (lf 1941613) (lf 10940039198)) (node (lf 1368103) (lf 1044953874296258696) (lf 3350935) (lf 133052584837166))) (node (node (node (lf 81605370651179753903570950) (lf 126458199326806) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 96768768655502) (lf 1540279456911376406) (lf 3244369)) (node (lf 963870386017198214) (lf 100617327796375) (lf 8634112179769926238370) (lf 13087408144)) (node (lf 18144022470673) (lf 680003) (lf 13651113095330339110962) (lf 133051511095326)) (node (lf 127005338427527) (lf 15906480331) (lf 3326235) (lf 12214796342)))) (node (node (node (node (lf 2617434119) (lf 786496) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 6510190609) (lf 3326251)) (node (node (lf 792721505079378056) (lf 15436914790) (lf 792721505079378056) (lf 792721505079378056)) (lf 97318323159184) (lf 66526963769369) (lf 3228003)) (node (lf 32437673615371) (lf 101717107974297) (lf 127558852821158) (lf 117657945423896)) (node (lf 88521357598865) (lf 98530627489893313900199942) (lf 1693419988130136120) (lf 1335392))) (node (node (node (lf 84122371432583) (lf 827459) (lf 84122371432583) (lf 84122371432583)) (lf 1053937981860438178) (lf 133605361361107) (lf 3440955)) (node (node (lf 117108525703317) (lf 16241279088) (lf 117108525703317) (lf 117108525703317)) (lf 3825639475) (lf 120960977617098) (lf 3457393)) (node (lf 85835946946058649289785356) (lf 103916399583387) (lf 1925227) (lf 113260167282716)) (node (lf 434221) (lf 598087) (lf 16443613405) (lf 11677466670))) (node (node (node (lf 112161730035853) (lf 13825212494) (lf 112161730035853) (lf 112161730035853)) (lf 15906250925) (lf 16443416787) (lf 3293509)) (node (lf 87421443301511) (lf 16443220149) (lf 14832853149) (lf 3342715)) (node (lf 1288046537603203086) (lf 12685107357) (lf 1067481769849749676) (lf 10603724830)) (node (lf 56628003266567) (lf 120410416455883) (lf 3547567) (lf 12214362166))) (node (node (node (lf 96217938927759) (lf 14362280022) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688749) (lf 118211661586583) (lf 3359063)) (node (lf 84628054252200188107210772) (lf 828762948696850582) (lf 827491) (lf 9664462864)) (node (lf 35736342749209) (lf 1728707) (lf 133605898215603) (lf 12215148598)) (node (lf 8486285992611741450374) (lf 1695823) (lf 3440927) (lf 113262180548666))))) (node (node (node (node (node (lf 155655) (lf 15369453626) (lf 155655) (lf 155655)) (lf 3825606697) (lf 13893189774) (lf 3195173)) (node (node (lf 113811198697607) (lf 128657491050586) (lf 113811198697607) (lf 113811198697607)) (lf 62125695688721) (lf 118761685827734) (lf 3359067)) (node (lf 7969822190145161576596) (lf 31339772813337) (lf 1908965) (lf 9664659472)) (node (lf 35736342732825) (lf 1745091) (lf 133605831098546) (lf 548899))) (node (node (node (lf 11208302727) (lf 917568) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 7584096273) (lf 3522863)) (node (node (lf 1812127763) (lf 16241279077) (lf 1812127763) (lf 1812127763)) (lf 63225610002451) (lf 119311374549144) (lf 3424615)) (node (lf 120407194837147) (lf 101716906541208) (lf 66528037642343) (lf 10201464856)) (node (lf 1335331) (lf 127008023060679) (lf 942139) (lf 15436374118))) (node (node (node (lf 92919001391241) (lf 15436636262) (lf 92919001391241) (lf 92919001391241)) (lf 4094009387) (lf 1089990970954113218) (lf 3375425)) (node (lf 30238650343447) (lf 7852204085) (lf 53332555817045) (lf 3277173)) (node (lf 86322065875085) (lf 846779546229620890) (lf 130307900334251) (lf 15369207836)) (node (lf 1417385) (lf 7047159881) (lf 3187075) (lf 119858445107246))) (node (node (node (lf 25840603750411) (lf 13825343566) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899384334) (lf 16443482325) (lf 3342663)) (node (lf 118209782161559) (lf 1396146674501828646) (lf 6510288929) (lf 86871082516496)) (node (lf 720663361889681550) (lf 1441187618913452080) (lf 7852679251) (lf 119857371365406)) (node (lf 96218610196615) (lf 1053955576194228418) (lf 3326229) (lf 12214599734)))) (node (node (node (node (lf 1335431) (lf 133053390143546) (lf 1335431) (lf 1335431)) (lf 7046766601) (lf 7583948877) (lf 3326245)) (node (node (lf 1187857) (lf 827488) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 66526963769431) (lf 3318163)) (node (lf 1269787) (lf 66524816023607) (lf 57731273252903) (lf 95667712540696)) (node (lf 53330676293661) (lf 1745101) (lf 13724904574675183108148) (lf 13825064995))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 50033618231379) (lf 3326259)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 6241869851) (lf 3211625)) (node (lf 119857371906203) (lf 4094124059) (lf 66528037642281) (lf 10940022812)) (node (lf 811043) (lf 118211393151111) (lf 1702423338423107642) (lf 1335408))) (node (node (node (lf 2885804043) (lf 1597552) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 7852466261) (lf 3506497)) (node (lf 47830836371475) (lf 12416622771) (lf 53332555767837) (lf 3375481)) (node (lf 8117414155484147122316) (lf 35738222026797) (lf 129758144512170) (lf 133051376877596)) (node (lf 1876141) (lf 15638143177) (lf 3285391) (lf 126455514972206))) (node (node (node (lf 43432789794823) (lf 14362083414) (lf 43432789794823) (lf 43432789794823)) (lf 792729753094504590) (lf 48934106488855) (lf 3490127)) (node (lf 118209782145159) (lf 101717107957927) (lf 106993846205060452603936802) (lf 102264245534736)) (node (lf 87421510402190) (lf 1597507) (lf 7718330419) (lf 126454441230366)) (node (lf 127004935774343) (lf 893005) (lf 3490073) (lf 128655075131446)))) (node (node (node (node (lf 1006706695) (lf 13825065024) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 6510206993) (lf 3326247)) (node (node (lf 720655664502898824) (lf 917600) (lf 720655664502898824) (lf 720655664502898824)) (lf 97318457409704) (lf 66526963769429) (lf 3514795)) (node (lf 50029859676187) (lf 66524816023605) (lf 1612345298024710182) (lf 10201096216)) (node (lf 53330676293649) (lf 1630279) (lf 1103514964915290292) (lf 14630469667))) (node (node (node (lf 7305658333200028598407) (lf 14631329882) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 102158438020455122562727954) (lf 3506487)) (node (node (lf 10182981059645284720658) (lf 15704391786) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1089971177462849698) (lf 121510733439131) (lf 3285391)) (node (lf 51129237069845) (lf 11584825526706189451290) (lf 128108541542600) (lf 10469507100)) (node (lf 1859747) (lf 8486430125394151096454) (lf 1941725) (lf 1335416))) (node (node (node (lf 95118293082253) (lf 1597560) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 7852433429) (lf 3195205)) (node (lf 47832447049751) (lf 12685090997) (lf 121510733455517) (lf 3539321)) (node (lf 1288047087694594070) (lf 11658617006051033448476) (lf 13429720636300764741676) (lf 95668115193886)) (node (lf 30239724216359) (lf 1663051) (lf 3449251) (lf 11677925422))) (node (node (node (lf 87420906365063) (lf 128657222615126) (lf 87420906365063) (lf 87420906365063)) (lf 96218677297294) (lf 1540278906820018198) (lf 3162451)) (node (lf 963870386419851398) (lf 828762948696850582) (lf 8929260084949279064226) (lf 113259361976336)) (node (lf 35736342749213) (lf 811075) (lf 134706483716307) (lf 10604183582)) (node (lf 127005875298439) (lf 13758980237) (lf 3391773) (lf 12482773050)))) (node (node (node (node (lf 4764917767) (lf 827456) (lf 4764917767) (lf 4764917767)) (lf 12416524425) (lf 7583932433) (lf 3359023)) (node (node (lf 792721505079361672) (lf 15704342629) (lf 792721505079361672) (lf 792721505079361672)) (lf 1466419) (lf 119311441764505) (lf 3260771)) (node (lf 50029859659787) (lf 101717107875993) (lf 1044962122311188646) (lf 119856968712216)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 1693419987324829752) (lf 1876003))) (node (node (node (lf 110510650499207) (lf 1876035) (lf 110510650499207) (lf 110510650499207)) (lf 1053944578930204834) (lf 133605361377491) (lf 3473723)) (node (node (lf 116560313417877) (lf 983152) (lf 116560313417877) (lf 116560313417877)) (lf 4094074931) (lf 120960977617050) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 102816351084699) (lf 7315742819) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 16443613373) (lf 11677491246))) (node (node (node (lf 1171471) (lf 13825253454) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 14295916693) (lf 3342661)) (node (lf 100615985504407) (lf 16443154581) (lf 14832803997) (lf 3416479)) (node (lf 88521357615255) (lf 12685058205) (lf 7584161841) (lf 10603749406)) (node (lf 88858040197222780681601030) (lf 129206509478091) (lf 3383707) (lf 13087719478))) (node (node (node (lf 113810124972175) (lf 14630518874) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622121) (lf 118761685926086) (lf 3424599)) (node (lf 84628054252200188107210760) (lf 101167352037526) (lf 860261) (lf 126453501706256)) (node (lf 53328528793625) (lf 1859779) (lf 134156727894226) (lf 12482723875)) (node (lf 8486322021408760414342) (lf 1504245711217672206) (lf 3473695) (lf 117660227125306))))) (node (node (node (node (node (lf 548875) (lf 126456320278586) (lf 548875) (lf 548875)) (lf 3288670217) (lf 13893157006) (lf 3227941)) (node (node (lf 113811198828687) (lf 14630649946) (lf 113811198828687) (lf 113811198828687)) (lf 35737416605713) (lf 118211594469526) (lf 3391835)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 1941733) (lf 85772107743256)) (node (lf 53328528777241) (lf 1679561) (lf 2007157) (lf 1597475))) (node (node (node (lf 13355786375) (lf 16241279040) (lf 13355786375) (lf 13355786375)) (lf 32438747504683) (lf 12396644405983100600336) (lf 3162419)) (node (node (lf 3422740499) (lf 16242221170) (lf 3422740499) (lf 3422740499)) (lf 92487031301390908245950482) (lf 119311240331416) (lf 3457383)) (node (lf 120409073885339) (lf 1531963) (lf 62129454243913) (lf 133051108442136)) (node (lf 319523) (lf 118210990497927) (lf 876635) (lf 15704342563))) (node (node (node (lf 110511187435657) (lf 15704342595) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 1744981) (lf 3408193)) (node (lf 47830836387863) (lf 4094074901) (lf 53332555817037) (lf 3309941)) (node (lf 121506572230797) (lf 102816283967642) (lf 130307900137643) (lf 126454307012636)) (node (lf 1482921) (lf 7047028745) (lf 3195139) (lf 11677728814))) (node (node (node (lf 43432789794827) (lf 133054732320846) (lf 43432789794827) (lf 43432789794827)) (lf 1360112928808026126) (lf 9003002018649834406036) (lf 3342667)) (node (lf 100615985488007) (lf 1396146674501828630) (lf 1585320401323098144) (lf 10939924496)) (node (lf 87971601793174) (lf 1441187618913452064) (lf 7852679219) (lf 10603986974)) (node (lf 127005338443943) (lf 1053962173263995074) (lf 3211543) (lf 12214640694)))) (node (node (node (node (lf 1597575) (lf 12483231802) (lf 1597575) (lf 1597575)) (lf 11879653543) (lf 6510207049) (lf 3162407)) (node (node (lf 2214731791) (lf 1876064) (lf 2214731791) (lf 2214731791)) (lf 62126769446929) (lf 53332287348761) (lf 3375457)) (node (lf 17044376608787) (lf 31339772715033) (lf 1612345848116297798) (lf 100065759117336)) (node (lf 35736342700049) (lf 1876173) (lf 16443662549) (lf 13825761358))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 63227757764691) (lf 3359031)) (node (node (lf 5570453523) (lf 15435956326) (lf 5570453523) (lf 5570453523)) (lf 133603213615283) (lf 6107586587) (lf 3309929)) (node (lf 119859250970779) (lf 3959840811) (lf 108807456308923179341512744) (lf 95667980976156)) (node (lf 1368227) (lf 127007486173319) (lf 2007277) (lf 16241279011))) (node (node (node (lf 2885902347) (lf 16241279043) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 5973385237) (lf 3522881)) (node (lf 47832446984211) (lf 12685058227) (lf 53332555702301) (lf 3424633)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 129758144315562) (lf 10469965852)) (node (lf 1876149) (lf 14564270217) (lf 3293443) (lf 128654538260526))) (node (node (node (lf 43433863536647) (lf 14362124374) (lf 43433863536647) (lf 43433863536647)) (lf 96768768688294) (lf 1540279456911474758) (lf 3539279)) (node (lf 819742003801809030) (lf 101717107957911) (lf 106994141370980030466244642) (lf 9664200720)) (node (lf 1318945) (lf 581699) (lf 7718199347) (lf 128653464518686)) (node (lf 100617059360903) (lf 630797) (lf 3522841) (lf 12214730806)))) (node (node (node (node (lf 2617368583) (lf 14362001472) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 7583948817) (lf 3162411)) (node (node (lf 792713258540826760) (lf 16241279072) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318457409680) (lf 66526426865689) (lf 3539297)) (node (lf 32437673615379) (lf 66524816023593) (lf 127008828350631) (lf 13087473688)) (node (lf 88521357631641) (lf 56630687899719) (lf 1693419988130267224) (lf 14631067738))) (node (node (node (lf 1122313) (lf 786499) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 120410953392339) (lf 3522871)) (node (node (lf 10182981059645553156114) (lf 133056611369066) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1089973376486105250) (lf 121510733373595) (lf 3375473)) (node (lf 51131384569883) (lf 103916399648939) (lf 128108541542568) (lf 10469531676)) (node (lf 368681) (lf 8486466154191170060422) (lf 1941693) (lf 100067235512366))) (node (node (node (lf 112710479126669) (lf 117661569302606) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 14564368595) (lf 3227973)) (node (lf 47832446984199) (lf 12416622741) (lf 14832853197) (lf 3187075)) (node (lf 1288047087694594062) (lf 12685107381) (lf 15906726093) (lf 100066161770526)) (node (lf 56628003282983) (lf 50033081294923) (lf 3482023) (lf 102266795671606))) (node (node (node (lf 96216999387271) (lf 14362214486) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 119311441748167) (lf 3277139)) (node (lf 1253401) (lf 101167352135846) (lf 8929278099347788546210) (lf 117657408552976)) (node (lf 53328528793629) (lf 1630403) (lf 134706483716275) (lf 11678277678)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 3359007) (lf 12482797626)))) (node (node (node (node (lf 4765048839) (lf 1876032) (lf 4765048839) (lf 4765048839)) (lf 15637881001) (lf 7584096329) (lf 3440943)) (node (node (lf 1543675923) (lf 15705350250) (lf 1543675923) (lf 1543675923)) (lf 32439284441139) (lf 119311441666201) (lf 3309923)) (node (lf 50031738740763) (lf 101717040857256) (lf 127558852591782) (lf 10201333784)) (node (lf 88521290514584) (lf 118211393167559) (lf 13872496542763149099064) (lf 1335397))) (node (node (node (lf 92919001325703) (lf 1597541) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064422562) (lf 981902380739748034) (lf 3522875)) (node (node (lf 1237015) (lf 16241328242) (lf 1237015) (lf 1237015)) (lf 7852171315) (lf 120960977551514) (lf 3539313)) (node (lf 85837127663781805736280076) (lf 103366643826858) (lf 7315742763) (lf 119857237147676)) (node (lf 1384611) (lf 729161) (lf 16443482301) (lf 13087653934))) (node (node (node (lf 25840603766799) (lf 15369617486) (lf 25840603766799) (lf 25840603766799)) (lf 26941189316623) (lf 14832836821) (lf 3162439)) (node (lf 118208171548823) (lf 1499191) (lf 14832738461) (lf 3383707)) (node (lf 88521357615247) (lf 12684992669) (lf 1657386792527921200) (lf 13087522846)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 3211529) (lf 113261912113206))) (node (node (node (lf 113811198713999) (lf 14630559834) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688745) (lf 972895731106496662) (lf 3473751)) (node (lf 119309428072601) (lf 100617260679318) (lf 893029) (lf 128652524994576)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 134156727894194) (lf 12483584058)) (node (lf 1384489) (lf 13893189830) (lf 3490079) (lf 119859250413626))))) (node (node (node (node (node (lf 548883) (lf 128655343566906) (lf 548883) (lf 548883)) (lf 7046832169) (lf 113813011087502) (lf 3260709)) (node (node (lf 783713206245908614) (lf 133055537627226) (lf 783713206245908614) (lf 783713206245908614)) (lf 62126769446957) (lf 1777753) (lf 3539291)) (node (lf 7969822190145161576584) (lf 35737953558569) (lf 2007269) (lf 86871619387416)) (node (lf 35736342732817) (lf 1745097) (lf 66528306159701) (lf 1335363))) (node (node (node (lf 10134610055) (lf 983104) (lf 10134610055) (lf 10134610055)) (lf 58827026571307) (lf 12396716463577138528272) (lf 3277107)) (node (node (lf 5570224147) (lf 983141) (lf 5570224147) (lf 5570224147)) (lf 92487031319405306755432466) (lf 1794139) (lf 3506535)) (node (lf 120409073901723) (lf 4094124083) (lf 66527500755017) (lf 10201530392)) (node (lf 352291) (lf 127007083520135) (lf 876603) (lf 15704809578))) (node (node (node (lf 110512261177481) (lf 15705071722) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 6241820755) (lf 3440961)) (node (lf 47832447000599) (lf 7852236853) (lf 53332555816989) (lf 3342709)) (node (lf 8117414157133615939732) (lf 1548349) (lf 129207851638955) (lf 128653330300956)) (node (lf 1876137) (lf 14564270279) (lf 3227907) (lf 11677769774))) (node (node (node (lf 43433863536651) (lf 13825409102) (lf 43433863536651) (lf 43433863536651)) (lf 97318524510375) (lf 1761367) (lf 3359055)) (node (lf 118208171532423) (lf 1396146674501730326) (lf 1859683) (lf 95667175669776)) (node (lf 87971601793166) (lf 1441187618913386528) (lf 64329148555347) (lf 10604027934)) (node (lf 100616656707719) (lf 1679437) (lf 3375385) (lf 15369420854)))) (node (node (node (node (lf 13020446854) (lf 548928) (lf 13020446854) (lf 13020446854)) (lf 12416524455) (lf 7583948873) (lf 3211559)) (node (node (lf 88520417992845) (lf 15435874400) (lf 88520417992845) (lf 88520417992845)) (lf 97318524526737) (lf 66526426882121) (lf 3440993)) (node (lf 17044376608779) (lf 66524279136297) (lf 1612345848116297766) (lf 102264782405656)) (node (lf 53328528744465) (lf 1876181) (lf 16443662517) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 50033618214931) (lf 3424567)) (node (node (lf 29139004497941) (lf 133056342933606) (lf 29139004497941) (lf 29139004497941)) (lf 133603213631667) (lf 12765561280206010400794) (lf 3342697)) (node (lf 1286173) (lf 3959840795) (lf 108807751456828358694338600) (lf 100066027552796)) (node (lf 1400995) (lf 127008023044231) (lf 2007261) (lf 16241680498))) (node (node (node (lf 5033517067) (lf 16241942642) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 7852499029) (lf 3547567)) (node (lf 30238650327047) (lf 12148170901) (lf 12839352759550854397980) (lf 3449251)) (node (lf 1302559) (lf 35738221977629) (lf 129207784521898) (lf 10603487262)) (node (lf 1026919682631073954) (lf 15638012041) (lf 3326211) (lf 11677859886))) (node (node (node (lf 43433863667727) (lf 15369683030) (lf 43433863667727) (lf 43433863667727)) (lf 96768768688270) (lf 1540279456911474710) (lf 3211601)) (node (lf 963857191877664902) (lf 101717107859607) (lf 133606435250403) (lf 9664225296)) (node (lf 18144022470681) (lf 614467) (lf 63228563054643) (lf 10604118046)) (node (lf 127005875364007) (lf 14832738507) (lf 3244315) (lf 133053121708086)))) (node (node (node (node (lf 4764852231) (lf 14630469696) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 7584096333) (lf 3309867)) (node (node (lf 792721505079378060) (lf 983136) (lf 792721505079378060) (lf 792721505079378060)) (lf 97318457376912) (lf 66526963769417) (lf 3162467)) (node (lf 50029859659795) (lf 66524816023577) (lf 127558852821190) (lf 113259898847256)) (node (lf 88521357631633) (lf 56630687948871) (lf 1693419988130267192) (lf 786467))) (node (node (node (lf 9740205152083120300038) (lf 1597536) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 837765199746654370) (lf 133605092925651) (lf 3359035)) (node (node (lf 99516339658901) (lf 15704457322) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 120410684874907) (lf 3441009)) (node (lf 51131384569877) (lf 103916399648923) (lf 128108407095464) (lf 13087506460)) (node (lf 434217) (lf 1646665) (lf 1810621) (lf 102266258800686))) (node (node (node (lf 112161729937549) (lf 119860592590926) (lf 112161729937549) (lf 112161729937549)) (lf 11879686285) (lf 14832804051) (lf 3260741)) (node (lf 84023517546404981246148614) (lf 16443187381) (lf 121510733389981) (lf 3219847)) (node (lf 1288047087694561294) (lf 12685107373) (lf 15906726061) (lf 102265185058846)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 3514795) (lf 12214337590))) (node (node (node (lf 113809185431687) (lf 133055269191766) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622125) (lf 119311441748119) (lf 3342675)) (node (lf 48930482233367) (lf 101167352135830) (lf 1876069) (lf 119856431841296)) (node (lf 18144022437905) (lf 1663171) (lf 134706483585203) (lf 12214255651)) (node (lf 8486322024707362447522) (lf 14832738445) (lf 3408159) (lf 13087752250)))) (node (node (node (node (lf 9597689991) (lf 15435874368) (lf 9597689991) (lf 9597689991)) (lf 15637749897) (lf 6510157841) (lf 3457327)) (node (node (lf 1812111379) (lf 917605) (lf 1812111379) (lf 1812111379)) (lf 63225610018867) (lf 119311374647496) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 101717040857240) (lf 127008761233574) (lf 126454038577176)) (node (lf 88521290514576) (lf 127007486189767) (lf 942187) (lf 1876131))) (node (node (node (lf 110511187370119) (lf 1876163) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 1089988771796639938) (lf 3277117)) (node (lf 17044108140563) (lf 4094107701) (lf 120410617757850) (lf 3359091)) (node (lf 88521223397525) (lf 103366643826842) (lf 7181459499) (lf 10469769244)) (node (lf 1417379) (lf 860233) (lf 134156258083004) (lf 113261375242286))) (node (node (node (lf 43432789811215) (lf 126457662455886) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417126) (lf 16443449557) (lf 3211591)) (node (lf 100615582834823) (lf 31339772698647) (lf 995415378645057692) (lf 83572547584016)) (node (lf 88521357582479) (lf 851282596235411612) (lf 1990771) (lf 113260301500446)) (node (lf 88859811120682653817520134) (lf 129207314800843) (lf 3211535) (lf 117659958689846))) (node (node (node (lf 96217938911367) (lf 15369715802) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622097) (lf 118761685926038) (lf 3490135)) (node (lf 6789122479188201341064) (lf 1515577) (lf 958565) (lf 9664593936)) (node (lf 53328528793617) (lf 1646787) (lf 134156727763122) (lf 524323)) (node (lf 3288670247) (lf 113813011087502) (lf 3522847) (lf 12483035194))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a45fc43b08f5 0xa343dc44fd89fa 0xa0437642838506 0x219a141c2830dce) (w 0x230e44b88c18822 0x38400748c59176 0xe441ce8483118f 0x1b7435048c987b6)) (q (w 0x17d2466c6431197 0x234632188cf8dba 0x1b3c30e48d382a6 0x97c46bc6a311ab) (w 0x236e1d5800e91b3 0x23764478523112d 0x190a46fc4990e3d 0x126439148e18dba))) (q (q (w 0x54a471c8bb1126 0x1dcc4068181023a 0x1f420148e59112 0x19362ec864c91cf) (w 0x1b3c2fc48e986d2 0x237c44748eb8d46 0x175c32548df9162 0xcfa476c5fd06d2)) (q (w 0x54c47288ef8216 0xda432185db0bea 0x1c0c0c08309051a 0x23963f887730e4e) (w 0x191c478c6cf0d99 0x1ada47ac59711e7 0x101247bc6cd0d9e 0x23ee00788f9804e)))) (q (q (q (w 0x121c46d88fd8906 0x240608e87fe91ff 0x2374481c4ef0a2d 0x3a482c8930a42) (w 0xf2c47e4907804e 0x1f14141826091fb 0x16c007808300ee 0x16b42a58223080a)) (q (w 0x1b2c2ed861b1126 0xc5c2c289050b3a 0x242644b88ff0e3a 0x15cc47dc8fb0909) (w 0x1212484c9091217 0x12741c848c7918e 0x15241ed88c9121b 0x16b428388c70ae6))) (q (q (w 0x1b7430d48c78b1a 0x165413086cb1193 0x243e38f870b0a46 0x9842ce85230f95) (w 0x176c2e9861b0d9a 0xc5c1b486430c8e 0x23922cec90f0322 0x1fc43b987270186)) (q (w 0x1b2a2cec2830b3a 0x16640ab88e5919e 0x1c8c18580c30302 0x167445d87ed0ede) (w 0x1dc040802905fa 0x101423b805b0106 0x1b3c347459d8b0a 0x148c2ca490f8d9a))))) (q (q (q (q (w 0x120c01083d09223 0x16c42bb800f0b3a 0x145c1ef890911fe 0x16341ed839111fa) (w 0x88c46383fd0a0e 0x167647d85ad0a96 0x2032463c8cf0d19 0x1d5a47dc8890b52)) (q (w 0x1b2a47ec7630b52 0x242c2ce48ff8dba 0x242602d84028b3b 0x1b362e986cd0b31) (w 0x1b2a485c6dd0d19 0x244428689139196 0x1b7431b49158a46 0x22b421186fa8c6f))) (q (q (w 0x246621186e2922f 0x6ec32c868b0c11 0x202248ec37d1237 0x201248fc8850b52) (w 0xda2490c8810b52 0x1a92491c59911e6 0x236c2ce49258baa 0x6bc0d9854a8b3b)) (q (w 0x24a62d487fa924f 0xac40eb82350f81 0xabc494492b8fbe 0x1014014800e925b) (w 0x186a497c39f0a3e 0x163421e48e191c2 0x249c2ce854907be 0x23fc31649318b5a)))) (q (q (q (w 0xc2c171859711ff 0x24b414d87df1256 0x160c49788710a46 0xf6c43483911262) (w 0x141c2a4854b07be 0x21e42c7858d0b0a 0x16b4493859d10ea 0xbdc06f800e9257)) (q (w 0x165c24c82ff0e32 0x24b629189271222 0x24c62a38907080d 0xbf4498833d1251) (w 0x1434287839303a2 0x24b436585db0d42 0x24a629184e7124e 0xcf2496c3df0971))) (q (q (w 0x16a43e087fb046a 0x176c350850f03ae 0x24c618585970d96 0x21a449889290fbd) (w 0x15d44388523125a 0x24ac27384ef0ae6 0x167443c886b10ea 0x249c2d885af0b0a)) (q (w 0xdec2a4459d8b5a 0x16b42ce892986ee 0x24ae1c983fc8b3b 0xff2498c2ff05ed) (w 0x84c29b49338752 0x24de21d84b8926b 0x1dc49cc4230df9 0x1e9c49dc00f080a)))))) (q (q (q (q (q (w 0x1b7435a493d908e 0x1e9c46d893c927f 0x21cc44888b3108e 0xac007459d8b3a) (w 0x211c3d383fd0806 0x22ac1d6800e927b 0x161436589111283 0x25024a1c8470f4e)) (q (w 0x170c34b84ed122a 0x107420b837d0ca2 0x1e9c3d2855f0b0a 0xe4c44d8847108a) (w 0x176c33c846d0856 0x22dc24588b31286 0x25061c9859d1122 0xf641c883a1001d))) (q (q (w 0x250c4a088829287 0x211c3d3858d0a0e 0x211c3d3893b127a 0x100a49dc8911166) (w 0xac1c8893d87b6 0x3c2c685070742 0x17fa4a0c5ad124e 0x1dc20249438bb2)) (q (w 0x181436486b0928b 0x8d413945538aa6 0x251e0eb825e8c0b 0x22ec44b84230e05) (w 0x249c0078941128a 0xbda4a4c93b0b5a 0xbec3f6494b855e 0x9fc49182ff0616)))) (q (q (q (w 0x241c04180290f9e 0x122c2c28423080a 0x15cc2a449078326 0x16b41ef894d8972) (w 0x108c442494f8b5e 0x3c4a0890692a3 0x1ffa483c5ad124e 0x42c08e82230682)) (q (w 0x1f140be815504c2 0x16c04080830eca 0x176c2fa861b080a 0x1ad24a9c28d0d96) (w 0xa420249559192 0x1f8c06f82fb12af 0x124417f830b0e3a 0x21ec4a989110b2e))) (q (q (w 0x241c4498905111e 0x3c4a785b10b0a 0x24164a085ad124e 0x554483c10b0681) (w 0x1b8c11189538302 0x101402d808104c2 0xcf24acc2830dce 0x256411a854b0aea)) (q (w 0x16c42d685a90dd6 0x253c37b86ff0df2 0x256e157833c92b3 0x176c2fa861b12b1) (w 0x122c29185950d96 0x241437c86ff0df6 0x25044a285851292 0x16b4493859d001e))))) (q (q (q (q (w 0x24bc29b459d9276 0x13bc28b851f0426 0x249c28389410b3a 0xda22cec5ad1276) (w 0x131c3a445f58502 0x1aec2fd4905910a 0xd343a449278c3e 0x25061c98404925f)) (q (w 0x16a443d494980b6 0x24ec494859c92b3 0x16a43f9459d8b5a 0x251421186ec9277) (w 0x1e04411800f0742 0x16b42a483db0722 0x141c2c688111042 0x24ea4aec59d1032))) (q (q (w 0xe4c1fe8547067a 0x24ee2738585122a 0x122c40a88db08f5 0x15d440f893b090e) (w 0x205c4ae84ef0ae6 0x208c4138781129e 0x167440888191042 0x384241459d8b62)) (q (w 0x16942d387fc91b7 0x147410e82f49277 0x5f437c494f83d2 0x7c428e495d8302) (w 0x25860d8800e92bf 0x258e43483a91101 0x5aa312c6d50c49 0xc2c171496581d2)))) (q (q (q (w 0x9f4295855c92cf 0x1a8649f86a084fb 0x166c47bc8f70ab9 0x25a64938154927f) (w 0xd940aa834711dd 0x176c2ea86430bf6 0x55a30dc61b0c3e 0xac24b5c17b0186)) (q (w 0x18dc321496d8596 0x1ce41ef87468c6f 0x1b2432a496f8e7a 0x25ce0f7851892e3) (w 0xd9c4bac8d102ad 0x25e6042816692ef 0x25ee4178791001d 0x1a424bec31b01fd))) (q (q (w 0x25fe32586918d26 0x19aa334c6bb0cd1 0x174c317466b8d26 0x1a0e36e86828ba7) (w 0x1aee3fb877d001d 0x1df64198795001d 0x3a3cac6bb024a 0x3a3c0c8110f02)) (q (w 0x12f23ccc799106e 0x24324c0c4d507b2 0x175430f490d8936 0x260e32482630c3f) (w 0x12e23cfc79f001d 0x18b24c2c37706f2 0x3744bd49878dba 0x262e47985989313))))))) (q (q (q (q (q (q (w 0xb9c4c6c9870c85 0x26462eb8632931f 0x19ea4c9c5fd05ce 0x26562fc867b8d9e) (w 0x1b7433c499788e2 0x17e24cdc6cb1333 0x2644174499d8ba6 0x1874131499f8bfa)) (q (w 0x1f6c3bc800e9343 0x188e2ec86228ef3 0x20543ef830b10f1 0x26960f782fc9347) (w 0x1fc24d3c4d50721 0x26a63f187df0916 0x225a2ebc5d70bf9 0x1f8c40c85fd8616))) (q (q (w 0xa9c2e586269357 0x1e440e745cb8c0e 0x19441be479190de 0x6ec2e8860a935b) (w 0xdf4160891a8ba3 0x182e33c84708583 0x140448dc5070af9 0x26c64bf8366935f)) (q (w 0xbf24d9c12702d5 0x1df24dac1ad0362 0x8d413649b7824e 0xdd41bc84849373) (w 0x26f611a854c9377 0x6ea4dfc08502d5 0x13bc2a545538aa6 0x270e4c183669383)))) (q (q (q (w 0x1a12333c6dd0ccd 0xea420246858db6 0x271e1ce8404938b 0x19f24e4c6690bf5) (w 0x235431749cb924a 0x21e04384048c5f 0x55a46ac3750769 0x16a444149cd932e)) (q (w 0x14724e7c93b100e 0x7bc13949d183de 0xdd41bd851e93a7 0x275e291851093ab) (w 0x3a4ecc8ed02ad 0x3a4edc7750f7a 0x3a4dac9bb136a 0x2ea3c6c82b0f1a))) (q (q (w 0x141c2bd49dd859e 0x249c0ab49df8a02 0x6b40fc49e184c6 0x278e2ea86b883f3) (w 0x27963e0848b0fa5 0xc7a4f3c3ad0809 0xda218fc321038a 0x25542ae432184fe)) (q (w 0x27a6202885892ab 0x101235fc6dd0d7d 0x20c20249eb8756 0x5924f7c3ab13db) (w 0x27ce06e89f1832a 0x27d60e181c90639 0x1bda4fbc3ab0065 0xddc1fe49f98846))))) (q (q (q (q (w 0x75c44049fb86ea 0xa6c19e49fd8fc2 0x101a500c22313ff 0x8741e84a038756) (w 0x281e365859a940b 0x1012504c0e7001d 0xb4c19f4a0b805e 0x49c0b34a0d8596)) (q (w 0x28463178264941f 0x1804509c6d50b81 0x8ac50ac1bb0012 0x14842cb422b844e) (w 0x28662c38598942f 0x1fe43ab807b0dd5 0x26dc03986f69437 0x12642cc4a1d824e))) (q (q (w 0x288647f8598943f 0x2082511c4610175 0xd9a512c8b70616 0x22513c26111c2) (w 0xb922e0c5c30b82 0x10122e1c5db0c5a 0x23fc2cd45db8062 0x93411d4a2985ce)) (q (w 0x28b62ed82729457 0x190c517c34706c9 0xc2c3934a31867e 0x18dc1b24a338612) (w 0x7de0d681f6946b 0x28de3da830b0f71 0x8da51cc1270975 0x28ee092800f0106)))) (q (q (q (w 0x16622ecc5d90c79 0xf7c2a4463d8622 0x287e1888a1e947b 0x13ca51fc1d70a25) (w 0x5a2279c1b30a02 0x17543184a418102 0x88c2a8854a9487 0x291e1ef8406948b)) (q (w 0xda2524c3df0805 0x108c4314a4b8616 0x293e291859a949b 0x9c22eac5d50c91) (w 0x8d41374a518062 0x83410b89f694a7 0x17562ea86b893ef 0x108c3b746b986d2))) (q (q (w 0x295e185875894ab 0x12e44d3c4d1134d 0x25564aa826094b3 0x164a52dc39d07f9) (w 0x26341724a5d88be 0x9ba530c36514bf 0x9ba531c24f04aa 0x290c3524a65841a)) (q (w 0x290e22c843e8d4b 0x12fa533c29104e1 0x19ca534c37706f2 0x16142cc46738daa) (w 0x20404289da94d7 0x29be1ef84be94db 0xcfa538c5210b35 0x9fc37f4a2f945e)))))) (q (q (q (q (q (w 0x96c1408a738f9e 0x29ce1418a7294eb 0x120a53bc311104d 0x10ec25f4a79873a) (w 0x1a8e36786a294f7 0x29f60fc820f05ed 0x121253fc3a9080d 0xe42540c02d0062)) (q (w 0x2142014a8388ba 0xa401883fe950b 0x204c0408780950f 0x2a2e01884829513) (w 0x1212546c3c708fd 0x2a463c08a8f8756 0xe42549c1c30645 0x12442cc4a9588ae))) (q (q (w 0xa5c0e18294952f 0xa5e1ec83fe852b 0x2a6628886a505cd 0x101a54dc5850b2d) (w 0x29f417e4a9d810a 0x1c54384800e953f 0x2450986508e13 0x6f40074a1386fa)) (q (w 0x2a86273857c837b 0xbd2551c2af05f9 0xd12552c1d105fe 0x14042784aa7855e) (w 0x71c023839089e3 0x26c64d884e4808f 0x12f2554c43b08fd 0x236a555c4d507ba)))) (q (q (q (w 0x118c2bd4aad921a 0xff2557c4390976 0x12342724ab187be 0x2a3654684849567) (w 0xb9455ac98d06d1 0x172e2e581ba956f 0x221255cc2bd0aca 0x168c2d488b90876)) (q (w 0xfde1fb80949577 0x2af60a9899508dd 0x231e0a988c709c9 0x2afe25f83ef0975) (w 0x160a560c0c502a5 0xf8c25c4ac3855e 0xb944ce8156958b 0xb442bb8592958f))) (q (q (w 0x262e4c583649593 0xd12565c127067d 0x2b3609384bf0a8e 0x10941be89710ce1) (w 0x10bc2158a12884b 0xb4416c833c8ce3 0x314246899685b3 0x10d41f049719582)) (q (w 0x1212567c3770722 0x16742bf4ad18752 0x2996532827295a7 0x21e2028029010d) (w 0xf6c56ac5550a91 0x2b660cc816895af 0x108c3734adb80f6 0x2b7e1ec840295bb))))) (q (q (q (q (w 0x59a570c2af0af9 0x6043a9807b0242 0x37456d4ae382da 0x26464c8867e95b7) (w 0x1002572c99d05c9 0x12b4237440180b6 0x1b742ff867902a6 0x17fe34a868d0c9e)) (q (w 0x19e6237899502ad 0x54a573c4110f9d 0x2ba60698997932e 0x2bae28685230f9d) (w 0x1eda576c17b0e15 0x1b743054aef8b52 0x79c18d82fa8c17 0x2640cd80588dbb))) (q (q (w 0x196c1be4af1812a 0x2bce2c6857a8cb7 0x166a57ac0e30e15 0x2bde291850d1226) (w 0x1f12316c90b0c59 0x1a4c33f490b95ce 0x18d632786348cff 0x2b9e23d802f08fd)) (q (w 0x2be6201802b07f9 0x2bee57383b308f5 0xed61fe8af90769 0x7e257ec5550721) (w 0x2bfe17a82f7005a 0x1942580c0d302a5 0x19461be86970daa 0x162c32c868b0d89)))) (q (q (q (w 0x148c2864b0386fa 0x2c1e10a82fa960b 0x2c26347867b08dd 0xdf2585c1e90a31) (w 0xc41d846558caa 0x147a586c5170a32 0x24d428f4b0f875a 0x255c28f49358a2e)) (q (w 0x2bb43a94b11875a 0x121407184a495db 0x19641be4b1388f6 0x2c561ee84b88cb3) (w 0x28240b48073001d 0x6040c987530dce 0x1dd63de877502da 0xb92504cae30e59))) (q (q (w 0xf842a44ae381a6 0x2bae57587ca962f 0x1ee451b831715e9 0x166c479836495eb) (w 0x2c6e04084049633 0x11b258ec3a908f5 0xc5c4c54b1f9336 0x2c8e02f81549643)) (q (w 0x13ca592c30906d1 0x6cc27844f386f6 0xad60d882b489e3 0x10f20fac1ad03e9) (w 0x141c2c9443d86f2 0x13d60d984f48b27 0xaca1d8c3750761 0xde422042b38362)))))))) (q (q (q (q (q (q (q (w 0x8de0d782368883 0x8e211dc1af0475 0xddc1f04239835e 0x10fe1bc843e87c3) (w 0x7ea221c3790885 0xdd41d941fb835a 0xac60d882b08767 0xf9211ec1af0479)) (q (w 0x14142ac43e586ee 0xf8e1bb83e28ab3 0x14ca29ac5030a69 0x140c29b45338a06) (w 0x6c60d8896c8a6f 0x29724b6c3791485 0x6bc5154a438a0e 0x29762838ac89457))) (q (q (w 0x162a296c4fb0a59 0xdbc1eb458b89fe 0x8b60d3822c87af 0x14c2297c4fb0a5d) (w 0x6a4153453189f6 0xa960d482a4854f 0x10ca0edc1a503b5 0x6940ef443386e2)) (q (w 0x7760d281dc83bf 0xe621cdc36d0735 0x6ac275439986da 0x13b60d584ec89d7) (w 0x28ea36ec0df0db9 0x13fc55c4a3b835e 0x8ae0d3822a9573 0x22338c3710ce1)))) (q (q (q (w 0x173c00445cd8b9a 0x17162e280088b9f 0x222e3c5c70011 0x18040dd40098b92) (w 0x180630181ba8b93 0x6ea301c6070375 0x194c1be41bb8c12 0xdf632b837c8c0f)) (q (w 0x17ca2d5c6d90b55 0x1b3c2f445f38db6 0x17ae34985ea8bd3 0x1a5a2f6c64f0bd9) (w 0x1b5432e46098daa 0x183636a860c8c9f 0x171230ac6d50c29 0x1b5c30045c58dae))) (q (q (w 0x181e36b86068c03 0x171a329c6c90d31 0x1b2432a45c78d92 0x195e359869a8cab) (w 0x180a004c6b30011 0x1acc1be46038d66 0x178634585e086fb 0x173232ec68b0cc1)) (q (w 0x1a2c32c45cd8d16 0x178e32085e28cb3 0x184a2f8c6410be1 0x190430c46138c82) (w 0x18ae320862a8c33 0x3a2e7c6410b9d 0x70400741ad835a 0x6ce0d9800e8383))))) (q (q (q (q (w 0x3a0d1c1a3001d 0x6fc00741af835e 0x19063c3800e837f 0x3a330c79d001d) (w 0x1e8c007468b8ea2 0x1a5e3d7800e8d27 0x3a34cc7ab001d 0x1ecc007469b8e56)) (q (w 0x1b263d3800e8d67 0x73a007c6e5001d 0x1e240e7400b8016 0x13ae1b984ea839f) (w 0x13aa276c37309d9 0x13e427644eb89f2 0x13e641f879e89db 0x13d2367c37b09e1))) (q (q (w 0x116452e44f58a02 0x6ce1bd81b28dab 0x19020d1c7850345 0x20f4330464186d6) (w 0x73e41f81ce8cc3 0x1a4a345c75d0d15 0x213c34b46939086 0x1a6642586988d2f)) (q (w 0x1aca34dc7370d35 0x211c36446b390a6 0x3e378800e8d93 0x25c236bc1a91571) (w 0x122432c46d982f6 0x2c7c48846db891e 0x1bc600589608dcb 0x3c2395c34d06c9)))) (q (q (q (w 0x4ac19f4751804e 0xcfc12782388f0b 0x17343144787868a 0x16644cd846e8f13) (w 0xed61ec83b48f3b 0x160a3cfc1131601 0x5523d1c57d08b2 0xcfa3d3c3fb1392)) (q (w 0x32c2e747ab8242 0x1ece0ab80d10f5f 0x6ca41ec1f30359 0x16943e6484381ca) (w 0x272613a836692e3 0xda452ec8f30b35 0x2b26214857e9573 0x11ba550c29b1541))) (q (q (w 0x10a425d4b1f8852 0x2ca60628abc964f 0x2cae07383af0909 0x15223cec0c70f39) (w 0x2f42414b2d8aa2 0x2cc6063846e965f 0x1e72599c0290359 0x1aac296479d8622)) (q (w 0x1cc0b44b358c02 0x2ce657389da966f 0x2cee25b8af913b5 0x5a259ec6db0d39) (w 0x2f40b44b3f81ca 0x2d0e08584ba9683 0x2d1621483d30971 0x12125a3c10b1601)))))) (q (q (q (q (q (w 0xac2424b498726 0x2d360e885189697 0x8242964b4f8a42 0x136c26e839096a3) (w 0x2d560c8836496a7 0xbda5abc0dd0905 0x9d41b44b598632 0x236e1d788da96b7)) (q (w 0x15223bac7750f71 0xb0c2c54b5d89de 0x10dc2bd42c38b36 0xb0c2ca4b5f8b1a) (w 0x2d8607184828587 0x10ca5b1c58f0af9 0x2d962368471014e 0x16625b3c3f107c5))) (q (q (w 0x133a5a8c59516a2 0x12125b4c6550d12 0x24a5b5c3af01c2 0x3845764b6d87e6) (w 0x2ce2576c9db01ce 0x17443574b398876 0x2dbe4bf84e48d5f 0x49c0b24b7186ca)) (q (w 0x2dd62b1891096e7 0x147a5bbc2d10b25 0x14625bcc1f3074e 0x14725bdc51f0792) (w 0x16f419f4b7d94e2 0x2c242724b7f8afe 0x2e06092833e9613 0x13bc5ae83ef162d)))) (q (q (q (w 0x2e0e1d78482962f 0xd045c2c2cd0565 0x15941724b87868a 0x2e2e47882c29713) (w 0x11b25c6c1ff0ba1 0xf8c25e4b8f8852 0x2e4e21f8ac49723 0x1b1a5cac2af05e9)) (q (w 0x134c1c84b978ba2 0x39c5c144d389ae 0x2e6e07384829733 0x7d25cec3a50905) (w 0x2e7e28c85170062 0xbf417d82cb0569 0x2e8e0758b829743 0x12e25a1cb431601))) (q (q (w 0xf7456a4ba5887e 0x2e9e30781dc95ab 0xcf25d4c0590129 0x148428b4bab8566) (w 0x2cb61e98b2c975b 0xcf25d7c043020d 0x54a5d8c2af0466 0x2f42424bb38186)) (q (w 0x2ede157833e976b 0x15ea328c65109d9 0xabc57f4bb9887a 0x2ef630485c89777) (w 0x65c0b34bbf89da 0xea428b4bc180f6 0x1ec57681689787 0x5ec0c787530dce))))) (q (q (q (q (w 0x11544964aed82da 0x2f1e1ec8ba4978b 0x8da5e4c3db0721 0x23e42414bcb84a6) (w 0x1dc4ed4bcd8756 0x2cc62468b30979f 0x1eca5e3c38b178d 0x4123d9c155021e)) (q (w 0x2f4646a802f004a 0x11bc236801b0735 0x2f1622e8bc48037 0x24ca5e9c39f07f9) (w 0x1b542df4bd587be 0x2f665e689da97af 0xf7c4968b3b0979 0xff41cf89a71677))) (q (q (w 0x1ef42d087c307be 0x242c3df87d10f92 0x15242d98b3a97b7 0x13cc2d087c307be) (w 0x1f4448587bf17b6 0x243e48784e497b7 0x1f325eec6070cbd 0x2f6e3e88bdb0b3e)) (q (w 0x17425efc38709bd 0xb925f0c2870516 0x34c0ab45698ad2 0x2f961d689da97c7) (w 0x276a5f3c3930a19 0x16c20249db8742 0x2fae1f78a8297d3 0x240c49a83cb17b1)))) (q (q (q (w 0x2fb61d487c909de 0x24d23bac77509c9 0x13bc3e4838717ca 0x2fbc2ce8bb897df) (w 0x2b725f7c53909de 0x10125f8c405179e 0x108c3738bcf17ca 0x1f3c3e2890b0f7e)) (q (w 0x28dc57a894a97cb 0x16a42cd87b705fe 0x148c3ba868f11e2 0x24aa3bac7cf0f96) (w 0x139c2788aeb07be 0x23c448885850af6 0x1ef4346868f1196 0x2432495c7cb0f9e))) (q (q (w 0x2f3c2018b3907b2 0x2bb4211870b0dce 0x1f243de892b09ca 0x1dd43e1843b0f9e) (w 0x2c7a385c90b0f7e 0xabc17b8ad3017a 0x166c3db82ff146e 0x266447885a50b52)) (q (w 0x242c3df868d0d1e 0x1ee40c58a088eeb 0x108c3738aef0f73 0x242c3df877509ca) (w 0x1f043e787cb0a46 0xe4c5f847758e16 0x24ac4cc842908da 0x1f3c48587bf0d1a))))))) (q (q (q (q (q (q (w 0xf7c2d387cc9257 0x2f3c3dc84030f6e 0x24ac27284230dce 0x1f043e7890b0f7e) (w 0x2f943ba87c30e16 0x1c2e5ed87c50fa6 0x1dd64858bd90f7d 0x1ede287801d0731)) (q (w 0x1c2c243877513c9 0xe2c24f470b8f8a 0x16142bf4775870a 0x1f3632c86c48f73) (w 0x1efc38584c11675 0xeb428e492b9216 0x115422049e583e6 0x145c1e589349413))) (q (q (w 0x1ede3db850c946f 0x190c2cd855b06d1 0x2fb44b84aeb91e2 0x1f0c5ed890b0f7e) (w 0x2bb45f7897095db 0x1f0c5ed890b0f7e 0x10142768be692e3 0x1b2c4658bcf0b4a)) (q (w 0x196430486c50586 0x108c20e86e7135a 0x242c3df87bb0f8e 0x130c2628bdb0abe) (w 0x148c3e2870b0f86 0x1f4c3e789710f96 0x1b9e38587c509c2 0xe443e1c9db0809)))) (q (q (q (w 0x1ef421c8bcf15be 0xe8420247c78f92 0xe445e787c28f97 0x12e42bd83d90b1a) (w 0x13c43e78add0f8e 0x1f143e487bd1256 0x1b9c5ed870b0982 0x1b9e5f2890b0f7e)) (q (w 0xcfa385c90d16ad 0xe7445f47bf92c2 0x1f1e0618ac68f87 0x14da3e4c0db02d1) (w 0x196a3e9c3cb0432 0x156c2cd490b882e 0x25c627789349257 0x13c24edc02d0359))) (q (q (w 0x13c611a827103e2 0x120a56ec0e702d5 0x15ec3f74aed8756 0x161421484e70ace) (w 0x148c488846d0a1a 0x1fa43ef87f11352 0x10141c983ad0756 0x23c432188cb1332)) (q (w 0x1ed22b3c7ed0c8e 0x1ed613a828104e2 0x2bbe3ea85a90fc1 0x1f7457ac4110fd9) (w 0x2ce620887dc963f 0x9241f6844d0581 0x92609e813b0406 0x1f8c160c4230fd9))))) (q (q (q (q (w 0x1fb420887e29677 0x1ba403d8b1e96af 0x1fc259dc7e31676 0x8d41a24bd9862e) (w 0x2f96277854e97b7 0xfa430385dd006d 0x13941df84490416 0x11bc2cd859901f6)) (q (w 0x266447885e90d22 0xda432186470c96 0x1f943ec87f1062e 0x1f8c3ef848d0322) (w 0x1c340738011017a 0xde3eb877901b2 0x1de2105c4c70fc5 0xdc13a80990042))) (q (q (w 0xde3748b3b02b6 0x56e57a85670fb9 0x101401887b50fd9 0x1f8c58f8b3b0fae) (w 0x177624c87f08acf 0x1c322b3c5670ef1 0x5a43f181990bba 0x17763748b3b006e)) (q (w 0x1a543268bd906d1 0x1c3410585dd09ca 0x159c0cb872f0332 0x5b437487e30fae) (w 0x82e59d803702d2 0x1f541a6815b06cd 0x1cbc10587e1024e 0x1f5c3bc8567032e)))) (q (q (q (w 0x5a40b686e90fc6 0xde1608b3b006e 0x1f8a0adca4f0fd1 0x101458f4037806e) (w 0x2cec01b816b005e 0x16943f040378fc6 0xdc3bc420b8fd6 0x126418b8b70806f)) (q (w 0x159e47082608583 0x177608a81190b9d 0x1ed613b827b0b91 0x9ca59dc07d14a5) (w 0x46c2e64b718a8e 0x9ec0dd4be7822e 0xf6c4734bed84ee 0x2fc609384be97df))) (q (q (w 0x2fce1a082cd0689 0x1de25fac1250681 0x11542bd4bf78016 0x1d41384bf988be) (w 0x2ff611a834097f7 0x9ca5ffc4ef17f1 0x9ca600ca6503f6 0x28ac1394c038062)) (q (w 0x3144e64a2b84e2 0x30160f28518939b 0x1392603c0850809 0x26645034c098982) (w 0x2e5e5cb858a940f 0x302e2a583f107c1 0x23342874c0d8a9e 0x12841c384a2919b)))))) (q (q (q (q (q (w 0xb0e3e682c28943 0x2ae2251c7e717ed 0x14423e6c2810a46 0x1de2489c59b1226) (w 0x7941364ab980ee 0x303e089815497ef 0x30464c0839f0721 0xaf4609c6c50b15)) (q (w 0x305e0c48728982b 0x30661d5807707fd 0x12ea60dc3ab1289 0x117425d4c1d934e) (w 0x29543b24c1f8722 0x16bc2bf4a558dc6 0x308e4ed84829843 0x147c29081d11451))) (q (q (w 0x9c4b04c258a2e 0x30a625b83fc984f 0x120a4c7c98f06d1 0xb441584c2b9412) (w 0xeca616c5830af6 0x121423f8c2f878e 0x30ce47885969863 0x160a61ac4150df1)) (q (w 0xb442c14c378876 0x2852168c43b0af6 0xac42c14c398486 0x307a61dc43b05a2) (w 0x7bc17d4c1f957e 0x6bc0d68272987b 0xdd41bb8a9c987f 0x310604289ea953b)))) (q (q (q (w 0x1df24c7c309131d 0x84c0fa4c4381ce 0x1c6a0fac5170a3e 0xbf43f14c458322) (w 0x11542414c4783ae 0x2cfa624c3ab151e 0x2044f34b3f8102 0x153c5e585489897)) (q (w 0xb92626c4e71797 0xea428f48ff91fe 0xdd41bb83fe989f 0x31461d1839087ff) (w 0x153a629c3a903e9 0x315e3648c5587be 0x7560ec81d51429 0xe6262cc6150b91))) (q (q (w 0x263a5eec36d17ba 0x188c12f4c5b8502 0xa8615082e298bb 0x14042818bc31131) (w 0x2c961408b2498bf 0x97a630c4750809 0xea428e4c6391c2 0xf2c1e4848298cb)) (q (w 0x190c4c382e298cf 0x31ae25b848498d3 0x121423f802b185d 0xa4015851e985f) (w 0x31be1d1848298db 0x14ca638c347144d 0x136425e453398ce 0xbc28f4c738246))))) (q (q (q (q (w 0xbd4072896098eb 0x115c21f4c7785f6 0x31ee0eb888e98f3 0x31f61c884391839) (w 0x262a63fc0d90ef9 0xcec17e4c818b0a 0xfc42a74c8384e6 0xa044aa4c858a96)) (q (w 0x321e208881292ab 0x104c37f4c899032 0x1b8a646c8931917 0x1bca647c06100de) (w 0x323e647875f00ba 0x2162648c4111031 0x10444114c93986a 0x31ee63d87e2992b))) (q (q (w 0x208a64bc0d308dd 0x5fc3764c999912 0x1d9264dc8190eb2 0x327e3af8c9d8822) (w 0x1f72650c41110b9 0x10444564ca396ae 0x1d7c0888738994b 0x4443a44ca78ff2)) (q (w 0x2762654c8090ede 0x327c3b74cab8186 0x32be0698ac6995b 0x32c63b784110ebd) (w 0x218c456839707f5 0x32d620888549967 0x104465bc2811025 0x1bc3ac4cb98aba)))) (q (q (q (w 0x2c34b4cbb9026 0x2c35d4cbd914a 0x49c1a24cbf9006 0x36403f81689983) (w 0x331620886989987 0x9b2663cc9d0edd 0x1fe2599c26f1666 0x2c3454cc98822)) (q (w 0x2c3c04ccb8ed2 0x333e40e822f199b 0x3332668c4231031 0x37c17e4ccd903a) (w 0x1fc3c04cd383da 0x335e07e816899ab 0x7e266cc90f0b31 0xc7266dc029010a))) (q (q (w 0x337610782cb05d6 0xec266fc3ad0065 0x33443764ce196f6 0x338e277851e99a3) (w 0x339640f83971029 0x208a673c4ef0a31 0xb4c19e4ce98846 0x854107826c99d7)) (q (w 0x33be0cc8b3699db 0x29aa678c3930a3d 0xd5c5d54cf391e2 0x33de22b843c99eb) (w 0x33e613982311455 0x152a67dc4151175 0x8c61188cfd8aae 0xd0267fc07f02d5))))))))) (q (q (q (q (q (q (q (q (w 0x33aa531c22f14c6 0x83c1354ceb8596 0x104c5264d01842a 0x340e21186e0949b) (w 0x335c6114d058e92 0x6bc17e80310052 0x335e06d89bb0676 0x2212683c4110e71)) (q (w 0x342e42b8d098822 0x343644484990e35 0x1cc2687c3a50949 0x3a688c7ff098e) (w 0x208a689c07f00f2 0x104437f4d15990e 0x12fc55f83e29a2f 0x346e0738cfe9a33))) (q (q (w 0x34760938a69035e 0xbf268fc4131121 0x254443d4d2183da 0x3a403989b492a3) (w 0x349609383409a47 0x2834693c2b3067d 0x34ae21187009a53 0x309c19f4d2d9172)) (q (w 0xe5c3ee4c2782ce 0x41c51180fe9a5f 0xcf2511c0d9007a 0x148428c4d3186aa) (w 0x246648c87649a67 0x3032674cce90dd9 0x8d42a74c0d846a 0x34de03f82729a6b)))) (q (q (q (w 0x30d642c8c351125 0x1bca69cc41510b1 0x254437b4d179a2e 0x29365268d1692a3) (w 0x84404c4c35986a 0x34ee2598cf69a2f 0x34f623f8ae701d9 0x9aa69fc1e317f5)) (q (w 0x350614881e300ea 0x9c26a1cc6906c5 0x1a2a6a2c027005a 0x148c2ae4d4780ee) (w 0x2fd26a5c2811a93 0x16843b14bf586b2 0x9d44744d4d8ee2 0x354609284ba9a9f))) (q (q (w 0x354e10e83cb0a6d 0x35561e583c71205 0xbea6abc3ad0d15 0xac429b8d59843a) (w 0xf841c58bb90b1e 0xebc586802f0062 0x1d746ab868b074e 0x10e45794bb989de)) (q (w 0x2ee41ee8d5b8722 0x1da43ae868b074e 0x2abc1c84bb989de 0x13bc3b4875d07ba) (w 0x246604a89189abb 0x1dbc6ae83e107e6 0x946658b0d0432 0x8cc1d783a718da))))) (q (q (q (q (w 0x2ee415689610676 0x2ee66ab84ef0eba 0x10f26aec3af0d15 0x1a2a6afc39107ba) (w 0x35746af8d61874e 0x1d745dc85830f46 0x356a5dcc4ef0ed2 0x1da45dc8c851ac2)) (q (w 0x32141f084ef0eba 0x2ee66ab84ef1772 0x14626adc4ef16bd 0x356c57e4d599ab2) (w 0x2ee45ae87690eba 0x103c20582c29ab7 0x124423689990d96 0x10a422d81050e0e))) (q (q (w 0x1dbc29b857b043a 0x2bf42228bff0b1a 0xec42908025005e 0x1d746ad8761161a) (w 0x157c3b3875b0ed2 0x355c3af839309de 0x2bf65dc8b5d0ee6 0x1e725aec2ab16c5)) (q (w 0x358457e479d8922 0x1a2c0f8823695fb 0x14da5dcc57d055a 0x163c5dc4d57870a) (w 0x2bf4277851f0392 0x1a2c63689189773 0x9443b78537079e 0x84c5dc8ccb049a)))) (q (q (q (w 0x2bf448184ef0a3e 0x1254363858a9233 0x166c2cb82790ba2 0x278c365855d04fa) (w 0xc441718631130e 0x7d401681050e0e 0x7443b3874f04b6 0x1a2a24ac7550a3e)) (q (w 0xb3c24a875303e2 0x15f414d82ab0596 0x332c1e782b70b1e 0x1dcc3b78537146e) (w 0x14842af87690aae 0x2bf4481851f0426 0x13bc48c854b0aa2 0x2034248870e892b))) (q (q (w 0x1fc4248870c8ea7 0x1c2424886b29207 0x122c248871c9233 0x1c9c246889695fb) (w 0x126438c4bb995fa 0x2ee443c8ccb90d6 0x1c5c24688549ab7 0x35864da897a9abf)) (q (w 0x358e392848d1129 0x1dc26b2c4110edd 0x84c1384495892a 0xf942014d678432) (w 0x5bc5d94d69870a 0x6b454e878c9767 0x59401389889ad7 0x64c3b2498982ce)))))) (q (q (q (q (q (w 0x4224aec95d0dc6 0x1bc3ee4d6d816e 0x118405b84a49adf 0x13d61bd84f49ae3) (w 0x2f3a4edc37913b5 0x257464d4bcf80fa 0x2bf657e8cca92bb 0x351a5f5c37717d5)) (q (w 0x159460a4c9b80f6 0x332e06c8cee982b 0x2ab2677c0eb1a41 0x26145624aad801a) (w 0x30461ba8c10958b 0xed2511c1c51445 0x6940ea43b5870a 0x2e4e4c28b9283ab))) (q (q (w 0x152260fca69183d 0x73c3784d2187c2 0xb060c882c08de3 0x1562278c00d09e1) (w 0x9c5a54d4784a6 0x35ce0f68ba09697 0x12ea473c3df11cd 0x104c39c4d758982)) (q (w 0x14146904d778dc2 0x35ee01382fa9af3 0x1cca46acd6911a9 0x2dec29b4d69830a) (w 0x10543814d7d8a32 0x3606208888e9aff 0x36c0b24d8390be 0x361e11b854a9b0b)))) (q (q (q (w 0x19c2297c6af0a5d 0x7b40d64671872a 0xbc4b04d8998ee 0x36360418a0a9b17) (w 0x363e45785231179 0x36464558523116d 0x364e454800b0d65 0x2be2670cce10a3d)) (q (w 0x116423f4d9587be 0x365e07182f688b3 0x1962619c5851865 0x2c0d944218842) (w 0xaa43784d998a02 0x18fe301863e9b37 0x165a481c9030fbd 0x8d45994d9d8a46))) (q (q (w 0x28b60418a2c9b3f 0x2b9a6d0c43b0af5 0x4342e74da38876 0x49425e4da5821e) (w 0x36a64e984f29b4f 0x366a6d5c07504e5 0x7cc17a4dad8522 0xbea6d7cd9b15fe)) (q (w 0xb417b4db1805e 0xbda6d9c2af172a 0x36d601681e71b36 0x12144dd83c71505) (w 0x102c32d4a8388fe 0x36e61d7851c9b6f 0xe5c2394dbb8d9e 0x35ee0148d7a9b7b))))) (q (q (q (q (w 0xbd26dfc5510ab9 0x10a46ba4dc183de 0xbec0f48d9a9aeb 0x7a46704dc385ee) (w 0x371e07582fa9b8b 0x28a26e4c3970ebd 0x372e1888491018e 0x37366758ced1b31)) (q (w 0x370c6c5cd8b05e9 0x146428f89d5043a 0xd5419f4dcf83d2 0x374e07387089ba3) (w 0xd8a6eac0e50e11 0x2c3644dd79306 0x2c0d74dd9913a 0x2174005878c9bb7))) (q (q (w 0x217c0eb87dc9bbb 0x378646b82629bbf 0x143a46bc8d70a1d 0x139444a48d991b2) (w 0x2a545734de38b3e 0x167c4034a95801a 0x30c38c4de58b46 0x75c54c4de781a6)) (q (w 0x37a605e847e9533 0x1f7a6f5c00b0f31 0x379e6f3870d018a 0x75c6f6c0c30e3d) (w 0x37ae4468dea9bdf 0x226644c800b0d25 0x37c63f881d71161 0x10ec55f8a830975)))) (q (q (q (w 0xf241e588be9be7 0x368c4b0857e9beb 0x37d41c88beb08c6 0x12ec55f8a6914f6) (w 0x1bc1fd4df58876 0xb9a6fcc3971bef 0x12c61c4dfb81a6 0x12126fec26304be)) (q (w 0x3ac4868bf91a1e 0xcec3cc8c3b1b46 0x343e61b8837111a 0x257417f88ed1645) (w 0x1d46bd88590df2 0x1d940f682730106 0x21ac2fe8cae9bff 0x17f60b9805b1696))) (q (q (w 0x21ac58080d3133d 0x17f413981d11502 0x30b4092873f02e6 0x1d940858dff0fc6) (w 0x20dc59982750536 0x2cf427645fd8b06 0x2c144888b3d8816 0x18e41cb892511e2)) (q (w 0x343c199886b0c76 0x2b542a588590446 0x169c43d88910b3a 0x157c44588350b52) (w 0x42c2c285830536 0x224c44b857b0b5a 0x380606f89609bff 0x26ac0e882fb05ea))))))) (q (q (q (q (q (q (w 0x165c2888afd05fe 0x20dc47886a31222 0x142444988dd112e 0x37ac36e87989c07) (w 0xc4c18a81bb047e 0x232c36585971356 0x1b6c34e84ed160a 0x1e5c445883515fa)) (q (w 0x142446e8819112e 0xe5c2c2840b0b1e 0x1674449885910d6 0x38162d188950b4e) (w 0xd2c5f084fd0ab9 0x194c6ff86b10692 0x139c27684bb0d3e 0x381437289150852))) (q (q (w 0x222c70186b70816 0x16a443d88970f2e 0x142444988dd1032 0x21ac1cb85af0b0a) (w 0x22542d3859d10b2 0x75c37344fd8b46 0x2d2c07582730fc6 0x121428781d10f32)) (q (w 0x245436583931196 0x224c46e88970b2a 0x13f421d85850a12 0x16bc4a6854709ce) (w 0x21ec2d388910b5a 0x194e2d188950b52 0x152a358cae70f31 0x1ac424386531a1e)))) (q (q (q (w 0xf7427e843b0976 0x22542d685af129a 0x22442d4887b0b46 0x2d2457b44fd8b4e) (w 0x1c74158831701d6 0xf742df890d059a 0x20dc44684b50a82 0x12d627388931032)) (q (w 0x136454180e70251 0x1e6425a84b909aa 0x166a25ac88d0d62 0x3ac3f189ab11fe) (w 0x12d46f980bd12c2 0x225c1928837111a 0x224c46e85a71122 0x15fc14d8da10a12))) (q (q (w 0x22542d4887b0876 0x258225ac4fd0b46 0x15fc25a848715ce 0x168c44a88370876) (w 0x12d627e85a910f6 0x7440f682e90fc5 0x1f142e782730196 0x332c3b28df900ca)) (q (w 0x196c1fd8c9300b6 0x1a9c20586350cd6 0x21641cb8b050d52 0x20d41e983df0a8e) (w 0x16a443d87971116 0x139c44985a71122 0x22542bf829b0af6 0x122457e84fd0b46))))) (q (q (q (q (w 0x225c25a886b091e 0xbfc51a46538022 0x404082833302da 0x2774111834d01b2) (w 0xfc2a6873f0252 0x16cc26884d90216 0x194c25c84bf14b2 0x21ec1928837111a)) (q (w 0x20642d388910b52 0x168c44a857f0536 0x225c57e848709fa 0x31dc4d54653896a) (w 0x143c2cd81d105fe 0x18ec31c892511e2 0x4a4111834d0666 0x1364085854d0e7e))) (q (q (w 0x20dc25c84bf0b66 0x237440c8897064a 0xa6c2bd84e71126 0x13f42d188950afe) (w 0x169c44887990ca6 0x18e628485a910f6 0x11b420784490585 0x232c205867f0d96)) (q (w 0xe5c58289150d4e 0x194c31c83df10b2 0x20d42bd84e70f32 0x168c44a88971116) (w 0x169c44885a910f6 0x13f4284889311ba 0x1c7227ec4b510d6 0x26ac18b82fb01be)))) (q (q (q (w 0x14442cd81d105fe 0x19f44cc89250d96 0x237440c889708da 0x12d443585091126) (w 0x2cf231cc4fd0852 0x18ee449888b106a 0x332c3b280650f5d 0x196c1fd84731926)) (q (w 0x1a9c205866b0cfe 0x2bf4244863b160a 0x21641db83970c72 0xf4c1ee83df0722) (w 0x1e5c4458835111a 0x169c4488897106e 0x10a425a886b1126 0x168c44a84fd0872))) (q (q (w 0x18ee00885a910f6 0x30542c583490665 0x13c08382ff0b2e 0x1940aa83fb02da) (w 0x1d942ee80cb0b9e 0x1b146498ccb0072 0xfe420586db0cb6 0x168c3cb888b106a)) (q (w 0x121c00888931032 0x250c44b848f0912 0x1a9c33586a90bb2 0x11cc05e88cb0d96) (w 0x19fc57c8859072e 0x142444988dd0d4e 0x18ec27e842910d6 0x13e25a889715fa)))))) (q (q (q (q (q (w 0x20d41cb8b3d0a19 0x224c46e85a71116 0x225c25a886b0a12 0x17662d18799009e) (w 0x194e5e580830805 0x20c0138c470dcd 0x143c1c981d1080e 0x194c2738579160a)) (q (w 0xc9402785d910b2 0x23742d38891112e 0x1e6431d85091126 0x13e2d1889509fa) (w 0x18e41cb8af910b1 0x21ac3cc863b009e 0x1ae46a5404f896a 0x8346f544b58502))) (q (q (w 0xb34137827314c6 0x350a166c3450682 0x20643f189ab03ae 0x34e227ec8190502) (w 0x350416686f90106 0xcd44b084fd0f8a 0x224c41b829b066e 0xd541ab8deb068e)) (q (w 0x4aa166c04f0ffe 0x12dc3cc820d1a6e 0x8d45ed89bd1666 0x23341b144fd906e) (w 0x13f43e2828103ae 0x15f42bf84e70d9e 0x148c40c8509059a 0x26ac3f188971126)))) (q (q (q (w 0x16d41ac85b1068e 0x1ffc1aa83571bd6 0x318c1b142cd809e 0x8d43e2828103ae) (w 0x167c448854b0446 0x16d4166889509e6 0x13c3ff8509068e 0x26ac3f188931032)) (q (w 0x165c2b0850e859b 0x157227ec8f10d46 0x187435b825f148a 0x13cc2cf889109fa) (w 0x225c2918509112a 0x176644988190502 0x14f4273854b1121 0x24942ae850f0aa2))) (q (q (w 0xa6c171863113c6 0x13c3ff8223067a 0xb344d588970a46 0x75c44988190502) (w 0x161455046398fc6 0x165c4b3850f0c77 0x194e47885d30d46 0x176431c825f0c3a)) (q (w 0x148c40c828103ae 0x26ac3f188971126 0x143c31d88948c73 0x1a8c27e859712ce) (w 0x148c40c88f10ba6 0x26ac3f188971126 0x21ac0b98b0089fb 0x49c61b873f0eca))))) (q (q (q (q (w 0x167c43d8895024a 0x42c11a88910b4a 0x27a231dc33f067a 0x21ac37c839700ea) (w 0x21ec2ae88bf051a 0x148c40c85a50a76 0x19ae1c988971126 0x2ccc2a582751b7d)) (q (w 0x19ac4b046b1846a 0x143c41b8561112a 0x1ac449288910a22 0x1b2c2cd8597090e) (w 0xa6c1718631130e 0x13c3ff88370c76 0x225c44985231032 0x1f1416689ab0fc6))) (q (q (w 0x13f435b85f90c72 0x18d414d896689fb 0x143c11a86a9067a 0x142427e84e70d9e) (w 0x148c40c804f0ffe 0xb343f188971126 0x324a27ec6390f8a 0x1e64335c08300ea)) (q (w 0x10ec43546b18c0a 0x1d942fe8173195e 0x1e6414d805b0e7e 0xd041398bf51a4a) (w 0x1b3c3f18819067a 0x22542d2887b0a12 0x74435888910b3e 0xb3431c87c509fa)))) (q (q (q (w 0x13c3ff88931356 0x2c14235886a8bfb 0x121c29d82e51b46 0x18ec2cd855d0536) (w 0x261c46588f113c6 0x190c3238649119e 0x142436787e31032 0x167c44a85a510f6)) (q (w 0x2244335827104ea 0x225c29182cd0d62 0x224c4d5804f0ffe 0x13f40e886390f8a) (w 0x11ae1568b62859b 0x5b41488a0f12b9 0x9c413a82cd06d2 0x169443d88190cd6))) (q (q (w 0x167c44a846b1bd6 0x74435886cf1122 0x142444989ab09fa 0x18e43e285fd045e) (w 0xb363cc804f0ffe 0x13f60f686b11125 0x36cc11782151bd5 0x2254139827108d6)) (q (w 0x2244367859f0cd6 0x1e640f6889309fa 0x17f60bc87cc89fb 0x1d9438e8d5b062e) (w 0xbec63b80eb01be 0x13f43e28819106e 0x1ffc44b8893059a 0x17f231cc509009e)))))))) (q (q (q (q (q (q (q (w 0x37c3b2871d1ab6 0x2b3a2fec0eb01ca 0x2b9c24183df074a 0x15442438afd0a92) (w 0x1d9231dc4b50f9a 0x18ec0b6817916e6 0x21ec56a888d0e3a 0x167c44884f30b42)) (q (w 0xbfc2fe8aa3112a 0x142427e87c50c72 0xb3444b88191126 0x33f231dc04f0ffe) (w 0x1b746f5866b8466 0x13cc2cf88910c76 0xbf455182a9112a 0x206431c82ff0bfa))) (q (q (w 0x224c16684fd0f8a 0x142402787ff112e 0x18746198ae08bfb 0x88c119825f0d9e) (w 0x236231cc35712b6 0x33ac5b1822309ce 0xabc5dd86391bd6 0x13f43e282810bb2)) (q (w 0x13c3ff88970a46 0x74444988190a12 0x13f616685fd03ce 0x13cc2cf866b1121) (w 0xbfc6d98db5112a 0x142444685fd09fa 0x1e64166804f0ffe 0xb36352850e809f)))) (q (q (q (w 0x10ec5a58a810c09 0x59c013816489fb 0x17f614083668bb3 0xd9231cc3dd0a99) (w 0xbea31dc30902f2 0x3840d746a59b6a 0x1ade03788588d63 0x276235cc06f13c1)) (q (w 0x1b1a372c27f00ba 0xa0c41147af8c56 0x854149428394ea 0x24c10b82928f8b) (w 0xabc2bf4217812e 0x2b842a1895a919b 0xc2452f8b2491b3 0x25360e48a9291ff))) (q (q (w 0x9c24f4c1fd1239 0x352c40a4a0f83c6 0xf7c42a4a3590ea 0x36c6658d60948b) (w 0x29d618b8b5494bf 0xa9c4c380a505cd 0x2a4e1b18d430c86 0x23ce2cd88f306c5)) (q (w 0x19462b084170ca1 0xd8c32388f10b2e 0x1fea550c4970926 0x1a7411a84ed0b46) (w 0x105c2a886590a96 0x20b432489e30aba 0x2bde43984e710da 0x6043b08cc312f5))))) (q (q (q (q (w 0x2d261b38b3d82da 0x124c24b8d5b15ee 0x21d443c852310d6 0x11141ef843c96ab) (w 0xb0c42a85490af6 0x105c208855110ee 0x15742c28561083a 0x192447889e31222)) (q (w 0x139c436882d0c8e 0x21e443a852310e6 0x1c645a48b7390d6 0x148c5aa88f3062e) (w 0x2d26435887910ea 0x2d562d1834b177d 0x155c6cd86dd12f5 0x1fec11a854b067a))) (q (q (w 0xc544d1831316aa 0x356c57b8b3d06d2 0x21bc4368493092e 0x21ac43984e70f1e) (w 0x21e42918b49068e 0x2cf438c4af790ea 0x155c6d64b3d8322 0x8d42a58b33067a)) (q (w 0x268c1898b550ff6 0x108c1b486f5062a 0xd1c57b8b73167a 0x21bc436886b1692) (w 0x21cc273882f0f1e 0x1bd257bc87910ea 0x6040c9876114be 0x2d26613816494bf)))) (q (q (q (w 0x2a844794bbb8242 0x13b42d0886891e7 0x21542a4869d07be 0x105c20885510cb2) (w 0x139c436882d1a96 0x278c24b849310e6 0xd9c550c64916e6 0x268c18b871914be)) (q (w 0x21b4416886b11e6 0x1f0443c88750a46 0x23dc2cb4b7395ee 0x21d4550887891ef) (w 0x332c4bd4aa190d6 0x1c643b086f5177f 0x644613c1810326 0x21ac55083691867))) (q (q (w 0x36ba550caf70f82 0x8cc623c97b0dba 0x1a92649c86f0a96 0x324c2ab897b01be) (w 0x1c645aa87fb19fb 0xc544d183170626 0x2bdc5b98aa105fe 0x139c3c7886f10da)) (q (w 0x1962550c87310f2 0x125c3284af7882e 0x23c42cd85970926 0xd2429183650c8e) (w 0x13b434f85d10626 0x2cf46cf87fb0b46 0xa1c14587c110d6 0x20b455082750502)))))) (q (q (q (q (q (w 0x21e4417878f10da 0x194640a887510e6 0x2f3c4bd8a510809 0x138c2cd4a5184b6) (w 0x2eec39d4aa186d2 0x5b40c0818b0ec2 0x20bc1b18369068e 0x252c4ed8ac296ab)) (q (w 0x252e17f89a3172a 0x17562ae85d516a9 0x2dce2088a5110a9 0xa0414687c10dea) (w 0x1fec4a585d504ea 0x21ac40a85a70a76 0x21dc43c84e70a46 0x2622274c65109d2))) (q (q (w 0x19463b0873b0242 0x10f2274c4e910e9 0x8b24c4c33f024e 0xa443c84d0f8096) (w 0x297c38c4d37851e 0x343c1314a5f8322 0x194438c4d0f84be 0x5b40c881810316)) (q (w 0x34e606f82fa8ca3 0x7c45874d4383e6 0x35f40e18dce961f 0x35144bd4dad83de) (w 0x540ef4daf987a 0x36ba6dfc25f04c2 0x7bc6be8219043a 0x13a443884e712e6)))) (q (q (q (w 0x174411f87909b5f 0x259c14d829d16c6 0x14ac28c81d103ca 0x168c47988770a42) (w 0x139c3c7886d105a 0x1f7c43c887510e2 0x261c27484eb0d3e 0x36bc4d183690c86)) (q (w 0x162a6e7c86b167a 0x165c0e884930542 0x7f42958d7d0b36 0x373c1a583490ba2) (w 0x190c323898711e2 0x139c3c7886d06d2 0x2cf443c887510e2 0x36bc4d187df10d6))) (q (q (w 0x13ac32b86c30d3e 0x640ee42a189d2 0x190c4c3896705ca 0x2f841a4829d06ca) (w 0x1a7c30982a10516 0x13a43c7886d09d6 0x2cf412d887910ea 0x36bc4d187df10d6)) (q (w 0x291214ec7fb0b4e 0x88c2a782a18822 0x139c28c81d104be 0x21d443584e910e2) (w 0x36fc11285d08caf 0x23cc189830b062a 0x16a443486570a42 0x1e3c436882d1192))))) (q (q (q (q (w 0xa043fd887910d6 0x21cc43a829d0f82 0x13a4275869f0c26 0xd9c53a8c26948b) (w 0x21e44358a450c86 0x21d414e87c10502 0x23c43218aa0948b 0xca412f861d1192)) (q (w 0xc542958d7d03a2 0xd2c1a485d103fa 0x21b4275869f148a 0x13a443884e70f1e) (w 0xa043fd887910d6 0x169c43a829d0f82 0x31b4302429d8ff6 0xa6c4b3897b03a2))) (q (q (w 0x16d4321833d130e 0x1f7c4d1854b06d2 0x139c4378dad046a 0x194443c84e910e2) (w 0x16b446c452b90d6 0x2a4c2a587df0b6a 0x16840dc822310ee 0x7444348d0f04be)) (q (w 0x23cc29085190cae 0x21c4273886d105a 0x1864192887910d6 0x13a4275869f0c56) (w 0x21cc29587c11192 0x35f2315c875053a 0x343c2e881d103fa 0x285c28c46578c32)))) (q (q (q (w 0x343c32b81d1058e 0x2d3c12f46198c32 0x186412582430baa 0xda432388f10c56) (w 0x21c4273878f10da 0x21ac328832510f2 0x1f0427484eb0d3e 0x21d414e88730a56)) (q (w 0x380419e46199192 0x8fc11185b51b86 0x1c6432b8dbf1926 0xc5c189830b062a) (w 0x232430c82ff1346 0x20bc3c7886f10da 0xc9443c887109ce 0x13a4275869f0c26))) (q (q (w 0xa74439852b0f82 0xe445bc897a847f 0x196442a844515ae 0x105c20e84111346) (w 0x20b411f864316aa 0x139c417886f10da 0x21ac14e887510e2 0x13a4275869d10e6)) (q (w 0xa046cf87c0847f 0x20bc439823f04ea 0x25ea11fc29d10ea 0x148428c84eb83e2) (w 0x36b44d1853b0baa 0x13a443884e710de 0x21d411f886b053a 0x74469985d48a57))))))) (q (q (q (q (q (q (w 0x14fc43b825f1296 0x139c464859f0a76 0xa7443584e910e2 0x14ac3e08875047e) (w 0x252c2cf887689d3 0x13a43218b550a57 0x8fc435829d09ce 0x9d45b9886a847f)) (q (w 0xa043e0828d0dea 0x35f211fc875047e 0x174214ec5191ace 0xbea274c30f060a) (w 0x35f410e851f1b16 0x8fc40a453b8a32 0xbd40158960847f 0x147c6be821d1ace))) (q (q (w 0x21a229fc97303de 0x8d43fd85a90542 0x21ac2a8854b0a92 0x1c6406f897a8c27) (w 0xbfc18b81d105f6 0x193446583690a1e 0x184c2ae86bd0d6a 0x2cf443c8523047e)) (q (w 0x20bc29f887110d6 0x2d542c288f48c33 0x1fec43b894b15c2 0x186443985a70b3e) (w 0x14fc438852310d6 0x186640a882f10f2 0x21da309c61310e5 0x21a414d85a10f46)))) (q (q (q (w 0xe7c52482e30722 0x145c56b807d03a2 0x21c442a86f50a32 0x148429184110846) (w 0x21bc43986130aba 0x278c3218987105e 0x21ac59e83690c92 0x1bd469b8a508c27)) (q (w 0x11ac208842310aa 0x169c2cf87fb10ee 0x21e44d1886b0c26 0x184e40a86190fbe) (w 0xbfc18b8c930e31 0xa8615085488c33 0xaac29d81e90f21 0x16b451a857d10e2))) (q (q (w 0x21dc15085510aae 0x20bc2d485a310d2 0x10f2315c87910d6 0x195e5708ac30b1a) (w 0xa8443485a110ee 0x1f0431587fb10d6 0x236602d8a488543 0x16840e8886904c6)) (q (w 0x104443b853b10aa 0x16b451a8ae110e2 0x18ac3fd82a10aa2 0x30cc1b3864913c6) (w 0x21e443587c1105e 0x35f443848f39192 0x97c0e181d103ae 0x1f042a58223046e))))) (q (q (q (q (w 0x2e7c0e282b0846f 0x15742be88710a42 0x8dc2a885ad146a 0x1f043fd85a310ee) (w 0x1bd24a5c7df10f2 0x356c2118ad715e2 0x1484208859b10aa 0x35f428c8219043e)) (q (w 0x7440eb805b10e2 0x88c119825f04c2 0x232443c886b0a96 0x14640f5897a942f) (w 0x21c4522c521173e 0x285c2a88a350aba 0x192447889e31296 0x1f7c4d183630c8e))) (q (q (w 0x232443c881511e6 0x1d82479c6130f82 0x1c6405e80db02a6 0x17d417f831705f6) (w 0x97c35e81d10c9a 0x21e419583290c56 0x21ac61988c9119e 0x193430c8b548c57)) (q (w 0x21e443582a10d7a 0x14ec0f9897a8543 0x21e44178a3510e2 0xc5c62387188a77) (w 0x1af43268b5505fe 0xa842a885570a76 0x1f04437862b0ff6 0xe42150c87910d6)))) (q (q (q (w 0x10e4438853b96f6 0x259c2bd81d103ae 0x15542d6886910ee 0x8dc2d485a3064e) (w 0x1f04417886f0ff6 0xc44bd423790f2 0x148443885170a32 0x285c2a885d5096a)) (q (w 0x19445aa864711e2 0xa843ef89a3046e 0x2054464898711e6 0x21e443586130f82) (w 0xf7c2d48868846f 0x1c6467e87fb1796 0x104417f831710aa 0x21ac4378c3306d2))) (q (q (w 0x17d2150c64310f2 0x190c15089a31866 0x184c3e08815046e 0x2a8a11bc87310d6) (w 0x54c0e882a1817a 0x42c111876104be 0x16c419f833d1312 0x2b8456182af0872)) (q (w 0x16943fd887710d2 0x232446785a70b3e 0x12d643587c11866 0x15ec56f84390721) (w 0x165c208858510aa 0x16c28c8b7b0a42 0x14f412f826103a2 0x167c43b882f10de)))))) (q (q (q (q (q (w 0x175230cc5a510d2 0x21e43e08619148a 0x1fec5aa864711e2 0x143a2eac86b0b4e) (w 0x1866438852303ae 0x12d43ef89a30baa 0x205411f88c91196 0x8dc43c86130f82)) (q (w 0x169c29587fa896b 0x190c4358c330bea 0x17562d387fa8a57 0x1f0411b84b50a55) (w 0x6ca11bc8150c26 0x215225ac6050106 0xe4c295c4111562 0x21dc2778871160a))) (q (q (w 0x8fc2d485a310d2 0x7bc25a8cb48c27 0x37345ca44b590d6 0x256c287835703a2) (w 0x12d443884f30a46 0x21e430987fb046a 0x21cc465823f10d6 0x239c37a44b58f82)) (q (w 0x21a4208842310aa 0x184a315c5a90c27 0x184e43588770b42 0x105c437c41117b9) (w 0x166c00e844b092e 0x148c582850f0b2e 0x23c430984ef10e2 0x268c59e83690c8e)))) (q (q (q (w 0x1f0425a886b10f2 0x8dc40a823f10da 0x6ca00ec8731196 0x215437a8a4900ee) (w 0x186225ac4110846 0x12d4434461389de 0x21ac43988770b42 0x16a42958868896b)) (q (w 0x6ca295c39310d6 0xbfc3e68d5b01be 0x14ac3fd8aa3172a 0x148c582850f03a2) (w 0x30cc25a84ef10e2 0x21ac43988cb047e 0x184c25a452b90f2 0x7443c852b0fbe))) (q (q (w 0x232c11b8815047e 0x36cc0d9401d90e6 0x279a11fc36905fe 0x1bd40d984b580ee) (w 0x21ac208842310aa 0x8dc00e85390d9e 0x8fe11f89a2803b 0x154a295c81506d2)) (q (w 0xc5452f83670696 0x105c55089a30626 0x13bc43885230aba 0x1e3c43685a310ee) (w 0x1ad43218237102a 0x21e4435801d0d96 0x350c0d9461390e6 0x268c18b84f30e32))))) (w 0x19445aa852b05fe 0x21ac43c86130ff6 0x743218237102a 0x2eac5d50a57))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(5,1026919682631073927),(7,9664774160),(13,846849518089030855946956030024),(14,1860104301432193072),(27,12215115830),(35,7822338328240803946633),(39,843872),(67,7637843854910693818512),(173,931000429492393648415188647990),(209,1097763),(214,13020487814),(215,13020520582),(216,102266998014131),(217,1859718),(221,14905419600110310195234),(222,13020504198),(223,13020536966),(224,13020602502),(231,107214464712872),(234,2089335797133173826439968242941962),(237,10846928735012546469894),(238,10847144907794660253702),(239,10847144912192706764806),(250,8523413684433464967302),(251,1035927981531660455),(252,1035923583082487942),(253,1035927981128999046),(261,128657491673142),(267,6420241644757493858444),(277,2170465435547780508135207559380998),(278,10994736881380184383498),(280,129207784300717),(283,1017931171113910320),(284,128654538801323),(285,128655344107691),(286,128655344124075),(287,53174049019019784538446957931605131296),(292,25942769225122153478127861994331950864809295323162),(318,13577348635934796931113),(321,95667175694383),(330,11879694480),(331,986402131606552718),(334,1040455770481934478),(336,1094477526070509591),(338,11289920813158069854226),(339,11289920815357093109778),(344,102266796671155),(345,133053122248883),(346,133053390684339),(352,4464548965583463874585),(353,62476170255734852596722090179832643650),(358,1400676665629884454),(360,1094498968963571893),(364,134702725243050),(399,12416630936),(400,11806208971939372072977),(446,14794739153262386675778),(460,12027664488512367419398),(461,12027736546106405347334),(472,963883583378350214),(473,1035941177416278150),(474,8486488679886425268418),(491,12175328519691929477130),(496,119860593524939),(497,128656686547147),(498,128657491853515),(507,8154384215269987958920),(511,13893132430),(512,113813011087375),(528,122407908650548009623896081),(530,247617025176151133020431597584),(537,12470512453668838203410),(542,119861130461395),(543,133055269994707),(544,133055538430163),(545,133055538446547),(556,1103500670391722134),(565,133605830910133),(586,1058472916629209118),(592,14564376728),(593,819754099772031030),(602,127007485730951),(617,8412710713539151020189),(628,123617129618052973334986786),(629,1040449173412175958),(630,194621209395299),(632,68613440138143526198296711),(633,16242229475),(634,16242262243),(636,1876102),(638,73450914497709894297575559),(661,963832449778499632),(662,13282160193960348811304),(663,2434149150677748454006948261855266),(664,13282196226605859799080),(665,128108541436054),(666,15638249640),(667,15638003880),(669,69823878815972524104892582),(671,1040455771757142191),(681,269902968788123804504984715298),(684,130307833036972),(691,1445681871819456526),(692,93696068076206599713513494),(709,1675403390463148084),(713,134706416484532),(718,134706483552362),(725,1837531327244222522),(736,14351864145614343323654),(737,1860017436120989718),(738,14499438098204019736582),(739,14647012050793696149510),(740,14315123789751604543522),(741,2312442300355490579888528234397714),(742,14942159955973048975366),(743,15089733908562725388294),(744,15089887040847405711394),(745,3449143),(746,963872582422675504),(747,3514655),(748,87971601793159),(749,113810661818503),(750,123615100291544634567647238),(752,3318037),(753,3350805),(756,3449113),(757,3514649),(758,3547417),(760,3350811),(761,3416349),(762,11806425149669892284448),(766,11806425149670160719904),(767,106691061284777037918363670),(768,14499591230488700059682),(769,14794739135668052885538),(770,1058448728514674830),(771,14499591248083033849922),(772,3187043),(773,1860035030454681622),(774,3186983),(778,3186987),(781,750248187656341085507639566350),(783,3481903),(785,3547439),(786,3186995),(789,71032287897015075409150011),(790,2892087),(791,2548015),(794,3547447),(795,2629947),(796,1062978719374221482),(797,11806208974138932191257),(798,13872496542762075086873),(799,11695686131284848214050),(800,1097795),(806,3547457),(807,3187015),(808,7896048690010092216353),(809,8539496118570289373311757392994342),(810,14647165200672710262850),(811,8966135553199758074039),(812,14942313105852063088706),(813,15052993570294320398402),(814,3318087),(816,1097829),(819,3383631),(820,3481935),(821,129207784399021),(824,17115838912022541379696567684838801414),(825,3187027),(828,26599578134303431016497166),(829,3449175),(831,3514711),(833,3383643),(834,3416411),(837,10604298270),(840,3514721),(841,15436136550),(843,16241442930),(844,1097840),(845,10470080540),(848,3023207),(849,3449191),(850,68915671629080378624622727),(855,13318999609771288756258),(856,968380583989420183),(857,1097848),(859,927794302950825999),(860,23878056036510077672480790),(861,12483346490),(863,3383667),(868,15704572010),(870,1896081971361808440),(871,15705358563),(874,16443400371),(875,4316799350066922192914),(876,3579060201952221806617),(877,122408203798455938494070850),(878,100616656593031),(882,19647110815760756311769105),(883,1425454),(888,1026919683100868776),(900,10201645080),(901,68916704736828746720600217),(917,11806208973589243494429),(936,963870386017198223),(937,837753099548024890),(954,14564376781),(956,12214911030),(958,14630830170),(960,1097792),(962,8043627195683594027164),(963,1053945129088696474),(964,11326598117525976858630),(966,13825523790),(968,963869287847886934),(970,707150362641645626),(972,1097824),(974,4464634531228745654297),(975,86441553801710807428620317),(977,133605831123122),(979,23879015370781403396653070),(981,846779546229530781),(983,3055923),(985,8296213655892576140887563882962958),(986,117269494144196338226946082),(987,886463599420017561080559157320),(988,133604757094517),(991,873801694353506438),(993,8966104026902922125513),(994,101716705263788),(995,16926990841650492131713038),(996,824246703410585742),(997,113812943519879),(998,299615645461891771489036132384),(1001,15638143153),(1054,127006613627047),(1057,124806851977367),(1079,2292159902540120177940609723064326),(1100,1035926881885814886),(1119,1094495120471548102),(1120,113257751650401),(1121,13825409137),(1122,1687672),(1123,29319845722898681519357974),(1124,3383599),(1125,3383655),(1126,1099011913835569335),(1127,3383583),(1128,2629919),(1129,1445673074652561430),(1130,579425459663930110100766834822),(1131,1364647868610920486),(1132,129207314800655),(1133,1040450275608043655),(1134,126451421356128),(1135,126454038577241),(1136,2629935),(1137,10201464921),(1138,3088671),(1139,1058466322848276625),(1140,1950094376537817120),(1141,2941215),(1142,1292568830941724704),(1143,103366643826715),(1144,3449209),(1146,1445722008624889912),(1147,36574286196933771651383344),(1148,113812742267015),(1149,14631256184),(1150,119859250970654),(1151,279794095952431733781381193750),(1152,837722313356206107),(1153,963870386016690230),(1154,981870488190722141),(1155,103366643761179),(1156,13893189647),(1157,123314603015266128867426370),(1158,8412692696941886718105),(1159,1697910392007360544),(1160,13872496542763753201752),(1161,36573843430029008950460454),(1162,36574286196931022469922886),(1163,126453501706337),(1164,83571877027927),(1165,133606032556210),(1166,2028448957264014187371642338213922),(1167,14631256176),(1168,126458468450406),(1169,36574286084320138245832736),(1170,3481959),(1171,2482463),(1172,15839617219),(1173,13872496541112807653425),(1174,1058466873409683663),(1175,702623118883528763),(1176,100617260548153),(1177,127008023109834),(1178,1040456873416392902),(1179,1094495670428688586),(1180,1053921485226066017),(1181,14631256171),(1182,129206509478030),(1183,36574175493949131160223792),(1184,13892698183),(1185,3547423),(1186,113812742217863),(1187,11142297321521979711530),(1188,13892116495),(1190,12416557208),(1191,1040440377856114857),(1192,14630912090),(1193,708158528884607353648211812366),(1194,34156139369243293977493518),(1195,113812742398087),(1196,14630518843),(1197,1094478076094898346),(1198,10604380193),(1199,1044962120431952007),(1200,13020586118),(1201,8043712770668483002454),(1202,968374535870169230),(1203,11437526296992653131814),(1204,1364608281359892494),(1205,10551974489564368805902),(1206,134706416500947),(1207,7490080713748104462364),(1208,8966176092744169619654),(1209,1044962122311065775),(1210,1445673074652528654),(1211,19647258394216945615552526),(1212,932341340871843994),(1213,14362394710),(1214,55314591967526261657600136),(1215,2892097),(1216,120410416455834),(1217,1445681871819423758),(1218,14765744323),(1219,3383607),(1221,36574286084320138514333728),(1222,2629943),(1223,19647073926779507122053142),(1224,2810167),(1225,1292563883072208918),(1226,2810143),(1227,26599578080260235488083990),(1228,3383639),(1229,3088727),(1230,2547999),(1231,1292563332980850710),(1232,1891538234929102862),(1234,1040432131183337622),(1235,1026942225773822146),(1236,117659958714422),(1237,12214599737),(1238,14315123807345938333762),(1239,16309330098),(1240,29319845722916825407553568),(1241,986391133402873998),(1242,118209782136966),(1243,842260551895662682),(1244,1058448728581857446),(1245,14430003350),(1246,1062978718233223343),(1247,932341340804694166),(1248,1094504467595583658),(1249,19647258394225192422604814),(1250,127008023109774),(1251,118211393167502),(1252,1441249191900184608),(1253,2941271),(1254,26599578080260235488075790),(1255,15705260218),(1256,1044962120432017583),(1257,1040432130981970062),(1258,15503745190),(1259,13208413754460270542886),(1260,19647110820264355939139598),(1261,14161338519),(1262,116560246309013),(1263,16309330130),(1264,14508844000472858901004302),(1265,3481969),(1266,1044962121035997319),(1267,127007485706375),(1268,3427974836415235819003942357270562),(1269,118211392684167),(1270,113812742463623),(1271,118211392954503),(1272,716158662750707862),(1273,968361341596418201),(1274,12416630957),(1275,64987400553562886739443847),(1276,981863891188064346),(1277,1695939),(1278,8486484158686758821927),(1279,103366643761203),(1280,103366642786347),(1281,968387732895285383),(1282,7969898772231695442056),(1283,1544801199621603384),(1284,133055538471123),(1285,113809588076679),(1286,102816753819802),(1287,792729753027199111),(1288,1400645325454360590),(1289,2028448957264014187361744988487686),(1290,2028404384168011861222355525255174),(1292,13872496542212319518776),(1293,6862832853051513225232),(1294,6899798441129872670736),(1295,13872496542762679066649),(1296,1400686012351053880),(1297,55616823422433217888854151),(1298,128649974456375),(1299,19647258394225192691040270),(1300,36573843362457421347078166),(1301,1053944579131490446),(1302,113811198918791),(1303,96720965453179301778620448),(1304,124526259304315772796862496),(1305,83567246254135),(1307,1040456873416532166),(1308,990912328639144095),(1309,542280306276273031219602743439),(1310,1062978719844098255),(1311,13208332681418425950255),(1312,932333094467453063),(1313,134706416525492),(1315,1058466322848465038),(1316,129207314800782),(1317,11806461178466844147744),(1318,13825605729),(1319,13872496541113814548536),(1321,1058448728581857422),(1322,10604380190),(1323,711635265403674654),(1324,8412701701392228221122),(1325,118211393175753),(1326,1445722007819452472),(1328,19647258430258388293386262),(1329,842269349196808334),(1330,96218677321870),(1331,788222854663643278),(1332,14698438810),(1333,1693488158186602552),(1334,113810124955694),(1335,1058466323049865370),(1336,1693481561116835896),(1337,95667175825457),(1338,11806461196059701379097),(1339,35188197744665),(1340,972895730905194646),(1341,1094495120404332698),(1342,69519986937908557633470598),(1343,1040449725315760270),(1344,118211594215559),(1345,8412710711340798935190),(1346,113813010899103),(1347,113813010833543),(1348,87420771614784),(1349,972895728220422279),(1350,118211594494102),(1351,968389382498336903),(1352,968389382498336832),(1354,68916926151810173283926151),(1355,13872496542762007986201),(1356,31435871654542306642878486),(1357,1693488158186733624),(1358,113812541137055),(1359,8486326530506415587462),(1361,1094477526070509718),(1362,100617259786279),(1363,1094477526070542490),(1364,1094495120471548054),(1365,129207314784410),(1366,8412683683694915035271),(1367,1094498968963555482),(1368,129207314800838),(1369,12986944727638752886809),(1370,1400655221998616608),(1371,19647110851799450076315670),(1372,932345188155777078),(1373,118211660873787),(1374,26599578134303431016529942),(1375,120410617782426),(1376,10551929440923711389721),(1377,1094498968359362743),(1378,8634067138824709456076),(1379,16926990841650492131688462),(1380,134156727500883),(1381,986391685037965471),(1382,71032767710572707816292511),(1383,68916704768358342830153928),(1384,1040449725517127830),(1385,1094490172064940138),(1386,129207784661197),(1387,129207784562893),(1388,716156463458951310),(1389,968387730009694353),(1390,968361341394993287),(1392,1099011914909311159),(1393,11437373169657520209951),(1394,1292563883072307222),(1395,118761685926023),(1396,26599578080272879938953242),(1397,1042470036902331519248535846944),(1398,972895730904776839),(1399,119859251167286),(1401,133605831123154),(1402,100062068334646),(1403,122407908650555156986396738),(1404,13893189767),(1405,69521204589670402503540930),(1406,117657945710681),(1407,8486331036855090659496),(1408,10551929453568162258970),(1409,289712427268365160154757873716),(1410,13208413754460270772294),(1411,824256049930616982),(1412,29319845722928921511723030),(1413,1044962122311065769),(1414,70126220951341723301773506),(1415,1040455772629491847),(1416,127008761307271),(1417,7933054830278254051511),(1418,1058466873409683661),(1419,601710194387062244390360170690),(1420,36573843362462369485094944),(1421,113812742332551),(1422,1040450275608510671),(1423,113261912268854),(1424,36574286084320138514137113),(1425,10551893412126692425745),(1426,96718234826095207838384153),(1427,120960977158227),(1428,26599578134303431016529945),(1429,1040449725516734599),(1430,129207783759947),(1431,118761685827607),(1432,12618009843415447429145),(1433,106664440488106),(1434,2271889873848535090615370251567138),(1435,720663361621205127),(1436,927841586380546102),(1437,8670902062582504743057),(1439,932345738918355079),(1440,87971601694743),(1441,708168201471936029885886365727),(1442,120960976576587),(1443,10552235715936553009183),(1444,7158183480144327598234),(1445,118211594018951),(1446,127558852821031),(1448,931039717331005828323848421448),(1449,1026942224498704541),(1450,792346309573511938610876055600),(1451,12214460470),(1452,824258249557745814),(1453,1441249191900151840),(1454,133605830877365),(1455,133605831139541),(1456,972895730301067417),(1457,133605830860978),(1458,846853145309220565352855535686),(1459,130307833053387),(1460,247616118703174372530829410332),(1461,1040449725516685447),(1462,7564079388915934544008),(1463,1445708812874612768),(1464,8670992143371077992590),(1466,113643491673817066601381971),(1467,134706416484531),(1469,127008761258150),(1470,113647550331341190040584248),(1471,8966113030801762697370),(1472,986391685037965469),(1473,1040450275608019079),(1474,133053592027315),(1475,1089973926376063130),(1476,11437508310082001494038),(1477,127253167437028794598883412),(1478,123616354638624696635285538),(1479,1540347076943732806),(1480,8634067138824441004186),(1481,599233709292125307270466224332),(1482,1094477526137757862),(1483,289712427268365146958739079202),(1484,1040450275608092807),(1485,972895730300870791),(1486,972895730502123655),(1487,8560329705972183711912),(1488,1089973376687325334),(1489,1040450275608289415),(1490,8929215044004330766538),(1491,14462706746241732370438),(1492,61661710828964941218824328),(1493,8929070911221921120426),(1494,127008761233513),(1495,65288783422205408773849233),(1496,8966176069101918019757),(1497,10551785325185745502233),(1498,118211594469399),(1499,1094478076094898330),(1500,10201276503),(1501,7158183480144327598237),(1502,13097638680886774136866),(1503,963857741700538454),(1504,932332544577454225),(1505,1044962122311327951),(1506,1058466323519676623),(1507,8929215044004330725581),(1508,71032804572534009650282690),(1509,1058470170803519662),(1510,118761685901447),(1511,113809185431598),(1512,569517707961641409315949715604),(1513,127007486197961),(1514,1058472920723677391),(1515,1062970472500002995),(1516,819690870134980633),(1517,1058448728716075162),(1519,995415378108162204),(1520,123616834470152191827386402),(1521,10551929453568162258958),(1522,1094503917571096746),(1523,122407096840658888262115334),(1524,13893156879),(1525,1026942225639629000),(1526,122105197422654854925770786),(1527,1058459725644292241),(1528,986403780672577695),(1529,102816485294234),(1530,120409073991837),(1531,1040428282691272873),(1532,133605831155925),(1533,792729752825897095),(1534,1058449279075868826),(1535,1094503917571219669),(1536,8486322025257252274310),(1537,896312544523829383),(1538,1044962122311000233),(1539,113812742463647),(1540,1585388571379564576),(1541,8670987648019868508330),(1542,8670987648019868377263),(1543,10551947455322220896270),(1544,69823878784447326914666650),(1545,1819518578539003956),(1546,222109201236019),(1547,5829873742162616893457),(1548,968387732895309959),(1549,118211392708743),(1550,8412701701392093954202),(1551,8412701705241055789210),(1552,133605495554226),(1553,972895730301157543),(1554,571996609764109550677930729494),(1556,986404330764026011),(1557,8929206034605851328662),(1558,1094498968359354550),(1559,8486470663288824971407),(1560,8486470663288824971398),(1562,1687696),(1563,1094498968963571890),(1564,16616688737389691836617105506075492358),(1565,8966135553749580988598),(1566,1040432681274695830),(1567,106664373108870),(1568,968387731083485319),(1569,981902926938300506),(1570,8043465016613079097377),(1572,968391031765778567),(1573,127007485845639),(1574,1058456975590146147),(1575,1040455773166624934),(1576,69823878766432928203858114),(1577,69823804979453883109982342),(1578,1058470171944542378),(1579,8338914723445974548586),(1580,11031603344631304355874),(1581,279794095952418218034696757270),(1582,1950085030084952102),(1583,125908511481958),(1584,977399330801049742),(1585,1445681871819456550),(1586,1044962121573064870),(1587,128107534688406),(1588,1445686270402904102),(1589,8080642289818387308694),(1590,127008760782983),(1591,1040450275608436886),(1592,57124143269719434202447886),(1593,120410080534685),(1594,1040455769877831815),(1595,873799495061913759),(1596,133055739773139),(1597,1035927976296177703),(1598,73450656243286815922471066),(1599,981872140210069594),(1600,74051170959814380025741344),(1601,56524034363536096271450254),(1602,129207784546474),(1603,113257281757248),(1604,13825351744),(1605,79172354187343),(1606,9664593999),(1607,927828394320977935),(1608,7583948864),(1610,6510207040),(1611,12617969311018801094687),(1612,1687616),(1613,113809185431582),(1614,86869002543134),(1615,113260301787166),(1616,125907906732129),(1617,13825916982),(1618,126450683093071),(1619,7600896314770914394139),(1620,837756402579406875),(1621,160949132097932079029763121166),(1622,13825720350),(1623,26296202859679909463449614),(1624,113260301656094),(1625,100953792367898544210264078),(1626,963883577539043414),(1627,927803650880184367),(1628,111228775972070390909116463),(1629,927828388952268815),(1630,1089970077414260850),(1631,837768498281513018),(1632,986391134678106271),(1633,788217906391621767),(1634,8993382479),(1635,10603847710),(1636,927843785403801658),(1637,87421443252359),(1638,98967590600768),(1639,6899893027719043416128),(1640,9664602176),(1641,824256600088977543),(1642,96217938911296),(1643,532370741000900062143799582873),(1644,36574286124867380446691360),(1645,8486434611399444652175),(1646,12416606375),(1647,69823103782471361639809159),(1648,8523413693231168536710),(1649,1094503917571063974),(1650,1035945567341568064),(1651,1094503917638443174),(1652,9664471104),(1653,102816753819818),(1654,101716571013289),(1655,968374537145409671),(1656,127008760971335),(1657,1896150141418274872),(1658,8929066404873380405418),(1659,121510666354899),(1660,837765749569536142),(1661,8053710865),(1663,788217356300238983),(1664,833262149740863630),(1665,702640714291093532),(1666,85771571437596),(1667,927827292729384988),(1668,119853277724751),(1669,119860592648282),(1670,981868288160776281),(1671,747805852612901954708832616486),(1672,837755298839748666),(1673,96217938911248),(1674,13825220672),(1675,6494015114102747308174),(1676,1053962723422486682),(1677,968370137823658119),(1678,8080642281020750913695),(1679,128649974636561),(1680,8707921672962785788108),(1681,968374535870095503),(1682,986391685037899935),(1683,8929070911221921120410),(1684,8929070911222122463386),(1685,1089950282312196193),(1686,133050571571297),(1687,7600878270131204579382),(1688,102816485359786),(1690,1058470170803527855),(1692,828762947891437703),(1693,121510397894811),(1694,7969961829223346978968),(1695,792729753027223687),(1696,788223404620783751),(1697,1040432681274515591),(1698,96768768532615),(1699,130307833036971),(1700,13577348635934797389872),(1701,111225640025577860217970735),(1702,133055537987614),(1703,1950155949793017888),(1704,990912328639144093),(1705,15638143161),(1706,1094503917571219657),(1707,15638044840),(1708,8523413676186255278230),(1709,14362542169),(1710,1040449724778528798),(1711,7896134288640320413774),(1712,100615381368918),(1713,1089954680358510679),(1714,86867928801310),(1715,128104850071694),(1716,702614872478982169),(1717,788221754682163278),(1718,65288783476248604570755208),(1719,7600878243190485016591),(1720,977391082450165909),(1721,8929061901823173116039),(1722,120406858768467),(1723,927827294809759772),(1724,8671001163217602461900),(1725,101167351849095),(1726,127008760987814),(1727,79172891189327),(1728,126451421331535),(1729,126457662546022),(1730,824246703410593945),(1731,8707921672960638042284),(1732,873799495061987487),(1734,113811198763143),(1735,1089997561312190569),(1736,1053968764226060393),(1737,98967590600824),(1738,129207314800775),(1739,968375087236792473),(1740,124806650757288),(1741,8412557571359201657000),(1742,13872496542763753201720),(1743,1058452577610760367),(1744,1099011914909573335),(1745,1094495120471548039),(1746,123615100178952994481725446),(1747,990912328102273181),(1748,8929246549407895470222),(1749,788223404419457159),(1752,896317493198766215),(1753,1094477526137757831),(1754,68915671629080378624761991),(1755,123314603015258981706301506),(1756,1044962121572728967),(1757,8634121186418619629703),(1758,12618036865013211848726),(1760,1040432681274720431),(1761,69823878640316744065187990),(1762,69823804974949733793865862),(1763,968375087236694151),(1764,7600770183740147687454),(1765,4464580488031405129753),(1766,8375664084311025746090),(1768,102816485359770),(1769,968361341260849176),(1770,824246153184993304),(1771,19647258430254539801411598),(1772,1053941280395296874),(1773,8412589094906856038568),(1774,927840490828922958),(1775,8486430115490425069607),(1776,1616818657659502606),(1777,12987597757831394820128),(1778,15704998003),(1779,963870386016215063),(1780,118761685925911),(1781,98967590600800),(1782,8486186877128538316823),(1783,69518842685763405895426071),(1784,1035927977906790439),(1785,8966144560948835467414),(1786,8966167083895043580058),(1787,12322780866295170981919),(1788,100949106358957323512569887),(1789,11437373169657520111647),(1790,3367548648892260790728930442054176270729756678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1754328823f16a9 0x74321881510d6 0x8dc295853909ea 0x9bc03e8cb4803b) (w 0x59a11bc7fb046a 0x1d44bd423f80f2 0x18ac435452b84e2 0x205414087c110e6)) (q (w 0x168c43b45d5803a 0x21ac2ea82368c27 0x1bd414087c104ea 0x21cc40a801d051a) (w 0x25ea2eac5a7046f 0x21dc23587911a7e 0x1fec599822f0b3e 0x1f0413a882f0baa))) (q (q (w 0x7414686f50502 0x242a2eac237102a 0x13ac295461997c2 0x1f0413a85d50d9e) (w 0x7414686f50502 0x7611b8539102a 0xe4211bcc6d19c1 0x20c51544eb8f96)) (q (w 0x20c0f682708a57 0x7600e88748bab 0x1532315c1190b81 0x214524465187b6) (w 0x160c3d1843c8deb 0x1e3e02d82708e33 0x54a3e0c0cf0b81 0x21ca3efc8cf065e)))) (q (q (q (w 0xf7c5e5482f8b4e 0x144c1dd853090db 0x45431545318a1e 0x1f0606487c08c57) (w 0x173243cc6c30b15 0x14ea479c06900c6 0x1d8229dc4ef0b1a 0x249c130490b9bce)) (q (w 0x26262778ce09297 0x268e12682590a99 0x30f417a8d4512c1 0x8745854a1783de) (w 0x29162778b5c946b 0x162a29dc5550a75 0x29462cb859b0896 0x1cba52fc0bd05f5))) (q (q (w 0x1e241534a938616 0x292e13f8a4a8f13 0x171e2e385ef023d 0x17be0ab892704c9) (w 0x19da493c08304e1 0x2ac219811f0be2 0xdb41b88472823f 0x19de13886e68be3)) (q (w 0x9d402d81d104ba 0x6a405487889543 0x106620c865a8f13 0xc1c56fc28906d1) (w 0x34c5728b0095e3 0xd4e31f835295cb 0x22e231fc4a91579 0x10444594b0b8822))))) (q (q (q (q (w 0x2d3e1cb8a3e967b 0x9ca5aac2351b55 0x44c4634b738106 0x2de60348be6918f) (w 0x2f7618480c714c1 0x2f9e117828f04dd 0x1c32613cd6f0ea9 0x1c425ecca3317b2)) (q (w 0x171a53bca3314ee 0x31c3834c338f26 0x55a623c4671bce 0x32d60628c9380de) (w 0x338614881e104e1 0x194267ec1cf1bb5 0x169445a46518aaa 0xddc5e44d338b42))) (q (q (w 0x168434b4bc98a92 0xc4c1a881ba9a6f 0xa042fa8367062a 0x362e15e87889adf) (w 0x2292463c4c7118d 0x169444849df93be 0x36b630d82649b57 0x36be430859f10c9)) (q (w 0x16944304dbf8822 0x1845134dcf90ae 0xc2c3744ddb84fe 0x104445d4dff8e06) (w 0x2d9e2a28b669c03 0xbd2701c59f1171 0x167c44e4e05835a 0x1d2408988849c0f)))) (q (q (q (w 0x1bc467e83449c13 0x90c10083529c17 0x132c32d4e0d857e 0x18bc4b34e0f899a) (w 0x173c707462f84ca 0x14466f085109c23 0x16526f0c0ad0dad 0xbea709c4ff09f6)) (q (w 0xda40e88e1585fe 0x34c3f04e1784c6 0xdd428b4e1990d2 0x26346fd4e1b86f6) (w 0x18fe255863e9c3b 0xda270fc3510b91 0x262710c1811c3a 0x18fc2724e238432))) (q (q (w 0x14c04945ff8bfe 0x220c2cf88868c7f 0x7cc66f48839a66 0x337e01c80df00ee) (w 0x3172699c0530291 0x4743ea4c5d8502 0x34ce1ae8d329c4b 0x51a713c0b701fd)) (q (w 0x3812714c0b706b6 0xd5c5d84e0592c2 0x2ebe18d8bae9763 0x365a06bc5e501ad) (w 0x30222f2c3190556 0xaec3c44c098d22 0x284650882e89c57 0x1b82716c59f0ee1)))))) (q (q (q (q (q (w 0x2022717c18b0326 0x7cc0d94e318822 0x28044b34e338d9e 0xc2c245859a9403) (w 0x22cc2d288849c6b 0x38e61cb85129c6f 0x58e06c807302c5 0x2a4c3a64e3b8d32)) (q (w 0x38f618588889527 0x38fe3ee830b10cd 0x128e251830b1b25 0x1fe2720c4110e91) (w 0xd6c65f4e319c62 0x2c34c435b86ba 0x39160c587389c87 0x1ea444f88491239))) (q (q (w 0x391e2088864923b 0x41a724c4110f19 0x8440834e4b863a 0xe442aa8bc89c9b) (w 0x10b62168a129793 0x19c6237867108e1 0x208a727c1750e65 0x168c3f94e519922)) (q (w 0x39561268cfc9ca7 0x395e65f85a71bb1 0x379440585a71169 0x21dc2cf88729cb3) (w 0x1fe42d388609cb7 0x22cc6ce88b69cbb 0x36744064e5f9156 0x22da730c8051012)))) (q (q (q (w 0x1d5a731c80d0b4e 0x1b82732c76d0b4e 0x22220bfc17502fe 0x2202733c8b70b4a) (w 0x39ae4558e698b4a 0x1faa736c6f10e31 0x22ca737c7d50b4e 0x1b8a114c8090452)) (q (w 0x1d5a0bfc17f182e 0x1dc2371c7f900de 0x5c439f4c178b46 0x39c61bb81bc82e3) (w 0x39ce2d085a91015 0x39d60c0817b0e21 0x39cc3fe85a3110d 0x6040c887069cef))) (q (q (w 0x1c6c2d4870e9cf3 0x1c6c2d087249cf7 0x31424685fe9cfb 0x39b66cc8e6c8bff) (w 0x390a73fc00b0ef9 0xe5c4564e439142 0x1c5c24c88669d03 0x3a1647184111d07)) (q (w 0x39fa716ce2d0ed9 0x12644064e7f90fe 0x3a142724e878e1e 0x215c03086f69d0b) (w 0x1c8c0c287489d13 0x3a3609083409d17 0xf7c25e8af90f29 0x3a464a084709d1f))))) (q (q (q (q (w 0x2022749c5a31c61 0x273274ac8b30b4e 0x9c5514e97872e 0x3a6e0f989e71d33) (w 0x22aa74bc06f1d2d 0x121274ec8050b4e 0x28dc2414e9f8a2a 0xea462f85791d43)) (q (w 0x1292751c50915a2 0x3ac0d94ea58716 0xea462f8ea09d4f 0x28dc4ed8b1c9d43) (w 0x35f428483a918be 0x3a862848ea098bf 0x1fea754c5030a2d 0x2c0d6482f905e))) (q (q (w 0x16a442b4eab839e 0x2022756c4110ff2 0xf1c2524eaf9576 0x1ff2758c47f090a) (w 0x11642c94d119a22 0x24cc00e44599486 0x3ace01881f89487 0xcfa75ac41110bd)) (q (w 0x86428c4eb78f2a 0x167c3644eb983d2 0x3af60d7854e9d77 0x38124b4c96904c1) (w 0x10145264ebf86ee 0x38140f98c769d83 0x3b160728b369d87 0x348e69180e902d1)))) (q (q (q (w 0xa0a763c43b1695 0x3746e9428384b6 0x375606d8dd49ba7 0x311a6fac5031be9) (w 0xd641ad4c4785ba 0xed61c083b486b7 0x14ea297c4fb0a5d 0x20c4619453b8a0e)) (q (w 0x1b960be86e49867 0x15ea161ce130585 0x5d44634ec989de 0x3b2e211800e918f) (w 0x2e42766c0e5035d 0x346421f84570716 0x2d2c0158c2a9723 0x1bdc26386e09857))) (q (q (w 0x3b461298cfc9d9f 0x223a126c24d0471 0x37243b54ed3809e 0x3b561c98a469b93) (w 0x3b5e39085a70e1d 0x3b6637585a90ded 0x21ea76dc3790af5 0x1d4c3fd4edd8b42)) (q (w 0x1bdc0bb871a8ea7 0x5bc3a441778ec6 0x17c44164edf8ede 0x21cc24887208be3) (w 0x26e60f089b89dc3 0x1ffa771c1ef1af9 0x1c7a3fdc7fb0916 0x285a772c8710922))))))) (q (q (q (q (q (q (w 0x1d92773c1ef13aa 0x5c60bf86f902e2 0x2c4a0bfcedf0e45 0x1bf2589c3750706) (w 0xe4c5974edf882a 0x106e20d8420965f 0x313c750821318bd 0x39243cc42139786)) (q (w 0x122c6f544218d32 0x1d5a5e1c7911b26 0x168c65e4c17982e 0x168c44a4c5f997e) (w 0x16c5234cbf8ffe 0x3ba62d188089d43 0x22ec43a848b1125 0x22f42d1880c9dd7))) (q (q (w 0x122c30987fa9ddb 0x1ffa309ccbf1dda 0x10444484eed9992 0x3bb677685a710c2) (w 0x3b82777c7fb1019 0x1d4e3a98e630b4e 0x1ffc778c5a71121 0x3bd61c98b049de7)) (q (w 0x3ba77bc5a70ffd 0x8bc67e4ef99a8a 0xdfc1bc8b129df7 0x3bf618b87cc9627) (w 0x1a4c3c086990e12 0x1e0418b87089dff 0x39d473c87589e03 0x63e0c786ec9e07)))) (q (q (q (w 0x335666a81931a25 0x344e3c081910e11 0x3c163f981910e1d 0x29f61578a7d1545) (w 0x5a246ac8d50809 0x3c1e0b680db19aa 0x2b62784c0e31ac1 0x2a7461f4f0b80f2)) (q (w 0x344e7838d129e1b 0x205a783c5a1102d 0x3c1c4124f0f8b4a 0x3c461ac87be9e0f) (w 0xe42789ceff0dcd 0x1c2278ac39d1302 0x2eea789cf130932 0x1c1438a8f1786b2))) (q (q (w 0x5b40c581911e06 0x31c2789c7811e26 0xd1419f8c718446 0x36140cc8eca9e33) (w 0xabc2d0884e9d97 0xd641a0833f035e 0xd12463c8c70d36 0x3c6e53481af12c2)) (q (w 0x2f434588c70efa 0x1a5c2d0877c918f 0x231e4638a7d1e3b 0x1a4c3e682ff1c09) (w 0x1e0476588c714d2 0x34da463cf130dce 0x3b2e0d9877d0cae 0x34dc4db4f1f81c6))))) (q (q (q (q (w 0x4ac69b87949e43 0x3c8478f8a7d064a 0x196269bcf1f14fa 0x24446b784e5089e) (w 0x107447886430d1a 0x54c2fc88cf082e 0x16c11189549e3f 0x1524201854f0aa2)) (q (w 0x10443c68ebb07be 0x3c7c05e8a7d0d2e 0x1904345869b0a46 0x6cc34986610346) (w 0x42c69b8127024a 0x3c4c3738781118e 0x21942d088568347 0x215e70388a48cc3))) (q (q (w 0x3584463c0e312f5 0x68e0d1848b1e26 0x3614394875d1e21 0x6040c5816d1e26) (w 0x1a2a4aac7810346 0x48434d4d3781b6 0x6044aa868b1c0f 0x68e3c081a30316)) (q (w 0xd9a4aac59f1165 0x68c34c4c6398c6 0x10a42608b088347 0x17d2584c4bf097a) (w 0x16a440b4ebb8c9a 0x63c3884f118fe6 0x1aec2d4877c831f 0x169c1ef8dd89e27)))) (q (q (q (w 0x6f40df81c11612 0x2f446386bb0f1a 0x6b417c4f1f94d2 0x3c0478f8f2192c2) (w 0xbfc2088f1314d2 0x317a780c6e70f9a 0x6fc0e088c71be6 0x3c4c38484f9037a)) (q (w 0x122c24c801d1626 0x1e040d186931e02 0x1a2c69b816498bf 0x5b40c081910e12) (w 0x7262fc78118be 0x34de243848b08fe 0x24b2727ce4f0eb1 0x13643648abd0852))) (q (q (w 0x4a434585a7118e 0x375435d87090f1a 0x211a6eac10b017a 0x3c843c685a710da) (w 0x10446ea86bb0366 0x1a4c3e682ff062e 0x231c3844dd58dce 0x1aec2d18696918f)) (q (w 0x744638d370876 0x3c4c6ea848b0932 0x231e0d18c5f0f02 0x1a2c78981230d35) (w 0x1e04463818b0302 0x68e34c81a318be 0x1c22463c4370afd 0x3c6c7654c5f9e12)))))) (q (q (q (q (q (w 0x15f42d6854a9a6f 0x1b2434b8961035e 0x3c4c2d385a314d2 0xc8a6eac1b30d76) (w 0x38140de81c101ea 0x2c4e2338b1318be 0x209262fcdd51a6e 0x1c9269bc8210b3e)) (q (w 0x1fe26eac7210b3e 0xa8455e4f018b46 0x2b0c1bc8429035a 0xf7c3c642a18366) (w 0x1b2411a84110a9e 0x1a2c15086970b3e 0x25ec765848b024e 0x2582150c1b30216))) (q (q (w 0x16742bd857d06f2 0x168c34b84110f1a 0x2c4c15086bb0b4e 0xa860d18c5f0366) (w 0x393c0c581810e51 0x204c0c0875e92f7 0x393e26c84ba98bf 0x3b2e40f81810ed5)) (q (w 0x3c263c081810d15 0x1a640d182a11a26 0xc5456f41a38d66 0x344e4b0878695bf) (w 0x204a1afc12f06bd 0x167c4554ce599ca 0x261475e4f1b915e 0x10a426084b89e3f)))) (q (q (q (w 0x1b242d386ba9e43 0x64c0c886de9e47 0x1e040c58e068dbf 0x3c960c5869a9c0f) (w 0x38bc39981890dd9 0x1da40c0881c9c5f 0x10b6218842c9e4f 0x291c5e583ad09e5)) (q (w 0x7b4295443187be 0x1dbc77e87068a57 0x9cc10a8efa9e53 0x370c15a4efb84e2) (w 0x354c0e281c305f2 0x2a3a15ac5030a6e 0x3c3217ccc490882 0x16344634c49810a))) (q (q (w 0x354e22d8100918f 0x3c361bc837508f5 0x381417e80db0645 0x7040de81ad12c2) (w 0x17d414089829e57 0x28de7548a369e5b 0x3cac1bf83751269 0x313a27cc1b309f2)) (q (w 0x3aa61d48c230366 0x2be2797c2810ab9 0x311c4854f3187b2 0x311e5e68ea89217) (w 0x2d22799c1d712cd 0x39c59b4f35824e 0x3cde68e8344966f 0x22b279cc0dd1e15))))) (q (q (q (q (w 0x2902799c7ed1e66 0x6f46be4a4181b2 0x6cc6258f3b835a 0x95c02c4f3d9896) (w 0x1f3a12bc0930132 0x290435947cf9e66 0x22fc7868c509e7f 0x2284425839098a3)) (q (w 0xdec1bc8c2c9e83 0x2a7654e8bca9e87 0x3d1628085050a91 0x40408382d50175) (w 0x3d2653b87d69e8f 0x3d2e01580270905 0x3d363b185a50ed9 0x208262fcc5f10b1))) (q (q (w 0x205a7a7c8910302 0x64c37e4f518302 0x32540c08d649ea7 0x3d467a887629acb) (w 0x317a7aacf4f0ed9 0x5cc39e4f579aca 0x5bc3ac4f598ec6 0x1c120b7c7330e22)) (q (w 0x311440b4f5b82f2 0x20840c88720988b 0x3d7e07389609ebb 0x30927b0c4110ffd) (w 0x30c4694c258622 0x14046bc463b8c76 0x3d4e7a988909af3 0x1b7c38e818d0df1)))) (q (q (q (w 0x3d8e0c887988dbf 0x22427b2cf5110f5 0x380444b4b3d967a 0x334666888229ecf) (w 0x21ea7adc1731eb5 0x104444b4d099a12 0x3dae1d28aac9ed3 0x14040e38503173d)) (q (w 0x3d767ae88909edb 0x3dbe3a484110e7d 0x206439f81730ec9 0x264c0a9497b92f6) (w 0xfd45af84de9ee3 0x2f7a7b9cb1709de 0x16a46854bdf870a 0xc4c2e44f7592b2))) (q (q (w 0x2e760758b9c9eef 0x3de640b818b0e79 0x20627bdc28106c5 0x35b20c7c6df031e) (w 0x204a0d8c2b10362 0x169444e46df9c8a 0x24be49788229adb 0x15ea722cbd906d1)) (q (w 0x3df61bd83790b5e 0x3d6c38381830e51 0x2a2c53e416f82de 0x88c4b44a8b9546) (w 0xab411786f09eb7 0x2fea7bfc341067e 0x14c11c4f8183e2 0x7cc0758aa29f07)))))))) (q (q (q (q (q (q (q (w 0x3e1e0d7895a9f0b 0x20224f9c12113e5 0x3e263fc8f619ec2 0x3e2e1d781f10a3d) (w 0x3e364b081af0679 0x2bea7c7c12115b9 0x2cca57dc45708ba 0xfbc4de4f9184ea)) (q (w 0xc2c32943f587ea 0x3e4e0c08dac8ca7 0x233246bc4e711ad 0x6ba22bc45708c6) (w 0x75c3f644639f1e 0x3dd47c44f95915a 0x35b66b6887e9f2f 0x27624c9c9931925))) (q (q (w 0x191a7ccc05f051a 0x169459e4f9b8bd2 0x3e7e6e78f9d9a12 0x19c05284931425) (w 0xb9c29384e500da 0x194c348826312ce 0x191c32588c9130e 0xc2c0eb83690c86)) (q (w 0x1d1c0c588208a4f 0x17d432986469f43 0x217c29187dd1bbe 0x3e9629186529f47) (w 0x219c71f8fa310c5 0xd3c249891c9f47 0x1a3c1b284e5081a 0x3d2c1fb4fa78c8e)))) (q (q (q (w 0xece24183b3004a 0xecc24386d70b31 0x3ccc17380bd014a 0x9dc7d388f10ba6) (w 0x149c13a828304f6 0x22b4449830b03ae 0x227c3d488490e92 0x3e8c1f384c11176)) (q (w 0x191c0eb86528767 0x10442fa888f11ba 0x37456c43f78616 0xecc1fb8f688a4f) (w 0x2d5c7d18bdf1eea 0x3e441b443b39f46 0x1b7e36f885895b3 0x3cce3a4818b1125))) (q (q (w 0x1c7437c8ccb0f31 0x104439f8183030e 0xecc4bd86df1e66 0x2bec26f83f50dce) (w 0x3e5c7cf8f7317be 0x36ac43d43b39932 0x2bee2088e368dbf 0x30c3918f6b0d31)) (q (w 0x22b43b781d71326 0x3d9c5ab830b07ee 0x1b7c0c08f4c87ef 0x225c0c087729b57) (w 0x1f8c0c087549eeb 0x1bc7d289a09f23 0x224c3b281d70502 0x2c5c7cf49a1911e))))) (q (q (q (q (w 0x15e46174fa58b66 0x2eec231833f02be 0x1b9c7d183f70242 0xf845a9854d137a) (w 0x3e947cf8d791a42 0xecc7cb835909ba 0x2c5c6d5415f8b66 0xd640b68bbb0b66)) (q (w 0xfde1d9815f1f2e 0x26847818f6b1e11 0xf845a989bd0dce 0x3e441fb8dab1af2) (w 0x5b45dd8c5f1eea 0xd6426e85b302be 0x26f20afc3b31f2e 0xece26e85b307c2))) (q (q (w 0x1c6a0afc15f1931 0x1d7a1fbc7210b4a 0x17f2231c81313b2 0xd1c4bb49a191a2) (w 0x2a2c0758b12962f 0x2c53e4a8b894a 0x38c2f28d970636 0x137c1c683f51516)) (q (w 0x115c1578bdf1ee6 0x57c7cb8f9f1762 0xa0c4b48a5481c7 0xa4048895d191e) (w 0x1b9c55187c50046 0x5140758db30446 0x256c08581210282 0xd641d98bb71f0e)))) (q (q (q (w 0x3e7c7cb8bb101c6 0x6ba071cf7d02be 0x9c139414199de 0x3b6a0a2c2f112c2) (w 0x242c3aa415f86f6 0xc46d842f19bce 0xece4ca8472871b 0x21c43b58caf0fd1)) (q (w 0x17960948a6888af 0x30aa485c12b1c15 0x104444a4995804e 0x9d450b86e694ab) (w 0xd9c2fe836505fe 0x28d44dc84f4942f 0xbf44a68d9b042a 0x55251ac1ef187a))) (q (q (w 0x3ac5764a8b91a2 0x252e4a5815695db 0x1146228809f1425 0x2c4e2fa8f9b01f1) (w 0x13400c82011871 0x55413182610146 0xafc4a1862302ae 0x6402685ce9873)) (q (w 0x55413182610146 0x1bc46788c91926 0x4840cb81649a43 0x826104852e9af3) (w 0x19341b48c3906cd 0x3e404f81528a5f 0x188c70b4c39817e 0x332c34b4dab8c9a)))))) (q (q (q (q (q (w 0x379e03986969b63 0x1c02705c5211c69 0x64439281931b62 0x1a5a6d8c1810ee2) (w 0x36c44124e1781b2 0x3b6e2018e469b63 0x21927b9cdb11129 0xf7c45c8f7d94aa)) (q (w 0x35447cfce591f37 0xe1c42788a514b2 0xc6465e4fa388aa 0x2f43f786dd0d4a) (w 0x3e9645281531602 0x219416184b51b1d 0x1c04208841d082e 0x21342fc88f10846))) (q (q (w 0x3e942504fa7917a 0x27ac7234fa588ce 0x55402d8fa510ee 0x3dcc08586971f4e) (w 0x3b6a7d2c895090e 0xd0402b808f0a8a 0xe2c7d2814b028e 0x155c45c8461088a)) (q (w 0xd6444a88830b7e 0x23e22f8fa31cee 0x2eec0a5819700ad 0x155c04787710242) (w 0x39dc44183590b7e 0xe2c230845f1f46 0x2ddc2df4057909e 0x22540cb8d2c811f)))) (q (q (q (w 0x52e1ac884f1776 0x7242ab85930b7d 0x39647cd8c7288c3 0x21920a5c14b1cee) (w 0x39dc72c83df1616 0xd042a2808e96ef 0x130c2574edb867e 0x17dc7d386850856)) (q (w 0x3b6c08581550d2e 0xf8420288b900b6 0x121c7b988871106 0x1dc45bb835907a6) (w 0x15c1c883c70296 0x3542215c84f114a 0x1dd42154685887e 0x21dc02b8b770d0a))) (q (q (w 0xf7c7be442b912a 0x3e6e1ac8e771cb2 0x3b6c19f8d47011d 0x2a3a76dc12517ea) (w 0x101434b8441004e 0xf1c5bb8edb07c2 0x15c452884f0722 0x10ac45c8f9b112a)) (q (w 0x5340cd8d2a8857 0x12942df85931ae2 0x10ac1c283f107e6 0x15c44a88b91f36) (w 0x1554047833e8857 0xf1c1fe8f7c8b27 0x22942c988b90722 0x38341b34593909e))))) (q (q (q (q (w 0x187c321826306d2 0x5544b485fb119e 0x13ca5bbc28100de 0x2ddc3738c0d12be) (w 0xf2c45c8af910ca 0x213c4528391078e 0xc947b987ad1146 0x164e44185930216)) (q (w 0xebc6b8c6b10909 0x15242798775094a 0x164c1c285550a9a 0x220c2208697109e) (w 0x4bc0a5877106b2 0x209402b842b1b4e 0xd761ae84608297 0x11d445c8ab11ef9))) (q (q (w 0x39dc72c84b9174a 0x15e02b842b0296 0x21dc3928dd31e15 0x1a5a0a5c48b0932) (w 0x1c9477e88af13ce 0x1ec7b981690332 0xb2420b8b028857 0x16642728529089e)) (q (w 0x192c47886910b36 0xc5c2fa8b130c8e 0xb2470b87248593 0x2134451842b017a) (w 0x22f472387d11ee6 0x104456d88648857 0x122c24c88770e4a 0xe42215c8bd0856)))) (q (q (q (w 0x269c25c843515aa 0xa9a230c8a5109e 0xb22294c58b0f5e 0x3bf44578ad1017a) (w 0x213445188bd0942 0x128607a8895090e 0x19346b7841d15ed 0x1d2c26384e50d2a)) (q (w 0x21344518057117a 0x121c22e84450f5a 0x363c5c586468b27 0x1c0466f86c51ade) (w 0x32c02e87ef11e6 0x54c0aa887701a6 0x1a5c3b8890d1f4e 0x28e43a5810b0e4a))) (q (q (w 0x15c60e88bd0942 0x164c4438bc51cb2 0x2134451884f114a 0x11141c583870f5a) (w 0x1174208886508aa 0x22e444a8db1090e 0x117614088b888ab 0x121c2458c4710ed)) (q (w 0x350c39244a1909e 0x37ea2c9c2ff062e 0x2ac23d7c5f90ba6 0x121c2724adb878e) (w 0x2e2e02d87ca95ef 0x108c20280770e01 0x1a5c45c83a1112a 0x2e9642788a516a6))))))) (q (q (q (q (q (q (w 0x229465e8d9b1a61 0x233416b8efa9b63 0x11ba70bcdb31c1b 0x1b2c2148e479332) (w 0x3e6e21488cc9db7 0x2e427d1cb7312c1 0x8d46004fa58676 0x3e6e2c28f9a9f53)) (q (w 0x39c3c04fab88de 0x3ebe1d981589f5b 0x5521f7c3ef07c1 0x2c61f4fb19286) (w 0x3ed61ab83409f67 0x3ede38880c70fad 0x1b9a5eccbd91e91 0x24a44234f4992e6))) (q (q (w 0x2c3670d8b0c9253 0x30741e9810b0f4d 0x263a70dc9850972 0x54a4c7c0c302f2) (w 0x1f060b980630f82 0x2b6231dc1790c75 0x38fc4094fb9846a 0x1244062846e9f77)) (q (w 0x3efe1ac833c9f7b 0x5627e0c1791581 0x37c4be4fc380de 0x9c080497d807a) (w 0xe404d80990286 0x23b647681549f8b 0x2bae2fc88cf15d5 0xa4a7e3c411106d)))) (q (q (q (w 0x25d27e4c1c50392 0x8bc5f38ad900b6 0x17d4037856692eb 0x2a841734fcb8502) (w 0x3f3e03d8a489f9b 0x2dca7e8c2bb0b95 0x81c59a4fd383e2 0x3f367e68156966b)) (q (w 0xab47bf8d3b0afd 0x33c6d24fd5838a 0xcf27ebc15502ae 0x16c0aa4fd98472) (w 0x56e0ad87f09fb7 0x11b422485630b15 0x103c6db4fdd8d8e 0x2f6c0168960881f))) (q (q (w 0xb1450a4db78c0a 0x3e41028013048e 0x55c07d83691872 0xa141448f76840b) (w 0x2faa142c36706ca 0xb162018405078e 0x68a7bbc1290975 0x30f661e82fb03da)) (q (w 0x7bc0f681a31125 0x390a7f0c2fb1fbf 0xb4c1368ced04aa 0x233c4838b229fc7) (w 0x3f8c13a83690c86 0x20c43182ff04da 0x1bfc03f876f02fa 0xaa47ef8efb00ea))))) (q (q (q (q (w 0x208c34c88a11fc2 0x241c11a8954920f 0x241e7ef8aa31172 0x255618c831b1c85) (w 0x241e7ef890705f9 0x1a62102c20506c9 0x3f964838fe181ca 0x33b46a2814101dd)) (q (w 0xbb410a8fe51096 0x33b64aa8e43120e 0x241c42580270381 0x3f9e2148b289fcb) (w 0x3bc45c810b1c2e 0x12440bc859f141a 0x50476688750ede 0x3f9430288b319d6))) (q (q (w 0x212c45d8ced1046 0x241c17682ef1142 0xd92077c9550e46 0x3f8c19e48d391a6) (w 0xbbc17680ef045e 0x3f7c17a80ef920e 0x33b6483884b028a 0x7bc4ed86cf1585)) (q (w 0x380c70bc235172a 0x8d4459890701de 0x3ac34c40ef99da 0x33b67ac8816920f) (w 0x380e406830b0fe5 0x3d660df81bd0525 0x476442811d1011 0x209445e830b0be9)))) (q (q (q (w 0x39d440c4fdf8fde 0x3f8e140825e9ceb 0x12844578d8f0f6d 0x193c304848b09da) (w 0x228c4268493135a 0x10444328417077a 0x12842724609917a 0x11c04a44a19ee6)) (q (w 0xd9c1948946808f 0x54a3dbc64d0c46 0x42c21483930766 0x3f9625e84b9080e) (w 0x3fa64b4832b144d 0xca41988a8b06cd 0x13927f5c06f1fd2 0xa047f54fed8c12))) (q (q (w 0x55419489a09fdf 0x54a7f4c2811fd2 0x13646d34ff1817a 0x2e8405e8abc9b4f) (w 0x2e8c0f988770c26 0x34c55e4ba19ee6 0x1f427f9c8770c26 0x308c43282731fde)) (q (w 0x3fcc7a583af14fe 0x20942798ba10fde 0x202c7b989850a9e 0x10a434b84bd0216) (w 0x396445c8e770972 0x20967f987ee9017 0x31cc3b880571015 0x2092405ce7709b2)))))) (q (q (q (q (q (w 0x136402b8f731742 0x35ca412c10b1cee 0x3fcc55e87ef017a 0x20942798bcb0c26) (w 0x1dc47b98e5910ee 0x1a5c25e810b18e6 0x39dc26c84b90852 0x3df451d84068c27)) (q (w 0x11841d288259172 0x1a5c25e898509e6 0x12e4309843506ba 0x39644058e7709b2) (w 0x11841d7882488c3 0x202c309843506ba 0x396425e84b90d2e 0xd7673b84d9130a))) (q (q (w 0xd761ae8f9f1ced 0x32fc2088e8f0ff1 0x202473b84d91ce6 0xd761ae85a31cb2) (w 0x118665e85a11cfd 0x22e4309c4110cc1 0x17fc43b82f91017 0x2c2a17cc0bd0b42)) (q (w 0x32aa412c6610b42 0x124477e4a3b8612 0x9bc10686049743 0x16d42a54cab846a) (w 0x213c6cf4d7389e6 0x3a3e73b88831ce7 0x225465e82911a59 0xe2c04183e0997b)))) (q (q (q (w 0x13cc047896113a6 0x33d412c89a3067a 0x3a3c65e83570462 0x39dc4418235109e) (w 0x9d418588ec997b 0x367c45e87ef0216 0x7241aa8db10682 0x8d44278cbd038a)) (q (w 0x22540c08e771106 0xc2c55a8966997b 0x1fbc696c29b156b 0xd546d8833d117a) (w 0x32ac44a81810392 0x74411a826f04ea 0x220c65e805b0c0a 0x36a467a426f9cee))) (q (q (w 0x32ac1378fb30462 0x213c4528cbd00b6 0x9be73b8883046a 0x13cc27c807f13a5) (w 0x13e611a823119ea 0x225465580851015 0x1182405ce771106 0x13e64418e7709f2)) (q (w 0x2d540f88d8f127d 0xa642a8830b0296 0x22f43f7869704ea 0x36c46cf88b90b7e) (w 0x13e40e4835505b2 0x8d413787711016 0x225442788831cee 0x22e42158d2a8297))))) (q (q (q (q (w 0x9be3b8814b112a 0x284a14cc3591d19 0x1a41f6844d013a 0x54c09e813b00c6) (w 0xef446785f3181e 0xd9c4d886430c8a 0x27608984c70302 0xd1c09dc12b0681)) (q (w 0x1eb473b812f013a 0x117444388a3109a 0x9bc0a7814b0dce 0xeac43b409d912a) (w 0x12bc02d8469080a 0x233c341815502a6 0x41a09ecaf907a6 0x21dc6b182d98336))) (q (q (w 0x1c041d5802f004a 0xfb602d805d080a 0xd4c30f820104c5 0x25a40aa82430bf6) (w 0xda417f82bf07da 0x39dc192813d0c86 0x1d2c22e88a30f5a 0x22544438181104a)) (q (w 0x1c9401282d8827b 0x2f417c84050e02 0x54c02d805d05fe 0x19344a1852f06d2) (w 0x1a5c09e84e50d2a 0x21343d683410216 0x39dc1ac845d1146 0x22544438181104a)))) (q (q (q (w 0x52c37380570e96 0x4f604e874b04de 0x54c06580630b81 0x3e9c4d6887702aa) (w 0x10743308011179a 0x15c45c8a550d2e 0x12ac26284c309c2 0x221c451884d0f5a)) (q (w 0x9bc0c0814b0dce 0x15e04e874b112a 0x232c04ec6091171 0x4f41b389b10c86) (w 0x1174441853900ae 0x9bc0c0814b0dce 0x24544574057912a 0x16fc0d78585096a))) (q (q (w 0x101427685450726 0x16c34e83590806 0x131c4b486590e96 0x213429c84ab0986) (w 0x1174443884f1146 0x9bc0c0814b0dce 0x220c73b80570446 0x108c380841d082e)) (q (w 0x225445c84110cc2 0x1b744b0413d917a 0xc5c0e8872505ea 0xda47ef825f05fe) (w 0x22f4427864d0c46 0x27409e84e485b3 0x220c29c86950d52 0x27644a826f0302))))))))) (q (q (q (q (q (q (q (q (w 0x3f7c12f8d9b1549 0x193431182d906d2 0x1b9c22e88a5013a 0x225413781810296) (w 0x39dc02b82330446 0x15e78388b91106 0x3c1c22e8b3b0fa1 0x108c20887010cc2)) (q (w 0x22544418e771172 0xe40d7409d84ea 0x16410b8095033a 0x44c4b4805b127a) (w 0x10ac6a68ba50e96 0x108c20887010cc2 0x27444a8887109e 0x88c02b8e730dce))) (q (q (w 0x22e44418e770466 0x1a447f6413d9e0e 0x52e321864b1196 0x19341b485931fbd) (w 0x13cc1f784a10d2a 0x15342a588bd0d2e 0x130444a85b31172 0x15c73986e7013a)) (q (w 0x3c1c09e8e771106 0xfbc7e98696827b 0x8d42a589bd09e6 0x13cc66f8ebe842f) (w 0x6ba137c54b0a9a 0x9bc1198cfd0dba 0x85c7e48295104a 0xc2c18b87ef0e4a)))) (q (q (q (w 0x22f40a5836905fe 0x4f42d988b91e0e 0x220c29c8e77013a 0x2254443884f114a) (w 0x15e7b980570982 0x61c3b182990e79 0x26dc11f409d82fa 0x1bdc7b2813d9996)) (q (w 0x8d402b85a1013a 0x3c1c0b68e771106 0x2fdc2798c0c8297 0x32ac11a829100fa) (w 0x9be20a8660842f 0xb6602b85a11a11 0xbe633080830ef9 0xb6602b85a105b2))) (q (q (w 0x39dc1aa835708c1 0x1f840a28c3c87db 0xcf414d8cdd156a 0x32ac30281d107da) (w 0x3c1c11a883305b2 0x21ec73b88830296 0x51602b85a11112 0x5140a5c2751b3d)) (q (w 0x15c2d088331cee 0x20cc0a541459106 0x39dc44180570b42 0x220c17c8caa8297) (w 0x105402b85a11cee 0x39dc44182170dee 0x85e02b85a1110a 0x28ec2798a350fc1))))) (q (q (q (q (w 0x20c6a68177181a 0x1df403f8b55004e 0x39f443f805b04d2 0x20cc6cf814b028a) (w 0x39dc44180570b42 0x7bc279823082ef 0x60c1b442699b36 0x261c14c86430e7a)) (q (w 0xc244c782e30ec6 0x18140e882690fc2 0xfb419e829b02ee 0x15c2d0887f042e) (w 0x39f473b8883046a 0x516783814b028a 0xaca0a5c9f910f5 0x9bc37b41778596))) (q (q (w 0x16840398081042f 0x16844198f2b00ae 0x15c2d0888500ae 0x9146a5426982ee) (w 0x184430b81df045a 0x554130804d0b9a 0x30405f88cf1192 0x36ac4ec86430d7a)) (q (w 0x221414085f51e5a 0x20c429c81fd1112 0x5e416e82ff0f26 0xc944418e7d0646) (w 0x51437380570b42 0x39dc1658f0700b6 0x9a46a6817705da 0x3d4454585f4817f)))) (q (q (q (w 0xd04442810b10f6 0xc6c1f684610466 0x5dc1348d4d017e 0x220c73b82ff0596) (w 0x51437380570b42 0x1df205fcf0700b6 0x2fc02b85a11af6 0x25dc16f89c28183)) (q (w 0x4ec0cd814a82ef 0x39dc51d8e7d01fe 0x16843f080bf00b6 0xb3c5c28d4d00ae) (w 0x7c01380c10566 0x5143738f070502 0x5e407f8e7c8277 0x4ec3be414b82da))) (q (q (w 0x1684442887b1ea2 0x31c47f413b80ae 0x3fc4348e7d04d3 0x221400f8c2b013a) (w 0x26dc0ae8a1d02c2 0x2e141598341059e 0x5143738e770276 0x1f8405f829b1e0e)) (q (w 0x27602b85a10182 0x1cc04082171109 0x168441981af01ff 0x17d209dc09d00ae) (w 0x98446486431c7a 0x7c442814b0502 0xacc0d782cf004e 0x274111813b1a9a)))))) (q (q (q (q (q (w 0x20cc05f80c10fc2 0x51437380570b42 0x3d9204ecf0700b6 0x3d6a05fc0570b42) (w 0x30678c833d0216 0x353404e805b1cee 0x5143738f070502 0x102c1eb413b817e)) (q (w 0x5540858f188297 0xd1c2fe8643119e 0x39dc14080bf0276 0x3c1c02d81450dce) (w 0x16844428d4d013a 0x26840aa409d80ae 0x3c64060810b068e 0xbcc3f040bf8502))) (q (q (w 0x27407f877c8183 0x21ea04ec0570b42 0xd643d540ff988a 0xbfc18480c08277) (w 0x984464864306d2 0x584111802904fe 0xcfc19e89b7143a 0x312c6b940c180b6)) (q (w 0xce44db88830cc2 0x342473b80570b42 0x22120b0c0570b42 0x31fc0b542178502) (w 0x159454b888884df 0x21a43f08bdd0612 0x20cc0b58c431d9a 0xd9c32388f10b42)))) (q (q (q (w 0x39f407f88850502 0x16840b0834504de 0x2740a286e700ae 0x58673b8f07068e) (w 0x2a5c16cc56308dd 0x21a444483170922 0x5ac05e8b8512ca 0x190c4cc8337013a)) (q (w 0x3fc1b3864711e2 0x58410b83471cfa 0x15c2d081450dce 0xcdc1378e771e0e) (w 0x27402b85a102c2 0x332c4a841619cee 0x85e02b85a10efa 0x251c74489e71101))) (q (q (w 0x9be32188c904c2 0xb7e18d83191cfd 0x2bfa176c4050cc1 0x3b346e181451b36) (w 0x39dc44182331066 0xbe602b85a110fe 0xcfc17981e7136d 0xbcc19d816a85e7)) (q (w 0x16844198ecd05f2 0x39dc0b0809d00ae 0x21fc0e186a485e7 0x15c2d0877d01ca) (w 0x13cc2a542f99cee 0x39fc2ab8c7703e6 0xcf4154877d05f2 0x15c2d0883305e6))))) (q (q (q (q (w 0xbce73b888302c2 0x3fc1848c691649 0xebc5048bb485f3 0x75c43488811732) (w 0x3fc47f82f9018e 0xa6c4db88851e0e 0x514373833d0682 0x85c73e81611cee)) (q (w 0x15c2d082f30fc2 0xbe679e866082c3 0x20cc442887b0822 0x1e721ebc0570b42) (w 0x3f8a1f6c5650ada 0x5a2205cb2511c2 0x102c783442b82da 0x22040eb88850856))) (q (q (w 0x2740a286e707ae 0xbcc3f082171cfa 0x15c2d081610446 0x15b44cc8b3082c3) (w 0x3c1c59288ff0c86 0x39f40a286e7110a 0x2f417987e1042e 0x16840b08c4310d2)) (q (w 0x15c2d0887b00ae 0x15c2d080fe82c3 0x5860b080ff842e 0x1f3420882f91101) (w 0x20cc44288891a1a 0x3c1c07f82ff042e 0x16840a286e702c2 0x15c2d0887b00ae)))) (q (q (q (w 0x58618482e681ff 0x9fc02e89830641 0x122c2b28598842f 0x104417642f395c6) (w 0x15c2d0887b013a 0x15c2d0888505db 0x1aa47b288e885f3 0xbe41c9830b13ae)) (q (w 0x51437381d70502 0x1f84783888501fe 0x220444480570b42 0x184a1ebc0570b42) (w 0x261c47882f312c6 0xc2c1b486430c8e 0x353443d88891ea2 0xa0417c87e101fe))) (q (q (w 0x3c1c02b85a1110a 0xf5c28481450dce 0x1b4c5ba846c85f3 0x4bc09543d78d02) (w 0x90c15f834106a6 0x27641118201068e 0xc944a589e112ee 0x1a440998ab28817)) (q (w 0x18c034809f1866 0x276458981530c96 0x5e418b8aeb06d2 0x220204fc48d0502) (w 0xe4c1eb877d19be 0xbb437b8e7d0cc2 0x102c21180c50822 0x1e4c418887d0a5e))))))) (q (q (q (q (q (q (w 0xa0473b82f91a9a 0x5143738f07110a 0x222424580ff1ea2 0x4ce02b85a110f6) (w 0x1bdc17c8cdf1e39 0x198402b85a100ba 0x35340a286e700de 0xb7c35242ed81fe)) (q (w 0xbb427981a30cd6 0xbe443f88831cee 0xb7e02b85a110f6 0xbe416f80df0ef9) (w 0x4ce09980570b42 0x4cc73e80c5013d 0x5143738e77064a 0x221478380ff1a9a))) (q (q (w 0x15c2d0888910f6 0x27ac4e282a0813f 0x51619a85be8267 0x27c43481330c25) (w 0x221443d88891ea2 0x168404e80ff05f2 0xa0433b405780ae 0x1b2c179409d84ea)) (q (w 0x27e34089990c6a 0x158c25d84c119b1 0x42c04f8c970852 0x27e2458aeb1602) (w 0x3fe28385050b7d 0x4ce06983b317c5 0x1dac447817b0e3d 0xb7e0bc8e748543)))) (q (q (q (w 0xbb6781871d0eca 0x21c444785ff0e3d 0x19c2179c8810ed6 0xfcc02c42f9882e) (w 0x25412882388767 0x1dbc140875887af 0x113665b88628817 0x223222ec06f0ed5)) (q (w 0x2444ae44619e4e 0x8d42a5446982da 0x13864ac87fe8943 0x1dba27cc9fb1055) (w 0x19344a185f502a6 0x18264678ff08b27 0x8262ae83bf0411 0x33f2309c0cb02a5))) (q (q (w 0x11c2330c20f141a 0x3acc4ab4683818e 0xbc55141f983f2 0x7b40fc469d8062) (w 0x1a7447c477d83ce 0x1eac3be82fc8f57 0x3a623bece9b055e 0x3bec7ec47ab8052)) (q (w 0x15f42c785b1129a 0x10a455e47d1855e 0xb5c50688cd0216 0x253c43383230922) (w 0x217415787d10d9e 0x5e442a8aa3017a 0x219a3e8c7171026 0x37744a7885f1742))))) (q (q (q (q (w 0x2a9c5db8a0d049e 0x190c4678fc10216 0x1f4430286e70bea 0x1c5c42a875f02f2) (w 0x2a8c06f80eb01ca 0x36cc17f869d055e 0x1f4640988630f56 0x88c57088d71fc5)) (q (w 0x3772405cceb05ae 0x219c291880b1762 0x218c6d9881310be 0x7b437381e703a2) (w 0x202e3be87d103e6 0x165c1118c5d0da5 0x16c4433895b0a46 0x202c367857d0b0a))) (q (q (w 0x7b40f986e710be 0x218c40987d103a2 0xabc6d982ff0efa 0x1f46248898a8efb) (w 0x1984405cd991235 0x83c1578aa7049e 0x16c42be42d385a6 0x2b0a412c2af0cc3)) (q (w 0x21c60d781b306f2 0x2a5c388487792b6 0x23c43218365104e 0x2092443c5f9119e) (w 0x1df63be88770366 0xbdc17e82d3176d 0x3e6c7de42d3855e 0x164c0a98758904b)))) (q (q (q (w 0x361439045939286 0x5b40b981830eda 0x22be01d8094914b 0x17d246bcb0b1b5d) (w 0x49c79b48e991ea 0x23e60e48cf491eb 0x13046f1848b1129 0x246e0ce809a922b)) (q (w 0x34c3928f6b0039 0x22e249fc3850186 0xb747b9894f9fbe 0x3dcc0ab88cf0c86) (w 0x244249fc857127e 0x1f2c6d749518916 0x24fe49f805b00de 0x13c20884051b5d))) (q (q (w 0x2baa4b1c8b900b6 0x22f453b804f0932 0x55c6ea88b91a6e 0x3dac6ea80c312c6) (w 0xe941c28f7310ae 0x16ee2dd833c92c7 0x25966a388f90ab1 0x3c6a4b1c9630039)) (q (w 0x13d400e89631f16 0x2dea4b1c93f0dce 0x3f341b4498383e2 0x2bac369864d0c6a) (w 0x13c245830b1c6a 0x22e469b88bd1b1e 0x268678d80d31ee6 0x24fc37384f51306)))))) (q (q (q (q (q (w 0x235c44a493f92c6 0x23cc086861291af 0x1b9c1408d6f0a5e 0x250c46b83a113da) (w 0x24543a586950c9a 0x21343d6888309b2 0x3dcc45c88b51146 0x184e69b88bd1cb6)) (q (w 0x3f8c78d853d1a95 0x22e445a81d103e6 0x1c9245ac61f13c6 0x22f417f83171a72) (w 0x16c01f8032922b 0x54c0aa8725017a 0x17d432188cf1582 0x23ca392c8b9122a))) (q (q (w 0x35bc0a981550196 0x1c9445a86490bf6 0x22e4451884d0f5a 0x27b43734725917a) (w 0xe843a5810b0e4a 0x184c5c986850976 0x220c72d843f1a6e 0x1fbc1c383851ee6)) (q (w 0x34aa309ce59127e 0x22e40f6803300ea 0x7cc28d468581d6 0x1a143738efd1e36) (w 0xf3445e88951a6e 0x2e746338dd5090e 0x184c1d280eb1ed6 0x215c27a893f0fde)))) (q (q (q (w 0x184e1c28f731172 0x2e44639870b0341 0x2046f3802b07c6 0x213c072816502d6) (w 0x7241594685824e 0x2e42392c7870472 0x1fc68e816b1b1a 0x49c3428b870e4a)) (q (w 0x220c1c286130ee2 0x38d2309ce5910ae 0x363c323868591e2 0xd1c5878365112a) (w 0x30745c8896d0b7e 0x396c7b988b909ea 0x184c4d38d370616 0x22f4427888310ae))) (q (q (w 0xa345fd87008ee3 0x744321836904ea 0x34c5808f71119e 0x1dc408581271c5a) (w 0x259445e8d370616 0x1fbc4418f731172 0x3e023b8ce591cb6 0xc2c1b489a104ea)) (q (w 0x190c69b8f73117a 0x10545808701119e 0x2e4451c810b1c5a 0xe2c5e3843f1b5e) (w 0x3dcc45c8e590ee2 0x220c42b8613134e 0x1dc672d87ef109e 0x49c392c725170d))))) (q (q (q (q (w 0x233c3218fde8f5b 0x38b4392810b1602 0x396c3b886e70f5a 0x220c7b988b91cb2) (w 0x182423e47258fde 0x3f7c1d584550c86 0xe4421a8ac51a6e 0x184c4d38f731172)) (q (w 0x1b9c392884f10ae 0x220c72c87ad1c5a 0xa5e1d5829688ab 0x220c02d806f1b5e) (w 0x2fc5c2808e88fb 0x253a304ce591a6e 0x11f40aa88cf0c86 0x1b9c3928f7308aa))) (q (q (w 0x220c72c87ad1c5a 0xfc430444558216 0x12f421a839108fa 0x1eb47168455183a) (w 0x3dcc45c8e590dce 0x220c42b8613134e 0xa5a22ac725109e 0x220c46b82978106)) (q (w 0x2b1223ec4550e4a 0x11f41c8843513de 0x184c4d3872508aa 0x1156427888310ae) (w 0x11f60758435151d 0x39541aa85910b7d 0x2254211870119c2 0x269c45c83910ab2)))) (q (q (q (w 0x8bc427888310ae 0x20c0f6827116e6 0xa5c5e345919cb2 0x215c30989a70b22) (w 0x235c22a884f1106 0x182603780be8b23 0x22e444a8f311b7d 0x38543e647259106)) (q (w 0x3c6c01780310ee3 0x1fbe03b84b5080a 0x3dcc45c84230e02 0x122c69b85910dce) (w 0x235c23e8e5b112a 0x1c9445e84550722 0x215c42788830c26 0x11f663485f488ab))) (q (q (w 0x7440eb8d7d1e35 0xa6c1598ab5038a 0x251c78d459189ea 0x1c061cb8f1a8c27) (w 0x139222ac4550d2d 0x1bc29747258916 0x167c59e8dae909b 0x266416c489588aa)) (q (w 0x3b84321898b05b3 0x2f407583651cb6 0x375417d83170306 0x211c0de86dd03ce) (w 0xd5c6ec8d37068e 0x22dc1ac874706aa 0x228e72c84550b3e 0x38b245ac08102d5)))))))) (q (q (q (q (q (q (w 0x220c4528173024e 0x167c1ac87471a6e 0x3072452ce5908aa 0x2e4245ec387086a) (w 0x38b405e8127116a 0x2a5c2b18fbd08de 0x39644418e5b1dc2 0x235e6ea84550b3e)) (q (w 0x121c78d87cd1165 0x235c44a8aed189e 0x191c4cc88f1037a 0x37540c183650c86) (w 0x228c17f831b041e 0xd1c42384f50dce 0xd541ab8dd91a6e 0x22dc72c83590e8e))) (q (q (w 0x36ba44ac4550b3e 0xcd45b98d411dbe 0x376444a81e119de 0xd5422a859f06ae) (w 0x167c45986c91cb2 0x1b740de48a388aa 0x167c1ab8dd9108e 0x235e72c835508aa)) (q (w 0x26fc4b987011b5d 0x2f47168521024e 0x11b42378fbd0b36 0x190c323899911e2) (w 0xc5c4c583650ac6 0x396c46b8dd51dc2 0x220c27a88a51146 0x22dc72c8d37068e)))) (q (q (q (w 0x1c0644a84550b3e 0x396c5ee83ed116d 0x1d1c0c187010fd6 0xd1c22a859f06b2) (w 0x22421f6ce591a6e 0x30c5308565143e 0x22dc15988f51c5a 0x23c41aa888307da)) (q (w 0x1fac18483650c8e 0xd643a381830e02 0x34dc1a384550b3e 0x126444843ed9cb2) (w 0x167c45b84550b3e 0x146478d489588aa 0x259c0e881d71147 0x262c2cd85650a42))) (q (q (w 0xfb43738895116e 0x190c323898711e2 0x13d4184818306ca 0xd643a38d37068e) (w 0x167c38087eb1cb2 0x148445143ed88aa 0x259c2cd81d103ae 0x190c323898711e2)) (q (w 0x5cc4c583650aca 0xd643a3834709ea 0x167c38087eb0616 0x225672c8d3708aa) (w 0x1b9c44a87ad1c59 0x225672c87011106 0x228e37e8d1f1b5d 0x298405e8f0b137e))))) (q (q (q (q (w 0x1c841a3898b0aca 0x220c093889507da 0x167c38087eb0616 0x225672c8d3708aa) (w 0x4e2452c18b1121 0x36942e780b300a2 0xefc70785e30ba2 0x3242cd889109ca)) (q (w 0x17cc4788691019e 0x191c3258e2d14c2 0x15942c485870c8a 0x22944c58365112a) (w 0x1e9444d88b70616 0x1d1c69b8347108a 0xd5c6ec81fd06b2 0x1c043f58e5906aa))) (q (q (w 0x14622a859f07da 0x1062059c397171d 0xd9432188cf1fae 0x4e618584970926) (w 0x3f5c32d84171165 0x124c1b28643119e 0x224445b830b092e 0xd1c42287a51136)) (q (w 0x1fac1ac87471a6e 0x11542cf80510e02 0x2cbc53044199cb2 0x148c2b085650a1a) (w 0x23c46028f1b1cbe 0x7432186471196 0x22dc185848b06ca 0xd1c27a8d671166)))) (q (q (q (w 0xd541ab8dd91a6e 0x11542cf87010fd6 0x16c72c8051090e 0x11542cf88910832) (w 0x5ac06c81bc8833 0x21403c88a28bc7 0x106471681270bc6 0xd5c6ec88471106)) (q (w 0x167c1f6872106aa 0x1d1a20cce5908aa 0x17409c45e3914a 0xf9c4fb8ba880bb) (w 0x1bc05e89ad10c2 0x54c3e086c900b6 0x1e9444d810b02aa 0x1c043f58747108a))) (q (q (w 0x34dc2f184190dce 0xd5c6ec804306b2 0xfb43908e5906aa 0x1e1a09cc4550b3e) (w 0x233c37e81390566 0x38b4321801d00ba 0x17f424584970926 0x22cc45b88910f5a)) (q (w 0x1442f184190dce 0x34dc3a387010fd6 0x220c1a3835506b2 0x21143d2889b1cb2) (w 0x184a028c4550b3e 0x190c43088c90426 0x27c2fa8fcb003a 0xc2c1118e2d1e9e)))))) (q (q (q (q (q (w 0x13d43f58bab0f5a 0x22dc0288e591106 0x34dc37382811122 0x17622a859f1166) (w 0x68c2118c1b0df9 0x224445984f50426 0x1bf209cc4550b3e 0x122c36484230fde)) (q (w 0x104443081391cb6 0x34dc44888b71e9e 0x4e622a859f1166 0x1b5411c82530b7d) (w 0x49c6928a39067e 0x1b9c02e81391c5a 0x1760288e591106 0x49c03f80e502d5))) (q (q (w 0x16fc1f8855884a7 0x12ec25e822f0daa 0x3be21f6c341067e 0x334c17a82fd042a) (w 0x8bc19d8dd919de 0x2dcc6df441983da 0x68c0f682530832 0x22cc42384f50a7e)) (q (w 0xfb422a859f1122 0x220c72c805100ba 0x259414b8dbe8833 0x27c00e84590b7e) (w 0x25ec3f58e2d0616 0x22dc4488127024a 0x1b2420c88b31a6e 0x3964028805d07da)))) (q (q (q (w 0xa5e22a859f1106 0x9c6a282911d81 0x8bc6ec8297005e 0x17420c8bab0d92) (w 0x167c44880511cb2 0x2bac0a9405d88aa 0x1264061810b052f 0x3dac1598dd5067e)) (q (w 0x269c26a80511cb2 0x27c00e884710ae 0x1d1c0c587eb0616 0x2244441805d09b2) (w 0x167c4598d37116e 0x167c42381bd08aa 0x49c693441988aa 0x8bc6ec84191c5a))) (q (q (w 0x167c72c88831756 0x36fa20cc05108aa 0x167c44888b30106 0xa4449c449788aa) (w 0x125c13882731caa 0x106429f81a303da 0x22cc423885709ea 0x106622a859f1122)) (q (w 0xac7d2870b0645 0x5ac45a81c31af6 0x1efc09380e50472 0x38b40938d25067e) (w 0x211c72c88570272 0x135402884550b3e 0x1064373888300ba 0x7445bd8f1a8273))))) (q (q (q (q (w 0x190c464825f128e 0x2eac18582230bea 0x1b9c14081390fd6 0x13643a3818b0832) (w 0x220c27a805d134e 0x1444238e5910ae 0x224445b88b31a6e 0x38b202ec4550b3e)) (q (w 0x220c0b681811e6a 0x34dc02888471cb2 0x4e622a859f1122 0x96c14085911fb1) (w 0x22dc45980511cb2 0x11542cf87eb0392 0x14341de886e8833 0x161c71a859b07d6))) (q (q (w 0x397c2918d490ac2 0x74400c8d7d1e36 0x226c27a8ab505ca 0x190c46589871166) (w 0x19244f1864711e2 0x167c45b830b06d2 0x7c46be401988aa 0x642b28e5f0382)) (q (w 0x13d41b4864711e2 0xc2c0e28891108e 0x11542cf88b70fd6 0x6669b84190dce) (w 0x27c00e89eb1b7d 0x49c0e08e2d00ea 0x1fac18588911106 0x22cc14686fd116e)))) (q (q (q (w 0x11542cf88470032 0x4e420c86e71cb2 0x22ba04fcd3700ba 0x269c26c807500b2) (w 0xcfc1f6896109aa 0x9d414686fd013e 0x220c20c86e70032 0x1444238e5910ae)) (q (w 0x11542cf88b31a6e 0x6609c805d0392 0x356c17f8aeb1581 0x334c17a8e5b1baa) (w 0x70471681ed19de 0xcfc7ec810b024e 0x72409c80190552 0x34dc45988b700ba))) (q (q (w 0x167c4238e591106 0xd9200cc05108aa 0x67a028c0f9026e 0x17608281030072) (w 0x25c04a80390339 0x27e03b87ca812f 0xbda081c3a507a1 0x5e459441399c2e)) (q (w 0x7477080e50eda 0x6cc2148f85134a 0x1c8457088cd0d9e 0xc6416b8821116e) (w 0x256c7ec810b0272 0xd540e48019176e 0x7db 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(5,1026919682631073927),(7,9664774160),(12,1982698),(13,846849518089030855946956030024),(14,1753174),(27,12215115830),(35,524948239031931009697326416012),(39,843872),(40,53174799136369103457312189370161373206),(43,1982682),(46,534845713388860324655253323911),(67,7637843854910693818512),(71,8929287102147990094003),(75,53198565936812241898799239),(78,747675611052908593),(79,113812943544455),(89,12618523262569463603279),(95,463043376060961994285355622414),(96,296757464606210636260001365648712919154713),(107,118477903405421912725274630),(113,1094496220117393614),(119,102816619552880),(127,15369732284),(129,8560262145931733958791),(142,981886980864598043),(143,282277532887434866873424109578),(153,26297162157928485549760526),(156,73449143452635238432628907),(157,102816283877533),(158,56523739148073074083111002),(160,7932973750640077824171),(162,9003074078441150505131),(165,99740549559798609098661898),(173,113647513365766309310562358),(175,16376553667),(176,11437274089914821189654),(177,5903674260600472608903),(183,86871888822305),(184,86871888756769),(187,1318505194271295110744755803512846),(191,711654513232969761),(199,10201727009),(209,126456119214177),(214,13020487814),(215,13020520582),(216,534846318737317434148089176200),(217,1859718),(221,14905419600110310195234),(222,13020504198),(223,13020536966),(224,13020602502),(231,107214464712872),(234,2089335797133173826439968242941962),(237,10846928735012546469894),(238,10847144907794660253702),(239,10847144912192706764806),(250,8523413684433464967302),(251,1035927981531660455),(252,1035941725427007655),(253,1035927981128999046),(258,239478555724302879372056982676053456799775627191435274),(260,61146921975065661993044060364001869858),(261,128657491673142),(265,127008761372879),(267,19647110815764054913835025),(276,1053944574902657067),(277,2170465435547780508135207559380998),(278,10994736881380184383498),(280,129207784300717),(283,8523413693231168536719),(284,128654538801323),(285,128655344107691),(286,128655344124075),(287,788217906391629969),(292,25942769225122153478127861994331950864809295323162),(294,128654740144299),(297,8080516178032161185927),(299,7526992243785515253896),(308,279800745413397015364444094489),(311,53339695252732998626229771409012678698),(318,13577348635934796931113),(321,9664077871),(322,7870367244415686452791706793541649),(330,11879694480),(331,2454451363089496977710342092308502),(332,102815747006621),(334,1040455770481934478),(336,1035914785915191329),(338,11289920813158069854226),(339,11289920815357093109778),(344,102266796671155),(345,133053122248883),(346,599233407466489758337000063126),(352,4464548965583463874585),(353,7626485626920758319577906935300162),(354,1026942225639661710),(356,1349350272047792569611518550783156927389179926),(358,1400676665629884454),(360,1094498968963571893),(361,1094477526070411414),(364,15237537589268316872726),(367,83565098557465),(374,10604445729),(376,963870386419859479),(377,69521278372114506787373088),(380,3813581253694423748267124231403134580783398918),(399,12416630936),(400,11806208971939372072977),(425,247606446115881701997610811420),(429,103915124400186),(430,16241868957),(431,851282596235411485),(446,14794739153262386675778),(454,109413756493959),(460,12027664488512367419398),(461,12027736546106405347334),(472,963883583378350214),(473,111611974221965),(474,1035948325181448397),(491,70728654485090105621069960),(496,119860593524939),(497,128656686547147),(498,128657491853515),(502,8633918500243850543210),(503,121510666289355),(506,1058467422225785007),(507,128657491427352),(511,13893132430),(512,113813011087375),(517,86864707313694),(519,15053052125886106165314),(525,14942371661443848749073),(528,1687686),(530,247617025176151133020431597584),(533,87421241901089),(534,19109680895795185690677187267669344262),(536,599234011486632664189098901639),(537,12470512453668838203410),(542,119861130461395),(543,133055269994707),(544,133055538430163),(545,133055538446547),(550,113254932553775),(552,16617236399593237087901235419493253126),(555,4665484102188652763256395961466894),(556,1103514964042612886),(558,8486213898727913283599),(560,15369224225),(561,510079051633395754579089604622),(564,6493965560761608634401),(565,133605830910133),(574,279794095989347741577211330592),(586,1058472916629209118),(592,1062978719843836079),(593,6715425585332478287929),(602,127007485730951),(617,8412710713539151020189),(624,14631256160),(628,123617129618052973334986786),(629,68916594069878401880146055),(630,194621209395299),(632,68613440138143526198296711),(633,16242229475),(634,16242262243),(636,1597518),(638,73450914497709894297575559),(648,31435871654537908059422734),(659,968361341327909006),(660,35365286459710967164330002),(661,8634008573885799587975),(662,13282160193960348811304),(663,71946493676246668789299004826024402958),(664,891425031574052344718489354278),(665,128108541436054),(666,15638249640),(667,15638003880),(669,74055672636498179599646886),(671,1040455771757142191),(681,269902968788123804504984715298),(684,130307833036972),(691,1445681871819456526),(692,93696068076206599713513494),(709,1675403390463148084),(713,130872049396638320183951382),(718,134706483552362),(725,1837531327244222522),(733,1103512213384478890),(736,14351864145614343323654),(737,1860017436120989718),(738,14499438098204019736582),(739,1825580289944514897476308764278790),(740,14315123789751604543522),(741,2312442300355490579888528234397714),(742,14942159955973048975366),(743,15089733908562725388294),(744,15089887040847405711394),(745,3449143),(746,932345739992227975),(747,3514655),(748,87971601793159),(749,113810661818503),(750,123615100291544634567647238),(752,3318037),(754,986395533261389980),(756,3449113),(757,3514649),(758,3547417),(759,14206428078128464511811598),(760,188030850195478),(761,3416349),(762,11806425149669892284448),(766,11806425149670160719904),(767,3579078225696647274521),(768,14499591230488700059682),(769,14794739135668052885538),(770,1058448728514674830),(771,14499591248083033849922),(772,463043376061025054576750100511),(773,1860035030454681622),(774,3186983),(778,3186987),(780,18777373921608059592012769921887248418),(781,750248187656341085507639566350),(783,3481903),(785,3547439),(786,3186995),(789,117570471193471488694116358),(790,2892087),(791,299601136580997818180438376462),(794,3547447),(795,2629947),(796,1062978719374221482),(797,2398346975798534291481),(798,13872496542762075086873),(799,6383294111765278867592),(800,1097795),(806,3547457),(807,3187015),(808,129206509478058),(809,1042418959786412277015595376678),(810,14647165200672710262850),(811,8966135553199758074039),(812,14942313105852063088706),(813,15052993570294320398402),(814,3318087),(816,133605830926514),(819,3383631),(820,3481935),(821,129207784399021),(824,465523393786755840861655188370248951742470),(825,3187027),(827,96768164479022),(828,26599578134303431016497166),(829,3449175),(831,3514711),(833,12617969311017995788313),(834,127243907094933251748798519),(837,10604298270),(840,3514721),(841,15436136550),(843,16241442930),(844,1097840),(845,10470080540),(846,1094484123408851079),(848,3023207),(849,3449191),(850,68915671629080378624622727),(855,13318999609771288756258),(856,968380583989420183),(857,1097848),(859,927794302950825999),(860,23878056036510077672480790),(861,12483346490),(863,3383667),(868,15704572010),(870,1896081971361808440),(871,15705358563),(874,16443400371),(875,4316799350066922192914),(876,3579060201952221806617),(877,122408203798455938494070850),(878,100616656593031),(879,15705260128),(881,7600896314764337471503),(882,2398328957001978265617),(883,1425454),(888,1026919683100868776),(890,1058466322848276639),(900,10201645080),(908,1094498968896454834),(914,12987052816778924843040),(917,11806208973589243494429),(936,963870386017198223),(937,1053959973032362073),(952,30409457654992742731050466552750399520),(954,14564376781),(956,12214911030),(958,133603213631566),(960,1097792),(962,8043627195683594027164),(963,1053945129088696474),(964,282270278373146871828672757766),(966,13825523790),(967,96768768655375),(968,963869287847886934),(970,707150362641645626),(972,1097824),(974,4464634531228745654297),(975,86441553801710807428620317),(977,133605831123122),(979,23879015370781403396653070),(981,1094477526070321287),(983,10588822942266880737311),(985,8296213655892576140887563882962958),(986,117269494144196338226946082),(987,1072087206259336866963938205728),(988,133604757094517),(991,873801694353506438),(993,8966104026902922125513),(994,101716705263788),(995,16926990841650492131713038),(996,824246703410585742),(997,113812943519879),(998,299615645461891771489036132384),(999,767592344306962147308412084274),(1000,299616551565857086562002796569),(1001,15638143153),(1007,15237276345301798739990),(1021,963872582959571002),(1029,8966149043105503215784),(1042,6937185779831998100118334708375577),(1047,128657223270486),(1054,127006613627047),(1057,124806851977367),(1062,71946493708433412669367604883407241247),(1078,8670987648569691291822),(1080,1094477526070550662),(1083,1094478076094898310),(1084,1801504180029521972),(1091,86746035890013440546635808),(1100,1035926881885814886),(1114,932332544376094855),(1118,8412701704141745438874),(1119,1094495120471548102),(1120,113257751650401),(1121,13825409137),(1122,1687672),(1123,133605092925618),(1124,3383599),(1125,3383655),(1126,1099011913835569335),(1127,3383583),(1128,2629919),(1129,19647258430245742634549270),(1130,70730646931632093517693062),(1132,129207314800655),(1133,1040450275608043655),(1134,126451421356128),(1135,126454038577241),(1136,2629935),(1137,10201464921),(1138,3088671),(1139,1058466322848276625),(1140,299616552525263421529146122272),(1141,2941215),(1142,19647110820264355939172366),(1143,103366643826715),(1144,3449209),(1145,122406174417886809864421391),(1147,36574286196933771651383344),(1148,1089973926376087722),(1149,14631256184),(1150,119859250970654),(1151,279794095952431733781381193750),(1152,837722313356206107),(1153,963870386016690230),(1154,981870488190722141),(1155,118209782145136),(1156,13893189647),(1157,564566551271195428713596698780),(1158,8412692696941886718105),(1159,1697910392007360544),(1160,13872496542763753201752),(1161,36573843430029008950460454),(1163,126453501706337),(1164,83571877027927),(1165,53198565936816090390823048),(1166,33853022344527157685223464),(1167,14631256176),(1168,126458468450406),(1169,36574286084320138245832736),(1170,3481959),(1171,932341891634348167),(1172,15839289450),(1173,13872496541112807653425),(1174,1058466873409683663),(1175,85769423659067),(1176,100617260548153),(1177,127008023109834),(1178,1040456873416392902),(1179,1094495670428688586),(1181,14631256171),(1182,129206509478030),(1184,13892698183),(1185,3547423),(1186,113812742217863),(1187,11142297321521979711530),(1188,13892116495),(1189,14508844018487257410486286),(1190,12416557208),(1192,113643491678320666228826199),(1193,708158528884607353648211812366),(1194,833266547921461360),(1195,113812742398087),(1196,14630518843),(1197,1094478076094898346),(1198,10604380193),(1199,1044962120431952007),(1200,13020586118),(1203,11437526296992653131814),(1204,14508844018487257410519054),(1205,10551974489564368805902),(1207,7490080713748104462364),(1208,8966176092744169619654),(1210,32237572141711397921716574414310727702),(1211,19647258394216945615552526),(1212,932341340871843994),(1213,10604478497),(1214,6752269527285920596103),(1215,2892097),(1216,120410416455834),(1218,14765744323),(1219,3383607),(1220,73450914551752541345202310),(1221,36574286084320138514333728),(1222,2629943),(1223,2398324453952576544793),(1224,2810167),(1225,195611453197918226425913270294),(1226,1089990971020664967),(1227,26599578080260235488083990),(1228,3383639),(1229,3088727),(1230,2547999),(1231,1292563332980850710),(1233,129206173704365),(1234,1040432131183337622),(1235,1026942225773822146),(1236,117659958714422),(1237,12214599737),(1238,14315123807345938333762),(1239,16309330098),(1240,29319845722916825407553568),(1241,986391133402873998),(1242,118209782136966),(1243,842260551895662682),(1244,8670811988390934077609),(1245,14430003350),(1246,1062978718233223343),(1247,932341340804694166),(1248,1094504467595583658),(1249,19647258394225192422604814),(1250,127008023109774),(1251,118211393167502),(1252,1441249191900184608),(1253,2941271),(1254,26599578080260235488075790),(1255,15705260218),(1256,1044962120432017583),(1258,15503745190),(1259,13208413754460270542886),(1260,19647110820264355939139598),(1261,14161338519),(1262,116560246309013),(1263,15369650290),(1264,14508844000472858901004302),(1265,3481969),(1266,1044962121035997319),(1267,127007485706375),(1268,3427974836415235819003942357270562),(1269,118211392684167),(1270,113812742463623),(1271,118211392954503),(1272,716158662750707862),(1273,968376734893449369),(1274,12416630957),(1277,1695939),(1278,8486484158686758821927),(1279,103366643761203),(1280,767579650770084912868771586086),(1281,968387732895285383),(1282,7969898772231695442056),(1283,1544801199621603384),(1284,133055538471123),(1285,113809588076679),(1286,102816753819802),(1287,792729753027199111),(1288,16624574905800796888285198),(1290,2028404384168011861222355525255174),(1291,792351447766887042228163149856),(1292,13872496542212319518776),(1293,6862832853051513225232),(1295,13872496542762679066649),(1296,1400686012351053880),(1297,55616823422433217888854151),(1298,128649974456375),(1299,19647258394225192691040270),(1300,36573843362457421347078166),(1301,1053944579131490446),(1302,113811198918791),(1303,96720965453179301778620448),(1304,124526259304315772796862496),(1305,83567246254135),(1307,127008761389254),(1308,990912328639144095),(1309,19647073926776208520060942),(1310,1062978719844098255),(1311,13208332681418425950255),(1312,932333094467477639),(1313,127007486197846),(1314,1094503917570941109),(1315,1058466322848465038),(1316,129207314800782),(1317,96718529974000387191210001),(1318,13825605729),(1319,13872496541113814548536),(1320,113652751966364216383176756),(1321,1058448728581857422),(1322,133048558297167),(1323,711635265403674654),(1324,8412701701392228221122),(1325,118211393175753),(1326,1445722007819452472),(1327,101167352037399),(1328,19647258430258388293386262),(1329,842269349196808334),(1330,96218677321870),(1331,788222854663643278),(1332,14698438810),(1333,1693488158186602552),(1334,113810124955694),(1335,1058466323049865370),(1336,1693481561116835896),(1337,95667175825457),(1338,11806461196059701379097),(1340,972895730905194646),(1341,1094495120404332698),(1342,73450729886136376067539078),(1343,1040449725315760270),(1344,118211594215559),(1345,8412710711340798935190),(1346,113813010899103),(1347,113813010833543),(1348,87420771614784),(1350,118211594494102),(1351,968389382498336903),(1352,968389382498336832),(1353,819740898450939932),(1354,68916926151810173283926151),(1355,13872496542762007986201),(1356,31435871654542306642878486),(1357,1693488158186733624),(1358,71032730763036967359168671),(1359,8486326530506415587462),(1360,3288653839),(1361,1094477526070509718),(1363,1094477526070542490),(1364,1094495120471548054),(1365,129207314784410),(1366,8412683683694915035271),(1367,1094498968963555482),(1368,129207314800838),(1369,12986944727638752886809),(1370,36572404367797585294180384),(1371,19647110851799450076315670),(1372,932345188155777078),(1373,118211660873787),(1374,26599578134303431016529942),(1375,120410617782426),(1376,10551929440923711389721),(1377,1094498968359362743),(1378,8634067138824709456076),(1379,16926990841650492131688462),(1380,134156727500883),(1381,986391685037965471),(1382,71032767710572707816292511),(1383,68916704768358342830153928),(1384,1040449725517127830),(1385,1094490172064940138),(1386,129207784661197),(1387,129207784562893),(1388,96721223694094330923253792),(1389,1058466323519627465),(1390,968361341394993287),(1391,11806461178465904492561),(1392,1099011914909311159),(1393,11437373169657520209951),(1394,26296202859679909463449626),(1395,118761685926023),(1396,26599578080272879938953242),(1397,86744892178370621763682336),(1398,972895730905047175),(1399,119859251167286),(1400,11806208971389213605905),(1401,133605831123154),(1402,100062068334646),(1403,1585386372356341792),(1404,13893189767),(1405,128657490976847),(1406,117657945710681),(1408,10551929453568162258970),(1409,289712427268365160154757873716),(1410,13208413754460270772294),(1411,824256049930616982),(1412,542278793642921171429886263318),(1414,8560329705974331457736),(1415,1040455772629491847),(1416,127008761307271),(1418,1058466873409683661),(1419,57124143269711187126960142),(1420,36573843362462369485094944),(1421,113812742332551),(1422,1040450275608510671),(1423,113261912268854),(1424,36574286084320138514137113),(1425,10551893412126692425745),(1427,120960977158227),(1429,1040449725516734599),(1430,129207783759947),(1432,12618009843415447429145),(1433,106664440488106),(1434,2271889873848535090615370587144226),(1435,968361891486376071),(1436,927841586380546102),(1439,932345738918355079),(1440,87971601694743),(1441,708168201471936029885886365727),(1442,120960976576587),(1443,10552235715936553009183),(1444,7158183480144327598234),(1445,118211594018951),(1446,127558852821031),(1447,108202661326189092844003375),(1448,931039717331005828323848421448),(1449,1026942224498704541),(1451,12214460470),(1452,824258249557745814),(1453,1441249191900151840),(1454,133605830877365),(1455,133605831139541),(1456,972895730301067417),(1457,133605830860978),(1458,846853145309220565352855535686),(1459,130305953980587),(1460,247616118703174372530829410332),(1461,1040449725516685447),(1462,7564079388915934544008),(1463,1445708812874612768),(1464,8670992143371077992590),(1465,932341341542989959),(1467,153824246800682805358604214570015801966618),(1468,1002758937318736161087940681743),(1469,127008761258150),(1470,113647550331341190040584248),(1471,8966113030801762697370),(1472,986391685037965469),(1473,1040450275608019079),(1474,133053592027315),(1475,1089973926376063130),(1476,11437508310082001494038),(1477,113812943462415),(1478,123616354638624696635285538),(1482,1094477526137757862),(1483,289712427268365146958739079202),(1484,1040450275608092807),(1485,972895730300870791),(1486,972895730502393991),(1487,8560329705972183711912),(1489,1040450275608289415),(1491,14462706746241732370438),(1494,127008761233513),(1495,65288746528717261354746001),(1496,1094503914618151085),(1497,10551785325185745502233),(1498,118211594469399),(1499,1094478076094898330),(1500,10201276503),(1501,7158183480144327598237),(1502,13097638680886774136866),(1503,963857741700538454),(1504,932332544577454225),(1505,963869287847886937),(1506,1058466323519676623),(1508,71032804635587153480974530),(1509,1058470170803519662),(1510,118761685901447),(1511,113809185431598),(1512,569517707961641409315949715604),(1513,127007486197961),(1514,1058472920723677391),(1515,1062970472500002995),(1516,12215058489),(1517,1058448728716075162),(1519,121510666248348),(1520,123616834470152191827386402),(1521,10551929453568162258958),(1522,1094503917571096746),(1523,842269349196734606),(1524,13893156879),(1525,1026942225639629000),(1526,122105197422654854925770786),(1527,1058459725644292241),(1528,986403780672577695),(1529,102816485294234),(1530,120409073991837),(1531,1040428282691272873),(1532,133605831155925),(1534,1058449279075868826),(1535,1094503917571219669),(1536,8486322025257252274310),(1537,896312544523829383),(1539,113812742463647),(1540,1932165742687092768),(1541,8670987648019868508330),(1542,8670987648019868377263),(1543,10551947455322220896270),(1544,69823878784447326914666650),(1545,1819518578539003956),(1546,222109201236019),(1547,133053390503966),(1548,968387732895309959),(1549,118211392708743),(1550,8412701701392093954202),(1551,8412701705241055789210),(1552,133605495554226),(1553,972895730301157543),(1554,571996609764109550677863374870),(1555,7600878300365559554063),(1556,986404330764026011),(1558,1094498968359354550),(1559,8486470663288824971407),(1560,8486470663288824971398),(1562,1687696),(1563,1094498968963571890),(1564,708186330525489717430808944659),(1565,8966135553749580988598),(1566,828762948495392865),(1567,106664373108870),(1568,968387731083485319),(1571,1040450275608486082),(1572,113811198828678),(1573,127007485845639),(1574,1058456975590146147),(1575,1040455773166624934),(1576,601708682971479263127449272524),(1577,69823804979453883109982342),(1578,1058470171944542378),(1579,8338914723445974548586),(1580,11031603344631304355874),(1581,279794095952418218034696757270),(1583,113260301500449),(1584,977399330801049742),(1585,19647258394225192691089440),(1586,1044962121573064870),(1587,128107534688406),(1589,8080642289818387308694),(1590,127008760782983),(1591,1040450275608436886),(1592,57128054056024804384047118),(1593,120410080534685),(1594,1040455769877831815),(1595,873799495061913759),(1596,133055739773139),(1597,1035927976296177703),(1598,73450656243286815922471066),(1599,981872140210069594),(1600,74051170959814380025741344),(1601,56524034363536096271450254),(1602,129207784546474),(1603,113257281757248),(1604,13825351744),(1605,79172354187343),(1606,9664593999),(1607,927828394320977935),(1608,7583948864),(1609,10551893420373096783894),(1610,6510207040),(1611,12617969311018801094687),(1612,1687616),(1613,113809185431582),(1614,86869002543134),(1615,113260301787166),(1616,125907906732129),(1617,13825916982),(1618,126450683093071),(1619,7600896314770914394139),(1620,837756402579406875),(1621,1058448728514699406),(1622,13825720350),(1623,26296202859679909463449614),(1624,113260301656094),(1625,100953792367898544210264078),(1626,86441406191725022686732313),(1628,111228775972070390909116463),(1629,927828388952268815),(1631,16241868896),(1632,986391134678106271),(1633,788217906391621767),(1634,8993382479),(1635,10603847710),(1636,927843785403801658),(1637,87421443252359),(1638,98967590600768),(1639,6899893027719043416128),(1640,1179712),(1641,824256600088977543),(1642,788217355561607201),(1643,532370741000900062143799582873),(1644,36574286124867380446691360),(1645,8486434611399444652175),(1646,12416606375),(1647,8523328107792261324935),(1648,824254950418817166),(1649,1094503917571063974),(1650,1035945575864393792),(1651,1094503917638443174),(1652,9664471104),(1653,102816753819818),(1654,981871590655082529),(1655,968374537145409671),(1656,127008760971335),(1657,1896150141418274872),(1659,121510666354899),(1660,837765749569536142),(1661,8053710865),(1662,1026919682631098536),(1663,788217356300238983),(1664,833262149740863630),(1665,702640714291093532),(1666,85771571437596),(1667,927827292729384988),(1669,119860592648282),(1670,981868288160776281),(1671,747805852612901954708832616486),(1672,981886983817895994),(1673,8633950027639795433606),(1674,13825220672),(1675,6494015114102747308174),(1676,1053962723422486682),(1677,968370137823658119),(1680,8377647825138995449960361045000223),(1681,968374535937319057),(1682,986391685037899935),(1684,8929070911222122463386),(1686,54103894832584708849975328),(1687,7600878270131204579382),(1688,102816485359786),(1689,8117346603139205382289),(1690,1058470170803527855),(1693,121510397894811),(1694,7969961829223346978968),(1695,792729753027223687),(1696,788223404620783751),(1697,1040432681274515591),(1698,96768768532615),(1699,130307833036971),(1700,13577348635934797389872),(1701,111225640025577860217970735),(1703,1950155949793017888),(1704,990912328639144093),(1705,65289853522512868277403784),(1706,1094503917571219657),(1707,15638044840),(1708,8523413676186255278230),(1709,14362542169),(1710,1040449724778528798),(1711,7896134288640320413774),(1712,100615381368918),(1714,86867928801313),(1716,702614872478982169),(1717,788221754682163278),(1718,15705350362),(1720,7933045816481526669465),(1722,120406858768467),(1723,927827294809759772),(1724,842260552030011537),(1725,101167351849095),(1726,127008760987814),(1727,79172891189327),(1728,126451421331535),(1729,126457662546022),(1730,824246703410593945),(1731,8707921672960638042284),(1732,873799495061987487),(1733,289712426013869455805281026054),(1736,1053968764226060393),(1737,98967590600824),(1738,129207314800775),(1739,968375087236792473),(1740,124806650757288),(1741,8412557571359201657000),(1742,13872496542763753201720),(1743,1058452577610760367),(1744,1099011914909573335),(1745,1094495120471548039),(1746,123615100178952994481725446),(1747,120410080764061),(1749,1072111387911702669827462397966),(1750,31074314831330990329219108196030078990),(1753,1094477526137757831),(1754,68915671629080378624761991),(1755,71031550081329411241730190),(1756,1044962121572728967),(1757,8634121186418619629703),(1758,12618036865013211848726),(1760,1040432681274720431),(1762,69823804974949733793865862),(1763,968375087236694151),(1764,8486430102296889712670),(1765,4464580488031405129753),(1766,8375664084311025746090),(1767,128657491869774),(1768,102816485359770),(1769,118208171532312),(1771,19647258430254539801411598),(1772,1053941280395296874),(1773,23878683284360327426474001),(1774,927840490828922958),(1775,8486430115490425069607),(1776,4316911943906366947368),(1778,15704998003),(1780,118761685925911),(1781,98967590600800),(1782,8486186877128538316823),(1783,69518842685763405895426071),(1784,1035927977906790439),(1785,8966144560948835467414),(1786,1094502817254269082),(1787,12322780866295170981919),(1788,100949106358957323512569887),(1789,11437373169657520111647),(1790,3367548648892260790728930442054176270729756678),(1791,819734301381173264),(1792,8053858383),(1793,102258474164279),(1794,106664977424518),(1795,6899798441129268748321),(1796,981870488190181403),(1797,113647623771502378138214455),(1798,4929190097820775491742683230421134),(1799,123314123386407213708361757),(1800,16617317571321613030285861654378921990),(1801,206716307021912),(1802,100616455241785),(1803,73449143452635238231269527),(1804,8043744286519219970071),(1805,37887460552264118936831550390198853646),(1806,11843201539279130247199),(1807,960671696029296936800586317853),(1808,240186664156269352916145717279),(1809,8596943934656338837640),(1810,6863008500583537827867),(1811,55617266144289887205113992),(1812,8117382631936224346265),(1813,282270278483854357868694290438),(1815,85771571437601),(1816,113262180704314),(1817,128658095661223),(1818,113643491624268673533354039),(1819,15705260144),(1820,13208332681419566997542),(1821,5903674260600472608880),(1823,927841584031473721),(1824,85768417173532),(1825,98967590600816),(1826,11806735945873540644896),(1827,1860035030454779926),(1828,113258691174497),(1829,534845109737661303627906728072),(1830,65288783422209257534333078),(1831,120410617389210),(1832,647232),(1833,12483190848),(1834,1026919682966642856),(1835,1053944579467083944),(1838,128656686399566),(1840,13872987473606244515896),(1841,15704998008),(1842,128655343992862),(1843,15705260152),(1844,126458467803238),(1845,128658297274470),(1846,73450656238788712510881960),(1847,128655344189494),(1848,13624483974),(1852,711652310518341665),(1853,119859250921496),(1855,981883686357368922),(1856,1035889492785487943),(1857,927825092632322126),(1858,12987435652984156684320),(1859,837753100084912186),(1861,702645112270495777),(1864,12618505269611430862870),(1865,113262180851809),(1866,15704998000),(1867,255042247670909137507758366745),(1870,128658297012326),(1871,8523418197380820164758),(1872,1058466322848464911),(1873,8966158069548157657238),(1874,119310770569368),(1875,124808999657623),(1876,8523368657784717983878),(1877,1026919682631073959),(1878,981897980947603553),(1879,118211661480048),(1880,968390482211307670),(1882,1035941171577012321),(1883,56826413405898192911548474),(1884,1040455771018895529),(1885,15975389310328250949664),(1886,1058470170803585158),(1887,111612779749510),(1888,108861315989601),(1889,1040438178900009119),(1890,824246703410520199),(1891,1094495120403849351),(1892,1099011915513651410),(1893,1035914782559707169),(1894,873798944500736151),(1895,8043483056850581823504),(1896,1067478468093370536),(1897,1884256),(1898,1058466322848006215),(1899,128655343943704),(1900,119859250855952),(1901,1697973063901700118),(1902,14630674528),(1904,8634040080387332194393),(1905,1040455771018879144),(1906,8486466127797655748697),(1907,1040432681274704047),(1908,12483190896),(1909,14362214489),(1910,128656686399601),(1911,117660227149882),(1912,15704260667),(1913,15704997984),(1914,13208765039629923311714),(1915,12483125344),(1917,68915671633582329186009230),(1918,299615645461891771488432029721),(1919,69518843041588461676388384),(1920,113262180851790),(1922,837753100084658209),(1924,86870411976737),(1925,788217356233130129),(1926,14497276099),(1927,14630608960),(1928,14631256128),(1929,14631256198),(1930,564566854535812134930235277466),(1931,873801142785794205),(1932,463043377573595008880301309966),(1935,8670987649120252543110),(1936,120410079993939),(1937,15704998022),(1938,702635215658950689),(1940,3204997087722713151561456230334494),(1941,106664910119046),(1942,34154552733070276633559054),(1943,13577312604388730609711),(1945,85769423691809),(1946,8080547705979137163423),(1948,968370137823649937),(1949,127008761200774),(1950,127007486132383),(1951,932333094467477624),(1952,116561924391024),(1953,133603750527158),(1954,15772459210),(1955,65289816399338940839149704),(1956,1044962122311065646),(1957,118761685377159),(1958,128657491476510),(1959,128649974259743),(1960,981871586695659553),(1961,1053921484755968033),(1962,128653464518689),(1963,113260301656097),(1964,106664507588742),(1966,128653061865505),(1967,968380584526340247),(1968,12482895930),(1969,73671641407513),(1970,119857371365409),(1971,983119),(1972,8053989455),(1973,8412683683695116361863),(1974,127008962429102),(1975,10469629980),(1976,16926990787607296603275286),(1978,86869472190497),(1979,8117553796211801309340),(1980,981870487184031777),(1981,11806425149670160793647),(1983,73450656103665879947215002),(1984,1040428282691068039),(1985,8633859946850014077069),(1987,8965991421517195829382),(1988,13825949754),(1989,1040455773166362759),(1990,106665245892742),(1991,7932942212247137140871),(1992,819741997962543137),(1993,31074314910561873258641492229551808526),(1994,1035927977369919527),(1995,14631420090),(1996,279798327561762279809043578897),(1998,15705260111),(2000,1053928081825996833),(2001,7637825843261500375206),(2004,71032878246906568029356166),(2005,846824436014648203379881992214),(2006,118208171532352),(2007,26297162157915291007500302),(2008,1950076232918056974),(2009,68915929865478614002499726),(2010,102815948423322),(2011,819738700904136727),(2012,792352656692724705340707766304),(2013,113261912113209),(2015,102816283967645),(2017,10551893420373029634070),(2018,534843295611012576391082418311),(2019,13087154255),(2020,12148154542),(2021,279798327561762288056119066655),(2023,1058466322848145553),(2024,2312442301262406305528384630046738),(2025,1040445325121503367),(2026,4949509651067026421044859769364655),(2027,8296213649545309759541139105619982),(2028,8633923006042299809964),(2029,1288108110657085466),(2030,123323051700608133906350132),(2032,100615985487984),(2033,11142342363015744405542),(2034,4462672393109938779050617539387414),(2035,63774084003459423694700569),(2036,279794096099992167325771186190),(2037,23878683279857277890461727),(2039,34155069282443334821085215),(2040,1288112508703596570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10664398ee108dd 0x1e1a22ac6cf0cc1 0x39436444978672 0x190c46781530eda) (w 0x2a8c0c180bd06ca 0xbfc18d820f0e42 0x143600c8aa70216 0x14345ca81e908a9)) (q (w 0xd644108dd90e8e 0xfb400c849706ae 0xd5c6ec4455868e 0xfb400c8b9503c2) (w 0x9546ec449788aa 0x1eac0f68d0104d6 0x6419c84970d92 0x1062135c45507da))) (q (q (w 0x16144cc88cd0852 0x3b841b2898b0c86 0x208445b872102f2 0xbfc18d876d0282) (w 0x8bc70b8dd91d9a 0x9ac1698aa7017a 0x211c00c834708aa 0x3f9c706426b87da)) (q (w 0x3b843b687ab02f2 0x1c84766887710e6 0x20845518141116e 0x4e46ec81e10636) (w 0xfb4423889d045e 0x9ac5db810b12b6 0x37c19141398032 0x186a0a0c01910ee)))) (q (q (q (w 0x1df403782651e9e 0x74417f82231042 0x70c4ad81411546 0x9ac09c86e71fb2) (w 0xc8a22ac01907da 0x7cc367871919ae 0x11543b6812710e2 0x2edc1f681411546)) (q (w 0x256c09c8fd90386 0x21da09cc01904d6 0x6413581391b66 0x276c0d98ac28273) (w 0x36cc5ca82f70032 0x33b446941418032 0x234a135c763102e 0x1a2c34d878102e6))) (q (q (w 0xd1c19289b70f2a 0x209441343ed8216 0xd943888815110e 0x17e4467867b0c86) (w 0x166222ac2ff02a6 0x12444cc88f11f56 0xd943b986430c8e 0x115438387610eb2)) (q (w 0x641a382ff02de 0x37c07283590282 0x2a9c08583ed01d6 0x4e42d2801912b6) (w 0x115605e814105fe 0x27442df8d570ab1 0x2d8c11c86cf1faa 0x7140e481cd0b1e))))) (q (q (q (q (w 0x3bea24bc0190d3a 0x143613882151016 0x1eac0a082ef0472 0x3ac19c84970032) (w 0x37c0a0894d08aa 0x15862828ed0892f 0x28343c3824f0a19 0x643d58497176e)) (q (w 0x21c422a814105de 0x33f2127c4550032 0x60c3e842ef9016 0x21a41fb88171112) (w 0x15cc2de8a390e7a 0xd641a380190b0a 0x1244723864288ab 0x205c444818306ca))) (q (q (w 0x125e39e886907ee 0x36b2286c46b0645 0x148c474459180de 0x16443b9876b0ede) (w 0x93412884691ca2 0x1b9c1ab895b0446 0x7b40f980230016 0x141c0d6877d0f56)) (q (w 0x15f423583790b0a 0x74417f8e331586 0x641278aa3041e 0xd5c73f44698282) (w 0x14322c8c95b19d6 0x1644719871919ae 0xb4c1078469024e 0x16940a0824f1546)))) (q (q (q (w 0x208209cc0190272 0x2a5a0a0c7f30b4e 0x93e2c285831db6 0x20243ff81910591) (w 0xb22234c7f51002 0x211445988911eba 0x1b9c23485a71136 0x1d4c05e855f03de)) (q (w 0x36c76b814101d2 0x6417a8e6305ee 0x93c2be44698272 0xc5c23486cf049f) (w 0x7476b8e630ea6 0xbdc05e80e901b6 0x11a609c80190282 0x2d8c0af883d0d9d))) (q (q (w 0x143610783230b1e 0x164607a84690032 0x93c2c8884305f9 0x164417e80e9003a) (w 0x93e23482ff0032 0x11a400c850d05f9 0x3a43a9824e8a1b 0x4e407a850d017a)) (q (w 0x122c7788eee849f 0x2b9c4da450d803a 0x64243850d0876 0x1b3a2c8c0db139e) (w 0x178e61b843b1d3e 0x184e00c8e330b05 0x16642c28e330af9 0x11a417f89990d96)))))) (q (q (q (q (q (w 0x3b5c06d82fd0b22 0x191600c8139049e 0x36c17e81f31e55 0x336c614816a8e03) (w 0x1c0474e83971cba 0x10a4322846d0726 0x178c00e861306f2 0xc6c06d82fd0b22)) (q (w 0x644e7824f1dae 0x4e473184690272 0x1dec3fa85c6849f 0xcac02480130262) (w 0x55c61c80fb01f2 0x19344a185ed06ca 0x5e455e846f0d02 0x1dec2e34469818a))) (q (q (w 0xcac02480130262 0x55c61c80fb01f2 0x1b4c4a185ed02a6 0x161473185991316) (w 0x11a421483710afe 0x273c2538019018a 0x4e41278e6502f2 0x83c75382fc8b23)) (q (w 0x10ec2bf82d70646 0x5042c8801d186e 0x4e476b89cf0032 0x368c0d945c785fe) (w 0x273c00c8613986e 0x121c3a986458272 0x16422e3c1390b8e 0x3b5c4178753062e)))) (q (q (q (w 0x164609c81411cc6 0x3b9c37385f51d29 0x1b4c326836904ea 0x15fc24385850b32) (w 0x30dc21d86450d9e 0x5040bc83170b22 0x39944e780191cc6 0x171c09c8ed7049e)) (q (w 0x163421c857e8b23 0x98c14082288b8f 0x3afc203422984ca 0x191602d806f1cba) (w 0x10a40858e4f12f5 0x175c237815902ae 0x8a430e86210cf6 0x2f4417850d0c8a))) (q (q (w 0x365c0e8802d0a2a 0x93c73282f505ee 0x273c2c881411cc6 0x1b3c6e086e70272) (w 0x3d3c0c08ef68453 0x169c37e42f58282 0x3f6c20245158dd6 0x12ec562810b073e)) (q (w 0x1c0671982fc8c8b 0xdec38080df037d 0x164418d83191cae 0x3bca114c1390452) (w 0x164466989a50346 0x2eb42ca47018272 0x104474a470b8d96 0x16623b0c1391de6))))) (q (q (q (q (w 0x79c0fc47639262 0x1c0417e81ad03e6 0xde405e87611cba 0x4e400c82290b06) (w 0x2664365876283f3 0x1614731850d08de 0x20bc2c184290afa 0x644e78229186e)) (q (w 0x55a380c1f90272 0x42c4a18c1117d2 0x68c2378abd0d02 0x398c4e78ef30a1a) (w 0x3d223b0c0df105e 0x1c2c64983b10792 0x11bc34089991286 0x3974779850d0346))) (q (q (w 0x37c4178e630ec2 0x93c73281f90e02 0x273c61b85c70b22 0x15f428385850272) (w 0x6411485830852 0x4e41278e6505ea 0x7e66658f228273 0x8a639885a70e8d)) (q (w 0x14540c281f91dad 0x6160ba8e650312 0x62602a8bc107c5 0x24c14880731eb1) (w 0x395c02181890136 0x48c6398d331c52 0x26140b682f51cca 0x273c0c2822909b2)))) (q (q (q (w 0x14540c98140830b 0x6440a04185830a 0x61677981851dae 0x6ba0c4c3591701) (w 0x49c1a28a690bb2 0x6140b6818912f6 0x3de42d28fa083f3 0x3d442d28f54849f)) (q (w 0x61436f824f0276 0x332c364418583f2 0xb7e07a82de83f3 0x3daa17acf0d1845) (w 0x66409e43b1870a 0xf260bc8a3a827b 0x85a1f1c527177d 0xe3c45e421782fa))) (q (q (w 0x149e1ba8f14871f 0x2cd20e7c1cf1f65 0x66c7e2459189f6 0x17fe0bd85fe8e03) (w 0x142216c3710859 0x2b2c06040518306 0xa8615082f28183 0xb22179cfef16ed)) (q (w 0xe241d842c98932 0x5f60be8f988763 0x1b3a15ac3cb0569 0x10ec61b8485075e) (w 0x2c040a9801d017a 0x3f92385c1850032 0x121c53547618106 0x1d8e21d8da30afe))))))) (q (q (q (q (q (q (w 0x142c29684110735 0x193c21980ad05d2 0xdf44d686ad0cea 0x139426684470cb2) (w 0x37842cc44338776 0x1ee454b452d88de 0x6420c87210852 0x12ea33ac8b708ce)) (q (w 0x362a2dec33f0b7a 0x37ec5718599002a 0x1bc37346ad8092 0xe5c02f81328e43) (w 0x1db606c8cfe80bf 0xd9466782910341 0x356c23786810c9a 0x3744233818504e2))) (q (q (w 0x4e45ec8347068a 0x16c42bf8429067e 0x59c19f813b0032 0x1eb60b5802d017a) (w 0x3c23e0cf0f1041 0x5ac09c84670f5a 0x6cc1bc85808f5b 0x1f044c58585035e)) (q (w 0x641fb8e670922 0x2f641a28347030a 0x6ba2c0c33f0272 0x1eb403f858114d2) (w 0x2842944581868a 0x3e417282bd08a6 0x124406383110c7a 0x1b2c34086350bda)))) (q (q (q (w 0x86417745299332 0x7c428e858f04e2 0x1b24455857f00fe 0x163c73647ad8032) (w 0x1fc2bf84f10432 0x26dc0f8851f0a3a 0x1eb42d2887f1102 0x10a46038dcf072e)) (q (w 0x14a4238846f0726 0x157c1178e670922 0x642338325030a 0x4e4093820b018e) (w 0x1f462d286c88f5b 0x744139807f07da 0xd94321898705ce 0xcf43e083470612))) (q (q (w 0xfdc10580c70f5a 0x61409c8581024e 0x1a4455986de87db 0x106433a84a90da2) (w 0x169473383110a52 0x119c0c280190abe 0x4e410580c7064a 0xd404a441987ee)) (q (w 0x17b452580fb0dee 0x16142cc86d30c9a 0x1f0421480c10afe 0x1244188852908de) (w 0x93411c82511cce 0x61400c855f0672 0x31c1f686e7064a 0x10641fb81390416))))) (q (q (q (q (w 0x11545648496806b 0xc241a3813b0032 0x4e410583f70f82 0x106401a833d0e32) (w 0x82c06384670032 0xfb43c383f70272 0x3061ab8238806b 0x8e60938acb068a)) (q (w 0x6ba01ac3ed006a 0x29a41a282390eda 0x1b7a11cc035024e 0x3c2c11c89bf149a) (w 0x1f444db4251806a 0xda41468e3687db 0x131c27286950c9a 0x6142d287470dfa))) (q (q (w 0x399c09c820b0616 0xe2c2ac85be851b 0x642bf843d1a76 0x133420f89e88833) (w 0x33f41a8834f0996 0x16142c7898b19b2 0x21f439e86f70832 0xa3443f87931062)) (q (w 0x1b7c3e0848b0616 0x61478582510672 0x82c01a813b08ce 0x641178e670272) (w 0x3643e842518472 0x8e401a825118fe 0x37642d28e7e84a3 0xd5c1aa807f14ca)))) (q (q (q (w 0x9441a2833d07da 0x30606082518472 0x9bc20980811b9d 0xa3437b827f1496) (w 0x82c09d81850916 0xfb466586e70272 0x399c01a8251067e 0x1f0411c86df0472)) (q (w 0x30611182390182 0x3f62137c5a51155 0x14720e4c1c906aa 0x5740158a23043a) (w 0x1b3c0f580350276 0x2c23382390e32 0x9440e48019135e 0xd141f6833d06ae))) (q (q (w 0x2bec6e7415d8182 0xcc36f83ad051b 0x1b3c01e81eb02ba 0x644d787190016) (w 0x8e412881c908ce 0xfb406c833d06ae 0xd601a80c1068a 0x1762060c12313e1)) (q (w 0x108c74a415d8246 0xd466585151de6 0x14409182288393 0x130432685ed0976) (w 0x1e7466c86d30852 0xc2406389cf152e 0xd9419382e480a3 0x1a04294864d0c6a)))))) (q (q (q (q (q (w 0x16142bf842908de 0x398c3a98ef300a2 0x72476b80c70612 0x119c0c280190abe) (w 0x14609c80351cde 0xefc0dd87f50cb1 0xc9c15d83e9089e 0x16642cd81a503fe)) (q (w 0xb9c17284e51c26 0x266431a868d0d96 0x91c245846f0d02 0x226c2d388008393) (w 0xd940e483688473 0xc2c23786810c9a 0x169c3fa41c98916 0x2c0a20cc84504a3))) (q (q (w 0x13941dc83e9089e 0x23c4348846d0b32 0x190c323864b1332 0x144791441f8916) (w 0xd601a8141006a 0x211a028c48b19b1 0x11a221ec8330b4a 0x72477944558922)) (q (w 0x399406981850852 0x50409c8e6f006a 0x11a6233850c8393 0x5c0d282bb1429) (w 0x91c0ff80ab0092 0xb9c1728c9708e2 0x26641b48b0117c6 0x1b2c32689430c6a)))) (q (q (q (w 0x11a44c585990da6 0xc2c0e4857f0b0a 0x106411c81850032 0xd473280d30282) (w 0x2ae73181391cde 0x7261ab83551b31 0x4cc381805b14cd 0x6ca02fc39700be)) (q (w 0x16c037886713ce 0xeb44f64419817e 0x1b9c35988c108d3 0x15f445d86cf0832) (w 0x1dcc0558185112e 0x125e00c8827006a 0x17c2398cf11161 0x78c2fc88670cf6))) (q (q (w 0x12dc6c98b010ec2 0xcf419f822f0216 0x34c21485b10b5e 0x17e35985730b1e) (w 0x41c1a1813f0175 0x28cc1118357020a 0x264c2f78eab063a 0x7440f589db0046)) (q (w 0x22c428f81f500de 0x1bc0998393072e 0x34c41388a90852 0x2be209fc6e70fe2) (w 0xcfc3598343896e 0x17c09f88670b62 0x10e424b858f0ae6 0x121c3b987f11cce))))) (q (q (q (q (w 0xd40c281390032 0xe84359405f8156 0x219c4c084050722 0x283a09fc8a91926) (w 0x1acc6c983471392 0x1b9c5318dd1067e 0x250c5f1805b027e 0x2af4340810b0c9a)) (q (w 0x399c0698c970872 0x643b987f1104e 0x2ac01a81850272 0x17e02f842906f2) (w 0x2af4326810b145d 0x4fe64b80d30d02 0xe1456289570359 0x160c367851d078e))) (q (q (w 0x16bc1e383cb0032 0x8821e3c8531cce 0x106437343cb807a 0x6140d988bb08d2) (w 0x219c00c85830d9e 0x1dcc41380ab1ece 0x1d9202fc05f006a 0x122c77588190c12)) (q (w 0xc2c57a441988ce 0x17c09c84979356 0x156609c89ab192a 0x16422c0ca570ea9) (w 0x16641b283c30576 0xa0447886430b2e 0x17e446781a504ee 0x324c4c989d9195e)))) (q (q (q (w 0x6ca2d7c0d300de 0x25d46cc82911f02 0x122c775817d0df2 0x1766069837b08ce) (w 0x1b4c19f8943168d 0x17644c58599068e 0x2d5c28485af0dce 0x4e42ac8cad1ca2)) (q (w 0x160c3678585030a 0x17c1fc857f0b1e 0x156600c80350156 0x1c922d7c2770b21) (w 0x34c6de45d992fe 0x1d863568be28ceb 0x11cc308839703b9 0x26642e681b71bf6))) (q (q (w 0x6a40548789130e 0xd1c1b28a610c86 0x124035810b067e 0xc946498be31602) (w 0x4e45ab40a981a6 0x190c5ad8f808f3b 0x5f446786f90f32 0x3bac44786e70152)) (q (w 0x13c20c8819106a 0x119c0c2855f0916 0x10a402f80ab006a 0x1e7406980190ab2) (w 0x1ab409f880e8153 0x250c31a86cb17c6 0x325c55e86811332 0x157c3ce80d30152)))))))) (q (q (q (q (q (q (q (w 0x2ac19281850032 0x331c2ac842900be 0x4e402f8497006a 0xc3c21940a99ca2) (w 0x174c34685990b2a 0x442fc88cf11e2 0x42c3c08b0115d2 0x354425d85850e66)) (q (w 0x6142af84290afe 0x34c40d880f094e 0x17c24581390fae 0x31f20bec0190156) (w 0x16c3c087cb1302 0x1a04085894317c6 0x640be8c97157a 0x34c408881d030a))) (q (q (w 0x2a440981390fae 0x5f602f88190916 0x266464b84291841 0x5f426087250d1a) (w 0x61400c88190916 0x5f609c87d700be 0x26a40c28b8b17c5 0x28c220cc4670272)) (q (w 0x31f43cc8419119e 0x2ac0be81851302 0x122c00c89851356 0xe6a20cc05f0272) (w 0x2b423944338a16 0x294415380ad8866 0x172432e86c70c4a 0xd440ff81bb0ba2)))) (q (q (q (w 0x190c1b283690576 0x233c00888f10cf6 0x3dc43cc873f0bf2 0x42c0928b0115ca) (w 0x26a44d580d30832 0x157c09c888b0f2e 0x2a41928467030a 0x17c247848b02fa)) (q (w 0x223442c80190156 0x1066054805f0916 0x218c2148aeb1685 0x4e43ee8e3f027e) (w 0x2a402f80ab030a 0x2c02219c41902fa 0x1614085859911ca 0x4fc214857f0976))) (q (q (w 0x17c05581850032 0xe4209fc41902fa 0x160c1ec86cf0c8a 0x26bc21989850972) (w 0x1fb457580190b8e 0x17c20c8139027e 0x1de220cc18502fa 0xd0e2d8833f0686)) (q (w 0x108c37484b50ef1 0xd0c2be86cf092f 0x4e409f87ed0832 0xd0e05580190866) (w 0xed455c84eb0ef1 0x1fb421184970dd2 0x26bc2e383430616 0x5f402f84670272))))) (q (q (q (q (w 0xd0e00c8433130a 0x5f402f830b027d 0x4fe09c83430fc6 0x1704142834f1c3d) (w 0x344065810f15be 0x2ae40ab81550dd2 0x1ddc3ec840300b6 0x12c461042858fca)) (q (w 0x1a543268943050a 0x1f743f1872f0e4a 0x17c0c281390032 0x1364260817d0152) (w 0x18d43b04285827e 0x2c2434088351286 0x34ec2588c97157a 0x16642c2857f0852))) (q (q (w 0x119c0c280190abe 0x34c09f80ab064a 0x17c0be82850616 0x12400b8e2a8687) (w 0x2c0457185f108e2 0x18d44cc836517c6 0x1b4c365864d1286 0x61400c855f0686)) (q (w 0x34c055832508ce 0x17c0be82850616 0x12400a8788802f 0x2c046fd8ae3069e) (w 0x250c31a836517c6 0x12c45bf43438c9a 0x2c0402d810b0806 0x2ac0c2801917c6)))) (q (q (q (w 0x2b21dac13f050a 0x189452882a70006 0x17442e4865d0d8e 0x7fc15d83510376) (w 0x37ec571836506d2 0x17e446785d30c86 0xed4056c30b01a6 0x1cfc1a186810da6)) (q (w 0x123c44588350f2e 0x642af80170916 0x2a40558325030a 0xa14185813f09b2) (w 0x1a5200bc05f02fa 0x216439c87250686 0xa1418580171052 0x5f409f84c109b2))) (q (q (w 0xc940c280190abe 0x5e054805f0156 0x142c1b2898d12cd 0x162c00d834f057a) (w 0x19cc362842916ca 0x19645b4857f0c9e 0x113c1df8585135a 0x1c942cd859907d2)) (q (w 0x157c34086950da6 0x2a425381850032 0x1d9c3ad87590eaa 0x4e401a80170b02) (w 0x109a09fc05f0916 0x2f842e8866f15e2 0x132c1f48e0f0c0e 0x5f420e876e82fb)))))) (q (q (q (q (q (w 0x1d9c3ad874f0e4a 0x142c36b896682fb 0xeec237801b019a 0x15fc3318fdd0852) (w 0x166410385850ba2 0x1a3c4cc88f10b36 0x641a7817d0d1a 0x1d3c3aa80ab064a)) (q (w 0x18d424580a90ece 0x19341b28369048e 0x5c2c08759027e 0x61409c803500be) (w 0x5c0c487290eca 0x14b200bc0ab006a 0x123c1a8801b83fe 0x190c056836506d2))) (q (q (w 0x3dc446786810da6 0x44c3cf834315ca 0xd4a09fc0d30616 0xda415d824703fe) (w 0x233c321836502fb 0x34c5728f711602 0x1d1c123c35911de 0x642af813f050b)) (q (w 0xc2c0558325030a 0x17c3e081390416 0x1e9401a80171e9a 0x4fe2d288451136) (w 0x2ac19281850509 0x3d3402f87c10616 0x4e400b820b006a 0xa162d2889b0f4a)))) (q (q (q (w 0x13241ea842f095d 0x14b431386db054e 0xd440ff86030376 0x190c1b28369069e) (w 0x233c34086870da6 0x1e7c1a18ae51ee2 0x211409f82850226 0x157c2d287a51136)) (q (w 0x2ac19281850032 0x34c02f87c10616 0x5c10580351e9a 0x2a846fd41138272) (w 0xa1624586de827f 0x1b9c4ba8dd11215 0x7f4144827b0dee 0x1f0418580ab030a))) (q (q (w 0xd47a680d300be 0x20cc43f81390416 0x1cf2144c0170226 0x2ac1928185048e) (w 0x3d3402f87c10616 0x1e4c09c820b006a 0x91e00b811310fa 0x190c4c382850d59)) (q (w 0x1b4c19f834706ca 0x44c41882470686 0x4e4105805f0616 0xd400b8f4d0f82) (w 0x157c0c280ab064a 0x14b2142c10b0032 0x190c247836506a2 0x32bc46780ad0512))))) (q (q (q (q (w 0x42c1428be313b2 0x2a443e879301a6 0xd0c3698681025e 0xc2c0898831048e) (w 0x1f0409c820b00be 0xc9401a80171e9a 0x642af81850156 0x123c00d8368850b)) (q (w 0xd4446780ad0c86 0x9ac5728f711602 0xd0c34086d3050a 0x21f40548247025e) (w 0x34c08987931062 0x82c3e0830b1e9a 0x2ac192805f002e 0x642af8139006a))) (q (q (w 0x139436f4017830a 0x1b1c21d858b089e 0x81c2c285d10afe 0x1a34365859b0b32) (w 0x6400b801d0abe 0x273a00dc18506d2 0x14243678c370f0a 0x183c171825d03ba)) (q (w 0x742af86010b96 0x39a201ac019002e 0x6436788ab186e 0x9c202fc017003a) (w 0x9ec3738e370bc6 0x33c02d80350516 0x54c0aa80bd0192 0x9d400d88cf130e)))) (q (q (q (w 0xda41a3834f06a2 0x5c00e818506ca 0x6e0a7812f0032 0x103426388311c21) (w 0x373c03286df09ca 0x15f421d86cf138a 0x33c02d85850afe 0x54c0aa85990192)) (q (w 0x192c46788f10d22 0x61400d86430c8e 0x6e00c8017003a 0x30dc01ac70b0365) (w 0x1b4c43e894300cb 0x6c44d8e130b4a 0x6e00c8017003a 0x273c4c5843b0f71))) (q (q (w 0x740c28325069a 0x6ca054c019002e 0x2f4055c485075e 0x1664369894302a6) (w 0x30dc2bf86cf0b0a 0x2a400d820b0876 0x4e400b801d030a 0x184c00e401b8032)) (q (w 0x772056c019002e 0x172c30785f50006 0xd3c1a886010b22 0xda427d83c3040e) (w 0x190c2cb82e506ca 0x17e446788f10ba6 0x1e3a089c1531ee2 0x37a4089424784ea))))))) (q (q (q (q (q (q (w 0x160c2c286cf0a12 0x740c2855f0afe 0x4e41058019002e 0x121c05689cf064a) (w 0x2e0c61f425d8036 0x373c03786e706f2 0x55405e805b138a 0x74056818502a6)) (q (w 0x2e9c171426b802e 0x16442e586010bea 0x33c27d83c3040e 0xda408985970192) (w 0x44e1b28351069e 0x3dc44b380c9054d 0x1b0c312860303fe 0x13fc225858b0d82))) (q (q (w 0xda41a783510226 0x23c42e9864306ca 0x142413585f9119e 0x82c0c280190abe) (w 0x2b44e783250272 0x44e12e801b090e 0x9762cb85231c6d 0x53c09783470f09)) (q (w 0x23c412e426b939e 0x61413583650c8e 0x1b3c2be858500be 0x6c24380ad0032) (w 0x175c032401b8226 0x259c2d286330f26 0x6a40d287770f4a 0x4e400b801d0036)))) (q (q (q (w 0x2dac0d9401b8032 0x82c21d8c370d9e 0x5c00e8bd90616 0x1212032c0190272) (w 0x772089c43b1aba 0x1804001860f0b26 0xb9c17281ff0b96 0xe3b3874f0c6a)) (q (w 0x1d5400180bd0225 0xe284855f1596 0x172a055c43b0155 0x3b5c0ff80f90142) (w 0x2f406e82e705ca 0x8e4732877b0156 0x18d41b480031cde 0xd3c1a8864d0bda))) (q (q (w 0x16644c586d3068e 0x1b3c24385850152 0x10ec61b80ad0afe 0x5c00e81850abe) (w 0x19400d80190272 0x2a659581b28007 0x2be4089c4111b9d 0x1b7c71b8d4707e2)) (q (w 0x24ca0eec9cf067a 0x16fc0718bdf17d6 0x26bc0d98b9903ba 0x7436780a90ae6) (w 0x2df2054c019002e 0x6cc5cc81eb090e 0x5c00e86cf00ca 0x7fc1d4811283ff))))) (q (q (q (q (w 0x7241b2864711e2 0x38dc36f80a9068e 0x7403281850d9e 0x28da054c9cf002e) (w 0x283a0ffcb99075e 0x1fc1b4800b04ea 0x1b4c373864d045e 0x17c291859711d2)) (q (w 0x38dc19e81af03fe 0x1944d781850b62 0x15f42c28b63139e 0x7400c858306f2) (w 0xc7a680a9002e 0xe032812f0036 0x6e3a385a50e79 0x6ca054c9cf0276))) (q (q (w 0x30dc36780ab01ce 0x6400b801d0152 0x39bc01a8e648153 0x4e400b801d186e) (w 0xd439740ab8032 0x250c05581890e52 0x121c2c285990da6 0x10ec61b80ad0afe)) (q (w 0x6409c8017003a 0xd600180a900ca 0x44a055c1dd0b7d 0x38dc36f80ab0b3a) (w 0x1b244e783590032 0xd4001801b0b4a 0xeac1f283fc8157 0x1b2405580e309ba)))) (q (q (q (w 0x6400b801d0b4a 0x2ae00180350036 0x174c321817d05c9 0x54c7b885f9119e) (w 0x38da097c0c30c76 0x16c4f5417d95d6 0x121c0be815503bb 0xfdc07083ab0906)) (q (w 0x2ac3c9887d025e 0x2a47a689cf064a 0x61403280030416 0x4e400b801d006a) (w 0xa4405b8e5482fb 0x2de0cd8091029a 0x50c02a890d0201 0xe419e833f016e))) (q (q (w 0x1bc37b86e70336 0x20cc0aa8b2300b6 0x97402f40b781c2 0x13c42be8f8b0b0a) (w 0x273c00c8017003a 0x1bdc20986de80bf 0x23c419e805f00ea 0x190c1b482750bf2)) (q (w 0x373c07180b7119e 0x21f409783f702fa 0x2ac10583250f26 0x2a47a6801b06b2) (w 0x26bc01a89cf0006 0x4e400b801d0032 0x38da05bc065030a 0x373c05b86e705e6)))))) (q (q (q (q (q (w 0x2ac3c9887d02fa 0x61400180a91e9a 0xd640558eb7006a 0xd44e783250036) (w 0xd63e080038006 0x23c43588bd90ec5 0x1c2c1d785f9090a 0x2b2c19e87590f02)) (q (w 0x30dc367837b0876 0x1f5c00c8017003a 0x16c40018139006a 0x5c00e843b0afe) (w 0xc0a080350032 0xcf46b884a48007 0x231c1e386b3075e 0x1b3c1bd857f015a))) (q (q (w 0x7421d8e63186e 0x15fc2d88019002e 0x6400b801d0876 0xe0018e67006b) (w 0x2a66298c6d1389 0x2ae4e788ef0005 0x273c001810b0f0d 0x1b3c4af81b2816f)) (q (w 0x14842bf857d08ea 0x121c4c5859b0b0a 0x191c4788017003a 0x2dc733806506ca) (w 0x2ac3e083470032 0x36ec330412f830a 0x3d2c0f1805f0432 0x191c478835505de)))) (q (q (q (w 0xd14733806506ca 0xd5c05b80030216 0x273c05587c1068e 0x7400c812f030a) (w 0x4bc78681af002e 0x5c00e89cf068a 0xd9202fc0030216 0x17b407c88190262)) (q (w 0x1b4c39f871d0c9a 0xd40c2859919b2 0x37cc05e84871c9e 0x29a448684bb0982) (w 0xc0858abf135e 0x10ec2bf8585015a 0x6400b801d00be 0x39bc1888ed680cb))) (q (q (w 0x15fc48680650b7a 0x2b401a8abf14d2 0xc085805f0876 0x4e400b801d135e) (w 0xabc4e740038032 0x18437f40358272 0x19678287fe80bf 0x1f82055c0eb037d)) (q (w 0x3e32056c71b0186 0x83458340b786b2 0x4c615c8788825f 0x4e60b6814912f5) (w 0x1dca0a1cf75104d 0x380c3ea414d8b02 0x208c18588ba82fb 0x3eec20881858fda))))) (q (q (q (q (w 0x1dac6ce877283ff 0x1dac79487728473 0x323c141896884bb 0x26e410a8b9484d7) (w 0x30c4c941e183c2 0xa2635b8764850b 0x1c5c4338e831df9 0x218a15dc85f10c6)) (q (w 0x11b2179c76f00de 0x313c73543a9872e 0x27f21dac1d103ae 0x2982137c1d704de) (w 0x2eec7a643bb8616 0x273c0b6824f0302 0x2c721e3c7c1087a 0xf1a1eac6cf0af2))) (q (q (w 0x93e4e7824f06b2 0x11f46e783d50769 0xc2c71b829b1f3a 0x399c157820b0f82) (w 0x273c00186df049e 0x27bc4b043c780ae 0x44c1eac003087a 0xf1c37386df1c6e)) (q (w 0x190c05e85c28227 0x1b3c2bc85f515a2 0x38dc73383b50616 0x82c14d83d50dce) (w 0x1b7c12787c1055e 0xa3402b89cf0006 0x9bc105428d8dbe 0x273c02b8003055e)))) (q (q (q (w 0x261c365892a84df 0x399c4b38ab50616 0xa343e0824f1c6e 0x82c36f8113090e) (w 0x273c02b829b055e 0x65c76241138006 0x12f463c84be851b 0x15242b0854e876b)) (q (w 0x18140188d6a878f 0xf96740886287ab 0xfc63f480d30ed5 0x10663fb85a3109d) (w 0x109e43f85a91005 0x11bc3f480c70e3d 0x61c37c44338752 0x61e717873f1032))) (q (q (w 0x40221ec17b1d2d 0x19224bc0390332 0x3c4473d819112b2 0x107e20f8364895f) (w 0xfc225fc0731869 0x11bc2368c971a5e 0x219a1f8c46d1b92 0x1326208885f1a92)) (q (w 0x13766a486a11609 0x13ae38383170ee5 0xbfc17b8d9701d2 0x9261de824889e3) (w 0xef61ac8db31f0d 0x7227dcdb314f9 0x142e243848b1b46 0x2a62296c35912f5))))))))) (q (q (q (q (q (q (q (q (w 0x56a2acc39701a6 0xb5408045619206 0xa6c00142d5820e 0x1ce41a688128ae7) (w 0x162e71287e08b03 0x1d222c9ccab0dcd 0x1cca2cac76f02e6 0x92427245bd862e)) (q (w 0x190c346836706ca 0xd342fb88cf0be6 0x16f62de87048493 0x8d41bd83770a9d) (w 0x11ba2e3cfb90b87 0x17464cc89870ad2 0x178e00c82ad0005 0xbc2f9cd591af9))) (q (q (w 0x11fa2fbc1f30a3e 0x2dea24dc4370936 0x13bc1d18d5505ea 0x1c740c587108c07) (w 0x60c39f460f8e0a 0x1f8c57287648307 0x9cc2ed8c008c27 0x2b6c1c84625810a)) (q (w 0x2f3c3764645978a 0x208c68a84231492 0x193e12d85a1102e 0x1594524805b0f8d) (w 0x287c68a85a1102e 0x114232ec2df0da6 0x5403186618782 0x54c07d80f905ce)))) (q (q (q (w 0x250c2f6863512d6 0x206c27283e90cba 0xb7c24c877f101e 0x23cc60a465d8186) (w 0x30e41728a1f1432 0x17b431a88f112d6 0x197434a868f1286 0xb7c061864f0dce)) (q (w 0x1c4424c877f101e 0xb7e5ec87d7104e 0x2a22327c0e10f01 0x1dc674465d9ca2) (w 0x2f6a337c8191932 0x19bc3c0467392c2 0x2ffc6aa83908d0f 0x3aac69f89608d43))) (q (q (w 0x2f9c13880030bc6 0x2cfc17646ad94a6 0x1df402b46b782da 0x1df400c46c187f2) (w 0xfe43be46c387f2 0x1b0e6ca86c28d8b 0x1b02126c24d07ad 0x122c23643d78d86)) (q (w 0x5b459f895c8d83 0x1b1e0138a0a8d87 0x1c7201ac03500ad 0x2b8402b46c99dfa) (w 0x2c6a36dc5070a02 0x19bc4f546f78756 0x2ab45b68c188e17 0x118401c80770756))))) (q (q (q (q (w 0x389a3a3c16d1d8a 0xe8424f47618632 0x25f45d780330172 0x1d8431f800b03ce) (w 0x1d1c59f897b08c2 0x5b436180770072 0xa54110463f81be 0x1dc04182948d87)) (q (w 0xf6c1ec80348e8f 0x71c0e58e568ec3 0xe4425b8af28ec7 0x1b7472b476798fa) (w 0x6400182ab055e 0x121c57687528f0b 0x191c478859b0ea7 0x3b5c18b81790bea))) (q (q (w 0x87463b8e650f0a 0x398c0a0800d0a42 0xabc72b81e71d2a 0x1e1600c80030556) (w 0x6400182af0ea5 0x1d4c35b87cc8ea7 0x398c0a08ed7062e 0x6400182af1d2a)) (q (w 0x1e1c18d83ca8f0f 0x1b9c3c289e51d3a 0xabc72b81e70baa 0xf2e00c80030556) (w 0x1b743c38a650dcd 0x8643a389e51d3a 0xaac11d8e570796 0x8ee00c8003055e)))) (q (q (q (w 0x166c0bc8ebb0da5 0x279476185211cca 0x1d4c18b87871d3a 0x504006894d1dae) (w 0x1b9c11d8e951cc6 0x6400182af0a56 0x14542118ef28797 0xc1578e9519be)) (q (w 0xf42295c3cb0032 0x1d9a01fc3a1007e 0x3401f8af90ec2 0x70c29a86cf006a) (w 0x8ec0e583cb0a56 0x251428a403f8032 0xe441d08ef30846 0x3a540068af90ec2))) (q (q (w 0xc157823b0396 0x1b3c00c803f17f2 0x2794490403f8a56 0x23ec48f85210a46) (w 0xf2e31f86b68477 0xc5c2488a5d0be9 0x14ae3b886e68a2b 0x338466982ab1ca9)) (q (w 0x1dc295892716e6 0x1b4c6a789268a57 0xc5c28a859b0dce 0xc4245852b1cf6) (w 0x306c2028921003a 0x108c76c8077096a 0x15c36383cb09c2 0x8ec78888fb123e)))))) (q (q (q (q (q (w 0x8ee1eb803f1b2a 0xf7c02b8ae1084d 0x8ec28085071e8a 0x2bf4590403f807e) (w 0xf2e0d9854e8477 0xf2c28ac4f9035d 0x1b1400c805707be 0x6ba295c03f07f2)) (q (w 0x1756295803f0832 0x26142d385b91251 0x3c4c0d786bb02be 0x16e6295803f0baa) (w 0x6cc35d85a718ad 0xfc2dc85d59e26 0x1014683452b8a56 0x341460d87388b73))) (q (q (w 0x1a6c31fc7490822 0x341425a87388d6f 0x183a362c7490822 0x61c4bd81911996) (w 0x1d4e573801c8e8f 0x1d861c9805b0265 0x1b823b3c02d18e9 0xa4468146e18132)) (q (w 0x1d0c13882731caa 0x1d4682477183da 0x2d7439f87710f0b 0x1cfa3b8c7490d36) (w 0x1a1439d47858f0a 0x1cbc1b4863f0c8e 0x148c39f87471526 0x341a31fc74d0e92)))) (q (q (q (w 0x8a42d4873d148e 0x27401886ad0e62 0x1d0c682863f04ea 0x1e1439f87490e6e) (w 0xa72342c69b0ee2 0x1a143a2829d83e2 0xa72342c69b0f0a 0x14ac683429d98da)) (q (w 0xa0434d873f0c7e 0x18fe3a486850dce 0x35f22f9c1f30be5 0xc72356c519043a) (w 0x1ab40f58cdd16c6 0x277416d857c863b 0x372c38281050176 0xe1c5c185210e76))) (q (q (w 0xc449a8a370a2e 0x1d343a181d10046 0x1d9c2f9831d0e5e 0xb6e34d863f0e8a) (w 0x17d420a816d0dc1 0x1cfa18ec6d30c9a 0x1ce439d831d1c6a 0xeb41d785210432)) (q (w 0x147c28c8d7d004a 0x17cc3978a9305b6 0x18fc3a28c6d0ece 0x1a6c3a686850dce) (w 0x14da012c7330e92 0x7ea10fc3cf043e 0x7ee01182110346 0x18d41b4813f17c5))))) (q (q (q (q (w 0x1a6a09fc64d1286 0x350c34d42db8d8a 0x1d3417f85bd1526 0x747a5869a863b) (w 0x1cfc3a684870916 0x1f345e78738879f 0x1a6c3a384111a0a 0x1ccc39f874d079e)) (q (w 0x1ca40398d04879f 0x1cbc3a3873b195e 0x15e4157869b1696 0x13bc00182290536) (w 0x1cfc01283cf0e8a 0x721e7c05b0e66 0x1cfc3a6848b0d6e 0x2c141c985b8882b))) (q (q (w 0x10542cd86cb1196 0x94273874d0a46 0x1cfa012c3cf0e7e 0x943a242db85b6) (w 0x35ec2dc402585b6 0x2a4c18e81a3071a 0x1cfc399802505fe 0x121c2458752804b)) (q (w 0x4fc3408c9685b7 0x960128748827f 0x1d2c18ec5a30e61 0x320c0b543cf804a) (w 0x1ce228cc07f03da 0xc7434d8f6f07ae 0x2da218ec0250e96 0x166c27283bf082e)))) (q (q (q (w 0x192c47886911432 0xa041b485a10c8e 0xf5c3a3869a87af 0x1cd43a0873f0e92) (w 0x1054012874b0e9a 0xc76399831d1526 0x21603c80851aed 0x1cc40938db702d5)) (q (w 0x1cdc02b80190b46 0x1cfc04280250e96 0x1ce2042c31d0e5a 0x6439f84111492) (w 0xc763a4802500ae 0x1cd43a083d70e91 0x1054012874b0e9a 0x25bc25e43d78e7e))) (q (q (w 0x42c5fe85b70822 0x642d0859f02aa 0x1d241e78aeb00ae 0x1d2c1eb872d0e7e) (w 0x1ccc20a874d004a 0xc7402d80850e52 0x2a4c6bd869a804b 0x1ccc18e802505fe)) (q (w 0x30b2012c08512f6 0x6ca042c1f508f2 0x28aa18ec9c50102 0x225a1e7c1b300fe) (w 0xf5e3f1871d1b96 0xa1220ac35912b5 0x29bc02b451f8622 0x365434b45b98032))))))) (q (q (q (q (q (q (w 0x295443280570032 0xe5c24584708b7b 0x16f62de88b88c7f 0x18122a9c3eb0aa5) (w 0xb9a342c02d004e 0x124434146978622 0x47e024811e8d07 0x1a6e0f681ef0345)) (q (w 0x101a35bc52b0565 0x1b161ef83ab0106 0x1b862fc867b1d21 0x1c1610c820d0a39) (w 0x370419e82551b99 0x1b9a394c1ef04da 0x338c2de472d8d0a 0x1c5478b84ae8e6b))) (q (q (w 0x183c38e8e7902da 0x5743844715894e 0x183c0b687150e36 0x16f20aec71d1cf2) (w 0x148c1eb460f986e 0x225c63d888f1126 0x1c8c06387ec87af 0x108c76784e48e13)) (q (w 0x37ec10182628e2b 0x187c2fc85d303a6 0x19ec33842038bf6 0x30bc0b546718c3a) (w 0x160e2c185bc8e37 0x15be21484e70ade 0x1aca39bca2d0d65 0xd5c6c9473b8106)))) (q (q (q (w 0xd045f9826d03c6 0x364c6a08d7e8e83 0x219c3a082551176 0x25845f983410e6e) (w 0x9ca3a0c853068a 0x33ec43347479502 0x1d4359474b8e06 0x42239dc73b0e96)) (q (w 0x42610f8537043a 0x876063815d1f6d 0x284229bc15d0e21 0x6a60d381a9034a) (w 0x218a3a5cd911165 0x27042de405f80be 0x10ee21d85bc8ea7 0x16f2155c2ab0b79))) (q (q (w 0x163c2de42ad855a 0x15f62be85bc8b1f 0x16f22bdc57b0b79 0x13bc2de457f8afe) (w 0x13d62af84f489df 0x16f22bac5750b79 0x157c15945798af2 0x11062af84408567)) (q (w 0x16f22c6c58d0b79 0x10dc2de459d8b3a 0x10e621c85bc886f 0x110a21fc55f087d) (w 0x15dc2de44438abe 0xabe15785bc8aef 0x13ca3b8ca7b0b79 0x2abc2de44f38abe))))) (q (q (q (q (w 0x1e1e55185bc8f0b 0x16f23c7cad30b79 0x1e8c2de479d96be 0x1e8e45f85bc8f3f) (w 0x16f23d2c9710b79 0x1f0c2de47ad97f2 0x1f0e61d85bc8f73 0x16f2168c2d10b79)) (q (w 0x157c69447d198fa 0x200e6d185bc8fdf 0x16f2405cda10b79 0x2b842de48159b66) (w 0x20964ad85bc903b 0x16f2417cb950b79 0x30b42de484796c6 0x13f627e85bc909f))) (q (q (w 0x16f2429caa90b79 0x37cc2de48579bea 0x11ae23585bc90c3 0x16f2432ca450b79) (w 0x2f942de47198e32 0x14ee29d85bc90d3 0x16f222cc55f08b1 0x3b242de486f9d46)) (q (w 0x21f62af8cbe90e7 0x265243fc8c70b79 0x157c15a48838abe 0x221e2af8c16856b) (w 0x16f2218c55f0861 0x24dc2de40e381c6 0x22567bf85bc9123 0x2e1244dcbb10b79)))) (q (q (q (w 0x31442de48a38abe 0x194e32985bc914b 0x16f2455cf430b79 0x39b42de48af954e) (w 0x57e0af85bc9167 0x16f2047c55f011d 0x1df42de48b999ce 0xbbe17785bc8efb)) (q (w 0x16f2438c8710b79 0x21dc2de42d385a6 0x22f62af8b8690ef 0x15a45fc55f1411) (w 0x157c00c40578abe 0x1eae3d585bc8033 0x16f2463c9af0b79 0x157c47c469d8d3a))) (q (q (w 0xed62af83b4919b 0x16f21aec55f06b9 0x13ec2de450b8a16 0x10662af841889f7) (w 0x16f21dec3bd0b79 0x10542de41e183c2 0x180e30185bc882b 0x16f2350c6a10b79)) (q (w 0x126c2de4085810a 0x16e62af85b88937 0x16f232bc6570b79 0x157c35b48d79d8e) (w 0x16f64c485bc8abf 0x23ea35bcdff0dd9 0xca472caef0616 0x3ac42528475079a)))))) (q (q (q (q (q (w 0x1466073851888eb 0xbba477c6050225 0x1b3c117833b08d6 0x15f2177ca531666) (w 0xcf42d8c1c90b62 0x1cdc2bc8c0c91eb 0x2b641a3830b067a 0x1a5432682351362)) (q (w 0x1c2c68a473789ca 0x44c52982750e6e 0xdc0b6800d1da6 0x5a424381f10a32) (w 0x2a0445f807f01ce 0xc417a8d1b024e 0x1bc412c85be8a33 0xcdc15686d501fe))) (q (q (w 0x1304177826711ea 0xbd454088bf0a32 0x340f8803103c6 0x23bc03f8d1b024e) (w 0x3fe03f8d1b024e 0x49c6248c0d07d9 0x346212cc0ff0366 0x170c33942678876)) (q (w 0x44c00c826685df 0x96407f8c4905de 0x21ec245888881ff 0xbbe4cf815884b3) (w 0x1e6217ac41d0c31 0x191459c4337966e 0x18662aa86388a33 0x1f5a31cc3851d49)))) (q (q (q (w 0x3b62322c0371f22 0x1b5678884e10326 0x1fcc398818b0ffd 0x7418580508e17) (w 0x1cde08986df0f82 0xb9c05282bd0b95 0x3c2441b48bf85c6 0x3843cc4837801a)) (q (w 0x23d659b878091df 0x20620c1c1910305 0x60e29b81831ad2 0x223c40f818b0e89) (w 0xcec2a1857c91f3 0x139c2c2880a9207 0xe4c3f48b051222 0x14643f387a3114a))) (q (q (w 0x1f9c26884d50fda 0x23c434688cb0fb6 0x191426084e50d1e 0x2f6466c45198fe2) (w 0x121c48687f10fc6 0x202c2c287db0c8a 0x130455f86cf0fce 0x328a485c43b0976)) (q (w 0x2afc1c8890b0f72 0x1b3c21d87db0f0a 0xa5c3f647858fce 0x1d5432287d717b2) (w 0x1e8c24380bd0fe2 0x1de40708a390216 0x10ec24287c30976 0x2a0c4a18ff08f47))))) (q (q (q (q (w 0x1f8c27284d50d2a 0x1de43aa8803090e 0x1f0c21d8645024e 0x1e123edc4c10fce) (w 0xbc243851b0a32 0x218442b88031502 0x1de421d87e30fce 0x146408587da8a33)) (q (w 0x1de41d58ca28a33 0x129228cc5190f46 0x1b3c1d7848501c2 0x14641c2838b07ba) (w 0x129621d88031122 0x146e27789e71589 0x146c36783df163d 0x10ec46b88910a32))) (q (q (w 0x12963bc84a50fc6 0x146416288d70365 0xb1665184a50fce 0xb1616288030ef1) (w 0xcfc0a382cf0565 0x1fc66a8798894b 0xe242818b0c8a33 0x146e79287808713)) (q (w 0x3c3cc81930f01 0xe262808388801f 0x6b23c2cd5f10b1 0xc2c1b247a38b86) (w 0x215e04a81a08fb7 0x1b9a485c1991869 0x17643ed491181fe 0x1b6e36d84268bb3)))) (q (q (q (w 0x328428285011479 0x118248ac8a1111a 0xcd419d816d1692 0x75c454854b156a) (w 0xa6c37388990502 0x231c25087e71eda 0x245402b84270db6 0x333441f85050a02)) (q (w 0x22840e581cd038e 0x1b9c09389be866b 0x2f40eb876910ba 0xb941718ae30752) (w 0x1b4c36586351332 0x128c5e185230b36 0x72c3c88ccd1152 0x22643f381c7039a))) (q (q (w 0x202c001829b1142 0x10a40e381cb1ada 0x141c00c881d13be 0x73419a87630a02) (w 0x261c5a688be884f 0x107c32181b9036e 0x1d0c0c587db1316 0x140c27b834706b6)) (q (w 0x169c446883b0f36 0x277c2148791113a 0x128c45484270fce 0x2f0c3b1881d199a) (w 0x141c00c880b039a 0x72c28083351ada 0x2c3c3df418b838e 0x16fc2598389173e)))))))) (q (q (q (q (q (q (w 0x277c40e84270316 0x35b400c87631016 0x71c28081cd066a 0x20fc28285030a0e) (w 0x6de78487988317 0x208a0dcca0708dd 0x11cc00e41c78302 0x14ac36380f28397)) (q (w 0x152c2d6857c839b 0xde40d781b312c2 0x3b219ac1cd01c2 0x11dc2958335179a) (w 0xf2a19ac057039a 0x2ac419a435b835e 0x10ea19ac1cd08f2 0x44c19a81cd0032))) (q (q (w 0xa0e6c335039a 0x1b1c078433592c2 0x75c62d40f18a56 0x31243bc86930dce) (w 0x1a647d68ea91ba6 0x39c2958379017a 0x311a1c4c477039a 0xe2407843cb86f2)) (q (w 0x6f40e088b281e3 0xde41ef8443037e 0x73407880dd01b2 0x3c406c83350316) (w 0x100c078c1cd06f2 0x6cc1e38002866b 0x9c0de89610382 0x3c60788379066a)))) (q (q (q (w 0x2f41c984790395 0x381c1a241cb8852 0x19fc0e543358f32 0x3c419a85d48713) (w 0x7341bc81af12c2 0x73623d80f18d8e 0xe2c26b844101c5 0xe2e0c58390866b)) (q (w 0x269a1c8c18b1219 0x62c55643c78316 0x109e0c58ace883f 0x2a220c18b1269) (w 0x62c269400b8316 0x11860c587a48887 0x1bc223bc18b16a5 0x62c3e844a38316))) (q (q (w 0x134e0c58c1e8967 0x307226bc18b14b1 0x62c6cd44f78316 0x140e0c58db48a03) (w 0x1a92282c18b1505 0x62c43045078316 0x17560c58a948b5b 0x149a352c18b19f9)) (q (w 0x62c44a45278316 0x1bc60c588a48db7 0x73a3a1c18b1c35 0x62c72a41cf8316) (w 0x1da60c58bc88ec7 0x1a823c8c18b1d55 0x31c34b418b8316 0x3e433080fa8d2f))))) (q (q (q (q (w 0x34c2f8466187d2 0xf2c58e46a1905a 0x1b06360882c8797 0x2a6a3cdcb7b0715) (w 0x60441a47a58a42 0xd1c79a875b0fa3 0xdac2fa836302da 0x1f9e424880f0502)) (q (w 0x1044414886f0d81 0x2144424837106da 0x266417280bd106a 0x1f9a360c29b130e) (w 0x203c18586c10c86 0x1f9e001801910a2 0x1aa431a896710a1 0x1f9c42081d70a26))) (q (q (w 0xa6c407837306da 0x169441885390006 0xdcc1b68a3e8fcf 0x20ee4ff8966903b) (w 0x20a241fc3cb1051 0x984208805b1492 0x5b41b486431192 0xdac6928f350446)) (q (w 0x2f54420485d8502 0x37dc350881d1052 0x190c33389991196 0x21743ad87d106d2) (w 0xdbc1b68057106a 0x214418588490502 0x37dc41f86a08fa3 0x2664333836f06da)))) (q (q (q (w 0x20fe465881d1082 0xb842f88b99035d 0x1d6c66082231fc6 0x166414d8487107e) (w 0xdc41b9836b0ae2 0x2664464830b1092 0x232c40e88410d7e 0x3c642af882885c3)) (q (w 0x59402d816d07f6 0xdbc1b6812702d6 0x29c4632455f80ae 0x1a8441f8829090e) (w 0x2f42af875b1bee 0x15944b382e503a2 0x23c440e884105c2 0x261c33389991196))) (q (q (w 0xd8c02b86430c8e 0xc2c3e8834706aa 0xa041b7836d10a2 0x1f9c422880f1092) (w 0xd1c50042e18f76 0x188c31a8f7b128e 0x75c58286a90c9a 0x2124140837306da)) (q (w 0xb1c47b436f8616 0x74c45c85c90a42 0x21243c1883903a2 0x2e7c1068d1683a7) (w 0x23429086ef1172 0x18c402d89e30aba 0xa0416e883b04c6 0x15440b684ef1092)))))) (w 0x1eec1b788410ea6 0xabb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(4,14794586003383372562438),(5,98967590600839),(7,9664774177),(11,15704932439),(12,1917043),(13,128657491460124),(14,1753174),(18,1277980),(26,15705260215),(27,12215115830),(31,13893034119),(35,524948239031931009697326416012),(39,843872),(40,36574286124867380379582496),(43,1785971),(46,534845713388860324655253323911),(47,927820695592099855),(50,102264782405665),(66,4685796232327918672648607372460146),(67,7637843854910693818512),(71,8707854111269780349043),(75,53198565936812241898799239),(78,747675611052908593),(79,113812943544455),(84,8523413693780991590574),(85,968380584794890391),(86,8043600154838469697559),(89,12618523262569463603279),(91,106665178538118),(95,463043376060961994285355622414),(96,986375740105891990),(107,118477903405421912725274630),(113,995415378846400626),(119,102816619552880),(120,14161666199),(127,118210050777247),(129,8560262145931733958791),(132,8597155625830064529556),(137,15705260247),(142,981886980864598043),(143,282277532887434866873424109583),(151,100617193595030),(152,282270278373169389826809610246),(153,26297162157928485549760526),(156,8117414156033902870561),(157,102816283877533),(158,6899870500923605393498),(159,217903744076362339420958097439),(160,15704997952),(161,10604183585),(162,9003074078441150505131),(165,99740549559798609098661898),(166,100066161795102),(173,113647513365766309310562358),(174,83567246057496),(175,16376160370),(176,11437274089914821189654),(177,5903674260600472608903),(183,86871888822305),(184,86871888756769),(187,1318505194271295110744755803512846),(190,102266795671609),(191,711654513232969761),(193,10470228001),(194,12214730809),(195,10470162465),(196,120409074057373),(197,8671010165468115255410),(199,10201727009),(209,126456119214177),(212,247723820377620494),(214,13020487814),(215,13020520582),(216,534846318737317434148089176200),(217,1859718),(219,10604298273),(220,36573843362474465589395478),(221,14905419600110310195234),(222,13020504198),(223,13020536966),(224,13020602502),(227,61579160985631),(228,124807254859944),(229,188030649950359),(230,972895730905170071),(231,810744151738220686),(233,290357537646806933794848643887407192318680331461165095),(234,2089335797133173826439968242941962),(237,10846928735012546469894),(238,118211392626703),(239,10847144912192706764806),(240,8670811988390866919538),(250,8523413684433464967302),(251,1035927981531660455),(252,1053929734247948394),(253,126455045496929),(255,113261912268857),(257,86743637538542289527496718),(258,239478555724302879372056982676053456799775627191435274),(260,61146921975065661993044060364001869858),(261,128657491673142),(265,127008761372879),(267,2398328957002448101393),(270,6715299437806084169751),(271,1908873),(276,128655343976476),(277,2170465435547780508135207559380998),(278,10994736881380184383498),(280,129207784300717),(283,8523413693231168536719),(284,113647513257681569198833694),(285,529884280459922632698105167897),(286,128655344124075),(287,788217906391629969),(291,96218407903247),(292,390660774542806199975480254115423709274138),(294,8633859946849208746120),(295,128657490976801),(296,12483125315),(297,8080516178032161185927),(299,7526992243785515253896),(300,119852807954519),(302,569500176249356255218192613406),(307,8634062633025789968498),(308,279800745413397015364444094489),(309,510079054068325436613569273882),(311,1053968771272007719),(318,13577348635934796931113),(321,9664077871),(322,195611453197918226425913270297),(324,927828391099752463),(326,824246153520488583),(330,11879694480),(331,2454451363089496977710342092308502),(332,102815747006621),(334,127008761045127),(336,8486484176283509129318),(338,11289920813158069854226),(339,11289920815357093109778),(341,100617462112370),(342,102816485367922),(343,102816619585650),(344,102266796671155),(345,100067639189619),(346,70428452365695938834120819),(349,569514683359232170312969084960),(352,4464548965583463874585),(353,7626485626920758319577906935300162),(354,986406528108871734),(356,164715609380834053906844411840907626881046),(358,1400676665629884454),(360,1017933926738862194),(361,842273745968218226),(362,7969808679346279465096),(364,15237537589268316872726),(365,945830146903646297),(367,71031107201812666079772703),(368,842268795547967543),(374,10604445729),(375,16624574865262352122691598),(376,963870386419859479),(377,927828392173494287),(378,2292159902540046309893472935878690),(380,3813581253694423748267124231403134580783398918),(398,1040456322922438815),(399,12416630936),(400,11806208971939372072977),(410,8154429270511809306781),(411,968361891486376032),(417,589388002770738417019819339684221330645021),(425,247606446115881701997610811420),(429,129206173843590),(430,12483534963),(431,851282596235411485),(439,56521746642957351250223151),(446,14794739153262386675778),(452,235859405758615),(453,116561924391106),(454,109413756493959),(455,986406530189901978),(456,977399330331181209),(460,12027664488512367419398),(461,12027736546106405347334),(468,12618036865563303231567),(472,118210990121095),(473,111611974221965),(474,986405979695562867),(477,36572404390318332344270870),(478,7158178974896976273522),(483,121510733349058),(484,2398324453952106733582),(485,127008090284239),(487,8634098645877810053279),(490,71031734548770148672716878),(491,8486322012607902048303),(496,119860593524939),(497,716156463123382358),(498,1035941171509780551),(502,1053945127813472390),(503,121510666289355),(504,846820507706706249576388157522),(506,1058467422225785007),(507,128657491427352),(511,13893132430),(512,113813011087375),(517,86864707313694),(519,15053052125886106165314),(522,842273747042017394),(524,13087752307),(525,14942371661443848749073),(527,968386083359498375),(528,1687686),(530,247617025176151133020431597584),(531,7933050324479871901896),(533,87421241901089),(534,2332724718724998253256490438705158),(536,581898014790542441863391010931),(537,846820506821127387566534443087),(539,118211795902578),(540,120410819158130),(541,120410953375858),(542,255044967790932804961032200217),(543,117661972979827),(544,127008761249990),(545,995415927595483293),(550,113254932553775),(552,16617236399593237087901235419493253126),(554,3772827794972758805009603550765081),(555,4665484102188652763256395961466894),(556,1103500118286581875),(558,8486213898727913283599),(560,1058472919448469618),(561,510079051633395754579089604622),(564,127007485976711),(565,124257364779122),(570,537330964634826493988304961671),(571,121509458231453),(574,279794095989347741577211330592),(586,1058472916629209118),(587,65287861012938631364616327),(589,968391028141899890),(592,1062978719843836079),(593,98968060395688),(594,544750443698991235197847158899),(599,119859250921505),(601,8080592748572950347890),(602,127007485730951),(607,113260369141895),(612,111229661834623443360555056),(617,986407629500252314),(619,986403780672684226),(622,36574175493948582075613232),(624,14631256160),(628,123617129618052973334986786),(629,711652308370792478),(630,194621209395299),(631,129208120270962),(632,7932924208287813410846),(633,15436898419),(634,15705333875),(635,986403780538417306),(636,1597518),(637,69520134538887693346193522),(638,71032472544640484764606578),(640,842273747646120104),(641,6899911046515666509959),(642,995413729243398294),(643,6899911046515666370695),(645,8080281956762583310425),(646,1053959973032108121),(648,31435871654537908059422734),(650,11476713550),(652,96217938911265),(653,85770900348961),(655,299605367821352953635194265625),(659,8080642294766793973914),(660,849263441162063704976221536281),(661,1695927),(662,103916399476769),(663,71946493676246668789299004826024402958),(664,891425031574052344718489354278),(665,128108541436054),(666,15638249640),(667,10200817688),(669,74055451266559894323773554),(671,1040455771757142191),(681,32947139744630824428175394),(684,257522661221303457866307723295),(686,27588463998105034087821085820363595285745019174945),(688,931000430673260010152024014902),(691,1445681871819456526),(692,93696068076206599713513494),(695,97863179329587),(697,1916979),(698,134705409581170),(699,134704335839346),(700,124808731189362),(701,134155586912370),(702,134155586650226),(703,134154512908402),(704,927827290380279867),(705,124258908258418),(709,8043618185727237677083),(710,16443416690),(711,16443154546),(712,277330306866150144393750085666),(713,1058448728111824942),(714,711654510548230177),(718,134704066871402),(725,1837531327244222522),(726,986406526230118514),(727,2271889873847502041422045460684834),(728,851283145856974962),(732,115462613713011),(733,1103512213384478890),(734,71032915262005098922950770),(736,14351864145614343323654),(737,129205704024239),(738,14499438098204019736582),(739,96722736381154319414001696),(740,14315123789751604543522),(741,2312442300355490579888528234397714),(742,14942159955973048975366),(743,15089733908562725388294),(744,1022573837773095336522956595222),(745,3449143),(746,8154433776310325674119),(747,3514655),(748,299610809352780439751368302624),(749,113810661818503),(750,123615100291544634567647238),(752,3318037),(753,15705006261),(754,986395533261389980),(756,3449113),(757,3514649),(758,3547417),(759,14206428078128464511811598),(761,1040455771018674311),(762,11806425149669892284448),(763,127008761110663),(766,11806425149670160719904),(767,436899197472727065),(768,14499591230488700059682),(769,1058472920455127154),(770,1058448728514674830),(771,14499591248083033849922),(772,463043376061025054576750100511),(773,1860035030454681622),(774,3186983),(775,1017933926738837618),(777,450657930411919904025178538010),(778,3186987),(780,129207314784426),(781,750248187656341085507639566350),(783,3481903),(785,3547439),(786,8486434619096563007647),(789,117570471193471488694116358),(790,2892087),(791,299601136580997818180438376462),(794,3547447),(795,2629947),(796,14564303000),(797,2398346975798534291481),(798,13872496542762075086873),(799,103367622153040725921095702),(800,1097795),(802,12214255649),(806,3547457),(807,118207768879168),(808,129206509478058),(809,1042382087290659613793833115686),(810,14647165200672710262850),(811,8338910223695779127410),(812,14942313105852063088706),(813,15052993570294320398402),(814,10671480896),(816,25577393817150390941041997243886271631642970898438),(820,3481935),(821,129207784399021),(823,9597673536),(824,412439344547089440561368749610893110755334),(825,8670843515787281645702),(826,103366957998188231465033759),(827,96768164479022),(828,26599578134303431016497166),(829,3449175),(831,3514711),(833,12618117929805699014681),(834,1058448728514551943),(835,1171520),(837,10604298270),(840,3514721),(841,15436136550),(843,11437526309087280939033),(844,1097840),(845,100617059360865),(846,896319142465953906),(848,1540348724801626143),(849,3449191),(850,98967590625448),(854,127008761127078),(855,13318999609771288756258),(856,968380583989420183),(857,1097848),(859,100065222270992),(860,23878056036510077672480790),(861,12483346490),(864,124830114077179526060113975),(865,70124486723186872284217480),(866,8670956121173276352647),(867,13892771975),(868,3083225875400515832252913238269984),(870,1896081971361808440),(871,15705358563),(874,119859250855969),(875,4316799350066922192914),(876,3579060201952221806617),(877,6936818041063652671602),(878,100616656593031),(879,15705260128),(880,10589363421503380185110),(881,7600896314764337471503),(882,2398328957001978265617),(883,1425454),(888,69823546729544850863652978),(890,1058466322848276639),(891,118211392823431),(896,65288488220254285113467015),(898,127006882013353),(900,819738702582046743),(901,102265050841121),(906,871575679870109442291643645984),(908,1017933376915914866),(909,69521167673662054769836182),(912,95662813470735),(914,12987052816778924843040),(916,69823841746828046554751146),(917,11806208973589243494429),(918,1058448726903808046),(922,1058472919313989746),(923,70730203772871276845522976),(925,11745222776),(928,842269348995481720),(929,4462672394016559073049172209033230),(931,7933045803835532099719),(933,128658296356969),(936,963870386017198223),(937,1062978720179241074),(944,60149335686491133622616095),(945,98967926169768),(947,127008760848519),(948,8670987644721400709314),(950,788217356300263559),(952,986406529451376754),(954,14564376781),(956,12214911030),(958,102816619053134),(960,1097792),(962,963883580156223566),(963,842273746773524594),(964,282270278373146871828672757766),(966,13825523790),(967,945869733147590762),(968,98967590600871),(970,707150362641645626),(972,1097824),(973,8523413692131522920614),(974,124259244089458),(975,124259109585010),(977,1058448728514683014),(978,1693488165703065656),(979,23879015370781403396653070),(981,842273745229897842),(982,124259378307186),(983,10588822942266880737311),(985,8296213655892576140887563882962958),(986,117269494144196338226946082),(987,1072087206259336866963938205728),(988,8080646800015688802418),(991,873801694353506438),(992,15705260096),(993,8338914727845095194738),(994,101716705263788),(995,16926990841650492131713038),(996,824246703410585742),(997,113812943519879),(998,299615645461891771489036132384),(999,767592344306962147308412084274),(1001,15638143153),(1005,11806461178467179749408),(1007,15237276345301798739990),(1011,842231958687113263),(1015,6936818046562150334579),(1021,963872582959571002),(1025,986407080079450226),(1029,1099002568590942322),(1034,842274297670066290),(1038,1612345295944212527),(1042,846779546565165170),(1047,842274297670320242),(1051,13087522849),(1054,127006613627047),(1057,124806851977367),(1059,124256962101362),(1062,71946493708433412669367604883407241247),(1063,1017928976990388338),(1065,986407080079573106),(1067,53198676617280532446806152),(1074,1058472918307479666),(1076,1058472919582457970),(1078,8670987648569691291822),(1080,842273747108937842),(1081,1099007517198532722),(1083,846779546564870258),(1084,1801504180029521972),(1086,12483190880),(1087,118211795632242),(1089,981902925864427635),(1091,102265185525790),(1096,990912328974811250),(1101,1058448729051603058),(1105,103916064104563),(1109,107214867447922),(1111,842273747041992818),(1114,932332544376094855),(1116,1058473471284396146),(1118,842273197286178931),(1119,421969577253844349444863903249165602570274),(1120,113257751650401),(1121,13825409137),(1122,1687672),(1124,3383599),(1125,3383655),(1126,842273197487636595),(1127,3383583),(1128,2629919),(1129,19647258430245742634549270),(1130,70730646931632093517693062),(1131,986406525491798130),(1132,129207314800655),(1133,1040450275608043655),(1134,126451421356128),(1135,126454038577241),(1136,2629935),(1137,10201464921),(1138,981886985562497081),(1139,1058466322848276625),(1140,299616552525263421529146122272),(1141,2941215),(1142,19647110820264355939172366),(1143,118207768879200),(1144,3449209),(1145,122406174417886809864421391),(1146,968361891486376000),(1148,126454307012641),(1149,14631256184),(1150,119859250970654),(1151,279794095952431733781381193750),(1152,837722313356206107),(1153,73753219811632046230691954),(1154,981870488190722141),(1155,118209782145136),(1156,13893189647),(1157,113260503490713),(1159,1697910392007360544),(1160,118210050646062),(1161,36573843430029008950460454),(1163,126453501706337),(1164,83571877027927),(1165,53198565936816090390823048),(1166,33853022344527157685223464),(1167,14631256176),(1168,126458468450406),(1169,36574286084320138245832736),(1170,3481959),(1174,1058466873409683663),(1175,85769423659067),(1181,14631256171),(1182,129206509478030),(1184,13892698183),(1185,3547423),(1187,11142297321521979711530),(1188,13892116495),(1189,14508844018487257410486286),(1190,12416557208),(1192,113643491678320666228826199),(1193,708158528884607353648211812366),(1194,833266547921461360),(1198,10604380193),(1199,1044962120431952007),(1200,13020586118),(1203,11437526296992653131814),(1204,14508844018487257410519054),(1205,10551974489564368805902),(1211,19647258394216945615552526),(1212,932341340871843994),(1213,10604478497),(1216,120410416455834),(1218,14765744323),(1219,3383607),(1221,36574286084320138514333728),(1222,2629943),(1223,2398324453952576544793),(1224,2810167),(1225,195611453197918226425913270294),(1227,26599578080260235488083990),(1228,3383639),(1229,3088727),(1230,2547999),(1231,1292563332980850710),(1233,129206173704365),(1236,117659958714422),(1237,12214599737),(1238,14315123807345938333762),(1240,29319845722916825407553568),(1241,986391133402873998),(1242,118209782136966),(1243,842260551895662682),(1245,14430003350),(1246,1062978718233223343),(1247,932341340804694166),(1249,19647258394225192422604814),(1251,118211393167502),(1253,2941271),(1254,26599578080260235488075790),(1255,15705260218),(1258,15503745190),(1259,13208413754460270542886),(1260,19647110820264355939139598),(1261,14161338519),(1262,116560246309013),(1264,14508844000472858901004302),(1265,3481969),(1267,127007485706375),(1271,118211392954503),(1273,968376734893449369),(1274,12416630957),(1277,1695939),(1278,8486484158686758821927),(1281,968387732895285383),(1282,7969898772231695442056),(1283,1544801199621603384),(1291,792351447766887042228163149856),(1292,13872496542212319518776),(1293,6862832853051513225232),(1295,13872496542762679066649),(1296,1400686012351053880),(1298,128649974456375),(1299,19647258394225192691040270),(1300,36573843362457421347078166),(1305,83567246254135),(1308,990912328639144095),(1311,13208332681418425950255),(1312,932333094467477639),(1313,127007486197846),(1315,1058466322848465038),(1316,129207314800782),(1317,96718529974000387191210001),(1318,13825605729),(1319,13872496541113814548536),(1325,118211393175753),(1327,101167352037399),(1328,19647258430258388293386262),(1329,842269349196808334),(1332,14698438810),(1334,113810124955694),(1335,1058466323049865370),(1337,95667175825457),(1338,11806461196059701379097),(1340,972895730905194646),(1343,1040449725315760270),(1344,118211594215559),(1346,113813010899103),(1347,113813010833543),(1350,118211594494102),(1351,968389382498336903),(1352,968389382498336832),(1353,819740898450939932),(1356,31435871654542306642878486),(1358,71032730763036967359168671),(1359,8486326530506415587462),(1365,129207314784410),(1368,129207314800838),(1369,12986944727638752886809),(1370,36572404367797585294180384),(1371,19647110851799450076315670),(1372,932345188155777078),(1373,118211660873787),(1374,26599578134303431016529942),(1376,10551929440923711389721),(1379,16926990841650492131688462),(1382,71032767710572707816292511),(1384,1040449725517127830),(1386,129207784661197),(1387,129207784562893),(1389,1058466323519627465),(1390,968361341394993287),(1393,11437373169657520209951),(1394,26296202859679909463449626),(1396,26599578080272879938953242),(1397,86744892178370621763682336),(1399,119859251167286),(1403,1585386372356341792),(1404,13893189767),(1408,10551929453568162258970),(1409,289712427268365160154757873716),(1410,13208413754460270772294),(1415,1040455772629491847),(1416,127008761307271),(1418,1058466873409683661),(1419,57124143269711187126960142),(1420,36573843362462369485094944),(1423,113261912268854),(1427,120960977158227),(1430,129207783759947),(1432,12618009843415447429145),(1433,106664440488106),(1435,968361891486376071),(1436,927841586380546102),(1440,87971601694743),(1442,120960976576587),(1445,118211594018951),(1447,108202661326189092844003375),(1448,931039717331005828323848421448),(1452,824258249557745814),(1456,972895730301067417),(1459,130305953980587),(1460,247616118703174372530829410332),(1462,7564079388915934544008),(1463,1445708812874612768),(1464,8670992143371077992590),(1465,932341341542989959),(1468,1002758937318736161087940681743),(1469,127008761258150),(1473,1040450275608019079),(1476,11437508310082001494038),(1478,123616354638624696635285538),(1483,289712427268365146958739079202),(1484,1040450275608092807),(1485,972895730300870791),(1486,972895730502393991),(1487,8560329705972183711912),(1489,1040450275608289415),(1497,10551785325185745502233),(1498,118211594469399),(1500,10201276503),(1502,13097638680886774136866),(1509,1058470170803519662),(1510,118761685901447),(1512,569517707961641409315949715604),(1513,127007486197961),(1515,1062970472500002995),(1516,12215058489),(1517,1058448728716075162),(1519,121510666248348),(1520,123616834470152191827386402),(1521,10551929453568162258958),(1526,122105197422654854925770786),(1527,1058459725644292241),(1528,986403780672577695),(1529,102816485294234),(1530,120409073991837),(1531,1040428282691272873),(1534,1058449279075868826),(1536,8486322025257252274310),(1537,896312544523829383),(1539,113812742463647),(1540,1932165742687092768),(1541,8670987648019868508330),(1542,8670987648019868377263),(1543,10551947455322220896270),(1545,1819518578539003956),(1546,222109201236019),(1549,118211392708743),(1554,571996609764109550677863374870),(1555,7600878300365559554063),(1559,8486470663288824971407),(1560,8486470663288824971398),(1562,1687696),(1564,708186330525489717430808944659),(1566,828762948495392865),(1567,106664373108870),(1568,968387731083485319),(1572,113811198828678),(1573,127007485845639),(1574,1058456975590146147),(1578,1058470171944542378),(1580,11031603344631304355874),(1583,113260301500449),(1584,977399330801049742),(1585,19647258394225192691089440),(1587,128107534688406),(1589,8080642289818387308694),(1590,127008760782983),(1591,1040450275608436886),(1592,57128054056024804384047118),(1593,120410080534685),(1597,1035927976296177703),(1600,74051170959814380025741344),(1602,129207784546474),(1603,113257281757248),(1604,13825351744),(1605,79172354187343),(1606,9664593999),(1607,927828394320977935),(1608,7583948864),(1609,10551893420373096783894),(1610,6510207040),(1611,12617969311018801094687),(1612,1687616),(1613,113809185431582),(1614,86869002543134),(1615,113260301787166),(1617,13825916982),(1618,126450683093071),(1619,7600896314770914394139),(1620,837756402579406875),(1621,1058448728514699406),(1622,13825720350),(1623,26296202859679909463449614),(1624,113260301656094),(1625,100953792367898544210264078),(1626,86441406191725022686732313),(1628,111228775972070390909116463),(1629,927828388952268815),(1632,986391134678106271),(1633,788217906391621767),(1634,8993382479),(1636,927843785403801658),(1637,87421443252359),(1640,1179712),(1641,824256600088977543),(1644,36574286124867380446691360),(1650,1035945575864393792),(1655,968374537145409671),(1657,1896150141418274872),(1659,121510666354899),(1660,837765749569536142),(1669,119860592648282),(1670,981868288160776281),(1671,747805852612901954708832616486),(1672,981886983817895994),(1673,8633950027639795433606),(1674,13825220672),(1676,1053962723422486682),(1677,968370137823658119),(1680,8377647825138995449960361045000223),(1681,968374535937319057),(1682,986391685037899935),(1686,54103894832584708849975328),(1688,102816485359786),(1690,1058470170803527855),(1694,7969961829223346978968),(1695,792729753027223687),(1697,1040432681274515591),(1698,96768768532615),(1699,130307833036971),(1700,13577348635934797389872),(1701,111225640025577860217970735),(1704,990912328639144093),(1705,65289853522512868277403784),(1709,14362542169),(1712,100615381368918),(1714,86867928801313),(1722,120406858768467),(1724,842260552030011537),(1726,127008760987814),(1728,126451421331535),(1729,126457662546022),(1730,824246703410593945),(1731,8707921672960638042284),(1732,873799495061987487),(1737,98967590600824),(1738,129207314800775),(1740,124806650757288),(1742,13872496542763753201720),(1743,1058452577610760367),(1746,123615100178952994481725446),(1747,120410080764061),(1749,1072111387911702669827462397966),(1756,1044962121572728967),(1762,69823804974949733793865862),(1763,968375087236694151),(1764,8486430102296889712670),(1765,4464580488031405129753),(1767,128657491869774),(1771,19647258430254539801411598),(1773,23878683284360327426474001),(1774,927840490828922958),(1775,8486430115490425069607),(1778,15704998003),(1781,98967590600800),(1782,8486186877128538316823),(1783,69518842685763405895426071),(1784,1035927977906790439),(1787,12322780866295170981919),(1788,100949106358957323512569887),(1789,11437373169657520111647),(1790,3367548648892260790728930442054176270729756678),(1792,8053858383),(1794,106664977424518),(1795,6899798441129268748321),(1796,981870488190181403),(1797,113647623771502378138214455),(1799,123314123386407213708361757),(1802,100616455241785),(1804,8043744286519219970071),(1806,11843201539279130247199),(1808,240186664156269352916145717279),(1809,8596943934656338837640),(1812,8117382631936224346265),(1816,113262180704314),(1818,113643491624268673533354039),(1819,15705260144),(1820,13208332681419566997542),(1821,5903674260600472608880),(1823,927841584031473721),(1824,85768417173532),(1825,98967590600816),(1826,11806735945873540644896),(1828,113258691174497),(1829,534845109737661303627906728072),(1830,65288783422209257534333078),(1831,120410617389210),(1833,12483190848),(1838,128656686399566),(1840,13872987473606244515896),(1841,15704998008),(1842,128655343992862),(1843,15705260152),(1845,128658297274470),(1847,128655344189494),(1848,13624483974),(1858,12987435652984156684320),(1859,837753100084912186),(1861,702645112270495777),(1865,113262180851809),(1866,15704998000),(1870,128658297012326),(1872,1058466322848464911),(1878,981897980947603553),(1879,118211661480048),(1880,968390482211307670),(1882,1035941171577012321),(1884,1040455771018895529),(1886,1058470170803585158),(1888,108861315989601),(1890,824246703410520199),(1893,1035914782559707169),(1894,873798944500736151),(1895,8043483056850581823504),(1897,1884256),(1898,1058466322848006215),(1900,119859250855952),(1902,14630674528),(1905,1040455771018879144),(1906,8486466127797655748697),(1907,1040432681274704047),(1908,12483190896),(1909,14362214489),(1910,128656686399601),(1911,117660227149882),(1913,15704997984),(1914,13208765039629923311714),(1919,69518843041588461676388384),(1920,113262180851790),(1924,86870411976737),(1928,14631256128),(1929,14631256198),(1931,873801142785794205),(1935,8670987649120252543110),(1936,120410079993939),(1941,106664910119046),(1942,34154552733070276633559054),(1943,13577312604388730609711),(1945,85769423691809),(1948,968370137823649937),(1949,127008761200774),(1950,127007486132383),(1951,932333094467477624),(1952,116561924391024),(1955,65289816399338940839149704),(1957,118761685377159),(1958,128657491476510),(1961,1053921484755968033),(1962,128653464518689),(1963,113260301656097),(1966,128653061865505),(1967,968380584526340247),(1968,12482895930),(1969,73671641407513),(1970,119857371365409),(1971,983119),(1972,8053989455),(1976,16926990787607296603275286),(1979,8117553796211801309340),(1981,11806425149670160793647),(1985,8633859946850014077069),(1988,13825949754),(1991,7932942212247137140871),(1993,31074314910561873258641492229551808526),(1994,1035927977369919527),(1995,14631420090),(2001,7637825843261500375206),(2004,71032878246906568029356166),(2007,26297162157915291007500302),(2008,1950076232918056974),(2010,102815948423322),(2011,819738700904136727),(2012,792352656692724705340707766304),(2013,113261912113209),(2015,102816283967645),(2017,10551893420373029634070),(2019,13087154255),(2020,12148154542),(2021,279798327561762288056119066655),(2023,1058466322848145553),(2024,2312442301262406305528384630046738),(2025,1040445325121503367),(2027,8296213649545309759541139105619982),(2030,123323051700608133906350132),(2032,100615985487984),(2033,11142342363015744405542),(2036,279794096099992167325771186190),(2037,23878683279857277890461727),(2039,34155069282443334821085215),(2040,1288112508703596570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad4171827d1fa1 0x157430e88c90ba6 0x8b42a8861503a6 0x20e411182430ea6) (w 0xc9400380050f06 0x210418588490502 0xd1c3dd884506de 0x1c4c1078e4c800b)) (q (w 0x121c07b88b9173e 0x16142cb85990a42 0xb8c05e829b0afa 0x5b427782dd05ce) (w 0x20d2003c5d311e2 0x22e4290859b09c6 0x1874478800703a2 0xb9407b871283a7))) (q (q (w 0x15f40e5829b020e 0x166c2c2848710e6 0x23c42e9867b0b2e 0x1bba07bc16d09de) (w 0x87c10c808d0132 0x74402d88b91afa 0x140e9825f04c2 0x13bc18588490502)) (q (w 0x1eec428836f1082 0x3da002c16d108a 0x22e43568521043e 0x191c00381d10e6a) (w 0x2124140800506c6 0xdbc42084ef0616 0x1642287bb10a2 0x165c2c286c10af9)))) (q (q (q (w 0x15f2003c4ef10a2 0x88c14d87530b76 0x22e40e88fe305c6 0x261c47880070a42) (w 0xda432186471192 0xdbc42084ef000a 0x203c14088510616 0x1eec3f388451092)) (q (w 0x7ac39a400585c2 0x2362088834800f 0x3de00285a30fe9 0xdb4236848b1069) (w 0x21220e5c82d06e2 0x13bc43641d3811a 0x16a4420883104bf 0x94407b881d108a))) (q (q (w 0x20a400287f50f76 0x9f633e892503a6 0x20c2170c4ef0151 0x108c2d486ef1f9e) (w 0x1fd44248251108a 0x20d40e98829000a 0x135c56d87b886df 0x20c41b8c43b07be)) (q (w 0x9f442286a10b52 0xdbc3ad825101ee 0x143fa81d31052 0x27bc320400586d6) (w 0x272c0e540f7800a 0xdcc1b68851160a 0x3de07b88411092 0x3dc0e5c1d31051))))) (q (q (q (q (w 0x20a47e9864081ef 0x643fa823503a6 0x74e07b80050b46 0x2344148b0f0c81) (w 0x236002884909de 0x140e5846912c1 0x74c046800306d6 0x14ac414400581ee)) (q (w 0x20d400287d90822 0x13bc29f40059092 0x3de0cb823e811b 0x250c1b4824702ad) (w 0x7b43d141cb8c9a 0x8fe208887c83a7 0x16fa123c11b02a9 0x120a128c45f09b6))) (q (q (w 0x21c434e8d5b01d6 0x265c658427d890e 0x19fc059857e86d7 0x144c35286a705ae) (w 0x2f417e81d103ce 0x13c00e839706d6 0x195c27384ef0542 0xd41198815055e)) (q (w 0x15c295877d05da 0xb5c48185be809f 0x3ac17e81e70d4a 0x42c13e804f01c6) (w 0x205419c82af0a56 0xd4119805710e2 0x1b7418c86a4809f 0x21c41198815009e)))) (q (q (q (w 0x165a027c057006a 0x2ce47885d31712 0x5e60bc83091325 0x9f61198503035d) (w 0xe2a150c3b1084d 0x1594366436b886a 0xc2c132862f0c3a 0xdbe0938adc86db)) (q (w 0x39c1b9c07302d5 0x3ba2271c12709b7 0x10c411fcf01047e 0x168c4d986bb0032) (w 0x3c02218c05b00ae 0x15c00c86c50822 0x15c4d985a30ffe 0x26cc35d84311012))) (q (q (w 0x10c602d85a300ae 0x257a281c1290979 0x152435d84f3074a 0x140c1e385b318ce) (w 0xd7420c85a300ae 0x12c428244198032 0x10641ef823e8963 0x1066218801900ae)) (q (w 0xf7c4368a7f09e5 0x6402b86e70dc6 0x10c420c805b0b46 0x1a2c61f87208833) (w 0x22f2281c05b0f1a 0x11746ef4505896e 0xaec037825c88bb 0x145c2a388bc84bb)))))) (q (q (q (q (q (w 0x12dc243825d03e6 0x3ac417684830066 0x319c1d883a50076 0xa24647805b070e) (w 0x6402b83df1976 0xe4412e45178862 0x11fc4bd83af090e 0x145c2138d51090a)) (q (w 0x12c428182891976 0x15c1ef841907ba 0x109e21883770032 0x18140f685051501) (w 0x140c21386e7046a 0x6402b837707be 0x109e20c843100b6 0x30fc69a81f109e5))) (q (q (w 0xa22258c5c30c0a 0x32ec176848704ba 0x2b5412ec41f0906 0x1b9c2188a0309e6) (w 0x106421380570962 0x140e018801900b6 0x107c12bc19d04ad 0x3f8c47085f48a0b)) (q (w 0x32c403788631f76 0x14142aa854d0446 0x7cc65d828912f6 0x74401880230a06) (w 0x10c45018c8f1b4e 0x109c02b84b10dce 0x140e00c805b0832 0xebc28e821f0065)))) (q (q (q (w 0xe941b584b88a2f 0x1524006825d0b66 0x140c28b84f315aa 0x12c437384311406) (w 0x16c20c842700ae 0xffc75e425d8032 0x6cc345806f0f1a 0x109c25886e704ba)) (q (w 0x16c00c84310832 0x1e34302872084bb 0xf7c02d868b035a 0xdae00c805706b6) (w 0xffc3de806f0f19 0x641b5875d0b86 0x6bc45e436b80b6 0xdac07489b714d2))) (q (q (w 0xdae12e85a100ae 0xdae1b585a30d75 0x1b9c647812504ad 0x16c0178a470d0a) (w 0x974073802101c2 0xffe02b801906d6 0x106600c861900ad 0x8412b442787fe)) (q (w 0x1a143738c8f01c2 0x9740178a4701ce 0x1c14149443180b6 0xffc04c8ad509e6) (w 0x4942138233033a 0x1b9c64780e10042 0xbc52380e70d0a 0x15c00c825d06d6))))) (q (q (q (q (w 0x23c19f429380b6 0xa4c5558430811f 0xd641b580570032 0x23c5b388bc87ff) (w 0x291c07584bd07fe 0x16c00c825d005e 0x3402b8293071e 0x136412b43ff86d6)) (q (w 0x323c1498aab07fe 0x8407386850dce 0xdac0178a4701c2 0x16c02b801904ba) (w 0xdac0178a47047e 0x16c00c805704ba 0x130457b83d08043 0xd6c25e83a50076))) (q (q (w 0x14842da834116ce 0x15442118cb90de6 0x29a4555838f0716 0xa0429786bd0d2a) (w 0xee002878b10b6 0x121c71f8b9d0f7d 0xd1c04784c109ca 0xe2c0108223144e)) (q (w 0x29a400c8aab071e 0x297c3ee408f80ae 0x270c0bb897703a2 0xec0478341068e) (w 0x15c140852f0d2a 0x216c17f80210032 0xee40980050f16 0x32ac5318bf3039d)))) (q (q (q (w 0xec431408f846a 0x1b74391403b8ebe 0x22ec2a683171ce2 0x6441188bd0b6a) (w 0xd5c1a28bf30946 0x141a0bbc4110682 0xec45ec425781d6 0xa4e208803a84bb)) (q (w 0xa4c0c282571c09 0xbfc00c81770466 0x1b9c01d805714d2 0x9f448382fa8077) (w 0x15c524803a82ef 0x3d0201dc019011e 0xe04523878d0822 0x341bf83750706))) (q (q (w 0x1e0405f86e68527 0x7040d68e430c0a 0x6fc4b081bd0d16 0x10d44968d14837f) (w 0xbda0e0c3c70716 0x2fc0e0825d01d6 0x38402e41c185fe 0xacc1678bd90722)) (q (w 0x164c005405d85fe 0x17419e83550382 0x6fc09282ff04ae 0x8402b803b0526) (w 0x153202ec4190032 0x155c055838d18d6 0x2ae02b8019119a 0xa4c0df82ff00ba))))))) (q (q (q (q (q (q (w 0xec010801900ae 0x145c0708bd880bb 0x7443eb81d7103e 0x1b9c12b80bf04ca) (w 0x88c11a82330676 0x5542fd861f00ba 0xa4c0df810b05fe 0x6401080570076)) (q (w 0xbfc12b814c80bb 0x8402b8293037e 0x2aa02ec05d0032 0x612055c0190466) (w 0x17417f80ab04ae 0xec14981bf0156 0x15c00c82ff0042 0x1762b383688077))) (q (q (w 0xe2a0dfca491a29 0x7062aa85430f3a 0x15c483804f05a5 0x95e1d881ae809f) (w 0x1c8c43181791045 0x3e54202825d8ede 0x3ac07380270fda 0x180c11a86e7017a)) (q (w 0x6bc1d2805704ae 0x7742f742939096 0x1dbc061817b04ba 0x224c12b87230446) (w 0x3e543f6884b035e 0x15c30182350dce 0x83402381a083bb 0x5a47c781f700b2)))) (q (q (q (w 0x77437b84bf08ea 0x180c1c382350466 0x15c149848304ae 0xe1442581af074a) (w 0x5a402c8856808f 0x13c3d587c50276 0xf340238177055e 0x6bc1d282930906)) (q (w 0x8cc11a838504ae 0x1e42023c84b00ae 0xce410785bf0b1e 0x5dc169878701c6) (w 0x8cc02b89bb0a56 0x218c6658c8a809f 0xbcc7c9413b9126 0x4ee449813b0ede))) (q (q (w 0xcec317871b05e5 0x4ec111829b0aee 0xbfc3f682230b7e 0x38c18f88231176) (w 0x13c11a86e71f2a 0x4ee02b89bb035e 0xd943f682ff02ed 0x303c46786430fb6)) (q (w 0x1b9c3b782f312f6 0x1d24411884b046a 0x1cc6ed86fe82ef 0x39c0b2816b02da) (w 0xd6419c8177035e 0x8d43738223068e 0x77641188631096 0xc4299813b0d85))))) (q (q (q (q (w 0x2e6c5cc8497007a 0x2ec66c848711c6 0x16144498235120a 0x16fc2c786a50b1a) (w 0x39c02781850466 0x221445d81dd035e 0x11c02b81c101c6 0x18e47a5403d9096)) (q (w 0xf2027c9f31f1e 0x208c0d7804f1e66 0x7742df858d0716 0x70407188851176) (w 0xf6425804700ae 0x24741b0849319b1 0xd3c1a88969081a 0x1d2448281771c12))) (q (q (w 0xf9c2c288630446 0x1a940fe858d0716 0xbcc11985bf0b1e 0x1dbc0c082350dce) (w 0x22ec0ee8893007a 0x7040718823110a 0x13e425804700ae 0x120c0d7802b0121)) (q (w 0x238c35880430336 0x1b4a021c84b090e 0x33642cc84ab1f62 0x9d414180550086) (w 0x60445d822300ba 0x612021c8231126 0x13c02182ff077a 0x1a9401e876f05e6)))) (q (q (q (w 0x16142c6858f0716 0x38c45d81dd0b7e 0x221411a86e70466 0x212c02380570382) (w 0x10e2ce85be807b 0x6ba027c35908ee 0x1764258487179a 0x81c13b80a50dad)) (q (w 0x194c1b487cf05ce 0x1a54347864d0c6a 0x3ccc02e8cd909ca 0x61402184c11126) (w 0x22b43f683251176 0x8d437382e11f2a 0x70402788230a56 0xa0a021c5391096))) (q (q (w 0x3ccc63181af1836 0x208c0278043068e 0xf429582e11f2a 0x14e442580470382) (w 0x8d4373822300ae 0x10e1ef8770807b 0x348a023c0e71169 0x124098404f832e)) (q (w 0x2c045f182e91bf6 0x17600289430c6a 0x2c0a048c00505e9 0x4c600284c50986) (w 0x15f209dc18d0641 0xc27788b90f4a 0xb94173829b03a2 0x25820bbc5d311e2)))))) (q (q (q (q (q (w 0xc21d8485075e 0x31ba0c6c9bb0226 0x7064dd838b0316 0x32140d783af08c1) (w 0x26ec3ce81c1070a 0x17020c6c18d09de 0x1b6002806d00ce 0x140ab8b7902a5)) (q (w 0x77625584e48383 0x6940d58e390f41 0x16c085808e840f 0x54a12bcbe31602) (w 0x4fa12ec2e5133a 0x1404698413f8302 0x1c9444942938016 0x15140a242f58982))) (q (q (w 0x2e0c15a851c828b 0x6346b083af03e6 0xabc74a432188ce 0xa4a1adc0190006) (w 0x2a0421d803d1136 0x3bc3c38a9f03ce 0xd6c483818d055e 0x25341af84ce86d7)) (q (w 0x195417d82c10d12 0x16fc2068409068e 0x21fc39185410556 0xe4422287ad08be) (w 0xc444983dd0716 0x121461883c709ae 0x22ec2d48853151a 0xdac404891f1d5e)))) (q (q (q (w 0x208c425889f031a 0xd6c483852b10c6 0x25ec3d3435f800a 0x1dbc6a8810b07a6) (w 0xf1c27b84d70726 0x30bc54684851366 0x246a1b5c8631096 0x293402c838189c6)) (q (w 0x224c0a287c517ea 0xec422c894d079a 0x14ac1ee838b173a 0x25840778057120e) (w 0x3ba4154835b1096 0xcec2a7414586be 0x10d42798145097a 0x241c774802106d6))) (q (q (w 0xd7c02b852b06b6 0x36ac1c08a72828b 0x253434a87c500b2 0x2e741d88e85079a) (w 0xf1c26a88931e66 0x208c42584c109b2 0x5121b5c0ef0dce 0x14ac17d836b0642)) (q (w 0x25840108057120e 0x5161af8ee91096 0x128c13e80ab1f69 0xaa40a281e705d6) (w 0x3ba41ad884b12c2 0x106428240ab86be 0x85c13286ff0446 0x26cc3b785950c36))))) (q (q (q (q (w 0x208c01180310052 0x62407786e70042 0xbfc17e81d100ae 0xd7c77480ab05ee) (w 0x2ac17e81ad120e 0x6b2011c84b120e 0x19c00440ab9096 0x9dc1538dd70c4e)) (q (w 0xb9c45f80a5057a 0x262c321898712ce 0x218c45d81850fb6 0x1bdc0fe86e702da) (w 0x4ac3c880ff02d2 0xd1c1ac835506ae 0xf41a2833d1046 0x1fb444f87a90876))) (q (q (w 0x440e883250046 0x120c24380291502 0x14055802d0062 0x107c11184188013) (w 0xa1430f872304ca 0x5d40aa803b0bf6 0x12dc25888930dce 0x8401187ed0216)) (q (w 0x1dbc02b8a4710c6 0x88c1b688ba8077 0x2f6c45e88230dce 0x26cc0c487490076) (w 0x121c00480570042 0x2a0401880290906 0x8c3f680ab005a 0x151c3b8400983a2)))) (q (q (q (w 0xee1a2803d0c1e 0x5e2052c3af0e69 0x3efc09540ab8186 0x224c48282c0828b) (w 0x32320bcc7231176 0xcf41a381791996 0x218c34c81450242 0x5520a2c8230076)) (q (w 0x1aa4449894302ea 0x5d645683930a26 0xc3429882410d5d 0x1ae42f786a30606) (w 0x5fc2fc82850a3e 0x2f40708fc30e46 0x3e541798175090a 0x1dbc30287490dce))) (q (q (w 0x2b3446b812509ce 0x227c3d4843b0c1e 0x29445680230fda 0x42c43180090d32) (w 0xf40a2403b8076 0x1bdc3b7403b8076 0x107c7ca8723131e 0x306c32886e714e6)) (q (w 0x1a6405289ef0756 0x208c01187ed0012 0x4ec60d86fe8013 0xc2417189870c86) (w 0x3e54328841f0e46 0x27bc1d586e705c2 0x4ee14d88230fda 0x25820a2c18505c5)))))))) (q (q (q (q (q (q (q (w 0x15c42580090276 0x2671b803d0046 0x2401d884b12c1 0x139209dce3700ae) (w 0x332c4718893120a 0x8c3f68ab514e6 0x18cc3488f331176 0x38dc01e82990f9e)) (q (w 0x8c07f86e71f2a 0xec14d88231176 0x4ec02b8e370012 0x175c4a9889281ff) (w 0x1b9c3e782f30c66 0x1dbc01d829b0046 0x2d2c3a341759176 0x208a0bccc0d0af2))) (q (q (w 0xec09d817902ea 0x38dc02b803d0012 0x174c0a2417581fe 0x1d244bd8c0f0bf2) (w 0x3e54179817506b2 0x1fb444280ff0ede 0x5e4373829b0046 0xf4004803b0276)) (q (w 0x292004ce3700ae 0x24016c18d005a 0x2671b80570276 0xee52487611561) (w 0xf64828e8b09c9 0x4c2052c1d70d2d 0x1a342cc84e5057a 0x17e446783b911e2)))) (q (q (q (w 0x3fe5808ae915ca 0x227c41181850302 0x4c209dc8bb0fda 0x166c27282bd077e) (w 0x233c478868d0b32 0x4c60a9825d0bf2 0x8aa004c009123d 0x142e64145800a)) (q (w 0x5e600285ce82eb 0xdf20bfc00516d1 0x1432c41fd800a 0x8ae00289ac842f) (w 0x181a13ec0050cb5 0x142e04285800a 0xaa600285c4854f 0xb0a160c0050bb9))) (q (q (w 0x140ea42c3800a 0xbae0028da483ab 0x23ca181c0051bf9 0x14315430d800a) (w 0xd7e0028e0e8643 0x1eca1b5c0050f11 0x1420d436d800a 0xe06002852e86fb)) (q (w 0xb221c1c00508a1 0x1469042c9800a 0xe1e0028fd6870b 0x1092102c0050409) (w 0x14207438d800a 0xd0e00283428773 0x9221dec0051099 0x143304249800a))))) (q (q (q (q (w 0x25ac0248152800b 0x19344a185ed040a 0x1c8c2728a330d2a 0x3ac07084c10fda) (w 0x227c2d684bb017a 0x200c243843b0f52 0x4dc27243cd8302 0x233c2f4868d01f2)) (q (w 0x30c31d8bb30bf2 0xbf209bc1810612 0x390a1e8c2af01d6 0x1b9c147829105a2) (w 0xf7417980970d9e 0x135c37f874307e6 0xe4c1d7841309aa 0xe44547848510c6))) (q (q (w 0x4dc39183b101c2 0xf3408581250e92 0x208c425814f0302 0x200c24388d71126) (w 0x10ec54083d10fda 0xb441b7876e85a3 0x9c2168c69911ae 0x221b7c6e704ea)) (q (w 0x381c78442d185a2 0xf36246843c875f 0xba2135c14f04d5 0x6cc78f43d18546) (w 0xfce21d84ba87cf 0x286415182a70455 0xe45b642a385ca 0x9fc0308260854f)))) (q (q (q (w 0x9fe40a887680c3 0xffe18585690b31 0x1a442378d7509c9 0x103e321864b1332) (w 0xf0400984c50705 0x1a4407d80f909ca 0x97402486330bd6 0x30c0bd87c705ca)) (q (w 0x4c08d80048707 0x3ec0a9896b09ca 0x5ec2f585d70d22 0x178460a40058186) (w 0x3e40508453016a 0xdaa009c2bd02f6 0x5426283bf0546 0x54c4b584e50236))) (q (q (w 0x179c2f688cf0d2a 0x166c17382bd0026 0x143688633143e 0x12640bd80c30706) (w 0x219c1888716800b 0x36541ef83e68027 0xdfc1ba8440802b 0x2d6277884e8143)) (q (w 0x1d5a0bdc1c70edd 0x8f20e3c7f30302 0x6cc220423d9796 0xa8e0d7837f06ea) (w 0x175c345897b02a9 0x18845f8810b0f2a 0x99402b85a10b72 0x108420081d7064a)))))) (q (q (q (q (q (w 0xdd41bc82230ef2 0x8f437382a30d26 0x8f60d981af06ee 0xde61cb848d1399) (w 0x8f41bfc1a30f31 0x33143cc423d8546 0x1792151c1af09f2 0x1a0a1c1c98509b2)) (q (w 0x2c5a1dfc72307ca 0x3b9c37343c1817a 0x35e15480d68803 0x106e070803905a9) (w 0x15fa212c0b90715 0x1b9a165c2d70596 0x29a47af442788d2 0x10f6154865e8863))) (q (q (w 0x11067a38d5308fd 0x1b521d1c3a30715 0x39c0c380c113e6 0x64c44740c180e6) (w 0x5a2222c81f0df6 0x306073816d0182 0x39c0c780730855 0xa9c1c840738182)) (q (w 0x5b444882ed12ba 0x235c4018073001a 0x110c24e82ec8183 0x344bd88030182) (w 0xec422140c180e6 0x1cc00682ed12f6 0x4941ae80c0854f 0x14b2060c07312f6)))) (q (q (q (w 0x3594779442b80e6 0x3040a4842b1556 0x154049807718be 0xa9c006816d0722) (w 0xbb44ae803912f6 0x95400540c180e6 0x52604d8149042a 0xe2c00583a51409)) (q (w 0x14e006805500a6 0x14c12acf4b0125 0x106c08081070172 0x257407080390182) (w 0x1cc0b682ed12f6 0x5b401c82548183 0x1cc176807312ba 0xa9e03982ec84ab))) (q (q (w 0x41c08080b900a5 0x3844ae80390836 0x1cc0b68255054e 0x38401c844080a7) (w 0x5b4029816f02e2 0x3b2c447405380e6 0x194c29180088173 0x75c33782630c3a)) (q (w 0x1b9c13a805b0172 0x220c039895d00ea 0xbec09681488203 0x147408086450f56) (w 0xa40a180e10fa6 0x3f2406088830056 0x26c03b8b4b066a 0x5b401c809300ea))))) (q (q (q (q (w 0x25ec006839100aa 0xa6039805312ba 0xbb2015c1c70ffd 0x1d8a014c0730052) (w 0x14e1388273042a 0x156091851b0f31 0xe2a039c2a30a9d 0x1d5a049c9bb151a)) (q (w 0x224a060c73102e6 0x10dc23d410182f6 0xd7426c83f2825b 0xbb425781830246) (w 0xa402a85ac8293 0x52406e80291e26 0xd742d1870a80ab 0x304729405580aa))) (q (q (w 0x6da060c35d0b46 0x6da02ac02900aa 0xebc0b241498052 0x60c0c380dd066e) (w 0x1540a4802902da 0xcdc0c888f48053 0xa44f98537031e 0xa60b680550292)) (q (w 0xa6202ac4311981 0x5266bc80e70546 0x6cc1ae87c31e25 0x13c0cb8b3702df) (w 0x3184242404f8292 0x7e47a941498906 0x5c64108f551eba 0x6320b9c0e1151d)))) (q (q (q (w 0x18d4172417b817a 0xfa40fe8878836f 0x166c05880af078a 0x3e407d84e50c7a) (w 0x261c2f586910d96 0x6414d82e50c66 0x2be24c83110006 0x1b9a058c22f0dcd)) (q (w 0xa6c2b740f994c6 0x3ee0eb8b4f05d2 0x1a320e3cc930dcd 0x146559805105b2) (w 0x7e640c82df0eb1 0x47a0fec29d0dcd 0x2b040ab832b026a 0x336436984471286))) (q (q (w 0x21cc2c285990476 0x31418b84550852 0x47e0db8680818b 0x1b2c31a87df05c9) (w 0x95c37341358da6 0x23e04786e6836f 0x11ba0e3c257038d 0x23c42e9867b07fe)) (q (w 0x8be2e386e6842b 0x17ac2eb86430409 0x8ee69a86e6840b 0x171a12ac90110f5) (w 0x1ca12bc25711a2 0x694132407386ee 0x10447dd4271834e 0xa760698ca28533))))))) (q (q (q (q (q (q (w 0xa9e208872510cd 0x1a7a16cc7af17c5 0x7216fc4ed02f2 0xcd605e80d3031a) (w 0xcde24383cb1ddd 0x2360f789d50119 0x7721d2c52b1f2d 0xcd40bb81310d1e)) (q (w 0x1f540be87ff066e 0xe947cb8801101a 0x1f6a098c5a900ae 0x5dc0a986470656) (w 0x7412c81dd95d6 0x1ff427783350426 0x273c444830b110a 0x3e5c1d281310fc2))) (q (q (w 0xaa098cf1100ae 0x3d942d48131029e 0x422098c131029e 0x13bc45c8b7b084a) (w 0x155c3a941098316 0x7a47f187910446 0x1c920f4c86503a2 0x2c02109cb51089e)) (q (w 0x191c2fc87db0656 0xcde185817704b3 0x6b21d2c79d0de1 0xc840cd81090022) (w 0x2b540a783831952 0x24720d6c7a909de 0x1024478868d0426 0x5542fc88cf081a)))) (q (q (q (w 0x1ed430086ab035a 0x142418b83130e46 0xe9400e848b00de 0x2b540a783830316) (w 0x9ec44f87a909de 0x20f45bd41ad84ee 0x2b541c1810b0966 0xd242c8421389de)) (q (w 0x23c4321859b06ca 0x5542fc88cf081a 0x29cc13b81ad0426 0x122c7f78feb0f52) (w 0x2b540c583a5003a 0x13bc284814f0706 0x234373806f0262 0x6b67b0823f1c02))) (q (q (w 0x61405a8429027d 0x1f0c00e848b0fda 0x3804208813109de 0x1b9a09fc23f035a) (w 0x6b6449808d1fde 0xcd40bb82590039 0x6b43f189ab0f86 0x4c47b0813f112e)) (q (w 0x183a09fc23f09de 0x6b6277802d12c2 0x66c08481f30f19 0xcac194858104d6) (w 0x2b5404686e71056 0x1c04094421389de 0x35f461a84b31d72 0x23240f485bd16f6))))) (q (q (q (q (w 0x53c1098a170c86 0x62c04686e710c6 0x13bc3fc81ad15aa 0x8fc09f882b0262) (w 0x4a406287168253 0x129c0d6801d0916 0x2164433882b0262 0x772062c23f027e)) (q (w 0x1f0c19a801d0916 0x218c06287dd1f76 0x4fc3fc886710b2 0x316098823f09de) (w 0x52094c3c70029 0x27ec09440158982 0x4c4094c3df17a6 0x10a401d40c5818a))) (q (q (w 0x4fe0628c988077 0x7761ef86870805 0x31609880c5027e 0x191a09fc4390169) (w 0x84e3ed81e982ee 0x30212cc4d912f5 0x422060c0c5029e 0x9ae27781f315aa)) (q (w 0x276c0f588471c95 0x2b540c581090362 0xe413580b509de 0x5b409887990213) (w 0x25744bd883705da 0x3040628181029e 0x4c40848f088363 0xbb44bd881102da)))) (q (q (q (w 0x31440c814f12ba 0x22ea060c0c10362 0x62062c725054e 0x30473141098182) (w 0x3974208835a8363 0x9ae0608ef30182 0xa9e01585a71ea9 0xcda190c0cf02ad)) (q (w 0x16b400e432981a6 0x9741958212866b 0xc0c6829b017a 0x328a19bc2c50616) (w 0x38c419b801d0652 0x9ac0d881090262 0xa9c0608ef30182 0x1ea2135c0c1029e))) (q (q (w 0x9aa153c1a51fc6 0xb3c15843378a56 0x1b1c0d942cf88ca 0x1f0c1a4c43b15a2) (w 0xcdc0608e6e874b 0x156c3658e34878b 0x191c5718369130e 0x202400181770536)) (q (w 0xf14069830b0652 0x9ac06083a5003a 0x4c408481b1066e 0x1e62084c0c11de6) (w 0x4244ae8181096a 0x502084c14f04d6 0x279a084c1090182 0x23640aa413180b6)))))) (q (q (q (q (q (w 0x108c47386ea8363 0x13cc4048e3110da 0x21f42d1810900ae 0x92c2a9426b8032) (w 0xc4c18a83611a92 0xcde2958cc88653 0x38e0718c1b02dd 0x10443fc8c1b0d75)) (q (w 0x5be08e84231db2 0x26642958c970fa9 0x1c94208868d0ff2 0x23ec0b7801d1dde) (w 0x1ff425584ad023a 0x342c12a411d8ffe 0x9562d4816f8a56 0x121c2768ef50905))) (q (q (w 0x23c4160859b0d3e 0x191c05e80cf1196 0x23943ed8a610c86 0x221429182550b16) (w 0x248447d893b04d6 0x1e4c195832f0212 0x239453042558b52 0x9540b7858b1c32)) (q (w 0x4742d4832f0656 0x5be07581a2823b 0x1f0c36780431c61 0x42c2d687ff02de) (w 0x95634687248087 0x1cc21b0c52b1f11 0x1b4c21483431c9e 0x34c2458e350372)))) (q (q (q (w 0x5f440485230ffe 0x10c00e83610faa 0x9ac084880d100a 0x16b2021c10b023a) (w 0x54420741b982de 0x5460858367144e 0x329a1a1c52b1189 0x76a1b0c14f1c82)) (q (w 0xd946fc8513062a 0x13b43268669124a 0x1a7c30886810cfa 0xf9416081750752) (w 0x46420887a9115a 0x37c38b41db822a 0xb0617f8317187a 0x6ec373828702a1))) (q (q (w 0x2c6418983150582 0x216c3c5852302ea 0xf4c0ed886310be 0x136472784bd0852) (w 0x142c008801d06c2 0x44408581a30372 0x3b4c16e81150232 0xcc419585a70686)) (q (w 0x47413581090a56 0x34c19a41158086 0x2a4c3978a61017a 0x22ec1ef88c28233) (w 0x1f6c58f41519cc6 0x122c1f886810c9a 0x1d2c1858b188373 0x122c0dc83df0fd6))))) (q (q (q (q (w 0x10a400e81511da6 0x136472784bd07e6 0xcbc19581150232 0x47402185a70222) (w 0x9ac084814f0216 0x202419b8ed28087 0x7477780fe8223 0x4567188ed281ff)) (q (w 0x1c3c74381370009 0x16406877b1002 0x2f7c3ce85d50365 0x38e1c880e309be) (w 0x21fa08cc9c70715 0x46421b858d059e 0x2fbc03e839101c6 0x194c32340e3939e))) (q (q (w 0x75c09bc5f5023b 0x108c76c80e30dce 0x1407f80e38a46 0x1ff440688010fee) (w 0x202408a8ed30faa 0x10c402811102fa 0x14a002c10904d6 0x7b467782fb0556)) (q (w 0xaac6c940ff81d6 0x7b466986dd19f2 0x54649e838a822b 0x76e61e869b00a5) (w 0x1a6c0ed82ab05f9 0xa1e1558b5883b7 0x3b4a167c4111da5 0x14ac195c5a91a16)))) (q (q (q (w 0x14084832a865f 0x343409a859a8657 0x16a441980e3015a 0x23ec29188e515de) (w 0x234c193825c815b 0x24840568ed281c7 0x247c0718e19065e 0xcbc57788e50656)) (q (w 0x9ac08480050b52 0x12241dc40058086 0x94404940ad82f2 0xd1c7bb83dd0a82) (w 0x1f6c36783c709ae 0xb143e18853151a 0x3fa09ac3830876 0x3fe76981a311ae))) (q (q (w 0x24c128c3dd09ad 0x68c0b7849b0762 0x3fbc7f482890576 0x10ec01180ff0dce) (w 0x22ea049c52b029e 0x2f40ed40ff859e 0x293445680750c7e 0x14ac76981a30822)) (q (w 0x11b20b7c5f90cf6 0xf4c25c84291dd6 0x3fbc17a83e51966 0x14ac07f816f0dce) (w 0x53c1c18093003a 0x17ec33485f90cf6 0x3fe0aa88cf0d1a 0x68c28582c115d5))))))))) (q (q (q (q (q (q (q (q (w 0x218c7f486e71da6 0x14ac0aa80ff10ce 0xe5c36c872681ff 0x76a08ac8b1022a) (w 0x68c08a816f1fe2 0x16c03786e71da6 0x2f41608296822b 0x3b4c0ed81a30a16)) (q (w 0x5be295886310ce 0x278c321832906cd 0xcca0edc5fb119e 0xd2c11285fd0c6e) (w 0xc3431481bb054a 0xc540ed81530196 0x68c28587cd0626 0x5bc37382810512))) (q (q (w 0x218c42f885b0f16 0x3fc02d811510ce 0x14ac16e8093003a 0x4442d3814f0706) (w 0x24c776835a8127 0x9ac29580430212 0x3c841d44093800a 0x3fe0d1850b0e4a)) (q (w 0x3d82088c2490e99 0x45609a80bd01c6 0x233c3218f670616 0x4d6162814f02aa) (w 0x4520b7c2510721 0xb14185814f0c86 0x135c0188b70822b 0x2f454684851862)))) (q (q (q (w 0x3d9c08a88cf02a6 0x4d402d806f0dce 0x53c1c1843b0f86 0x18fc652411587f2) (w 0x17e433d8f671da6 0x45400e829d02a6 0x24c021810907f2 0x44208ac26b000a)) (q (w 0x1ec445384c109b2 0x20c76a8fae8223 0xf7c1f38fe90dce 0x3b5209ac92d0852) (w 0x10a409a847300b6 0x44444b4135925a 0x2c042fc867b026a 0x219c1b8801d01a6))) (q (q (w 0xe0c40688bb0fe2 0x5bc38b4111829e 0x2f40618853151a 0xdc418587f901c6) (w 0x53c1c1843b058a 0x3eec14e80e282df 0x2f820edc7dd0ff2 0x39843ed8369058e)) (q (w 0x1f540be88090b56 0x17e447888010ef6 0x1f8a112c8cf0c86 0x1fb409a84c10e4a) (w 0x233c34685f90cf6 0xc2c071413582a6 0x4240a98225026a 0x38e29c84a704d6))))) (q (q (q (q (w 0x6c200ac0150e49 0x1f8c00a86951286 0x740ed80e301a6 0x10c08a811102de) (w 0x38e13580050126 0xa6c1858ae50039 0xc73787c30223 0x1caa08ac6cf1cc6)) (q (w 0x38c08a41358c9a 0x42402180050126 0x1d4373400584d6 0xe7424d81508087) (w 0xe4453c838a80eb 0x1d603a81488127 0x3262071c0051e21 0x38c00281dd000a))) (q (q (w 0x3132002c0050282 0x100c1c98b0500fa 0x424769407d87fa 0x3c44002c0050302) (w 0x4260028c9881c7 0x38c08481dd0281 0x9c41c04005800a 0xa2c1b440e38c46)) (q (w 0x1ac1904109860e 0x4560f98db880d7 0x11fc24184350745 0x5be0f5879082a3) (w 0x62a0a8c39102a1 0xdec050418b8eea 0x101c6018c008143 0x6ae0d582de8363)))) (q (q (q (w 0x46602d893d0231 0x1f20edc4111bbd 0xf7c00a868d1196 0x7ee0fd809880fb) (w 0xe6201dc03b14dd 0x34c06780c9087a 0xb9c15c836a819f 0x1240eb806905d2)) (q (w 0xe440e680928093 0x1e74049c38b073a 0x1240ab41cd95ae 0x8964a1863502a6) (w 0x1ca124c3110b35 0xaa42ef4073801a 0x2a14436407180e2 0x1c5401e425187be))) (q (q (w 0x121c1e588de84bb 0x31c2e88a1e84d7 0x1382009c7170026 0x924406428b9492) (w 0x10cc38b42498e1e 0xac42be42979662 0xdec1bb8a9c853b 0xaa62918dca854b)) (q (w 0xae605285230e45 0x3cea160c523077d 0x96c0fb42df8366 0x8d611a86e683ef) (w 0x1b9a0f6c1ed0dcd 0x7c437340838106 0x78e0f186e683e3 0x1b9a03fc07f0dcd)))))) (q (q (q (q (q (w 0x9cc373426d84da 0x7be0f786e684e7 0x1b9a03cc0790dcd 0xa4437341e583ca) (w 0xa3e14786e68523 0x21a14ac25b0529 0x96c5cf408784b6 0xcae4de86e68643)) (q (w 0x1b9a197c25b1795 0x301c37343319882 0xcd661f86e68667 0x1b9a0fac25b03e9) (w 0x330c373433797ee 0xd2e59986e68687 0x1b9a1adcc0d0dcd 0x26fc37343618c0a))) (q (q (w 0xdae6c486e686cf 0x1b9a044c25b0111 0x13f437343839a8a 0xe8e29f86e68733) (w 0x1b9a1d2c25b1b0d 0x3b8c37343b196e6 0xf1e12d886c878b 0x1b9a1e5c25b1a25)) (q (w 0xfd437343e78db6 0xfd612d8f8287e7 0x1b9a0e7c1cf0dcd 0x2f6c37343ff97fa) (w 0x8c611886e68807 0x1b9a09ec13d0dcd 0x3bc373440792f2 0x102625086e681df)))) (q (q (q (w 0x1b9a20dcd9f0dcd 0x3ce437344259f72 0x10c67e986e68857 0x2a2129c2530dcd) (w 0x1db437340a984b6 0x10d67d186e68867 0x13ea21bcd3f0dcd 0xf54373443d84b6)) (q (w 0x7860f086e687ab 0x1b9a042c25b0109 0xf3c37344418c4a 0x110e33986e6879f) (w 0x1b9a126c25b0499 0x1ca437344519a36 0x11563a086e688a7 0x1b9a22cc73b0dcd))) (q (q (w 0x3124373445f8d36 0x119628c86e688c3 0x1b9a170c25b05c1 0x74c37341cb8396) (w 0x11a67d486e683a7 0x1b9a07bc0f70dcd 0x96c11e405380a6 0x95e12b86e6847b)) (q (w 0x97a23bc6f50dcd 0x6c4373425b84b6 0x23604686e68363 0x1ca12fc0290039) (w 0x1d440b3407386f6 0xdee014816d02ca 0x544ae8c9b1491 0x7471a86d10d22))))) (q (q (q (q (w 0x1d643b2875d06e2 0x221c47e876b0a46 0x32c400287730ede 0x94223dc0050eca) (w 0xe4c4eb425189e6 0xc40cb8ec088ff 0x9d41c1867702d2 0xdba246c64306d2)) (q (w 0x94402b436f83a2 0x1e461a425188f6 0x946128823e8927 0x1f61b8807d0039) (w 0x3444743890f0491 0x13e3ff804f0856 0x344433b819703f5 0x1a441b484e504ea))) (q (q (w 0x38d436986d10c9a 0x1f4027801d0ff6 0xa9412884230dd6 0xb740be87f30ffe) (w 0x29b4402880d0a46 0xd0c230404f88f6 0x11ec027816d00ca 0x5f409b87f2809f)) (q (w 0x75c406852305ba 0x4de4a0891280fb 0xa40c987fb1436 0x148c02781d700fa) (w 0x202440687f302fa 0x1416e87ff100a 0x3c42027c3f904a2 0xcc423041dd83ba)))) (q (q (q (w 0x65c5a082e483f7 0x3b64369873d0c6a 0x108c71a834d064e 0x16a418585231632) (w 0x292449088850916 0x13c2d481fb003a 0xa2c23d8a6d03ba 0x12ba0fdc47b14da)) (q (w 0x5b4230834308ee 0x194a0fdc47b03f6 0x27f449082498a46 0x2482145c2dd06e2) (w 0x7400a848b0f9a 0x191c32586910516 0x2922145c30b0bea 0xa2c48f86990102))) (q (q (w 0x11ec15282510b52 0xa2e0fd81dd009e 0x31ec79688d909c1 0xc2c16e828b1126) (w 0x244a145c1fb03ba 0x148c0eb807b1daa 0xf7c63988f9030e 0x148c03d8136830f)) (q (w 0x61c4fe89210daa 0x31ca09bc30b05ba 0x4dc48f8f3307be 0x4de12f848b0b52) (w 0xd34354864d06c5 0x31cc273873f0a1e 0xa0427083df078e 0x223c4498c7b11ba))))))) (q (q (q (q (q (q (w 0xc2c0fd828b026e 0x774027847b05ba 0x29b452488fa826f 0x270a0c3c13708f6) (w 0x144c1a683931d42 0x1aa463984e70e9a 0x23ec3db83df078e 0x5720fdc8bb0502)) (q (w 0x7ec0b681911e7e 0x225c45881871be2 0xb7402781dd026e 0xd34012404f88f6) (w 0xb6c2288b190246 0xda209bc43b066a 0x193431a896706de 0x38d458c86d3064e))) (q (q (w 0xc2c09b801d0916 0x3ad42918493026f 0x1cc1288c991c62 0x13c756847b009e) (w 0x356c5038682830f 0x3b4a0eec86b0e3a 0x151c26b4187830e 0x39c5408a8d04e6)) (q (w 0x20240398abb0f86 0x1d220fdc91f00fe 0x2664326848d0e56 0x30d466582c10d02) (w 0x247c09b81fb003a 0x224c456869900fe 0x326418581871012 0x11ec16e804f04a2)))) (q (q (q (w 0x119419a413780e6 0x5b40c8815d0686 0x7741a18798830f 0x224c42c88dd072e) (w 0x32641858187111e 0x4dc0b6802904be 0x2314039847b009e 0xcb423e4073809e)) (q (w 0xa040eb807d128e 0x4de2fa86431192 0x1cc02782511d6a 0x1d2409a86a8830f) (w 0x134c1c98123147e 0x39c2428a8d09ce 0xb7455d87c31006 0x4d634c891f1012))) (q (q (w 0x22b415c8991077d 0xe5c4898c351996 0x1a642858135003a 0xb747ca88ad0616) (w 0x11ec0c3891f10c6 0x13c1288c990616 0x4dc449413580e6 0x32641858135111e)) (q (w 0x4d6039804f04a2 0x1fe47bd832712cd 0x1b4c1cb864d0c6a 0x148c0eb8e351226) (w 0x1a4a0c3c48b0616 0x23e4490812302c6 0x38ea0b1c16d088a 0x3ccc48f86ff0246))))) (q (q (q (q (w 0x6440ae8163030e 0x32640b6847b0326 0x13c039813504be 0x35403380ac82bb) (w 0x2a642888913019a 0x216446e8281072e 0x222c447889318f6 0x3264185815d0f2e)) (q (w 0x13c16e813504be 0x13e02788c500e6 0x24a033c3931769 0x19c51f40738936) (w 0x75c4c388cb05ce 0x2760e8809c80cf 0x2b8a056c3ab083d 0x15a09ac365131a))) (q (q (w 0x3043ab8a6d1492 0x57611f804f0b46 0x1fe400a83df1485 0x1a4440687ff0822) (w 0x20242fa80570c96 0x57416e87f302fa 0x1c2a00ac5a3009e 0x562d1801506ba)) (q (w 0x3a1c38784791849 0x63405e80dd016a 0x13bc060849505ba 0x376406804f002a) (w 0x7f416e88ab05bd 0x576027801509de 0x14841908c4b0379 0x23c42088e350ff2)))) (q (q (q (w 0x17d406e8647003a 0x1fcc0be88090ffe 0xb7445580c1092a 0x13c00a84ef02ba) (w 0xb4042818c81bb 0xf1c788408589de 0x540ae8c9909de 0xe4c0fa4163809e)) (q (w 0x61e05e80d908e2 0x11f4193832d18c5 0x113c0bf41938502 0x1c94395859907d2) (w 0x261c34886430d96 0x32042be41bd8c66 0x6f44b3829b064e 0x64c44f88931dd6))) (q (q (w 0xe2c1db8b7b03a2 0x22ac253813f15aa 0x574042801d09de 0x37416e804f002a) (w 0x22e20dec1630616 0x191c0e888f11c16 0x247c27085f50326 0x740b1830b037a)) (q (w 0x13c00a815d010a 0x1e6a042c0dd05ba 0x64c09f8ad503a2 0x203416e88ab11f6) (w 0x13c00a84ef1176 0xa6206ec82702ba 0x225c06e88fb04b6 0x540ae80851176)))))) (q (q (q (q (q (w 0x21a2042c2dd009e 0x84419040dd9816 0x64e277821f1172 0x27d40dec20f0f21) (w 0xb9a0fdc10705aa 0x7ec05e81871322 0x61a0fec2dd03a2 0x14840838e351336)) (q (w 0x14dc0fe88b90d5a 0x5b427781910916 0xc2c16e819304be 0x7d41c48632830f) (w 0x2f406c82e7016a 0x30424a81d103f6 0x13bc0c9808502da 0xb74027801502ba))) (q (q (w 0xe9429d829c816b 0x2d46be81c50386 0x540ae84ef1156 0x1e6205ac2dd009e) (w 0xf7409f838b074e 0x356c612832f09c2 0x61c05a8537043a 0x97c06084950616)) (q (w 0xa40c5815d09de 0xb7402788ab010a 0xb7a09fc163002a 0x2d417f810701b2) (w 0x4fc44b81910a6e 0x30424a818b02c6 0x214014816d1156 0x13c00a815d0326)))) (q (q (q (w 0x1544104401585ba 0x21600a8de4809f 0x393c0a3845b087d 0x2744b340b589b2) (w 0x1b4c326863506d2 0x743758e3500f2 0x1b3c29187c30846 0x20243f980851d3a)) (q (w 0xa6c403893b1cc6 0xb740be80150006 0x63203cc0050eae 0x109c4b0409d9ebe) (w 0xc03c8e310fee 0x1aea03cc0150ffe 0x1d5c4028e311896 0x202403c800500fa))) (q (q (w 0x2a203cc0850ffe 0x38a4158407d863a 0x93c00184d90246 0x1c2c0b6801505ba) (w 0x1e401587ff00ca 0x8a409180f68057 0x143437e8b19069a 0x5c43e181370846)) (q (w 0x3a74732830b0e96 0x3bcc74a85a7139e 0xb7436781411cc6 0x14042802b002a) (w 0x104479e8e5c8057 0x22ac7798e951cca 0x5416e80050056 0x9dc4a34015810a))))) (q (q (q (q (w 0x14ac01b402b844e 0x54295875480cb 0x19600a8065000a 0x224c4478d5b0d91) (w 0x6cc4b0857c80f3 0x14656408582be 0x19468a400580ca 0x3de0328e928183)) (q (w 0x48e0328015163d 0x30d207bc0f710f9 0x4fe15d81379996 0x332c4978a750e45) (w 0x14a0a0c823051a 0x1fc1b582fd0556 0x68c00681ed01ca 0x14e07b8123000a))) (q (q (w 0x140f783cf0745 0x14c091808d0142 0x104415d405381ee 0x304208813e811b) (w 0x48c03280530346 0x3a40c640c1800a 0x30407b80050246 0x51e0328e5c827f)) (q (w 0x37742ab85150ea5 0x219427780651b8a 0x57407285f282bb 0x1407b814709de) (w 0x2842f98f2a828f 0x10440a340a189de 0x30609f80c10246 0x504141805f1b55)))) (q (q (q (w 0x19440488230c9a 0x17e00a87ed01ca 0x111c1fd806d0455 0x11b41e983e9014e) (w 0xf9407f863f018a 0x8c48f801d1dd6 0x19b43408695081a 0x1445681a300be)) (q (w 0x1fb4431889f0f52 0x19402980f7002a 0x1a62029c0c11176 0x543f684ef0be6) (w 0x30407b80531d2a 0x5406087ed1fc2 0x19461a4053800a 0x1b60298ed280bf))) (q (q (w 0x1f8a053c0531de5 0x1e62050c0150142 0x1b405380a101ca 0x3dc02980150fc6) (w 0x3b147954053800a 0x14c322800502da 0x212a002c05f002a 0x14032882b1f8e)) (q (w 0x5610b8bec800b 0x63c29b8ec51ec5 0xc94002405382da 0xc45238d1480bf) (w 0x2064343827308d2 0x3452018c005046a 0x20640d1845f0762 0xc600282350062)))))))) (q (q (q (q (q (q (w 0x242032c4111355 0x367426485890b0e 0x191c32488f113c6 0x1e2c42d8859045e) (w 0x154471f886310ce 0x1b600284f30812 0x7413a802111d9 0x22f412b810b0696)) (q (w 0x8d43f6876f030a 0x161c1dc4091800a 0x233c47883871b3a 0x7432186470042) (w 0x1cfc4d58257045e 0x1f8c3b2888b0f2e 0x3da4002897b0822 0x153c1ef809100da))) (q (q (w 0x8d42798bf512f6 0x2446c180050062 0x153c5fa83df12f6 0x14018823509e6) (w 0x8ec04181b280db 0x1411a83df0362 0xe6402d84688123 0x190c42a88cf070e)) (q (w 0x1e2c39c822f04ae 0x2447dd87dd0ebe 0x95c43a4091800a 0x1fb4168876f030a) (w 0x24416780a1800a 0x129c5fa85ab12f6 0x1b401882350a72 0x141a036c05f000a)))) (q (q (q (w 0x68c212872d05fe 0x352435e8ed30c9a 0x10242a8823101de 0x25ec6c1800509e6) (w 0x2fd41ef845904ea 0x74c2a7836104da 0x3bc018823509e6 0x16c2018c00500da)) (q (w 0xc441281e1055e 0xc6002823500da 0x2f5a021c0431869 0x62426c8e4f16ce) (w 0x1409283591b4e 0x246156800480db 0x12053c3550009 0x8d400240c18466))) (q (q (w 0x3de092800481df 0x1207fc1270009 0x48400241238676 0x49619e80048243) (w 0x12093c3410009 0xd64002413f867e 0x51e1a280048283 0x120aec05f0459)) (q (w 0x2c4002415f855e 0x58e1ab80048163 0x120b8c3390009 0xcac002417d8f0e) (w 0x63e6928004830f 0x120d8c7ef0009 0xd8400241d386b6 0x3e607c800483fb))))) (q (q (q (q (w 0x12107cbf50009 0x209400242118a02 0x87e4178004843b 0x12113c05f1a1d) (w 0x11ac00242298a0e 0x8b602f83528457 0x12117c3cb0009 0xfcc002423187ce)) (q (w 0x8d645780048467 0x1211dc3ff0009 0x28e4002423f8806 0x4f609e8004849f) (w 0x12128c4090009 0x164c00242578836 0xa2e3be800484b7 0x120c4c1890009))) (q (q (w 0x19ac00241c98392 0x94e1298004851b 0x1214cc8710009 0x22f4002429d85a6) (w 0xaae02f85ca854b 0x14a205fc0bf0009 0xfb400242ad80be 0xac63048004855f)) (q (w 0x1215cc7ab0009 0x178c00242c18d3a 0xb4e21e8004859f 0x1216ac3d50009) (w 0x110c00241e183c2 0xbf632b800485b7 0x1218ec4530009 0x2fcc002432188aa)))) (q (q (q (w 0xc9e44d8004864b 0x12195cf170009 0xebc002432d9982 0x2de05b8004865f) (w 0x12198c8150009 0x24440024335894a 0xcee20a80048673 0x1219ec9b30009)) (q (w 0x369c002433f88d2 0x23e04780048683 0x1202ec05f00b9 0x6dc00243459f6a) (w 0xa4e1498004836f 0x12168c2d10009 0x71c002427f84fe 0x1602a8004838f))) (q (q (w 0x892024c05f0091 0xc400c405580be 0x351c2bb85be80bf 0x62426c89811c9e) (w 0x12ca0c4c0f70282 0x48c04189810f96 0x17c01880030546 0xd361488436844b)) (q (w 0xb3c15186a5186a 0x89601882250162 0x258421a80830bb5 0x89401880030107) (w 0x235c540827286a7 0x89402f843b12c2 0x2b921aac0310006 0xeec68a41ff83fe)))))) (q (q (q (q (w 0x42c1908127068e 0x2c7c65881ff01a6 0x7fe00e80030536 0x184c1a3810b024d) (w 0x20644d580d30776 0x7fc3f18765112e 0xd5400e80030536 0x7fe1a982250062)) (q (w 0x25ec112c189041d 0x17e018805f03fe 0x17c0ff806d12f5 0x17c107897a80bf) (w 0x57c001405f83fe 0xc402f81ff8032 0x22c433a88668063 0xfc44d4848b0ee6))) (q (q (w 0x3bc00c405f803a 0xd56018805686a7 0x34c71a81cb0da5 0xc2c00e852303c6) (w 0x44c73581af0d4a 0x38dc10587c11e9a 0x399c07780b1059e 0xd3411841cb81de)) (q (w 0x25ec4ae80b70282 0x3bc0e586de816f 0x2de1aa80b70062 0x10d40b181e30f21) (w 0xc94093814712c2 0x10c4b04163816e 0x4d400e41cb811e 0x1f047a681130616)))) (q (q (q (w 0x28441141358416 0x58c0e581348143 0x51c14d83470642 0x49c018814112f6) (w 0x48c00140b7816e 0x51e05b80ef026b 0x20c09281410255 0x20e01880b7028e)) (q (w 0x2a040e485790249 0x740fe833f04b6 0x3bc0aa81b700b6 0xd1c3ed8c868257) (w 0x16fc11983e0828f 0x15d42648551030e 0x51c12b812504ea 0x17ec46789e30c86))) (q (q (w 0x74c077810b0256 0x23040508cb1163e 0x20c05b80310142 0x44c08840a186aa) (w 0xc3e0820b1e9a 0x42c01880a11cce 0x3b4c0418f57016e 0x9f4175817e8107)) (w 0x74c01f81a28143 0xfc0188edc807f 0xfe041803109e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1917106),(2,8080642271673828196503),(3,8671010155020405497970),(4,14631493744),(5,98967590600839),(7,9664774177),(9,562208948047744981385957424722851297607735),(10,2028448957264014182868043046445090),(11,15704932439),(12,1917043),(13,128657491460124),(14,1753174),(16,14429347855),(17,14429905008),(18,1277980),(20,1761313),(21,91277847448042775972798509),(22,1058472920454586482),(24,1035948323838869550),(26,15705260215),(27,12215115830),(29,581898014790398278840720031775),(30,106393515609148617009143896),(31,8671005649221016510510),(33,113259295334446),(35,968387730009702535),(36,6287829258592844106737360927113231),(39,61149295034321960945753504327458455586),(40,20106906153539448682002546451022028822),(41,824246153184288801),(42,1072090532207275337998464704534),(43,1785971),(46,8782565635006296249892509514383366),(47,846820508001962254345635110994),(48,11142189240628413808657),(50,100063142076473),(51,1022603459960624828984276213807),(53,10551893424771143294983),(54,120410349068445),(56,193128923104871765245213884422),(57,64987400675173820775186546),(58,581896805864758844486900105330),(60,569517101210979495857980039200),(62,8523364149785366093871),(63,87420772081710),(65,1035934579138215982),(66,16375660658),(67,7637843851061799026735),(68,927828394321764399),(70,569514683359304238352367476768),(71,129202952192046),(72,12148170866),(73,7933054828629255012505),(75,53198565936812241898799239),(78,8523364142638339186802),(79,113812943544455),(80,16617236434259185334456749113185886214),(82,93696215596118192817561625),(83,1548469),(84,8523413693780991590447),(85,23878683261842329021177881),(86,968387733029593223),(87,4746383458970722347661785047441430),(88,11611234350),(89,127243907144476693860114454),(90,66196584677129196416483443),(92,126454441230369),(95,53801368229771473083162638),(96,15772000427),(98,12987435622747251335200),(103,193140409412957761349448032266),(107,212942008510136900825406062598),(110,71032915316054894205812850),(113,1072086299564922611997035716622),(119,15771983918),(120,14161666199),(123,14698127515),(124,95118091730990),(125,7261870192064704909931283600498710),(127,14698143899),(128,10604118049),(129,8560262145931733958791),(132,11806425149669825126432),(137,15705260247),(138,1044962121572868231),(140,8670938105125499584527),(142,794794079433583558814008270886),(143,1544765462205054998),(144,10671595675),(145,12013887643),(146,12617924778),(147,12617859226),(148,129208120205519),(150,972895731307823218),(151,100617193595030),(152,127007485648911),(153,26297162157928485549760526),(154,15704875163),(155,113260369223815),(156,8117414156033902870561),(157,3691680832047063111296943720226842),(158,716156463122956334),(159,12617924762),(160,1548445),(161,10604183585),(162,264949393471234821048244518918),(164,968387732626915470),(165,99740549559798609098661898),(166,100066161795102),(168,69823546725035202713952406),(173,113647513365766309310562358),(174,1342130966025822218),(175,12282388594),(176,11437274089914821189654),(183,1040430481513177223),(184,12684976283),(185,968389382498361479),(186,1823976541990764550),(187,127247965455200005283831830),(188,1841990940500246534),(189,127008022347799),(190,100616455241842),(191,30226576990133590396829724),(193,10470228001),(194,12214730809),(196,8634062628625394671730),(197,8671010165468786344050),(198,127008022642802),(199,120409141100703),(201,8671010146222164820015),(209,126456119214177),(212,247723820377620494),(213,4206335084793312657414),(214,8671010166568365080690),(215,13020520582),(216,846778446986297459),(217,1859718),(220,313094008879944621460635212745380939137056),(221,14905419600110310195234),(222,101716906573991),(223,1058466318485561408),(224,1002817873374779577945752330262),(227,708172730073229160141054795798),(228,15235260584),(230,71032730799068513089822834),(231,810742502202130478),(233,1058470171877425198),(234,255045873156951779398740230154),(237,69520835506116806979215399),(238,529884280459868606545678237751),(239,10847144912192706764806),(240,1058446529088340014),(242,127004935774254),(244,97024819964834275916177430),(246,100616522227758),(247,127005875298350),(248,127004801294382),(250,8523413684433464639535),(251,1035927981128998959),(252,8670789456647290773568),(253,65288709626221914680901768),(255,1917111),(257,86743637538542289527496718),(258,4784070647042639330752900292227786498428289034),(259,1612415116274950179),(260,61146921975065661993044060364001869858),(261,128657491673142),(263,14698234013),(264,100617327837352),(265,4685536234389827135951622015025174),(266,1042382087327481035551121268758),(267,1824012830304206920),(270,103366375325810),(271,101167352037490),(274,1053962723220758642),(275,91284894117780385517895718),(276,828762948294066311),(277,15168086130),(278,30225396227354094496661532),(279,1053948975768453167),(282,100616723710066),(283,8523413693231168536719),(284,113647513257681569198833694),(285,129205233991726),(286,94017237704751),(287,129204562903086),(291,10551947455322220773387),(292,1042382087290700146190479450150),(294,8633846421756474097711),(295,120960977617055),(296,129758144512046),(297,986388934379495470),(298,15200662105624071036960),(300,121510733004833),(301,129203958825006),(302,871575679870145488131092840480),(303,704545),(307,8634062633025789968498),(308,279800745413397015364444094489),(309,968387729539514457),(310,96768433111086),(311,1053968771272007719),(312,166029410197518),(313,93469629595694),(318,1837523629186318408),(319,103366442541170),(321,9664077871),(322,1769969634775760968),(323,824258247879999602),(324,927828391099752463),(325,12281856078),(326,15772434605),(327,97318390079534),(328,97318121644078),(329,824253301218672775),(330,11879448623),(331,56829162284100301369451494536578220087),(332,100616790655090),(334,100615649935474),(336,64987548258139110619947143),(337,1400966),(338,100066967896179),(339,1360122824748253219),(340,36574175471421784959795225),(341,282280554021248159845097685010),(342,103669853657478479409840153),(343,128653532029062),(344,53801368292831764477640735),(345,100067639189619),(346,70428452365695938834120819),(348,100614911615090),(349,569514683359232170312969084960),(352,109413688991858),(353,930967483754975380807849967688),(354,986406528108871734),(356,20106885910746344471045829746059583510),(357,115461137539186),(358,1400676665629884454),(359,1917109),(360,14429339760),(361,8486331036853211119663),(362,8670866018390040494126),(364,26296202859673312393682958),(365,1058452575395823662),(367,15503736966),(368,71032915266509249379713071),(373,15089589791726120427526),(374,10604445729),(375,16624574865262352122691598),(376,963870386419859479),(377,927828392173494287),(378,12987503189937143603232),(380,3813581253694423748267124231403134580783398918),(382,1017933376915955826),(385,411077715827796721407849408258558233034758),(390,14942074387581001416719),(398,8523418179786486661166),(399,12416630936),(403,129204898603122),(404,61146942257474661218891827075759939618),(405,106663366615197),(406,120408470012063),(407,85221144535073),(408,101167351783538),(409,113812742332462),(410,66497856874319423049252979),(411,1040428282355720238),(412,14429708334),(413,100616723734642),(414,120407194779790),(416,14698496157),(417,720663361822449710),(418,11611226266),(420,8523418199580179292274),(421,106664440447022),(422,92918464438318),(425,11476557870),(431,15052993577442286829597),(435,932332544376094766),(438,1012721393541430119660534341646),(440,8670956121173276508274),(441,716157013214765191),(444,255044967754003262176997089294),(445,819742553691848737),(446,1824019978203594769),(447,15436537990),(448,8782530966035846037480816169443342),(449,96767157788718),(450,1022662088029581465168818470943),(453,116561924391106),(454,30226687643573136355033104),(455,986406530189901978),(456,977399330331181209),(461,12027736546106405347334),(468,12618036865563303231567),(473,111611974221965),(474,986405979695562867),(478,8782530970267713599941270992846879),(480,57127316186261854995341326),(482,1040455771018821678),(484,2398324453952106733582),(486,31133418915283602346598425),(488,11437499269896189689875),(491,8486322012607902048303),(497,716156463123382358),(498,1035941171509780551),(503,121510666289355),(506,8633846428353745231919),(507,128657491427352),(512,1040432681274703918),(515,932333094467485742),(517,86864707313694),(519,794823699591872109683300106262),(524,13758709875),(528,1687686),(531,127007485648942),(534,2332724718724998253256490438705158),(536,1040445324785672238),(537,716157013416009774),(538,7637825843261164797998),(540,120410819158130),(541,120410953375858),(544,8486434619096227373102),(550,113254932553775),(555,4665484102188652763256395961466894),(558,569514684466311547505743290383),(561,510079051633395754579089604622),(562,87420771352609),(570,537330964634826493988304961671),(574,279794095989347741577211330592),(575,13208765039629923311654),(586,1058472916629209118),(589,968391028141899890),(593,98968060395688),(601,8080592748572950347890),(602,127007485730951),(612,111229661834623443360555056),(619,986403780672684226),(621,968361341395017863),(622,36574175493948582075613232),(628,123617129618052973334986786),(629,711652308370792478),(630,194621209395299),(631,129208120270962),(632,7932924208287813410846),(633,15436898419),(634,15705333875),(635,986403780538417306),(650,11476713550),(659,8080642294766793973914),(661,1695927),(665,128108541436054),(666,15638249640),(667,10200817688),(684,257522661221303457866307723295),(688,931000430673260010152024014902),(697,1916979),(698,134705409581170),(700,124808731189362),(701,134155586912370),(702,134155586650226),(705,124258908258418),(710,16443416690),(718,134704066871402),(726,986406526230118514),(727,2271889873847502041422045460684834),(732,115462613713011),(734,71032915262005098922950770),(740,14315123789751604543522),(745,3449143),(747,3514655),(748,299610809352780439751368302624),(756,3449113),(759,14206428078128464511811598),(761,1040455771018674311),(762,11806425149669892284448),(763,127008761110663),(766,11806425149670160719904),(767,436899197472727065),(773,1860035030454681622),(774,3186983),(775,1017933926738837618),(778,3186987),(783,3481903),(785,3547439),(790,2892087),(794,3547447),(802,12214255649),(806,3547457),(807,118207768879168),(808,129206509478058),(809,1042382087290659613793833115686),(814,10671480896),(820,3481935),(824,412439344547089440561368749610893110755334),(828,26599578134303431016497166),(829,3449175),(831,3514711),(833,12618117929805699014681),(835,1171520),(837,10604298270),(840,3514721),(841,15436136550),(843,11437526309087280939033),(844,1097840),(849,3449191),(850,98967590625448),(854,127008761127078),(857,1097848),(859,100065222270992),(860,23878056036510077672480790),(871,15705358563),(878,100616656593031),(879,15705260128),(880,10589363421503380185110),(882,2398328957001978265617),(891,118211392823431),(900,819738702582046743),(908,1017933376915914866),(914,12987052816778924843040),(922,1058472919313989746),(923,70730203772871276845522976),(937,1062978720179241074),(947,127008760848519),(948,8670987644721400709314),(956,12214911030),(960,1097792),(962,963883580156223566),(966,13825523790),(967,945869733147590762),(972,1097824),(974,124259244089458),(975,124259109585010),(992,15705260096),(996,824246703410585742),(998,299615645461891771489036132384),(1005,11806461178467179749408),(1025,986407080079450226),(1029,1099002568590942322),(1057,124806851977367),(1059,124256962101362),(1065,986407080079573106),(1087,118211795632242),(1105,103916064104563),(1114,932332544376094855),(1116,1058473471284396146),(1121,13825409137),(1124,3383599),(1125,3383655),(1127,3383583),(1130,70730646931632093517693062),(1133,1040450275608043655),(1134,126451421356128),(1140,299616552525263421529146122272),(1141,2941215),(1142,19647110820264355939172366),(1143,118207768879200),(1144,3449209),(1151,279794095952431733781381193750),(1156,13893189647),(1157,113260503490713),(1161,36573843430029008950460454),(1163,126453501706337),(1164,83571877027927),(1169,36574286084320138245832736),(1174,1058466873409683663),(1182,129206509478030),(1185,3547423),(1187,11142297321521979711530),(1188,13892116495),(1189,14508844018487257410486286),(1192,113643491678320666228826199),(1194,833266547921461360),(1198,10604380193),(1200,13020586118),(1203,11437526296992653131814),(1204,14508844018487257410519054),(1205,10551974489564368805902),(1211,19647258394216945615552526),(1213,10604478497),(1216,120410416455834),(1219,3383607),(1223,2398324453952576544793),(1225,195611453197918226425913270294),(1228,3383639),(1231,1292563332980850710),(1233,129206173704365),(1236,117659958714422),(1237,12214599737),(1240,29319845722916825407553568),(1242,118209782136966),(1249,19647258394225192422604814),(1253,2941271),(1260,19647110820264355939139598),(1262,116560246309013),(1264,14508844000472858901004302),(1265,3481969),(1281,968387732895285383),(1292,13872496542212319518776),(1296,1400686012351053880),(1298,128649974456375),(1299,19647258394225192691040270),(1300,36573843362457421347078166),(1305,83567246254135),(1311,13208332681418425950255),(1312,932333094467477639),(1316,129207314800782),(1317,96718529974000387191210001),(1319,13872496541113814548536),(1325,118211393175753),(1334,113810124955694),(1347,113813010833543),(1352,968389382498336832),(1356,31435871654542306642878486),(1365,129207314784410),(1368,129207314800838),(1371,19647110851799450076315670),(1372,932345188155777078),(1374,26599578134303431016529942),(1379,16926990841650492131688462),(1386,129207784661197),(1393,11437373169657520209951),(1394,26296202859679909463449626),(1404,13893189767),(1408,10551929453568162258970),(1416,127008761307271),(1418,1058466873409683661),(1423,113261912268854),(1427,120960977158227),(1430,129207783759947),(1436,927841586380546102),(1442,120960976576587),(1448,931039717331005828323848421448),(1456,972895730301067417),(1463,1445708812874612768),(1469,127008761258150),(1478,123616354638624696635285538),(1483,289712427268365146958739079202),(1489,1040450275608289415),(1500,10201276503),(1502,13097638680886774136866),(1512,569517707961641409315949715604),(1516,12215058489),(1521,10551929453568162258958),(1526,122105197422654854925770786),(1540,1932165742687092768),(1545,1819518578539003956),(1546,222109201236019),(1549,118211392708743),(1555,7600878300365559554063),(1562,1687696),(1564,708186330525489717430808944659),(1578,1058470171944542378),(1580,11031603344631304355874),(1590,127008760782983),(1592,57128054056024804384047118),(1597,1035927976296177703),(1603,113257281757248),(1604,13825351744),(1608,7583948864),(1609,10551893420373096783894),(1610,6510207040),(1611,12617969311018801094687),(1612,1687616),(1614,86869002543134),(1615,113260301787166),(1617,13825916982),(1622,13825720350),(1623,26296202859679909463449614),(1624,113260301656094),(1626,86441406191725022686732313),(1629,927828388952268815),(1637,87421443252359),(1640,1179712),(1650,1035945575864393792),(1657,1896150141418274872),(1659,121510666354899),(1674,13825220672),(1676,1053962723422486682),(1686,54103894832584708849975328),(1694,7969961829223346978968),(1697,1040432681274515591),(1700,13577348635934797389872),(1701,111225640025577860217970735),(1709,14362542169),(1728,126451421331535),(1730,824246703410593945),(1738,129207314800775),(1740,124806650757288),(1742,13872496542763753201720),(1749,1072111387911702669827462397966),(1763,968375087236694151),(1764,8486430102296889712670),(1767,128657491869774),(1775,8486430115490425069607),(1781,98967590600800),(1782,8486186877128538316823),(1783,69518842685763405895426071),(1784,1035927977906790439),(1787,12322780866295170981919),(1788,100949106358957323512569887),(1789,11437373169657520111647),(1797,113647623771502378138214455),(1802,100616455241785),(1806,11843201539279130247199),(1808,240186664156269352916145717279),(1809,8596943934656338837640),(1818,113643491624268673533354039),(1819,15705260144),(1823,927841584031473721),(1826,11806735945873540644896),(1828,113258691174497),(1831,120410617389210),(1843,15705260152),(1845,128658297274470),(1880,968390482211307670),(1884,1040455771018895529),(1894,873798944500736151),(1895,8043483056850581823504),(1897,1884256),(1906,8486466127797655748697),(1909,14362214489),(1919,69518843041588461676388384),(1941,106664910119046),(1942,34154552733070276633559054),(1943,13577312604388730609711),(1950,127007486132383),(1962,128653464518689),(1970,119857371365409),(1971,983119),(1976,16926990787607296603275286),(1994,1035927977369919527),(2011,819738700904136727),(2013,113261912113209),(2021,279798327561762288056119066655),(2030,123323051700608133906350132),(2033,11142342363015744405542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8741fc81c903a5 0x3bc01f828b03c2 0xc401a80830062 0x16d411d40318106) (w 0x13cc00c80ff04a2 0xb5419940358062 0xd402b403f94da 0xb6c03f808e806b)) (q (w 0xa4472781a08107 0x25840e783830866 0x3e407885830122 0x1b3c536840706ce) (w 0xc401a80ff0106 0x356c21986b2811f 0x2de07f83390916 0x2f6414b80bd023d))) (q (q (w 0x10a403f8433067a 0xce400e8d1912c2 0x2c7c14d80ff0106 0x20c05b8003011e) (w 0xc419c801d01fe 0x30d409e81dc8107 0x21641cb889311ba 0x1f8c44788971356)) (q (w 0xce400e808f0106 0xfa041c031094e 0x16fa01fc03107f2 0x36642ab89a307de) (w 0x72409280910aea 0x74c0d9807f04b6 0xc4077834b007e 0x1c6201fc083006a)))) (q (q (q (w 0xbc1b386cf0246 0xccc19c8a6d11aa 0xd4041803f0882 0xab4341402f8062) (w 0x23e219896080ff 0x259c7ee82071719 0x18d44cc88cb06d2 0xd441a784ff0c9a)) (q (w 0x176439b86950d1a 0xc2c001829b0e4a 0x122c73583970f82 0x2dc2098ece816f) (w 0x484157801b1996 0xe5c03f83f7011e 0x82c6e78e6b1cce 0xd419c801d0006))) (q (q (w 0xc401f802f0106 0x6e01f80830dbe 0xd0c017c32f0f31 0xcac232818302ce) (w 0x6e018801b02da 0x6c018825306fd 0x7b402b817c806b 0xc401a837f01ca)) (q (w 0xd1c093401b8036 0x1740358fba8063 0xd606986351bf6 0x1a9201fc2cd05d1) (w 0x17605881af069a 0xa035c5610fd9 0xa3c1084083847e 0x3fc02b408f8522))))) (q (q (q (q (w 0x208c3ed88ba8163 0x17461a40b78fda 0xd4c4b08091084e 0xa9402ec0830036) (w 0x44602e834481f3 0x79421a82911869 0x24408884a3066e 0x17400d80f90106)) (q (w 0x20e70e836480bb 0x17207cc30b05b1 0x6a02ec0ef026a 0x174218811185be) (w 0x10c139411f8036 0x17408f811103e2 0x3ae420040438036 0x1760f783c50d5a))) (q (q (w 0xc7404784351869 0x7bc27a80ef04da 0x23e00d804300ba 0x17404784ef03fd) (w 0x289a00dc01b0086 0x6e443340438502 0x2f8c0e382891976 0x250c2fe875901a6)) (q (w 0x7402f86810c9a 0x17e150823c80bb 0x7e202ec05d1671 0x174010805f0086) (w 0x152425d83df0852 0x13cc2da85b71da6 0x25ec11183471556 0x992021c01b0282)))) (q (q (q (w 0x20c464801d0042 0x2dc41181850c86 0x10c3b787ed1f2a 0x6c1a3814112f6) (w 0xacc09f40438446 0x4cc3eb40438086 0x7465d8ce50eb2 0x64021805680bb)) (q (w 0x9844a3845c8087 0x3d9a02fc2811fc6 0xca2047cfbb0616 0x75c6c040b78d7a) (w 0x6c1858f2d1bbe 0x3eec710885881df 0x10e02182a48223 0x47e1218c59044d))) (q (q (w 0x19941c9814b1bed 0x2f402683850906 0x17d44ec88ed0c86 0x232c51f41278502) (w 0x17d423e86430ad6 0xc04171412b83ae 0x50405a4133853e 0x1ddc19487f0816b)) (q (w 0x3241e841358fca 0x88c62a80ee827b 0x17d432188c904c2 0x6c458881f0616) (w 0x292442f4147915a 0x51c00d805b00de 0xa0440f41478ed6 0x51e00d8147115a)))))) (q (q (q (q (q (w 0xe44241847f104d 0x296a0a5c8230e22 0x19471f416387be 0xda418588bb02c6) (w 0x741c7838b0296 0x30c06986a30c86 0x278430e88c9017a 0x6c0eb8aab04c6)) (q (w 0x204a032c01900ae 0x1bc524801d0222 0x15c032805b0042 0x19600d81d70032) (w 0x75c3ac814d1e59 0x4aa088c76f0036 0x746e48759029a 0x44402d80211492))) (q (q (w 0x51c00d80650ede 0x19627980570032 0xec55885270039 0x32241ef84bd09a2) (w 0x306c151403b9046 0x40c34c411198aa 0x2ac391849d008a 0xe3c1c5811110c6)) (q (w 0x14d445d80f9003a 0x75c0e2803b0502 0x6c1418aab028e 0x1bc524844c8077) (w 0x15c00c803b00b6 0x19400d84f30086 0xee00d80650816 0x28c087835103a9)))) (q (q (q (w 0x25a4513894b0e5e 0x31541ef82230682 0x4d479640458fca 0x1af465180451386) (w 0x1fb43f282b701c6 0x16c5248c26808b 0x1f5a051c01b00cb 0x6402b801b008a)) (q (w 0xa043eb41038b3e 0x1d543f680a30206 0x15c00c803b0fd2 0xee00d804309e6) (w 0x15c12c833512f5 0xec0b68043014e 0x10e07d84728077 0x13cc62a8d950545))) (q (q (w 0x13c2a540a380ae 0x88c077830106a2 0x17c2fa85fd0502 0x6c456881f0e8a) (w 0x190c2fd861f13c6 0xa041f240a7919e 0x98c2b6805d08e6 0x6a405381d705de)) (q (w 0x15c05180f70036 0x17e433d80d309e6 0x7458085fb0c3e 0xc0a02ec03b0216) (w 0xa040848133027a 0x377c42d878b0bfa 0x1bc03482f31976 0x174c30f864300ba))))) (q (q (q (q (w 0x2c042fc85fb119e 0x28c085801b003a 0xe44240405d8076 0x2ac7b88723017a) (w 0x2ae00d8823030a 0xe4c05582811921 0xf4c25b844d1bee 0x98c13282230a9e)) (q (w 0x19a413880a703ae 0x840aa85fb0c3e 0x42c00d8ad500ba 0xec02b80a301ee) (w 0x47c2fe403b89e6 0x17614081091fc6 0x1a2c3b78d95193d 0x2fa01dc03b00ae))) (q (q (w 0x14e427980450566 0x1fb414080570fd2 0x15c3eb80650036 0xee00d803b0eaa) (w 0x1160d382a70efd 0x32b201dc03b0031 0xec00c80570252 0x28e555815080cb)) (q (w 0x16fc2438cf30bf1 0x42c0b888db02aa 0x135455584190d32 0x15c39181510aaa) (w 0x2ae20c8150814f 0x3f2c20882230e3a 0x6c05e80c3014e 0xf0c2d740a780ae)))) (q (q (q (w 0xa7c47880b30b32 0x2b1c2fc82810aca 0x29c0ab81a913b2 0x2aa053c01b0a12) (w 0x27641118727017a 0x22ec1408fcb0792 0x29e02b801b014e 0x2aac20c81230561)) (q (w 0x236c16f40ab80ae 0x61451980ab0722 0x28a053c01b014e 0x118c38b810b017a) (w 0x11347dd83c911da 0x19402b801b014e 0x16ba051c03b0032 0x22ec2cc8597091e))) (q (q (w 0x27642fa8565053e 0x17e447880d3195e 0x23c5f188cf0c86 0x28c00e80d30352) (w 0x6c032803b0a12 0x122c42c408f9932 0x7432380d3042a 0x219c7dd802106d2)) (q (w 0x23c0378cbb089a 0x15a032c01b00ca 0xec047c0190252 0x40ae406580ca) (w 0x1724306861503be 0x252c10083130486 0x635c89d912ee 0x185c0ef81b502b9))))))) (q (q (q (q (q (q (w 0x23b402681750c22 0x1361408fcb1e5a 0xec04780651945 0x19630b815c8077) (w 0x1a5c24883111441 0x2e8c15a8114811f 0x28e4b081f301d6 0x8405180bf1911)) (q (w 0x28e00d801d0046 0xbfc18b8d430e2d 0x28447640a79026 0x105c20e80a71432) (w 0x1a543698011018a 0x216c05f80e312c2 0x6c22688130f16 0x83a050c8670916))) (q (q (w 0x32c55e406d80da 0x9f421682eb02f2 0x31426684cb083a 0x29c3c640ab8916) (w 0x2ac34a864d0bea 0x219c050806300d2 0x104442d878b1026 0x1b401284a70036)) (q (w 0xbec17f804c8143 0x440f980bd0196 0x2fc14089610002 0xa2440c88971116) (w 0x6c05088590f2e 0x28c284853905ba 0x385447640018076 0x162433c8bed017a)))) (q (q (q (w 0x17e44788b510ac6 0x85c1b682eb0d56 0x1334265835f050a 0x227c28480c5081a) (w 0x22ec41188630f52 0x25542a38344809b 0x1c8c2f982fb076a 0x55465a80bd0216)) (q (w 0x13434a89431926 0x224c775801103e6 0x434c82f310c6 0x9400d80a308ce) (w 0x32b402b803b00da 0x11d404d80888003 0x42c0d28127071e 0x86c4768f2d1f96))) (q (q (w 0x371c0ce866d05fe 0x79c36e8dab025e 0x1b41bf805901d6 0xaea012c01b0502) (w 0x2fc10880250dba 0x3b4c56a828d1912 0x168402b802106fe 0x6c00084f30a72)) (q (w 0x8e01d80230076 0x3cba012c079112d 0x19b435e8df7165a 0x222c43580e3072e) (w 0x1bc20888dd111e 0x13600d828109e6 0x37c3e682ff0451 0x215415d81a30916))))) (q (q (q (q (w 0x13442f885910ce 0x3264279828d0036 0xea417a8b44809b 0x19b434086951bf2) (w 0xc4c1a7836480f3 0x2245f683bc8113 0x554065810f02ea 0x1e432689431926)) (q (w 0x22b43a486990022 0x218c45d88751dd6 0x13444f87a905e6 0x6c02b806d1932) (w 0x601180010076 0x6400087651962 0x2d2000c03b0a56 0xa40b6897b01ee))) (q (q (w 0xa92000c0570002 0x8bc00d4023835e 0x1360cb832a8077 0x1e61968c71027d) (w 0x16e204dc3731869 0x8a050c8b501e2 0x5b40b28167004e 0x1ec00740a38002)) (q (w 0x1f744788012801f 0x1044321864710ce 0x4e1408bb91c8a 0x228c4ee81b10209) (w 0x1e400f81a10722 0x5940368aab071e 0x39c26d802102d6 0x6600c80010036)))) (q (q (q (w 0x4e64c81370025 0x332c05e8bb90429 0x18402d86f902d6 0x190c32388c904c2) (w 0x225c4d587e30bea 0x6400e801310b2 0x88c64c801b0502 0x4e0008023054a)) (q (w 0x6c26d82830031 0x6600080231932 0x132c72280890029 0x1034028840f099a) (w 0x1ea444f87090e46 0x1b43a481371176 0x61400c801d1dd6 0x6c00988631126))) (q (q (w 0x15c00080231932 0x4c05080228027 0x4e00080b10002 0x560098f2b0001) (w 0x5407288b50135 0x405880130002 0x4c05880a28027 0x14c32e40158002)) (q (w 0x660b681671b0a 0x4c00080b1002a 0x377c0b087168003 0x561cb80428027) (w 0x5940b38027001d 0xf34386400f82da 0x7e56384570fc6 0x3b4a010c0ed0319)))))) (q (q (q (q (q (w 0x84011cc99011a 0x416882ed0036 0x8401680228043 0x416882ed0036) (w 0xd461381568043 0xe4c23886811286 0x12542de81f503a2 0x74000801b09de)) (q (w 0x1fb47ca82d88047 0xaec208876f05e6 0xbb45ec8c9907ae 0x324c2cd8866804f) (w 0x1a044cc89430d96 0x1cd4290839308e2 0xa3400581eb1172 0x13bc24a80230456))) (q (q (w 0x741788d5b004e 0x2f64000801b0042 0x3bfc359402185da 0x1bc00940239232) (w 0x190c4ec8987184e 0xb7a013c5f50502 0xd600084ef0bee 0x23b4111810b0469)) (q (w 0xa2c64e806f1f96 0x10e00d82810002 0xb4c13f806f0781 0xa0402182ff09d6) (w 0x10e000828b0036 0x1c8c43a83791159 0xb443b782f31126 0x6c1768c990086)))) (q (q (q (w 0xa72021c0010516 0x324c0aa80bd0216 0x1bc000828b0036 0x146000828b0036) (w 0x8601080350085 0xafc4f1804f0ea5 0x17ec0d282230486 0x324c35c894b12ee)) (q (w 0xa04284800100de 0xc243ee40438036 0x5dc2fc404f8e2e 0x1f5c4098827038e) (w 0x1fb2029c001092a 0x17e414088bb02ee 0x6c0378c9313b2 0x7a42fa40578002))) (q (q (w 0x15c43187dd10ce 0x424a801b00a6 0xc2400a871e80a7 0x1a8c33d85d30036) (w 0x1c341e687e8802b 0x324c2fc80150fc6 0x5ec02b40158036 0x23fa030cbd90002)) (q (w 0x22643180798ae6 0x18438b87dd0186 0x2f6402b40618036 0x1c5c04487dc8137) (w 0x8403082f10136 0x18664c82ed0036 0xb440138def1e59 0x6c037800100c2))))) (q (q (q (q (w 0x9e1768c9917b2 0x401382c50225 0x99c08940278042 0x13c0618f710216) (w 0x9c38b87dd1bbe 0xbb400d80210002 0x7a013c0611932 0x1bc00a80170536)) (q (w 0x56178801d0036 0x18cc4c380630409 0x13c3c2801305b2 0x1e2c38b87dd1bbe) (w 0x74178801510b6 0x8400d8061004e 0xb42009cc9905da 0x4c3af8001193a))) (q (q (w 0x7e03c876e802b 0x1c1c3aa801505e2 0x841768c990026 0x74410f40138036) (w 0xa042fa826305fe 0x187c32180010036 0x14403785fb119e 0x56000828b0036)) (q (w 0x4e01081ff0025 0xdea010c02d05bd 0xa72013c1830242 0x57c07f832d1d9a) (w 0xa8c002402d8002 0x1607f85ad01ce 0x82027c1910a6d 0x237432940218002)))) (q (q (q (w 0x1f8c63d888f112e 0x234028c0010036 0x17d4323802100c3 0x6c00082d10052) (w 0x372044cbd91932 0xcf40b587190246 0x13bc16f8c6d0ece 0x1fc45d408d8002)) (q (w 0x10443f6872307ca 0x6c1eb80010576 0x6c04683d7009e 0x22400e8c990026) (w 0x2260bd8078809f 0xa4000871d0fc6 0x2243ee409b8036 0x326404d84110e2e))) (q (q (w 0xb44014804f0036 0x17d432380610002 0x3264000802905a2 0x1e2030cbd90036) (w 0x1c743f18089818e 0x1c5c04487dc8137 0x1d22044c09b0822 0x22ec44f806d015e)) (q (w 0x224c39187091c6e 0x7401380890fda 0x4c00d804f00c2 0x27400140279932) (w 0xa6c134404f8002 0x18600b8e3707ee 0xb6013802d0025 0xa4c46482231fc5)))))))) (q (q (q (q (q (q (q (w 0x17d40e881e70c86 0x13c416889b502fa 0x57c0a7801b01d2 0x16fa044c001064e) (w 0xb5c165854319ee 0x79c19182930392 0x210c0d1817d05ee 0xd404482fd004a)) (q (w 0x3264009801b064e 0xb4000802702be 0x62012c02703fe 0x4c01281830242) (w 0x12645274013804e 0x1543698bd9104e 0x1f5c40f88190186 0xa2c17087590e22))) (q (q (w 0x4c00d800107f2 0x16646ce826a8033 0x120c243825c804b 0x1fc2013c3ab1836) (w 0x9402d872712d6 0x161407881490472 0x1da42be8583073a 0xfe4145801b05c2)) (q (w 0x280a012c00110fe 0x151c28a826100b6 0xfe400d81250446 0x5040138084805b) (w 0x943c780f1005a 0x14e42ce837105a2 0x37b43b540258002 0x121c0ad806705ca)))) (q (q (q (w 0x6c27385791a7a 0x9e000829b130e 0x14cc04382950441 0x3c41ce80411836) (w 0x15ec3b489610946 0x244013879d051a 0x144348859d004a 0x192c46788c911e2)) (q (w 0xa0472286430c8e 0xb8416885390032 0xa2c18f8bd90036 0x66000801307f2) (w 0xe7c5bd816f03e9 0x211c3cf828d0ed2 0xfe4145801b09de 0x24b444040258002))) (q (q (w 0xb9c26084a903ae 0x11bc03584e50852 0x261c4cc88f10d22 0x7432186470c96) (w 0x128c1d68006804f 0x94115828d12c2 0xaa2003c00109de 0x208c40f882703ae)) (q (w 0x3052012c7110fae 0x11244ec8c39061a 0x248c3b5871f08de 0xb9c6f881d71dca) (w 0x17a4022806b05ca 0x23244c3899911e2 0x17d43218647119e 0x2f6401282f10502))))) (q (q (q (q (w 0x252407c402d803a 0x1c8c45d8f9500fe 0x94016876f0fda 0xa2c00d8019003a) (w 0x4c003800107f2 0x2a41a481128033 0x4c1fc828b0036 0x166a020c0190002)) (q (w 0x15429184990da6 0x206440f88270186 0x6c3ac87110fae 0x4c1fc828b17b2) (w 0x2f417240678002 0xb1421d89871d62 0xc08986430536 0x2f6400d80670bea))) (q (q (w 0x400983f90516 0xb4402086cf0f3a 0x393a020c0010032 0x325c399842901ee) (w 0x17fc40b82ad015e 0x1c443eb8819104e 0xfe414587591036 0x25840988ac680cf)) (q (w 0x1fc200bc0170536 0x1c343f687e30592 0x1ae000801b0fca 0x1ac00b801f0e0d) (w 0xbc400e8d5b00ce 0x1045ec80190036 0x400983f90516 0x11241638b968033)))) (q (q (q (w 0x23c13b827b192e 0x263c0418491055a 0x227c3d488bb1f2a 0xb43b787ed0e46) (w 0x6c00c8bd9004a 0xfe41458041003a 0x6617680010026 0x6a00fc4b50dd1)) (q (w 0x641fc828b00fa 0x1cca016c0130002 0x3edc05787c1044a 0x1c40c802d003a) (w 0xfe41458019006e 0x1c4440d80010026 0x6240c7402d904e 0x2bc1a380610e92))) (q (q (w 0x22ec449889f0426 0x7400d80c700f2 0x2f64003802d009e 0xfe41458019006e) (w 0x22d2020c0010026 0x3fc0bb822f017a 0x1c8c2fa83f70c8e 0x2f6400d80410e4e)) (q (w 0x41fc828b006e 0xb40098019000e 0x3fc45a822e805b 0x126477f40418036) (w 0x9400e86f71032 0xfe414580190036 0xb441387110002 0x1343a240258026)))))) (q (q (q (q (q (w 0x139448b8881098e 0x1a4435984990f9a 0x13e00d85f50c96 0x1c9c38f81d70491) (w 0x17d47698647009e 0x6c00280090dee 0xa2c5ec802d0032 0x4c012800107f2)) (q (w 0x29240408022800b 0xb400c80130036 0x294316803c8013 0xa0c45688bb009a) (w 0x31c0138e450bea 0x64004802517b2 0x6c01683d71ab6 0xfe41458005003a))) (q (q (w 0x1c7a004c0010026 0x2439387230f9a 0x2f64016801b1ab6 0x400983f90516) (w 0x6401b8005004a 0x400983f90516 0x3fc023822e800b 0xf5a004c01b0226)) (q (w 0x93c3198d5b1812 0x10405e80f105ca 0x7400180610536 0x2f6400c801b0012) (w 0x4c1fc828b005a 0xdc00280250002 0x4c1fc828b0032 0x6bc62a40058002)))) (q (q (q (w 0x2652480810366 0x5b400c832b0305 0x40d64005800a 0x6672488ee8027) (w 0xa24449828113c1 0x8e3b2881918f6 0x38844ec806f1bbd 0x2f8c4758a3e804b)) (q (w 0x1dbc17983e5115a 0x9041808bbc804f 0x17bc35c899309da 0x9c0698be30406) (w 0x1ea44318f95113e 0x43b7882305e6 0x200c00c40278036 0x66000800510a6))) (q (q (w 0x3eec1858df10d71 0x8c6438281004a 0x8e00e801b01a6 0x96321830100b9) (w 0x1dcc016c48b0f99 0x5343b2876b0ede 0x12458040378eb2 0x6c4678987007b)) (q (w 0x67a023c0d30002 0x1ab410c8107012e 0x1d9c63681eb1172 0x8ac16f80590016) (w 0x64c0c5828d15aa 0x400d84ef0026 0x2c52009c06d000a 0xb4400c839109aa))))) (q (q (q (q (w 0x6600280010876 0xdc00e8023004d 0x4c00c801d1946 0x212009c5390036) (w 0x4c1ef859d15f2 0x2a009c5390002 0xdfc19886dd0632 0x140008327006a)) (q (w 0x175c01e40138026 0x6c30e86210ba6 0x321a00cc0d30002 0x8e40c8823000e) (w 0x14c7dd830b0085 0x1c000849501a6 0x8c6518021003a 0x34c0294027800e))) (q (q (w 0x7401387ed030a 0x424a80070042 0x15405e8074804f 0x1a1c273850f0d52) (w 0x148c0028d15039a 0x6c000881f03ae 0x325c2548724806f 0x122c02a86810d2a)) (q (w 0x205c01b801d01a6 0x1f5c40c8827103e 0x9c00d80130002 0x37c435c8866806f) (w 0x261c6ef82e6807b 0x17d44ec864300de 0xf6140803d0616 0xe4c1c8812d0125)))) (q (q (q (w 0x1aa402d8513127a 0x22c46f8805513c2 0x10e00080050036 0xa6c49e887f0125) (w 0x190c02d898705ca 0x10c18585f513b2 0x1401e81cd09ce 0x10e000801b0502)) (q (w 0x192024c1db1e59 0x9140248063061a 0x278c022805f0992 0x191c32488c900a2) (w 0x230c18585f50c86 0x91a022c01b0502 0x149420280cf00b6 0x175c289850f0726))) (q (q (w 0x251c30e86210d46 0x22c43d88df11112 0x2424130404987f2 0xc2c2fa86431192) (w 0x19441ed82230092 0x1140e6807309ce 0x402180bd0192 0x9c0098539000a)) (q (w 0x10e00d80370502 0x388402380190049 0x1ec46f8889713c2 0x6c14088a71162) (w 0x12ac392402581a6 0x1a44580888f1102 0x190c32588cf008e 0x9418585f513b2))))))) (q (q (q (q (q (q (w 0x14e4021801d01a6 0xdc14080270026 0x2dc4bb40258036 0x10e140838113b2) (w 0x2b4049858d0109 0x1372022c0050002 0x26c40d580498496 0x12ac08b81bb0726)) (q (w 0xc4c0a981c1080a 0x26a43e686e1062a 0x18c49e8045003a 0x4021805b00d2) (w 0x1ddc00d82810a72 0x10e3f887e30fca 0x45c28781d901ad 0xe044b486a90236))) (q (q (w 0x46400280f50036 0x1cc27386510446 0x423381cd0936 0x1fa43f28777000a) (w 0x130c1614045817a 0x13634a86d30e4a 0x6ac0dd83930091 0x16c031830d080a)) (q (w 0x13432683810bfa 0xc54189841d082e 0x26a406580d10f9a 0x2c7c0218045003a) (w 0x1f843f487f10a46 0x943bb87e50fc6 0x14e400080370502 0x96013801b0026)))) (q (q (q (w 0x17d40eb85230239 0x1d540a6876b0ee6 0x9c00080250eb2 0x11c12a40258036) (w 0x7409d82d90956 0x224c0c288ad1f2a 0x1fb445d8eeb110a 0x6c000876f05a2)) (q (w 0x4e0098027004a 0xa2c1fc80151931 0xcc40d140158002 0x14000889312aa) (w 0x9400a8cac804b 0xa2c1fc8327006a 0x37c2009c0010026 0x27644f080158616))) (q (q (w 0x206434381be804b 0x250c08b8158804f 0x143c01f86a90556 0xc3c274869f09da) (w 0x112464b4035860a 0x23c433d89510586 0x98c20e84170c3a 0x28a4000803504f2)) (q (w 0x122c00d81d70a46 0x272c64b403581a6 0xc34276842f0a1e 0x427481bb0d3e) (w 0x75c5148305061e 0xbe201bc0d30036 0xfe06986b51332 0x9141f58671128d))))) (q (q (q (q (w 0xdc13c803f1a92 0x148c01a806900c6 0x3d9400d848b01a6 0x206401180b9004e) (w 0x97c29c877f1036 0x8e00981010286 0x13bc45c82371c45 0x3cc0fd40278002)) (q (w 0x8ac6f5802703d6 0x1c0c58193051a 0x5b4002801b09de 0x4009895d0052) (w 0x352c1f5838c804f 0xe54318848913c6 0x2a641738a290ab2 0x9c05c8c7b11ba))) (q (q (w 0x8c0c0830b1116 0x19144ae808b01a6 0x4c080814304be 0x12c03840238036) (w 0xe5c3118263128e 0x244c36980d5019a 0x75c2918e351452 0x1dac0a682810916)) (q (w 0x1d3c3ac84950eca 0x6c0a181010046 0x19144ae808b0002 0xa62011c01304be) (w 0x9e002800101be 0x5f417b82870379 0x57c19d80c1004e 0x25ec01180050002)))) (q (q (q (w 0x1af410440138026 0x38c18082430a7a 0x34c65789771296 0x9e09880238502) (w 0x14000864f0319 0x108c03b86ec8053 0xd60698b010dc2 0x198c346839b0c15)) (q (w 0xedc26082eb0e4a 0x393c27b84bb0e66 0xde085848b0efe 0xd401b85791621) (w 0x104440987810022 0xa400e80d30916 0x209c00085090006 0x2582014c8191046))) (q (q (w 0x14000818d01c2 0x1ec40378022806b 0x28941858fbb114e 0xc14d8281156e) (w 0x61402b402381a6 0x6c284802310c6 0x1ec4013402381a6 0x28941858185114e)) (q (w 0x34c011801705be 0x6c2848035003a 0x5e01480030536 0x2ada011c0130f81) (w 0xa0400e829b01a6 0x38dc08980030616 0x5c01180279cce 0x7a00bc0130036)))))) (q (q (q (q (q (w 0x2c7c3f682df0846 0x2ada00bc0170fc6 0x267c649401f8502 0x204c3278a908053) (w 0x10ec0028819192a 0x377c23e40358002 0xde00d84111f76 0x1bc0148015158d)) (q (w 0x225c4d588e8802b 0x1614168803711ba 0x183c01a829b1016 0x4c00d86cf0002) (w 0x5cc4b04029802e 0x421d860f0052 0x4c00b86cf000a 0x175c1758b008053))) (q (q (w 0xfa4319817f04fa 0xba40088447072a 0x1e0464b84710e4a 0xc34086950536) (w 0x207c24581d700aa 0x1dfc40d8819104e 0x34c25380010036 0xa6c00a8862806b)) (q (w 0x34c00d803d0006 0x8b40868144802b 0xac7f18b010bfa 0x261c00c85d70c86) (w 0x9418383010c66 0x37c4140847d05d2 0x22c43d888b71176 0xa6c069801b114e)))) (q (q (q (w 0xbd459340198006 0xa0433f8691192e 0x2b9455b86330216 0x64185848b15c6) (w 0xc14d80d30036 0x4600189610022 0x25844c0809f0965 0x3dc400186f90216)) (q (w 0x4463d89ab0dca 0x740698035002a 0x4c000801b0052 0x566518011802e) (w 0x6c20780310bf9 0x42c37081528033 0x66c1d940198032 0x8340e180950132))) (q (q (w 0xe400d81f7150e 0x83c05d4025800a 0x421c849f17a2 0x16342bd4029800a) (w 0xa426b83d90716 0x6405e80330742 0x2ae401c824d004a 0x1f3421182ff0dd2)) (q (w 0x1f8c36780050036 0x26a400e87e90fe2 0xc4b082cf058a 0x4c00b87ed0002) (w 0x4600a80110fae 0x4c00d80270046 0x44009820b0022 0x1dbc05e801e8023))))) (q (q (q (q (w 0x1d54000801b031a 0x23c4705851c802b 0x17d423e864703a2 0x32c434583ad0ede) (w 0x1d5400d8015003a 0x11f43b740158536 0xa6c00a876b03ae 0x4c3aa801b0006)) (q (w 0x1d943b9814d0eb2 0x4c0ff40118022 0xfd410740118022 0x3d9407b84d90272) (w 0x25ec00d85a50282 0x444ae80131eaa 0x4e06c88b48023 0x4400380210119))) (q (q (w 0x59406c8960800f 0x1448580ff000a 0x5600880070006 0x5402080d90075) (w 0x1c008800501fe 0x104479e8dce802b 0x4400a86df1c6e 0x4c1174007800e)) (q (w 0x5666586988027 0x1400d80ff0025 0x3c520802e8027 0x332c724400f82da) (w 0x332c00a8799000a 0xcaa00bc011000a 0x30d200cc005032a 0x122c5144017802e)))) (q (q (q (w 0x2f40eb85230616 0x1acc3c083e3002a 0x5a43cc86930ef2 0x6c0cc8ccb00f6) (w 0x560038011000a 0x40e686f70365 0x1adc016401f800a 0x8648b84230e06)) (q (w 0x112c15e837d1825 0x31ec47487cd08fa 0x26ac46e86f9111e 0x8444587e3112e) (w 0x334400f801d0002 0x5c003801b002a 0x2dbc525401d8022 0x1bfc45d8749098e))) (q (q (w 0x22143f688931dd6 0x334400f8009003a 0x6400d8017002a 0xabc01d40098022) (w 0x5600880051996 0x82a00cc009186a 0xc733826f1a5a 0xa0c00c801319a2)) (q (w 0x6c0088009002a 0x3c00b4003800e 0xe00880050006 0x2d8417e83270d9d) (w 0xb040f987c901fa 0xc6c795800b0572 0xa7417b828701fe 0xc0af80db02fa))))))))) (q (w 0x600280010022 0xdd40004003801a 0x61bb8000800b 0x41fe80030841) (w 0xa 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h40 h59 h61 h69 h73 h95 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4057,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z972 18),(R (R Z2007 u104 104) u119 119),Z3488⟩,⟨⟨Z344,Z4127,Z344,Z344⟩,Z1191,(R Z2220 u123 123),Z3724⟩,⟨Z613,Z1395,(R u98 (R u82 Z2577 82) 98),Z3915⟩,⟨Z787,(R u98 Z1731 98),(R Z2963 u125 125),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4074 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,(R u40 Z2030 40),Z3542⟩,⟨⟨(R u1 Z414 1),(R Z4146 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1248,(R (R Z2272 u112 112) u124 124),Z3784⟩,⟨Z647,(R (R Z1445 u96 96) u124 124),Z2647,Z3935⟩,⟨(R (R Z829 u96 96) u112 112),Z1779,(R u63 (R u61 Z3136 61) 63),Z4005⟩⟩,⟨⟨⟨Z177,Z4091,Z177,Z177⟩,(R u18 Z1077 18),(R Z2115 u73 73),Z3613⟩,⟨Z517,(R u18 Z1302 18),Z2329,Z3842⟩,⟨Z701,(R (R Z1497 u95 95) u125 125),Z2732,Z3953⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1812 34) 40),Z3317,Z4023⟩⟩,⟨⟨⟨Z310,Z4109,Z310,Z310⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),Z3649⟩,⟨Z547,Z1355,(R u40 Z2446 40),Z3896⟩,⟨Z761,Z1617,(R u61 Z2917 61),Z3970⟩,⟨Z948,(R Z1900 u69 69),Z3418,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4061 u120 120),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z985 18),(R u40 Z2013 40),Z3495⟩,⟨⟨(R Z350 u69 69),(R Z4131 u124 124),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1199,Z2226,Z3745⟩,⟨Z617,Z1400,Z2594,Z3921⟩,⟨Z792,(R u98 Z1737 98),Z2969,Z3992⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,Z2064,Z3560⟩,⟨⟨(R u1 Z423 1),(R Z4150 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1262,(R u61 Z2282 61),Z3792⟩,⟨(R (R Z665 u69 69) u73 73),(R u61 Z1456 61),Z2664,Z3940⟩,⟨(R u18 (R u1 Z838 1) 18),Z1789,(R u63 (R u61 Z3140 61) 63),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4095 u120 120),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1088 18),(R u34 Z2125 34),Z3617⟩,⟨Z524,(R u18 Z1308 18),Z2338,Z3854⟩,⟨Z721,Z1501,(R (R Z2747 u119 119) u125 125),(R Z3957 u120 120)⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z3323,Z4027⟩⟩,⟨⟨⟨Z317,Z4114,Z317,Z317⟩,Z1161,Z2174,Z3684⟩,⟨Z557,(R (R Z1367 u31 31) u59 59),Z2499,Z3901⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2922,Z3974⟩,⟨Z952,(R u40 (R u34 Z1916 34) 40),Z3434,Z4044⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4066 u96 96),Z88,Z88⟩,(R u82 Z999 82),(R u40 Z2019 40),Z3505⟩,⟨⟨Z400,(R Z4136 u112 112),Z400,Z400⟩,Z1214,Z2233,Z3762⟩,⟨Z621,Z1404,(R (R Z2619 u55 55) u59 59),(R Z3925 u96 96)⟩,⟨Z796,(R u98 (R Z1745 u66 66) 98),(R u126 Z3010 126),Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,Z2080,Z3577⟩,⟨⟨Z472,(R Z4156 u124 124),Z472,Z472⟩,(R Z1282 u73 73),Z2307,Z3813⟩,⟨Z677,(R u61 Z1467 61),Z2673,Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),Z1794,(R u128 (R u126 Z3216 126) 128),(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z255,(R Z4099 u124 124),Z255,Z255⟩,(R u82 Z1108 82),(R u34 Z2135 34),Z3632⟩,⟨Z530,(R u82 Z1323 82),(R u126 Z2361 126),Z3863⟩,⟨Z735,Z1514,Z2753,Z3962⟩,⟨Z917,(R Z1850 u104 104),Z3328,Z4031⟩⟩,⟨⟨⟨Z322,Z4118,Z322,Z322⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3691⟩,⟨(R Z562 u73 73),Z1381,Z2537,Z3905⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),(R Z2936 u59 59),Z3978⟩,⟨Z962,(R u98 Z1937 98),Z3449,(R Z4048 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4070 u96 96) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),(R u40 Z2026 40),Z3525⟩,⟨⟨(R Z404 u104 104),Z4142,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1234 u96 96) u120 120),Z2242,Z3769⟩,⟨Z632,Z1423,(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨Z808,Z1768,(R (R Z3094 u59 59) u64 64),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z172,Z4087,Z172,Z172⟩,(R Z1072 u69 69),Z2096,Z3593⟩,⟨⟨Z498,(R Z4162 u120 120),Z498,Z498⟩,(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3829⟩,⟨Z692,Z1481,Z2700,Z3949⟩,⟨(R u18 Z894 18),(R u40 (R u34 Z1800 34) 40),(R u126 Z3220 126),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4105 u112 112),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1115 82),(R u98 Z2151 98),Z3639⟩,⟨Z543,(R u82 Z1332 82),(R u126 Z2365 126),Z3872⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 Z1536 126),(R Z2802 u120 120),(R Z3966 u96 96)⟩,⟨Z936,Z1880,Z3339,Z4036⟩⟩,⟨⟨⟨Z334,(R Z4122 u124 124),Z334,Z334⟩,Z1186,Z2211,Z3716⟩,⟨Z588,(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),(R Z3909 u112 112)⟩,⟨Z783,(R u98 (R u65 Z1694 65) 98),Z2958,Z3984⟩,⟨Z966,Z1958,Z3463,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4058,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z981 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3489⟩,⟨⟨Z345,Z4128,Z345,Z345⟩,Z1192,(R (R Z2221 u111 111) u123 123),Z3733⟩,⟨Z614,Z1397,(R u98 (R u82 Z2583 82) 98),(R Z3916 u124 124)⟩,⟨Z789,(R u98 Z1732 98),(R (R Z2964 u123 123) u125 125),Z3989⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4075 u96 96) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u40 Z2031 40),Z3543⟩,⟨⟨(R u1 Z417 1),Z4147,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1251,(R (R Z2274 u112 112) u124 124),Z3787⟩,⟨Z648,(R (R Z1446 u96 96) u124 124),Z2652,(R Z3936 u120 120)⟩,⟨Z830,Z1780,(R u63 (R u61 Z3137 61) 63),Z4006⟩⟩,⟨⟨⟨Z184,Z4092,Z184,Z184⟩,(R u18 Z1081 18),(R Z2116 u73 73),Z3614⟩,⟨Z518,(R u18 Z1303 18),Z2330,Z3847⟩,⟨Z702,(R Z1498 u125 125),Z2733,Z3954⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z3318,Z4024⟩⟩,⟨⟨⟨Z314,(R Z4110 u120 120),Z314,Z314⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3651⟩,⟨Z548,(R (R Z1363 u31 31) u59 59),(R u40 Z2453 40),Z3897⟩,⟨(R Z771 u95 95),(R (R Z1628 u31 31) u64 64),(R u61 Z2918 61),Z3971⟩,⟨Z949,(R Z1901 u69 69),Z3420,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z986 18),(R u40 Z2014 40),Z3496⟩,⟨⟨Z353,(R Z4133 u112 112),Z353,Z353⟩,Z1200,Z2229,Z3756⟩,⟨Z618,Z1401,Z2604,Z3922⟩,⟨Z793,(R u98 Z1739 98),(R Z2990 u62 62),Z3993⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,Z2065,Z3561⟩,⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,(R u61 Z2286 61),Z3794⟩,⟨(R (R Z666 u69 69) u73 73),(R u61 Z1457 61),Z2665,Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),Z1790,(R (R u61 Z3149 61) u62 62),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4096 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),(R u34 Z2131 34),Z3618⟩,⟨Z525,(R u82 Z1316 82),Z2342,Z3858⟩,⟨Z722,Z1502,(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z3324,Z4028⟩⟩,⟨⟨⟨Z318,(R Z4115 u112 112),Z318,Z318⟩,(R Z1176 u95 95),Z2179,Z3686⟩,⟨Z558,Z1369,Z2511,Z3902⟩,⟨(R (R Z776 u95 95) u111 111),Z1659,(R u61 Z2930 61),Z3975⟩,⟨Z953,(R u40 (R u34 Z1917 34) 40),Z3437,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4067 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),(R u40 Z2020 40),Z3506⟩,⟨⟨(R Z401 u104 104),(R (R Z4137 u112 112) u120 120),(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R Z1230 u96 96) u120 120),Z2235,Z3763⟩,⟨Z622,Z1407,(R (R Z2620 u55 55) u59 59),Z3926⟩,⟨Z797,Z1746,(R Z3015 u124 124),Z3997⟩⟩,⟨⟨⟨Z139,Z4084,Z139,Z139⟩,Z1058,Z2089,Z3578⟩,⟨⟨(R Z483 u2 2),(R Z4158 u120 120),(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1285 u73 73),Z2309,Z3823⟩,⟨Z678,(R Z1468 u31 31),(R (R Z2694 u120 120) u124 124),(R Z3946 u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1795,(R u128 (R u126 Z3217 126) 128),(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z4100 u124 124),Z287,Z287⟩,(R u82 Z1109 82),(R u34 Z2137 34),Z3633⟩,⟨Z531,(R u82 Z1325 82),Z2362,Z3864⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1525 u62 62),(R Z2778 u62 62),Z3963⟩,⟨Z922,Z1852,Z3333,(R Z4032 u124 124)⟩⟩,⟨⟨⟨Z331,Z4119,Z331,Z331⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3697⟩,⟨(R Z564 u73 73),(R Z1388 u95 95),Z2538,Z3906⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),Z2946,(R Z3979 u124 124)⟩,⟨Z963,(R u98 Z1938 98),Z3452,(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4071 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1010 82),(R u40 Z2027 40),Z3536⟩,⟨⟨(R Z405 u104 104),Z4143,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1235,Z2253,Z3771⟩,⟨Z633,Z1428,(R Z2644 u123 123),Z3930⟩,⟨Z814,Z1769,(R (R Z3096 u59 59) u64 64),Z4002⟩⟩,⟨⟨⟨Z174,Z4088,Z174,Z174⟩,(R Z1074 u69 69),Z2102,Z3594⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z4163 u120 120) u124 124),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u18 Z1293 18),(R (R Z2325 u111 111) u125 125),Z3830⟩,⟨Z694,Z1490,(R u61 Z2705 61),Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),(R u126 Z3221 126),Z4020⟩⟩,⟨⟨⟨Z300,Z4106,Z300,Z300⟩,Z1129,(R u98 Z2152 98),Z3641⟩,⟨Z544,(R u82 Z1334 82),(R u126 Z2374 126),Z3875⟩,⟨Z751,(R u126 Z1545 126),(R u40 Z2878 40),Z3967⟩,⟨Z938,Z1881,Z3341,Z4037⟩⟩,⟨⟨⟨Z335,(R Z4124 u112 112),Z335,Z335⟩,Z1187,(R (R Z2217 u111 111) u123 123),Z3719⟩,⟨Z590,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3912⟩,⟨Z784,(R u98 (R u65 Z1695 65) 98),(R (R Z2959 u123 123) u125 125),Z3985⟩,⟨Z967,(R (R Z1984 u47 47) u55 55),Z3464,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4059,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z982 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3491⟩,⟨⟨Z346,(R Z4129 u120 120),Z346,Z346⟩,Z1196,(R (R Z2222 u111 111) u123 123),Z3735⟩,⟨Z615,Z1398,(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨Z790,(R u98 Z1735 98),Z2965,Z3990⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4076 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1025,(R u40 Z2033 40),Z3553⟩,⟨⟨(R u1 Z420 1),Z4148,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1259,(R (R Z2275 u112 112) u124 124),Z3789⟩,⟨Z654,Z1447,Z2653,Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,(R u63 (R u61 Z3138 61) 63),Z4007⟩⟩,⟨⟨⟨Z185,Z4093,Z185,Z185⟩,(R u18 Z1083 18),Z2117,Z3615⟩,⟨Z519,(R u18 Z1305 18),Z2331,Z3848⟩,⟨Z706,(R (R Z1499 u95 95) u125 125),Z2736,Z3955⟩,⟨(R u82 Z907 82),(R u34 Z1815 34),Z3319,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z315,Z4111,Z315,Z315⟩,(R (R Z1155 u31 31) u55 55),Z2166,Z3670⟩,⟨Z555,(R (R Z1364 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3899⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),(R u61 Z2919 61),(R Z3972 u112 112)⟩,⟨Z950,(R Z1903 u69 69),Z3424,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4063 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z997 82),(R u40 Z2016 40),Z3498⟩,⟨⟨(R u40 Z362 40),(R Z4134 u112 112),(R u40 Z362 40),(R u40 Z362 40)⟩,Z1202,Z2230,Z3758⟩,⟨Z619,Z1402,(R (R Z2615 u55 55) u59 59),Z3923⟩,⟨Z794,(R u98 Z1740 98),(R u126 Z2997 126),Z3994⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,Z2067,Z3572⟩,⟨⟨(R u1 Z426 1),(R Z4154 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1268,(R u61 Z2295 61),Z3799⟩,⟨(R (R Z670 u69 69) u73 73),(R u61 Z1465 61),Z2670,Z3943⟩,⟨(R u82 (R u65 Z859 65) 82),Z1791,(R u128 (R u126 Z3214 126) 128),Z4011⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4097,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u34 Z2132 34),Z3619⟩,⟨Z528,(R u82 Z1319 82),Z2344,Z3860⟩,⟨Z723,Z1503,(R (R Z2750 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z3325,Z4029⟩⟩,⟨⟨⟨Z319,Z4116,Z319,Z319⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3688⟩,⟨(R Z559 u73 73),Z1370,Z2513,(R Z3903 u96 96)⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),(R u61 Z2931 61),Z3976⟩,⟨Z960,(R u40 (R u34 Z1918 34) 40),Z3439,(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4068 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),(R u40 Z2021 40),Z3517⟩,⟨⟨(R Z402 u104 104),(R Z4138 u112 112),(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1232 u96 96) u120 120),Z2239,Z3764⟩,⟨Z630,Z1412,Z2636,Z3927⟩,⟨Z804,Z1754,(R (R Z3092 u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨Z141,(R Z4085 u112 112),Z141,Z141⟩,Z1064,Z2091,Z3579⟩,⟨⟨(R Z484 u2 2),Z4159,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1286 u73 73),Z2311,Z3826⟩,⟨Z681,Z1478,(R (R Z2695 u120 120) u124 124),Z3947⟩,⟨(R u18 Z890 18),Z1796,(R u128 (R u126 Z3218 126) 128),Z4017⟩⟩,⟨⟨⟨Z288,Z4103,Z288,Z288⟩,(R u82 Z1113 82),(R u98 Z2145 98),Z3635⟩,⟨Z532,(R u82 Z1328 82),(R u126 Z2363 126),Z3866⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 Z1533 126),(R u126 Z2787 126),Z3964⟩,⟨Z924,Z1854,Z3335,Z4034⟩⟩,⟨⟨⟨Z332,(R Z4120 u120 120),Z332,Z332⟩,Z1182,Z2198,Z3703⟩,⟨Z565,(R (R Z1389 u95 95) u123 123),Z2539,Z3907⟩,⟨Z781,(R u98 (R u65 Z1689 65) 98),Z2947,Z3982⟩,⟨Z964,(R u98 Z1948 98),Z3460,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4072 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1011 82),(R u40 Z2028 40),Z3539⟩,⟨⟨(R u1 Z408 1),Z4144,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1236,Z2258,Z3773⟩,⟨Z634,(R (R Z1442 u96 96) u124 124),(R (R Z2645 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨(R (R Z826 u96 96) u112 112),Z1777,(R Z3097 u64 64),Z4003⟩⟩,⟨⟨⟨Z175,Z4089,Z175,Z175⟩,(R Z1075 u69 69),(R Z2112 u73 73),Z3596⟩,⟨⟨Z512,(R Z4165 u124 124),Z512,Z512⟩,(R u18 Z1297 18),(R (R Z2326 u111 111) u125 125),Z3832⟩,⟨Z695,(R (R Z1495 u95 95) u125 125),(R u61 Z2709 61),Z3951⟩,⟨(R u82 Z901 82),(R u40 (R u34 Z1810 34) 40),(R u126 Z3222 126),Z4021⟩⟩,⟨⟨⟨Z308,Z4107,Z308,Z308⟩,Z1135,(R u98 Z2154 98),Z3642⟩,⟨Z545,Z1341,(R u126 Z2375 126),Z3881⟩,⟨Z752,(R u126 Z1546 126),(R (R Z2881 u55 55) u64 64),Z3968⟩,⟨Z940,Z1886,Z3352,Z4038⟩⟩,⟨⟨⟨Z336,Z4125,Z336,Z336⟩,Z1189,(R Z2218 u111 111),Z3721⟩,⟨Z610,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z3986⟩,⟨Z970,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3465,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z983 18),(R (R Z2010 u111 111) u119 119),Z3493⟩,⟨⟨(R Z347 u69 69),Z4130,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1197,Z2223,Z3741⟩,⟨Z616,Z1399,(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨Z791,(R u98 Z1736 98),Z2968,Z3991⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4077 u96 96) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1027,(R u40 Z2034 40),Z3559⟩,⟨⟨(R u1 Z421 1),(R Z4149 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1260,Z2276,Z3791⟩,⟨Z660,(R u61 Z1454 61),Z2655,(R Z3938 u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1782,(R u63 (R u61 Z3139 61) 63),Z4008⟩⟩,⟨⟨⟨Z186,Z4094,Z186,Z186⟩,(R u18 Z1087 18),(R u34 Z2122 34),Z3616⟩,⟨Z522,(R u18 Z1306 18),Z2333,Z3849⟩,⟨Z720,Z1500,Z2745,Z3956⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),Z3321,Z4026⟩⟩,⟨⟨⟨Z316,(R Z4112 u124 124),Z316,Z316⟩,Z1156,Z2170,Z3680⟩,⟨Z556,(R (R Z1366 u31 31) u59 59),Z2488,Z3900⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),Z2920,Z3973⟩,⟨Z951,Z1905,Z3432,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z4065 u96 96),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u82 Z998 82),(R u40 Z2017 40),Z3500⟩,⟨⟨Z381,(R Z4135 u112 112),Z381,Z381⟩,Z1211,Z2231,Z3760⟩,⟨Z620,Z1403,(R (R Z2616 u55 55) u59 59),Z3924⟩,⟨Z795,(R u98 Z1742 98),(R u126 Z2998 126),Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,Z2077,Z3575⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,Z1274,(R Z2298 u47 47),Z3800⟩,⟨Z671,(R u61 Z1466 61),Z2671,Z3944⟩,⟨(R u82 (R u65 Z862 65) 82),Z1792,(R u128 (R u126 Z3215 126) 128),Z4012⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4098,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),(R u34 Z2134 34),Z3620⟩,⟨Z529,(R u82 Z1322 82),(R Z2354 u62 62),Z3861⟩,⟨Z724,Z1512,(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z3327,(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z320,Z4117,Z320,Z320⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3690⟩,⟨(R Z560 u73 73),Z1375,Z2525,Z3904⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),Z2932,(R Z3977 u120 120)⟩,⟨Z961,(R u98 Z1936 98),Z3445,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4069 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1008 82),(R u40 Z2025 40),Z3524⟩,⟨⟨(R Z403 u104 104),(R (R Z4139 u112 112) u124 124),(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1233 u96 96) u120 120),Z2240,Z3765⟩,⟨Z631,Z1413,(R (R Z2641 u119 119) u123 123),Z3928⟩,⟨Z805,Z1763,(R (R Z3093 u59 59) u64 64),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4086 u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1070 u69 69),Z2093,Z3589⟩,⟨⟨Z497,(R Z4160 u124 124),Z497,Z497⟩,Z1288,Z2320,Z3828⟩,⟨Z690,Z1479,(R (R Z2699 u120 120) u124 124),Z3948⟩,⟨(R u18 Z891 18),Z1799,(R u128 (R u126 Z3219 126) 128),Z4018⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4104,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1114 82),(R u98 Z2148 98),Z3637⟩,⟨Z536,(R u82 Z1329 82),Z2364,Z3868⟩,⟨(R (R Z749 u31 31) u47 47),(R u126 Z1535 126),(R u126 Z2788 126),Z3965⟩,⟨Z935,Z1877,Z3337,(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z333,Z4121,Z333,Z333⟩,Z1184,Z2200,Z3706⟩,⟨Z572,(R (R Z1390 u95 95) u123 123),Z2541,Z3908⟩,⟨Z782,(R u98 (R u65 Z1692 65) 98),Z2948,Z3983⟩,⟨Z965,(R u98 Z1949 98),Z3462,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4073 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1012 82),(R u40 Z2029 40),Z3540⟩,⟨⟨(R u1 Z411 1),(R Z4145 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1239,(R (R Z2270 u112 112) u124 124),Z3774⟩,⟨Z643,(R (R Z1443 u96 96) u124 124),(R (R Z2646 u119 119) u123 123),Z3934⟩,⟨(R (R Z827 u96 96) u112 112),Z1778,(R u63 (R u61 Z3135 61) 63),Z4004⟩⟩,⟨⟨⟨Z176,Z4090,Z176,Z176⟩,Z1076,(R Z2114 u73 73),Z3602⟩,⟨Z513,(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3833⟩,⟨Z698,(R (R Z1496 u95 95) u125 125),(R u61 Z2718 61),(R Z3952 u112 112)⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1811 34) 40),(R u126 (R Z3228 u125 125) 126),Z4022⟩⟩,⟨⟨⟨Z309,Z4108,Z309,Z309⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3644⟩,⟨Z546,Z1349,(R Z2377 u112 112),Z3895⟩,⟨Z755,(R Z1547 u96 96),Z2912,Z3969⟩,⟨Z941,Z1892,Z3384,Z4039⟩⟩,⟨⟨⟨Z343,Z4126,Z343,Z343⟩,Z1190,(R (R Z2219 u111 111) u123 123),Z3722⟩,⟨Z612,Z1394,(R u34 (R u18 Z2561 18) 34),(R Z3914 u120 120)⟩,⟨Z786,(R u98 Z1730 98),(R (R Z2961 u123 123) u125 125),(R Z3987 u96 96)⟩,⟨(R u18 Z971 18),(R (R Z2006 u104 104) u111 111),Z3467,(R Z4056 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
