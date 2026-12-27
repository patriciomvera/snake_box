import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (lf 53328528777233) (lf 139100906021045) (lf 6510321753)) (node (node (lf 918828892453707914) (lf 119856968712216) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046832169) (lf 1646665) (lf 110016382146554406048989228)) (node (node (lf 117108525703317) (lf 16107044899) (lf 117108525703317) (lf 117108525703317)) (lf 97318524493969) (lf 1089990970954121427) (lf 1693419988130267224)) (node (node (lf 120407060603027) (lf 15435874371) (lf 120407060603027) (lf 120407060603027)) (lf 12282388647) (lf 119311441666201) (lf 3326245))) (node (node (node (lf 2617434119) (lf 3506547) (lf 2617434119) (lf 2617434119)) (lf 106113677893777) (lf 1532087) (lf 893029)) (node (node (lf 11745222795) (lf 117658213859356) (lf 11745222795) (lf 11745222795)) (lf 58827831861259) (lf 12175328511995280900106) (lf 7584161841)) (node (node (lf 87421443301511) (lf 126455514972206) (lf 87421443301511) (lf 87421443301511)) (lf 63225610018867) (lf 14564368595) (lf 1711436585663037500)) (node (node (lf 85837127663781805736280084) (lf 123159932829786) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974297) (lf 1558296054712647706) (lf 3506487))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (lf 1466531) (lf 12953526449) (lf 127558852821158)) (node (node (lf 720655664502898824) (lf 10603749406) (lf 720655664502898824) (lf 720655664502898824)) (lf 15906250925) (lf 15906611405) (lf 134706483585203)) (node (node (lf 84628054252200188107210760) (lf 131953610063926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1482805) (lf 1540278906820018198) (lf 3227907)) (node (node (lf 8117414157133615939724) (lf 15435874405) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9150449853405433594008) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 5033517067) (lf 15369109520) (lf 5033517067) (lf 5033517067)) (lf 30239724199943) (lf 1745101) (lf 132506789159081)) (node (node (lf 10403111059) (lf 12482723875) (lf 10403111059) (lf 10403111059)) (lf 11745452175) (lf 63228026216531) (lf 112434676557187076642734132)) (node (node (lf 1269787) (lf 138550948364346) (lf 1269787) (lf 1269787)) (lf 16443187381) (lf 66526426882121) (lf 3490073)) (node (node (lf 720663361889681550) (lf 138553901154406) (lf 720663361889681550) (lf 720663361889681550)) (lf 35738222026797) (lf 121510733455517) (lf 3342675)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (lf 53330676293657) (lf 106115557138589) (lf 15101296856)) (node (node (lf 25840603766799) (lf 10201415704) (lf 25840603766799) (lf 25840603766799)) (lf 11879653543) (lf 860233) (lf 1080994217999302828)) (node (node (lf 30238650343447) (lf 16643981347) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849681) (lf 1089990970954113170) (lf 13872496542763149099064)) (node (node (lf 120407194820755) (lf 16643981379) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 136903762026649) (lf 3424553))) (node (node (node (lf 10134560903) (lf 3342709) (lf 10134560903) (lf 10134560903)) (lf 123705863905425) (lf 1499295) (lf 1941733)) (node (node (lf 6420178585566483398790) (lf 126454307012636) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1417261) (lf 119860459298954) (lf 132506990739632)) (node (node (lf 118207768879239) (lf 136351119769646) (lf 118207768879239) (lf 118207768879239)) (lf 63225610002451) (lf 14832836821) (lf 139104664527037)) (node (node (lf 103914386186389) (lf 14630600794) (lf 103914386186389) (lf 103914386186389)) (lf 101717107875993) (lf 121510733439131) (lf 3359035))) (node (node (node (lf 110512261243017) (lf 83572547584016) (lf 110512261243017) (lf 110512261243017)) (lf 1384611) (lf 869298094524989600) (lf 127008761233574)) (node (node (lf 792721505079361672) (lf 10604027934) (lf 792721505079361672) (lf 792721505079361672)) (lf 8707709976289488486540) (lf 1654982) (lf 1099011914909499570)) (node (node (lf 119307280507017) (lf 105565599039546) (lf 119307280507017) (lf 119307280507017)) (lf 7852171315) (lf 118211661586583) (lf 3326211)) (node (node (lf 18144022454295) (lf 16107044965) (lf 18144022454295) (lf 18144022454295)) (lf 33539064487963) (lf 53332555767837) (lf 3260741))) (node (node (node (lf 10403045515) (lf 133050571571216) (lf 10403045515) (lf 10403045515)) (lf 127005875314855) (lf 1630279) (lf 7315742795)) (node (node (lf 14161240211) (lf 548899) (lf 14161240211) (lf 14161240211)) (lf 35737416622125) (lf 102158438002440724053245970) (lf 139104664576213)) (node (node (lf 32437539397643) (lf 123158187999296) (lf 32437539397643) (lf 32437539397643)) (lf 9002857885867424759956) (lf 53332287332377) (lf 3490077)) (node (node (lf 35736342749213) (lf 16912449642) (lf 35736342749213) (lf 35736342749213)) (lf 68723570860085) (lf 139103322218709) (lf 3490135)))) (node (node (node (node (lf 89070240874630) (lf 3309929) (lf 89070240874630) (lf 89070240874630)) (lf 123705863954589) (lf 139101174472861) (lf 15101264032)) (node (node (lf 87420906365067) (lf 138548666662936) (lf 87420906365067) (lf 87420906365067)) (lf 11879653513) (lf 14564270279) (lf 925743)) (node (node (lf 47830836371475) (lf 102266258800686) (lf 47830836371475) (lf 47830836371475)) (lf 106114751733905) (lf 7852433491) (lf 136905574121688)) (node (node (lf 120409073868939) (lf 14362124374) (lf 120409073868939) (lf 120409073868939)) (lf 66524816023607) (lf 136903761928345) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (lf 8265006124671624773776) (lf 35738222010417) (lf 57731273252903)) (node (node (lf 79724190736521) (lf 136349911810076) (lf 79724190736521) (lf 79724190736521)) (lf 7315234859) (lf 7315497035) (lf 132506990739632)) (node (node (lf 118209782145159) (lf 12214362166) (lf 118209782145159) (lf 118209782145159)) (lf 133602810945683) (lf 14832803989) (lf 139104597409980)) (node (node (lf 103914654638221) (lf 138553095848026) (lf 103914654638221) (lf 103914654638221)) (lf 136902151184565) (lf 990912328639266970) (lf 3522875))) (node (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (lf 1482921) (lf 811075) (lf 108807456308923179341512744)) (node (node (lf 1812127763) (lf 131951999451166) (lf 1812127763) (lf 1812127763)) (lf 3288719375) (lf 13557612686) (lf 68727597867123)) (node (node (lf 101715631349897) (lf 123157785346106) (lf 101715631349897) (lf 101715631349897)) (lf 4094074901) (lf 118761685827734) (lf 3547567)) (node (node (lf 1288046537603203086) (lf 16643981413) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1414162721943142426) (lf 105180088500219139439820828) (lf 3211591))) (node (node (node (lf 13624500363) (lf 86871619387416) (lf 13624500363) (lf 13624500363)) (lf 6715398561535624495238) (lf 13490512007) (lf 7181459499)) (node (node (lf 46731190542357) (lf 14631067738) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688721) (lf 118211795902611) (lf 139104933028021)) (node (node (lf 32437673615371) (lf 12885770304) (lf 32437673615371) (lf 32437673615371)) (lf 30239992635415) (lf 103972048106303450790821912) (lf 3440927)) (node (node (lf 53328528793625) (lf 136355683172466) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311925) (lf 139103322218653) (lf 3391835)))) (node (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (lf 123708011454623) (lf 1581243) (lf 126459139874978)) (node (node (lf 9731956871) (lf 100066027552796) (lf 9731956871) (lf 9731956871)) (lf 15637749897) (lf 14564270217) (lf 1974385)) (node (node (lf 47832446984199) (lf 119858445107246) (lf 47832446984199) (lf 47832446984199)) (lf 7084346957107568115856) (lf 5973385237) (lf 1121530463204868280)) (node (node (lf 8043618172539944263818) (lf 131955757547606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 66524816023605) (lf 9150593986187708924056) (lf 3309875))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 417827) (lf 1441187618913386528) (lf 128108608643271)) (node (node (lf 97317584773263) (lf 95668115193886) (lf 97317584773263) (lf 97317584773263)) (lf 7315365933) (lf 7315628109) (lf 1666395641519685682)) (node (node (lf 7896026205551422750854) (lf 12214640694) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 6863008549520194945170) (lf 1540279456911474758) (lf 1139544861982818492)) (node (node (lf 121508719730829) (lf 131956428636256) (lf 121508719730829) (lf 121508719730829)) (lf 136902151184537) (lf 1810525) (lf 3408193))) (node (node (node (lf 2885804043) (lf 9664225296) (lf 2885804043) (lf 2885804043)) (lf 1876149) (lf 11953940565911115726914) (lf 136904835915977)) (node (node (lf 5570453523) (lf 11677319203) (lf 5570453523) (lf 5570453523)) (lf 11879702695) (lf 1513271052548505616) (lf 68727597867093)) (node (node (lf 7969822190145161576596) (lf 12483117114) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170901) (lf 48934106603545) (lf 3178773)) (node (node (lf 10805829775) (lf 15435907174) (lf 10805829775) (lf 10805829775)) (lf 12550824091) (lf 123709890977997) (lf 3211601))) (node (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 3825541159) (lf 14430036103) (lf 68726792478765)) (node (node (lf 99516071190675) (lf 15435874339) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446953) (lf 133605361377491) (lf 9298262528114529304756)) (node (node (lf 87421711769747) (lf 138551351017536) (lf 87421711769747) (lf 87421711769747)) (lf 1396146674501730326) (lf 123709622509769) (lf 3195173)) (node (lf 18143888220177) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 3244381))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3490145) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293661) (lf 103916399599773) (lf 6510321697)) (node (node (lf 1171471) (lf 123155503644696) (lf 1171471) (lf 1171471)) (lf 7046897705) (lf 598087) (lf 139104396091597)) (node (node (lf 954862087519248530) (lf 16107462768) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849705) (lf 981902380739747986) (lf 1693419988130267192)) (node (node (lf 102814874558603) (lf 868419) (lf 102814874558603) (lf 102814874558603)) (lf 12282290327) (lf 136903762043033) (lf 3162407))) (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (lf 123705863938193) (lf 1532079) (lf 958565)) (node (node (lf 10671480967) (lf 119857237147676) (lf 10671480967) (lf 10671480967)) (lf 90068884478223274941366282) (lf 14698520779) (lf 925745)) (node (node (lf 100615985504407) (lf 11677810734) (lf 100615985504407) (lf 100615985504407)) (lf 63225878454323) (lf 14832804051) (lf 1711436585662906428)) (node (node (lf 85837127663781805736280076) (lf 14630559834) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614297269) (lf 1558296054712582170) (lf 3522871))) (node (node (node (lf 110511187370119) (lf 3441021) (lf 110511187370119) (lf 110511187370119)) (lf 1859747) (lf 12953526433) (lf 1044962122311188646)) (node (node (lf 792713258540826760) (lf 117658348077086) (lf 792713258540826760) (lf 792713258540826760)) (lf 12684992653) (lf 14832738445) (lf 134156727894226)) (node (node (lf 84122774184073) (lf 133053121708086) (lf 84122774184073) (lf 84122774184073)) (lf 3825639475) (lf 119311441748167) (lf 3260675)) (node (node (lf 8117414155484147122316) (lf 15436914790) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9150449853405433495704) (lf 51133398229021) (lf 3178821))) (node (node (node (lf 9597722763) (lf 126453501706256) (lf 9597722763) (lf 9597722763)) (lf 88859811084653856798556166) (lf 1876173) (lf 9150634525732254580904)) (node (node (lf 12013723795) (lf 12483584058) (lf 12013723795) (lf 12013723795)) (lf 11745419407) (lf 50033618214931) (lf 139104933028083)) (node (node (lf 32437673631771) (lf 12885450816) (lf 32437673631771) (lf 32437673631771)) (lf 12685058197) (lf 48934106505241) (lf 3522841)) (node (node (lf 1318945) (lf 16107044970) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 139103053766861) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (lf 53330676293649) (lf 139101174472885) (lf 123709823844512)) (node (node (lf 25840603750411) (lf 131951596797976) (lf 25840603750411) (lf 25840603750411)) (lf 12416524455) (lf 598025) (lf 1135037413527748780)) (node (node (lf 47830836387863) (lf 16644333688) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 1744981) (lf 136905641238745)) (node (node (lf 120407194820747) (lf 16912449603) (lf 120407194820747) (lf 120407194820747)) (lf 66524279136309) (lf 136904298930377) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 123708011454617) (lf 1433759) (lf 2007269)) (node (node (lf 1187857) (lf 10469851164) (lf 1187857) (lf 1187857)) (lf 3288703019) (lf 1679437) (lf 132506990739632)) (node (node (lf 118209782161559) (lf 138550143057966) (lf 118209782161559) (lf 118209782161559)) (lf 92487031301390908245950482) (lf 16443449557) (lf 139104664395965)) (node (node (lf 121506572230805) (lf 131956025983066) (lf 121506572230805) (lf 121506572230805)) (lf 136901614297257) (lf 121510733373595) (lf 3391803))) (node (node (node (lf 756688309946753158) (lf 85771570872336) (lf 756688309946753158) (lf 756688309946753158)) (lf 1417379) (lf 581699) (lf 1908841)) (node (node (lf 1204243) (lf 15369224222) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 13557612686) (lf 1099011914909499570)) (node (node (lf 101715094446217) (lf 12482797626) (lf 101715094446217) (lf 101715094446217)) (lf 4094107701) (lf 118761685926086) (lf 3350935)) (node (node (lf 1288047087694594070) (lf 16108003440) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 1414163272303001642) (lf 68725987057741) (lf 3293509))) (node (node (node (lf 11476787339) (lf 136349106503696) (lf 11476787339) (lf 11476787339)) (lf 127005875364007) (lf 12027736542807803314182) (lf 7315742763)) (node (node (lf 14161436819) (lf 14362001443) (lf 14161436819) (lf 14161436819)) (lf 35737416622121) (lf 102158438020455122562727954) (lf 139104664576181)) (node (node (lf 50031738724379) (lf 12885729344) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 66526963769417) (lf 3522845)) (node (node (lf 53328528793629) (lf 133057014022256) (lf 53328528793629) (lf 53328528793629)) (lf 33539064438813) (lf 123709890928797) (lf 3539287)))) (node (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (lf 88521357598865) (lf 139100905971869) (lf 123709823844512)) (node (node (lf 9731956875) (lf 86871887822876) (lf 9731956875) (lf 9731956875)) (lf 15637815465) (lf 15638012103) (lf 876647)) (node (node (lf 30238650327047) (lf 105564793733166) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607913) (lf 5704933397) (lf 136905574121656)) (node (node (lf 6862900449933387776138) (lf 15369683030) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 66524279136297) (lf 9150593986187843240136) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (lf 8265006124671624741008) (lf 11806208974138999439392) (lf 6913024071)) (node (node (lf 97316511015053) (lf 138548935098396) (lf 97316511015053) (lf 97316511015053)) (lf 4094042157) (lf 761933) (lf 1990771)) (node (node (lf 6715326495144419672198) (lf 117659958689846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 133603213631667) (lf 16443416725) (lf 139104597278908)) (node (node (lf 103914386137229) (lf 15369764960) (lf 103914386137229) (lf 103914386137229)) (lf 136901614280857) (lf 120960977617050) (lf 3277117))) (node (node (node (lf 1006739467) (lf 100065222246416) (lf 1006739467) (lf 1006739467)) (lf 1876137) (lf 598083) (lf 136905372803303)) (node (node (lf 5570224147) (lf 133051511095326) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 6510190609) (lf 66528306159701)) (node (node (lf 119309428007049) (lf 12483076154) (lf 119309428007049) (lf 119309428007049)) (lf 7852236853) (lf 118211594469526) (lf 3383707)) (node (node (lf 10805829787) (lf 16644874360) (lf 10805829787) (lf 10805829787)) (lf 12685107379) (lf 105181121517887267174711324) (lf 3293511))) (node (node (node (lf 1155085) (lf 10939990040) (lf 1155085) (lf 1155085)) (lf 8486322021408760414342) (lf 127008023060679) (lf 7181262891)) (node (node (lf 10182981059645284720658) (lf 15033172003) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737416605713) (lf 133605361361107) (lf 139104664330421)) (node (node (lf 50029859659787) (lf 131954281152576) (lf 50029859659787) (lf 50029859659787)) (lf 11437233557518980268054) (lf 123709622509781) (lf 3490079)) (node (node (lf 35736342749201) (lf 138554706460786) (lf 35736342749201) (lf 35736342749201)) (lf 35738221912093) (lf 139103053717661) (lf 3440987)))) (node (node (node (node (lf 1543626759) (lf 3359091) (lf 1543626759) (lf 1543626759)) (lf 88521223381137) (lf 1581239) (lf 133056209641634)) (node (node (lf 10671497359) (lf 102265050841116) (lf 10671497359) (lf 10671497359)) (lf 1400875) (lf 15638012041) (lf 7584194665)) (node (node (lf 87421443301523) (lf 123156980039726) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827363070096) (lf 7852499029) (lf 2072701)) (node (node (lf 8043618172539877081226) (lf 133055269191766) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 66524816023593) (lf 1794139) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 811043) (lf 1441187618644951072) (lf 128108608643239)) (node (node (lf 97316510998665) (lf 100066161770526) (lf 97316510998665) (lf 97316510998665)) (lf 15906218155) (lf 14832738507) (lf 1666395090623021106)) (node (node (lf 1253401) (lf 15369420854) (lf 1253401) (lf 1253401)) (lf 8929061901273753084066) (lf 12617969311018801217558) (lf 3162371)) (node (node (lf 6936696433977169445004) (lf 133055940280416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614182553) (lf 53332555817045) (lf 3440961))) (node (node (node (lf 5033287691) (lf 117657408552976) (lf 5033287691) (lf 5033287691)) (lf 1026919682631073954) (lf 1679561) (lf 136904835915945)) (node (node (lf 10403094675) (lf 11678277678) (lf 10403094675) (lf 10403094675)) (lf 97318524477583) (lf 1728595) (lf 68727597867061)) (node (node (lf 7969822186296669536392) (lf 131953878499386) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443154611) (lf 53332287348809) (lf 3277077)) (node (node (lf 87421577519247) (lf 131956831289446) (lf 87421577519247) (lf 87421577519247)) (lf 846779546229620890) (lf 139103322218715) (lf 3162451))) (node (node (node (lf 112710479126669) (lf 105563317338136) (lf 112710479126669) (lf 112710479126669)) (lf 7046766631) (lf 15503777927) (lf 68727060930637)) (node (node (lf 117108257235091) (lf 15436374118) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446929) (lf 120410953375891) (lf 9298276040562678857908)) (node (node (lf 87421711769739) (lf 14362001475) (lf 87421711769739) (lf 87421711769739)) (lf 1396146124410372118) (lf 136904298930391) (lf 3227941)) (node (lf 35736342732825) (lf 106115557187741) (lf 9298154428528259072156) (lf 3318163))))) (node (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (lf 35736342700049) (lf 139100906021037) (lf 1585320401323098144)) (node (node (lf 17043571204107) (lf 15369175064) (lf 17043571204107) (lf 17043571204107)) (lf 7046766601) (lf 7047028807) (lf 139104396091565)) (node (node (lf 1237015) (lf 16241279011) (lf 1237015) (lf 1237015)) (lf 106114751783057) (lf 1089988771796639890) (lf 1693419988130136120)) (node (node (lf 120407060603019) (lf 16107044931) (lf 120407060603019) (lf 120407060603019)) (lf 828762948696850582) (lf 136904298930389) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (lf 123708011454621) (lf 1532063) (lf 1876195)) (node (node (lf 11745222791) (lf 123155772080156) (lf 11745222791) (lf 11745222791)) (lf 783720904639398026) (lf 13758980235) (lf 132507057856689)) (node (node (lf 118208171548823) (lf 131953073193006) (lf 118208171548823) (lf 118208171548823)) (lf 32439284424723) (lf 16443416787) (lf 1711436585126035516)) (node (node (lf 103914654638235) (lf 15369715802) (lf 103914654638235) (lf 103914654638235)) (lf 106115288719513) (lf 1558295504352788506) (lf 3211577))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 434221) (lf 12953460897) (lf 1044962122311188646)) (node (node (lf 792721505079378060) (lf 119857371365406) (lf 792721505079378060) (lf 792721505079378060)) (lf 15906349229) (lf 15906480269) (lf 134156727894194)) (node (node (lf 101715094462613) (lf 136351656640566) (lf 101715094462613) (lf 101715094462613)) (lf 4094074931) (lf 119311441748119) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 868453) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1531963) (lf 68725718605853) (lf 3195205))) (node (node (node (lf 10403029131) (lf 9664544784) (lf 10403029131) (lf 10403029131)) (lf 127005338443943) (lf 1876181) (lf 9150666052578913616040)) (node (node (lf 14161207443) (lf 12885426211) (lf 14161207443) (lf 14161207443)) (lf 792729753094504590) (lf 63227757748243) (lf 136905641320661)) (node (node (lf 50029859676187) (lf 117660629778496) (lf 50029859676187) (lf 50029859676187)) (lf 16443220149) (lf 66526426882073) (lf 3244315)) (node (node (lf 18144022470681) (lf 16241279082) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311931) (lf 121510733389981) (lf 3408215)))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (lf 88521357631641) (lf 106115557073053) (lf 123709823844512)) (node (node (lf 25840603750407) (lf 133051108442136) (lf 25840603750407) (lf 25840603750407)) (lf 15637749927) (lf 7047159881) (lf 925803)) (node (node (lf 47832447000599) (lf 16912769148) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607917) (lf 5973385299) (lf 136905641238713)) (node (node (lf 120409073901723) (lf 119861129461846) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558569) (lf 123709622395033) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (lf 123708011454609) (lf 864793395251757214) (lf 1892455)) (node (node (lf 9346855575561) (lf 131951865233436) (lf 9346855575561) (lf 9346855575561)) (lf 4094009387) (lf 630859) (lf 16175169712)) (node (node (lf 118208171532435) (lf 102266795671606) (lf 118208171532435) (lf 118208171532435)) (lf 92487031319405306755432466) (lf 14564368533) (lf 139104127525053)) (node (node (lf 103914386186381) (lf 133055537627226) (lf 103914386186381) (lf 103914386186381)) (lf 136901614297241) (lf 120410684874907) (lf 3440955))) (node (node (node (lf 900812294115631238) (lf 86871082516496) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482915) (lf 614467) (lf 66528037642343)) (node (node (lf 1812111379) (lf 126454441230366) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 1654926) (lf 133605831098546)) (node (node (lf 119307280490633) (lf 117660227125306) (lf 119307280490633) (lf 119307280490633)) (lf 3825639445) (lf 972895731106496662) (lf 3449251)) (node (node (lf 1288047087694594062) (lf 16241279077) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 1414163272303001626) (lf 53332555702301) (lf 3342661))) (node (node (node (lf 13624270987) (lf 138548129792016) (lf 13624270987) (lf 13624270987)) (lf 127005338427527) (lf 14430052551) (lf 59930564976683)) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 120410953392339) (lf 134706483601589)) (node (node (lf 32437673615379) (lf 15369502784) (lf 32437673615379) (lf 32437673615379)) (lf 31339772796951) (lf 53332287234073) (lf 3359007)) (node (node (lf 18144022437905) (lf 136355548954736) (lf 18144022437905) (lf 18144022437905)) (lf 68723570860077) (lf 139103322218701) (lf 3293529)))) (node (node (node (node (lf 1006706695) (lf 3309933) (lf 1006706695) (lf 1006706695)) (lf 123705863954585) (lf 139100905906333) (lf 1859683)) (node (node (lf 87420906365063) (lf 10940022812) (lf 87420906365063) (lf 87420906365063)) (lf 12416524425) (lf 13490512009) (lf 876591)) (node (node (lf 47830836371463) (lf 11677491246) (lf 47830836371463) (lf 47830836371463)) (lf 132503030800529) (lf 6241853525) (lf 136905573990584)) (node (node (lf 8043492070650799079562) (lf 126458199326806) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 66524279136281) (lf 8265118743802991411352) (lf 3162419))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (lf 319523) (lf 1441187618913452080) (lf 6913024039)) (node (node (lf 88520417992841) (lf 10603487262) (lf 88520417992841) (lf 88520417992841)) (lf 3288702989) (lf 893005) (lf 64329148424243)) (node (node (lf 7895918115861830975622) (lf 119858981978166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 133602945163411) (lf 9003002018649834406036) (lf 139104060407996)) (node (node (lf 121506572181645) (lf 126458870415456) (lf 121506572181645) (lf 121506572181645)) (lf 106115288604825) (lf 120960977551514) (lf 3350935))) (node (node (node (lf 2885787659) (lf 102264245534736) (lf 2885787659) (lf 2885787659)) (lf 1482925) (lf 630857) (lf 132506789404873)) (node (node (lf 3422773267) (lf 136350046027806) (lf 3422773267) (lf 3422773267)) (lf 3154468879) (lf 6510157841) (lf 66528306159669)) (node (node (lf 6789122479188201341064) (lf 15369453626) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622771) (lf 1777753) (lf 3211535)) (node (node (lf 88521357582479) (lf 16912449637) (lf 88521357582479) (lf 88521357582479)) (lf 12685107355) (lf 105181121531399715324264476) (lf 3342663))) (node (node (node (lf 42333143965709) (lf 95667712540696) (lf 42333143965709) (lf 42333143965709)) (lf 1384489) (lf 118210990497927) (lf 1941613)) (node (node (lf 10182981059645553156114) (lf 15033720928) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446957) (lf 120410819158163) (lf 9298276040563618513076)) (node (node (lf 50031738740763) (lf 133053792796736) (lf 50031738740763) (lf 50031738740763)) (lf 1396146674501828646) (lf 136903762043093) (lf 3522847)) (node (node (lf 53328528793617) (lf 138555109113976) (lf 53328528793617) (lf 53328528793617)) (lf 68723839311917) (lf 139103053652125) (lf 3490139)))) (node (node (node (node (lf 2617368583) (lf 3391859) (lf 2617368583) (lf 2617368583)) (lf 106113677893785) (lf 1581231) (lf 827491)) (node (node (lf 11745239183) (lf 105563585773596) (lf 11745239183) (lf 11745239183)) (lf 58827831877675) (lf 1044953874296258696) (lf 925805)) (node (node (lf 100615582834835) (lf 11677769774) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 6241820693) (lf 68727329235005)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 66524816023577) (lf 51133398278171) (lf 3408183))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (lf 1368227) (lf 12953559217) (lf 128108608413863)) (node (node (lf 97317584773261) (lf 102265185058846) (lf 97317584773261) (lf 97317584773261)) (lf 12685025453) (lf 15906480331) (lf 134706483716307)) (node (node (lf 48932092911641) (lf 126456051843126) (lf 48932092911641) (lf 48932092911641)) (lf 8929061900174174208146) (lf 1540279456911474710) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 136354475212896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7084382990303170461848) (lf 53332555817037) (lf 3506497))) (node (node (node (lf 2885902347) (lf 119856431841296) (lf 2885902347) (lf 2885902347)) (lf 1368103) (lf 1745097) (lf 136905372803273)) (node (node (lf 12013707411) (lf 12214255651) (lf 12013707411) (lf 12013707411)) (lf 11879702671) (lf 63227757764691) (lf 112434528969722038816768052)) (node (node (lf 7969822190145161576584) (lf 133053390143546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685090997) (lf 66526963769431) (lf 3375385)) (node (node (lf 10671579279) (lf 133056342933606) (lf 10671579279) (lf 10671579279)) (lf 1548349) (lf 123709890977949) (lf 3277139))) (node (node (node (lf 112711552966797) (lf 10201096216) (lf 112711552966797) (lf 112711552966797)) (lf 3825606697) (lf 127008023044231) (lf 68727060930605)) (node (node (lf 99516339626131) (lf 868387) (lf 99516339626131) (lf 99516339626131)) (lf 91882494582086001678942224) (lf 133605092909203) (lf 2039929)) (node (node (lf 120407194837147) (lf 14630469699) (lf 120407194837147) (lf 120407194837147)) (lf 12416639155) (lf 123709622509721) (lf 3260709)) (node (lf 53328528777241) (lf 139101174472891) (lf 9298167940976408625308) (lf 3375457))))) (node (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 139100906021021) (lf 123709890961569)) (node (node (lf 17043571204103) (lf 126454038577176) (lf 17043571204103) (lf 17043571204103)) (lf 89464347826477860678582280) (lf 729161) (lf 132507057627309)) (node (node (lf 17044108140563) (lf 16241680498) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607919) (lf 1089990970819895442) (lf 1693419987324829752)) (node (node (lf 120409073885339) (lf 16241279043) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 123709622493337) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (lf 106113677861009) (lf 1499311) (lf 1908965)) (node (node (lf 11745353871) (lf 15369207836) (lf 11745353871) (lf 11745353871)) (lf 837764100167843978) (lf 14698504331) (lf 16175169768)) (node (node (lf 100615582834823) (lf 133052584837166) (lf 100615582834823) (lf 100615582834823)) (lf 63225878470707) (lf 14295916693) (lf 139104664527069)) (node (node (lf 86322065875085) (lf 126458467762266) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184567) (lf 121510733439179) (lf 3277113))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (lf 10773348927599370633250) (lf 106115557171377) (lf 127558852591782)) (node (node (lf 792721505079378056) (lf 123155906297886) (lf 792721505079378056) (lf 792721505079378056)) (lf 15906218125) (lf 13624729743) (lf 134156727763122)) (node (node (lf 101715094462601) (lf 138550679928886) (lf 101715094462601) (lf 101715094462601)) (lf 3557187605) (lf 119311441649815) (lf 3293443)) (node (node (lf 1302559) (lf 1876074) (lf 1302559) (lf 1302559)) (lf 33539064487979) (lf 68725987057749) (lf 3227973))) (node (node (node (lf 13624254603) (lf 131951059927056) (lf 13624254603) (lf 13624254603)) (lf 100616656707719) (lf 125358554317000) (lf 7315742819)) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 102157552558725185994768402) (lf 136905641320629)) (node (node (lf 50029725442067) (lf 119859653066816) (lf 50029725442067) (lf 50029725442067)) (lf 16443154581) (lf 66526963769429) (lf 3391773)) (node (node (lf 18144022470673) (lf 16643981418) (lf 18144022470673) (lf 18144022470673)) (lf 33539064504349) (lf 139103053766813) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (lf 88521357631633) (lf 139101174472877) (lf 15101296800)) (node (node (lf 9961448974183116652550) (lf 136349643374616) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12416589993) (lf 7047028745) (lf 925799)) (node (node (lf 30238650327059) (lf 100067235512366) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833297) (lf 6241820755) (lf 136905641107641)) (node (node (lf 120409073868947) (lf 123159664394326) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 136904298930329) (lf 3326251))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (lf 7084274890716363292816) (lf 1581121) (lf 7047274535)) (node (node (lf 3288473615) (lf 133051376877596) (lf 3288473615) (lf 3288473615)) (lf 3020251149) (lf 6241755211) (lf 16175136944)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 133602945179827) (lf 16443482325) (lf 139104597410012)) (node (node (lf 121506572230797) (lf 136354072559706) (lf 121506572230797) (lf 121506572230797)) (lf 106115288703129) (lf 120960977617098) (lf 3506491))) (node (node (node (lf 900812294652502150) (lf 10939924496) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417385) (lf 680003) (lf 108807751488355205487820872)) (node (node (lf 3422724115) (lf 10604068894) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 1622158) (lf 2007157)) (node (node (lf 119309428007061) (lf 119859250413626) (lf 119309428007061) (lf 119309428007061)) (lf 7852204085) (lf 118761685926038) (lf 3514795)) (node (node (lf 1288047087694561294) (lf 16242221170) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1414163272302936090) (lf 68725987057693) (lf 3162439))) (node (node (node (lf 13624369291) (lf 85772107743256) (lf 13624369291) (lf 13624369291)) (lf 127005875298439) (lf 15503794375) (lf 7181459531)) (node (node (lf 15944596496403) (lf 14630469667) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446959) (lf 133605092925651) (lf 139104933028053)) (node (node (lf 50029859659795) (lf 126456722931776) (lf 50029859659795) (lf 50029859659795)) (lf 31339772698647) (lf 66526963769369) (lf 3408159)) (node (node (lf 35736342749209) (lf 138554572243056) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860061) (lf 123709890863261) (lf 3359067)))) (node (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (lf 123705863954577) (lf 7084401006900703232156) (lf 106993846205060452603936802)) (node (node (lf 96216999387271) (lf 95667980976156) (lf 96216999387271) (lf 96216999387271)) (lf 15637881001) (lf 15638143177) (lf 843823)) (node (node (lf 47832447049751) (lf 117659421818926) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607889) (lf 7852466261) (lf 136904768684216)) (node (node (lf 8043618172539944263826) (lf 14362165334) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35737953542169) (lf 9150562459341049888920) (lf 3277107))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (lf 352291) (lf 1441187618913452064) (lf 6912794663)) (node (node (lf 97316511015049) (lf 10940039198) (lf 97316511015049) (lf 97316511015049)) (lf 7315267629) (lf 630797) (lf 1666395641519816754)) (node (node (lf 7896026202252887867526) (lf 123157516910646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 133603213598867) (lf 1761367) (lf 1139544861982818492)) (node (node (lf 121508719730837) (lf 15033253984) (lf 121508719730837) (lf 121508719730837)) (lf 136902151184553) (lf 120410617757850) (lf 3375425))) (node (node (node (lf 1812062219) (lf 105562780467216) (lf 1812062219) (lf 1812062219)) (lf 1876141) (lf 696393) (lf 132506789404841)) (node (node (lf 5570256915) (lf 138549069316126) (lf 5570256915) (lf 5570256915)) (lf 3154436111) (lf 7584096273) (lf 68727329415253)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685058227) (lf 53332287348821) (lf 3244303)) (node (node (lf 10805829783) (lf 16913309820) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 123709890978005) (lf 3342667))) (node (node (node (lf 86321394720907) (lf 100065759117336) (lf 86321394720907) (lf 86321394720907)) (lf 3288670247) (lf 15503909063) (lf 68727060930667)) (node (node (lf 86321931657363) (lf 1876131) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 133604958691475) (lf 9150688575524852891828)) (node (node (lf 85232590957988797898440714) (lf 136352327729216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1396146674501828630) (lf 119311441764505) (lf 3178789)) (node (lf 53330676293663) (lf 68723839311901) (lf 9298167940976811344076) (lf 3539291)))) (node (node (node (node (lf 4764852231) (lf 3424627) (lf 4764852231) (lf 4764852231)) (lf 123705863938201) (lf 1581215) (lf 860261)) (node (node (lf 10671480971) (lf 10469531676) (lf 10671480971) (lf 10671480971)) (lf 58827831894059) (lf 1663051) (lf 925801)) (node (node (lf 118207768879251) (lf 15369355310) (lf 118207768879251) (lf 118207768879251)) (lf 32439284441139) (lf 7852433429) (lf 1711436585663037532)) (node (node (lf 51131384569877) (lf 138552827412566) (lf 51131384569877) (lf 51131384569877)) (lf 94300641436780481642561560) (lf 1558296054712647754) (lf 3424567))) (node (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (lf 1400995) (lf 12953559201) (lf 127558852821190)) (node (node (lf 6493974569610265067656) (lf 105563719991326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 13758980237) (lf 134706483716275)) (node (node (lf 84628054252200188107210772) (lf 12214681654) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8929061901273685835922) (lf 1540279456911376406) (lf 3195139)) (node (node (lf 8117414157133615939732) (lf 138553498501216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150449853405433594024) (lf 68725987057755) (lf 3522881))) (node (node (node (lf 5033385995) (lf 123154966773776) (lf 5033385995) (lf 5033385995)) (lf 30239724216359) (lf 1876169) (lf 136905372803241)) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 63228026200147) (lf 112434676543674628493180980)) (node (node (lf 7969822190145161560200) (lf 136351925076026) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622741) (lf 53332287348761) (lf 3424537)) (node (node (lf 10671546511) (lf 136354877866086) (lf 10671546511) (lf 10671546511)) (lf 35738222026805) (lf 139103053766869) (lf 3293523))) (node (node (node (lf 918828891648401546) (lf 117657945423896) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288670217) (lf 1035945575462789254) (lf 68726792233005)) (node (node (lf 99516339658901) (lf 1335402) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 133605361344659) (lf 66528305946681)) (node (node (lf 102814874558611) (lf 15033172035) (lf 102814874558611) (lf 102814874558611)) (lf 12416639143) (lf 136903762043081) (lf 3309861)) (node (lf 35736342732817) (lf 103916399665309) (lf 1843297) (lf 3408225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244a4fbc4f90a95 0x215a178c2f105f6 0xbc6178885105de 0x27e64ed86911241) (w 0x27e434786971249 0x27ee423876c93f3 0x27fe0e589fd8f6e 0x1eda500c06b0999)) (q (w 0x27f421c4a03908e 0x26e42b7888a940b 0x5d40e54a0793da 0x282e04e84cc9413) (w 0x10ec3dfc7510f7d 0x10ec3a787bc941b 0x20cc4184a0f8ee6 0x1c0c509c7bb1423))) (q (q (w 0xbc2674a158876 0x28660ba8950942f 0x200250dc58108cd 0x287e4188a1d9066) (w 0x28864d3817512ad 0x20b2511c9fb0ff9 0x20c2664a25908e 0x28a642387fc944f)) (q (w 0x1ff43d4c8470f51 0x1f2c3fd877e9457 0x28be22c8a2d848e 0x1322512ca250f35) (w 0x11a42644a318a92 0x28d623b84c89467 0x219251bc28d0cc9 0x1b42674a3989ae)))) (q (q (q (w 0x28f625284669477 0x16d451fc0690999 0x1d443ba4a41894e 0x290e01884ce8eeb) (w 0x29164d585c11159 0x7dc523c1171411 0x292e1f188ac9493 0x133a526c469099d)) (q (w 0x20c5264a4f8136 0x294e094855094a3 0x2956346869313b5 0x7dc52bc1750399) (w 0x7dc0f9885e94b3 0x90419b801094b7 0x1e5641c879494bb 0xcae123832b0eee))) (q (q (w 0x198a52fc39106e9 0x10d2530c4930c7a 0xd8437d4a6387ca 0x7c408481ce94cb) (w 0x29a61aa833894cf 0xf2c535c7a90f6d 0x7dc1f2843714db 0x25a42ed897894df)) (q (w 0x8ac3074a7192ce 0x1fe441587c694e7 0x1b8c3634a7588b2 0x10e44fe81ce94ef) (w 0x29ee2c6861094f3 0x29f641f88410ffd 0x22e253fc58f0c21 0x42540c41f083a))))) (q (q (q (q (w 0x1d4c41e4a8391da 0x2a1e1d48154950b 0x1ef4401c8051005 0x1e7e3a6879e9513) (w 0x2a143b64a8b86f2 0x20fc42087b88edb 0x1fba547c439151b 0x2a4e3fe8a91908e)) (q (w 0x1eaa54ac74f0f5d 0x2a5e3b787ab9082 0x4254aca950fe9 0x2a4441e48f191e2) (w 0x2a6e48680109533 0x42473c8e70021 0x238c00848f591ea 0x119c2f6860e91c7))) (q (q (w 0x2a76308858d0b0e 0x2a7e2f685e908cd 0x2a862f184a30b69 0x183a50dc5771435) (w 0x2c0cb4aa38bb6 0x23dc00841978332 0x211c3cd419988ce 0x2a96509870491ef)) (q (w 0xde4553c8f70f6d 0x2aae18e83cc9553 0xde4556c74f0f41 0x18ac3974aaf8ee6) (w 0x20cc3f34ab18c52 0x14fc55ac7711567 0x1f8e42387e2956f 0x1e7c3b84ab9905a)))) (q (q (q (w 0x2af607081389577 0x267246fc8df0021 0x2afe4b289330722 0x2512560c5e308cd) (w 0x2b0e49b89330aba 0x57a41fc841107d 0x1d3c3b94ac58772 0x1dce2c187148e9f)) (q (w 0x24dc4b483911379 0x1e9441d8778958f 0x1d143cb47a5848e 0x96a3a2c77d065a) (w 0x1162476c99311da 0x18ac3984ac98f86 0x243412d4acb8c52 0x1a5c328490d93ae))) (q (q (w 0x1d2c3c049d78d22 0xd34516474b848e 0x3942d9434d88b2 0x28b637187148f03) (w 0x1a9a566ca890871 0x1eac3ce4acf8d06 0x1b12568c37b079a 0x21043f84ad38dc6)) (q (w 0x168456bc7e515ab 0x2b6e54f860895b3 0x1c4256ec477099d 0x194c4ca4adf8dc6) (w 0x1a0c3564ae19332 0x2b9632b864695c7 0x6dc0814ae784ca 0x2a20dbc3630a62)))))) (q (q (q (q (q (w 0x2ba626784c900da 0x183c26484bb08cd 0x2bb655b81ce95d7 0x16ba577c8b9122e) (w 0x1a344674af1894e 0x13844d34af391a2 0xf8c4594af593ba 0xf8c4544af787ca)) (q (w 0xfdc4954af992ae 0xfdc4f44afb912e 0x283c0e74afd9156 0x236e46d801095ff) (w 0x2c06312862b0d85 0x2c0e2bb84f10a9d 0x2c16144828d0d5d 0x2c1e349868f13c5))) (q (q (w 0x255c46681631151 0x189c31587129613 0x2c3624b86ae9617 0x2c3e4f186951249) (w 0x2c46348868d1245 0x15744944b0f961e 0x1a544db4b13922e 0x127258bc91b162b)) (q (w 0x11ec2674b198caa 0x2c7632586ae9637 0xf061e182510781 0x206a1e1c833103d) (w 0x2c74381481f908e 0x11e42674847905a 0x11e405284ce963f 0x93c12a83be9643)))) (q (q (q (w 0x2c9614783189647 0x1c8c593ca8d086d 0x2cae420879c9653 0x2a1440d4b2d903a) (w 0x2cbe14b849c950b 0x210a598c4d71331 0x1d3641887230e9a 0x133a418c6290d15)) (q (w 0x20fc4174b33806e 0x2cde3db8436966b 0x1cea59cca6b0799 0xc3bb8b3b9072) (w 0x192c3814b3d848e 0x2d063698704967f 0x23525a1c56f0e09 0x210440e4b458da2))) (q (q (w 0x2d1e17386ac903b 0x1d4e3a9881b0d6d 0x13240dc6750d4d 0x1edc21c4b498932) (w 0x279c1c889709697 0x2d165a288d6969b 0x1cee39e873b0005 0x1ae239ec4a70999)) (q (w 0x28943834b4f8da2 0xe444474b5186f2 0x29ac1e74b53871e 0x257c14f892896ab) (w 0x243c1c8891296af 0x1d463a887b096b3 0x2d0a3d8c6750e49 0x1ea441e4b43872a))))) (q (q (q (q (w 0x2d761c8843a96b7 0x2d7e36783dd0e65 0x216a5b0c391117d 0x177c5604b639662) (w 0x2d9623684c89583 0xdda5b3c52b0ded 0x1b3c3994b69954e 0x63c2d94b6b8b72)) (q (w 0x1cd41b2872e96db 0x2dc619383cc96df 0x2fa5b9c5250a09 0x11bc2674b758622) (w 0x2de632a86a696ef 0x1cd25bdc2e70d5d 0x20e43ed4b7d8a5e 0x18225bfc7c30fb7))) (q (q (w 0x29c46d4b818bb6 0xbb44334b838146 0xde25c2c2f1124a 0x14843044b8784ba) (w 0x2e2e1ca89769713 0x153c236857308cd 0x11b42a84b8d8aa6 0x16da5c8c579171f)) (q (w 0x17642334b9389f2 0x2e5e1f7889c972b 0x2e6601a80390aa5 0x13325cdc52908cd) (w 0x12442a74b9d814e 0x2e862518466973f 0x1a9c35682930cc5 0x14ac24c84669747)))) (q (q (q (w 0x15cc2bc8466974b 0x2ea615e8416974f 0x183a5d5c4790aa5 0x14a42d94bad8422) (w 0x162c2334baf88ce 0x2cae59587f09763 0x16ca5d9c675168d 0x148c2334bb58976)) (q (w 0x1c5c1b086f8976f 0x175c5ca4bb98e22 0x2ef62b287049777 0x18225dfc1d70c21) (w 0x21cc0084bc1974e 0xc59d87c290e7 0xc9459e47c388b2 0xd9437d4b3b863e))) (q (q (w 0x9240084bc38e56 0x11842cb86108493 0x14ac3974bc588b6 0x2f2624b8610978f) (w 0x2f2e487838f10e9 0x181230cc6250c31 0x1bc2684acd959a 0x2f3e27c854e979b)) (q (w 0x1b0a529ca1b14a5 0x13cc2d98bd18a5e 0x2f562ed873297a7 0x2f5e38882970e29) (w 0x24aa5cfcb9f0aa5 0x1d141234bd98e66 0x2f6e51186048e8b 0x2ed42db4bdd8396))))))) (q (q (q (q (q (q (w 0x2f7e08581ca976b 0x7325f0c8410edd 0x7cc1e68be3952e 0x8b43074be587ca) (w 0x1684595837697cf 0xf3a595c4e1064e 0x15ec2a74be9952e 0xddc55d81ce97d7)) (q (w 0x2fbe1fb843697db 0x1a2a552caa5086d 0x1b3c380468b8982 0x12540274bf18c96) (w 0x194c3574bf3805a 0x1fc65f087f097eb 0x2f860ba85a31412 0x2fde2c6858708cd))) (q (q (w 0x1c1c58ec2e71639 0x2fee1ce843b17f3 0x1a2a5d8c5851761 0x1a2e35786a70582) (w 0x2ada5fec1630395 0x2ffe5ef810b0abe 0x300642481e710dd 0x3240628027009d)) (q (w 0x301623b85529807 0x2ba2603c5bf0b45 0x28fa604c4cf0062 0x2a4c3024a3f80de) (w 0x1f5a606c5a11817 0xc25087490f6a 0x304625184cc981f 0xddc556caad0fd1)))) (q (q (q (w 0x305608081549827 0x72c60bcabb06ed 0x1f9c50e86049833 0x287655a81ce8fcf) (w 0x2adc0e54c1b8a7a 0x195c3204ab7822e 0x1dc0604c1d84d2 0x7ac44b4c1f8122)) (q (w 0x308e20388969843 0x2f642df85c11256 0x11625ecc5b90b7e 0xfc0aa47cd8f9a) (w 0x309e0958874984b 0x1c923cdca290f35 0x2a044894a29951a 0x30a604984cc951b))) (q (q (w 0x2442615c22b1539 0x30be4898c2d87ca 0x18423f4c8050fd1 0x8543084c318452) (w 0x30d621288b89867 0x30de40387bf17dd 0x2a23d1c7c10f45 0xdc2a74c398452)) (q (w 0x14ac3044c3b8a96 0x133401984c8987b 0x2a042128c2e987f 0x106c6174c419172) (w 0x310e1f783cc985f 0x1822622c1e30c1d 0x26c45c4c478aaa 0x30fc23f4c4990a2))))) (q (q (q (q (w 0x106c4894c4b8992 0x313e2bd8608989b 0x72a628c1f71171 0x13043044c53822e) (w 0x7ac0de889698ab 0x1fec4134c5783c6 0x316622c86df0f96 0x200462dcab30a79)) (q (w 0x317e25e8a3498bb 0x196c320828b0e2d 0x196c134864098c3 0x1f1e3e3845898c7) (w 0x1922632c47b0c91 0x1c4251bc63f146e 0x8ac43a4c678ca6 0x31a64878b59072a))) (q (q (w 0x2a32635c6e30e5d 0x2144636c1f50416 0x31c6367872298df 0xcbe373832f0d8d) (w 0x1652639c6cf0e3d 0x5d42d14c75875a 0x154c095859898ef 0x1f2c22c412b8a96)) (q (w 0x1b341ad86fa8f97 0x2d6421b4c798d86 0x7c41048a8c98f7 0x7dc1058c4898fb) (w 0x59461189109893 0x2dfc22c4c2382ea 0x31fe21c891296ff 0x7d4489831710a1)))) (q (q (q (w 0x162438a4c8183ee 0x321632586a69907 0x16da3fac8050fe9 0x30d44884c878322) (w 0x1fbe50187ee986b 0x27e2501c11706ed 0x31ec4894c899746 0x5940b58c3498f7)) (q (w 0x322e0808534986b 0x5d43028a2b0799 0x30dc3024a2b83ee 0x2d641ce8c26986f) (w 0x31242664c279226 0x323e5098436991b 0x24aa648c5e90e5d 0x16e42df8c938e5e))) (q (q (w 0x325e08b890e992b 0x184264ccc810d59 0x1cba64dc60f0a52 0x11dc2a54c9d953e) (w 0x328632986a6993f 0xcf230cc2430c31 0x8f4138433d8482 0x1bde31586f684e3)) (q (w 0x186a37cc62b0df1 0x8fc153461b8486 0xa9611f82a4854f 0xcfa139c23d04e5) (w 0x189c530433f8482 0x1bd631586f494c3 0xce219dc2410675 0x18ac53243398482)))))) (q (q (q (q (q (w 0x1bee31586fa94cb 0x1992344c6290d11 0x189c33146658c4e 0x29a61208a688cc7) (w 0x2e0a5c2c42f1709 0x18ac5d24b83813e 0x2d9e3158b66974b 0xa8a5e1c52f1785)) (q (w 0x187c32742a3846e 0x194630f86508c9f 0x128236fc6230dbd 0x188c37044a1889a) (w 0x1b7631186dc8dc3 0x1a02196c2390659 0x113c27546818c42 0x139e22784e689d7))) (q (q (w 0x98a274c44f09d1 0x112c2354263846a 0x185e11d861688d7 0x2c0a4ebc61f13ad) (w 0x11bc58c4b03823e 0xcae11c832a9633 0x2baa607c44d181d 0x1d1c0014aeb88b6)) (q (w 0x1d263a480028e8f 0xa39fc73f0005 0x1d0c00147418e82 0x1d0e3bb82468007) (w 0x91a3bbc779048d 0x1df412347798ef6 0x91e3bf82468ef7 0x1162143c789050d)))) (q (q (q (w 0x1f2422c477d8f8a 0x1d9e420876688b3 0xa1a3afc8330ebd 0x20143b042879066) (w 0x1da640287688ec3 0x1daa3b1c7c10ec5 0x20e4404476b8f82 0x1e2641c87ce8eff)) (q (w 0x1cfa3c1c8390f05 0x20ec3bb473f9076 0x1df641d877c8eef 0x1de23a0c82b0e81) (w 0x20ac3e347799056 0xe40c80028f83 0x11623bdc8190ef5 0x1fec3e944599032))) (q (q (w 0x1f1e3fd87de8f8b 0x1d1a3e4c7fb0fd9 0x1fec3e547478ff6 0x1e3e3da878e8f97) (w 0x423a4c7b50e91 0x934008423d847a 0x90e1218010849b 0x4211fc23f0021)) (q (w 0x92c00842418482 0x1ed645b80108497 0x423e7c8fb0021 0x240c00847d3920e) (w 0x1fb644a80108fbf 0x423fdc90b0021 0x213c008480591fe 0x26004825a8023))))) (q (q (q (q (w 0x96a006c00d04b5 0x114430b400f801e 0x189430d425b8c3a 0x186e1468a608c2f) (w 0x2ffa404c62b1785 0x118c575481983e2 0x20ce3d583cc9057 0xb0412786630d5d)) (q (w 0x5ac62148399062 0x210630c86c29077 0x902427cc3d0d85 0x2f7a44ac00d0012) (w 0x84443a88b902ea 0x183a45bc1e3043e 0x23fe44b88fb8bde 0x248a481c3e3086d))) (q (q (w 0x242e49089078d26 0x1b12530c6931241 0x1ab2575c50301d6 0x17b43044bc38982) (w 0x310e1ce843a97ff 0x22e2651c6831745 0x1fc40e64ca58852 0x1e663a38798994f)) (q (w 0x14f2654c3e50799 0xf32655c7051572 0x32be1f18cad82c6 0x1dba658c4a31895) (w 0x59462948339066 0x2f462918bd09967 0x32d636285250d99 0x22e265bcad70b49)))) (q (q (q (w 0x1b42544cb9839a 0x32f626784c91977 0x2c3c3458cbf8c72 0x175c2f48bd1123e) (w 0x1abc16088309983 0x331665f8cc38d4e 0x331e2cd871b161e 0xe7421b89fd116d)) (q (w 0x78c21f8913082e 0xb141ab89110c1e 0x324439983dd07a6 0x21d44948cc71256) (w 0x15cc2c38bb1122e 0x247c2338cc10c12 0x244a45bc90b0d8e 0x64c428822517ca))) (q (q (w 0x74c04180991172 0x24440b0860f099e 0x10a40d28192998f 0x1ccc1ab83390c1e) (w 0x90423d8cc71256 0x16cc57883d901ce 0x1b1c18e88b71232 0x242c48f84671982)) (q (w 0x247c2338cc1187a 0x119c660884f1216 0x1a22427c90b123e 0x324445bc733058a) (w 0x33045c4884e987b 0x213e485891f08ce 0x73c08a81110e91 0x32461fa874a9713)))))))) (q (q (q (q (q (q (q (w 0x236a660c49f0999 0x33265c18cc79636 0x5ac3928a990b45 0x319a665c3ef0b8a) (w 0x19a43924ccd8dca 0xf941ce8436999f 0x334e2b28bfa99a3 0x1a9c329863918f1)) (q (w 0x2b542d084db161e 0x30d445c81cd0ede 0x132444b808303b2 0x130425d85ef099a) (w 0x184430481e30b72 0x335638d8461123e 0x242a66bca290871 0x140a66ac84f19aa))) (q (q (w 0x88c3074cd981ca 0x73266ec5ef19b7 0x30b266fc7250eda 0xfdc3924c2d8842) (w 0x2a4420c883d1226 0x30d466585a31222 0x20fc6674ce18b8a 0x79c0e58be10ede)) (q (w 0x225c18b83ef10a2 0x16e426085ef0d5a 0x2444307811702ea 0x106c20c822b121e) (w 0x78c0f488fe999f 0xf945f183ce91ff 0x243c210891102ea 0x11a43398aef022e)))) (q (q (q (w 0x127c26684c90106 0x1c1a5f1c8b9122e 0x192c671c43b1426 0x339635686a705ce) (w 0x3384307821f112d 0xcaa670c6750982 0xf3c1e68111053a 0x1edc4fd87a90396)) (q (w 0x24440ba83e50872 0x2d641c883990842 0x1ab467282e70736 0x244c47f8be319c2) (w 0x1acc48e88b9199e 0x284c53148ff922e 0x1ab432582e70e0e 0x2d6430784c10d16))) (q (q (w 0x10a410a89131222 0x165c47f841f084a 0x1184491891f1252 0x23fe42785550e36) (w 0x42c5e58a2715fd 0x28145044be390ea 0x2f8c210891107ca 0x1332502c8750216)) (q (w 0x244c50288b903b2 0xb9c30781e3088a 0x1a9c357868b097a 0x245c47f86530b1e) (w 0x213c485871b123e 0x20ac22286ac83b3 0x118451a8477097a 0x20ac0f18ce4888b))))) (q (q (q (q (w 0xe7451a8477097a 0x24a443a84451226 0x15540ec857b0afa 0x118466a8b0f1216) (w 0x2446d41d9909e 0x1b1a222c00d001e 0x281618e88ff89b6 0x2f8e325825d0c8d)) (q (w 0x108420b4ccf88d2 0x1ab463486eb057a 0x1a0c6728c9d0e6a 0x87c1158913161e) (w 0x15542cb860f03c6 0x118448f892917fe 0x764495884f0bda 0x31ac3418b0e97ff))) (q (q (w 0x76449585ed17fe 0x10fc39a4bff909e 0x17b43078a35097a 0x335604181cc887f) (w 0x192c21b8a130e11 0x1cd435386cf07ba 0xe745878683193a 0x78c43a843f1226)) (q (w 0x182430785550afa 0x17b4485891f1252 0x2ffc42781d91256 0x24ac2f68bff189e) (w 0x2f7a0ecc84f03b2 0x21d444b843f82ca 0x1c260f1822b044a 0xf3a5f8cbf10d4d)))) (q (q (q (w 0x194c3454bff96b6 0x19d41738cd699c3 0x339e32986a70d5e 0x316e3b8856518b5) (w 0x325e540841b192d 0x165c27c84a30b5d 0x182430784610456 0x136c29e4ce98bb2)) (q (w 0x16d403480a899d7 0x33b625184cd187e 0xc62677c4bd0e69 0x1ab439a8657057a) (w 0x33b2678c6830d4e 0x11842cb82150452 0x24642ec86090c1e 0x2c3a676c84f03b2))) (q (q (w 0x244c0f1892919ca 0x21d42d7839d097a 0x244c676857d09f2 0x183c304855519d2) (w 0x213c0ec89190bb2 0x28cc29d4ce99252 0x42c5ef87711566 0x16bc2da84db02c2)) (q (w 0x12f42da81d31172 0x21d458786530d4e 0x18240f185550b1e 0x313a0e9c5d90c1e) (w 0x74c48b453b8bb2 0x76448c8ce90a76 0x33320e9c84f1216 0x19d438f41d98b0a)))))) (q (q (q (q (q (w 0x213e54c85a08a77 0x42c2d08ad70a79 0x1c7a674c4e10aca 0x2e8c33a81cb0eda) (w 0x33a448b8b8d020a 0x8ac45c887502ca 0x249c36885230432 0x225c30881e303a6)) (q (w 0x24642f4892b0bd6 0x24a44fc85b90bae 0x1db648f84670a52 0x10da676cc350b41) (w 0x245c5c68c27984e 0x1efc5488ced09c2 0x2bec3918845107a 0x1b44291876d1226))) (q (q (w 0x18440f181d3124e 0x17a449585eb112e 0x24a42dc85d71232 0x1db648f84670a52) (w 0x2a441f7883d0e45 0x30d420c85a11222 0x138464f891699e7 0x309c2a74cf399e6)) (q (w 0x2a4467684e1122e 0x1c8c422883d0f7e 0x78c679891315f6 0x24ac36888970c22) (w 0x74c49389290b72 0x24642f585230a52 0x247c23385e90bae 0x434655476d8eda)))) (q (q (q (w 0x2fbc3f785a0984f 0x78c2218913186a 0x1fbe27083870c22 0x244c45c89ff17dd) (w 0x78c61a844303ae 0x245c5c68611020a 0x249c38a83870fde 0x246429185b903a6)) (q (w 0x225c2f4892b0bae 0x119c29785290bd6 0x11123b6c76d123e 0x1fbe48f83b1076e) (w 0x2f7c61ac7f10b41 0x8ac45c887502ca 0x1c8a655c1e30432 0x213e1f7816b109e))) (q (q (w 0x1b4002847f099d 0x33d662584a919e7 0x1c8c41d86b50b41 0x33e64fe843699ef) (w 0x306267dc76d0c11 0x2a3c3914cfd864e 0x2a3e36885c507ee 0x316a203c4070e65)) (q (w 0x13843848c5b8216 0x8ac43a82191172 0x33fe3b6860e8e13 0x306a613c395184d) (w 0x34062b2810b03da 0x309c5528c2d121d 0x1c12616c39d0da2 0x1efc416843716be))))) (q (q (q (q (w 0x2052681c7eb0fc6 0xae4682c6810f96 0x1ddc40786509a0f 0x22e404f84a89a13) (w 0x11a408584c9099e 0x24ac68185390a7a 0x1c24489839d185a 0x161c48b887509c2)) (q (w 0x78c67d85550ae6 0x247c233859b19fe 0x74c49389290eda 0x30b603688da8e13) (w 0x16b451f8c3f11b5 0xddc35a87048b5b 0x14f44878c6919ff 0x1e7c5598a110836))) (q (q (w 0x22e40858bdf0ee2 0x2fea634c1e30432 0x1dc44fd8a110f6e 0x22e40c48cc89a17) (w 0x1a4c4908d0b17be 0x248c0f18c691226 0x5840378b0f0c1e 0x245c2d785b310ea)) (q (w 0x15542b985210b0e 0x119c384891919f6 0x249c494876d123e 0x1714427458783a6) (w 0x19f433d8a2e8e13 0x62c0c488da8cf7 0x119c2c28cfa8317 0x11aa2c3c587123e)))) (q (q (q (w 0x22dc397467d8faa 0x16ca427c6ef0edb 0x1bbc39748b782c2 0x17140b58cf698d3) (w 0x5942e285a09993 0x1b3c3688c9299ef 0xbc462188749927 0x78c112821f1226)) (q (w 0x310e1b286f685e3 0x154a178c22305e1 0x32143804cfb8066 0x34362cf87f31422) (w 0x310e3978c430e69 0x1112686c49f1a19 0x195c3534445923e 0x1cd43758415088a))) (q (q (w 0x225c2dc8683192a 0x80c5664c958b82 0x111420589131a1f 0x225c32b82e7057a) (w 0x17d41ee86a70d5a 0x3446341872f0e62 0x1942274cb7f09d1 0xc9c48742838506)) (q (w 0x119a5bfc4291222 0x1cd4689c5f30bea 0x225c48984111a2b 0x345e48f81eb03ee) (w 0x5946118d15112d 0x127c2cf4c23923e 0x1ab415e87349a2b 0x2f1e2948bc69a33))))))) (q (q (q (q (q (q (w 0x111268dcc7d0c09 0x2f1c6214d1d861e 0x348610488749a3f 0x15442a580e50a0d) (w 0x1a02692c4731a47 0x195431f48139026 0x206a694c4731a4f 0x206e380871f0c96)) (q (w 0x1a9a695c4db0b41 0xc5c3574d2d8926 0x1c1c1a786de9a5f 0x34ce27786c29a63) (w 0x34ca69ac2690c8d 0x34c43804d338dd2 0x34de37586c49a63 0x34e622d86551985))) (q (q (w 0x14e429f80d309d5 0x7ac1018a8c9a77 0x1c041418704951b 0x34f63be880f0507) (w 0x174e3e087f90ba5 0x30269fc4090019 0x195c68e4d41897e 0x32046528b589a3b)) (q (w 0x1c1432586af1a5e 0x1c9c3534c818e02 0x1c8c53e8604994b 0x2e7c1c186469a87) (w 0x98a6a2c4730caa 0x124c3204d478f0e 0xf5439a4d498c92 0x317662e86049a97)))) (q (q (q (w 0x1bea687c3e31a1d 0xf5c39a4d4d86ca 0x353e18e837687af 0x3546094811f11b5) (w 0x14126a9c0f701d9 0x10e26aac5b501d2 0x10a448988b903d2 0x8943074d578836)) (q (w 0x1b1c0b08aaa9ab3 0x42c29f4d5b8b66 0x357e58282709abb 0x349229dc53b0d4d) (w 0x136c35c4d2588ba 0x20fc508881a9ac3 0x33b656a8cec9037 0x119a6b1c6831885))) (q (q (w 0x339a6b2c5e50bc2 0x1e2c1514d678b9e 0xe46af478b8ef2 0x194c31f86410852) (w 0x29f653e87249abf 0x1cba6b4c03904e1 0x10945bf4d6b8d06 0x19046b4863e96ff)) (q (w 0x35b62aa87149ad3 0x35a26b7c12d11b5 0x1904630871706fe 0x35ce32e84669ae3) (w 0x15d62bf857508cd 0x119a6bac6590c7d 0x2ee26bbc5910b12 0x35e63298c670a5e))))) (q (q (q (q (w 0x2ee622e865d1771 0x1c5a6aacd550b5d 0xf9421b4d7b8772 0x16ca6bfc9131afb) (w 0xf9421c4d818302 0x36163298d709b07 0x361e37883a30e25 0x1bc46c4c4010e65)) (q (w 0x1e163c282629b17 0x1be26c6c28f0d5d 0x105439a46f986ca 0x3646022815c9b1f) (w 0x1822690cd211225 0x11842c34d938b72 0x12ec6274d9588ba 0x2b6e6928ada9b2f))) (q (q (w 0x366620984150889 0x1112611cc231171 0x32643024d9b8746 0x36766308d689933) (w 0x1ac26cfc4ff0d99 0xf946734da1861e 0x1ccc6cc88969b47 0x1cca6d2c5b90b82)) (q (w 0x1a1c2224da7858a 0x36ae08481ca9b53 0x36b626084bd0b5d 0x15d26d7c5e318d5) (w 0x14ea6d8c4f91b5a 0x36c46d7453b907a 0x16fc29d4daf8aea 0x1fbc1d98d208a77)))) (q (q (q (w 0x1e405f47ef888a 0x36c634287309a43 0x36ce233868318d5 0x28ca575caeb0d85) (w 0xfbc6644db5893e 0x14e46da859e9993 0x24826dbc7e31522 0x248c3498b0f0ca6)) (q (w 0x36ee2f28c209b73 0x16dc0b081dd1971 0x1dd43f1853909b6 0x20c30288070ffa) (w 0x119c6dd8d549b7b 0x21d448985891502 0x12446de8c7d1892 0x247c26484cd08d2))) (q (q (w 0x18fa6ddc9170aaa 0x1a1c3f74dbf88ee 0x1c4c3538cc30516 0x200429d86050d9e) (w 0x138429c8ab30fc6 0x12f46dd453b9256 0x14ec48c86a71986 0x249c2aa864108d2)) (q (w 0x185c31f8dbf122e 0x2c3c49186931242 0x312a29dc91b1b72 0x2c3a3f7c4c90922) (w 0x247c2ba8db9159e 0x1a0c6bb4acf8a76 0x2c3c63e86a710ea 0x247c6db87fd0c0a)))))) (q (q (q (q (q (w 0x245c2708db90aaa 0x14ec493891b159e 0x36ee2518a34959f 0x37060418b831971) (w 0x18144038775099e 0x58463e84fb0a86 0x128c55088750b5e 0x247c2ba85830bc6)) (q (w 0x128c6aa4dc38aaa 0x162456084671b8b 0x357445c4dc78b22 0x248431f8d5f08d2) (w 0x185c6dc8b0f0d26 0x1ff43f189171246 0x21d42aa8c7d0c0a 0x2b3c48c8dc31b8e))) (q (q (w 0x14ee29d891b123e 0x303c3ea845508d5 0x8c02f80d10e92 0x14f429c859f0b42) (w 0x5840c58cb880bf 0x20c29c84db0b6e 0x13242668c3f08d2 0x11566b788b881a3)) (q (w 0x1e42567c277145d 0x15423c8c2fd0eee 0x27e250bc479142e 0x24c46d4cb99986) (w 0x157c68d4d6f8132 0x370e18786ac9a37 0x9c26e3c4a70991 0xb046cd437f86fe)))) (q (q (q (w 0x1a9c35787171b3a 0x366e6308b0f1b72 0x35542d784f51add 0x213c2334d9d899a) (w 0x37262308dc4909f 0x19643298ac1109e 0x366a6e5c6171ae2 0x119a29dc53b0c2e)) (q (w 0x242a634cac118d2 0x30b4267453b8a76 0x30b623b8a35142e 0x335a6cdc1cf1171) (w 0x35942da4cd795f6 0xbc0e784549b9b 0x8c2354455820a 0x15426e7c53d0a72))) (q (q (w 0x327c23b8c2d01ca 0x24440ba81d0985b 0x1fac64b84190eea 0x26c29c89131172) (w 0x133423480831892 0x77c6cd4dd18992 0x17a6cdc083020a 0x206c400405f89c2)) (q (w 0x374e302881b8ffe 0x13226eaca3513f1 0x35946104dd788de 0x21444898d9d1502) (w 0x11bc6de8c6d1892 0x247c26484cd08d2 0x354443a4c21922e 0x36762aa856f0aa2))))) (q (q (q (q (w 0x34322d6c0e90b59 0x12ec09584db1926 0x12a41388461097a 0x125c0368031146e) (w 0x30b451a84cf0aaa 0x249c29d8929123e 0x36fc23b8649051a 0x3012095c9190c2e)) (q (w 0x236c13884ed025e 0x128c253803108ce 0x30b451a84cf092e 0x36f61468477123e) (w 0x11dc6df86490256 0x12ac3be412b8c2e 0x1f4438084a90da6 0x133c235864b00da))) (q (q (w 0x11a424180230c7e 0x1fcc55985390a7a 0x20b4316849f0b3e 0x31ba6ecc4e11b6e) (w 0x1ff43028dd91ba2 0x138448a891d1b6e 0x245c6108dd19232 0x9c2610c9270c2e)) (q (w 0xa340188c49189a 0x3136324863f099e 0x21d40b080fb01d9 0x244c45c8bfb039a) (w 0x10a43df87751422 0x13d41c183810836 0x236c13888071002 0x20c018860508ce)))) (q (q (q (w 0x133c626828d0caa 0xe0648f86490c7e 0x1c8c33a8c991881 0x1c04417883f0e3e) (w 0x330c368864b1036 0x14c59e43839256 0x10dc13e8323056a 0xf8c68783cd0346)) (q (w 0x73464b81151226 0x1dd43b587510396 0x7ac30288070f7e 0x62444b89111172) (w 0x16cc0b08181031e 0x32c27a83831582 0x11ec23788db08ce 0x128c2538b0f0702))) (q (q (w 0x245448e891f1842 0x185c48b8dd111b2 0x1b443914381924e 0x4ac58983808707) (w 0x4ae29d89291236 0x242a1c0ca1f0c09 0x102c222412b8256 0x11742fc453b881e)) (q (w 0xbd417c874a8ed7 0x287e08b81ce85eb 0x1aea610c4e11b6d 0x374626d8c4d8ce2) (w 0x244a1a1c3430655 0x314620d842918a2 0x30ba6ecc03104e1 0x209c36e4c2f8842))))))))) (q (q (q (q (q (q (q (q (w 0x20c2674ddb8f96 0x14fc52881ce9bbb 0x378625d8b9a9bbf 0x2d6452f8be30e0d) (w 0x244c18e8333121e 0x225c2f38d8097c7 0x26c27f88b903d6 0x39c2d94de39ade)) (q (w 0x376a6f3c6c71bcb 0x1b0a6f4c3530a2e 0x37a438f4deb8dca 0x12f43534de98e4a) (w 0x37be3298a351bdb 0x37c648f85751216 0x11a41c38b870c8d 0x434372853f0e26))) (q (q (w 0x2e1e48b88750b2a 0x37ce2ca84611985 0x243c389837d0d8d 0x16545c386e50a42) (w 0x1ff43f188070f46 0x20c50f890e970f 0x1c942668c2f1882 0x119c3538675097a)) (q (w 0x1dd441f8b870b12 0x247c30288070ffe 0x194c48d8df1122e 0x32325c3cb0f0256) (w 0x119c3538913097a 0x37cc42885891a5e 0x247c69c8b8718da 0x194c48d892b1be2)))) (q (q (q (w 0x330a5c3c90b161e 0x36a2646c4670cba 0x1abc66186e7051e 0x194c63387170d4e) (w 0x2e1c6d4c92314c2 0x36a25c3cb0f0256 0x4ac5c389290aaa 0x244a5c3cb0f1252)) (q (w 0xb9c1ee843d159a 0x1a0c63e86ad0e62 0x247c2c1857510ea 0x1864575443d8aaa) (w 0x116c2308d111962 0x283650688069a23 0x110463e8d1b1226 0x1c4c1738875070e))) (q (q (w 0x110632e8b0d0b22 0x194c68dcd8d0e25 0x1a141ab8619088a 0x2f1c39986c70d86) (w 0x344423385290a42 0x1b8c21e8555123e 0x1b8c21e89170882 0x1b8c6dc8710887b)) (q (w 0x246c4948b87087a 0x133a21ecb0f0256 0x110623b8a351976 0x21443ff81f50c09) (w 0x2e0c6b78ad51172 0x301426d84fd0b3e 0x12942518d511232 0x11dc51a84cf093e))))) (q (q (q (q (w 0x16644918a610aaa 0x4ac48d845b08c2 0x30125c3c43d0dfa 0x1b422084f908aa) (w 0x11dc51a84cf0106 0x181440387751216 0x2e1c50d887518fa 0x1554095891b123e)) (q (w 0x116c230859288ab 0x1cfc13b8784970f 0x14408c8a5f0876 0x108452e890f16b2) (w 0x244c18e88d9122a 0x1e162cd8cc480a3 0x5840738dc1198d 0x1e1448c8af10b66))) (q (q (w 0x14a429086c30d8e 0x34e42c947858a56 0x2c3c09587851977 0x10f437e8455170e) (w 0x246c30288070eea 0x35ba3c2c90b0aaa 0x18e42678cbd1bca 0x14a429086c70d86)) (q (w 0x31b44288cbb0a56 0x32ee5c3891b1986 0x31244898d2f18dd 0x31be2488497099e) (w 0x164c29585211081 0x246c3c28cbb18de 0x10f437e8b0f0256 0x10645f1445588aa)))) (q (q (q (w 0x2a0464b8a088f0b 0x10a451588b89083 0x21044898b5907ca 0x3104629890e9457) (w 0x16cc6ad8161185e 0x21045158d7e97c7 0x1b1c18e8be31232 0x2d6450188b89083)) (q (w 0xccc20c8425121e 0x1b1c18e88411222 0x1c9433583ca8667 0x30b4485484187ca) (w 0x20e625e88389457 0x73a5f1c3570671 0x21044898a81192e 0x1b1c18e87851222))) (q (q (w 0x1e8c3ba881b0d9e 0x1ffc41f88070ea2 0x133c04188011422 0x30b61f287228f0b) (w 0x181449587851245 0xccc31c868a8f0b 0x247c40d86cf0d86 0x1e8c3ba87bf1256)) (q (w 0x1e1430288070ea2 0x13cc5d080d08667 0xccc26d8db71232 0x201c3fe87750fc6) (w 0x315a199c91f0c0a 0x20c46b28181058e 0x225c25e80f7197a 0x22e418b81eb0d5a)))))) (q (q (q (q (q (w 0x31246b7809b1226 0x1e1648f84cf0992 0x18e462087b10d4d 0x1b3c29f86c3022e) (w 0x1ffc40d87e3107e 0x31ca3d8c4690ffa 0x19d43f286c3107e 0x34bc64c853f0c72)) (q (w 0x30be2348a81192e 0x31b4428874d1901 0x315e6f68cc28e9b 0x1d3436786c30c72) (w 0x31240fb84cd1882 0x24ac3d88c2f1226 0x31444878c6d10a2 0xe1c1ee84488e9b))) (q (q (w 0x192c33a87070e4a 0x2a0469783171932 0x192c5bd84348f63 0x2d640fb87071882) (w 0x200441687b11226 0x2acc3f187bf107e 0x136c29c87eb0fca 0x21d43c284690e9a)) (q (w 0x31b46288c7d10a2 0x2c4c48b833303c6 0x2e8a199c92b0dfa 0xccc625874d9072) (w 0x377a199c6fd123e 0x242a3c2ca81192e 0x28ac19987b19a72 0x168c3f881d08667)))) (q (q (q (w 0x1154199483982ea 0x10f4587812b1236 0x37043418c228667 0x13f423389191706) (w 0x366c2a984ef09f2 0x367430288070eea 0x247c26784c900da 0x1864699846688ab)) (q (w 0x28ae23b8ba30d06 0x115637e891f08aa 0x2c4c3418bf11a21 0x39c6e04b598dfa) (w 0x2b042d986c702c2 0x1ba42678cbd09e6 0x1cca5f8c91f08ce 0xf7444b8c238be6))) (q (q (w 0xb9c48884391a1e 0x18b423d86af00a2 0x1b0c36386190c72 0x14e429f84db01a6) (w 0x119c3748bf108d2 0x247c3c2891316b2 0x1e8c3ba87bf122e 0x28443fe87e3100e)) (q (w 0x115458986051002 0x47c2a940518dfa 0x28ac2678d6f09fa 0x1a0c68b40d3923e) (w 0x378c04d8cbd1172 0x1bac68e4455899e 0x344435386ad1746 0x28ae589891f0d06))))) (q (q (q (q (w 0x111444b83571845 0x1abc3428315151a 0x1b1c36186390d4e 0x2b5468a4a8d8dd2) (w 0x35bc48c87e5099a 0x136c27b84f30a72 0x1b0c546861889ef 0x28ac23386e909ee)) (q (w 0x245c589845508d2 0x31b443a885101a6 0x1bf448f805118fa 0x2e7c27c8cbc80a3) (w 0x181440387751b36 0x133c264806d1b3a 0x34e028845b08da 0x236c37583310d8d))) (q (q (w 0x1a145828031088a 0x115632a86a70c8e 0x133c264806d14c2 0x1a4c33e44f79246) (w 0x108448881711712 0x8c45c8117121e 0x14e429e8b831b82 0x32f427b84db09fe)) (q (w 0x245426780831246 0x1f8c240845b11b2 0x181440387750ffa 0x245c37e8b1300a2) (w 0x11bc485402381a6 0x242a011c0510046 0x21d442880471632 0x8c63e8c6f18da)))) (q (q (q (w 0x2c3c21e833300a2 0x2eda011c12b1236 0xff463d40518976 0x2a4402f40d387ba) (w 0x17e30287fd0fc6 0x1922095c7cb104d 0x11dc199cdbf1b7a 0x20c6088cc287fb)) (q (w 0x298221ec53715de 0x8c2df891907fa 0x245c491892b1236 0x35dc2c48dc487fb) (w 0x11a421e810b10ea 0x247c329863f1ae2 0x10f629b8617038e 0x13de38084891a79))) (q (q (w 0x13d42d94851905a 0x119c0e688db02c2 0x192432a80830062 0x28ae48f863f099e) (w 0x14e446d84db1b01 0x128c515846908f6 0x225c2dc80d1094e 0x27ec2df89190b9e)) (q (w 0x18b436888510fc6 0x8c2e385cb0d32 0x24a448e89151236 0x16fc48c85b9087a) (w 0x185c1fe891b0046 0x29844938b0f1256 0x361453040d19246 0x14dc06885551626))))))) (q (q (q (q (q (q (w 0x2c3c491861707fa 0x2dfc35c40d19236 0x24a43688851103e 0x245448e862d1abe) (w 0x136c58786990c2e 0x24642dc817d0b66 0x225c49380d11172 0x16fc2e385cb0b9e)) (q (w 0x180448d892b0046 0x246c01189071242 0xff61378c6481a3 0x191a21ec4ff1b01) (w 0x191a483c26f08f6 0x119c23d86551486 0x129c25184f311b6 0x2a3648f85b50b66))) (q (q (w 0x2144367871d1ab5 0x191c3d586531252 0x3704018876f13f6 0x245448e84cf0b5a) (w 0x24440b086990c5a 0x61446d847b030e 0x171c2e58b0f151a 0x173c44b80d1087a)) (q (w 0x246c49585bf1232 0x180448580230b72 0x327a068c0231236 0x2d6623b855101ca) (w 0x366451a8cef0881 0x185c324863f051a 0x246c48c85c1112e 0x11dc01185b901a2)))) (q (q (q (w 0xa243234b7f922e 0x3a40708c049707 0x2dfe5bf890a9713 0x2fc601186011235) (w 0x304631f8497146d 0x308e56487891b9d 0x30be1ee841118fd 0x9c2620c7e91041)) (q (w 0xa2416084451b0e 0x190423d86af0d4e 0x358a624c6530c7e 0x195c5bd4c5188c2) (w 0x1b3c3998da5185e 0x1fac3f187bf10a2 0x314465e84690a72 0x225c2dc8915123a))) (q (q (w 0x312449486990b82 0x16f42dd862d161e 0x246427086170046 0x246c0688b7f124e) (w 0x1bcc342844496ff 0x36646d284670e6a 0x16e448f86570caa 0x2982636c5c1112e)) (q (w 0x1c5a5bfc92316fe 0x2dfa637c65b0776 0x2dfe011891b0c02 0x2dfc23b86170665) (w 0x31ce2378d748667 0x1c4c23d8b0506fd 0x194c377863f0c82 0xdfe639884f08ce))))) (q (q (q (q (w 0xf3263dc3e3079d 0x17343d588510d6a 0x225c3b789fb07c6 0x6040e689131222) (w 0x236c45c841b0842 0x20c01881dd04e2 0x18b448d8915123a 0x249c199891709ba)) (q (w 0x24a42d9816115e2 0x136c2d784a306fe 0x1a6448f80230b72 0xa345bf80d1161e) (w 0x133c30b863f0c92 0xe1c35a8aa483bb 0x10b41f18385079a 0x1ea43f187851226))) (q (q (w 0x10b23c2c91113f6 0xe1c39983850a76 0x20b442887070d9e 0x2474325861b0f0a) (w 0x245c26e862d122a 0x24a40b089270666 0x247c30b84a306fe 0x62c2d78b0f0d32)) (q (w 0x173407380e1031e 0x11ec46d8181112e 0x136c2d98af103ba 0x246c5bf80d10b72) (w 0x1ad427b418b8046 0x1eec3d48a11079a 0x244c1f18d570f6e 0x1abc6b482e70836)))) (q (q (q (w 0x18b448a891d0316 0x128c1bf892909ba 0x2c3c34c891f0c2e 0x225c0c789110b9a) (w 0x11ec57888db0302 0x16cc0b085af03ba 0x34401185b909b6 0x2dfc1998917124e)) (q (w 0x2c14320418b9236 0x185c587818b0cae 0x120c2598c228317 0x119c559850b0a72) (w 0x2c3c51586550ee2 0xc413884291172 0x247c324863f051a 0x8c2dc8915123a))) (q (q (w 0x185c19989170c5a 0x128c25384cf0316 0x9c20eecb7f0992 0x31341e5437f8512) (w 0xf740698911064e 0x4141c240d3921e 0x111444b835717fa 0x1abc30d86571b32)) (q (w 0x10e421b82e7070e 0x106c45c89111226 0xf7406984290842 0x1b3c64987330d0a) (w 0x3144233850b10a2 0x1a342598c491252 0x1dd43a8881d161e 0x1fac3f287e30f7e)))))) (q (q (q (q (q (w 0x774234846f0a72 0x16e448a891d123e 0x245c31680d10046 0x249c49186170666) (w 0x372c58940d38316 0x247c19980d30aaa 0x242c5bf80d11236 0x196c1d5871281a7)) (q (w 0x2c3c64a84408317 0x246406880d30046 0x2aac36341dd9236 0x1f8c29c84db0b3a) (w 0x30bc48887b70f52 0x1ba43998bd907ba 0x11a423782e708ce 0x16e448f8cbd0d5e))) (q (q (w 0x325463685c1112e 0x34448c80d3161e 0x77448b891b0046 0x7765f8892314c2) (w 0x128c55085ad0b5d 0x11ec1378ae48667 0x236c19c844509ef 0x1b1c1ea80e706ae)) (q (w 0x2a321eacaf10b66 0x1a141ea84ff0b5a 0x11521eac72f0e66 0x133c31f84a70d7a) (w 0x119c23786550992 0xf54374891f0666 0x8c2dc8b0f07ab 0x242c06981dd01a2)))) (q (q (q (w 0x34e23884ce81a3 0x246c011860301a1 0x346270853c8047 0x14e20eec17903c1) (w 0x124465e445589c2 0x161c2d6c5dd0a77 0x88c3088cdd0c1e 0x1b4455246038046)) (q (w 0x11b427e854a8c37 0x11dc67289f88f0b 0x15544948597073a 0x12442c384bd10ea) (w 0x8c6ca84cd099e 0x236e6dc86a690a3 0x161c25e8851161e 0x8c26684cf0922))) (q (q (w 0x42c2708c1a90a3 0x339462f89209237 0xe744918b0f0d26 0x245c2bd8ba71252) (w 0x155448f80231236 0x247622d853a9237 0x20c48d892703a6 0x21d4011891910a2)) (q (w 0x42c2348aee9237 0x15ec25189170992 0x22e42aa891f1762 0x128c58685869457) (w 0x10ec2da892505ce 0x24443df818705e2 0x186c38283e5106e 0x28ac494839d0da2))))) (q (q (q (q (w 0x8440f186090aaa 0x87c43a82251226 0x330c58742f18c1e 0x249c0e9845b092e) (w 0x214404182f1124b 0x87c48988b91236 0x183c0f182250422 0xbc649580230c12)) (q (w 0x1842428c4090375 0xbc42f785870b5a 0x2b5c2a045ad8046 0x124c65c491b8b3e) (w 0x161c2678a2b88de 0x141c2a64a8d8046 0x11b45748007005e 0x167c6da85408a9b))) (q (q (w 0x1dbc3b88ad51566 0x245c08584e1039e 0x8c6ca86b30a9a 0x153604188b91232) (w 0x2b962368a1715d1 0x2fb421b83f10659 0xc4878bcb0f2e 0x244427181730842)) (q (w 0x4c5f0859f0b46 0x24542648ae9093e 0x1edc3b78ad511b2 0x21d408581cf13f6) (w 0x2b9448b8a2b1172 0x21d454680830a9a 0x894108821f1226 0x24642d681e30c0e)))) (q (q (q (w 0x16e42f785dd0b0e 0x180c495802305e2 0x116c30b8a3685e3 0x15ec23b8c8889c7) (w 0x1f922a6c91f0046 0x245c270845519da 0x20ac26084690a9a 0x183c2aa85fb08b6)) (q (w 0x17140118d950c22 0xbc444b892b1232 0x27e423b84e28a9b 0x75460244e3923e) (w 0x192426d80b91812 0x1d3430b8d0d0d5a 0x75626784c9097a 0x138c0ea84771215))) (q (q (w 0x15e45d389290da2 0x1acc48f80230af6 0x225c49589190b8a 0x7562aa854d05e2) (w 0xb9c33a86ad161d 0x20f457d84390e4a 0x32ac6db89130f6e 0x15540ea891709c2)) (q (w 0x24ac48c85c50046 0x15340f182f1112e 0x17ec25d8dd483ab 0x36540ea860905e2) (w 0x36e45d144e38046 0x116c51a84e30d4e 0xbc42fd84bb18aa 0x247c6ca81d50c12)))))))) (q (q (q (q (q (q (q (w 0xb9c54744e38046 0x2c3c6bc86ad1252 0x312c2708cab1226 0x315425d84e3122e) (w 0x75430485fb08b6 0x24642e2854d03c6 0x225c48f80231b2a 0x75649586b305e2)) (q (w 0x2e9c2518a351215 0x330a271c91f0046 0x37122a6c587092e 0x138c587854d0bb2) (w 0x75435980231b2a 0x13242d3854a89c7 0x8c2ec858708da 0x16b666b89128a9b))) (q (q (w 0x17642c387b1161d 0x8c0ea84e30c12 0x17ec29d860883ab 0x74c22d82f11b2a) (w 0x138e01181d5124e 0x180e01181d51249 0x180c304854d09c5 0x247c646454d8046)) (q (w 0x42c577460788b6 0x86443a88b90aca 0x16b448b81e30456 0x20c357867505ce) (w 0x133423484931a5a 0x16b60f1892b0992 0x169c69c861918f1 0x2c3c30389290b5a)))) (q (q (q (w 0x138c0e982f10a9a 0x16e430881d5124e 0x247c6ca86030c12 0x17646aa41d58046) (w 0x13e4236854a85e3 0x2ec434188da89c7 0x153601181d5123e 0x247c2c38a9f18a1)) (q (w 0x24742a6802303aa 0x1c9c38845ad961e 0x2982301c65d0d4e 0x17b44918cbd08de) (w 0x247c2d68609153e 0x2baa2d6c02303aa 0x11bc69686190e4e 0x24743048cbd08da))) (q (q (w 0x16b40e9845b161e 0x74e01181d51b2a 0x30242d6c64314c1 0x2e424b89230c2e) (w 0x161c5868491099e 0x183c3048b0f0666 0x8c0ea81d30bb6 0xc6414485ac8c0f)) (q (w 0x133c05c86070432 0x1a1424b8491161a 0x15341998c430b0e 0x183c3048617161e) (w 0x7540e985db1246 0x248210cc0231b2a 0x248c587869307aa 0x7540e985db0432))))) (q (q (q (q (w 0x1bc438a40238046 0x183c2c58a9e83a7 0x4245f641d58c22 0xcce37587328433) (w 0xf5623384c10d4d 0x1a0c353870b0e5d 0x125c14986648a9b 0x16b625f807e8b0f)) (q (w 0x8f2303c16b0b41 0x1542385c03501ca 0x135c49b479788f2 0x12dc28c834c8f63) (w 0x68c0d0827d056a 0x225e0bc88de869b 0x30da45cc57d0aa1 0x1b1c4a148d98b9e))) (q (q (w 0x242e1ce894491b7 0x2b0c2b7812510ed 0x251a488c5ff128a 0xfbc392491387ee) (w 0x225e0bd88969233 0x236a48fca291b05 0x133246dc6cf0da2 0x5c43a449218142)) (q (w 0xd3c391492382da 0x24961f88437069f 0x24a617482eb0e85 0x24ae1f28b551b05) (w 0x17ae2f785eb08cd 0x17046874a2b8c12 0xf7c1cb843694c3 0xba41758246872f)))) (q (q (q (w 0x3c00688de85d3 0x244c44c42eb9276 0x191a489c5ef0bda 0x1a4c487893d05b2) (w 0x125c49f8b0d0d2a 0xb6c1bf4a8d8922 0x2a344a0437f8062 0x379a546c93f0d1a)) (q (w 0x32f4294852b0a42 0xb8c3244ae588c2 0x24f434a890f099e 0x2bbe30b893f0d26) (w 0x12f457dc2dd0d59 0x237c5778ae508ce 0x1324267806d014a 0x1a544878a8d1276))) (q (q (w 0x2b9649f868d1282 0x2bbe36885bf1ba5 0x1322589c00905d5 0x14843614b7f8976) (w 0x2fdc49b4bcb8a56 0x8c40aa4bd990ee 0x308e05084d097e3 0x1cca617c5210a05)) (q (w 0x1b1c2118cc317c6 0x32da61bc6390c2e 0x250c0ba845509c2 0x108c5e588bb125a) (w 0x2b9423485550856 0x127c0058ae5186e 0x119c290852b0a52 0x1a344a0893b151a)))))) (q (q (q (q (q (w 0x24cc49f8693127a 0x24fc349893d08ee 0x248425384a5126a 0x183c49b4c3795ca) (w 0x312634a893e9887 0x30de61b8c4d921e 0x251443b8cd1125d 0x317e21588ba98ab)) (q (w 0x2fdc4998d5d10ed 0x11a42aa893b174e 0x2ecc21c4c6d95ca 0xbc42334bb38e4a) (w 0x31b455a8bde85e3 0x78c0b081891176 0x148443b860f0b66 0x24ec2338bf70a52))) (q (q (w 0x237c23b8933151a 0x2b94349893d08f6 0x16ba63ec93f186e 0x128c2ec82f109fe) (w 0x2a3449d8c7d08c2 0x24f423d88df08ee 0x30dc572893f0d26 0x31f6335872085e3)) (q (w 0x250a5cac5291729 0x1814364881b0da2 0x251c66185cf0c72 0x18f435282e49037) (w 0x1341ae815498ff 0xc1c18482eb0462 0xa9c63f86af0606 0x206c5e387330d0a)))) (q (q (q (w 0x7ac43b8d77128a 0x2af445d88991032 0x5840c4818101ce 0x243c23485550b66) (w 0x24cc34689410d2a 0x24f423d88df08ee 0x24dc61b893f0d26 0x14b457284c705e2)) (q (w 0x128c23385210a56 0x14845b6893b151a 0x2a3449d84a308ce 0x1a4c49e847b11be) (w 0x8c661b8ae5127e 0x20662da80e90b5d 0x24f423d88df0462 0x30dc572893f0d26))) (q (q (w 0x2b0467085928463 0x24ec17882310a52 0x11dc3468941151a 0x2b9449f8693127a) (w 0x27ec4898b4a8463 0x5940f381cd125e 0x20c42982e7060e 0x133450586ad1132)) (q (w 0x22ec65085930bde 0x119c26084bb173a 0x243c546893b0a52 0x11dc34689410d2a) (w 0x2b9449f8693127a 0x1b22178c231126a 0x250c26d86cf0662 0x284422a85390e02))))) (q (q (q (q (w 0x1b263db87bb0fc6 0xf741fb8735128d 0xbfc17586c90872 0x192c32b863905ce) (w 0x1b2623486a70d5a 0x20c1fb85c519bd 0x12f434184cd128e 0x22640b286c90cea)) (q (w 0x8ac10f88bb125e 0x165c307821503c6 0x2a342aa8461170e 0x1a344a08695121e) (w 0x11ec46f84771266 0x2b9449f8693127a 0xbc41188935186e 0x20b466946c9928a))) (q (q (w 0x1fac3f188770f7e 0x250449d8c6d17ee 0x24f423b89330d1a 0x2e7445d8ae50d26) (w 0x243c1188c370952 0x1cca40dc93f0d2a 0x1a1417589138826 0x16fc2e089471132)) (q (w 0x11545e58942957b 0x2af430287fd0fc6 0x2af635786570c72 0x11a42aa843905ce) (w 0x24cc23d868d1282 0x24fc349893d08ee 0xbc4118893515ca 0xf344964b4b8a56)))) (q (q (q (w 0x1674363831d066e 0x115429c86051286 0x1ef43d487e31006 0x2d2c5a3459d8f6e) (w 0x206c49b859d0872 0x1a344a084690aaa 0x11ec46f84771266 0x2b9449f8693127a)) (q (w 0x14ac1188935186e 0x24ec54684670a42 0x11a42aa8abc8b3b 0x24cc23d868d1282) (w 0x24fc349893d08ee 0xbc4118893515ca 0x1ccc4184abd8a56 0x14ac1788abd05fe))) (q (q (w 0x250449d8a8d08ce 0x24fc34a890f0d1a 0x2bbc1988942957b 0xe1c4a382eb06d2) (w 0x339439c865705fe 0xf7455e86a70d5a 0x155440d859d126e 0x8c449a847b11be)) (q (w 0x119c295852d05e2 0x1074497893b151a 0x1a344a08693127a 0x30dc49f8695121e) (w 0x7dc5ec459d95ca 0x1074497859d03de 0x1b242548b9d1176 0x1a544878c371276))))))) (q (q (q (q (q (w 0x16764a28231127e 0x24dc1ae820b1579 0x1a0c3788bb10e26 0xc0c1758ca11276) (w 0x24bc17f8ae508f6 0x1abc1848853060e 0x1674349893d0ca6 0x1a344a08695121e)) (q (w 0x5fc0e146c9927e 0xfdc07c892d1132 0x339c2ca8da307ba 0x11dc54685ff0b7e) (w 0x8c449a8c3711be 0x11ec18182eb05e2 0x11844a382ff15ca 0x2e7445d81f3098a))) (q (q (w 0x32843648cc3097a 0xc1c497830910a6 0x1a4c49e86530d5e 0x250434a890f0b3a) (w 0x2bb207cc93f0d1a 0x133443b80830216 0x7cc07c89370b1e 0x330c25e8b9d1176)) (q (w 0xc2449788530d92 0x194c65086af060e 0x24f423b89330b3a 0x1a34349890f1282) (w 0x11a42aa893f0d2a 0x99432040f995ca 0xbae1f2861a8463 0x29c26742f1873a)))) (q (q (q (w 0x1b262dc86048b3b 0x167a40dc52119b1 0x14e2546c6051526 0x34c229cc5a515ae) (w 0x24ec589412b8256 0x2af666e8bf69527 0x2b9620684091525 0x36e0e080db0389)) (q (w 0x32414c849b1805 0xaf4160873495df 0x9ce14682729627 0x2d2e46f8a5d1b3d) (w 0x1fa5e3c2bd0d59 0xb0e0de81bf0586 0x2f661d783b51525 0x119a601c1650399))) (q (q (w 0x31b65508c3788de 0x132a63fc2011125 0x16ca640c4790132 0x1c2c2a84c899582) (w 0x9745a84c938a96 0x2d4631f86490c96 0x10e264ac2ff0d59 0x2aa421d4b5596aa)) (q (w 0x325e07182409553 0x1b34361835b0671 0x32ae27c86cc9933 0x13e4361835b0d99) (w 0x32dc19c86cc996f 0x2ed45d74cb789f2 0x2aa61c78aa8975f 0x18fc324828d04e1))))) (q (q (q (q (w 0x32ee25e84cc9973 0x33161f181ff0871 0x2eba663c0a31635 0x191a5d7c54f173e) (w 0x11dc3244cd1892e 0x335e239846699a7 0x17e266cc4771971 0x337e39987310982)) (q (w 0x274a673c3270d71 0xc9c1ba4b0b9616 0x189c6df89c299db 0x187459e4cef8c4a) (w 0x11dc3234d0d88a2 0x18a435389ca9a23 0x1be268acbaf0c4e 0xcc32446f98e56))) (q (q (w 0x148c2da40318062 0x4da643cc870a0a 0x1c8268bc0050016 0x148c2824b35966a) (w 0x119c0698a829a3b 0x119c2798c889a5b 0x330c24984ce9a63 0x354632986409a7b)) (q (w 0x355618f83e90795 0x33426abc8fb17ed 0x11bc54f4cd188de 0x357e249847e9abb) (w 0x18426b1c49108fd 0x3bc0d04d6f97ee 0x197435340ef82ce 0x35c608b853c82cf)))) (q (q (q (w 0x215a6bac07b0191 0x35fe4b488bf03ea 0x256c46881631159 0x36160848afe9b03) (w 0x78c0648a5b1afd 0x2fb608b8bec9b2b 0x273c00680090fa5 0x3400488e29b33)) (q (w 0x141a6cdc00f12aa 0x1ed26cec5a90a46 0x3c4658009001a 0x2cd43814da59196) (w 0x3400788e6966b 0x1c126d4c96d0012 0x11ec01d43818702 0x36de29185029b6b))) (q (q (w 0x55a5becb7d0ded 0x369c3974db98086 0x36f63428c949b4f 0x226a37acb7d0de9) (w 0x18425bec9510b82 0x13c42334dc1974e 0x371638686b089e3 0x3426e5c6e30e61)) (q (w 0x130434447e78fce 0x375602280c69ba7 0x17ea47fc6cf11fd 0x378e307845b08ba) (w 0x374e3988dd30e65 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,1425454),(24,127008760782983),(40,1026942225236975816),(47,156547503123621811077211596800598703620128),(104,12618090910408166268950),(105,13490045063),(109,8117414157133615882380),(119,703177750965524787600633831443),(124,14564114486),(149,511805285337479959051515661745160391819330),(179,136905372827849),(197,1121530463137489065),(203,981886983952629915),(204,7822338331537795268742),(219,121508719665298),(233,1139547609419415733),(234,1139547610225057952),(236,9187573055923462873301),(238,5903674262249538740366),(268,16926990841650492131713038),(280,1044962122311000233),(286,91819019944070),(287,94018043199622),(288,98416089710726),(289,124804368777350),(291,14905419600110310195234),(292,92918531571846),(293,95117554827398),(294,99515601338502),(301,194620672491619),(305,10847144907794660253702),(312,819750800968704134),(313,1049465169229701254),(321,931039717331005828323848421448),(323,127243279689435022388150280),(337,10994736874783114616842),(338,95669055742090),(339,102266125508746),(353,544755278406032920444406988938),(372,122105197422654854925770786),(373,309521584070535900715809177632),(376,309521584070535900715808981017),(378,123616834470152191827386402),(405,282280554095039643588122443794),(406,11289920815357093109778),(407,1121529911972389045),(409,1139544311153000629),(412,837769598330101906),(413,1089973376620331187),(414,1089973376486105234),(415,1089973376620322962),(417,282280554205729115229634494482),(422,25942769225122153478127861994331950864809295323162),(423,14020088496554242416693),(447,100067437764751),(448,36574286124867380446691360),(449,14020088512500852293692),(459,11806208973589042167833),(480,1116998273120780440),(481,3449203),(490,8892375604000712196296),(491,9335115471767922434203),(510,127008761110663),(515,1139544860908806301),(542,1094495670428213395),(543,86441553801698162977775641),(544,127008224501964),(546,810743601982406702),(554,12618090910408166268998),(556,14794739153262386675778),(565,1468229558448218118),(592,1486246156249423882),(625,1094495120471548105),(627,12470404365078758055954),(628,2312442308819152052944432278290450),(629,12470512453668838203410),(632,8412683687543608770707),(635,1085494516071604359),(668,27506309415048039130251290),(669,119861331722441),(678,9335174030110165246157),(698,1121521666105204940),(707,1117024664621359281),(718,13288988831),(726,914325292021031050),(745,2515266406971510306941989988876316),(757,1026944424931295389),(769,9335174030110232346825),(771,12765561280206010277917),(779,1982691),(780,1884387),(781,309521584070535900715876286496),(807,13282196226605860044872),(808,13282160193960348811304),(817,1117020816129196200),(818,1117024664621220008),(829,20771479616325677961960456857401491490),(830,1837524727892598790),(832,13429734148749316948012),(836,131957301805228),(837,1135039612819636445),(868,1585388571379564576),(878,13724918087124272185396),(879,13724936101522781667380),(880,13724936103172250435636),(890,9150688575525389566132),(891,1117027414004367540),(892,1103514964445528253),(893,1135043461982617780),(900,4612208486017445355549),(901,116009685147786),(925,14351864145614343323654),(926,14698004619),(927,14499438098204019736582),(928,14647012050793696149510),(929,14315123789751604543522),(930,2312442300355490579888528234397714),(931,14942159955973048975366),(932,15089733908562725388294),(933,15089887040847405711394),(934,76171477306276167280058568),(935,3514655),(936,3547451),(937,1860050425496748082),(943,3449113),(944,3514649),(945,3547417),(947,3416349),(948,3514653),(949,8265136760399987286172),(950,1139544862251253964),(953,1121530462063755417),(954,3547423),(955,14499591230488700059682),(956,14647165183078376472610),(957,14794739135668052885538),(958,14499591248083033849922),(959,3187043),(960,990912324880752787),(961,3186983),(962,1094493471136882835),(964,3187015),(965,2150183021712667094620374800023562),(967,3350827),(968,2271877479334687806636249575604240),(970,3186995),(971,118761685434503),(972,11326598117525976858630),(973,2892087),(975,3449143),(977,3547447),(978,11548112178695171801122),(980,3383611),(981,3416379),(984,1008906379672862737),(986,711649014735487006),(991,3547457),(992,14647165200672710262850),(993,2028448957264014187361744988487686),(994,3318087),(995,3318099),(996,3318105),(997,14942313105852063088706),(998,15052993570294320398402),(999,1035908187906162790),(1001,1089951383434608754),(1005,3187027),(1007,1080944184179867760),(1009,3383639),(1011,284755528881373903497283764246),(1012,3514711),(1014,702641815480746012),(1015,126458401571018),(1016,2842911),(1018,3514715),(1021,1116972981198831736),(1025,3514721),(1026,80273610948714),(1028,136355885326525),(1033,14610325769466728251436),(1036,120960977551507),(1037,981904030141407383),(1038,3416435),(1039,3383667),(1045,1013426478149845152),(1048,138554371571884),(1049,1292566082363998234),(1052,27808651491856696255627278),(1053,11585118278274758623261),(1055,3416445),(1056,940929335145896711482962829362),(1059,15201202581012011188280),(1063,76473745650163272316977352),(1064,58337349238422802915295372),(1081,684627416971264024),(1098,8412526043962317013138),(1099,6715331001493094449206),(1115,120960977616923),(1116,1013428126947156118),(1132,37782510927659966457446429),(1133,63475320946320323218677814),(1135,819735405792378934),(1137,837749804301860922),(1139,864771402066083904),(1142,963869287847886934),(1144,981864992377716826),(1146,1008886590141939808),(1147,3383607),(1149,123708816752797),(1151,133602609111123),(1153,11806208973589243494429),(1155,127558852468871),(1157,9150404751430072582169),(1158,1135006073687965820),(1160,74960116147105199498666038),(1161,1139544860908757149),(1164,14020088505352482938909),(1165,27808651550416138681237526),(1166,14631510217),(1167,309517654212968340240143351840),(1168,13557424267),(1169,123615100291544634567647238),(1170,114859759342597481028821024),(1172,117269494144196338226946082),(1173,37781330205425513064038426),(1259,1621353595046060072),(1275,1094495120471548102),(1276,16108011694),(1277,3383583),(1278,2629919),(1279,1445673074652561430),(1280,13557391499),(1281,11437373169657520209951),(1282,134156726722611),(1283,9150666047626010296409),(1284,10551947470165694996502),(1285,13557424273),(1286,1589806406348177440),(1287,1292568830941724704),(1288,3449209),(1289,3088705),(1290,36574286156377732283760672),(1291,14497276039),(1292,8264979067335235330075),(1293,1026940026482163865),(1294,1544752266454679566),(1295,10551929453568162258958),(1296,8486484160886587252763),(1297,2892063),(1298,3088695),(1299,1654799),(1300,1445724207111176252),(1301,1026944424595751069),(1302,1139547611231617208),(1303,2028448957264014187371642338213922),(1304,118211661611159),(1305,1654855),(1306,15503909066),(1307,74962256293719262832951494),(1308,79172421369953),(1309,13624721547),(1310,1026937276897755275),(1311,1269899),(1312,14765744267),(1313,13288923271),(1314,8855419025868775497821),(1315,86441553801713007995387935),(1316,708131022280062442320593084447),(1317,8855139778499468304443),(1318,1163335),(1319,13288857745),(1320,581647),(1321,8412683683694915035271),(1322,16108011627),(1323,10551947470165694996494),(1324,86441775180659589822799886),(1325,1008885485730537503),(1326,1094477525801844870),(1327,11437526296992653131814),(1328,29319808829428677921341469),(1329,11806479192865622130736),(1330,1135043461982617785),(1331,10551974489564368805902),(1332,837771247731761298),(1333,2629947),(1334,1445688469694595114),(1335,309514328670813196232205615135),(1336,8154325639884241059904),(1337,123709823656089),(1338,12876277769596593307714),(1339,1139547611231568050),(1340,19647258394216945615552526),(1341,123708548317337),(1342,1589839395187032124),(1343,136904298463385),(1344,12952387614),(1345,963850593868234838),(1346,3121523),(1347,55314591967526261657600136),(1348,2892097),(1349,1896046233139855382),(1350,29319845736440270149992480),(1351,309521584070549411513952895005),(1352,3383643),(1353,819754099772031030),(1354,2842939),(1355,2580767),(1356,3121499),(1357,1134987379708313724),(1358,1139536065151107225),(1359,1139536065151606984),(1360,139102919434394),(1361,139103322202272),(1362,36574286084320138514333728),(1363,2629943),(1364,19647073926779507122053142),(1365,1414228693312036890),(1366,2810167),(1367,1292563883072208918),(1368,16980418780),(1369,3449175),(1370,2810143),(1371,26599578080272879938953242),(1372,3088727),(1373,2547999),(1374,8412728726835262857361),(1375,9150548936445525671993),(1376,1139536064883155144),(1377,9150593984536427307062),(1378,75263602133733207933354120),(1379,9150593972441799458873),(1380,14315123807345938333762),(1381,16980418748),(1382,29319845722916825407553568),(1383,16617053857906804222948496783695994914),(1384,18136064257745605194104854),(1385,1139547611231699122),(1386,3416411),(1387,2842967),(1388,1544785255830536218),(1389,626470808413911810642569527511),(1390,15503909006),(1391,1139547611231748312),(1392,9187528005075795230806),(1393,139104395829424),(1394,7121294492848293650486),(1395,1085494517078286505),(1396,891808394335355014),(1397,9003105606939157643476),(1398,26599578080260235488051214),(1399,8596975459854200217740),(1400,120960977617035),(1401,16107421726),(1402,8929260079443331440723),(1403,1134992872366907451),(1404,8486340029205837258813),(1405,132506990272655),(1406,1134992875118403645),(1407,19647110820264355939139598),(1408,16309330130),(1409,118211795427475),(1410,16174620839),(1411,1966183),(1412,8486340030308973068315),(1413,15369437304),(1414,132505715417264),(1415,1966254),(1416,1425521),(1417,139102986313901),(1418,15033172015),(1419,15033811040),(1420,1085494518286459016),(1421,15503310983),(1422,16174096433),(1423,14429569159),(1424,14429839495),(1425,1116998273120780461),(1426,7084382987553988771984),(1427,1715907196183052320),(1428,37783211921949166198521888),(1429,2332704912893443004169322554933270),(1430,3039543),(1431,7969898772231695442056),(1432,1080981564823355409),(1433,10134601863),(1434,37783396497499936803749944),(1435,1855518784631537696),(1436,1445688469694595098),(1437,16616688732438838669006218255830958086),(1438,2028404384168011861222355525255174),(1439,1693481561117065272),(1440,13872496542212319518776),(1441,13872496542762679066649),(1442,9298275992726473170974),(1443,16175169585),(1444,977373487780929670),(1445,601707171482019217629267410998),(1446,1116998267818156087),(1447,13651153631026661179442),(1448,571996609764109550677930729494),(1449,1116976274834137143),(1450,19647258443765338347929626),(1451,9150422825756194070571),(1452,127008090284179),(1453,3121467),(1454,11806461178466844147744),(1455,139102985822269),(1456,7084261359569871495198),(1457,1080981567977562198),(1458,14430060745),(1459,1117027414004408500),(1460,1445686270402904086),(1461,139100838338653),(1462,990912328639144083),(1463,139104060407989),(1464,11585073225236054728730),(1465,1103514963975757970),(1466,58336906516558436010918024),(1467,15503794318),(1468,132506990731465),(1469,16175136817),(1470,8264979100320718872634),(1471,14832738502),(1472,139103322202328),(1473,1044962120431968425),(1474,1080959577744744497),(1475,1117015867454570701),(1476,127008022683795),(1477,9150449786876590481433),(1478,8412728725739308417174),(1479,118761685852310),(1480,123709488177302),(1481,1094495120404332698),(1482,8412728729038447386824),(1483,7084252354570109820987),(1484,118211594215559),(1485,1026942225639637192),(1486,13557424287),(1487,118211594494102),(1488,1026941125792456904),(1489,9150670557827942875336),(1490,134704738697353),(1491,1026944424662982860),(1492,7084401006900703273116),(1493,118211594076295),(1494,123709823377565),(1495,8412701704141543784598),(1496,1121521666642092236),(1497,940931152814351823320633540640),(1498,120410617782426),(1499,1026942225236984008),(1500,76171514204273961640591561),(1501,1026944424931451080),(1502,13872496542762007986201),(1503,123709554942103),(1504,1026944424864309452),(1505,132505983885488),(1506,9150598488137598763160),(1507,132506990387373),(1508,128108205777056),(1509,133605831155925),(1510,108862054187147),(1511,1094495120471548054),(1512,133605831188693),(1513,1094498968963555482),(1514,1139544861244612796),(1515,136905573990569),(1516,7121276478450052571190),(1517,1292586425544015904),(1518,29319845722898681519357974),(1519,10551929440923711389721),(1520,27808651491856696322809878),(1521,851282596369686674),(1522,309504657042854804172140847118),(1523,123709823656081),(1524,1292566082363932698),(1525,1121520016703504534),(1526,26296202859679909463449614),(1527,11806479192865420607517),(1528,37222278560231238344995998789048336520),(1529,109412682498185),(1530,136905372786864),(1531,1026944424662892697),(1532,13873036977466138624049),(1533,931027632500050764523907579929),(1534,10551803340134145040406),(1535,1715904447336759322),(1536,5756068777307792465944),(1537,10551947455322220896270),(1538,127008023134358),(1539,12765709902292852490266),(1540,891808394939449488),(1541,1562802403186245664),(1542,29319845736440270149648410),(1543,32039338462675541940060166),(1544,74962256293719262833090758),(1545,1544765462205054998),(1546,64382089016960390979043464),(1547,1292563883072307222),(1548,16926990841650492131721238),(1549,26599578134303431016497166),(1550,1085494518957400233),(1551,5903674262249203130504),(1552,15237528569424879747159),(1553,111063963394187),(1554,55616491349509745386070151),(1555,36574286084332234618626073),(1556,13557178507),(1557,1139536065151377561),(1558,14020088509750529499195),(1559,981904030141407378),(1560,123709554892945),(1561,123709554942105),(1562,1292583676697788442),(1563,1040456872476901575),(1564,557125611892137604671543001222),(1565,118761685926023),(1566,76473561182720885954093260),(1567,1654919),(1568,3039575),(1569,990891984317841462),(1570,15101296673),(1571,15101296729),(1572,12214255663),(1573,126458200146120),(1574,12215238710),(1575,136904298954967),(1576,9335169527061703000269),(1577,10551929453568162258970),(1578,6490985149463174725240367836741664),(1579,138554640236747),(1580,2515308503280075497729613917339700),(1581,10588976081698453446681),(1582,29319845722928921511723030),(1583,100067302621214),(1584,1121523315976634537),(1585,1121523315976364201),(1586,127008760971399),(1587,1121530463808970968),(1588,76473745632148873740386504),(1589,1139547611231781084),(1590,76473081513328474905436314),(1591,1121523315305160857),(1592,1711502556964552764),(1593,136904701657289),(1594,616561847416868611005405929655),(1595,12765561280205473407007),(1596,76171477315282266889027794),(1597,11584848044703789326362),(1598,14020088509751536091179),(1599,5829873742162616893457),(1600,118211057164423),(1601,1121530461929537689),(1602,16175169641),(1603,599229175598864247485581377675),(1604,9335079442422691332250),(1605,73752592536779443454320793),(1606,9298280541963282972876),(1607,1697892797673570336),(1608,1012672734756945604285477224482),(1609,972895730300936330),(1610,132506990272685),(1611,98416425255046),(1612,8966135548799832473746),(1613,15101239456),(1614,9335151509363786260680),(1615,127008090284242),(1616,136905372827879),(1617,76473708761179824573751496),(1618,1139545412074275037),(1619,1562766664964194318),(1620,11585118263981107462170),(1621,1094498968963571890),(1622,11584825526706189361181),(1623,11584848044704326213661),(1624,1035948325181432008),(1625,86441553801710807428620317),(1626,133605831123122),(1627,73450582456316567458594962),(1628,8523413684433464967302),(1629,15906480270),(1630,14631403718),(1631,1049465722005831884),(1632,1163339),(1633,138554640236748),(1634,11806208973588706598929),(1635,15503450247),(1636,940939013525403965817992208413),(1637,4612172457219889520669),(1638,9187573055923462799573),(1639,127000640020519),(1640,127008157278374),(1641,127008761372838),(1642,1288108110657085466),(1643,8523422700980582056135),(1644,8523413693779313803398),(1645,123709823361169),(1646,123708816728209),(1647,76473561110659443088392348),(1648,9298280541963484430557),(1649,36573843362462369216593952),(1650,72846488039968136470396960),(1651,13651113095329265180727),(1652,299616249518986732073845473305),(1653,1540347076943732758),(1654,11437499272096421175334),(1655,15369691238),(1656,626470506182420867191395434640),(1657,1035945575664124043),(1658,1035947775425609928),(1659,12765709898993713274909),(1660,1292568831210225696),(1661,968389378673074311),(1662,284744042757759830836367278102),(1663,7626953570371634206016490371997718),(1664,36573216146123571549315086),(1665,849303339624973870246088081440),(1666,2271899778577775247328590166507564),(1667,2271899778577775247328590166507581),(1668,2271889873848535090615370251567138),(1669,86749319432977109074837529),(1670,245127845437653925773738852358),(1671,29319845722916825340444701),(1672,127558852731046),(1673,1139536064882999453),(1674,8080642293663725174896),(1675,963870386017198219),(1676,1139543212715376813),(1677,1121530463808979113),(1678,1089992620221554834),(1679,9335169527061367455961),(1680,53199119357155448965939336),(1681,8929206035155875692742),(1682,8929264583050610270409),(1683,1085494518957547718),(1684,1085494518957662409),(1685,1558361475721682970),(1686,564565343267821089865560309846),(1687,132506721984657),(1688,76473524235186243397812378),(1689,1139544311555875029),(1690,1044962120432017577),(1691,1139544311555596466),(1692,138554640228553),(1693,846853145309220565352855535686),(1694,1135039610940366990),(1695,68915893012521213693763723),(1696,7564079388915934544008),(1697,37783211944482009621430304),(1698,8892371093253520957623),(1699,14905428604010761609222),(1700,127008761258150),(1701,1139540462862295195),(1702,1135043461982617789),(1703,1396214294534086678),(1704,1121528813870399654),(1705,63475173277808086433841299),(1706,11585118260682304167978),(1707,8412728726835464216729),(1708,123709823656093),(1709,777500098112323837167787278395),(1710,9335092958170382573767),(1711,1049465171377447046),(1712,1666447868389384242),(1713,1035947225669755014),(1714,1026942225773822109),(1715,5050916748228279694503531184914461),(1716,8560329705972183711912),(1717,1139544862318362829),(1718,136905573728345),(1719,1026944423790117017),(1720,12617969311018801094687),(1721,9187564044325960188108),(1722,7563957791726800871560),(1723,1121521666105114777),(1724,623997044361412295409798979800),(1725,1121523865061171353),(1726,11806479192865622130720),(1727,8265006123021417054241),(1728,8855274911783164182555),(1729,11806479192865622065184),(1730,160949132097932079029763121166),(1731,1139547610493149365),(1732,1139544860908806325),(1733,1139547609687875765),(1734,132506721919145),(1735,1139540462862180509),(1736,65288783422205408773849233),(1737,15101263965),(1738,554655172533157425017021276191),(1739,1121520016703463627),(1740,8929034874177625145458),(1741,8412553066109837049914),(1742,1089992620019769490),(1743,1094498968963268755),(1744,1085497268139040913),(1745,616566985867709920896671506464),(1746,810742502202261534),(1747,139104597278893),(1748,864790096045736000),(1749,10551785325735635533849),(1750,130306826453197),(1751,76473745663674071132086487),(1752,1139544862318100653),(1753,626472924476876542457211945160),(1754,8523143442064859005063),(1755,995415378779332754),(1756,65289410570967669760229511),(1757,127008291610829),(1758,139104395583661),(1759,127558852821207),(1760,1026944424528674976),(1761,132506990256273),(1762,9187582063123052830896),(1763,14698463371),(1764,1089992070801309901),(1765,1139547611231781052),(1766,8412701696994047139994),(1767,103375185313602399407587400),(1768,13651540937295543025707),(1769,1139544862250991788),(1770,6494015110253986848910),(1771,15503802569),(1772,819750800968704143),(1773,2434178864865468816033824912195636),(1774,1622031),(1775,103373709511025554413051926),(1776,1026942225639629000),(1777,9298172442926029996188),(1780,517249969341432039186687935647780430217282),(1781,1121529913046376658),(1783,1121528813870309581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37962a78c3b0265 0x1ed26f3c1e30c21 0x55a6f6c0930132 0x37ce1138df1808e) (w 0x3692116c22d0c21 0x1a9c35786850512 0x37de32986a89beb 0x37e637884010e61)) (q (w 0x37ee4668693119d 0x166c2fc852918ce 0x231a2fcc19d0bfe 0x231444985f9153e) (w 0x1abc32e8ac11a26 0x362c26086f11196 0x283430245f99bf2 0xec443888bf0412))) (q (q (w 0x1c4c2aa8d77070e 0x16e437888cb0e22 0x2a7c2c58710941b 0xb9c3528a0d118e) (w 0x362c6fc84c10bf2 0x36322fcc8cb0de2 0x32943894dfd8cbe 0x346a652c65f1bfa)) (q (w 0x19044664dff8cbe 0xde429f863704ba 0x28ba700c8f70fc6 0xacc28e83510966) (w 0x10dc21d813f0c0a 0x38043db875d0ffa 0x12041c7810d0412 0x35dc23388c310e2)))) (q (q (q (w 0x232c34186170aea 0x155446488c1116a 0x1bbc21086a71176 0x9d432f8dff0dc6) (w 0x37fe18186ae945f 0x28bc700c419117d 0x231c2a68bb0945f 0x153665288cb145e)) (q (w 0x1534517cd8d0e2d 0x15362fc8da50cbe 0x17e632086931199 0x1c5c46786170516) (w 0x36365eb86e30cbe 0x1cca701c6f10e21 0x157c2744e05953e 0xc9c25b80f1090e))) (q (q (w 0x3bc0d181a10c0a 0x1d9c40183cd0c0e 0x1ee43de87a91522 0xf8c0b584370f6e) (w 0x2b0468988c51126 0x231c10487330b72 0x22fc43888bb1c0a 0xd741d883b30746)) (q (w 0x232446088cb070e 0x380c38a865d0de2 0x22f46c68da50de2 0x194c6fd40ef8a9a) (w 0x1abc1738a0c81e3 0x232c3418bb1118e 0x32946d244b78d4e 0x3be07880ef096e))))) (q (q (q (q (w 0x1b8c30b8df50bf1 0x3c46d288cf1a36 0x1536378872e896f 0x1bc4399835d0e25) (w 0x3be07880ef096e 0x1902078c83f0fc9 0x1abc46844b78cb6 0x28362b28c268bf3)) (q (w 0x8ac3084c2790e2 0x246e270891a994b 0x346e4af856510f1 0x36364a2856510ed) (w 0x37d62ae85651105 0x37d4447855f1379 0x263c2b7887e9beb 0x1b04075833c9c07))) (q (q (w 0x380c4ce433d86b6 0x157c4444df59bea 0x10246d24e03936e 0x131403f4e05881a) (w 0x71439a80651c0f 0xc346d24e09837e 0x310435d4e0b8626 0x34f2706c4e101a2)) (q (w 0x12a42664d3d88b6 0x197c3574e0f88b6 0x36ae0f28daa9c23 0x132709c78f0fad) (w 0x82c4634e15892a 0x2a4a52dca5b109a 0x183a70bc30b0622 0x17bc6b74e198bba)))) (q (q (q (w 0x3fc0af4e1b8c1e 0x313620e8c4c9c3b 0x3872379c6f308cd 0x2e5270fcd770766) (w 0x48446f4b958af2 0x85c3074e218236 0x125c24d815e9c47 0x11842ca4e258cc6)) (q (w 0x151440d4e2788b6 0x1be629786f89037 0x16b26cec0e91b39 0x106c62645ad80ce) (w 0xe961d28bd8989b 0x37b252dca5b1afd 0x48c7104bd98136 0x225600788948247))) (q (q (w 0x10fa5dcc45f1771 0x8ec686443f83ca 0x20ae230882a8477 0x13a2580cb0118f1) (w 0x188c6ed44e9889e 0x34360e38d9498f3 0x32c26bfc2591c3d 0x188433d4cb188b6)) (q (w 0x1d043ab808e8cf7 0x26fc0f588b28eaf 0x25564aa8d9a9b2b 0x366e65a86fb0d89) (w 0x1aba67dc02f19f5 0x16e42d94ddb8612 0xe431e82729bdb 0x189c31486a88073)))))) (q (q (q (q (q (w 0x18f60fe889c84e7 0x19963208d490cc9 0x1c4a6a4cde10c1d 0x2843da4e1f86ca) (w 0x2945994e21814a 0x38ae1f783829c53 0x1fea716c4170e65 0x274c004800d001e)) (q (w 0x2684068898e93a7 0x1a9c2628cc29c5f 0x38ce34286ac9c63 0x1c8a0cac0e10329) (w 0x36c254cccf71532 0x2e9a37ac6850dea 0x3c1214e358bde 0x38de3128009001a))) (q (q (w 0x27aa71cc00f0479 0x26ba71dc9ef0da2 0x1eca71ec8b10b8a 0x13e436147b38ef6) (w 0x30ee27c8c3a9c7f 0x1c52720c1870b69 0x1a43da4e4398e2 0x154c2488b9a9c8b)) (q (w 0x14a438a4e478a9e 0x310435c4e498dde 0x39160178e449883 0xe0a725c4db1bd9) (w 0x23fc3914a85950a 0x195c35748ff8b42 0xdda727c3131c9b 0xc343574e51864e)))) (q (q (q (w 0xe8c1d58e369ca7 0x3400488049cab 0x8fa72bc9c7001e 0x384211fc00f0012) (w 0x2b8c2334e598626 0x39242334e5b8dde 0x396c39887330d06 0x1bf458586af0cba)) (q (w 0x1cc435287129617 0x1a5c34a89d89c93 0x39760b188a29cb7 0x35a2724ce491615) (w 0x1a542224d698ca6 0x39243788e57061a 0x2c2c1868e59083a 0x111620e84449617))) (q (q (w 0x102c2078e570d2a 0x18a43534e499616 0xf0c3b84e598c4e 0x1c4c39486b09cbf) (w 0x39241898b0b0cbe 0x392637187129617 0x1cc272ec1751cb9 0x1a14222470d8e1a)) (q (w 0x1a5458583b70762 0xedc1d886851cae 0x1a5c3e74e619616 0x399634b89c29cc7) (w 0xedc1d88e630012 0x39940064e679616 0x2c2c1d883b71cce 0x189c22386a89ccb))))) (q (q (q (q (w 0xedc7308e65001e 0x18ac3988b0b0762 0xec47308e65001e 0xb2c6b48b0b076e) (w 0xec41db8e37074e 0xedc1d884451616 0xc3435643a79616 0x45c084887e876f)) (q (w 0x2c2c6e28730888b 0x39841d3840f061a 0x23d42e088f0874f 0x2447a440f8fda) (w 0x224a223c00d001e 0x226a585c16b02ea 0x42c4994dc582ca 0x217a730c44510ee))) (q (q (w 0x111a732c1ed03e2 0x243e744479366 0x399e4e1800d001e 0x2eba6ccc00f1b31) (w 0x125c4fb4e6989f2 0x129c1204e6b8926 0x14bc61d86c701c6 0x2e4c73584671bc2)) (q (w 0x13e42d98bb51cd2 0x39be2f886089cdb 0x36aa738c11706f1 0x7bc21b4e7382c6) (w 0xe8c0994e75871e 0x39de00580050766 0x26dc73cc68d1371 0xf3c16983789cf7)))) (q (q (q (w 0x1dbc3b887ab0f3e 0x6ec03d85f69cfb 0x22457f45f7837e 0x13846734e7f85da) (w 0x35b63678d6c99cf 0x3a0631586270e21 0x2a62514ca2914c5 0x165a54cc3f70b8a)) (q (w 0x85453d4e838a56 0x24cc7308cfc9d0b 0x3a2634689989d0f 0x3a363428e8b932e) (w 0x3a3e0ba80890399 0x3242748c5c70f95 0x284c21a4c9187e2 0x171c3e64e938e0e))) (q (q (w 0x172c7484e958b96 0x31961368c649d23 0x1d2a74bc02104c5 0x31da74cc3930716) (w 0x1dc0dd4e9b893e 0x30a62538c289d3b 0x2c6a5b6c4ff16d9 0x1e0c1314e9f8132)) (q (w 0x3a8e0108ea18e86 0x173c4c6843d1141 0x3a52752c5b90b7e 0x30fc5414ea78e92) (w 0x1c2a541c5b5030a 0x5c439d4ea9894e 0x3ab632987129d57 0x1c4a757c58f0e29))))))) (q (q (q (q (q (q (w 0x2afc346869315c2 0x73a537c96514de 0x248c0898379003a 0x27ec47b87a9079e) (w 0x2ca42b587b71d2a 0x267455f8aa5086e 0x24cc475899112f6 0x3ac64b281f707ca)) (q (w 0x204a25bc265096d 0x78c5d948138ef2 0x266430486110b72 0x2ece4ca83e50d1e) (w 0x183a759c639099d 0x1a4c4ca4eb5843e 0x16e47528a829d6f 0x298a541c5bf131a))) (q (q (w 0x3a963df86af05ce 0x10e275cc68f1329 0x3aca75dc7b70d46 0x19d4759c6a715f6) (w 0x1a4c4ca868d1332 0x34e45d08a829d7b 0x173c4c688a109e6 0x1b1c75e87250b7e)) (q (w 0xf9438d89930d9e 0x1a4c4ca868d1332 0x1c843358eb09507 0x1b125d0c96507ca) (w 0x2e84541c6cf1506 0x7dc21b87b9107e 0x13325d0c96507ca 0x228425e816319aa)))) (q (q (q (w 0x165c0f1821f08ce 0x264c304860f0a42 0x33542608bb699ab 0x192c7524bb79326) (w 0x1b3c3908b35108a 0xf9433a8bb70d8e 0x1446234b35933a 0x192c26686cd1d26)) (q (w 0x1a9c57d8eb305ce 0x263c69c8b350d5a 0x1c6c4c989fb1742 0x1a344cc896507ca) (w 0x2cd64ce8693132a 0x34e43088d491415 0x7dc0f9898f10b6 0x32825d0c99303c6))) (q (q (w 0x2a0c3904cd58cea 0x1a4c4ca83e519aa 0x1332541c68d1332 0x328425e8cd585ba) (w 0x263c0ec8c8d0d5e 0x2cd441f8ae11506 0x264c21b87b70f72 0x1a4c4ca8ba107ca)) (q (w 0x1c6c4b2868d1332 0x1a1c18188ec83b3 0x1b946468ca10d5e 0x2afc7568ae10dce) (w 0x26644ca81d9070e 0x1c6c4c9868d0d26 0x2a0e55e861083b3 0x230a55ec85b1142))))) (q (q (q (q (w 0x139a0ecc99703b2 0x1adc35d87e10dae 0x44c33881751246 0x39441e583cd021e) (w 0x1edc47b87a9103e 0x2cd619383e5086e 0x2b8432082d90d5d 0x26645d08b35157e)) (q (w 0x1c6c475897b0d1a 0x185c499899b12ca 0x15546c94b358c5a 0x2cd659a8eb69743) (w 0x230c4a6899703b2 0x7a455e898e83b3 0x264c0f181f703e6 0x140a55ec1ef10fe))) (q (q (w 0x168a6c9c6cd196a 0x762336c7250cda 0x18ec35741d98856 0x20fc56a88fe8c77) (w 0x121c28f8c7891ff 0x1c940d08723096a 0x303a63cc5cf0c0a 0x44c02d84ad0cd2)) (q (w 0x295c6038725021e 0x1d3c3fa883d1412 0x5d41e687af0f52 0xec438a4ea58b7e) (w 0x10740ec4eb18dce 0x3ace420899683b3 0x6fc0e180bd0b59 0xce412a835706b2)))) (q (q (q (w 0x3acc2dc843d0b6a 0x26340b087b9107e 0xf340b188a102ea 0x2af421c87b70f52) (w 0xc744b283e505ce 0x230a05ec94d03b2 0x2f41acc997166a 0x265a05ec8c3129a)) (q (w 0x15ac75345ad94de 0x2104383810f0226 0x1ea441f8a1106ee 0x1edc3dc87bb11ee) (w 0x2b844ce8abf086e 0x25ec34c86af0c96 0xf9449988eb1322 0x21064cb869312ca))) (q (q (w 0x16b44cb82a11d12 0x16b618e835b06aa 0x1a4c4cc8d391329 0x10f46b289970d1a) (w 0x1c6c4c985ad0672 0x25941f28ea5131a 0x23ac4a68933063a 0x2cd632a86ae8b5b)) (q (w 0x16b44c74e8988ce 0x18b457045ad843e 0x216c5d9871705f6 0x31e44c782290b1e) (w 0xe1c55f83910712 0x1edc41e84370872 0x1ebc3d487691006 0x16b44508163079a)))))) (q (q (q (q (q (w 0xf9418e893312f6 0x16b6359894d12ca 0x39841c78b691ce9 0x25925d9c93310fe) (w 0xa845374ea7957a 0xc741ad83551082 0x34e46b24841932e 0x26544208339087a)) (q (w 0x1c6c4c989970d26 0x25941f28ea5131a 0x24cc0ec831d1d4e 0x265a420c8eb129a) (w 0x21047454a6f8d1a 0x31e2420c8c3017a 0x20f421b89250722 0x1ea43b488030f6e))) (q (q (w 0x58c2e783cd0f5e 0x24cc4bd88411142 0x3a9c359896507ca 0x25340ec831d1186) (w 0xe241798b3c9083 0x10dc21c810f071a 0x2143a787b70396 0x2f943d787a9010e)) (q (w 0x2632492c3e5079a 0x216c49281751c32 0x264c4c8897b1506 0x29fc55f492591d6) (w 0xf343d487b7086e 0x263c49288a102c6 0x24cc75385ad1082 0xf944618bb3017a)))) (q (q (q (w 0x25340ec831d12ca 0x1cea05ec94d06b2 0xa6c17241d98226 0xf2c041825d0537) (w 0x23dc3d481cf06e6 0x10e21acc7b713f6 0x10ac05e45ad85ce 0xc0c74540bd883a)) (q (w 0x104c20a88ec9083 0x29fe32f8998924b 0x2cc25d9ce331d15 0x2cc64cf89250606) (w 0x267455f86cf167d 0x31e6635872f0d52 0x1b1a752c6610d5d 0x5d43db8a911a56))) (q (q (w 0x179c1c3898d0876 0x3fc39983690b72 0xb9c17f88ed0dd6 0x6ea695c841124a) (w 0x2fdc3064ea7857e 0x143425684e89d67 0x1a0c5fb86089d6f 0xb2c055808e9d7b)) (q (w 0x2b4c3298618811f 0x2ae1c38abf1c92 0x24941808b3110b5 0x2672598c98f133e) (w 0x1ccc36786e31686 0x28244c685e71662 0x1edc3dd89fb1422 0xe3c4cf898f0876))))) (q (q (q (q (w 0x34ac7454b3185ce 0x259405e899f129a 0x12458c4d2b9186 0x119c3448619161a) (w 0x264c39786c5097a 0x193411889948093 0x31e438189990c96 0x1b8c39486bd133a)) (q (w 0x16cc27980490d9e 0x5840ba898d0b6a 0x265434989968093 0xa6a63cc2650c9b) (w 0x27ec0e683cf0106 0x179c4c6429b8f52 0x284414d81750092 0x259421b87b70f76))) (q (q (w 0x1264928c79082a 0x39244cc865b1d71 0x1241c38abf0156 0x19043264049924a) (w 0x5d44c685b30d7a 0x31e4325829b02c2 0x1bac4ce88ed0e06 0x1af639986cf0dc6)) (q (w 0x168463b810f1d6d 0x263424081751412 0x16e42f38d130c0a 0x2a4450888030d7a) (w 0x1edc3dd87bd13f6 0x1acc4c98991086e 0x164468946bd9766 0x2afc37187150e66)))) (q (q (q (w 0x264c02486bd070e 0x119a024c9651266 0x1af64c986831d4a 0x1bac75bc8ed1d16) (w 0x3ae639987350dd2 0x216c10d8047018d 0x73405780831d7f 0x1fdc3df87750876)) (q (w 0x1c9c3568e8a9d83 0xe1c38a8abe9d87 0x30342d085551d82 0x5d476186c709b6) (w 0x16e42f38d13131a 0x1241ee8bb31d72 0x3ad2024c9651326 0x1244c78eb58be2))) (q (q (w 0x3b0610f8a9c8093 0x230c4a68d2b0091 0x23b2024c0bd133e 0x34b2695c9250666) (w 0x16cc55084a709e6 0x34aa696c9930b6a 0x17c4695cb131082 0x24cc461899f1662)) (q (w 0x2ece5d98eb89663 0x2634041843d1a59 0xa6c50481cf02c2 0x39d463c87b713f6) (w 0x25345d983dd124a 0x21fc05e899f1266 0x230c7308b311cc2 0x34b64a680bd10fe)))))))) (q (q (q (q (q (q (q (w 0x181426d8a771be9 0x27ec56a87fd0b42 0x263c0ba8a090ede 0x16e42f385f1131a) (w 0x25340248e611a5a 0x2f44cf88c312ca 0x1345db8bf08093 0x133c7248b1b08de)) (q (w 0x23c18d86a50c32 0x44c02c873f0eaa 0xd741b18105021e 0x1b1c5fe81cd079e) (w 0x2dbc4fd87a90e66 0x23b43db86eb1a6e 0x23ac4bd88410872 0x22840b1896507c6))) (q (q (w 0x2c4c16e82e71186 0x21061148a9c8637 0x267455f8c471549 0x24ca589c6cf0dc6) (w 0x12405e899f0636 0x1704303431b929a 0x1a0c7448618976f 0x2a445db4bf19326)) (q (w 0x10dc27987b7131a 0x29bc4cc80ab17e2 0x1b1c362872f09b6 0x6825f8c96507c6) (w 0x1d6456480f30b9a 0x44c18f80590e76 0x7341e683cf021e 0x27ec3d4876717fa)))) (q (q (q (w 0x15ac2b387b70f72 0x267455f8aa5086e 0x25ec5f886cf0dc6 0xf8c49988eb1322) (w 0x159e09d816312ca 0x1cbc5378ebd1331 0x159c4c78b131326 0x267c450896507c6)) (q (w 0x12418d894d017a 0x193c143431b9186 0x1a4c42d8aa5015a 0x115c28c851f0d1a) (w 0x1d5407982a3011e 0x1d6440687430f1a 0xabc39d87470e7e 0xdc402c831f06da))) (q (q (w 0x68c0d0810f0226 0x2ff40e683cd079e 0x1eec4fd87a90ece 0x25ec21c87b70f72) (w 0xf8c16588eb1322 0x259449982e702c6 0x1812047c5b91186 0x1d644c780f30a32)) (q (w 0xc7c4c6873b0bb6 0x684087811300a6 0x7341e686070346 0x2a443b3880317fa) (w 0x1ee43de89fb0f52 0x266405584370f6e 0x25ec36384db14de 0x25941f1893311d6))))) (q (q (q (q (w 0x2ae2dc813b02c6 0x68c47680730591 0xa6c3b382df18f2 0x2afc21b87b70f72) (w 0x1b8c37588090e4e 0x58c4b283e30156 0x4ec18d808f0b72 0x228446180bd133e)) (q (w 0x36aa039c94d0092 0x39d2047c16313f6 0x21fc1f1808f0f6e 0x1cc4b288c31142) (w 0x126499894d0092 0x1b82039c6710d6d 0x1ccc4cf408f8a22 0x9ec75140ab87ba))) (q (q (w 0x1c0c52f8e510c5e 0x23ac4c8899d157e 0xf84499899b064e 0x2b82056c96507be) (w 0x18d44ca864114de 0x732079c61504ba 0x8ec0b883d100b2 0xdec1c6810f0226)) (q (w 0x1adc05680f319da 0x207c50880ab0d9e 0x1eec4fd88f70f52 0x24cc4cd83270f6e) (w 0x2ae4b283df07c2 0x263c181830116c5 0x68617f8e8a81e7 0x1bc40d080f311d9)))) (q (q (q (w 0x2ac21d8abf0e66 0xf74173899f0596 0x264c76080ab92ca 0x265a079c8c3133e) (w 0x5d44c685b31ba2 0xf340d0c3cb02c2 0x10e43db87a9103e 0x230c4b280f305ce)) (q (w 0x3ce499899b064e 0x2494394865f0d51 0x207c0d0829a850f 0x6864cd83270f52) (w 0x2afc38986a314fd 0x1edc21b8439070e 0x1ccc4928c790342 0x26320d0c9651266))) (q (q (w 0x5840ba84db0b66 0x1ea440f83cd0d72 0x38cc35e88ec8537 0x1a8c4cc82870e6a) (w 0x10e455f86f10dde 0x1b3c14d87b7086e 0x259405e899f0342 0x2534499899b064e)) (q (w 0x20b412d87528343 0x1a8417a87031016 0x26444ce8abf0876 0x1a3c346896511d6) (w 0x1a34347825a850f 0x1d0c35e877f1332 0x1bc437788ed04ea 0x207c50886b7015a)))))) (q (q (q (q (q (w 0x26443db87bb11ee 0x266c19382cb11d6 0x25941ef83e11266 0x9dc75040ad8d9e) (w 0xc9c52f8e510042 0x211a010c3df07c2 0x265c349802111ee 0x2afc143843b1332)) (q (w 0xc9c4758991133a 0x25941ef89331336 0x861ee87330d9e 0x8437886ef1d6d) (w 0x1ccc39a8e8d015a 0xb2c4a681a107ba 0x1c5a010c0bd133e 0xeec341865f1aee))) (q (q (w 0x25340798020815b 0x8602488c3017a 0x35dc34186a31331 0xa1e4c9872f0e2a) (w 0x2144cb868d05f9 0xaa43bc823b0f26 0x23ac4c88735082e 0x2b434288ec8477)) (q (w 0x202c12d40ad9326 0x2664346868f05ea 0x1bc435b823b015a 0x43c08982870d9e) (w 0xe1c55f838d0712 0x10dc21c8bfd039a 0x267c16588eb1322 0x1edc3d683c3017a)))) (q (q (q (w 0xf343d7874f0f52 0x58c499899b064e 0x25344b288a107c6 0xa6e11486128477) (w 0x12446180210475 0x228469580f28043 0x1edc3d483cd02c6 0x25944cf82e70872)) (q (w 0x104c19c40f39186 0x5d44c68bb3087a 0x10dc3db87a9079a 0x2f44cf894d157e) (w 0x3a2a16fc31d12ca 0x31ac3998413015a 0x267c0d082df0dc6 0x1b8c14340ad817a))) (q (q (w 0x10dc21c8387157e 0x58c1e687a90f6e 0x3cc05688a10476 0x259405e899f129a) (w 0x2b6010831d1186 0x3ce1ab835b0e65 0x70c39c821b1c0d 0x37412a835b037e)) (q (w 0xcfc19d800b01ce 0x86c1638e068343 0x39c06e81bf0386 0x1afc19e8c990016) (w 0x22840d087330e6a 0x8405683dd07c6 0x259405e899f129a 0xc9c024899a8043))))) (q (q (q (q (w 0x126499894d063a 0x39841738b690865 0x24cc43f838f1186 0xe3c1ac8e74815b) (w 0x2b443f89331cc2 0x20cc73940ad9186 0x1b3c6b041a182c6 0x20744c68bd50b66)) (q (w 0x3a1c3ce816102ea 0x2cc44cd80ab1ca2 0xe3c4618e61133e 0x22841ee893310fe) (w 0x2ae4b280ad07c6 0x2b41ee8bb3133d 0x12401080ab12ca 0x3a1a055c94d017a))) (q (q (w 0x1b3c35c84db116e 0x2074504898d0e66 0x39443d0879d0e9e 0x2b41ee80ab1336) (w 0x8443f8e61071e 0x2f44cf8933129a 0x8602488c312ca 0x2ae28684ad0f85)) (q (w 0x1814087811300b6 0x282452b8c770b42 0x1ebc3a787f51006 0x12044c78175079a) (w 0x179c68985f1131a 0x23ac4c9899112f6 0x2ce2056c5b91186 0x14c39d423b82c6)))) (q (q (q (w 0x2ff40e6810f0226 0x68c15a874302c6 0xf343d787690e9e 0x10e421b838d0712) (w 0x24cc475899112f6 0x14e0b185b912ca 0x14a143c65d0d5d 0x24cc05688a10476)) (q (w 0x16405540539186 0x1684302810f0226 0x72c0e683d118ee 0x27ec3d48a911006) (w 0x2ae0ba87b70f7a 0x16c1e88a9518ed 0x43c089873b00b2 0x2b60ba81cb039a))) (q (q (w 0x168430284df0ae1 0x1dbc4fd8ad50ffa 0x1f24516899b015a 0xe342c88743048e) (w 0x25ec1c38abf0722 0x4ec49988eb1322 0x8ee4b281750902 0x20c3a182f71d7d)) (q (w 0x26444bd81cd015a 0x2b6173817511d6 0xbd43ec82f709b1 0x1f2c3e6877d048e) (w 0x1684302850d095a 0x27ec56a87fd18ee 0x8ec21d80ad0ede 0x12044c781750156))))))) (q (q (q (q (q (q (w 0x179c68985f1131a 0xf841f183df1142 0x264c4c8897b00a6 0x230c4b2893311d6) (w 0x143456740538b72 0x16841b9860507c2 0x39d41cb843b095a 0x2ac56a879f0ffa)) (q (w 0x2f843b7877113f6 0x12044c781751412 0x179c68985f1131a 0x23ac4c9899112f6) (w 0x682055c38f0b72 0x398405588a107c6 0x124010805310fe 0x2f44cf8933129a))) (q (q (w 0x230c55e88c312ca 0x14b40e2402192ca 0x14e37187328093 0x2dc2010c42b0041) (w 0x82055c7b70f52 0x1a544cb4021883a 0x8405ec917015b 0x2c3426084668043)) (q (w 0x2bbc35841a18d5a 0x295a11dc4c10986 0x97c1ba42b58eea 0x5b4755425f8726) (w 0x76608781d885bf 0xbd62f78bb10c21 0x1dfc12d42fd8c1e 0x119a18dc7430603)))) (q (q (q (w 0x23c35d433d8d06 0x1dfc414825b0d6e 0x1cca047c7430e96 0x3ac19c425b9582) (w 0xd663748732867f 0x6821b8ce611185 0x17c430741a18a52 0x16fc0ba88fe86e7)) (q (w 0x35ca1cbc1751556 0x10ce35686af0d0e 0xf3c1e580d50685 0x136603c80c48687) (w 0x137e0108427122d 0x1cc228cc09b0999 0x344a2b3c36106ba 0x28b47248053092e))) (q (q (w 0x1c1c28b86de8ae3 0x1a1465045178e06 0x1a1e3788dd28c9f 0xeb432c85910e2d) (w 0x1af62ee8cda8d73 0x137a370c22305f9 0xcd46cf40ad815a 0x1c9e21380bc89bf)) (q (w 0x38723aac2290c1d 0x2f6c74747698742 0x2c1c4ec47798b7e 0xe4444c477f94aa) (w 0x1e4e3cc832c8f1b 0x1e664fa85bf135d 0x20b421b871d0e09 0xffc2018a928e3b))))) (q (q (q (q (w 0x100e34b846a87ff 0x5de3a0876502ed 0x15023a0c9fd0399 0x1e4a225c44b089e) (w 0x10ea06ac23901aa 0x314a3b2c38d05ee 0xfe23c9c117182e 0x16fc39143f98f66)) (q (w 0x1f260448a788f67 0x22aa3ecc3151c21 0x1f8c6b8480b8d2a 0xb1415e8df6901b) (w 0x211e5ed8a1e9067 0x26aa3e4c2ed0f91 0x126c026485b8d1a 0x21fe1838bf4809b))) (q (q (w 0x27b245bc16517b9 0x23ae30284d70aba 0x1652476c65b0c8d 0x1c543898529092e) (w 0x2d4c4858876892f 0x2d4c5c5887a8b2b 0x3984086887091ff 0x3411f490b8a6e)) (q (w 0x1bc41d98714847f 0x32cc2e08bda922f 0x24ce1878e32924b 0x233a4c8c69512e1) (w 0x11a422a49938d2a 0x22de2e088b6933b 0x214a537c9cf1b31 0x27ba53fc86b0722)))) (q (q (q (w 0x26aa555c8ad07ee 0x1f3255fc8ad02ca 0x300a567c5cd0b92 0x211c07c4ae18eea) (w 0xb4c1e848478aaa 0xb3421c4aef86f6 0x27ec3d587b7079e 0xb5449542cd8ede)) (q (w 0x5d41668a5705a2 0x187c380492b87ca 0x194c38b4b138c46 0x263408b89349663) (w 0x1c8c25a8d06931b 0x2a9c7384b398e3e 0x136618784d896a7 0x2d4e0fb8b530875))) (q (q (w 0x2a2e3b882cf1515 0x3025b1c5bf1535 0x9bc6da4b6980f2 0x9be01f81270132) (w 0x7025c5c1a70181 0x24c0604bb380f2 0x11405f4bdb80ee 0x2fc615e80c497bb)) (q (w 0x24b260bc14b0191 0x10545d94c7982ea 0x34ae07f81549a0f 0x34b607f8413037d) (w 0x36425abcb5713cd 0xc5472643a98752 0x35ce18a8ea49ac3 0x60e0c1817f11e9)))))) (q (q (q (q (q (w 0x5526c8c2c70d59 0x50c0604d99808a 0x80c105884a9b3f 0xecc37387149b6b) (w 0xe442ae87069ba3 0x14a429881569c0f 0x1e363c688b09ce7 0x3a1e549839113a5)) (q (w 0x196e1dd865b0e25 0x34004800f0fbd 0xc9c27086ba9d13 0x27a42df89a89d17) (w 0x3a8615e8e329d1b 0x1b14751c0eb14d1 0x1a0c6504ea58d86 0x1e963d2839e9d57))) (q (q (w 0x1f0a75bc6e70e25 0x7ac44e4eb989ba 0x3440e485a09d7b 0x3a3c4324ebf89c2) (w 0x38da747c959119e 0x7d44254ec1861a 0x102c6e94ec383d6 0x22546c94dd384aa)) (q (w 0x36566ca88d69b27 0x31fe7618c7f1099 0x2292761c1eb17f9 0x3a3c4d44ec583ce) (w 0x1eac3cf8aee9d1f 0x2492577c76f0ee2 0x7d43bc492583d6 0x7dc0f8887a8ef3)))) (q (q (q (w 0x7dc10488709d8f 0x3c71b8d929d93 0x3400488f09b27 0x7ac43748f1801e) (w 0x7f44494ecb83e2 0x3a220fececb10e2 0x26944784e899396 0x1a5c235853e91e3)) (q (w 0xc2c18b8e88934b 0x7d410388709d97 0x21340f888489d9b 0xc2c2244ecd9d9a) (w 0x10245374ecf8442 0x103420488f09da3 0x3b560178b1a9da7 0x282276bc89515a5))) (q (q (w 0x3b3a76cc0d1156a 0x12f43564ecf881a 0xc5c76dc441146a 0x3b7e04984ce9dbb) (w 0x2152770cc110aa1 0x72c044885d02ea 0x11842cc4ee3839e 0x4bc09882428b33)) (q (w 0x34fe2068d3e9dcb 0x3b82773c4a71469 0x28d2770c47719de 0x28dc64f8d251d52) (w 0x18b423b8cef1822 0x18b477046658cca 0x33be25e85b4946f 0x1122692c6270c7d))))) (q (q (q (q (w 0x38e2754c3fb0442 0x253a71cc00d0012 0x8840df4b7d96fa 0x87469f84489dc3) (w 0x2ff450488a29dd3 0x9a414986409dd7 0x222c2af89989ddb 0x380e70189969ddf)) (q (w 0x3912710c0a71c41 0x189c73641db83b6 0x242e1b5890a9c8b 0x30f2736c3111d95) (w 0x95437a4c3d8bd2 0x34163108d048deb 0x2a0a409c6211025 0x7cc3e44a838436))) (q (q (w 0x39fe0f98e7e8f93 0x10ca11cc2391675 0x2c4c095443384ae 0x76e07081da8257) (w 0x28a259dc6e91879 0x9cc0d04a2987ca 0x30f618784328343 0x236245bc1eb116d)) (q (w 0xaec11f48d98406 0x184464d8596847f 0x346e68d894c9937 0x21c2765c1ed1095) (w 0x7944594c019802 0x7944564ef191ae 0x10242234ef391a2 0x1d542ec8d6e9deb)))) (q (q (q (w 0x3be620484489def 0x3b2e60081e51d95 0x2f14308853b1935 0x265c2b288888a77) (w 0x22a40b589a6978b 0x25342ae89509df7 0x26542b28886929b 0x279434989dc9dfb)) (q (w 0x27a434989e09dff 0x217c76288c69e03 0x15744cf4c7f98fe 0x27451c499f937e) (w 0x256434989569d8b 0x22a434988aa9e07 0x269c34989a89e0b 0x3c2604488649e0f))) (q (q (w 0x2292779cef31115 0x8943084f0b83ca 0xf3450286069e1b 0x1992502c7a91522) (w 0x36fc6698a37051a 0x16be27c85ae851b 0x38aa332c3ef1959 0xc5c0d04a378b8a)) (q (w 0x7e44264cad8c1e 0x30067658c011126 0x38ae4ad868f12ad 0x3b2e4dc868f1369) (w 0x27b44cc855d1371 0x3c464a6895e9e1f 0x3c4e5858e5d1189 0x277a78ac3110891))))))))) (q (q (q (q (q (q (q (q (w 0x32278bc9ed0d1e 0x3b2445f4f1980f2 0x81c42b4f1b9d8e 0x31c0d880c2840f) (w 0x252410488788363 0x3c7e29786c69e3b 0x19ea790c42713f1 0x373233dc8fd1306)) (q (w 0x86c74e4dcd830a 0x11b455084669d3b 0x136c2dc8c5c9e47 0x21ea62ec5b70b6a) (w 0x86c0aa4f25840e 0x344c39b4f2781ee 0x3af675e88be8e6f 0x6ea794c0450019))) (q (q (w 0x293429c4f2b8436 0x338a796c4cd093e 0x224a671c6a30d3e 0x3af675e820303ee) (w 0x2332797c5e70b65 0x552798c96f03ee 0x1ed25a4c1591692 0x302799c8e703ee)) (q (w 0x28439e4f35808e 0x25bc34989709e6f 0x1c60388a009e73 0x1f3e3e786931009) (w 0x119a500ce5b0045 0x1a4c4444ca39946 0x3cf62138a009e77 0x278279fc69712ad)))) (q (q (q (w 0x22224f0c0230d2e 0x12f45d14f418d2a 0x32f4264845b08c6 0x3d0e213802288c7) (w 0x3d0a7a2c6970045 0x1b446a14f478d2e 0x3d2e34b896e9e93 0x3d36248849502b5)) (q (w 0x22727a7c2e71b05 0x300a7a8c9790b9e 0xaac1954f538106 0x3d5621580228657) (w 0x3d5e07380e90d99 0x3d6610582091091 0x215a7adc52108cd 0x36d66da889d0402))) (q (q (w 0x25b27aec04708fd 0x133a7afc8cb03ee 0x139475c4f61813a 0x369e6d38e2c89cb) (w 0x1322716c4a31761 0x321a51dc46d1476 0x2e32643c00b0322 0x2f52278cb9109e2)) (q (w 0x347c12a82c516ce 0x15e46514b678bb6 0x189c62b4b8d8ae6 0x15ec5c646278e9a) (w 0x2e366928c108e9b 0x2d64649824319a5 0x2c9c3904b5988ee 0x2e462518ba6964f))))) (q (q (q (q (w 0x1ab25eac4a7190d 0x2b7422084bd06fe 0xdc2608ca3519a6 0x41460243719216) (w 0xb640158270990f 0x1abc323849d160a 0x12ec220402b8caa 0x19dc33d4c93946a)) (q (w 0x19ee0ff88488cef 0x347e0fd82051095 0x21ba692c09f03c1 0x331c121467b8cf6) (w 0xafc0404eb98c32 0x133215fc0c1018e 0x335c4fb4f638b4e 0x323672c8c8c93ef))) (q (q (w 0x194c32082891c21 0x272c23342899ad2 0x5741af81029c23 0x347c33d410382ae) (w 0x23fe47f892e8cf7 0x154268fc3951111 0x212a019c033005e 0x1682425c1f303d2)) (q (w 0x28243f88f6582ea 0x220c73288c69ecf 0x7dc4b84e659d9a 0x7dc4b34ecd936e) (w 0x3dae10588649ed3 0x233a7b4cf691189 0x7a44514f6d9d9a 0x79445f4f6f918a)))) (q (q (q (w 0x21ba7b8c89d10f6 0x8244444f7383de 0xc440644f7592e2 0x24ac7a14f77808a) (w 0x39d408489fe9ef3 0x3dae7b589b69ef7 0x217a7bec6e718cd 0x3d667ac8883040a)) (q (w 0x390a7b4cf691341 0x10740114e43870e 0x3e0604888049eff 0xe5a7c1c2fb10c5) (w 0x1b0a1cbc76f0f56 0x88c3084f858c72 0x3dce0f48f729f0f 0x302e0fb8c0b18ed))) (q (q (w 0x26da7c4c47514a5 0xf8c59b4f759eea 0x22940f488c6966f 0x72a75ecebd12d2) (w 0xc2459a4aaf955e 0x3dc08f81569f17 0x1dae22d876a9f1b 0x228a7c7c3990e85)) (q (w 0x2ff27c8c9670406 0x25a27c9c3e319f2 0x2a7a792cf591e4a 0x292c4b94f958af2) (w 0x28160b58a049497 0x3e5e4ac868d12b5 0x3dcc43881fb1125 0x15f43084f719ee2)))))) (q (q (q (q (q (w 0x22cc0f489789f33 0x3c7e2918f1e9f37 0x23b2670ce5919c1 0x9b4324426584ca) (w 0xa941ed426d88fa 0x23b671a8610854b 0x18427cec1450375 0x7fc4264217842e)) (q (w 0x7dc46a4f9f9126 0x7dc45d4fa1937a 0x38dc76b4fa3926e 0x212e4258f9e9daf) (w 0x28de51b8b5b1075 0x2d6e1e68b5b0705 0xb9c041825d05c9 0x1e8c21d81cf06f2))) (q (q (w 0x168a7cfc7bf0eea 0x107c4694fa58fe2 0x36ce5588db29f4f 0xdc673083711175) (w 0x15ec3f78e591c59 0x304e609853c9cc3 0x1c5c373828f1b25 0x59c32e82c10e22)) (q (w 0x15027d4ce81050e 0x2ec47d44ab5956a 0x176c5758625153e 0x189637185e90bda) (w 0x3a04388865d153d 0x189637186250af6 0x26544668bed1279 0x39845dd860895d7)))) (q (q (q (w 0x255c1938aea9f53 0x2c6f24aeb927a 0x3eae54a86069bcb 0x133423f8de50951) (w 0x28246e24de5899e 0x106c0104dc58396 0x18245e185fa9f5b 0x3ec604481ce9f5f)) (q (w 0xef27d9c0770379 0x27f46be4fb586c2 0x20c5704fb794ae 0x14467b84cd0fee) (w 0x1d046624ae189b6 0x6843084cc582c6 0x4c43cb4cf78c1e 0x3ee606f81c28f2f))) (q (q (w 0x4d27ddc1630399 0x1f0a7dec0050016 0x1f0a7dfc50f01ae 0x301228ec51d019a) (w 0x1bbc63347c389f6 0x32841608bf49f83 0xb7c3a781ca8583 0x4fc06681ca9f87)) (q (w 0x26c0f040cd820e 0x82c4348179020f 0x234c0f18203115e 0x2443e94fc583ee) (w 0x6bc0604fc7812a 0x28443258e06835f 0x27c40108fc98d4e 0x35dc50d86750f76))))) (q (q (q (q (w 0xb9c03d8a2914c6 0x5541c380c70182 0x25744a189cf02ae 0xd843994fcb8b7e) (w 0x30418a81ad14de 0x3f2c4f980c709b2 0x6be0d78b8b02aa 0x6bc5c5c69113d5)) (q (w 0x5f43e989ad007e 0x3f147e381e102f6 0x10a4212842b124e 0x80c457820b10d2) (w 0x7dc4698209111a 0x2e2c49341af83c6 0x3f2e79a8d129f8b 0x11c23384bb0999))) (q (q (w 0x3f227e6c9cf0182 0x298c51487bb0cea 0x51c38a89f10722 0x14a406280c105ce) (w 0x3f2c37c89f31f9a 0x367c0de81bb0b72 0x1094215895d1f8a 0x1f4c4cd807702f6)) (q (w 0x46c09081251f8e 0x21a42148943035e 0x82c469888d115e 0x273c0fb82090406) (w 0x2dd453741af83c6 0x28a62068409035a 0x25d25bac691124d 0x25d27e2c1af083e)))) (q (q (q (w 0xc445374fc7883a 0x51407f80bf1d9e 0xc5c5c54fc98286 0x51c7744b8b92ea) (w 0x249c5c580bf008a 0x273c03b80691f8e 0x249e434888d12ea 0x27725c5c3af14dd)) (q (w 0x57c2c386470d1e 0x27ac53783af1afe 0x1ec03c83170622 0x2e2a2c3c8af034e) (w 0x161c22489dd876a 0xdc51480c100f2 0x1f4c01780350052 0x22344ba80e1124e))) (q (q (w 0x29ba014c8af10d2 0x277422484091baa 0x1244267403580f2 0x3874770852908ce) (w 0x2ec53780ff0812 0x1ec4ee80350622 0xd645789cf00f2 0x1024537831117b9)) (q (w 0xd47e481bb081a 0x28cc29f4035915e 0x74424f87711566 0x16fc0ba85879072) (w 0x15542d9899b135a 0x1f4c0af80e5023e 0x32403181b30372 0x104453789f3008a))))))) (q (q (q (q (q (q (w 0x3aa4224895d0812 0x27740178083020a 0x29bc07f88508fa7 0x1f4e3e980b30622) (w 0x1e42068f9d1d9d 0x22bc01480350fa6 0x7d40f5888d10d2 0x78c7e288d303e2)) (q (w 0x6ea014c1af12ea 0x10347678035982e 0x29ba3e9c30b00f2 0x21463e980ff1eee) (w 0x5540dd80451da1 0x21463e989dd10a2 0x3fc0d98f1514dd 0x3be4537492793ba))) (q (q (w 0x249c0aa80450176 0x22bc3e989dd10a2 0x234c0fa81eb10d2 0x6bc4ba81e3083e) (w 0x2ec0aa47d38052 0x21460d681a70892 0x249e05b8de10999 0x58406280830b0d)) (q (w 0x26b44cd81170aba 0x11c0a98d650a9e 0x7142dc8d9d0192 0xee44f88c17139e) (w 0xc2c03c840d1d9e 0x10644ae841b1286 0x6a46cc8a6e8b0f 0x249a514c9dd0812)))) (q (q (q (w 0x5540ac81c5008e 0x11241888a6f01fe 0x161c4ee88511452 0x7d40f58869115e) (w 0x6bc4ba81e3139e 0x25d47d387d30052 0x7c47d34029835e 0x6bc4ba8029111a)) (q (w 0xa430789ba8053 0x10745ba41af83c6 0x1f4e0b081d08b0f 0x32b42c3c58713d5) (w 0xa44dd81e3045a 0x21a40f68fa690a3 0x3e9a428c88d10a2 0x68418b886903ce))) (q (q (w 0x184430785eb115e 0x26ec0f18a7b139e 0x161e2c388510052 0x16340ff8c3110d1) (w 0x273c2f88a9f115e 0x161c4ba80291376 0x7cc74288d290a3 0x273c0ff88af0bd6)) (q (w 0x161c4ba80291376 0x10ac5ba492790d2 0x2a0c45781e911a6 0x25d401489bb139e) (w 0x3a4a4eec9270b0e 0x250c173864b0722 0x130421486ad0d4e 0xfdc2c789f117ee))))) (q (q (q (q (w 0x27cc0f186110aaa 0x22bc0f488d310a2 0x26ec4ee89eb1506 0x161c4ba89cf0052) (w 0x32143834851924e 0x322493c7bb1422 0x6ba0a6c1bd029a 0x124452741af90a2)) (q (w 0x273c2f58851842e 0x7bc46980291376 0x7ec457820510d2 0x161c4ba81af111a) (w 0x26ec0f788d31c46 0x223410288690052 0xa62c38975035e 0x6be03b817b0379))) (q (q (w 0x1b7a2c3c775039d 0x1a544f246df904e 0x1dc43cf8e70915f 0x277613b8c909377) (w 0x14fa514c0d112cd 0x7b443d4a4d949a 0x9ae135864894df 0x1e4a53dc6d11779)) (q (w 0x1e4a5bac32702c6 0x1fa422a4b8b864e 0x2f7627085a4977b 0x2352642c35d0e65) (w 0x1fc42d24c9181de 0x3666215822e995b 0x32f26eacabb1ca1 0x197467a4d5d9aba)))) (q (q (q (w 0x1ab45fa86af0d06 0x33d4352870c99eb 0x158c53a85d48e1b 0x3a043018ac08bab) (w 0x6047dc85b28c07 0xe161c2842c94eb 0x39c20b800b0585 0x43449742c38672)) (q (w 0xac41e7441790f6 0x165447f42b98572 0x304e1938c1291ff 0xdea749c4271281) (w 0x108c0114ea9864e 0x3ba634281669da3 0x31826c7c6851b1d 0x318632f8adf0c2e))) (q (q (w 0x3be60ba8cad14ad 0x243418c730331 0x328471b800f001a 0x318431586f10582) (w 0x1f3a78acc671f82 0x3e76007800d0012 0x1c443428dfd0de2 0x37f672c86a70e2e)) (q (w 0x197c72c86851f39 0x39647ce4fa79bfa 0x28027cecdfd0cbe 0x3e9c7ce86ad05fe) (w 0x3e9e27085a09f3b 0x109473b81950549 0x148c2118cf51c8e 0x2a7c34186a519be)))))) (q (q (q (q (q (w 0x362c6fc86031a26 0x9546fe865d1cb2 0x1bc438a835d06aa 0x2cdc79c41959f3a) (w 0x73c4fd8f031e0a 0x3bc7b88de50106 0x2cde2158a00854b 0x33d47238105054a)) (q (w 0x1ccc3018d130a46 0xe8c1ae838704aa 0x119c35286f10e2a 0x65472c865d0d06) (w 0x159c6fe8f9d122e 0xd7412d870d142e 0x19747ce86f10e2a 0x14d20cace591bfa))) (q (q (w 0xa961b1824d09ea 0x22920cacf150329 0xd8e4b489511206 0x14d67758dc5129d) (w 0x2aa2301c693136d 0x3dea386c10903de 0x384c1514cdf83de 0x1842578cf58942)) (q (w 0xf347b285a5055a 0x20843a887f507a2 0xab60ba86bb1046 0x31a3fac1ef17bd) (w 0x230a04bc097007e 0x2af655e80ad084a 0x2af44b284191f59 0x1040938a86957b)))) (q (q (q (w 0x2a1e2df86048083 0xefa6f2c2cf1da1 0x55a387c70f06c2 0x32406381a7005e) (w 0xbc0634dfd807e 0x39de0da80c89c27 0x1272775c28f0191 0x108c0104f15806e)) (q (w 0x387e1ae8e1e8043 0x1c5a75bc3b11d6d 0x28b27bdc7111f6a 0x85454e4f9d9aee) (w 0x133c2518c369f5b 0x16346184c37899a 0x1a1e12a86869863 0x1c62684c2811a11))) (q (q (w 0x87c70d47199aee 0xb9c3258a149c37 0x1c6250ac6ad0d4e 0x1bc46fc84c10d4a) (w 0xdfc26747199b16 0x8405e4df98c86 0x1b041ec85b28043 0x16a40748502817b)) (q (w 0x2c3419e45a98a46 0x1b1c14785210d52 0x1b8c32f8e4915be 0x1c9433485a2867b) (w 0x394437f8ce68d83 0x1fdc3d181171ae2 0x13843f983c31566 0x1bfe0e788ba8787))))) (q (q (q (q (w 0x1f362ab855b0f99 0x3ed63db882d17f5 0x2cf2384c6d10e11 0x9fc00a82b306a2) (w 0x50421d80cd027e 0xbdc7c7427f839e 0xd4621c843705e6 0x2cf626984d51591)) (q (w 0x133426784911bc1 0x26ac55f85a29f1f 0x23427dcc5b90bb6 0x5440254fc1883e) (w 0x133c14580b5004e 0x184438b849d0c8e 0x9e2c5865908de 0x10da025c1e91205))) (q (q (w 0x4c43ef40b584fe 0x3dbc4b34131825e 0x9fe7c7861082a3 0x22aa145c60f013a) (w 0x231224ec9e90b8a 0x115622a853f131a 0x3dbe4af83911291 0x3f16308858d1a91)) (q (w 0x22ac4f281e9151d 0x25c44f488cf13ce 0x1b32547c6951352 0x18e40f4833115c2) (w 0x27a44678805001e 0xc3c34589a912e2 0x1a5472d84c91ac2 0x2a74547880b161e)))) (q (q (q (w 0x2a0c77b8fc505ce 0x1d54308858f1862 0x26c01180930132 0x202e7e284cd0516) (w 0x202c547c317161d 0xa450f428b8516 0x256a405c94311a6 0x25a2570c9ab02ea)) (q (w 0x31f41e54ec79d8e 0x199263ec7ab107e 0x2ab47284ef7952e 0x3f1e0868fc58a7e) (w 0x3f267288aa71af9 0xa9a7e6c09d15b9 0x1c617280710576 0x14fc2a0850d09d5))) (q (q (w 0xb9645780228577 0x2b744cd450d8856 0x295c5238083115f 0x3f3e28688d30052) (w 0x1c27e8c68d13c9 0x1abc35684cf0072 0xe62138309013a 0x1c67e889eb05ca)) (q (w 0x2cc27e9c6950045 0xe4444689f11aee 0x22364e78387071e 0x27c2457c117115d) (w 0xe4444689f31d56 0x29e457f83e5139f 0x234c0148eff115e 0x2fd44f849f38a1a)))))))) (q (q (q (q (q (q (q (w 0x145c4f84fd58722 0x20944f8c64b0ca6 0xf7c12e877b0c82 0x3f546be843706f2) (w 0x27ec508879f0f6e 0x273445781cf0ee2 0x14344698029120a 0xb9c17b82f31dfe)) (q (w 0x27ce30b89eb13e6 0xa46c189cf0875 0x11a415d899a939f 0xde412e864919a6) (w 0x13343f084a3111a 0x72c4d6816d1246 0x27ec47b87e31f9e 0x22bc0148905130e))) (q (q (w 0x1d0a446c50d11a6 0xddc1ef87a11f86 0xbcc7ea8239086e 0x1edc3b289cf05ce) (w 0x21477f88af111a 0x27344c389f3010e 0x14344698029120a 0x1902446c61713d6)) (q (w 0xb7c0e648af93e2 0x22bc77f49ad8226 0xbcc1ef877b104a 0x273421d8d7d086e) (w 0xa43b28617120a 0x20967ea8efe8ef7 0x1d0c3ba89ad1f3d 0x1dec17983df106e)))) (q (q (q (w 0x1d94412843b086e 0xa448289cd130e 0x109c4a1850d11a6 0x3bfc669899a8053) (w 0xa43db89fb1016 0x20c16e82e105c6 0x3f4c2138943111a 0x2574286861713ca)) (q (w 0x1c44348fd113d6 0xdd41e384368053 0xb92038c27704fa 0xa60148975083a) (w 0x202170c7410871 0x3843c0406380c6 0xf1e10d8df085c7 0x3e22286c21b00fd))) (q (q (w 0xe3c6c2474188b6 0xe3c0f782188ef7 0x56424c8b9a8f03 0x5fc0dd480b82aa) (w 0x21a611380c8904b 0x223608b8ab5143d 0x3b1a457cc410a79 0x3c6c44188c703de)) (q (w 0x250e5148964920b 0x26ca4aeceef1371 0x1b9c75649659ebe 0x163c38b49758746) (w 0x43429f4987875a 0x17f24d6c55f1337 0x3bdc5fe45fd8a5e 0x183c48e8a9e939b))))) (q (q (q (q (w 0x273e72c86111546 0xf347b286b50f65 0x1dbc3d58ad5107e 0x27962df8a5702ea) (w 0x11dc27e812f0aa5 0x27ce2f18dc893e3 0x3932514c65f1bfd 0x2c343044b9b8606)) (q (w 0x178c6284c4188ce 0x372626d888c9b0b 0x32226f8c55d0c09 0x18226ffc45d09da) (w 0x18a411f4ec78afa 0x1ba427986c6847f 0x3bde76f8ae88c53 0x346277fcf2f1d79))) (q (q (w 0x3d342644f1b8d0a 0x136c4064f4d870e 0xc441da8448901b 0x22fc0f388569f13) (w 0x1b0a7e1c84b113a 0xe9c0ca4fcf8dc6 0x89e1138f889fa3 0x6ba59dc4611675)) (q (w 0x8a414541af841e 0x1dee0f7877a8517 0x1a2a232c4651bfd 0x39645d1468b9cb2) (w 0x312e6798c4a9747 0x331211bc2370f15 0x187c684478b83d2 0x331610d8dfc8c3f)))) (q (q (q (w 0x1cd2679c0051ded 0xd941524d098d06 0x37f62278fbe854b 0x139222ac53708a9) (w 0x86c6cf44e5889e 0x3bde10d8fca9bff 0x1d02161c3570585 0xecc38c474188be)) (q (w 0x94e129833c8e33 0xb8604482ed05c1 0xcf61da83af0011 0x14f27c4c4690a81) (w 0x15741c04fbf9a06 0x10142008e369f97 0x1ccc2608dca8803 0x1ca46a585b2880b))) (q (q (w 0x290c11e47298e56 0x290e5b088ba8e57 0x10dc5b0ca891be1 0x11aa7eac8bf118e) (w 0x3642a046318c62 0x145c19680010c62 0x1d0c3e288290f2a 0xd141f982470e96)) (q (w 0x280c21b843b04ee 0x27ec3cf87b71ce2 0x145e1c881170ee2 0xc666c803115b9) (w 0x2d3a199c40b0665 0x3c744a8463189c2 0x7f478588828f8b 0x3c2e07988949053)))))) (q (q (q (q (q (w 0x29622d0cca70b41 0x7121cbc3e5072e 0x65e0cd819700ca 0x329e27e83370d99) (w 0x25da78ec0690335 0x290c46a4fa19f42 0x3dbe7b7892c9487 0x25044b9839113d9)) (q (w 0x3f663a781cc9faf 0x31aa7edc52b0df5 0x35f27eec053058a 0xf9466f4fdf8722) (w 0x3f8e08f8f269fc3 0x2bdc44d83f712c1 0x244e375891295ef 0x16da0cbc197037d))) (q (q (w 0x18ea68ec5b51a3a 0xf9448f463b85b6 0x14646a48610923f 0x129c6e64d499bc6) (w 0x30c10d8bf29b9b 0x10a452d40c3818a 0x378e72c8e1a97e7 0x3f964b9868f12dd)) (q (w 0x3f9e49e81171199 0xf526bdcd771af5 0x7fc42f43d58a52 0x36d66da88a512d2) (w 0x3dc27f4c5830a9d 0x55a7f5c1e311f6 0x29da7f6c03f0426 0x1b1a7f7c0e901ce)))) (q (q (q (w 0x3d6e37580f31eb6 0x38dc0078cb50331 0x3d6c00688950012 0x17415582368333) (w 0x235265ac3cd0796 0xd327adc871073a 0x3424233434d890e 0x10744824ff19a26)) (q (w 0x1d546188de09fe7 0x20927faca0b0c22 0xfc690482581ee 0x2ffe5ff87249fef) (w 0x35e266eccdd1b81 0x3d0a6bcc65307aa 0x1a842fc4ff98d22 0x1c0c21a864b05ce))) (q (q (w 0x17e62138fd2886b 0x33545e146a1919e 0x2bcc34a80230976 0x148c2978f849787) (w 0x1a2c5e18467197a 0x2eec4678af3153e 0x28d42804bc39196 0x1465dd852300a2)) (q (w 0x2dc2280c57b193d 0xfbc5858607152a 0x33562118b10952b 0x33542708a951179) (w 0x140644985011186 0x22f251bc327146d 0x140446a8a3719aa 0x2eec46285b900a2))))) (q (q (q (q (w 0x234c45d85eb1126 0x2a7c46b86a11786 0xfdc70045019196 0x140628088d0952b) (w 0x230c11584e1184d 0x22fc0288c9f0c22 0x2d1438284350aaa 0x2eec46286a11176)) (q (w 0x210c50888450f7e 0x23542dc88d30706 0x235c2808bc31af2 0x290a028c8cb153e) (w 0x138450644358832 0x10d454a80509187 0x35e446a8a37117a 0x22ec5e188d30a02))) (q (q (w 0x235c5dd88c50d42 0x232c2f58893153e 0xeb475740519bf6 0x140634b8ed0886b) (w 0x22b2469c68f1f05 0x38ac1f18af90d1e 0x384434789c2941b 0x17a62f685e9153e)) (q (w 0x221c21f81651f49 0x23344d388a9132a 0x3ee43f8843e952b 0x22b44cc89ab1116) (w 0x85c54a868f11a2 0x133c7c7849f08da 0x16e404e8a0b1862 0x117c4fc85db0be2)))) (q (q (q (w 0x314c749443f8bd2 0x2afc7dc87f70eea 0x78c4fc85db0be2 0x11b44cc84910c22) (w 0x3cec44347f18bd2 0x2f0e2118f02968b 0x8c6ed83071b31 0x2a7c24986af1cb6)) (q (w 0x4ec2f889cf1cb2 0x1fc421588d0984f 0x309e24f8c2713f2 0x272c3f88fad11a1) (w 0x10e41f18bc28fe3 0x8c2d187f70f7e 0x3c1c7828f3902ca 0x1abc6fd82e71cb6))) (q (q (w 0x8ac10a8a9f0926 0x1fc44e78e5903c6 0x17c42dc8c27168a 0x1932613c49f0bb6) (w 0x193672c8a9f08da 0x2d1266ac699184d 0x1fc666a849f0fe2 0x314c50684211279)) (q (w 0x1fdc3df87750872 0x3f940b288d30b46 0x221c7428c2b119a 0x1a3c4d388a9132a) (w 0x176c2f885b90fe2 0x78c236843f093e 0x17a422f84910c22 0x10ac54a47f199aa))))))) (q (q (q (q (q (q (w 0x309c09d89f90d1e 0x33542f4846d0fe2 0x176c2f885b9093e 0x3f5c48185168fe3) (w 0x15945a28c2b1fca 0x109c4f68941156e 0x2acc3db89eb15be 0x1dc44fd84e11422)) (q (w 0x234455f8c030b42 0x272448089ab1332 0x17c42dc871b115a 0x11b424084690bb6) (w 0x133405380830926 0x18440f189f90fe2 0x145e2f4845f0922 0x3f94469839115fd))) (q (q (w 0x3f9c55b8efd1856 0x2b7c21389df127a 0x23340b285a115ea 0x1a3c4d388a9132a) (w 0x29c30881e30a2e 0x11b424984910106 0x17a421f84cd08be 0x176c2f885b913f2)) (q (w 0x8a21fc7f108d2 0x357c3578e5b05ba 0x30fc32684cd0a6e 0x32f221fc43f0fe2) (w 0x10fe21f85db0bda 0x25c449f8b5d13cd 0x145e1c88a1488bf 0xd7e0ae835f02ad)))) (q (q (q (w 0x226a2f4c1e90875 0x2a7a326c1651616 0x19344a747f192da 0x79c455464d9cba) (w 0x18c06348d390ca 0x27ae61a81ca80c7 0x2a7a506c68516f1 0x1b8c5eb4a158cb2)) (q (w 0x2bd62c78b30952b 0x339a585c5651f69 0x20743d58b7116be 0x25dc73a888e96bb) (w 0x22041c7896696bf 0x24bc0f98852984f 0x259c0f9885c986b 0x31e663c893499ab))) (q (q (w 0x366646881e91159 0x376e46a856510e1 0x3d423587890eb1 0x5042898347007a) (w 0x1dc406c875f027e 0xf62b281cf1a02 0x1dc400c875f0281 0x42410c81cf007a)) (q (w 0x2a1a00cc3950aca 0x1b45ac403d8aaa 0x36650b8a35099e 0x18121a3c3611909) (w 0x1ff421c8437069a 0x1dbc4fd87670f6e 0x2b5c303434d87c6 0x119a289c4e101a2))))) (q (q (q (q (w 0xd7476b4607850e 0x14c5168a951d02 0x32160f180c495af 0x340627785770a9d) (w 0xd62700c4730055 0x12ec51a43598be6 0x397634187351c23 0x13e45cc8d4504e1)) (q (w 0x191c58282d90882 0x119c2398655161a 0x3b02138cacb1cba 0x3a9438a4d459c9e) (w 0x3a060fd88a49cbb 0x3a9649b8793118d 0x239a757c48b0a39 0x2eb2760c11f0252))) (q (q (w 0x13e467d4bad8bd6 0x30c66188bba9dfb 0x125a56bcfdd15ad 0x1b8c7ce8a2d1762) (w 0x13614c804c892f 0x25cc43381f311a1 0x30d661a88ba9f07 0x25b442b8e1b14dd)) (q (w 0x21244308e1a94df 0x296c53781ef03e6 0xf0c7b248619f86 0x1b446734a6f89c2) (w 0x25409081e099cf 0x3e764c880229f0b 0x1fd44444fa5884e 0x3c2a7dcc997119e)))) (q (q (q (w 0x2f243314ab19562 0x21ac318886c9793 0x3354462463190ba 0x219c04488d099ab) (w 0x2cce0178b329e17 0x222a202c6e30809 0x3fee4688ae10fea 0x2c3a7fec653120d)) (q (w 0x3ff67fe8fff884e 0x400620d84291209 0x28227fecffd1e79 0x269a801cd7d13fa) (w 0x24ae34b88cd1256 0x11e45298d411901 0x10a44b2803f0132 0x2fca529c1e30836))) (q (q (w 0xe846954bf38836 0x40423885928743 0x99c02083a90076 0x25941d08b690012) (w 0xfc52984291d7a 0x106c0f18bf30132 0x70201dc1271ffa 0x10603e82c90982)) (q (w 0x229a01dc03b2001 0x15f46f3407d83d2 0xb2675e8f7104cf 0x1f64b6807d1195) (w 0x3af21d0c09d161d 0x11c620d83a99bce 0x130c35683a10189 0x78c2388bf70982)))))) (q (q (q (q (w 0x3dc475e8fc30516 0x3dc43aa841b00fa 0xe8620d8fc31d7a 0x26401f828b018d) (w 0x78c7fa8b1088e3 0x3af47b988a71096 0x1c72261c893085e 0x1c763f587e30f7e)) (q (w 0x183a425c68d1155 0x304a529c6111f2a 0x20243634b6989c2 0x2440f0480997c6) (w 0x26c56e4bf382f6 0x2a265448d7c9827 0x320643282fb12e1 0x350671c8e371aa1))) (q (q (w 0x28ba7b9cadd0041 0x424504465f8cbe 0x3e561078bf2945f 0x2012800c0a715b9) (w 0x2edc45550058d2a 0x1024206800e976f 0x2d5c21588d4a00f 0x402634689e696af)) (q (w 0x73c0e5808705bd 0x33761118cdca017 0x682014c4230051 0x1d54308900d8516) (w 0x6d40af42298452 0x53610d814ca01f 0x2c6a808c2d716a5 0xa41725013814a)))) (w 0xb961ca83788053 0x19963328a971f75 0xa8c340878f102d 0x547))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,164713615011425913620837435368292778909710),(16,14362787926),(17,1425454),(19,136904701649097),(20,1982578),(21,8892371093802672767158),(24,1040455773166420142),(25,118761685377159),(26,3813551096499689358700880822673548),(28,132503634829457),(29,123157584338977),(30,12987485177736650776608),(32,507612242114560930430376452250),(36,66498926925102680015872140),(37,11806208973589243486237),(38,128102769434758),(40,1013431425616298014),(41,1139547611231649980),(47,156547503123621811077211596800598703620128),(49,505132735110898818910633697416),(56,6491138615640113003696900110884896),(57,13651113095330942828587),(62,1031429878388588577),(71,4125806661722910743014263376384913609589063714),(75,6494042131851751071879),(85,11843327642267988451354),(86,14362820694),(90,239478555724302879372056982676053456799775627191435274),(94,9039999091788108751027),(97,60150553536432805996773516),(102,708186330525489717430808944659),(104,12618090910408166268950),(105,13490045063),(106,282270278373146871828672757766),(108,127008090284230),(109,8117414157133615882380),(119,9335174030106943537182),(120,3121495),(121,139102986346675),(124,14564114486),(129,534854175943384603354314457224),(131,720663361889681553),(145,716156463526002742),(149,62476231120297846563851675032787419202),(152,8855405529915917942896),(166,544759208005242478348265988236),(168,8043645194137707954209),(179,136905372827849),(187,1825580289944514897476308764278790),(193,8264983604474263158880),(197,1121530463137489065),(202,1139547611097399488),(203,4462669911486872350414054800654482),(204,5132051337499854574891833459310760),(208,132505983983792),(215,8117283551094550700171),(216,6973661979718022447240),(219,121508719665298),(233,1139547609419415733),(234,1139547610225057952),(236,117570471175457090184601610),(237,85222285762590),(238,5903674262249538740366),(254,711654513232846881),(259,7084198295981418356761),(267,123709554942097),(268,16926990841650492131713038),(275,869298093518168209),(276,1085492869622603921),(278,123709555220625),(280,1044962122311000233),(283,262473513392659557448776220682),(284,2028404386284037923462673126735878),(285,72845935015996678770720913),(286,91819019944070),(287,130304208887976),(288,98416089710726),(289,124804368777350),(291,14905419600110310195234),(292,92918531571846),(293,95117554827398),(294,99515601338502),(297,9335174031211085840553),(301,9335151504965135564988),(303,11437526291494759424041),(305,10847144907794660253702),(306,1121523314097250473),(307,123709487783969),(309,1040455772025577647),(310,1040455773166362759),(311,1040432129505370247),(312,626471111014315102174688477372),(313,16175112368),(319,1026944424930967694),(321,931039717331005828323848421448),(323,136905372541104),(324,9187564043226314096814),(325,1026944421978120337),(326,9150675063626660593879),(333,1013430876934185105),(337,277331515939561722712240250890),(338,544759813944144032382082695302),(339,102266125508746),(342,2332739577330310856679650824142879),(346,15975290227836303171598),(348,1414190210337841178),(349,846853145309220564801958363154),(351,61661120461090940959932552),(352,136905372786861),(353,299482382099009004660265329923766229303440),(356,968379483605401633),(358,86742825904327641916506138),(367,117570471193471488694116358),(368,19647258389713345988214801),(369,120960977133715),(370,11437526291493953937430),(372,122105197422654854925770786),(373,309521584070535900715809177632),(376,309521584070535900715808981017),(378,9187505493132287672477),(382,1121521666641625245),(384,213862125977699),(397,262474119626695491017844785186),(405,2312442299146564760276648040136722),(406,11289920815357093109778),(407,1121529911972389045),(409,1139544311153041589),(412,837769598330101906),(413,1089973376620331187),(414,8412584594056007590023),(415,950361788171845811),(417,52174511276858908223245567086349860904),(419,139102986379445),(422,390660774542806199975480254115423709274138),(423,14020088496554242416693),(424,7870367244415686452791706793541649),(428,1139544310683238557),(431,7969808679346279465096),(433,792349332072929274772731658272),(440,963870386419859479),(441,139103321718941),(447,100067437764751),(448,36574286124867380446691360),(449,14020088512500852293692),(450,475425196925401661345327464598),(459,601676641603635984366515249166),(464,100615918420001),(466,869296444452053046),(467,139104932995265),(468,972883083232772129),(475,132506990420141),(480,1116998273120780440),(481,859166961513258265664530341919),(483,65289410557456870878118033),(490,8892375604000712237256),(491,9335115471767922434203),(508,2515266397298923014271456770277404),(510,127008761110663),(511,6973711533059362496566),(512,1139535512979595432),(513,1468213065706496006),(514,1139547611231527100),(515,1139544860908806301),(519,67707889381477186628796509),(523,7084369463005371957271),(537,1121528812594921645),(538,1121530462734835865),(542,1094495670428213395),(543,139103657795805),(544,127008224501964),(546,963853886832238615),(547,1008905284121591904),(549,188022327369750),(554,846816880043695580120248672326),(556,14794739153262386675778),(559,96723216019022085041291296),(561,1117025214175854790),(562,1139531116678127770),(565,1468229558448218118),(568,8412728695498912964743),(587,626472924476817991813362712760),(590,1134992875118633051),(592,1486246156249423882),(603,1121523315976298665),(609,5829873750960857423900),(620,8892109854235006476430),(623,1094498968963309715),(625,1094495120471548105),(626,2332724718724998253256490438705158),(627,12470404365078758055954),(628,282280555275775397087943393298),(629,12470512453668838203410),(632,8412728725738905321619),(635,1085494516071604359),(640,1532007),(646,61661563205473305934012554),(649,284754017687192385712879280150),(651,72846488039983529633177632),(652,13557293201),(654,16617236399593237087901235419493253126),(666,86446239720617418101612566),(668,27506309415048039130251290),(669,9150598490337225998488),(678,1139547610761887925),(691,139104060121269),(696,76473745663674069051441309),(698,1121521666105204940),(707,1950076232918024206),(714,1116992773347090489),(716,9150593986187239162008),(718,13288988831),(720,27808651527870649867649038),(724,121510397894811),(726,1441249191900184608),(727,1094495670428688586),(745,2515266406971510306941989988876316),(746,168796671290074395025922142542957067337753),(756,11806208971939439173661),(757,1026944424931295389),(763,41875225666782005104206695762565955729),(764,1499243),(766,9298262518218454827164),(769,15033229408),(771,9187564041576107311280),(779,1982691),(780,1884387),(781,309521584070535900715876286496),(783,277330306866150144393750085666),(786,9335174031211086225629),(787,9298276038363789746376),(788,1139544311086096562),(792,7505115550092362133623752429551632),(797,8892371099848241635471),(798,7084252339176946802713),(806,8043618172539943247899),(807,1139547611097522349),(808,13282160193960348811304),(813,1121530463137374361),(815,136905372663977),(817,1117020816129196200),(818,37781108803955435071840270),(822,7708172341677700124820318760296474),(827,37783101318056363772248104),(829,702645114417717281),(830,1837524727892598790),(832,13429734148749316948012),(835,1139547611030061237),(836,131957301805228),(837,138554640236765),(848,12282216478),(860,1121523314298642585),(862,123709756252305),(864,940939006552453628518105317402),(868,1585388571379564576),(878,13724918087124272185396),(879,14905527722240192970804),(880,1121521666641600657),(889,9335156008563756302517),(890,9335169527061702738093),(891,1117027414004367540),(892,134706416558269),(893,1135043461982617780),(895,86444911428887246354432014),(900,37783396492986989851140125),(901,116009685147786),(902,2398324453952576544793),(903,9039881982802352586920),(908,626472924403030996824612020377),(910,849264650346164774728439889952),(915,14362796118),(916,9335156003616356540603),(917,108862859526282),(923,76473561164708135369670813),(925,14351864145614343323654),(926,14698004619),(927,14499438098204019736582),(928,118210990121095),(929,14315123789751604543522),(930,2312442300355490579888528234397714),(931,14942159955973048975366),(932,15089733908562725388294),(933,15089887040847405711394),(934,76473450457222097026097367),(935,3514655),(936,3547451),(937,1860050425496748082),(938,123709823328401),(939,163421989087055435124835434502),(943,3449113),(944,3514649),(945,3547417),(946,11806208971389213605905),(947,3416349),(948,65288746582760457151651976),(949,1008927827197239452),(950,1139544862251253964),(953,1121530462063755417),(954,3547423),(955,14499591230488700059682),(956,309514329630174494103362068497),(957,2398324453952106733582),(958,14499591248083033849922),(959,1966310),(960,2398324455051618361358),(961,3186983),(962,1094493471136882835),(964,3187015),(965,19647221500728248306376718),(966,9150404801458388541468),(968,2271877479334687806636249575604240),(969,26296202859679909463449626),(970,3186995),(971,118761685704839),(972,9298276025712023183453),(973,2892087),(975,3449143),(977,3547447),(978,2434136759790973803798492227059736),(980,3383611),(981,3416379),(984,1008906379672862737),(985,14020088509750865256508),(986,711649014735487006),(991,3547457),(992,14647165200672710262850),(993,1040451924875460755),(994,8265006138415116664865),(995,3318099),(996,2398346971400487747601),(997,14942313105852063088706),(998,123314123386405015691821122),(999,126453636219014),(1001,1288114707659669518),(1004,136905372278929),(1005,3187027),(1007,1080944184179867760),(1009,3383639),(1011,284755528881373903497283764246),(1012,3514711),(1014,702641815480746012),(1015,126458401571018),(1016,9335065932722649694272),(1018,10551929459065653248025),(1021,1116972981198831736),(1025,3514721),(1026,80273610948714),(1028,614091709883496945490031198354),(1029,564567458592767445992035500180),(1030,15237960912789815353375),(1033,277331515939561726010775109666),(1036,120960977551507),(1037,119861331779735),(1038,3416435),(1039,3383667),(1042,56826413324833400894414988),(1044,8264852999535111446559),(1045,123708817064096),(1048,138554371571884),(1049,1121528813870096557),(1052,27808651491856696255627278),(1053,11585118278274758623261),(1055,3416445),(1056,1139536065151049873),(1059,537320986753730234229943689230),(1061,10469908508),(1063,76473745650163272316977352),(1064,123708548309137),(1069,131956025942106),(1072,864777999537676319),(1076,7121235930108675588232),(1081,684627416971264024),(1087,1121528813870129327),(1094,26297162157928485549760526),(1098,1026919683100868776),(1099,6715331001493094449206),(1111,35063091916325800731099158),(1115,3579078226246335963158),(1116,1013428126947156118),(1121,36574286205931623916429337),(1129,702640713820807199),(1132,4612122915974116999197),(1133,63475320946320323218677814),(1135,819735405792378934),(1137,837749804301860922),(1139,864771402066083904),(1141,871584749912597875665628561425),(1142,8412728729038178484381),(1144,981883686357368922),(1146,1008886590141939808),(1147,3383607),(1149,123708816752797),(1151,1116998272919207993),(1153,11806208973589243494429),(1154,1008911880251703329),(1155,127558852468871),(1157,711652309847171095),(1158,1135006073687965820),(1160,74960116147105199498666038),(1161,1139544311152943261),(1163,1139547609419391129),(1164,14020088505352482938909),(1165,34760011924705551143452694),(1166,14631510217),(1167,37782916774043986778521632),(1168,13557424267),(1169,123615100291544634567647238),(1170,29319808829440772280672285),(1171,11843895192582221398072),(1172,117269494144196338226946082),(1173,569518310358178036727345963040),(1177,139104395567249),(1185,846816881224440323224990384150),(1190,8265105217604838694970),(1194,837768498281513018),(1198,8855446079355061403737),(1202,1031447472856350753),(1210,9187573055923462529205),(1219,1121523865665069209),(1222,8043744286519219970071),(1224,12885426223),(1225,10603585566),(1229,12617969311017995788313),(1230,12618469225971206258775),(1231,9298167937122211668057),(1234,846849517572517510034774736902),(1238,12618009843414642122777),(1245,10588822942266880737311),(1254,37781108803955435071840278),(1255,139104395993248),(1257,1116991675178483832),(1259,1621353595046060072),(1262,1012672734756945604285275889698),(1264,138553901564028),(1266,2535585955985303143781221217329166),(1269,27808651527870649867649046),(1272,1094501717473943699),(1273,1139543761330290893),(1275,601708682971479263127449272524),(1276,16108011694),(1277,3383583),(1278,2629919),(1279,1445673074652561430),(1280,1884334),(1281,11437373169657520209951),(1282,1022612225890252600466699935773),(1283,9150666047626010296409),(1284,10551947470165694996502),(1285,13557424273),(1286,1139543212379676845),(1287,1292568830941724704),(1288,3449209),(1289,3088705),(1290,76473745618639724729868509),(1291,14497276039),(1292,8264979067335235330075),(1293,1026940026482163865),(1294,1544752266454679566),(1295,10551929453568162258958),(1296,8486484160886587252763),(1297,2892063),(1298,3088695),(1299,1654799),(1300,136905372328105),(1301,1026944424595751069),(1302,1139547611231617208),(1303,86441553675610017862246425),(1304,118211661611159),(1305,1654855),(1306,15503909066),(1307,37783396492986988307603485),(1308,79172421369953),(1309,14430052491),(1310,1026937276897755275),(1311,1269899),(1312,14765744267),(1313,9150449851754554531870),(1314,8855419025868775497821),(1315,86441553801713007995387935),(1316,708131022280062442320593084447),(1317,8855301932278463569979),(1318,1540309143792574486),(1319,13288857745),(1320,581647),(1321,1139536065151557792),(1322,16108011627),(1323,10551947470165694996494),(1324,86441775180659589822799886),(1325,1008911880251637793),(1326,1094477525801844870),(1327,11437526296992653131814),(1328,29319808829428677921341469),(1329,11806479192865622130736),(1330,1135043461982617785),(1331,10551974489564368805902),(1332,837771247731761298),(1333,2629947),(1334,1445688469694595114),(1335,299616249518986732075724759071),(1336,8154325639884241059904),(1337,123709823656089),(1338,8117553784115227156620),(1339,1139547611231568050),(1340,19647258394216945615552526),(1341,113643639274792352479641625),(1342,1589839395187032124),(1343,9150404794861318774800),(1344,12952387614),(1345,1026944420635943057),(1346,13688047119174080364604),(1347,12987070831177367224352),(1348,13023964301730452537376),(1349,10588683330128273858582),(1350,29319845736440270149992480),(1351,106114751774865),(1352,3383643),(1353,819754099772031030),(1354,1139547611231617193),(1355,2580767),(1356,37783211917454912755327005),(1357,1134987379708313724),(1358,1139536065151107225),(1359,1139536065151606984),(1360,139102919434394),(1361,139103322202272),(1362,36574286084320138514333728),(1363,2629943),(1364,19647073926779507122053142),(1365,9298239962829606625341),(1366,2810167),(1367,16926990787607296603275286),(1368,1139531664017686696),(1369,3449175),(1370,1292580927314640918),(1371,26599578080272879938953242),(1372,3088727),(1373,2547999),(1374,14362001441),(1375,8855419025868774957083),(1376,1139536064883155144),(1377,9150593984536427307062),(1378,75263602133733207933354120),(1379,9150593972441799458873),(1380,14315123807345938333762),(1381,16980418748),(1382,29319845722916825407553568),(1383,123314123386407213708361757),(1384,18136064257745605194104854),(1385,1139547611231699122),(1386,3416411),(1387,1139547611231650008),(1388,1544785255830536218),(1389,626470808413911810642569527511),(1390,15503909006),(1391,1139547611231748312),(1392,8855419042361449373723),(1393,139104395829424),(1394,7121294492848293650486),(1395,1085494517078286505),(1396,891808394335355014),(1397,38219645775040219372098202912975749134),(1398,26599578080260235488051214),(1399,86742604520875811462660118),(1400,120960977617035),(1401,16107421726),(1402,9187564043226247004313),(1403,1135009371148263485),(1404,8486340029205837258813),(1405,132506990272655),(1406,1134992875118403645),(1407,19647110820264355939139598),(1408,9298276039463033012434),(1409,118211795427475),(1410,16174620839),(1411,1966183),(1412,8486340030308973068315),(1413,124528251295933721028591641),(1414,132505715417264),(1415,1966254),(1416,1425521),(1417,206716307021912),(1418,15033172015),(1419,15033811040),(1420,1085494518286459016),(1421,15503310983),(1422,16174096433),(1423,14429569159),(1424,14429839495),(1425,1116998273120780461),(1426,7084382987553988771984),(1427,37783211994006760236449824),(1428,37783211921949166198521888),(1429,2332704912893443004169322554933270),(1430,3039543),(1431,7969898772231695442056),(1432,1121528813870317752),(1433,1237127),(1434,132506654941360),(1435,1884319),(1436,63140865388219903370051416335550316610),(1437,1139544312495481045),(1438,14315123814493300736017),(1439,1693481561117065272),(1440,13872496542212319518776),(1441,13872496542762679066649),(1442,15436283928),(1443,16175169585),(1444,455612715245090992391564951686),(1445,601707171482019217629267410998),(1446,1116998267818156087),(1447,13651153631026661179442),(1448,571996609764109550677930729494),(1449,240186664156269352916145717279),(1450,19647258443765338347929626),(1451,1116994970222682142),(1452,1040450275607920774),(1453,309521584070553912365539541018),(1454,8458391268877788209022059355234330),(1455,792356585627693820366824071199),(1456,11843354684208932642848),(1457,76167713706561583562072155),(1458,14430060745),(1459,76473708765680674818171053),(1460,284753715345052498620337020950),(1461,139100838338653),(1462,1094495670428459155),(1463,139104060407989),(1464,11585073225236054728730),(1465,1103514963975757970),(1466,284752505349182113926925770781),(1467,15503794318),(1468,132506990731465),(1469,16175136817),(1470,8265123232005697019962),(1471,14832738502),(1472,139103322202328),(1473,1044962120431968425),(1474,1080959577744744497),(1475,1117015867454570701),(1476,127008022683795),(1477,284752505349182113926925770778),(1478,9150666051479267909830),(1479,118761685852310),(1480,8412728727938801524939),(1481,1094495120404332698),(1482,8412728729038447386839),(1483,7084252354570109820987),(1484,118211594215559),(1485,132506654728361),(1486,13557424287),(1487,118211594494102),(1488,15100256345),(1489,1117025214578606280),(1490,134704738697353),(1491,1026944424662982860),(1492,7084401006900703273116),(1493,118211594076295),(1494,1026944423521673373),(1495,8412701704141543784598),(1496,1121521666642092236),(1497,66497856833787026402918545),(1498,120410617782426),(1499,104577839258251313914986555),(1500,9298280542513911234761),(1501,1026944424931451080),(1502,15827824379233628250182),(1503,123709554942103),(1504,1026944424864309452),(1505,15436472378),(1506,963853891262038105),(1507,132506990387373),(1508,9150634525732052992160),(1509,133605831155925),(1510,108862054187147),(1511,1094495120471548054),(1512,133605831188693),(1513,1094498968963555482),(1514,1089991520709730443),(1515,136905573990569),(1516,80274080784414),(1517,720662261773983880),(1518,12765664862997775466522),(1519,10551929440923711389721),(1520,27808651491856696322809878),(1521,851282596369686674),(1522,309504657042854804172140847118),(1523,123709823656081),(1524,1292566082363932698),(1525,1121520016703504534),(1526,26296202859679909463449614),(1527,11806479192865420607517),(1528,6973648470568407777420),(1529,5903674262249538723979),(1530,136905372786864),(1531,1026944424662892697),(1532,13873036977466138624049),(1533,931027632500050764523907579929),(1534,10551803340134145040406),(1535,37782916774041237999403034),(1536,711654513233231905),(1537,10551947455322220896270),(1538,127008023134358),(1539,12765709902292852490266),(1540,891808394939449488),(1541,240188176272918688670088126495),(1542,29319845736440270149648410),(1543,32039338462675541940060166),(1544,8892371099301371895990),(1545,127008022716561),(1546,64382089016960390979043464),(1547,55919313131750608111542412),(1548,16926990841650492131721238),(1549,26599578134303431016497166),(1550,1085494518957400233),(1551,5903674262249203130504),(1552,15237528569424879747159),(1553,111063963394187),(1554,55616491349509745386070151),(1555,8043645190834743615543),(1556,14698029195),(1557,1139536065151377561),(1558,14020088509750529499195),(1559,981904030141407378),(1560,8412728729038446862481),(1561,123709554942105),(1562,7084369466307731963937),(1563,1040456872946729102),(1564,557125611892137604671543001222),(1565,1094495120471548039),(1566,1121528812594897041),(1567,1654919),(1568,72846193360509895997751472),(1569,990891984317841462),(1570,15101296673),(1571,15101296729),(1572,12214255663),(1573,126458200129675),(1574,1581110),(1575,136904298954967),(1576,9335169527061703000269),(1577,10551929453568162258970),(1578,6490985149463174725240367836741664),(1579,138554640236747),(1580,2515308503280075497729613917339700),(1581,10588976081698453446681),(1582,542278793642921171429886263318),(1583,100067302621214),(1584,9335174030110903435433),(1585,1121523315976364201),(1586,127008761045127),(1587,1121530463808970968),(1588,76473745632148873740386504),(1589,1139547611231781084),(1590,76473081513328474905436314),(1591,1121523315305160857),(1592,1711502556964552764),(1593,136904701657289),(1594,616561847416868611005405929655),(1595,12765561280205473407007),(1596,8043618185727237677083),(1597,11584848044703789326362),(1598,126035128903319903525101618),(1599,1008893188419747873),(1600,864770300876505137),(1601,1121530461929537689),(1602,792713258540826657),(1603,127008023134231),(1604,9335079442422691332250),(1605,73752592536779443454320793),(1606,1135044011469996236),(1607,1697892797673570336),(1608,9335137963375833579550),(1609,127008425853143),(1610,132506990272685),(1611,98416425255046),(1612,8966135548799832473746),(1613,9150598488137263218840),(1614,9335151509363786260680),(1615,127008090284242),(1616,136905372827879),(1617,76473708761179824573808840),(1618,123709555220633),(1619,1094498968694907027),(1620,11585118263981107462170),(1621,1094498968963571890),(1622,1292583126337929242),(1623,11584848044704326213661),(1624,126458535788749),(1625,86441553801710807428620317),(1626,52174349017582079009859655311515041832),(1627,73450582456316567458594962),(1628,8523413684433464967302),(1629,15906480270),(1630,14631403718),(1631,1049465722005831884),(1632,1163339),(1633,138554640236748),(1634,65288488220254285113467015),(1635,15503450247),(1636,940939013525403965817992208413),(1637,4612172457219889520669),(1638,9187573055923462799573),(1639,127000640020519),(1640,127008157278374),(1641,127008761372838),(1642,8043645194136902647841),(1643,8523422700980582056135),(1644,8523413693779313803398),(1645,123709823361169),(1646,1026944424528289937),(1647,2398346975798534291481),(1648,1135044011470151901),(1649,4464621020978478514208),(1650,72846488039968136470396960),(1651,916113412467674390415538610231),(1652,299616249518986732073845473305),(1653,1540347076943732758),(1654,11437499272096421175334),(1655,1067474072664383642),(1656,626470506182420867191395434640),(1657,108863329386635),(1658,32039338462682140754927626),(1659,132506252083360),(1660,1292568831210225696),(1661,118211594018951),(1662,284744042757759830836367278102),(1663,7626953570371634206016490371997718),(1664,1094492921246458006),(1665,849303339624973870246088081440),(1666,277331515939597768003812868140),(1667,76472675437228434505547921),(1668,1139543211641512124),(1669,86749319432977109074837529),(1670,67706930240854047609593887),(1671,29319845722916825340444701),(1672,127558852731046),(1673,1139536064882999453),(1674,8080642293663725174896),(1675,963870386017198219),(1676,1139543212715376813),(1677,9150548933144977547322),(1678,8929210537655118545042),(1679,684613670927802423),(1680,53199119357155448965939336),(1681,8929206035155875692742),(1682,720663361889681547),(1683,1085494518957547718),(1684,1085494518957662409),(1685,55617266144289887205113992),(1686,76472675473257231524511897),(1687,132506721984657),(1688,76473524235186243397812378),(1689,1139544311555875029),(1690,1044962120432017577),(1691,1139544311555596466),(1692,138554640228553),(1693,846853145309220565352855535686),(1694,138554639982734),(1695,8412584596254762442891),(1696,75264524642111064458494120),(1697,37783211944482009621430304),(1698,8892371099849449701553),(1699,14905428604010761609222),(1700,623990696873566398271783665809),(1701,1139540462862295195),(1702,1135043461982617789),(1703,1396214294534086678),(1704,1121528813870399654),(1705,63475173277808086433841299),(1706,11585118260682304167978),(1707,8412728726835464216729),(1708,123709823656093),(1709,777500098112323837167787278395),(1710,76473081513331774044455116),(1711,1049465171377447046),(1712,132506654679185),(1713,1035947225669755014),(1714,1026942225773822109),(1715,5050916748228279694503531184914461),(1716,75264524642109965081100456),(1717,1139544862318362829),(1718,136901546647641),(1719,1026944423790117017),(1720,12617969311018801094687),(1721,132504641413265),(1722,7563957791726800871560),(1723,1121521666105114777),(1724,623997044361412295409798979784),(1725,9187523509178924015769),(1726,11806479192865622130720),(1727,75263159357832243644145800),(1728,8855274911783164182555),(1729,11806479192865622065184),(1730,9335169527061702992077),(1731,1139547610493149365),(1732,1139544860908806325),(1733,1139547609687875765),(1734,9150404799260976144438),(1735,1139543211641249949),(1736,132502963724429),(1737,73450656238788712510881960),(1738,9298167906338033598497),(1739,1121520016703463627),(1740,8855148809891133005857),(1741,9298276039463032750258),(1742,133055739748507),(1743,48362678168397189192204428),(1744,1085497268139040913),(1745,616566985867709920896671506464),(1746,810742502202261534),(1747,76473561092630749182853276),(1748,864790096045736000),(1749,10551785325185745502233),(1750,130306826453197),(1751,76473745663674071132086487),(1752,1139544862318100653),(1753,76473745663681218024734920),(1754,1008911880117420065),(1755,995415378779332754),(1756,65289410570967669760229511),(1757,127008291610829),(1758,139104395583661),(1759,127558852821207),(1760,1026944424528674976),(1761,132506990256273),(1762,86445058993852977741291542),(1763,14698463371),(1764,63774047033422727061168142),(1765,1139547611231781052),(1766,1026941124986773643),(1767,103375185313602399407587400),(1768,1121529912375025817),(1769,1139544862251032757),(1770,10588949044705781800982),(1771,15503802569),(1772,819750800968704143),(1773,9150296712869919252510),(1774,1622031),(1775,103373709511025554413051926),(1776,1026942225639629000),(1777,132506251927705),(1778,12549759015),(1779,15101263905),(1780,517249969341432039186687935647780430217282),(1781,1121529913046376658),(1782,120410617364573),(1783,1121528813870309581),(1784,12987052816778924843040),(1785,65289410719586457463455889),(1786,1117015867252736089),(1787,1121528814205984944),(1788,8560329705973257519281),(1789,15436333086),(1790,2028471242300489109506482273075206),(1791,47455983803686217311174796),(1792,8892371093803612315830),(1793,1008923974476578905),(1794,7121294485151041167390),(1795,113643491624268673533354039),(1796,626464157735231702525732356240),(1797,8892199937224012447774),(1798,34760233285634986286137366),(1799,119860257472650),(1800,127008425828557),(1801,6493974572909001244807),(1802,896308694488260742),(1803,7121262966551994310710),(1804,123709756276893),(1805,125359426347161),(1806,65288783476248604570755208),(1807,136904768463029),(1808,96217066496030),(1809,123709823377553),(1810,614088687900872197106937569428),(1811,1008925627905581208),(1812,11745288327),(1813,131956831895610),(1814,9187505493132153921739),(1815,846818694760842776950768074774),(1816,138554640236685),(1817,139104395591853),(1818,8412728729038313152669),(1819,124806650757288),(1820,1026919682631073959),(1821,9298249016208954138736),(1822,9150566931049000927325),(1823,1099011914909573335),(1824,990912328102273181),(1825,114857140314784724117061689),(1826,1094502817254269082),(1827,8412710711340798935190),(1828,1139547611231748280),(1829,120406858768467),(1830,132506654736553),(1831,132506654875817),(1832,11437499272096421175318),(1833,132506721984685),(1834,1121521114201645228),(1835,98967590600810),(1836,1974501),(1837,1884207),(1838,75264635376617605148655798),(1839,3039519),(1840,9187564042676491477209),(1841,1035908187906162735),(1842,1008893188151312417),(1843,1035926881885814886),(1844,8966144560948835467414),(1845,1094502817254269129),(1846,869293696008462448),(1847,139103322177693),(1848,11437373169657520111647),(1849,8154420235271450837128),(1850,11806208974138932191257),(1851,66799645508284469707153544),(1852,131956428595296),(1853,16107962464),(1854,710595718614070529746301829142),(1855,2398328957001978265617),(1856,8264843959344669401113),(1857,9150688561780017922200),(1858,123708548309145),(1859,74960116241692341310070841),(1860,1080962878159519856),(1861,111829881506892948957519927),(1862,1135026959979126877),(1863,708167595791306957865349406752),(1864,122408351372412926619615298),(1865,131953140301878),(1866,123315045737123898500644930),(1867,10847144907794660253719),(1868,123617129618052973334986786),(1869,12766061180315008196639),(1870,56825306493165181198278795),(1871,15503335559),(1872,139104395698349),(1873,950361788373188787),(1874,4543710409148386094868209466605594),(1875,56826044448500371395133588),(1876,11437499272096353927190),(1877,1139547611097522381),(1878,1121530463808970936),(1879,16617236399591422518548664261655207942),(1880,1121529912375124149),(1881,8412728728487684472985),(1882,139103321694361),(1883,1121529913448865973),(1884,124805241258122),(1885,1855545173246181408),(1886,1008911880251736097),(1887,7018560508610361091499881717309471),(1888,7932964726946336424000),(1889,10551974491763392094230),(1890,788208557455392865),(1891,123709823836313),(1892,711652310518341665),(1893,131956832206944),(1894,1008911876761067551),(1895,869295894763380881),(1896,1531950),(1897,8043649714780571410522),(1898,15503384711),(1899,76473745663674068514472104),(1900,284753715345052498618726211606),(1901,1085494518420791472),(1902,8892371094903123878033),(1903,13288743051),(1904,66498041368780108440174737),(1905,708167595791243854139286085654),(1906,1022435325195247754),(1907,127008291610763),(1908,1139547611097276589),(1909,6826056503580221866120),(1910,1040455771018895529),(1911,8855401009271242760281),(1912,9297870667660967288857),(1913,8855148809893817745441),(1914,67706967192906584519057504),(1915,626466576804288482805405565068),(1916,27506087995559712257204238),(1917,8486484144393913065499),(1918,1094495120403849351),(1919,626465367804920604102992543777),(1920,16913318012),(1921,15436562490),(1922,15436316700),(1923,15436824666),(1924,648576623611994127),(1925,8855148803294063091727),(1926,123709555220637),(1927,9150666047630171045977),(1928,9150593984536695742522),(1929,981871590654828571),(1930,8560262138231797121159),(1931,136355549855864),(1932,6494033124652764766344),(1933,139104395952301),(1934,8043618172539877081231),(1935,133605495578802),(1936,16108011703),(1937,76472970792329436978536602),(1938,1008911879848984609),(1939,55616380669045303061651592),(1940,68915413320603656676008073),(1941,56825306493165181198278796),(1942,5239285192883954139162),(1943,1139531116342124698),(1944,8486367051903113371681),(1945,58034269170230913495998497),(1946,7416311777693990502540),(1947,14698274955),(1948,15436611648),(1949,10201391128),(1950,1884343),(1951,126456319918127),(1952,10200932376),(1953,1499182),(1954,1425511),(1955,1499239),(1956,309521584070576447957808676896),(1957,126456722620463),(1958,7453389913426467389497),(1959,11806713413031996907552),(1960,9298023790046486437952),(1961,10552181674938504306717),(1962,1302574),(1963,133605830647955),(1964,1008889889078911009),(1965,9150296712868308394014),(1966,69521130730605173451858054),(1967,1031429878388105249),(1968,13288988817),(1969,121510733439118),(1970,12765561280206010277919),(1971,27808651527885493341773846),(1972,8265123235304366096417),(1973,1008885488482263073),(1974,1008911880251326497),(1975,9150449853955188408377),(1976,864778000343957537),(1977,127005807984726),(1978,1008911879848673313),(1979,7121204408760111603852),(1980,55312968343251016309014559),(1981,75264192533143952200892568),(1982,9187573055923462799541),(1983,1581102),(1984,5866722220709424185450),(1985,8855301933380123099169),(1986,5903674260600472608903),(1987,123709554925713),(1988,1540340479806816278),(1989,1085494517279613073),(1990,65289927079803932852248712),(1991,125359158403214),(1992,8043645193034236903457),(1993,19647221536757595215470614),(1994,716158662482206859),(1995,16107651130),(1996,123709487841433),(1997,9298023790048297885727),(1998,12886327360),(1999,8782716688776668839248514517295126),(2000,9150593972440189042721),(2001,8264961087019841667105),(2002,12886401088),(2003,12765664863547799822362),(2004,75264524637607467851407560),(2005,11621863147636018077725),(2006,1139536065151099033),(2007,623994625882480176606483972252),(2008,10551749296938616537105),(2009,66496823744058005491163275),(2010,124528251295934270784405529),(2011,309512515282083774287235506190),(2012,86446092020561844801904666),(2013,10551803340134145040398),(2014,963857191877664907),(2015,42041297796418856933272514776873041942),(2016,131954348261406),(2017,864778000343892001),(2018,284752808613717738307371589654),(2019,284752808613717738307371589657),(2020,309519768837001462063827255318),(2021,36574286124867380379582496),(2022,127008022847633),(2023,1139547611231699154),(2024,139104932995288),(2025,1425515),(2026,37222278495847171376844260680000602142),(2027,9150666030035837517881),(2028,1932061834408574990),(2029,1135043461982658740),(2030,1139547611231649965),(2031,96718677800160054364004384),(2032,37781330205429360616488985),(2033,64986551913254707258335368),(2034,131956831944768),(2035,8486322015906839584791),(2036,1121514518809354390),(2037,8301958176656629891105),(2038,65287861012938631364616327),(2039,1139547611231117459),(2040,76473450448206100000374941),(2041,1008902534402867233),(2042,8412728703745720000657),(2043,435807185773817442327222927495),(2044,1499249),(2045,5801363423756554793225886947270721),(2046,16711606407),(2047,1966263),(2048,127008022847647),(2049,309512515282083774287235506198),(2050,80273610948655),(2051,8412584596254762442899),(2052,16643981425),(2053,7890565457472423925014783756255249),(2054,72846193360510446088691857),(2055,547234786147519752868272906376),(2056,1967609152768158539089066319929359),(2057,15503581319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc02a807519e9 0x2b540d183cf0b46 0x266a02ac7670f56 0x2acc52640758aca) (w 0x171c59e41a38ee2 0x2e0a157c3e5159a 0x12c415142938526 0x247c2d182b100c2)) (q (w 0xa8e6c187b71522 0x2e8a158c22b1add 0x1d9e22d85658d06 0x22223c7c5dd0c19) (w 0x23fc67248178bf2 0x183c18381e310f6 0x1a34011888b1db6 0x12ec25e88170d2a))) (q (q (w 0x22245a28a350946 0x15ec4478ba70aaa 0x1efc2d64817910a 0x168c33a87f70d5a) (w 0xf942e28ccb02d6 0x266e20c88fe8b5b 0x21d2280c501110d 0x21846be4a4d8d2e)) (q (w 0xe443d88ff10e2 0x1a5c011841d0856 0x30b25c1c8790f7e 0x1074304887b0b72) (w 0x2e0c42286970046 0x21e44438891102e 0x75c0994b838a02 0x30ec6e086c701c6)))) (q (q (q (w 0x22142ec84f9179e 0x281441e4c2d902e 0x19d443783ef1232 0x140443c8ba30bd6) (w 0x1b3c61688810b72 0x2e0c36880290c12 0x221440b888f1122 0x1e1451d88728a03)) (q (w 0xa450b850110e7 0x224440b8b830da2 0x3d1c4434501911e 0x21cc5dc45018a02) (w 0x2fbc0b289fe940b 0x110c0eb887b10e2 0x1c541c3810503c6 0x1824291852f17d6))) (q (q (w 0x8ba0b2c8170c22 0x2934221c307173a 0x3ebc6cb84cd0172 0x2204437816508ce) (w 0x285c5028fa90bd6 0x221c28086090c22 0x5964488817110a 0x594280c47701b1)) (q (w 0x176c6494165902e 0x285c439486f8c12 0x22140b28609153e 0x10fc3044873902e) (w 0x28160b2881713ff 0x285e0b288171701 0x205c0b2888515b5 0x5964398a17140a))))) (q (q (q (q (w 0x2b7a439c6911115 0x2222502cad7142a 0x17c43064a158d1a 0x285650a888a8c1b) (w 0x390c6be416582ca 0x3a6c2664a1787ca 0x10ac7a08874949b 0x16ec2de8ac890eb)) (q (w 0x1016202802895b7 0x293e233846d149d 0x21d644188751d91 0x17942f0857513ed) (w 0x2ee665580289707 0x2502616c3b106d1 0x3572655c88b021a 0x4345b44ccb8bb6))) (q (q (w 0x33d620f88ce96d3 0x1ce26aec10902c9 0x133239cc5ed0d06 0x16ca69ecd3d0c4e) (w 0x3adc30b4d6f8bb6 0x365e20d86530512 0xa246cb8d450d5d 0x136c5f54d458ca6)) (q (w 0x79c5f48fba97d7 0x21e26cbc08902c6 0x10644ac4e438212 0x1b3636680289d37) (w 0x198c249c49308c5 0x37e66fc86ae8cc7 0xf32764c41f1175 0xa2191c3e70646)))) (q (q (q (w 0x357422243e794ee 0x74e2ba81d2888b 0x25c453bc68d12e5 0x3d1e2f68cca9abb) (w 0x78c03e8ff51f85 0x3af47b886910046 0x40561848cf69f5f 0x3df61608f7d1a81)) (q (w 0x1d5280bc6111d79 0xea42c68fc300a2 0xea67b88ebd00a3 0x40660f4884b1b31) (w 0xea480c8faf12e5 0x1460288f708753 0x1f43aa900d1bcd 0x3f0c75e83a91ee2))) (q (q (w 0x2b5441f86c080fb 0x1b0651480228753 0x105e0868875082d 0x4243ac87510f5) (w 0x22f27d7c8e70416 0x298e45f88d714c6 0x21227fdcffb12e5 0x21c2424c84d03de)) (q (w 0x816424820503e6 0x32d2424c1751951 0x32a613e83270712 0xa227cc4f90051) (w 0x1b9c01443318662 0x1bb637680288dcf 0xa2375c6eb0051 0x1b0c01446c58d8a)))))) (q (q (q (q (q (w 0x1b1e36380288d87 0x1bda365c6cb0051 0x297401446f78d66 0x185e359861694bb) (w 0x141a35fc6bf0051 0x1b8c01445078d66 0x1ba637480288dc7 0xa2277c4ef0051)) (q (w 0x1acc28244f389e6 0x142635985088a0b 0xa227fc4ff0051 0x1acc19d44fd89fa) (w 0x1b9637280288677 0xa219bc3370051 0x2e4c0144335866a 0x2dce3598b729727))) (q (q (w 0xa25e9cbd30051 0x31ac0144b019602 0xcbe197802898d7 0x348a59dcb3b0051) (w 0x33340144cb58d66 0x348e6998028999b 0xa25e8cbd10051 0x356c0144d339b5e)) (q (w 0x31463598c509ab7 0xa25e5cbcb0051 0x138c01447858f0a 0x10f621e802889c7) (w 0xa265bccb70051 0x2d2c0144d319a62 0x1be635986f89697 0xa26cec6b31b39)))) (q (q (q (w 0x366c0144ad395a6 0x30ee61d80289b37 0x1bd26d7ce3f0051 0x1acc71d46f58d66) (w 0x372e6e580289c77 0xa269bcd370051 0x32640144e3f9c92 0x391672280289933)) (q (w 0xa2724ce690051 0x14c0144e699cd6 0x28b6516802880a7 0xa22b8c5710051) (w 0x1acc1464b6d96da 0x137e26f8028851b 0x2d9a6c2c6b31b09 0x1acc5ea4b678d66))) (q (q (w 0x39ae7ab802897ab 0xa22d7c5af0051 0x364c01449f793ee 0x3d5e7e780289b27) (w 0xa256fcadf0051 0x36cc01446258c4a 0x3ac675880289b67 0xa2129c2530051)) (q (w 0x2f40144eb79d6e 0x25d64ba8028817b 0xa24f9c6b313e5 0x27c401446298c52) (w 0x37ae6f5802893e3 0xa268ec6b31a39 0x3fbc0144fcf9fba 0x3b5e76b80289fbb))))) (q (q (q (q (w 0xa2199c3330051 0x2a5401449139226 0x329e6538028952b 0xa20ccc1990051) (w 0x9c40144397872e 0xd661ac802884e3 0x35e224bc4970051 0x202401446b38d66)) (q (w 0x2b5e56b80289013 0xa25e7cbcf0051 0x39740144d019a02 0x397677e80289af3) (w 0xa277ecf1f0051 0x2e0c0144a05940a 0x3c7e7be80289707 0x215a014cdd10051))) (q (q (w 0x30c43aa4a7f94fe 0x3746525895a9863 0xf3a103c209040d 0x5ac2e283ef0cda) (w 0x20ee7d5883a8cdb 0x1edc7bec8f71ca1 0x1ccc34186f29f57 0x26ba12cc2590e6a)) (q (w 0x70a379c9a10aba 0x216c4d440fd81fa 0x36c0cd81c090b7 0x24fc34689409fdf) (w 0x40661158444a01b 0x233a80dc49f1415 0x316a80ec8ab03d6 0x24ba62dcbdf09c2)))) (q (q (q (w 0x17b45c3501f883e 0x407e80f88baa043 0x1662626cc4d125d 0xc1c144459988b6) (w 0x7ac764502397ea 0x409e4208852a04b 0x21a2814c04510d1 0x11449d8d7700f6)) (q (w 0x40ae1dc844915ca 0x40ac0af81b310d1 0x7ac44c8ae5008a 0xee4224841f1176) (w 0x82480f502b83c6 0x79480f502d83e2 0x24dc2f8889903f6 0x24da817c877205a))) (q (q (w 0x80c0ff9027a04e 0x79c81350319276 0x24bc764893b03d6 0x40c68179027a062) (w 0x24dc0fa820b203d 0x407e81888990be2 0x2fcc1e380f711bd 0x2fcc60f812297e7)) (q (w 0x2fce49d8d13008e 0x3e1409081ab078d 0x6ae49d8d1317e6 0x78406080770245) (w 0x6ae07c81aa97e7 0x6ac60fcfa31899 0x22642f8901f10a6 0x6ae0f1902f2062))))))) (q (q (q (q (q (q (w 0x313649d8841183d 0x554399828f0e1d 0x69c0d681231fda 0x3045f98077112e) (w 0x1c3e04d841f018e 0x225c6838d2d1525 0x3134387803f008a 0x2262387c1ab03c6)) (q (w 0x24da387c70f204e 0x107c49782091c46 0x313638788770356 0x313445d81f11885) (w 0x6ac0f1870f10ee 0x24dc6ab86128e1f 0x22ec0f681f510ee 0x214c0d581e31276))) (q (q (w 0x310a309c41f0e1e 0x184c626c92f0416 0x1c3c42981ab03c6 0x22641008c428c27) (w 0x6ac38788530c26 0x409449b41ab83c6 0x184e3488f548403 0x78c30882011131)) (q (w 0x385c064420181f2 0x21dc6188d488e1f 0x6ac0f488bb03f6 0x24dc0ff885303c6) (w 0x2264100892f0406 0x403c30542019276 0x48c60f4d0797ee 0x24ba6a4c1e302aa)))) (q (q (q (w 0x69c70b8bf31f46 0x1dc6838d4901fe 0x24ec06080c700f6 0x3e8a5f9c20103c6) (w 0x112446f892f1f0a 0x78c0d981a701ee 0x237a6a4c20100ee 0x237a04ac091012a)) (q (w 0x355e03480e1005e 0x388e0f180f902bd 0x24bc7f6ca831f45 0x403e100893b1c2e) (w 0x32403d8d071a91 0x388c10081e31276 0x80407f900e9a0f 0x388c07b80951a0e))) (q (q (w 0x1b1a5f9c20117e6 0xd745494d0781ce 0x3e1446f4d49851e 0x48c0ab80f7034e) (w 0x80403b80f903c6 0x1e41d2892f1fda 0xe965f982011276 0x2b9405f8d570375)) (q (w 0x78c1d783b51c2e 0x3226abc1450402 0xbf47958b231a92 0x48c46f8fa301c2) (w 0x51410081e31276 0x2fcc1d28d57125e 0x78c060802f0126 0xe940604b23874a))))) (q (q (q (q (w 0x3bac1df4d4983c6 0x352404a8fa305fa 0xe945f9893b085e 0x2c8c0ab80f706be) (w 0x25610080f903c6 0xd7c04a870f125d 0x78c07c83a51646 0x237c0358040812b)) (q (w 0x6ec08080f708ce 0x10610081e31276 0x3e8c35686131281 0x1041628ae5125e) (w 0x26c7d140418402 0x3cac204806b925e 0x8040208a9301fe 0x1b1c29786fa8083))) (q (q (w 0x20b43f18a911d7e 0x236c0108ac30e0a 0x54c1d785b90a9e 0x11240e28935070e) (w 0x3a40c080e715ca 0x237c49780f701c2 0x225c03488bb1f46 0x251c0f189450082)) (q (w 0xfc02382010356 0x25405880b7008a 0x104815806a8083 0x2a0c04a80b7126e) (w 0x802020c2011276 0x3aca035c93b1506 0xb1602385eb00f6 0x1b1c1b28bf11525)))) (q (q (q (w 0x3c4068436597c6 0x1c544a289110706 0x24d46db83650df2 0x6bc03b85b91aca) (w 0x494091811b0042 0x4140a481470286 0x24bc7d1889703c2 0x24ec1ee8ae507fe)) (q (w 0x8040d5894703c6 0x254022803f008e 0x3c603589370082 0x7840a18e9d0245) (w 0xfc10081e3112e 0x307c0788041012a 0x7d4621404180d6 0x214c0f1841f1176))) (q (q (w 0x214c0f18c4d0082 0x3a142f5406b8082 0x24bc61a820b126e 0x10442982011276) (w 0x17bc158409580d6 0x24dc0fa8ec881e3 0x214c49d806b01e2 0x10604a82010082)) (q (w 0x379a014c58f0051 0x40b449b406b81f2 0x1ae020887700d6 0x315204ac0f91f0d) (w 0x23b46ac40f180d6 0x1a5c4874123844a 0x3e4280893d0846 0x51e73f8ed08287)))))) (q (q (q (q (q (w 0x50e45d814306e2 0x1edc0418a911499 0x50c49680f11f6e 0x24d430882111176) (w 0x16e42f885dd128e 0x3e404a885300d6 0x182204ac8ff125e 0x3c3404a40f181f2)) (q (w 0x243a04ac0f901e2 0x1a3c4a040f198be 0x19d448f4143927a 0xa1c0b3892d05ce) (w 0x1a5c48780950846 0x251c30485b90bd6 0x89410f892f1cde 0x24f407c806b1276))) (q (q (w 0x52607c86110286 0x28ac10f80270129 0x52407c893b0c22 0x24ec70d80948293) (w 0xbfc7a38b16812b 0x25c20d7c62b0d5a 0x36d434a89e70a2e 0xbfc5bc80231a26)) (q (w 0x1b3c356830f061a 0x6bc2ff86e30c56 0x80673486a6835f 0x2c5c7e583911f39) (w 0xa1c7e989e6850f 0xaf46da87310d9e 0x1a14187830d05fe 0x1ab42ed85e70b72)))) (q (q (q (w 0x804342836b0042 0x346434282571582 0x197435842018d0a 0x372c2f182bd18d2) (w 0x1a1412b82011f9e 0x95c7748ac08403 0x3a8437a42879e36 0xa1e100828706cb)) (q (w 0x1bd21d2cdc31b69 0x2de47a543bf882a 0x1cc4374820b08ce 0x2de434b89b487ff) (w 0x1a5c431451788ce 0x145c1ff846716f2 0x1a1439886e904ae 0xc3417f802306ca))) (q (q (w 0x38cc34287350bea 0xede34283b6861b 0x24cc1db830d1b69 0x24742f68466861b) (w 0x1cc4374830d0c22 0xa1c34282570e6a 0x1a145e3836503c6 0x226c1018950861b)) (q (w 0x78c0ea43ff9292 0xc341d383a48a2f 0x19746d043a58d0a 0x184c6898d8e8c27) (w 0x3d52309c68504ae 0x35dc7e8462b8d2a 0x21d4358cd8f0bea 0xe9c1d282570412))))) (q (q (q (q (w 0x59c68946f9861a 0x225e31589708e1f 0xe943098a5b0df2 0x3d6237cc30d074e) (w 0x184c37c89690d62 0xc341d38257074a 0xe9612b830d0a2e 0x1a1412b870f1b1d)) (q (w 0x36f450043bf877e 0x145c5bc8ff08a2f 0x10541df835904ae 0x249445e43bf8d0a) (w 0x226c4a78951129a 0x2aa28bc36b0042 0x25640b5890307c6 0x184e4d488ab12e2))) (q (q (w 0x1c1a358cc950045 0x396c76846f98c96 0x2f0c011470f92ae 0x1ac2387c70f0d2e) (w 0x10e2358c6850d2e 0x2dc43d487b7168e 0x3bec454896f07c6 0xefc1d286850d62)) (q (w 0xe963878287076e 0x1c0a1b1cac706c5 0x193c1b243b7991e 0xe441db4365874a) (w 0x372c0d78ba2874b 0xa1c39883650ed6 0x1a1471982bd0e6a 0xaf621f81af877e)))) (q (q (q (w 0xaf412b8a0d153d 0x6be3428d19035e 0xfb412bc67f0e49 0x11ac3e8877d0eee) (w 0xaf613d8485004a 0xd961bb8e9706e9 0x273c4da842b1e61 0x2b8c6bb43b783c6)) (q (w 0xe3c4ef88871fa2 0xeda1dfc9c30722 0x109c49e43b7885e 0x3f121dfc3bf090b) (w 0x10ac4ab8aeb14a2 0x4345148e671b16 0x3d5c213893d035e 0x221c4ca8521077e))) (q (q (w 0x6846bb85750c0e 0xedc30c89c315c6 0x27647e885551fa6 0x42421588cc877f) (w 0x394418e8d368c0f 0x3f4c30c860706ee 0x362c242895713b2 0x23dc40186050b72)) (q (w 0x155421d87b70f7a 0x399c17383b71fa2 0x25bc1df82ff0606 0x181e4ec8fd3074e) (w 0xe9c4b7838f0909 0x12164ec8fd30efe 0x255c2098efb17b9 0x269c4ca8db3093e)))))))) (q (q (q (q (q (q (q (w 0x162c3f78d8b0e72 0x2ec4730857b0b0a 0x1edc4da8a91087e 0x270c242843b0c0e) (w 0x1bc417383b71fa2 0xefc17f83031cce 0x3f4c3bf83a712de 0x104c39b43b793b2)) (q (w 0x255c4d38a611152 0x1c644da86831962 0x163c2c88d770b06 0x399c37883b7110e) (w 0xefc173830305fe 0xe9c7e8896f0aaa 0x27647e9877f1386 0xefe349893c876f))) (q (q (w 0x133433180b30d5d 0xd7c58c80e10376 0x12a40078d7f123a 0x179c00586850e5a) (w 0x35cc2fa804701ee 0x159c00740b39a26 0x1a9c0b3830f1c4a 0x35cc0598b790d5a)) (q (w 0x296c4b28d1303c6 0x3c62059c90501ee 0x124c6974167861e 0xc5c1398ff1166a) (w 0x3a139c411074e 0x121640583af076a 0x3dc0dd80e11596 0xc341398e6500fe)))) (q (q (q (w 0x106c1d384110356 0x17cc2f385f50166 0x229a059c00b03c6 0x9ce4d988cb03d6) (w 0xc5c233804710d1 0x161653786c68927 0x39445084191136 0x2c0038c97023e)) (q (w 0x1212303c3a71162 0x177c451860701f6 0x16e404084930a5e 0xc5c57146078016) (w 0x10642c285168c9f 0x121464b811f157a 0x14bc2ef89a1137a 0x124c0f580fb0a46))) (q (q (w 0x1c2dc88290c0e 0x31fc327808104e6 0xe9c186800b03c6 0x2cc75e841b0356) (w 0x157428986c68b0b 0x47c55e84190a2e 0x12144628105192e 0x3ec291852f0bbe)) (q (w 0x231c44981fd0926 0x193c04085851922 0xe9c0d5830d04e6 0x2cc75e8c7f0836) (w 0x16e40f180070016 0xcf401f815e8167 0xebc1da800c81f7 0x57c2058f28890b))))) (q (q (q (q (w 0x3ec3da84850892 0x18a07dc5290a62 0x3ec2338493008e 0x9cc05988c703fa) (w 0x78c63f864f062e 0x106c0d583a7061a 0xa640af40639d7a 0x102c0d086a9001a)) (q (w 0x1214224872d036e 0x23d40f587ec81f7 0x124c7098e728343 0x3ec04081a1007e) (w 0x6ac18680631052 0x106c1d383170c9e 0x78c75e8c7f04e6 0xcf480240638166))) (q (q (w 0xc5c20e84490046 0x23d40fa80108103 0x2418984488023 0x6ec07f8011067a) (w 0x78c0cd808100fe 0x10442fa85e70166 0xe9c18680630832 0x4e2008c41b0356)) (q (w 0x3407f880b1476 0x121407d84670626 0x2cc0f18011000a 0xc3403185f50be6) (w 0x3620d81ab074e 0x17cc2338b351cb5 0xc5c20e80230bea 0x34008c0631cca)))) (q (q (q (w 0x1dc04c8f32801b 0x2cc0f18d0d018e 0x296c482804700c6 0x2041848f9c8103) (w 0x23d2040ca5b03ee 0x1dc0ab819b8252 0x60c78e41a1836a 0x3fc1af81bb0252)) (q (w 0x3bdc18a84470826 0x59c2f381a11a1a 0x2040f18905008e 0x17d4059846714b6) (w 0x60e00680630be6 0x159c09c86a51e29 0x111c3b4835f1c3a 0x11c0b380b3062a))) (q (q (w 0x23d20b3c1e300c6 0x6d403b8157005e 0x60c0b38d0d018e 0x204482804703c6) (w 0x17d4059846714b6 0x59e00680630be6 0x59c5868309162d 0x3452d84670102)) (q (w 0x3603185f50be6 0x8a040cbd9018d 0x20418481679326 0x78c52d8905008e) (w 0x17d400684670166 0x2ba2040c0630be6 0xebc70e8043092a 0x119c18383171c16)))))) (q (q (q (q (q (w 0x112419e87b48307 0x24740c140fb81f6 0x440d5830d01f6 0x20420d83a70822) (w 0x2cc0f1800d08ce 0x18c2fa85e70be6 0x3d7c2088aca801b 0x36031800d1366)) (q (w 0x460028cd71971 0x26e4031c41d1621 0x71c2f8800d120a 0x226c53788b08103) (w 0x144c44040b39146 0x155405981e510f2 0x30040f1822d03aa 0x20a420d81ab088a))) (q (q (w 0x71c7b88419157a 0x71c41485db0b72 0x22140f288a68167 0x3ec6e080b281f7) (w 0x71c0f188290bda 0x2cc0f880808167 0x1074011800d10e6 0x71c05985f1120a)) (q (w 0x21c420f88748103 0x17c420f800c8167 0x3f043488a8081f7 0x190207dc08101f6) (w 0x185431a896f0cb2 0x9744b68e0d08ce 0xe3c61388ff027a 0xc9c1b58e5106f6)))) (q (q (q (w 0x250c1048e2e827b 0x18cc63989b48307 0x138474585410c2a 0x37d44d989a108ce) (w 0x1fa440e81830abe 0x105c09e87a10f3a 0x1aa09ecabd06d6 0x1f1409e81838852)) (q (w 0x17cc2f385f50166 0x17c407d89050102 0x3ec21289048103 0x81a040c5f10102) (w 0x21d44b68969149e 0x17d42f985f1120a 0x26cc52740b38102 0x21d40598f590412))) (q (q (w 0x17d404080fb120a 0x3a02040c5f10be6 0x18f44b440b38412 0x215a059c8750166) (w 0x21ec3f881f910a2 0x2040598f71113a 0x345c03281e081f7 0xdac04d82bf0182)) (q (w 0x22140fd88a680cb 0x184424c8064827b 0x19ec0598f7103c6 0x85c5d38f710306) (w 0x3ec33d813d153e 0x2047b880b30bda 0x2060fe88c680cb 0x2ce2708ad901a1))))) (q (q (q (q (w 0x392207dcd6f1dfd 0x32dc5dc8e6b01c6 0x24dc4cd8380827b 0x286c2ba8ba7128a) (w 0x36bc367806b0aaa 0x2ed430c893b027a 0x138c27c85b30b72 0x13e45e98bb508ce)) (q (w 0x2ed20c1c93b0c32 0x2c042ec8dad07ae 0x2ee427c857b174e 0x2f46d741a19796) (w 0x2f649d813d1772 0x2ed42ba89f70305 0x2eaa0d5c93b09f2 0x22ec03581cb020a))) (q (q (w 0x18143fe818d13f6 0x6445a58c3b0aaa 0x1ac58081ab02c2 0x16e449d813d09f2) (w 0x4140e541ab97a2 0x178c4038e470eea 0x68449b81ab0c0a 0x2d2c45d8c3b0aaa)) (q (w 0x13e40358191031a 0x6362dc893b027a 0x2e6401b86450305 0x13e449d8e491c8a) (w 0x108c00881828323 0x13e45da819111be 0x24ec09e8bb9066e 0x5840c6401197a2)))) (q (q (q (w 0x30ea008c0bd0022 0x3e45e740bd81f2 0x1bc05e88df01c2 0x2f627c85af0b66) (w 0x90c082812d0dfd 0x442d584a71c92 0x24dc30288070eea 0x1554035893b172a)) (q (w 0x397404180bd0b72 0x90c0c488ba8307 0x2e4c0b08a3f039a 0x3e3c0418e5d0306) (w 0x181440387750022 0x1ac49d8b95126e 0x2f605e85b90aaa 0x4427c8c9f0c31))) (q (q (w 0xd5c19d4011817a 0x60e5428ce6817b 0x35020c6cbf50b25 0xbfc5988c6706c2) (w 0x31847bd41918606 0x6ae3cc89bc8343 0x28520f0c391086d 0x1b4459f41e5871e)) (q (w 0x2bdc5cb897883fb 0x8262348cbc840f 0x338a116cb6103c1 0x272a139c3910aba) (w 0xafe72c89c70d1a 0x20c08287d303b5 0x3f0c1588c0083b7 0x3ccc47a430d857e))))))) (q (q (q (q (q (q (w 0xf5e52d809306c3 0x1c1a205cb330269 0x124e29e84179572 0xafc51d8a3d0991) (w 0x138e3088a5a8933 0x32b2289c4270151 0x2154771853182ea 0x14c4504456790ba)) (q (w 0x161630189b48a63 0x1e5c267806d0a25 0x2522036c4c90a8a 0x1b2289c9670a62) (w 0x2d6479e406d9dbe 0x1b62a2879700da 0x102e03680e50815 0x109c2c9ce630045))) (q (q (w 0x49e072840b024e 0x49c3248ed50485 0x132a093c70b01ca 0x129c1d08e1907ae) (w 0x102e0f180050836 0x296c03b8bcd0379 0x1f40f1800507ae 0x1bc0de44cb8836)) (q (w 0x182c26545ab80ce 0x36dc281852703c6 0x31ea205c40b185e 0x26a44a788a3053e) (w 0x1eac56a85a512ce 0x132e29a864d0ede 0xf742b387c90a25 0x132c2d581c30436)))) (q (q (q (w 0x19c03784270046 0x106c26d8105093e 0x36dc3508fbd0816 0x49c21085030a4e) (w 0x33ca036c0e500da 0x49c036840b9846 0x22ac1f182cc80db 0x132e7e9897112b2)) (q (w 0x49c03684a70815 0x15040418a1c80db 0x129c23484db099a 0x2f6c52d4127815a) (w 0xe846e685dd092a 0xafc20d812703c6 0x3f4c78441279482 0x1084093440b8046))) (q (q (w 0x1b42a486a1020a 0x144e10d8fb2824f 0x58428984210a69 0x3f4c76645358396) (w 0x1fac3ba8535084e 0x30bc14d841b0a82 0x1c9c26d84690a4e 0x25ca14dcdb70a06)) (q (w 0x30bc304453583ee 0x2ad477145679b6e 0x136c21380ad0046 0x177e20d8a5b08d2) (w 0x177a2f9cb850871 0x49c14d85670842 0xdc09a86a1020a 0x49e036854901ca))))) (q (q (q (q (w 0x109c09acfd31009 0x3940368037024e 0x1b65998138806f 0x219201bc03701ca) (w 0x27d2093c8cf1f62 0x2bdc4a4429b933e 0x1a3c4d34207840e 0x157454645679356)) (q (w 0x17d610e81bc8bbf 0x1f3a301ca31006d 0x334c303c0e51666 0x185c30184a70e16) (w 0x362301c03709f2 0x32f206cc5490a8a 0x15142a48cb508c2 0x1262301c603006e))) (q (q (w 0x180c01b854909de 0x13bc06c860689df 0x2eec6174037806e 0x85474286110c1e) (w 0x36615f80e5026e 0x13be01b8545177d 0xdc2778b3301b1 0xda06cc0370852)) (q (w 0x169c6db44ef8852 0x4de59981368c07 0x15242ce85011401 0x39409b80370a8a) (w 0x128c281413789de 0x5ac2d2454588c2 0x5ae4d088a512a2 0x22ac4f385c10bbd)))) (q (q (q (w 0x167658b8fd31352 0x1c446bc8cbf0c31 0x10ac0eb85ab0b3a 0x12a42938525084a) (w 0x136c40d85090a06 0x13bc010849f01b2 0x4dc09285450c06 0x4d20ebc0e5006e)) (q (w 0x129c07285098856 0xdc09b812103ae 0xdc0ef84cc8243 0x82090c12103af) (w 0x41423485490a82 0x142401b41df89b6 0x75a284cb3301ca 0x2edc7c841d7894e))) (q (q (w 0xffc56a816b1fa6 0x77c20f84250fca 0x133c24f85ab0856 0x140c6db8527099a) (w 0x27c09b812503ae 0xdc07284db0a12 0x13bc09081e301b2 0x8c64f8e5a806f)) (q (w 0x1409c8037083a 0x15dc24c40d98836 0x4cc09c80d90a8e 0x28aa06cc41b000a) (w 0xafc69f4121857e 0x4de15f8cdc8267 0x4e466986971ccd 0x106c0048e391c6e)))))) (q (q (q (q (q (w 0x92a0b5c2bf075e 0x8c0b5806d0252 0x1b606c841b083a 0x2a720b5c2bf08cd) (w 0xafc54f41d7857e 0xffe15f8a1a83bf 0x2e9a233c2bf1581 0xafc5d844ef857e)) (q (w 0x142615f8bf68a07 0x22007c2bf001d 0xafc64e4009857e 0x151e15f85748a4b) (w 0x34ca2a4c2bf109d 0xafc6b24575857e 0x75615f81d48b3b 0x2eba2d5c2bf1aed))) (q (q (w 0xafc68945df857e 0x181e15f88948c07 0x322231ec2bf1a61 0xafc6154645857e) (w 0x193e15f8c6c8c93 0x3922331c2bf1bc1 0xafc2b8467f857e 0x1a8615f8a828ae3)) (q (w 0xbf217ac2bf05e9 0xafc65142fd857e 0x1aa615f874c8d4b 0x38b2278c2bf09e1) (w 0xafc79146b1857e 0x1c2e15f8b908dff 0x2eea387c2bf13ed 0xafc71a4719857e)))) (q (q (q (w 0x1cb615f8dc08e4f 0x96a2f5c2bf0bd5 0xafc6c9425b857e 0x1cde15f8e1a8e63) (w 0xa2a39cc2bf1f1d 0xafc7d6428b857e 0x1da615f88408e9b 0x30da3b5c2bf1015)) (q (w 0xafc3704797857e 0x1e6615f8e388dc3 0x35ea19ec2bf0679 0xafc76b47c5857e) (w 0x1fc615f8fa88fa7 0xf52405c2bf1fe1 0xafc6e643d5857e 0x210615f8ff49037))) (q (q (w 0x125a0ccc2bf0331 0xafc13f4497857e 0x1ace15f86b284ff 0x401a427c2bf1a81) (w 0xafc5d64851857e 0x8a615f822890bb 0x294a238c2bf08e1 0xafc5024873857e)) (q (w 0x225615f8c30910b 0x2e0a450c2bf1881 0xafc78f48a7857e 0x232e15f8f469177) (w 0xac2466c2bf1995 0xafc0e942b1857e 0xb1615f82c483a7 0x2f02091c2bf0245))))) (q (q (q (q (w 0xafc24248db857e 0x4f615f813c890b 0x642476c2bf1729 0x315c2664191857e) (w 0xb9608682e4857f 0x2ff2487c6cf0d8d 0x45c7c9491193fa 0x18ac4db493383d2)) (q (w 0xf9a4a1c8c71277 0x2abc49b494d89b6 0x220c72a825d0216 0xe1c4c78c7319a2) (w 0x341ea85ab02ea 0x3ab43298db11926 0x24ec4dc8fd1118e 0x14c6e584c10d1a))) (q (q (w 0x25444db89a10dc6 0x107413283bc801b 0x26dc2c884911fa6 0x1f6411982c28b23) (w 0x111c2d5852d04a6 0xf544198d6b1b66 0x1a3449d841d1372 0x1b8c38889b71fa6)) (q (w 0xf1437187110b22 0x194c73c423386ba 0x250a119c9b70466 0x16441d889691266) (w 0x119c45286590e22 0x8cc029800d0bce 0xf141c389370dc6 0x1b0c75186c4801b)))) (q (q (q (w 0x1b8c1e2800d0c32 0x4fc7578140801b 0xfbc02a42338966 0xb0e2e2866d1e26) (w 0x14021aec41d1fa5 0x14b66f783b18a8e 0x23022c8c4231fa5 0x1fa422581170856)) (q (w 0x114419386bb1042 0xf245014451889e 0x1c461c78e750fea 0x7dc62983c9086d) (w 0x280c44f873712fe 0x258c388887d1266 0x7dc7a7818c8793 0x25fc2958d391316))) (q (q (w 0x2bd47568b311c7e 0xe1c1c889890ca6 0x1e8c388887d0792 0x112c3f587bf0eea) (w 0x114431588c1022e 0x252c1ae89630a6e 0x25f20c6c5911fa6 0x7dc6dd80831df2)) (q (w 0x15f41ff897f099e 0x140423b844f089a 0x284438389888793 0xbcc3b88bf50c3e) (w 0x299c42c831f05ce 0x20c04e87810ef6 0x18b434c845311d2 0xe3c28085551fa6))))))))) (q (q (q (q (q (q (q (q (w 0x6344bd83c910fa 0xd744b185911296 0x25ec23b897f099e 0x1c2c264444b831a) (w 0x424298897d0896 0x11341e4887d03de 0x252c1ae8963089e 0x25ec28084770b22)) (q (w 0x400446043c9831a 0x3f4c0c6897b0792 0x16740c081be831b 0x6360c689828793) (w 0x260c0c686931301 0x112e2bd8500831b 0x6344c2868d1305 0x6342138930831b))) (q (q (w 0x11367e98982831b 0x38fa227c8cb0c11 0x2fd416087d3051e 0x151a228c65312ea) (w 0x114e3718ad71ad6 0x245201ec03d142d 0xb2c226418d831a 0x1c64304418d831a)) (q (w 0x14ae67c81ca889b 0x187a2c8ca0f0399 0x1b5638387050daa 0x64e2da88190325) (w 0x72a051c0a3163d 0x7b445f477b97d2 0x1fd6102887b10ae 0x316238fc83f0e3d)))) (q (q (q (w 0x16ee0c685bd0b76 0x21b2097c12f0f85 0x7c40f689bf026e 0x240a40cc8d71de2) (w 0x3f4c4f441fb83f6 0x3f7c4ad48218596 0x27bc4b9894113da 0x23dc7388f7290b3)) (q (w 0xb5c168843b0f6e 0x2a2c57f487d8106 0xb2c587489f839e 0x77610781dc9183) (w 0x21f457f8a8b143d 0x1b7459c420f822e 0x1ff454384870aae 0x16fc3b789fb107e))) (q (q (w 0x15c44f74487831a 0x16e456b8e8c8ae3 0x21f636786c48dbb 0x3172474c3dd0799) (w 0x26e429b8cab12ba 0x17ce2f98972922b 0xa32498c4771719 0x56249dc5010b06)) (q (w 0x15f410f8f8d052a 0x1f0c3bf429581ee 0x25cc6e88cde9287 0x255e468841d1297) (w 0x12c4cc8fe91fad 0x1ea43a787b718a6 0x25cc6cc8caf0f5e 0x5844ab888b083a))))) (q (q (q (q (w 0x62446880e901c2 0x256c1938181115a 0x2662025c941031e 0xb545aa496398a6) (w 0x3eec4b2c2d105ab 0x256c4688161059a 0x36640c78dd1115a 0x8c0c0818912e6)) (q (w 0x26e444a886692db 0x234477981eb03ce 0x37440f04895915a 0x3f7420e89ed12e6) (w 0x109c4a08181031e 0x1c8433583ce92f7 0x1edc4bd89ef07de 0x1dbc4fd87ab107e))) (q (q (w 0x2664367894118a6 0x2c3c4a186c7084e 0x39c070816113c6 0x256c0c488d101d2) (w 0x250e0c088ad031e 0x314a025c4270095 0x2664193811715de 0x25b420d87c31282)) (q (w 0x3840b0804b0046 0x63c4ad818911a2 0x60444a89430efe 0x9f41a1404b8312) (w 0x1efc3a88439086e 0xe540f883808313 0x15fc47689ed1372 0x26e20c7c5b90aaa)))) (q (q (q (w 0x234444a81f10bba 0x5ac0c7878484fb 0x222c36386cf0a5e 0x4b408f80e311a2) (w 0x12c2d98bb50cfe 0x10ac587412d89fe 0xd0e20e8b0e831f 0x1dd43df871112e6)) (q (w 0x23422bfc8070f46 0x18142bf867f831e 0x16cc2dc888b1dde 0x26644ad84ff0096) (w 0x2cf22bfc941025a 0x1dfa388c18d2016 0x20c2ce84cf08de 0x23446298a1f1b02))) (q (q (w 0x125c2fe87148f0b 0x36041a689730772 0x16e44e48901115a 0x6342d589b912b6) (w 0xee46be89728bfb 0x27bc023815f070e 0x3cbc2ce80f70436 0x16cc4fd87b70bfa)) (q (w 0x12c5da85ab12b6 0x4b44cc878509fe 0x250e27f804b0b66 0x25cc6aa8765048d) (w 0x1f143e5866b0cf2 0x27bc32c85571bd2 0x1ff4797859d0c0a 0x17f43d5883f0f6e)))))) (q (q (q (q (q (w 0x1e14269876f13f6 0x219c4f1877f09aa 0x26e42bf818f1286 0x16e45da89c91202) (w 0x256c27f804b0b66 0x1bf44a0812d1332 0x31c436344d3831a 0x27343b7831d107e)) (q (w 0x15fe1f7811717fa 0xcc420f8e850779 0xef6363871517ae 0x1efc20f842b0be5) (w 0xef43678723108a 0xfbc2bf88d1042e 0x140c38c88ad13de 0x2ed426985dd1ade))) (q (q (w 0x13fc02585b30b72 0x2504096899912b6 0x25cc0238ac4842f 0x3dc0fa81f710ce) (w 0x177444589b90b56 0x234444a827d0b3a 0x2ed410b81e3031e 0x85e27f804b0b66)) (q (w 0x57c0718a650d8d 0x11c07b8221078e 0x39b478c8e88877b 0x134e11083af076a) (w 0x2c3a2f9cfdb0d8d 0x17cc2048449060a 0xef4269876b01c6 0x88611080f7008e)))) (q (q (q (w 0x14fc38386370579 0x1f8c41f8a1105ca 0x200436c86db0f46 0x3f2c40387fd0ffe) (w 0x240413e83951be2 0x234408b85b91392 0x248c33e427d831a 0x314c50f853f010e)) (q (w 0x1ff43ba87e3160e 0x219c0fa88eb100e 0x120413e888b0442 0x3cbc2f0859d13de) (w 0x16cc2dc8bb51202 0x27b44ad84ff0096 0x26e44cc88d1022e 0x8860c6812d1e1e))) (q (q (w 0x2ff415eca231be1 0x26e411088ad112a 0x13fc02585b30b72 0x234408b89ed12b6) (w 0x27ba110c12d1332 0x35bc45688950afe 0x23444ad85b90bba 0xf9479789ee877b)) (q (w 0x25cc0fb822d1ba2 0x23441de89b90442 0x13fc02585b30b72 0x27b4096899912b6) (w 0x8b47978dd0825b 0x1efc4a0897310b2 0x8864f68df1100e 0x250410b818f0259))))) (q (q (q (q (w 0x108c587412d9ffe 0x2894382412d825a 0x22544e642179406 0x325c2ef43bd915a) (w 0x12c07580070016 0x3cbc6e98dd089a7 0x177e34a89e28aff 0x9f4445821d0ed5)) (q (w 0x31cc4dc8f0f13da 0x9f64cc859d0bba 0x8821dec3bd11a1 0x31cc4dc897303ee) (w 0xef42ce85dd04fa 0x16cc2dc8bb512b6 0x3ffc4a088d1022e 0x3f5c29542219332))) (q (q (w 0x15fc07d8d8112e6 0x27bc79786871ba6 0x10ac46881170442 0xcec1aa85df0046) (w 0x1dfc7ff8941017a 0x2c64b80dd063a 0x3ac0258617000e 0x2f62698999025a)) (q (w 0x7d45f68f4d1229 0x13344dc809d10ce 0x23442d3859d0bba 0x276a06ec36b0856) (w 0x1854319825d0c86 0x56c35d837b009a 0x11a42aa881d0f3e 0x223460d876f0ee2)))) (q (q (q (w 0x26e2026c117143e 0x3ae7c181f514e6 0x136c0968007009a 0x234427d899901be) (w 0x13643380e50856 0x306c2aa860912b9 0x3ee4cc888b03da 0x1341c380eb17d9)) (q (w 0x45c26d886701f6 0x13ec4cc842b11a2 0x2743cb877e809b 0x2254519888c81d7) (w 0x136c02685a701ba 0x234427d899901be 0x13d407580e50856 0x2ddc0b5404d8096))) (q (q (w 0x1dfc7b185b50946 0x12c27a804d0106 0x108c4ad404d9d26 0x109c4a0832701bb) (w 0x136587812d009a 0x3f5c639859d05c5 0x1e7c075ce510efe 0x256c1b586170f5a)) (q (w 0x3aa07dc105025a 0x256c1b586170f3a 0x1c92075c105025a 0x25cc1f2866b1bda) (w 0x256c4f18f2f13de 0x3ec1e580eb107e 0x25cc1f2812d064e 0x12c0268f2f13de))))))) (q (q (q (q (q (q (w 0x7bc7e440eb92b6 0xd6c19d40fb8212 0x3ea05ec12d017a 0x3b407b888b071e) (w 0x256c096897301d6 0xdac05e818f11a2 0x12c0268f2f13de 0x255a025cb0f083a)) (q (w 0x1d3c4b1404d9b02 0x32bc3bf87af1276 0x134445841d12e6 0x12c45688951b02) (w 0x185c193818f11a2 0x12e587895b025a 0x108c0258fff1281 0x2a5c657404b961e))) (q (q (w 0xebc744404d9d86 0x3eac48140bd876a 0x3b6109810681d7 0x183c308858d0bd5) (w 0x41e56e877e81f7 0x153a096c38f03f5 0x266408f84fd0afa 0x84e47d850883f7)) (q (w 0x8860f089fd143d 0xa2c06382c50189 0x9fe13f860e84fb 0x1d417286370031) (w 0xbd439389ed1332 0x2acc30781ed033a 0x7b40e787710f3e 0x1844109888b088a)))) (q (q (q (w 0x9fc041809d10ce 0x660c788d1161e 0xf941ce810b0a55 0x1c9c4f789ed1332) (w 0x7bc30785f105ea 0x2b844ad841b12e6 0x234400c89410842 0x222c308804b031e)) (q (w 0xb847a1401981f6 0x63c46883e501f7 0x27bc2f88fce83db 0x3a244ad8ae103da) (w 0x12c1d183ab0842 0x25cc0f1818f11a2 0x641118867044a 0x2b841ee8cde83db))) (q (q (w 0x17c437184070e66 0x8944b9821f1116 0x256c5708fe08427 0x84c4f78423058b) (w 0x25042228e7f0046 0x63c468804b03da 0x8944b9821f1116 0xe1c00c822310ce)) (q (w 0x2e14044859083db 0x2b84109c4270046 0xe1c0f683c10842 0x78c0c788d10096) (w 0x219c1128973043e 0x84a0f6c0190446 0x219c44589ed073a 0x12c0c788d115c2))))) (q (q (q (q (w 0xf741f285708427 0x2b8410980fb05c7 0x63c468804b12b6 0x8944b9821f03c6) (w 0x7b400c822310ce 0xe3c0a342138842 0x219c11289731116 0x84c4a084450446)) (q (w 0x63c4688019043e 0x1b3c62387048677 0x17c450889ed0e66 0x27bc3b883dd05c6) (w 0x2b841628a2f19be 0x25041c7833b12b6 0x222c4b981ed0426 0x640f1821f044a))) (q (q (w 0x63c468804b1356 0x26ac7bc895a83db 0x12c0c7821391a2 0xb8e210841b12e6) (w 0x8c5c28f0b0b21 0x2a456e433b91a2 0x2c0c78007084e 0x15642ea435b9e42)) (q (w 0x14c455984af0a7a 0x3fec08587711ece 0x23444d589c909c2 0xe8e0c6888b12b6) (w 0xe8c4cc813706b5 0x6742ff818f0096 0xb8c210841b03da 0x67617189ef1d6a)))) (q (q (q (w 0x7bc44586a11f05 0x25cc0c788d1033a 0x19bc607419d8836 0x7445ee8087010a) (w 0x24044ad8ae11d16 0x1c12171c1171356 0x6fc71d83fb1fae 0x20b4171817f06e6)) (q (w 0x1f8c3ba8ad5103a 0x13846b887eb0fca 0x26644f684ab0bde 0x15542be858f0a12) (w 0x234402589ab0196 0x7b40ce8941031e 0x1a84433821f01ee 0x33f20bfc21f0c22))) (q (q (w 0x219a171c95b15c2 0xe3c1718223028e 0x78c445822512e6 0x25040bf84450032) (w 0x63c46881ed033a 0x2e8406840198096 0x1dbc56a89ab1f4e 0x2afc0e587711566)) (q (w 0x63c468804b0032 0x19cc0308236828f 0x2dc41c983d107d6 0x256c17183270646) (w 0x1dbc3d588ad1392 0x27b42118abf0396 0x27ac2d285b9189e 0x72c3b78ad51356)))))) (q (q (q (q (q (w 0x23440258019157e 0xb2c0a38999031e 0xb8c20e8fd680c3 0x12c1b586fd0846) (w 0x77a0bfc18f11a2 0x313c2a5843f08e6 0x136c0bf89ed0af6 0x1860a3899900c2)) (q (w 0x1844f78cc901b9 0x2b543d588ad1356 0x2afc0e5876f107e 0x63c468804b0032) (w 0x2cc4cc4061961e 0x171430885550afa 0x79c433876913de 0x26ac03081e31de6))) (q (q (w 0x234400c8abf115a 0x3b1a030c04b031e 0x11142be8b59087e 0x18408b89990016) (w 0x2ce0c788d1000e 0x28dc41d8beb13d9 0x27bc06e85c5064e 0x45c4cc81051356)) (q (w 0x6445689f90166 0x11142be8b590096 0x18408b89990016 0x186003818f11a2) (w 0x25cc4f78d990425 0x1084025818f0836 0x2ce00c80611282 0x222c3b48f0b1e85)))) (q (q (q (w 0x23444f585a10216 0x138420d89731b32 0x3ee6e880fa81bb 0x250420d89731b32) (w 0x12c00c8abf00c2 0x42c445876910ce 0x1084059818f11a2 0x3420a3c0611282)) (q (w 0x72c3b88ab3188e 0x26ac06e85b9028e 0x366402588d1157e 0x1844a0841b12e6) (w 0x376059818f0032 0x15ec30b89310efd 0x13c20a3c0dd1332 0x266400581310bda))) (q (q (w 0x2cc030894101ba 0x3ea059c1470c12 0x234400c8abf0842 0x3764b9804b031e) (w 0xfcc3db87650e89 0x306429589fb068a 0x3f5c08b8cb31266 0x79c4e489011282)) (q (w 0x79c53980dd12e6 0x163c4cc875510ce 0x26ac06586090afa 0x234400c8abf115a) (w 0x376059804b031e 0x300c07dc3a90edd 0x2aac39c808313c6 0x163c284902113de))))) (q (q (q (q (w 0x16e455f88ad1356 0x109c7eb41318a6e 0x278c1d487b917de 0x25cc55589ef115a) (w 0x1f44688abf1356 0x17b4466843e828f 0x12c2dc8b0f028e 0x51e00c818f01ba)) (q (w 0xe1c0bfc1170a55 0x67621a87151282 0x12ec3ba8f530999 0x1b9439185fb108a) (w 0x27bc555819d0d9e 0x16e455f88ad1356 0x108c6e841ed8262 0x1b8c1c3819d0676))) (q (q (w 0x51c0f68769145a 0x25cc03e8131157e 0x6405980dd03f6 0x376025818f11a2) (w 0x11a44154131994a 0x21045874147956e 0x14240a381e710ce 0x8ac4a081310aaa)) (q (w 0x22b40fd80dd0836 0x63c4688019157e 0x252a059c0b30096 0x2c3c21389410846) (w 0x2cc1a1888b157e 0x63c00c804b11a2 0x25047eb817e8033 0xc744a640b392e6)))) (q (q (q (w 0x15544ad83cd1ae2 0x14c56b840707ba 0x29142df89ef0dc6 0x1dbc3d589ab0b72) (w 0x1d1206ec7711566 0xd1413b84db1ece 0xc7421b843b07ce 0x39c43c989730552)) (q (w 0x245c1c383b91d12 0x27244808a95145a 0x1edc3b8879f022e 0x121a098cc5313f6) (w 0x20544138681048a 0x12b46f487cb0cd2 0x155c09889ef180e 0x18142aa895d0ab6))) (q (q (w 0x2b5441f87fd01ba 0x2724629876f13f6 0x1bf44cc89b91356 0x11474440dd831a) (w 0x4c61dc815f1d62 0x3a2419886e71859 0xc44814414790a2 0x4c42d5807b028e)) (q (w 0x22b41dc8ecf01ee 0x7ac4b9888b10ce 0x78c0fb81f103ea 0x26e402580cb01ba) (w 0x23447ff89410032 0x38c2f94131831e 0x1044793815f01ca 0x87407b8227008a)))))))) (q (q (q (q (q (q (w 0x1044704414784a2 0x181454385b913de 0x7d462989fb0ffa 0x5fe49288ad10ce) (w 0x3c9c0ac8b871749 0x1bac37685f701c2 0x2144744833106d2 0x87407b817f028e)) (q (w 0x4c47878925115a 0x12c4d580191372 0x23444cc8fff1282 0x384753417f831e) (w 0x3b3c2068b490892 0x3dc003817f049e 0x3c3c49288ad043a 0x26ac00c89b90262))) (q (q (w 0x26647ff89410096 0x16ea0bfc18f11a2 0x1c143028a870692 0x27ec2418a110ffa) (w 0x314c55b87930ee2 0x14bc30186fa833b 0x324363804703cf 0x7140dd80e701d2)) (q (w 0x7d4433830b00f2 0xebc05e8851033a 0x8740bf8387076a 0x22b407b89ed1392) (w 0x26e40988f0f124a 0x250402589ab0032 0x63c46889991ffe 0x3f5c0fb819c808f)))) (q (q (q (w 0x27b44a089c912e6 0x7c41ca819c82ff 0x3c3c0bf80471116 0x27244cc813113da) (w 0x63c468804b1356 0x3ffc4a080191372 0xd2424485ba808f 0x1c143838605150e)) (q (w 0x1dc44fd8a110ffa 0x256a098c1cb1832 0xc7452e8353079a 0x1b3c24486c70b76) (w 0x1eac50887050e0e 0x2c003876f0ee2 0x27b402384fd1392 0x26ac00c89b90b7e))) (q (q (w 0x20c08340078096 0x63c4688007039a 0x12ac2504007808e 0x1d241ff8a550fae) (w 0x16c2a78c051116 0x168c08281090226 0x1dd454881cb039a 0x32c30288070ffa)) (q (w 0x63c46889ab1202 0x63402580191372 0x3fbc26283fe80b7 0x106408f821d0a9e) (w 0xe5420887351116 0x16fc00389ef1fae 0x2c02d85b9148a 0x26e40c7804b1356))))) (q (q (q (q (w 0x11c27e89410032 0x27e2003cfff13da 0x36c3318c051416 0x7d4433807b173e) (w 0x13f408f854f07fe 0x22b40f8888b008e 0x26e40c788d103d6 0x16e00381e30032)) (q (w 0x103442880bd028d 0x222c43388ad00b6 0x7c40fa81eb12e6 0x63c468800703ee) (w 0x153a003c0191372 0x1554503805b823e 0x11c27e8019000e 0x2b5425685a2800f))) (q (q (w 0x72c4f5876f09d2 0x7c42b4856d0b7e 0x47c1f3888b13de 0x15542a7810501c6) (w 0x23444d589c90196 0x14dc00c89b9031e 0x1c025804709fa 0x104466f8972817b)) (q (w 0x16e44f7805307ba 0x22b43fe8605150e 0x4240e588b713f6 0x160c02d414783e2) (w 0x1c05e81471116 0x3ffc4a0804709fa 0x63c468804b1356 0xa003c0191372)))) (q (q (q (w 0x6343a34003831a 0x11e0c687488033 0x1f0202dc18d0ba5 0x63422c40bd831a) (w 0x63e0c687ca828f 0x1df20f6c18d1591 0x63439d41fb831a 0x9160c6873e8427)) (q (w 0x248a02fc18d00bd 0x634095424f831a 0x9460c68d048257 0x3a52154c18d1d21) (w 0x6340ec4331831a 0x8e60c6823883b3 0x2b3a16fc18d05bd 0x6340bb433b831a))) (q (q (w 0x3560c680d482ef 0x2d21a2c18d0a39 0x6343e640b5831a 0xd6e0c6875686a7) (w 0x402a1a6c18d0699 0x6341574369831a 0xe8e0c68ada855f 0x353a0c6c18d0465)) (q (w 0x1b3c40386c70f46 0x4fc0cf86048467 0x1dc44fd875f0ffa 0xe3c0848cdf1b56) (w 0x284587419f83ee 0x301427e87df077b 0x2c8401143c195ba 0x10d605087de87e7)))))) (q (q (q (q (q (w 0xe21e2c3c50159 0x71c41440398846 0x11ce0e3864c88b3 0x20206cc00b01b1) (w 0x71c1d0408188b2 0xb344b281cc8743 0x121e034873c88b3 0x22ac43282ed0f15)) (q (w 0x8c0b38fd312b2 0x227414f8d968943 0x215c4b888bf1292 0x11bc40d82070942) (w 0x10a4210841b0c9e 0x16dc27984c91852 0x133405080230106 0xb347dd44a1894e))) (q (q (w 0x22a2255c16307c6 0x12ac79f44ad8d2e 0x1f47a58167095a 0x179c34544ab8046) (w 0x2842508d5f0956 0x1426484cd0106 0x2e4c21484210836 0x1cf2250c4a70b6a)) (q (w 0x33ca1dec4a1077a 0x121c1de44a188de 0x21941708970877b 0x3f4c4ac42e1919e) (w 0x3f4a255c4a71242 0x1262256c4a71242 0x347423b8c0509da 0x27c46787c9020a)))) (q (q (q (w 0x25c41f284cd00d2 0x106c00584ad13d2 0x129c1de89210046 0x3f4c43244ab8956) (w 0x248461484ab095b 0xef47738bd5094e 0x12ac0508a008957 0x1bfc26444ab8e7a)) (q (w 0x129c0058d1d08ca 0xef651f84ab077a 0x3af47e188411ee1 0x2ad462944ab83c6) (w 0x3f5446a44af822e 0x45c80644d39486 0x3f7c4f344e995e6 0x27a449f897112b2))) (q (q (w 0xc9c205866489db 0x24fc4ac88cf1156 0x27e2278cfd313d2 0x39940ae84851ca6) (w 0x4e40f18f3707ae 0x12546b18d5f077a 0x27c002847f0016 0x300228ec73d0126)) (q (w 0x1472081c1e30206 0x117424a81030f1e 0x78c049847f1ac6 0xef4002800b0272) (w 0x166e3873d013e 0x16d479b84a10e31 0x2e39e809f094e 0x2c63f8dd71035))))) (q (q (q (w 0x27c04984a7000a 0x28ec2ce40058e7a 0x27c0498c7f0b6a 0x1625380050e7a) (w 0x183c2ee85d90619 0x27c04981e3000a 0x3cdc50040058e7a 0x24fa005c4a7146a)) (q (w 0x11a47e98167111a 0x27c0418f370992 0xef401080050e7a 0x129c2db84db0016) (w 0x13e42d94005890e 0xca410981ec8017 0x4f204fc3771682 0xcf46954103994e))) (w 0x2fc188830b121a 0x21b44bc803f00f6 0x26fc6ca81f503ee 0x5fc8d703c6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,1794187),(3,1080944732324888602),(4,98967590600839),(5,990912328974418034),(6,5132066191570108750079871444246587),(7,98967590600851),(8,986406528108871734),(12,1823976541990764550),(16,14362787926),(17,1425454),(19,136904701649097),(20,1121520014421336178),(21,8892371093802672767158),(24,1040455773166420142),(25,118761685377159),(26,3813551096499689358700880822673548),(27,1728663),(28,16174669969),(29,123157584338977),(30,517287690242628605853346771535619414253600),(32,100065826226209),(35,1841990940500246534),(36,66498926925102680015872140),(37,131956093378672),(38,29318849468124207614500886),(40,8301899611169641209886),(41,1139547609687883890),(42,567608602161276513951392656056229189337105),(45,307039356319764441765379637276),(47,19109802627395240610011181250072821792),(48,8855450546118566215735),(49,1581169),(50,9335047902377999753249),(53,12214255649),(54,58337496848404739299401874),(56,6491138615640113003696900110884896),(57,13651113095330942828587),(58,12618117929805699014681),(62,105563720744993),(64,1008893188419813409),(71,4125806661722910743014263376384913609589063714),(74,1117016414861107254),(75,6494042131851751071879),(79,281384921149421699850289290210833523186966853473878022),(81,14429708423),(85,11843327642267988451354),(86,14362820694),(89,41210936123061253803760776063729524762),(90,29233222134314316329594321042099601097795785900042),(94,1787984033285242952),(95,41875225634579242292904881717775400993),(97,60150553536432805996773516),(102,708186330525489717430808944659),(104,12618090910408166268950),(105,13490045063),(106,34456525915544701768908806),(108,106113476518027),(109,8117414157133615882380),(110,2776769485512112659190157602347036366623424530),(117,284745856257174233466464870422),(118,716157013416132753),(119,9335174030106943537182),(120,100059182383134),(121,139102986346675),(124,14564114486),(125,86745039725303814443991066),(126,66497856869814173953056908),(129,8338914727844826472562),(131,16107888782),(144,123709555277981),(145,123709488111773),(147,86444025922149901821804566),(149,7626493056676983223126425174900808),(150,11806208973589176360985),(151,1040451924875731091),(152,1349350269887736214376938461898709597021224982),(153,869298643206905995),(154,95667310641286),(155,123709487816849),(158,8338914727845095194738),(161,131956831862838),(163,1805998431794724936),(164,123707273224246),(166,544759208005242478348265988236),(168,8043645194137707954209),(178,123709487775768),(179,11678236702),(181,14228750536),(187,222846737750257574251306500102),(191,2765619107595204950145381918234197714673066010),(193,2535600816705977789725482202652727),(196,71946777714161043026866710741162213408),(197,1121530463137489065),(198,3122240456195116056904715727660354541403062278),(199,1824012830304206920),(200,9187564043225642967215),(201,66499000662538279307149450),(202,1139547611097399488),(203,4462669911486872350414054800654482),(204,626464158805286995980201558130),(205,67707778687504694805348448),(206,1349350269887736214376939605601358411091664922),(207,240186966387719739778397323289),(208,5132066196709777698117437411999896),(209,1292611164287197206),(213,9298276029017134923869),(215,139104395567159),(216,6973661979718022447240),(219,121508719665298),(233,9335174015815440072885),(234,139104932864160),(235,139103321718937),(236,14351814606019314769930),(237,157240565883023),(238,5866771763054372855950),(239,139103322218696),(240,11806461178467179749408),(242,1080947477815173175),(243,9150688563978101489821),(246,1747451636638908488),(253,1769969634775760968),(254,13873000950870357991480),(256,9335137989215363416119),(258,711652313672458273),(259,1135012671697158205),(260,14631403591),(263,4685687254914370651931463976747039),(265,1751918947952836614),(267,299616551602849651702133833759),(268,16926990841650492131713038),(272,299607786041985620508739362830),(275,869298093518168209),(276,132506251894929),(278,299610809352780439751368302624),(280,1044962122311000233),(281,106695451740485815003176982),(283,262473513392659557448776220682),(284,247605841542286926641138581510),(285,72845935015996678770720913),(286,91819019944070),(287,130304208887976),(288,98416089710726),(289,124804368777350),(290,1769933346462318598),(291,14905419600110310195234),(292,92918531571846),(293,95117554827398),(294,99515601338502),(295,15089702383366206349318),(296,33853944816845430664527916),(297,9335174030107346280562),(299,14020088496555383291949),(300,9335137989766931775669),(301,1139544860841803964),(303,11437526291494759424041),(305,10847144907794660253702),(306,1121523314097250473),(307,123709487783969),(309,1040455772025577647),(310,1040455773166362759),(311,1040432129505370247),(312,626470506182407361891413753970),(313,36574175444400187866800160),(318,8301755495431609131150),(319,15100805262),(321,931039717331005828323848421448),(323,1139543211574140983),(324,9187564043226314096814),(325,123706937647249),(326,9150666051479267893363),(329,127006882013353),(330,68010010214469245141696659),(333,9298276029016866521177),(337,1393949039022681677936019624959045249339228186),(338,544759813944144032382082695302),(339,102266125508746),(340,14942425704640249831496),(342,2332739577330310856679650824142879),(343,64470093344386203849759068954793607185),(344,123708749914265),(346,15975290227836303171598),(348,1414190210337841178),(349,846853145309220564801958363154),(350,10588976087196683132960),(351,138554640236686),(352,136905372786861),(353,312071160099040055815785258366232608255925964108963857),(354,4868318102953192130084776423186457),(356,968379483605401633),(358,86742825904327641916506138),(362,160950341171325654495018565647),(367,14351832620417824284678),(368,475416732968600511191019946010),(369,39881261899389527615064919489227513878),(370,11437526309087280939033),(372,122105197422654854925770786),(373,309521584070535900715809177632),(376,309521584070535900715808981017),(378,1121520017105748125),(382,136904298463389),(384,213862125977699),(397,262474119626695491017844785186),(401,11585073224685896048666),(405,2312442299146564760276648040136722),(406,11289920815357093109778),(407,1121511768218574962),(408,15053106169082507141192),(409,1139531664957284466),(410,100617327632498),(411,102816350888050),(412,837769598330101906),(413,15052993577442286829597),(414,869296444452053127),(415,950361788171845811),(417,1966273),(418,2028471240184721180087657007497222),(419,139102986379445),(422,47688082829932397421023843468236267546),(423,14020088496554242416693),(424,7870367244415686452791706793541649),(425,15052993577442018517068),(428,1139527816330846322),(429,13903901385238838151036934),(430,1581163),(431,7969808679346279465096),(432,67706930159792552986853409),(433,6490985159134950370192605347315744),(434,767611684168065468537604784168),(436,963203790936997240536834424849),(440,963870386419859479),(441,139103321718941),(447,100067437764751),(448,36574286124867380446691360),(449,14020088512500852293692),(450,475425196925401661345327464598),(459,309519467786282299260091490318),(464,100615783194655),(465,14315123814493904920648),(466,36574286156377732552253472),(467,139104932995265),(468,126035128862779262621941786),(472,136904701567180),(475,139104932905062),(479,126456051884086),(480,72544072540996196545478768),(481,859166961513258265664530341919),(482,14362001467),(483,65289410557456870878118033),(484,66196068168295132548989075),(490,1085495068377948360),(491,67706930159792553322397729),(499,1139547609016713330),(505,14429511726),(508,2515266397298923014271456770277404),(510,127008761110663),(511,119311441690777),(512,1139535512979595432),(513,1468213065706496006),(514,1139547608681250930),(515,1139544860908806301),(517,95667175546895),(519,67707889381477186628796509),(523,1544801199621603384),(537,1121528812594921645),(538,8855225365589321105520),(542,990912325082046578),(543,139103657795805),(544,127008224501964),(545,596748156220379451823827910800),(546,1013393482733314071),(547,1008905284121591904),(549,136904701649111),(550,123709756735688),(551,139103724904664),(552,9335174030110903165042),(553,9335174030110165229682),(554,846816880043695580120248672326),(556,19647258443764787921018906),(559,96723216019022085041291296),(561,1117025214175854790),(562,1139531116678127770),(563,139103053766856),(565,1468229558448218118),(568,1013397887357427847),(569,981886983817388059),(578,869296444452053131),(585,36573843362474465589395478),(587,76473745564587181741637746),(588,118211728687243),(590,1134992875118633051),(597,864787346327044129),(598,11678122000),(599,26297162157928485549760538),(603,1121523315976298665),(609,5829873750960857423900),(613,710635617852122287512660213786),(617,41210611604507597074156980532410581022),(620,8892109854235006476430),(623,1017933924591100018),(625,7969858218942516035617),(626,2332724718724998253256490438705158),(627,12470404365078758055954),(628,1080963976730959895),(629,12470512453668838203410),(630,792357796619728951528634794016),(631,123709622509772),(632,5111627788827380079354760867504160),(633,120410819158130),(635,1085494516071604359),(636,120410953375858),(638,118211661160562),(639,120410684416114),(640,15503917271),(641,136904298930380),(642,963886882650996851),(643,981901281160478835),(644,123709622419609),(646,61661563205473305934012554),(649,66496713050082214595928203),(651,4543799557759496850596632258363447),(652,13557293201),(658,1139544861982859464),(661,19647258430245742634549270),(662,136905372786903),(664,27506087995559712257204246),(666,8855301908088200896543),(668,27506309415048039130251290),(669,9150598490337225998488),(674,963886332492996754),(675,136903762043084),(676,9335174029560409325768),(678,1139547610761887925),(690,9335169526511208865992),(691,131956832157786),(698,9335174018015335997554),(706,15436873824),(707,1950076232918024206),(712,19647110820264355939172366),(713,1035923581605855366),(714,1116992773347090489),(716,1117015867454496920),(718,121510733349021),(724,121510397894811),(725,136903761952921),(726,596724881225056973188738842653),(727,990912328974811250),(756,11806208971939439173661),(757,123709890822301),(762,66498041229166870657138828),(763,41875225666782005104206695762565955729),(764,1499243),(769,139103053611165),(771,98968060395688),(774,1139534415279685789),(777,4422040718791956252649551070421024),(779,1859699),(780,1884387),(781,309521584070535900715876286496),(783,277330306866150144393750085666),(786,9335174030110500823154),(787,9298276038363789746376),(788,1139531116543623282),(789,1302635),(792,7505115550092362133623752429551632),(797,8892371099848241635471),(798,9335038901779036323954),(802,1139531116342476954),(804,139103321989273),(807,9335092953221707653274),(808,13282160193960348811304),(813,1121530463137374361),(815,136905372663977),(817,121510599155912),(822,940939013525403961419945697309),(827,37783101318056363772248104),(829,702645114417717281),(831,16107044894),(835,1139547611030061237),(836,131957301805228),(837,138554640236765),(848,123705595469969),(850,9335169526511208923336),(852,9335137995266167873751),(856,1121520016971997387),(857,76171514199764863985188979),(860,1121523314298642585),(862,123709756252305),(863,134705409581170),(864,136905372278830),(865,134155586912370),(866,134155586650226),(867,134154512908402),(868,1585388571379564576),(869,1099002567986659442),(870,124258908258418),(874,511804786755282129721090455014657052999714),(878,75263676024267002279108701),(879,14905527722240192970804),(880,136904298438801),(881,139104933027954),(882,136905641074802),(883,136905640812658),(884,139104664330354),(885,139104664068210),(889,9150593986729276547159),(890,9335169526508390031475),(891,1117027411990839411),(892,1693481561116835896),(895,9335038907827155951770),(900,37783396492986989851140125),(901,1013430327245988043),(902,2398324453952576544793),(903,69823546729544850863652978),(904,47521929330456864863798118352574136337),(908,123709890977992),(910,849264650346164774728439889952),(911,1878069771875745884),(916,9335156003616356540603),(917,108862859526282),(918,123709488201888),(920,8043744285425212391538),(923,15100780697),(924,14832836750),(928,118210990121095),(929,14315123789751604543522),(930,2312442300355490579888528234397714),(933,15089887040847405711394),(934,139103321710745),(935,3514655),(936,3547451),(937,1860050425496748082),(944,3514649),(945,3547417),(947,1139547061341700301),(948,139103321661585),(950,1139544862251253964),(953,1121530462063755417),(954,3547423),(955,14499591230488700059682),(956,309514329630174494103362068497),(957,18136064199188913963876374),(959,1966310),(960,2398324455051618361358),(961,3186983),(964,3187015),(965,19647221500728248306376718),(966,9150404801458388541468),(968,2271877479334687806636249575604240),(969,26296202859679909463449626),(970,3186995),(971,127008291586190),(972,98967590600871),(973,2892087),(975,3449143),(977,3547447),(978,2434136759790973803798492227059736),(980,3383611),(981,3416379),(984,1008906379672862737),(985,14020088509750865256508),(986,711649014735487006),(991,3547457),(993,1040451924875460755),(995,3318099),(996,2398346971400487747601),(999,126453636219014),(1001,9335173996571838972018),(1004,136905372278929),(1005,3187027),(1007,1080944184179867760),(1009,3383639),(1011,284755528881373903497283764246),(1012,3514711),(1014,702641815480746012),(1015,126458401571018),(1016,9187564042676491477192),(1018,864778000075456545),(1021,1116972981198831736),(1025,3514721),(1026,80273610948714),(1028,614085060385566118166249226354),(1029,9335137985368885264541),(1030,15237960912789815353375),(1033,277331515939561726010775109666),(1035,1013429227599626264),(1036,9298127373939239034905),(1038,3416435),(1039,3383667),(1040,16912449583),(1042,56826413324833400894414988),(1048,138554371571884),(1049,1121528813870096557),(1052,27808651491856696255627278),(1055,3416445),(1059,537320986753730234229943689230),(1060,94905288935630121780789279),(1061,10469908508),(1063,9187564043223227007144),(1064,869298643206906003),(1069,16107913306),(1070,123708481200285),(1072,864777999537676319),(1076,7121235930108675588232),(1079,1139537714419007703),(1081,139103322169504),(1082,1008911879848075288),(1086,124256760275058),(1087,1121528813870129327),(1090,9335174024612942643314),(1099,12886204480),(1103,160949132097927575430135726094),(1104,8892344074404670046384),(1107,75264155662188648540119154),(1111,35063091916325800731099158),(1115,3579078226246335963158),(1116,1013428126947156118),(1117,9187564043225642893426),(1120,1966127),(1121,36574286205931623916429337),(1125,139103724904669),(1129,702640713820807199),(1132,4612122915974116999197),(1133,123709823836364),(1135,819735405792378934),(1137,837749804301860922),(1139,864771402066083904),(1140,1414234190802993178),(1142,1013431426891849943),(1144,981883686357368922),(1146,1008886590141939808),(1147,3383607),(1149,123708816752797),(1151,1116998272919207993),(1153,11806208973589243494429),(1154,1008911880251703329),(1155,127558852468871),(1157,711652309847171095),(1158,1135006073687965820),(1159,115460667252850),(1160,11843075425293813653526),(1161,1139531664151781490),(1164,14020088505352482938909),(1165,34760011924705551143452694),(1166,14631510217),(1167,37782916774043986778521632),(1171,11843895192582221398072),(1172,117269494144196338226946082),(1173,569518310358178036727345963040),(1177,26296534919090934823247901),(1181,8855477611153750958195),(1194,837768498281513018),(1198,8855446079355061403737),(1210,9187564043223428407410),(1219,1121523865665069209),(1222,8043744286519219970071),(1224,12885426223),(1225,10603585566),(1230,12618469225971206258775),(1234,846849517572517510034774736902),(1238,12618009843414642122777),(1245,10588822942266880737311),(1254,37781108803955435071840278),(1255,139104395993248),(1257,1116991675178483832),(1259,1621353595046060072),(1262,1012672734756945604285275889698),(1264,138553901564028),(1266,2535585955985303143781221217329166),(1269,27808651527870649867649046),(1272,1040449723704696946),(1273,1139531116610953331),(1276,16108011694),(1277,3383583),(1279,139103657795800),(1280,1884334),(1281,11437373169657520209951),(1284,10551947470165694996502),(1285,13557424273),(1288,3449209),(1289,3088705),(1290,16107372568),(1291,7708108006276379231926934898696224),(1292,8264979067335235330075),(1295,10551929453568162258958),(1296,8486484160886587252763),(1298,3088695),(1299,1654799),(1302,1139547609419415666),(1303,86441553675610017862246425),(1306,15503909066),(1308,79172421369953),(1309,14430052491),(1311,1269899),(1313,9150449851754554531870),(1315,86441553801713007995387935),(1316,708131022280062442320593084447),(1317,8855301932278463569979),(1320,581647),(1322,16108011627),(1323,10551947470165694996494),(1324,86441775180659589822799886),(1325,1008911880251637793),(1326,842271545871089778),(1327,11437526296992653131814),(1328,29319808829428677921341469),(1329,792357794553666578273781809182),(1331,10551974489564368805902),(1332,837771247731761298),(1333,2629947),(1334,1445688469694595114),(1336,8154325639884241059904),(1338,8117553784115227156620),(1339,131954281111616),(1340,19647258394216945615552526),(1341,113643639274792352479641625),(1342,1589839395187032124),(1343,9150449851753615007760),(1347,12987070831177367224352),(1348,13023964301730452537376),(1350,29319845736440270149992480),(1351,106114751774865),(1352,3383643),(1355,2580767),(1356,37783211917454912755327005),(1357,1134987379708313724),(1360,139102919434394),(1361,139103322202272),(1362,36574286084320138514333728),(1363,2629943),(1364,19647073926779507122053142),(1366,2810167),(1367,16926990787607296603275286),(1368,1139531664017686696),(1369,3449175),(1371,26599578080272879938953242),(1373,2547999),(1374,14362001441),(1377,9150593984536427307062),(1379,9150593972441799458873),(1382,29319845722916825407553568),(1384,18136064257745605194104854),(1385,1139547610090455154),(1386,3416411),(1387,1139547609688113266),(1390,15503909006),(1391,1139547610493419634),(1392,8855419042361449373723),(1393,139104395829424),(1395,1085494517078286505),(1396,891808394335355014),(1398,26599578080260235488051214),(1400,120960977617035),(1401,16107421726),(1404,8486340029205837258813),(1405,132506990272655),(1406,1134992875118403645),(1409,118211795427475),(1410,16174620839),(1411,1966183),(1412,8486340030308973068315),(1413,124528251295933721028591641),(1414,132505715417264),(1415,1966254),(1416,1425521),(1417,206716307021912),(1418,15033172015),(1419,15033811040),(1421,15503310983),(1422,16174096433),(1426,7084382987553988771984),(1427,37783211994006760236449824),(1428,37783211921949166198521888),(1429,2332704912893443004169322554933270),(1430,3039543),(1431,7969898772231695442056),(1432,1121528813870317752),(1433,1237127),(1435,1884319),(1437,1139542662221308018),(1440,13872496542212319518776),(1441,13872496542762679066649),(1442,15436283928),(1446,1116998267818156087),(1447,13651153631026661179442),(1448,571996609764109550677930729494),(1449,240186664156269352916145717279),(1450,19647258443765338347929626),(1451,1116994970222682142),(1453,309521584070553912365539541018),(1454,8458391268877788209022059355234330),(1455,792356585627693820366824071199),(1457,76167713706561583562072155),(1458,14430060745),(1459,76473708689116182483411059),(1460,284753715345052498620337020953),(1461,139100838338653),(1462,990912327095312498),(1463,139104060407989),(1464,11585073225236054728730),(1465,1103499570611110003),(1466,284752505349182113926925770781),(1467,15503794318),(1469,16175136817),(1470,8265123232005697019962),(1471,14832738502),(1472,139103322202328),(1476,127008022683795),(1477,284752505349182113926925770778),(1479,118761685852310),(1481,986406529451376754),(1485,132506654728361),(1486,13557424287),(1487,118211594494102),(1492,7084401006900703273116),(1497,66497856833787026402918545),(1500,1017933926738837618),(1502,15827824379233628250182),(1506,963853891262038105),(1508,9150634525732052992160),(1509,124259378307186),(1518,12765664862997775466522),(1519,10551929440923711389721),(1520,27808651491856696322809878),(1521,851282596369686674),(1522,309504657042854804172140847118),(1523,123709823656081),(1526,26296202859679909463449614),(1530,136905372786864),(1532,13873036977466138624049),(1533,931027632500050764523907579929),(1534,10551803340134145040406),(1535,37782916774041237999403034),(1536,711654513233231905),(1538,127008023134358),(1539,12765709902292852490266),(1540,891808394939449488),(1541,240188176272918688670088126495),(1542,29319845736440270149648410),(1543,32039338462675541940060166),(1544,8892371099301371895990),(1545,127008022716561),(1546,64382089016960390979043464),(1547,55919313131750608111542412),(1548,16926990841650492131721238),(1549,26599578134303431016497166),(1550,1085494518957400233),(1552,15237528569424879747159),(1554,55616491349509745386070151),(1561,123709554942105),(1564,557125611892137604671543001222),(1566,1121528812594897041),(1567,1654919),(1570,15101296673),(1571,15101296729),(1572,12214255663),(1573,126458200129675),(1575,136904298954967),(1576,9335169526510537777267),(1577,10551929453568162258970),(1579,138554640236747),(1581,299616249482075199291347124249),(1585,1121523315976364201),(1586,127008761045127),(1587,1121530463808970968),(1589,1139547610761887858),(1591,1121523315305160857),(1593,136904701657289),(1594,616561847416868611005405929655),(1595,12765561280205473407007),(1596,8043618185727237677083),(1598,126035128903319903525101618),(1600,864770300876505137),(1601,1121530461929537689),(1602,792713258540826657),(1603,127008023134231),(1605,73752592536779443454320793),(1606,1135044011469996236),(1609,127008425853143),(1612,8338874179505261527154),(1613,9150598488137263218840),(1616,136905372827879),(1618,123709555220633),(1619,1017931725836279922),(1620,427413762655321143917864083924467887513646),(1623,11584848044704326213661),(1624,126458535788749),(1629,15906480270),(1630,14631403718),(1632,1163339),(1633,138554640236748),(1634,65288488220254285113467015),(1635,15503450247),(1638,9187564043225643262066),(1639,127000640020519),(1640,127008157278374),(1641,127008761372838),(1642,8043645194136902647841),(1644,8523413693779313803398),(1645,123709823361169),(1647,2398346975798534291481),(1648,1135044011470151901),(1649,4464621020978478514208),(1650,72846488039968136470396960),(1651,916113412467674390415538610231),(1652,299616249518986732073845473305),(1653,1540347076943732758),(1654,11437499272096421175334),(1655,1067474072664383642),(1656,626470506182420867191395434640),(1657,108863329386635),(1658,12952879134),(1659,132506252083360),(1661,118211594018951),(1663,7626953570371634206016490371997718),(1664,968391028141899890),(1665,849303339624973870246088081440),(1667,1098993768202395762),(1668,1139543211641512124),(1669,86749319432977109074837529),(1671,29319845722916825340444701),(1672,127558852731046),(1674,8080642293663725174896),(1677,9150548933144977547322),(1679,684613670927802423),(1680,53199119357155448965939336),(1681,1139534964968824946),(1682,720663361889681547),(1683,1085494518957547718),(1684,1085494518957662409),(1686,76472675473257231524511897),(1690,1044962120432017577),(1692,138554640228553),(1693,846853145309220565352855535686),(1694,1135043461714329742),(1697,37783211944482009621430304),(1698,9187564043224099504302),(1699,14905428604010761609222),(1701,1139540462862295195),(1702,1135043461982617789),(1703,1396214294534086678),(1704,1121528813870399654),(1705,63475173277808086433841299),(1709,777500097263769101223275757627),(1710,16107700288),(1712,132506654679185),(1715,5050916748228279694503531184914461),(1716,75264524642109965081100456),(1717,1139544862318362829),(1718,136901546647641),(1719,1139534415481421978),(1720,12617969311018801094687),(1722,7563957791726800871560),(1726,11806479192865622130720),(1729,11806479192865622065184),(1730,9335169526510470668403),(1731,1139547610493149365),(1732,1139544860908806325),(1734,9150404799260976144438),(1735,1139543211641249949),(1736,132502963724429),(1738,9298167906338033598497),(1740,8855148809891133005857),(1741,9298276030114096889970),(1742,121510196109427),(1743,48362678168397189192204428),(1745,616566985867709920896671506464),(1746,810742502202261534),(1747,76473561092630749182853276),(1748,864790096045736000),(1750,130306826453197),(1753,76473745654662473360932978),(1754,1008911880117420065),(1756,65289410570967669760229511),(1757,127008291610829),(1758,139104395583661),(1759,127558852821207),(1762,86445058993852977741291542),(1764,63774047033422727061168142),(1767,103375185313602399407587400),(1770,10588949044705781800982),(1772,819750800968704143),(1773,9150296712869919252510),(1774,1622031),(1775,103373709511025554413051926),(1777,132506251927705),(1778,12549759015),(1779,15101263905),(1781,1121520566325100658),(1784,12987052816778924843040),(1785,65289410719586457463455889),(1787,1121528814205984944),(1788,8892375605650315067574),(1789,15436333086),(1790,2028471242300489109506482273075206),(1791,47455983803686217311174796),(1792,8892371093803612315830),(1793,1008923974476578905),(1794,7121294485151041167390),(1795,113643491624268673533354039),(1799,119860257472650),(1800,127008425828557),(1802,896308694488260742),(1804,123709756276893),(1807,136904768463029),(1808,96217066496030),(1811,1008925627905581208),(1812,11745288327),(1813,131956831895610),(1816,138554640236685),(1819,124806650757288),(1822,9150566931049000927325),(1823,1139547610493157490),(1824,990912328102273181),(1825,6862873374452841963543),(1826,1049459124130234482),(1829,120406858768467),(1830,132506654736553),(1831,132506654875817),(1832,11437499272096421175318),(1835,98967590600810),(1837,1884207),(1838,986406525491798130),(1839,3039519),(1840,9187564042676491477209),(1842,1008893188151312417),(1843,1035926881885814886),(1846,869293696008462448),(1848,11437373169657520111647),(1850,11806208974138932191257),(1851,66799645508284469707153544),(1852,131956428595296),(1853,16107962464),(1854,710595718614070529746301829142),(1857,9150688561780017922200),(1859,74960116241692341310070841),(1862,1135026959979126877),(1863,708167595791306957865349406752),(1868,123617129618052973334986786),(1869,12952879162),(1871,15503335559),(1872,139104395698349),(1874,4543710409148386094868209466605594),(1876,11437499272096353927190),(1877,1139547611097522381),(1878,1121530463808970936),(1883,1121523863517569138),(1884,124805241258122),(1885,1855545173246181408),(1886,1008911880251736097),(1888,7932964726946336424000),(1889,10551974491763392094230),(1890,788208557455392865),(1893,131956832206944),(1895,869295894763380881),(1896,1531950),(1897,8043649714780571410522),(1900,284753715345052498618726211606),(1901,1085494518420791472),(1902,8892371094903123878033),(1903,13288743051),(1904,66498041368780108440174737),(1906,1022435325195247754),(1907,127008291610763),(1910,1040455771018895529),(1913,8855148809893817745441),(1914,67706967192906584519057504),(1916,27506087995559712257204238),(1918,121510330515570),(1920,16913318012),(1921,15436562490),(1922,15436316700),(1923,15436824666),(1927,9150666047630171045977),(1928,9150593984536695742522),(1931,136355549855864),(1933,139104395952301),(1934,8043618172539877081231),(1938,1008911879848984609),(1941,56825306493165181198278796),(1942,5239285192883954139162),(1943,1139531116342124698),(1944,8486367051903113371681),(1946,7416311777693990502540),(1948,15436611648),(1949,10201391128),(1950,1884343),(1952,10200932376),(1953,1499182),(1954,1425511),(1956,309521584070576447957808676896),(1960,9298023790046486437952),(1962,1302574),(1963,1139547610090717298),(1965,9150296712868308394014),(1966,69521130730605173451858054),(1968,13288988817),(1970,12765561280206010277919),(1971,27808651527885493341773846),(1972,8265123235304366096417),(1973,1008885488482263073),(1974,1008911880251326497),(1975,9150449853955188408377),(1976,864778000343957537),(1978,1008911879848673313),(1979,7121204408760111603852),(1980,55312968343251016309014559),(1982,15237528551280588808214),(1983,1581102),(1984,5866722220709424185450),(1985,8855301933380123099169),(1987,123709554925713),(1988,1540340479806816278),(1989,1085494517279613073),(1990,65289927079803932852248712),(1994,716158662482206859),(1995,16107651130),(1996,123709487841433),(1997,9298023790048297885727),(1998,12886327360),(1999,8782716688776668839248514517295126),(2000,9150593972440189042721),(2002,12886401088),(2007,58033826439365945212018721),(2010,124528251295934270784405529),(2011,309512515282083774287235506190),(2012,86446092020561844801904666),(2013,10551803340134145040398),(2014,963857191877664907),(2015,42041297796418856933272514776873041942),(2018,284752808613717738307371589654),(2019,284752808613717738307371589657),(2020,309519768837001462063827255318),(2021,36574286124867380379582496),(2022,127008022847633),(2023,1139547609687761010),(2024,139104932995288),(2025,1425515),(2027,9150666030035837517881),(2028,1932061834408574990),(2029,1135043461982658740),(2031,96718677800160054364004384),(2033,64986551913254707258335368),(2034,131956831944768),(2035,8486322015906839584791),(2037,8301958176656629891105),(2039,4462669911486872350414054800588938),(2041,1008902534402867233),(2043,435807185773817442327222927495),(2044,1499249),(2046,16711606407),(2047,1966263),(2048,127008022847647),(2049,309512515282083774287235506198),(2050,80273610948655),(2052,16643981425),(2054,16107618358),(2056,1967609152768158539089066319929359),(2057,15503581319),(2058,1085491216999776401),(2059,7969858218942516133921),(2060,8301904116411758010391),(2061,11745239115),(2062,711654510145839137),(2065,9187564043226314186934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac05f84791171 0x22446808a9b0e82 0x353468340bf9032 0xc3607b81c50bea) (w 0x21b44bc807b0e72 0x26fc6ca81f503ee 0x153c0b5857d0b06 0x78c05f84fd173e)) (q (w 0x20644488d0111ae 0x301450589e0817f 0x25e403d830d0976 0x36540fa81f710da) (w 0x5ac2be8583137e 0x78c27e8b9f0a9e 0x20644488d0111ae 0x7d404c886c861b))) (q (q (w 0x2a6c019857d137e 0x206444880bf061a 0x17ac30540bf91ae 0x20647cc8890861b) (w 0x1ec642432983c6 0x235c4df81f510da 0x2c444f743bd9b2a 0x11764bc8317060a)) (q (w 0x6ec0a98d9d0a9d 0x3dc42880db0892 0x32404c80451536 0x2fc0f1845d077a) (w 0x36540fb897900f6 0x7d443681f11122 0x2fe46b8329137e 0x37c0b584751535)))) (q (q (q (w 0x2c0c54d40df8202 0xf1c0ab816b005a 0x36542a8854f01be 0xac405f83ff03c6) (w 0x3e1c4df402d817e 0xb44bc8f9b03ee 0x206444883ff11ae 0xac44df402d817e)) (q (w 0x21b40f981f512f2 0x2fc40c8891005a 0xe4467f402d91ae 0x37e39b8890817f) (w 0xf32194ca6d1b05 0x222a02ec3cb00ba 0x7dc0f789b90d42 0x25cc4688d991f06))) (q (q (w 0x2ae0558438877b 0xb8e1c7810905c5 0x14c43d5867307a1 0x314c27083cd8ede) (w 0x185c49d8021022e 0x1176193836b13c6 0x1dfa23fcadd0159 0xb8c44586171276)) (q (w 0xc9c5708793015a 0x2140ec42e392b6 0xfb415c8724890f 0x14f47258604892b) (w 0x1edc3de87e31006 0x33400a81768943 0xd12066c0570282 0x181424580150b7a))))) (q (q (q (q (w 0x1d844018141027e 0xddc60c80570f42 0x5de08481f10432 0x181400a81730319) (w 0x200c0a081cb14ce 0x4240f887610e9e 0x16f435a8c0c802b 0x84c0a3832d02e6)) (q (w 0x3d43ac875b0f2a 0x123c00b80cf0a3e 0xd240f88141027e 0x122404f80d4802f) (w 0x18140b9801d0b7a 0x27ec40381cb14ce 0xd2400b875d0ec6 0x1e845a1870706f2))) (q (q (w 0x4240bb8015106a 0x1d0a00ac56f03e2 0x10ac7f940178426 0x59a04fc13b0bfe) (w 0x7c404f80cf883e 0x27c7e9813b1eea 0x1074067409f8bfe 0x33c0fa8864819f)) (q (w 0x35620e8fd3019f 0x3d61e582d30045 0xaa09fc42b14b5 0x4fc256402b88de) (w 0x225a09fc5ff01aa 0x35452d813f0416 0x14d4468413f8bfe 0x25240fb88bc82ef)))) (q (q (q (w 0x1e420a81c4831b 0xeec2d5815e8397 0x8662df87e683eb 0x36fa15bc2b70311) (w 0x23dc41687070c96 0x42460c432d8c2e 0xd261938345872a 0xeee5b88a6b03c1)) (q (w 0x104e209860304b1 0x66a174c2e91e85 0xfc1af419b823e 0x27c7a0435f8252) (w 0x220a20ac41d0046 0x28d45e4416582ca 0x15ec1ea86630626 0x18443078cf70af2))) (q (q (w 0x11247678ef48627 0x12b620e8b16891f 0x1cb220ac137082a 0x18c77983170476) (w 0x78c20a808117ce 0x17bc3964063883e 0x18c7328c0103c6 0x18c732860f083e)) (q (w 0x3e64031c1e3083e 0x364124408183c6 0x6cc0a640d98252 0x5540d4815d036e) (w 0x1141da8fe301b2 0x78c0318311044e 0x65c0a580c681b3 0x72c007414d8892)))))) (q (q (q (q (q (w 0x11b40b541a981ee 0x3c742a881c100f6 0x534080814f028a 0x11241d781a9032e) (w 0x1e448641a98822 0x6de22481c1075e 0x72e204840d1219 0x3c74034811f0059)) (q (w 0x1e406d814c805b 0x6dc1d7890d005a 0x3640d481cb0892 0x532016c1e300c6) (w 0x7047f780db00d2 0xebc47881b780f2 0x6da11dced30892 0x123c1d78447081a))) (q (q (w 0x204016823b0b7e 0x16e406c81e300c6 0x7140a78032805b 0x7120dbc0790496) (w 0x37540ed423b982e 0x69c1ff8157020a 0x4f411d807b0162 0x106c0db8e3712aa)) (q (w 0x60422483af070e 0x107409a40b1830a 0x604031833d026b 0x3fdc12541a7830a) (w 0x6040c280b1034e 0x16e406c841b00d6 0x18c0f18449005a 0x5145c7816a805b)))) (q (q (q (w 0x3b8403d8101029e 0x18c224802d0382 0x4d2016c5b903c6 0x4cc42880b18012) (w 0xb4099c409081a 0x107407a402d81b2 0x7243d1875106f6 0xc9c1c18b5b108a)) (q (w 0x3dfa07ac41b00d6 0x364099413585a6 0x36424280b08267 0x78c0998449075e) (w 0x16740db40b180c6 0x92c01f87411a42 0x5140c28034828b 0x112403180b100f2))) (q (q (w 0x37ca01ac1e30266 0x47c07b83c90b02 0x78c0318133006a 0x3a40a9854e806b) (w 0x3c03c8f2b0192 0x30a007c11f01ee 0x180c03d85f71e3a 0x15441e3852302d6)) (q (w 0x35d2058c1970a9e 0x2c605883ff02a6 0x366c78e8bb31c6d 0x141c73b81a9029a) (w 0x4040a7814b0a9e 0x3c53483b90162 0x1b420d8449075e 0x20422483af001e))))) (q (q (q (q (w 0xd406c81e300c6 0x107416b8022801f 0x2b443a781d100db 0x5d45b883270f5e) (w 0x2c401b8c988163 0x255471b841b020a 0x2dc443e87b28163 0x1fdc5488751107a)) (q (w 0x25540ba8e371eca 0x274c07a86ca8187 0x136c2a785831fb6 0x255422380b10186) (w 0x3b4c5f181cb1c6e 0x10242068e0510a2 0xd400783dd0822 0x18c20d806b005a))) (q (q (w 0x3e20c80d90102 0x36a016c1291849 0x56405b80bb0e72 0xd607f811f1fc6) (w 0x93403b8a3f0375 0xebc07f802d006a 0xd63488e6c805b 0x8c0f18063005a)) (q (w 0xd2016c00f060a 0xc14011802d0812 0x7ac256400f801e 0x1a5480e402d8102) (w 0xb4452841d0046 0x59a007c081001e 0x3e007802d883a 0xd612f831b0d6d)))) (q (q (q (w 0x3c06a8081162d 0x4a46dc400f883a 0x1a5c7bf40638b02 0x90c1208d9a8103) (w 0x3e20f800e8163 0x25bc431820b1369 0x215c0fc889c816f 0x11d459740bb8cf6)) (q (w 0x1ec03c816b0012 0xfc01980c08013 0x3c0f184e303c6 0x184448240338146) (w 0x3c0f180330187 0x78c06140338146 0x18a061c0a3001e 0x18e30585eb036a))) (q (q (w 0x5740ab81010011 0x18c52d803f06be 0x78c01980c30252 0x78c80b80a3001e) (w 0x26d2004c0a3001e 0x6344a840339e62 0xfc04c80c080c7 0x3af41ff807b03c6)) (q (w 0x242be800f14b6 0x4dc3fa40098146 0x2401fc9051ee2 0x396a004c0a3001e) (w 0x36d421580231826 0x304c4da40a3801e 0x30e21580230d2e 0x21d2064c5550a01))))))) (q (q (q (q (q (q (w 0x30c0078125013e 0x7742158592813f 0x26c04f8f951826 0x13a04fc0a30012) (w 0x13e06080c50522 0x13f2060c17b1a49 0x2dc6028cd90c2e 0x3c004836b0d2e)) (q (w 0x10a402040b78046 0x10ac00488f5016e 0x3c79281250182 0x2dc7d7404183c6) (w 0x304020842900d6 0x49400481e30856 0x28c04f800f1e4a 0x205c47d80ba8083))) (q (q (w 0x3c0f186110afa 0x1040f1872d0082 0x13bc25f804e813f 0x184400481e30af2) (w 0x99c0f1809b0a32 0x1f7a020c09f0082 0x7cc432404f80c2 0x5dc4dc4061919e)) (q (w 0x27e13c87a48137 0x78c3fa8f9914b5 0x27401140a3801e 0x2ee01c8022816f) (w 0x28c3478697077a 0x3c0208de70066 0x3c7a280328183 0x30e02080c10afa)))) (q (q (q (w 0x3db4184868d0779 0x78c061809d018a 0x16042bb816b00f6 0x3042be8ebd0146) (w 0x3db2060c041001e 0x4dc7b840c38d26 0x3c05180c1120a 0x109c03540a38082)) (q (w 0x38440b540c18046 0xf1a06ac0a31606 0x2e240de40d98b02 0x3640b580d500f6) (w 0x28c581811f03c6 0x38547c640d581ee 0x296c2be82951172 0x2400781e301aa))) (q (q (w 0x3c164811f0082 0x140405140d58082 0x2406a83d681b3 0x3c02080d90afa) (w 0x10401f80a315ba 0x1a347b64009801e 0x29fc0f98a42801f 0x10612680b0807f)) (q (w 0xb9c17786af13c5 0x8c74f8e5a8147 0x3db44b88f6b0856 0x246c40440b18bfe) (w 0x127c20985b919c2 0x395c2898f2b08d2 0x13646ff84cf099a 0x396c5878b771ac2))))) (q (q (q (q (w 0x8c0048abd03c6 0x26a401b810500ee 0x5ec7ca80910856 0x10a421280b1100a) (w 0x3dac10188ab1eda 0x3562ff8f7512e2 0x144a06ccf350b39 0x1dc7ca80911b3e)) (q (w 0x22ac058880502f6 0x3dd44b88f6b0406 0x3642ff8f6d03c6 0x201403b809101aa) (w 0x3dac10188ab0162 0x3db40f18f7512e2 0x5e407640778bfe 0x80c45580770236))) (q (q (w 0x25c47b68f751ed6 0x3e0409c40778bfe 0x3ddc72b402f805e 0x78c03b840d0812) (w 0x26a474681828123 0x6c2058c5b30d8e 0xc4420d8009005e 0x1dc20684091cae)) (q (w 0x38c07280b0805f 0x7d44f38fdb005e 0x6b403d815f02aa 0x11404881b90366) (w 0x25644f48e57076a 0xfec2088409081a 0x2455e81e307ba 0xbe03b841b127e)))) (q (q (q (w 0x1162248305151d 0x78c03c8e57075e 0x24603b802f044e 0x1dc01781e30089) (w 0x3560a988688163 0x31466280691009 0x2440f18f2b01aa 0x2c41d78e570616)) (q (w 0x305c03b802f044e 0x2c41d78e570616 0x1dc017822703c6 0xf1c0f340698122) (w 0x395c18580d50d8e 0xe1c1dc83af1656 0x16e4113841b127e 0x11479581610b52))) (q (q (w 0x38446789a9022e 0x25640bc818101ce 0x3dc41280db1e56 0x78c017809100d2) (w 0x106c49f8009157a 0x7c467a402f80ee 0x33c03b802f1112 0x107c03b402f80ee)) (q (w 0x2cc2017c02f203a 0x265c2ae89e70772 0x1162aa8e5b0a02 0xc2034ce5b1efd) (w 0x185c20d8091883a 0x2c404089d88163 0x6bc1998e568103 0x90a058c41b127e)))))) (q (q (q (q (q (w 0x30147738e5d023e 0x106c09e84f915ba 0x2c3c7628adc818b 0x27a2067c06913c6) (w 0xc1c05880230ef2 0x15544328edb1c9e 0x107c46785011dba 0x1a40408c931352)) (q (w 0x1a404080c5019e 0xa0a040c41912b2 0x279c367812b0d3e 0x104440880530e66) (w 0x16e474685bd031e 0x14f43028a870a1e 0x284455987fd0906 0x5d43b889fb156e))) (q (q (w 0x22ac20c8959148e 0x45c01789c5116e 0x106c49f8081132e 0x3164d4841f119e) (w 0x291c3b7869d0e3d 0x1b3c4f189e91d36 0x1c5436e8b31145a 0x15542ae89e70772)) (q (w 0x24fc017862d018a 0x265c20f88cf0836 0x31603489a90102 0x1dbc2dc8b5d1d19) (w 0x256452381751ece 0x26a406284e10832 0x2044cb8117005e 0x107c467841b127e)))) (q (q (q (w 0xf4409a837a818b 0x1dbc3b887ab0f3e 0x265c08b802f18a6 0xc9c20f88cf0102) (w 0x33e20d893f12b2 0x131437b83a70d11 0x1cd43998101058e 0x104469681bf0382)) (q (w 0x5840b188ab043a 0x256420f88cf019e 0x37c41f5809e819f 0x1ff45b8832306f6) (w 0x1dc44fd87ab0f3e 0x58c7618b750ede 0x33c2dc85e71156 0x10bc01789c511fa))) (q (q (w 0x2044cb81170276 0xc9c062841f119e 0x33e20d893f12b2 0xdec6f883e9013d) (w 0x1e7c3fe8b71092a 0x1dc44fd87ab107e 0x45c62987930ede 0x95c0a3409f864e)) (q (w 0xe7c3d287a707da 0x3541a5834e81ab 0x9e42ab855b01ab 0x39441bd8df10c0a) (w 0x27ec41f879f0ffa 0x366193876f0ee2 0x137436b8557115d 0x1b6036837a81b7))))) (q (q (q (q (w 0x156c30288070f46 0x2044cb8117005e 0x107c467841b127e 0x74388835a81c3) (w 0x21143d1837b05ae 0x2c3c6b48a0081c7 0x279c06a8275083a 0x287c07180e10c2e)) (q (w 0x27c0b6817101b2 0x27a406d842f0276 0x45c4ac8327019e 0x107c4678081132e) (w 0x2714017841b127e 0x7400c40d591fa 0xfb43d1824706f6 0xe4c1c58383100e))) (q (q (w 0x287c07180d51be2 0x27c0b6817101b2 0x27a406d842f0276 0x45c4ac8327019e) (w 0x107c4678081132e 0x2714017841b127e 0xa2450040d591fa 0x37c44f3841d161e)) (q (w 0x35450187a11006 0x25641938617005e 0x107c467841b127e 0x3f1206ac081132e) (w 0x36630084cf08d2 0xd4c127808d1efd 0x2044cb89c511fa 0x37f2046c41f119e)))) (q (q (q (w 0x35c406dc483003e 0x2fb402b81171f8a 0x280c3d087e90f26 0x1e4c04680e1864e) (w 0xbc4e288fd17da 0x106c49f8959064e 0x2044cb841f119e 0x33c4f480d50b96)) (q (w 0xbc0468c5281c7 0x107c467841b127e 0x1b2046c081132e 0xc9c04687710f3e) (w 0x106c49f811712b2 0x2044cb841f119e 0x33c4f480d50b96 0x39604181a2811b))) (q (q (w 0x14fa036c7a100d9 0x1b43f48d7101b6 0x2340728c5302e2 0x2044cb8117005e) (w 0x271447e841f119e 0x106c49f8959064e 0x33c4f480d50b96 0xd4c241853e80db)) (q (w 0x3dfa046c5cb0662 0x36e20d893f04c2 0x2dc41f683e90e95 0x9e404680db049e) (w 0x1eac3cf8ab306f6 0x1b450f876f0ee2 0x33c4f480d501c6 0x271447e8959064e)))))))) (q (q (q (q (q (q (q (w 0x2044cb8117005e 0x107c467841b127e 0x287c00e837a80db 0x33e08b89fb11ee) (w 0x12ba036c41900d9 0x7b412787890806 0x5ac00984810662 0x136c2538545100a)) (q (w 0x107401185b30b6a 0x23f40df810101ee 0x2044cb802f138a 0x107c467841b127e) (w 0x256410e85c70b96 0x16e42e788ab0832 0x39462940d5818a 0xcc42aa824f1836))) (q (q (w 0x4c021848102ba 0x129c2a2880502d6 0x16d426d84f3006e 0x271447e843d0b66) (w 0x16e44cb8117005e 0x395c1da85cf1156 0x24fc06a840d0812 0x20420f88cf0836)) (q (w 0x22ac20c8959043a 0xde062806d0b9e 0x120c0f6878908d5 0x2c3c34b8045156e) (w 0x2014009841d0046 0xdc0b081850302 0x173c2e585c71156 0x2044cb802f138a)))) (q (q (q (w 0x107c467841b127e 0x393c0584037818a 0x16e40368b0f1cb6 0x1074011803713d2) (w 0x8c0228b0e806f 0x10744d280228087 0x1f443ee84eb08ae 0x7c06b82450006)) (q (w 0x314c29e853f00ae 0x1ff43ba87e3143e 0xbc47e8605100e 0x24fc0408997022e) (w 0x166c20f88cf0836 0x10c01b80c500da 0x353c3634003883a 0x18141198fca806f))) (q (q (w 0x13ec23c88048087 0x116002854f0aa2 0x8c5878d451cb5 0x275a02bc41b083a) (w 0xa140c7806d9022 0x1c1c24584b30a36 0x20b40a086051686 0x15bc1ca875d0ffa)) (q (w 0xb5c5338cf48103 0x2044fd88f706f2 0x1074011802f138a 0x222402b89e7072a) (w 0x15e20d893f0006 0x24fc02b810919e9 0xe00188890836 0x15e39983dd03c1))))) (q (q (q (q (w 0x1b3c368840713d1 0x1e4426a82a88103 0xb3c13b824707f2 0xddc1bc82b30642) (w 0x20dc3df87a308be 0x25640408aa50e0a 0x16e41b589c511fa 0x25c40178ce30dfa)) (q (w 0x117a040c8ab0006 0x3163db882d17f2 0x1bf41b58e5111ee 0x25c40178ce313c6) (w 0xbc06240d58006 0xde2062c6fd0006 0xdac06288f71bca 0x63c408865081af))) (q (q (w 0x1c1c244827b0c5e 0x35c21d87bb1422 0x173406288f706f2 0x3544ac80810b92) (w 0x338c4f1836b138a 0x2060018971005e 0x9d418189d70045 0x9ec317865081af)) (q (w 0x395c6c4895919da 0x6bc40886af01ae 0x122425989e9031e 0x2d0436786d10c96) (w 0x23dc50887050e0e 0x16e44e287b70f76 0x25c40178ce313c6 0x23dc06240d78006)))) (q (q (q (w 0x18d43a980c481b7 0x1e0c39983650d9e 0x33b416782770e86 0x36c4e288fd064e) (w 0x25c40178ce313c6 0x3161a0836b0006 0x10ac4448109119d 0x126c72d815b0046)) (q (w 0xd9c58686af0caa 0x25646c4834704b2 0xbc67189e3018a 0xb9c082800312e2) (w 0x33946778830818b 0x3a3457e84ed030e 0x278c2dc8255018a 0xacc1ee808119c6))) (q (q (w 0x35c22f897103c2 0xc01786fd06d6 0x8fc18e83da818b 0x207c6728697006a) (w 0x1c14211882d0046 0x13b436883f1030e 0x6bc4f48e8d15fa 0xf744e288fd1cae)) (q (w 0x35c22f81e10566 0x338c4f180db0dfa 0xdac0018971005e 0x189c7204035818a) (w 0xbc7468afd09da 0x3162dc800312e2 0xffc399853302b5 0x265c06286830d4a)))))) (q (q (q (q (q (w 0x233c08481171112 0xa5c72d80230856 0x339472686610532 0xb9c08285b90d5e) (w 0xf7437e836b08be 0xc4b8802f03c2 0x20467189e3006a 0xc4b8802f01ae)) (q (w 0x20631689fe806b 0x119a062c2ff0045 0x35e56b8adf0cb2 0x36e5238e5f19cd) (w 0x16a071c2650045 0x33450f40e78966 0x2a2454340cd98a6 0x3b6508870681d3))) (q (q (w 0x1dc40988a111625 0x1dc207aca0902ea 0x14f2076c64b01da 0x28443cf8ab3017e) (w 0x3fe2798dea817f 0x46e4a7821912c1 0xe3c5ef81730169 0x254c3df87750ec6)) (q (w 0x1fac496894911c2 0x34608580d11db2 0x1d843a787b70169 0x30643d088f702e2) (w 0x253c1c783271ca2 0x23bc4d18967126a 0x7b205ac10b01a2 0x122068cd3b0fb6)))) (q (q (q (w 0x30f44198ccd0a52 0x46c4a8404980f2 0x98c00c878680f3 0x49650c89a08237) (w 0x1e2095c4311951 0xe8c4f540799e22 0x45c270817513a2 0x2b0c379855d0ab6)) (q (w 0x28946764131878a 0x3aa2099c64b0e0e 0x12c3ef4135822e 0x290c67188d08273) (w 0xd6a09dc8bf11aa 0x45c76c414189ae 0x277c34989e6828b 0x45c349893e828f))) (q (q (w 0x25620a5cdfb1fce 0x26a449f89711492 0x251c5238960829b 0x52444c414f9362) (w 0x54e1f287090776 0x1e34458855d01e9 0xe444994155822e 0x55e49a88a3135e)) (q (w 0x1ff20acc84b1159 0x291a021c043101a 0x6720adc5bf057a 0x946fe415d8722) (w 0x14fc6b883790906 0x1c742e5817111ee 0x3f7c116852b0f6e 0x39a0afc39107ca))))) (q (q (q (q (w 0x27a2073c4830a1e 0x26da0b3c9ef0d1a 0x170426941738d1a 0x5e646388bf07c6) (w 0x37c20bdc4d714fd 0x6046a9418394fa 0x47627f8335023a 0x2d420afc55d02bd)) (q (w 0x26ec50f418588d2 0x65e1098350831b 0x2dc20d3cb1313a1 0x25dc4a289f507ca) (w 0x2b8c5b78ba88353 0x13bc6788683026e 0x21bc213857304e2 0x6b62be886e826f))) (q (q (w 0x5440f787371101 0xeea0d8c967038e 0x6c47b441b387ca 0x2e47f741b1838e) (w 0x324c2678edf00f6 0x6d623b84411db6 0x11dc76d80b91811 0x2b20dbcadd19a6)) (q (w 0x17e44ac40c98192 0xf740da8ae88373 0x5d40e38a57059a 0x295c265802308ee) (w 0x8c7e989711bba 0x5d41fe847704d6 0x2acc4ce84c8836b 0x295c77c8771093e)))) (q (q (q (w 0x11a429c41bb89c2 0x6ec0458ddd181e 0x303408881150b7a 0x279c47e855d1db2) (w 0x109c0118b171fa6 0x5d40da80ad09c2 0x3a3a045c6170372 0x222411487370996)) (q (w 0x279c056817518b6 0x8c7e981b712b2 0x22c4e78617084e 0x1c400b408b838e) (w 0x1e7c3db83d10542 0x1dbc3b889fb0f56 0x44c0878a570b22 0x1cdc6e240179832))) (q (q (w 0x192c5bd843a80e3 0x3c4405f84930f76 0x43e056811712be 0x2d43b8807110f1) (w 0x43c2278555017e 0x304405684e1022e 0x25244af892d1ede 0x3042038c6170116)) (q (w 0x45c1e640b58c2e 0x25144f38a49064e 0x13840ba89bd12ee 0xc9c1c88ea4821f) (w 0x3cb20dacac30aba 0x71c0da81bb0106 0x5120dbc4e102ea 0x24bc4b481bb8aba))))))) (q (q (q (q (q (q (w 0x3e2087c10f036e 0x43c2278555028a 0x22c03880b5015a 0x25c47bc89e880e3) (w 0x2d60dc85f90117 0x1cdc03c410f80e2 0x45c54c88791136 0x304405684e11186)) (q (w 0x24b44b086d10c2e 0x43c038894912be 0x6f6041847e80f3 0x1ebc3a78a57148e) (w 0x6a60ba89450352 0x251c19383910f25 0x13840ba81b702a6 0x24bc06d8978836f))) (q (q (w 0x297a06dc0ad036e 0x20da0dbc391065a 0x2b743808083056a 0x192c0db89790da2) (w 0xc9c6698dbf04ba 0x14042aa80f90c2e 0x43c03c81a901b6 0x244c71b407180e2)) (q (w 0x9c470040799b1e 0x43e32b8d3481b7 0x6de6c7891312a9 0x303445b84db190d) (w 0x6dc2398b7d1136 0x11dc09b8951021e 0x70628085551926 0x38dc0cc868316dd)))) (q (q (q (w 0x24b457381af1822 0x324c48e81c1085a 0x1c40e3850108ee 0x72634a89588383) (w 0x72e301891d0055 0x6de0e58b9b036d 0x232c1178d090a11 0x14ac4e7844f07ba)) (q (w 0x45c0db84730a2e 0x10b44968f6f0072 0x257c0e080ad0372 0x6de03881c71292) (w 0x23d42078d0f0fd9 0x3b6c678809905ce 0x11dc2208cf3099e 0x334a0e0c5010aaa))) (q (q (w 0x26403c81d1847a 0x33cc26781c119e2 0x109c64981370882 0x4de23b810f13e2) (w 0x133c678809911cd 0x324c09b844119e6 0x266213847713e2 0x298209bcb7f1979)) (q (w 0x22ac2ae8a5905a2 0x1a5458b84cb13ce 0x4dc23786030383 0x2b401181751196) (w 0x2dbc187873083b7 0x32f43418cf10d5a 0x7020eec427021e 0x706056802302ea))))) (q (q (q (q (w 0x132c74782291f71 0x8c0ba81c10d2a 0x71c0db8099084e 0xa7c17041c180e2) (w 0x5ac1ac83dd16aa 0x35847268cf105ce 0x7042098d8f0e62 0x5d40ed81dd08de)) (q (w 0x6dc04c84270046 0x109c7ce8071038e 0x133c16e8eda8133 0x157455b41c188ee) (w 0x76e4f3893f136e 0xd8c1e783e302a9 0x2f843d587b70ce6 0x291c08b876f13f6))) (q (q (w 0xbcc0c441dd82ea 0x29840c4c673100e 0x2264605860507c6 0x24dc49c8ac310a6) (w 0x4dc23481db03ba 0x5d42dc81cb1196 0x7040568039036e 0x1c404c81c7085a)) (q (w 0x133c3418afa83cf 0x17040aa41eb997a 0x7744fd87b706c6 0x6246054155948e) (w 0x17041f18a611be2 0x251456188531132 0x2b40aa89371272 0x556056817503b6)))) (q (q (q (w 0x113c2aa8ab701f1 0xe40db817502aa 0x7ac23481c1015a 0x1c40e38099085a) (w 0x104c6c7873082ab 0x7ac2378b9b02aa 0x71c21681c103ce 0x25a20aac0710132)) (q (w 0x2adc2aa855d089e 0x24bc4bb81eb08d2 0x10b40e080ad02aa 0x71c0db81750132) (w 0x25447888a868133 0x2d604c80b482ab 0x192c26484bd0d55 0x10ec38383ff05ce))) (q (q (w 0x543df8a1110f2 0x2a1c46c88071002 0x5647089530aaa 0x236c26484bd19c9) (w 0x24b47b7801512a2 0x15544a4895f12c2 0x66c5b18c76802b 0x1dbc6028ad5023e)) (q (w 0x29477c8a5709b6 0x1664252849f0106 0x14042208a35099e 0xb9c2c8418988ee) (w 0x15f476d808311fe 0x5d4280818915ba 0x315c0768a2e8337 0x15f4264816511fe)))))) (q (q (q (q (q (w 0x24bc4bb81890bfe 0x324c2aa80150336 0x2d404c850108ee 0x381c1408744802b) (w 0x28441fa843b1406 0x5bc36d87bf0f46 0x3f2c4038801045a 0x3c440aa85bf033a)) (q (w 0x23844a980ad12a2 0x155467240ed92be 0x132465e8609097a 0x81c2954155826e) (w 0x1f8c03a416588e6 0x59439b88791616 0x45c076815508d2 0x257c4b0892d1ede))) (q (q (w 0x2b404c80711292 0x5744a340ed816a 0x5764ea829b137e 0x5747db8c07158d) (w 0x1dbc56a8c770356 0x1324041849f14ae 0x27d20b7c175099e 0x3ec523415d82ba)) (q (w 0x6260ba89450356 0x16fc54383a90ffd 0x66e0ba8ac3126e 0x66c1c881172005) (w 0x76c0ae83e50312 0x5760ba816f08d2 0x25e44bb815b12d1 0x5920adc15d125e)))) (q (q (q (w 0xe4408b8b0b01be 0x27d40a7894713f6 0x19a43398bfe81bf 0x52444c85c50b5a) (w 0x38f20a7c3e5127e 0xe442ca83a90e6e 0x45c3b79003169a 0x37c1f2814f148e)) (q (w 0x118410440df82ea 0x48443d859700ea 0x2acc336889d0e6e 0x1dc43d58ad5107e) (w 0x25dc4b88a470ede 0x34e406f892f12f2 0x2d4056809902b6 0x10b4038801501da))) (q (q (w 0x26a200ac0b5038e 0x1c600a84271fa6 0x192c6c18a130e01 0x1b4435686a705ce) (w 0x360c58e87008133 0x211442187bf1422 0xf9404c86750e42 0x97409940998da2)) (q (w 0x14046698dbf0aaa 0x381c24486d4816b 0xe4447789a10de6 0x2c2c44040df935e) (w 0x10ec1f080df0e6e 0x23dc3db882d03c2 0x2d405681571406 0xe4434c862d0c2e))))) (q (q (q (q (w 0x24d41938967135e 0x37e00a894f00e2 0x72c4898b9b11e1 0x10b40e080ad02ae) (w 0x259c4a781c7035e 0x37c00a8071126a 0x12f416d86aa81db 0x34442208a35099e)) (q (w 0x1c1c4d4864b1fa6 0x48628084770aaa 0x5543f084690575 0x5b400e89a1049e) (w 0x8846298e7102be 0x284409080ad131a 0x1eec4fd88f70fc6 0x26c41f28fdf0f6e))) (q (q (w 0x24d41c880df01da 0x253c4b389af00e2 0x5600a88ef1346 0x2c5a038c427162d) (w 0x8a429d40df8072 0x3b40fb80de81db 0x71c0f1800910c2 0xe47e94121802a)) (q (w 0x4844b480770267 0x78c004886101da 0xdca00ac1c7002a 0x140478840778446) (w 0x140405640ed8aaa 0x3ffa090c5550aba 0x3f5c171414f802a 0x55e0a780151282)))) (q (q (q (w 0x3b44af8f6f19c5 0x295c2438a0882b7 0x1d0c04788230eea 0x6f42c8415d864e) (w 0xf7c0ae838d0f26 0x18b417d80ab07c2 0x4c20aec32702ea 0x13840a282ad0602)) (q (w 0x251419389bd015a 0x574435809d15ba 0x24244a281a90e36 0x8c346862d13a2) (w 0x53c0ab815b0d22 0x57e0bd8ac68263 0x9cc064c0c919c5 0x1ec20b2c85310be))) (q (q (w 0x282456e80ad022e 0x16443db808313f6 0x57c0b282fb0876 0x3cb20afc15b02ea) (w 0x2b740568ac309c2 0x338a0b2c1750722 0x59456e80ad036a 0x5d4098815f013a)) (q (w 0x55c348802302b6 0x322098c14f038e 0x268449a82730722 0x5409889af1356) (w 0x1a340ae40c9829e 0x25144af890913a2 0x56e2228c188263 0x4c4435876911fe))))))))) (q (q (q (q (q (q (q (q (w 0x6a40ba83270e36 0x3e5a098c95f128a 0xe44806415f802a 0x56a0b7c13102cb) (w 0x140407c857d064e 0x2f742e18c0e82b7 0x1ee40888a9100aa 0x14ac04380850f6e)) (q (w 0xbec1f1878b0bd2 0x23740a488531132 0x56c0568b8b02ea 0x5d4348868d02de) (w 0x36343b4894680ab 0x138479684af02a6 0x2b7426780ad08d2 0x1543488023013a))) (q (q (w 0x55c098815f02ea 0x216c064814f002a 0x71c1de4055802a 0x3fe402a80150193) (w 0x335435088808223 0x3fe44dc413182a2 0x3e24268414983ee 0x8c24f87e9013a)) (q (w 0x394434885a50f42 0x1ac56381170786 0x4944dc84e10292 0x18c7d08f6914b6) (w 0x7dc55e8015038e 0x13a031c0550012 0x222c13e84710126 0x24e0f18f831b32)))) (q (q (q (w 0x49642a86a110f1 0x75c7288b2d0c61 0x2af40f187f5007e 0xfe03583270012) (w 0x133c2aa846f0619 0x8c01f809d1e5a 0x130c09281750d22 0x44403581170126)) (q (w 0x78c00a81c709c2 0x7bc0f481f3157a 0x4c403180550012 0x71c02a81ef00c6) (w 0x279a01fc0151aba 0x1d2c1a940558bf2 0x4465618ce280c7 0x133c08280a50781))) (q (q (w 0x140423b855501ea 0x8c4a089b913da 0x3c3c0bf41259182 0x26e47eb8125015a) (w 0x5d40a7803f002a 0x594671412582be 0x5ca098c5010aaa 0x2b40b2811104e6)) (q (w 0x5409290090262 0x29421a4111829e 0x1ccc6688e82824b 0x9742f8844f0e6e) (w 0x292c1f28aaf13de 0x2b4059811707ba 0x2304011812515ba 0x5400389411fae))))) (q (q (q (q (w 0x57c0ba814f007e 0x3f34640403f8222 0x1a442c880230d1a 0x5d456e81650106) (w 0x1dc640843a8167 0x27ec0ac89e90f6e 0x291c499868d2006 0x2b40b2900d022e)) (q (w 0x44401f90090166 0x216c0a7801502be 0xfe00a8d5d002a 0x7dc0e3800f1371) (w 0x222404e827c801f 0x3243468b0f00c2 0x78c00a81ef001e 0x35740e3803f00fa))) (q (q (w 0x7641b4400f802a 0x1ebc3a1874f002b 0xbdc179812b0712 0x11e0238330807f) (w 0x26fc030c1171f91 0x2fe08b80be8167 0x22643c680611165 0x29c44e6889c80c3)) (q (w 0x3262ff859b0bba 0x4464af8df112a1 0x11e4e288fd008d 0x14669812f0479) (w 0xe4405a412f87fa 0x275a098c50101f2 0x203c20987010902 0x1ddc4558e570d9e)))) (q (q (q (w 0xf841f186f50e66 0x193c693414987ba 0x16c0c0850b02d6 0x53e38d859b1156) (w 0x1edc4fd82d51f75 0xba40a8c1630872 0x20140a785c9031e 0x5420a9c00507fa)) (q (w 0xb340e688ab05a2 0x13d432281610302 0x5240a9848102d6 0x20dc6f885b90966) (w 0x20142ae8c1d100e 0x3614002861707fa 0x73c08a82de8293 0x54e49482d1039a))) (q (q (w 0x179c53a850d1a59 0x1bd44558e570302 0x54c21c83dd07c6 0x36140a487bf0eea) (w 0x185c1fe8805183a 0xaa40364149800a 0x157441b87010912 0x1dd40a98d8280db)) (q (w 0x1b447a4806d0f7e 0x22240a489e907ca 0xe6421380231fa6 0x2b42ae839b073a) (w 0x542036c617025e 0x1abc0a782e707c6 0x1c1c259864b0912 0x157440388371be2)))))) (q (q (q (q (q (w 0x10ec1ef81528293 0x5243df8775086e 0x3f4c40289e91b0a 0x1b417584270046) (w 0x15740dc83fd000a 0x15430b812f015a 0x5262fc89c480db 0x52403685f911f9)) (q (w 0x27d2036cfff00e2 0x47c32288ff1f92 0x1f0c27d8b89020a 0x34a4669826d047a) (w 0x37e20a4c945000a 0x13d40b5864f0caa 0x1fea0a7c1811e5e 0x185c6c2814f18ca))) (q (q (w 0x351c09a4157800a 0x5c447b80cf0032 0xc9c21c80ab0f6e 0x12d433c806282b7) (w 0x21aa031c8450e4a 0x18120afc2f30072 0x2acc3fe808d00c6 0xda43b889fb0eea)) (q (w 0x57c3a587430f22 0x279c48489d10d32 0xe344fa83e5022e 0x56a0afc9450712) (w 0xe340af80ab02da 0x27d41f289451212 0x22c40ab89f51f92 0x5240568117009a)))) (q (q (q (w 0x251434a8fd3064e 0x18b44af89bd13ce 0x526007806d0c2e 0x11dc1ff8e4316a1) (w 0xf745b541578a02 0x20dc0f081110e0a 0x2fc7cf87bb1002 0xa9c0ab80ad022e)) (q (w 0x1430b8d85050e 0x36ec0ab411181da 0x39c44ee808c82af 0x10ec0ab80ad022e) (w 0x20dc38e87bf0f46 0x1b4430d87050702 0x3dbc7e9811112c2 0x25444ac80ed125a))) (q (q (w 0x1b430b895311c2 0x237a076c149001e 0xf8c44c814f18ca 0x4466c280050c2e) (w 0x64761801b1f75 0xa7415089fb048e 0x58c21c8b550f6e 0x5ac15282588037)) (q (w 0x1abc34286551d0e 0x37c42dc8b9b0d5a 0x65c1ad4165800a 0x3eec1e7811500b2) (w 0x1efc3ba87511d86 0x6c1738165100e 0x32c0a7889902c6 0xe641cd800511be))))) (q (q (q (q (w 0x31941c888dd1272 0x3e434a8fd30222 0x2b45638391127e 0x52403680ed0262) (w 0x1660078d850c2e 0x24fc2ae811701a9 0x1ad46e74115936e 0x16c0fd8caf0fa2)) (q (w 0x1c1c6f884890966 0x1ea43f18a111006 0x1edc3dd87bd0da6 0x24e40888437154a) (w 0x157438d859b0c5a 0x16e30b8131015a 0x200404180d91be1 0xc9c08b80bf17da))) (q (q (w 0x2b42ae805b01b3 0x15a02dc6170262 0x53c79787b716e6 0x22940b088f70bce) (w 0xc9c5ba8ea51406 0x15e09881c7126e 0x45402b805b1fa5 0x4c40568d8500b2)) (q (w 0x524007806d01da 0x157404c40578c2e 0x2b45638391128e 0x3c03680ed0262) (w 0x16602b86170292 0x157417580d9128d 0x16c059893680b7 0x4c4056805700b2)))) (q (q (q (w 0x1b430b814901da 0x1a344f64057801e 0x1a3409c405993ce 0x319402c8391022a) (w 0xa347cb8b0f015a 0x185c0368057201a 0x296a02bc00f000a 0x71c7b6805b8266)) (q (w 0x3db40fb8e7900ae 0xffa02bc1c700ae 0x3b0447f406d9b76 0x25dc00280b50f86) (w 0x3a6419d40b3925e 0x1ff45b88df107d6 0x1dbc4fd84830f56 0x58c5ba8ec3156e))) (q (q (w 0x53a05ac1170aba 0x33c16f40d99b0a 0xc9c302809f0ffa 0x1fc17f8d90813f) (w 0x16e40e181bf0436 0xf741f68743013e 0xe4c0c0855d000a 0x227407b83950716)) (q (w 0x1fe472896b016a 0x5c400f848909c9 0x314c50f8d710a7e 0x1dbc3f285cb0e02) (w 0xc9c63e8f49105e 0x7e36881170aba 0x16c423480831b91 0x128c2f284c9099a))))))) (q (q (q (q (q (q (w 0x27c03f88fe813f 0x25dc05a889d0302 0x85c49788e512d6 0x3644bc86d1003e) (w 0x2b42ae80b5113a 0x3f4c63288e70166 0x185c7d2892f064e 0x25ac472800f000a)) (q (w 0x25a44b889771292 0x25c40e3805b00ae 0x15c4b88a7700ae 0x4bc7728c04803f) (w 0x223a02bc00509f2 0x15540b1819f00da 0x2b9c03c405b8a02 0x2d7a03fc5e7085a))) (q (q (w 0x18142c088070f7e 0x2d62aa85b90b3a 0x10f43fd8e291fa5 0x1fc4fa83e5016a) (w 0x13e4602805b1162 0x71c09e850108ee 0x3c00289e712be 0x13ac60d405b928a)) (q (w 0x1d2c04387c706a6 0x17243c88239048e 0xa74150801b0b9a 0xc9418f834d071a) (w 0x3b0c499877b0d2a 0x45c0b183e3009a 0x2d623d8ae68037 0x10b421e89d30ff6)))) (q (q (q (w 0x251410085e71226 0x57c53c40cf800a 0x133c12e8083031a 0x45c23786550c8e) (w 0x3b64fa83e5128a 0x167421e90130ff5 0x33c34a8fd301da 0x16c056801b1162)) (q (w 0x27442cd81c70d32 0x25144f3895f1212 0xaea02dc00f000a 0x16c02c40ed88d6) (w 0x71c7d089bd00aa 0x90c5dc4055803e 0x179c21e8af10482 0x11f403f405b89f2))) (q (q (w 0x54202dc13d00b6 0x22ac32a83e30146 0x201203fc5e708ce 0x18f427f8655120e) (w 0x4460028aa10b66 0x5ac72b846f021d 0x1a0c34286eb0dd2 0x1162087c7350e66)) (q (w 0x4440b0810f07ba 0x109c0118fd300fe 0x1b6c3ba815280ff 0x37c46a18acd100e) (w 0x2192087c3e50aba 0x3f4c01187c91d3e 0xbb416f82ae8223 0x2224137886505c2))))) (q (q (q (q (w 0x201400981110216 0x16e42e788ab087a 0x23f44f483e5021e 0x109c0118fd3138a) (w 0x142ae81b900fe 0x3c0e38057015a 0x3ffc02a801f00e2 0xec08e83608027)) (q (w 0x71c00989051d7a 0x4e0078005003e 0x1ccc34286eb1d0d 0x1b24079403b8e6a) (w 0x1bac7cf86c7100e 0x301471b82a7020a 0x155457383910402 0x140423b801109f2))) (q (q (w 0x1b1a038c005027a 0x16e43678ae71562 0x1814382846909b6 0x201c41b853f0a7a) (w 0x45c1538f9f0fd6 0x10b44968f6f0402 0x1fe2ae81c7001e 0x1ccc44c86e91015)) (q (w 0x5aa087c3dd07c6 0x3a1c31486eb1ad6 0x2e6c01d8ea11562 0x13cc6ad403b88ce) (w 0x1b3c34187a902d6 0x10dc5528ce50f6e 0xac233810f0076 0x69c073403b81f2)))) (q (q (q (w 0x20dc6b8853f0c0a 0xa9c7cf87eb100e 0xe4410081171266 0x2b42ae807f0076) (w 0x166c38d842d00e2 0xee0078005038e 0x2b34403866b056d 0x1c61f28df10306)) (q (w 0x226421e901311bd 0x3f4c03885b90b9e 0x24fc5618947015a 0x14008892d1272) (w 0x2e24599824280e3 0x2c69c866280ff 0x13e4602807f1726 0x39e002813d0a02))) (q (q (w 0x45c2ae80431be1 0x5840d18c528087 0x136c47185b3014a 0x1c7444d8d71087a) (w 0xe44002896111b2 0x43e2dc81170aba 0xf94052843d1535 0x314c29581a3040e)) (q (w 0x2a6a088c117000a 0x16cc6be84ff2026 0x43c08881610942 0x45c2ae8391000a) (w 0x83c011410f8b72 0x39c0568043021e 0x4c01d80710722 0xee007801f00aa)))))) (q (q (q (q (q (w 0xd8c45281051221 0x71c27c805b180a 0x2544009801f001e 0x2d422340718076) (w 0x179c21e891311ea 0x1c40568933114a 0x7c0e38201085a 0x24dc4a8800f000a)) (q (w 0x1c6009803b158e 0x1c1408286cf006d 0x140427c8555180a 0x9ec2b08706806f) (w 0x1e1c15d826308d6 0x93c00c87d50fc2 0x39c400e817102da 0x2b408b822118a6))) (q (q (w 0x23dc3f18a11006e 0x3f7c3db87bb13f6 0x1c434a89bf07ca 0x25444798937158e) (w 0x166c316803b136e 0x3c00f80550026 0x18143cd83788033 0x2c68885b904ba)) (q (w 0x3014082807f1c8a 0x4427c85550722 0xee002813d0a02 0x1c600980192019) (w 0x12c3ef81251635 0x2b40388b0f04e6 0x15400980050076 0x39ec00c800f003e)))) (q (q (q (w 0x37c52d40138032 0x7dc73c81f7038e 0x4e0e380131eda 0x18ec39c40199f4a) (w 0x1fc722800b1a22 0x140423b84f90aa6 0x25cc7e98005027a 0x3c00f80190d1a)) (q (w 0x211a01dc01312e2 0x11bc01584cf0106 0x1b1a015c5b908ce 0x2b9c5588da90dd6) (w 0x16cc0b08ab708d2 0x20c58d40558402 0x136c27f8c1b11ce 0xac02a4071800a))) (q (q (w 0x1f8c6ef402b925e 0x37c440387fd0eea 0x3d4205ac55d0b72 0x29430288e7087a) (w 0x314c4fd81a30ffa 0xac05a85b302c2 0x2b42ae811700e2 0x3f4c34689730076)) (q (w 0x25a44b88977003e 0x140098019125e 0xe40bb4019801e 0x6452d8fd30d1a) (w 0x71c009897112d2 0x1764476870e8027 0x1af445540198bae 0x342c5fe8127003f))))) (q (q (q (q (w 0x3d044ac89e70216 0x8c05681c70d2a 0x2e042848555084e 0x4c30b812f13e6) (w 0x109c0118991001e 0x1332015c427161e 0x118425185971872 0xbc44f4403b800a)) (q (w 0x1a547a0895913ce 0x109c011803b0a12 0x183c30b812f07fa 0x34e438c86090aaa) (w 0x4c0e3800f0056 0xe82015cfff1f4a 0xac01dc1e31c32 0x1e5a015c00f0026))) (q (q (w 0xcd431488a10172 0x14241178e9f0486 0x176c00281930946 0x13dc12140b59546) (w 0x1405a843d00f2 0xff480240b58bb6 0x176c30480b509be 0x109c01181c7000a)) (q (w 0x2d6007802b0026 0x58c28482cd1f71 0x71c0c988ab0946 0x37e34a8959000a) (w 0x102c0858d0b039d 0x37c39b86bd1e82 0x25644f389e907ca 0x1c6430485550d2a)))) (q (q (q (w 0x15c05680b51a72 0xac00984270046 0x109c0118991001e 0x3a7c3fd402b9ffe) (w 0x3c01d802a80af 0xb64668402b8026 0xee30488a102d6 0x1eec7cf883717f5)) (q (w 0x256443c80bf1fa6 0x29445f640b592be 0x2d419380df9f8a 0x2b415388ff088a) (w 0x3e42aa8b670a12 0x146c28b8111b6 0xac009800f0bb6 0x113a073cf97016b))) (q (q (w 0x320422f410f81f2 0x23dc34682230f6e 0x2dd4728804f02b2 0x164587839118ca) (w 0x2b4073810f022e 0x185c55180b5051a 0x4c015800f000a 0x8bc2518508816b)) (q (w 0x33aa073c0050326 0x23fc2228c991a06 0x10f403c80cf015a 0x39c04a805b0e6e) (w 0x155455180391736 0x10b400785db0c12 0xac0e38013016a 0x1e604e879680b7)))))))) (q (q (q (q (w 0x334204ac70b0b5d 0x2542cb846f0e56 0x1e40738737087a 0x2a8c216805b1676) (w 0x71c2ed80b50c12 0x3c002802b0026 0x21e43b180cc80b7 0x45c39b88370ee2)) (q (w 0x81c1fb8705017e 0x55c30d86d1015a 0x23844af8f6f12c2 0x3e42aa86170b36) (w 0x16c69c87190c12 0x2d60158013001e 0x11141bb8aa7086d 0x58c55b40bf91fe))) (q (q (w 0x2b4264806108d2 0x2fc284857d0946 0x2d41938555040e 0x34e438c860901f2) (w 0xac009800f00b6 0x27d47da889080c3 0x11141bb8fc911ee 0xc9c030873711fe)) (q (w 0x18242aa80f9016a 0x4c0078d390e32 0x4032030c02b00b6 0x3e5a05ac0610056) (w 0xe4480440bf80c2 0x3f240b340cd9fae 0x2d408b80bf019a 0x185c030828d015a)))) (q (w 0x90a030c05b0056 0x10f42cb8bcb2026 0x183c0738095043e 0x10b438c80390c12) (w 0x403401cc0051a72 0x4c015805b00c2 0x5ac1c7001e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,12952879201),(2,1794187),(3,1080944732324888602),(4,1761313),(5,990912328974418034),(6,5132066191570108750079871444246587),(7,9150625511933514039327),(8,986406528108871734),(9,9150625515232048922655),(10,7890565455356656166736593024065546),(11,655982928687447190461191453792585667787646144423154368526),(12,8523409193480704680050),(13,85315159272417455037011896745006965187313896180146205),(15,1013430322413256732),(16,14362787926),(17,1425454),(19,136904701649097),(20,1121520014421336178),(21,9150625497639460200479),(22,12953305118),(23,7114334241),(24,1040455773166420142),(25,8486511185786645037089),(26,299616250035522591037837475895),(27,7626953603620931740164171552456759),(28,343045836812808014351501932188953115607154),(29,72846304040974338255061167),(30,517287690242628605853346771535619414253600),(31,86062899969516624201809365889015948418143135778086922),(32,9298275986130812846194),(33,2454453841690654906408572048113695),(34,986407080079573098),(35,309517049934652081046535880710),(36,616566985867926131068355354738),(37,131956093378672),(38,29318849468124207614500886),(39,72543850833281343355224119),(40,8301899611169641209886),(41,1139547609687883890),(42,1551065846069196328490528982953665530851216154434589687839),(43,9150625472347940929656),(44,16644964472),(45,626472621802479081549000343583),(46,1414163272303001611),(47,19109802627395240610011181250072821792),(48,614088082036018818246244565023),(49,4817131121846527992575238000453777203944292386),(50,9335047902377999753249),(52,1884353),(53,12214255649),(54,1040451925010210969),(56,314457298931395582115399802285918748139542),(57,13651113095330942828587),(58,12618117929805699014681),(59,139103321694353),(60,1040451924674338961),(62,105563720744993),(63,8523418197377129046154),(64,139103322177639),(69,623979814991158923319480418335),(70,1010262439826583786834803482646),(71,4125806661722910743014263376384913609589063714),(72,1040455773166510262),(73,39881403891125029711675979202895814680),(74,8302025745498407362674),(75,6494042131851751071879),(76,596724882332046277840820723744),(77,8855446067260836151329),(79,542279700448223051470881423391),(81,1044893392028704815),(85,284745856294081232413839851546),(86,14362820694),(88,76473450412166855472857194),(89,337598494028316098350829394120240880156731),(90,614088082036018790757715673119),(91,9731956782),(93,16174424110),(94,1787984033285242952),(96,3624255521),(97,1008911880251301921),(98,132503030833198),(100,37389020336248933952370309821897105430),(102,74962256118053577792364599),(104,56826809262115181792102282274938617926),(105,13490045063),(106,2454456320291001043248023547076630),(107,9335174024612539990130),(108,42041866001036592835398784237108879475),(109,5132046386646207308121320438808690),(110,2776769485512112659190157602347036366623424530),(111,19109437506872687577768079187331244054),(112,1282428977316339724492996123221196230229229599),(113,1121523314097201198),(114,1292581477405605903),(116,309514329630174497402702463008),(117,284745856257174233466464870422),(118,465562444443013542663857479683499828068358),(119,9335174030106943537182),(120,100059182383134),(121,139102986346675),(122,164715609056293214607369159134857245483030),(124,14564114486),(125,86745039725303814443991066),(126,66497856869814173953056908),(127,1121520566727778418),(129,8338914727844826472562),(131,16107888782),(138,4543710397966523325293126517981215),(141,252553672137058329290067755014),(144,1040433776624935001),(145,123709488111773),(146,1080960127635415152),(149,52174531574135881825906638357912756270),(150,11806208973589176360985),(152,571996610391573586907226447931),(154,93695994163116321102151711),(155,14832844998),(157,614090802119094960404421672990),(158,8338914727845095194738),(159,9664471073),(160,279803767026875183949909409798),(161,131956831862838),(162,284753715345052498620269723679),(163,16644882552),(165,1035927980457254935),(166,5801308946536808517059803033034783),(170,596755109056578810780854976544),(172,16107405340),(173,86062534449152447851824828839845156601116689093091346),(174,11601224276475768768470177866736542921750614166983051638464529),(179,16913399932),(181,14228750536),(185,15033311328),(187,8855301933377975492641),(188,337597330264126235231457091032810304815133),(194,571996606923162335193107718166),(197,1121530463137489065),(199,1824012830304206920),(200,9187564043225642967215),(202,1139547611097399488),(204,626464158805286995980201558130),(208,5132066196709777698117437411999896),(214,1139537714418999449),(215,139104395567159),(216,981890277923102751),(217,309521584070432314625576140826),(221,2454456317570696583682623694700575),(228,12482723887),(229,76473450461721847892721821),(232,8523413693776897589382),(233,9335174015815440072885),(234,139104932864160),(236,14351814606019314769930),(239,139103322218696),(240,11806461178467179749408),(242,1080947477815173175),(246,1747451636638908488),(254,13873000950870357991480),(258,711652313672458273),(259,1135012671697158205),(260,14631403591),(265,1751918947952836614),(272,299607786041985620508739362830),(276,132506251894929),(278,299610809352780439751368302624),(280,1044962122311000233),(283,262473513392659557448776220682),(286,91819019944070),(288,98416089710726),(289,124804368777350),(295,15089702383366206349318),(296,33853944816845430664527916),(297,9335174030107346280562),(301,1139544860841803964),(305,10847144907794660253702),(312,626470506182407361891413753970),(319,15100805262),(324,9187564043226314096814),(325,123706937647249),(329,127006882013353),(337,1393949039022681677936019624959045249339228186),(339,102266125508746),(343,64470093344386203849759068954793607185),(344,123708749914265),(348,1414190210337841178),(351,138554640236686),(352,136905372786861),(353,312071160099040055815785258366232608255925964108963857),(354,4868318102953192130084776423186457),(367,14351832620417824284678),(370,11437526309087280939033),(373,309521584070535900715809177632),(378,1121520017105748125),(382,136904298463389),(393,1085491219684401312),(404,309504657079788835163043348512),(405,2312442299146564760276648040136722),(407,1121511768218574962),(408,15053106169082507141192),(410,100617327632498),(411,102816350888050),(412,837769598330101906),(415,950361788171845811),(417,1966273),(418,36572035410388216220696601),(420,299616248301339463385859964953),(430,1581163),(436,963203790936997240536834424849),(440,963870386419859479),(447,100067437764751),(449,14020088512500852293692),(450,475425196925401661345327464598),(459,309519467786282299260091490318),(466,36574286156377732552253472),(468,126035128862779262621941786),(472,136904701567180),(475,139104932905062),(477,299616248522722925113529073690),(479,126456051884086),(490,1085495068377948360),(499,1139547609016713330),(505,14429511726),(511,119311441690777),(512,1139535512979595432),(514,1139547608681250930),(517,95667175546895),(523,1544801199621603384),(537,1121528812594921645),(542,990912325082046578),(543,139103657795805),(544,127008224501964),(545,596748156220379451823827910800),(546,1013393482733314071),(549,136904701649111),(550,123709756735688),(551,139103724904664),(552,9335174030110903165042),(553,9335174030110165229682),(554,846816880043695580120248672326),(558,326709456805972643791691455264168085807130),(561,1117025214175854790),(562,1139531116678127770),(563,139103053766856),(565,1468229558448218118),(586,114859537981668596111482906),(587,76473745564587181741637746),(588,118211728687243),(590,1134992875118633051),(592,794823699591872109683300106262),(597,864787346327044129),(598,15033966688),(603,1121523315976298665),(623,1017933924591100018),(627,12470404365078758055954),(628,1080963976730959895),(630,792357796619728951528634794016),(632,5111627788827380079354760867504160),(633,120410819158130),(636,120410953375858),(639,120410684416114),(640,15503917271),(641,136904298930380),(642,963886882650996851),(644,123709622419609),(658,1139544861982859464),(661,19647258430245742634549270),(662,136905372786903),(664,27506087995559712257204246),(669,9150598490337225998488),(675,136903762043084),(676,9335174029560409325768),(678,1139547610761887925),(690,9335169526511208865992),(691,131956832157786),(698,9335174018015335997554),(706,15436873824),(707,1950076232918024206),(716,1117015867454496920),(725,136903761952921),(757,123709890822301),(769,139103053611165),(771,98968060395688),(774,1139534415279685789),(777,4422040718791956252649551070421024),(779,1859699),(780,1884387),(783,277330306866150144393750085666),(786,9335174030110500823154),(788,1139531116543623282),(789,1302635),(798,9335038901779036323954),(802,1139531116342476954),(804,139103321989273),(813,1121530463137374361),(815,136905372663977),(822,940939013525403961419945697309),(827,37783101318056363772248104),(831,16107044894),(835,1139547611030061237),(837,138554640236765),(850,9335169526511208923336),(852,9335137995266167873751),(856,1121520016971997387),(857,76171514199764863985188979),(860,1121523314298642585),(863,134705409581170),(864,136905372278830),(865,134155586912370),(866,134155586650226),(867,134154512908402),(870,124258908258418),(879,14905527722240192970804),(880,136904298438801),(881,139104933027954),(882,136905641074802),(883,136905640812658),(884,139104664330354),(885,139104664068210),(892,1693481561116835896),(895,9335038907827155951770),(901,1013430327245988043),(902,2398324453952576544793),(903,69823546729544850863652978),(908,123709890977992),(916,9335156003616356540603),(920,8043744285425212391538),(923,15100780697),(929,14315123789751604543522),(933,15089887040847405711394),(934,139103321710745),(935,3514655),(947,1139547061341700301),(948,139103321661585),(950,1139544862251253964),(953,1121530462063755417),(954,3547423),(959,1966310),(960,2398324455051618361358),(961,3186983),(971,127008291586190),(972,98967590600871),(975,3449143),(980,3383611),(981,3416379),(986,711649014735487006),(991,3547457),(999,126453636219014),(1001,9335173996571838972018),(1004,136905372278929),(1005,3187027),(1007,1080944184179867760),(1009,3383639),(1012,3514711),(1015,126458401571018),(1016,9187564042676491477192),(1018,864778000075456545),(1025,3514721),(1026,80273610948714),(1033,277331515939561726010775109666),(1038,3416435),(1039,3383667),(1040,16912449583),(1052,27808651491856696255627278),(1055,3416445),(1059,537320986753730234229943689230),(1060,94905288935630121780789279),(1063,9187564043223227007144),(1069,16107913306),(1070,123708481200285),(1072,864777999537676319),(1081,139103322169504),(1087,1121528813870129327),(1090,9335174024612942643314),(1103,160949132097927575430135726094),(1107,75264155662188648540119154),(1117,9187564043225642893426),(1120,1966127),(1125,139103724904669),(1129,702640713820807199),(1132,4612122915974116999197),(1133,123709823836364),(1139,864771402066083904),(1140,1414234190802993178),(1147,3383607),(1151,1116998272919207993),(1153,11806208973589243494429),(1154,1008911880251703329),(1157,711652309847171095),(1159,115460667252850),(1161,1139531664151781490),(1164,14020088505352482938909),(1166,14631510217),(1167,37782916774043986778521632),(1171,11843895192582221398072),(1173,569518310358178036727345963040),(1177,26296534919090934823247901),(1181,8855477611153750958195),(1198,8855446079355061403737),(1210,9187564043223428407410),(1219,1121523865665069209),(1224,12885426223),(1225,10603585566),(1238,12618009843414642122777),(1254,37781108803955435071840278),(1255,139104395993248),(1266,2535585955985303143781221217329166),(1273,1139531116610953331),(1276,16108011694),(1277,3383583),(1280,1884334),(1281,11437373169657520209951),(1284,10551947470165694996502),(1285,13557424273),(1288,3449209),(1290,16107372568),(1291,7708108006276379231926934898696224),(1295,10551929453568162258958),(1296,8486484160886587252763),(1299,1654799),(1306,15503909066),(1308,79172421369953),(1309,14430052491),(1313,9150449851754554531870),(1315,86441553801713007995387935),(1322,16108011627),(1323,10551947470165694996494),(1324,86441775180659589822799886),(1325,1008911880251637793),(1326,842271545871089778),(1329,792357794553666578273781809182),(1339,131954281111616),(1340,19647258394216945615552526),(1341,113643639274792352479641625),(1350,29319845736440270149992480),(1352,3383643),(1355,2580767),(1360,139102919434394),(1362,36574286084320138514333728),(1363,2629943),(1364,19647073926779507122053142),(1366,2810167),(1368,1139531664017686696),(1369,3449175),(1371,26599578080272879938953242),(1373,2547999),(1374,14362001441),(1385,1139547610090455154),(1386,3416411),(1390,15503909006),(1391,1139547610493419634),(1392,8855419042361449373723),(1398,26599578080260235488051214),(1401,16107421726),(1404,8486340029205837258813),(1406,1134992875118403645),(1409,118211795427475),(1410,16174620839),(1411,1966183),(1412,8486340030308973068315),(1414,132505715417264),(1415,1966254),(1418,15033172015),(1419,15033811040),(1421,15503310983),(1426,7084382987553988771984),(1427,37783211994006760236449824),(1428,37783211921949166198521888),(1432,1121528813870317752),(1435,1884319),(1442,15436283928),(1446,1116998267818156087),(1447,13651153631026661179442),(1449,240186664156269352916145717279),(1451,1116994970222682142),(1458,14430060745),(1460,284753715345052498620337020953),(1462,990912327095312498),(1464,11585073225236054728730),(1467,15503794318),(1472,139103322202328),(1485,132506654728361),(1486,13557424287),(1500,1017933926738837618),(1502,15827824379233628250182),(1506,963853891262038105),(1519,10551929440923711389721),(1520,27808651491856696322809878),(1522,309504657042854804172140847118),(1530,136905372786864),(1534,10551803340134145040406),(1538,127008023134358),(1546,64382089016960390979043464),(1548,16926990841650492131721238),(1550,1085494518957400233),(1552,15237528569424879747159),(1561,123709554942105),(1567,1654919),(1570,15101296673),(1571,15101296729),(1572,12214255663),(1573,126458200129675),(1575,136904298954967),(1576,9335169526510537777267),(1577,10551929453568162258970),(1579,138554640236747),(1585,1121523315976364201),(1586,127008761045127),(1587,1121530463808970968),(1589,1139547610761887858),(1591,1121523315305160857),(1593,136904701657289),(1594,616561847416868611005405929655),(1596,8043618185727237677083),(1598,126035128903319903525101618),(1600,864770300876505137),(1601,1121530461929537689),(1605,73752592536779443454320793),(1606,1135044011469996236),(1609,127008425853143),(1613,9150598488137263218840),(1616,136905372827879),(1618,123709555220633),(1619,1017931725836279922),(1624,126458535788749),(1629,15906480270),(1632,1163339),(1633,138554640236748),(1635,15503450247),(1638,9187564043225643262066),(1639,127000640020519),(1640,127008157278374),(1645,123709823361169),(1647,2398346975798534291481),(1648,1135044011470151901),(1650,72846488039968136470396960),(1652,299616249518986732073845473305),(1654,11437499272096421175334),(1656,626470506182420867191395434640),(1657,108863329386635),(1659,132506252083360),(1661,118211594018951),(1665,849303339624973870246088081440),(1669,86749319432977109074837529),(1672,127558852731046),(1674,8080642293663725174896),(1677,9150548933144977547322),(1679,684613670927802423),(1681,1139534964968824946),(1692,138554640228553),(1694,1135043461714329742),(1701,1139540462862295195),(1704,1121528813870399654),(1709,777500097263769101223275757627),(1710,16107700288),(1712,132506654679185),(1715,5050916748228279694503531184914461),(1717,1139544862318362829),(1718,136901546647641),(1719,1139534415481421978),(1720,12617969311018801094687),(1726,11806479192865622130720),(1729,11806479192865622065184),(1730,9335169526510470668403),(1731,1139547610493149365),(1745,616566985867709920896671506464),(1746,810742502202261534),(1747,76473561092630749182853276),(1750,130306826453197),(1753,76473745654662473360932978),(1757,127008291610829),(1758,139104395583661),(1767,103375185313602399407587400),(1772,819750800968704143),(1773,9150296712869919252510),(1774,1622031),(1775,103373709511025554413051926),(1777,132506251927705),(1787,1121528814205984944),(1789,15436333086),(1790,2028471242300489109506482273075206),(1793,1008923974476578905),(1799,119860257472650),(1804,123709756276893),(1807,136904768463029),(1808,96217066496030),(1811,1008925627905581208),(1813,131956831895610),(1816,138554640236685),(1819,124806650757288),(1823,1139547610493157490),(1830,132506654736553),(1831,132506654875817),(1832,11437499272096421175318),(1835,98967590600810),(1837,1884207),(1840,9187564042676491477209),(1843,1035926881885814886),(1848,11437373169657520111647),(1850,11806208974138932191257),(1853,16107962464),(1854,710595718614070529746301829142),(1857,9150688561780017922200),(1862,1135026959979126877),(1877,1139547611097522381),(1878,1121530463808970936),(1883,1121523863517569138),(1884,124805241258122),(1885,1855545173246181408),(1886,1008911880251736097),(1893,131956832206944),(1896,1531950),(1901,1085494518420791472),(1910,1040455771018895529),(1918,121510330515570),(1920,16913318012),(1921,15436562490),(1922,15436316700),(1923,15436824666),(1931,136355549855864),(1933,139104395952301),(1943,1139531116342124698),(1944,8486367051903113371681),(1948,15436611648),(1949,10201391128),(1950,1884343),(1952,10200932376),(1953,1499182),(1962,1302574),(1963,1139547610090717298),(1965,9150296712868308394014),(1966,69521130730605173451858054),(1968,13288988817),(1976,864778000343957537),(1982,15237528551280588808214),(1989,1085494517279613073),(1995,16107651130),(1999,8782716688776668839248514517295126),(2010,124528251295934270784405529),(2011,309512515282083774287235506190),(2014,963857191877664907),(2015,42041297796418856933272514776873041942),(2018,284752808613717738307371589654),(2019,284752808613717738307371589657),(2020,309519768837001462063827255318),(2023,1139547609687761010),(2024,139104932995288),(2025,1425515),(2028,1932061834408574990),(2031,96718677800160054364004384),(2034,131956831944768),(2037,8301958176656629891105),(2046,16711606407),(2048,127008022847647),(2049,309512515282083774287235506198),(2054,16107618358),(2056,1967609152768158539089066319929359),(2058,1085491216999776401),(2060,8301904116411758010391),(2061,11745239115),(2065,9187564043226314186934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6628080190129 0x14ac7cb816302b1 0x15842354095840e 0x93c6b885410faa) (w 0x16cc11a801d09b6 0x23dc3f181611ce2 0xf943db852b0442 0x3e5c02c81671fbe)) (q (w 0x45c06680950bba 0xe405a8019015a 0x18b40e3805b00c2 0x1660158013001e) (w 0x2b447f844501bd 0x2e0446d85550a12 0x24bc4a483271b0a 0x4c2ed802b00b2))) (q (q (w 0x1644b88a77001e 0x23fc0c28fc480b7 0x185c30487370aaa 0x3244e6889d022e) (w 0x239c05980ad022e 0x25e434a802318ca 0x4c30b832700b6 0x25dc4a4800f000a)) (q (w 0xac02c892f12e2 0x45c038805480b7 0x18242aa842d14ee 0x2b44b881c70bb6) (w 0x29da02ac92f0032 0x25c402d80550072 0x4c00781c700b2 0x386403e402b8056)))) (q (q (q (w 0x4c01581e3038e 0x4e781800f801e 0x3cf2015c00f028d 0xefc49f4055801e) (w 0x156007805500b3 0x2840528b031009 0x2d942b2816b099a 0x16e0ba83491112)) (q (w 0x70a030c4c708c5 0x5ac033806f0202 0x19e2b286030952 0x19e0338a3b1c1d) (w 0xd24444805b00c2 0x16e0ba83bb07ba 0x5c0418067144d 0x1a4c44389c111f2))) (q (q (w 0xd2472d802300b6 0xf7c1ee83270722 0xeec1f18f0507c2 0x6ec0568f0702ea) (w 0x154007802b1e0e 0x5e00785850026 0x133c27d80a50f9d 0x119478286ff1e5e)) (q (w 0x2804002816102c6 0x4141ff804480ab 0x1541a48c191112 0xe441938115015a) (w 0x1cc1e8405b80b2 0x187a030c7ab103a 0x10ec38287030ad6 0x1b3c03087b9105e))))) (q (q (q (q (w 0xf8457c85e70e66 0xc9c1dd83dd07be 0x18634988f90722 0x136c08b855d1f7d) (w 0x2c2479780ad0bce 0x1a4c030816100aa 0x109c02c839100b6 0x1a6400781c71402)) (q (w 0x4c00b802b1b0a 0x3c3bf800f0b0a 0x11a00bc00f1e02 0x5b4246811318fa) (w 0x3f2459487b902e2 0x3f7c0d983a505d6 0x3cf402c83270722 0x5c1f2802b0da2))) (q (q (w 0x3c2c2800f1e06 0x22a439b8886802f 0x35ba02dcf3b008f 0x5d429e8f0709b6) (w 0x2f7c08587e302c2 0x18242aa8fb51a16 0x2b45a28061887e 0x18243b386a90a12)) (q (w 0x5c0078f03087e 0x1dfc0078f010056 0x19d45934067801e 0x1c6623809880df) (w 0x2ca41c8842700b1 0x396c01180710b72 0xac3688f0307ca 0xae0338017001e)))) (q (q (q (w 0x3c5c1c884270285 0x58c2e8407393f2 0x2f415c87f902ea 0x1c0c34d848d04a2) (w 0x188425c87a91422 0x2c9c28a87b70f76 0x1cc1758d7d1652 0x1b4471583e514aa)) (q (w 0x17fc033802b1e2e 0x3ce200bc00f002e 0x1a9200bc017001e 0x1864691846308da) (w 0x1ba406986a48057 0x19e36686c30482 0x1ce31186210e41 0xaa04cc2210159))) (q (q (w 0x3d2059c00f002e 0x1640a5855d0722 0x2cc05685851e0e 0x5c0098f3d038e) (w 0x12a43f740b3801e 0x24743b386a91896 0x3c059843f0c12 0x2cc007877e8167)) (q (w 0x3c780800f028e 0x2d60b084a08167 0x1c1419c84db121d 0x20dc21e89131f7e) (w 0x24cc7cf85b91e0a 0x2b40a5855d0086 0x3cf402c813d0722 0x16a021c619038e)))))) (q (q (q (q (q (w 0x32c403089330a12 0x4f45c08391015a 0x10c213858500b2 0x18645008dbd054e) (w 0x3c0098147000a 0x3c3bf80170166 0x360a021c00f1e02 0x21241e780730656)) (q (w 0x32c3d5883f0f6e 0x27ec1cd83910732 0x295c7db87cf0ede 0x5d404180a1014a) (w 0x5c0a38f071a7a 0x24ac01183e50e36 0x71c00780130086 0x45c08380ac80b7))) (q (q (w 0xe447db90030106 0x159c78b84270286 0x71c495802300b6 0x16e0218013001e) (w 0x162030c0b50a55 0x1f3c26f81030132 0x28040028083014a 0x3c30c81471a7a)) (q (w 0x10c1f2871b002e 0x3c3bf805b0026 0x3d82009c00f1e72 0x27406380971eba) (w 0x1a5c76580230612 0x71c019890514b6 0x7dc00481e3001e 0x7a402340178026)))) (q (q (q (w 0x4054445404383de 0x2182023c1e30fea 0x11a02dc1c70452 0x1a3c34b80230e6e) (w 0x71c03e80170086 0x5e00981ef001e 0x3f9434b80bb10c1 0x3c009801712de)) (q (w 0xb6418c4013838e 0x5e1608bf5160a 0xa3c66883d50331 0xb045fa8eab002e) (w 0x5e3298e3f15be 0x1c4a021c65f1175 0xe12023c6e70766 0x1bbc0b540738d7e))) (q (q (w 0xe3417c843a812f 0x27616087988133 0x3282052c57501ad 0x1bc6fb40b39b5a) (w 0x6441f283870d9e 0x3e44a38b3118ce 0x2d6367877280df 0x46a05ec68d11f9)) (q (w 0x5b41bd8279046a 0x74205fc3271ca2 0x12040b540c78486 0x128c26d84f31b9e) (w 0x93c2da85b30faa 0x1b9464140c982c2 0x201c0418586819b 0x2c2dc860515ba))))) (q (q (q (q (w 0x14042aa800500fe 0x1fe27c8c05020a 0x279a067c35d0005 0x7c20540d39a3e) (w 0x34c37c401f9fa6 0x128c6ec82b10c8e 0x14fc23484c9099e 0x393c4f3841b127e)) (q (w 0x284400189b7161e 0x32945e240d39566 0x37e00189b70aaa 0x1dc450f8bfd003d) (w 0x45c20e80df01a6 0x24fc00189e7136e 0xe056835d0836 0xe001835d12b1))) (q (q (w 0x106c00186170121 0x6403f84ac803f 0x106c001801f027a 0x47c09480c68007) (w 0x8ac6748876803f 0x182430880ad0b72 0x24dc49a8c790a02 0x24620d80f9128a)) (q (w 0x19246f1822909e1 0xc9c0ba83451e82 0x2c5c4ac89e71352 0x71c7e980230836) (w 0x33c0018b0f0122 0x1cdc112853a8123 0x12c41c98812818f 0x2f8424a831f1cfa)))) (q (q (q (w 0x12744e683ef1232 0x1eac0ba88fd13d2 0x34e455876f107e 0x2c672788cb0161) (w 0x31c08b80d3148d 0x26a44f38959015a 0x406424f8838818f 0xc4c51a8ddd093a)) (q (w 0x2c406384770246 0x1a4458b89591352 0x24449f8b0f0046 0x106c00180cf1fa6) (w 0x2f8480d88648007 0x56416185c50cda 0x1eac42d82cb038e 0xa048c83f15aa))) (q (q (w 0x185c8114003883a 0x2c600183430836 0x3f4c72782c11cad 0x2c443f86531d6e) (w 0x2c5a001c0030686 0xc058cfd3005e 0xbc4db40c7883a 0x33e1c38a02805f)) (q (w 0xc5c2f58fd311a5 0x273c67b860f1a72 0x31c1a1800303c6 0x14442734003883a) (w 0x1d2063c6bb0d6e 0x21e468d8395082e 0x1a2056c0ad12be 0x14bc36340038006))))))) (q (q (q (q (q (q (w 0x34e5ce802280d3 0x3d5a06fcc650fbd 0x2222073cad3067e 0x1a2a07ac9e700ea) (w 0x39843f886090cba 0x2a616580a88203 0x10b2081c2cb0631 0x28401141078596)) (q (w 0x29e05380228143 0x8a085c2cb1649 0xb2c678410f9416 0x45671080228223) (w 0x8a08dc2cb0511 0x3e2c011411d896e 0x48e1188022823f 0xc2093c2cb19e5))) (q (q (w 0x110c01140318596 0x4be80080228253 0x102a099cc650045 0x12ac01141398596) (w 0x1ce16580728287 0x8a058c2cb0161 0x2e6c0114125824a 0x37e06f8022828f)) (q (w 0x8a037c06f0045 0x1e4011403b8076 0x8e048802280f3 0x1c52048c0091579) (w 0x8204bc659012e 0x5262aa855f0a02 0xb20a7cccf05c9 0x342001c41f0006)))) (q (q (q (w 0x2a943db851b0fc6 0xb61c881e1045a 0x3460f1860d00f9 0x9fa0a8c73700f9) (w 0xc0834153814e 0x188c30e86b682af 0x5967aa88be82bf 0x140a0b7cf551179)) (q (w 0x346068858f1fd6 0x5ee0f182f51889 0x27ec3db86a31b05 0x60e0bd807c82ff) (w 0x6165238a971091 0x200c3db883d0079 0x296a01ec7af0f52 0x280a0c4c0bb1eaa))) (q (q (w 0x21c20c6c437154e 0x47c64d41918e6e 0x47e00481e3040a 0xde20c9cc211059) (w 0x160c2804197955a 0x23e04c808e8333 0x25e2d580970e2d 0x26a04cc6a302b5)) (q (w 0x16fc6d1409b8d22 0x31bc1d9884e82b7 0x50a0cdc5ab1662 0x13ec3e7417b82f6) (w 0x67e05b8cc0833b 0x4b6444812d1155 0x314c0b8801d017d 0x2fe09a8117143e))))) (q (q (q (q (w 0x15220d1c0031ab9 0x3d5452141a793e6 0x6ae7aa8af28353 0x3e3bf8003001e) (w 0x29c57987811429 0x185c49d8add0106 0x20743db808e8367 0x1e7447b83df07c2)) (q (w 0x23e1938a03031a 0x574298819f10c9 0x1c6c4f9885b09c2 0x842748af30dfa) (w 0x3e5c193800f0366 0x27141b5877f0346 0x22220aec68d11fa 0xe1c0ae838f012e))) (q (q (w 0x1a344e288fd011e 0x8437e871b0c5a 0x3e5c193800f0366 0x2bcc1b5877f0346) (w 0x51422e895c811f 0x180c0d3885b15c2 0x23c4dc804d02b2 0x185c6398af309d2)) (q (w 0xc9c00781b30042 0xdac3bf81a31f2e 0x25e1c78b68809b 0x512026cf550099) (w 0x77c002885b188e 0x31cc579808f009e 0x6cc01086170266 0x68c7cb8327001e)))) (q (q (q (w 0x3d54026836b0efe 0x7dc0688e7a809b 0x3d540018af30026 0x262026c1a3009a) (w 0x2f434688050196 0xc9c1f2818d071a 0x1402580de809f 0x216c002804f011f)) (q (w 0x4cc0d98021030a 0x18b430b836b15e6 0xc9c02681670efe 0x3d540018d5d1f2e) (w 0x26e47aa8176809b 0x4a027c02f0d1a 0xc0278af302f6 0x1360268f550133))) (q (q (w 0x6fc29380f70a09 0x132068c5e71e5e 0x4c0b7404d9182 0xd5c34340df8006) (w 0x1341b58ad301ce 0x125c067802081ef 0xdac02984050762 0x33e7aa88d080a7)) (q (w 0x576001801302c9 0x231c09d812111a9 0xdac3bf80030026 0x43a09dc8c11eaa) (w 0x180c3b6872f097a 0xba05bc0b716ee 0x4c33f813b0d1a 0x1a3451c413b8006)))))) (q (q (q (q (q (w 0x3dc30c86e3016e 0x27ec75d40b7809a 0x22240cc802118a6 0x5640b183e319be) (w 0x3e5c1b580b70d1a 0x68c09d80f70c32 0x33403c40b782e6 0x2de05b81aa819b)) (q (w 0x2b7457080070249 0x1e7aa88d1014a 0x4946358cbb0ed9 0x296371804b0bce) (w 0x1eac3cf88e900a5 0x3743b78771064a 0x3e5c42d8ae1148e 0x3d5446880070042))) (q (q (w 0x4ec07b8619016e 0x22b2029c36b009a 0x14c2cd80a50036 0x278c4e489011f2e) (w 0x25cc4dc80070042 0x2dc7aa88d10006 0x13409d80f70c32 0x2304001804f06d6)) (q (w 0x6e7aa88d6800f 0x17842c484f31915 0x59a029c0790dca 0x400c42d4079800e) (w 0x36ec467838f0212 0x6641d8812f1112 0x287c0438140814b 0x5c402989fb10ca)))) (q (q (q (w 0x14ac04a87b702da 0x2f41f280031afa 0x2940108117000e 0x68c3bf80790d1a) (w 0xdac0268f970276 0x27ec1278c52800f 0x247c3db80870662 0x32044328d8314f2)) (q (w 0xe1c1c68677019a 0xc2ad8557000e 0x45c4e280bd07ca 0x1e434680a50042) (w 0x3e5c09d81a30efe 0x35f2029c36b009a 0xda2030c3e500c2 0x219453c82af01ca))) (q (q (w 0x1841c380cd1902 0x1a05bc9c507ca 0xc05b80530712 0x2940108117017a) (w 0x68c3bf80790d1a 0xdac0268f970276 0xc0bf814c800f 0x182029c68d06d6)) (q (w 0x1c7018889071e 0x294010811700a6 0x68c3bf80790d1a 0x1e1b58f970276) (w 0x1a340038f55119d 0x49458d87de800f 0x3ea025c04b000a 0x216c5708a470b7e))))) (q (q (q (q (w 0xdac0cc80210096 0x1e41f2877f0276 0x1c4f181a31f2e 0x18403f80208097) (w 0x4241628149011e 0xdac025888b071e 0x1dfc0d18f97009a 0x1c067800700f2)) (q (w 0x13a003c8c11cf6 0x1e00180071182 0x216a025c6b10c11 0x38c2348ab702ea) (w 0x6945798e370b6a 0x3f3c30c8f551226 0x13c087822e809f 0x149420284bd03aa))) (q (q (w 0x163c281802103be 0x3d542aa857b0b16 0x3dc3718619110a 0x1341b58003001e) (w 0x1c1a027c0071f2e 0x2f1444480f5029e 0x8a029c36b0042 0x5645fe876f089a)) (q (w 0x9c0b3858f0e6e 0x158c07640238efe 0x93c06487d50fc2 0x5b4043885b0fc6) (w 0x337c53c90030f6e 0x3204432838f1cea 0x2c1c34680bd1112 0x16d2030c16707ca)))) (q (q (q (w 0xb1466f81610096 0x1b842f580611116 0x59c1f280270006 0x112c01084e90046) (w 0x3c579836b0efe 0x3e5c00381a3009e 0x79404a404b809a 0x8427480230096)) (q (w 0xc579877f0896 0x68c0038f9706d6 0x1e7aa800f009e 0x1a007c36b020d) (w 0x7fc45540079182 0x264003402390ca 0x572003c8c11eaa 0x12e00189710d2a))) (q (q (w 0x84c383848903d9 0x173428d81691422 0xeec55287bb0232 0xf8c48180eb045a) (w 0x1ed406580d91126 0x290c00380050266 0x8409088c9116a 0x235402586170262)) (q (w 0xdac06f80030026 0x31441048454809b 0x290c00381cb1a06 0x185c09880210242) (w 0xc00988d50096 0x37ec026836b01be 0x5e444980030026 0x2ec52d804d118a)))))))) (q (q (q (q (q (q (q (w 0x23546fd81310042 0xc009836b118e 0x37c30b80070096 0x3df47da404d9eaa) (w 0x1a0c284887106e2 0x4c4227855519ca 0x185c003804b1bf6 0xdac521804d01be)) (q (w 0x13e001801311aa 0x13c030c1e3139d 0x1367aa804d000e 0x6bc48981471b49) (w 0x1e62f381ca809f 0x1b7a027c36b009e 0x13546d3818f0682 0x18142dc851b0b9a))) (q (q (w 0x2a943de86cf1006 0x13c44983e31206 0x37ec05d8121109a 0x231c52188d51192) (w 0x4c38d836b117a 0x134003804b0006 0x1c00181891eaa 0x1a0c290803a809f)) (q (w 0x2ac467286eb0d8e 0x113c0a385551b4a 0x290c46a8dfb1196 0x12c0018013035e) (w 0x1c1b5804f009a 0x184003403b9eaa 0x3c01dc04f0076 0x5f4068400f8006)))) (q (q (q (w 0x22241ee89a9041a 0x84086822d00be 0x185c06a80350262 0x3052026c8fd06d6) (w 0x14fc0b5820d020a 0x11a4237802101ea 0x42c14982911a22 0x195c7268b050222)) (q (w 0x244c6818e571ac2 0x6bc1b5804d00f2 0x2012026c9e7169a 0x331c0028d5b09fe) (w 0x16e42e080351352 0x1b3c3d488030c0a 0x240c55287b70f7a 0x48402688ab07c6))) (q (q (w 0x2c544ac8b4d13ce 0xc72d86950d2e 0x3c01d804b000e 0x14a01ac03b0162) (w 0x1f8c508868311b6 0x1edc3dd892711ee 0x232c227812d0aaa 0x25644e7874d0422)) (q (w 0x12c1c88e5b0d2a 0x1c01a800f0076 0x3c34a89e6801f 0x74c24b400f8076) (w 0xd541ab80f3080a 0x3ba01acad301ce 0xe1c756403b9eaa 0x213c12e86f119da))))) (q (q (q (q (w 0x6bc30b811d0c82 0x160c444404d8ca6 0x394450181090042 0x3c1a027c32706d6) (w 0x73452c802100aa 0x10ec25980af01c2 0x1d3c40187b70c0a 0x3ce402787a111ee)) (q (w 0x23f44e28f030006 0x155472d80bb10ca 0xedc34980351fa2 0xdac003800f0c32) (w 0x3c72d81af0076 0x51401d404f800e 0x16ac01089f31352 0x13c1c788890b06))) (q (q (w 0x1a4c7e88555006a 0x396c1db85851e06 0xdac00186191e72 0xd60078007035e) (w 0x21e408681971359 0x2ef4440403b92a2 0xec0268fc70f42 0x153434185470042)) (q (w 0xe1c1d9825b07aa 0x319c75685550922 0x11a442786f11c3e 0x46c31f812304ba) (w 0x6bc1b586170c82 0xee003800f0ca6 0x1a5400bc0bb002d 0xd401d800312b2)))) (q (q (q (w 0x5a026c007001e 0x1c01a803b0006 0xf546d94017801e 0x9741f38cd10a42) (w 0x2b7c5018e71063a 0x843298e3f070e 0x3d02027c36b0a5a 0x35ac3f1819b135a)) (q (w 0x10ec23483d50f6e 0x974167864719a2 0xe1c56f86e3035e 0x14b401086531c7e) (w 0xecc3e9405586d6 0x43418e888904a6 0xe1c0d7837906ea 0x1edc051843a80bf))) (q (q (w 0x25c402a805f11ee 0x8400680170d2a 0x38fc1c3804d0a5a 0xc01a86530076) (w 0x36007800706d6 0x3c1c01080971111 0x1554730857b0b1e 0xedc78186930102)) (q (w 0x1c1b580031e72 0x39a00bc00d001e 0x5c3128ad301e6 0x3c003836b0c32) (w 0x66c0d04017801a 0x5c3298eab0a06 0x6bc1b58003001a 0xeda006c00f000e)))))) (q (q (q (q (q (w 0x34007802f0d26 0x5c21f860e802f 0xea00bc00d03c6 0x5c00681e3139e) (w 0xf546b54035800e 0x3d54482403b88b6 0xec0cd85030162 0x194c01a86e315be)) (q (w 0x6bc007800d002e 0x37ea006c0070006 0xc009800f9eaa 0x67468a40179cb6) (w 0x3c1c1f98161000a 0x1ea4424802116e2 0x1edc0828dfb0296 0xdac6be8fc91eaa))) (q (q (w 0xf9472d80070d32 0xc79c800d1e02 0x11201acf03064e 0xabc01081050aaa) (w 0x54783813506f6 0x5c40ba89fb11ee 0xdac6c180ab0f6e 0x23f44e2832707ca)) (q (w 0x5c40428fd8808b 0xfe095803f0f5e 0x5435b8d6d055d 0x5c431a89fb103e) (w 0x360c05580450f6e 0x23f44ec8865007e 0xc9c1f28e5b138a 0x2d40104015870e)))) (q (q (q (w 0x1e7c41e80bf0e42 0x1ebc3d687a90e9e 0xdac33386710796 0x14fa01fc693064e) (w 0x2794063808d00c6 0x74012881d1566 0x1dbc3b887750002 0x1e0c3ed836904c6)) (q (w 0xca2000c7430e96 0x761f2829d05e6 0x6193836f0001 0x76416f808517c9) (w 0x2aec1b440258226 0x1d0c000802506f6 0x221c431803f003a 0x5434988f91382))) (q (q (w 0xe1c19383e51cb6 0x3c1c6838f0712 0x5c00380bb006a 0x3c040018f391e06) (w 0x62c28e5b001a 0x16143498f551e61 0xc000802f0162 0x313c2dc8a168003)) (q (w 0x843db883d0af6 0xdac42481850f52 0x404783800f002b 0x3ce40068f01002e) (w 0x3c0c1938e5b0006 0x37ea007c0070002 0x3c0f1815310c2 0xc0008e5b0176))))) (q (q (q (q (w 0x32c46464001800e 0x1c1b5813d01fe 0x5c0008619001a 0x8dc0428396801f) (w 0xf3c15182ab05ee 0xf44248175063e 0x21940078f071d1a 0x3c041f28699138a)) (q (w 0xc79c8f03001a 0x396c00b80bb0002 0xdb4504401d800e 0x1ee43b788491afa) (w 0x28842df83a9007a 0x74349800f1e0e 0x3c0c0068f0107ca 0x3e00b80031e72))) (q (q (w 0x18240628efd0865 0xa42c78e57003b 0x399a012c6c11112 0x221c014858f003a) (w 0x337c18e80250d26 0x1b047838175002a 0x396c00785850202 0x3c0c0068f0107ca)) (q (w 0x5c00380031e72 0x2cdc6fd40018002 0x54c0c140018002 0x40f1813f0b0a) (w 0xc72d80170176 0x18ac45e4001800e 0x3e001801312b2 0x9745ab81fd0c81)))) (q (q (q (w 0x1ea45088ced0796 0x35f43db87bb11ee 0x185c00180130002 0x290a00ac3e5064e) (w 0x41b58015025e 0x37f200ac0030026 0x2d3c59384b90ac2 0x2d5c368838305d6)) (q (w 0xf2c02e815f046a 0x207c41f8ced16e2 0x1ee408c88f70f52 0x4c6be8fc90f6e) (w 0x6a41f283270006 0xdac00d80150042 0x12c0018013001a 0x4841754015801e))) (q (q (w 0x2c544f489e7169a 0x12c00780150d2a 0x3e000800d0006 0x3c00bc0b10311) (w 0x6a007c003000e 0x6e0018013001a 0x10f42348115099d 0x12cc24485b9005a)) (q (w 0x1c1c01b86050042 0x284440188c51126 0x1ef407488d911ee 0x35f409087b70f76) (w 0x290c46a88c9118e 0xc009800106d6 0x37c00d83e5001e 0x10200dcf5502ba))))))) (q (q (q (q (q (q (w 0x16e4002843d198e 0x236430289a91156 0x1ef4090880301d2 0x27a427689e7169a) (w 0x2c544c9897112b2 0x341b5801b0d2a 0x400780030026 0x3e0018007002e)) (q (w 0x85462b864b0159 0x54c56e84cd08d2 0x3445e80a7099e 0x3c00180130002) (w 0x1d40c84017800e 0x11dc33680211126 0x1f8c548883f08d2 0x1ee446281550f52))) (q (q (w 0x235c6be80390f6e 0x290c46a88bf119e 0x1c000800d06d6 0x5400780030026) (w 0x1c200acf55002e 0x469c86130e32 0x25640018971000e 0x55200bc00d13d2)) (q (w 0x249a00cc01908ee 0x183c2aa85090982 0x6402982151866 0x23dc3f18a11002e) (w 0x2d343db87bb10ba 0x25c427688cf13ce 0x4c1b580150d2a 0x40078d390006)))) (q (q (q (w 0x50a00ac007001a 0x3d5445f811f0e6e 0xc0098001000e 0x8a00bc015001e) (w 0x33dc42e8c9b0516 0x5c34a8971119e 0x34e400a81e30012 0x340018013001e)) (q (w 0x1332007c0070002 0x194c5fa8c5706fe 0x3430b8d51002b 0xdac0008007001e) (w 0x90c11e8d50802f 0x213c0238e268033 0xb0402186c11986 0x3429680170ca6))) (q (q (w 0x5e0008007001e 0x22ac21e8eb9020d 0x26a42dc85cf000a 0x27a40ad8da30c2e) (w 0x2c408d897112b2 0xc00b8695162a 0x1c007800d06d6 0x2adc53140178002)) (q (w 0x1fac0b083870f7e 0x387c29f80fd1d5a 0x213c48582430dce 0x1b0409480d30142) (w 0x14b401082c10006 0x30fc0f182e71c62 0x2e4304858f0aaa 0x1abc670860f099a))))) (q (q (q (q (w 0x194c62b84c908d2 0x5c00a8d510c2e 0x4003836b001a 0x1b3c593401b801e) (w 0x222475683e5071e 0x42c410897112b2 0x163c05c801b0d2a 0x182433a81e3099a)) (q (w 0x3284670860f18ae 0x3400182c10d5e 0x1c000800f0ca6 0x3d0c8068001802e) (w 0x3600980f0800f 0x1ba007c00100b1 0x1c00680f91fa2 0x44968003125e))) (q (q (w 0x40608f43001e 0xc0098993000f 0x1c0008c48801b 0x3600680018852) (w 0xf9a007c157000d 0x1b12009c33509fe 0x1400982430482 0x4da009c6e31ffa)) (q (w 0x181c71f8fcf0c72 0x3d5c1f3832f06fa 0x4e371818b0026 0x1a00bc8c1000d) (w 0x318c04e401b9cb6 0x194c6c386171aa2 0x8e0e48006803b 0x38c44278e1f01f9)))) (q (q (q (w 0x173c45581810582 0x2c544b889e91b46 0x8f435980230d2a 0x185c6a88c6318e6) (w 0x743298ffd000a 0x3c00b80070036 0x26a2012c003001a 0x8e01186950116)) (q (w 0xc00d801d004a 0x5c003800f001a 0x1b940598c8c804b 0x114419a84ff0d8e) (w 0xb67fe80050032 0x38fc48e852118e9 0x14b432981950026 0xb40018023005a))) (q (q (w 0x6c0038025001e 0x1c4c98017001a 0x8e05c81028027 0x185c77684cd0c1e) (w 0x2fd400e8c570d16 0xc00d86530582 0x4c0068007001e 0x3ef4039401d802e)) (q (w 0xeac134818b0152 0x213c30780b9183a 0xf5428184bd099a 0x32845fa8975130e) (w 0x14b416080270086 0xc00e801b0ca6 0x34003800f1ffa 0xca003c0170026)))))) (q (q (q (q (q (w 0x387c0e240138186 0x66c427836700f6 0x1ae45988ead07aa 0x1f6400986530582) (w 0x241475e8a5b075a 0x3400b800f0006 0x1c0c1800703c6 0x6000800d0006)) (q (w 0x2001c2c101dd 0x297400040078832 0x3e0c38000801b 0x2009c4210001) (w 0x109400040179da2 0x761ec80008037 0x2012c3d30001 0x352c0004027866e))) (q (q (w 0xbe5b68000805b 0x2019c7290001 0x329c00040358802 0xde03b87f48003) (w 0x26da01cce5b002d 0x2d34010822916a6 0x1c3408d84771112 0x23046ee813912e2)) (q (w 0x5c34a82d705a2 0xf600386170072 0x8201fc8c1002d 0x2d3444f81170062) (w 0x46c003869512e2 0xe400b803d007e 0x312400b89930c2e 0x15c435403d802e)))) (q (q (q (w 0x25c45a6889e8083 0x2d345a940458d2a 0xb4458a89710097 0x45c022869505ae) (w 0x4c01e404d8042 0xf404d8016807b 0x7bc0494053800e 0x5c035869112e6)) (q (w 0x1c0098053007a 0xf4058801680a7 0x35c400980f880ab 0x127c2cf87f31566) (w 0x12440d884c909c2 0x326c2aa85b90bba 0x18440c1860f1ee2 0x240f1805500b6))) (q (q (w 0x1c029803d0122 0x21c47ad8a7a8013 0x19446b819311aa 0x1fd46ed8cdb0b72) (w 0x386417e8737118a 0x78c45f805500a2 0x1c004803d0122 0xf608d80168013)) (q (w 0x1f2004c01b0011 0x264400b4037806e 0x264c6ee889e80a3 0x4427c8c05020a) (w 0x11dc0048013002e 0x23fc2cc80510882 0xfc28080130a5a 0x44405c8eda8023))))) (q (q (q (q (w 0x232c439870b0952 0x28d409384cf0022 0xfc00b850108ee 0x15d42a181368023) (w 0x240ca84531eae 0x19c67d800c80a7 0xac00284f91772 0x4430c800100a6)) (q (w 0x377a000c009007e 0x15543d0874f0fd2 0x3402780f8801b 0x2400980210026) (w 0x41b881950006 0x18a2001c03f0026 0x240b5863d003a 0x1a0c0168aa0801b))) (q (q (w 0x4042006c467001a 0x2c5444f801185a2 0x4c00b8c49002e 0x8400b80511326) (w 0x400188ff06e2 0xa4c011402b8026 0x8e2378b0d099e 0x148439980250d8d)) (q (w 0x3c6c01185971d06 0xac4e788cb089e 0x400480170006 0x600b8e5b007e) (w 0x600080371209 0x315c0178c3f0031 0x2469c86530e32 0x11a45764003800a)))) (q (q (q (w 0xafc32385550106 0x8432980150086 0x264c00480130a5a 0x5c01f852d06e2) (w 0x601c80010026 0x227c16882d71551 0x3774084889e802b 0x4c23b8889127e)) (q (w 0x24fa00cc0170d2a 0xdc434a8889002a 0x447f80170032 0x5c4c980510026) (w 0x221c08480148033 0x23fc00b8697127a 0x4c000801900a2 0x44c980168003))) (q (q (w 0x7bc7a080168003 0x5c4c9800100a2 0x16aa000c0070036 0x2406b86e30076) (w 0x2a00ac6530002 0x2e0078009114e 0x20844558afd1acd 0x5400cc0170d2a)) (q (w 0x8e00b803f162a 0x27c2d58ccd1919 0x5400780010012 0x8c0058021007e) (w 0x38da005c0510072 0x2fd410d8049062a 0x243298047007a 0x2c624400f8002))))))))) (q (q (q (q (q (w 0x196c398400b802e 0x11c371852d035e 0x5600080090ca6 0x5402880191629) (w 0x6600b800b007e 0x227c42383871661 0x1a5458a81391d1a 0x8408b8019001e)) (q (w 0xfc00a80510a5a 0x5c72d800b002e 0x24fc34a80168017 0x2e00b89930016) (w 0x9423280db0c89 0x3e00484f9003a 0x1c3c34185e30e69 0x18a4363803304e2))) (q (q (w 0x3e00484f9001e 0x1140418b770019 0x5c0078021022e 0x442006c03f0016) (w 0x9c476d8035062a 0xc428083ff0aee 0x246498001002e 0x12a006c00d007e)) (q (w 0x1a5458a82d705a2 0x340108117008a 0x3124005801700a2 0x1b4280400d802e) (w 0x1a4017400f8002 0x1043cb802709fe 0x5a002c0050012 0x1458a83910022)))) (q (q (q (w 0x114041808900a2 0x5c0078021022e 0x1600b8c490016 0x1a544d48e8d1519) (w 0x7c60284db162a 0x15dc2648499093e 0x5c28084770aaa 0x13400680050002)) (q (w 0x5c624800b002e 0x5c4c980171cb6 0x1600b80b10026 0x4004858f1109) (w 0x140d680008017 0x45c09c8044801b 0x1da400b800d0042 0x3124002800b0002))) (q (q (w 0x264c00b8e5b002e 0xc460400b802e 0xe002800b002e 0x2302005c1990001) (w 0xc00587310582 0x5c2c7802918de 0xe00480050002 0x4e449f81170089)) (q (w 0x15f428040098d2a 0x2302005c0050002 0x1400080170452 0xc00580210012) (w 0x264c00b8e5b002e 0x5440024003802e 0x6c00980030002 0xe))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h40 h55 h59 h61 h95 h97 h103 h117
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,Z792,Z1533,(R u40 Z2446 40)⟩,⟨⟨(R Z298 u66 66),Z3930,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z983 18),Z1799,Z2776⟩,⟨⟨Z498,Z4009,Z498,Z498⟩,Z1214,(R Z2111 u97 97),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z651,Z4091,Z651,Z651⟩,(R u95 Z1378 95),Z2258,Z3496⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3840,(R u1 Z102 1),(R u1 Z102 1)⟩,Z817,(R u127 (R u95 Z1592 95) 127),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨(R u103 Z342 103),Z3950,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1043,(R Z1875 u39 39),(R u55 Z2866 55)⟩,⟨⟨Z543,Z4028,Z543,Z543⟩,Z1239,(R u98 Z2145 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z694,Z4124,Z694,Z694⟩,Z1423,(R (R Z2299 u47 47) u61 61),Z3578⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,(R u82 (R u65 Z864 65) 82),(R u95 Z1637 95),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R Z401 u104 104),Z3967,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1115 82),(R u98 Z1948 98),Z2948⟩,⟨⟨Z590,Z4046,Z590,Z590⟩,Z1288,(R (R Z2196 u47 47) u59 59),Z3321⟩,⟨⟨Z721,Z4141,Z721,Z721⟩,Z1443,Z2333,Z3620⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3911,(R u1 Z213 1),(R u1 Z213 1)⟩,Z934,(R u98 Z1739 98),Z2692⟩,⟨⟨(R u65 Z443 65),Z3985,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1169 95),Z2076,Z2991⟩,⟨⟨Z618,Z4064,Z618,Z618⟩,(R u82 Z1329 82),Z2231,Z3437⟩,⟨⟨(R Z772 u111 111),Z4157,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1502,Z2362,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,Z1538,(R (R (R Z2482 u104 104) u111 111) u128 128)⟩,⟨⟨Z308,(R Z3935 u117 117),Z308,Z308⟩,(R u82 Z997 82),(R u40 (R u34 Z1811 34) 40),(R Z2802 u117 117)⟩,⟨⟨Z518,Z4013,Z518,Z518⟩,Z1218,(R Z2116 u97 97),(R Z3097 u64 64)⟩,⟨⟨Z657,Z4099,Z657,Z657⟩,Z1395,Z2265,Z3510⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R u65 Z116 65),(R u65 Z116 65)⟩,Z821,(R u127 (R u95 Z1598 95) 127),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z347,Z3955,Z347,Z347⟩,Z1076,(R (R Z1903 u97 97) u117 117),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z547,Z4032,Z547,Z547⟩,Z1251,(R u98 Z2154 98),Z3221⟩,⟨⟨Z703,(R Z4128 u117 117),Z703,Z703⟩,Z1428,Z2309,Z3589⟩⟩,⟨⟨⟨Z187,Z3895,Z187,Z187⟩,(R u82 Z901 82),(R Z1658 u128 128),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R Z405 u104 104),Z3973,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1126,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R Z2962 u123 123)⟩,⟨⟨Z600,Z4050,Z600,Z600⟩,(R u18 Z1297 18),Z2211,Z3327⟩,⟨⟨Z725,Z4145,Z725,Z725⟩,Z1453,Z2342,Z3637⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3915,(R u65 Z231 65),(R u65 Z231 65)⟩,Z952,Z1746,(R u55 Z2703 55)⟩,⟨⟨(R u65 Z450 65),Z3989,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1184,Z2088,Z2997⟩,⟨⟨Z626,Z4070,Z626,Z626⟩,Z1337,Z2236,Z3456⟩,⟨⟨Z780,(R Z4161 u117 117),Z780,Z780⟩,Z1507,Z2367,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3799,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z807,Z1542,(R (R (R Z2486 u104 104) u111 111) u128 128)⟩,⟨⟨Z328,Z3939,Z328,Z328⟩,(R u82 Z1008 82),(R u98 Z1827 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z525,Z4018,Z525,Z525⟩,Z1225,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z664,Z4116,Z664,Z664⟩,Z1401,Z2269,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,Z827,Z1617,Z2604⟩,⟨⟨Z380,Z3959,Z380,Z380⟩,(R u18 Z1083 18),(R u34 Z1911 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z558,Z4036,Z558,Z558⟩,Z1271,(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z711,Z4132,Z711,Z711⟩,Z1433,(R Z2324 u111 111),Z3596⟩⟩,⟨⟨⟨Z194,Z3900,Z194,Z194⟩,(R u82 Z907 82),(R u34 (R u1 Z1669 1) 34),Z2670⟩,⟨⟨(R u1 Z417 1),Z3977,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u55 Z1139 55),(R (R (R u103 Z2010 103) u111 111) u119 119),Z2966⟩,⟨⟨Z608,Z4056,Z608,Z608⟩,(R u18 Z1305 18),(R (R Z2221 u111 111) u123 123),Z3339⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4149,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R (R Z1473 u31 31) u61 61),Z2351,Z3644⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3919,(R u65 Z239 65),(R u65 Z239 65)⟩,Z964,(R u103 Z1779 103),(R u55 Z2713 55)⟩,⟨⟨Z472,Z3998,Z472,Z472⟩,Z1192,Z2094,Z3004⟩,⟨⟨Z632,(R Z4074 u117 117),Z632,Z632⟩,Z1355,Z2247,Z3463⟩,⟨⟨Z784,Z4165,Z784,Z784⟩,Z1513,Z2371,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,Z813,(R u127 (R u95 Z1583 95) 127),(R (R Z2537 u97 97) u117 117)⟩,⟨⟨(R u103 Z333 103),Z3944,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u82 Z1012 82),(R u98 Z1840 98),Z2859⟩,⟨⟨Z532,Z4024,Z532,Z532⟩,Z1229,(R u34 Z2132 34),(R Z3123 u128 128)⟩,⟨⟨Z668,Z4120,Z668,Z668⟩,Z1407,Z2275,Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1630 u31 31) u64 64),Z2623⟩,⟨⟨Z387,Z3963,Z387,Z387⟩,(R u18 Z1094 18),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z564,Z4042,Z564,Z564⟩,Z1282,(R (R Z2191 u47 47) u59 59),(R Z3229 u128 128)⟩,⟨⟨Z717,Z4137,Z717,Z717⟩,Z1439,Z2329,Z3615⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3904,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z914 82),(R u34 (R Z1729 u2 2) 34),Z2681⟩,⟨⟨(R u1 Z426 1),Z3981,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1160 95),(R u40 (R Z2034 u39 39) 40),Z2977⟩,⟨⟨Z614,(R Z4060 u117 117),Z614,Z614⟩,(R u82 Z1322 82),Z2227,Z3412⟩,⟨⟨(R u95 Z758 95),(R Z4153 u117 117),(R u95 Z758 95),(R u95 Z758 95)⟩,(R u95 Z1485 95),Z2357,Z3690⟩⟩,⟨⟨⟨Z287,Z3924,Z287,Z287⟩,(R u18 Z972 18),(R u103 Z1790 103),Z2762⟩,⟨⟨Z488,Z4005,Z488,Z488⟩,Z1200,Z2102,Z3016⟩,⟨⟨Z645,Z4078,Z645,Z645⟩,(R (R Z1366 u31 31) u59 59),Z2254,Z3489⟩,⟨Z788,Z1525,Z2377,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3762,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z793,Z1534,(R u40 Z2450 40)⟩,⟨⟨Z300,Z3931,Z300,Z300⟩,(R u18 Z985 18),(R u40 (R u34 Z1800 34) 40),Z2793⟩,⟨⟨(R Z510 u66 66),Z4010,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1215,(R Z2112 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z652,(R Z4093 u117 117),Z652,Z652⟩,(R u95 Z1384 95),Z2259,Z3498⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,Z818,(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R u103 Z344 103),Z3951,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1046,(R u103 Z1880 103),(R u55 (R u40 Z2869 40) 55)⟩,⟨⟨Z544,(R Z4029 u117 117),Z544,Z544⟩,Z1242,(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z695,Z4125,Z695,Z695⟩,Z1424,(R (R Z2300 u47 47) u61 61),Z3579⟩⟩,⟨⟨⟨Z176,Z3876,Z176,Z176⟩,(R u82 (R u65 Z866 65) 82),(R u95 Z1638 95),(R Z2643 u119 119)⟩,⟨⟨(R Z402 u104 104),Z3970,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1119 82),(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z593,Z4047,Z593,Z593⟩,(R u18 Z1290 18),Z2198,Z3323⟩,⟨⟨Z722,Z4142,Z722,Z722⟩,Z1445,Z2338,Z3632⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3912,(R u65 Z221 65),(R u65 Z221 65)⟩,Z940,(R u98 Z1740 98),Z2697⟩,⟨⟨(R u65 Z446 65),Z3986,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1172 95),Z2077,Z2992⟩,⟨⟨Z621,Z4065,Z621,Z621⟩,(R u82 Z1331 82),Z2232,Z3439⟩,⟨⟨Z777,(R Z4158 u117 117),Z777,Z777⟩,Z1503,Z2363,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,Z797,Z1539,(R (R Z2483 u104 104) u111 111)⟩,⟨⟨Z314,Z3936,Z314,Z314⟩,(R u82 Z998 82),(R u40 (R u34 Z1812 34) 40),(R Z2804 u117 117)⟩,⟨⟨Z519,Z4014,Z519,Z519⟩,Z1222,Z2117,Z3111⟩,⟨⟨Z659,Z4101,Z659,Z659⟩,Z1398,Z2266,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,Z822,(R u127 (R u95 Z1599 95) 127),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z353,(R Z3956 u117 117),Z353,Z353⟩,(R u18 Z1077 18),Z1905,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z548,Z4033,Z548,Z548⟩,Z1259,(R u98 Z2157 98),Z3222⟩,⟨⟨Z704,Z4129,Z704,Z704⟩,Z1429,Z2311,Z3591⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3896,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z902 82),(R u34 (R u1 Z1663 1) 34),Z2647⟩,⟨⟨Z406,Z3974,Z406,Z406⟩,Z1129,(R (R (R u103 Z2006 103) u104 104) u111 111),(R Z2963 u125 125)⟩,⟨⟨Z605,Z4051,Z605,Z605⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4146,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R (R Z1469 u31 31) u61 61),Z2343,Z3639⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3916,(R u65 Z232 65),(R u65 Z232 65)⟩,Z961,(R Z1769 u39 39),(R u55 Z2704 55)⟩,⟨⟨(R u65 Z452 65),Z3995,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1187,Z2089,Z2998⟩,⟨⟨Z628,Z4071,Z628,Z628⟩,Z1341,Z2240,Z3458⟩,⟨⟨Z781,Z4162,Z781,Z781⟩,Z1508,Z2368,Z3724⟩⟩⟩,⟨⟨⟨⟨Z88,Z3813,Z88,Z88⟩,Z808,Z1545,(R (R Z2487 u104 104) u128 128)⟩,⟨⟨(R u103 Z330 103),Z3940,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1009 82),(R u98 Z1828 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z529,Z4019,Z529,Z529⟩,Z1226,(R u34 Z2126 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z665,Z4117,Z665,Z665⟩,Z1403,Z2270,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,Z828,(R Z1627 u31 31),(R u55 Z2606 55)⟩,⟨⟨Z382,Z3960,Z382,Z382⟩,(R u18 Z1087 18),(R u40 (R u34 Z1916 34) 40),Z2912⟩,⟨⟨Z559,Z4039,Z559,Z559⟩,Z1274,(R u98 Z2163 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z714,Z4134,Z714,Z714⟩,Z1436,(R (R Z2325 u111 111) u125 125),Z3602⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3901,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z909 82),(R u34 Z1714 34),Z2678⟩,⟨⟨(R u1 Z421 1),Z3978,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u55 Z1142 55),(R u40 Z2026 40),Z2968⟩,⟨⟨Z611,Z4057,Z611,Z611⟩,(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3341⟩,⟨⟨(R u95 Z753 95),Z4150,(R u95 Z753 95),(R u95 Z753 95)⟩,(R u95 Z1474 95),Z2354,Z3649⟩⟩,⟨⟨⟨Z247,Z3921,Z247,Z247⟩,Z967,Z1780,(R u55 Z2716 55)⟩,⟨⟨(R Z483 u2 2),Z3999,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1196,Z2096,Z3010⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,(R Z1362 u31 31),Z2250,Z3465⟩,⟨⟨Z785,Z4166,Z785,Z785⟩,Z1514,Z2374,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3833,(R u1 Z99 1),(R u1 Z99 1)⟩,Z814,(R u127 (R u95 Z1586 95) 127),(R (R Z2539 u97 97) u117 117)⟩,⟨⟨(R u103 Z335 103),Z3945,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1023,(R u98 Z1841 98),(R u55 Z2860 55)⟩,⟨⟨Z539,Z4025,Z539,Z539⟩,Z1234,(R u34 Z2134 34),Z3177⟩,⟨⟨Z670,Z4121,Z670,Z670⟩,Z1412,Z2276,Z3572⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1631 u31 31) u64 64),Z2624⟩,⟨⟨Z391,Z3964,Z391,Z391⟩,(R u82 Z1109 82),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,Z1283,(R Z2192 u47 47),Z3317⟩,⟨⟨Z718,Z4138,Z718,Z718⟩,Z1440,Z2330,Z3616⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3907,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1735 98),Z2682⟩,⟨⟨(R u65 Z437 65),Z3982,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1161,Z2064,Z2978⟩,⟨⟨Z615,Z4061,Z615,Z615⟩,(R u82 Z1323 82),Z2228,Z3417⟩,⟨⟨Z761,Z4154,Z761,Z761⟩,(R Z1498 u125 125),Z2358,Z3697⟩⟩,⟨⟨⟨Z288,Z3925,Z288,Z288⟩,(R u18 Z974 18),(R u103 Z1791 103),Z2767⟩,⟨⟨Z489,Z4006,Z489,Z489⟩,Z1202,Z2103,Z3017⟩,⟨⟨Z646,Z4081,Z646,Z646⟩,(R (R Z1367 u31 31) u59 59),Z2255,Z3491⟩,⟨Z789,Z1529,Z2380,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,Z794,Z1535,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z302,Z3933,Z302,Z302⟩,(R u18 Z986 18),(R u34 Z1802 34),Z2794⟩,⟨⟨Z512,Z4011,Z512,Z512⟩,Z1216,(R Z2114 u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z653,Z4095,Z653,Z653⟩,(R Z1391 u123 123),Z2261,Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,Z819,(R u127 (R u95 Z1595 95) 127),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R u103 Z345 103),Z3952,(R u103 Z345 103),(R u103 Z345 103)⟩,(R Z1072 u117 117),(R u103 Z1882 103),Z2898⟩,⟨⟨Z545,Z4030,Z545,Z545⟩,Z1247,(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z700,Z4126,Z700,Z700⟩,Z1426,(R (R Z2302 u47 47) u61 61),Z3582⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,(R u18 Z894 18),(R u95 Z1640 95),(R Z2644 u123 123)⟩,⟨⟨(R Z403 u104 104),Z3971,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u82 Z1120 82),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z594,Z4048,Z594,Z594⟩,(R u18 Z1293 18),Z2200,Z3324⟩,⟨⟨Z723,(R Z4143 u117 117),Z723,Z723⟩,Z1447,Z2339,Z3633⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3913 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,Z950,(R u98 Z1742 98),Z2699⟩,⟨⟨(R u65 Z447 65),Z3987,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1178 u119 119),Z2080,Z2994⟩,⟨⟨Z622,Z4068,Z622,Z622⟩,(R u82 Z1332 82),Z2233,Z3445⟩,⟨⟨Z778,(R Z4159 u117 117),Z778,Z778⟩,Z1504,Z2364,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,Z804,Z1540,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z317,Z3937,Z317,Z317⟩,(R u82 Z1000 82),(R u34 Z1813 34),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z522,Z4016,Z522,Z522⟩,Z1223,(R u34 Z2119 34),Z3112⟩,⟨⟨Z660,Z4114,Z660,Z660⟩,Z1399,Z2267,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,Z823,(R u95 Z1600 95),Z2594⟩,⟨⟨Z354,Z3957,Z354,Z354⟩,(R u18 Z1081 18),(R u40 (R u34 Z1906 34) 40),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z551,Z4034,Z551,Z551⟩,Z1260,(R u98 Z2158 98),Z3223⟩,⟨⟨Z705,Z4130,Z705,Z705⟩,Z1430,Z2320,Z3593⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3897,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z903 82),(R u34 (R u1 Z1666 1) 34),Z2652⟩,⟨⟨(R u1 Z411 1),Z3975,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u55 Z1133 55),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z606,Z4054,Z606,Z606⟩,(R u18 Z1302 18),(R Z2218 u111 111),Z3333⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4147,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R (R Z1470 u31 31) u61 61),Z2344,Z3641⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3917,(R u65 Z233 65),(R u65 Z233 65)⟩,Z962,(R u103 Z1777 103),Z2710⟩,⟨⟨Z455,Z3996,Z455,Z455⟩,Z1190,Z2091,Z3001⟩,⟨⟨Z630,Z4072,Z630,Z630⟩,Z1344,Z2241,Z3460⟩,⟨⟨Z782,Z4163,Z782,Z782⟩,Z1509,Z2369,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3816,(R u1 Z89 1),(R u1 Z89 1)⟩,Z810,Z1546,Z2488⟩,⟨⟨Z331,Z3942,Z331,Z331⟩,(R u82 Z1010 82),(R u98 Z1829 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z530,Z4020,Z530,Z530⟩,Z1227,(R u34 Z2128 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z666,Z4118,Z666,Z666⟩,Z1404,Z2271,Z3553⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1628 u31 31) u64 64),(R u55 Z2607 55)⟩,⟨⟨Z384,Z3961,Z384,Z384⟩,(R u18 Z1088 18),(R u40 (R u34 Z1917 34) 40),Z2922⟩,⟨⟨Z560,Z4040,Z560,Z560⟩,Z1277,Z2166,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z715,Z4135,Z715,Z715⟩,Z1437,(R (R Z2326 u111 111) u125 125),Z3613⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3902,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z910 82),(R u34 Z1719 34),Z2679⟩,⟨⟨(R u1 Z423 1),Z3979,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u55 Z1145 55),(R u40 Z2029 40),Z2969⟩,⟨⟨Z612,Z4058,Z612,Z612⟩,(R u82 Z1316 82),Z2223,Z3384⟩,⟨⟨Z755,Z4151,Z755,Z755⟩,(R u95 Z1476 95),Z2355,Z3651⟩⟩,⟨⟨⟨Z262,Z3922,Z262,Z262⟩,Z970,Z1781,Z2753⟩,⟨⟨(R Z484 u2 2),Z4000,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1197,Z2097,Z3013⟩,⟨⟨Z634,Z4076,Z634,Z634⟩,(R (R Z1363 u31 31) u59 59),Z2252,Z3467⟩,⟨⟨Z786,Z4167,Z786,Z786⟩,Z1515,Z2375,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3835,(R u1 Z100 1),(R u1 Z100 1)⟩,Z815,(R u127 (R u95 Z1588 95) 127),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨(R u103 Z336 103),Z3946,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1032,(R Z1850 u104 104),(R u55 (R u40 Z2862 40) 55)⟩,⟨⟨Z541,Z4026,Z541,Z541⟩,Z1235,(R u34 Z2135 34),Z3196⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,Z1413,Z2283,Z3574⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,(R u82 (R u65 Z859 65) 82),(R u95 Z1634 95),Z2630⟩,⟨⟨Z393,Z3965,Z393,Z393⟩,(R u82 Z1113 82),(R u98 Z1937 98),Z2946⟩,⟨⟨Z584,Z4044,Z584,Z584⟩,Z1286,(R (R Z2193 u47 47) u59 59),Z3318⟩,⟨⟨Z719,Z4139,Z719,Z719⟩,Z1441,Z2331,Z3618⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3908,(R u1 Z211 1),(R u1 Z211 1)⟩,Z917,(R u98 Z1736 98),Z2690⟩,⟨⟨(R u65 Z440 65),Z3983,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u95 Z1163 95),Z2067,Z2989⟩,⟨⟨Z616,Z4062,Z616,Z616⟩,(R u82 Z1325 82),Z2229,Z3432⟩,⟨⟨(R u95 Z764 95),Z4155,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1500,Z2359,Z3703⟩⟩,⟨⟨⟨Z293,Z3926,Z293,Z293⟩,(R u18 Z981 18),Z1792,Z2768⟩,⟨⟨Z491,(R Z4007 u117 117),Z491,Z491⟩,Z1205,Z2106,Z3071⟩,⟨⟨Z648,Z4083,Z648,Z648⟩,(R u95 Z1368 95),Z2256,Z3493⟩,⟨Z790,Z1530,Z2381,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1536,Z2474⟩,⟨⟨Z305,Z3934,Z305,Z305⟩,Z995,(R u40 (R u34 Z1810 34) 40),Z2795⟩,⟨⟨Z513,Z4012,Z513,Z513⟩,Z1217,(R Z2115 u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z654,Z4097,Z654,Z654⟩,Z1394,Z2262,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,Z820,(R u127 (R u95 Z1597 95) 127),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R u103 Z346 103),Z3954,(R u103 Z346 103),(R u103 Z346 103)⟩,(R Z1074 u117 117),(R u103 Z1893 103),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z546,Z4031,Z546,Z546⟩,Z1248,(R u98 Z2152 98),Z3220⟩,⟨⟨Z702,Z4127,Z702,Z702⟩,Z1427,Z2307,Z3585⟩⟩,⟨⟨⟨Z185,Z3881,Z185,Z185⟩,(R u18 (R Z900 u2 2) 18),Z1643,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R Z404 u104 104),Z3972,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1121 82),(R u103 Z1997 103),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z599,Z4049,Z599,Z599⟩,(R u18 Z1296 18),Z2205,Z3325⟩,⟨⟨Z724,(R Z4144 u117 117),Z724,Z724⟩,Z1452,Z2341,Z3635⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3914,(R u65 Z227 65),(R u65 Z227 65)⟩,Z951,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2701 55)⟩,⟨⟨(R u65 Z449 65),Z3988,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1182,Z2086,Z2995⟩,⟨⟨Z625,Z4069,Z625,Z625⟩,(R u82 Z1334 82),Z2235,Z3452⟩,⟨⟨Z779,(R Z4160 u117 117),Z779,Z779⟩,Z1506,Z2365,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,Z805,Z1541,(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨⟨(R Z323 u39 39),Z3938,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1007 82),(R u34 Z1815 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z524,Z4017,Z524,Z524⟩,Z1224,(R u34 Z2122 34),Z3113⟩,⟨⟨Z663,Z4115,Z663,Z663⟩,Z1400,Z2268,Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,Z824,Z1606,(R u55 Z2601 55)⟩,⟨⟨(R u40 Z363 40),Z3958,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u18 Z1082 18),(R u34 Z1910 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z554,Z4035,Z554,Z554⟩,Z1265,(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z706,Z4131,Z706,Z706⟩,Z1432,(R (R Z2323 u111 111) u125 125),Z3595⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3899,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z906 82),(R u34 (R u1 Z1668 1) 34),Z2668⟩,⟨⟨(R u1 Z414 1),(R Z3976 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u55 Z1136 55),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z2965⟩,⟨⟨Z607,Z4055,Z607,Z607⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3337⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4148,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R (R Z1471 u31 31) u61 61),Z2345,Z3642⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3918,(R u65 Z238 65),(R u65 Z238 65)⟩,Z963,(R u103 Z1778 103),(R u55 Z2712 55)⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,Z1191,Z2093,Z3003⟩,⟨⟨Z631,Z4073,Z631,Z631⟩,Z1349,Z2242,Z3462⟩,⟨⟨Z783,Z4164,Z783,Z783⟩,Z1510,Z2370,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,Z812,Z1547,Z2511⟩,⟨⟨Z332,Z3943,Z332,Z332⟩,(R u82 Z1011 82),(R u98 Z1839 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z531,Z4023,Z531,Z531⟩,Z1228,(R u34 Z2131 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z667,(R Z4119 u117 117),Z667,Z667⟩,Z1406,Z2273,Z3559⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1629 u31 31) u64 64),(R u55 Z2613 55)⟩,⟨⟨Z385,Z3962,Z385,Z385⟩,(R u18 Z1089 18),(R u40 (R u34 Z1918 34) 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z562,Z4041,Z562,Z562⟩,Z1280,Z2170,(R Z3228 u125 125)⟩,⟨⟨Z716,(R Z4136 u117 117),Z716,Z716⟩,Z1438,(R (R Z2328 u111 111) u125 125),Z3614⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3903,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z912 82),(R u34 Z1720 34),Z2680⟩,⟨⟨(R u1 Z424 1),Z3980,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u55 Z1148 55),(R u40 Z2031 40),Z2971⟩,⟨⟨Z613,Z4059,Z613,Z613⟩,(R u82 Z1319 82),Z2224,Z3385⟩,⟨⟨(R u95 Z756 95),Z4152,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1479,Z2356,Z3670⟩⟩,⟨⟨⟨Z275,Z3923,Z275,Z275⟩,(R u18 Z971 18),(R u103 Z1789 103),Z2755⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,Z1199,Z2100,Z3015⟩,⟨⟨Z643,Z4077,Z643,Z643⟩,(R (R Z1364 u31 31) u59 59),Z2253,Z3488⟩,⟨Z787,Z1516,Z2376,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3837,(R u1 Z101 1),(R u1 Z101 1)⟩,Z816,(R u127 (R u95 Z1589 95) 127),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R u103 Z341 103),Z3947,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1038,Z1852,(R u55 (R u40 Z2865 40) 55)⟩,⟨⟨Z542,Z4027,Z542,Z542⟩,Z1236,(R u34 Z2137 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z690,Z4123,Z690,Z690⟩,Z1420,(R (R Z2297 u47 47) u61 61),Z3575⟩⟩,⟨⟨⟨Z172,Z3874,Z172,Z172⟩,(R u82 (R u65 Z862 65) 82),(R u95 Z1635 95),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z400,Z3966,Z400,Z400⟩,(R u82 Z1114 82),(R u98 Z1938 98),Z2947⟩,⟨⟨Z588,(R Z4045 u117 117),Z588,Z588⟩,Z1287,(R (R Z2195 u47 47) u59 59),Z3319⟩,⟨⟨Z720,Z4140,Z720,Z720⟩,Z1442,Z2332,Z3619⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3909,(R u1 Z212 1),(R u1 Z212 1)⟩,Z922,(R u98 Z1737 98),Z2691⟩,⟨⟨(R u65 Z441 65),Z3984,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1166 95),Z2070,Z2990⟩,⟨⟨Z617,Z4063,Z617,Z617⟩,(R u82 Z1328 82),Z2230,Z3434⟩,⟨⟨(R u95 Z767 95),Z4156,(R u95 Z767 95),(R u95 Z767 95)⟩,Z1501,Z2361,Z3704⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3929,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z982 18),(R Z1796 u97 97),Z2773⟩,⟨⟨Z497,(R Z4008 u117 117),Z497,Z497⟩,Z1212,Z2109,Z3087⟩,⟨⟨Z650,Z4085,Z650,Z650⟩,(R u95 Z1372 95),Z2257,Z3495⟩,⟨Z791,Z1532,Z2435,Z3759⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
