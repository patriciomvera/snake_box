import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 117658348077086) (lf 548871) (lf 548871)) (lf 58827026571307) (lf 15906480331) (lf 136905641320661)) (node (node (lf 96216999387271) (lf 119858981978166) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 5973385237) (lf 3547567)) (node (node (lf 1261056277933662228) (lf 13825253454) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 136901614297241) (lf 68725987057749) (lf 3293515)) (node (lf 15101075615) (lf 1646787) (lf 1080992018976014504) (lf 95667175669776))) (node (node (node (lf 1122439) (lf 12483584058) (lf 1122439) (lf 1122439)) (lf 6862972516324592599178) (lf 936862535504150670) (lf 13798705061769037660214)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 133602810945683) (lf 14564384967) (lf 3490079)) (node (node (lf 50031738740763) (lf 136353804124246) (lf 50031738740763) (lf 50031738740763)) (lf 103366643826858) (lf 139103053717661) (lf 3539291)) (node (lf 319523) (lf 118210990497927) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 5033287691) (lf 15704809578) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 114912858316945) (lf 68726792364093)) (node (node (lf 1466515) (lf 15369502784) (lf 1466515) (lf 1466515)) (lf 12416622771) (lf 123709622509769) (lf 3457327)) (node (node (lf 6862900449933387776138) (lf 133055940280416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115557187765) (lf 1843421) (lf 3359083)) (node (lf 1876137) (lf 15638077641) (lf 1974385) (lf 131951596797976))) (node (node (node (lf 95117487743115) (lf 119858445107246) (lf 95117487743115) (lf 95117487743115)) (lf 96768768688270) (lf 133605361361107) (lf 2040049)) (node (node (lf 14429659271) (lf 1876163) (lf 14429659271) (lf 14429659271)) (lf 35737953558553) (lf 121510733373595) (lf 3375425)) (node (node (lf 1302559) (lf 16241279078) (lf 1302559) (lf 1302559)) (lf 12953559225) (lf 57731273482279) (lf 3252619)) (node (lf 819747502366670982) (lf 120410282221707) (lf 134706483716307) (lf 10469810204)))) (node (node (node (node (lf 1204359) (lf 15369224222) (lf 1204359) (lf 1204359)) (lf 90068884478223274941366282) (lf 15906611405) (lf 9298262528114529304756)) (node (node (lf 113811198713999) (lf 12214648886) (lf 113811198713999) (lf 113811198713999)) (lf 132503030800529) (lf 14832804051) (lf 3457297)) (node (node (lf 1269787) (lf 131955220676686) (lf 1269787) (lf 1269787)) (lf 7084382990303170461848) (lf 123709890978005) (lf 3457359)) (node (lf 12953297041) (lf 1745097) (lf 58830516477995) (lf 9664225296))) (node (node (node (lf 13355835527) (lf 1597603) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 1712209) (lf 8121131065)) (node (node (lf 11879456911) (lf 128655343566906) (lf 11879456911) (lf 11879456911)) (lf 133603213598867) (lf 53332287348821) (lf 3227941)) (node (node (lf 102814874558611) (lf 15369715802) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 9298167940976811344028) (lf 3440993)) (node (lf 1368227) (lf 1646665) (lf 68726792478765) (lf 102264782405656))) (node (node (node (lf 10403029131) (lf 16241680498) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 132506252353743) (lf 1711436585126035516)) (node (node (lf 14161436819) (lf 133053792796736) (lf 14161436819) (lf 14161436819)) (lf 16443187381) (lf 136903762043033) (lf 3277107)) (node (node (lf 8043618171440365453450) (lf 1876070) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103916399599773) (lf 106994141370980030466244642) (lf 3539307)) (node (lf 1026919682631073954) (lf 1663051) (lf 1657386792527921200) (lf 86871887822876))) (node (node (node (lf 1171471) (lf 11677777966) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 133605092909203) (lf 1974465)) (node (node (lf 14429905043) (lf 15705071722) (lf 14429905043) (lf 14429905043)) (lf 35737953443865) (lf 120960977617050) (lf 3506497)) (node (node (lf 157232243359758) (lf 133056611369066) (lf 157232243359758) (lf 157232243359758)) (lf 1597507) (lf 6913024039) (lf 3187075)) (node (lf 3825606697) (lf 129206509461643) (lf 134156727894226) (lf 131951865233436)))) (node (node (node (node (lf 1335435) (lf 133051511095326) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 44535523139599) (lf 991319)) (node (node (lf 96217938911367) (lf 136351656640566) (lf 96217938911367) (lf 96217938911367)) (lf 1466419) (lf 16443449557) (lf 3522841)) (node (node (lf 50029859676187) (lf 119861129461846) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272303001642) (lf 139103053766869) (lf 3277139)) (node (lf 15100747921) (lf 1630279) (lf 1630361895557480490) (lf 119856431841296))) (node (node (node (lf 22541666230281) (lf 14630469667) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 53331750412305) (lf 66527500640313)) (node (node (lf 7674638247921714299016) (lf 138550948364346) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 48934106505241) (lf 3162407)) (node (node (lf 120409073885339) (lf 133055537627226) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311931) (lf 1843297) (lf 3539297)) (node (lf 434217) (lf 7047159881) (lf 110016824868412175078228012) (lf 113259898847256))) (node (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 8855446076609772716176) (lf 16980484317)) (node (node (lf 10182981059645284720658) (lf 13826023502) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3825655847) (lf 1794139) (lf 3211577)) (node (node (lf 10478164998020038606868) (lf 16241279077) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 9298023808193998979228) (lf 860261) (lf 3375473)) (node (lf 56628003266567) (lf 58829979639883) (lf 16175177905) (lf 102265050841116))) (node (node (node (lf 25840603750411) (lf 136351119769646) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446959) (lf 8929206032956583854226) (lf 3187075)) (node (node (lf 14429905031) (lf 16241942642) (lf 14429905031) (lf 14429905031)) (lf 94300641405253634983526424) (lf 1810525) (lf 3195205)) (node (node (lf 10671595665) (lf 136355548954736) (lf 10671595665) (lf 10671595665)) (lf 811075) (lf 66528037642343) (lf 3416479)) (node (lf 12416524455) (lf 8634058123378647646346) (lf 2007157) (lf 10940039198)))) (node (node (node (node (lf 873787397950750854) (lf 11678277678) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816082649227) (lf 1504246261309030414) (lf 942135)) (node (node (lf 6420178585566483398790) (lf 13087752250) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102816619602099) (lf 5973401683) (lf 3359007)) (node (node (lf 32437673615379) (lf 14362132566) (lf 32437673615379) (lf 32437673615379)) (lf 103916399648939) (lf 139103053766813) (lf 3359067)) (node (lf 1008893188419813520) (lf 56630687948871) (lf 129758144512170) (lf 131951059927056))) (node (node (node (lf 900812294652502150) (lf 1876131) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686315) (lf 53331750363153) (lf 16712016089)) (node (node (lf 3422773267) (lf 117660629778496) (lf 3422773267) (lf 3422773267)) (lf 3825639445) (lf 66526963769369) (lf 3309867)) (node (node (lf 120407194820747) (lf 15369764960) (lf 120407194820747) (lf 120407194820747)) (lf 68723839311925) (lf 193520556769360) (lf 3178857)) (node (lf 1417379) (lf 14564270279) (lf 139104127639757) (lf 10201374744))) (node (node (node (lf 13624500363) (lf 11677491246) (lf 13624500363) (lf 13624500363)) (lf 1360112928808026126) (lf 50033618214931) (lf 2072825)) (node (node (lf 14429659283) (lf 14631329882) (lf 14429659283) (lf 14429659283)) (lf 12282388647) (lf 1558296054712582170) (lf 3506491)) (node (node (lf 121508719730843) (lf 16912449637) (lf 121508719730843) (lf 121508719730843)) (lf 175926223011896) (lf 1908965) (lf 3506545)) (node (lf 96218610196615) (lf 120410416455883) (lf 7852679251) (lf 113260167282716))) (node (node (node (lf 43433863667727) (lf 12214362166) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446929) (lf 7852433491) (lf 3350935)) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (lf 106115288719529) (lf 53332555816989) (lf 3162439)) (node (node (lf 12953313433) (lf 138555109113976) (lf 12953313433) (lf 12953313433)) (lf 1859779) (lf 66528037642281) (lf 83572547584016)) (node (lf 15637815465) (lf 5436448781) (lf 68727597867093) (lf 105563719991326))))) (node (node (node (node (node (lf 155659) (lf 119857371365406) (lf 155659) (lf 155659)) (lf 58827831877675) (lf 13758980237) (lf 136905641320629)) (node (node (lf 113809185431687) (lf 123157516910646) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 6241820693) (lf 3383707)) (node (node (lf 1261056277933662216) (lf 15369617486) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 136901614280857) (lf 53332555767837) (lf 3342667)) (node (lf 10537345169) (lf 1679555) (lf 1925227) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 8633913991695816810658) (lf 114363102478478) (lf 2039929)) (node (node (lf 10035389090457605750796) (lf 12483076154) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 102816619585683) (lf 14430134471) (lf 3522847)) (node (node (lf 87421711769739) (lf 138552827412566) (lf 87421711769739) (lf 87421711769739)) (lf 103366643826842) (lf 139103053652125) (lf 3318163)) (node (lf 352291) (lf 118211393151111) (lf 68727060930667) (lf 86871619387416))) (node (node (node (lf 2885902347) (lf 16107044899) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 123709085573321) (lf 1711436585663037532)) (node (node (lf 1728659) (lf 12885737536) (lf 1728659) (lf 1728659)) (lf 12685058227) (lf 136904298930391) (lf 3506479)) (node (node (lf 8043492070650799079562) (lf 136354475212896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115557187757) (lf 1843409) (lf 3391851)) (node (lf 1482925) (lf 15638143177) (lf 62129722499121) (lf 133051108442136))) (node (node (node (lf 112709673787531) (lf 123156980039726) (lf 112709673787531) (lf 112709673787531)) (lf 96768768655502) (lf 133604958691475) (lf 2040033)) (node (node (lf 14429905049) (lf 835651) (lf 14429905049) (lf 14429905049)) (lf 66524816023607) (lf 120410684874907) (lf 3408193)) (node (node (lf 19193389082) (lf 16643981414) (lf 19193389082) (lf 19193389082)) (lf 1581245) (lf 7047274567) (lf 3342711)) (node (lf 1384489) (lf 129206375243915) (lf 134706483716275) (lf 15369207836)))) (node (node (node (node (lf 1335431) (lf 10604036126) (lf 1335431) (lf 1335431)) (lf 90068884532266470469812234) (lf 15906480269) (lf 9298276040562678857908)) (node (node (lf 96217938911371) (lf 128655075131446) (lf 96217938911371) (lf 96217938911371)) (lf 8855301943827497320592) (lf 16443416787) (lf 3490065)) (node (node (lf 17044376608787) (lf 133054732320846) (lf 17044376608787) (lf 17044376608787)) (lf 9150449853405299277976) (lf 123709890977997) (lf 3490127)) (node (lf 15100780689) (lf 1745101) (lf 1630362445917470794) (lf 13087408144))) (node (node (node (lf 1368199) (lf 13825761358) (lf 1368199) (lf 1368199)) (lf 4094009387) (lf 53331750412365) (lf 8121032793)) (node (node (lf 14026940559) (lf 131953878499386) (lf 14026940559) (lf 14026940559)) (lf 6863008549520194945170) (lf 53332287348809) (lf 3260709)) (node (node (lf 120407060603027) (lf 14630568026) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 9298167940976811278492) (lf 3473761)) (node (lf 1400995) (lf 5973286983) (lf 68727060930637) (lf 105563317338136))) (node (node (node (lf 11476770955) (lf 16643981347) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 123709085573265) (lf 16980549869)) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (lf 16443220149) (lf 136903762026649) (lf 3309875)) (node (node (lf 8043618172539877081226) (lf 15705350250) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 139100906021037) (lf 1053967672365564066) (lf 3244397)) (node (lf 1368103) (lf 50033081294923) (lf 1657386792527724592) (lf 10940022812))) (node (node (node (lf 25840603766799) (lf 128654538260526) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622121) (lf 133605361344659) (lf 1843393)) (node (node (lf 12282224775) (lf 16107044931) (lf 12282224775) (lf 12282224775)) (lf 66524816023593) (lf 120960977551514) (lf 3522881)) (node (node (lf 1302683) (lf 136355146301546) (lf 1302683) (lf 1302683)) (lf 581699) (lf 6912794663) (lf 3219847)) (node (lf 3288670217) (lf 129207314768011) (lf 134156727894194) (lf 133051376877596)))) (node (node (node (node (lf 1597579) (lf 136350046027806) (lf 1597579) (lf 1597579)) (lf 102815948431499) (lf 43435743043599) (lf 991287)) (node (node (lf 113810124955783) (lf 138550679928886) (lf 113810124955783) (lf 113810124955783)) (lf 63225878470707) (lf 16443482325) (lf 3375389)) (node (node (lf 32437539397651) (lf 123159664394326) (lf 32437539397651) (lf 32437539397651)) (lf 1414163272303001626) (lf 121510733455517) (lf 3359063)) (node (lf 15101075609) (lf 47834058006599) (lf 130307900334251) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 14631067738) (lf 40133852274697) (lf 40133852274697)) (lf 4094009357) (lf 62127843434513) (lf 13872496542763149099064)) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (lf 3825639475) (lf 66526426882073) (lf 3309863)) (node (node (lf 102815008776339) (lf 136354072559706) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 1585320401323098192) (lf 3309923)) (node (lf 434221) (lf 5973286921) (lf 139104396091627) (lf 117657945423896))) (node (node (node (lf 13624270987) (lf 100067235512366) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417126) (lf 1728595) (lf 16980484285)) (node (node (lf 954862087250813074) (lf 14362001475) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501828646) (lf 51133398212635) (lf 3359035)) (node (node (lf 10478164998020038606860) (lf 16242221170) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1581121) (lf 893029) (lf 3408241)) (node (lf 88858040197222780681601030) (lf 99739700883462732043010058) (lf 16175145169) (lf 105563585773596))) (node (node (node (lf 43432789794827) (lf 138550143057966) (lf 43432789794827) (lf 43432789794827)) (lf 62125695688721) (lf 8929206034056095482002) (lf 3260675)) (node (node (lf 819742003801768070) (lf 16643981379) (lf 819742003801768070) (lf 819742003801768070)) (lf 106115288719541) (lf 53332555817045) (lf 3227973)) (node (node (lf 12953313437) (lf 138554572243056) (lf 12953313437) (lf 12953313437)) (lf 1630403) (lf 62129454243913) (lf 3506557)) (node (lf 11342766217) (lf 6241755211) (lf 68727597867123) (lf 95668115193886)))) (node (node (node (node (lf 1006706695) (lf 12214255651) (lf 1006706695) (lf 1006706695)) (lf 129205167055019) (lf 1504245711217672206) (lf 843863)) (node (node (lf 7600770206283894702214) (lf 113262180548666) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 133602945179827) (lf 5973401671) (lf 3408159)) (node (node (lf 50029859659795) (lf 128657222615126) (lf 50029859659795) (lf 50029859659795)) (lf 103916399648923) (lf 123709890928797) (lf 3391835)) (node (lf 1008911880251736216) (lf 47834057990151) (lf 129758144315562) (lf 133050571571216))) (node (node (node (lf 1138699) (lf 835619) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 62128917192721) (lf 16711884985)) (node (node (lf 5570256915) (lf 119859653066816) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 123709622509781) (lf 3326251)) (node (node (lf 120409073901723) (lf 15033221216) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311917) (lf 1585320401323098192) (lf 3211625)) (node (lf 1482915) (lf 15638012103) (lf 130307900154029) (lf 15369175064))) (node (node (node (lf 7453250302387237781643) (lf 13087653934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524510375) (lf 102158438002440724053245970) (lf 2072817)) (node (node (lf 12282224793) (lf 15033172035) (lf 12282224793) (lf 12282224793)) (lf 101167352135846) (lf 1558295504352788506) (lf 3522875)) (node (node (lf 12684861581) (lf 16913309820) (lf 12684861581) (lf 12684861581)) (lf 175926223011888) (lf 1941733) (lf 3539313)) (node (lf 100616656707719) (lf 129206509478091) (lf 7852679219) (lf 117658213859356))) (node (node (node (lf 87420906365067) (lf 13087719478) (lf 87420906365067) (lf 87420906365067)) (lf 97318524526737) (lf 5704933397) (lf 3449251)) (node (node (lf 48932092846101) (lf 117661569302606) (lf 48932092846101) (lf 48932092846101)) (lf 136902151184567) (lf 68725718605909) (lf 3424585)) (node (lf 15100797081) (lf 630857) (lf 108807751456828358694338600) (lf 85771570872336)) (node (lf 15637749897) (lf 7315628109) (lf 68727597867061) (lf 10603749406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155906297886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 14832771277) (lf 139104664576213)) (node (node (lf 96217938927759) (lf 12214640694) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766673) (lf 7852433429) (lf 3293449)) (node (node (lf 1253513) (lf 13825261646) (lf 1253513) (lf 1253513)) (lf 136902151184537) (lf 68725987057741) (lf 3359055)) (node (lf 12953297049) (lf 1745091) (lf 59930565173323) (lf 102264245534736))) (node (node (node (lf 1171591) (lf 12886237248) (lf 1171591) (lf 1171591)) (lf 8633859947400709554314) (lf 114363102445710) (lf 8121131113)) (node (node (lf 10035389090457605750792) (lf 15369453626) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 133603213631667) (lf 118761685926086) (lf 3178789)) (node (node (lf 102815008792731) (lf 123159932829786) (lf 102815008792731) (lf 102815008792731)) (lf 103366643761306) (lf 9298167940976811344076) (lf 3375457)) (node (lf 417827) (lf 927851487757353094) (lf 62129722712141) (lf 10939990040))) (node (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 132505178595529) (lf 1711436585663037500)) (node (node (lf 12013756563) (lf 128655746220096) (lf 12013756563) (lf 12013756563)) (lf 16443154611) (lf 136903762043081) (lf 3522863)) (node (node (lf 8043618172539944263826) (lf 138553498501216) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 103916399665309) (lf 1859683) (lf 3457387)) (node (lf 1876141) (lf 15638012041) (lf 62129454063665) (lf 136349643374616))) (node (node (node (lf 112710479093899) (lf 11677769774) (lf 112710479093899) (lf 112710479093899)) (lf 96218677297294) (lf 133605361377491) (lf 2040001)) (node (node (lf 12282224787) (lf 1597542) (lf 12282224787) (lf 12282224787)) (lf 66524279136281) (lf 120960977617098) (lf 3440961)) (node (node (lf 157232243359758) (lf 16912449638) (lf 157232243359758) (lf 157232243359758)) (lf 1581241) (lf 7047274535) (lf 3424633)) (node (lf 3825541159) (lf 129207314800843) (lf 134706483585203) (lf 10469818396)))) (node (node (node (node (lf 1597575) (lf 128653464518686) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 8707854109071898132620) (lf 991347)) (node (node (lf 113810124955787) (lf 131953610063926) (lf 113810124955787) (lf 113810124955787)) (lf 8855301943827497287824) (lf 14295916693) (lf 3277077)) (node (node (lf 17044376608779) (lf 136353267253326) (lf 17044376608779) (lf 17044376608779)) (lf 1531963) (lf 139103322218715) (lf 3539279)) (node (lf 15101075613) (lf 1876173) (lf 1630362445917470762) (lf 113259361976336))) (node (node (node (lf 1630343) (lf 14362001443) (lf 1630343) (lf 1630343)) (lf 4094042157) (lf 53331750412361) (lf 8121032761)) (node (node (lf 114910844559501) (lf 133053390143546) (lf 114910844559501) (lf 114910844559501)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3309861)) (node (node (lf 102814874558603) (lf 128657491050586) (lf 102814874558603) (lf 102814874558603)) (lf 35738222026797) (lf 9298154428528259072156) (lf 3490145)) (node (lf 1466531) (lf 5973352521) (lf 68727060930605) (lf 10201096216))) (node (node (node (lf 13624254603) (lf 16644333688) (lf 13624254603) (lf 13624254603)) (lf 8707709976289488486540) (lf 132505178595473) (lf 16980549853)) (node (node (lf 15944596496403) (lf 138551351017536) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 136903761928345) (lf 3326259)) (node (node (lf 51129237069837) (lf 16107044965) (lf 51129237069837) (lf 51129237069837)) (lf 139100906021021) (lf 1089996469384528034) (lf 3309933)) (node (lf 56628003282983) (lf 58829174317131) (lf 1657386792259289136) (lf 95667980976156))) (node (node (node (lf 43432789811215) (lf 131953073193006) (lf 43432789811215) (lf 43432789811215)) (lf 62125695688745) (lf 8043744303020015894674) (lf 1135043461647171776)) (node (node (lf 14429708423) (lf 16107724912) (lf 14429708423) (lf 14429708423)) (lf 66524816023577) (lf 990912328639266970) (lf 3547567)) (node (node (lf 10671579279) (lf 138554169589866) (lf 10671579279) (lf 10671579279)) (lf 614467) (lf 13208337187768711561254) (lf 3375485)) (node (lf 7046897705) (lf 8043708269824413548682) (lf 134156727763122) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 138549069316126) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 1504246261309063238) (lf 942183)) (node (node (lf 113811198697607) (lf 105565599039546) (lf 113811198697607) (lf 113811198697607)) (lf 92487031301390908245950482) (lf 16443416725) (lf 3391773)) (node (node (lf 50029725442067) (lf 14362124374) (lf 50029725442067) (lf 50029725442067)) (lf 1414163272302936090) (lf 139103053766861) (lf 3424599)) (node (lf 15101075601) (lf 56630151028807) (lf 129207851638955) (lf 9664512016))) (node (node (node (lf 9740205152083120300038) (lf 15033720928) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315365933) (lf 62128917192781) (lf 16712114393)) (node (node (lf 1812111379) (lf 13087801408) (lf 1812111379) (lf 1812111379)) (lf 7852171315) (lf 53332287332377) (lf 3162411)) (node (node (lf 120407194820755) (lf 138553095848026) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860077) (lf 193520556802136) (lf 3342691)) (node (lf 10773348927599370633250) (lf 99135754527527676485877768) (lf 132507057873101) (lf 119856968712216))) (node (node (node (lf 11476885643) (lf 102266258800686) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417102) (lf 50033618231379) (lf 139104664395965)) (node (node (lf 10671562899) (lf 14362894422) (lf 10671562899) (lf 10671562899)) (lf 12416639155) (lf 1558296054712647754) (lf 3391803)) (node (node (lf 12684861595) (lf 16643981413) (lf 12684861595) (lf 12684861595)) (lf 35738222010417) (lf 958565) (lf 3457393)) (node (lf 88859811120682653817520134) (lf 99740291179273090748661770) (lf 132506789224625) (lf 10469531676))) (node (node (node (lf 25840603750407) (lf 102266795671606) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446957) (lf 1744981) (lf 3293443)) (node (node (lf 963857191877623942) (lf 16644595832) (lf 963857191877623942) (lf 963857191877623942)) (lf 101717107974297) (lf 53332555817037) (lf 3293509)) (node (node (lf 15100797085) (lf 136355683172466) (lf 15100797085) (lf 15100797085)) (lf 1663171) (lf 62129454243881) (lf 3539325)) (node (lf 15637749927) (lf 6241787981) (lf 68727329415253) (lf 100066161770526)))) (node (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 114912858300615) (lf 843831)) (node (node (lf 7600842271574581174410) (lf 117660227125306) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 102816485367955) (lf 1540279456911474758) (lf 3440927)) (node (node (lf 32437673615371) (lf 131955757547606) (lf 32437673615371) (lf 32437673615371)) (lf 102816351084699) (lf 123709890863261) (lf 3473755)) (node (lf 1008911880251703440) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 136349106503696))) (node (node (node (lf 1812062219) (lf 1335398) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 123709085573325) (lf 1121530463204868280)) (node (node (lf 5570453523) (lf 123158187999296) (lf 5570453523) (lf 5570453523)) (lf 4094074901) (lf 136903762043093) (lf 3359023)) (node (node (lf 120409073868947) (lf 128657893703776) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311901) (lf 15101305049) (lf 3309929)) (node (lf 1417385) (lf 13490512009) (lf 9298240007368016167116) (lf 10201382936))) (node (node (node (lf 9887797121271134789642) (lf 113261375242286) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 792729753094504590) (lf 120410953392339) (lf 2072801)) (node (node (lf 14429708441) (lf 15033983072) (lf 14429708441) (lf 14429708441)) (lf 1515577) (lf 121510733439179) (lf 3277117)) (node (node (lf 14832607389) (lf 15704342630) (lf 14832607389) (lf 14832607389)) (lf 175926222979120) (lf 2007269) (lf 3309941)) (node (lf 100617059360903) (lf 113813212455051) (lf 64329148424243) (lf 119857237147676))) (node (node (node (lf 96216999387275) (lf 113261912113206) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849709) (lf 6241853525) (lf 3482023)) (node (node (lf 48932092846089) (lf 119860592590926) (lf 48932092846089) (lf 48932092846089)) (lf 101717107875993) (lf 68725718605901) (lf 3162443)) (node (lf 12953313425) (lf 696397) (lf 136904835670185) (lf 86871082516496)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 112434528969722038816768052) (lf 13087522846))))) (node (node (node (node (node (lf 1138823) (lf 10604027934) (lf 1138823) (lf 1138823)) (lf 90067113590792198824411146) (lf 15906513101) (lf 139104664576181)) (node (node (lf 113810124972175) (lf 15369420854) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 14564368595) (lf 3326221)) (node (node (lf 1515673) (lf 128656685744206) (lf 1515673) (lf 1515673)) (lf 136901614182553) (lf 68725987057693) (lf 3408207)) (node (lf 15100780697) (lf 1679561) (lf 59930564976683) (lf 105562780467216))) (node (node (node (lf 11208351879) (lf 1335363) (lf 11208351879) (lf 11208351879)) (lf 8633913990596238000266) (lf 113813011087502) (lf 8121131097)) (node (node (lf 9731956873) (lf 12483084346) (lf 9731956873) (lf 9731956873)) (lf 133602945163411) (lf 1777753) (lf 3195173)) (node (node (lf 120407194837147) (lf 14630559834) (lf 120407194837147) (lf 120407194837147)) (lf 102816283967642) (lf 8265136760400524181660) (lf 3408225)) (node (lf 811043) (lf 963880284776317062) (lf 62129722712109) (lf 100065759117336))) (node (node (node (lf 9597722763) (lf 16241279011) (lf 9597722763) (lf 9597722763)) (lf 12684992653) (lf 114912858284177) (lf 1711436585662906428)) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (lf 12685090997) (lf 119311441666201) (lf 3162419)) (node (node (lf 8043618172539944263818) (lf 835685) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 139100906021045) (lf 63229100089443) (lf 3506539)) (node (lf 1876149) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 138548666662936))) (node (node (node (lf 112711552868493) (lf 15369355310) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 120410953375891) (lf 1974497)) (node (node (lf 14429708435) (lf 15704342595) (lf 14429708435) (lf 14429708435)) (lf 35737953542169) (lf 990912328639266970) (lf 3473729)) (node (node (lf 19193389070) (lf 131957099724906) (lf 19193389070) (lf 19193389070)) (lf 1581233) (lf 6913024071) (lf 3449251)) (node (lf 7046766631) (lf 120410416439435) (lf 133605898215603) (lf 128653330300956)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 1695823) (lf 991335)) (node (node (lf 113811198697611) (lf 133053121708086) (lf 113811198697611) (lf 113811198697611)) (lf 8855301943827363070096) (lf 14832836821) (lf 3424537)) (node (node (lf 32437673631771) (lf 138552290541646) (lf 32437673631771) (lf 32437673631771)) (lf 33539064422427) (lf 123709890977949) (lf 3162451)) (node (lf 12953264273) (lf 1026937276964864194) (lf 1630362445917274154) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 62128917192783) (lf 8120901689)) (node (node (lf 14027202705) (lf 136351925076026) (lf 14027202705) (lf 14027202705)) (lf 8929061900174174208146) (lf 53332287348761) (lf 3326245)) (node (node (lf 120407060603019) (lf 131956025983066) (lf 120407060603019) (lf 120407060603019)) (lf 35738222026781) (lf 9298167940976408625308) (lf 3514795)) (node (lf 1859747) (lf 7047094345) (lf 110016382146554406048989228) (lf 13087473688))) (node (node (node (lf 10403045515) (lf 16912449571) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 8855446076609906966728) (lf 16980549821)) (node (node (lf 46730922074131) (lf 13825065027) (lf 46730922074131) (lf 46730922074131)) (lf 3825655859) (lf 9150593986187708924056) (lf 3359031)) (node (node (lf 51131384569883) (lf 16108003440) (lf 51131384569883) (lf 51131384569883)) (lf 9298023808194401697964) (lf 827491) (lf 3285391)) (node (lf 56628540203047) (lf 58829979623499) (lf 16175177937) (lf 100066027552796))) (node (node (node (lf 43433863553039) (lf 133052584837166) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622097) (lf 8929188018558074372242) (lf 3162371)) (node (node (lf 14429905055) (lf 16241279043) (lf 14429905055) (lf 14429905055)) (lf 66524279021593) (lf 120410617757850) (lf 3178821)) (node (node (lf 10671595673) (lf 133057014022256) (lf 10671595673) (lf 10671595673)) (lf 680003) (lf 1908841) (lf 3391869)) (node (lf 11879653543) (lf 8634004080183119200394) (lf 133605831098546) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 11677319203) (lf 1597587) (lf 1597587)) (lf 129204227498123) (lf 1504246261309063182) (lf 942167)) (node (node (lf 113811198828687) (lf 12482797626) (lf 113811198828687) (lf 113811198828687)) (lf 92487031319405306755432466) (lf 1761367) (lf 3522845)) (node (node (lf 50031738724379) (lf 15369683030) (lf 50031738724379) (lf 50031738724379)) (lf 1414162721943142426) (lf 121510733389981) (lf 3539287)) (node (lf 864778000343957648) (lf 56629748359175) (lf 129758144512202) (lf 128652524994576))) (node (node (node (lf 900803498022609030) (lf 1335397) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315234829) (lf 62128917192777) (lf 16712114361)) (node (node (lf 5570207763) (lf 113262583201856) (lf 5570207763) (lf 5570207763)) (lf 4094107701) (lf 53332287234073) (lf 3244331)) (node (node (lf 102815008776331) (lf 15033213024) (lf 102815008776331) (lf 102815008776331)) (lf 68723570860061) (lf 193520556802128) (lf 3359079)) (node (lf 1384611) (lf 14027399367) (lf 132507057873069) (lf 123155503644696))) (node (node (node (lf 13624369291) (lf 105564793733166) (lf 13624369291) (lf 13624369291)) (lf 1360113478899384334) (lf 50033483997203) (lf 1139544861982818492)) (node (node (lf 12282175635) (lf 14630469699) (lf 12282175635) (lf 12282175635)) (lf 12416639143) (lf 1558296054712647706) (lf 3473723)) (node (node (lf 14832345243) (lf 16644874360) (lf 14832345243) (lf 14832345243)) (lf 1441187618913452080) (lf 1876195) (lf 3482023)) (node (lf 100617059377319) (lf 99740291233316286277107722) (lf 1990771) (lf 13087506460))) (node (node (node (lf 43432789794823) (lf 105565330604086) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446953) (lf 5973385299) (lf 3326211)) (node (node (lf 963870386017157254) (lf 16912449603) (lf 963870386017157254) (lf 963870386017157254)) (lf 136901614297269) (lf 68725987057755) (lf 3342661)) (node (node (lf 10671562897) (lf 138554706460786) (lf 10671562897) (lf 10671562897)) (lf 1728707) (lf 66528037642313) (lf 3383707)) (node (lf 12416589993) (lf 7315529805) (lf 68727329415221) (lf 102265185058846)))) (node (node (node (node (lf 4764852231) (lf 12482723875) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 114363102478534) (lf 712759)) (node (node (lf 7600842271574581174406) (lf 119859250413626) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 133603213615283) (lf 14564384979) (lf 3473695)) (node (node (lf 50029859659787) (lf 133055269191766) (lf 50029859659787) (lf 50029859659787)) (lf 846779546229620890) (lf 139103322218653) (lf 3490139)) (node (lf 1008911880117485712) (lf 118211393167559) (lf 129207784521898) (lf 138548129792016))) (node (node (node (lf 2885804043) (lf 15704342563) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 132505178595533) (lf 2072701)) (node (node (lf 1269907) (lf 12885729344) (lf 1269907) (lf 1269907)) (lf 7852236853) (lf 119311441764505) (lf 3408175)) (node (node (lf 120409073868939) (lf 131956428636256) (lf 120409073868939) (lf 120409073868939)) (lf 95509714816837451367415836) (lf 15101305049) (lf 3342697)) (node (lf 1482921) (lf 14564335817) (lf 9298240007367613317292) (lf 128653061865496))) (node (node (node (lf 86321394720907) (lf 117659421818926) (lf 86321394720907) (lf 86321394720907)) (lf 96768768688294) (lf 133605092925651) (lf 2072769)) (node (node (lf 12282175623) (lf 1597541) (lf 12282175623) (lf 12282175623)) (lf 35737953558569) (lf 121510733439131) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 16107044966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1441187618913452080) (lf 7047274595) (lf 3342709)) (node (lf 783718705347707014) (lf 129207314784459) (lf 7718330451) (lf 123155772080156))) (node (node (node (lf 113809185431691) (lf 117659958689846) (lf 113809185431691) (lf 113809185431691)) (lf 97318524493969) (lf 7852466261) (lf 3514795)) (node (node (lf 1261056275853246472) (lf 123159127523406) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 136901614297257) (lf 68725718605853) (lf 3244363)) (node (lf 15100797073) (lf 11953940565911115726914) (lf 1117024664621449416) (lf 10939924496)) (node (lf 1400875) (lf 14832738507) (lf 139104933028083) (lf 113260301500446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218a4bdc4650949 0x215a4bec79304e6 0x1e1a4bfc27304f2 0x25fe4bf878104e2) (w 0x257a4c0c42f0829 0x26164b889838c1e 0xe3a4c3c65b0cb2 0x10941ed8989877e)) (q (w 0xedc211498b884e 0x186c490498d884e 0x11a40708018931f 0xf6c1c7839f094a) (w 0x25fc2e6499187d2 0x1d54307895f1327 0x26544c98970932b 0x187444849938eaa))) (q (q (w 0x9524cbc963132b 0x21a43ca899980d6 0x1af44cb860f1016 0x25fc2e687510d06) (w 0x197c32c89871337 0x1cde3bb8736930f 0x1a624cec62b12e1 0x2686370899f8eee)) (q (w 0x4841ae89a382c6 0x15c4495880b114e 0x26744bf89970c62 0x10a42208987133b) (w 0x14410e821f0846 0x38c06c80dd0032 0xe8c32f865b0cb2 0x1934272859b03fe)))) (q (q (q (w 0xe3c1ed85970bc2 0x192c2ae8605073e 0x57c220819e930f 0x15402580d30846) (w 0x26724d2c00f00a2 0x88411e840d0882 0x6407380bf0646 0x15c44a1499d934a)) (q (w 0x12e43de49a79276 0x1b824d5c5711353 0x26841ad49ad8eee 0xcbc4d8c163135f) (w 0x204c45787ed0242 0x25fc4d389ab1266 0x24fc25c87c09357 0x11044d549b392e2))) (q (q (w 0x87c025842302be 0x34c00c805100aa 0x166c4ce80e901de 0x58a4cec9b307b6) (w 0x204c45789ab8242 0x183c3de49b59266 0x26d44dcc4b9136f 0x24ec30789429377)) (q (w 0x19f434f89bb137b 0x14404c49939326 0x3a410f80189377 0x10a44cd8993137f) (w 0x7fc32f89bb0846 0x196c32c865d1366 0x39c4d280189327 0x269605f83229337))))) (q (q (q (q (w 0x14403380190442 0x264c2208423081a 0x266c32d8659133a 0x197432f83db0b36) (w 0x1036220842280cf 0x1a0437549938112 0x265a4e0c35d133b 0x24ea4dcc9bd1372)) (q (w 0x1ba24d4c9631352 0x270e350835d0cfe 0x87400c80e91371 0x178c272898700ce) (w 0xf6c2cd85970bc2 0x15741cf83a3071e 0x1934325865d0cb2 0x19e30386050c9e))) (q (q (w 0x58c4da81090645 0xd7437086830d32 0x1f143ce82e104f2 0x183c2f1c8911026) (w 0x3b421289a9088e 0xe3c4d980f1004a 0xfa41ed89910032 0x11a42f285e10b2e)) (q (w 0x129c033897b094a 0x197432d86590aba 0x19e302864f0c96 0x111c3c9827906b9) (w 0x22824c3c025084a 0xefc26749b98242 0x107c2f084a5138b 0x192c32e86590b2e)))) (q (q (q (w 0x184c44149c78c0a 0xbb44c3801901d2 0x15741ed838f07d2 0x24fc32c89a6930f) (w 0x624d3c65b0cba 0x1094252802508d2 0x24fa1e1c3c10786 0x19ec372865b130e)) (q (w 0x17c44d386330eca 0x250c03387b705da 0x271c30286590cba 0xf6c028859a930f) (w 0x364070838f0032 0x269e25284c71316 0x2644263c4c7071d 0x269c2f0859707b6))) (q (q (w 0x2646302864b0aba 0x14e24d3c7770d79 0xbb431949c98e52 0x18ce40587a30ae2) (w 0x272e4958121114d 0x58c08483230c1e 0x14e439286830d32 0x272433d87650c66)) (q (w 0x10a422389850bc6 0x8407880ed078e 0x11a42f28019093e 0x193c32d86590be2) (w 0xf0c1f2898700ce 0x157430283db071e 0x864c889c707d2 0x262c06080250031)))))) (q (q (q (q (q (w 0x157401084a50bde 0x26444e383e90c0a 0xf0e4cf87248043 0x178e29c83c782ce) (w 0x183c4ca46339016 0x1d9630789708cf7 0x22224c3c60f1025 0x19ee33d89630c26)) (q (w 0x262c012801901d2 0xfa401085e1094a 0x19642ae8991138e 0xf0c29c40218c0a) (w 0x1b4a4c8c9b51317 0x10ec3ca49958eee 0x10ec3be49c792be 0x1c8c35649c9901e))) (q (q (w 0xdfc4e6c1b50dea 0x274632c867a939f 0x4844c5c98b02c5 0x18cc035879493a7) (w 0x264430788691016 0x87421184290882 0x266c074801900a2 0x19644e889bf01c6)) (q (w 0xe8c327865f0cba 0x1934272864b0b36 0x15741cf838f07b6 0x2646307893a8c67) (w 0x165c2f086331379 0x841cf838f07b6 0x197432c855d00ce 0x8630386050c96)))) (q (q (q (w 0x19e0d581af0b31 0x1964490860f1231 0x8632580670042 0x1392033c9ad0d79) (w 0xde42cb463387ca 0x86325802106ea 0x1af64b5860f12b9 0x1392010c0210cb2)) (q (w 0x94212499b88ca 0x27561fe8988937f 0x1ddc3a849d7884a 0x1104223838e93b3) (w 0x27761ee838e93b7 0x1a8a4cbc611132d 0x1d843a546a38d02 0x16c61bf85b10de6))) (q (q (w 0x1d64345c72f0d15 0x277e10d82648e97 0x258a4f0c1cf04a5 0x278e01086590c36) (w 0x279627285e10b2d 0x278a4f3c9a70ea1 0xd72010c0210c22 0x13e43f449e384e2)) (q (w 0x1d5c34f49e9925e 0x183c45749eb8d82 0x18444b849ed914e 0x27c630d88a693df) (w 0x232a4f9c43b0a71 0x183c46149f58c22 0x19644fcc8cb13ef 0x8632f802113f7))))) (q (q (q (q (w 0x27f630786111231 0x263e4fe898f12c5 0x5924ffc13509d1 0x184c43f4a018242) (w 0x109a501c9971242 0x81412a49d793ae 0x14e431885cc940b 0x1b84392875106ba)) (q (w 0x6b415480188c63 0x2826307892a940f 0xa5435287690d8d 0xcc41ab46c7836a) (w 0xb26164860a9417 0x28362fd83330c89 0x283e13080530b35 0xaaa508c9eb02c9))) (q (q (w 0x26543704a138582 0x1f641f287e6942b 0x1b0412b4a178fba 0x59c34f8a198cfa) (w 0x28764d081669437 0x1a640b34a1f86b6 0x1dc43934a218d06 0x289629b8a238ede)) (q (w 0x289e46a882f0031 0x21ec40e808b0031 0x1cbc3964a2990a6 0x14dc516c6e91457) (w 0x1c22518c35b145f 0x1cbc38547098eae 0x1064519c6c30e17 0xf0c29b4a3584ae)))) (q (q (q (w 0x1dbc3b886e2946f 0x19fc374835a9473 0x1ddc38c4a3b8e5a 0x1b6251fc725147b) (w 0x1dc436a4a418cfe 0x1c7a521c69b0dab 0x20cc00c4a419482 0x28f43b6483391b2)) (q (w 0x214447c801891b3 0x22d44128018948b 0x20d446e8018904b 0x22644108018906b) (w 0x1a343a786aa9043 0x13aa068c0d1036a 0x131a346c51507b2 0x19f436044bf897e))) (q (q (w 0x1b0650c86e6898f 0x5160a3800f0289 0x5020a3c43d071d 0x6221ec013002e) (w 0x4e400c48399072 0xddc2724a19826a 0x1ddc3674a4786ea 0x292614883128d9f)) (q (w 0x1c4a38ac7670e29 0x18444bc47138eee 0x1a043ad4a4b9246 0x1bae3758a4d8b9a) (w 0x207643d881d0031 0x982527c6810d89 0x187c4494a51841e 0x145628a838e94a7))))))) (q (q (q (q (q (q (w 0x220c43f84ad1121 0x295e389872494ab 0x1a8252cc7710edd 0xb8c4a1467f8cfe) (w 0x1a9a350c883117a 0x1a9e0da86d10ed6 0x722368c09704c1 0xdfa417c917105e)) (q (w 0x21440e44a5b8dde 0x1844457485192b6 0x1844409495b913a 0x19e43574a5d9002) (w 0xae44e64679836a 0xf9c27546af86fe 0x155c2ae85ea939b 0xc8c02a832094bf))) (q (q (w 0x298e4d3872494c3 0x166a532c21b04bd 0x184c4654a678436 0x187c4414a6990ee) (w 0x29b6511853a94d7 0xd6a537c5ff0bd5 0x1ddc3824a718d82 0x1c6a53ac72514e7)) (q (w 0xe7c2124a778ee2 0x29ee384869e94f3 0x29fe0b38a7d8832 0x109420f80530131) (w 0x2a0e1b983a69503 0x1092542c3e709c9 0x1fba543c08f074e 0x1f92544c331065e)))) (q (q (q (w 0x21ca545c8a7065e 0x59a546c7cd067a 0x1a9c1784a8f9386 0x62353c95505e3) (w 0x62548c81910b6 0x17a2415c8d11056 0x982549c5570aba 0x2a5e0478a958432)) (q (w 0x247a0efc1a903bd 0x1f9254cc61b0c2a 0x2a6e453880b021e 0x2a761a082990641) (w 0x249254fc67d0ea9 0x2a863ef894509fe 0x2a8e11d82490b35 0x2a962ad84070b7d))) (q (q (w 0x2a9e1c4838b08a1 0xc52554c7770e81 0xd72555c337040a 0x27643a04aad84de) (w 0xd623a0c58d0b92 0xb1c1914aaf9472 0x1da43374ab18582 0x6d400286a51567)) (q (w 0x2ade1028258956b 0x2ae612a806706b5 0x19be338866f0009 0x1d4a338c3b71505) (w 0xb42124abb94b2 0x1b5c2638252957b 0x109c3388422957f 0x2b0611c82268ce3))))) (q (q (q (q (w 0x1f12561c4890a5d 0xc52171c2e105c6 0x8144384a15942a 0x4ec2744ac5915e) (w 0x2b26222838e958f 0x2b2e01280bf0031 0x1532340c6810db5 0x1db22a6c1af0aae)) (q (w 0x2b3618986db932a 0x2b3e02a80570b3d 0x109a568c5a10c89 0x14c2cf4ad387ca) (w 0x16cc2cc4ad580a2 0x1c164ec870495af 0x19f437349d98b9a 0x2b6610d82608cfb))) (q (q (w 0xd7433ec67d0ea9 0x2b76034825495b7 0x1394288c5110a29 0x2b7e09e84e88a2b) (w 0x982570c7570e89 0x982571c23b0482 0xa4c1894ae583de 0x1d0e3b887428527)) (q (w 0x13ba4f3c9e704a9 0x1c3a573c37506ee 0x1bf2387c6ef0ed2 0xf4c37786fd8ed2) (w 0x9bc3cc43d386fe 0x93c1388ae990da 0x2ba64bf8ae895d7 0x1092576c5a30c91)))) (q (q (q (w 0xb944654aef8a86 0x2bc623284ee85cb 0xe3a579c5a30b95 0x142c1c74af5873e) (w 0x2be628484e495ef 0xe3a57dc3370fa5 0x25c2114afd891e 0x2c061cf841e95ff)) (q (w 0x12ee25d84c1071d 0x2252581c1bd0615 0x12241c74b05840a 0x14262848af6960f) (w 0xa2e14681bd0515 0x51a146c3eb09dd 0x25c21341478886 0x2c26224841e8887))) (q (q (w 0x77a362ca4d0d89 0x1e9400c4a4d83e2 0x1db432447a58f5e 0x2acc37746838d06) (w 0x182a377c37f000a 0x623d7c6550596 0xa9419341b7836e 0x195416583509567)) (q (w 0x152e2ab854a8cab 0x14aa51dca3b0a69 0x1d62294c5290716 0x124c2f4452b8e5e) (w 0x2c3623084e91617 0x62587c06b0f05 0x2ba2588c0e901e2 0x14d2589c26704c2)))))) (q (q (q (q (q (w 0x13c458ac1630786 0x119457884e50212 0x13bc1ff84e8962f 0x2c6e15285ee9633) (w 0x40a58ec7710d35 0xc52018c03105de 0x15c1f742ef9486 0xd6258fc4e909ca)) (q (w 0x4ec1914b21867a 0x135434187189647 0x2c962d1858a8d07 0x2c9e01183bd0071) (w 0x196443b83311125 0x2c7438d4b298cca 0x136458ec9ab0e37 0x44426c4b2b8242))) (q (q (w 0x1d5c38e4b2d87a2 0xb2c19047458e8a 0x43c0b14b2f858a 0x251432c89429663) (w 0x2cd627b84d89667 0x108a572cae504c9 0x14d259bc057009e 0x2cee26b8b39947e)) (q (w 0x17aa295c52b0e59 0x10dc2e3472d854a 0x29d420a4b3d8ae6 0x21a25a0c539167f) (w 0x171a5a1c8530c3a 0x18744294b45885e 0x2d2602f805a968f 0x21a25a5c21f1565)))) (q (q (q (w 0x2d3e4388b4d8c1e 0x21a25a8c4b90a69 0x217a5a9c85f0c36 0x183c4384b558c36) (w 0x2d66393853496af 0x214a5adc76f0ee2 0x14ac2e34b5d8c26 0x1bdc1bf4b5f8a6a)) (q (w 0x16fc0de85808def 0xb5431e86610cb2 0xe2c30084bd0bda 0x16025b0c867169e) (w 0x284c0df863d0cc2 0x41c1844b638556 0x2d9651c8648820f 0x14da5b3c08d084d))) (q (q (w 0x2d845a14b698852 0x14da5b0c86916aa 0x87c5034b6b8e4a 0x2dbe36d864896db) (w 0x625b8c3c302c5 0x12941d280c107d2 0x1cc44ce8b2096e7 0x2dde0c8809896eb)) (q (w 0x107a5bcc02d0949 0x109a014c4230052 0x14d25bdc3a3004a 0xc8442a4b7596ea) (w 0x2de41d284a496fb 0x2e06217853696ff 0xa41d34b8390ba 0xf0c0b243a7883e))))) (q (q (q (q (w 0x48421d8537170b 0x23403f87f30f02 0x108c01480690032 0x2e1e42a885b1032) (w 0x129c07789d30fe5 0xe924e9c855094a 0x10bc42d89d3005a 0xa945c38b5510ba)) (q (w 0x21a44368b43054e 0x2cdc5a54b8989ee 0x20640748b11170e 0x2e1e42d83a710b6) (w 0x1dc43938b471706 0x17b42f886430ede 0x101c20085a11712 0x13dc2da886910da))) (q (q (w 0x2d841c785b910e6 0x172a3b7c86710b6 0x5c43f94b83885e 0xac0ef4b898f9a) (w 0x2d5a5c5c2db03bf 0x218c5c6c8690cc6 0x6fc0ef476f8ede 0x139443041df85b6)) (q (w 0xe3c20484010ede 0x1dbe433885b16c2 0x215c1988b6f0621 0x167c42a866503fe) (w 0x168414885e7054a 0x28fc29b4b618ede 0x2e3e09084d716df 0x13dc2f88a250c85)))) (q (q (q (w 0xca41988b7c9723 0x2e4e512864896fb 0x2e442f5859316fa 0x10bc5b0866510ae) (w 0x13dc5a18b8710ba 0x16842dc840710e6 0x117c5aa45b990da 0x219c2dc8b61871e)) (q (w 0x16e6434876f10b6 0x1d543ab872b0a6d 0x2d5a5bec5c70eab 0x16e643188690b72) (w 0x219c2dc85b516c1 0x16e6434876f10b6 0x219c42d840116c1 0x16e62dc88690ede))) (q (q (w 0x16e4430846516a9 0x2d5c33188690ede 0x196443945b990d2 0x180c14d85ea8edf) (w 0x1bce379837e96c3 0x191259ccb3909a9 0x262c3f94b878c52 0x274c5a580ef0212)) (q (w 0x129c40c83a50032 0x1874429885b16fe 0x13dc5b549d390d2 0x1a6443987778eee) (w 0x108c21489ab0cb2 0x87c02887f310aa 0x216c40c8b1101de 0x16e45a383db0b36)))))))) (q (q (q (q (q (q (q (w 0x3a44e9469990d2 0x274e434861d10a6 0x2dae0ff83c90b35 0x187442980f113a5) (w 0x1a6442e842f10d2 0x21b4433885b071e 0x108c59b8aca8d33 0x1fca4e9c85b1032)) (q (w 0x129c40c8a19162e 0x214c078885b16fe 0x10144e988690c3a 0x218458c83df09ca) (w 0x219c42d838f0d32 0x1445888b468d33 0x51c1ed84230b36 0x1a6443184c316fe))) (q (q (w 0xe3c43485b91032 0xc5a34cc86710b6 0x142c27249d38242 0x1a645aa450b87be) (w 0x7d42c0469990d2 0x2b2e2f886469433 0x2c46301829b0bd9 0x136258bc5f10c85)) (q (w 0x38c2674b918242 0x1bd41bf4b95894a 0x17bc162860a8deb 0xbb41ac4b978bd2) (w 0x2e6e33e835a9733 0x1a66434869916ad 0x1a625cec6030bd9 0x14da34ccb4f0cc2)))) (q (q (q (w 0x2e7e20b8a7594ea 0x1b4a387c70f06fd 0xc5c43188730eee 0x1fcc09086630cb2) (w 0x2d8c21180ef0852 0x87c02881ff10aa 0x3045b980190b36 0x206425e8b7916fe)) (q (w 0xc5e148885b10ce 0x2d52369c72f0e3d 0x17b443485b9062e 0x13ba18bc6990c02) (w 0x154277471f827e 0x3045b980190b36 0x14da397c4bd16f2 0x1cbc5aa477789e2))) (q (q (w 0x216c40c831710c2 0x18042f688690b72 0x26b438c43178d32 0x1a6604384508b73) (w 0x2d5a38cc1cb05b5 0x191a18bc869062e 0x1b40b2472f8db6 0x26b6170835c9033)) (q (w 0x29f60368a7d02c9 0x152a2a6c3790a99 0x6b4157454b835e 0x11b61bb846c855f) (w 0xab2304c55d0c11 0xddc23842ad835a 0x8860d5822088e3 0x89a111c1ab0445))))) (q (q (q (q (w 0x6ac11242278356 0xfb61ba83ec844b 0x11ca237c37708dd 0x6a40f0447386ee) (w 0xe961b983a483c3 0xb22155c1ad0555 0x157430542c98aba 0xfc61ba83f08c17)) (q (w 0x27521f7c37507dd 0x15642bf49d586ea 0x16062ac85808aff 0x16f22dfc55b0b7d) (w 0x6b450945bd8ab6 0x2ba61a98ae89427 0x1eba560c1ab1581 0x68c10447af8926))) (q (q (w 0xe761b5839c8413 0xf521ebc36d07ad 0x68c10543d586da 0x15ee2a8857a8417) (w 0xa5a2fec5550bf9 0x69414a4297834a 0x74e0d081d2852b 0x116a2d7c5530b5d)) (q (w 0x68c103445b86de 0x7560d081d4840f 0x2c4a0d3c1a70a91 0x694363454986a6) (w 0x1a9e42586a6834b 0x12363c013150d 0x19dc00246758cea 0x1633980048cef)))) (q (q (q (w 0x6d2339c6a50369 0x1aac0da46a58d52 0x6d635681b48d53 0xed21bfc6f106fd) (w 0x1d8c31043b58df6 0x1a563b886948c43 0xed2347c7670d1d 0x1d5c34443b58ece)) (q (w 0x1a4637686908d13 0x1be234bc6ed0d2d 0x1da435846ab8ed2 0x1ac63b486b48d5b) (w 0x1a921bfc76b06fd 0x1d8437946a58ec2 0x163a780048d6b 0x1a12354c74f0d51))) (q (q (w 0x1c8c38046858e46 0x19d639186748ddb 0x1a1a378c7230de9 0x1b7c35d46878dbe) (w 0x1b3636f86cc8d77 0x6233bc6df0ced 0x6ec00c41a98352 0x6be0d780188377)) (q (w 0x620d5c1ab0031 0x6e400c41ad835a 0x1b7e41380188373 0x62379c8370031) (w 0x20f400c46f58fe2 0x1bee42480188df3 0x62380c8450031 0x213400c47238f96)))))) (q (q (q (q (q (w 0x1d5e42080188e9f 0x72200cc77f0031 0x440e4400b8016 0x5600a81c88023) (w 0x69a0e4c8290391 0x20e20d3c54f06e2 0xde42a5454f91c2 0x1d8e2ae87ae8ec3)) (q (w 0x1b7a0d7c379035d 0x237c379436986d2 0x72647081c88dbf 0x1be2379c7fd0de9) (w 0x23c437d46f591ca 0x1bee47687008df3 0x1d3a380c7d70e45 0x23a43ab472391ea))) (q (q (w 0x663c580188e9f 0x1b1a3abc45d15f1 0x29dc38346c7800e 0x1da636a83128ecf) (w 0x17a23b5c2d51425 0x1b6c32247718a96 0x2c0d6477f8626 0x154112478b8022)) (q (w 0xc8c11d82248f5f 0xc3c2c747cb864e 0xd6c33e85ca8fe3 0xe9a414c331104f) (w 0x1da434d483787b2 0x20e62448b0a8ed3 0x20f62f5848b0bdd 0x106c420ca7b02c9)))) (q (q (q (w 0x107c02983f0908b 0x1c6c26d4849884a 0x237e19d8678909b 0x45c32488d909b1) (w 0x1bba470c33709fe 0x6ba1cdc39b0726 0x2e6a543c0eb01ca 0x15dc4e74af98662)) (q (w 0x2a7c2e54b0b8af2 0x2d562a28b249627 0x17b25abc0c908d9 0x1441124b638c16) (w 0x540058a9096e7 0x114c2f64b9b8022 0x105a5d1c2911743 0x1b421988419082))) (q (q (w 0x267c0348164974b 0x3a40788a90974f 0x2eae1c884149753 0x1a0a5d6c99d06b1) (w 0x135a5d7c5a307a2 0x18544344bb18e36 0x26741af4bb390de 0x2a0c212435f8eea)) (q (w 0xd625dac053000e 0x2ee60b18bb79342 0x1c162e387050829 0x12925ddc1630fe5) (w 0x8fc2df4bab9756 0x2efe2cb859f177b 0x1d325e0c0270351 0x8d42d7c5af0de2))))) (q (q (q (q (w 0x2f0e1f284ea8e9b 0x2f165bc80bf1521 0x13a405f80571521 0x273a5e3cb7909ca) (w 0x171a5e4c5ad0b56 0xf945df4bcb8b46 0x1bae375835c977f 0x2f3608884ff09ad)) (q (w 0x116a5cdc8671735 0xf4426a470f8e1e 0x7e00f839c979f 0xe762908523071d) (w 0x1292290ca590c85 0x260426a839108a6 0x129406184708a47 0x105c00f841497a3))) (q (q (w 0x2f4e5158534803f 0x1816302845f0bd1 0x2f5614d86070bd5 0x2f5e1fa83f30829) (w 0x106420a804107ad 0x2f6621785388083 0xfce1fd83f30b15 0x1cfa5e3c465178d)) (q (w 0x4bc297473f8cf2 0x2d6c3234bdb95e2 0x2f7e516853497bb 0xe245ed4be186b2) (w 0x119418b83eb070e 0x2f8e0978af097b7 0x13b609f83eb09d9 0x77e30582c903bd)))) (q (q (q (w 0x182a5f2c32f1475 0x141c29a4be78596 0x2fae51b816297d3 0x29d61e48a751301) (w 0x87c5f6c12d0649 0x17b40848a4897df 0xca43234bf189d2 0x2fd62d1886a97e7)) (q (w 0x2f24175827706ad 0x192432385fb0bf2 0x165c10a85be85d7 0x16ac2e34bf78b3e) (w 0x2fee15282da97f3 0x1d7a5d8cbb102c5 0x144c1c74bfd8cf2 0x10245de4bff8a2e))) (q (q (w 0x8225dec5970b3e 0x296a352c6a50d6e 0x2e4a35bc0410dfa 0xe3a5c9c507066e) (w 0x14ca600c4c5097a 0xe3a601c5010952 0x2622265c4cd0996 0x2eaa266c48f080a)) (q (w 0xd6226ec3c909ba 0x4ac27449898662 0x3016198835a9757 0x3012603c0e30335) (w 0x2602604c85712fe 0x1822605c4a50722 0x2be42e64c0d8596 0x303e5548b2495f3))))))) (q (q (q (q (q (q (w 0x28ea5ddc0ef1775 0x114c26d4c118662 0x131424f83169827 0x2d3c434861b10be) (w 0x10bc5b74c159766 0x30665b784d4982f 0xc8260dcaaf0c8d 0x215460ec2a5042a)) (q (w 0x2ea260fc3290662 0x42409088551696 0x2ecc07787f302c6 0x14dc39886a31686) (w 0x1984436842f16a6 0x2d0e4398b4f09ee 0x2f6c4348ba9168d 0x11ac2f74b47978e))) (q (q (w 0x21845a38b5297b7 0x2ecc4318c151686 0x2d7a5a1cb4f0cb2 0x1c925afc42f0b46) (w 0x2d7c299855f181e 0x19844364b5f885e 0x2d3c4348b5f181f 0x13dc253886b07a2)) (q (w 0x2d7e4318b4310e6 0x2d7c60ac659169d 0x30865b78b3496bf 0x2df621785a316f9) (w 0x1c945398a3d0a45 0x1984436842f0a6e 0x13dc43583d1169e 0x2eb2291cb5310e6)))) (q (q (q (w 0x19642914bad8652 0x2d0c4318b4f16be 0x190c2f887708a47 0x168c299872714b2) (w 0x10042724771885e 0x1dc46074b5f8812 0x216c5a784a710d6 0x2d3c3b78bb308ca)) (q (w 0x21845a1886316a6 0x129c4c5476f8a46 0x308e27481090ee3 0x1fcc611842f181d) (w 0x49e23284e9024e 0x2d4a611ca2b0e8d 0x21cc28387cd024e 0x21844318b4f1766))) (q (q (w 0x19643b784f10a46 0xeec5bf4127969e 0x2a340978bc48edf 0x296426e864915e2) (w 0x14dc392872714e6 0x10bc2d1866510ae 0x2f1c278846510e6 0x2f16202838e89bb)) (q (w 0x137643584dd181d 0xc8a607c4af0a71 0x13745a94c25854a 0x49c32c8b4f1766) (w 0x2d3c5a1852310c2 0x10bc5e5412790c6 0x17a45ab85ea89bb 0x2d0e1528b8a8a47))))) (q (q (q (q (w 0x49e5a78663024d 0x2d3e09081171711 0x8825abc1f90b01 0xe8c4df4b89847e) (w 0x20c03f8a90937f 0x30661e48c189797 0x1bf652d86fd07a9 0x309e249848b0c65)) (q (w 0x172a614c2cb0645 0x2ffc2754c2b8a56 0xe241cf8bd0985b 0x30c60288422985f) (w 0x30ce13a82770cf1 0xc5a61ac2b30349 0xc5e5a38465098a 0x2a3442a8bef1751))) (q (q (w 0x21cc32383290662 0x2d1e24f863c951b 0x2d0c2f682db03ea 0x2d3c5dd41f5854a) (w 0x26740fa88551812 0x307c5cd41f58d46 0xb7417b82ff06b2 0x214c54685f103ea)) (q (w 0x21a4332861d10ae 0x2ecc439831710c2 0x1c9c52c8731133a 0x108a5a7cb5310da) (w 0x2d3c29a4b9b8792 0x3bc3f94b4f90c6 0x218442a8b3b0242 0x214c2298465054a)))) (q (q (q (w 0x152c30e85e90bd6 0x190c2f8885b10d2 0x21ac2d1872714b2 0x17f23f9c87316a6) (w 0x14d23aec6f10eba 0x2ecc4318b4f0fe6 0x21c432c887110da 0x21561ff8afc8fe7)) (q (w 0x17f23f9cb4d0fe5 0xcec13b8afd97fa 0xb741ac835d0672 0x2a342f8847f03ea) (w 0x205c432866510ae 0x1cc44ce88730bae 0x186c42f872714b2 0x21c4434861d10a6))) (q (q (w 0x15d41168afc969f 0x171c2e582bf08fe 0x21ac2d186490c86 0x175c40b8865169e) (w 0x1cac54f886910e6 0xd6240bc72714b2 0x7d43ae82dd057e 0x216443285f108fe)) (q (w 0x214c4ce88710bae 0x21a430d885f0c3a 0x2a345fa41f590ae 0x199442b81f50c86) (w 0x21c440b83ad086a 0x1c9c52c873110e6 0x186c42f861d10a6 0x11fc3ae41f590d2)))))) (q (q (q (q (q (w 0x168c58b42bf857e 0x1194435854b0bd2 0x217c0fa8861062e 0x21c4436885b0c36) (w 0x2ecc3f9886910e6 0x7d63938a5910c6 0x107a18bc13f1695 0xfa421147f38776)) (q (w 0x1e045e58a91102f 0x14dc214843b137e 0x219630085e890af 0xf7457a486b88be) (w 0x2a445e58423084a 0x10a421d89bf0f02 0x1e06433885b0a6e 0xafe32482bf0c85))) (q (q (w 0x215c2a5886b0f01 0x186c429885f01d2 0x21c4436885b0c3a 0x4f4277478190d2) (w 0x7d43c0485788d6 0x2ecc431812710ba 0x10320fac8710cb2 0x2d340fa440d87b6)) (q (w 0x17c45f941f58cc2 0x10fe21f8ac88f03 0xe9a222c4451601 0x148a434c38707b6) (w 0x7d443845239596 0x21b64e0873083eb 0x21220facb4d03e9 0xcc43234849873e)))) (q (q (q (w 0x2a3615483269383 0x152e2a58605071d 0x17b2564c3ff160d 0x17aa3c0c3230f02) (w 0x3c45ae4acb8522 0x4ac6008a9110e2 0x139454284e907b2 0x219c42d8bc708ca)) (q (w 0x217428387cd09e2 0x13dc4308bb3024e 0x49e43181f510e6 0x2d4a0fac46b1755) (w 0x5bc2674127824e 0x216e203838e8f9b 0x1732093cc15024d 0x15c42e6485d8a56))) (q (q (w 0x219e503832290c7 0xc52093cb8d024d 0xe7c25248739482 0x30ac4f94a4188ca) (w 0x141c5ee4a918876 0x2c0642e853895eb 0x2c1e2fd85f91791 0x6a258bc11709ad)) (q (w 0x22225a6c02b0186 0x186c43f4b4f90c6 0x2a7c5a74b539112 0x224452a85390e56) (w 0x141c4494b4f9106 0x22340b8865b0f9e 0x2d76218842f0f06 0x2e36194832510e9))))) (q (q (q (q (w 0x13e4449834d0f9d 0x28a41304ba989ee 0x2eae133827110a6 0xc941948ba91475) (w 0x166c2e882609753 0x2eee27b8c109767 0x1f3c2d18bef1115 0x172c194833d10ea)) (q (w 0x224c138835b180a 0x19ec3308659111a 0x1cc44ce84230852 0x28ea5e3c72b153e) (w 0x1964594889309ee 0x22045d488750cf6 0x2fbe330867a9753 0x2ea45d58bf3911a))) (q (q (w 0x207402c805707ce 0x168c5c987ce9753 0x1e0c43a888b02e2 0x2eac13c8a97043a) (w 0xc925fac81d04ce 0x21d409b8bfd8432 0x2fd41ad8c050652 0x2234449899d10a6)) (q (w 0x198432c8731178e 0x108c214867b0a72 0x2ea640e808d1752 0x4dc192821f1115) (w 0x2ca444988750b46 0xca431688910cb2 0xd6c1ae85cd0b96 0x2f1e27886469653)))) (q (q (q (w 0x196427585db1126 0x44c4488881034a 0xc4417382ed022e 0x1e9c1978359062a) (w 0x5c40bb88750f9e 0x16442987830432 0x9d413b81ff00aa 0x2ca45d5827104f2)) (q (w 0x26743408a9f14b2 0x14e4398872b0e4e 0x21f440e8885085e 0x2d7429a41139752) (w 0x2ca65d4887d0a72 0x120415c80b701a1 0x135c0f4822f01f6 0xd641ad815302a2))) (q (q (w 0x1c944ce8697147a 0x1e9a05bc32f0e62 0x2954068c4b901ba 0x120435740fb9122) (w 0x5440f4822f07f2 0x166c445422f82a6 0x2e3215cc5a10b46 0x9521fcc35b180a)) (q (w 0x267452783f903fe 0x223433488768903 0x223234bc27304de 0x1abe3328669169e) (w 0x13c427b84eb1101 0x2d3e2838b7494ab 0x22225aec5ed111d 0xcf43e74b758c36))))))))) (q (q (q (q (q (q (q (q (w 0x2fd61768890971b 0x5e444884b90f4d 0x18544444c098cca 0x39c43f4c11911e) (w 0x10cc2e54c1596ea 0x234029887d0572 0x307c240875a983f 0x20740bf878300a2)) (q (w 0x2234138816d004a 0x197433388771126 0x5b660a80690cd6 0x12043988a550a6d) (w 0x223406881128903 0x224c32c865b1122 0x2dd443f80690902 0x10c434b804f00a6))) (q (q (w 0x5b4441808d10fa 0x305440e807b0f06 0xae46048a9081a3 0x197c3348893111a) (w 0x1e0c34b80d110ee 0x207403d805300a2 0x9460a816d1106 0x34610d832680f7)) (q (w 0x28a20b6c6591125 0x1ec429809101ce 0x301203dcb7510fe 0x3ea15cc4f7145e) (w 0xcdc32440fb8a62 0x15dc2bc8bc89453 0x15e65b28c048aef 0x2bd42f885f316b9)))) (q (q (q (w 0x3041918875066e 0x197c44983630186 0x3ec0b987cf1122 0x19940b5866b1106) (w 0x19d41cb88888be7 0xcc1da80ff019a 0x16b45838577036a 0x2bd432485f90bf6)) (q (w 0x1ca4442881b10f2 0x1a44018872714b2 0x223421d853b0e62 0x5cc3e785070cd2) (w 0x5e43d3865f1126 0x3ec448817d0f06 0xc6332866b1106 0x222c429869715e5))) (q (q (w 0xce192821f0432 0xcc43a83370061 0xd8c2f9881d0076 0x10ec29d872b153e) (w 0x5f43c18669111a 0x224c0b987cf0a0e 0x5ac33280fb0cbe 0x1aba018c66b1106)) (q (w 0xac13188530d2e 0x1e0c21d803101da 0x5f41b38883111a 0xc603d866b0cd2) (w 0xc9a0bcc0ed16a5 0x198c33d4397843e 0x10dc21a870e876b 0x11dc24c80bb0bbe))))) (q (q (q (q (w 0x2cd426a8b2515e6 0x1b9c51e8aa9153e 0x2eac1fc84f70dc2 0x198432c888d1126) (w 0xf9c5d4888101f6 0x221443c800f00b2 0x5e4018887702d6 0xfe61e483b51106)) (q (w 0x13c427b89ff1101 0x15de06183b51106 0x223c4468b550bdd 0x2aa450186170cc2) (w 0x30c2bb85350e4a 0x39c43f84af0182 0x3543d383b51106 0x17cc4e888928be7))) (q (q (w 0xf240bc83f9103a 0x20721fcc07b0846 0xfe44458817182a 0x21d203dc17900f6) (w 0x17b43c085f11382 0xfe6018887702d6 0x29641fc8617111d 0x39c2bb872710fe)) (q (w 0x2ea429c80c30182 0x220c0bc803110ee 0xfe603d8429076a 0x39c3d384af10fd) (w 0x141c51840d581aa 0x5bc3c187cf04f2 0x2f24324457782ee 0xd641ad81e905ce)))) (q (q (q (w 0x1cc4393899d14b2 0x221440d88790a6e 0xed444185770f4e 0x22022f9c03110ee) (w 0x5ac27884f7139a 0x17ca2fdc3b51106 0x15dc3d384b7096a 0x220c07d8661111a)) (q (w 0x15de0188877076a 0x21d40b880330f05 0xca419e83310f9e 0x14dc3958a9f0aee) (w 0x223406a881d0bf6 0x5ac1fc80fb0cc2 0x220c0bc803110ee 0xce03d8429076a))) (q (q (w 0x3ec5d480e71405 0x21dc01988930cb2 0xed444181790062 0x26745cc87a68067) (w 0x2ca443f873101ba 0x220c44880fb132e 0xc443b8c15076a 0x19f4579407b82f2)) (q (w 0x9e4445835b01ab 0x5c4275878307d6 0x141c27b87cf1102 0x44c40e857709e2) (w 0xc443b816b182a 0x1984446842f02f2 0x220c019887d00f6 0x1ee03d816d076a)))))) (q (q (q (q (q (w 0x196c07d81131119 0x5e401888770cb2 0x44e60a83b51106 0x214c34b806f0901) (w 0x1e0c02c82190862 0x1f3c43a8171064a 0x44c449833d0662 0x305440e807b0652)) (q (w 0xed4441803310fa 0x5ac018887702f2 0x12e41768be08063 0x46408e86768067) (w 0xd6415d864680f7 0x285460241138672 0x22413041798662 0x46c08f867487f3))) (q (q (w 0x147428d838e8903 0x15de27c8be48a37 0x17ce19582e706b1 0x17ee134826b0369) (w 0xc9a34bc32906b5 0x2cea357c3250586 0x121c2f4472989f2 0x20413147818922)) (q (w 0x270610e805a932f 0x9824e6c21b0649 0x23c21349ff84fa 0x121e243846c9407) (w 0x78657281e104c9 0x2bda52ac0bd0349 0x2b041324af5891e 0x31c2724ac184c6)))) (q (q (q (w 0xff41f84af789d6 0x166420083ec960f 0xaa41914b298b3e 0x20745038bda9677) (w 0x180c2f54b5390f6 0x314190429f853e 0x9c12f4b55864a 0x45c555402784c2)) (q (w 0x2fc59b881c96bb 0x2ea608881649733 0xb8435084c90f6d 0x2aac36d8aec8d43) (w 0x20c2124aab866e 0x2d342524bab8746 0x1b16362825697cb 0x279e579820513cd))) (q (q (w 0xd4250aca1506b5 0x30561208c098586 0x6b260fc0ed1069 0x12245e24c2b8182) (w 0xaaa5e2c4ef09d6 0x30de2f785e9058a 0x110c583cb070849 0x30ee23285ee9873)) (q (w 0x11942f482c50bdd 0x30fe1158ab4987b 0x119461e82ab0bdd 0x9e406a8c049883) (w 0x6ac0d4826481ab 0xdcc1ba84429887 0x1a8635088828887 0x9bc49f844d0f25))))) (q (q (q (q (w 0x10242df4c4584e2 0x167c5c48596988f 0x1ecc07387a49713 0x108c1db8bc49893) (w 0x73455a4c4b884e 0x14ac29d41d183a2 0x141c555453b95e6 0x313635886729557)) (q (w 0x26b2627ca4f04a5 0x19c12949ad84e2 0x31461ee842280cf 0x2ae2629c2490b7d) (w 0x9bc6024c558652 0x3ac0728a2698af 0x11bc24484ea98b3 0x3c07b446f8e3e))) (q (q (w 0x10a45cd4c5b800e 0x2b760ff8adc9737 0x317616d80eb1855 0x2b0a62fc1cf1275) (w 0x166c27584ef0812 0x318e06185ec98c3 0x33608a80cd02a1 0x167a08ac5ff0e59)) (q (w 0x230a200c5990802 0x319e45c8c658c36 0x31a648e861b12bd 0x31ae03780790ef9) (w 0x31ac3ff806b0f19 0x31be30e887698db 0x18744824c719186 0x187449d4c7390fa)))) (q (q (q (w 0xe6420c4c759106 0x31de21985cc8733 0x31e6446861d12bd 0x1f7a62fcc5f1105) (w 0x18744a44c7b867a 0x187443f4c7d910e 0x2222640c61b18ff 0x320e64089190c3e)) (q (w 0x226c3ff810f0fb1 0x203c08787e8990b 0x187c4884c879156 0x294c4914c899102) (w 0x2b6e1388ada94a7 0x1fd4645c61d1015 0x323e30e8892991b 0x10bc20b4c9192ca))) (q (q (w 0x325630d89049927 0xc9264bc61b1225 0x314e200859918a6 0x32661df83c10c79) (w 0x326e45b80790ff1 0x81e10386750d71 0x254c008800b0df1 0x4400588208d73)) (q (w 0x4ec1934c9d914a 0x6ac0d4825e993f 0x32860e480110016 0x98412f804f1781) (w 0x327600a8c9c9783 0x2f02651c1370649 0x546504ca596aa 0x329665283249943))))))) (q (q (q (q (q (q (w 0x443794ca7841a 0x202400a88090016 0x4400a88249013 0xb22654c8c10016) (w 0xc82655c5eb107a 0x7c412f4cad858e 0x12242364caf83ee 0x9941088ac09963)) (q (w 0x83457183249967 0xb061608cac996b 0x32b60fb81f104b9 0x32de218843b1211) (w 0x32e627b84f90fdd 0x1e8265dc7550b99 0x1ed265ec7ed0972 0x105265fc9330972))) (q (q (w 0xf4420b4cc187a2 0x13bc58c83ee9987 0x331609d832487df 0x32e43ee85071269) (w 0x33260298af0998f 0x2ca2665c1f104c5 0x86c2cf4b298436 0x2e862f88ba0999b)) (q (w 0x14b61c383890a59 0x17b2550ccc71541 0x203259dcb3b018e 0x2de40794ccf8b46) (w 0x265e0ec899699a3 0x334e1f5812f09d5 0x33562cc80590b2d 0x335e03f80830de5)))) (q (q (q (w 0x33661318051044d 0x50266dc6151015 0x336c4084cdd80ae 0x33861e884d899bf) (w 0x338e400861b1015 0xc52672c13109d1 0x269c4ca8255007a 0x8142c64ce7840a)) (q (w 0x33ae27b880299d3 0x314a676ca3304ad 0xf942114cef8cc2 0x33ce044842299e3) (w 0x2046154cf58896 0x1eda67bc26305b6 0x250a259c4ad0966 0x12ce25987c5095e))) (q (q (w 0x33e648984b90f65 0xf042c085d504c1 0x4d409c81a88bab 0x12cc67c892099f7) (w 0x33f61e8896c99f3 0x33fe3d884af11f5 0x1efa3b7c76f0949 0x97a3dfc93d095e)) (q (w 0x3041574d0180a2 0x8745074d0385b6 0x34066808262941f 0x2632682c60f1015) (w 0x30aa683c38707e2 0x342619183250432 0x342e27884e91541 0x1ab41bf800103a9))))) (q (q (q (q (w 0x79c2bd87390e76 0x10bc43e40018aa2 0x7fc2cd4739911a 0x343e03c887c9a1b) (w 0x2bd2518c32f1461 0xddc5a644c18982 0x28662ac8a1895eb 0x31625a6c0891795)) (q (w 0xdd442a4bcb81de 0x2b261bb8ac890ab 0x1e2a62cc08719ad 0xd4c350478b802a) (w 0x2c7e5238b1e8d43 0x1c3a5cbca93172d 0x15543ae470f86de 0x1bf61b686fc8ebb))) (q (q (w 0x81a5e2cae71789 0xe1c41b42078346 0x2f262a98bc8906f 0x27a0e8c1a103a1) (w 0xfb204ec09d000e 0x27e2cb859900b2 0x30ba3c5c1c90f15 0xaa459d4c2f898a)) (q (w 0x30e604b8c389677 0x327205bc117016d 0x182c2f54c9d914a 0x240a04cd7907a) (w 0x8d44e74d11800e 0x34561f28c4a9a27 0x345e48784310f3d 0x1c9c68cca5915d9)))) (q (q (q (w 0x341e6838a829a37 0x1643384c399872 0x347e02a8bc09a3b 0x882690c5e70a99) (w 0x8862cc859700b2 0x6a239fc73f0af5 0x310a691cc5d03ba 0x23fa692c0e501d6)) (q (w 0x1bca693c7930866 0x2af2694c095011e 0x10042df4d2b812a 0x546214d2d8b32) (w 0x4400a87229a5f 0x19c2698c9570016 0x2a42699c00707d2 0x13dc4664a918b46))) (q (q (w 0x34de05f81429a6b 0x34e65e688d90c8d 0xc8a01cc3c50071 0x70c54e83c58f5e) (w 0xa9465547af8682 0x16463a28590953b 0xa943a2c76119ad 0x147628e84ba9a77)) (q (w 0x34f65a181ef17f5 0x6ba3a5c74b0149 0x155c0058011002a 0x350614c878a9a7f) (w 0x72400880150351 0x351624586089a87 0x1fca36ec6a90db9 0x2fda3f9c5810782)))))) (q (q (q (q (q (w 0x2fde1bc83750706 0x2de26a3c4650bd1 0x42c33b4d4988ca 0x346c5c0410d821a) (w 0x352e09884ea9a37 0x1c7a6a6c3e90b3d 0x2aec5794d4f87d6 0xa0c1304abb95da)) (q (w 0xc941a48d409aa3 0xa6418f4d53864e 0x2041324d55868a 0x16762a6859c8103) (w 0x2fea6abc2a50641 0x14ac5794d598056 0x357661986f69ab7 0x357e15282990c11))) (q (q (w 0x3586193804f15c5 0xc826aac12d1aa9 0x16842e44d619ac2 0x34b412285989ac7) (w 0x359e139877c9acb 0x261a6b4c9871015 0x191a4c3c80b0cca 0x2f025d0c4d71742)) (q (w 0xbfc69f4d6b827a 0x30a43964d6d85ee 0x15402c8af09853 0x125c0768c489adf) (w 0x4400a87a49893 0x1eee3dd800b0f76 0x29f454f856318ed 0x10cc50081210d3e)))) (q (q (q (w 0x8345aa4a7d80da 0x5400581aa9ae3 0x35d669f8cd69ae7 0x20aa17dc2fb05f2) (w 0x240c00a80110016 0x1bd430e881c9aef 0x35ee30a892a9af3 0x28046bec10f0fb9)) (q (w 0x18544534d7f82ca 0x247c30a89189b03 0x23fc1e889249b07 0x361e2b584189b0b) (w 0x25a46c4c61512b9 0x35f60908d7c9b17 0x1bd26c6c3d11655 0x186c4b04d8f8c3a))) (q (q (w 0x18744b04d918c2e 0x30466088d938c32 0x1ef26cac61d1231 0x18744954d978c3a) (w 0x185430c88889b33 0x5400588349b37 0x18344a14d9d8022 0x45c09087c89b3f)) (q (w 0x368e08887d09b43 0x369612a89eb1401 0x9526cec9391b39 0x2c37a4a6394c6) (w 0x369e4a48011002a 0x105a35cc0150d71 0x163a519c2551466 0x1ac6d24da98792))))) (q (q (q (q (w 0x36b60358a009b57 0x25ea6d7c2051b55 0xf1a1dfc3b7077e 0x106a6d8cb8100f2) (w 0xfc61f4db380f2 0x139261fc25704a6 0x35bc1f5859b0ca2 0x3484193465188ca)) (q (w 0x1c7c09f821f0b3e 0xc9c2ca8b1a9a43 0x36d609e885708d6 0x36de54e86370e59) (w 0x36e6012802b13bd 0xd626ddc27106b5 0x17446b24dbd85c2 0x359401345d18b32))) (q (q (w 0xc4c0218208804f 0xa9c63142098622 0x318e6158c629b7f 0x15ea205c40b0b7d) (w 0x23fa0f3c56503ce 0x1e450d4dc180f2 0x371603c81669b87 0x371e137806b151d)) (q (w 0xa542fe86cd0ebd 0x25fc46346cd856a 0x2d945054dc995d6 0x33a62d18ce896cb) (w 0xde41bb8385172d 0xcf427f8d389b97 0x373615285ec9a73 0x1362581c1c31605)))) (q (q (q (w 0x30144914dcf90e6 0x7660ec82629ba3 0x2afa6e9c06b02c9 0x227419883110ad2) (w 0x246a55fc291054a 0x15142d085850b2e 0x1fc21145858792 0x10ec47d878f1bab)) (q (w 0x1d442e58429085e 0x72c57a8253134e 0x17bc2f5863705b6 0x198c4898545157e) (w 0x247413886591246 0xf2433288b90cc2 0x167c48d45858b0a 0xf242a281ff0b12))) (q (q (w 0x2afc2c28c7e957f 0x23ec41b8bbe8b0b 0x247446a8429085e 0x165c1f288fa906f) (w 0x31fe28086f0957f 0x237a6ebc3e51221 0x174465248df8672 0xca4198889d0436)) (q (w 0x289a6ecc63f11aa 0x376e06b8cd501be 0x32925fcc43517f1 0x166469685d10492) (w 0x7fc6d44ddd8436 0x36a604482610846 0x2bd26efcc330ebd 0xaa45ed4de194c2)))))))) (q (q (q (q (q (q (q (w 0x13dc23a85229bc7 0x20dc21b89110de2 0x157c39985cd17f2 0xcc430a891f034e) (w 0x244c2a2891511a6 0x248c33288b90cc6 0x263c330891d0cb2 0x2a7c3718a591236)) (q (w 0xfc10545238dce 0x95c2d68253007f 0x15862e685cb0ac2 0x18742298b1b10fd) (w 0x20dc48884f709aa 0x69c39a86bb0ac2 0x217c54c85d70b0a 0x2a7c291889d1bba))) (q (q (w 0x1b8437389a7147a 0x198c489854511aa 0x198448e86591246 0x375a291c91b131e) (w 0x1646904561966a 0x2fec0de8af51a5a 0x11b22c2cb1b1686 0x2c6c2c286010186)) (q (w 0x187454c887f0e5a 0xb746e8889d1bba 0x151446a852306ba 0x196433288b90cc2) (w 0x2afa291c91b131e 0x16842e189110082 0x191c020c64509ee 0x1aec6198209056a)))) (q (q (q (w 0x2fe439987350dda 0x2a7c0d3855f0ace 0x2654539861514b2 0x245437086e30dce) (w 0x9d43318913105a 0x217c6ee889d1bb2 0x22e448e852304e2 0x151448d86610cca)) (q (w 0x263c32c892311aa 0x2fe402081128b0b 0x265454f87090eda 0xacc15d82090dae) (w 0x1cd437686bb1866 0x157c2b381a70e66 0x22742c283590c2a 0x9d442f8dd91bba))) (q (q (w 0x245448d852304e2 0x244c2a288d5105a 0x248c33288b90cc6 0x263c330891d0cb2) (w 0x69e3708c048083 0xa9458d8de117f5 0xd6c6028329113a 0x1d6c4ce835d05ba)) (q (w 0x18742af887f0b92 0x168c33288b90a8a 0x198448e86591246 0x1042a3891f131e) (w 0x140415d875c8413 0x2bb432283590a0a 0x140437b45238b46 0x10a46d445858a0a))))) (q (q (q (q (w 0x2a7c26e85c711f6 0x168c37086e71552 0xaec6ef85fc8d77 0x296429b86450a02) (w 0x171c3ac87531456 0x1db45548da88daf 0x10dc217852311f6 0x234c1ac86d70852)) (q (w 0x1aec2d1882d122a 0x9c442f82790f1e 0x86457a452384ce 0x329458d8db717f6) (w 0x148c1948331113a 0x217c30e855f10fe 0x247c104826704e2 0x151446a80410a8e))) (q (q (w 0x22e433189130c46 0x247432c89230cca 0x2b2a020c98f0cc2 0xfac2cf42098be2) (w 0x94c01f82568a8f 0x2bd410f8b2e807f 0xa9458d8bfb19ae 0x31fa35dca9d0e5a)) (q (w 0x10448c46d78a0a 0x95400e81d48083 0xa7419141d584a6 0xec429c429d8252) (w 0x35322e3c4370b8e 0x3241888a2703fe 0x1bb62f585e90522 0x180c16d81d7105d)))) (q (q (q (w 0xc4414885eb0c6e 0x1bb2399c1ff0422 0x324c32288fb0be2 0x166403483c90b42) (w 0x174401382610b3e 0x296448c8a990e66 0x1b84371899514e6 0x37746ec889d06b6)) (q (w 0x196449185c111aa 0xf4a376c6631226 0x13dc2828501085e 0x2bcc59e804507a7) (w 0x2a7c592858d15da 0x1b8c3738aa914b2 0x168c1988c05034e 0x20de10c8d608e6b))) (q (q (w 0xb6c0eb8af5105e 0xa7c58d82a51b6e 0x246439a889d1532 0x244c49186ed1236) (w 0x245446986630cb2 0x1bb645c898f0082 0xf4a39acd9510fd 0xf4e5768af30b8e)) (q (w 0x296454f8a2b008a 0x1b9c3748b250b1a 0x69c6028aa90dc6 0x10448a88d30662) (w 0x248c2d186631226 0x28ac1e941a78cb2 0x1b9c3748a59153e 0xf4e2d1835b0dc6)))))) (q (q (q (q (q (w 0x172410185f91615 0x16341f98645141a 0x1b9c5548a59153e 0x282c5b286e10dc6) (w 0x1cd22fcc5a30662 0x375c47d46ed8dda 0x2f2c40080790242 0x282e19881791572)) (q (w 0x11e42ec80bb0e1d 0x13dc59a84d50c8e 0x10bc47d83e51222 0x28f41e48915086e) (w 0x28363718a590dc2 0x1bba55fc5651231 0x135401e80bb08ee 0xf9429a8911166a))) (q (q (w 0x10bc50688fb0c82 0x7455f85cd086e 0x2a7c515825304aa 0x1b9c37489a7147a) (w 0x20b448a88d30dc2 0xf242cc81ff0b56 0x2a6200ec5a10b2e 0x94c0ea81cb17f6)) (q (w 0x2f2205dc2cd134e 0x1c9429a84b7096a 0xba433986ad0176 0xce43208ddb0f66) (w 0x741ae835b05ba 0x165c0ff8a0b113a 0x16842d6859919aa 0x217c416891511a6)))) (q (q (q (w 0x1d7200ec6631226 0xce432184790bb2 0xf2450684f709aa 0x1a4678859f1222) (w 0x94c12b88fb03fe 0x2afc2148435085e 0x28ac2e485cb0b8e 0x269c51e8a59153e)) (q (w 0x1b8437186e70dd2 0x2cd448841d591a6 0x33bc1e481090262 0x198c489863f0b3e) (w 0x19cc35680ba8b5b 0x16b40ff825303ca 0x20b448a89a7147a 0x11fc29a40bb85ba))) (q (q (w 0x6d436b86f10c86 0x17242e581ed086a 0x1c943a8876d0b8e 0xcec44e87db0176) (w 0xd6c6028339067a 0x244c00e81d506ba 0x245446986230cc6 0x22e44c7885f105a)) (q (w 0x4c45e1401d8dda 0x246c00e87348177 0xca46ab8d82803b 0x163402281ff07a6) (w 0x10448a88d3164a 0x244c0d3889d0b46 0x7fc6ab40458cc6 0x1cfc1298a9903ab))))) (q (q (q (q (w 0xca419c833b157e 0xd6c2e485c703da 0x293c515875106ba 0x1d243a38aa9133a) (w 0x244c0d3889d008a 0x20b448a86230cc6 0x2cbc66b40458b46 0x22740ff872d054a)) (q (w 0x18fc0208ce90b1a 0x75444e41a78b46 0x19142fc82530652 0x1724312862d157e) (w 0x2aa452787510eda 0x183448f81a70e92 0x245446980451242 0x217c45c8041105a))) (q (q (w 0x1cd400e85a30dda 0x248c32c898e803b 0x1f6a00ec01d008b 0x13dc28389110176) (w 0x2243c740bb89e2 0x69e214843b084a 0x18f40eac2111ad9 0x23ec1f289e50b36)) (q (w 0x129c27885010d6e 0x15cc2b185a10b56 0x14e429b89110ade 0x234c15c8af90b96) (w 0x1b9c54f8919122a 0x244c60286e91456 0x16b648d898f0cc6 0x283447d8cf30f1d)))) (q (q (q (w 0x10a421a842f0876 0xcc460285ad0bb3 0x246c4c786631226 0x2ec35b88fa8b5b) (w 0x158c2d584f70a02 0x17342e585370ae6 0x17e648d891511a6 0x1ba454f8a2b0bb2)) (q (w 0x355c194835b0dce 0x244c2d6889d0436 0x153448c898f0cc6 0x16b642f891b14e6) (w 0x165419281090ac1 0xf942cd45618792 0x94c35b81ff11f6 0x158c2d085ab0a02))) (q (q (w 0x14dc48885650ae6 0x234c15c8af90b96 0x246c53989a7122a 0x1ba451586e7153e) (w 0x59c40045d9980a 0x1e3c2118069010e 0x10bc21d8a0d11f6 0x30142ec8429086a)) (q (w 0x21fc2d6899f0662 0x263c33189131232 0x17e2043c91b1b2a 0x1b9c3748a9f1456) (w 0x35644d281ae8bb3 0xd7419482dd14c2 0x166a2fcc2a506b6 0x1582320c42315ba))))))) (q (q (q (q (q (q (w 0x16843208a0d0652 0x23ec05d8535057e 0x10a421a8437085e 0x1ba42ec8a591456) (w 0x21c44e85f90dc6 0x263c4fe86631226 0x16b42a685d71232 0x29cc4d3891511a6)) (q (w 0x246c6ca887f147a 0x11600e88b9008a 0xd5a043c46b15bd 0x1d4c4ce8a59170e) (w 0xd7c32240bb8eb6 0x2ec2e486250c5a 0x1142c187608177 0x17e42a64045803a))) (q (q (w 0x248c43f8c05113a 0x22e46ca898f0cb2 0x7602286e1003a 0x16c2022caaf0c89) (w 0x874130435787f6 0x1f6a2b0cad506bf 0x13dc283891103ea 0x170c29b41f589e2)) (q (w 0x7d432445ad8c92 0x9c2cc8a270b42 0x1b8c4ca8a590e66 0x248c33189130dc2) (w 0x30c2f740278cb2 0x33dc0ee8a27054e 0x1584013835905ba 0x1964491833111aa)))) (q (q (q (w 0x34040ea8cf6804f 0x17c4e041d584be 0x289c09783eb00fa 0x141c0fa89110fb6) (w 0x28ac2d645b189ee 0x16b637186e914b2 0x17c45078dbf035d 0x176632486470b42)) (q (w 0x17140d383910ad9 0x28ac5c0853711f6 0x17643b687730e6e 0x7540e581dd0b62) (w 0x187454c887f004e 0x10446a83311232 0x9e43c782670b82 0x244c32c89231236))) (q (q (w 0x74138885f0cc6 0x4245c240279172 0x10bc0fa8a8d0a6e 0x23ec40081af0a9a) (w 0x1a4044808500fa 0x97c130887f03ba 0x22746ee821b1b2a 0x19644898923004e)) (q (w 0x99c2e088d50cc6 0x9e43c7827110be 0x263c48d88b9003a 0x69e03e8a94804f) (w 0xf240ff8bc109d5 0x7d4592858d1222 0x16b455484f109ee 0x168c19883590dc2))))) (q (q (q (q (w 0x198c32c89131246 0x235448c898f1532 0x9c442f82670082 0x10601388b9003a) (w 0x29420eacd0119ed 0x289457645ad80fa 0x20bc2d68a2703ea 0x7540ee81d716c2)) (q (w 0x244c49185230b8a 0x1854331865910fe 0x263c4fe861d1532 0x10416e83551232) (w 0x9c442f826711aa 0x22e400e82790f1e 0x9c2c18761004e 0x36dc57a81d48083))) (q (q (w 0x187454c887f1636 0x69c46a86591232 0x10444e8761131e 0x217c3c780270b06) (w 0x74133827104f2 0x13dc29b401d9172 0x1060478260804f 0x19944c741f5843a)) (q (w 0x348200ec01d06ab 0x10a4014452387d6 0x940ee82628b63 0x17661f280288b8b) (w 0x306c3b9862f17a5 0x189c5f045f98c8e 0x108a2fcc5f90c52 0x189e03f862587ce)))) (q (q (q (w 0x7448e8661131d 0x190608e866e803b 0x26aa356c0550281 0x10a457f46ed8ed2) (w 0x17bc41e846c8e67 0x1e3e13382608ed3 0x1ece52c8a771741 0x58a013c43b004d)) (q (w 0xc4c36c882d8cfe 0x2faa42fc337021e 0x1c3a43fc12109ee 0x1c6c596447b88f6) (w 0x244e4cf81648e37 0x58c4cf86e11b79 0x248627c8b16922b 0x172a4e0c10f0625))) (q (q (w 0xb3c18949e58876 0x4643204a0b86b2 0x283627b86468c83 0x289603a80710ce9) (w 0x952064c0c90555 0x4843d94a5193d6 0x13dc2fc4aaf89ee 0x2b5402a8c4a957f)) (q (w 0x29245574acb8b3e 0x9142cd4aaf8242 0xf4c2c742398472 0x2aa410285a319ce) (w 0xcc4138835b0dc2 0x16bc102831087a7 0x11fc3ae81b3056a 0x2964324864707ee)))))) (q (q (q (q (q (w 0x1b8437183ad132a 0xcc41ad82b91776 0x2e461a41b389ee 0x105205cc3150622) (w 0x1bdc1eb8395085a 0x267c4d542b58e06 0xd6c2d7c6e108ff 0x289e06b8a2695bb)) (q (w 0xb0e16182c705b5 0x1eca56fc0791401 0xacc52a4b0b89fe 0x2cb61538bda94ab) (w 0x17225b2c1d71a05 0x1bc12a4b858abe 0x8645f64b8784de 0x2f0e30889329743))) (q (q (w 0xc8c193823b06a1 0x59c4f582589793 0x2f4e30a896293d7 0x2ec25edc06b1435) (w 0x59a5d8cb150932 0x126c53f4be18d46 0x2dd253fc3c70a72 0x1b7419f4b758c3e)) (q (w 0x1b7621d8972867f 0x2b925f6c61712c1 0x1ac50f4bf9811e 0x16ee2dd859a9837) (w 0x49a61ac33d0fb1 0x86c0404c7f996a 0x335604a82648103 0x1e6260dc26f1835)))) (q (q (q (w 0x1e3665b878d085e 0x2c5265bc61712dd 0x1d42404ce78222 0x5740ab832299d3) (w 0x33ce2498d5e99df 0x23f267bc61f1119 0x14d429c84f70862 0x348630f87a69a07)) (q (w 0x8346a6c27b04c1 0x343e68787f49ac3 0x2fd61718bf50f4d 0xb8e17182e50f55) (w 0x98a172c2e90369 0x35ca6c1c27f03ae 0x50a6b9c1c90022 0x28ea6cac0150022))) (q (q (w 0x19f42e44da984e2 0xa1c144878a9ba3 0xa2627c8ce6850f 0xc82673ca9312a5) (w 0x254c35c43c5878a 0x9bc0378ab88d73 0x3766589869e9baf 0x1be25c1c2711705)) (q (w 0xfac2cd4ddb8c2a 0x377e0d482da9bbb 0x37865c1852b1701 0x2176217885d1701) (w 0x37963cf84f70f21 0x20526f3c27110b9 0x13c40af4ceb99d6 0x1fa419e89729bd3))))) (q (q (q (q (w 0x37b651689e29bd7 0x18743ca4def9702 0x18744614df18f06 0x25e430988929be7) (w 0x13e438d8ba89beb 0x1b8408489128e37 0x2ec60908bb09227 0x33b60e78ced0731)) (q (w 0x1e526fbc61b12c9 0x186c4954df98c36 0x37f630d893a9bf7 0x2aba6ffc2b30625) (w 0x229a700c6d50662 0x94418a4e038c3a 0x94637486d906b6 0x1b663e7861d0fc9))) (q (q (w 0x190c32383f70e99 0x1d362148bea87ef 0x50e00380090285 0x37ae1ac89e31bd5) (w 0x377a702c3290499 0x13dc5d84ddf835a 0x381e562896a9763 0x282a6e1c2d11b85)) (q (w 0x1a6c4cf86d50dc2 0x382606b86f29417 0x1bd2705c4f712c9 0x2422706c013002e) (w 0x2e02707c9070b46 0x543804e11945a 0x2462709c0110016 0x1bea54cca9917da)))) (q (q (q (w 0x2fb6008800b002a 0x38564b684f71259 0xde400983751711 0x38662be838e9c2f) (w 0x2e424e9c20513a5 0x5922c8c2050b22 0x1e46bf4e1b821e 0x35fe44f88fd1006)) (q (w 0x387627c8a371751 0x1da26b3cd67101d 0x2d744994e1f8f16 0x22bc4b589790fda) (w 0x38865d48d7e96bb 0x388e455820512cd 0x389644d80790fed 0x1f4270ec42f1c39))) (q (q (w 0x156c1104e219c42 0x21d430988ae8443 0xdd41f581b69c4f 0x365e6cb87a69c53) (w 0x387e00a8d3f1c3d 0x54008800b1065 0x24cc14487ec802b 0x2fb64a78bec9c57)) (q (w 0x38b63d884b91219 0x241270ec0791c39 0x242a717c90d0c1e 0x23ea718c9050c2a) (w 0x20ba47dc90d0c22 0x52417cd310c22 0x12e445740159252 0x1e7425c87789c67)))))))))) (q (q (q (w 0x14d429b8e2d0862 0x38d630a88c28ef3 0x2f0c4884e379192 0x232c30888b89787) (w 0x1f1c25c89789c73 0x1fdc7128e209c77 0x38ce71987a89c43 0x243a71ec5070fd9)) (q (w 0x59a71fc7d90a0e 0x13dc68b4e4180d6 0x244268bc5390a6a 0x141c3f449119bf6) (w 0x13dc71d4dfb92e6 0x12bc4914e438ef2 0x38f44bc4e458f8e 0x345e7218d169c7b))) (q (q (w 0x390e60e87611539 0x3fa723ca091265 0x10bc4d94e49806a 0x14c429a85371c5a) (w 0x37de6fb89229c5b 0x186c725c4af0f79 0x393e707890e9c9b 0x19224f7c9ef1239)) (q (w 0x1d82728c90f1c1e 0x125c1aa4e539696 0x31b43c685e29cab 0x24bc1398a909caf) (w 0x18fc27b8de51c2a 0x39663c58a6e9523 0x72dc3431839 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,981883686357368922),(12,657604719695413264),(14,1753174),(15,827042477460455760500823244872),(16,1139545412208287850),(19,12987070839973862924305),(20,114363102478471),(24,12215115830),(25,4464548965583463874585),(28,1049431082355728518),(31,747805852612901954708832616486),(32,932341891634380939),(34,4612208495362153349176),(51,1445681871819456550),(61,123615100291544634567647238),(64,8670811983992216232071),(67,1094495670428459155),(78,927837191354318991),(79,8707921672962785788108),(91,7159938205905548295122350609023005),(92,52174511276858908223245567086349860904),(93,37783396483989135304392752),(100,950361788171845811),(102,85837127803408787347546131),(104,1058448728716075162),(106,37783101309046965024546833),(125,9150404803109803728950),(131,864792845495992488),(134,123615100178952994481725446),(137,14020966716625669070901),(138,9335174031210079281335),(147,1425454),(161,981871590655615111),(162,981886983952629915),(163,8412728724089973891266),(182,136901412487222),(188,4611978784841981575194),(210,282280554095039643588122443794),(211,842269899086766219),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(217,1393959929388056814236432653625227009948254255),(218,14905419600110310195234),(219,873791246241448070),(220,873793445264703622),(221,873797843311214726),(228,107214464712872),(232,2089335797133173826439968242941962),(233,10846928735012546469894),(234,58639691477384140665700497),(236,792729753027199111),(239,76171477324280667164786862),(240,819751350858530950),(243,1621361843598065703),(250,1058459723698135179),(259,163425616307353245215308726278),(260,133605830336563),(261,10994736881380184383498),(272,8671001163215454716076),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(279,25942769225122153660684405521167855167062856146970),(284,129206173704365),(296,129357461045743320324849679),(323,8892357563211104788625),(324,436899197539835933),(325,1080969475564880016),(326,1058466323049431179),(329,11585073225236054728730),(330,11289920813158069854226),(331,11289920815357093109778),(334,846779546430840979),(335,1121529913046163637),(341,837769598330101906),(342,1089971177462849682),(343,1089973376486105234),(346,4549806655356813774617112663118893514687528970),(348,37782510941179012280967216),(351,517249969341432039186687935647780430217282),(352,102816753819818),(353,103916131229862),(356,1135043461982617785),(369,1116998270905163831),(370,1000285777286411091199117246489),(373,4237577169922119083631047376055497164277121058),(375,1292566082363932698),(376,2434136757675242939008448914014232),(381,623995229164649726271867469996),(395,8966176086144348250251),(415,2515266397298923014271456770277404),(426,1753281),(427,2515288693821595332952751874785324),(431,1058442681200525451),(436,80273610948675),(447,14499591248083033849922),(459,1058448728715903115),(460,12322888959833724805134),(461,16617114724944771795730637837180223498),(462,9335079443521531822237),(466,113263121064070),(467,7896143326083192258754),(474,1843382),(479,1094495120404390089),(481,2892063),(482,8633923006042299809964),(483,23689682958),(489,2535581007247792759327058047754287),(490,12175328513094859710474),(491,12175328519691929477130),(502,981897982156300426),(503,8634062630277010899082),(504,1053962173263995018),(505,1630361895557636173),(507,517249969260297448407461202620828797698114),(508,932341891634380945),(512,129207784546474),(517,1135039063398908045),(518,1058459725644046478),(542,878304192523108507),(543,8892357580805304344770),(545,113812541137055),(546,1085485721589465289),(557,12470512451469814947858),(566,981902380739747986),(567,599229175598864247485581377675),(568,1089990970819895442),(569,1089990970954113170),(573,282280555275770889639756472338),(575,227055258525727),(576,122407096840658888262115334),(579,981904030141407378),(601,1117015863091470423),(605,8412728726839155589314),(607,8412692696941886718105),(608,68917073748282960992985282),(611,3481903),(613,9187505488733100589209),(614,1026942225639678146),(622,111225787599529900205940815),(630,8670960626972128403595),(644,8412728729038447247554),(645,1058469622188753101),(648,9335079443522806939842),(650,76472970792326687528386754),(653,8412728729037172129949),(654,68917073748281861346967709),(656,1878069771875745884),(657,129207314636939),(660,1135030266232520860),(661,3023201),(662,1135028616763613340),(669,309519165923789313520106602544),(675,1058470171944239243),(676,8855202846491604951089),(677,626471110756047173243622719682),(678,1982691),(679,125903880405126),(688,1058470169058599051),(699,29319808829428677921341469),(700,37782916774043986845720624),(701,13282196222757367775272),(703,136355549880520),(704,131957033337000),(706,123315045737123898500644930),(712,264948790484262715057731133471),(718,1090000867967975594),(726,792729753295659147),(727,176477723648031),(728,113813010571345),(732,2842945),(733,1058458625931321514),(734,1135039063399416012),(735,1135039063399170220),(738,100617126535303),(739,13578388967448719925321),(744,1135036313881682090),(746,8597124086889448800398),(748,1058466322915647623),(753,436897547735523342),(761,1441187618846318617),(764,4612231007314788229180),(765,122105197422654854925770786),(766,13724918087124272185396),(770,1139544311555875029),(772,1135041812513849524),(773,1135043461982617780),(784,15053083658781287170102),(786,986402681496125579),(787,986402681496150155),(792,124523824041332732282282032),(793,1058466873409683663),(800,117570471193471488694116358),(808,9335147005213799014539),(810,9039899997201130422428),(823,14351864145614343323654),(824,963884133267914886),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,2031798),(830,3023169),(831,3514655),(832,3547451),(833,37782916774058281973399612),(834,3318025),(835,3350797),(836,3481873),(837,3514641),(838,1139531116141191322),(839,3449113),(840,3547417),(842,3416349),(843,175934544551984),(844,594278926414552331282430550159),(848,67707852753721205614714937),(849,3547423),(850,2150183021712667094620374800023562),(851,614054529363309102598229131288),(852,14794739135668052885538),(853,3187015),(854,6862958997828122402962),(855,102816485294234),(856,3186987),(858,14647165200672710262850),(859,454634856505781752285016908601761049657410),(860,1089970077414260850),(861,76171477315286115179520183),(862,16644915306),(864,1445681871819423758),(866,34155991687194967395319822),(867,7896143326083057836171),(870,36272091640008663909163026),(871,3383607),(872,932341891634380959),(873,3514715),(874,3416379),(875,122408351372412926619615298),(876,12215091228),(877,3121467),(878,9298239945236414078993),(879,80273610948709),(885,4169432579004432842800),(886,3357577669831729340442),(887,2028448957264014187361744988487686),(888,14942313105852063088706),(889,711649014735487006),(890,80273610948710),(891,15052993570294320398402),(892,1089951383434608754),(893,1080944184179867760),(894,262473514573395310948597170186),(896,702641815480746012),(898,34156139369251542462447686),(900,3481935),(901,3514703),(903,282280555275775397087943393298),(905,3383639),(906,3449175),(908,101167352135719),(909,32342344752912628957028366),(911,986403780672577675),(913,1116972981198831736),(916,3579078226249758515226),(918,1099011914909311159),(919,1418702609883824188),(921,932356185285451857),(922,14362787926),(923,3383655),(924,8855364996965891448886),(927,2434149150677748454006948261855266),(928,34156139382775536758947882),(929,3416427),(930,9298276039463569621170),(933,13614057440757258764296),(934,941305654608650266),(935,1053922586415644778),(938,202866405638224),(939,1013430327111753930),(942,297140974714950986839901093940),(944,1917155),(945,136355885326525),(946,136355548889191),(947,2842959),(948,8966135553199758000274),(949,102266997989522),(951,8597155634079757615298),(952,977334450822307866),(955,193528878342224),(956,106394622638973023098249308),(959,37783211994004011390222362),(960,133605831155925),(965,1026919683100868776),(966,1080977169931051089),(967,96218677100593),(978,684627416971264024),(983,70729281732942006387622062),(985,1032515441575152628765896966170),(989,810742502202212376),(991,8634085116382599127127),(997,8633918497494601515146),(998,74961665934849711505924253),(1016,109411771653769707727052827),(1017,1080992017566744744),(1028,810742502202261534),(1035,1058460275534053515),(1036,1288072926217846801),(1038,819735405792378934),(1040,837749804301860922),(1042,864771402066083904),(1043,4169450593402942357552),(1044,37783101313550564651917360),(1045,927821796849270862),(1046,28789956634),(1047,1117010367413059752),(1049,981864992377716826),(1050,1008886590141939808),(1051,842270998598623371),(1052,133605831188693),(1054,133605831123122),(1056,2951834876848101343246),(1058,2914918868503522131982),(1060,70730204196260227071967433),(1062,1292583126337929242),(1064,1135006073687965820),(1066,1026942225639629000),(1067,1094495119531794579),(1069,8744783628215627874498),(1070,4169432588352093806640),(1071,562982392370028573),(1073,13577348635934461657136),(1074,1121529913046376658),(1075,73449401725068866288173190),(1076,8670933599326849048770),(1077,1121529913046393045),(1078,194068164837424),(1081,1562782060006162458),(1087,4612122917624391098399),(1132,3121499),(1135,123617277192009961460531234),(1136,4612172457219889520669),(1149,136353804828750),(1160,14631485530),(1161,176482018385934),(1162,2398346975798534291481),(1168,12765583798204147130397),(1197,136353804664890),(1213,1094495120471548102),(1214,8264925050529462878257),(1215,864786795631353905),(1216,12322934001327489499206),(1217,16107118704),(1218,16644964464),(1219,12953305118),(1220,1441220604597854264),(1221,436897547735523354),(1222,113813011112078),(1223,2031830),(1224,15033376864),(1225,932357836364963985),(1226,3383611),(1227,792729753027223687),(1228,11142049619144025038865),(1229,1094495670428688586),(1230,3547457),(1231,3383583),(1232,2629919),(1233,21542199322),(1234,103366643826835),(1235,3383599),(1236,1117015863091576921),(1237,157236270161951),(1238,11806425149669825175577),(1239,157784281153584),(1240,292766964349394970),(1241,9150666047626010296409),(1242,10552654622728702378104),(1243,10201538584),(1244,8264979067335235330075),(1245,6420237140058287759494),(1246,16644833376),(1247,118211460325511),(1248,11584825526706189361181),(1249,157784281120816),(1250,9150593986187708997784),(1251,1080943082252017745),(1252,8855148803293056737310),(1253,981886980193509403),(1254,1058449279075868826),(1255,2028448957264014187371642338213922),(1256,2072758),(1257,94904624852840169098043423),(1258,1026940026280878283),(1259,68916778559838786648817806),(1260,1508768004556062768),(1261,8412670175645416308881),(1262,68916594069877852527411339),(1263,1058448728514674830),(1264,11142297321521979711530),(1265,1441214007528063023),(1266,13577312604388260708369),(1267,309519165923712734181814820878),(1268,8855419025868775497821),(1269,211692274780987406),(1270,16644522042),(1271,136355549724784),(1272,12482961466),(1273,1585329197751664657),(1274,136352327458880),(1275,12885893184),(1276,16644571200),(1277,16980115520),(1278,1753209),(1279,1085463729074946190),(1280,1288079525166702606),(1281,932356186829086859),(1282,11142315338119512449038),(1283,8965991420966902775942),(1284,14630723674),(1285,10588723865274370416666),(1286,14020088509750865256508),(1287,1062978716488294539),(1288,166578092195854),(1289,837771247731761298),(1290,2398346977998698528794),(1291,7490080713748104462364),(1292,131957033336999),(1293,216198623187427342),(1294,21542199310),(1295,292766964349394958),(1296,27716214798),(1297,3121505),(1298,122406174417886809864421391),(1299,7896030706401398538326),(1300,14020088505352482938909),(1301,3514721),(1302,2892097),(1303,176478126571600),(1304,29319845686888028321480733),(1305,24181431311148993462222862),(1306,24181431293134594952708110),(1307,157786428899408),(1308,3121473),(1309,3579082729848245289008),(1310,3383643),(1311,2892123),(1312,8966104026902922125513),(1313,2580767),(1314,1134987379708313724),(1315,14765744323),(1316,1414228693312036890),(1317,138555109851260),(1318,101716503879814),(1319,3547439),(1320,1292559484488859662),(1321,138552827887740),(1322,282280555164973319511150526504),(1323,2892119),(1324,3416445),(1325,14315123807345938333762),(1326,136353804435486),(1327,16309330098),(1328,103366643826827),(1329,1589797059895312398),(1330,1058448728581857446),(1331,1062978718233223343),(1332,136352328237120),(1333,123157516910679),(1334,1715924790516842576),(1335,1139547611231699122),(1336,2398346971951317434382),(1337,3383631),(1338,61357154746502835734175814),(1339,3416411),(1340,968388282987126926),(1341,2744607),(1342,279805582076014257052965920785),(1343,3579060207453001211918),(1344,62871780463815627174445190),(1345,117661167575174),(1346,990912328639307915),(1347,124806851977354),(1348,1134992872366907451),(1349,837755299443515453),(1350,1094477525197996179),(1351,292764765326139406),(1352,4868357726706556854009797448237103),(1353,16309330130),(1354,842269899086741643),(1355,932347939015483531),(1356,1982678),(1357,837756402579324955),(1358,76171477315281164759933111),(1359,3481969),(1360,1135030266030686301),(1361,129206173802669),(1362,1135039063399211180),(1363,1080987070167130256),(1364,3383659),(1365,309519165923789295375412863002),(1366,1441187618644942865),(1367,8458542304514273450104985848602655),(1368,102816753819802),(1369,1094477526070542490),(1370,2028404384168011861222355525255174),(1371,11142315338119445266446),(1372,2398346971951317467150),(1373,37783101309053563100954672),(1374,114363101986951),(1375,4612231007314721120316),(1376,8633913992245169733770),(1377,9298167940976341516444),(1378,9150422825756194070571),(1379,990912328639144095),(1380,1026942225236975816),(1381,581900735574761486513669161099),(1382,1715904447336824858),(1383,129207784136843),(1384,1711498158918238268),(1385,1058466322848465038),(1386,129207784038539),(1387,1139543212648317098),(1388,1058448728581857422),(1389,1661890389269217327),(1390,3357600188380226125855),(1391,10551947481162623344671),(1392,3481963),(1393,103915594293390),(1394,96218677321870),(1395,14698438810),(1396,1080959577744744497),(1397,1080943079768596527),(1398,14020088508102268911676),(1399,123708951281806),(1400,1094495120404332698),(1401,13577366650333239574576),(1402,14161338506),(1403,120960977551507),(1404,37783101295536166142435376),(1405,7084252354570109820987),(1406,2434178864865468816020628893401122),(1407,936862535503962271),(1408,4169432588351825379376),(1409,1116998273120706712),(1410,7084387452663326171179),(1411,70730204160228680669446282),(1412,1085491219147604166),(1413,1032515441575152628214060523546),(1414,1094498968963555482),(1415,6715263390866586460175),(1416,1121529911972389045),(1417,1914091971287842864),(1418,436899747295649818),(1419,12765561280206010277917),(1420,120410617782426),(1421,1094498968359362743),(1422,190771374809119),(1423,8634067138824709456076),(1424,1441220604597829661),(1425,986391685037965471),(1426,13356005721448725102666),(1427,109412682498185),(1428,71032730812578761746538634),(1429,414381198463688735),(1430,1094498968963309715),(1431,134702725243050),(1432,157234122448925),(1433,123153624793184),(1434,12765709902292852490266),(1435,114363102093451),(1436,3579082731499056414794),(1437,1099011912359174291),(1438,13577312604388663763017),(1439,1589814654229102662),(1440,3579064711052628934726),(1441,8965959894120512471208),(1442,13577312604388730871887),(1443,9187577554574214062264),(1444,61057026490673648194666635),(1445,8966176068551893532811),(1446,932325396946477102),(1447,4612122915974116999197),(1448,1585333595798208537),(1449,601707171482019217629267410998),(1450,103366643761299),(1451,131957033337009),(1452,228704928890968),(1453,209463475404888),(1454,6369300612288459218998474782474287),(1455,130306826453197),(1456,1121529913046130869),(1457,76171477315273469722001586),(1458,73146875104243433854066857),(1459,932356186828955787),(1460,193528073035868),(1461,129758143275051),(1462,73450914385104509913620614),(1463,190771777732688),(1464,23689682970),(1465,1053937981860438159),(1466,1491031),(1467,68008497531913405362946182),(1468,118761685926023),(1469,118211393175687),(1470,37783101309060161311834191),(1471,7969961829224957935810),(1472,1585329197751697487),(1473,111225344855148633803726895),(1474,13577312604388663779376),(1475,11142189240628413808657),(1476,8670987639222433071242),(1477,828762948696916136),(1478,6715317473095985897526),(1479,29319845736436971480768543),(1480,12765561280205473407007),(1481,4612172460518827057181),(1482,614085967264501865862003212471),(1483,9298276039463033012434),(1484,7674777879852000264246),(1485,113808983597131),(1486,1121529911972372658),(1487,3579082725451138416654),(1488,846779546028187787),(1489,134156726722611),(1490,4169319985712931749905),(1491,227058747957274),(1492,1288079523287638030),(1493,968388282986668167),(1494,238056951521336),(1495,309519165923766794971811274812),(1496,4612122917624860860447),(1497,8892389100502855794830),(1498,7896143326083259367563),(1499,157784281153592),(1500,292766964886265882),(1501,37782510941183410327478320),(1502,9298240006267967611082),(1503,76171182131347190535807180),(1504,7158129430352400441490),(1505,136354073329754),(1506,8412701700842472407194),(1507,1711489362825216060),(1508,76169411027718040785748122),(1509,100615985381462),(1510,12765709898993713274909),(1511,12765628834750780817487),(1512,8929206035155875692742),(1513,16643981427),(1514,1139544311555612853),(1515,1504253408134668358),(1516,1585329197751664719),(1517,216198623187427345),(1518,4612208489316651565116),(1519,176478126571608),(1520,29058392078),(1521,8966104026352293486731),(1522,7969961822627082592394),(1523,1135043461982617789),(1524,1585335794821431325),(1525,436899746758778906),(1526,1080962878159519856),(1527,1974454),(1528,777500098112323837167787278395),(1529,12214730806),(1530,1116992773347090489),(1531,1135039063264878779),(1532,932341341543014539),(1533,1094477526137757862),(1534,846779546028163211),(1535,8412710713539151020189),(1536,9187505488733838868674),(1537,12987070831177098764368),(1538,1441220604597854256),(1539,8265109724507162263708),(1540,9298023808193931870364),(1541,827009236169938983353821290570),(1542,1135041812513849533),(1543,1585320400987488281),(1544,1982646),(1545,1558361475654434842),(1546,9298023808193931911324),(1547,1562811199614845007),(1548,7489814993673575350352),(1549,292766964282286097),(1550,8966176069101918019757),(1551,8265109706362737213536),(1552,37782510945688660229046298),(1553,2974049),(1554,1094478076094898330),(1555,1103511116020621519),(1556,73450582312183786861117594),(1557,106664641511558),(1558,68916852301775236653883546),(1559,9187568539678377894089),(1560,936862535503929483),(1561,123616834470152191827386402),(1562,7600761188634916823101),(1563,8966135548799832473746),(1564,4746623653796788394650044915073158),(1565,1094498968963571890),(1566,1094498968963571893),(1567,3367548648892260790728930442054176270729756678),(1568,73450582456316567458594962),(1569,7158124910807975280774),(1570,67707557569739948162424879),(1571,1135039063399309484),(1572,968361341260742680),(1573,68916852324294334302339214),(1574,11031603344631304355874),(1575,1950085030084952102),(1576,936862535705018507),(1577,76171182131347188388020378),(1578,6973162020229423120398),(1579,11806479192865622056977),(1580,932325396946477086),(1581,117659959230603),(1582,7158165463547197513866),(1583,1008906378531954727),(1584,623992812456861762415530049690),(1585,9003105589342206247046),(1586,12885614656),(1587,14362869824),(1588,16107880560),(1589,711647911263723535),(1590,927828394320977935),(1591,105565330923584),(1592,12886392896),(1593,13825917006),(1594,15033876576),(1595,13577312602188029493265),(1596,16107618416),(1597,8264843975289668640829),(1598,1876150),(1599,842268248410013742),(1600,14362787943),(1601,1753270),(1602,7600896314770914394139),(1603,8855274911783164182555),(1604,119861130215514),(1605,10603651102),(1606,12215107614),(1607,138550679928935),(1608,16912924796),(1609,12322934001327489499150),(1610,13825138766),(1611,123159664451680),(1612,1121530461661241528),(1613,7600923336362504347663),(1614,837768498281513018),(1615,986391134678106271),(1616,8412526042313250930856),(1617,846779545692659851),(1618,7158183480145401471146),(1619,7158183480145401471149),(1620,864790096045736000),(1621,9298276039463032791218),(1622,833262149740863630),(1623,101716571013289),(1624,995415378779332754),(1625,6862977020473640075402),(1626,842269349196808334),(1627,133057014005847),(1628,1134992874514653275),(1629,4169432588352093814832),(1630,9150287705671201398812),(1631,9150566928848098377817),(1632,12322906976431257542726),(1633,12322906976431257542670),(1634,986391685037899935),(1635,1135026963334570077),(1636,8966104026349072146571),(1637,833262699832221838),(1638,1058470170803527855),(1639,8633787863964255625246),(1640,65289927304997658451706002),(1641,1058466873409249419),(1642,932341341542989959),(1643,9298276039463032750258),(1644,70729023428980979902275750),(1645,10604142622),(1646,7490215850328657715346),(1647,16241639454),(1648,12765628834750780792858),(1649,14362591262),(1650,990912328639144093),(1651,15369650290),(1652,1002758937318736161087940681743),(1653,9298140884736309698590),(1654,255041945181199821217651351566),(1655,121508585685149),(1656,1058466322915647630),(1657,9298262516566905512115),(1658,1013423729169260689),(1659,131953610063959),(1660,1117015867252736089),(1661,8080547694432385982598),(1662,9298212923638247186507),(1663,7896134288640320413774),(1664,96768768655499),(1665,106393515834313753963986961),(1666,10604191774),(1667,579421832738865784024302960774),(1668,7158183480145334190214),(1669,9298167934925336166493),(1670,129758144315435),(1671,7600878300365559554063),(1672,837756402579759239),(1673,18112759891526742782501747786997104674),(1674,71032804604059206437519502),(1675,871585959134056320822714048603),(1676,15385147569556775731260),(1677,37783101309056312685486140),(1678,7896138802688328556678),(1679,7158129430351393734795),(1680,100065759387672),(1681,58639691477383589835980938),(1682,7158160955549053730954),(1683,8265069165717538734161),(1684,7637740263321761865758),(1685,114363102257287),(1686,9298240006267967209642),(1687,4624869764775942602002249773301894),(1688,1116991675178483832),(1689,1058463574068936843),(1690,9298023757610624966720),(1691,981871590655615114),(1692,37783211917454912755327005),(1693,76171477315285562806427828),(1694,8965959894120512495790),(1695,124806650757288),(1696,8412557571359201657000),(1697,8412526040113757872262),(1698,1135041812513841332),(1699,1099011914909573335),(1700,1094495120471548039),(1701,990912328102273181),(1702,788225053955334286),(1703,1058466323049701515),(1704,1085463728873414798),(1705,68915671624569631903293594),(1706,6899906541816393212043),(1707,1094478076094898346),(1708,1094477526137757831),(1709,13023964328121953026096),(1710,18777373889419200718953653516160606242),(1711,9298262511619103187123),(1712,842269349196734606),(1713,1657454962584387632),(1714,9298240006267967250602),(1715,8855148803289835233310),(1716,16644292638),(1717,66195846802871445708161179),(1718,1121521114201645228),(1719,1094495120404078731),(1720,846779546028318867),(1721,1026919682631098536),(1722,76171477315255875388407976),(1723,927840490828922958),(1724,100065357152390),(1725,14630674522),(1726,981870484633411611),(1727,708167596529302829303235035183),(1728,12483190842),(1729,824254950418817166),(1730,8265123242997524987979),(1731,12322888955985366671374),(1732,15704416362),(1733,16242262122),(1734,3948017612972643278879),(1735,80273610948663),(1736,1982551),(1737,1982519),(1738,564566551012904980684949651611),(1739,12215058456),(1740,14630469687),(1741,1491059),(1742,1008905284121591904),(1743,136354475171936),(1744,711654509138894875),(1745,6862891406993494630427),(1746,27505239328232134907518990),(1747,98967590600806),(1748,34155733486843122430738479),(1749,27505239328232134907518993),(1750,10551947470166701629457),(1751,32342123247851515010080785),(1752,4169401060405050466335),(1753,12322780866295170981919),(1754,73450914497694500866375827),(1755,9298253512116429856951),(1756,129205167054983),(1757,1441214007528095791),(1758,1441187618913443865),(1759,134156727541907),(1760,8265069139324829949967),(1761,2914842299064660647967),(1762,157235464757279),(1763,292764765259030545),(1764,8855301942176215605295),(1765,138555110088899),(1766,1099011913835569335),(1767,27808651491857247890653210),(1768,1445717610041507888),(1769,1288055334031802385),(1770,936862535503716491),(1771,2914878330610391531537),(1772,1292595222710714416),(1773,1089951383434608743),(1774,1062978719373934731),(1775,7158165463545855164550),(1776,34156139337732942140547119),(1777,1094498968963342483),(1778,9298140877039728304144),(1779,34155991763780352464134191),(1780,6936682921528617173085),(1781,96723363809133160428929071),(1782,1589832795231289391),(1783,34155733486838174628380719),(1784,12214992912),(1785,12885426231),(1786,138555109589116),(1787,16913186940),(1788,9664389136),(1789,9298239962829606887517),(1790,15033172055),(1791,11584825526706659303450),(1792,1032515439619671655611617468447),(1793,12482723895),(1794,8707655931444491026493),(1795,9150639005139001606187),(1796,6752219983840722075678),(1797,1134963187700703323),(1798,13087326310),(1799,8855491110951476633678),(1800,1445717609303212111),(1801,8412526040113757782044),(1802,9298212975316300472413),(1803,129205704016046),(1804,75264229480686291741327529),(1805,1288061931101593614),(1806,34155733482334573792845853),(1807,73450656238788712510881960),(1808,708167596529302829303234773039),(1809,8855491099955487432747),(1810,7600896314764337471503),(1811,136351925583930),(1812,8670956114573656211590),(1813,74961444299150665274032159),(1814,106394622792125097779667036),(1815,16644685902),(1816,16242032718),(1817,9150422813660022513722),(1818,12885844032),(1819,16241918016),(1820,136353804714048),(1821,9298275989428407902297),(1822,9298275991627162722397),(1823,9298086840441269624910),(1824,157233317142545),(1825,623996742166612164927531966637),(1826,9298122867041077305433),(1827,16644784218),(1828,5679728347962234942316563449118726),(1829,684603224963620951),(1830,83569393999959),(1831,9298240005716868702286),(1832,940910601039015841510602686524),(1833,8966140039754874568843),(1834,1581143),(1835,594273484366512384324856569887),(1836,626472924476817994559859818664),(1837,8966176071850697089197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac27785e71779 0x58c1e18e2c9cbb 0x397e272810909e2 0xfac6154e5d9cba) (w 0x372c5c580f11cba 0x19a400e866508ca 0x397612780f91caa 0x2e5a72fce5f09dd)) (q (w 0x12445bf4e618f02 0x1d846a38b970712 0x199423284919b96 0xd9472a8e5d003a) (w 0x3a47148e5e9cbb 0x38a6232866501e2 0x119471486650921 0x3e472e866906aa))) (q (q (w 0x10ec13989e686ab 0x1d3459b449180d6 0x279e0848b8b1856 0x17b2164cc270591) (w 0x372c4f382c905aa 0x2dec578866509e2 0xb2623283e50c66 0x35245428c2b1875)) (q (w 0x1d845cb87811072 0xb243328dcb13cf 0x309c30542c988ca 0x2cdc552859a9c53) (w 0x38a46df81af1ade 0x18cc5788b7b177a 0x372c4f3846507ca 0xb240df81bd0cca)))) (q (q (q (w 0xd54334801d08ca 0x35fa164ce55049e 0x1cc43518e211356 0x327427b8b2a86ab) (w 0x38b24f3c01510a2 0xd562988aa106aa 0x32fa6bfc60f1291 0x395c7198e3b10fe)) (q (w 0xd561aa81890f1a 0x379449a8cbf1a05 0x2d723bcc7791a2e 0x267c36a872516a2) (w 0x2d462988aa10d36 0x3e4332866906a9 0x2a4436e43558592 0x1b7629c85351bca))) (q (q (w 0x1e443c289d30f2d 0x1a8c340816700d6 0x24d236ec6dd0e62 0x1e72548c8b10242) (w 0x12e44d9896b0922 0x14c436e8e331c76 0x2cc465e449181f2 0x183c71546dd9c66)) (q (w 0x58c54d86dd8dba 0x93c5c54b5196a2 0x27142f384a4997b 0x2a042138aa715aa) (w 0x1d944e349c587d2 0x1e723b2c53913e6 0x12e465f89b3004e 0x12e607c85311c76))))) (q (q (q (q (w 0x12e429a87651bc9 0x1a40b3899f0e4a 0x16ec22888170973 0x128c549878b042e) (w 0x12441f489c5073e 0x32f4148829b035a 0x3c407c8531049e 0xb241aa801d01d2)) (q (w 0x19946e586691caa 0xa141b1824c8b77 0x16402689e70b7a 0x10941e483e907fa) (w 0x93603f8669084e 0x85c340860f16b9 0x2fac02d87311536 0x2c4214841d0a6e))) (q (q (w 0x6240308aa1028a 0x2c9c549878b050a 0x6b403f824d0946 0x372c2dd8b8b0536) (w 0x93c07880e90cca 0xd5400e80f90a62 0x2d42030ce550592 0xd94030414581f2)) (q (w 0x1e44090878480c3 0x85e0b3816300d6 0x109c55384a316c5 0x14c425c83e9102e) (w 0x3c40db8669037e 0x93607486651b96 0xdc2bf836703f9 0x93416c89c5073e)))) (q (q (q (w 0xb2407c8531049e 0x6dc33482f906aa 0x19946e5806101e2 0x93672a801d01d2) (w 0x1cc454d86a30db9 0x14c4550853717d6 0x1fc40b84290312 0x3c407481b7049a)) (q (w 0x1841aa82c901f2 0x19946e58e55003a 0xa160df8744849b 0xb2424881890289) (w 0x93414282910cd2 0xbea030c0610cca 0xd8c530414585e6 0x199435d80e9035e))) (q (q (w 0x396c0a28d59003a 0x3c40d7424d854a 0x199469d428581d2 0x184152824d0f5e) (w 0x2582030ce55049e 0x1e72126c60d0c1e 0x14e43b289c70c1e 0x139a164c99f0e4a)) (q (w 0x10c43cd42f3825e 0x8144b642f99216 0x334c49942fb9162 0x25e427884f71c7a) (w 0x9345e9897486ab 0x186332806106c7 0x107603c842f0bc5 0x25bc248c61512bd)))))) (q (q (q (q (q (w 0x139e30a89648973 0x87c2cf457f92ee 0x1f94144892a8b77 0x24cc70e87ec8b7b) (w 0x275a2f1c90d12e2 0x197c030460d86ea 0x17342b1841880c3 0x18603089868d77)) (q (w 0x109a36ec29110bd 0x361c12b460d8c1a 0x1d6c3a88a4f14e6 0x1844db87c48e8b) (w 0x1d96071898e80c3 0x72030c66500c2 0x217c3f147af81c6 0xa443c58c9d10a2))) (q (q (w 0x26ce21d8af2930f 0x26de59889ab0fb9 0x9524e2c1ab0b3d 0x1f8c70949d79422) (w 0x1e744f2897093cf 0x257430d891a93cb 0xdd41f38dde9423 0x1f04257891c9527)) (q (w 0x1dec21d87e8964f 0x2d76576892e96a3 0x1f6a3dfc7bf1235 0x227248dc7e50c36) (w 0x2e4a44ec7a9095e 0x12bc3ed4b638b46 0x183c4b24bd38f42 0x205a681c979197f)))) (q (q (q (w 0x3bc4c74d3b811a 0x18633280611b0f 0x36fe3f6860f0fc9 0x102a01cc1fb0071) (w 0x25c694424b8496 0x34a61278dc88817 0xa72624c0dd1891 0x9ec2d6429d868a)) (q (w 0x21a61c188688b5b 0x30a24d2c0c11349 0xaa46da4c298532 0x318e0048c629b6b) (w 0xd5a39fc5510e7d 0x2b9c61643578aa6 0x318e00b8c62985b 0x372607580e50355))) (q (q (w 0x1ca211fc23f1ae5 0x168c49e4729822e 0x13941538cdc9c27 0x17a270ec5ef09d2) (w 0x45c3f74e2186ee 0x9261248d2c9c53 0x6b2532c1d714c9 0x2fdc6524e2b8546)) (q (w 0x23c6994bf78436 0x1f94598880a9c67 0x204a71ec8a71c77 0x395645787ed1662) (w 0x2e5272bc4f70a69 0xd8a72dc373070a 0x15cc4e74e5d854a 0x2e8c58b49cf8aea))))) (q (q (q (q (w 0x2e8e4ca8a3d0626 0x27025b2c1bf16c9 0x1ac4eb4e5f866e 0x387441c8b969cc7) (w 0x4b418f4e6588ca 0x39a603089bc9ccf 0x338266cccd904bd 0x45c27c8b81147e)) (q (w 0x39a67348126947f 0x39a2735c0bf0355 0x96c1904e698cd6 0x8346b94e6d85b6) (w 0x298405f8dde9cdf 0xd0c6ba4e718646 0x35640eb8e710682 0x197c6e582a517f6))) (q (q (w 0xd8472181448683 0x51632f82a50682 0xd061c083771cb5 0x516734814506c5) (w 0x23c211805904c1 0x28021a1c4290f1a 0x34021b0c0270786 0x171415381ad05b2)) (q (w 0xd8c6e583671cd2 0xfac3b043c38cbe 0x4244958af11876 0x25944d4898b10fe) (w 0x35d64f6860f1ad2 0x4bc3b083eb15e1 0x204c43f89331876 0xd0c6ba8979115e)))) (q (q (q (w 0x3a407781991bbe 0x19a41e1898f01c6 0x39a42e281450cd6 0x197c1b18dcb06ce) (w 0x16b44c388088333 0xd0e153829b035a 0x1a8c71e860f1ca9 0x2fc68585350e62)) (q (w 0x19ac67c80f50186 0x6640c4817d031e 0x39a40a283670b8a 0x26dc6b443c38cbe) (w 0x38b439886a313da 0x331c2f784a3084e 0x8746b780590ec2 0x3a46ef807d04c2))) (q (q (w 0x7540eb83430786 0x6640c4817d031e 0xd9c2e283631b96 0x51473486690cbe) (w 0x63e0eb8d008313 0x35bc1308bc11991 0x75603e835e8333 0x62633581891379)) (q (w 0x6221a1c1ab1a59 0x183c37a418986ca 0x209417687a486bf 0x2c402f819a86cb) (w 0x56e0ad80b086cf 0x1d841e1cc2919ad 0x35a2335c2a51696 0x14d439886a302c6))))))) (q (q (q (q (q (q (w 0x332630789a8930f 0x35d60c485310cd9 0x166c21182451549 0x8741f4808f04c2) (w 0x6bc54e8dde848b 0xf9457b4e3d9b96 0x13dc5ad8a0c9c87 0x396e0978c2c9cab)) (q (w 0x183c1988abf1255 0x39a64fb8cbf13da 0x2fea042c085033d 0x13c6ca81d7195a) (w 0xc9c1a3834b027e 0x32b615282191aae 0x14446cac4470841 0xf9c27784eb0946))) (q (q (w 0x6244fb4e7180fe 0x202c1768dc69ce7 0x39d630787bd0f2a 0x18c2738c0131ce1) (w 0x9c421780791442 0x32e0658de88c63 0x40429a834d00be 0x39c43478a2b0b7a)) (q (w 0x278c48286e50dd2 0x1ef440582ed0c62 0x3d473a860f1292 0x35d40938d87001e) (w 0x3940cd4a219ce6 0xa8c191834d0a62 0x35d40c48a2106be 0x183c2de880a9443)))) (q (q (q (w 0x37a609b812d027e 0x37a41afc0bf06bd 0x1a341c74a219442 0x3324510468d873e) (w 0x7fc62a4a218a62 0x288262ac3270646 0xa8c0d54a218eca 0x16726f4c3250646)) (q (w 0x38c513459d87d6 0x4dc09687c8944f 0x382606d8e089ce7 0x260a033c06706b5) (w 0x26844f14a219442 0x1ef449582ed1356 0x26864f6860f1ad2 0x202c73886311209))) (q (q (w 0x268473a860f1292 0x6246c380f513ee 0x3c51081271aea 0x26744f146318eca) (w 0x37b61768dec8ecb 0x205a4d0c9a1024d 0x60c4e34e7580fe 0x1cc431687649cef)) (q (w 0x1d9613885391602 0x2b6c2e64e779cee 0x18be138862b0c5e 0x13c428c8a8b1475) (w 0x39ee1f28b889cf3 0x183c37a80e913f9 0x39dc4d046318c62 0x24ac2bb87e50246))))) (q (q (q (q (w 0x27dc30788a704e2 0x288409381890c62 0x27f4232824c8aef 0x9c42bb8e7909ca) (w 0x18c44fb860f00ae 0x35d409381891442 0x12b43d789a88aef 0x14c43078577095b)) (q (w 0x15dc1af86308aef 0x135c23c86fc86bf 0xd7c4c1457789b2 0x86472e832686bf) (w 0x14d419480ca8c63 0x1c9402f83590202 0xb24176868f0dc2 0x58c3de869d133e))) (q (q (w 0x24ac09080e30b7a 0xca065c60f13fa 0x13c428c87bd1516 0xb2623284e901c6) (w 0x135a37ec6a31355 0x26a23d7c121163a 0x35a416480cb01c6 0x27f412689ed0c1e)) (q (w 0x18c4298818913ee 0x93610e85468197 0xd7c6ba8d870195 0x2de05b85368197) (w 0x10a42178b371209 0xd7431685cc8593 0x18b61338bc08a8f 0x1cac4ce8a9f0a8e)))) (q (q (q (w 0xb2425685390e62 0x14c40c489f70c1e 0x154007801306be 0x38c3d240cb8196) (w 0xd7e074898e8593 0x32e065860f0dea 0x12b610d82a3064d 0x6dc0dd80f90615)) (q (w 0xb261a082c91bbe 0x260a3d2c51909d1 0x19ac1b140cb8196 0x108427c8b689307) (w 0x2bc43f689330bc6 0x128c1ad86e91456 0x1a402c8329069a 0xc9c19188131636))) (q (q (w 0xa94077876118aa 0x260c4c783631696 0x178e4b8887104e2 0x178c4c1c35f0e45) (w 0x10ec73a879c8bc7 0x2e0429b890d0852 0x1ba44b58a2b06aa 0x23cc4bc8c0507a6)) (q (w 0xc521aac27112aa 0x24344ca8e751c0e 0x10ec21786e10f3a 0x45c518835b0852) (w 0x21c4138832f09f2 0x159451a49a1915e 0x313c39049f78ac6 0xf242c884d90ad2)))))) (q (q (q (q (q (w 0xe741cf84470842 0x60c069815f09e2 0x36943ce806900be 0x381c3028bd51b5e) (w 0x23d44ab876112d6 0x25c4438827112c6 0xd8c4c7800f1196 0x27922c8c8af0242)) (q (w 0x7fc54f859b0b42 0x1e746d68dab0d3e 0x195c2c9860493cb 0x16c4c6839d071e) (w 0x279402f807f081a 0x16442c183e90042 0xd8c13888f512ae 0x26843f680ef1026))) (q (q (w 0x232c4578355131e 0x864b888710312 0x1a7c54f87090d75 0xd562178adf00f2) (w 0xd6c370899f1369 0xd5448680210652 0x263c13880ef1026 0x24cc4b18871115e)) (q (w 0x25c40c488cb0bc6 0x1e451940218196 0x24347038813085e 0xf241f383eb01de) (w 0x263c1b1802115e2 0x178c4b8887104e2 0x260c06581891196 0x260c31880218196)))) (q (q (q (w 0x2e6c5f543558196 0x22bc40981211656 0xcac4e7439d9266 0x2a7c1ad85cd065a) (w 0x1cc4395899d0b23 0xf742a545938a72 0x10942118817073e 0x15d419686788a97)) (q (w 0x1bdc2e6835b0be6 0x267c25b8a9f0dc2 0x38c4da87c50d3e 0x2554479884b0b26) (w 0x22bc4b181891196 0x23c2a5842901de 0x34c22a5c95711ea 0x75c107876117aa))) (q (q (w 0x99c680826103ea 0x13d427989790a96 0x23c077839d09ee 0x263c1aa802112e2) (w 0x86065893306c6 0x1a7a0fac42f17d5 0x152e4cf86e10b22 0x164625b85f31ab9)) (q (w 0x1e742c881830f89 0x267c370854b04f2 0x258c4aa88f31096 0x262c4da890d085e) (w 0x10bc0c488cb0b23 0x13e43f684f309ea 0x84486812103ea 0x22bc4c780ef1026))))) (q (q (q (q (w 0x32c499897106aa 0x43c28c87ec8043 0x351c5868beb0c16 0x24343b0842f187a) (w 0x13a41f383eb09e2 0x204c010846515e2 0x25c44c7836301de 0x260c0658355115e)) (q (w 0x26746dd40218196 0x135c656872110e2 0x2c6c597845319ae 0xca415289570e5a) (w 0x194c33643559aae 0x7d448645938b36 0xd542c987608bc7 0x24cc27c83631aae))) (q (q (w 0x4dc096813f0fda 0x25c40c488cb0a62 0x15402b81090196 0x99c51843558042) (w 0x243457f842904c2 0x48c3f689a1147e 0x13c02b81891196 0x178a2c9c8af00aa)) (q (w 0x164c2f1c813073a 0xd54499804f12d6 0x32c4b880210212 0xd6c5d186e08b27) (w 0x166c33682670c96 0x1fb419789a104c2 0x232c4b885310246 0x13c02b81090312)))) (q (q (q (w 0x164c2f188af00aa 0xd54027810906c6 0x32c49989710042 0x10a42a589b48b27) (w 0x18c63b38cc08bc7 0x10bc4098591115d 0x178c59b4591921a 0x22bc4aa88f31096)) (q (w 0x10bc2a58ade8bc7 0x212c13885e3121a 0x24cc457895511e6 0x178c2c8464b9026) (w 0x192c438826104ce 0x13e427a87ed0246 0x258c499859309e6 0xd5402a804f0212))) (q (q (w 0x25c40c488cb0042 0x193470e41238196 0xd8c2328d471cca 0x194433645918ec2) (w 0x4bc2c8859f0a9a 0xd544c781230272 0x624298805700aa 0x2fc39141238042)) (q (w 0x8606580210246 0x35a2065c49502bd 0x30c2091c98f01de 0x1f46a8435580b2) (w 0x183c4d485bc892b 0x19ac191834d01c6 0x48c2988363054a 0x3a41644123931e)))))))) (q (q (q (q (q (q (q (w 0x167c1ba81ac8b23 0x12b6256821b064e 0x86c3b0865b0785 0x263a1e1c2a5064e) (w 0x48c29881890b22 0x164632d89648247 0x13dc2c9c3310bf1 0x183c46185910b7b)) (q (w 0x1646010818913da 0xa040c741238246 0x8742e88560831f 0x6b456b8cd68ac3) (w 0x17460d781ab0376 0xa0614081d704bd 0x11ba091c1231411 0x37a22f1c059001e))) (q (q (w 0x178c192464b97fa 0xc522f1cae71bd2 0x19ac71e4651865e 0x13a4232898e8ca7) (w 0x373232bc12306c6 0x194c191846b0ec6 0x164c4b24323854a 0x19ae4f6860f1186)) (q (w 0x62432b84f10646 0x82091c12306c6 0x48e09186578cb6 0xc8e3298323010d) (w 0x1f4a35dc43f083d 0x27123b3c8cd0a0e 0x13c3384817948e 0x4e45e5498380ae)))) (q (q (q (w 0x196c66b49a1892e 0x11b41648055165e 0x2c6c396883d018e 0x842988189054a) (w 0x26a63b083630246 0x16464d485911411 0x31e06280c70bdd 0x13c40718cc9130d)) (q (w 0x26840d6805709ca 0x263c1a084651876 0x164406381090a62 0x164609183630ec2) (w 0xd440df82c11685 0x1540968a611546 0xa9432d8e3d00ae 0x39a24d4c0e9130f))) (q (q (w 0x15c02a859b0b66 0x26a429883410ba2 0x48c1b18591131e 0x48c05f81890042) (w 0x13c02a8bb28683 0x2fc2e849a980ae 0x26d632d8dcb1352 0x164401081230682)) (q (w 0x173c678434186c6 0x14bc1c4848f16fe 0x16d44c7846509ca 0x154097859b0b66) (w 0x385c2e88057009e 0x48c2988189130e 0xd041b185910042 0x16444da8123017e))))) (q (q (q (q (w 0x48e010812306c6 0x166a1a0c44d1ce9 0x1d845cb45918b66 0x13a4277851907d6) (w 0x16d632d89788b67 0x189a191c65b0645 0x196c32945cf889a 0x25e41f485908c4f)) (q (w 0x275c0d9896b03fe 0x1704035826f1b5e 0x204c090895511e6 0xe3c30289788367) (w 0x1d841ee839f09ee 0xd042118425073a 0x6cc3ce844d00fe 0x24cc2eb88f512ae))) (q (q (w 0x38042da41b3915e 0x6cc4868adf0d36 0x24cc4c78627115e 0x232c6c388130042) (w 0x48c43887230312 0x43c42241b386c6 0x16cc4f587ed0ad6 0x381c4868b0d00f2)) (q (w 0xf241f583e70ec2 0x21c44c7846515e2 0x6cc19188af12c6 0x361c409802106c6) (w 0xe720d9c1230e46 0x12543ce4323811e 0x373c35181ff1032 0x48467083d10e42)))) (q (q (q (w 0x1c9c07187788683 0x25ac10e8e01092a 0x263c191890d0682 0xcc4409893309ee) (w 0x232c457865b12f2 0xc8e01081230312 0x9f43b08c3d1a61 0x263c578819907d6)) (q (w 0x63c1b183c30646 0x23d401087230366 0x6ce1af8d870246 0x2b02191ca9d1ab1) (w 0x39ba1a0c1dd012a 0xd7e131826503ee 0x8862ab81c50441 0x10921cec219064d))) (q (q (w 0x34c0af449580a6 0xa9c23485ee81a7 0x3c09f846e8ad7 0x16461f084e488df) (w 0x16ce1b98375083d 0x16d61bb83730949 0x6dc6ef80db0615 0x57c0cb46058376)) (q (w 0xf9c59b84ea832f 0x278c13886c08c4f 0x16462c88b1e8ca7 0x227a360c2710b91) (w 0x11740a3477981aa 0x261e1f3846e90e3 0x14824dac4c30b69 0x6e41a145218b46)))))) (q (q (q (q (q (w 0x271613c8aba8687 0x1b8a1a1c1af0685 0x168c2c749cf9a32 0x4cc09b86fa93cb) (w 0x288610c81e093fb 0x22b21dbc3b70949 0x28c63cd896901aa 0xde41bb8017186d)) (q (w 0x28d6125859a9467 0x165a146c1390519 0x18c46704a3f880e 0xb8e17188768c63) (w 0x25b44878ce11269 0x2aee7148934953b 0x24b257fce0310e9 0x2a7426b8b1d96ba))) (q (q (w 0x1aa254eca5914ee 0x8a42aa871103d2 0x11e422d8c050226 0x116e05e83590c8e) (w 0x1e7a354c12109ad 0xcc4019471180da 0x2cbe6cc88808067 0x2d76445861d12b9)) (q (w 0x1ed2318c1210c61 0x249449988bb0066 0xcc469389c48067 0x22f449f893d0f26) (w 0x2e4446c8aec938b 0x24f46c288050662 0x2da645e893f124a 0x22dc1988b5b1ca1)))) (q (q (q (w 0x231c217853a96b7 0x16a457e453b9776 0x7a4421894d08f2 0x26245768a0d0c92) (w 0x1fc223cc3310226 0x11e44638aed0b46 0x33841e884d50a76 0x2aa451e8731133a)) (q (w 0x14d43938a590e4a 0x22ec1988b1c88f3 0x9e40b887968a77 0x14ec2178a6c8b53) (w 0x16f43fc4797925e 0x28f41e884791722 0x20323f8c5350e4a 0x1cc435187f11356))) (q (q (w 0x30aa3f8c7970a6a 0x9f40934a6d81da 0x2e46309881c963b 0x1eca5d1c61d1101) (w 0xe242924bb39492 0x345c4a14bcb870e 0x26243748a2b0c26 0x5bc077803117ea)) (q (w 0x5bc29446138a52 0x14a40b8861297ab 0xca309c6610cce 0x199c278861317aa) (w 0x3bc53440338cc2 0x14a40b986610066 0x3bc6fa40338cce 0x2432019c0330cc2))))) (q (q (q (q (w 0x204a309c8ff0bf2 0x2e22dec8050b7a 0x29a64ce89890d02 0x124c3408a490bd9) (w 0x192429287750912 0x292627885a10812 0x1b8437189951765 0x10c451b88189767)) (q (w 0x2ff66c6893c97ab 0x2ff42fc8d8d12d5 0x13c419885bd0c26 0x1aa22dec66113f2) (w 0x35a42fcc12110e6 0x166c0ff89f90662 0x1224292840907fe 0x13c42de8b7f08a6))) (q (q (w 0x198433380331796 0x22ec2c989328067 0x13c43308033124a 0x25e2019c6690cce) (w 0x251418686611cd2 0x183c33089788b27 0x199c2c945bd92ca 0x191a019c6690066)) (q (w 0x27e2104c3130412 0x1a043b682090662 0x4843548721147a 0x114c33d80ef1ad2) (w 0x13c43b08839172e 0xe4466042099c8e 0x114c3b684a514e6 0x164e2178baf15da)))) (q (q (q (w 0x824309c1890cf5 0x34e431489888413 0x3bc3908d05133a 0x1f944618453162e) (w 0x13c42968b7f0cf6 0x1bf43ba46298c1e 0x238c4a382eb0dfb 0x4845d988c31076)) (q (w 0x146c07783a91a0a 0x257c278867b1292 0xbae019860f0c52 0x183c17583311185) (w 0x17b414886ec85d7 0x114c3d746298242 0x13c419885f10c52 0xc545b584d88c53))) (q (q (w 0x1dd43b68681147a 0x13c42d086290c8e 0x1922314c1210662 0x3bc40986290dfa) (w 0xbac46583310cf6 0x24ea104c20909e2 0xbae186860f1cd2 0x3804314c7271701)) (q (w 0x232c33d80ef1026 0xbac4a1890d12e2 0x82601984f10412 0xbae0e3855719ad) (w 0x23fa104c6130411 0x82472346ed9c5a 0x21ce1388c048413 0x2a7418a845b0625))))))) (q (q (q (q (q (q (w 0x2e0439887270d02 0x26aa22dcb811446 0x203c5b5ce010d36 0x116a2c9c593118e) (w 0x231440681211766 0x116e2eb883f12ce 0x8223b5c0c10ed5 0x2ba4602483f8cc6)) (q (w 0xae413c879495d3 0x257c461842f02e2 0xcc018861d1276 0x20fc29480ef18e6) (w 0x22dc5b587fe97fb 0x164c22d4b6b91fe 0x29a22c9c49716d2 0x2e0415c873104ee))) (q (q (w 0x10bc15c8275085e 0x203c40388051916 0xffc2cd81ff0bf2 0x114c24485250812) (w 0x175c278859316fe 0x20fc5fe8b6b1796 0x236467045938066 0x28ac5c048d995da)) (q (w 0x2b2468685f894d3 0x236422d8b7f08a6 0x1fe445e81211492 0x125c2c988c1118e) (w 0x2ff45b58bcb09e2 0x1aa222dc033107e 0x2dfc2298593982e 0xcc446387f9117a)))) (q (q (q (w 0x2f2c5fe8b6b08b6 0x116e01984f1107e 0x1a6c460c6d5155d 0x2926667880e91b3) (w 0x116a557c079024d 0x2e222dc2090cca 0x14ec13b82751a1a 0x1a0452c8c051312)) (q (w 0x1cc4393861d133a 0xcc449789270a6e 0x2b2429284091176 0x175c2788b7f0912) (w 0x10bc5e5892b1252 0x24bc47e883f124a 0x824332803308b6 0x3bc3d788148413))) (q (q (w 0x2dfc229861d1126 0x259449a84f10a5a 0x20fe0ba845b8412 0x1e7c53ec27914f9) (w 0x116c41f88150316 0x25cc4668935121e 0x116e10489650066 0x20fe4b280ef191d)) (q (w 0x114c41f8b8f1029 0x2f2c4a28b7f085e 0x243c49a84f108b6 0x116e019820912e6) (w 0x1a8c40a88190f3d 0x2c5c3908181032a 0x1fbc55d8b7f08a6 0x24d448784f10a5a))))) (q (q (q (q (w 0x60622d8209031a 0x114c0b985931029 0x14a45e5894516fe 0x25cc49a84f10302) (w 0x116c104890f0066 0x2da20c0c53f0067 0x38045ac41958fe2 0x232c4a188130413)) (q (w 0x14b65ad88fe88b7 0x24922c9ce13127d 0x5c44e247978f2e 0x82610487fe8fe3) (w 0x19aa3e6c48f0f99 0x1f3422d8991061a 0x14a472384a709e2 0x116e0c080331796))) (q (q (w 0x259a296c6610a59 0xcc423c8a3b0b52 0x188c25385d709e2 0x16a423c88c48b53) (w 0x14a42eb86610fe2 0x60422d852d0c46 0x11e62788033094e 0x14b423c86610f2d)) (q (w 0x116c0c084a709e2 0x82445b44798066 0x652104c8ff11fa 0x13c423c82090cc2) (w 0x116c0c084a70bae 0x3bc44141958066 0x2e2104c93b0c3a 0x8c46868311059e)))) (q (q (q (w 0x29644c4864903d2 0x1c9c2aa899d0d02 0x14d451d8bdd0e62 0x129c27882318662) (w 0x1874077887688f3 0x175c10484791186 0x149420483ff032a 0x826019848f0302)) (q (w 0x283c2e280e90685 0x198449f8271024e 0x2ecc4418c0504ce 0x1edc1988121122a) (w 0x13c449288bd100a 0x132424785250812 0xffc204823088f3 0x1fe2118c4f1094e))) (q (q (w 0x1a8c11888bb1356 0x82423c85350e62 0x175c278845b032a 0x123c0c08525094e) (w 0x61426741958066 0x6042478bcb0a52 0x65433281950066 0x23f4217892e8067)) (q (w 0x6560ff8daa830b 0x340a104c3d11649 0x4840fa42318066 0x19844b980ef102a) (w 0x243c30e8893126a 0x2514118896509e2 0x19ea019c0330302 0x18bc3b2418181de)))))) (q (q (q (q (q (w 0x30dc06085ee83eb 0x116e32d80328463 0x11ea141c28304c5 0x13640a880cd0796) (w 0x1b8c51e869509ae 0x1ef417683590dc2 0x183c4a387e51516 0x33423d4479861a)) (q (w 0x1a6c1e5869502a2 0xcbc3d789b71656 0x11e44aa87c50fda 0x38c1d485d7092e) (w 0x38bc3d7845316fe 0x368433d8d6913f2 0x26f20c0c4f10302 0x391c0c080330a3e))) (q (q (w 0x1ffc217880e8303 0x11e66bf89568797 0xcc33d80f10cad 0x87409341818302) (w 0x133e180819a88f7 0x197c01986590301 0x14f44de41818066 0x3c401041818302)) (q (w 0x116c0c0867b09b3 0x16d2019c0330cb2 0xe0c1c285270a7e 0x372c4da85248303) (w 0x2e5222dc383070a 0x60422d85ff0a3e 0xdcc1c28a330bd2 0xcc1bc838106ee)))) (q (q (q (w 0xa940ef4033861a 0x243a0c0c67b0e5a 0x150429441df986a 0x147e01989ec870b) (w 0x3342296ca391b75 0x2e84433453d8182 0x16a650387ca8a7f 0x309402a81290355)) (q (w 0x4b4164462f9aae 0x27b433d83c30646 0x2e5c3338469070a 0xf0e3b088390066) (w 0xf0c4f687610301 0x19843b088390066 0x4a40d743c38cd2 0x19ae53487468caf))) (q (q (w 0x281c09481ab0641 0x41a29fcba10a7e 0x2f7c4d64107837a 0x22dc484887d0f62) (w 0x4b432b476591fe 0x1e5e5248de08caf 0x2bb22c9c5931289 0x1e4547452d8a5a)) (q (w 0x24fc350880504e2 0xc8c33d46a1917a 0xe143b089ed0a7e 0x27b40ae81810066) (w 0xe1401987611072 0x26042b382088303 0x2e043928a731552 0x226c45483d109e2))))) (q (q (q (q (w 0x198c45088b11156 0x8640d547cb914e 0x1fc633181808f9b 0xf4426a8c1718f1) (w 0x31e42908726907f 0x2dfc2f884a70a6a 0x2d7441f84530bd2 0x31cc3b08c751922)) (q (w 0xf0c3f88bcb09e2 0x5643e683268a43 0x56615280f10c5e 0x1f2c29082a519dd) (w 0xcc1c283c30302 0x2e8c2b581588a43 0x148444f892b070a 0x24920acc7610066))) (q (q (w 0x13c445d86631bc2 0x199449a85a311fa 0x24b4497815910c2 0x5661e181810a42) (w 0xd6413383291949 0x10241ff8a668303 0x12242478b7e8787 0x22345c08882891f)) (q (w 0x1f2e63682548a43 0x1fc624484931b99 0x19ec1528cef0709 0xcc57f483f8a3e) (w 0x219e331883e90c3 0x496092815d0649 0x3b40d5815d1349 0x257c0e7888c922b)))) (q (q (q (w 0x49410f8914936b 0x245603c8a62824b 0x275a4e2c2e11bdd 0x323403c8c550212) (w 0x31c46398c7904e2 0x11a42f381ab01da 0x87c0ff812716fe 0x323448a8b808bcf)) (q (w 0x31e463886a104e2 0x129c2648765024a 0x7fc09384f10bce 0xf0c33085970b36) (w 0x102441f838510c2 0x564247852507fe 0x20fc33288671796 0x9c47128254824b))) (q (q (w 0x49c10e8284870b 0x22540ff80ef070a 0x22ac5c08731149e 0xcc278889b1142) (w 0x165c41f8661024a 0x14941ff84090b36 0x219c5e58159091e 0xe1410f8284870b)) (q (w 0x10241ff85970b36 0x219c5e5848f0a4a 0x20fc332812502b2 0x1b413c8a8e824b) (w 0xe1634786e482b3 0x39620c0c18106b9 0x2744092448f9a7e 0x1ec46f686ec8bcf))))))))) (q (q (q (q (q (q (q (q (w 0x1a8645b890d1212 0x1b9661280551aad 0x147c32687610e59 0x492326c5e7024a) (w 0xca450f46ed8cba 0x1b94138876580f2 0xb2445e893f100a 0x3a435080f10042)) (q (w 0x3072164c0ef024e 0x38c16446a18696 0x13c437685270786 0x1934092865b0fe2) (w 0x3092164c5e70a3e 0x147c164834d02ae 0x147a0abc1250bce 0x5160ab85e7028a))) (q (q (w 0x5120abc7610ad5 0x2e42092c1250cb2 0x3400980171636 0x17fc47a837906ee) (w 0xddc44c845b0bd2 0xce019812506f2 0x3882092c261024d 0x187c43e414586f2)) (q (w 0x1f9419b88a68593 0x10f621e8ae68787 0x116e0b189ab1b45 0x2a3a28fc06d02cd) (w 0x1e41388dc304e2 0x179e19e86468a4f 0x22b2326cbad0e61 0xcf419887eb1cce)))) (q (q (q (w 0xd1468446ed8652 0x1b413c8a1e868b 0x12d425b86f68fe3 0x218616e86ea907f) (w 0xd8a22ac4550d99 0x1fc21246cd8cc6 0x18413888c890cf 0x1b344a08d93111e)) (q (w 0x11dc24c870e922b 0x126632c897688ef 0x1b344a08beb09ee 0x14dc1fd85ca8e1f) (w 0xfee21a87250ea2 0x223c6c880e3123d 0x39c44bb49d79b26 0x94c2b28af91467))) (q (q (w 0xf9c21a805b03fe 0x24c452d862100be 0x26ac320807b0fd6 0x23bc4a889531662) (w 0x1e6c03a8069108e 0x247c03c890b00d6 0x18446481630212 0x1b344a08d93111e)) (q (w 0x25842b4858c9477 0x87c12989690b4a 0xca41924a6383fe 0x23243ad899d1b76) (w 0x25046c9888f00c2 0x16ac24c4a678d9a 0x10d45318a670b96 0x3652531c6cd1282))))) (q (q (q (q (w 0xf9c38f8c2d0946 0x43408d87eb1262 0x298c52d86f70cde 0x1be40848a3b115a) (w 0x269c55480e902c6 0x23bc4a88953133e 0x1d40348623108e 0x3c4035879b00e2)) (q (w 0x247c40880791216 0x1262038cd93111e 0x36ec37b82e911be 0x254437083fb13c6) (w 0x184464884711de 0x1b344a08d93111e 0x267c038816680c3 0x36444eb87c300c2))) (q (q (w 0xd8a030c3631022 0x184086c96f0cc2 0xfec68985ca80c3 0x267c17382e9153e) (w 0x59c5478a1f0d3e 0xd8c33288c88cdf 0x247e07486f89193 0x1c9405280fd0a71)) (q (w 0x267c13c81590d12 0x1e6c17c890b0d3e 0x1a403e808f02ce 0x29646486cd1282) (w 0x3f65eb856707e5 0x3f441f8c330a95 0x1d0c38487250a6e 0x12d434d869f133e)))) (q (q (q (w 0x158c5a240fd885e 0x1c2c3a8841507e7 0xf342c787471552 0x1dc03d86f70b4a) (w 0x10bc07e816702c6 0x24c207ec4b5096e 0x19644bb8bc510fe 0x242c1aa898d0852)) (q (w 0x23bc4a8895301fa 0x23243668941108e 0x1540ff896f12c2 0x24c207ec2b100b2) (w 0x10a44c58121178a 0x1544a98355131a 0x83c35c80fd00b2 0x864456821d12d2))) (q (q (w 0x29468081d704c2 0x3c407486f912de 0x38c3e186cd1282 0x198454c80ef1022) (w 0x12621e6cd93111e 0x1b2414a83110662 0x1a040b38077000a 0x262c39881190d46)) (q (w 0xf34485842f0a72 0x25a435c82b101fa 0x86410e820f115a 0x34040eb826103fe) (w 0x29401d884711de 0x232407880e90df2 0x38c3e186cd1282 0x223c54c80ef1022)))))) (q (q (q (q (q (w 0x16330896f1b26 0x324a052c3fd089d 0x3bc54c40fd94f6 0xac66c9888f052b) (w 0x128431e85d30fe5 0x2d941578427058a 0x99410c805906aa 0xabe047800f05b6)) (q (w 0x108c12180ad051d 0x2b7445640ad80b6 0x19644bb83270dda 0xd4c0568a931262) (w 0x2324158881104ce 0x75c047800f000e 0x1412d8d93111e 0x24c42788a84815b))) (q (q (w 0x10a4251870f17d6 0x42402b8b37084e 0xabc16c8661015a 0x364c447808f1532) (w 0x1b344a082b11022 0x90e078891e815b 0x223c056825b9532 0x96c44740ad9b26)) (q (w 0x301445642af9b26 0xb143ad8e6d133a 0x25a42178af3058b 0x30344b789770c12) (w 0x18f433086590ac2 0xe94251876f0712 0x364c44788f10942 0x2504464800504ce)))) (q (q (q (w 0x2a64003890b0d9a 0xf362a680ad055e 0x35145798c0d0589 0x12944bb89690916) (w 0x223c31e86590ac2 0x232400282671b26 0xf342a682af1532 0x242c3668941085e)) (q (w 0x2d472442c5815a 0x6d433a8685079b 0xba403b82350ae6 0x147c2e585cd056e) (w 0x2a7c1ad835d02ce 0x1cac4ce86a30d22 0x10bc4c585390e62 0x22b457c8498846b))) (q (q (w 0x53c08487eb068a 0x1a8c35c835b02c6 0x1e6c3ad827b133a 0x7e403685cd10ba) (w 0x12dc162866f0ade 0x10bc11a84a7096a 0x211c477895111e2 0x2324408800504ce)) (q (w 0x1c48586cd1282 0x2a6407187c30076 0x223c15880ad055e 0x1608689611b26) (w 0xbdc35c820f055d 0x146c9888f05fe 0x242c13d83f8815b 0x13dc0138b810f36))))) (q (q (q (q (w 0x28c42d0859c829f 0x1e6c13c843b0b96 0x53c49882af0b5a 0x1b9c3748a9f1456) (w 0x1ae416e88ad1312 0x364c44782ff05ee 0x1446486cd1282 0x19644bb866112de)) (q (w 0x4c46a94235815a 0x33c4044879a855f 0x10a421d89691216 0x141c29b8aed1702) (w 0x24c415787eb067a 0x1ba452c8a2b029e 0x2b411a81810dc6 0x198432c896f12ee))) (q (q (w 0xb7417b82ff0d72 0x25044788953000a 0x364c44788c90d9a 0x3bc5478810800b) (w 0x2b64648d93111e 0x59a002c00506c5 0x606035814f94a2 0x364c447805104b5)) (q (w 0x95448a810c846b 0x21bc0b3869f098e 0x1732086c1ff000a 0x1c943ac80710ae6) (w 0x21bc48a861b1456 0x12dc0304071800a 0x11d4038c0710a72 0x11044b7838f122a)))) (q (q (q (w 0xd544c68429089a 0x90c07180590f86 0x254c4b08a9906c6 0x25046c9888f11e2) (w 0x242c035879b0d9a 0x2044002886f00f2 0xa544088235021a 0x3d2086cd93111e)) (q (w 0x204211ac007001e 0x96e6c9888f052a 0x11d44b0807106c5 0x11044b7838f122a) (w 0x254c214844d088e 0x584366894111e2 0x223c54c80e30f86 0x21bc03c890b1b26))) (q (q (w 0x182038c25b000a 0x1b344a084b7096a 0xcfa14ac00510de 0x30fc115830f0216) (w 0xd6c1298af3056e 0x26745278a9f06ba 0x1cc439585650aea 0x42e29c898b1602)) (q (w 0x1d434283cd1449 0xcb419288ac8563 0xca408482b1036a 0xd6c0b182b705d2) (w 0x2674351869106ba 0x232442388ef12a2 0x284086800510de 0x2a6407187c3052a))))))) (q (q (q (q (q (q (w 0x96c0b08d93111e 0x169c5c2858c821b 0x28cc49842b18402 0x25444a984810dae) (w 0xb16084884711de 0xc3e24180b50ddd 0xcfe4f183850201 0xc3c19f82e705c9)) (q (w 0x211c4778951058a 0x1d4121803b1192 0x1cc429a80791216 0x21bc48a8295021a) (w 0x2a6407187c3000a 0x96c0b08d93111e 0x3fa162c6cd1282 0x28943788035019e))) (q (q (w 0xb9c17481b50d0a 0x267c34786e106ba 0xac416281630d3a 0x10d408687490eb6) (w 0x245414a810b086e 0x250442388ef12a2 0x2840b088c90d9a 0x25a403a80e30f86)) (q (w 0x2a6412180711cea 0x1e44858d93111e 0xd612d800510de 0xd4038c66112dd) (w 0x17ea01ac96106c6 0x1c203ac101057a 0x4bc738890b083a 0x140449887eb12ee)))) (q (q (q (w 0x21bc4a984f30a06 0x223c54c8243000a 0x1c9429a83631b26 0x96c01a8167133e) (w 0x53a050c6cd1282 0x17ec0da8a1f0456 0xd62067c2e705d2 0x254406780ad00ea)) (q (w 0x1443788c9108e 0x223c54c80e30f86 0x1b8434e868f1b26 0x96c01a8167133e) (w 0x1bc421b807080eb 0x14d41fa80a100ea 0x250447789510a72 0x59c4cf87250d9a))) (q (q (w 0xd61b1825b006a 0xd414a891500e1 0x223c54c80e30f86 0x21bc12d81611b26) (w 0x24c201ac363000a 0x2cdc23a84f30d1a 0x1b5c37b89771502 0x14d421482f90872)) (q (w 0x38c3e182950a72 0x23c44a9824301e2 0x25046c9888f11de 0x6d433c81610d9a) (w 0x371c50d81e5056e 0x9bc0c0822b108e 0x1c944a888c91836 0x1e6c0358167133e))))) (q (q (q (q (w 0x96c002886f006a 0xdf403040719532 0x1e6c137807106f6 0x232412d8161006a) (w 0x3712002c00510de 0x7b439f4035933e 0x40405a816280c3 0x1d62b285c880e3)) (q (w 0xe5a050c08b13fd 0x3c68f40ad826e 0x33e1398998816b 0x135207fc13b09d5) (w 0x1ecc393410b89ee 0x335404781ac821b 0xa8c05f832683db 0x96e58384268487))) (q (q (w 0x135214ac1231195 0x2bc22842b194ee 0x3b40738824858b 0xbe6611820885cb) (w 0xc3e008800b1a5d 0x1e4c49e8daf1009 0x1c0478d1c867f 0x3472111c223044e)) (q (w 0x89e1128b73000e 0x16a1a2c3c90fe5 0xf9c59b8355011e 0xb8e5fa82e286f7) (w 0x28021bec5b511a9 0x369a1c2c121109a 0x23431243978c2a 0x24ec30a8940879b)))) (q (q (q (w 0x26dc22d889e87eb 0x4a6094876887f3 0x353221cc2790b95 0xf9427742118422) (w 0x11d627b8b8088b7 0x26ca240c43b0a6d 0x59c3fa448384f2 0x140e30f87348933)) (q (w 0x1bda2a5c66313f1 0xab2254c4a90956 0x2ad2156c46708ca 0x7ac00d822d057a) (w 0x40c1ae80710202 0xee442a401b82ce 0x13a2038c423084a 0x12e2080c4e519ba))) (q (q (w 0x2acc25c41039aae 0x32bc1208bec83d7 0x2fb2116c2c704be 0xd6215ec2f505fa) (w 0xca45db401b8036 0x99403e828e8773 0x2fb2233c2191a02 0x159e4c282f705fe)) (q (w 0x159c106822d0641 0x2c6a116c2d705aa 0x86c5fd8af50ec2 0x90c37d45678432) (w 0x16361168d590ace 0x167607480f10df5 0x25bc2ce86171239 0x2acc65b458d8b1a)))))) (q (q (q (q (q (w 0x1c07789fd123a 0x12e22e9c58d0432 0x7aa116c22d17f6 0x7ae2c68219009e) (w 0x7ae0f58a950b19 0xc9c1ad81091345 0x86419481eb04ce 0x8b416c880f0b1a)) (q (w 0x86408185d3118e 0x40e4c286650b1a 0x7ae49781211155 0x30420c4c6650311) (w 0x9c4129422d88ca 0x9540b38d668b1b 0x122e9ca4f0d46 0x19f45c145fb8c2a))) (q (q (w 0xfa410e859e8c13 0x10ec6ec81648c4b 0xf94565466f80d6 0x1a163708dba8cfb) (w 0x2a3a304c6091b75 0x7bc4ef468d85c2 0x289a0f7c21b04c2 0x87c651468f81be)) (q (w 0x13ac56184ee8d73 0x9e44d788188d93 0x230c3f887948d9b 0x2a6236bc5fb1c62) (w 0x1b5c66f46ed96fe 0x94152864b0652 0x1f4047804f0026 0xa04081808b0312)))) (q (q (q (w 0x90423346d78432 0x4c16c864b1a02 0x13c01286d70cc2 0x9f43c544678312) (w 0x9f614c828104be 0x6b41528ddb1c19 0xa9454c464b8546 0x192e32580f10daf)) (q (w 0x1df2377cd290f95 0x2832378c80f18ee 0x1ffa37cc35b1472 0x132c07a46f18de2) (w 0x32c6af44cb9802 0x3bc36b40cb99e6 0x1c2e593893e8daf 0x49a387c33d0a59))) (q (q (w 0x122c238473f84ca 0x202c38d87e48e8f 0x1c6e2fd8d8b1256 0x4fc2f1849f0e3d) (w 0x77c50f45e3800e 0x23320efc7ff116e 0x1c6a3b7c97304e2 0x1fe238dc80b00f2)) (q (w 0x203c3ff88051bce 0x1fa4144892e8f37 0x1a1445e47b3927e 0x1f0e6e2841d133e) (w 0x1f6447f828911f9 0x1e6a144c7b30f86 0x38c23cdc80519d6 0x36ec46147b39b62))))) (q (q (q (q (w 0x267c2fd86e10f97 0x13dc3d948119b8a 0x204448788fd11fe 0x15bc3cdc79b0972) (w 0x1bb615286ec8f67 0x1a8c1ad8dc50ff1 0x33ac4024811933a 0x371453d8db2908f)) (q (w 0x200c13886f890df 0x203c40287f9102a 0x18d400986ec911f 0xa646a28d5f0712) (w 0x1bb615286590c96 0x4b46c88c070039 0x8642338264915b 0x1eca233c64b05b2))) (q (q (w 0x2fb23d9c3250652 0x7f44048d770f86 0x18f425380a70152 0x27409384eb0f66) (w 0x27619283490652 0x1fe2053c7c30971 0x2a640788051b52 0x1f0e05480a71c61)) (q (w 0xca43d9863d094e 0x38646a94809864a 0x144c24f863d0ab2 0x202428b871f08de) (w 0x49c009809d09e2 0x11ba04ec04f00a6 0x2a2294c529180e 0x15bc31e84a70512)))) (q (q (q (w 0x14a42758aa10f36 0xa6415286ed013a 0x198c33082d905aa 0x14c33281270cb2) (w 0xc9419486d708ce 0x23f204ec64b009e 0x29c48788ff09ee 0x1f0c27884e9108e)) (q (w 0x29e25383250652 0x2a62fd871b1c61 0x2ccc144cc7b1179 0x2b3c55087c30152) (w 0x127c053813f025a 0x199432c86630c46 0x49c54c854d094e 0xe3c22e8a98814f))) (q (q (w 0x30b45ff83e119ca 0x4c6a987b30afa 0x198c2ac81270cb2 0x349c49f40a98cca) (w 0x1c3420b85298f1a 0x34a463681df1022 0x2961e080a483bf 0x29405881050335)) (q (w 0x91c02d83c903be 0xca40548c151812 0x196433082a5064a 0x198c04e8467024e) (w 0x22b432586d70cca 0x1994331864b054a 0x29c31e409d8dae 0x192c16a82a5013a)))))))) (q (q (q (q (q (q (w 0x1bb423386d70cc2 0x20544238796813b 0x203c3ff88050ff2 0x38c420e83f4814b) (w 0x129c2f180a50972 0x2a62052c1270c7a 0x2f14227838b17a2 0x16402580510162)) (q (w 0x1bc2053c007074a 0x31b42e9814f0eb6 0x7ec0fc80a71a52 0x156431c878b0afa) (w 0x87c02c80a50ade 0x7fc18c831d0426 0x119c09386ed013a 0xa9433286630cb2))) (q (q (w 0x198432582d50532 0x9c46ad409d8dae 0x24ec46189650a6e 0x2962fd8d8b0972) (w 0x17ec4958e0b1275 0xd546258429014a 0x14418e821f00b2 0x19843258013054a)) (q (w 0x49c32c8663013a 0x29e2ac866508ce 0x2ccc45e852d1279 0x14b471b40a9927e) (w 0xe45ab8366820b 0xeec30b801d01c6 0x306c3cc807f10ce 0x1c4b7880f118e)))) (q (q (q (w 0x362c082857e8073 0x2cdc19283290072 0x2a8201cc0a50852 0x362a0efc13f025a) (w 0x1b9c54f85c90b46 0x352a0fcc2711b76 0x1d9c45d81fb9526 0x7ec3f443bb89e2)) (q (w 0x141c1dd81f9125e 0x22f20fdc4f109ee 0xca40fd893f03f2 0xe42bf81df064a) (w 0x49c32c8663000e 0x16ea01cc56f0cca 0xe40fcc3e90a9a 0xb5415182a5014e))) (q (q (w 0x27436b86610c96 0xa940fc403988ce 0x1142053c09d0c96 0x108c02d806500be) (w 0x30bc01b405f931a 0xa2c54c81fd01c6 0x1c6a9805f00fe 0x29201bc6650cc6)) (q (w 0x16c03f85fb138e 0x302455082470152 0x192c16a8623006e 0x19940938663013a) (w 0x29c32c866108ce 0xca416c8039054a 0x35145a340378636 0x17e32c871f08de))))) (q (q (q (q (w 0x24e44a584f70209 0xdc032c929129e 0x192c16a829900be 0x29c2bf80390cc6) (w 0x199432c8467024e 0xde19482a50cc2 0x26742fd87cb0971 0x168c49740a98eea)) (q (w 0x19142c98e1509ee 0x18f42f880a90c8e 0xf9c1ee80650996 0xb541518329006e) (w 0x198c3258013000e 0x49c053857f0072 0x274332865908ce 0xde15286610dae))) (q (q (w 0x2cdc0ef84290149 0x32c55080a480cb 0x17c21484a10c7a 0x1641aa84270ce2) (w 0xa6419280510096 0x19401c800705aa 0x19642338127014e 0x198404e86650cc6)) (q (w 0xda01cc2a50c96 0x1e5201bc0390632 0xe6461880b1836 0x17e10f8acf18a5) (w 0x2102032c16714b9 0x4440b1409d87a2 0x1b8440580a5933e 0x121457e40a78c36)))) (q (q (q (w 0x179c0898649046e 0x1a4c3b6815302a2 0x202c4a38111014a 0x2c841ad81e91076) (w 0x184430d8617067a 0x186c05388c309fe 0x30943b08128814b 0x125c48d8349183a)) (q (w 0x2942688d91054a 0x17241d78060814f 0x125c0538c828153 0x2c6c0618768814f) (w 0x77432b40cb854a 0x1d844ef80d11236 0x4166c882a5092e 0x276c57a86011b99))) (q (q (w 0x18bc32b815b1696 0x34f43ca890503e6 0x1e45fd8d591686 0x246c4058d6d00d6) (w 0x364430d8497131e 0x1d84034855706f2 0x4160348105024e 0x125c6ac86571235)) (q (w 0x35b44b141299b22 0x32c308861b0252 0x204a094c4971b22 0xb746b68359143a) (w 0x2ac46b9415197f6 0x27ac405415383e2 0x72c0a98567024e 0x2acc19481ff02a2)))))) (q (q (q (q (w 0x155c0828129184a 0x125c0538b750196 0x1344308861b1b22 0x186c4538c65014a) (w 0x2f3422a8646814f 0xf0c27f80cd1cbe 0x187c24b830d1236 0x1a54308861b0c2e)) (q (w 0x1a6c52c8a770daa 0x1ef40c6812102c6 0x186c5d8893b0326 0x12741c983d4819b) (w 0x1bdc32284b10b0e 0x136c27d84fd0bfa 0x1d7c00184590d52 0x8a433c81a50e06))) (q (q (w 0x262460285f303d2 0x29dc52c87150dc2 0x58c34d869d133e 0x48430886170c3e) (w 0x1b5418a83130662 0x61c3de81630d36 0x230c05283311236 0x4845d8893b019a)) (q (w 0x202c471883b092e 0x3492052c61b128e 0x25c22180ef1c66 0x4160038982819b) (w 0x4a6012808f1039 0x54665081d719b1 0x186c48880a512c9 0xdcc1ba8426814b)))) (q (q (q (w 0x109c1fe842482a7 0x1e7c0c0881482b7 0x43c731418785f6 0x1aa42ee8a0c831b) (w 0x7ce3308e2e8327 0x7e609180e30f89 0x38f20fdc9830365 0x14da0fdc1fb01ae)) (q (w 0x4fc2148933021a 0x25e40848b3703be 0x1f140fc81fa821b 0x7e6330865b0246) (w 0x2d2c1098219044d 0x35c41a89831566 0x7e60fc87b701c6 0x7ee1aa8b37064d))) (q (q (w 0x24ca0fec6611379 0x17c43b18e55010e 0x33e2043c9a50652 0x38f4631808701d2) (w 0x394c41e408792f2 0x7ec194843f021a 0x7f409180870dca 0xa9417581f901f2)) (q (w 0x21e330865b1b96 0x165429c864d1aad 0x33e421284270852 0xb7406f80f1004a) (w 0x1d844fc802d1ab2 0x21c32d86610646 0x199c33081f3137a 0x878312))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(2,1982578),(5,1026919682631073927),(8,1026919682631073931),(10,981883686357368922),(12,657604719695413264),(13,3568508561317665567577734331429801237512658954),(14,1753174),(15,827042477460455760500823244872),(16,1117024661265236065),(19,12987070839973862924305),(20,114363102478471),(24,12215115830),(25,1094496220117393614),(26,227054453121055),(27,136901748514995),(28,7084261372217275154479),(31,747805852612901954708832616486),(32,932341891634380939),(34,4612208495362153349176),(47,9298240006267967332491),(48,297137347494716231541116469282),(50,1288165847232397326),(51,2398346971951317467174),(56,8412710712440176369806),(58,13577312604388663361575),(61,123615100291544634567647238),(64,8670811983992216232071),(66,67706930236360894685839503),(67,1094507213153034318),(78,32342123342444148541308942),(79,8707921672962785788108),(80,8892118868581959327883),(82,9298140915526728867899),(83,7084261361771176714298),(84,500915584819737903047902408737638804979746),(86,1058448728715944075),(90,873795096478441611),(91,16617317568851476198115683360619905053),(92,52174511276858908223245567086349860904),(93,37783396483989135304392752),(99,133605830647955),(100,950361788171845811),(101,8966135553199758074039),(102,1058459724167897247),(103,11142342353119804121105),(104,1058448728716075162),(105,4462655056206179551408873255616652),(106,37783101309046965024546833),(125,9150404803109803728950),(126,10588940058398791647246),(127,990912328102273183),(128,66499000698567076326113426),(129,1080966727188471920),(130,117661636976779),(131,864792845495992493),(133,12765709902292852555850),(137,14020966716625669070901),(138,9335174031210079281335),(145,1116993321895403617),(146,96768432914478),(147,1425454),(148,7637771797865002295350),(161,981871590655615111),(162,16376553667),(163,8412728724089973891266),(167,216198623455862798),(168,579424854020289055635369484460),(169,13893132430),(171,1094503366741385363),(172,4169319980766807187473),(173,113813212414094),(182,136901412487222),(188,4611978784841981575194),(192,216198623455862801),(194,8855419053355559501905),(195,623992508823179557690115751983),(196,1581239),(198,17833426938439130755080209),(199,1085468127255666827),(201,517286689366230118061172669833153459150879),(202,51684936361685581805379601),(203,4462605538603796465946735408185484),(204,601705055714292461339875098763),(210,282280554095039643588122443794),(211,842269899086766219),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(217,1116993323237687393),(218,14905419600110310195234),(219,873791246241448070),(220,873793445264703622),(221,873797843311214726),(228,107214464712872),(232,2089335797133173826439968242941962),(233,10846928735012546469894),(234,1058442681200550027),(236,792729753027199111),(239,9298167922280885215325),(240,819751350858530950),(243,1621361843598065703),(245,8855419042361449373723),(246,512565815771121345115649622159),(247,1058448728514699406),(250,4464621025927287545903),(253,936862534497353867),(259,163425616307353245215308726278),(260,109412398870107956041179215),(261,10994736881380184383498),(264,1058442131310518414),(267,10552519497144875737119),(272,129207985717422),(273,8634040110628264575147),(274,1053937981860438154),(278,120410953375926),(279,25942769225122153660684405521167855167062856146970),(280,1094498968359354550),(282,117658348617867),(284,129206173704365),(287,1067478468093370536),(289,102816619511955),(290,9298240006266692165771),(292,76171182140359338062487722),(293,138554573168781),(294,1058470171944280203),(296,129357461045743320324849679),(301,8634058125027579117706),(318,596756014607177867081553363110),(320,1085468127255675049),(321,1085463728604979342),(322,124808999657610),(323,8892357563211104788625),(324,8265006121920630620221),(326,1058466323049472139),(329,11585073225236054728730),(330,9150449852302700060736),(331,11289920815357093109778),(334,102816485187731),(335,1121529913046163637),(341,837769598330101906),(342,8080642294215360282803),(343,68916852234211894783967389),(344,1878051628255952970),(346,4549806655356813774617112663118893514687528970),(348,37782510941179012280967216),(350,8855270421928506237040),(351,517249969341432039186687935647780430217282),(352,102816753819818),(353,103916131229862),(354,8855446076609772716209),(356,113261912186958),(369,1116998272919207993),(370,968379483672363072),(375,1292566082363932698),(376,2434136757675242939008448914014232),(377,8117553796212875042955),(380,106692315775975040398090319),(381,9298212957725321977899),(391,68915929865478614002499726),(395,8966176086144348250251),(401,76171477315281164759916679),(415,4746638492149973699033488326787119),(416,70729798237272470224715911),(417,76171182131329593450250374),(418,1080992017566466123),(426,114363102224523),(427,307042076882487431396084695084),(431,68915671633582329186009230),(432,309519165554827392302383767566),(433,2031858),(434,58034047809302028981575737),(435,37222603098597377640259602120770150536),(436,80273610948675),(445,8080610766818475344011),(446,14497112150),(447,14499591248083033849922),(450,3357676757270472679438),(459,98967590600819),(460,12322888959833724805134),(461,16617114724944771795730637837180223498),(462,842270998598467723),(466,113263121064070),(467,7896143326083192258754),(474,1843382),(475,972895731106586825),(476,157792602693688),(479,1094495120404390089),(481,837755300987322429),(482,8633923006042299809964),(483,23689682958),(485,8855364983771751915550),(486,986402681496264843),(489,2535581007247792759327058047754287),(491,12175328519691929477130),(502,981897982156300426),(503,8634062630277010899082),(504,1053962173263995018),(505,111225344855151933546684487),(507,517249969260297448407461202620828797698114),(508,1288149352678916127),(509,1855545175393804336),(512,129207784546474),(517,932341339932188702),(518,1058459725644046478),(540,13577312604387119996945),(542,986395533261389980),(543,8892357580805304344770),(545,113812541137055),(546,1085485721589465289),(557,1058466323049865370),(566,981902380739747986),(568,1089990970819895442),(569,1089990970954113170),(570,12987070839973862924367),(571,34458075608697675058839570),(572,2031845),(573,129204093018158),(575,227055258525727),(576,1585329197751697425),(577,111225787599529899735916561),(579,981904030141407378),(583,76473745663674068514472104),(584,16107069552),(586,936862535571259531),(588,1288129559589732366),(596,123314123386405015691821122),(598,581900129672843494267743715462),(601,1117015863091470423),(605,8412728726839155589314),(607,8412692696941886718105),(608,68917073748282960992985282),(611,3481903),(613,616563056342643179739883389062),(614,1026942225639678146),(615,75263897277148533567504540),(620,1117024663413121121),(622,111225787599529900205940815),(627,16912449651),(630,8670960626972128403595),(641,14362787895),(644,8412728729038447247554),(645,1058469622188753101),(648,9335079443522806939842),(650,76472970792326687528386754),(653,8412728729037172129949),(654,68917073748281861346967709),(655,157235464626193),(656,106394327572149126222700598),(657,129207314636939),(659,4169319980766740209695),(660,1080987069696835665),(661,3023201),(662,37783101309053562094321711),(669,7707909931336695836263705259753531),(670,65289927304997659861041304),(671,73449401725068867697614982),(675,111232981865750740874043440),(676,8855202846491604951089),(677,15101067328),(678,1982691),(679,125903880405126),(688,1135036313881665675),(691,8965959894120512479403),(693,1094498968694874259),(699,470970237928200221631537325737655631298570),(700,37782916774043986845720624),(701,13282196222757367775272),(704,131957033337000),(706,123315045737123898500644930),(710,11142342363015744405542),(712,8634067138824709456011),(713,9298240005718076661856),(718,1080982120350957680),(724,601709588411321238805166506118),(726,96218878451851),(727,176477723648031),(728,113813010571345),(729,13960339651),(730,14497276099),(732,2842945),(734,16913408124),(735,1135039063399170220),(738,100617126535303),(739,13578388967448719925321),(743,1085487920612253835),(744,614091710621479301175191879814),(746,8597124086889448800398),(748,1058466322915647623),(764,27808651527886044909617183),(765,1982567),(770,614076899472173896322188918918),(772,34156139337725794375401519),(773,1135043461982617780),(774,8412692695292820635790),(777,2031809),(784,15053083658781287170102),(786,1058470171138973835),(787,990912328505090187),(788,1873559573903409231),(790,7158124924002987294769),(792,264946977058590268120166260767),(793,1058466873409683663),(800,117570471193471488694116358),(808,11584848044703789326362),(809,4169256925423617753102),(810,9039899997201130422428),(811,1022419930287661190),(821,1634868793652772943),(823,279807093454510086037289779217),(824,963884133267914886),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,2031798),(830,71032804635591001771622539),(831,3514655),(832,3547451),(833,37782916774058281973399612),(834,1855545173246181423),(835,3350797),(836,3481873),(837,3514641),(838,2398324453952106733582),(839,100615582728278),(840,3547417),(842,3416349),(843,175934544551984),(844,594278926414552331282430550159),(848,9335147005211651268781),(849,3547423),(850,2150183021712667094620374800023562),(851,614054529363309102598229131288),(852,12765561280206010277919),(853,3187015),(854,6862958997828122402962),(855,102816485294234),(856,3186987),(858,14647165200672710262850),(859,454634856505781752285016908601761049657410),(860,1058449279075737739),(861,72846193301955953345216706),(862,16644915306),(864,13577312604388730609711),(866,34155991687194967395319822),(867,7896143326083057836171),(868,76170591763467142023053466),(870,34155069282443883503108113),(871,3383607),(872,932341891634380959),(873,3514715),(874,3416379),(876,12215091228),(877,3121467),(878,806213056735731741),(879,80273610948709),(882,1094478076094898315),(885,4169432579004432842800),(887,747788326878469900157426458666),(889,711649014735487006),(890,80273610948710),(891,15052993570294320398402),(892,37783211944481458322112560),(893,1080944184179867760),(894,209463072481311),(896,702641815480746012),(898,34156139369251542462447686),(900,3481935),(901,8855446079355061403737),(903,37783101309053562094215197),(904,9297807599670978142223),(905,3383639),(908,101167352135719),(911,986403780672577675),(913,1116972981198831736),(916,3579078226249758760989),(918,1099011914909311159),(919,1418702609883824188),(921,932356185285451857),(922,14362787926),(923,3383655),(924,8855364996965891448886),(927,93469629595694),(928,34156139382775536758947882),(929,3416427),(930,111527207249060129654824974),(931,1103514964244193426),(933,13614057440757258764296),(934,941305654608650266),(935,1053922586415644778),(938,202866405638224),(939,1013430327111753930),(942,297140974714950986839901093940),(944,1917155),(946,6973225079970122293279),(948,8966135553199758000274),(949,12483764403),(951,9298239982621621100591),(952,977334450822307866),(955,193528878342224),(956,4422025845073779622935226843930641),(959,37783211994004011390222362),(960,133605831155925),(967,96218677100593),(978,1139531116342124698),(983,414381199000559647),(989,810742502202212376),(991,8634085150470546735193),(998,7158178969948368552070),(1016,4169319980767075622929),(1017,1080992017566744744),(1035,581900130890490747562029564038),(1036,1288072926217846801),(1038,819735405792378934),(1040,837749804301860922),(1042,864771402066083904),(1043,4169450593402942357552),(1044,37783101313550564651917360),(1045,927821796849270862),(1046,28789956634),(1047,1117010367413059752),(1049,981864992377716826),(1050,1008886590141939808),(1051,842270998598623371),(1052,133605831188693),(1054,133605831123122),(1055,123314123386405014953541657),(1056,2951834876848101343246),(1058,2914918868503522131982),(1059,9298167939323516395550),(1060,70730204196260227071967433),(1062,1292583126337929242),(1064,1135006073687965820),(1066,1026942225639629000),(1067,1094495119531794579),(1069,8744783628215627874498),(1070,4169432588352093806640),(1071,562982392370028573),(1072,6825804271210400849968),(1073,13577348635934461657136),(1074,1121529913046376658),(1075,936862535235281035),(1076,1058463574136578253),(1077,1121529913046393045),(1078,194068164837424),(1079,355825057190502431),(1080,564568668072129022462250311874),(1081,11806479219254303875119),(1087,4612122917624391098399),(1095,41875550200192757538652387005262323742),(1102,7896044216647773003834),(1120,1032515439619671655611281924127),(1132,710651029405472784137509625887),(1135,123617277192009961460531234),(1136,4612172457219889520669),(1149,136353804828750),(1160,14631485530),(1161,176482018385934),(1165,14362574876),(1168,12765583798204147130397),(1197,136353804664890),(1213,1094495120471548102),(1214,8264925050529462878257),(1215,864786795631353905),(1216,12322934001327489499206),(1218,16644964464),(1219,8929210537655454359691),(1220,1441220604597854264),(1221,436897547735523354),(1222,113813011112078),(1223,2031830),(1224,15033376864),(1225,932357836364963985),(1226,3383611),(1227,792729753027223687),(1229,1094495670428688586),(1230,3547457),(1231,3383583),(1232,986406528176349339),(1233,21542199322),(1234,12617998483),(1235,3383599),(1236,1085496714557874315),(1237,157236270161951),(1238,11806425149669825175577),(1239,157784281153584),(1240,292766964349394970),(1242,1080963973643624487),(1244,8264979067335235330075),(1245,6420237140058287759494),(1246,16644833376),(1247,118211460325511),(1248,11584825526706189361181),(1249,157784281120816),(1250,279803768724178326555627741209),(1251,1080943082252017745),(1252,8855148803293056737310),(1253,981886980193509403),(1254,1058449279075868826),(1255,11843372707404541820988),(1256,2072758),(1257,94904624852840169098043423),(1258,1026940026280878283),(1260,1508768004556062768),(1261,8412670175645416308881),(1262,68916594069877852527411339),(1263,1058448728514674830),(1264,11142297321521979711530),(1265,1441214007528063023),(1266,13356005721448724906026),(1267,810742502202245148),(1268,8855419025868775497821),(1269,211692274780987406),(1270,16644522042),(1271,136355549724784),(1272,12482961466),(1273,1585329197751664657),(1274,136352327458880),(1275,31738103154494604124217358),(1276,16644571200),(1277,16980115520),(1280,1288079525166702606),(1281,932356186829086859),(1282,11142315338119512449038),(1283,8965991420966902775942),(1284,14630723674),(1285,10588723865274370416666),(1287,1062978716488294539),(1288,15705227370),(1289,837771247731761298),(1290,2398346977998698528794),(1291,7490080713748104462364),(1292,131957033336999),(1293,216198623187427342),(1295,292766964349394958),(1296,6899902034916351762566),(1297,3121505),(1298,122406174417886809864421391),(1300,14020088505352482938909),(1301,3514721),(1302,2892097),(1303,176478126571600),(1306,9298240006266356580493),(1307,157786428899408),(1310,3383643),(1311,1058470171273437386),(1312,8966104026902922125513),(1313,2580767),(1314,1134987379708313724),(1315,14765744323),(1316,8855491084563197567006),(1317,138555109851260),(1318,101716503879814),(1319,3547439),(1321,138552827887740),(1322,282280555164973319511150526504),(1323,2892119),(1324,3416445),(1325,14315123807345938333762),(1327,16309330098),(1328,103366643826827),(1330,8670811988390934077609),(1333,123157516910679),(1334,968380584526340234),(1335,1139547611231699122),(1336,2398346971951317434382),(1337,3383631),(1338,61357154746502835734175814),(1339,3416411),(1340,968388282987126926),(1342,279805582076014260352239001617),(1343,3579060207453001211918),(1344,62871780463815627174445190),(1345,117661167575174),(1346,990912328639307915),(1347,124806851977354),(1348,1134992872366907451),(1349,837755299443515453),(1350,1094477525197996179),(1351,292764765326139406),(1352,9298140900131283918875),(1355,932347939015483531),(1356,1982678),(1357,837756402579324955),(1358,69291121041790809157195973726378098714),(1359,3481969),(1360,1135030266030686301),(1361,129206173802669),(1362,1135039063399211180),(1363,1080987070167130256),(1364,3383659),(1365,309519165923789295375412863002),(1366,1441187618644942865),(1367,95662813470735),(1368,102816753819802),(1369,1094477526070542490),(1371,11142315338119445266446),(1372,2398346971951317467150),(1374,114363101986951),(1375,4612231007314721120316),(1376,8633913992245169733770),(1378,9150422825756194070571),(1379,990912328639144095),(1382,1715904447336824858),(1383,129207784136843),(1384,1711498158918238268),(1385,1058466322848465038),(1386,129207784038539),(1387,1139543212648317098),(1388,1058448728581857422),(1389,1661890389269217327),(1390,3357600188380226125855),(1391,10551947481162623344671),(1392,3481963),(1393,103915594293390),(1394,96218677321870),(1395,14698438810),(1396,96722920790031222950076475),(1397,1080943079768596527),(1398,14020088508102268911676),(1399,123708951281806),(1400,1094495120404332698),(1401,13577366650333239574576),(1402,14161338506),(1403,120960977551507),(1404,37783101295536166142435376),(1405,7084252354570109820987),(1407,12483739706),(1408,4169432588351825379376),(1409,1116998273120706712),(1410,7084387452663326171179),(1412,1085491219147604166),(1413,1032515441575152628214060523546),(1414,1094498968963555482),(1415,6715263390866586460175),(1416,1121529911972389045),(1417,1914091971287842864),(1418,436899747295649818),(1420,120410617782426),(1421,1094498968359362743),(1422,132503030833198),(1423,8634067138824709456076),(1425,986391685037965471),(1426,13356005721448725102666),(1428,71032730812578761746538634),(1429,414381198463688735),(1430,1094498968963309715),(1431,14631223386),(1432,157234122448925),(1434,12765709902292852490266),(1435,114363102093451),(1436,3579082731499056414794),(1437,1099011912359174291),(1438,13577312604388663763017),(1439,1589814654229102662),(1440,3579064711052628934726),(1441,8965959894120512471208),(1444,61057026490673648194666635),(1445,8966176068551893532811),(1446,932325396946477102),(1447,4612122915974116999197),(1448,8855139796093801996316),(1449,601707171482019217629267410998),(1450,103366643761299),(1454,15704965226),(1455,130306826453197),(1456,1121529913046130869),(1457,37783101309056311880015901),(1459,932356186828955787),(1462,73450914385104509913620614),(1463,190771777732688),(1464,23689682970),(1467,68008497531913405362946182),(1468,118761685926023),(1469,118211393175687),(1470,37783101309060161311834191),(1471,7969961829224957935810),(1472,1585329197751697487),(1473,111225344855148633803726895),(1475,11142189240628413808657),(1476,8670987639222433071242),(1477,828762948696916136),(1478,6715317473095985897526),(1481,4612172460518827057181),(1483,9298276039463033012434),(1484,7674777879852000264246),(1485,113808983597131),(1486,1121529911972372658),(1487,3579082725451138416654),(1490,4169319985712931749905),(1491,227058747957274),(1492,1288079523287638030),(1493,968388282986668167),(1495,309519165923766794971811274812),(1496,4612122917624860860447),(1498,7896143326083259367563),(1500,292766964886265882),(1501,37782510941183410327478320),(1502,9298240006267967611082),(1503,76171182131347190535807180),(1504,7158129430352400441490),(1505,136354073329754),(1506,8412701700842472407194),(1507,1711489362825216060),(1508,76169411027718040785748122),(1511,12765628834750780817487),(1512,8929206035155875692742),(1513,7895909108658951888924),(1514,3579082724898160984081),(1516,1585329197751664719),(1517,216198623187427345),(1518,4612208489316651565116),(1520,29058392078),(1521,8966104026352293486731),(1522,7969961822627082592394),(1523,1135043461982617789),(1524,1585335794821431325),(1525,436899746758778906),(1527,1974454),(1528,777500098112323837167787278395),(1529,12214730806),(1530,1116992773347090489),(1531,76171182131326297667141807),(1532,932341341543014539),(1533,1094477526137757862),(1535,8412710713539151020189),(1536,9187505488733838868674),(1537,12987070831177098764368),(1538,1441220604597854256),(1539,8265109724507162263708),(1540,9298023808193931870364),(1541,827009236169938983353821290570),(1543,1585320400987488281),(1545,1558361475654434842),(1548,7489814993673575350352),(1549,292766964282286097),(1550,8966176069101918019757),(1551,8265109706362737213536),(1552,37782510945688660229046298),(1554,1094478076094898330),(1555,1103511116020621519),(1556,8966135536155247419546),(1557,106664641511558),(1558,8412701696994047139994),(1561,123616834470152191827386402),(1563,8966135548799832473746),(1564,4746623653796788394650044915073158),(1565,1094498968963571890),(1566,1094498968963571893),(1568,73450582456316567458594962),(1569,7158124910807975280774),(1570,67707557569739948162424879),(1571,1135039063399309484),(1572,118208171425816),(1573,68916852324294334302339214),(1574,11031603344631304355874),(1576,936862535705018507),(1577,76171182131347188388020378),(1578,56523849801464234482458638),(1579,11806479192865622056977),(1580,932325396946477086),(1581,117659959230603),(1582,7158165463547197513866),(1583,1008906378531954727),(1584,623992812456861762415530049690),(1585,134156727246986),(1586,12885614656),(1587,14362869824),(1588,16107880560),(1589,711647911263723535),(1591,105565330923584),(1592,12886392896),(1593,13825917006),(1594,15033876576),(1596,16107618416),(1598,1876150),(1599,842268248410013742),(1600,14362787943),(1601,1753270),(1602,7600896314770914394139),(1603,8855274911783164182555),(1604,119861130215514),(1606,12215107614),(1608,16912924796),(1610,13825138766),(1611,123159664451680),(1612,1121530461661241528),(1613,7600923336362504347663),(1614,837768498281513018),(1615,986391134678106271),(1619,7158183480145401471149),(1620,864790096045736000),(1621,9298276039463032791218),(1622,5132051337498636936644635561001099),(1624,995415378779332754),(1625,6862977020473640075402),(1626,842269349196808334),(1628,1134992874514653275),(1629,4169432588352093814832),(1630,828762948696866863),(1631,16912449657),(1632,12322906976431257542726),(1633,12322906976431257542670),(1634,986391685037899935),(1635,1135026963334570077),(1637,833262699832221838),(1638,1058470170803527855),(1640,65289927304997658451706002),(1641,1058466873409249419),(1642,932341341542989959),(1643,9298276039463032750258),(1645,10604142622),(1649,14362591262),(1650,990912328639144093),(1651,15369650290),(1652,1002758937318736161087940681743),(1654,255041945181199821217651351566),(1656,1058466322915647630),(1658,1013423729169260689),(1659,131953610063959),(1660,1117015867252736089),(1661,8080547694432385982598),(1662,9298212923638247186507),(1663,7896134288640320413774),(1665,16913465468),(1667,579421832738865784024302960774),(1669,9298167934925336166493),(1671,7600878300365559554063),(1672,837756402579759239),(1674,71032804604059206437519502),(1677,37783101309056312685486140),(1680,100065759387672),(1681,58639691477383589835980938),(1682,7158160955549053730954),(1684,1080969473349263407),(1685,114363102257287),(1686,9298240006267967209642),(1688,1116991675178483832),(1689,1058463574068936843),(1690,9298023757610624966720),(1691,981871590655615114),(1693,1058460275534192779),(1695,124806650757288),(1696,8412557571359201657000),(1697,8412526040113757872262),(1699,1099011914909573335),(1700,1094495120471548039),(1703,1058466323049701515),(1704,1085463728873414798),(1706,6899906541816393212043),(1707,1094478076094898346),(1708,1094477526137757831),(1712,842269349196734606),(1713,1657454962584387632),(1714,9298240006267967250602),(1716,16644292638),(1717,66195846802871445708161179),(1718,1121521114201645228),(1719,1094495120404078731),(1720,846779546028318867),(1721,1026919682631098536),(1723,927840490828922958),(1724,100065357152390),(1725,14630674522),(1726,981870484633411611),(1728,12483190842),(1729,824254950418817166),(1730,8265123242997524987979),(1731,16644497567),(1732,15704416362),(1734,3948017612972643278879),(1735,80273610948663),(1736,1982551),(1737,1982519),(1739,12215058456),(1741,1491059),(1742,1008905284121591904),(1743,136354475171936),(1744,711654509138894875),(1746,27505239328232134907518990),(1747,98967590600806),(1754,8966176086144348250259),(1755,9298253512116429856951),(1756,129205167054983),(1757,1441214007528095791),(1758,1441187618913443865),(1759,16644276252),(1760,8265069139324829949967),(1761,2914842299064660647967),(1762,157235464757279),(1763,292764765259030545),(1764,873798944500736138),(1765,138555110088899),(1768,1445717610041507888),(1769,1288055334031802385),(1770,936862535503716491),(1771,2914878330610391531537),(1774,1062978719373934731),(1775,7158165463545855164550),(1777,1094498968963342483),(1778,9298140877039728304144),(1781,96723363809133160428929071),(1783,34155733486838174628380719),(1784,12214992912),(1785,12885426231),(1787,16913186940),(1788,9664389136),(1789,9298239962829606887517),(1790,15033172055),(1791,11584825526706659303450),(1794,8707655931444491026493),(1795,9150639005139001606187),(1796,824242853710446622),(1799,8855491110951476633678),(1800,1445717609303212111),(1802,9298212975316300472413),(1805,1288061931101593614),(1807,73450656238788712510881960),(1809,8855491099955487432747),(1810,7600896314764337471503),(1811,136351925583930),(1813,7158178974346951868550),(1815,16644685902),(1816,16242032718),(1818,12885844032),(1820,136353804714048),(1821,1288116365316374587),(1822,623996742166607659126263726214),(1823,9298086840441269624910),(1824,157233317142545),(1825,1058466873409659027),(1826,9298122867041077305433),(1827,16644784218),(1829,684603224963620951),(1830,83569393999959),(1831,9298240005716868702286),(1832,940910601039015841510602686524),(1835,1585335794821455960),(1837,8412701696994047139979),(1839,11585118260681968443421),(1840,9298276039463033053394),(1845,873792346357055622),(1849,842258351797813276),(1850,1058460275534078091),(1853,71032730817082911062605962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36dc271864f1849 0xfc43b08b1b0bd6 0x4366ac8007054a 0xd341a48d6d0cd9) (w 0x16546ab83271a6e 0x109c0868ad30ed2 0x3c4075802502b6 0x35640048007054a)) (q (w 0xb4577410d805a 0xd7c1e2410d821a 0x18dc303864f1606 0x1d8415285eb1b6e) (w 0x7e60c4890303e7 0x8ec6bb82ff1c5d 0x4245598c251562 0x278c370899f02c6))) (q (q (w 0x1ffc0fc89df024e 0x356416e80df01d6 0x62445b8909004a 0x30741a487d883f3) (w 0x2f944878cff169e 0xc0432c88ff1aee 0x38bc33182f70c76 0xb74016800d000e)) (q (w 0x7e40ed88b71ab2 0x21c0c48025021a 0x17ac31b8e2e83f3 0x9408681f90ec2) (w 0x21c15281891ab2 0x20dc63181b8821b 0x38bc17b86371a86 0x234408682a5149a)))) (q (q (q (w 0x26920fcc1f11206 0x49a0fec2430476 0x1b846dd835b0c5a 0x4dc3ff8163133e) (w 0x90c193882b0212 0x62445b88d1054a 0x49c13880668427 0xca410981ff0ace)) (q (w 0x62445b8909021a 0x7e604381f90396 0x89e53089a51055 0x7e608682a503f2) (w 0x8de41580e911f5 0x8dc10f805103e5 0x8ec6bb82fd05fe 0x89c19482c70426))) (q (q (w 0x240c48481f917f6 0x43404382a50312 0x22f427c8bea83e7 0x1a6c58588cd0cba) (w 0x1fe445d87d302c6 0x36ec4f4853683f3 0x2d42258127188a 0x4c1ad82670a92)) (q (w 0x1b8402780550852 0x13e429b42138e4a 0x28ac40a865d100a 0x89e37186e91616) (w 0x36ec13380b5024d 0x39cc401822706b6 0x84c4cf8163101e 0x1b941948013054a))))) (q (q (q (q (w 0x4dc09681090852 0x4dc09f81f9027e 0x1b941948109025a 0x7e615281fb0852) (w 0x19c43b084a31635 0x2d2c0288059084e 0x36da0fcc1f91566 0x7ee15285eb0c9e)) (q (w 0x6ac0d783771635 0x2fea109cd57134a 0x7ee58d81fb15ea 0x182c3318167111d) (w 0x19fc05583a70712 0x1a404c82590d86 0x8946da85950ce2 0x2fec2b381cb024e))) (q (q (w 0x39414283790652 0x7f412181ff0be2 0x6bc63182cb0c9e 0x2ae0fc821303f6) (w 0x19c41d3844b0131 0x8961bc82250b2a 0x267c370835913e9 0x8941af806900ca)) (q (w 0x18dc305866d0712 0x193c05582dd05ae 0x90c07281fd0596 0xa140d7801d18c6) (w 0x84c19481fb0aae 0x62408681f303f2 0x21e54c8065810e 0x2541d183d9084d)))) (q (q (q (w 0x43601b82da8157 0x8fa0edc1db05fe 0x119407a41f38ab6 0x219c54041f988d6) (w 0x8960078c6283f7 0x17a2113c0df1c11 0x4c05a42378bfe 0x28610780a0816b)) (q (w 0x1642109c6e50425 0x16d45bf423f950a 0x2ed42d983a68517 0x7260e4830e8533) (w 0x7ea163c1a30d49 0x25c61c41fb800e 0x66600981988597 0x19ba175c5550aed))) (q (q (w 0x188c091430f84e6 0xd36009867c8247 0x5920ccc00f0331 0xdce035826f135e) (w 0x6021c9c4c91a91 0x2540ec418184de 0x99c368812683b3 0xd2c1a38d3e874f)) (q (w 0xd2e09f839c868f 0x2eaa07ec0fd02cd 0x216c211439d93b6 0x43c17743bb931a) (w 0x1c4440a43c19c36 0x259442f880a878b 0x217c40043d58fca 0xf5430d87db1246)))))) (q (q (q (q (q (w 0xfd630a893a87ab 0x1e521fec0a513e1 0x186c37a441d82e2 0x114630d8038889f) (w 0x1ed222ac76b0bd9 0x14dc2578e4509ee 0x6e222cc4970a72 0x2802233c0f101d2)) (q (w 0x22ba237c33111b2 0x49a242c7a905da 0xae43fc44a19ac2 0x12c640187f7102a) (w 0x25944588a7d1199 0xaa42f744b989ee 0x13c0a544d188d2 0x13ee67e89348297))) (q (q (w 0x1df227ec0790941 0x13fe3fc880f04f2 0x7dc5fd44b18962 0x20122a4c1d714ca) (w 0x13dc48745779b82 0x203c03c89088afb 0x1f4419e88b08aff 0x52c0af45919512)) (q (w 0x15f447e414b808e 0x7b60f682648afb 0x17342e4842f1c9d 0x15e619885788b2b) (w 0x7ce2cb81f30b3d 0x31722cbc3e71cb5 0x10bc45b428d851a 0xfac5f145b5918e)))) (q (q (q (w 0xa34356859a8b77 0x6fc0de82ab0b7e 0x17b42c08a19018a 0x1b2423084930c7a) (w 0xde42ab8bff071e 0x2bc2062c3e5177a 0x166c01483551cd6 0x314204840510d2)) (q (w 0xa61f28bbd06f2 0x17ba062c42f1155 0x13a461580bf035e 0x266c2328b7907d6) (w 0x2424676895e851b 0x14e421685848813 0xa1433d442d8a6a 0x1d8414683df1802))) (q (q (w 0x42418982911876 0x25244cd84e900ae 0x3522249c46511ca 0xa140d6867b1802) (w 0x2bc458c83eb0182 0x1d8414883130212 0x191c2f885e90bda 0x2524232849309e2)) (q (w 0x124e52c86d511ca 0xcc46dd80350dc1 0x10c11482c68b03 0xb1a021c3130622) (w 0x204a001c1a50006 0x3bc0d2c7a305da 0xeb411742c781c6 0x10fc24a8444845f))))) (q (q (q (q (w 0x1b6c18a4311873e 0x198c6b443ad8c92 0x15c44ec8398892b 0x230c43188ca8733) (w 0x185447245bf918e 0x22dc21985be8ba7 0x1f422dfc8c70f0e 0x35f444f81111b42)) (q (w 0x13f603484fc8223 0x10e22eec6170039 0x9c42e545e38866 0x91c11e8d568bcf) (w 0x14dc1178534847b 0x1b84392835b06b2 0xcbc34d899f0d2a 0x91e5788032845f))) (q (q (w 0x17ce3f681710f39 0x17322fec62b03cd 0xece1d883b30e96 0x2d02303c56500c1) (w 0x13c4240462b885e 0x1cbc18a462d9456 0x18e633089f88c5f 0x31ba325ca0701a1)) (q (w 0x14c412864d81d2 0x319445c802515e2 0x2fc412466f9186 0x19be012866f009e) (w 0x94412864d1185 0x13c5a58c708c9b 0x231c25c84808cfb 0x198c3308659117a)))) (q (q (q (w 0x5a44cf872513f2 0x1e1c33e88950242 0x22c03e88b70ff2 0x19bc45d8069011e) (w 0x19463841698c9a 0x231c1878121112a 0x5a4093866f1176 0x152c45e86390f0e)) (q (w 0x26ec029859b0b42 0x1fe40b480250132 0x1fc3264169881e 0x624633416982d2) (w 0x34445ff86328973 0x18e61c48d1508c2 0xcf64b2833d0fc9 0x203a043c40f010d))) (q (q (w 0x432326c79900d6 0x2eec00a467d85ba 0x198432c8bbf10a2 0x327469f838d095e) (w 0x12e40058d9d0f76 0x21c5608cb3003a 0x7741318267000e 0x348c0ce4015812a)) (q (w 0x62400a81f71b06 0x98c0038009001a 0x34aa00ac09503ba 0x98c0c4828f015e) (w 0x2be0ee81bf012a 0x62405782830339 0x348c04a81dd1966 0x24006801505ee))))))) (q (q (q (q (q (q (w 0x5606f8087000e 0x2592057c3fd0039 0x251c49d88a707a6 0x284430d826391c6) (w 0x2921fec01d18d2 0xe2349c1610cb2 0x33c431c833113b6 0x1a4c32c83fd12ca)) (q (w 0x340c485c11292 0x58430d8d910972 0x742988015024e 0x16bc4c443fd810e) (w 0x16be0128abc8a63 0x392a2e0ce4d0a71 0x18e6078801d01be 0x1cc44b2899d18ad))) (q (q (w 0x229c31c85390cb2 0x18e633089c70f2a 0x18e4349c0f1010d 0x186c078801c8c73) (w 0x99c70246398c72 0x202a34ac35d06b2 0x186c45383fd01d6 0x19840788c69003a)) (q (w 0x20e31c86930106 0x5633180f10029 0x20c49d80f1192d 0x20e00a81270cc6) (w 0x20e04180f10971 0x22f43c389f3118d 0xd06003834087fb 0x12e61f483550b35)))) (q (q (q (w 0x18e606180bf08b5 0x1a4e003808f1441 0x16440938267194d 0xd646f5835d0652) (w 0x15145968d908d3b 0x2bdc1e48a17164a 0x395c29a87dd09e2 0x1ba45548a2b17b2)) (q (w 0x1fbc3eb869d0dc2 0x279c3f481890fa6 0xc0417b82ff17a6 0x1516330849705ba) (w 0x1a9615285fb0fc9 0xc9c0df82191715 0x1a9433286591792 0x10bc59b87d88d4b))) (q (q (w 0x39cc0ef8beb0852 0x1f7c32c86a50212 0x1a9633087e90cc6 0x1f6c1a88b111b21) (w 0x2bd407481fd134a 0x43401586a50e02 0x246a0fec6590cca 0x1a1409346a581d2)) (q (w 0xb641898265132a 0x2d409346858522 0xd6c6dd8267016b 0x2f4c55085348d5b) (w 0x1f2406d80ef19f6 0x1ba44cf8a2b02c6 0x1a1416d86ad0dc2 0x1f5c3808055009e))))) (q (q (q (q (w 0x19843f486630fbe 0x1f4433287d30b22 0x424352865903fa 0x1a140758d108d0b) (w 0x22c093468583fa 0x1b5e077891a8d5b 0xae43f38c610fb9 0x1dec5a8827901aa)) (q (w 0x19843f486630fbe 0x19943e986590fde 0x1f642c081268db7 0x14436d807f00fa) (w 0x1fbc33087e900a6 0x1b6e33287d30cb2 0x14b456e878f024d 0x1b243f387dd1542))) (q (q (w 0x16c12580630b36 0x16443f786610fd2 0x1b5c3e486db0cb2 0x1a1433186650fa6) (w 0x17ea031c1fd0fa2 0x443f2876116c2 0x1f8c6c185ad043a 0x1a1436b87c90db6)) (q (w 0x1f72125c1fd0fa2 0x160456e87d91896 0x18c125812704e2 0x19843f487d70fc6) (w 0x1b6c32c85910fde 0x19943e986d70f92 0x18e0fe87d10d0a 0xf4c2c08add142d)))) (q (q (q (w 0x1fa43ea87e104e2 0x19642c887ef0cc2 0x1f7c3e981fd0fa2 0x1b5c3e486630cca) (w 0x246c2328b108497 0x1f9456e85fb0fba 0x16b4130801104ce 0x16412581271b06)) (q (w 0x19642c887e300c6 0x1f4c36b87c90db6 0x7f43e886850cca 0xfac31684ea80c7) (w 0x30143f387dd0dd2 0x2d4413c80d515ba 0x19843f480630ef6 0x1f4432c85910fde))) (q (q (w 0x1f7c3e9868503fa 0x1b5c3e486630cca 0x3c414883d480c7 0x160409381dd05b6) (w 0x18c38080830fb2 0x1f4435286d70f92 0x1fbc33087e903fa 0x18e33287d30cb2)) (q (w 0x1b620fecd930f9d 0xa845ce406380c6 0x186439a87eb08d2 0x2f4a125c7cf0c3e) (w 0x198c3ef8bd901da 0x2732150c6610fd2 0x2f221eac0d11812 0x1f5c6c9824b140e)))))) (q (q (q (q (q (w 0x243e786650cb2 0x2d445d587d88013 0x92e3f48429085e 0x11a666384651a15) (w 0x160613382710249 0x49c3e881a70ef5 0x37ac4c4826704f2 0x1fbc33087e906ba)) (q (w 0xb7433287d30cb2 0x37545a841a780c6 0x2e0429b87d90852 0x1f7c0d386e91456) (w 0x18b633087e90cc6 0x2e0429b87330fb1 0x279c34e86e91456 0x19643eb82f705fe))) (q (q (w 0x19843f486630fbe 0x18c16e86650fa6 0x7c4042835e8d0b 0x198c3f189e7060e) (w 0x1b62042c0630cca 0xbdc36c46858d0a 0x1dea364c0630d4b 0x7644cb87d902b2)) (q (w 0x19843f4830903ee 0x18c16e86650fa6 0x1f64708869c82b3 0x1f5c17f808313ce) (w 0x1fa433187df0cb2 0xb7433287d30cc2 0x16c43ec41d980c6 0x1ba45158b810a6e)))) (q (q (q (w 0x56418389e70d3a 0x1f7c32c87d703b2 0xb743e986610fd2 0x199433186c900c6) (w 0x1f9a0acc6850f92 0x2a8c52c81f795da 0x1a746b886e30652 0x1fbc33087e90fae)) (q (w 0x18c16e87d30cb2 0x18b40ac87010cca 0x2cec17f81fc860f 0x1c04183835113ce) (w 0x199432c86c902b2 0x56631680630c6e 0xca41a88aa303ed 0x1a412a81ff16aa))) (q (q (w 0x28ac29b84290846 0x1b8c37489a714b2 0x37bc4f187d90dc2 0x19643f786630fbe) (w 0x1f4c138806305ba 0x1fa40ac81270cca 0x76436c41fd8cc2 0x18b40fe870103b3)) (q (w 0x269c4f087e483fb 0x1f3c3d089ad0dc2 0xb0417b830303fe 0x564093827103fa) (w 0x19943e986610fd2 0x954093415980c6 0x108c0ff80690112 0x10a45a885c30b36))))) (q (q (q (q (w 0x14dc3f385a10fb2 0x28ac57686491702 0x1b8c37489a714b2 0x198c3ef83590dc2) (w 0xb743f786610fd2 0x19943e9859100c6 0x13aa0acc65902b2 0x1964663816b82d6)) (q (w 0x56427886630fbe 0x267c27e816483fb 0x2c3ec869d0dc2 0x1f8c17b82ff0106) (w 0x19943e986610fae 0x1c04084806305ba 0x2bdc0fe81410f92 0x1f7c32c8cc709d6))) (q (q (w 0x1b640ac84f10cc6 0x1f244d181a68283 0x331c27581090272 0x13c433187df0cb2) (w 0x168441341fd82b2 0xc540ff859b04ab 0x13ac08485910fa2 0x2d440ac84f1198e)) (q (w 0x120c3f386e1132a 0x9e41ae86e7153e 0x19943e9806305ba 0x5043bd86590fde) (w 0x1fa433187df03fa 0x20c3ec42c18cc2 0x3fc3e488190db2 0xd74370899f0582)))) (q (q (q (w 0x1c040a0877b04f2 0x13ac57b810903fa 0x1f7c0ac84f1198e 0x196433087e90cc6) (w 0x18c16e86650fa6 0x1f6404386d881ff 0xd7c0f889e6810f 0x49c36481419ac2)) (q (w 0x21043bd806900f2 0x138c5bc8087174a 0x19843f487e30286 0x1f241e480630c76) (w 0x2a84610415981fe 0x564380813d0fba 0x19643f786630fbe 0x56607f80570792))) (q (q (w 0x1c040f8c24b010d 0x15c0ac842f017e 0x19843f486630fbe 0x10bc0f8415981fe) (w 0x19843f486630fbe 0x20c1568b7883e3 0x2f2431d87d9010e 0x56432c80631562)) (q (w 0x50409340878cca 0x21043bd806900f2 0x1f8c0f88087174a 0x2ac43e480ff0792) (w 0x19843f4806302b2 0x21c55081d8810f 0x56455886590cc6 0x1a4665408780c6)))))))) (q (q (q (q (q (q (q (w 0x594133812713ce 0x1a8c1ae8deb0d3a 0x196433087d7133a 0x18c16e86650fa6) (w 0x32d45d386e08283 0x7fc4f241d98d3a 0xd441ea83250fce 0x19843f487d703b2)) (q (w 0x19943e986590fde 0x1d2407f83c905ba 0x18c0ac8ab10282 0xa8c00441d98f92) (w 0x1e43ec83e70e02 0x278c370899f02ca 0x2cd43ee81d9024e 0x2f2404381410e42))) (q (q (w 0x1f7c3e481591562 0x1fbc33087e90cc6 0xb7433287d30cb2 0x2607f83c900c6) (w 0x4ec5e480370db1 0x1b8451e8b350fba 0x19643f786630fbe 0x21e07f83c90cca)) (q (w 0x37ac34e8085024d 0x196433087d7010e 0x18c16e86650fa6 0x2603186a50012) (w 0x2ac404280911969 0x21603180090212 0xc0404182a10fb1 0x278c3748a2b0db2)))) (q (q (q (w 0x1fa43808085024e 0xb7433287d30cc2 0x3045e4408580c6 0x240848ab10cb2) (w 0x41a043c66500c6 0x1641928351006e 0x2f2407f8087010a 0x240848ab10cb2)) (q (w 0x1b62004c66500c6 0x18c3328663099e 0x11a429b40098012 0x2fc43f540858496) (w 0x52414984e109c6 0x3fc03186370212 0x1f4433287d30b22 0x72043c6590012))) (q (q (w 0x1f7c330861f010a 0xd643748a2b0cc6 0x1f4c00486590b22 0x21c03182dd0cca) (w 0x18643f582250e02 0xd6437089950c6e 0x1f4c00486590b22 0x1f3c03182dd0cca)) (q (w 0x2f642338bd2810b 0x279c33087e90fae 0x1ba451582f705fe 0x1f7c042830106b2) (w 0x164403182dd0cc6 0x196433287d30012 0x41e30a87e4810f 0x1c042a280e90039))))) (q (q (q (q (w 0x21404387d90106 0x196403186630fbe 0xfa455081f680c7 0x7a042c7ef07ce) (w 0x1aac59284dd0abe 0x126c1f58a5b0fce 0x331c28285010756 0x10bc5c0898117b2)) (q (w 0x2a7c51580850fb2 0x1ba45398aa914b2 0x69c37086e30dce 0xf24004859100c6) (w 0x1fa43f787d301fe 0x198432c86650fbe 0x36fc3ea87e10cc6 0x7e7308b788013))) (q (q (w 0x18e4f18a2d17b1 0x1fe2042c2490b31 0x282a043c80f01aa 0x124c39340ff8662) (w 0x2fba0a4c3c30283 0x117c1454159859a 0xa2a0d3c389097a 0xcc46de41d9876e)) (q (w 0x145c0a4853283e3 0xf7c4b2899b09e2 0x25242538c010cb2 0x1874482842f11ca) (w 0x8c43b0815918f2 0x14186867b08ca 0xb3430f87350c32 0x4ac53a82468293)))) (q (q (q (w 0x196429785bb0dea 0xa2c1c884f1070e 0x5244bd8d49051a 0x2414118842f0ec2) (w 0x19ec0ac8c79061a 0x187c39a846511ca 0x24ec30c8005059a 0x2cdc37a41498c3a)) (q (w 0x18cc22d8639080a 0x8c45208761071e 0x119447289491a92 0xf0c0a08be883ef) (w 0x25944cd8bff0fca 0x1314600865907b2 0xc340a481f7094e 0x1cd447289490cf6))) (q (q (w 0x186400282cd0c3e 0x18ca0a0c61d1276 0x17b43b0876b0052 0x180432c81a710d6) (w 0xc340a08389097a 0x1cd4232867b02b2 0x186400282cd0c3e 0xa6166867b0cc6)) (q (w 0x10a0a0c2cd0769 0x36ec5768277059e 0xcc415c83590226 0x18744a3815918f2) (w 0xb340148b2f09ee 0x44e33288c28087 0x26743408a590086 0x2e04021c7310e4e)))))) (q (q (q (q (q (w 0x50449d842f09ee 0x56463c865912ca 0xa430e8905165e 0x32420a4c2cd0cf6) (w 0xb344e841f78cb2 0x48407f89aa83fb 0xb340148b2f1016 0x18740fe89651186)) (q (w 0x6fc1a2863c81ff 0x114c1558a130d06 0x1d842d18c370bd6 0x24ec27b8c7916ba) (w 0xc340ac81490cc6 0x141128029165e 0x199446183310c32 0x7f44b282cd0cf6))) (q (q (w 0x1fcc31e42318c3a 0x9261558a13037e 0x3b42518b670685 0x3fc11282490bda) (w 0xc340ac88e50292 0x187c39a8619000a 0x7f4166867b0cca 0x1bd20acc2310c3a)) (q (w 0x8c40ac83e901da 0x524332822501fe 0x1cd430c80050cf6 0x56630e82cd0c3e) (w 0x1cc44ce81f10225 0x129c26485351b2e 0x198c49d84f702b2 0x2cbc33d861f0e6a)))) (q (q (q (w 0x7f44b282cd0052 0x23462841138c3a 0x24ea0acc0e70dea 0x34ec42441f189ee) (w 0x39c0ac86f5071e 0x1cd433289bf01fe 0x187447289490c3e 0x44c30081490052)) (q (w 0x186400282cd0cf6 0x10a4021853681ff 0x3fc0a3893b09ee 0x1433d81130c02) (w 0x5244a488e50c32 0x25941668029165e 0x2092014c61d03fa 0x1b7c1b4874f07a6))) (q (q (w 0x18f2021ca450df6 0x12bc59c40ff88aa 0x52614d87688227 0x250c5d2866712e1) (w 0x24cc0d9812107a2 0x1e745598af1115e 0x14c03e804f121a 0x25ac2b58723011e)) (q (w 0x3bc4ba88130ec2 0x2b141338261004a 0x1b8418a835b03fe 0x25ac34d899f0daa) (w 0x58c18681891196 0x5661b188130bae 0x197432d80211285 0x624465833112f2))))) (q (q (q (q (w 0x2c343d28b9683fb 0x4843f6893308ca 0x7f2118c109021e 0x1d84118815901e2) (w 0x35945fb41599026 0x39ea042c21b010a 0x13c45cf41fd869a 0x8c627784e90792)) (q (w 0xf24392877709c9 0x4240b28841133e 0xf1c29b42318462 0x386a124c06b09ee) (w 0x48a125ce5f1486 0x16e459a428b83ba 0x3a44124293980a 0xc42150c18901e2))) (q (q (w 0x36e409342a38712 0xab622f8d928557 0x12160cc3b0009 0xdd466642cf9182) (w 0x1bc204430386f2 0xc1e207888d0f32 0x12184c06b0781 0xc1c48443118bde)) (q (w 0x19ec0328362860f 0x1942fd4315881e 0xd7e071830a868b 0x1fda1c3ca8d0009) (w 0x21e40a877d010e 0x24d43c88779125d 0xcc418943ab9176 0x28dc28f43b78242)))) (q (q (q (w 0x1f45a443c18862 0x117428a824487ab 0x26344a480070ce2 0xbca204c8e507ce) (w 0x1f92179c3e717fe 0x10244ae82f316c6 0x1c7c28a88a712ca 0x263421489db08ba)) (q (w 0x33d449d86710846 0x1fc003894911ca 0xbce2e7895f07ce 0x15342f686dd1015) (w 0x34545df8c270272 0xe2c4af8aab12ba 0x14544b2871f114e 0xf9c1c4894908ba))) (q (q (w 0x1d5c49d440991ca 0x173c1f3807f0812 0x184432c89628813 0x24ec4538b6312ca) (w 0x2f14214844b027e 0x34cc541895d0842 0x25241c484091232 0x257c1f3807f000e)) (q (w 0xbce17981270b9e 0xf9c313887109c9 0x18940fe44098a82 0x1196232800488ab) (w 0x1214dc29b0009 0x17ac00244698c06 0x124e2f480048907 0x1225ec5ed0009))))))) (q (q (q (q (q (q (w 0x178400244cf940e 0x11c62eb847089bb 0x12272c5ff0009 0x1184002445f88be) (w 0x118e231800488c3 0x12239c5d708e5 0x1794002446b88d6 0xa96152800489fb)) (q (w 0x1228ac6010009 0xa9c00242a98552 0x145e5788004854f 0x12299c5d70a99) (w 0x2c3400245419636 0x15365cb80048a8b 0x122cccb6d0009 0x2c4400245b19696))) (q (q (w 0x170e2eb8bd08b73 0x122f0c8390009 0x21ac00245e5907a 0x17ae4bd80048bd3) (w 0x122f6cb430009 0x1e0400245ef90ae 0x17fe52080048bf7 0x12300cc410009)) (q (w 0x4540024603987a 0xa7e14f8004822b 0x1230ccb530009 0x29bc00246259956) (w 0x18b666b80048c4f 0x1231bcd490009 0x3564002463b9a8e 0x1a7639680048d0b)))) (q (q (q (w 0x12352cd570009 0x372c00246ab97f6 0x1b5e6b780048d93 0x1236ccc290009) (w 0xefc00246db983a 0x1b766db8004877f 0x1236fcdb50009 0x2d8400246ed9bc6)) (q (w 0xd8e2eb83628de3 0x12380c5d71c61 0x2cb4002456b8ad6 0x17462e880048e07) (w 0x12191c3230009 0x32b400247119c7a 0x6660cc80048e2b 0x1238dc5d7130d))) (q (q (w 0xcc00240c7818e 0x14fe29f80048067 0x12390c99b0009 0x1a8400246e58dca) (w 0x16a62d480048d43 0x12396cab30009 0x8dc002472f9c3e 0x5160a28004846f)) (q (w 0x122b3c5670009 0x1940024733984a 0x1d26585800480cb 0x12109c2130009) (w 0x7e400243938726 0x1d2e52f800483f3 0x122ebc5d70e8d 0x123c002474790ca))))) (q (q (q (q (w 0xa361468004891f 0x12123c2470009 0x55c00245bb8b76 0x1346268800482af) (w 0x1211ec23d0009 0x11bc00245498a92 0x5260a4800488df 0x12337c66f0009)) (q (w 0x3fc002415982b2 0x896112800481ff 0x12325c64b0009 0x7c0024317862e) (w 0x69e0d38004803f 0x12065c0cb0009 0x274c462400582d2 0x5a645d87f9112a))) (q (q (w 0x193e1a3864f0905 0xfba309c6650c25 0x129c31e43ef88ca 0x187407386f48eaf) (w 0x3bc40e475f81da 0x1d7e076875f01ce 0x22c07680ef03c1 0x42045c75f0432)) (q (w 0x1ca213dc27f04f6 0x232c3f684f9016e 0x22bc4aa884b1286 0x250c49087ec816f) (w 0x2a605485ca84ff 0x12f21a7c241069d 0x114c24944f98522 0x21dc171801a8ebf)))) (q (q (q (w 0x21dc17189888037 0x147e4cf851e8ec7 0x19ea019c50f0065 0x183c44444e589ca) (w 0x1d9e331850f9122 0x102272c4e50c75 0x45c4994041841e 0x39c60f41178fda)) (q (w 0x36ec1388dd0841f 0x180406082c08ed3 0x1806600867a8183 0x119458c888710f6) (w 0x1e0c14380b08ed7 0x221c2178431111a 0x2c459f85368163 0x1434331854c850f))) (q (q (w 0x14c02682871106 0x20741c883bd10fa 0x1dac31b85eb0bfe 0xe3c27883c9077e) (w 0x151427485171632 0xaa4301846510f6 0x221c3b080c10582 0x130c32e854c850f)) (q (w 0x2fa21dfc5fb08ca 0x1fd4272889316e2 0x13a456387cf0212 0x220c253846519ca) (w 0x10c606085eb077e 0x18dc40e8d4f050d 0x119443d8b191802 0x221c06082c10552)))))) (q (q (q (q (q (w 0xaa60b187f4850f 0x129c1df8b151105 0x4ec30c87f50c6e 0x130e27880c1027e) (w 0x130a143c2870a1d 0x2d02143c2870212 0x21f444184030162 0x17ec1df89d5071e)) (q (w 0xe841d18023094e 0xe4430c80250c6e 0x13a421883c9027e 0x180c06082870e42) (w 0x1194443887b0582 0x1d841ef86008047 0x1c84011888710f6 0x2fc40e40b18c6e))) (q (q (w 0x1c8427480570162 0x17c427c40b188ca 0x21d419b8bdd0626 0x2fac3fa42879126) (w 0x424143813b066f 0x144442a87cf048e 0x10bc278846517fe 0x220c5ec87310d02)) (q (w 0x21ec44380b10982 0x143a143c4a710fa 0xa1e4468287098a 0x1a8c08480310551) (w 0x130444185350e62 0x13c4253887b110e 0x1d8c44942a98162 0x2cc43e785190cd2)))) (q (q (q (w 0xefe01887f48743 0x2c6460084bf0742 0x267423288750552 0x220c29a87310d46) (w 0x129c43d88870982 0xaa614380b109e2 0x59c01e86690035 0x300425f87a702c6)) (q (w 0x21e440d888507fe 0x1cc434886a3133a 0x221c26088830a6a 0x2c427884a710f6) (w 0x6e14380310fea 0x1e0c687828310a5 0x2f540b280250056 0x17bc38f8109035e))) (q (q (w 0xc43fa801b048e 0x119443e82870552 0x14d439886a30046 0x21ec44384c11106) (w 0x6e05884f1094e 0xf9c0d780e70931 0x14d439886a30046 0x21ec44384c11106)) (q (w 0x6c05884f1094e 0x1fd201ec02500d2 0x2cdc0b281af026a 0x9401e85170212) (w 0x1334011807100d2 0x220c29a87310d46 0x129c43d88870982 0x6e00d80b109e2))))) (q (q (q (q (w 0x2e6409c8429066d 0x116c31c8109103a 0x17fc28487611106 0x8c232888710f6) (w 0x6c31b80b109e2 0x143432d8520807b 0x29643928a291126 0x2cc42d0869b133e)) (q (w 0x21d43fa87cf0b36 0x353c09c85bb0dae 0x13c427080bf103a 0xf443e86370162) (w 0x20fa038c4650036 0x10ac03b80730cee 0x1c9420a841b0a6a 0x2fe34f899f0e12))) (q (q (w 0x14d45c084b507ed 0x4d6392876d0a6e 0x4d4539898117e5 0x2cc43e785191126) (w 0x3714429864b10ea 0x21e440d8885017e 0x160c1c880b109e2 0x17ac1d283a910fa)) (q (w 0x1e9c05983c9007a 0x6bc07387f501b2 0x30ac25e85f10046 0x21ec038851707d6) (w 0x6e232801b0c6e 0x6c01ec7671105 0x320400dc0230ec2 0x1ca43f440239112)))) (q (q (q (w 0x2bec46640719156 0x198c23c40b18b22 0x7140e083968167 0x183c4ab40bf838e) (w 0x32467341358cc2 0x2522064c1c70e96 0x196423c4135826a 0x245c31d809e848f)) (q (w 0x11e42a7861b002a 0x34b4153821d1b4e 0x88405f80c90e96 0x15740e08557038e) (w 0x4d42ad838d038a 0xb743ab4015848e 0x267451589890a6a 0x13dc57687750ee6))) (q (q (w 0x186c48b863b1252 0x15742ab8da708f2 0x253c05989390ab2 0x91c4288331026a) (w 0x7140e381c11952 0x2fc00a894b114a 0x155c05f869c802b 0x5663e80150aba)) (q (w 0x31f204fc43b0871 0x11ca00ac0150312 0x2ce20780650e36 0x2fe6718cdb08bd) (w 0x38c0c484950339 0x277435d40c999c6 0x219a09ac0150546 0x71600a81c193b6))))))))) (q (q (q (q (q (q (q (q (w 0x21c0e3c6590041 0x203439681c51392 0xfa402c805708e2 0x62424a880507ce) (w 0x3c437980bf026a 0xddc67184a30186 0x1fc4ed8420810f 0x2fc04380c9038b)) (q (w 0x338c07884a30de6 0x21e00a80c306ee 0x123c2ce88731489 0x117c39188210d76) (w 0x185430786e100ca 0x6ec37a8167133e 0x2d340db882508ce 0x103c213806900fe))) (q (q (w 0x3c40c480c306ee 0x168c10540bf802a 0x19cc2b286b10b92 0x68460288a3114e) (w 0x166c2b28d628193 0x172a0c3c18712ca 0x166c20f85a10852 0x19644f68a050d7a)) (q (w 0x79411580c9030e 0x286c0a782b70076 0x278c6dd89bb0132 0x131c54f824f15d6) (w 0x59c4cf86e10d3e 0xa3c12f40c980d2 0x2bd40d581b708ce 0x6240618377011e)))) (q (q (q (w 0x71c17d418781e2 0x22ec44a800510fe 0x51c064814f117a 0x1a407881890852) (w 0x5420780650d76 0x49c0c4897f083e 0x71e32c89728193 0x22ac50f89850662)) (q (w 0x34a403480c9118e 0x19435d8189024e 0x38c0fc8015081e 0x21c05f818701e2) (w 0x32600a83770d76 0x229c22a82051b11 0x79600a85330c2a 0xd8c4618a8f0cfa))) (q (q (w 0x286c0a781cb0c2a 0x34a406485c30312 0x1aec0c381270132 0x127c078818906ee) (w 0x540348087017e 0x287c19481968193 0x230c04380e30312 0x13c02386150312)) (q (w 0x21c05f848d0912 0x11e064845f00d2 0x11c6948b090339 0x38c0c48a03024e) (w 0x2a3a023c087017e 0x377c12f82dd04ce 0x2bd40d588250132 0xddc03480470193))))) (q (q (q (q (w 0x2fc07881890186 0xd1444a4047810e 0x11e0238426817f 0x85c0c3c1211099) (w 0xd140cbc7910f0a 0x103c00c879507ce 0x4341b141f98792 0x2814453420b80ca)) (q (w 0x181a10bcd890c2a 0xea471185cd0a8e 0x85c22f838f087e 0x540d1842906ee) (w 0x20841c28832842f 0x82c10b83e907ca 0x103c0c08bdb0396 0xadc16e83c908a6))) (q (q (w 0x1b842638a9f1b8e 0x1a240518233133e 0x10a40358e410d3e 0x114c0fc8c1b04de) (w 0x22ec1c280be8303 0x1e1c46183e700d6 0x114c2078181104a 0x56c21283c90312)) (q (w 0x30c04380f1008e 0x6060c389aa817f 0x6244f686630339 0xeaa0c3c4530302) (w 0x117c499843f0cb2 0x24ac30a860f00ca 0x6241bb840f125a 0x367a0fcc0150852)))) (q (q (q (w 0x18f414781b30cce 0x19418f85d715c6 0x2fe42ea81f9030e 0x99416c82d7084a) (w 0xfa402c805704c2 0x3c41bb8c4307ce 0x2fc09380c3093e 0x11c1e4818901c6)) (q (w 0x32205fc40f010e 0xddc05f806900a6 0x3c404381890186 0x198437d40bf808e) (w 0x1a45a68a8f04e2 0x276c30a845e8193 0x3c41bb86f5084a 0xc2c06480150186))) (q (q (w 0xddc0db88250376 0x3c404381890186 0x32616e80bf01c6 0x61e45d81811129) (w 0xc9c6c081811af5 0x10944ed845f05aa 0xf24043845306ee 0x15c1f380bf00fe)) (q (w 0x16400a80470192 0x229a064c0470192 0x1854105892b0302 0x7e622f8453081e) (w 0x286431e81b307e9 0x122c24f80f103f2 0x276c226844708be 0x21c1bb84250896)))))) (q (q (q (q (q (w 0x2fc03f80c90792 0x54023805707ce 0xddc07880c91bbe 0x20c4c740478186) (w 0x2fe02380c301ea 0x2fc06f844f0d1d 0x18f44c740bf8186 0x9945fc85d505ae)) (q (w 0x122c1c484870d8e 0x164061804708da 0x1942064c0bf00a6 0x24b444f87dd040a) (w 0x1b5453b84db1176 0x7e61fc81110d36 0xca40cb8c1b030d 0x49c0fc815f0306))) (q (q (w 0xfa402680570192 0x8d40c484530792 0x11b42468cb1010e 0x30c02380bf0166) (w 0x52c19484508193 0x740c48183084e 0xe20a5ca03024e 0xe630d88c31516)) (q (w 0x1974499827f12b5 0x7430884530cb2 0x280c01c8126830f 0x29dc0c380ae8073) (w 0x3240a583f90d36 0x32c4236848d0166 0x21c02380bf046a 0x540e240c98186)))) (q (q (q (w 0xe61f380390297 0x61e1808c99083d 0x109c03487191435 0x280c093818709fa) (w 0xe42cb898f0602 0x118435d814b1a52 0x21c11a818906ee 0x11c06180b3003a)) (q (w 0x3241f38a03024e 0x7430b8015017e 0x19845744039808e 0x19644b288c3114e) (w 0x267c30d86e1131e 0x1a403f808f02ce 0xddc625801d0312 0x11e00a84df07ce))) (q (q (w 0xf9c023810509d5 0x128c06180870166 0xe2454140478072 0xb4023808788da) (w 0x11e01c84a30186 0x6ec0dc81b7105d 0x2fc1808dde817f 0xb407a804706ee)) (q (w 0xe606180390946 0x11e05885911129 0x14da058c0391905 0x306205fc7931bca) (w 0xb42d784270852 0x35e2064c4f7004a 0xddc4ed839d10ce 0x117c25180390186))))) (q (q (q (q (w 0x26d207ac0150162 0x59c50d869f1626 0x1b120cbc069030f 0x203c40981cf0ae2) (w 0x1a40cb87f51016 0x71601c867a832f 0x34a40028a8f1919 0xe3c64c82dd060a)) (q (w 0x4d42cd84dd080e 0x2a044dd83e915aa 0xddc22f81270132 0xac204cc01500d2) (w 0x29141e4869b09ee 0x20cc247859f02ce 0x6dc0d781b9106a 0x264205808f0356))) (q (q (w 0x30c2298377038a 0x38407a84a30072 0x71600a80690162 0x168432f8d29032d) (w 0x49c04c8429154a 0x23c028841f0b36 0x70c0dd83e9026a 0x3d422f80c3038a)) (q (w 0xe405884a301c2 0xfa46bc409986ee 0x38404c842701eb 0x2c425180390186) (w 0x2cbc0648c908133 0x3cc2298c7513a2 0x26606180390132 0x264064c0391b35)))) (q (q (q (w 0x54299834c8133 0x6ac0d7859e832f 0x2b4c1f28025032e 0x30c1bb809908ca) (w 0x119204cc0b10946 0x32320cbc0b10192 0x60445841c38072 0x10ec0c341c5926a)) (q (w 0x32445ed85a318be 0x49c32c827300d6 0x1a4c33d8c7916ba 0x70c04c81831be2) (w 0x2c4251845f026a 0xe400380f306ee 0x12020c3c0c90186 0x2a844cf8c5f0e4a))) (q (q (w 0x196413981671436 0x37c433d8c7900d6 0x7020fcc693024e 0x61c0fc801506ee) (w 0x117c09a81c3032e 0xddc05884a30192 0x1ebc59741878072 0x2cba0e0c45315fe)) (q (w 0xcfa0fcc039032e 0x3242105c93f12fa 0x49c10584f713a2 0x82e0c083c91406) (w 0x389c27b86591161 0xf240a542179142 0x7e410b81810416 0xddc22f813508a6))))))) (q (q (q (q (q (q (w 0x70c06481870382 0x2c42518099032e 0xa457f40c98072 0x5421f85ae8053) (w 0x35e4012825a8297 0x65c25180390186 0x26605880c90132 0x30c0128d8f0251)) (q (w 0x21c421240c98072 0x128c1bb80c904b6 0x32600a80990162 0x10940a38d9b08bd) (w 0x51e00a83770253 0x51c0128b7701e5 0x128c01c80c30192 0xd0a064c0990162))) (q (q (w 0x94079c65d0cce 0xddc06180990192 0x128c01c83770252 0x32600a80990162) (w 0x2c4251854303f5 0x78204cc0c90132 0x2640478a0300b2 0x2c425180c9000e)) (q (w 0x34ec07940078072 0x1c0a080308133 0x381c08b81788163 0x27d4308895b1496) (w 0xe2436381271a52 0x2cc236817f02ea 0x26400e8605079a 0xddc32e86630cce)))) (q (q (q (w 0x3bc07581890186 0x118204cc0070162 0x3bc00e40b18c2e 0x88a079c0070193) (w 0x150c04c41178082 0x45e08b86d08133 0xddc23683e71895 0xb143634129802a)) (q (w 0x45c09483890716 0x310c06680b3020a 0x2640618377012e 0x45e00380ef01d6) (w 0x31143858071125d 0x2332038c35b1b76 0x2314463889516c6 0x3ac3384141917a))) (q (q (w 0x24920a3c00701de 0x28f451584d508b2 0x50403886e10dd2 0x1c621480471542) (w 0x196430880b71265 0x240a383c900e2 0x10a409380f308a6 0x5c406180ef0166)) (q (w 0x1c06d81890132 0xddc4ed8461022e 0x5043e94071802a 0x3cc30b8070816f) (w 0x1c600380ef1a66 0x2a9c23681390251 0x3bc04c80c300e2 0x30c2274071800e))))) (q (q (q (q (w 0x506079800701d6 0x1c0a0808d00e1 0x14e452b849c80e3 0x5d61e987aa828f) (w 0x19643d687b90f8e 0x1c2c25787bf113a 0x25120bfc14719f2 0x250c32c85931052)) (q (w 0x24fc450861104e2 0x10941c8817f117a 0x36c0c4809908a6 0x2cc046812701e6) (w 0x1c469d80c301de 0x5d20bfc117000e 0x227472287ad0f72 0x5d638584af0f7e))) (q (q (w 0x57c694869707f9 0x1c9429a8aa102e2 0x127438b8713133a 0x1ca42f9415f82ea) (w 0x27bc4ad8bc30876 0x57c30886590966 0x11b4658804d091a 0xf3459b84230722)) (q (w 0x62404c8453084a 0x23409380f301b6 0x34ec06180ef0166 0x5fc08b800700e2) (w 0x50407980991bfa 0x45e21485c080e3 0xf3423683890531 0x1ba4515811702bf)))) (q (q (q (w 0x12146028a4a822f 0x45c1ae865b0cc2 0x37e2059c0b304de 0x3bc061815f089a) (w 0x1c0a0807101e6 0x6cc23986f0822f 0x41421383e70ec2 0x72409483891506)) (q (w 0x3340c781050142 0x3ac06d80b3024e 0x504046807101e6 0x45c061800701de) (w 0x34d408940a1802a 0xf241f388bb0cb6 0x51a059c18908a6 0x108c21384290722))) (q (q (w 0x2843d584af0166 0x6242298141011a 0x1c4079800701b6 0x1c604c80f31bfa) (w 0x31d2050c2ad0269 0x363a059c0710132 0x10fa079c42500a6 0x3b425180f3055a)) (q (w 0x5400380c306ee 0x3ea079c0710a06 0x135429c84f702da 0xe9a07dc6d31456) (w 0x3ec374835d155a 0x2204214844d0f06 0x2341f38059084a 0x114c07684a3103a)))))) (q (q (q (q (q (w 0xf2403880070186 0x56c05883f081f7 0x316c049802d0296 0x3cc07d873501ee) (w 0x1c400380c306ee 0x198417140b18166 0xb92058c0710162 0x1c1bb84a30142)) (q (w 0x140c03880b110ee 0x28603880b110ee 0x35e2058c0711905 0x2841f480b101da) (w 0x28603880070186 0x3ce03880c31af1 0x9a07bc00701da 0x7da07dcaf30a56))) (q (q (w 0x19ec3958a9f15e6 0x44c01381f68227 0x19ec6f8897f0876 0xca419280468227) (w 0x32e464885a30d06 0x2cbc33d81710cb2 0x2cbc63c81e10226 0xfa402b805916ba)) (q (w 0x3b407b808d07ce 0xf24038800708a6 0x28605880a10166 0xf0a059c0710459) (w 0xc942e4858b0abe 0x1c741948a9f15c2 0x2a842d184d50d06 0x49c32c82731922)))) (q (q (q (w 0x19ec5978c791be2 0x5cc0be8b5d03c2 0x35e4046805700b2 0x26406184530cd2) (w 0x2cc07683c900e2 0x3d405880070142 0x1c06180b101da 0x187c018405780e2)) (q (w 0x15c06e80710e6a 0x8b46414057800e 0x21a050c0710133 0x28406184a3005a) (w 0xb6003805716ce 0x3cc02bc0ed1905 0x1e0388007005a 0x3244016c43b01f5))) (q (q (w 0x31e45ae8b2f1be2 0x12c51a407198ea 0x21e00a838e8097 0x12ea050c015097d) (w 0x5430640b1802a 0x4600a80108167 0x3002005c0150015 0x5426640c3802a)) (q (w 0x3ce00a8c4a81bb 0x35ca07ac0151a81 0x5461640f7802a 0x44e00a850881f7) (w 0x146a08bc0150a39 0x540e44129802a 0x50600a872e826b 0x276a0a5c015055d))))) (q (q (q (q (w 0x541a6415b802a 0x54600a815082bf 0x132a0b9c01504f9 0x541dd4175802a) (w 0x5fe00a859682fb 0x7f20c3c0151a29 0x5438a4197802a 0x70600a84088367)) (q (w 0xd6200ac01504f5 0x13fc1ad41c391be 0xac08641c98ff2 0x53402e41e185ee) (w 0x1a2c33f80a302ca 0x1b0c2fe825680bb 0xdfc343873b00ba 0x154c2d385a50dee))) (q (q (w 0xecc23e85cb0b9a 0x2f843ad405d84e6 0xf1c4f9853700ba 0xdbc1b6810a80bb) (w 0x42e30e88e28147 0x2ca014c2cd0051 0x212059c0950746 0xcbc50a414d8cb2)) (q (w 0x4bc44b87d5040a 0x6244598109027e 0x7de473810b10f2 0x23ca0fcc60f11c5) (w 0x1d1a0fdc1f90cc6 0x186c47141fd88c2 0x2cc43ea420b91a6 0xc5c2dd87fb112e)))) (q (q (q (w 0x21e4074836901de 0x129c31542178216 0x236c1b6836b0c6e 0x886475820b03f6) (w 0x1d84592823711ed 0x11941b8821711ce 0x1d0c38686a30416 0x7ec46d89810e0e)) (q (w 0x8841b588eb06da 0x8860fc88f2842f 0x13c43a64217842e 0x2cdc07483688447) (w 0x4244d087fb0446 0xf94319845b16f6 0x7ec46d810b10f2 0x85c467820b08ca))) (q (q (w 0x216413881f6845b 0x1243fd822306f6 0x8fc28b81091342 0x55c078836907ce) (w 0x119410b88cf045a 0x62445988eb0416 0x7ec46d810b10f2 0x2cdc11187fa83ef)) (q (w 0x2a1428b81091342 0x236c085887907ce 0x216210bc46503f6 0x211403c82239aa2) (w 0x4240278bd50f12 0x1fec0fb836d06d6 0x88a116c1fb11b6 0x14c1e0878910de)))))))) (q (q (q (q (q (q (w 0xdac3fd822d0a2e 0x7dc0fd88db06da 0x14e10b88cf0dae 0x8fc66984ed0201) (w 0x3c077805309e2 0x14e232810b10f2 0x42c43c80f106d1 0x42c43c80e900a6)) (q (w 0x13dc5b740538416 0x198447940a38146 0x10bc05141f783f2 0x198c32c88db11ee) (w 0x23ac02988d700ca 0x884085887903ee 0x3bc0c087fa8147 0x42c43c836f06da))) (q (q (w 0x14c46b80a3112e 0x185447140538416 0x42e19789c08147 0x6a2029c0a300a5) (w 0x93418184ad027a 0x76c07b40a383ba 0x14bc58f41f783c2 0x1cc08f816483f3)) (q (w 0x2e0ed800a823f 0x5920aac1550d49 0x28fc2ec41fb9386 0x6aa105cbbf07ca) (w 0x21a015c21f0056 0x39c522421788ba 0x310c557421f81da 0x886034882b0de6)))) (q (q (q (w 0x7bc65a86af0269 0xbbc0b141ef8436 0x251429f82888447 0x12c2116c32911ba) (w 0x21b424042339392 0xa3428580b0846b 0x33a40b140b188ca 0x1e62123c05302ce)) (q (w 0x78400542738316 0x9ee28a84bc8017 0x6b213ec0530735 0x7400d82c10ad6) (w 0x9fe30d86150c3a 0xa0e63480e918f1 0xd6c1ac81e90171 0x42a05cc99d0d02))) (q (q (w 0x2622085cb311486 0x49a143c4f7145e 0x62463c428986e6 0xa8e02986748533) (w 0x296a154c0530d69 0x14c37b42ad80a6 0xac602982be855f 0x1ada15fc0530eb9)) (q (w 0x14c03d42c580a6 0x81e029820680f7 0x16120e8c05303a1 0x14c1e942d580a6) (w 0xad602982b485af 0x1902171c0531449 0x14c1ab42e580a6 0xbee029883e85df))))) (q (q (q (q (w 0x10b2181c0530951 0x14c117430580a6 0x14e029805c845f 0x176207806518f1) (w 0x7fc0aac1550e59 0x6f410989eb06a2 0x25c40e58659037e 0xbb434286ab0bda)) (q (w 0x231c081812705ba 0xee46e2430b8312 0x1bea18fc0f10426 0xc2c18f432f811e) (w 0x49c3e0880f0afe 0x31e408180e301de 0xa64463805d1212 0x4460b0811080bb))) (q (q (w 0x13ba052c0a50039 0xf9c09c8299800e 0x22f403580528617 0x14e3c388c50ff2) (w 0x13ba18fc4650209 0xe618583e70072 0xe402783e71319 0x22c429688a8866f)) (q (w 0x2cda19fc8951156 0xc2c0078101080a 0x4bc2078065063e 0x301c69943458072) (w 0xd1404385e10ec2 0xcdc089804f0312 0xc7c007812f0202 0xc2c20780650072)))) (q (q (q (w 0x44e30b80398026 0x5fe1f3844502fd 0x202c54d808f0511 0xa261f383cd0846) (w 0x14dc39886a31c75 0x112449d850701de 0x5fc3f282890852 0x230c3ca89650662)) (q (w 0x44c00e8615114e 0x44e2e780390312 0xf9c08980070e3d 0x1e4c1b988048227) (w 0xdcc40a417f917a 0x1dea144c8cd0f3e 0x285218fc7851726 0x1fe43fb833783ca))) (q (q (w 0x4e408480390312 0xdcc19b8784868b 0x34a41a281090072 0x2b442cd43378312) (w 0x92c4628a590bb6 0x374c03582050d36 0x22543c387d30612 0xa246948345066e)) (q (w 0x11c089803907ce 0x4e402a81090312 0x1e5406a896480ab 0x360424886151b12) (w 0xdec12284291c6a 0x44c01c8055024e 0xbca024c0490312 0x263404381070c2a)))))) (q (q (q (w 0xe41f380131326 0x5e202ac04f0212 0x794453896504e2 0xe408486150922) (w 0x12402a81270226 0x1260c480391c6a 0x15601c81e51571 0x1e1c3e981e50319)) (q (w 0xe40c48055112a 0x23c0938d2919b6 0xe4034807f011a 0x1560c480470226) (w 0x3ca083c3e70531 0xf9c009804900aa 0x15604780f28093 0x126024812f020d))) (q (q (w 0x1e1c029843b1179 0x14c29684e680a7 0xca46c48491024e 0x70403f8051064a) (w 0xc2c0c4803b01e6 0x4c291811309e2 0xf9c27580390e36 0x4fc02a8049027e)) (q (w 0x1261f380130092 0x124029c65906c5 0xa400d40398072 0xe40af8d330a66) (w 0x126083813f009e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,18943649122957368540276134029824450600),(2,581896805864749840035954442304),(3,1728719),(4,1277980),(5,1121499123834781831),(8,98967590600843),(10,810745251450986635),(12,657604719695413264),(13,986406528108871734),(14,1753174),(15,76171477238713925323776114),(16,1117024661265236065),(17,120408737988662),(19,12987070839973862924305),(20,1523767),(21,8670843515787013316754),(22,37783101309056312618123281),(24,12215115830),(25,8302030246898272804978),(26,227054453121055),(27,136901748514995),(28,120410416275595),(30,12214599734),(31,747805852612901954708832616486),(32,932341891634405515),(33,41875550224943698609341980537870835759),(34,4612208495362153349176),(35,1135012671697158205),(36,129207314800779),(37,9298240006266356342923),(41,2072691),(43,12215115911),(46,1080982120619196528),(47,9298240006267967332491),(48,297137347494716231541116469282),(49,34155733468823776118898735),(50,102816619053134),(51,2398346971951317467174),(56,623994323983093688971224547376),(58,13577312604388663361575),(61,15089702383366206349318),(64,8670811983992216232071),(65,136903090692231),(66,9298240006267967332527),(67,116561924391106),(69,118210050777247),(76,14698569910),(78,32342123342444148541308942),(79,13577312604388260847633),(80,977399330331181209),(81,71032730817071915745009831),(82,1135026967227383867),(83,7084261361771176714298),(84,61146921975065661993044060364001869858),(85,8080642292017880490119),(86,1058448728715944075),(87,1135026967227613342),(88,71032693928104962286960754),(89,8006855318471955570823),(90,96767426256942),(91,5111761502069503382960881009295424),(92,8782565638935674197615565276020778),(93,37783396483989135304392752),(95,106394770294026689950908432),(96,8338914727845095194738),(97,1121515618656944322),(98,8855274878243026100282),(99,124255217016946),(100,12282224726),(101,8338910223695779127410),(102,1058459724167897247),(103,11142342353119804121105),(104,1058448728716075162),(105,4462655056206179551408873255616652),(106,37783101309046965024546833),(110,121510599205058),(122,842273747646120104),(123,98967590625448),(125,986399382491603098),(126,4169401053257889210382),(127,75264635327072511286788210),(128,66499000698567076326113426),(129,1080966727188471920),(130,117661636976779),(131,120410416038027),(133,292766414727798813),(134,1121499123901980838),(136,981886983817388059),(138,9335174021861613166706),(139,8302030247998388715677),(143,1288079526508879883),(145,100614307520609),(146,96768432914478),(147,1425454),(148,1013431425616593053),(154,810744151738220686),(160,8043744285425212391538),(161,981871590655615111),(162,16376160370),(163,3579064714901121007686),(164,68312352552513623454531698),(165,8080516178031825715357),(166,9187559541825710022831),(167,216198623455862798),(168,70729023460508926341406892),(169,13893132430),(170,842273747042017394),(171,1053960522586808434),(172,614088989578920269453074513979),(173,954878033860771985),(180,6369256037378551627566080588136495),(181,120960977551519),(182,136901412487222),(185,72844680538322124993282214),(186,75263639076779643286732934),(188,4611978784841981575194),(190,8744711567872341065870),(191,554655171869011563774338261018),(192,409872651033993247),(194,8855419053355559501905),(195,8670956116774357254286),(196,1581239),(199,1085468127255666827),(201,517286689366230118061172669833153459150879),(202,51684936361685581805379601),(203,8670987648569691291822),(204,8080642274973436698738),(210,9150296712868308394014),(211,1121514519011115122),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(217,626454183912765950797248815218),(218,14905419600110310195234),(219,873791246241448070),(220,873793445264703622),(221,873797843311214726),(225,1012731670813146649329471389730),(226,76170370253875481286361119),(227,136905304801392),(228,96722920871103714099167262),(232,255045873156951779398740230154),(233,10846928735012546469894),(234,1058442681200550027),(236,972895731106586830),(237,1121499123834757255),(239,9298167922280885215325),(240,1121499123834855559),(243,1621361843598065703),(245,8855419042361449373723),(246,62569069307998211073687698),(247,1058448728514576526),(248,1008875042853593179),(249,1058470170803470504),(250,4464621025927287545903),(251,9187320822454533054599),(252,5111746643766533032005462230925468),(253,2398328957551734112270),(254,1121520566727778418),(259,17531121683048928624328710),(260,109412398870107956041179215),(261,76171182131347190535807111),(263,1008924524702416992),(264,1058442131310518414),(265,846779546564870258),(267,8080642294216836841666),(271,1135025314268790908),(272,62266837758503016538882063),(273,270248416054075418),(274,16375767154),(275,100615582728222),(278,5111721875293160009187239610023997),(279,5821299173575732107058574642094106),(280,66196436693305054948745230),(281,5111761497232619485844655166988318),(282,34155733486830477442940945),(283,1139547610090717298),(284,129206173704365),(286,842273747243212914),(287,1053963273782313099),(289,102816619511955),(290,9298240006266692165771),(291,14943150779229098229791),(292,37782510941179011072778257),(294,1058470171944280203),(296,129357461045743320324849679),(298,8744265641681048010800),(301,8634058125027579117706),(305,623989486508427838791505944623),(313,1080987616164053008),(317,1121513419297931378),(318,2028456387322359838346022978994186),(319,8338914716297001484391),(320,1085468127255675049),(321,16107331696),(322,124808999657610),(323,37782510941179012280967224),(325,824254950284402785),(326,71032509456158976296632434),(329,309514329630111447007919210522),(330,9150449852302700060736),(331,11289920815357093109778),(333,100617462112370),(334,102816485187731),(335,1121520564580032626),(336,118209782038592),(337,1823976541990764550),(338,102816619585650),(339,100617327632498),(340,1787984033285242952),(341,129205166727214),(342,1747451636638908488),(343,1837523629186318408),(344,63140865398124028221031242144504447048),(346,555396320233986056471815510634630555992074),(348,37782510941179012280967216),(350,8855270421928506237040),(351,36272091640008665385730100),(352,1017933926738837618),(353,103916131229862),(354,55497419007053436558229603100800909382),(355,9150553435089498742814),(356,113261912186958),(357,579421832738865770831304278150),(359,1032479775902164654429017956383),(362,15053106169082507141192),(363,309519165923802827066224107567),(369,14942074387581001416719),(370,14351832620417824284678),(373,57491484122092335728539755907505143818),(375,37480722275694266527842348),(376,2434136757675242939008448914014232),(380,106692315775975040398090319),(381,15052993577442018426905),(385,15052993577442018517068),(386,123323420671525002857349199),(387,4868288391184024437630446938226735),(391,34156139337708199907377169),(392,124258908258418),(394,16644694203),(395,8670956105778502656114),(399,460560848034351735362198044688),(401,76171477238698530349047922),(407,72543186917134474973069424),(414,1134992874849968189),(415,5111761502068322764266882344632367),(416,8634008573885799587975),(417,76171182131329593450250374),(419,1139535512979595432),(421,986391134678147211),(423,9298023808194401697969),(426,114363102224523),(431,74961333780851549502079144),(432,309519165554827392302383767566),(433,2031731),(434,58034047809302028981575737),(435,37222603098597377640259602120770150536),(446,14497112150),(451,842266599142613106),(457,9187464955233519591538),(460,299615645461887276137289482254),(470,37782916774041237999403034),(474,1843382),(475,94905288935630121780789279),(479,12214255646),(482,9297870661063897899023),(483,23689682958),(485,8855364983771751915550),(490,61057211016662830317445259),(491,12175328519691929477130),(502,981897982156300426),(503,70730241089747271422132338),(505,111225344855151933546684487),(506,15033327712),(509,1855545175393804336),(512,129207784546474),(518,1058459725644046478),(526,87421711335440),(542,986395533261389980),(545,113812541137055),(557,1058466323049865370),(559,118211795902578),(561,117112149532786),(562,120410953375858),(564,136905640812658),(565,120410684416114),(567,309519467786282299260091490318),(570,12987070839973862924367),(571,34458075608697675058839570),(573,129204093018158),(575,227055258525727),(577,134155586650226),(584,16107069552),(585,134155586912370),(586,15100788766),(592,842268247806033966),(604,1062978718636040331),(606,134154512908402),(611,3481903),(615,7158178972145177116786),(616,1017931725836279922),(620,1117024663413121121),(627,16912449651),(637,9298212975317508284491),(650,136905641074802),(651,986406529451376754),(655,227054452989969),(657,129207314636939),(659,4169319980766740209695),(660,1080987069696835665),(662,37783101309053562094321711),(664,4612095881731566403615),(665,1859699),(669,7707909931336695836263705259753531),(670,65289927304997659861041304),(672,1017928977057505394),(676,8670811988390866919538),(677,15101067328),(678,9298276030116244635762),(688,1135036313881665675),(691,6899911046515867869298),(699,8265069173412978876431),(700,4612172457769041354800),(701,13282196222757367775272),(702,9298140911124588765262),(704,765690009562390577),(710,11142342363015744405542),(713,9298240005718076661856),(714,7464550728467797728579036809797680),(716,71031550081331611405697138),(718,1080982120350957680),(724,579414578187675272741955616882),(726,96218878451851),(728,8670811988389457387634),(729,13960339651),(730,8855365002463449587776),(732,1121511768218574962),(733,8670956121169920614514),(734,16913408124),(735,911198831170220991801190776880),(738,100617126535303),(739,13578388967448719925321),(744,614091105937023891002551746674),(745,1597555),(750,1753203),(752,124259646742642),(753,13577312604387052888081),(754,124259109585010),(755,13577312604387119996975),(756,1121520566459342962),(757,986407080079966322),(758,6899911046515800735858),(759,986399381619105906),(764,27808651527886044909617183),(769,1017933926738862194),(772,34156139337725794375401519),(773,1135043461982617780),(777,193),(784,15053083658781287170102),(786,9298276030114432434290),(787,1139547610090455154),(788,1873559573903409231),(790,9298276030114096889970),(791,37783211921946417352228890),(792,264946977058590268120166260767),(795,986407080079450226),(796,129207314800787),(797,1099002568590942322),(805,581890458266250536891381235826),(806,8855148803294063091727),(807,9334903784442890092658),(809,4169256925423617753102),(810,9039899997201130422428),(811,1022419930287661190),(821,1634868793652772943),(823,986393881107906624),(824,963884133267914886),(828,15089887040847405711394),(829,2031798),(831,3514655),(834,842274297670066290),(838,2398324453952106733582),(841,932347939418136715),(842,96722773211589328304087096),(844,594278926414552331282430550159),(846,1099002566443196530),(848,9335110950026084720754),(849,3547423),(850,846779546565165170),(851,614054529363309102598229131288),(852,12765561280206010277919),(853,842274297670320242),(854,87420772114478),(855,102816485294234),(860,1058449279075737739),(862,16644915306),(864,13577312604388730609711),(868,138555109695602),(870,34155069282443883503108113),(871,3383607),(874,3416379),(875,986406527370879090),(876,8338770595064497520754),(877,8670816494190054449266),(878,9298176929482153582706),(879,8670956105778502721650),(882,846779546564911218),(885,4169432579004432842800),(886,1017933924859535474),(887,747788326878469900157426458666),(888,1121520564311597170),(889,711649014735487006),(890,80273610948710),(892,37783211944481458322112560),(893,1080944184179867760),(894,209463072481311),(896,13825368142),(897,1017933924591100018),(898,34156139369251542462447686),(900,3481935),(903,37783101309053562094215197),(904,623996740100554288130782445682),(911,986403780672577675),(912,990912328974811250),(913,1116972981198831736),(918,842273747041992818),(921,846779546565034098),(922,14362787926),(923,3383655),(924,8855364996965891448886),(927,93469629595694),(928,34156139382775536758947882),(930,111527207249060129654824974),(932,1032495794575179479080858001434),(935,1053922586415644778),(938,202866405638224),(943,134155586125907),(944,1917155),(946,6973225079970122293279),(947,15100985398),(948,4169450606597081890863),(951,9298239982621621100591),(952,977334450822307866),(959,37783211994004011390222362),(983,414381199000559647),(998,7158178969948368552070),(1016,4169319980767075622929),(1017,1080992017566744744),(1035,581900130890490747562029564038),(1038,819735405792378934),(1040,837749804301860922),(1042,864771402066083904),(1043,4169450593402942357552),(1045,927821796849270862),(1046,28789956634),(1049,981864992377716826),(1050,1008886590141939808),(1056,2951834876848101343246),(1059,9298167939323516395550),(1064,1135006073687965820),(1070,4169432588352093806640),(1072,6825804271210400849968),(1079,355825057190502431),(1087,4612122917624391098399),(1135,123617277192009961460531234),(1136,4612172457219889520669),(1160,14631485530),(1161,176482018385934),(1165,14362574876),(1218,16644964464),(1220,1441220604597854264),(1221,436897547735523354),(1222,113813011112078),(1223,2031830),(1224,15033376864),(1226,3383611),(1230,3547457),(1231,3383583),(1235,3383599),(1236,1085496714557874315),(1237,157236270161951),(1238,11806425149669825175577),(1240,292766964349394970),(1244,8264979067335235330075),(1246,16644833376),(1250,279803768724178326555627741209),(1251,1080943082252017745),(1253,981886980193509403),(1255,11843372707404541820988),(1256,2072758),(1265,1441214007528063023),(1270,16644522042),(1271,136355549724784),(1275,31738103154494604124217358),(1276,16644571200),(1277,16980115520),(1280,1288079525166702606),(1284,14630723674),(1287,1062978716488294539),(1288,15705227370),(1290,2398346977998698528794),(1293,216198623187427342),(1295,292766964349394958),(1297,3121505),(1301,3514721),(1307,157786428899408),(1310,3383643),(1314,1134987379708313724),(1315,14765744323),(1316,8855491084563197567006),(1317,138555109851260),(1319,3547439),(1321,138552827887740),(1322,282280555164973319511150526504),(1324,3416445),(1333,123157516910679),(1334,968380584526340234),(1336,2398346971951317434382),(1337,3383631),(1339,3416411),(1340,968388282987126926),(1343,3579060207453001211918),(1347,124806851977354),(1351,292764765326139406),(1352,9298140900131283918875),(1355,932347939015483531),(1357,837756402579324955),(1358,69291121041790809157195973726378098714),(1359,3481969),(1360,1135030266030686301),(1364,3383659),(1366,1441187618644942865),(1371,11142315338119445266446),(1372,2398346971951317467150),(1375,4612231007314721120316),(1382,1715904447336824858),(1383,129207784136843),(1386,129207784038539),(1387,1139543212648317098),(1388,1058448728581857422),(1389,1661890389269217327),(1390,3357600188380226125855),(1391,10551947481162623344671),(1394,96218677321870),(1395,14698438810),(1398,14020088508102268911676),(1401,13577366650333239574576),(1402,14161338506),(1403,120960977551507),(1404,37783101295536166142435376),(1407,12483739706),(1408,4169432588351825379376),(1410,7084387452663326171179),(1415,6715263390866586460175),(1420,120410617782426),(1422,132503030833198),(1425,986391685037965471),(1426,13356005721448725102666),(1428,71032730812578761746538634),(1429,414381198463688735),(1431,14631223386),(1434,12765709902292852490266),(1438,13577312604388663763017),(1446,932325396946477102),(1450,103366643761299),(1454,15704965226),(1455,130306826453197),(1457,37783101309056311880015901),(1468,118761685926023),(1469,118211393175687),(1470,37783101309060161311834191),(1472,1585329197751697487),(1473,111225344855148633803726895),(1475,11142189240628413808657),(1476,8670987639222433071242),(1478,6715317473095985897526),(1481,4612172460518827057181),(1485,113808983597131),(1492,1288079523287638030),(1495,309519165923766794971811274812),(1496,4612122917624860860447),(1500,292766964886265882),(1502,9298240006267967611082),(1504,7158129430352400441490),(1507,1711489362825216060),(1508,76169411027718040785748122),(1511,12765628834750780817487),(1516,1585329197751664719),(1520,29058392078),(1523,1135043461982617789),(1525,436899746758778906),(1527,1974454),(1530,1116992773347090489),(1537,12987070831177098764368),(1538,1441220604597854256),(1541,827009236169938983353821290570),(1543,1585320400987488281),(1545,1558361475654434842),(1557,106664641511558),(1561,123616834470152191827386402),(1569,7158124910807975280774),(1571,1135039063399309484),(1572,118208171425816),(1574,11031603344631304355874),(1577,76171182131347188388020378),(1578,56523849801464234482458638),(1580,932325396946477086),(1586,12885614656),(1587,14362869824),(1588,16107880560),(1589,711647911263723535),(1592,12886392896),(1593,13825917006),(1594,15033876576),(1596,16107618416),(1599,842268248410013742),(1601,1753270),(1602,7600896314770914394139),(1603,8855274911783164182555),(1604,119861130215514),(1606,12215107614),(1608,16912924796),(1610,13825138766),(1613,7600923336362504347663),(1614,837768498281513018),(1615,986391134678106271),(1629,4169432588352093814832),(1630,828762948696866863),(1631,16912449657),(1632,12322906976431257542726),(1633,12322906976431257542670),(1634,986391685037899935),(1635,1135026963334570077),(1640,65289927304997658451706002),(1642,932341341542989959),(1645,10604142622),(1649,14362591262),(1658,1013423729169260689),(1659,131953610063959),(1665,16913465468),(1667,579421832738865784024302960774),(1671,7600878300365559554063),(1677,37783101309056312685486140),(1680,100065759387672),(1681,58639691477383589835980938),(1682,7158160955549053730954),(1684,1080969473349263407),(1688,1116991675178483832),(1689,1058463574068936843),(1691,981871590655615114),(1693,1058460275534192779),(1695,124806650757288),(1703,1058466323049701515),(1706,6899906541816393212043),(1716,16644292638),(1717,66195846802871445708161179),(1725,14630674522),(1728,12483190842),(1729,824254950418817166),(1730,8265123242997524987979),(1731,16644497567),(1732,15704416362),(1734,3948017612972643278879),(1739,12215058456),(1741,1491059),(1742,1008905284121591904),(1746,27505239328232134907518990),(1747,98967590600806),(1757,1441214007528095791),(1761,2914842299064660647967),(1762,157235464757279),(1763,292764765259030545),(1764,873798944500736138),(1771,2914878330610391531537),(1774,1062978719373934731),(1775,7158165463545855164550),(1781,96723363809133160428929071),(1783,34155733486838174628380719),(1784,12214992912),(1785,12885426231),(1787,16913186940),(1789,9298239962829606887517),(1791,11584825526706659303450),(1799,8855491110951476633678),(1802,9298212975316300472413),(1805,1288061931101593614),(1809,8855491099955487432747),(1810,7600896314764337471503),(1813,7158178974346951868550),(1815,16644685902),(1818,12885844032),(1820,136353804714048),(1823,9298086840441269624910),(1825,1058466873409659027),(1827,16644784218),(1832,940910601039015841510602686524),(1835,1585335794821455960),(1850,1058460275534078091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1566cd80c11905 0x41c09f80490ec2 0x390c40b40398072 0x2bdc01c81af0072) (w 0x3ce30d801c8093 0x302083c46509d1 0x3c464840c189a2 0x1d144fb85cc8227)) (q (w 0x315408481fa8273 0x57c2de876e82bf 0x62446682a505ba 0x636458806500f2) (w 0x1dbc330812312f1 0x1aac34281cb1436 0x19403c8189031a 0x38c3e3418d9162))) (q (q (w 0x25e40af82ed1496 0x251433386630ede 0x62446682a5031a 0x49c458806500f2) (w 0x1a14109415f861a 0x13ec6098310831b 0xd6c1338ad90ec2 0x267c49a8a770dc2)) (q (w 0x58c1a5804f0d36 0x1cb41218109148a 0x1a140c685670652 0x57c0c488cd054a) (w 0xca40848bb8809f 0x214410683210e5a 0xb7468182f705fe 0x62446682a5009e)))) (q (q (q (w 0x2f22027c06502be 0x84c5228349026e 0xa940c480e501d6 0x340c17b82ff10a2) (w 0x17b20afc04f102a 0x1e7c0b88bc9037e 0x7fc10c81271bae 0x29141948137064e)) (q (w 0x57c0728685031a 0xa94027881500ca 0x263a027c189119a 0x706078815f8cc6) (w 0xa3a0f2c5f10ebd 0x90e10e823907aa 0x2312125c2fb1cad 0x10bc1184289960a))) (q (q (w 0xdf431a88f4851f 0xa6630d860f0926 0x6ac37a81af06ee 0x13dc51b8a008357) (w 0x1bd430a81aa85db 0x291c28c843c8357 0xc2610e8ddc85e7 0x2f6415b83b100c1)) (q (w 0x1b84392835b06ba 0x330417785ca80c3 0x2252177c70d0eb6 0x29b2185c8bb0242) (w 0xf8407d433795ce 0x8e61f1823881f7 0xd160d781ad0c59 0x49a1a4c7610a99))))) (q (q (q (q (w 0x117c13d434d84ba 0xda600384a486af 0x224093436b873e 0xcde19b8c9e8113) (w 0xd6a106c20d024d 0x7bc093436d865a 0xdbe4dc892483df 0x5e61b781791289)) (q (w 0x5c1ba81ab0b3d 0xdce14186fa86e3 0xdee0d181a104b1 0x18621780610b99) (w 0x14da197c095065d 0xc121bec42b0a0a 0xb9c33c830585f6 0xe16353837f86fa))) (q (q (w 0x1b841b6875100c1 0x13a407d821680c3 0x13c411740fb825e 0x1fa464381011c36) (w 0x10bc421894d0506 0x85e0b080790462 0xb02141c2711429 0x210a1b6c1ad035e)) (q (w 0x1b220d0c1a10b1a 0x7fc12e438985e6 0x8d613c823484bb 0x28f452c8193076d) (w 0xcc437086e3132a 0x4a408b836a8327 0x4a60908e46822f 0x21a1b5c0f10245)))) (q (q (q (w 0x4e20adc15b14f2 0x250a1c6c27100f2 0x263c32d84d90cba 0x24ea1c7c9790cf6) (w 0xe3c307865d06d6 0x16021cbc67b131e 0xe5c65f439b83fe 0x6b4160438f871e)) (q (w 0xe5e381803901e2 0xe5a0acc16102b1 0x6b21cbc039050a 0x49a1cec311047e) (w 0x13c414643a18682 0xe965ec8b81094e 0xacc13a82770005 0x1b841db8c051b76))) (q (q (w 0x88c34d899f0daa 0x48419885311356 0x250a1d3c9710007 0x26ac34d82cf0cce) (w 0xe9c45789330662 0xb344aa83630b06 0xe3c45789330cf6 0xcc455f8990874f)) (q (w 0x27b43338a090757 0x183c4a380028763 0x24ac1668583130a 0xe9c4f683b10c1e) (w 0xe9e33d8363071e 0x23843ca818b0fc9 0x199c4c285a30d9a 0x183c495833107a2)))))) (q (q (q (q (q (w 0x98402c8c428317 0x49c5a6834119ea 0x99c13c82710f2a 0x199c4c285a30176) (w 0xeac0c58e2f02ae 0x56430788e51256 0x27b409483310d7a 0x263c1b183a7071e)) (q (w 0xfac41040bb8cf6 0x4a628b80e901e2 0x1c8c28983eb0691 0x45c01941598fda) (w 0xdac3078a9b1276 0x145c08380f102b2 0x4241c4846501d2 0xd8c31f810f131e))) (q (q (w 0xe3c4f681610176 0x7a411483848067 0x1c941898c050566 0x1a6c4cf86d50dc2) (w 0xcc40b18bb90446 0x43e166884b12aa 0xe2408783971219 0x2f1c058410f82c2)) (q (w 0xb0425e87610be2 0x1b5452c83130522 0x1a6c0b140b188ca 0x43c4a180b18162) (w 0x43e19881610712 0x183c1b580b11275 0x43c19881610712 0xd8c4f68033131e)))) (q (q (q (w 0xce33d80bb071e 0x2caa058c22f02c9 0x2ee27b887f1736 0xd72019c03313f1) (w 0x1dc0b3410f84ee 0x31444d411780f6 0x56616786e2818b 0x14ea087c2df021d)) (q (w 0x1c9a0c5c5371446 0xca0f4c537059e 0x196427342298cc2 0x986217887e845f) (w 0x1c046c0822f0922 0x8be6bd82290066 0x18f42c0856f10b9 0xd0c23482f7043a))) (q (q (w 0x8446c180f1193a 0x147c1e3878500d2 0x2e0439286591132 0x90c08842b39156) (w 0x7541f181630212 0x3c43c283431b06 0x30c0b3806900da 0x2e0439886a30566)) (q (w 0xcc32c88b109ee 0x4e2088c8ab1132 0x584712824384e2 0x442159c8ab1136) (w 0x49c32c80af01d2 0x229c44d80c50566 0x752088c03302c2 0x3c4149834304ce))))) (q (q (q (q (w 0x23b44b9846f0822 0xa4e0908529085e 0x166c20c85a107e5 0x1a7c1e48a9f0e12) (w 0xace0908a011082 0x12d4351841305dd 0x262c5f581c5096e 0xcb422987c71356)) (q (w 0x34fc56e85b901c6 0xf141088d830b02 0x8742b082b300d2 0x4840b081130686) (w 0x196447c896512e6 0xcc427b81e88227 0x196407482930226 0xd0c10e85808227))) (q (q (w 0x1a437180f1180a 0x243c198846f059e 0x1964089890911a2 0x4e4030411381d2) (w 0xdec0e3842f04e2 0x1a7c4cf846f098e 0x71e3118adf00f2 0x56619881591809)) (q (w 0x24241388659121e 0x44e0898127038e 0x7432c8bb11bed 0xcc0888113038f) (w 0xbe2088c22f0452 0x13dc5be85370abe 0x31445486591162 0x44e453889b1156)))) (q (q (q (w 0x7a600a85ad02a1 0x1a7c22987091815 0x2f6425389ab038a 0x13ec4b9847f0e4a) (w 0x9846c68966838b 0x44c32c81c509ee 0xcc437e8aec838b 0x241c484890f0afa)) (q (w 0x71c08981c50cb2 0x8a401981110226 0x171450788328223 0x301432482670b42) (w 0x1cc4393899d14b2 0x2be2089c3311702 0x15bc10e807d0b02 0x11a417b863d050a))) (q (q (w 0x10641ca82a8838b 0x1a7c1eb87090dfe 0x4d207ec16701fa 0x1a40e3c2111b06) (w 0x1fc43c881c501fa 0x3f61988583124e 0xad20e2c11d125e 0x1c943518a73022e)) (q (w 0x7142538bd90e62 0x24bc4938831023a 0xec14241178b06 0x1404282892b01fa) (w 0x24d447e80e90226 0x24ac08b87710cb2 0x44c2808505030a 0x24d447e892f01d2))))))) (q (q (q (q (q (q (w 0x3c441940fd8cb2 0x196407480fd0ac2 0x227c0b08659014a 0x23f4497838d024e) (w 0xafa07ec92b030a 0x19142e389890576 0x267c52c8a9f0dc2 0x59c1e3869b0d3e)) (q (w 0x16242b641138662 0x1d6c3a880b90e6e 0xe5459e81d30e0a 0xa8c15686b30ae6) (w 0x9d413b838d05ca 0x45e08c811d104e 0x1ed2089c0770225 0x267c39280e306fe))) (q (q (w 0x249c41881631772 0x9d408981170662 0x1414280882704ee 0x24d4198818b0b46) (w 0x227c16686230cb2 0x249c0c288fd125e 0x3f4496892b1062 0x8bc08889110066)) (q (w 0xc4a240fd8452 0x8a449f86150cb2 0x228416680330b06 0x3f449289371276) (w 0xedc13b8a548007 0x1a6c10186d515ba 0x26ac29882230302 0x19644a28331059a)))) (q (q (q (w 0x24fc6c28925126e 0xc49e83f50452 0xcc07e88a106de 0x18a207ecd9b0007) (w 0x324419884f7059e 0x2bfc32c8c7318f2 0xcc07e8229165e 0xe0018c750006)) (q (w 0x321c6fd80b10fd1 0x2c64a6884302c2 0x1ef42fb82e70089 0xea416a80e31866) (w 0x209c3f284f101f6 0xcc42d18b631a36 0x9346c4865912ca 0x14cc01980f10dea))) (q (q (w 0x251c00180e91b02 0x124421786151076 0xd403040458452 0x20ec022812704e2) (w 0xcc31186150922 0x1c042ee82291b02 0xef41b340358ba6 0x21c2f581d9002a)) (q (w 0x3c4071817507de 0x69c07481291632 0xe72022c4650b72 0x262c27884a70c6e) (w 0x1d8407dc46517d6 0x11408480fd838e 0xa3c034806d0f0a 0x7423280e90b72))))) (q (q (q (q (w 0x229c45580c50c36 0x116019866102c2 0x1b403d80fd0f29 0x10bc147806900ee) (w 0x188c41d895f0c42 0x3a424b8661059a 0x7a2062c4650b72 0x16e4330859d0b76)) (q (w 0x4bc2ce40fd88ca 0x2c407e85288223 0x1964330828f0462 0xcc01a800308ca) (w 0x3f62dd82208163 0xb0436b82d904c9 0x3c407e876107de 0x3a42748b190a5e))) (q (q (w 0x1a42328659034e 0xc242d0831e8227 0x88407e85290f3e 0x45e03480f1038e) (w 0x42c07d842f0fd1 0xa44084827f025e 0x45c07887610582 0x314058806d0226)) (q (w 0x119407485b90cb2 0x114019866102c2 0x952058c003006a 0x2bd410e83090b02) (w 0x16e417b829b05b6 0x4243bf40c5838e 0x124c27482910be2 0xc0c0a340fb8622)))) (q (q (q (w 0x1dc08c807b04fa 0x1b546ff407380e6 0x2ee4181869b1866 0x114c039898b02c6) (w 0x13c4280850501f6 0x25742d18d1b104e 0x37dc19880c50ec2 0x1a403687950cb2)) (q (w 0x10bc4a3883b14fe 0x2c400e8c690c36 0xc01a8661008a 0x346c47440458066) (w 0x6ac2cf84f10662 0x291c17988ed148a 0x4c00b83751132 0x19840228379001a))) (q (q (w 0x116001803302c2 0x119414786611155 0x1ce03c88a701e6 0x5d443783910bd5) (w 0x13bc58c83c901e2 0x85a03dc46502c2 0xa3c03d86610222 0x1cc03c846501d2)) (q (w 0x10bc3308c6880e7 0x1cc00e807914fe 0x814198862e80e7 0x29142f8810909e2) (w 0x291c1798b890e9e 0xdd444c814515ce 0xde40068013002e 0x584022812700e6)))))) (q (q (q (q (q (w 0x5e00180350066 0x1a6c2dd8a591ca1 0x3c427881671056 0x5840848c85020e) (w 0x1ce0cc8126808b 0xd6c6dd882b04ce 0x5944cf86e101e2 0x243c1988909008a)) (q (w 0x16ec48340459136 0x3c4093882b05ae 0x24040848c850226 0x196448780e91136) (w 0x38fc5f540b191a2 0x3c40e380fd0a52 0x1a407488d102c2 0x13c45668646818b))) (q (q (w 0xc4407d85f10522 0x11943b08e0f0c76 0x94207ec659121e 0x3f40628127105a) (w 0x243c19880450162 0x16e433089090cb2 0xcc0b0846501d2 0x5c48280f31136)) (q (w 0xfd400bc003006a 0x14bc11c8c46806b 0x16ec0cc83090202 0x11623280f1106a) (w 0x30ac16c807d04b9 0x9d43c980b901e2 0x15e43ba826704f2 0x3ec2f884f10c8a)))) (q (q (q (w 0x1d842c9863b0582 0x24fc49b82cd008a 0xcc40d380e908ca 0x228446e8659128a) (w 0x1ec4898dba808b 0xcc402281270aee 0x5840748659128a 0x24fc47f88dd1142)) (q (w 0xd449d822901e6 0x5e0018033002e 0x5c001853300a9 0xe7c0508368806b) (w 0x4c1b84045810e 0x9c455400d801a 0x4e44f87851162 0xe042d9869902a5))) (q (q (w 0x75c09340278706 0x1ee10d812680ab 0x49a03ec1dd024d 0x2440934095812a) (w 0x28612f81268123 0x49a058c219024d 0x25c093408f811e 0x2e654b8126812f)) (q (w 0x17b2062cae5024d 0x310c09340fd849e 0x42e22181268203 0x49a088cbc1024d) (w 0x348c09341199652 0x4a66928126823b 0x49a0a3c2cb024d 0x171409341619ad6))))) (q (q (q (q (w 0x60666a812682eb 0x65a040c081024d 0xa040934185849e 0x65e12281268317) (w 0x49a0ccc9a9024d 0x754093418f831e 0x71e12785a8838b 0x49a09ac135024d)) (q (w 0x40c09340d181a2 0x74e1a581268207 0x49a0a8c151024d 0x2ac093417382e6) (w 0x33606681268157 0x49a0eac1ed024d 0x192c09341d78a92 0x776349812683b3))) (q (q (w 0x49a042c085024d 0xa2c09341b38366 0x7b63e6812683d3 0x49a00ac015024d) (w 0x22c09340418082 0x5360a681268117 0x49a051c0a3024d 0x2cc0934203845a)) (q (w 0x84619781268167 0x49a08bc117024d 0x23469941138226 0x361bc800c811b) (w 0x12204fc5a1013d 0x49e1f2820b177a 0x82e23780690175 0x85e30982331009)))) (q (q (q (w 0x2ac00380c30949 0xcc40e440ab8746 0xcec05441c9902a 0x161c20b40a98b46) (w 0x2e1c2f1806f0866 0x8660198d6880df 0x844de421b8c26 0x86c0668030843b)) (q (w 0xe8410e42238052 0x1bd210ec2230cf6 0x1964057861501d2 0x65c29981270106) (w 0x88e6cd821d0cb2 0x88e11180cd1b35 0x402116c6590439 0x2394041803901d2))) (q (q (w 0xeb41cd8578845f 0x8bc49589cb09ee 0x229c4b283310b46 0x352117c6131186) (w 0x8bc0448795138e 0x230c4b2893b1016 0x12442ee8615114e 0x874309822d1b12)) (q (w 0x4a2111cd9b0446 0x42e08580970072 0x88c094c0ef0bb9 0x82c44042239b36) (w 0x220c1118c830036 0x21d411688930fea 0x8b6014861310ee 0x3a433883e5015d)))))))) (q (q (q (q (q (q (q (w 0x20c32c81970686 0x65e0a9822d043a 0x54c01c87030201 0x1060208150845f) (w 0x5430980e30339 0x54c0ab81010082 0x65c3b080830de2 0x2bc116821d0446)) (q (w 0x20c0cb8761045e 0x874111822d0cb2 0x3431c834282a3 0x3520cbc6590106) (w 0x20d400c88250876 0x1c0c3a78821148a 0x184c1b981970ec2 0x2ba0cbc6590106))) (q (q (w 0x20c006834301d2 0x8b432c808f032e 0x544044821d0446 0x8be0ab80ae833b) (w 0xd8400c42319042 0x8444198a45106a 0x8bc047808900d2 0x65c10b819d0462)) (q (w 0x19640a88089011e 0x874111822d0106 0x23e01480308033 0x149406941518032) (w 0xb6425e819f0a2a 0x5439f800701b6 0x16402683dd069e 0x51c00781050082)))) (q (q (q (w 0x1d8437880ef0ce2 0x20c32c810b019a 0x88c00c809702a2 0x301200cc21d0c26) (w 0x198c019404d8326 0xa41df80190c26 0x184c331821881a7 0x96a0a3c019020b)) (q (w 0x3bc0af41519a0e 0x6600c80d3028e 0xa41df86130452 0x51e330836281a7) (w 0x2c74020415f8032 0x4600c818f0022 0x54c0a881570201 0x546231827a8083))) (q (q (w 0x6600c86610435 0x3c00880ef0291 0xe843b0810b0082 0x57c00c8097019a) (w 0x184c144400f81a6 0x19ec6c3821a8023 0x6c16788808033 0xcc46028c830dc6)) (q (w 0x646cd86591126 0x223413887f510ea 0x3c014861310ee 0x25e32c80188083) (w 0x6402086631105 0x198400c40418052 0x38d2020c041019b 0x13dc02640d38c26))))) (q (q (q (q (w 0x1854138892b12ca 0x3c29981850922 0x34c04b8cdb07ea 0x3a4410404d9b02) (w 0x6404180390217 0x54e2b780fe8293 0x10a428a845f1976 0x30c4c68423010e)) (q (w 0x1cc4009415f8032 0x4e034807f17c2 0x10a422082490f09 0xfa4009842302be) (w 0x22544558271001a 0x227c27b800f0c26 0x740a4810b1162 0x1fdc45080970c36))) (q (q (w 0x640208083114e 0xa0c3374013809a 0x10142cd842303fe 0x4ac023852f16be) (w 0x11ac0a8845b0212 0x1241b98343054e 0x3c309803907ca 0x11e00680190106)) (q (w 0x22ec05280050175 0x184c3fc88bd119a 0x117c0a98af8800b 0x108c04384290a2a) (w 0x9c400c80c3131a 0x27c3c84049801e 0x124028807f0b36 0x24d460286e7153e)))) (q (q (q (w 0x3c13883e9001a 0xcb40f18678813f 0x2b743f982fb0656 0x38c07f87c71316) (w 0x10a427a851508be 0x2634211815f010e 0x3c13880190186 0x21e4ac884f0242)) (q (w 0x166c3cf85a1061d 0x3c043805100fe 0xd0c04f812107d2 0x11c006808301d2) (w 0x11c04f81590032 0x6404180e90686 0x1460078271001a 0xcc4024807f02fd))) (q (q (w 0x184c028836f128a 0x294074834307d2 0x4c023800f000a 0x25c00c80410106) (w 0x24ba028c04d001a 0x14449f89730416 0x1040268047000a 0x122028c0970026)) (q (w 0x2014119881518b2 0xd0c1f48051101e 0x64041861301d2 0x11c00280a5001a) (w 0x25c0098041009a 0x1e7c0ca859a8093 0xe2c006840d02fa 0x1d412b405187b6)))))) (q (q (q (q (q (w 0x1a7c2cd84c70b42 0x2f8450081ff0eb6 0x24d402880691b4a 0x9c41ed881512ca) (w 0x166c0ff80ce80a3 0x34206817d0f22 0x1da203ac3db0716 0x7fc2b2859b0b42)) (q (w 0x1d40348ab914e2 0xcc41ed82cf1256 0x301437089a70dc6 0x3a462c407584e2) (w 0x184c03a8233081a 0x3c02880a50082 0x5fc034840c80eb 0x2014492836f1402))) (q (q (w 0x3014370899f00ea 0x184c13880510662 0x104023800f000a 0x1240268013012e) (w 0x1a4206864c80a3 0x24fc4b9892f08de 0x140248051101e 0x1340098097008e)) (q (w 0x643318041001e 0x4e16b8964800b 0x12446c4861504c5 0x25c002800f01a6) (w 0x10c179827e808f 0x1c0c41a88210dea 0x20c00786130072 0x143b080190082)))) (q (q (q (w 0x9b40da4049808e 0x74455b825305c6 0x2f436a8168809b 0x22540b187af0d36) (w 0x14630988bb0616 0x14d459e83cf08ed 0x28ac3a884d7166a 0x1afc36189a714ee)) (q (w 0xcd41998051009a 0x23342d184f7075a 0x55c412803b012e 0xc2c45d861b003a) (w 0x230c4628011117a 0x225441188bf118e 0x3c00c80830c26 0x10400280470092))) (q (q (w 0x15942b487408023 0x14d2028c2710b1a 0x28ac52c80758562 0x1d643a98437086a) (w 0x91a03fc5c91976 0xfec03a4087933e 0x21c03ac7250eda 0x1fc2ba8573036a)) (q (w 0xcfc04fc33b0672 0x25c45885a309ee 0x229c450889f04e2 0x207c45188a91156) (w 0x3c00c86230c26 0x10d451e82ea8177 0x48437086f9086e 0x301419882b90076))))) (q (q (q (q (w 0x25b43a78e15125a 0x115c35440bd927a 0x1a6c1578a7709e6 0xbec5808163086e) (w 0x73433c80e30f8e 0x163402685a50aca 0x2564427803b00a2 0x26aa01dc271040a)) (q (w 0xcb401d86c30cfe 0x2a4449a8a150656 0xee007820504e2 0xcc42aa86f9124d) (w 0x184c021803b05ae 0x3c13880190106 0x251c009403b82ae 0x2f410281790076))) (q (q (w 0x9c404b80af02ae 0x64041800f081e 0x11c02480110176 0x17e2009c041000a) (w 0xcc427b862f03ca 0x24bc0f5865912e6 0x2ec009893f1c46 0x6400780490022)) (q (w 0x4602380050ec2 0x203416b86591029 0x201c3fc880f100a 0x6430980110fee) (w 0x2a2002c00f000a 0x6b42414011856e 0x20d2009c145035e 0x198c00c403b8086)))) (q (q (q (w 0x23c002c0cd000a 0x23407283428083 0x104041865901de 0x9e00c8005004e) (w 0x223444582d702d9 0x21dc43a88851106 0x6400780290c26 0x186c0644041804e)) (q (w 0x1430988c30087 0x10c45340478082 0x12024c041000a 0x14b2026c04101de) (w 0x244430d833103e2 0x746348a111bee 0x12401d8039009a 0x64041800f0c26))) (q (q (w 0x11c0138041012e 0x334002804101ca 0x86a002c0190cc6 0xd43fa400f8cb2) (w 0x14014861310ee 0x184c00b8cda8033 0x660698019000a 0x21dc3fa80230005)) (q (w 0xe00280290c26 0x16e4147806d022d 0x186c00e80e908ca 0x1fe4463866d001a) (w 0x3c45e8005116e 0x184c00c80031186 0x8c43f88ba8047 0x1fe445e88cd0b6a))))))) (q (q (q (q (q (q (w 0x3c0028613112a 0x544ce81c88047 0x1bcc2dc873100e6 0x3a40788465074a) (w 0x1fdc006861319c6 0x5640780050ffe 0xb740e281751bbd 0xae414380e904ce)) (q (w 0x544018233014a 0x203c4028815085e 0x1400b87f70ffe 0x64001866d001a) (w 0x36011800f0c26 0x22ec007c465051d 0x7432c88cd05da 0x16d464d803314fe))) (q (q (w 0x231c3fc88b7117a 0x140068613112a 0x28ac1d240158032 0x301415c86e91006) (w 0x86c32c881519c6 0x203c402842f04e2 0x5c3fb87fd0ffe 0x3400c8003002a)) (q (w 0x22ea006c0050c26 0x1445b830b013a 0x4bc15040158c26 0xcc232828f0226) (w 0x5c45e88b7116a 0x18c2011c0050c26 0x22ec27b8b7d0ac6 0x2dc30d801d0046)))) (q (q (q (w 0x16d44618659119a 0x231c45b88bd118a 0x184c0198017112a 0x640018005001a) (w 0x3ea013cd690047 0x338c19884650ec2 0xcc468d84f1108e 0x9c32c88151492)) (q (w 0x1ffc4078805101a 0x184c01187f70ff2 0x8e00c8005001a 0x29fc00a800f0039) (w 0x22f446285b51936 0x184c00b88c7116e 0x640018005001a 0x196440940038046))) (q (q (w 0x10bc16b81f5102a 0x1ffc4078805101a 0xc3fb88070ff2 0x14309800d0046) (w 0x366c006c0ef0007 0x11ec092400f8bba 0x184c0068876802b 0x184c46180f30052)) (q (w 0x5e0478002801b 0x263c00cc00301de 0x35420e891a8047 0x52013c5a31726) (w 0x9c1ad8a1104ce 0x1ab46078731133a 0x1bd43de8331085e 0x186c6fb88a7120a))))) (q (q (q (q (w 0x196407580e501b6 0x740068003000a 0x3601180170032 0x220433d82b902d9) (w 0x21d439c801b04e2 0x14014861310ee 0x34007800301de 0x319200ac98f001f)) (q (w 0x5e007801d0c26 0xb12002c0051929 0x2f6460184ab0936 0x182437485ab1456) (w 0x1841988c0514e6 0x20ec4a382d70572 0x196430d8df7114e 0x5c1388005085e))) (q (q (w 0x3c00e80150c46 0x3bc4464005801a 0x31a40018029000a 0x10c49d4005800a) (w 0xa400288830006 0x19ea002c1050007 0xc33180051b0e 0x161be83048007)) (q (w 0xa006c1231069 0x3e1868003819a 0x99c2e6851f0ea1 0x28445b85b50f0e) (w 0x840f481810102 0x232c45e88c30ae2 0x19ec0c481030ff2 0x19b200ac00300f6)))) (q (q (q (w 0x1a940eb82a50c9e 0x541a9867b06c6 0x53200ac00300f6 0x5e00180150a66) (w 0x148c0f7802503b1 0xaac1a140198006 0x19642918019027a 0x560018017002a)) (q (w 0xa00bc2150005 0x133c001401980f6 0x8e09f80028037 0xa013c13d0005) (w 0x4ec00140298262 0xd609b80028067 0xa01dc31d0005 0x4b400140418636))) (q (q (w 0x11e09980028087 0xa024c3210005 0xc9c001404d864a 0x1b6007829680c3) (w 0xa039c2a50005 0x2c4001407b841a 0x23618c80028103 0xa047c0b90005)) (q (w 0x166400140978a82 0x2862d88002813b 0xa052c0fd0005 0xe1c00140a98bde) (w 0x2c608a8002815f 0xa05bcb550005 0x1c7c00140b998a6 0x2f614f80028177)))))) (q (q (q (q (q (w 0xa064c00f040d 0x46400140cd998a 0x34e63f8002819f 0xa06ac0f50005) (w 0x1a7400140eb9a9e 0x3d6352800281e7 0xfa07dc6ab0005 0x1b64001403f801e)) (q (w 0x3fe36d800281fb 0xa082c6dd0005 0x3554001410b853a 0x45636f80028227) (w 0xa08bc6ed0005 0x1284001411982c2 0x49619180028243 0xa095c7110005))) (q (q (w 0x1b94001412d8cae 0x4c60e38002825f 0xa099c72d0005 0x34400140ad815a) (w 0x4de0a5800281a3 0xa081c1030005 0x3c053413b8e66 0x29e35c8002801f)) (q (w 0xa032c0650005 0xd1c001413d83a6 0x5160ed8002827f 0xa086c10d0005) (w 0x5cc0014037806e 0x52e10980028293 0xa0a8c1df0005 0x134400141539646)))) (q (q (q (w 0x56611e800282af 0xa0afc1d70005 0x7740014161862e 0x216042800282d3) (w 0xa065c0cb0005 0x1abc001416d8556 0x5d6350800282e7 0xa0bcc1b30005)) (q (w 0x327c001417d862a 0x606342800282ff 0xa0c2c1ed0005 0x784001408b8116) (w 0x5360a68002831f 0xa051c0a30005 0x7dc00141939c56 0x2e0058002832b))) (q (q (w 0xa0aac1550005 0x7bc001402b8056 0x6761018002832f 0xa02fc05f0005) (w 0x174001404f809e 0x6360c6800280bb 0x4d2001c3370005 0x320a062c0d3018a)) (q (w 0x19ec08b81ab0156 0x2046cd80150ec2 0xb0401d83ee81a7 0x1d8404080d31906) (w 0xd1201dcd9b002a 0x11940608603003e 0xb04055801a803f 0x1d8433d8c830072))))) (q (q (q (q (w 0x8fa055cd9b002a 0x119400f860b0bc2 0x7e200fc6030c76 0x1340838b1902ba) (w 0x18d431b40c188ca 0x7f406080230036 0x1d84160863b003e 0x2ac01d8d9b002a)) (q (w 0x263a00fcc8313a2 0x1d841b180730582 0x43201dc015003e 0x66a02ac2ff00aa) (w 0x61407b810b01ae 0x1540c4807b032a 0x1bd2055c01f0076 0x9c2ee861501e2))) (q (q (w 0x7c0558061027a 0x30600f803b006e 0x90403e80250699 0x1bc409e83510372) (w 0x1cc058870301ea 0x15405581370182 0x62400a87610076 0x4fc56b4015803e)) (q (w 0x19ec3308014803f 0x52429980a28077 0x1f600c80d10266 0x7c1a8816d0375) (w 0x46458e80d50092 0x4dc03e8023004e 0x7e0c480190316 0x196c03980fd0c59)))) (q (q (q (w 0x7c3b083630cc2 0x1f601d80150cc2 0x52006c00d0e45 0x196c09240a3828e) (w 0x8c013800d0146 0x198400f876100fa 0x96a00ac0150076 0x254062401f805e)) (q (w 0x2bc0b98061035a 0x75404a801e805f 0x7e02480b70036 0x32201dcacf019d) (w 0x5b409640618456 0x5a40a6807d9a6e 0x5a400a8019005e 0x2de204ac67b1b36))) (q (q (w 0x55c0db80070166 0x1ec05e80f70bd2 0x1c18840a39906 0x28c017801f0082) (w 0x5a46cd80950ec2 0x65a003c67b002a 0x58c0b3810900d2 0x13dc29b87310d46)) (q (w 0x31cc6488b2f085e 0x544e8800718f2 0x1dc08d8060803f 0x47c6618b350b1e) (w 0x1a8c5398a3d1552 0x14dc68d87310e4a 0x10bc2d183d109ee 0x31cc5ae8c91165e))))))))) (q (q (q (q (q (q (q (w 0x1c646801f18f2 0x2fbc63a801513a2 0x19b40cc8d36800f 0x554207803b027e) (w 0x194099815f01ea 0x62400a801906c6 0x5e45f3401f800e 0x340c2812f02aa)) (q (w 0x3cc2f280f101d2 0x1d841b180730196 0x7e0038015003e 0xbe32c86610109) (w 0x99c19e89cf06b5 0x377c0c2808f0226 0x259404182f701d2 0x1060c488c30cb2))) (q (q (w 0xb2030c0890241 0x369c030879504f2 0x259446184f70082 0x177430a8d891256) (w 0x14cc01780550312 0x7c33081030cb2 0x1061fa8015000e 0x18603d81950309)) (q (w 0x82451e85df09a9 0x13dc5c0866b0e4a 0x3624495896507a2 0x40c32c86150e02) (w 0x14cc0178041002a 0x7c3308007003e 0x1a42c0404187ea 0x22ec0b2835b00ef)))) (q (q (q (w 0x267435187491006 0x2a845c087310e4e 0x13c00481090652 0x196406880f502aa) (w 0x1cc03281890032 0x18a2042c6610206 0x4241948aa1153a 0x18409980f502aa)) (q (w 0x32c04b80e908a6 0x5404287610c4e 0x40c032840f00e6 0x1c00f80410cc2) (w 0xd6c03b8ba8810b 0xca43a486e30d36 0x55402780090212 0x6432c80d101ea))) (q (q (w 0x26330810300e6 0x6740998151175d 0x3c4229807b0372 0x25c6ce804f01d2) (w 0x24f405e86270196 0x249445e80090ec2 0x62400a8085100a 0x40c032807300aa)) (q (w 0x1c00f80410cc2 0x26045898e800f 0x1ab40c94015800e 0x7e0cb80d10122) (w 0x106003808b1905 0x5fa03bc0811b91 0x47203bc077006e 0x1774065407b81ca))))) (q (q (q (q (w 0x1dc045801f0ec2 0x7e00380150082 0x442042c08b0bb9 0x21407a81410482) (w 0x11c03d806105ee 0x154045801f006a 0x1c00a804100ee 0x565f38482800f)) (q (w 0x2d403e401f811a 0x5402440358076 0x1061da8006802b 0x194299802f02f9) (w 0x2b52023c041081e 0x34409981930a66 0x10400381c1032e 0xd940fd40558032))) (q (q (w 0x99c0178d310322 0x6dc41281010136 0x8840d781b90376 0x9c01181190de6) (w 0x10400381c10312 0x15408480470032 0x35a44d889f8804f 0x198c194803504ce)) (q (w 0x9c01d853301ea 0x6402080070312 0x6602a8109008e 0x1a013c663000d) (w 0x179400f402f8cba 0x1041b180730276 0x7e01780190ec2 0x10400f83630265)))) (q (q (q (w 0xd7a00fc0070cc6 0xd60c482db0586 0xd8c09280c70255 0x643b08041005e) (w 0xd2017c01f0102 0xd607881a9036e 0x263a01dc2c71001 0x5540638179006a)) (q (w 0x1d841b1807301ea 0x64020802f003e 0x1cc2f28014803f 0x1d84020801f06c6) (w 0x24013802f0032 0x3222003c0070cc6 0x2639a8a53001e 0x36ec1158c4d007d))) (q (q (w 0x56138810f0b1a 0x660d181a11045 0x2de200fc1891c69 0x100406183ed09c6) (w 0x2c0f980170172 0x17c1a18145031e 0x366c07485330cb2 0x194a013c5dd06c6)) (q (w 0x461388a710022 0x42fa85010c85 0x179c2e38011086a 0x1cc43ad87750b2a) (w 0x259449d85a317c2 0x1e46c486151076 0x38d43808271059a 0x1c6cd81890c46)))))) (q (q (q (q (q (w 0x12441b18053004e 0x666d83630cc6 0x53c19481ff0091 0x2008c037143e) (w 0xdfc0e140018cc2 0x1c94002826904d6 0x41b140058dc2 0x3a402f83428003)) (q (w 0x198430b801d0a66 0x366c00080830cb2 0x10a43aa85e6803b 0xcf4021804d06aa) (w 0x24ec27b852d0652 0x19644b285a30cc6 0x746c4801f12be 0x3a437a80391256))) (q (q (w 0x366c0418615000e 0x633085dd0002 0x760c482951179 0x432000c00106c5) (w 0x141c387401f8602 0x366c0948000804f 0x6943b2818c8003 0x3714003402f85ba)) (q (w 0x35a401ac00100ca 0x1c4f186e1133e 0x1744fd8271005e 0x432d800700ca) (w 0x19644c7865913a2 0x1ec4170887c805f 0x267c6e28c72806f 0x323401fc9e30dc2)))) (q (q (q (w 0x402e800718e2 0x222439c81388083 0x9c403c8dc318ea 0xdc003800100ba) (w 0x1e8c17087f4806f 0x2fbc0208c71006e 0x199c63c40379906 0xdc6388007007e)) (q (w 0x198c5fa403f991a 0xde01b8c71007e 0x1741d284751175 0x27e430d86611172) (w 0x230c01a899f0e4a 0x13c03287f9117a 0xfe01780370002 0xd4412c81ff02a9))) (q (q (w 0x6340df81bd0396 0x1c00080a501f6 0x3c4005898e8083 0xd6419480ff0296) (w 0x131c370804105ba 0x1e401a869f133e 0x2e003800100ca 0x184440786611025)) (q (w 0x403284af00c6 0x129c1464043800e 0x37bc03184f1108e 0x20046b4866100ba) (w 0x403280070086 0x19a021c8050f46 0xd44138815503fe 0x6f40e58329101e))))) (q (q (q (q (w 0x3ec0c68661037e 0x10c16e81a5014a 0x1c000803f0016 0x152c005c02f006e) (w 0x2ab41398dea807f 0x1b8402082dd13c6 0xd434f899f098e 0x4032800700f2)) (q (w 0x199c017803f092a 0x2e0a005c0370016 0x1c524805d15b6 0x1d84058402f8002) (w 0x3ea021c001007f 0x278c12b82dd0396 0x11e000800704e2 0x126000865b00b9))) (q (q (w 0x11c024803f131d 0x267c26386e113f6 0x2c01a80790d3e 0x401b8065000e) (w 0xfc32c8d68807f 0x22ec27b8bce807f 0x1cc04b82c108a6 0x22f4462876100ca)) (q (w 0x401f804f0016 0xdc01a869b14ee 0x1d843128040809b 0x134023805d0cc2) (w 0x1e401f80730016 0x131c0008065000e 0xd44cf86e10d3e 0x14e633804d806e)))) (q (q (q (w 0x24fc4a680050021 0xdec01f804f0f82 0x267c3708053008e 0x1e401a869f098e) (w 0x1c01b800100ca 0x16026898f0cc2 0x182416e83290319 0x1c524805d005e)) (q (w 0x2014330800100ca 0x338c6b48001009e 0x2c01f80050ff2 0x2e2a58005806e) (w 0x267c26386e1008d 0x1c01a80790d3e 0x1254008c00100ca 0x4333805d0016))) (q (q (w 0x12005c005006e 0x16005898f0cc6 0xbe638800b81de 0x40398dc902fd) (w 0xbe0178c66806f 0xfe0778a870195 0x3ac07681ab0005 0xe019846501ce)) (q (w 0x87c40e84f71389 0x3b410788331892 0x11d4597404781ce 0x1ba45158c751922) (w 0x11c05383291b76 0x196402e802f000e 0x31cc00080050006 0x2fa023c67b1906))))))) (q (q (q (q (q (q (w 0x2a7c515817100de 0x385466389a714e6 0x37bc37086e70dd2 0x332026c42f13c6) (w 0x2c6402c81f902ba 0x119428b810707de 0xb846cb40538066 0x14c63a8c73009a)) (q (w 0x1740d386590062 0x11c003802f000a 0x2bcc449404d8002 0x1cac1708a9f1116) (w 0x9c42578c0f00c6 0x29ac1648d21085e 0x13439a865919ee 0x19ec0238007005e))) (q (q (w 0x11e20e833c805f 0x198c33d8661005d 0x1d84079402f8cf6 0x1640b5815d0caa) (w 0x5fc0a980a10476 0x1cc0028033006e 0xfa01bc001005e 0xbc0398005015a)) (q (w 0xba002c0370002 0x1d84065400b8016 0x401780050016 0x19433d4005806e) (w 0x1432c8001081e 0x103c0328c708017 0x320a017c001000a 0xf94054834316f6)))) (q (q (q (w 0x4005840f00ca 0x1c8201bc0050072 0x941ec842101ba 0x334400d80c30746) (w 0x19423281570582 0x320c01c8001081e 0x103c03280370ec2 0x963308001000a)) (q (w 0x56c22f853d06ad 0x1e5401bc40d0186 0xb843468dc700d2 0x1946cb80070c3a) (w 0xda01fc001081e 0x371c547878300d2 0x42078065000e 0x1cc41fd824a809b))) (q (q (w 0x287c5f0899f11be 0x2c3a029c27102ce 0x1940038069006e 0xf201bc001081e) (w 0x134174803700a6 0x2cbc01f881b110a 0x103c0328c911b2e 0x2c00382710002)) (q (w 0x402e8005004a 0x103c0328c8d005e 0x1b201bc001000a 0x79c2bd82d30362) (w 0x46c365873d075e 0x58c1238af30d82 0x1b9c4cf86cf153e 0xb844d6883b0dc2))))) (q (q (q (q (w 0x1c13880010c3a 0x134c296403d8b46 0x15d40da8b250672 0x14436082010abe) (w 0x2aa454f8163048e 0x1b84373899f134e 0x15cc03a403f8b46 0x6d427b807f010e)) (q (w 0xba4173833b1106 0xfc1ae835b0ece 0x168c00382710002 0xf444488851036) (w 0x2d746488d97165e 0x4002840f00ca 0x320c02e8037191a 0x142078065005e))) (q (q (w 0x94311800b0002 0x103c032867b0cc2 0x6ba005c001000a 0x49c0c380a90126) (w 0x4019803907ca 0x89425c8012804b 0x14dc2f885a10852 0x296451586f90c92)) (q (w 0x8d437186e9008e 0x13dc1708271135a 0x187463a8c7901da 0x2cbc6418c911b2e) (w 0x198c0188df3004a 0x19400386590cc2 0x40058005081e 0xe402b81308027)))) (q (q (q (w 0x1c20780650066 0x1400580130002 0x13dc023852c804b 0x19646488c75005a) (w 0x94597801316ba 0x103c0328c7904e2 0x4002800b0cc2 0x18743318007005e)) (q (w 0x5c45c6852c805b 0x324463a807109ee 0x2cbc0098b5d0cb2 0x19463c8271004a) (w 0x140058661081e 0xb4003802f0002 0x103c032802d0ece 0x19433d8001000a))) (q (q (w 0x160008005081e 0x140c4867b0cca 0x39c69d8342800b 0x3ac1b6400b8852) (w 0x141c9846501b2 0x4e33d8c830002 0x1432c80df0685 0x9406f800c804b)) (q (w 0x37c2e8400d800a 0x4540b0800d0cc2 0x3600280010026 0x1c6f9852718e5) (w 0x90a009c00100ba 0x21f468788890e72 0x17463a801310ee 0x4e64680070002)))))) (q (q (q (q (q (w 0x9650d82d1151d 0x16c214810917d5 0x6c1f4804b1cea 0x3840228357013a) (w 0x1ac6f8802d881a 0x4002802500d2 0x1c63c82711906 0xce419d82f0805f)) (q (w 0x286c50f8a8f039a 0xce00280f9000e 0xcc034802d161d 0x1c0008623000a) (w 0xbc44488851036 0x4c27b8c7104e2 0x324463c8c75165e 0x196400680071906))) (q (q (w 0x27e2009c67b191a 0x604091402d8022 0x44b8893f057a 0x21840c0402f800a) (w 0xf2c13880210ae2 0x1fe4402880b1026 0x5d432c802f005a 0x40098065081e)) (q (w 0x5541a84021800e 0x32f401581bf037a 0x7c06b80df0296 0x1cc00280070602) (w 0x4c010866d0002 0x8633d86610027 0x4cc0aa81430039 0x56400b85b70d2a)))) (q (q (q (w 0xbf417a81051a7e 0x131c370804105ba 0xd403c869f133e 0x1940068005000e) (w 0x4c000865b0cc2 0x4c3308d690042 0x4e33d8663001b 0x16fa00bc1910009)) (q (w 0x3d400f8329143e 0x1bbc12b81ff0396 0xd434f8a9f098e 0x194635840f000a) (w 0x760038d290002 0x15c41cc803b0dd5 0x1df421986631026 0x743fc880b101e))) (q (q (w 0x140c88c6b1a52 0x4c032800d0cce 0x8da006c0070002 0x4e3b080010132) (w 0xe7405d83ff0a5d 0x119406c82c10036 0x40fe80050726 0x4c3b08c830037)) (q (w 0x1144378c728027 0x145c58c83910792 0x1426484650bd6 0x43b081fd000e) (w 0x3400980291906 0x1f940c180048027 0x1c4648861d004e 0x1741388b5d18ea))))) (q (q (q (q (w 0x196463880070002 0x3400986590012 0x27c29640098cc2 0x9c444984f70b46) (w 0x188c000888d0cb2 0x1c44088851036 0x220c44586611112 0x34009800910ee)) (q (w 0x263a004c67b191a 0x10c4fd80110092 0x102009c00d0012 0x131c03c80050602) (w 0x1c03280350d3e 0x4e00480010026 0x4c4c780e30009 0x198440740138012))) (q (q (w 0x1c0ff806704e2 0x200a00ec3290396 0x740998023001e 0x89c0c68801009e) (w 0xc0400f80e30086 0x1fe4000800d000a 0x2600480131ad2 0x943b3400d802e)) (q (w 0x31c46f8806b04de 0x32340038009001a 0x38e400889ee801b 0x38c00680090cc6) (w 0x24333800d000a 0x2600486631ad2 0x3600481770009 0xadc01881cf0029)))) (q (q (q (w 0x37ac1ad8019067a 0x1cc42a8899d149e 0x5bc00385371976 0x2a8463a80050012) (w 0x24002816f0006 0x3469480010b06 0xe638800713a2 0x3e00685291906)) (q (w 0x3c02e83070e69 0x3469480010a52 0x3b40054001800e 0x44e880090006) (w 0x1c2000cc791906 0x1d84002816f0036 0x44e880091906 0x19ec003800d1a52))) (q (q (w 0x24002817b17de 0x6002800901b6 0x40c4867b0cca 0x2001c3790003) (w 0x185414c400586ee 0x23940008003000a 0x2 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  intro h59 h75 h80 h95 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3970,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1027,(R u98 Z1937 98),Z2994⟩,⟨⟨Z332,Z4040,Z332,Z332⟩,Z1215,(R u34 Z2132 34),Z3339⟩,⟨⟨(R (R Z588 u11 11) u16 16),Z4106,(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,Z1430,Z2341,Z3668⟩,⟨(R u80 Z813 80),(R u98 Z1730 98),(R Z2696 u115 115),Z3900⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3986,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1070,(R Z2006 u111 111),(R u59 Z3042 59)⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,Z1271,(R u75 Z2205 75),Z3465⟩,⟨⟨Z634,Z4122,Z634,Z634⟩,(R (R Z1495 u95 95) u125 125),Z2374,Z3741⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,Z2753,Z3918⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4008,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2041,Z3197⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4072,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u82 Z1316 82),Z2254,Z3540⟩,⟨⟨Z665,Z4138,Z665,Z665⟩,Z1527,(R u128 (R u80 Z2477 80) 128),Z3801⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2859,Z3936⟩⟩,⟨⟨⟨Z276,Z4024,Z276,Z276⟩,(R (R Z1179 u95 95) u119 119),Z2096,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u75 Z547 75),Z4090,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1400,Z2311,Z3614⟩,⟨⟨Z724,(R Z4155 u115 115),Z724,Z724⟩,(R u128 Z1645 128),Z2598,Z3854⟩,⟨(R Z967 u115 115),Z1887,Z2946,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1046,(R u98 Z1948 98),Z3016⟩,⟨⟨Z336,(R Z4044 u115 115),Z336,Z336⟩,Z1227,(R u98 Z2148 98),Z3395⟩,⟨⟨Z618,Z4110,Z618,Z618⟩,Z1441,Z2356,Z3684⟩,⟨(R u80 Z817 80),(R u98 Z1736 98),Z2719,Z3904⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),Z2011,(R u59 Z3075 59)⟩,⟨⟨(R u80 Z387 80),Z4060,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1280,Z2224,Z3491⟩,⟨⟨Z650,Z4126,Z650,Z650⟩,Z1500,Z2378,Z3760⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2762,Z3924⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4012,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),Z2045,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4076,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1329 82),Z2259,Z3559⟩,⟨⟨Z669,(R Z4142 u115 115),Z669,Z669⟩,Z1534,Z2513,Z3809⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,(R (R Z2881 u55 55) u64 64),Z3940⟩⟩,⟨⟨⟨Z300,(R Z4028 u115 115),Z300,Z300⟩,Z1184,Z2106,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u75 Z554 75),Z4094,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1411,(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨⟨(R (R (R Z750 u11 11) u31 31) u47 47),Z4159,(R (R (R Z750 u11 11) u31 31) u47 47),(R (R (R Z750 u11 11) u31 31) u47 47)⟩,Z1659,(R u59 Z2609 59),Z3866⟩,⟨(R u18 Z981 18),Z1894,(R (R Z2959 u123 123) u125 125),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,Z1962,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,Z1235,(R u98 Z2157 98),Z3439⟩,⟨⟨Z622,Z4114,Z622,Z622⟩,(R (R Z1469 u31 31) u61 61),Z2361,Z3703⟩,⟨(R u80 Z821 80),Z1746,(R (R Z2726 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z158,Z3997,Z158,Z158⟩,(R u18 Z1089 18),Z2020,Z3091⟩,⟨⟨Z402,Z4064,Z402,Z402⟩,Z1288,Z2232,Z3498⟩,⟨⟨Z654,Z4130,Z654,Z654⟩,Z1504,Z2435,Z3764⟩,⟨(R u18 Z891 18),(R u34 Z1813 34),Z2778,Z3928⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4016,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,Z2063,(R u128 Z3217 128)⟩,⟨⟨(R Z483 u2 2),Z4080,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u59 Z1350 59),Z2276,Z3582⟩,⟨⟨(R Z694 u16 16),Z4147,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1552,(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨Z936,Z1866,(R u128 Z2900 128),Z3945⟩⟩,⟨⟨⟨Z314,Z4032,Z314,Z314⟩,Z1191,Z2115,Z3318⟩,⟨⟨(R u75 Z558 75),Z4098,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1418,Z2329,Z3633⟩,⟨⟨(R u80 Z805 80),Z4163,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u34 (R u1 Z1669 1) 34),Z2652,Z3875⟩,⟨(R u82 Z998 82),Z1903,Z2965,Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3982,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1063,(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z347,Z4052,Z347,Z347⟩,Z1262,(R u59 Z2173 59),Z3460⟩,⟨⟨Z630,(R Z4118 u115 115),Z630,Z630⟩,Z1478,Z2365,Z3733⟩,⟨(R u80 Z825 80),Z1763,(R (R Z2748 u119 119) u125 125),Z3914⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4004,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1103 82),Z2029,(R u128 Z3114 128)⟩,⟨⟨(R u1 Z423 1),Z4068,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1302 18),Z2242,Z3524⟩,⟨⟨Z659,Z4134,Z659,Z659⟩,Z1513,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3793⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2787,Z3932⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1155 u31 31) u55 55),Z2077,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u75 Z542 75),Z4084,(R u75 Z542 75),(R u75 Z542 75)⟩,(R u75 Z1381 75),(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨⟨Z707,Z4151,Z707,Z707⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3831⟩,⟨Z949,Z1880,(R u59 Z2915 59),Z3949⟩⟩,⟨⟨⟨Z320,Z4036,Z320,Z320⟩,Z1202,(R u34 Z2125 34),Z3328⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,Z1425,Z2333,Z3642⟩,⟨⟨(R u80 Z809 80),Z4167,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u98 (R u65 Z1695 65) 98),Z2665,Z3895⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),Z2977,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3971,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1032,(R u98 Z1938 98),Z2995⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,Z1218,(R u34 Z2135 34),Z3341⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z4107,(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,Z1436,Z2342,Z3670⟩,⟨(R u80 Z814 80),(R u98 Z1731 98),Z2700,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1071,(R (R Z2008 u111 111) u119 119),Z3071⟩,⟨⟨(R Z377 u16 16),Z4057,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1273,(R u75 Z2211 75),Z3467⟩,⟨⟨Z646,Z4123,Z646,Z646⟩,(R (R Z1496 u95 95) u125 125),Z2375,Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),Z1790,Z2755,Z3919⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4009,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z2042,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z4073 u115 115),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u82 Z1319 82),Z2255,Z3542⟩,⟨⟨Z666,Z4139,Z666,Z666⟩,Z1528,(R u128 (R u80 Z2481 80) 128),Z3803⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2875,Z3937⟩⟩,⟨⟨⟨Z277,Z4025,Z277,Z277⟩,(R (R Z1180 u95 95) u119 119),Z2100,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u75 Z548 75),(R Z4091 u115 115),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1401,Z2320,Z3615⟩,⟨⟨(R (R (R (R Z747 u11 11) u16 16) u31 31) u47 47),(R Z4156 u115 115),(R (R (R (R Z747 u11 11) u16 16) u31 31) u47 47),(R (R (R (R Z747 u11 11) u16 16) u31 31) u47 47)⟩,(R u128 (R u80 Z1648 80) 128),(R u59 Z2602 59),Z3857⟩,⟨Z970,Z1888,Z2947,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R u98 Z1950 98),Z3017⟩,⟨⟨Z340,Z4045,Z340,Z340⟩,Z1232,(R u98 Z2151 98),Z3397⟩,⟨⟨Z619,Z4111,Z619,Z619⟩,Z1446,Z2357,Z3686⟩,⟨(R u80 Z818 80),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3905⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3994,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u18 Z1081 18),Z2013,(R u59 Z3079 59)⟩,⟨⟨(R u80 Z388 80),Z4061,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1282,Z2228,Z3493⟩,⟨⟨Z651,(R Z4127 u115 115),Z651,Z651⟩,Z1501,Z2379,Z3761⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2767,Z3925⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4013,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),Z2046,(R u128 Z3214 128)⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,(R u82 Z1332 82),Z2265,Z3560⟩,⟨⟨Z670,Z4144,Z670,Z670⟩,Z1535,(R Z2537 u115 115),Z3813⟩,⟨Z917,Z1854,(R (R Z2883 u55 55) u64 64),Z3942⟩⟩,⟨⟨⟨Z308,Z4029,Z308,Z308⟩,Z1187,Z2109,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u75 Z555 75),Z4095,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1412,(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨⟨(R u80 (R u75 Z751 75) 80),Z4160,(R u80 (R u75 Z751 75) 80),(R u80 (R u75 Z751 75) 80)⟩,(R u34 (R u1 Z1663 1) 34),(R u59 Z2614 59),Z3868⟩,⟨(R u18 Z982 18),Z1898,(R (R Z2960 u123 123) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3979,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1057,Z1971,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z344,Z4049,Z344,Z344⟩,Z1248,(R u98 Z2160 98),Z3451⟩,⟨⟨Z624,Z4115,Z624,Z624⟩,(R (R Z1470 u31 31) u61 61),Z2362,Z3716⟩,⟨(R u80 Z822 80),Z1751,Z2733,Z3909⟩⟩,⟨⟨⟨Z159,Z3998,Z159,Z159⟩,(R u18 Z1093 18),Z2021,(R Z3097 u64 64)⟩,⟨⟨Z406,Z4065,Z406,Z406⟩,(R u18 Z1290 18),Z2233,Z3505⟩,⟨⟨Z656,Z4131,Z656,Z656⟩,Z1507,(R (R Z2456 u47 47) u64 64),Z3773⟩,⟨(R u18 Z894 18),(R u34 Z1814 34),Z2781,Z3929⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4017,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1151 u31 31) u55 55),Z2064,(R u128 Z3218 128)⟩,⟨⟨(R Z509 u66 66),Z4081,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1362 u11 11) u31 31),Z2285,Z3589⟩,⟨⟨(R Z695 u16 16),Z4148,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1606,(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z938,Z1874,(R u128 Z2902 128),Z3946⟩⟩,⟨⟨⟨Z315,Z4033,Z315,Z315⟩,Z1192,Z2116,Z3323⟩,⟨⟨(R u75 Z559 75),Z4099,(R u75 Z559 75),(R u75 Z559 75)⟩,Z1421,Z2330,Z3635⟩,⟨⟨(R u80 Z806 80),Z4164,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u98 (R u65 Z1689 65) 98),Z2653,Z3878⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),Z2966,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3983,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1064,(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z348,Z4053,Z348,Z348⟩,Z1265,(R u59 Z2178 59),Z3462⟩,⟨⟨Z631,Z4119,Z631,Z631⟩,Z1479,Z2368,Z3735⟩,⟨(R u80 Z826 80),Z1764,(R (R Z2750 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨Z194,(R Z4005 u115 115),Z194,Z194⟩,(R u82 Z1107 82),Z2031,(R u128 Z3116 128)⟩,⟨⟨(R u1 Z424 1),Z4069,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2250,Z3525⟩,⟨⟨Z660,(R Z4135 u115 115),Z660,Z660⟩,Z1515,(R (R Z2461 u16 16) u64 64),Z3794⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2789,Z3933⟩⟩,⟨⟨⟨Z244,Z4021,Z244,Z244⟩,Z1156,Z2088,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u75 Z544 75),Z4085,(R u75 Z544 75),(R u75 Z544 75)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨⟨(R u80 Z711 80),Z4152,(R u80 Z711 80),(R u80 Z711 80)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3832⟩,⟨Z951,Z1881,(R u59 Z2916 59),Z3950⟩⟩,⟨⟨⟨Z328,Z4037,Z328,Z328⟩,Z1211,(R u34 Z2126 34),Z3333⟩,⟨⟨Z581,Z4103,Z581,Z581⟩,Z1427,Z2335,Z3654⟩,⟨(R u80 Z810 80),(R u34 Z1719 34),Z2671,Z3896⟩,⟨(R u82 Z1012 82),(R u34 Z1922 34),Z2978,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3972,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R u98 Z1942 98),Z2997⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,Z1222,(R u34 Z2137 34),Z3357⟩,⟨⟨(R u80 (R u75 Z596 75) 80),(R Z4108 u115 115),(R u80 (R u75 Z596 75) 80),(R u80 (R u75 Z596 75) 80)⟩,Z1439,Z2343,Z3680⟩,⟨(R u80 Z815 80),(R u98 Z1732 98),Z2706,Z3902⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3988,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1072,(R (R Z2009 u111 111) u119 119),(R u59 Z3073 59)⟩,⟨⟨(R Z378 u16 16),Z4058,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1274,(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,(R (R Z1497 u95 95) u125 125),Z2376,Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1795 u115 115),Z2756,Z3921⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4010,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),Z2043,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4074,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1323 82),Z2257,Z3543⟩,⟨⟨Z667,Z4140,Z667,Z667⟩,Z1532,Z2488,Z3806⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2878,Z3938⟩⟩,⟨⟨⟨Z282,Z4026,Z282,Z282⟩,(R (R Z1181 u95 95) u119 119),Z2102,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u75 Z550 75),(R Z4092 u115 115),(R u75 Z550 75),(R u75 Z550 75)⟩,Z1404,(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4157 u115 115),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,(R u128 (R u80 Z1651 80) 128),(R u59 Z2603 59),Z3860⟩,⟨(R u18 Z972 18),Z1892,Z2948,(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1051,Z1955,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z341,Z4046,Z341,Z341⟩,Z1233,(R u98 Z2152 98),Z3417⟩,⟨⟨Z620,Z4112,Z620,Z620⟩,Z1447,Z2358,Z3688⟩,⟨(R u80 Z819 80),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3995,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u18 Z1087 18),Z2016,(R u59 Z3080 59)⟩,⟨⟨Z395,Z4062,Z395,Z395⟩,Z1285,Z2229,Z3495⟩,⟨⟨Z652,Z4128,Z652,Z652⟩,Z1502,Z2380,Z3762⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2768,Z3926⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4014,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1126,Z2047,(R u128 Z3215 128)⟩,⟨⟨Z460,Z4078,Z460,Z460⟩,Z1341,Z2269,Z3561⟩,⟨⟨Z680,Z4145,Z680,Z680⟩,Z1536,(R Z2538 u115 115),Z3816⟩,⟨Z924,Z1855,(R (R Z2884 u55 55) u64 64),Z3943⟩⟩,⟨⟨⟨Z309,Z4030,Z309,Z309⟩,Z1189,Z2112,(R u128 Z3316 128)⟩,⟨⟨(R u75 Z556 75),Z4096,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1413,(R Z2327 u125 125),Z3620⟩,⟨⟨(R u80 Z752 80),Z4161,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u34 (R u1 Z1666 1) 34),(R Z2617 u55 55),Z3873⟩,⟨(R u18 Z985 18),Z1900,(R (R Z2961 u123 123) u125 125),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z345,Z4050,Z345,Z345⟩,Z1259,(R u98 Z2163 98),Z3452⟩,⟨⟨Z625,Z4116,Z625,Z625⟩,(R (R Z1471 u31 31) u61 61),Z2363,Z3719⟩,⟨(R u80 Z823 80),Z1752,Z2745,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4000,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1094 18),Z2025,(R u128 Z3109 128)⟩,⟨⟨(R u1 Z411 1),Z4066,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1297 18),Z2236,Z3517⟩,⟨⟨Z657,Z4132,Z657,Z657⟩,Z1509,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3774⟩,⟨(R u18 (R Z900 u2 2) 18),Z1824,Z2782,Z3930⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4018,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1153 u31 31) u55 55),Z2065,Z3222⟩,⟨⟨(R u75 Z539 75),Z4082,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u75 Z1370 75),(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨⟨(R u80 Z700 80),Z4149,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1617,(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨Z941,Z1875,Z2904,Z3947⟩⟩,⟨⟨⟨Z317,Z4034,Z317,Z317⟩,Z1197,Z2117,Z3325⟩,⟨⟨(R u75 Z560 75),Z4100,(R u75 Z560 75),(R u75 Z560 75)⟩,Z1423,Z2331,Z3639⟩,⟨⟨(R u80 Z807 80),Z4165,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u98 (R u65 Z1692 65) 98),Z2654,Z3879⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),Z2971,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,Z1985,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z350,Z4054,Z350,Z350⟩,Z1267,(R (R Z2192 u11 11) u47 47),Z3463⟩,⟨⟨Z632,Z4120,Z632,Z632⟩,Z1490,Z2370,Z3738⟩,⟨(R u80 Z828 80),Z1770,(R Z2751 u125 125),Z3916⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4006 u115 115),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),Z2039,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z426 1),Z4070,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1305 18),Z2252,Z3536⟩,⟨⟨Z663,Z4136,Z663,Z663⟩,Z1516,(R u128 Z2473 128),Z3799⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2800,(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4022,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1176 u95 95),Z2091,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u75 Z545 75),Z4086,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1394,Z2307,Z3602⟩,⟨⟨(R u80 Z713 80),(R Z4153 u115 115),(R u80 Z713 80),(R u80 Z713 80)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3848⟩,⟨Z960,Z1882,Z2922,Z3951⟩⟩,⟨⟨⟨Z329,Z4038,Z329,Z329⟩,Z1212,(R u34 Z2128 34),Z3335⟩,⟨⟨Z585,Z4104,Z585,Z585⟩,Z1428,Z2337,Z3661⟩,⟨(R u80 Z811 80),(R u34 Z1723 34),Z2693,Z3897⟩,⟨Z1021,(R u98 Z1932 98),Z2989,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3973,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1044,(R u98 Z1943 98),Z2998⟩,⟨⟨Z335,Z4043,Z335,Z335⟩,Z1224,(R u98 Z2145 98),Z3380⟩,⟨⟨(R u80 (R u75 Z597 75) 80),Z4109,(R u80 (R u75 Z597 75) 80),(R u80 (R u75 Z597 75) 80)⟩,Z1440,Z2345,Z3682⟩,⟨(R u80 Z816 80),(R u98 Z1735 98),Z2710,Z3903⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3991,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1074,(R (R Z2010 u111 111) u119 119),(R u59 Z3074 59)⟩,⟨⟨(R u80 Z384 80),(R Z4059 u115 115),(R u80 Z384 80),(R u80 Z384 80)⟩,Z1277,Z2223,Z3489⟩,⟨⟨Z648,Z4125,Z648,Z648⟩,(R (R Z1499 u95 95) u125 125),Z2377,Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1796 u115 115),Z2757,Z3923⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4011,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1119 82),Z2044,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4075,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1325 82),Z2258,Z3553⟩,⟨⟨Z668,(R Z4141 u115 115),Z668,Z668⟩,Z1533,Z2499,Z3808⟩,⟨(R u82 Z914 82),Z1850,(R (R Z2880 u55 55) u64 64),Z3939⟩⟩,⟨⟨⟨Z289,Z4027,Z289,Z289⟩,Z1182,Z2103,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u75 Z551 75),Z4093,(R u75 Z551 75),(R u75 Z551 75)⟩,Z1406,(R Z2324 u111 111),Z3617⟩,⟨⟨(R (R (R (R Z749 u11 11) u16 16) u31 31) u47 47),Z4158,(R (R (R (R Z749 u11 11) u16 16) u31 31) u47 47),(R (R (R (R Z749 u11 11) u16 16) u31 31) u47 47)⟩,(R u128 (R u80 Z1652 80) 128),(R u59 Z2608 59),Z3861⟩,⟨(R u18 Z974 18),Z1893,Z2958,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3977,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,Z1958,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z342,Z4047,Z342,Z342⟩,Z1234,(R u98 Z2154 98),Z3434⟩,⟨⟨Z621,Z4113,Z621,Z621⟩,Z1455,Z2359,Z3697⟩,⟨(R u80 Z820 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2724 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1088 18),Z2019,(R u59 Z3081 59)⟩,⟨⟨(R u80 Z399 80),Z4063,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1286,Z2230,Z3496⟩,⟨⟨Z653,Z4129,Z653,Z653⟩,Z1503,Z2381,Z3763⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2776,Z3927⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4015,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,Z2058,(R u128 Z3216 128)⟩,⟨⟨Z463,Z4079,Z463,Z463⟩,(R u59 Z1345 59),Z2275,Z3572⟩,⟨⟨Z681,Z4146,Z681,Z681⟩,Z1548,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z935,Z1860,(R u128 Z2899 128),Z3944⟩⟩,⟨⟨⟨Z310,Z4031,Z310,Z310⟩,Z1190,Z2114,Z3317⟩,⟨⟨(R u75 Z557 75),Z4097,(R u75 Z557 75),(R u75 Z557 75)⟩,Z1414,(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨⟨(R u80 Z804 80),Z4162,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u34 (R u1 Z1668 1) 34),Z2647,Z3874⟩,⟨(R u82 Z997 82),Z1901,(R (R Z2964 u123 123) u125 125),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3981,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1059,(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z346,Z4051,Z346,Z346⟩,Z1260,Z2170,Z3458⟩,⟨⟨Z628,Z4117,Z628,Z628⟩,(R (R Z1473 u31 31) u61 61),Z2364,Z3724⟩,⟨(R u80 Z824 80),Z1756,(R (R Z2747 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4003,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1095 18),Z2028,(R u128 Z3110 128)⟩,⟨⟨(R u1 Z415 1),Z4067,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1299 18),Z2241,Z3521⟩,⟨⟨Z658,Z4133,Z658,Z658⟩,Z1510,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3784⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z2783,Z3931⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4019,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1154 u31 31) u55 55),Z2071,(R Z3228 u125 125)⟩,⟨⟨(R u75 Z541 75),Z4083,(R u75 Z541 75),(R u75 Z541 75)⟩,(R u75 Z1375 75),(R (R Z2299 u47 47) u61 61),Z3594⟩,⟨⟨(R u80 Z701 80),Z4150,(R u80 Z701 80),(R u80 Z701 80)⟩,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨Z948,Z1877,Z2912,Z3948⟩⟩,⟨⟨⟨Z318,Z4035,Z318,Z318⟩,Z1200,(R u34 Z2119 34),Z3327⟩,⟨⟨(R u75 Z562 75),Z4101,(R u75 Z562 75),(R u75 Z562 75)⟩,Z1424,Z2332,Z3641⟩,⟨⟨(R u80 Z808 80),Z4166,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u98 (R u65 Z1694 65) 98),Z2664,Z3881⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),Z2972,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,(R (R Z2005 u111 111) u119 119),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z351,Z4055,Z351,Z351⟩,Z1268,(R u75 Z2200 75),Z3464⟩,⟨⟨Z633,Z4121,Z633,Z633⟩,(R Z1494 u95 95),Z2371,Z3739⟩,⟨(R u80 Z829 80),Z1777,(R (R Z2752 u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4007,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2040,Z3177⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4071,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u18 Z1306 18),Z2253,Z3538⟩,⟨⟨Z664,Z4137,Z664,Z664⟩,Z1525,(R u80 Z2474 80),Z3800⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2805,Z3935⟩⟩,⟨⟨⟨Z275,Z4023,Z275,Z275⟩,(R (R Z1177 u95 95) u119 119),Z2093,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u75 Z546 75),Z4089,(R u75 Z546 75),(R u75 Z546 75)⟩,Z1399,Z2309,Z3613⟩,⟨⟨Z722,(R Z4154 u115 115),Z722,Z722⟩,(R (R Z1632 u16 16) u64 64),(R u59 Z2596 59),Z3849⟩,⟨(R Z966 u115 115),Z1886,(R u59 Z2926 59),Z3952⟩⟩,⟨⟨⟨Z330,Z4039,Z330,Z330⟩,Z1214,(R u34 Z2131 34),Z3337⟩,⟨⟨(R (R Z587 u11 11) u16 16),Z4105,(R (R Z587 u11 11) u16 16),(R (R Z587 u11 11) u16 16)⟩,Z1429,Z2339,Z3665⟩,⟨(R u80 Z812 80),(R u34 (R Z1729 u2 2) 34),(R Z2694 u115 115),Z3899⟩,⟨Z1023,(R u98 Z1936 98),Z2992,Z3969⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
