import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (lf 434217) (lf 47834057990151) (lf 1630362445917470794)) (node (node (lf 112711552868493) (lf 113260167282716) (lf 112711552868493) (lf 112711552868493)) (lf 7315234829) (lf 14027432077) (lf 134156727894194)) (node (node (lf 12013756563) (lf 136351119769646) (lf 12013756563) (lf 12013756563)) (lf 133602810945683) (lf 1089990970954113170) (lf 3449251)) (node (node (lf 121506840682651) (lf 123159932829786) (lf 121506840682651) (lf 121506840682651)) (lf 35738222026781) (lf 139103322218715) (lf 3277117))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (lf 11745419399) (lf 5973352521) (lf 62129722712109)) (node (node (lf 96216999387275) (lf 10603749406) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899384334) (lf 1712209) (lf 136905641074869)) (node (node (lf 30238650327047) (lf 12482797626) (lf 30238650327047) (lf 30238650327047)) (lf 16443154611) (lf 5973401683) (lf 3522833)) (node (node (lf 10805829783) (lf 16912449637) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 9298167940976811344028) (lf 3162439))) (node (node (node (lf 9740205152083120300038) (lf 119856431841296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879653513) (lf 50033081278475) (lf 132507057627309)) (node (node (lf 82209907429036952849072140) (lf 12483584058) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446959) (lf 114912858284177) (lf 8121032761)) (node (node (lf 50029859676187) (lf 12885729344) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558569) (lf 66526426882073) (lf 3178789)) (node (lf 35736342732825) (lf 105565599940766) (lf 123709823778976) (lf 3359063))) (node (node (node (lf 10403045515) (lf 14362001432) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 1053955576194228362) (lf 132506990739664)) (node (node (lf 1812111379) (lf 16643981347) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 63228026200147) (lf 139104664527037)) (node (node (lf 120407060603019) (lf 119860592590926) (lf 120407060603019) (lf 120407060603019)) (lf 33539064422427) (lf 120960977617050) (lf 3506479)) (node (lf 123708011454621) (lf 869298094524989600) (lf 15168225446) (lf 3309923)))) (node (node (node (node (lf 9518817198302440800262) (lf 3506545) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 113812943986823) (lf 130307900334283)) (node (node (lf 17043571204107) (lf 10469810204) (lf 17043571204107) (lf 17043571204107)) (lf 15906218155) (lf 1695823) (lf 2007157)) (node (node (lf 29138736029715) (lf 548918) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 6241853525) (lf 3383707)) (node (node (lf 6936696433977169445004) (lf 133055537627226) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860077) (lf 139103053766861) (lf 3408193))) (node (node (node (lf 79187223900077411688054791) (lf 3539325) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3825541159) (lf 7047028745) (lf 68727060930605)) (node (node (lf 113809185431687) (lf 123155906297886) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 62128917192783) (lf 991347)) (node (node (lf 118208171532435) (lf 123157785346106) (lf 118208171532435) (lf 118208171532435)) (lf 16443220149) (lf 5839151127) (lf 3522841)) (node (node (lf 1318945) (lf 138554169589866) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 53332555735073) (lf 3244363))) (node (node (node (lf 1138699) (lf 133050571571216) (lf 1138699) (lf 1138699)) (lf 15637749897) (lf 120410416455883) (lf 1135037413930401964)) (node (node (lf 88520417992841) (lf 13825761358) (lf 88520417992841) (lf 88520417992841)) (lf 35737416572945) (lf 132506252353741) (lf 136905641238713)) (node (node (lf 32437673615379) (lf 136352327729216) (lf 32437673615379) (lf 32437673615379)) (lf 35737953542169) (lf 66526963769369) (lf 3309861)) (node (lf 53330676293661) (lf 11806208974138999439392) (lf 133056612294818) (lf 3473755))) (node (node (node (lf 13624369291) (lf 16107044888) (lf 13624369291) (lf 13624369291)) (lf 129205167022219) (lf 6241755211) (lf 1990771)) (node (node (lf 5570224147) (lf 11677384750) (lf 5570224147) (lf 5570224147)) (lf 7084346957107568115856) (lf 120410953392339) (lf 139104597409980)) (node (node (lf 102815008776331) (lf 131955220676686) (lf 102815008776331) (lf 102815008776331)) (lf 1414162721943142426) (lf 53332555817045) (lf 3326259)) (node (lf 1008911880453079184) (lf 811075) (lf 13282196222757233557544) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 118211393151111) (lf 129758144512202)) (node (node (lf 43432789811215) (lf 136349911810076) (lf 43432789811215) (lf 43432789811215)) (lf 12684992653) (lf 1504246261309030414) (lf 139104933028083)) (node (node (lf 1237015) (lf 15033172022) (lf 1237015) (lf 1237015)) (lf 7852171315) (lf 14832804051) (lf 3227913)) (node (node (lf 8117414155484147122316) (lf 131956428636256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311901) (lf 123709890928797) (lf 3522881))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 15638077641) (lf 139104396091627)) (node (node (lf 113810124955787) (lf 133051511095326) (lf 113810124955787) (lf 113810124955787)) (lf 11745419407) (lf 53331750395921) (lf 942135)) (node (node (lf 117657878806662) (lf 133053390143546) (lf 117657878806662) (lf 117657878806662)) (lf 3825655847) (lf 14430126278) (lf 3490077)) (node (node (lf 53328528793629) (lf 136355683172466) (lf 53328528793629) (lf 53328528793629)) (lf 7084401006900703232156) (lf 1585320401323032608) (lf 3408207))) (node (node (node (lf 2885804043) (lf 10603446296) (lf 2885804043) (lf 2885804043)) (lf 58827831877675) (lf 120410282221707) (lf 1657386792527921232)) (node (node (lf 6493974569610265067656) (lf 14631067738) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849709) (lf 123709085524113) (lf 136905574121656)) (node (node (lf 50031738740763) (lf 14630469699) (lf 50031738740763) (lf 50031738740763)) (lf 94300641405253634983526424) (lf 1558296054712647754) (lf 3309863)) (node (lf 53330676293649) (lf 1441187618644951072) (lf 958565) (lf 3375457))) (node (node (node (lf 9887797121270329483274) (lf 86871887822876) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417261) (lf 7315628109) (lf 64329148424243)) (node (node (lf 82814444134824463330082835) (lf 113261375242286) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 133604958691475) (lf 3162371)) (node (node (lf 6862900449933387776138) (lf 119861129461846) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 103916399648939) (lf 68725718605853) (lf 3424567)) (node (lf 811043) (lf 696393) (lf 16712016073) (lf 3457387)))) (node (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 30239724199943) (lf 1646665) (lf 129207784521898)) (node (node (lf 25840603750407) (lf 95668115193886) (lf 25840603750407) (lf 25840603750407)) (lf 1433647) (lf 114363102478534) (lf 139104664576181)) (node (node (lf 47830836387863) (lf 16241279030) (lf 47830836387863) (lf 47830836387863)) (lf 7852236853) (lf 14832803989) (lf 3293453)) (node (node (lf 1288047087694594070) (lf 15704342629) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 103916399665309) (lf 139103053717661) (lf 3227973))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 1663051) (lf 139104127639725)) (node (node (lf 6420178585566483398790) (lf 11678277678) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62125695688749) (lf 132505178595533) (lf 8121131113)) (node (node (lf 84626873552489231146975240) (lf 113262583201856) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3691307031) (lf 53332287348821) (lf 3440927)) (node (lf 35736342749201) (lf 1581215) (lf 15101296848) (lf 3162451))) (node (node (node (lf 5033517067) (lf 12482723864) (lf 5033517067) (lf 5033517067)) (lf 90067113590792198824411146) (lf 129206509461643) (lf 132507057856721)) (node (node (lf 7674638256168252850312) (lf 16107044899) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 8265082710607389065360) (lf 1711436585663037500)) (node (node (lf 120407194837147) (lf 16241279043) (lf 120407194837147) (lf 120407194837147)) (lf 136352328261812) (lf 121510733439179) (lf 3375405)) (node (lf 123705863954577) (lf 12953526449) (lf 15571108038) (lf 3514795))) (node (node (node (lf 112709673787531) (lf 10469425180) (lf 112709673787531) (lf 112709673787531)) (lf 7315234859) (lf 15906480331) (lf 134706483716275)) (node (node (lf 14161191059) (lf 11677769774) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 133605361344659) (lf 3260675)) (node (node (lf 51129237069837) (lf 131955757547606) (lf 51129237069837) (lf 51129237069837)) (lf 846779546229620890) (lf 53332555702301) (lf 3391803)) (node (lf 1859747) (lf 1745101) (lf 136904835670185) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (lf 434221) (lf 12027664485213765386246) (lf 1630362445917470762)) (node (node (lf 918828891648401546) (lf 117658213859356) (lf 918828891648401546) (lf 918828891648401546)) (lf 90673421238059478307651596) (lf 15906611405) (lf 134156727763122)) (node (node (lf 14161240211) (lf 138550143057966) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 1744981) (lf 3482023)) (node (node (lf 103914386186389) (lf 14630559834) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311931) (lf 123709890977949) (lf 3326269))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (lf 783718705347707014) (lf 7047094345) (lf 68726792478797)) (node (node (lf 113809185431691) (lf 113260301500446) (lf 113809185431691) (lf 113809185431691)) (lf 1360112928808026126) (lf 53331750412365) (lf 139104664330421)) (node (node (lf 47830836371463) (lf 113262180548666) (lf 47830836371463) (lf 47830836371463)) (lf 12685090997) (lf 5973401671) (lf 3424531)) (node (node (lf 10671579287) (lf 131957099724906) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 9298167940976811278492) (lf 3211591))) (node (node (node (lf 9740205152083657170950) (lf 123154966773776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637815465) (lf 99739700883462732043010058) (lf 139104127393965)) (node (node (lf 82209907429036952849072136) (lf 12885426211) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688721) (lf 132506252353743) (lf 8120901689)) (node (node (lf 32437539397651) (lf 128655746220096) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558553) (lf 53332287332377) (lf 3195173)) (node (lf 53328528777241) (lf 1581121) (lf 1859683) (lf 3211609))) (node (node (node (lf 11476787339) (lf 14630469656) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 1053962173263995018) (lf 132506990739632)) (node (node (lf 3422724115) (lf 16644333688) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 63228026216531) (lf 139104664395965)) (node (node (lf 120409073885339) (lf 123159127523406) (lf 120409073885339) (lf 120409073885339)) (lf 1414163272303001642) (lf 120960977551514) (lf 3522863)) (node (lf 123708011454609) (lf 581699) (lf 1908841) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (lf 1482915) (lf 14430052551) (lf 130307900334251)) (node (node (lf 17043571204103) (lf 128653330300956) (lf 17043571204103) (lf 17043571204103)) (lf 12685025453) (lf 44535523139599) (lf 68727597867123)) (node (node (lf 99516339626131) (lf 13825065014) (lf 99516339626131) (lf 99516339626131)) (lf 3825639475) (lf 7852466261) (lf 3424519)) (node (node (lf 8117288054694580748428) (lf 136354072559706) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 121510733389981) (lf 3440961))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 2751782921) (lf 14027399367) (lf 110016382146554406048989228)) (node (node (lf 113810124972175) (lf 10604027934) (lf 113810124972175) (lf 113810124972175)) (lf 97318524477583) (lf 53331750412305) (lf 991319)) (node (node (lf 118208171532423) (lf 12483076154) (lf 118208171532423) (lf 118208171532423)) (lf 16443154581) (lf 5839052823) (lf 3244315)) (node (node (lf 18144022470681) (lf 133057014022256) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472861) (lf 53332287299617) (lf 3293515))) (node (node (node (lf 1006739467) (lf 136349106503696) (lf 1006739467) (lf 1006739467)) (lf 1400875) (lf 129206509478091) (lf 1135039063399170220)) (node (node (lf 114909770817679) (lf 14362001443) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446953) (lf 123709085556881) (lf 16712106216)) (node (node (lf 50029859659795) (lf 138551351017536) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023605) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 35736342700049) (lf 1441187618913452080) (lf 827491) (lf 3490139))) (node (node (node (lf 13624500363) (lf 16241279000) (lf 13624500363) (lf 13624500363)) (lf 6862972516324592599178) (lf 7315497035) (lf 7852679267)) (node (node (lf 3422773267) (lf 102266258800686) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497320616) (lf 133605092925651) (lf 139104597278908)) (node (node (lf 120407194820747) (lf 133054732320846) (lf 120407194820747) (lf 120407194820747)) (lf 12685107379) (lf 53332555817037) (lf 3473717)) (node (lf 319523) (lf 598083) (lf 16712081641) (lf 3342697)))) (node (node (node (node (lf 1335435) (lf 3211639) (lf 1335435) (lf 1335435)) (lf 98967590600866) (lf 13893165191) (lf 129758144512170)) (node (node (lf 43433863553039) (lf 138548935098396) (lf 43433863553039) (lf 43433863553039)) (lf 15906349229) (lf 1504245711217672206) (lf 136905641320661)) (node (node (lf 17044108140563) (lf 827446) (lf 17044108140563) (lf 17044108140563)) (lf 4094107701) (lf 16443416787) (lf 3326217)) (node (node (lf 8117414157133615890572) (lf 133055940280416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3547567))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 14027399305) (lf 132507057873101)) (node (node (lf 113811198697611) (lf 136350046027806) (lf 113811198697611) (lf 113811198697611)) (lf 792729753094504590) (lf 62128917192777) (lf 712759)) (node (node (lf 117658348609670) (lf 136351925076026) (lf 117658348609670) (lf 117658348609670)) (lf 3825655831) (lf 14430126230) (lf 3522845)) (node (node (lf 18144022437905) (lf 138554706460786) (lf 18144022437905) (lf 18144022437905)) (lf 9298023808194401697964) (lf 1585320401054597152) (lf 3457359))) (node (node (node (lf 5033287691) (lf 1335320) (lf 5033287691) (lf 5033287691)) (lf 58827831894059) (lf 129206375243915) (lf 1657386792527921200)) (node (node (lf 7674566190327676371080) (lf 15033720928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 132505178546321) (lf 16712007864)) (node (node (lf 85231410240267290920763402) (lf 15033172035) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 136902151184565) (lf 1558296054712647706) (lf 3326247)) (node (lf 88521357631633) (lf 12953559225) (lf 15638225095) (lf 3408225))) (node (node (node (lf 9887797121271134789642) (lf 10469269532) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288703019) (lf 6241755149) (lf 7718330419)) (node (node (lf 10134659219) (lf 117659421818926) (lf 10134659219) (lf 10134659219)) (lf 32439284441139) (lf 133605361377491) (lf 3187075)) (node (node (lf 8043618172539877081226) (lf 123159664394326) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12550824107) (lf 68725987057749) (lf 3522871)) (node (lf 1368227) (lf 11953940565911115726914) (lf 16712016041) (lf 3506539)))) (node (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (lf 10846928731713944436742) (lf 5436416071) (lf 1941613)) (node (node (lf 43432789794823) (lf 10603642910) (lf 43432789794823) (lf 43432789794823)) (lf 26941189316623) (lf 114363102478478) (lf 134706483601589)) (node (node (lf 47832447000599) (lf 16643981366) (lf 47832447000599) (lf 47832447000599)) (lf 93091568025198314593337364) (lf 16443416725) (lf 3326221)) (node (node (lf 1288047087694594062) (lf 16107044965) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 139100906021045) (lf 139103053652125) (lf 3260741))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 50033081294923) (lf 130307900154029)) (node (node (lf 1187857) (lf 442403) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 114912858316945) (lf 8121131097)) (node (node (lf 84628054252200188107210772) (lf 117660629778496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11437233557518980268054) (lf 53332287348809) (lf 3473695)) (node (lf 53328528793617) (lf 1532079) (lf 15101296800) (lf 3277139))) (node (node (node (lf 10403029131) (lf 12885426200) (lf 10403029131) (lf 10403029131)) (lf 90068884478223274941366282) (lf 129207314768011) (lf 132507057856689)) (node (node (lf 7674638256168252833928) (lf 16107462768) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 8855378520966094717072) (lf 1711436585662906428)) (node (node (lf 102814874558611) (lf 16643981379) (lf 102814874558611) (lf 102814874558611)) (lf 136352328261800) (lf 121510733439131) (lf 3359023)) (node (lf 123708011454623) (lf 12953526433) (lf 15571108006) (lf 3539297))) (node (node (node (lf 112710479093899) (lf 102265050841116) (lf 112710479093899) (lf 112710479093899)) (lf 4094042157) (lf 13758980237) (lf 134706483585203)) (node (node (lf 10403111059) (lf 128654538260526) (lf 10403111059) (lf 10403111059)) (lf 63225878437907) (lf 981902380739747986) (lf 3293443)) (node (node (lf 85835946946058649289785356) (lf 133055269191766) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1548349) (lf 68725987057693) (lf 3473723)) (node (lf 368675) (lf 14228750536) (lf 1117024664621220008) (lf 3342701))))) (node (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (lf 10773348927599370633250) (lf 118211393167559) (lf 1630362445917274154)) (node (node (lf 918828892453707914) (lf 119857237147676) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 14832738445) (lf 1099011914909499570)) (node (node (lf 14161436819) (lf 12482723894) (lf 14161436819) (lf 14161436819)) (lf 837768498751226002) (lf 5973385299) (lf 3514795)) (node (node (lf 121508719763613) (lf 128657491050586) (lf 121508719763613) (lf 121508719763613)) (lf 33539064504349) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 7047159881) (lf 68726792478765)) (node (node (lf 87420906365063) (lf 117658348077086) (lf 87420906365063) (lf 87420906365063)) (lf 97318524510375) (lf 62127843434573) (lf 1135041812513849524)) (node (node (lf 47832447049751) (lf 117660227125306) (lf 47832447049751) (lf 47832447049751)) (lf 16443187381) (lf 5973401623) (lf 3211543)) (node (node (lf 10671546511) (lf 133056611369066) (lf 10671546511) (lf 10671546511)) (lf 139101174472885) (lf 9298154428528259072156) (lf 3342663))) (node (node (node (lf 92368641532038) (lf 128652524994576) (lf 92368641532038) (lf 92368641532038)) (lf 12416524425) (lf 99740291179273090748661770) (lf 1135039063399416012)) (node (node (lf 97316511015053) (lf 12886237248) (lf 97316511015053) (lf 97316511015053)) (lf 35737416605713) (lf 123709085573265) (lf 66528306077785)) (node (node (lf 32437539397643) (lf 131954281152576) (lf 32437539397643) (lf 32437539397643)) (lf 66524816023607) (lf 66526963769417) (lf 3227941)) (node (lf 35736342732817) (lf 35738222010417) (lf 13060808269526108487714) (lf 3359067))) (node (node (node (lf 13624270987) (lf 15033171992) (lf 13624270987) (lf 13624270987)) (lf 129204227498123) (lf 1679437) (lf 132506990543024)) (node (node (lf 1812127763) (lf 16912449571) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 63228026183699) (lf 139104127525053)) (node (node (lf 102815008776339) (lf 13825253454) (lf 102815008776339) (lf 102815008776339)) (lf 1414163272303001626) (lf 120410617757850) (lf 3162419)) (node (lf 864779649745649808) (lf 614467) (lf 66528037642313) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (lf 1417385) (lf 13490512007) (lf 130307900137643)) (node (node (lf 43431850270727) (lf 131951865233436) (lf 43431850270727) (lf 43431850270727)) (lf 11879686285) (lf 1504246261309063238) (lf 68727597867061)) (node (node (lf 117110136348821) (lf 14362001462) (lf 117110136348821) (lf 117110136348821)) (lf 4094074931) (lf 7852499029) (lf 3178761)) (node (node (lf 8117414157133615939732) (lf 138553095848026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 139103053766813) (lf 3473729))) (node (node (node (lf 10134560903) (lf 9663873040) (lf 10134560903) (lf 10134560903)) (lf 7046766631) (lf 15638012103) (lf 110016824868412175078228012)) (node (node (lf 113811198713999) (lf 128653464518686) (lf 113811198713999) (lf 113811198713999)) (lf 11879702671) (lf 62127843434513) (lf 991287)) (node (node (lf 86871553228934) (lf 128655343566906) (lf 86871553228934) (lf 86871553228934)) (lf 9002857885867424759956) (lf 12617969311018801217558) (lf 3375389)) (node (node (lf 18144022470673) (lf 136355548954736) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971869) (lf 1585320401323098192) (lf 3342667))) (node (node (node (lf 1812045835) (lf 138548129792016) (lf 1812045835) (lf 1812045835)) (lf 32438747504683) (lf 113813212455051) (lf 1974385)) (node (node (lf 114910844559501) (lf 14362632278) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446929) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 32437673615371) (lf 13825065027) (lf 32437673615371) (lf 32437673615371)) (lf 35737953443865) (lf 1794139) (lf 3162407)) (node (lf 53328528744465) (lf 1441187618913452064) (lf 860261) (lf 3539291))) (node (node (node (lf 7453250302387237781643) (lf 16643981336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633913991695816810658) (lf 7315529805) (lf 7852679251)) (node (node (lf 5570256915) (lf 105564793733166) (lf 5570256915) (lf 5570256915)) (lf 8855234388183685070992) (lf 118211795902611) (lf 139104060407996)) (node (node (lf 120409073868947) (lf 136353267253326) (lf 120409073868947) (lf 120409073868947)) (lf 12685107371) (lf 68725987057755) (lf 3359031)) (node (lf 352291) (lf 630851) (lf 16175145161) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 14430036103) (lf 1062978719843958954)) (node (node (lf 25840603750411) (lf 10603487262) (lf 25840603750411) (lf 25840603750411)) (lf 15906218125) (lf 114912858300615) (lf 136905641320629)) (node (node (lf 17044108140551) (lf 15704342582) (lf 17044108140551) (lf 17044108140551)) (lf 7852204085) (lf 14295916693) (lf 3178765)) (node (node (lf 1302559) (lf 136354475212896) (lf 1302559) (lf 1302559)) (lf 95509714830349899516968988) (lf 123709890863261) (lf 3178821))) (node (node (node (lf 11208351879) (lf 9664118800) (lf 11208351879) (lf 11208351879)) (lf 7046766601) (lf 15638012041) (lf 132507057873069)) (node (node (lf 113810124955783) (lf 138549069316126) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 62128917192721) (lf 1684412238985347126)) (node (node (lf 48929945346057) (lf 138550948364346) (lf 48929945346057) (lf 48929945346057)) (lf 3691405351) (lf 14430027926) (lf 3359007)) (node (node (lf 35736342749209) (lf 138555109113976) (lf 35736342749209) (lf 35736342749209)) (lf 1581243) (lf 12986944727638820388896) (lf 3490127))) (node (node (node (lf 2885902347) (lf 11677319192) (lf 2885902347) (lf 2885902347)) (lf 58827026554891) (lf 129207314800843) (lf 1657386792527724592)) (node (node (lf 7674638247921714299016) (lf 15704342563) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 132506252353681) (lf 2072701)) (node (node (lf 87421711769747) (lf 15704342595) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 1558296054712582170) (lf 3244331)) (node (lf 123705863954589) (lf 12953559217) (lf 15638225063) (lf 3473761))) (node (node (node (lf 86321394720907) (lf 10940022812) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 14027432139) (lf 7718199347)) (node (node (lf 10403094675) (lf 119858445107246) (lf 10403094675) (lf 10403094675)) (lf 63225878454323) (lf 120410953375891) (lf 3195139)) (node (node (lf 1286173) (lf 14362124374) (lf 1286173) (lf 1286173)) (lf 12550824091) (lf 53332555767837) (lf 3211577)) (node (lf 1400995) (lf 1679561) (lf 136905372803273) (lf 3539307)))) (node (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (lf 11745435815) (lf 5973286983) (lf 68727060930667)) (node (node (lf 43433863667727) (lf 102265185058846) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899417126) (lf 114363102445710) (lf 139104933028053)) (node (node (lf 30238650327059) (lf 16912449590) (lf 30238650327059) (lf 30238650327059)) (lf 12416622771) (lf 1098999269653364884) (lf 3457297)) (node (node (lf 1288047087694561294) (lf 16241279077) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 103916399599773) (lf 9298167940976811344076) (lf 3293509))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 58829174317131) (lf 139104396091597)) (node (node (lf 26940249612303) (lf 1335350) (lf 26940249612303) (lf 26940249612303)) (lf 62125695688745) (lf 123709085573321) (lf 8121131065)) (node (node (lf 1269787) (lf 119859653066816) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 66526963769431) (lf 3490079)) (node (lf 53330676293663) (lf 1532063) (lf 123709823778976) (lf 3293523))) (node (node (node (lf 11476770955) (lf 548888) (lf 11476770955) (lf 11476770955)) (lf 90068884532266470469812234) (lf 1053962173398221003) (lf 132507057660081)) (node (node (lf 1204243) (lf 16241279011) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 8855446076609772716176) (lf 1711436585126035516)) (node (node (lf 120407060603027) (lf 16912449603) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 120960977617098) (lf 3408175)) (node (lf 106113677893777) (lf 12953460897) (lf 127558517047462) (lf 3162467))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 14832771277) (lf 133605898215603)) (node (node (lf 12013723795) (lf 131953073193006) (lf 12013723795) (lf 12013723795)) (lf 92487031301390908245950482) (lf 1089988771796639890) (lf 3326211)) (node (node (lf 85837127663781805736280084) (lf 136353804124246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026805) (lf 123709890978005) (lf 3506491)) (node (lf 434211) (lf 1630279) (lf 1925227) (lf 3285391))))) (node (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (lf 1384611) (lf 13893181639) (lf 1630361895557480490)) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (lf 12684992683) (lf 15906480269) (lf 133605831098546)) (node (node (lf 1220629) (lf 12885426230) (lf 1220629) (lf 1220629)) (lf 8929061900174174208146) (lf 7852433491) (lf 3547567)) (node (node (lf 121508719730829) (lf 131956025983066) (lf 121508719730829) (lf 121508719730829)) (lf 68723570860085) (lf 121510733455517) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 5973286921) (lf 68727060930637)) (node (node (lf 96216999387271) (lf 119857371365406) (lf 96216999387271) (lf 96216999387271)) (lf 11879702699) (lf 53331750412361) (lf 1135043461982617780)) (node (node (lf 84023517546404981246148614) (lf 119859250413626) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685058197) (lf 5839151175) (lf 3424537)) (node (node (lf 720663361889681550) (lf 136355146301546) (lf 720663361889681550) (lf 720663361889681550)) (lf 106115557073053) (lf 1843297) (lf 3162443))) (node (node (node (lf 109962438189190) (lf 131951059927056) (lf 109962438189190) (lf 109962438189190)) (lf 15637881001) (lf 99740291233316286277107722) (lf 1080994218401956012)) (node (node (lf 114908697059469) (lf 548899) (lf 114908697059469) (lf 114908697059469)) (lf 62126769446957) (lf 132505178595473) (lf 66527500640313)) (node (node (lf 50031738724379) (lf 133053792796736) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 53332287234073) (lf 3260709)) (node (lf 53328528777233) (lf 35738221944865) (lf 16309379299) (lf 3391835))) (node (node (node (lf 11476885643) (lf 15704342552) (lf 11476885643) (lf 11476885643)) (lf 129204361715851) (lf 5436448843) (lf 132506722107568)) (node (node (lf 3422740499) (lf 16912769148) (lf 3422740499) (lf 3422740499)) (lf 132504104607889) (lf 102158438002440724053245970) (lf 139104597410012)) (node (node (lf 120407194820755) (lf 128656685744206) (lf 120407194820755) (lf 120407194820755)) (lf 1414163272302936090) (lf 1810525) (lf 3309875)) (node (lf 1008911880453079196) (lf 680003) (lf 66528037642281) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (lf 1482921) (lf 14430101703) (lf 129207851638955)) (node (node (lf 25840603766799) (lf 133051376877596) (lf 25840603766799) (lf 25840603766799)) (lf 15906250925) (lf 1504246261309063182) (lf 112434528969722038816768052)) (node (node (lf 116560313360530) (lf 14630469686) (lf 116560313360530) (lf 116560313360530)) (lf 3557187605) (lf 7852433429) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 128657893703776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311917) (lf 139103322218709) (lf 3506497))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 13490512009) (lf 110016824881924623227781164)) (node (node (lf 96217938911371) (lf 131951999451166) (lf 96217938911371) (lf 96217938911371)) (lf 11745452199) (lf 62128917192781) (lf 942167)) (node (node (lf 117658348609682) (lf 131953878499386) (lf 117658348609682) (lf 117658348609682)) (lf 3825655859) (lf 118211661586583) (lf 3391773)) (node (node (lf 35736342749213) (lf 138554572243056) (lf 35736342749213) (lf 35736342749213)) (lf 139100905906333) (lf 1585320401323098144) (lf 3359055))) (node (node (node (lf 1812062219) (lf 10469212184) (lf 1812062219) (lf 1812062219)) (lf 58827026571307) (lf 129207314784459) (lf 62129722499121)) (node (node (lf 114910844559497) (lf 14630469667) (lf 114910844559497) (lf 114910844559497)) (lf 97318524526737) (lf 132506252353737) (lf 16712106168)) (node (node (lf 50029859659787) (lf 14362001475) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023577) (lf 51133398212635) (lf 3211559)) (node (lf 53330676293657) (lf 1441187618913386528) (lf 893029) (lf 3318163))) (node (node (node (lf 1155085) (lf 16912449560) (lf 1155085) (lf 1155085)) (lf 8633859947400709554314) (lf 5436448781) (lf 7852679219)) (node (node (lf 5570453523) (lf 11677491246) (lf 5570453523) (lf 5570453523)) (lf 8855301943827363070096) (lf 133605361361107) (lf 1139544861982818492)) (node (node (lf 120409073868939) (lf 138552290541646) (lf 120409073868939) (lf 120409073868939)) (lf 12685107355) (lf 53332555816989) (lf 3408183)) (node (lf 417827) (lf 696387) (lf 16175145129) (lf 3391851)))) (node (node (node (node (lf 89070240874630) (lf 3342711) (lf 89070240874630) (lf 89070240874630)) (lf 30239724216359) (lf 963883583378350214) (lf 129758144315562)) (node (node (lf 43432789794827) (lf 10940039198) (lf 43432789794827) (lf 43432789794827)) (lf 8707709976289488486540) (lf 114912858267791) (lf 139104664576213)) (node (node (lf 30238650343447) (lf 16107044918) (lf 30238650343447) (lf 30238650343447)) (lf 4094074901) (lf 16443482325) (lf 3244301)) (node (node (lf 17044242358287) (lf 138553498501216) (lf 17044242358287) (lf 17044242358287)) (lf 139101174472891) (lf 139103322218653) (lf 3195205))) (node (node (node (lf 13355835527) (lf 102264245534736) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 1044949476249747592) (lf 139104127639757)) (node (node (lf 113811198828687) (lf 11677319203) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622125) (lf 123709085573325) (lf 2039929)) (node (node (lf 48932092846103) (lf 12885450816) (lf 48932092846103) (lf 48932092846103)) (lf 3691405335) (lf 118211594469526) (lf 3408159)) (node (lf 53328528793625) (lf 1581231) (lf 123709890896033) (lf 3539279))) (node (node (node (lf 5033385995) (lf 442392) (lf 5033385995) (lf 5033385995)) (lf 58827831861259) (lf 120410416439435) (lf 1657386792259289136)) (node (node (lf 7674638256168252850316) (lf 15704809578) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607919) (lf 8855446076609906966728) (lf 1711436585663037532)) (node (node (lf 87421711769739) (lf 16107044931) (lf 87421711769739) (lf 87421711769739)) (lf 105565532881064) (lf 1558295504352788506) (lf 3326251)) (node (lf 106113677910161) (lf 12953559201) (lf 15637995687) (lf 3490145))) (node (node (node (lf 95117487743115) (lf 95667980976156) (lf 95117487743115) (lf 95117487743115)) (lf 3020251149) (lf 14832738507) (lf 134706483716307)) (node (node (lf 12013707411) (lf 123156980039726) (lf 12013707411) (lf 12013707411)) (lf 32439284424723) (lf 133605092909203) (lf 3227907)) (node (node (lf 33537051025421) (lf 128657222615126) (lf 33537051025421) (lf 33537051025421)) (lf 102816351084699) (lf 68725987057741) (lf 3359035)) (node (lf 1466531) (lf 1745097) (lf 136905372803241) (lf 3244397)))) (node (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (lf 11342766215) (lf 7047028807) (lf 62129722712141)) (node (node (lf 87420906365067) (lf 105563719991326) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899417102) (lf 113813011087502) (lf 139104933028021)) (node (node (lf 47830836371475) (lf 105565599039546) (lf 47830836371475) (lf 47830836371475)) (lf 12685058227) (lf 1761367) (lf 3490065)) (node (node (lf 1288046537603203086) (lf 16643981413) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 139100906021037) (lf 8265136760400524181660) (lf 3342661))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (lf 12416589993) (lf 58829979639883) (lf 139104396091565)) (node (node (lf 44532435656719) (lf 12482723875) (lf 44532435656719) (lf 44532435656719)) (lf 35737416622097) (lf 132505178595529) (lf 8121032793)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558581) (lf 53332287348761) (lf 3522847)) (node (lf 18143888220177) (lf 1433759) (lf 15101198496) (lf 3342675))) (node (node (node (lf 13624254603) (lf 13825064984) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 981897982156300426) (lf 132506789224625)) (node (node (lf 1543675923) (lf 16241680498) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 1728595) (lf 139104664527069)) (node (node (lf 102814874558603) (lf 117661569302606) (lf 102814874558603) (lf 102814874558603)) (lf 33539064487963) (lf 990912328639266970) (lf 3457327)) (node (lf 123705863938193) (lf 106115557171361) (lf 15570878630) (lf 3195235))) (node (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 15906513101) (lf 134156727894226)) (node (node (lf 14161207443) (lf 133052584837166) (lf 14161207443) (lf 14161207443)) (lf 133603213615283) (lf 1089990970819895442) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 138552827412566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026797) (lf 123709890977997) (lf 3522875)) (node (lf 368681) (lf 47834058006599) (lf 59930564976683) (lf 3375473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23da4dbc4f30a61 0x18b24dcc8430586 0xb3447649bb8b9e 0xb0441c49bd8586) (w 0x12324dfc9bd1066 0x10ac24d49c18952 0xff429849c3893e 0x271e047829e938b)) (q (w 0x1e1c4e4c82b0e69 0x1e1a4e6c1991397 0x272c1e749cf9056 0x26442a4886893a3) (w 0x5440cc49d3935a 0x1e46383879093ab 0x1cf41e887050f1d 0x27660a8892893af))) (q (q (w 0x1d6a4edc5c70bb1 0x6f42d949dd9056 0x27864e487d093bf 0x20ac3bb49e3833a) (w 0x20c24f3c7d113cb 0x1d6a4f4c8af096a 0x152443049eb939e 0x27be22a855c93db)) (q (w 0x12724f8c23d0bf5 0x20ac3ff49f38066 0x12ec26083fa93eb 0x27e622683fa93ef) (w 0x66c39fc7070e7d 0x1e6440a87f693f7 0x1c7a316c3f30c5a 0x1fde404871f8fb2)))) (q (q (q (w 0x21924fec9dd0ffd 0xb041e845418a82 0x261c2b7888c93ff 0x1d7c403873a9403) (w 0x28160e6885a9407 0x6f4503c1510335 0x240435588f29413 0x1aac359891a9417)) (q (w 0x25f4356890c941b 0x94c14f4a0f941a 0x6f40dc88429423 0x16cc36386569427) (w 0x1e1c3e887ff07a2 0x7dc18180168d8f 0x1d9640d8764942b 0x285e10282fd0e82))) (q (q (w 0x1a9a50cc3830795 0x27ac50c4a1b864a 0x10ac29a4a1d853a 0x2886501819a943f) (w 0x288e0db81170339 0x1e1a512c31d0609 0x18c43304a2793ca 0x28ae34886829453)) (q (w 0x28b61e789cb0339 0x28be41088230fa5 0x28c61dc83b71131 0x207a519c8cd002d) (w 0xeac45a4a358e12 0x1f643eb4a37913e 0x16c451dc78f1473 0x1eca51fc3cf147b))))) (q (q (q (q (w 0x133c2df47b3900e 0x1ed63ec87b49483 0x1c043b84a438ec2 0x1dc64f085b08e03) (w 0x291641088230f11 0x291e0ae8161002d 0x1f44524c82b0f89 0x2936382877c9497)) (q (w 0x1cdc527c8230ef1 0x293652687ca94a3 0x291e4608a47124d 0x57c468c8d1002d) (w 0x291e523816302b6 0x5a529ca49103d 0x231400b4a5591ce 0x234e4698016918b))) (q (q (w 0x1e7a460c8c1002d 0x295e3a583f30dfe 0x163c52cc4bd07f5 0x296e2dd85bf0b26) (w 0x296252ec40f0931 0x163c1fd4a598afe 0x28ec1e74a5f8b26 0x1d7e381875e94c3)) (q (w 0xa82531c78d0542 0xfea3adc7090eb6 0x20ac3b64a65896e 0x299e17883648edb) (w 0x1cd23e0c82b0f81 0x1c1c405473593ea 0x1ab44854a698cae 0x1acc4834a6b92da)))) (q (q (q (w 0x2292537c93b14db 0x5a538c89b0d66 0x1c1c3b148bd917a 0x29d6359891c94e7) (w 0x246a53bc58907f5 0x29e6488890d0a7a 0x20823e0c7c10fa1 0x1c1439e4a7b9046)) (q (w 0x24fc1a289948e7b 0x23341094a7d9222 0x29fe3ca83f2919b 0x22ca473c8e70425) (w 0x1d2a540c89b0d5a 0x158a37fc2050dfe 0x3fc2b0474b88ae 0x2a1634886ce9507))) (q (q (w 0x2a1e48386ad1291 0x2a2648886ad1329 0x1c1638287d70b62 0x1a023b7ca4f0edd) (w 0x28d43d74a8b8d22 0x2a362e38612946b 0x1eba547ca63079d 0x2a4e3e88a919056)) (q (w 0x1b2a54ac8230f8d 0x1ecc39d4a978d22 0x25e254dc4911533 0x18f43324a9d8bd6) (w 0x8742f785de953f 0x2a8e19e86ce9543 0x22644788a9b0339 0x126403280b8954b)))))) (q (q (q (q (q (w 0x115c2ae4aa7893a 0xe0c1c088929553 0x223c1c089309557 0x21dc1c88902955b) (w 0x2ac64eb819c955f 0x5a559c8b9002d 0x280c0ce48c99192 0x18ec30a4ab58542)) (q (w 0x199a30ac44b04be 0x201255bc237047a 0x15c44c04ab98e06 0x185a55dc887132e) (w 0x192a55ec2870526 0xfe426e4abf88fe 0x20ac3f64ac187ee 0x2b16209849c9587))) (q (q (w 0x2b1e1c5825306cd 0xd661ad820f06b1 0xf421adc2bf07a1 0x11d42314a6394c6) (w 0x1fb64fa87ec9593 0x15842b2847708c1 0x2b3611f82e89597 0x207a567ca450799)) (q (w 0x4a400b4ad19586 0x1e1c1e64ad38256 0xf34513836495ab 0x2b660e7886095af) (w 0x1d0456dc81b0de1 0x95456ec2050012 0xad43324adf849e 0x2b8e12982a295c3)))) (q (q (q (w 0xf3a572c34310c1 0x22573c29f13d6 0x16d2378c6f30de2 0x29ec40046f38a92) (w 0x2bae01d849c95d3 0x234a576c6890db1 0x208c3ae4aef82ce 0xd1443647798ef2)) (q (w 0x289c1e64af18686 0x2bd6513836695e7 0x2bde49982531201 0x1dfa57cc4bf07f5) (w 0x186c36e47078e0e 0x2bee4f2881e8eff 0x2bf603380690c31 0x186257fc455093d))) (q (q (w 0x184a580c06300ca 0x27d43d74b038c62 0x2014381878c8f5f 0x201631886e68e07) (w 0x15824fac58514ed 0x201c3f84a7782da 0x1bb419486e6960b 0x2c261298604960f)) (q (w 0x191a3f7c8230fdd 0x186c3764b0b8cba 0x17b43304b0d86f6 0x27f64fe829e961f) (w 0x1ee63ca881b0f71 0x1e543d3c81b0f4d 0x2962588c3f30886 0x130c2dc4a598afa))))) (q (q (q (q (w 0x2d405b8ab29627 0x2c5622a8564816f 0x211a58bc69d0dd5 0xb0458cc8fd057e) (w 0x26fc58c4b1b8532 0x2c7630e86dc9633 0x1b2a58fcad10db9 0xd1c4a44b218bc6)) (q (w 0x2c8e203849c868f 0x1592592c4050a69 0x187432a4b2789e6 0x2cae207849e9653) (w 0xfea596c0610935 0xe2c43e4b2f8afe 0x2cce20284989663 0xfea59ac4770ac1))) (q (q (w 0x10c42dc4b378892 0x2cee21583fa9673 0x2cf62dc853508ea 0xfea570c61b15c1) (w 0xc943524b3f8a22 0x2cba5a0c6cb0da6 0x6842df4b2f8afa 0x2d1610683569687)) (q (w 0x16ea5a3c23f06ad 0x1a243654b498342 0x1b4a5a6c5e31697 0x176a5a7c33d0bc6) (w 0x12f45324b518446 0x1d8e534876294cb 0x1b72429c853002d 0x1e52384c709103e)))) (q (q (q (w 0x29a61f9800915b6 0x2b6e17982f715b9 0x1b8c5a9c3290d4d 0x14cc28885ba8dc7) (w 0x81e103801696ab 0x16ea5abc4cf07f5 0x8125acc5bf08fa 0xdec3764a5794ae)) (q (w 0x2d7607f813096b7 0x168a530ca610b5d 0x16ca2d0c5a107f2 0x1f6440445a3896a) (w 0x2d86279853296bf 0x2d8e2c4844f0ac5 0x15845b2c5170cfd 0x115424c4b6789de))) (q (q (w 0x2dae2c1856096d3 0x1b3a5b6c5f90d95 0x20d2123c6cb048e 0x3525b7c8e9011e) (w 0x295a06ac47d090a 0x27842d74b718502 0x2cd42b24b738332 0x2dd608c8198966b)) (q (w 0x66a5bbc8230e6d 0xe0c0dc836514a2 0x10ec2208a6896f3 0x10c421585de8883) (w 0x2df62e3867e96f7 0x2dd45bfca5106cd 0x1a42304b81827e 0xf325c1c5610aba))))))) (q (q (q (q (q (q (w 0x77c26d4b858722 0xfe41fb85b90b76 0x2e262418648970f 0x1c262a887090f89) (w 0x18025c5c2e30cc5 0x10bc0234b8d8c3a 0x10be12280318062 0x6725c7c5eb0ccd)) (q (w 0x14942d74b9196de 0x1f1e5bb87c69727 0x2dde0a8855513aa 0x15525abc4c916ad) (w 0x2e225cac43f0282 0x2e263338661051e 0x1fc63f888070f91 0x2e5e21f86070aa2))) (q (q (w 0x66c5ccc9e10b65 0x2e7604884ab1737 0x117a5cfc13f0331 0x213a5d0c3fb09d2) (w 0x11a5d1c82d035a 0x2e9606d80d70056 0x15525d3c40f0a6d 0xd45534ba98ada)) (q (w 0x1a45964bab893a 0x154c52585ae965b 0x2ebe4df83d0975b 0x12725d8c6370c21) (w 0x2d7c3eb4bb38156 0x179c165865296bf 0x2ede27988f4976b 0x21525dcc2f10d05)))) (q (q (q (w 0x2a4c2464bbb836e 0x2e640cc4bbd8b66 0x2f062548650977f 0x16ca5e1c5ef0bb5) (w 0x13544194bc5894e 0x2f261d08876978f 0x2f2e2b6856f1206 0x21525ddcbbb1131)) (q (w 0x1e7c1f94bcd8a92 0x192c10f8bc28f3f 0x1ab44744bc38426 0x2f4652286dc979f) (w 0x23aa5e9ca3111d9 0x21525eac8ed0706 0x9a450a4bd78a7e 0x2f6e2b8887697b3))) (q (q (w 0x2f76182801104d5 0x22624f0c9e10331 0x1e445c24bdf877a 0x1e4c3b94be18fb6) (w 0x14c401d85328ee7 0x126c01b849897c7 0x2f9e5eb88f297cb 0x2f525f4c033093d)) (q (w 0x2f5644c8a31077a 0x16b25f5c38b06c9 0x2f925f6c65116be 0x1ebc3284bef8986) (w 0x2fce0d485bc97e3 0x1a4c5facbcf1201 0x2fe62e38bf78cfe 0x6a415a80d71065))))) (q (q (q (q (w 0x226205ec087017a 0x12a432a4bfb8156 0xf45ec8bdc97fb 0x1a9c2f985d90bb6) (w 0x1a1c30c83210426 0x18dc31d85c70cfe 0x22e45fc83fb08f2 0x2ffe52585b097bb)) (q (w 0x120c600c47f0b71 0x13ac602c3fb1807 0x1f7440d8794980f 0x10e4384479587e6) (w 0x6c40c588769813 0x28943684c0b8352 0x1b5c13486890d02 0x1f6420a8827002e))) (q (q (w 0x16b42f187d70bb2 0x15b447884a917da 0x11fc30c890314ba 0xfec47a84790c6e) (w 0x22e427584f709e6 0x30362e38bdd0c36 0x23cc607c6b311d1 0x303647e8c0d1823)) (q (w 0x17cc2ed82390da5 0x1b3c1b98a249827 0x304c10986950d02 0x11e431d86191172) (w 0x23cc27584f707f6 0x30345eb85c717ba 0x23dc6038c108c77 0x105a31dcbdd0c76)))) (q (q (q (w 0xfca606c45f0016 0x2fec24d47998f32 0x4f447888331816 0x16bc2a984a9096a) (w 0x20ac3e987c50b5a 0x1b5c410881f1046 0x15b434486a70656 0x1ae436b48219206)) (q (w 0x16b43eb87d9104e 0x297447884a917da 0x2084340810509f6 0x171c2a6890109be) (w 0x1b5a3ebc9030ada 0x1f5a410c65115d2 0x120c23f8487179a 0x186c1fd84790c6e))) (q (q (w 0x18ec48088fd17ba 0x176c01e84168faf 0x17825fdc5d917db 0x13ac5054c0b8826) (w 0x1f5e31d8bdd0fae 0x27c62ec89f10bc1 0x1f5c47a84f31415 0x2f723ebc63b17ba)) (q (w 0x1f5c47b8a0b180e 0x17ac365463b8c76 0x13ac2898a0b0faf 0x2f7431d863307f6) (w 0x2f560a88bd48c77 0x1b9a5eec36306d2 0x2b4c5dd4c078d22 0x5441b44ad39172)))))) (q (q (q (q (q (w 0x76c55788ec9777 0x16e42df8595182b 0x16ec0ea8c14982f 0x20ca60acc1708fa) (w 0x5442aa4c1783be 0x12b460b85c09833 0x1e741f945c18942 0x305e227855c8f3b)) (q (w 0x19fc34383210d4d 0x30760ed8b589837 0x2f4a60fc703079d 0x16c25e9c1b7039e) (w 0x244610c48f1526 0x5045e488ea9847 0x1ee41f94bc982a2 0xdcc5ee88ea8f73))) (q (q (w 0x1f2a5eec2f10496 0x5bc2b24c258fb2 0x2f7e5ef88ea984f 0x1f161e689cf0f89) (w 0x273e0a0814717bd 0x1b9a5e9cbd310a9 0x2f842d745858b0a 0x1844035845e97bf)) (q (w 0x163c3734be18c26 0x1842615c6971853 0x17ec5fd4c2d8872 0x5c1358be3041a) (w 0x117c2b0810106ee 0x17ec5a84c2f80d6 0x104c50a826b041a 0x145c34989f1185e)))) (q (q (q (w 0x1ac343867f07f2 0xdc4143826a96a3 0x4041bb830486e3 0x1ac45c845f0ac2) (w 0xfe428b8b511626 0x19fc34383211172 0x11dc23a85b886ef 0xddc617c3fb16a3)) (q (w 0x18ec54685c70c22 0x5c5f18a0a86ef 0x1a1c45c8b670202 0x1ac22f867f0d26) (w 0x2f545d44c3187f2 0x1f6440f87cb0db6 0x23ac3bb877d1056 0x1dde2b6837317ba))) (q (q (w 0x23d23e5c40f0a61 0x240c61884550eee 0x1a1c3448a8d0d2e 0x171c30884390cfe) (w 0x20ae1bb88f70c76 0x1b6a3bbc7771205 0x1bb43bb48eb95f6 0xfec227847711ea)) (q (w 0x1a241bb88f71056 0x1ac1b884390cfe 0x2a342e386870c22 0x19821b8c8b90c76) (w 0x78c41943778bd6 0x2440cd477791da 0x22e61a183d09057 0x2a6e0488a9b0335))))) (q (q (q (q (w 0x88a183c1f7060d 0x7e42e4422383e6 0x9ae0fa826a8b93 0x9ba136c1f504d9) (w 0x7dc182426f83ea 0x28960fb8a24860b 0x2da58cc3c31631 0x145c37140b78162)) (q (w 0x96e0f6825a8dc7 0x111a201c3e30805 0xf94222444787ca 0x110e1f28442888b) (w 0x17a212ec1ed04b9 0x174434745e98b9a 0xbf60f782fc8d1f 0x18aa317c5cf0c5d))) (q (q (w 0xf9c273462b8b9e 0x9660f6825889cf 0x171210dc1eb0435 0x7bc50b45c583e2) (w 0x2e1e2c88b86942f 0x110256fc1ed15bd 0x3c5e1444187ca 0x1bee37d80089787)) (q (w 0x2237ec6fd0011 0x1bdc00446f58dea 0x2637c80088def 0x3c2014c70b0051) (w 0x1d0410240f18e46 0x1c2e3a182048df3 0x812391c7450409 0x1d2410247418e8e)))) (q (q (q (w 0xa0e3ac8282840b 0xfca18dc76b0635 0x1e6c1f947438f2e 0x1d1640986b487e7) (w 0x1cba35ac8170d69 0x2064393472f9046 0xa640c80288e4f 0x1c72078c81901e1)) (q (w 0x1f64398471d900e 0x1c863c987208e63 0x1cca394c7930e51 0x206c3ee47338f26) (w 0x1d2640d87a08e8f 0x1f7a3a6c81b0e99 0x207437a4759903a 0x1c2e40e870a8deb))) (q (q (w 0x1c423a1c81d0e85 0x205437b4711902a 0x1c8e40a87228def 0x223b5c8150f31) (w 0x1ff43a040098ffa 0xfce3fe83f28e83 0x1eaa38cc7cf0e31 0x1f3c3de47938f9e)) (q (w 0x1bee3e786fa8f2f 0x1c4a3ccc7cf0f39 0x1e1438d47138f0a 0x1d4e3c287528e37) (w 0x1da23abc7850ead 0x1e143c147698f0a 0x1bf63c286fc8f07 0x5a0f9c1f3002d)))))))) (q (q (q (q (q (q (q (w 0x7e400b420b8416 0x7d60fa801683f3 0x5a0fbc1f7002d 0x225c00b42098412) (w 0x1e6e46f80168f0b 0x5a3cec8db002d 0x238c00b47a190ea 0x5e46b80168f57)) (q (w 0x84a007c00f0425 0x5410940138026 0x172c1f485c4802b 0x171623f8b0a8427) (w 0x2e723dec1ab1701 0xdcc51247cf8376 0x2c4c20989f10d9e 0x144c22f81f50d02))) (q (q (w 0xfec277851109e2 0x84418247d980d6 0x1f76082837304d6 0xdc45468b510fb1) (w 0x1f6631d85c70c22 0xd923efca950f61 0x51c5f547fd949e 0x4c00781f6900f)) (q (w 0x20562b385bc9027 0x1a0240bc3810799 0x199240cc4fb020a 0x1e441e7481b8906) (w 0xd861b08604903b 0x208e1e787030ca9 0x1cda43ac7c70335 0x14445b247fd8ffa)))) (q (q (q (w 0x1a042898686912f 0x236e54c819a91af 0x118a46fc19b1131 0x127424c88e380ca) (w 0x174c3658bf49617 0x225c60788f30a62 0x4b25a8c5110a2e 0x3dc2998be31692)) (q (w 0x2d96341851d1822 0x2e340488bc711f9 0x2d243f78899154a 0xff4088848d0f62) (w 0x1aac47985310a66 0x240c48084a10352 0x1a5c34985b90b76 0x2e0c47a843f16ca))) (q (q (w 0xfec5a888fb0912 0x1922552c5c30fb2 0x2e063308667051e 0x2d461fd8b5116c9) (w 0x2d4434987cb1415 0x2fdc1fd8aa511e2 0x1f1c2ab4aa587f6 0x2a942758c1096a3)) (q (w 0xa4c3234aa587f6 0x2e766148b658dd6 0x15525e3c38f0dfd 0x15c40a386dd14a6) (w 0x1a4c3eb4bd58716 0x10041ff8a6897bb 0x10061c18c1e87ff 0x2e325f5c5711729))))) (q (q (q (q (w 0x2ae432a4bf7960a 0x26fc41284ad181f 0x30540ec86dd1066 0x30565ac86d5183a) (w 0x2f6e5ac81d517b6 0x1b7404883910eed 0x292439f881f0336 0x22640a08b950f9a)) (q (w 0x2d640d4861d182a 0x1dde2ca88770ace 0x1554557881d0f99 0xad41ee89cf11da) (w 0x21dc3bb88fd0cca 0x159c241859508fa 0x2d640d4843f0daa 0x21dc0f089bc8eef))) (q (q (w 0x2a543ff8beb0caa 0x24424787b11522 0x23f430e8bdb1132 0x128426584c91066) (w 0x10fc5ac87770b72 0x2b0c2e186008eef 0x23ec3bb8aa4903b 0x297460847778fb2)) (q (w 0x12de25b85b908ee 0x177a3ecc4df174d 0x2f441e749bd9756 0x1ddc25b88f0939f) (w 0x170443b44b7954a 0x1dde2e18b8c8b83 0x1f8a5d3c5c30d0d 0x9ba5d5c2130dfa)))) (q (q (q (w 0x2ba436c4bdb80c6 0x10fc52e88f0982b 0x1bf43df4c1f8872 0x540078ab29853) (w 0x137c3414c318026 0x177a61ac2f11867 0xff461bc5e3042a 0x236e46d848e9873)) (q (w 0x12b446d4c3b8122 0x137c5d34c3d8122 0x30046034ba785e2 0x12dc481859317ea) (w 0x5045ba44b7954a 0x30062f58b8896eb 0x199c30d82b5139d 0x15724e7c5eb0cc2))) (q (q (w 0x15fc2dc84f308ea 0x12dc47a8c11187f 0x29ec36d44b7954a 0x11062728440954b) (w 0x154a620c3fd0919 0x28d42464c4394a6 0x28d630e843f0dae 0x1c2630e843f0e11)) (q (w 0x311647f86b111d1 0x1f1c2a94c47896e 0x312e30d86649893 0x1b6a626c2b50dba) (w 0x310e1c581471886 0x1b6c40386710aa5 0x313e4e583cc8ce3 0x14c2628c3a10dd5)))))) (q (q (q (q (q (w 0xa243254c419882 0x184462ac61918a7 0x3166088853498af 0x2f8262dc03503e5) (w 0x1e643fc4c5d8c62 0x194559462b8c56 0x318622a856298bf 0x14cc5f180fb1565)) (q (w 0x318e2ae856100d2 0x15c46214c6589d2 0x18a43138a569887 0x5ac0b38ab298cf) (w 0x31ae53d86d898d3 0x201a636c61d0ca1 0x15c433a866d11d6 0x23ae38388068ceb))) (q (q (w 0x1bac31c83231861 0x1a7412386cf0dce 0x2d965b286e698df 0x4f42b14c718d3a) (w 0x1b9a63ac43918e7 0x1abc4794c778d3a 0x315e22a8c5698f3 0x14ca63dc5eb17f5)) (q (w 0x1a243674c7d89be 0x1a244104c7f867a 0x15c40a386709043 0xf4438186568ce3) (w 0x320e5a686569903 0x32160a085710aa5 0x43a643c3290dd9 0x32260c9818f01ea)))) (q (q (q (w 0x14c2645c0370a6d 0x1544646c3fd09be 0x323e5488a491382 0x11dc3084c918fa2) (w 0x32560e48a609927 0x15423dcc7b909cd 0x2f2c3764c97887e 0x842014bcb8ace)) (q (w 0x326e51c85ac9933 0x32762cc859b07f5 0x5045e488770dda 0x184421c85509793) (w 0x327e1b885c709be 0x1fea650c7910f6d 0x92c54647fb8dfe 0x32960e783cc9947))) (q (q (w 0x13fa653c61d0dad 0x32a629a853101fe 0x32ae20585ed0bb1 0x154a656cbcd1201) (w 0x102c6544caf89be 0x102c2ec4cb187ee 0x32d62e38caa9967 0x198a65bc0ed09cd)) (q (w 0x1f8265cc6650862 0x3b410984e70f2e 0x2b0c5d485510c02 0x1e5e36b881f1492) (w 0xad417383d111d9 0x2ea465b85509977 0x123c64c848c996f 0x199465d88329933))))) (q (q (q (q (w 0x326425085ab0956 0x1f343e487910f66 0xfcc3d187bb196e 0x23e43cb86230e86) (w 0x199a1f9c43f11de 0x171c60d45ab85ce 0x840768baa996f 0x15542a88601009e)) (q (w 0xfc464c4bab891e 0x1bd43dd87a309ce 0x13c01080ed0012 0x123424785550aa2) (w 0x16b43e88a911492 0x862e386108013 0x32ee34b84eb0cfd 0x1a0265ec40b0bbd))) (q (q (w 0x18f45c14cbf8d32 0x116c2b14cc18c62 0xdc2662c1611987 0x1842663c3fb09de) (w 0x2aca664c633089e 0x15742b184f502c2 0x123402984469997 0x11ec0694ccd8922)) (q (w 0x33460008402999f 0xf82631c4f318c5 0x1bfc3f54cd385ce 0x331e2278cc699ab) (w 0x14c266bc0390445 0x28bc2d74cd98816 0x28ec2d74cdb8db6 0x32da66fc3cd19bb)))) (q (q (q (w 0x33641b84bf997f2 0x3386143826a86e3 0x2c9a671c40b13e9 0xfd43254ce582c2) (w 0x8430c863b0512 0x10b42ed4ce78b8e 0xdbc3764ce98bc2 0x32561c08c9499d7)) (q (w 0x2f82676cbd30b5d 0x33be2e3802108ee 0x662678c4150a69 0xbfc3404cf38ee2) (w 0x40c27e4cf58d32 0x4f45334cf78ac6 0x13ea67cc5610d06 0x311a67dc45f0022))) (q (q (w 0x32a267ec5b9099e 0x2e0267fc3f70856 0x31f2680c3f50bda 0x10e42b14d038222) (w 0x340e68185529a0b 0x2042624cc490331 0xfdc5a04d078dfe 0x342e2c383fa9a13)) (q (w 0x120c6294d0d8b16 0x1b32629c6110c32 0xf3436d833d0d12 0x1f6c3e9879114f6) (w 0x273e4e784a10b62 0x96e391875504b5 0x273a687c12b19e1 0x1e9c53f49cf8bd6))))))) (q (q (q (q (q (q (w 0x28bc36e47a7999a 0x33362bd838b0b62 0x1b9a688c03d0445 0x34442ec4d138c7a) (w 0x300447e4d118bb6 0x14d268ac4a10952 0xcf41e84d178816 0x346e6098d109a33)) (q (w 0xfea68ec6330c21 0x17c42ec4d1f8bea 0x32ce2f88cb29a43 0x2d0268cc7911a31) (w 0x17ac3eb8d238a2e 0xfdc2fa8b409a4b 0x1b6c63f83cc9a4f 0x15646204d298706))) (q (q (w 0x8fc6184c418872 0x33de67b855c9a57 0x2af631c8abd0dd9 0x672696c5eb1a35) (w 0xf32697c0c3026a 0x1fa42f44d318706 0x5760ae85609a67 0x332c2288ab309ea)) (q (w 0x34de1c183ce9a6b 0xe469cc2390445 0x1b4c69dc5350bba 0x2ec269fc40b1a7b) (w 0x18dc6754bb1889e 0x10c45a04b6396c6 0x2445584ceb87ee 0x350e2f185d89a83)))) (q (q (q (w 0x1942681cd030331 0x1f5455c86d7169a 0x1a926a2c7d314f6 0xebc3764d478652) (w 0x16c26a5c6391a93 0x8fc3694d4d97a6 0x353e31885f70cc6 0x195a6a8c3f7188d)) (q (w 0x2ebc47644018802 0x18746a285b0975f 0xeb41d78c309aa7 0x355e5e488989aab) (w 0x17026acc6430dd9 0x11022e0c5670ae2 0xe0c530444189c2 0x21dc6aa86ea89c3))) (q (q (w 0x21da6adc5670ade 0x35762b3856f1a96 0x123c32b80bd0b61 0x11d43d98ab90fa6) (w 0x2f843e48a9508f6 0x18ec64f84a90872 0x17ac2f888fd19ce 0x15b42a684890b8e)) (q (w 0x14c205ec5e31206 0x2f46224d5f885a 0x2b3c36d40bd97ea 0x35862e38d1a959f) (w 0x2f66228bf5017a 0x17ac2f88cc719cd 0x339e2798370998f 0x35826b1c4f90d0d))))) (q (q (q (q (w 0x2fd405e88f5198e 0x301a05ecc4511ee 0x1b2c2f8863b19de 0x331e34884890a9a) (w 0x18ec6b2c9f5180d 0x35a62f886ca9acf 0x1a4466388f51ace 0x2f65fa8c45017a)) (q (w 0x1a543ed8d190d99 0xb940e78c310b5e 0x199c47682b505be 0x12ac47e88330b56) (w 0x23bc00484a10952 0x2fd46228669116e 0x1f161c187c48013 0x1542663c383139d))) (q (q (w 0x2a4452489c10a4e 0x356c25485ad0fa2 0x34662f585f311fa 0x1ffa6b3c2930dd5) (w 0x12a430e8651191e 0x23f26b5c56d087e 0x2fd46b58d6d8bd6 0x16c26b5c5e311f6)) (q (w 0x14142a84d6f96be 0x207c3cb8a491ae3 0x18746a286d70b5a 0x147c2b6843f0952) (w 0x10fc00488549ae7 0x26481856d11f6 0x150c3cb861b07e5 0x10fc62286690a8e)))) (q (q (q (w 0x147c00488550ada 0x35cc47e86d3067a 0x240c6b586cb0d12 0x2fd4622866911f6) (w 0x72447640099822 0x355461888770752 0x207444b43f38646 0x120c32883fb0ffe)) (q (w 0xfcc37586e90c36 0x12a42f88c910b62 0x178c12386cf087e 0x2fd462286910d96) (w 0x1a4436588fb1ada 0xfce5fa8c450012 0xfcc4798bd71a31 0x1a4436582471ab6))) (q (q (w 0x2fd4622843f0012 0x2605e88fb11ee 0xfc634783f10bd1 0x15721f9c1170331) (w 0x84a3cbc48308f2 0x28e43f947958f2a 0x19fc30e8820903b 0x34542f585d311fa)) (q (w 0x159c48188fb0bc6 0x6c444c48218a62 0x2c9c0b08c6910ee 0x2b4c40f8a911882) (w 0x351434485b10dae 0x2f8c63185670d96 0x187425484f30a66 0x11f41fd4ad39206)))))) (q (q (q (q (q (w 0x1a4c2058c011883 0x208456988fd0d96 0x23ec63184f30a62 0x20865fa8c451822) (w 0x318c2798d5f13e9 0x208434886cb1822 0x311405e800911ea 0x31b2004c8f717ea)) (q (w 0xbfc34140bd8952 0x18d469548218d2a 0x1ba2569c6610cce 0x206433f4c698c7e) (w 0x242f884b69033 0x32ca636cbf5188a 0x35846224d158b8e 0x2b0c5d54d1997ea))) (q (q (w 0x1b5c40f8a911492 0x23ec30e843f146a 0x19a445b88ef1a32 0x31b436586891206) (w 0x28d647a8bf5188a 0x23b64768aaf159d 0x3044557c40b136d 0x2451a8c45096e)) (q (w 0x77c0f188ec946b 0x12b441985bf0352 0x1a244818a350942 0x31b4369833d0d96) (w 0x2eba419cbf50012 0x2e02476c1a903c2 0x1b2c369869515a6 0x20cc47e8b570bea)))) (q (q (q (w 0x311425b83f51aa2 0x12da419cbf50012 0x28d60048c451672 0x16e42dd84d111d9) (w 0x159c51a8d1891db 0x26fc6074ad39066 0x23b426881e10f1a 0x23ec30e85b90b76)) (q (w 0x28d4369833d15a6 0x21dc2b38bf50b82 0x311400484b70ae2 0x1706419890311ea) (w 0x23f42e08c631821 0x3114419856719fa 0x1a446b445c18012 0x2fd462284b71067))) (q (q (w 0x262e0800911db 0x19c22e0c00b0259 0x103c2ec46718716 0x16602c8b10946b) (w 0x237e04380b711bd 0xfea569c44919ed 0xa241354bab8896 0x2fd61138a56975f)) (q (w 0x14d2636c6a10d9d 0x127a4f9c41113e6 0x144c1fd4cf78146 0x31be2888c6e99fb) (w 0x346605480a31565 0x2b4a638cc7107f5 0x31dc1fd4ad387f2 0x317c24e4c7793ea))))) (q (q (q (q (w 0x317e2078a5d13e6 0x1952695c19d1131 0x357e2d88d5596be 0x14d26b5cd0d0ac5) (w 0x1f2c2078c5f01fe 0x4440d28d2a98bf 0x10146544d2b810e 0x18c24d4d6d87ee)) (q (w 0x35d622c86191ae7 0x34726bbc4070931 0x27cc5594d1d8896 0x1a2c36d4ab39aea) (w 0x35ee1fb859e9af3 0x35f616382cb0dfd 0x327a6bfc1250339 0x292464fcd150c76))) (q (q (w 0x311467388f50fa2 0xdc464f8bb699cf 0x33b46738c10993f 0x20441f84ce791ee) (w 0x8c413d86ff0fd6 0xfc618c86510caa 0xfc46c0c4a118bd 0x2ae433488b711f2)) (q (w 0x29ec36b86dd0faa 0x23ec1f8c61d0fa6 0x240c00488f11822 0x1e64407868e916f) (w 0x339c45b8cec901f 0x240447e8c4511ee 0xfec2258020916f 0x171c68a8cbb0c76)))) (q (q (q (w 0x244788c110c77 0x34ac3ec855091f3 0x1f6c39f849d183e 0x1f6620787d11492) (w 0x22645e4c47f1791 0x346405b8a1f09ba 0x154c21c849f1a56 0x1f6c39f87d90aa2)) (q (w 0x2edc20787d11492 0x2f4c3e584df09ee 0x2447887d991ee 0x240445b88f911f6) (w 0x304447b8ced188a 0x10c455948b7979e 0xdc44ed89f109ee 0x35321b8c40f0b8e))) (q (q (w 0x2f9c559cc5f0942 0xfc464f88fa976f 0x30443e88a491202 0x24478890311fa) (w 0x23f6043849a87e3 0x2447883f1176d 0x2ede683868e87e3 0xc6618c850b101d)) (q (w 0x23dc62283f1116d 0x2f9e349867e87e3 0xc6436b4c1f89d6 0x23e41f843198dba) (w 0x2aca47cc901188a 0x23dc00488f10fb2 0x23e447d8c4507e2 0x22dc47b8bd711e6))))))))) (q (q (q (q (q (q (q (q (w 0xfc647b88b7179a 0x12623ecc4790cc1 0x12e457c48b78896 0x1f2c33b8a3491f3) (w 0x2e0247dc5eb0fae 0x2ace1fd84bf0bea 0x23c462288fb07e1 0x12fc59943f18012)) (q (w 0x2be627b853291f7 0x3042599c5eb1ac1 0x199a1f8c90107e2 0x238c24e4bcd847e) (w 0xfc2471c40f14ba 0xc7c18243f1979e 0x1f663ec8b80979f 0x67a5c5c5ef1715))) (q (q (w 0x2f5e0a885550f8e 0x206264fc477167d 0x1a442e3867f18de 0x2d7c2d94c6f9416) (w 0x33c2676c65119cf 0x104424f8d078066 0xfea665c4551996 0x178421880391a6a)) (q (w 0x28d46328c5f0a6a 0x159c66585c9081e 0x15b447a857b10ee 0x23c447b83f11206) (w 0x21de47f8c790012 0x21dc62fc56718c5 0xfc4481856d11ea 0x57243bcc1111ee)))) (q (q (q (w 0x3fc3e5415d89f2 0x9aa481c40f0a6a 0x2f2c308861308b2 0x34825e5c6311aba) (w 0x8dc1114c63880e 0x332e23f83fa98cb 0x2f2c637863b06e1 0xfc400488f10b8e)) (q (w 0x21dc62288f711ea 0x237c05b8d5686e3 0x297424e83f508f2 0x18ee20788f511c6) (w 0x88c480867716d9 0x10c45bd86ad146a 0x118c1fd88e90016 0xfea5b6c4eb08ea))) (q (q (w 0x2dc50f88991792 0x2db424f8d2b11be 0x1f2c27584f70c76 0x16ca05bc40f11ea) (w 0x2dc4e487d11b02 0xdc447b800911e2 0x2de6088877188a 0x32b434882471ab5)) (q (w 0xfc447a8c4510ee 0xfc205bc0b711ee 0x304405b8c4518be 0xdc65af8656816f) (w 0x2da1f8c4090939 0x69a05bc8f717a6 0x29942df440982aa 0x23c443bcd510c77))))) (q (q (q (q (w 0x226605b81df0012 0x237e20284f70a61 0x2da47bca650b71 0x21de00488f110ee) (w 0x2db620289f3154d 0x282c20385f11379 0x311c43b81d516da 0x23c405b8d5114ca)) (q (w 0x297243bc8990012 0x16e443b85a508ee 0x244788d5114ca 0x29341b34899816e) (w 0x226644c8c78937b 0x101424c85590a61 0x244788d5114ca 0x31e4505c0b7188e))) (q (q (w 0x23c46a88a650b72 0x226605b88990012 0x354453285a50b71 0xfd443b800911e2) (w 0x2dc44c88ff096e 0x354453285b91416 0x304405b800911e2 0x13cc20285308013)) (q (w 0x2dc476800890ef 0x2de34f86ce8013 0x1baa44cc51707f5 0xd5436948ed8d32) (w 0x12d46aa85a29417 0x2f2623d808296db 0x27c25e5c1470aa5 0x3fc0f949f18b8e)))) (q (q (q (w 0x115448a4bd38072 0x15b42704c11921e 0x31162078a0e89c3 0x246c623c54910ad) (w 0x31be0aa88bc98bf 0x215a63cc6171229 0x15ec5ef4cad8396 0xe442bd8a6097bf)) (q (w 0x34660e6885694c3 0x34da690c34f1235 0x1862695c56d147a 0xe4448e4d358b8e) (w 0x35461c586dc9a9b 0x319a208c4110a69 0x31ba2f2c5e50bce 0x1c0c59445e782ae))) (q (q (w 0x31be21f890e98cf 0x35562a4834f19bd 0x355e0a4814d0df9 0x1b6a6adc38d0799) (w 0x35761c683cd062a 0x360615b82bb0df1 0x360e1c18af51a6d 0x36160a5814f0df5)) (q (w 0x361e2ca859107f5 0x15bc64a4d898b72 0xdf41a483cc992b 0x2c5e2cc8b169b17) (w 0x81254fc4cd153d 0x1b4a6c6c2b70576 0x10be018842f0492 0x363e00a80131179)))))) (q (q (q (q (q (w 0x16542c98d4d10f1 0xd41558c649a9b 0x363e0078d8e8557 0x350a6c8c1b710ad) (w 0xefc44d4d438b86 0x36560a887ce9b27 0x215a6cbc1b110f1 0xefc4744d998232)) (q (w 0x3676059849e9b37 0x1baa6cfc47f0c2d 0xee44834da1863e 0x2b841e74da39136) (w 0x40c2ae4ae18dba 0xeb43754da58ac6 0x36a61dc889a9b4f 0x15426d5c21d0bb5))) (q (q (w 0x36be2d78dad9496 0x16f26d8ca93091d 0x9040184db3898a 0x64a6dac0d301ae) (w 0x2e9207ac18f01ea 0x36de06d8249086a 0x36e6145828f0dd9 0x36ee05480a31179)) (q (w 0x315601085c718a9 0x358e45e8a151ac5 0x36f617f86950d01 0x4c2362c6c50dad) (w 0x2ac4854dbf8022 0x370625a84a9106a 0x62c0c682910105 0x370e0a38ac68523)))) (q (q (q (w 0xfea6e2c1410335 0x71c4384dc7880e 0x372605c849a838f 0xe2c5638afb1639) (w 0x37364fa85609b97 0x14d2691cd230d95 0xa826e7c53117a6 0x94c4fe47638ec6)) (q (w 0x11d426c49fd9652 0x2bd657a83ce9ba3 0x7da6e9c12b11a5 0x144462041f781fa) (w 0xc12620c5650ac6 0x1a1c33f8dd58642 0x2b26564849c9baf 0x1a1a6ecc6250db1))) (q (q (w 0xc843434ddb89e6 0x2b726eec4f30cfe 0xc143434ddf84ea 0x34da6f0c4f31bba) (w 0x157a633c2cd18ce 0x4a4468455f88c2 0x8f41114de38256 0x218a6f2c5d90bc2)) (q (w 0x7141e74de7839e 0x5ac5774de98702 0x37ae018849c95df 0xd8a6f6c40b1bc9) (w 0x2ebc30847798ef2 0x4a44294baf8c32 0x103c2f04def90c2 0x37ce1a188529be3))))) (q (q (q (q (w 0x127c24d842b1881 0x37de20583fa9beb 0x37926fcc21516f5 0x2d7c2da4dfb881e) (w 0x120c2cf45b59652 0x20da6fec6eb0dd2 0x30543294dff8586 0x1b4c36785e30d12)) (q (w 0x22e616088b8982b 0xa72700c40f0a69 0x10e43034e0393d6 0x381e20785de9c0b) (w 0x91c19183df06ad 0xdc2f043df8d9e 0x2c6df4037806a 0x13f628884fc9b7f))) (q (q (w 0xd8a704c5eb0bb5 0x2992179c2f3070e 0x1ba2705c5bf0b22 0xc744098639073e) (w 0x4143678247144a 0x383634886810cfe 0x383e30984790c31 0x3846049809d1061)) (q (w 0x3844451808f1079 0x384e25686569c23 0x16ca676c4a919d9 0x2ac26d8c4a91b62) (w 0x6ec41c4e158582 0x16ba70bc93f113e 0x45c5584e198af6 0x387631a86129c37)))) (q (q (q (w 0x387e48786b312e1 0xc7451283b506ad 0x19fc08282470d9e 0x12a42474e218d02) (w 0x389616089389c47 0x227a713c4310da1 0x1e6a714c939013a 0x2302715c013001e)) (q (w 0x38b600a8013001e 0x38be2ad851109fd 0x5400780130f09 0x4c00a88c49c63) (w 0x235c50d4e33801e 0x11fc3244a1b8d02 0x38de33186671c6b 0x5960b281691189))) (q (q (w 0x17820b4cce9082d 0x171c2ed4e398b8e 0x38f628884fa9c77 0x184a6b3cd670dcd) (w 0x12d44b44e3f8c72 0x15bc4494e418956 0x15244314e438ada 0x2d5c3334e459316)) (q (w 0x3926548848e9c8f 0x84a725c6310cc5 0x1232726c6ff0fc6 0x10fc2474e4f887e) (w 0x22142bd898c9ca3 0x2d642d24e439c86 0x1a443744e538b76 0x1dfe53d877e9cab))))))) (q (q (q (q (q (q (w 0x176a72bc4830c8d 0x1a246194e598bc6 0xfd41fb85a49867 0x2aee7218aba9cb7) (w 0x22b2721c5c31cb1 0x395c3754e598c3a 0x2f8c0964e578dd2 0x13441fd4e5d8a66)) (q (w 0xa247184e5f8996 0x297c4fa859e9cc3 0x398e28b8c9d08fa 0x6e213801b0085) (w 0x1e12732c3f909b1 0x16c2733c0a30152 0x225c2dc4e698952 0x39b60f185be9cd7))) (q (q (w 0x39be1fb8b571a01 0x321e3188c871009 0x398e3748e630dd9 0x14c2738c5eb0cc5) (w 0x1a40b84e738ba6 0x1a7c1cd86e89ceb 0x2f362fb8bcc9cef 0x16e273cc1cf10a1)) (q (w 0x1ac444d4e7b96ae 0x1b3273fc8b11cfb 0x1a7c3734e8186aa 0x3a1621f88a69d07) (w 0xfea743c43f0aa9 0x58c2b04e8989a6 0x3a362e38e209d17 0x1d9c10d820105f9)))) (q (q (q (w 0x7c07586fb0ea2 0xa7414f836306ce 0xf2c3c389dd13ca 0x13c1b340eb84a6) (w 0x3a3e4ee89e5053e 0x94c1e580eb0f0e 0x3a3e1298e8e81d7 0x229a748c2530c05)) (q (w 0x70c4284e938ada 0x445d74e9590e2 0x2f64718821d060a 0x171c33f86870d2a) (w 0x3a66359889a9d2f 0x38c274dc40f14e1 0x17cc2ed4e9d9826 0x3a861bd81909d3f))) (q (q (w 0x3a8e20b800d09f5 0x3a9620a84f70f09 0x3a8e1fd844f1d45 0x33ec27c845b0f09) (w 0x3a9e1dd8d1099f7 0x8430c82891d39 0x171c1fa840d19f6 0x2a0434a86931d36)) (q (w 0x842f98e60881b 0xfec7518bfb1c1e 0x3a6c2e38ea5081a 0x103654086950d26) (w 0x17cc2ed803d1d2d 0x171c01082891c62 0x2f641354e619502 0x17cc2ed803d043a))))) (q (q (q (q (w 0x3a5e54085c71c62 0x270443888eb0f6d 0x40407b88a90322 0x228c1fe87850b72) (w 0x3418240f785e2 0xa1c131889d01ee 0x229c1bb88af1d2e 0x11d423b847908f6)) (q (w 0x383c7308439089e 0x1a543498e9b07f6 0x3de2e386871502 0x103407b840b14e1) (w 0x41418240f7916a 0x171c07b8e20881b 0x171c70640f79502 0x39861dd8d1a91d7))) (q (q (w 0x2f6470783fb0be2 0x171c3498695060a 0x23ac07b80110016 0x2a042e38e211502) (w 0xfec2058cfa9d2f 0x2c74d86191c1e 0x1a1c54088eb01ee 0x33ee2e38e9711ae)) (q (w 0x1a5467d82651d39 0x23ac07b8e970d02 0xfea07bc5c71502 0x3152132c6330bda) (w 0x1a6413285fb07ea 0x2c1338de499f7 0x1e1274bc0f70b8e 0x1a0413581050442)))) (q (q (q (w 0x3a6e34a8dbd0cfe 0xbfc3c2822104d5 0x3a7633f8681020a 0x3a6c74e869b19f5) (w 0x8f4144860d1c62 0x3dc4ed85c70bc2 0x3a6c5404cfb9d2e 0x3dc2e385e10422)) (q (w 0x346f24e9b9d2e 0x97c28984fb1d3b 0x276c11e8e9b1c62 0x373c2e380f70bc2) (w 0x1a9c2f883fb089e 0x3a5c206868111ae 0x1b541318cfb0042 0x178411e8e9b1c62))) (q (q (w 0x33ee07b89db0b8e 0x1bb274bce9d0609 0x1a445404e9d8ace 0x1a043438cfb116a) (w 0x38c412f82631d2e 0x171c2f0823d1d36 0x388267dc0f713b6 0x276c2f883fb0d26)) (q (w 0x171c67d8e0f01ee 0x17c41fd40f79502 0x3a5e034817299f7 0x126a74dc4550935) (w 0x17ea751c4c5015a 0x14f42a04ea58862 0x21b429f89948a7b 0x27b44b9453d8a7a)))))) (q (q (q (q (q (w 0x16ec21888988a83 0xc1a44cc5bf16b2 0xc1e190867b020a 0x27b61fb83f909b5) (w 0x14f629e854112f9 0x1bba2a0c43f1351 0x1bbe1fc858f0c8e 0x3aa61d383a31c61)) (q (w 0x38c22f2c5e50ca9 0x2a02755c2e305ba 0x13547084ead8bd6 0x3f46ea4eaf8986) (w 0x235c27585330cfe 0xd541a98e309bab 0x3ace07b88b09d63 0x270a08dc11b10a1))) (q (q (w 0x38da75ac3f508c6 0x6ac1f94eb78bee 0x3ae653c85ae87e7 0x1d343a180070435) (w 0x8b42f487e50fce 0x74445447e58b9a 0x363a509ca131062 0x126a75dc2e305ba)) (q (w 0x2dbc069890b08f6 0x3af64748087013a 0x3af448582e11bd5 0xf74043809d16de) (w 0xee444d83b711d2 0x245c254890a9bd7 0x3afe54689189d7b 0x2454760c24b0c2d)))) (q (q (q (w 0x2dbc25d890a9d87 0x31e2762c8e9013a 0x29cc14f824b04a6 0x11d423f86571016) (w 0x3b164748ec50942 0x16ec6c782db09b9 0x3b141fd85170d42 0xad4218865f122e)) (q (w 0xee444d83b707ba 0x178c36783b5120a 0x13761ec86d30486 0x195c09f89fb1015) (w 0x64c0dd84b510f2 0xb6c1468b6f106a 0x145c350851b1b1e 0x63c43c451b856a))) (q (q (w 0x3b1609e813f13f7 0x195c405873f0336 0xbb40dd84b5051a 0x245c15a8b6f106a) (w 0x159c6b786569d8f 0x20d476381bb096a 0x146c67d4d6f85b6 0x226c1db83d5122e)) (q (w 0x1b3c1da89050772 0xf6436982430bc6 0xf7426e85bf1222 0x17d435083fa8a37) (w 0x1b4c367851b1d76 0x34340c6451b87b2 0x4f409f890f10f2 0x37ac763c19b140e))))) (q (q (q (q (w 0xcac28d83f507aa 0xf6436783dd09ba 0xee444d83b5120a 0x245420788b69d93) (w 0x12a430e890d1216 0x2ae432b86530d5e 0x364476448b78e76 0x1a5448e8919116e)) (q (w 0x146c2f182b50d3e 0x16fc48885eb122e 0x1b3c36983dd09ba 0x146e1dc889b07b2) (w 0x245c28d8d6f1b1d 0x13742df89110bd6 0xad436985e30486 0xedc1ea83d907ba))) (q (q (w 0xed448283b91136 0x4fc2b389fa89bb 0x66c2d8806f027a 0x1c7c39e8a390182) (w 0x146e354891880df 0x94c30d8915151a 0x202414f86550496 0x20d425a806f0ec2)) (q (w 0x363a45bc8e916de 0x22da4fdc2db05c2 0x27ec75d8917056a 0x35be2c185ba916f) (w 0x281c09f890f10f2 0x186c75f4ec98336 0x21e41c586dd1af2 0x246c2c08583123a)))) (q (q (q (w 0x10e469a4d798ace 0x54435485551232 0x246c2b38d79121e 0x92c12989150b76) (w 0x2a5453d875f053e 0x244476487370e76 0xf541ee82b5116e 0x246c47483b5120a)) (q (w 0xee444d8b6f09ba 0x215a45bc9fb076e 0x226c45b8d798366 0x22de4fd88350772) (w 0xbb24fdc3dd0b7d 0x243275fcb571cbe 0x1cf46128d0316ea 0xd9442b877d0356))) (q (q (w 0xbc41c5890f027e 0xcb448e857d10f2 0x145c28c858f0b22 0xf641db89fb1d7e) (w 0x83c1da890507aa 0xee444d88b70422 0x179432b49fb8ace 0x3b1c5b782e7122e)) (q (w 0x1f6c3ea873f1572 0x22ec48481b70de6 0x146442b82b51226 0x12842b383f70a06) (w 0x46450f890c8bcb 0x2744854a1f8222 0x2e440ce84c116eb 0x1bcc3ed873f143e)))))))) (q (q (q (q (q (q (q (w 0x17941fd8857036e 0xedc47483d5123a 0xc2448d83b5120a 0xf741dc889b116e) (w 0x13744fd89110ace 0x21e22f2c47d0942 0x54409f890f0b1a 0x287e50f88568de7)) (q (w 0x128450f8d9119e5 0x245c0d88d5e9723 0x327430d865d10f2 0x17943798b911cc6) (w 0x24141ea82b50942 0x159c1dc889b076a 0x242a2f2c9fb1222 0x27421c865d8936))) (q (q (w 0x29240cd8555010e 0x1bce3ed87d10e7e 0x14cc4858c9f0935 0x66c0888087013a) (w 0x27432e4b918332 0x226c1db88e9010e 0xb9c41a465d8772 0x16c473484ab122e)) (q (w 0x311e62385ae9abf 0x246c1db88e90de6 0x24442b383b91136 0x1bce2f284dd13f6) (w 0x41c17886890659 0x29ec0be83650db6 0xcb61c5872f149e 0x1cdc3e98b911d71)))) (q (q (q (w 0x27d443c891d065a 0xf64379890f1a1a 0x24141db88e907aa 0xee444d88b7076a) (w 0x13744fd89110ace 0x3fc6dd46f38bca 0x12742988535154e 0x29e4485840513e6)) (q (w 0xee41db85af1abe 0x13744fd89110ace 0x36644864b918bca 0x242c24e84051b33) (w 0x6640cd8087013a 0x1bcc5c887db0e7e 0xee444d83b711d2 0x2abc48c45e58bca))) (q (q (w 0x21e468686a9141e 0x17940a8813f121e 0x226c48d83b5120a 0x24446c884dd0772) (w 0x17961dc889b13f6 0xee41db8be51b91 0x43459b8e968de7 0x1bcc5e4819301ea)) (q (w 0x20d43e7890b165a 0x8441dc889b076a 0x27ee09e85bd1222 0x94c557c5c71229) (w 0x1aa414f89191a22 0x37ac0cd873b0ebe 0x241415a810d07f6 0x17ec09e81b7076a))))) (q (q (q (q (w 0x15244fd82e7041e 0x16f448d891110ae 0x226c45b85e509ba 0x23a41ee83d50772) (w 0x1a6c28e4b37876e 0x1aa4507891909d6 0x64c03f83fb1236 0x215c2a489fb166e)) (q (w 0x16f448883d5116e 0x137448d83dd0bca 0x243c6ca890a93f7 0x1ec2b186f3106a) (w 0x4341fd847b00fe 0x15244fd818d031e 0xed448283d510ae 0xee444d88b71236))) (q (q (w 0xf742f285bd1222 0x340c608407b89ba 0x19744858a79158e 0x357c2d789e51492) (w 0x1cdc3e9872d0336 0x15ec1c5832d02fa 0x41c19586eb123a 0xedc47483d507b2)) (q (w 0x241409f84dd116e 0xee444d81b1076a 0xf742f285bd1222 0xcb43e98c46820f) (w 0xcb60d8813f0af6 0x247437586990a35 0x1ec43c832d865a 0xed448283d507b2)))) (q (q (q (w 0xee444d88b71236 0xf742f285bd1222 0xf64196407b89ba 0x246c1da890507aa) (w 0x24441dc889b116e 0x13741ee85e50b7a 0xf66622849c865b 0x242c04e84a91735)) (q (w 0x215c2a481b707b2 0x20c17380c5122e 0x6340c9813d00b6 0x23a41ea832d10f2) (w 0x22dc108891b076e 0x16f448883b91136 0xfd426e83dd0bca 0x12a42d9405b80f6))) (q (q (w 0xb9c3e889170327 0x1f3c0cd88351392 0x276c680432d813a 0x1aa462289190bda) (w 0x242c1ec8dbb05da 0x83c1db88e9065a 0x1bac085807b0422 0x246c2a483d50656)) (q (w 0x21e442b81b709ba 0x244402d88b7020e 0x226c1ee85e50b7a 0x2746d8432b8772) (w 0x245c1f8890b065b 0x82c04182e7018a 0x243c2b1843900be 0xcac09e8151031e)))))) (q (q (q (q (q (w 0x42c42b8549036e 0xfd402d810710f2 0xf542de891100f6 0xed448283b711d2) (w 0x22dc10884dd1236 0x17941ee83b91136 0x94c21c8ec280b7 0x195414f848f0c36)) (q (w 0x1ee55c875f0f66 0x11fc37586a307f5 0x3442062c211157e 0x1aa44fe8919155e) (w 0x287c06286ed123a 0x3b1403d873b033e 0xb9c06689171d4a 0xed448283d5056a))) (q (q (w 0x22dc10784dd1236 0x16c25085e507ba 0x226c1db88e9013a 0x35e444d407b8772) (w 0x2462083c3b9019b 0x2a6c1fe86a913b6 0x330c041410b9236 0x544762890f0902)) (q (w 0x20d4250810b027a 0x1bc76489108107 0x94c14f87610e7a 0x197c0838083122a) (w 0x27403d883505da 0xedc47483d5056a 0x83c26e83b5120a 0xee444d88b70422)))) (q (q (q (w 0x16c25085e507ba 0x85462285de80f7 0x244403787610542 0xbb408384c30cbe) (w 0x23a41ea82b5106a 0x13741da8905076e 0x226c45b8211041e 0x16c25083dd0772)) (q (w 0x2462037c07b1216 0x24543548c4513e2 0x314376891d13fa 0x1bc17384c1122e) (w 0xedc47483d5056a 0x137448d83b5120a 0x16c25085e5116e 0x177a037c07b1216))) (q (q (w 0x283c6228e0119ae 0x1bc5b782e71d4a 0x83c02d807b1216 0xee444d84dd116e) (w 0x72451f405b876e 0xec4376406f8702 0x171203dc48700fe 0x40c7174083851e)) (q (w 0x42e5098e16820f 0x399a00dc22b0035 0x1a5c2c242ed8156 0xf5600a88128657) (w 0x203a1ecc3e70f71 0x724530447b8ba2 0x146e1068eb689bb 0x4ca03dc08100f5))))) (q (q (q (q (w 0x19d2040c12f001a 0x73c6aa412f8716 0x16162c48b628267 0x1a0203dc48500f5) (w 0x322a2e2c8d70d4e 0x340b845e58066 0x45c42c465d8016 0x276c2e38bec8ceb)) (q (w 0x1a9e51c85ae8d47 0x1bce4b784ab1099 0x2c723dcc43f17a9 0x203e3e987cf94f6) (w 0x21f2409c61d0c05 0x33a42fd41c38386 0x78c41848b78bb6 0x1ac13549fb9152))) (q (q (w 0x9aa509c6130c22 0x2a34010806b050a 0x28fe66a85e8943f 0x258a194c3290d99) (w 0x2142530c843095a 0x383c3254a79839a 0xec43754aaf8c26 0x4c00a87aa966f)) (q (w 0x5a42f04b63801e 0x2e4621f855682d3 0x1b6a5e4c43f0c0d 0x11a5f6cc8514a6) (w 0x1fc43034435886a 0x1fde3fb80c28fe3 0x3c009801503f1 0x311e00a81f29823)))) (q (q (q (w 0x25aa352c5130d49 0x262a645c849095a 0x19fa66ac8910ae2 0x13cc5f14d0189e6) (w 0x203e4078e689a07 0x158a6aac1150df9 0x2ba45944d5f82c6 0x1a743674ae9963a)) (q (w 0x364621886d29af3 0x3656557828f0c25 0x1e126d8c2c31061 0x1ffc5944dbb81f6) (w 0x154c61986da9b93 0x22c407b88ac9867 0xd542f986d29bd7 0x3a041a98c109c2f))) (q (q (w 0xd5c3674e2f8d9a 0x147c0958dee9ccf 0x4c00a88529bdf 0x3c00b4e81801e) (w 0xf2a00bc0150026 0x7d24f5c29f13d6 0x232274bc015001e 0x3ade00a8013001e)) (q (w 0x1b8636686e10cc5 0x199275cc5f70da5 0x1a741fd863d1cc6 0x18f46bc83fa9d7f) (w 0x1b4c2fa8ebf0dd2 0x1ba432d86cc9d7f 0x3b1609f88849d87 0x3afa763c19b140e))))))) (q (q (q (q (q (q (w 0x17ac6884ec39d86 0x3b2e358805a9d93 0x1a4434f80151c56 0x3afc16e8eb91d86) (w 0x30c61db8c309d73 0xf5454586b11c55 0xea4715c0151822 0xea46c78eb9074a)) (q (w 0x222a75fceb9074a 0xd8c1b28253027e 0x3b0e7638737149e 0x2602766c6910d99) (w 0x3b12767c963087e 0x17dc3704ec582a2 0x1b8675c8ebf05c6 0x2dda75cca5f0b75))) (q (q (w 0x1ac43cd4ebf887e 0x18fc7158d8e8f37 0x38ae370835506a6 0x3044768c2991d91) (w 0x30c4370835306aa 0x30c6370835506a6 0x31a259fcb3f17c5 0xb7437086630d92)) (q (w 0x1b867158c310752 0x30c6092811710c1 0x24523b7c76f06d1 0x234a634c90504a6) (w 0x38ae0098015001e 0x3b4e0a3815110e1 0x366276ac14110f5 0x6dc4214d999862)))) (q (q (q (w 0x280c5034ed78366 0x15242d64ed9853e 0xa7c521848e9db7 0x3b660478ed89487) (w 0x3b7e1298edd8376 0x26da770c4c70ccd 0x10ac4db4ee3885a 0x225c2e989b69dcb)) (q (w 0x158459a8ee307f6 0x2744f14ee389e6 0x299459649e39cd2 0x3ba609f83f29dcf) (w 0x38fa775c1f70a65 0xb041e7426384c6 0x3bb60da88649c7f 0x3bbe1a181b50799))) (q (q (w 0x17a2243c4870c95 0x442e0422d845a 0x3bce04e8ab49de3 0x3bd615f808f1561) (w 0xbf434787691021 0x163437547698622 0x20464bf89711106 0x3bde35886b312f5)) (q (w 0x226636788990da5 0x26fe58d89bf1289 0xbaa5e8cbd11431 0x18747484ef9847e) (w 0x3bf600883049df7 0x2fb61c8857117d9 0x155277fc0fd0a65 0xa3c06b49bd937a))))) (q (q (q (q (w 0x35c41f4f01852a 0x2fe0d484a1017e 0x3c0e0a8808f0335 0x1e62782c08f1149) (w 0xe345e34f078ae6 0x2b6656c8d36978f 0x15dc2b9831508f5 0x187458e86d9079a)) (q (w 0x15dc2b9879e9e13 0x3c3622d86189e17 0x3c1a5e2c5451789 0x1de414e4f078aee) (w 0x1a2c3468e4c8ef3 0x1a361108c0a8d17 0x86a605cd7d0fc5 0x393614e829f003e))) (q (q (w 0x15cc33584b30f29 0x2c7436c8b290aee 0x1e243c68a7b1572 0x10942d9466b879e) (w 0x19aa3cac4b30ca2 0x3664452466b8c3a 0x1b1636285ac9e1f 0x15dc2b984a91621)) (q (w 0x2c7459487950ada 0x1e3c53d8ab91472 0x18741e787890f1a 0x3c460ad8a329623) (w 0x62205fc087017d 0x58c6304f1380ea 0x3c560da886098c3 0x393637c874d1c99)))) (q (q (q (w 0x3bda78bcd990339 0x13e453b4f198b8e 0x2a60548ac494ef 0x18b2651c61b1945) (w 0x574441462d88e2 0x159c2b6857b12e2 0x3c762b685b09e37 0x100a78fc4551b49)) (q (w 0x28ca790c6fd0f4a 0x31ac3c44f2397ca 0x3c9611b8d1098d7 0x1a9a793c45517c9) (w 0x1b6c56788270d86 0x1af435d8cde8d4f 0x31d430346a78d4e 0x31d64f28ac306ce))) (q (q (w 0x1e1c66fceef10c1 0x5343784f2993ca 0x3cae2f586cc829b 0xe0c794cf2906c5) (w 0x3ca2796c90d1276 0x1a02794c97b05f2 0x3cbe4bb890d1e32 0x171c74fc21d1d3d)) (q (w 0x283c34a88cd1e63 0x97e4bb825f1e5e 0x97c4bd82f91e59 0x97e12588a5121a) (w 0x2a7473882891c6d 0x1e547844f2d92f2 0x1e4451c87ff103e 0x180c3fa87f31586)))))) (q (q (q (q (q (w 0xa9c7964f098c3a 0x3cce3c88cde9e5f 0x3cbc30e86030fea 0x243434085c3141e) (w 0x229449d83830daa 0x249412f85fd0496 0xb5416888cc9e5f 0x3cb64bc8f2d1e6b)) (q (w 0xcbc1098c0b1431 0x2b0c1b182f30c06 0x20a440f87910e0e 0x1a54796861d0db2) (w 0x25d47978689141e 0xe0c36a890d1196 0x97c2fe824b1276 0x92c7948669124a))) (q (q (w 0x249449d8383121a 0x5445d4425f914a 0x302e21c845512e2 0x3c6c2b181611e45) (w 0x3c8e2b689710ace 0xf3424680bf0925 0x1e4454883fd067a 0xa3c4af89db0da6)) (q (w 0x17c4414881f052a 0xfec36c88cd18c6 0x1a2434a861b0872 0x184c30c88d71e62) (w 0x283c78c8e211c1e 0x25dc49d8383121a 0x3ca677b890c817f 0x3ca2796c4c50b7d)))) (q (q (q (w 0xab424d40bf817e 0x164472f4f2f88f2 0x2e0279bc5bf0b76 0x1b54791837708f2) (w 0x3c8e2bd88830bd6 0x273c7918bdd11f1 0x15b402c49cf837a 0x3c243ca85770ae6)) (q (w 0x25e430e8b1d171a 0x25d44a78489139e 0x1660de86690bfa 0x1b6430d8f351ce1) (w 0x3c263eb86890d2a 0x187405e8b4d0db1 0x1a025a6cf0912f2 0x25e42e1861d15da))) (q (q (w 0x2d344af89cf00b2 0x2b0c53d8ab91472 0x1e1c3c4878d0f1e 0x6f41e68a0f0d5a) (w 0x3c8e2fe890d12e6 0x158c5f28ee71465 0x2e3458e84390ace 0x1e1c3c48ac314f6)) (q (w 0x13bc27c8cdf14ca 0x2f9634086830b86 0x1a2436c8f331051 0x391c797866099bf) (w 0x17ac5ee84c307f6 0x2fcc4ea4ee79cde 0xd942a983370ace 0x5444e489e51492))))) (q (q (q (q (w 0x2c740d4881497e7 0x2fcc3c3881f079a 0x6e463348158706 0x2fce25084c5107e) (w 0x2f9426f881512e1 0x337c5f983830d06 0x243477389790c3a 0x283c2fe83830daa)) (q (w 0x2444e48f1697cb 0x286441f87870372 0x2f7472382b505b2 0x36640cc4bf38bd6) (w 0x10e42b38563027a 0x2b0c53d8b8d163a 0xf343c387891392 0x243440a89711e2a))) (q (q (w 0x2c8432848158706 0xe0c1e6878d1572 0x205478a84a10c3a 0x1a0c2e184df141e) (w 0x25e430e8cdf0d02 0x283c5f2895f17e6 0x22941c1890d1e46 0x2fc49d890d15ca)) (q (w 0x2fe492825f1e52 0x13ea12fc2cd1c25 0x155240ac68711ae 0x2fa590c6dd0bfe) (w 0x2f745ab40bf877e 0x29ec54a8c3297cb 0x30ce17b836897e7 0x160c66fc1e10b75)))) (q (q (q (w 0x39a2709c13f1106 0x29440cf4ee78fa2 0x25c2791c3671e2f 0x1b3a709c1511c26) (w 0x3c72794c69506a6 0xedc05f4f1d896a 0x2c540c089ee817f 0x2c5622a86190cfa)) (q (w 0x3652797ce5f0b7d 0x2d3478489771e32 0x19ac4bc4b4d8daa 0x2c544bb89cf00b2) (w 0x1ab45078b4d12be 0x24344ba894f12e6 0x1e2453d87871586 0x1e3c51c878d1572))) (q (q (w 0x1660d482b5079e 0x83c1088f2b05dd 0x283c1828a25060e 0x160c0ef815d0ac2) (w 0x92c4b8888300b2 0xd8c09e8151027e 0xf3c3c389e506ca 0xe0c05f82f1056a)) (q (w 0x6a449288a51276 0xbbe09086f080b3 0x158451283071e55 0x249466385671e36) (w 0x273e12582b2860f 0xcec1b18087042a 0x27243b689e5033a 0x36641a18eef0f0e)))))))))) (q (q (q (q (w 0xe0c3b6c90d10c2 0xbc40d48059162b 0x2494452893b017e 0x25dc3358b8c80b3) (w 0x25e46fa843908aa 0x2d344af8307055a 0x24344ba894f141e 0x2ae43c48a7b1586)) (q (w 0xd8c125813d0f1a 0x27941b2815112e2 0xe0c15a83cf0f0e 0xab649280bf05e2) (w 0x220c1568d6f12e5 0xd940a8813f12e2 0xad41e7878713ca 0x24941c180bf05e2))) (q (q (w 0x16443081b5162a 0x24ec05f82f1124a 0x1664868ef7114a 0x16205fc2b5079d) (w 0x10845344059877e 0x12c28780df003a 0x16bc2d886db08de 0x5fc0be819b0332)) (q (w 0x1cc439e8a39103e 0x15ec1b2877d13ca 0x33ca00ec38b027e 0x162025c1510ada) (w 0xebc4664059876e 0x1ab44be42ad875a 0x90c11f8ecd060f 0x2e52156c97f055a)))) (q (w 0x1a44183446f8f8e 0x163415686eb060f 0x1e1c4e489d512e2 0xad41a1897f07a2) (w 0x19ae3488a0e855b 0x10e4304860112ed 0x25c2398c61b0b86 0x25f609e81510ac6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1425454),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,1053941280395296874),(13,1188999232510689289),(14,20771215915279992755492794126762762269),(16,133606502392010),(20,127242025229758921382625287),(24,13356040329),(27,15167774855),(37,309514329630138465305336471574),(44,963872586583744598),(45,12953460790),(55,29319845686888028321480733),(61,76472122120488911333630093),(64,14362591383),(65,130307833077937),(84,114363102011527),(91,139104932528309),(94,111225787599529900205940815),(95,1441249191900184608),(98,72544293924475519219761333),(102,86865042743313),(106,8154384215269987958920),(117,155186539079191546771280519075977541050402),(120,127242468005662085500534803),(122,8117414157133615882380),(123,133606434652190),(131,133055739748507),(133,1008911880251637793),(141,711616573571579927),(151,4612203982417885093917),(153,4464548965583463874585),(166,963137300016918435382201303046),(174,1094495670428213395),(178,7084391984856363483200),(180,1017931177355690118),(201,12987016787981637378080),(225,7084252339176946802713),(227,5829873742162616893457),(249,91819019944070),(250,94018043199622),(251,98416425255046),(252,124804368777350),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(265,23757471843),(269,1324087979945549830),(273,95668787273862),(278,1621361843598065703),(291,16712106153),(300,10994520702001000833034),(301,2150183021712667094620374800023562),(302,10994736881380184383498),(303,13577312602188029632529),(305,1139539913509134509),(306,1085497818096672980),(309,837765199746654346),(310,1053944579064430763),(311,1053937981860438154),(321,124523344187269095199424524),(328,544755278406032920444406988938),(341,11879637135),(342,22198942537645335241568055011594431241692907773974),(374,932325396946477086),(375,963137299869344482792256454666),(377,11585118260682304167978),(382,11289920813158069854226),(386,102266662445202),(387,9335156016810763665463),(396,517249969341432039186687935647780430217282),(397,128150416794022560659816468),(404,1121523863249158325),(405,1139544312226996437),(406,279803768576604378913216659487),(419,9150449786876590481433),(428,16644571321),(429,11806208971939372072977),(432,109411771653769707727052827),(440,1589832797848731696),(443,136905372827856),(490,98968060395688),(492,282280555275775397087943393298),(495,136905573769377),(504,936862535436583047),(505,10551785325185745502233),(511,16617114724944771795730637837180223498),(512,309519165813032273038830600224),(513,1468220762355195910),(516,5903674262249538740366),(518,116010960453811),(520,118211392749703),(535,16711737481),(538,128104380047494),(544,2332724719933924086383570313297926),(545,12175256455500821782538),(546,12175328513094859710474),(547,12175328519691929477130),(567,86744375574962615928217629),(573,297140974714950986839901093940),(579,1135039063398908045),(603,1094498417932353582),(622,4612122915974116933661),(624,309514329630174497402702397472),(627,12470512451469814947858),(638,1089992620221554834),(653,9298280541963685331113),(670,136354475982937),(672,9298212923638247186507),(687,579422437386256546727319519370),(706,1139539913039519931),(720,1135030266232520860),(721,12987016787981636993041),(725,1085495067505336465),(730,2535581007247682056356713288040480),(736,86871553228939),(738,9298276039463032750258),(740,16242262243),(754,118211594018951),(755,716158662817660982),(756,1621361843598065704),(778,8670987641972487217325),(789,2271899778577775247328590166507564),(790,2515288693821595332952751874785324),(791,13429788193594314162220),(797,123709286899872),(814,837756402579759239),(821,139104664576214),(824,940939013525403965817992208413),(826,837701420219359255),(837,309521584144376938896866738210),(838,124258706907271),(839,13724918087124272185396),(849,8966176093292985958600),(850,1135041812513841332),(851,37783396411922745173442592),(858,1837534626315943990),(866,7708187196958688130282974519984208),(867,1020099166546597742856454406176),(880,139104932995265),(881,136355885326525),(887,626471413208890032881357258924),(888,14351864145614343323654),(889,9298086833846011830353),(890,14499438098204019736582),(891,14647012050793696149510),(892,14315123789751604543522),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(896,3449143),(897,3023169),(898,15828423431101860151328),(899,3547451),(900,309519165923766794971811274812),(901,14499591230488700059682),(904,3252489),(905,3350793),(908,3318029),(909,3350797),(910,3481873),(911,3514641),(912,3547409),(913,14647165183078376472610),(915,3449113),(916,3547417),(919,3416349),(920,13356510187286334890070),(921,3547421),(922,3023135),(926,3514655),(927,3547423),(928,14794739135668052885538),(929,14499591248083033849922),(930,1765477032278016054),(931,3187043),(932,3187015),(933,990912328437547147),(934,3186983),(937,3350823),(939,3350827),(940,3219811),(941,1860013037537509390),(943,3481903),(945,34155991687194967395319822),(946,3186995),(948,36272091640008663909163026),(949,14647165200672710262850),(950,35560419024641750347523242319507882015),(951,1400651923061030938),(952,1292586425543950368),(953,3547447),(955,13356465095208189386826),(956,18136064235226508149735462),(959,1878131345130750012),(961,3350845),(962,711649014735487006),(968,3547457),(969,3318091),(970,111234162421339913628229664),(971,130306826453197),(972,14942313105852063088706),(973,1089951383434608695),(974,1080944184179867760),(975,15052993570294320398402),(976,702641815480746012),(979,454634856505781752285016908601761049657410),(981,1116972981198831736),(983,3023183),(985,3481935),(986,3514703),(988,37782916841612276182507549),(990,26296350451642499535708185),(992,2892119),(994,12802603372845937917984),(995,2842911),(997,14430126287),(999,15385147569556775731260),(1003,16712106225),(1004,9298244509318241714379),(1006,950357939344203914),(1007,2842959),(1010,36271648783038509220282407),(1014,3023211),(1015,3416427),(1016,1562807901146923050),(1019,111526358554691710335696904),(1021,13466573562360965169186),(1022,1292566082363998234),(1026,1139544862318485724),(1027,11585118278274758623261),(1031,309519165923789313519502458912),(1032,73752371049700833052246044),(1033,13356005721448725102634),(1034,8966135553199758000274),(1035,11806208973589243494429),(1036,9003105606939157643476),(1037,1085489020191482032),(1038,2974049),(1040,1121529911972421813),(1041,34156139261156903793066016),(1045,10551893412126692425745),(1049,139104933011657),(1065,80273610948632),(1082,1562766664964194318),(1083,1094495120404373705),(1099,133605831188693),(1100,136904298660000),(1115,1117024664151195814),(1116,96718234826095207838384153),(1118,80273610948662),(1120,837749804301860922),(1122,864771402066083904),(1124,927821796849270862),(1126,963869287847886934),(1128,981864992377716826),(1129,1008886590141939808),(1131,133605831123122),(1133,24181431311140196295327758),(1135,1094492920844198035),(1137,8634058129426297249996),(1139,1135006073687965820),(1141,139104933011691),(1142,1139544311153000629),(1147,123709823811791),(1148,132505379938511),(1149,1085485721589465289),(1150,114363102478351),(1153,14430101651),(1214,66498816195042559985442843),(1243,133605361377478),(1244,8264925050529462878257),(1245,13429788191944845393964),(1246,27808651491857247890653210),(1247,8855301942176215605295),(1248,12322934001327489499206),(1249,113813011112078),(1250,14430126151),(1251,11142049619144025038865),(1252,3383583),(1253,2629919),(1254,1445673074652561430),(1255,792729752825872427),(1256,1292568831210160160),(1257,1117024664016519257),(1258,10551947470165694996502),(1259,1292568830941724704),(1260,8264979067335235330075),(1261,133606435258566),(1262,3383599),(1263,12986944725439260139551),(1264,1589788262728417302),(1265,279803768724178316658479456278),(1266,3383611),(1267,2892091),(1268,8855148803293056737310),(1269,19647258430254539801444366),(1270,1080981022584717456),(1271,1058466873409683663),(1272,9150679567226556186822),(1273,118211460325511),(1274,139103053766856),(1275,116562259992721),(1276,954876934080757899),(1277,7121168378859754864656),(1278,309519165923712734181814820878),(1279,11806425149669892284448),(1280,8855419025868775497821),(1281,2482463),(1282,864744459064320017),(1283,10551947470165694996494),(1284,86441775180659589822799886),(1285,136904768495785),(1286,2031703),(1287,2031830),(1288,11142315338119512449038),(1289,8707921672960638042284),(1290,1094477525801844870),(1291,282280554095039643588122443794),(1292,11806479192865622130736),(1293,9298276039463032791218),(1294,309504657042881835117163397158),(1295,8966180598540001484974),(1296,1364608281359892494),(1297,10551974489564368805902),(1298,102266997989522),(1299,2629947),(1300,1139543212648366288),(1301,1139547611231568050),(1302,19647258394216945615552526),(1303,3121505),(1304,12952387614),(1305,963850593868234838),(1306,127558517186767),(1307,6973580914923319853086),(1308,3514721),(1309,2892097),(1310,1445708812874547232),(1311,297137347420929252496962289698),(1312,132506252288160),(1313,24181431311148993462222862),(1314,3121473),(1315,707150362641645626),(1316,3383643),(1317,2892123),(1318,2842939),(1319,3416379),(1320,2580767),(1321,3121499),(1322,1134987379708313724),(1323,2028448957264014187371642338213922),(1324,1013431426891784399),(1325,139103322103968),(1326,118211460325578),(1327,139103322218696),(1328,8265069165717538734161),(1329,19647110820272602746191886),(1330,123709286916303),(1331,1414228693312036890),(1332,2028448957264014187361744988487686),(1333,16644685902),(1334,12885614656),(1335,14362869824),(1336,14362591262),(1337,3547439),(1338,16912449623),(1339,1094495670428459155),(1340,711622069653323793),(1341,3416445),(1342,1117015865775882297),(1343,14315123807345938333762),(1344,16644292638),(1345,990912324880752787),(1346,139104933011640),(1347,16644571200),(1348,16644833376),(1349,1139547611231699122),(1350,133606502391978),(1351,19647258394225192422604814),(1352,3383631),(1353,2892111),(1354,3416411),(1355,139104933011688),(1356,2744607),(1357,24181431293125797785845777),(1358,1121524414682103894),(1359,1139543210634641553),(1360,132504440135849),(1361,16712106041),(1362,1878069771875614780),(1363,62871780463815627174445190),(1364,990912328639307915),(1365,1134992872366907451),(1366,8929061886975671803965),(1367,9298240006267967209642),(1368,19647110820264355939139598),(1369,76171514199766512648708300),(1370,14508844000472858901004302),(1371,132505111175335),(1372,3481969),(1373,1135030266030686301),(1374,1139539913106604205),(1375,1135039063399211180),(1376,1080987070167130256),(1377,3383659),(1378,114363101986951),(1379,94905289007684416478355482),(1380,70730204160228680669446282),(1381,8634062630277010899082),(1382,7084382987553988771984),(1383,37783211921949166198521888),(1384,3121515),(1385,8929215044004330725581),(1386,1855518784631537696),(1387,19647258443769736931311642),(1388,792346307286115673470891679792),(1389,16616688732438838669006218255830958086),(1390,2028404384168011861222355525255174),(1391,2170465435547780508135207559380998),(1392,7708108003858232444792497196466208),(1393,11142315338119445266446),(1394,963817603619823671),(1395,19647258394225192691040270),(1396,37783101309053563100954672),(1397,936862532081139847),(1398,1711502556964683836),(1399,8265127720761850642528),(1400,136343804387383),(1401,1418669620776599584),(1402,19647258443765338347929626),(1403,9150422825756194070571),(1404,133605092409491),(1405,3121467),(1406,129207784136843),(1407,1058466322848465038),(1408,129207784038539),(1409,1139543212648317098),(1410,3481963),(1411,139104060407989),(1412,13355929156954310008879),(1413,8634058125577939419334),(1414,139102985756733),(1415,132506990543049),(1416,1393950400318465135298120220238428231199621130),(1417,132506252443855),(1419,1139547609218121885),(1420,1080959577744744497),(1421,1080943079768596527),(1422,14020088508102268911676),(1423,1634875391460737084),(1424,7708172341677700124820318760296474),(1425,114363102470286),(1426,118211393167510),(1427,1094495120404332698),(1428,13577366650333239574576),(1429,118211393175694),(1430,114363102093451),(1431,123709890977992),(1432,7084252354570109820987),(1433,1121529914053189806),(1434,120410617782426),(1435,626471412470831097305934168220),(1436,128108205932745),(1437,116562259968199),(1438,8302025743299048464534),(1439,995413728840712327),(1440,1135044011537268948),(1441,123709018071191),(1442,105565532881069),(1443,105565532881073),(1444,123709823377559),(1445,16712007797),(1447,16710967353),(1448,1292583126337929242),(1449,1135043461982617789),(1450,1013428127953846422),(1451,132506252378321),(1452,15101173920),(1453,139104060407869),(1454,117661905379462),(1455,3023201),(1456,133605361377430),(1457,1116991675178483832),(1458,9335151511563212128460),(1459,1094498968963555482),(1460,1058466322915647686),(1461,1013430326775750810),(1462,34156139337730741036646417),(1463,783705503623798799),(1464,18112759891526742782501742838389424141),(1465,29319845722898681519357974),(1466,927771213206642703),(1467,27808651491856696322809878),(1468,309504657042854804172140847118),(1469,14027399334),(1470,134156727967954),(1471,1292566082363932698),(1472,9298244509318241714380),(1473,8634067138824709456076),(1474,11806479192865420607517),(1475,1080987619922919581),(1476,9298244509318241820880),(1477,132506990420137),(1478,13356005721448725102666),(1479,136905372598448),(1480,12765628834200420999194),(1481,12986944727638752886807),(1482,104576031414278396255133725),(1483,32342381650910976496230442),(1484,1292586425275514912),(1485,29319698112917294823981070),(1486,626471413208890032881827225804),(1487,10551803340134145040406),(1488,64987548258139110620332170),(1489,702640708921843736),(1490,62871522110316105037914252),(1491,133597307232307),(1492,12765709902292852490266),(1493,1058462474557808840),(1494,29319845736440270149648410),(1495,8670987639222433071242),(1496,1139539913509396685),(1497,936862535235395729),(1498,13577348635934797078569),(1499,2434178864865468816020628893401122),(1500,134156727762995),(1501,11584965138294637936671),(1502,29319698112943136233275424),(1503,29319698112917294823981078),(1504,13577312604388730871887),(1505,76171071410338254386724999),(1506,12987052816778052313120),(1507,123617277192009961460531234),(1508,13355924648408021327914),(1509,12765561280206010277917),(1510,1121528812326559913),(1511,103916332540050),(1512,309517654212968340240143417392),(1513,116009685147786),(1514,4612172457219889520669),(1515,27808651491856696255627278),(1516,8966176068551625236614),(1517,1053937981860438159),(1518,136905507086549),(1519,37782510927659966457446429),(1520,8707921672962785788108),(1521,14430126215),(1522,1121529914053107921),(1523,1121529913046376658),(1524,932356186828890247),(1525,104576695564619044209549341),(1526,37783211917454912755327005),(1527,1085491219147604103),(1528,1508768004824694864),(1529,1032515441575152628765896966170),(1530,16617053857906804222948496783695994914),(1531,15680295474736128606282),(1532,76171477315286114105671726),(1533,1044959372726878408),(1534,13577312604388260962352),(1535,1562802403186180128),(1536,9298280541963685699792),(1537,15906644173),(1538,130307229122760),(1539,1139547611231781084),(1540,61357597517900201402712124),(1541,57493877713855375860888194889378390047),(1542,65894353303314524758671559),(1543,1914091971287842864),(1544,124806650757288),(1545,16711958697),(1546,75262421235841874316984368),(1547,1058466873409683661),(1548,12765561280205473407007),(1549,9298276039463033012434),(1550,123708817023135),(1551,1121529913046393045),(1552,29319845686895725909377038),(1553,240188175867049786649616834577),(1554,3514715),(1555,986403780672577675),(1556,12507189738243388162054),(1557,1139544312227045589),(1558,129758144512075),(1559,123709286867144),(1560,117651435413527),(1561,11584821020907001823251),(1562,134156726722611),(1563,13288415271),(1564,7047012391),(1565,24181431311140196295327761),(1566,34155069322960886986653713),(1567,1094498419207758029),(1568,986403230916870298),(1569,4612208486017445355549),(1570,16644694215),(1571,6641602578041531351174),(1572,27808651527870649867649046),(1573,132505111232621),(1574,114856845130850747745271857),(1575,1292568831210225696),(1576,1139544860908806301),(1577,9298240006267967611082),(1578,9298253519816232632522),(1579,76171182131347190535807180),(1580,14430027799),(1581,91819019985034),(1582,76473450479738995181469900),(1583,136345952133174),(1584,8670960626971927077021),(1585,136904365957321),(1586,97318457368710),(1587,309519165923712737481087778833),(1588,1053944571010342955),(1589,1445724207648178236),(1590,136903493353653),(1591,981843547941068854),(1592,76473745650166570851860680),(1593,120960977551387),(1594,1022604971449958754996294475818),(1595,9335174027361318961352),(1596,1062960574143217718),(1597,9187564040476729917640),(1598,14429634643),(1599,16711065657),(1600,34155991687204313848217632),(1601,13577925098886459424816),(1602,12765709898993713274909),(1603,1139543212648267957),(1604,66498742345067554189582476),(1605,8929151952371149840465),(1606,14429085767),(1607,1022603456381929453790673100874),(1608,874050651667683820802778193994),(1609,1062978719844114637),(1610,29319808829428677921341469),(1611,12765628834750780817487),(1612,100957333602311148436799560),(1613,1932097572630626384),(1614,139103053611165),(1615,121510196502728),(1616,2744641),(1617,133606434250795),(1618,11806353092076122865689),(1619,14020088509751939129436),(1620,1089990971021230278),(1621,132506319511753),(1622,35737752051729),(1623,1558361475721682970),(1624,133055538454729),(1625,136904366022857),(1626,1094507216374522057),(1627,9298276039463636992210),(1628,132506990485680),(1629,1139544311555875029),(1630,127557778874534),(1631,1139544311555596466),(1632,76473450488742895968469198),(1633,1058466873409224843),(1634,1058466873409249419),(1635,616566981956874076480680189984),(1636,1085496717980950733),(1637,130306356682952),(1638,37782916796570231252451357),(1639,62871706699349633019265160),(1640,1468220762355195915),(1641,8892199941622528737425),(1642,9150566931049000927325),(1643,95668787273879),(1644,14430126281),(1645,37783211944482009621430304),(1646,1445708812874612768),(1647,123709823656093),(1648,851282595832750218),(1649,1139532216458207431),(1650,8966104026352293486731),(1651,1661881594719895584),(1652,15168250022),(1653,1135044011537080521),(1654,34156139369260888915304480),(1655,8966180598542350631118),(1656,14429634695),(1657,29319845686869884500394006),(1658,1139544311555645621),(1659,932356186828841099),(1660,777500098112323837167787278395),(1661,136904835760332),(1662,134704336044232),(1663,1089990971021205705),(1664,1099011914909573335),(1665,133605361377415),(1666,120960977158219),(1667,14429577351),(1668,1135044011537268937),(1669,995415927863967901),(1670,121510733349021),(1671,14429708423),(1672,127558516850856),(1673,1139544862318362829),(1674,1121529913650372809),(1675,14430052502),(1676,53329938096145),(1677,136904768766126),(1678,1085496717980852429),(1679,1121528814004502732),(1680,1116928445541433369),(1681,1135044011537268957),(1682,1135044011537342685),(1683,1135044011537342665),(1684,940931153109499728499986358304),(1685,309514329630138468605683433504),(1686,136905372745902),(1687,47525417885100442990887960881211252750),(1688,11806479192865622130720),(1689,1819520227202367528),(1690,133606435012778),(1691,11806479192865622065184),(1692,101716503879814),(1693,8560307181927806738606),(1694,9187523508080150626478),(1695,9187523508080150651054),(1696,195614173317910347790000766993),(1697,13288415331),(1698,106696890622551815101317200),(1699,1135041812513849533),(1700,1139540462862180509),(1701,1139539913106366621),(1702,8302030241391251529782),(1703,1139547611097555113),(1704,14020088505352482938909),(1705,616531922665428433212449357856),(1706,1012654900665982928595003260938),(1707,123615100291544634567647238),(1708,1139531665762648237),(1709,11806479192865420779552),(1710,114859759342597481028821024),(1711,990912328102273181),(1712,1121529913650512046),(1713,73450582456301171074187318),(1714,9335174031210750632136),(1715,139104597278893),(1716,16712106185),(1717,986399382491603098),(1718,1089990971021189321),(1719,123709756276893),(1720,12765561280206480253002),(1721,936862535503929483),(1722,1058470171206344843),(1723,114363102478537),(1724,139104932765880),(1725,8265136760399987286172),(1726,123616834470152191827386402),(1727,10551929453568162258958),(1728,117269494144196338226946082),(1729,37781330205425513064038426),(1730,122407096840658888262115334),(1731,123709890822301),(1732,123709018407069),(1733,11806208973589042167833),(1734,122105197422654854925770786),(1735,98967590600758),(1736,136903225057464),(1737,11744493598),(1739,702614871807893535),(1740,14361550871),(1741,10670751790),(1742,932356186829086859),(1743,1058460825156141226),(1744,1139544860908757171),(1745,4295409694),(1746,120960977551507),(1747,1139544860908757149),(1748,12952453150),(1749,127558516859049),(1750,1589821252104241226),(1751,29319845736440270149992480),(1752,5829819707764255350814),(1753,1013430876330262673),(1754,7674741838959682371724),(1755,8597119583838905966732),(1756,139102986313901),(1757,5829869268256850755614),(1758,1121529913046163637),(1759,14362534027),(1760,5866708692315268587574),(1761,94905289007702009469853725),(1762,10551947455322220896270),(1763,116562125750471),(1764,15200680128819680116784),(1765,309519165923766777377276010522),(1766,1139531116342476954),(1767,118210788909194),(1768,8265082710607321956496),(1769,67707778714526292569571424),(1770,1094498968695120058),(1771,1094498968359354514),(1772,14020088509751536091181),(1773,1094498968963571890),(1774,1094498968963571893),(1775,16616688737389691836617105506075492358),(1776,8966135553749580988562),(1777,8043748777478558138458),(1778,124258102919302),(1779,981838051121045537),(1780,11806208973588706598929),(1781,86869069873182),(1782,1017931726776025222),(1783,968361341193633816),(1784,124259244040358),(1785,5387070839943407804471),(1786,986402131404865678),(1787,118211728736455),(1788,14027399207),(1789,1017931727178678406),(1790,76473561110659443088392348),(1791,6862837375892594237487),(1792,14430101654),(1793,1445681871819456550),(1794,1630414672719790122),(1795,127557778923686),(1796,136905372745894),(1797,1013431426086076573),(1798,1139547611231772898),(1799,129207784546474),(1800,927828394320977935),(1801,68009973429028449807491099),(1802,279794095989311702883513843726),(1803,16711688361),(1804,12987070831177165439005),(1805,160949132097932079029763121166),(1806,1085496717980573866),(1807,14631485530),(1808,136905574211810),(1809,12322934001327489499150),(1810,7600923311624432263215),(1811,1121530461661241528),(1812,7600923336362504347663),(1813,1008905284121591904),(1814,837768498281513018),(1815,9187577554575019221164),(1816,810742502202261534),(1817,864790096045736000),(1818,1135037413930442924),(1819,9298244509318241452204),(1820,133606434980006),(1821,133606435258534),(1822,995415378779332754),(1823,11806425149670160719904),(1824,1080977166776803345),(1825,11140931683),(1826,1117012560865607769),(1827,1085495068646342832),(1828,1860030631871332366),(1829,1139543212648366256),(1830,50180385215554181418736295569766285346),(1831,12322906976431257542726),(1832,12322906976431257542670),(1833,9298172442926768193692),(1834,1139547611231781052),(1835,9335151511563211866284),(1836,8633787863964255625246),(1837,1135028616763613340),(1838,118211594141842),(1839,123709286916241),(1840,136904768766139),(1841,1139540462124204220),(1842,8265100726655300206736),(1843,1121530460520218792),(1844,12987016787981905813536),(1845,1094498969366208720),(1846,123709018349713),(1847,1135039612953829577),(1848,136905372827824),(1849,128108340109522),(1850,7490215850328657715346),(1851,1139547610761617589),(1852,711622071800832030),(1853,132506252443860),(1854,10604142622),(1855,16241639454),(1856,98967590600728),(1857,1139547610761887925),(1858,8043492043707663343646),(1859,12765628834750780792858),(1860,1085484072456257681),(1861,990912328639144093),(1862,136905574211819),(1863,124825538748690652589318155),(1864,13355929156955920621615),(1865,8043492053604476100638),(1866,711654509541335070),(1867,810742502403670154),(1868,10603913246),(1869,1058466322915647630),(1870,139104060145757),(1871,136904365695145),(1872,8117274542246028476477),(1873,1013423729169260689),(1874,1117024664621293736),(1875,127558516957352),(1876,7121294485151041167390),(1877,8892199937224012447774),(1878,132506788806686),(1879,8892344068353730928655),(1880,9187347845151808798750),(1881,129203220398110),(1882,8634058125027780444298),(1883,927840490828922958),(1884,139103322046624),(1885,1085473625149415478),(1886,1080977166776803382),(1887,264946977058585753522872246294),(1888,129758144315435),(1889,38884340828257813667862648739894386702),(1890,981870484633411611),(1891,86446239585456102966550542),(1892,1121528813534429352),(1893,12953460851),(1894,1139547611231748280),(1895,8265123242997524987979),(1896,1121528813534380079),(1897,711654509138894875),(1898,6862891406993494630427),(1899,1008885483583037465),(1900,225322920576877649162462814225),(1901,12987052816778924785689),(1902,240187872860692005465337618449),(1903,264948488215770193770485899281),(1904,1085495067438088337),(1905,1094502817254269082),(1906,1094495120404390089),(1907,15200626076827052007456),(1908,10551803352778528759833),(1909,968389380619190406),(1910,1008859097451470879),(1911,11806208974138932191257),(1912,10604437643),(1913,23878056036510077672480790),(1914,19647110815760756311769105),(1915,16242098231),(1916,8855301948225745174700),(1917,109412398870107956040917039),(1918,102266662445195),(1919,118211594313875),(1920,8744693534779314937998),(1921,86441553675605619815735313),(1922,7895918079570966880271),(1923,122408351372412926619615298),(1925,123315045737123898500644930),(1926,1058470171944239243),(1927,117658348077079),(1928,64684431138816591129526358),(1929,56825417187140972093513867),(1930,963817603619627039),(1931,1418650926796947470),(1932,129207851728951),(1934,106390084321065885076029457),(1935,1058466873409659027),(1936,212947450041573385342862573574),(1937,18136064199188363872485390),(1938,1044959370243588263),(1939,1058466322915647623),(1940,136905506693301),(1941,136905574195384),(1942,123708950970513),(1943,123709286514833),(1944,1121529913650045097),(1947,123705796829329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab648682ad1149 0xc1c34087310dcd 0x2724561819912fa 0x19ac37543078f0e) (w 0xc1c777837b0cd7 0x25fc48688611b32 0xc1e4928059114a 0x16bc26f8a2b0a79)) (q (w 0x272454a87d10aa6 0x25cc0a889d50e6e 0x159c2c6859712e2 0x24ec4928d99060e) (w 0xc1e02c897f114a 0xfca29ec56f1795 0x3bba398c13f1392 0x21841c087310f0e))) (q (q (w 0xc1c49d88a51106 0xbe44bd890d124a 0xc1e486892505e2 0x22946cc82ad1ded) (w 0x22943b6890d10c2 0x4fc3fe8ee8855b 0x229415688830e63 0x25fa156c90d10c2)) (q (w 0x24ec156837b0cd6 0x3bdc4928059060e 0x119c53442ad921a 0x17d4723466b8a0a) (w 0x484028866a8edb 0x154c2d785b1023a 0x6640cd83691832 0x27244f28a491472)))) (q (q (q (w 0x1460a887870f1e 0x16bc1bf850517e9 0xf4423385530676 0x1c043e88eef1b16) (w 0x27240288cf3152a 0x27545bb87370e72 0x25c420c897302a2 0x253c2c68c9d0b2e)) (q (w 0xd0c2b388cb12ea 0x220c1c0873080a3 0xab44308d9900a2 0x25fc4868925060e) (w 0x3c54452893b00b2 0x1baa028c93b114a 0xcbc1b240598d22 0xefc02842ad879a))) (q (q (w 0xc1e668844680a3 0x142335c3a91199 0xcd41b14051876e 0x2a743694701853a) (w 0x388430d8aec8e63 0x1441e047fd951a 0x29a6652886092fb 0x1b62576c61b1d21)) (q (w 0x279453d87011946 0xe0c3c3878913ba 0x346a56ccef715b2 0x1a2456c82c1153a) (w 0x25fc77b8f191c42 0x1c0256cc90d11e6 0x1de258ac9dd13ca 0x1e1c50c832f0662))))) (q (q (q (q (w 0xd5a3bcc383162a 0x146c71b8b4d8422 0xb043988979153a 0x25dc1298779056a) (w 0x24944b98a0f15b2 0x25fc02888f3121a 0x13542df47319276 0x25e441f81d915b3)) (q (w 0x34425fac2c1057e 0x84c7484ca38bc6 0x1bec37c87e10c4a 0xbcc17c82f70de2) (w 0x27945618e8f06c6 0x28743c38219042e 0x334612983831432 0x9c434a85f31199))) (q (q (w 0x171c1028e210bb6 0xbe417b897b0df6 0x13c10a8219042e 0x28741b182f306ce) (w 0x232c4ba894f13d6 0x1e1c4f28383121a 0x171c3fe42f79432 0x29ec17b824b1dee)) (q (w 0xe0c4868a190f12 0x25fc4868bf515ca 0x2fd45728cd085ef 0x1cc450782f712ee) (w 0x25d44a7893b12fa 0x144479890d1196 0x218217bc92512fe 0x1df417cc73d1446)))) (q (q (q (w 0x145444b81908e63 0x1746eb8df509f6 0x2ebc0088b0100ce 0x17602885c71a6a) (w 0x257a0c8c25312ed 0x16a421c8c0b091e 0xcdc30d819d0042 0x1ed41b186d90db6)) (q (w 0x293c54a8a7b0e7a 0x63a2d4c75d0ec2 0xe9c03e8d0d03ba 0x23344b88883107e) (w 0x4f40a8813f0586 0x176c7918a9d0be6 0xa8c10a833919d2 0x16a678c85a9053e))) (q (q (w 0x2ebc00884fb1bad 0xfec25d844b1d36 0x23c4af883f18c6 0x1a4c2d48087013a) (w 0x3c6471086890d2a 0x25fc02888f3124a 0x1d822d4c90d05ee 0x1cc41b142f985f2)) (q (w 0x1cc617c82a3066a 0x1ff64bc8a9d1dc1 0x110e3f087930885 0x2c7410984690ada) (w 0x2c1440f8efb0c0a 0x2b6c1b1877b13ca 0x1ff430e82b9057a 0x232c4ba894f056a)))))) (q (q (q (q (q (w 0x110c109479392be 0x3a4430284730ada 0x207c31282830dba 0xc242598a3e8507) (w 0x233430e8b290ca6 0xb9c17082db12f2 0x194a221c8cb12ea 0x1ff430e8efb1c86)) (q (w 0x1dec58282830886 0xa743808215042e 0x1ffc4af86690d6e 0x38146fa4283962a) (w 0x355c4b887e30426 0x1fbc1b3813d02a2 0x1e4c141875d149e 0x274047895f107e))) (q (q (w 0x1cc404380950132 0x232c4a785a912ee 0x24944bf805111e6 0xa0e486866905ee) (w 0xb0c1f081dd107d 0x8542ed8a9d0d92 0xbe414f82a3056a 0xbdc02888f3121a)) (q (w 0x318c5d545a99c42 0x16a404e895f00ba 0x23cc78c8e210d26 0x53202ec90d00a2) (w 0x3c5c1b4414d8292 0xcd410b86f9029a 0x67a2d4c2190672 0xa8a1afc35f066e)))) (q (q (q (w 0x25d44a785a905f2 0xe2448688f31196 0x1dbc19d42f9870e 0x366437c8adb029a) (w 0xf843fe833d057a 0x25d44a7829d056a 0x1ff2364c90d1196 0x2ae458284431df6)) (q (w 0x53410983690ef6 0x85c14d86f90e8e 0x232c4ba894f066a 0x2744af80990d6e) (w 0x1ff214dc08f107e 0x30ca221c97905ce 0x1f843f186fb1aae 0x1fbc2218efb0426))) (q (q (w 0xa6c364875d149e 0x23c4af883f03ba 0xbe404a8099013a 0xe1c441805d12ee) (w 0xa0c1bd838b0712 0x23cc48688cb129e 0xbdc492897f00a2 0x17c468d405d8cd2)) (q (w 0x38843498e0f07f6 0x94c4bb82839e32 0x2434492805d0496 0x1764b9805111e6) (w 0x3bda14dc14d0df1 0x22944868a0f00ba 0xbbe08e82ee80bb 0x1dec19c875f0545))))) (q (q (q (q (w 0xda217cc3671e46 0x1d84527873d06be 0xe1c2d482a30eba 0x3cb217cc2f90712) (w 0x23c4af883f03c6 0x25d44a782f9013a 0x2294709890d1196 0x25dc141890c85f3)) (q (w 0x283c17c824b04a6 0xbdc02e897f11e6 0x243477b892500a2 0xf2a02ec2f70772) (w 0xfea141cb150f0e 0x1f5c4bc42f78c7a 0x94c14182f98582 0xcbc5458f1912ee))) (q (q (w 0x3832141c69105e2 0xa721afc90d1e32 0xd8c3bd875f05f2 0xa0c1af897704a6) (w 0x29a217cc691121a 0x94c1b189e50f0e 0xa0c1af833112ee 0x23cc486892505f2)) (q (w 0x3bdc4b9805d00a2 0xa0e49d8a0f121a 0x16417ccd691939 0x220c1bd8ef70d22) (w 0x24ec1418a0f0702 0xa0e02e890d124a 0x19aa221c3b91149 0x2dec58745a9874a)))) (q (q (q (w 0x16a42f98e2e8cd7 0x35a41fd46c98752 0x395424185110e03 0x2a2c34186c90dd6) (w 0x186c72a47318d22 0x1a442e186c91d22 0xfe444b8c708d93 0x27d4375474787ee)) (q (w 0x3b341d285f10edf 0x41440c8a25060a 0x2c14364867f0e8e 0x1b8417883630ef6) (w 0x23ac4bb82530d22 0x144479892500ba 0x283c02e82830e62 0x1bea082c90d1dee))) (q (q (w 0x110c04ac099012a 0xa7415c82bd040a 0x232c4ba894f0546 0x10323a3c6e112f2) (w 0x191c545867f0422 0x25c634b86ea8f27 0x25dc24186c90f25 0x23ac3488e5500b2)) (q (w 0xdec02888f3124a 0xa0c02e86e1020a 0xee478746c9941e 0x194c21185e88f27) (w 0x25ee13d827f0caa 0x27ae77b82f10e61 0xc1418980dd0e8d 0x8443b987310676))))))) (q (q (q (q (q (q (w 0x395402c84830c8e 0x25dc12989eb0f26 0x1b243fa8a7306be 0x174370890d1dee) (w 0xa0c082837b141e 0xcee492805111e6 0xe540a281430df5 0xe5610287410f02)) (q (w 0xe1440881510885 0xcec10c8217072a 0x1c1c13889eb06d2 0x120c3fa82530c8e) (w 0x395402c86c912ee 0x1b8477b835f0d22 0x232c4ba894f141e 0x144479890d124a))) (q (q (w 0xa0c1e1805d0daa 0x1992082c10506f6 0x13542de42838c62 0x78c6d9433b83b2) (w 0x1642cb8882872b 0x2432221c37b0702 0x2c52323c93b15ca 0xf2c3c3835f0322)) (q (w 0x24942218647121a 0x4144be8bf500ba 0x144479893b141e 0x297a028c90d1dee) (w 0x16a402c81919ad2 0x174542869106aa 0x3bdc0288a0f020a 0x280c14f4051921a)))) (q (q (q (w 0x15b40a88bf280bb 0x3062082c15114ce 0x1f0c2a54443887e 0x2c44302454b8e86) (w 0x2b0c129861d1d1e 0xe0c16083cf0f0e 0x199c3208d1e8b53 0x133474446418cca)) (q (w 0xd8a320c6410c8f 0xc4431586c984a6 0x11b4285847b0406 0x279453d86dd0db6) (w 0x13843c387890842 0x15b41c183cf1a56 0xb9416f88cc8407 0x1cc62698b0e88f7))) (q (q (w 0x1d1e55c84a90cad 0x199a317c7fb0c5d 0x395a269c5ed09a6 0x8c0a647738d3e) (w 0x1e4e04e8a068f03 0x20fa3e1c7ef1d21 0x2c223fdc2c10ffa 0x134452f4811887e)) (q (w 0x16445ab85be91e7 0x25d6049829e924b 0x25f64da856d1315 0x27ae1cc839d1b1d) (w 0x3b8250ec3fd0bbd 0x11b436e4a698bde 0x11b619f8d8d0f32 0x2b6e0ce8a030545))))) (q (q (q (q (w 0x2eb42d7852913c1 0x14842928c4893c3 0x15b436d49e193c2 0x2c260478a2c95cb) (w 0x3882587c3911101 0x39c2588c67b0cfa 0x2c2258ac2930516 0x17ac48b4b09857e)) (q (w 0x20f4254884697eb 0x138c6424c0b9c82 0x2dce0a08b729867 0x2582668c5f30bbd) (w 0x16bc2d9856d0956 0x17dc17286669a3f 0x2dd444d4d69898e 0x2bc4690885696eb))) (q (q (w 0x2bc41a3885a9a43 0x287610a8a1c868f 0x46e28f8d990235 0x464578c09d0339) (w 0x362e0098e968233 0x38aa6c6cbab0c21 0xa826cac39f0736 0x194a6d9c35b0662)) (q (w 0x15bc5b94e058e06 0xafc0498ae696e7 0x212c1a288349c1b 0x303e607873a9c27) (w 0x185a5fec2c117f9 0x2d7c7344e4188b6 0xdc47344e4397fa 0x10fc5d443718952)))) (q (q (q (w 0x21342b688409d13 0x3a4e74988b49d1f 0x3a5e4468391135d 0x3a6e4468141130d) (w 0x28ee7348a3b13fd 0x278277dc73f1b89 0x1dd41a849e182a2 0x25840a388809e13)) (q (w 0x1d7c3c38db29e2f 0x1c5a6d9c73b1392 0x1ab444847118e22 0x17ac369471790f2) (w 0x3c460af8f109e33 0x3c6e1e689ff1d2d 0x223a799cbc71e15 0xc841ea4f358af6))) (q (q (w 0x2c00681729e73 0x3cf61bd82969e77 0x62a79fc1511209 0x2bdc4d34f4180fe) (w 0x111602b844495ef 0x3d0e19883331de5 0x1d6e3c383390eb5 0x49a7a2c5ef0ccd)) (q (w 0x1e1c1564f478e4a 0xab639b89c9149e 0x234a534c2e514d1 0x263a7a4c15f02b6) (w 0x1cac0a94f4b9d9e 0x22ba0a9c0ed0dee 0x1bde2f18ead017a 0x154a395c6b11d65)))))) (q (q (q (q (q (w 0x38c2220c5550882 0x25a27a6c39d0732 0x25b27a7c9670c3a 0x25fa7a8c90b068a) (w 0x543d04a7594ea 0x1e727a9c013001e 0x3d56009800f002a 0x260c467895114ad)) (q (w 0x26a42b6898494af 0x3d6670783fa9eaf 0xdda7adc8290db5 0x18dc6c64f5d9ba2) (w 0x1a543664f5f87f6 0x3d8e0d8887c9ec3 0xdda5ddc2531775 0x15bc5ca4f658c7a))) (q (q (w 0x94c3f88c189ecf 0x3da652986d68fe3 0x362a7b5c15f1189 0x3dbe1218f6d850a) (w 0x3c00980150f35 0x3bec3e6479b9b1e 0x3dc67b381b11df7 0x50461e4f73813a)) (q (w 0x5440a4f75887e 0x3c0c41e4f7787aa 0xb746084f039146 0xea41d28c109ef3) (w 0x15bc3b88dc49ef7 0x262c356890e9efb 0x3e062f98f7a9eff 0x3e0e0d881bb105d)))) (q (q (q (w 0xea61d483a516c5 0x22ba7c2c223116d 0xf5440a4db19b62 0x22446e1898a9f0f) (w 0x3e2649989a7136a 0x2244459813f158d 0x268a7c5c933136a 0x26d27c6c92f04a6)) (q (w 0x22d27c7c91d0d5a 0x2faa7c8c8ad0dee 0x71c4184efb9df6 0x27444e41c79f06) (w 0x27f44574f839246 0x24ba7c9c89d116a 0x6c45cf4dff9bfe 0x1dfe3bf86649f2b))) (q (q (w 0x24ca7cbc72b1135 0x3e6e4828f998d5a 0x25127cec1ad110d 0x216a7cfc869039e) (w 0x39e27d0c1bd036e 0x1ab44d64e79837a 0x30447c34fa3922e 0x3c4684f87802a)) (q (w 0x213a7d2c0150026 0x3a5674a81b70362 0x3e9e42f854912d9 0x3ea64c581511265) (w 0x12ac42585491059 0x3eae2d785b11f4e 0x34be39f87211a5d 0x3eb643785491369))))) (q (q (q (q (w 0x16cc2d7856d0de5 0x3eac2b68fac9f5f 0x2746e24fad9f5e 0x274a7d7c89312de) (w 0x16bc2d88fa70952 0x6ec53c49d38b4e 0x20c40db882c94f3 0x3d3c4b74a7994f2)) (q (w 0x25bc7a786dc9f4f 0x63c28c810e9f63 0xb6c1f04fb38312 0xf545454fb583ba) (w 0x26347228d1e9f6f 0x347e7d58fad1d1e 0xf62722c3a71f69 0x16bc07785430a8e))) (q (q (w 0x2a543e88bbb0aa6 0x1cdc4e48467149e 0x6dc4ea8b770096 0x26327d5c1510ada) (w 0x16727d6c93502a2 0x54441b4fb588fa 0x6740cc808f1082 0x3eee6e588809f73)) (q (w 0x21227c5cf8b134d 0x25827dec96b0956 0x26a2781c9231e06 0x33da7dfc93504a6) (w 0x12ac7244cf788b2 0x144c6544e498fa2 0x18627e0c40f0f96 0x3c6234fc384d2)))) (q (q (q (w 0x102c62c4c478026 0x3f1e2f78e369f8b 0x217a7e4c20d05c6 0x5044934fcb8952) (w 0x27544424fcd90f6 0x7d430c4fcf973e 0x2886510829e9fa3 0x3f4e434853f12f1)) (q (w 0x3f5641784b51119 0x11a7ebcb1d130d 0x10ce06880d70866 0x3f66425809312d9) (w 0x121a124c2490869 0xa644df4295852a 0xd7e1af8a0e886b 0x28fa243c58f1739))) (q (q (w 0x173c31545cd8b9a 0x1a2e0f8868a8c57 0x18b23b6c3f70ed9 0x6e4584462d8b9e) (w 0x28fe0dc8ef4937f 0x18ba584c1ad1ee9 0x6c400e462f8b9e 0x25ee0ff897a803b)) (q (w 0x121a5cec1b31a5d 0x174434544878d2e 0x2f461c18bd08d17 0x2dca320c2df0c81) (w 0x7245ef4b738362 0x34be0d88f7c97bf 0x39927bac4ab091d 0xa246c54e6587ee)))))))) (q (q (q (q (q (q (q (w 0x3f6e1fe84369efb 0x263a4e9ca4b13a5 0xb0c4224fdd8c3a 0x224a7efc2531f1a) (w 0x15c443d4fe1828e 0x15f45ab4fe3924e 0x3f9e2c885ba9fcb 0x37127f4c1b3105d)) (q (w 0x2634449808f035a 0x21427f5c8b5109a 0x6ac4494ba39746 0x6ac4464fed916a) (w 0xe8c7154fef915e 0x2e8c0d58fe88747 0x3fc625689fc9fd3 0x3b1a6e5c1471b95))) (q (q (w 0x3e744544ff38e7e 0x21a20e3c1c71086 0x6ac4434f9d9fde 0x31661fe8c589fdf) (w 0x29241b28c351795 0xb0c7f84c3593ca 0x3fd6279855c9fe3 0x20c445184ad1f25)) (q (w 0x3e4e70888ad1b62 0xe2c7fbc13f06c9 0x229c2b88dca9ff3 0x372e44e88ad10e2) (w 0x3fee43581ab111d 0x22ba5aacb551cbd 0x3e4c4574dcb9b96 0x336666c83fa9f27)))) (q (q (q (w 0x3ff629a8b591bed 0x306a7ffceaf0b7d 0xc10d5001912e 0x7bc3858a170e9e) (w 0x172c2e78e908007 0x9ec18682270006 0x28445dd83670546 0x1fbc3af81ef84a6)) (q (w 0x54439b873b149e 0xc361788bba84f7 0x2e8c43881bf1061 0x15bc4c54ba39fd2) (w 0x39a45258e869fd3 0x229a801c1470ade 0x3a1a802ced31d8a 0x9ec3c95007828e))) (q (q (w 0x10fc521427b813a 0x402e0db886ca013 0x227a806c1f5155d 0x20e2807cfa11cf2) (w 0x73c42c41cd839a 0xef48075011923e 0x21f40ad8f6aa027 0x5960b2889f0362)) (q (w 0x27fa701ce03079d 0x339c32b4f6b8f22 0x1f6c3608f6a99cf 0x1b0616085b319ce) (w 0x195c673c70313fd 0x3dae16086bf0d86 0x227a0e6c1cd10b5 0x3ec4294f639ec6))))) (q (q (q (q (w 0x3c361338f0ca02b 0x21c280bc4eb0d05 0x3d8e7b181c9037a 0x406649c81bd1145) (w 0x5940ad81bd0f09 0x1f7c72741659ec6 0x1f7e0358d728f0b 0x35ce2b683830d4d)) (q (w 0x12626d0c3211b41 0xefc004501b91f2 0x407e19183b0a03b 0x408608081030d0d) (w 0x408e0e881cf1059 0x40964568e871145 0x5967b1815f02c9 0x1672813c1c90f41))) (q (q (w 0xe0c0825029912e 0x359c59b4105949e 0x359e34b9016966f 0x157280bc0650939) (w 0x33ac26d502b88a2 0x11440b78562a05b 0x373c0fc8df0a05f 0x2e0a818c40f1206)) (q (w 0x3fe4491502ba056 0x1572819c8a31102 0x1f2a81acb8308b6 0x3ec2af503789d6) (w 0x14cc096855f8022 0x105401c85e0a073 0x94c303503b99e2 0x46e08d8f0ea07b)))) (q (q (q (w 0x2adc154802f0445 0x17b433385df086e 0x15662ac8c52805f 0x1b2c192824506ad) (w 0x327c6294f0f8da6 0x3fc281fc8971836 0x7144164ff18126 0xfe42778b82a083)) (q (w 0x7040e5882ea087 0x2be60948af8a08b 0x4032820d041109d 0xb34574500d8412) (w 0x40360fc900ca08f 0x212661c16b1985 0x21606980d9051a 0x26da146c3911639))) (q (q (w 0x1a2456750499bee 0x412e36986cb067a 0x245443c8ac71209 0x20d412f8916a09b) (w 0xa3449a504f9216 0x414643d892d125e 0x25dc4bc828d12fd 0x8dc28d50539106)) (q (w 0x415676485eb0bb6 0x1b4a82bcb490a65 0x304c2f586a106ae 0xf7c02c50598fae) (w 0x361c2dd505b8d22 0x417e1df8dfaa0bb 0x411a830c463093d 0x1c0c1e550478722)))))) (q (q (q (q (q (w 0x20d46338904a0c7 0x419e09e8364a0cb 0x2412834c5c71bad 0x41ae48e89170802) (w 0x4102836c47f0c21 0x1ab448a5041a08a 0x3efc0499008a0df 0x26a4426896f131a)) (q (w 0x1e163c28e86a013 0x26321a3c347120d 0x41c64d4896f1d0e 0x11727f0cfe11319) (w 0x41bc7c4445d88ee 0x1e1c4ee89e51422 0xf267cd8aab0792 0x2612579caf306cd))) (q (q (w 0x7144274f899fae 0x348415f83c9208a 0x41c42a98f88838b 0x1d021e4ca7b152a) (w 0x9cc2e887bb045e 0x141c2738d371aba 0x259a139c3cd0db6 0x94c4e489850f26)) (q (w 0x1eee1e78d830f0e 0x252c3dcc61d0f71 0x21f449e89431272 0x3a1c4454fd7928a) (w 0xd9c1c58881110a 0x3f3c39b8a4f152a 0x1ee445750459d8a 0x229c45188ad10e2)))) (q (q (q (w 0x9ce0778272a0df 0x21ba839c12d0a69 0x2aac5705075822e 0x27243c3873714f6) (w 0x217c3dc886295c3 0x41bc0d58f9d10ce 0x41de0a885528f73 0x350283cc0911099)) (q (w 0x20dc16681170686 0x7840ef891f10b2 0x1f1c83b4d418352 0x17b46c3507b93aa) (w 0x17b62c88b571712 0x1e3c51c8d1f1511 0x1dfc3c44d1f9a6e 0x348468f83cd056a))) (q (q (w 0x34aa3bfca870706 0x263c4a188450956 0x41f67328fb49a3f 0x3f6483fc6ad1069) (w 0x1f345398a110126 0x269a840c43f0aa2 0x20f2841c9150d5a 0x228c4b389611dbe)) (q (w 0x3b5c4544edf92c6 0x263a53cca7910ca 0x258a76bcebf0096 0x6f44a15019a032) (w 0x6f449e5085931e 0x1e160a88784a10f 0x258c49c81d11079 0x422e0e88844a113))))) (q (q (q (q (w 0xccc846c0e7142d 0xd9411782c70616 0x1c1c69b83cd13aa 0x3ec441487910e7e) (w 0x258449c81510706 0x423e451896512d2 0xe0c60c8a531639 0x26044c78ecf1152)) (q (w 0x229a848c93f1322 0x6dc4315087a10e 0x6dc4375093914e 0x29247435095916a) (w 0x2416c8838a12f 0x21f444f8dc31056 0x370e76982b51a6e 0x20ac00482d91081))) (q (q (w 0x3b141c18ae10f76 0xad4453898d127a 0x2b866c38fd68f77 0x426621f8ed31379) (w 0x21f442d81ab113d 0x42760da884ea137 0x26f284fc7b920de 0x10fc850c1470716)) (q (w 0x42960e7885ea147 0x219a6f3cde71279 0x42a64a190a7839e 0x16d2855c1cf10dd) (w 0x138627089450952 0x266c2838625176d 0x2b9436e822f11b2 0xe0c6ae8d31163a)))) (q (q (q (w 0x2c7430e83608a0f 0x15442708507128a 0x1f6c3c88e87087e 0x29ec3e88ac31492) (w 0x3e22270c5af0fa6 0x209a283c93d0706 0x261c28384a91936 0x25bc80c908e8b6b)) (q (w 0x261c22188ae95cb 0x10fc1b08e868887 0x2faa1b0cac31492 0x24b443d905114a6) (w 0x2d5c6004c9b926a 0x423e5358f8997ba 0x29066c381d51481 0x171c24188970b49))) (q (q (w 0x290484790ad99de 0x94c8508716a11f 0xefc0049083087e 0x135442050af8ace) (w 0x42bc7bf50b18b7e 0x26f2857d08f1f12 0x3f847df843f1556 0x42bc4d4898d1296)) (q (w 0xefc004908f0ace 0x423e1dc8a4106ba 0x29068478a412159 0x2b3c3c386891869) (w 0x3d42847c38b1a62 0x6bc847833d1e32 0x3c8c0d48ffea15f 0x137c2998111208a))))))) (q (q (q (q (q (q (w 0x94c3be8c251796 0x24e41db8009158e 0x3c5c4b3838b215e 0x25bc4b088a31102) (w 0x199426a8e129e47 0x370c415908f0c36 0x1cfc38381af17aa 0x1f3454087170f22)) (q (w 0x3ffe769843f1d0e 0x24540d78345211d 0x3ffc456888b134e 0x94c84c43459da6) (w 0x3c8c7c483449fff 0x19921a2ca410ace 0x16940d48c031b86 0x2a1c5ee8b571ca6))) (q (q (w 0x1f343c8873f0e0e 0x3b4c1a289431d0e 0xd162b38a411e46 0x2745638a511d8d) (w 0x300c3324dc39d8a 0x2f745ab85a50f76 0x24f444281af1efe 0x29047918345114e)) (q (w 0xce400143458ace 0x28440cf82a3044e 0x22244388bbb013a 0xe24539873f0e0e) (w 0x3ffc3e690a1070e 0x3b4c21f8e8704a6 0x3c8c7c486692106 0xd141db80090ace)))) (q (q (q (w 0x6b485840039482 0x26144428dc30352 0xedc0048003114e 0x159c5208f23068a) (w 0x2e242eb82b28007 0x213429a84d505b2 0x92c00480870222 0x3ffc5038ebf1056)) (q (w 0x22d455581af2132 0x3a1c3e6873f1126 0x39b20d6c5671352 0xedc0048feb09aa) (w 0x1f3439f81ad1296 0x26a44c68fe11d0e 0x29042b38f230006 0x45c4e64003a15a))) (q (q (w 0x89e48581ad9dde 0x2fca1a2ccb51b0d 0xd142f647bb94ce 0xafc10140038006) (w 0x74c42f883d0266 0xd161c1894d12ca 0x2cfc780809f0411 0x82633284830c92)) (q (w 0x35cc28b87d712d9 0x20f4104847d0b3a 0x242c3bc82b5057e 0xd144b3825315f2) (w 0x258c4b083bf0012 0x19a432680030b42 0x35cc10143458ace 0xfd41fb859c8407))))) (q (q (q (q (w 0x42940018345139b 0xd1649c800312c6 0x41f42b38c010efd 0x3832520c5a103a6) (w 0x299e4c2884104a6 0x20d2520c0031481 0x347c1298e0d0ef2 0x2c7c4084bf38706)) (q (w 0xafc33288450c36 0x299c1c18bf3056a 0x299e1c1856720fa 0x1b243038ba70aa1) (w 0x29244f2843f04a6 0x25541014b1f9586 0x1b6c2e88b1f131e 0x34dc3c3878914f6))) (q (q (w 0x3c4a101c3830cd2 0x7e40d18305063e 0x145c44b85330d06 0x167459f85110a32) (w 0x27342d0820908fa 0x94c3bc420995f2 0x80c4c2890f063f 0x159c5338209056a)) (q (w 0x241a280030c9a 0x80e520835d077e 0x1b3c70981d114f9 0xf2c36d833d0d12) (w 0x263a0e8c787103e 0x31340e84519a116 0x41f428c8b1f103e 0x34820e8c3830ace)))) (q (q (q (w 0x1b6c19e86890d9e 0x14663c3881f0796 0x146458f90a7131d 0x159c0e88209056a) (w 0xefc00483450006 0x80c0d4838306ba 0x7446f3898083a3 0x16c20e8c0030406)) (q (w 0x80e25580931c92 0x38cc28cc6950fad 0x74c10482e505be 0x290641c8a870b42) (w 0xefc00485670406 0x250c21f893f06ba 0x28145204a67927a 0xd740e8893f14ce))) (q (q (w 0x210a0e8c3450006 0xd1681188650396 0x33ba502caf920d1 0x2814288859d0906) (w 0x744001835d140b 0xafc80441d18772 0x1bce1ae86f3109a 0xb7c47385191f1d)) (q (w 0x1bcc0e9820905ca 0x252c00189970b42 0x7441ae83bf0012 0xee4001835d140a) (w 0x41f42b3877e83a3 0x30040e880030216 0x3062104c00320fa 0x3ab452481051e96)))))) (q (q (q (q (q (w 0x1bce69b87870f12 0x34c23bfc7c71d0d 0x258c7a881050f12 0x207c84b89a691cf) (w 0x186c36e8a890d4e 0x239c15a866502a2 0x2e2460086f31502 0x1df2379c3830ace)) (q (w 0xbc40a883650e0a 0x145c5ee86831502 0x128423e859d0a22 0x7441c185670de6) (w 0x331c4c546f38006 0xe0c37989810d4e 0xc62379c0030ace 0x199430d86d70d76))) (q (q (w 0x128425184a705b2 0x1e4c2d885af0012 0x292439f87d1103e 0x250c0a88e870f9a) (w 0x24e449b893f113e 0x159c3798941127a 0x82400181d10cd2 0x1c1680788a88de7)) (q (w 0x1a0c23e85110b39 0xbc4344861b0cca 0xd9436d86dd05b2 0x94c383881f0012) (w 0x3a1c4de87cd1492 0x159c8428151087e 0x1bcc80c82090e0a 0x8261c1800303a2)))) (q (q (q (w 0xc0e8900f127d 0x2602104c6f30412 0xc3798209210e 0x120c814420983a2) (w 0x1eea379ccef0b8e 0x1c163c3878913ca 0x34c23ddc33d1a61 0x822473c365144e)) (q (w 0x206a104c0030de6 0x170c800481b88fa 0x30045ee8fb49283 0x7440018a81140b) (w 0x3a1c3e3879283a3 0x5441db90830012 0x223e3c56714d6 0x85c37f4a27876e))) (q (q (w 0xe243f182a303de 0x29cc3838b05070e 0x26f40f885cb0426 0x94c3f887cd0f92) (w 0x2421f8e87013a 0x217c0a883b72106 0x159c3e38a89036e 0x3b7c00441ef8cd2)) (q (w 0x7c615a82e705ae 0xc0e88a0503dd 0x74600186f30412 0x1bcc0f7ca051efd) (w 0x3e3a0e8c00303a2 0x74400186f3140a 0x24e41c18fb08007 0x16442ca8df683a3))))) (q (q (q (q (w 0x137c38b82098a62 0x10fc30e870917aa 0x2a1c7d183832106 0x172e0018a6b0ace) (w 0x6e43e3c1b51059 0x172e2e58f7e9483 0x393a533cf9f1321 0x207c2988a9107fa)) (q (w 0x12a43848b1d09be 0x2a247d1908314fb 0x29ac1c18567174f 0x1afc05e4bf3950e) (w 0x26142da88251572 0x25844c385071316 0x159c2e58bf31302 0x204451345b58006))) (q (q (w 0x137c2a887c9160a 0x1c5c2c8859519b2 0x1874535843f17aa 0xc2b390831f46) (w 0x23842e645b58b6a 0x2ca421282310d8a 0x1ffc40f85ad0ca2 0x12a430e83610fa2)) (q (w 0x3e8c84183870712 0x20422e5cba71512 0x172c5354ba7960a 0x3dfc00185670b6a) (w 0x172e26f8c088b6b 0x16d25f9c4d10b7d 0x186c2e54c03a15a 0x159c6778cd918aa)))) (q (q (q (w 0x16d460185910b2a 0xe0c54345cb8006 0x8bc84645cb8b96 0x300e6988d3713aa) (w 0x172e2da85cb0de5 0xedc7fe820d19ad 0x171c325903f19d2 0x7842ca859119de)) (q (w 0x313627b83049813 0x16d40018c092159 0x16d62da86f30b96 0x3dfa2e5cee910c5) (w 0x165438045b58b6a 0x6a42df47018b22 0x25a47dd89669813 0x22347c690a2996b))) (q (q (w 0x226266bc35d1346 0xf2c69b833d0352 0x1c1465a8cd70582 0x2c7c40f48998706) (w 0x222c4468d1f963a 0xe0c44c81471e2e 0x159c72d90ad15c2 0x102c33b8d3c9133)) (q (w 0x1c046c38cd90be2 0x2444c85910b2a 0x22662da8003077e 0xccc18782771805) (w 0x5f40bf903306ce 0x1ccc3838fcf170a 0x220441481af0e7e 0x41bc1ae896503a2))))))))) (q (q (q (q (q (q (q (q (w 0x34c20e8c3831da6 0x9de367833d213e 0x2b3c74383331229 0x6a439f8a491f9e) (w 0x1b6c7298829103e 0x74413b86890a2e 0x3b4c57083830e0a 0x159c72d90ad20de)) (q (w 0x22642da80030cd2 0x102c33b85d883a3 0x361c66c82778be2 0x1644187c5950e02) (w 0x7462da81d10e67 0x1b6c4c787471049 0x305434485e30c3a 0xf2c19e86cf0da6))) (q (q (w 0xcf460a47478582 0x25a449c82c117a2 0x3e7c69848999e9e 0x1b6c34486cf067a) (w 0x268c58f8787103e 0x2b861df80091322 0x263c36d84a91905 0x1e3458f8a7b1572)) (q (w 0xb043a387870f12 0x1d1e1df800915c2 0x1d1c4a28d1f1285 0x1d1e1df80091132) (w 0xaf444cc4250b99 0x1ffc59485ad0ca2 0x18741b084a90fa2 0x24e44a28943127e)))) (q (q (q (w 0xe0c1c383891186 0x1adc1df80090e8e 0xd9c13983648e8f 0x1f6c3e987070792) (w 0x9ce7348a2f1cd2 0x16c41e4c4a707b1 0x1e3c5248a390aa2 0x8bc5db4ae18f0e)) (q (w 0x2b846988d371aba 0x189421f84e10a16 0x188e36e86db0c46 0xf2628284a30791) (w 0x292451c85510b62 0x1384311881f104e 0x8c444c44e1887e 0x1ffc59485ad017a))) (q (q (w 0x18741b084a90fa2 0x24e44a28943127e 0xe0c1c383891186 0x1c1c07383648463) (w 0x1f3439b89d509c2 0x110c0a88105037a 0x19a446c899b115e 0x41628f8a7d128a)) (q (w 0x5440de870504e5 0x23544d18943115a 0xff46a142738cd2 0x2ae47278601017a) (w 0x207c4128a911586 0x10fc58e861d0952 0x2b94082827286c3 0x1bcc11887472122))))) (q (q (q (q (w 0x19a42b3851f03a2 0x4162da86b70006 0x3a1a0e8c0fd1449 0x3a1a118c61d1ed2) (w 0x34ea139cb1d14a6 0x17c42058d910cee 0x110e1dc8104870f 0x394c76185111771)) (q (w 0x41bc36783db0f72 0x3fca270c3b70012 0x1b6c72988290352 0x222c27086890a2e) (w 0x2465a8fff013a 0x41bc7698567076e 0x18745d387c889c3 0xe2c66b888b1d0e))) (q (q (w 0x42b476984e1196a 0x2422180030ace 0x138608285b5076e 0x1c0466c83870b7d) (w 0x16442ca81e11b0e 0x4141db84e1070f 0x174c33f44e18b6a 0x12a44c746238d96)) (q (w 0x3d3c7438ed71346 0x44431186890dae 0x41dc26f85330a62 0x281c39b8a9514f6) (w 0x7747c98e1102a2 0xd741db80090352 0x242c08b8faa8e0b 0x2594451896710be)))) (q (q (q (w 0x1fb437b474792c6 0x22a4456861d1022 0xc3434046f7915e 0x1fc43e685c30e0e) (w 0xc360a8843f1d0e 0x12a40db81171dad 0x268c4c78867122a 0x1b2c3a386f7061a)) (q (w 0xb6c5d246f78cd2 0x1ee61ae8f931c62 0x1f3438383371775 0x8c47438bd7122e) (w 0x8c604e8151087e 0x1fb60db811713c5 0x268c4c7891510ce 0x12143a387b90462))) (q (q (w 0x145c34a859d08fa 0x2438286f70d12 0x19a42b3851f076e 0x8c64e685a11c2e) (w 0x8c237bce59115d 0x41400184e10de6 0x3132082c4430b6a 0x1b3c33f868106a6)) (q (w 0x110e04e80088463 0x7842df44e1876e 0xe1e1db83868e0b 0xefc45385cb121d) (w 0x6a469b82c10012 0x1d1e31185308b97 0x172a3dcc5110a2e 0x141c41487910e7e)))))) (q (q (q (q (q (w 0x159c44290ad1ca6 0x1ee4187893d130e 0xc3e08285b50006 0x209c51c8de71cd1) (w 0xc3c4c086f30a0e 0xc4c389610ace 0x370c6e5430f820a 0x244c28c1d0352)) (q (w 0x221485683fb1ca6 0xe1c3dc83b71cb6 0x4144b0800306ba 0x424a2e5c5b5061e) (w 0x18746a28e690772 0xc3c2b386f3130a 0x172c4c084a90b6a 0xc082898712c2))) (q (q (w 0xf340d48e52820b 0x24747c7832f0f72 0x1f343c8870706ca 0x42b47f08aab20e2) (w 0x1c02187c1050ace 0x361c66c8f8f04ee 0x41418785910b2a 0x6f45ff8c1884ef)) (q (w 0x1f448558e68861f 0x1bcc4d4843f191e 0x25bc2b38277132e 0x4144d7894b131a) (w 0x78c7f542778006 0x225c1fd8e53183a 0x1cfc58286070b86 0x3efc21f87cd0f92)))) (q (q (q (w 0x42b47f089a920e2 0x26344b785671cb6 0x16561ae83b70012 0x4142ca83871f1d) (w 0xee484a438784ee 0x10fc64787d11cd2 0xe1c4cb86f31352 0xc4d7898d0ace)) (q (w 0xe13b810512de 0x2642082c1af2139 0x325c45642779fba 0x165630e8810870f) (w 0x261a2dac7ed144d 0x2e322e5c9610952 0x1e4c4544701887e 0x94c57947f19302))) (q (q (w 0x259c1c081c1069e 0x25b478b888110be 0x102c52f434f9272 0x20962df81a10a6a) (w 0xa44cc3811c19 0xc2c78b57104a 0x230e1a7901c904b 0x10d47bf90812105)) (q (w 0xefc26f800911ab 0x294e0ec88c319b2 0x137c46188d52039 0x16fc72f842b0a62) (w 0x164c2b3882514a6 0xc2cb8a5f0b1e 0x228c1c08226904b 0x24e478b888110be))))) (q (q (q (q (w 0x230e205802e844f 0x23564b0907b1145 0x3dfc8418ebf1501 0x137c29a811111aa) (w 0x2e8a529ccd90816 0x209452981a917e6 0x297c2c785930ace 0x420a412c0030b2e)) (q (w 0x29247bf8717200e 0xf2c1c0871694a7 0x1c5a53eca871a42 0x2b865448a870392) (w 0x1e1c40d82b514f9 0x3b6a53ec56714a6 0x224442788870942 0xf3415a83810cce))) (q (q (w 0x2a1c5708d2107a2 0x144444b85310ba6 0x1e1c3e88a7d0b3e 0x241a7856714a6) (w 0x32ac1fd434f877e 0x420c1298b970b86 0x336426f8a6b1efe 0x166c1df80090ace)) (q (w 0xc412834f0b32 0x51c1c089bc869f 0x10fc6488e6894fb 0x2b867d190831512) (w 0x1ab44364ae58ace 0x1f442d68c5f15e7 0x12a421f81cf191e 0x3e8c54390831512)))) (q (q (q (w 0x3dfc535856715ca 0x89a1a7c34f104a 0xe0456a4227a032 0x1c5c5438a531a42) (w 0x2a247b18567044e 0x3272113c34f104a 0x3f434345ad9186 0xc3a529c5331bae)) (q (w 0x420c2d6843f0942 0x2a242b38a81150e 0x20941a7822714d6 0x3afa2d6cf7f0006) (w 0x263c4548c9d1f8a 0x3272572c56712c6 0x23562b388d51f8a 0x274c1c3d077070d))) (q (q (w 0x336426f8ae511aa 0x159c001859b0b32 0x274e77688a891ab 0x2354572d00f127e) (w 0x16b4113834f104a 0xb6426942279efe 0xefc6f683fa869f 0x171c68784831976)) (q (w 0x44483d45ad99de 0x336420584df0a6a 0x16b4001482581ee 0x20941fd45ad844e) (w 0x33bc2e384831976 0x89c2d680030ace 0x23563188cb8904b 0x171c2418cbb0b3d))))))) (q (q (q (q (q (q (w 0x20947bf4b1f99de 0x2e9e1fa8d7a904b 0x2ede45184a9115d 0x276a1a5c34b0df1) (w 0x16fc52f84310856 0x6a41138003163e 0x165c5444227904a 0x403a113c003044e)) (q (w 0x89e41282270b5a 0xd5a0c8c6910321 0x1d1c2888dfd0646 0x6443488a85048e) (w 0x32722d6c003044e 0x1a4436585ad0be2 0x24fa113c003044e 0x3b9a0e6c345039a))) (q (q (w 0xc3454045ad9492 0x159c7bf908314d6 0x89c1dc83b70012 0x20961dc8226861b) (w 0x3e9400b8f711c55 0xb747558e111ea6 0x2e2c40d82e703e2 0x1b7c34b83fb14be)) (q (w 0xedc004830d0d32 0x5e41282270006 0x2e9c0f8cb571185 0xc1868697002e) (w 0x1c5c0d88a80802f 0x3dfc5448a6b15c2 0x5c001856714be 0x193c24748c3904a)))) (q (q (q (w 0x94c408809d053e 0x3e8c21f83b70012 0x2c148418a6b1502 0x1f343e48a730f66) (w 0x137c7bf8ed30aa6 0x209446183f519b2 0x1a5c1138567002e 0x388a00bc003061a)) (q (w 0x3e8c21f83b70886 0x1ecc54490831502 0x29ac7bf83870f92 0x137c33b83b91956) (w 0x1a5c113856719b2 0x5c64e859b0b2e 0x379200bc30d0006 0x102c67485350072))) (q (q (w 0x2fca1c3c5c7061b 0xe1c52f444383c6 0xc1138017076e 0x193e0018017163e) (w 0x1664412c38707f5 0x89c1db864f0b36 0x2a0200bc0170006 0x420c38b8a6b1ee6)) (q (w 0x1444298459b9512 0x120c2f885d307f6 0x91c1188f7b1caa 0x89c00b86910d96) (w 0xf2a001c00306ba 0x34841e84017856a 0x8c60a38c34844f 0x5043c390972105))))) (q (q (q (q (w 0x29ac38b8a81079e 0x206c15a8a870797 0x6a47cd8567077a 0xc2d085a51ca6) (w 0x269c5ca88b28c9f 0x1ab4524896d1122 0x34841e88d4d0f0e 0xad454388c38ace)) (q (w 0x3e6c32783bd1036 0x394c0d485a50006 0x24c0e2464f8b42 0x24491891f106e) (w 0x135409683bf077a 0x14c407e85d31702 0x225c59f86830a66 0x193c1fc85110a2e))) (q (q (w 0x7162d08e5b0006 0x2b0c60d85c30e01 0x4144384881f09be 0x21ec48f892f0722) (w 0x193e491892d126a 0xf2e1e582c11f45 0xf2c74b82c11185 0xf2e2b383bd150e)) (q (w 0x26a445a846f1f5d 0x1692237c96f1126 0x193c1dd84b70796 0x71472d85670006) (w 0x70443843cb8b42 0x4141de881b90a2 0x41440d48c3950e 0x230c1e54105a136)))) (q (q (q (w 0x159c00181c50c9e 0x193e587896e8797 0x24bc3808ad10519 0x24b449a887b123e) (w 0xef472e481b9246 0x1a0c2e180fd1036 0x144428b88970a66 0xc2b381c50796)) (q (w 0x3e6a0e2cf7f215a 0x206e1da83cb8006 0x5041f941c5838a 0x2c3e62c84929187) (w 0x32144514b9595e2 0x32144564ba79102 0x15445d3843f1116 0x7147c485a0974f))) (q (q (w 0x247c64d889c9773 0x2f461dd83bf1246 0x20dc5ebc4ad208d 0x24d443d891f125e) (w 0x7641de8923125a 0x193c0a081ac97e7 0x220442f88a31216 0xd0c48b464f9272)) (q (w 0x38fc5c28c0390d2 0x1a243a34c158722 0x29ec5d386db09be 0x30543c387891492) (w 0xd0c70a4ba78722 0x2234427809d022e 0x2e9e5d3887110f2 0x250c44f8e291df5)))))) (q (q (q (q (q (w 0x11bc3278ba710fa 0x159c5e884b717e6 0x6a45dc8e5b0006 0x38fa237c5a1038a) (w 0xe4414684b7148a 0x24f44c289870776 0x11bc4c68927110a 0x168472d80030ace)) (q (w 0x20da146c1a91772 0x21ec497889d1612 0x11be1da8923125a 0x1c840cd81770181) (w 0x1954574880b0e7e 0x210430e84ad0586 0x22144c28987114e 0x38442378961131a))) (q (q (w 0x78c0d483b7096e 0x1694729828d183a 0xc2b38bb90f72 0x42b42d081c51cb6) (w 0x71621f820282ef 0x3972146c4ab1845 0x8347e3446f9dfe 0x13c0468152896f)) (q (w 0x292424785511d0e 0x12ac2d887d11522 0x2814499404f887e 0x5dc2f689050d5a) (w 0x13c418408d8006 0x13e45688a1112a 0x20e20a9c3bb0119 0x71649c8943038a)))) (q (q (q (w 0x100a2d0c77f0335 0x360408a84a70e92 0x89c578848f0926 0x1f443c8873f1522) (w 0x215c2a485af0fb6 0x169648988bb013a 0x147c35386ad071a 0x159c0049083087e)) (q (w 0x123c1e485ae8c9f 0x2a543d987d10aa2 0xf2639b873b1392 0xf261e48a2310d9) (w 0x52c327899f1236 0x274841843f0b42 0x19a428f8a6b1502 0x17b41de80091512))) (q (q (w 0x159c0bb8153011a 0x17b45028f8f150e 0x17b40f7408d82ee 0x24a2046c177011a) (w 0xef44e94153a022 0x404c2f68153127e 0x23400185ed02a6 0x2812046c81b02ee)) (q (w 0x2360bb808d0bda 0x1c0436b8bb50d15 0x292455c8b05103e 0x1c242a8838f0f92) (w 0x2f20f7c61d087e 0x28e43ff881f0d8a 0x12a430e87f31586 0x17b44a087008bdb))))) (q (q (q (q (w 0x7bc26f82091252 0x24d448f892f1266 0x7be2b38923125a 0x17b63e48b050e01) (w 0x420c21f85511f46 0x170c2b38a6b1f1e 0x361a104c20909be 0x82610483bb061a)) (q (w 0x3d22186c15b03f1 0x403c570416582ca 0x159c1de8a6b1512 0x5dc04681ef0412) (w 0x12a44d141ef8006 0x39a41e38b288413 0x1fcc5618a390ffe 0x425c3ff43c78952))) (q (q (w 0x35f412c8b2900aa 0x181410987e30eae 0xe3c1c683c7171a 0x10fc1b0861d0952) (w 0x24d448f892f1252 0x22fc491892d1256 0x2b4458e46058532 0x265c4c789910e02)) (q (w 0x259c7a786028c9f 0x874668468b92de 0x1a1c5f18a148d8b 0x105411085e08e13) (w 0x159c1dd86048eff 0x1ccc04680030cd2 0x2ba2302c17703de 0x1c0416084a9078e)))) (q (q (q (w 0x247c49789290012 0xf1e491892d126a 0x440ad826f06f1 0x1b4c33c8b451cba) (w 0x14c42e983bd0e8e 0x18142e183c71042 0xc04681770e66 0x22e2380c1ef0ace)) (q (w 0x242c42f81cf19ba 0x1d1e4b1893912d2 0x822186c15f0619 0x8262498491087e) (w 0x1b2c2e98ef10a69 0xc623dcc1f9077a 0x22e42a3878914f6 0x242c42f87472032))) (q (q (w 0x25bc49c8f4f12d2 0x1d1e4b18965129a 0x1cfc0cd804f1151 0x34c3e6810b1c22) (w 0x159c09e81810aa6 0x2d34367410b82ea 0x42c1bc826f048e 0x33c4683802d0e8e)) (q (w 0x2c35b85671a1e 0x9dc4cb402d8012 0x121401687b88217 0x19dc2ce846508fa) (w 0x137c27b85110cfa 0x170c1e386690e02 0x5dc0f787330c0a 0xb62b38003011a)))))))) (q (q (q (q (q (q (w 0x1e4471f83bd2031 0x25a44788fb11052 0x2ac40e241819272 0x36c21a8e11009e) (w 0x1674299847d0222 0x19dc19e8ef9048a 0x403c12386d30a2e 0x159c2e1864f0006)) (q (w 0x17cc0ba83bd0012 0x170c00183c70302 0x6140c3837b0ace 0xb41ce83991822) (w 0x5dc39985c3078e 0x7bc2b38003011a 0x87c2ef402d8c0a 0x4044721404f882a))) (q (q (w 0x24bc49480090c3a 0x248c4968935123e 0x19a41de874682eb 0x1ccc2b388f10d6e) (w 0x194c3d784928303 0x346c6f285e307fa 0x42c21f82c1013a 0x263c49f89911152)) (q (w 0xb041b841858012 0x56c0b2879d118a 0x7d41bc416582be 0x61e3848a1509ee) (w 0x251448b833107a1 0x2f44a241c586e2 0x3e440de90851296 0x29cc3ff82a1038a)))) (q (q (q (w 0x8243db8a910f22 0xa5c03682b5010e 0x5940c3801304c2 0x379460985e307fa) (w 0x120c1de81851a36 0x5d40c08dbd090a 0x2423285670e66 0x1fb44294165a076)) (q (w 0x4c7aa80151b1e 0xef46098e2b1e9a 0x561ce8dbd0012 0x3c6e785f30bb9) (w 0xe7400a800b082a 0x36f4232818102ca 0x562b3873302ea 0x21a40b2c11715e1))) (q (q (w 0x16720bac917115e 0x18140168897002a 0x5dc00181ef0e66 0x390a00ac08d08ba) (w 0x26041dd88f51bce 0x261c30e8f7f0e66 0x2634493893d130a 0xc2b3801512c2)) (q (w 0x206c00ac08d02ee 0x6060dd828c805b 0x248c44e87ed10b1 0xedc00489050772) (w 0x159c1da892f1252 0xc00a802d0e66 0xf2a00ac08d02ee 0xe1c6c3402d8776))))) (q (q (q (q (w 0xb60bb802d002a 0xb400ac6f30029 0xb43998176805b 0xd0c51d4015802a) (w 0x91c733402d839e 0x23628885171042 0x3e620bbc1b710b1 0xc00a89050322)) (q (w 0x39a43eb892e830b 0x22747b38a490fa2 0x3e0c7b84187877e 0x220e2c923113a) (w 0xcf44978a3b030e 0x21ec0e48a850fae 0x247c49489270ace 0x3e6c34882f90d22))) (q (q (w 0x24b40c28923002a 0xee40e241878006 0x249c49683b70012 0x1a4417c800310f6) (w 0x24a400a81870796 0xf2a001c003030a 0xe00a800311d6 0x542c781f114bd)) (q (w 0x6bc7a18ab0830b 0xb041de88b3013a 0x1ab44488949135a 0x297c20585350222) (w 0xeec004818514d6 0x2bc20c2c0150006 0x1cfc1de889b035e 0x137c08885510f9a)))) (q (q (q (w 0x297c2058cd90a6a 0x21e448a8907087e 0xeec0048185121e 0x163c2c980030ace) (w 0x16fa0c2ca6b002a 0x716268818783b2 0x7be04882cd1561 0x166c35683bb1201)) (q (w 0x3dfc0c28003077a 0xa361dd88e883e3 0xef444d8f71013a 0x2454487891110f2) (w 0x61400181f11216 0x164c1dd8824830b 0x542e38b1f1976 0xf220c2c1850006))) (q (q (w 0x10fc04e85a10296 0x267c4c589a71166 0x147c1de8a890d5a 0xeec0048a6b0cd2) (w 0x540c285970ace 0xc242d241f18006 0xb9444d863f1b1e 0x147c1de873109a6)) (q (w 0x80c41a891b193a 0x165c48883bb0012 0x3dac19642038ace 0xef448b889b0952) (w 0x244448a843f0406 0x7c4487890b1236 0xc2cb83bb0012 0xe1a0f8c015030a)))))) (q (q (q (q (q (w 0xc64e81f10776 0x22ca0f8c015030a 0x226a101c995037a 0x80c3568911037a) (w 0x165c00181f1077a 0x6165438015030a 0x6120f8c73f0fe9 0x22b20c2c003076a)) (q (w 0xeec00142979d0a 0xdc6348824685f3 0x3d5475b802d1d01 0xe6c7198d951b1e) (w 0x11f41bb8371073e 0x2346fe859f0dca 0x64434880030ace 0xbe40048015030a))) (q (q (w 0xbe66088fb6811b 0xe00183b50119 0x61400188331939 0x1ac44d84003802a) (w 0x1aa448d40158d5a 0x2122046c0151232 0x32c46c3418589aa 0xe6669285b8870f)) (q (w 0x31b21cec5f71415 0x46c44d43c786a6 0x1a547bb411b9b32 0x2cbc58943c99032) (w 0x19645f043cb8eda 0x29345e544858992 0x6644ea8ed48b1f 0x167e782883e8b37)))) (q (q (q (w 0x6722d2c0910339 0x13a44c445dd811e 0x12ec67983fb0282 0x4b405484a10982) (w 0x45c3e589030a6a 0x3bdc207886b1cfe 0x18142da896a8c0b 0x264c73f888f10d6)) (q (w 0x6a40f181d703ba 0x3fec55d8cf283af 0x16ec0c681511326 0xf6c1e989311e76) (w 0x145436786e7076a 0xfec3e58fc1167e 0x128423a85c90c12 0xe473f849d0bc2))) (q (q (w 0x1044088812b0066 0x3bdc20789891ada 0x373c6f845b5802a 0x181620784550b92) (w 0xad416082b30011 0x178c2f589ab1902 0xd0c25085c90c1e 0x12742f085df036a)) (q (w 0xe44a38e7f10d6 0x10442da812b0066 0x103c00a800b0c0a 0x15b44d945b59dee) (w 0x13146388b771326 0xb341dd88491262 0xeec49846059356 0x18145518c808c1f))))) (q (q (q (q (w 0x379429a81110872 0x26242e48a350bc6 0x26ac6b687cb193e 0x128400a8fc10fae) (w 0x16d481884591616 0x3bdc2078ca907f2 0x6bc0c5888e8c0b 0x17c03486050352)) (q (w 0x35b464f85b52062 0x1f2c2078ca90a2a 0xefc45846059dee 0x17242078de50c0a) (w 0x3bdc2da903108b2 0x16d477b903108ae 0x17241db8de48c0b 0x18144a3903108b2))) (q (q (w 0x16d677b840f0b6a 0x2c00880b120e5 0x3bdc2da8b2b081e 0x193e68390308c0b) (w 0x3bdc2da8b2b0c0a 0x27fc3ad8ab08b6b 0xb047a186058582 0x1cfc578467d813a)) (q (w 0x1d8c32b83391016 0x212464582c30dcb 0x1bce2da896b013a 0x128425485bf1325) (w 0x1b9604e86e48e03 0xa7c0cf824d0535 0x202c1848a730e7e 0x1e6c19c82170432)))) (w 0xad416d87630cae 0x27446e8959133a 0xcfc5b512d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1094496220117393614),(4,1425454),(7,98967590600839),(9,98967590600843),(10,16644980791),(11,1441249191900184632),(13,1188999232510689289),(14,2535548817783202240660741470543901),(16,133606502392010),(20,127242025229758921382625287),(22,279803768724178326555627741209),(23,132505111437510),(24,13356040329),(27,15167774855),(37,309514329630138465305336471574),(39,127557778612359),(40,14362820694),(44,1139547611231649980),(45,12953460790),(46,1292559484488859662),(55,29319845686888028321480733),(61,76472122120488911333630093),(64,14362591383),(65,130307833077937),(66,515044717463179285298995609736),(70,2031858),(74,122406174417886809864421391),(84,114363102011527),(91,139104932528309),(94,111225787599529900205940815),(95,1441249191900184608),(98,72544293924475519219761333),(102,86865042743313),(106,8154384215269987958920),(117,155186539079191546771280519075977541050402),(120,127242468005662085500534803),(122,8117414157133615882380),(123,133606434652190),(130,105563720744993),(131,133055739748507),(133,9298240005718076661856),(140,86441406191725022686732313),(141,14362591255),(151,4612203982417885093917),(153,4464548965583463874585),(166,117570471193471488694116358),(169,1008911882129981473),(174,1094495670428213395),(178,86441110935733452277014553),(180,1017931177355690118),(186,86447051251231685653946400),(187,837722860897443871),(192,3579082724901046706193),(194,8929309622894704082960),(195,123709018071185),(200,1139547611231690973),(201,12987016787981637378080),(207,22107364527489397352131483671488258625182770782239),(214,19647258425742143007178777),(225,7084252339176946802713),(226,123708548309137),(227,1008893188419747873),(230,123158188392481),(232,102266997989527),(235,599221315625425135269046878263),(247,279798327561762279809043578897),(248,2973983),(249,91819019944070),(250,94018043199622),(251,98416425255046),(252,124804368777350),(257,9150593953745940783137),(258,14905419600110310195234),(259,92918531571846),(260,827016490425324027076103684110),(261,99515601338502),(265,23757471843),(269,1324087979945549830),(273,95668787273862),(275,1441288224562872352),(278,1621361843598065703),(280,1022612225890252600466699935773),(291,16712106153),(292,15637487750),(300,10994520702001000833034),(301,2150183021712667094620374800023562),(302,10994736881380184383498),(303,13577312602188029632529),(305,1139539913509134509),(306,1085497818096672980),(309,837765199746654346),(310,1053944579064430763),(311,1053937981860438154),(313,309519165923766794971609792538),(315,8855491120847081283680),(317,2312459641490674747247342876098591),(321,1139543212648169648),(326,12549799982),(328,544755278406032920444406988938),(330,138554573168781),(331,8634058098081557733406),(341,11879637135),(342,86742825904327642453377050),(374,932325396946477086),(375,117570471175457090184601610),(377,11585118260682304167978),(379,1139543212782420168),(380,9335174031206992150696),(382,11289920813158069854226),(386,102266662445202),(387,6694002338150520328914122431856711),(390,1022419930287661190),(391,240188176272882659873069162527),(396,517249969341432039186687935647780430217282),(397,128150416794022560659816468),(399,37782879758955350617096239),(404,1121523863249158325),(405,1139544312226996437),(406,279803768576604378913216659487),(413,1085491220019667089),(418,123154966519841),(419,136352327270457),(421,960678044181140015910979174434),(423,132504641462417),(428,16644571321),(429,11806208971939372072977),(431,1139544312159846486),(432,309519165923789313520307920956),(440,139104933011625),(443,136905372827856),(451,8929237563102247706781),(458,1013430876330533009),(460,9298280542513911308496),(462,136905372475561),(465,67706967192906584519057504),(468,9335169500120178032760),(483,136903493427381),(484,616567590146571189319584022696),(485,9187564039927309656240),(490,98968060395688),(492,282280555275775397087943393298),(495,136905573769377),(504,936862535436583047),(505,10551785325185745502233),(511,16617114724944771795730637837180223498),(512,309519165813032273038830600224),(513,1468220762355195910),(516,5903674262249538740366),(518,116010960453811),(520,118211392749703),(535,16711737481),(537,53198934889708114599313542),(538,1080969473349263407),(544,57491443542417847953778846112267059206),(545,123708548587665),(546,12175328513094859710491),(547,12175328519691929477130),(558,1053963823470985419),(566,2329486767356351424437063343924869841002446768916767563810),(567,118211594313886),(573,8892294512816187121750),(578,596758131924656327539518218446),(579,76473524289237686672859340),(603,1135039612953428137),(617,132504641470609),(622,4612122915974116933661),(624,106108173934607),(627,12470512451469814947858),(638,1089992620221554834),(643,7707909931336695836263705259753531),(652,136905507086517),(653,9298280541963685331113),(670,12765583798204147130397),(672,9298212923638247186507),(677,2434136767347830231678982132613144),(684,76171182131347190670123219),(687,579422437386256546727319494803),(706,1139539913039519931),(711,11621863147636018077725),(714,896306371543924372040243961903),(717,86445058993852977741291542),(719,7895918111459421577231),(720,264946977058585738679398121486),(721,12987016787981636993041),(722,10551893412126692392977),(724,20771479611373918284407259527203119136),(725,1085495067505336465),(726,12802549347244810297376),(730,133054799429687),(736,86871553228939),(738,9298276039463032750258),(740,16242262243),(741,8855419053355559501905),(742,36271648728982117673140258),(750,10551749296938616537105),(754,118211594018951),(755,716158662817660982),(756,1621361843598065704),(758,104878927046553096636031055),(770,279794095989347739926937198606),(775,133052651946042),(778,8670987641972487217325),(785,1121530463943016647),(789,277331515939597768003812868140),(790,307042076882487431396084695084),(791,307042983687456028022492430370),(797,123709286899872),(800,1121528812594897041),(803,132505379938449),(807,118211392692362),(814,837756402579759239),(821,132506990485670),(824,940939013525403965817992208413),(826,837701420219359255),(830,34155069282441135797829663),(837,896344759624742151614636867626),(838,124258706907271),(839,13724918087124272185396),(849,8966176093292985958600),(850,1135041812513841332),(851,37783396411922745173442592),(858,1837534626315943990),(864,299615645240530850851462701088),(866,136902486646953),(867,1020099166546597742856454406176),(868,11585037196439035723823),(880,139104932995265),(881,136355885326525),(882,2292169800922241342583818955259935),(887,626471413208890032881357258924),(888,14351864145614343323654),(889,4908699685273573723696596567457823),(890,14499438098204019736582),(891,8855491084563197567006),(892,14315123789751604543522),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(896,8928944770295549009999),(897,3023169),(898,123709018349725),(899,3547451),(901,14499591230488700059682),(904,2203913),(905,3350793),(907,16644276252),(908,3318029),(909,3350797),(910,3481873),(911,3514641),(912,3547409),(913,14647165183078376472610),(915,3449113),(916,3547417),(917,129203219914782),(919,3416349),(922,3023135),(926,3514655),(927,3547423),(928,14794739135668052885538),(929,14499591248083033849922),(930,1765477032278016054),(932,3187015),(933,990912328437547147),(934,3186983),(937,3350823),(939,3350827),(940,3219811),(943,3481903),(945,34155991687194967395319822),(946,3186995),(948,36272091640008663909163026),(949,14647165200672710262850),(951,1139544860841803964),(952,1292586425543950368),(953,76473745650166568704188588),(955,13356465095208189386826),(956,37781330205429361757511722),(959,124259243778183),(960,963137300016940955029874106391),(961,3350845),(962,264946977058590268120166260767),(968,3547457),(969,86441553765684210439553055),(970,111234162421339913628229664),(971,130306826453197),(972,14942313105852063088706),(973,133052987965608),(974,1080944184179867760),(975,15052993570294320398402),(976,702641815480746012),(979,454634856505781752285016908601761049657410),(981,1116972981198831736),(983,3023183),(985,3481935),(986,3514703),(989,11806749441829015871520),(990,26296350451642499535708185),(992,2892119),(993,15385071005063971299375),(994,12802603372845937917984),(995,648554082684100624),(997,14430126287),(999,15385147569556775731260),(1003,16712106225),(1004,9298244509318241714379),(1006,950357939344203914),(1007,114363102224523),(1010,36271648783038509220282407),(1014,279803768724178321057532600345),(1015,3416427),(1016,5801323809674264364125649811922976),(1019,111526358554691710335696904),(1021,5050849892214484884636833319084048),(1022,75263528409816103434190934),(1026,1139544862318485724),(1027,11585118278274758623261),(1031,309519165923789313519502458912),(1032,109411771653779054783848495),(1033,13356005721448725102634),(1034,8966135553199758000274),(1035,11806208973589243494429),(1036,9003105606939157643476),(1038,2974049),(1040,1121529911972421813),(1041,34156139261156903793066016),(1045,10551893412126692425745),(1065,80273610948632),(1082,1562766664964194318),(1083,1094495120404373705),(1099,133605831188693),(1100,195614173428586314130256011281),(1115,1117024664151195814),(1116,96718234826095207838384153),(1118,80273610948662),(1120,837749804301860922),(1121,10551947467966604615705),(1122,864771402066083904),(1124,927821796849270862),(1126,963869287847886934),(1128,981864992377716826),(1129,1008886590141939808),(1130,1139543212648112304),(1131,133605831123122),(1133,24181431311140196295327758),(1135,1094492920844198035),(1137,8634058129426297249996),(1139,309504657079788838461712367642),(1141,139104933011691),(1142,1139544311153000629),(1145,1139534415615631505),(1147,123709823811791),(1148,132505379938511),(1149,1085485721589465289),(1150,114363102478351),(1153,14430101651),(1170,1085491220086784157),(1208,1139544311153205436),(1210,11142189231282564972561),(1213,13578425000094364835885),(1214,9298276025712023183453),(1243,133605361377478),(1244,8264925050529462878257),(1245,13429788191944845393964),(1246,27808651491857247890653210),(1247,2398346971400487747601),(1248,12322934001327489499206),(1249,113813011112078),(1250,14430126151),(1251,11142049619144025038865),(1252,3383583),(1253,2629919),(1254,1135030266232520905),(1255,792729752825872427),(1256,1292568831210160160),(1258,10551947470165694996502),(1259,1292568830941724704),(1260,8264979067335235330075),(1261,133606435258566),(1262,3383599),(1263,12986944725439260139551),(1264,29319845736439718850330655),(1265,279803768724178316658479456278),(1266,3383611),(1267,2892091),(1268,8855148803293056737310),(1269,851283145185796150),(1270,1080981022584717456),(1271,1058466873409683663),(1272,9150679567226556186822),(1273,118211460325511),(1274,139103053766856),(1275,116562259992721),(1276,954876934080757899),(1277,7121168378859754864656),(1278,309519165923712734181814820878),(1279,11806425149669892284448),(1280,8855419025868775497821),(1281,2482463),(1283,10551947470165694996494),(1284,86441775180659589822799886),(1286,2031703),(1287,2031830),(1288,11142315338119512449038),(1289,8707921672960638042284),(1290,1094477525801844870),(1291,282280554095039643588122443794),(1292,11806479192865622130736),(1293,9298276039463032791218),(1294,15569838119),(1295,8966180598540001484974),(1296,14508844018487257410519054),(1297,10551974489564368805902),(1298,102266997989522),(1299,1581102),(1300,1139543212648366288),(1301,1139547611231568050),(1302,19647258394216945615552526),(1303,3121505),(1304,12952387614),(1305,963850593868234838),(1306,127558517186767),(1307,6973580914923319853086),(1308,3514721),(1310,1445708812874547232),(1311,2398328957001978265617),(1312,79169199546399),(1313,24181431311148993462222862),(1314,3121473),(1315,707150362641645626),(1316,3383643),(1317,2892123),(1319,3416379),(1320,2580767),(1321,1094498968695095482),(1322,1134987379708313724),(1323,539769061058762446553242501160),(1324,1013431426891784399),(1325,139103322103968),(1326,118211460325578),(1327,139103322218696),(1328,8265069165717538734161),(1329,19647110820272602746191886),(1330,123709286916303),(1331,1080987068757049377),(1332,132505044066449),(1333,16644685902),(1334,12885614656),(1335,14362869824),(1336,14362591262),(1337,3547439),(1338,16913186940),(1339,1094495670428459155),(1340,123155906691105),(1341,3416445),(1342,27808651491859996669722653),(1343,14315123807345938333762),(1344,16644292638),(1345,990912324880752787),(1346,139104933011640),(1347,16644571200),(1348,16644833376),(1349,1139547611231699122),(1350,133606502391978),(1351,19647258394225192422604814),(1352,3383631),(1353,2892111),(1354,3416411),(1355,139104933011688),(1356,2744607),(1357,24181431293125797785845777),(1358,1121524414682103894),(1359,1139543210634641553),(1360,132504440135849),(1362,1878069771875614780),(1363,62871780463815627174445190),(1364,990912328639307915),(1365,1134992872366907451),(1366,8929061886975671803965),(1367,9298240006267967209642),(1368,19647110820264355939139598),(1369,76171514199766512648708300),(1370,14508844000472858901004302),(1371,132505111175335),(1372,3481969),(1373,1135030266030686301),(1374,1139539913106604205),(1375,1135039063399211180),(1376,1080987070167130256),(1377,3383659),(1378,114363101986951),(1379,94905289007684416478355482),(1380,70730204160228680669446282),(1381,8634062630277010899082),(1382,7084382987553988771984),(1383,37783211921949166198521888),(1385,8929215044004330725581),(1386,1855518784631537696),(1387,19647258443769736931311642),(1388,132506251952273),(1389,14206428078128464511811598),(1390,2028404384168011861222355525255174),(1391,2170465435547780508135207559380998),(1393,11142315338119445266446),(1394,123158188507169),(1395,19647258394225192691040270),(1396,37783101309053563100954672),(1397,936862532081139847),(1398,13356510121307851415599),(1399,8265127720761850642528),(1400,10551893420373096783894),(1401,16643448856),(1402,19647258443765338347929626),(1403,9150639005139001606187),(1404,133605092483219),(1405,3121467),(1406,129207784136843),(1407,1058466322848465038),(1408,129207784038539),(1409,1139543212648317098),(1410,3481963),(1411,139104060407989),(1414,139102985756733),(1415,12323393358593540677646),(1416,136905506840755),(1417,132506252443855),(1418,136905372442797),(1419,1139547609218121885),(1420,1080959577744744497),(1421,1080943079768596527),(1422,14020088508102268911676),(1424,7708172341677700124820318760296474),(1425,114363102470286),(1426,118211393167510),(1427,1094495120404332698),(1428,13577366650333239574576),(1429,118211393175694),(1430,114363102093451),(1431,123709890977992),(1432,7084252354570109820987),(1433,1121529914053189806),(1434,120410617782426),(1435,76473561092630749182853276),(1436,128108205932745),(1437,116562259968199),(1438,8302025743299048464534),(1439,995413728840712327),(1440,1135044011537268948),(1441,123709018071191),(1443,105565532881073),(1444,123709823377559),(1445,16712007797),(1447,16710967353),(1448,1292583126337929242),(1449,1135043461982617789),(1450,8302003221998886633617),(1451,132506252378321),(1452,15101173920),(1453,139104060407869),(1454,117661905379462),(1455,3023201),(1456,133605361377430),(1457,1116991675178483832),(1458,9335151511563212128460),(1459,1094498968963555482),(1460,1058466322915647686),(1461,1013430326775750810),(1462,34156139337730741036646417),(1463,783705503623798799),(1464,18112759891526742782501742838389424141),(1465,3579078226246335963158),(1466,927828388281180175),(1467,27808651491856696322809878),(1468,309504657042854804172140847118),(1469,14027399334),(1470,134156727967954),(1471,1292566082363932698),(1472,9298244509318241714380),(1473,8634067138824709456076),(1474,11806479192865420607517),(1475,1080987619922919581),(1476,9298244509318241820880),(1477,132506990420137),(1478,13356005721448725102666),(1479,136905372598448),(1480,12765628834200420999194),(1481,12986944727638752886807),(1482,6775032974304806882257801574604814),(1483,32342381650910976496230442),(1484,1292586425275514912),(1485,29319698112917294823981070),(1486,1072082975572320985181528924174),(1487,10551803340134145040406),(1488,64987548258139110620332170),(1489,86871888756769),(1490,62871522110316105037914252),(1492,12765709902292852490266),(1493,1058462474557808840),(1494,29319845736440270149648410),(1495,8670987639222433071242),(1496,1139539913509396685),(1497,936862535235395729),(1499,8855364983771751915550),(1501,94904624852840169098043423),(1502,29319698112943136233275424),(1503,29319698112917294823981078),(1504,13577312604388730871887),(1505,76171071410338254386724999),(1506,12987052816778052313120),(1507,123617277192009961460531234),(1508,13355924648408021327914),(1510,1121528812326559913),(1511,103916332540050),(1513,116009685147786),(1514,4612172457219889520669),(1515,309519165923766788373600247825),(1516,8966176068551625236614),(1517,1053937981860438159),(1518,136905507086549),(1519,4612122915974116999197),(1520,8707921672962785788108),(1521,14430126215),(1522,1121529914053107921),(1523,1121529913046376658),(1524,932356186828890247),(1525,104576695564619044209549341),(1526,37783211917454912755327005),(1527,1085491219147604103),(1528,1508768004824694864),(1530,136904834940982),(1531,15680295474736128606282),(1532,76171477315286114105671726),(1533,1044959372726878408),(1534,111225344855148633803726895),(1535,1562802403186180128),(1536,9298280541963685699792),(1537,131948912058425),(1538,130307229122760),(1539,1139547611231781084),(1540,15101198369),(1541,1080977169931051089),(1542,65894353303314524758671559),(1543,1292595222710714416),(1544,124806650757288),(1545,16711958697),(1547,1058466873409683661),(1549,9298276039463033012434),(1551,1121529913046393045),(1552,29319845686895725909377038),(1554,3514715),(1555,986403780672577675),(1556,12507189738243388162054),(1557,1139544312227045589),(1558,129758144512075),(1559,123709286867144),(1560,117651435413527),(1561,104576695600647841765384221),(1563,13288415271),(1564,7047012391),(1565,24181431311140196295327761),(1566,34155069322960886986653713),(1567,1094498419207758029),(1568,986403230916870298),(1569,4612208486017445355549),(1570,16644694215),(1571,98967590600871),(1572,27808651527870649867649046),(1573,132505111232621),(1575,1292568831210225696),(1576,1139544860908806301),(1577,9298240006267967611082),(1578,9298253519816232632522),(1579,76171182131347190535807180),(1580,14428987415),(1581,91819019985034),(1582,76473450479738995181469900),(1583,136345952133174),(1584,8670960626971927077021),(1585,136904365957321),(1586,97318457368710),(1587,309519165923712737481087778833),(1588,1053944571010342955),(1589,1445724207648178236),(1591,981843547941068854),(1592,76473745650166570851860680),(1593,120960977551387),(1594,1022604971449958754996294475818),(1595,9335174027361318961352),(1596,1062960574143217718),(1597,9187564040476729917640),(1598,14429634643),(1599,16711065657),(1600,34155991687204313848217632),(1602,12765709898993713274909),(1603,1139543212648267957),(1604,66498742345067554189582476),(1605,8929151952371149840465),(1606,14429085767),(1609,1062978719844114637),(1610,29319808829428677921341469),(1612,100957333602311148436799560),(1614,139103053611165),(1615,121510196502728),(1616,2744641),(1617,124256492257385),(1618,11806353092076122865689),(1619,14020088509751939129436),(1620,1089990971021230278),(1621,132506319511753),(1622,35737752051729),(1623,1558361475721682970),(1624,133055538454729),(1625,136904366022857),(1627,9298276039463636992210),(1629,1139544311555875029),(1630,127557778874534),(1631,1139544311555596466),(1632,76473450488742895968469198),(1633,1058466873409265803),(1634,1058466873409249419),(1635,616566981956874076480680189984),(1636,1085496717980950733),(1637,130306356682952),(1638,37782916796570231252451357),(1639,62871706699349633019265160),(1641,8892199941622528737425),(1642,9150566931049000927325),(1645,37783211944482009621430304),(1647,123709823656093),(1648,851282595832750218),(1649,1139532216458207431),(1650,8966104026352293486731),(1651,13614206068893428342816),(1652,15168250022),(1653,1135044011537080521),(1654,34156139369260888915304480),(1655,8966180598542350631118),(1656,14429634695),(1657,29319845686869884500394006),(1658,1139544311555645621),(1659,1058459725174284427),(1660,777500098112323837167787278395),(1661,136904835760332),(1662,134704336044232),(1663,1089990971021205705),(1664,1099011914909573335),(1665,133605361377415),(1666,120960977158219),(1667,14429577351),(1668,1135044011537268937),(1669,995415927863967901),(1670,121510733349021),(1671,14429708423),(1672,127558516850856),(1673,1139544862318362829),(1674,1121529913650372809),(1675,14430052502),(1676,53329938096145),(1677,136904768766126),(1678,1085496717980852429),(1680,16643530809),(1681,1135044011537268957),(1682,1135044011537342685),(1683,1135044011537342665),(1684,940931153109499728499986358304),(1685,309514329630138468605683433504),(1686,136905372745902),(1687,3579078221848289452046),(1688,11806479192865622130720),(1689,1819520227202367528),(1690,133606435012778),(1691,11806479192865622065184),(1692,101716503879814),(1695,9187523508080150651054),(1696,4564002723181297032928555589623839),(1699,1135041812513849533),(1700,1139540462862180509),(1701,1139539913106366621),(1703,1139547611097555113),(1704,14020088505352482938909),(1705,616531922665428433212449357856),(1706,1012654900665982928595003260938),(1707,123615100291544634567647238),(1708,1139531665762648237),(1709,11806479192865420779552),(1710,114859759342597481028821024),(1711,990912328102273181),(1712,1121529913650512046),(1713,73450582456301171074187318),(1714,9335174031210750632136),(1715,1139544310817661106),(1716,1121528812259319953),(1717,986399382491603098),(1719,123709756276893),(1720,12765561280206480253002),(1722,1058470171206344843),(1723,114363102478537),(1724,139104932765880),(1726,123616834470152191827386402),(1727,10551929453568162258958),(1728,117269494144196338226946082),(1729,37781330205425513064038426),(1730,122407096840658888262115334),(1731,123709890822301),(1732,123709018407069),(1733,98967590625448),(1734,8707921672962383143112),(1735,98967590600758),(1736,136903225057464),(1737,11744493598),(1739,702614871807893535),(1740,14361550871),(1741,10670751790),(1742,932356186829086859),(1743,1058460825156141226),(1744,139102986346675),(1745,4295409694),(1746,120960977551507),(1747,1139544860908757149),(1748,12952453150),(1749,127558516859049),(1750,1589821252104241226),(1751,29319845736440270149992480),(1752,8855148803289835233310),(1753,710597229623735062247021617166),(1754,7674741838959682371724),(1755,8597119583838905966732),(1756,139102986313901),(1757,5829869268256850755614),(1758,1121529913046163637),(1759,14362534027),(1760,5866708692315268587574),(1762,10551947455322220896270),(1763,116562125750471),(1764,15200680128819680116784),(1766,1139531116342476954),(1767,118210788909194),(1768,8265082710607321956496),(1769,67707778714526292569571424),(1770,1094498968695120058),(1771,1094498968359354514),(1772,14020088509751536091181),(1773,1094498968963571890),(1774,1094498968963571893),(1775,16616688737389691836617105506075492358),(1776,8966135553749580988562),(1777,8043748777478558138458),(1778,124258102919302),(1780,11806208973588706598929),(1781,86869069873182),(1783,968361341193633816),(1784,124259244040358),(1785,5387070839943407804471),(1786,986402131404865678),(1787,118211728736455),(1788,14027399207),(1789,1017931727178678406),(1791,8855274904080005603375),(1792,14430101654),(1793,19647258394225192691089440),(1794,1445717610041507888),(1795,127557778923686),(1796,136905372745894),(1797,1013431426086076573),(1798,23878683284360327426474001),(1799,129207784546474),(1800,927828394320977935),(1803,16711688361),(1804,12987070831177165439005),(1805,160949132097932079029763121166),(1806,1085496717980573866),(1807,14631485530),(1808,136905574211810),(1809,12322934001327489499150),(1810,7600923311624432263215),(1811,1121530461661241528),(1812,7600923336362504347663),(1813,1008905284121591904),(1814,837768498281513018),(1815,9187577554575019221164),(1816,810742502202261534),(1818,1135037413930442924),(1819,9298244509318241452204),(1820,133606434980006),(1821,133606435258534),(1822,995415378779332754),(1823,11806425149670160719904),(1824,1062978719373934731),(1825,279807093454708262015361998880),(1826,869295894763380881),(1827,1085495068646342832),(1829,1139543212648366256),(1830,50180385215554181418736295569766285346),(1831,12322906976431257542726),(1832,12322906976431257542670),(1834,1139547611231781052),(1835,9335151511563211866284),(1838,118211594141842),(1839,123709286916241),(1840,136904768766139),(1841,1139540462124204220),(1842,1008923428546789520),(1844,12987016787981905813536),(1845,1094498969366208720),(1846,123709018349713),(1847,1135039612953829577),(1848,136905372827824),(1849,128108340109522),(1850,7490215850328657715346),(1851,1139547610761617589),(1852,86867928686625),(1853,132506252443860),(1854,10604142622),(1855,16241639454),(1856,98967590600728),(1857,1139547610761887925),(1859,12765628834750780792858),(1860,104576695564622343550132250),(1861,990912328639144093),(1862,136905574211819),(1863,9298140877039728304144),(1864,13355929156955920621615),(1865,9298140884736309698590),(1866,86871888371745),(1868,10603913246),(1869,8855419025868774957083),(1870,139104060145757),(1871,136904365695145),(1872,8117274542246028476477),(1873,1013423729169260689),(1874,1117024664621293736),(1875,127558516957352),(1876,7121294485151041167390),(1879,8892344068353730928655),(1880,9187347845151808798750),(1881,129203220398110),(1882,8634058125027780444298),(1883,927840490828922958),(1884,139103322046624),(1885,1085473625149415478),(1886,1080977166776803382),(1888,129758144315435),(1890,981870484633411611),(1891,86446239585456102966550542),(1892,1121528813534429352),(1893,12953460851),(1894,1139547611231748280),(1895,8265123242997524987979),(1896,1121528813534380079),(1897,711654509138894875),(1900,225322920576877649162462814225),(1902,240187872860692005465337618449),(1904,1085495067438088337),(1905,1094502817254269082),(1906,1094495120404390089),(1909,968389380619190406),(1911,11806208974138932191257),(1913,23878056036510077672480790),(1914,19647110815760756311769105),(1915,16242098231),(1916,8855301948225745174700),(1917,309517351944682983435171766286),(1918,102266662445195),(1921,5801308950768048777645503533146144),(1923,122408351372412926619615298),(1924,118479157797546218477649944),(1925,123315045737123898500644930),(1926,1058470171944280203),(1927,136904768487561),(1928,7896048723000072126550),(1930,963817603619627039),(1932,16712081592),(1933,792357796324418850233786949664),(1934,106390084321065885076029457),(1935,1058466873409659027),(1936,212947450041573385342862573574),(1938,1044959370243588263),(1939,1058466322915647623),(1940,136905506693301),(1941,136905574195384),(1942,123708950970513),(1943,123709286514833),(1944,1121529913650045097),(1945,20771215915288153484462613428554760226),(1946,8928926761944420720733),(1947,123705796829329),(1948,134702188298408),(1950,8707655931444491026493),(1951,837719562094108699),(1952,66498483964537087903039633),(1953,23878388113937700028153887),(1954,132505111232681),(1955,118477903405421912725274630),(1959,8855491110951476633678),(1963,9298212975316300472413),(1964,1058470171474722986),(1965,1945623766286172220),(1966,616566986052623280678301663376),(1967,9335110971468507898056),(1968,1121529913448792245),(1970,1139547611097333965),(1973,36574175408367542557073440),(1974,98967926169768),(1975,128105185681579),(1976,32342344752912628957028366),(1978,12322861933837510909966),(1980,8892353066758370107560),(1982,130304208887976),(1983,16644784218),(1984,9335174025712588300477),(1986,9150666048726998777990),(1987,8966099522201434030248),(1989,6369300612288459074867893543829551),(1990,8855491099955487432747),(1991,16913465468),(1994,10551974491763392094230),(1995,15771877406),(1996,136351924568119),(1997,16644522042),(1998,1080950782457413665),(1999,1080969471202172961),(2000,105559626096671),(2001,16644964464),(2003,9298240005716868702286),(2004,9150566947541339070491),(2006,9298140900131283918875),(2008,940910601039015841510602686524),(2009,56826155070416369027793036),(2012,708167595791243854139286085654),(2014,8929151952371149709393),(2015,9298212957725321977899),(2017,1058470170803527819),(2020,1135039612953567401),(2021,927803652155514904),(2022,8043618171433854951451),(2023,86446239585456102966550550),(2024,8670987639219748421766),(2025,1080981565830078553),(2026,8855139796093801996316),(2027,5111761502069282085085689812615227),(2028,9150512881256066572303),(2029,1044949476249239623),(2031,594281947880267333963476230187),(2033,8043618171438351753274),(2034,1085491220087267537),(2035,123709353623709),(2036,9150566911255912357917),(2038,9297870667660967288857),(2039,8264843959342521901081),(2040,37783101309046414865981457),(2042,1094495670428688586),(2043,11584825526706189361181),(2044,11585118260681968443421),(2048,9298276039463033086162),(2049,279806791223248854758038175773),(2050,981871590654828571),(2053,1116958684795379743),(2054,9298240006262598221958),(2058,698140964632444952),(2059,936862535571259531),(2061,1085484072322023622),(2062,1302574),(2063,7084401006901038776476),(2064,133605830647955),(2066,856725236946700783730016108570),(2067,47153494035810483368894497),(2069,8634067138824709456011),(2070,623997044361407779714067169424),(2071,990912328303599755),(2072,118211392651398),(2074,8117553796213143863435),(2075,133605092925647),(2076,4746628607068398116246439974912134),(2078,13355924648406880313391),(2080,85771571175457),(2081,8966171583096624423118),(2084,1094495120404414668),(2085,75264192123261402676166688),(2086,777497073694557694128294322202),(2087,111230030769521959713120310),(2089,7707939643711617809718839538794561),(2090,9298280541963685740718),(2091,1013430876867543199),(2092,1121528813534748864),(2093,1139547611231649953),(2094,123708481208477),(2095,1017931727178555526),(2096,70730204160229230425260170),(2097,1661864000654606384),(2098,3772884750793626197420324711481376),(2099,1414215499172503602),(2101,5111761487557965824537955056091168),(2102,1058470171273437386),(2106,1134975279509528599),(2108,9297807599670978142223),(2111,9664667664),(2113,16644915306),(2116,8265069192107898028065),(2121,981871586695659553),(2129,309517351981630540618521722909),(2132,1053947873035296801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5a10cc3910db5 0x2e7c14dc3370666 0x223c556813f055a 0x1cfc2d247099262) (w 0x1cce62c84908e63 0x1f5c78c83250d49 0x1d1e2c08cfe8d4b 0x1d6e2dd85bf14be)) (q (w 0x12421c3c583070d 0x1ecc289876d938a 0x26ac39d87d71cf6 0x212404881ef0b4a) (w 0x16ec2dc81df0942 0x45c2da896b070e 0x5443581b50686 0xeec38447b99dee))) (q (q (w 0x1ee643581b50f72 0xad43338a3f0309 0x2744d58ab10bd6 0x543dc88ff0cfa) (w 0xd0c08b85b512d6 0x26ca0c2c86b036a 0x1f5c34e85471e66 0x12841fd85b113be)) (q (w 0x39c43338eef08fe 0xaec3c387d109a6 0x21244e485eb056a 0x28fc57889ab1562) (w 0x25644ce867d013a 0x16d44b5801511ba 0x21ac0da8343022e 0x39723dcc1851326)))) (q (q (q (w 0xecc06580c701ea 0x8741dd82b30e12 0x17241ab86350c16 0x416434e86a10a26) (w 0xfec3eb8f190a2e 0xb64738866708fe 0x3bdc00a85eb069e 0x2443581b50786)) (q (w 0x4e2063ce7f0f72 0x35f437e80410212 0x150c2a3879f0e26 0x288c4ef80970136) (w 0x1e3c4e487271472 0xd0c08b87870f16 0x32e16584a9036a 0x3d62a185470f3d))) (q (q (w 0x26c18b80e115b9 0x1ca4511813b012e 0x2efc2d987db0e7e 0xdf4307413b822e) (w 0x34ca18bcd7d043b 0x182e1ab8799044a 0xc9423885430a8e 0x1b2c32a8e6913be)) (q (w 0x178c55c8a390da6 0xf44640878d0f1e 0x183e25481b50786 0x32c07a83171ddd) (w 0x183c3dc800911ba 0x21ac1a181851326 0x5435685b512d6 0x2f02065c99d12b2))))) (q (q (q (q (w 0x2a4455c8c9908d6 0xc5e25487d10faa 0x11a42388bf11931 0x1fac2f483171cd2) (w 0x3bba18bc4a90f4a 0x35f43dc8009043a 0x1acc0da82cb062e 0x264c4d5860f11ba)) (q (w 0x25ac4358343030a 0x256400a86ad0b6a 0x38409c421d933a 0x25c04d86fd0082) (w 0x27243938a230332 0x1c4c10e87870f16 0x23742a380cb062e 0xb2c0da81170d66))) (q (q (w 0xd0c0c289930c1e 0x1ab42da896b10d6 0x26ac4ce8959002a 0x1f6c3c88eee8083) (w 0xb2c02085b30276 0x26ac254860f058e 0x25644ce80bb018e 0x25ac356801511ba)) (q (w 0x21ac0da83430b6a 0x10673f81851326 0x1b14063c32506ad 0x12441fe87d71e32) (w 0x16944d5873b0f66 0x21247de809103de 0x264c3dc80090082 0xf0c1a181b5030a)))) (q (q (q (w 0x45c2da896b002a 0x1572020c86b1cfe 0x159c2b689890d4a 0x12ac7ba85b10872) (w 0x26cc00a85b512d6 0x1a94250876c8197 0x1f4406589930732 0x67439d89c90f66)) (q (w 0x3bdc00a80910366 0x21ac08b85b512d6 0x17241db8ec88197 0xfec1e3879b0c6a) (w 0x16ac2698e71099a 0xe74065884905ce 0x32e00a85eb0dc2 0x135c070c1e30b75))) (q (q (w 0x33ac6918b4107f2 0x14c04d8c288273 0x154c2aa849109ce 0x1cdc39d8a950f66) (w 0x50406e83fd07e6 0x14444c4812d0a62 0x223c2b38b2f167e 0x2e1c2818b550b76)) (q (w 0x256426b83fb03c6 0x25ac3598ef711ba 0x251c065886b0b6a 0x14e2508e7f0082) (w 0xc1a09dc4e1128d 0x1dac3a187a90f46 0x16cc2b9856d0a8e 0x2f4248848f1cd2)))))) (q (q (q (q (q (w 0x272455c87b30fa2 0x6160db819d0e76 0x7be0ee8f3503ad 0x132c4c9813b0309) (w 0x4e42f1805308ca 0x25644ce84a119d6 0x45c2da896b0d66 0x39fc06589ab10d6)) (q (w 0x1044a380151092 0x36dc68440539366 0xedc4a34139974a 0x264c2bd87ec830b) (w 0x87603e888f1cda 0xf1c3678d4707c1 0x4e410e879b06a6 0x26ac43585b512d6))) (q (q (w 0x26cc00a8e170196 0x39b40db89288273 0x178c372819f076a 0xb6c3cd83530da6) (w 0x385c4358139056a 0x32c4d58701002a 0x2209cc5b512d6 0x251c4248139030a)) (q (w 0x78c0f789928273 0x26ac4d980530272 0x39fc02089470196 0x6420140539092) (w 0x1d0c09cc12d0f46 0x10e42a385351b4a 0x124424785b307fa 0x1cec4e487b30fa2)))) (q (q (q (w 0xedc47f809d15e2 0x15bc2ba84a91312 0x264c44785670af2 0x6a40f181dd03ae) (w 0x1acc77b8959133a 0x21ac08b85b512d6 0x1044a380cb1356 0x17fc4dd419f9cfe)) (q (w 0xaf415c85e91782 0x9c5138ef315b6 0x1fa43fc87a30806 0x150c2a387990e86) (w 0x123c73485b308d2 0x2ae43d987d10922 0x288c0db873b1392 0x1d6c380813b1326))) (q (q (w 0x267402986d5033e 0x1acc3568ef712b2 0x21ac08b85b512d6 0x1044a380cb1356) (w 0x612013c8491cfe 0x30dc77940538082 0x14c47f82c30de6 0x1cec3d9849107fa)) (q (w 0x24425681b3033a 0x32c4d580270176 0x16d44b58041128e 0x9e4358e7f022e) (w 0x1e8c0ac8d051931 0x15b43a1888f1312 0x151c2b3857b0aee 0x1f6c2d98e690a86))))) (q (q (q (q (w 0x21ac3598959133a 0x16d44b584a9004e 0x21ac45c901c8083 0xee44a34053804e) (w 0x1043c880530197 0x182c3694041804e 0x11c42a185471d06 0x178c5fe85b30c36)) (q (w 0x32042b38ab91472 0xb04016878d0f1e 0xee44a383431172 0x25644ce83bf11fe) (w 0x12a4013886b0d5a 0x26cc00a85b512d6 0x24c80e402d8082 0x10601385b512d6))) (q (q (w 0x393c21c8c531349 0x14c41fe85d3091a 0x348c59785111312 0x1c042df85bb1cbe) (w 0x21240ec81c50eb6 0x5401689930082 0x3bdc01385b512d6 0x22e447f402d8c9a)) (q (w 0x1061dc83bf128e 0x21ac01687b70f22 0x94c521402d804e 0x61c4c94053887e) (w 0x25ac2508c8b0952 0xa8461c84908277 0xb044ee8a911902 0x251c47f87870686)))) (q (q (q (w 0xb41dc83bf0082 0x9c09d886b12d6 0xe1c2dd402d8b6a 0x73c0e08993111e) (w 0x21ac01680cb0352 0x1582016cef7004e 0x262444781590d4a 0x331c2b3856d0af6)) (q (w 0x172460940419366 0x73c02080cb9a9e 0x251c1de893110d6 0x9c01689ab0772) (w 0xd5c78c413b802a 0x10409d86cb0d3e 0xef44a38931039e 0x17ac013886b0772))) (q (q (w 0x10600a802d1356 0x1a741ab823f1c8d 0x415a09dc3250dc2 0x3c6409d86a51a4a) (w 0x17ac02089930fae 0x3bdc013802d1356 0x28742484015802a 0x272c698402d8542)) (q (w 0x178c6404041940e 0x1b3c365813b867a 0x67e4e5819a830b 0x6720ebc0a30939) (w 0x5448c41dd8e66 0x141429083d8802b 0x16c4238865483df 0x87625787d10ffe))))))) (q (q (q (q (q (q (w 0x1b4c36785f519f9 0xaf604e84908573 0xc1e251856b0b61 0x66a18bc4b50185) (w 0x44c37e4399827e 0x17602e819c873b 0x12a45cc43c7811e 0x8a46ef43f395e2)) (q (w 0xa7c07280550046 0x29cc0ce819b0542 0x1bf2235c3130e7e 0xa7c072802300aa) (w 0x2774578819b0542 0x1f5a238c09d1392 0xa3c5c744e18d3a 0x3dac360428f86ee))) (q (q (w 0x8ce11985cc8a07 0x1e441e8846b079d 0x14162cb85ba88d7 0x15e603a81570315) (w 0x12422fac20f0bf5 0x12a4305c5b31526 0x1a861c88e3e8c1f 0x216a360c2c3138d)) (q (w 0x3fc56546e58366 0x17b45f546f382da 0x1c063d7848e8bdb 0x1c2609581291189) (w 0x1a7c36783230dd5 0x11de23b845e8e27 0xd5c1ef82110ddd 0x1bbe5e686d287bf)))) (q (q (q (w 0x39c2393c11b0339 0xa9e2e48617054e 0x1ca613f827906cd 0x16f21a3cd21068d) (w 0x16ea2dec1d91cbe 0x1db62cb875b83be 0x1e2e0ec81c51d71 0x177c1df8d391b21)) (q (w 0x1eda3d2c4310856 0x7542dd47318e62 0x2d5c1bb47af8b2e 0x1f8e31f8d488f73) (w 0x32e2fb8a970195 0x1fae0a88b51140d 0x123a3dcc4e10f71 0x159c3d985b90942))) (q (q (w 0x10fc0cd85a10e76 0x28e474e85b08b43 0xb44478835b0f1e 0x128441e89632112) (w 0x190458a87b91ce2 0x24e475b863f051e 0x1f5c34f80cb09c2 0xfea31fcf19067a)) (q (w 0xddc608863d18c6 0x1a7c31f88f9051e 0x18fe3eb84e10196 0x1fce54b86591ca9) (w 0x166e7e7859b124d 0x2f823fcc6311cc5 0x16c240dc61108ea 0x6d40d648258ace))))) (q (q (q (q (w 0x2fec21585d8835b 0x20ce16686548bb3 0x1992424c5290331 0xeec004486b898e) (w 0x22942cf819a910b 0x3c541de88a4911f 0x22c61da8050912b 0x14445888951275)) (q (w 0x22c62b685ae912b 0x23764bb86b31229 0x8dc36686790bb5 0x1fcc71b48f1847e) (w 0x1fce46688f11e8a 0x3b2433c83570d99 0xde417f87f3041a 0xed45078a9d12f2))) (q (q (w 0xca23f9c0510776 0xce454743298646 0x20fc2cf82bf137e 0x2c5419488cd14d2) (w 0x2a744bc889506f6 0xafc6d94329914a 0x225441f859f111e 0x2084081820a911f)) (q (w 0x131c59680a908f6 0x25e409e888f0ffa 0x241da893b077a 0x174c365447b8776) (w 0x2f6c035849f0ffb 0x84434a8dbd04de 0x1a4c36548f18776 0x1f7c6c589f70be6)))) (q (q (q (w 0xcc414e426184c2 0x23d63c88a7307a2 0x180c32985c31945 0xb0447a87f51016) (w 0x39c453a89790c3a 0x83414282891caa 0x243477b8a0f112a 0xeec00483b51276)) (q (w 0xa26028836d0496 0xccc1b6c33914c5 0x20fc2cf82bf078e 0x23c4144826f04c2) (w 0x3bdc50788950496 0x24ec1de88a5121a 0x1441dd8009076a 0xe7c72a426191ba))) (q (q (w 0xa2630d861d12fe 0x1fea194c3290fe5 0x283a2cfc2b5057e 0xef44868ef70652) (w 0xeec00483b51276 0xf42194c26100a2 0x178c19e82891c0a 0x91c36586cf119a)) (q (w 0x22e44304247912a 0x194c40582898f22 0x29d468d861d0bc6 0x225412386910cf2) (w 0x241da893b141e 0x3bdc02882ff0776 0x22541444679921a 0x241da893b121a)))))) (q (q (q (q (q (w 0x1812144c0510776 0x1b3424d833d010e 0x2ca421c85e30942 0x1fd44058b8d0ca6) (w 0x229444a861d0512 0xeec004859f077a 0x243402883b51276 0x19e41bc4605941e)) (q (w 0x24ec1dd80090b3e 0x23745078051076a 0x91a130c32904c2 0x3bdc507839b0d22) (w 0x1441da893b121a 0x1a042e186048cf3 0x29d430e86d90d12 0x38fc3c48a7b0cf2))) (q (q (w 0xca4130837b06d6 0x167c77b889511ba 0xed449d83bb0012 0x986507890d00a2) (w 0xe341c784230b99 0x1b643298655044a 0x3634707861b1efa 0x1a4c1fd880b1052)) (q (w 0x318c4bc82890d12 0x2ccc53a8dbd1c42 0x1ab4465835f0b8e 0xeec004859f1dee) (w 0x243402883b51276 0x15c470f4329941e 0x3c440b6888320a6 0x128459680a91466)))) (q (q (q (w 0xa2440588291652 0x223c46e859f0daa 0x24ec1dd8009027a 0x11ec32683bd076a) (w 0x3bdc507832904c2 0x91a0b6c051121a 0x25fc3488e570422 0xdbc23d864d02da)) (q (w 0x167c19488dd04c2 0x24ec4868ef7141e 0x1441dd8009076a 0x20fc5ee864682db) (w 0x91e15a82bf171e 0x9867a1836d1561 0x27433e8979048e 0x24ec004816d12be))) (q (q (w 0xef41da83bb114a 0x3bdc507889500a2 0x844175416d921a 0xd4c7b04247841e) (w 0x1b2c06386d28513 0x10a42848b70818f 0x19542d880c1046a 0x87418b85a30ec6)) (q (w 0x1d8451c871f096a 0xb0c15089dd0ffe 0xca62b68e6885d7 0x371a1afc11b1561) (w 0x27dc24d849d0892 0xdbe25a85b086db 0x3182214c2110ee5 0xaac24e447b9a1a))))) (q (q (q (q (w 0x19ec1ba85608557 0x173682789068b3f 0x2ac2c38d971135 0x244468c883513ee) (w 0x37e4150460594b2 0xb0c2d887db14e6 0x159c30289171222 0x31042b184bf097a)) (q (w 0x28c03088e9106a 0x21c24c84a10166 0x13e462d4605893e 0x19e6620856516f6) (w 0x2e4341851713ed 0x37940fc81670202 0x126424f86790ab6 0x145c1ba86828173))) (q (q (w 0x2dec68683fb0cba 0x156c05c80b5006a 0x126423e849f0cf2 0xa8c7ef8dfe806b) (w 0x1acc0b640b98542 0x1843028b2706eb 0x1e7a01ac49f006a 0x241a29dc5390a76)) (q (w 0xd1c1af455b98ce 0xb14164834a8c0b 0x1f521a5c3cf079a 0x19e606085b30e3a) (w 0x19ee2ae8e750ac1 0x27245488b0f0b49 0x32401580448ec7 0x10dc2ef849d0472)))) (q (q (q (w 0x17c420385bf0da6 0x1160d788168057 0x3260ad815f0f39 0x6be4d485711115) (w 0x1dce4c38151125d 0xa723f9cfa1127d 0x29447fc47fb8582 0xfa43008954902f)) (q (w 0xdf46be483f87ca 0x1c0e3818bfc9107 0x184e37682870c25 0x223e22c82670c31) (w 0xf3a452c1e10a09 0x303c0cd419f833e 0x1952465c08f096a 0x11d466747018e02))) (q (q (w 0x23fe07d8a82919b 0x135a381c7031c7d 0x11ac3ed4901970e 0x24661a18e1a921b) (w 0xa0e14188d50ff1 0x2c8a223c4a5088d 0x27424944a593ee 0x17760dc85dc91ab)) (q (w 0x24c64cb8e2312dd 0x24ee16689d11055 0x524a0c2c11651 0x361c3ad49478d5e) (w 0x164c1cf8d588eb7 0x256623a8d9e8b27 0x13fa4afc1cf1f95 0xb044a544ff8a26)))))))) (q (q (q (q (q (q (q (w 0x38944b4496b935e 0x25fe74988a892ef 0x26265788a9911a9 0x262e6058a611321) (w 0x37c459584590b91 0x2c03b84329327 0x10ce291849080ef 0x25ac160861d1285)) (q (w 0x3212291c6570ca2 0x29244e481411092 0x212407b86f69093 0x1e1c3c48a7b0dba) (w 0x1a243eb8571128e 0x22cc44f82190722 0x1e1c3c4884914f6 0x1d0207bc5710d56))) (q (q (w 0x1744347880d1176 0x357436e82810a1e 0x207c0bf817d0432 0x3a640a088490e5a) (w 0x15c435586af0d66 0x2e141c883cf045e 0x3de35980f7120e 0x220bfc56d13c1)) (q (w 0x1f6c39f83bb0bba 0xafc486450f9e3a 0x12840048b6f0b62 0x143c48b828f0776) (w 0x244c45d89090176 0xd5c795450f8ada 0x83410886410d26 0x18743d484448ba3)))) (q (q (q (w 0xc643b585510aa6 0x12bc25985390a42 0x20a42d885af1cd2 0x1aac35787cd0fb6) (w 0x15b435989131212 0x8141a68856888b 0x27fc71f80950626 0x6740a583bb0012)) (q (w 0x11143c8873f0332 0x143c41a85d1122e 0x246c44d8271128e 0x244c45d89090d56) (w 0x256359891114da 0x1be400482bb08d5 0x29ec37883bb1aba 0x1f4c02b81970f22))) (q (q (w 0x2e4c6d78bad0fb6 0x47c29281230a52 0x29b4488856d012a 0x22ec484889b04e2) (w 0xa3a04ac6b31226 0x12b4248412397ca 0x148631d890a8a1f 0x1acc28f8d991135)) (q (w 0x14e604e88848a53 0x2dbc0ef8fe70a41 0x8ca29cc5390776 0x2504211c6530846) (w 0x86c000825d0c3a 0x1c2c391874f0eaa 0x17455a838d0452 0x2ae416089ff1c7e))))) (q (q (q (q (w 0x6744e487870e76 0x14a429c88850003 0x244c04a8123122e 0x226c48d88bb10f2) (w 0x3dc35586b304e2 0xd7a04ac94714da 0x97634a8f2b067a 0x9747c3823f1e31)) (q (w 0x15342f58e37056a 0x1aac48d889b0daa 0x1acc28f89470b8e 0x93c6cc800084bb) (w 0xb0423587f51026 0x171c48a825d122e 0x1aac44d89470b86 0x244c28f88bb1212))) (q (q (w 0x304c7c340018d66 0xeec00480011b7a 0x1aac48d89470a9a 0x242a000c6b30a3e) (w 0x245b7809d1ad2 0x47c0cc425d8776 0x39341028adf1b0a 0x1cfc1e7838d071e)) (q (w 0x24421afc79114e6 0x24541af84450eb6 0x251c2ef8e3b080e 0xb0448988bb1212) (w 0xe36359890b122e 0x244425081df01b1 0xd7c40584451282 0x1acc48988bb1212)))) (q (q (q (w 0x120c75040d98582 0x56c07c83fb052a 0x1a1c46b8d8d1c06 0x318c125826903ea) (w 0x23742e38aaf17b2 0x8dc10f823b01b2 0xb04485838d042a 0x245b7809d0132)) (q (w 0x17cc12e89170776 0x246c4a386d5044a 0x21c359851f0d56 0x104c1fc90608133) (w 0x57c0ad830d09f6 0x364478837881b3 0x21c004809d1216 0x36f42e3882105fe))) (q (q (w 0x2646c789eb0776 0x226c48d88790002 0x153435586b30a3e 0x29b407b8095128e) (w 0x245a000c6b3120a 0x11d424e40959e32 0x2ad44544099893e 0x2e7a06cc9911372)) (q (w 0x1624569415b902e 0x8961108ce882bf 0x9761fb869d0edd 0xa561fb84e91b99) (w 0x2a9a17fc4890c7d 0x1ac42da41d783ae 0x9e3588026861b 0x18fa1afc6910cfd)))))) (q (q (q (q (q (w 0x12f4015438d8dc2 0xe3e1fc84868057 0x40aa222c1d30af1 0x2aa481a44879552) (w 0x14e62b890a28a53 0x24622bcc0110de5 0x83403b45b5836a 0x157e07f855e80ef)) (q (w 0x129212dc1ed04b5 0x2c0eb44a587ee 0x177631e86ec83af 0x232a31dc3f71201) (w 0x2443b1463f8586 0xf161e2846c8c83 0x18ea236c4c30909 0x15b41b0448587f2))) (q (q (w 0x23c15f819e86c3 0x2e3c2e88e34833f 0x27fc80e45d19ce2 0xe7c1cd8c108c77) (w 0x1a3e0d6886c873f 0x1baa379c39f0dd5 0x2c6e747238006 0x1cb66fd8df1081e)) (q (w 0x1d064e18ccb0935 0x37623a7c6770a61 0x4440ce43898712 0xe961d288ec8eab) (w 0x76c0f190791169 0x24c423475b932e 0x1dae30e8ccc8ec7 0x260476781511875)))) (q (q (q (w 0x31023b7c8430912 0x1a0a3d4c06100ca 0x1a4c311480d83a2 0x3a547f788648c47) (w 0x205e6d083d49027 0x2f82410c8750aa5 0x45c42f48498c96 0x19947b7866090eb)) (q (w 0x198670786331036 0x232e4318117121d 0x12de1118237096d 0x248a2d6c5ad0aa5) (w 0x23b6451896102a2 0x9aa478c1511721 0x3f340cd426b9dfa 0x2bf40b949019d8e))) (q (q (w 0x13dc1818686921b 0x24664ee8a108607 0x24d44d4843f0fd5 0x251e4b788b5131a) (w 0x258c4c7876f1251 0x15044c6476f9152 0x25bc4d789310a83 0x1b2458688109263)) (q (w 0x301c14983d49023 0x25224b5ca8b00b2 0x198462e42038406 0x191c21584d8933b) (w 0x269633186670c7a 0x301a40ec81d1cd1 0x1802149c0590526 0x3dfc5359083087e))))) (q (q (q (q (w 0x26c61c181ac9357 0x25a24d9c56d12dd 0x2a1a4dcc8af013a 0x26ee3ed879107a2) (w 0x24d24e2c4df1909 0x271e555887b0722 0x25824e8c6991b4d 0xdac37549b39366)) (q (w 0x14c421583fb0d2e 0x12a47d349d38b72 0x15924f5c6570ca6 0x186227ec56309fa) (w 0x2312308c6111efa 0x185a0b3c16b02ce 0x18dc3768a0599c2 0x15662ac867e9417))) (q (q (w 0x28764a284a91271 0x24ba519c45b19c9 0x304c3084a3b8952 0x1a547104a438b8e) (w 0x3ec0fc8686949b 0x116c299856103ee 0x29867fa84f317c6 0x28aa534ca4d0c21)) (q (w 0x3c2a080c1030202 0x129e2d785b3094e 0x1b746ae827d0df1 0x8be1e783cd045e) (w 0x14ca13ec3832095 0x23ea36ecbe31b76 0x23ee20288f9202e 0x177664e85dd07f5)))) (q (q (q (w 0x16fc72f84d50909 0x299480b8a5c890b 0x29b620787cb0a22 0x143c2f1803f1fb5) (w 0x1c743d9825f0186 0xfe16684ad1572 0x249c0a08ed310f5 0xff415e450f9d8a)) (q (w 0x218c1a1893c8e3b 0x24ee0dc893a9507 0x1952549cf3f121d 0x12b44194a9da0c6) (w 0x2a8e16086549067 0x297424e80652061 0x2c9c0014a5d93e6 0x22440e9884a954f))) (q (q (w 0x2aae3348d269553 0x20dc29c8253144d 0x41fc4254aad876a 0xcbc00b8e70955f) (w 0x1c1c4038aaf106a 0x186c3e688470f22 0x51c5ea8e8704e6 0x20e41c88571087e)) (q (w 0x18e43094017955a 0x39c423f8b8e8c27 0xa8419a8910955b 0x1cec527875f1ff2) (w 0xb0c04783990e6e 0x265c4c888871152 0x26ba557c0bb038e 0x272425a87d11c32))))))) (q (q (q (q (q (q (w 0x23c09f83991736 0x2db47cb86f6956b 0x2ad46d888b5115e 0x1e0438a4ab58176) (w 0x13403982a1033a 0x19e45cd8a730e7e 0x23c3ed86290c4e 0x21cc2d182c316da)) (q (w 0x3f54438889310fe 0x71c5578ab5111a 0x108431546298176 0x9344ab850b0962) (w 0xdbc6a886db0b62 0xe2c2bd8ac706ce 0x1cdc53d8a4f027e 0x23c1cc89c90fa2))) (q (q (w 0x15d4212862c8843 0xdbc32b8a110e52 0x26bc25a82c30c7e 0x1d7c3e8842112ba) (w 0x1cec4e48a4f1572 0x23c09f83990e6e 0x2ba47cb88ac8843 0x22bc1c5857b096a)) (q (w 0x2ec2108db1116a 0x8c0a6870c8843 0x6740cd83170036 0x1cfc3908b9d0542) (w 0xc5e04782c314e6 0x8b417582010bd1 0x1afc2128f070fd2 0x1f6c405836f0cae)))) (q (q (q (w 0x21cc161808f062e 0x21c4449887f1112 0x18a4210888d1faa 0x80605d81c7155e) (w 0x195a116c6bf0459 0xbae21284270fee 0x2a141b8832305f1 0x171c81042f980b2)) (q (w 0x1c62398070862f 0x171c2058dcf19d1 0x13ac77588d68647 0x19dc25f872286df) (w 0x32ac8248531005e 0x10862ee83f50816 0x1084239c59912e1 0xe041c18891136a))) (q (q (w 0xa210c94906f6 0x332433044b191c6 0x15d67e48f788a17 0x16661e88a1902a5) (w 0x213c43281c910b5 0x18a60e088868393 0x317217cc29305f1 0x20e2315c6311926)) (q (w 0x367231fca410dca 0xc9c0c7466188b2 0xc9e0088075021e 0x21233cc1510aad) (w 0x382c2dd408583ce 0x21b40da88b283cf 0x112e2258bae8dcb 0x3cf2386c03315d5))))) (q (q (q (q (w 0x1c561e883cd056a 0xae4289844d2035 0x1f7c03647238a62 0x28c596844d00f2) (w 0x1ca67c08e2e80f3 0x1dd4354811506a1 0x8143858a170df6 0x39c21a8c0e70616)) (q (w 0xc5448d86d90c36 0xe0c37886f90696 0xad448488bb1226 0x14218ac2c50592) (w 0xc5408f834b9c02 0x27944858787103e 0x2de41b280910116 0xe0c1ae825706a2))) (q (q (w 0x44448488bb1226 0x215a162c2c50592 0x22404583150226 0x1cf43c3881f0336) (w 0xb141b3877d13ca 0x1abc09342c58706 0xd343b3872505fa 0xc2c1a886fb0dea)) (q (w 0x66c1b2808b01ce 0x95c12889c913ca 0xb141e78d830f0e 0x242445d89130706) (w 0xb4416a8d8e824f 0xc4436c861b0cc6 0x283417e85eb0612 0x1da2162c34b0d5e)))) (q (q (q (w 0x143416686530d72 0x187458e86d90cde 0x1bec3b382c5122e 0x242c044808b01ce) (w 0x2ae4415819b06ca 0x1e344e489e514f6 0x241ae87870f12 0x242445d8383033e)) (q (w 0x49c48b40898222 0x22469b83cd059a 0x3c6404640898706 0xcf478c408b8cd2) (w 0x8842f282b2824f 0x243c2798487117a 0x1b6c2ff85670aae 0x246c50786bd0db2))) (q (q (w 0xbf406e80ef024e 0x245c3b2808b002a 0xb24166833d0df2 0x92c128830b056a) (w 0xd9c1b28d37079a 0x293c54a8a7b0f0e 0x2240cc87371392 0x242fe89131176)) (q (w 0x662044c383033e 0xe0c04482ad0536 0x4ac09487aa8113 0x13cc1de8dd68117) (w 0x2f3c371868281df 0x22e42108fa2824f 0x54359816d079a 0x67e35689490d62)))))) (q (q (q (q (q (w 0x2a2444884851095 0x67c0e781c10396 0xd1c30387f50f22 0xee40048af71292) (w 0xef449981a1077e 0x115c4d380ef0b86 0x5ac2b2843908b6 0x2d84094808b10da)) (q (w 0x54359816d09e6 0x212a045c6ad0d62 0x72c54488911e6e 0x6a435681cf0382) (w 0x55c04f81a681df 0x2524077886c8537 0x1eaa077c6ad0772 0xb162e38b01006e))) (q (q (w 0x10e44d3824b1a69 0xafc7ba8a11053e 0x1ac400a884b1fb2 0x1eaa164c6ad12da) (w 0x2244554829b1a1e 0x14cc26f84f70a7a 0x2ee05d83bd1266 0xa747c783351021)) (q (w 0x2ec164429d863e 0x2a444ee89491efe 0xd1c0cf87871492 0xee41df800901de) (w 0x1ab443683bd1266 0x54359816d0116 0x16f442540bb8d62 0xa742e182bf1baa)))) (q (q (q (w 0x5b44d38af71792 0x3dfc35880150d66 0x27944ee89490116 0xd1c0cf87871586) (w 0xee41df800901de 0x1ab443683bd1266 0x92c6748f58853b 0xafc531829f042a)) (q (w 0x37542de884b1fb2 0x2ec544829d0b8e 0x5b4700896d0006 0x22c35880150d66) (w 0x67c3c389dd1292 0xefc00480ef068e 0x21b41de89330772 0x14bc6eb40bb8d5a))) (q (q (w 0x10e4595429d9bca 0x2bdc5e4860712da 0xa742e185c7134e 0x5b405d812b0252) (w 0x3dfc35880150d66 0x67c3c38ac30116 0xefc00480ef068e 0x21b41de89330772)) (q (w 0x10841b1408b8d5a 0xa8c16083351f46 0x5b44d38af71422 0x24cc35880150d66) (w 0x2ee35689490012 0x21c05d8af90589 0x1e1c4ee89e50116 0x3bc4368347033e))))) (q (q (q (q (w 0xefc1dc89330012 0x54359816d077a 0x22cc045c6ad0d62 0x16e44c540bb8d5a) (w 0x12dc5bd40ef8942 0xfec17c8d0f1666 0x41220cfce6508fe 0x68c59a87d70d26)) (q (w 0x319214fc4f316c2 0x276c71d83bf082a 0x191c1df819e858b 0xa7c0018e71171e) (w 0x10ac3a78caa833f 0x31a164cb8107f6 0xb1454b85190aea 0xbf678c823f0bd6))) (q (q (w 0x176c82a82d1188d 0x3c64162823f05fa 0xb162f58a970a32 0x391c5c788f9033d) (w 0x22c2f58bdd058a 0x1ac400a86b302da 0xfec68a82c8833f 0x2ab45ee87d7152e)) (q (w 0x304470442c58bd6 0xb741e042c9988e 0x146411f82c905a2 0x3c942ed42fd9e32) (w 0x5b417e82c48613 0xd7435880150d66 0x32f41fd42fd833e 0x1a645838d130cb6)))) (q (q (q (w 0xaa440b8b631ace 0x2d8a188cdb905aa 0xc441e082e3074a 0x186c3e143159b72) (w 0x1a6450886e90eba 0x244258b63011e 0xb9c17182dd0752 0x12c21a5c2b5076e)) (q (w 0x196c04185df19c6 0x8c43c340838906 0x27d41e787171efe 0x1ba4335837b075a) (w 0x18fc5b186990106 0xb6416a82d10552 0x159c1a589490782 0xd74359816d062a))) (q (q (w 0x170c15a819f1166 0x1ac400a85c7134e 0x342a041c6ad05fa 0x26dc59a85610816) (w 0x5444488f7f09e6 0x6e4044813d027e 0xb6416b884b1292 0x67c45986b302da)) (q (w 0x1ac400a85c7134e 0xbf40418f8f0d5a 0x2a2476e8f7e8463 0xd466c38d0d0697) (w 0xfdc73790491399 0x1acc0b6835107ea 0x293c7c586b1002a 0x22cc0478a110eba))))))))) (q (q (q (q (q (q (q (q (w 0x67c17e86ad134e 0x3fd41a5435186ba 0x181c21c835119be 0x1d7452787ef1f16) (w 0xb9c425808f1422 0x2457b831f150e 0x269c0418f8f0462 0x1acc0b685c30b8e)) (q (w 0x22cc1ae86b1002a 0xad40cf86ad05fa 0x6ec2dd8a888107 0x37541fd42318352) (w 0x92c57b834b9c1e 0x37747bf43519956 0x212c5b182311db2 0x2a1c17382e305ba))) (q (q (w 0xc547c783510ef2 0x1ac400a86b302da 0x1ab417e88b306ba 0x2404182b5033e) (w 0x13cc4fa900085bb 0xb8c396800285c7 0xbf4358801505ba 0x1acc0b680831956)) (q (w 0x37c432f82aa85bb 0x3e3a155c40f146a 0x20ac18882ad0706 0x544155896d0006) (w 0x25246ee81b91efe 0xb4416b884b16c6 0x20c16e82d905aa 0x1ac400a86b302da)))) (q (q (q (w 0x67c35682fd1166 0xaae1c182ac8107 0x275419b833311cd 0x252416bc3830556) (w 0x22cc7bf8151076e 0xbf47c7819f0d5a 0x16ec8058a8885bb 0xb8e35688b30352)) (q (w 0x212c1bd82ad1055 0x252431e8a9f0dda 0xb7465d83b707f6 0x20c358801505c6) (w 0x544359816d1956 0x1ab417e88b31efe 0x2e2c1d442ad833e 0xf041fd863d0dda))) (q (q (w 0x1a0216eccab1976 0x2a22173cb53179e 0x20844be8cd503c2 0x3e3c7bf86ad0352) (w 0xf845128a1a8623 0x137c27b82e70622 0x1acc0b68dd51836 0x20c1ae86b1002a)) (q (w 0x2404e8f7f02a2 0x1ab44b6819f1166 0xe0c34742e785fa 0xb747c782e71292) (w 0x1acc0b6896d055a 0x5441ae86b1002a 0x1ab417e88b31efe 0x12c54442ad833e))))) (q (q (q (q (w 0x380425084c30222 0xbf40cf88b3093a 0x1acc0b6840f0d5a 0xbf41718f7f0562) (w 0x2641fd42dd833e 0x3e3c65d82b105cf 0x103c6f8872d05ba 0xbf43588015055a)) (q (w 0xab6359816d1956 0x13cc6f090210ac1 0x54359816d055a 0x2d82156c35d0d62) (w 0xb76279856101f6 0x121c16e8d030f55 0x1ab4359816d09e6 0xb7635880150b8e))) (q (q (w 0xc4635987cb02d9 0x2f3a118c2311875 0x1a5c6b386eb01fa 0x14cc1fe878512fa) (w 0x191c26a8a890a62 0x5b425082311096 0x22cc0a8835d0d66 0x269c188896d087e)) (q (w 0x1ab435880150b8e 0x67c15682dd1efe 0x20c333423185fa 0x3dfc17189d4862b) (w 0xbf445982ad05ba 0x26aa19bc19f0d5a 0xcdc39b87ef1896 0xc542e985370222)))) (q (q (q (w 0x1acc0b683110462 0x1ac400a85c70b86 0xbf404182ad05ba 0xc4608b886c8463) (w 0xb8e17e819f05c5 0x212c4d586471895 0x1fac3e48091160a 0x22cc244843f11e2)) (q (w 0x1ab42e389a70b86 0x20c15682dd1efe 0x13ac26f82fd033e 0x54359816d0462) (w 0x1faa18ac2e30d62 0x406c24e8439010e 0xc544b6840f11f2 0x8c426f84eb05c6))) (q (q (w 0x5b415682dd1efe 0x22cc35880150d66 0x8c635682fd033e 0xc156c40f14b9) (w 0xb7481b88f885bb 0x174c33342e38006 0x20c1ae89b714a6 0x5b411882e309e6)) (q (w 0xc5635880150d66 0x44438b813f19e5 0x3f942998d0d1512 0x22cc18a84a11dca) (w 0xb8c2798567033e 0x5b435682fd0462 0xc5635880150d66 0x343454481b10e2d)))))) (q (q (q (q (q (w 0x1acc0b68ee51fca 0x343219bc6b1002a 0x6ec448884b09a6 0xcdc2df8a890362) (w 0x8c417183150352 0x67c17e88b30106 0x54359816d0d5a 0x203436740838d62)) (q (w 0x1b3c0e88684833f 0x1a4c0cf853283a3 0x8c61fd819f89d6 0x13ac34981d10a65) (w 0xbf62fb86ee83a3 0xd7c34084f7179d 0x45c4ea43158d22 0x4a40b581f8866f))) (q (q (w 0x13cc5b08b350256 0xa6e0e9829a86a3 0xf444d782cd1099 0xc5402c43639a62) (w 0xb9e20782e6862b 0x14c21d2c7cb09d6 0x203436843a98ffa 0x13ac73981d0881f)) (q (w 0x37841a8867a83a3 0x188c298442189e6 0x174c529448587f6 0x174c18144b18a62) (w 0x3cda258c5310962 0x1b944a444b783be 0x16ec7f285be8a1b 0x176e37a870e8b7b)))) (q (q (q (w 0x158421c85671841 0x20942ae45e58aca 0x236c4e484390fa2 0x17962f2813d0336) (w 0x17de7fc8a510731 0x194e14785eb0bb1 0x1021cec39d01e9 0x6cc2d240418122)) (q (w 0x199e54c8e508cb7 0x215a335c4351421 0x5233dc86d0d5a 0xed442c46858d52) (w 0x1a661c8838b10b6 0x20b2342c68510d9 0x1e4405f46b9896e 0x155430d87cd0cca))) (q (q (w 0xe0c2b88bd5028e 0x1af61fb88fa817f 0x169442d81db10a1 0x6a43c8873f170a) (w 0x1b9626182ac8dc7 0x2cba374c9b705c5 0x14443748ca9005e 0x21b2374c5b90a62)) (q (w 0x5469286ef8d52 0x1ba42058b2f05ba 0x1a647ad46e98b72 0x216234cc5710dc6) (w 0x21440208a3f110a 0x213c66f81d510b6 0x20b4372885f0d32 0x6a443786e909aa))))) (q (q (q (q (w 0x1a2429981110b76 0x1f5c69286a5067a 0x214a342c6851e32 0x14cc5f1852911fe) (w 0x1a144318b2f09d2 0x1ba426484cf16ae 0x133c5ee867a899f 0xb8a267c6e916ae)) (q (w 0x3f418246858b02 0x13ac6d0853313a6 0x16e473d84c91ace 0x1a6626786858d0a) (w 0x14a42998be32029 0x39ec26484e9052a 0x1b8e26785810b72 0x297c73d84e10ddd))) (q (q (w 0x1b8c00a84cf1962 0xc59e44cf8d32 0x7446fd829d14d2 0x35842e38c131dc6) (w 0xbe234cc0110016 0xc7c43781918322 0x2154160869910ce 0x1ac41df80bb002a)) (q (w 0x65442d84cf10d2 0x1a6642b83bd10b2 0x21ba371cee5165d 0x219c2dd905b063e) (w 0x2ec5958d350006 0x541df88550582 0x5ac03480670d62 0x65442d88570d32)))) (q (q (q (w 0x133c43483bd10b2 0x1ba635880148d33 0x34d437446ef964e 0x1bbc431805310ce) (w 0x215458c84ad10ae 0x184031882d10be 0x19404f80b1015e 0x133c4348699010e)) (q (w 0x1961de885910b6 0x546878af910a5 0x19442b80af8d62 0x54358885680cb) (w 0x4140dc86b88d33 0x1ae6032885110b6 0xfec597847d05b9 0x159c13e81d10be2))) (q (q (w 0x4f4593886284fb 0x190449d80410872 0xf3442f882d0f0e 0x1a4c19e88f71cbe) (w 0x19442886cb0da6 0x133c43486990d72 0x16e442d88590706 0x397c166882c8083)) (q (w 0x1042f181d10802 0x21bc13e85b90942 0x1ae442c885b0322 0x19ec26788690d32) (w 0x1e1c71f88848083 0x44408281991392 0x133c4348b610b06 0x104032885110b6))))))) (q (q (q (q (q (q (w 0x193c01583a483a3 0x215c3568a6d10da 0x215a0e8c1d10006 0x1906032827d804e) (w 0x262444241d183a2 0x1014088843910be 0x2d845978b2707fa 0x4140a08863136e)) (q (w 0x1040328851109e 0x12f416e467b827a 0x1a662c18d870006 0x7460e886410cf6) (w 0x7441c88699109d 0x213c1c3886f10b6 0x216c43781d10722 0x16046588a5e83a3))) (q (q (w 0x341c1f8464183a2 0x12f446f8b25025a 0x297c2c086410006 0x22120e8c06503a2) (w 0x29921f8c8570cfa 0x216a320c85f206e 0x21a4032885107e2 0x19042dd81a9099e)) (q (w 0x9f402081d10b72 0x2714431404180ca 0x746371800280cb 0x9f604887330b49) (w 0x1921f8c3b50081 0xff454a8531136e 0x4fc4158a9b0e6e 0x213c437882d10a2)))) (q (q (q (w 0x416c0d481e303b6 0x1040e885bb19be 0x128442f83f110b2 0x40b43a384da80cb) (w 0x194374464188fa 0x2a9c013406590ae 0x14c407f812d0cba 0x2a6c21c83fd0a6a)) (q (w 0x12b4048813f11b6 0x76c427882d10a2 0x16fc38281a903c6 0x21a442f80650b72) (w 0x21640208857099e 0x76e156806587e2 0x1f2c1f8c4eb0dd1 0x215c03281db14ca))) (q (q (w 0x3b82032c85715e6 0x38e400a41db85b2 0x15a42b58a7e899f 0xc9e19384448cbb) (w 0x215a33dcdbf0535 0x218234cc8610d66 0x39e4057c6b3015e 0xc37446b990ae)) (q (w 0x1d433d818f0ddf 0x6a473c88570d72 0x2ba0c7c4890a9a 0x39e442b818f02ae) (w 0xcf430d8a9c815f 0x257c1608003180e 0x17cc43480151d9a 0x22c04186b110c2))))) (q (q (q (q (w 0x215442b8e790d66 0x12242a68e79077e 0xebc1d68e8106f6 0x7241de8153015e) (w 0xd144328e790786 0x34542e3834a815f 0xd843bc88670496 0x1ac443480150582)) (q (w 0x1acc430808b0106 0xefc0a988550706 0x215c057886f077a 0x2be4328e790786) (w 0xc3443084a50749 0x63e05588570d66 0x12ec04c807f1b69 0xfec2028bb2861b))) (q (q (w 0x63c42f434b93ee 0x21941a28e79015e 0x13d40528852815f 0x2966f78533034e) (w 0x38da0c7ca330dd1 0x1dc06888690492 0x21bc18f82b50582 0xc9a202c8670016)) (q (w 0x63c202858d052a 0x54c052809f00ea 0xefc42a8699077a 0x215c057886302b2) (w 0xf0c1a28e790392 0x4122052c8650352 0x39720a9c58b0b0e 0x9c279815302ba)))) (q (q (q (w 0x376c00a402790ae 0x21440138812831f 0x9e052885b0772 0x72641a80911215) (w 0x1016425809112d9 0x1acc46e82531209 0xee445644a582da 0x19ee08b80648b17)) (q (w 0x17ac82a82890b91 0x1ae61da892c8d33 0x38c2343c6870029 0x6cc1e346e98772) (w 0x23cc2dd43c78586 0xd92382c1e30b7e 0x521c2c38505ea 0x28ac00a470f99de))) (q (q (w 0x6a46698a788e4b 0x1d1e0018c068e67 0x5b233dc67b1861 0x1464164474f8d5e) (w 0x29442d4765851e 0x1d9e7eb891e814b 0x199e32d80910ccd 0x21423b4c7c71061)) (q (w 0x1da63b481cb0372 0x1dd62e3846d0d45 0x1a6e65b869b16f9 0x1df625587710b49) (w 0xda20d8c1b10ed5 0x1d8c4b44781866a 0x1e161dc8e108ec7 0x2a3400a47c385b6)))))) (q (q (q (q (q (w 0x1f7e2e38a4c8f8f 0x29ac70b8f291d6d 0x2ec02d47f78f86 0x1ff63fb809d1e52) (w 0x1ff43c282e10dd1 0x1ba63e187f7013a 0x1ba63748ecb0029 0x52279c4f30029)) (q (w 0x1a5400a43018602 0x1a0634080148d2b 0x5233fc67f0029 0x171c00a46838d06) (w 0x1e1650a80148b8f 0x522e4c6690b91 0x1a4400a46778cee 0x1a5e34b80148d23))) (q (q (w 0x52275c4eb0029 0x13c400a44ef89de 0x1406334850089e3 0x5227cc4f90029) (w 0x1a4c00a44f789ee 0x1f0e59380148d27 0x523fbc6691681 0x301c00a47fd96ce)) (q (w 0x20466158014901b 0x521c7c38f0029 0x32dc00a4817987e 0x20b63348ca8904b) (w 0x52427cbdd0029 0x276c00a48539976 0x21865fc801490ab 0x52431c8970029)))) (q (q (q (w 0xcac00a487391ae 0x221e60f80148657 0x52444c6691a49 0x2ccc00a48979a2a) (w 0x8601080149167 0x5246bc6691961 0x33e400a48e3936e 0x23ce3348cea91cf)) (q (w 0x5247dc66919fd 0x27c400a48199032 0x237e46f80149293 0x5243bc8770029) (w 0x378400a415d82ba 0x25c6710801492bf 0x524d5cc550029 0x19a469149b79ac6))) (q (q (w 0x41e3348106938b 0x524e9ce8d0029 0x2a2c00a49db9cd6 0x17162e2801493e3) (w 0x52351c6a30029 0x340400a4a159a06 0x286e72a80149433 0x52512cdd50029)) (q (w 0x375c00a4a2b997e 0x28d66b280149467 0x52520cb610029 0x16400a4a6399ea) (w 0x29b6542801480b3 0x5250fca1f0029 0x23ac00a4815902a 0x2a1669a801491d7))))) (q (q (q (q (w 0x5253bca770029 0x19a43cd4a8b9e62 0x2a365be80148f37 0x23254ecd670029) (w 0xc00a408d8cd2 0x294e52980148007 0x5254fd0430029 0x146400a4aa79fea)) (q (w 0x2aa682480148a33 0x52557caf90029 0x19a41534ab59622 0x1a9633486a4854f) (w 0x521e4c3c90029 0x2a5c00a435f86be 0x2b1e7948014952f 0x52568ce3b0029))) (q (q (w 0xd400a42898512 0x167e2cf8014806b 0x522e8c5d10029 0x19a40af41238246) (w 0x264e334899282bf 0x5227fc66909fd 0x2f9c00a46238c46 0x13f633484fc95a7)) (q (w 0x52149c2930029 0x298400a41018202 0x290e521801494c3 0x524e8c9d10029) (w 0x25ac00a4a4d949a 0xdc61b8801492d7 0x52181c3030029 0x29a400a45598ab2)))) (q (q (q (w 0xb8e171801494d3 0x5218ac3150029 0x11cc00a44218842 0xc8e191801488e7) (w 0x5216ec2dd0029 0xa7c00a4317862e 0x49e0938014853f 0x52242c4850029)) (q (w 0x103c00a429d853a 0xe961d28014881f 0x5217cc2f90029 0xdbc00a419f833e) (w 0xb16162801486df 0x521a8c3510029 0x19a41c344b18962 0x1a163428014870f))) (q (q (w 0x52371c6e30029 0x74400a41918322 0x1906334864083a3 0x52118c2310029) (w 0x1d1c00a415382a6 0x1d1e3b280148cd3 0x523b2c7750029 0x1f7c00a469b8d36)) (q (w 0x1dd67f48994802b 0xd9a3efc4f31595 0x51c2b8838b1642 0x2b5e27a85329597) (w 0x1b622c7c58f100d 0x279c2d8480795f6 0x2b6e26f88f093cf 0xe042b789e706cd)))))))) (q (q (q (q (q (q (w 0x27a432a4367828e 0x19524f3c8af1152 0x73c05744238846 0x27a62548bbc815f) (w 0x245a56ec6b11209 0x7546b74ae18d62 0x46429f8b9895d3 0x11d45308b828233)) (q (w 0x368a23acaa709e6 0x368a530c1b7039e 0x215c43c81c10356 0x73c3b689108357) (w 0x6ac42b83b9120e 0x6dc282891095d7 0x215c0d58aeb1136 0x33441a45058352))) (q (q (w 0x241a066c3b90a0a 0x141441a80cd195a 0xece14583b2819b 0x141630e843f0e01) (w 0x6ae0d581a91e6d 0x20d40d981cb1b45 0x41720d5c8570356 0x10c45a5470191e6)) (q (w 0x159c6c38a7b194e 0x128459485bb1002 0x2bae49285ba91e7 0x215c0d58a611221) (w 0x241c1a38d308357 0x382c66f4a618356 0x28fc4424af783c2 0x444700811a95f3)))) (q (q (q (w 0x29742758a6495f7 0x283c0468c450a62 0x2c16049805295fb 0xa584cd9311d1) (w 0x12f4585ca0f011a 0x16ec2df8d870b06 0x366a587c1d5161b 0x8448a88f30586)) (q (w 0x1ebc48e84b7106a 0x16fc2dd8925122e 0x26ac3228b0f03aa 0x1ebc2dd892516b2) (w 0x215422e464583aa 0x382c218842b0c8a 0x16fc57485bb1b0e 0x1ebc380445d83aa))) (q (q (w 0x75458785bf08ba 0x19161fe882c88bb 0x4ea380c4b71069 0x245c36786cb059a) (w 0x1f2c37288f70a26 0x4ee2dc84a10356 0x1b964e48a9104f9 0x1ebe2f185eb0b99)) (q (w 0x24741dd8d311209 0xb3447489170196 0x31c19e83d106b6 0x1e1c3ff87af0da6) (w 0x241c09d890b0dca 0x16e441a8cdf0942 0x1abc0b684b7070e 0x117444d81ab011a))))) (q (q (q (q (w 0x25c434988f6870f 0x12842ad48f38b8e 0x6446c48cdf123a 0xac6c388f3122a) (w 0x20d41c389050356 0x34122adc917096e 0x2a44487848f0b06 0x24ec3c3813d02a2)) (q (w 0x226c0d583831a6e 0x23ce16684ad08ba 0x23cc48e859705f1 0x23ce25b8835070e) (w 0x241a492c3ab00b1 0x12dc0e488f319be 0x23ce485845d1136 0x5b441085271535))) (q (q (w 0x160c487800302a2 0x72425688f30ace 0x6ac48b855b1216 0x24141c3845d1136) (w 0x31a293c4b7106a 0x3c64723855b847e 0xe1c479c84f0bd6 0xa2475d4ae98a4e)) (q (w 0x2ba442785eb1c8e 0xa293c527070e 0x213c73d4ae98b06 0x149c57e4b0f95d2) (w 0x2c6625b81c89623 0x117444d81ab140e 0x1c0258ecb11120a 0x13cc2b0813d1056)))) (q (q (q (w 0x117444d81ab02da 0x226a380c3870b06 0x1c9c588845d1632 0x2c7448787010a3e) (w 0x242c22e889b0356 0x1e1c53047019622 0x241429387011392 0xe1c5748cde8e03)) (q (w 0x149c3808a0f1622 0x1c9e2938a0c8e03 0xad41668283122d 0x1e1c1e6822706f6) (w 0x281c2d089c9122a 0x16e423a890f02a2 0x242c48281ab068e 0x2c4425b81c9106a))) (q (q (w 0x2294483845d1136 0x1c0448e83870b2e 0xa0e393816d0a4e 0x17c42e38e171d4d) (w 0x46c3338001122a 0x148457484ad02da 0x361c2c88e0b123a 0x117444d81ab0b2e)) (q (w 0x215c41a828306ba 0x2c342dd8387122e 0x2bac6b7890f096e 0x46c51f828c88eb) (w 0xa0c1c38ae90a43 0x7841a38907106a 0x226c25b8afd08ea 0x148444d452788ba)))))) (q (q (q (q (q (w 0x164637287868a43 0x16e447484a106b6 0x149c29081ab0776 0x226c57e83471216) (w 0x12dc41a828308ba 0x148623a81e1120e 0x148423a81e111e5 0x11ec48a4521870e)) (q (w 0x4211890f0c3a 0x23a4360891d04ea 0xeec55c875f00b2 0x1cec1bd83130056) (w 0x22ec0ce8a2d1562 0xd7422e889b0356 0x245c16683870506 0x20d423a81e1120e))) (q (q (w 0x148457e86b7096e 0x20d409d816d0236 0x2dbc23a81e1120e 0x12dc1418afd0776) (w 0x361a09dc45d1136 0x4ee57e813b0056 0x13cc247811b0e61 0x11ee6af8e8b0872)) (q (w 0x1a4411385910c09 0xe1c14181ab18a2 0x11d40f08907059a 0x12b422e889b0392) (w 0x148448b813b1216 0x89a293c4b7106a 0x117444d81ab0b22 0x11d40f08907059a)))) (q (q (q (w 0x245c09d890b095a 0x89e25b88350a42 0x1ffc1e88b4f0b99 0x6ac11386e50f0e) (w 0x241c166845d1136 0x242c256847503c2 0x20d429089170276 0x448e4227896e)) (q (w 0x6ac23d890f0a4e 0x784141835d070e 0x242c256889b0392 0x20d429089170276) (w 0x1174113816d096e 0x16dc01f428388ea 0x1694141873b1b0e 0x242c0e482270236))) (q (q (w 0x241c29089170276 0x12dc41a847503c2 0xfe22e889b0356 0x22a209dc0831f35) (w 0x332113c8131d2a 0x36d429840cd8d62 0x11760948dd28507 0x18a223ac6b10355)) (q (w 0x70c49f41cf839e 0x2902052c0a5039e 0x70e4af818f01fa 0x70c0c7859f1431) (w 0x13cc59a8aa8831f 0x5bc50a89b6839f 0x218c0e7447b8386 0x29020c7c18f08f6))))) (q (q (q (w 0x1a450a88bd01f6 0x73e2798aa70ac2 0x63a23dc4f30f95 0xa7c62f45218b8e) (w 0x2e7c734889b122e 0x20a4413873f1472 0x159c0d586db19b6 0x11ec4858a410222)) (q (w 0x21e41c58b2f1222 0x102c4fa891d1a1a 0x241a14fc1cf11c6 0x7444d83b90d4e) (w 0x1a0c20782f11236 0x24141c5829f0d12 0x6ac48488bb1226 0x174c520856709e6))) (q (q (w 0x2cbc4888d0d10f2 0x63c20589f5123a 0xa320c7c1cf11c6 0x22f461384391312) (w 0x63c1de85791136 0x285427981ab0a42 0x290408888e307fa 0x36640c7c47b1216)) (w 0x39f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,995415378846400626),(4,1425454),(7,98967590600839),(9,98967590600843),(10,136904969724018),(11,356564514194065579107261063184),(13,1188999232510689289),(14,2535548817783202240660741470543901),(16,129758144315506),(19,1008926727482908696),(20,127242025229758921382625287),(21,136904298848457),(22,827035228701664509740657795086),(23,132505111437510),(24,13356040329),(26,66801232139968733515202674),(27,15167774855),(31,15100780598),(32,123709488103448),(34,11806208973589243486237),(37,309514329630138465305336471574),(39,127557778612359),(40,14362820694),(41,264946674421302480245042307086),(44,1139547609687883890),(45,12953460790),(46,14508844018487257410486286),(50,15101255704),(55,29319845686888028321480733),(56,9887873682463994781706),(59,6494033124651959435403),(60,936862535705043083),(61,76472122120488911333630093),(64,14362591383),(65,16173719607),(66,37222603128312774286405201633557430408),(68,309517350985362219609727647761),(69,16644300855),(70,2031731),(74,136901546606646),(76,113813212414094),(82,123158188490785),(84,114363102011527),(87,1008859648952377377),(91,139104932528309),(92,747788327911460538984306098190),(93,16643448862),(94,111225787599529900205940815),(95,4888575735318684794046332956573725),(98,72544293924475519219761333),(99,136904768487592),(100,8855279414832968810608),(101,139104932995241),(102,16979484705),(106,8154384215269987958920),(108,326708294157513406181957256344753058005006),(112,123709823656081),(117,155186539079191546771280519075977541050402),(119,1080984870673580113),(120,127242468005662085500534803),(122,123314123386405014953541657),(123,58034269075629479643316253),(128,1139547605325471858),(130,105563720744993),(131,121510196109427),(133,9298240005718076661856),(140,240186664709775253519741476889),(141,14362591255),(145,1121528813467312242),(147,74961555222847426533671026),(151,4612203982417885093917),(153,4464548965583463874585),(156,118480560173484765193240647),(157,136355616604215),(166,117570471193471488694116358),(169,995415928601813106),(173,37781108803955435071840278),(174,990912325082046578),(175,9335038907277064642675),(178,86441110935733452277014553),(179,8080538682834816122944),(180,1017931177355690118),(182,1753174),(186,86447051251231685653946400),(187,837722860897443871),(191,37782510941182860168790047),(192,3579082724901046706193),(194,75264634791069379107094560),(195,123709018071185),(199,120410952581174),(200,139104932864114),(201,12987016787981637378080),(207,1121514519010951282),(213,442401),(214,2398346975798534291481),(215,9298212941231439978587),(216,309519165923789306921090277405),(225,1017933926738903154),(226,123708548309137),(227,1008893188419747873),(228,927820691699654671),(230,123158188392481),(231,986350994181054487),(232,8302030246898474532978),(235,7674777888649368551563),(237,1085495067438080145),(238,827030392371196752716760342542),(243,123708950970525),(247,34458075608697675058839570),(248,2973983),(249,91819019944070),(250,94018043199622),(251,98416425255046),(252,124804368777350),(256,623994323613861535828511416337),(257,9150593972440189042721),(258,14905419600110310195234),(259,92918531571846),(260,827016490425324027076103684110),(261,99515601338502),(265,23757471843),(268,14020088509750529499165),(269,1324087979945549830),(270,15200626076826045120544),(273,95668787273862),(274,124258304254087),(275,123155906789409),(278,1621353596187115559),(279,64475265903537215234865257122017591328),(280,9187446934790850691186),(281,36271648728984866989113378),(291,1080969475833340078),(292,15637487750),(300,10994520702001000833034),(301,262473513392659557448776220682),(302,1139547609620979900),(303,13577312602188029632529),(304,195614173281016867888986054670),(305,1139539913509134509),(306,1085497818096672980),(309,6862999541770848927915),(310,1053944579064430763),(311,1053937981860438154),(313,309519165923766794971609792538),(315,8855491120847081283680),(317,2312459641490674747247342876098591),(318,827030392371196752716760342545),(321,64987511373633969307369612),(324,1121523863517569138),(327,136905372598445),(328,544755278406032920444406988938),(329,1139547609687761010),(330,1139531116678127770),(331,8634058098081557733406),(333,716158662482206859),(334,559613884382768675350587162738),(339,75264524664628514315952243),(341,86745039536134485736423450),(342,14430109903),(348,1121528812528042168),(350,12322785372643577421855),(354,1121528812796248178),(356,1121528810447405224),(363,309512515282083773737479692314),(366,995415378846417010),(369,1085489020862652530),(371,968390482010374286),(373,279801350429790208583092281358),(374,932325396946477086),(375,117570471175457090184601610),(377,11585118260682304167978),(379,1139543212782420168),(380,139104932823154),(382,136905372598441),(383,1139547611097325760),(384,99517816004722),(385,1017931725836279922),(386,102266662445202),(387,12986944727088460570656),(388,127558516875438),(390,7637875372410832822414),(391,240188176272882659873069162527),(392,1116958681976791063),(394,76473745587108479151587442),(395,129203019341938),(396,517249969341432039186687935647780430217282),(397,128150416794022560659816468),(399,37782879758955350617096239),(401,1058464123422064754),(403,544757696257681158551681245323),(404,106390084321065885076414496),(405,1139540462795399282),(406,279803768576604378913216659487),(411,86441553675610017862246425),(413,1085491220019667089),(418,123154966519841),(419,16644571193),(421,7933054828629254725777),(423,132504641462417),(424,8375808215993789177970),(428,16644571321),(429,11806208971939372072977),(431,1139547610090717298),(432,37783101309056312618377276),(433,792357796324364807038459904032),(435,240187873635531824351873859613),(438,986404880519405710),(439,8338896712343852466290),(440,139104932405362),(442,1753143),(443,136905372827856),(450,11585073224685896048666),(451,123705595158582),(452,14020088509751536082989),(454,139104932995150),(455,9335133493865563725938),(458,1013430876330533009),(460,10551803340134145040398),(462,136129065463146919049809389030130734678022),(463,1139535512979595432),(465,67706967192906584519057504),(466,968387732761067634),(468,1121530462869315794),(473,9298023808194401697969),(482,284361177655804617240852458975203837999482091549876258),(483,34153888587224431340994577),(484,616562451916671906465533198450),(485,9187564039927309656240),(490,98968060395688),(492,282280555275775397087943393298),(495,344407132494860755771806241352043730370721),(504,118211795902519),(505,279803768576604364068803043350),(511,16617114724944771795730637837180223498),(512,309519165813032273038830600224),(513,1468220762355195910),(514,9150512881256066441231),(516,5903674262249538740366),(518,116010960453811),(519,75264635327069211141005426),(520,118211392749703),(528,544759813907214513786699530354),(529,7464223873909382364845528995692578),(532,9335174029561348718773),(535,16711737481),(537,12322825909438941618190),(538,1080969473349263407),(544,57491443542417847953778846112267059206),(545,123708548587665),(546,8117283551094550700171),(547,817074581993870206836018864138),(549,71032730763038616022532234),(558,8265109706363072757856),(565,71946493676246668789299004826024402958),(566,72846451650959024357851345),(567,118211594313886),(568,8377647825138995449960361045000223),(569,1139527816330846322),(570,942113),(571,995415378242396298),(578,9187446938089654124658),(579,1053963273782313099),(594,1053959973031501867),(595,8276094665860160089353458796740640),(600,1049456924771377266),(603,15100780689),(615,129205905178738),(617,132504641470609),(622,4612122915974116933661),(624,139104932995285),(627,12470512451469814947858),(629,118211795902578),(631,120410819158130),(632,117112149532786),(633,120410953375858),(635,118211661160562),(636,120410684416114),(638,8080637785666051260531),(639,1103501769634365555),(640,981902380672106611),(641,36574175444396339576037408),(642,309519165923762285324668370958),(643,7707909931336695836263705259753531),(645,8892389113699075989684),(646,1116998271308333089),(647,8043618172539943247899),(652,136905372377202),(653,9298280541963685331113),(657,7464550728467797665528642026471471),(660,990912328639283339),(668,37782879876059936313393181),(669,123314123386405015691821122),(670,12765583798204147130397),(672,9298212975317508284491),(677,2434136767347830231678982132613144),(684,623995533130323776481479319666),(685,1121523863450493105),(687,70730278001249820706267283),(698,76171219020332286338302129),(700,8634062628076712550547),(706,1139539913039519931),(709,128655813328926),(711,37782326473739374294351901),(713,1139534414541709485),(714,896306371543924372040243961903),(716,792349332072929257728221052976),(717,86446239720617418101612566),(720,557105359801759038414996586510),(721,12987016787981636993041),(722,10551893412126692392977),(724,20771479611373918284407259527203119136),(725,1085495067505336465),(726,279803768724232379098615513114),(730,2398324453952106733582),(734,132506252435616),(736,86871553228939),(738,9298276030114096889970),(739,15772442738),(740,15705333875),(741,8855419053355559501905),(744,623997044324487260621021257842),(748,1044959372726902990),(749,9777071615334374522886),(750,9335137985368885264541),(754,542281209391555010140188172302),(755,716158662817660982),(756,1621361843598065704),(758,309519165923793816569373777949),(762,1117024664621220021),(763,37781108803955435071840270),(773,29319698112943135964528654),(775,34155733468823776454246414),(776,1058470170803470504),(777,1139539913509404845),(778,8670987641972487217325),(785,1121513419298103410),(789,76473450479738995382894798),(790,307042076882487431396084695084),(791,307042983687456028022492430370),(797,11806632341641634447392),(799,105562780213279),(800,5050914270538354700687120524247155),(802,981902930494775367),(803,132505379938449),(807,118211392692362),(809,9187564040476729917613),(813,10551893411576533925905),(814,117269494288334069109948482),(816,1058459725174530187),(820,76473745632143375913828466),(821,747788326361744865268194467854),(824,940939013525403965817992208413),(826,837701420219359255),(827,134705409843314),(828,12765556771658043711519),(829,123698749366295),(830,34155069282441135797829663),(831,134155586912370),(832,134155586650226),(833,134154512908402),(834,1139543211977138290),(835,124258908258418),(837,896344759624742151614636867626),(838,124258706907271),(839,74957828327451663943327770),(840,139104933027954),(841,136905641074802),(842,136905640812658),(843,139104664330354),(844,76171514199766511373426862),(845,9298276035063912505458),(848,96718677764131256539545629),(849,8671014667418609451122),(850,1135044011469987955),(851,37783396411922745173442592),(858,1837534626315943990),(860,128655813328954),(862,1085485721589457035),(864,11142342353119804121105),(866,136902486646953),(867,1020099166546597742856454406176),(868,11585037196439035723823),(878,7933045794488676597790),(880,139104932995265),(881,8302030249097900466290),(882,124829523335493560442282001),(884,927847637989056527),(887,995415378846400567),(888,14351864145614343323654),(889,9335151504415446753448),(890,14499438098204019736582),(891,8855491084563197567006),(892,14315123789751604543522),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(897,279807093454649707523289243680),(898,139103321989265),(899,3547451),(900,7932964730244871307328),(901,14499591230488700059682),(902,114363102060679),(903,8707921670214006718578),(904,2203913),(905,139104932823221),(906,792352958149339777467081490464),(907,16644276252),(908,3318029),(909,3350797),(910,12323321301549594304543),(911,3514641),(912,3547409),(913,616568195162869804197345689739),(914,1139547609016713330),(915,1013412181276549174),(916,76473745668177119258583212),(917,129203219914782),(918,124259244040366),(919,3416349),(921,72846045642424524180013089),(922,3023135),(926,3514655),(927,3547423),(928,1067469673812541582),(929,14499591248083033849922),(930,1765477032278016054),(931,1121528812326420594),(932,3187015),(933,990912328437547147),(934,3186983),(935,1753203),(937,3350823),(938,1288112508703596558),(939,3350827),(940,3219811),(941,76169447804081806064082959),(943,3481903),(945,8855364976076176875535),(946,4888642614308637798524751638495346),(947,5111761502069282085085691826634816),(948,86871082803233),(949,309519165923789306921090285597),(950,139103321694353),(951,38884462676264130927647717288361721888),(952,1292586425543950368),(953,8855419042361449373723),(954,9150593986731289845789),(955,13356465095208189386826),(956,37781330205429361757511722),(958,29319845682366284872990737),(959,124259243778183),(960,11584821020907001929754),(961,3350845),(962,842271545871089778),(965,139103321710737),(968,3547457),(969,86441553765684210439553055),(970,111234162421339913628229664),(971,130306826453197),(972,14942313105852063088706),(973,98967590600819),(974,1080944184179867760),(975,15052993570294320398402),(976,702641815480746012),(978,1121511219670540422),(979,454634856505781752285016908601761049657410),(980,986403230782185611),(981,1116972981198831736),(983,111230362932546567190741046),(985,3481935),(986,3514703),(988,1139547611097563361),(989,11806749441829015871520),(990,26296350451642499535708185),(992,2892119),(993,986406529451376754),(994,12802603372845937917984),(995,129758144053362),(997,14430126287),(999,15385147569556775731260),(1003,16712106225),(1004,9298244509318241714379),(1006,950357939344203914),(1007,70730241089747271422132338),(1009,1139543211641249949),(1010,36271648783038509220282407),(1013,27506087995559712257204238),(1014,279803768724178321057532600345),(1015,3416427),(1016,5801323809674264364125649811922976),(1017,1008911873942495263),(1019,1135044010866016371),(1020,9335137998013873062076),(1021,11142342363015744405542),(1022,1017933926604423282),(1026,1139544862318485724),(1027,1418702609883955260),(1030,1139547610761887858),(1031,309519165923789313519502458912),(1032,1139540463198052466),(1034,8338910223695174844530),(1035,1013430327111688306),(1036,9003029041347177382002),(1037,8707921672962785812686),(1038,13392845157603515949088),(1040,27808651527870649867649038),(1041,34156139261156903793066016),(1042,9298276035064046960754),(1045,10551893412126692425745),(1046,981902930495455347),(1049,13577312604387052888081),(1055,199027308986435),(1060,623994324019996184319509495980),(1063,136905372639346),(1065,1139534964968824946),(1066,129208187142258),(1072,76171477279243570774949934),(1073,124259646742642),(1077,1085497266461343889),(1081,124259109585010),(1082,927784407883046935),(1083,986406529787306098),(1089,1012669107979486760398422941730),(1090,1531950),(1091,1121520566459342962),(1092,1135044011470069875),(1095,1058470171138973835),(1098,14362001441),(1099,1121525514261569650),(1100,195614173428586314130256011281),(1112,12987070831177367224352),(1113,1121528814138409074),(1115,1117024664151195814),(1116,96718234826095207838384153),(1118,80273610948662),(1120,837749804301860922),(1121,10551947467966604615705),(1122,864771402066083904),(1124,927821796849270862),(1125,119852807479319),(1126,7564079388915934544008),(1128,981864992377716826),(1129,1008886590141939808),(1130,12322780866295170981919),(1131,119861197480051),(1133,24181431311140196295327758),(1134,15705227370),(1135,968387732828217458),(1137,120410953269362),(1139,777500097263769101223275757627),(1141,139104932946034),(1142,8043708259925788049435),(1144,104576031409769848825667615),(1146,130868618297737561342558240),(1147,123709823811791),(1148,132505379938511),(1149,981902930294153331),(1150,114363102478351),(1151,120960977133715),(1152,86446239720617418101612558),(1153,14430101651),(1158,71032730812567764683939986),(1164,15237492522483032907790),(1170,9335174018563480723570),(1176,6774948801943641015287354764525582),(1181,34155069282443883503108113),(1184,111225787599529898595065903),(1187,41875428490876228158385511650449162254),(1188,9150666053676546179186),(1196,129206643695786),(1205,76473745587108476802629746),(1208,136905574072434),(1210,11142189231282564972561),(1211,8855365002462174257199),(1213,13578425000094364835885),(1214,9298276025712023183453),(1215,9298167939323516395550),(1221,1080987069696835665),(1225,7933032288086968590451),(1230,76473450479738995181469876),(1234,626470506219332373586554446000),(1237,9298240006266491060338),(1240,37781330205429360616488985),(1241,9298140911124588765262),(1243,68312389324379838768627766),(1244,8855364983772758269967),(1245,13024518314303406080032),(1246,27808651491857247890653210),(1247,2398346971400487747601),(1248,12322934001327489499206),(1249,113813011112078),(1250,1135044010866090099),(1251,1135009371148263485),(1252,3383583),(1253,2629919),(1254,1135030266232520905),(1255,792729752825872427),(1256,1139531664151781490),(1257,136905574146162),(1258,10551947470165694996502),(1259,1292568830941724704),(1260,8264979067335235330075),(1261,1017937225139748978),(1262,3383599),(1263,12986944725439260139551),(1264,29319845736439718850330655),(1265,279803768724178316658479456278),(1266,3383611),(1267,911196412728069753011326812190),(1268,34155733468823776722993184),(1269,7464550728467797728579036809797680),(1270,1080981022584717456),(1271,1058466873409683663),(1272,1139547610090455154),(1273,118211460325511),(1274,139103053766856),(1275,116562259992721),(1276,954876934080757899),(1277,7121168378859754864656),(1278,309519165923712734181814820878),(1279,11806425149669892284448),(1280,8855419025868775497821),(1281,2482463),(1282,71335294236808805858263178),(1283,10551947470165694996494),(1284,86441775180659589822799886),(1285,626468692387795519981942587530),(1286,2031703),(1287,2031830),(1288,11142315338119512449038),(1289,8707921672960638042284),(1290,120410952753266),(1291,282280554095039643588122443794),(1293,1139547610761625714),(1294,8855365002463449587776),(1295,8707921650969801506930),(1296,14508844018487257410519054),(1297,10551974489564368805902),(1298,1017931727581429874),(1299,1581102),(1300,1139543212648366288),(1301,1139534962686836850),(1302,19647258394216945615552526),(1303,3121505),(1304,12952387614),(1305,1017928976990093426),(1306,9335174027361318928498),(1307,6973580914923319853086),(1308,3514721),(1309,8855274878243026100282),(1310,1445708812874547232),(1311,2398328957001978265617),(1312,120410952876146),(1313,1121525513388982386),(1314,3121473),(1315,707150362641645626),(1316,3383643),(1317,2892123),(1318,136904365744242),(1319,3416379),(1320,2580767),(1321,1017931727380103282),(1322,1134987379708313724),(1323,539769061058762446553242501160),(1324,1013431426891784399),(1325,139103322103968),(1326,118211460325574),(1327,139103322218696),(1329,1139534963089514610),(1330,123709286916303),(1331,1080987068757049377),(1332,9187537018878160076914),(1333,16644685902),(1334,139104932528242),(1335,14362869824),(1336,14362591262),(1337,3547439),(1338,16913186940),(1339,990912327095312498),(1340,123155906691105),(1341,3416445),(1342,27808651491859996669722653),(1343,14315123807345938333762),(1344,16644292638),(1345,981890277923299383),(1346,129206173646962),(1347,16644571200),(1348,16644833376),(1349,1121525511576952946),(1350,134156190892146),(1351,19647258394225192422604814),(1352,3383631),(1353,981886976972283931),(1354,3416411),(1355,139104932921458),(1356,2744607),(1357,24181431293125797785845777),(1358,1139528917520367730),(1359,8634067138824910782578),(1360,132504440135849),(1361,13577312604387119996975),(1362,1878069771875614780),(1363,990912328974811250),(1364,986406530122874994),(1365,1135044011469906035),(1366,136905372573872),(1367,118208171499634),(1368,19647110820264355939139598),(1369,76171514199766512648708300),(1370,136903359094898),(1371,132505111175335),(1372,3481969),(1373,1135030266030686301),(1374,1139539913106604205),(1375,1135039063399211180),(1376,1080987070167130256),(1377,3383659),(1378,114363101986951),(1379,136902151151730),(1380,70730204160228680669446282),(1381,940939013525403961419945697309),(1382,7084382987553988771984),(1383,37783211921949166198521888),(1384,129208186880114),(1385,1121520566325100658),(1386,1855518784631537696),(1387,120410952876179),(1388,132506251952273),(1389,104579868404599722252656671),(1390,12483190842),(1391,2170465435547780508135207559380998),(1392,16107069552),(1393,11142315338119445266446),(1394,123158188507169),(1395,19647258394225192691040270),(1396,8302030246898272804978),(1397,132506251952285),(1398,13356510121307851415599),(1399,8265127720761850642528),(1400,10551893420373096783894),(1401,16643448856),(1402,19647258443765338347929626),(1403,123708951240861),(1404,6899375048331557519377),(1405,13892829207),(1407,1058466322848465038),(1408,129207784038539),(1409,1139543212648317098),(1410,264946674421302480245042307089),(1411,139104060407989),(1412,3624255518),(1413,136354274689230),(1415,75264524615082321613398130),(1417,132506252443855),(1418,136905372442797),(1419,1139547609218121885),(1421,1080943079768596527),(1428,13577366650333239574576),(1429,118211393175694),(1431,123709890977992),(1432,7084252354570109820987),(1434,120410617782426),(1435,76473561092630749182853276),(1436,128108205932745),(1437,116562259968199),(1441,123709018071191),(1443,105565532881073),(1444,123709823377559),(1448,1292583126337929242),(1451,132506252378321),(1453,139104060407869),(1454,117661905379462),(1455,3023201),(1458,9335151511563212128460),(1460,1058466322915647686),(1461,1013430326775750810),(1462,34156139337730741036646417),(1463,783705503623798799),(1465,3579078226246335963158),(1466,927828388281180175),(1467,27808651491856696322809878),(1469,14027399334),(1471,1292566082363932698),(1474,11806479192865420607517),(1475,1080987619922919581),(1476,9298244509318241820880),(1478,13356005721448725102666),(1479,136905372598448),(1480,12765628834200420999194),(1482,6775032974304806882257801574604814),(1483,32342381650910976496230442),(1485,29319698112917294823981070),(1486,1072082975572320985181528924174),(1487,10551803340134145040406),(1488,64987548258139110620332170),(1489,86871888756769),(1490,62871522110316105037914252),(1492,12765709902292852490266),(1493,1058462474557808840),(1495,8670987639222433071242),(1496,1139539913509396685),(1499,8855364983771751915550),(1501,94904624852840169098043423),(1503,29319698112917294823981078),(1504,13577312604388730871887),(1505,76171071410338254386724999),(1506,12987052816778052313120),(1507,123617277192009961460531234),(1511,103916332540050),(1513,116009685147786),(1514,4612172457219889520669),(1515,309519165923766788373600247825),(1519,4612122915974116999197),(1520,8707921672962785788108),(1521,14430126215),(1524,932356186828890247),(1525,104576695564619044209549341),(1526,37783211917454912755327005),(1527,1085491219147604103),(1530,136904834940982),(1531,15680295474736128606282),(1533,1044959372726878408),(1534,111225344855148633803726895),(1535,1562802403186180128),(1536,9298280541963685699792),(1537,131948912058425),(1538,130307229122760),(1540,15101198369),(1542,65894353303314524758671559),(1544,124806650757288),(1545,16711958697),(1547,1058466873409683661),(1554,3514715),(1558,129758144512075),(1559,123709286867144),(1561,104576695600647841765384221),(1565,24181431311140196295327761),(1566,34155069322960886986653713),(1569,4612208486017445355549),(1570,16644694215),(1571,98967590600871),(1572,27808651527870649867649046),(1575,1292568831210225696),(1576,1139544860908806301),(1577,9298240006267967611082),(1579,76171182131347190535807180),(1580,14428987415),(1583,136345952133174),(1585,136904365957321),(1587,309519165923712737481087778833),(1588,1053944571010342955),(1589,1445724207648178236),(1591,981843547941068854),(1592,76473745650166570851860680),(1593,120960977551387),(1594,1022604971449958754996294475818),(1595,9335174027361318961352),(1596,1062960574143217718),(1597,9187564040476729917640),(1598,14429634643),(1599,16711065657),(1600,34155991687204313848217632),(1603,1139543212648267957),(1604,66498742345067554189582476),(1606,14429085767),(1610,29319808829428677921341469),(1614,139103053611165),(1615,121510196502728),(1616,2744641),(1618,11806353092076122865689),(1621,132506319511753),(1623,1558361475721682970),(1625,136904366022857),(1632,76473450488742895968469198),(1633,1058466873409265803),(1634,1058466873409249419),(1635,616566981956874076480680189984),(1647,123709823656093),(1651,13614206068893428342816),(1652,15168250022),(1654,34156139369260888915304480),(1656,14429634695),(1657,29319845686869884500394006),(1659,1058459725174284427),(1661,136904835760332),(1666,120960977158219),(1670,121510733349021),(1671,14429708423),(1672,127558516850856),(1675,14430052502),(1678,1085496717980852429),(1684,940931153109499728499986358304),(1685,309514329630138468605683433504),(1686,136905372745902),(1687,3579078221848289452046),(1688,11806479192865622130720),(1691,11806479192865622065184),(1695,9187523508080150651054),(1696,4564002723181297032928555589623839),(1701,1139539913106366621),(1703,1139547611097555113),(1705,616531922665428433212449357856),(1706,1012654900665982928595003260938),(1707,123615100291544634567647238),(1709,11806479192865420779552),(1710,114859759342597481028821024),(1711,990912328102273181),(1717,986399382491603098),(1719,123709756276893),(1720,12765561280206480253002),(1722,1058470171206344843),(1723,114363102478537),(1724,139104932765880),(1726,123616834470152191827386402),(1727,10551929453568162258958),(1728,117269494144196338226946082),(1730,122407096840658888262115334),(1731,123709890822301),(1735,98967590600758),(1736,136903225057464),(1740,14361550871),(1742,932356186829086859),(1744,139102986346675),(1746,120960977551507),(1747,1139544860908757149),(1748,12952453150),(1749,127558516859049),(1750,1589821252104241226),(1751,29319845736440270149992480),(1752,8855148803289835233310),(1755,8597119583838905966732),(1759,14362534027),(1760,5866708692315268587574),(1762,10551947455322220896270),(1764,15200680128819680116784),(1767,118210788909194),(1768,8265082710607321956496),(1777,8043748777478558138458),(1778,124258102919302),(1780,11806208973588706598929),(1781,86869069873182),(1784,124259244040358),(1785,5387070839943407804471),(1786,986402131404865678),(1787,118211728736455),(1789,1017931727178678406),(1792,14430101654),(1793,19647258394225192691089440),(1795,127557778923686),(1796,136905372745894),(1798,23878683284360327426474001),(1799,129207784546474),(1800,927828394320977935),(1803,16711688361),(1804,12987070831177165439005),(1806,1085496717980573866),(1807,14631485530),(1809,12322934001327489499150),(1811,1121530461661241528),(1812,7600923336362504347663),(1813,1008905284121591904),(1814,837768498281513018),(1816,810742502202261534),(1822,995415378779332754),(1823,11806425149670160719904),(1824,1062978719373934731),(1825,279807093454708262015361998880),(1826,869295894763380881),(1827,1085495068646342832),(1829,1139543212648366256),(1831,12322906976431257542726),(1832,12322906976431257542670),(1838,118211594141842),(1839,123709286916241),(1840,136904768766139),(1842,1008923428546789520),(1844,12987016787981905813536),(1848,136905372827824),(1851,1139547610761617589),(1854,10604142622),(1856,98967590600728),(1857,1139547610761887925),(1859,12765628834750780792858),(1860,104576695564622343550132250),(1863,9298140877039728304144),(1864,13355929156955920621615),(1865,9298140884736309698590),(1866,86871888371745),(1869,8855419025868774957083),(1871,136904365695145),(1873,1013423729169260689),(1874,1117024664621293736),(1875,127558516957352),(1876,7121294485151041167390),(1879,8892344068353730928655),(1880,9187347845151808798750),(1881,129203220398110),(1882,8634058125027780444298),(1886,1080977166776803382),(1888,129758144315435),(1892,1121528813534429352),(1895,8265123242997524987979),(1896,1121528813534380079),(1911,11806208974138932191257),(1913,23878056036510077672480790),(1914,19647110815760756311769105),(1916,8855301948225745174700),(1917,309517351944682983435171766286),(1921,5801308950768048777645503533146144),(1924,118479157797546218477649944),(1925,123315045737123898500644930),(1926,1058470171944280203),(1927,136904768487561),(1932,16712081592),(1933,792357796324418850233786949664),(1935,1058466873409659027),(1936,212947450041573385342862573574),(1939,1058466322915647623),(1942,123708950970513),(1943,123709286514833),(1947,123705796829329),(1948,134702188298408),(1952,66498483964537087903039633),(1954,132505111232681),(1955,118477903405421912725274630),(1959,8855491110951476633678),(1963,9298212975316300472413),(1966,616566986052623280678301663376),(1967,9335110971468507898056),(1970,1139547611097333965),(1974,98967926169768),(1976,32342344752912628957028366),(1983,16644784218),(1986,9150666048726998777990),(1990,8855491099955487432747),(1991,16913465468),(1994,10551974491763392094230),(1995,15771877406),(1996,136351924568119),(1997,16644522042),(1998,1080950782457413665),(1999,1080969471202172961),(2001,16644964464),(2003,9298240005716868702286),(2004,9150566947541339070491),(2006,9298140900131283918875),(2008,940910601039015841510602686524),(2009,56826155070416369027793036),(2012,708167595791243854139286085654),(2015,9298212957725321977899),(2017,1058470170803527819),(2020,1135039612953567401),(2024,8670987639219748421766),(2025,1080981565830078553),(2027,5111761502069282085085689812615227),(2033,8043618171438351753274),(2038,9297870667660967288857),(2040,37783101309046414865981457),(2043,11584825526706189361181),(2049,279806791223248854758038175773),(2050,981871590654828571),(2054,9298240006262598221958),(2061,1085484072322023622),(2062,1302574),(2063,7084401006901038776476),(2066,856725236946700783730016108570),(2067,47153494035810483368894497),(2071,990912328303599755),(2072,118211392651398),(2076,4746628607068398116246439974912134),(2078,13355924648406880313391),(2080,85771571175457),(2086,777497073694557694128294322202),(2090,9298280541963685740718),(2095,1017931727178555526),(2098,3772884750793626197420324711481376),(2099,1414215499172503602),(2101,5111761487557965824537955056091168),(2102,1058470171273437386),(2106,1134975279509528599),(2113,16644915306),(2121,981871586695659553),(2132,1053947873035296801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2312146c2d91559 0xc94164429fa04e 0xb44192cf190fae 0x32c063447b85aa) (w 0x149e4be89948a43 0x252a2c8caab18f5 0x34a22cfc9c71662 0x39a22dbc791103e)) (q (w 0x36b42d845cd8ace 0x1af44fc901a8c0b 0x199e0a88b508c53 0x1af642088371f72) (w 0x1c064c98b7b0749 0xfea333c66713a9 0x2642e48b7b09de 0xcc2f08aff0e1a))) (q (q (w 0x17c034818a8bc3 0x2604333892880bf 0x167c4e3891e80d3 0x210c74785b08317) (w 0x128421c86048b3f 0xcc01d870d093e 0x133a398c56d0c0b 0x4b4040852f0072)) (q (w 0x143c679481381fe 0xa4455d8e7d00d2 0xeec0b983b703d2 0x2c53c84df0222) (w 0x13fc4028439025a 0x3a4c302417381fe 0x24d2148c8a9114e 0x243a302c7eb0e62)))) (q (q (q (w 0x23c30287eb8d62 0x10e408880690d7a 0xa442978033093e 0x20407f812d14f2) (w 0x2a0c77a406989be 0x18164878841127a 0x23c15f83431561 0x2474426894b011f)) (q (w 0x23c49f46bd90de 0x1cc4488884310ca 0x1a41da86050d7a 0x20140b980090522) (w 0x27cc24f84a11582 0x4440968a790066 0xfe407f84ff09be 0x204c41685110a2a))) (q (q (w 0x2472034c0810a5e 0x5ce398808f8d62 0x5cc148c6b11221 0x4b440984df0fd6) (w 0x1824373417381fe 0xcc24f81731be2 0x144407f84ff025a 0x2042978813105a)) (q (w 0x5dc44e417397a6 0x204c23a817282ef 0x204297806919ee 0x6746d889e680d3) (w 0x1f6c3ea873f1572 0x16340e380d90b62 0x854111820d157e 0x185c5bd85670c36))))) (q (q (q (q (w 0x18c3d480090ac6 0x21c22a866100c2 0x3665b484a115fe 0x3640fa81f90c31) (w 0x2da4019901b13ee 0x1a42748aff08aa 0x20429780ff0222 0x3665e98df080d3)) (q (w 0x20403484f30b92 0x5cc6ce872c82e7 0x20427985c90a5e 0x115c06c417380d2) (w 0x20427985c902e6 0x2dec17340d980d2 0x14bc52e8bd30c9e 0x2634333893482e7))) (q (q (w 0xb9e07f85c0838f 0x3fc2318be90259 0x364297882d07f2 0x3fc2e080690102) (w 0x36647c870c80d3 0x1a427582e702e5 0xcc09640698102 0x1ac401f417381fe)) (q (w 0xb9e26283db03ca 0x16ec17386cf0119 0x299464f84eb0a26 0x5cc24e849f097a) (w 0x1a603480810a5e 0x20653285111692 0x2060408b4300d1 0x251448f876b1295)))) (q (q (q (w 0x5ce43e893f1286 0xb9e2d987c10a59 0x2041edc6b31221 0x265c3bb8cb2897b) (w 0x159c27582f907f6 0x2b0c2a886b10116 0x137c31d87871492 0x144e1f8862889ff)) (q (w 0x26044c784ff1322 0x117422b8459089a 0xd0c25e816d0a5e 0x1a4488893f10ca) (w 0x23e2226c4390102 0xfc61ba82ad07e2 0x15b462f838d1239 0x309451c85510b66))) (q (q (w 0x1e3c1ad901c897b 0x12842638835097a 0x2c422b849d121e 0x1224095852f117a) (w 0x10e403480ff09be 0x118c35784ee897b 0x2d401d80d90132 0x12f40b681311b7e)) (q (w 0x113403480ff07e2 0xec04c82b881b3 0x1a407f8131016a 0x1c8c6f988bc8573) (w 0xae4095852f0d9e 0x3fc06c833d068e 0x144c38440d980d2 0x36448380690a5e)))))) (q (q (q (q (q (w 0x36606c890706ea 0x4c4280803b099d 0x11645e9845501fe 0x4ac81842b981b2) (w 0x36422c82b907e3 0xfc403440d980d2 0xfc6281891a8573 0x2ec7d18463950e)) (q (w 0x2411182391c4e 0x19dc1d283bf0942 0xab4380905f0b92 0xae422c80b1032a) (w 0x36422680690256 0xe42f08ac881b3 0x4c401d8069016a 0x2d606c8dbf01fe))) (q (q (w 0x2d422a8501099d 0x36409880390076 0x2d603483b901fe 0x36601d852f16b9) (w 0x83c68886590189 0x35d47e18305179e 0x840fa826710e6 0x3161fb8a850b8e)) (q (w 0x2d406c81a5093d 0x1cb444a40b580d2 0x3fc1df81f90d66 0x36605a81ab00d2) (w 0x1a406c812b06e9 0x17a06cc0b50356 0x13041a58c9f0a2a 0x2641dc81cd014a)))) (q (q (q (w 0x36fc297849f093a 0x2c405a81a90102 0x62202fc06901b2 0x12c48e4069824e) (w 0x6ac488890f120a 0x347428540819136 0x36623e8b88816b 0x17c411883db12e5)) (q (w 0x16450d8483152e 0x4c65e383cc824f 0x207c3c383c50f3e 0x5e403941898576) (w 0x1c7c39e80c10336 0x1d8411682a080e7 0x1d0c38d87e700e6 0x173c310861f0f3e))) (q (q (w 0xbac28486550cae 0x176c00d41798586 0x30c0f5802301ca 0x2e74150819d0336) (w 0x202c539873f0e42 0xb0c2d185b102f2 0x1d4419c821a82f3 0x8c072822b0df6)) (q (w 0x6740cd80c303d6 0x29cc39f87210542 0x5e616181790fb6 0x1343b0871f0181) (w 0xb0c12a8a210d82 0x1cc3888042809b 0x195c1408235026a 0x6742d185b10caa))))) (q (q (q (q (w 0x28e43ff80c10186 0x1d844ee871f0e7a 0x1c4403940438586 0x168c2d881350036) (w 0x6e39e8a39033a 0x140c4ff83310fc9 0x202432b83b5126e 0xfbc1f583ed0f1e)) (q (w 0x1c7c00d80c280e7 0x1b04490824f00e6 0xfac0218a110542 0xb0c0bc83ed000e) (w 0x2422003c087009a 0xed449b89ff0666 0x67430382531242 0x27743f7873d0f0e))) (q (q (w 0xfa41f2875d0ec2 0x10e19c89088037 0x10c55883311211 0x2172021c3b5126e) (w 0x10c150404d8b6a 0x6e00d8a111242 0x1cfc0ce811710b9 0xed449b40438fea)) (q (w 0x256a00dc01b0582 0x1ac4356837b1436 0x23543db8791079a 0x18bc435833f129a) (w 0xad415f82bb1076 0x231c1f683e507c6 0x1344ab895d0c36 0x6c12783b5126e)))) (q (q (q (w 0x20fc1f483e50c0e 0x15d2039c5fd0086 0x30682a8e710d32 0x24dc06086ad12b5) (w 0x255c30d8299009a 0x17f4021883f0036 0x380200dc0730daa 0x2482021c7cb00be)) (q (w 0x1ce1da804d8106 0x254a026c3bb0099 0x6c08281bd161e 0xb1445082b5013a) (w 0x24844ad894f077a 0x20c35886ad0d66 0x25340268009126e 0x10c4a7401b80e6))) (q (q (w 0x6e00d80738d66 0x19e2061c6b3129d 0xb1209ac3e707ca 0x256c4a785eb0612) (w 0x1ac435686b30b8e 0x6e026801b12aa 0x6f441d8f3712a5 0x24dc45081050372)) (q (w 0x5e61de804d8352 0x228433e80431299 0x6c4ab8179077a 0x5e6359894f126e) (w 0x23ba0dcc21f099d 0x61c41d417982f2 0x228404989530942 0x235424989c1091a))))))) (q (q (q (q (q (q (w 0x2aa20c3c3e507c6 0x1b9c334832b0b12 0x1ec43f786010c36 0xfa41f28691030e) (w 0xed40bc4187929a 0x171c81e895482f3 0x1fbc09a89510386 0xf8c46a87b1152a)) (q (w 0x6f649083e907ca 0x1ac40de83b91141 0x25720dec8ef02f2 0x5e4490831f030e) (w 0x6c4ab88ef0582 0xfec1258e0e830f 0x171c4ae88870ef2 0x61c4aa88eb112e))) (q (q (w 0x256c0de89370582 0x6c4ab86b10d5a 0x12240bc892111de 0x1cc4a640c38186) (w 0x27044a640738186 0x1f2408887b31c02 0x228402681350cce 0xeec1db83bf1242)) (q (w 0x255c1f383e507c6 0x1acc4a780730036 0x174c54b895c809b 0x1ec43f788e3171a) (w 0x2554021894d1382 0xf8c1dd81c30b8e 0x6c4ab83e907ca 0x2544356895b00e6)))) (q (q (q (w 0x1ac4359894f009a 0x171c1dd81c2809b 0x29a423c83fa8187 0x2a2c44b881b170e) (w 0x15c44aa887f0b8e 0x2a543f78551171a 0x16e4250848d0f62 0xf941f189510006)) (q (w 0x6c4ab83e707d2 0x2574021894d00e6 0x1ac4359894f0322 0x1344a986ad12b6) (w 0xeec20582308037 0x254c00d881711c6 0x1acc4ad894f009a 0x6e03986b10d5a))) (q (q (w 0x1a9a026c4ef15a5 0xe047fb40738ada 0x113c5d08560826b 0x6e00d890882f3) (w 0x2b1453286931d49 0x1f1c707863508be 0xc841b983d50c22 0x8f433f86871466)) (q (w 0xdc006800b10aa 0x252201bc4cf0b8e 0x21cc4ed8ab508da 0x61e42a85c707ee) (w 0x3e3c7bf8bed0e2d 0x77c3448eb3150e 0x287c1748681077a 0x19943ee828507ba))))) (q (q (q (q (w 0x383c26485bb04ca 0xc19183fb1292 0x137c0c384fb0086 0x171c42a823d006e) (w 0x133c110800b001a 0x29a43498c2e837b 0x171c0de89710be2 0x6f62678855047a)) (q (w 0x184c4a48c87188d 0x13ec02180030646 0x6f44758037030e 0x8f42e3800b001a) (w 0x2ce201bc4cf10aa 0x383c02183fb0006 0x133c1dd82af144a 0xdc2e38de510aa))) (q (q (w 0x8862788ad2837b 0x1274532846d1d4a 0x8ae11e81f308be 0x44519818709f5) (w 0xac45428e0f0456 0x215426783bb055e 0x6f401b85c71bca 0x61e36f85b8806f)) (q (w 0x28cc0c38e611049 0x117c40c801109f6 0x101c215842d0816 0x383c54287c707f6) (w 0x274a0dec0370b8e 0x1a8a115c1bd0d26 0x17ec01e81f308b2 0x171c325820d116e)))) (q (q (q (w 0xf45898c0c807b 0x2a143e384f109d6 0x218c1fb80371c1e 0xf611585c7037a) (w 0x1cec3d988d514d5 0x6a47598eaf033a 0x16ec1de85b90222 0x105c51988610a66)) (q (w 0x3ce45e185ef1b56 0x1f1c1fe8e1d1626 0xdc7078a850872 0x6f4439886307ee) (w 0xf434d85c70cfe 0x3a9c51942358456 0x8d4325820d0bf6 0x6f41fb8e0f0f8e))) (q (q (w 0xf601e822b0b8e 0x4422f849513b5 0xdc7078a85007a 0xec201ec5c7037a) (w 0xf5c1b58495170e 0x1bac6d085b90b76 0xf458186390d2e 0x2a140de887310c6)) (q (w 0xf601b85c70f8e 0x1db40f18697166d 0x368421584db07f6 0x20620dec5b90b76) (w 0x6f443186df0006 0x2a3427880c4837b 0x101c1fd8a5f0d2e 0x171c1b981bd0826)))))) (q (q (q (q (q (w 0x18dc318803d0c1a 0x2cec0c340c5806e 0x18dc062868110e6 0x206a062c0370b8e) (w 0x1c3c2dc418794ca 0x6f42038baa837b 0x20440108187830e 0x31601b85c7018a)) (q (w 0x8401b85c7030d 0x2f8424a85b8830f 0x840c383f910c6 0x276a0c3c0370b8e) (w 0xdcc51241bd8b8e 0x26ac58981bd0eca 0xfdc1fc887310c6 0x61c30680c50b8e))) (q (q (w 0x83c68841bd807a 0x61a115c3050b8e 0x344211ac1bd180a 0x26ac7238237054a) (w 0x171c1fa8ce9085a 0x61c30680c5006e 0xde11a81bd007a 0xf61fd85f1018d)) (q (w 0x31604b814f0335 0x44e00d81131aa9 0xbe20a7ce5f0b71 0x15c79041878006) (w 0x2e6c0728025083e 0x27419683f30c1e 0x662012c01b0952 0x275c0cd4057989e)))) (q (q (q (w 0x11548368f26837b 0x113c1fd423598ae 0x5944e58eee847b 0x2a445ca41b5836a) (w 0xfea132c09d1392 0x36940b8428189d2 0x13dc0fa41718ac6 0xab65bf8198854b)) (q (w 0x216c41c81b3113d 0x12dc42642b18ed2 0x3fb40db81b3132e 0x72c1ad41b3916a) (w 0xae668b83fa8397 0x1ac2998cf10549 0xae431b80211c1e 0x2092152c5c710a6))) (q (q (w 0x171c00884f706de 0xc142fa822a85d7 0x17141078f848457 0xfd470782670456) (w 0x171c51984eb0572 0x8ae67882eb201a 0xae615c84eb0a65 0x403423c8fc30455)) (q (w 0xbac15c85c70c66 0x280c480422b99e2 0x1ac11580208613 0x383c67882eb03ea) (w 0x290a035c5c70572 0x171c15c8453149a 0x9aa035c2a500d6 0xc041578223041a))))) (q (q (q (q (w 0xc0c258868715a2 0x33c403581f509ee 0x1ae2e382b91c1e 0x10220fac3bd115d) (w 0x1acc48b422383a6 0x29b44d7422b92f2 0xa963158c8684d7 0xabe2b382f91ead)) (q (w 0xae63db84330b65 0x2e3c190ce650fed 0xcae29f85b28647 0xffa152c2a51339) (w 0x1054267432d8036 0xdae1de812c86b7 0xd6e678803906b5 0xe844a28e9b0359))) (q (q (w 0x3e8a1b7c37b072e 0x2caa1b9c00300b2 0xdbc1b943a59592 0x4ac4578869122e) (w 0x2c20a8033074a 0x2b940ba436f86b6 0xeec25b8009076a 0x196c4618847111a)) (q (w 0x25a44578869122e 0x1d0c6b888b082eb 0x1e8c0db83070ada 0x106c2dc84031322) (w 0x26e446a8e510942 0x1ecc3e883bb0012 0x1cdc39d89c9152a 0x10fc1b789af02ea)))) (q (q (q (w 0x22bc1d289690006 0x444019812b10d2 0x2c4c3851f1336 0xd6c4d184150032) (w 0x13a00cccf10036 0x40c299404f8be6 0x245c07d86b312f2 0x171c481846082eb)) (q (w 0xdbe0e187c3166a 0x1acc4bc89030fbd 0x13e434385c7122e 0x440068ae10f0a) (w 0x2abc4bc437382ea 0xdbc4bc43a58d66 0x2b8427c89170d66 0x5d60ba801106e6))) (q (q (w 0x22bc4468f9d02b5 0x3e54528813486df 0x25a472889a286e7 0xf16094806a8763) (w 0x34c20e5c3430395 0xe921ebc56d147a 0x16ea1d2c9170d62 0x25e42df81e703a2)) (q (w 0x6b21eec9170d66 0x3144375877306f6 0x251443485970d22 0x1dcc4d843e383c2) (w 0xf8c4d783bb125e 0x245c33d8a3f0012 0x21a41d288af02ea 0x77c42381e1128a)))))))) (q (q (q (q (q (q (q (w 0x7841ac833d07ba 0xe0c135435987ba 0x21a41a18af884d7 0x77c42381e1128a) (w 0x22bc1ee89170cf6 0x9ac7d141df874a 0x77c4978773035a 0x21a44a28359122e)) (q (w 0x22bc0ba83dd03c2 0x77e48b86b1074a 0x268c4b48beb135d 0x25e401b80430322) (w 0x1cdc54a86b31f46 0x21a44c389171186 0x664062811284d7 0x77c135888c86b3))) (q (q (w 0x2b840ba83a5115e 0x2a54233855483bf 0x3124679873707b2 0x150c2a3856d0332) (w 0x1c9443489af036e 0x374299811101fa 0xe9445789871336 0x13dc28f81df1322)) (q (w 0x3767d181750456 0xdec1d581ad1289 0x22c42b389af00b2 0x272444687d10b5e) (w 0x6dc08b819916e6 0x245c7d180dd10d2 0xe944578175130e 0x2b7a06ec1df1322)))) (q (q (q (w 0x6c37d426b8036 0xf7600d86fc87b3 0x29fa1f1c01b0f31 0x6c3cf43e58036) (w 0xfa600d874287cf 0x1bd21f5c01b0de1 0x6c18c43ed8036 0xfbe00d87a68633)) (q (w 0x355a1f9c01b1b09 0x6c07543ff8036 0x102600d8f0a81d7 0x7220dc01b0b51) (w 0x6c177401d8036 0x53600d814c85df 0x11aa216c01b0c59 0x6c07a44338036))) (q (q (w 0x113600d847081eb 0x14ea229c01b0a95 0x6c25344618036 0x11ae00d865c88cf) (w 0x6221cec01b0739 0x300c1e6401b8036 0x25142d787db0f22 0xdec1d083971402)) (q (w 0x8ac02180028313 0x26bc0c480590a9a 0x9940fa41898a9a 0x25a20fac009087e) (w 0x268c0fa83978086 0x844d141f58b8e 0x1bda236c439087e 0x99600483bd04ca))))) (q (q (q (q (w 0x11b413282690f8d 0x3f0c4d142658c36 0x1b5a134c439087e 0x137c33f868904ca) (w 0x1e744b482691b5e 0x7d418180190e5a 0x29ec3e8856d0a9a 0x8ac0c488b10fa6)) (q (w 0x174c06341898776 0x171c13741f5841a 0xdec1dd837903ea 0x26bc344856d159e) (w 0x1a1c39286830022 0x245c2378e5d0686 0x21a41da8f9f128a 0x3265f180c90a62))) (q (q (w 0x393c13a801b04b1 0x1ecc5cb8ca507a2 0x1f2452482130f22 0x15443ab87e10f9a) (w 0x119421f80f507c6 0x102c03583fb1346 0x23644cd853507fa 0x15b41a185470a86)) (q (w 0x137c3ce804906d6 0x26bc48b84eb09ee 0x3f4c244800305f2 0x25147cf88690a9a) (w 0x3f4c00c835d076a 0x6e7e983970a9a 0x5d450a836b1481 0x1edc3c881ca83eb)))) (q (q (q (w 0x1284265848d108e 0x10fc1dd80090b72 0xfec4b48003122e 0x1ac20580431346) (w 0x261c1da894510d2 0x13ac29a83fd03ea 0x6c0c441cb8a66 0x14cc1da8a671322)) (q (w 0x3e8c0fa89870396 0x3c6c6508e508397 0xd0c0ec81d50ec6 0x25a448b8869025a) (w 0x12844d181a903be 0x261c2dc80370b76 0x3720efc00305f2 0x22bc09680c91d36))) (q (q (w 0x264453381890036 0x247d1801903be 0x25140e580430776 0xef40fa8987076a) (w 0x6e0ca850e8033 0x1df2057c5a7015d 0x1b8417f40c98376 0x4660db811881bb)) (q (w 0x37d20c4c64d0a45 0x101c0eb41bb88ae 0x75e35780508397 0x77e05984571655) (w 0x1abc0fac4ef0c45 0x319c41a422b82da 0x29d4832891684b3 0x5b43598a6f11ba)))))) (q (q (q (q (q (w 0x241412c891c84cb 0x96648b8915120e 0x367411589f704c9 0x2cc0ef849b0942) (w 0x5840b5810508ae 0x1572115c3b702de 0x23e40fa88890d4a 0x2cc24d8d9d0456)) (q (w 0x57c51a422b88ae 0x27d417f8c7108fe 0x2cc24d89c30456 0x57e1db81df08ae) (w 0x21e448e81b11221 0x28320d8c915120a 0x57e0ef816d02be 0x5b40af86af1509))) (q (q (w 0x37d40ef806708ae 0x29e2033c4570166 0x2ce0dd80b10146 0x28c2c18cdf0561) (w 0x2e8c05981bb0162 0x2ce0dd80b10146 0x19c5978a590395 0x57e0dd80b10e96)) (q (w 0x2412003c4b5000d 0x245a0e5c8350402 0x120c6228377000e 0xfec4888835122a) (w 0xd424b84070d66 0x6ec05180670012 0x13f40b6815f0166 0x158c28880430022)))) (q (q (q (w 0x2c453884570aca 0x13f454280430376 0x440dd80630086 0x28d40e5400788ae) (w 0xdb43a088f914ca 0x2450786b303ea 0x5ac0b7816100ce 0x5b424d849f1386)) (q (w 0x1c22b80611656 0x184595816d0d5e 0x3f42003c457000e 0x1c0fc80071e3e) (w 0x13cc2b040359b4a 0x18e0d9886e80c3 0x18c26f8117038d 0xefc29b886f116a))) (q (q (w 0x13cc2a0891d082a 0x10444b784150a6e 0x13cc2a081c680c7 0x2644b7853109be) (w 0x6cc2ef85f10462 0xe445a886f1f1e 0x44409580330076 0x25d2019c35b00c6)) (q (w 0xf8c3f44039857e 0x17ac23d83228077 0x3c9c22a803480c7 0x2662e38a3280cf) (w 0x281a051c4a90bc9 0x3902058c56d0ee2 0x4a456b40b384ce 0xc4c21282328257))))) (q (q (q (q (w 0x1f441e783d10326 0x28bc2d8415f8f0e 0xb947a241b38dae 0x1e0c0fe83928377) (w 0x15b42b580f5073a 0x1d241f241cb822a 0x124424784030876 0x72c2d887d11522)) (q (w 0x4dc1e883cd058e 0x314503819d022a 0x151c2a187910e7e 0x2f020e5c4a91a5e) (w 0xb2c16385e9085a 0x195413f815e83bf 0x1e1c0ef83cf0cae 0x66c20189c9000a))) (q (q (w 0x15b42a787490fce 0xc1c2d883e507d2 0x202c248848f1ca2 0x150c0e587b70fb6) (w 0x1952002c4a90a8e 0x1edc4058e4f085a 0x4dc4ea83928397 0x1cfc1e783d10692)) (q (w 0x66209bc1cb0f22 0x17a40a586570e6a 0x7ec0ff811307ba 0x1e0c3f38403026e) (w 0x11ac07a83e90e92 0x150c2b6856f0ad6 0x26c04b84a90a8e 0x292c2204137800a)))) (q (q (q (w 0x3c439c41cb8b62 0x15b40d940f18212 0x39c4250891d0c36 0x1a2411f82fd0196) (w 0x2fd43eb8f19018e 0x172c2484109922e 0x54448f41b38412 0xfb47a341df927a)) (q (w 0x31450389d50136 0x7ee6a5891483eb 0x7f60db80bb0355 0x35c5d288df05d9) (w 0x7fc0cf89f683ff 0x3ac403e82db0d62 0x29e41da81ab06aa 0x17e41fd41ff8352))) (q (q (w 0x1b3c3698e310d26 0x1a543414201958e 0x8ec70342098602 0x38c417080db1b6e) (w 0xc3417684f70412 0x1ac410084bb00fe 0x29e474a81ff1c8a 0x6dc2d381ab0352)) (q (w 0x27f203fc3b903fa 0x29b445a8deb0dd2 0x1ac445782b51d62 0x3aa41f08733176e) (w 0xed40bb807f0356 0x6a42d38e951462 0xee40fe81b71d62 0x170c63a881e81b7))))))) (q (q (q (q (q (q (w 0x1a240e181530db2 0xd8412986cd2126 0x22b437b85f3115e 0x28dc23a8f970106) (w 0x36c17083e106f6 0x228c0d583c31d62 0x28c41da817700fe 0xee42d38a791d2a)) (q (w 0x36e0db81a903fa 0x67c64481530005 0xe9c03e86b102ef 0x3a541da80db0422) (w 0x7f403f83b914f2 0x1fe2d381ab0352 0x3a0206dc475158d 0x36e03f80db1c2e))) (q (q (w 0x5dc64489f705b9 0xed41d3807d033e 0x6a423a80db0422 0x3a542d38a79004e) (w 0x2bcc0d5402780fe 0x9e1dc807f004e 0x1fe44881bf1095 0x36e1f08e450745)) (q (w 0x2e9454b88771399 0x67c4fb8c891b6e 0x38ac03e86b102ee 0x2a2406d835307a6) (w 0x6ac01381a9076a 0x9c70b8a8880fb 0x2a2203ec4b700fa 0x12dc71586b1158e)))) (q (q (q (w 0x6ac03e82e105b6 0x171c6884027804e 0x3cb435881d080fb 0x6a40d585bb0b7e) (w 0x9e1dc8027044e 0x361c2c188fb0b7d 0x2e8c57b81a915d2 0x16ec1dc802714f2)) (q (w 0x6a41dc802714f2 0x36e2288d6a804f 0x410441c81bf10f9 0x41425b82b082ef) (w 0x74601381bf95ca 0x1aa403f41fd9a1e 0x29643718e5f0c82 0x16ec2df857d0b7a))) (q (q (w 0x1fe5b580650352 0x59c3d081c10081 0x9c03f816b02b2 0x13ca03fc12b03fa) (w 0x18203fc07f08ea 0x2940d586b102a6 0x59e0e8807f004e 0x5ac0ac829f15dd)) (q (w 0x744095807f02ce 0x29203fc1fd004e 0x67c04540a5804e 0x1da0b3c1ab0d62) (w 0x1d4036826d050a 0x1c2203bc157013e 0x7060138de3015e 0x2be46880af1189))))) (q (q (q (q (w 0x7044fb80790695 0x11a03cc07f1c02 0x35e06980d70482 0x35a0ffc157064d) (w 0x3342ce89cd08fa 0x27c03a81ff0006 0x3360fe81a90382 0x1fc0fe8027015d)) (q (w 0x33423a8aaf0536 0x29403f816700f2 0x14cc35884f680f3 0x7f414d88d30356) (w 0xd2a057c0a500f2 0x6940ff86ef061a 0x59c03c80af08ba 0x29403f81a90356))) (q (q (w 0x361a03cc027039a 0x79c2dd800311f6 0x2940bb8064814b 0x6a42df81a9004e) (w 0xc7a057c07900fe 0x1bbc2dd40cd8582 0x1e40d5807f0352 0x1e40578c09098a)) (q (w 0x1fe54c82bc80f3 0x1e401384b70209 0x2be03c80270562 0x35e1d783ad0025) (w 0x1e401380af15c9 0x1e605285be804f 0x9e01383bd03a1 0x23444b58d2b14a9)))) (q (q (q (w 0x82c10382c10952 0x1ac43ce81c30006 0x22f4013808b0106 0x2446481f91182) (w 0x37ec1dc88c5077e 0xefc1de88d303f2 0x11dc7a040a59a1e 0x327450540af88be)) (q (w 0x14c1fd891d122a 0x242c68b82c11a56 0x241448789111b82 0x3e435880af120e) (w 0x9c29984f709da 0xefc00483b9077a 0x21c0aa81d30256 0x29409482230156))) (q (q (w 0xddc17b86a4815f 0x13b404686471a2e 0x2bc1d2853309ee 0x1922052c0a50252) (w 0x198c1828099153a 0x33c107820d011a 0x1334018842f0492 0x1a422240318a62)) (q (w 0x4c063810d011a 0x344172865f05be 0x191c0ab80110062 0x2c04f80750506) (w 0x233403b401383a6 0x3e8c04c8231085e 0x14c4215801115c2 0x74c04f80750506)))))) (q (q (q (q (q (w 0x1b4c0468a9c8063 0x327477c824303fe 0x3ecc1d9828b01ae 0x440e98247060a) (w 0x118a034c07502ae 0x3442178a890116 0x4c215803100d2 0x9c14184a10a62)) (q (w 0x241dc83bd03a6 0x29403a809f077e 0x29ac25485028027 0x22c7d18a871236) (w 0x92478740319512 0x10c42ad8d9080ef 0x1dc06880d300d2 0xef40e980270062))) (q (q (w 0x2c1df80090772 0x4c02f8075013e 0x31a018c0a50536 0x34406982e50cbe) (w 0x2c2c0ff406980ee 0x22c046818f09d6 0x4c02f803100d2 0x27c00583b903a6)) (q (w 0x2e052829b00ea 0x42a443381b70b15 0xc604e85e48027 0x2372034c567090d) (w 0xfdc554408b8086 0x2aa2052c485013f 0x22b2057c6b106a2 0x67c25480af0062)))) (q (q (q (w 0x20c0e184f31346 0x23741da892d0d62 0x22c4b389150026 0x1fb2009c3b70012) (w 0x259c1db8009055e 0x219c48a80130116 0x245404186b88027 0x268c009858a8063)) (q (w 0x4e48a86b10062 0x17c44fa4031a106 0xf3a045c2f9152e 0x171c15240cf86fe) (w 0x6540bf800081a3 0x4e009898e81a7 0x260206bc3d90ea1 0x159c62440f993b2))) (q (q (w 0x5562f581da821b 0xfc4878c3310f1 0x7b40f582a282af 0x3e007816882cf) (w 0x241443c856f13c1 0x1443598e1f1222 0x5de1fa841682d3 0xae20cfc125039d)) (q (w 0x6964e4873f0fa2 0x20d425585a50122 0x14ac30540918d66 0x72425581b78a4a) (w 0x2420e0c125106a 0x1acc48581c9036e 0xe040998856839b 0x1c5c7cd891b0ade))))) (q (q (q (q (w 0x243c09d8a89150e 0x2b6c29941338276 0x11bc54e41cf922a 0x17bc55089a509d6) (w 0x27443f18d8f05aa 0x7462448a0f1616 0x3e3c1c180731511 0x3e6c039ca871236)) (q (w 0x234099819503a2 0x6541e041338276 0x3a2449641338266 0x1aac10141d19252) (w 0x6540998027112a 0x1a1450741339efe 0x1c5c26a80be83b7 0x22401f843f106a))) (q (q (w 0x76c5438f8f2106 0x4ec7cd8151006e 0x18fa05fc133011a 0x4cc05f81a915b2) (w 0x1ac02840bf9efe 0x29aa099c111024a 0x10c50740bf817e 0x283a05fc0bf03b7)) (q (w 0x107c11941e7804e 0xdfc1be8ab904be 0x2a6c49d873b037a 0x212c50382cd095a) (w 0x7b64708151080a 0x195a0fec0bf1f45 0x1b20afc4a902be 0x10e403a82671602)))) (q (q (q (w 0x13dc33387ab121a 0x171c1ad8a5309be 0x3234727406d832a 0x1c5c03689a711e2) (w 0x1cec2b78a950f66 0x2a244ea8cf30e6e 0x1b67cd8151141e 0x1f44727841d0325)) (q (w 0x23c43e48a490f66 0xf7423587bf09ce 0x236c2b4809705de 0x4744d3843f061e) (w 0x2403681330242 0x238448d81ed0cfa 0x2a242548a0d133e 0x1b67cd815114d6))) (q (q (w 0x1b1c02b888307cd 0x15a42b586c30a8a 0x27546798bbf1392 0x3a40f7407582a2) (w 0x1f444788193178a 0x3a639b89c9152a 0x27041be87b30635 0xff407380df1afa)) (q (w 0x14d464081f507ce 0x1aec36185490a8a 0x1d408886ad0d7e 0x12a4187856b0ad2) (w 0x292456d853681bf 0x64c4f487d107fa 0xc3c2b580e901be 0x4440358915087e))))))))) (q (q (q (q (q (q (q (q (w 0x1ab448988bb00ea 0x28347cd84a900da 0x3dfc5448a6b141e 0x2242036c1fd011a) (w 0x1e1c25b8347008a 0xcdc43640459392 0x29ac48d81ed008a 0x37e1c7814e80eb)) (q (w 0x37c48e861d17a9 0x1ab401f883510f2 0x10fc0a88c3d00ea 0x3dfc5358b0b1f36) (w 0x7f403680372106 0x1f1a036c08d017e 0x2d6c1e640758c36 0x2a1c0ed806c817f))) (q (q (w 0x2254355850c80db 0x1b60368195004e 0x37e25185770b61 0x1bfc073c0f508cd) (w 0x35aa074c0df0692 0x57a08eccc502f2 0x1e1c067814f8ffe 0x1b40e18a0e819f)) (q (w 0x242a0bcc08d0b8e 0xc5c04c41ed8d62 0x7d62e387fd09de 0x7f65978a591aed) (w 0x7fe20384c10931 0x5842b080db0501 0x58606b821a81b7 0x1a3a100c13b1235)))) (q (q (q (w 0x24cc448813f0702 0x2f8c3d542079236 0x826279815d090e 0x26d43e983830f9d) (w 0x8242b3858d1cd2 0x26544998a0f040e 0x8044d6896d134e 0x654101808d00da)) (q (w 0xaac0cc420182f2 0x8060ed82008407 0x672103c6ad031d 0x81c50741218242) (w 0x180c2e18680840f 0x9441c486250d12 0x82e0c78a0e8413 0x12fc017420f8276))) (q (q (w 0x81c100402f880e 0x806543806d011a 0x88e2be857f1551 0x89e036808d041d) (w 0x212c022867b0331 0x18421c813d187a 0x3e8c0c78223154e 0x29ac5078f9b040e)) (q (w 0x89c036808d0402 0x2b41b64045950e 0x79c0ed804480db 0x2b62b78a7c808b) (w 0x5440a689830df1 0x79e2248b64829b 0x186c100cc6b0799 0x24545c8890a844f))))) (q (q (q (q (w 0x28c4ca422b921e 0x272c71f4231935a 0x2a5463e85528467 0x3c6211dc56d0e6e) (w 0xa3c5c78063159a 0x247088ae680c7 0x2564153837b0496 0x136415a8dd10ff2)) (q (w 0xa945148e4b11f6 0xc8403142418c62 0x65435780510482 0x191a031c0450bd6) (w 0x90651486cb0d3a 0x90e14781bb0649 0x1a9429981110101 0x14412184a1048f))) (q (q (w 0x9040ca86b10d5e 0x18e03180450bd6 0xa82121c4e107f5 0x7a47088c890612) (w 0x311c58a82d10012 0x120415a82371d06 0x2ab47b2863d08fa 0x654659824307f2)) (q (w 0x7a60228e09042a 0x2e3c78c847b1599 0x8562f585d90ca6 0x2e3c55b82a905d1) (w 0x8540f48321051e 0x18c2e48e090bd6 0xb6476441e9808a 0x191a10acb8f0376)))) (q (q (q (w 0x415211bc21509c2 0x7a411b8b8f05b2 0x90e02280630b92 0x90c25086b1048d) (w 0x17240f482370b22 0x18e022819500c6 0x2f846098635188d 0x542e38ad1016a)) (q (w 0x17ac54b41e98bd6 0x91e17e87468487 0x9f42cf4249808a 0x27245488a391e06) (w 0xf4400487870f1e 0x65416282b508f6 0x14212fcf19067a 0x1dbc121825f039a))) (q (q (w 0x7a40ca82490942 0xf020e6c04500c6 0x1140ca8b8f05b2 0x213c3234249839a) (w 0x11403181cd0492 0x242c37287fe80c7 0x11435887af106a 0x2a6a0e6c6af00a2)) (q (w 0x92641a890b1526 0x75c41683fd0d62 0x262c0e686cb0d3a 0x10ca0e6c04500c6) (w 0x24ea0b3ca7302ce 0x210c4cb89910706 0x97e494896301f2 0x72448780b11209)))))) (q (q (q (q (q (w 0x73412f86b1123a 0x3af20e6c0631316 0x18c148825f8d62 0x9b63588a9284d3) (w 0x35f427282fb01e1 0xf9c1ce83eb06b2 0x72c09b856b08d6 0x142a180970136)) (q (w 0x32740fd40058a8e 0x34bc46d8879087e 0x22ec002885681e3 0x4de28f86b70d62) (w 0x155a0e5c6b11225 0x73c26f85d3185a 0x186c52485330a6a 0x33b435887d10222))) (q (q (w 0x178c09b89df177e 0x2b7413687eb0396 0x1e4406a80be826f 0x277c5cd87db010e) (w 0x215c2e480050c6e 0x31c74f82d3048a 0x1adc358890f1176 0xfec369833d0a3e)) (q (w 0x72c46b86cb0d3a 0x2b8409b8add04da 0x18c02281cd04d2 0x65414883c103da) (w 0xb2c1e8400583ae 0x14cc5248cae817f 0x1442d881110fa2 0x5440bf856d0096)))) (q (q (q (w 0x4de19f814c81ab 0x2b7404780d50fd5 0x18c002829104be 0x23e51d8922800b) (w 0x219206ac6b300a1 0x2444093837b035a 0x61c06a412781f2 0x159c17c41cb920a)) (q (w 0x61c02881cd93c2 0x61c70f41cb8396 0x2ea2093c1270396 0x275424583330f8a) (w 0x12a44d782ab1412 0x291469841cb82a2 0x275409983331f62 0x25bc1c181510556))) (q (q (w 0x172c04781cb1366 0xd0405f41cb9d7a 0x8144bd822e817f 0x35741f983eb0fd2) (w 0x26c090414b8296 0x7440998cf28243 0x31405f81210296 0x1cfc5248ab914f6)) (q (w 0x1f443ea87d30f22 0x24142b685b10fb6 0x22fc49a8923125e 0x1ac48a40bf9256) (w 0x5fc2b6827300a2 0x242c48b81110706 0x5440ca8081123a 0xf5c199804a818b))))) (q (q (q (q (w 0x383c1338a548297 0x221c52983fb09ee 0x12320a8c5c7112e 0x5442a081c7191a) (w 0x19f43d980090066 0x41d40a589d50e76 0x25bc0a58a750296 0x2fc062814b135e)) (q (w 0xce09381cb0d6e 0x23440fb84f70d0d 0x221c1fd8e0f04ce 0x171c44b806b06b6) (w 0x16c45178506817f 0x26c0148802818b 0x53420e84270f2a 0x3bbc19f833108a6))) (q (q (w 0xf9a014c3831a62 0x2ae4090879507fe 0xa43c3878d1392 0x48409b402993be) (w 0x1f6c3c8873f1a62 0x15dc2b982030052 0x208c16582c7018a 0x2405f89850c3a)) (q (w 0x233c02286b70cfa 0x249c1c189871306 0x387c48788cb0a3e 0x72c0198961131a) (w 0x1140318005024e 0x265c16b89108053 0xa4494898101f2 0x160228005024e)))) (q (q (q (w 0x2a443ed873f03b9 0x29242db40298fa2 0x314c2b140338f9a 0x26840b3880a80c7) (w 0x27416084010cae 0x14cc39f8754817f 0x31625484910f6e 0x67204fc3f5013d)) (q (w 0xd92090c1b7034a 0xbc4344813d100e 0x49e343867f0ac2 0xffc196846105cd) (w 0x25c04d8149032e 0x293c1858364826f 0x15c23087371afa 0x238a0a4cbbf0332))) (q (q (w 0x172411b414b87fa 0x14820a6c5eb0482 0x89c73841518bd6 0xe0c19e8689032f) (w 0x247478c87d708f6 0x5441e086b1034b 0x6de56e8045032a 0x71e16686e5019d)) (q (w 0x18e43678183203d 0x97414a84e90a3a 0x27d41fd8c770d3a 0x7e4027879a8307) (w 0x2cc5838da5157a 0x27d40c18637089e 0x18e4059404f8b92 0x1b1434f8dcf188e))))))) (q (q (q (q (q (q (w 0x17c420586cb0bbe 0x13e2e483c1009e 0x2ce5d88cb30305 0x17fc0cc8c591381) (w 0x208c57a89c91522 0x3d478441cb819e 0x2efc17a8d7d0e16 0xb2c09f837300ae)) (q (w 0x81417d83d881eb 0x66c1c281350136 0x1c543c389c913ca 0xacc2eb86d3067a) (w 0x13d445e80490142 0x3d408885330a6a 0x21e409f81cb0596 0x1bb41bd83af050e))) (q (q (w 0x1ec13882cf0c86 0x31c423287130f36 0x3a7c3bf8cb313ea 0x245c0e388351226) (w 0x2cc48a86b71176 0x1ac40228195009e 0x27448c80ce8093 0x245402480090582)) (q (w 0x245c75e804f0166 0x1adc358890b1176 0x369a024c195008a 0x12456e407b8d3e) (w 0x1260eb8005036e 0x145c47f852903f1 0x13a41d4853317c6 0x28467d87f68143)))) (q (q (q (w 0x29c4e782ac8143 0x36c6b581f9027a 0x3fc07a88791a1a 0x14c415a82c70222) (w 0x17542e9906b0a6a 0x119422787f70bc6 0x1adc05083f507f2 0xe0c48b88bb1226)) (q (w 0x20d42e48905123a 0x22ec48b8ebd038e 0x29e35b89051216 0x39a421285730fc9) (w 0xa40128a8f0c4e 0x27405f82c10e06 0x212012c3830a3e 0x2cd40238d0d09ae))) (q (q (w 0x14cc04380fb0ac2 0x3c3480684f50146 0x13a481c4047832a 0x1b62042cd0d07f6) (w 0x1e4453d8d3118fe 0x178c05e880b1002 0xfe430e83830fee 0x11c48a81b1010a)) (q (w 0x29c6598e9f0efe 0x71c41a80250012 0x22ec48e89171d7a 0x1435b890b120a) (w 0x6540228049036e 0x3d72012c1d70d62 0xf043cb8aa7051a 0x13cc2f5848501b2))))) (q (q (q (q (w 0x70c2e3809f0116 0x33cc2b38420808f 0x2cd409e8a4701f6 0x174c20786931552) (w 0x290450a88e30222 0x23c0e184f30a9a 0x2b3c197836e8093 0x103c2b381530d12)) (q (w 0x4440fc85d3090e 0x13cc5208a1511c6 0x26bc1c181750b8e 0x7e2042c1950116) (w 0x4f407d8cf300d2 0x103c3498aa9166a 0x290447181110ba6 0x1a650a85c709e6))) (q (q (w 0x419a042c0850952 0x20a41978b350e0e 0x1a4c36c82011552 0x238c2e9840f0d12) (w 0x29e1c184f31482 0x124042896f1e9e 0x70c04585c7008e 0x940028195031e)) (q (w 0x7040484047808a 0xd3c35185d0810b 0x242a05ec5eb05b2 0x90c05e86b3010a) (w 0x11401281950782 0x522042c04700a2 0x6542b0813d0236 0x1b4205fc8bb1226)))) (q (q (q (w 0x1f6c2f187910f76 0x524292819319da 0x2fc26f8677026e 0x208c2b385730aee) (w 0x171c46e861d101e 0x24741c188bb1226 0x48448289170116 0x2fe4858ebd00a2)) (q (w 0x39a43448aa50fa5 0x158206cc5670ab2 0x29a207aca33062e 0x403411283fb089e) (w 0x7d406c80f509f2 0x24741c189171e1a 0x2fea06cce9f120a 0x33b420485e30832))) (q (q (w 0x52408f852507ba 0x15dc09384df026e 0x203c41185670ae6 0x244c06c88dd0c3a) (w 0x22c48e83831176 0x25c04d8905122e 0x1440908b750012 0x2fc0ca890b1d7a)) (q (w 0x11c02880850d66 0x960228025000a 0x19ec2cd81e100f1 0x30f4070884a808f) (w 0x3dfc21f8fa900f3 0x420c3568a6b1f46 0x23401b80030276 0x9ec5134085941e)))))) (q (q (q (q (q (w 0x241405fc9150137 0x21406cc90f1216 0x2cba042c08d006e 0x3860f185bb0886) (w 0x157409e843900f1 0x3e8c27982230ac2 0x4ec1038a6b141e 0x2341058085011a)) (q (w 0x19bc2c74079810a 0x922042cc430ae2 0x1c143708a5f01de 0x137c1fe8085123a) (w 0x21e448785330a6a 0x24143578051070e 0x9244f6864481eb 0x1b8452f80ef0b72))) (q (q (w 0x29ec338891d0e0a 0x166c39b8a4f152a 0x14446b80f50222 0x243c48288790d5e) (w 0x3d603c86b1070e 0x210442280170eb5 0x5e2488a9b105e 0x56c1b482531115)) (q (w 0x27405c8947066a 0x14c426f83b70012 0xdc2d3801707fa 0x12840ca81910cf6) (w 0x78c66f801b0b72 0x1cdc52780030b76 0x11c39d87b30ebe 0x1e407a86b300a2)))) (q (q (q (w 0x2b2c44040178106 0x25844b780b992ce 0x337c0c88037002e 0x29ec54a8a4f0006) (w 0x1acc02880470e6e 0x21ea00bc07901ea 0x248c496893517d6 0x1cdc54a8017124e)) (q (w 0xc023819119be 0xdc03c86b300a2 0x3d401b80d901ea 0x13cc40b80a4802f) (w 0x92c03a86d8808f 0x67c4b882ad0d12 0x4fc826838b0b8e 0xe6439b8a7b149e))) (q (q (w 0x241443c819516ea 0x46c1e3885680eb 0x23ac41a891718d2 0x1d448e87050dc2) (w 0x11c02886b30e4e 0x1e40ca83b70012 0x2963588075802e 0x236c21c85ff18f1)) (q (w 0x159c30d85b90942 0xab436d86d90496 0x4fc2fb838b0cde 0x3b0206cc38710f2) (w 0x1b0463484390c72 0x1c4c0048c3d0f36 0x1b842c083b7122e 0x20ac39d875f1c2e))))) (q (q (q (q (w 0x21e409f80e1106a 0x124207ac905070e 0x159c35283fd01de 0x44436d85330a6a) (w 0x17dc1c580d90cde 0x1abc02880f5123a 0x1cdc39d8a7b0f66 0x4fc41a81c91056)) (q (w 0x242c482887901c2 0x5c03a80a5070e 0x107452b401780f2 0x8242d985b10a12) (w 0xc147678e51087a 0x123c1fe853109ee 0x172c07c40758922 0x85c03a83691776))) (q (q (w 0x94c57182f3066a 0x1ecc3e889310026 0x293c3f78a7b0ebe 0x27439b873b1392) (w 0x5c1db800915e2 0x379203acac70106 0x171c52983b70a5e 0x1d603a806b06b6)) (q (w 0x1e62d988b10b95 0xc6430d80211e9d 0x10e453d87d10b5e 0x12bc25987371392) (w 0x2754025856d16ee 0x25944b1896f12d2 0x1adc00b807512c2 0xa4c39440218106)))) (q (q (q (w 0x1d6348831500b2 0x1cf43da81b30fe1 0x65404e8ae30ec2 0x44429a83fd144e) (w 0x45c19c885f0026 0x5c04180210266 0x24ba010c00300ea 0xb6c162808f1aa6)) (q (w 0x4c5638e171c5a 0x15b449180c9106e 0xc03a8935124e 0x22047c0171252) (w 0x7a449783b713c6 0x249c2b68923011e 0x24a40018075126a 0x3540108675002e))) (q (q (w 0x420c2f188548043 0x186c72883fd0ca2 0x24376809d057a 0x1ecc38b83b70756) (w 0x1cec29387751572 0x12a47bf819919e6 0x3e8c7d483111512 0x4ec3568a6b1616)) (q (w 0x3af2010c021002e 0x244404084a1048e 0x23c47580be811f 0x2414487890b032a) (w 0xbac1db829c811f 0x2962e3835b00d6 0x3af4004871d1bc9 0x171c05280d1076e)))))))) (q (q (q (q (q (w 0x283c04d803106b6 0x275439d87b3011e 0x2414485890f1222 0x8ec1ac8856811f) (w 0xc35a8075123a 0x2a4c485890f0a3e 0x65408d86b71176 0x8404781111222)) (q (w 0x1ac05f409b802e 0x23c088809b141e 0x2414485890f002e 0x23e35880218042) (w 0x1a942b685ad122d 0x1e4a04dc4df123a 0x3af41db800900fe 0x14d41fe809b0dc2))) (q (q (w 0x1fe485890f0a66 0x12ac2f585ab1069 0x26e48584a11d7a 0x274078807b1b1d) (w 0x15bc43c83b70012 0x26c0408cf30ace 0x14446b807f0222 0x24140468e170d5e)) (q (w 0x2444487890b1526 0x5c0ca8021011e 0x23544fa8d048043 0x37da03dc3fd0816) (w 0x1fe299853509d2 0x20c50784f30461 0x2404e82071f36 0x843588017076e)))) (q (q (q (w 0x23e10f8c468103 0x21a2040c08114d5 0xff40608865018a 0x27c24285370f2e) (w 0x45c02884f30116 0x5c0888133024a 0x841db8009013a 0x3a42052c6b10102)) (q (w 0x2fe494899704ee 0x1247c6878115c5 0x4f406080bf0146 0x171c59a87970026) (w 0x22c04f84850b86 0x1fbc3af84f30386 0x1cdc39d8051149e 0x274052819d0d66))) (q (q (w 0x841db8009002e 0x1a2a024c6b10102 0x304129819903e2 0x2cd43cb8013027a) (w 0x27c24285c30b8e 0x2427981c30116 0x21d406a8923076e 0x5c04086b10092)) (q (w 0x31cc0cd40138042 0x1edc2d8873f0ace 0x245ba82bd0052 0x13d445e8451076e) (w 0x1fc29a853307fa 0x26c485819519e2 0x8408881d70093 0x4c00b8911011a))))) (q (q (q (w 0xfa427a81388103 0xff420e84690a62 0x1ecc28482bd091e 0xa439d85b10b66) (w 0xedc0048b7515e2 0x840ca851f0092 0x23404d89131216 0x20400980171222)) (q (w 0x4c105804983ae 0x2dd409040818042 0x20404d83b70012 0x242c024818f00a2) (w 0x5c01080131222 0x10c0eb4013832a 0x3662010c013002f 0x12600981111c02))) (w 0x2dba040c1db0025 0x4dc08706da 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,995415378846400626),(2,554663031657942712200563261471),(3,14698537099),(4,1425454),(5,1008924524702572689),(7,68312204942530586887913638),(9,927847638592913439),(10,136904969724018),(11,13893058675),(12,1080982120619196528),(13,981886983817388059),(14,309515236545769524621889232925),(16,869296990381670431),(18,554659404363947963723140038687),(19,1761313),(20,106695636041274122821689358),(21,136904298848457),(22,827035228701664509740657795086),(23,16174932169),(24,128655813328993),(25,104883501893118323581214752),(26,8670960626971927199878),(27,129207717544050),(28,11142189240628413808657),(29,1625854446699905096),(30,1121512869139579048),(31,15100780598),(32,123709488103448),(33,1761487),(34,136352328269855),(35,1121520016971980914),(36,869296984811626519),(37,309514329630138465305336471574),(38,1121520566727778418),(39,5132066192478057642049530271875187),(40,14362820694),(41,264946674421302480245042307086),(43,19647258430245742634549270),(44,1139547609687883890),(45,12953460790),(46,14508844018487257410486286),(47,14161666199),(48,990912328974418034),(49,76171182131347190535766170),(50,15101255704),(51,1058466873409667279),(52,41376826018068259305820336610380873759),(53,129207045898354),(54,986404880519651473),(55,29319845686888028321480733),(56,9887873682463994781706),(57,623996741465653851740063580192),(58,76473745560084131131900018),(59,136902083682438),(60,871582331249792817666055667744),(61,6774951271476157944171116852797471),(62,1058473467459207282),(63,120410953318550),(64,1116998822942474271),(65,16173719607),(66,4612203982417817985053),(68,309517350985362219609727647761),(69,139104932814962),(70,2031731),(71,98967590592647),(72,43524908566333550380703766),(74,136901546606646),(76,1058461373636427890),(77,66196510975728984166490127),(79,120410953293938),(80,76171514136707871729614963),(81,542281209981927381692559122446),(83,2776751789998204356474356551339628715036827680),(84,114363102011527),(86,29319808766378283138105373),(87,8375808215994258939959),(88,309514329630138465305336471566),(89,626472924181661078335310528698),(90,1085496717980836020),(91,139104932528309),(92,63145348291003441873324978191420997691),(93,16643448862),(94,5111783787105461832303650651906162),(97,1058466323385147506),(99,136904768487592),(101,139104932995241),(102,37783101309038718284652591),(103,68457675951879373899496864219983527968),(104,9335137998014477090930),(105,58033051464419825246535711),(107,1328580582980009990),(108,517266584792793865767211159728089347571726),(109,8117553798961519894667),(110,139104932995279),(111,12987070831176561827872),(112,123709756547217),(115,8276094665860160089348510792810521),(116,3925101312742167678799194081404364583195639833),(117,18943669318712983088976300106284654626),(123,58034269075629479643316253),(128,1139547605325471858),(130,105563720744993),(131,121510196109427),(132,75262716325191461280071712),(133,9298240005718076661856),(134,66796509210442440751923222),(137,15089589791725851959306),(140,29319661219454987001913369),(141,14362591255),(142,581898317464849825274986209434),(144,29319661219454985995280398),(145,1121528813467312242),(149,120410952949907),(151,4612203982417885093917),(152,8296297847301297351307029624668192),(153,8670807446850034196503),(165,120410952581191),(166,1139547611096817779),(167,68457675951879373899496858172401139744),(168,139104932995264),(169,995415928601813106),(170,1121528812259369105),(171,856722517306179902439814512671),(173,37781108803955435071840278),(174,990912325082046578),(175,560846487607681650124239878966894871724064),(176,16321974479982468995825670),(178,86441110935733452277014553),(179,1072086299564922611997035716622),(180,67707889642707956455964703),(182,1753174),(184,66499000662538279307149450),(185,41875550224953371713215537228148113440),(187,963883583713894534),(188,1117021913090572319),(191,37782510941182860168790047),(192,3579082724901046706193),(193,5132066194895909281285386630856890),(194,75264634791069379107094560),(195,9335174017465445892210),(196,911200039874616583717674156079),(197,1135012671697158205),(199,120410952581174),(200,139104932864114),(201,12987016787981637378080),(203,5050916731605549760370772952940576),(210,623997044324221478416165552160),(213,442401),(214,2398346975798534291481),(215,9298212941231439978587),(218,23878683284364725808521241),(220,1058454775425720434),(221,132505111175313),(222,19647110820264355939172366),(223,12886196257),(225,1017933926738903154),(226,123708548309137),(230,5132066158321401673878184277573663),(235,14362820723),(237,2031823),(239,8043645209524696244251),(243,626471413208890030132980998347),(244,9187564045424800678002),(247,34458075608697675058839570),(249,91819019944070),(250,1058466323251019890),(251,98416425255046),(252,124804368777350),(254,1013431426891768010),(255,113813011112081),(258,14905419600110310195234),(259,136354139676786),(263,1117025213437395058),(265,23757471843),(266,1121528813534707857),(268,14020088509750529499165),(269,1324087979945549830),(270,15200626076826045120544),(272,1121520566324584562),(277,104580717454789893650038810),(278,1621353596187115559),(281,10588940040805330313248),(282,76171182131347190535807111),(286,1058466323184050376),(289,139104932995186),(291,136905372598386),(300,5111761502068322764295470989099040),(301,262473513392659557448776220682),(302,1139547609620979900),(304,195614173281016867888986054670),(305,1139539913509134509),(306,5111761502069134448079406012956704),(309,264949393471234821048244518918),(313,309519165923766794971609792538),(324,1121523863517569138),(331,8634058098081557733406),(334,559613884382768675350587162738),(342,18136064199188913963876374),(350,12322785372643577421855),(354,1121528812796248178),(356,1121528810447405224),(369,1085489020862652530),(380,139104932823154),(383,1139547611097325760),(385,1017931725836279922),(386,102266662445202),(387,12986944727088460570656),(396,63140865398124028221031242144504447048),(399,37782879758955350617096239),(404,106390084321065885076414496),(405,12986944724889504055321),(411,86441553675610017862246425),(413,1085491220019667089),(418,123154966519841),(419,16644571193),(429,129207045775474),(431,1139547610090717298),(432,37783101309056312618377276),(433,792357796324364807038459904032),(435,240187873635531824351873859613),(440,139104932405362),(442,1753143),(454,139104932995150),(458,1013430876330533009),(460,10551803340134145040398),(463,1139535512979595432),(472,827016490425814930981164548110),(482,1058464120603566194),(483,34153888587224431340994577),(484,616562451916671906465533198450),(485,9187564039927309656240),(490,98968060395688),(493,15033172055),(495,344407132494860755771806241352043730370721),(503,55497419007053436558229603100800909382),(504,614052415218981403631745884192),(518,116010960453811),(519,75264635327069211141005426),(525,2535581007247792759326507889188896),(529,7464223873909382364845528995692578),(532,9335174029561348718773),(534,37480722275694266527842348),(537,8782530966035846037480816169443342),(538,1080969473349263407),(547,817074581993870206836018864138),(549,71032730763038616022532234),(550,1022662088029581465168818470943),(569,1139527816330846322),(570,942113),(578,9187446938089654124658),(594,1053959973031501867),(603,15100780689),(617,132504641470609),(622,4612122915974116933661),(629,118211795902578),(631,120410819158130),(633,120410953375858),(641,36574175444396339576037408),(642,309519165923762285324668370958),(652,136905372377202),(653,9298280541963685331113),(668,37782879876059936313393181),(670,12765583798204147130397),(672,9298212975317508284491),(687,70730278001249820706267283),(700,8634062628076712550547),(706,1139539913039519931),(713,1139534414541709485),(714,896306371543924372040243961903),(716,792349332072929257728221052976),(720,557105359801759038414996586510),(730,2398324453952106733582),(736,86871553228939),(739,15772442738),(740,15705333875),(742,12987503185538090393632),(750,9335137985368885264541),(754,542281209391555010140188172302),(755,716158662817660982),(758,309519165923793816569373777949),(776,1058470170803470504),(777,1139539913509404845),(778,8670987641972487217325),(800,5050914270538354700687120524247155),(803,132505379938449),(813,10551893411576533925905),(821,747788326361744865268194467854),(827,134705409843314),(829,123698749366295),(830,34155069282441135797829663),(833,134154512908402),(834,1139543211977138290),(835,124258908258418),(838,124258706907271),(840,139104933027954),(841,136905641074802),(848,96718677764131256539545629),(850,1135044011469987955),(868,11585037196439035723823),(878,7933045794488676597790),(880,139104932995265),(882,124829523335493560442282001),(889,9335151504415446753448),(891,8855491084563197567006),(897,279807093454649707523289243680),(898,139103321989265),(905,139104932823221),(907,16644276252),(908,3318029),(914,1139547609016713330),(917,129203219914782),(919,3416349),(927,3547423),(930,1765477032278016054),(934,3186983),(935,1753203),(937,3350823),(940,3219811),(945,8855364976076176875535),(947,5111761502069282085085691826634816),(949,309519165923789306921090285597),(959,124259243778183),(962,842271545871089778),(965,139103321710737),(968,3547457),(970,111234162421339913628229664),(973,98967590600819),(978,1121511219670540422),(983,111230362932546567190741046),(985,3481935),(988,1139547611097563361),(990,26296350451642499535708185),(995,129758144053362),(1003,16712106225),(1004,9298244509318241714379),(1007,70730241089747271422132338),(1010,36271648783038509220282407),(1015,3416427),(1017,1008911873942495263),(1021,11142342363015744405542),(1030,1139547610761887858),(1031,309519165923789313519502458912),(1034,8338910223695174844530),(1038,13392845157603515949088),(1040,27808651527870649867649038),(1041,34156139261156903793066016),(1049,13577312604387052888081),(1060,623994324019996184319509495980),(1063,136905372639346),(1066,129208187142258),(1081,124259109585010),(1090,1531950),(1092,1135044011470069875),(1095,1058470171138973835),(1098,14362001441),(1100,195614173428586314130256011281),(1112,12987070831177367224352),(1113,1121528814138409074),(1116,96718234826095207838384153),(1118,80273610948662),(1130,12322780866295170981919),(1131,119861197480051),(1134,15705227370),(1137,120410953269362),(1139,777500097263769101223275757627),(1141,139104932946034),(1142,8043708259925788049435),(1146,130868618297737561342558240),(1147,123709823811791),(1150,114363102478351),(1170,9335174018563480723570),(1181,34155069282443883503108113),(1184,111225787599529898595065903),(1208,136905574072434),(1211,8855365002462174257199),(1215,9298167939323516395550),(1241,9298140911124588765262),(1243,68312389324379838768627766),(1244,8855364983772758269967),(1245,13024518314303406080032),(1246,27808651491857247890653210),(1247,2398346971400487747601),(1250,1135044010866090099),(1252,3383583),(1258,10551947470165694996502),(1262,3383599),(1263,12986944725439260139551),(1264,29319845736439718850330655),(1266,3383611),(1269,7464550728467797728579036809797680),(1271,1058466873409683663),(1272,1139547610090455154),(1274,139103053766856),(1277,7121168378859754864656),(1279,11806425149669892284448),(1282,71335294236808805858263178),(1287,2031830),(1289,8707921672960638042284),(1291,282280554095039643588122443794),(1293,1139547610761625714),(1294,8855365002463449587776),(1297,10551974489564368805902),(1299,1581102),(1301,1139534962686836850),(1302,19647258394216945615552526),(1304,12952387614),(1308,3514721),(1311,2398328957001978265617),(1312,120410952876146),(1316,3383643),(1319,3416379),(1325,139103322103968),(1327,139103322218696),(1329,1139534963089514610),(1332,9187537018878160076914),(1333,16644685902),(1334,139104932528242),(1335,14362869824),(1336,14362591262),(1338,16913186940),(1339,990912327095312498),(1341,3416445),(1344,16644292638),(1347,16644571200),(1348,16644833376),(1349,1121525511576952946),(1351,19647258394225192422604814),(1352,3383631),(1354,3416411),(1355,139104932921458),(1359,8634067138824910782578),(1361,13577312604387119996975),(1365,1135044011469906035),(1366,136905372573872),(1368,19647110820264355939139598),(1369,76171514199766512648708300),(1372,3481969),(1377,3383659),(1381,940939013525403961419945697309),(1383,37783211921949166198521888),(1386,1855518784631537696),(1394,123158188507169),(1395,19647258394225192691040270),(1397,132506251952285),(1398,13356510121307851415599),(1400,10551893420373096783894),(1402,19647258443765338347929626),(1403,123708951240861),(1405,13892829207),(1410,264946674421302480245042307089),(1412,3624255518),(1413,136354274689230),(1419,1139547609218121885),(1421,1080943079768596527),(1428,13577366650333239574576),(1431,123709890977992),(1435,76473561092630749182853276),(1443,105565532881073),(1451,132506252378321),(1455,3023201),(1462,34156139337730741036646417),(1466,927828388281180175),(1474,11806479192865420607517),(1478,13356005721448725102666),(1479,136905372598448),(1487,10551803340134145040406),(1495,8670987639222433071242),(1499,8855364983771751915550),(1503,29319698112917294823981078),(1511,103916332540050),(1514,4612172457219889520669),(1515,309519165923766788373600247825),(1519,4612122915974116999197),(1527,1085491219147604103),(1531,15680295474736128606282),(1534,111225344855148633803726895),(1535,1562802403186180128),(1536,9298280541963685699792),(1537,131948912058425),(1544,124806650757288),(1545,16711958697),(1547,1058466873409683661),(1565,24181431311140196295327761),(1566,34155069322960886986653713),(1571,98967590600871),(1576,1139544860908806301),(1577,9298240006267967611082),(1585,136904365957321),(1587,309519165923712737481087778833),(1588,1053944571010342955),(1591,981843547941068854),(1592,76473745650166570851860680),(1594,1022604971449958754996294475818),(1610,29319808829428677921341469),(1614,139103053611165),(1621,132506319511753),(1625,136904366022857),(1632,76473450488742895968469198),(1633,1058466873409265803),(1635,616566981956874076480680189984),(1651,13614206068893428342816),(1652,15168250022),(1656,14429634695),(1661,136904835760332),(1670,121510733349021),(1671,14429708423),(1675,14430052502),(1685,309514329630138468605683433504),(1686,136905372745902),(1691,11806479192865622065184),(1695,9187523508080150651054),(1696,4564002723181297032928555589623839),(1703,1139547611097555113),(1709,11806479192865420779552),(1711,990912328102273181),(1717,986399382491603098),(1719,123709756276893),(1724,139104932765880),(1727,10551929453568162258958),(1728,117269494144196338226946082),(1740,14361550871),(1748,12952453150),(1752,8855148803289835233310),(1762,10551947455322220896270),(1764,15200680128819680116784),(1778,124258102919302),(1780,11806208973588706598929),(1781,86869069873182),(1793,19647258394225192691089440),(1796,136905372745894),(1798,23878683284360327426474001),(1800,927828394320977935),(1804,12987070831177165439005),(1807,14631485530),(1809,12322934001327489499150),(1812,7600923336362504347663),(1822,995415378779332754),(1823,11806425149670160719904),(1825,279807093454708262015361998880),(1832,12322906976431257542670),(1838,118211594141842),(1839,123709286916241),(1844,12987016787981905813536),(1848,136905372827824),(1851,1139547610761617589),(1859,12765628834750780792858),(1865,9298140884736309698590),(1871,136904365695145),(1873,1013423729169260689),(1881,129203220398110),(1882,8634058125027780444298),(1886,1080977166776803382),(1896,1121528813534380079),(1913,23878056036510077672480790),(1917,309517351944682983435171766286),(1932,16712081592),(1943,123709286514833),(1947,123705796829329),(1963,9298212975316300472413),(1967,9335110971468507898056),(1974,98967926169768),(1976,32342344752912628957028366),(1983,16644784218),(1990,8855491099955487432747),(1991,16913465468),(1994,10551974491763392094230),(1995,15771877406),(1996,136351924568119),(1997,16644522042),(2003,9298240005716868702286),(2006,9298140900131283918875),(2015,9298212957725321977899),(2017,1058470170803527819),(2020,1135039612953567401),(2027,5111761502069282085085689812615227),(2033,8043618171438351753274),(2040,37783101309046414865981457),(2049,279806791223248854758038175773),(2050,981871590654828571),(2054,9298240006262598221958),(2062,1302574),(2066,856725236946700783730016108570),(2071,990912328303599755),(2090,9298280541963685740718),(2101,5111761487557965824537955056091168),(2113,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12d4052c0a91069 0x2e3c0ae8917117a 0xcac2d784a10ace 0x158205fc53f000e) (w 0x26c09e84ef0b0e 0x1f6c39f819d0332 0x1a440f3409b817e 0x159c48e806702e2)) (q (w 0x1f445c785af1c32 0x3e545df89c90942 0x14fc04d8879027e 0x124482819510ae) (w 0x16c1db800700a2 0x19e00980810042 0x20d422a84a5078d 0x245c42b839502e2))) (q (q (w 0x2bdc01583cb165e 0x16c00480671222 0x4c0ca8007076e 0x249202dc0490102) (w 0x27840b4891d0ace 0x14448285a702fe 0x64448e4067921e 0x21e448a8acb0137)) (q (w 0x19c4888af7006e 0x1cdc5278a9514f6 0x4c02d890f13aa 0x12404089050042) (w 0x8635980130086 0x84024c04300a1 0x7dc34340138026 0x293c05c402180be)))) (q (q (q (w 0x27ba02dca7b152a 0x4152033c8890d4a 0x2252040c5c9076e 0x6ac05cc0270d66) (w 0x263a009c013017f 0x16c4b740318062 0x13bc2b0405b92c2 0x12635980488183)) (q (w 0x248a062c0131b52 0xee47cb405b80b6 0x22c05d40c98026 0x36c36e40d58026) (w 0x27c279815300c2 0x22d43b5887114e2 0x4c457889d01aa 0x29c40018074813f))) (q (q (w 0x165203ac0130176 0x1d445a8e93103a 0x22bc5db809f114e 0x227401888a31152) (w 0x227406480830026 0x4c35883b91462 0xc60098da9018a 0xd7a03ac0130175)) (q (w 0x220204fc9f1081a 0xefc02180091fe2 0x14443d8893105e 0x1c0b840c98d66) (w 0x35622a81fd08aa 0x2206dc2990781 0xa6445940ef8c2a 0x3d614c8d2c81e3))))) (q (q (q (q (w 0x379207cc299175d 0x3a8c00440fb8532 0x47e14c8a1281ff 0x4152092ca8b0011) (w 0x3a7c00441278532 0x4de3bf8008826b 0xa7209cc88f0011 0xa64225413b8532)) (q (w 0x54e34680088293 0x22061c0c30011 0xa6403e415582aa 0x5a614c8a0480fb) (w 0x220b8c2991a7d 0x69400440bd817a 0x26036800882eb 0x3a018c0b90061))) (q (q (w 0x5dc22f400f9822 0x36a2036c0f901f6 0x5b2018c0310026 0x3a1a0bbc53f0086) (w 0x4c395417f97fe 0x1ac4045419f8772 0x38446d88053114e 0x67c456889d00ea)) (q (w 0x228c4578831095a 0xee451380c50026 0x289a029c0310e0a 0x6c641881a59fe2) (w 0x3cdc0d841b381c2 0x229c14b8bd510e2 0x1bdc45788ad0366 0x6944fd41b1916a)))) (q (q (q (w 0x228c45788b50362 0x169c009889d115a 0xc4029819f018a 0xa2416440538772) (w 0x3f2404085eb0246 0xc40cf80530dc2 0x4bc042403180ea 0x4c0188da880a7)) (q (w 0x2272018c0db0027 0x314c01a4075a03a 0x2b9201ac455046a 0x2c41c40818026) (w 0x31680e889e810b 0x2ea091c1d50315 0x4ea097c01302f2 0x171c1ad806b078a))) (q (q (w 0x1bb466181688277 0x5a631b8589089e 0x311c3088455001d 0x2cc3098c130e26) (w 0x331a007c0130b02 0x186c21140b38ada 0x67e021837482f3 0x8841e480ef07f5)) (q (w 0x4e4806802100d6 0x318c01a812502a6 0x9449440218b8e 0x29ba077c013123e) (w 0x2874025893d0186 0xdd209cc93f1296 0x4e400286b10186 0x4cc09788eb0026)))))) (q (q (q (q (q (w 0x17f46f5804901de 0x70c49e40c38d62 0x252c50e804b14de 0x258a025c013127e) (w 0x12c01289910cfa 0x4cc02480ef0186 0x23ac2fe80131bd6 0x12e35885c7025e)) (q (w 0x12a061c13b06e9 0x1ac402580c3203a 0x29a4227803c8097 0x12c01b81f51826) (w 0x1ac409785c70026 0x8840a483fa807b 0x192c08f404b8022 0x13ec10883f90187))) (q (q (w 0x12c04c8815060a 0x23ac01a8c630042 0x20401e404b8b8e 0x35bc0824081a03a) (w 0x4c0408037203a 0x206358803d0352 0x18e22d816b00c5 0x17c403e820d0185)) (q (w 0x18c07c844f07f6 0x18e2e388eb03ea 0xc141fc82111091 0x171c04c881509f6) (w 0x34008806c8133 0x36a006c5c70132 0x12c040800d00c6 0x23ac009803d004e)))) (q (q (q (w 0x91a006c6b1025e 0x2d434983fb0856 0x17ac00a897110aa 0x4bc35885c7001a) (w 0xf63b183b0801b 0x644009804500e9 0x10c077406d8d62 0x5b480e889d0103)) (q (w 0x5b2036c06d0d66 0x182040c6b30102 0x249c43d806182b2 0x203c1b085670af6) (w 0x202c3c885988133 0x216416688330686 0x2640c5800b106e 0x20444e80431246))) (q (q (w 0x4c48f86b11252 0x24bc03689350c3a 0x1acc0b6800d125a 0x6c7f182728133) (w 0x24b40098d410316 0x6e4938935001a 0x20dc0648fe317ad 0x6c44e81d903aa)) (q (w 0x11c49180030b76 0x3e6c0b680990086 0x1ac403689350d66 0x4c48f800d125a) (w 0x1734406401b925e 0x1c0c3c7861b1472 0x186c721406d9c7e 0xdec02c8a1b0ace))))) (q (q (q (q (w 0x10c491805980da 0x1ac47cc86b302da 0x6c4978013123e 0x184493406d9252) (w 0x390c0c585670ada 0x5b402189230e06 0x1874040889d0d66 0x1ac4494806d126a)) (q (w 0x4c48f800d125a 0x24ca030c01b125e 0x18435886ad0322 0x2274091882280db) (w 0x16ec2dc867d0942 0x11c02180031246 0x187449986b302da 0x18403689350d5a))) (q (q (w 0x24b4358801b0582 0x24bc009891f001a 0x12b42ff848e8037 0x18601c88330126) (w 0x31200dc0b90035 0x2ea036c013008a 0x61a040c013008a 0x4c537808b0086)) (q (w 0x9204cc0810d62 0x16445140b58026 0x30e44f88a9115e 0x32617c808b0005) (w 0x1ac40cf86b302da 0x1a40e140db8102 0x77c2b6817e80d3 0x24e450e8069127a)))) (q (q (q (w 0x4074537889f0086 0x344a180810d62 0x4c49f80db1296 0x3bc00987f281df) (w 0x24f2062c013018a 0x287471480690162 0x31453781950086 0x36c040894b127e)) (q (w 0x1a600986b10036 0x28747f8808502e5 0x1a444f80431272 0x250c4a2801b14de) (w 0x24fc06d894b001a 0x29ba034c0c50026 0x1a60098069004e 0x22d4042c0430049))) (q (q (w 0x4c04240b18026 0x316359816d00d2 0x25fc053c0a70385 0x1bdc02488a3101e) (w 0x2c41c180c51bd6 0x20406d86b1001a 0x5b400d901d00d2 0x21445740498d66)) (q (w 0x4074359816d0092 0x12024c0690026 0x40744548043014e 0x42c4cb83db02da) (w 0x6c35880130092 0x1a4040800d01b6 0x1fec01d822c800b 0x187c4ee84250a12))))))) (q (q (q (q (q (q (w 0x2ff406781931cd2 0x202c021896f13d6 0x26847df88f50fb6 0x36c00d89a911ca) (w 0xb0400680810d6e 0x1acc0b6800500d2 0x3d5c0a583ee8077 0x37c69584250ae6)) (q (w 0x27ac25481931cd2 0x2ae451c804312ce 0x1e343c789991522 0xec69b831f0f0e) (w 0x1ac416086b302da 0x1403480db0036 0x1a4c207403b801a 0x290447180af0ba6))) (q (q (w 0x14e44c381c309e6 0x2d4457800b111a 0x1acc0b6804312d2 0x268c7c6831f1636) (w 0x6c358803b135e 0x14034808101b6 0x3344cb403b801a 0x1401d8991131e)) (q (w 0x1a406d801b001a 0x30f441c40058172 0x3f5c49c84b7087e 0x11c021893d03be) (w 0x1b480e8a6f113e 0x4c4a289430132 0x1400d86b1001a 0x11480e8a808077)))) (q (q (q (w 0x1ac40c880498026 0x150461d4069800a 0x1b645a896f109a 0x22b44188c67115d) (w 0x22d47d6806c810b 0x23b432d884080db 0x272433d81ad066e 0x1941a183630f0e)) (q (w 0x16e4250806d0706 0x5b402380430006 0x20435880050d66 0x6c0068069203a) (w 0x3403680850076 0x128480e80690076 0x11c02180030b72 0x14359816d0036))) (q (q (w 0x397201dc0810d62 0x13ac28e853301e6 0x16e401d8e5f0d26 0x5b402380430006) (w 0x1ac4040901d0d66 0x1a6018803b800a 0x1864d480611099 0xc7c56781af1309)) (q (w 0x178c365868900c2 0x1e1c54889dd0312 0x1861e7878d1572 0x16c030803d130d) (w 0xd0c3c387891522 0x10d40c58fd7079e 0x128403281d903aa 0x10c00185b90b76))))) (q (q (q (q (w 0x2ec0b68191008e 0xec03481950d66 0x6c358800d0026 0x29b2002c0b9000a) (w 0x6e4f8809f063a 0x54201dc0cb1da1 0x754575403d8026 0x1860aa80bc80b7)) (q (w 0x140098083123d 0x10c012807480cb 0x1acc041816d1252 0x1a603280050026) (w 0x1a401380610689 0x1406d80130d62 0x2d1a030c0650102 0x5b41628f190a32))) (q (q (w 0x49c2e480130d66 0x20406d800500c2 0x30042dc4061801a 0x36c358884f16ae) (w 0x1840028081001a 0x362bd8cc6800b 0x1860fc81f31c11 0x4c02280051135)) (q (w 0x1c4c57d810c80cb 0x86475802080d3 0x14404581cd121d 0x1448889050086) (w 0x1dea036c049002e 0x1574473843917ee 0xbc400e88791a1a 0x13bc02686830b86)))) (q (q (q (w 0x244c45d83f70d26 0x20d425a8258803b 0x1d600289170026 0x34c487801d0011) (w 0xe0c03a804300a2 0x4c483806d123a 0x24544888917120a 0x1402480170042)) (q (w 0x140d580051612 0x7600281aa8013 0x1a459b869d11ed 0xac482900514be) (w 0x138c009889b008a 0xfc06a8037121e 0x14004804300a2 0x55c2b880328043))) (q (q (w 0xdc4878021123a 0x241c44d80d5008a 0xfc43c89050026 0x14004804300a2) (w 0x3fc0f24021a03a 0x297c4068c7108f2 0x16e2019c02b14b6 0x20d448784c5165e)) (q (w 0xcc48e808901ee 0x10c0158051002e 0x21e444d8045027e 0x4c4838009007e) (w 0x140108915120a 0x2600281ab203a 0x2c22010c38d02e9 0x242448021008a)))))) (q (q (q (q (q (w 0x144828013120e 0x19aa004c0050356 0x12a010c0870156 0x2f3c21440338086) (w 0x17241c68126808b 0xc6018800880d3 0x207c10e83190b5d 0x38f417c406d8fa2)) (q (w 0x1f6447e8ae680eb 0x17ac55684b9056a 0x1400989068103 0x76c00b80328107) (w 0x11602283048067 0x114392808b00e9 0x3252022c1db0086 0x74c43c885702ee))) (q (q (w 0x21e464e82f880eb 0x1d441a84b506ce 0x1d648b8911034e 0x17e02f80fd0e49) (w 0x1d64878eb500e9 0xdec3f78aed1435 0x21c0108ae70eba 0x404045805f00ea)) (q (w 0x6c2e180450022 0xb0420d891d002e 0x244448b8c69122a 0x4c48389051226) (w 0xcc01881db000a 0x3740ed40118012 0x2cc033890e8037 0x2400d891d01e2)))) (q (q (q (w 0x2414009890703b6 0x5640604021800a 0x15ec4878ab310f2 0x331c05980810ace) (w 0x6c48e838300d2 0x2414488802118d2 0x12240028013120e 0x76c00880310012)) (q (w 0x8a400f81608023 0x380c0758143028a 0x31a448a8af515ce 0x21e402582c10702) (w 0x241445d8917007e 0x240028013120e 0x5c0ed80110086 0x130c00b82468013))) (q (q (w 0x6ac0ed80110012 0x944884009800a 0x4c483889b0023 0x5c200bc009000a) (w 0x407400b401b8be2 0x243c0b4807e803f 0x20d400588790a7a 0xff426f84910126)) (q (w 0x242c48285350a66 0x10da010c0050012 0x343c3d285f10816 0x4c0b48182804b) (w 0x63458b810e8063 0xcf443c80b7193a 0x38fc4ff837b0702 0x1f9412687fa8067))))) (q (q (q (q (w 0x64c2a18547085a 0x2a8c32b8e69060e 0x1e343c78ab91472 0x94018890f0066) (w 0x6840d1885700ee 0x343c36a80210252 0x33c5248a9113ba 0xb04004890b120a)) (q (w 0x241c48d85fd1176 0x22f2010c0050026 0x243c4e2812b1986 0x24748358d2b0bc6) (w 0x343c16089050042 0x2475e85031236 0x7c0098907122e 0x31d2010c005002e))) (q (q (w 0x243c36485670ce6 0x21e4801838100de 0x245401c88350016 0x27744f2802118d2) (w 0x5c45d8905019e 0x3af428182c11216 0x4c4838009003e 0x24440eb8005122e)) (q (w 0x3af41f84021800a 0x20c0048005004b 0x18c4874031803e 0x247420d8d2b122a) (w 0x244c4858ebd00b2 0x5c0048005120a 0x7c04182c10042 0x244400289170062)))) (q (q (q (w 0x51c57a4017800a 0x4ec1c0890f18d2 0x283c1608879031e 0x241c482803f011a) (w 0x12400b80050026 0x7e002891700ca 0x144009804f001d 0x132c2dc400f8d5e)) (q (w 0x8668b807f165e 0xd3413c809704b5 0x19bc53d86d901b2 0xab40ad87370692) (w 0x840888b9f00ae 0x244c42b800f123a 0x241c1c080091216 0xfc43c813f0026))) (q (q (w 0x14400289051136 0x2cda007c5fd0d5e 0x16e43898e5f0d3a 0x235c029891d14be) (w 0x2414009800f121e 0x144002803f10f2 0x132c2af400f8d5e 0x84597812d0b72)) (q (w 0x35e434e83de8043 0x297c2dc85bb1cbe 0x844878053123a 0x172409a81371966) (w 0x4c3578051001e 0x21e4482801f0012 0x3e0028017007e 0x113c1fd85f10da5)))))))) (q (q (q (q (q (q (q (w 0x54026861106ae 0x562e38125006e 0x38c0bd807102f9 0x8141b28719142e) (w 0xd341a4872f149e 0x15c12882570e6e 0x366442b87bd173e 0x244c45d818f00a2)) (q (w 0x4fc00989070702 0x14482803f10f2 0x247410985ec8043 0x147c3a281910eb2) (w 0xc601f88790d6e 0xc402880f70135 0x5448a8021121e 0x4fc49d8835001e))) (q (q (w 0x242c44d88790702 0x4c4838905007e 0x5c00f8009000a 0xe041198398801f) (w 0xfc44d8b7510f2 0x140098907120a 0x19042dd40158012 0x5400740218b7e)) (q (w 0x1448b400f802e 0x5680e800f801e 0x7640e28b2f0b75 0x2ae43d7802c8063) (w 0x1e1c3c689dd1522 0x21e425680931bd2 0x241c482890b106a 0x75400480050026)))) (q (q (q (w 0x41aa010c4350042 0x27142f189070582 0x1e2c2df85bb0942 0x3c002801303b2) (w 0x8400a8017003e 0x4c3578051002a 0x3c00b801f0012 0x12841608184802b)) (q (w 0x3cbc2df87670d26 0x76400480130322 0xc401b84b7203a 0x5c00a801f001e) (w 0x18c25682648043 0x14009890b106a 0x407402380210012 0x540078017003e))) (q (q (w 0x5400b801f0322 0x21e46348898803f 0x241401f890b106a 0x240028013120e) (w 0xdc019d01d005b 0x5c00a8021003e 0x6ac0028917001e 0x12842dc400f800a)) (q (w 0x5e0028904802b 0x20c0ba803d001d 0x5e0078005002e 0x4200fc0df01cd) (w 0x20c00480050026 0x272419e8ad48023 0x21e41c083991e32 0x241c482803f16ea))))) (q (q (q (q (w 0x3c00480050026 0x226c0328011002e 0x2bac5724011800a 0x4c00881a9020a) (w 0x5e80e8011801e 0x146c2ef811d082d 0x8fc11c8aab1112 0x424063890f0196)) (q (w 0x4c2f385eb1e32 0x244400e864d0012 0x3c046801100b6 0x343c0284021800a) (w 0x8600880210d5e 0x32c11f81971239 0x1f5c19e8689018e 0x241443c83811e32))) (q (q (w 0x17ac0028013120e 0x740468021001e 0x12ac15f8b04803b 0x2b443c800b106a) (w 0x407448a8c69087e 0x283c487807301a2 0x24144858911041e 0x240028013120e)) (q (w 0x2e007801d0022 0x8600e820f001d 0xdc585833b0065 0x4400780090042) (w 0x140d5800b003a 0x2c078901c8017 0x860078011003a 0x740058243001d)))) (q (q (q (w 0x20d432387d88067 0x159c7068a9f0ac6 0xcc48e8cc70706 0x40740108c690bd6) (w 0x2c007801102b2 0x24140098907003a 0x2444004890b0356 0x2a5c48e4033800a)) (q (w 0xcc48785eb0166 0x241c005801d001e 0x24440d589050026 0x740454033800a) (w 0x3448e40398016 0x241c005800f0072 0x24440d589050026 0x36002803310f2))) (q (q (w 0x2c007800903d1 0x407201cc00d003a 0x245421f80ad18d2 0x21e4006890f0072) (w 0x241c00889110066 0x2448589050026 0x3c4016400d800a 0x6ac00e8031203a)) (q (w 0x3c0058011001a 0x213c5ab400b800a 0xcec2b389bc803b 0x10fc00b802d18d2) (w 0x243c0a38021122a 0x16c43c83810016 0x24140d5890b001a 0x240028013120e)))))) (q (q (q (q (q (w 0xd74002c011001e 0x2e1da80048013 0x12006c39b0009 0x5bc002400f8f0a) (w 0x4e0b180048023 0x1200bc3a10009 0xef40024021910a 0xc62c28004805b)) (q (w 0x12019c9b70009 0x298c00240399cee 0x11653b8004807b 0x12024d02f0009) (w 0x3f0c002404b9abe 0x1462bc8004809f 0x12000c0090001 0xe7c00240098b26))) (q (q (w 0x15e131800480a7 0x1202dc6f30009 0x3144002405f8606 0x1600c800480c7) (w 0x21e448e8391079d 0x387a00cc907007e 0x60b68a750002 0xff4248844711a9)) (q (w 0x15422685350f5a 0x2ac40de87870222 0x241a032c2c113fe 0x31bc46a40678016) (w 0x8429a83fd00f6 0x172401d808c80d3 0x124638406f8042 0x41c09e822b117a)))) (q (q (q (w 0x14cc03484df0206 0x6c485891519e2 0x1f343db80210b92 0x186c52f86ec80d3) (w 0xc4c0a784231222 0x28b44e4824f06f6 0x4440ce805d1562 0xb04219880b00d2)) (q (w 0x6c35489131176 0x1abc0b680210b92 0x245448b890b011a 0x10c3a7406780ce) (w 0x226c037806700d3 0x1a45ba40678d62 0x19e01086b100ce 0x1be50e811910b5))) (q (q (w 0xdec369825d19f5 0x4445588a2d067a 0x1e6a018c03100fe 0x17cc48883fb0012) (w 0x2dc369815f0d3a 0x272419e82750d9e 0x2bc45588a2d00ba 0xb04219880b0d6e)) (q (w 0x2601089131176 0x12a44888a5f0b71 0x14d41fe82bd0942 0xc446b80090222) (w 0x241c16084330f6e 0x8448988bb0016 0x602004c90b0e9e 0x1bb430b85670872))))) (q (q (q (q (w 0x14c7b688351222 0x5343dc8d4f0072 0x245c318803b1ce2 0x844858b750012) (w 0x1a4358889b00ce 0x9ac1514009811a 0x159c02588788063 0x388c734857b0872)) (q (w 0x35a01cc7db0f6e 0x8c114821b01ca 0x28b40cd806500aa 0xe444e48ae7151e) (w 0xfc00c88790f0e 0x22ec2a680391222 0xb040b387b7123a 0x3712011c9071226))) (q (q (w 0x6443c87871392 0x243c1948911007e 0x59c0b687db0046 0x244c48382c10d5e) (w 0x242c48b800b123a 0x28200cc5fd0042 0x222407a86a5182e 0x84357808d02da)) (q (w 0x23400581088047 0x241a01dc64d1222 0x19b40058a7b0432 0x15c46e288210e6e) (w 0xec01f88790282 0x247400c8023121e 0x16c42b380488033 0x33c403f8029117a)))) (q (q (q (w 0x444357816d09ea 0x28c01c873f15e2 0x245c010890b1d7a 0xb041c888228047) (w 0xb0c3728dc88073 0xe448380e1106a 0x6c59785b90942 0x21e4357808d02da)) (q (w 0x242c0118911007e 0x245c30e85c90042 0xa4194401b922a 0x21e401f89111d7a) (w 0x243c3578efb02da 0x242c48e89170036 0x23200dc019122a 0x642e4801b024e))) (q (q (w 0x1ac444d802116ea 0x10a2004c0690012 0x3a4098400d801a 0x1f4400f82b70576) (w 0x95415140198f0e 0x4543a981130436 0x1d3410d80308037 0x356a011c2bb1b02)) (q (w 0x1f6c3c880230692 0x45415d801b003e 0x27240cd8af101ca 0x644ee809d0032) (w 0x7e22c804e8037 0x35aa004c4750011 0x22009c01303fe 0x8e4758009805a))))))) (q (q (q (q (q (q (w 0x171c035805f0259 0x24014c35b0012 0x24e2011c023141e 0x2dd2018c93f00de) (w 0x5b41608ab10d66 0x272400c403b8236 0x26bc48b8d7f1562 0x25a4434899b11b2)) (q (w 0x5b401d89b91322 0x5e43e3403b8236 0x92c13a83131572 0x174516873b03d6) (w 0x2404e8af11de6 0x242a024c0210582 0x300a025c85f0686 0xc401d804b0092))) (q (q (w 0x5b475980230042 0x2b9400480290236 0x2401086b701e2 0x8e0048029141e) (w 0x1f453485f10479 0x171c010804d1826 0x8c5078009006e 0x21e2011c0090052)) (q (w 0xa648e803f170a 0x39441fe88e31279 0xc60048021057a 0xc425082471439) (w 0x24fc0048a8714de 0x1ecc71480231286 0x241c44f81650e76 0x2b94010885b1272)))) (q (q (q (w 0x21942da89108063 0x90c00282c100b2 0xde010809d0012 0xdc33e80251511) (w 0x9600480050042 0x2401280c914d5 0x134c4fa8cc0804b 0x12ac15a86651096)) (q (w 0x21b42f285b50942 0x2740c7820709e6 0x84004824314d6 0x32ac33b8530806f) (w 0x11cc03185dd0816 0x3dfc7b88717002e 0x29ac04e803705c6 0x941218a892106))) (q (q (w 0x16a00bc0090042 0x6ec10a85af0ace 0x27242508ebd0fa2 0x67404881210a7e) (w 0x2dd448588571222 0x46c50786b30d22 0x8c004801702da 0x5e0188ae50042)) (q (w 0x63c75e8505121d 0x19f448a891d1222 0x27400480050582 0x27413040258042) (w 0x63c084890e806f 0xb1415a80371222 0xee32680210012 0x238400c89c91445))))) (q (q (q (q (w 0x1ab401b899f10da 0x26ec4584019813a 0x246c00d890f0a92 0x22ec4898857031e) (w 0x2a248418f8f0032 0x24012803b068e 0x1442e040198042 0x1e2012ca410fbe)) (q (w 0x12bc01289b30632 0x6645948795027a 0x272453d8ab91472 0x1e1c3c4878d0f1e) (w 0x144bb8fa71172 0xc457280090042 0x259c4b7896312ca 0x1ab442f81170046))) (q (q (w 0xb94063403b9216 0x20f401d82c50bd6 0x29ac0258117147e 0x8400c885f1216) (w 0x240188ae50046 0x93c0744019802e 0x2ac402e87d1069a 0x24440ce801b1392)) (q (w 0x244c5ba890b10ae 0x29d446e86b31176 0x5c00c816d0236 0xc457280210046) (w 0x8412180c2802f 0x339c5fe40198012 0x2401086f7000a 0x9400886dc8037)))) (q (q (q (w 0x3b40f7401189e6 0x22c481285510a8e 0x44453897f052e 0x1e3c5248a3901be) (w 0xb1415a83d10f0e 0x2a0400c88b50036 0x22ac57280230012 0x226c1a188a91146)) (q (w 0x29c400b88510062 0x6445434011802e 0x1200bc0110012 0x24010867d0d0a) (w 0x21e40a085a08033 0x24540c7803f121e 0x84004809d0032 0x640c88a6a8033))) (q (q (w 0x440118009002e 0x24f400a8e50802f 0x1cec02387b30006 0x250c7148a8702ca) (w 0x2401089071272 0xe4425b8716802b 0xad41628f8f1096 0xdc0da8a3f000a)) (q (w 0x19ec1a186ad0cfa 0x21e200cc0090042 0x63c01f890f1df6 0x27400c8915123a) (w 0x121200cc0090042 0x397c26884cb09d6 0x28fc001883d0b72 0x29ac025867b008e)))))) (q (q (q (q (w 0x5c00a80191216 0x8401180090082 0x240c840158022 0x1a8419e8094802f) (w 0x1e1c00b8a750052 0xfc0ce88791392 0x29bc50786b316ea 0x8400a816d0236)) (q (w 0x2a8a00ac0bf0022 0x7437b800519ce 0xc45a85b90942 0x2a0453880470322) (w 0x21441a180210012 0x9c53840039136 0x4400a889f0006 0x10c001c02d0046))) (q (q (w 0x33a404780fa800b 0x21cc02b8f5f080e 0x2401085c71456 0xf5420981b88023) (w 0xf400f8057001e 0xc00485c70022 0x29b41b88356801f 0x283c0078009001a)) (q (w 0x283c00182ff000a 0x171c01a400d800a 0x25045af89de801f 0x159c561806c8023) (w 0x7e42e1815d171a 0x128425980a90066 0x20d400984390022 0x187426e8b6d10f2)))) (q (q (q (w 0x245448e82c102ee 0x244c42b89171222 0x3c00386b706ea 0x29bc53880210012) (w 0x46001800d000a 0xe44df84a10149 0x22f443c861d0722 0x245c01f8915123a)) (q (w 0x29bc53880210d66 0x440158b2f008a 0x5b40068007001e 0x2400180050236) (w 0x1600680050002 0x21e426387d90025 0x5dc51f8bdf106a 0x1acc53a88571222))) (q (q (w 0x10c78c833d02da 0x2401080f10bd6 0x1145f78060801f 0x17ac2618b2f0fb2) (w 0x2401080f1005e 0x3c5384007800e 0x10c08d8a6f000e 0x40018005001a)) (w 0x76c00680030086 0x2c01681bf0006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h76 h91 h95 h97 h108 h114 h115
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z891 18),Z1764,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z289,Z3949,Z289,Z289⟩,(R u18 Z1095 18),(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4032,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1271,(R Z2116 u97 97),Z3333⟩,⟨⟨Z701,Z4124,Z701,Z701⟩,Z1503,Z2358,Z3602⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u115 Z962 115),(R u34 Z1810 34),Z2757⟩,⟨⟨Z329,Z3967,Z329,Z329⟩,(R (R Z1154 u31 31) u55 55),Z2011,Z3007⟩,⟨⟨Z529,Z4051,Z529,Z529⟩,(R u82 Z1323 82),(R u59 Z2173 59),Z3399⟩,⟨⟨(R u95 Z756 95),Z4151,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1536,Z2378,Z3642⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3908,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1008 82),Z1867,Z2795⟩,⟨⟨Z377,Z3986,Z377,Z377⟩,Z1191,Z2044,(R u59 Z3080 59)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,Z1399,Z2233,Z3488⟩,⟨Z789,(R u95 (R Z1600 u91 91) 95),(R (R Z2487 u108 108) u128 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3929 u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,(R Z1901 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4013,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,Z2070,Z3221⟩,⟨⟨Z653,Z4104,Z653,Z653⟩,Z1455,(R (R Z2325 u111 111) u125 125),Z3542⟩,⟨Z819,(R Z1658 u128 128),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3831,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),Z1779,Z2732⟩,⟨⟨Z302,Z3953,Z302,Z302⟩,(R u82 Z1109 82),Z1958,Z2965⟩,⟨⟨Z462,(R Z4036 u91 91),Z462,Z462⟩,Z1288,(R u34 Z2128 34),Z3341⟩,⟨⟨Z718,Z4130,Z718,Z718⟩,Z1509,Z2363,Z3615⟩⟩,⟨⟨⟨Z113,Z3879,Z113,Z113⟩,(R u18 Z972 18),(R u34 Z1815 34),Z2768⟩,⟨⟨Z333,Z3972,Z333,Z333⟩,(R u95 Z1160 95),Z2019,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z551,Z4056,Z551,Z551⟩,(R u82 Z1332 82),(R u59 Z2186 59),Z3439⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1541,Z2450,Z3665⟩⟩,⟨⟨⟨Z194,Z3915,Z194,Z194⟩,(R u82 Z1012 82),Z1880,(R Z2804 u114 114)⟩,⟨⟨Z384,Z3994,Z384,Z384⟩,Z1199,Z2051,Z3112⟩,⟨⟨Z630,Z4077,Z630,Z630⟩,Z1406,Z2242,Z3495⟩,⟨Z793,(R Z1627 u31 31),(R (R Z2539 u97 97) u114 114),Z3738⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3936 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1069,(R u34 Z1910 34),Z2912⟩,⟨⟨(R u1 Z421 1),(R Z4017 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1229,Z2091,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z658,Z4110,Z658,Z658⟩,(R (R Z1473 u31 31) u61 61),Z2330,Z3561⟩,⟨(R Z828 u76 76),(R u34 (R u1 Z1669 1) 34),(R Z2671 u51 51),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),Z1790,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z309,Z3959,Z309,Z309⟩,(R u82 Z1119 82),(R (R Z1983 u47 47) u55 55),Z2992⟩,⟨⟨Z512,(R Z4041 u91 91),Z512,Z512⟩,(R u18 Z1297 18),(R u98 Z2148 98),Z3353⟩,⟨⟨Z722,Z4137,Z722,Z722⟩,Z1516,Z2368,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R u98 Z1837 98),Z2781⟩,⟨⟨Z341,Z3978,Z341,Z341⟩,(R u95 Z1172 95),Z2026,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4062,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u59 Z1350 59),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3456⟩,⟨⟨Z781,Z4165,Z781,Z781⟩,Z1547,(R (R Z2459 u47 47) u64 64),Z3682⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3919 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1032,Z1887,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z400,Z3998,Z400,Z400⟩,Z1212,Z2055,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z634,Z4083,Z634,Z634⟩,Z1418,(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨Z797,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3758⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3940,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1076,(R u34 Z1922 34),Z2922⟩,⟨⟨Z429,Z4022,Z429,Z429⟩,Z1235,Z2100,Z3317⟩,⟨⟨Z665,Z4114,Z665,Z665⟩,Z1478,Z2339,Z3575⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1720 34),(R u115 Z2681 115),Z3806⟩⟩⟩,⟨⟨⟨⟨Z88,Z3861,Z88,Z88⟩,Z934,Z1799,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z317,Z3963,Z317,Z317⟩,Z1129,(R (R Z2005 u111 111) u119 119),Z2998⟩,⟨⟨Z519,(R Z4047 u91 91),Z519,Z519⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3378⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4143,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1532,Z2374,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),Z1852,Z2788⟩,⟨⟨Z347,Z3982,Z347,Z347⟩,Z1186,Z2040,(R u59 Z3073 59)⟩,⟨⟨Z586,Z4067,Z586,Z586⟩,(R u59 Z1361 59),Z2224,Z3463⟩,⟨Z785,(R u127 (R u95 Z1589 95) 127),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3697⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3924 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1044,Z1894,Z2897⟩,⟨⟨Z404,Z4009,Z404,Z404⟩,Z1218,Z2059,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z648,Z4097,Z648,Z648⟩,(R (R Z1443 u76 76) u91 91),Z2307,Z3527⟩,⟨Z812,(R u95 Z1637 95),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3763⟩⟩,⟨⟨⟨Z277,(R Z3944 u91 91),Z277,Z277⟩,(R u18 Z1083 18),(R u98 Z1937 98),Z2947⟩,⟨⟨(R u65 Z441 65),Z4026,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,Z2109,Z3323⟩,⟨⟨Z680,Z4120,Z680,Z680⟩,(R Z1498 u125 125),Z2344,Z3591⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),Z2693,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z894 18),(R Z1770 u51 51),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z296 u66 66),Z3950,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1100,(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4033,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,Z2117,Z3335⟩,⟨⟨Z703,Z4125,Z703,Z703⟩,Z1504,Z2359,Z3604⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z964 u91 91),(R u34 Z1811 34),Z2761⟩,⟨⟨Z330,Z3969,Z330,Z330⟩,(R (R Z1155 u31 31) u55 55),Z2013,Z3010⟩,⟨⟨Z530,Z4053,Z530,Z530⟩,(R u82 Z1325 82),(R u59 Z2178 59),Z3405⟩,⟨⟨(R u95 Z762 95),Z4158,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1538,Z2379,Z3644⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3909,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1009 82),Z1874,Z2799⟩,⟨⟨Z378,Z3987,Z378,Z378⟩,Z1192,Z2045,(R u59 Z3081 59)⟩,⟨⟨Z624,Z4074,Z624,Z624⟩,Z1400,Z2236,Z3489⟩,⟨Z790,Z1606,Z2488,Z3726⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3930 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4014,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1226,Z2076,Z3222⟩,⟨⟨Z654,Z4105,Z654,Z654⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨Z823,(R u34 (R u1 Z1663 1) 34),Z2647,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z903 82),(R u115 Z1780 115),Z2733⟩,⟨⟨Z305,Z3956,Z305,Z305⟩,(R u82 Z1113 82),Z1962,Z2966⟩,⟨⟨Z491,(R Z4038 u91 91),Z491,Z491⟩,(R u18 Z1290 18),(R u34 Z2131 34),Z3343⟩,⟨⟨Z719,Z4131,Z719,Z719⟩,Z1510,Z2364,Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z973 18),(R u98 Z1826 98),Z2776⟩,⟨⟨Z335,Z3973,Z335,Z335⟩,Z1161,Z2020,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z556,Z4057,Z556,Z556⟩,(R u82 Z1334 82),(R u59 Z2190 59),Z3445⟩,⟨⟨Z778,Z4162,Z778,Z778⟩,Z1542,Z2453,Z3668⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3916,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1023,Z1881,(R Z2805 u114 114)⟩,⟨⟨Z388,Z3995,Z388,Z388⟩,Z1200,Z2052,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z631,Z4078,Z631,Z631⟩,Z1407,Z2247,Z3496⟩,⟨Z794,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3739⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3937 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1070,(R u34 Z1911 34),(R u59 Z2914 59)⟩,⟨⟨(R u1 Z423 1),Z4018,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1230,Z2093,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z659,Z4111,Z659,Z659⟩,(R u95 Z1474 95),Z2331,Z3568⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1714 34),(R u115 Z2678 115),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3852,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u115 Z1791 115),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z310,Z3960,Z310,Z310⟩,(R u82 Z1120 82),(R (R Z1984 u47 47) u55 55),Z2994⟩,⟨⟨Z513,(R Z4042 u91 91),Z513,Z513⟩,(R u18 Z1299 18),(R u98 Z2151 98),Z3359⟩,⟨⟨Z723,Z4138,Z723,Z723⟩,Z1525,Z2369,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R u98 Z1838 98),Z2782⟩,⟨⟨Z342,Z3979,Z342,Z342⟩,(R Z1178 u119 119),Z2028,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4063,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,(R u59 Z1351 59),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3458⟩,⟨⟨Z782,Z4166,Z782,Z782⟩,Z1548,(R (R Z2460 u47 47) u64 64),Z3684⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3921 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1038,Z1888,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z401,Z4000,Z401,Z401⟩,Z1214,Z2056,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z639,Z4085,Z639,Z639⟩,Z1433,(R (R Z2299 u47 47) u61 61),Z3506⟩,⟨Z805,(R u95 Z1633 95),(R u115 Z2623 115),Z3759⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3941,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1077 18),(R u34 Z1923 34),(R u59 Z2927 59)⟩,⟨⟨(R u65 Z434 65),Z4023,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1236,Z2102,Z3318⟩,⟨⟨Z670,Z4115,Z670,Z670⟩,(R u95 Z1484 95),Z2341,Z3579⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),(R u115 Z2682 115),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z941 u51 51),(R u34 Z1800 34),Z2753⟩,⟨⟨Z318,(R Z3964 u91 91),Z318,Z318⟩,Z1135,(R (R Z2008 u111 111) u119 119),Z3001⟩,⟨⟨Z522,(R Z4048 u91 91),Z522,Z522⟩,Z1311,(R u98 Z2163 98),Z3380⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4145,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1533,Z2375,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3904,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),Z1854,Z2789⟩,⟨⟨Z353,(R Z3983 u91 91),Z353,Z353⟩,Z1187,Z2041,(R u59 Z3074 59)⟩,⟨⟨Z588,Z4068,Z588,Z588⟩,(R Z1362 u31 31),Z2228,Z3464⟩,⟨Z786,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3703⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3925 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1046,Z1898,Z2898⟩,⟨⟨Z405,Z4010,Z405,Z405⟩,Z1222,Z2060,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z650,Z4099,Z650,Z650⟩,(R (R Z1445 u76 76) u91 91),Z2309,Z3536⟩,⟨Z813,(R u95 Z1638 95),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3764⟩⟩,⟨⟨⟨Z282,Z3945,Z282,Z282⟩,(R u18 Z1087 18),(R u98 Z1938 98),Z2948⟩,⟨⟨(R u65 Z443 65),Z4029,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1254,(R Z2112 u97 97),Z3325⟩,⟨⟨Z692,Z4121,Z692,Z692⟩,Z1500,Z2345,Z3594⟩,⟨(R u18 Z886 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 (R Z900 u2 2) 18),Z1777,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z298 u66 66),Z3951,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),(R u98 Z1949 98),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z452 65),(R Z4034 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1282 u91 91),(R u34 Z2119 34),Z3337⟩,⟨⟨Z713,Z4128,Z713,Z713⟩,Z1506,Z2361,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R u34 Z1813 34),Z2762⟩,⟨⟨Z331,Z3970,Z331,Z331⟩,Z1156,Z2014,(R Z3016 u114 114)⟩,⟨⟨Z531,Z4054,Z531,Z531⟩,(R u82 Z1329 82),(R u59 Z2180 59),Z3424⟩,⟨⟨(R u95 Z767 95),Z4159,(R u95 Z767 95),(R u95 Z767 95)⟩,Z1539,Z2380,Z3651⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3913,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u82 Z1010 82),Z1875,(R Z2800 u114 114)⟩,⟨⟨Z382,Z3988,Z382,Z382⟩,Z1196,Z2046,Z3085⟩,⟨⟨Z626,Z4075,Z626,Z626⟩,Z1401,Z2240,Z3491⟩,⟨Z791,Z1617,(R Z2512 u51 51),Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3931 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1059,Z1905,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4015,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,Z2083,Z3223⟩,⟨⟨Z656,Z4106,Z656,Z656⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3553⟩,⟨(R Z824 u76 76),(R u34 (R u1 Z1666 1) 34),Z2664,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z906 82),(R u115 Z1782 115),Z2736⟩,⟨⟨Z307,Z3957,Z307,Z307⟩,(R u82 Z1114 82),(R (R Z1979 u47 47) u55 55),Z2978⟩,⟨⟨Z504,(R Z4039 u91 91),Z504,Z504⟩,(R u18 Z1293 18),(R u34 Z2134 34),Z3351⟩,⟨⟨Z720,Z4132,Z720,Z720⟩,Z1513,Z2365,Z3617⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3895 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z974 18),(R u98 Z1828 98),Z2778⟩,⟨⟨Z336,Z3976,Z336,Z336⟩,(R u95 Z1163 95),Z2021,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4060,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z1337,(R Z2192 u47 47),Z3451⟩,⟨⟨Z779,Z4163,Z779,Z779⟩,Z1545,(R (R Z2456 u47 47) u64 64),Z3670⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3917,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1025,Z1882,Z2859⟩,⟨⟨Z395,Z3996,Z395,Z395⟩,Z1202,Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z632,Z4079,Z632,Z632⟩,Z1411,Z2276,Z3498⟩,⟨Z795,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3741⟩⟩,⟨⟨⟨Z244,(R Z3938 u76 76),Z244,Z244⟩,Z1071,(R u34 Z1917 34),(R u59 Z2915 59)⟩,⟨⟨(R u1 Z424 1),Z4019,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1231,Z2094,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z663,Z4112,Z663,Z663⟩,(R u95 Z1475 95),Z2332,Z3572⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1715 34),(R u115 Z2679 115),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u115 Z1792 115),(R Z2749 u119 119)⟩,⟨⟨Z314,Z3961,Z314,Z314⟩,(R u82 Z1121 82),Z1985,Z2995⟩,⟨⟨Z517,(R Z4045 u91 91),Z517,Z517⟩,(R u18 Z1303 18),(R u98 Z2152 98),Z3372⟩,⟨⟨Z724,Z4139,Z724,Z724⟩,Z1526,Z2370,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3901 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z986 18),(R u98 Z1841 98),Z2783⟩,⟨⟨Z344,Z3980,Z344,Z344⟩,Z1182,Z2031,(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z574,Z4064,Z574,Z574⟩,(R u59 Z1356 59),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3460⟩,⟨⟨Z783,Z4167,Z783,Z783⟩,(R u127 (R u95 Z1583 95) 127),(R Z2461 u64 64),Z3686⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3922 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1039,Z1892,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z402,Z4007,Z402,Z402⟩,Z1215,Z2057,Z3177⟩,⟨⟨Z645,Z4093,Z645,Z645⟩,Z1438,(R (R Z2300 u47 47) u61 61),Z3521⟩,⟨Z807,(R u95 Z1634 95),(R u115 Z2624 115),Z3761⟩⟩,⟨⟨⟨Z275,Z3942,Z275,Z275⟩,(R u18 Z1081 18),(R u98 Z1932 98),(R u59 Z2928 59)⟩,⟨⟨(R u65 Z437 65),Z4024,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1242,Z2103,Z3319⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,(R u95 Z1485 95),Z2342,Z3582⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),Z2690,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u115 Z950 115),(R u34 Z1801 34),Z2755⟩,⟨⟨Z320,Z3965,Z320,Z320⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),Z3003⟩,⟨⟨Z524,(R Z4049 u91 91),Z524,Z524⟩,(R u82 Z1316 82),(R Z2166 u108 108),Z3395⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4147,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1534,Z2376,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z1855,Z2793⟩,⟨⟨Z361,(R Z3984 u91 91),Z361,Z361⟩,Z1189,Z2042,(R u59 Z3075 59)⟩,⟨⟨Z618,Z4069,Z618,Z618⟩,Z1394,Z2229,Z3465⟩,⟨Z787,(R u127 (R u95 Z1595 95) 127),(R (R Z2485 u111 111) u128 128),Z3704⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3926 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1048,(R Z1899 u97 97),Z2901⟩,⟨⟨Z406,Z4011,Z406,Z406⟩,Z1223,Z2063,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z651,Z4101,Z651,Z651⟩,Z1447,(R (R Z2323 u111 111) u125 125),Z3538⟩,⟨Z817,(R u95 Z1640 95),(R (R u115 Z2644 115) u123 123),Z3765⟩⟩,⟨⟨⟨Z287,Z3946,Z287,Z287⟩,(R u18 Z1089 18),(R u98 Z1942 98),Z2958⟩,⟨⟨(R u65 Z446 65),Z4030,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1259,(R Z2114 u97 97),Z3327⟩,⟨⟨Z694,Z4122,Z694,Z694⟩,Z1501,Z2356,Z3595⟩,⟨(R u18 Z887 18),Z1746,Z2700,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z901 82),(R u115 Z1778 115),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z300,Z3952,Z300,Z300⟩,(R u82 Z1107 82),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z459,(R Z4035 u91 91),Z459,Z459⟩,Z1286,(R u34 Z2125 34),Z3339⟩,⟨⟨Z717,Z4129,Z717,Z717⟩,Z1507,Z2362,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),(R u34 Z1814 34),Z2767⟩,⟨⟨Z332,Z3971,Z332,Z332⟩,(R u95 Z1157 95),Z2016,(R Z3017 u114 114)⟩,⟨⟨Z536,Z4055,Z536,Z536⟩,(R u82 Z1331 82),(R u59 Z2184 59),Z3434⟩,⟨⟨(R Z772 u111 111),Z4160,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1540,Z2435,Z3661⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3914,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1011 82),Z1877,(R Z2802 u114 114)⟩,⟨⟨Z383,Z3989,Z383,Z383⟩,Z1197,Z2047,Z3091⟩,⟨⟨Z628,Z4076,Z628,Z628⟩,Z1404,Z2241,Z3493⟩,⟨Z792,Z1620,(R u115 Z2525 115),Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3935 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1065,(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4016,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1228,Z2088,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z657,Z4109,Z657,Z657⟩,(R (R Z1471 u31 31) u61 61),Z2329,Z3560⟩,⟨(R Z826 u76 76),(R u34 (R u1 Z1668 1) 34),Z2665,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z907 82),(R u115 Z1789 115),Z2745⟩,⟨⟨Z308,Z3958,Z308,Z308⟩,(R u82 Z1115 82),(R (R Z1982 u47 47) u55 55),Z2989⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z4040 u91 91),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u18 Z1296 18),(R u34 Z2137 34),Z3352⟩,⟨⟨Z721,Z4136,Z721,Z721⟩,Z1515,Z2367,Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),(R u98 Z1829 98),Z2779⟩,⟨⟨Z340,Z3977,Z340,Z340⟩,(R u95 Z1166 95),Z2025,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4061,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,(R u59 Z1345 59),Z2211,Z3452⟩,⟨⟨Z780,Z4164,Z780,Z780⟩,Z1546,(R (R Z2458 u47 47) u64 64),Z3680⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3918 u76 76),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1027,Z1886,Z2875⟩,⟨⟨Z398,Z3997,Z398,Z398⟩,Z1211,Z2054,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z633,Z4081,Z633,Z633⟩,Z1413,Z2285,Z3500⟩,⟨Z796,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3756⟩⟩,⟨⟨⟨Z247,(R Z3939 u76 76),Z247,Z247⟩,Z1072,(R u34 Z1918 34),(R u59 Z2916 59)⟩,⟨⟨(R u1 Z426 1),Z4020,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1234,Z2096,(R Z3229 u128 128)⟩,⟨⟨Z664,Z4113,Z664,Z664⟩,(R u95 Z1476 95),Z2333,Z3574⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1716 34),(R u115 Z2680 115),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3857,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z922,(R Z1794 u97 97),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z315,Z3962,Z315,Z315⟩,Z1126,Z1991,Z2997⟩,⟨⟨Z518,(R Z4046 u91 91),Z518,Z518⟩,(R u18 Z1305 18),(R u98 Z2160 98),Z3375⟩,⟨⟨Z735,Z4140,Z735,Z735⟩,Z1530,Z2371,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3902,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),(R Z1850 u108 108),Z2787⟩,⟨⟨Z346,Z3981,Z346,Z346⟩,Z1184,Z2039,Z3071⟩,⟨⟨Z575,Z4065,Z575,Z575⟩,(R u59 Z1357 59),(R (R Z2222 u111 111) u123 123),Z3462⟩,⟨Z784,(R u127 (R u95 Z1588 95) 127),Z2476,Z3688⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z3923 u76 76) u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1043,Z1893,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z403,Z4008,Z403,Z403⟩,Z1217,Z2058,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z646,Z4095,Z646,Z646⟩,(R (R Z1441 u76 76) u91 91),(R (R Z2302 u47 47) u61 61),Z3525⟩,⟨Z811,(R u95 Z1635 95),(R u115 Z2630 115),Z3762⟩⟩,⟨⟨⟨Z276,Z3943,Z276,Z276⟩,(R u18 Z1082 18),(R u98 Z1936 98),Z2946⟩,⟨⟨(R u65 Z440 65),Z4025,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1247,Z2106,Z3321⟩,⟨⟨Z679,Z4119,Z679,Z679⟩,Z1490,Z2343,Z3589⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z2691,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u115 Z953 115),(R u34 Z1802 34),Z2756⟩,⟨⟨Z328,Z3966,Z328,Z328⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),Z3004⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,(R u82 Z1319 82),Z2170,Z3397⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4149,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1535,Z2377,Z3641⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R u82 Z1007 82),Z1866,Z2794⟩,⟨⟨Z362,Z3985,Z362,Z362⟩,Z1190,Z2043,(R u59 Z3079 59)⟩,⟨⟨Z621,Z4070,Z621,Z621⟩,Z1395,Z2230,Z3467⟩,⟨Z788,(R u127 (R u95 Z1599 95) 127),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3706⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3928 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,(R Z1900 u97 97),Z2904⟩,⟨⟨(R u1 Z408 1),Z4012,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1224,Z2064,Z3220⟩,⟨⟨Z652,Z4103,Z652,Z652⟩,Z1453,(R Z2324 u111 111),Z3540⟩,⟨Z818,Z1644,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3767⟩⟩,⟨⟨⟨Z288,Z3947,Z288,Z288⟩,(R u18 Z1094 18),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4031,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1268,(R Z2115 u97 97),Z3328⟩,⟨⟨Z695,Z4123,Z695,Z695⟩,Z1502,Z2357,Z3596⟩,⟨(R u18 Z890 18),Z1751,Z2710,Z3826⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
