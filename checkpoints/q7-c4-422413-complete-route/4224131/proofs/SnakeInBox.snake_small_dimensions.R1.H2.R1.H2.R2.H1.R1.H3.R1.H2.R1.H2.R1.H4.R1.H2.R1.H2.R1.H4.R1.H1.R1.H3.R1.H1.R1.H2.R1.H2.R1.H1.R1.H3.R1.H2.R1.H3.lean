import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2573165 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 1414163272303001626) (lf 132506789404873) (lf 95667980976156)) (node (lf 50031738707987) (lf 117661570236615) (lf 133605898215603) (lf 102266795671606)) (node (lf 127005338443943) (lf 6241853525) (lf 3547567) (lf 14362124374)) (node (lf 63225878470707) (lf 68725987057749) (lf 3539291) (lf 63225878470707))) (node (node (lf 13892968591) (lf 68723570860061) (lf 129207851638955) (lf 10603487262)) (node (lf 121506840682637) (lf 129207314800843) (lf 139104664576181) (lf 113262180548666)) (node (lf 32438747504683) (lf 1540279456911376406) (lf 3309863) (lf 138553095848026)) (node (lf 16443154611) (lf 123709890863261) (lf 3342697) (lf 16443154611))) (node (node (lf 30238650343447) (lf 175926223011896) (lf 139104127639757) (lf 136350046027806)) (node (lf 88521357631641) (lf 647243) (lf 68727329235005) (lf 123158187999296)) (node (lf 7315234859) (lf 66526963769369) (lf 3440955) (lf 16242221170)) (node (lf 100617327796375) (lf 128658297356515) (lf 3375481) (lf 100617327796375))) (node (node (lf 117658348617879) (lf 811075) (lf 1974385) (lf 100067235512366)) (node (lf 368681) (lf 63227757764691) (lf 2040033) (lf 16241279043)) (node (lf 96768768688270) (lf 1558296054712582170) (lf 3162439) (lf 138554572243056)) (node (lf 106115288719541) (lf 6913024071) (lf 100065759117336) (lf 106115288719541)))) (node (node (node (lf 335897) (lf 846779546229620890) (lf 8855486620552901755048) (lf 10469531676)) (node (lf 120407194837147) (lf 14564270279) (lf 133605831098546) (lf 117659958689846)) (node (lf 126455515512999) (lf 14832804051) (lf 3391773) (lf 131955757547606)) (node (lf 133603213615283) (lf 123709890978005) (lf 3408225) (lf 133603213615283))) (node (node (lf 5570224147) (lf 106115557187765) (lf 129758144315562) (lf 105563719991326)) (node (lf 1302559) (lf 1053962173398221003) (lf 2039929) (lf 12483076154)) (node (lf 102816082665643) (lf 118211661586583) (lf 3326251) (lf 128657893703776)) (node (lf 12685058197) (lf 9298167940976408625308) (lf 3211631) (lf 12685058197))) (node (node (lf 30238650327059) (lf 21475369016) (lf 9298240007367613317292) (lf 12482723875)) (node (lf 123705863954585) (lf 113813011087502) (lf 1711436585126035516) (lf 128655746220096)) (node (lf 15906218155) (lf 123709622509769) (lf 3375425) (lf 16913309820)) (node (lf 100617260679318) (lf 860261) (lf 3506553) (lf 100617260679318))) (node (node (lf 828750302635278484) (lf 1876169) (lf 132507057856689) (lf 113261375242286)) (node (lf 1482921) (lf 102158438020455122562727954) (lf 1843393) (lf 119860592590926)) (node (lf 132503030849709) (lf 990912328639266970) (lf 3342667) (lf 132503030849709)) (node (lf 106115288719513) (lf 128108608643239) (lf 113259898847256) (lf 106115288719513)))) (node (node (node (lf 1400975) (lf 102816283967642) (lf 7315742795) (lf 123155772080156)) (node (lf 12550660251) (lf 1663051) (lf 68727597867061) (lf 126456051843126)) (node (lf 11879653543) (lf 16443449557) (lf 3440927) (lf 123159932829786)) (node (lf 133053390684339) (lf 139103053766869) (lf 3539297) (lf 133053390684339))) (node (node (lf 1220629) (lf 103916399599773) (lf 68726792478765) (lf 119857371365406)) (node (lf 19193389082) (lf 7315497035) (lf 1693419988130267192) (lf 131953878499386)) (node (lf 129205167038635) (lf 118211594469526) (lf 3326259) (lf 138553498501216)) (node (lf 30239992635415) (lf 15101305049) (lf 3391859) (lf 30239992635415))) (node (node (lf 47830836371463) (lf 12953559201) (lf 925743) (lf 14630469667)) (node (lf 123708011454621) (lf 6510207053) (lf 139104664395965) (lf 138551351017536)) (node (lf 15906218125) (lf 136903762043033) (lf 3522881) (lf 136354877866086)) (node (lf 35737953558569) (lf 1908965) (lf 3375485) (lf 35737953558569))) (node (node (lf 972878685320454294) (lf 125358554317000) (lf 1990771) (lf 11677769774)) (node (lf 1876149) (lf 133605361377491) (lf 3195139) (lf 126457662455886)) (node (lf 1080961229026328744) (lf 1810525) (lf 3408215) (lf 1080961229026328744)) (node (lf 136901614297241) (lf 127558852821158) (lf 15369175064) (lf 136901614297241)))) (node (node (node (lf 1663147) (lf 35738222026781) (lf 7181459499) (lf 131951865233436)) (node (lf 1286173) (lf 129206509478091) (lf 139104933028083) (lf 136351656640566)) (node (lf 15637815465) (lf 48934106587159) (lf 3227941) (lf 128657491050586)) (node (lf 7852236853) (lf 139103053766813) (lf 3342691) (lf 7852236853))) (node (node (lf 116560313417877) (lf 106115557073053) (lf 110016382146554406048989228) (lf 126454441230366)) (node (lf 87971601793174) (lf 14832738507) (lf 16712016089) (lf 12885450816)) (node (lf 15772016811) (lf 53332287348761) (lf 3506487) (lf 15705350250)) (node (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 3277173) (lf 1396146124410372118))) (node (node (lf 118208171548823) (lf 869298094524989600) (lf 843855) (lf 16107044899)) (node (lf 319523) (lf 7584096333) (lf 2072817) (lf 15033172035)) (node (lf 97318524510351) (lf 1794139) (lf 3227973) (lf 136355146301546)) (node (lf 66524279136281) (lf 7047274595) (lf 3383707) (lf 66524279136281))) (node (node (lf 50031738724379) (lf 118211393167559) (lf 1666395641519816754) (lf 131953073193006)) (node (lf 56628540153895) (lf 133055538446547) (lf 3326211) (lf 136353267253326)) (node (lf 1466419) (lf 53332555816989) (lf 3359067) (lf 1466419)) (node (lf 33539064487963) (lf 1908841) (lf 133051108442136) (lf 33539064487963))))) (node (node (node (node (lf 2617434119) (lf 1414163272302936090) (lf 132506789404841) (lf 100066027552796)) (node (lf 10404369013426366930962) (lf 126457663258823) (lf 134156727894226) (lf 105565330604086)) (node (lf 127005875314855) (lf 7852466261) (lf 3383707) (lf 15369683030)) (node (lf 92487031319405306755432466) (lf 68725987057741) (lf 3244381) (lf 92487031319405306755432466))) (node (node (lf 113811198828687) (lf 68723839311925) (lf 129758144512202) (lf 95668115193886)) (node (lf 121508719763613) (lf 14698537163) (lf 134706483601589) (lf 117660227125306)) (node (lf 58827831894059) (lf 1540278906820018198) (lf 3326247) (lf 15033213024)) (node (lf 12685090997) (lf 139103322218653) (lf 3244397) (lf 12685090997))) (node (node (lf 47830836387863) (lf 175926223011896) (lf 139104127639725) (lf 138549069316126)) (node (lf 106113677910173) (lf 647239) (lf 1711436585663037532) (lf 12885729344)) (node (lf 7315365933) (lf 123709622509781) (lf 3506491) (lf 16643981413)) (node (lf 101167352135846) (lf 133056343867619) (lf 3408249) (lf 101167352135846))) (node (node (lf 117659959230615) (lf 1459221260487196738) (lf 7584194665) (lf 102266258800686)) (node (lf 434217) (lf 63228026216531) (lf 2040001) (lf 16643981379)) (node (lf 96768768655502) (lf 1558295504352788506) (lf 3211591) (lf 136355683172466)) (node (lf 101717107974297) (lf 6913024039) (lf 102264782405656) (lf 101717107974297)))) (node (node (node (lf 1171597) (lf 103366643826858) (lf 9150666052578913616040) (lf 113260167282716)) (node (lf 12550643867) (lf 15638012103) (lf 2007157) (lf 119858981978166)) (node (lf 126456052383911) (lf 16443416787) (lf 3490077) (lf 133055269191766)) (node (lf 133603213631667) (lf 123709890977997) (lf 3440993) (lf 133603213631667))) (node (node (lf 3422773267) (lf 106115557187757) (lf 129207784521898) (lf 10603749406)) (node (lf 157232243359766) (lf 1679437) (lf 66528306077785) (lf 15369453626)) (node (lf 11745468587) (lf 118761685926086) (lf 3359023) (lf 131956428636256)) (node (lf 16443220149) (lf 1843297) (lf 3285391) (lf 16443220149))) (node (node (lf 47830836371475) (lf 175926223011896) (lf 925803) (lf 12885426211)) (node (lf 123708011454623) (lf 13893189774) (lf 16980549869) (lf 131954281152576)) (node (lf 12685025453) (lf 123709622509721) (lf 3408193) (lf 128658296356966)) (node (lf 1515577) (lf 893029) (lf 3539321) (lf 1515577))) (node (node (lf 972865490711134356) (lf 1745101) (lf 16175177905) (lf 117659421818926)) (node (lf 1876137) (lf 120410953392339) (lf 1135043461647171776) (lf 123159127523406)) (node (lf 106114751783081) (lf 120960977617050) (lf 3162451) (lf 106114751783081)) (node (lf 136902151184567) (lf 128108608413863) (lf 117657945423896) (lf 136902151184567)))) (node (node (node (lf 1663119) (lf 1548349) (lf 7315742763) (lf 15369207836)) (node (lf 14698143899) (lf 58829979639883) (lf 112434528969722038816768052) (lf 128655075131446)) (node (lf 12416524455) (lf 16443482325) (lf 3490079) (lf 14630559834)) (node (lf 1482805) (lf 121510733455517) (lf 3162467) (lf 1482805))) (node (node (lf 99516339658901) (lf 139100906021037) (lf 68727060930637) (lf 123155906297886)) (node (lf 19193389078) (lf 761933) (lf 1693419988130136120) (lf 133053390143546)) (node (lf 15772000427) (lf 1777753) (lf 3359031) (lf 15435874405)) (node (lf 1396146674501828646) (lf 15101304993) (lf 3424627) (lf 1396146674501828646))) (node (node (lf 47832447049751) (lf 106115288670369) (lf 876647) (lf 15033172003)) (node (lf 1008894837821505688) (lf 7584096335) (lf 139104127525053) (lf 13825065027)) (node (lf 1433647) (lf 123709622493337) (lf 3547567) (lf 138553901154406)) (node (lf 35737953558553) (lf 1941733) (lf 3391869) (lf 35737953558553))) (node (node (lf 1269787) (lf 1630279) (lf 64329148555315) (lf 15369355310)) (node (lf 125356406571176) (lf 119861130461395) (lf 3227907) (lf 128656685744206)) (node (lf 1080969475564880044) (lf 53332555817045) (lf 3424599) (lf 1080969475564880044)) (node (lf 9150449853405433594024) (lf 1044962122311188646) (lf 126454038577176) (lf 9150449853405433594024)))) (node (node (node (lf 909820593553129612) (lf 68723839311931) (lf 130307900334283) (lf 133051376877596)) (node (lf 10478164998020038606868) (lf 13893214411) (lf 136905641320661) (lf 138550679928886)) (node (lf 15637881001) (lf 1540279456911474758) (lf 3260709) (lf 131956025983066)) (node (lf 12416622771) (lf 139103322218709) (lf 3359079) (lf 12416622771))) (node (node (lf 1237015) (lf 139100905971869) (lf 139104396091627) (lf 128653464518686)) (node (lf 87971601793166) (lf 15906480331) (lf 16712016057) (lf 113262583201856)) (node (lf 15772115115) (lf 66526426882073) (lf 3522871) (lf 16107044965)) (node (lf 101717107957927) (lf 106994141352965631956762658) (lf 3309941) (lf 101717107957927))) (node (node (lf 118209782161559) (lf 581699) (lf 843823) (lf 16241279011)) (node (lf 352291) (lf 794701) (lf 2072801) (lf 15435874371)) (node (lf 97318524477583) (lf 51133398278171) (lf 3260741) (lf 138554169589866)) (node (lf 66524816023605) (lf 57731273482279) (lf 85772107743256) (lf 66524816023605))) (node (node (lf 32437673615379) (lf 127007486189767) (lf 1666395641519685682) (lf 133052584837166)) (node (lf 30239724199943) (lf 1744981) (lf 3350935) (lf 138552290541646)) (node (lf 32439284441139) (lf 68725718605909) (lf 3391835) (lf 32439284441139)) (node (lf 33539064422427) (lf 66527500754985) (lf 136349643374616) (lf 33539064422427))))) (node (node (node (node (lf 4764917767) (lf 1414162721943142426) (lf 136904835915977) (lf 102265050841116)) (node (lf 10671595675) (lf 126458200129735) (lf 134156727894194) (lf 12214362166)) (node (lf 127005875364007) (lf 7852499029) (lf 3244315) (lf 126458199326806)) (node (lf 102816619602099) (lf 68725987057693) (lf 3318163) (lf 102816619602099))) (node (node (lf 1812127763) (lf 68723839311917) (lf 129758144512170) (lf 100066161770526)) (node (lf 121508719730837) (lf 15772278987) (lf 9298262528114529304756) (lf 119859250413626)) (node (lf 10994736874783114616866) (lf 119311441748167) (lf 3244331) (lf 15369764960)) (node (lf 12416622741) (lf 139103053717661) (lf 3309933) (lf 12416622741))) (node (node (lf 30238247673863) (lf 175926223011896) (lf 130307900154029) (lf 11677319203)) (node (lf 123705863954589) (lf 5302214727) (lf 1711436585663037500) (lf 15369502784)) (node (lf 11879686315) (lf 136903762043093) (lf 3522875) (lf 16644874360)) (node (lf 101167352135830) (lf 133056612303075) (lf 3424633) (lf 101167352135830))) (node (node (lf 117659959279767) (lf 1679561) (lf 925805) (lf 105564793733166)) (node (lf 10773348927599370633250) (lf 102157552558725185994768402) (lf 1974497) (lf 16912449603)) (node (lf 96218677297294) (lf 121510733439179) (lf 3342663) (lf 138554706460786)) (node (lf 136901614297269) (lf 13208337187768711561254) (lf 105563317338136) (lf 136901614297269)))) (node (node (node (lf 1663117) (lf 103366643826842) (lf 1925227) (lf 117658213859356)) (node (lf 14698127515) (lf 15638143177) (lf 68727597867123) (lf 123157516910646)) (node (lf 1384489) (lf 14295916693) (lf 3359007) (lf 136353804124246)) (node (lf 102266796671155) (lf 139103322218715) (lf 3490145) (lf 102266796671155))) (node (node (lf 5570256915) (lf 103916399665309) (lf 1941613) (lf 113260301500446)) (node (lf 157232243359766) (lf 630859) (lf 66528305946681) (lf 126456320278586)) (node (lf 129204361732267) (lf 118761685926038) (lf 3277107) (lf 133055940280416)) (node (lf 9002857885867424759956) (lf 6510321753) (lf 3309935) (lf 9002857885867424759956))) (node (node (lf 47832446984211) (lf 12953559225) (lf 925799) (lf 13825064995)) (node (lf 106113677893785) (lf 13893157006) (lf 16980484317) (lf 133053792796736)) (node (lf 15906250925) (lf 136903762043081) (lf 3440961) (lf 131956831289446)) (node (lf 35737953558581) (lf 958565) (lf 3187075) (lf 35737953558581))) (node (node (lf 7969822190145161576596) (lf 1876173) (lf 16175145137) (lf 119858445107246)) (node (lf 1482925) (lf 133605092925651) (lf 3162371) (lf 13825253454)) (node (lf 132503030849705) (lf 120960977551514) (lf 3342675) (lf 132503030849705)) (node (lf 101717107875993) (lf 127008828350631) (lf 119856968712216) (lf 101717107875993)))) (node (node (node (lf 1400987) (lf 35738222026805) (lf 59930564976683) (lf 126454307012636)) (node (lf 120409073901723) (lf 12175328513094859710530) (lf 112434676543674628493180980) (lf 131953610063926)) (node (lf 15637749927) (lf 14832803989) (lf 3522847) (lf 15369715802)) (node (lf 4094074931) (lf 139103053766861) (lf 3260771) (lf 4094074931))) (node (node (lf 117108525703317) (lf 139100906021021) (lf 68727060930605) (lf 10604027934)) (node (lf 88521357615255) (lf 893005) (lf 1693419987324829752) (lf 136351925076026)) (node (lf 12550791339) (lf 53332287348821) (lf 3408183) (lf 15436914790)) (node (lf 1396146674501828630) (lf 123709823844512) (lf 3506547) (lf 1396146674501828630))) (node (node (lf 47832446984199) (lf 12953526449) (lf 876623) (lf 15435874339)) (node (lf 1008911880453079196) (lf 794703) (lf 1139544861982818492) (lf 14362001475)) (node (lf 3154468903) (lf 123709622395033) (lf 3178821) (lf 131957099724906)) (node (lf 66524816023607) (lf 2007269) (lf 3416479) (lf 66524816023607))) (node (node (lf 32437673631771) (lf 56630687948871) (lf 64329148424243) (lf 126455514972206)) (node (lf 1368103) (lf 133055269994707) (lf 3285391) (lf 131955220676686)) (node (lf 1080969475564880040) (lf 53332555817037) (lf 3490135) (lf 1080969475564880040)) (node (lf 9150449853405299277976) (lf 127558852591782) (lf 128653061865496) (lf 9150449853405299277976)))) (node (node (node (lf 11745353871) (lf 68723570860085) (lf 130307900334251) (lf 136349911810076)) (node (lf 1279072875734867994) (lf 129207314784459) (lf 136905641320629) (lf 105565599039546)) (node (lf 1044936280432255142) (lf 12617969311018801217558) (lf 3309861) (lf 133055537627226)) (node (lf 12685058227) (lf 123709890928797) (lf 3211625) (lf 12685058227))) (node (node (lf 17044108140563) (lf 9298023808193998979228) (lf 132507057873101) (lf 131951999451166)) (node (lf 87971601760398) (lf 15906611405) (lf 1121530463204868280) (lf 117660629778496)) (node (lf 1417261) (lf 66526963769429) (lf 3359035) (lf 16108003440)) (node (lf 101717107957911) (lf 106994141370980030466244642) (lf 3342709) (lf 101717107957911))) (node (node (lf 118209782210711) (lf 614467) (lf 647215) (lf 16643981347)) (node (lf 417827) (lf 925793) (lf 2072769) (lf 15704342595)) (node (lf 96218744414351) (lf 1558296054712647754) (lf 3293509) (lf 133057014022256)) (node (lf 66524816023593) (lf 7047274567) (lf 86871619387416) (lf 66524816023593))) (node (node (lf 50029859659795) (lf 127008023060679) (lf 1666395090623021106) (lf 136351119769646)) (node (lf 88859811084653856798556166) (lf 6241820755) (lf 3449251) (lf 119861129461846)) (node (lf 63225610018867) (lf 68725718605901) (lf 3440987) (lf 63225610018867)) (node (lf 32439015923739) (lf 66528037642281) (lf 138548666662936) (lf 32439015923739))))) (node (node (node (node (lf 4765048839) (lf 103916399583387) (lf 136904835915945) (lf 105563585773596)) (node (lf 102815008792731) (lf 126458200178887) (lf 134156727763122) (lf 113261912113206)) (node (lf 100067236446375) (lf 14564368595) (lf 3375389) (lf 128657222615126)) (node (lf 133602945179827) (lf 105180088500219139439820828) (lf 3375457) (lf 133602945179827))) (node (node (lf 3422740499) (lf 68723839311901) (lf 1062978719843958954) (lf 102265185058846)) (node (lf 8117414155484147122316) (lf 15772377291) (lf 9298276040562678857908) (lf 123157785346106)) (node (lf 10994736881380184383522) (lf 119311441649815) (lf 3309867) (lf 126458870415456)) (node (lf 16443187381) (lf 9298154428528259072156) (lf 3342701) (lf 16443187381))) (node (node (lf 47832447000599) (lf 21475369020) (lf 9298226494919463764140) (lf 12214255651)) (node (lf 106113677910169) (lf 13893189830) (lf 1711436585662906428) (lf 126456722931776)) (node (lf 12684992683) (lf 119311441764505) (lf 3350935) (lf 16912449637)) (node (lf 101167352037526) (lf 827491) (lf 3449251) (lf 101167352037526))) (node (node (lf 1253401) (lf 1745097) (lf 925801) (lf 11677491246)) (node (lf 1417385) (lf 102158438002440724053245970) (lf 1974465) (lf 117661569302606)) (node (lf 106114751783085) (lf 120960977617098) (lf 3162443) (lf 138555109113976)) (node (lf 106115288719529) (lf 128108608643271) (lf 10201096216) (lf 106115288719529)))) (node (node (node (lf 1269903) (lf 103366643761306) (lf 7315742819) (lf 119857237147676)) (node (lf 120409073885339) (lf 127557845983430) (lf 68727597867093) (lf 15369420854)) (node (lf 3825541159) (lf 14832836821) (lf 3408159) (lf 138552827412566)) (node (lf 133053122248883) (lf 123709890977949) (lf 3514795) (lf 133053122248883))) (node (node (lf 5570453523) (lf 139100906021045) (lf 68727060930667) (lf 117658348077086)) (node (lf 157232243359766) (lf 6241755211) (lf 1693419988130267224) (lf 128655343566906)) (node (lf 12550774955) (lf 118761685827734) (lf 3309875) (lf 136354475212896)) (node (lf 1499191) (lf 193520556802136) (lf 3359091) (lf 1499191))) (node (node (lf 30238650327047) (lf 106115557105825) (lf 925775) (lf 14362001443)) (node (lf 123705863938201) (lf 113813011087502) (lf 16980484285) (lf 136352327729216)) (node (lf 15906349229) (lf 119311441666201) (lf 3506497) (lf 133056342933606)) (node (lf 66524279136309) (lf 1876195) (lf 3219847) (lf 66524279136309))) (node (node (lf 972878684850667668) (lf 1876181) (lf 132506990739632) (lf 123156980039726)) (node (lf 1876141) (lf 133605361361107) (lf 3187075) (lf 15369617486)) (node (lf 132504104607919) (lf 120410617757850) (lf 3359063) (lf 132504104607919)) (node (lf 136901614297257) (lf 127558852821190) (lf 123155503644696) (lf 136901614297257)))) (node (node (node (lf 1663131) (lf 35738222026797) (lf 7181459531) (lf 128653330300956)) (node (lf 14698373275) (lf 120410416455883) (lf 112434676557187076642734132) (lf 133053121708086)) (node (lf 12416589993) (lf 1761367) (lf 3178789) (lf 126458467762266)) (node (lf 7852171315) (lf 121510733389981) (lf 3309923) (lf 7852171315))) (node (node (lf 117110136348821) (lf 106115557138589) (lf 68726792233005) (lf 15369224222)) (node (lf 88521357615247) (lf 7315628109) (lf 16712114409) (lf 138550948364346)) (node (lf 129205167055019) (lf 66526963769431) (lf 3424567) (lf 15704342629)) (node (lf 1396146674501730326) (lf 1859683) (lf 3539315) (lf 1396146674501730326))) (node (node (lf 100615985504407) (lf 12953526433) (lf 876591) (lf 15704342563)) (node (lf 1008911880453062808) (lf 925775) (lf 2072825) (lf 14630469699)) (node (lf 166029410254886) (lf 9150593986187843240136) (lf 3195205) (lf 133056611369066)) (node (lf 66524279136297) (lf 1892455) (lf 3539325) (lf 66524279136297))) (node (node (lf 50029859676187) (lf 12027736546106338197510) (lf 1666395641519816786) (lf 128654538260526)) (node (lf 30239724216359) (lf 133055538430163) (lf 3293443) (lf 133054732320846)) (node (lf 1080969475564863656) (lf 68725987057755) (lf 3539287) (lf 1080969475564863656)) (node (lf 1531963) (lf 127008761233574) (lf 131951596797976) (lf 1531963)))) (node (node (node (lf 13892837519) (lf 68723570860077) (lf 130307900137643) (lf 138548935098396)) (node (lf 103914654638221) (lf 14698520779) (lf 139104664576213) (lf 12482797626)) (node (lf 1400875) (lf 1540279456911474710) (lf 3326245) (lf 136354072559706)) (node (lf 12148170901) (lf 139103322218701) (lf 3309929) (lf 12148170901))) (node (node (lf 17044108140551) (lf 1581121) (lf 132507057873069) (lf 133051511095326)) (node (lf 87421510402190) (lf 1695823) (lf 2072701) (lf 119859653066816)) (node (lf 4094009387) (lf 66526426865689) (lf 3391803) (lf 16241279077)) (node (lf 101717107859607) (lf 133606435250403) (lf 3252619) (lf 101717107859607))) (node (node (lf 100066162573463) (lf 680003) (lf 13503521123394619293742) (lf 16912449571)) (node (lf 811043) (lf 1728595) (lf 2040049) (lf 16107044931)) (node (lf 96768768688294) (lf 1558296054712647706) (lf 3342661) (lf 136355548954736)) (node (lf 66524816023577) (lf 7047274535) (lf 95667712540696) (lf 66524816023577))) (node (node (lf 50031738740763) (lf 127008023109831) (lf 134706483716275) (lf 138550143057966)) (node (lf 100617059377319) (lf 7852433491) (lf 3514795) (lf 123159664394326)) (node (lf 63225878454323) (lf 68725718605853) (lf 3490139) (lf 63225878454323)) (node (lf 1414163272303001642) (lf 13282160193960349040680) (lf 86871887822876) (lf 1414163272303001642))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1be23b4c2f10655 0x1dae3af872f05a6 0x1db6226844f0de1 0x1dbe3a684510ce9) (w 0x1dbc226845b0cf1 0x166e2ec859a8edf 0x15243b8c5d90a19 0xb2a3bac0af0ee7)) (q (w 0x1de621487778022 0xd042f9477b8532 0x1dfe2ec85488efb 0x17da3c0c773048d) (w 0x1e0e3af872b0682 0x15423c2c07f015d 0x1e1e12485518a02 0x1df63a8877d0e4d))) (q (q (w 0x144c12484ff0a9d 0x1e2e2e385c48f13 0x1fc353478d8a9a 0x1e461df83ee8f1f) (w 0x9c23c9c44d0e4d 0x17642954795869e 0x1e5e2e3858a8a57 0x1fc35647998b8a)) (q (w 0x1dc42c3479b8e2e 0x17023cfc0b30f3b 0xa9416347a18bb2 0x1e962ec85868f47) (w 0x18f229ec5d90a79 0x153412447a785ba 0x12cc3d4c5c509fa 0x1eb62e3854c8f57)))) (q (q (q (w 0x9c414c84cb0ef1 0x1caa3d7c3d504f2 0x1ebc3d147938f26 0x114433547a3893e) (w 0x454079812d0f5f 0xf5413d83f707de 0x1ece22687048f63 0x136438484a10f62)) (q (w 0x127c14c8271084a 0x132c3d1842307aa 0x1e863d085328f63 0x1eca3dac2a106cd) (w 0x1e8c38487b1077e 0x9cc16347a389b2 0x1ede13f82c68f63 0x1d523dcc1150815))) (q (q (w 0xa6c13847bb85ba 0x1efe00782ca8f7b 0x1f0e15187c186da 0xb2a3e2c2a50ef1) (w 0x140428a47c78532 0x10923e4c0b10a2b 0x4dc0b247cb823e 0x1f3e16e872e8f9b)) (q (w 0x18623e8c2dd0e35 0x1dba3e9c71b06f2 0x14c3c247d589b2 0x1f6610c86188faf) (w 0x1caa3edc2730599 0xb7435847dd889a 0x13643f0c6a70fbf 0x1f9601d81c48fc7))))) (q (q (q (q (w 0x1b2a3f3c07f0161 0x114c3a647e985ba 0x46c0e147eb8896 0x2fa3f6c10307ea) (w 0x7540d947ef80ba 0x1fce10d82428fe3 0x10a23fac1a7094d 0x10fc3fbc1610026)) (q (w 0x2ca3fcc12d02d2 0x66c0c647fb8082 0x1ffe29e85488ffb 0x86c122880183fe) (w 0x160c2df85589007 0xfc21c3c38704c6 0x1dcc0594559820a 0x17542c44583848e))) (q (q (w 0x8c37348058ba6 0x201e05c80bb00b2 0x1982404c0230175 0x7433f480b803a) (w 0x203e28185d0901b 0x153c408c58f0b19 0x13f627e85369027 0x14de2e985d50a95)) (q (w 0x17642bc4815848e 0x150a40cc587102f 0x175429f481b89fe 0x15fa40ec50f0a7f) (w 0x234352481b9036 0x205c2e8481f8116 0x98c27d855e9043 0xe6c13848238a3e)))) (q (q (q (w 0xa5c1b6439f873e 0xd1c3ca4825872a 0x209e00f86ea8f2b 0x20a637580230cdd) (w 0x12ca415c5d90a65 0x20ac2a4482d8f1a 0x802418c1b7105f 0x13fc29c483382f2)) (q (w 0x20de28981b7106b 0x144441cc5c70ae5 0x15ba41ec3211077 0x13f4288483f8bb2) (w 0x1a240ea870c9083 0x4140e448438d7a 0xe561ca8270908b 0x1a3434483370d31))) (q (q (w 0x212641f8586908f 0x17542e9484b8642 0x13fe27f8512909b 0x1cba289c77f0add) (w 0x213e34686c103aa 0x244428c01f0175 0x2156011816090a7 0x146c0c184f50a59)) (q (w 0x146e38180f289eb 0x3ca296c55504c5 0x113c31648578e92 0x116c1ff48598c7a) (w 0x113c35d485b88a2 0x147a42fc6cb10bb 0x59227dc0e509f6 0x3c0b2451f8042)))))) (q (q (q (q (q (w 0x218e151836c90c3 0x1212432c01d0175 0x82a433c3cf07aa 0x91a434c20d002a) (w 0x4dc0af486b9026 0x21be00e80be90db 0x7c35d48718122 0x21d609b842890e7)) (q (w 0x14d243bc023017d 0x21e60dc82010a7e 0x109224cc4990909 0x17542bd487b877e) (w 0x122243fc57110fb 0x21040554881877e 0x221613f82cc9107 0xb32055c5150155))) (q (q (w 0x29401c48878042 0xb1a052c1a9062a 0x2ca0d4c2cd0026 0xa6c1654315907a) (w 0x18f4225863a9113 0x223608283f49117 0x64447c10502c9 0xb3416582851123)) (q (w 0x116431648938042 0xb8c38b48958c72 0x115431d48978e9e 0x86430f48998c5a) (w 0x864359489b8436 0x4d40b2489d8c36 0x1804113867e913f 0x185c113875a9143)))) (q (q (q (w 0x229622e86ba9147 0x1e2405948a78cca 0x1b9c22c87049153 0xf3c1ea84829157) (w 0x22be09a8160915b 0x111421348b18042 0x1d52459c299025a 0x82a45ac453089a)) (q (w 0x19e245bc229030a 0x19da45cc75508ae 0x22e645c84510896 0x22ee00b84290789) (w 0x22f633583370cf9 0x19bc45fc4570e51 0x1cc41bf87109183 0x100414748c38c22))) (q (q (w 0x51c0a78428851f 0x231e2a48248918b 0x171c2d948c98a06 0x16ba2a0c5410b67) (w 0x232e2a485c78bb2 0x8f2466c0c10171 0x14dc12240a38146 0x89c468c4c7119f)) (q (w 0x131c40785ae91a7 0x203e2e084b48b5f 0x83246ac2dd0e11 0x170a46bc19b0346) (w 0x1ffc10048d9909a 0x173427648db848a 0x237e1fc84b091bb 0x16c2470c48d0c81))))) (q (q (q (q (w 0x75436445b18baa 0x238432148e38eb2 0x13bc276800091c3 0x13be15182ca89db) (w 0x12d2472c48d08f5 0x91a3d0c1b70f42 0x205426348e78436 0x23ae18483a891d3)) (q (w 0x17ea464c8c90a65 0x80a476c1d303aa 0x48c33e48ef8ffe 0x75433248f18d6a) (w 0x14042a248f38cc2 0xf0e1e783c28a03 0x10aa2a2c53d0ba1 0x1caa47ac015002e))) (q (q (w 0x4c21548f785ae 0x75412448f98022 0x23f616e86f491f7 0x59247fc43b0849) (w 0x17da480c0f5023e 0x754314490385ba 0x241e0c0847c920b 0x1baa1cac3910729)) (q (w 0x9e4163490991fa 0x220e44181b49217 0x24360a3814b02c1 0x802487c11102c1) (w 0x1eb412249118302 0x244e16e875c8f5b 0x15542b5c5cd0ad5 0xb9613182e5122b)))) (q (q (q (w 0x1bea2b3c5cd0acd 0xa841b74917891a 0x246e1fc83f29233 0x132248ec0f5036d) (w 0x764367491f885e 0x248e13c832e9243 0xdba492c2d70d95 0x44c0e2492785e2)) (q (w 0x9fc16749298212 0x24b61c582709257 0x9c2497c2210c0d 0x8c1654931861e) (w 0x24d614b82709267 0x9c249bc0ed02ed 0x249249cc3430692 0xe24496492589ca))) (q (q (w 0x5d407381729277 0x5d62d7847a82e7 0x5922d7c48b0961 0x24a40e4493d8272) (w 0x140c2e884c8927f 0x446e85548a07 0x6ac25348dd84c6 0x62c0e4494189a2)) (q (w 0x25160c582109287 0x1832411c82301c9 0xf024a3c6fd00f2 0xa2414043c1879e) (w 0x21ae43583ae9293 0x19a44a5c2d70cf1 0x253e1898482929b 0xb1a4a8c2ef06d6))))))) (q (q (q (q (q (q (w 0x13d407249538542 0x141e283809c89eb 0x2bc4aac79d075d 0xdbc15c836a92af) (w 0x256e02180ae92b3 0xf0a4aec18b0911 0x1754287495f87da 0x258e00b836692c3)) (q (w 0x25960da88410165 0x9124b3c2270489 0xaf4223482d905a 0xd742818578888f) (w 0x25864b0857a8a07 0x25a603f83610f0a 0xd561aa835304e1 0xd824b5c1df0491))) (q (q (w 0x82a4b6c29300ee 0x2ba4b7c1a10356 0x9fc198497180ea 0x25d61bb836092e7) (w 0x8f2487c90f02c9 0x1efa4bbc4e909b6 0x20641d747bf802e 0x15a24bcc35f1033)) (q (w 0x414a84f90a8e 0x25f60c5866292f7 0x102a4bfc18b0909 0x128c24d80f3087e) (w 0x20d641a85749303 0x198c4c1c213041d 0x210642081b4930b 0x19fa4c3c43b0cfd)))) (q (q (q (w 0x1e5c1d7498986ee 0x20ec05945738ae6 0x2ba4c5c31f0f2f 0x2636029883d907a) (w 0xfc24c7c13b1289 0x98a4c8c1030806 0x26241d7455f8abe 0x176433c85870876)) (q (w 0x1dba2b7c56f05a6 0xebc4c3c377130e 0x1e1428685d90b0e 0x17542c483ae8a1b) (w 0x264e26189898ba6 0x1434331499586ee 0x265433f450d8c46 0x10224cac48b093e))) (q (q (w 0x137c26b844901ce 0x121c19681bd097a 0x265e135849b068a 0x62c4ccc7bf0421) (w 0x113433c499b8276 0x266c286866f09ca 0x11fc0e1499b8cea 0x4cc08481f50856)) (q (w 0x1394274844901ce 0x177c4cd83410cde 0xcb401d805b00ba 0x19cc2518311093e) (w 0x25e2099c67d04d6 0x151c2b682e7130e 0xfc01e800109f2 0xcb41a385df0a1a))))) (q (q (q (q (w 0xc5c17d86450cce 0xf6331862300fe 0xf601e803b0a19 0xf601e801f0595) (w 0x177a01fc4e50edd 0xccc1a0832d00b6 0x62c01f866f007a 0x265c33e8133090e)) (q (w 0x102201ec4710ce6 0x1ff407484bd09be 0x1efc1074133831a 0x135c224814f03eb) (w 0x121c20e813309be 0x9ac24d83450906 0x12c41ef81b68267 0x107427388f2883b))) (q (q (w 0x17542e185350ede 0x10b41bb84c30ba6 0xec24586750cc2 0x19ba20ec49f0cfe) (w 0xcb420e847f807e 0x1e94299441d8622 0x104286c1b5075e 0x15b600f80be8a67)) (q (w 0x14dc26446458122 0x261e10d82450f4b 0x198c4c384e70cc9 0xddc29986230c8a) (w 0x10b43b7843b0cfe 0xb3a299c1d902f2 0x14cc193805f003e 0x198419983470bbe)))) (q (q (q (w 0x1432299c41d090e 0xddc273866111e6 0x5e43b7843b0cfe 0x2592286c32d0076) (w 0x1dbc273866111e6 0xd042ef80590c46 0x14cc196803b0a1a 0x19f420e848702f2)) (q (w 0x19b401e86730266 0xa14163403d88fe 0x19d201ec03d0267 0xb7433c441d88b2) (w 0x14ce270866e8a1b 0x19a22bac58f0ae9 0x19d401e864588b2 0x261e0648062807b))) (q (q (w 0x88410085450991 0x1cc0bc80970cc6 0x19fc243808d0c02 0xd9c1b883910626) (w 0xf6216803d06de 0xe4619582a50505 0x106c241842d1329 0x130a4cbc66d08fe)) (q (w 0x22f423f499b8ba2 0x106c241849b132e 0x120c1888391054e 0x259a01ec03d0836) (w 0x19a223fc5910aa2 0x154c29d496785a6 0x154e26f850c8a77 0x1fc24cbc2210401)))))) (q (q (q (q (q (w 0x17124cec4b507be 0x1eb625a85c58f5a 0x3d408181b90cc1 0x10fc079840307e2) (w 0x175429a82d30cf2 0x19cc1bb84c30ba6 0x41a2e9c03b085a 0xefc4c083f10382)) (q (w 0x39c2728448933f 0x19a42e9866f133e 0x9ac195832d04fe 0xc44251848b0ce6) (w 0x127c33f848902f2 0x174e01e83bf0906 0x10ac1f782a50501 0x39c0a48981133f))) (q (q (w 0x22f44ca4981877e 0x260422484e50cde 0x9ac216866d0ba6 0x120c24f849b0ce6) (w 0x254224dc03d077e 0x120c189849b12c6 0xcaa01ec03d077e 0x4cc4b3449b8506)) (q (w 0x9c421e876e893f 0x70a2e9c03d0ce6 0xb5c33449638212 0x40c09d818c9303) (w 0x3cc253840707e2 0x120c244842b0342 0x110422285d3077e 0x19cc01e82710576)))) (q (q (q (w 0x19e416e866e807b 0x9d42b7831a8883 0x137c45e81330cd2 0x10f413882ed0cd6) (w 0xf416f86730882 0xeba222c66f0cea 0x17642c384df117a 0x19fc1bb835d0af2)) (q (w 0x9c4176850d0876 0x19cc22282910576 0x1116337803d05be 0x127a2b7c053015d) (w 0xaec21e867905e2 0x111433682ef04e2 0x11163378673007a 0x98c2c985cd0aa9))) (q (q (w 0x111601f8444893f 0x12542ae85850b75 0x45c0e3455584c6 0x162c41c831e8ba7) (w 0x26860f381c2932b 0x259e15d87b712cd 0x101c4d1c10307e1 0x12740c38484934b)) (q (w 0x26a600a836c934f 0x259e138896705e5 0xaf44d4c9a90855 0x26ae17782710576) (w 0x19cc1ac89670889 0xb641314967807a 0x124c2dc85ab0ab6 0x17642e884c30332))))) (q (q (q (q (w 0xa441ae85030af2 0xbec22481490856 0x199c1bb896704d6 0xb7c21684710ce2) (w 0x12a433c8445077e 0x19cc01e84d70cfe 0x26ac33645338a66 0xf433985330ab7)) (q (w 0xeba299c445077e 0x20641ae45d98b0e 0x524205899e9033 0xa041f7496781ce) (w 0xfbc3dc83f6933f 0x26ae13f89808f73 0xf20d5c1ab0419 0x1ee44d5835905e6))) (q (q (w 0x111433c8673077e 0x136c22449ad8a66 0x26ac4d6826b12ce 0xefc3dc850d0cde) (w 0x14cc22286790ce6 0xefc01e86730ab6 0x1ddc215450d888a 0x156e1df8533854a)) (q (w 0x61c140810707ed 0xefc4cf840301e6 0xbb418584850ab6 0x143421f843d04e2) (w 0x11141df803d0ce6 0x102608a8408807b 0x98a222c07f06c1 0x684253450d8aba)))) (q (q (q (w 0x9122aec4830912 0x137c3b7496783be 0x9c401e877a9357 0x191433a477b8ce6) (w 0x19d43bd8644935b 0x1dee48a82628c8b 0xe4624d83910ef1 0xdba2bfc58f0afd)) (q (w 0x1dfc2bc4915812e 0x1dfe02981b48af3 0x26be33482a50265 0x26ba23fc47f075d) (w 0x64211441d883a 0x26724d8c425135f 0x2676332866111e6 0x25f24d9c03d0721))) (q (q (w 0x14e4122899d0436 0x16342c7854f0b92 0x139c33281df075e 0xccc3ca85df0ede) (w 0x19cc24381791366 0x26ac33e864504d6 0xfc33783770cea 0xc441c8458d883a)) (q (w 0x1074322803d0b1a 0xe443ea867e8723 0x19a415081328723 0xe44336867508b2) (w 0x1ed418789b2883b 0xe44336841d135a 0xe243da43918c8a 0x21ec1df89ae883b)))))))) (q (q (q (q (q (q (q (w 0xe4601e83910b1b 0x16322e4c27f0655 0x1514263458d807a 0x1f560ef882c8c8b) (w 0x15ec2ea850f0161 0x25f60e982488af7 0x1fd2252c3d50949 0xf5425347f587aa)) (q (w 0x102e1e8840a894f 0x2502224c3d30891 0x36c09249418626 0xffe1e483fe824b) (w 0xa5224ac3cd0929 0x36c093429584ba 0x125e1e68496824f 0x60a249c3cd0925))) (q (q (w 0xf2c21c418381ba 0xba612f82e88873 0x3f2173c25f05cd 0x96c13b40fd81b2) (w 0xeee06f83ba84ef 0xef21dcc0df0771 0xf2442d40df81be 0xa3e13d828e877b)) (q (w 0x25ea42dc01d1279 0x13dc000497b84ba 0x13e627c800089ef 0x2278c4f10001) (w 0x145c072400189e6 0x145e28c80e489e7 0x98a072c51d01c9 0x16a422f42638aae)))) (q (q (q (w 0x117e2d6845e8a33 0x142a284c5d50a11 0x17342c9450b8b1e 0x155e2e685608a3b) (w 0x98a278c5cf09e1 0x16fc00042638b9e 0x145e2df85168003 0x13da2b0c5ab0b29)) (q (w 0x161428644f78b0a 0x148e2a385228a1b 0x14c2294c5470a51 0x151c27c45318a8e) (w 0xeee13083ba89f3 0x37a1dcc2610771 0xf1c1dd40df84c2 0xee61e383b88777))) (q (q (w 0xf1206fc3c701bd 0xf544a043c5879e 0x161600a88ba8a8f 0xfa2c7c551048d) (w 0x1e44cb458d8b1a 0x16560de87fc8b27 0x256a2d4c5450989 0x3142ef862300fe)) (q (w 0x86412245ab819e 0x14be27b852e8b5b 0x19d22dfc0430165 0xc244a745cd88a6) (w 0x121418584888b9f 0x22ee02989648bab 0xd8a4a0c0b10c45 0x12c27c494f92c2))))) (q (q (q (q (w 0x13ea4cbc0b300a2 0xa44165499d844a 0x26b645082469357 0x1636272858d1171) (w 0x1e4264882106c1 0x25b24d7c22106fe 0x25ac2ef49b386fe 0x26d606880cf0cca)) (q (w 0x6a240ac8150991 0x13e42cc49b784fe 0x26ee2a482469373 0x1e36124878d0969) (w 0xfd24dec2df090d 0x26fe13983f901ea 0x20524e0c57b06c1 0x118c2584815885a))) (q (q (w 0x9cc01d83229387 0xedc31187b90172 0xd7c23b807300ee 0x26024e2c67305c6) (w 0x171c4e2866b0b92 0x131c2e8883f102e 0x13a41d986651142 0x19f4246860106e2)) (q (w 0x19e433f858d0cf6 0x19b41ce8309061e 0x19cc138839b0712 0x140a01fc4e5007e) (w 0xfa1cdc42f0526 0xa14166403f89c2 0x144c12442858026 0xcec0ef8043063e)))) (q (q (q (w 0x31433285df0c46 0x108a068c0d1019e 0x130c14883b7085a 0x171c426835d08ee) (w 0xe762a4854b102e 0x91a289c03f0769 0x1804450837f073a 0x19fc246851301a2)) (q (w 0xb8c27484db0cca 0xe762c6867b0cfa 0x12341bf822711d1 0x26060a484488a27) (w 0x271e21189c58856 0x1dba4e4c5130cc9 0x19ac4a689cb936e 0xc7a1cec8b9073a))) (q (q (w 0x5e43f2494d808e 0x1ee408981088fcb 0xedc33081c50392 0xec023827302f2) (w 0xc7c18d847b08ee 0x12cc2e0883f0b8e 0x199433f81df091a 0xccc33e84e909b6)) (q (w 0x19ac17183530bbe 0x19cc138839d0686 0x167a1a1c58d0cf6 0x14342d243538a1a) (w 0x167e0a1839d8872 0xee22cec59d07fd 0xf8423b45a59372 0xd0e272834287c3)))))) (q (q (q (q (q (w 0x22e24dcc2a106d9 0x27363df836d0542 0x19b401f894b0cd2 0x25aa01fc4e50686) (w 0x273e3b883438a92 0x10ce21a84331045 0x1312411c17908f1 0x159413b49d1909a)) (q (w 0x1cc1b6456589f2 0x271e15089c693a7 0xfa4eac2df0659 0xdfc1af403f89c2) (w 0x16cc2be49d780ee 0x165c1bd850c8afb 0xb9e3bd82e68b67 0xd723bdc0590659))) (q (q (w 0xbdc19549d985be 0x168e2d1843893b7 0x277613e840107dd 0xefc2ae49df877e) (w 0x278e1df842293c3 0x121224fc49f0775 0xa417449e58942 0x108a014c31b0642)) (q (w 0x131a4f3c43d053a 0x204c1d749e99312 0x99c1c849eb848a 0x2ca4f6c67313c2) (w 0xec18f49ef8076 0x27ce153836c93e3 0x148407e49f5812e 0x524132844893ef)))) (q (q (q (w 0xefc4f1842b007a 0x27ee15389a893f3 0x27f61fb828b07e1 0xeba4ffc0530165) (w 0x8644354995932a 0x83c0ce818e9403 0x6d2502c2111407 0x5e40c5866103b2)) (q (w 0x282600c820e940f 0x282e09d808b041d 0xdac24380731065 0x283e0ee87f2941b) (w 0x27e44f6829113b1 0x27b613a831a93b3 0x19ba508c2df0635 0x252e4a582d509ca))) (q (q (w 0x131a4d6c9ad0cc9 0x26d44d64a138426 0x27e41b289e0935b 0x4c410749f98ce6) (w 0x9f44ed4a158456 0x62c4344a1784ce 0x286e0c581c29433 0xe4e1cb839304e1)) (q (w 0x108c21582bd1301 0x145c2928124872f 0x260608383f08a4b 0x7240e3819b0321) (w 0x287e0e58248943b 0x9c2510c43d0845 0xfba1a2c34d068a 0xbd41b3434d880a))))) (q (q (q (q (w 0x63e0c7820a9447 0xfa512c2df0ef5 0x21aa513c26704d6 0xb8c4f64a298436) (w 0x274e1b889d293db 0x121a515c18b0419 0x912516c49d0312 0xbcc2414a2f8446)) (q (w 0x37c28e84f29463 0x28d614c82c69467 0xa443d84a3784fe 0x20fc40b831b06ba) (w 0x288a51cc5d90f63 0x271e4e3839704d6 0x4ca51dc27f07dd 0x288a51ec2c70512))) (q (q (w 0x28dc45c4a23852e 0x140128564947f 0x159618f831b06be 0xdbc03980931281) (w 0xb1c139831b05be 0x14b42b382949283 0x253619c894c9483 0x271a2a9c5530cdd)) (q (w 0xe4c1b649c78542 0x291615287b69487 0xc7c18d800504ed 0x291e1718a38800b) (w 0x123425784630985 0x159617185649493 0x292e4a589b70cd1 0x1eda526c27b058d)))) (q (q (q (w 0xa645104a4f8542 0x29461e185329443 0x292e4a586691496 0x291e4a58a470cd1) (w 0x131a3e0c2a10f81 0x22844f44805900a 0xb7433c84e70cca 0xe541c9867f091a)) (q (w 0xa84163827b0f82 0x19ec3398a470cda 0x2944335894b0cd2 0x252c3348a4b117a) (w 0x27a62a9867d0cde 0x131a525c2a30f6d 0x19fc4508a51891a 0x294e33983950726))) (q (q (w 0x12bc3ccc799075d 0xdaa52ac3ef07f2 0x294c10d88a1103e 0xebc2c4884d098e) (w 0x9cc13d831b05be 0x199441f848d14aa 0x136427385d90cfe 0x19b44a586691172)) (q (w 0x26dc33588bd148e 0x19f4337894b0cd2 0x19ec4f483c50aa6 0x17664f486770b9a) (w 0x119c26188d9095d 0x124a40fc48d08ca 0x24c2249c50d0b76 0x23cc25942b98572))))))) (q (q (q (q (q (q (w 0x23cc12445bb8916 0x664181849291b3 0xc0e04b898e8333 0x130a4f4c2a50595) (w 0xb1a0ccc4c90332 0x291e14c8391064a 0x1f9a509c48b1425 0xf43bc495592aa)) (q (w 0x1de62298676807b 0x28e63368a390cd5 0x1eda2a9c5530cf9 0x291c33b85cd0536) (w 0x252c33485d904ca 0x9c41768390948f 0xa240d44a538ce6 0x19d43bc8a5314ab))) (q (q (w 0x19a42ec8a47136e 0x9ac1ab4a479296 0x5c05d4a5784ca 0x250c46c4a59859e) (w 0x198a46cc6650076 0x199446c8a5b91ce 0x9cc1f6832109ce 0x20fc4a586690352)) (q (w 0xc4418384830cfe 0x29541ab4a5d8666 0x19a422085d914ba 0x12a4523866b1296) (w 0x161c2c885510aa6 0xd5e199866f075e 0x19944738985048d 0x99c2ae842109ce)))) (q (q (q (w 0xd8416f80730722 0x19cc150866d0f62 0xccc33f894b0cd2 0x28f43bc8291102e) (w 0x161c2a883570cea 0x176433783af0b22 0xccc4a586690882 0x154c2548a470cd6)) (q (w 0x132420981fe86af 0x9e40d449858436 0xf414c8a52947b 0x26dc33a8779147a) (w 0x28e201ec94b0cd2 0x22f42ad81330542 0x252c334839105be 0x6740c643918952))) (q (q (w 0x28e64c286628ef3 0x291e4a581a90cd1 0x16ee24381c90b75 0x16ec0bc88d91471) (w 0x19822ddc6650076 0x26143f8866312ba 0x3d41f6848902f2 0xc8427386650b76)) (q (w 0x19fc33b8a4704e6 0x1644280853b0aa2 0x16244268587107e 0x16ee1d7858b0f16) (w 0x19b417789351281 0x20fc2dd82df0f62 0xebc2c885870a2a 0x19ac4a586690ce6))))) (q (q (q (q (w 0x17341c884a9117a 0x19821c8c3910cee 0x1f9c0298663128a 0x7c31145bb8166) (w 0x1cc2ae84210b76 0x19b43d8836105be 0xb3416382910542 0x12a44a586690ce6)) (q (w 0x1fd40e245bb902e 0x22822e6c18b090e 0x23cc12282131416 0x296c33284a90b9a) (w 0xc8418d803b05be 0x99c33f85bb04e6 0x19d22ddc665107e 0x16ec33b8453051e))) (q (q (w 0x161c2a8851509ce 0x22f433583af0b22 0x19a401e83910952 0x176433783571296) (w 0x110426c85530882 0x20fc40b8564807b 0x121a147c3af0b0e 0x1dba1abc20d1426)) (q (w 0x12121c8c81713b2 0x1e14331455382f2 0x218a2b2c043140e 0x19b41c28601011a) (w 0xdc4337867f06ee 0xf64a58669007a 0x11022ddc30705ed 0x1ee201ec03d09b2)))) (q (q (q (w 0x122e6c3ef051a 0x9ec1a645d98aae 0x1ec60888106869b 0xc6a46cc2e3063d) (w 0x123441648f385c6 0xd7443f8322926b 0x19a451f89389283 0xf427286731296)) (q (w 0xb1c14c83c4930b 0xee24ecc2650f72 0x11dc2258a490b66 0x20fc2d8884d0b82) (w 0x276413988f30ae2 0xf5c24684710556 0x77c3d545b385c6 0x19ac2d983550bbe))) (q (q (w 0x19c4199876f130a 0x19cc4a586690cce 0x139433c84e90cca 0xf4270867d091a) (w 0x1dbc13d8a4686ab 0xed41d0803f0b67 0x13944a5866906aa 0x16321aac66d007a)) (q (w 0x19a41aa867b0b66 0x19fc01e84e51296 0xcec4db866a86ab 0x19a424684b30ede) (w 0x19f40ef84e51296 0xf4274866509c2 0x1cc1ad83568743 0x256c2b282df0cc6)))))) (q (q (q (q (q (w 0x28f433580d10b56 0x1e2c1d0867b0b1a 0x15343b8882b109a 0x188c2ef85490a96) (w 0xd5406280cf136a 0x19fc4a586690cda 0x34601e84e10cfa 0x1394068838f1399)) (q (w 0x3464a58669007a 0x19b21aac81b0405 0x34427486011392 0x19fc01e84e10cfa) (w 0xfc13d83c286af 0xa841c582c7072e 0x13941ab88b90f82 0x252c334803d08e2))) (q (q (w 0xd5e4fc876e807f 0xa243b787911171 0xfc33d858d051a 0x19da1d0c03d09ca) (w 0x2134264842f0722 0xed44d685490a96 0x289c33683a706fe 0x163413286010cfe)) (q (w 0x139433c803f0cf6 0x199445084e10cfa 0xe84068803d09d2 0xe4613c876881a3) (w 0x139451383570f81 0x19ec01e80d109c2 0x22e44a58669007e 0x70a01fc03d09ca)))) (q (q (q (w 0x136c01f40d182f2 0x3b40b8403d807a 0x15c05e403f81d2 0xa3408c840a86af) (w 0xe9e03c835e8743 0x11221dac3bf0f71 0x132e26584a701da 0x1a342b2c2d50d0d)) (q (w 0x16ae16e868c8b1b 0xde434d82350c05 0xb7434a45b386ee 0x84c2d9886a8bbf) (w 0x11ac0b045b3841e 0x1a4c09c86638852 0x113c22a86610d2a 0xca4167868708ba))) (q (q (w 0x161c41f831f0d12 0xdb416f8371075e 0x1a1a338c03b06de 0xa8c339c69308aa) (w 0x19c405f4677854e 0x1a1a338c6770126 0x202c00f867788ba 0x16cc10d86808cf3)) (q (w 0x10a41bb801710d6 0x58426c846b0d36 0x198434a86930272 0x19fe22e844f08aa) (w 0x1a6c3e0c3771451 0x16cc34a868109b2 0x6415286930896 0x10a22d9c67f0d0e))))) (q (q (q (q (w 0x16cc165480b8272 0x19c4345867f0d0e 0x19fe1bc8a008b67 0x21404886030d02) (w 0x19e4338868b0b66 0x19c609a820e8b67 0x205c2f08a2506bd 0x1a6442385070682)) (q (w 0x1a1c169869509be 0xde42d983330f7e 0x180c340868b0432 0x1cc04280910126) (w 0x10a434945078756 0x1a52450c42d085e 0x2616272894b85ae 0x26b634382d50d1a))) (q (q (w 0x11fa4dac2d50d19 0xe14435447f870a 0x16ac34a49c9844e 0x276616986948b57) (w 0x1a342efc4e70bbd 0x77c34c49f989d2 0x281e289868a9403 0x842509c0590bc1)) (q (w 0x8641234a25826e 0x211c1a08a12944f 0x10aa509c3ab0d32 0x136c34d4a29877e) (w 0x28e61bc837f0d1a 0x1a0a51fc2210991 0x239a283c5070bbe 0x1a0445085df8f4a)))) (q (q (q (w 0x1a540488015002e 0x24c3458a3909ca 0x1a6c2748683044e 0x180c283868d09b6) (w 0x4ec1084507810a 0x27a422586928f4b 0x139434a82d70d0e 0x112c34a48a18cf2)) (q (w 0x16cc50984df1473 0x1a0c33c8507017e 0x291e450868d13f2 0x19e452389e90d25) (w 0x2fc50985b2948f 0x141c450868d0cf2 0x2762283c9f90d06 0x291c343850709be))) (q (q (w 0xb2a283c8a10d1a 0x77c4f545b38042 0x1ec27c46798682 0x27660ed8a2e9143) (w 0x27ae10d88ef11cd 0x8424fcc07d09ed 0x28be1078a13833a 0x11da523c68f01e5)) (q (w 0x56c3d84a49891a 0x294e1bc89788f63 0xc4618883070905 0xc4252ac137041d) (w 0x3540344311877e 0x296e01082ce80d3 0x59252ec30705e5 0x257a52fc90f0216))))))))) (q (q (q (q (q (q (q (q (w 0x104c2624a6188e2 0x24b6187892c94c7 0xfc2402c48d1009 0x8c1664a658202) (w 0x203e41f880e94cf 0x29a61b1887f0635 0x42a535c1890415 0xefc4e24a6d822a)) (q (w 0x127424249c593c6 0x4040af4a6f8312 0x29ce03b80b094e3 0x29d6412827b04e1) (w 0x59253bc4e70e55 0x136431e4a7981ea 0x18f416e863294f7 0xe561ca836a94fb))) (q (q (w 0xfdc1fc80f50f41 0xc3c1b547a187de 0x67411e430f84e2 0x842540c14b14ff) (w 0x922541c1650382 0x6840c648319062 0x592542c4890906 0x74c4184a87802a)) (q (w 0xcb414482829063 0xb5c3754a898662 0xbc42444a8b8e56 0x120c0d08488951b) (w 0x6342444a8f85e2 0x2812547c2f1151e 0x25641874a91826a 0x2a4e08281c6861f)))) (q (q (q (w 0xb2c13f801914bd 0x7c52c4a95859a 0xfdc08a810694b3 0xc340364a9787de) (w 0x222644482709533 0x11221d4c2bd0751 0x9fc1fb4a9b857a 0x2a7e13e8270953b)) (q (w 0x10aa550c27f152d 0x6440e24aa38542 0x287408480e90226 0x150c285809c8213) (w 0x11ea552c2010a17 0x60423d45418a82 0xa442168428954f 0x2aae0c081b29553))) (q (q (w 0xf3c1e88a3b0e69 0xc9619282cc955b 0xb32444c2791111 0x28400d4aaf864e) (w 0x152441581b28143 0x5240a8801a9563 0x2ace0a7844882a3 0xc3a55ac17911c9)) (q (w 0xc3e198832d04fa 0xcba55bc27d065d 0xc241b64ab98666 0x26a255dc91505ea) (w 0xc2417a49a9872e 0x5ec10e81fe85eb 0x2af6246872082f7 0xaee21282bb0855))))) (q (q (q (q (w 0x1aea55fc2d70d41 0x1b2a560c6c105a6 0x14c18f4ac385a6 0x2b1e1138610958b) (w 0x1a8431680750c15 0x18f403a86189593 0x10fc2124acb8d62 0x2b0656086ca959b)) (q (w 0x1b2c567c2dd0d81 0x1094559820e95a3 0x1d040794ab38576 0x5ac0b380f295a7) (w 0x2b5e40885b495ab 0x58256cc33712f1 0xb543504adb801e 0x2b7e048820e95bb))) (q (q (w 0x3ca570cadb041d 0x1b140794ae38c6e 0x12142ea87f495cb 0x2b9e27286c08feb) (w 0x1b04574c2d50d75 0x1e663cc84b295d7 0xfda576c9fd0501 0xefc1f84aef877e)) (q (w 0x2bce0d1820a95e3 0x2bd608b811302bd 0x63a56cc2e315b1 0xc24179418f8466) (w 0x2be656e86a695ef 0x1bea57dc2dd0e79 0xb5437b4afd85aa 0x2c0616b875e95ff)))) (q (q (q (w 0x4b4581c4430849 0x2c1e16a86a6960b 0x2c26094890d041d 0x23f2579c19b15e5) (w 0xde430f48fd85aa 0x32405e4b0b86ee 0x18741a085da961b 0x1c7c1a085ec961f)) (q (w 0x2afe55f86b09623 0x1812589c4e711f9 0x1a9a58ac6a706f2 0x2bfc3964b1789d2) (w 0x2c6e57e87309633 0x242648488fd11ed 0x83a58ec0a701ad 0xb543744b1f812a))) (q (q (w 0x2c8e16a86f89643 0x2c2c30783850e41 0x2c9648b86f69617 0x2362593c2dd0ebd) (w 0x4c49345738ae6 0x2cae09b842a9653 0x1b9a4dec48b1379 0xb5c3744b2d85aa)) (q (w 0x2c2c4614b2f8e36 0x2cc6274868c9187 0x90a599c4dd0d35 0x4b45664ab19562) (w 0x2cde046836c966b 0x541064b39854e 0x2bd400881629677 0x9c2089c1170226)))))) (q (q (q (q (q (w 0x142404e4b3d8baa 0xa4c1b0409d8a96 0x2cfe047836a8527 0x1e425a0c3770c61) (w 0x6325a1c28d0512 0xa942154b458206 0x2d2620383f0968f 0x26025a5c4510c79)) (q (w 0x25441384b4d8816 0x18f42728632969f 0x2d4631682d705aa 0x71c0c6455b8ab6) (w 0x10f4200827096a7 0x2506171894096ab 0x17ba337c8bd0cdd 0x1cba45ec3370676))) (q (q (w 0x17ee45e85fb0672 0x2d5e37f83410bd5 0x126a2fdc5fb0e1a 0x1cb224dc32b0516) (w 0x57a5acc5f90672 0x6440e14b5b8022 0x2d7e14885b296bb 0x1fda54ac0211529)) (q (w 0x2d6c0b147f78272 0x2d862ad863e96b7 0x2d8e08c811502c5 0x22ba5b2c0910fdd) (w 0x14a42b448af803a 0x5e424581ac8ad3 0x26c10084c70062 0x884284853f109a)))) (q (q (q (w 0x26e1a4892c8063 0x10220d6c3d3088d 0x22f45ab434987a2 0x111e1e785848813) (w 0x1572284c3d316a9 0x97c173455d915a 0x124e1e6849285cf 0x10ca2c2c25d1481)) (q (w 0x129c24244338796 0xdc41b544a78baa 0x24b61408790917b 0x182a520c2a10595) (w 0x9d43a94b5585aa 0x6740e24b578df6 0x2da6141832e96cf 0x2b6a5b5c0190595))) (q (q (w 0x27f42054b6d802a 0x12041e14b6f87e2 0x2dce02b80b896e3 0x11225bac22114a1) (w 0x3ca5bbc4250576 0x2bb41fb4b798e8a 0x1c2c246870e95db 0x2df626c86d096f7)) (q (w 0x1caa5bfc3770da1 0x4b40af4b8189d2 0x275c41084c69707 0x8ac11480f29043) (w 0x2e1e1148868970b 0x1fd25c4c05b0389 0x40c1e04b8b8316 0x62c50d8b8d894e))))) (q (q (q (q (w 0x2e461718476971f 0x1d143a0848d0e91 0xb5c37b4b9381e6 0x2e5e1e780f2972b) (w 0x1d725ccc18501e5 0x1c725cdc761091a 0x1a625cec61b06fe 0x5c1074b9f891a)) (q (w 0x2e8e09b8ae09743 0x120a5d2c3ed0591 0xa9c48a4ba785e2 0x8b40c282089753) (w 0x2eae0c5820a8413 0x24c25d6c2d50c65 0xa2619683310512 0x246a498c00f111d))) (q (q (w 0x614252491b84e6 0x22c10444a58316 0x2ebe0a684248413 0x4645b74bb196ee) (w 0x2ed608281c29767 0x2e6245ec2df1179 0x2ede0e281c70206 0x131a5dcc10315d9)) (q (w 0xeba4dec35f137a 0x5ac5384805900a 0x2ef622686389777 0x2efe31f855b0c75) (w 0x6d25e0c1371775 0x2bd45cb4bc38302 0x8bc1064bc595e6 0x6ae0d5897e978f)))) (q (q (q (w 0x2f2600a8019124d 0x2f2e123853714a1 0x8125e6c5f101e5 0xd9c03982df0a82) (w 0x1ce4079454186da 0x79c5cb84a6979f 0x1bbc0794bd183d6 0x116c22b874a97a7)) (q (w 0x1fc03a860e97ab 0x14c02085ea97af 0x1e403f85fe8bd7 0x2f6e03b860497b3) (w 0x17ac2f080430d11 0x2f7639280f28bd7 0xdaa5efc73501e5 0xa2617889590512))) (q (q (w 0xa36145828d0ed1 0x1da41f382a30935 0xa3413882b90b9e 0xbc41b58959124e) (w 0xae602981b6851b 0x4ec2158b710421 0x279224dc915012e 0x4c458149158312)) (q (w 0x2f440988baa9607 0x57a126c24d03c2 0x20c25b8cbc50296 0x11ac5d84bd1808e) (w 0x10d42624bb1884a 0x12142cc848b09f6 0x7fa5f0c3b701be 0xb8c5534be3824a))))))) (q (q (q (q (q (q (w 0x11ec1ad84c6954f 0x14fc2d8884d0402 0x117422b86f286b7 0x8ac0978baa97cb) (w 0x89c1bf882097cf 0x2fa60c584869043 0x1af21aac35506c1 0xafc1434beb91ce)) (q (w 0x1bfa143c0c1100e 0x1c24270880785ba 0x12145bd4bed89be 0x28ca5f7c1790916) (w 0x1a8a519c48d0922 0x1c3c109821b1746 0x2fc627386bd09b2 0x1a225f9c3810a19))) (q (q (w 0x12140bc81871562 0xf8c258848b16f6 0x3cc121854d0f16 0x1c0c08683fb03ba) (w 0x13221f1c70d076e 0x165c2868383086e 0xcf42468a3301be 0xfee15086fc81bf)) (q (w 0x28ce21683770846 0x37c5fac4c5098e 0x1b54123854b109a 0x1bfc386864f0e02) (w 0x139c35e870f09ca 0xedc38384d917e2 0xf5c5f883e31156 0x2cd427386bd09b2)))) (q (q (q (w 0xf8e38383b70e12 0xddc22282870c5d 0x290416686fd128e 0x15244558073102e) (w 0x1a8c14888e713d6 0x47c0ac81370846 0x17ec1f18bb108d6 0x1bfc38383d7076e)) (q (w 0x1af426c870f09ca 0x2902143c70909ce 0xf8e150842b0022 0x1af443583770dfa) (w 0x1c3c27286ff09ce 0x251e4558bf109b2 0x1f0437e82a11155 0x11ac09b84230d46))) (q (q (w 0xedc14389471762 0x139437f870707ae 0x139c35e84d90e1e 0x9c0db42878e12) (w 0x2ac42a481831056 0x64c25340278486 0x251e558802702f2 0x19aa4cec2231339)) (q (w 0xa1e226828708b6 0x1a8c09b8bb115c1 0x2fde25f82130436 0x1c3c5fcc4db100d) (w 0x2ff6274880697f7 0x2ddc5d8814f15c1 0x2dea5ffc137084a 0xa1a600c48b12fe))))) (q (q (q (q (w 0xfea143cbed08a6 0xe042af43fb92ea 0x7742584bed8706 0x5fc231843509f6) (w 0x21341ad878b098a 0x123410d854b0a9a 0x2d740748b6e82ff 0x1fcc0e58843020a)) (q (w 0x11c44e386fd02fe 0x1c141db864f0e02 0x166438384bf047e 0x138438682870772) (w 0x1c2422786e70d46 0x122c2a9417f89ca 0x118c21a84b117c6 0x15343c585490a7a))) (q (q (w 0x4f408f8b7686b7 0xd6a21acbe303fe 0x64c2628be103ba 0x5e424284a70916) (w 0x152c29e884d086a 0x86c25f83b70a92 0x154e09c8b7686b7 0x283c0ed84fb027a)) (q (w 0xedc32787010fe6 0xee42cc8707097e 0x138438684e5050e 0x5fc1ad870a827b) (w 0x14a4383864f0e02 0x1c2414383b90b32 0x54c270870d09ca 0x1c243d786a3027a)))) (q (q (q (w 0xa9c215413d89ca 0x4f45ff87ae82ff 0x1c2438384bf076e 0x4ec4b7413d89ca) (w 0x76e4bf818b094e 0x271c26383770df9 0x12fc1db847108e6 0x22cc080851a86b7)) (q (w 0x12dc24e827107e2 0xd6c38584850baa 0x19ac21a834d02f2 0x1c2422784510dce) (w 0x1c141db870309be 0x16642948707097e 0x2fca1a6c2870772 0x123c286435b8706))) (q (q (w 0xd6c26484c7056a 0x86c37f87010daa 0x294451984c4886b 0x10d43864473891a) (w 0x152c29e884d069a 0xa1c1dc85970a92 0x4f4473821b0dfe 0x47c0768b76869b)) (q (w 0x12140bc81ff031a 0xd361a686a2886b 0x210c5bd848d128d 0x3d408284c50d12) (w 0x2ec40af870d085a 0x2ffc09b84df084a 0x12fc11f8705076e 0xee42cc85310e0e)))))) (q (q (q (q (q (w 0x22ce1a681f7050e 0xfc406f83f90f59 0x210c01380f501ee 0x1b542488c010d12) (w 0x1c141db864f0e02 0x166429884bf047e 0x4f437f82870772 0x22cc335834d03ee)) (q (w 0x1c342398bf50e1a 0x117438486e709be 0x1bfc38383b708a2 0x2134459866b027a) (w 0x3d44fe40df8a96 0x210c177802704e2 0x124460084830d12 0x1c141db87030916))) (q (q (w 0x7dc25f823f050e 0x130a013c70d0e16 0xcf41ad850d056a 0x1bfc38086d50966) (w 0x3dc3f8435b8e1a 0x3004242868902f2 0x7741ad848b16f6 0x114438484df0e1a)) (q (w 0x20ac09e8597097e 0x1e2c2a5884d0a92 0xedc5fb866b0a9a 0x89427d8707069a) (w 0xa1c1dc85990e02 0x37e06f82230c9e 0x84c1138a0b0c19 0xd3406f8247027b)))) (q (q (q (w 0x11c45ae40df8e0e 0xd3622587088447 0x123424f435b89be 0x247c26282b3060a) (w 0x2fbc262442f885e 0xedc20c840f03fe 0x213429e821b097e 0x15241ad870d0a96)) (q (w 0xa5c013441981be 0x1664047836d0a62 0xe141dd86fd0c1a 0x1324246837106ee) (w 0x115420786e7098a 0x10bc38484e50dfe 0x213414387010daa 0x37c1ad870d0a96))) (q (q (w 0x2d3a013c4190d46 0x1bf415589fd011e 0x1fc41ae850d01ea 0x1a240bc82df0b2e) (w 0x130424284830776 0x2dec246848f1802 0x1c0c38086d50916 0x12fc1438705076e)) (q (w 0x218a14bc2270c1a 0xdc41bb86fd011e 0x103c37382970986 0x139437f8455082e) (w 0x152c42688171056 0x37c2a4835b0e1a 0x89c30684190d46 0x9e06f834d004e))))) (q (q (q (q (w 0x2eca14bc10516b5 0xaae14b8559020a 0x37a1ddc8430491 0x11b414b434d869a) (w 0x1c141db840f8ab2 0x115c3354417850e 0x92442184170833 0x9c1ad823f069a)) (q (w 0x100c532402781be 0x1c141db82aa81bf 0xd3626b84d9050e 0xc5f180e101f9) (w 0x20ac5e181811556 0x47c5a3435b8a7a 0x105e242817903fe 0x1b9c1ad870b0f46))) (q (q (w 0x136438483b7089e 0xd34421868902a6 0x9c38784d7047e 0x166429485230e0e) (w 0x152429e82870772 0x8fc1a688430492 0xd6e013870f09ae 0x3d419e8aab0929)) (q (w 0xff45b784b50962 0x85c10a84fb021a 0x1534415878b06b6 0x193c38082490a92) (w 0x13643848705076e 0x1a2426d86ff0e1a 0x135c11f834d1086 0x16e42cc80270e1e)))) (q (q (q (w 0x43614383b90ac2 0x43207ec00301f9 0x1c3c26c87090896 0x1c243d786a3004e) (w 0x436013870f09b2 0x1094143c4cf1741 0x1c3c1db81370856 0x43438387af004e)) (q (w 0x9c38784d90e12 0x1c3c26c87090896 0x2d8c5b74027804e 0x201c384410d87e2) (w 0x9c35e84e909ce 0x75c0e784fa804f 0x2d740768552839f 0x41425b84bb082e))) (q (q (w 0x113c38286e70ab2 0x11845ff86a3089a 0x91c2a4853d09ae 0xd3626b870f17ee) (w 0xd341adc44b0e0d 0xd3415587b2869b 0x1bf21a6c6bd08c2 0x122c1bb8435138e)) (q (w 0x1b9c23284c50992 0x1c3c3518461089e 0x152c42685490a7a 0x11845ff8bf7048e) (w 0x138437f84d70e1e 0x10d45bd441786b6 0x5ea217c6a30916 0xc042198425023e)))))))) (q (q (q (q (q (q (q (w 0x131c25983fd085a 0x1e2c21784b1098a 0x152c2a6853d109a 0x2fdc35182430a92) (w 0x118432786d517fe 0x12fc20b870d0d12 0xa44222435b86b6 0x210c1ad8bfa87fb)) (q (w 0xd3635e834d082e 0x26e2173c02d05cd 0xd343d7435b811e 0x105e074818c869b) (w 0x2874317803b015d 0xa841b680730112 0xddc1c286fd0c1a 0x213423284c906e2))) (q (q (w 0x1a8c10d88e70a96 0x10be22786e70ee2 0x10ba219c0210f99 0x10be2268705020a) (w 0x21343c589c30989 0x10d6121854b0a9a 0x11e40bc81c30396 0x1bfc270870d16f6)) (q (w 0x9c387821b085e 0x113438281050b8e 0x147a217c6a30e16 0x2fe421744738272) (w 0x1b9c1df81050866 0x1c1c226844f0e0a 0x1ed437e442f8cd6 0x2134264837106ee)))) (q (q (q (w 0x1bfc23288e70a96 0xb7c5bd870d09c2 0x86c0c0847d08f2 0x1c2c22786e7004e) (w 0xd6c306448f8e1e 0xdc41bb83850dfa 0x82c109843486b7 0x210c5bd847902f2)) (q (w 0xb7437f84e10e1a 0x1c3c24786a3026e 0x1a242e386bd004e 0x113438283bf0e16) (w 0x19ac3838bf9069a 0x114435e834d085e 0x83c03983fa869b 0x7221fdc2910842))) (q (q (w 0x84c434442f8076 0xd3221ac18b048e 0x233c262434d8896 0xd342a48bea891f) (w 0x41421944918e1e 0x1bfc27083bb0867 0x1c1433586e705ba 0x1af42268451089e)) (q (w 0x1244351834d0a92 0x10d4421434d8e0e 0xd321ddc6bd0492 0x5821a6c44b17f2) (w 0x124647c84358272 0x5821a6cbfd0699 0x127e09c84958042 0x267a25bcad708f1))))) (q (q (q (q (w 0xe0417244bb8816 0x131c01783770706 0x1c2c5bd847708f2 0x1bfc01387010daa) (w 0x1c3426c870f09ca 0x11ac24842e589be 0xd3438489b1099f 0x5e421785828a47)) (q (w 0x47c01181ff0c5e 0x14f410d815f02c6 0x136438788e70a92 0xd3438484e70d7a) (w 0x78c20484b4885f 0x146c0c381c30396 0x1c34217816d02d2 0x239c2a6878b09be))) (q (q (w 0x1af427284d90e1e 0x10be1a6870909ce 0xb32298c42d0fed 0xf94139853102b6) (w 0x166c013842f01ea 0x148c1df88ab0e0a 0x171c2a5884d05ca 0x1c3c10d88e70a92)) (q (w 0x1c2427386bd09b2 0x12ac26343e5869a 0x290437e87c106ee 0xf94239853102b6) (w 0xefc45584df0e1a 0x152c42682e50a46 0x86c47385490b8e 0x139437f84d90e1e)))) (q (q (q (w 0xd3438484e70d7a 0x42e0b6810a87cb 0x11cc0858a6d08dd 0xefc455842d07ca) (w 0x152c42682e50a46 0x86c47385490b8e 0x139c35e84d90e1e 0x2cda085c34d0e12)) (q (w 0xe1437e860d0542 0x42c264837106ee 0xb9429183bf1156 0x15242a585c7109a) (w 0x1364387821b11ce 0x139c35e84e50dfe 0xd72085c34d0e12 0xa8437e897505ce))) (q (q (w 0x10b415a84290522 0x1c3c27286ff0e02 0x11ac43a42e789b2 0x13241098bf107f6) (w 0xd6c1d7833d05ce 0x1c3426c870f1156 0x1c2427286ff09be 0x126a173c137069a)) (q (w 0x204417343e5854e 0x152c2a78817109a 0x137c1df83bb0a92 0x1a8c1a6870909ce) (w 0x1242173c4710216 0x136417383bb9762 0x1a8c09b834d0e12 0x208c10542e78216)))))) (q (q (q (q (q (w 0x23442a482130b8e 0xd6c21988430492 0x1af427286ff004e 0x42c351813709ce) (w 0x1c2c26f870d16f6 0xd3438484d90e1e 0x1bfc59682e70786 0xfee1a6870909ca)) (q (w 0x91c21689d10a95 0x2dec1fd8bf7084a 0x42c351813705ce 0x139c35e84d90e1e) (w 0xd3438484df0e1a 0xefc22d87048217 0x1b9a173c10b0cd6 0xb9c29943fb88ba))) (q (q (w 0xb9e085866b07f6 0x152c2e3884d05c9 0x1af410d88e70a92 0xb9c26c870f09ce) (w 0x2f2a172c34d0e12 0x1174373835b027a 0xb9c38582e50d46 0x139437f810b0cd6)) (q (w 0x139c35e84d90e1e 0xd3438484df0e1a 0x1c1c22987048217 0x16ca172c10b027b) (w 0xfb416642e78032 0x5e459e435b82ca 0x16cc558827b0536 0x11b4344884307de)))) (q (q (q (w 0x584447835b01ea 0x1c0c173802102ca 0x139c35e821b09be 0xd3438484d90e1e) (w 0x27aa173c6a305ca 0xb7c209836b00e6 0xddc23b84c50dfa 0x2f2c2e3884d06e2)) (q (w 0x1c2c5bd85490a96 0x19ac37382e711ce 0x1a8c10d845708aa 0x1af427286ff004e) (w 0x1c1c26f870d09ce 0x1c2426c870f0216 0x841ad42e7869a 0x624108435b826a))) (q (q (w 0x4d40b487bf0a36 0x1b9c1ad80df1162 0x1c24085870708aa 0x106417282e7069a) (w 0x2662172c10b0e0e 0x9c23c8179026a 0x1c345bd870b05ce 0xd3438484d909be)) (q (w 0x22c338402785ca 0x84c113860d05cb 0x9c2db8551048e 0x1af417384d90e1e) (w 0x9e1a6870909ce 0x34608281cb01a1 0x1c1c01384550dcd 0x42c38384190216))))) (q (q (q (q (w 0x42e15185b2804f 0x168a173c1011691 0x15443f9434d8a2e 0x10f414e842886b7) (w 0x26ec3b887e687f7 0x13fc3f344198436 0x8c520442f8a86 0x12242ea82f28867)) (q (w 0x132420a83608923 0x213443e89bc882b 0x9ac1c58a228937 0x12ae28085928717) (w 0x13b228bc0f50fe1 0xe145524523809e 0x25b2298c22100ea 0x1dd4120454392c2))) (q (q (w 0x154e1bc83a68483 0x244217fc2ff092d 0x6ca24bc5490a7a 0x13b207bc1d701ee) (w 0x124291456180f6 0x166e28e83b88a47 0xbfc23e45a389e6 0x14742de83b908f2)) (q (w 0x18ba17fc4f309f6 0x1fc24d45b98bd6 0x1fd40e245bd86ee 0x1fc41985bc8c9f) (w 0x5140a684288b7b 0x1e143f282008d13 0x91c2a487710a7a 0x46c4d146ff80fe)))) (q (q (q (w 0x1c160c389e48e07 0x70a386c2910591 0x239a3bac19d0346 0x3fc5ae47a38aa2) (w 0x1ebe01d81c68f5b 0x25523d9c0130d11 0x123430f47e586ee 0x22d43a547f78c36)) (q (w 0x115437b48078fd6 0x1aea419c7571047 0x75430148439586 0x60e297818290eb) (w 0x14be3b383770e3d 0x170412284c10965 0x22ae28a89fe8983 0x83410881470479))) (q (q (w 0x428280829167 0x15243b889fe8003 0x96c12f83228107 0x37401581828a0b) (w 0x3760e882488057 0x222c31e855b1779 0x14c420856e8307 0x22d6010890e9083)) (q (w 0x182a467c377098d 0x156c44a4947844e 0x61411e455b9132 0x25b622e86ea92ab) (w 0x16424d1c44b0e35 0x145453948ab9156 0x115422586f49373 0x270e27387a6937b))))))) (q (q (q (q (q (q (w 0x274622e845b0de1 0x1bbc4cf84590e69 0x267e1e7826907a2 0x1d7a4abc07712ad) (w 0x27961d782dd066e 0x2c82507c40707e9 0x15ca511c3af06ee 0x28042f04a3386ee)) (q (w 0x24842f245e191da 0x11c2ee492191da 0x17d22eec3170bd6 0x8bc5ee4a0188aa) (w 0x158c13b4aa58466 0x195c1bc828e84ef 0x158e3ab86170dba 0x255a558c27311e5))) (q (q (w 0x22b43a0495786f2 0x2b5e41d89fe9587 0x1174590c4510de9 0x2cde169875e965b) (w 0x19d259ec2a70851 0x19b4334867b13da 0x1d841bb871a8cd3 0x27b65a086428ceb)) (q (w 0x2d0630c82270ec1 0x2d1e30c80770e35 0xde42a1c54314e5 0x6e40aa820494e7) (w 0x2d3e19a855e9693 0x2d725b1cbbf0c71 0xf242574b7b8206 0x5e45c44bb3879a)))) (q (q (q (w 0x1bf4029868a9797 0x131c15a859e8dfb 0xcdc2b1459f8986 0x2f1a2b1c7590e32) (w 0x3ca5e3c0f31732 0xefc45c41a18342 0x1fc3404be18ede 0x23c6478875897d7)) (q (w 0x2fbe0f181871711 0x12d25f8c2d30d61 0x18725f9c1d5066e 0x75437c487590ea) (w 0x7545bc4bf58d0e 0xcdc4354a47948e 0xd601a806c97ef 0x1b60c082e308f9))) (q (q (w 0x2fe63ad83770e31 0x2fee07a803b036d 0x1612040c08109ed 0xd7c1b1837306ea) (w 0xde43034bfd85c6 0x300e1bb828e9803 0x16020a2c14501e5 0x3ca4d9c9b31372)) (q (w 0xb5c3b049b987a6 0x2d22603c6fb180b 0x143c288853f09fa 0x158e2b187069693) (w 0x3ca604c7e70d01 0xd0437c4c0b8e7a 0x303e16a8c0d8bd2 0x1ad2608c71501e5))))) (q (q (q (q (w 0x303c1d74c138682 0x28a40a489e2981f 0x17f41a08766982b 0x304e60985e2982f) (w 0x1bea60cc3850c39 0x2bf260dc60b070a 0x186260ec3af06ee 0x19d260fc761070a)) (q (w 0xddc60b467585ba 0x30643b34c0f981e 0x303e6078c1c982f 0x2dba2b1c4570ac5) (w 0x1dd45ae41bb8376 0x2d7603081c48eeb 0x2c9a60cc4e71659 0x139c4e64c2189c6))) (q (q (w 0x273660c837102a6 0x16fa611c4e71695 0x27341d785910a2a 0x11443b045bf9846) (w 0x1c6c3f286b0939b 0x16fc22884e70ec2 0x1e122dfc4dd0672 0x76a611c8d91076)) (q (w 0x9344b141db877e 0x139c45c818b03b6 0x9362df815309c6 0x258e1e78b9916b9) (w 0x1a2404780d304b1 0xeac4b1822b142a 0x25c50a40d38542 0x271c06981e1172e)))) (q (q (q (w 0x54c60c84e71172 0x9342df831700ce 0x1b6c601874e81a7 0x16fe38b87530caa) (w 0x1d8438d8a330eb9 0x34c273845112c7 0x13740218339049a 0x40c03081c681a7)) (q (w 0xdbc2408396849b 0x9343b74a3386da 0x79c0338153062e 0x288a033c4e701a6) (w 0x34e60787211622 0x1c82126c675075d 0x22e233ac6b700fe 0x54c4e54a2382a6))) (q (q (w 0x19c01384e71626 0x3a45c689a080cf 0xda604683689343 0x17343dc8a4b142d) (w 0x17361eb827f155a 0x26a23dcc1530edd 0x3a45bd49a98542 0x22dc1148b3a9397)) (q (w 0x2e5c55948b7830a 0x9fc1974a15942a 0x2c4e09d842a942f 0x1fd258acb150d49) (w 0x19c4e141bb8376 0x2526193894880cf 0x19c59dc4e71205 0x9945f784ba96bb)))))) (q (q (q (q (q (w 0xefc22480f30a66 0xa9447e44bb87a6 0xefc4d884bb182a 0xb7460544bb89ce) (w 0x2e362738a2296f7 0x12ee2718b5d0976 0x2e341df85331771 0x12ec08181c700b6)) (q (w 0x1dc35244bb96ba 0x300e22885f69773 0x8e45cb89b91361 0xa8438d4237846e) (w 0x54c0b886890fca 0x114459687610d62 0x3344e5823704b2 0x19c25d84e71806))) (q (q (w 0xe141108804819b 0x1d7c3ae86190473 0x1f9622887610d62 0x138c27384bb019a) (w 0x3360a984e71172 0x2e240c8819f00dd 0x240c19b88d500b6 0x138c25d8333164e)) (q (w 0x33603380cd09ce 0x1dba0cfc00f13d1 0x54c06684bb89ce 0x23562988614819b) (w 0x2cea066c0cd1385 0x137403380cd03d2 0x25c43c2860e80cf 0x240e2738c20819b)))) (q (q (q (w 0x2e1c2538be7172d 0x76e0c581db1342 0x2686081811907e1 0x4ec45b87bf1429) (w 0x19c0a988b9165a 0xbd45d448b789ce 0x114445c896313ea 0xec02d8027066e)) (q (w 0x22dc07380eb176e 0x19c0a984e703b6 0x2d740f489030952 0x76e30980f280cf) (w 0x22de1b688eb06dd 0x13740a980670975 0x17dc19c870880cf 0x23ae48f871a8977))) (q (q (w 0x2e2428c08510a1 0x7c47e4903810a 0x30c04280bb123f 0x30524b1c06709ce) (w 0xf4c3f780f3002e 0x61c08189b111f2 0xefc02e81c5038e 0x16440bc84aa9373)) (q (w 0xe144f284910e36 0x1d8435886191352 0x26e40138451165a 0x138c03384e7077e) (w 0x7c4f444ab92c6 0x139c255876e92c7 0xe9a255cb8d02a6 0x2ea1d3c5931036))))) (q (q (q (q (w 0x96404281710f66 0x2e3406184e7046e 0x12ac4e5806702a6 0x138c27387e482e3) (w 0xcbc13f88fc846f 0x8dc19985fb00ba 0x12ac27184e70756 0x54c3b7817100ce)) (q (w 0x3c05e417189ce 0x31c02b82378172 0x22120b8c06702e2 0x22b414444ab803e) (w 0x5c23d9c2f10126 0x2f840dd48ad84ae 0x5c40f381eb02a6 0x139c3dc41bb89ce))) (q (q (w 0x17411b41bb8376 0x2ec00f8b2c83cf 0x139c3f28085046f 0x19c1d581e70bf6) (w 0x6ec0b881eb03d2 0x11742b14171915a 0x79e1e8828c8377 0x6aa0f4c1af0bb9)) (q (w 0x68c5b341ab830a 0xa361e5839c83d7 0x2e3a1a6c3cb0699 0xefc241439d81d2) (w 0x177604880b88ac7 0x71405a82510419 0x2aea12bc2570316 0x212c12647e58546)))) (q (q (q (w 0x2bb41fb87e504e6 0x9361e2803b0382 0x4ec1268011017d 0x9c128820d041e) (w 0x95c27180c70bf6 0xeac033817109ce 0x2440a984e70ede 0x8da126c06702e2)) (q (w 0x19c273824d0122 0x247c3f7423782e2 0x93405b8b64849b 0x8dc273817100ce) (w 0x8dc02e81710bba 0x524079406780ce 0x52603c8a52816f 0x19a0b8c45b0375))) (q (q (w 0x1404100406789ba 0x114439541bb8b02 0x9360a081fe846f 0x13a4033845114ed) (w 0x95e03c861e80cf 0x1776352837f0c09 0x1f96115822915a5 0x17d2425c5050da9)) (q (w 0x1cb2456c7070676 0x3fc436491f9226 0x26a60828b6e90db 0x1a8e35183370d4d) (w 0x1db43a684590de9 0x1d6c22987528e9b 0x1d5c229874e8edb 0x1c9c22c86ea9373)))))))))) (q (q (q (q (w 0x279622c86fa9387 0x1d3450ac02113d1 0x1c3a53bc80714a7 0xeba387c731066e) (w 0x114c3564b3b86ee 0x114c30b4b5d8d5e 0x114c38c4b658c2a 0xddc38b4b678e2e)) (q (w 0x1eb607487ac970f 0x8021b3c2f106cd 0x2e3e1108b8d80ea 0x27525f3c4510079) (w 0xdfc5ba49d58666 0x300e22a86f096eb 0x18f24f2c9e50ea5 0x11343564bbd977a))) (q (q (w 0xcdc5ee4c0f8d62 0x1caa60cc51b16f2 0x30863af8709066e 0x1c7a351c6a30d69) (w 0x19c2204c2586f2 0x201a033c4e909ce 0x4e45d8444189ce 0xf0c26e80670882)) (q (w 0x59c0c38b7a984f 0x27a43a64b7b82d6 0x309c5bd81c302b6 0x110603384e70882) (w 0x2dee3af844d0ea1 0x127e403849f0e99 0x84165801902c1 0x139c033844111fa)))) (w 0x883 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222849156487367541195838472198),(2,103375185313602399407587406),(19,1753174),(20,846853145309220565352855535686),(21,34456821090472030252523526),(24,8458230325794783856397525666996250),(26,65289853400915678606860438),(30,1425454),(31,131953543487662),(51,12953510062),(52,554655172828305338993608933524),(54,111829881506892948957519927),(64,122407096840672632358789126),(65,176477455179807),(77,8412728729038447386839),(78,1445706061947576346),(80,66800604784014498437742734),(81,76170480961397262013268129),(82,14832607381),(85,238046348001302),(91,1067478468093370536),(102,10552519480646496935958),(104,1040432130981044275),(105,106394770402113085169139809),(110,175926222970921),(111,1085494518957334697),(114,14905419600110310195234),(123,11437526291494759424041),(126,10847144907794660253719),(132,8929260061856581927062),(133,14698537135),(134,74962256293718159898493070),(137,12416573609),(146,1342130966160048171),(147,1342130966965354539),(153,1035945575932575944),(158,128658297241686),(162,1026919682966642856),(164,3579078226249758760989),(168,1067464173972308110),(184,614091408131693430288086212655),(185,131954281685166),(186,37783212025546802511446066),(189,11585118260682304167978),(191,129207784661162),(193,133606770196510),(199,76473487157030168680571050),(204,63140865398124028221031242144504447042),(207,15772278939),(208,1103507265045233832),(212,1695942),(213,8966135536155247419546),(214,1135037413930541228),(221,1562782060006227994),(231,123617129618052973334986786),(237,810742502202245148),(243,1094502817254269082),(244,711652309847171095),(245,103916131229846),(250,113812071473322),(260,842273747780321437),(273,6863017558368784269427),(283,131956428505135),(284,37783396492990288788676637),(288,2398346976348290105366),(294,11585046203638290464813),(299,9297861642867312123931),(305,1769969634775760962),(315,1765467134257324038),(322,1035945575932584136),(323,1139541011477258410),(324,8966144560948835467414),(326,33853944816845430664478764),(327,19109721485375914416294164928947306530),(329,12765628834750780792858),(330,1486246156383649867),(331,127005875372207),(341,9150666051479267631279),(348,11437373169657520111647),(349,129207784546474),(370,103366643802269),(371,1121523315976298665),(372,12470512453668838203410),(378,133055739773139),(383,4125806661722910743014263376384913609589063714),(385,1094503916765667511),(391,69823878784448976383066262),(392,1094503917571219669),(394,396364600662286358),(402,977399330801049742),(417,226507516026905),(418,1121521666105204940),(420,1080992019110232231),(422,277331515939561726010775109666),(425,1625854446699905090),(426,27808651491857247890653210),(427,824246703410585742),(429,1950127362490720312),(435,1094495670428688586),(436,990912328639266973),(451,247617025508246573941046919196),(453,8929237562002467578061),(456,8966104026902922125513),(457,1026942225773822109),(458,9335079442422691332250),(459,9298240006267967611082),(461,309519165923766794971811274812),(462,623996742166819330510323900585),(463,1139536065151606984),(464,1117024664621359281),(467,37782326473739374294351901),(468,9298226489421435928732),(474,614091710584585833374241325254),(476,194620672491619),(477,1135036313881665706),(478,197919139815464),(480,15705358563),(481,16242229475),(482,16242262243),(496,13651113095330674655303),(497,129207784661199),(498,129208053096635),(509,1085496717511073962),(510,12766061180315008196639),(511,1621357445551800360),(516,1008923974476701785),(517,1117024664621220008),(519,1085494518957400239),(522,7708172341677700124820318760296474),(523,102266796662953),(524,562999985562935327),(526,8670983144970466771151),(535,173179188764703),(537,1058466322848276639),(538,129204428857486),(540,13429734148749316948012),(544,1035934029516824673),(546,12765561280205473407007),(547,133056746512539),(548,1135039063399170220),(559,14905473672996545216558),(569,129206509232294),(575,4612122915974116999197),(583,4612208495362153349176),(584,1094498968896454834),(585,36272091640008665385680948),(586,113811266068650),(587,11843327642267988451354),(588,1139547611231699122),(589,1032515441575152628765896966170),(591,131956831813807),(594,9298262511619103187123),(595,9298276039463032750258),(597,127008023109791),(603,1589834447854518322),(605,8855401009271242760281),(608,1020159311048953521966351392824),(613,9150688574425945243852),(615,1085497818096615599),(630,1751936541212688390),(631,14698537102),(632,1769950939722170374),(633,14315123789751604543522),(634,2312442300355490579888528234397714),(635,1823994135250616326),(636,1842008533760098310),(637,15089887040847405711394),(638,3449143),(639,3514655),(640,3547451),(641,37782916774058281973399612),(642,188022327369750),(643,12215115830),(644,8892398125847945208020),(645,1418684464183353370),(646,1824012830304206914),(649,4612231017210325770269),(650,3547423),(651,11437733493362508881970),(652,14462751815227515977774),(653,963869287847886934),(654,3187043),(655,113811198918822),(657,14351864157160289329175),(658,262473513392659557448776220706),(660,3350827),(661,3383599),(662,1747451636638908482),(663,9298276025712023183453),(664,4612122900030191558685),(665,15772434639),(667,3121473),(669,3547447),(670,3383611),(671,3416379),(672,544759813427198308464242081834),(673,3948017612972643049501),(674,3121467),(675,136355885326525),(680,3547457),(681,12765583798204147130397),(682,307044495029306091031446962228),(683,3187015),(684,1044962122311065775),(685,133604488495134),(686,9298276039463033012434),(687,1837523629186318402),(688,117570471193471488694116358),(689,1099011915513651410),(690,113261912268854),(691,3187019),(692,2711851),(693,3187027),(694,113810125045910),(695,1288077325875011610),(697,34760196396652087829258262),(698,3514711),(700,2842945),(701,23287029786),(702,3039579),(703,3514715),(705,35738154688534),(706,3911160149773885472843),(710,123159128227894),(711,29058670652),(713,11585118278274758623261),(714,102266997989527),(717,213862125977699),(718,1765472633627656232),(719,7707625169460437423101979533148226),(721,262474119626695491017844785186),(722,32040297801471359153487878),(724,1418702609883955260),(725,131956429209654),(726,1441187618846343197),(727,1693488158186733624),(728,3416435),(729,13893189807),(732,7896026205551489368087),(733,133055538471123),(734,8458542304514273450104985848602655),(735,5111766452620512938565567622340686),(738,207262304403512),(739,3383667),(740,1040450275608510671),(742,74962330121229603585056975),(743,133605831188693),(745,824256049930616982),(746,133605831123122),(748,117580653989884650916036686),(750,8043618171438351753274),(751,4612172457769041363003),(752,1116992773347090489),(757,963870386016215063),(765,1117015867252736089),(802,1418702609883824188),(807,76171477315281164491440278),(817,8892389100502855794830),(820,6937183316949163745137512682283054),(823,9150593984535890436142),(824,103366643802266),(825,128656686366774),(826,9298140900131283918875),(827,113261911916591),(828,4464548965583463874585),(831,3579078226248617910301),(836,129206173704365),(849,9150593984536695742522),(894,8043744286519219970071),(895,55617339620467223978008607),(897,1040455771153162409),(898,1139544311555612853),(902,113812742193227),(903,9298167937122211668057),(934,16108011726),(948,1094495120471548102),(949,1117024664017289336),(950,138554170458236),(951,16108011694),(952,3383583),(953,2629919),(954,8929075414271926919334),(955,13893189803),(956,103916332564659),(957,972895731106177177),(958,9150621011629736509529),(959,11437373169657520209951),(960,19260776508),(961,9150666047626010296409),(962,1288079525166702614),(963,29058670648),(964,19260776504),(965,3449209),(966,544992735422586936),(967,8264979067335235330075),(968,1094503917638443206),(969,131956832206944),(970,1026940026482163865),(971,23018594326),(972,4464634536726975152184),(973,8486484160886587252763),(974,2892063),(975,23689682966),(976,571996609764109550677930729494),(977,238052656554043),(978,129205167079578),(979,131951999328286),(980,25300574264),(981,544999332492353592),(982,8929061902373466005673),(983,101167352037399),(984,100067437764751),(985,1094495120403980438),(986,1058466873409683663),(987,127008023109834),(988,16108011567),(989,131957099675745),(990,1026937277166215368),(991,1695899),(992,4612122917624928018491),(993,14765744335),(994,15839617231),(995,129206509478030),(996,29058392090),(997,129758144512043),(998,1058448728514674830),(999,136354475212913),(1000,131956025860186),(1001,8855419025868775497821),(1002,4464634531777360658457),(1003,10551947485560669921311),(1004,8855139778499468304443),(1005,13892698183),(1006,131956428562528),(1007,131953878376506),(1008,131956429242426),(1009,139103254822970),(1010,8929093430319905046642),(1011,157236270161951),(1012,131954281029696),(1013,16108011627),(1014,1040440377856114857),(1015,968374535870169230),(1016,11437526296992653131814),(1017,1441220604597854264),(1018,9298276039463032791218),(1019,9298248970029465772060),(1020,132506923163821),(1021,157233854013465),(1022,102266998014131),(1023,2629947),(1024,1445688469694595114),(1025,4611978784842518511658),(1026,37783396492990289057349692),(1027,16108044518),(1028,932341340871843994),(1029,129758144315567),(1030,1134994526869356590),(1031,1544801199621603384),(1032,3514721),(1033,2892097),(1034,1067421837338091580),(1035,3383643),(1036,3579082731499056414794),(1037,2842939),(1038,2580767),(1039,4612231017211802386520),(1040,37783211917454912755327005),(1041,133054732320875),(1042,1139531116141191322),(1043,1008893737302753358),(1044,8264857495984155508782),(1045,3383607),(1046,4464634531777360658488),(1047,2629943),(1048,292764214899187734),(1049,133056612122738),(1050,2810167),(1051,1292563883072208918),(1052,3449175),(1053,2810143),(1054,3247018808625449877526),(1055,3383639),(1056,3209985700644520189978),(1057,1080977173152276544),(1058,1040432131183337622),(1059,9150593984536427307062),(1060,2892119),(1061,188030850195478),(1062,3416445),(1063,9150593972441799458873),(1064,113810192195741),(1065,113812004143263),(1066,932341891634380959),(1067,1135006073687965820),(1068,131955221053470),(1069,129204361674911),(1070,113262583488576),(1071,131955221332032),(1072,96218677297307),(1073,120960977592474),(1074,96218006151322),(1075,16309330098),(1076,12617998514),(1077,436899747295928380),(1078,8670811988390934077609),(1079,96217939001494),(1080,102816082550934),(1081,864778549226750016),(1082,9150404801458388541468),(1083,932341340804694166),(1084,18136064257745605194104854),(1085,1094504467595583658),(1086,3416411),(1087,2842967),(1088,1094503917571162290),(1089,2066283061724846440470),(1090,127008023109774),(1091,13893157039),(1092,8412683688093565902990),(1093,131957100101662),(1094,1044962120432017583),(1095,1040432130981970062),(1096,1040443126635159694),(1097,963884133134033071),(1098,126457662914590),(1099,8929260079443331440723),(1100,128656686170142),(1101,1134992872366907451),(1102,8929061886975671803965),(1103,102816082608270),(1104,123615100291544634567647238),(1105,9298212941231439749181),(1106,113262583087151),(1107,113262583988288),(1108,35737886253078),(1109,194069641224223),(1110,8634040080387332194393),(1111,102816149790879),(1112,113812004274351),(1113,76169411027718040785748122),(1114,113811198918825),(1115,76170591763467142023053466),(1116,16108044462),(1117,391843957598208031),(1118,120406858768467),(1119,128657893621807),(1120,128657894260832),(1121,1135030266030686301),(1122,129206173802669),(1123,27649384504),(1124,20871389240),(1125,3039553),(1126,716158662750707862),(1127,14020088509750865256508),(1128,4612208486566060326968),(1129,4612208486566060294173),(1130,569499570790385335911064158239),(1131,102816753819802),(1132,12618090910408166268950),(1133,2398346977999235465242),(1134,30226244885679970418049030),(1135,1693481561117065272),(1136,9298275992726473170974),(1137,9150639008432972570679),(1138,13651153631026661179442),(1139,175930249584699),(1140,563013731270271036),(1141,940906973449409311594649436220),(1142,1116976274834137143),(1143,1445688469694529562),(1144,9150639005139001606187),(1145,12618090910408166268998),(1146,15772434587),(1147,131956428505167),(1148,15772434575),(1149,175929981149239),(1151,1139543212648317098),(1152,96216797241383),(1153,87971601817750),(1154,7084261359569871495198),(1155,13651108582383788974135),(1156,16107962574),(1157,118211393175753),(1158,103915594293390),(1159,96218677321870),(1160,11585073225236054728730),(1161,133057014022241),(1162,1139544311555645621),(1163,9298086821201158496334),(1164,1058466323049865370),(1165,1040455769877454919),(1166,1396207697464320022),(1167,133057014923378),(1168,1116998270905163831),(1169,972895730905194646),(1170,123707943673920),(1171,1094495120404332698),(1172,8486326530506415726742),(1173,1040449725315760270),(1174,73450914556265487358607560),(1175,7084252354570109820987),(1176,1040432130981970075),(1177,113813010899103),(1178,37783396492985339442855992),(1179,1080969475833340072),(1180,1026944424662982860),(1181,1026944424931451080),(1182,129204361674894),(1183,1035928531555958934),(1184,34760011924705551143452694),(1185,1094477526070509718),(1186,1094477526070542490),(1187,7600761188634916823101),(1188,119310837670039),(1189,131953609793590),(1190,12618009843415447429145),(1191,1292583126337929242),(1192,1094498968963555482),(1193,129207314800838),(1194,623979815212884694359401136284),(1195,3579078226246335963158),(1196,120410617782426),(1197,1288077324264357913),(1198,1094498968359362743),(1199,133056142303399),(1200,2842911),(1201,15772278943),(1202,252231819058208790),(1203,1441218405574606873),(1204,3394610777814538117142),(1205,175929981149209),(1206,123159127523375),(1207,134702725243050),(1208,1288061931101593622),(1209,1040449725517127830),(1210,12765709902292852490266),(1211,1013413832088191132),(1212,3579082731499056414746),(1213,32039412254177977467813894),(1214,175926222970905),(1215,1099011914909311159),(1216,8560329705972183711912),(1217,102815746965565),(1218,123707272585270),(1219,8301998703555919470743),(1220,209463475404888),(1221,396364601467592726),(1222,3247018808627060531226),(1223,1094503914618151066),(1224,1085494518957400233),(1225,4612208495364301095000),(1226,3579082729849721864214),(1227,15090724729621026455583),(1228,113812004290730),(1229,1855551773738893404),(1230,123617277192009961460531234),(1231,15369683150),(1232,1040455771018895529),(1233,131956025942106),(1234,1121523315976364201),(1235,1121529913046130869),(1236,74962256293718160435437736),(1237,13892698187),(1238,13825916982),(1239,4612172457219889520669),(1240,15839617250),(1241,4612167953620597465117),(1242,123157516771382),(1243,15503909071),(1244,133056612319346),(1245,27649384508),(1246,16107815019),(1247,127000640020519),(1248,414381198463459354),(1249,126458871267424),(1250,76171292834334579537576138),(1251,623994928667413969166757707983),(1252,563003285641371677),(1253,8929264565456276480169),(1254,138554572242991),(1255,157788039290905),(1256,15436726319),(1257,120410079993883),(1258,118207567044691),(1259,12765709898993713274909),(1260,1441220608355999797),(1261,8929206035155875692742),(1262,1085494518957662409),(1263,8966203116541158547657),(1264,623996742166823858302160109778),(1265,1094504467595583690),(1266,138553901826172),(1267,1085496717980950733),(1268,15772278926),(1269,562985691508981786),(1270,9298140884736309698590),(1271,19194372127),(1272,1540314091594899538),(1273,129207382007962),(1274,129207382007995),(1275,14905428604010761609222),(1276,122407096840658888262115334),(1277,129207784669403),(1278,127008761258150),(1279,157236001693727),(1280,128653061644312),(1281,8929066404873313271962),(1282,1089973926376063130),(1283,539796867865449282692048142365),(1284,111613048217754),(1285,129205234262173),(1286,777500098112323837167787278395),(1287,1121523314097201318),(1288,1540347076943732806),(1289,851283146058317978),(1290,15772278959),(1291,1040450275608486038),(1292,133603280773303),(1293,1094477526137757862),(1294,1089973376687325334),(1295,21476352065),(1296,1085496717980852429),(1297,16108044335),(1298,1058448728716075162),(1299,175926223003677),(1300,1094503917571096746),(1301,1094478076094898330),(1302,1121529911972421813),(1303,102816485294234),(1304,9003105606939157643476),(1305,623995230898868868974619549850),(1306,129206509478086),(1307,1058472920455176397),(1308,131953610022966),(1309,1044962122311327951),(1310,14430101705),(1311,14020088505352482938909),(1312,129207314800782),(1313,8412701696994047139994),(1314,129208120172751),(1315,74960116241692341310070841),(1316,13651153631026661310546),(1317,127008291610831),(1318,127007486197961),(1319,1058472920723677391),(1320,14020088512500852293692),(1321,131957167800495),(1322,1058449279075868826),(1323,1117015867454570701),(1324,113812742340767),(1325,113813011087535),(1326,119861331804371),(1327,1035927981598785678),(1328,124807925784691),(1329,14020088509751536091179),(1330,1044962122311000233),(1331,113812742463647),(1332,27506309415048039130251290),(1333,1094478076094881962),(1334,128108541165735),(1335,1121529913046163637),(1336,1040428282691272873),(1337,3948040130970779901981),(1338,626467483757186866425871523994),(1339,16108011695),(1340,96218677100583),(1341,139098825031710),(1342,131956429013022),(1343,9298023808193931870364),(1344,9298023808193931911324),(1345,56524034363538295227605134),(1346,1094498968359354550),(1347,96218408771726),(1348,1035946125889749142),(1349,131956429406304),(1350,1094498968963571890),(1351,8966135553749580988598),(1352,1089973926376104090),(1353,1040432681274695830),(1354,118211393011887),(1355,1040455772025569454),(1356,65289853522526062886723734),(1357,1135039063399309484),(1358,1040455773166624934),(1359,8523422700980582056135),(1360,8523413693780991590574),(1361,1058470171944542378),(1362,9335061411529963667552),(1363,111829918476942290041921591),(1364,129204025663563),(1365,11437499272096421175334),(1366,125908511481958),(1367,977399330532155534),(1368,12618469225971206258775),(1369,76171182131347188388020378),(1370,13651396827605965365330),(1371,1040450275608436886),(1372,118210788769881),(1373,8929210537655118815386),(1374,9298140864396686942298),(1375,131955221282874),(1376,1080987069697228864),(1377,15369650290),(1378,12617969311018801094687),(1379,8264843975289668640829),(1380,7600896314770914394139),(1381,8855274911783164182555),(1382,1085496717980573866),(1383,123158188138560),(1384,131956429291584),(1385,1089970077414260850),(1386,1026926829993599151),(1387,188572083085343),(1388,36574249231379233229168666),(1389,96768768688283),(1390,113262180704314),(1391,103366643761311),(1392,846779546095444138),(1393,810742502202261534),(1394,864790096045736000),(1395,132504036835392),(1396,113262583357504),(1397,123159128309824),(1398,1040455773099507878),(1399,1094503917571063974),(1400,1094503917638443174),(1401,102816753819818),(1402,101716571013289),(1403,121510666354899),(1404,123159128260666),(1405,16108003425),(1406,138552290541665),(1407,133054732320865),(1408,136355548954703),(1409,1139539913509134509),(1410,1139539913509036205),(1411,123157785206842),(1412,842269349196808334),(1413,1135026963334570077),(1414,1013397337601654926),(1415,9150287705671201398812),(1416,9150566928848098377817),(1417,129207784521915),(1418,8265123232005697019962),(1419,106115355115578),(1420,133055941034098),(1421,138553499172988),(1422,4543804502870635784723267683778700),(1423,986391685037899935),(1424,131955220398127),(1425,136353267253345),(1426,9298248997517256466510),(1427,136355548954721),(1428,1094495120403939471),(1429,1058470170803527855),(1430,16107814959),(1431,131956026753114),(1432,106115086680118),(1433,106115086909494),(1434,1085496717980590253),(1435,1117024657037074511),(1436,129207382007965),(1437,1585335794821455960),(1438,129758144454826),(1439,990912328639144093),(1440,9298239962829606625341),(1441,1094503917571219657),(1442,8523233530552564129959),(1443,8855419025868774957083),(1444,86742604520875811462660118),(1445,131951998918686),(1446,614090803558139179633424580776),(1447,123314123386405015691821122),(1448,13825720350),(1449,6863017556719449718934),(1450,113260167438364),(1451,9298194954321929101383),(1452,8929233021562488823895),(1453,11812593830),(1454,128658297012282),(1455,13892968523),(1456,1058472916629209118),(1457,711631420401696798),(1458,128658296766492),(1459,128658297274458),(1460,8486475169637231820950),(1461,13892935822),(1462,11812593819),(1463,9150666051479267508390),(1464,68613513974664914764382374),(1465,824246703410593945),(1466,114852565094406981922807837),(1467,9298240006267967209642),(1468,1116991675178483832),(1469,136355549855864),(1470,132504037064768),(1471,9298023757610624966720),(1472,131954348261472),(1473,1058442681200779430),(1474,1026926830597660840),(1475,8486484127351483146333),(1476,968375087236792473),(1477,76171477315281164759933111),(1478,11584825526706189361181),(1479,11585118260681968443421),(1480,13651113095330339184727),(1481,76171477310752275358351477),(1482,133054732320881),(1483,124806650757288),(1484,8412557571359201657000),(1485,9298249016208954138736),(1486,8929206002164486258781),(1487,9150404784419448447030),(1488,111613048217770),(1489,1058449279075877039),(1490,8523418192982236782734),(1491,1099011914909573335),(1492,129207314825403),(1493,1094478076094898346),(1494,123155906158622),(1495,1058470169125691562),(1496,1135036313881682090),(1497,206716307021912),(1498,1040432681274720431),(1499,69823878640316744065187990),(1500,8043618117555973234715),(1501,1040437628540108969),(1502,131956831666206),(1503,1040418382992457758),(1504,8671010152272834715817),(1505,11437499272096421175318),(1506,8375664084311025746090),(1507,76472970648196654032027802),(1508,133605361377451),(1509,968375087236587571),(1510,810742502202212376),(1511,1053941280395296874),(1512,391848905400434713),(1513,927840490828922958),(1514,15705358383),(1515,981870484633411611),(1516,711654509138894875),(1517,6862891406993494630427),(1518,1008905284121591904),(1519,1035926881885814886),(1520,133606770761902),(1521,777516413555760094553181634604),(1522,15705161775),(1523,1425521),(1524,1099011913835569335),(1525,6863008500583537827867),(1526,15053106169082507141186),(1527,1094492919233421465),(1528,1080966171660509242),(1529,113643491624268673533354039),(1530,9150512902143969075257),(1531,4464548965584940310588),(1532,9298212975316300472413),(1533,1396207703839670327),(1534,7017998481112737609650588256682010),(1535,9298240006267967332527),(1536,7084252339178893434944),(1537,126457662496870),(1538,138554572243023),(1539,138554572914812),(1540,10552375379754219913247),(1541,1080962878159519856),(1542,9150512885652569923662),(1543,131956831895610),(1544,981883686357368922),(1545,9150422813660022513722),(1546,1094503917571096749),(1547,9298275991627162722397),(1548,74961665921321318558793817),(1549,9298086840441269624910),(1550,12987642848253829668952),(1551,9298239962829606887517),(1552,9150666047630171045977),(1553,34759975017706603835285526),(1554,9150566911255912357917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573165,get4 s2573165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127e03384e7093d 0x2ca247ec0ff16b5 0x2ca65e4816115b6 0x110439384e70fb9) (w 0x11cc484444189d2 0x2b540c383c509d2 0xaac0e18297079e 0x11042738067020a)) (q (w 0x110412a849e8883 0x127c12a8296893f 0x1d62033c44100ce 0x11063af82558896) (w 0x129a24fc44b0e51 0x62c4c783c10356 0x62c49489428fbb 0xddc4c488ce9253))) (q (q (w 0x309e0468a429313 0x25fc24884d106d9 0x83410883c10032 0x8cc5e3420d931e) (w 0x62c10644d1841e 0x13440978bc6841b 0x9e4412827089a3 0x24404585fe904b)) (q (w 0xb7c1b88994978f 0x9a4cac36f06da 0x30a61998337065a 0x29a20bfc13902fd) (w 0xb2c1488a698fb6 0x1e36233878c9857 0x1dba600cc010d7d 0xbb44444a7794ee)))) (q (q (q (w 0x25a2444c32d065e 0x743f749699356 0x83610687dc9357 0x2fc616c05701ad) (w 0xeac033801f0176 0xebc4248668985f 0x5c41d5866f0cd6 0x30b44324171985e)) (q (w 0xde45b2466990e2 0x19b422b87188cd7 0x8340b8866b0cdf 0x5c603383ab0cd2) (w 0x8441078acd14fd 0x19c0b8813b11fe 0x2dca0b8c20d0786 0x2f5401e46698182))) (q (q (w 0x21c400e8a828cd7 0x1bda53fc66b026a 0x236444b827584ea 0x9c41f831f0642) (w 0x2fc069803b0b0e 0x4ec47c853311fe 0x19a42fd83c314fe 0xeac53b820d02e2)) (q (w 0x8240b48c10912f 0x4d400e88af121e 0x29fc22d866c94ff 0x29dc0b888970e2e) (w 0x188c50a863a82e3 0x18b431c845b08a6 0x5c444bc63908b2 0x99c1838b6882e3))))) (q (q (q (q (w 0x24a4183ca8905ee 0x1fbc4d5805d003e 0x18e422d86229253 0x29fe229863a8c47) (w 0x4d453f84cf0849 0xf0c31c8a770c46 0x29fa267c1711252 0x24a431c84cf131e)) (q (w 0x2b344aa417182e2 0x4ec47f8211041e 0x1b1c22986c8899f 0x1dc56c813c9253) (w 0x133c4dc8b6506f2 0x255610683c300ce 0x1bc2541c4d90ec9 0xb1452d86f308a6))) (q (q (w 0x23cc1ae82730522 0xebc2c3883f102e 0x8d41724ad985c6 0x2b641bb876d16d3) (w 0x19ac4dc813d066e 0x274401e413d841a 0x30b40b68160985b 0x2b3410483d301e6)) (q (w 0x4ec21288f90a66 0x5c453b8955027a 0x1ba209ec20d0786 0x1c5c5b3853308b2) (w 0x4f610683c3027a 0x205c5448b5f06c1 0x25e42c3803b05be 0x1dc1bc83af12ae)))) (q (q (q (w 0x1344289875a841b 0x116439c86f3116a 0x1aa268c13508a6 0xcb417b830d01aa) (w 0x24a4268877d00b6 0x26e45b2820d0666 0xeac03384cf0cd6 0x4f40b880a914ee)) (q (w 0x643bb40d58786 0x5c60b480f2827b 0x1ce437988b1116a 0x83609a845308b2) (w 0x22c445a816917bd 0x8343a584550de2 0x29dc33581350412 0x58461640d581aa))) (q (q (w 0x23e421582a51762 0xf0c06a813b11fe 0x13643ee40d594ee 0x1c5a06aca7701aa) (w 0x83606a820988b6 0x116421582a50dd1 0x834336813516ce 0x83606a87170786)) (q (w 0x354106898f16cd 0x83622d875281ab 0x133e1bb84d90d6d 0x236419082750e9d) (w 0x117429986f084eb 0x19ac01e83c308b6 0x18ec33485f489a3 0x18e433485f28a27)))))) (q (q (q (q (q (w 0x1e144b5851308a6 0x23642bb85510a2a 0x25ec5344513866e 0x144025807f0042) (w 0x116432b863b0de6 0x84615466d88a6 0x18e422a807f0de2 0xec437866d0e96)) (q (w 0xde41ba8b650a26 0x24a44dc8ad905c6 0x144e013833716ba 0x17d4336c9cf0f09) (w 0x19b42f947778c76 0x16c3bb84530c72 0x29a336c9290076 0x1db411d8037074a))) (q (q (w 0x19fc3e080f316ca 0x3414d816904e2 0x8409e82cb02c2 0x28f42298739006f) (w 0x8ec39a80368477 0xc1c50e8a3d01fe 0x29dc28989ab0cda 0x24a406a8b5d09a2)) (q (w 0x78c079403780ce 0x4f40b0816900de 0x287417b830d01fe 0x16c037c0211852) (w 0x116439c85f50de6 0x8ee1a0833308a6 0x115402d806f0de1 0x8ec39a874b0efa)))) (q (q (q (w 0x19c28980370666 0x29dc26880d50756 0x1bdc03f8bfc806f 0x16fa037c4590d42) (w 0x21bc44a806f05aa 0x1e2c5d982750076 0x161c2c5883f102e 0x9c19b8a15183a)) (q (w 0x1e7c44a406f881a 0x1164606423b983a 0xec02d823b0efa 0x1bc4d58a15060e) (w 0x134401b813911fe 0x35453b83ab0786 0x1db43e08928806f 0x17d211dc33700df))) (q (q (w 0x222213ac77d08a6 0x1cd4378829b8042 0x1bca1d2c45308aa 0x1d2c39c84590536) (w 0xeac13a805b074a 0x9c03783410666 0x13640338b5d0476 0xdc06a8a770cd6)) (q (w 0x8ee22d86ac80df 0x1e8c363429b807a 0xddc1d7845b0b22 0x134600f87ee874b) (w 0x1b1c37884190c72 0xcdc013845b08ba 0xa6c033803d074a 0x83401e429b81aa))))) (q (q (q (q (w 0xa6e53b84d90536 0x1aea1d2ca1515b9 0x1d4a289c6fb0f82 0x144c22c86c70f82) (w 0x16fe0b688fc8a27 0x17a21ddc1390775 0x2fbc3be866d88b2 0x144c19b8341004e)) (q (w 0x28541d58067074a 0x1fe426c83bb172e 0xdc037829b0b7e 0x1f9a01bc0d514ee) (w 0x2854374406f929e 0xf438b8b6708b2 0x3fc0af40d58412 0xdc06a420982da))) (q (q (w 0x35622d803c806f 0xa6e58f80191575 0x2c245e7845317bd 0x26e4402876c874b) (w 0x26e424681748a27 0xdbc1b682df06e2 0x5e40c283a50026 0x1db42df81350422)) (q (w 0x29dc33586710426 0x136401b83e5006e 0x116c363417594ee 0x11741f186f0874b) (w 0x19fe01e83c308b6 0x19aa3bbc21b1009 0xdba33fc0370cfe 0xdc44c9479f854e)))) (q (q (q (w 0x2226211836d085a 0x25561e183bb1251 0x114c22c82a30de5 0x115415186f092af) (w 0xdc41b689570e96 0x1db45ae821b0a26 0x1ab422c86a08a27 0x1234153888892af)) (q (w 0x25ae50a86f69113 0xf0c444874f08b2 0x1bea444c9550a26 0x22243a98459142a) (w 0x1bca289c9550a26 0x222622984590b66 0xdc0ba85130cfd 0x16cc378451380ce))) (q (q (w 0x25ee444874b08aa 0x78c2e38ab51711 0x9a447380f30a92 0xa8c0b0828302d2) (w 0x25ec2df80130032 0x16c614832f05be 0x2d744dc876d04ea 0xcdc1a0802702fe)) (q (w 0x19fc4aa85130666 0xdc53b83ab00ce 0x29dc26c81750786 0xf41538bd482eb) (w 0x20fc4f8864e8507 0x239c0798549030e 0xf04494876d02d2 0xa9c0b08957133e))))))) (q (q (q (q (q (q (w 0x16fc00980190546 0x9c19b8283004e 0xdb416f82f10fba 0x5d453b806706d6) (w 0x2fdc0134283806e 0x1bc410d82a1124e 0x2f5436386ad0ea6 0x19c01e845b08ba)) (q (w 0x5d414187dd06e2 0x239c3b64513806e 0xa8c15389571252 0x1f741d785910aa2) (w 0xdc1b7806706e2 0x9c02d82748cff 0xcdc1a0879f1852 0x9d601b83ab0cfe))) (q (q (w 0x222433fcc030e95 0x132410d85e48de3 0x10a40e2842d03c6 0xeec09c8b970902) (w 0x2d5c02186f10ff2 0x9cc52d89570ab6 0x21bc41f884d0636 0xebc01d85870b12)) (q (w 0x9c2df8337132a 0x9d416f82f106ca 0xa0c1b887dd0a26 0xdc0ba8a7700ce) (w 0x1bca01bca7709b2 0x5d633f845308b2 0x29fc31c42758f7e 0x9d613a80368507)))) (q (q (q (w 0x5c00780150cc5 0x3c4f489d08a27 0x144c13a8037007a 0xde53b803704ea) (w 0xdc3a8845b0cf9 0x1be450a875884eb 0x1d4413a845908a6 0x443f74275806e)) (q (w 0x1d6214dc29b163e 0x86c2de466388a6 0x4d4108467d8a7e 0x1bc604b8aba8cff) (w 0xdb23cfc01f09dd 0x272a3eec29f012e 0x232c23b47038e06 0x222603989108ff3))) (q (q (w 0x16e2378c2a30de1 0x123446841e983d2 0x24c4f945b9844e 0x1da654f876892ab) (w 0xe24bdc13514bd 0xe60358071034a 0x1a0a035c2610b49 0xa4c39040719242)) (q (w 0x1c820d2c75b0df6 0x113c3aa425784ae 0x23ac38c4293937a 0x213443e81a506be) (w 0x169603f835e834b 0x1a9a475c78512c2 0x7643d0492185a6 0x30402c890292c3))))) (q (q (q (q (w 0x263e5f2803c9207 0x264e35d84550d91 0x267e38c84550dd1 0x19f44e5c54b11cd) (w 0x1aec22c86c68cfb 0x1ba422c8716939f 0x27ce2728bac93e3 0x1bca534c2d50e61)) (q (w 0x1fca53fc9bd0526 0x3e40db4a9f83aa 0x13844844ab583ae 0x16f629f85bc9577) (w 0x2b6637584550e51 0x1b2a41bc837015d 0x112c35847d98fb2 0x251c37d4b1f8d5e))) (q (q (w 0x182c4eb862c928f 0x2d5e113824693af 0x2d7e35084550d5d 0x248635089210d61) (w 0xf2507c101141d 0x150c3644bad88ba 0x10445445438c0e 0x16442a888fa97ef)) (q (w 0x300e454862c97fb 0x1d62592cb250df1 0x1d6a60ec6f908aa 0x164a615c6fb08aa) (w 0x29425bacb750a8a 0x27022a2c2010a8a 0x5e446d49c18582 0x41454981c90396)))) (q (q (q (w 0x30b6270872c91b7 0x1892055c0ab0b01 0x21e20f4c5eb03d2 0x145405945eb8442) (w 0x1e5e3cb832290f3 0xc8a617c07906a9 0x29b40af483b9076 0x1ba417189d694db)) (q (w 0x2f6a4ebc6e70df6 0x10aa5edc0af0f0a 0x1fca618c1371742 0x1d72619c7e70ee6) (w 0x1dcc0584c3589ca 0x30e603a8a27186f 0xd7261dc2dd0e59 0x72c4544c3d855a))) (q (q (w 0x3106273875c987f 0x1eb2621c0750161 0xb2437b4c45822e 0xbf401688dc8593) (w 0xbf626f8762805b 0x1e9246ec2730641 0x78c56947a58122 0x136c26c891e988f)) (q (w 0x172c28a87fa9893 0x139c3664c4b8966 0xb7426d872c989b 0x314626f86ca989f) (w 0x1afa629c37706b9 0x1f6c1904c5591b2 0x315e26f86ce8fb7 0x315c254803715cd)))))) (q (q (q (q (q (w 0x316601b86ce98af 0x316e4878b0901e5 0x1aec16a89250d81 0x316e09a8c5a98bb) (w 0x317e2b8887d06b9 0x5821fbc10507ed 0x2b5c1914a819502 0x318e0c086b098c3)) (q (w 0x31962f280470d05 0x319e0a181410405 0x1ba038c5e100e1 0xb8c1af406f80fe) (w 0x31ae40e820298d3 0x3360668bdb0d49 0x1aea5edc4530e51 0x15a40924c6d97ea))) (q (q (w 0xd8c09f82af052a 0x15fc10282010b4a 0x11f42db85b50a02 0xefc3a6413f80fe) (w 0xdfc24d456994fe 0x1e063c080ae8937 0x4a4115816715c1 0x8ae0f488a882cf)) (q (w 0x31be138827b12a5 0xd820cac19509e9 0x3a449b44f586f2 0x145e0bc8516926f) (w 0xd823d8c7b10599 0x1b1a638c4c90822 0x47c2144c73889a 0x88451f8203085a)))) (q (q (q (w 0x13d603c84f498eb 0x14b263bc0710455 0x41453b4c7985b6 0x302a63ec1c718f7) (w 0x68c0af8af50296 0x31f409a8c7b18ff 0x594007867098fb 0x31ee63d813518fa)) (q (w 0x19fa033c4e300cd 0x45c5ad4c7d8122 0x302e6058c7b037e 0x6fc640c17716b5) (w 0x302c0f080e918f6 0x4a463f820a83c3 0x31ec0df81bd03c2 0x1e0436541bf8386))) (q (q (w 0x1cf448680f30452 0x3c039863d0426 0x31f410881bf01fe 0x18f20dfcc7b0076) (w 0x2b5400e86cb0b06 0x6140e0816502be 0xec39e8213037e 0x70443041bf98f6)) (q (w 0x31ec0df820b041e 0x86c1aa41bf826a 0x23cc1718c5e83c3 0x1d6c1bf861686ab) (w 0x1ad40ea869c90c3 0x1a5c4ff863e9817 0x1c6c03f86b098bf 0x31f602e8a9498f7))))) (q (q (q (q (w 0x31fe3d2813b1405 0x6b60a784d30359 0x14fc4268a6303fd 0x298e0b68a7089a7) (w 0x320e19088351785 0x20bc3f94c85808e 0xa745214c879786 0x14c442870a9913)) (q (w 0xa9409c842a9917 0x323e15f8afe991b 0x1d5a61bcc37048d 0x23fc3ae4c918896) (w 0x1d3c1e189b9089a 0x324e0118c5e91ff 0x4dc0b081110f99 0x75446487f0992b))) (q (q (w 0x2b7e09d8ade9193 0x325e0f681e31821 0x32660f181850389 0x1d32630c05318c1) (w 0x326e09a82090042 0x10a4252826b0891 0x101c1e28949097a 0x82464d82e7141e)) (q (w 0x4d40de818b01ce 0x3202173c0210026 0x7043388b5b0296 0x19c00782e709be) (w 0x8240b8815e85cf 0x14dc4674209830a 0x315435e44a5848e 0x1af600f889e8a6f)))) (q (q (q (w 0x91a44fc4bb0e55 0x2d0636589499682 0x59262ac9ed0c65 0x135c0e0813505ce) (w 0x2b1e56386c085cf 0x326e27084df1211 0x22c4614c9d827a 0x53c1074c9f812e)) (q (w 0x101c16780f3001e 0x10a458983c307ce 0xf4464e88b9054a 0x326c26f81850316) (w 0x4ec0fa440785ce 0x3cc0b9811c83eb 0x10a41e981f5118a 0x6f40c2813b054a))) (q (q (w 0xb9c64d84df0382 0x22e208ec40709c6 0x47608e84df05ce 0x10920b9c8f51565) (w 0x15cc38d41bd826e 0xb9e26f869883eb 0xc82203c18b0921 0x328619c8c9d808e)) (q (w 0x5da651c13d1289 0x23f4079490d921a 0x169423a88ce91fb 0x14fc43e884d0402) (w 0xddc3f3807f0a1e 0xd261f583488b4b 0x6aa1f5c11d038d 0x6ae0c584a7012e)))))))) (q (q (q (q (q (q (q (w 0x326401d80191329 0x139437586e7066e 0x25c4a284df0df2 0x2e5c0f6839c9933) (w 0x251451581471932 0x1bac01b8097077e 0x137c0d586f909ca 0x8c450c414789b2)) (q (w 0x7b423f8b970c16 0x6ae03386bb0396 0x4141cec4570079 0xefc37981ab1436) (w 0xcdc37d818b094e 0x28ae37586f90dce 0xefc082839d0de5 0x28ac0f184071436))) (q (q (w 0x1bac26c8147006e 0x51e26f86f909ca 0x2fa4203c2731421 0x152424587ed107e) (w 0x8b44b3882d17a6 0xdc50c82130462 0x77c23f860b0316 0x1b9c19b81470bd2)) (q (w 0x137c37c84e50dd6 0x19c35d84d90df6 0x1ba41788b3e828f 0x84c33c837106ee) (w 0x77c23f860b1432 0x1fb603386bb0682 0x7240d583ed1571 0x2fbc5c4805b094e)))) (q (q (q (w 0x51c01b87ed0bd2 0x62c37586fb0df2 0x51e26f84d909ca 0x51c0d5c7bf1945) (w 0x414590803c828f 0x1e0431647ed828e 0x62c10880730122 0x1e0601d80670d76)) (q (w 0x1fb60a387ed0e99 0x29fa4b3c33b1059 0x21a410987810276 0x51c0c587ed1286) (w 0x81c56d41478356 0x63e076818e8357 0x160a103c4d70ec5 0xcdc1d7478180a6))) (q (q (w 0x70e1f581c28fdb 0xe5613382eb0729 0xa4a05bc3d3016d 0x4c45664293857e) (w 0xe56137839487d7 0x1492099c2850265 0x24414d428581b6 0xb612f802c8537)) (q (w 0x582292c09118b5 0x12a401b4943826e 0x149600e8524806f 0x2332508c1d51151) (w 0xcdc3cc48cd8112 0x8cc1178b969457 0x19fe04b867e9573 0x1fb2482c9050c49))))) (q (q (q (q (w 0x20bc3f84b219026 0x2e260ec8798967f 0x31aa5f4c0790c21 0x2ee262dcc4300ea) (w 0xa2c1a44bb997ae 0x1aec60085428517 0x27021a4c6bf0d82 0x15ec1af454380ee)) (q (w 0x299408c8a708af7 0x1ba403f86a094cb 0xde433c4c6b8c5a 0x44608885d29933) (w 0x1a022e9c9050c81 0x7543af4c0b9816 0x286a651c6950d96 0x21b607f886d022e))) (q (q (w 0x1ada50dc3770df5 0x329644d8605044e 0x2e005800f014d 0x5c2053ca1b0dd1) (w 0x11643a8417182da 0xbd41b74a1b8df2 0x86c2ef42f586da 0xab615685848bbf)) (q (w 0x11ca0a1c1430699 0x2dc215434d820a 0xa8c61340b78846 0xd8c40d8204984f) (w 0xc8a653c2e30302 0x1b2a41ac1b9106a 0x11343a94c7398e6 0x1a92655c7611953)))) (q (q (q (w 0x1a7c35986a7051e 0x2e743b24cad8c92 0x32be424831a973b 0xeba658c2a706cd) (w 0xadc1c34cb397da 0x142e2858592870f 0x2dd240dc81b1221 0x139431e4b758302)) (q (w 0x1a4c47d8758996b 0x3c1074cb78d92 0x1dc5ec86049973 0xe8c309839e97b3) (w 0x2f5c5ec86a4873f 0x2ae055835e8747 0x1aea5ebc89d048d 0x2f3a5ecc60b0432))) (q (q (w 0x2fac3454bcf88aa 0x20e4161832097d7 0x23bc2d64cbb8a22 0xd1c19648ef8432) (w 0x11ac2144cbd85da 0x8c52f4cbf8542 0x1b442468c4a9983 0x1b3c3f4834109b2)) (q (w 0x312e2f280710d06 0x285c13f8a350f29 0x191632282029987 0x2812662c7bf0ad9) (w 0x11744394cc788e2 0x21ce3f7801d007a 0x352664c3d7139d 0x23e2664ccc90042)))))) (q (q (q (q (q (w 0x332666486c7077e 0x1b1c06a8021139d 0x29ae1148a6a9997 0x9fc666c2a514b5) (w 0xc445a18270999f 0x2d0e22b86c88623 0x16da668c4510d95 0xb8c55e4cd38f0e)) (q (w 0x1c0255ec47d08f2 0xf1c389873f1722 0xcdc18d4701879a 0x1fcc3b987849723) (w 0x18e420c87168ee7 0x102620487d499ab 0x25ea3eac2a51015 0xaf4237480b8042))) (q (q (w 0x138416e861092f7 0x182a66bc4df0c32 0xdb45854cd98f7e 0x28bc2924cdb86e2) (w 0x28a266ec1350122 0x2f9a143c87b050e 0xb2c16b860b0042 0x185a66fc2d70c16)) (q (w 0x337c1528ce18896 0x329266fc2d70c16 0x185a671c2131432 0x28a44478ce5873a) (w 0xdc00b8015001e 0x335c30e84e50c22 0x185a673ccdf0c32 0xa8c153860b08aa)))) (q (q (q (w 0x2c2c673836d19d3 0x1364272861106e2 0x182a675ccdf0c32 0x9cc1638ced88aa) (w 0x161c30b883f0636 0xaf419b87ed13c6 0xdbc45b860d05be 0x339c674836d124e)) (q (w 0x1394308803709b2 0x335c30e8cdf0c32 0x16cc305460d99d6 0x339e22b84550c02) (w 0x76c0c38bef0921 0x185c1df8c151322 0xdc33c85db19ce 0x335c30e84e50c22))) (q (q (w 0x1364273860719c6 0x18346758cdf0c32 0x139c2c1860683b7 0x176a306ccdf0c32) (w 0x17fc02e80570812 0x8f40f5803b0c1a 0x139c30384e50426 0x186426c81db0fee)) (q (w 0x7ae66b861d19be 0x10b42e88c9f0985 0x4ec21485c7041e 0x26441db83c508f2) (w 0x7ac43481791732 0x76c3fb861b0c3e 0x1394308803709b2 0x337c30c8cd70c3a))))) (q (q (q (q (w 0x10fc21441eb8c26 0x8f46738616847b 0x337c30c81eb025e 0x1cc61b85fe825f) (w 0x18445858cdb0126 0x181c0978ca509ca 0x337c30c84d909ce 0xcbc4af8a1c83d7)) (q (w 0x185c013842b00b6 0x339c1998337161e 0x335c30e81eb100a 0x186c30f84e50c22) (w 0x181c0978ca503b6 0x337c30c84d909ce 0x9c5e581fe83d7 0xcdc58781cb0a02))) (q (q (w 0x131c40288d10bae 0x7ac08f801519b6 0x1fdc0978605194a 0x335c30e81db0c36) (w 0x136430f84e50c22 0x337c30c84e70c0e 0x185c152860a825f 0x223c01e845708ba)) (q (w 0xdc09780190026 0x337c30c84e50c22 0x9a097ccd70c3a 0x24442b7861b06ce) (w 0x25c04986050bfe 0x14f46748cdb00e6 0x180c12285490ee2 0x181c66b812f10ea)))) (q (q (q (w 0x1844585837109ce 0x337c30c84d909ca 0x327c50488b683b7 0x76c1098ca50fba) (w 0x184426c83711616 0x1864273860709ca 0x4ec67241db99be 0x139c3038ca5026a)) (q (w 0x7ae66f861909b2 0x2f1c30789c119b1 0x7ac1078073012e 0x181c26c8213194a) (w 0x76c66f861909ce 0x18544db860a83d7 0x2d522edc45b08ba 0x9c2ed8601152a))) (q (q (w 0x9142a788110fda 0x181c097887503d6 0x76c66b861d09ce 0x337c30c84e50c22) (w 0x76e22d8614825f 0xfc20f5c27318c1 0x46c5b7424588da 0x15dc562411b87e2)) (q (w 0x1164305446d8f0e 0x20fc2a884c08bb7 0x176c30a44c18aee 0xc642e388e48bb7) (w 0x31ba300cc870a92 0xedc23b82df083a 0xe2e238838b138e 0x2a145d38547041d))))))) (q (q (q (q (q (q (w 0x13aa20ec2f106d6 0xca4542454788de 0x204c3f9460d952e 0x149409a8a128fbb) (w 0x1ec454e45258ce2 0x8c44247b184fe 0x204e0828aec8fef 0x2dca4e3c3391031)) (q (w 0x61c2484a098192 0x2d561df88f4961f 0x23c408f88551839 0x47c42a8b2296e7) (w 0x2c8e065872f11e2 0x1cbc591816f164d 0x2c02065c8f10196 0x1cc40486f902de))) (q (q (w 0x190447880cb16e6 0x91c41781b88197 0x59443b80f50076 0x8c60e482f983a) (w 0x1a6444787509647 0x1d64591882f08a6 0x47c32080cb0d9e 0x7ec0fe807311e2)) (q (w 0x106c1f940cb8d6a 0x111c113881483f7 0x22c04b861b173a 0xfce09b820f0eca) (w 0x24f44af844f0591 0x1f94107800f002e 0xf0c09b875d1782 0x23243b142c997fe)))) (q (q (q (w 0xfcc07a869709ae 0x32e40bc8165111e 0x106e36681370416 0x106c1098c370d99) (w 0x106e04880730c7e 0x1f9627484e7123d 0x1c2a40ac4570ead 0x20be1d58b59148a)) (q (w 0x1f9436681df05f9 0xc141a983bc91e3 0x137c3b184b3096a 0x153c3c58811075e) (w 0x20bc47882490a9a 0x17e439f86e105b6 0xb743ae87e50d9a 0x116c3a784570eae))) (q (q (w 0xb5400486f70cf6 0x7ec16340098bf2 0x139439641fb84f6 0x1d72004c00906a7) (w 0x2633d800908a2 0x30d21deca170e15 0x19ea417c67b08a2 0x290c45b48f1902a)) (q (w 0xf9c4af843b03f6 0x10ac21487bf0786 0xa844a9801107f6 0xb743ae8aff1482) (w 0x23c4417872d0e82 0x32b44c1886a83f7 0x10ec3b283770f82 0x4438587c5066e))))) (q (q (q (q (w 0x1c7439682cb0f6e 0x137c3b1845d0dee 0x1d3c47884510eba 0x1b3441781fb08b6) (w 0x1c2a1f3c7e50cf6 0x21ac01d83371986 0x2439687410b06 0x1bdc22d874f11e2)) (q (w 0x1f94366882f08ba 0xa941f340098cf6 0x19ec22e86f711e2 0x24113861b0116) (w 0x1d941bb84190d66 0x1d8c38e872d09b2 0x7ec228875d09be 0x1f9433d86cd105e))) (q (q (w 0x11744b186f68013 0x19ec40a80090c7e 0x7ee4b18afe8013 0x3041f3c08510c9) (w 0x149221dc00907f7 0x19ee04880090e82 0x19c40ac5830d99 0xec52a8a050426)) (q (w 0x1bda417c009026a 0x257c1bc8a5b0a86 0x22c38e87cd0c36 0x23d400b8097001e) (w 0x19ec31f8009105e 0x223c3d880648a87 0x841e280091372 0x150c0048135092a)))) (q (q (q (w 0x150c3ab88230cf6 0x208e12386cc8a87 0x1d04292882f0c7d 0x13a420d482f8012) (w 0x2441788f50786 0x18fa20dc5430e5a 0x112c61a482f8166 0x106c3ab85430e5a)) (q (w 0x150e0ec81b68837 0x2e5452f82a51255 0x17c031801d0272 0x5fc00448f18012) (w 0x37c0b48ad2923f 0xf143ab844b0eba 0x2074621493d8012 0x80a4c1cb8f12bf))) (q (q (w 0x240b0811f12be 0x1acc3b280750442 0xff24afc63f0c36 0xb2c40b871d173a) (w 0x1b3412385491482 0x26e4226875d02de 0x243a784590dee 0x1d9430d863f0442)) (q (w 0x1d41108c3687fb 0xc45208b9c940b 0x1bdc64589710a1e 0x1d74225844f0eae) (w 0x2b54129824f0d2e 0x2814366806702de 0x243a0895f07fa 0x186c31f80750eca)))))) (q (q (q (q (q (w 0x14a42d340318d66 0xd4a092c1250872 0x84004424f870a 0x1bdc2278c4084a7) (w 0x1dc42a4882304a6 0x88431f80311886 0xc63b286b30c36 0x93e30d824f0ec9)) (q (w 0x276110809d048d 0x1c2c0ea833708fd 0x35c26f80590ec6 0x94e11f861b0e5a) (w 0x94c06488310bf1 0x29044dc81050d2e 0x1e443b871d0076 0x3d4127809d00e6))) (q (q (w 0x8c3b286b30c36 0x2763ae80090062 0x8c04e813d02c9 0x1d7462680310012) (w 0x94e0b78822813b 0x290438e8465135d 0x2401182cb0522 0x1d9430d844b0eae)) (q (w 0xc601886b3013a 0x30d204ec33b1939 0x2c6401886f7089e 0x27ac36640318062) (w 0xff6058863e8677 0xff221cc8f10179 0xcea1fec0090046 0x5bc489452989d2)))) (q (q (q (w 0x31042948c3a8b4f 0x94c004433b8676 0x208e19d8a8284a7 0x1d92478c0470e15) (w 0x208c3ae833b189e 0x208e0f68c468677 0x169e00485a70d99 0x2894538819d15a5)) (q (w 0x2ca4afc009026e 0x208c54949719976 0x10c02985f90d2e 0xbf2021c0090076) (w 0x14a43594823866e 0x14a6004811f026e 0x81a4d7c19b1089 0xda103c5f90682))) (q (q (w 0x9240ea8697052e 0x27ae00484e70d9a 0x169a502cc930011 0x13d42c0855117ae) (w 0x24cc14882a10e3a 0x2bfc04c81f70012 0x21ac26c824e89eb 0x1b34385889d1046)) (q (w 0x1d74447816f0f62 0x20cc4dc844b0046 0x26427a83c50eae 0x20c2127c1f70012) (w 0x1a5c3d886cd11e2 0x594447816f01ea 0x26e422580230eba 0x241e287571066))))) (q (q (q (q (w 0x239c2bc897489eb 0x1d8c2f0878c8af3 0x223c26c84d70eba 0x15e43b288ff040e) (w 0x1d72103c0090046 0x19c0b780c30872 0xa8438e82070d9a 0x2401189330522)) (q (w 0x186c21d85f909ea 0x2bfc19d811f049e 0x1b343e08a82840f 0x31f4385882302de) (w 0x1acc103807310ee 0x1d7441980090cf6 0x1c72103c7570896 0x20cc011820709de))) (q (q (w 0x323c4b542078012 0x2daa103c009040e 0x7ec41988550046 0x20ca0fdc009040e) (w 0x12540044207827a 0x317a103c2071066 0x7ec417424f83f6 0x1c741c98b388677)) (q (w 0x1d0403a807f0c36 0x4dc5018a248873 0x2c421c86b30877 0xcec01d832f04fa) (w 0x81c0fd863f0012 0x151a19dc24f0e16 0x59c0c7814f07d2 0x4dc4af815f0576)))) (q (q (q (w 0x81c1d580091746 0x186c644871c8873 0x10e4359807500fe 0x17e43ca834f06a2) (w 0x18fc3a080b10ff6 0x1c2c34b820703f6 0x1d8a127c33b049e 0x152448984df13d6)) (q (w 0x2414b824f0ee2 0x1d7401b82fc849f 0xcee127874f089a 0x754619891f0e39) (w 0x1a5c3b281fb0c7e 0x1d7426c82fd0d66 0x11343ae83c3189a 0xcec103824f0e9e))) (q (q (w 0x81c004833b0876 0x81c5b68008840f 0x93e161898c840f 0x239c30d82e50d65) (w 0xeb426c87651392 0x94c109816f0d9a 0xbf219dc2070012 0x5bc366824903ba)) (q (w 0x130a0eec2070012 0x1cfc3708199095a 0xebc0ee81431506 0x94c12482db0676) (w 0x1dc442685490b0e 0x18fc32d80b10a1e 0x1b34230840d03f6 0x5b4569819302de))))))))) (q (q (q (q (q (q (q (q (w 0x244c103800902d2 0x1c7415086888287 0x52c52a86b300fe 0x81c0fd863f0012) (w 0xe820c9c14300e6 0x9fc0ad83f50972 0x10c3858885142e 0x24230844d0e9e)) (q (w 0x64c10381fb0c7e 0x56465f41998076 0x18fc03f871d1482 0x6643ae814303f6) (w 0x29520eec2070012 0x77435981371426 0x6643ae816d15a6 0x50c03982070012))) (q (q (w 0x5ac40a41998326 0x844109819d15a6 0x18fc004813714aa 0x50c039820703f6) (w 0xf0a0b5c1990326 0x290c0ac842b149a 0x186c38e82a11482 0x5ac359807500fe)) (q (w 0x7ec31f80090e82 0x2bfc0a18073040e 0x235c5498a908287 0x81c4dc893d0012) (w 0xef20acc41b0286 0x26e441983331046 0x50c3ab844b0eba 0x22140ad8a9c82d7)))) (q (q (q (w 0x24010883282b7 0x20e43ed41938286 0x1cc0ac41998a22 0x10c0c98199015e) (w 0x106c0b5815b0e16 0xf140fd863f0012 0x26e449e80ed1066 0x31e20acc143040e)) (q (w 0x5ae10d886b0702 0x10c2c1821b1505 0x24f407681fb0c7e 0x1d740b786cd1372) (w 0x240a187570896 0x10e0ac86b3040e 0x26e4021815b0e15 0x81c0a183c51066))) (q (q (w 0x50e1a980438012 0x242278ccf0ded 0x32440a1875d0e16 0x30b20acc1430eba) (w 0x1dc44ad415b8086 0x17e431f854900fe 0xc406780c511ce 0x1d9435980430e5a)) (q (w 0x240108a408063 0x33e3ae844f0dee 0x1cc03f88090c7d 0xff40b241938012) (w 0x41412385490ee2 0x2fec05e419d8012 0x1f5c1fe863f02ca 0x7542a487711056))))) (q (q (q (q (w 0x14a40ce869711f6 0x33c38e80310326 0x1b3410d844f0dee 0x10c39687650fca) (w 0x1d8c35981590012 0x1cb426d875d02b6 0x28145ca40318086 0x250c64a890c819f)) (q (w 0x23ec2a48771019e 0x1cb434b84e10ec6 0x1b343ae81590086 0xc40048c490592) (w 0x4145b88a92819f 0x2ffc09b841b019e 0xfcc00480311892 0x31241648bff0d9a))) (q (q (w 0x1cb427280090062 0xac409240098086 0x205c2ef83610282 0x30d2018c8e70a92) (w 0x24021872d1922 0x10e0118aec8013 0x1d72067c7bf1011 0x243a78143089a)) (q (w 0x19c04888728013 0x2ed45798ae4824b 0x1b141048a6302d2 0x506082815f00ce) (w 0x1b2c082851f10b9 0x50603381370282 0x10a4344846b02ed 0x2bd4082815f00ce)))) (q (q (q (w 0x4e44478013176a 0x566171813e8287 0x123423c88790b6d 0x2b940a6887a82b7) (w 0x61c14b8119028a 0x41403386c515e2 0x11a421341198286 0x15645d78c810026)) (q (w 0x464622810500ce 0x1b420a6c88f0282 0x137c26c86cf02b6 0x2874314803b1902) (w 0x50c0bc8105003a 0x19c0a081190012 0x56c076819082b7 0x50c447814d076e))) (q (q (w 0x4e40a08119188a 0x4660338665052e 0x4400c82cb1325 0x1aea0a0c0670232) (w 0x223c364802108aa 0x19c33281410232 0x50622586ca8233 0x5c20a1c44b0d91)) (q (w 0x5365da8297030e 0x1184228811918e5 0x17a422785f682b7 0x241788a0c8323) (w 0x67657780088327 0xddc0f041dd84e6 0xdcc1ba852c83c3 0x81e546800883f7)))))) (q (q (q (q (q (w 0x22129c66d0be5 0x11c34a42b18b7a 0x1f4c0fa42c98bee 0x6820fac72b0592) (w 0x27fc01341a187aa 0xbf6139870c8593 0x9a19dc4890011 0x24c432435380a6)) (q (w 0xef6273875e8743 0x83c5bc814b0929 0xfce3df88b5145e 0xb543af84e50e5d) (w 0xff601086f905ae 0x1b2220dcc29075d 0x213463841418282 0x289401e442790fa))) (q (q (w 0x1ba420c86a08873 0xc8221dc45d0df6 0x86c100446995ae 0x128c2b1446b80fe) (w 0x5a45c1448993c2 0x12e610d85a48947 0xda6151839306d1 0x1e6227ac87b0011)) (q (w 0x22294cb25014e 0x61c00442f185e2 0x6260c48008830f 0x2224ec49d0011) (w 0x121400444a18942 0x120e2418008890b 0x22243c4870011 0x11c41e243bf877e)))) (q (q (q (w 0x12062408008878b 0x2217bc47105ed 0xbbc00442ed85da 0xbe623882f885df) (w 0x111a0c5c18b0011 0x249c004444788e2 0xf0e23883c28a8f 0x222bcc95d0011)) (q (w 0x157400445a792a2 0x16f64f080088abb 0x222f0c47113b5 0x1e4400445f993be) (w 0x173e2e780088c37 0x222eac5d50011 0x2834004463f93c6 0x199651880088cb7))) (q (q (w 0x221dac3b50011 0x2a3c00443918722 0x19ee2388a1c8cdb 0x22344c9c50011) (w 0x11c4548469794de 0x1b163fa80088d67 0x2224cc4990011 0x129c00446cd9716)) (q (w 0x1b864968008894f 0x2e6a37bcba70011 0x11c45c9470b88e2 0x1c764bf80088e1b) (w 0x22396cbab0011 0x2a14004473f945a 0x1d3e5e480088e83 0x220f3c1e70011))))) (q (q (q (q (w 0x245400442898512 0x1c1638280088eaf 0x223aec9a70011 0x28a400444918922) (w 0x193e32780088ec7 0x222adc55b0011 0x2f8400441838306 0x1e4660a80088ecb)) (q (w 0x222e6c4710b99 0x11c43ba45638ac6 0x1f6e51980088eeb 0x4223d6c4710f59) (w 0x11c4183410988e2 0x1f965948008860f 0x1c0a14dc4710535 0x11c4378470388e2))) (q (q (w 0xd9e1b380088de3 0x223faca190011 0x11c459247698ed2 0x20564a280088ff7) (w 0x31fa411caf10011 0x51c004482f88e2 0x126e24d8008828f 0x222ddc4710b75)) (q (w 0x11c40c7483390ce 0xbd623882f4831f 0x22433ccb10011 0x19f4004486d90da) (w 0xa1e14380088cfb 0x22439ca6b0011 0x1ecc0044879961e 0xc4618880088f67)))) (q (q (q (w 0x2243dcb550011 0x11c4380489d9992 0x183630680088e03 0x22181c3030011) (w 0x107400448b5997a 0x5360a68008883b 0x22440c8810011 0x122400445698ad2)) (q (w 0x11c623885288013 0x1cba244c7d90d61 0x9443384529984a 0x16e2128c09110ca) (w 0x2b0c29245b983aa 0x2444d586b305e2 0x2e5c14383ba91e3 0x7464a8a5f1612))) (q (q (w 0x23fe09a8a2f0d66 0xf3c13687b10551 0x23c466e88af14be 0x27c00d89ab11fe) (w 0x740488865041e 0x741288a81026a 0x24409a820f0422 0x304464c8bcc8037)) (q (w 0x14943a28aa515ca 0x135c4bb812f121e 0x84c00d8b690466 0x9441078a2f11e2) (w 0x164048801d026a 0x1054101401b90e2 0x27e03c837f0442 0x3142119c7f71325))))))) (q (q (q (q (q (q (w 0x181c5ba86cf089e 0x24c04286bb0d7e 0x6c34e886f0956 0xc241d983a884a3) (w 0xa9c1b6836f0852 0x1b4430385930d7e 0x9b609c801b0d3a 0x28615380a106d9)) (q (w 0x1b0416a8ccf0d75 0x2d605a826d018a 0xf9c03985eb0c0d 0x14d429f80b510ca) (w 0x604128803b0372 0x3d400d869d0da2 0xefc1dd40b590b6 0x297a05ac233016a))) (q (q (w 0x21ba119c01d0272 0x20ac5e14085810a 0xcdc38f42518a92 0x16a40ff426d8e22) (w 0x1fb442488f28553 0x1c62184c379066e 0x28e434943a99346 0x29441c384c4882b)) (q (w 0x68c0f94387891a 0x1a44226869483e7 0x17ae21685de8b53 0x1a1a3d8c4e50b51) (w 0x2ffc6044865930a 0x1a2c1718477076e 0x2e7c667838b004e 0x171c26d84e10d36)))) (q (q (q (w 0x141c312868f0ee2 0x198420a88650f62 0xe2e272869508a2 0x1a0409b808b198d) (w 0x13a434d868311ce 0x1144330841509b6 0xe2c2a484e50d2a 0xefc1dd86608717)) (q (w 0x113420a84510d22 0xe2c272869509b6 0x1ec614886888cc3 0x2ffa432cbff1301) (w 0xe7c26a4871877e 0x172c25a8c1c873f 0x4ae095849489ab 0x1c7a24acbe90e21))) (q (q (w 0x171425848af80f2 0x22bc30e45c583aa 0x6d407e81b2915f 0x41c00e843481fb) (w 0x1374038410781d2 0x1a642ae868d0f32 0xccc3ca83451272 0x169c34786f70916)) (q (w 0xdac1b889590782 0x13842ae443585e2 0x1a1c16a868d071a 0x256413884350722) (w 0xf0417885a706d6 0x25c1b543918d1e 0xe4221ac2f10cda 0x25641a287691752))))) (q (q (q (q (w 0xd16347866d05e2 0x10721c8c0970cd9 0xe442e783450e9e 0x5c1b54345886a) (w 0x26d21c8c2f106ce 0x1a1c1c8868f0136 0x151a1c8c2a30137 0x26c1c8841d8f7e)) (q (w 0xf043df89188137 0x26c1a282f10b92 0xe4622c86908137 0x26c3438345077e) (w 0x10d62838624868b 0x1a1c1a284550d25 0x113c358409b8136 0x60460586a109be))) (q (q (w 0x7d21a2c1b9036e 0x24435941f58976 0x1ac40a486188977 0x86424b8a268abb) (w 0x2b6419b8c1c8b9f 0x23c640d85528ed3 0x1cba47fc2e31299 0x10c086452f8a5e)) (q (w 0x5b45e78bd28087 0x754121410d94fe 0x12ec08286bc82db 0x1af627489088977) (w 0x33b246fc48d11bd 0x2186615886106fe 0x228e4518455128d 0x2436652892f0da1)))) (q (q (q (w 0x5b2489c37f18d1 0x114439e49159642 0x1d2248fc03d09ca 0x84c10d8219073e) (w 0x9a61e983d504d2 0xf21cfc4e50e79 0x114c22d8739037a 0x2f7c39ec3d3079e)) (q (w 0x249e226839e8e93 0x5e4242492d97be 0x1ce4225839e925f 0x3c42708a46873f) (w 0x1cd249cc0ef01d6 0xf441e7892707e2 0x250e4158aaa927b 0xe7a4a2cb2d0079))) (q (q (w 0xe7e1e983cf037a 0x2aac0d981791065 0x9a40b685491056 0x3d44c0839f0d56) (w 0xf3c493893d0e6a 0x3ac572893907a2 0x13843a280ef01e2 0x15644964269835e)) (q (w 0x9a434783cf07a2 0x247c07780eb01e2 0xf3c150842284d3 0x116c5ef439f87a6) (w 0xf441e7803d1302 0x247e07780f101d6 0x1cf413983ef0e69 0xf3c29c85750636)))))) (q (q (q (q (q (w 0x23342f8492787a2 0x1dfc01d80470c6e 0x11fc3098927036a 0x2b9426f8a471832) (w 0x20cc0bc82690e4a 0x1bdc28d8ac305be 0x1a3c07580f101de 0x249e1e783d50e3a)) (q (w 0x1bba496c39d0e71 0xe7422e8739073e 0x15643a4439f807a 0xf441e7839f0e93) (w 0x24e607880ef01d6 0x1bbc51d8c190f55 0x1ce439e84550e6a 0xf4c1e883cf037a))) (q (q (w 0x249c386874504d2 0x3c45728a4710ae 0xe7c077893901d6 0x3d415c439f89be) (w 0x20ac1f8851b15c6 0x152439a8a3b0976 0xf44124873d021a 0x3bc07880eb15ca)) (q (w 0x11bc1e983cf037a 0x291a086c3d307a2 0x2b940d7810d09be 0x43607780f101d6) (w 0xf3c08687490d1d 0x3c407780eb07a2 0x146c60c8354821b 0x1bbc05b8aad0522)))) (q (q (q (w 0x9cc1ce845d0e72 0xf3c078873507de 0xddc1e880ef01d6 0x116c01e82690e4a) (w 0x215c1cf871509be 0xf407880ef01d6 0x28ec405410d821a 0x6f439c84550dde)) (q (w 0x43438e8665123e 0x9bc1ea83cf073e 0x2022086c3d307a2 0x184c2f886370182) (w 0x30bc33c807300fe 0xa8438a837703c2 0x109405b811f0522 0x114c22c87390dde))) (q (q (w 0x9a439283d3079e 0x3c40758ae50436 0x215c08686ab01de 0x1d1407880ef01d6) (w 0x24b206ac0d509be 0x6f61e783d31362 0x786078818d1065 0x14fc39c87cb03fd)) (q (w 0x604555853509a6 0x1a3c52381e10e1a 0xfc407a81bd0ab2 0xf3c26f80d50e6a) (w 0x1aac10d83d307a2 0x3ac42b8ae5021a 0x35626c80f101de 0x3ae0ea83370f19))))) (q (q (q (q (w 0x9a439280d515f5 0x3542738afa81ab 0x3bc274872481df 0x116c31c40d581aa) (w 0x3c6010862281df 0xe745df82f505f1 0x3c43db8013001e 0xa0a078c0210026)) (q (w 0x224a086c0f113d2 0x78617981bd84ce 0xbe40f0839d177d 0x203c18f410d821a) (w 0x9a62288cb483c3 0x43415180f10595 0xca407882cc821b 0x1ef416340f1821a))) (q (q (w 0x253a086c0d5147a 0xa945ea426f80fe 0x9be137878486ab 0x1e5a1cfcbdb0e4d) (w 0xec013827305be 0x3c60d4832901e2 0x1c3c3b343cf80ca 0x2434652869c87a3)) (q (w 0x1c6c226871687a7 0xfbe19b881887ab 0x22a225dc4cb0909 0x136432144cb83a6) (w 0xf3c19481a88a37 0x2ec1948986879f 0xf3c00f87bf059a 0x99c44988b88be3)))) (q (q (q (w 0x13944b1879f05e6 0x17c61e785f100ba 0x184e1e7805d004d 0x8c0de84ef05e5) (w 0x22e20dec3cf00ba 0x6f60de83cf12c6 0x9cc18e84df0bf5 0xb7c2a4883f059a)) (q (w 0xc3458e431d803e 0xbcc57b80bb001a 0x7c3cf87bf0596 0x19c18e82470426) (w 0x184c02b85f10076 0x361e7805d037a 0x1afc26c8b7f138d 0x19c16f82910546))) (q (q (w 0x7c00685e50596 0x184c1e7805700ce 0x224c460400d837a 0xa8c15282f304ce) (w 0x17c41e7800d00ba 0xf3c00688270596 0x2bda006c5f1057e 0xd5401e41bd86ca)) (q (w 0xf3c1948a67136e 0x20d2186c00d00c6 0x3d413983ed125e 0xb7c0b285070352) (w 0xc2e00c801f0616 0x185c3ac837907dd 0x23041ce84df0e32 0x304099830b1172)))))))) (q (q (q (q (q (q (q (w 0x17c416f803b0176 0xbe400680270522 0x5c00f82f304ce 0xa941e7830d00b2) (w 0xf3c00f82cb0546 0x17245b58a5e801b 0x340338021155e 0xbe6006832a8267)) (q (w 0x342e481330edd 0x4ce273806700ca 0x4cc19383470219 0x1af4033805f00ca) (w 0x354138413389ce 0xc2e06a879484e3 0x3ca186c0d50b79 0x3541c940f381aa))) (q (q (w 0xc9e06a83b4863b 0x29d2187c0d5061d 0x3545cc432b81aa 0xd5606a8b84868f) (w 0xa221b2c0d5176d 0x354521428981aa 0xed606a88248727 0x5121e7c0d51275)) (q (w 0x35447e414581aa 0x82606a820887df 0x5c22dec0d5184d 0x354188417181aa) (w 0x149606a85248623 0x532004c0d50011 0x3541b4414d81aa 0xda6023854281ab)))) (q (q (q (w 0x150e394844b0e55 0x20c0b645c989ce 0xe7422d8b628107 0x318436a45f1807a) (w 0x1b54029884a8c27 0x97c1308a488c47 0x14c56b85048c6f 0x1aae26f86e28d1f)) (q (w 0x1b4a377c4d90dc9 0x4d4538470d88aa 0x1c560c4839d02e2 0x1b5238ec1710255) (w 0x1c741ce4725936e 0x1c340c4871501e6 0x4d44cc870c8e2b 0x1c9238ac715073a))) (q (q (w 0x171c2e084b3066e 0x1b940ea848d0c6e 0x139426c86e30db2 0x1c3427386b909be) (w 0xcdc35547158e2a 0x182436c86d70292 0x179c06080c90126 0xec0238877017a)) (q (w 0xe74011869f04be 0x1b5a38ec70d0e2a 0x97403983630126 0x16b4304436384be) (w 0x137c37180c103aa 0x202434f84e70d72 0x21dc031870d073a 0x15c42a8887d06c6))))) (q (q (q (q (w 0x6bc38e85050aee 0xc5c3868715073a 0x15bc0fc8242862f 0x1b920fcc6b90efe) (w 0x75437184d711ce 0x154428a853b03f2 0x18ac02985050aee 0x1a7c27386b9062e)) (q (w 0x7e638687250e2a 0x220459a80df0341 0x37e17883bf0ac6 0x18dc06f8c530dad) (w 0x9242a488170b8e 0x1ae437186e503aa 0x97427384df09b2 0x1b640fc86dd04be))) (q (q (w 0x97c12d861309ca 0x754669863681bf 0x97c13089068487 0x9c41898866862f) (w 0xefc2fc89e70dee 0xd8e34787248627 0xd8c282c45d0da5 0x121206fc0df0cce)) (q (w 0xfe424588230a2e 0x14ec2e08bf30966 0xcdc18d8577107e 0x1ae437186d903aa) (w 0x96c27384df09ca 0x7e436e83bf04be 0x26dc36943638daa 0xd8c00d866708ba)))) (q (q (q (w 0x2a7a00dc0df0c56 0xddc1ae85810aa2 0x1ae437186d90dca 0x139c26f84e509b2) (w 0x19b436b825f04ba 0x6bc0fc86dd077e 0x6e1b1801b0d3e 0x1ae437182430dc9)) (q (w 0x6c27384df09b2 0x97c12e8c528037 0x199c50a86d281bf 0xc720fcc45b08b2) (w 0xbc415087b51216 0x7e422986dc8487 0x16ba00dc01b0db6 0xb5436c41f987f2))) (q (q (w 0xb5e16b86d286c7 0x2a8228bc3bf07c5 0x96c5c84571877e 0x114433345af84be) (w 0x184e00d85f98dbe 0x1b7c31bc44d0db5 0x2994079468f8036 0x21c409b87571606)) (q (w 0x188c31546f7877e 0x1c361df8c8c8c47 0x1a3c22786d30c26 0x6c36f844b0dba) (w 0x1f3218bc5b5062e 0x8464682a5174a 0x1b7436983170d3e 0x6c36f844b089e)))))) (q (q (q (q (q (w 0x1b7218bc6130d1e 0x24cc31145b58896 0x1a3c01082a51256 0x1b7418b85750c26) (w 0xb5c00d86df0896 0x1b7200dc01b0dbe 0x14cc28242d7873a 0xc5e16b8667077e)) (q (w 0x138415583bf0b69 0x1a1418b84e50dbe 0x113436f43178036 0xc5e18b86db09ca) (w 0x112c333834d0db9 0x18dc00d868508a2 0xc5c36c82d30da6 0xa8c20e45758dbe))) (q (q (w 0x1b4c18b8362883b 0x1743d94363883a 0x16bc42487ec883b 0x184e26f85748b6b) (w 0x19c35c84c10ddd 0x16d419b801b0d0a 0xdc34246238b5e 0x72c0a686378036)) (q (w 0xd8c36a85750c46 0x6c34283170db2 0x11743e186d28c47 0x16d41b886230cce) (w 0xc5c36c83630daa 0xc5c30986e2862f 0x1b140c380f2862f 0x53459a899109b2)))) (q (q (q (w 0x117436e8667077e 0xd8e00d868508aa 0x1b4a2dac4e50db1 0x16ba1b1c4df06c6) (w 0x1b942da80df10fe 0x137c37183170dae 0x13641b189b70daa 0xd8e5e286cc862f)) (q (w 0x1b6418b86370d55 0xefc155431789ca 0x97c12e806e8557 0xc5e18b857484bb) (w 0x1b74333810510b5 0x116422a845d0db6 0x1b6a2bac01b0d0a 0x1b74229839d111e))) (q (q (w 0x1b4c00f8963027a 0x15d600d86850aea 0x7c454984df0bf1 0xec19c86e30bce) (w 0x1b54425831b0b5e 0x6c342825f04b6 0x16be10c8b8c83e3 0x1b6426f80370dc5)) (q (w 0x1a1436d844d0dbe 0x97431545b58036 0x29341c9425d8aea 0x2c430480730bcf) (w 0x7c42bb85151886 0x97436b82a1149e 0x16d436c85750c56 0x1bc212ec5050d3e))))) (q (q (q (q (w 0x1b4c15083170f6e 0x141612e85b508ba 0x282a2fcc9b70b69 0x1b8c1848609046a) (w 0x1b5c36c825b09ae 0x117436985f90daa 0x96e18b825d0a0a 0x1b9406f887f03e1)) (q (w 0x117436985f904b6 0x16d436c85050dae 0x2a4a06fc15305ae 0x1a142ba862b13de) (w 0x1ae450f85b50036 0x199c00d868500ce 0x16dc2a8851501be 0x97c130817908fa))) (q (q (w 0xec61f41f1862e 0x18ac0f88845176a 0x1a1403386b90aea 0x16d406f86670036) (w 0x114436f84e501bf 0xd3436d41f18cce 0x113c22686dd0da6 0x1a1427286df0896)) (q (w 0x6e0f880df0036 0x37e13382f30619 0xefc54b84db0775 0xc9c133830c83e3) (w 0x684566844309c2 0x4541df84830676 0x68627a819d0c36 0x3cc2708acd064d)))) (q (q (q (w 0xefc13382ed10f2 0x6840ce861b022a 0x70425d425b83e2 0x9c4284832f080a) (w 0xc440d0825b05e6 0x6741df84f50576 0x1a220d0c1f10c36 0x1754284840b04ca)) (q (w 0x2dc0c3875d0e0a 0xefc0d080190c7e 0x7c40ce861b022a 0x136c270830c822b) (w 0xaec138827d05e6 0x1b820d0c115077e 0x1124073840b054a 0x13d417684e503e3))) (q (q (w 0x68413382bb0ec6 0x1d0212dc4e1077e 0x2dbc20581c110ca 0x11240f880e7065a) (w 0xc443b184f509ca 0x6842ea82670576 0x136c12d84e1077e 0x9ec14c827081cf)) (q (w 0x39c00c863e8343 0x96e272868883e3 0x7c420f84db04d6 0x61c4c0425d81ce) (w 0x2da0c3c3bf01d2 0xefc4118187168a 0x46c0748b52830f 0xefc0c3828b0816))))))) (q (q (q (q (q (w 0x193c0748b4c8237 0xeec09d811b094e 0x138418682810652 0x4541df8271087a) (w 0x39c0f8841f09b6 0x99412d411584ba 0x39c0f8841f09b6 0x46e1df853281cf)) (q (w 0x2cea073c0e7022a 0x1e2405841158f3a 0x2c2451780f2830f 0x151a0f8c137192a) (w 0xb94563425b8542 0x155212ec2130e62 0x97e00d837506e6 0x1212130c3bf094d))) (q (q (w 0xc4455b41f983f2 0x2a7c358428b84e2 0x1d8436586950ebe 0xa2c176832c85af) (w 0x39c484428b8622 0x6431f8533087a 0x1d3c1df828b0576 0x661df828b0576)) (q (w 0x285c13f8a350615 0x10402985f7004e 0x22e445486950076 0x1ee411f8ca302a6) (w 0x2425085628517 0x1d4c46a86388013 0x5c55942bb8e4e 0xb9609d8763077e)))) (q (q (q (w 0x2d020b9c13b02e5 0x8fc05887710a92 0x122c263423f8c7a 0xc5e3ce87ec85db) (w 0x160a193c5a107fd 0x101602983ff8436 0x186220fc70b0ebd 0x7ac4a944439872)) (q (w 0x74c0208c8683d7 0x128626d87608907 0x11a602982c308d1 0x1dba128c2510b59) (w 0x29fa253c8b901ce 0x17da25dc74d01ce 0x106431e44cb8996 0x14262d88aa68a0b))) (q (q (w 0x9022aac4270a1d 0x1b2c34a8ca300a6 0x2cec0cb825e8aeb 0x1e2c2c384b3075e) (w 0x21040cbc5110ee2 0x1cec65185a18ade 0x220a2d6c75f0d2a 0x13da057c0af032e)) (q (w 0x6c27c41978036 0x13e600d899689ef 0x14b2286c01b0a19 0x6c2af452d8036) (w 0x98e00d82628abf 0x13c2276c01b09d9 0x6c24944f18036 0x16d600d89f88927))))) (q (q (q (w 0x2282147c01b051d 0x6c14645f98036 0x182600d8bec851b 0x1582291c01b0a45) (w 0x6c00045618036 0x167e00d859e8003 0x202015c01b0055 0x6c5a740818036)) (q (w 0x186e00d8c788c27 0x5aa311c01b1965 0x6c0fd416b8036 0x6e00d838683f7) (w 0xe1e45c87650845 0x91a292c0910a49 0x22c40a462b8a96 0x1dbc405874c8c6f))) (q (w 0x18fe15f89b7028e 0x29fa327c80b0079 0x18fc333c74d0dee 0x18fe31f86f5175a) (w 0x2ee20adc06702b5 0x2a41d146858132 0xa1e09d82868747 0x14dc29b0fe9)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27202970916779489044348934),(2,103375185313602399407587406),(4,9150643533480057020530),(5,990895282651824271),(6,14161666199),(12,1058472920454709362),(13,63140865400600210235890985673886760988),(19,1753174),(20,846853145309220565352855535686),(21,4206118886174890352646),(22,30226576958603992139784198),(24,20771459326486016481161409988254851098),(26,65289853400915678606860438),(27,126456119107681),(28,7969948290934929301654),(30,1425454),(31,131953543487662),(33,614090803558139187329536147615),(51,1581239),(52,554655172828305338993608933524),(53,3911169165216524156934),(54,111829881506892948957519927),(55,409872651033993247),(56,1116998272919207993),(64,14942272559708702466054),(65,4464503914743447609375),(66,96217939026070),(77,986406528108871734),(78,12618117929805699014681),(79,940939013525403961419945697309),(80,71032472341964206673969294),(81,76170480961397262013268129),(82,14832607381),(83,9298140911124588765262),(85,3394610782210705539094),(87,164715609117155299606559870837244756705302),(90,623991603198879142425498484791),(91,1058470170803470504),(101,74962034730069009176444955),(102,10552519497145680912406),(103,113811198836895),(104,1040432130981044275),(105,106394770402113085169139809),(106,986403781008228509),(110,175926222970921),(111,623996741871657931576532607090),(114,14905419600110310195234),(115,1058472921126355058),(117,4464621025927757307959),(119,126454440779806),(120,950373333110866071),(121,12081004712),(123,11437526291494759424041),(126,767611684168065468537604784168),(131,8670789469293285531807),(132,8486340044054076768371),(133,14698537135),(134,118211728761030),(136,100617193595030),(137,12416573609),(138,1292601819042373720),(140,127005874454574),(141,129208120107122),(142,1121499123834839191),(146,968376736504078400),(147,1342130966965354539),(149,113811266068653),(151,1277980),(153,12953305239),(158,1695915),(159,19109802617489906538005272892369387551),(160,131957100380224),(161,128655746277440),(162,98967926169768),(163,102816619053134),(164,3579078226249758760989),(166,8892371076209278574706),(168,1067464173972308110),(172,19109802617489906722472713629464903711),(173,12281847872),(179,106115422871725),(181,117270416639050752291512379),(182,1441218405574606903),(184,132503232192687),(185,1135039063265132731),(186,15705358542),(189,11585118260682304167978),(191,129207784661167),(193,131951999467550),(195,35737886253082),(196,102816485367922),(197,102816619585650),(199,9334894774494520754291),(200,131955221004312),(201,777500097263769103972054827067),(202,2312442301262406305528384630046738),(203,222653386473478),(204,10589363421503380185110),(206,1058472919313989746),(207,15772278939),(208,8671010162719537586375),(210,69291121041790809157195973726378098714),(212,1695942),(213,851283145722814619),(214,130307833176253),(221,1562782060006227994),(222,121510397894859),(223,1080966727188471920),(225,1121499123901980838),(231,123617129618052973334986786),(237,126454306562076),(238,1058472917166080071),(240,36573843362474465589395478),(243,1049459124130234482),(244,963870386419859479),(245,71032472508556705922474015),(248,1058448728514576526),(249,9150449855604658192552),(250,326708295050078089514040086137340563300439),(252,113647624244424871515144248),(253,1747451637511463003),(259,1017933926738837618),(260,72844680538322124993282214),(262,138553901154351),(273,6863017558368784269427),(277,64684246675877799494352927),(281,1058472368484507807),(283,131956428505135),(284,37783396492990288788676637),(285,126456319918127),(286,1085496716369961130),(287,76171181784531529139494938),(288,2398346976348290105366),(289,8670956121173276205170),(290,1085494518957351078),(294,11585046203638290464813),(295,3247018813574862856218),(296,34759015656393339046174742),(297,126457662865432),(298,136355146301553),(299,9298140883638609731611),(301,8670956121173276180594),(302,76170591641860604422783037),(303,307044495029306098179413598260),(304,76171477279255116050219122),(305,216060746432588),(308,123705661710366),(310,9150593986729276547159),(311,3357676757270472679446),(312,14228750536),(314,136354878382177),(315,1765467134257324038),(321,128658296782878),(322,32040223802814887383883816),(323,1139539913844678770),(324,986406526230118514),(325,614090802672497257325397401631),(326,4132561623150076985388),(327,2332729673507802052770283804803106),(329,16108044367),(330,1486246156383649867),(331,127005875372207),(333,986391685038006431),(340,37783211994004011390222378),(341,74962256311735307723989106),(342,477436541720445003),(344,1032479775902164654429017956383),(348,11437373169657520111647),(349,623991301299312499258460430386),(356,157244524519455),(363,792357796619945127609552519280),(370,9298240006268302876786),(371,132503365943350),(372,12470512453668838203410),(374,1711502556964552764),(375,120410819158130),(376,120410953375858),(378,986405979695562867),(379,119860996235379),(380,972895730905170071),(382,113808983547975),(383,4125806661722910743014263376384913609589063714),(385,1058466321506164850),(387,8486484176836486152307),(388,36574249231378683204780061),(389,119311441690777),(390,76171477279255118197964914),(391,8523382168583801094294),(392,1058472920589369458),(393,8892389116448727556210),(394,396364600662286358),(395,1292599620019126359),(398,121510733349021),(402,977399330801049742),(403,1837530227665584168),(405,76473081472792229632860314),(413,124258908258418),(417,226507516026905),(418,6288057066463505758112884468269078),(419,842273747646120104),(420,579423646275164651110762283039),(422,1058472919918108847),(425,117651435413527),(426,106115557187752),(427,824246703410585742),(429,1950127362490720312),(433,5111781294903814681997194361651314),(434,8523238036351483216022),(435,990912328974811250),(436,11437526309087280939033),(451,1080993666498412658),(453,1013409982253522998),(456,126456051654710),(457,986399382491603098),(458,1139531116678127770),(459,9298240006267967611082),(461,309519165923766794971811274812),(462,1425515),(463,128658297323616),(464,120408268603551),(465,981886983817388059),(466,126456722620463),(467,37782326473739374294351901),(468,131957100593242),(474,76472638732920062094139546),(476,194620672491619),(477,138554237534383),(478,136352394838128),(479,129208120270962),(480,15705358563),(481,15436898419),(482,15705333875),(487,123709890977992),(488,9298276029016866521177),(489,1135012671697158205),(490,131956832157786),(496,13651113095330674655303),(497,129207784661199),(498,129208053096635),(499,96218006151325),(501,1085496717980688557),(503,824257699667894444),(505,9150517408498885935224),(507,1040455772025577647),(509,96217939026073),(510,136351187067000),(511,562985691508891670),(514,4612077867333056913439),(515,1540347084392824919),(516,554661820739554943554306932761),(517,1117024664621220008),(519,1085494518957400239),(522,131957100298294),(523,102266796662953),(524,562999985562935327),(525,12987453666284765192284),(526,986406528176349298),(527,9298276037806449909872),(531,126035128862779262621941786),(535,173179188764703),(537,1058466322848276639),(538,12214255646),(540,1058448728715903022),(541,76170370343981557553160223),(544,136355549888632),(545,8855139778499468288031),(546,12765561280205473407007),(547,129757607059571),(548,1135039063399170220),(559,14905473672996545216558),(564,396364601266462751),(565,94905288935630121780789279),(566,26599578134321574636347423),(568,41875712444610676883501047702744580152),(569,129206509232294),(575,4612122915974116999197),(576,124808731189362),(577,37783174906860529969782809),(578,134155586650226),(579,134154512908402),(580,8855301948774091194429),(583,4612208495362153349176),(584,1017933376915914866),(585,4427745561524495286324),(586,8265123215508995792923),(587,11843327642267988451354),(588,1139547610090455154),(589,1032495794575179479080858001434),(590,136905640812658),(591,128657893761120),(592,131956495843440),(593,1085496714558021798),(594,4612208489316584267836),(595,1080987620258201714),(597,127008023109791),(603,1589834447854518322),(604,37783175050993310903001119),(605,1080987620258463858),(608,103670001262959567227592760),(613,72541157491515054270701590),(615,8892168366391250608186),(616,968387731620356250),(617,126035128903319903525101618),(618,130573139157396080288268344),(630,213857293451270),(631,14698537102),(632,216056316706822),(633,14315123789751604543522),(634,1062978720179241074),(635,224852409729030),(636,1842129483596054559),(637,15089887040847405711394),(638,3449143),(639,3514655),(640,3547451),(641,37782916774058281973399612),(642,72541378911016574880587835),(643,12215115830),(644,126034796857414182844719159),(645,309512818472773875027528622106),(646,222657816199244),(649,132506923163803),(650,3547423),(651,1058472920723611762),(652,14462751815227515977774),(653,132501755363358),(654,3187043),(655,113811198918822),(657,1751930493898842135),(658,12550791327),(660,9150593986731289845789),(661,3383599),(662,213311967363148),(663,9298276029017134923869),(664,4612122900030191558685),(665,15772434639),(667,846816881224440323224990384150),(669,3547447),(670,3383611),(671,3416379),(672,544759813427198308464242081834),(673,131957100642400),(674,309521584070553912365539541018),(675,986406529451376754),(680,3547457),(681,12765583798204147130397),(682,86745039725303814443991066),(683,3187015),(684,1044962122311065775),(685,113260301795358),(686,594267439663483219696270639186),(687,224307083640908),(688,14351832620417824284678),(689,1099007517198532722),(690,113261912268854),(691,3187019),(692,131956630732914),(693,3187027),(694,113810125045910),(695,1288077325875011610),(696,71032915266509249380204658),(697,34760196396652087829258262),(698,5030631850959625708466891609333786),(700,1017928977057505394),(701,414381199000330266),(702,3039579),(703,3514715),(705,35738154688534),(706,3911160149773885472843),(710,123159128227894),(711,29058670652),(713,11585118278274758623261),(714,102266997989527),(717,213862125977699),(718,1765472633627656232),(719,940872213068901052624753360980),(720,164715609117155299606560010449384571658266),(721,262474119626695491017844785186),(722,37783175050993310567456799),(723,1017933926604423282),(724,131956831862838),(725,131956429209654),(726,2765619107595204950145381918234197714673066010),(727,11584848044704326213661),(728,3416435),(729,13893189807),(730,14942272545964605792262),(732,37783396492987538466070557),(733,119861331779699),(734,120410416414877),(735,132503433502889),(738,4464634540573453680695),(739,3383667),(740,128657894416480),(742,74962256293718162583183475),(743,4243043903368260198426),(745,9150449851754554531870),(746,124259109585010),(748,117580653989884650916036686),(749,126457662898204),(750,8043618171438351753274),(751,563009333223759931),(752,8043753311868605218931),(755,8523382164185217736858),(757,1067421837338091579),(760,95668115750942),(764,15089702383366206349318),(765,1117015867252736089),(768,436943330768375441550184389349291197915186),(772,1837537374155579485),(774,571996610391591634844800704626),(777,15052993577442018517068),(781,213311967469652),(785,15054128499942016950360),(789,27917819964),(795,842273747042017394),(799,1080982120619196528),(802,37783211921946417352228890),(807,1035941726299537454),(813,777500097263769101223275757627),(816,123707273224246),(817,136355146301543),(818,9003029041347177382002),(819,1080977172817371250),(820,824246153520562329),(821,15705358510),(822,8338914727845095194738),(823,128657491607642),(824,103366643802266),(825,128656686366774),(826,9298140900131283918875),(827,113261911916591),(828,4464548965583463874585),(829,837770147146154099),(830,37783138157505163483897887),(831,120409074057391),(834,981886975428763675),(836,76171182131349938308202610),(843,1121520564580032626),(849,9150593984536695742522),(857,842273197621723251),(862,16107815105),(866,9298276030114432434290),(870,76171477238698530483658866),(880,71032952232058840738758770),(888,986405980031377523),(891,8855495628299160641650),(894,8043744286519219970071),(895,55617339620467223978008607),(896,1666451723256750181),(897,8523413677836462268531),(901,9298239943588489093232),(902,1058472919918043250),(903,9298167937122211668057),(918,846779546565165170),(927,1121511768487010418),(928,1017928976990388338),(934,16108011726),(935,120410953048178),(942,1121520564311597170),(945,1058472919582457970),(946,131956630470770),(948,9150639026031869763671),(949,1117024664017289336),(950,138554170458236),(951,16108011694),(952,3383583),(953,37782289463144991978414102),(954,6973707030560253460595),(955,309521584070576447957808717883),(956,103916332564659),(957,972895731106177177),(958,9150621011629736509529),(960,391848905736118303),(961,9150666047626010296409),(962,1288079525166702614),(963,29058670648),(964,19260776504),(965,3449209),(966,544997683224911928),(967,8264979067335235330075),(968,1058472919582482546),(969,131956832206944),(972,4464634536726975152184),(973,8486484160886587252763),(975,14698537119),(976,571996609764109550677930729494),(977,238052656554043),(978,129205167079583),(979,131951999328286),(980,25300574264),(981,544999332492353592),(982,6863017558368448749683),(983,101167352037399),(984,76171182131349938307481675),(985,986406526565662834),(987,127008023109834),(988,16108011567),(989,131957099675745),(991,1695899),(992,4612122917624928018491),(994,15839617231),(995,129206509478030),(996,29058392090),(998,1058448728514674830),(999,136354475212913),(1000,131956025860186),(1001,8855419025868775497821),(1002,129758144356527),(1003,10551947485560669921311),(1004,8855301932278463569979),(1005,623994324019964650324212531314),(1006,1589839392301080632),(1007,131953878376506),(1008,131956429242426),(1009,139103254822970),(1010,986406527706718322),(1011,157236270161951),(1012,131954281029696),(1013,16108011627),(1014,1585333595798208599),(1015,968374535870169230),(1016,11437526296992653131814),(1017,1441220604597854264),(1018,103366643867762),(1019,1040449725315539103),(1020,1445719259778662482),(1021,9298276019114752237646),(1022,102266998014131),(1023,2629947),(1024,1445688469694595114),(1025,4611978784842518511658),(1026,37783396492990289057349692),(1027,16108044518),(1028,932341340871843994),(1030,1134994526869356590),(1032,3514721),(1033,8523413693231168676015),(1034,842273747041992818),(1035,3383643),(1036,3579082731499056414794),(1037,12802558334100885135386),(1038,2580767),(1039,4612231017211802386520),(1040,37783211917454912755327005),(1041,1058473471284396146),(1044,8264857495984155508782),(1045,3383607),(1046,4464634531777360658488),(1047,8670811987840037240947),(1048,292764214899187734),(1051,2066283055127776673814),(1052,3449175),(1053,1292580927314640918),(1054,3247018808625449877526),(1055,3383639),(1056,3209985700644520189978),(1057,1080977173152276544),(1059,9150593984536427307062),(1062,3416445),(1063,9150593972441799458873),(1064,113810192195741),(1065,113812004143263),(1066,932341891634380959),(1067,1135006073687965820),(1068,131955221053470),(1069,129204361674911),(1070,113262583488576),(1071,131955221332032),(1072,9298212968722586116187),(1073,120960977592474),(1076,12617998514),(1077,436899747295928380),(1078,8670811988390866919538),(1079,96217939001494),(1081,869297544567799922),(1082,9150404801458388541468),(1083,932341340804694166),(1084,8338910223695510675570),(1085,129208119681138),(1086,3416411),(1089,2066283061724846440470),(1090,127008023109774),(1091,13893157039),(1092,11585253399457786454071),(1093,131957100101662),(1094,1044962120432017583),(1095,1040432130981970062),(1096,1040443126635159694),(1097,963884133134033071),(1098,126457662914590),(1099,15436333086),(1100,128656686170142),(1101,1134992872366907451),(1102,1058451475145834560),(1103,8855446079355061403737),(1105,9298212968722585886781),(1106,113262583087151),(1107,113262583988288),(1108,35737886253078),(1109,194069641224223),(1110,8634040080387332194393),(1111,9150566931048664883227),(1112,113812004274351),(1113,76169411027718040785748122),(1114,968391028141899890),(1115,76170591763467142023053466),(1116,16108044462),(1117,391843957598208031),(1118,120406858768467),(1119,128657893621807),(1121,1135030266030686301),(1122,129206173802669),(1123,27649384504),(1124,544971292731129894),(1125,3039553),(1126,986375740105891990),(1127,14020088509750865256508),(1128,4612208486566060326968),(1129,4612208486566060294173),(1131,102816753819802),(1132,12618090910408166268950),(1133,571983612963129057768741756954),(1134,1540340479873966102),(1135,13873000950870357991480),(1136,9298275992726473170974),(1137,9150639008432972570679),(1138,13651153631026661179442),(1139,175930249584699),(1140,563013731270271036),(1141,3394610782212584628246),(1142,1116976274834137143),(1143,2398342472749400956954),(1144,2332717292293651395036583345496090),(1145,12618090910408166268998),(1146,15772434587),(1147,131956428505167),(1148,15772434575),(1149,175929981149239),(1151,103367400765086945107173401),(1152,96216797241383),(1153,118208171581593),(1154,7084369466306188484638),(1156,16107962574),(1157,118211393175753),(1159,96218677321870),(1160,11585073225236054728730),(1161,104576695600647841765367834),(1162,36573585126071831024336951),(1163,9298086821201158496334),(1164,1058466323049865370),(1165,1040455769877454919),(1166,1396207697464320022),(1168,1080987069697179706),(1169,972895730905194646),(1170,123707943673920),(1172,128658297061440),(1176,1040432130981970075),(1177,113813010899103),(1178,37783396492985339442855992),(1179,131954281717937),(1183,1035928531555958934),(1184,34760011924705551143452694),(1185,15237528551280588808230),(1186,16107815086),(1187,9298086840439994327101),(1188,11807051246232075632705),(1189,131953609793590),(1194,129207382007967),(1195,126457663143994),(1200,571996609764109550677863374870),(1201,15772278943),(1202,252231819058208790),(1203,36574286079816538886963225),(1204,62567150454755190760529942),(1206,123159127523375),(1207,134702725243050),(1208,396364601266266134),(1209,1040449725517127830),(1210,12765709902292852490266),(1212,3579082731499056414746),(1213,1085495068377850032),(1214,175926222970905),(1216,8560329705972183711912),(1217,562982392370028573),(1220,4612208489316584456252),(1221,396364601467592726),(1222,3247018808627060531226),(1223,15705161902),(1224,1085494518957400233),(1225,128656686448704),(1226,66196141802114400809312278),(1229,1855551773738893404),(1230,123617277192009961460531234),(1231,128657491869786),(1232,1040455771018895529),(1234,1121523315976364201),(1236,74962256293718160435437736),(1238,13825916982),(1239,8523229028602338467990),(1240,15839617250),(1241,4612167953620597465117),(1243,15503909071),(1245,27649384508),(1246,16107815019),(1247,127000640020519),(1248,414381198799003674),(1249,126458871267424),(1252,563003285641371677),(1253,228706807717947),(1254,138554572242991),(1255,126457663193152),(1256,15436726319),(1257,120410079993883),(1258,118207567044691),(1259,7018337710537631101633530939990094),(1260,1441220608355999797),(1262,1085494518957662409),(1266,138553901826172),(1267,1085496717980950733),(1268,15772278926),(1270,9298140884736309698590),(1272,126458468614234),(1273,132501754994718),(1274,129207382007995),(1275,14905428604010761609222),(1277,129207784669403),(1278,127008761258150),(1279,157236001693727),(1280,128653061644312),(1283,539796867865449282692048142365),(1284,1013410532143874201),(1285,129205234262173),(1287,1121523314097250473),(1288,544971292730974230),(1290,15772278959),(1293,136354878570616),(1296,1085496717980852429),(1297,16108044335),(1298,1058448728716075162),(1301,4464634536726975143992),(1303,102816485294234),(1306,129206509478086),(1307,1058472920455176397),(1311,14020088505352482938909),(1312,129207314800782),(1317,127008291610831),(1318,127007486197961),(1319,1058472920723677391),(1320,14020088512500852293692),(1321,131957167800495),(1323,1117015867454570701),(1324,113812742340767),(1326,119861331804371),(1328,124807925784691),(1329,1085494515534741673),(1331,113812742463647),(1332,138553498501199),(1334,8597218666330316988586),(1337,3948040130970779901981),(1339,1966310),(1340,96218677100583),(1341,139098825031710),(1342,131956429013022),(1343,16108044494),(1347,96218408771726),(1348,1035946125889749142),(1349,131956429406304),(1353,1040432681274695830),(1354,118211393011887),(1355,1040455772025569454),(1356,65289853522526062886723734),(1357,1135039063399309484),(1358,1040455773166624934),(1359,11806479223652350386231),(1360,8523413693780991590574),(1361,1058470171944542378),(1363,111829918476942290041921591),(1364,129204025663563),(1365,11437499272096421175334),(1368,12618469225971206258775),(1370,11437526317883373985814),(1372,1139535512979595432),(1373,16712073422),(1374,916151799441142539984130727986),(1375,131955221282874),(1376,1080987069697228864),(1378,12617969311018801094687),(1380,7600896314770914394139),(1381,8855274911783164182555),(1383,123158188138560),(1384,131956429291584),(1388,128657894522976),(1389,96768768688283),(1390,113262180704314),(1391,129205234262175),(1392,846779546095444138),(1395,132504036835392),(1396,113262583357504),(1397,123159128309824),(1401,102816753819818),(1404,123159128260666),(1406,138552290541665),(1408,136355548954703),(1410,1139539913509036205),(1411,123157785206842),(1412,842269349196808334),(1413,1135026963334570077),(1414,1013397337601654926),(1416,9150566928848098377817),(1417,129207784521915),(1418,8265123232005697019962),(1419,106115355115578),(1421,138553499172988),(1423,131957100331066),(1429,1058470170803527855),(1430,16107814959),(1431,131956026753114),(1432,106115086680118),(1433,106115086909494),(1435,1117024657037074511),(1436,129207382007965),(1437,1585335794821455960),(1438,129758144454826),(1439,11843354666614263267366),(1441,128655745876015),(1443,8855419025868774957083),(1444,86742604520875811462660118),(1445,131951998918686),(1448,13825720350),(1451,175930249584669),(1453,11812593830),(1454,128658297012282),(1455,128656686399546),(1456,1058472916629209118),(1458,128658296766492),(1459,128658297274458),(1466,37783396492986988307603485),(1467,9298240006267967209642),(1469,136355549855864),(1470,132504037064768),(1472,131954348261472),(1475,8486484127351483146333),(1476,36574286124867380446683161),(1483,124806650757288),(1488,111613048217770),(1492,129207314825403),(1494,1425487),(1496,1135036313881682090),(1497,206716307021912),(1498,1040432681274720431),(1501,1040437628540108969),(1502,131956831666206),(1503,1040418382992457758),(1505,11437499272096421175318),(1506,8375664084311025746090),(1512,391848905400434713),(1514,15705358383),(1516,7600923335263932358715),(1518,1008905284121591904),(1521,777516413555760094553181634604),(1522,15705161775),(1523,1425521),(1525,8043618185727237677083),(1528,1080966171660509242),(1529,113643491624268673533354039),(1530,9150512902143969075257),(1531,292764765795901465),(1532,9298212975316300472413),(1534,194071923007543),(1536,8043645193034236928064),(1537,7600770169994775822358),(1538,138554572243023),(1539,138554572914812),(1541,9150449853955188408377),(1542,9150512885652569923662),(1543,131956831895610),(1545,9150422813660022513722),(1547,9298275991627162722397),(1549,9298086840441269624910),(1550,136355147006072),(1551,9298239962829606887517),(1552,9150666047630171045977),(1553,34759975017706603835285526),(1557,138554170261628),(1560,1058470169864003759),(1561,4612095881731566403615),(1563,35738154688538),(1564,35738087579677),(1566,1558296054712647757),(1573,614076294640189571752417296415),(1578,9298167939323516395550),(1579,1085493966919884864),(1580,9150620994039630798912),(1581,270248416054075421),(1582,13825998912),(1584,391858252256043039),(1585,8855274888140710928435),(1586,7084369463005371957271),(1587,1414190210337841178),(1588,12765664863547799822362),(1589,8043708259925788049435),(1590,9150512907648506642489),(1593,131956831944768),(1594,7708093146764150929878369727389722),(1595,614082944101267465319081320479),(1597,8855419042361449373723),(1600,8855301942727851442342),(1601,284752808613717738307371589654),(1602,284752808613717738307371589657),(1603,37783174906860530037088278),(1606,129207784562863),(1610,1058448728514699406),(1611,8043613682685285965914),(1613,2040014),(1615,1135030263950303325),(1616,12618009843414642122777),(1617,9150666030035837517881),(1619,284753715308100463677694885914),(1620,138553901154417),(1621,138554573111420),(1623,1589819052812550214),(1626,123705662242846),(1627,11807033228537447759978),(1628,103366643761295),(1632,8486434619096563007647),(1634,13892837526),(1635,842273197286178931),(1637,126456723267648),(1638,129206509420719),(1639,1058472920455176367),(1640,131954280759343),(1642,69521278119894782357020731),(1648,128653330358300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185a347c00f09dd 0x17c41ce86af1872 0x181c0918c5a8c2f 0x185c36486290d3a) (w 0xcac13d85bd07a6 0xafc0a380670ec6 0xbbc163813d0f3e 0xb2c010803d06de)) (q (w 0x30e411d41238546 0xf41d285f103b6 0x1d4c2f5842883b7 0x51c11d845b17aa) (w 0x315c01e813d057e 0x8409181db0732 0xafc0a380670596 0xa8c1b683710f3e))) (q (q (w 0xcae0ad86ca8247 0x22e434487db127d 0x3c41cc84ef0042 0xa8c1b6836f0246) (w 0x76a078c2650f3e 0x51c0338021149a 0xa8c07884ef057e 0xaf41c340f18f3e)) (q (w 0x151c07882711126 0xdb41b782ef0246 0x9ec0d440f18546 0x3c634780f08247) (w 0xa8c2d9839d0d5d 0xa8c2d9839c83b7 0xe1e26f8758857b 0x5ac0fe831908f9)))) (q (q (q (w 0xee407a872902ae 0x15842cc867b09ca 0x195c013805109f2 0x160c01d8c370e6e) (w 0x171c29587710436 0x19c36488e70a92 0x25cc175810c82d7 0x160c01d816b04fe)) (q (w 0x86c165801f0c76 0x19c15e875b0d92 0x3c42d9803d07ae 0x292c37881db0546) (w 0x1efc17a410d81e2 0x434010866a82d7 0x30dc321410d89de 0x292c0b541db8da2))) (q (q (w 0xa8c08685330786 0x110c358410d81e2 0xf45a584510d96 0x19c086801f0042) (w 0x242c06a416b89de 0x3408440d58546 0xa8c17a80f101aa 0xbd206ac08d01e2)) (q (w 0x5ac04680f10546 0x5ac08580d50f6e 0x4343b740d58546 0xa8c07886f10f6e) (w 0x35615185b301aa 0xbd41ca83b5058d 0x1efc06a80f10546 0x14c41d856e81ab))))) (q (q (q (q (w 0x4261c288d081e3 0x43644580530829 0x1a0a091c123079d 0x9cc630803918ee) (w 0xdbc0d480ef05be 0x13841d883b309d2 0x354151802700ca 0xe241c7810b007a)) (q (w 0x13bc00f88630246 0xa8c43183cf1216 0xf0c2998bd48073 0x151c085803d0f6e) (w 0x115c34941238546 0xb1c1398c6102d7 0x354013810b007a 0xa8c1b782df0246))) (q (q (w 0xb2e26f8640857b 0xaf418cc4570c75 0x13bc00f810b007a 0x211c65787ec857b) (w 0x7ac13984df0d32 0xaf42f88027058e 0xdbc16f836d06e2 0x7c01c812305ea)) (q (w 0xa8c06a810b09de 0xe540f585aa872b 0xb7c15e85f1004e 0xe409182f506de) (w 0x35408584ef003e 0x7ac34643958546 0xb7c15e85f1072a 0x48c013836f05ea)))) (q (q (q (w 0xa8c277801f0072 0xe63df810b01aa 0x215a06ac2f106d5 0x10f43e2410b83de) (w 0x1d6c22a81468247 0xefc10641eb8d6e 0xa8e35b81eb0d9a 0x28941b1814b0355)) (q (w 0xa8c01e81370416 0x4de0f586b70316 0x8c4459807303b5 0x2a4033818b01da) (w 0x68c08541ab8426 0xec2c1410b826e 0x6ac08581c5026f 0x19c368818b0426))) (q (q (w 0x30aa085c7f503ee 0x190c0a382bf0f4a 0x6d2085c18b0216 0x68e0ea84b308ea) (w 0x239a0d5c6750161 0x91a0edc21b1002 0x122456581eb892e 0x1ac2151c6b10d96)) (q (w 0xa1215ecc7b03d6 0xbfc39d840d08b6 0x143c29f85b1040a 0x1cec0e881d50162) (w 0x85463d81810cb2 0x103415e821b042e 0x22f41d742158d62 0x153c41f8811063e)))))) (q (q (q (q (q (w 0x285435d42178a92 0x112c227803d0d92 0x1d0217fc6cb08a2 0x2e5c05b4363877e) (w 0xec601d81b8872b 0x2a6a1d9c1391679 0x24c00e8151099a 0x5464aa83b3054e)) (q (w 0xece3fd844f083d 0x11e21dacc630d29 0x270435d43cf87b6 0x2e1a1edc21b00fe) (w 0x107e05389e508b2 0x2cbc1bb8c05014d 0x11d64d78a928887 0x11f63f889010409))) (q (q (w 0x61a24bc1d50d35 0x1ffc0b644ef9946 0x148c0fd44f99222 0x16ce1bb865f0e8e) (w 0x1ad46098b890bc5 0x14b429180b28b7b 0x61a2f5c4ff05a2 0xa5c01e4497892e)) (q (w 0x1afc03f869c8c2f 0x69c0cd84868c77 0x676194819c8337 0x60a0d3c3bf1301) (w 0x168c23c465f89ce 0x9f413840f781ee 0xa7e14f83928b47 0x15f61af857d11c9)))) (q (q (q (w 0x16ee19785bb0661 0x58c0b281170289 0xcbc1928330822f 0x58e27387ba828b) (w 0x2f6011800d0179 0xeb416682731905 0xeb629d81b4864b 0x12cc24684d90eb5)) (q (w 0x1e343aa854d0f16 0x32da335c1630d92 0x58c33584a9035e 0x19ae0c081b88953) (w 0x1afc39089c90e21 0x5a401e46898c1e 0x59e0b3803c8d1f 0xf2094c1290079))) (q (q (w 0x325401e469f9612 0x9bc16280f08d57 0x1c7c37c82e300fe 0xb16507803c81e3) (w 0x1c7a35cc50d0b2d 0x312c31446cd91b2 0x86c49a46d38d82 0x1b5e1618c848dab)) (q (w 0x2eca36cc7dd1675 0x1fc28880af0f16 0x3d40ee46db8f0a 0x7c60f8803c83bb) (w 0x23ca36ec4ff0165 0xb8c246828f07c2 0x161c2e3883f06ee 0x68c18f43e19676))))) (q (q (q (q (w 0x68e3c584fd1072 0x23aa18fc6f70079 0x229a36fc2e306ee 0x262a21dc03d0876) (w 0x15ac29646e385be 0x19c2b240298052 0x1b96595803c8acb 0x1a82377c78f0e21)) (q (w 0x1bc602986a312e2 0x22a237bc54911f5 0x1c563608705909e 0x14dc41c81a30d99) (w 0xcdc12a45379072 0x1c0c4d446cd9842 0x7ee0fd80aa8e07 0x14c171807f0e86))) (q (q (w 0x9c423826d066e 0x1c96075871a8e3b 0x19aa39ac21b0949 0x86c325466b80a6) (w 0xcdc24683e11312 0x174c3c6863c8e73 0x308a39ec6290c82 0x198c3a8474580a6)) (q (w 0x1d2622986928cc7 0x1ad213bc4f104ed 0x239a078c05301e2 0xcdc1f044f19196) (w 0x1dfe67086188eaf 0x1f5a3c7c1171525 0x1e561bb8317862e 0xb22d0c1d50b41)))) (q (q (q (w 0xc8456281b7000e 0x152426083831056 0x86c54f89150482 0x1dc437b479783aa) (w 0x1d84225875a8def 0x1bb432687968f3b 0x19cc5af805312e2 0x156c3b48993183a)) (q (w 0x1ed602989ac8ab7 0xcea3cbc3370f2d 0x58401e47bb85be 0x1ef65d9874282c3) (w 0x11d608284750f1d 0x1b123c7c21909f1 0xa041df80190b2a 0x4140a683f713fa))) (q (q (w 0x86c4884281877e 0xfde36786990ece 0x3342cac03b11b5 0xec33d40cd8746) (w 0x1b1629789c08747 0x11aa3e1c05b0cf5 0x143c29f877301a2 0x46453480d18f0a)) (q (w 0x117401e8b0709b2 0x117401e81050746 0x2b645fc89c08747 0xebc19e85ea8f0b) (w 0x23ec2a784cf1022 0x1ad434086490d52 0x220a267c6a70d3a 0x1a6c0c081d50b66))))))) (q (q (q (q (q (q (w 0x16ce03f89c106ee 0x1a342f5c21b09f1 0x16ce03f85b30e62 0x1b443e2c3771381) (w 0x1b142d987cb8d82 0xe8c267807f09b2 0x86c2ca80d08747 0x13941d140d180fe)) (q (w 0x133e2ee85b88747 0xfde03f842f07ed 0xa045af80d11855 0x10be01e811909b2) (w 0x1a6a2cac6f1004d 0x1d022d9c68d0f8a 0x1c3c07a8019033a 0x1cc41df80af106e))) (q (q (w 0x6401340af8e8e 0x2ba2dcc03b00a6 0x75403f85b90ee6 0x115415f8784815f) (w 0x177405787ca8bbb 0x1fc26c86c50b66 0x11741d1842f160e 0x24d21d1c4e5057e)) (q (w 0x1c7c2f68b1103be 0x325c09b8a92885f 0x6c04c80cc826f 0x152c19f8771109a) (w 0x77c3f9882d0a92 0x86c09b85ed085e 0x13642518721091a 0x1c7c3528713020a)))) (q (q (q (w 0x17e4304801a8133 0x13e4180884d0d0a 0x20b4468854b009e 0x123454f8c870436) (w 0x1a2c0ea84d90e42 0x1a9438986510132 0x6741b140cd8e3e 0x9c0db801901ea)) (q (w 0x16e42a487971056 0x86c345816d03aa 0x136438887210502 0x267c38f80cd01ce) (w 0x194438986a50d7e 0xafc22e803d0746 0x4de4db8026819b 0x1be43438a9f0df5))) (q (q (w 0x30320cec6bb0d42 0x163c2db433f8f86 0x20e455882c68747 0x1f9c03785110522) (w 0x128e19b806f85c6 0x1a1a2c7c3370e89 0x10ec10d80d109f2 0x1a8463586f90df6)) (q (w 0xa3a21dc0a90d76 0x192435386a306ee 0xf5c4db84e5004e 0x33426c843b0d6e) (w 0x1b3c20c87668bbb 0x106427287308ca3 0x26dc01384a315ce 0x1b2420c875a8947))))) (q (q (q (q (w 0x177425186508d0b 0x10ee06684d90876 0x1a4c39483371319 0x106437d44a38eb2) (w 0x136406686a10d76 0x21e43c883948bbb 0x26444db83bf054a 0x13943534395877e)) (q (w 0x9fc443839c8ca3 0x10ec2ee83950d5e 0x1a9c3518b3a8d8b 0x1e1c2c884e50de3) (w 0x1adc0a681cb0e1f 0x1a7435786c5073a 0x10ec26c85dd072a 0x1e164db85dc8d8b))) (q (q (w 0x97c13180e30b39 0x12d41d7837306ea 0x1d9c1e887310966 0x16442e584e50e8e) (w 0x4640e580d10f0e 0x11841eb8153029a 0xf422b868481a3 0xe54362878501a2)) (q (w 0x34621d84d90bba 0x1a7435b8c0b0e1d 0x1a6a071c0d109b2 0x1a6a057c767015e) (w 0x1d1c1e887310b42 0x30cc4ba884e84bf 0x21f4222852f04be 0xb1c14887e70a1e)))) (q (q (q (w 0x97c3b3437380fe 0x14bc2aa87d684bf 0x16221bac07f0d32 0x1a341bb8b3b084e) (w 0x1dca222c07f108e 0xdd422281d500a6 0x9cc251825f0436 0x1b0212fc07f06e6)) (q (w 0x1a0c36886cf0f2a 0x97e272825f06e7 0x39c1b98419015d 0x1e1401380e304be) (w 0x3442ee84d90876 0x2641e2840e815f 0x3463c584ae8133 0x88c019800b13d1))) (q (q (w 0x2984299400b8eea 0x183c21781a90016 0x1c4440283710472 0x9c13689350396) (w 0x1a9410d871f136e 0x1c8404c866f09ca 0xce13f88868017 0x15ac02582e90009)) (q (w 0xe0429680b30aae 0x1c4413687ed05b6 0x9c272871f0e26 0x16442a487710066) (w 0x72c3c3824b0aee 0x1c8410d83d7029a 0x16374800b0d4a 0x2c00283950cdd)))))) (q (q (q (q (q (w 0x1afc06686e909b2 0x20c0134005815e 0x1364390821b136e 0x1afc38f80050d16) (w 0x33405786e90d4a 0x2afa005c909000b 0x113c250404b800a 0x136c37d40998832)) (q (w 0x1402580990832 0x12e0028b2f0016 0x88a04cc9b70d45 0xf2057c297126e) (w 0x114458f80cd869a 0x38e02580050d62 0xf1212fc07f030d 0xa5e082870308e6))) (q (q (w 0x26dc0138c2100dd 0xba619b813680df 0x72c057434d8f1a 0x114401e810504be) (w 0x38c025800500de 0x2be17d81a080df 0x1bc38880050fa1 0x68620c84a080df)) (q (w 0x68422882970079 0x14025806f01c6 0x2ed40e584b08343 0x11e4262817908c6) (w 0x15342e3884d0f16 0x123447385490a96 0x136c1db87210436 0x1c6c228803d0e06)))) (q (q (q (w 0x38c03781a10e3e 0x31ec277406f800a 0x1e32071c06f000a 0x68604c86b51816) (w 0x1d1409f859b0e39 0x604397802705c6 0xb74427425f8d32 0x68403f8187052f)) (q (w 0x38e037804b01c6 0x1a2c17dc0eb026d 0x38c38f871b0e22 0x38e037804b000a) (w 0xdce35a84db07ed 0x1f4191800704ed 0xb8c2b780530572 0x20ac41f89b7004e))) (q (q (w 0xf5c12485490ee2 0x1a046058649057e 0x180a13bc04b00de 0x7541bac38b1872) (w 0x604420437386e6 0xdcc4db802706ea 0x1bc025827700fe 0x1bf45e140e381c6)) (q (w 0x9242a489b71056 0x1c7c34581d50d16 0x12c03780e30d4a 0x143c25685088097) (w 0x9c3a287d71082 0x1a0c0c089b700df 0x18ec35f885d02b6 0x12c36786cb0d3a))))) (q (q (q (q (w 0xec23a404b800a 0x2c00284ba81c7 0x136c3b3400b8096 0x84071883c82b7) (w 0x221c0138c2104e6 0x1d541ce8c7b0066 0xaac5f340e38236 0x221c139883c84ef)) (q (w 0x1e340e58a930076 0x112c01387290d9a 0x1fc12a88b90066 0x140718277163e) (w 0x2c7a071c00b0096 0x1402580e301ce 0x106426d879c84ef 0x1407180e704ee))) (q (q (w 0x143e880e38096 0x1c4407383a884ef 0x12c00280e304ee 0x6860d086b081c7) (w 0x39c071800b000a 0x6461042778096 0x1d042dc800d0db6 0x1d7c39586951946)) (q (w 0x39c071800b000a 0xdce13b804b077e 0x1f3a1bac4fb0c25 0xe2e025837301ce) (w 0xdcc07180e7052d 0x211c3c642978096 0x208c3c581f8872b 0x210407a851102f2)))) (q (q (q (w 0xe542dc88370fae 0xa5c013807f077e 0x9dc1b9838b136e 0x38c005804b01ce) (w 0x7e40028b1e83f3 0x9c61085ac84ef 0x12c002872b136e 0x9dc03f80e30016)) (q (w 0xdce0ea8414852f 0xe541c5c0eb093d 0x9544db802706e6 0x38c0058005052e) (w 0x86c250429783f2 0x8444280270aea 0x2c002828b007a 0xa5c13b807f01c6))) (q (q (w 0x1fc1b98186852f 0x7e413b829704aa 0x1c420fcc0e3000a 0x1c7c38d80e705f6) (w 0x38c0fc868b0752 0x2e02580050016 0x1b2c02580e7159d 0x1b2c0a1800b000a)) (q (w 0x19ea002c0050016 0xffc3b3400b820a 0xec1ff8b1a8097 0x65a005c4d90016) (w 0xee40ab85970006 0xb7c23d847703fa 0x29441b880e386d6 0x1ec29585c7109a)))))))) (q (q (q (q (q (q (q (w 0x160c2a4854b00e6 0x1bec10d88e7186e 0x193437c84d90ff6 0xf5c005803d08ba) (w 0x2e57c8005081a 0x160c039807b01c5 0x14ac3b8840d0162 0xdc412385490b8e)) (q (w 0x91c2a5884d098e 0x13c0cb40e38436 0x17ac643845f00f6 0x1be43438c6d0df6) (w 0x50e1eb82d50c9a 0x50a0fcc1970a4d 0x2be40058461081a 0x213400d414389b2))) (q (q (w 0x24d4468854b0602 0x12340c08a9f1306 0x1cc4346884f0436 0x1bea00dc7230e5e) (w 0x117432687fb01c6 0x2be426c801b0286 0x2c002835907ae 0x6e27b86088017)) (q (w 0x1ec06d804f0792 0x200c64385c511a2 0x36e10d848d0bd6 0x2ce2071c00b1241) (w 0x2a456581438732 0x1f620fec00b000a 0x1dc42a482470286 0x41433d803b015a)))) (q (q (q (w 0x38c0fe845d007a 0x7f6169800b000a 0x1a5405481430545 0x2c0fe82d3000a) (w 0xcdc19f802683fb 0x3b464042778df2 0x1e340e582230f5a 0x1be437a810504ee)) (q (w 0x16bc0a1860a81db 0x31b446381810a7a 0x114401e80ed0d0e 0x2c00281fd0dea) (w 0x2c27540e381c6 0x2e0058a8b01c6 0x1a02071c2811759 0xc4c26c80e30b2a))) (q (q (w 0x1a9c5f8800b000a 0x144371830c81db 0xefc03985610b4e 0x2c26c80e28287) (w 0x12c19b897081c7 0xc4c01380e30f6a 0x3b4005800509b2 0x2c1558bac8097)) (q (w 0xb7c23640e38096 0xcdc34a8ca306c6 0x141df866d004e 0x12c0718b3705a6) (w 0x20c346404b8016 0x86c22e803d0502 0x13641898731004e 0x1cbc076800b000a))))) (q (q (q (q (w 0x12e02588f70096 0x21ac30583711671 0x1bec19b821b1392 0xa0401e40e38df2) (w 0xc4c071802681db 0x38e350800509b2 0x70441188f503cd 0x7061df8019040e)) (q (w 0x12c37580e31211 0x1144358400b8016 0x38e02981a28097 0x2e00280390015) (w 0x3d42db853b0689 0xcbc1fa84790076 0xd3c4ee827d076e 0x14c4303831d0802))) (q (q (w 0x60426c86d1091a 0x181a0f3c69d0d06 0x136436885311672 0x604367800503ce) (w 0x93a0f3c69d0d06 0xcdc029899500e6 0x1a0c36981e7004e 0x1405488a50232)) (q (w 0x2c35d86c10d9e 0x26320f3c005054e 0xe04161852d0286 0x1a0c45587ed05a2) (w 0x9c19b88a50232 0x79c26c83130da2 0x1a74361864b000a 0x2c35d86c10d9e)))) (q (q (q (w 0xe400586c11086 0x50e272800b800a 0x8fa0f3cb010df1 0x4bc03a80a9089e) (w 0x1fec47486fa83fb 0xe3c1c683d303fa 0x24c20fec00506e2 0x7f41b68945002a)) (q (w 0x140058143157e 0x81e0a18abe83fb 0x7f600282a703f9 0x13e4111c94b0d0d) (w 0xe3409783d300ea 0x252a11fc005071e 0x4bc1e9807509f2 0x1312127c0051672))) (q (q (w 0x86c42685c508c6 0x6743fd86fb0a96 0x136c12786f50d0e 0x79c0058207047e) (w 0xc320fec1fd0286 0xefc1c48397037a 0x50c26d89fb037b 0xefc002800b0382)) (q (w 0xbbc1b1414383fa 0x113c56585748383 0x6f459c80a907a6 0x19b401384e509b6) (w 0x140fe8143077e 0x77419142078016 0x1524415883f0572 0x81c3438c6d033a)))))) (q (q (q (q (q (w 0x70426d830d05be 0x50c33680270f6a 0x1400581fd077e 0x2a0a1c0050072) (w 0xe40a186bb124a 0x1e8c2e5400b800a 0x17d402d80268287 0x72c0ef83371526)) (q (w 0x11540a184b1095e 0x12341e2855907f2 0x2ed40bc84d28287 0x1b5425781cb0b86) (w 0x12340a186f304ee 0x13641fc8c2b0436 0x30741e28559020a 0x2f9401e8a7f16be))) (q (q (w 0x1cdc32b801a8287 0x136406d8c2a8037 0x50c339818103aa 0x29fc60e8ad916be) (w 0xcf431140db8016 0x264a0a1c2d10abe 0xdd206dc0db0016 0x175c26482b50862)) (q (w 0x1401c80da83bb 0x7f601c800481b7 0x81e0fe800b1839 0x66c079816916b5) (w 0xf40a681050226 0x14178800b17ca 0x101c32d411381b6 0x1fb41fc8371111a)))) (q (q (q (w 0x14f441f881109aa 0x15242a785510916 0x30ac10d87f3105a 0xf40a684d90396) (w 0x2c002833717ca 0x44c0138af901b6 0x29fc0058ad9040e 0x13c05941138016)) (q (w 0x195c0a180b10bf2 0x15243b884550e6e 0x5a654f854f1022 0x306c51f841311dd) (w 0x66e054860b1592 0x1d3c0098a79036d 0x2342a382890076 0x21340b486f30336))) (q (q (w 0x2a7c2a4854b1056 0x26c0ea84d91856 0x13642ad8c2a82d3 0x2a456e8169004e) (w 0x81c06d800b000a 0x2b64005898f0226 0x7f40058a7f0016 0x36e002803915d6)) (q (w 0x36c00584e514fd 0x952002c0050072 0x61a06dcca303aa 0x1a42089c07f03aa) (w 0x44c1ea41698e92 0x20ac29e847c8337 0xdc0cd85a883fb 0x143f18b7b0f26))))) (q (q (q (q (w 0xe43a6419b89b2 0x1364002819b040f 0x8fe19e859e8337 0x154401b83910339) (w 0x294446885d703aa 0x279410d8a1b091a 0x5fc20f424f92ae 0x27444e1803d049e)) (q (w 0x9560cd80050786 0x1d9c10d85a50e3d 0x274c26442778d6a 0x152c29e884d0406) (w 0x10b408f88e70a92 0x80e15084230856 0x1ad43b3821b04ee 0x167a13bc0050786))) (q (q (w 0xcf4124854b109a 0xddc01b8c0b0f32 0x9f624686a908c2 0x9f4140c0390d49) (w 0x9dc20680050d6e 0x125a13ec19b04aa 0x9dc0028675006e 0x250a144c19b04aa)) (q (w 0x2a7c2e2854907be 0x123438b868b03aa 0xa2401b84b90436 0x66c12a8277000a) (w 0x9de12a803904fa 0x86c24680310c89 0x72c10d86fe8063 0x1c4437785eb0d1a)))) (q (q (q (w 0x9dc353872f0e62 0x319c146427d8336 0x152c29e884d098a 0xdec13e87f30a92) (w 0x1c44377803106fa 0x1cbc2468461081a 0x1a9c0cd87310436 0x1413b872708b6)) (q (w 0x1a9c398821b0406 0x141e1825504ee 0x12e41ea40318336 0x303c6558207000a) (w 0x1e4c018819b000a 0x1db4018c0050062 0x198a0cdc0050336 0x6a101c0050062))) (q (q (w 0x152c03d804f09a6 0x2a7c2f58c8711a2 0xdc0b4818103aa 0x66c10d8203091a) (w 0xe7c002803116ba 0x29dc27280050062 0x31cc5be801b800a 0x9a018c0050036)) (q (w 0x242c341827318c2 0xb7c1c98c59058e 0x1d448c82a10c0e 0x273c34e80730c76) (w 0x1d600d80051252 0xa1203dc7c90b6d 0x1e2c10284b103ae 0x2c428785110a7e))))))) (q (q (q (q (q (q (w 0x87c03d847907b2 0x1a0c0c08545043a 0x1a743618377006e 0x1b1c22d8453091a) (w 0xdc429e899a80f7 0x1a0c0c08541040a 0x108c08f842d006e 0x1ec35f82a10856)) (q (w 0x123434e83c300ea 0x24a44e786cf0062 0x31cc57380050036 0x1fc200dc01b000a) (w 0x1394393403181f2 0x1ee3e3827080eb 0x3e655a81950369 0x148c015803109e5))) (q (q (w 0xae03e80f9009e 0xc61e683cb0989 0x65600284d9181d 0x66e27280370d4d) (w 0x92c4ec82250055 0x30f2015c54f0a72 0x148c196852d05be 0x1b74199833d0076)) (q (w 0x139435383771676 0x66c34086490d52 0x20442bf86b5181e 0x1a9401584ff0592) (w 0x66c34086490d52 0xe435a8c0f0d5a 0x13f407c402b92ae 0x2ac2888225005e)))) (q (q (q (w 0xbe05682411106 0x161c1af89d51675 0xddc287877110fa 0xddc017803b0162) (w 0x194435a86490d52 0x302c01586810e1e 0x1ad460786ad0336 0x1400d81950d6e)) (q (w 0xae00289570502 0xbe3b384d916f5 0x136c26c80370f25 0x7541c88c6c815b) (w 0xbc08985a881f3 0x13641ea802b000a 0x2b6002802f015a 0x44e27280370e61))) (q (q (w 0x44c34d86f70355 0xbc3a9844d0ec2 0x85a017c005015a 0x136410340ad80e6) (w 0x2792089c02f000a 0x1401781130072 0xac42a5819c805f 0x286c00d821b006e)) (q (w 0xac4f8807f1382 0xbc25f8005083e 0x44c27289c28227 0x116c66a4113800a) (w 0xc2c4918270832b 0x6ae50a803c8337 0x1ea0ebc0a9032a 0xba03dc8b504f2))))) (q (q (q (q (w 0x44c002802b03ae 0x2a7c158854a8227 0x2d9c1cf803702d2 0x6c00281130cc6) (w 0x1394015802f0436 0x44c20c83d48227 0x44e017802b000a 0x270a0ebc0391435)) (q (w 0xdc41764203806e 0x1cc0bc80d5090e 0x3561788241036a 0x26c06a803b1511) (w 0x1524415821b05e2 0x26e3f9854b109a 0x1ed419b80ad0481 0x3e43f9809b004e))) (q (q (w 0x75c10d89c30406 0x6c015802f0226 0x13940898039000a 0xae0028113040e) (w 0xddc4b4402f96fa 0x51403d85e48137 0x332c04d803b0082 0x1ec18b802680f7)) (q (w 0xddc4e780370d06 0xbc57386bf0d3a 0x6c01580050d9e 0x24a4015800518e6) (w 0x2902017c0050056 0xac00d89cf113a 0xac494802f000a 0x2aa4264401b800a)))) (q (q (q (w 0x137c00d402b86c2 0x157a03dc909005f 0x23414f409b8bf2 0xcbc17585a2811b) (w 0x13a438840ad865a 0xacc28689f681ab 0xc841d782e1000e 0x2cc2003c98b0f7a)) (q (w 0x26c10240f980ce 0x1fb40aa80fb0566 0x14fc27e85870cd6 0x143c288877105c2) (w 0x60402989ff1316 0x193434386f9066e 0x44e033845d0dda 0x161c335810f000d))) (q (q (w 0x1dc43c584fd1072 0x14c4ff89650a22 0x44c1eb80078302 0x113c1de410f8072) (w 0x159408783370df2 0x11a2087c0270072 0x43c35086810d46 0x9c01c80670756)) (q (w 0x44e2748a8a821f 0xe4087814589ce 0x5fe0bf803c821f 0x139c53f8b2d0ad2) (w 0x1934376809a836b 0x119c06885108137 0xe0c1c0809b0162 0xecc37a86fb103e)))))) (q (q (q (q (q (w 0xeac3b581b509ba 0x19c01c8223009e 0x50c1dc84b68137 0xb5404d40d18b32) (w 0xdc459c8a7e8137 0x1bec11c881f025e 0x1dac0da84dd0dea 0x13120a1c0390756)) (q (w 0x14fc426821f049a 0x2cc4b2850f039e 0x196439d876101a2 0x1dac04d8143089e) (w 0xecc4de83ab07ae 0x19c111818109ba 0x23204dc039036a 0x4bc09980ad04ca))) (q (q (w 0x2a437d808d8a62 0x19c111818109ba 0x2343b040d18666 0x26c19980d1089e) (w 0x6d408784dd0302 0x19c01c82230152 0x2b2046c039157e 0x139c046409b8616)) (q (w 0x2cca046c039028a 0x1a64423868b07c2 0x2b61d580670c8e 0x34638d858f0ebd) (w 0x1c136833704bd 0x2b4068844b08a2 0xafc1d58067004e 0x1c84246871e800f)))) (q (q (q (w 0x26dc00340ad88f2 0x1e3ef808d07ae 0xc344ba826b0f61 0x25e42c382df102e) (w 0x137434d83771676 0x1054423868b17d6 0x3461d5808d00ce 0x30842b788f90331)) (q (w 0x22e43b2845118f6 0x9c02983ab007a 0x1b3408a87d6821f 0x4561d583a90f3a) (w 0x4520a1ca570621 0x34408784dd0e1a 0x26dc003808d004e 0x43e646803c81a3))) (q (q (w 0x2c7c35883bf08a2 0x1e273800701a2 0x31ac3508b490165 0x16ca068c0a908ba) (w 0x88c3458beb09b2 0x4561d580670d0e 0x270437a881f0df5 0xeac3b584dd0886)) (q (w 0x2340038b2f00fe 0x3c619b80f0828b 0x15f416f81330659 0x110c4e086f90df6) (w 0xccc078802709ba 0x2a403f8181028a 0x2340038b2f022a 0x3c62738007157e))))) (q (q (q (q (w 0x29c0bc87bb0155 0xefc2dc84d901a2 0x2f9434386e918d6 0x2a6054845d165a) (w 0xf453f85690775 0x3c426e84e70152 0x1e0468067000e 0x139c01e84511702)) (q (w 0x17340c0806e8153 0xf1458f844100fe 0xc0435c406f8752 0x23ac1e383b9055e) (w 0xb8c3a2813f04de 0x60415f805301aa 0x2ac66780268157 0x1034054815307ae))) (q (q (w 0x23400380f900de 0x1be2738007162e 0x1bc054870d0b91 0x44a037c4e9000e) (w 0x138c273806f000e 0x1be1bf83a6800f 0xefc0e089e704e1 0x2a60b18728811b)) (q (w 0x294a055c007100d 0x1c3b780ab000e 0xbe40cd400789ce 0x2ae13882790616) (w 0x1ae02a806b00d9 0x34635286f10d6d 0x5640480151981 0x18e206ac00714f9)))) (q (q (q (w 0x207c2268337026e 0x190431e864318aa 0x138c27384dd0cbe 0x3c601c80070c66) (w 0x19c07cc2330edd 0x2dd4428812e8227 0x1c6c3b086b10ebe 0x4ce13f8a58822b)) (q (w 0x4de2c48221084d 0x3332089c4e70225 0xd8c1dd885b14c2 0xfc12c40bd817a) (w 0x12443fe818d0ef2 0x114408a8133077e 0x19c08980bd007a 0x139c27180f10072))) (q (q (w 0x33c45c403f89ba 0x10d407884e7007e 0xfe484800700ce 0xbd205ec81101a5) (w 0x8e2067c093054e 0x1b405640d3866e 0x139c01f40ad8302 0x3c64db877c807f)) (q (w 0x1c6c11080790a15 0x1ac41da86190ec2 0xe426e8b0b05ba 0xfc06a80c300ce) (w 0x1cac2198be68227 0x9c4148884822b 0xe9c171879308a2 0x1c4426e87311186))))))))) (q (q (q (q (q (q (q (q (w 0x1cac3088181022a 0x35406181130d4e 0xf2089c2bf007e 0x7d401341159266) (w 0x112c0118039110a 0x2a403388b90fd6 0x35406180c70226 0x35608985c9007e)) (q (w 0x2422089c1d90dad 0x258c48440d581aa 0x4ce06a80070306 0xeba09fc70d0079) (w 0x1dfc3ce8079026e 0x137458583a90f06 0x2c7c01c80c70186 0x1c2258a7f0306))) (q (q (w 0x4cc05480d5007e 0xfe09985c909c6 0x30e2fe88ff0e41 0x17f43b381130df5) (w 0x35607885fa818f 0x123455583cf0961 0x139c01f40f18302 0x1d6404e85f4807f)) (q (w 0x3fe07f803c8227 0xf2099c1390079 0x57c01e412d825a 0x4e60b7803c826f) (w 0xf20a2c1650079 0x41401e4135826a 0x7600e803c820b 0xf20aec15d0079)))) (q (q (q (w 0x8c01e40218042 0x406080803c8047 0xf20afc8b10079 0x216c01e41639126) (w 0x5be487803c82cb 0xf20ccc1531301 0x299c01e419b952a 0x706359803c836b)) (q (w 0x2a820e7c153152d 0x2b8401e41d782a6 0x7d656d803c83b3 0xf2102c7cd0079) (w 0x223c01e421790ee 0x9065e2803c8443 0xf212ac9a90079 0x21bc01e42598fca))) (q (q (w 0x9be289803c84bf 0xf213bc5bf0079 0x29b401e427d8776 0xa26618803c850b) (w 0xf214bc8550079 0x6fc01e429f9012 0xa8e582803c837f 0xf2155ca630079)) (q (w 0xfbc01e42af8cfe 0xae65da803c8563 0xf2104c2090079 0x5c401e42c78a3e) (w 0xb26436803c82e3 0x1832168c7d50079 0x204c01e42d382a6 0xbae292803c85c3))))) (q (q (q (q (w 0xf2176c3e70079 0xfcc01e42ef87fa 0x5360a6803c85f3 0xf2021c0430079) (w 0x1fdc01e42fb87f6 0x4ae095803c8617 0xf2186c6710079 0x2d401e4311999a)) (q (w 0x8ce119803c816b 0xf2042c0850079 0x54c2f84313950e 0xc760a98570862f) (w 0x129a12ec25d0079 0x199c01e432382a6 0x5460a8803c867f 0xf208bc1170079))) (q (q (w 0x54c0d343459776 0x69e219803c82a7 0xf21a7c8910079 0x5401e436188ea) (w 0xce019803c802b 0xf21b5c3a10079 0x2384553403d83fa 0x33c008876283fb)) (q (w 0x1b41df4373854e 0x1c21a406d876e 0xda2003c03f00ce 0xda604e803f937e) (w 0x2ef2003c4e9000d 0x3921bac0070036 0x13641ba40818102 0x47c21682a881cb)))) (q (q (q (w 0xaa6150842b0846 0x2134264842d05a1 0x174c3f981950a96 0xe462a86290436) (w 0x1c00d86270c86 0x6c0d780e5112a 0x1c56840e5800e 0xb460608850832b)) (q (w 0xdd601d8073042d 0x8ca01ecbc3007a 0xdf6072837b835e 0xe3626c83898f72) (w 0x6aa055c8b50155 0x273c00386c708b6 0xdd427c438f800e 0x75430f889b04a2))) (q (q (w 0x245401c88c286eb 0x1c5a1cac89b0723 0x123407882a9119e 0x31d2078c3c30302) (w 0xd9c30a807306e2 0x90e150824304b6 0x2cec3be80590155 0x9c09182430e2e)) (q (w 0xe436c87168487 0x116c0788243066e 0x171c426878b1022 0x15342a7882b0a7a) (w 0x2a7c10d85490a96 0x3941be820d0476 0xe3c0ea8389071a 0x3c44e8837c81e3)))))) (q (q (q (q (q (w 0xc1441f802881e3 0x5b448a882d0a92 0x116c119402983aa 0x3940d780f10e4e) (w 0x1d4422d837c81cb 0x113465a40e581ca 0x1c00d863901ca 0x13940d780f881e3)) (q (w 0x135c072c0f101ca 0xf341e3847881e3 0x1cc150839281f3 0x11ac488827907aa) (w 0xec1a8853d065e 0x321c01385f30a92 0x22ec10d84830fe6 0x3c407282bb0ea6))) (q (q (w 0x1d340038c730302 0x47c551420d977a 0x1d8410d8803057a 0xf0c078820d089a) (w 0x1c63987e10302 0x7aa106cbbd0e9a 0x31cc10d844d0f36 0xe410a8ca9000e)) (q (w 0x31cc3a68bbd041a 0x8363f080f1000e 0x85a10ac4650bbd 0x152401d853d1112) (w 0x8ee10d87f3190e 0x1ee40d782330419 0x31ca106c0e509c2 0x19f41ea4233800e)))) (q (q (q (w 0x1e4c0c18cab040e 0x83407887e10466 0x114420c871a81e3 0x39427080f08307) (w 0x17dc0e986d881e3 0xdec0784207913e 0x14f412640f18f72 0x1b7c35f420d851a)) (q (w 0x207423542338d82 0x10b428142438fae 0x93621584250522 0x8ce31480530465) (w 0x15dc0e980470759 0x23c2061c0c30bfa 0xb441e9861f04ae 0x1cc439082e30186))) (q (q (w 0x95e0c080070da2 0x179463283390ae5 0x26ea12dc60705a2 0x93408f81ff0a7a) (w 0x1bc1bb825b0436 0x95c35b424d85c6 0x39426f80f084af 0x74c0238c8681cb)) (q (w 0x1c0d0869c81e3 0x9e63cf86288343 0x190431983370e79 0x1edc01381a7051b) (w 0x319419242a98542 0xa3c60082d100e2 0x1b3c36086bf066e 0x8c15f81af0c96))))) (q (q (q (q (w 0xaf6392871e8577 0xc1616880630109 0xaf4388432f835e 0x187445785ce857b) (w 0x3ac30e435185d2 0xb8c1a8855d0292 0x1e3a075c027057a 0x3ac3978611092a)) (q (w 0xa3415d832f01d7 0x68415483d7004e 0x1c0d780e50016 0x52648480e5136e) (w 0x2a2c606844f0f05 0xa3603c84f88343 0x26dc003800b10b1 0x31417642a981ca))) (q (q (w 0x79c5ba8c06818b 0x2afc062812f165e 0x26dc154815109b6 0x2a7a0a8c14901ca) (w 0x136c32181fd1196 0x190401380390c62 0x2c313862910b2 0x5440a4800701ca)) (q (w 0xaa626d814883fb 0xe415484cf0d6d 0x52455f80c50c0a 0x1c34e86b503fa) (w 0x2e406485e88553 0x944039803b008e 0x7545ec860b09f2 0x8ec26d837484a3)))) (q (q (q (w 0x18620adc23b02b6 0x94422787d9051a 0x3140ad81e7165e 0x21d4037876682b7) (w 0x79c17182d109b6 0x56c47681d50e3e 0xaa40c082ff019e 0x9c0a4800703fa)) (q (w 0x146a0a4c1af02a2 0x190448282e90daa 0x2c3148627035e 0x8320a8c00701ca) (w 0x23442a48301056e 0x2a7c10d86d5091e 0x103426c864311c2 0x56e0c0864108c2))) (q (q (w 0x149c07e80e117c5 0x18a207ec1970a42 0x1904482862702b6 0x1c072800b035e) (w 0xe4350415b8292 0x65e1bb82d50d4a 0x7f635389030b7a 0x7f401381971455)) (q (w 0x6bc60586b50d4e 0x4243024197800e 0x1adc246819707a6 0x1ad434e8c0b09b2) (w 0x52400381af0d4e 0xddc06786be8213 0x1b44013848d1456 0x1c20cbc4d9016a))))))) (q (q (q (q (q (q (w 0x1b3c0d7819705f6 0x1b440698026832f 0x65c30384d9016a 0x1c07286cf0d82) (w 0x65e0ad81090292 0x20341b581330141 0xec04240a18112 0x2860ea80a1190e)) (q (w 0x153a0fec30b15f9 0x2a7c11d80bd817a 0xbec0ea80a103fa 0xadc01688e48143) (w 0x123c46880450b8e 0x86c2f58c870a92 0x1c8c3988a9f091a 0xbec05085ef0ca6))) (q (q (w 0x30a022c1d50302 0x1b5417d80c7034e 0x2860ea8181066e 0x2a7c061c6010da9) (w 0x9c0508731018f 0x7540c084d9008a 0xc01280fc808b 0x14f45558bc301b2)) (q (w 0x5b427c85491056 0x75402284d907a6 0x1c07283d7081a 0x56c08481810292) (w 0x2bc1314003832e 0x1be428c8115036a 0x1d0c39782db05aa 0x3941eb840d0006)))) (q (q (q (w 0x13940ad814908c2 0x11602580038292 0x2c5a584ab1659 0x286001800701ca) (w 0x1b45f980f51235 0x171c3c587f10636 0x15242a6882b107e 0x7540c082e30492)) (q (w 0x2bc067871a815f 0x1cac05080271842 0x2c0018b4b08a2 0x654022800701ca) (w 0x3f6228875e8143 0xa050c0030142 0x2cb2084c00719a2 0x30c16b4149936e))) (q (q (w 0x52401384db0ec2 0xc0d781d508a2 0x1140c0800701ca 0xc07e81090142) (w 0x28615082f4808b 0x161c29d85c701ed 0x2cec10e821f0b22 0x1b4435f848d1312)) (q (w 0xf5c20684d9149e 0x30e0c086c30c96 0x3de15080890bcd 0x1ce411c86bf0c0e) (w 0x30c01384d90da2 0x1b0422e88a505d2 0x1b3c34e80450006 0x1c072800b0c52))))) (q (q (q (q (w 0x30c27280448187 0x1e641bb82808187 0x26426c86b7091a 0x1ad460586a70d42) (w 0x136402240fd800e 0x18cc0a8862c8213 0x52600380e50016 0x14f40ff81550fe1)) (q (w 0x1bec2a4821b1056 0x11740d78007033a 0x2bc07b872082a3 0x9c39883d1072a) (w 0x5444db8027018e 0x5240c080e503aa 0x1be2057c00308ba 0x1aa063c45d136e))) (q (q (w 0x321c1ad804d0b6e 0x13ec21b85de809b 0x1ae2cb85990a1a 0x1ac1dc84f10159) (w 0xcd402681d1039a 0xe438f852f051e 0x1be43b380c7004e 0x2bc32e87430e5e)) (q (w 0x10340d780fd0212 0x30c02280e507ae 0x114272800308ba 0x1161b888d08007) (w 0x1ae02a80fb0371 0x4040798177020d 0xefc26c82a30086 0x26dc0d087a08087)))) (q (q (q (w 0x164038803b077e 0x2c5b083630652 0xc00c81af000e 0x10c4db81e701ca) (w 0x2c5b084db09b2 0xc0d780e5000e 0xefc16980188087 0xc8413981ce815b)) (q (w 0x102c0a940af8076 0xbcc0c6826701d2 0x2cb41f183630922 0x1364061c0ad077e) (w 0x6bc07280030086 0x31e1df827c8087 0x39400181af0186 0x63413040c38086))) (q (q (w 0x234200819901d2 0x662046c0c7077e 0xfe424280e9882e 0xefc51584b50916) (w 0x30401a40f7866e 0x17540bc85930c0e 0x9c413d81ce806b 0x1c4057803501fb)) (q (w 0x20fc3c580f70396 0x16442c3858b0a02 0xcdc51083771676 0x1b0445286d10d7e) (w 0x50c01383bf0d3a 0x2c5b080c7015a 0x3da01ac08d000e 0x3441bb858b0f16)))))) (q (q (q (q (q (w 0x9c35386b70d4a 0x2be04680c7015a 0x9c5f983f901d1 0xefc2ea81af015a) (w 0x31c3d4800301ca 0x75407280030086 0x3a651080fc81a3 0x19942458a2b014e)) (q (w 0x2b401383bf01a2 0x10c063845d011a 0x7540728003035e 0x7fc0aa81b281a3) (w 0x15240bc882b0a7a 0x3a410d8a9f0baa 0x2bc06886eb0e62 0xefc22e803503aa))) (q (q (w 0x39400180c3018e 0x20201ac043035e 0x1ac0ff82010242 0x7344dd882b0a7a) (w 0x258c37c406b83a2 0x10c063803508ba 0xc003800b16c2 0x6f44aa403581ca)) (q (w 0x2b401a80e7011a 0x2c5b08043018e 0xc0d780e5000e 0x3d41fc88228007) (w 0xd8c3fe8a988017 0x318201ac3bf0baa 0x135c001404385c6 0x137c01c89088103)))) (q (q (q (w 0xe4596408d8006 0x157c4ce8246815f 0x374147833505b2 0xd742c0855106ee) (w 0x1adc352837705c6 0x1aa434e86b10d4e 0x3941eb80070c92 0x8cc36840c38102)) (q (w 0x1c8433a8ca6818f 0x1c06381db0c86 0x9c06181810102 0x1b0412686be81a3) (w 0x47c068825703b6 0x604040800716ee 0xafc0d780270186 0x56439040d1811a))) (q (q (w 0x1e0431840dd8c86 0x1b2074c21b004e 0x86c01380e90746 0x9c20680c701ba) (w 0x5da036c3b70302 0x1b4011829702de 0x20400380d10842 0x9c14880c301ca)) (q (w 0x1612068c08d057e 0xa3c19a82bf05b2 0x192415f83d7081a 0x1a9c1bb86b10d52) (w 0x9c35280810d6e 0xafc06180e5136e 0x30e07289b7004e 0x108c061811500d9))))) (q (q (q (q (w 0x39400389b701a2 0xafc0408449011a 0xf6c03f81ea80db 0x301c42f88590886) (w 0x24840038b2f1516 0x20c40c840c38102 0x97c07a803b00b2 0x3464d8844702ca)) (q (w 0x1bc0c882fb025d 0x34401382e301e2 0x301c42f8b2f0302 0x23400389210186) (w 0x1b603680810892 0x30e39084050c61 0x28d406182730085 0x1c51b8027018e))) (q (q (w 0x1b453e87e101ca 0x1c82021c081011a 0xa6408a40c381d2 0x10e484806d0086) (w 0x1b2c3b085050e35 0x204003804b08a2 0x604035804c80db 0x12ac013404d8436)) (q (w 0x1b2c3b0871b009a 0x1f7c22886590e76 0x1034003823700da 0x13604080e507ae) (w 0x137c0468043165a 0x26dc07240438006 0xb8c037825a80d7 0xddc0358027018e)))) (q (q (q (w 0x1b0436886bf0302 0x2040d780070d3a 0x14740fd406d8072 0xb8c1dc807f00a6) (w 0x1d1c39080dd0c86 0x90c061407f8302 0x1e9c046c0270302 0x1b401383d700fe)) (q (w 0x1ac15f87e1081a 0x1fe07280810072 0x1fc398808d0c65 0x1f8403680390102) (w 0xec410b407f80d6 0x7ac2a480731056 0x51410d80f511ce 0x9c03f802304ae))) (q (q (w 0x1b43f0818100d6 0x10c040812d0072 0x1ae0038cd08087 0x137c02180390099) (w 0xc26f89090006 0x4fa021c00309c2 0x136072804300d6 0x4fc02681831399)) (q (w 0xc26b80390fc2 0x394021840d177e 0x134003807a809b 0x394021840d177e) (w 0xd40608618809b 0xbcc52e817900de 0xd8c24882df001a 0x11443b0871b040e)))))))) (q (q (q (q (q (q (w 0x2b411b804b0fd2 0x135c0038039027e 0x6bc0728003077e 0x9f2006c04d0086) (w 0xc1df803589ae 0x34596804301ca 0xc26f800309c2 0x36270801a8007)) (q (w 0x222a021c003100d 0x502026c0070036 0x3aa035c003000e 0x222c58f8039060a) (w 0xf142e68007000a 0x6bc021800314fe 0x29fa002c06b09b6 0x1e440d406d936e))) (q (q (w 0x1c3bf84890aa6 0x12037c003163e 0x1014013400589ae 0x10c445807b80da) (w 0x50458f80050f3a 0x85203fc0070006 0xb443bf8081870a 0x74c22587290bea)) (q (w 0x1ba046ca7f0476 0xe416883a905c6 0x74c046872b0bee 0x1fc11d806d004e) (w 0x5040028a7f0f3a 0xc0218b1f000e 0x1fc11d80db09c2 0x29fc3ce8b1f0282)))) (q (q (q (w 0x1400181af000e 0x1be0018a22800b 0xc58f4005800a 0xec48e831280ff) (w 0x7541a68728811b 0x1ac53f84410896 0x2452056c0430006 0x9c18284890fa6)) (q (w 0x6bc53f80390616 0x1d7c39586cb0006 0x288c003801b0c7a 0x135c0218003015a) (w 0x2b4001879c815b 0x654021807b0187 0x1dfa03dc00300fe 0x1ec5df8081060a))) (q (q (w 0x140d7844b00da 0x30c021819500fe 0x29fa002c00314fe 0xddc2aa406d8072) (w 0x1b41d48c7b0fae 0x86c02189b7004e 0x29fc0ca807f0186 0x1b600180050eaa)) (q (w 0x307c03c84271395 0x81a03cc21b0c32 0xe41d4807905a2 0x1d54036863d0616) (w 0x1fc0618a7f000a 0x10c0ca8003015a 0xc51180030a86 0xa7a036c4db000b))))) (q (q (q (q (w 0x8c0648b0d011a 0x44c01f84b480f3 0xfe01388ad0bea 0xfc04f80390751) (w 0x1e2c062877f00f2 0x14f441f8817109a 0x15242a5854d1056 0x11040118a9f110a)) (q (w 0x36c4458a7f0f3a 0x6bc003801b0086 0x1b4035800500fe 0x1bc00284e10006) (w 0x8c1898216800b 0xc2417e8818807f 0xe43528b1505c6 0xb444428605004e))) (q (q (w 0xf2021c0230d4e 0x8c0ea81811056 0x8640dd8c68807b 0x1874294871f115e) (w 0x12035c2d10072 0x75411d406d89b2 0x1db400d86630506 0x2f54003892900da)) (q (w 0x137c001817516ba 0x137c002406f800a 0xe0c1ee802880f3 0x9c48a8bf3066e) (w 0x1bc1e083590cda 0x1e2c00284e5073e 0x152c42680310a9a 0x86c33181af153e)))) (q (q (q (w 0x1db4003892916ba 0x9a03dc00300da 0x1ec5fc87ed0336 0x14272839f0e96) (w 0x2f5454f854f1022 0x1b43b681af02ea 0x198c5ae80071252 0x9cc0da407b8006)) (q (w 0xcdc1c1802900ff 0xd643368027122a 0x13941cf806f0782 0x152c4268031000a) (w 0x2f5400d8283153e 0x86c33181af02ea 0x1db4003892916ba 0x2d92037c00300da))) (q (q (w 0x2cec04f80d50182 0x1ec229806f16ce 0x14f440b884d1022 0x2a7c2a4854b0a9e) (w 0xa0c00a84e5073e 0x140d7801b0cc6 0x1c494806d0eda 0xc0ba8b5d17aa)) (q (w 0x2674193401580f2 0x9c1bb825a80df 0x9e405a82390d7e 0x18a4360845705d2) (w 0x1b244c986d10d9e 0x1b400181af0d3a 0x1e6003801b002a 0x178c260807f0139)))))) (q (q (q (q (w 0x10c2468799004e 0x189c22b80990616 0x1adc35a8c0b0d4e 0x1b40d786af16be) (w 0xc003801b002a 0x11c192404380f2 0xb442c387ed0bfa 0x8c0ea803d004e)) (q (w 0x1d9c321830b06ea 0xfc201ec7311856 0x7fc07a80cb11be 0x14f43c58aab1222) (w 0x1fcc2a4854d1056 0xf14003801b002a 0x1ee10d81810006 0x174c0ea830b1839))) (q (q (w 0x6c00a81af00f6 0xb203dc003000e 0x2944472848f056e 0x3e406c80cb091a) (w 0x2134555891103fe 0x154415853d0b8e 0x1fcc64385490a96 0x604003801b0006)) (q (w 0x1ac60e402d8436 0xb42e981d511da 0x6bc01e807b004e 0x6c00a800300da) (w 0x10c0c08079000e 0x238c17486d4805b 0x2f9445f875b0eb2 0x1e4021802d08ae)))) (w 0x540368003000e 0x5b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,27202970916779489044348934),(1,15772106807),(2,16107651127),(3,1581242),(4,9150643533480057020530),(5,1058472913676345383),(6,123707944550431),(10,15436562487),(12,1058472920454709362),(13,136352328269855),(14,10671480878),(16,13892706350),(17,113810124955694),(19,1753174),(20,1349350269887736211901059527120678102392864823),(21,7708172374925484602595248007774234),(22,1117015865373384759),(23,132504037572639),(24,208915598712892),(25,127008023109678),(26,136904970092590),(27,126456119107681),(28,1794255),(31,932336393002336302),(34,8154023894309080105016),(37,131953878057007),(38,1117024664688214174),(51,1581239),(52,554655172828305338993608933524),(54,16980066359),(55,2535578530763325079245737358065698),(56,1116998272919207993),(58,132506587021408),(65,4464503914743447609375),(66,87421711728686),(76,74961924220789191112073274),(77,8523382168583398432918),(79,940939013525403961419945697309),(80,8670956120623520366707),(81,76170480961397262013268129),(82,14832607381),(83,9298140911124588765262),(84,128657894416490),(85,7933032308978427805810),(87,16107921455),(90,623991603198879133623030046766),(91,1058470170803470504),(94,97025595300099709065166945),(102,1058472919918108718),(103,1058466323317907571),(105,37783396492990288721567773),(106,9150593980686123450457),(111,623996741871657931576532607090),(113,1042382087327481035551121268767),(115,1058472921126355058),(118,41875712501564687461514319126456057902),(119,126454440779806),(121,12081004712),(127,100616656707630),(128,127004935774254),(130,127005875298350),(133,1135009922716500082),(134,8855491097759551512599),(135,129207784562734),(136,100617193595030),(139,833264898251276334),(140,127005874454574),(141,129208120107122),(142,1121499123834839191),(145,132506923425997),(146,968376736504078400),(147,1342130966965354539),(148,102815948431406),(149,113811266052142),(151,1277980),(153,15771983918),(154,12550758446),(155,96768433111086),(156,132504104607790),(158,1695915),(160,131957100380224),(162,93469629595694),(163,102816619053134),(166,8892371076209278074926),(174,94019452526638),(175,113812004274222),(176,96768432914478),(177,963884133134032942),(178,129203757637678),(179,106115422855214),(180,128658296979510),(181,128655074705455),(182,1441218405574606903),(183,93469830922286),(184,132503232192558),(185,1135039063265132731),(186,15705358542),(189,11585118260682304167978),(191,129207784661038),(195,35737886253082),(196,102816485367922),(197,102816619585650),(199,9334894774494520754291),(201,777500097263769103972054827067),(207,15772278939),(209,1042382087327481035551121268758),(210,69291121041790809157195973726378098714),(212,1695942),(213,15772278830),(214,130307833176253),(218,113812742332462),(223,1080966727187955758),(224,842273196212117550),(225,1121499123901980838),(231,1040455772025569327),(235,8523413693780991590447),(236,846779546095403054),(238,4817131121846527992575238000453777203944292386),(240,36573843362474465589395478),(243,136355549659256),(244,963870386419859479),(248,1058448727105191982),(249,9150449855604658192552),(250,96768433020974),(252,164379270201350),(257,1035951073423450233),(258,1058448727910498350),(260,72844680538322124657705006),(267,932332544376094766),(272,1040432130646196270),(273,131955221250102),(277,64684246675877799494352927),(286,1085496716369961130),(287,63140865400600512910112788594914197593),(288,8375664084310824402990),(290,1085494518957351078),(295,41875712474321240446107598236831940673),(297,126457662865432),(298,74962256293718160435380270),(300,986406527706218542),(302,76170591641860599120896046),(303,87421510402094),(308,123705661710366),(310,9150593986729276547159),(311,132506922999854),(314,136354878382177),(315,132503433453614),(316,986402130733039646),(318,138554237534254),(322,8597218666330316947502),(323,1139539913844678770),(324,1058470169864003630),(325,614090802672497257325397401631),(327,2332729673507802052770283804803106),(329,16108044367),(330,1486246156383649867),(333,986391685038006431),(341,1085494515199189038),(342,477436541720445003),(343,120409074057262),(344,824257699667869742),(348,1040432681274720302),(354,1121523314097201198),(355,113810863341614),(356,8670811988390463815726),(357,132501755330590),(360,113810125070489),(368,8523413693231168675886),(370,9298240006268302876786),(371,132503365943350),(372,1040445321497026649),(373,12550660142),(375,136349039394862),(376,120410953375858),(379,119860996235379),(380,9150517408498549981230),(381,87421711753262),(383,16107700288),(385,1058466321506164850),(386,7896138808736783507502),(387,8486484176836486152307),(389,1040449725315407918),(390,103366643630126),(391,8523382168583801094294),(392,129206509420590),(394,396364600662286358),(395,86869069389854),(396,128653464035358),(398,71032915266509249379713071),(399,8855495628299160141870),(401,1080987620257710127),(405,131954281734208),(413,124258908258418),(415,1080977172816871470),(417,226507516026905),(418,1040437628204556334),(419,842273747646120104),(420,579423646275164651110762283039),(423,1040443126634889262),(425,117651435413527),(426,106115557187752),(427,824246703410585742),(432,1040432129304018990),(434,8523238036351483216022),(436,846844687145160997130964754457),(437,120407261962286),(441,8671010166568297685135),(451,132506855604330),(453,70730425133798511757238327),(456,41875225639530396806306253763854696503),(457,986399382491603098),(461,309519165923766794971811274812),(463,128658297323616),(466,126456722620463),(468,131957100593242),(476,194620672491619),(479,129208120270962),(480,15705358563),(481,15436898419),(482,15705333875),(488,9298276029016866521177),(489,1135012671697158205),(496,2535600816706162257166770866077730),(498,129208053096635),(501,1085496717980688557),(516,554661820739554943554306932761),(522,131957100298294),(525,12987453666284765192284),(526,986406528176349298),(538,12214255646),(540,1058448728715903022),(547,129757607059571),(548,1135039063399170220),(568,41875712444610676883501047702744580152),(575,4612122915974116999197),(576,124808731189362),(579,134154512908402),(584,1017933376915914866),(585,4427745561524495286324),(588,1139547610090455154),(589,1032495794575179479080858001434),(590,136905640812658),(594,4612208489316584267836),(596,579392512634829883031243128887),(597,127008023109791),(604,37783175050993310903001119),(608,103670001262959567227592760),(613,72541157491515054270701590),(616,968387731620356250),(630,213857293451270),(633,14315123789751604543522),(634,1062978720179241074),(640,3547451),(643,12215115830),(650,3547423),(651,1058472920723611762),(657,1751930493898842135),(661,3383599),(662,213311967363148),(663,9298276029017134923869),(665,15772434639),(667,69955653855569445169670854628402978838),(669,3547447),(670,3383611),(680,3547457),(689,1099007517198532722),(691,3187019),(694,113810125045910),(695,1288077325875011610),(698,5030631850959625708466891609333786),(700,1017928977057505394),(701,414381199000330266),(705,35738154688534),(706,3911160149773885472843),(710,123159128227894),(725,131956429209654),(728,3416435),(730,14942272545964605792262),(733,981902929555538035),(739,3383667),(742,74962256293718162583183475),(745,9150449851754554531870),(748,117580653989884650916036686),(749,126457662898204),(752,8043753311868605218931),(765,1117015867252736089),(779,127005875372078),(781,213311967469652),(789,27917819964),(795,842273747042017394),(799,1080982120619196528),(807,1035941726299537454),(813,777500097263769101223275757627),(816,123707273224246),(817,136355147202680),(820,824246153520562329),(827,113261911916591),(828,4464548965583463874585),(829,837770147146154099),(836,76170591758956942238367832),(839,132503030833198),(843,1121520564580032626),(847,842268248410013742),(853,1058448728111824942),(862,16107815105),(876,37782510941183410327478328),(880,71032952232058840738758770),(882,1058470170803527726),(896,1666451723256750181),(898,614085966415816467801318875158),(901,9298239943588489093232),(906,74961665822243221166874646),(918,846779546565165170),(922,4612208489316584267835),(927,1121511768487010418),(934,16108011726),(939,309521584070576447407985901602),(942,1121520564311597170),(948,9150639026031869763671),(950,138554170458236),(952,3383583),(955,309521584070576447957808717883),(957,972895731106177177),(959,131957100085276),(963,29058670648),(964,19260776504),(965,3449209),(974,138554573144188),(976,571996609764109550677930729494),(977,238052656554043),(978,129205167079583),(981,544999332492353592),(983,101167352037399),(985,986406526565662834),(988,16108011567),(991,1695899),(992,4612122917624928018491),(1001,8855419025868775497821),(1008,131956429242426),(1014,1585333595798208599),(1015,968374535870169230),(1017,1441220604597854264),(1020,1445719259778662482),(1021,9298276019114752237646),(1027,16108044518),(1032,3514721),(1034,842273747041992818),(1035,3383643),(1040,37783211917454912755327005),(1041,1058473471284396146),(1045,3383607),(1046,4464634531777360658488),(1047,8670811987840037240947),(1052,3449175),(1055,3383639),(1062,3416445),(1063,9150593972441799458873),(1065,113812004143263),(1068,131955221053470),(1071,131955221332032),(1072,9298212968722586116187),(1076,12617998514),(1081,869297544567799922),(1082,9150404801458388541468),(1084,8338910223695510675570),(1085,129208119681138),(1086,3416411),(1093,131957100101662),(1098,126457662914590),(1099,15436333086),(1100,128656686170142),(1105,9298212968722585886781),(1106,113262583087151),(1108,35737886253078),(1110,8634040080387332194393),(1115,76170591763467142023053466),(1119,128657893621807),(1121,1135030266030686301),(1122,129206173802669),(1124,544971292731129894),(1126,986375740105891990),(1128,4612208486566060326968),(1129,4612208486566060294173),(1131,102816753819802),(1132,12618090910408166268950),(1134,1540340479873966102),(1136,9298275992726473170974),(1137,9150639008432972570679),(1138,13651153631026661179442),(1139,175930249584699),(1146,15772434587),(1148,15772434575),(1149,175929981149239),(1156,16107962574),(1161,104576695600647841765367834),(1162,36573585126071831024336951),(1163,9298086821201158496334),(1164,1058466323049865370),(1172,128658297061440),(1179,131954281717937),(1184,34760011924705551143452694),(1187,9298086840439994327101),(1188,11807051246232075632705),(1194,129207382007967),(1195,126457663143994),(1200,571996609764109550677863374870),(1201,15772278943),(1203,36574286079816538886963225),(1206,123159127523375),(1207,134702725243050),(1212,3579082731499056414746),(1213,1085495068377850032),(1214,175926222970905),(1224,1085494518957400233),(1225,128656686448704),(1226,66196141802114400809312278),(1231,128657491869786),(1232,1040455771018895529),(1234,1121523315976364201),(1238,13825916982),(1240,15839617250),(1241,4612167953620597465117),(1243,15503909071),(1249,126458871267424),(1252,563003285641371677),(1254,138554572242991),(1255,126457663193152),(1256,15436726319),(1259,7018337710537631101633530939990094),(1266,138553901826172),(1267,1085496717980950733),(1270,9298140884736309698590),(1272,126458468614234),(1273,132501754994718),(1274,129207382007995),(1278,127008761258150),(1279,157236001693727),(1280,128653061644312),(1283,539796867865449282692048142365),(1284,1013410532143874201),(1285,129205234262173),(1288,544971292730974230),(1293,136354878570616),(1297,16108044335),(1303,102816485294234),(1319,1058472920723677391),(1320,14020088512500852293692),(1328,124807925784691),(1337,3948040130970779901981),(1339,1966310),(1341,139098825031710),(1343,16108044494),(1358,1040455773166624934),(1359,11806479223652350386231),(1372,1139535512979595432),(1373,16712073422),(1374,916151799441142539984130727986),(1376,1080987069697228864),(1388,128657894522976),(1391,129205234262175),(1395,132504036835392),(1396,113262583357504),(1397,123159128309824),(1401,102816753819818),(1417,129207784521915),(1430,16107814959),(1431,131956026753114),(1437,1585335794821455960),(1439,11843354666614263267366),(1441,128655745876015),(1443,8855419025868774957083),(1445,131951998918686),(1448,13825720350),(1451,175930249584669),(1455,128656686399546),(1456,1058472916629209118),(1458,128658296766492),(1472,131954348261472),(1483,124806650757288),(1488,111613048217770),(1492,129207314825403),(1496,1135036313881682090),(1512,391848905400434713),(1514,15705358383),(1518,1008905284121591904),(1522,15705161775),(1530,9150512902143969075257),(1531,292764765795901465),(1532,9298212975316300472413),(1534,194071923007543),(1537,7600770169994775822358),(1539,138554572914812),(1541,9150449853955188408377),(1542,9150512885652569923662),(1547,9298275991627162722397),(1550,136355147006072),(1552,9150666047630171045977),(1557,138554170261628),(1582,13825998912),(1613,2040014),(1615,1135030263950303325),(1616,12618009843414642122777),(1617,9150666030035837517881),(1628,103366643761295),(1634,13892837526),(1635,842273197286178931),(1640,131954280759343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x213404f83050c0d 0x161c2c48501102e 0x2d435f8b3b0b22 0x18a436082e904f2) (w 0x1b244c986d10d9e 0x1b400181af0d3a 0xf6003801b002a 0xc5af830b0029)) (q (w 0x26423f8605060a 0x1adc60586a70c4e 0x1b400181af16be 0xf4003801b002a) (w 0xbec1e983908087 0x1b46158731000e 0x18c01f40558006 0x1542fe8bd101ea))) (q (q (w 0x1d9c321830b004e 0xc03681af1856 0xf4003801b002a 0x9cc01082cc807f) (w 0xebc01382b30052 0x153c36c8811136e 0x18cc44c87f305d2 0x6bc2e986410c6a)) (q (w 0x1c00d80150006 0x10c01f821b005a 0xb0414a4029807a 0xb7c2b3835d0822) (w 0xcf415a877b0a5a 0xddc59d84c90666 0xc402c87b3133e 0x280460640318436)))) (q (q (q (w 0x64a02acc1d0682 0xebc4cf848b06e2 0xc402a86d9105a 0x14f440b884d1022) (w 0x2a7c2a4854b0a9e 0xc2c56c8c1d03aa 0x104c0bd40318436 0x234426482db0926)) (q (w 0xcdc19a8759182e 0x21342a4853d0436 0x4ba031c7f30a96 0x772031c06308fe) (w 0x305c4e4821b0f46 0x238c43a87430cba 0x18c0ea81cd03a2 0x85a031c1af05a2))) (q (q (w 0x328401d85ed0126 0x20fc0da82730642 0x17ec3f986d90a92 0xc4013806300e2) (w 0xb401e8043007e 0x1c001806d002a 0x1c42031c029035e 0xb44308809f0072)) (q (w 0xda425a406b8e52 0x1e2c03585fb0bde 0x14f441f8817109a 0x15242a5854d1056) (w 0x18c427872f0fe6 0xfc0148031004e 0x54016803d0086 0x18e0d780070006))))) (q (q (q (q (w 0xc6c29682c30bb1 0x122c29e865b05be 0xe041c1899f079a 0x20b42a483710982) (w 0x75454f89150db2 0x18c56c8c1d0ed2 0x86c0148031004e 0xc01e8043007e)) (q (w 0xa600a802d07ae 0xba436c80390e31 0x1abc3ad875911c6 0x115c5f288bf0d92) (w 0x1c03680030052 0x137c00284e5002a 0x162d58003800a 0x88200ac0030a0d))) (q (q (w 0x6ac4034029827a 0xc609582b0805b 0xb400280210051 0x8c09e8144800b) (w 0x14003800c807b 0xd5a006c003086a 0x6ac026403f8192 0x41401e800509c2)) (q (w 0x1892002c02d001a 0xc0028007005e 0xe7a006c0030a0e 0x6ac272802d84ea) (w 0x1426f800d000a 0x3cc3478030805f 0xba018c00504ee 0x58a01ec00d019a)))) (q (q (q (w 0xf41e28a9d13fa 0xf6006802f020a 0xc41b081e300c1 0xf4019814d0042) (w 0x16017800d000a 0xbc00280230051 0x363dc8005801a 0x1c00d80ef0009)) (q (w 0xdc03a4023802a 0x1422d80298ea2 0x1dda011c023001a 0x1364527864313da) (w 0x114453d402f96c2 0xc6003801b000a 0xf84019c0390c61 0xbc01380310c86))) (q (q (w 0x18f415f863305d2 0x18843148b6108a2 0x1401186410c4e 0x12017c0070036) (w 0xbc003801b04d2 0x1c00d80050632 0xc62288004805f 0xba01bc0030d2a)) (q (w 0x141c017403d92c6 0x288c00240438006 0x18622b8758809b 0x1d6a031c03d0099) (w 0x2d0c35787190f82 0x1ae003800505d2 0x3314166803b11b9 0x115c035406d803e)))))) (q (q (q (q (q (w 0xf4002806309b2 0x22fc03080390046 0xcaa031c03d000a 0x7c01f406b800e) (w 0x77c4b3401f8bee 0x1d84385801f0436 0x9c025806b08a2 0x18c26d8005136e)) (q (w 0x1394021802f0046 0x145c073401f80c6 0x1340318023003e 0x18200fc06309ca) (w 0x7e002801f007a 0x7a011c4510d29 0x137c00f402f89ae 0x1ac01bc037007b))) (q (q (w 0x1d8425c871a807f 0xe401780310e56 0x145a587e1007e 0x1d7415280b6805f) (w 0x3401783bf134a 0x7a006c01f006e 0x14511800d09c2 0x288c4b1801f09be)) (q (w 0x2424002c03d000a 0x174049825e801b 0x17433d8105060e 0x741b0401f800a) (w 0x6c0028858805f 0x143a64031800e 0x4140b28a7e806f 0xdc0028031002a)))) (q (q (q (w 0x2cb2006c00d09c2 0x27cc006c00d000a 0x1c00d80050c5a 0x6e272800c802b) (w 0x5600684df0029 0x32018c4df0019 0x93c4e1403789b2 0xc2c6403d939e)) (q (w 0x34c2ed4003800a 0x255c50d89c313ca 0x1400f88cd004e 0x21201fc00300ae) (w 0x230c01e404380ae 0x14003803f0086 0x1234204403d8006 0x286c4f282530436))) (q (q (w 0x1400389cf12ae 0xdc01e8003003e 0x144e84037802a 0x59400a4037806e) (w 0x7c170403d820a 0x14001803d078a 0x2ba200fc037002a 0x255201bc005000e)) (q (w 0x152c4268a5106e2 0x1be437d821b11ce 0xdc5f2845d0d42 0x7c00a84d9000a) (w 0x7c002896d001a 0x1bec39a86e8806f 0x117426c86a10ff6 0x340028007114a))))) (q (q (q (q (w 0x7c4b68037003e 0xc400684e5000a 0x6e00d8002803f 0x1400d82031435) (w 0x2b6200dc00d09ca 0xec00e834f132a 0x9c00280ed005e 0x19a42fd800d09b2)) (q (w 0x6c001841d0112 0x25b200ec015003e 0xa9c05f803b132a 0x17ec013800506e6) (w 0xc20e80890cd2 0x7400a801f0036 0x7600e800517ca 0xbc02b80d706d5))) (q (q (w 0x22da003c015000e 0xefc4f388f5054e 0x6c00f84d9003a 0x1c0028be5001a) (w 0x1e001801b003a 0x2d7c02b80550db1 0x72c4cf8ad91856 0x53408c80ed005e)) (q (w 0x6c00f84d9000a 0x1c00a8003001a 0x10fc43c80f2803b 0x264447c89b10fde) (w 0x7c00683bf10f6 0x1c00e8be5002a 0x1394001801b000a 0xe00684df001a)))) (q (q (q (w 0x23ec3a8400583ee 0x363278002800f 0xa8437283c3028e 0x201c4848003057e) (w 0x6e0e08002802b 0xa00ec1850005 0x8a4001401f8312 0xc61178002805f)) (q (w 0xa01bc22d0005 0x4ec001403d8262 0x10e04b8002807f 0xa025c08f0005) (w 0x244001404d812a 0x15e045800280ab 0xa030c0870005 0x83c00140638416))) (q (q (w 0x1e611a800280d7 0x49a03dc2110005 0x62c001407f800a 0x21609480028103) (w 0xa043c1350005 0x57c00140898462 0x2362bc80028117 0xa047c8690005)) (q (w 0x27d4001409192de 0x25650580028127 0xa04bc6970005 0x814001409983b2) (w 0x27e34f8002813b 0xa056c8d70005 0xd1c00140b595e6 0x2fe5d48002816f))))))) (q (q (q (q (q (q (w 0xa060cba10005 0xd5400140c38e5a 0x31e39f8002818b 0xa065c3e50005) (w 0x90400140cd86ca 0x6002800081a3 0xa002cb130005 0xa2400140d3902a)) (q (w 0x3663d2800281af 0xa06dc4390005 0x1aac00140dd837e 0x3a60b3800281cb) (w 0xa075c82f0005 0x51c00140ed95be 0x3de157800281e3 0xa07ccab90005))) (q (q (w 0x47400140fd8386 0x4261048002820f 0xa089ccc70005 0xfac0014115993e) (w 0x47e0c78002823b 0xa090ccb90005 0xa1c00141278592 0x4ae43980028253)) (q (w 0xa096c3030005 0x494001413185d6 0x4d65178002824b 0xa09dc2f90005) (w 0xc34001413d8536 0x50e4298002827f 0xa0a3c31f0005 0x7c400141498c6e)))) (q (q (q (w 0x54612e8002829b 0xa0a9c2e50005 0x42c001415582e6 0x56631f80028217) (w 0x3ca001c33f0005 0x27e04f815b82de 0x3fe0f780ff01f9 0x12341c281d511a5)) (q (w 0x198c3b68b651252 0xe7c00a84e702d2 0x57e025801509b2 0x91c341856f0c51) (w 0x44a0b1c5510a2a 0x57e065808702be 0x4c1b681ad08dd 0x7d404c8161050a))) (q (q (w 0x57c07b801f02e2 0x26600a80870196 0x26604c84df0029 0x4cc06983c302fd) (w 0x137c016415f8086 0x5600a809902be 0x6a04cc00d1211 0x36a0afc3c311ea)) (q (w 0xec20d848104de 0x153c3b888110166 0x273c0ea82490a92 0x286c26c827d06ee) (w 0x13644f2815f13e2 0x1a4422c868682bf 0x3444a84e702be 0x137c4e180150132))))) (q (q (q (q (w 0x5d204cc099001a 0x43a04cc099001a 0x23e40a6410f8786 0x13aa0a6c3c311ea) (w 0x30c47a80f904de 0x4cc0a680d3024e 0x264016809900ce 0x137c16e80dc805b)) (q (w 0x3f2093c099005a 0x2140ae80f303ca 0x49c1cf414d81fe 0xd601683c3006a) (w 0x1cc109849b0c55 0x30c0a4810b025e 0x20409984d701b6 0x34c08a839a8187))) (q (q (w 0x42c16f808502a2 0x25c24c808d17ba 0x1b0406183c10e52 0x19c00a81270e22) (w 0x374078808101fe 0x264016803509be 0x4d404f40158262 0x180c5ab869a805b)) (q (w 0x39201ac6830cc2 0x343a64081801e 0x3c2006c01509ca 0x1d3400682bf021e) (w 0x1394403801509ca 0xdc079400d802a 0x21c03d40158112 0x1a0c503869a806f)))) (q (q (q (w 0x52c0458002811b 0x26600d808700d6 0x3cc08082c70005 0x6c01b801f0132) (w 0x31201bc00d010e 0x21845284099868a 0x152c426899f1856 0x180a04fc99302da)) (q (w 0x1a6c343868b1366 0x27a061c6250d26 0xdfc468409f9146 0x18c432188e10bfe) (w 0x782062c6290ba6 0xfe403881e90bf6 0xb7c052897b00d2 0xdb445b802700ca))) (q (q (w 0x1960f9825906de 0x1a32034cb3f02d9 0x1a4c343868b14e6 0x19444c834900d2) (w 0x4bc07a808b0026 0x53c044813709ea 0x3cc0b8817905de 0x4d403d802d0426)) (q (w 0x136404382ab00d6 0xdc00d84e709ca 0xe2c6104037801a 0x15bc288814101c6) (w 0x173426d8027082a 0x244a032c88b078a 0x143c3ce83a910fa 0x222c20a80698ade)))))) (q (q (q (q (q (w 0x3c0ad408b825e 0x21c01b811f0062 0x3413f83108063 0xb1c53082ce814b) (w 0x30606b81210182 0x1afa018c0870062 0x20c43e86d11226 0x314058808d0a1e)) (q (w 0x4bc05280270132 0x15c06082130062 0x1cc006813b0086 0xda018c087006e) (w 0x232442f40838086 0x3d4046c22303ce 0x18c0908179013a 0x20447a84dd01f2))) (q (q (w 0x26601b80870062 0xbe074802f172d 0x152401a816d10bd 0x51417780b10ee2) (w 0xcc41a5805e806b 0x112413582f70bc2 0x29840fa814b088e 0x31403984eb006a)) (q (w 0xc447a8081005e 0x84c01b808700ae 0x275a01ac0990106 0x15d40b18581089e) (w 0xbc0628035004e 0x20c47a80730426 0xdc018808100ae 0x1af4046402f8132)))) (q (q (q (w 0x4840bc809d01ea 0xc4043802f00c6 0x4ec26e8064805f 0xdc0398087005e) (w 0x9c02b808b001a 0xdc039800d0b9a 0x29fc041802f078a 0x9bc01b402f805e)) (q (w 0x21c0fa4031805e 0x1efc01b4035806e 0x19626c802e80bf 0x30c4c9809f1839) (w 0x19401a813900ae 0xbc018805f0106 0x3a4079402f806e 0xc600683450256))) (q (q (w 0xe017805f0005 0x341df8bb103e9 0x205c1af899e80cb 0x45457582470a92) (w 0x121c10982df01ee 0x3cc00f809100c6 0xc403980350d1e 0x136403284e50556)) (q (w 0x21c017800d0006 0x185a001c05f006e 0x2162017c2551342 0x2e5c088803b0b06) (w 0x46403582130296 0xb1c0338137126e 0x41401783c50266 0x274007800d0006))))) (q (q (q (q (w 0xc0178105078a 0xa4c0784031801a 0xc0178031077e 0x344122402f801a) (w 0x4dc084868f0572 0xc0178105010e 0x160c0a04003801a 0xc603b8068805f)) (q (w 0xbe445810d005d 0x10541d480310efd 0x67c00d40319116 0xde02b801a806b) (w 0xdc4db8031004d 0xc26b80350086 0xaa018c01b001a 0x15242a58817109a))) (q (q (w 0x2cbc6038227048e 0x4bc46180731582 0x29fc26b84e309c2 0x6c018804300ae) (w 0xba00dc0870006 0x9fc013821309c6 0x6c0a38003058a 0x2aec001402b801a)) (q (w 0x4fc0158aba805f 0xae001808501e6 0xb40a3802114fd 0x1efc00d800d0056) (w 0x21c09a4021805e 0x91c360402b8042 0xccc2a5868912f2 0xfa416784bd034a)))) (q (q (q (w 0x2d40a2821307da 0x5c007808f022a 0x135c02b80870086 0x25c00684e309c2) (w 0x1cc16f849d003e 0xc010802b018e 0x137c006801b028e 0xb1c55d400f8006)) (q (w 0x3f40f28117029a 0x3c00681050006 0x5c34780f2802f 0x79408b814d026e) (w 0x3c08280ff01fa 0xe098800d0006 0x7340d9400d874a 0x84c262400f82fa))) (q (q (w 0x6e2738a76802f 0x1c5a010c06f0961 0xee448c85970b6a 0x171c472847905be) (w 0x22a40c385490362 0x274420680fb0492 0x754246845b0caa 0x1704010816c8057)) (q (w 0x2342010c1d50a92 0x148c1bb84f3044a 0x1c5c059800f00ea 0x7544e8802b0072) (w 0x1234010882b0ee2 0x116c32a87330ea6 0x1a42007c4610006 0x137c53b402188b6)))))))) (q (q (q (q (q (q (q (w 0x14ac0158156805b 0xae0ea82490a92 0x12402781f900fd 0x3c059802b01c2) (w 0xc12485490ee2 0x18e432a840d14ee 0x1b1c016875103aa 0x29dc26c87530036)) (q (w 0xa007c00308b6 0x3e007869108b6 0x3e0078bd50005 0x21341bb823f1675) (w 0xae3b885870a1e 0x1dc42a484df000d 0x1cc00d86c70162 0x225c001845b001e))) (q (q (w 0xc3dc80030042 0x3e5118002800f 0x18f4016c4510005 0x10a2018c4d9005f) (w 0xa01ac2a7007e 0x12626c8037965a 0x334202bc4510515 0x17e26c800309ba)) (q (w 0x135c02480570005 0xc626c805f0062 0xdc00184e71149 0xdb44a380448093) (w 0x26c132829d0726 0x1fe412440458df6 0x11c4199832d05be 0x165c27283b90dd6)))) (q (q (q (w 0xf5c02286e90b6a 0x1be43fd864d081a 0x1e241a980b100e6 0xec020804f0bd2) (w 0x12422e8bf51806 0xc4003800309be 0x11743164045806e 0xa022c003008a)) (q (w 0x116022804997ca 0x2522027c9cd0005 0xd72025c0a10096 0x15e1bb8335055a) (w 0x236402b84e10e55 0x1524025871b05c6 0x14443b8887d1072 0x9c02989ff0a1e))) (q (q (w 0x1cec365828b136e 0xafc001840d08a2 0x1140018a23009e 0x2e02025c0070062) (w 0x27fc01c871b0056 0x1d7c38589b7004e 0x103427184510e76 0xc511804f0006)) (q (w 0x1c02280310096 0x1c4db80448097 0xf440d18766809f 0x15c38a405f8da2) (w 0x21f402f826d05c6 0x14dc28785b10e02 0x9c4ff851100a6 0x13c26f803909ca))))) (q (q (q (q (w 0x114025840d057e 0x1d5c36740578062 0x17e32586bf0d82 0x15e02b84e70095) (w 0x115c36488e31151 0x14c02584df00c7 0x15c1e281d7004e 0x1960018007008a)) (q (w 0x1394034c4570151 0x12c032800300ae 0x11202bc02f0097 0x1d5c16540658072) (w 0x188402282bf0c66 0x18bc02b80310c86 0x12c0328631009e 0x26b4022c05709ca))) (q (q (w 0x11401180028097 0x1a2c3ab82e6809f 0x1a6c323868d0072 0x13944db8027057e) (w 0xc4022804b009e 0x133401a4007800e 0x2544a340318126 0x40c07e40458426)) (q (w 0xf4079404b83de 0x72403d80ad0206 0xb7c187403d838a 0x13e01e817911ca) (w 0x160a02bc45d0005 0x19603386bb008a 0x13c259805b1819 0x15242a685c70f16)))) (q (q (q (w 0x1be403386bb0492 0x26c21e8034809f 0x13c0ef85e900b6 0x1be448b80670d76) (w 0x19201ac4d90df6 0x1c01b84d900ae 0xcdc4e48000809f 0xd6401a86e700a2)) (q (w 0x1be403386bb0c9a 0x9403984d90df6 0x4bc10980948003 0x43748077094a) (w 0x1be448b80670d76 0xd2000c4d90df6 0x22404a40258086 0x1eac09781cb019a))) (q (q (w 0x9437383371392 0x1be448b80670d76 0x2c201ac4d90df6 0x401a86e90056) (w 0x1184206804f0076 0x326c37c89170dda 0xdc26c80570df6 0x60018be5000e)) (q (w 0x15c00084e50dd5 0x27440014001806e 0x65a880010057 0x5404a4035936e) (w 0x1c24171857b168e 0x1cac01c871b06ee 0xd426b876109c2 0xc22880011446)))))) (q (q (q (q (q (w 0x5626f80070096 0xc00a84df0f71 0x10e1e18532802b 0x12e00180350f71) (w 0xa3c3e980790129 0x19c3958c2109d6 0x13e38d87090cb2 0x171c04a85d1002d)) (q (w 0x208421684770c32 0x1d843858429076e 0x136c152803f02aa 0xe438d82e3009e) (w 0x1b2c3af804b0e12 0x415f80671446 0x114422d8015000e 0xd402140178006))) (q (q (w 0x139445f40358002 0xd44db8bd48087 0x250201ac0030002 0x1f42c284ed00a2) (w 0x9cc2bd82db0c36 0xa3c17183350352 0x1d0c397852f0e3e 0x116c00a82bf0cba)) (q (w 0x139426c800308ae 0xd401c8027002e 0x17c368404b8002 0x2cc0e587ae80a3) (w 0x16dc2a885150496 0x1ac0bc8213157a 0xedc1f687bf00f6 0x14401f85330352)))) (q (q (q (w 0x139401380390096 0x5415f806709b2 0x40038035002e 0xc22d80150052) (w 0x10a003c007002e 0x1d6c01c87190eae 0x1d6432b870709b2 0x115c00b8035000e)) (q (w 0x415f8003002a 0xca00ac02f000f 0x18cc4db862f0eae 0x136427286410c86) (w 0x188415f801509be 0xc0778001000e 0x1540754001800e 0x15b408380d8800f))) (q (q (w 0x2cb4511800700aa 0x2003c0010006 0x1344027401581d6 0x15400a80010072) (w 0x1144596845d1446 0x1c000800308b6 0x255446280a2800f 0xf400e813d054e)) (q (w 0x5e065805d0172 0x72c0f680bd0495 0x84c11e81c7016e 0xfc076801307da) (w 0x49401e85bb11f2 0x9d426c805d0fde 0x33a009c00109be 0x5e0008031002e))))) (q (q (q (q (w 0x4a00ec9630001 0x426f80eb004a 0x1eaa009c00100aa 0xcdc5fa84d90ff6) (w 0x137c37c80130dce 0xc22e89d117ca 0x1bec3ab86e8804b 0x193401284d9002e)) (q (w 0x4c37384df0df2 0x22944e88be50dd6 0x5e001845d000e 0x1ba43058379051d) (w 0xcdc00b804d00c2 0x137c37c80130dce 0x27445f2864d0dd6 0x117422d80070002))) (q (q (w 0x75c5ea40138006 0xc00a83c5002f 0xcdc25440258026 0x1a4c26f88e30eb2) (w 0x940138015117e 0x960018457000e 0xe1a00ec01d0025 0x1c6426c875b0eae)) (q (w 0x22fc01c86570e0e 0x401284d1003a 0xc22e8457000e 0x15400040078026) (w 0x44a003c0070027 0x19c00a40118022 0x1c0018069000e 0x139459640078026)))) (q (q (q (w 0x258c009c0070006 0x138400340158002 0xf1400b8002803b 0x68a00bc013002a) (w 0x25f43ac854d115a 0x17d434984df008e 0x9c22b8a230d92 0x5e00a8003002e)) (q (w 0x1b2012c4d10001 0x1d644568343107e 0x115c36485f50e0e 0x4c00b8025003a) (w 0x4e0008003002a 0x282406480110175 0x460098001000e 0x15400884e9000d))) (q (q (w 0x9cc18a40018002 0xc1df8b61039e 0x4a2003c0270002 0x22a462e40118002) (w 0x562009c00116c2 0x3c200ac001005a 0xc000801788ba 0xefc26b8154803b)) (q (w 0x6dc00584b4804b 0x15dc41f853b0b82 0xefc4b082731942 0xbc405f400b8672) (w 0x29c02286788053 0xc22e85e90df2 0x25b4000802909b2 0xdc64d8be50006))))))) (q (q (q (q (q (w 0x12017c00318ba 0x1600083bf054e 0x3cc20180df0dc1 0x4740028491003e) (w 0x7e00084d9077e 0xdc64d802f13a2 0xaa017c0490006 0x39c3a64031800a)) (q (w 0xc401784e50002 0x46a017c00317ca 0x2d0c00140318002 0xc18e8a228067) (w 0x401782bf01e2 0x8c22884ca806b 0x7a40018b6105fe 0xbc15f80f1006a))) (q (q (w 0x137c0018a230002 0xca011c4df14ee 0xafc0788003063a 0x2b9a01ac02f0002) (w 0x114436486cb0016 0xc01a802708ae 0x10401186cf00e2 0xbc15f80f10d06)) (q (w 0xe9431485e50002 0x2fdc349400b8006 0xafc078831d0bea 0x8ac00184570002) (w 0xafc078802300e2 0xc5c000800b005e 0x17ca01ac0010006 0xc22d869117ee)))) (q (q (q (w 0x8c01a800b00e2 0x401782bf01e2 0x418b80028017 0x288a005c00b0047) (w 0xc26b84df02a6 0xe45fc40358002 0x25f42a78811075e 0x136427280d5117e)) (q (w 0x115c51186c90bea 0xf5c28380350062 0xbc15f80f10006 0x2a01ac00b0002) (w 0xc5ea802f12c6 0x13740a9400b806a 0xbe511800109ce 0x6c005800309ce))) (q (q (w 0x4014400b8016 0xa650887508037 0x1a01ac039006d 0x1b043678007866e) (w 0x117437c4037804e 0x9cc2bb8320807b 0x75419b87a10f0e 0x137c001803d00a6)) (q (w 0xdc3828001077e 0x9c0008b6100a6 0x163401a84df0036 0x409680390056) (w 0x9600080248037 0x4a01ac0030f72 0x1a5465180530516 0xbfc00a8027005a))))) (q (q (q (q (w 0x45b080350006 0x4e00e80030f72 0x137c009401589b2 0x1bec05384c2803b) (w 0x14d4426845d0dd6 0x100c41180f50372 0x122c0798179085a 0x158c004833b09ea)) (q (w 0xec0e78329007e 0xefc08e80030032 0x1c37c40098002 0x9c029845d0dd6) (w 0x4c00d80030012 0xc33b801d002a 0x1e00083bf0a66 0x116c01440098056))) (q (q (w 0x48c05540158006 0x400580150076 0x4c001800d0042 0x26004801d000e) (w 0x3401080530029 0xc0038009004e 0xc00b8023003a 0x139405740078002)) (q (w 0xa004c0070006 0x2427280010646 0x137c0074007800e 0x14c0314009800e) (w 0x1c5f2400d804e 0xc00689b70006 0xc0b58009000e 0x1c0018bd5000e)))) (q (q (q (w 0xc00080170046 0x2600884ea800f 0x2400f80590031 0x1c00580010062) (w 0xc0128a228013 0x340048a22801b 0x24019400d8006 0x122007c00d09be)) (q (w 0x2ff43f640118956 0x115c45f875917f2 0x4401380490072 0x141c26f8009001e) (w 0x1c001800d09b2 0x1a006c02b0013 0xc5ea800d12c6 0x1407340098012))) (q (w 0x1394004874d0002 0x3240a180490012 0x5c00580070012 0xa000c0010006) (w 0xc3dc8001005e 0x109ce 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h69 h95 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2573165 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z1470 u31 31) u61 61),Z2679,Z3943⟩,⟨Z637,(R (R Z1794 u67 67) u97 97),Z2958,Z4034⟩,⟨Z950,(R u34 Z2128 34),Z3339,Z4116⟩,⟨Z1248,Z2341,Z3741,Z1248⟩⟩,⟨⟨(R u69 Z342 69),Z1510,Z2745,Z3961⟩,⟨Z712,Z1892,Z2998,Z4053⟩,⟨Z1025,(R (R Z2195 u47 47) u59 59),Z3505,Z4132⟩,⟨(R u82 Z1323 82),Z2370,Z3800,(R u82 Z1323 82)⟩⟩,⟨⟨Z518,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2787,Z3979⟩,⟨Z804,(R u55 (R u40 Z1961 40) 55),Z3196,Z4070⟩,⟨(R u18 Z1083 18),Z2242,Z3593,Z4148⟩,⟨Z1381,(R (R Z2537 u81 81) u97 97),Z3858,Z1381⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u34 (R u1 Z1669 1) 34),Z2859,Z4017⟩,⟨(R u18 Z890 18),Z2067,(R u128 (R u127 Z3296 127) 128),Z4097⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3642,Z4164⟩,⟨Z1421,(R u55 Z2606 55),Z3923,Z1421⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R Z1494 u95 95),Z2696,Z3947⟩,⟨Z648,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z4039⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2148 98),Z3452,Z4120⟩,⟨Z1268,Z2356,Z3759,Z1268⟩⟩,⟨⟨(R u1 Z421 1),Z1527,(R (R Z2750 u119 119) u125 125),Z3966⟩,⟨Z724,(R Z1899 u97 97),Z3071,Z4057⟩,⟨Z1051,Z2211,Z3525,Z4136⟩,⟨(R u82 Z1331 82),Z2381,Z3820,(R u82 Z1331 82)⟩⟩,⟨⟨Z524,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2805,Z3985⟩,⟨Z810,(R (R Z2006 u104 104) u111 111),(R (R Z3201 u61 61) u64 64),Z4074⟩,⟨(R u82 Z1109 82),Z2254,Z3614,Z4152⟩,⟨(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3863,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z612 u68 68),(R u98 Z1737 98),Z2898,Z4022⟩,⟨(R u82 Z907 82),Z2089,(R u128 (R u127 Z3300 127) 128),Z4104⟩,⟨Z1212,(R Z2324 u111 111),Z3670,Z1212⟩,⟨Z1426,Z2624,Z3928,Z1426⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1499 u95 95) u125 125),(R u55 Z2703 55),Z3952⟩,⟨(R u69 Z658 69),Z1852,Z2978,Z4044⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3463,Z4124⟩,⟨(R (R Z1286 u73 73) u81 81),Z2361,Z3764,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z459,Z1534,Z2762,Z3971⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u34 Z1911 34),(R (R Z3093 u59 59) u64 64),Z4061⟩,⟨Z1058,(R (R Z2222 u111 111) u123 123),Z3561,Z4140⟩,⟨Z1355,(R u128 Z2473 128),Z3835,Z1355⟩⟩,⟨⟨Z530,(R u128 Z1648 128),(R u63 (R u55 Z2815 55) 63),Z3997⟩,⟨Z819,(R u40 Z2013 40),Z3222,Z4078⟩,⟨(R u82 Z1121 82),Z2259,Z3619,Z4156⟩,⟨Z1399,(R u98 (R u82 Z2583 82) 98),Z3873,Z1399⟩⟩,⟨⟨(R Z616 u68 68),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912,Z4026⟩,⟨(R u82 Z914 82),Z2102,Z3319,Z4108⟩,⟨(R Z1231 u72 72),Z2329,Z3718,(R Z1231 u72 72)⟩,⟨Z1430,(R (R Z2642 u119 119) u123 123),Z3933,Z1430⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z1503,(R u55 Z2713 55),Z3957⟩,⟨Z671,Z1881,Z2992,Z4048⟩,⟨(R u82 Z1009 82),Z2174,Z3491,Z4128⟩,⟨(R u18 Z1306 18),Z2365,Z3774,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1540,Z2776,Z3975⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1936 98),(R u128 Z3114 128),Z4065⟩,⟨(R u69 Z1065 69),Z2230,Z3578,Z4144⟩,⟨(R (R Z1367 u31 31) u59 59),Z2511,Z3847,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z545,(R Z1653 u95 95),(R u63 (R u55 Z2823 55) 63),Z4009⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2025 40),(R u128 (R u127 Z3292 127) 128),Z4085⟩,⟨Z1158,Z2276,Z3635,Z4160⟩,⟨Z1404,(R u55 Z2595 55),Z3881,Z1404⟩⟩,⟨⟨Z628,Z1777,(R (R Z2934 u59 59) u61 61),Z4030⟩,⟨Z926,(R (R Z2116 u73 73) u97 97),Z3327,Z4112⟩,⟨Z1235,Z2333,Z3733,Z1235⟩,⟨Z1453,Z2647,Z3937,Z1453⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z1471 u31 31) u61 61),Z2680,Z3944⟩,⟨(R Z643 u5 5),(R (R Z1795 u67 67) u97 97),(R (R Z2959 u123 123) u125 125),Z4035⟩,⟨Z952,(R u34 Z2131 34),Z3341,Z4117⟩,⟨Z1260,Z2343,Z3745,Z1260⟩⟩,⟨⟨Z346,Z1513,(R (R Z2747 u119 119) u125 125),Z3963⟩,⟨Z713,(R u69 Z1893 69),Z3001,Z4054⟩,⟨Z1038,(R (R Z2196 u47 47) u59 59),Z3506,Z4133⟩,⟨(R u82 Z1325 82),Z2371,Z3813,(R u82 Z1325 82)⟩⟩,⟨⟨Z519,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2788,Z3980⟩,⟨Z806,(R u55 (R u40 Z1964 40) 55),(R (R Z3198 u61 61) u64 64),Z4071⟩,⟨(R u18 Z1094 18),Z2250,Z3595,Z4149⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z3859,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u55 Z2860 55),Z4018⟩,⟨(R u18 Z891 18),Z2076,(R u128 (R u127 Z3297 127) 128),Z4099⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3644,Z4165⟩,⟨Z1423,(R u55 Z2607 55),Z3924,Z1423⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1495 u95 95) u125 125),Z2699,Z3949⟩,⟨(R u69 Z652 69),(R u98 Z1828 98),Z2965,Z4040⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2151 98),Z3456,Z4121⟩,⟨Z1274,Z2357,Z3760,Z1274⟩⟩,⟨⟨(R u1 Z423 1),Z1528,(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1905,Z3085,Z4058⟩,⟨(R u69 Z1052 69),(R (R Z2217 u111 111) u123 123),Z3536,Z4137⟩,⟨(R u82 Z1332 82),Z2435,Z3823,(R u82 Z1332 82)⟩⟩,⟨⟨Z525,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u63 (R u55 Z2808 55) 63),Z3987⟩,⟨Z813,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 Z3214 128),Z4075⟩,⟨(R u82 Z1113 82),Z2256,Z3615,Z4153⟩,⟨Z1394,(R u34 (R u18 Z2560 18) 34),Z3864,Z1394⟩⟩,⟨⟨(R Z613 u68 68),(R u98 Z1739 98),(R u128 Z2900 128),Z4023⟩,⟨(R u82 Z909 82),Z2091,(R u128 Z3316 128),Z4105⟩,⟨Z1213,(R (R Z2325 u111 111) u125 125),Z3697,Z1213⟩,⟨Z1427,Z2630,Z3929,Z1427⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1500,(R u55 Z2704 55),Z3954⟩,⟨(R u69 Z659 69),Z1866,Z2989,Z4045⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3465,Z4125⟩,⟨Z1288,Z2362,Z3765,Z1288⟩⟩,⟨⟨Z497,Z1535,Z2767,Z3972⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u40 (R u34 Z1916 34) 40),(R (R Z3094 u59 59) u64 64),Z4062⟩,⟨(R u69 Z1059 69),Z2223,Z3572,Z4141⟩,⟨(R (R Z1363 u31 31) u59 59),(R u128 Z2477 128),Z3837,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z531,Z1649,(R u63 (R u55 Z2817 55) 63),Z3999⟩,⟨(R Z825 u72 72),(R u40 Z2019 40),Z3223,Z4079⟩,⟨Z1129,Z2262,Z3620,Z4157⟩,⟨Z1400,(R u98 (R u82 Z2586 82) 98),Z3874,Z1400⟩⟩,⟨⟨Z618,Z1746,Z2921,Z4027⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2112 u73 73) u97 97),Z3321,Z4109⟩,⟨(R Z1232 u72 72),Z2330,Z3719,(R Z1232 u72 72)⟩,⟨Z1442,(R Z2643 u119 119),Z3934,Z1442⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z1504,Z2732,Z3958⟩,⟨(R Z694 u16 16),(R u69 Z1882 69),Z2994,Z4049⟩,⟨(R u82 Z1011 82),(R (R Z2191 u47 47) u59 59),Z3493,Z4129⟩,⟨(R u82 Z1316 82),Z2367,Z3784,(R u82 Z1316 82)⟩⟩,⟨⟨Z512,Z1545,Z2781,Z3976⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1937 98),(R u128 Z3115 128),Z4067⟩,⟨(R u69 Z1069 69),Z2233,Z3579,Z4145⟩,⟨Z1369,Z2512,Z3848,Z1369⟩⟩,⟨⟨Z548,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2824 55) 63),Z4011⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 (R u8 Z2026 8) 40),(R u128 (R u127 Z3293 127) 128),Z4091⟩,⟨Z1161,Z2283,Z3637,Z4161⟩,⟨Z1407,Z2598,Z3918,Z1407⟩⟩,⟨⟨Z630,Z1778,(R (R Z2935 u59 59) u61 61),Z4031⟩,⟨Z934,Z2117,Z3328,Z4113⟩,⟨Z1236,Z2335,Z3735,Z1236⟩,⟨Z1455,Z2656,Z3938,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z1473 u31 31) u61 61),Z2681,Z3945⟩,⟨(R u69 Z646 69),(R (R Z1796 u67 67) u97 97),(R (R Z2960 u123 123) u125 125),Z4036⟩,⟨Z961,(R u34 Z2134 34),Z3445,Z4118⟩,⟨Z1262,Z2345,Z3756,Z1262⟩⟩,⟨⟨(R u1 Z417 1),Z1515,(R (R Z2748 u119 119) u125 125),Z3964⟩,⟨Z716,(R u69 Z1894 69),Z3016,Z4055⟩,⟨(R Z1046 u5 5),Z2198,Z3521,Z4134⟩,⟨(R u82 Z1328 82),Z2374,Z3816,(R u82 Z1328 82)⟩⟩,⟨⟨Z520,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2789,Z3981⟩,⟨Z807,(R u55 Z1970 55),(R (R Z3199 u61 61) u64 64),Z4072⟩,⟨(R u82 Z1103 82),Z2252,Z3596,Z4150⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3860,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u98 Z1735 98),(R u55 (R u40 Z2862 40) 55),Z4019⟩,⟨(R u18 (R Z900 u2 2) 18),Z2086,(R u128 (R u127 Z3298 127) 128),Z4101⟩,⟨(R (R Z1181 u95 95) u119 119),Z2307,Z3651,Z4166⟩,⟨Z1424,(R Z2618 u59 59),Z3925,Z1424⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1496 u95 95) u125 125),Z2700,Z3950⟩,⟨(R u69 Z653 69),(R u98 Z1839 98),Z2966,Z4041⟩,⟨Z970,(R u98 Z2152 98),Z3460,Z4122⟩,⟨(R (R Z1282 u73 73) u81 81),Z2358,Z3762,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z424 1),Z1532,Z2753,Z3969⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u40 (R u34 Z1906 34) 40),Z3087,Z4059⟩,⟨Z1053,(R (R Z2219 u111 111) u123 123),Z3559,Z4138⟩,⟨Z1337,(R u40 Z2446 40),Z3824,Z1337⟩⟩,⟨⟨Z528,(R u128 Z1645 128),(R u63 (R u55 Z2811 55) 63),Z3993⟩,⟨Z815,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u128 Z3217 128),Z4076⟩,⟨(R u82 Z1115 82),Z2257,Z3616,Z4154⟩,⟨Z1395,(R u34 (R u18 Z2561 18) 34),Z3866,Z1395⟩⟩,⟨⟨Z614,(R u98 Z1740 98),(R u128 Z2903 128),Z4024⟩,⟨(R u82 Z910 82),Z2093,Z3317,Z4106⟩,⟨Z1215,(R (R Z2326 u111 111) u125 125),Z3706,Z1215⟩,⟨Z1428,Z2636,Z3930,Z1428⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z1501,Z2710,Z3955⟩,⟨Z660,(R Z1875 u5 5),Z2990,Z4046⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),Z3467,Z4126⟩,⟨(R u18 Z1293 18),Z2363,Z3771,(R u18 Z1293 18)⟩⟩,⟨⟨Z498,Z1536,Z2768,Z3973⟩,⟨Z751,(R u40 (R u34 Z1917 34) 40),(R (R Z3096 u59 59) u64 64),Z4063⟩,⟨(R u69 Z1063 69),Z2224,Z3574,Z4142⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2483 u104 104) u111 111),Z3840,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z532,(R u128 Z1650 128),(R u63 (R u55 Z2820 55) 63),Z4005⟩,⟨(R Z827 u72 72),(R u40 (R u8 Z2020 8) 40),(R Z3228 u125 125),Z4081⟩,⟨(R u55 Z1142 55),Z2267,Z3632,Z4158⟩,⟨Z1401,(R u98 (R u82 Z2587 82) 98),Z3875,Z1401⟩⟩,⟨⟨Z621,Z1763,Z2922,Z4028⟩,⟨Z917,(R (R Z2114 u73 73) u97 97),Z3324,Z4110⟩,⟨(R Z1233 u72 72),Z2331,Z3722,(R Z1233 u72 72)⟩,⟨Z1446,(R (R Z2645 u119 119) u123 123),Z3935,Z1446⟩⟩⟩,⟨⟨⟨(R u69 Z340 69),Z1507,Z2733,Z3959⟩,⟨(R (R Z695 u6 6) u16 16),Z1886,Z2995,Z4050⟩,⟨(R Z1021 u68 68),(R Z2192 u47 47),Z3495,Z4130⟩,⟨(R u82 Z1319 82),Z2368,Z3794,(R u82 Z1319 82)⟩⟩,⟨⟨Z513,Z1552,Z2782,Z3977⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1948 98),(R Z3121 u123 123),Z4068⟩,⟨Z1076,Z2235,Z3589,Z4146⟩,⟨Z1370,Z2513,Z3849,Z1370⟩⟩,⟨⟨Z557,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2826 55) 63),Z4013⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u8 Z2031 8) 40),(R u128 (R u127 Z3294 127) 128),Z4093⟩,⟨Z1167,(R (R Z2297 u47 47) u61 61),Z3639,Z4162⟩,⟨Z1412,(R u55 Z2600 55),Z3919,Z1412⟩⟩,⟨⟨Z631,Z1780,(R (R Z2938 u59 59) u61 61),Z4032⟩,⟨Z940,(R u34 Z2122 34),Z3333,Z4114⟩,⟨Z1239,Z2337,Z3737,Z1239⟩,⟨Z1464,Z2665,Z3939,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z1481,Z2682,Z3946⟩,⟨Z647,(R (R Z1798 u67 67) u97 97),(R (R Z2961 u123 123) u125 125),Z4038⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2145 98),Z3451,Z4119⟩,⟨Z1265,Z2351,Z3758,Z1265⟩⟩,⟨⟨(R u1 Z420 1),Z1516,(R Z2749 u119 119),Z3965⟩,⟨Z722,(R u69 Z1898 69),Z3017,Z4056⟩,⟨(R Z1048 u5 5),Z2205,Z3524,Z4135⟩,⟨(R u82 Z1329 82),Z2380,Z3817,(R u82 Z1329 82)⟩⟩,⟨⟨Z522,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2804,Z3983⟩,⟨Z809,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4073⟩,⟨(R u82 Z1107 82),Z2253,Z3613,Z4151⟩,⟨(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3861,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z565,(R u98 Z1736 98),(R u55 (R u40 Z2865 40) 55),Z4020⟩,⟨(R u82 Z906 82),Z2088,(R u128 (R u127 Z3299 127) 128),Z4103⟩,⟨Z1210,(R (R Z2323 u111 111) u125 125),Z3661,Z4167⟩,⟨Z1425,Z2623,Z3926,Z1425⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1497 u95 95) u125 125),(R u55 Z2701 55),Z3951⟩,⟨Z654,(R (R Z1850 u68 68) u104 104),Z2977,Z4043⟩,⟨(R u18 Z972 18),(R u98 Z2154 98),Z3462,Z4123⟩,⟨(R (R Z1285 u73 73) u81 81),Z2359,Z3763,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z426 1),Z1533,Z2755,Z3970⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1910 34),(R (R Z3092 u59 59) u64 64),Z4060⟩,⟨(R u69 Z1057 69),(R (R Z2221 u111 111) u123 123),Z3560,Z4139⟩,⟨Z1341,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3833,Z1341⟩⟩,⟨⟨Z529,Z1646,(R u63 (R u55 Z2814 55) 63),Z3995⟩,⟨Z816,(R (R Z2010 u111 111) u119 119),(R u128 Z3218 128),Z4077⟩,⟨(R u82 Z1120 82),Z2258,Z3618,Z4155⟩,⟨Z1398,(R u98 (R u82 Z2577 82) 98),Z3868,Z1398⟩⟩,⟨⟨(R Z615 u68 68),(R u98 Z1742 98),(R (R Z2908 u104 104) u119 119),Z4025⟩,⟨(R u82 Z912 82),Z2096,Z3318,Z4107⟩,⟨Z1217,(R (R Z2328 u111 111) u125 125),Z3716,Z1217⟩,⟨Z1429,(R (R Z2641 u119 119) u123 123),Z3931,Z1429⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z1502,(R u55 Z2712 55),Z3956⟩,⟨(R u69 Z664 69),Z1880,Z2991,Z4047⟩,⟨(R u82 Z1007 82),Z2170,Z3488,Z4127⟩,⟨(R u18 Z1297 18),Z2364,Z3773,(R u18 Z1297 18)⟩⟩,⟨⟨Z504,Z1538,Z2773,Z3974⟩,⟨Z752,(R u34 Z1922 34),(R u128 Z3108 128),Z4064⟩,⟨Z1064,Z2229,Z3575,Z4143⟩,⟨(R (R Z1366 u31 31) u59 59),Z2488,Z3841,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z544,(R u128 Z1651 128),(R u63 (R u55 Z2821 55) 63),Z4007⟩,⟨(R Z829 u72 72),(R u40 (R u8 Z2021 8) 40),(R u128 (R u127 Z3291 127) 128),Z4083⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2270,Z3633,Z4159⟩,⟨Z1403,Z2594,Z3879,Z1403⟩⟩,⟨⟨Z622,(R Z1769 u36 36),(R (R Z2933 u59 59) u61 61),Z4029⟩,⟨Z922,(R (R Z2115 u73 73) u97 97),Z3325,Z4111⟩,⟨(R Z1234 u72 72),Z2332,Z3724,(R Z1234 u72 72)⟩,⟨Z1447,(R (R Z2646 u119 119) u123 123),Z3936,Z1447⟩⟩⟩,⟨⟨⟨(R u69 Z341 69),Z1509,Z2736,Z3960⟩,⟨Z711,(R u69 Z1887 69),Z2997,Z4051⟩,⟨Z1023,(R (R Z2193 u47 47) u59 59),Z3496,Z4131⟩,⟨(R u82 Z1322 82),Z2369,Z3799,(R u82 Z1322 82)⟩⟩,⟨⟨Z517,Z1606,Z2783,Z3978⟩,⟨(R (R Z776 u95 95) u111 111),Z1958,Z3177,Z4069⟩,⟨(R u18 Z1081 18),Z2239,Z3591,Z4147⟩,⟨Z1375,Z2525,Z3854,Z1375⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u34 (R u1 Z1668 1) 34),(R u55 Z2829 55),Z4015⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,(R u128 (R u127 Z3295 127) 128),Z4095⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3641,Z4163⟩,⟨Z1413,(R u55 Z2601 55),Z3922,Z1413⟩⟩,⟨⟨Z634,Z1789,Z2947,Z4033⟩,⟨Z948,(R u34 Z2125 34),Z3337,Z4115⟩,⟨Z1242,Z2339,Z3739,Z1242⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2670 u36 36),Z3940,(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
