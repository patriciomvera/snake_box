import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123159127523406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 864788446912544936) (lf 1098999269653364884) (lf 3490079)) (node (lf 117108525670547) (lf 66524279021593) (lf 123709890928797) (lf 3539291)) (node (lf 120409073868939) (lf 1532087) (lf 129758144512202) (lf 133051108442136)) (node (lf 10846892702916925472774) (lf 761933) (lf 136905641320661) (lf 100067235512366))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3522863)) (node (lf 118207768879251) (lf 9150449853405433495704) (lf 15101296800) (lf 3342697)) (node (lf 1302559) (lf 12953460897) (lf 139104396091597) (lf 128653330300956)) (node (lf 15637815465) (lf 13893157006) (lf 1693419988130267224) (lf 105565330604086))) (node (node (node (lf 95118293049483) (lf 15704342629) (lf 95118293049483) (lf 95118293049483)) (lf 16443220149) (lf 120960977617098) (lf 3350935)) (node (lf 10330573028832560988180) (lf 1548349) (lf 15638225095) (lf 3252619)) (node (lf 123705863954585) (lf 13893181639) (lf 925801) (lf 10604027934)) (node (lf 8633913990596238000266) (lf 63227757748243) (lf 139104664527037) (lf 117660227125306))) (node (node (node (lf 5570453523) (lf 138554572243056) (lf 5570453523) (lf 5570453523)) (lf 12282290327) (lf 68725987057741) (lf 3162443)) (node (lf 32437673615371) (lf 139101174472891) (lf 16712016041) (lf 86871619387416)) (node (lf 368681) (lf 120410416455883) (lf 134706483585203) (lf 13825761358)) (node (lf 3154468903) (lf 1089990970819895442) (lf 3449251) (lf 15369502784)))) (node (node (node (node (lf 1204363) (lf 131955220676686) (lf 1204363) (lf 1204363)) (lf 32439284424723) (lf 1540279456911474710) (lf 3227941)) (node (lf 30238650343447) (lf 136902151184567) (lf 139103053717661) (lf 3408225)) (node (lf 51129237069845) (lf 1499295) (lf 129207784521898) (lf 10469269532)) (node (lf 12282355879) (lf 15906480331) (lf 134706483601589) (lf 113261375242286))) (node (node (node (lf 2885902347) (lf 128657491050586) (lf 2885902347) (lf 2885902347)) (lf 4094074931) (lf 53332287332377) (lf 3408183)) (node (lf 100615582834823) (lf 33539064422427) (lf 1859683) (lf 3162479)) (node (lf 19193389082) (lf 680003) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 58827831877675) (lf 7584096335) (lf 136905641238713) (lf 119858981978166))) (node (node (node (lf 113810124955783) (lf 16241279077) (lf 113810124955783) (lf 113810124955783)) (lf 31339772796967) (lf 990912328639266970) (lf 3506497)) (node (lf 828750302635278484) (lf 68723839311931) (lf 15571108038) (lf 3449251)) (node (lf 123708011454621) (lf 14430101703) (lf 132506990739632) (lf 133051511095326)) (node (lf 7315365933) (lf 120410953392339) (lf 139104597278908) (lf 15369453626))) (node (node (lf 14161191059) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3162451)) (node (lf 50031738707979) (lf 106115557138589) (lf 9150666052578913616040) (lf 100065759117336)) (node (lf 1417379) (lf 129206375243915) (lf 134156727763122) (lf 14631067738)) (node (lf 11879702695) (lf 6241820755) (lf 3383707) (lf 136352327729216)))) (node (node (node (node (lf 1105927) (lf 119861129461846) (lf 1105927) (lf 1105927)) (lf 133602945179827) (lf 14430126278) (lf 3162407)) (node (lf 47830836371475) (lf 136902151184565) (lf 9298167940976811344028) (lf 3539297)) (node (lf 121506840682651) (lf 175926223011896) (lf 68726792233005) (lf 102265050841116)) (node (lf 1384489) (lf 15906480269) (lf 139104664330421) (lf 11677769774))) (node (node (node (lf 11476770955) (lf 138553095848026) (lf 11476770955) (lf 11476770955)) (lf 7852236853) (lf 51133398278171) (lf 3211577)) (node (lf 118209782145171) (lf 1414163272302936090) (lf 827491) (lf 3359091)) (node (lf 10805829783) (lf 1745097) (lf 925743) (lf 100066161770526)) (node (lf 90068884478223274941366282) (lf 794701) (lf 16712007864) (lf 128655075131446))) (node (node (node (lf 7600842271574514024582) (lf 16912449637) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1396146674501730326) (lf 53332555817037) (lf 3195205)) (node (lf 1269787) (lf 68723570860077) (lf 15570878630) (lf 3219847)) (node (lf 319523) (lf 963883583378350214) (lf 1990771) (lf 11678277678)) (node (lf 15906218155) (lf 120410819158163) (lf 3187075) (lf 136351925076026))) (node (node (lf 12013756563) (lf 31339772715033) (lf 139103322218715) (lf 3424599)) (node (lf 120407060603027) (lf 139101174472861) (lf 7315742763) (lf 113259898847256)) (node (lf 1876137) (lf 129207314768011) (lf 66528306159701) (lf 15704809578)) (node (lf 11745452175) (lf 7852499029) (lf 3424537) (lf 14630469699)))) (node (node (node (node (lf 4765048839) (lf 128657222615126) (lf 4765048839) (lf 4765048839)) (lf 133602945163411) (lf 118211594469526) (lf 3326251)) (node (lf 47832447049751) (lf 136902151184537) (lf 1843297) (lf 3309923)) (node (lf 8117414157133615939732) (lf 21475369016) (lf 132507057873069) (lf 117658213859356)) (node (lf 11879653543) (lf 647239) (lf 9298262528114529304756) (lf 133052584837166))) (node (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (lf 16443154611) (lf 1558295504352788506) (lf 3440955)) (node (lf 7895918115861830975622) (lf 12550824107) (lf 1876195) (lf 3539315)) (node (lf 10671546511) (lf 125358554317000) (lf 1648379043382935598) (lf 113260301500446)) (node (lf 129205167055019) (lf 63227757764691) (lf 1711436585663037500) (lf 138550679928886))) (node (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 12416639143) (lf 68725718605901) (lf 3342661)) (node (lf 32437539397643) (lf 68723839311917) (lf 16712081641) (lf 3441021)) (node (lf 1368227) (lf 50033081294923) (lf 1666395641519685682) (lf 12483584058)) (node (lf 12684992653) (lf 133605092909203) (lf 3285391) (lf 117660629778496))) (node (node (lf 10182981059645553156114) (lf 66524816023605) (lf 139103053766861) (lf 3359067)) (node (lf 120407194820755) (lf 1581243) (lf 130307900334283) (lf 10201374744)) (node (lf 1026919682631073954) (lf 1679437) (lf 112434528969722038816768052) (lf 16643981347)) (node (lf 132503030849705) (lf 16443416787) (lf 3490077) (lf 16643981379))))) (node (node (node (node (node (lf 1138823) (lf 13825253454) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 1761367) (lf 3522847)) (node (lf 99516339658901) (lf 94298575369917379513745432) (lf 139103322218701) (lf 3244381)) (node (lf 6862900449933387776138) (lf 1532079) (lf 129758144512170) (lf 136349643374616)) (node (lf 11745435815) (lf 893005) (lf 136905641320629) (lf 102266258800686))) (node (node (node (lf 13355901063) (lf 123159932829786) (lf 13355901063) (lf 13355901063)) (lf 8929061900174174208146) (lf 53332287348761) (lf 3162419)) (node (lf 87421443301511) (lf 1531963) (lf 15101296800) (lf 3244397)) (node (lf 157232243359766) (lf 869298094524989600) (lf 139104396091565) (lf 131951865233436)) (node (lf 15637881001) (lf 113813011087502) (lf 1693419988130267192) (lf 12214362166))) (node (node (node (lf 112161729912970) (lf 15705350250) (lf 112161729912970) (lf 112161729912970)) (lf 16443154581) (lf 990912328639266970) (lf 3375425)) (node (lf 101715094462613) (lf 35738222026805) (lf 15638225063) (lf 3375481)) (node (lf 123708011454623) (lf 14430052551) (lf 132507057856689) (lf 15369224222)) (node (lf 1417261) (lf 102157552558725185994768402) (lf 139104127525053) (lf 119859250413626))) (node (node (node (lf 10134659219) (lf 136355683172466) (lf 10134659219) (lf 10134659219)) (lf 828762948696850582) (lf 53332555702301) (lf 3195211)) (node (lf 50029859659787) (lf 139100906021045) (lf 136905372803273) (lf 10200834072)) (node (lf 434221) (lf 129206509478091) (lf 133605898215603) (lf 14362001443)) (node (lf 166029410254886) (lf 1089990970954113170) (lf 3482023) (lf 128655746220096)))) (node (node (node (node (lf 1335435) (lf 133054732320846) (lf 1335435) (lf 1335435)) (lf 63225878470707) (lf 1540279456911376406) (lf 3260709)) (node (lf 47830836387863) (lf 136901614297257) (lf 139103053652125) (lf 3440993)) (node (lf 51131384569877) (lf 1433759) (lf 1941613) (lf 10940022812)) (node (lf 11745419399) (lf 13758980237) (lf 139104933028053) (lf 117659421818926))) (node (node (node (lf 5033385995) (lf 131956025983066) (lf 5033385995) (lf 5033385995)) (lf 7852171315) (lf 66526963769369) (lf 3424567)) (node (lf 118207768879239) (lf 32439015923739) (lf 13060772240729089523746) (lf 3211631)) (node (lf 19193389078) (lf 811075) (lf 9298240007367613317292) (lf 10603487262)) (node (lf 32438747488267) (lf 794703) (lf 16712106216) (lf 123157516910646))) (node (node (node (lf 113811198697607) (lf 16242221170) (lf 113811198697607) (lf 113811198697607)) (lf 31339772698647) (lf 120410617757850) (lf 3522881)) (node (lf 101165338640532) (lf 33539064504349) (lf 15571108006) (lf 3506553)) (node (lf 123708011454617) (lf 118211393151111) (lf 16175169712) (lf 136350046027806)) (node (lf 11879686315) (lf 133605092925651) (lf 139104060407996) (lf 128655343566906))) (node (node (lf 10403111059) (lf 35737953558569) (lf 105181121531399715324264476) (lf 3342675)) (node (lf 85231410240267290920763402) (lf 139101174472885) (lf 1925227) (lf 102264782405656)) (node (lf 1482915) (lf 129207314800843) (lf 133605831098546) (lf 15033720928)) (node (lf 97318524477583) (lf 7852433491) (lf 3178773) (lf 138551351017536)))) (node (node (node (node (lf 319495) (lf 123159664394326) (lf 319495) (lf 319495)) (lf 133603213615283) (lf 118211594469526) (lf 3211559)) (node (lf 47832446984211) (lf 136901614280857) (lf 9298167940976811278492) (lf 3162467)) (node (lf 103914386186389) (lf 175926223011896) (lf 110016382146554406048989228) (lf 105563585773596)) (node (lf 3825541159) (lf 1062970472097464460) (lf 9298276040563618513108) (lf 15369355310))) (node (node (node (lf 13624254603) (lf 15033213024) (lf 13624254603) (lf 13624254603)) (lf 12416622771) (lf 1558296054712647754) (lf 3277113)) (node (lf 118208171532423) (lf 1414162721943142426) (lf 860261) (lf 3391859)) (node (lf 10805829775) (lf 1876169) (lf 876623) (lf 102265185058846)) (node (lf 129204361732267) (lf 925793) (lf 2072701) (lf 131953610063926))) (node (node (node (lf 1204243) (lf 16913309820) (lf 1204243) (lf 1204243)) (lf 1396146124410372118) (lf 68725987057755) (lf 3227973)) (node (lf 32437673631771) (lf 68723570860061) (lf 15168225446) (lf 3375485)) (node (lf 352291) (lf 15638012103) (lf 64329148424243) (lf 12214255651)) (node (lf 12685025453) (lf 133604958691475) (lf 3195139) (lf 138550948364346))) (node (node (lf 14161240211) (lf 66524279136297) (lf 123709890977949) (lf 3490135)) (node (lf 120407060603019) (lf 139100905971869) (lf 59930564976683) (lf 117657945423896)) (node (lf 1482925) (lf 981897982156300426) (lf 68727329415253) (lf 16107044899)) (node (lf 11745419407) (lf 6241820693) (lf 3490073) (lf 15033172035)))) (node (node (node (node (lf 10134610055) (lf 131955757547606) (lf 10134610055) (lf 10134610055)) (lf 133603213598867) (lf 53332287348821) (lf 3359023)) (node (lf 47832446984199) (lf 136901614182553) (lf 6510321753) (lf 3342691)) (node (lf 8117414157133615939724) (lf 12953559225) (lf 139104127639757) (lf 119857237147676)) (node (lf 12416524455) (lf 113813078204559) (lf 9298276040562678857908) (lf 136351119769646))) (node (node (node (lf 11476885643) (lf 133055940280416) (lf 11476885643) (lf 11476885643)) (lf 12685090997) (lf 121510733439179) (lf 3473723)) (node (lf 7896026202252887867526) (lf 12550824091) (lf 1908965) (lf 3277173)) (node (lf 720663361889681550) (lf 1630279) (lf 1974385) (lf 117658348077086)) (node (lf 129204361715851) (lf 63228026200147) (lf 1711436585662906428) (lf 105565599039546))) (node (node (node (lf 3422740499) (lf 138554169589866) (lf 3422740499) (lf 3422740499)) (lf 12282388647) (lf 68725718605853) (lf 3162439)) (node (lf 50031738724379) (lf 68723839311901) (lf 16175145161) (lf 3539325)) (node (lf 1400995) (lf 58829979639883) (lf 1666395090623021106) (lf 12885426211)) (node (lf 15906349229) (lf 133605361344659) (lf 3293443) (lf 119859653066816))) (node (node (lf 86321931657363) (lf 35737953443865) (lf 121510733389981) (lf 3391835)) (node (lf 102815008776331) (lf 1581239) (lf 130307900334251) (lf 15369175064)) (node (lf 1368103) (lf 630859) (lf 112434676543674628493180980) (lf 16644333688)) (node (lf 132504104607919) (lf 14295916693) (lf 3359007) (lf 16912449603))))) (node (node (node (node (node (lf 1204359) (lf 15369617486) (lf 1204359) (lf 1204359)) (lf 32439284441139) (lf 48934106587159) (lf 3178789)) (node (lf 117108525703317) (lf 94300641436780481642561560) (lf 123709890863261) (lf 3318163)) (node (lf 8043618172539877081226) (lf 1532063) (lf 1062978719843958954) (lf 138548666662936)) (node (lf 12282306727) (lf 7315628109) (lf 139104664576213) (lf 105564793733166))) (node (node (node (lf 13356032135) (lf 14630559834) (lf 13356032135) (lf 13356032135)) (lf 8929061901273685835922) (lf 66526426882073) (lf 3277107)) (node (lf 100615985504407) (lf 33539064487979) (lf 1843360) (lf 3309933)) (node (lf 157232243359766) (lf 581699) (lf 132507057627309) (lf 133051376877596)) (node (lf 1400875) (lf 6510207053) (lf 1693419988130136120) (lf 113261912113206))) (node (node (node (lf 113810124955787) (lf 16107044965) (lf 113810124955787) (lf 113810124955787)) (lf 9002857885867424759956) (lf 120960977617050) (lf 3408193)) (node (lf 828750302635278484) (lf 35738222026797) (lf 15637995687) (lf 3408249)) (node (lf 106113677893785) (lf 118210990497927) (lf 16175169768) (lf 128653464518686)) (node (lf 4094009387) (lf 102158438002440724053245970) (lf 139104597410012) (lf 123157785346106))) (node (node (node (lf 10403094675) (lf 138554706460786) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 68725987057693) (lf 3244363)) (node (lf 50031738740763) (lf 139100906021037) (lf 136905372803241) (lf 10939990040)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 134156727894226) (lf 14362632278)) (node (lf 97318524510375) (lf 1744981) (lf 3514795) (lf 131954281152576)))) (node (node (node (node (lf 1335443) (lf 136353267253326) (lf 1335443) (lf 1335443)) (lf 92487031301390908245950482) (lf 1540278906820018198) (lf 3309861)) (node (lf 47832447000599) (lf 136901614297241) (lf 9298167940976811344076) (lf 3490145)) (node (lf 10478164998020038606868) (lf 864793395251757214) (lf 68726792478765) (lf 95667980976156)) (node (lf 12282290311) (lf 15906611405) (lf 139104933028021) (lf 119858445107246))) (node (node (node (lf 5033517067) (lf 133055537627226) (lf 5033517067) (lf 5033517067)) (lf 4094107701) (lf 12691900403601495457816) (lf 3506487)) (node (lf 118209782161559) (lf 1414163272303001642) (lf 16309379299) (lf 3285391)) (node (lf 157232243359766) (lf 1459221260487196738) (lf 925803) (lf 10940039198)) (node (lf 58827831894059) (lf 925775) (lf 136905574121656) (lf 12214640694))) (node (node (node (lf 113811198828687) (lf 16643981413) (lf 113811198828687) (lf 113811198828687)) (lf 1396146674501828646) (lf 1810525) (lf 3547567)) (node (lf 101165808427158) (lf 68723570860085) (lf 127558517047462) (lf 3539321)) (node (lf 864779649745649816) (lf 13893165191) (lf 16175136944) (lf 138549069316126)) (node (lf 12684992683) (lf 118211795902611) (lf 1139544861982818492) (lf 131953878499386))) (node (node (lf 12013723795) (lf 35737953558553) (lf 123709890978005) (lf 3359063)) (node (lf 87421711769747) (lf 106115557073053) (lf 7315742819) (lf 105563317338136)) (node (lf 1417385) (lf 120410416439435) (lf 2007157) (lf 1876131)) (node (lf 11879702671) (lf 6241853525) (lf 3277077) (lf 13825065027)))) (node (node (node (node (lf 2617434119) (lf 14362124374) (lf 2617434119) (lf 2617434119)) (lf 133602810945683) (lf 14430126230) (lf 3309863)) (node (lf 30238650327047) (lf 106115288604825) (lf 9298154428528259072156) (lf 3195235)) (node (lf 6936696433977169445004) (lf 175926223011896) (lf 139104396091627) (lf 10469531676)) (node (lf 7046766631) (lf 1695823) (lf 9298276040563618513076) (lf 128654538260526))) (node (node (node (lf 10403045515) (lf 15369764960) (lf 10403045515) (lf 10403045515)) (lf 12685058227) (lf 1558296054712647706) (lf 3359035)) (node (lf 118209782145159) (lf 12685107355) (lf 893029) (lf 3424627)) (node (lf 87421577519247) (lf 1745101) (lf 876591) (lf 105563719991326)) (node (lf 129205167038635) (lf 1728595) (lf 68727329235005) (lf 133053121708086))) (node (node (node (lf 1812111379) (lf 131957099724906) (lf 1812111379) (lf 1812111379)) (lf 12416639155) (lf 53332555816989) (lf 3260741)) (node (lf 50029859676187) (lf 68723839311925) (lf 1908841) (lf 3391869)) (node (lf 417827) (lf 15570903238) (lf 1666395641519816786) (lf 12215148598)) (node (lf 11879686285) (lf 133605361377491) (lf 3227907) (lf 12885450816))) (node (node (lf 14161436819) (lf 66524279136281) (lf 139103053766869) (lf 3539287)) (node (lf 120409073885339) (lf 139100905906333) (lf 7181459499) (lf 119856968712216)) (node (lf 1876141) (lf 1053955576194228362) (lf 68727329415221) (lf 16107462768)) (node (lf 792729753094504590) (lf 7852433429) (lf 3244315) (lf 15704342595)))) (node (node (node (node (lf 11208351879) (lf 133055269191766) (lf 11208351879) (lf 11208351879)) (lf 6863008549520194945170) (lf 66526426882133) (lf 3440943)) (node (lf 87421443301523) (lf 7084382990303170461848) (lf 193520556802136) (lf 3211625)) (node (lf 8117414155484147122316) (lf 12953526449) (lf 139104127639725) (lf 123155772080156)) (node (lf 15637749927) (lf 13893189830) (lf 2039929) (lf 138550143057966))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (lf 12416622741) (lf 121510733373595) (lf 3506491)) (node (lf 7896026205551422750854) (lf 102816351084699) (lf 1941733) (lf 3309941)) (node (lf 88521357631641) (lf 1468216364241534982) (lf 7584194665) (lf 119857371365406)) (node (lf 129205167022219) (lf 63228026216531) (lf 1711436585126035516) (lf 12482797626))) (node (node (node (lf 5570224147) (lf 133057014022256) (lf 5570224147) (lf 5570224147)) (lf 12282388631) (lf 68725987057749) (lf 3211591)) (node (lf 32437673615379) (lf 68723570810909) (lf 16175145129) (lf 3383707)) (node (lf 1466531) (lf 50033081278475) (lf 134706483716307) (lf 12886237248)) (node (lf 15906218125) (lf 981902380739747986) (lf 3326211) (lf 123158187999296))) (node (node (lf 117108257235091) (lf 66524816023593) (lf 139103053766813) (lf 3440987)) (node (lf 120407194820747) (lf 1581231) (lf 130307900137643) (lf 128653061865496)) (node (lf 30239724216359) (lf 6241755211) (lf 112434676557187076642734132) (lf 16912449571)) (node (lf 132504104607917) (lf 16443482325) (lf 3408159) (lf 117661569302606))))) (node (node (node (node (node (lf 1335431) (lf 128656685744206) (lf 1335431) (lf 1335431)) (lf 63225878454323) (lf 1540279456911474758) (lf 3195173)) (node (lf 1237015) (lf 136901614297269) (lf 139103322218653) (lf 3375457)) (node (lf 1286173) (lf 1499311) (lf 129758144315562) (lf 86871887822876)) (node (lf 11342766215) (lf 14832738507) (lf 139104664576181) (lf 11677491246))) (node (node (node (lf 1138699) (lf 15369715802) (lf 1138699) (lf 1138699)) (lf 1482805) (lf 66526963769429) (lf 3359031)) (node (lf 118208171548823) (lf 33539064487963) (lf 15101296800) (lf 3342701)) (node (lf 157232243359766) (lf 614467) (lf 8855504637150434525356) (lf 136349911810076)) (node (lf 32438747504683) (lf 7583948877) (lf 1693419987324829752) (lf 117659958689846))) (node (node (node (lf 113811198697611) (lf 16108003440) (lf 113811198697611) (lf 113811198697611)) (lf 1499191) (lf 120960977551514) (lf 3440961)) (node (lf 87971199107220) (lf 35738222026781) (lf 15235342503) (lf 3424633)) (node (lf 123705863938201) (lf 13490512007) (lf 132506990739632) (lf 131951999451166)) (node (lf 7315234859) (lf 102158438020455122562727954) (lf 139104597409980) (lf 12483076154))) (node (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 35737953558581) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 50031738707987) (lf 139100906021021) (lf 132506789159081) (lf 95667712540696)) (node (lf 1384611) (lf 120410282221707) (lf 134156727894194) (lf 14630469667)) (node (lf 11879702699) (lf 5973385299) (lf 3547567) (lf 133053792796736)))) (node (node (node (node (lf 89070240874630) (lf 138552290541646) (lf 89070240874630) (lf 89070240874630)) (lf 92487031319405306755432466) (lf 118211661586583) (lf 3326245)) (node (lf 30238650327059) (lf 106115288703129) (lf 8265136760400524181660) (lf 3514795)) (node (lf 1279072875734867994) (lf 1581121) (lf 68727060930637) (lf 100066027552796)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 136905641074869) (lf 123156980039726))) (node (node (node (lf 10403029131) (lf 136354072559706) (lf 10403029131) (lf 10403029131)) (lf 7852204085) (lf 1794139) (lf 3522871)) (node (lf 118208171532435) (lf 1414163272303001626) (lf 1089999767986790562) (lf 3309935)) (node (lf 10805829787) (lf 1679561) (lf 925775) (lf 95668115193886)) (node (lf 58827831861259) (lf 7584096333) (lf 16712106168) (lf 15369420854))) (node (node (node (lf 783713206178758790) (lf 16644874360) (lf 783713206178758790) (lf 783713206178758790)) (lf 1396146674501828630) (lf 53332555817045) (lf 3178821)) (node (lf 101165808427156) (lf 33539064438813) (lf 127558517047462) (lf 3187075)) (node (lf 1008911880453079192) (lf 14430036103) (lf 132506990739632) (lf 11677319203)) (node (lf 11611234445) (lf 133605361361107) (lf 3162371) (lf 133053390143546))) (node (node (lf 14161207443) (lf 66524816023607) (lf 123709890977997) (lf 3408215)) (node (lf 120407194837147) (lf 139101174472877) (lf 7315742795) (lf 10201096216)) (node (lf 1482921) (lf 129206509461643) (lf 68727597867123) (lf 15704342563)) (node (lf 11745452199) (lf 7852466261) (lf 3375385) (lf 14362001475)))) (node (node (node (node (lf 4764917767) (lf 15369683030) (lf 4764917767) (lf 4764917767)) (lf 133603213631667) (lf 14430027926) (lf 3309867)) (node (lf 47830836371463) (lf 136902151184553) (lf 9298167940976408625308) (lf 3228003)) (node (lf 8117288054694580748428) (lf 21475369020) (lf 132507057873101) (lf 113260167282716)) (node (lf 7046897705) (lf 647243) (lf 9150688575524852891828) (lf 131953073193006))) (node (node (node (lf 11476787339) (lf 128657893703776) (lf 11476787339) (lf 11476787339)) (lf 12148170901) (lf 1558296054712582170) (lf 3391803)) (node (lf 6715326495144419672198) (lf 103916399648939) (lf 958565) (lf 3506547)) (node (lf 10671579279) (lf 1876181) (lf 647215) (lf 10603749406)) (node (lf 129204227498123) (lf 50033618231379) (lf 1711436585663037532) (lf 136351656640566))) (node (node (node (lf 3422724115) (lf 133056611369066) (lf 3422724115) (lf 3422724115)) (lf 101717107957927) (lf 68725718605909) (lf 3293509)) (node (lf 32437539397651) (lf 35738221912093) (lf 1621357445551783976) (lf 3416479)) (node (lf 811043) (lf 1663051) (lf 1666395641519816754) (lf 12482723875)) (node (lf 15906250925) (lf 120410953375891) (lf 3260675) (lf 113262583201856))) (node (node (lf 7748434236364146507923) (lf 35737953542169) (lf 121510733455517) (lf 3293529)) (node (lf 102815008776339) (lf 7084401006900703232156) (lf 7181262891) (lf 123155503644696)) (node (lf 1876149) (lf 1053962173263995018) (lf 68727597867093) (lf 16241680498)) (node (lf 132503030849709) (lf 14832804051) (lf 3391773) (lf 16107044931)))) (node (node (node (node (lf 13355835527) (lf 136353804124246) (lf 13355835527) (lf 13355835527)) (lf 8929061901273753084066) (lf 48934106603545) (lf 3457327)) (node (lf 100615582834835) (lf 9150449853405433594008) (lf 1843420) (lf 3309929)) (node (lf 8117414157133615890572) (lf 12953526433) (lf 130307900154029) (lf 15369207836)) (node (lf 12416589993) (lf 13893189774) (lf 66528305946681) (lf 102266795671606))) (node (node (node (lf 13624500363) (lf 138553498501216) (lf 13624500363) (lf 13624500363)) (lf 16443187381) (lf 120410684874907) (lf 3522875)) (node (lf 1253401) (lf 846779546229620890) (lf 2007269) (lf 3342709)) (node (lf 123705863954589) (lf 118211393167559) (lf 925805) (lf 123155906297886)) (node (lf 6862972516324592599178) (lf 50033618214931) (lf 139104664527069) (lf 113262180548666))) (node (node (node (lf 5570256915) (lf 136355548954736) (lf 5570256915) (lf 5570256915)) (lf 100617327796375) (lf 53332555767837) (lf 3342663)) (node (lf 50029859659795) (lf 68723570745373) (lf 16712016073) (lf 85772107743256)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 134706483716275) (lf 13825064995)) (node (lf 1433647) (lf 1089988771796639890) (lf 3350935) (lf 12885729344))) (node (node (lf 99516339626131) (lf 66524816023577) (lf 139103322218709) (lf 3490139)) (node (lf 120409073868947) (lf 1581215) (lf 129207851638955) (lf 131951596797976)) (node (lf 30239724199943) (lf 7315497035) (lf 139104933028083) (lf 16912769148)) (node (lf 132504104607913) (lf 16443416725) (lf 3440927) (lf 119860592590926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ea434c3d50821 0x21ae32185fb8dba 0x1b2430e486d824e 0x21be01b839e8c3b) (w 0xc5a438c6dd0c85 0x10ac37f487390d6 0x49a43ac85f1072 0xdc027487781ca)) (q (w 0x192e2f3864a90f3 0x1794324487b8632 0x1b1a43ec6010632 0x2206323887f8d92) (w 0xe82441c3190b46 0x3943e248858036 0x222625684c8910f 0x1a2a30dc6dd0c35))) (q (q (w 0x2236363888b8d92 0x1b0a447c5fb0d0d 0x1b7431a48918dba 0x1d1a44ac6871127) (w 0x191c18c48978766 0x226e36385e11133 0x1b24323489d8b4a 0x22464488626913f)) (q (w 0xe72450c36b0881 0xd241ce48a38676 0x229e0ce84e8914b 0xe7a454c0390741) (w 0x179c30148ab806a 0x22b61d9883c8c07 0xe82457c3b31055 0x115439148b1803a)))) (q (q (q (w 0x26443b48b39056 0x22de1638722916b 0x101a45cc33b0741 0x6e439948bb8676) (w 0xecc3e641b98e5e 0x1f9245fc7c5117b 0x2ac20b48c18766 0x231607281289187)) (q (w 0x231e0ae821b001d 0x1814311c6cf0c45 0x932106c165041a 0xb2418948c984de) (w 0x233611f859a9197 0x872467c0890255 0x7442e348d18466 0x224c32148d3839a))) (q (q (w 0x235e18a82ad11ab 0x51c3ee48d98592 0x11c43f548db828a 0x151246ec7db0fba) (w 0x52c25148df8a2a 0x1a0c360865291c3 0x119e23388e3865a 0x15a2472c1890995)) (q (w 0x21ac09548e78afe 0x1cba475c31711d3 0x1cfa476c2ff05fa 0x1d9400748ef828e) (w 0x23ce2f486d291e3 0x1924346c68f0d19 0x17862f0862a91eb 0x23de36a86d70c89))))) (q (q (q (q (w 0x1b7433c48f9862e 0x18f247ec68711f7 0x1b5c31b48ff8bca 0x19fa480c5fd0c6f) (w 0x1da400748ff91fe 0x240e47d86d28ed3 0x3a3aec75d001d 0x1d64007476b8ed6)) (q (w 0x120c23f83388eb3 0x11e41b08446920b 0x178e2f1861e920f 0x12f425f82f70b8d) (w 0x3a30fc17502ee 0x189a3b6c3390eda 0x22042d246278dba 0x242e31386429213))) (q (q (w 0x18b2486c203055d 0x1804128890f8bca 0x12f425f85c49223 0x245636486709227) (w 0x246620589178bfe 0x1b0c48dc6dd0cd9 0x247e2f085fe923b 0x18823aac755001d)) (q (w 0x9bc40f46218bce 0xce2490c7d90f4e 0x10843db492388f2 0x1a1a492c7ab0f4e) (w 0x1b5c36a49279236 0x17962f286009253 0x20f2336c8710cd9 0x24ae3d587dd04de)))) (q (q (q (w 0x59431886d10c0d 0x49648c8124925b 0x182c10785d90c49 0x205c3b281788bb3) (w 0x24be327832c8ecb 0x24c625e84bf0b8d 0x1dfe429877f02f1 0x24ce3a3852f0e71)) (q (w 0x1f5a49ac53109ad 0x24e63f289378a5e 0x177e0b285df0c1d 0x16ba307c06f0889) (w 0x12fc2b3493b8afe 0x23d418b493d8972 0x1f5c022875c927f 0x250e038800e9283))) (q (q (w 0xabc4a2c6370c51 0x15fc2b3494784a6 0x252e25685029293 0x19ea4a6c0f9001d) (w 0x2546337894f8dae 0x127a4a9c91f0245 0x13644304955920a 0x25661a483a092af)) (q (w 0x16aa4adc6030245 0x136440d495d8afe 0x2586290854a92bf 0x60c4b1c4dd09a1) (w 0x259e26c879692cb 0x18aa4b4c0470741 0xe4027461d8c3a 0x4aa315c3a1073a)))))) (q (q (q (q (q (w 0x1cbc3c589199232 0x25b61b6844092d7 0x25be3a3852d0e89 0x25c639c85330e89) (w 0x25ce16482c70e51 0x25d639282c70f9d 0x25de38682db0f39 0x1e144bcc5370fad)) (q (w 0x25f643e812a92f7 0x3a4bfc751001d 0x12fc2b247618ec2 0x147c28249818972) (w 0x15324c1c3630366 0x16b24c2c199033a 0x1e5a4c3c4bb097e 0x1e524c4c8550a6a))) (q (q (w 0x26264c485310a5a 0x262e3c584210f35 0x1e3c4c6c535106d 0x20fc22d8822931f) (w 0x136c1aa49918e3a 0x7340ed85069327 0x265e1a683a0932b 0x266616981ad0561)) (q (w 0xa7e150816f053d 0x1ad2150c6430631 0x266e31c86b58d92 0x190c4cec6dd0d61) (w 0x152a4d0c557133f 0x67c10049a38a16 0x269e47b8314934b 0xf2419c49a98b76)))) (q (q (q (w 0x26b636b86289357 0x23cc35849af8d66 0x23ce1d9881a8d63 0x14a24d8c8930d85) (w 0x8c1d049b3897a 0x26de3218314936b 0x9324dcc8d5055d 0x1b3c2e7461d8c3a)) (q (w 0x59400086051377 0x26fe26a85a2937b 0x16924e0c5710b49 0x15bc3a549c38856) (w 0x1ace36b86b2938b 0x48a4e3c50b0a89 0x190c18b41238bca 0x216413787e29393))) (q (q (w 0x27164e2874c9397 0x173e2e885cf0001 0x15622e8c36d073d 0x22442d349cd8ade) (w 0xb2418b49cf84a2 0x274e47c85ba93a3 0x1c0a4eac3f7092d 0xac24ebc26d04de)) (q (w 0x276e18a89d991aa 0x27763e881ad0f35 0x277e3c0826f0f09 0x270a2f3c5e70c7d) (w 0x224c369463f84ea 0xec01e85089387 0x278e1b583a293c3 0x14224f2c3ad1071))))) (q (q (q (q (w 0xc624f3c0370072 0xecc40449e984de 0x27b628a850293d7 0x27be2b682c10b91) (w 0x1cd24f8c5150b89 0x82c2ad49f384de 0x248e23a892293eb 0x93a4fbc9eb1001)) (q (w 0x93a4fcc3151216 0x27ee044895392a6 0x15b42e449fd84ea 0x251415649ff889a) (w 0x172c12085c4928b 0x280e10582ae9403 0x1512502c3f907bd 0x227c18a4a0789b6))) (q (q (w 0x28261d9885c913f 0x19a2505c3fd0b95 0x283632786698d9e 0x203a330c6cf0cc1) (w 0x25344174a0f8ade 0x124026897e929b 0x284e1b5844a9423 0x1fa250ac4d50999)) (q (w 0xfdc24f4a1784ea 0x1f9250dc3391433 0xf542254a1d875a 0x28861a483a2943f) (w 0x1102511c46f0671 0xb4c3894a2588de 0x840128418944f 0x28ae026839e9453)))) (q (q (q (w 0x25063eb80491281 0xbda516c3610671 0x4fc2514a2f83a6 0x26b64d6867a9463) (w 0xce2519c3870889 0x8fc2cc4a3587ee 0x288a51bc5ab0b62 0x10942d24a2388da)) (q (w 0x28ee09884a49473 0x16f2372c6e5001d 0x193a2f4c5e90da6 0x26ee19680011376) (w 0x82610282091379 0x28da0b3c167001d 0x20aa51ec5ab097e 0xb042e54a3f875a))) (q (q (w 0x290e2f382ae9483 0x29163c0826d0dcd 0x124a49fc93f0939 0x1052248c491066a) (w 0xeb43cb449387aa 0x29261fe8564948f 0xc5a525c3cf088a 0xdac1ce49b99372)) (q (w 0x1272527c789149b 0x68c2d74a518846 0x17243ce4a538b56 0x17662ec816494ab) (w 0x49c52bc88f0939 0x28ce519844a94b3 0x17f252dc08b024d 0x24040944a5d8dae))))))) (q (q (q (q (q (q (w 0x298616482af14bf 0xd661ac835d1375 0xac21aec4ad0ac9 0x34c52d8a639202) (w 0x110401e837494cb 0x247c0954375888a 0xc52534c24f14cf 0x242418a4a6b85b6)) (q (w 0x14a61c685289213 0x17a621985e90cf1 0x1682536c40f0801 0x151a537c4d50ada) (w 0x13642a64a7183fe 0x297652e867a94e7 0x29d6072843710ee 0x14a253bc27f0631))) (q (q (w 0x14a62a6854503ae 0xdca53cc0d3024d 0x106253dc3390792 0x114c21b4a7d8692) (w 0xe8400e862a94ff 0x22ae01e88aa9503 0x10d447ec8fd0939 0x155434786b69507)) (q (w 0x19043334a858cfe 0x2a1e000835f0bba 0x13a2544c51b0a01 0x16242c081790a32) (w 0x243e48786729517 0xeac3c74a8d849e 0x2a4604280c4951f 0x127248fc91f049d)))) (q (q (q (w 0x4aa338c6711116 0x2a4e204888b922e 0x132a54ac0990249 0x2a660c28a9789ba) (w 0x1c3232cc6590659 0x16e422d82c1023a 0x1a2424e4a9b8b6e 0x16dc54ec6d50dae)) (q (w 0xb9c3864a9f88a6 0x114c22a879d1543 0x29562298a551547 0x15b42c28a9f0f39) (w 0x29562268a54953f 0x5e42958187152d 0x132401284ca954b 0x1614552816d1516))) (q (q (w 0xcd425685650b12 0x2aa624f878e954f 0x16f2555c0ad0dcd 0xb2418a8aad91ee) (w 0x1a3c300812a955f 0x2ac60a584a48c03 0x2ace3c282c90f05 0x19ca55ac3b30f2d)) (q (w 0x6f446346738d1e 0x2ae61fe849e956f 0x2aee10e8009037d 0x1cba55ec1410949) (w 0x262c5544abf860a 0x1a443258a6a9583 0x18be326862e9587 0x193620880230829))))) (q (q (q (q (w 0x2b161cf801f0739 0x1cbc47683051565 0x2ace17d8ab2958f 0x2aa2521c0e51485) (w 0x2a7e56083fd153e 0x1b1a560c2d3055d 0x2a6410e489f913e 0x74455b852b02f2)) (q (w 0x94c3c04ac9895a 0x132c12f818e9597 0x2b2a12fc4ad1516 0x1374265825d02f6) (w 0x18a412f816d0a56 0xf454d86d50dae 0x3c56485090066 0x142c20a808700da))) (q (q (w 0x1d443c98aa7066a 0xff41ff85890ada 0x16143ce856b0406 0x1e3454f84ad0aca) (w 0x15942c083fd0a16 0xf44a1425f895a 0xff412f8a4b0882 0x12b455385650ad6)) (q (w 0x4a212fc7930ea2 0x2adc0df46d5911e 0x2adc55d4943806e 0x13242658025030a) (w 0x8e40bc859b09c2 0x12b42b2856b0a12 0xce41c4851b0a3e 0x97e3c9875104be)))) (q (q (q (w 0x2a2e3cb83b30f1d 0x127a54dc099024d 0x2a9e19c8a9f871a 0xcb434986cf0c9d) (w 0x2aee1ab85e88c9f 0x15ec32b86850d79 0x24542044ac9865a 0x16c2566c68b1597)) (q (w 0x2b3e27084cb0336 0x132a568c1bf0a11 0x159a569c4e1030a 0xcb256ac5830422) (w 0x1a1c24e46538ca6 0x23f647e843295af 0x2b66265802506a1 0xd342694adb8992))) (q (q (w 0x250e4a1839e95bb 0x229e26488a709a5 0x1e4c55a8aa70f1d 0x2ad43c7825f1432) (w 0x2a9e26c85aa9433 0x3c1b789430a11 0x22c42694943895a 0x12b44a18adf869a)) (q (w 0x2b461b98ad09287 0xc1a8818f09a5 0x5e4108821315a2 0x2b462568adb09ba) (w 0x2b4428c87511285 0xf3c1e583f90ace 0x146428b833907a6 0x97c3c987511432)))))) (q (q (q (q (q (w 0x52c373425f895a 0x250e3c089df04ea 0x171250cc0e5158d 0xd5c2834ad18afe) (w 0x2b8e535878495c3 0x2b963c180e50565 0x10da512c3651449 0x195c1964ae781ca)) (q (w 0x15ac11c859a8caf 0x277c18a4ae98aca 0x2bb618b878495d7 0x39406a8aa10f05) (w 0x2836506832c9543 0x2bbe3c183010f01 0x1e0a578c68f0cfd 0x21c433c4abf957e))) (q (q (w 0x21c604c824e8cf3 0x80c0d282b915c9 0x2bae575878495cb 0x2b943c18ac70559) (w 0x2b9610181a50572 0x2afe06a80db157d 0xaba23ac4750b89 0x2256072849d112a)) (q (w 0xdca561cac30939 0x2bce2818501007e 0x1e144ef827f1555 0x161423f85c49557) (w 0x114c2e2879c95eb 0x2643c04af7889a 0x2bee23688a095f3 0x6fa57ec4d50a8d)))) (q (q (q (w 0x159257fc2b7039a 0xe1c24f4ab99572 0x1e4c55c83391603 0x2ae612f84ad0a02) (w 0x34415e82b30f05 0x2c0e10181a51496 0x2b6c4c584d50b41 0x18e45814b058f36)) (q (w 0x193458286c70d92 0x1d445258071001e 0x15942c0856b0ada 0x1e3c19a803f06e6) (w 0x16ec50c8a7e8d8f 0x1b7434786d30cfe 0x2b943c186350c7a 0x104231ac4530572))) (q (q (w 0x18d43c6467f8692 0x16143ce86c706d6 0x15942b5856d1296 0x97c256850106ae) (w 0x1e72363cab90f1e 0xe1c3c685cb0c6a 0x1e3c363833906ca 0x15942b687931572)) (q (w 0x140401f8aff06ae 0x97c4a584ad0ad6 0x13642a246358ea2 0x1b5c2fe81288d8f) (w 0x1b7621a867b8cf6 0x9b418c475181aa 0x2ae6237849e9433 0x63a111c15d0445))))) (q (q (q (q (w 0x12fc2c9418f82b2 0x165e25f85968b27 0x12ba2ccc4bf0b31 0x57411044af82be) (w 0x6fe0ad81be8443 0x8920e0c15b0381 0x12fc2ca422582ba 0x87e0ae821e8b2b)) (q (w 0x233210ec15d0439 0x12fc2cd48cd897e 0x149e25e85268b37 0x14aa274c4bb09d1) (w 0x574468452b897a 0x28460228a1091a3 0x6c2572c15d15fd 0x12cc26b41b182a6))) (q (q (w 0x15ee25b857a89af 0x15f21afc32706bd 0x12dc2bc457d896e 0x83e0aa820e8af3) (w 0xf1a289c4b50a25 0xca41e143c78652 0xf1619483c48787 0xcf20c0c1510301)) (q (w 0x55c255433d864a 0x24d625989348957 0x253257fc3411325 0x554106494d8ef6) (w 0x2a1e1938a86841b 0x2a921acc32706b1 0x176c0004aa5800e 0x17762ee80008bb7)))) (q (q (q (w 0x22e9c5d30001 0x175c00045d58baa 0x175e30281648003 0x592302c60702c9) (w 0x182c0b246078c12 0x59630681648c13 0xcb2305c6510659 0x1aac29c432d8caa)) (q (w 0x194635785388c1b 0x17da29cc6a90a71 0x1b242f845f78dae 0x17ce34785f28be3) (w 0x1a4a2fcc68f0bf1 0x1b3c32d46558d9e 0x184636786108cb7 0x1a5229cc6cf0a71))) (q (q (w 0x1b44331468f8da2 0x174e36885d28cc7 0x182a302c6d10c09 0x1b0434b460b8da2) (w 0x175636085d48d27 0x194a303c6c10c0d 0x1ab400046538d82 0x182635686088003)) (q (w 0x19da196c6ad0659 0x1a142ed46778d0a 0x195e34286568bb7 0x177230cc6410c31) (w 0x56400745dd8c82 0x5ae0b5800e82b3 0x3a0afc15f001d 0x574007415b82b6)))))))) (q (q (q (q (q (q (q (w 0x5a60b4800e82bb 0x3a320c72d001d 0x1dd400746858eee 0x1a5e385800e8d2b) (w 0x3a354c77b001d 0x1c0bc400f8ee2 0x2e0058178800f 0x12aa006c00d02f1)) (q (w 0x12ba0bcc4b10656 0x12f455244ab8972 0x1aae3258316895f 0x872356c1fd037d) (w 0x2c0450d46af831a 0x14043c986350d83 0xf72364c25f095a 0x1b3e03a815d069e))) (q (q (w 0x2b02368c637055d 0x1c0ae46d781b6 0xb1c18a470b8016 0xf7403a85668e5b) (w 0x1dd61c6854a8ee3 0x127a3bbc08914d1 0xc24397477b8906 0x2a9616482ae9437)) (q (w 0x2b062d2891d0811 0xb1c581c0d3055d 0x2c1e095872e960b 0x93a368c6d10bf9) (w 0x35454d4b098c5e 0x29261fb8a489617 0x2c362b383f90ad5 0x1cba587c09914d1)))) (q (q (q (w 0xe41bb4b118252 0x2c561d0839d1627 0x26242948b178982 0x1e543c985330f12) (w 0x2c6e33f87889633 0x11b423f8b191491 0x2c7629987949633 0x15142a681d71365)) (q (w 0xce458c849e9367 0x149a58cc6c90f26 0x177258fc5c903b6 0x2c8609580970122) (w 0x10da591c2d90bbd 0x116c06d85bd1206 0x16045534b2585a6 0x25dc3558680964f))) (q (q (w 0xc8455f8785086e 0x1c341d687970a96 0x16cc226838d090a 0x2ca624f84a506b6) (w 0x2c62595c8f90b79 0x2ca636487951652 0x151426c84c115d1 0x253c21a83b51312)) (q (w 0x2afc39781290bfa 0xe7c1ce870d0266 0x11341c68387090a 0xcd43c984a5093e) (w 0x2c6459487890b66 0x177434d46c98d92 0x22ee1da88ba9653 0x190c596c5fb0251))))) (q (q (q (q (w 0x3941648315165f 0xb2452f82b09663 0x22042d34a5f81ca 0x151426a8b338632) (w 0x2cde32188ca966b 0x2c006800712fd 0x2cee1da85689673 0x5ec2684b3d8406)) (q (w 0x2d0619d8b3f89aa 0x1b243ce877b1631 0x1c3406a8a5a8d93 0x2d0e0a581490dce) (w 0xac2537ca6f0a89 0x19ec21b4b459386 0x2d1e26c85288cf7 0x13642a2850b1655))) (q (q (w 0x17fc2128aca9693 0x23b417d8af89597 0x13740e9820095f3 0x14842a2854b0b96) (w 0x2c405a897e9697 0x1b2455c878c969b 0xd3c20c46c99632 0x155435885b69633)) (q (w 0x2d464818434969f 0x22c21a89510811 0x10d25a9c3bd084a 0x2aac18a4b55957e) (w 0xb4c36985ba9557 0xbe421a878311f6 0x2c6c3c54b57957e 0x2d5c1de8b1b875a)))) (q (q (q (w 0x1e2c555841496af 0x192c47d8b55077a 0x25dc2dd86db0da6 0x15bc3868b570f0a) (w 0x1e643cd844d0f3a 0x12041fb87970d92 0xce423f846d0f1a 0x2345604aab8f26)) (q (w 0x2b1c5a187849583 0x180c36985bb05b6 0xef421a868111f6 0x13045794b43957e) (w 0x24a42db850b0a8a 0x49c29985fd0f2a 0x1e2404381310e5e 0x1e2c33f8411082a))) (q (q (w 0x1e342528abf1686 0x11343cd856f1556 0x1c3423f879d07ee 0x1e4c19c846d0902) (w 0x10d2555c6c90f32 0x1e1455f8a6b0cf2 0x1c343ce83bd063e 0x16bc2528b1b04ca)) (q (w 0xff41fb847f089a 0xce4236878d0902 0x2aac36487990f26 0xce41fe8aa70f2e) (w 0x10d218fcaab0f26 0x1b9c06a8a5b14ba 0x11fe0a1814b0e5e 0x16ea4d1c9a30b79)))))) (q (q (q (q (q (w 0x2aae16980db16a2 0x16ec36b85530869 0x2d0e18f849e9637 0x22c204866d0631) (w 0x1b9c397842504fe 0x5240a3813f0f0a 0x2d4610589528cdb 0x15bc22d82db13a5)) (q (w 0x2d560e8852a93a7 0x2d662808b578a12 0x2b2a5adc9d30f09 0x2342044acb8116) (w 0x2b0613a8ac096bb 0x12a45afc56d0aa9 0x10940458a9296c3 0xc544f785a496c7))) (q (q (w 0x19d448d864b0d86 0x144c32b86a496cb 0x5e25b4c1c916cf 0xe44bf4b299652) (w 0x22ac562897e96d7 0x154c2d2443f887e 0x190c53b4b6d849e 0x2dc6069812896df)) (q (w 0x25fa555c45b1555 0x2ce25b9c0fd01f2 0x17142e4851d0476 0x1e4c2c58a530b5e) (w 0x2dde32f833c96eb 0x2c7c2e24b798bba 0x17125bdc58b163f 0xdac5ac4b7d8b16)))) (q (q (q (w 0x2dfe0688a9a96b3 0x2c6a5c0c3b50829 0x10d258dc45b01b6 0x2d6a5c1c0d508b6) (w 0x14bc3cb854b0642 0x1214482870d0f3a 0x1e245a18793071a 0x2e1636487990f1a)) (q (w 0x165a5c3c2410b95 0x2e1424f4b898482 0x10ca5c2c4a50f36 0x2e242e54a85950a) (w 0xe1c2804b898b8a 0x2ce63c98b389717 0xbd459c84dd0a89 0x148457b85cb0b0e))) (q (q (w 0x2bde22a870d089a 0x2ce4175893f0f09 0x15142a584dd03a6 0x2e3629085c70582) (w 0x172a1e2ca0d0789 0x101a551c44d1546 0x2e3e33e89150732 0x2e3e5c783970865)) (q (w 0x1e025c8c19709ad 0x2e4e18487830416 0x10525c7c3bd171d 0x122c19c4b95814e) (w 0x1c342e58b978912 0x2a863c980d51542 0x10ca5ccc4a90ab5 0x1bc1f04b9b86ae))))) (q (q (q (q (w 0x144a5cec4170822 0x136c26446a38d46 0x271a5d0c343173f 0x271e2d085b709aa) (w 0x155a5d1c3b50869 0xd0c2644ba582f2 0x2ea62568ba0974f 0x1e125d5c3530a89)) (q (w 0x12b45744bad8632 0x2ec62568500975f 0x2ece2d3822f0af5 0x13425dac3cb0ac9) (w 0x2ea43ca4bb7830a 0x2ed62c28bb49773 0x2bb25d9cbb30b41 0x13425ddc2c105e2))) (q (q (w 0x161c2b34bbd8686 0x2ebc45d8888977f 0xcbc19884db1366 0x102c02e83c69177) (w 0x136c444405d880e 0x3bc22343c784be 0xce41e786349783 0x2e442d24bc38f26)) (q (w 0x182c34e8b918b42 0x11a25e3c6c3178b 0xf0a234c6530d06 0x1862ab855500c2) (w 0x1a0e28b83650a01 0x237a5e4c2e90015 0xd945e14bcb89b6 0x22241e384db1762)))) (q (q (q (w 0x2f0e3388406878f 0x104250dca1b13bd 0x2a742dd4bcd8686 0xc5447a849c979f) (w 0x2ebc198863497a3 0x2f3431a4bd38f26 0x186506806097ab 0x111a506c1cd037d)) (q (w 0x18540c04bd786e2 0x744197852a97b3 0x12b45d8850904be 0x134c1a984ca84bf) (w 0x2f7604c812a97b7 0x24fa566cacd0939 0x119424e4bdf858e 0xb041708aea97c3))) (q (q (w 0x2ec41c38af285c3 0xd3c20b4aeb895a 0x2ac050897e97c7 0x111c03983de97cb) (w 0x11bc1b28a2517cf 0xeac5544a25866a 0x2bb617d8aec9553 0x26c12789430949)) (q (w 0x5e401486990bb6 0x155c15682af0782 0x2bb43c0820b0ab2 0x192c31785e7133a) (w 0xb4c2dd86db0da6 0x1e1c22684730e1a 0x1e6c2b7878b0e9e 0x1e6455483ab0f1e))))))) (q (q (q (q (q (q (w 0x2e121e0c4eb0f3a 0x2fa61d5878f072a 0x1c34336c66d0949 0xf043c683bd1556) (w 0x15bc3c583ab0f1e 0xf063cd879d0f32 0x2c725f5c1490945 0x24321e0c7830782)) (q (w 0x2fb6222856901a2 0x142c2de88f715d9 0x2eac1a38985031e 0xb4c25683c717b6) (w 0x1c342268b1d0d92 0x1e3c1e08aa908e6 0x291c3c1879d0756 0x2f4c1da866c97df))) (q (q (w 0x127c24a878b0f36 0xcc45f78bd3865e 0xf041d5878f0d92 0x241ee43c1963a) (w 0x28945f44bef86e6 0x2c741d5878f1686 0xbe44a18ae2944b 0x1b6c32584a50602)) (q (w 0x136c2a2850b0b6e 0x2aa422684730e1a 0x1e642b783ab0f1e 0xf043ce8a250f36) (w 0x2aa433684949287 0x1e2c4a1878d077a 0x1e3c197879b0f32 0x19b651283310756)))) (q (q (q (w 0xd1c4a1c985031d 0xc0425683c717b6 0x2c741d5878f0d92 0x2f4a1e0c66d0782) (w 0x1e3c33686c90662 0x291c58e83c10756 0x136c1a183548783 0xc7c2978797078f)) (q (w 0x1e3c1e08aa908de 0xd0c5ce431f8756 0xe545c2866d8662 0xc7c1d5878f0782) (w 0x28962998bb8863f 0x2b8e19784db1365 0x1b225c0c0871701 0x1e3c1e0831f144a))) (q (q (w 0x271a18fca470756 0x2e221e0c92910fe 0x2f2c52349c78a42 0x2aa448285330f2a) (w 0xeac3c7831f0f26 0x289628a8b34863f 0x11de23d84770671 0x1404284838d16a9)) (q (w 0x2ce0598be29553 0xaba5aac5150d8d 0x1e0c3c0820b058e 0xbfc18283090f0a) (w 0xc240128942970b 0x250e26c84c90996 0x17125dcc025031d 0xc145c94bd38a42))))) (q (q (q (q (w 0x132c5dc84c89727 0x2fa61a184169773 0x2ee25f8c2650631 0x132c56785b104b2) (w 0x2fd628b850097e7 0x147c5fbc03b037d 0x13225fcc5010a12 0x137c5d34bfb89be)) (q (w 0x2ff61fe8a36974f 0x28da5ffc4d9154e 0x1512600c33109c6 0x67c59c4c038a2e) (w 0x151c2c685b103a6 0x14544f884d90b96 0x2f9e5f38440980b 0x301e28e89950b95))) (q (q (w 0x16c2604c51b0671 0x232c3c24c0b8532 0x303e0788444981b 0x172a608c4d917e5) (w 0xa1c2d64c1385e2 0xd945444c158b1a 0x147417285ca9513 0x306617185c8982f)) (q (w 0x153260dc471093d 0x146459c8c1d833e 0x72c5704c1f8a8a 0x67c2548b39150a) (w 0x16c45f9856d0b1a 0x13645538547089a 0x2b861de8515180a 0x1474602c2f50b95)))) (q (q (q (w 0x2d7e0bc8b5e9843 0x1384611c28b0b61 0x151c0cf85b0984b 0x127a613c51509ca) (w 0x136451b4c29889a 0x1e4c6008b43066a 0x2d0a615c31f151e 0x291a616c331066a)) (q (w 0x14bc4b34c2b9856 0xc7c5aa8a4692cf 0x13042804a479856 0xbcc17a8b389857) (w 0x2a86550872e985f 0x24fa523ca471639 0xa1c59c4b1d8592 0x1154610870c9863))) (q (q (w 0x2b3c5dc4c33889a 0x30de1ed856a986b 0x172261cc2c91691 0x149459c4c3b83b6) (w 0x30fe43d8690987b 0x1102620c089024d 0x307a621c38d0712 0x31162d585b10b06)) (q (w 0x1592623c5230b8d 0x12b45d347718ee2 0x312e2568bf29893 0x16c42c18c1f1365) (w 0xeb43cb84e30b56 0x2a3c52386c9065e 0x21ec3404a8f863e 0x15fc4b385aa983f)))))) (q (q (q (q (q (w 0xc7e547831f148e 0xd244b3c3630739 0x2a3e1ab88a2948f 0xe7258dc2d31635) (w 0x2a3c2194c4d86ae 0x313e48d88fb080e 0xcd45f34ad795ae 0x13045accb591552)) (q (w 0x31461b5839d09b2 0x2c42629c4d91311 0xed422580d1026e 0x1a1c301891b080e) (w 0xe7c19d849d0d22 0x315618f8789073a 0x229262bc3490991 0x28445884c5986c2))) (q (q (w 0x31761b08be698b7 0x2de262fc3630671 0x10d400b802b00b2 0x2de620484070866) (w 0x112c0688b731621 0x2b1419d8407076a 0x7440df4b11873a 0xc7c452878898c3)) (q (w 0x2f945a680b698c7 0xe841e6801b0272 0x19b41a48339082e 0x233a1e6c7930cfe) (w 0x221420b4b4d8bf6 0xdbc1e648858696 0x315a1e6ca4718c6 0xf34631c4ab18a6)))) (q (q (q (w 0xf36217831f0f12 0x3196497866106bd 0x8ac2be4c6786f6 0x319a634c5550ab6) (w 0x10cc21a841b0056 0x1e4434388fb189e 0x319e1de87890f0e 0x14fc3298573169d)) (q (w 0x198c349860d02f2 0xdec015835f0cca 0x1e1c3c88433086a 0x99414c8bac8ca7) (w 0x14fc2db856d0b5e 0x2a9c3478b5e8cc7 0x1b4c33187970c1a 0x19f447d864b0d6a))) (q (q (w 0x294437386530d02 0x13ac1de831f18ce 0x1e745708ab48c1b 0xf343c587990c1a) (w 0x108c5e1460d8f1e 0x30d419d828d0dce 0x12ac62985b10992 0xf343c583bd0c1a)) (q (w 0xe721e6c7990f1e 0xc7c527460d86da 0x1e243c5834918c6 0x2dd45f34653863e) (w 0x2282331c7931246 0x16ac51b83fd07f2 0xe741a0866318a2 0x2d72331c36b0f26))))) (q (q (q (q (w 0x9640c746658846 0xc7c33187888d1f 0xf343c686530806 0x30d40eb8c30879b) (w 0x314c2a2854d0b62 0xce2329cacf1312 0xcd462e466396f6 0x136449186630d27)) (q (w 0x1e5e2558bf309be 0xf361e684ab0ca5 0x194e4918b7d0671 0x22944428b6b0741) (w 0xac6324a4f8692 0x2b861b58b5894a3 0x111a4bbc9771655 0x5c19e4b2b88ee))) (q (q (w 0x2b5a5a7c409080e 0x1bc20b4b59877a 0x293e33f8349149e 0x293c3c5898b16b1) (w 0xc7c3c483cd0f1e 0x4e45834b598f32 0xef45bc4b07810e 0x2d665ac878c96bb)) (q (w 0xf0634483c10d15 0xcfc5ce4b5f893a 0x21bc2844b6b8662 0xe725bcc36f16eb) (w 0x31543c54b7b8682 0x1e241b5898b16fb 0xdac4524bad863e 0x2d6418f878917e7)))) (q (q (q (w 0xf343c78b59175a 0x105c5f286e696b3 0xd8c5fa4bad8856 0x2de4442897e97cb) (w 0x10fe039843e97eb 0x30c61b588a1088e 0x314618f8a4f0f11 0xef418f8ad70f11)) (q (w 0x15bc5af4ad78f1a 0x2df456b4b5f8f3a 0x1da5bec7990f16 0x4a437380d100fa) (w 0x180c3c2872f14ee 0x96c17d83090c96 0x63c34883d104c2 0x7424e833912fe))) (q (q (w 0x13241d0819d09b6 0xc7c3c4879309a6 0x1b5636a849c80fb 0x111406880f90e5e) (w 0xce41e88b5f1246 0x1f41a6834112fe 0x2df41b0836d1312 0x2b5c18f87890f26)) (q (w 0x1f63cc84ab0f16 0x1f253bc56f0b75 0x1e6c3c78c511316 0x127203ecb59079a) (w 0xbac59c43cd911a 0x344094488d85de 0x2d662a9824e95af 0xed45afc4f50ab5))))))))) (q (q (q (q (q (q (q (q (w 0x314e1e9833896fb 0xd341a0897f0c6a 0x740c74c558f26 0x2ace1808ab298c7) (w 0x319e32b86bd0af1 0x2fd212fc36b04bd 0x2f562568bd507b2 0x277c4648b3f0b4d)) (q (w 0x1e1410182170f02 0x2fd64ef8318967f 0x31ae11883ef18cd 0x1052636c36f073d) (w 0x1592637c3d90162 0x31ce1e58c718b02 0x31ae2de8c6b0b6d 0x26ca63ac3890a89))) (q (q (w 0x231263bc33909c6 0xf6420a4c7994ae 0x31f626c8c4a98f7 0x26cc2c1819f1879) (w 0x2a9c2d885450a9a 0x2a2c03e8c7d09b2 0x15fc5534c3d8f36 0x152c0e985c698ff)) (q (w 0x31fc61e4c818a46 0x30f6545807d0f36 0x31fe4bf801d09a5 0xd244528b130741) (w 0x1e141808bf49627 0x2cfe17c8b3e97eb 0x320e4768af910ed 0xb2418488950e5d)))) (q (q (q (w 0x2256641878513be 0x2acc5638a9b0f01 0x2ace2228bed01a2 0x1e3464188951819) (w 0x22562b482031566 0x1e044ef88710e5d 0x1e0c10b82f9060a 0x22562b48203112a)) (q (w 0xb242de84f10559 0xf4c63f83a093bf 0x2f945bc833918aa 0x1e2431a8793095a) (w 0x2be40954ab3863e 0x277c3c28ac791da 0x15a41018b3f0f06 0x18bc30183c10ada))) (q (q (w 0x1a2449486910bce 0x1e743ca868b10fe 0x13042944b3f893a 0xf042b68565112a) (w 0x180c325879d0f26 0x127434885e70c5e 0x28b458843c1967e 0xed4627878d079e)) (q (w 0x1a1c301891b0782 0x1e243c9849d0d22 0x31d44d943c1863e 0x262c1e0878a912b) (w 0x29c21e0cab30b3a 0x2645774a7189ba 0x4a4095878d01ca 0x22ea559c39d06d6))))) (q (q (q (q (w 0x1274343891b0f26 0x16744c5878b0b3a 0x1f43c78c510782 0x2a821e0cc3d1516) (w 0x1e345088c5b0a42 0xf2c1ea83d90672 0x1a443018b070832 0xe7401c8bad093a)) (q (w 0xc7c3c487930742 0x22ee18f87890692 0x262c2908a6f1719 0x12242e44a6f8b3a) (w 0xc5c5ef82c10e1a 0xce42c28bf50f06 0x1e4c563878514de 0x1a44301864b0f16))) (q (q (w 0x262c24e868b10fe 0x105a45dc59d1176 0x12743488603160e 0xe841ce8039175a) (w 0xc7c3c488bb067e 0x28945598a1a94df 0x286e3c2831f0f12 0x25fc2c382150ad1)) (q (w 0x148c4c2801d1672 0x289626d854509a2 0x1e241d0839d0072 0x2c845bb4aa1863e) (w 0x1e04180878301c2 0x316c00b872f0132 0xf6c20384091422 0x286c58a8aa1076a)))) (q (q (q (w 0xcbc3a787870742 0x180c343891b158e 0x262c45d849d0d22 0x1e24537878b0b3a) (w 0x1e2445d8341063e 0x2a2c61e83c1063e 0x28d203ec07d0f1e 0x23ec5ae43c1870e)) (q (w 0x22ee24e86871236 0x1af2508c37b150d 0x3840944a1b8cae 0x2a862268c3094df) (w 0x1e3c03e84530f1a 0x2624577c31f0f12 0xd341d14b078f3a 0x1e24550807c9643))) (q (q (w 0x293c3c54aa1863e 0x3042527c31f0f12 0xf442224b3f8956 0xce4094897f01a2) (w 0xe8426984db003a 0x303a5aec7930992 0xd34203897f076a 0xdb41b08b5d0676)) (q (w 0x1194386844d1622 0xc7c3c484530f1a 0x15bc5e3891b0bf6 0x1f422e84610a76) (w 0x1e6c3c887870f1e 0x2bbc2558a4f167e 0x2c463cc8b070f3a 0x100c5888c111315)))))) (q (q (q (q (q (w 0x2c1c57784ab149e 0x1562577c79d0f1e 0x15bc5e3899d1726 0x1e1c3c889430f36) (w 0xed455a853b0956 0x3bc223836b088a 0xc7c3c4878d089a 0x1c343cc8aef0e5e)) (q (w 0x114c22e846108ca 0x126c3c7879d00fa 0x2b724a1c78f00fa 0xf6c6074ab5831a) (w 0x6341a684d095df 0x136c45884d0960f 0xf3c4bf8339069a 0x111c222836d06c2))) (q (q (w 0x16d45f648b18f26 0x13643cd8bc70ada 0x17f42fd84d10c6e 0xe8421f8c5b003a) (w 0x34429d87870f22 0x25fc1a680f50f06 0x2a844c488b101e6 0x250c577845d08c2)) (q (w 0x114c3c684650e1a 0x1f4226878f0f3a 0x1e3c24d831f0f12 0x1bc33f494380fa) (w 0x1342588c349082e 0x1ac53e4b3f8332 0xdbc0df4b7780e6 0x30cc55185010a06)))) (q (q (q (w 0x126c3c74aa38a2a 0x137c1aa4b8d80fa 0x24bc32d8b4e86ab 0x2eb633986b69727) (w 0x2fd62b68bbb0b91 0x155435c864b1775 0x27c425485cb0ada 0x11345458aa30a2a)) (q (w 0x1e3c03e84550e1a 0x1e343cc8a4f077a 0x30364a1831f0f12 0x75c59c8c15031d) (w 0xd342a685450332 0x303e26c84c90996 0x2f1a4e3c335138d 0x19d448d864b17ea))) (q (q (w 0x271c58a833b080e 0x1c3422687870f22 0x303c3cd853b08aa 0x1f4228844f1312) (w 0x1e341de8c0d0956 0x1e3c4a18a4f0f32 0x16c2527c31f0f12 0x293a5fac4e10536)) (q (w 0x126e03e878f0936 0xd045fd4a4f9542 0xd344c2868e9543 0x162c26484cb0b5a) (w 0x2a84331833909b2 0x2fee16382b08d1f 0xaba606ca4f1311 0x118c31b8bc70aa6))))) (q (q (q (q (w 0x1c342fe85fb058e 0x3c409487850f06 0x25fc39782fb0602 0x1e4400e8137031e) (w 0x1e2c1dc878f0f0e 0x3444b6879918a2 0xd84347879b088a 0x1f422683b50882)) (q (w 0x250c606853b0f26 0x1324269819d0936 0x293c255831f0f12 0x4de18f87890742) (w 0xabc13285531211 0x1e1418682c704c6 0x1e0c2fd8893158e 0x98c446830c958f))) (q (q (w 0x169c2b682650b92 0x131456386c3178e 0xee43c3879109aa 0x3443cc8c510f16) (w 0x12ac1b0868f0f36 0x303429d8793149e 0x1ac07f8b730882 0x3c4386846300e2)) (q (w 0x25b409b834d12fe 0x1e2422683b5088a 0x1e3c24d8943063e 0x154c5e244c580fa) (w 0x191c449887f055e 0x1e141638aed0c86 0x1e442628bb905f6 0x1a3c3cd83b90f0e)))) (q (q (q (w 0x14ec3c984ab06c2 0x3fc3c18463181a 0x25b44bf80f10e1a 0x3442208137069a) (w 0x1f422683b5088a 0x1e2c3cc8a4f1286 0xc7c3c4849b18a2 0x261426541378f1e)) (q (w 0x4dc347c4dd098b 0x4de52784ab181a 0x24541f283811725 0x2d7426d85ff0672) (w 0x63c184872f1312 0x134c264819d003a 0x11343c387910f26 0x12ac628878b00fa))) (q (q (w 0xdb41d08137149e 0xc7c3c4839d06c2 0x6640c7488d8936 0x82c5af82ac958f) (w 0x1e0416082e10f06 0x15b42e482c115da 0x271c19c83e5178e 0x14b41c08c0f0f36)) (q (w 0x192c2f386b31312 0x101c33a866f1236 0x1e4c446833b0682 0x1f422687870f22) (w 0x1e2c18f87891286 0x293c3ca84ab18a2 0x262a09bc1370f32 0x314452781370f2e))))))) (q (q (q (q (q (q (w 0x126c4a1878f0f26 0x237a09bc31f0f12 0x1574617863509ce 0x2a8c28a89f10b96) (w 0x2a2c22a870d089a 0x1f44a181370f1a 0xb8618f87890f1e 0x2bdc18f8b130f11)) (q (w 0x4dc03e82e11516 0x126e3c7878d1286 0xed4218890d0ad1 0x190c449891b080e) (w 0x29541608bbb0f06 0xd0419c85850b92 0x1e243c98b150676 0x1154386844d063e))) (q (q (w 0x4dc1708a8b15ee 0x1e3c03e89430f1a 0xb865c6849b0f16 0xd84483843f0881) (w 0xd340c689628937 0x8d44bf821d1672 0x11142b482b500e2 0x10fc45842b592da)) (q (w 0x172429182b507b6 0x157451242b58b8a 0xe741d084c906da 0x126c19c834109b6) (w 0x2a2c15a85850f26 0xb844a1807d089a 0x1f609b831f0f12 0x101a09bc3bd0811)))) (q (q (q (w 0x15bc48442b5877a 0xcfc1ec841085c3 0x126e1de8a92887f 0x15bc44e46358116) (w 0x1e4624f807c8f1f 0xe823cac4a500f9 0x2d0c18f87890682 0xf84209479780fa)) (q (w 0xcfc31580050036 0x10cc547840c87c3 0x17f42ff894f122a 0x1e2c04583bd0256) (w 0x1f4616855107c2 0x1cbc3c6831f0f12 0xcfc442862a87c3 0xc5416a820e8827))) (q (q (w 0x1e04522862514d2 0xefc07183010002 0x29d421984370f06 0xe7431583570022) (w 0xc7c3c4874f0f0e 0x17ec32185fd129e 0x1cbc373808b0256 0xf84209878b0682)) (q (w 0x51c3c286e70f2e 0x1e343ca8149027e 0x113424284731686 0xc7c3c4807d0f22) (w 0xe1c45240018f3a 0x30b424f8001092a 0xefe03e831f0f12 0x28da1f0c8ff0561))))) (q (q (q (q (w 0x26245ad879b1856 0xe1c1ce8a9f0aa2 0x1e4c616849f092a 0xef423f831f0f12) (w 0x1e743c6845b0f2a 0x1f41df878b0e1a 0x274c3cd44138002 0x11fc3c2841317fe)) (q (w 0x127c1df878b077a 0x1f43c6845b0f2a 0x1544000870d0f26 0xdac4c443bf8f3a) (w 0x11bc62e4413873a 0xe7421d841088ff 0x2d0c18f8789067e 0x104a312c07d08de))) (q (q (w 0x127c2378b430682 0x1f41df831f0f12 0x1d3e4bb87848827 0x2b8c3c1c36b16f5) (w 0x127c2378b430826 0xc7c3c4807d077e 0x30b424a849e877f 0x1e64364832f0002)) (q (w 0x1894209c07d077e 0x104a237c07d093e 0x1e6418f878904be 0x31da12fc989077e) (w 0xcbc3c984e3188a 0x1094045896a8c4b 0x52c0a186e70e5e 0x2eac285874f0f16)))) (q (q (q (w 0x1b9e3ce839d0676 0x1e6c373836b15c5 0x4237825f0c4a 0xefc3cc84130d92) (w 0x30b424f844d094a 0x603e831f0f12 0xd045c28ab30e5d 0x10d434086030bce)) (q (w 0xef418f8789157e 0x1e345b5878b1312 0x1c343cc8905089a 0x1e243c9849f090e) (w 0x97e000807d063e 0x127c1dfcbcb1209 0x97c03e87930002 0x104e1a08b1484bf))) (q (q (w 0x127c482848304be 0x43c9831f0f12 0x2974559425f80fa 0x4cc1ab872f086e) (w 0x1e2c1d0839d157e 0x1b243c68bd50682 0x1c3422684a504be 0xc7c3c4849f090e)) (q (w 0xcbc209800100fa 0xc7c3c4825f0d92 0x1f40008c1b00fa 0x1f62c685ae8003) (w 0x129212fc3fd0671 0x161c2e4431f8642 0x11be25685668827 0x10d2312c38b0085)))))) (q (q (q (q (q (w 0x12b445346e781b6 0x8403781588e9f 0xd2e1a584168f13 0x1eca3c6c3b30f55) (w 0x14cc3d247918766 0x114c58e47938f62 0x1e5e22a8bde8f2b 0x2b0a3cdc3ad0f49)) (q (w 0x119449f479d88ca 0x1e343d9488d85b6 0x227613f87b68f1b 0x1422458c2c7062d) (w 0xb4c2de4943895a 0x25ae55689d092c7 0x25de215827f17a1 0x17724bfc8730251))) (q (q (w 0x16ea4c5c0dd01c2 0xb5418a8a25845e 0x37c07185da946f 0x12142408338948b) (w 0xc5252ac49f149f 0x1d52545c2c304ee 0x2a3e3d7800d0016 0x1342551c56f0aa9)) (q (w 0x7ac5634ab383d2 0x13e426641eb803a 0x2b0e0f6854a957f 0xe8a547c007151d) (w 0x79c2a54ac7808e 0x13042a24aed8a0e 0x2d0e27885b895ef 0x2d6e22380730881)))) (q (q (q (w 0x24625aec2f30b91 0x60c2654b5f8116 0x2dce16482e096d7 0x254621c8951080d) (w 0x2a3a50dca1b1765 0x19408f4a8f8f5e 0x75c2e540658236 0x12b45ab4b8583a6)) (q (w 0x231c61b4b579762 0x160c2b34b8d8eaa 0x3540944b938426 0x2eee1a083389767) (w 0x48c31e4bc5920e 0x1d1c1d9873e8247 0x2f2e4918444978f 0x155a5e8cbfd0b55))) (q (q (w 0x26bc1284bd58416 0x16c42b682650aaa 0x1e2420b49af8b56 0x5ec4e74bfd8822) (w 0x273e26484d309aa 0x27e2606c9d9062d 0x1b40ae49f984da 0x30ae11c821c981f)) (q (w 0x2002616c56b0aca 0x15aa617c839075a 0x8e42b54c3187aa 0x15aa619c3d50aca) (w 0x30ce1ea8c33043a 0x1324269819d031d 0x31161c4839e987b 0x265a627c3fb0191))))) (q (q (q (q (w 0xd0c61e4c518092 0x1424630850098ab 0x31761a484d298b7 0x30f2630c3430671) (w 0x17e40874c758692 0x156263fc2af0c7a 0x82c2ac4c839336 0x321e4c3884e990b)) (q (w 0x315a644c20b0499 0x26f2645c4b90976 0x1342646c32b0962 0x15144234c8f8692) (w 0x105a648c4bb097a 0x189c1264c9386a6 0x7c2694c958c86 0xe6c62d4c97803a))) (q (q (w 0x32661fb83de8737 0xab464dc8931391 0xce41e78bca993b 0x328626c84ca993f) (w 0x328e10282cd0559 0x1512652c3411209 0xb942e34ca789c6 0x8cc25d870b0a3a)) (q (w 0x16bc52985ab11a2 0x15fc2b3856500ea 0x140c1c485089953 0x32b61d687be9957) (w 0x32be3ee83a90fad 0x1f92658c3ab1071 0x2642044cb38752 0x1ce40698716996b)))) (q (q (q (w 0x34c3914cb78f7e 0x140a65cc7cd0e8e 0xd4461e4cbb8a32 0x57265ec3730006) (w 0xc0c65e836f15be 0x32ac19c8c73079e 0x1c2c46881b50a12 0x12ec52985af0466)) (q (w 0x159c2b280750b56 0x32f61d4873e98e7 0x1f72657ccaf0fc9 0x33063f28cbf8766) (w 0x31ce2d584df18e5 0x212c00580070d09 0x2c00387589987 0xeb43e647598f92))) (q (q (w 0x331e1d587be998b 0x19023acc00d0eb1 0x343a180070016 0x343ae4cc98e86) (w 0x1f863f080070016 0x332e2b38b0d1199 0x33363ee83ab0fad 0xd421e6c3cd0b49)) (q (w 0x12b42694ccf97b6 0x334e25684ca99a3 0x165a66ac3f707b9 0x30ec2e24a0b9416) (w 0x335e66387c49877 0x203a66cc3b3108d 0xeac4054cdb8756 0x337e28e850299bb)))))))) (q (q (q (q (q (q (q (w 0xeac3e24ce18366 0x33961c8804299c7 0x27aa2caca0b0b29 0x115439449eb8756) (w 0xea44154a0b88a6 0x32b43e64ce78ffe 0x1f1422a8710995b 0x33ae28a854699d3)) (q (w 0x20fa676c3ab106d 0x27ac4f24cdb99b6 0x16a42a749f793ee 0x33be1d587fe8b53) (w 0x20c2678c3a90de1 0x282e505871b08ca 0x171a507ca0f1015 0x19c409b4cf38afe))) (q (q (w 0x33d61d686f08ce3 0x2cea67bc38d0a4d 0x33bc4114b3b8ada 0x20ac1d687fe99df) (w 0xcbc198849499f3 0x2646505899099f7 0x282e2e38cf70b91 0x332264acc950625)) (q (w 0x7dc6644cf783a2 0x6cc65d4cfd83f2 0xdc4079844699ff 0x340e524849e9a03) (w 0x27c2262c4e70989 0x151a5c3c515170e 0xf40814d0589b2 0x34262c68aa69a0f)))) (q (q (q (w 0x16c2685c3ab0e71 0x332460ec4e5183a 0x66c2654d0d9a12 0x139461385b10956) (w 0x171a613ca530afe 0x13dc21b4d0f8a2a 0x344e1ad84369a23 0x16ba68ac0f50889)) (q (w 0x31cc2b3825584aa 0x32f268cc4f91a2f 0x2ec41b18739093e 0x114c39e4d1b8e8e) (w 0x1a3468a849d1a3b 0xb6c36587330e0e 0x9fc48485a50592 0x348653e89329a3f))) (q (q (w 0x60c10e800918b5 0x2adc6648d23830a 0x12b42b2856b0b06 0x349e5678cc89a4b) (w 0x2de2694c4ad0b06 0x159c03a8641095a 0x34a61a684ad1a52 0x2ec4320836318a5)) (q (w 0x1d0c69481d1036e 0x1902629c341069a 0x32ac1b7833907a6 0x12b43a18c530a12) (w 0x132a629c341069a 0x34946648d2989c2 0x32ac1b18bb10a3e 0x15942c085830672))))) (q (q (q (q (w 0xd34256874318a6 0x1074528451f8682 0x23ec2038433086a 0x116c2db86d31236) (w 0x1cc39e811d0e0e 0x1cec3a0873707b6 0x2de4320441d876a 0x166c120841c94a3)) (q (w 0xf6c03487710ada 0x146c3a68ae914a2 0x2ec4285838d0722 0x1d0c19a837906c6) (w 0x1d2c1ca84ad09d6 0x114c2108bc2883b 0x29463a6849f0e7e 0x14545e1c5310e8d))) (q (q (w 0x14240dd872f14a2 0x1cf4320836f1762 0x1cec1da83cf07a6 0x132a528c4ad1492) (w 0x2adc66484dd1a46 0x2ec42848b5703a2 0x26c42d04c53895a 0x2ee438384d50dae)) (q (w 0x2b940b681cf023a 0x26c63998203037e 0x33f466484dd0a91 0x152627e89b119fe) (w 0x152465d868f1991 0xdbc24f873f0842 0x76c08e87068a93 0x142c2958b2503ba)))) (q (q (q (w 0x13a45dc468f8e9a 0x347a4d8c16d0366 0x1b8439f87350856 0x68c0658d0305fa) (w 0x33240df81830996 0x1524347894b1362 0x303c10c80710e66 0xd5c1b78641118e)) (q (w 0x161439e874d18a6 0x22842b6858907fe 0x29245868a510aca 0x147c3a5841d0672) (w 0xd241a683410e76 0x107619d84ad0e86 0x2f6c26e8d2106a1 0x33240df81830996))) (q (q (w 0x147e01f841d095a 0xd4c2a4c41506a1 0x147c0b681b31772 0x1d410a821900da) (w 0x147e20e84ad000a 0x172c2a581d31991 0xc1c0df49b189ba 0x26c42748a5182da)) (q (w 0x2ba43b88587043a 0x2bac1b983350d9e 0xd3c56d84fd0e86 0xfc28f8641068e) (w 0x1cba4d8c4ad083a 0x33240d98ae58a6e 0x15942c4821d14a2 0x26c41b28339079e)))))) (q (q (q (q (q (w 0x1d0c28f8641068e 0xfc20e8739095a 0xd9452583388a3f 0x2ba24d8c4ad0e86) (w 0xdcc19a86cf0b96 0xaf41a389b115d6 0x1d0c28f82b7118e 0xfc27e841d095a)) (q (w 0xd4400283dc856f 0xd3c1ec8640857b 0xce41b282bc8a3f 0x2bcc1ed86408d9f) (w 0x147c367832f068e 0xfc15b856b161a 0x1074256874309fa 0xf6c1b88640856f))) (q (q (w 0x24ca528cbef1363 0xd1c5288ae90a2a 0x10743a183310686 0x12b415b8cab0a06) (w 0x14036854897df 0x5b465d84e88a93 0x19041a784af15b6 0x15942c485850a92)) (q (w 0x140c20e8371079e 0x32ac5f78339161a 0x15262568743056e 0x1ccc18182171771) (w 0x332465d84e90d1e 0xce45868a490a06 0x33f625687431956 0x1374265818315c9)))) (q (q (q (w 0xffc67e816d0a56 0xf2c5da85650b12 0xdcc001803d06a2 0x2fbc19c85490e7a) (w 0xd5c15b85031956 0x107439c84ad0e86 0x15942c48c52856f 0xcd458683cb176a)) (q (w 0x2a7c65e4549895a 0x152419c85170e8e 0x1ce43a1800306a2 0x2fbe15b8bb1083a) (w 0x147c2a48c0915d1 0x2ec42568743069e 0x146c5744549856e 0xaf62568339057a))) (q (q (w 0x1cfc39a8453155d 0x1b8468182fd04ea 0x1ccc0df87310196 0x84c1088233046e) (w 0x744285874d095e 0x2c3419a85091762 0xe9c50d4aaf895a 0x1094203891b0d86)) (q (w 0xed41fd80cb0dc2 0x1d1c27485650346 0x2abc2d985150b0a 0x135401182bd07ca) (w 0x152439d8adb06a2 0x1cdc3a1873d17de 0xcec25685510e82 0x2ec43a5841d0e72))))) (q (q (q (q (w 0x161425741a3856e 0xcd41e785650b12 0x1a0c1d68746857b 0x1d0c1a882bd0672) (w 0x2ec40e8841d0e72 0x68c25682b70a12 0x287c01d8548857b 0xadc28481a3057a)) (q (w 0x15343a341a3895a 0x6ec57242bd875a 0x107415b85090e72 0x16fc2244351895a) (w 0x15942b58ae900e2 0x109456043a787b6 0x1a406586e10893 0x86c2b583b50f12))) (q (q (w 0x6140c1873118b6 0x7442c38cc90336 0x15b425685091762 0x6241808c5a895f) (w 0x1b842128ac10e62 0xed43c480690196 0x15b42578ae9119a 0xd4432083a70ee2)) (q (w 0xd0c1a38bdb0e76 0xadc5d881a30662 0x68e25687430e96 0x2ec428481d11a4d) (w 0x12b4197834714a2 0x68c2c18581083a 0x2ec42708cf6856f 0xce43678adb1956)))) (q (q (q (w 0x12b43a1851f056e 0x68c2c18581083a 0x132c0128d24856f 0x2ec40e88cc909c2) (w 0x19021a3c1a3095a 0x132c5dc80250432 0xe243638d1a86a3 0xce46558347070e)) (q (w 0x68c2c185810e86 0x33fc4994347895a 0x1074256816d06a2 0x15ac1a384df1a4e) (w 0x68c2568583056e 0x159c1088c72856f 0x12b415b8d16868f 0x346428442b78346))) (q (q (w 0x68c15b81b70a06 0x95c2d84351895a 0x160419c84df17b6 0x33240db8cab06a2) (w 0xadc3a1821115a6 0x30d21a8c4ad0346 0xce426f83a78606 0x160c10e8ab71956)) (q (w 0xc25687430b02 0xd440d182b70012 0x68c256835118e6 0x33240cc82bc86a3) (w 0x294215ec73903a2 0x142465583390686 0xadc001841d0e86 0x12b41a88b0d0ad6))))))) (q (q (q (q (q (q (w 0x2ec420e82bc895f 0x332427084cb007e 0x160c15b84af036e 0x12b40d183510ace) (w 0xade26d83388347 0xcbc5ab42bd8a2e 0xd462c382bd09d2 0x8442b38b0d0b06)) (q (w 0x6dc5d88c3d1992 0x1d0c001803f0376 0x222425684d3033a 0x62c32041b78346) (w 0x15942b381bf00ea 0x6fa20ec5831726 0x1d410986410316 0xd42257c5650ace))) (q (q (w 0x332420e84af0b12 0x6743a181d109fa 0x68c44484ad09a6 0xc040df4351836e) (w 0x265c39c451f8312 0x1cbc61e8c970a6e 0x134c0db81730a3e 0x4622a4c4ad0346)) (q (w 0x1134229870711de 0x1b3e21c843301b6 0x32439f814b0e69 0x16842d1842104de) (w 0x1b84367867d10fe 0x1cc39e873b0892 0x6e432089b107b2 0x1cc42a481df0316)))) (q (q (q (w 0x1d341da87890a3e 0x8fc121858715d2 0x1d2c2b685890482 0x1d0c0b9841d095e) (w 0x222426a84ad09a6 0x2ec41ab81b70346 0x1abc32041b786a2 0x1410c8c3c8373)) (q (w 0x2f0a0dcc4d30372 0x72c0d9872f0a96 0x6741a881b71992 0x68c44484ad09a6) (w 0x19041b78932836f 0x1d1c298872f0316 0x14240d184d30a2a 0x90e25681b70a06))) (q (q (w 0x5cc0c483030439 0xd44298872e86a3 0x13a4198859b0ace 0x68c44484d3033a) (w 0x32ac29581730e8e 0x12b40db85030486 0xce42c08c72883b 0x32ac0d1888909be)) (q (w 0x12be3a184ad036e 0x1ccc0dc803d0d1d 0xfec39e84af042e 0x2c342b28351079e) (w 0x137c19c85811492 0x1d0c2958173083a 0x140c0d184d31112 0x6dc28483571956))))) (q (q (q (q (w 0x273a0dcc243095a 0x1b842108275011a 0x8424f80cb0e7e 0x1cec39884d3187a) (w 0xcc01e811c842f 0x1c1c10b818b0c82 0xf2c1e7873d164a 0x8cc11b85650e66)) (q (w 0x16241088213046a 0x1d2c6648a49161a 0x6e426c8cbb057a 0x6743a182430e9a) (w 0xd5c0d1888909a6 0x6dc281850b0a12 0x85458641b9895a 0x1d0c65d82bd1992))) (q (q (w 0x68c44484d3033a 0x6e425681b70a06 0xcc42c0874e842f 0x2ba426f83388487) (w 0x1594664851d0486 0x6743a18075042a 0x140c0d1888909a6 0x6e425681b71956)) (q (w 0x14742cd41b9842e 0x161c29542439992 0xce426f824302e6 0x85c0dc8567161a) (w 0x6740db85031956 0x12b40d1888909a6 0x98420b41a38e86 0x1f4421286ea836f)))) (q (q (q (w 0x1edc21286e88373 0x108421286f6842f 0x1c0c211883c8487 0x10ac37942438486) (w 0x10ac37043519026 0x158403a8222883b 0xd4440f44af8472 0x108c3fe43518486)) (q (w 0x1ac42dc45498de2 0x1c04211883a8d1f 0x172c0178ce48d5f 0x30aa017c119023e) (w 0x10542b2806d04ba 0x1d2212ecb0d0796 0x13942a646b18346 0x186630c86668d9f))) (q (q (w 0x128a333c51b0b95 0x20c067472f88e6 0x16462c88338819f 0x2be2312c0330c49) (w 0x161423a474385fa 0x1c2e006870a88eb 0x3232466c3331801 0x12f415e415782ae)) (q (w 0x23be4c08ae8857b 0x319a1e2c3290789 0xc9c63249b1896e 0x147e28f8262943f) (w 0x159a3acc7c90eb1 0x2b622cdcb0d0b36 0xe7a528c889095a 0xeac38b4aaf86d6)))))) (q (q (q (q (q (w 0x2b0625e8af2956f 0x2b662658bdb09d1 0xa0e30286310505 0x140c280803f037d) (w 0xfc0e581be8c63 0x16b2572c94b1762 0x11c32042418482 0x12c4da4ae98096)) (q (w 0x2be61698a76936b 0x2c962818cab0a55 0x1aa25f7c2f70b91 0x213c003800b001a) (w 0x302666784d29803 0x30ae40e856f1041 0x314e2a283911365 0x152a632c36b1589))) (q (q (w 0x240c2dd4c678a46 0x342c39f49039706 0x32f628a854a991b 0x311a667c3bd0aa9) (w 0x202a623c5230b2a 0x340af4cf7875a 0x33f625c80070016 0x1662685c00d02b1)) (q (w 0x116c417459987f2 0x15bc3db4d178e4e 0x346e10b87a69a33 0x1592590c04b1641) (w 0xf543264d1f87aa 0x348e07a84469a43 0x4da692c0350c81 0xcec50a4d27884a)))) (q (q (q (w 0x34ae2c585ae942b 0x3492696c0a90195 0x2cec2dd4d258036 0x68c3a24b3b886a) (w 0x16b2698c7491a5f 0x82c1274d33852e 0x1a3e34785569a6b 0x16b4699829119f9)) (q (w 0xa1c1458cfc9a67 0x30d626c8c349a6f 0x29da69cc13f0949 0xaca47bc31711ee) (w 0x110406883b51906 0x1c0074c83888e 0x210e421800d0016 0x34ee006800702b5))) (q (q (w 0x3400580070ec1 0x7fc3674805900a 0x162c4b083388d9f 0x1484695833892c3) (w 0x153427189610b8e 0x16b24b0c59d190e 0x1c6a695c5c70a86 0x4a44628d3d81a6)) (q (w 0x34ae69589609a7f 0x2ce26a0c4d91771 0x27b442181fd0a6a 0x34005800702b6) (w 0x34ac25f858d19fa 0x25840fe86cf05fa 0x2ce617e8b3892c3 0x56c4f688430a6a))))) (q (q (q (q (w 0x34005800719fa 0xbac177859d190e 0x12f42a24c8792c2 0x34c3904d2b8976) (w 0x18dc15682af035a 0x153a6a1cd3f0bfa 0x258427285ad0b82 0x16b22e0cc8703fe)) (q (w 0x39469e49618afe 0x34f62df849e990f 0xa5c14885231671 0x148c42185350b82) (w 0x170414b82910a2a 0xa240ef8d409a8b 0x1704148829719fa 0x170414b82911672))) (q (q (w 0xa5e0fe854a8513 0x2ce637987770f4d 0x351e04c80890de5 0x7f42e085a90b8d) (w 0xa266a2828905de 0x2c00680070ed5 0x36c07287068b53 0x351606a87108b83)) (q (w 0x1bac399808b0f81 0x1ba404587a69a93 0x20d42d44d4b9a8e 0x330e0068cc28b53) (w 0x21a26a6c35310d1 0x353419c8a490982 0x35361ea84451466 0x31026a7c09904a1)))) (q (w 0x303c20a4c4181a6 0x354e1098bbe9aa3 0xc5266fc1b519bd 0xa40d84d5584da) (w 0x2e0a6abc2ad055e 0x7841284d5994ba 0x17fc31b85e10562 0xd5b8bfa))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(23,76472675504789026187223188),(46,846853145309220565352855535686),(48,61479147849322818512665293073454563394),(50,8117414157133615882380),(62,139104932528309),(89,14429708423),(103,828761847977189529),(145,173175161962518),(146,3247018808625449877526),(155,12618090910408166268950),(171,29922832695026112912244742),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(188,23757406307),(192,1324083581899038726),(199,819750800968704134),(209,133606434652190),(216,10994736874783114616842),(219,118210789040295),(220,9150422813659485626426),(223,837765199746654346),(224,1053944578930204810),(245,100067437764751),(260,16616688732438838669006218255830958086),(262,282280554095039643588122443794),(263,11289920815357093109778),(267,9150404799260976144438),(270,837769598330101906),(271,1089973376620331187),(272,1089971177462849682),(273,1089973376486105234),(274,1089973376620322962),(288,1121523863249158325),(289,1117015863091470423),(298,136905573720243),(302,1094498968695120058),(303,1103507267864068296),(321,2028399433919380983149711151349784),(324,139104932995265),(331,132506990420141),(335,1116998273120780440),(336,27649384504),(346,12618090910408166268998),(347,1085495618603483340),(350,1085497818096672980),(368,37783396492985339442855992),(399,15101075633),(406,1805998431794724930),(414,179225630400518),(419,9187577560622870315189),(421,118211392749703),(424,1117015867252736089),(426,16711753926),(428,247615514018881117781284241414),(430,134156727967954),(431,12175328513094859710474),(442,8634067138824709456076),(461,581900130410785320858819879050),(467,1121523865732210870),(479,9335137998015148335325),(480,1026942225236975816),(481,12470404365078758055954),(482,34458075595187426402336786),(483,16174997705),(486,4464634536726975152184),(496,1562782060006162458),(521,1139544311153000629),(526,5829855740962542395422),(543,1094492920844198035),(548,4464634531228745654297),(563,247617025508246573941046919196),(564,307039356319764441765379588124),(567,134156727967922),(570,1139544312226996437),(571,1026942225773822109),(575,73148314107924214735036621),(584,1135030266232520860),(585,133605361377430),(589,4243161012903637934102),(597,16242262243),(599,134704335896755),(610,132506319397033),(619,197919610052648),(628,1117024664621220008),(649,13429734148749316948012),(655,55617340012339222881157258),(659,1080994218401956012),(660,9298244509318241878237),(661,1135039063399170220),(668,1751961834812457006),(676,7896134288640320413774),(700,13724918087124272185396),(701,13724936101522781667380),(702,13724936103172250435636),(712,9335156008563756302517),(713,1135043461982863572),(714,9150688575525389566132),(715,1117027414004367540),(716,1135041812513841332),(717,9298276039463032750258),(724,1008905284121591904),(736,711654509138894875),(743,14351864145614343323654),(744,120410415939723),(745,14499438098204019736582),(746,14647012050793696149510),(747,14315123789751604543522),(748,2312442300355490579888528234397714),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887040847405711394),(752,3449143),(753,3481903),(754,3514655),(755,3547451),(756,37782916774058281973399612),(760,3449113),(761,3514649),(763,3416349),(764,3514653),(765,3383583),(768,28789956630),(769,3547423),(770,14499591230488700059682),(771,14647165183078376472610),(772,14794739135668052885538),(773,1769969634775760962),(774,120410416398475),(775,990912324880752787),(776,3186983),(780,2711851),(781,3383599),(782,1364621477110235174),(783,1139536612692541596),(784,3547439),(785,3186995),(786,13624508557),(787,3383607),(789,932353986195079302),(791,3547447),(792,8707921672960638042284),(794,4243161012903637934105),(795,3416379),(799,13872496542762679066649),(800,711649014735487006),(805,3547457),(806,14430126215),(807,1598832848935682114),(808,1819515829223014446),(809,76473745632148873740386504),(810,3187043),(811,1824012830304206914),(812,1837523629186318402),(813,3187015),(816,3187019),(817,626472924366164552817562976456),(818,12618009843415447429145),(819,1139539913106628796),(820,3187027),(822,133055538454729),(824,34760196396652087829258262),(825,3514711),(827,3318105),(828,2842945),(829,414381198463459354),(831,14430126287),(833,1085496717980950733),(834,1089951383434608754),(838,3514721),(839,37783212025555599678210098),(841,8929215044004330725581),(842,1080944184179867760),(843,702641815480746012),(849,14610325769466728251436),(852,1116972981198831736),(853,29058670652),(854,72844901912760708811284618),(855,8929233021562488823895),(856,129203220398110),(857,3416435),(858,3449203),(864,1026944424260231368),(867,16712081644),(868,1094498417932353582),(871,136905372475561),(872,1292566082363998234),(874,436899747295649818),(875,11585118278274758623261),(878,414381199000330266),(882,684627416971264024),(883,12765561280206010277917),(901,1026919683100868776),(918,1441187618846343197),(919,123709756276893),(929,106108710928407),(935,74962367014719950161510598),(936,414381199000330269),(938,819735405792378934),(940,837768498281513018),(942,864771402066083904),(944,927821796849270862),(946,963869287847886934),(948,981864992377716826),(949,1008886590141939808),(950,7822338331537795268742),(952,9003105606939157643476),(954,132505983885488),(955,252231819058208793),(957,16980385997),(959,1135006073687965820),(961,129207314800841),(964,116009685147786),(966,131956429209654),(967,4612231017210124443704),(968,131953609941046),(969,128656686366774),(970,4612122917624928018491),(971,3579078226248617910301),(973,113261912399926),(974,4612122915974116999197),(1008,864790096045736000),(1026,927840490828922958),(1057,1053941280395296874),(1076,133605361377478),(1077,2629919),(1078,176473696845846),(1079,113813010866315),(1080,11437373169657520209951),(1081,19260776508),(1082,9150666047626010296409),(1083,1288079525166702614),(1084,783720354011013254),(1085,29058670648),(1086,19260776504),(1087,3449209),(1088,3088705),(1089,544999333566095416),(1090,14430101639),(1091,8264979067335235330075),(1092,133606435258566),(1093,23018594326),(1094,563003285641371677),(1095,2892063),(1096,3088695),(1097,3383611),(1098,1135039612953886923),(1099,131951999328286),(1100,28186255416),(1101,25300574264),(1102,9150404751430072582169),(1103,207262304403512),(1104,1058466873409683663),(1105,13893189703),(1106,14430101706),(1107,9150666049830000328902),(1108,113813078196363),(1109,13892804747),(1110,136354475212913),(1111,131956025860186),(1112,175926223003677),(1113,8855419025868775497821),(1114,10551947485560669921311),(1115,8855139778499468304443),(1116,13892698183),(1117,2332717292596215017449751684071458),(1118,131953878376506),(1119,131956429242426),(1120,131954281029696),(1121,118210788794503),(1122,157236270161951),(1123,1094477525801844870),(1124,11437526296992653131814),(1125,1441220604597854264),(1126,1135044011537342665),(1127,157233854013465),(1128,837771247731761298),(1129,139104596893867),(1130,2629947),(1131,2398346977999235465258),(1132,4611978784842518511658),(1133,725165861937872960),(1134,8154325639884241059904),(1135,139104396075240),(1136,123709823656089),(1137,1571811251171459138),(1138,127558516924591),(1139,1139547611231568050),(1140,21542199318),(1141,35738154688534),(1142,12952387614),(1143,9298276039463033012434),(1144,963850593868234838),(1145,131955757424726),(1146,2892097),(1147,4612231017210392879164),(1148,25569009724),(1149,3383643),(1150,3579082731499056414794),(1151,2842939),(1152,2580767),(1153,309520072064724675183499272221),(1154,1139536065151606984),(1155,1139531116141191322),(1156,4464634531777360658488),(1157,2629943),(1158,1414228693312036890),(1159,2810167),(1160,1292563883072208918),(1161,16980418780),(1162,3449175),(1163,2810143),(1164,396364600662286358),(1165,3383639),(1166,3088727),(1167,1292563883072307222),(1168,9150548936445525671993),(1169,1139536064883155144),(1170,9150593984536427307062),(1171,2892119),(1172,3416445),(1173,9150593972441799458873),(1174,11548112178695171801122),(1175,1747451636638908482),(1176,16980418748),(1177,131955221053470),(1178,197919139815464),(1179,113262583488576),(1180,131955221332032),(1181,139104933011640),(1182,16309330098),(1183,436899747295928380),(1184,7084265876919165763648),(1185,133606435012778),(1186,1400652473420890154),(1187,18136064257745605194104854),(1188,1139547611231699122),(1189,133606502391978),(1190,74959267578856266007511130),(1191,3416411),(1192,27506309415048039130251290),(1193,2066283061724846440470),(1194,139103523578056),(1195,1135044010932404336),(1196,14430101646),(1197,238046348001302),(1198,139104933011688),(1199,1121524414682103894),(1200,1139547611231748280),(1201,14020088505352482938909),(1202,132504440135849),(1203,129206509478086),(1204,113812742463627),(1205,4612172457769041363003),(1206,990912328639307915),(1207,131957100101662),(1208,128656686170142),(1209,1134992872366907451),(1210,8929061886975671803965),(1211,4464548965583463874585),(1212,113262583087151),(1213,113262583988288),(1214,35737886253078),(1215,35738154688538),(1216,16309330130),(1217,8670987641972487217325),(1218,16174620839),(1219,16711983288),(1220,16108044462),(1221,123615100291544634567647238),(1222,128657893621807),(1223,128657894260832),(1224,1135030266030686301),(1225,16174883014),(1226,129206173802669),(1227,13892698247),(1228,94905289007684416478355482),(1229,3039547),(1230,3383667),(1231,3039553),(1232,1445719259778662450),(1233,14020610960294868123708),(1234,864792845160399020),(1235,209461327659064),(1236,4612208486566060326968),(1237,8412701704141611303112),(1238,2842935),(1239,616564261504849560192244039702),(1240,36272091640008665385680948),(1241,1135039612953886924),(1242,113811198763143),(1243,226503757889592),(1244,292766965087748122),(1245,247613398103490317664657686534),(1246,2028404384168011861222355525255174),(1247,1693481561117065272),(1248,13872496542212319518776),(1249,3121467),(1250,9298275992726473170974),(1251,9335169527061703000269),(1252,27649384508),(1253,9150639008432972570679),(1254,13651153631026661179442),(1255,68311614263863674535338006),(1256,175930249584699),(1257,4612231017210325770269),(1258,9298167940976341516444),(1259,1116976274834137143),(1260,1445688469694529562),(1261,2398346977999235399706),(1262,9150422825756194070571),(1263,940929335145896711482962829362),(1264,129207784136843),(1265,1058466322848465038),(1266,131956428505167),(1267,129207784038539),(1268,175929981149239),(1269,16107815009),(1270,1139543212648317098),(1271,139102985822269),(1272,1139544862318485724),(1273,7084261359569871495198),(1274,13651108582383788974135),(1275,16107962574),(1276,2398346975799809351702),(1277,2066283061724846440473),(1278,4464359791307088150553),(1279,139100838338653),(1280,139104060407989),(1281,11585073225236054728730),(1282,1103514963975757970),(1283,16175169737),(1284,133057014022241),(1285,9335151511563211866284),(1286,851282595832750218),(1287,9298248997517256466510),(1288,32039412249651836778266630),(1289,1058466323049865370),(1290,124255954870343),(1291,9150449786876590481433),(1292,175926222970905),(1293,62476231120297846563905720427876024386),(1294,131954280882240),(1295,32040223946947669793529866),(1296,118211393175694),(1297,1026944424931451080),(1298,14020088496554242416693),(1299,7084252354570109820987),(1300,118211594215559),(1301,113813010899103),(1302,8412701702492075417800),(1303,7084401006900703273116),(1304,123709823377565),(1305,120410617782426),(1306,1026942225236984008),(1307,14020966716625669070901),(1308,13872496542762007986201),(1309,15100797079),(1310,1135044011537268948),(1311,131956025802831),(1312,139104060407869),(1313,15975290228387871080479),(1314,122407096840658888262115334),(1315,129207046365389),(1316,133605831188693),(1317,1094498968963555482),(1318,129207314800838),(1319,1026944424931295389),(1320,8966176093292985958600),(1321,16712106153),(1322,125359426699421),(1323,157786428899416),(1324,3579082729845963309078),(1325,1288077324264357913),(1326,2842911),(1327,4612095881731566288927),(1328,4611978784842115702810),(1329,1292566082363932698),(1330,26296350451642499535708185),(1331,20871110678),(1332,252231819058208790),(1333,1441220604597829661),(1334,73752592532275843088703636),(1335,157234122448907),(1336,132506990420137),(1337,16712081584),(1338,3394610777814538117142),(1339,14020088512500852293692),(1340,1288061931101593622),(1341,564565645462391544464620978314),(1342,118211594543254),(1343,12765709902292852490266),(1344,932353986195153054),(1345,3579082731499056414746),(1346,35063091961364546388115530),(1347,262466865186225991416331452422),(1348,1139539913509396685),(1349,1441187618846318617),(1350,1544765462205054998),(1351,819754099772031030),(1352,7859141725703172726934),(1353,396364601467592726),(1354,3247018808627060531226),(1355,132506319134886),(1356,132506319249577),(1357,1288077325875011610),(1358,209463475404888),(1359,15906644173),(1360,136904365957321),(1361,13651153631026661310546),(1362,11585118263981107462170),(1363,16712106225),(1364,9298240006267967611082),(1365,4612208486017445355549),(1366,1445724207111176252),(1367,129207314800782),(1368,15101075609),(1369,127556637827247),(1370,124258706972807),(1371,113260167438364),(1372,15101288653),(1373,61357597517900201402712124),(1374,15100797081),(1375,8744815164407733076134),(1376,8671001163217602461900),(1377,132506990272655),(1378,13893189767),(1379,932356186829086859),(1380,307044495029306091031446962228),(1381,10588976081698453446681),(1382,3579082729849721864214),(1383,16711958697),(1384,1139547611231781084),(1385,136904365760681),(1386,1121529913046130869),(1387,19194404895),(1388,1117024664151195814),(1389,1044959372726878408),(1390,124258706833543),(1391,15168299143),(1392,623994928667413969166757707983),(1393,138554640253129),(1394,8966180598540001484974),(1395,12765561280205473407007),(1396,7637740263321761865758),(1397,8966180598542350631118),(1398,1085497268340605103),(1399,1094495670428213395),(1400,3514715),(1401,8707921672962785788108),(1402,1139544312227045589),(1403,132506990698695),(1404,114852565094406981989916701),(1405,8670983144970466771151),(1406,132506990280809),(1407,16174932169),(1408,15101173963),(1409,11584825526706189361181),(1410,11584848044704326213661),(1411,127557241856135),(1412,1950089428668399638),(1413,10551947485560401289245),(1414,133605831123122),(1415,391843957598208031),(1416,14430101651),(1417,1053962174002225356),(1418,1053962173465329862),(1419,8634125690018448662732),(1420,118211594076295),(1421,940939013525403965817992208413),(1422,4612122918174683832379),(1423,9335151511563212128460),(1424,113813010899079),(1425,1012672734756945604285477224482),(1426,9298240006267967209642),(1427,136905507086549),(1428,32040186972370535933100038),(1429,8412701696994047139994),(1430,27716214810),(1431,21542199322),(1432,4612095881731566403615),(1433,544992735422586936),(1434,8892393559566422908984),(1435,1855551770315939896),(1436,64684246648819917242384415),(1437,7708172377343631389729685710012442),(1438,134156726722611),(1439,127556637827241),(1440,7047012391),(1441,14020088509751536091179),(1442,1715904447336759322),(1443,9298280541963685757149),(1444,9187563984943204278332),(1445,9335137989767267352750),(1446,227052842377241),(1447,12619041168280206852174),(1448,34758794281953104282992662),(1449,299616249518986732073845473305),(1450,139104932995307),(1451,9298253519816232632522),(1452,93696068076206599713513494),(1453,120960977551507),(1454,1139544860908757149),(1455,396364600662286361),(1456,1666466567536140370),(1457,544983389170819097),(1458,103674724075314193145274424),(1459,277331515939669829996165742636),(1460,277331515939669829996165742653),(1461,127558516859049),(1462,7626953570371634206016490371997718),(1463,226507516026905),(1464,157234122448925),(1465,37783396492985339442847800),(1466,1058470171139195019),(1467,118211392790675),(1468,129207784562827),(1469,13893189833),(1470,13651540937295543025707),(1471,1288114711418036255),(1472,14429085719),(1473,12765709898993713274909),(1474,139102986313901),(1475,1139543212648267957),(1476,9335169527061367455956),(1477,1062978719844114637),(1478,601707171482019217629267410998),(1479,4243165518152600313935),(1480,13873572905823675220056),(1481,1121529913046163637),(1482,118211594150041),(1483,1139536064882999453),(1484,1666456664415027250),(1485,1558357077675171922),(1486,1089990971021230278),(1487,132506319397062),(1488,132506319511753),(1489,1558361475721682970),(1490,13652184952592550150194),(1491,136904366022857),(1492,1094507216374522057),(1493,132506990485703),(1494,3039575),(1495,76171477315286115313942738),(1496,133606502392010),(1497,157236269932573),(1498,1139544311555875029),(1499,127556637876393),(1500,1044959370579132584),(1501,1026937277166223559),(1502,127557778874534),(1503,1139544311555596466),(1504,990912328102043805),(1505,131951998918686),(1506,76472970792327787375550618),(1507,131956429013022),(1508,68915893012521213693763723),(1509,9335079442422691332250),(1510,14430126281),(1511,4612208489316651565116),(1512,9298280542513307353309),(1513,1139544862318362829),(1514,13651113095330338922551),(1515,1058466873409224843),(1516,1819479540909793286),(1517,15168250022),(1518,157236001693727),(1519,3579082729848245280797),(1520,1585335794821431325),(1521,14429634695),(1522,1085496717980852429),(1523,8929215044004330766538),(1524,14430052502),(1525,123709823656093),(1526,777500098112323837167787278395),(1527,626471412470831097305934168220),(1528,21476352065),(1529,129207314866383),(1530,16711491737),(1531,837765199746654363),(1532,71032730754029767500349595),(1533,11584848044703789326362),(1534,118210788909194),(1535,9298280542513911333085),(1536,1116991675178483832),(1537,132506923630797),(1538,1139540462862180509),(1539,1139539913106604205),(1540,1017931177355690118),(1541,136904768495769),(1542,292766965087682586),(1543,98416425255046),(1544,136905372745902),(1545,1139540462862344349),(1546,1139547610493149365),(1547,1139539913106481325),(1548,1139544860908806325),(1549,16980386011),(1550,16712081577),(1551,23287308344),(1552,1139539913106366621),(1553,136904768413865),(1554,16711606441),(1555,139104932995241),(1556,1843293),(1557,9298249001915302977622),(1558,8966135548799832473746),(1559,131956429406304),(1560,1094498968963571890),(1561,73450582456316567458594962),(1562,1121528813534494894),(1563,1094498968963268755),(1564,9187563984943204278331),(1565,139104597278893),(1566,1017922379652120710),(1567,23689961528),(1568,10551803352778528759833),(1569,130306826453197),(1570,130306021105806),(1571,76473708765689468830515373),(1572,1121529913650372809),(1573,1121529913650512046),(1574,13893156939),(1575,7859263336087452590230),(1576,13892837511),(1577,1135039612953886861),(1578,8338896705749735817350),(1579,127558517186767),(1580,120410953343181),(1581,8670987639222433071242),(1582,124259244040358),(1583,8670996651920655474888),(1584,1026938926769209543),(1585,819750800968704143),(1586,129207314800775),(1587,139104395591853),(1588,921139219441970303187357958226),(1589,63140865398124028221031242144504447042),(1590,129206508961931),(1591,133605092679827),(1592,1121529913046376658),(1593,9187577560622870315190),(1594,8338896709048270700678),(1595,76171514199766513722491084),(1596,3579082731499056226335),(1597,133605092409491),(1598,1121529914053189806),(1599,3394471157979148427290),(1600,139104597450925),(1601,544759813427198308464242081834),(1602,13651113095329265180727),(1603,981870484633411611),(1604,11437499272096421175334),(1605,15369691343),(1606,123159128031262),(1607,127557778923686),(1608,1876080),(1609,128107534688406),(1610,2398346976349900914726),(1611,15167774855),(1612,1089992620221554834),(1613,21139824700),(1614,292766965087748138),(1615,76473524235186243397812378),(1616,136905372745894),(1617,11585118260682304167978),(1618,9335079445721964470471),(1619,136905372827849),(1620,9335174031210683580598),(1621,129207784546474),(1622,131955221282874),(1623,1080987069697228864),(1624,131956428636239),(1625,1080969470195392576),(1626,12617969311018801094687),(1627,7600896314770914394139),(1628,8855274911783164182555),(1629,1085496717980573866),(1630,139104396075184),(1631,123158188138560),(1632,131956429291584),(1633,8929251051358054056050),(1634,131953878229050),(1635,113262180704314),(1636,810742502202261534),(1637,9298276039463032791218),(1638,123159128309824),(1639,13651113095330339184727),(1640,133606434980006),(1641,133606435258534),(1642,995415378779332754),(1643,123159128260666),(1644,16108003425),(1645,138553499172988),(1646,133054732320865),(1647,1139539913509134509),(1648,1139539913509036205),(1649,123157785206842),(1650,130303671771274),(1651,1080983771161567322),(1652,8264979100320718872634),(1653,1139543212648366256),(1654,128657893703759),(1655,123159933730906),(1656,927825093706129432),(1657,1139547611231781052),(1658,113259899133976),(1659,133054732320881),(1660,131956026753114),(1661,1135028616763613340),(1662,124806650757288),(1663,1085496717980590253),(1664,1058466873409249419),(1665,133605831221461),(1666,136905372827824),(1667,7490215850328657715346),(1668,139104932995253),(1669,68915413320611904489603206),(1670,9335174030106943537182),(1671,1139544862318485692),(1672,12765628834750780497946),(1673,12765628834750780792858),(1674,990912328639144093),(1675,9150566931049000927325),(1676,9150404784419448447030),(1677,9150548930945954291766),(1678,8043492053604476100638),(1679,1099011914909573335),(1680,133605361377415),(1681,990912328102273181),(1682,5829869268257387700254),(1683,103367622207080622914215958),(1684,136904365645990),(1685,1974501),(1686,828762947018981511),(1687,133601266843678),(1688,86869069873182),(1689,9187577554575019221164),(1690,11437499272096421175318),(1691,1121521114201645228),(1692,15100797085),(1693,8412526040113959207050),(1694,139104664527073),(1695,1288149350664855583),(1696,9187564040474582171816),(1697,579421830598381365356782805023),(1698,6862891406993494630427),(1699,963853886832238615),(1700,7896044219949998620695),(1701,963870386016215063),(1702,8966167083895043580058),(1703,11437373169657520111647),(1704,968389380619190406),(1705,1139544311555645621),(1706,1441187618913443865),(1707,777516413555760094553181634604),(1708,10588994098295986184221),(1709,710595718614070529746301829142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xade5dc8be5056d 0x16c2642c3bd1909 0x357e11f8d5d89b2 0x259a6b0c8df0b25) (w 0x281c19c8be50982 0x164e2c98d610a2a 0x164c25682fb056d 0xade17e816f1abe)) (q (w 0xabc2ac84310b75 0x10c631b86b31252 0x357e25f84bb0b55 0x201a556caad1195) (w 0x8726b1c5370a6a 0x116c4814d658012 0xf8421b490385b6 0x35a6296881a9acf))) (q (q (w 0x30842918d6b9032 0x35be2fd88c49adb 0x1a046b8c6031189 0x35d61d988129ae7) (w 0x20426bbc45d0cad 0xb545914d7986d6 0x35ee32189d09647 0x35f6230845d0cb1)) (q (w 0x35da6bfc3710a11 0x62c56e4d7788c2 0x3606490831895bb 0x546ab81610301) (w 0x189c69a820b1912 0x540c04d839126 0x35d66ba881a9b0b 0x361e13982690bbd)))) (q (q (q (w 0x1d926c4c16f0439 0x2f526c5c2e505c6 0x16e26c6c81d1856 0x18440c049a7934e) (w 0x252a308c0150bae 0x2bbc38c4d8f8366 0x113422984651022 0x364e1b58b5a9b23)) (q (w 0x23c26cac5dd1af9 0x365e22380f3158a 0x36662ab899b0559 0x2a5a6cdc36d0f11) (w 0x18254bc17b095a 0x109c2298461133a 0xc5417089a90c86 0x367649088ca80c3))) (q (q (w 0x16b26cfc0e10b9d 0xb2464e4da189b2 0x82c6d1c7d9193b 0x16b26d2c7a7103a) (w 0x2364490852d12be 0x11bc40c4da78fb2 0x36a604a812a88df 0x17ec44982b11316)) (q (w 0xc544d486431afa 0x1d8c40a87ef1242 0x36ae3ec82c90f4e 0x12b4694c1831a51) (w 0x36be0f88aae9b5b 0x152a303c6070d45 0x79c2658ad9057a 0x162440c84ad03de))))) (q (q (q (q (w 0x166a351c16f0b06 0x1a8c3b284ad1b5a 0x206423781b30b66 0x1532351c1a51b4a) (w 0xe826d2c81b12be 0x36ce2a68db18982 0x7c46d985330ff9 0x36ce296881b03ce)) (q (w 0x128a6dac1e71b49 0x36cc2b34db7828e 0x26a26dcc7c10d46 0xf742238dbb889a) (w 0x704004803f0076 0x2c342b5859b02e6 0x36cc3e082c90b66 0x15b427587d91242))) (q (q (w 0x7063e086a31b72 0x1a8c0e0852d1b69 0x36743ec41c18f82 0x36940f284ca9b3b) (w 0x190c6ce852d12be 0x12ac10582ad1126 0x1a8c27581c1103a 0x1f6416487a7034a)) (q (w 0x39453f41c18f82 0x1a8e1ab836b1022 0x20442268d911b2d 0x192c4654d9788a6) (w 0x15b42dc86db1b3b 0x12b428585671b67 0x1f6449082c91296 0x36e61b185069b6b)))) (q (q (q (w 0x14643fe852f1035 0x160c19c87651542 0x36b46398cab161a 0x205c6da894b095a) (w 0x262c34d4db59032 0xabc6c6801502f2 0x224c4ce88c91a6a 0x16cc3b187ef0c4e)) (q (w 0x2cdc40e820b0592 0x1e9c3ec881f1242 0x185430b8d82966f 0x5404780290bb6) (w 0x93469a82ad055e 0x26dc10586271126 0x207416487630fde 0x145c1b285069b07))) (q (q (w 0xed450988109b7b 0xabc2ac80d101ca 0x1ff44e48893133a 0x16bc4af856d0a5e) (w 0x2cdc6c182650b62 0x82c40c87d90592 0x1cec59bc7a7103a 0x36c26c1c1df1b6a)) (q (w 0x142c6d8c5451586 0x14cc3fe852d1036 0x2b8c5168d969b6b 0x11944088719079e) (w 0x15a46da85bd08a6 0xb242d988170ada 0x1ff4296881b09d6 0x13c46d54a2d8a66)))))) (q (q (q (q (q (w 0x365e3ec82c90b72 0x365c2b68a2d0acd 0xb2418a86451252 0xe3451a4a2d8fb2) (w 0x15a251ac817093e 0xb242858a351b66 0xe7c360856a946b 0x2b8c51a8ac31b62)) (q (w 0x16cc40b8a2d1026 0x14b440d84eb0fb2 0x1b1a360c5330ffa 0x7b41cf4a2d8a16) (w 0x31dc2a686c70712 0x205c360895f164e 0x14b440d85330ffa 0x1d92360c5b309d6))) (q (q (w 0x1b1c2a6852503f2 0x257c2c1858118ee 0x1b0413289211b42 0x16cc40b852d1036) (w 0x1b066c1873b09d6 0x156c33585730785 0x13d4072898b0aae 0xab4157808f012a)) (q (w 0x189c449899d1a6a 0x82c16483150c86 0x15ce0f4854c8787 0xf0c490895f0996) (w 0x1d8c3f7852d1036 0x12ac3d3881d0fb2 0x30a44d443c389d6 0x28d62d98c2b0cd7)))) (q (q (q (w 0x7046c186c10785 0x27220e0c73b0f82 0x2312360c2c91ade 0xabc593c63d0bca) (w 0x2c341ee4d8381ca 0xc2c0e04d978ad6 0x16f427984368383 0xdec1f383c489e7)) (q (w 0x24a44a78b3a87cf 0x36ae2398bea9677 0x16ec1c183f51361 0x43623285bd021a) (w 0x70223fc33508fd 0x8cc06741c185fa 0x142c4a588189363 0x36c616485bd13be))) (q (q (w 0x8d411b86250239 0x2bbc223821d02e6 0x24a40f38db1089a 0x39440880d10c8a) (w 0x224c15780d30e32 0x1f6416483170c86 0x36c63e081c10406 0xf0e59b83c30e75)) (q (w 0x1cec3e081df1b62 0x1c640698a60966f 0x284c08888a09b63 0x4461b585090ac6) (w 0x277c04780951b29 0x189c4498929049e 0x248418a86430c8a 0x1fbc29d854d12be))))) (q (q (q (q (w 0xb243d38763102a 0x35a44efc8190fb2 0x6940888819035e 0xb246c188111b46) (w 0x4463e082030fb2 0x292c19c84db0a99 0x298425680d10d06 0x14cc29788191036)) (q (w 0x360c40881110ffa 0x80c40b81471026 0x4463e087d90592 0x1c644dcc0d31371) (w 0xb2410181111ad3 0x27e2088c7c10fb2 0x27e63d386f31a96 0x3cc47889b50191))) (q (q (w 0x69428485631426 0x85411b82331b46 0x80c3ec82c913f2 0x3c4509423786d6) (w 0x1f0411b821d00ea 0x6bc6d342378382 0x80c11c823313be 0x2b8c23b41af9032)) (q (w 0x8dc0d7821d15de 0x27e408885b3102e 0x1f641648d831022 0x6be3e081c10406) (w 0xdac2568daf0a11 0x6bc40d852d1032 0x1f641648d831022 0x6be3e081c10406)))) (q (q (q (w 0x1d9400281831811 0x12b467f89b1043a 0x14cc29788191036 0x27e408881af0ffa) (w 0x1cec59b87d90592 0x6be3e081c10406 0xc5451b826f0219 0x224c2fc86430da6)) (q (w 0x34c23282af0c7a 0x1e9c3f781af0e32 0x1cec2a887d90592 0x4363e081c10406) (w 0x2984072872f1021 0x44408688131b62 0xb2439d89f9166e 0x1f040e082030fb2))) (q (q (w 0x1cec3e081df0786 0x44604a85ce821b 0x4320d7c8e91aa9 0x119463f410d8616) (w 0x4320e0c2d301a6 0x334c40c410d85fa 0x6840cc881b0a5a 0xbd43b2423783f2)) (q (w 0xc5c3ec43c385e6 0x17e626e8cea8ac7 0x23a62998aff0ff9 0x14b440c851d1b1d) (w 0x23ca4dacc671036 0x20841e188f383f2 0x27e62b689be93bf 0x15a2273c4e70a99))))))) (q (q (q (q (q (q (w 0x39432188fb1746 0x11f413288110632 0x20c2e48245089a 0xf0c0fb87650b0e) (w 0x75408a4245846e 0x60c2568bda946f 0x2cde163897e94c3 0x1cec38c80d30fb2)) (q (w 0x17dc069810e9747 0x34c59b410f8c8a 0x170e2e1854a8bef 0x207a4efc9df1025) (w 0x17242b6857f0c7e 0x21dc408847d13be 0x190c32385fb10fe 0x9b441088130632))) (q (q (w 0xc46436831093bf 0x2064256894915b1 0x8dc122881b0a5a 0x43441087c103d2) (w 0x149a122c73b0fb2 0x13e419c881911d2 0x205c2e285670712 0x168c26a8b6a8b8b)) (q (w 0x15b42bf855d103e 0x111c22283cf0b8a 0x171606880e51022 0x3942e2847d1021) (w 0x190c323887f165a 0xf0c17a87d9062a 0x248427089608b8b 0x17161e185c504ca)))) (q (q (q (w 0x2044222855d0995 0x135459680d101ca 0x207c3b285a30306 0x17242b6857f0b0e) (w 0x2b9c04783e68abb 0x20440728877086a 0x1574226847d093a 0x17ec47d887f0d1a)) (q (w 0xc5432186470c92 0xf9e4da8551102a 0xf9c132893b1241 0xf9e3ec87a70b8a) (w 0x205c29084e70671 0x2984333833889cf 0x139c40d852d1032 0x172c2c285870eca))) (q (q (w 0x20622aec8170b92 0x152c40d852d14c2 0x17162c385bf0eca 0x307c13285af1241) (w 0x17142b483b5086a 0x11f45cb881101ca 0xb044da855d089a 0xf9e3ec881707ce)) (q (w 0x204c2e2c4871b6d 0x111c40843e787ce 0x1292333c0d101ca 0x9141f348e9828e) (w 0x434410873b0f82 0xf0c2098764848b 0x121c11bcb85046e 0x1e9c39d882113be))))) (q (q (q (q (w 0xf9e4da855c8787 0x1e9c1f382c1035d 0x352c379810d1042 0x15760f983a0835f) (w 0x1cec6a583c3035d 0x6be3e0810d0de6 0x12741da88e706a1 0x17ec4a78687086a)) (q (w 0x204c07288770bfa 0x113423e84871022 0x1f041228d4b035e 0x434410873b0fb2) (w 0x1b9a0d7c7c11746 0x12b440c424588aa 0xb1c18843c38a5a 0xfac2be49b581a6))) (q (q (w 0xb042e4882087d7 0x34d40ca86108afb 0x207c49085a31192 0x20741058763102a) (w 0x1f6416182c50f4e 0x14b461088188c23 0x132c0d0895f0eca 0x55a4efc4a902f6)) (q (w 0x9ac047809514de 0x16344ef8c8904a6 0x15f42b685570c22 0x17ec313899d10fe) (w 0x82c41086430c8e 0xb0c16287a7103a 0x23cc409457d8fb2 0x7dc6108d6a91e7)))) (q (q (q (w 0x277c479876493bf 0xc6449085c90b1a 0xb0441081df0afa 0x2e1c3b2457d8fb2) (w 0x14cc40d881903f2 0x15f2479c9df0a5e 0x20622bec73b11d2 0x20441b5844516fa)) (q (w 0xab406880e50cce 0x190c449899d055e 0x15f447983170ffa 0x2074105873b0fb2) (w 0x2ca22bec8210f4e 0x4ac2ad809509ea 0x3844088445076a 0xab406880dd01ca))) (q (q (w 0x17ec449899d165a 0x207410587630fde 0x1f043ec87a71392 0x206c296817889eb) (w 0x6442eb84e70caa 0x18442c6858b0eca 0x189c4ce887f0aae 0x1d8c40a86430c8e)) (q (w 0x1e9c40e820b03be 0x15b43ec82c3058a 0x18466c087d889cf 0x18442c68bf50ec9) (w 0x17242e58d6d09ce 0x20843e084f50582 0x13942d844e7821a 0x15f427346118536)))))) (q (q (q (q (q (w 0x6bc39d810d0f82 0x1844291876489cf 0x82c4dc873a8c23 0x1f6416387a7103a) (w 0x1f040d784e70e32 0x1c6411b857c89cf 0x190c44982af01a6 0x1cec3ec8821062e)) (q (w 0x2bbc179821c846f 0xabc072881107ce 0x248418a86431126 0x1f6408688210f82) (w 0xf0c2b243e78406 0x87430880751036 0x15fc56885c905e6 0x43441084f507ce))) (q (q (w 0x4343e082371ad2 0x139c101873b0fb2 0x8d411c85c8846f 0x47467285cc8787) (w 0x1c403381730472 0x896112821f0012 0x19c08e81dd19c9 0x12bc616800900e2)) (q (w 0x8942e485cb0abe 0x8dc16082c70e32 0x43441087c109ce 0x6bc40e42258fb2) (w 0x1e9c3e082030416 0x352c1368a68835f 0x1f6437987a70e76 0x2042112c1af044a)))) (q (q (q (w 0x8de39d847d1b06 0x8dc38c810f0ac5 0x2cba087c44d0e76 0xeec216423781ca) (w 0x253c3438435093a 0x207446285fd0bf6 0x9ac0b286771276 0x2054132892104de)) (q (w 0x39405f87a70ec6 0x204c11b83190fb2 0x1c6423e84871022 0x43c16282c70586) (w 0x43e226873b0fb2 0x11f440882370631 0x1b44620423784da 0x8dc38c82c701a6))) (q (q (w 0x6bc112810f0de6 0x43441087a70f82 0x1722086c73b0fb2 0xc2c086410f8afe) (w 0x190c4498a02821b 0x8961778764835f 0x16e2086c2fd0219 0x206c6d0856d145a)) (q (w 0xeee2b68aa6846f 0x193a1f3c10d0619 0x26a4213817908c2 0x207461582e100c2) (w 0x2de46c888f0885b 0x2b942858aad18a2 0x12be3e082c9095a 0x208440a87ef0859))))) (q (q (q (q (w 0xb2422989a2885b 0x13d65ba8c5a89cf 0x139c408456386d6 0x10b425684af0ac6) (w 0x206c18a86451252 0x14dc3fe88190a62 0xb24409878b0a6a 0x207c49087c11042)) (q (w 0x10b61f387d9021a 0x2f02257c4ad1869 0x1194408871906d6 0x1ff45a4844d08a6) (w 0x14d429b881b1032 0x10b4164878b0a62 0x208408687c11026 0x2eea216c3e70fb2))) (q (q (w 0x12b45f28c3d1a06 0x207c4908a3489cf 0x127a2bec8210fb2 0x139c2be861197fe) (w 0x206c40c87fd18a2 0x205c29885350a6e 0x15b45ea457d8f16 0xf9c2be842c8c9f)) (q (w 0x208408687d90592 0xadc2cd43e78f82 0xade2568b0d0ace 0x2072216c9450499) (w 0x15f6101820b056e 0x206c3d38817085a 0x1ff429a88190a62 0x15f453446678a6e)))) (q (q (q (w 0x17746be85bc8afb 0x316c047850b004e 0x1b4c351824f1762 0x18e44498af10bc2) (w 0xadc10182ad0c7a 0x205c40a87ef095a 0xf9c3e087a70ec6 0x2064298881b1042)) (q (w 0x1e2c29b87fd0a6a 0x21fc4df4677821a 0x12a431c84cb0da3 0x30ac1058d99055a) (w 0x1f043d38677103a 0x5ec0bf881f1026 0xf9c3e087a70cce 0x2042333c10d0f16))) (q (q (w 0x1a8c1b586811ae2 0x1a8c4d6824c8cef 0x205c15b89430406 0xed450948f39042) (w 0x1564408894581a2 0x18dc35984311406 0x30ac1058c890c52 0x207c41088f3103a)) (q (w 0x1e9c33381a503c2 0x206c40983e70f82 0x1ff429a88190a62 0x10c6086878b0a6e) (w 0xab431d85e303c5 0x205c15b82030bc7 0x2064298881b0f82 0x1e2c29b87fd0a6a)))))))) (q (q (q (q (q (q (q (w 0x207410585e28c77 0xf9c3e087a70c76 0x18f22f1c10d0f16 0x92412582ad0c02) (w 0x1cec21887c10bc6 0x290c40842498f4e 0x80c351836b0d02 0x208440b82b71286)) (q (w 0x1b4c23085ba8bc7 0x82c347899d0a26 0x178c40e8c2b1b1a 0x361c34d86a702f2) (w 0x10c412481a5034e 0x1f043d38763102a 0x2084409873b07ce 0x14d440c85311036))) (q (q (w 0x4343c585370ffa 0x9d42be4249903e 0x205c0a286f31a96 0x2064298881b0f4e) (w 0x207c29b87fd0a6a 0x15f630e81e28863 0x1d9408f81cf1975 0x29a208fc9b1010a)) (q (w 0xce4524811f1a96 0x15f40bd8a9717b6 0x2f9439d87a7102e 0x1ff4298881b095a) (w 0x80c29a88190a6e 0x14c440d8817056e 0x14dc3fe85351032 0xb4c38c84310582)))) (q (q (q (w 0xf9c39d88210492 0x47e3e0810d0f16 0x267436189350b45 0x1a6c35081791b1a) (w 0x14d43b188150bbe 0x30ac41082cd05a2 0xadc0be857c856f 0x1f0408f881d0416)) (q (w 0x207c086878b0f4e 0x150c5dc411f8492 0x4aa15bc4ad15ca 0x188430181e30496) (w 0x5e415b8d8d0d72 0x361c191869b03fe 0x1d8c40a811f04ca 0x2064298881b0f4e))) (q (q (w 0xb44160881f0a6a 0x92416987190862 0x1e2c1f3873b1042 0x250a08fc7c1021a) (w 0xade410824b8cee 0x363404780951651 0x18a42f286b3025a 0x4b63b187ef0c5a)) (q (w 0x23c04a82731379 0x207409682531912 0x6ac15482a5056e 0xb3408f81a503c2) (w 0x20543f7824905a2 0x20843d387c10ec6 0x14d440c88130e76 0x4343c585370ffa))))) (q (q (q (q (w 0xa646d0411f903e 0x233c2ab86f30ada 0x132c2f286b50952 0xab40bd863d0c72) (w 0x14c44af881b085a 0x9942d842498416 0x12bc40e8249054b 0x257c3d385351032)) (q (w 0x9263c585311036 0x1acc34d856d1749 0x9942fe85df1b42 0x1bcc59c88cf04e2) (w 0x82c16882cd1816 0x1e9c40c84af103a 0x9c640a87631042 0x12a4347856d1a65))) (q (q (w 0x141c284850b0a32 0x19dc1388249034a 0x257c257881d0416 0x206c40c87fd023e) (w 0x1f0429885350a6e 0xf9c086878b0f4e 0x47e41088130e76 0x139a124c0dd1b3d)) (q (w 0x29da138c4ad15be 0xab444986d31852 0xade0a484a48553 0x9cc0ab442d8e32) (w 0x23c04a8d8d04d2 0x4b44a386b51912 0x7840d581a70c72 0xb4c06982a91406)))) (q (q (q (w 0x1cec410881f085a 0x2074105878b0a6a 0x29cc18e85b0825b 0x1ff4138812d12be) (w 0x14d429b881b1032 0x1e2c3d388170a62 0x4460478110825b 0x6ac0bf817d0411)) (q (w 0x4b408f4157834e 0xbfc1f3810d0f82 0x19540bc411f87ce 0x1454572854a825b) (w 0x14d440d88190413 0x47c086878b0a62 0x20741058c9484d3 0x9c63d387c104d2))) (q (q (w 0x207410581e111ad 0x1e9c3e0827104d2 0x1f64490810d0f16 0x14c45aa881a84e3) (w 0x155c1f5855a8553 0x177c32a86bf02f2 0xaa440c431d8bae 0xf9e3c582a98a6a)) (q (w 0x32a21f5c11f021a 0xfac138442d895a 0x2e5c26d8d6084e3 0x14542e585c70912) (w 0x14c429a881b1032 0x4343c58269102e 0xb1c38c82c1023e 0x9c63ec87c104e2)))))) (q (q (q (q (q (w 0x9c21f5c5351031 0x47c086878b0552 0x896175822484e3 0x172c2e383fd0b25) (w 0x1ff428a8a71044a 0x14dc134881b1032 0x1e2c40b85310a6a 0x896138811f021a)) (q (w 0x1e2a134c9230b91 0x206c08684318a62 0x9c408f82250512 0x47e2c285c8821b) (w 0xac2112cd4b0e75 0x39459d41238246 0xc1c086427188a6 0x12b435184f489cf))) (q (q (w 0x14d429b88190ffa 0xc5432188fb0f16 0x139c40987c10592 0xc2439d44f59042) (w 0x13d608684f50a87 0x16e434c84ed02f1 0x18432289291aee 0xb2440e83151352)) (q (w 0x1fbc40a87c11026 0x207c41084f51856 0x20640d2824a80c3 0x92e29b87fd0a6a) (w 0x92c52f85631021 0x14dc40c87fd095a 0x139c3c587c10a6a 0xc2441088130e76)))) (q (q (q (w 0x114c47b424b821a 0x34b447844ed8592 0x111c5ad808501e6 0x119438c836b17ce) (w 0x13b440888f7089a 0x14d429b88190ffa 0x204c08684e70f16 0x207440f87c10592)) (q (w 0x99413f86f30496 0x186410881f00c2 0x92e072890d04e1 0x9c6143828b0ec9) (w 0x13b60e581d70a0d 0x13d608683070f15 0x30e22bec08711d5 0x34c38c811b089a))) (q (q (w 0x7540a7812901a2 0x434146827103a6 0x190c2fd873b00c2 0x1f0441082c9062e) (w 0x191449482370fb2 0x1f0441082c9062e 0x369440d87d900c2 0x13d429887d900c2)) (q (w 0x184184810c80c3 0x1d940e98c4680c3 0x5cc100854a829f 0x18428a81df02de) (w 0x8445df41d589ea 0x137446f4237895a 0x77c104814f04e3 0x18427a81d5197a))))) (q (q (q (q (w 0x53e27a83eb1aea 0x53a0eac5230d8d 0x18627a80610552 0x1c640a7c473093d) (w 0x35bc408812901a6 0x1cec03087c10bf6 0x1f046bd810d0612 0x2742104c8210fb2)) (q (w 0x13d636d82a98c96 0x1e2a2c9c5fb1af5 0x171437945e38a6a 0xc64163827f0e32) (w 0x35bc2a14601862e 0x18408686010c86 0x1f043ec881f0412 0x180610c8c368a87))) (q (q (w 0x150c4088c1b00c1 0x139c1f340618412 0x31e2030c0610412 0x14cc405420988a6) (w 0x32cc3eb43e790ae 0x150e137870e89cf 0x18764338453105d 0x1b0c18a85b50b49)) (q (w 0x18e61de85588c43 0x17f231dc60317b9 0x17ec5ee46679676 0xca420646778c86) (w 0xec432c468f864a 0x9ac18c46a38836 0x26448f8a9a8d4f 0x1bce22985ba8d7f)))) (q (q (q (w 0x25c240bc2db0e2d 0x74c68248d78346 0x295c5ee48f183b6 0x23de296882a91e7) (w 0x2eca31dc63b0d21 0x14b4404491f8c06 0x7ec53949478a66 0x26b61de8b829347)) (q (w 0x217a4d8c0d514b1 0x26e624e83b30842 0x1ba24dec4e109a1 0x1bb244ec9d7113a) (w 0x1b824efc9d7142e 0x285e2018d4b011a 0x34ea516c1b51975 0xa4c2d74a358016))) (q (q (w 0x146c6dc4a438b1a 0x2c2c22a8a5694b3 0x298662f850094bf 0xad2537c65d0679) (w 0x11544d84a978676 0x2ab648b8bdc9363 0x202256fc84b1985 0x217a572c5370a62)) (q (w 0x2f743a34b2d8752 0x29062268a40965f 0x1d3259bc3710a0d 0xb6c4304b399a3a) (w 0x3544154b758e46 0x117c32c4b7d8e46 0x214065445f88c6 0x247e48f86da9747))))))) (q (q (q (q (q (q (w 0x2eee12981e10565 0x2f063ff80db0e2d 0x16825eac1a10401 0x151a60fc4b70966) (w 0xb1c43945478332 0x204404c87a8986f 0x1a8e2ef86a298bf 0x16dc2dd838316d1)) (q (w 0x2da611c870a8707 0x1e7a63cc4ad1311 0x20c0624c9581ca 0x20c17981189967) (w 0x3cc07887608107 0x27764ee88589987 0x1342672c4dd0a99 0x17d40754d1d869e))) (q (q (w 0xea43e640eb8baa 0x17d604f86408bab 0x34b613784210b4d 0x20322a1c5430e4d) (w 0x3002699c7a504de 0x24fa69dca8f04de 0x3434b4d618842 0x1a5234bc00b000e)) (q (w 0x35a60058007001a 0x35ae10583bd0ab5 0x20a2508c0e91421 0x319a6b6c85b08a6) (w 0x1d44684d6f83a6 0x176a6bac5650ace 0x2982074c0e701d2 0xa126c0c3390a36)))) (q (q (q (w 0x160c2d6492d925a 0x360e22a87128b5b 0x28d26c6c28d1ab9 0x36460d08d8f8396) (w 0x3656385800d1b2d 0x36663e588c50e89 0x33f26cfc1fd19f9 0x282a177c2ef05d6)) (q (w 0x365a6d1c17305d6 0x23143a64da78e16 0x36c61d688609b5f 0x36644144db3901e) (w 0x18dc2f08bba9b33 0x369a6dac5fd0bfe 0x1da26d3c00d19fa 0x1da6006800b000e))) (q (q (w 0x35a26dbc51514e1 0x3943e84847908e 0x209c3b44d69905e 0x250c0e88bb08ed3) (w 0x36fe0458a789b73 0x370638b8465101d 0x316a6e1c4230dc1 0x6c4cb4dc586d6)) (q (w 0x372638589489b8f 0x21da6e5c5150c61 0x29d26e6c137122e 0x3944184dcf86ae) (w 0xd245404dd18fa6 0x2c405a815e9503 0x2f261768bc89ba7 0x1f4443381c10e4d))))) (q (q (q (q (w 0x375e1a484169bab 0x19fc3368d9b1149 0x2b641a48c8b114e 0x2a065408c5c914f) (w 0x322e00580071a15 0x3392674cce90f85 0x2f2419141ff83fe 0x3543e14d0b828a)) (q (w 0x29e443b871a9b37 0x6140d084ca9bb3 0x37760ad85089bb7 0x2f9a34bc71f0d2d) (w 0x377e19a83651552 0x378637f84231035 0x378e37584230f81 0x3492574c04d15d1))) (q (q (w 0x12ec6a64135826a 0x285e1238a169a4b 0x2d9a623c173188d 0x12d43034b67896a) (w 0x5560aa8156896b 0x4d20abcc1f1435 0x1a0c6ef413580d6 0x286e0e88a348c0f)) (q (w 0x248c2e489c70b21 0x71c1564d4d82ee 0x33d667a86fe9bbf 0x1ca26f2c1b90f81) (w 0x116c3884de781b6 0x109437e4de98f86 0x282441d4deb9032 0x1f0421087c49413)))) (q (q (q (w 0x20f46ea874a8f83 0x1d1c6df87229bab 0x36fe40d87cd0dfe 0x37b641f84211041) (w 0x23ec1578b3d0dcd 0x6744534b3d9126 0x229e62b8c5d1bae 0x2c0a62bc3d50881)) (q (w 0x2f3419c4b0385a6 0x37c629a88549bdf 0x1c4257cc45b15f1 0xab26f9c7c31766) (w 0x11344504df5834a 0x108441c4df7876a 0x1f426fcc85f1036 0x321c39e4dfb8f82))) (q (q (w 0x37cc3994dfd8b82 0x38060ad8b249bff 0x2a762298a9d0de5 0x380e1b58aa916b5) (w 0x17d2702c0f31655 0x113456640a5814a 0x17d62258447076a 0x2cca566c1bb1afd)) (q (w 0x360c3ed4b338a82 0x360e23e84449aff 0x21ba703c0470ba1 0x108440e403f807e) (w 0x3826462874890df 0x372c4f681cd188d 0x5744f6859a9c17 0x38360af815b02d6)))))) (q (q (q (q (q (w 0x2707c27f1471 0x15bc5e74e11860e 0xe72709c2c9179f 0x11943894e159756) (w 0xb4c5e74e178fd6 0xbde11d82f69c33 0x386e03880730ad5 0x12aa70eca490919)) (q (w 0x30ec5f74e1f949a 0x38864ec88b097df 0xd845624e23835a 0x141c27681be9c4b) (w 0xe72713c3070a96 0x15aa19fc33f1152 0x1102454c21907b2 0xe245f3436786ce))) (q (q (w 0x1146364e29866a 0x2ff40af8c5c98db 0xdd2588c3491622 0xdc4220436786ce) (w 0x267c2aa4e2b86ea 0x280c4cd855a9c5b 0xe240f5854a9337 0x229462e89591626)) (q (w 0x2c660438b189627 0x2c42112ca170449 0x285e44288a506de 0x1eca1aac34106a9) (w 0x2bc63d4e2f8f36 0x38060b48e0098f7 0x2b62718cc5102bd 0x57c628815902ce)))) (q (q (q (w 0x4c46494ad998a2 0x38d62b789a89c67 0x57c7004e3785b6 0x2f5e07e8bd69c03) (w 0x21a271cc133155d 0x13e41ce4e3b98c2 0x31de6958c769c7b 0x128271fc1410941)) (q (w 0x3ec34a4e418286 0x11434a40f781ee 0x390e2568c2c81f7 0x2ca2722c51515e5) (w 0x277c3d04b298656 0x379e6f3883093bf 0x391e4a3852f10a9 0x105a724c2750df9))) (q (q (w 0x1c82725c01f0036 0xb4c38b871b1a26 0x17f431b894f0562 0xc5a726cc871bb2) (w 0x393e2fd864312e6 0x25f2728c0e50869 0x39560448e5384da 0x29747284e578dd6)) (q (w 0x136c5274e5990ee 0x1cd2294cd2b0a52 0x396e2e089d10252 0x1f6c6438e4f0251) (w 0x17046b34e4f8e7a 0xb4c6b34e5d86b6 0xea43e24e5f81b6 0x398e13a89ce9cc3))))) (q (q (q (q (w 0xc2c732cd630001 0xe3452484949ccf 0x399c24acaeb095a 0x15b459e4e699a72) (w 0xb4c46589a90c86 0x10540438e4c9cd7 0x18f457886e7076a 0xbf40008999035a)) (q (w 0x2f0440386c10fae 0x203c3ff87390e2e 0x1ec41378e6a9333 0xc1c299872110b2) (w 0x6b472e4e4d8b82 0x231410186669cbb 0x170472e87451a86 0x357c5a346678592))) (q (q (w 0x199c0008e4d168f 0x199e734844d1332 0x1a0432586031cb5 0x170433387e31a26) (w 0x393c2268e691332 0xbf473246679cd2 0x36ba333c6671a87 0x216c68986810c06)) (q (w 0x199c4188de7089a 0x1254734844d1332 0x3554044886c8ccf 0x266625c8ac090db) (w 0x2486c90d1675 0x2ea45274ac18a6e 0x199c24285291332 0xcbc198848c8ccf)))) (q (q (q (w 0x344e2c18aa69677 0x152c2a281cb17a9 0xf04246838d0a0e 0x12366958b3b07ee) (w 0xc242468c7b1c85 0x399c33382a30616 0x199c66d448d85fe 0x1f5c29987e29677)) (q (w 0x20a429987fe97ab 0x35566b98e5099b7 0x2bac256838d1c39 0x1914449890c9ae7) (w 0x323407289d10c86 0x199c24682c9089a 0x12343338ccc891b 0x12343338cee891b))) (q (q (w 0x3941f08e50891b 0x243617e800087c3 0x1dd26aac3b51aa9 0x350a3bac38709da) (w 0x1236333848d1ae6 0x2cea272c4e51845 0xc243d2448d891a 0x26064c08dee8ccf)) (q (w 0x251e4a38e47100d 0xed455d4b3b891a 0x142c52488ef1552 0x2aee2268aeb095a) (w 0x232a611c7d70592 0xb243f24daf84de 0x12346118abb0a5e 0x125459d4abb9676))))))))) (q (q (q (q (q (q (q (q (w 0x2cec6b98abb056e 0x1ffc2468a3e9577 0x12f45274abb9576 0x2bac62484951ae6) (w 0x232a55dcabb1676 0x16ec2b685af04ca 0x308e0438e589677 0x1592125c6370495)) (q (w 0x36ca6f7c5ab0982 0x2246c48d1576 0x6b44ed4abb8616 0x1bc440382c704fe) (w 0x1f5c4068bc10e2e 0x21b418387a493b7 0x1ce44ed82c70002 0x1f5c5e087170de2))) (q (q (w 0x187c1e3890493b7 0x251c24682a3090e 0xd161a288c28c3f 0x2b60568d550829) (w 0x224c47d8d110561 0x2b469983150c86 0x201c39c82c713b6 0x2b62e087d70e2e)) (q (w 0x1134056853319d9 0x2b6733861f19de 0xc561e38d2b172d 0x1054616806d0ad5) (w 0x123418a80ac8c3f 0x14cc41b40ad928e 0x244409343159002 0xce41848c549187)))) (q (q (q (w 0x12f41c68bb50616 0x2ce57584ad0166 0x24462528e3311bd 0x2ce24680b30159) (w 0xd0c1da8c23082d 0x2ed419c81a31302 0x2bac25684bd071a 0x2cc0d1c48d089a)) (q (w 0x2ed42474981815a 0x276e57584ad071a 0x24143ff8911147d 0x324a488c48d104e) (w 0x1cf451f88df0afa 0x121c38d82c71222 0x1ffc3ed8823120a 0x2b42468981104e))) (q (q (w 0x68c28a8ce68afb 0x15f4059848d15d6 0x2cf44db40ad815a 0x1f7438e80db058e) (w 0x2412059c57f1046 0x15f66af81a389be 0x24462bf88278b56 0x99405984d913d5)) (q (w 0x11342bf85ab1276 0x2ce24680ad1222 0x357c05984df172d 0x1234056857f0b56) (w 0x2baa059cd43015b 0x8461e49118a2a 0x12b41a18bdb082e 0x44888ae49303))))) (q (q (q (q (w 0x123405680b305fa 0x2ce5728000815b 0x1f92246c5c1055d 0x14cc3e548b7916e) (w 0x1b2259ec7bf147f 0x124459e83031ac6 0x1f32248c0ad19f6 0x203a364c7cb0a5a)) (q (w 0x12542484817902e 0x1ccc6ac8dfe8923 0x12563e187d30e22 0x2b4294830319ad) (w 0x2ac5f145298922 0x251c2948e649783 0x1efc73087cc8a53 0x26f60c189bc9847))) (q (q (w 0x31561a7818b09a5 0x35cc3e483c7149d 0x32b405685290922 0x2b043df4ce7815a) (w 0x33be1818ce699db 0x26641808981149d 0x12146778ce70a52 0x12162948d730922)) (q (w 0x2b43df89111989 0x2b43df8a3f090a 0x2b41818e64815b 0x14a632389e88923) (w 0x2162488c26f12f9 0x260419c49998a66 0x2ed424184bd0606 0x121425689db15d6)))) (q (q (q (w 0x20e24edc491015a 0x192c4f44a3f8a62 0x12441818980976b 0x2b41738931172e) (w 0x3722242c48513b6 0x25f439c449199fa 0x260629b87be9263 0x2b624283010159)) (q (w 0x2032242ca0f1019 0x14cc42d49999332 0x270c36b49db901e 0x19b452749c395f2) (w 0xe5e1cb867a941f 0x141a33dc95b0d01 0xc61b483930062 0x8966a582250e61))) (q (q (w 0x10221c9c3210401 0x7ec0004ce7951a 0x33ee22d8e5e99df 0x34463b885831b29) (w 0x10326a5c6030255 0x245c206488b9116 0x1e9458787389aab 0x23fc3734d598ffa)) (q (w 0x49c43b8d448dcf 0x35ce17d810c9a8b 0x16626cace4b1621 0x16665538d5d047e) (w 0x283a5c0cb810871 0x8fc14e4a0f88e6 0x190c2fd8a789b93 0xd2e05a834a9bff)))))) (q (q (q (q (q (w 0x2e270ec0690239 0x26ea719c0030012 0x26ea02fc3e900be 0x29f202ac3f300aa) (w 0x162c55343f387ae 0x1b1c0eb8a729377 0x390e30188ce83af 0x15ea723c5a50d9a)) (q (w 0x285c40e457b8d7a 0x13041ce4e4b8842 0x393e02586849c9b 0x102a72dc1370fb5) (w 0x247451c48b99172 0x102a72ecd270ade 0x6242694927924e 0x39862b78a389cbf))) (q (q (w 0x1afa6aacd55024d 0x1afa733c20b01a6 0x8ec2e44e698416 0x1032735c58d0b5e) (w 0x2ab42064bad975a 0x297652e84389cdb 0x2c3a652cca51629 0x82c3e64e6f8416)) (q (w 0x82c07286be9ce3 0x11ae471846a9ce7 0x238e0788e1d0889 0x1e8248bc9170811) (w 0xac270ec6ed011a 0x277a0e4c1c9038e 0x113421949df913a 0x39de24189c69ceb)))) (q (q (q (w 0x1eca673c20b19cd 0x82c1294e79860e 0x28c62438a309cf7 0x16fc73eca071209) (w 0x136456d4e7f893e 0x30162918c0495b7 0x3a060728a5d1189 0x163461381d71009)) (q (w 0x2a843b64e83954e 0x3400580070a42 0x3a0c0eb86c719fa 0x26ec61384bf0b1a) (w 0xef421a400d954e 0x1f14396871c8edb 0x35143e149bb8fba 0x34cc3eb4dd99bb2))) (q (q (w 0xd7c30c81b09d07 0x10e40e2802d06fa 0x2bc415982af1ca2 0x156c35c86b70bce) (w 0xc0c000402d81ca 0x716094873a8363 0x1272030cd7300c1 0x8ec120461988a6)) (q (w 0x35ce26085aa8483 0x16c2148c2910b59 0x25f22d6c5ab1b92 0xbe40864dc9844a) (w 0x3a1e3c183389d0b 0x282a744c455086d 0x10c2505c1730b1a 0x432218c10d0606))))) (q (q (q (q (w 0x9c43b24e8b8606 0x14542e382e305ca 0x220e26a88829d1b 0x1b1c2a2881f1242) (w 0xbe43ec8e8d0ada 0x206c2558515021a 0x220c2a24e8d8862 0x71606881c49107)) (q (w 0x20841378c2b134d 0x23e41dd85b89d1f 0x20842858e8f103e 0x357247cc2c10fb2) (w 0x34144788e91934a 0x30ac44148f1903e 0x1f6447c88f104de 0x2b14013804e91e3))) (q (q (w 0x25f43fe8111073e 0x64439d85d70a6e 0x1d9416c82d5060a 0x142c27c85191d1e) (w 0x20541378c2b1106 0x12ac3c587ef0ec6 0x3a3474287d91042 0x1e9c218881b1d16)) (q (w 0xc140e242d5821a 0x34120e2c10d057e 0x7140da84fb134a 0x17ec4ce85570406) (w 0x12a440e83190c86 0x3a1447887d90956 0x357408687a71d16 0x206c74682d5103e)))) (q (q (q (w 0x357413283bb0862 0x10c440d82d5103e 0x8042188da4838b 0x3a2c0e2817302de) (w 0x1b4432342d59d0a 0x248461589e90a9a 0x1e9c10082d5103e 0x3a34218881b1d16)) (q (w 0x5cc0b78e850fb2 0x348c38c41c5838a 0x113422984651022 0x1e2c29b87fc85ab) (w 0x7ac1d042d99d16 0x114c6bc41eb899a 0x113424f881305aa 0xc6432289290b6e))) (q (q (w 0x43440f8c2b1242 0x30d416ac7d91042 0x14d440c88df1d0a 0x10c440d85450a16) (w 0xb640e28e8b0f16 0x30ac6c585c6838b 0xfaa266c8830ada 0x20621f5c78b0a2a)) (q (w 0x142c1f5853505aa 0x4343ec8921099a 0x137416c8e8b0f16 0x206c0e284d9103e) (w 0x71608682f90862 0x111216ac19f0195 0x11ba16cc5610576 0x13bc21b43eb8a6a))))))) (q (q (q (q (q (q (w 0xfac0e2446f8b7a 0x168c5da86cc87d7 0x13363ec84d50f4e 0x14d440c84ad1975) (w 0xfac15c82130eca 0x206c0e284cd0ada 0x434181878b0862 0x4367428921103e)) (q (w 0x43421884dd1035 0x434218895e821b 0x206474585e2821b 0x7142568bb887d7) (w 0x13361f58e8b021a 0x133425681990995 0x7161f5810d038a 0x434218854d1035))) (q (q (w 0x167c642410d838a 0x18bc04c8cb51a6a 0x19f435a89150d02 0xe1c1ce41c5877a) (w 0x10c606d843687d7 0x3a22266c2c71c41 0x15bc55544fb81b6 0x178e4ef8dc88ac3)) (q (w 0x1d1a368c3b1125d 0x341c222476385fe 0x19745a747658882 0x24404b80e30ba6) (w 0x211a048c3bd0812 0x1a52171c2e305ca 0x1c8205ac0b1016a 0x1cf23c5c85b08b6)))) (q (q (q (w 0x1e9e15a840b18be 0x1ff63e8826f0f75 0x204e3da8bdd0e91 0x207e41580e50f99) (w 0x18dc4948b430559 0x23c64808b029043 0x34d247cc20b1882 0x2486205890f921e)) (q (w 0x257e69a890b1195 0x2aae43b80e51701 0x1aba562c2991ab9 0x212c1448ac50c22) (w 0x1c04558883a8d5f 0x1abc43184250842 0x2d0e28b86c68d5f 0x21725c0c53510ad))) (q (q (w 0xc2c0008bb58a62 0x20745ca87009857 0xfe448484210856 0x172c5c4856d0582) (w 0x1ed4137859d13e2 0x145417f87e70612 0x21bc24e4cbb9856 0x1924380868d172a)) (q (w 0x1c944ba872d12ee 0xc143e7848907ee 0x1f9c18487b504de 0x25da437c44d05fe) (w 0x29c23e870112ea 0xbfc3f38417173a 0x32ec4378af7089a 0xc142ce830b1c16))))) (q (q (q (q (w 0x2cd2437cc2b0a2a 0x21bc40e89778842 0xc243da826f0a2a 0x2e0461582ff0fce) (w 0x2caa437c30b0002 0x1c9441680ef06d6 0x2bde425846508a6 0x20b25cace4b0939)) (q (w 0x2e542298af70f06 0x1a3429b88571016 0x219446586490a6a 0x1f3c185800110de) (w 0xc243da826f060a 0x20b2437c2ff0fce 0xe7c71c83570862 0x14dc40584a50266))) (q (q (w 0x1c94396864311f6 0x424f844d1a72 0x9bc18287cf0616 0xbfc3f383090f6a) (w 0x45c0886f1076 0x2e0400041338616 0x21be29b800c8863 0x4cc431830b0002)) (q (w 0x218c42586109703 0x2bda308cb810266 0x202c42b8b49119a 0x219416485370a6a) (w 0xc143e7830b0002 0x4cc43182ff0fce 0x218c43786111076 0x4ce18580010266)))) (q (q (q (w 0x27b46e581cb1979 0x172c0e685028c23 0x40998bb490df 0x313453a41338616) (w 0x26420b881c95ef 0xc1c3da8af7010e 0x14c440587990682 0x2e5c23e882d0a5e)) (q (w 0x212c4ba82c910ca 0x11343e781330e92 0x2d264ac881c95ef 0x20725c0c1331c11) (w 0x20b41b588a51026 0x215c2fd83071702 0x14b4321880b0f32 0x2bdc18b852f0a62))) (q (q (w 0x355257bc7cf0266 0xe8c06883b50676 0x215a1d1c4470882 0xe8c5cac36b0a5a) (w 0x1d2418387b50132 0x14c400043a38266 0x2d6a1d1caf70746 0x11c0258685172a)) (q (w 0x2bdc1d185310f32 0x2b1c72743a399ee 0xdac1a48b5b1442 0x14c4296879910ae) (w 0x33dc57b83a3103a 0x290c5fa8ade8747 0x25d438088631842 0xc5c432826d04de)))))) (q (q (q (q (q (w 0x17ec32189d10632 0x215c18387b51702 0x1f3c298852d0f32 0xe8e57b83a3105a) (w 0x218a342c5350001 0x25d6132826f1aba 0x25f2510c0991691 0x4cc3a48a2112ea)) (q (w 0x9bc539886292eb 0x25d64ba885c9443 0xc1c3da8a210631 0x204c62e881c9443) (w 0x7cc51086430bf6 0xc1c3da897503da 0x4cc25588570d0a 0x16f20f6c3a310ba))) (q (q (w 0x2eac432850b0592 0x2cac226847d073a 0x34c1b58725088e 0x2314094882d01a2) (w 0x17ec09987491096 0x25d632289290c86 0x28861b781bb0a11 0x14542e58a07172d)) (q (w 0xc5c43287250582 0x1d2442589d10bee 0x7b44ba87cf0266 0x7b61d1885d0f9e) (w 0x27c41fc8ad71795 0x4cc3a4884b1246 0x20724bac6430bf6 0x25d441688b51556)))) (q (q (q (w 0xc1c3da81330e92 0x17ec28a850706ae 0x2e224bac64311f6 0x25d419c83870d8e) (w 0x25d628a85071096 0x2eac65e84db1565 0x27a44314aab8a2a 0x2aac4ba88df09b2)) (q (w 0x32f24bac3070f6a 0x10324bac97503ce 0x134c40e833b0132 0x13fc1b283b514f6) (w 0x1c9423b8b2b088a 0x34407280d3105a 0x212c449891b0562 0x7bc0d281330e92))) (q (q (w 0x13fe18387b50376 0x207420a8dbd1355 0x23144098087105a 0x4cc3a4884b0256) (w 0x2194164830709fe 0x207227fc5fb12ea 0x17ec27f8813078e 0xc1c4ba88651af6)) (q (w 0x202c560885d0266 0x1f3c1d181ed07ce 0xe8e17e8ac083db 0x310404482751ab5) (w 0x52c539870110c6 0xb4c06984a50642 0x14c442e82b70e4a 0xbec3da81330e92))))) (q (q (q (q (w 0x7b43f382fd0002 0xc7c2a543218f9e 0x14d442e88570a2a 0x419088650a62) (w 0xc7e0f687e705fa 0x2dec59543219412 0x212c29a885706d6 0x394069882d0e4a)) (q (w 0xf9e099874901a2 0x13fe40e86af1529 0x1d241ce88a50676 0x1abe17d87b50266) (w 0x1d2419d834909fd 0x13fe17d87b50266 0x113439285151825 0x29fc57384fb10ca))) (q (q (w 0x17f44a786af06ae 0xf9c094853510ae 0x4cc3a483a31016 0x20b227dc2fd0002) (w 0x215c27f84fb149a 0x20ec19083e70a6a 0x41d1880b063e 0x1f3c0f687e705fa)) (q (w 0xc7e035860e83db 0x32a190c2f903d9 0x21c6eb406980d2 0x10e02188e287cf) (w 0x39b227dc26d0eed 0x275422544ff8132 0x7dc385460f888e 0x238e72d87d88d5f)))) (q (q (q (w 0xc5a4bacde11071 0x2ce439f49ab96ea 0x282618387a093ab 0x2aae14385831b41) (w 0x108c559c08d0815 0x125e1fe849695bf 0x29e257bcaf10869 0x325c02748f191e2)) (q (w 0x39442a986f29693 0x18dc4a78929055e 0x114c46280e50bfa 0xf6405884188de7) (w 0x11e434944198692 0x2e060fc8ce48d27 0x9a24e3c479138d 0x1272134c3310b16))) (q (q (w 0xf245e54b958842 0x12f450d4bb58662 0x16141e785689437 0x30ae1da8a929827) (w 0x2925c2cb850a95 0xcdc13440a58152 0x31061c68e2884d3 0x38aa1b3c96d06cd)) (q (w 0xcdc5da496d92da 0x2ed66af8bd0866f 0x18aa303ca890c0d 0xca402f4bd18006) (w 0x1e9e20187a680bf 0x1032626c4bf1cfd 0x2644754cbb8676 0x341e5b2840899ef)))))))) (q (q (q (q (q (q (q (w 0x1cc2691c4210799 0x23d45ca49f393e6 0x31d464b89589af3 0x2dc40698a629af7) (w 0x1496292854a94c7 0x104a6c5c3bd1cb1 0x321c6cd441385d6 0x368629b87fe9b37)) (q (w 0x1c2a6d2c5811bdd 0xc0c3e543c38786 0x14cc66d839701ca 0x35b26e5c5370002) (w 0x40fb8dcb18ce 0xc5429989470a6e 0x2bce2958af29b97 0x145c2a58d910a89))) (q (q (w 0x9fc3e84d919956 0x151c2654def8dd6 0x1794467454789ba 0x1ffc07287be919f) (w 0x35940df4e098e72 0x34fe69f8df29acb 0x37ce1ec821b0ad5 0x1e7a710c9f30e95)) (q (w 0x9bc42f47fd8ffa 0x3912714c7b30fca 0x76c5684e2b9b22 0x164c09441db821e) (w 0x392e229880e9c73 0x25cc38882db0fa5 0x2d762c38b5c9c9f 0x1aba725ce4b0ffd)))) (q (q (q (w 0x326422546af83f2 0xb244b54c99888e 0x396e1bd8a1e92d7 0x5c02d802b150d) (w 0xf743c48068950f 0x1422736c36b06de 0x381250dc5011436 0x23fc1594e0586da)) (q (w 0x39fe1de820b0872 0x2a9c1aa825f093d 0x1faa12fc4d91806 0x300e226845313e2) (w 0x1f3c3e288bb0f85 0x141a742c7570f7a 0x2644be4a0d941a 0xd1e2c183469d13))) (q (q (w 0x303c035815f0ad5 0x19341b88415088a 0x35522c1cc5707aa 0xd1c50d4c578132) (w 0x1cc03888e69aab 0x3a366be849c9d17 0x3a3e370827f0e95 0x123638382c70919)) (q (w 0x2e5c19c85210b95 0x119e1c284669d27 0x38425a2cb450b79 0xc1c3424e958a62) (w 0x34be3a48d2f1d2f 0x280a74cc53511d9 0x82c4e148ff91fe 0x3a761de84489d37))))) (q (q (q (q (w 0x10da74fc28d0b5d 0x36c18b86798cf2 0x1ec44f488589d43 0x9bc4414ea38fc6) (w 0x3a9e29987209d4b 0x35606a85c10e21 0x3aa6243871f1209 0x35664380d50f85)) (q (w 0x281a33dc67b0869 0x15fc5294c878a46 0x3a9e75387169d57 0x3ab638b82c70fad) (w 0x18dc50189ef1909 0x14cc42149ef8d66 0x325664a87a89d5f 0x1bd2758c1f90bf1))) (q (q (w 0x20443ed882f1c1e 0x35667418d589023 0x383e3a584250dc1 0x12a410588e50e1d) (w 0x2c42759c555139a 0x221445283a10072 0x1c3c17d87129d6b 0x102a75bc27504fe)) (q (w 0x3ae62ff89150732 0x233275bceb70dbd 0x2d6420448cd8aa2 0x21ba5acc91b0c4e) (w 0x17dc3e2486f8a3a 0x3aee38e873f0fba 0x3aac6af823b0921 0x386a11dc10f1276)))) (q (q (q (w 0x27643964e1b895a 0x2ff45ed49d9858e 0x2c32755c4ad0686 0x47a75ec3cb1aa2) (w 0x7fc6cf411f8912 0x35d66ba85ae8913 0x367e3d586bf0e7d 0x237c3f5856f1c8d)) (q (w 0x169c26a88c10856 0x1fa42158e430d9a 0x390e37689df0f42 0x391e05080ab0eb9) (w 0x3afe65e82710401 0x25041ed80f91425 0xc2c4bd49418fae 0x33424a0c941072a))) (q (q (w 0x287200ec01d003e 0x8e40c187e119fe 0x15ac3eb8c0900a2 0xf6c70d8a1306ba) (w 0x100c25689e70eba 0x124a00fc941003a 0x279c618875d00da 0x7c3ec801d095a)) (q (w 0x7e0ed823a803b 0x14628a8b8b1c89 0x328468281991a81 0xef40e28e508307) (w 0xd241b78ac68477 0x15bc64247d99622 0xd6e1ad8d669283 0x1f8a588c0e50871)))))) (q (q (q (q (q (w 0x244c1e14b8b8a6a 0x212466788148787 0x205625b84b1104a 0x2ad2424c421080d) (w 0xd8c62d455f8abe 0x8e42af82229227 0x2a413180050b5e 0x2a60c68301051a)) (q (w 0x1d1c40f8a5b0dfd 0x157e26c8b068447 0xf3c2c082550ad1 0x12ec26f8e250672) (w 0x2ad41a68e1f160e 0x2ad41838c7884ab 0x22c48b4c098abe 0x1d1c37f8223077a))) (q (q (w 0x3a544ba885d1056 0x18460483090152 0x157c12a834b0602 0xff474f814c8153) (w 0xce4252849f14aa 0x12ac18480a912ce 0x2ad426f84bb1812 0x2a617d834d160e)) (q (w 0x536465886b10ed 0x153a063c3fb018d 0x26b43894255871a 0x157e1d9871c8a9f) (w 0x13fa435c5190a0d 0x192c31049178676 0x1c5a310c6751236 0x1f6438b4c098a5e)))) (q (q (q (w 0x333e296852f0e42 0x190c202899d1399 0x2ac667440592be 0x14bc38687171bae) (w 0x2bec74340ab8a62 0x2b842548555076a 0x3aa23fc55108fe 0xac02d80170122)) (q (w 0x4dc15a84351d66 0x1c6c31c83bd0866 0x2674055871908fe 0x16dc369891b11f6) (w 0x14bc29e870d0e2e 0x168475b84d50a62 0x1c54384871f0b4a 0x14b439085b30a76))) (q (q (w 0x2a1c21a40178ade 0xef42198137056a 0x1c6423f871b0c72 0x1c5c39087090e3e) (w 0x15541da867e8057 0x143c01588a70952 0x24a429785b70e2e 0x1b1448d88fb133a)) (q (w 0x16cc29d80170d86 0x15bc296855f0aa2 0x285c39040178e4e 0x1c4a015c52f0e2e) (w 0x1b4c17d85bb1c9e 0x39440e288fb0e1e 0xc0c2b785b30e22 0xac38c85310e1a))))) (q (q (q (q (w 0x16e38d87270a5a 0x24652683411445 0x12940a0870700b6 0x1c5c390871f093e) (w 0x1c6421286df0a5e 0x1c9c2af852d0056 0x2444504017802e 0x5c1da83bd0e36)) (q (w 0x14bc38b802b0e32 0x14b4390855f0e3e 0x14c4183870c802f 0x18bc1f38d348057) (w 0x1c4410585570d72 0x12a4015870f0606 0x154405588a71d6e 0x1c5c298870d0e4e))) (q (q (w 0x1b7a015c53b0a5e 0x21c202dceb71cc2 0x52c383871304de 0x18bc361805b0282) (w 0x1c6a02dc6b9133a 0x16cc38f894108fe 0x128a048c7190ade 0x1c64105809100b6)) (q (w 0x16c183870e80b7 0x1c5c298870d0e22 0x14b4390853b0a5e 0x2464ad86b880b7) (w 0x1c34015830300b5 0x157c00b844d0a62 0x339a00bc7270ade 0x27741ad402b877a)))) (q (q (q (w 0x30b202dc7d110b2 0x232a055cc3d081e 0x127c4fb40eb91ea 0x31f40f48cd2838b) (w 0x33f465041e989b2 0x69415942b59916 0xf9e1a48eb486b7 0x1344ac4435815a)) (q (w 0x143e6b9841088ff 0x157e19c8da50821 0x18e620884c10c3d 0x104431c84c11be5) (w 0x1b161088d968c73 0x2162384c17b18b9 0xc2c4ee470d8a5a 0x2e1c30e47198e96))) (q (q (w 0x2afc1ce471f889a 0x250618181ec91eb 0x172a4adc42117c1 0x7b24eec2e50a46) (w 0x75c74841ed8602 0xd0447a4a8794e6 0x4ce099874891eb 0x4ca0f6c1ed0f69)) (q (w 0x7b419087e71caa 0x375c40e41ed8e02 0x9bc4be80870132 0x17dc3e783010f6a) (w 0x1f9c25281410e92 0x215c12f88630642 0x202c47487250a6a 0x1e64298885d0a6e))))))) (q (q (q (q (q (w 0x183a0f6c84b03da 0x131c28a88f51656 0x142428388ab0982 0x293443c804f1b7a) (w 0x3374557836b18ca 0x20ec42583b310ba 0x131e218812103da 0x3a1430183011025)) (q (w 0x186422987950d22 0x14dc41681211076 0xc843f381ed098e 0x35bc62344c78f32) (w 0x108426347019d7e 0x2194431883b103a 0x14c442e8a870e02 0x1e6419081ed0862))) (q (q (w 0x1e6429b880b07ce 0x12c4cb41338266 0x4ce4a0813283db 0x942190c33b124d) (w 0x24045b8443184ea 0x109455944c79606 0x1d2675c812a8e4b 0x22e23ccc3991529)) (q (w 0x1b423dac5ff122a 0x1f3e164893f08ba 0xb20d0c1a1167d 0xc1c3c247e7877a) (w 0x36c389478585f6 0x204e29887849017 0x1bb240ec3090c55 0x3a82416c53719de)))) (q (q (q (w 0x1b9241dc2c908b6 0x10d219fc43f067e 0x264c511443f90d2 0x10441fb843f173a) (w 0x274c416443f893e 0x277a416c54d0dcb 0x21fc2d1830705fa 0x16dc29b86d90002)) (q (w 0x1354372854b0a16 0x2ffc381856f105a 0x1b7c37a84350266 0x10fc1a18a4f1446) (w 0x1c1437d849f089a 0x10d221fc3e70de2 0xcfa36cc49f08e2 0x241423880ad110a))) (q (q (w 0xcfe37d843f093e 0x255236fcc1b087d 0x1b7c21f86fb0cda 0x68c4ae433f867e) (w 0x1f6437841a3803e 0x14c429786fd0002 0x2214378443f8a5a 0xcfc37f852f087e)) (q (w 0x190c2fd8b70867f 0x1b7e1648b3a887f 0xcec372ccd10265 0x113c228892e8df7) (w 0x20b665481328fb3 0x4ca425cc310265 0x352c348424b8496 0x1bfc04687b290af))))) (q (q (q (q (w 0x218e2388ca490bb 0x1d12432ca671a69 0x22419f487985fe 0x22e625f8b68910b) (w 0x12aa47ac4710889 0xbec26c8c350522 0x249c244854c924f 0x1f2a244c4d9186a)) (q (w 0x15ac099492785f2 0x7ae0f5854c8ad7 0x1cda4a0c2ff0e61 0x2556192832909fe) (w 0x81e1658207055d 0x4ca165cb830e4d 0x12b4318499395d6 0xbe431849d385f2))) (q (q (w 0x299e22689ee949f 0x35aa543c0990219 0x24604c80e50122 0x2ace2ab8d4b0d71) (w 0x351a473c8e70265 0x120c4314885910a 0x75c68982b490c7 0x253c494846e957f)) (q (w 0x1ffc36087be88df 0x102a570c537101e 0x23e438b4aeb955a 0x203c37887a50f7e) (w 0x39455248f98e72 0x2ebc2c4835c954b 0x22c21187488b13 0x1bce16486f295f7)))) (q (q (q (w 0xd1a4a5c94b0265 0x10743a54347895a 0xf561ea8132883b 0x4ca108c2110265) (w 0x85409942138426 0x161e2c38132842b 0x4ca2b3c5670265 0x15a409945658aca)) (q (w 0x12b625681328ad3 0x4ca2cbc5510b2d 0x154425548c7918e 0x8862a882208957) (w 0x4ca2bfc57f0265 0xf2c09945858b0a 0xf3e1e781328797 0xf7a1e9c3d30265))) (q (q (w 0x15441f143df8aa2 0xf6e1ed813287c7 0x87a1ecc3d90265 0x1604099421f8aa2) (w 0x86e10d81328b03 0x281210cc2190265 0x154451e4a058aa2 0x292e5258132947b)) (w 0x477c8ef0265 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,139104932995150),(7,1053922586415644778),(11,9150287690829002579996),(14,8966176086144683466816),(15,139104933011676),(21,284753715345052498620337020950),(22,19109802617489906538005272892369387551),(23,76472675504789026187223188),(24,1062978719441330315),(31,13892935819),(33,544759813501309575274909819018),(40,76473450479738995382894798),(42,2028471240184499819158772492877830),(45,41210814413745933865844880046157168666),(46,846853145309220565352855535686),(47,247616118444883903609112182790),(48,14362820694),(50,8117414157133615882380),(52,950360686713815187),(62,139104932528309),(65,76472675473257231524511897),(72,34760233285634434651316255),(82,824242854582894622),(84,136903090692231),(85,4929185147571738717735974387990662),(86,1094496220117393614),(89,16107815086),(90,8855405529915917942896),(99,959382729845317782),(103,828761847977189529),(106,8043618172539943247899),(116,122407096840672632358789126),(117,1589839392301080632),(123,8855279415932480438384),(125,72543186845076880935141488),(134,14362787926),(135,1139547611231649980),(136,117570471175457090184601610),(143,1139544310683238557),(145,2213875024314985824278),(146,3247018808625449877526),(150,26106216547),(153,1982578),(154,85222285762590),(155,12618090910408166268950),(166,37782289463144991978414102),(167,15101288605),(170,247607957310063223079140941863),(171,7626493056676983223126425174900802),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(188,23757406307),(192,1324083581899038726),(193,9187564045975093166254),(199,819750800968704134),(208,13289005225),(209,1139547611231715553),(215,11843327642267988451354),(216,1531950),(219,118210789040295),(220,9150422813659485626426),(223,837765199746654346),(224,4612122900030191558685),(226,16107929806),(228,1414190210337841178),(234,139104932995245),(235,16712081581),(237,1139547611231649965),(244,1121529914053189809),(245,8892375602900260929718),(246,13892968583),(255,16174817449),(259,11585073224685896048666),(260,4612122917624927969311),(262,282280554095039643588122443794),(263,11289920815357093109778),(264,100617462112370),(265,102816485367922),(266,99517816004722),(267,9150404799260976144438),(268,100617327632498),(269,102816350888050),(270,837769598330101906),(271,837769598330101875),(272,819754100241612915),(273,708174246064032567532456902743),(274,963870386419859479),(283,1139544312159592629),(285,299616249518986732075724759071),(288,136904768463029),(289,1117015863091470423),(290,12765583798204147130397),(292,117570471193471488694116358),(293,1032479775902164654429017956383),(298,1085495068377850032),(302,1094498968695120058),(303,9187564045425471922383),(308,1139547609620979900),(312,139104396075177),(321,2028399433919380983149711151349784),(324,139104932995265),(328,1121529913448865973),(331,132506990420141),(335,1116998273120780440),(336,27649384504),(338,16712007737),(340,238052656554043),(346,9187564041573959565480),(347,15101075613),(350,1085497818096672980),(357,856729466342246424166632407071),(362,797230053046010004),(364,9039999091788108751027),(368,37783396492985339442855992),(369,9335133469124001595504),(375,1139535513248047272),(379,7084401006901038776476),(392,2398346976348290105366),(394,128657894522976),(398,503638508511097502809284319162434658304034),(399,120960977133715),(400,1589880075775041558),(406,1805998431794724930),(411,1139531116678127770),(414,179225630400518),(415,123709487775768),(418,118210990121095),(419,136905507037365),(421,118211393020039),(424,1117015867252736089),(426,16711803081),(428,247615514018881117781284241414),(429,1414224295198343194),(430,134156727967954),(431,12175328513094859710474),(435,1053963273782313099),(442,8634067138824709456076),(449,7707625169460437423101979533148226),(457,797232803100295329),(459,414381198799003674),(461,581900130410785320858819879050),(465,1581135),(467,1121523865732210870),(477,16712081525),(479,9335137998015148335325),(480,1026942225236975816),(481,1139531664017686696),(482,34458075595187426402336786),(483,16174997705),(485,118211795902578),(486,4464634536726975152184),(487,120410819158130),(489,117112149532786),(490,120410953375858),(492,118211661160562),(493,120410684416114),(495,963886882650996851),(496,27808651527886044909617183),(497,981902380672106611),(499,1761487),(501,121509928083654),(505,986406529786888339),(514,436943330768375441550184389349291197915186),(521,1139544311153041589),(524,1094492920844050579),(526,9150296712870456139806),(534,1139547611231772854),(536,11437526291493953937430),(538,133605495619799),(543,176475575935005),(548,4464634531228745654297),(559,15052993577442286780445),(563,269901155251897012058617036828),(564,307039356319764441765379588124),(565,307039356430458417006519009308),(567,126035128862779262621941786),(570,1139544312226996437),(571,1026942225773822109),(575,118211392954527),(578,9298276038911934242894),(580,9187564044873366945966),(582,777474102996887604790609461278),(584,76473745663674068514472104),(585,133605361377430),(586,76170370253894177950154810),(587,9298262518218454827164),(589,4243161012903637934102),(597,15705333875),(598,15772442738),(599,9187573055923730956462),(602,277331515939561726010775109666),(610,132506319397033),(611,562982392370028573),(614,292766414190911514),(619,197919610052648),(626,136905372393641),(627,1080977173152276544),(628,1117024664621220008),(630,129206173704365),(633,7708172341677700124820318760296474),(634,209465354231867),(637,292764215704543257),(639,391858252256043039),(647,1121530462869315794),(649,13429734148749316948012),(655,55617340012339222881157258),(658,132504909906093),(659,1080994218401956012),(660,230905562538039),(661,1135039063399170220),(668,1751961834812457006),(673,9150404801458388541468),(675,132506990690473),(676,7896134288640320413774),(679,7018189138991282721664266175774751),(686,113812742463655),(687,75264598415569415602536648),(688,37783396492986989851140125),(689,8670987648569691291822),(690,134155586912370),(691,134155586650226),(692,134154512908402),(693,124258908258418),(697,132506721837223),(700,13724918087124272185396),(701,14905527722240192970804),(702,1139547610560602333),(703,139104933027954),(704,136905641074802),(705,1094503916833038551),(706,139104664330354),(707,139104664068210),(708,76171477315286115313926325),(712,9335156008563756302517),(713,157788307726395),(714,9150688575525389566132),(715,1117027411990839411),(716,1135044011537342675),(717,9298276039463032750258),(724,1008905284121591904),(726,9187523489386238115992),(736,711654509138894875),(737,1139543211708489904),(738,139103321694361),(743,14351864145614343323654),(744,120410415939723),(745,14499438098204019736582),(746,1080966171660509242),(747,14315123789751604543522),(748,2312442300355490579888528234397714),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887040847405711394),(752,3449143),(753,614082944101267465319081320479),(754,3514655),(755,3547451),(756,37782916774058281973399612),(760,3449113),(761,3514649),(762,66196141802114400809312278),(763,35738087579677),(764,1139543212647907497),(765,3383583),(768,1094498968963309715),(769,3547423),(770,14499591230488700059682),(771,8929282601847367581901),(772,14794739135668052885538),(773,1769969634775760962),(774,120410416398475),(775,76170591763467142023053466),(776,9335137998015013798062),(780,1585335794821455960),(781,3383599),(782,9298276025712023183453),(783,8966135551550222188726),(784,103670001262959567227592760),(785,3186995),(786,13624508557),(787,3383607),(789,932353986195079302),(791,3547447),(792,8707921672960638042284),(794,4243161012903637934105),(795,3416379),(796,8966167076747613749395),(797,194069641224223),(799,13872496542762679066649),(800,711649014735487006),(805,3547457),(806,14430126215),(807,13651694059682269716535),(808,1819515829223014446),(809,76473745632148873740386504),(810,3187043),(811,1824012830304206914),(812,1837523629186318402),(813,3187015),(816,3187019),(817,626472924366164552817562976456),(818,12618009843415447429145),(819,113260368609334),(820,3187027),(821,8301597846898756517944),(822,133055538454729),(824,34760196396652087829258262),(825,3514711),(827,176477455179807),(828,1445706064028319770),(829,3394610782210705539094),(831,14430126287),(833,1085496717980950733),(834,1425515),(838,3514721),(839,188022327369750),(841,9335142492817743012045),(842,1080944184179867760),(843,810742502202245148),(849,2028481147634597923328545819787298),(851,175926222970921),(852,1116972981198831736),(853,29058670652),(854,72844901912760708811284618),(855,8892357563211104788655),(856,129203220398110),(857,3416435),(858,3449203),(863,3209985700644520189978),(864,562999985562935327),(866,73450582451812417874075794),(867,16712081644),(868,131957100331066),(871,136905372475561),(872,1747451637511389250),(874,436899747295649818),(875,11585118278274758623261),(876,139104530211031),(878,414381199000330266),(879,114859759901061978576658491),(882,129205905178738),(883,11621863147636018077725),(889,37783175050993310903001119),(893,129203757269063),(896,76473708765689471984730286),(900,124259244040231),(901,1026919683100868776),(902,136355146301553),(908,9150639005135377096734),(911,614091105937131996633853861981),(914,12618117929805699014681),(918,1441187618846343197),(919,123709756276893),(929,106108710928407),(932,396364601266266134),(935,74962367014719950161510598),(936,414381199000330269),(938,819735405792378934),(940,837768498281513018),(942,864771402066083904),(944,927821796849270862),(945,131954348261406),(946,66499000698567076326113426),(948,981883686357368922),(949,1008886590141939808),(950,12765664863547799822362),(952,9003105606939157643476),(954,1085496717645291693),(955,252231819058208793),(957,16980385997),(959,1135006073687965820),(961,129207314800841),(962,12281446446),(964,116009685147786),(965,9298212941231439978587),(966,131956429209654),(967,4612231017210124443704),(968,131953609941046),(969,128656686366774),(970,4612122917624928018491),(971,3579078226248617910301),(972,3247018813574862856218),(973,113261912399926),(974,4612122915974116999197),(979,846816880043695580120248672326),(986,10589363421503380185110),(992,8265105217604838694970),(999,960679253107103762772136566843),(1004,14315123814493904920642),(1008,864790096045736000),(1011,19109802617489906722472713629464903711),(1022,9150449853955188408377),(1026,927840490828922958),(1029,7084252335878412132379),(1032,931005870987166365753912754266),(1033,12281847872),(1034,1666464917665529957),(1035,9298086840439994327101),(1038,932353986799190150),(1039,8855419042361449373723),(1040,126035128903319903525101618),(1043,1139547611298799837),(1046,9335174026812032729202),(1053,4612095886679771406365),(1057,1053941280395296874),(1059,1080962878159519856),(1060,12618117935304398225478),(1061,1017933926738837618),(1067,23689682966),(1070,8855256894083166822423),(1073,9335106468969264685263),(1074,4243016880121228550166),(1076,133605361377478),(1077,1085496716369961130),(1078,2398346975798534291481),(1079,1139539913509404845),(1080,11437373169657520209951),(1081,19260776508),(1082,9150666047626010296409),(1083,1288079525166702614),(1084,128655813328926),(1085,29058670648),(1086,19260776504),(1087,3449209),(1088,3088705),(1089,8892393559568301957176),(1090,1013393482733314071),(1091,8264979067335235330075),(1092,133606435258566),(1093,391858252255846422),(1094,563003285641371677),(1095,2892063),(1096,3088695),(1097,3383611),(1098,1135039612953886923),(1099,131951999328286),(1100,28186255416),(1101,25300574264),(1102,1116992773347090489),(1103,207262304403512),(1104,1058466873409683663),(1105,13893189703),(1106,14430101706),(1107,9150675063626324959439),(1108,1094498968694874259),(1109,13892804747),(1110,136354475212913),(1111,131956025860186),(1112,175926223003677),(1113,8855419025868775497821),(1114,10551947485560669921311),(1115,8855301932278463569979),(1116,134702188298408),(1117,2332717292596215017449751684071458),(1118,131953878376506),(1119,131956429242426),(1120,131954281029696),(1121,2066283055127776673814),(1122,157236270161951),(1123,842271545871089778),(1124,11437526296992653131814),(1125,1441220604597854264),(1126,1135044011469906035),(1127,235848935399449),(1128,837771247731761298),(1129,139104596893867),(1130,2629947),(1131,133604488495134),(1132,4611978784842518511658),(1133,725165861937872960),(1134,8154325639884241059904),(1135,139104396075240),(1136,123709823656089),(1137,846816881224440323224990384150),(1138,127558516924591),(1139,1139547609016713330),(1140,15100780697),(1141,35738154688534),(1142,12952387614),(1143,9298276030116244635762),(1144,4611951758295274070038),(1145,3579082729849721643039),(1146,1139534415481421978),(1147,131956025942106),(1148,5111677307638172462085565896876110),(1149,3383643),(1150,3579082731499056414794),(1151,12802558334100885135386),(1152,2580767),(1153,37783211917454912755327005),(1154,1139536065151606984),(1155,1139531116141191322),(1156,4464634531777360658488),(1157,2629943),(1158,1581102),(1159,12654984380961251581974),(1160,544971292730974230),(1161,71032730763038616022532234),(1162,3449175),(1163,896264160105914399),(1164,396364600662286358),(1165,3383639),(1166,3088727),(1167,209463072251933),(1168,284752808613717738307371589654),(1169,1139536064883155144),(1170,9150593984536427307062),(1171,128655813328954),(1172,3416445),(1173,9150593972441799458873),(1174,2434136759790973803798492227059736),(1175,1747451636638908482),(1176,7600770169994775822358),(1177,131955221053470),(1178,197919139815464),(1179,113262583488576),(1180,131955221332032),(1181,139104933011640),(1182,16309330098),(1183,436899747295928380),(1184,106115086336030),(1185,133606435012778),(1186,1058466322847522843),(1187,16108044494),(1188,1139547611231699122),(1189,129758144053362),(1190,74959267578856266007511130),(1191,3416411),(1192,27506309415048039130251290),(1193,2066283061724846440470),(1194,86867257614391),(1195,1135044010932404336),(1196,14430101646),(1197,12987070844371909402653),(1198,139104933011688),(1199,37783174906860530037088278),(1200,1139547611231748280),(1201,14020088505352482938909),(1202,132504440135849),(1203,129206509478086),(1204,113812742463627),(1205,563009333223759931),(1206,990912328639283339),(1207,131957100101662),(1208,128656686170142),(1209,1134992872366907451),(1210,8855446079355061403737),(1211,72846488039973085749190712),(1212,113262583087151),(1213,113262583988288),(1214,35737886253078),(1215,35738154688538),(1216,113262180384815),(1217,8670987641972487217325),(1218,16174620839),(1219,16711983288),(1220,16108044462),(1221,123615100291544634567647238),(1222,128657893621807),(1223,128657894260832),(1224,1135030266030686301),(1225,8707921670214006718578),(1226,129206173802669),(1227,13892698247),(1228,136355147006072),(1229,284755830743754298146871984154),(1230,3383667),(1231,3039553),(1232,1445719259778662450),(1233,136905372475567),(1234,864792845160399020),(1235,4612208495362153349176),(1236,4612208486566060326968),(1237,11807051246232075632705),(1238,104576695600647841765384221),(1239,616564261504849560192244039702),(1240,3579078226246335963158),(1241,1135039612953886924),(1242,2398342472748662759446),(1243,226503757889592),(1244,12987624852547017867351),(1245,96722330575308749361905720),(1246,136902486646953),(1247,1693481561117065272),(1248,13872496542212319518776),(1249,37783396492986988307562525),(1250,9298275992726473170974),(1251,9335169527061702992077),(1252,27649384508),(1253,9150639008432972570679),(1254,13651153631026661179442),(1255,68311614263863674535338006),(1256,175930249584699),(1257,8966180598540471222444),(1258,9298167939323516395550),(1259,1116976274834137143),(1260,2398342472749400956954),(1261,138554170261628),(1262,1139543211641364653),(1263,1116998272919207993),(1264,129207784136843),(1265,1058466322848465038),(1266,131956428505167),(1267,129207784038539),(1268,175929981149239),(1269,16107815009),(1270,1139543212648317098),(1271,8458391268877788209022059355234330),(1272,1139544862318485724),(1273,7084369466306188484638),(1274,13651108582383788974135),(1275,16107962574),(1276,1693488165703065656),(1277,2066283061724846440473),(1278,4464359791307088150553),(1279,139100838338653),(1280,139104060407989),(1281,11585073225236054728730),(1282,1103499570611110003),(1283,16175169737),(1284,105564860842038),(1285,9335174029561348718773),(1286,71335294236808805858263178),(1287,8929251076100354400413),(1288,2150160746651047763975837141057542),(1289,1058466323049865370),(1290,124255954870343),(1291,15772344527),(1292,175926222970905),(1293,1058470170803470504),(1294,131954280882240),(1295,32040223946947669793529866),(1296,1058470171138973835),(1297,1026944424931451080),(1298,14020088496554242416693),(1299,7084252354570109820987),(1300,118211594215559),(1301,113813010899103),(1302,1085496717980688557),(1303,7084401006900703273116),(1304,139103321710749),(1305,120410617782426),(1306,1026919682631098536),(1307,56826044448500371395133588),(1308,13872496542762007986201),(1309,15100797079),(1310,1135044010866016371),(1311,131956428505135),(1312,139104059367485),(1313,139104932503705),(1314,122407096840658888262115334),(1315,129207046365389),(1316,133605831188693),(1317,1017933926604423282),(1318,129207314800838),(1319,8707921672961107804332),(1320,8966176093292985958600),(1321,16712106153),(1322,125359426699421),(1323,157786428899416),(1324,1139539912234213546),(1325,1288077324264357913),(1326,1292583126337929242),(1327,29319808829440772280672285),(1328,71335294353922738880110792),(1329,270248416054075421),(1330,26296350451642499535708185),(1331,8458391237142673787398800298926106),(1332,252231819058208790),(1333,1441220604597829661),(1334,73752592532275843088703636),(1335,215509514117126),(1336,132506990420137),(1337,16712081584),(1338,3394610777814538117142),(1339,14020088512500852293692),(1340,1288061931101593622),(1341,564565645462391544464620978314),(1342,118211594543254),(1343,12765709902292852490266),(1344,1017931727178678430),(1345,3579082731499056414746),(1346,35063091961364546388115530),(1347,963870379506655255),(1348,1139539913509396685),(1349,1441187618846318617),(1350,1544765462205054998),(1351,819754099772031030),(1352,7859141725703172726934),(1353,396364601467592726),(1354,3247018808627060531226),(1355,12618469225971206258775),(1356,132506319249577),(1357,1288077325875011610),(1358,4612208489316584456252),(1359,15906644173),(1360,136904365957321),(1361,13651153631026661310546),(1362,94905288935630121780789279),(1363,16712106225),(1364,9298240006267967611082),(1365,1121529914052763829),(1366,188572083085343),(1367,129207314800782),(1368,15101075609),(1369,4280162592937189040150),(1370,124258706972807),(1371,113260167438364),(1372,15101288653),(1373,1302574),(1374,15100797081),(1375,1121529914053132456),(1376,1425487),(1377,132506990272655),(1378,136905372475545),(1379,932356186829086859),(1380,307044495029306091031446962228),(1381,10588976081698453446681),(1382,1058470171944280203),(1383,16711958697),(1384,1139547611231781084),(1385,136904365760681),(1386,1121529913046130869),(1387,19194404895),(1388,9150666038280631500938),(1389,9187564040476729917640),(1390,124258706907271),(1391,12618009843414642122777),(1392,76170370343981557553160223),(1393,138554640253129),(1394,16107814959),(1395,12765561280205473407007),(1396,932341339932188702),(1397,3247018808627060531222),(1398,1085497268340605103),(1399,1094495670428213395),(1400,3514715),(1401,623994324019996184319509495980),(1402,1139544312227045589),(1403,1932094823784398874),(1404,114852565094406981922807837),(1405,436896997912600601),(1406,132506990280809),(1407,16174932169),(1408,15101173963),(1410,11584848044704326213661),(1411,127557241856135),(1412,1950089428668399638),(1413,10551947485560401289245),(1414,133605831123122),(1415,391843957598208031),(1416,12765556771658043711519),(1417,72846414725941280829464758),(1418,1053962173465329862),(1419,8634125690018448662732),(1420,118211593953303),(1421,940939013525403965817992208413),(1422,4612122918174683832379),(1423,9335151511563212128460),(1424,113813010899079),(1425,123617277192009961460531234),(1426,9298240006267967209642),(1427,173179188764703),(1428,3911155618682440335366),(1429,8412701696994047139994),(1430,1117024657037074511),(1431,10552618560941367943223),(1432,4612095881731566403615),(1433,544997683224911928),(1434,8892393559566422908984),(1435,1062978719373934731),(1436,9298140884736309698590),(1438,128656686399546),(1440,7047012391),(1441,136905372819661),(1442,37782916774041237999403034),(1443,1135044011470176477),(1444,1017909183901720714),(1445,9335137989767267352750),(1446,227052842377241),(1447,12619041168280206852174),(1448,34758794281953104282992662),(1449,299616249518986732073845473305),(1450,139104932995307),(1451,9298253519816232632522),(1452,1022573837773095336522956595222),(1453,120960977551507),(1454,1139544311152943261),(1455,396364600662286361),(1456,1666466567536140370),(1457,544983389170819097),(1458,103674724075314193145274424),(1459,33853944816845430664478764),(1461,127558516859049),(1462,7626953570371634206016490371997718),(1463,226507516026905),(1464,157234122448925),(1465,37783396492985339442847800),(1466,9298239962829606625341),(1467,118211392790675),(1468,129207784562827),(1469,13893189833),(1470,8855419025868774957083),(1471,1288114711418036255),(1472,16174669993),(1473,12765709898993713274909),(1474,1139543212715376813),(1475,1139543212648267957),(1476,9335169527061367455956),(1477,128655745876015),(1478,601707171482019217629267410998),(1479,4243165518152600313935),(1480,13873572905823675220056),(1481,1121529913046163637),(1482,1585333595798208599),(1483,1139536064882999453),(1484,1666456664415027250),(1485,1558357077675171922),(1486,1089990971021230278),(1487,132506319397062),(1488,132506319511753),(1489,959367886237016214),(1490,13652184952592550150194),(1491,136904366022857),(1492,1094507216374522057),(1493,132506990485703),(1494,1670883296013762582),(1495,76171477315286115313942738),(1496,133606502392010),(1497,157236269932573),(1498,1135044011537268957),(1499,127556637876393),(1500,1044959370579132584),(1501,777520038599202472565867233302),(1502,127557778874534),(1503,1139544311555596466),(1504,14429659271),(1505,131951998918686),(1506,76472970792327787375550618),(1507,131956429013022),(1508,8412584596254762442891),(1509,9335079442422691332250),(1510,14430126281),(1511,37783396492990289057349692),(1512,932353986195079307),(1513,1139544862318362829),(1514,128656686448704),(1515,1058466873409265803),(1516,1819479540909793286),(1517,15168250022),(1518,157236001693727),(1519,3579082729848245280797),(1521,14429634695),(1522,1085496717980852429),(1523,8929215044004330766538),(1524,14430052502),(1525,123709823656093),(1526,777500098112323837167787278395),(1527,76473561092630749182853276),(1528,21476352065),(1529,129207314866383),(1530,16711491737),(1531,837765199746654363),(1532,71032730754029767500349595),(1533,11584848044703789326362),(1534,118210788909194),(1535,9298280542513911333085),(1536,1116991675178483832),(1537,604187585622731814663048880192),(1538,1139543211641249949),(1539,1139539913106604205),(1540,113260167569436),(1541,136904768495769),(1542,292766965087682586),(1543,98416425255046),(1544,136905372745902),(1545,1139544311086096562),(1546,1139547610493149365),(1547,1139539913106481325),(1548,1139544860908806325),(1549,16980386011),(1550,16712081577),(1551,206716307021912),(1552,1139539913106366621),(1553,1080987069697179706),(1554,16711606441),(1555,139104932995241),(1556,1843293),(1557,950307905725521942),(1558,8966135548799832473746),(1559,131956429406304),(1561,73450582456316567458594962),(1562,1121528813534494894),(1563,157784281145373),(1564,9187563984943204278331),(1565,139104597278893),(1566,1017922379652120710),(1567,23689961528),(1568,1090001416650145997),(1569,130306826453197),(1570,130306021105806),(1571,9335169527061702738093),(1572,1121529913650372809),(1573,1121529913650512046),(1574,139104664559841),(1575,7859263336087452590230),(1576,13892837511),(1577,1135039612953886861),(1578,124259243778183),(1579,3210102802481504575514),(1580,120410953343181),(1581,8670987639222433071242),(1582,124259244040358),(1583,8043744286519219970071),(1584,1026938926769209543),(1585,819750800968704143),(1586,129207314800775),(1587,139104395591853),(1588,921139219441970303187357958226),(1589,63140865398124028221031242144504447042),(1590,129206509101195),(1591,133605092679827),(1592,1121529913046376658),(1593,9187577560622870315190),(1594,8338896709048270700678),(1595,9298280541963685626060),(1596,133606770761902),(1597,133605092483219),(1598,1121529914053189806),(1599,3394471157979148427290),(1600,139104597450925),(1601,544759813427198308464242081834),(1602,111829918476942290041921591),(1603,139104395796653),(1604,11437499272096421175334),(1605,1026919682631073959),(1606,123159128031262),(1607,127557778923686),(1608,1876080),(1609,128107534688406),(1610,8043618185727237677083),(1611,15167774855),(1612,8929210537655118545042),(1613,21139824700),(1614,562985691509047338),(1615,76473524235186243397812378),(1616,136905372745894),(1617,11585118260682304167978),(1619,136905372827849),(1621,129207784546474),(1622,131955221282874),(1623,1080987069697228864),(1624,131956428636239),(1625,6789217058629136621718),(1626,12617969311018801094687),(1627,7600896314770914394139),(1628,8855274911783164182555),(1629,1540340479806816278),(1630,139104396075184),(1631,123158188138560),(1632,131956429291584),(1633,8080601732130087682126),(1634,131953878229050),(1635,113262180704314),(1636,810742502202261534),(1637,9298276039463032791218),(1638,123159128309824),(1641,133606435258534),(1642,995415378779332754),(1643,123159128260666),(1644,16108003425),(1645,128657491869786),(1647,1139539913509134509),(1648,1139539913509036205),(1649,123157785206842),(1650,16174678185),(1652,8265123232005697019962),(1653,1139543212648366256),(1654,113262181335098),(1656,927825093706129432),(1657,1139547611231781052),(1658,131955221004312),(1659,391848905736118303),(1660,131956026753114),(1661,4612095886679368613917),(1662,124806650757288),(1663,1085496717980590253),(1664,1058466873409249419),(1665,133605831221461),(1666,136905372827824),(1667,5131994359914411246737367526473750),(1668,139104932995253),(1669,564558995374124356240726499467),(1670,9335174030106943537182),(1671,1139544862318485692),(1672,5050921699085469258634026959601832),(1674,990912328639144093),(1675,9150566931049000927325),(1676,9150404784419448447030),(1677,9150548930945954291766),(1678,127557778587783),(1679,1099011914909573335),(1680,133605361377415),(1681,4464634536726975143992),(1682,1094502817254269082),(1683,103367622207080622914215958),(1684,136904365695145),(1685,1974501),(1686,113643491624268673533354039),(1687,100615918075934),(1688,86869069873182),(1689,9150512902143969075257),(1690,11437499272096421175318),(1691,1121521114201645228),(1692,15100797085),(1693,74960116241692341310070841),(1694,139104664527073),(1695,1288149352678916127),(1697,15705161921),(1698,10552375365460568563734),(1700,7896044219949998620695),(1702,626472622208528145703354466485),(1703,11437373169657520111647),(1704,968389380619190406),(1705,1139544311555645621),(1706,9187573052624592257192),(1707,777516413555760094553181634604),(1708,614082944617821348573764763698),(1709,710595718614070529746301829142),(1710,16712081592),(1711,2040037),(1712,4464548965584940310588),(1713,15705161775),(1714,56221766037669437796352171),(1716,9150566947541339070491),(1717,111829881506892948957519927),(1718,9298212975316300472413),(1719,139104395698349),(1720,238050374803487),(1722,9187577560622266007734),(1723,14942425704640249831490),(1724,1445722007349723223),(1725,1017931727178743982),(1726,15053106169082507141186),(1727,8043645193034236928064),(1728,76473229087284912872612040),(1729,1139531116342124698),(1730,1324083581899038743),(1731,123617129618052973334986786),(1732,837769598262911122),(1733,34760011924705550136500246),(1734,136905372393625),(1735,1026919682966642856),(1736,8892389114799929794740),(1737,1058466873409659027),(1738,118211392692362),(1739,8966135553199758000274),(1740,10552591572333919191146),(1741,8043618171432042995739),(1742,1950127362490720312),(1743,554652149554246349471216975898),(1744,119860592590895),(1745,9335151511563211907253),(1747,73450656238788712510881960),(1748,157233854013447),(1749,123709756547229),(1750,1121529913650045097),(1751,11806479223652350386231),(1752,138554572243023),(1753,138554572914812),(1754,86742604520875811462660118),(1755,1139543212648046761),(1756,133606435012781),(1757,8154023894309080105016),(1758,1085496717511073962),(1759,708174245916458614943049252976),(1760,9298086840441269624910),(1761,5829855727767865974814),(1762,71032730817082911062605962),(1763,13892771975),(1764,64684246675877799494352927),(1765,70730425570698808674344991),(1766,34759975017706603835285526),(1767,7489792475123534782486),(1768,9298140900131283918875),(1769,1022435325195247754),(1770,623996741465626866982448988210),(1771,14430101654),(1772,10552519497145680912406),(1773,124257096310953),(1774,8670987639219748421766),(1775,11585046203638290464813),(1776,8855401009271242760281),(1777,7896044216647773003834),(1778,9150548933144977547322),(1779,9298140883638609731611),(1780,8043618171438351753274),(1781,8634040080387332194393),(1782,9298167937122211668057),(1783,9150422813657874776121),(1784,131957099724847),(1785,1094498968694907027),(1786,1414224295265525810),(1787,1058466322847604819),(1788,9150666047630171045977),(1789,9150593984536695742522),(1790,981871590654828571),(1791,1445687918059560982),(1792,9298240006262598221958),(1793,76171182131347190535807123),(1794,8412701699742826209419),(1795,120410416210059),(1796,8043708259925788049435),(1797,626472622208528154501192302766),(1798,74962367019223544285446278),(1799,9150296712869919252510),(1800,1499182),(1801,309521584070576447957808717883),(1802,1085497266461556937),(1803,9298023790046486437952),(1804,309521584070576447957808668701),(1805,133606434627731),(1806,7084369463005371957271),(1808,9150449851754554531870),(1809,32341164021669329054703642),(1811,72846488553441174274629770),(1812,9150666030035837517881),(1813,626470506330030860124707995828),(1814,1445719259778662482),(1815,131955221250102),(1816,1022430925538082954),(1817,963857191877664907),(1818,37783396492987538466111544),(1819,37783396492987538466078749),(1820,562985691508891674),(1821,8966144560948835942604),(1822,1067482319538479302),(1823,123709823377561),(1824,123709823656095),(1825,5030619471559233034823523358998559),(1827,7932964726946336424000),(1828,8633760840166997958711),(1829,9298140911124588765262),(1830,128108340043978),(1831,1135009371148263485),(1833,292764214429425686),(1834,35737819144217),(1835,6862873378301334183967),(1836,3394610782212584628246),(1837,3911160149773885464586),(1838,309521584070549423609117614102),(1839,124258102993071),(1841,68311614263863674467983382),(1842,15705161902),(1843,34759827313132582266462237),(1844,34759827313132582266462234),(1845,139104932823221),(1846,4766896159275810590316448212902041),(1847,4243142982560129671199),(1848,8855274888140710928435),(1849,34759975013187610843996191),(1850,1558366973212639306),(1851,9335169527061703041229),(1852,131953140301878),(1853,11437499272096353927190),(1854,9335137998564904149213),(1855,284753715308100463677694885914),(1856,409872651033993247),(1857,9150512907648506642489),(1860,391848905467682847),(1861,1139547611231117459),(1862,123323420671525002857349186),(1863,9150296712868308394014),(1865,76473450448206100000374941),(1866,1499249),(1867,1499243),(1868,12952887326),(1869,37783396492986988307603485),(1870,36574286205931623916429337),(1871,136905573720217),(1873,11807033228537447759978),(1874,8892393559568301957175),(1875,128656686153756),(1876,1139534415615557660),(1877,1094503916497346698),(1878,7600923335263932358715),(1879,1053941280395296847),(1880,1139543212647899305),(1885,8265006138415520120928),(1886,8966135551550423122054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ca568cad10265 0x2ebc0994af595ea 0x2cee2a88b889607 0x4ca59fc5511739) (w 0x22240994b699752 0x292652481329113 0x4ca586cb0d0265 0x15445ff447588ea)) (q (w 0x2e7662481329713 0x4ca5d4cc7d0265 0x15443364baf9762 0x21a643481328cdb) (w 0x2f9a5d8cbed0265 0x312c0994be18aa2 0x1dc63b8813297cf 0x4ca5f6cc6f0265))) (q (q (w 0x2bbc099474f8e9e 0x2ffe619813295df 0x4ca618cc730265 0x2e4c0994b5796ae) (w 0x30ce64f81329727 0x2ed25c6cb8d0265 0x15442ca4bb58aa2 0x312668181328b2b)) (q (w 0x4ca625cccb0265 0x166c09949499292 0x294652881328b37 0x4ca637cd210265) (w 0x15446234c739a3e 0x31f66798132988f 0x4ca12ec25d0265 0x25840994bbf977e)))) (q (q (q (w 0x30b6616813292c3 0x4ca64fcd250265 0x354c09944938926 0x43e0878132994b) (w 0x4ca49dc93b0265 0x2b540994237846e 0x32a66cb813295ab 0x4ca216c42d0265)) (q (w 0x250c09944af895e 0x332e6d681329287 0x4ca46bc8d70265 0x36e40994c7998f2) (w 0x229e2a888a6999f 0x35321aec35d0265 0x15443034cd18aa2 0x22a645481328c0f))) (q (q (w 0x382a300c6010265 0x15446204cdd8aa2 0x271e2a889c69883 0x4ca673ce0d0265) (w 0x187c09940ad815a 0x33be71d81328c3f 0x121263dcc7b0265 0x15442cc44858aa2)) (q (w 0x33ce2a88e768b33 0x4ca681cda70265 0x25740994d119a22 0x334e669813292bb) (w 0x4ca148c2910265 0x2aac09942d985b2 0x1a4e2a886929557 0x4ca609cc130265))))) (q (q (q (q (w 0x1064099493d927a 0x31c663881328833 0x4ca64cc5511931 0x3a2c09941db83b6) (w 0x124624881329a27 0x4ca209c4130265 0x37cc0994b5d96ba 0x34866aa81329a3f)) (q (w 0x4ca21ac4350265 0x3aac099411f823e 0x1b1636281329a4b 0x4ca6a0ce1b0265) (w 0x7409941e983d2 0x157e2af8132803b 0x2052380c5510e01 0x2ac09948158aa2))) (q (q (w 0x7e00f81328157 0x4ca6a3cebd0265 0x18e40994d4b9aea 0x15462a88a0e8c73) (w 0x4ca36cc6d90265 0x160c09941a38346 0x274e4e981328b07 0x4ca507cabf0265)) (q (w 0xd1c09945898b12 0xd1e45b87cc8267 0xac255fc26f1c6d 0x36c22d82d309e6) (w 0x1b9e37386d689e7 0x353632186271a69 0x172c2e485210b21 0x1084417459182ee)))) (q (q (q (w 0x1fc08e4d539046 0x23de47b882880ff 0x19603281050235 0x4163d8852d0f65) (w 0x2b2a6aac14b1109 0x30d2565ca5b077a 0xc5a6b3ca7303f6 0x11e45f04d738582)) (q (w 0x277a6bac33506ca 0x16e20a1c1430282 0x119e2b78a7708ce 0x37226cbc0e30251) (w 0x4fc3988da587ce 0x4fe4ef87a1094a 0x369e0438dd70449 0x127a09fc2b7027d))) (q (q (w 0xd5409f4dad8aa2 0x1ebc2528a55028e 0x36b63d78dac9b73 0x2e243d48d1b0c69) (w 0x43424f848708e6 0x1ebc47486e91b5a 0x1cc43d2852f0f66 0x29526d6cdb91a72)) (q (w 0x14bc25687a51542 0x1ecc6d687af020a 0x382e49485b89be7 0x16b2706c4730159) (w 0x23a452a8c1d09c6 0x1ebc6f982b709c7 0x4fe474813e9be7 0x1e7c69c88c50e61)))))) (q (q (q (q (q (w 0xf5456b84449c37 0x11cc69c8731021a 0x23a41124ad79b5a 0x1ea456b84030256) (w 0x164c69c87311c36 0x2faa2c9c79f0f42 0x2b5e6dc8dad1c1a 0xed42408b030f61)) (q (w 0x1ba45b184a70a66 0x52456b810d11d2 0x1cc43d785b30b26 0x37cc3db8dad1a72) (w 0x127a240cdb90f4a 0x120624087b9090e 0x1e846d68e0d0bc5 0x4fc25281470292))) (q (q (w 0x138c24f8d390e62 0x129e25281490f5e 0x129c3d98db90f35 0x14c41818780894f) (w 0x115475344e38f66 0x3a943f1459399b6 0x44f6853510b2 0x152c0fe81f71b1e)) (q (w 0x151c2c384bf0ada 0x74c2e145478afe 0x3a0a2e1c1db18fa 0x220a2f1cd230756) (w 0x178e2f187dd1256 0x1e060ba8c871245 0x2e123cdc6850fc5 0x311a3c0c5230f02)))) (q (q (q (w 0x3aa42e64ad79ade 0xa5e29182968b9b 0x5d46028ca7172d 0x2eac5cf4b638a46) (w 0x2d8c17a8c469757 0x5d45038e9296c7 0x148c17a8b63023e 0x1f0452f873296c7)) (q (w 0x43438887c30f8a 0xb1c0d747c1848e 0x1f8c3e580db0e5a 0x169a0d7c8290e42) (w 0x7dc3424ca789aa 0x326e64d8a029b73 0x1f6a4ddc92b1375 0x36c417480b9016))) (q (q (w 0x168e44f85a29be7 0x227e741880d0fae 0x168a0eac1d515ad 0x37cc39345a384de) (w 0x178c02d4ad78b46 0x4151889f1b42 0x151a02dc54509aa 0xa5c0fb805b1c9a)) (q (w 0x15141c38775089a 0x75463e8435021a 0x1e042e383fd091e 0x148c63381d30b96) (w 0x202a02dc24716c6 0x151426a805b15ae 0x1e040ea8c7d052e 0x148c63381d316c6))))) (q (q (q (q (w 0x74c57e85a280b7 0x148c4ee85cb0fa2 0x168c6dc8afc83a7 0x21622a3c7d10f96) (w 0x151426a86850b46 0x16c29185470606 0x16146b78d0e8a8f 0x74c2a38775091e)) (q (w 0x16c0ea8b630f02 0x123c3ba879a83a7 0x172c18185c707fa 0x148c0e987bb05ca) (w 0x16c14b8b630f02 0x16e0ea85230b86 0x16e02d856d1901 0x16c0ba8c871209))) (q (q (w 0x39f202dc523170a 0x16c16085cb02ea 0x1a144e541d38a46 0x152c0fb8775052e) (w 0x74c2e383fd091e 0x31f45b185cb0f02 0x754291805b0582 0x1a146918858852f)) (q (w 0x91c21a810d131e 0x152c0fb8297089a 0xff40e9848f0eea 0x172c2e38c7d0ada) (w 0x2d8c0ea805b0582 0x31fa02dc5230f02 0x74e10580db058e 0x93214bc5110b79)))) (q (q (q (w 0x2a172c24f1b0a 0x30f221ac28f052a 0x124a247c00318c2 0x151e5ff884b00da) (w 0x151c42582d918e5 0x4046378b8c85b3 0x8c26741018a8e 0xf542498c9f1452)) (q (w 0x1d54181848e8047 0x86c1ea8a330046 0x29243d785471096 0x19fa011c2d90202) (w 0x12b4011410187aa 0x8c29987b08047 0xce2011c1010f4a 0x1a0c28a84751756))) (q (q (w 0x17dc3d04101895a 0x48411284a50296 0x1e7c253870f0046 0x87a10dc3ab0f56) (w 0x35746624235846a 0x82c13287fd0f7e 0x152216cc25304a2 0x15bc22444758a5e)) (q (w 0x123e29b86f08893 0x1ffc40684851d39 0xa4c3ac44cf8a6e 0x178e21088ba8b87) (w 0x26623bac453171d 0x912405c3150842 0x1c8c3d9834711fe 0x152440048ff8f9a))))))) (q (q (q (q (q (q (w 0x2a9c11f82b48a93 0x27760fc81f71aba 0x20f2514c3bd0cc9 0x3abc402461d8c3a) (w 0xc4a56bc94703f2 0x15bc4df4afd84de 0x2d8e0a089f6937f 0x1faa56dc8cd15b5)) (q (w 0x1b7a513ce4f144e 0x2bf2369c64b0da6 0x173442946df9af2 0xccc16082c9058e) (w 0x34ea199c4bd097e 0x5c40bb8265130e 0x12e426544bd82ea 0x80c49e44bf8976))) (q (q (w 0x190c3138c89049a 0xc0c3e4833315fa 0x12e425f817b1772 0x5c43f084bd0976) (w 0x357c427817502ee 0x12e44724171848e 0x5c60b887af0976 0x5d600085311921)) (q (w 0x1084599417182e2 0x34ac66c417784de 0x5c617e8171106a 0x5d2199c2fd149d) (w 0x32641f1417182e2 0xe409a86851a62 0x229400d806f0c82 0x6c57486410072)))) (q (q (q (w 0x2a4707401b80de 0x34ba09ac641014a 0x169a0bac06f07c6 0x135420484b9923a) (w 0x2a4583874b1d1e 0x21c71980b9026a 0xbec39a806f076a 0x6c1cf40b98e76)) (q (w 0x2e4052817506da 0x103c00d83a0814b 0xc1c027401b814a 0x21dc0728a5c814b) (w 0xe8401c80a48173 0x1eea052c39d0696 0x57a09ac7db0172 0x1e2403784d31b8e))) (q (q (w 0xcc01e811682eb 0x1c6c0d68bfa8697 0x10e43ed88290f86 0x3542fe8637129e) (w 0x23ac09a44399bb2 0x421c811d0582 0xdbc019803d060e 0xbec1da808706ae)) (q (w 0xf741fd8cd50036 0x1bc05281750602 0x2965638bd08067 0x1c82019c1750066) (w 0x1a143f187cb186e 0xcc1b680a4826b 0xed4445403382ea 0x21c18080610676))))) (q (q (q (q (w 0x6e019840f0036 0x2f2019c3570171 0x6e00d806f1b8e 0x219a052c12b0e89) (w 0x393c3dd41759bda 0x108447e4439944e 0xe846ca801a8977 0x2f4225ec01b081e)) (q (w 0x25a400d84bd081e 0x6e00d840f097a 0xc2400d44bd9476 0x173621d8cd4897f) (w 0x1bc1f38dc70175 0xd841ee40bb897e 0x5ac6814361866a 0xdbc1f1816902ce))) (q (q (w 0x29c051806f06d6 0x59e0b8801b0176 0x1c8442c84550975 0x12ee4c786851052) (w 0x12ec2d58b171a95 0xc1418581310696 0xf741bb83fb07f2 0xd5c25e83b507c6)) (q (w 0xd842e684bf021a 0x1bc00d80bb014e 0x1a1400740a782ce 0x29c1b6806f0616) (w 0x6c05d81670146 0x6c09c839e814f 0x2f433f801b814e 0x2f22053c2fb0006)))) (q (q (q (w 0x12944fb40bb82e2 0xc05b80a7028a 0x33c00540bd85f6 0x5c40a28d0b03fa) (w 0xec4358d62819f 0x10d40208115007a 0x7fc05d80cf0186 0x29c05e82fd0002)) (q (w 0xbec00180b7028a 0x5c46c8403b82e2 0x1060fe8524807b 0x1ee43d487750f49) (w 0x424784cf0f56 0xcd41b28be0814f 0x29e1a880a68177 0x20142a581fb1581))) (q (q (w 0x28d467e850506c6 0x1040b8851714e2 0x141c1c580648083 0xc428b81bf1b7a) (w 0xba40b9851705fe 0x2cfc053810c8063 0x7ec018406592ce 0x145c17c80410a96)) (q (w 0x19619a80648063 0x1942608bf70a09 0xbec147823d022a 0x32ca053c2e902e6) (w 0x6fc03280090076 0xbfc52785070982 0x11ec1c78387014e 0x274c2a280310916)))))) (q (q (q (q (q (w 0x1040b9854b03f6 0x145c15b82f905f6 0x136451e81e88063 0xcd4018828914e6) (w 0xee0b883388063 0x248a020c1711209 0x5c453d406582e2 0x2f60b88b02814f)) (q (w 0x1a005c1710015 0x5c45c4400782e2 0x33e0b886528187 0x11da08ac1710cc5) (w 0x5c43a7413182e2 0x59e0b88a548273 0x1c2a0f4c171172d 0x5c461941fb82e2))) (q (q (w 0x8f60b88bca83fb 0xf02147c1711789 0x5c4530433582e2 0xd2e0b88a348673) (w 0x33ba1b0c1711655 0x5c4511437782e2 0xe3e0b88d028717 0xefa1e0c1711a21)) (q (w 0x5c46c743bf82e2 0xfe60b88d8087c7 0x124221ac1711915 0x5c4749447782e2) (w 0x97e0b8825e8917 0x1aba247c1711c09 0x5c4715449182e2 0x12f60b8855e8977)))) (q (q (q (w 0x68a15ac1710569 0x5c42a841a382e2 0x133e0b88588897f 0x218a282c171141d) (w 0x5c4080452582e2 0x5c60b889dc8203 0x1b6a218c08d0861 0x19dc57e45519ae2)) (q (w 0x162604c89b48abf 0x1561c080550181 0x1fba329c6851a61 0xc043d1466389fe) (w 0xca41958aa28cef 0x264556868e8cff 0x1c2e17e86848d5f 0x1a123a7c5330fd9))) (q (q (w 0xc2c39b47758606 0x1adc339868f0132 0xca4195820b0ab6 0x1f2618586848f5f) (w 0x21c454d82a70625 0x27443fd42a78faa 0x9bc3fc84d912c2 0x180c31782a704ca)) (q (w 0x26434786750c96 0x1f543d787c90e6e 0x1dd434287bd0e16 0x1dd61f387ee854f) (w 0x1f52153c74f054e 0x23a437782fd1caa 0x190c45887d48e9f 0x1ef45b885fb05fa))))) (q (q (q (q (w 0x1d3e3a787150606 0x32ac22981a507c1 0x1f5401d87f10592 0x2da417e825d0a8e) (w 0xc0c3de8329095a 0x36bc17e87d484bb 0xf8633f86b90c96 0x192c4d189d10fa9)) (q (w 0xf842ad87f90d72 0xca4195825d0416 0x1fcc18187bd048e 0x97615387f50e9e) (w 0x32f40f389f51295 0x1fe44f48643133a 0x145417e87d516aa 0xc0c3de825d0ff6))) (q (q (w 0xa9c3fa83290656 0x79e19483250cc6 0x976194832b13e9 0xf8619483271621) (w 0x31cc01d83fd0b05 0x160e2568b690d06 0x1fb2331c6af0ee9 0x1e1c33186af8a6e)) (q (w 0xc1439b41e783ce 0x33ec38a466383ce 0x2924525811d0fe2 0xec10e806700e2) (w 0x73c01e859b0ff6 0x6940b9805b039a 0x252c5d581830c62 0x1ef42568247064e)))) (q (q (q (w 0xa9c3fa830b0cc6 0x334a01ec1e70e6e 0x166c0fd84dd130a 0x47628c8515095a) (w 0x1fcc3f884530bd1 0x2ee415e8c49079e 0x2ea408e816f099e 0x142c28a87fb0592)) (q (w 0xc2c17f87d5007a 0x1cdc1238329064e 0xa9c3fa84ad03ce 0x1fea01ec6630f7a) (w 0xad43ea81d51196 0x2fd460582650526 0x10843fc84d91aba 0x2343778abd0fe6))) (q (q (w 0xca419284070d1e 0x1ae432581e70e6e 0xf412e86b70ce6 0x14dc1f387ec807b) (w 0xf43f7830b0f0e 0x1ef201ec1e70e6e 0x79c39b803d060a 0x1424068835a807b)) (q (w 0x60e0c386e4823b 0x158a0e7c3ad0fd9 0x12b46bd41d5895a 0xca4192884883cf) (w 0x1fdc298878684bb 0x2554185803d054f 0xf6c509435b8fde 0xf9c1ad43ad9a82)))))))) (q (q (q (q (q (q (q (w 0xf601e87f7039e 0x127a0e7ce810e6d 0xc1c3d1435b815a 0x1a143fa4509807a) (w 0x17a601e86768a33 0xc1c34281d50fe9 0x1e8a331c03d0f46 0x1fb233bc03d0612)) (q (w 0xc1c3c385370cc6 0x198e01e87a30602 0x32f2347c525093d 0x2a6411b89ed07c6) (w 0x312c28f4237895a 0x2582108c1730422 0x29cc0eb8477033e 0x1cda0cfc4d91556))) (q (q (w 0xc240e743e38612 0xca419385e90f7a 0x198c3f8803d0f46 0x1a0447d86d2839f) (w 0xca41938e8088ef 0xc1c6ae82a68a3f 0x108c3fc86ef051a 0xc943f7840704ba)) (q (w 0x97601e87a30652 0x1cda153c5090f0d 0xd82284c6770a3e 0x1c54068851f96f6) (w 0x19d43018b710252 0x1fc41b58bf304ba 0x1fcc33b87370a12 0x29c222425d8f7a)))) (q (q (q (w 0x974357450986ca 0x146401e87a30602 0x1c5212ec2a703be 0x167c3fd84870e5a) (w 0x1ad42aa867f093e 0x1a0433e89510c96 0xc9c19283e101ca 0xbec3ea83290656)) (q (w 0x9740e7803d0f46 0xa9e1c5849e839f 0xc9e52683258682 0x73c1f1432984ba) (w 0x97c3fc83290fe2 0x1e8c12e83010f7a 0x285c3f741cf807a 0x1fdc3fa87ed039e))) (q (q (w 0x1e1c29885350a6e 0xf601e87a3060e 0x286c655899706e5 0x15ac61682390572) (w 0xc444819d0aca 0x6342568c97000a 0x12b462441cf8dca 0x152c0e5839284bb)) (q (w 0x4e465584a3057a 0x25640568d250076 0x6740e7825d07ba 0x142568c971112) (w 0xe372818b0006 0x34842c08b010075 0x12b40018c3109be 0x1b940c68889033a))))) (q (q (q (q (w 0x7cc4ac835a8007 0xc2568c3d0dca 0x72e1d083728273 0x24616825d07b9) (w 0x7cc4a18cab0396 0x30f4372830303de 0x4e609c8003095a 0x1b94256825b0ad5)) (q (w 0x12b412d8b0c8397 0xf720e7c1390dca 0x1b940e581cf036e 0x20420dbc0090272) (w 0x3542ff86dd10fe 0x121c3588e6d1a7e 0x172c1848259089a 0x7342b5859b076a))) (q (q (w 0x8641b984fd02e6 0x56462d81bf0ada 0x2ff419783010ee2 0x22240ce84ad09d2) (w 0x4e40c482fb0006 0x127a0e5c1b70dca 0x348412d856b066a 0x73e0ce84ad09be)) (q (w 0x96c11b82110b35 0x12b40e781cb04c2 0x6dc09c88890dca 0x2c3410c81588397) (w 0x32ac40e8372839f 0x6dc0e781cb1286 0x1b9400181390312 0x147405e4003895a)))) (q (q (q (w 0x61412b88b90b62 0x32ac01d8bdb1296 0xe9c05e4139895a 0xf7409c8c2d1a7a) (w 0xdcc3b880091952 0xec1a083530686 0x12b465589431296 0x4e62568c490006)) (q (w 0x29242df80ad0ee1 0x312401d4185893e 0x146c25681850682 0x264c24f41858006) (w 0xd041b1803a8313 0x2ebc0c4c189036f 0x616001818515ea 0x31245d781890005))) (q (q (w 0x2a7c01d4189895a 0x6fa0e5c25d0312 0x2ee465483010012 0x1dc40cc81e51172) (w 0xd4c1a18b570a9a 0xc256832f17b6 0x6240e884fd030a 0xe0e5825d0272)) (q (w 0x4a209cc4df0b59 0x163c01d418590fa 0x29c26d84d08313 0x19341a78be30f12) (w 0x6661b2803a814f 0x40a0e5c3c90075 0xea081c44716b6 0x72c20a41cf868a)))))) (q (q (q (q (q (w 0x79649485b683a3 0xf4228844f1591 0x2c605883f28423 0x159a12bc4ad0b35) (w 0x2fa401d425993f2 0xf646a380bc84b7 0x1f3212ec4ad0012 0x1f943d9885f1b5e)) (q (w 0xf2c20a426190c2 0xc4fb425b84b6 0xda44ac85010a2e 0xaf6256825b13ce) (w 0x7bc0c7816d1ac9 0x18e42b58cd3042a 0x56c1ec8d1f1152 0x96c6558be3057a))) (q (q (w 0x4320c7c493095a 0x1ecc04380991bae 0x96e1878e2912fa 0x186420d85790705) (w 0x17f42fd89290d0e 0x218215ec03d08a6 0x1445c343299276 0x133c2c3835c80a3)) (q (w 0x113400f8d6c8657 0xd162328e18866b 0x1f92028c0510975 0x324c5de4353862e) (w 0x841a786e486b7 0xfcc4a3402197c6 0x1f941a3886c8707 0xe9e3a382fd0727)))) (q (q (q (w 0x179454d84151035 0xbf43f28b050c7a 0x1d1c039806b01a2 0x82c078872301f2) (w 0xf2e3d980ff0f9a 0x2dc21f0ca9b1035 0x1f343a383e390e6 0x1f9407f83470e46)) (q (w 0x1cb225dc0f101f2 0xd1c57e443f887e 0x344c17e885f0fca 0xc1c3d980f101fe) (w 0x16e427882b0899f 0x190c267886105a6 0x17f42fd86371252 0x206c2b687b31536))) (q (q (w 0x26241c18569060e 0x1ac0688d4110aa 0x3e43a3807300e2 0x3c439180ff0f9a) (w 0x1ce18383ca80e3 0x82c04c8db51535 0xbec1f987b31036 0x1cc00084bb15ca)) (q (w 0x3e43a3806b01a2 0x1c603880ff0f9a 0x1b42b483fd06ed 0x1c42228a330926) (w 0xc2c4c4407387b6 0x2b9455d40f99426 0x1d1c07cc0f901ff 0x11346f0849d0c76))))) (q (q (q (q (w 0x206c1ed8071088a 0xc5a1c1c7b300e6 0xf2e09d813d068e 0x3e61ed807101f1) (w 0xa6449d84970b5d 0x1f343918c370fca 0x328c3538164892f 0x195c278850d0fca)) (q (w 0x137c20d8c6b1816 0x360c098849d10c2 0x18dc49486430d0e 0xec42fe85fb092e) (w 0x20245098855165e 0x20e41c180f90756 0x113451988450ee6 0x1f341ed8071088a))) (q (q (w 0x16743d980731036 0x15b42dd40f9807a 0x17f410189290ad2 0xb4c04c8a7911e2) (w 0xbfc55e829c8707 0x15a42d78a53042a 0x192c17f8352853b 0xa742b685bb0db6)) (q (w 0x218416983830e8e 0x3e423988f50e46 0xf6c0388445089a 0x1ecc039881b0f9a) (w 0x113431d8b9481f3 0x18ec4dc429d8e8e 0xf6c0388445089a 0x1cc41c881b0e8e)))) (q (q (q (w 0x125e4478b9486a7 0x23d4391838310c1 0x1d1c3e6844d08e6 0xf6c038844506a6) (w 0xd1a1a9c0731036 0x1f9413086df1b06 0x2e54348864b0f66 0x111422682ff10be)) (q (w 0xd4c40d83db00e2 0x3e43d980731072 0xf6c038844508e2 0x26247018ae480e7) (w 0x1cc185800118f2 0x1ecc07c8353048e 0x18041838c7880e7 0xc0c63c407380e6))) (q (q (w 0x1cc00288c70ad6 0x135a039c00907b6 0x16846c382730d42 0x21c444885a481f3) (w 0x206c57d86fe86a7 0xc1c05943839072 0x218447a8cb08977 0x1c8c5b18747098e)) (q (w 0x23aa267c8090f9a 0x143604c84fd8592 0x5143a388610fca 0x314267813d1b06) (w 0x133e3d987cd00e2 0x133a28bc8f10e45 0x2460780670406 0x87c1198075000a))))))) (q (q (q (q (q (q (w 0x19e40d84bb00e6 0x11cc41c89750939 0x190c226872d0e46 0x18b431384450d1a) (w 0xbf43f2826d049e 0x1c43d9885d0166 0x206c3e680750406 0x2cc18380670dfe)) (q (w 0x140048d5080cf 0x1054033423380ea 0x1d40028009181e 0x93e183898880cf) (w 0x368c1a344cf9426 0xa7442f45199b06 0x4c42398aa11072 0x145c3a3429d9036))) (q (q (w 0x11143e6829d0a2f 0x133c3d987470132 0x38a4188429d9036 0x368c28c8cb90fca) (w 0xa744308d831416 0x418587470132 0x1ecc11a821f1be2 0x284c2558203099e)) (q (w 0x1cc03a807100ce 0x37d2033c2331036 0x1ae428382d30bce 0x156c3918c4110c2) (w 0x12a41b0803b00ca 0x1f340048dc50f06 0x10ec1e883b500e6 0xdac50988a500e2)))) (q (q (q (w 0x82c03889891b26 0x1a2119c0730f9a 0x127c4ba406980de 0x2c3a11ac81b1526) (w 0xed411a806904ca 0x206c18587470132 0x228c27f406987ae 0x206c1da80690876)) (q (w 0x1a6185874707ae 0x1a211ac5f70e45 0x1ecc03987cd0416 0x2622034c303060e) (w 0x24002804f155e 0x1f9214ec30500d2 0x245c526443b85fe 0xc2411987b2899f))) (q (q (w 0x2abc027829d00d2 0x1a400480051312 0x1a4509898880d3 0xa76185823380e2) (w 0x38a455081310889 0x1f94255895f048e 0x1f345098d8310c2 0x1c40348073010e)) (q (w 0x1596044895e8a33 0x1cc0338239043d 0x87e136856480cf 0x146403b807b0dfe) (w 0x1d1c3e680730fca 0x21841238067053a 0xbf403880691b06 0x32e41d340678466))))) (q (q (q (q (w 0xf9c2f283e080ef 0xbf43f28b050c7a 0x1d1c03387231972 0x1f34039820b053a) (w 0x19e1198e790466 0x19a119c0a10829 0x1a450989890606 0x4572806780e2)) (q (w 0x19c25d40698606 0x76431284468473 0x51c2398119022e 0x52c3f2411780f6) (w 0x11c431b84a3160a 0x145c53c88610bfa 0x1c408b87470e46 0x1f9208bc0690f9a))) (q (q (w 0x82c397814909f6 0xe9c00041d98f66 0x1bfc0ec8cb90a6e 0x1ecc1058099022e) (w 0x1f3403388090472 0x206c3a3807300d2 0x1d1c1c18808822f 0x2ec1e8803a83b3)) (q (w 0x211a11cc131088a 0x16ac11f847d1842 0xcc426f85b1147a 0x251c03980710472) (w 0x2404582423980ce 0x2fd411c423f94f2 0xbf43f2823f0e46 0x1a43e6820b1bf2)))) (q (q (q (w 0x440d809900e6 0x2baa039c06715ca 0x1cc11cc0990732 0x76440d87471012) (w 0x1eca039c067022e 0x1ce03380730976 0x1ecc03b8bcd0261 0x105411980b50dfe)) (q (w 0xf5c5728001088a 0x19c038800900e6 0x3534396406980d2 0x1a403380fe80e3) (w 0x1ce1858c3c80d3 0x1c8c41c80db11fd 0x1de151813d0282 0x1f3205ac07b0191))) (q (q (w 0x29fc4304117860a 0x6ac41688fb06be 0x388c63c89890c86 0x19840008317099a) (w 0xeac1d886d10616 0x106c01e80db108a 0x22cc5ca849d10be 0x1c8c17f83470fca)) (q (w 0x262206dc82b0f9a 0x20e418581ab8006 0x36e182806901b6 0x2624256839b1879) (w 0xc1414ec009000a 0xd7c18283ca86bf 0xbfc3f2830b0166 0xd7e348864b013a)))))) (q (q (q (q (q (w 0x12a409d839b00e5 0xc143e68d6b00ee 0x141de853510aa 0xbfc034882b0012) (w 0x440d87b3013a 0xa7409d4073933a 0xd7c18280db027a 0x2d203bc81b013a)) (q (w 0x22c4391831904ca 0x1f3414e80730c86 0xbfc3f283050276 0xb5c35140b5813a) (w 0xc5c353849d04ce 0x1dcc32186870632 0x1da06dc03d108a 0x20e445980db00e6))) (q (q (w 0x2d409e81410e46 0x1ecc17f87e500d2 0x1ce18580b31036 0x1cc07f809d1bad) (w 0x38fc41c40738612 0x3b4034844d1166 0xef4373407780e6 0x20ac4c48d410416)) (q (w 0x31ea04ec7cd00d2 0x1a43e6882b03a6 0x1f9440d87b30e46 0x1dc00280f705fe) (w 0x2ce184807301da 0x217c68983bd11fd 0xd1c04e86df10c2 0x20ac17f830b0fca)))) (q (q (q (w 0x1407b80d100d2 0x2cc3d980ed0e46 0x20e403b830900e6 0x2bc0c74073957a) (w 0x276459849c80ef 0x15b41e980810801 0x316c13a8a39036e 0x1134416830510be)) (q (w 0x2430c849d10c2 0x1a1c04e86c31056 0x30f419d8adf1236 0x1ecc37f881b000a) (w 0x20e403b8de10612 0x2b9403480730006 0xc2c000898918f2 0xc6413f8c688103))) (q (q (w 0x19d4337864b0d66 0x196c35e8179169e 0xf436886570caa 0x113c22987630fca) (w 0xc2c34288bb08a2 0x1bfc09088450ee6 0xe5440d8de1077a 0x20ac039808113d6)) (q (w 0x4da04ec03d00d2 0x2ce105826d151a 0x27604e8d391071 0x1ecc21d826d00e1) (w 0x1bfc184885d022e 0x274391881b00e6 0xed45cc409d8102 0x1f9205aca7d18ea))))) (q (q (q (q (w 0x1ae417f864b1432 0x1f34105830b016a 0xc243d980ff060a 0x14040809d015e) (w 0x1052039c0730dfe 0x20640d80a107b2 0x1d1a04ec003128d 0x76a057c0731c72)) (q (w 0x207c0578861090e 0xa2c18088470f9a 0x1cc3a38069050e 0x2be25281490fca) (w 0x1ecc05ac88512f9 0x51c0398747015e 0x99425281490fca 0xc0440f8184815f))) (q (q (w 0x1a413280af053e 0x1f940a380730e8e 0x612057c4a50292 0x207c37f885f04fe) (w 0x36e03480730e8e 0x36c4bf82c90651 0x1d1c03487cd103e 0x5243f2814700e6)) (q (w 0x2be18080af094a 0x1f9406dce530dfd 0x1ecc076c8850292 0x1d1c2528147015e) (w 0x25fc3a340af80e6 0x3de17d87e500e6 0x1cc08bc6c10e8d 0x1f943e680691056)))) (q (q (q (w 0x23a437f413b85f6 0x4ee180813a836f 0x9940e9c1850e8d 0x13c4ac81c4850f) (w 0x240398005060e 0x71609d8861090e 0xdf4204841f08d5 0x17fc72c80b9122a)) (q (w 0x21141de82230116 0x1bfc3e687471056 0x71440d4223807a 0x126403980690446) (w 0x4ec18080af020e 0x2be09d88610b8a 0x3b209dc6b31909 0x129405787b311d2))) (q (q (w 0x2d42057c0730e8e 0x1db2076c7cd103e 0x17f44a7882b1852 0x1a40578b7d024e) (w 0x19ea0e2c0730e8e 0x2bc5be882b1852 0x88e039874700d2 0x127c20883430081)) (q (w 0x71440d8223076a 0x2c6c18187cc8447 0x1c8c415822310c2 0x17f4494894f0c6e) (w 0x1a40578b7d024e 0x2562111c0730e8e 0x88c0008ae5009e 0x2400281c51036))))))))) (q (q (q (q (q (q (q (q (w 0x30a436e41c580e6 0x2df44158415076a 0x206c0438069015e 0x1cc3a381c50132) (w 0x88e1a3897e838b 0x7143d982fb0fca 0x1d1c03480af16fa 0x7143d9830100e6)) (q (w 0x2df41808222838b 0x1a40398747015e 0x1a9c2ec42238fca 0x17ec11482d70c86) (w 0x2c2c2c489530622 0x1dcc3d98e290132 0x88e11187e5108a 0x88a114c46f0bf9))) (q (q (w 0x2df4391882b00a6 0x71404080690e8e 0xc42111c0af00e6 0x1ecc132828b8132) (w 0x16ea14ece9f0b5e 0x2dd414e856d123e 0x2df4391882b10c2 0xa1c49d429d889a)) (q (w 0x1f945be8223053a 0x2bc0e2849f0102 0x2ac403480730e8e 0x88e17e81aa8103) (w 0xa1e03481c50139 0x1ecc1c983030355 0x834582429d96fa 0x6a431b827b04ee)))) (q (q (q (w 0x22c53285fd0622 0x1f341a3881b1b7e 0xa7412383010832 0x1f94143800310aa) (w 0x14c04086ff0446 0x2bc5be8723108a 0x71403480730e8e 0x1ecc714828a8103)) (q (w 0x130c4b040af8fca 0x27c06541a99292 0x74c3f2409f80f6 0x27c132807305f6) (w 0x27c1808346813f 0x28e204fc2fb01ee 0x211442f827f0422 0x186424e85ff10fe))) (q (q (w 0x206c52d85fb0d0e 0x34dc0d482628197 0x239c0ed894900de 0xc043e68a8b0196) (w 0x127430c844d10c2 0x296c2fd86430d0e 0x1bfc5f6881b12ea 0xbec10c87e5013e)) (q (w 0x1cc3a380691056 0x2182037c0811072 0x20ac2268453003e 0xa6418c87e4813f) (w 0x17ec321893b04ca 0x58c15e40cb9536 0x13bc35286bd0a26 0x29fc1bd8c6b0cae))))) (q (q (q (q (w 0x25d420d80cb10c2 0x24a4343809f093a 0x2a6c2fe85fb129e 0x206c41c882b108a) (w 0x1a404fc03d0b3a 0x1d1c03787b30102 0xbc401740cb80e6 0x127430c844d10c2)) (q (w 0x1c8c54d85fb0d0e 0x1c8c0a2807b14be 0x20e40658df914be 0x1ecc034882b0102) (w 0x1cc3a3881b00de 0xc8c0358a36805f 0x1ec01782ed018a 0x37e452f8723028a))) (q (q (w 0x20ac04088390196 0x206c03787b300d2 0x842017c0730e8e 0x169424e86190456) (w 0x17fc2fd887f0d0e 0x31654d86bf00d7 0x217c422802f04ca 0x20441c80cb1bf2)) (q (w 0x1bc3d980691056 0xbe03987471036 0x1ecc4228e290189 0x9d406240f790be) (w 0x37e407b802f0dfe 0x211440d80cb10be 0x1cc3a380691056 0x1bc3d980811072)))) (q (q (q (w 0x49c0358952805f 0x8c415787cc80d7 0x15a41088203118e 0x18dc43f85a50ada) (w 0x2400285fd0bfe 0x217c01783d9108a 0x20ac040883908a6 0x1cc3a3812900d2)) (q (w 0x1cc36a87468197 0x1bfa07bc0811072 0x32c13a81638466 0xbc1ec87b301ee) (w 0x21d2065c06f10be 0xf6404080cb0466 0xdec21b40cb805e 0x19ec2fe83c5129e))) (q (q (w 0x21842148453024e 0x1b405088e70dfe 0x21140298415010e 0x20e403987471056) (w 0xbc1ec84030102 0x1f9207bc0cb00d2 0x43c16082f110da 0x127430c844d10c2)) (q (w 0x26c42fd87230d0e 0x3dc0b18089024e 0x1ecc01783d90196 0x1d1c034882b00de) (w 0xbe040883900e6 0x1772037c03d0bb5 0xf42344081807a 0x3de01e832c8197)))))) (q (q (q (q (q (w 0x24ba0b1c03d0cad 0xf432c41a9807a 0x83601e860a83b7 0x174a108c03d0b9d) (w 0xf45224223807a 0x98e01e88ba8463 0x55a13bc03d1315 0xf45b34157807a)) (q (w 0xa1e01e8d7684f7 0x442145c03d1af9 0xf41244111807a 0x55601e81548493) (w 0x3a214ec03d08bd 0xf436840e9807a 0xaf601e8e8c853f 0x1f6216bc03d0f9d))) (q (q (w 0xf4233430b807a 0xca601e85e28647 0x262201ec03d00a9 0x1566e3818f0606) (w 0x1541808c7918e9 0xcb6023869480ab 0x2b0202ac30300a9 0x15602a88090606)) (q (w 0x366a151c2a300c1 0x48406a4303820e 0xd7e1ca8dca81ab 0x1c8201ac0350ba1) (w 0x1a143e5837b8bee 0x6b4531437d8ca6 0x1f8c39a87bb0e26 0xd04247843906fa)))) (q (q (q (w 0xc0417d8943051e 0xf3c1ce803f0612 0xe7c02380010896 0x204c3f2403f86da) (w 0xd601a803e808f 0xfe3a2897f0fc5 0x32621bec3490c19 0x25fc3a643839156)) (q (w 0xdf41c143938fd6 0xd601a836d0012 0x8d63f282350f99 0xe0e4b780990209) (w 0x21621cdc52d0e41 0x1ec43f187cb1b5e 0x13fc3d843a790b6 0xe7419d86850ca6))) (q (q (w 0x4342e880451c0e 0xdf40048c99006a 0xd61b6844b076a 0x1d121d8c5350f61) (w 0xdc4a143c58a6a 0xdf40048c99006a 0xd6455836d0ba2 0x57c01a8d931bb9)) (q (w 0x111201bcb5b006a 0x8440d4437d87aa 0xf661da8e808797 0x26ca1f0c26f16d9) (w 0x216c296886112ae 0x30742c7877e8807 0x75c1a0803b154e 0x106471e84c88833))))) (q (q (q (q (w 0x100c43089570d8e 0x10660b88a728807 0xaba20fc537101d 0x326a014c2ad0052) (w 0x1f343f283471972 0x9b404480ec868f 0x18dc27b82b281db 0xef405cc5fd0172)) (q (w 0xf9c08680991536 0x10a6105824710aa 0x10ee40f8c9b0f99 0x17f422fc6b30639) (w 0x2114135826f0252 0xb0c40f820b0ee6 0x13ac21d82c9058a 0x7242de44678f9a))) (q (q (w 0x154c54141c985a2 0x3dc10780e308a2 0x17ac2f686230422 0x4c02b83f500f2) (w 0x17ba02bc22b0182 0x18fc1288057169a 0x1ddc46786cb0c5a 0xda02bc42b0112)) (q (w 0x83e632807986d6 0x8463b0852f0d29 0x12b46b583bd1759 0x12b4616422b8952) (w 0x12b4254809087eb 0x11a667e8a1a8123 0x2cda235c4530ce1 0x39c43d941bb8376)))) (q (q (q (w 0x11342e589d4891f 0x3941cb87d68947 0x36c472544cd8592 0x1ae227dccf908a6) (w 0x3a0c0c245139ae2 0x38a40c245198fae 0x15e610589fc8acb 0x16f650188d515f9)) (q (w 0x17946cb81110615 0x16fe229877d10a2 0x173e74183190fad 0xe940d481110255) (w 0x192418c41118bca 0x174e21381110ba3 0x11342298b870fa5 0xbcc0f485908bb3))) (q (q (w 0x176e32d81a88b23 0x17763ed80e50f75 0x1b9219fc33f0ded 0x12b45dc45e3881e) (w 0x1ca400b87228bcb 0x2840328764802f 0xf5443484930686 0x17a617e86528927)) (q (w 0x166a2f5c3430075 0x110a2cdc15f02ba 0xea221c3d701e2 0x64c49645ed87ee) (w 0x88611082be8bdf 0x1bf20b5c16b0b35 0x2b1442c42bf8a6a 0x358c1f388190842))))))) (q (q (q (q (q (q (w 0x16c20988428b37 0x350a209c2fb0f62 0x15045c8460b87ce 0x172442c856d02ae) (w 0x58c178869f021e 0xfa42268d6d08a2 0x1a1c204849d0c32 0x17fc2fd887f122a)) (q (w 0x1c8417c87cb116a 0x206404c88411362 0x1d1417d87b10c16 0x792087c82905fe) (w 0x249c45a85fd0a7e 0x24ec2b6885510b6 0xa642d783351aba 0x1ec4087842110b2))) (q (q (w 0x206417f874505f6 0x35b2087c8290c16 0x39642fe844d13de 0xbe43e588b501ca) (w 0x264414810f077a 0xbec3d8860b1032 0x2432087c2ff0e8a 0x1784159825303c2)) (q (w 0x2a6c2fe85ff0c6e 0x1d1430588190132 0x1ec43e5820b05fe 0xa2429341e585f6) (w 0x2140ee83910b2e 0x46408d85cb0b92 0x1c840a282f10106 0x1d140f280d101a6)))) (q (q (q (w 0x17ba041c7cb05fe 0x81c1298b95059e 0x18dc2f086871406 0x399c2fe85ff0bf6) (w 0x11f439080d314f2 0x21043b78083089a 0x206404c80bf061e 0x43c17f87450c16)) (q (w 0xbec3d887cb0416 0xb4414b80f68107 0x3de142892d0c66 0x106c07b822d1449) (w 0x94c5ca849d0326 0x24a42f086871a6a 0x82c2fe85ff0bf6 0xc3c420876f17ba))) (q (q (w 0x1f2c041885b017e 0x1d1417d87b10132 0x2fe305881905fe 0xbec3d88e6f0f95) (w 0x182c40c82ff0e8a 0x1ec40bf890c81ef 0xb342ef411b85f6 0x46c13b8a0305a2)) (q (w 0x178412981930516 0x2f742fe85ff0c6e 0x20c42d80bf01ee 0x21043b787cb0416) (w 0x1ec430588190132 0x20e17f874505f6 0x206417d88f30f61 0x2fe17f87450c16))))) (q (q (q (q (w 0x315a041c2f90105 0x6a413b865b067a 0xdb400780110516 0x11142238807076a) (w 0x1ec17e80010a6e 0x2064420876f0232 0x1d1417d87b10c16 0x51422e846105fe)) (q (w 0x119439082f90f96 0x33207bc10f089a 0x14dc22288070036 0xa5417e844d0002) (w 0x3dc17682e91086 0x43c2328721028a 0x6a432d833c819b 0x262429b859b152a))) (q (q (w 0x3c00882fd0002 0x33406880f301e2 0x1194230845d0e42 0x1ec430588191082) (w 0x43c17f874505f6 0x26240ff8412819b 0x216c226808301e7 0x2622041c2fd019a)) (q (w 0x2fa066c0010b36 0x20e17e80cd0106 0xbec17e84891311 0x12f41988376817f) (w 0x394105806a819b 0x1d1404480570eee 0x9d4420876f05fe 0x216421582fb0f62)))) (q (q (q (w 0x3de04186fd017e 0xfc41c085b50195 0x21fc343863f093a 0x5542ff85fb0246) (w 0x9d44a988c3024e 0xf2087c0890856 0x1a1c128849d0026 0x17fc2fd85f10bc2)) (q (w 0x384052842b04ea 0x4420876f021e 0x3dc05f885905fa 0xbec3d887450112) (w 0xbfc49380830dfa 0x1ec404488788027 0xf604186fd05f6 0x216a052c69f1269))) (q (q (w 0xbf4226846501e6 0xcec39240f38026 0x135464784d11032 0x21fc12885a702f6) (w 0x1a1c345862f1236 0x3cc24e8d630d22 0x10ac13a82fd0002 0x1bf405f8859007a)) (q (w 0x3ce17d87b10106 0x2d6412887091031 0x358c34886870c5e 0xbf4000849d079a) (w 0x216401e842b04ea 0x1ec404186fd017e 0x3de07984ab05f6 0x304084810b1405)))))) (q (q (q (q (q (w 0x18b431485f30c6e 0x3cc07b89271a6a 0x9d42158013007a 0x20c37e80bf10b2) (w 0x2bf2009c2fb0f62 0x3a8a01ec5c90582 0x91c69a86270c86 0x2041c0130b3a)) (q (w 0x2fe0c881f9126a 0x1f2c644819509ad 0x153405f88431832 0x216c0b1805b0d3e) (w 0x15b42b784d50702 0x21fc2d285a71382 0x210432186470c4e 0x1f8c5998855089a))) (q (q (w 0x91c75140bf8026 0x2fe00980bf0b3a 0x2574060c4df00c9 0x26f4000401f803e) (w 0x3de0b1869881e7 0x20ba084c3810195 0x390c39a410b826e 0x1774565410f8fba)) (q (w 0x3ac30c411b8fb6 0x48e04588ea81d7 0xcec43f8ca71111 0x39443b81250bfe) (w 0x12b402841558116 0x1ccc0838056832b 0x1e7c3ab87c70f82 0x11345ae859280af)))) (q (q (q (w 0x1a7c2a084d6820f 0xedc228816302ae 0x1a1c204849d0c32 0x17fc2fd887f122a) (w 0x1ea43cf873110ee 0x55e13a82810f5a 0x1ea43cf81550e61 0x21fc60f415582ae)) (q (w 0x21dc07285ff00d6 0x55c02b86b103bb 0x1bea02bc10d02aa 0x114c131415582f6) (w 0x24541f0840882af 0x31c20f2c87f0bc2 0x11ac3e941f9879e 0x114c72c42078f86))) (q (q (w 0x2b844bd422d877a 0x9b443242818002 0x18d43ed87a90f86 0x19a40d442858116) (w 0x81c3e2405d80ba 0xad42978846852b 0x268c0004297900a 0x82c1de87c28533)) (q (w 0x208a166c5570aaa 0x1d243df42e9910e 0x2262176c0991bf6 0x1d246ac42f183ca) (w 0xc3e105810d0132 0xcd63ee892b12f9 0x42e48a81e50215 0x2f7219ec91511c6))))) (q (q (q (q (w 0xc2c33d436d8bfe 0xef4072884d0617 0x24946a984210132 0x14a43ed43778546) (w 0x2646e6833d105e 0x2e1c66442a38546 0xede04c8e7a8723 0x1d6a1f0c0690d29)) (q (w 0x15bc0ab8a9d0592 0x264116442b8842 0x249421081750e96 0x3884599874688a3) (w 0x3732235c7350e96 0x22d43e944898132 0x29ba25ec8310f72 0x26b438742238446))) (q (q (w 0x274226bc4a70f52 0x10840ab4527933e 0x1c3c49287968a53 0x1c9c21081dc8a7f) (w 0x16222a0c0990a86 0x1ea438d882f04de 0x1e7c3e087d08a9b 0xe6e1cd87228b2f)) (q (w 0x125e22984971169 0x92e164824b0bf9 0x17a062c26f0189 0x102c65a82510032) (w 0x188423080e10c4e 0x36bc36f83110c86 0x422230c26f0592 0x14b442d410987d2)))) (q (q (q (w 0x14b441b43e990c2 0x4c22f7c8390b37 0x1d7c23045f195c6 0x2cf404c87491006) (w 0x202c5ea89990f26 0x86c3d245f391ae 0x1084230421b8132 0x182e1da856a88c3)) (q (w 0x16f2306cc1f1099 0x5bc1004621858e 0x311c65e8d0f0b2a 0x188e6b985958a2a) (w 0x18966028a0119f9 0x1edc43382c91405 0x23a4442462d8fd2 0x22d436c80608c67))) (q (q (w 0x18e647486f48c6b 0x384231ec61d072d 0x35b41cb463f8a6e 0x109c0884657862a) (w 0x17ec346849d1b2e 0x1d6432186490bb2 0x402d8eb113d2 0x1f2c3ab87c70a6e)) (q (w 0x38c2e941118a66 0x15bc2298397079a 0x1e7c3fe81110fa6 0x1f1c3ab87bb0fa2) (w 0x1c7c60041118f8a 0x1edc1cb8eb100b6 0x41ca883d1332 0x16c38745d38a6e)))))))) (q (q (q (q (q (q (w 0x11545c386250d2e 0x176628a8397089a 0x18438e866d0b21 0x16c04882c719fa) (w 0x3ac42ec87ab0b7a 0x14dc000839500a2 0xf6420a409181ca 0x23c04a806106b2)) (q (w 0x113c4a986bf010e 0x1e4c1cb820b04de 0x24418a876f1082 0x2460728533072a) (w 0x3ac43f0844d1401 0x2f5402d83970a2a 0xe542e980910f42 0x44407285370002))) (q (q (w 0x16fc2e840918c7e 0x1ee4105826f12a6 0xd66072839708a6 0x1eac1ecc2c90b79) (w 0xd660728359107e 0x1fac227c453072d 0x18f41ac85bf8fba 0x18fc08880e50122)) (q (w 0x33f41df8b868123 0x4460288eb100b6 0x2afa05ac8e90169 0x1f4c05a87111bd2) (w 0x1f2c3cf87fd0222 0x14cc1ca87bb0fa2 0x18fc04885370002 0x266408887b6816b)))) (q (q (q (w 0xe426181f486b3 0x7344ca8ceb06e6 0x2e1c2e58a8f145e 0x33cc08884a7077e) (w 0xe628a80511d62 0x15e40d788e90df9 0xd6401c87931396 0x14dc0008533072a)) (q (w 0x394593862c8073 0x1c3c2a88af88223 0x6be13784a70f72 0x10e42de8b310f71) (w 0x18cc4a941cd81ca 0x6bc0e684a70416 0x1c4a0d7c11101ca 0x7d637681cd91d2))) (q (q (w 0x1e843f585791d36 0x39401c8111035e 0xe6048863f016a 0x3392048c2ed00c1) (w 0x41c05ac84315ae 0x6541af8315072e 0x14dc01c80010a66 0x41e67180e5072a)) (q (w 0x6be3d5844f0f71 0x5ec0c785e30c3d 0x12b403588c31bda 0x182035c851107e) (w 0xbb60438099031e 0x394176814d00d5 0xe5432b406b84de 0x1ac2df43598a66))))) (q (q (q (q (w 0x41c31e81af06b2 0xe47088ce301ca 0x17ec31a406b8a6e 0x2d2083c72d0c86) (w 0x41c390848716ba 0x276a05acb3d00b6 0x1e4c4e580b51662 0x1ac0018bd5167a)) (q (w 0x429983951c22 0x164201cc0390a6e 0x317c0bd871b06b6 0x34d46448b05010e) (w 0x33f432186271126 0x14402d8eb113d2 0x1463d4826f0416 0xc0c13b828b0645))) (q (q (w 0x2542de83ed1252 0xb2448489a90c8a 0x20c42b78daf12be 0xc1c3d4826f00a2) (w 0x20bc3e188250ece 0x5ec2f183f480a3 0x9440c7802104ba 0x190c230862700c2)) (q (w 0x1ea457e826f05da 0x208c41883070592 0x20bc0288003032a 0x20943e187db19b6) (w 0x14dc00080390ece 0xf9c0304039872a 0x1e946d7880e80a3 0x1ae3eb87bf101a)))) (q (q (q (w 0x384205ac3070e01 0x6be05a81079ac6 0x155412ec6ab0d71 0x172c181c56d0582) (w 0x37ec131844d13e2 0x14543ab87bb0f8a 0xd6603083bd0952 0x231436e8a4110e5)) (q (w 0xdce28a835f81ca 0xffc31282d50bf1 0x300c6bf80871676 0x10841318dcd089a) (w 0x1f743f4811b0dda 0xef41ac83730eb6 0xc1c66e83e700c2 0x46e0d780390a2a))) (q (q (w 0x18aa16ace970f95 0xd2472f83490242 0x2a5c1ce4397956a 0x3a042ff8357122a) (w 0x10841dfc3bd118a 0x263c342885907ff 0xb541cb8061060e 0x46e0d7811b0956)) (q (w 0x23a41cbc1351b31 0x1840728acb0dfa 0x1a1454087cb10b2 0x46c05a84ab060e) (w 0x7a208dc121035e 0x6be28a85cb140e 0xe40908e090a31 0x6e44748d44889f)))))) (q (q (q (q (q (w 0x191c08585fb1bf6 0x1e7c4f480990c86 0x42e03087bb0fa2 0x1f743f484210545) (w 0xef41f383730f42 0x1186020849e86e7 0x1840858373140e 0x46c227851507ce)) (q (w 0x1f446fd82f08217 0x2c4c34780610132 0x113c3dd879f0ffa 0xbc608584ab0236) (w 0x2e21b9c4ab1625 0x216445a820b0132 0x2e61de80e50f6e 0x1084105826f1b3d))) (q (q (w 0x39409083bf124a 0x146621084888987 0x2e426187a10fba 0xbc41b980610d1e) (w 0x2e608d844f0216 0xb2418385bd0f49 0x3824406880f0502 0x42e09087d70f7e)) (q (w 0x1d5c3e28dfb02ad 0x352472e411b80c2 0x46c47486eb1bde 0x1841de89030e22) (w 0x1f442b7812107ce 0x2e408587bb0fa6 0x1b04433411b8072 0x10e41c942f18fd2)))) (q (q (q (w 0x1b0441f870511d2 0x7321b9c0e50242 0x1f743f586ed0ac2 0xef456583ff06e6) (w 0x73607283e700c2 0xdce3f186c110b5 0x73417843939d2e 0xe405c810b0236)) (q (w 0x30145ae8cfc8173 0x1cb427b86788217 0x201c2c9871713b2 0x2b5c67288048237) (w 0x200408d81cd96ba 0x16c0ca88070d0a 0x22d2056c6d9015a 0x3a0c056806110fa))) (q (q (w 0x6546b18e110f4a 0x4843eb87bf1c12 0x2eda056c0b90072 0x2d743ac411b89ba) (w 0xf9c05642f1980a 0x14d411b87ca87ff 0x7a2227c3070002 0x2e0417844c395fe)) (q (w 0xc34742f18986 0xc343cf82f10f82 0x4843e883ff089e 0x2c52178c0ad0172) (w 0x4d446243eb87d6 0x4d61f5834103d2 0xffe1838b4b1629 0xc1c0008535072d))))) (q (q (q (q (w 0xe5e05c8121046e 0xb0460681ad007d 0xe5c5a5803b023e 0x39409a83ff0682) (w 0x48417883070002 0x1e6c05c80ad046e 0x47e05c8307046e 0xe3c6738215177d)) (q (w 0x3ac467f8a2115ba 0x2a5209ac3e7095a 0x21643d888370842 0xac41638540835b) (w 0x18dc32184f71376 0x2642fe85fb14ea 0x1eaa10ac0e5116a 0x6b410a82b18a7e))) (q (q (w 0x130c29283eb0676 0x18417880e5089a 0x484186813507ce 0xe5e05c80ad023e) (w 0x2c541d085211585 0x26ec22a854087ff 0x22d410a85fb0c86 0x3940d680610562)) (q (w 0xf9c178868f00c2 0xc3409a83ff0676 0x2e40568121023e 0x1644602838e842b) (w 0xffc1a08b81042a 0xc3409a83e7072e 0x2e4056811f0242 0x108434787dc842b)))) (q (q (w 0x1fa41ff833b152a 0x18409a82150f42 0x39408f830d07ce 0x2e409080ad05e2) (w 0x1f5c360880e815b 0x47e05680390f7e 0xdbc3628ccf08d1 0x222209ac4ad0012)) (q (w 0x2c3401d834109b6 0xf9c09a8ce70432 0x12b454c8ab517ca 0x1f146fd8618826b) (w 0x42b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,129207717544050),(3,98967590600839),(5,98967590600843),(6,139104932995150),(7,1053922586415644778),(9,128655813328993),(11,9298276037809067155484),(13,14161666199),(14,8670956108524597166144),(15,139104932814962),(16,129207045775474),(17,986406528108871734),(20,1414163272303001611),(21,284753715345052498620337020950),(22,19109802617489906538005272892369387551),(23,1080944732324888602),(24,8892389102153331114141),(25,7489787966576105086998),(26,14698537099),(27,8670960626971927199878),(28,74962293128640821201592351),(29,14228750536),(30,96723400720670894487773239),(31,8633941004493057916954),(32,139103322218696),(33,544759813501309575274909819018),(35,131954281734208),(40,13893058646),(42,1080982120619196528),(43,175868340457649411013287148184984416818639939595083798),(45,139104395567159),(46,6936866365004294652356235629264966),(47,247616118444883903609112182790),(48,14362820694),(50,139103053766856),(51,1080984320984899696),(52,131956093378672),(53,792357796619792005222221922382),(55,1823976541990764550),(56,34759015656393339046174742),(57,131952066846832),(59,1058464120603566194),(60,1058466873409659014),(62,139104932528309),(63,66497856869814173953056908),(64,1841990940500246534),(65,4746383463504526401776000793239574),(72,614085967227581342913149722655),(78,1080987620258463858),(79,41377089701773414897772038017914232858),(82,222108395626536),(83,72845713659586789931827335),(84,136903090692231),(85,4584356940863936239962730404036722),(86,626472622171531059920158547999),(87,5030631850959625708466891609333786),(88,986406529787158675),(89,2332702436106670095721047907311638),(90,76473708761182570936721523),(92,614091105309825607285860950047),(93,8670960626972396986483),(94,9298276035064046960754),(95,4746383463504526401794694638403639),(96,1139547610560569563),(97,1135044011470069875),(98,164715609117155299606560010454332373983258),(99,959382729845317782),(101,37480390175752495332687900),(102,9187464955237345362034),(103,9335174027361318961352),(106,981886983817388059),(109,72541157491515054270701590),(116,14942272559708702466054),(117,37782510941183410327478328),(118,4868318102952823195203302232154137),(121,136902486597678),(123,195170025504844),(124,62476170260689030605502825692962062370),(125,72543186845076880935141488),(127,16107815071),(128,1139543212648259698),(129,66499000662538279307149450),(130,131957100298294),(131,15705161911),(132,4575242941376037019676),(133,76473450443706896271777906),(134,14362787926),(135,5030619481231008661753662960197696),(136,5111781296414860992291271262822431),(138,76473745650166570851860680),(139,72541378911016574880587835),(141,132504440201385),(142,94909347827387610566189106),(143,614091105309888660983943749663),(145,391848905735921689),(146,3247018808625449877526),(150,26106216547),(152,121510733349021),(153,136904969724018),(154,74962293205216309928190066),(155,12618090910408166268950),(156,9187383877797789630616),(157,126034796857414182844719159),(159,9150598484287764537398),(161,9150598470542459920441),(166,37782289463144991978414102),(167,15101288605),(170,129200267255847),(171,309519770017737215563648319522),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(177,222657816199244),(178,14905419600110310195234),(179,15101132957),(180,95117554827398),(181,9298275986130812846194),(184,136905372344495),(186,9298276029016866521177),(187,4464621025927757307959),(188,23757406307),(192,1324083581899038726),(193,1058454775425720434),(194,35737886253082),(196,1121531011081502901),(199,129207045898354),(202,9335137998014477090930),(204,1058466323184050376),(207,1139547611097129074),(208,13289005225),(209,139104932864114),(212,213311967363148),(213,1080987620258201714),(214,5030617005350560813799029124358170),(215,1139543212648005789),(216,1531950),(219,1080987616164053016),(220,9150422813659485626426),(221,1062978719373975691),(223,837765199746654346),(224,4612122900030191558685),(226,1080987615492989040),(228,114859537981668596111482906),(229,986406530055766216),(230,42041724006834881439638625697986920526),(231,968390481808662663),(232,986406529585971350),(233,8855148785698723004442),(234,8670956116773820547186),(235,16712081581),(236,72543814282106352920887408),(237,224307083640908),(238,20106885871129542798751118058454245398),(242,1042382087327481035551121268758),(243,8670938102375042629746),(244,139103053611165),(245,8892375602900260929718),(246,13892968583),(250,1013415473569824792),(252,1121520566727778418),(253,98968060395688),(254,9335038901779036323954),(255,16174817449),(259,5111707018196643172749321368453142),(260,4612122917624927969311),(262,216060746432588),(263,129207382008015),(264,1080977170065604742),(265,102816485367922),(266,871584749322829038142922383418),(267,9150404799260976144438),(268,100617327632498),(269,542280003749715227038449917975),(270,837769598330101906),(271,37783174906860529969782809),(272,465521978768795551508016021619),(273,2878011849765139070982),(274,963870386419859479),(276,86745039725303814443991066),(277,581900428362091132477839433750),(278,309519770017737215012013072406),(280,14942272545964605792262),(281,118211594100883),(282,8855301948774091194399),(283,1139543212647964786),(284,396364601266462751),(285,299616249518986732075724759071),(286,1139531116342476954),(287,2398342469450127876118),(288,136904768463029),(289,1117015863091470423),(290,12765583798204147130397),(292,14351832620417824284678),(293,710615365687965782955581202463),(295,16108044471),(298,1085495068377850032),(299,9298276035061899214962),(300,113647624244424871515144248),(301,74962256185607575357104159),(302,24897921084),(303,1121528814138826959),(304,792357796619945127609552519280),(305,284755528881373903497284141090),(308,1139547609620979900),(312,139104396075177),(315,15089702383366206349318),(317,4132561623150076985388),(320,76170370343984864209256479),(321,2028399433919380983149711151349784),(322,4422040718792915483331490442633241),(323,1824026575273467997),(324,139104932995265),(325,1837537374155579485),(327,9335038906177552965786),(328,1121523863517569138),(330,5111721883151140672952913604591638),(331,1121509568993919144),(332,136905372475438),(334,1837523630058872861),(335,213311967469652),(336,27649384504),(337,5030577388247358108008079270797343),(338,16712007737),(339,15101288648),(340,238052656554043),(346,1121528810447405224),(347,15101075613),(350,15054128499942016950360),(351,128653061382168),(357,856729466342246424166632407071),(358,916141522391061676920597569591),(362,128655344197690),(363,117270416639050752291512379),(364,6288057066463505758112884468269078),(368,37783396492985339442855992),(369,9335133469124001595504),(370,93702597957880921314410536),(372,8265123232001669980187),(374,8670807446850034196503),(375,1139535513248047272),(379,7084401006901038776476),(385,9039755839675749253185),(389,960671697210023681998889107478),(391,337595669013110004594551962325130880147487),(392,2398346976348290105366),(394,128657894522976),(398,503638508511097502809284319162434658304034),(399,120960977133715),(400,1589880075775041558),(401,63140865400600210235890985673886760988),(402,123709756661959),(403,129207717552335),(404,299616249703458678613350137890),(405,1117021914298490994),(406,72543186917134474973069424),(409,1062978719843885228),(410,74961665822243221166874646),(411,1139531116678127770),(412,8707921672962383143112),(414,69955653855569445169670854628402978838),(415,118207701319704),(418,37783396492990288788676637),(419,594269254159224484082668666935),(421,98967590625448),(424,1117015867252736089),(425,299616551602849651702133833759),(426,16711803081),(428,23112760260770772580187819379996477980661347106874),(429,118210990227606),(430,134156190892146),(431,76473265363700736638541855),(432,986399382491603098),(435,1053963273782313099),(438,230903280754719),(441,76170960576697542755442719),(442,8634067138824709456076),(443,528159444072965385446566491709793819385887),(445,8633778846316418785311),(446,990912328974418034),(449,8855491097759551512599),(453,123709890977992),(455,8043744285425212391538),(456,626470506329994801637519245342),(457,76170960576739873953112095),(461,131957100085276),(465,1581135),(467,792357796619918106011788296298),(470,1058466322848047218),(472,128655074705455),(475,93695994163116321102151711),(477,16712081525),(479,62566154326069963429208095),(480,616562451916671906465533198450),(481,1139531664017686696),(482,128653464035358),(483,16174997705),(485,30226244885662377158197254),(486,4464634536726975152184),(487,120410819158130),(489,117112149532786),(490,120410953375858),(492,37783396492972694656442394),(493,120410684416114),(495,963886882650996851),(496,1080984316354281584),(497,292766965087592477),(499,1761487),(500,138554573144188),(501,1053963823470993606),(505,986406529786888339),(506,8670915572832033456242),(508,9335110971468507898056),(513,9298280523269973966960),(514,436943330768375441550184389349291197915186),(521,626470506293101325034971873386),(524,16712081583),(526,9150296712870456139806),(527,138552290541615),(532,39881586469936667691935302378536034330),(533,3894532165485191297845280232816699),(534,1139547610694467698),(536,11437526309087280939033),(538,98967590600871),(540,1135012671697158205),(541,4868318102952823195203302567895071),(543,292766415130451997),(545,8117553798961654112403),(548,37783396492984790827851801),(552,2810231492345568855080013181682822329930539067),(559,567611593492233933940398745359607082057762),(560,16980385992),(563,39881606779602410751957295374520475679),(564,1058456975187476648),(565,74962256118053584033742878),(567,126035128862779262621941786),(570,7896134288641394221145),(571,12803161852187295359035),(575,118211392954527),(576,1013412182954844214),(578,9298276019114752237646),(580,34759975017706603835482143),(581,9335137985368885264541),(582,777474102996887604790609461278),(583,8855274924974552252467),(584,1085466478256726191),(585,626463856499964028143958958194),(586,76170370253894177950154810),(587,309521583406466636955775328287),(589,4243161012903637934102),(593,71334888480496226650529822),(595,123707273224246),(597,15705333875),(598,15772442738),(599,9187564045422384496754),(602,277331515939561726010775109666),(604,1544801199621603384),(605,16107815095),(606,708177872841491424612241301535),(607,1013431426622922867),(609,1139543211708637341),(610,132506319397033),(611,562982392370028573),(614,510089329237018575083804254239),(615,71032472508556705922474015),(619,7018270861774328734662755027959839),(625,131953946181686),(626,136905372393641),(627,1080977173152276544),(628,1117024664621220008),(630,129206173704365),(633,940939013525403961419945697309),(634,209465354231867),(637,9298239996920775581789),(638,562985691508891670),(639,391858252256043039),(642,136905372270706),(644,4766911016672049768654339180806282),(646,4612077867333056913439),(647,1121530462869315794),(649,203965514342431),(651,594258977182804472331392925718),(652,299616249703454172812820275231),(655,986402131404890266),(658,1139539363686490319),(659,203967796092987),(660,309521584070576447407985901602),(661,1135039063399170220),(668,1751961834812457006),(673,9150404801458388541468),(675,8338914727845095194738),(676,8265105228602035347534),(678,5030577378574623272927198748041247),(679,7018189138991282721664266175774751),(686,113812742463655),(687,4464503914743447609375),(688,37783396492986989851140125),(689,8670987648569691291822),(690,614090802119094935114110722074),(691,134155586650226),(692,134154512908402),(693,124258908258418),(697,132506721837223),(700,36574249060222102396944409),(701,14905527722240192970804),(702,1139547610560602333),(703,139104933027954),(704,136905641074802),(705,1085496717511155826),(706,139104664330354),(707,139104664068210),(708,26296534919090934823247901),(714,626472622171607621113958744179),(715,5030592244737567328732507689680954),(716,1135044011469987955),(717,128657893761120),(721,4464634540573453680695),(724,1008905284121591904),(726,9187523489386238115992),(734,36574249087246450819522586),(736,711654509138894875),(737,75262495293066586417733690),(738,139103321694361),(742,995413179554685074),(743,11807033213144284971086),(746,1080966171660509242),(747,14315123789751604543522),(749,179776862715980),(750,8043645209524696244251),(751,15089887040847405711394),(752,3449143),(754,8671014649824275660914),(755,3547451),(756,106113476214814),(757,118211728736455),(758,121510196510920),(759,131957100642400),(760,9298244509317503606941),(761,2765610946135797801733424321379469899818868823),(762,66196141802114400809312278),(763,35738087579677),(765,3383583),(768,1017933924591100018),(769,3547423),(770,14499591230488700059682),(771,8670987648570161209459),(772,14794739135668052885538),(773,124256760250451),(774,206724829847640),(775,76170591763467142023053466),(776,9335137998015013798062),(780,1585335794821455960),(781,3383599),(782,9298276029017134923869),(784,36574249087245900795060250),(785,6490997545790706143284233430261825),(787,3383607),(791,3547447),(792,8707921672960638042284),(795,3416379),(796,1013429773462618136),(797,194069641224223),(799,1499215),(800,711649014735487006),(805,3547457),(806,14430126215),(807,13651694059682269716535),(808,1819515829223014446),(809,95668115750942),(810,3187043),(818,12618009843415447429145),(819,113260368609334),(821,8301597846898756517944),(822,119861197480051),(824,34760196396652087829258262),(825,3514711),(829,3394610782210705539094),(833,1085496717980950733),(834,1425515),(838,3514721),(839,139103926231247),(841,9335038907277064642675),(842,1080944184179867760),(851,175926222970921),(852,1116972981198831736),(854,72844901912760708811284618),(856,129203220398110),(857,3416435),(858,3449203),(863,3209985700644520189978),(864,562999985562935327),(867,16712081644),(868,131957100331066),(871,136905372475561),(875,11585118278274758623261),(878,414381199000330266),(879,36573585126071831024336951),(882,129205905178738),(883,37782326473739374294351901),(889,37783175050993310903001119),(896,76473708761182570936647795),(901,1581163),(902,136355146301553),(908,9150639005135377096734),(911,614091105937131996633853861981),(914,12618117929805699014681),(918,1441187618846343197),(929,106108710928407),(932,396364601266266134),(936,414381199000330269),(938,819735405792378934),(940,837768498281513018),(942,864771402066083904),(944,927821796849270862),(948,981883686357368922),(949,1008886590141939808),(950,12765664863547799822362),(952,9003029041347177382002),(957,16980385997),(960,139104395944109),(962,12281446446),(965,9298212941231439978587),(966,131956429209654),(967,4612231017210124443704),(968,131953609941046),(969,128656686366774),(970,4612122917624928018491),(972,3247018813574862856218),(974,4612122915974116999197),(979,846816880043695580120248672326),(986,10589363421503380185110),(996,1302635),(1008,864790096045736000),(1011,19109802617489906722472713629464903711),(1022,9150449853955188408377),(1026,927840490828922958),(1029,9150639026031869763671),(1033,12281847872),(1034,1666451723256750181),(1035,9298086840439994327101),(1039,8855419042361449373723),(1040,126035128903319903525101618),(1043,1139547611298799837),(1053,4612095886679771406365),(1057,1053941280395296874),(1059,1080962878159519856),(1061,1017933926738837618),(1067,23689682966),(1070,8855256894083166822423),(1077,1085496716369961130),(1078,2398346975798534291481),(1079,1139539913509404845),(1080,11437373169657520209951),(1083,1288079525166702614),(1085,29058670648),(1086,19260776504),(1087,3449209),(1088,3088705),(1089,8892393559568301957176),(1092,129208187142258),(1094,563003285641371677),(1095,2892063),(1097,3383611),(1098,1135039612953886923),(1099,131951999328286),(1101,25300574264),(1102,1116992773347090489),(1103,614080526249628212967766605884),(1104,1058466873409683663),(1105,13893189703),(1106,14430101706),(1107,9150666048729750560883),(1110,136354475212913),(1111,131956025860186),(1114,10551947485560669921311),(1115,8855301932278463569979),(1118,131953878376506),(1119,131956429242426),(1120,131954281029696),(1121,2066283055127776673814),(1122,157236270161951),(1123,842271545871089778),(1124,11437526296992653131814),(1125,1441220604597854264),(1126,1135044011469906035),(1128,837771247731761298),(1129,139104596893867),(1131,113260301795358),(1132,4611978784842518511658),(1133,725165861937872960),(1134,8154325639884241059904),(1135,139104396075240),(1136,123709823656089),(1138,127558516924591),(1140,15100780697),(1141,35738154688534),(1142,12952387614),(1143,9298276030116244635762),(1144,4611951758295274070038),(1145,3579082729849721643039),(1147,131957100593242),(1148,5111677307638172462085565896876110),(1149,3383643),(1152,2580767),(1153,37783211917454912755327005),(1155,1139531116141191322),(1156,4464634531777360658488),(1157,2629943),(1158,1581102),(1159,12654984380961251581974),(1160,544971292730974230),(1161,71032730763038616022532234),(1162,3449175),(1164,396364600662286358),(1165,3383639),(1168,284752808613717738307371589654),(1170,9150593984536427307062),(1172,3416445),(1173,9150593972441799458873),(1176,7600770169994775822358),(1177,131955221053470),(1178,197919139815464),(1179,113262583488576),(1180,131955221332032),(1183,436899747295928380),(1184,106115086336030),(1185,129206173646962),(1186,1058466322847522843),(1187,16108044494),(1189,129758144053362),(1190,74959267578856266007511130),(1191,3416411),(1196,14430101646),(1197,12987070844371909402653),(1198,139104932921458),(1199,37783174906860530037088278),(1201,14020088505352482938909),(1202,132504440135849),(1203,129206509478086),(1205,563009333223759931),(1206,990912328639283339),(1207,131957100101662),(1208,128656686170142),(1209,1134992872366907451),(1210,8855446079355061403737),(1211,72846488039973085749190712),(1212,113262583087151),(1214,35737886253078),(1215,35738154688538),(1216,113262180384815),(1217,8670987641972487217325),(1218,16174620839),(1220,16108044462),(1222,128657893621807),(1223,128657894260832),(1224,1135030266030686301),(1227,13892698247),(1228,136355147006072),(1229,284755830743754298146871984154),(1230,3383667),(1231,3039553),(1232,1445719259778662450),(1233,136905372475567),(1234,864792845160399020),(1235,4612208495362153349176),(1236,4612208486566060326968),(1237,11807051246232075632705),(1238,104576695600647841765384221),(1239,616564261504849560192244039702),(1243,226503757889592),(1245,792356586808465621361402019936),(1247,13873000950870357991480),(1249,37783396492986988307562525),(1250,9298275992726473170974),(1251,9335169526510470668403),(1252,27649384508),(1253,9150639008432972570679),(1254,13651153631026661179442),(1255,68311614263863674535338006),(1256,175930249584699),(1258,9298167939323516395550),(1259,1116976274834137143),(1260,2398342472749400956954),(1261,138554170261628),(1263,1116998272919207993),(1264,129207784136843),(1265,1058466322848465038),(1266,131956428505167),(1267,129207784038539),(1268,175929981149239),(1272,1139544862318485724),(1273,7084369466306188484638),(1275,16107962574),(1277,2066283061724846440473),(1278,4464359791307088150553),(1279,139100838338653),(1280,139104060407989),(1281,11585073225236054728730),(1282,1103499570611110003),(1283,16175169737),(1284,105564860842038),(1286,71335294236808805858263178),(1288,2150160746651047763975837141057542),(1289,1058466323049865370),(1290,124255954870343),(1291,15772344527),(1293,1058470170803470504),(1294,131954280882240),(1295,32040223946947669793529866),(1296,1058470171138973835),(1300,103367400765086945107173401),(1301,113813010899103),(1302,1085496717980688557),(1304,139103321710749),(1308,13872496542762007986201),(1310,1135044010866016371),(1311,131956428505135),(1313,139104932503705),(1315,129207046365389),(1316,124259646742642),(1317,1017933926604423282),(1318,129207314800838),(1320,8671014667418609451122),(1321,16712106153),(1323,157786428899416),(1324,1139539912234213546),(1331,8458391237142673787398800298926106),(1332,252231819058208790),(1333,1441220604597829661),(1334,73752592532275843088703636),(1337,16712081584),(1338,3394610777814538117142),(1339,14020088512500852293692),(1340,1288061931101593622),(1342,118211594543254),(1343,12765709902292852490266),(1346,35063091961364546388115530),(1347,963870379506655255),(1348,1139539913509396685),(1351,819754099772031030),(1352,7859141725703172726934),(1353,396364601467592726),(1354,3247018808627060531226),(1357,1288077325875011610),(1359,15906644173),(1360,136904365957321),(1362,94905288935630121780789279),(1363,16712106225),(1364,9298240006267967611082),(1367,129207314800782),(1368,15101075609),(1369,4280162592937189040150),(1370,124258706972807),(1371,113260167438364),(1372,15101288653),(1373,1302574),(1374,15100797081),(1382,1058470171944280203),(1383,16711958697),(1384,1139547610761887858),(1385,136904365760681),(1386,1121520564311597170),(1388,9150666038280631500938),(1389,76171514199762114736406643),(1390,124258706907271),(1391,12618009843414642122777),(1393,138554640253129),(1394,16107814959),(1395,12765561280205473407007),(1396,932341339932188702),(1398,1085497268340605103),(1399,990912325082046578),(1400,3514715),(1401,623994324019996184319509495980),(1403,1932094823784398874),(1406,1441218405574606903),(1407,16174932169),(1408,15101173963),(1410,11584848044704326213661),(1411,127557241856135),(1412,1950089428668399638),(1414,124259109585010),(1415,391843957598208031),(1418,1053962173465329862),(1420,118211593953303),(1422,4612122918174683832379),(1423,9335151511563212128460),(1424,113813010899079),(1425,123617277192009961460531234),(1426,9298240006267967209642),(1428,3911155618682440335366),(1430,1117024657037074511),(1432,4612095881731566403615),(1433,544997683224911928),(1434,8892393559566422908984),(1436,9298140884736309698590),(1437,9335169523761758765171),(1438,128656686399546),(1439,981902930495455347),(1440,7047012391),(1441,136905372819661),(1442,37782916774041237999403034),(1443,1135044011470176477),(1444,1017909183901720714),(1445,9335137989767267352750),(1447,12619041168280206852174),(1449,299616249518986732073845473305),(1450,139104932995307),(1453,120960977551507),(1454,1139531664151781490),(1455,396364600662286361),(1456,1666466567536140370),(1458,103674724075314193145274424),(1461,127558516859049),(1463,226507516026905),(1464,157234122448925),(1465,37783396492985339442847800),(1467,118211392790675),(1468,129207784562827),(1469,13893189833),(1471,1288114711418036255),(1472,16174669993),(1473,12765709898993713274909),(1475,1139543212648267957),(1477,128655745876015),(1481,1121520564580032626),(1482,1585333595798208599),(1484,1666456664415027250),(1485,1558357077675171922),(1486,1121525514261569650),(1487,132506319397062),(1488,132506319511753),(1489,959367886237016214),(1490,13652184952592550150194),(1491,136904366022857),(1492,1121528814138409074),(1496,777500097263769101223275757627),(1497,157236269932573),(1498,1135044010866090099),(1500,1044959370579132584),(1501,777520038599202472565867233302),(1503,1139534962686836850),(1504,14429659271),(1505,131951998918686),(1507,131956429013022),(1511,37783396492990289057349692),(1513,1139544862318362829),(1514,128656686448704),(1515,1058466873409265803),(1516,1819479540909793286),(1517,15168250022),(1518,157236001693727),(1519,3579082729848245280797),(1521,14429634695),(1522,1085496717980852429),(1523,1121525515402199154),(1524,14430052502),(1525,123709823656093),(1527,76473561092630749182853276),(1528,21476352065),(1529,129207314866383),(1530,16711491737),(1532,71032730754029767500349595),(1536,1116991675178483832),(1539,1139539913106604205),(1540,113260167569436),(1541,136904768495769),(1543,98416425255046),(1544,136905372745902),(1545,1139531116543623282),(1546,1139547610493149365),(1547,1139539913106481325),(1549,16980386011),(1550,16712081577),(1552,1139539913106366621),(1553,1080987069697179706),(1554,16711606441),(1555,139104932995241),(1556,1843293),(1557,950307905725521942),(1558,8338874179505261527154),(1559,131956429406304),(1560,9187577556224219463794),(1562,1121528813534494894),(1563,157784281145373),(1564,9187563984943204278331),(1565,139104597278893),(1566,1017922379652120710),(1567,23689961528),(1568,1067473522573025395),(1569,130306826453197),(1570,130306021105806),(1571,9335169526508390031475),(1574,139104664559841),(1575,7859263336087452590230),(1576,13892837511),(1577,1135039612953886861),(1578,124259243778183),(1580,120410953343181),(1582,124259244040358),(1583,8043744286519219970071),(1585,819750800968704143),(1586,129207314800775),(1588,921139219441970303187357958226),(1590,129206509101195),(1592,1121520566325100658),(1595,9298280541963685626060),(1596,131956630470770),(1601,544759813427198308464242081834),(1602,111829918476942290041921591),(1604,11437499272096421175334),(1606,123159128031262),(1607,127557778923686),(1610,8043618185727237677083),(1611,15167774855),(1612,8080637785666051260531),(1613,4243043903918284660762),(1614,562985691509047338),(1616,136905372745894),(1618,1139534963089514610),(1619,1693481561116835896),(1620,8338910223695174844530),(1621,129207784546474),(1622,131955221282874),(1623,1080987069697228864),(1626,12617969311018801094687),(1627,7600896314770914394139),(1628,8855274911783164182555),(1629,1540340479806816278),(1631,123158188138560),(1632,131956429291584),(1633,8080601732130087682126),(1635,113262180704314),(1636,810742502202261534),(1637,1121525511576952946),(1638,123159128309824),(1640,626472622171535567917967384691),(1641,129208186880114),(1643,123159128260666),(1646,626472622171607639805522198643),(1647,1139539913509134509),(1648,1139539913509036205),(1650,16174678185),(1651,74962293205176722878677106),(1652,8265123232005697019962),(1654,113262181335098),(1656,927825093706129432),(1658,131955221004312),(1659,391848905736118303),(1660,131956026753114),(1662,124806650757288),(1663,1085496717980590253),(1664,1058466873409249419),(1666,136905372827824),(1667,5131994359914411246737367526473750),(1668,139104932995253),(1670,9335174030106943537182),(1671,1139544862318485692),(1674,990912328639144093),(1675,9150566931049000927325),(1676,9150404784419448447030),(1677,9150548930945954291766),(1678,127557778587783),(1679,1017931725836279922),(1680,9187537018878160076914),(1681,4464634536726975143992),(1683,103367622207080622914215958),(1684,136904365695145),(1686,113643491624268673533354039),(1688,86869069873182),(1689,9150512902143969075257),(1690,11437499272096421175318),(1692,15100797085),(1693,74960116241692341310070841),(1696,129203019341938),(1697,15705161921),(1700,7896044219949998620695),(1703,11437373169657520111647),(1705,9150593986729276547159),(1706,8301904116411758010391),(1707,777516413555760094553181634604),(1709,710595718614070529746301829142),(1710,16712081592),(1712,4464548965584940310588),(1713,15705161775),(1715,1121528813534585014),(1716,9150566947541339070491),(1717,111829881506892948957519927),(1719,139104395698349),(1722,9335110967620351402099),(1725,1017931727178743982),(1729,1139531116342124698),(1731,123617129618052973334986786),(1732,837769598262911122),(1733,34760011924705550136500246),(1734,136905372393625),(1742,1950127362490720312),(1743,554652149554246349471216975898),(1746,62568626491552198438617119),(1747,932345189028266007),(1748,157233854013447),(1749,123709756547229),(1750,1013409982253522998),(1751,11806479223652350386231),(1753,138554572914812),(1754,86742604520875811462660118),(1755,1139543212648046761),(1757,8154023894309080105016),(1758,1085496717511073962),(1760,9298086840441269624910),(1761,5829855727767865974814),(1764,64684246675877799494352927),(1766,34759975017706603835285526),(1767,7489792475123534782486),(1768,9298140900131283918875),(1769,1022435325195247754),(1770,623996741465626866982448988210),(1772,10552519497145680912406),(1773,124257096310953),(1775,11585046203638290464813),(1776,8855401009271242760281),(1777,7896044216647773003834),(1778,9150548933144977547322),(1779,9298140883638609731611),(1781,8634040080387332194393),(1787,1058466322847604819),(1788,9150666047630171045977),(1789,9150593984536695742522),(1790,981871590654828571),(1791,1445687918059560982),(1792,9298240006262598221958),(1796,8043708259925788049435),(1797,1878069771875745852),(1799,9150296712869919252510),(1800,1499182),(1801,309521584070576447957808717883),(1802,1085497266461556937),(1803,9298023790046486437952),(1806,7084369463005371957271),(1808,9150449851754554531870),(1811,72846488553441174274629770),(1812,9150666030035837517881),(1814,1445719259778662482),(1815,131955221250102),(1816,1022430925538082954),(1818,37783396492987538466111544),(1824,123709823656095),(1827,7932964726946336424000),(1828,8633760840166997958711),(1829,9298140911124588765262),(1834,35737819144217),(1835,6862873378301334183967),(1836,3394610782212584628246),(1837,3911160149773885464586),(1841,68311614263863674467983382),(1842,15705161902),(1843,34759827313132582266462237),(1844,34759827313132582266462234),(1845,139104932823221),(1847,4243142982560129671199),(1849,34759975013187610843996191),(1850,1558366973212639306),(1855,284753715308100463677694885914),(1857,9150512907648506642489),(1860,391848905467682847),(1866,1499249),(1867,1499243),(1868,12952887326),(1869,37783396492986988307603485),(1870,36574286205931623916429337),(1878,7600923335263932358715),(1880,1139543212647899305),(1885,8265006138415520120928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e408f813505a9 0xbc604586ec8563 0x47c09a83930561 0x47a158c0b9015a) (w 0xc844e7439387ce 0xc2568dfb042a 0x852190c7d100c2 0xfac24f4397987e)) (q (w 0x35421c831087d7 0x2dbc48d872487ff 0xcec1ff88e90dd6 0x264190839707d6) (w 0x1f443e9879f0ffa 0x47c05680b90f76 0x1b92190c2b100c2 0x124467243978aba))) (q (q (w 0xf4c586832b071e 0x33fc1cb83410076 0x2b745108ce717ca 0x3143dc438f895a) (w 0x3164288175107e 0x3145988a7f1255 0x17f44a78ae70c3a 0x3941ce8357118a)) (q (w 0x3160628866872f 0x1edc30e82291169 0x11bc344444f81ca 0x24943d584530c32) (w 0x2640a6449181ca 0xb24227849104de 0xe5c19d81ad018a 0x125c3ee40c581ca)))) (q (q (q (w 0x3143d087eb0fd2 0x6b64748704818b 0x9bc04c8b6f07fe 0x219c25e87b90bf6) (w 0x13bc27b8b44872f 0x129c387845b1076 0x345a227c2c90f62 0x9bc44e846f11d2)) (q (w 0x2642fe814d1396 0xe5c164844f116a 0x59c389414d81ca 0x18dc4a7892909e6) (w 0x1fac3f188b50bfa 0x314571814d0f42 0xc841588061015a 0x2e408f8393071e))) (q (q (w 0x2b61588121061a 0x1c0405cc6851051 0x2e2062c0ad060e 0x2b40628237060e) (w 0x274444085a0818b 0x47e2b7854509aa 0x47c28584f50b71 0x354c08fc56f0592)) (q (w 0x1f0c41783e700c2 0x51c06a897e829b 0x47c21284a50dea 0x20bc1f38061029a) (w 0x51e41887c30592 0x51c18381350171 0x1f6c01c87ff018a 0x18e42a640b9815a))))) (q (q (q (q (w 0xa8c0308d53084a 0x1f0c01c87ff07ce 0x2e43d4882f0fb6 0x2e043b440c5815a) (w 0x1842a684c316ba 0x48402d830d07ce 0x1f6c3e180390ffe 0x31405680b90f52)) (q (w 0xf9c2af8060818b 0x31441881358592 0x1f6c41780b90f52 0xe405687ff0f86) (w 0x2b6226823a8073 0x217a05cc03913ed 0xe425d40c58a5e 0x22dc2e28860828f))) (q (q (w 0x3b42de83d90dfe 0x51c65680e50f66 0x31429780390172 0x171440740ed8072) (w 0x15e41ec8ead0de2 0x3b440687a50b7a 0xe40a38cad01ca 0x3b601c8cf90172)) (q (w 0x1f320a3c3e71bf5 0xefa0a6c0391d2a 0x59e1f380611bf2 0x59a11bc42100a1) (w 0x53407680391d2a 0x208c01c88ae82cf 0x6dc11a416782ce 0x39409081d304fe)))) (q (q (q (w 0x59c0a68e9510be 0x3a54415414d8072 0x15920a6c039029a 0x5340b3c039103e) (w 0x1f443fe8b32836f 0x144c18e41d3828e 0x9ac0c242358416 0x326c16282c3046a)) (q (w 0x4b41bb423581ca 0x1841de8489005a 0x4b63db820b107a 0x61411dc3b31255) (w 0x3b40db81d301ca 0x5dc02842a3829a 0x20ac41187a90563 0x3b401c82a3105e))) (q (q (w 0x14b411a42a3829a 0x1edc3e88779109a 0x4463e881110b66 0x37c20680190445) (w 0x2a6c04c8d4f01c6 0x246c50b8061077a 0x1b2432185fb0c4e 0x1ff43ab83950632)) (q (w 0x3b40a680390f3e 0x36b42fb870e81bf 0x446088826f0447 0xf9c0308e690445) (w 0x6dc06f80e50222 0x37e151814d01da 0x285c3138c5f1a69 0x1ea418c88f70c86)))))) (q (q (q (q (q (w 0x1f0c41787a904de 0xe4076814d01be 0x17f42cf813a81bf 0x18424488b50d7e) (w 0x82c29687e3142e 0x1f6c49b88130f42 0x1fa43f287bb0bba 0x2e206fc03901be)) (q (w 0x2e606f8039013a 0x1a52076ce9710a9 0xbc2568ab516f2 0xe474a881f01da) (w 0x1f32076c0b901be 0x3b405c803903a6 0x37e2088c0df0006 0xbb400d81dd031e))) (q (q (w 0x20e43d98e29185a 0x2e401c885f005e 0x37c256800301da 0x22b209dc11101ca) (w 0x53606f813b0006 0x4ec07680030475 0x249459941b781be 0x334c43f825883a7)) (q (w 0x1afc0bd85ff0406 0x74c17688c3116a 0x6dc03080e5095a 0x44409d814d07ce) (w 0x3b405c80df0006 0x44401c86c88223 0x53613781048277 0x59a0dbc04b0659)))) (q (q (q (w 0x5340c2416781da 0x4ec0b3870d01ca 0x44607680390222 0x20ac00182b11045) (w 0x4443d488f7105e 0x37c01c80b901da 0x37c0018cbe8173 0x37e05c80390fca)) (q (w 0x1f9406f852d0fc5 0x219a01cc0390172 0x5403740b989fa 0xaac0bc81e30d32) (w 0x11141da85590aaa 0x24a453b844d01bf 0x38406e861b133a 0x23ac321864501a2))) (q (q (w 0x203c16489d112fe 0x1d7c4068701090a 0x13ac18380010a6e 0x37a076ccd70072) (w 0x23ac06880e101ba 0x186c2fd84eb0252 0x113418b8643133a 0xc5c32289290b76)) (q (w 0x11f455b40df8592 0x145416082c70b96 0x4ee04a806e8223 0x3843af86510f4a) (w 0x23ac09483ab00b2 0x44418b86430bf6 0x2e1a02cc53b09d6 0x1642d48ebb08fa))))) (q (q (q (q (w 0x4840ef8eb103ee 0x14542a58cd701da 0x4ea02cc7010072 0x1944449802901ba) (w 0x82c1ec895f0592 0x1e94741880f0c86 0xeac3af880d00d6 0x335c076853b09d6)) (q (w 0x24a4191411180b2 0xb844d4864507da 0x15bc1058daf098e 0x20fc3d5892b0592) (w 0x203209dc833107a 0x37c407414d8a6e 0x44429b875f090a 0x10bc66b80590276))) (q (q (w 0x300202cc0ed0072 0xa1c34c40df9d62 0x11141da855b02f2 0x9ea076c4eb089a) (w 0x16ec4b583ef038e 0xab41d280ed127e 0x344449899d1252 0x274464d86430c8a)) (q (w 0x3b6164820b09d6 0x446680850906c1 0x25425980810515 0x26a407080dd02a6) (w 0xf6446c895f0b46 0x308a06ec2c90ade 0x16425d40e180b2 0x21c5f180608277)))) (q (q (q (w 0x1a543138d3510e2 0xc6423e8d010c86 0x38a40348121068e 0xea401c848f0f66) (w 0x4ee07080590276 0xd6c23e8cc30221 0x5ec043871717c6 0x224c6448d35160a)) (q (w 0x184150820b0c4e 0xc1c3d28e8302ee 0x202440685310002 0x38402c80390276) (w 0x1ecc07688608223 0xe431f83a9108a 0x3b608880e100b2 0x227c322853d1c15))) (q (q (w 0xb24000830700d6 0x2024242880f0a62 0x38402c811101da 0x1e7a02cc059185e) (w 0xe42c1863f0122 0x2463e285d500b2 0x292c04b8c2b0179 0x38625680d10492)) (q (w 0x2e4076c4210e91 0x160c030863f0436 0x24402c80390202 0x86c0768b2c8173) (w 0x2e431f854700c2 0x2e602c84ad0072 0x4183855f0f55 0x20fc03082c90a6e))))))) (q (q (q (q (q (q (w 0x16401c81010b06 0x279405c883d0122 0x2e8c01d40918172 0x34043b0818d17b6) (w 0x223449f8717089a 0x23ac04384ad0c02 0xb24132827f0de2 0x2e6406880f0842)) (q (w 0xed41c085db169d 0x246c346835d172a 0x190c324856d0aee 0x108416488cb1212) (w 0x3b405c8e8281db 0x4042c1880f00c2 0x200c25680390d06 0x20044fb880d0f7e))) (q (q (w 0x389a02cc0590122 0x24601a836b0a2a 0x2abc64c8005009d 0xdac090897f01a2) (w 0xb245f98307006a 0x2e63e8809110ce 0x11340988439179d 0x4c410740ed841e)) (q (w 0x40c2268bde8223 0x3b43e981110e52 0x2fcc04880610842 0xdac5bd80350242) (w 0xb241f1871c8277 0x4ec41f81110f8a 0xdac05c8b7b0122 0x1f3205cc0590072)))) (q (q (q (w 0x31941f0413b8a62 0xc1c0008531006a 0x2e601c80590172 0x26411f81110e4d) (w 0x1edc5f9820b00c2 0xdac5bd80b90fa2 0x2dfa0a9c0590072 0x2640f285f50bfe)) (q (w 0x51c3cf8bf300c2 0x194107416786d6 0x9bc06886be830b 0x10e43dc83610416) (w 0x1b7c3dc41c78592 0x71e0e38421179e 0x71c0e9c44d041d 0x59c5f9818500c2))) (q (q (w 0xe41b58b7b0172 0x257a0a9c15300b2 0x1840b3c83f0132 0x1eac4958bf3030a) (w 0xdac5bd81530f8a 0x2e605c803900b2 0x7920a9c3b5099d 0xeb40ad41c78132)) (q (w 0x12b44a1856315ba 0x1641b580350172 0x145457640598072 0x1ae431782d88173) (w 0x13442ab808702f6 0x2e841a184a9082e 0x704389813109b6 0x82c05c87eb0ade))))) (q (q (q (q (w 0x2cea05cc7bb0f42 0x73c3ae41dd8a2a 0x1c4c0d28d011b7a 0x1fac2b781c11906) (w 0x2d6c22083c903ba 0x82c3f480390172 0x1e6205cc7bb0f42 0x108404c85f501a2)) (q (w 0x1e8408780b900c2 0x4844bc80010f0a 0x1f5c3ee87e90072 0xf5c3ae40b980b2) (w 0x29e72380a7082a 0x29c03084210471 0x25e43c287a1021e 0x48405c836506e2))) (q (q (w 0x1f5c3ee87e90072 0x38454a40a780b2 0xe9422e83990352 0x1e143d0863b172a) (w 0x1fac030842112f2 0xe405381010b06 0x1fa43dd87df0eb6 0x139c02c87d70fba)) (q (w 0x3b2053c0590fba 0x24403087eb0842 0x11c1b58bf316f6 0xe405387dd0fd2) (w 0x228c54a409180b2 0x108404c85f501a2 0x2443d08bf300c2 0xdac02c87dd0fd2)))) (q (q (q (w 0xe7a048c039014e 0x29c1b58091003a 0x107a00ec03900b2 0x11c4503850b12d6) (w 0x33b202cc44d0716 0x16424f4091860e 0xe418380010122 0xe2a02cc4bb003a)) (q (w 0x219a048c49f078e 0x11cc2388727098e 0x1ca406985bc814f 0x24a453b87d30f72) (w 0x11c421c83170c8a 0x37a05cc44d08e6 0x1c9a06fc781170e 0x23c4070c70311d2))) (q (q (w 0x29c06f8867043e 0x53404c820b0002 0x29e03087d10f6e 0x24405380b9093d) (w 0x29e02c8039003a 0x32b205cc0c51019 0x16f471740c5814e 0x11c400b843901a6)) (q (w 0x31424f803908e6 0x16405380b9003a 0x2aa42e680bc802f 0x2f6a053c4ad08da) (w 0x2e61c584db0ae6 0x292c1e78d4107e9 0x2e418640c5895a 0x2ba05cc4ad093e)))))) (q (q (q (q (q (w 0x48421c852f1972 0x1b9448d8cba815f 0x4130818b0c86 0x34047008ae50a5e) (w 0xed41ed80a7015e 0x31405c8c1b017a 0x12b42a380610436 0x48401c801700b2)) (q (w 0x55420640af803a 0x190c313891b1a9e 0x2bc3d28e8300d6 0x31460d80bd076a) (w 0x1642a380610436 0xe400e8017095a 0x1665bd838a802f 0xe400e8327002d))) (q (q (w 0x2872057c979002f 0x5c01c801d0122 0x237447887128123 0x127c24c842f08e6) (w 0x2643dd87a10416 0x1e143d0809100c2 0x1f5c00e8039015e 0x14dc3c24091802e)) (q (w 0x2872057c0170fae 0x1f5c04880af0172 0x5c0908039003a 0x5e01c801d064e) (w 0x202c187401d820e 0x48403080918f26 0x276c1378e34815f 0x19421c87931332)))) (q (q (q (w 0x12ac59e80af1742 0x7401c844d002e 0x1f12057c017128e 0x399205cc7d1172a) (w 0x37e25584db11ca 0x37c03080911679 0x5c25581211742 0xe40578131128e)) (q (w 0x72c1ba4091802e 0x2be2558ba1138e 0x4840308421061d 0x2bc06e89da81bf) (w 0x1e4c105826f01be 0x266418a8b3d020e 0x24400b8039128e 0x76c21382bc8123))) (q (q (w 0x5c5ea40af874a 0x2c40ac40918122 0x2c655a803518ba 0x168206ece9710b1) (w 0x18142b6869d126a 0x37e16082c50b92 0xf9401d828f173d 0x10bc39080cb01e2)) (q (w 0x3c1f181078b66 0xe0406f8035156a 0x1a443668b95089a 0x37e4e384ab0842) (w 0x311c390847d0085 0x192c18b82c1058e 0x2ad400789c701be 0x292021c0350956))))) (q (q (q (q (w 0x108436685a1050e 0xb242b78bcf0552 0x4342804310b6 0x108413e8279060e) (w 0x10e25580b100c2 0x2e541c085f7020d 0x216c4e3887b0d22 0x2dcc1838685001e)) (q (w 0xb5455a80350086 0x12ac05880610842 0x3a5c420404381ba 0x10c74b876e814b) (w 0xc1c4c74043814a 0x10e1278043014b 0x8f44ef895f10cd 0xf5c5bb80870142))) (q (q (w 0x317462a815907e6 0x2863db80351742 0xec14784db03d5 0x37e0788d8307a2) (w 0x271c06f8add0d51 0x1eda083c0350956 0x43e43382c919ee 0x26411f8727020e)) (q (w 0x1a1410580a100c2 0x12ac3e888590f6e 0xe400b80910086 0x169416089fe8143) (w 0x1a2c3668afd0172 0x1840e3887b0c8e 0x1f4a05cc14707ce 0x1e7c3fe80b90f1e)))) (q (q (q (w 0x5c0488043028e 0x1d5205cc0a10072 0xb1c38780df15ba 0x41e4e380350956) (w 0x1d5406f83e30e1d 0x41c56e826f006a 0x2e413787b10d0a 0x12ac04880a10086)) (q (w 0x53601c89c7002e 0x20dc3d880990105 0x19742a98b4e82ab 0xe04065820d160a) (w 0x224c48d868d172a 0x242432186490ae2 0x10bc3d681070626 0x18421085b3072a))) (q (q (w 0xf9c0308e6f07ce 0x190c502803c8197 0x189c23e80df1b06 0x367c438871d01a2) (w 0x4843d5820b1cce 0x32c342403d87ce 0x271c0a68155007a 0x10c05c83e700c2)) (q (w 0x12ac04880a10072 0x108408f403d802e 0x184495826f0f72 0xe402180b907ce) (w 0xf400b80910142 0x2dcc73787b88197 0x59c3d541078842 0x18401e80cb020e)))))))) (q (q (q (q (q (q (q (w 0x10c05080b907ce 0xf601c80170122 0x28642c852d10bd 0x55429680670d29) (w 0x18456e80a104de 0x41445386c91312 0x5c2558043007a 0xf601c8091006a)) (q (w 0x10e3f185350f09 0x2e541678d870539 0x17ec31b86871406 0x34c7338a790bfa) (w 0x271c06f40b98132 0x361c14588f28197 0x1d6c3ef842105a2 0x20842fe8bdc81bf))) (q (q (w 0x1fa2083c56f0416 0x41c1a987a101be 0x1c4c06587eb0ade 0xf9c03084210172) (w 0x82c3428add0eba 0xd425580430f42 0x1f7c3ad80390122 0x5c3f187e90f76)) (q (w 0xf4660803d0fba 0x2c46e98a7c807b 0x372048c03507aa 0x5c4cc40b1802e) (w 0xc344b2810a8173 0x30dc53c40dd88fa 0xd344b240df8132 0x2bbc60086a9020f)))) (q (q (q (w 0x1e0423e8b5d061a 0x37c393810f006a 0x1f4409083e700c2 0x2e405080390f6e) (w 0x2c601e80170162 0xd9c0ae815f1095 0x2e61ea847d15de 0x14cc137843f0e41)) (q (w 0x2e41a780dc8217 0x124c37840b98a8e 0x48465b8ead10da 0x8c09080b90216) (w 0x4a46d4827681bb 0x14cc420876f015e 0x192434686430bf6 0x13c44ec40af9b5e))) (q (q (w 0x1c5c65b8dc112c6 0x17c41be410b8242 0x330c58c8310821f 0x201c085810f01a2) (w 0x36bc3228929015e 0x9bc06e89db0592 0x732057c02307aa 0x16243a4871708fa)) (q (w 0x1e4c13780990f02 0x331c05780610842 0xe400b803d003a 0x17cc4ed40dd8162) (w 0x331c057806101ba 0xf400b80390242 0x484186801d0162 0x251c00b8315003a))))) (q (q (q (q (w 0x11f41bd401d802e 0x136c583800e815f 0x241c22281fd07b6 0xd0408d40dd806a) (w 0x161c2c2803b1086 0x172c2e485210a46 0x42c160897e8217 0x1a1405780dd01a2)) (q (w 0xb246b040af860e 0xfc12482d681bb 0x1c84577800f0022 0xb2406e844d08ca) (w 0x1a14420876f10b6 0x108416a80af060e 0x2440308035002e 0x5c05280390242))) (q (q (w 0x4600e80b1007a 0x460088017049d 0x172429185871a75 0xf0c2b4403f8b96) (w 0xed4226856d12ca 0x102424e85a50676 0x19d434886cd0816 0x1ff43c0809910f6)) (q (w 0x48401c830d0f3e 0x161424540918842 0xb0416385c90e1e 0x161c5e9803a814b) (w 0x35bc1e18d3b1826 0xfe0328b81007e 0x224c01d83cf1761 0x2cd4321856d0a42)))) (q (q (q (w 0x29401f83131212 0x42201fcaff00ca 0x1b3465a849d0c1a 0x162443d86750d22) (w 0x1084048803f04de 0x16cc18683e700c2 0xfe01c8121085e 0x1c3c57781ed0ea9)) (q (w 0x1a1458e844d08ca 0x1e7c3d889250f72 0x182011c0350046 0x8c13783e71d12) (w 0x4400e8017007e 0x8e01c803d0162 0x26ec38e80871bfd 0x4841ea80b914fa))) (q (q (w 0x7401e80170072 0xfe01187c50022 0x2d743b581070b51 0x162438e847d15de) (w 0x1e04186803f00c2 0x7401a803d0242 0x24ac3d587c50072 0x20fa01fc0110046)) (q (w 0x1f143d5803f026a 0x2c4008801d0046 0x4600887910047 0x19c34a81b7132d) (w 0x184008898902ee 0x7401a801707ce 0x17bc01180390162 0x10a008c0170046)))))) (q (q (q (q (q (w 0x333200ec011002e 0xfe1f380238022 0x15a2021caff00c9 0x25941e187e10b0e) (w 0x11140688a950676 0x10e3d080430f02 0x24622688571729 0x12743ae8aef1c2d)) (q (w 0x17ec3da86870096 0x24422280d11536 0x108404c8c2b0086 0x14b43f2803f00c2) (w 0x1f8c3f4803d0d0a 0x743d087dd002e 0xe401180350022 0x4460d80388023))) (q (q (w 0x8e57182a6803b 0x4401c801d002e 0xfe00b824f007b 0x1f8c021c52d0fc9) (w 0x5c01e89468097 0x29660d80228123 0xf401f80170209 0xfa4164855e807b)) (q (w 0xf9c03086c90142 0xe400e8023007a 0x760488011002e 0x1f8c60d80230085) (w 0x4400b8039003a 0x35467484368023 0x20942eb401d8f86 0x1e201cc0e50492)))) (q (q (q (w 0x142c4d3403d88e6 0x10e0e98b94807f 0xdac28a8e150309 0x49c06885f48123) (w 0x2be50480008143 0x1412058c4d912b9 0x162c01d40b9983a 0x41e13b81da81bb)) (q (w 0x42606185990889 0x424661818d1a39 0x2aa4223410b89b2 0x46e62186c6821f) (w 0xa4c6828523151d 0x309c6ae81710b5a 0xfc682412789b2 0x5c416482650ada))) (q (q (w 0xfe3dc8d5d154e 0x21c0bd83b5135d 0xd0c5f484d10822 0x44c17b413589be) (w 0xf24200851d0b5e 0x33c2c58269066e 0x2e9c089c0650076 0x25b40af414d9512)) (q (w 0x105432683fd063e 0xea0aac3c90a1e 0x55451e816789be 0x5c66aa84a482ab) (w 0x3361ea8ab90199 0x17aa01cc2d10071 0x5de20a84170792 0x2820c2c1870869))))) (q (q (q (q (w 0xed45a74187911e 0xbf40ea418b8cbe 0xbec38587b0831b 0x9dc0c58a128353) (w 0x4ac094809701a2 0x1a4434386031236 0x1841ca81a90086 0xbec49287b70ea6)) (q (w 0x58c5ec40978932 0x12741dc80190702 0x62e549860d0816 0x12720d4c70b0025) (w 0x156a0e3ca931bee 0x78425482b3128a 0xa7a0e5c0010ac6 0x72c0ef83b30a72))) (q (q (w 0x10c42681c70836 0x1a1c1db81a909d6 0x17ec31b86b30bc2 0xe545ee85fd0bfe) (w 0x25c10580610132 0x2960528104812f 0x2941b580591141 0x17fc48a8409076a)) (q (w 0x369c10b870f14f2 0xbec3d58ab1027e 0xbf44c740a58242 0x6a67248858827f) (w 0x5ec19284ab09a5 0x2f742ff85e1076e 0x25c09f8061014a 0x1c741678604827f)))) (q (q (q (w 0x34407886131406 0xed400c844b0302 0x18dc04c8a930816 0x64c0a889150bfa) (w 0x2f742ff85e1076e 0x66419820b161e 0xed4254811d0895 0x4761b585590aae)) (q (w 0x20f43b5859f0031 0x82c587822f006a 0x2c8401b811d00b2 0x17841db81cb03be) (w 0x17f42ff86370d66 0x4fc1b5820b17ba 0x660308097014a 0x2ac426881a9194d))) (q (q (w 0x102c19d83a118c6 0x7fc42c82fb0f62 0x21fc00988371312 0x2ac46f54097922a) (w 0xdb2052c013106e 0x26417e80a5012e 0x1c2c17d87b110b2 0x660308019031a)) (q (w 0x61a04bc70b0f95 0x2961b580430842 0x1f1402c8beb0205 0x48404b836b014a) (w 0xbec3cf8099006a 0xf9c00c87d100c2 0xe0408382b28033 0xedc5ca81e102fe))))))) (q (q (q (q (q (q (w 0xee431b85e10d0e 0x2a4c2fe85ff0bf6 0x1084105809917ba 0x1d7c3d2880d020f) (w 0x4fe17d85371006 0x1a1c1db81930315 0x17ec43f85e1122a 0x2645ee8a690bfe)) (q (w 0x4fc48641818416 0x8e209fc0610032 0x4fc3df879f1bf6 0x18400c82fb0932) (w 0x34c1cc8124827f 0x1c3c5588225042e 0xbec3d287ab0902 0x32da069c0610242))) (q (q (w 0x2ac437885791b56 0x48429b880d1002 0x28e2069c0d3121a 0x29a42ff855310fe) (w 0x9d404c8bdd1526 0x1f1455881b90dd6 0x4fc06987d10f3e 0x34e030801905f6)) (q (w 0x1792092cae51219 0xec09fc4db098a 0x358c25680c50d06 0xbec09282fd0002) (w 0x62e00c8124830f 0x24a41688ddf0b71 0x29a42fe8d870c6e 0x694641418d8256)))) (q (q (q (w 0x11ec6a18dbd06ca 0x121440783450e2e 0x20340438177138e 0x64e17d87a50416) (w 0x17f434d86b31749 0x636105812b031a 0x1d7c4018485101e 0x6a617d87a5101a)) (q (w 0x61c069818b0326 0x33420c9c0190d0a 0x36dc40282ef140e 0x6e602d851519ba) (w 0x61c0008d630326 0x6417d87a50316 0x9c040419385fa 0xde41eb81db0ec2))) (q (q (w 0x2540bb8be3082a 0x1d7c4018087011e 0x358c0dc81a8804f 0x9c0c580010d0a) (w 0x1e940c9880d084e 0x640c380d305f6 0x641d187bf05fa 0x20625f8bea804f)) (q (w 0x2ac419f8579196e 0xbec3d2880d1002 0x4840c380d3004e 0x1efa013c3a30032) (w 0x64013808f8746 0x14c43a18dcc8033 0xbec49287b30f52 0x146442f40278932))))) (q (q (q (q (w 0x108409640d39056 0x14b429881811aa6 0xbec030802701a6 0x20ba013c3950932) (w 0x34e2ab88310ade 0x22f400c83e7004d 0x1ecc298890c804f 0x279c5a4412d85f6)) (q (w 0x207c6fc8a9b0f6a 0x44c48c790a62 0x18404c84990242 0x6c607856a8303) (w 0x37644c88a56830f 0xcec731418b8932 0x35a407286f516be 0xbf40c041938132))) (q (q (w 0xf9c0138019025a 0x24941df87a8804f 0x18424c82fb0f3e 0x2094083882e825b) (w 0x33f2083c4890ece 0x16c66e8db70e3e 0x10841de84511cb2 0x1a1400981071aa6)) (q (w 0x48417d82fd0002 0x9c09680990932 0x126a083c0610032 0x26408387c3028e) (w 0x126400c8061025a 0x8243dc410787ce 0x1a1400984ad0c22 0x12644928107004e)))) (q (q (q (w 0xbf417d80190f52 0x23446a08118825b 0xfd20c0c2fb0636 0x322036c01b00da) (w 0x2c340a280850302 0x30f2042c4ad1492 0x2a543da833b192e 0x62c04281931536)) (q (w 0x1b430880990032 0x2bfc5f2803b161a 0x1a1400984ad004e 0x3752064c2fb020e) (w 0x3242108243010a 0xec586820300da 0x12b43088be515fe 0x48417d86850026))) (q (q (w 0xbf408380270932 0x2c32064c061025a 0x1bac01d808500da 0x12b402b8be515fe) (w 0x165c0a387c30fa2 0x26404b82fb0932 0xbec03080c90f3e 0x41c01380190242)) (q (w 0x1a140f38012804f 0x9c17e805785f6 0x36d40954027820e 0x48429b8e090f7e) (w 0xc4063803a80db 0x1b72018c415028a 0xed4018871708aa 0x1b4043866d082a)))))) (q (q (q (q (q (w 0x14642bc80610de2 0x20343ff8e090416 0x2b946b187bf0f4a 0x48417d80010a6e) (w 0xc617e80270032 0x392c101860b0cf5 0x12b4176819500da 0x358c3d287ff1c12)) (q (w 0x2434090853715ca 0x6417d80270062 0x18405688e0804f 0x217c2bc8a170dfe) (w 0x1ecc40f882b0f9a 0x6417d88391312 0xc60008531004e 0x11340a58b530dd1))) (q (q (w 0xf9c24f84a500c2 0x1edc3d587a9192a 0x2ac415f408585f6 0x20a410580e513fa) (w 0x44c787cb10b2 0x15bc0c640978d0a 0x1d9c412882f1062 0x32142da883e815b)) (q (w 0x18dc359849f1406 0x22d472c85fd089a 0x26405680e5077a 0x171c2b68ab2815b) (w 0x36dc66e84a905de 0x1a1404c80ad0a2a 0xc4042820b012e 0x2b60288019004e)))) (q (q (q (w 0x112437588e90929 0x31e3e183bd0fa6 0x1d645038041170d 0x184063805b0a2a) (w 0x1f443e28a1703fe 0xc40428097015a 0xc601380190242 0x429881ab1071)) (q (w 0x1eac00187b0810b 0xdfc13984b4812f 0x29d40e482051ab6 0x1e2c47882d312c6) (w 0x18dc072876f10b6 0x2b639085fd1252 0x31e0ff85250825 0xadc04c80ad1169))) (q (q (w 0x20a442c87cb00c2 0x1e2c6aa8dce815b 0x2b415b84a5114a 0x263c3e58829018e) (w 0x25c04280010a62 0x6401386850062 0x80c5dd40ad85f6 0x17fc58686370bc2)) (q (w 0x21dc57f803b0bfa 0x208c17487c517ca 0x2b4256800305da 0x1a140188085012e) (w 0x9c00c82fb0002 0xe8c400403185fa 0x31e0188027015b 0xc417d83a30f49))))) (q (q (q (q (w 0x24340b8806c8193 0x6406380c90416 0x23e018808f0062 0x350a04ec09d185d) (w 0xc404780ad0006 0x57a00cc019004e 0x14c42b1806718ca 0x9e01a80011312)) (q (w 0x2182018c12505fa 0x8b42fe8e5914ce 0x14404c88b5077a 0x1ecc40f882b0f9a) (w 0xbf400085311072 0x5e2028c2fb0062 0x30a472c406781ee 0x285c0308099077a))) (q (q (w 0x14c43d9882b0f9a 0xc417d80011312 0xc609282fd00a2 0x14606185991141) (w 0x23e17d84ab1acd 0x1eac3d4822d0f71 0xacc01c82ac815b 0x5fc0be88310aea)) (q (w 0x35ac2ab815103c2 0x1784056820b076e 0x17f42ff86370d66 0x18460582250256) (w 0xe6144812105f6 0x1f146f18225040d 0xf9c03080391816 0x1440008bb90952)))) (q (q (q (w 0xbec04789a304be 0x1b3c26c82890242 0x1b1a01cc0190062 0x16d424e40ad89f2) (w 0x1acc3438a030aae 0x3442fe85fb0c6e 0x152405685f50142 0xa2440784a91002)) (q (w 0xbec3d280990416 0x23c438b8c0b056e 0x13645dc80610132 0xa244078d630d9e) (w 0x1e9410580190062 0x429b87bf05f6 0x1ab46de40a18072 0xf24680803b14e6))) (q (q (w 0x2b40e084410e2e 0x1e94105880f1002 0x233406187bf05f6 0x20447c40ad8512) (w 0x358c05080ad1562 0xbec0008bb90a6e 0x1b3c26c82890242 0x268c01c80190062)) (q (w 0x1bc2040c0190062 0x82c03680891816 0xbec29b87bf0f4a 0x136401c80810532) (w 0x2622018c0190062 0xe617e8c790ac6 0x1ecc036c81f013d 0x6ac042853100ae))))))))) (q (q (q (q (q (q (q (q (w 0xc401c82fb0002 0xe609282fd0032 0x12bc0ff81d71085 0x136414882fb0d0a) (w 0x6401c80311346 0x45d48d628033 0xe622d86e68063 0x20ac3918861077a)) (q (w 0x206256813e80af 0x12b406286830075 0x4e0098836810b 0x54c509409f8e16) (w 0x9d425c87248143 0x1843e886eb1bca 0x26c5948d6a815b 0x1f0c10a87d2818f))) (q (q (w 0x3de00c8bc68193 0x643a3853111d9 0xbfc04f8091020f 0x179c4ce811c8243) (w 0x271402186910d0e 0x2fcc02880610e96 0x6408387330416 0x1cfc04f80190bd2)) (q (w 0x47617f81210032 0xca2090c5150665 0xf9c17780610946 0x1cac1ca81211b6e) (w 0x1d2c28a873d0e7e 0x16c2f480190512 0x18207bc01901ee 0x1cac1ca83e70a52)))) (q (q (q (w 0x370a090c0190e7a 0x136403082631816 0xe54090874b07ce 0x225c3a6873d0e56) (w 0x3dc4ea85e90032 0x27c00c873f023a 0x6417d894105fe 0x3de17f8c8c813f)) (q (w 0x2407e83711931 0x82c6b580d281fb 0x4761eb823281a7 0x111c1da8b9913c1) (w 0x47432083710882 0xf5c18f84148243 0x27c00c80f6824b 0x3de5158000813f))) (q (q (w 0x1ce2090cbc10241 0x28a4418412d8746 0x6474c413f8e0a 0xa440eb82b4828b) (w 0x1bf2047c08f09b2 0x40a0a5c8590e4a 0x1d120a9c36b006a 0x54a0a2c019028a)) (q (w 0x20a9c36b00b2 0x77c02741718366 0x5f60ef81be809f 0xc320c0c1df0401) (w 0x7bc000418b83be 0x64e0f88000831b 0x20d4c1f30001 0x77c4c4404d809a))))) (q (q (q (q (w 0x6ce4c180008357 0x2d2a0dcc1df1349 0x77c5d441bf83be 0x7260ef8be6838f) (w 0x2fe20e5c1df1771 0x77c60841cd83be 0x74e0ef8c3c839f 0x18c20eecae90001)) (q (w 0x332c00041e383be 0x7b60ef856283d7 0x20f7c1df0c21 0x77c61a41f1959a) (w 0x7de694800083e7 0x20fecc550001 0x2884000420199c2 0x8265b58000840b))) (q (q (w 0x1c02106c1df1af5 0x77c055421583be 0x85e0ef89128157 0x210dc47f0001) (w 0x77c329422395ba 0x79e0ef81e6845f 0xa02119c4190001 0x6ec000423983be)) (q (w 0x8ee0ef85e48377 0x211ec1df1419 0x77c31142439d62 0x7560ef81d48493) (w 0x2018c1df0061 0x2e0400041b7836e 0x9e0ef8026849f 0x20212cc1df0b29)))) (q (q (q (w 0x2c84000408183be 0x49e093800083bf 0x3212000c03f0001 0x3742d7403f938a) (w 0x35ac256426989be 0xf9c08642738952 0xc9c04f42758846 0x9e65a0843084ef)) (q (w 0x41a047c1ff011d 0x3134687410785fe 0x16c6db8cc905d6 0x7fe083809f0032) (w 0x4b213ec4a5013d 0x1c1c74d873d04ee 0x7fc3a6827d0292 0x643a58733013e))) (q (q (w 0xbfc00c81450d62 0x30c7208738825b 0xa6412f85370062 0x41c096808f0512) (w 0x644a0809f0032 0x1a34021401985f6 0x27e0748164811f 0x1d3416489d51351)) (q (w 0x41e00c8cc081d3 0x2642096c049155d 0x1cb436f8649011e 0x23e137872912e6) (w 0x190c1f8891b00b9 0x9bc57e86df1212 0x51600c818a80bb 0x52625b84b10aad)))))) (q (q (q (q (q (w 0xda0b2cabb0e69 0x7fe1b58c651552 0x9de29886c11055 0x3aa13ec439062d) (w 0x9fe4ba86ff04da 0xa0654d80d10141 0x27ea143c0e31cb5 0x224c6ef428984da)) (q (w 0x8b43ed427b84f6 0x2404552422d8fba 0x264116428b916a 0x23414a428f8e6a) (w 0x91c08686eb1bc6 0x23458442918f8a 0x4fc382867504da 0xa562118670827f))) (q (q (w 0x1cd43ed80991b15 0xa761608d0e8533 0xa7e136808d12bd 0xa86189890b10e1) (w 0x23c2151cabb0e65 0x23a437042a78132 0x1cfc210846a8553 0x5c0868abb0e96)) (q (w 0x27dc1f38019048e 0x6400b89328557 0xf2158cabb142e 0x341a01ec36b03be) (w 0x121c4748e0f044a 0x36ba159c74b021a 0xacc3a6803f133e 0x43401e873d077a)))) (q (q (q (w 0x1c1a01ec74b048e 0xf40a98dfd0c42 0x27cc39987351266 0xaac00c80170e96) (w 0xda01ec2470562 0x2aec01e403f80b2 0xaae4878d26807b 0x432074c9c501d1)) (q (w 0x1d3428a83e712ee 0x1d2c4f9823716e6 0x5c39a8733048e 0xbcc66442b18032) (w 0xace02d8243035e 0x10744ce844d0241 0xb245b986431352 0x1d344e280e91b5e))) (q (q (w 0x91c3a589f30566 0x3a639f820b0e6a 0x2dcc3a6851512ed 0x36f40e841218842) (w 0xab40bd81a506b6 0x37f431388931192 0x1c42de8643010e 0x3a438382c70e5a)) (q (w 0x1d2c4f98121021a 0x1cfc1058735048e 0x121c121839081d3 0xe1413d412180b6) (w 0x269c4d4864307da 0x27146d782c916e6 0x14ec27581210e9a 0x355a090c20b0e96))))) (q (q (q (q (w 0x185430b82e502c2 0x224c464801500de 0x190c06c80d70c4e 0xb1c39680710b7a) (w 0x1d2c27581210e0e 0x1cd4074820b0e56 0x91c3a589f30e66 0x2aec01e8019002e)) (q (w 0xf62028b72802b 0x234155406f9b5e 0x237206bc1ad1062 0x1f842128b870056) (w 0x16cc12386ed1c3a 0x4ec00a40e980b6 0xe840228ad88243 0x2f0c0398ae50692))) (q (q (w 0x542988019002e 0x34b40bd8a14808b 0x21fc464840704e6 0x191c313891b133a) (w 0x82c1de83190c86 0x4b4572416184de 0x58441580fd0d2a 0x20e4022810d1bf2)) (q (w 0x2f0c123853100e6 0x48400c8017002a 0x14c442f4045820e 0x11600a8045035b) (w 0x540e8c5310fc9 0x285c57242438032 0x1c455e885c84f7 0x9bc1238a310e46)))) (q (q (q (w 0xf413042ab8a62 0x9ec08682ab10c2 0x2f0c123826f0a62 0x82c00c8017002a) (w 0x6b412180450242 0xdac64c403d802a 0x9c45c387e0808b 0x1f6c131844d00b6)) (q (w 0x8dc00c875b0122 0xdac077851e8243 0xd143ed8713035b 0x43409087eb0856) (w 0x14dc4bc823707ce 0xf400a82470fba 0x5c39a87e90f76 0x277c07441218032))) (q (q (w 0x1fa41238abd04e2 0x3a740fa40e98932 0x15bc19387db1386 0x285c08680e90fd6) (w 0x1cd4105812112f2 0x5c12387bb0fd2 0x3a601e80150032 0x1f0a090c6430491)) (q (w 0x7bc1f3809106b2 0x1f0a0fac7bf0032 0xf342268453041e 0x51c0fa87d30ade) (w 0x1f443fe87c50f7e 0xa7415641478032 0x23242ab81e10ada 0x190c3138893133a))))))) (q (q (q (q (q (q (w 0x9220fac20b13d2 0x20bc6b586b90c96 0x20341f38091021a 0x3a40f784a903ea) (w 0x5401e8537028e 0x1ce2107c2470032 0x6400b873f0562 0xab40f088c88487)) (q (w 0x190c16486271126 0x91c00c806b101e 0x6b4418406b8a6e 0x20fc0ba808f02c2) (w 0x4340378247021a 0x91c137806b07ce 0x5429b82430416 0x14dc1f3880c80df))) (q (q (w 0x5860778360811f 0x36f412a84ed02f9 0x2534526860f0982 0x2dec0b0812d006e) (w 0x10bc01a836b03da 0x224c01480c682c3 0x367432180930d72 0xb2410588cb12be)) (q (w 0x177c288896a8127 0x31e34c869b02c6 0x31c0bc852701a5 0x106c049826b04ce) (w 0x584417861d04c6 0x2034433808f021a 0x1bc3bc884d107a 0x91c0a3820f0486)))) (q (q (q (w 0x14dc074803d09d6 0x2af4375406f802a 0xef410a87d30892 0x285c193810d0f86) (w 0x5c12387330f7e 0x1bc00a85370032 0x12a40fa408f807a 0x379c2de40c783de)) (q (w 0x9bc00c80d70872 0x15bc164866a81a7 0x285c193810d01a6 0x23c10580c700d6) (w 0xf400a824704de 0x382035c06f01d2 0x219c1de829f0072 0xc9c10a810d105e))) (q (q (w 0x1f44406820b142e 0x3a429b806f00d6 0xf400a8019048e 0x26c0bf8252802b) (w 0x5c55d86b0807b 0x2aa035c0150032 0x12b4010818f00ee 0x102c19d81d280df)) (q (w 0x8ea03bc0870146 0x874198816f09d2 0x7b41fa8ca907ba 0x12b42988ae500e6) (w 0x6400b86b100de 0x1ac25681ef011f 0xa035c247002a 0x23c55d40a39836))))) (q (q (q (q (w 0x5c00a86b1048e 0x87412b408f8032 0x136c1ed81cb02de 0x12b40628085017a) (w 0x6400b86b11576 0x72c03a8d88810b 0x15b426a835d0ace 0x10842568d230b4e)) (q (w 0x1c4c09e8a9080eb 0x2ae58682030dae 0xec628834103a5 0x277c03b80ab018f) (w 0x246c43f807504ca 0x1a44343868b0bce 0x10845f284530c32 0x1f744bc87eb0fb6))) (q (q (w 0x1bc08684ad0f76 0x6400b86b11576 0x21fc03a4077810a 0x1f0c06484530d16) (w 0x1bc08687c50fa6 0x6400b86b11576 0xf4c10e4075810a 0x15b40e5835d02de)) (q (w 0x9bc69685a509aa 0x1ac4037810d0842 0x2c341238019002e 0x2aec44d8015095a) (w 0x6400a80170d62 0x2f9406340ab84de 0x15b46918e4b018f 0x43425680ab0ee2)))) (q (q (q (w 0x2aec29b808500de 0x5c358824700d6 0x2ae1378019002a 0x224c15681e10499) (w 0x2c3432182030c4e 0x20fc06382c91b5e 0x9bc03a80ab1002 0x2aec256853700ee)) (q (w 0x23c00c80170d62 0x1d60358247002a 0x31b41ae83d302d5 0xb244d4856d18a2) (w 0xabc0d3809e80ef 0x189c449803d055a 0x27e13582671392 0x31c586820300ee))) (q (q (w 0x219c1648537101a 0x1f443f48779109a 0x21403a882f0c3a 0x1bc08684ad011e) (w 0x5c358806b1576 0x1d612380150032 0x2f41ed80a7093d 0x1d400180c5010a)) (q (w 0x1ac40358abb00de 0x541238019002e 0x5ec26a8cd2802b 0xfd44688c4e802f) (w 0x2cfa035c4ad161a 0x16bc2d8858b0982 0xa5c1b5846880eb 0x39ac06085ac80ef)))))) (q (q (q (q (q (w 0x7dc03b8a43010b 0x6400a818b0402 0xa2467a408f848e 0x32b452180e50416) (w 0x541f3829719f2 0x1d647398768814f 0x2f652180148157 0x646f182850dd5)) (q (w 0x1a9c18e40c1821a 0x190c4128767018f 0x189c16280e50d66 0x34d415086bf0c52) (w 0x89c05e80c10416 0x29c08680990156 0x16cc2ce84eb048e 0x2ae100801503ee))) (q (q (w 0x1b8411284230055 0x24cc1f38a43021a 0x2ac3998cc90e7a 0x8040fb8107011e) (w 0x91c00c80150316 0x5403e80768057 0x332452186e0811f 0x8040fb808e8157)) (q (w 0x91c00c80150316 0x11a41de80328193 0x26403e87590ed2 0x7dc12380a7021a) (w 0x2ac1328201002a 0xac132826d0192 0x540c581f70402 0xae08382470032)))) (q (q (q (w 0x5400c81350225 0x33f41a780f28067 0x40c2218c0702be 0x11e41b281bb1402) (w 0x540c580330a36 0x29e25482470032 0x1ae42d5864f1959 0x141c43d84df06d6)) (q (w 0x1dc28e8171019e 0x33a055c0151486 0x16b403b84df0a3a 0x35d425480ab010a) (w 0x62c083802b014e 0x1de1238019002a 0x32b40ec84751241 0x294c2c5803b0682))) (q (q (w 0x3cc19d85b10536 0x2646ba807709c2 0x62c01580a7021a 0x1de1238019002a) (w 0x147406784df0b61 0x23c27085b0810b 0x5403b8265010a 0x225c01580a71aea)) (q (w 0x39ac2f6850e80ef 0x33c2042c58d0cda 0x354452843b10da 0x171c0f483870582) (w 0x214197851b1402 0x23e00a858d1486 0x162c61d83f70a1d 0x2682053c66d0076))))) (q (q (q (q (w 0x30ec18c820b0ada 0x29c52c8387195a 0x5428e81710a0e 0x162c52940ab8952) (w 0x2fd467a40c98076 0x32b4072820b0512 0x54079834919f2 0x2ac1328074819f)) (q (w 0x5404780cf19fa 0x23e52180c080eb 0x82c587826500f9 0x1dc03a810d011e) (w 0x540c581070056 0x308203ec2470032 0x1f0c00e83bd1cea 0x21ec3408e6f003b))) (q (q (w 0x14742838357021a 0x1dc015807502e2 0x91c00c818b020e 0x4dc1f78554811f) (w 0x1aec48a86b518d2 0x7430483bd0cfa 0x16cc3ab87c70f86 0x9a42d8401d8386)) (q (w 0xe1c61087168157 0x82c11f80ab14b2 0x99c233852f003a 0xd5c047826504d6) (w 0x167428e81710a0e 0x1d408680990952 0x62c083802b00ee 0x761238019002a)))) (q (q (q (w 0x1f0c047c3bd09fd 0x117a060c247021a 0x20943b382c50586 0x34d411582a10c52) (w 0x167427580c10416 0x1d408680990b66 0x3cc19d8191048e 0x33f427082a5002a)) (q (w 0x540c5807d003a 0xac08382470032 0x2294499401d80ee 0x21428d8a01070e) (w 0x3cc1a4893280eb 0x29c52c893280fb 0x1d403e8cfd02e2 0x1f65cd850680eb))) (q (q (w 0x14740b882f50946 0x1b845218bf519fa 0x19cc578848d0cca 0xef435c86b70bce) (w 0x82c03a810d04e6 0x1dc00e87330e7a 0x540c581070056 0x134200ec2470032)) (q (w 0x137c1a08aaf0352 0xdac0ef803700ca 0x540c5852f1002 0x7441c8019048e) (w 0x80405e85a88057 0xa2437b801503ee 0x82c00c87dd05d2 0xf9c61740658f8a)))))))) (q (q (q (q (q (w 0xef4297802c80eb 0x1942548075021a 0x20e4105802b1046 0x13ac00e87c50e7e) (w 0x2d5412380190316 0x640e8401d802a 0x172c5eb823c8057 0x19628d847906ca)) (q (w 0x640a684a90065 0x4b434a4033802a 0x3f42988ae500e6 0x7455d80650066) (w 0x2aec1f38ae48067 0x378442e80b280cb 0x211c4158a430dfe 0x5456785310f9a))) (q (q (w 0x1d6123810d0056 0xe1c26f80dd11a5 0x21bc50d81cb0a06 0x1d40b9816d0a3a) (w 0x7455d824700ca 0x32203ac033002a 0x2fd467e40778cda 0x19cc33286ff1486)) (q (w 0x20ac1de8d6b0d6e 0x43425485310f9a 0x1d400a8abb00ca 0x216123801d0066) (w 0x1db421980e71421 0x9143918c21089a 0x1adc3178af1007a 0x20ac1de8d6b0d72)))) (q (q (q (w 0x14dc3b987cd091e 0x19408680850a62 0x91c01980750952 0x28fc00e8abb09d6) (w 0x545aa801d1576 0x10d45ed8460803b 0x16344138e6a8067 0x72a019cacf0066)) (q (w 0x5b4100886f0afa 0x306c00e40338066 0x1045218138807b 0x8aa032ccfd1cd6) (w 0x33e46568cf5011a 0x66c1aa84d10676 0x309c5fa810d0082 0xcc03b849f0b62))) (q (q (w 0x138401e8247003a 0x19400e877b002a 0x6412380150066 0x127c00e4065803a) (w 0xef42e08af680eb 0x33e465686b71576 0x16ac2b682cd15ca 0x121c020835509be)) (q (w 0x29c0868075089a 0x5400e80330952 0x19402d803d048e 0x120c5808c068067) (w 0x7600e80650066 0x23c409888d90e25 0x21c0318a6d04ca 0x7f40bb85af1c02))))) (q (q (q (w 0x33d2019c03b03e2 0x99414989210846 0xcc08680990b5e 0x36cc65689330416) (w 0xcec01d858f185e 0x6341a584d317b6 0x6940f18abb03ee 0x640ff8b250a56)) (q (w 0xce00e8015048e 0x42409289e102b1 0x132456d80250186 0xcc26c8ca100a2) (w 0x56a012c01d002a 0x2d6c4f081cd03fa 0x32ac303810f1552 0x74012868306ca))) (w 0x4b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,623997044324253003613557145646),(1,129207717544050),(3,98967590600839),(5,98967590600843),(6,139104932995150),(7,1053922586415644778),(8,136352328269855),(9,128657894416490),(10,136355213951031),(11,129200267534375),(12,1581242),(13,14161666199),(14,1139539910824190007),(15,139104932814962),(16,129207045775474),(17,1135039612953829595),(18,581900131038064691357357596727),(19,1080984320985219119),(20,1414163272303001611),(21,131953878106159),(22,19109802617489906538005272892369387551),(23,1080944732324888602),(24,1121528812191760431),(26,14698537099),(27,8670960626971927199878),(28,4612095891077415190557),(29,14228750536),(31,8670983144970064052358),(32,139103322218696),(33,106394143082204136831983703),(34,71032472540147878844317811),(35,131954281734208),(37,131957100380224),(38,113810124955694),(39,711647365468045359),(40,76171514199767062874284147),(42,1080982120619196528),(43,5111761497231291000490481943011378),(44,1013431426891768010),(45,139104395567159),(46,1349350269887736211901059527120678102392864823),(47,247616118444883903609112182790),(48,14362820694),(51,477436542727127116),(52,131956093378672),(53,4766893675536644069207861066088562),(54,41377089701773414898096298294421938207),(55,71032324840080756041465903),(56,34759015656393339046174742),(57,131952066846832),(60,1058466873409659014),(62,104580791318307591615635538),(63,66497856869814173953056908),(64,8892389099953569284143),(65,4746383463504526401776000793239574),(71,4243161012352741466143),(72,1139543212648259791),(73,20771520173714525057143825583709806626),(75,8043600133948823044150),(78,1080983771161706592),(79,136128068501558024662270816852719754928162),(80,71032472508593539897548831),(81,139103993340018),(82,581898014790249665552722419734),(84,136903090692231),(85,139104932692152),(86,614082943879771398753428652087),(87,105557411676206),(88,139104932995186),(90,76473708761182570936721523),(92,16712081522),(93,8670960626972396986483),(95,4746383463504526401794694638403639),(97,1135044011470069875),(98,8670956120072355496050),(99,33800793651308889628624687021229445153539920068642),(101,42041866001035081419815805723178328179),(102,1121520016971980914),(109,72541157491515054270701590),(111,3210026235240525324317),(117,37782510941183410327478328),(118,2810213796831579536623235007249578829644832856),(123,113813010767918),(124,62476170260689030605502825692962062370),(125,72543186845076880935141488),(127,16107815071),(128,1139543212648259698),(130,131957100298294),(131,131956429242432),(133,41875732783969454819610472547290603598),(134,14362787926),(136,1058466322848481437),(138,76473745650166570851860680),(139,72541378911016574880587835),(141,1121528813064962253),(142,120410952900755),(143,72842392862798617900490811),(144,8356979229326659822287376588742703),(145,391848905735921689),(147,76473745654647078183682094),(150,1058466322848145543),(153,136904969724018),(155,12618090910408166268950),(157,131953878057007),(159,41875103808889698946974033923531006002),(161,9150598470542459920441),(162,102266796490799),(164,203417369485362),(165,846825948905777046959218540599),(167,15101288605),(169,71032693923594763643371676),(170,76171514136707871729614963),(171,309519770017737215563648319522),(172,91819019944070),(174,98416089710726),(175,124804368777350),(177,222657816199244),(178,105557411610654),(179,136904835760332),(180,95117554827398),(181,9298275986130812846194),(184,129204227498030),(186,9298276029016866521177),(187,120410953318550),(188,23757406307),(190,837764100167647279),(192,864788446778294319),(193,1058454775425720434),(194,98967590592647),(195,8338860649461973041266),(196,1121531011081502901),(197,864793395251626031),(199,129207045898354),(201,11476787246),(202,9335137998014477090930),(204,1058466323184050376),(207,1139547611097129074),(208,13289005225),(209,139104932864114),(213,16108044335),(215,1139543212648005789),(216,1531950),(217,8670987641972487200814),(219,8855369480777396781102),(220,864792845160382511),(221,1062978719373680686),(223,9335137989767267352623),(224,4612122900030191558685),(226,1080987615492989040),(227,1121528814137917487),(228,1121525515401707567),(231,136905372745775),(232,131954280759343),(233,1017922379651792943),(234,8670956116773820055599),(235,16712081581),(237,224307083640908),(238,932325396811464734),(239,113813010571310),(242,1042382087327481035551121268758),(243,8670938102375042138159),(244,139103053611165),(245,1121525511173849134),(247,9335137998015013797935),(248,1058470171943985198),(249,1121528813534494767),(252,1121520566727778418),(253,98968060395688),(255,9298240006267967594703),(258,1058470171138678830),(259,5111707018196643172749321368453142),(260,127558516809774),(262,1017931727178743855),(264,1080977170065604742),(265,102816485367922),(266,76473708761182570936164399),(267,71032730763038616022237231),(268,100617327632498),(269,118211392823342),(271,37783174906860529969782809),(272,465521978768795551508016021619),(273,124258706579502),(274,963870386419859479),(276,86745039725303814443991066),(278,37222805922677998766050986220713140246),(279,86869069389854),(280,14942272545964605792262),(281,16712081454),(282,168799994745461829550701052317833319694367),(283,932347385568043097),(284,76170370343984864208216095),(285,8671014649823872565295),(287,2398342469450127876118),(288,136904768463029),(293,710615365687965782955581202463),(295,16174620718),(300,626472622171607621113958260783),(301,74962256185607575357104159),(302,24897921084),(303,1121528814138826959),(305,284755528881373903497284141090),(313,111834309306434991180701751),(314,932345184934109209),(315,72543592520279579355897887),(316,93696215605125393146109977),(318,11807051219845810192449),(319,326708294968794929305745526589335087308855),(320,86446867058562753167286303),(321,2028399433919380983149711151349784),(323,262473514831676750677806407707),(325,309512516093767536779031101471),(327,37222805922687972773123801819881365559),(328,5111721883152174010411801133924407),(330,34760196396652087761641494),(331,1121509568993919144),(332,4422040710327962778739866411163703),(335,37783175005943020575449113),(336,26296534923594534450774047),(337,102258474074142),(338,16712007737),(339,37782141862168605111869469),(340,1013396788113293336),(346,1121528810447405224),(347,15101075613),(357,856729466342246424166632407071),(369,9335133469124001595504),(374,8670807446850034196503),(376,7084234319280879165463),(385,9039755839675749253185),(389,960671697210023681998889107478),(403,129207717552335),(405,1117021914298490994),(410,74961665822243221166874646),(412,8707921672962383143112),(414,69955653855569445169670854628402978838),(415,118207701319704),(421,98967590625448),(424,1117015867252736089),(426,16711803081),(430,134156190892146),(431,76473265363700736638541855),(432,986399382491603098),(441,76170960576697542755442719),(449,8855491097759551512599),(453,123709890977992),(461,131957100085276),(467,792357796619918106011788296298),(472,128655074705455),(477,16712081525),(480,616562451916671906465533198450),(482,128653464035358),(485,30226244885662377158197254),(486,4464634536726975152184),(489,117112149532786),(493,120410684416114),(495,963886882650996851),(496,1080984316354281584),(499,1761487),(500,138554573144188),(501,1053966022494249158),(506,8670915572832033456242),(508,9335110971468507898056),(511,5111707020012651605529463437385750),(513,9298280523269973966960),(527,138552290541615),(532,39881586469936667691935302378536034330),(534,1139547610694467698),(560,16980385992),(571,12803161852187295359035),(578,9298276019114752237646),(595,123707273224246),(597,15705333875),(598,15772442738),(609,1139543211708637341),(614,510089329237018575083804254239),(619,7018270861774328734662755027959839),(625,131953946181686),(626,136905372393641),(633,940939013525403961419945697309),(637,9298239996920775581789),(639,391858252256043039),(646,4612077867333056913439),(651,594258977182804472331392925718),(660,309521584070576447407985901602),(661,1135039063399170220),(673,9150404801458388541468),(679,7018189138991282721664266175774751),(688,37783396492986989851140125),(692,134154512908402),(693,124258908258418),(701,14905527722240192970804),(703,139104933027954),(704,136905641074802),(716,1135044011469987955),(717,128657893761120),(734,36574249087246450819522586),(737,75262495293066586417733690),(743,11807033213144284971086),(759,131957100642400),(765,3383583),(787,3383607),(791,3547447),(800,711649014735487006),(805,3547457),(810,3187043),(819,113260368609334),(829,3394610782210705539094),(833,1085496717980950733),(838,3514721),(839,139103926231247),(841,9335038907277064642675),(842,1080944184179867760),(851,175926222970921),(856,129203220398110),(857,3416435),(864,562999985562935327),(867,16712081644),(868,131957100331066),(879,36573585126071831024336951),(882,129205905178738),(889,37783175050993310903001119),(908,9150639005135377096734),(914,12618117929805699014681),(918,1441187618846343197),(936,414381199000330269),(966,131956429209654),(970,4612122917624928018491),(974,4612122915974116999197),(979,846816880043695580120248672326),(996,1302635),(1011,19109802617489906722472713629464903711),(1034,1666451723256750181),(1035,9298086840439994327101),(1039,8855419042361449373723),(1057,1053941280395296874),(1059,1080962878159519856),(1077,1085496716369961130),(1080,11437373169657520209951),(1083,1288079525166702614),(1086,19260776504),(1087,3449209),(1089,8892393559568301957176),(1092,129208187142258),(1097,3383611),(1098,1135039612953886923),(1099,131951999328286),(1114,10551947485560669921311),(1118,131953878376506),(1119,131956429242426),(1120,131954281029696),(1123,842271545871089778),(1125,1441220604597854264),(1131,113260301795358),(1133,725165861937872960),(1135,139104396075240),(1140,15100780697),(1143,9298276030116244635762),(1147,131957100593242),(1149,3383643),(1153,37783211917454912755327005),(1156,4464634531777360658488),(1160,544971292730974230),(1162,3449175),(1164,396364600662286358),(1165,3383639),(1170,9150593984536427307062),(1172,3416445),(1176,7600770169994775822358),(1177,131955221053470),(1180,131955221332032),(1187,16108044494),(1189,129758144053362),(1191,3416411),(1196,14430101646),(1197,12987070844371909402653),(1199,37783174906860530037088278),(1203,129206509478086),(1205,563009333223759931),(1207,131957100101662),(1208,128656686170142),(1210,8855446079355061403737),(1211,72846488039973085749190712),(1212,113262583087151),(1214,35737886253078),(1216,113262180384815),(1218,16174620839),(1222,128657893621807),(1227,13892698247),(1228,136355147006072),(1229,284755830743754298146871984154),(1230,3383667),(1235,4612208495362153349176),(1237,11807051246232075632705),(1238,104576695600647841765384221),(1243,226503757889592),(1247,13873000950870357991480),(1250,9298275992726473170974),(1251,9335169526510470668403),(1252,27649384508),(1253,9150639008432972570679),(1254,13651153631026661179442),(1255,68311614263863674535338006),(1256,175930249584699),(1258,9298167939323516395550),(1259,1116976274834137143),(1263,1116998272919207993),(1265,1058466322848465038),(1272,1139544862318485724),(1275,16107962574),(1281,11585073225236054728730),(1291,15772344527),(1293,1058470170803470504),(1295,32040223946947669793529866),(1302,1085496717980688557),(1311,131956428505135),(1313,139104932503705),(1315,129207046365389),(1317,1017933926604423282),(1320,8671014667418609451122),(1333,1441220604597829661),(1337,16712081584),(1339,14020088512500852293692),(1346,35063091961364546388115530),(1347,963870379506655255),(1352,7859141725703172726934),(1359,15906644173),(1360,136904365957321),(1363,16712106225),(1367,129207314800782),(1368,15101075609),(1373,1302574),(1374,15100797081),(1383,16711958697),(1384,1139547610761887858),(1385,136904365760681),(1386,1121520564311597170),(1389,76171514199762114736406643),(1391,12618009843414642122777),(1394,16107814959),(1399,990912325082046578),(1401,623994324019996184319509495980),(1411,127557241856135),(1414,124259109585010),(1418,1053962173465329862),(1423,9335151511563212128460),(1425,123617277192009961460531234),(1426,9298240006267967209642),(1436,9298140884736309698590),(1438,128656686399546),(1441,136905372819661),(1443,1135044011470176477),(1450,139104932995307),(1454,1139531664151781490),(1456,1666466567536140370),(1458,103674724075314193145274424),(1464,157234122448925),(1465,37783396492985339442847800),(1468,129207784562827),(1469,13893189833),(1473,12765709898993713274909),(1477,128655745876015),(1481,1121520564580032626),(1486,1121525514261569650),(1496,777500097263769101223275757627),(1497,157236269932573),(1498,1135044010866090099),(1503,1139534962686836850),(1504,14429659271),(1505,131951998918686),(1507,131956429013022),(1511,37783396492990289057349692),(1517,15168250022),(1518,157236001693727),(1522,1085496717980852429),(1527,76473561092630749182853276),(1528,21476352065),(1529,129207314866383),(1530,16711491737),(1539,1139539913106604205),(1540,113260167569436),(1546,1139547610493149365),(1547,1139539913106481325),(1553,1080987069697179706),(1554,16711606441),(1557,950307905725521942),(1559,131956429406304),(1560,9187577556224219463794),(1564,9187563984943204278331),(1568,1067473522573025395),(1569,130306826453197),(1570,130306021105806),(1576,13892837511),(1577,1135039612953886861),(1580,120410953343181),(1592,1121520566325100658),(1595,9298280541963685626060),(1604,11437499272096421175334),(1607,127557778923686),(1613,4243043903918284660762),(1614,562985691509047338),(1616,136905372745894),(1618,1139534963089514610),(1620,8338910223695174844530),(1621,129207784546474),(1622,131955221282874),(1623,1080987069697228864),(1636,810742502202261534),(1638,123159128309824),(1641,129208186880114),(1647,1139539913509134509),(1650,16174678185),(1651,74962293205176722878677106),(1658,131955221004312),(1659,391848905736118303),(1660,131956026753114),(1662,124806650757288),(1668,139104932995253),(1670,9335174030106943537182),(1674,990912328639144093),(1676,9150404784419448447030),(1677,9150548930945954291766),(1679,1017931725836279922),(1680,9187537018878160076914),(1681,4464634536726975143992),(1683,103367622207080622914215958),(1688,86869069873182),(1689,9150512902143969075257),(1692,15100797085),(1700,7896044219949998620695),(1703,11437373169657520111647),(1705,9150593986729276547159),(1710,16712081592),(1713,15705161775),(1729,1139531116342124698),(1734,136905372393625),(1746,62568626491552198438617119),(1753,138554572914812),(1757,8154023894309080105016),(1760,9298086840441269624910),(1764,64684246675877799494352927),(1766,34759975017706603835285526),(1768,9298140900131283918875),(1773,124257096310953),(1777,7896044216647773003834),(1781,8634040080387332194393),(1792,9298240006262598221958),(1799,9150296712869919252510),(1800,1499182),(1801,309521584070576447957808717883),(1806,7084369463005371957271),(1808,9150449851754554531870),(1812,9150666030035837517881),(1814,1445719259778662482),(1815,131955221250102),(1816,1022430925538082954),(1829,9298140911124588765262),(1834,35737819144217),(1835,6862873378301334183967),(1841,68311614263863674467983382),(1845,139104932823221),(1855,284753715308100463677694885914),(1870,36574286205931623916429337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xce08e8bc102bd 0x141a01ec2810e65 0x18e01a836b02fa 0x28432180f104f9) (w 0x1eec01e87330bf6 0x18c572403d8032 0x278c2608bb480c7 0x141c0ef8193006e)) (q (w 0x137c0c4406586d6 0x2fd42d885af19fa 0x87c1508cf504ca 0x24e4499820b0592) (w 0x2aec0328db3195a 0x554086852b0032 0x91c00a801d004a 0x19600e852b00c6))) (q (q (w 0x1d62cc80c30881 0x19403bc6c709f2 0x19600a801d004a 0xd942838193073d) (w 0xcc67a408580ca 0x32b449c8933043e 0x7400c8abb1b66 0xa9c60485168067)) (q (w 0x24cc10580a78132 0x11ec55d8db3195a 0x214019810d0176 0x9400e82470376) (w 0xb244cd403380ca 0x36cc65689390416 0x31641da844701a2 0xcc6208c43071a)))) (q (q (q (w 0x94254801d0032 0x18c012c06506ca 0x310462c8ae48067 0x1d403280250066) (w 0x7400a806506ca 0x76c5918316804b 0x1a9c131841b075e 0x10cc340864b08a6)) (q (w 0x1f4c3e18453077a 0x1f1c3dd87cd0f8a 0xce00e80190eae 0x39fa031c28f0fd5) (w 0x32743a688311ba2 0x82c00e801900c6 0x2aec123810d0066 0xe5400e8b25034a))) (q (q (w 0x1f9c4184065804a 0x33dc39e40758e9a 0x2161648247021a 0x434042825d04e5) (w 0x18c03a82c9048e 0x82c123810d09d6 0x19455d80b38952 0xd5c019801d0032)) (q (w 0x941ca8247021a 0x38c1d78a1e80cb 0x2ee1ca80990cf6 0x106c05d80f70e65) (w 0x1d5c1ca84eb04c6 0x1f1422987cd0f8e 0x1f0c1de801d0fa6 0xcc12383e7021a))))) (q (q (q (q (w 0x91c1f3810d072a 0xcc07b80b28067 0x641f380650a02 0xe5400e852b004a) (w 0x19609f883e8067 0x1334059c0e51935 0x36cc49c893309f6 0x308c00c8cf9185e)) (q (w 0xcc0128abb003a 0x20c4286873c8067 0x2ec19d808e8177 0x291c086806312ce) (w 0x2f1c45f82470032 0x23e00e80250066 0x3da042c0851061 0x27dc019808f06c6))) (q (q (w 0x218408b882a8067 0x4ec047c5310fca 0x24a05dc01d0032 0x24e164820b013e) (w 0x4344ac804901f5 0x1cc430882b0126 0x14c43b988450fca 0x6451f80bb117a)) (q (w 0x12600e84eb048e 0xce012803315ca 0xa446ae8bf50b85 0xcc1f38025003a) (w 0x8cc019409f802a 0x114c61c40bb802a 0x2fd414982b4817b 0x1943f540c19aba)))) (q (q (q (w 0x3874229829480cb 0x3263ee87db0dda 0x1bd437c86e30125 0x30403280c9053e) (w 0xf9c04f810d0416 0x7427582470032 0x2ec00a8033004a 0x24e2cc841480cb)) (q (w 0x19405d801d083d 0x20047258c38813f 0x27c4bc89810a6e 0x7400a801900ca) (w 0x9605d8033004a 0x2840e080f10e25 0x1f743f581650416 0x5a400e80190f76))) (q (q (w 0xd4012836b03be 0xf600e803c8067 0x264078823f0e51 0x82c4b5874d0142) (w 0x4342268033007a 0xf9c55d8169006e 0xdac28381df0a16 0x5c400e8247006a)) (q (w 0x2aec0314033804a 0x643dd83e7021a 0xf6019801d048e 0x39404c86550615) (w 0x1d43a683bd02f2 0x18e10588511062 0x434105828b0109 0x18c44b8065848e)))))) (q (q (q (q (q (w 0x13ac01e8247021a 0xcc1f38395117e 0x19439f4063803a 0xcc00e8063107e) (w 0x2aec1f388bf007a 0xcc01380488067 0x27dc012801503ae 0x96012801503ae)) (q (w 0xdc097818b03bd 0xdac02c84470942 0x240c38840278032 0x1bac2d788e90ada) (w 0x1eec00a826504da 0x23a472b40338032 0x1eec04c803307fe 0xef400e87d30032))) (q (q (w 0xf9c08680270f86 0xce1518247004a 0xb422b845900cd 0x1f6c39a8299077a) (w 0x13ac00c87df0fd6 0xf9c0868395003a 0x82c1238025004e 0x20c411a874c805b)) (q (w 0x1674275877d10a2 0x540128027003a 0xf6019802d048e 0xa9c37a88e90e35) (w 0xe438340498516 0x1cf437083bd11d2 0xb401e829f0092 0x9401383e7021a)))) (q (q (q (w 0x2aec019820b048e 0x23a019c13b005b 0x94013801d0032 0xf6019802d048e) (w 0xf469c853100ad 0x7401680330416 0x9401383e7021a 0x9400a825f048e)) (q (w 0x9c00c8938804f 0x6ec54f8154805b 0x4745e0821103e2 0x432019c499067e) (w 0x24cc10f8033014e 0x32b4105814f1b66 0x9400e8015048e 0x32b2019c02d004e))) (q (q (w 0xb24059403d804e 0xf467c8db31266 0xcc0168027003a 0xb612380190316) (w 0x9e016802701fd 0x136400e8bb5093d 0x760128027002a 0xea012c3d318e1)) (q (w 0x63c01283c10366 0x88c1028e01030e 0x12b455081ff03d6 0x54216802b004f) (w 0x2182015c247003a 0xce13b802d8a62 0x7fc45f80270056 0x91c00a84ad085a))))) (q (q (q (q (w 0xae00e84eb1a62 0x142c2d88265134d 0x5c401d894b09be 0x348414b856d06ca) (w 0x7ac25681331862 0x32bc0628db30592 0x54216802b195a 0xf600c8247003a)) (q (w 0x33e46d9824b10ed 0x64657803d013a 0xbb41238015085a 0x13ac698802b195a) (w 0xae0158ae5003a 0xe4035813d0e45 0xed400d83dd0406 0x1cc13f83f51952))) (q (q (w 0x230429888611056 0x9c0378a3f0276 0x12b4216801903fe 0xac00e8247002a) (w 0x2b9455d802a8037 0x274449c401b8036 0x189c3218db3195a 0x2aec1328d311a9e)) (q (w 0x2f6c0e485b102f6 0x34841b2803b09be 0x3340ff810d159e 0x6400d8003018a) (w 0x54256842d09d6 0xea00dc01d048e 0x260048025042e 0x5400e80b90035)))) (q (q (q (w 0x5400c804a802b 0x7634981148037 0x25ba012cabb1c41 0x5400c80111576) (w 0xae1f38946804f 0xb143598643018d 0xa8431486270586 0x23da01cc20b10e2)) (q (w 0x251c2d98693046a 0x9c015896f0b3a 0x1dbc420801b0d92 0x99405580150a5a) (w 0x14b4420876f0072 0xac086859d0b66 0x91c00d86c9004e 0x10a201cc01512de))) (q (q (w 0x7a400e88f7103e 0xe0c01c823f0736 0x12ac4a38aa112de 0x82c013802b021a) (w 0x91c00a801b0d92 0x1434086401d9576 0x91c4b7802b8056 0x1b2400e803987d2)) (q (w 0x2aec00c80150096 0x7400a81aa803b 0xfec03d83de803b 0xf623e8d830232) (w 0x9a024c0150d91 0x1d1a025c0150356 0x542cd40579576 0xbc0db40598766))))))) (q (q (q (q (q (q (w 0x1d1c00f8959103e 0x311458f401f9576 0x1a423e81b715a2 0x7c036402f8afe) (w 0x16455d8747128e 0x18e00e804b002a 0x18c01780df0e45 0x251c00f810d0092)) (q (w 0x2aec3a380190fca 0x74025801500b2 0x7e00a81ab048e 0xbe00c801102c9) (w 0xfa2025cabb0e99 0xac00fc01f002a 0x91c00a8049020e 0xac55d8d308057))) (q (q (w 0x1a52015c01d0a5a 0x1a401a81b7132e 0x114c1144059928e 0x16447b881f116a) (w 0xb2412383e7021a 0x251c0838049003e 0x15c00a802b10aa 0x6ac00a85ef0056)) (q (w 0x68c013401f802a 0x169a00ec01f003a 0x37ac37e814b04f2 0xe200fc247021a) (w 0x54024801b003a 0x6e00a81ab1576 0xba00ec3410075 0x6400a87e30a6a)))) (q (q (q (w 0x6400882a2804f 0xfc406c83ca8057 0x16f4484809b08c6 0x1c1c16380710dbe) (w 0x88c32080530196 0x1cac710801b006a 0xf9c08682370e82 0x1d2c01380150956)) (q (w 0x91c01580190022 0xcec2908b148073 0x190c48d87a712ee 0x8dc08680390632) (w 0x38843a5897107ce 0x6400882470e7e 0x2aec00a801b004e 0x5434789708073))) (q (q (w 0x2aec00c80110072 0x2d741278cc88073 0x15ea024c4c300b6 0x118c5f78163044e) (w 0x1a3424e844d07e2 0x1cb448486490ada 0x8dc0248707058e 0x38843a5874111ae)) (q (w 0x16cc12387330e7e 0x6c01380190022 0x235a024cabb0072 0xe400c80110d1e) (w 0xe655d80150092 0x5400c8011078a 0x4f4077803c8093 0x98c37e82c11052))))) (q (q (q (q (w 0xf9c086808d0dbe 0x1dbc1238083017e 0x4f40438a90807b 0x4340a5840b0076) (w 0x684647833b0682 0x33944c281bf0372 0x2d745b2884309ba 0x16c123803d0986)) (q (w 0x3a01ec8591396 0x314401a8bb107b6 0x113422a80bf1052 0x15b4449868d093a) (w 0x1cb448486430c92 0x8dc01e8721058e 0x14dc3e589cb10b2 0x6429a8d63131a))) (q (q (w 0xe4013801b002a 0x1a3c6b1400f8092 0x3e00a800f0072 0x7cc1048d090569) (w 0x16c00a82470956 0x2c400d800f09b2 0x1cca007c01b001e 0x6400887cb0f92)) (q (w 0x26fc2654039802a 0x3224156817b0e32 0x191c313889310fe 0x6400888cb0c86) (w 0xb2410580150956 0x9bc10d8998807b 0x44123803d1c42 0x17a01ec0150032)))) (q (q (q (w 0x29dc4e689a7070a 0x5240a887190ade 0x322450182ad0052 0x189c449899d1252) (w 0x257c32186450136 0x6400880151196 0x43401282c90416 0x3c123804b007a)) (q (w 0xe401380190022 0x272c11b8b72804b 0x358c4c6885b10b2 0x9c01c80250a6a) (w 0x9600780150032 0x64008800f0095 0xcec0ee83a0804f 0xe04226805d15de))) (q (q (w 0x1c1c1f3849d021a 0x3ac3ce868d0e7a 0x25c446582370c92 0x38843a587410e7e) (w 0x640088015048e 0xac01382c9004a 0x5aa013cabb005e 0x113401a8aef18a2)) (q (w 0x1e7424e88290e42 0x192411b868d01d6 0x216c1d388591396 0x263411787e30f96) (w 0x91c01385351ac6 0x64008800f002a 0x13540564025804a 0xe7c19d8141112a)))))) (q (q (q (q (q (w 0x1341d084a512b2 0x3c00a8b3d0e66 0x6c01280190022 0x1c1c39282a8804f) (w 0xcec1a484f3021a 0x224c48d88fb1252 0x190c322873d07d6 0x1d344b888cb0046)) (q (w 0x38843a587350e8a 0x4400d800f048e 0x9c00a80250032 0x2af400f40279576) (w 0x189c48d887f07ce 0x21644e586430c8e 0x14d46b183a70e8a 0x640088247004e))) (q (q (w 0x7e00a800f004a 0x960af81591941 0x9e00d8233003d 0x1c845778e310315) (w 0x20a42268465006a 0x216c05e8c390956 0x26340f987e30f96 0x6401385351ac6)) (q (w 0x7c0078015048e 0x2d1c24f40278036 0x6c00f8015001e 0x3844398400f804e) (w 0x5600c8011001e 0x384400dc00f0f19 0x9e55d8730803f 0x1cc4008835508c1)))) (q (q (q (w 0xa6007801f0032 0x1ee426b845b08ed 0x4400187a90052 0x643d0873102a6) (w 0x184253870f0f3e 0x2aec007801f142e 0x7e708800f020a 0x2013c011004d)) (q (w 0x7c1ca8027001a 0x3c3cf80190f42 0x9e09186f4803f 0x1d1a00fce11003d) (w 0x7c3588531042a 0x1e2014c0190022 0x55c5e7873d089a 0x184014874d0592))) (q (q (w 0xe5439f823707ce 0x1ccc39587350d62 0xae00c80110e96 0x1ac400780b50e61) (w 0x1c1a017c0190022 0x47c2b08e0f11d2 0x1cf41de802f0e9a 0x1d1c50b832700c2)) (q (w 0x1ccc39a86b10a62 0x64008801f0e96 0x136c0768b38805f 0x1d3458382c9179e) (w 0x1cfc014802b046e 0x1ac42988747005e 0x1cd4399874b003e 0x64008800f0e62))))) (q (q (q (q (w 0x64008801f078a 0xae298801e8053 0xa2017c00f0f66 0xbe01780398612) (w 0xdc3dc844d1c25 0x1e84096836b0122 0x8dc014879f0032 0xc0a01bc00f0f6e)) (q (w 0x7bc4f882590952 0x98c1de87b9089a 0x18401b87a902ae 0x1e8400f839507ce) (w 0x1edc11b87530032 0x1e543dc4037801e 0x12b40ea81ef0f52 0x643d0801f006e))) (q (q (w 0x3c3db82370f3e 0xe4017800f0f56 0x1ec429a801e805f 0xa4184802f001e) (w 0x1ee468d8b72805f 0x129410a8abd0286 0xa400f85310f66 0x285c3cf80190f42)) (q (w 0x25a01bc00f005e 0x3c275803703aa 0xec40178499003e 0xa4184801f001e) (w 0xbc18487b6805f 0x7ca014c029001e 0x51400f402f8956 0xd40278aae806f)))) (q (q (q (w 0xdc00c80468073 0x11e09d801e807b 0x3732024c28d0155 0x12e4ba86ff0116) (w 0x12c024851b06bd 0xac3a3882b077a 0xf9c030803d008e 0xdc054801f0072)) (q (w 0x14c41f040398052 0xdc054801f006a 0x1bcc41540498052 0xe4015883910c2) (w 0x2f0c45f803d0092 0x5746544039803e 0x2450d836f07ce 0x7545698aa115aa))) (q (q (w 0x2a400f8039095a 0x211a004c029006e 0x1a541b78c07184a 0x104735802b038a) (w 0xa41aa80370152 0xdac01f402b8012 0xe601480370152 0xf402380331785)) (q (w 0x2401c801f0056 0x6ac00480390006 0xe540064009803e 0x7c29a87ca801b) (w 0xad4120807e8057 0x1c8407881d718a6 0x1f8c42d8c3908ca 0x30c0158535131a)))))))) (q (q (q (q (q (q (q (w 0x12ac6508ad302b2 0x13640548051006a 0xdc004801f001a 0x81a019c0190052) (w 0x1843e28d491bc6 0x1fac178822c8073 0xa429d8402807b 0x1b041648026807f)) (q (w 0x2d0c01c803d007e 0x341f380611b1a 0x6401480370012 0xdcc41440278066) (w 0x9c015c02b0a6a 0xa400c800d0066 0x31da013c009003e 0xf6c2b485810236))) (q (q (w 0xd4012819f0432 0x3401540258152 0x71c01b80250032 0x24014801f004e) (w 0x27540288744804f 0x343a68c390a6a 0x2f43a6402b8e6a 0x1ac4012800d0e7a)) (q (w 0x1ccc39a873f0056 0xdc0148019004e 0x602012c009003e 0x97c53984ab1bb6) (w 0x7c01b801903ae 0x2e400480250052 0xc24004c0090052 0x24184801a804b)))) (q (q (q (w 0x9e00680288037 0x71c05e80510f51 0xa400f80270f72 0x3c3cf80190f42) (w 0x7c00787ab0762 0x1eca00dc0250036 0x3c18480258a62 0x602004c009003e)) (q (w 0x64255802f15a6 0x29cc12f81d7003e 0x2e400480290036 0x38ba004c0290012) (w 0x2b947088009001e 0x14dc3d2401b8012 0x1ce429b8014803f 0x4600480190022))) (q (q (w 0x2ba00ac5370e71 0x3332013c00f0032 0x1e7a014c0190012 0x49a015c00f1c22) (w 0x6c00780191c22 0xbc7088000805f 0x6c007802b004e 0x136446f8d628003)) (q (w 0x4400480010036 0x42c03b8ada804f 0x20044078c391b82 0x358c11c85370f4a) (w 0x44c08029004e 0x44004800f0032 0xc400040278036 0x4400d8009004e))))) (q (q (q (q (w 0x17ec13289b6804f 0x1c3c1638b711aba 0x643d0879f094e 0xad200cc01b001e) (w 0x305427286c70a46 0x30c24f402989b2 0x6c01380190052 0x6c00880b90022)) (q (w 0x4429b80008033 0x600480190e72 0x349c37640119576 0x14dc33340198fb6) (w 0x4004800f0022 0x1f744ad87ea8003 0xbe400040098fd2 0x461098000801f))) (q (q (w 0x200dc1b50001 0x231c0004027837a 0xae07a80008053 0x2017c2e70001) (w 0x6c400040318602 0xd618280008067 0x201bc2b90001 0x305c00040398576)) (q (w 0xfe5c98000807b 0x2020cd150001 0x337c0004047994a 0x12e51680008093) (w 0x2026cd1f0001 0xb8c000404f89c6 0x15602a800080a7 0x2f3a000c2210001)))) (q (q (q (w 0x1c3c49287ab08ca 0x1d4202bc7b70f72 0x6ac0194059877a 0x264106810c80bb) (w 0x358c3f189cb12fa 0x1740f9800f0a6a 0xcc1e284ab0066 0xca02fc0330762)) (q (w 0x34340078061842a 0xca02dc05f00b6 0x1963a380638a62 0x190c2e7405b80b6) (w 0x19e09585370bf6 0x6ba035c9c702ed 0x17ec5d98717005e 0x3c2e787ff0c86))) (q (q (w 0x264086806b0a6e 0xcc0078067010e 0x1454363805f00b6 0xbe0198ae500be) (w 0x1474000843d0a0d 0x14c423801b007a 0x60348a4317ea 0x3c029c1d10065)) (q (w 0x1f2035c00d00cf 0x6c01e851d089a 0xef45218bf5108e 0x395437f80011056) (w 0x2f742fe894f0a62 0x34035810d0066 0xbc02d805f07ce 0x361f3802e8003)))))) (q (q (q (q (q (w 0x19a01ec53104b5 0x402f800f00c2 0xbc01e803280c3 0xbe030805b0002) (w 0x3c5ee85fb0241 0x340868061005e 0x17c019805b0002 0x18c5aa87b28003)) (q (w 0xca006c00100be 0x8543d9402f803e 0x17c007803300c6 0xca000c001001a) (w 0x2fc42d8400d95ca 0xf626c85fb0c86 0xf409580870125 0x9945358716807b))) (q (q (w 0x30c2cc8d5d0082 0xeec2aa4041901e 0x14dc02087ff077a 0x17f42fd86b30c86) (w 0x43456d8bdd0952 0xcc0078979007a 0xcc0078978807b 0x111c40b8dba8083)) (q (w 0x5dc197836506c2 0x38b418c405b901e 0x1a640bc8415076a 0x13ac02d87ff0462) (w 0x4a406884850ebe 0x21c04a887d150e 0x10429b8d331262 0x340008033007a)))) (q (q (q (w 0xca00ac033002a 0x5600a803d9ac6 0x26aa016c02d0065 0xae03480450056) (w 0x106c33d82870865 0x23a441c404188a6 0x4dc5c187230082 0x1bfc015882b077a)) (q (w 0x253c48a86431caa 0x2f742fe85ff0bf6 0x1f941f3810d0132 0xcc2758531108a) (w 0xcc0d5802d072a 0xae0078001002a 0x2a9a016c3e70029 0x1161de81cf16c2))) (q (q (w 0x1143ed82a512f9 0x26401984d900a2 0x1165ee85fd0d66 0x1fac0ba81e510cd) (w 0x26004871280b7 0x25f42a182db1391 0x2dec088805b0012 0x17fc04c836b064e)) (q (w 0x1145ee85fb0d0e 0x10419a4009821a 0x253c02d8d53077a 0xcf42fe86b3102a) (w 0x4345ee85ff0132 0x1fac48888668083 0x6446d854e80b7 0xb2a00cc7db0fd2))))) (q (q (q (q (w 0x275c41788e9077a 0x16c00c897d04de 0x240208499094a 0x17fc4a78915008a) (w 0x43404c8bdd0bfa 0xac2758395005a 0x1682004c001002a 0x3c0044019832e)) (q (w 0x1f8c4e5897c8013 0xac0f980418a6a 0x12ac106810d0132 0x11601980150012) (w 0x8c009c5350025 0x11401980090002 0x26b439040238056 0x14d44a7885b1052))) (q (q (w 0x4c15b8bdd0bfa 0x83408680450046 0x401980090956 0x4e0328009802a) (w 0x2f3c1e682df01f1 0x1c1c345846510fe 0x1d2c08884210086 0x2dec39d873f138a)) (q (w 0xdac5f9832700a2 0x1d343a0872b002a 0x4c29d80090002 0x2a141ab886a8047) (w 0x304254856d0036 0x73c55386e10057 0x14a4131874b04ea 0xe54019873f13aa)))) (q (q (q (w 0x43a6872b002a 0xb439d83bd0026 0x11600480230e7a 0x220c28582db134d) (w 0x2ac43a587351c42 0x3a7437088e90e0e 0x11412f89c50e96 0x8c39e802d0e76)) (q (w 0x43a680150026 0xcc00483c50012 0x13a009c02f0013 0x6414140158012) (w 0xb7c16e887f1a46 0x22c345846505b6 0x294021870f00ae 0x1edc68c89250222))) (q (q (w 0x1d4c1b5805116f6 0xf9c08687b90f5a 0xac37440198f56 0x1edc13a81cf154e) (w 0x114c29483bd04c6 0xcc3d580190f52 0x4341ca87b90ea6 0x113402c401987ce)) (q (w 0xc9c24f870f0f52 0xf9c0868019094e 0x1cc400980150762 0xc401980010012) (w 0x13405b4001806a 0x2462004c4ad031e 0x12b435881d30676 0x4e08680010066))))))) (q (q (q (q (q (w 0x652004c0210011 0x5600680010202 0x3200cc0010145 0x8e0008033038e) (w 0xca015cdc9195d 0x1374528402d92f2 0x23bc1958331000e 0x1e61584ad0096)) (q (w 0x277c1a880130056 0x43435880150046 0x560008009044a 0x8ec69084df0331) (w 0x12b401981f9159e 0xb2011c0010006 0xae00086b112fa 0x89400a802313be))) (q (q (w 0x358c01880010012 0x169a004c0350066 0x18bc3618251002e 0xcec56f86751236) (w 0x5621184ad1cc6 0xd2c19784e114a1 0x12b401f801b15e6 0x2f6c0c281d2802f)) (q (w 0x2c3402483f90682 0xc401984ad177e 0xd340c1401b8002 0x2de4024802903f6) (w 0x4256801b008e 0x8e5c580328037 0xc401981e70355 0x7fa016c0010012)))) (q (q (q (w 0x14c406d402f895a 0xcc3588053004a 0x4018802d044a 0x2e2012c0330356) (w 0x96012802d8002 0xc401981e70045 0xa011c0090002 0x1f7424f83410716)) (q (w 0x1f8c2568015139e 0x8c08684250a6a 0x943f489df0066 0x2401887a10112) (w 0x5639a86ed0002 0xa40e98b0d0039 0x7600080310066 0x1b94008819d03f5))) (q (q (w 0x141a68ca91112 0x277c6d24005803a 0x540048031004a 0x260008033045e) (w 0x46000822f0065 0x2600780350011 0x5652580391619 0xea006c01b0019)) (q (w 0x5401986830102 0x27da00ac001095a 0xc400a800d005e 0x1c009400d8002) (w 0x1e08680010d62 0xec70083691a41 0x2e74010804d17ea 0x2600084ad0012))))) (q (q (q (q (w 0x2b3c65581670475 0x16040048033002e 0x421684ad1862 0xed427f804e8027) (w 0xe7401b833b0ad6 0xce401d83891956 0x2408680131542 0x12b42168c310b02)) (q (w 0x26000800d0d62 0x4019853100a9 0x26412d802a8027 0x43403187b31c52) (w 0x1ac400480530026 0x652004c0310002 0x2400680010036 0x40e380328027))) (q (q (w 0x392c2db40178012 0x24a429b8801101e 0x334c0bd82530c52 0x2c101850b09ba) (w 0xcac2b5894b0ada 0x339c207802706ba 0x84026808703a6 0x12b40258033031e)) (q (w 0x1084003400b8002 0x26429b8801101a 0x34019800b021a 0x7c00b80130012) (w 0x2de400240078066 0x12c003820d17ca 0x340008033095a 0x1601880110012)))) (q (q (w 0xbc57240078032 0x1c0008033002a 0xc400280010006 0xe016805d0003) (w 0x1608680990081 0x141f380010079 0xec400180010066 0xc400880330002)) (w 0xf006a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h95 h97 h108 h115 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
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
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4105,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1229 u72 72),(R Z2166 u108 108),Z3465⟩,⟨Z492,Z1414,Z2368,Z3741⟩,⟨Z664,(R u127 (R u95 Z1592 95) 127),(R (R Z2747 u119 119) u125 125),Z3937⟩,⟨(R Z940 u51 51),(R u40 (R u34 Z1916 34) 40),Z2994,Z4017⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1285,Z2229,Z3543⟩,⟨Z542,Z1445,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3800⟩,⟨Z724,(R u95 Z1640 95),Z2793,Z3956⟩,⟨(R u82 Z1009 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4035⟩⟩,⟨⟨⟨Z281,Z4143,Z281,Z281⟩,(R u82 Z1332 82),(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨(R Z588 u16 16),Z1500,(R u115 Z2623 115),Z3854⟩,⟨Z810,(R u115 Z1778 115),(R u55 (R u40 Z2865 40) 55),Z3973⟩,⟨Z1074,Z2080,Z3221,Z4054⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4164,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1384 95),Z2343,Z3661⟩,⟨Z632,Z1530,(R u115 Z2682 115),Z3919⟩,⟨(R u18 Z890 18),Z1880,Z2948,Z3994⟩,⟨(R u55 Z1142 55),(R Z2115 u97 97),Z3333,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4110,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1247,(R (R Z2193 u47 47) u59 59),Z3491⟩,⟨Z518,Z1427,Z2374,Z3759⟩,⟨Z678,(R u127 (R u95 Z1598 95) 127),(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨(R u115 Z961 115),(R u98 Z1937 98),Z3001,Z4022⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4128,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1293 18),Z2236,Z3574⟩,⟨Z546,Z1455,Z2488,Z3818⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2804,Z3960⟩,⟨Z1032,(R u40 Z2019 40),Z3112,Z4040⟩⟩,⟨⟨⟨Z344,Z4147,Z344,Z344⟩,Z1343,(R Z2327 u125 125),Z3618⟩,⟨(R Z614 u108 108),Z1504,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3861⟩,⟨Z819,(R u115 Z1789 115),(R (R Z2908 u104 104) u119 119),Z3978⟩,⟨(R u18 Z1094 18),Z2091,(R (R Z3226 u125 125) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z441 65),Z1398,Z2354,Z3697⟩,⟨Z638,Z1538,Z2699,Z3923⟩,⟨(R u82 Z902 82),Z1888,(R (R Z2961 u123 123) u125 125),Z3998⟩,⟨(R u95 Z1160 95),(R u34 Z2122 34),Z3341,Z4077⟩⟩⟩,⟨⟨⟨⟨Z88,Z4114,Z88,Z88⟩,Z1265,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3498⟩,⟨Z525,Z1433,Z2378,Z3764⟩,⟨Z701,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2773,Z3945⟩,⟨Z970,(R u98 Z1950 98),Z3010,Z4026⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4132,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1306 18),Z2283,Z3582⟩,⟨Z554,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨(R u95 Z756 95),(R u98 Z1736 98),(R u63 (R u55 Z2815 55) 63),Z3964⟩,⟨Z1046,(R u40 (R u8 Z2026 8) 40),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4045⟩⟩,⟨⟨⟨Z352,Z4151,Z352,Z352⟩,(R (R Z1366 u31 31) u59 59),Z2331,Z3633⟩,⟨Z618,Z1509,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u97 97),Z2912,Z3982⟩,⟨(R u82 Z1109 82),Z2097,Z3318,Z4063⟩⟩,⟨⟨(R u65 Z449 65),Z1402,Z2358,Z3719⟩,⟨Z651,Z1542,(R u55 Z2704 55),Z3928⟩,⟨(R u82 Z909 82),Z1898,Z2968,Z4008⟩,⟨(R u95 Z1169 95),(R u34 Z2134 34),Z3434,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1277,(R (R Z2222 u111 111) u123 123),Z3525⟩,⟨Z531,Z1439,Z2435,Z3773⟩,⟨Z720,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2783,Z3950⟩,⟨(R u82 Z997 82),(R u55 (R u40 Z1964 40) 55),Z3016,Z4031⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4137,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3593⟩,⟨Z560,(R u95 Z1484 95),(R u98 (R u82 Z2577 82) 98),Z3841⟩,⟨(R u95 Z767 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 (R Z2829 u51 51) 55),Z3969⟩,⟨Z1064,Z2067,(R (R Z3199 u61 61) u64 64),Z4049⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u95 Z1372 95),Z2337,Z3641⟩,⟨Z626,Z1515,(R u115 Z2678 115),Z3876⟩,⟨(R u82 (R u65 Z859 65) 82),Z1854,(R (R Z2935 u59 59) u61 61),Z3986⟩,⟨(R u82 Z1119 82),Z2106,Z3324,Z4068⟩⟩,⟨⟨(R Z484 u2 2),Z1407,Z2363,Z3733⟩,⟨Z657,(R u127 (R u95 Z1583 95) 127),Z2732,Z3932⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,Z2989,Z4013⟩,⟨Z1215,(R u98 Z2151 98),Z3456,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4106,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,Z2170,Z3467⟩,⟨Z497,Z1415,Z2369,Z3745⟩,⟨Z665,(R u127 (R u95 Z1594 95) 127),(R (R Z2748 u119 119) u125 125),Z3938⟩,⟨(R u115 Z950 115),(R u40 (R u34 Z1917 34) 40),Z2995,Z4018⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1286,Z2230,Z3553⟩,⟨Z543,Z1447,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3813⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R Z1658 u128 128),Z2794,Z3957⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4144,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u82 Z1334 82),(R Z2324 u111 111),Z3614⟩,⟨Z594,Z1501,(R u115 Z2624 115),Z3858⟩,⟨Z813,(R u115 Z1780 115),Z2898,Z3974⟩,⟨Z1076,Z2086,Z3223,Z4055⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4165,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1391 u123 123),Z2344,Z3663⟩,⟨Z633,Z1533,Z2690,Z3920⟩,⟨(R u18 Z894 18),Z1881,Z2958,Z3995⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R Z2116 u97 97),Z3335,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4111,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1248,(R (R Z2195 u47 47) u59 59),Z3493⟩,⟨Z519,Z1429,Z2375,Z3760⟩,⟨Z690,(R u127 (R u95 Z1599 95) 127),Z2753,Z3942⟩,⟨(R u115 Z962 115),(R u98 Z1938 98),Z3003,Z4023⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4129,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1297 18),Z2242,Z3575⟩,⟨Z547,Z1464,(R Z2511 u51 51),Z3820⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2805,Z3961⟩,⟨Z1037,(R u40 (R u8 Z2020 8) 40),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4041⟩⟩,⟨⟨⟨Z345,Z4148,Z345,Z345⟩,Z1349,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R (R Z615 u68 68) u108 108),Z1506,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3863⟩,⟨Z822,Z1790,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3979⟩,⟨(R u82 Z1103 82),Z2093,(R (R Z3227 u125 125) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z443 65),Z1399,Z2355,Z3706⟩,⟨Z639,Z1539,Z2700,Z3924⟩,⟨(R u82 Z903 82),Z1892,(R (R Z2964 u123 123) u125 125),Z4000⟩,⟨Z1161,(R u34 Z2125 34),Z3412,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4115,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1268,(R (R Z2218 u108 108) u111 111),Z3500⟩,⟨Z528,Z1436,Z2379,Z3765⟩,⟨Z703,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2776,Z3946⟩,⟨(R u18 Z972 18),(R Z1955 u104 104),Z3012,Z4027⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4133,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),Z3585⟩,⟨Z556,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨(R u95 Z758 95),(R u98 Z1737 98),(R u63 (R u55 Z2820 55) 63),Z3965⟩,⟨Z1053,(R u40 (R u8 Z2031 8) 40),Z3177,Z4046⟩⟩,⟨⟨⟨Z406,Z4152,Z406,Z406⟩,(R (R Z1367 u31 31) u59 59),Z2332,Z3635⟩,⟨Z621,Z1510,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2922,Z3983⟩,⟨(R u82 Z1113 82),Z2100,Z3319,Z4064⟩⟩,⟨⟨(R u65 Z450 65),Z1403,Z2359,Z3722⟩,⟨Z653,Z1545,Z2710,Z3929⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),Z2971,Z4009⟩,⟨(R u95 Z1172 95),(R u34 Z2135 34),Z3437,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4120,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1280,Z2224,Z3536⟩,⟨Z532,Z1440,(R u40 Z2446 40),Z3774⟩,⟨Z721,(R u95 Z1633 95),Z2787,Z3951⟩,⟨(R u82 Z998 82),Z1997,Z3017,Z4032⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1325 82),Z2307,Z3594⟩,⟨Z562,(R u95 Z1485 95),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R Z772 u111 111),Z1746,Z2859,Z3970⟩,⟨Z1065,Z2070,(R (R Z3200 u61 61) u64 64),Z4050⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1378 95),Z2339,Z3642⟩,⟨Z628,Z1516,(R u115 Z2679 115),Z3879⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,(R (R Z2938 u59 59) u61 61),Z3987⟩,⟨(R u82 Z1120 82),Z2109,Z3325,Z4069⟩⟩,⟨⟨Z486,Z1411,Z2364,Z3735⟩,⟨Z658,(R u127 (R u95 Z1586 95) 127),Z2733,Z3933⟩,⟨Z917,(R u40 (R u34 Z1906 34) 40),Z2990,Z4014⟩,⟨Z1217,(R u98 Z2152 98),Z3460,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1236,Z2174,Z3488⟩,⟨Z498,Z1420,Z2370,Z3756⟩,⟨Z670,(R u127 (R u95 Z1595 95) 127),(R Z2749 u119 119),Z3939⟩,⟨(R u115 Z952 115),(R u34 Z1922 34),Z2997,Z4019⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1287,Z2233,Z3559⟩,⟨Z544,Z1452,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3816⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u34 (R u1 Z1663 1) 34),Z2795,Z3958⟩,⟨Z1023,(R u40 Z2013 40),(R (R Z3094 u59 59) u64 64),Z4038⟩⟩,⟨⟨⟨Z341,Z4145,Z341,Z341⟩,Z1337,(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R Z612 u68 68),Z1502,(R u115 Z2630 115),Z3859⟩,⟨Z815,Z1781,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3976⟩,⟨(R u18 Z1081 18),Z2088,(R (R Z3224 u125 125) u128 128),Z4056⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1394,Z2345,Z3665⟩,⟨Z634,Z1535,Z2691,Z3921⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,(R (R Z2959 u123 123) u125 125),Z3996⟩,⟨Z1156,Z2117,Z3337,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1259,(R (R Z2196 u47 47) u59 59),Z3495⟩,⟨Z522,Z1430,Z2376,Z3762⟩,⟨(R Z694 u16 16),(R u95 Z1600 95),Z2762,Z3943⟩,⟨(R u115 Z963 115),(R u98 Z1948 98),Z3004,Z4024⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4130,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1299 18),(R Z2247 u36 36),Z3578⟩,⟨Z548,(R (R Z1469 u31 31) u61 61),(R u115 Z2525 115),Z3823⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u63 (R u55 Z2808 55) 63),Z3962⟩,⟨Z1038,(R u40 (R u8 Z2021 8) 40),(R (R Z3119 u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨Z346,Z4149,Z346,Z346⟩,(R (R Z1363 u31 31) u59 59),Z2329,Z3620⟩,⟨(R (R Z616 u68 68) u108 108),Z1507,(R (R u115 Z2643 115) u119 119),Z3864⟩,⟨(R Z824 u72 72),(R u115 Z1791 115),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3980⟩,⟨(R u82 Z1107 82),Z2094,(R Z3229 u128 128),Z4061⟩⟩,⟨⟨(R u65 Z446 65),Z1400,Z2356,Z3716⟩,⟨Z645,Z1540,(R u55 Z2701 55),Z3925⟩,⟨(R u82 Z906 82),Z1893,Z2965,Z4004⟩,⟨(R u95 Z1163 95),(R u34 Z2128 34),Z3417,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1271,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3505⟩,⟨Z529,Z1437,Z2380,Z3767⟩,⟨Z718,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2781,Z3947⟩,⟨(R u18 Z974 18),Z1958,Z3013,Z4029⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4134,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3589⟩,⟨Z558,(R u95 Z1476 95),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨Z761,(R u98 Z1739 98),(R u63 (R u55 Z2821 55) 63),Z3966⟩,⟨Z1058,Z2064,Z3196,Z4047⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4158,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u95 Z1368 95),Z2333,Z3637⟩,⟨Z622,Z1513,Z2647,Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1850 u68 68) u104 104) u108 108),(R (R Z2933 u59 59) u61 61),Z3984⟩,⟨(R u82 Z1114 82),Z2102,Z3321,Z4065⟩⟩,⟨⟨(R u65 Z452 65),Z1404,Z2361,Z3724⟩,⟨Z654,Z1546,(R u55 Z2713 55),Z3930⟩,⟨(R u82 Z912 82),(R Z1901 u97 97),Z2972,Z4010⟩,⟨(R Z1178 u119 119),(R u34 Z2137 34),Z3445,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1282,Z2226,Z3539⟩,⟨Z539,Z1441,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3794⟩,⟨Z722,(R u95 Z1637 95),Z2788,Z3952⟩,⟨(R u82 Z1000 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3071,Z4033⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4139,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1328 82),Z2311,Z3595⟩,⟨Z564,Z1490,(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨Z804,(R (R Z1769 u36 36) u51 51),(R u55 Z2860 55),Z3971⟩,⟨Z1069,Z2076,(R (R Z3201 u61 61) u64 64),Z4051⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4162,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1379 95),Z2341,Z3644⟩,⟨Z630,Z1519,(R u115 Z2680 115),Z3881⟩,⟨(R u82 (R u65 Z864 65) 82),Z1867,Z2946,Z3988⟩,⟨(R u82 Z1121 82),(R Z2112 u97 97),Z3327,Z4070⟩⟩,⟨⟨Z489,Z1412,Z2365,Z3737⟩,⟨Z659,(R u127 (R u95 Z1588 95) 127),Z2736,Z3935⟩,⟨Z922,(R u34 Z1910 34),Z2991,Z4015⟩,⟨Z1223,(R u98 Z2160 98),Z3462,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1242,(R (R Z2191 u47 47) u59 59),Z3489⟩,⟨Z512,Z1424,Z2371,Z3758⟩,⟨Z671,(R u127 (R u95 Z1597 95) 127),(R (R Z2750 u119 119) u125 125),Z3940⟩,⟨(R u115 Z953 115),(R u98 Z1936 98),Z2998,Z4020⟩⟩,⟨⟨⟨Z194,Z4126,Z194,Z194⟩,Z1288,Z2235,Z3572⟩,⟨Z545,Z1453,(R (R (R Z2487 u104 104) u108 108) u128 128),Z3817⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2802,Z3959⟩,⟨Z1025,(R u40 Z2014 40),(R (R Z3096 u59 59) u64 64),Z4039⟩⟩,⟨⟨⟨Z342,Z4146,Z342,Z342⟩,Z1341,(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R (R Z613 u68 68) u108 108),Z1503,(R u115 Z2636 115),Z3860⟩,⟨Z816,(R u115 Z1782 115),(R (R Z2907 u119 119) u128 128),Z3977⟩,⟨(R u18 Z1083 18),Z2089,(R (R Z3225 u125 125) u128 128),Z4057⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4167,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1395,Z2351,Z3670⟩,⟨Z637,Z1536,Z2692,Z3922⟩,⟨(R u82 Z901 82),Z1887,(R (R Z2960 u123 123) u125 125),Z3997⟩,⟨(R u95 Z1157 95),(R u34 Z2119 34),Z3339,Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4113,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1260,Z2211,Z3496⟩,⟨Z524,Z1432,Z2377,Z3763⟩,⟨(R (R Z695 u6 6) u16 16),Z1606,Z2767,Z3944⟩,⟨Z964,(R u98 Z1949 98),Z3007,Z4025⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4131,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1303 18),Z2276,Z3579⟩,⟨Z551,(R (R Z1470 u31 31) u61 61),(R Z2539 u97 97),Z3824⟩,⟨(R u95 Z753 95),(R u98 Z1735 98),(R u63 (R u55 Z2814 55) 63),Z3963⟩,⟨Z1043,(R u40 Z2025 40),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4043⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4150,(R Z347 u72 72),(R Z347 u72 72)⟩,(R (R Z1364 u31 31) u59 59),Z2330,Z3632⟩,⟨(R (R Z617 u68 68) u108 108),Z1508,(R (R u115 Z2644 115) u123 123),Z3866⟩,⟨(R Z828 u72 72),(R u115 Z1792 115),(R (R Z2911 u104 104) u128 128),Z3981⟩,⟨(R u82 Z1108 82),Z2096,Z3317,Z4062⟩⟩,⟨⟨(R u65 Z447 65),Z1401,Z2357,Z3718⟩,⟨Z648,Z1541,(R u55 Z2703 55),Z3926⟩,⟨(R u82 Z907 82),Z1894,Z2966,Z4007⟩,⟨(R u95 Z1166 95),(R u34 Z2131 34),Z3432,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4117,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1274,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3524⟩,⟨Z530,Z1438,Z2381,Z3769⟩,⟨Z719,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2782,Z3949⟩,⟨(R u18 Z985 18),(R u55 (R u40 Z1961 40) 55),Z3015,Z4030⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1322 82),(R (R Z2300 u47 47) u61 61),Z3591⟩,⟨Z559,Z1478,(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨(R u95 Z764 95),(R u98 Z1742 98),(R u63 (R u55 Z2826 55) 63),Z3967⟩,⟨Z1059,Z2065,(R (R Z3198 u61 61) u64 64),Z4048⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4159,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1369,Z2335,Z3639⟩,⟨Z624,Z1514,(R (R Z2670 u36 36) u51 51),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨(R u82 Z1115 82),Z2103,Z3323,Z4067⟩⟩,⟨⟨Z455,Z1406,Z2362,Z3730⟩,⟨Z656,Z1547,(R u55 Z2716 55),Z3931⟩,⟨(R u82 Z914 82),(R Z1903 u97 97),Z2977,Z4012⟩,⟨Z1212,(R u98 Z2148 98),Z3452,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1283,Z2227,Z3540⟩,⟨Z541,Z1443,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3799⟩,⟨Z723,(R u95 Z1638 95),Z2789,Z3954⟩,⟨(R u82 Z1007 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3087,Z4034⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1329 82),Z2320,Z3596⟩,⟨Z565,(R Z1498 u125 125),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨Z807,Z1777,(R u55 (R u40 Z2862 40) 55),Z3972⟩,⟨Z1070,Z2077,Z3220,Z4053⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4163,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1381,Z2342,Z3651⟩,⟨Z631,Z1520,(R u115 Z2681 115),Z3918⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,Z2947,Z3993⟩,⟨Z1129,(R Z2114 u97 97),Z3328,Z4071⟩⟩,⟨⟨Z491,Z1413,Z2367,Z3739⟩,⟨Z663,(R u127 (R u95 Z1589 95) 127),Z2745,Z3936⟩,⟨Z934,(R u34 Z1911 34),Z2992,Z4016⟩,⟨Z1226,(R u98 Z2163 98),Z3463,Z4104⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
