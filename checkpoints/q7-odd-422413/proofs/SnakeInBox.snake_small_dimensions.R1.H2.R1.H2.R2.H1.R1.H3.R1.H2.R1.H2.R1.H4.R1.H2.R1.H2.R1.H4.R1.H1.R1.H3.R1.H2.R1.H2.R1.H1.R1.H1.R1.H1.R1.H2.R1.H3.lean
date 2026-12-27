import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2241822 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12953526425) (lf 1974385) (lf 15033983072)) (node (lf 118207768879251) (lf 14832771277) (lf 3195139) (lf 118207768879251)) (node (lf 122056529404058) (lf 999917878962176150) (lf 3506539) (lf 122056529404058)) (node (lf 128655344099466) (lf 1826975) (lf 117658348077086) (lf 128655344099466))) (node (node (lf 1006739467) (lf 68723839311931) (lf 134156727894194) (lf 126458467762266)) (node (lf 7896026202252887867526) (lf 15101206733) (lf 3408159) (lf 7896026202252887867526)) (node (lf 53328528777241) (lf 123709622493337) (lf 3416479) (lf 53328528777241)) (node (lf 62126769446929) (lf 133056612294850) (lf 12215238710) (lf 62126769446929))) (node (node (lf 44531361898509) (lf 106115557171377) (lf 991319) (lf 136355548954736)) (node (lf 50029859676187) (lf 63228026200147) (lf 3350935) (lf 50029859676187)) (node (lf 88521223381137) (lf 122060556427418) (lf 136349106503696) (lf 88521223381137)) (node (lf 133603213631667) (lf 136905372803273) (lf 105565330604086) (lf 133603213631667))) (node (node (lf 14161436819) (lf 1745101) (lf 136904768684216) (lf 14161436819)) (node (lf 85837127663781805736280084) (lf 7852433429) (lf 3162451) (lf 85837127663781805736280084)) (node (lf 127005875364007) (lf 139103053766813) (lf 86871887822876) (lf 127005875364007)) (node (lf 100617327796375) (lf 132507057873101) (lf 126456320278586) (lf 100617327796375)))) (node (node (node (lf 1204363) (lf 1531963) (lf 1657386792527724592) (lf 16643981379)) (node (lf 100615582834823) (lf 15906480269) (lf 3482023) (lf 100615582834823)) (node (lf 18144022470681) (lf 53332287348809) (lf 3408241) (lf 18144022470681)) (node (lf 7315234829) (lf 1585320401323032608) (lf 128653464518686) (lf 7315234829))) (node (node (lf 5033517067) (lf 106115557187741) (lf 68727597867123) (lf 126458870415456)) (node (lf 48929945346069) (lf 16174948553) (lf 3522847) (lf 48929945346069)) (node (lf 53328528744465) (lf 136904298930329) (lf 3383707) (lf 53328528744465)) (node (lf 131953275027600) (lf 1892455) (lf 1597614) (lf 131953275027600))) (node (node (lf 114910844690577) (lf 106115489988768) (lf 942135) (lf 138555109113976)) (node (lf 87421711769739) (lf 133605361361107) (lf 3473729) (lf 87421711769739)) (node (lf 123708011454621) (lf 68725987057755) (lf 11678187544) (lf 123708011454621)) (node (lf 1548467) (lf 59930564976683) (lf 119858981978166) (lf 1548467))) (node (node (lf 10537345173) (lf 5436416009) (lf 1711436585662906428) (lf 10537345173)) (node (lf 103914654638221) (lf 14295916693) (lf 3490139) (lf 103914654638221)) (node (lf 126456052375686) (lf 139103322218653) (lf 105563585773596) (lf 126456052375686)) (node (lf 100617260679318) (lf 138554371817676) (lf 12885450816) (lf 100617260679318)))) (node (node (node (lf 1543626759) (lf 1414162721943142426) (lf 132507057660081) (lf 14362124374)) (node (lf 118208171532435) (lf 15973728464) (lf 3178773) (lf 118208171532435)) (node (lf 18144022437905) (lf 53332287332377) (lf 3309941) (lf 18144022437905)) (node (lf 130853696299178) (lf 1013431976714764448) (lf 138549069316126) (lf 130853696299178))) (node (node (lf 93468824273035) (lf 12953559197) (lf 16712114419) (lf 138553498501216)) (node (lf 101715631349911) (lf 16174948497) (lf 3326245) (lf 101715631349911)) (node (lf 106113677910173) (lf 50033349713947) (lf 11678122000) (lf 106113677910173)) (node (lf 63225878470707) (lf 130857454854310) (lf 1425509) (lf 63225878470707))) (node (node (lf 5570224147) (lf 811075) (lf 13798705061769037660214) (lf 5570224147)) (node (lf 120407060603019) (lf 8929188018558074372242) (lf 3178821) (lf 120407060603019)) (node (lf 8265006124671624773784) (lf 53332555767837) (lf 13087473688) (lf 8265006124671624773784)) (node (lf 2007225) (lf 130307900334251) (lf 131953610063926) (lf 2007225))) (node (node (lf 30238650343447) (lf 15638143177) (lf 139104597410012) (lf 30238650343447)) (node (lf 8117414157133615890572) (lf 16443482325) (lf 3408225) (lf 8117414157133615890572)) (node (lf 7046897705) (lf 15101321435) (lf 126454307012636) (lf 7046897705)) (node (lf 66524816023607) (lf 1974511) (lf 12885729344) (lf 66524816023607)))) (node (node (node (lf 40134926082057) (lf 102816283967642) (lf 1085498367650955440) (lf 133055269191766)) (node (lf 118209782210711) (lf 62128917192781) (lf 3391773) (lf 118209782210711)) (node (lf 53328528793617) (lf 123709622509721) (lf 3187075) (lf 53328528793617)) (node (lf 35737416605713) (lf 106994141352965631956762658) (lf 14362001443) (lf 35737416605713))) (node (node (lf 112160656171146) (lf 1581121) (lf 16980582645) (lf 133056342933606)) (node (lf 7969822186296669536392) (lf 132506252353737) (lf 3359035) (lf 7969822186296669536392)) (node (lf 123705863954585) (lf 121510733439131) (lf 119856431841296) (lf 123705863954585)) (node (lf 16308953267) (lf 108807751456828358694338600) (lf 16241770610) (lf 16308953267))) (node (node (lf 12013723795) (lf 11953940565911115726914) (lf 8120901689) (lf 12013723795)) (node (lf 120407194820747) (lf 7852433491) (lf 3342661) (lf 120407194820747)) (node (lf 811043) (lf 139103322218715) (lf 131951596797976) (lf 811043)) (node (lf 1499191) (lf 1941613) (lf 105565599039546) (lf 1499191))) (node (node (lf 30238650327047) (lf 5436448843) (lf 1958111) (lf 30238650327047)) (node (lf 1288047087694561294) (lf 5839151127) (lf 3539297) (lf 1288047087694561294)) (node (lf 129205167055019) (lf 1827035) (lf 11678236702) (lf 129205167055019)) (node (lf 16711622839) (lf 16040943791) (lf 133053792796736) (lf 16711622839))))) (node (node (node (node (lf 1138823) (lf 16711688377) (lf 62129722499121) (lf 15435874371)) (node (lf 87421443301511) (lf 15906513101) (lf 3326211) (lf 87421443301511)) (node (lf 122056529404054) (lf 122060287959190) (lf 3539307) (lf 122056529404054)) (node (lf 4094042157) (lf 1843297) (lf 119857371365406) (lf 4094042157))) (node (node (lf 1812062219) (lf 68723570860061) (lf 134156727763122) (lf 133055537627226)) (node (lf 7896026205551489900678) (lf 16174948557) (lf 3440927) (lf 7896026205551489900678)) (node (lf 35736342732817) (lf 136903762026649) (lf 3473789) (lf 35736342732817)) (node (lf 106114751783057) (lf 827491) (lf 12483674170) (lf 106114751783057))) (node (node (lf 114910844559501) (lf 106115557105825) (lf 991287) (lf 138554572243056)) (node (lf 50031738724379) (lf 63228026216531) (lf 3375425) (lf 50031738724379)) (node (lf 106113677893785) (lf 1810525) (lf 138548129792016) (lf 106113677893785)) (node (lf 133603213598867) (lf 131957033582792) (lf 12214362166) (lf 133603213598867))) (node (node (lf 1220629) (lf 116561924391106) (lf 2072701) (lf 1220629)) (node (lf 85837127663781805736280076) (lf 14564368595) (lf 3293529) (lf 85837127663781805736280076)) (node (lf 127005338427527) (lf 139103322218709) (lf 11678220316) (lf 127005338427527)) (node (lf 101167352135846) (lf 139104127639757) (lf 133053390143546) (lf 101167352135846)))) (node (node (node (lf 1597579) (lf 1414163272303001642) (lf 1657386792259289136) (lf 16913031292)) (node (lf 118207768879239) (lf 15973728464) (lf 3514795) (lf 118207768879239)) (node (lf 18144022470673) (lf 66526963769431) (lf 3457393) (lf 18144022470673)) (node (lf 97318524510375) (lf 1585320401054597152) (lf 131951999451166) (lf 97318524510375))) (node (node (lf 10403029131) (lf 12685107357) (lf 13724918087124272316500) (lf 131956428636256)) (node (lf 84628054252200188107210760) (lf 14027399313) (lf 3178789) (lf 84628054252200188107210760)) (node (lf 53330676293657) (lf 136903761928345) (lf 83572547584016) (lf 53330676293657)) (node (lf 131954281685136) (lf 128108608643239) (lf 14362722390) (lf 131954281685136))) (node (node (lf 936845489248239752) (lf 106115221553312) (lf 843863) (lf 936845489248239752)) (node (lf 102815008792731) (lf 133605361377491) (lf 3506497) (lf 102815008792731)) (node (lf 123705863905425) (lf 53332555816989) (lf 100065759117336) (lf 123705863905425)) (node (lf 1466517) (lf 1630362445917470794) (lf 123157516910646) (lf 1466517))) (node (node (lf 1237015) (lf 7047159881) (lf 1711436585126035516) (lf 1237015)) (node (lf 6936696433977169445004) (lf 14832836821) (lf 3539291) (lf 6936696433977169445004)) (node (lf 3288670247) (lf 139103053717661) (lf 117658213859356) (lf 3288670247)) (node (lf 1515577) (lf 138554573168844) (lf 13087801408) (lf 1515577)))) (node (node (node (lf 10134560903) (lf 103366643826858) (lf 1085498367919587536) (lf 126458199326806)) (node (lf 118209782145171) (lf 15973728464) (lf 3375385) (lf 118209782145171)) (node (lf 35736342749209) (lf 66526963769369) (lf 3342709) (lf 35736342749209)) (node (lf 130853696299174) (lf 1013431976714698912) (lf 1425443) (lf 130853696299174))) (node (node (lf 42333143965709) (lf 16980123837) (lf 16980549875) (lf 15435874405)) (node (lf 119307817394327) (lf 132506252353741) (lf 3326259) (lf 119307817394327)) (node (lf 123705863954589) (lf 1558296054712647706) (lf 100065222246416) (lf 123705863954589)) (node (lf 11289920813158002606098) (lf 130857387704486) (lf 15436464230) (lf 11289920813158002606098))) (node (node (lf 5570453523) (lf 1728707) (lf 2039929) (lf 5570453523)) (node (lf 102815008776339) (lf 8929206034056095482002) (lf 3195205) (lf 102815008776339)) (node (lf 8265006124671624773776) (lf 68725987057741) (lf 117657945423896) (lf 8265006124671624773776)) (node (lf 1548437) (lf 130857723322594) (lf 133053121708086) (lf 1548437))) (node (node (lf 47830836387863) (lf 14564270217) (lf 139104597409980) (lf 47830836387863)) (node (lf 1302559) (lf 1761367) (lf 3473761) (lf 1302559)) (node (lf 1400875) (lf 1843423) (lf 133051376877596) (lf 1400875)) (node (lf 66524816023577) (lf 16175194287) (lf 126456722931776) (lf 66524816023577)))) (node (node (node (lf 110511187435657) (lf 1548349) (lf 1990771) (lf 136353804124246)) (node (lf 118209782145159) (lf 62128917192777) (lf 3490077) (lf 118209782145159)) (node (lf 53330676293663) (lf 136903762043081) (lf 3219847) (lf 53330676293663)) (node (lf 62126769446957) (lf 133606435250403) (lf 15435874339) (lf 62126769446957))) (node (node (lf 17043571204107) (lf 1441187618913452064) (lf 16712114389) (lf 136354877866086)) (node (lf 7969822190145161560200) (lf 132505178546321) (lf 3391803) (lf 7969822190145161560200)) (node (lf 106113677910161) (lf 122610245066907) (lf 123154966773776) (lf 106113677910161)) (node (lf 12550824083) (lf 136905372803303) (lf 16644423800) (lf 12550824083))) (node (node (lf 14161207443) (lf 1679555) (lf 136905574121688) (lf 14161207443)) (node (lf 8043492070650799079562) (lf 5704933397) (lf 3162443) (lf 8043492070650799079562)) (node (lf 1315106069726691362) (lf 123709890977949) (lf 133051108442136) (lf 1315106069726691362)) (node (lf 3825655831) (lf 68727060930667) (lf 117660227125306) (lf 3825655831))) (node (node (lf 47832447049751) (lf 7315529805) (lf 1949918) (lf 47832447049751)) (node (lf 122606352326807) (lf 122610110882003) (lf 3342691) (lf 122606352326807)) (node (lf 129204361715851) (lf 14967070879) (lf 100066161770526) (lf 129204361715851)) (node (lf 106115288719513) (lf 1958119) (lf 136352327729216) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 16711622809) (lf 1657386792527921232) (lf 15436636262)) (node (lf 100615985504407) (lf 15906611405) (lf 3350935) (lf 100615985504407)) (node (lf 122056462254230) (lf 122060220809366) (lf 3285391) (lf 122056462254230)) (node (lf 3288702989) (lf 1585320401323098192) (lf 123155906297886) (lf 3288702989))) (node (node (lf 2885804043) (lf 68723839311901) (lf 133605831098546) (lf 136354072559706)) (node (lf 7896026205551422750854) (lf 14027432081) (lf 3473695) (lf 7896026205551422750854)) (node (lf 53328528777233) (lf 136904298930377) (lf 3506557) (lf 53328528777233)) (node (lf 132504104607919) (lf 860261) (lf 12886327360) (lf 132504104607919))) (node (node (lf 97317584773257) (lf 106115490054320) (lf 942183) (lf 136355683172466)) (node (lf 50031738740763) (lf 102158438002440724053245970) (lf 3408193) (lf 50031738740763)) (node (lf 106113677893777) (lf 53332555817045) (lf 85772107743256) (lf 106113677893777)) (node (lf 1089973376620322962) (lf 136355549880520) (lf 13087719478) (lf 1089973376620322962))) (node (node (lf 1243039678521843730) (lf 1646665) (lf 1711436585663037532) (lf 1243039678521843730)) (node (lf 103914654638235) (lf 14832804051) (lf 3359067) (lf 103914654638235)) (node (lf 127005875298439) (lf 139103322218701) (lf 100066027552796) (lf 127005875298439)) (node (lf 101167352135830) (lf 139104396091597) (lf 136351925076026) (lf 101167352135830)))) (node (node (node (lf 1597587) (lf 1414163272303001626) (lf 132507057856721) (lf 119861129461846)) (node (lf 118209782161559) (lf 1818832) (lf 3547567) (lf 118209782161559)) (node (lf 35736342749213) (lf 53332287348761) (lf 3506545) (lf 35736342749213)) (node (lf 131403519221927) (lf 123710025212065) (lf 133051511095326) (lf 131403519221927))) (node (node (lf 11476770955) (lf 16980091067) (lf 139104933028083) (lf 133055940280416)) (node (lf 84628054252200188107194376) (lf 16175079633) (lf 3260709) (lf 84628054252200188107194376)) (node (lf 53330676293649) (lf 8265118743802991411352) (lf 85771570872336) (lf 53330676293649)) (node (lf 1466419) (lf 130857454854370) (lf 14631157850) (lf 1466419))) (node (node (lf 936845490254913672) (lf 614467) (lf 843831) (lf 936845490254913672)) (node (lf 102814874558611) (lf 120410953375891) (lf 3522881) (lf 102814874558611)) (node (lf 123708011454617) (lf 68725718605853) (lf 102264782405656) (lf 123708011454617)) (node (lf 2007219) (lf 1630362445917470762) (lf 126456051843126) (lf 2007219))) (node (node (lf 17044108140563) (lf 14564335817) (lf 139104664527069) (lf 17044108140563)) (node (lf 8117414157133615939732) (lf 16443449557) (lf 3318163) (lf 8117414157133615939732)) (node (lf 3825606697) (lf 139103053652125) (lf 119857237147676) (lf 3825606697)) (node (lf 35737953558569) (lf 16175194347) (lf 117660629778496) (lf 35737953558569)))) (node (node (node (lf 11208302727) (lf 103366643826842) (lf 1085498367919587504) (lf 128657222615126)) (node (lf 100615985488007) (lf 1949918) (lf 3424537) (lf 100615985488007)) (node (lf 53328528793625) (lf 103972048106303450790821912) (lf 3277175) (lf 53328528793625)) (node (lf 130853629149350) (lf 1013431976446263456) (lf 12214255651) (lf 130853629149350))) (node (node (lf 86321394720907) (lf 139101174472861) (lf 16443662549) (lf 16643981413)) (node (lf 6789122479188201341064) (lf 123709085556881) (lf 3359031) (lf 6789122479188201341064)) (node (lf 88521357598865) (lf 1558296054712582170) (lf 105562780467216) (lf 88521357598865)) (node (lf 12550856883) (lf 1908841) (lf 15704899690) (lf 12550856883))) (node (node (lf 10134659219) (lf 1859779) (lf 8121131097) (lf 10134659219)) (node (lf 120407194820755) (lf 1744981) (lf 3260741) (lf 120407194820755)) (node (lf 8265006124671624741008) (lf 53332555702301) (lf 119856968712216) (lf 8265006124671624741008)) (node (lf 2007229) (lf 130857723322538) (lf 136351656640566) (lf 2007229))) (node (node (lf 47832447000599) (lf 15638012041) (lf 139104597278908) (lf 47832447000599)) (node (lf 1288047087694594070) (lf 5973401683) (lf 3490145) (lf 1288047087694594070)) (node (lf 58827831861259) (lf 15101321375) (lf 136349911810076) (lf 58827831861259)) (node (lf 12953526455) (lf 16040943847) (lf 128655746220096) (lf 12953526455)))) (node (node (node (lf 109960827576454) (lf 35738222026797) (lf 64329148424243) (lf 138552827412566)) (node (lf 7895918115861830975622) (lf 62128917192721) (lf 3522845) (lf 7895918115861830975622)) (node (lf 18143888220177) (lf 136903762043033) (lf 3375485) (lf 18143888220177)) (node (lf 35737416572945) (lf 128658297348290) (lf 16241279011) (lf 35737416572945))) (node (node (lf 17043571204103) (lf 1441187618913386528) (lf 991347) (lf 138553901154406)) (node (lf 1269787) (lf 8855446076609772716176) (lf 3506491) (lf 1269787)) (node (lf 123705863954577) (lf 122060556427474) (lf 126453501706256) (lf 123705863954577)) (node (lf 16308986035) (lf 132506789404873) (lf 16912859260) (lf 16308986035))) (node (node (lf 12013756563) (lf 1679561) (lf 136905574121656) (lf 12013756563)) (node (lf 8043618172539877081226) (lf 7852466261) (lf 3342667) (lf 8043618172539877081226)) (node (lf 1368103) (lf 139103053766869) (lf 136349643374616) (lf 1368103)) (node (lf 3691405335) (lf 68727060930637) (lf 119859250413626) (lf 3691405335))) (node (node (lf 87421443301523) (lf 5436448781) (lf 3162371) (lf 87421443301523)) (node (lf 87971601793174) (lf 122610110881943) (lf 3342697) (lf 87971601793174)) (node (lf 102266259726474) (lf 1827031) (lf 105563719991326) (lf 102266259726474)) (node (lf 136902151184567) (lf 16040911023) (lf 14362001475) (lf 136902151184567))))) (node (node (node (node (lf 1597575) (lf 136902151184537) (lf 1657386792527921200) (lf 16241942642)) (node (lf 118208171548823) (lf 14832738445) (lf 3449251) (lf 118208171548823)) (node (lf 1318945) (lf 1777753) (lf 3375473) (lf 1318945)) (node (lf 7315365933) (lf 1585320401323098144) (lf 126454441230366) (lf 7315365933))) (node (node (lf 5033287691) (lf 12953559227) (lf 2007157) (lf 138553095848026)) (node (lf 1253401) (lf 15101206729) (lf 3490079) (lf 1253401)) (node (lf 53330676293661) (lf 123709622395033) (lf 3539325) (lf 53330676293661)) (node (lf 132503030849681) (lf 958565) (lf 1425475) (lf 132503030849681))) (node (node (lf 114910844559497) (lf 106115490054304) (lf 942167) (lf 138554706460786)) (node (lf 87421711769747) (lf 133605092925651) (lf 3440961) (lf 87421711769747)) (node (lf 123705863938193) (lf 53332555817037) (lf 86871619387416) (lf 123705863938193)) (node (lf 1515699) (lf 1925227) (lf 117659958689846) (lf 1515699))) (node (node (lf 10537312403) (lf 5973352521) (lf 1711436585663037500) (lf 10537312403)) (node (lf 121506840682645) (lf 16443416787) (lf 3391835) (lf 121506840682645)) (node (lf 100067236438150) (lf 123709890863261) (lf 102265050841116) (lf 100067236438150)) (node (lf 101167352037526) (lf 131957302051020) (lf 138550948364346) (lf 101167352037526)))) (node (node (node (lf 106662426919046) (lf 1414163272302936090) (lf 132507057856689) (lf 123159664394326)) (node (lf 100615985488019) (lf 1949904) (lf 3211535) (lf 100615985488019)) (node (lf 53328528793629) (lf 66526426882073) (lf 3277173) (lf 53328528793629)) (node (lf 1071953480082866342) (lf 1013431976714764496) (lf 136350046027806) (lf 1071953480082866342))) (node (node (lf 11476885643) (lf 139100906021021) (lf 136905641320661) (lf 136354475212896)) (node (lf 88520954929301) (lf 15101206673) (lf 3309861) (lf 88520954929301)) (node (lf 88521357631633) (lf 1794139) (lf 86871082516496) (lf 88521357631633)) (node (lf 32439284424723) (lf 1071984270166999206) (lf 15033811040) (lf 32439284424723))) (node (node (lf 1543675923) (lf 680003) (lf 712759) (lf 1543675923)) (node (lf 102814874558603) (lf 8043744303020015894674) (lf 3547567) (lf 102814874558603)) (node (lf 8264866511433774596240) (lf 68725987057749) (lf 105563317338136) (lf 8264866511433774596240)) (node (lf 1548473) (lf 1630361895557480490) (lf 128655075131446) (lf 1548473))) (node (node (lf 17044108140551) (lf 15638077641) (lf 139104127525053) (lf 17044108140551)) (node (lf 8117414155484147122316) (lf 14564368533) (lf 3375457) (lf 8117414155484147122316)) (node (lf 7046832169) (lf 8265136760400524181660) (lf 123155772080156) (lf 7046832169)) (node (lf 35737953558553) (lf 16175194343) (lf 123158187999296) (lf 35737953558553)))) (node (node (node (lf 11208417415) (lf 103366643761306) (lf 1085498367919390896) (lf 131955757547606)) (node (lf 118208171532423) (lf 1712209) (lf 3375389) (lf 118208171532423)) (node (lf 35736342749201) (lf 136903762043093) (lf 3449251) (lf 35736342749201)) (node (lf 1450033) (lf 1859683) (lf 12885426211) (lf 1450033))) (node (node (lf 112159850864778) (lf 16980091037) (lf 139104933028053) (lf 131956831289446)) (node (lf 7969822190145161576596) (lf 132505178579089) (lf 3424567) (lf 7969822190145161576596)) (node (lf 106113677910169) (lf 122610379350227) (lf 117657408552976) (lf 106113677910169)) (node (lf 12282388627) (lf 62129454243913) (lf 16107552880) (lf 12282388627))) (node (node (lf 10403111059) (lf 696393) (lf 8121131065) (lf 10403111059)) (node (lf 102815008776331) (lf 5973385299) (lf 3293509) (lf 102815008776331)) (node (lf 417827) (lf 68725987057693) (lf 123155503644696) (lf 417827)) (node (lf 1098981675520901268) (lf 130857656139946) (lf 138550679928886) (lf 1098981675520901268))) (node (node (lf 30238650327059) (lf 12175256454401242972170) (lf 139104060407996) (lf 30238650327059)) (node (lf 1288047087694594062) (lf 5973401623) (lf 3514795) (lf 1288047087694594062)) (node (lf 102816082649227) (lf 14967070935) (lf 138548935098396) (lf 102816082649227)) (node (lf 12416639129) (lf 1958123) (lf 131954281152576) (lf 12416639129)))) (node (node (node (lf 109961364447366) (lf 35738222026781) (lf 134156727894226) (lf 123159932829786)) (node (lf 7896026205551489900690) (lf 12396716465226405969936) (lf 3359007) (lf 7896026205551489900690)) (node (lf 35736342732825) (lf 136904298930389) (lf 3391869) (lf 35736342732825)) (node (lf 62126769446953) (lf 133056343859394) (lf 16643981347) (lf 62126769446953))) (node (node (lf 1215980696489771014) (lf 1441187618644951072) (lf 991335) (lf 133057014022256)) (node (lf 32437673631771) (lf 1728595) (lf 3522875) (lf 32437673631771)) (node (lf 123708011454623) (lf 999920078253867162) (lf 133050571571216) (lf 123708011454623)) (node (lf 16308920467) (lf 136904835915977) (lf 102266795671606) (lf 16308920467))) (node (node (lf 14161240211) (lf 1745097) (lf 136905573990584) (lf 14161240211)) (node (lf 1286173) (lf 5973385237) (lf 3211601) (lf 1286173)) (node (lf 100617059360903) (lf 139103053766861) (lf 138548666662936) (lf 100617059360903)) (node (lf 11437233557518980268054) (lf 139104396091627) (lf 123157785346106) (lf 11437233557518980268054))) (node (node (lf 100615582834835) (lf 7315496973) (lf 3187075) (lf 100615582834835)) (node (lf 999887088878043286) (lf 122609976631447) (lf 3359083) (lf 999887088878043286)) (node (lf 128654538793098) (lf 14967038111) (lf 13087522846) (lf 128654538793098)) (node (lf 136901614297241) (lf 1958063) (lf 14362894422) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c24fc529093d 0x14a4261464b81ea 0x193e15282908c9b 0xeb2266c48d0999) (w 0x46c1c546518736 0x195624f84ee8ca7 0x14f225cc5290971 0x79231bc637053a)) (q (w 0xb2c19e465783d6 0xa9415582628cb3 0x12a624684a88557 0x85a32dc1790329) (w 0x57c0f3465d82e6 0xe6c1e9465f8112 0x198e04181028cc3 0x199621f84410c25))) (q (q (w 0x199431d844b0c35 0x19a606280f68ccf 0x19ae2dd84410b55 0x19b6220844f0ba9) (w 0x19b430d84430b8d 0x46c08b853a8cdf 0x19ce0e1800e8ce3 0x41233ac2af0525)) (q (w 0x5400f46778132 0x19ee25c84c28cf3 0xeba33ec3710681 0x148427843af82c2) (w 0x21c07f467f8a3e 0x3a340c5790b56 0x13dc27a46838bfe 0xe24343c4cb0d0b)))) (q (q (q (w 0x121e24384b68d13 0x131225bc6550711 0x1392345c51f0a42 0x1a3627784e58a52) (w 0x12ea347c48b0979 0x1a4625084bb8a42 0x8f2347c68f09d1 0x17ac00746898d12)) (q (w 0x1a56300800e8d27 0xd941b182a704c5 0xe4a34bc391072a 0x98c1b286998542) (w 0xdcc34b83270642 0xd941b182628d2f 0xd96150826286c7 0x83225ac5290969))) (q (q (w 0x1104324469b835a 0x113c2e0469d8c3a 0x113c2c0469f8bda 0x7c430d46a18af6) (w 0x175a351c5ed0b8e 0x5840f445d7889e 0xd7e1af82628d4b 0x129a28fc5210a3d)) (q (w 0x1104317448b8916 0x11042f244a78c1e 0x11042c746a78bb6 0xca433746a98b02) (w 0x121425843198632 0x96426c848582b6 0x34c03e80fe8963 0x1ab6216845e8d57))))) (q (q (q (q (w 0x84a357c43108bd 0x8f2358c215005e 0x94c18246b38d0e 0x1ad61c08104860b) (w 0x1ade2f684470bf1 0x91235cc3ff08f5 0x10b421046bb834a 0x1afe1b9847a8d7b)) (q (w 0x190a360c52109cd 0x184a321c5bd034a 0x78a361c6170776 0xec2362c1610392) (w 0x652363c16107fa 0xffc14946c982c2 0x88410f85768d97 0x1b3e12a83b28d9b))) (q (q (w 0x3a368c5a9001d 0x111430c4305860a 0x122428546d38896 0x16ac18585ba8dab) (w 0x18c41a6861e8daf 0xa0c1f546d98ade 0x97c13082bc8db7 0x14a629484fe8dbb)) (q (w 0x8ea27fc64d09fd 0x244007464d8d16 0xa8c1f44091812e 0x85236fc419082a) (w 0x11f2370c1c7039e 0x425586e38a32 0x9cc00e46e582b6 0x11fc23e80008dcf)))) (q (q (q (w 0x11fe28f850888fb 0x83a284c42708cd 0xaa4131467b8cf6 0x123624684be8553) (w 0x652244c4890991 0x122428544bf82e6 0x142e1ef84708913 0x13821aec35d06bd)) (q (w 0x136a1afc4d10a32 0x96413b84d10a32 0xe3e156838e89b7 0x11aa270c1970325) (w 0xfdc14a451987b6 0x1bae1ed84088dd3 0xa2a376c3fb0529 0xa9c1b246ef87f6))) (q (q (w 0x116c0e88460854f 0xed4213845a86cb 0x1bce1e1845a8de3 0xa3237ac17b0329) (w 0xab414546f7855e 0x1bee153828c8df3 0x1bf612581cf0491 0x1b8c26846ff8352)) (q (w 0x91a268c2590002 0xe72371c1c70392 0x98a380c3fd07f2 0x7040f447038572) (w 0x1c1e1ff85aa8e0b 0x15aa384c48d0419 0x402385c60d0186 0x1acc1c3413d827a)))))) (q (q (q (q (q (w 0x1c3614e838a8d67 0x792286c4f70a19 0x1c3e0e08215039e 0x1aaa388c2f1083d) (w 0xa2a355c3750272 0x19541c3471387ee 0x1cc07a471581ea 0x1c660e084248e2f)) (q (w 0x128238dc1b703c9 0x1a4407b471d8a42 0x1c7e1108117041a 0xec2390c1610765) (w 0xe6c20f472384de 0x1c9e0e7845e8e4b 0xf2a394c2250475 0xeec20c43cb87b6))) (q (q (w 0x31407a472b88f2 0x1cbe0a182468e5b 0x1cb4273c71d09cd 0x98a38ec0c5066a) (w 0x1c0a190c3270642 0x75410942b38566 0x19541c54703839a 0x1cce05f80f48e63)) (q (w 0xe1a39ac3490669 0x40a346c3330d1a 0x143427a4737826a 0x14360e0842089eb) (w 0xede1db829b0809 0x1ce61cd8435083d 0x3d239dc1c708bd 0x3242b147318e62)))) (q (q (q (w 0x1cf608a81210af2 0x152239fc235048d 0xde42d64741822a 0x1d1611785628e87) (w 0x16ac3a3c44b0b65 0x1d2e0dc84228e93 0x16aa3a6c43f0b65 0x16cc1be874f8896)) (q (w 0x136626c82588ea3 0x11aa39cc7390ea1 0x1ce4374468b8d16 0x195632a80f48e73) (w 0x91a3a8c2230419 0x41c1c94753829a 0x98c14187128eab 0xa3a3abc5a90e72))) (q (q (w 0x1d66141828f88f2 0x1d5c2d4873904c6 0x1d5e1f6847a8e73 0x16ec17d84310de5) (w 0x1ce4225843f0b56 0x1d3a3adc6e90b66 0xf843a7c263058e 0x16cc39c85a90eb6)) (q (w 0x1d76101845e8eb7 0xa0e13182830ddd 0xfaa3afc05b03c9 0x1d8e167876184c2) (w 0x1d9621881b90841 0xb94393c72708e9 0xf8c216826305c6 0x1d6c2d482828ecf))))) (q (q (q (q (w 0x16a439c87670ec2 0x1841be87628507 0x1d6c1cd84310842 0x1ce43b3832f0506) (w 0xa0e14187430b52 0xe6c14183c50759 0x116a141c75b07ea 0xfd423d47438776)) (q (w 0xb9c3a1866a8ec3 0xf8413182c705c6 0x1d6c39c85a90506 0xb1e3a085788507) (w 0x16a400780910102 0x24621384688103 0xcd239cc4310e95 0x135c12c4335818a))) (q (q (w 0x107c0e6842489af 0x1d2e3a685ba8e83 0x31406087450b45 0xd7e1af82588e8b) (w 0x40a274c4f709d1 0xdcc1c7475b810a 0xe6c1fa83d2871f 0x79400b81e28ec7)) (q (w 0x1da61c0847a8ecf 0x1afa3b5c1fd08bd 0x9541cf476d87ee 0xb3e12982ce873f) (w 0xb4a168c25305a1 0xe0436542d384a6 0x1dc61be86ee8edf 0x9da3b9c3810d71)))) (q (q (q (w 0xe941dc424d849a 0xee61d3842a84ef 0xb120abc1570365 0x5641cc41b3849e) (w 0xb161b986f682b3 0x40a1ccc3ff0c9d 0xdd409e442b8702 0x193e1b986f8827b)) (q (w 0xa2a120c2410d89 0x444396428b86e6 0x120e24180008d8b 0x56a000c4810001) (w 0x12b40ad44818956 0x56e257815a8957 0x962256c4d304b1 0x1454228425989aa))) (q (q (w 0x1266290849888a3 0x126a24ac5170929 0x133c24e449b89ee 0x628d8000893b) (w 0x12aa256c51b0959 0x141412c44ab8a0a 0x12be27684e284b3 0x12ca267c4ed09ad)) (q (w 0x130424144b38982 0xe8c12881588907 0x94612a839c82b3 0x1bd21d1c255001d) (w 0x15fc00744c187f2 0x1356302800e89a7 0x1d2a26bc607001d 0x16a41ce841f085e))))))) (q (q (q (q (q (q (w 0x16a43a744e38eda 0x16a413184e30b66 0x13b625d820c89c7 0x1c5a27bc0c30ea1) (w 0xd0c1c94505818a 0x138c150828c8a2b 0x138e1f8847a8543 0x12820bfc02f02fd)) (q (w 0xb9438844ed89da 0x108417384248a2f 0xa861b982a08a37 0xa821f4c3e90825) (w 0x10bc3a142a18dda 0xa861b982a08a43 0xb3a345c68b0479 0x18416746f780b6))) (q (q (w 0xad40a383928df3 0x11fc233414786ce 0xd9e1008246856b 0x195a1c9c2bf0845) (w 0x65c3454657835a 0xeec209841907b2 0x1c4608085788d17 0xcca3a5c3730dd9)) (q (w 0xfac1e9474f89ce 0x11ec1fd874c8ea3 0x1db637685b28e9b 0x1c9a3bac1cf08e9) (w 0x11142d94777886e 0x11ec15085b907f6 0x10dc23842a186e6 0x3041a683328ef3)))) (q (q (q (w 0x1df60ea84768ef7 0x6ca3bfc1270d65 0x21c18041b386be 0xdb4131408786fe) (w 0x4ac2a4430186d6 0xdae0e6821486bf 0x2f41b6c2bf0665 0x21e2bc8681010e)) (q (w 0x1052340c2350b49 0x194220ac41704de 0x19742d1465187ea 0x1e0604683028cbb) (w 0x91a3c1c4330841 0x41c09385a50466 0xf4e1f083d28f0b 0xd0416680d10da1))) (q (q (w 0x1522068c377067a 0x4843c285a50402 0x22c16342cd824e 0x1962040c081012e) (w 0x121427e408b86ee 0x11a433f8386812f 0x8ec3438386858f 0xa0c12e83ea867b)) (q (w 0x1dfa1a0c3f50cc2 0x12dc07a4659843e 0x19fe0678216896f 0x1012343c05d03c9) (w 0xef41f443dd87ba 0x78a1f4c25d07de 0x1d3c07a477f8382 0x1e1624285128e9f))))) (q (q (q (q (w 0x11a40f5842708b9 0x13c4266851f0476 0x1a2c14b838909f2 0x41c388468b8776) (w 0x1e1e0fe82448e23 0x79a097c12f0201 0x98a3c4c1e9038e 0x98a18bc31b062e)) (q (w 0x1cba3c5c32b0646 0x92a3c6c2070462 0x88411e478f840e 0x10e40fc845c8f23) (w 0x119437884048f27 0x13c428f84f30daa 0x1e560fc845e8de3 0x1e5e11581b50429))) (q (q (w 0xa821afc35f0b49 0x88435942a184be 0x1e5621887948f33 0x1d22326c64d08d1) (w 0x1d26138831b0ca2 0xfa23cdc2210d15 0x8dc2b143e984da 0x1e761a1834b08ea)) (q (w 0x9da3cfc4f50711 0x3d212bc3b904ae 0x70410a47a180e2 0x10c40de84228f47) (w 0x80c102835e8f4b 0x107c37c842086bf 0x1e9e22385aa8df3 0x40a1d6c3fb0759)))) (q (q (q (w 0x15e4388873d0102 0x1db2040c107022a 0x12c2388c5b9088a 0x10ec22f416b82d6) (w 0x1cf617287768963 0x117a1afc35f08bd 0xa5c146476d840a 0xd743bc82628eef)) (q (w 0x1ea61fb83d28ef3 0x1eae0cd819f0909 0x1d8a3d6c6810ac5 0xd042d942838506) (w 0x144c12b43418896 0x5bc0c1848509fa 0x1dc20b7c4050812 0x16c41d4816f052e))) (q (q (w 0x13cc36a841b0b26 0x13c428f846508d6 0x19dc2bc418387b6 0x1a3405e8257818a) (w 0xb2c0e085ad0b46 0x107c21085a1057e 0x60c2d9839d089a 0x147c23284270b52)) (q (w 0x60e2da83db09e2 0x16cc0b782970ddd 0x16c40c185ab0896 0x13cc36a841b0b26) (w 0x13c428f846b08ca 0x60e2de85b507b6 0x21a242c1fd048d 0x1524199831d018a)))))) (q (q (q (q (q (w 0x70404085ad0b46 0x16ac2d082bf0596 0x112c226841f0842 0x41c37685b3073a) (w 0x147c23284270306 0x16a427784f109ca 0x16f42da83db0b76 0x133c28883b8810f)) (q (w 0x152418e87808307 0x1ddc1c244fd8102 0x1c442d786e9010e 0x95c2d140878b6e) (w 0x113405e85a10382 0xafc16585ad0666 0x16cc1ce841f0842 0x16a427784e50dda))) (q (q (w 0x16ec04386e9085a 0xc741af42578e22 0x95c1c380810a92 0x1c442dd8087085a) (w 0x1bb43a340818b5e 0x2063a680810b56 0x11940b782990305 0xd042da83db08d6)) (q (w 0x106c2c985a70b62 0x13cc36a85bd0b6e 0xee2043c4f10a3e 0xb740c142578f0a) (w 0xedc23282990597 0xfdc2da83db0de2 0x16ec18385a70b62 0x13c428f84f30daa)))) (q (q (q (w 0x16f42db841b08f6 0x1c4404086ed0b66 0xb2c23242dd8b5e 0x13f43bb83888597) (w 0x113422585a10b56 0x1bb416e85b30b76 0x9bc14642dd8b5e 0x10b422d86ed0de6)) (q (w 0xc1c38885bb05ba 0x1e042d042dd8102 0x1b5c18985490886 0x20416e830708a6) (w 0x1a2c2d240818b5e 0xa8e15182a885bb 0xaa622787950b41 0x2021afc4310e85))) (q (q (w 0x1e9c2dc408189c6 0xede040838586fa 0xd061be83410b55 0x2f4062865d0799) (w 0xb6437c868d072e 0x5bc14d808705aa 0x11ac232821b084e 0x112c29486d50a3e)) (q (w 0xe1c27784f309e2 0x16b42d585930b62 0x16f42db83db0836 0x5be18382a8810f) (w 0x114c1a085b5010e 0xe042bc837d0b56 0x21e1be866b06f2 0xaa43a482830b65))))) (q (q (q (q (w 0x5cc1e742838896 0x70438c8219072e 0x3d42d180bd0662 0x12a415f82f90e5a) (w 0x1684277852909f2 0x8a416e42a9889e 0x168c0e082150436 0x1dec05e80c50ac6)) (q (w 0x16cc2d082a90d1a 0x13bc272844b089e 0xa0c2da85bd070e 0xde42d683b7010e) (w 0xdf42d583810af2 0x5bc2d7808108f2 0x2041db837d0b56 0x21e040837d0cd6))) (q (q (w 0x4542a4810706cd 0x19aa0b7c11b0b4a 0x15242d285630f1a 0x21c08a811b021e) (w 0xe042bc837d0b5e 0xb8c39e40878102 0x16cc1cd841f0df2 0x16ac335844b085a)) (q (w 0xb560fb81e48507 0xdf41bc82830709 0x10b43b685488507 0xb7618386d7061a) (w 0xa0e0408283010d 0x1d1406287a30b45 0x113c34685a1017a 0x16d416e83870552)))) (q (q (q (w 0x15e41be85ab0506 0xe141bc85ad0702 0xa0e2d78081010e 0x46c08787ad02dd) (w 0xe042bc80870506 0xe2a040c5af0102 0x1dc414b840509ea 0xa52043c3ad076a)) (q (w 0xeec1d6428386f2 0x10f422285bb0b66 0xb761bc82928553 0x16b4198c3790dd1) (w 0xd062d780810692 0x11141ed80870b65 0x16a41a085b50742 0x21e2db85b90b5e))) (q (q (w 0xc0c1d9801701a1 0xe8422285b307f6 0x16a404383070662 0xde41ab85630686) (w 0x2042de83490b5a 0x16e43d385b90b5e 0xd041d082a8810f 0x16f42dc85a9010e)) (q (w 0x22e1a1808a810f 0x16f41a485ad010e 0xec2043c5af0102 0xde437740d182ca) (w 0xd061bc86ec8553 0x16bc2de83490b5a 0x21c2d587470102 0xe161be8710810f)))))))) (q (q (q (q (q (q (q (w 0xa521d6c37d0dd9 0xe142d543b786fa 0x1e721c2c5b9088e 0x20404383850866) (w 0x202043c5ad0b5e 0x22e04383850116 0x102a043c341010d 0xe1614e870d09ea)) (q (w 0x22c2d580870e8d 0xd2414185ac810f 0x22e2de85af0102 0x16ac2d084fd0b75) (w 0x16cc225844d087e 0x16b41bc808b07f6 0x20404385bd0692 0x1a040b7408b8b5e))) (q (q (w 0xa541c085790236 0x2042d6834b0ac6 0xa0c2d780870116 0xf3e0e8847482df) (w 0x1b4211ac235048e 0x4bc06380c90cc6 0x4ac08d85490af2 0x158c08382350b4a)) (q (w 0x1bfc2d24235859a 0xfc411a8531025a 0x41c045816f08f2 0x16bc0408343010e) (w 0x21e153828a8103 0x1bea045c6730429 0x2041b985a90542 0x5be21c845e8103)))) (q (q (q (w 0x91211ac43908e9 0x10cc23a428b8406 0xb36218845c8543 0x1d421f8c1d508b9) (w 0x30c19944658736 0x1b541da840a89c7 0x16c00744f588c2 0x58c1ce44fd802e)) (q (w 0x1e621cec1790326 0x5ec1ea45118692 0x8660bc821887ab 0x14c610781730321) (w 0xcf2244c4890dd5 0x1e420f9c31303e6 0x19622b1c2210cf6 0xd2c34645798696))) (q (q (w 0xbb4171841e8b27 0xc60bd803085db 0x108a2d0c39f07ad 0xb8c16745a38392) (w 0x16b60b481948b53 0x6522d7c1c908e9 0x4cc08045b18302 0x1bda099c3750196)) (q (w 0x8c41b345b385c6 0x16de0e182148b6b 0x91a0a3c1470641 0x9c413145bb8462) (w 0x6f421884208b7b 0x4ee09d824a8cbb 0x1582335c3fd0529 0xf0c1b24673824a))))) (q (q (q (q (w 0x19ee02c800e86cb 0x12260d084890f21 0xcfa340c16103cd 0x59c1d9433f8502) (w 0x109c15a840682cf 0xad6230845f076a 0x101e04a808f0d05 0x79c0f180950cf5)) (q (w 0x1ba6211862c8daf 0x16f60e385bd08b9 0xf0a376c1c708b9 0x46429a46ef84e2) (w 0x1bb2378c5ef0afa 0xe1a376c4210dde 0xde437c46f386ae 0xbb420f876105f6))) (q (q (w 0xf4c2de42fb8dda 0x94c17682fb07da 0x183217dc421083e 0x1cea1e9c5c9089e) (w 0x17e217dc42105f6 0x6422dec53f0346 0xe0433146ed87fe 0x57c04481e88df7)) (q (w 0x1c360e884208dff 0x84a388c39b0765 0xb94167473b839e 0x1d161fd85f28e7b) (w 0x15da39dc1c70e75 0x6523a3c3490696 0x4e4081474987fe 0x1c04210413986ea)))) (q (q (q (w 0x189418985548e9b 0x1d860af81e88ea3 0x41604c837f0209 0x1d1c2b683570c4d) (w 0x1dde14283e68ee3 0x3ac0768287006d 0x196e1fc865a850f 0x1b621c9c4270725)) (q (w 0x17c21146d98ee2 0xf6c2c445b78b6e 0x11cc3bb84748b13 0x1dde0b181928ee3) (w 0x19ec23c80170325 0xdba3c0c1e703c6 0xa041b1835d86ba 0x117a178c2f10602))) (q (q (w 0x1bbe22e836f8dde 0x8523c2c18b03c5 0x7340ea8703005e 0xf7c3be850a8f1b) (w 0x11cc17884768efb 0x1e66225858085e3 0x85401785b701b5 0x5840c9479d8426)) (q (w 0x1eb618b85a88f4f 0xef61f083bd04c5 0xef41e2825d08c9 0x146c21883bd8866) (w 0x1d8c0b381b90842 0xfd42bf800302f6 0x134a0b3c6510736 0x10840be806102c6)))))) (q (q (q (q (q (w 0xf86218865d083e 0x6f4269816302f9 0x58e20f842100c2 0xf840b184350779) (w 0xe6c1fa83b30afe 0xfd433081670ca2 0x59e1a1847682c7 0xfd41cd816307ad)) (q (w 0x16c0f2816882c7 0x1a641904169800a 0xef61b9867482fb 0xf12146c28f0519) (w 0xc3c2ab428f84de 0xc34317430f8616 0x154a1e2c30f0aba 0x186c1f0c60f0626))) (q (q (w 0x7340f143c5878a 0x10d61828682883f 0x75423d818d0489 0x11960fe81cd03c6) (w 0x11de2ad830d0c59 0x4e2269c3ff076d 0x5ec0c84139810a 0x194614480368ab7)) (q (w 0x19dc06b80d30869 0x4243d040d38132 0x19860fa8244886b 0x85410b81770cf5) (w 0x81c1148246842f 0x14bc09685848453 0xd6c33e46718ce2 0x19de03480ba8ceb)))) (q (q (q (w 0x18c0d6842703ad 0x147c070820d08d2 0x18e11184990976 0x1a2610f81270d11) (w 0xcb234cc2750175 0xe8212ec25d04c2 0x95438043a184aa 0x13f612984fc8e03)) (q (w 0x1bc2203c099080d 0x50c2da46718ce2 0xc3e18783e08b6b 0x8a21dec3ff0779) (w 0xe0409742298286 0xa4e1be8292825f 0xeca1f0c0830e6d 0x26c3b046f187f6))) (q (q (w 0x1d8612987ac8e6f 0x6ca2adc3f90ab5 0xe9c0c141b3849e 0x93e1bc87128307) (w 0xe722d6c3ff0b59 0xfbc345439d8e02 0x27c00280a28d17 0x28e0e185b6813f)) (q (w 0x7ca069c37f01a5 0x1c1ce41c38256 0xe761fe86c883e7 0x8c403380c7050d) (w 0xffc14142878012 0x1b2634283868b6f 0x792389c08f0e35 0x58437747a18392))))) (q (q (q (q (w 0x1ebe1ed83cc8f5b 0x11ea3d8c7ad03cd 0x145c37c47b386f6 0x1ed61ff86be8a2f) (w 0x1cfa127c297049d 0x25c13b473f8262 0x9de0fa8246812f 0x4c42dd47b78466)) (q (w 0x1b5c0af800e8f73 0x78a3ddc7130daf 0x1eb60dc84310f5a 0x183a343c08f0d0d) (w 0xe841d947bd888e 0xe361c6847a8f7f 0x53a13ac275003d 0x852158c2b1055a))) (q (q (w 0x5fc10a47c180ae 0x1f0e04681e482ff 0x75a3e2c1c10e19 0x1baa3e3c2e905ce) (w 0x168223fc51908fe 0x70410945a187f2 0x1dfc00b81e48dd7 0x6d40f247c98382)) (q (w 0x6d40fc81e28f97 0x1f3e0af81928f9b 0x10de21b82eb08bd 0x11823e8c3d707cd) (w 0x78a136c26f04da 0x15c0f2426f836a 0x1bc60b286f08fa7 0x11a23eac16103c5)))) (q (q (q (w 0x14741c9c3330726 0x26c0f347d789d2 0x15261ff85488fb3 0x11723edc1b703c5) (w 0x10e41228473081e 0x10b422e47dd8466 0x1f7610187dc8fbf 0x5760ae8173031d)) (q (w 0x154a0c7c44d0c71 0x14aa038c07b00e2 0xda03dc1250242 0xae07880ed0056) (w 0xde06180c50ac1 0x171a078c0c10acd 0x1c6038854b00e6 0x1f8608881150a75))) (q (q (w 0x10d2153c2a70d95 0x44c11d47e3817e 0xa241f547e583de 0x1e343e0800e8fcf) (w 0x78c0f2801703aa 0x144a3c6c1cd03a2 0x55e0ab83b90966 0x12ce224844f0c31)) (q (w 0x1d02289c1a30491 0x108a3a0c25504a6 0x110430647e98382 0x2b23f6c0c50fd7) (w 0x1364248826900ca 0xe2c012848308fa 0x125434280f7041e 0xd1c1a2849f0972))))))) (q (q (q (q (q (q (w 0x130c26384cb0696 0x1b4089823b0386 0xd0c1e7406580de 0x132c3428387015b) (w 0x123c0ce803e84d3 0x9c23e80010902 0x3dc19a806d00de 0x13bc25484e501ea)) (q (w 0x2b4089838709f2 0x87430e8269047e 0x44c0f5821b0442 0x62cc86110bfa) (w 0x411d80650c95 0x18442cc860f0c1a 0x29c18781130bfa 0x622081eb0fda))) (q (q (w 0xfe12f85ff010d 0x16aa032c0c90d05 0xa641ee406d8346 0x21e203810280df) (w 0x119c1a9834f0305 0x79a056c3db0a32 0x6ec10a41038112 0x1014135838a8377)) (q (w 0x5ec1eb42698536 0xd4c1a784da84d7 0x1a0a014c0290692 0xe6c3094345819a) (w 0x18621a3c44d0966 0x186c333843d0736 0x11ac2018388869f 0x1314265851f0d0a)))) (q (q (q (w 0xd5c2b543538476 0xa7e0ce829e8717 0x193429284590d91 0x115419e43cf88d2) (w 0x183a19ec3cf08ae 0xa0c30643cf8f6a 0x171c1a3842087bb 0xde430644038c2a)) (q (w 0x11561dd845c880b 0x19ba1eec0c507b9 0x12cc20184578862 0x19d42b544038b8e) (w 0x2f406280bf0c1a 0x185c36186de88b3 0x814196448f8752 0x11543a183e905c6))) (q (q (w 0x9a405643e98c2e 0x14a434285070a3a 0x2b61ed83cd0a02 0x17f41c1811b07d2) (w 0xfa61e3817308c6 0x1b0c247818b0761 0x19f430643b18752 0x146405e80c50686)) (q (w 0x14a4246851d041e 0xec41ed83cd0a06 0x19bc22183e90c1e 0x108c3a6839704a2) (w 0x118c2e385ff0842 0x5cc2c085ed0442 0x106c2ed8403078e 0xec62e384b308ae))))) (q (q (q (q (w 0xfe42e3834707ad 0xabc1ca43c78c2a 0x12cc2e343cd86e6 0xa9e16482a687af) (w 0x184a0a3c1470799 0x1832164c5c7089a 0x148216ec34905ba 0xa5c1518653060e)) (q (w 0x46c2ff868b05ba 0x2b4134802887d3 0x185c1ed85190796 0x106c30885fd07d2) (w 0x142421040298236 0xa430b839707b6 0x147c36a868507d2 0x131426484cb0a52))) (q (q (w 0x8ec33784430986 0xff42e3860f0236 0x2b62ff82a68053 0x108a153c3fd0c9d) (w 0x1d5439640ad815a 0x83419981dd0686 0x31424f84b909ca 0x1464083851487d3)) (q (w 0xfa4261851d0476 0x45c24443e98442 0xabe14b82af0a6e 0x2b415f83e90c19) (w 0x2b615783730846 0x154c08383190729 0x149c26687e50476 0xabc056842708ce)))) (q (q (q (w 0xdcc153861707b6 0x15aa056c2210b8e 0xa20a3c537028e 0xa62c08221015a) (w 0x10bc2ff82a305b9 0x46c1fe868b08aa 0x11741d58194815b 0xf2a153c3fd0842)) (q (w 0x13740378159049a 0x1eac011809709f6 0x3e407a82690336 0x1b54342823d0e5a) (w 0x149426684a90a52 0x119c293851d0a46 0x185c1ed82a7084e 0x183c08d81db015a))) (q (q (w 0x106c11085990c22 0x7b40f881eb0752 0x14dc0a583cc8047 0x1b0c1ed82b50342) (w 0x154c011832908c2 0xa40f586a303de 0x8842e382c90752 0x12cc1e385810bda)) (q (w 0x8e2ed85c70762 0x45c08681470c1d 0x154c2ff81070236 0x1dcc01140298226) (w 0x1f406380fc8047 0x109428d82ce80df 0x2b61c0866a80fb 0x1cb4038870d0e5d)))))) (q (q (q (q (q (w 0xafc19984eb0952 0x1c207cc0c5084a 0x99c0c141478b6a 0xe241c3827905ae) (w 0x1cd40acc33308d2 0x127c360851f09de 0x1f5a0cdc3490942 0x77410684bd0972)) (q (w 0xd24221819b0e5a 0xe4a0d0c0c50836 0xf3a0eec51f0d82 0x6862fe85c70342) (w 0x8420a3c1470e59 0x18540d983c9035e 0x99c1a382d70596 0x3e4199838704f2))) (q (q (w 0x17f41a487350712 0x110c062841b0c22 0x1b0425d83cf0b8e 0x127c27784a10a3e) (w 0x86c111856b028e 0x3e62c0860d0342 0x9ec13382e10305 0x11ac1c480e108d2)) (q (w 0x3e20a3c357070e 0x3e601185db0b6e 0x9220d0c48d0a61 0x3e41eb41af8462) (w 0x15ac2da855281f3 0x93608781150493 0x922134c5b50ad5 0x68c29b81110216)))) (q (q (q (w 0x8c2c082498dfa 0x922011c0f9020e 0x10c43ae40f9820e 0x8e3b980228493) (w 0x46c01483730c1d 0x19dc00980a484f7 0x6fc0e581c7016e 0x7b40cc86e48027)) (q (w 0x3d411d823d00ee 0xf401d848b0986 0x83438f84bd0972 0xff4141403b8442) (w 0x171c2268613007b 0x12e410680c50c1a 0x6b40cb823d0986 0x17b40ccc2210046))) (q (q (w 0x6fe08385db0b02 0x6b429b83dd0075 0x17f430885990b8e 0x176c011814107fe) (w 0x5741054283820e 0x12d425c83fd03be 0x1f9422684c30c26 0x171c2a9807103de)) (q (w 0xec29b415d8442 0x7c40a3860f0296 0x1a14261851d0476 0x83425e84b90936) (w 0x574141856b017e 0x18442fe8107037e 0x8c0d685c70b32 0x106c2c085ed0442))))) (q (q (q (q (w 0x6642ed403b8bb6 0x76c1a985628333 0x644396861702e6 0x3141a4819b0d16) (w 0x160411085fd0c1a 0xde422686130886 0x106c2e3866f08f6 0x130c0ed823a8323)) (q (w 0xff40c8419b8e5a 0x6642e3844d0c26 0x6462f685810bb6 0xdc41ad817d0721) (w 0x122c0cd417d8bfe 0x31410684bd0972 0x2420cdc5810c1a 0xca41c8845f0686))) (q (q (w 0x147411d81eb0d46 0x2fc10684b90986 0x183c0be83710ad6 0x6b42e3819b0322) (w 0x16042f682210046 0x4a048c03b0bb6 0x434307856b0632 0x17b401180910236)) (q (w 0x572009c03b0b02 0x4c2a981130332 0x17b401181ad0bb6 0x1dcc2e384b30b02) (w 0x16402e86b48027 0x99c268403b838a 0x84170804f0022 0xe1c1c4846904fa)))) (q (q (q (w 0x38c07080f701ea 0x126c24586850a3a 0xd5c10684bd0972 0x6ba008c223017e) (w 0x1caa027c1a3028a 0xa5c14e8617034a 0x3141a484b680bb 0x19ac02e84050123)) (q (w 0x14dc337844d0c26 0x16d403885c7009e 0x6b412680110ad6 0x18442cc85db0046) (w 0x13e2c080130bfa 0x17622c84ed01e9 0x57611881c7048d 0x183c00980230292))) (q (q (w 0x5343714149809e 0x183c009805d00e2 0x15ac1118581009e 0x8c0d685db0292) (w 0x13e009858101f2 0x4c011813102b9 0x71c35d405d809e 0x14740a340f98392)) (q (w 0x12f425c849b0d0a 0x1ecc306870b09ee 0x110c226861307fa 0x171c2fe813f0c1e) (w 0x13c0098023035a 0x106c2ed856b0446 0x4c01186e300ba 0xee02780230076))))))))) (q (q (q (q (q (q (q (q (w 0x4c01d81070dc5 0x8dc30e40138046 0x814221861a8047 0xee219806903ae) (w 0x10241c483d902cd 0x132426586d50d0a 0x176142878a809f 0x18742e380230075)) (q (w 0x4c011403b8026 0x1a6216866e8047 0x51e360836d0845 0x11c41f28321071d) (w 0xe340a4c4330bfe 0x83a0a6c1a702a6 0x93c241861502ea 0xd44306829b09b2))) (q (q (w 0x5762bc865306aa 0x1e405c83070cb2 0x1a14399806b00ee 0x130c265849f0972) (w 0x52c022823d0c1e 0x1d340a686170356 0x17f421981cf03a6 0x87c2ff85990c22)) (q (w 0x16042b580bf0bda 0xd8a022c1970bb6 0x54c2198475007e 0xfe2ff83f3034e) (w 0x8414d82df09a1 0xa64359807700f2 0x183c39980f7009e 0x127c2cc86110bfa)))) (q (q (q (w 0x2fc07080e30986 0x87c11e84c50932 0x14416d81b2809f 0x183401984e30e5a) (w 0xd8c1ac853704ca 0x38c070804f0296 0x139424c82a10686 0x8f426184c5093e)) (q (w 0x1844022803f0c2e 0x187420d85c70bfe 0x2fc2f6821f0026 0x176c2c0803b0ad6) (w 0x543734033832e 0x73c0e980b7016a 0x38c0208688802b 0x87c11e84c50932))) (q (q (w 0x1df40018180807f 0xd0c139801d032a 0xfc05b80b5002a 0x127c39980f700d6) (w 0x87c307823d0986 0x73c0cb85db017e 0x560d3853703a6 0xae419386990825)) (q (w 0x540a4846f06c6 0x74c0e785810bfe 0xc1c0ae86b2802b 0x1ac03b8079016e) (w 0x18442fe860f0e66 0x12e424f80bf0b32 0x8f426586850986 0x5430b8697043e))))) (q (q (q (q (w 0x73c0e984330e9a 0x15ac01981970bfe 0x18742f685810076 0x562ed85c70026) (w 0x1964183845b0cdd 0xd0c20786970c1e 0x17fc219847508e6 0x1a5c027403f832e)) (q (w 0xfc30b82a10686 0x17fc0cb8033002a 0x17b4009861d0b8e 0x176c2c0803b0ad6) (w 0xce1d58192802b 0x1f7c22f82710786 0x1d3433786bd040a 0xfe009861d0bfe))) (q (q (w 0x10600984330c39 0x11626184b90a61 0x105a01fc041007d 0x1e2c1ef850b0502) (w 0x1af41dd845f04a2 0x7ac35187df085a 0x11411d40418bfe 0x4c30e83f30082)) (q (w 0x176c2b580bf043e 0x160401d803f0bda 0x8dc1504015802a 0x1cb40a384a08077) (w 0xd0c1b0860d018a 0x176c011806908ea 0x160403880130c3a 0x130c3f24023802a)))) (q (q (q (w 0x87c05f8435093e 0x542a980230ad6 0x16042f685c70bb6 0x6e00d804c802b) (w 0xf5a011c34b09c5 0x2fc106403f802a 0x19bc21685ae8083 0x4c01f861d07ae)) (q (w 0x6c400a8618807f 0x562e385db035a 0x11616b827909a1 0xe2403b8079004e) (w 0x19a419a8333070e 0x122c27486850e5a 0x183c062820d097a 0xc041b4860d04ca))) (q (q (w 0x166430885fd06c2 0x13e1a185810bfe 0x2fc26184b90419 0x1a638484f880a3) (w 0x1dc03c802108f9 0x120405f873301ee 0x126c24580e3030a 0x8ec0f6820d097a)) (q (w 0x166430885fd047a 0x2fc1a185ed0b8e 0x171c027856b00a2 0x9402240218b02) (w 0xe1c1c4807700f2 0x3dc10883350666 0x12e4272868501ea 0x31426184cb093e)))))) (q (q (q (q (q (w 0x8443478334808b 0x1e423e8025004e 0x31407a80f700ee 0xe1c1608314804b) (w 0x127c36084ef0666 0x1ab430c80250942 0xcac240815b095e 0x7ac35181f103da)) (q (w 0x171c2cc86110bfa 0x17b40628265014e 0x50415d801a804f 0x6740cf85370c2e) (w 0x18442fe80250902 0xa7a00dc1970b32 0x12b40ad87ab09be 0xb5c13c84cf09b2))) (q (q (w 0xcd419983870712 0x128424f86c109de 0x114013823f0036 0x1834132860f018a) (w 0x15ac1b0830106d2 0x17f4010821d043e 0x171c2ff85990c22 0x6e1a185810bda)) (q (w 0xe1c10e82d702d5 0x8fc13c833303be 0x1b0424384ef0fca 0x128c24f8045096e) (w 0x314396871d0942 0xda430682650c1e 0x18442fe83610602 0x7bc1a185ff0b32)))) (q (q (q (w 0x2fc27687e28043 0x1c4010856b043e 0x5401f801b0aa6 0x4c30e85c70bb6) (w 0x160413d85810bda 0x11d200ac7730bda 0x1b14306401b885a 0x16d41b0855300e2)) (q (w 0x9610087528043 0x8d2013c2330c39 0x4c013403f8466 0xfc3374027802a) (w 0xfe00a80130c3a 0x53c239805d08bd 0x91c27c84a90042 0x8cc21c82030712))) (q (q (w 0x17fc0d18537053a 0x9343ee86170686 0xa2a010c5810c1e 0x19bc2ed8021004e) (w 0x4c30e803f002a 0xc9421c875c8043 0x187401085ff06c6 0xfc33780150026)) (q (w 0x102c1da845c8043 0x9c083879e804f 0xa7421c8203048e 0x185c0cb81a30a6e) (w 0x183c119828b0fba 0x1161018246804f 0x840138233027e 0x54337803f0686))))) (q (q (q (q (w 0x192009c0130c3a 0x14dc09783e1018e 0x4ac096856b0aa6 0x16aa00ac381024e) (w 0xfb420b40138026 0x1c42c0402187be 0xd2406281dc804f 0x13e0b9839c807f)) (q (w 0xcf41a4803d0c19 0x884307811b0cce 0x1d6a01ec61b0bb6 0x70c19e8553020e) (w 0xff43d9860d0692 0x176c110860f0cce 0xf42c080130c36 0x16ac01e85810702))) (q (q (w 0x10f430d403d8c3a 0x17621e861880a3 0xfa028c0510c31 0x131425c80c50d36) (w 0x56419a403f8986 0x68427584f90a4e 0x31401f8791032e 0x1ae41bc860d0692)) (q (w 0x187411085fd07fe 0x106c01e84530bb6 0x16ac2c0860f0236 0x32436b403f8ed2) (w 0x16ac1ff803e80cb 0x4c0fc803c807f 0x6b4027820a807b 0x1114309816103c6)))) (q (q (q (w 0x88411e84c30972 0xfc30c85db0c3a 0x1e9c309404f8026 0xf402781970da6) (w 0xf600985ab007e 0x17b201fc1f90025 0x3f201ec707007a 0x13e042806f00ca)) (q (w 0x1602032c1cd0ddd 0xf400ac11b002a 0x11ca01ec60f0bda 0x2037c1d1039e) (w 0x108c23a8553066e 0x7440e381cf03ee 0x11ec000c0130bb6 0x160430d805d0c36))) (q (q (w 0xcdc17286f680f3 0x6e4219842303ca 0x4c3ab877d00ba 0x1f5412840a78c36) (w 0x17405ac1b90f06 0x186c0098079014e 0xf42f687730c2e 0xc1c32c856a80f3)) (q (w 0xf0422f83430602 0x65c3c984390efa 0x29e00985db0bfe 0x18341cf87a90ef1) (w 0x12dc183834b0d5a 0x2fc0f2806b0e62 0x8dc341856b036e 0xa5c3c082f102be))))))) (q (q (q (q (q (q (w 0x1e9c010855b082a 0x17fc3ab83df014e 0x8601f80130bb6 0xeec12887650da5) (w 0x4c30b87930d86 0x8630b8021016f 0x17fc053855b0f75 0x160405b80130c1e)) (q (w 0x185c03c803f0042 0x8601e85ed0c1e 0x160430d800100b9 0x17b4333866b0702) (w 0x1c82000c5ab007a 0x4c2d58667069e 0x1c8405a83a080bb 0x402e86670026))) (q (q (w 0xc02000c5ab007a 0x1ab43ef801b04e2 0x100421c86ee80bb 0xc041ae4079807e) (w 0x11cc23a83e3086e 0x1e4c21c81c9077e 0x17fc01f80790faa 0x10e41b740798026)) (q (w 0x29e00984010f26 0x5843df84010f59 0x403c803f014e 0xf400985ab0042) (w 0xefc19584608003 0x54000402183fe 0x638385ed0c1e 0x560e481cf03c5)))) (q (q (q (w 0x638386bf0001 0x191201ec1230ad5 0x3ba01fc441088e 0x5dc33f40798ca2) (w 0xe1c17c8654814f 0xbdc3a740b58d1a 0x3ba05ac0b505ea 0xde4313402d805a)) (q (w 0x2e61618644816f 0x1732063c0c10e29 0xcb207bc44f0896 0x117c22e82eb04e2) (w 0x1c403a8546825f 0x10e43b6407585e6 0x31e1a580c6827f 0x14e20a0c17f0425))) (q (q (w 0xdaa0a3c5430692 0x6d416a41498456 0x2d606280b48297 0x11820a6c4470ae5) (w 0xe8c03e41598776 0xd120adc1c10f92 0x1406d415d819e 0x1406e41678006)) (q (w 0x1e2c05d40dd8006 0x7dc0dc87c282d7 0xde41c0858282eb 0x15ec1bd85c882fb) (w 0x11d41e88516830b 0xfc028419188e6 0x66610286ae80a3 0x13520cdc1bd0429))))) (q (q (q (q (w 0x1872005c00b001a 0x3dc164400d8bae 0x184c223863881ef 0x5342b5419d8da6) (w 0x67e36c846a829b 0x17320d0c10f0ad1 0x174a0d7c449088a 0x14b20c7c1af031e)) (q (w 0x1dc20d7c10f0232 0x75421041b18466 0x89c1b341bf8392 0x6bc339852e8387) (w 0x74e1bb8620838b 0x1dc20eec10b0add 0x4bc23a41df8866 0x46c08a854e83db))) (q (q (w 0x46c095854683df 0x454087854483e3 0x151c09085608417 0x7e40b7420b8416) (w 0x154c094853682df 0x1514094852c841f 0xdf4353407b80f6 0x157c1898648843b)) (q (w 0xf141bb8750843f 0xe2c30e42358706 0x9361c186d906ee 0x93e2af830d0c39) (w 0x4a608c81290a8d 0x4a429781150a55 0x4a63f58624822b 0x9962ba84410ad5)))) (q (q (q (w 0x9c621e843f0c71 0x15d213cc4450c89 0x167c31a86490022 0x18ea008c5e50c12) (w 0x9ee138827984f2 0x1c6a0d7c5b5035d 0x1cb42b6427d80fe 0xc3430b42818e66)) (q (w 0x112c2b542838ab2 0xc342ed428b8ae2 0xc342b5429f8a9a 0x76403a42a18a8a) (w 0x34e17980d280eb 0x1f3a153c3fd075d 0x1643e042af88f2 0xae61fe87a6856b))) (q (q (w 0x13a04bc3a5012d 0x4c4143404f826a 0x4d603081688263 0x1e6a063c10f018d) (w 0x30c2c9416987de 0xaee0398732850f 0x18b2160c0950855 0x84a164c62f087a)) (q (w 0x272165c1b50f0a 0xff43df405980b2 0x7742c242db82c2 0x16ea0eec1c50a76) (w 0x69437e42dd83ea 0x4242b742df8102 0x51e14e81468213 0x102008c0110c5d)))))) (q (q (q (q (q (w 0x31439840418446 0x7040bf86ea85d7 0xbc6119866082ff 0x3a180c6b90101) (w 0x7c42be43138982 0xd40a8431583de 0x15f201ac04d0096 0x101c182404d8342)) (q (w 0xfe413540d581aa 0x49c08d856082a3 0x554076404d809a 0x68621482c681db) (w 0x16ba030c0610ebd 0x554015426b839a 0xbcc06c80d48057 0x8ec32b820c81ab))) (q (q (w 0x16c206cc4cb097a 0x9a0aac15f07fe 0x5dc2d6402780ea 0x35e06b813c80eb) (w 0x4f608b810d0a59 0x139c11dc0c50665 0x1f842c243058e5a 0x11208ac1150aae)) (q (w 0x7fc3e140458462 0xc862c4858a8633 0x17bc2b7810d0b09 0x69c0c9404d809a) (w 0xde01b820c834f 0x3a045c0a70115 0x1e8c017820d819a 0x3341d143258dd6)))) (q (q (q (w 0x29c106808a864f 0x29e06783268117 0x33e2b081230a5d 0x8362e5811b0af5) (w 0xc9e3d1802f0dd5 0x3a067c13d019d 0x4f60f487370126 0x12c2008c0110b1d)) (q (w 0x9c2bd43298406 0x1cb4078402780e2 0x61c04b407181ea 0x63c1d684b2812f) (w 0x89423440f183b2 0x65c15c8080830f 0xcd63da85b8831f 0x20219ec18f0479))) (q (q (w 0x107c22f43458f6a 0x9b41b2434783f2 0x1441d6827a84db 0x135c1948034869f) (w 0x23404d809304ea 0xc5c13183030132 0xcd407885d30c0e 0xc6201ac4190782)) (q (w 0xd1c22f8679039a 0x19e43ec430383f2 0x7e4181831d04ea 0x174c01a82890096) (w 0x10641e0841701e2 0xb5c17a81b2806b 0x3d427a84a48367 0xd2409f864684eb))))) (q (q (q (q (w 0x25a09fc3350c5a 0x8f4204840b02e2 0x13cc26686d5047e 0x17e409f838909f2) (w 0x3042f185730452 0x4642ce8275018a 0x56431f829d031e 0x18b407885d303fe)) (q (w 0xcfc15e4097866a 0xaa436e82d10e46 0x67419a83fb06f2 0x78c044867b005e) (w 0x2040b0839d0d02 0x181c29f80970c46 0x3c42e981ff02b2 0x10ec1314097833a))) (q (q (w 0x117c010828d054a 0x3c42e981ff0c0e 0x11dc17b8097033a 0xcd43168309007e) (w 0x1634179844b0882 0x1a042dc4021860e 0x6740ff802100fe 0x174c179803f08ee)) (q (w 0x792010c33501e2 0x7f4040868100ca 0xd1a01fc0f10ba6 0xe12032c19d02c2) (w 0x734083845d076a 0x65c2de8241090a 0x2040b082b903c6 0x17e40fe83350c5a)))) (q (q (q (w 0x20203fc0f10ba6 0x3c42e985f908ca 0xf0c22e803f05fa 0xc1c03f819d0636) (w 0x174c2fc81fd0802 0x634149403f81e2 0x7540b0878704da 0x7f42008081068e)) (q (w 0x3c42e985f90ed6 0x3c42e9808100ca 0xdf4180403f807e 0xfe01f834e80cb) (w 0xbf40a782b70069 0x7943e183170132 0x75411880f90ed6 0xae40ce824b07e6))) (q (q (w 0x18fc0d287870c0e 0x7f419a8081007e 0x3c42e985f9069e 0xfe04984d6806b) (w 0xae403fc4d30339 0x1a22049c0f10ba6 0xa442b982970696 0x35426b86230192)) (q (w 0x4141bf85e30d0e 0x57c0c6819d01a6 0xcd431681e70d02 0x65c07885d3006a) (w 0x6ac0248100812f 0xa9c3b783bb0702 0x13040ca83a1005e 0x67426b83fd02c2)))))))) (q (q (q (q (q (q (q (w 0x25c04c808f012a 0x3c42e980350472 0x1240b5408f8126 0x2563658399008e) (w 0x1dc431185110c8d 0x840d5809506f2 0x72c30c809d08aa 0x178c00a83ad039a)) (q (w 0xe740f1817702f6 0x174c11c860702c2 0x46c049819701e2 0x18b401a808f0b1a) (w 0x1fc0048003066a 0xfe04d803e80ff 0x178c311829705d5 0xe840da8331051a))) (q (q (w 0x840b081e30766 0x1fc01f8619033a 0x46c07885d307fe 0x18b401a808f0b1a) (w 0xeda010c06b066a 0x1a040ce81e7031a 0x24c07885d30042 0xd3c07885d303f2)) (q (w 0xc004809c8043 0x8601085b8807f 0x7a200fc273003d 0x26c349407f836a) (w 0xafc16186e8811f 0x25621c87268127 0x6a04bc1ad0421 0x196c040401b845e)))) (q (q (q (w 0xa0403885dc8133 0x7043e9815a80e3 0x34e17c80f48193 0x91206ac1d50b45) (w 0x17b2078c2270596 0xf6113822b007a 0x17b430780250aa5 0x960918125023a)) (q (w 0x4062b581330b01 0x1aac1f080d70d05 0x35e307858106ea 0x1b6083806d0df9) (w 0x49c08680d70aa5 0x1b42f68001023e 0x1b4099800081af 0xa2082c0d70ad6))) (q (q (w 0x17b4082858106e6 0x8ac10b402980da 0x20406580fd0106 0x4ac08d85530b02) (w 0x35c2b580290c1e 0x17fc03680010bda 0x4941344029820e 0x83c29b812d0bda)) (q (w 0x198a036c0290c1e 0x16d42f64083820e 0x14dc0418581022e 0x20e03683730052) (w 0x15ac08586fb0b01 0xa429b81070106 0x4cc04380128107 0x4442b5858106ea))))) (q (q (q (q (w 0xc0418553023a 0x1b40148537020e 0x160409c85528107 0x8c42b5810b023a) (w 0x9dc03680290a6e 0x4c40504087820e 0x4440ae858101fe 0x80401285530ad6)) (q (w 0xa429b8107048e 0xf404380130106 0xa429b80870026 0x402012c06d06e6) (w 0x42f68123022e 0xa429b806d004a 0x185422785ce804b 0xf60e783f08053))) (q (q (w 0x1b63d2805f001d 0x15aa041c22b0025 0xd241a5861d0036 0x2b4040401b8686) (w 0xafc3d2408781ee 0x12cc0cd80bd0666 0x286009866f0b8e 0x12a411f81db01e9)) (q (w 0x2f405084eb099a 0x12cc01280130336 0x28604385810b8e 0xccc07a80770365) (w 0x15ac14d82990182 0x139434280830712 0x1acc26184cb093e 0x1844050821b047a)))) (q (q (q (w 0x16042e38449004a 0x19ac202860f010e 0x66a03bc0f70102 0xd7a041c23d0436) (w 0x2860128387060e 0x20c0ed80bd01e9 0x13e426684a9047e 0x4c03b86170142)) (q (w 0x12cc33780f7004a 0x183c04385810b8e 0x1dc00d840480ef 0x204335866f0c1e) (w 0x171c25980f70026 0xb3200dc0f70e96 0xcec2d440778406 0x66c3d2824900be))) (q (q (w 0x3dc04082270cd6 0x4c2e384b30cde 0x3a00dc01b0bda 0x6f401e80a30d62) (w 0x65c2ff87770862 0x171c25983fd0036 0x20e00980f70cde 0x12cc04180330cb9)) (q (w 0x65c009866f0b8e 0x20407b83fd0036 0x17c19d82ce8027 0x6fc10a84250a36) (w 0xa741c4401b837a 0x20e36e828c8067 0xb3a043c4390ee1 0x286172833900be)))))) (q (q (q (q (q (w 0x2b6109817904a1 0x102065c1ef0bdd 0x7d407840418d22 0x3c6222802081af) (w 0x32a07ec1790e05 0xc542ab85850226 0x3fe22380208197 0x1b42080c2830c55)) (q (w 0x1d9c0f286b1056a 0x7d406b8227036a 0x7343ea827081af 0x8cc239843300de) (w 0x79c04d805080df 0xc4c0fa81e30372 0x1aec0e681b10fb6 0x4160fa81e30466))) (q (q (w 0x1b3c00584450c0d 0x78c0dc8105000e 0x1f42005c1f508f2 0x41623c825504b6) (w 0x1540eb846d00f1 0x9f40f2814f00ae 0x15600781b70e26 0x168203cc75900dd)) (q (w 0x53a086c4750866 0x11b40eb80e7015e 0x2be0f280fb021a 0x2bc0dc839f02a1) (w 0x1540b0807907ce 0x57c35d818b020a 0x7d417881a30016 0x2e03782330f6e)))) (q (q (q (w 0xde42c785050c49 0xe1c27c84a90702 0x3ec07a858e80df 0x9e203cc10700d6) (w 0x1e40f286810372 0x150401984f90952 0x41c35d81a30c82 0x2c3db81f505e2)) (q (w 0x1f54219827a8067 0xcc1a1826b08ea 0x15d2019c23303ea 0x314061858f0e7e) (w 0x35c0fa85e50066 0xde431240338016 0x2e005803300f3 0xdf430d83c500dd))) (q (q (w 0xb7408381430aba 0x35c2f280790692 0x186a019c00b0c92 0x1e41a4837d016a) (w 0x35c2f2800b0c92 0xe042c7406f820e 0x10740ab406f80de 0xa1c163805305b2)) (q (w 0xf12029c2230692 0x2a42ae40af86fa 0x12740f280e103f6 0x8c18284eb00d6) (w 0x2e430d40238186 0x7ec12387c301aa 0x6b401180af057e 0x88c1a4858f0022))))) (q (q (q (q (w 0x35c2f285750c92 0x2143d082468023 0x441bf83c503f6 0x1bcc02980688023) (w 0x192411181d90022 0x35c2f285750186 0x7ec0d1813a8023 0x43c2ae85410b1e)) (q (w 0x1bc0088121024a 0x2c03c80330aea 0xb5404281c48023 0x91c12581a30392) (w 0x4ea011c10703f6 0x82c0d18513039e 0xb74083802300f6 0x199a011c081020e))) (q (q (w 0xd40dc81750faa 0x6e416a4033887a 0x4411c8032806b 0xe042c8403383ea) (w 0x14142c840538576 0x7d402985770f72 0x14e1c384f90952 0x87c029837d0c39)) (q (w 0x6e413840538abe 0x1cb403581e50d02 0xe1c27c84a903ea 0x1a41be858080d3) (w 0x1a41be830e80d3 0x1862034c0330022 0xafc0d0806301aa 0xe1c346822309e2)))) (q (q (q (w 0x1ee4187870b0ad6 0xcbc008806906fe 0x14c220803303ea 0x2c00880230066) (w 0x1cc30e40338102 0x3140a3873106fa 0x157c10f85910c86 0x16d43dc8145048a)) (q (w 0xd2436c82dd0462 0x8c0fa832f0066 0x35c10e80810016 0x10fc0e986648017) (w 0xce1bc85dc8047 0x13f2029c37d0c1d 0x6fc06a825107aa 0x2cc07d82b080c7))) (q (q (w 0x1dac16f81a5082e 0xb22034c4790dde 0x1f540f2806900c6 0x8c40e4801503aa) (w 0x14a031c1f508f2 0xde430f40538896 0x14e029862880df 0x18a203cc1b90faa)) (q (w 0x1e603c807b81e2 0x842037c72d00dd 0xde430f80c5097e 0x161403784a10976) (w 0x1a040d6806b01f6 0x41c03c81610faa 0x11e40fa8063048e 0x67a031c0d70bbe))))))) (q (q (q (q (q (w 0x914318821b0462 0xb6a03cc1f505e2 0x5843ea84c10372 0x1a5402980a983ea) (w 0x14e0fa865f04fa 0xfac3f3828501dd 0x27402a806700ae 0x15607d803f029e)) (q (w 0x1d243b38173012d 0x14c02a406782be 0x18c1ec80790486 0x314033837d0a3e) (w 0x1bc25084bb0c3e 0x41c07d858500d6 0x35c2ef860103ea 0x15bc049877a80a7))) (q (q (w 0xbc411881d50c62 0x14c0d280f90d76 0x7d430f837d0c1e 0x1ac03784a10d82) (w 0x177c08380fb0b0a 0x14c2029c37901ae 0x2fc39984a10976 0x514122856f0436)) (q (w 0x3ec2c280530346 0x35c2ef8479020e 0x18ba029c06b03ea 0x9043778629087e) (w 0xb7c125824703aa 0x6e403d405583ea 0x15402981e50d02 0x1ec413d405383ea)))) (q (q (q (w 0x1a0407c81cd0372 0x188202ac1f503ca 0x2c011406386f2 0x1e52011c0530022) (w 0x15407887390b66 0x19e011837906fa 0x10e417e80b303d9 0x244031406f82de)) (q (w 0x178431e86370b0e 0x68c011806f00ce 0x14c06b8243034a 0x15407d806b03ea) (w 0xde41404063820e 0x1bcc1bc856c80cf 0x5f4033849f09de 0xcc20280b70616))) (q (q (w 0x35c008800b020e 0xbc4122823100a6 0x7d402a806b00c6 0x1a4206804a8067) (w 0xfc13080390dde 0x2cc00f832d029e 0xf4377876b0782 0xabc02a80fb0066)) (q (w 0x18c12281d50462 0x8d40d0401f83ea 0x4400586270c46 0x23412680d50ed6) (w 0xbcc1bb82ff05fa 0x86c11881d5003e 0x14c03182f1048a 0x2e083805503ea))))) (q (q (q (q (w 0x197c008c0a9001d 0x58423c86cf0fb6 0xa3200fc1f50016 0x20c1964033851e) (w 0x1b1c019876b077e 0x7c3ea81cd034a 0x7d400582b90346 0x7c04d8010803f)) (q (w 0x2c0b086cf0fb6 0x2e0fa847900aa 0x75412086ef0045 0x2c16f824b048e) (w 0x1a4401b400b83ea 0x15bc2c2861f0576 0x462ef85570c1e 0x1dea005c00b0101))) (q (q (w 0x139424f80c101a6 0x7c0b18320803f 0x130c262851f08d6 0x104a011c34d01fe) (w 0x16141ec831f0566 0x11ac3a183ef0776 0x89421380230d16 0x15f42bf8587030e)) (q (w 0x131400f851f0b1e 0xd34220844b0986 0xbcc19e86a08047 0x12ac19e8594806f) (w 0xb841d383b90a1e 0x3840c3846b0312 0x7c24b851d01c6 0x111c22780370182)))) (q (q (q (w 0x8f40b6834d0882 0x95a01bc729044a 0x61c235818905c2 0x125c28e80e301c2) (w 0x161c31980c1003e 0x8f40b680370b36 0x112c22382250e52 0x2aa01bc34d0882)) (q (w 0xc1c2a780730032 0x11543a181eb03fe 0x1d8c2fa83db0bee 0xee40c1850f0956) (w 0x9fc17083d9084e 0x38423584690312 0x165c2fd834d01c6 0x6606085f10bd2))) (q (q (w 0x1e8c193816700d9 0x6410d82230bb2 0x7c24984970a3a 0x17042f5857d0be6) (w 0x37c01180370bf6 0x112c22380ff089e 0x1d9200cc32f0882 0x11042fd80ff0736)) (w 0x112c2f9844f0b82 0x3f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660630597718),(5,123160269168823),(6,138552827887740),(8,304929226564942218855117852717004932661280),(9,14362787926),(10,12685074598),(12,58034269075629479643316253),(13,1094498969231999163),(15,129205501878336),(16,1982578),(18,14362001441),(19,963870386419859479),(20,128657223237738),(21,37222846517228019213263947220141637776),(22,66497856824778177679360139),(24,1058442130035409035),(25,16644964585),(26,133602944950422),(29,139104530170013),(31,963857191877664907),(32,10588994080701652656157),(34,136902150979741),(38,1008911880251736097),(39,480376352582726367937094164625),(40,16644980950),(44,7896012694752607789190),(46,76473745663655377353769117),(48,116010826260627),(50,215),(56,86446239720617418101612566),(58,8486344547104015343750),(59,136905507012801),(62,8966135553199758000274),(63,102816619479190),(64,174),(67,1139547611030438076),(69,73449401725068867697614982),(71,64986847178252377344000064),(74,139104932823256),(76,15772115110),(79,963870386419859607),(80,121510397894811),(81,1099011912359174291),(83,1022419930287661190),(86,8486524694388450672815),(90,29319845736439718850330655),(99,3579078226246335963158),(100,601704753445912548736354181258),(101,1008911880251703329),(103,711654512695713825),(104,1071984270166646919),(106,16309174461),(108,1059731987518848873676346228762),(110,981886983952621703),(118,37222846487516248237786056321920041104),(123,15436791990),(126,134705946517679),(127,1982551),(128,8855446079355061403737),(129,828762947891437703),(132,8264843959342521901081),(138,1008893188151312417),(148,136354073329754),(151,75264635291046463315312792),(154,1035943925121343635),(158,64986920965243517535568010),(160,1053945679448522926),(164,134702725046426),(165,102816619372694),(166,133055269535772),(170,8633913996643820191879),(174,7896048723000072126550),(180,5050916748228279694518374927654944),(186,133605092679833),(191,8966171565502290649262),(194,1004402778501988382),(199,15503646769),(200,626471413319574997075018350763),(204,136905506881689),(206,16242229462),(211,1085498363825406097),(215,7121132342366221639711),(221,103366643630227),(225,106115422748825),(238,1008893188419747873),(239,1139544312495554748),(248,711652310518341665),(249,8375664079363223412871),(261,711654513232846881),(262,8264961087019841667105),(268,1058448728716075162),(285,12765561280206010277919),(292,136905506881729),(295,9298122867041077305433),(296,15705358563),(300,14794739153262386675778),(302,1008925627905581208),(306,136353804419100),(309,16980345011),(311,102816686727334),(318,101167351931027),(325,126458199769116),(326,208),(335,7896044216647773003834),(336,7895909108658951888924),(337,132505379938498),(341,116562259886225),(346,103366643605651),(348,127005875372207),(352,100616052662407),(354,1843345),(358,136905507012792),(359,981902380739747986),(361,1089990970954113170),(365,1089999768187756719),(374,133605831155925),(381,1121530463943221474),(384,222),(386,27808651527885493341773846),(391,1008923974476701785),(400,8855491084563197567006),(402,73449401725068868234485894),(403,1094478076094898315),(408,1925339),(414,11806956639297712128032),(416,1892571),(418,225),(431,1121529914053157080),(462,127005875364010),(464,16242262243),(465,124804368777350),(470,1892567),(475,1949911),(478,15100928145),(482,1117015867252736089),(489,119861130215514),(490,1071986469458272395),(514,122609908531286),(552,14757935753601934344246),(554,1121530463808970936),(575,37783101309053563100954672),(591,3383583),(595,136354475982944),(596,3547423),(614,3547457),(617,1761455),(624,130853629116465),(628,3514715),(638,116009685147786),(639,2974017),(646,1099011914909311159),(655,3416445),(676,16040263704),(685,129204428857483),(724,981904030141407378),(728,8781704123664878059658),(730,12953297049),(731,1794223),(813,129205167055014),(814,136905506963643),(815,828762948495417479),(818,15436791929),(819,16644882646),(822,16644489303),(823,16644751542),(824,1008911880251637793),(829,873796744135131270),(841,864771402066083904),(846,138555109851260),(847,117660630564928),(848,117659959279646),(850,1040432131183337622),(851,136353804664890),(852,136353804435486),(857,29319845722916825407553568),(859,133055269830720),(860,1818799),(869,14899871919),(870,1134992872366907451),(875,58639691477383589835980938),(876,1135030266030686301),(877,138554573168849),(880,12550873242),(885,1094478076094898346),(886,11812593834),(888,127008761110663),(890,1071985915675852939),(892,9003105606939157643476),(894,12953452704),(895,824256600088977543),(896,16040878255),(898,1094477526070509718),(903,1094477526070411414),(904,1094505567107211430),(907,10551929440923711389721),(908,1094498968359362743),(912,1071983720075288751),(914,1099011915513651410),(921,10551803340134145040406),(923,968374537145409671),(924,136905506832567),(925,12550873258),(926,995415378779332754),(928,1990851),(930,131404525256768),(931,1134992874514653275),(932,11745444006),(935,27808651527870649867649046),(944,9187460452737296728210),(953,1433759),(954,139104597278905),(955,1071983716719779975),(959,1094477526137757862),(964,12282282134),(966,134703195054263),(967,1121502421899804825),(968,11806479192865622065184),(970,136905506881719),(971,102816619405466),(972,117658348216350),(974,604188189458434358556730048668),(977,1094478076094898330),(978,136905506832571),(983,13356005721448725102634),(986,1843375),(990,123159664549984),(994,1094498966815842487),(995,959382731724619954),(996,1094477526137757831),(997,102816686727318),(998,136901748514982),(1002,1040432681274720431),(1006,139104932995265),(1012,1099011913835569335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2241822,get4 s2241822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2241822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x6aa011c3490169 0xdcc1de86cb055a 0x113c2e081610326 0x17bc2d2844b0be6) (w 0xde22580230e8a 0xe60b081f90efd 0x70401c822b0281 0x17cc00f80370bb2)) (q (w 0x17ec2b485c10afa 0x110422580ff089e 0x13fc3d7401f8032 0x65c0f585d1047e) (w 0x5cc0f987c706be 0x28c10982cf0b52 0xe6c2e780810116 0x6f432e87a5072e))) (q (q (w 0x3dc2e2822b0862 0x113c17985d50aca 0xde07f832f0882 0x130c05e849f0e2d) (w 0x8fc2c786e10aba 0x7ac0fc81f7032e 0x1c040b0877f0326 0x744030403d84a2)) (q (w 0x704286871900fa 0xa2c0af80a68097 0xf41cd865b0432 0x3fc0e0844105e6) (w 0xbcc07f804b0102 0x7c00c832f006e 0x7e41d582cc8033 0x7e40dc81e2803f)))) (q (q (q (w 0x3fc22785bf003e 0x112c2f084410bca 0x1c842df401f8032 0x112c2f083fb089e) (w 0x6600c801f0102 0x2e18083730015 0x20200fc0410e65 0xf604c803782be)) (q (w 0x3c1d182530e31 0xaac1464041856a 0x106193804080a7 0x15a42be810b0a69) (w 0x7dc13e4055819e 0x19e1fe877680c7 0x161a034c5b70101 0x4242ab406d8f32))) (q (q (w 0x89c3ce406f8416 0x73c3ce4079837a 0x179a03dc1bd03a2 0x20e3668567044a) (w 0x22e08a85b503b9 0x6000800b0025 0x84a046c43105f5 0x8b40de81df0322)) (q (w 0x3fc13780008123 0x25e0e887748127 0x40a04cc3f50e21 0xfec068409b83fe) (w 0x20401c85b0814f 0x17cc1fd81650132 0x110435b844b0bf6 0xe600586930bda))))) (q (q (q (q (w 0x2a60f1812f04d5 0x2c08382c10195 0x54130802a8157 0xb3c17282e900f6) (w 0x1fa437f87b50702 0x2c18087c90382 0xae3e481d102be 0x1f3201bc03700fd)) (q (w 0xe8200bc037002e 0x20433386f10056 0xf40348005002e 0xcc05386668057) (w 0x2040af83ff034e 0x4200bc0170056 0xae36c80830d66 0xa34024804301d5))) (q (q (w 0xffc0c9800b0356 0x7e40f181cb002a 0x4bc076403382be 0x540058033034e) (w 0x3740f181cb039a 0x57c1ff85b10662 0x1400381f90dae 0x151a00ac0170006)) (q (w 0xa84186829f003e 0x20c0158011049e 0x65c0008039002a 0x1c36b80ab0326) (w 0x6b40f3806b000a 0x16c40fc833103c6 0xc0af83ff002e 0x7e40f181cd0152)))) (q (q (q (w 0xedc0af809b02be 0x1e040834507fe 0x46040800302a9 0x1d200ac3f707a9) (w 0xb1402a401f8006 0x6e403e402b809a 0xde20886da8067 0x64c0b083ad0149)) (q (w 0x1f5201ec0670012 0x1c9435b40438e76 0x4f4349805b03a2 0x5842f5839d02f6) (w 0x1363ea86a50016 0xc00287370071 0x1360db8005809a 0x58402686f50071))) (q (q (w 0x13600585a507fa 0x5ec0db808f0f11 0x140b0800b073a 0x1600585a5009a) (w 0x2c00282db0b49 0x1560dc87d4809b 0xc1d687730139 0x15c01c40678012)) (q (w 0x16c43bf87050dc2 0x2740fb80548073 0x13401c80090006 0x142d2816107fa) (w 0x21403340098016 0xff402680390012 0x2c00285a502c2 0x1340dc86a4800b)))))) (q (q (q (q (q (w 0x16002800b0b4a 0x5d435280670279 0x5842f580050372 0x16026800b0b4a) (w 0x7c2004c0990041 0xa5201cc5570702 0x21a01cc0390a92 0x142f9404d8466)) (q (w 0x15e2f6869f0896 0xe42a7406786fa 0x1ee1c080ca80eb 0x1fe08380450415) (w 0x1fa041c38300f5 0x11fa041c0830702 0x8c414e81850e8e 0x17440d785330436))) (q (q (w 0x65c0d281a3048e 0x1e3c1038029001a 0x9422781070016 0x113c1c0820c8053) (w 0x20c0148057004a 0x2161be83830102 0xa2c302804f0a79 0x2140ff805500da)) (q (w 0x15c08d812d024e 0xdf4012844b0052 0x19c2012c0830102 0x12c00940298116) (w 0xe6c028404f8002 0xe6c04640578cce 0x20e0dc802080db 0x82042c1bd0041)))) (q (q (q (w 0x10cc01040878862 0x23621180208117 0x82047c41b05a5 0x1ce401040998382) (w 0x29637c80208137 0x82053c7950041 0x28c01040a985da 0x2ae3e280208147)) (q (w 0x82057c7c90041 0x1d0401040b38dd6 0x2e63d28020816f 0x8202ec05d0041) (w 0x106c028407d80fa 0x2fe20d819c80a3 0x82061c41b0299 0xc9401040cb864e))) (q (q (w 0x3461af8020819f 0x82069c2490041 0x324010401b8036 0x1de03b80208193) (w 0x8206bc7a30041 0x1c3c01040d581aa 0x106020802081bb 0x82049c41b0125)) (q (w 0xec01040918122 0x37e0bf80208077 0x8203cc0790041 0x12c01040338066) (w 0x15602a80208097 0x82070c1990041 0x940104035806a 0x13e0278020804b))))) (q (q (q (q (w 0xb2010c06d0041 0x4ac01c402d805e 0xe62238012805f 0x1612036c1a30df9) (w 0x1dcc04040e38416 0x5c198801081cf 0x3ae032805b013a 0x94c0758089001d)) (q (w 0x1c333400f80b6 0x276032805b013a 0x2241d1867b00f9 0x94c007808f013a) (w 0x42007c06500b6 0xe8c00b808f0012 0x3c1a083fb0766 0x2627e806500b6))) (q (q (w 0x11c007c1f70175 0xf412880328023 0x20423c80110ab6 0x740074011807e) (w 0x97c2d480030022 0x16c04782cf05d2 0xe0048065007e 0x94407480e50061)) (q (w 0x154041803303ae 0x1f2007c00b02a6 0x156c15c81e104a2 0x2c400780490326) (w 0xb9c174828d0006 0x11e402d808f059e 0xdcc032803f0102 0xe03483010012)))) (q (q (q (w 0x16a404780e10cdd 0xc02d809f00d2 0xe040877300ca 0x172c1be844f0025) (w 0xeb430140098016 0x3e22785fd089a 0x17f2008c0a90149 0x7e402a401d80ca)) (q (w 0x3c2e1844b0c06 0x110430485a70bfa 0x111c2d384d30bfa 0x5843c4400f803a) (w 0xc611581ba803b 0x3542d481350325 0x11e4101824501a6 0xfe1b9807a807b))) (q (q (w 0x1cf2008c37d0021 0x794046809700be 0x33a023c08b0106 0x63c3c840498456) (w 0x11ac1c0832080ab 0x5a402a84c50a3e 0x941a48221016a 0xcf2012c00b00ce)) (q (w 0x13341c18005005e 0xe0400c405589f2 0xdf400080550442 0xe0c0058005005e) (w 0x33c0f980de80ab 0x8fc0cb81f904ca 0x2cc06b80c903d6 0x95410d82250196))))))) (q (q (q (q (q (q (w 0xcf41be832f0096 0xbc27c84cd00aa 0x96202ac383000a 0x184422885530622) (w 0x3e0078383061e 0x118c00780250031 0xe0413383a903b2 0xc1c06881010532)) (q (w 0xe241be8387078a 0x2c002802f00aa 0x29a002c3490706 0xe0c1e2800f860e) (w 0x574000402586fa 0x6e1be801a805f 0x15607180f300dd 0x242026c7dd0099))) (q (q (w 0x4f434e405b8116 0x182c021817702c2 0x2ac04082510132 0x5e439d40438bce) (w 0x10e02185e70102 0x264057804103c9 0x1cc06385768083 0x7fc2af824f0092)) (q (w 0x189c104860b0086 0xdf400b861d06f2 0x2043da86310602 0x10400180d48087) (w 0x10604c804303ca 0x10602080e70b21 0x10e0e881c70119 0x117a032c1370385)))) (q (q (q (w 0x17fc034c1f90f1a 0x1be1be80130002 0xf1203ec3810a8d 0x155c1be824f0872) (w 0xdf422385528113 0xd0c05a807c811f 0xc1c2ab824f012a 0xdf42a9854d078a)) (q (w 0x246069807480fb 0xdf437080a10171 0x117c04a807d012f 0x93c044808f0122) (w 0xc1c1be83c50aae 0xcdc021407d8aaa 0x117c04a808f00fa 0xf14183824f0112))) (q (q (w 0x362021c55706fa 0x88418284e900d6 0xa7a03ec0c50476 0x1d42a7807d00d2) (w 0x15441e283070016 0xb0c02185570692 0xe042a385550aa6 0x1b8422f406986fa)) (q (w 0x5241be83c5060e 0x1514182829f017a 0x154c161874f0182 0x9c02185570692) (w 0x151c2aa837d00d2 0x1fc03a40438702 0xdf41e283810086 0x113c2a540438aae))))) (q (q (q (q (w 0x155c2a9802500d3 0x961bc837d0086 0xdf4183806f0789 0x1ef4012c025061a) (w 0xdf41e2800f06fa 0x10e22785ca801f 0xdf4012860f001e 0x96005807a801f)) (q (w 0x142007c373001d 0xbc3cb405186fa 0x1be11780ce805f 0x31c035804701b9) (w 0x1430e806f0ad6 0x160400b866500ae 0x13c2ff861b001e 0x1441be80010c1a))) (q (q (w 0xd0c01d40058702 0x8c05a85750d3a 0x110409486a7018e 0x1cc028800f06fa) (w 0xdf43544047800a 0x1040378574809f 0x11040948019018e 0x12c12a82090016)) (q (w 0x13c0398047002e 0x14028800f06fa 0x129a002c3790702 0x19bc012800506fa) (w 0x1572002c37306fa 0x141be85530882 0x31c01780c2800b 0x3c1b980070c1e)))) (q (q (q (w 0x111c0008013000a 0xdf4223840506fa 0x4c0fc87ca802f 0x111c00b806b0002) (w 0x15aa00bc00506fa 0x183c06380070092 0x14007860d06e6 0xdf42ff80010026)) (q (w 0x7e40f2402586f2 0x404c802500d6 0x5c1be8013000a 0x9740308760804b) (w 0xdf4053809b03f2 0xdcc00b802f800a 0x2d42df404186f2 0xec02e8343012e))) (q (q (w 0xee2e485c5046e 0x6607980230031 0x159400c803b0019 0x3c1be85cb018e) (w 0xde4002844f0b92 0x1cc00b804106e6 0x1643ea400d804a 0x1e00381f9003a)) (q (w 0x204003844f0af5 0x141be83810b02 0xdf405f4007801a 0xbc3504007800e) (w 0x1c1bc837306fa 0x1e01f800d0702 0x13e435084a900e1 0x602006c6d9070e)))))) (q (q (q (q (q (w 0x5140d48749005a 0x9141238009001a 0xb8c17780b901aa 0xeac097804d065a) (w 0x8400883bf0776 0x34c04380770406 0x4c0138447000a 0x1c007837d0016)) (q (w 0xdf407b400986f2 0xe0400380090016 0x11402a400986e6 0x240838007000a) (w 0x23c002c3730702 0x26151828c800f 0xdf42a9802f00d1 0xdcc1bc8005000e))) (q (q (w 0x7fc0b08092800b 0x144002808106fa 0xc2003c37d0072 0x1c05f400d819a) (w 0x1b4014400786fa 0x78a007c081020e 0x140b081f70106 0xd2c05a4013800e)) (q (w 0xf4c2e585bf0aca 0xdf40098001089e 0x21c22a40178102 0x660038005040a) (w 0xc8c22e80090785 0x81407080870656 0x7600980808013 0x23404580370519)))) (q (q (q (w 0x94400a817b0dda 0xcc32f83a30006 0x7dc03180350106 0xdf40028081000e) (w 0x19b40004015803a 0x6aa000c01506fa 0x11741d5819300a6 0x21c10283230022)) (q (w 0x1c00c847901c2 0x405b80050102 0x240024011800e 0x40088007016e) (w 0x2400780168013 0x462da8004801f 0x4400781a50079 0x40048081000e))) (q (q (w 0xcac1e1401586fa 0x3c00a80e100ee 0x2400380010022 0x2400586a1000a) (w 0x19ba000c38106fa 0x26040837d0026 0xeac10d84e10d65 0x16a422e86d90146)) (q (w 0x21c102805b060e 0x11e405c801b01c2 0x19c015800106fa 0x20400480070032) (w 0x382005c381000a 0xdf405c800d0b52 0x240058007000a 0x52c00f400b8002))))) (q (q (q (w 0x23402f800301b6 0x21412880fd0432 0x20400380050036 0xe0400580038002) (w 0x21411580ac801b 0x34007c0070036 0x2e00080810016 0x183c04080130085)) (q (w 0xc005c37d0016 0x2040078000801b 0x2e1c0800b001a 0x1c03c80870011) (w 0x2c008800b0002 0x19400580110006 0xde400280010016 0x4086b906e6))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h71 h90 h95 h99 h101 h103 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2241822 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1432 90),Z2859,Z4086⟩,⟨Z542,(R u98 Z1942 98),Z3319,Z542⟩,⟨(R (R Z774 u71 71) u95 95),(R Z2219 u123 123),Z3808,(R (R Z774 u71 71) u95 95)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u127 (R u103 Z2428 103) 127),Z3970,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z195 1),Z1504,(R (R Z2960 u123 123) u125 125),Z4127⟩,⟨Z562,(R u103 Z2039 103),Z3462,Z562⟩,⟨Z790,Z2262,Z3875,Z790⟩,⟨Z1202,(R (R Z2539 u81 81) u114 114),(R Z4017 u23 23),Z1202⟩⟩,⟨⟨Z357,Z1643,(R u63 (R u59 Z3024 59) 63),Z4163⟩,⟨Z622,Z2070,Z3613,Z622⟩,⟨Z814,(R (R Z2326 u101 101) u125 125),Z3916,Z814⟩,⟨Z1274,Z2690,Z4035,Z1274⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1739 98),(R (R Z3122 u123 123) u128 128),(R u65 Z452 65)⟩,⟨Z694,(R u34 Z2137 34),Z3697,Z694⟩,⟨Z961,Z2365,Z3940,Z961⟩,⟨Z1381,Z2782,Z4059,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1447,(R (R Z2883 u55 55) u64 64),Z4099⟩,⟨Z546,(R u98 Z1950 98),Z3335,Z546⟩,⟨Z778,Z2228,Z3827,Z778⟩,⟨(R u18 Z1095 18),(R (R Z2459 u47 47) u64 64),Z3976,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1529,Z2966,Z4135⟩,⟨Z569,(R u103 Z2043 103),Z3467,Z569⟩,⟨Z795,Z2268,Z3881,Z795⟩,⟨(R (R Z1231 u84 84) u86 86),Z2594,(R Z4021 u23 23),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨Z399,(R (R Z1656 u95 95) u128 128),(R u63 (R u59 Z3031 59) 63),Z4167⟩,⟨Z646,Z2096,Z3617,Z646⟩,⟨Z819,Z2332,(R Z3922 u23 23),Z819⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2710,Z4040,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u90 Z497 90),(R u34 Z1812 34),(R (R Z3200 u61 61) u64 64),(R u90 Z497 90)⟩,⟨Z711,(R u98 Z2152 98),Z3739,Z711⟩,⟨(R (R Z967 u81 81) u84 84),Z2371,Z3946,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2804 u86 86) u114 114),Z4065,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1473 u31 31) u61 61),Z2901,Z4116⟩,⟨Z551,(R u103 (R (R Z2008 u71 71) u101 101) 103),Z3412,Z551⟩,⟨Z782,Z2236,Z3848,Z782⟩,⟨(R (R Z1179 u71 71) u95 95),(R Z2484 u128 128),Z3980,(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨(R (R Z244 u71 71) u101 101),(R u90 Z1538 90),(R u90 Z2995 90),Z4140⟩,⟨Z597,(R u103 Z2047 103),Z3496,Z597⟩,⟨Z806,Z2294,(R Z3900 u23 23),Z806⟩,⟨Z1248,(R (R Z2645 u99 99) u123 123),(R Z4026 u23 23),Z1248⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1669 1) 34),(R u59 Z3042 59),(R u1 Z421 1)⟩,⟨Z653,Z2114,Z3632,Z653⟩,⟨Z826,Z2342,Z3927,Z826⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2733,Z4046,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z518,(R u98 Z1839 98),(R (R Z3224 u125 125) u128 128),Z518⟩,⟨Z723,(R u98 Z2160 98),Z3759,Z723⟩,⟨(R u18 Z985 18),(R u127 Z2411 127),Z3955,(R u18 Z985 18)⟩,⟨Z1401,(R u127 (R u103 Z2840 103) 127),Z4071,Z1401⟩⟩⟩,⟨⟨⟨Z161,(R (R Z1499 u95 95) u125 125),(R Z2910 u128 128),Z4121⟩,⟨Z557,Z2025,Z3452,Z557⟩,⟨Z786,Z2256,Z3866,Z786⟩,⟨Z1196,Z2512,Z3995,Z1196⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1606,(R u90 Z3004 90),Z4155⟩,⟨Z615,Z2054,Z3589,Z615⟩,⟨Z810,Z2309,Z3908,Z810⟩,⟨(R u90 Z1265 90),Z2671,(R Z4031 u23 23),(R u90 Z1265 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R u59 Z3081 59),(R u65 Z446 65)⟩,⟨Z659,(R u34 Z2125 34),Z3641,Z659⟩,⟨(R u18 (R u1 Z840 1) 18),Z2358,Z3936,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1341,Z2753,Z4050,Z1341⟩⟩,⟨⟨Z529,(R u34 Z1906 34),(R u127 Z3260 127),Z529⟩,⟨(R (R Z749 u31 31) u47 47),(R u59 Z2186 59),Z3764,(R (R Z749 u31 31) u47 47)⟩,⟨Z1064,(R u127 (R u103 Z2422 103) 127),(R Z3963 u23 23),Z1064⟩,⟨(R u90 Z1424 90),(R u127 Z2847 127),Z4076,(R u90 Z1424 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1433 90),Z2875,Z4091⟩,⟨Z543,(R u98 Z1943 98),Z3327,Z543⟩,⟨(R (R Z775 u71 71) u95 95),(R (R Z2221 u99 99) u123 123),Z3809,(R (R Z775 u71 71) u95 95)⟩,⟨(R u18 Z1087 18),Z2435,Z3971,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1510,(R (R Z2961 u123 123) u125 125),Z4130⟩,⟨Z563,(R u103 Z2040 103),Z3463,Z563⟩,⟨Z791,Z2265,Z3877,Z791⟩,⟨Z1216,(R u34 (R u18 Z2551 18) 34),(R Z4018 u23 23),Z1216⟩⟩,⟨⟨Z395,Z1646,(R u63 (R u59 Z3025 59) 63),Z4164⟩,⟨Z628,Z2076,Z3614,Z628⟩,⟨Z815,Z2329,Z3917,Z815⟩,⟨Z1280,(R (R Z2696 u84 84) u114 114),Z4036,Z1280⟩⟩,⟨⟨Z459,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3177,Z459⟩,⟨Z695,(R u98 Z2145 98),Z3730,Z695⟩,⟨Z962,Z2367,(R Z3943 u23 23),Z962⟩,⟨(R (R Z1389 u95 95) u123 123),Z2787,Z4062,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1469 u31 31) u61 61),(R (R Z2884 u55 55) u64 64),Z4102⟩,⟨Z547,(R u103 (R (R Z2005 u99 99) u101 101) 103),Z3337,Z547⟩,⟨Z779,Z2229,Z3829,Z779⟩,⟨Z1156,(R (R Z2460 u47 47) u64 64),Z3977,Z1156⟩⟩,⟨⟨(R u65 Z225 65),(R u90 Z1532 90),(R Z2989 u26 26),Z4137⟩,⟨Z590,(R u103 Z2044 103),Z3488,Z590⟩,⟨Z796,Z2269,Z3895,Z796⟩,⟨(R (R Z1234 u84 84) u86 86),Z2624,(R Z4023 u23 23),(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1657 u95 95) u128 128),(R u63 (R u59 Z3035 59) 63),(R Z402 u71 71)⟩,⟨Z647,Z2102,Z3618,Z647⟩,⟨Z821,Z2333,Z3923,Z821⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z2721 u55 55) u61 61),Z4041,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z512,(R u34 Z1813 34),(R (R Z3201 u61 61) u64 64),Z512⟩,⟨Z718,(R u98 Z2154 98),Z3741,Z718⟩,⟨(R u18 Z971 18),Z2374,Z3950,(R u18 Z971 18)⟩,⟨Z1394,(R (R Z2805 u86 86) u114 114),Z4066,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1495 u95 95) u125 125),(R Z2906 u128 128),Z4118⟩,⟨Z554,(R u103 (R (R Z2009 u71 71) u99 99) 103),Z3432,Z554⟩,⟨Z783,Z2242,Z3849,Z783⟩,⟨(R (R Z1180 u71 71) u95 95),(R Z2485 u128 128),(R Z3981 u23 23),(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨Z262,(R u90 Z1539 90),(R u90 Z2998 90),Z4141⟩,⟨Z598,Z2051,Z3561,Z598⟩,⟨Z807,(R (R Z2299 u47 47) u61 61),Z3901,Z807⟩,⟨(R Z1259 u26 26),(R (R Z2646 u99 99) u123 123),(R Z4028 u23 23),(R Z1259 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 (R u65 Z1694 65) 98),Z3071,(R u1 Z426 1)⟩,⟨Z656,Z2116,Z3633,Z656⟩,⟨Z827,Z2343,Z3929,Z827⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2747 u101 101) u125 125),Z4047,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z519,(R u98 Z1840 98),(R (R Z3225 u125 125) u128 128),Z519⟩,⟨Z724,Z2170,Z3761,Z724⟩,⟨Z1023,(R u127 (R u103 Z2416 103) 127),Z3958,Z1023⟩,⟨Z1413,(R u127 Z2841 127),Z4073,Z1413⟩⟩⟩,⟨⟨⟨Z185,Z1500,Z2912,Z4122⟩,⟨Z558,Z2028,Z3456,Z558⟩,⟨Z787,Z2257,Z3868,Z787⟩,⟨Z1197,Z2525,Z4005,Z1197⟩⟩,⟨⟨Z302,(R (R Z1629 u31 31) u64 64),(R u90 Z3007 90),Z4156⟩,⟨Z617,Z2056,Z3591,Z617⟩,⟨Z811,Z2315,Z3909,Z811⟩,⟨(R u90 Z1267 90),Z2678,(R Z4032 u23 23),(R u90 Z1267 90)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1731 98),(R (R Z3118 u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z666,(R u34 Z2126 34),Z3661,Z666⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2359,Z3937,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u59 Z1351 59),Z2755,Z4054,(R u59 Z1351 59)⟩⟩,⟨⟨Z531,(R u34 Z1917 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z531⟩,⟨Z757,Z2197,Z3774,Z757⟩,⟨Z1065,(R u127 Z2424 127),Z3964,Z1065⟩,⟨Z1426,(R u127 (R u103 Z2849 103) 127),Z4077,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1436 90),(R (R Z2880 u55 55) u64 64),Z4092⟩,⟨Z544,(R u98 Z1948 98),Z3328,Z544⟩,⟨(R (R Z776 u71 71) u95 95),(R (R Z2222 u99 99) u123 123),Z3823,(R (R Z776 u71 71) u95 95)⟩,⟨(R u18 Z1088 18),(R (R Z2456 u47 47) u64 64),Z3972,(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1516,(R (R Z2964 u123 123) u125 125),Z4131⟩,⟨Z564,(R u103 Z2041 103),Z3464,Z564⟩,⟨Z792,Z2266,Z3878,Z792⟩,⟨Z1217,(R u34 (R u18 Z2557 18) 34),(R Z4019 u23 23),Z1217⟩⟩,⟨⟨Z396,(R (R Z1654 u95 95) u128 128),(R u63 (R u59 Z3029 59) 63),Z4165⟩,⟨Z634,Z2088,Z3615,Z634⟩,⟨Z817,Z2330,Z3918,Z817⟩,⟨(R Z1287 u81 81),(R (R Z2699 u84 84) u114 114),Z4037,(R Z1287 u81 81)⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),Z1799,(R (R Z3198 u61 61) u64 64),(R (R Z484 u2 2) u26 26)⟩,⟨Z700,(R u98 Z2148 98),Z3733,Z700⟩,⟨Z963,Z2369,Z3944,Z963⟩,⟨(R (R Z1390 u95 95) u123 123),Z2793,Z4063,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1470 u31 31) u61 61),Z2897,Z4114⟩,⟨Z548,(R u103 (R (R (R Z2006 u71 71) u99 99) u101 101) 103),Z3339,Z548⟩,⟨Z780,Z2230,Z3831,Z780⟩,⟨Z1162,Z2465,Z3978,Z1162⟩⟩,⟨⟨(R u65 Z226 65),(R u90 Z1533 90),Z2992,Z4138⟩,⟨Z591,(R u103 Z2045 103),Z3493,Z591⟩,⟨Z797,Z2271,Z3896,Z797⟩,⟨Z1235,(R (R Z2641 u99 99) u123 123),(R Z4024 u23 23),Z1235⟩⟩,⟨⟨(R Z404 u71 71),(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3036 59) 63),(R Z404 u71 71)⟩,⟨Z650,Z2103,Z3619,Z650⟩,⟨Z822,Z2339,Z3924,Z822⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2722 u55 55) u61 61),Z4044,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z513,(R u98 Z1836 98),Z3220,Z513⟩,⟨Z720,(R u98 Z2157 98),Z3756,Z720⟩,⟨(R u18 Z981 18),Z2375,Z3951,(R u18 Z981 18)⟩,⟨Z1399,(R u127 Z2834 127),Z4068,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1496 u95 95) u125 125),(R Z2907 u128 128),Z4119⟩,⟨Z555,(R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103),Z3434,Z555⟩,⟨Z784,Z2247,Z3855,Z784⟩,⟨(R (R Z1181 u71 71) u95 95),(R Z2486 u128 128),Z3983,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨Z275,Z1542,(R u90 Z3001 90),Z4149⟩,⟨Z612,Z2052,Z3572,Z612⟩,⟨Z808,(R (R Z2300 u47 47) u61 61),Z3903,Z808⟩,⟨(R u90 Z1262 90),Z2647,(R Z4029 u23 23),(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 (R u65 Z1695 65) 98),(R u59 Z3074 59),(R u65 Z434 65)⟩,⟨Z657,Z2117,Z3637,Z657⟩,⟨Z828,Z2344,Z3930,Z828⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2750 u101 101) u125 125),Z4048,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z522,(R u98 Z1841 98),(R (R Z3226 u125 125) u128 128),Z522⟩,⟨(R (R Z747 u31 31) u47 47),(R u59 Z2173 59),Z3762,(R (R Z747 u31 31) u47 47)⟩,⟨Z1043,(R u127 Z2418 127),Z3959,Z1043⟩,⟨(R u90 Z1421 90),(R u127 Z2843 127),Z4074,(R u90 Z1421 90)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z1502,Z2922,Z4123⟩,⟨Z560,Z2031,Z3458,Z560⟩,⟨Z788,Z2259,Z3873,Z788⟩,⟨Z1199,(R (R Z2537 u81 81) u114 114),Z4011,Z1199⟩⟩,⟨⟨Z305,(R (R Z1630 u31 31) u64 64),(R u63 (R u59 Z3019 59) 63),Z4157⟩,⟨Z618,Z2063,Z3595,Z618⟩,⟨Z812,(R (R Z2323 u101 101) u125 125),Z3912,Z812⟩,⟨(R u90 Z1268 90),Z2679,(R Z4033 u23 23),(R u90 Z1268 90)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),(R u65 Z449 65)⟩,⟨Z670,(R u34 Z2131 34),Z3670,Z670⟩,⟨Z917,Z2361,Z3938,Z917⟩,⟨(R u59 Z1357 59),Z2767,Z4055,(R u59 Z1357 59)⟩⟩,⟨⟨Z539,(R u34 Z1918 34),Z3317,Z539⟩,⟨(R (R Z771 u71 71) u95 95),Z2203,Z3800,(R (R Z771 u71 71) u95 95)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u127 (R u103 Z2425 103) 127),Z3966,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1427,(R u127 Z2850 127),Z4081,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1439,(R (R Z2881 u55 55) u64 64),Z4098⟩,⟨Z545,(R u98 Z1949 98),Z3333,Z545⟩,⟨Z777,Z2223,Z3826,Z777⟩,⟨(R u18 Z1094 18),(R (R Z2458 u47 47) u64 64),Z3975,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u90 Z1527 90),Z2965,Z4132⟩,⟨Z565,(R u103 Z2042 103),Z3465,Z565⟩,⟨Z793,Z2267,Z3879,Z793⟩,⟨Z1218,(R u34 (R u18 Z2561 18) 34),(R Z4020 u23 23),Z1218⟩⟩,⟨⟨Z398,(R (R Z1655 u95 95) u128 128),(R u63 (R u59 Z3030 59) 63),Z4166⟩,⟨Z645,Z2093,Z3616,Z645⟩,⟨Z818,Z2331,Z3919,Z818⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2700,Z4039,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u90 Z491 90),(R u34 Z1810 34),(R (R Z3199 u61 61) u64 64),(R u90 Z491 90)⟩,⟨Z710,(R u98 Z2151 98),Z3735,Z710⟩,⟨(R (R Z964 u81 81) u84 84),Z2370,Z3945,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2802 u86 86) u114 114),Z4064,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1471 u31 31) u61 61),Z2898,Z4115⟩,⟨Z550,(R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103),Z3384,Z550⟩,⟨Z781,Z2233,Z3847,Z781⟩,⟨(R Z1177 u95 95),(R Z2482 u128 128),Z3979,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z1536,Z2994,Z4139⟩,⟨Z592,(R u103 Z2046 103),Z3495,Z592⟩,⟨Z805,Z2276,Z3897,Z805⟩,⟨Z1247,(R Z2642 u123 123),(R Z4025 u23 23),Z1247⟩⟩,⟨⟨(R u1 Z408 1),(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3037 59) 63),(R u1 Z408 1)⟩,⟨Z652,Z2112,Z3620,Z652⟩,⟨Z825,Z2341,Z3925,Z825⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2726 u55 55) u61 61),Z4045,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z517,(R u98 Z1837 98),Z3223,Z517⟩,⟨Z722,(R u98 Z2158 98),Z3758,Z722⟩,⟨(R u18 Z983 18),Z2377,Z3952,(R u18 Z983 18)⟩,⟨Z1400,(R u127 Z2837 127),Z4070,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1497 u95 95) u125 125),(R Z2909 u128 128),Z4120⟩,⟨Z556,Z2011,Z3451,Z556⟩,⟨Z785,Z2252,Z3861,Z785⟩,⟨Z1182,Z2488,Z3987,Z1182⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1545 90),Z3003,Z4154⟩,⟨Z614,Z2053,Z3575,Z614⟩,⟨Z809,Z2303,Z3907,Z809⟩,⟨(R u90 Z1264 90),Z2653,(R Z4030 u23 23),(R u90 Z1264 90)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1720 34),(R u59 Z3075 59),(R u65 Z443 65)⟩,⟨Z658,(R u34 Z2119 34),Z3639,Z658⟩,⟨(R u18 (R u1 Z838 1) 18),Z2345,Z3931,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u90 Z1337 90),(R (R Z2752 u101 101) u125 125),Z4049,(R u90 Z1337 90)⟩⟩,⟨⟨Z524,(R Z1874 u39 39),(R (R Z3227 u125 125) u128 128),Z524⟩,⟨(R (R Z748 u31 31) u47 47),(R u59 Z2180 59),Z3763,(R (R Z748 u31 31) u47 47)⟩,⟨Z1063,(R u127 Z2420 127),Z3960,Z1063⟩,⟨(R u90 Z1423 90),(R u127 (R u103 Z2846 103) 127),Z4075,(R u90 Z1423 90)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z1503,(R (R Z2959 u123 123) u125 125),Z4124⟩,⟨Z561,(R Z2034 u39 39),Z3460,Z561⟩,⟨Z789,Z2261,Z3874,Z789⟩,⟨Z1200,(R (R Z2538 u81 81) u114 114),Z4013,Z1200⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R (R Z1631 u31 31) u64 64),(R u63 (R u59 Z3023 59) 63),Z4162⟩,⟨Z621,Z2064,Z3596,Z621⟩,⟨Z813,(R Z2324 u101 101),Z3915,Z813⟩,⟨(R u90 Z1271 90),Z2681,Z4034,(R u90 Z1271 90)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),(R u65 Z450 65)⟩,⟨Z671,(R u34 Z2132 34),Z3690,Z671⟩,⟨Z960,Z2363,Z3939,Z960⟩,⟨(R Z1362 u31 31),Z2781,Z4056,(R Z1362 u31 31)⟩⟩,⟨⟨Z541,(R u34 Z1924 34),Z3318,Z541⟩,⟨(R Z773 u95 95),Z2209,Z3801,(R Z773 u95 95)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u127 Z2427 127),Z3968,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1430,(R u127 (R u103 Z2852 103) 127),Z4082,Z1430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
