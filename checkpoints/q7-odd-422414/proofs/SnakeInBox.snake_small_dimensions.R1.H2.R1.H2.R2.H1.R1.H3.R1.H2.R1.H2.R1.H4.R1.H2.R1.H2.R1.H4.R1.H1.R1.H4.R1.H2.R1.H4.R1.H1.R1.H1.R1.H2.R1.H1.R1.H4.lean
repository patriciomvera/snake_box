import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2573788 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (lf 11342766217) (lf 15906513101) (lf 132506789404841)) (node (node (lf 43433863536651) (lf 100065222246416) (lf 43433863536651) (lf 43433863536651)) (lf 62125695688721) (lf 133605361361107) (lf 64329148424243)) (node (node (lf 30238247673863) (lf 123157516910646) (lf 30238247673863) (lf 30238247673863)) (lf 31339772813337) (lf 66526426767385) (lf 1711438235534458972)) (node (lf 1286173) (lf 56630151012359) (lf 9298167940976408625308) (lf 3440943))) (node (node (node (lf 13355786375) (lf 3457387) (lf 13355786375) (lf 13355786375)) (lf 10994520702001000833034) (lf 114363102445710) (lf 130307900334283)) (node (node (lf 26939175854089) (lf 117657945423896) (lf 26939175854089) (lf 26939175854089)) (lf 132503030800529) (lf 7852433429) (lf 68727329415253)) (node (node (lf 963870385950048390) (lf 138550948364346) (lf 963870385950048390) (lf 963870385950048390)) (lf 16711622825) (lf 9150562459341049888920) (lf 3162371)) (node (lf 53328528744465) (lf 5973352521) (lf 106390194929469984315408416) (lf 3391803))) (node (node (node (lf 756688309946753158) (lf 3391859) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315234859) (lf 62128917192721) (lf 13429788191944845393964)) (node (node (lf 6493974569610265067656) (lf 126454307012636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619585683) (lf 52232775720983) (lf 2040023)) (node (node (lf 84628054252200188107210772) (lf 136353804124246) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1532085) (lf 990912328639266970) (lf 3408135)) (node (lf 1482921) (lf 58829174317131) (lf 16242229475) (lf 3375433))) (node (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (lf 11142112670088899674126) (lf 8265082710607389065360) (lf 62129454063665)) (node (node (lf 14161240211) (lf 1982578) (lf 14161240211) (lf 14161240211)) (lf 1482901) (lf 14430036119) (lf 70926621024313)) (node (node (lf 50029725442059) (lf 133056342933606) (lf 50029725442059) (lf 50029725442059)) (lf 1515697) (lf 123709890978005) (lf 3522845)) (node (lf 100617059360903) (lf 981897982156300426) (lf 15504007335) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3408231) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 43435743043599) (lf 1117024664621465800)) (node (node (lf 96216999387275) (lf 119856431841296) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526737) (lf 133605361344659) (lf 1666395641519685682)) (node (node (lf 47832446984199) (lf 133053121708086) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136281) (lf 123709622509769) (lf 16980484317)) (node (lf 10478164982626875817996) (lf 118211393167559) (lf 6376087639) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 62127843434573) (lf 129758144315562)) (node (node (lf 26939175837705) (lf 128653061865496) (lf 26939175837705) (lf 26939175837705)) (lf 32439284441139) (lf 14295916693) (lf 13724918087124272185396)) (node (node (lf 48929945346069) (lf 126457662455886) (lf 48929945346069) (lf 48929945346069)) (lf 1531963) (lf 12765570287955625001034) (lf 3227907)) (node (lf 123705863938201) (lf 14027399367) (lf 123709622460577) (lf 3522875))) (node (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (lf 1417387) (lf 132505178595529) (lf 132507057873069)) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (lf 1089973376620331187) (lf 47834326425623) (lf 1990839)) (node (node (lf 101715094462601) (lf 128657491050586) (lf 101715094462601) (lf 101715094462601)) (lf 16980074677) (lf 68725987057755) (lf 3244303)) (node (lf 56628003282983) (lf 50033081278475) (lf 57731273482279) (lf 3359055))) (node (node (node (lf 13624500363) (lf 3506557) (lf 13624500363) (lf 13624500363)) (lf 97318524510351) (lf 50033618231379) (lf 13577380161131920359472)) (node (node (lf 29139004497941) (lf 117659421818926) (lf 29139004497941) (lf 29139004497941)) (lf 34638441930791) (lf 48934106603545) (lf 13872528070710125068344)) (node (node (lf 10404224881745549475850) (lf 133056611369066) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 12349472928) (lf 139103053766869) (lf 3195173)) (node (lf 1035927981531660455) (lf 5436448843) (lf 66528037642343) (lf 3440987)))) (node (node (node (node (lf 2617368583) (lf 3539303) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 12322848423038629232654) (lf 1117024664621220008)) (node (node (lf 113811198713999) (lf 131951059927056) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 1089990970819895442) (lf 16309313747)) (node (node (lf 100615582834823) (lf 117660227125306) (lf 100615582834823) (lf 100615582834823)) (lf 11511308765289616048152) (lf 119311441666201) (lf 778303)) (node (lf 10537361557) (lf 118211393151111) (lf 53332690051161) (lf 3424567))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (lf 129204361715851) (lf 62128917192783) (lf 62129722712141)) (node (node (lf 44533509529617) (lf 138548666662936) (lf 44533509529617) (lf 44533509529617)) (lf 32439284424723) (lf 16443482325) (lf 139104933028053)) (node (node (lf 48929945346057) (lf 136353267253326) (lf 48929945346057) (lf 48929945346057)) (lf 1414164371814563866) (lf 121510733439179) (lf 3326211)) (node (lf 10805780625) (lf 14564335817) (lf 123709555343520) (lf 3195205))) (node (node (node (lf 2885804043) (lf 3424633) (lf 2885804043) (lf 2885804043)) (lf 1417357) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 10134659219) (lf 1523770) (lf 10134659219) (lf 10134659219)) (lf 3825639475) (lf 12617996332616565440534) (lf 1117025763931635894)) (node (node (lf 7969822190145161576596) (lf 126458870415456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1417373) (lf 68725718605853) (lf 3522833)) (node (lf 56628540203047) (lf 12175328519691929477130) (lf 1612345848116297766) (lf 3490127))) (node (node (node (lf 918828891648401546) (lf 3408255) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768688270) (lf 63228026216531) (lf 132506789224625)) (node (node (lf 99516339658901) (lf 131953073193006) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579666835947558) (lf 66526426882121) (lf 16712016057)) (node (node (lf 120407060603019) (lf 136355548954736) (lf 120407060603019) (lf 120407060603019)) (lf 1745101) (lf 139103053766813) (lf 3162411)) (node (lf 3288670247) (lf 6241787981) (lf 66527500754985) (lf 3318163)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3342697) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 32438747488267) (lf 113813078204559) (lf 1630362445917470794)) (node (node (lf 927820697673220230) (lf 1245208) (lf 927820697673220230) (lf 927820697673220230)) (lf 16174686381) (lf 5704933397) (lf 2007157)) (node (node (lf 819738705199775878) (lf 128655343566906) (lf 819738705199775878) (lf 819738705199775878)) (lf 16711622839) (lf 136904298930377) (lf 8658067553)) (node (lf 1318945) (lf 1646665) (lf 106390194929471084095537232) (lf 3211577))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (lf 1053937981860438154) (lf 53331750395921) (lf 68727060930637)) (node (node (lf 97316511015049) (lf 113260167282716) (lf 97316511015049) (lf 97316511015049)) (lf 11289920815357093109778) (lf 52232775721043) (lf 1135041812513849524)) (node (node (lf 48932092846101) (lf 126458199326806) (lf 48932092846101) (lf 48932092846101)) (lf 12550824091) (lf 120960977617098) (lf 3482023)) (node (lf 1008894837687255184) (lf 14564270217) (lf 194620672491619) (lf 3342661))) (node (node (node (lf 5033517067) (lf 3539321) (lf 5033517067) (lf 5033517067)) (lf 26941189349391) (lf 123709085524113) (lf 1135039063399170220)) (node (node (lf 10403111059) (lf 1835104) (lf 10403111059) (lf 10403111059)) (lf 1482931) (lf 119311441649815) (lf 66528306077785)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 1135009372759752860) (lf 53332555702301) (lf 3522841)) (node (lf 96218610196615) (lf 129207314800843) (lf 15638257863) (lf 3359063))) (node (node (node (lf 43431850270731) (lf 3539327) (lf 43431850270731) (lf 43431850270731)) (lf 26941189365777) (lf 12470404365078758055954) (lf 132506722107568)) (node (node (lf 954862087519273109) (lf 102266795671606) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416639143) (lf 66526426865689) (lf 68727329366109)) (node (node (lf 837755303000948874) (lf 138555109113976) (lf 837755303000948874) (lf 837755303000948874)) (lf 56630151028807) (lf 123709890863261) (lf 3391789)) (node (lf 7046832169) (lf 14027432139) (lf 13282196222757367775272) (lf 3473761))))) (node (node (node (node (node (lf 141838208024582) (lf 3309923) (lf 141838208024582) (lf 141838208024582)) (lf 15637749927) (lf 15906611405) (lf 136905372803273)) (node (node (lf 43433863536647) (lf 102264245534736) (lf 43433863536647) (lf 43433863536647)) (lf 62125695672337) (lf 120410819158163) (lf 63228563054643)) (node (node (lf 47830433718279) (lf 126456051843126) (lf 47830433718279) (lf 47830433718279)) (lf 66524279136309) (lf 123709622509781) (lf 139104664527069)) (node (lf 15944730714125) (lf 56630687883271) (lf 6510338139) (lf 3457327))) (node (node (node (lf 10134610055) (lf 3506539) (lf 10134610055) (lf 10134610055)) (lf 10994736874783114616842) (lf 113813011087502) (lf 130307900137643)) (node (node (lf 26940249612303) (lf 119856968712216) (lf 26940249612303) (lf 26940249612303)) (lf 16174686353) (lf 14564368595) (lf 68727329415221)) (node (node (lf 1253401) (lf 117661569302606) (lf 1253401) (lf 1253401)) (lf 16711622809) (lf 1794139) (lf 3187075)) (node (lf 1297054836503805968) (lf 7047094345) (lf 123709890961617) (lf 3440955))) (node (node (node (lf 900803498022609030) (lf 3424627) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315267629) (lf 123709085573325) (lf 13429788193594314162220)) (node (node (lf 7674638256168252850316) (lf 128653330300956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213631667) (lf 48934106488855) (lf 2039991)) (node (node (lf 84628054252200188107210760) (lf 138552827412566) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1532077) (lf 120410617757850) (lf 3424519)) (node (lf 1482925) (lf 58829979623499) (lf 16242262243) (lf 3162443))) (node (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (lf 11142112670088899641358) (lf 8855378520966094717072) (lf 13577380161132188991568)) (node (node (lf 14161436819) (lf 2031736) (lf 14161436819) (lf 14161436819)) (lf 2007221) (lf 972895731106496662) (lf 66527500640313)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 1515681) (lf 123709890977997) (lf 3178785)) (node (lf 127005875364007) (lf 1053955576194228362) (lf 15503777959) (lf 3539287)))) (node (node (node (node (lf 9799024774) (lf 3424615) (lf 9799024774) (lf 9799024774)) (lf 15637881001) (lf 12322848423588720623686) (lf 1117024664621465768)) (node (node (lf 113809185431691) (lf 123154966773776) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849709) (lf 1089990970954121427) (lf 1666395090623021106)) (node (node (lf 10256777027746147745798) (lf 136351656640566) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 66524279119897) (lf 136904298930391) (lf 139104597410012)) (node (lf 10478164982626875768844) (lf 127007486189767) (lf 6376087631) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (lf 129205167038635) (lf 53331750412361) (lf 129207784521898)) (node (node (lf 44531361882121) (lf 131951596797976) (lf 44531361882121) (lf 44531361882121)) (lf 63225610018867) (lf 14832836821) (lf 13724936101522781667380)) (node (node (lf 31338296188951) (lf 128656685744206) (lf 31338296188951) (lf 31338296188951)) (lf 32439015923739) (lf 12765570287955625000986) (lf 3260675)) (node (lf 10805813393) (lf 14564270279) (lf 123709823844560) (lf 3350935))) (node (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (lf 15906218155) (lf 132506252353743) (lf 139104127639757)) (node (node (lf 1812127763) (lf 138548935098396) (lf 1812127763) (lf 1812127763)) (lf 1089971177462849682) (lf 12617996333166656897094) (lf 1892567)) (node (node (lf 101715631349909) (lf 131956025983066) (lf 101715631349909) (lf 101715631349909)) (lf 16980074669) (lf 53332555816989) (lf 3375377)) (node (lf 30239321546759) (lf 58829174300683) (lf 57731273252903) (lf 3408207))) (node (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (lf 97318524477583) (lf 63227757764691) (lf 132507057856721)) (node (node (lf 46731190542357) (lf 123156980039726) (lf 46731190542357) (lf 46731190542357)) (lf 34638441930775) (lf 53332287348809) (lf 13872528070709319761976)) (node (node (lf 10404369013426299748362) (lf 136355146301546) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 178126521466952) (lf 121510733455517) (lf 3227941)) (node (lf 1035923583082487942) (lf 6241755211) (lf 62129454243913) (lf 3473755)))) (node (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 114912858300615) (lf 1925227)) (node (node (lf 113811198697611) (lf 133050571571216) (lf 113811198697611) (lf 113811198697611)) (lf 11879702673) (lf 1089990970954113170) (lf 16309313715)) (node (node (lf 118207768879239) (lf 119859250413626) (lf 118207768879239) (lf 118207768879239)) (lf 12416639157) (lf 136904298930389) (lf 210015311609918)) (node (lf 10537361549) (lf 127007486173319) (lf 53332690051153) (lf 3473719))) (node (node (node (lf 13745036271623) (lf 3408241) (lf 13745036271623) (lf 13745036271623)) (lf 129205167022219) (lf 53331750412305) (lf 62129722712109)) (node (node (lf 82208726765350394861289480) (lf 1277980) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 63225878470707) (lf 14832803989) (lf 136905641074869)) (node (node (lf 48932092846103) (lf 138552290541646) (lf 48932092846103) (lf 48932092846103)) (lf 1414162721943142426) (lf 121510733439131) (lf 3350935)) (node (lf 123705863905425) (lf 15638077641) (lf 1013430876934635680) (lf 3227973))) (node (node (node (lf 5033287691) (lf 3449251) (lf 5033287691) (lf 5033287691)) (lf 1941677) (lf 123709085556881) (lf 132507057627309)) (node (node (lf 10403094675) (lf 1687630) (lf 10403094675) (lf 10403094675)) (lf 7852204085) (lf 119311441748167) (lf 2039929)) (node (node (lf 7969822186296669536392) (lf 128657893703776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 2072749) (lf 68725987057749) (lf 3277079)) (node (lf 56628003266567) (lf 120410416455883) (lf 1612345848116068390) (lf 3539279))) (node (node (node (lf 918828892453707914) (lf 3441023) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768655502) (lf 50033618214931) (lf 132506990739664)) (node (node (lf 117108525703317) (lf 133052584837166) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835947542) (lf 66526426882073) (lf 16711884985)) (node (node (lf 120409073885339) (lf 138554572243056) (lf 120409073885339) (lf 120409073885339)) (lf 14228750536) (lf 139103322218709) (lf 3244331)) (node (lf 3825541159) (lf 7315529805) (lf 66528037642313) (lf 3375457)))) (node (node (node (node (lf 9597689991) (lf 3359083) (lf 9597689991) (lf 9597689991)) (lf 58827831894059) (lf 114363102478534) (lf 1630362445917470762)) (node (node (lf 1187857) (lf 95667712540696) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 6241853525) (lf 68727597867123)) (node (node (lf 963853893275631750) (lf 131953878499386) (lf 963853893275631750) (lf 963853893275631750)) (lf 12416622745) (lf 123709622395033) (lf 8658034801)) (node (lf 18143888220177) (lf 5436416071) (lf 106390194929471084095537184) (lf 3277113))) (node (node (node (lf 92919001391241) (lf 3506545) (lf 92919001391241) (lf 92919001391241)) (lf 1053944578930204810) (lf 62128917192777) (lf 68727060930605)) (node (node (lf 97317584773263) (lf 117658213859356) (lf 97317584773263) (lf 97317584773263)) (lf 102816619602099) (lf 48934106587207) (lf 1135043461982617780)) (node (node (lf 48932092911641) (lf 128657222615126) (lf 48932092911641) (lf 48932092911641)) (lf 12550758555) (lf 990912328639266970) (lf 3514795)) (node (lf 368681) (lf 15638012041) (lf 194621209362531) (lf 3162439))) (node (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (lf 26941189316623) (lf 132505178546321) (lf 1974385)) (node (node (lf 12013723795) (lf 1884262) (lf 12013723795) (lf 12013723795)) (lf 12148170901) (lf 14564384919) (lf 66528306077753)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 4228341815) (lf 68725987057693) (lf 3244315)) (node (lf 127005338443943) (lf 120410416439435) (lf 15638257831) (lf 3408215))) (node (node (node (lf 25839664226311) (lf 83572547584016) (lf 25839664226311) (lf 25839664226311)) (lf 62125695688749) (lf 12470512451469814947858) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 113261912113206) (lf 1237015) (lf 1237015)) (lf 12282290327) (lf 66526963769417) (lf 14020102025498824900700)) (node (lf 981870491076804746) (lf 56630687899719) (lf 139103322218653) (lf 3522861)) (node (lf 7046897705) (lf 14832738507) (lf 13282196226605859799080) (lf 3490145))))) (node (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 1695823) (lf 136905372803241)) (node (node (lf 9961593089371192508422) (lf 113259361976336) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 62125695639569) (lf 133605361377491) (lf 1666395641519816786)) (node (node (lf 47832447000599) (lf 128655075131446) (lf 47832447000599) (lf 47832447000599)) (lf 31339772715033) (lf 136903762043093) (lf 16980549869)) (node (lf 10477894764999764770828) (lf 12027664488512367419398) (lf 6510338135) (lf 3506479))) (node (node (node (lf 11208351879) (lf 3539307) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 1712209) (lf 129758144512202)) (node (node (lf 44532435656719) (lf 123155503644696) (lf 44532435656719) (lf 44532435656719)) (lf 8855234388183685070992) (lf 14832804051) (lf 68727597867093)) (node (node (lf 13745439023113) (lf 119860592590926) (lf 13745439023113) (lf 13745439023113)) (lf 136901614182553) (lf 51133398212635) (lf 3195139)) (node (lf 88521223381137) (lf 7047159881) (lf 123709890961569) (lf 3473723))) (node (node (node (lf 900812294115631238) (lf 3473779) (lf 900812294115631238) (lf 900812294115631238)) (lf 11068532859376786292748) (lf 132505178595533) (lf 139104396091627)) (node (node (lf 7674638256168252850312) (lf 131951865233436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133603213598867) (lf 52232641470535) (lf 1990887)) (node (node (lf 84628054252200188107194376) (lf 123159932829786) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1532061) (lf 1810525) (lf 3522823)) (node (lf 12081004712) (lf 58829040082955) (lf 1892455) (lf 3195211))) (node (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (lf 11142112669538808283150) (lf 8855446076609772716176) (lf 13577380161132188991536)) (node (node (lf 7748434236364146507923) (lf 2064508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 1777753) (lf 13872528070710125199448)) (node (node (lf 50031738707987) (lf 138553901154406) (lf 50031738707987) (lf 50031738707987)) (lf 1450145) (lf 139103322218715) (lf 3244321)) (node (lf 127005338427527) (lf 1053962173263995018) (lf 1044962122311188646) (lf 3359067)))) (node (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 12322848423588720623630) (lf 1080992019110232232)) (node (node (lf 96216999387271) (lf 126453501706256) (lf 96216999387271) (lf 96216999387271)) (lf 11879702697) (lf 981902380739747986) (lf 16443662563)) (node (node (lf 100615582834835) (lf 138550679928886) (lf 100615582834835) (lf 100615582834835)) (lf 66524279021593) (lf 123709622509721) (lf 1056863)) (node (lf 10805813403) (lf 113812943986823) (lf 6376054863) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 62127843434569) (lf 1941613)) (node (node (lf 44533509398541) (lf 133051108442136) (lf 44533509398541) (lf 44533509398541)) (lf 63225878454323) (lf 16443449557) (lf 139104664576213)) (node (node (lf 48930482233367) (lf 131955220676686) (lf 48930482233367) (lf 48930482233367)) (lf 1414164371814629418) (lf 12765570287955624935450) (lf 3285391)) (node (lf 123705863938193) (lf 15638012103) (lf 123709823844512) (lf 3547567))) (node (node (node (lf 5033271307) (lf 3375481) (lf 5033271307) (lf 5033271307)) (lf 1450157) (lf 123709085573265) (lf 139104127639725)) (node (node (lf 5570224147) (lf 1425454) (lf 5570224147) (lf 5570224147)) (lf 1089973376486105234) (lf 12617996333166656897046) (lf 1892535)) (node (node (lf 6789122479188201341064) (lf 136354072559706) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482909) (lf 68725718605909) (lf 3457297)) (node (lf 56628540153895) (lf 12175256455500821782538) (lf 56631493189671) (lf 3440975))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (lf 96218744414351) (lf 63228026200147) (lf 132507057856689)) (node (node (lf 86321931657363) (lf 126455514972206) (lf 86321931657363) (lf 86321931657363)) (lf 34638307680279) (lf 66526963769431) (lf 16712114393)) (node (node (lf 102814874558611) (lf 138554169589866) (lf 102814874558611) (lf 102814874558611)) (lf 1679561) (lf 139103053766861) (lf 3309861)) (node (lf 1035927981128999046) (lf 7315497035) (lf 62129454243881) (lf 3490139)))) (node (node (node (node (lf 4764917767) (lf 3211625) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 114912858300559) (lf 59930565173291)) (node (node (lf 113811198697607) (lf 136349106503696) (lf 113811198697607) (lf 113811198697607)) (lf 16174686383) (lf 1744981) (lf 16309182643)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 12416639145) (lf 123709622493337) (lf 8658067577)) (node (lf 14832345237) (lf 1035941177416278150) (lf 53332690051105) (lf 3506487))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 22541666230281) (lf 22541666230281)) (lf 837765199746654346) (lf 62127843434513) (lf 68726792478797)) (node (node (lf 82209907356971112272592904) (lf 100066027552796) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 63225610002451) (lf 9003002018649834406036) (lf 139104664330421)) (node (node (lf 31337759285257) (lf 119861129461846) (lf 31337759285257) (lf 31337759285257)) (lf 11584834533905444192282) (lf 121510733373595) (lf 3416479)) (node (lf 15100813465) (lf 14027399305) (lf 1859683) (lf 3260741))) (node (node (node (lf 2885902347) (lf 3473785) (lf 2885902347) (lf 2885902347)) (lf 1433647) (lf 132505178579089) (lf 1080994218401956012)) (node (node (lf 12013707411) (lf 1753174) (lf 12013707411) (lf 12013707411)) (lf 7852171285) (lf 14564384979) (lf 70926621122665)) (node (node (lf 7969822190145161576584) (lf 131956428636256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 2072733) (lf 53332555767837) (lf 3375385)) (node (lf 56628540137479) (lf 129206509478091) (lf 1612345298024710182) (lf 3162451))) (node (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (lf 96218677297294) (lf 63227757748243) (lf 132506990739632)) (node (node (lf 810733705035423890) (lf 136351119769646) (lf 810733705035423890) (lf 810733705035423890)) (lf 11437260579666835849238) (lf 66526963769429) (lf 1121530463204868280)) (node (node (lf 120409073868947) (lf 136355683172466) (lf 120409073868947) (lf 120409073868947)) (lf 1630279) (lf 123709890928797) (lf 3309867)) (node (lf 7046766631) (lf 5436448781) (lf 66528037642281) (lf 3408225)))) (node (node (node (node (lf 10134560903) (lf 3391851) (lf 10134560903) (lf 10134560903)) (lf 58827026554891) (lf 936862535504150670) (lf 1630362445917274154)) (node (node (lf 26939175854093) (lf 102264782405656) (lf 26939175854093) (lf 26939175854093)) (lf 11879653521) (lf 7852466261) (lf 66528306159701)) (node (node (lf 963870386017198226) (lf 133053390143546) (lf 963870386017198226) (lf 963870386017198226)) (lf 16711622837) (lf 136904298930329) (lf 8658034785)) (node (lf 53328528777241) (lf 5973286983) (lf 106390194929471084095471648) (lf 3309881))) (node (node (node (lf 110511187435657) (lf 3539313) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 53331750363153) (lf 68726792233005)) (node (node (lf 114909770817679) (lf 119857237147676) (lf 114909770817679) (lf 114909770817679)) (lf 100617462112403) (lf 48934106587159) (lf 2040051)) (node (node (lf 84626873552489231146975240) (lf 131955757547606) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 102816351084699) (lf 120960977617050) (lf 3547567)) (node (lf 160532187676712) (lf 8560262142083443769480) (lf 194621209395299) (lf 3211591))) (node (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (lf 34637770743847) (lf 132506252353681) (lf 62129722695729)) (node (node (lf 14161207443) (lf 1917034) (lf 14161207443) (lf 14161207443)) (lf 1515701) (lf 14430134471) (lf 66528305946681)) (node (node (lf 50029725442067) (lf 128658296356966) (lf 50029725442067) (lf 50029725442067)) (lf 4228341807) (lf 68725718556701) (lf 3277083)) (node (lf 100616656707719) (lf 129206509461643) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 43431850270727) (lf 85771570872336) (lf 43431850270727) (lf 43431850270727)) (lf 26941189333009) (lf 12470512453668838203410) (lf 1990771)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 828762948696850582) (lf 53332287234073) (lf 1711438235534524524)) (node (lf 981886983818403986) (lf 56630687948871) (lf 9298167940976811344076) (lf 3359023)) (node (lf 11879653543) (lf 15906480331) (lf 136905372803303) (lf 3514795))))) (node (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 44535523106831) (lf 132506789159081)) (node (node (lf 9961593105863866925062) (lf 117657408552976) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 11879702701) (lf 120410953375891) (lf 1666395641519816754)) (node (node (lf 47832446984211) (lf 131953610063926) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136297) (lf 119311441764505) (lf 16980549853)) (node (lf 10478164982626875818004) (lf 12027736550504451858438) (lf 6510338127) (lf 3522863))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (lf 96218878664843) (lf 53331750412365) (lf 129758144512170)) (node (node (lf 44533509398543) (lf 126454038577176) (lf 44533509398543) (lf 44533509398543)) (lf 1466419) (lf 16443416787) (lf 68727597867061)) (node (node (lf 31337759301653) (lf 123159127523406) (lf 31337759301653) (lf 31337759301653)) (lf 9150418326558640242840) (lf 50033349713947) (lf 3219847)) (node (lf 10805813401) (lf 99135754527527676485877768) (lf 123709890896033) (lf 3506491))) (node (node (node (lf 900812294652502150) (lf 3539315) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686315) (lf 123709085573321) (lf 132507057873101)) (node (node (lf 7674638256168252833928) (lf 133051376877596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 837769598330101906) (lf 52232641470487) (lf 1990871)) (node (node (lf 101715094462613) (lf 126458467762266) (lf 101715094462613) (lf 101715094462613)) (lf 2072763) (lf 53332555817037) (lf 3211535)) (node (lf 1368103) (lf 58829979639883) (lf 57731273482311) (lf 3342667))) (node (node (node (lf 13624369291) (lf 3473789) (lf 13624369291) (lf 13624369291)) (lf 97318524510375) (lf 1728595) (lf 13577380161132188794928)) (node (node (lf 15944596496403) (lf 100067235512366) (lf 15944596496403) (lf 15944596496403)) (lf 31339772796967) (lf 53332287348821) (lf 13872528070710125199416)) (node (node (lf 50031738707979) (lf 131957099724906) (lf 50031738707979) (lf 50031738707979)) (lf 12416589985) (lf 123709890977949) (lf 3178789)) (node (lf 819750800968704134) (lf 1679437) (lf 1908841) (lf 3391835)))) (node (node (node (node (lf 1543626759) (lf 3506535) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 12322848423588720590862) (lf 1117020816129196200)) (node (node (lf 113809185431687) (lf 128652524994576) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 1089988771796639890) (lf 16443662547)) (node (node (lf 118207768879251) (lf 113262180548666) (lf 118207768879251) (lf 118207768879251)) (lf 11511025036863824265240) (lf 136903762043081) (lf 1056831)) (node (lf 121506840682651) (lf 127008023109831) (lf 1843297) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167055019) (lf 44535523123217) (lf 68727060930667)) (node (node (lf 44533509398537) (lf 136349643374616) (lf 44533509398537) (lf 44533509398537)) (lf 63225475784723) (lf 14564368533) (lf 134706483601589)) (node (node (lf 31337759301641) (lf 133054732320846) (lf 31337759301641) (lf 31337759301641)) (lf 1414164371814629402) (lf 12765570287405265141786) (lf 3293443)) (node (lf 15100813469) (lf 13490512009) (lf 123709823778976) (lf 3178821))) (node (node (node (lf 1812062219) (lf 3408249) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 132505178595473) (lf 139104396091597)) (node (node (lf 3422773267) (lf 1490998) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 12617996333166656798742) (lf 1761463)) (node (node (lf 7969714099905612644488) (lf 138553095848026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 2072757) (lf 68725718605901) (lf 3490065)) (node (lf 30239724199943) (lf 12175328513094859710474) (lf 1612345848116297798) (lf 3457359))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (lf 96768768688294) (lf 63227623530515) (lf 132507057660081)) (node (node (lf 117108257235091) (lf 128654538260526) (lf 117108257235091) (lf 117108257235091)) (lf 30239992635415) (lf 53332287348761) (lf 16712016089)) (node (node (lf 120407060603027) (lf 133057014022256) (lf 120407060603027) (lf 120407060603027)) (lf 1745097) (lf 121510733389981) (lf 3326245)) (node (lf 1384489) (lf 5167996941) (lf 66527500755017) (lf 3539291)))) (node (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 114912858267791) (lf 59930564976683)) (node (node (lf 783705509597364358) (lf 138548129792016) (lf 783705509597364358) (lf 783705509597364358)) (lf 11879686289) (lf 5973385299) (lf 1099011914909499570)) (node (node (lf 118209782145171) (lf 126456320278586) (lf 118209782145171) (lf 118209782145171)) (lf 12416639129) (lf 136903762026649) (lf 8658067569)) (node (lf 8117288054694580748428) (lf 1035945575462789254) (lf 53332555735073) (lf 3522871))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430763) (lf 62128917192781) (lf 68726792478765)) (node (node (lf 82209907429036952849072136) (lf 102265050841116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225878437907) (lf 1761367) (lf 1117027414004367540)) (node (node (lf 48929945329673) (lf 123159664394326) (lf 48929945329673) (lf 48929945329673)) (lf 12550824107) (lf 120410684874907) (lf 3449251)) (node (lf 15100813457) (lf 15638143177) (lf 63229100089443) (lf 3293509))) (node (node (node (lf 5033385995) (lf 3506553) (lf 5033385995) (lf 5033385995)) (lf 26941189349415) (lf 132506252353737) (lf 1135037413930401964)) (node (node (lf 14161191059) (lf 1785946) (lf 14161191059) (lf 14161191059)) (lf 11363716797751741530132) (lf 14564384967) (lf 70926621122649)) (node (node (lf 7969822190145161560200) (lf 133055940280416) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980025501) (lf 68725987057741) (lf 3490073)) (node (lf 100617059377319) (lf 129207314784459) (lf 15638257891) (lf 3342675))) (node (node (node (lf 25839664226315) (lf 3506559) (lf 25839664226315) (lf 25839664226315)) (lf 1450033) (lf 63228026183699) (lf 132506990543024)) (node (node (lf 954862087519248530) (lf 138550143057966) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579116744491030) (lf 53332287332377) (lf 2072701)) (node (node (lf 120409073868939) (lf 138554706460786) (lf 120409073868939) (lf 120409073868939)) (lf 47834058006599) (lf 139103322218701) (lf 3326251)) (node (lf 3825606697) (lf 7315628109) (lf 62129453998121) (lf 3440993)))) (node (node (node (node (lf 11208302727) (lf 3441003) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 114363102478478) (lf 1630361895557480490)) (node (node (lf 44531361898509) (lf 113259898847256) (lf 44531361898509) (lf 44531361898509)) (lf 16174686377) (lf 7852499029) (lf 66528306159669)) (node (node (lf 963870386017198214) (lf 136351925076026) (lf 963870386017198214) (lf 963870386017198214)) (lf 12416524441) (lf 136903761928345) (lf 8657969249)) (node (lf 53328528777233) (lf 7047028807) (lf 106390194929471083827036192) (lf 3359035))) (node (node (node (lf 110512261243017) (lf 3359091) (lf 110512261243017) (lf 110512261243017)) (lf 3020251149) (lf 62127843385361) (lf 13429734148749316948012)) (node (node (lf 114910844559497) (lf 123155772080156) (lf 114910844559497) (lf 114910844559497)) (lf 133603213615283) (lf 52232775721031) (lf 2040039)) (node (node (lf 84628054144109948558278664) (lf 133055269191766) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 102816283967642) (lf 120960977551514) (lf 3383707)) (node (lf 1417385) (lf 1663051) (lf 15705358563) (lf 3260743))) (node (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (lf 11142112670088899674150) (lf 8855446076609906966728) (lf 62129722499121)) (node (node (lf 12013756563) (lf 1966192) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 14430134423) (lf 70926621024345)) (node (node (lf 32437539397643) (lf 131956831289446) (lf 32437539397643) (lf 32437539397643)) (lf 4228309039) (lf 68725718491165) (lf 3490077)) (node (lf 127005875314855) (lf 129207314768011) (lf 15504007367) (lf 3473751))) (node (node (node (lf 43433863553039) (lf 1179664) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688745) (lf 120410953392339) (lf 64329148555315)) (node (node (lf 47830433718291) (lf 119858981978166) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 66526963769369) (lf 1711438235534524508)) (node (lf 981886983818403978) (lf 47834057990151) (lf 9298154428528259072156) (lf 3408175)) (node (lf 12416524455) (lf 14832771277) (lf 132506789404873) (lf 3539297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ee445828111d5 0x25f621885870815 0x107a4bfc3b106e5 0x2a4c0c4230752) (w 0x21bc40349838226 0x261e2f488da930b 0x202c4c4c8530f01 0x25442f489589317)) (q (w 0x263e0308096931b 0x264647184ff1131 0x21424c9c5e911c5 0x214c41a499590a6) (w 0x14441b9499790a2 0x2666437877c8a23 0x21444cdc8530fed 0x1b924cfc59f133b))) (q (q (w 0x21b438949a18bd2 0x21bc42649a38e7e 0x269e437886c934b 0x167c4d4c7130fe6) (w 0x26b64c2884c9357 0x26be2f489a10b9e 0x22324d8c86f0f3d 0x21fa4d9c95f0882)) (q (w 0x26de46f89b58882 0x6f43db87f10ed9 0x1ce440649b986d6 0x21324dec5d51377) (w 0x268438989a7934e 0x26964d2878c937f 0x18424e0c3d90a71 0x18c00549c38766)))) (q (q (q (w 0xfe44bf49c58046 0x20c24e4c421138f 0x21b643689cb90de 0xba4e6c99d0dd1) (w 0x20a24e7c415076a 0xdac32087b31096 0x1d3e3fe874e8c83 0x97a4e8c22f04e9)) (q (w 0x266441849d383a2 0x252c2a588c49333 0x21de43b871293ab 0x275e466822f11a1) (w 0x276622081a10b3d 0x235a4e4c9c90845 0x9824edc8d90b06 0x233446889dd8436))) (q (q (w 0x2786162800a93bf 0x278e1d685dd0c1d 0x279638a86a70df9 0x19924f3c9cb100d) (w 0x17a44f4c6eb132e 0xdca4f5c7150c5e 0x27b61d48395088a 0x27be13880630c51)) (q (w 0x271a4f8c6450ce5 0x14f42d685af0946 0xd1449049f38a7e 0x27de18d81c493eb) (w 0x1fd24fac35513e9 0x16c24fcc86110c6 0x1cfc42f49fb8896 0x27fe1aa88e493fb))))) (q (q (q (q (w 0x1f3a500c7fd0ff5 0xa7c1b447cf9072 0x281622b85b09407 0x1e14503c7fd0fa1) (w 0x282e39b87909413 0x2342506c58911ad 0x5c40054a0f86b6 0x21bc3f2416f82de)) (q (w 0x1e9a508c7f30fcb 0x218c3d04a138e76 0x284e50987ec942b 0xdca50bc7e510bd) (w 0x15dc2b98a19888e 0x106a50dc5ad0b62 0x158c50c4a1d871e 0x21ce43987129433))) (q (q (w 0xdcc2bb84430b5d 0x287e50d851b0a2a 0x28862bb857306e5 0x14fa4fbc31f13ed) (w 0x1442511c56d07a6 0x1b2446745118a0e 0x289e39c8782944b 0x5f60bf800902f9)) (q (w 0x23520bfc44306e5 0x1f72514c8d30b1a 0x21bc3ec4a2b90a6 0x1c2a516c84d0fb3) (w 0x28be1b986b70802 0x1c4c3c1883910e9 0x1e1a518c2630f07 0x28ce13187878e7a)))) (q (q (q (w 0x133c51aca2b0f99 0x89c1384a37881e 0x28ee2b683729473 0x240447e84ed1215) (w 0x28fe3ec87f2947b 0x1da2520c86310c1 0x290e0de879910ba 0x291639d87fb0b39)) (q (w 0x712523c28d0389 0x1ebc1b54a49850e 0x293618f81c49497 0x2334527c35f119d) (w 0x6f4399876e94a3 0x1dbe2c288d88e67 0x2a524c28d1491 0x8bc1374a53845a))) (q (q (w 0x295e117862894ab 0xcbc52cca150f1d 0x168252ec2f714b7 0xf6c0054a5f93f2) (w 0x27364e685a094c3 0x1f22531c5650a79 0x103c3f98a6590de 0x29a622b8a2094cf)) (q (w 0x1f6c535c8630fcd 0x29be20788d294db 0x29c638c871512b1 0x29ce46c871d11c5) (w 0x29d638d871f12b1 0x133c2e989bb0fbd 0x26264c4879094ef 0xb84259819501ed)))))) (q (q (q (q (q (w 0x1cec3e88a6e832b 0x18c04b473b8f0a 0xdca3e8c4210836 0x29be2d7841b07f6) (w 0x234253cc0d10329 0x234a1aec8cd06ba 0x235251bc8d5146e 0xf6c29c4a7b941a)) (q (w 0x19dc125826e94fb 0x174a53fc44b0516 0x2a0e46f8a818bd2 0x279c3344a8591b6) (w 0x236c46f85e9150a 0x2a163b788d493cf 0x2384543c5b711b9 0x23942ad85a09513))) (q (q (w 0x3da545c8d91166 0x279c4714a8d85b6 0x24c116827093cf 0x27b64f68678951f) (w 0x19dc33a83b30c1d 0x75c14682729523 0x255438e89709527 0xedc33c4a7594ea)) (q (w 0x1ce441b4a958762 0x256c2a88944906f 0x94c3144a97917e 0x100432c4a998492) (w 0x2a76437881a9537 0x265c3754a9f909a 0xe4c2104aa18cc6 0x6fc0e183269547)))) (q (q (q (w 0x2a9e23384e2954b 0x210a4ccc9990cc9 0x2aae3d18aa990a6 0x1994556c9cb1035) (w 0x20fa558c61b155f 0x100432b486f90de 0x82c559c6790cea 0x2ade3078678956b)) (q (w 0x2a4432b836d0802 0x198c556861a9573 0x2a2446f862f0bd2 0x2aee38688dd11b6) (w 0x234c2a184dd0845 0x138a55ec58713b6 0x150c1e984190a22 0x198a55fc487021e))) (q (q (w 0x20c4560c62f0bd2 0x20fc224873f11be 0x119c23f868506e6 0x44c21084e3084a) (w 0x238434d870d0722 0x2a561c5110d8e 0xcfa562c08f0116 0xa9c15988d102e6)) (q (w 0x20fc30f86870422 0x1ba4426873f1036 0xf4c561889909fe 0x1c341c88423077e) (w 0x1b3c467858711a6 0x2b1e36388e10d36 0x1864564ca9d10bd 0x237c31786fb1597))))) (q (q (q (q (w 0xdcc1c484210892 0x121c29e85450ad6 0xefc1ed83d30016 0x1c34563816f157a) (w 0x236c2c388d313b6 0x1b1c470869b0d96 0xcfc4684abd950a 0x1a1c10882a70566)) (q (w 0x1cfc40d883f0c3e 0x226427f86e9109a 0xefc1ed800b157e 0x233c2c388d30e1a) (w 0x2b1e36388e10d9e 0xdcc2248ac111bd 0x2b0638683ff084a 0x20c456084dd0fa1))) (q (q (w 0x20fc04580930e7e 0x121c23f86850016 0x2b1c2a1853f08ce 0x1a6c2c388d302de) (w 0x20c2566c6c711c2 0x2b043428acf90de 0x14fc20d846708fe 0x1b1c470869b0a86)) (q (w 0x18b433b88de9583 0x98c30c82770502 0x2b46388877d1036 0x138c1de847f06e5) (w 0x1ba437384e50bce 0x1054568873f109a 0x1d438683bf07a6 0x2b4e431878e95a3)))) (q (q (q (w 0xacc34382f11082 0x2b44560817311a2 0x8c466887f03a2 0xe4404a808f0036) (w 0x276c3888abd159a 0x1b3c467858711a6 0x238434d86cb11b6 0x1bfa55eca850d8e)) (q (w 0x2b3641f873f10be 0xffc2c04ad58e1a 0x119c27185390956 0x8c20d8ad50d0a) (w 0x276c02f80970722 0x13742a14ad5950a 0x27f441f4ac19582 0x2b36566868693fb))) (q (q (w 0x2b5256bc70d0566 0x17c0058095011e 0x238456b88d102ea 0x2a1436788cf0d8e) (w 0x108a56ac9db11ca 0x2b540bb800b0722 0x236c4ed8ac102ea 0x1a6c56b88d10d96)) (q (w 0x1b3c46786c711c2 0x273256ac8e5150a 0x226421284ff033a 0x1c341c88ac30842) (w 0x238434d858711a6 0x7124e6c55b0d8e 0xb741b08abb156a 0x36c552833f0422))))))) (q (q (q (q (q (q (w 0x10842718425021e 0x121c29e85810956 0xf4c4e6800b02ea 0x161c4698ad507b6) (w 0x22cc2ad8ad711a2 0x1a6c17f88dd157a 0x1b1c54488e111c6 0x1b3c46786cb11b6)) (q (w 0x276c46c88e5150a 0x18b433988de86c3 0x1bec2f385e91577 0x1cfc426885f0dce) (w 0x3941538687107e 0x12cc1b084e10826 0x121c0ba853d0b02 0x234438689cd0016))) (q (q (w 0x233c470869b15ae 0x2b541e983db0d9e 0x239455e88b30ab6 0x1b2c46d86c71512) (w 0xbfc47188dd150a 0x276c46c858711a6 0x1c0ba8ac686c3 0x21fc0e88ad089c3)) (q (w 0x254047801b119a 0x1064270800b138a 0x234456a83db06c2 0x2af4459855b15ae) (w 0x236c54488e10d36 0x1b3c36586c7119e 0x276c47288dd11a6 0x161c17f88e3150a)))) (q (q (q (w 0xb741ac436191b2 0x271642686ea8b03 0x214437f873710c9 0x224c36388869587) (w 0x18bc2f48aa095a3 0x29044274aa18e1a 0x2b6e12381c495b3 0x86c132898905e1)) (q (w 0x8e256ec7110566 0x2b8619f8adf8492 0xd84571c6c11509 0xcfc0308ade86c3) (w 0x2b9e42d872095cb 0x2ba60de80030ece 0x1ba2575c215043a 0x18cc2fd4aed8d3a))) (q (q (w 0x1a8437f4aef837a 0x6ec2f686430aa6 0xdac27b8aed15de 0x87430d861f078a) (w 0x1c943a980030216 0x1d9c3d78813104e 0x1efc39187270e5a 0x541c287bb0f7a)) (q (w 0xbd42e885d5073e 0x217c40e87911016 0x1cfc39a8737109a 0x1c343be877f0f02) (w 0x16dc2c285870e22 0x5d4047800a8217 0x17c4ed88d310fe 0x6ee2c388d1067e))))) (q (q (q (q (w 0x95404b800d15d5 0x844153833f00be 0x6ec04d827d11a2 0x42c13282630422) (w 0x1c4456e82b50556 0x236447082a700ea 0x13fc374410b91ba 0x8763638a848377)) (q (w 0x1a6c471410b8216 0x23843608687078b 0x87454288e51512 0xbc43c787351082) (w 0x2342085c7110216 0x156c56b8ad509c2 0x2af434d800b1166 0x238c47080950126))) (q (q (w 0x234c47288dd119a 0x1b1c36089db0b0e 0x218c420421d950a 0x2a2410e88d889c3) (w 0x42c10eca850d8e 0x42c0e8821c8217 0x1ba426082f28217 0x1cfc39a884d0f1e)) (q (w 0x1c44386883f1082 0xbcc4d286e8843b 0x87434484c70972 0x236a10ec7110e1a) (w 0x1a8654284c78d96 0x1b3c467410b8216 0x992085c10b0e4f 0x42c542472d8436)))) (q (q (q (w 0x210443188088217 0x226455f800a8ea7 0x2b5c46847bb8126 0x22cc0ba87bf8ab6) (w 0x276c3dd816f0016 0x161c46980950126 0xda405c814c9027 0x2c0d8810f01a6)) (q (w 0x2e602f8899012e 0x6460d381910299 0x5541a084af01ed 0x201c2e844af829a) (w 0x217c107873f0bce 0xd041b286ff038a 0x156c257870d0686 0x7440c881791166))) (q (q (w 0x9401188cd1132 0xd8405c80070036 0x1b4c2e286d11026 0x42c184867d05ca) (w 0x11205cc05f11b2 0x2afc53041918772 0x276c46988991582 0x22cc57287be895f)) (q (w 0x54c23f81a7151a 0xf4c28884e302aa 0x276c46988991582 0x171436888130b0e) (w 0x16dc33e82e50da6 0x1c013801b0046 0x161c1b080b9095e 0x16dc085830911b2)))))) (q (q (q (q (q (w 0xb9436985c50da2 0x2e635088e50cfa 0x42e4b186cb1281 0x42c35f86c11271) (w 0xd8636088e28217 0x239205cc0b9150a 0x2e457183c5878a 0x1b0449f40b991ba)) (q (w 0x1b1c4a044af8d7a 0x2382257c4af12ea 0x2e454286a18d8e 0x23f4364893e8173) (w 0x1b3c36389088f7f 0x1c9c54247bf8f7e 0xa05cc0b90e4f 0xe5a390c7230e42))) (q (q (w 0xacc25747238752 0x201e17a82f70612 0x20ca409c81b0c39 0xa5433c48fd9482) (w 0x204e39f8812934b 0x1a22530c02b0841 0x296417b4a8d8d36 0x107a55fc2b3065a)) (q (w 0x8ea391c4230e46 0x218c3bf4ac1848e 0x9ca571c7a115ab 0xd62560c2751582) (w 0x23d2576c1bf0382 0x187a577c91f0436 0xcfc10886ff1592 0xa9c5664af18e1a)))) (q (q (q (w 0x150c2a283bf15e2 0x1682566c70d0a7a 0x1cdc2ad819d0fee 0x1ba455e88511166) (w 0x109428888990612 0x135c211842107a6 0x234c4ed870d09ca 0x1a6c36788cf0b0e)) (q (w 0x1b1c47086c111c6 0x22cc2ad86fe957b 0xacc4688acd02e6 0x9d44664af18e1a) (w 0x138a579c1c703a2 0xbdc2ea80fb06ea 0x1cd4579878f1012 0x1c4457886871082))) (q (q (w 0x238c34d86cf119e 0x2bc636388e10d82 0xefc29c85450dfd 0x219457882110c3e) (w 0x236c4ed870d103e 0x1b04471869b0d96 0x2bc655e86c711c2 0x273457ac3091131)) (q (w 0x108c27183d30226 0x5dc00588b30722 0x2344566817502e6 0x1cdc42186870566) (w 0x1b2c46d89db15e2 0x1b3c467858711a6 0x238436088e30d36 0x237a4e6cabd0d8e))))) (q (q (q (q (w 0x112430c8abd8c5e 0xf4c39b8373103e 0x108c2108843077e 0x119c26e847f0d0a) (w 0x238c470869b139a 0x161c46988e511ba 0x276c46d8a8911b2 0x2a1436086cb0d8e)) (q (w 0x25411a40b98172 0x14fc545817302de 0x15142ca85930b22 0x1c343f9885f0df6) (w 0x239436088e30d36 0x1894125862d11c2 0x276c1ec862b00c2 0x1b1c2e0858711a6))) (q (q (w 0x164605c8a850d96 0x19642c9c44906e5 0x137423f84030836 0xcd22cac5430a7e) (w 0x9924e6c7110566 0x27344eb8a8b83a2 0x164439f877d0f3e 0x1b3c467871100ea)) (q (w 0x56410888e111b6 0x1894315824b0b2a 0xf6436586c70b82 0x276c2c388d30172) (w 0x1cf43d44591950a 0x234443589cd0e7b 0x2c2a281750df6 0x108c26e83910a72)))) (q (q (q (w 0x16540ac859100ca 0x1a6c316824b0422 0x238c47086250c56 0x1b1c1ec85c1119e) (w 0x239436786c10d96 0x1c3454289db11a6 0x6ea05cc5870172 0x7442ea41bb8612)) (q (w 0x1ea64d8885e8b23 0x1e4a4d8c55b0df5 0x19c3154acd8e72 0x18b437e4af180ca) (w 0x2be61ec842295ef 0x165205cc0b911b1 0xf6431586250496 0x165636586c70b82))) (q (q (w 0x19d433b83b308c1 0x184031862a95f7 0x2bfe34d821c95fb 0x189a580c5e90dd5) (w 0x272c3e44b038c8a 0x23642c388d28f93 0x2c164ed83d91397 0x9ca583c6990e15)) (q (w 0x8bc1384b09805a 0x2c3610381549617 0xbc252dc71114b5 0x19143854b0f94b2) (w 0x2e4384853e9623 0x744140825e9627 0x2c4c0ac89cd13ae 0x20c439f877d0f3e)))))))) (q (q (q (q (q (q (q (w 0x237c2f484410cc6 0x1894108862d0c8a 0x238443f85c10c56 0x2c1405c87110e1a) (w 0x2a1436588db0d8e 0xc2444c81b111b2 0x1c9c54286c111c6 0x2c4e14e81c48e4f)) (q (w 0x19429f4b15869e 0x18ac31282350e12 0xda41a3834f1492 0x170258bc6250c9a) (w 0x170258cc6bf0d7a 0x2c5a58dc6c90d9a 0x2a1436586c70b82 0xbfc58280b90e4e))) (q (q (w 0x15a451d472793b6 0x98258bc5391477 0x1c34475897b1332 0x1c2429c48eb8e22) (w 0x23ac04a800b090e 0x272c316821113b6 0x2634315806100ea 0x1704312864512aa)) (q (w 0x1b0405c8b050d8e 0x150a475ca850d96 0x8d40058175090e 0x23ac4bdc091011e) (w 0x2e4312864d13b6 0x170431580611396 0x2c1454286cb0d8e 0x25ee030897a91d7)))) (q (q (q (w 0x1eea4c6c7111515 0x275c04a89cd02b2 0x1bac27f898d119a 0x1cdc3be879f10a2) (w 0x198c41888350e7e 0x17a44bd887f0882 0x233c47188e111be 0x1c9c386807511d6)) (q (w 0x236c36086cf13b6 0x1934316862b0422 0x1b1c2e086250c8a 0x2e45828a850d96) (w 0x15a41b947279396 0x108c26e83890a72 0x189432589cb0e4e 0x2a1436586c70b82))) (q (q (w 0x1c9e4ed8b050172 0xe2420d83b109c5 0xd1c05c477d86e6 0x1eee124823b0f3f) (w 0x5bc29e48518e4e 0x43c271416f8ae2 0x179c1de45718a22 0x21340a186eb0062)) (q (w 0xbcc3c6873f0eaa 0xc2427f819f0566 0x2384459887f11a2 0xdcc46c88cf11c6) (w 0x3ec06c853d0ad2 0x2e4388870d09c6 0x226436386c10d9e 0x2a144ed84870ae2))))) (q (q (q (q (w 0x18642208aba8063 0x1cd43f9881d0b42 0x1c343c6878f0e7e 0x1d5614a88de8e6b) (w 0x1c343f985a10882 0x1f5442d87668b43 0x1a2c10b8479037a 0x1cfc40d883f0c3e)) (q (w 0x71c0e6826f0b42 0xdcc1db873505e2 0x15142b4869f0d3a 0x148c388853d158e) (w 0x1b0447184e5077e 0xacc0b788b3033e 0x1b1c47086cf119e 0x16861a78a4888f3))) (q (q (w 0x296c17881c704de 0xc24159847902b2 0x238c470887f11a2 0x1dbc38888dd119e) (w 0x236c54486c10d9e 0x2a1436387270d96 0x10544ed83d30172 0x226446c89cb0122)) (q (w 0x1cd60e88adc88f3 0x233404884790061 0x238446883090e6a 0x226446e88cf11c6) (w 0x105420c879f0ae2 0x1b3c4e5872707a6 0x1b2c46d86c70d82 0x5bc42880c900ea)))) (q (q (q (w 0x276c0058a85090e 0x15b43be40318172 0x150c29c80d90ad2 0x2e400584870062) (w 0xc64e589db150a 0x106c2b4856d12fd 0xc2439a416f8a72 0x238c47088d1119a)) (q (w 0xb2a23cc8dd119e 0x11e4570873585b2 0x1b3c4ed87270a6a 0x1b2c46d86c70d82) (w 0xd540bc4479950a 0x226423c853d0f3e 0x13540b783d30a22 0x1c03a89db0172))) (q (q (w 0xc404a8a850722 0x2b54420416f9396 0xacc10d868b131a 0x233c47088d1119a) (w 0x2c1a23cca8911ba 0x11e23bec6850c5a 0x5bc2718467068e 0xc41c880950046)) (q (w 0x1b3c4e587270172 0x2a1436588db0d8e 0xd24165403180ea 0x150c233847915ca) (w 0x2402f809300c6 0x1c9c05c80750062 0x1b1c36789cb13b6 0xc654286cb11b6)))))) (q (q (q (q (q (w 0xdcc38584490ca9 0x5d429e416f8d6e 0xdcc005856908f3 0x10841e983890722) (w 0x276c54280b9083e 0x138a40dc0311396 0x104c28885711306 0x272c4ed8a8507a6)) (q (w 0xe2451d8a7c8a23 0x20fe1ed842309ba 0x108c29c83891475 0x201c52c832c9083) (w 0x238446882b30436 0x226427180fb0e22 0xe242108511138e 0x1b1c3b7856906e6))) (q (q (w 0x74439388dd107e 0x236c46686cf119e 0x21041e9879f0d96 0x276c05c8a850062) (w 0x20e441045119396 0x273430f87a50edf 0x56447088d10436 0x21041df85110a7a)) (q (w 0x2a244e589db0172 0xc436386cb11b6 0x237454286cf119e 0x14463cf88cd0e4e) (w 0x7a40df81c102dd 0xf4c2988373139e 0x11fc21184210016 0x144426f84dd090e)))) (q (q (q (w 0x1b2c36086cf0e4e 0x272c018883f0d8e 0x7a605c8a8513b6 0x5ba288c2e30e15) (w 0x93c385416f869e 0x70c12486b704e2 0x14c40b7c42102de 0x1b1c36084dd08fe)) (q (w 0xe240b7479f87a6 0x5be36386c106e6 0x201e124824d04e1 0xa4560833b04e9) (w 0x12b427180d90016 0xc441f87270e16 0x7a405c8a851396 0x8ea410c9db0a7a))) (q (q (w 0x195433782710676 0x14f441f84131042 0x276c1e9816f0f3e 0x201c3938a851396) (w 0x5be05c803103d2 0x7b4410c1fd04e1 0x206c1c88ac10476 0x1b3c403816f0842)) (q (w 0x7a43cf883f0d96 0x2a144ed89cb0062 0x7b20b7c0b90e4e 0x9c413a81fd0052) (w 0x10844e384e30f76 0x5bc2b483730712 0x1b3c39383d30f3e 0x272c018883f0d96))))) (q (q (q (q (w 0x7a405c8a8513b6 0x108c26e884082df 0x276c4e5803102de 0x9d2018c0b9150a) (w 0x2b3440640b980ca 0x1c2c17186b682df 0x1c9e159832e83d3 0x1c2a3cfc21b0c39)) (q (w 0x218c40e47bb8c5a 0xb1e16c82c69037 0x108241fc4a7091d 0x19bc32a48418892) (w 0x42c2db84ae90a3 0x210c429881e8217 0xcb2257c6850c32 0x2b5440e48438e7a))) (q (q (w 0x2076388861f04c2 0x1f563d7885b0fa9 0x24ca3e1c85b0f85 0x158450c48eb8d36) (w 0x26662d685b112f7 0x83a4e5c44b0b55 0xf124e7c3af075a 0x13cc37549db8aca)) (q (w 0x29663868b009433 0x150a52dc62f0e01 0x18bc3334a85890a 0x202e429880a9517) (w 0xdca55dc38f0845 0x12ac1b94ac78ac6 0x2b561c4841a959b 0x97c2e886150cc9)))) (q (q (q (w 0x19dc104860e8c2b 0x14241b94add8ce6 0x19da580c50315cb 0x14641b94b058896) (w 0x2c7e1d58372963b 0x2b1a3f3cad30fcd 0x28cc42c4ad38ac2 0x2c8627986e89467)) (q (w 0x1e863d088630f95 0xbd23bec77d0c31 0x18520b7c5d302de 0x1ce44188781101a) (w 0x1e443c9873f0e6e 0xc242f482f50f1a 0xa040e887110e1a 0x1c3456587008c2b))) (q (q (w 0x1ce63b7861c8e6f 0x111c0bf473f90ce 0x1e361298a9a82ff 0x29623c8c44b0835) (w 0x203638881d11466 0x1eba519c2dd06d1 0x1ebe1b5800315ce 0x3ac07380370066)) (q (w 0x2a6e0cd81410286 0x2b2e15482b115d1 0x2b9e38382e30d75 0x16b2591c45706e5) (w 0x1484592c5b107fe 0xda2593c36d06e2 0xec42d64b29849a 0x12b43854b2b8b5e))))))) (q (q (q (q (q (q (w 0x273e4e78396965b 0x20ea597c4410b3d 0x7fc0e2483b8ffa 0x2cce1ec841a9663) (w 0x2cd62a183fb0a79 0xce606f833902f1 0x2cde0db84530b5d 0x269e38989a70dd1)) (q (w 0x26a42cd4b398d36 0x2cee53588709353 0x152459ec7130a52 0x50a59fc5830e32) (w 0x17025a0c035061a 0xbca5a1c6c70d96 0x11c4159852b0fce 0x94c38547e786b6))) (q (q (w 0x14e403383e2968b 0x94c0e24b478a7a 0x16b40d684629693 0x2d2e1b8836f0b56) (w 0x19d25a6c4030cad 0x18bc30c4b4f853e 0x133c51f859e96a3 0x11cc23487ae96a7)) (q (w 0x146c28a837288d3 0x2c762898b1c88e7 0x2d32591c4511645 0x2d5633c8673049e) (w 0x17a427f899f0dd5 0x30c00d8046933f 0x1524296401b818e 0x30e4108274808f)))) (q (q (q (w 0x2086033805f083d 0x2d5e2958a110b35 0xf3c39887ab0f8d 0x192c3124b598006) (w 0x1fee41d87fa96b7 0x71241dc6490389 0x266c2cd4b5d8642 0x10c433147dd8fba)) (q (w 0x2d7e14e83689337 0x1c4a5b0c1fd03d5 0x92c11a4b6390e2 0x2d9e2ad89a896cb) (w 0x21c25b4c5491351 0x1c4c430c86110c6 0xdaa5b5c6fb10e3 0x217c37e47b98f72))) (q (q (w 0x287e0da8a1e96db 0x2dbe32c824b0c55 0x1c023f0c7fd0fc1 0x83a430c71310c2) (w 0x1cf443c4b718086 0x2dd6389833516e7 0x21e43cbc7ad0f2d 0xc245bbc71305e6)) (q (w 0x10943314b79820a 0x107c013841a96f7 0x2dfe17f836896fb 0xe5a5c0c44b16f9) (w 0x16aa5c1c41b16fa 0x28442ce4b858a16 0x1aae16986aa9423 0x2e1e20184010b55))))) (q (q (q (q (w 0xd72436c86d0e25 0x17a42e74b89868e 0x1ece3d9836a9717 0x2e3633188fd0df5) (w 0x5fc5c7c3d51705 0x158c29c4b9186e6 0x1edc1b54b9387ae 0x2e5612186408f6f)) (q (w 0x17ea5cbc99d0dc9 0x7d62e785d503ea 0xdaa5ccc6050389 0x299c2cf47d58faa) (w 0x1fb63fe87ec94cf 0x1c4a5cdc1770a85 0x15a43854b7396e6 0x189403483e08ad3))) (q (q (w 0x2dcc1974b9d8c4e 0x2e7e2b9870a96e7 0xa640e24ba18d5a 0x2cec2954ba38cea) (w 0x12ac2d84b3b8e26 0x15844e04ba58b5e 0x2ea61be840a974f 0x19ca4bec37d12f9)) (q (w 0x28b42654bab8bfa 0x2b9a5d7c6eb175b 0x1c6c4d04ae78962 0x6ee38e81ba9343) (w 0x2762023c583008d 0x1c6c4d749d98e3e 0x2cbe38f8b2e935f 0x277a5a5c5751695)))) (q (q (q (w 0xd6c52e49df86ba 0x2d4e2c28b5294bb 0x2d5a5b4c58316d1 0x1c744cf4b578b06) (w 0x28de5148a36933f 0xa397c72f0005 0x1c9400147318e62 0x1ca639480028e4b)) (q (w 0x62001c72b0005 0x1d0400c472b8e86 0x663a280188e83 0x6f23a1c7670379) (w 0x1dac0de47458ed2 0x6f63b681bc8ecf 0x9123b4c7790489 0x1e2c16b42458ef6))) (q (q (w 0x1dae3d8836a85af 0xe9a1b5c7b506d5 0x21e438943a78f82 0x1c4e43a87128edb) (w 0x1caa3b4c8630ed1 0x20e43a6472b90a6 0x1d5e3fe87568e9b 0x1d423afc7fd0ebd)) (q (w 0x1eb43ac47518f5a 0x1d863d687608eb3 0x91200cc7ad0031 0x1eb416b42458f5a) (w 0x1de642d880085af 0x1f123b8c85b0ee1 0x2174392477b90ba 0x1d1642e87448e4b)))))) (q (q (q (q (q (w 0x1ca23b5c85d0ed5 0x212c3b347299096 0x1e2e42587b28ecf 0xdaa001c82f0005) (w 0x1fc4397436b905e 0x1eb63f887b68e5f 0x1cc23bbc7ab0eed 0x80c4f147318f56)) (q (w 0x1ec620088508f57 0x1f9a3d9c71916d1 0xdd420d47b58b12 0x1f065d689a08f6f) (w 0x2ada3e2c3c71751 0x1f9e32b824f037e 0x58c19747f195ba 0x200620186768ffb))) (q (q (w 0x20be2f785f11371 0x20e600480e115c1 0x712425c86d0ccd 0x1cbc3c44851853e) (w 0x214e51684cc8f13 0xa64428485b8dd2 0x21761e98b8290a3 0x2b72431ca350821)) (q (w 0x29b429748758c9e 0x278e03183e490f3 0x195a516c4210836 0x2ade3398679049e) (w 0x2e7c5b4c2530ca9 0x2ea650b852c973f 0x20125d6ca6b16c5 0x6b42d74bb18e62)))) (q (q (q (w 0x2d525d9c57908a6 0x18bc4254bb58bfa 0x2ede1fc85389097 0x103a5dcca410dfd) (w 0x20225ddc07d0702 0x285c2954bbd9482 0x216e082885a942f 0x2dfa5aec31d16b9)) (q (w 0x285c37f4bbf84ee 0x2ee45b14bc182c6 0x141cb84209787 0x2f1e1f28bc580c6) (w 0x1bfc3fe86810a55 0x2f2e12586589793 0x13325b7cb6f0c49 0x940054bcd820a))) (q (q (w 0x216e184885a979f 0x205a5e8cac30dd1 0x138434248178f5a 0x2f563228b9c97a7) (w 0x18fe31f87ad1055 0x1f7a415cbb10b71 0x16dc26586190ede 0x2ec623883c706fa)) (q (w 0x2d425ebc3d90a7d 0x1a6c2db89a1153e 0x2f665be800a953f 0x2d625edc4250b5d) (w 0x15445e04b5987da 0x2f761a681c49783 0x2f7e31d86391371 0x1b6c1b482770cd1))))) (q (q (q (q (w 0x9341524be185fe 0x2f843754be386d2 0x21343728831109a 0x2f9631b89b897c3) (w 0x1c2a5f3c86d0cc5 0x2fae3588be996d2 0x14e25f6c1590a79 0x2fc62338bef877e)) (q (w 0x2f225b7c3d916dd 0x173a5e4c55102c6 0xd141ae4bf386fa 0x2fde1fd862497eb) (w 0x2cf223dc7d508f5 0x1ccc41647d5878e 0x2cb62558b2c905b 0xa6e150829b0389))) (q (q (w 0x1bea150cb2d03d1 0x1b2c56e4b3d8c5e 0x2fee2dc868697f3 0x2ff61d683a90ce5) (w 0x2ffe33b83b30ce9 0x1042600c2a30cf1 0xdfe1bf84cf001e 0x1aae37286ab0dd5)) (q (w 0x300e1f883eb0815 0x102c029800f0e61 0x11f43eb8c05881e 0x11f626584cf019a) (w 0x18923ebc3fd07c5 0xf42603c64707ae 0xf46207840b00a6 0x302614f829917b9)))) (q (q (q (w 0xfdc5ca4c0b86d2 0x2e562f486630cd2 0x30361fb83eb0c31 0x166a40cc7331031) (w 0x2cf2607c6ff13f2 0xf7c29f4b3d8d36 0x1cd419f4c1182ee 0xec41db89f08e6b)) (q (w 0x44c087800a9827 0x14fc070848e8227 0x158c1eb8b93182b 0x2c8c2d74c1786e2) (w 0x306e1db8ab69833 0x20e260ec37d0995 0x29e40ab483981c6 0x140c2d64a7982aa))) (q (q (w 0x17fc55b4c1f9832 0xf8c29f4c2186da 0x123c00480e11847 0x34407b4c25968e) (w 0x712068c15502ae 0x156c2ce4c278696 0x15bc2b583729853 0x30ae15183688adf)) (q (w 0x189431584031795 0x1d9c3b982229797 0x30b63e18a4a8447 0x291443b4c2f87a2) (w 0x205e40b85f8948b 0x1674618c9f90e01 0xa8c33b4c338ab6 0x30de327870a986b))))))))) (q (q (q (q (q (q (q (q (w 0x14fc23383bf0ef9 0x119c29c477d8a7a 0x30ee32386249873 0xdca61ec60306e5) (w 0x1662282c50f0a0a 0xdca287c55309ce 0xda228fc51f0a2e 0xffc4bf4c3f8646)) (q (w 0x191c339497f8956 0x305660a85389883 0x2a1ebc3d716b5 0x1dc41104b5b82ea) (w 0x2aa434247718e86 0x179c2e94c4390e6 0x1ae617186b8988b 0x1eba4f8cb2313e1))) (q (q (w 0xaec0e2404b8096 0x31262128678988f 0x310260ec4711839 0x109433b4c419646) (w 0x100c1fe85389897 0x313e1a88bdc989b 0x1d0a628c3ff06e5 0x1eda629c5bd0ef2)) (q (w 0xdc460a47b7877e 0x305262acb6f1796 0x2e0a62bc9c10946 0x270262cc41b0756) (w 0xf4c60a4c5b8946 0x292c3e183ce98bb 0x2f362778bcc8f87 0x16725f5cbeb06e5)))) (q (q (q (w 0x315262fc441033e 0x15bc29f4c5587b2 0x1a8c155868698c3 0xdcc32581e898c7) (w 0x18ac030841e98cb 0x12ac62d4c6787ba 0x31a61c5841a98b7 0x1bfa61dc3d51875)) (q (w 0x26742cd4c6b8d36 0x5c3de8384933b 0x71200bc5d10ed6 0xa5c58a4c6d869e) (w 0xd4c6364b1586d2 0x2c560d88b1498df 0x31c62f881cd0ba1 0x1b92639c2e70dcd))) (q (q (w 0xdd42e74c7595b2 0x1eb442486a898ef 0x31e61fd8acc8d53 0x31ee24481750a85) (w 0x19ca63ec6d90cc5 0x11142c94c7f87fa 0x11243018ab68b27 0x112456a4c8186e6)) (q (w 0x2e3e1b68b8e9907 0x19146098b2d06e5 0x28744f18420990b 0xe24516438f871e) (w 0x1f9e1fe87e693c7 0x2ada643cadd083e 0x1f9c56e4c7f98fe 0x32263008b4e8fcf))))) (q (q (q (q (w 0x2e0a162c2c5067d 0x1eb44244c8b8fce 0x198c3fd859e9093 0x323e276859e991b) (w 0x187a1d1c3a30b9d 0x2e5c2cf421f843e 0xdc432781e8972f 0x324e32881c49923)) (q (w 0xdca0f3c1fd03cd 0x10045b44c958802 0xff420d4c978e16 0x2cbc3fd86689933) (w 0xe342104c9b8882 0x327e1a881c4993b 0x132a650c4710999 0x12442714ca388e2))) (q (q (w 0x32963e880070046 0x329e1df83750f21 0x3052654ca130661 0x32ae58e850b0ac6) (w 0x28b2632ca2118c9 0x304c5164cad8756 0x2882609c36d0756 0x32be2d885af0a32)) (q (w 0x1f6a658ca071045 0x1cf41984bd397a6 0x32d63cb82f49967 0x32de1b984030ce5) (w 0x2c723dac1050f69 0x15944e54cb98886 0x32f6618859a9977 0xd040e24cbf8ab6)))) (q (q (q (w 0x303e2ad8c0e9983 0x330e387869b17a1 0x33161db82090c21 0x331e35386a517bd) (w 0x2f7c3bc82d117f5 0x155c2f9862f1496 0x1b944d086fd0aa6 0x1c3c34d86ff0dd2)) (q (w 0x1fd452087f310de 0x1baa5fdc7f7132a 0x332638785f5061a 0x2d72665c1630a55) (w 0x8bc19f4ccd8686 0x334627f87b2999f 0x2f7a558c62f1561 0xdca2fac5f30bea))) (q (q (w 0xcfa669c5790aea 0x9ac0f34cd585b2 0xa5413741e7804a 0x3366046827299af) (w 0x8bc52b866f04e1 0x176c338827299b7 0x337604984228bb7 0x9d266fc4a30919)) (q (w 0x9d2670c0c303da 0xf6462b4ce3805a 0x2b1e2558ac699cb 0x339e29f80e10a71) (w 0x33a62898c411639 0x14f2625c62d1895 0x1b42675c4ab0946 0x1baa676c5bf0d2e)))))) (q (q (q (q (q (w 0x1f644e2485390a6 0x33c6595852099df 0x218e1be88631839 0x21e623888791839) (w 0x18ac31383fd07c1 0x1aae42486aa99e7 0x29942c687c508f9 0x11342d7447d8fb2)) (q (w 0xa7418f83689093 0x10841fd8b1e99eb 0x2441394b1f883e 0x33e62f181ec99ef) (w 0x26b637589ad0ba5 0x31c10683bb0035 0x33ee10181ec8037 0x330267ec1db04dd))) (q (q (w 0x93433b4cc18686 0x65c128807099ff 0x1a3c25386b680e3 0x340602f800a8d6f) (w 0x19da681c68b11c1 0x67c4594d05852a 0x342651d853c9a0f 0x1df640d84e10ef9)) (q (w 0x296a685cc1b0fcd 0x233252fc44114be 0x2b3c3314d0d84e6 0x24c04a800a959f) (w 0x3446224841a9a1f 0x233a3a9c7530d09 0x2ab43344d1383a2 0xa2c5484d158c3e)))) (q (q (q (w 0x95c30d4d17837e 0x26ec3b786650ba2 0x98268cc70d106e 0xfe42304d1b8f0e) (w 0xdcc255853c88c3 0x14fc2528c509a3b 0x6fc11d4c518a86 0x1945608ce103da)) (q (w 0x26543734d1f99c2 0x348e14181bc9a43 0x3472692c22d0e69 0x7845604d1d966a) (w 0x245410d89529a4f 0x2c3e587832e9a53 0x1892695cae30659 0xbda5b2c62b16ca))) (q (q (w 0x1c440e8898d1312 0x34b61ba85d49313 0x108c20f83a918a1 0x34c61ec862a9a5f) (w 0x2ba2699c4670d15 0x1a120e4c1d30392 0xa0444141d38b6e 0x34de15986889a6b)) (q (w 0xefc69cc62d0c51 0x34f627086889a77 0xbc269fc78704bd 0x2b643734d418566) (w 0x1a6c6a2cc6b1a87 0x1ae638386b89a8f 0x992383c2530cb1 0x84469c4d2b9a56))))) (q (q (q (q (w 0x123c252853e9a73 0xacc57f4d499736 0x2b6656c86fc95ff 0x21026a5c4a5091d) (w 0x12046844841871a 0xeb42104d4d86e6 0xcb26a7c449156e 0x5fa1adc35b0552)) (q (w 0x28826a8c5b10aea 0x32b45104d538716 0x32e42d74d5592fe 0x356601885ad1aaf) (w 0xe5a50cc70d1431 0x18bc37e4d5b875a 0xb3616c82cc9abb 0x2ba26afc3ab072d))) (q (q (w 0x61a6b0c06b00da 0x1a1a6b1c15d01ce 0x180c3394d658b6e 0x189c1fe862a9acf) (w 0x35ae03f887e9ad3 0x10d43344d6d91a6 0x1c7c2188c8c9adf 0x235c2a488e4991b)) (q (w 0x35ce2ad859a9ae3 0x198a6bac6490c4d 0x10c42064d778e2e 0x266e38f899a9af3) (w 0x1c1e6b487070c4d 0x14b2421c8430ed9 0x1c44387854b1422 0x88439787749423)))) (q (q (q (w 0x283e50788ce8eeb 0x9c4137805f179d 0x2d5e2388b56979f 0xc7c18d83430389) (w 0x12426bdc317141e 0x296a6bec533094a 0x1c4438783c71752 0x1c3c56c86e69753)) (q (w 0x21942f48d209aff 0x18bc2f48d7e9a43 0x11c434d8bc09b03 0x26764ce86e89b07) (w 0x361658d82530c4d 0x9ba5e0c4711781 0x17426c3c20503fe 0x12942464d89930a))) (q (q (w 0x36363288d169b17 0x363e21984411259 0x36462a4854b1195 0x364e44e819d116d) (w 0x36564a684ff1145 0x267a6cbcb230cf1 0x36660d0899f8882 0x348a6cdc6450ce9)) (q (w 0x33242f98a8b0f5a 0xf1c2054d238e1e 0x28462188a109b3b 0x367e2a18b3507c5) (w 0x368618a83130389 0x364445e855b129d 0x23ae475892e917b 0x224e44b869b1125))))))) (q (q (q (q (q (q (w 0x24be388870f1339 0x32824cec2cb067d 0x16dc48147dd8fba 0x103c53283a69b23) (w 0x1c4421780370bde 0x10be1a08a48874f 0x294444c8d7b06d2 0x36961178cf29b47)) (q (w 0x33b26d3c22f0c55 0x17943684da98d8a 0x7126d6c5c31b57 0xd0c1a08daf9b0e) (w 0xdb41b7857e9b63 0x22f645e8a969b67 0x24ba54bcdb31655 0x238427f819d078a))) (q (q (w 0xda26dac8e31166 0x13cc46a4db78642 0x21944ca86cb0dd2 0x18bc6c086fd11b6) (w 0x8bc46e8ab311be 0x1c3c47083c51b0e 0x233c471830911ca 0x1b1446d4db98416)) (q (w 0x13cc4294dbb9b02 0x1b1c23388d5020a 0x16fc46d86970bd2 0x237c6dd86990d8a) (w 0x361c11788dd1566 0xc2447287110e1e 0x278410588cf11c6 0xd040e28db71b72)))) (q (q (q (w 0x29446d18343068e 0x214e1b48009000e 0x214a6dec4c711a9 0x16b2429ca51085e) (w 0x2aca6dfc54509ca 0x348a6e0c26f045e 0x362a691c6630782 0x14ce34b86c70a66)) (q (w 0x29426e1c44111b1 0x76466c4dc5885e 0x894116800b038a 0x234044800a99b3) (w 0x23666c82710113 0x236c46e89d719f9 0x13fc2ad899f14be 0x10324cfc19b04aa))) (q (q (w 0x299441b89951a46 0x1c3c42f886710ca 0x297e21a862f0e22 0x15142a889f311ad) (w 0x10d463e8a5e93e7 0x25435286a711a6 0x1c3c1398dbb00ea 0x296c43388370c5e)) (q (w 0x2c19d88dd13e6 0xbfc387822f045a 0x236413788e311ca 0x1c443878329133e) (w 0x238c0ff88e505fe 0x267c046887e933f 0x82c6dc8dc111be 0x7144598db703fe))))) (q (q (q (q (w 0xd0c1a283470682 0x368c4298dc506d2 0x11641b9485394a2 0xa4139499f88a6) (w 0x92c0e249f38046 0xa4414581c494bf 0x33661148d7498fb 0x1672691c7170df9)) (q (w 0x18411d4da38862 0x6fc6c38db984e6 0x1992102c20503fe 0x28d42054dbb8bd2) (w 0x2c8c6104a358996 0xb8c5884c2186de 0x17f62fe86749b8f 0xf1c43b8a070819))) (q (q (w 0x19c0bc4dc98b16 0x373636588d49b97 0xa7c33c4dcf89da 0x374e19086f49ba3) (w 0x235a6eacb230b55 0x1c145a74bb19762 0x31b43028dd30c0a 0x19ca6ebc6ef1ba7)) (q (w 0x375c6e9897f0e12 0x376e36188ce9bb3 0x113c4698b471761 0x236c6db88e10372) (w 0x128c4ff86bf0d7a 0x2c741b988d50062 0x193c46e85050a3e 0xa7c33a8d9b0c5a)))) (q (q (q (w 0x37441d884e50dee 0x37646eb8dd3038a 0x1e1c3f14505869e 0x37461e388d69763) (w 0x236a6e9c69711c1 0xf1c2964dd79512 0x377622d83729bb3 0x1f6a6efc51f0371)) (q (w 0x5cc29e47db9482 0x1d4e3a985ce9bc3 0x2f9e38b862f17cd 0x98a6f1c21b0c35) (w 0x13cc42d4a099412 0x379636188e290b7 0xd601b80351371 0x236a6f3c3d9083d))) (q (q (w 0x339c0054de98d7e 0x5fc04980950ac2 0x37ae1ec8b330846 0x25e26f6c091083d) (w 0x29c6538895b0e3a 0x26f62db89bd0e25 0x22726f7cd7b02a1 0x23a26f8c91f09e6)) (q (w 0x1b0c36788f509e6 0x235244dc8e71136 0x23a650788e78d9e 0xca447484f311c5) (w 0x1b0c50748e99132 0x283a474c32911d2 0x94c5484df38652 0x13b427988a49beb)))))) (q (q (q (q (q (w 0x22bc27789589bef 0x13fc45048af9bee 0xc541b44df9926e 0x118a6fec28d1bf7) (w 0x30926ffc36f06e2 0x169c60a8e0187f2 0x22bc6fc89409c07 0x381e149887e9c0b)) (q (w 0x19da5decbbd0ba1 0x1841374b499692 0x382e0eb81c49c13 0x94c13781e31521) (w 0x112706c1bf0492 0xed42d84e0f876a 0x37bc0ab8111008a 0xa1c14981c505c2))) (q (q (w 0x35ec0da8369051a 0x238c27688d49af7 0x23646f7c6c30d9e 0x283c47484e51af6) (w 0x30a2474c32906ba 0x69c43f88b30882 0x2352614c1990362 0x8c44f74115822a)) (q (w 0x35ee704827293df 0x38261b684731409 0x3846225845d1ad9 0x9ca709c6c511c1) (w 0x353a70ac2090406 0xf944c04d4f86da 0x18145594e1786da 0x386e136833e9c33)))) (q (q (q (w 0x38762df81db0389 0x5fa1bbc377102d 0x16c240bc5af0a06 0x3c40ab4e1f9602) (w 0x388e2848ac69c43 0x1ae23d8c24f0f61 0x3846be46b98962 0x33d60d88cf49afb)) (q (w 0x37e267cc02d19f1 0x1ab42b44df79bee 0x2a2e38b8a8a8ad3 0x31aa6b3c4491acd) (w 0x1c5c52d4c6b8e2a 0x32862c48ca09bf3 0x143a3e2c58b0f89 0x162c60e450f8b0a))) (q (q (w 0x304e1d88c12983b 0x368a646c5871919 0x1b045fc4da38e3e 0x2c7e2558b1e97f3) (w 0x38625e8c70f17a1 0xdf41bb4e19837e 0x26fe38d89be86ef 0x2e3259cc7151671)) (q (w 0x16341bf4b8d8e2e 0x21761b6885c86ff 0x28d243cc58b10f1 0x1c745cb4a358b1a) (w 0xe9e1bc83a6972f 0x30a2655c5131955 0x1c6c5f04c298e3e 0x474003811e97c3))))) (q (q (q (q (w 0x47e38c850e823b 0x328a287c5851799 0x161c6bc4bcd8b12 0x161e2c38da29947) (w 0x349259ec71b1679 0x162c3ea4d258012 0x35e638c8c328fab 0xe9a431c58d10c5)) (q (w 0x1c6c5ca43a78a02 0x368e1258654972b 0xdf4219807f081d 0xd0435d4e258b0a) (w 0x1a4c2e04e27868e 0x14d41f245e18bc2 0x1c0bc4e2980ce 0x15745ef4e2b800a))) (q (q (w 0x38be2a88c6a9c5b 0x2d5a718c5450a79 0x2d5e474870f02c6 0x34ba719c5b70ba1) (w 0x18c44dc4e3587b2 0x177467d4e378c66 0xc545a445dd805a 0x10946f983691466)) (q (w 0x1c443878cbe9693 0x24cc2198896997f 0x21f421988b89c73 0x38ee125823a9173) (w 0x174a71ecad90dc9 0x32fa71fc85f130a 0x35ec71d4e4191d2 0x75c6274e3b84de)))) (q (q (q (w 0xca41ae8df31c76 0x18b44728e411166 0x188c3678b829c87 0x75c300860704de) (w 0x390c21988d3189e 0x390445981ab10fe 0x19e45a481991be6 0xca41ae86770c5a)) (q (w 0x106a721c8e5084a 0x1b3436780991ab6 0xd6416c82fd0046 0x9cc1378d7b0c46) (w 0x2ccc6d98dd49c8b 0x38fa724c36f1c8f 0x151446a870106fa 0x37cc3878dd50d9e))) (q (q (w 0x19dc31686790bce 0xdbc1db8e4911a6 0x239436187ab0c1e 0x236c0e383590382) (w 0x19246d08e4503c6 0xd746f986790cee 0xdb432b47ab8652 0x1b0c30782531c7f)) (q (w 0xd7471d81e303ae 0x6bc3d58df30652 0x2d2472188d9036e 0x2d2621286770cf2) (w 0x19141a78e0b1c75 0xd7433b8b490ca2 0x19462128df30652 0x218a5a4c37d0ba5)))))))) (q (q (q (q (q (q (q (w 0x38ec5484863878e 0x1b3458d82f919b2 0x37cc1ae83151b42 0x75c5484cd98652) (w 0x2c6c3124e4383c6 0x35ec1398099082a 0xbf436482cc9c8b 0x3914166c0070046)) (q (w 0x9bc6bd80bd0476 0x383433b8e4304e6 0x19e422580989c87 0x1b9446c85e7036e) (w 0x219450089950b3e 0x23841e286fd10d2 0x191447282cd0d92 0x1c3c1398d7b1c76))) (q (q (w 0x238c32888e90e22 0xda4721862d0332 0xca46f9835d19b2 0x112c57e80989c8b) (w 0x1b942f386791566 0xf1437e8865132a 0x23a438788e10b82 0x6dc0f181e111c6)) (q (w 0xd3c4728d7911b2 0x18b40cc8711038a 0x75c62788b31c86 0xca41ae8e0d1c8a) (w 0x33641b486511be6 0x1eac71f860e9c93 0x23640db81e30cf2 0x7141a788e51af2)))) (q (q (q (w 0x390c31681990e22 0x39140eb8c4f1166 0x37cc194835d1c1a 0x1eae66c83690ca2) (w 0x1b3c46b8c1d11a9 0x217c0058ce70fb2 0x9c437e82310c46 0x1b244708e49078a)) (q (w 0x112c2d3865711a6 0x35e446c87ab0802 0x714459834f11ca 0x75c0f088db189e) (w 0x390c3168e4503c6 0x33641b481991c1a 0x37cc47487110e1e 0x1b0c194835d0ca2))) (q (q (w 0x1c3c60746519be6 0x29046fc47ab8e22 0x1c8a66cc7f5181f 0xca41ae4e3f80d2) (w 0x39163618df29c87 0x2f3a5abc54b16ad 0x1c4453b4e4980ca 0x392e3668df294ef)) (q (w 0x18945ab83d911ad 0x198c1aa862d1166 0x1fe45cb8837078a 0x1c443878b2f0882) (w 0x238c32888df11d2 0x3ec17e4b579c8a 0x28ac1998ca1054e 0x23a43f787e90e7a))))) (q (q (q (q (w 0x18245b843339be6 0x14bc1df841b088e 0x235c23881630666 0x84438889cf1bd6) (w 0x23640d788b3036a 0x9cc166809916ae 0x391447185e910fe 0x392c46d865111be)) (q (w 0x1b2447086cf11aa 0xca413782490476 0x37cc58d81991af6 0x2f0446b433386d2) (w 0xd3c47283c518aa 0x6bc4598333038a 0x21fc04c8b5711b2 0x66458d87110e1e))) (q (q (w 0x8ec13982cd06d2 0x35ec194826f0492 0x1b3c46a86c911c2 0x391447185e91be6) (w 0x392c46d865111be 0xdf42188a668667 0x33dc0db88d311b2 0x237c46d88d50666)) (q (w 0x1c4438783690332 0x1d4725865111d2 0xcce6f986cf04e6 0xc5418982490389) (w 0xcce6f9826f0666 0xdf42f48cef099d 0x21fa304c7110e1e 0x299e46c87e9836e)))) (q (q (q (w 0xc3a5abc431086a 0xcca187c7450f32 0x1e661b48df305f2 0x26845fd82d318a5) (w 0x25e25e0c7f7132a 0x26b25fdc9650bd2 0x152c4444c538e1e 0x331c63788e499df)) (q (w 0x19a4375837903ee 0x261441b89951502 0x32343f987f90fee 0x1c44387859f172e) (w 0x6640eb81c711d2 0x236c72288e30bd2 0x2d5c6f9833303c6 0x323632888df0f32))) (q (q (w 0xdc425284630b55 0x1b3c6f94e4b86de 0x103c029872e9c9b 0xc2c50381bd0816) (w 0xa1440780ff0206 0x2a0453b8c530506 0x393446a837d13ce 0x6d40db889910fe)) (q (w 0x234c5ab8c8d11b2 0x71c47487110e1e 0x391447185e90f32 0x37cc19981e311b6) (w 0x235a4f3c65111be 0x15142a881590a7a 0x132c0c5818508ce 0x49c3b087e11ac2)))))) (q (q (q (q (q (w 0x204440780ff0206 0x23a43888a8114ee 0x238c185830d0bd2 0x1b24470412791ca) (w 0x32366f983c514ef 0x290437e8e2d0dfd 0xdec64689a1109e 0xc2c63788e5024e)) (q (w 0x71c474870f061a 0x194446f819903ae 0x78c46d8e4511c6 0x6d444c8df30666) (w 0x6bc45981b710fe 0x37ac46b41278f32 0x36045e888dd0aa2 0x314c1ba88e5191a))) (q (q (w 0x323647185e911d2 0x49c64681d718dd 0x1e640e381af1166 0xccc0f188db1c8a) (w 0x279c32888df1be6 0x32360488420824f 0x2cbc6c0c42510fe 0x215c1ba8a010b3e)) (q (w 0x1c4438786eb18a6 0x314e2f4819911d2 0x167c59783751b01 0x215c4c28a011502) (w 0x23a4388870f109a 0x1fcc5e08d889b03 0x39042cd862f0c76 0x23a4388870f0ab6)))) (q (q (q (w 0x26d4334463b8bd2 0x1fe444c88370362 0x18ec2cd8cc903ee 0x1c443878d810ab6) (w 0x314c2f4819911d2 0x198c1bd8cc68c77 0x1fe44c288371502 0x27641868b970fe6)) (q (w 0x69c43f88990882 0x239431d88b30356 0x49c46c8c5318de 0x71c47487110e1e) (w 0x17a43cc819903ae 0x78c46d8e4511c6 0x194446f8df30666 0x49e6f988e713ce))) (q (q (w 0xcce0a280a90315 0x8d231dc69d0f71 0x1946313862500d2 0x49e194812706b9) (w 0x17e203ec07d016d 0x35840c540b79032 0x49c2208e068f33 0x10d449347f99c86)) (q (w 0x276c46b49b59116 0x1f844268bcd1342 0xeac40789850b56 0x10841ba83970ba6) (w 0xaf417e81c704d6 0xc4c21288e9000e 0x234c1468287038a 0x49c149887f086a))))) (q (q (q (q (w 0x23843fc88d91c86 0x17a436788d50d92 0x1b3446d86c311c6 0x349c005426b9be6) (w 0xaf620f83db07b2 0xf12407c0930015 0x11c43e089d9869e 0x108415e837511ae)) (q (w 0x23a419487111a1e 0xa3414381c5084a 0xa4c43f843511a6 0x1b3446d8e43024e) (w 0x1b0c47186c911c2 0xaf66f986cf11aa 0x21343e0c9d91341 0xa1c0e288e90fb2))) (q (q (w 0x23840938e43051a 0x236c36188e30d92 0x23924eccdf30d9a 0x23741df8565153e) (w 0x235c6f5841b0a7a 0x27642678ca106ea 0x9ac07d80d901ba 0x238447188d5057a)) (q (w 0x1b2436186cf11b6 0x37cc47487110d9a 0x21fc21a88d3084a 0x236472181270526) (w 0x1b3446d426b8ff2 0x20d44ca87c0857b 0x238447185e90cd2 0x1b3436486c311b6)))) (q (q (q (w 0x1c3c143828d038a 0x49c13b8df311d2 0x1962135c26b1c86 0x25d23e0c6271ad2) (w 0x1c8a3fcc9610bd2 0x250a474c00507ba 0x187a4ecc93f0d36 0x10943e249db878e)) (q (w 0x390c135875493cf 0xcdc17e4127824e 0xd040e281d704de 0x234414a83630686) (w 0x135c20d426b824e 0x1f9c5c38b830eab 0x26422586770fe2 0x2f060038295036e))) (q (q (w 0x35c30d86971511 0x139442f8153153a 0xdc465f87011c4e 0x1c3c33b87f10c5a) (w 0x181c30283370422 0x8bc2df88dd041a 0x370430088db04de 0x156c1a08343038a)) (q (w 0x22cc14a834711ca 0x314e09388d1068a 0x3bc07284a302a5 0x2440dc8c530b26) (w 0xcdc19d83450332 0x18045e088d9041a 0x7146e086050c0e 0x9bc11783410686))))))) (q (q (q (q (q (q (w 0x23441a382731af6 0x32fa077c295024e 0x226433b84ff0c5a 0x3bc04c81b1017a) (w 0x6640038bc111b2 0x9cc1a288b311ca 0x181c137822f1af6 0x370430288e30c02)) (q (w 0xd041a181c5068e 0x3be14a812711a2 0xf0435286a717c9 0x103437f870106f2) (w 0x1fd45328a41081e 0x156c219859d0fe6 0x1f2a1bcc7110e1e 0x1ccc20686a71772))) (q (q (w 0x235c3dc8551078e 0x2c8c1f1853f092a 0x19dc21284510b4e 0x1c3c31686350c6e) (w 0x1f2e46988dd0e22 0x23541be84f3175d 0x238434b86c708ce 0x1f2c6bf8699078a)) (q (w 0x6d444c8309074e 0x21fc469837911b2 0x236c077808d1a1e 0x180446e85bf11c6) (w 0xcdc03a85e70c0a 0x35ec6e0833b045e 0x1c44387826f04e6 0x239413588cf0332)))) (q (q (q (w 0x7bc1a288b3068e 0x23441a08343038a 0xcfa077c295024e 0x2bf4135c05f0bc2) (w 0x9c405e844b0132 0x23621bcc295045e 0x18b421283791866 0x76433a86791566)) (q (w 0x239445980ef0406 0xd1c1a08345038a 0xa54388870f0686 0xd8c0cc812711a2) (w 0xde61a18da081df 0xa5442983a786d2 0x1f2e06c817a8bc3 0x23642ad86c71b69))) (q (q (w 0x181c4718bc10612 0x2acc70c8e150c02 0x36406d833f045e 0x7141a388e50012) (w 0x22cc14a83430682 0x47444c88cf068a 0x49c46885e101de 0x16743168c30975f)) (q (w 0x80c2ad84330cea 0x35ec43f88d911a6 0x2c04681b5151e 0x664388870f0232) (w 0xd040e2834711ca 0x27cc1a288b30686 0x49c46885e101de 0xf146e9408d852a))))) (q (q (q (q (w 0x16fc27687ab0d32 0x2acc70c860111c6 0x43c11788d911aa 0x3745d7833f036a) (w 0x66404680d901b6 0xd1c47285e101de 0xa541a18341038a 0x49c46883451166)) (q (w 0x23841e287aa811b 0x2f043648e0511b2 0x18043038117021a 0x3704117800b0c0a) (w 0x2a4c0eb826f1af6 0x71445989f3011a 0xd1c1a0834511ca 0x17840cc80ef0686))) (q (q (w 0x23614a812711a2 0x3be227844b0371 0x189208bc05f0131 0x29422f0c677082a) (w 0xbf25d7c08d0d86 0x7ae00380d903d6 0x2ee6046834106b9 0x21425e0c08d17e9)) (q (w 0x37bc3d54be59772 0x236436488e1078a 0x30c652888e51166 0x13fc27681151131) (w 0x236447083c50f56 0x45647288e31166 0x2ebc0cc8bc11861 0x2341ae8347011a)))) (q (q (q (w 0x31ac3ed8c1c9783 0x226446984f30aa2 0x235c45988e111b6 0x1b3c46a88e511c6) (w 0x1f6e0da8a510896 0xf1463584f318e9 0x238444c88d50aa2 0x239447188d71166)) (q (w 0x1f6a618c70f0bce 0x2ebc61886790d9a 0x2f941a381b5035e 0xd745288bc10d9e) (w 0x23452886c9011a 0x2f0618a81c48fb7 0xd743ed83690686 0x2f945dc808d14a2))) (q (q (w 0x29441d3835c8fb7 0xd8c618cbe5011a 0x314e1018ab29867 0x226463ac4f30dc9) (w 0x2acc46a81b50bce 0xa9c17e86cf022a 0x219443789950d0e 0x664528870f10be)) (q (w 0x349e47083c511c6 0x19dc2258451168d 0x31d26c0c68508ce 0x1b3c55988d50bce) (w 0x3a416b4c758e1e 0x21bc4268c749b13 0x23640da88991b02 0x1bfc31685450ab6)))))) (q (q (q (q (w 0xf145448d270dfa 0x239445988e111b6 0x2ebc528870f11c6 0xd741a183470fb6) (w 0x2346188be517ea 0x314c0468a510d9a 0x2f941ae8343068e 0x37dc3d54c53811a)) (q (w 0x35b470881b111b2 0x1c44469837d081e 0x238c2128c310332 0x314263ac8d5175e) (w 0xf64224862b0676 0x1f6c52886cf18ea 0x2345fa88b306ba 0x23343edc5c50b82))) (q (q (w 0x1c3c37e885f14ca 0x6d444c4c75811a 0xbf427981151a4f 0x179c10183370dca) (w 0x1f345a78627132a 0x1c3c63a87db0c5a 0x23946188bf50332 0x314c36788d511c6)) (q (w 0x2ebc47083c514a2 0x1704046835d068e 0x6d446c41158b8a 0x1f6e27984ed1132) (w 0x19dc2f3862d1c79 0x1b3446d81150cf2 0x238446a83c50fb6 0x30c45d7870f11c6)))) (q (w 0x1b3c5f2834711ca 0x2334046835d14a2 0x23452886c9011a 0x2341ae8343038a) (w 0x8d9772 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(11,59485062437019035034756677438475403335),(12,130868802688602808906743815),(13,70427603630808318149271692),(24,1835103),(26,25390246351217788077613065),(35,12765709902292852490266),(37,25390246441280434306392070),(56,544755278406032920444406988938),(62,673463562802440916150167601159),(68,96217066512527),(70,16174743615),(91,36271648864101102147436584),(92,788221204657979531),(97,96218677321870),(104,534854176828936409132123234440),(119,8892272009660383592600),(133,65977879126102),(137,118207768879242),(139,927826745054322822),(142,117659959230615),(143,12987070831177098764368),(147,516155),(183,257522660594037598166517596182),(190,119859250954395),(191,123709286916303),(200,977373487780929670),(202,14832279698),(221,13872496542762679066649),(222,222104838832168),(228,31131758528153741401669642),(233,13651113095330943262802),(243,100067437764751),(244,9335169527061367455956),(245,569508035411287266775788642451),(250,891425031574052344718489616454),(258,1053944579802652841),(270,299616552599009877521965965362),(271,13355924648406880313355),(273,32038452888361113923944458),(290,15975366782983527022604),(309,8375664076064151429259),(333,132503232192657),(336,9335169527061367455961),(350,1499238),(354,1094477525197996179),(355,102266796662930),(358,6863017558367844556935),(363,15975402816179129434132),(391,2103172047373022330904),(409,386607293668238144459582492876292518739985),(412,98416760938634),(429,1414162722278776874),(432,1761400),(437,220457719136328),(443,297137346941367964621597106216),(444,12550873271),(447,103375480398456633684475911),(455,70730683825120790760251596),(465,13208332681419164295238),(467,102816619561120),(482,138555109056627),(488,6775141880085588885621298107613254),(491,1139539913509396685),(535,12550807727),(560,8265082710607321956496),(564,27506272503542194532073478),(569,123709622419609),(572,990912328639144083),(573,34457559077345613054541842),(574,68623707742041399723032641328600703046),(599,35063092006408789468790858),(611,1761382),(624,3416435),(642,139104932995244),(647,12618009843415447429145),(648,139104060407989),(655,136903761952921),(665,73753441132047226266411154),(692,1139544312226996437),(695,121510733349021),(696,7933045819780329840787),(704,1135009373095297180),(707,12987016787981905813536),(712,13208332681418425950255),(713,132505379938511),(714,9298217479472999424154),(720,16979992751),(749,8892380109248801398926),(750,128106460790951),(752,72846488553454369823391887),(762,37783396483989687744757812),(766,1121528814205984944),(772,2454451367623817491130021256298518),(778,20106865613482366968483541180318138385),(797,15053088164031054315592),(799,33853944816845430664527916),(800,37480722275689318188646444),(808,8707921672960638042284),(848,1761394),(852,36272091640008665385730100),(853,62476312257366017395436919340032163912),(859,136355885244596),(860,16443654365),(899,1135039063265132714),(905,233105055793214),(912,213856219643910),(913,8486466158039661658246),(914,216055242899462),(915,11585073226335566356506),(916,218254266155014),(917,127242025229758921382625287),(918,91277847263391892178780174),(919,222652312666118),(920,224851335921670),(921,224853617901608),(922,8929066404872709161106),(923,37782916841616125547216970),(924,1914089222441615402),(925,11179654701873642389518),(926,3547451),(927,1715930838837313578),(928,125730867955240634914242567),(929,213308745809960),(930,216057524879400),(934,3481873),(935,3514641),(936,3547409),(937,35063091988392191936053318),(938,977399330599723210),(939,3514649),(940,3547417),(943,3514653),(944,3547421),(947,218256548134952),(948,15385070972624821370892),(949,216059672625224),(950,237503102304318),(951,3481963),(952,17531343052985563827470346),(954,17531121683048928624328710),(955,3350827),(956,3187043),(957,3219787),(958,1032518465439651539981880352866),(961,166584602312766),(963,3547439),(964,168776242905094),(965,218258695880776),(966,138554573168849),(968,1085491219147604166),(971,3547447),(972,47189459960805903966362084771255951366),(975,13355929156954310008879),(976,2744635),(980,3121467),(981,37783211944479808920223773),(982,222656742391880),(983,3099395317538511470598),(984,130307833077937),(985,4612122917624927993888),(986,2332704912893443004169322554933273),(987,114363101438023),(988,224306009833544),(989,139104597278829),(991,7651115062),(992,9298240006267967209642),(993,32039633624114613744893962),(994,100949254004974105169363023),(996,3023183),(997,981870491076845706),(999,3481935),(1000,7674777888649368436870),(1002,38689574245281106435366974),(1003,1067481768373346442),(1004,3383639),(1005,88518806937687),(1006,21269980649851854681295169527417667606),(1008,3514711),(1010,3383643),(1011,623996742093032377856596467912),(1012,15100813328),(1014,3514715),(1016,623996742093032377856596476104),(1020,9150675058121249792105),(1021,3023201),(1022,11584965139944509423645),(1024,1085489020191482032),(1027,11745468558),(1029,3449191),(1030,20106865603576428544311360690059599886),(1031,932341339932188806),(1033,1860046026913169450),(1035,8302025744398761451680),(1036,198465338834984),(1037,3416427),(1038,264948790594866604011866636302),(1040,114363102093451),(1045,3911169165215450349574),(1046,200664362090536),(1047,36573880323514957748928556),(1051,3481969),(1052,1053958323832209555),(1053,1085497818096238760),(1055,1103514963975757970),(1056,1085481323139809415),(1057,4722789855323438333994),(1060,1013430876330262673),(1061,316950433158366405036788400176),(1064,16174710961),(1065,102816552321087),(1069,316949224343168704206558650393),(1070,8486488679886492393677),(1072,4722929492203003412542),(1073,284758551601751309691831050254),(1078,202868486029374),(1079,3383667),(1080,209465555796030),(1081,230906032537662),(1082,76473708761179823231574216),(1083,235304079048766),(1084,284757342233196325944452268058),(1097,9298248963432396005392),(1101,783709904019308590),(1111,1117015863091470423),(1116,7600761199081552486428),(1118,1135030266030686301),(1139,1499222),(1140,8671005660219421343883),(1141,9298248997517256466510),(1150,3121521),(1175,299616551934913580619765579808),(1213,1013431426891784399),(1214,100949475365906288218857546),(1215,14832836817),(1216,113813011112078),(1217,968358042658816138),(1218,3383655),(1219,126451958292585),(1220,255044362110371238002880069646),(1221,2941231),(1222,91277699838055891182370830),(1223,783720353071489158),(1224,136349643186265),(1225,136347026006119),(1226,3449209),(1227,3088753),(1228,1013430327178813600),(1229,13577312604388730871887),(1230,73146911988722732079726738),(1231,123709286916241),(1232,13872496542763753201752),(1233,227057741840446),(1234,132506722107567),(1235,38690090862203211029659704),(1236,38689205319407381657403424),(1237,38689205319405182097276960),(1238,316949223900487379383126261798),(1239,36574286196931022469922886),(1240,114852675792886373586575389),(1241,8855473062466563088465),(1242,8265069165717538734161),(1243,131951059804241),(1244,3099395317540793450536),(1245,3481959),(1246,316947410622438425180156444710),(1247,36574286196931022201487422),(1248,1058466873409683663),(1249,1117024664621293736),(1250,15200693644016407478328),(1251,119311240405195),(1252,977397681265098894),(1253,1085491220020134095),(1254,94904920018759747295854618),(1255,569517102945257209550647640198),(1256,1058448728514674830),(1257,91277699689437103546294314),(1258,8855419025868775497821),(1259,129204092354606),(1260,9298249001915302977622),(1261,13355924648408021327914),(1262,91277847263391892245962766),(1263,11142671185715952746510),(1264,1094477525801844870),(1265,70730204196260227071967433),(1266,1711436585998581813),(1267,100953017158786137765634127),(1268,316949224232551299505336025136),(1269,309521583996834513706558095408),(1270,72846340956976084891861126),(1271,1062978716488294539),(1272,9335137998015416770772),(1273,96768768532615),(1274,10537107514),(1275,12416549017),(1276,3121505),(1277,1085491219751624864),(1278,3121523),(1279,1286268),(1280,3514721),(1281,132503500562592),(1282,1085491219751575712),(1283,3514703),(1284,12359597778953730048014),(1285,3449143),(1286,14630510679),(1287,12483739711),(1288,2292152473086237436776838848552986),(1289,2842939),(1290,3416379),(1291,14056842373115293614106),(1292,113643491624267574021652505),(1293,1139534415280070816),(1294,1040449725382910154),(1295,139103322103961),(1296,139103322218696),(1297,1139531116141191322),(1298,1990710),(1299,3481903),(1300,14362984543),(1301,3449175),(1302,8634058125577939419334),(1303,626472622208433566263493066932),(1304,38689094494803559316766734),(1305,12148146336),(1306,26599578134329822517215302),(1307,64685131804301781553561614),(1308,792729753295634571),(1309,139103053766856),(1310,9150593984536427307062),(1311,2892119),(1312,3416445),(1313,172077059768360),(1314,38689205319407381120532512),(1315,98967926202540),(1316,12081045679),(1317,213310893555784),(1318,101716906573977),(1319,12214329391),(1320,12215238719),(1321,842269349062525062),(1322,1058448728581857446),(1323,1062978718233223343),(1324,113643491664804369251631160),(1325,14020102025498623565916),(1326,2176963526167573512214),(1327,130304208887976),(1328,936862532081139847),(1329,1139534415481421978),(1330,3383631),(1331,10805313552),(1332,1139543211977187537),(1333,3416411),(1334,2842967),(1335,68009899709672679297040544),(1336,138555109933185),(1337,16644833409),(1338,136355549806721),(1339,1499250),(1340,8154433759264942268552),(1341,14631485535),(1342,990912328639307915),(1343,8892344067255361183910),(1344,13208413754460270542886),(1345,13208949687213974143014),(1346,1094495120404332698),(1347,128650578813027),(1348,133056611278947),(1349,13577366650333239574576),(1350,13651153631026661179442),(1351,932347939015483531),(1352,9150670557827942449320),(1353,100617059377294),(1354,132505715417264),(1355,9298172442926029996188),(1356,15772237997),(1357,5679292589441038684265956960772106),(1358,3383659),(1359,309521584070648513799190675530),(1360,2535600816102068336287974356025400),(1361,1040445877024571527),(1362,1116994424628682904),(1363,972895730300797011),(1364,3449203),(1365,3039547),(1366,3023211),(1367,13392912720395093475376),(1368,316950433158366410535554383914),(1369,9298244509318241452204),(1370,76171219020309195453202601),(1371,9298244509318241714380),(1372,623996742093032377854448730280),(1373,1040449725315760270),(1374,131949784834155),(1375,34758904975928346160709654),(1376,8633913992245169733770),(1377,1697927436652413020),(1378,113809252556943),(1379,1013431426891849928),(1380,3121515),(1381,17833685210871661313736710),(1382,121510599164104),(1383,13688060625574446301264),(1384,79172488314896),(1385,123709890977992),(1386,968388282987135177),(1387,309520072913306434920503533623),(1388,1697927436652413036),(1389,98967926169768),(1390,9150670557827942711496),(1391,128654538793098),(1392,8633918497494601515146),(1393,2580783),(1394,1013429227600117964),(1395,16645005533),(1396,1918659564040838266886),(1397,32340684347767820887670790),(1398,138550948733084),(1399,9150422825756194070571),(1400,129207784136843),(1401,765690008891220007),(1402,83571004350519),(1403,1711498159119638644),(1404,1058466322848465038),(1405,72846488503903778604712080),(1406,129207784038539),(1407,309521584070567438007828676663),(1408,123709622509772),(1409,1139543212648317098),(1410,1085497267669557424),(1411,139104060407925),(1412,896313094615187591),(1413,1058448728581857422),(1414,65288783458239154064924822),(1415,18740527172059268993302554),(1416,1139544862318485724),(1417,98967926177937),(1418,139100570198161),(1419,1139531116342493384),(1420,2040035),(1421,1859767),(1422,136904298930380),(1423,995414828620832910),(1424,113643749955257344492765209),(1425,132506252378321),(1426,123709555318944),(1427,9150598488137598763160),(1428,12349448352),(1429,123709823721632),(1430,139104060383445),(1431,106389641527148872540094481),(1432,101716906573991),(1433,1058466322915647686),(1434,120410617782426),(1435,123709823754385),(1436,37783396492988639521259576),(1437,38689094629935189986885658),(1438,114852565094406983399596124),(1439,4612122917624525439038),(1440,693282995252667918627511648273),(1441,1859799),(1442,139104597278893),(1443,8634067138824709456076),(1444,13208337187767973437478),(1445,8855450584058294812829),(1446,1135037413930541228),(1447,132506990739625),(1448,13356005721448725102666),(1449,316941969755201819257287737366),(1450,9298244509318241820880),(1451,88518270001231),(1452,32947139645564275264667654),(1453,986391133134340230),(1454,16711622828),(1455,101166412464273),(1456,1035925232752582790),(1457,228707009282110),(1458,8670987639222433071242),(1459,316950432568012044583183843357),(1460,131957302051020),(1461,38690238436163497690366014),(1462,1855553423610380396),(1463,76171182131347190535807180),(1464,4706014259679983407852216439144582),(1465,4722789855323438333978),(1466,38689094494809606832078874),(1467,38689094494807957900247062),(1468,316949223531480426020239458329),(1469,13577744960948678787176),(1470,114363102478471),(1471,11812470841),(1472,1085491219147604103),(1473,8486466158589753508040),(1474,1121520017039089872),(1475,130307229155533),(1476,16979968063),(1477,13208413754460270772294),(1478,37783212016548400826384464),(1479,8671005660219488985293),(1480,71032878418060948539039944),(1481,1058469622188753101),(1482,61147003124512628533347499552801423432),(1483,299616552193190518950048956448),(1484,1121528814004240556),(1485,986403780672577675),(1486,8707921672962785788108),(1487,76473561182725834091962572),(1488,1139544312227045589),(1489,1085497268139098280),(1490,123709354016928),(1491,8670983144970466771151),(1492,309519165923766794971609817114),(1493,1121528814205984976),(1494,190773858123838),(1496,2810159),(1497,123708816728209),(1498,76171514199766513923891408),(1499,990912328639324365),(1501,100949106390483070995275783),(1502,1715928639545819174),(1503,10737885233),(1504,101717107966124),(1505,4722929496601049923646),(1506,69521130771167260804972683),(1507,4746653365566915466453483746058440),(1508,517286693199637728055689100903967705489437),(1509,9298240006267967611082),(1510,12618090910408166268998),(1511,792729753094414482),(1512,37783396497491139637010488),(1513,1544798451580813394),(1514,76473450479738995181469900),(1515,1058466873409659034),(1516,936862535503724682),(1517,123709823385681),(1518,11544101021),(1519,37783101318056363772248104),(1520,124525262923408076350095440),(1521,8855265913380808163472),(1523,37783101309060161110409278),(1524,9335151511563212128460),(1525,76473745650166570851860680),(1526,120960977616923),(1527,120960977616971),(1528,120960976576587),(1529,13208337187768711700559),(1531,1062978719844114637),(1532,1085497266998477000),(1533,9298276032309361516649),(1534,132506990485703),(1535,132506990485680),(1536,132506722107537),(1537,12322848430735546228806),(1538,1012735900909727103666564030482),(1539,1085496717980950733),(1540,16174686365),(1541,132503500488861),(1542,1630361895557636173),(1543,1878069771674411100),(1544,1058466873409495179),(1545,9335137988668561154249),(1546,8929215044004330766538),(1547,8929282601297611768013),(1548,1085491220020101280),(1549,76171219020326789786992841),(1550,103367400792108542938767439),(1551,1085491220020125856),(1552,9298244509318174744777),(1553,70730278001249820706291850),(1554,599233709292125307270466224332),(1555,139100771745960),(1556,106391412666798571898282078),(1557,132503500488849),(1558,181974812164168),(1559,55497418992198156086805039802011418694),(1561,16174751807),(1562,132506990542993),(1563,1139544862318362829),(1564,120960977551443),(1565,1085496717980852429),(1566,1121528814004502732),(1567,136901010129049),(1568,8892389116998885998797),(1569,38689906390261073732845630),(1570,1612416766616059942),(1571,842273747646120104),(1572,132506721845329),(1573,132502963200081),(1574,130306826453197),(1575,1376413),(1576,986403230916870298),(1578,623994928667413969166757707983),(1579,599234011523580212577161568458),(1580,8486479672687237652682),(1581,1058466323519676623),(1582,73148129640483477639520461),(1583,871548477452536443168008413201),(1584,986399382491603098),(1585,13651153627726985224245),(1586,76473708765686172778922184),(1587,1058470171206344843),(1588,1040445877025063113),(1589,1711436585998639196),(1590,16979951784),(1591,2072744),(1592,13208413748962376736809),(1593,930969599633468175430514532391),(1595,1612398074985767010),(1596,121510599155912),(1597,1094495119531794579),(1598,132503232192687),(1599,9298244509318241714379),(1600,76171514199766512648708300),(1601,1085485721589465289),(1602,1139543212648243404),(1603,5111781311226121239401238533570702),(1604,132506990731433),(1605,5111781311226121239404537135620296),(1606,936862535235526801),(1607,871548477747684348347026112544),(1608,9335169527061703000269),(1609,1139543212782157992),(1610,130306356682952),(1611,9335151511563212128465),(1612,1067467474789310662),(1613,2596428235151942711924780267995153),(1614,936862535436583047),(1615,12080971933),(1616,12618090910408166268950),(1617,12322934001327489499150),(1618,329429557023886424276479991291152797139087),(1619,1085491219146563655),(1620,1562783159517790234),(1621,9187568543526937108682),(1622,70730204205267426326708425),(1623,1139547610023592096),(1624,2974031),(1625,1950092727471652890),(1626,15975159621799385546774),(1627,8892375600151817486536),(1628,1121520016837714127),(1629,9335137992516986142927),(1630,316950432973853928304224698400),(1631,37782916796574629567397917),(1632,1532072),(1633,37783396492987540009639992),(1634,1117024664621359281),(1635,37783396502006285545832488),(1636,113643491664796120766554137),(1637,104575551798932480008347677),(1638,16711639225),(1639,1058448728716075162),(1640,37783396411922195216072729),(1641,123709890822301),(1642,102816485294234),(1643,132502896591014),(1644,1589839395522699356),(1645,72846451542859436610936974),(1646,932356186829086859),(1647,981904030141407378),(1648,8486322025257252274310),(1649,896312544523829383),(1650,73148683047312037668110543),(1651,120960977551507),(1652,9187564045425740357849),(1653,120411087610010),(1654,614092012594657280801826586802),(1655,8043428987816261165072),(1656,614086269680446730454357508248),(1657,8670987648019868237962),(1658,11342651537),(1659,932341891634348177),(1660,109413622153383),(1661,1049465169229701254),(1662,1040428282691272873),(1663,132506990543021),(1664,85221950218374),(1665,1666464909611384882),(1666,132506990543023),(1667,85768416796689),(1668,1139531116342476954),(1669,5111781311226121239406186403037387),(1670,96768164479022),(1671,113811198722191),(1672,1085481323207401670),(1673,100062470725671),(1674,2596428236058895349062786290679850),(1675,9150670557827942441133),(1676,8620303888645783627377463232553007),(1677,15975159617400802197518),(1678,986407629500252314),(1679,579425458483194356600140841094),(1680,115154907229775632706363448),(1681,1711436585663078508),(1682,8929066404873044705419),(1683,15100813336),(1684,8634085135073625366571),(1685,18740527145033272645697550),(1686,1612398074918617126),(1687,986402131404865678),(1688,1058470171944542378),(1689,1666447868322136114),(1690,6862837375892594237487),(1691,13651113095329265180727),(1692,129206173147179),(1693,129204025663563),(1694,1878064824006098994),(1695,15975159617400802197542),(1696,93695994050526330485137446),(1697,14056995511447220715576),(1698,316950433453554854159270510648),(1699,38690238458685344789004344),(1700,599229175598864247485581377675),(1701,1089992620221554834),(1702,9335146996416699236506),(1703,9298244509316563935374),(1704,8302030247448095752349),(1705,9335092956520846581959),(1706,626468390340880123453956022476),(1707,9187491979584358441120),(1708,1121517267387154527),(1709,1049465171377447046),(1710,14020102025498824941675),(1711,1035947225669755014),(1712,15717511525130361974661126),(1713,85837127803393394184757267),(1714,13651113095330943262770),(1715,1121528814205788361),(1716,129207784546474),(1717,79170139185167),(1718,113259361722383),(1719,111225898279992691517685777),(1720,138553095626845),(1721,871548477895258300936769241117),(1722,1085496717980573866),(1723,13577366650333306880080),(1724,37782916796577929243131933),(1725,96768768655499),(1726,133055739748507),(1727,37783396497499936803774520),(1729,2596457950851484377201857268244509),(1730,129204898603178),(1731,101716571013289),(1732,130870499870139428324483097),(1733,995415378779332754),(1734,9335169526511208620205),(1735,1080977166776803345),(1736,8486321992267675230262),(1737,6862891440531216744481),(1738,9150566928848098377817),(1739,1085495068646342832),(1740,299615645461932319828600889361),(1741,1139543212648366256),(1742,100949253964441708053258310),(1743,8634062630277010899082),(1745,1080994218401956011),(1746,71032730812578761746538634),(1747,1058470170803527855),(1748,614092012926716688527107997874),(1749,614091408057942482793086238886),(1750,614091408131756480685688668326),(1751,833264898855501994),(1752,102816753770666),(1753,1135028616763613340),(1755,136901010202784),(1756,70729023428980979902275750),(1757,111225898316026438285582384),(1758,835670),(1759,123705796304985),(1760,623994626140594960057253593254),(1761,123152886276113),(1762,102816552460351),(1763,1139543212648267957),(1764,38689574240771459292577806),(1765,914332989407846546),(1766,1892438),(1767,127001713975385),(1768,119853948723275),(1769,1099002567986659442),(1770,1085491220020134100),(1771,133056612319331),(1772,104576031423286146071388186),(1773,2039862),(1774,1085484072456257681),(1775,75263897389748968135819408),(1776,990912328639144093),(1777,13355929156955920621615),(1778,1499256),(1779,1058466322915647630),(1780,2039910),(1781,8670983144970064019631),(1782,936862535503962257),(1783,12281716825),(1784,9150422813659485626426),(1786,9150670554525783662760),(1787,1008923974476701785),(1788,1711436585461702748),(1789,100617126486176),(1790,100617059377312),(1791,1080981022584717456),(1792,4908922546521090517159659511070923),(1793,4908922548032247791677945979453601),(1794,1117015867252736089),(1796,1085491218744606873),(1797,824257699600760999),(1798,9150670528687260426413),(1799,941344690761965702),(1800,1085491219280551951),(1801,1892466),(1802,128104850071694),(1803,8634058125027780444298),(1804,9298280541963685331113),(1805,6899884020519520125071),(1806,8634098642579275219111),(1807,1013428127618662560),(1808,65288783476248604570755208),(1809,1013431426891849943),(1810,100949106403997718168330257),(1812,1053963822531436699),(1813,102265051635847),(1815,14020088512500852285469),(1816,120410617364573),(1817,13208386729564038815782),(1818,1058466322848104590),(1819,34156176276252687316975656),(1820,9298086833846011830353),(1821,8744810635517526139046),(1823,69521130766643865874161798),(1827,343044673616602386927390417769985681703068),(1828,792729752087707787),(1829,72543851184605551442641040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573788,get4 s2573788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23208ac1ab1165 0x156c497408d9866 0x15e4580435d89fe 0x16dc5de86fc925f) (w 0x103a5d7c70f0c5e 0x1a6c4b74bb98f92 0x15444a64bbd92e6 0x1d844354be59192)) (q (w 0x2fd60368df90312 0x13bc618c6c111a9 0x314e5ae88e29867 0x108a63ac5e70de9) (w 0x242a584c0951612 0x23826c0c9090d36 0x36d637b8da1878a 0x237c5078b5710a5))) (q (q (w 0x2a245f94df3811a 0x31625f9c8d511b6 0x17a43734e078b52 0x41427986089c4f) (w 0x233c47188d50612 0x182604688df1132 0x1aa2716c2bf11c1 0xb54250839f0bd2)) (q (w 0x61c2ea85d10dfe 0x1f943b089bb10be 0x56429687ef0fd6 0x1704005867d058a) (w 0x7642a881c711b6 0x714459826f19fa 0xd0c1a0834506ca 0x1c3c1ee83d911ae)))) (q (q (q (w 0x18e442981990e22 0x189c2da8a57077e 0x2374507862d045e 0x294404688df0c5e) (w 0x236450888d685ab 0xb140db815902ea 0x7642e080990016 0x9c413789ef19fa)) (q (w 0xd141b281c51166 0x214c0cc83430682 0x8bc313808d11be 0x29445078a57077e) (w 0x18bc46e82d511a6 0xb5604688df0c5a 0x12863888df30819 0x214c0db826b0131))) (q (q (w 0x1f04138826f004a 0x2345078a510686 0x27e42c3426b8dee 0x9ac46c855b0e02) (w 0x66438783451166 0x23416a88df10a6 0x214c1b288d3141e 0x3714507426b941e)) (q (w 0x12642f58c2c8fd7 0x17441f7804d079e 0x6240c3852d0a56 0x217c3b087e5130a) (w 0x235c2a8870110d6 0x1704162815902ea 0x2c2da8cfd11b6 0x71c3e081c51166))))) (q (q (q (q (w 0xd0c1a08345012a 0x1fac547827104de 0x1c3c309826b080a 0x66452886f70e22) (w 0x23446f8a0f10a6 0x264c5c6426b85aa 0xdc41cb8a2d084a 0x1b1c34c86bb06de)) (q (w 0x235c35e86970aa2 0x2784162817501c2 0xb5404688df0dee 0x2a3c13880950016) (w 0x22cc135826f1c3a 0x71467e88db068a 0x294450783430682 0x1aee3bb87b8879f))) (q (q (w 0x8fc2e882210bd6 0xfbc02684990c36 0x6240c3852d0a56 0x1d843f28985153a) (w 0x15446fc886b10be 0x1c440ac817511ae 0x214c0cc8a4f024e 0xb5404688df141e)) (q (w 0x126435d8220809b 0x6240c3852b047e 0x8fe02c81270e22 0xf0c11f85271a05) (w 0x261443785d10bd6 0x21ac42f87610fca 0x150c46b85511bf2 0x214c0cc8a4f077e)))) (q (q (q (w 0x8fe04688df141e 0x15142a8847911ad 0x8fc5a843ef941e 0x37e442f8a9d0c36) (w 0xcfc15380e307de 0x237c1e78a89009a 0x9ac46e82d5011a 0x254005826f038e)) (q (w 0xd144598a8f04e2 0xd040e28cfd11b6 0x1365288a0f0686 0x13211fc02d0841) (w 0x136507885306ca 0x199c009823d0ee9 0x20dc250840b0c3a 0x5840ae8a65153a))) (q (q (w 0x37e45d4885f10ce 0x49c388870f0aa2 0xb5404688df149e 0x13446983c71be6) (w 0x283a1e7c26b11ba 0x3a46b043ef868a 0x12660c4818701ce 0x128602780570941)) (q (w 0x1aee0b580030eb9 0x1aec06486bd0e69 0x238c24c81590942 0x33f446d85e91776) (w 0x22641a18341038a 0x23640db81b510fe 0x198c2c3827703f2 0x299441b8a010cce)))))) (q (q (q (q (q (w 0x217c43388690ec2 0x1c443878df910d6 0x214c0cc8a51024e 0xb5404688df141e) (w 0x234c6f9826b11ba 0xfbc45983cf009a 0x38c34a87348943 0x235c507833f0a7a)) (q (w 0x22cc2508545079e 0x2e146da477787de 0x23642a2826b17e6 0xfbc45984a10ab6) (w 0x290437e8831130a 0x234c6f986631066 0x1c3c04688df009a 0xdf423e47e585aa))) (q (q (w 0x1f9433e86c711aa 0x237c38786631062 0x37cc46e82d5011a 0x12842ae804d11a6) (w 0x9ac2e283ef1166 0x39c050813e88fb 0x1d6441b87310cce 0x28dc3f187df00f2)) (q (w 0x23540828377099e 0x17b447187b9170a 0x1c3c23e85e90bd6 0x23446f81990e22) (w 0x1344698df305aa 0x15742af8545119e 0x6d444c81b710fe 0x22cc250855b11b2)))) (q (q (q (w 0x1e6507885307de 0x1b2c0138cc51b59 0x7945e782750d7e 0x139403c88db0d8a) (w 0x9ac0468a510b56 0x12842a2855b11b2 0x5d40bb800b001a 0x22cc1e788d70eee)) (q (w 0x36b203cca0f07de 0x1afc14680271386 0x1b140f28bcf04ea 0x182435e8e02804f) (w 0x9ac528802711b6 0x5dc00581b511a6 0xf3c46b877702ea 0x23640db80791bfe))) (q (q (w 0xfbc45984a10ab6 0x2340268a0f10a6 0x17a41848d7e804f 0x23446f8db511c6) (w 0x236c026c8cf05aa 0x1e636386cb0d82 0x23640da8899004e 0xfbc45984a10ab6)) (q (w 0x1262013ca0f10a6 0x6d445988990202 0x1c3c2ce88d9035e 0x283c42981990e22) (w 0x1b2c3638dd68143 0x6d444c810511aa 0x8bc429855b11b2 0x233c5288a0f004e))))) (q (q (q (q (w 0xdde0b9853e84d7 0x6bc46c854911ae 0x2842a2826b1166 0x187433383bf050a) (w 0x2a7441b8a010c36 0x217c43388690ec2 0x237c429870f10d6 0x237410882d5011a)) (q (w 0x29445078027045e 0x1e446a40a1919e 0x23640da8899020a 0x37e41f788b30ab6) (w 0x237404688df10a6 0x29445078027045e 0x33240854079919e 0x4040c384990252))) (q (q (w 0x22cc44c826b020a 0x186c46c81af036a 0x1d8454e89950882 0x21ac42f88650142) (w 0x237c429819900f2 0x237410882d5011a 0x29445078027045e 0x1d840c340a1919e)) (q (w 0x32fc6fc812910d6 0x236445988990ab6 0x21fc0db81ab0362 0x237c42981990142) (w 0x8bc46e82d5011a 0x2865288a0f004e 0x62c2ce83f50095 0x21ac43487611402)))) (q (q (q (w 0x37e427e84f70252 0x22642ad8cbf0202 0x6ac0d888d91166 0x664388870f036e) (w 0xb5404688df10a6 0x283c013822f11ba 0x28406588cf14a2 0x1ee427c810a8097)) (q (w 0x237404688df087e 0x1ee424e82d684d7 0x198c14283a50e86 0x62c036826b0cce) (w 0x214c0cc870f0252 0x1d8404688df141e 0x5140558a8a85af 0x2d20a2c3330316))) (q (q (w 0x3ac09287b9087e 0x21c16b81450306 0x1aec3a383c70786 0x40439887210e4a) (w 0x6645278127020a 0xbb404688df10a6 0x233c43f80cb05d6 0x21ac3b087590ea2)) (q (w 0x15c30d8867106e 0x1e442f8a9d0c3a 0x237416a82110096 0x29445078027045e) (w 0x30a446c404b8142 0x283c4298711036a 0x5a2092c08d11be 0x1aec3ae85250096))))))) (q (q (q (q (q (q (w 0x49444c81010006 0x2a74500861d00ae 0x32c03c885f10d2 0x84416a81270142) (w 0x283c013822f11ba 0x42a001c8cf14a2 0x1c442668a9b0612 0x2944013822f11ba)) (q (w 0x21fc3f087570006 0x1e62025ca0f119e 0x1e618083050272 0x1d0c6b082830489) (w 0x2ac05486668143 0x1d5c387813d0316 0xa1405040a98ebe 0x60c07481370166))) (q (q (w 0x149c02580790152 0x1d3c00188530332 0x219c41b886b0ebe 0xf0c390887f0c36) (w 0x2a7430e83c7010e 0x23446f8df910be 0x8bc46e82d50422 0x1d1c5288a0f004e)) (q (w 0x12e4678a4f0e4a 0xa143dc85f70cc9 0x12c0c3849901d6 0x214c0cc870f0786) (w 0x187443388370ebe 0x237c6fc885f153a 0x237416a8211011a 0x29445078027045e)))) (q (q (q (w 0x2a2a025c73110fe 0x1bc14283cd1be6 0x12c35d81890932 0x66409387310f8e) (w 0x219c41b875f10a6 0x37e442f8a9d0c3a 0xb54108808d11be 0x283c013822f11ba)) (q (w 0x103a025c87f14a2 0x198c04e85f90b8e 0xf341cc8df30cce 0x158c40a87c706e6) (w 0x14fc3a287330ac2 0x1bc1808309060a 0x2a446b815900da 0x39c6b181870316))) (q (q (w 0x664388870f0096 0x20dc503875f0006 0x18741df861b10ce 0x237c6fc885f153a) (w 0x237416a8211011a 0x21fc5288027045e 0x60409181b9119e 0x622025ca0f10a6)) (q (w 0x2a6a02bc05700d6 0xe7c1d2874105d2 0x2740de86630f5a 0x29043878285015a) (w 0x1bc0198867106e 0xdd40e5874080f3 0x234c3dc841b0e66 0x10945ab843f013e))))) (q (q (q (q (w 0x3ac07480791516 0x6240c38bf500de 0x20dc52087570006 0x12c01983bf10ce) (w 0x217c54e861d00ae 0x84404688df1bf2 0x9c11788dd05aa 0x214c0cc875f14a2)) (q (w 0x1e6467887f141e 0x10fc13584e90f71 0x1caa043c08d11be 0x2741d280b70b8e) (w 0x1ccc04386670cc6 0xc0418482e9060a 0x1b403780a9027e 0x23446f870f0306))) (q (q (w 0x283c42981990eae 0x2aec46a406d8066 0xe7c03a84cf11b6 0x198c05a83a50bd6) (w 0xf0c46987ad087e 0x6f43ad816b078e 0x1c3c14282830ece 0x214c0cc81270e22)) (q (w 0x1d3c04688df141e 0x234a037c3bf0fc2 0x10945ab8075083e 0x3a40378a8b0166) (w 0x1e4036818b01d6 0x15c02580010066 0x233c429819910fe 0x21943af874f0006)))) (q (q (q (w 0xefc30d8867106e 0x37e442f8a9d0c3a 0xb54108808d11be 0x283c013822f11ba) (w 0x37b4469400194a2 0x23642ce8587084a 0x2944388870f036e 0x237c50788530332)) (q (w 0x11042ce404b811a 0x445981af11b2 0x18741df804b10fe 0x1c3c6fc885f153a) (w 0x237c42981990e22 0x237410882d5011a 0x29445078027045e 0x129c70a86f48003))) (q (q (w 0xfe41f1817f082a 0xcec0e2853d0a7e 0x8bc1168b5d0682 0x283c5288027044a) (w 0x1b1c026404b8b56 0x13cc46a86cb11b6 0x136272804b11c6 0x236c37486c51b69)) (q (w 0xa0c3b489eb109e 0x3a401b87ad037a 0x2a6c0a0814300d6 0x1c3c36983091682) (w 0x23446f88530332 0x8bc46e821105aa 0x233c5288a0f004e 0xcec68e40378006)))))) (q (q (q (q (q (w 0x146446a84cd08ce 0xdc471804b0a16 0x235c0db887f009a 0x157c2a8855d11b2) (w 0x1f8400085450ab6 0x9c42987110eae 0xfbc4598003141e 0x12c35e8caa8003)) (q (w 0x1bac36289868007 0xc4718db50612 0x154446c88d7009a 0x1bf41df85450ab6) (w 0x208c434861d1bf2 0xfbc459800110ae 0xb5404688df0e1e 0x9c11788dd0422))) (q (q (w 0x64678a51141e 0x134001803711c5 0x22cc43f855111ae 0x1d6442981af036e) (w 0x18741f583bf0ffe 0x151410887f3153a 0xb5438786fd093e 0x43fa8a411bf2)) (q (w 0x283c013822f11ba 0xe04688df14a2 0x156c46b83771165 0x151400188d90a92) (w 0x290430e8df9077e 0x43f987f5153a 0x84416a808d11be 0x283c013822f11ba)))) (q (q (q (w 0x156c607400194a2 0x49446c88b30fea 0x444c81b5034e 0x237c013822f11ba) (w 0x283c5288853011a 0x1c443878c5e8003 0xd0c1a08b128007 0xec0e2402786d2)) (q (w 0x67c013887e806f 0x1b0c6d0403b8332 0xf7c5cd404b8d92 0x37e447e8a8a809b) (w 0x9bc15d8a4880af 0x1b60b6833e80d7 0x3612037c7fb1515 0x1e609388d1045e))) (q (q (w 0x21e0938cc111a1 0x348a04ec56511b1 0x186c04fca9d10be 0x28646e862f1512) (w 0x214a054c8e50096 0xde409388d106c6 0x239a055c12711a2 0x22ca056c89909e6)) (q (w 0x13cc65040b78aa2 0x41a388e481cf 0x9ba000c12711a2 0x1b0c000410198fa) (w 0x154450b8c6a824b 0xd2461341378e22 0x2384238813711ca 0x235c36488d503ae))))) (q (q (q (q (w 0x5d436782fd1166 0xcfc0ac80d902da 0xb0409288e30156 0x4e609388d10002) (w 0x238409bc471026d 0x1b3c46b86c911aa 0x239419f815902ea 0x4e403688b31712)) (q (w 0x409388d10582 0x2342036c12511c6 0x21a09cc127068a 0x235c0bb800b03ba) (w 0x49447188e5026e 0x235436488e102b2 0x4e445980010d9e 0x1b409388d1067e))) (q (q (w 0xd241a58e0a810f 0x49c46880871712 0x8c08b40878002 0x9d40e2828f1a1e) (w 0x2e241a4834b179e 0x45e036812711a2 0x2eba09bc0231a01 0x17a405488dd04ba)) (q (w 0x2341a188df0f82 0x12c09b8275119a 0x21c17e811711ca 0x2c6c36488db11c2) (w 0x238c00080ab0d9a 0x234419f806d024a 0x10d45dc4087824e 0x234c43f8d6f06fa)))) (q (q (q (w 0x343c13b828f0bd2 0x9bc46d88d500ea 0x237c36686cf04ea 0xd2c62381d70202) (w 0x49447187110e1e 0x21c00082bb00da 0x2036c12711a2 0x21c09388d100d6)) (q (w 0x17a468b88de80d7 0x1a1c42289bb0ba2 0x236c03c82531512 0x71c0eb81e3188e) (w 0x238c03683c500d6 0xb0c47082a7024a 0x49c4688001010e 0x2342e087c080d7))) (q (q (w 0x2036c0010d9a 0x1a1c54488db0d9a 0x18bc37e885f10de 0xf1446f806d11ba) (w 0x2e24046834311ca 0xa9c16188e100d6 0x49c468870f010e 0x2eba035c1250002)) (q (w 0x7140ef88db0bd2 0x2341a1834111be 0x71c000812711a2 0x93c313406d8d36) (w 0xa0443f40798f82 0x1f6407388d6810f 0x1ba42a2884d08f2 0x1c3c472804b17a2)))))))) (q (q (q (q (q (q (q (w 0x238c279812711a2 0x2054c0010d86 0x315446b41018d92 0x31ac1be855111a6) (w 0x213c4c28a411502 0xda43ed89a1109a 0x236c2e086cf11aa 0x1b40fe81df11ba)) (q (w 0x22cc47283c5038a 0x9241a283470682 0x23440e3812511c6 0x1ac00080ab024e) (w 0x404470808d11be 0x45e2358bde80db 0x133c26686fd06f6 0x213442787d91482))) (q (q (w 0x2b405489a10616 0x1c3c06e810d1132 0x3ec04688df0e22 0x235447186cd11b6) (w 0x1b0c1e288e50d9e 0x119c71840a98002 0x133463588d7024b 0x213c3ec8a4101ce)) (q (w 0x226405689a1109a 0x7bc054800b0222 0xd0447283c5038a 0x1ac388833b068e) (w 0x404470808d11be 0x23441a182fd01f6 0x238c36688db024e 0x1b436788d50d86)))) (q (q (q (w 0x234419b80010156 0x9a036c06b024e 0x28415e40a98362 0x239436488e1078a) (w 0x237c1088001068e 0x23440368233011a 0x3794369806b024e 0x21c4635406b8002)) (q (w 0x17a42e8406d8e2a 0x27e463540a19512 0x112c33c40ab8b36 0x40614f8b04815b) (w 0x233409bc28d19f9 0xec18f88988273 0x7141a288b3033a 0x2f3a01dc3430682))) (q (q (w 0xdf4469413d82ea 0x1ac2128a44827f 0x23942ad87190062 0xec1a288b3068e) (w 0xf645c1414591b2 0x235427689a882d3 0x18b4430416b8d8e 0xc403581450cee)) (q (w 0xd1c472855b0e32 0x71414f83451166 0x51646c83430682 0x2f0a0b6c6bd11c5) (w 0x60e03586f50d32 0x26a20c4c6bd11c1 0x30a20c5c71900d6 0x13bc4d188990fe6))))) (q (q (q (q (w 0x8246db86c111aa 0xc840c584e50306 0x23820c1c71900d6 0x60c471806d02d6) (w 0xd040e2806b0076 0x156c38c80310686 0x22cc1a388e511b2 0xee0a288df068a)) (q (w 0x238a0a2ccc70dfd 0x81c53c416b8d7e 0x60e0da83690b5a 0xc7c0c5c1b506d1) (w 0x1ae42d286f4833f 0x77615982f28397 0x36ba0efc0bd0131 0x74447d424585ba))) (q (q (w 0xd4c282426b9252 0x244c4318910851f 0xaee48c891d122e 0xb060e3821104dd) (w 0x24120b7c1d102dd 0x2912161c8f90436 0x1c744d542d58e3a 0xba60938d4085af)) (q (w 0x94175c23b04e1 0x58c45942ed800a 0xde62c588d28667 0xf0e14f829918d9) (w 0x258a1e7cd3f0ed9 0x19e21f1c90b03a2 0x1c5c38943ef889e 0x49c5b943f5824e)))) (q (q (q (w 0xac615882f6887f 0x257223ec4711a6d 0x103c206837d078e 0x24140e8895c8933) (w 0x378a250c26313ba 0x12b429044e98c5e 0x14961be840e89ef 0x149e38b84351095)) (q (w 0x14b22fbc6451869 0x7942f245f99952 0x18260ec827283cb 0x1ee235dc5530f59) (w 0x18aa392c5570aa6 0x155c35d472b87be 0x199436d86fc8d77 0x1d0e0b98bd68e83))) (q (q (w 0x2a8a3a3c48908f1 0xfdc3204751811e 0x1d6e3b7861a8c83 0x6f23aec5490b39) (w 0xf645be476193ca 0x22c1ed841e8ecf 0x1dde0ce8cbe8ed3 0xfd23ccc3d91701)) (q (w 0x19da3edc62f0eb6 0x32cc3b647e588ba 0x1fd656486fc8fd7 0xf5431447fb8c36) (w 0xf6453d47ff8c8e 0x11342d848239452 0x16b42ba899e90a7 0x215e5d984730b62)))))) (q (q (q (q (q (w 0x218656e83ad0ce5 0x22ec2ad84331489 0x1c0430b852c90c7 0x219e1a88a4c8c2f) (w 0x266247ec44310b9 0x31724c3c1b508e6 0x1d724c9c3710ac6 0x29123aec7170882)) (q (w 0xc449b84410ab6 0x110c23949c38e2e 0xeec1da867893cb 0x53400f819093f3) (w 0x7e16e82e102a2 0x33ea0c8cbff1475 0x10042394a0f804a 0x285e0bf85aa9423))) (q (q (w 0xbc251bc54b1995 0x159453d4a4d838e 0x180c6cb4a4f8062 0x306428985ac8c07) (w 0x1c9e093872694a3 0x16b42d78515133d 0x82c6cd820494cb 0x49c2a58a44951f)) (q (w 0x2a5420183729537 0xa8c1f74ac98cee 0x2dce2b18b1c9627 0x210a5c4c5bd0ba1) (w 0x17525cdc1270436 0x16f640280130b7a 0x2812587c127161d 0x2c742d84ba9963a)))) (q (q (q (w 0x15d42bc817f175f 0x16c42bc8b1c9773 0x191433b4bbb8b5e 0x21260db884897a3) (w 0x16aa5ebc4ab1591 0x3842994bf389ca 0x284415045338d2e 0x28462b285af0b5a)) (q (w 0x34ba5faca210b59 0x303e3158afd00ca 0x91e123824f0c51 0x19dc33c86531879) (w 0x115622a8ddc849f 0x1f6a613c21b0659 0xa4454747db8b6e 0x30b62db868a951f))) (q (q (w 0x2a61ac2771891 0x20b43214c3d821a 0x1ca43a48084905b 0x2d8c40d861e988f) (w 0x2b242d84c5d8b6e 0x317e2d78ac9974a 0xdca654c1271345 0xf1c3cf4cb38c0e)) (q (w 0x331658e85ac8f3f 0x2992664c4591441 0x2b8c1984cfd8366 0xbf2571c21b13ba) (w 0x7e16c81c1003e 0x3406463869b1195 0x24c215cc7890571 0x166c2ce84ed0866))))) (q (q (q (q (w 0x340e04a82728f13 0x1d40e3825b1a19 0x33c15c4d1d84ee 0xae65e788cc819f) (w 0x16425e7c0930185 0x9342fe4d3786fa 0x25413a45fd84a6 0x166c27688949a7f)) (q (w 0x22e464747898f12 0x38e46474d419192 0x1e246a0855b12f2 0x323e1dd80448f13) (w 0x363c44284311121 0x11042768970910b 0x25526a0c59d0b36 0x10cc4924d638e2e))) (q (q (w 0x24962cd859f0a92 0x9c25e1c5491785 0x41444c42898512 0x28c60e88a309aff) (w 0x1f5a624c5e71891 0x22223ebc0690c46 0x1ee2444c8970a92 0x14922aac5590aaa)) (q (w 0x236a504c1d11412 0xfa42964d859c26 0x151c5b18a4514d6 0x14003817a9b1f) (w 0x2bbe577896a82f7 0x10fa5c4c7791711 0x74446d4dad8566 0x2d260e88b489b5f)))) (q (q (q (w 0x145e28b80f302a1 0x36d615984710d15 0x371633a82531565 0x375e0b281670e5d) (w 0x2eaa521ca430621 0x119c2a04ddd8c5a 0x379623587ae8a83 0x2b6a6f9c62f1719)) (q (w 0x74471942098412 0x24ac60e895c95b7 0xacc1e28686983b 0x382e38c88e49c07) (w 0x218c4a14e1d91b2 0x389c4b54863910e 0x237a718c95d12ce 0x1e1c1318087810e))) (q (q (w 0x1e1c4ef88dc9c7b 0x1c7c38c89729c83 0x243c4ee892a9c87 0x246c10d89669257) (w 0x7040e182a49c8b 0x393e0d88c2a9c9b 0x34aa683cd0710fd 0x34d448d4d2b8436)) (q (w 0x394621888de9a6b 0x22ca433c31b10cd 0x32220cec899033a 0x13fc4984e538c8a) (w 0x13fc43d489f913e 0x167444f8433112a 0x13fc4bc487b8b36 0x156c464489f9162))))))) (q (q (q (q (q (q (w 0x166c2a48e389cab 0x156c4624e578b3e 0x13bc44c4e5992e6 0x152444f4e5b91aa) (w 0x39544bc489f90f6 0x227e44f8e569cab 0x19da72bc4ef11a9 0x6ac6db4e5d81de)) (q (w 0x6ac1b44e5f853a 0x398e0d088989cc3 0xc545014e6590fe 0x25044ec86fe9ccf) (w 0x6ac6154e699286 0x39b61ec8b649cd7 0x1b942f38af70ce5 0x2af655e88dc9cdf))) (q (q (w 0x1942355c49f0d55 0xd4c2e08e718c8a 0x23a273ac6cd1ce7 0x10c44d54e7795fa) (w 0x253c6ca89249cf3 0x21ee43d889f1112 0x2bb2444c29f1c31 0x14ea44fc29d1cc2)) (q (w 0x27644df492582e2 0x2504702893d1272 0x25cc59c896e9b2b 0x34044d088c09cc3) (w 0x248410d896c9cf7 0x2bbc3ed89709cfb 0x25e44ba896312d6 0x1a6c37e47db923e)))) (q (q (q (w 0x398673089709cff 0x26cc44888931341 0x33642cd49b3912a 0x25dc4b488c70ab6) (w 0x27164d189c4918f 0x39e44914cd98bd2 0xc546274e81927a 0x313a742ce6b1d07)) (q (w 0xc5464f489f913e 0xa7c3008ab29d0f 0xf147374e89837e 0x213442f86c911c2) (w 0x1ac16b89a3084a 0x1b0c47184ff11ca 0x398c742887e9cdf 0x39be0918e6f033a))) (q (q (w 0x154c42f8bdf0df9 0x268c186830b0876 0xf1459c82d71352 0x3a1647184ff11ca) (w 0x36ec35d827b0379 0x1be421d8831061a 0x26a44d189c50d4e 0x236c2f489bf05ae)) (q (w 0x1ac74288e10d8a 0x237c47184ff11ca 0x21fc741889e8d4f 0x39bc353819d1cc6) (w 0x672353c1230d86 0x10ec355489f86aa 0x26a44df884d086e 0x10de2f489a305ae))))) (q (q (q (q (w 0x1aae1a985110389 0x1aac731c29f0ced 0x23745448de30c5a 0x236c46882551cea) (w 0x9ec3dd8dba8d57 0x1a7c18687ad037a 0x10ec4e286990d3a 0x1aac46f85e9137e)) (q (w 0x26a4212854507e2 0x20c427f86a705ae 0x23845b1881b1346 0x1b3446d806b0d92) (w 0x48c44f86c311c6 0xd4c0e2430d8d4e 0x1a9e189831507e3 0xea44fc3450339))) (q (q (w 0xc361868e6f8b1e 0x21b6140886d1add 0x17a422082810cd1 0x9844748d6c9d07) (w 0x1e4108823500c2 0x69c1b4835104ee 0x3592742c25500d6 0x2ef64b78967177a)) (q (w 0x25844ae869b1ab9 0x302a6aec95f12ca 0x37bc4df4c0b834e 0x238c1e28c0b11be) (w 0x238418688990d86 0x1b3446d806b0d92 0x156c02586fe9d17 0x268c42f8e8b1166)))) (q (q (q (w 0x2262745c06b11ca 0x3a2e1868e8b062e 0xc3444c4e8d86aa 0x3a3e0d88894861b) (w 0x26ac2a284250d55 0x2d8c40d8def1352 0x1ac74586cd0d92 0x20c474188e28d57)) (q (w 0x236c46f89a30d86 0x21fc68386cd0d56 0x3a341868317162a 0x26a2186c06b1d16) (w 0x18bc5b546ab9cb2 0x3a2e0d88b5e9bdf 0x1fcc3c488631245 0x110472c47899346))) (q (q (w 0x21344d489ab1366 0x270c4a148639346 0x13b4443893d1176 0x218e369858f10c6) (w 0xc32491c42517b1 0x156c45c430d9cde 0x22e64d489ab1c72 0x21f643e84411189)) (q (w 0x247c45b869b06b9 0x49c44e8921123a 0x38a21aec1271b26 0x49c19749b387f6) (w 0xcc60938330865f 0xcb219ac1270669 0x49c3fe432d824e 0x270e09389dc8ffb)))))) (q (q (q (q (q (w 0x3672292c58d0a49 0x160c51b458d8b16 0xb3601282cc93bb 0x26c20c1c31f0305) (w 0x1c6c6dd49b18e32 0x1d762c1875c946f 0x3a0a571c12715c5 0x128c7254d938e36)) (q (w 0x7ae06f81ea9b3b 0x7a2fcc1270bf1 0xdbc301401f85ba 0x6960d288568c07) (w 0x2dd242bc35f1461 0x49c2504a31824e 0x5be1af816e8943 0x12625bac71f1935))) (q (q (w 0x1c645e144998b12 0x1fae09387ea8b13 0x1f722c2c5851a81 0x49c5e447dd8b06) (w 0x2f2638c89a89787 0x77264dc06b1c79 0x162c6ec41dd824e 0x309e0938c268b17)) (q (w 0x212a5cfc6ad173d 0x160c2c4484b8e2e 0x16261af8a088b07 0x24b449488eb1341) (w 0x25c45de895e91d7 0x12941b88c229413 0x33ba5decd9f091e 0x26ac4ea887d0882)))) (q (q (q (w 0x17a45ba487d9352 0x2dd60e382fc93ab 0x1bf2611c29d1bf5 0x29042ae86e50bea) (w 0x2d8c036830b132a 0x1a6c0938b3910e6 0x1b942e386848beb 0x1f644378995179a)) (q (w 0x171e238885f10ca 0x9dc21285e70cf5 0xdf44e185250b9e 0xab44174cef80fe) (w 0x1a1c31a863708d6 0x1a6c2db8de31886 0x21cc55487130ede 0x20be18688d88c6b))) (q (q (w 0xf1446f89bf0579 0x350647188e100d6 0x23546ddc4f31131 0x35064718d411bb3) (w 0xd0c1a088511565 0x1ac46e863511a2 0x2cca6fdc8e50bce 0xdf446b88d30896)) (q (w 0x38a62678ca106ea 0x2ce0598c350169 0x18b446b855116d5 0x38446b686731bce) (w 0x4bc6b080b300ea 0x37ec71480ff0206 0x21fc18586cd11b6 0x1d2c44c88e51166))))) (q (q (q (q (w 0x7ec2f388731456 0x269c4d1884d0dca 0x23846a083c500d6 0x238c097c8d51b76) (w 0x20bc0d781b7036a 0x4fc46d474b8332 0x1d2e364874a827f 0x86c51886830c3d)) (q (w 0x5641df834711a2 0x119c2b2853d0a72 0x236465084cd11ae 0x1dbc43b87e1061a) (w 0x1ac47088dd0e26 0x397467788d2986b 0x33be43f8277010e 0x2f34621837b0c75))) (q (q (w 0x1cc43e383cd08e2 0x33bc130807f00ee 0x31746f1862d07da 0x2264279887f1512) (w 0x21dc3f08a0711aa 0x1dbc4dd876d0f0e 0x86c03588e10e26 0xd1c46882bd11ba)) (q (w 0x40c07f81b7035e 0x1d2c47184f3186a 0xc3446c81b51132 0x270446940ff91aa) (w 0x235c1be84670aca 0x40e65084cf099a 0x236c51b862d0ca1 0x268c41886cd1636)))) (q (q (q (w 0xd1c73a808711be 0x1ac12a80ff06a6 0xc3446c81b70e96 0x174207fc6c911c6) (w 0x9762db861b04ba 0x3fa15ec7cf0a49 0xa0444740ff8d86 0x268a31dc21b1c8a)) (q (w 0x20c44c28a9d04ba 0x252212ec62f146e 0x97452088c31c5e 0x1a6c4d085e9109e) (w 0x15442e38c6a8e97 0x1a6c3a588c51296 0x9762f4825c8b8f 0x1d2e2d88ba50a41))) (q (q (w 0x24ea447cb2708c6 0x250c49c893d04ba 0x230e6df8b3884bb 0x49c6618df11221) (w 0x15440364bcd80da 0x2eb60938bac986b 0x313c45d81271869 0x250c4a08911126a)) (q (w 0x11c45d68cca986b 0x25e44a68be5123e 0xedc3a5494d9192 0x2f325d6c5b10cf6) (w 0x2ce45fd48c39186 0x22f40364bcd938a 0x22f64ac895712b6 0x35725fdcc6b11c9))))))))) (q (q (q (q (q (q (q (q (w 0x84431485c70d9a 0x289c4f28d6d04c2 0x268c42f84e50e26 0x171e28a89c700d6) (w 0x171c49a85511175 0x151437e85af0c5a 0x268c42f806d0d36 0x2384471806b11ca)) (q (w 0xda413b8be30306 0xd1412a88bd062e 0xc3403580ff1a82 0x2a66a083170152) (w 0x1b944b386351235 0x15142d684e51342 0x3574472806d0d36 0x239417f88c28b8f))) (q (q (w 0x9762e3825c8c6b 0x17041ac8e850fb6 0x213412a86cd1c9a 0x1c4c51389a310be) (w 0xda412688d904ee 0x2a46a080ff062e 0x29922e3c30d00d6 0x332a3edc06d0a8a)) (q (w 0x24844658cfd0a8a 0x33f23edc4710fb6 0x1f6c4a7806d0a8a 0x1ac5b18a6b189e) (w 0x1f6c0d2894c8fb7 0x23642e38c23186a 0xc340548d4101fe 0x271c60a40a991c2)))) (q (q (q (w 0x145456381a58b5e 0x7142e3c1830a36 0x20bc6a083430682 0x9723edc0a901fe) (w 0x9342e086590ca2 0x9541b486cd04ee 0x1ac4d1885f109a 0x1f6c41788e3164e)) (q (w 0x1ac471863501fe 0x238407f87db105e 0x9342e382a484bb 0x16c2126c31706d2) (w 0x158c4cf82a588e6 0x20bc1268cfd0ac2 0x3fc12e80a904aa 0x6fc58d86508153))) (q (q (w 0x22cc0cd812e849b 0x399c44c887f189e 0xa8c097c0a901fe 0xc3446c88e30152) (w 0x117409788e284bb 0xda45e08253175a 0xc3446c825d1466 0x3062097c0a901fe)) (q (w 0x151412ec5ad0a2a 0x236447288e100da 0x3fc054812f061a 0x2a636188e300d6) (w 0xadc15680770391 0x2e6c4e18633079e 0x18b412689530436 0x25444188a27146e))))) (q (q (q (q (w 0x1b344d187131116 0x24540e281271846 0x9544ac895712aa 0x1de1b48277061a) (w 0x4be32a8d550541 0x228a0e4c37d128d 0x16c445488a713ce 0x199a156c4e509e6)) (q (w 0xade316870917b6 0x2522097c12f1435 0xab415d89c3183a 0x35b4130892b15de) (w 0x934097806b04aa 0x1f3c46a88df056e 0x1c4c4188a2b144e 0x95436689a310e6))) (q (q (w 0x1ec2097c06b164e 0x694150888f18b6 0x15942d785ad1656 0x93409788e0849b) (w 0x308c1a9807704ee 0x3fc1a3834f06d2 0x28bc2d7412f8152 0x60c28d85151442)) (q (w 0xd1c1a98077025e 0x31bc07f80a9069e 0x5fc65640778152 0x15cc2b28a211436) (w 0x2a43538076825f 0xd4c73381c480ef 0x3fc054834f00ee 0x10d429240778d86)))) (q (q (q (w 0x1de36480768153 0x233207fc5650b5d 0x265c4d0424d851a 0xec11d42ad946e) (w 0x23340eb8d7b04de 0xade03b824d037e 0x18bc15dcad91341 0x23dc476889b0d36)) (q (w 0x23cc47888f511de 0x18bc2db87fa861b 0x24fc49e893b1272 0x22622e3c9d91286) (w 0x28ac46b88e101ce 0x37e231ac06b10e6 0x25bc4b4862f0e7e 0x1ac62e465992ee))) (q (q (w 0xefc32c88db11ba 0x18d423c85430a8a 0x14f45f245c78b8e 0x2a7442f8df90a8a) (w 0x258c31785b70c36 0x25d44bc897112d6 0x27cc08d80dd0b8e 0xcdc19d82fd01f6)) (q (w 0xc340eb826f0422 0xadc0cf81af06b2 0x1dc17286cd049a 0xade18a81bf0382) (w 0x2342186c0770499 0x15243ee45c7824e 0x238446b88d911ca 0xbf415388428c6b)))))) (q (q (q (q (q (w 0x365431a80fb11a2 0x26462a8e050b8e 0xd6416681a70356 0x9bc6bd8211045e) (w 0x66446681d704e6 0x170418a81bf0382 0x1a9e0eb8a548c6b 0x18d40d78359119a)) (q (w 0xadc0df81c100ee 0x1ba15bc6cd061a 0x25ac44a85850882 0x25644a0897912e2) (w 0x220c4ea891480df 0xc36093891b122e 0x161648884ed1229 0x22fa186c127061a))) (q (q (w 0x255c4a289151b06 0x18d6431895b126e 0x1e244d581a71bed 0x22aa39fc199110a) (w 0x1fe23c4c93d09e6 0x229a3d8c9c5179a 0x23823edc93909e6 0x26fc3eec8e50d36)) (q (w 0x1fee09388df11b6 0x20be4568c6b1161 0x20be41784f31cd1 0x19a421285ab0a8a) (w 0x17a44d1883110be 0x1f6c3c484e5024e 0x32fa3c4c8d10ff6 0x245445b84ed0c5e)))) (q (q (q (w 0x246448889211236 0x231c4ab47fb824e 0x2552421c9bf078a 0x357470288430d56) (w 0x1aae3fd89a310be 0x254c34d862f1a45 0x218c4ad895712aa 0x268c42f86ab0362)) (q (w 0x330462781990ff6 0xc74788ae8d57 0x21a44d18a01197e 0x3954464870110be) (w 0x313c4bc89590332 0x25e44b8896b0c5e 0x1eaa001c6ab1282 0x245445b84ed0d36))) (q (q (w 0x33044888921123a 0x8bc3e046ab824e 0x17d445247ab8686 0x39ec4728b6712ae) (w 0x234446f89a3109a 0x23623fdc1991c0a 0x6c431a8c550e7e 0x17040cc86ab0ff6)) (q (w 0x31544984635989e 0x25d472a894d0b0e 0x268c3f989711282 0x313c355c91f024e) (w 0xc3d5863512b2 0x233436681990b82 0xaea001c2b700ee 0x245c3178df10d36))))) (q (q (q (q (w 0x2444490891d1236 0x36844df42bb9232 0x17d44534635824e 0x39ec31a896512c2) (w 0x17d609389a3109a 0xc2c27c850117bd 0x228437e86e7050a 0x36ec4ec8943110e)) (q (w 0x217c2fa87db0bd2 0x234409389a3109a 0x3304471878911be 0x6d40db86cd0617) (w 0xe15b8003035e 0xade093835d1229 0x245445b87771139 0x255a1aec1271242))) (q (q (w 0x22e442f895b1cfe 0x395465e44f99346 0x1bf2280c95912f2 0x268c5b3885f1a02) (w 0x664316835d11b2 0x2a44316850111ca 0x2bb470283650332 0x2dc21aec0030076)) (q (w 0x188c20d866b0892 0x26411d89cf0bc2 0x2a4c1378d7b059a 0xd341a881c503ae) (w 0x17041b2835d0356 0x1dc01d88cd0d9a 0x30f21aec00306c6 0x9cc6bd82fd059a)))) (q (q (q (w 0x9c431187228893 0x183c1b7848a8beb 0x10540be867901ca 0x1704086862b07b2) (w 0x17d413680930016 0x140422481e109f2 0xd641708ab90c5a 0x13e63668a9104a6)) (q (w 0x54a280c9f90089 0x11240f0850105f6 0xb6417084f909ca 0x2bb4548825306b2) (w 0xd740d881a7011a 0xd9401d88cd0d9a 0xc0cc807706c6 0x1e4407787e685f7))) (q (q (w 0xbf44f989cf0132 0x9bc6bd8607066e 0x1a9c0eb8a931566 0xd8c1a18cc10d9a) (w 0xa540db81b5035e 0x11266ad867886bb 0x268c42f804b0df9 0x2a44316808d11ca)) (q (w 0xa541ae86cd15da 0xc17d81af119a 0x10bc1d3400380ee 0x23603b8003119a) (w 0xbee186886311b1 0x1ba1d3cd0711b1 0xe9c17d89591caa 0xbee1d382fa80df))))))) (q (q (q (q (q (q (w 0x1bc17d86ab12b1 0xa4c36685c1074e 0x395452d406f84ee 0x1ec44ac897912d6) (w 0x189c4d18e6110be 0xadc12482530b82 0x78c13742b79c0a 0xbfc18b8249056e)) (q (w 0x1bc519836906b2 0xa1c1468bdd00df 0x28cc743836883c7 0x2334046806f03c6) (w 0x2332037c00300ee 0xa4c18541e380ee 0x1dc46686cd051a 0x23341468c4f00de))) (q (q (w 0x157c3d742b780ee 0x11ac23a838306f6 0x290426684cf18d6 0x2684426884f0fb2) (w 0x22dc005869b0092 0x2444490891d1236 0x316428d8c788093 0x109447585af0b62)) (q (w 0x20c44268be11ade 0x17a44df89a31126 0x126024812711be 0xbee2d88e0f02ad) (w 0xbec272804911b5 0x7c07d810d0222 0xa3413b835905c2 0x313c18b82870526)))) (q (q (q (w 0x2334366828d00de 0xc15b8077011a 0x189c15d401f91c6 0x3982024c5c1024e) (w 0x21c441741118f62 0x44427285ad0a8a 0xd6412982490092 0x1bc5e0835111c6)) (q (w 0xc5c17f8a33011a 0x1b34001801f06d2 0xa5451981c4803f 0x2332024ce67119a) (w 0x7c02482991c1a 0x2332001c0770006 0x2bc331401f9492 0x2454597888280df))) (q (q (w 0xe364800280ef 0xda4146828717b9 0x2bb46fa8ab8811b 0x28446d40af852a) (w 0x1b3c00140a191be 0x1a942ae86fa8007 0x18a4134841e8223 0x78e36781e2856f)) (q (w 0x21fa15dc3470005 0xbee44c88b30336 0xc2e093830d123d 0x9ba186c2110659) (w 0xdee0eb83179b72 0x13e6636846b851a 0xaec0f1800306a6 0x238c66c88da8a03))))) (q (q (q (q (w 0x2d5c292455d91be 0x3a0449b45f591a6 0x33dc03a88db0bea 0x21dc0eb8a93140e) (w 0xa4c7028199038a 0x171c1a788df0372 0xc15d81e306a6 0x1baa0dcc00306aa)) (q (w 0x2e5c4ca869f061e 0x1dc2f484410fee 0x220c2c281ef0506 0x247448d8917122a) (w 0x49c636830b123e 0x339c491407785ca 0x22142a283d91cee 0x17044d589a910fa))) (q (q (w 0x48c03b81a711b2 0x6c4001850106a6 0xc2e15d81990372 0x221c2208b9505a9) (w 0x13d427d84ed1272 0x2364389883711c6 0x13b44aa430f8332 0xc2c1878971127a)) (q (w 0x6e409181b100ee 0x184c0cc82bb0dee 0x1de280800306a6 0xbf407d810311c1) (w 0x844468832d054e 0xd9463781d704de 0x1cf42ae88db05fe 0x235443b876d0fc2)))) (q (q (q (w 0x14040f182bb00d6 0x238a081c0770006 0x6d408181239bb2 0x161448f407780ee) (w 0x6e66dd88e28207 0x71203bc6c900ed 0xa341b4430b88d6 0xd4c6fe81c4861f)) (q (w 0xc03b834f03c6 0x140610781c480ef 0x235a03bc6cf00ed 0x17840ef455d8666) (w 0x35ec166864517a2 0xc540eb8a9308d6 0x1b240e280490b82 0x95414a8d8d069e))) (q (q (w 0xc15d807703c6 0x10c429240038d9a 0x1de1ec8ce68093 0x107a0efc17118c1) (w 0x1caa0f1c08b07ba 0xf6439142318462 0x11ae1e38a348577 0x23722c2c4711859)) (q (w 0xdca2e3c8d30faa 0x191443045f590ea 0x39c41248b028c6b 0xdb41fe8adc8d4b) (w 0x17d2353ca2d0836 0x1eca355c371088a 0x201c0e246eb80d6 0x64638481908e57)))))) (q (q (q (q (q (w 0x11262c984490835 0x1cfe5888dc70d6d 0x19e23bbc5930835 0x7ac17e820316c2) (w 0x1c8a0f5c0d901be 0xf823c4c06700be 0x162c46947af882a 0xbfc5ba47b191ba)) (q (w 0x11d623a8de48f67 0x1c8a3b4c44f0ed1 0x1f661ed8093150a 0x2aba3edc48102fd) (w 0x13a638684e90c5e 0x23921bcc37911ad 0x28da3fbc08709d2 0x21c1a786b70f76))) (q (q (w 0x293c41888490a7a 0x2a7c30f88e5153a 0x28a40188d2f077e 0x16dc46686c311c6) (w 0x1b2447086cd11b6 0x21243fb47bb91be 0x1eec715856706aa 0x234410d88df0bd2)) (q (w 0x1b3446d85b7119a 0x2c6c73688dd11c2 0x261c44c84f3000a 0x28a401886c91326) (w 0x33aa3ddc6c311c6 0x293c0d789cb1c56 0x21043f385f50e96 0x28a40188b810896)))) (q (q (q (w 0x1fdc3dd88d48fef 0x39b436686c3130e 0xc436489931636 0x38aa3ddc0051452) (w 0xefc527853f13fe 0x17a4274881d11ca 0x234410d88df010e 0x286417f82cc89d3)) (q (w 0x9dc4ca86790bce 0xefc30f881d103e 0x16dc2748b810896 0x238446d88990436) (w 0x1b3436188e311a2 0x1eec0478075119a 0xc43648993130e 0x6bc2d7408f9452))) (q (q (w 0x23c46a42cd8ace 0x28a40028e6d11ba 0x6344cc408f9636 0x38d40bf8e2b18b6) (w 0x78404a8ac11bce 0x28a40028031011e 0x12e425f8752811f 0x346442a86e50973)) (q (w 0xd1c47283c50c5e 0x237438688e11512 0x1b3446d85e9119a 0xab225fc8df11c6) (w 0x1b0c25f42ad8972 0x12fe46a86c9011e 0x1fc463f86071981 0x12fc5c0844b068e))))) (q (q (q (q (w 0x1b3447e808f0d86 0x342225fc0311452 0xcec1a486b706de 0x13a6527870b03d2) (w 0x18bc2f48a890559 0x237c46d88e10096 0x2ac2156c6cd0d92 0x24e449e85b70bd2)) (q (w 0x13a447282ad0f7e 0x238c172870d1b46 0x23f436488dd0d86 0x34fc10880310d9a) (w 0x23c0f0827304ee 0xab651484bf012a 0xa443f883490389 0x894156844b1082))) (q (q (w 0x78404a8d3f04e6 0xc436688fd097e 0x7860478a290d86 0xa461ec833b0c55) (w 0x2df42238c511636 0x28a404781e107b2 0x634715408f8062 0xab6580803083c3)) (q (w 0x12fe018817f16f9 0x1b3c53d86cf011d 0x13a63c487d8811f 0x1eee5248a390389) (w 0x236c4708a9f11bd 0x1f6654f893e8f7f 0x235447184f30f7d 0x159444c88e50d86)))) (q (q (q (w 0x4342a1853d077e 0x1b2401880d901ba 0x2374047800b14f6 0x131443781d2821b) (w 0x12e44d089af109a 0x238454483c5098b 0x1b923fbc8e30bd2 0xd4c4ca8655160e)) (q (w 0x86c279861f103e 0x1c3454488d11132 0xd1c4c388d50bd2 0x29ec0188a291326) (w 0x1b0c47188dd11be 0x339c1df8a4f119a 0x23c0058a7b149e 0x12e442a89a08ff7))) (q (q (w 0x2384544804b1a32 0x239431788d50bd2 0x237436488cd0ff6 0x236c46f86c311c6) (w 0x28643d980a08973 0x14f4427880901c6 0x28636488e10efa 0xc2a3bec3530ca9)) (q (w 0x1c2c0f486b506a6 0x2840ba86c30efa 0x28a44c989871132 0x17a446e8a7b0062) (w 0x293c46f86c311c6 0x12e436488db1512 0x2354047800b021a 0x2a2402584c48143)))))))) (q (q (q (q (q (q (w 0x2d42025c5e911c2 0x27e2db862f013e 0x217c1ba89851715 0x15144bd8b3d0836) (w 0x4362db803119ce 0x276408683bf013d 0x284472804b127e 0x28a446e86c311c6)) (q (w 0x237c46d8a7b0d92 0x339a025c08f0016 0x12c1ec8c55149e 0x1b242e0808f0016) (w 0x2fa2025ca2914f6 0x264c5278a7d107e 0x2453d80311452 0x240bb8d488143))) (q (q (w 0xc2e3fb88dc821b 0x150c29f8561091d 0xf6c3c484b98062 0x12c3648a7b0012) (w 0x7a2025ca29011e 0x15945a3847f16d2 0x1041de44c58062 0x2a245a840418c16)) (q (w 0x18bc3318831153a 0x119c0e946b58e1a 0xefc418853910de 0x17a434d86b50cc6) (w 0x238446e862f0e1a 0x1bec4fe81d28d6b 0x1b3c025477d8e1a 0x316441b8b7a8097)))) (q (q (q (w 0x2a7c4d083bf10aa 0x17a4317870d09ca 0x1fde10d88d08f67 0x1c3430c8aad0cc5) (w 0x18bc56781d28ff7 0x94c15048098e1a 0x339432a481d8aca 0x264c2b282a1103a)) (q (w 0xff460a46558062 0x1b2425c481f86e2 0x23c00583db1042 0x29ec02580310896) (w 0x33ac10581ea8973 0xfbc54a85f50c1e 0x7ae21087d10176 0x357c0f5834709f1))) (q (q (w 0x2c7464286c9103a 0x23c2b289cb0b5e 0x12c018844b10ba 0x342a0f5c4b914f6) (w 0x217458e8e071046 0xfbe53d80310896 0x316456388231835 0x112c42e89fb0b5e)) (q (w 0x25a27cca7b0062 0x15841b98d4f036e 0x217427c83ef1396 0x20be53d80310896) (w 0x25c6ad80bb1b2d 0x23c41782bb1666 0x158425c80090896 0x7ac27c83ef1396))))) (q (q (q (q (w 0x12e60188a7b0096 0x272c2b3835d015d 0x29ec0f584f907de 0x12e4018804b0d86) (w 0x356c1348d9686bb 0x208c15d8b330c56 0x158425c8b1b06ba 0x7ac27c83ef1396)) (q (w 0x12c018844b011e 0x14242fa404b94f6 0x23e225850b0a06 0xe2456e84030fe1) (w 0x1b3c02541eb8d4e 0x1f9c1db8c7e8097 0x28a215dcc5907b2 0x12e36686cf0096))) (q (q (w 0xd761ed88210a7d 0x14e21f7c48708f1 0xa8225ccb4707be 0x13e62858b010802) (w 0x2262417c47f02fd 0x12c467484188e6 0x22641848aa09087 0x119c3f3853890c3)) (q (w 0x1ba4426886f03a6 0x1c3464888e50d36 0xc24580850909ca 0x238c2d5850d1132) (w 0x210c5148031170a 0x74e46d88e111ba 0x2d1a431c22f1199 0x2e1c2624869976e)))) (q (q (q (w 0x1c9a262c03103d2 0xc2469348719556 0x21f6421803110eb 0x135446f8bef153d) (w 0xc42d581d309ca 0x236c36088e311c2 0x74e46e8a290d96 0x1ad423f8b2311bd)) (q (w 0xc40e9842510d2 0x1b2c46d86c111c6 0x135462641d39452 0x1b040188b010542) (w 0x11fc59184c48543 0x239415085ab10d2 0x28a4360803103a6 0x2c0426a8b9283a7))) (q (q (w 0x2c06c84e28543 0x38aa262ca29072a 0x1ad60188329035e 0x841a083630a01) (w 0x290437e402d805a 0x3ec17a878f10d3 0x23340e8802d09c6 0x19bc3248623027a)) (q (w 0x1c44386862d0cd6 0xb643e88431452 0xaac0598d611165 0x4c42f385f101fa) (w 0x1b9c17a82f11132 0x282c3a781b50dd2 0x26343c08785132a 0x8bc4668e1103a2)))))) (q (q (q (w 0x378401686270422 0x131400686b511a2 0x1c3422b845d10fe 0x16ac46d88430e22) (w 0x1a6c2d6887d0332 0x2e4c25c85390a7a 0xa043f4402d8062 0x2734468822f119a)) (q (w 0x19a431686270422 0x215439e88370cc6 0x237c2f486e710b2 0x1c3429e8159005a) (w 0x16ac21288db1086 0x1a6c01885ad10fa 0x2ce4318626805b 0xacc316828111a2))) (q (w 0x20dc54686630cd2 0x1b9c426885510de 0x267c46f887f0bd2 0xb4233847f1646) (w 0x210c514870d0d36 0x21f42d5842511b6 0x16c0310b5a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491007),(1,136351723815006),(11,59485062437019035034756677438475403335),(12,130868802688602808906743815),(13,70427603630808318149271692),(15,12081045550),(19,102816686538897),(22,319903644794930302226139743722920261607519),(24,1835103),(26,25390246351217788077613065),(27,810742501195522185),(29,1835195),(32,337599989490933565040269309454190415839366),(35,12765709902292852490266),(36,100949475365906288218857486),(37,1499231),(38,1058466323049701515),(43,4612194984015327526960),(53,63),(54,4612231017210527318078),(55,911162558709718157055353823241),(56,544755278406032920444406988938),(59,1058466873409659027),(60,9298240006267967250602),(62,673463562802440916150167601159),(67,131951059410991),(68,96217066512527),(70,101166815117469),(71,76473450457220447221768399),(78,139103053766752),(79,37783212025558349061611594),(80,76473487395749538514952287),(84,100949475365900790123339790),(85,2596457950851484390714305753579552),(86,1085495068646301872),(87,623996742093032377855119843484),(89,1062978719843835950),(91,85770296336475),(92,788221204657979531),(97,96218677321870),(103,34456525915544701768908806),(104,534854176828936409132123234440),(115,103367622207080622914215958),(119,8892272009660383592600),(127,1139534415481405600),(128,1085497267669557417),(129,9150593984536695742522),(133,65977879126102),(134,8929210537655118815371),(136,114852675792889122365546525),(137,118207768879242),(138,10805714972),(139,2535585960821670626636778223075368),(142,117659959230615),(143,12987070831177098764368),(145,136353804386393),(146,120406858768467),(147,516155),(151,76473192180283217456758944),(155,127005338452137),(156,127005002899502),(158,8080516174183870578843),(159,126457662332999),(162,7707632599821088302440016536731688),(180,71032878391039350506381512),(181,1892472),(182,1990776),(183,31435871654542306642878486),(189,119857237680263),(190,119859250954395),(191,123709286916303),(193,123709555024025),(196,2039922),(197,123707407597721),(200,1139543211708735664),(202,14832279698),(206,85772108308513),(207,123706870669465),(210,599230989209031176004224843936),(220,136349643120727),(221,13872496542762679066649),(222,222104838832168),(228,8486484108109022879815),(229,75264561540101164989087905),(233,8929278094949205262431),(238,11437499272096421175318),(239,986399382491603083),(240,102265387180167),(241,1058460275534078091),(242,8560329705973257461895),(243,100067437764751),(244,9335169527061367455956),(245,41875712501564385193233498910488133839),(250,891425031574052344718489616454),(258,1053944579802652841),(260,128105185681579),(270,299616552599009877521965965362),(271,13355924648406880313355),(273,32038452888361113923944458),(280,1058470171944280203),(287,936862533154881671),(290,101716571029674),(291,129206173704365),(294,11879653422),(295,9187564032779745624237),(302,1085491220019675289),(309,8486430115490425069607),(324,788225053955334286),(327,16980582641),(328,8670987648569691299995),(333,132503232192657),(336,1058469622188810455),(338,1013424279059169433),(342,119311441690719),(344,93694038682141518159069203),(347,71335294263840300300902575),(348,792727003308638254),(349,5111781311225973615914001228234959),(350,15680196381248863199246),(352,96768767647783),(353,8633913996085943459883),(354,1094477525197996179),(355,102266796662930),(358,123709756670109),(362,36573585135081780064796704),(363,36573585135079581041541152),(372,11437499272096421175334),(373,70729023428980979902038154),(374,70729023428980979902242951),(381,85772108693537),(389,623996742129925801675538030679),(390,172634801659954),(391,101166815191200),(395,8633913992795529773222),(406,172627285393450),(407,172627285393434),(408,172627285327898),(409,85768014356507),(410,1414162721943142426),(412,98416760938634),(429,1414162722278776874),(430,990912328505090187),(432,1761400),(437,220457719136328),(443,990912328102273181),(444,14631419999),(445,70729023460506727251017897),(447,103375480398456633684475911),(455,70730683825120790760251596),(465,13208332681419164295238),(467,123155772473377),(481,16980517041),(482,138555109056627),(487,38689094494803559316799526),(488,6775141880085588885621298107613254),(491,1139539913509396685),(497,9150620988537844391975),(503,990912328974688403),(504,16980017320),(506,1909594969065898043),(535,12550807727),(539,174245177351909006016041866308099236151328),(543,576512433309761562),(548,596756620066342474160625025158),(554,132505379938449),(560,8265082710607321956496),(564,27506272503542194532073478),(565,264946674716486426867945562182),(569,123709622419609),(570,34759827421229969580310534),(572,990912328639144083),(573,34457559077345613054541842),(574,111829918476942290041921591),(588,827014676888993628745944915982),(592,747786514375139103323181146126),(599,35063092006408789468790858),(604,8117553796213143863435),(607,954876934013116511),(610,4665489062413061970918171112161375),(611,1761382),(624,3416435),(628,601708380407960443194759536774),(635,9150688561780017922200),(636,76473487328187847724949713),(640,70124486750212318741971080),(642,139104932995244),(647,12618009843415447429145),(648,139104060407989),(651,75263491412736369298186390),(655,136903761952921),(658,12322888959833724805134),(659,309519165923775795572653817873),(665,9003105606939358675099),(672,990912328102002771),(682,1837521980522823709),(686,119857236893723),(692,1139544312226996437),(695,121510733349021),(696,7933045819780329840787),(704,1135009373095297180),(705,563013731606028350),(706,111829881547431942942285874),(707,12987016787981905813536),(708,2089320948200596116642836349575182),(709,12765628834750780792858),(710,12322906976431257542726),(712,13208332681418425950255),(713,132505379938511),(714,9298217479472999424154),(720,16979992751),(734,1010267275124060900622499700743),(739,70729761082525511001456702),(749,8892380109248801398926),(750,128106460790951),(752,72846488553454369823391887),(762,76473708761179823500034248),(763,1139543212648169617),(764,28413151371721600143802394),(766,136905372786861),(769,1121528813467541680),(772,792729753027199111),(778,20106865613482366968483541180318138385),(779,63145347830456800377844449370605707290),(794,76473708761182573487063239),(797,594281947880267333963476230187),(799,33853944816845430664527916),(800,37480722275694266527842348),(808,8707921672960638042284),(810,5132063721132225676123079964221535),(812,623994928667409403985955209258),(848,1761394),(850,9335137998015013798062),(851,614091105900292572028834799814),(852,36272091640008665385730100),(853,76473708761179823164465352),(859,136355885244596),(860,16443654365),(861,1824026575072108616),(885,563003285842886688),(899,1135039063265132714),(905,233105055793214),(912,213856219643910),(913,8486466158039661658246),(914,1837537373954220104),(915,1414193508872806426),(916,218254266155014),(917,98967791927438),(918,91277847263391892178780174),(919,222652312666118),(920,224851335921670),(921,224853617901608),(922,8929066404872709161106),(923,37782916841616125547216970),(924,1914089222441615402),(925,11179654701873642389518),(926,3547451),(927,9335169526511544533203),(928,7708226811946787259666526789640240),(929,8670960626971927077021),(930,216057524879400),(931,1094495670428459155),(933,74961702814824861019668632),(934,3481873),(935,3514641),(936,1040445877024596103),(937,35063091988392191936053318),(938,977399330599723210),(939,3514649),(940,3547417),(941,1914089222441812010),(942,106390084321065885076029457),(943,3514653),(944,122115527869590047027462184),(947,1058466322915647623),(948,1085487920612253835),(949,216059672625224),(950,237503102304318),(951,3481963),(952,17531343052985563827470346),(954,17531121683048928624328710),(955,1085484072322023622),(956,3187043),(957,3219787),(958,2535588437306175303799484397092946),(961,166584602312766),(963,3547439),(964,8486466158036507517062),(965,218258695880776),(966,138554573168849),(968,1085491219147604166),(971,3547447),(972,8892389113150192607367),(975,109411771653779054783848495),(976,2744635),(980,3121467),(981,9298240006267967332527),(982,222656742391880),(983,8043721780623295242378),(984,12766200854575686836250),(985,2564881098486556691418933414019420736178675807),(986,2332704912893443004169322554933273),(987,114363101438023),(988,224306009833544),(989,810744151469572235),(991,599235523049366221189108400202),(992,9298240006267967209642),(993,32039633624114613744893962),(994,100949254004974105169363023),(996,3023183),(997,981870491076845706),(999,3481935),(1000,7674777888649368436870),(1002,38689574245281106435366974),(1003,130305953980587),(1004,40213487617670470609645401991813972042),(1005,8966131050149685371087),(1006,138554706436213),(1008,3514711),(1010,1085497267669303441),(1011,623996742093032377856596467912),(1013,576512433309696026),(1014,3514715),(1016,623996742093032377856596476104),(1018,1634877041869226092),(1019,102261762416683),(1020,9150675058121249792105),(1021,279807093823697197132455477322),(1022,1414180314733232157),(1023,1085496716705767594),(1024,1085489020191482032),(1027,11745468558),(1028,20771540478413699246004402465329004624),(1029,3449191),(1030,20106865603576428544311360690059599886),(1031,932341339932188806),(1033,1860046026913169450),(1035,8302025744398761451680),(1036,198465338834984),(1037,3416427),(1038,76473708765680674818171053),(1039,8929291605748087439565),(1040,114363102093451),(1041,129206979223647),(1045,3911169165215450349574),(1046,37480832969660159670714408),(1047,8302021239699354034383),(1051,3481969),(1052,1053958323832209555),(1053,1085497818096238760),(1055,1103514963975757970),(1056,123709622419480),(1057,778294),(1060,123709823770769),(1061,37783101309054662612598832),(1064,16174710961),(1065,1013428677307007121),(1067,38689426680315922522431502),(1069,316949224343168704206558650393),(1070,8486488679886492393677),(1072,25257867520729503653508622119682572343),(1073,129205167022126),(1075,12416426137),(1076,1878071421747232876),(1078,316946806048807612779791245329),(1079,3383667),(1080,1670898687632924698),(1081,230906032537662),(1082,1013398434965037111),(1083,235304079048766),(1084,284757342233196325944452268058),(1085,479159448337125967234458777065634606596128),(1086,88518806986809),(1090,1080977169931051089),(1092,1135044011470176425),(1103,102814538539041),(1139,1499222),(1140,8671005660219421343883),(1150,8486515704233438339277),(1170,8117553796212875042955),(1175,1013431426757615773),(1213,1013431426891784399),(1214,100949475365906288218857546),(1215,14832836817),(1216,113813011112078),(1217,968358042658816138),(1218,3383655),(1219,1013430326574809241),(1220,255044362110371238002880069646),(1221,2941231),(1223,783720353071489158),(1224,136349643186265),(1225,8929237562002467578061),(1226,3449209),(1228,1013430327178813600),(1229,13577312604388730871887),(1230,73146911988722732079726738),(1231,123709286916241),(1232,13872496542763753201752),(1233,227057741840446),(1234,132506722107567),(1235,38690090862203211029659704),(1236,38689205319407381657403424),(1237,38689205319405182097276960),(1238,316949223900487379383126261798),(1239,36574286196931022469922886),(1240,14020088509751603503133),(1241,128657693171867),(1242,8265069165717538734161),(1243,131951059804241),(1244,3099395317540793450536),(1245,3481959),(1246,316947410622438425180156444710),(1248,1058466873409683663),(1250,38690090808160015501213752),(1251,119311240405195),(1252,977397681265098894),(1253,1085491220020134095),(1255,569517102945257209550647640198),(1256,1058448728514674830),(1257,91277699689437103546294314),(1259,129204092354606),(1261,13355924648408021327914),(1262,12765583798204147130397),(1263,11142671185715952746510),(1264,1094477525801844870),(1265,70730204196260227071967433),(1266,1013429227197423769),(1268,316949224232551299505336025136),(1269,309521583996834513706558095408),(1270,72846340956976084891861126),(1271,1062978716488294539),(1272,9335137998015416770772),(1274,10537107514),(1275,12416549017),(1277,1085491219751624864),(1279,1286268),(1280,3514721),(1281,132503500562592),(1282,1085491219751575712),(1283,3514703),(1284,7505115550093248009750285254524978),(1285,3449143),(1286,14630510679),(1287,1049465169229701263),(1288,76473708765680674817704089),(1289,2842939),(1290,3416379),(1291,1013430876934668495),(1292,113643491624267574021652505),(1293,1139534415280070816),(1294,1040449725382910154),(1295,139103322103961),(1296,139103322218696),(1297,1139531116141191322),(1298,1990710),(1299,3481903),(1300,14362984543),(1301,3449175),(1302,8634058125577939419334),(1303,626472622208433566263493066932),(1304,4722789853673566847002),(1305,12148146336),(1307,13577348635934797389872),(1309,139103053766856),(1310,9150593984536427307062),(1311,2892119),(1312,3416445),(1313,4427475311459307946008),(1314,38689205319407381120532512),(1315,98967926202540),(1317,213310893555784),(1318,11437733460926311882802),(1320,1121528813467697312),(1321,842269349062525062),(1323,1062978718233223343),(1324,113643491664804369251631160),(1326,2176963526167573512214),(1327,130304208887976),(1328,936862532081139847),(1329,1139534415481421978),(1331,10805313552),(1332,1139543211977187537),(1333,3416411),(1334,2842967),(1335,68009899709672679297040544),(1336,138555109933185),(1337,16644833409),(1338,136355549806721),(1339,1499250),(1340,8154433759264942268552),(1341,14631485535),(1342,990912328639307915),(1343,8892344067255361183910),(1344,13208413754460270542886),(1345,13208949687213974143014),(1346,1094495120404332698),(1347,128650578813027),(1348,133056611278947),(1349,13577366650333239574576),(1350,13651153631026661179442),(1351,9335137971074227364009),(1352,9150670557827942449320),(1353,100617059377294),(1354,132505715417264),(1355,9298172442926029996188),(1356,15772237997),(1357,316941969976580762539573641245),(1358,3383659),(1361,1040445877024571527),(1362,1116994424628682904),(1363,972895730300797011),(1364,3449203),(1365,3039547),(1369,9298244509318241452204),(1370,76171219020309195453202601),(1371,9298244509318241714380),(1372,623996742093032377854448730280),(1373,1040449725315760270),(1374,131957099831405),(1375,34758904975928346160709654),(1377,1697927436652413020),(1378,113809252556943),(1380,8892344074954157195424),(1381,17833685210871661313736710),(1382,121510599164104),(1384,79172488314896),(1385,123709890977992),(1386,968388282987135177),(1387,309520072913306434920503533623),(1389,108203104088588605979025455),(1390,9150670557827942711496),(1391,128654538793098),(1392,8633918497494601515146),(1393,3947868970543292301326),(1394,1013429227600117964),(1395,16645005533),(1396,1918659564040838266886),(1397,32340684347767820887670790),(1398,138550948733084),(1399,9150639005139001606187),(1400,129207784136843),(1401,765690008891220007),(1402,83571004350519),(1403,1711498159119638644),(1404,1058466322848465038),(1405,72846488503903778604712080),(1406,129207784038539),(1407,309521584070567438007828676663),(1408,123709622509772),(1409,1139543212648317098),(1410,1085497267669557424),(1412,932356185352691847),(1413,1058448728581857422),(1414,65288783458239154064924822),(1415,2176968032516785356826),(1416,1139544862318485724),(1417,132506722099345),(1418,139100570198161),(1419,1139531116342493384),(1420,2040035),(1421,1859767),(1422,136904298930380),(1423,995414828620832910),(1424,113643749955257344492765209),(1425,132506252378321),(1426,123709555318944),(1428,12349448352),(1429,123709823721632),(1430,139104060383445),(1431,106389641527148872540094481),(1432,101716906573991),(1433,1058466322915647686),(1434,120410617782426),(1435,123709823754385),(1436,37783396492988639521259576),(1437,38689094629935189986885658),(1438,114852565094406983399596124),(1439,4612122917624525439038),(1440,693282995252667918627511648273),(1441,1859799),(1442,139104597278893),(1443,8634067138824709456076),(1444,108202698242195238399959087),(1445,8855450584058294812829),(1446,1135037413930541228),(1447,132506990739625),(1448,13356005721448725102666),(1449,316941969755201819257287737366),(1450,9298244509318241820880),(1451,88518270001231),(1452,32947139645564275264667654),(1453,986391133134340230),(1454,16711622828),(1455,101166412464273),(1456,1035925232752582790),(1457,228707009282110),(1458,8670987639222433071242),(1459,316950432568012044583183843357),(1461,38690238436163497690366014),(1462,1855553423610380396),(1463,76171182131347190535807180),(1465,1121520017106231513),(1467,38689094494807957900247062),(1468,316949223531480426020239458329),(1470,114363102478471),(1471,11812470841),(1473,8486466158589753508040),(1474,1121520017039089872),(1475,130307229155533),(1476,117581244339748101895807014),(1477,13208413754460270772294),(1478,37783212016548400826384464),(1479,8671005660219488985293),(1480,71032878418060948539039944),(1481,1058469622188753101),(1482,61147003124512628533347499552801423432),(1484,1121528814004240556),(1485,4722848419710780194863),(1486,8707921672962785788108),(1487,76473524289237686672859340),(1488,1139544312227045589),(1489,1085497268139098280),(1490,123709354016928),(1491,8670983144970466771151),(1492,9187564039926302974112),(1493,1121528814205984976),(1495,1121520016233693344),(1496,2810159),(1497,123708816728209),(1498,76171514199766513923891408),(1500,9187491980133442781341),(1501,1121520016233332893),(1502,599233709255209296722970951818),(1503,10737885233),(1505,63145348290971402350547985950191345693),(1506,69521130771167260804972683),(1507,4746653365566915466453483746058440),(1508,37782510954696409776373792),(1509,9298240006267967611082),(1511,932341341543014539),(1512,1139543212648169648),(1513,1544798451580813394),(1514,76473450479738995181469900),(1515,1085489020795486384),(1516,936862535503724682),(1519,37783101318056363772248104),(1520,124525262923408076350095440),(1521,8855265913380808163472),(1523,37783101309060161110409278),(1524,9335151511563212128460),(1525,76473745650166570851860680),(1526,120960977616923),(1528,120960976576587),(1529,123709823778905),(1530,1139534415280013472),(1531,1062978719844114637),(1532,1085497266998477000),(1533,1711506404987002972),(1534,132506990485703),(1535,132506990485680),(1536,132506722107537),(1537,12322848430735546228806),(1538,1012735900909727103666564030482),(1539,1085496717980950733),(1540,16174686365),(1541,132503500464281),(1542,1630361895557636173),(1543,8670987648569691422859),(1544,1058466873409495179),(1545,9335137988668561154249),(1546,8929215044004330766538),(1547,8929282601297611768013),(1548,1085491220020101280),(1551,1085491220020125856),(1552,9298244509318174744777),(1553,100616656650385),(1554,599233709292125307270466224332),(1555,1414189110826254383),(1556,106391412666798571898282078),(1557,132503500488849),(1559,55497418992198156086805039802011418694),(1560,2039894),(1561,136895707947033),(1563,1139544862318362829),(1564,120960977551443),(1565,1085496717980852429),(1567,136901010129049),(1568,8892389116998885998797),(1569,38689906390261073732845630),(1570,1612416766616059942),(1571,2877773149089082458118),(1572,132502963167313),(1573,132502963200081),(1574,130306826453197),(1575,1376413),(1577,12416548984),(1578,623994928667413969166757707983),(1579,599234011523580212577161568458),(1580,8486479672687237652682),(1581,1058466323519676623),(1583,1085491219214500000),(1584,986399382491603098),(1585,13651153627726985224245),(1586,76473708765686172778922184),(1587,1058470171206344843),(1588,1040445877025063113),(1589,1711436585998639196),(1590,16979951784),(1591,2072744),(1592,13208413748962376736809),(1593,930969599633468175430514532391),(1594,1121530462130864233),(1595,1612398074985767010),(1596,121510599155912),(1597,1094495119531794579),(1598,132503232192687),(1599,9298244509318241714379),(1600,76171514199766512648708300),(1601,1085485721589465289),(1602,1139543212648243404),(1603,5111781311226121239401238533570702),(1604,132506990731433),(1605,5111781311226121239404537135620296),(1606,936862535235526801),(1607,1049431081818857606),(1608,9335169527061703000269),(1609,1139543212782157992),(1610,130306356682952),(1611,9335151511563212128465),(1612,1067467474789310662),(1613,15975961310911032246286),(1614,936862535436583047),(1615,12080971933),(1616,12618090910408166268950),(1617,12322934001327489499150),(1618,329429557023886424276479991291152797139087),(1619,1085491219146563655),(1620,227057741840443),(1621,9187568543526937108682),(1623,1139547610023592096),(1624,2974031),(1625,1085495617529675945),(1626,15975159621799385546774),(1627,8892375600151817486536),(1628,1121520016837714127),(1629,9335137992516986142927),(1632,1532072),(1634,1121520017038999712),(1635,37783396502006285545832488),(1636,1139534415615631505),(1637,104575551798932480008347677),(1638,16711639225),(1639,1058448728716075162),(1640,37783396411922195216072729),(1641,123709890822301),(1642,102816485294234),(1643,132502896591014),(1644,316949224232528776009641082936),(1645,72846451542859436610936974),(1646,932356186829086859),(1647,981904030141407378),(1648,8486322025257252274310),(1649,896312544523829383),(1651,120960977551507),(1652,9187564045425740357849),(1653,120411087610010),(1654,614092012594657280801826586802),(1656,614086269680446730454357508248),(1657,8670987648019868237962),(1658,11342651537),(1659,932341891634348177),(1660,109413622153383),(1661,1049465169229701254),(1662,123709823328401),(1663,132506990543021),(1665,932341891634348167),(1666,132506990543023),(1667,85771571437601),(1670,96768164479022),(1671,113811198722191),(1672,1085481323207401670),(1673,100062470725671),(1674,2596428236058895349062786290679850),(1675,9150670557827942441133),(1677,15975159617400802197518),(1678,3288653839),(1679,579425458483194356600140841094),(1680,115154907229775632706363448),(1681,1711436585663078508),(1682,8929066404873044705419),(1684,8634085135073625366571),(1685,32341053336696339367772174),(1686,1612398074918617126),(1687,986402131404865678),(1688,1058470171944542378),(1689,1666447868322136114),(1690,8855274904080005603375),(1691,108202661326189092844003375),(1692,129206173147179),(1693,129204025663563),(1694,1878064824006098994),(1695,932341341542989959),(1697,14056995511447220715576),(1698,316950433453554854159270510648),(1699,38690238458685344789004344),(1701,1089992620221554834),(1702,9335146996416699236506),(1703,9298244509316563935374),(1704,8302030247448095752349),(1705,9335092956520846581959),(1707,9187491979584358441120),(1708,1121517267387154527),(1709,1049465171377447046),(1711,1035947225669755014),(1712,15717511525130361974661126),(1713,1080987064529297504),(1714,13651113095330943262770),(1715,1121528814205788361),(1716,129207784546474),(1717,79170139185167),(1718,113259361722383),(1719,111225898279992691517685777),(1720,138553095626845),(1721,871548477895258300936769241117),(1722,1085496717980573866),(1723,13577366650333306880080),(1724,37782916796577929243131933),(1725,96768768655499),(1726,133055739748507),(1727,83568722632727),(1728,9150675031733708955702),(1730,933990),(1731,101716571013289),(1732,130870499870139428324483097),(1733,995415378779332754),(1735,316941969976580760890507526170),(1736,8486321992267675230262),(1737,111225640025575111036100625),(1739,1085495068646342832),(1740,299615645461932319828600889361),(1741,1139543212648366256),(1742,8855450582408893153424),(1743,8634062630277010899082),(1746,71032730812578761746538634),(1747,1058470170803527855),(1748,614092012926716688527107997874),(1749,614091408057942482793086238886),(1750,4722884448507799199770),(1751,126447528566823),(1752,102816753770666),(1753,1135028616763613340),(1754,111829881506892948957519927),(1755,136901010202784),(1758,835670),(1760,623994626140594960057253593254),(1761,123152886276113),(1762,1135039612953886896),(1763,1139543212648267957),(1764,38689574240771459292577806),(1765,914332989407846546),(1766,1892438),(1767,127001713975385),(1768,119853948723275),(1769,1099002567986659442),(1770,1085491220020134100),(1771,1824007880823758854),(1773,2039862),(1774,1121528813870252141),(1775,75263897389748968135819408),(1776,990912328639144093),(1777,13355929156955920621615),(1779,1058466322915647630),(1780,2039910),(1781,8670983144970064019631),(1782,936862535503962257),(1783,316950433269073898224575283262),(1785,37783212016547851070570576),(1786,9150670554525783662760),(1788,1711436585461702748),(1791,1080981022584717456),(1792,4908922546521090517159659511070923),(1793,111834936590322284357967927),(1794,1117015867252736089),(1796,1085491218744606873),(1797,16912490593),(1800,1085491219280551951),(1801,1892466),(1802,128104850071694),(1803,8634058125027780444298),(1804,9298280541963685331113),(1805,6899884020519520125071),(1806,16913268865),(1807,1013428127618662560),(1808,65288783476248604570755208),(1809,1013431426891849943),(1810,100949106403997718168330257),(1811,113643749955257346237980728),(1813,102265051635847),(1814,102816485367922),(1815,14020088512500852285469),(1816,7626800101776696917023053826572344),(1817,13208386729564038815782),(1818,1058466322848104590),(1819,34156176276252687316975656),(1821,8744810635517526139046),(1823,69521130766643865874161798),(1824,15975934312411535114254),(1825,138554572284001),(1826,8855491099955487432747),(1827,343044673616602386927390417769985681703068),(1828,792729752087707787),(1831,132503500431505),(1832,131947905556559),(1833,1139543212648358057),(1835,117654254460953),(1837,117657945514073),(1838,72846488427326089379152024),(1839,136900540342417),(1841,132506990543017),(1842,83572548182049),(1843,132503433453728),(1845,132503500464273),(1846,71032730817082911062605962),(1848,76473450479738993033724076),(1849,76473487400253688972263598),(1850,76473487400253686019449006),(1851,8671005666816961405067),(1852,316946805790553200696800821280),(1854,9298212957725321977899),(1860,1135039612953878697),(1861,101166412406929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0c262833b03c1 0x1c9a07ec03108ae 0x78641e81318e7a 0x18b40f481b71bfd) (w 0x16b438681e10cc6 0x78601885ab084a 0x784262c34711a1 0x56407e88df0bd2)) (q (w 0x236c421853d0972 0x23941eb85ad0b56 0x238c01882a1005a 0x2d0c47086cb0d82) (w 0x140207ec1d31452 0x71c1a7836306ca 0xd1c3cb88d105d2 0x19342f48663107a))) (q (q (w 0x237c1d983b50c5a 0x11fc5918c6503d2 0x21f401688e501fa 0xa842d585ad084a) (w 0x1b2c47188db03a6 0x23844218b430d82 0xb6018870d1452 0x2bfa07ec3d31601)) (q (w 0x12c467803110ea 0x78607e803083a7 0x78429c84d30835 0x78601885ab005a) (w 0xa8634d870d0df9 0xa8431683650ced 0x1a6c372884f1482 0x2adc2f388e10e1a)))) (q (q (q (w 0x22b21ebc8e509ca 0x20cc1848a410542 0x21c2f3866513d2 0x25401288cd0bca) (w 0x1c3455187510726 0x237c31785c31086 0xc2c3ec42a191ba 0xf5c46f82a111b6)) (q (w 0x238c23984e50016 0x23744728993163a 0x29f401885af03c2 0xa8629c83bf005a) (w 0x235446881d311c1 0x74c23c82a083a7 0x2c7447188e50b5e 0x784018802d1326))) (q (q (w 0x108470d88388543 0xedc07080e30bca 0xaec3df43d78756 0x305429083bf07ae) (w 0x74c15084a3091e 0x238c23984e50b5e 0xc40168993163a 0x78446e85c311ca)) (q (w 0xb44118c568543 0xd5c1a48e2a87af 0x942f28601038a 0x12c3688aa30726) (w 0xa8432a881d0b86 0xc44c98b1d07ae 0xd2629e802d03c2 0x1e3c25cca150e4d))))) (q (q (q (q (w 0x2264159830905e6 0x23544688d7f11c2 0x5641a4800b08f2 0x11cc42187110a7a) (w 0x264c58e835d11c6 0xd2601681e10062 0x2a5421081e71b55 0x128c29083b70756)) (q (w 0x170c15086550692 0x12c2398b1d07ae 0xc401681e11326 0x5e20f0c0310b56) (w 0x79e06c8031035e 0x24246c0809f1205 0x12c4838905121a 0x18bc2db87fa813f))) (q (q (w 0x236c2f488dd0543 0xc4225842511be 0x84413b8d148693 0x1854466827504e6) (w 0x25cc44b85b70bd2 0xd244b689651162 0x113422584250e1a 0x84440943498062)) (q (w 0x233433182751062 0x25a44bb86150c5e 0x258456888ad0ff2 0xa404f834912de) (w 0x1094025870d0232 0x3ec018844d0896 0x138c06c898311c6 0x14e41df84150826)))) (q (q (q (w 0xab425b8a7d0a7a 0xc40f086cb0886 0xc40f0882f005a 0x20bc4e040d9805a) (w 0xd2436080d88693 0x366018802d03c2 0x29f42d6834703cd 0x13e429c841309c6)) (q (w 0x3640bf847f0a7a 0x366016803103c2 0x238444c830915fd 0x79e42188d511a2) (w 0x1c341a4c8691065 0x179c0f288cc87af 0x1c345458663010e 0xf5c0f2c8df0c5e))) (q (q (w 0x24fa1ebc8df0c5e 0xf5c46d830b0f66 0x104c0f384790016 0x11cc2518a7d0a72) (w 0x237c221844d084a 0xc40f0817f0896 0x238c3ee88e5005a 0x79e06c88dd0b86)) (q (w 0x796005834903c9 0x29f429c84790826 0x170c22684250e1a 0x112c46f88dd0c5e) (w 0xd26016803103c2 0xe4c209810d0015 0x4361ed810c8727 0xd24241839303c9)))))) (q (q (q (q (q (w 0x5fc22684250e1a 0x237c46e862f0b86 0x43401881e10896 0x20220f2c02d01b2) (w 0x17a449f82a117e2 0x112c46f84250616 0x2394016803103c2 0x36446e88e30fba)) (q (w 0x7940e985ac8617 0xc418588db03ce 0x36447187dd11ca 0x98469c866683cb) (w 0x211c4228787106e 0x23820f3c7110e1a 0x233404381e70d0a 0x2c57c8075012a))) (q (q (w 0x16b40e98c110726 0x112c46f844d084a 0xc40f0817f18b6 0x119c06c882319ce) (w 0x17042da802d1382 0x238c3ee81e518aa 0xb401881e10896 0x1afc0f2c0d911ca)) (q (w 0x2d44098882483cf 0x210c46888e11512 0x1fd45a8413191ba 0xc2e317870d0b6e) (w 0x12d416f814b01e9 0xc2c2f386990dea 0x5cc23c88e10542 0x14e40ac83bf0262)))) (q (q (q (w 0x112c46f84250a7a 0x78465c88e502fe 0xc40f2802d1ab2 0x4c60f388db11ba) (w 0xbcc33182ff18e9 0x21146bf8797106e 0xacc34581b5108e 0x1c4438688d511a2)) (q (w 0x52e31780311086 0x9dc0438b091199 0x15c60683cc8543 0x16415a87310f8e) (w 0x21bc5a8861b0d16 0x18bc5458831153a 0x2d7430686f480af 0x233420a88070c12))) (q (q (w 0x15c13b80870542 0x52c086800b001a 0x120c41f88e10b6e 0x79c46d813108ce) (w 0x1094202852311ba 0x112c46f8843088e 0x32e4472844d02fe 0x3640168d5903c2)) (q (w 0x170202bc03103ca 0x79402b8c550d7e 0xc40f080d90896 0x6bc0184057805a) (w 0xc2450f88988263 0x34c25a8699043a 0x2384159813102f2 0x5fc42188d511a2))))) (q (q (q (q (w 0x112c32a8a1b11c6 0xc406c805703c2 0x2841a3853d005a 0x784225805701b2) (w 0x2fa4253802d0062 0x784225817f0886 0x286016803100ae 0xacc3938aab0d15)) (q (w 0x5e457888e10b6a 0x4c60ac884311a2 0x14fc233818d068e 0x28441189c119ce) (w 0x36422586551436 0xc402b802d03c2 0x4c458c82908143 0x339c29f8467031a))) (q (q (w 0x35645f588231382 0x110c06c80570142 0xb40f0844b088e 0x2bdc56e402d8062) (w 0x1ba44278a410d96 0x143428488990612 0xc438689cb09ca 0x1a6c421837914f6)) (q (w 0x15e01688e111c6 0xde43df87b7135d 0x236c2db88df0d36 0xe744dc40a191c2) (w 0x1b2c5f980a081b3 0x238c53d803100ae 0x359202bc02d11ba 0x21bc4ca85d118e6)))) (q (q (q (w 0x198c4188835130a 0x18bc46d85e90b6e 0x109422588df0d96 0xc438688dd00ae) (w 0x1a6c421837914f6 0x15e01688e111c6 0x2c02050c3d51601 0x28450e8add0c8e)) (q (w 0x1d52098c9cb0a12 0xde453d80310142 0x239402b80310b56 0xab453d414b805a) (w 0xb43658a7a82f3 0x71c17488d083c3 0x1054313822f04e6 0x9dc04388cd0c4a))) (q (q (w 0x20dc33186690c5a 0x1b9c42c88550f2e 0x210c38685ad10fa 0x236c2f485c102f2) (w 0x1094226844303c2 0x2384472869b00ae 0x52c22588df11c6 0x1b0401683790062)) (q (w 0xc202bc02d14f6 0xb3c3a2414b811e 0xa1c14687bd038a 0x9dc334839b070a) (w 0x187c319821104de 0x233420d83bf0c32 0x71c0e881d506ea 0x20dc2e88b8b18e2))))))) (q (q (q (q (q (q (w 0x213442a8985153a 0x52c46f8a590bd2 0x21f436588db0b6e 0x1c342d585af09ca) (w 0x10144708a7b141a 0xc402b884306f2 0x2e1401688e311ba 0x52e0168a7b0062)) (q (w 0x21bc6b282b30989 0x2fa434c86e7109a 0x286c43e88430e1a 0x237402b84431602) (w 0x1b2c46d85e911c2 0x112c46f88e314f6 0xb41bc80310296 0x52e0168a7b0d82))) (q (q (w 0x16ac281850918c9 0xcb20bcc031170a 0x1cf446881e58566 0x844331883d068e) (w 0x1c34312862b0c5a 0x1704212884311c2 0x238c0f088db0bd2 0x52c0bc844b11be)) (q (w 0xde40188a7b00ae 0x2bcc17441e7805a 0x20f41a3879711a2 0x1c2c31686230cc6) (w 0x105442188e10e1a 0x78446d85e903ce 0x237c50d88e310fa 0x109401884f90896)))) (q (q (q (w 0xde402b814b02f2 0x233210ec02d14f6 0x23440e882771616 0x20dc0ee82f50cd2) (w 0x216442a80fb0f2e 0x1a6425386e709c6 0x79c20a8413043a 0x21f40f088db0bd2)) (q (w 0x2384388870d11c6 0x237c0bf84251086 0x5e427c8a1b0896 0xc402b8a7b0296) (w 0x29ec360802d06f2 0x15e363802d805a 0xc40a5c1b7010d 0xd746738bd882f3))) (q (q (w 0x35fc46a41e19452 0x9bc0e382f503cf 0x1e5c54e861d0422 0x5e442c884d119a) (w 0x18bc4f58a5904ee 0x21f41df88df08e6 0x78446d82bb11fa 0xc438886c50b5e)) (q (w 0x23744218a29005a 0x139402b88e511c6 0x1b1443088da82f3 0x112c22188df08e6) (w 0xc42728179084a 0x23744218a29005a 0x5e602b88e511c6 0x33b406982db01e9))))) (q (q (q (q (w 0x1a640d781b5096a 0x198c41a89950dce 0x14f436288db0bd2 0x10940bf887d0902) (w 0x12c38685ab0b5a 0x237c31788e3005a 0xc451481791396 0x34e02b88dd11ca)) (q (w 0x17d407ac3651529 0x16ac01686c50b5e 0xce20bcc03101a6 0x1ab46758ced031a) (w 0x203210ec6c50902 0xa4646f8843010e 0x38dc386806f13d1 0x50c0a082a901d6))) (q (q (w 0x22cc44c8b4105e6 0x1d1c46a88d11afe 0xa4446680950016 0xc4388887f035e) (w 0x6644218a29005a 0x21643cb875900ea 0x21f452c8855106e 0x27240db88df0bd2)) (q (w 0xdcc0bc83990756 0x236c47e8473043a 0x16bc27286c506ba 0x34c016804b0b56) (w 0x238c46e8a290062 0x2e7c0bf406f80ae 0x1bc075c44b0886 0xc406980571452)))) (q (q (q (w 0x1be01686bd005a 0x208c4e087db03c1 0xc403780571452 0x33844664057805a) (w 0x15c3638a7a80df 0x21f41b0402d805a 0x34e01880578b62 0x5e613181b71ad9)) (q (w 0x7443168d051199 0x261452085d10df6 0x179c373884d109e 0xb42a2870d16aa) (w 0x2cf20f0c8e51086 0x16dc0f088df1a42 0x1c3434d86cb11b6 0x23742b288e50a8a))) (q (q (w 0x23841b08031005a 0xc42b18b0101a6 0x2c0402b40d3805a 0x15e018802d0ac6) (w 0x1bec435878702f1 0x19e433982770c5a 0x151401887110e1a 0x3ec65a4179805a)) (q (w 0xeb437384e310b2 0x1c340e881790bce 0xc42d888430e22 0x87656186e683c3) (w 0x78446689a50bce 0x1a6c01685450e1a 0x5e44d288cc83c3 0x1a1437385c90bce)))))) (q (q (q (q (q (w 0x217c432886f132a 0x14c4312862d0df6 0x151438681e108ce 0x2c042d8856106e6) (w 0x1594472869b0ac6 0x8720bcc02d0062 0x236c0bc88df0bd2 0x1c3434d8b430d96)) (q (w 0x159447288e10a8a 0xc4016805701a6 0x135c537405786c2 0x34e01885a50a12) (w 0x6dc04b8cc1015d 0x138c3038023015f 0x108429883db18fe 0x15941c48c831666))) (q (q (w 0x16c4369802d0ace 0x15842b183730062 0x2a0bcc031005a 0x1b4c04f41e18ae2) (w 0xc244c38898813f 0xe2420d83bf013e 0x2dbc365856106e6 0x2d0c01885630aca)) (q (w 0x158436580d302f2 0x27e02b8031005a 0x15945aa8607015d 0x18bc39b40af8ace) (w 0x8c057897101a7 0x14c41ed810b09c6 0x106c210896b077e 0x25e41b983891666)))) (q (q (q (w 0x2b942d886c10d96 0x158c2b28545013e 0x12dc018802d0ac2 0x388c016409f80ae) (w 0x2bc018410b8062 0x15842b18373005a 0x1b042d88031005a 0x10840118b330d96)) (q (w 0x42c1c4853109c6 0x158c1b98c8307b6 0x15c018802d0ac2 0x16dc317895e815f) (w 0x2654718861f0c3a 0x1a6c42f8865153a 0x9bc108865918d6 0x5e6146870d0402))) (q (q (w 0x9bc1088d470cb1 0x5e41de85e70406 0x104472828d0e1a 0x15942a281b7012e) (w 0xdcc01885b1005a 0xefc01885610ac6 0xf6c2108023005a 0x138c01181e10836)) (q (w 0x106c29883db0842 0x2dbc2b083730712 0x2bc2b2809f1686 0x42c02b86c10d96) (w 0x10601680310ac6 0x25c44b585b701a5 0x1044ba897912c6 0xdcc1c4841b077e))))) (q (q (q (q (w 0x1b0436580af16de 0x15942a280571686 0xb401885610ac6 0xc246a240418d8e) (w 0xf7c27181131132 0x18bc46e8bcb0a62 0x236c34d85e9171a 0x2d0c36086cb11c6)) (q (w 0x2c8c1b988df0752 0x1c34470884311ca 0x15842b185650a8a 0xc402085a3084a) (w 0x16c2020c6c7005a 0x28a4016897b10fa 0x1ba202bc0310082 0x1c34272847315ea))) (q (q (w 0xa9c526409f8062 0x74c2f3833f0bca 0x27c02b89990dce 0x2a744ca861d0422) (w 0x21ac42f88650f2e 0x14d446f862f0df6 0x170c46e8c21077e 0x1f741c58b330836)) (q (w 0x1c4438688e30da2 0x239442185450096 0xdcc514897b0aca 0xc401685610ac6) (w 0x9a404b404b8082 0x319c31580bb013f 0x180c1ec8de7097e 0xdcc4bd85651902)))) (q (q (q (w 0x2c744cc8b190ac2 0x28a401685630096 0x106a057c0310082 0x1a1c1df82e71a5a) (w 0x261454e886f16a2 0x16dc38686fb10be 0xefc39b40d38c5e 0x2d6c2a1410b8836)) (q (w 0x2a745a883bf16fa 0x234442f8467021a 0x1c3456b86fb0efa 0x16dc4bd88430a8a) (w 0x18bc35f88db11c2 0x2c645148c5511ba 0x239405788df0096 0xb401885650082))) (q (q (w 0x5e613788cc821b 0x71c0e8821106ce 0x261454e85d50c36 0x18bc2db899910be) (w 0x237c58c8c5511ba 0x238435f88db015e 0x28a4421856511ca 0xdcc1d686f506ea)) (q (w 0xb42b18b1d0ac2 0x43434c80410062 0x315446e8df90096 0x12c05788df1632) (w 0x28a4018856511ca 0x43601685450082 0x74e15381e705e5 0x16dc317810d0215)))))))) (q (q (q (q (q (q (q (w 0x2bc46f8c5511ba 0x238458c86bf11b6 0x159447285450096 0xc40168a2912f6) (w 0x210402b404b8082 0xb401885630612 0x130446a40579086 0x23340e8816f135a)) (q (w 0xdd41c6800b09d2 0xdcc51488430e1a 0xc401685610ac6 0x236c2f480570096) (w 0x1c02057c04111be 0x159447285450e1a 0x1a5a085c031005a 0x1b9c34c898703a6))) (q (q (w 0x21ac4328797132a 0x28a42b187110e1a 0x12c01680311086 0x43602088e300ae) (w 0x233415f87f71311 0xa6414a81e7038a 0x237446d8843130e 0x1a5c1538d4f00ea)) (q (w 0x18b433b86ff0d32 0x23942a286070216 0x14c438685e7021a 0x15945aa83ad0f22) (w 0x15842b1837312f6 0xb40208a290062 0x42e02586c50b7e 0x1224086c10d1bf1)))) (q (q (q (w 0x17a42df8545015e 0x238c02586c511b6 0x239446e810b11be 0x2be01680310aca) (w 0x2bc20d85310219 0x16fc08588df0bd2 0x1594472854511ba 0xc4514802d12f6)) (q (w 0x12c36288db11c6 0x27c31540af8082 0xa5404b409f98ce 0x27c34885431042) (w 0x12fc6f389ed0176 0x158c1b98b33075a 0xf6462c89990ac2 0x25ec02586c5015e))) (q (q (w 0xc40208a29005a 0x261c50c8898813f 0x173c4c2884d11aa 0x237c5b785e90b6a) (w 0x2bc5998375013e 0x238c02b86c511b6 0xb44bd85650ac6 0x12c01880411452)) (q (w 0xe3a020c04b0d7a 0x112c0f58a1d07f6 0xde453d802d0062 0xe24510404b8082) (w 0x112c02586a700af 0x1b2c1bc802d0062 0x350a025c04114f6 0x1c3434d8b3d01a6))))) (q (q (q (q (w 0x210c1bc802d0a8a 0x278a04fc5e90082 0x27c4728a210aee 0xde453d802d0062) (w 0x37ca04fc04111ba 0x169c09788e50d36 0x17a404f84250886 0xc446e804b11be)) (q (w 0x238c1bc802d0a8a 0x29ec36588db11c2 0xd9433c404b8082 0x21944ca86e70bce) (w 0x2394316869b0df6 0x15143868a2117f2 0x27ec43e844b005a 0x29ec5a18c3b1602))) (q (q (w 0x27e020803106f2 0x2be01681af1b65 0x29ec0188b0113f6 0x3292069c04106f2) (w 0x2f4458182690176 0xdbc1c4842101a6 0x30ec58089fb013e 0x23841bc80310896)) (q (w 0x27e0208a7b1686 0x31e42d8887d1a89 0x28844728bcb0d36 0xb42a280310e1a) (w 0x16c205dc8df0bd2 0xc453d8509015e 0xba426240af8082 0x34e3cb884303a2)))) (q (q (q (w 0x77434480fb154d 0x1044218a7b0566 0x43638486268217 0x42c468812f845e) (w 0x1e5c43780d3119a 0x1c343738859109a 0x42e01685e911c2 0x1e4c513814b04c5)) (q (w 0x22cc19981868297 0x282c0ee812911ae 0xcb43d387a30ebe 0x287c44c810d0422) (w 0x2bc016857b0a8a 0xde442182b30332 0x21f446f885914b2 0x27c05d85090b62))) (q (q (w 0xc44708b430096 0x29ec36588db11c6 0xccc19a41298082 0x1cf408688d70422) (w 0x210c46882b30252 0x236c05d80af0af6 0x2d0c025809f0d96 0x10447188e114f6)) (q (w 0xbc2086c02d0062 0x20442e8867f0296 0xc438881d101a6 0x4bc46640d39086) (w 0x2bc085810d01a6 0x16c4210887d00ea 0xc405d85090712 0x2d0c4708379005a)))))) (q (q (q (q (q (w 0x12c04f88df0bd2 0x238c53d86cb11b6 0x74443140af8082 0x1e5c0ee82f511a2) (w 0x226418486e710b2 0x138c31380fb0226 0x2e341ee84130c5a 0x12944728bcb0d36)) (q (w 0x169c2d1817f1436 0x237c2f480af084a 0x1b2c46d804b013e 0x1c4438688e11686) (w 0x29ec01685450062 0x104471884306f2 0x1b040208a7b0d8e 0x2e4a016c04114f6))) (q (q (w 0x140c6328b01090a 0xdc42408b468063 0x12e29885aa8083 0x5040a180e90069) (w 0x27e1168ce0806b 0x2be1b48aa50b01 0x53c0aa82df01ed 0x34e20086248177)) (q (w 0x3a638d871512e5 0x25c207bce3b0ced 0x235a085c7150e2e 0x399446c410d8b8e) (w 0xb40b185f88227 0x15f2097c3c70253 0x36da0a0c36d06de 0x1e0c1324143853e)))) (q (q (q (w 0x20ea0a5c02d03a2 0x5be33c86770c0a 0x2b720c3c3ff1001 0x44a0e9c3ff0806) (w 0x6bc5dd41e18646 0x3a6074897883d7 0x1e7a10ec28d1b6d 0xc7c18742918c5e)) (q (w 0xd44156c1c50543 0x2d4215dc1a7069a 0xafe46f88dd078e 0x16c2167c4590b61) (w 0x53a16dc4590366 0x234a076c0ed021e 0x86c19a410f9ca2 0x53e3f7873d11ba))) (q (q (w 0xb7e471871b11bd 0x86c577871d12a5 0x19ea173c329119a 0x6dc16742f38532) (w 0xc2e5c588da859f 0xd3c1a98cf50389 0xcd6199832e861f 0x71219cc5091441)) (q (w 0xccc3d8434999fe 0xa7614e8db686bb 0xd86472871511c5 0x237a074c10b01d1) (w 0x744440410b8e2e 0xafc4724379911a 0x100c1fd8a56857f 0x390c6b1895a870b))))) (q (q (q (q (w 0xe4e0168b3a871f 0x1ff21cdcdd111b9 0x132a1e6ce2f0f52 0xb42cf43d7805a) (w 0xf7e016859a87bb 0x14aa200c02d0a59 0xb42944413805a 0x110e016859c882b)) (q (w 0x133a241c02d0b31 0xb42684485805a 0x130601684cc897f 0x1032265c02d0a5d) (w 0xb4207440d805a 0x102e016840a881f 0x1cea208c02d0821 0xb44d444cd805a))) (q (q (w 0x13460168b2e899f 0x2dda269c02d1671 0xb45bc44e9805a 0x148e01689a28a03) (w 0x1db2294c02d134d 0xb4439452b805a 0x14be0168b628a5b 0x1c4a2b8c02d10ed)) (q (w 0xb41e8457d805a 0x1666016885a87a3 0x28c22cdc02d1809 0xb45e1459d805a) (w 0x168e0168c028b3f 0x30ba2e3c02d1af1 0xb465445f9805a 0x193601689aa8c2b)))) (q (q (q (w 0x2f9a32ac02d1995 0xb44de4659805a 0x1a260168c428cff 0x291235ac02d1b31) (w 0xb461446e9805a 0x1c360168b6a8df7 0x10fa036c02d00d9 0xb4293443f805a)) (q (w 0xb5e01682d68a4f 0xfd216ac02d05a9 0xb430b43f5805a 0x1c460168b9a8c2f) (w 0x2a6a389c02d1095 0xb45e44737805a 0xf3e01683ce8e77 0x16223a2c02d10ad))) (q (q (w 0xb46c74589805a 0x1d4601687ea8e8f 0x10da3aac02d1b59 0xb466c4437805a) (w 0x1db60168dee8eb3 0x35ca3bec02d10d9 0xb443d4783805a 0x1e3e01689c48f0b)) (q (w 0xa3d4c02d16cd 0xb40554003805a 0xb60168e788157 0x2f1a3d9c7ed0ae1) (w 0x112c33b8b8307fa 0x1efe0a181c48f6f 0x233a3e3c7e10909 0x104446941e783ce))))))) (q (q (q (q (q (q (w 0x19da3ecc7df0f9e 0xa5446647db84a6 0xbce32982f28fbb 0x19da127c299049d) (w 0x1492123c649048e 0x71c68647e99a3a 0x14942e980751c22 0xdf421287cf1376)) (q (w 0x74465a87e28fd7 0x236c09f88cf097e 0x1f6424247e38e1e 0x2b4c52847d9827e) (w 0x12fc3418d368feb 0xd943018ad28ff3 0x235409f87f88ff7 0x1e5c515880b05ee))) (q (q (w 0x1c3c20687d30f9a 0x233c6b688d303a2 0x1b0c36081e70d7e 0x129c29c83bf11b6) (w 0x71435f86050dea 0x1f7c25f47f98686 0x236c3fec7eb06fa 0x20062f3846711a6)) (q (w 0x94c6ba8675168e 0x1fe446a83590492 0xd9435f8b19051e 0xdc436186c103ce) (w 0x1fec6ea85ab084a 0x6240d781b5036e 0x12d440088d48ff3 0x1fe435982e10dea)))) (q (q (q (w 0x1b040f383650d7e 0x16ac6ea86c3036a 0x2fb439347f98ff6 0x12fc46788d108ce) (w 0x1f4c3e6873d1456 0x1ff23e6c37d0a4a 0x1bd425a85e708ce 0x201c0e286b305c2)) (q (w 0x235457687cd00ea 0x10946ea81af051e 0x16ac3fc88cd11b6 0x6d436081e70ff6) (w 0x62436186bf06ca 0x30440ec809885c3 0x181470c8dc11616 0x76614783431982))) (q (q (w 0x23340ec82e111a5 0x1fec1b281b70ff2 0x1bd20ecc7fb1396 0x29442d886b90ce2) (w 0x62433e81d906d2 0xb8628c87f483b3 0x1694339881f1639 0x76437782e10b52)) (q (w 0x76636081890cfa 0x19245a384670fc5 0x79c17f86bf16ba 0x114405686750646) (w 0x1bc41b386790b4e 0xb8636086c311aa 0x9c425ac02503d9 0xb8446646b399ae))))) (q (q (q (q (w 0xd9c33a8a5f0d66 0xc7419086bf0d86 0x2b4a170c1d90de2 0x1bcc1708a51140a) (w 0x2b4c4e541d983b2 0x92466082ec85c3 0x1afc0f6802504e2 0x8ea359c28f1c32)) (q (w 0x35ec13782491982 0x1ace1478e190d66 0x19ae228866b1739 0x11c41988a130ca9) (w 0x234446b88b30666 0x235433585ab0a8a 0x8440c486c10dde 0x39743118b828de3))) (q (q (w 0x33a437a46f38896 0x1b0437986f10f9b 0x6bc0da835905c6 0x1704301828f06d2) (w 0x764359822f0d7e 0x3692378c1890cfa 0x33ec57680ad15fa 0x9bc138802503da)) (q (w 0x2d741b486f1035e 0x1acc35f85c1051e 0x7b60c4867d03b2 0x1bc61378a0f04e1) (w 0x7b432482290cea 0x24ea0f6c6bf0d66 0x376a24cc3c70932 0x19543f7873d0e4e)))) (q (q (q (w 0x234423883330aa2 0xa3c46b88b311ca 0x23540ec8189035e 0x133413246498d82) (w 0x233c46d813f03a2 0x244ce44cd8e1e 0x13341088cf315e2 0x2b433c8d6d084a)) (q (w 0xd040e286051c32 0x76414781b706ca 0x62433e86490d86 0x19241a186bf1632) (w 0x133646686c111aa 0x1b0c266829503d9 0x42e08588e483db 0x307a266c08b0841))) (q (q (w 0x280424146499592 0x1ace38e84ed0ae2 0x1c4a379ca410a5d 0x24724471380d6) (w 0x1f8e10d859c8fa7 0xf7a3d7c3f90f5d 0xeac59944ff89fe 0x34fc40743ab8762)) (q (w 0x122c07c80e48feb 0x3e634d8b2081cb 0x17d2245c4710725 0xdc42288c410c02) (w 0x32cc4f845f586da 0x1fee212840a8ff3 0x11f23fec4710995 0x1414471480190e2)))))) (q (q (q (q (q (w 0x20361fd83e09013 0x38fa407cbb1097d 0x8dc11d80050126 0x204e6a98a2c846f) (w 0x164c1b98bab171d 0x1fb42c5481d9ace 0x20865968c188b17 0x208e34b8b1b1b51)) (q (w 0x3092412c2410661 0x15dc64848338aca 0x20f65e983d6906b 0x2fd2420c2b305ed) (w 0x19145a34843940a 0x20540fa48478c9e 0xf04422876b1376 0x12bc34286df074a))) (q (q (w 0x16dc1be8753107a 0x245c3a288f883eb 0x11c420943c18942 0x12be23884be8943) (w 0x1a1631283f91739 0x24ca36fc8370af9 0x8a414447538e2e 0x20563f084be8513)) (q (w 0x14ba24cc4990819 0x35ec04c483d9a7a 0x19da0ebca9303ae 0x36c41b44845889e) (w 0x150a425c22f052a 0x1ce42be484f87b2 0x3824669825c8e73 0x215e2a483de90ab)))) (q (q (q (w 0x15f242cc6010cf1 0x148c5b6485b8ede 0x9ba430c62f0e2e 0xb2a25ac271096a) (w 0x1104221486581c6 0xb6e28d82da90d3 0x21b667e886b9442 0xdca437c54b0801)) (q (w 0x6dc59b80411656 0x1fd413a48719092 0x15cc2ff8d9684eb 0x6a442a45ff9442) (w 0x215650385708feb 0x33023a1c56f0e85 0xf1c39c48738286 0x9c43e980988e73))) (q (q (w 0x11c41e384ca8fa7 0x234c46b88dd11c2 0x1b2c26b86a690eb 0xfee1fd841a89af) (w 0x98c132863b1a69 0x2b743108b828c77 0x18865a18b190b7e 0x21de27384eb0f71)) (q (w 0x1ee23e2c8550f89 0x272a214c42d0852 0x170c2f2442d9602 0x28fc65045c38d8a) (w 0x1ba22f2c4ef07ba 0x21ba43dc7190ab6 0x16941de486f82c6 0x15c21dec5a71442))))) (q (q (q (q (w 0x19322d2c37d0f8e 0x11a41eb47c7824e 0x10e421e8a4a88d3 0xc62848030887b) (w 0x21f629c8dcb0a79 0x1b23fec7ed0ff9 0x216c30f488780d6 0x1a3c573853c90b7)) (q (w 0x1c245a6468f8d7a 0x12d4466488f84a6 0x1676159859c9127 0x22563c3808704c1) (w 0x207244dc7170ae1 0x16c039481d8c8e 0x22861ec8c0e80e7 0x260222fcb4b08bd))) (q (q (w 0x6a42d748a387b2 0x9c40fe89d0914b 0x32439841fd845e 0x22a658c8626914f) (w 0x5340a883b91599 0xee603187ae829b 0x145628a851b18c9 0x2f5a063c1b1018d)) (q (w 0x1c7c46c47af92fe 0x35bc43f48ad91be 0x49426048af91be 0x4962968a2b099e) (w 0x334c5d981ad1989 0x239455e8664916f 0x32e4657466591be 0x35c446c48b99436)))) (q (q (q (w 0x22144da89549177 0xb9c38e8914910b 0xa3c70542e795de 0xa4c1b448bd91b2) (w 0x1212463c1b71187 0x232e27788c9820a 0x11143bb85df0c41 0xdb41b88c3b07aa)) (q (w 0x1e2600287888c43 0x712475c6c30005 0xfe4210437b86f6 0x38ac29f48ed8846) (w 0x6dc6118c6e91df 0x24b2478ca7501d2 0xb7c47547538ea6 0xa47ac6c311e7))) (q (q (w 0x242636188f786c2 0x23ae3618a7111d5 0xa488c6c91ce9 0x2424147891d94e6) (w 0x324c33b492391ea 0x24ae18a83130896 0x2e9426b8c130a41 0x24ac1b38a1b01fe)) (q (w 0xd9e2258a1f051e 0x3fc2d78c131441 0x1f42495c44b1436 0x33ac1018e2b139e) (w 0x2c041b9860f0f6e 0x2b433b864f0d9a 0xd5451089cb06ca 0x24441b3844b051e))))))))) (q (q (q (q (q (q (q (q (w 0x104a3dbc92b036e 0x11c472083330fde 0x235c47088d111aa 0x53c200441380ea) (w 0xefc46888d70666 0xbf41538413083e 0x46e22588cd0236 0x46c00480971c2d)) (q (w 0xe2433c8b6104ee 0x28b41d6838b071a 0x3d44e58cbb0a8a 0x24ac0db87b706da) (w 0x112c1aa8a1f06ce 0x242436489111246 0x29fa07ac8d311ea 0xc4c18a81c505f2))) (q (q (w 0x46c1a98a708237 0xc6418a8003038a 0x31bc475411b8626 0x29c432285e0829f) (w 0x1b2436185c10006 0x7040df8a9306f6 0x53e14a86cd029e 0x704576864506f5)) (q (w 0xeb472342f9852a 0x1b0c307836f152a 0x2ae217ec44b015a 0xbe463782fd0d86) (w 0x112c0d7867704a6 0x46c1b486cd029e 0x23d407a829511a6 0x46e1a3836081eb)))) (q (q (q (w 0x3d4361814f8006 0x2d1c2538c2481eb 0xcec09e42f99922 0xdcc54a8dd485fb) (w 0x15945808dd48627 0xc6627683de862b 0x3fc25684f90349 0x13343e841a58b5a)) (q (w 0xdee1b88c4086cf 0x1e0a209c22b1ae9 0x15b464844ad8e32 0x13e61af89d2899b) (w 0x215a2b6c71f10d1 0x49c69545e18e32 0x44638a8110824f 0x4ba201c403103d))) (q (q (w 0x1c5407c412f8aa2 0x1e0e5e28b8281f3 0x74a098c44b0261 0x1b0426b41d386da) (w 0x145628e851489af 0x1db21b3c00506cd 0x1c643d4476d8e2e 0x2ae38a80aa8f53)) (q (w 0x117a086c06b0219 0x1ac44a445f86de 0xd60cd80348f6f 0x52a0cdc71b0eb1) (w 0x1c7c016414b86be 0xc62858030805b 0x117a1afc44b0cd5 0xa340eb445f86e2))))) (q (q (q (q (w 0x19ae347869683af 0x107a347c4ed11b1 0x16b238dc981192a 0x7d446d4759835e) (w 0x1b3407a865b11aa 0x119c38584950c5a 0x10145a382f9184a 0x27407a8003099a)) (q (w 0xc38e88dd11c2 0x1f7c1eb409d8da6 0x235446d837d0fd6 0xd9404e86d50dae) (w 0xc41984a30b56 0x15945a384670d9a 0x3d420286d3099a 0x7d623f8314813b))) (q (q (w 0x20cc251809d1085 0x10142b28b4703ea 0x27636984cd01ea 0xcb20fac3bf0ff5) (w 0x15941b042f98f42 0x2a4218ac91d0006 0x1c0eb424b8496 0x1cfc14a887d1522)) (q (w 0x3d420286451222 0x23dc366814f062a 0x128c6428b46829f 0x75e07f8c1908a2) (w 0x23c46ff86c9145d 0x16b41a78b2b03ae 0xc07a840501fe 0xc5618a891d11ee)))) (q (q (q (w 0xb7c0a786c90139 0xc540d781b711c6 0x27648e800311ee 0x1b3c46a84f310f1) (w 0x58c07a86c911c2 0x235c1e388db11c6 0x131436680f5013a 0x1a120a7c00306c2)) (q (w 0x244463e86771636 0x23746e38645068e 0x10140018361029e 0x6bc459809d01ea) (w 0x27648e81b51132 0x2741b285a70ced 0xc1b08709123a 0x24d204ec8f3013a))) (q (q (w 0x3d624c840f0392 0x237c46d813f1501 0x1f6a0a7c8d511c6 0x1c5449041c98532) (w 0xd4c47b4315923e 0x399c63688f688a3 0xd6204ec09d08a2 0x27416f44519532)) (q (w 0x2a2001c6c30006 0x6dc615409d90aa 0x131609f83d68933 0x236453984ff11c5) (w 0x13fe00188ce899b 0x1b3e6d28afd03f9 0x1a1433b82090ce5 0x238a104cd690c8e)))))) (q (q (q (q (q (w 0x235c46c88e519a2 0x8141b446739132 0xc2429446d5838a 0x8a611484b48a53) (w 0x26600380090131 0x600088bb0dd1 0xbdc17a82d1019d 0x236c71388e2819f)) (q (w 0x1cfe19987508daf 0x1ad23e8c20917a9 0x226446f887f0612 0x236446d88cf11c6) (w 0x1f6e658840c8d6b 0x19ca000c00111b1 0x352c2a1467380d6 0xd341d347eb8a7e))) (q (q (w 0x77e1ed81de8fdf 0x1fee56e85090b55 0x32da068c03f01a1 0xa8240fc4ab12fe) (w 0xfac2fc48338332 0x8f411143eb8816 0x156197832d00aa 0x44a111c1b51421)) (q (w 0x208c470432f9066 0x215e44f88d89067 0x15142a8887111ad 0xf1452088e11bf2) (w 0x1ac46e88610a5e 0x21a646f836111ca 0x370443489d71b0d 0x71419081ff0416)))) (q (q (q (w 0xd0c14988c71166 0xca412a8341068a 0x79c27985a490d3 0x21a442b487191aa) (w 0x116445b4857868e 0xa8466048699776 0x215e0cc885710f3 0x21c644c806b10e1)) (q (w 0x11344cf845d08bd 0x117e5d98e1f1602 0x1c9a44ac18906c1 0x1c9e19986551426) (w 0x238a1e6c2b30799 0x151435f889f910e 0x288447286c511c2 0x16662388598916f))) (q (q (w 0x227e4728545113d 0x712475c8e11442 0xd0c1a08851033e 0x1b0e36188ea91e3) (w 0x11c420a83bf0c49 0x237431686c111aa 0x226c3f68df90e02 0x237c38b852310be)) (q (w 0x2b4c46b854500d6 0x17044708a2111ca 0x432479c8eb116e 0x11c425f8415194e) (w 0x1b0446b88d503ce 0x1f842cf88d111e2 0x15c442f873d14d6 0x1ac291852b0a5e))))) (q (q (q (q (w 0x239456988d70a8a 0x238466988b31442 0x23c647986c311d6 0x23341088d6d0295) (w 0x236c6d3862b1706 0xefc3d9841491eb 0x11c42a2806b11ea 0x1f323d9c8d711aa)) (q (w 0x1ecc591835f0962 0x104c5ae84990d82 0x22dc2e088e115a6 0x23c436188cf11d6) (w 0x11c4618435f91e6 0x15141af88d10e4e 0x334c4598ad311ae 0x1b0c46788eb11c2))) (q (q (w 0x1c9c43988d086bf 0x7b436088d508e2 0x2b4c46b854506be 0x23ac4708cd31166) (w 0xd7e47986c3119e 0x34e438044b18d7a 0x233466d88d10e7e 0x237403a807f077e)) (q (w 0x1f14292840b10fe 0x1b0e035842508ba 0x74e0e98ba506e5 0x15f43e7813f0d86) (w 0x2354035852310be 0x225425888d30d8e 0x22dc46d835f0cfa 0x2b4c46b8a2111ca)))) (q (q (q (w 0x74a361c54519a6 0x12c445b86c30896 0x23942a2870083a7 0x18b41af867d112a) (w 0x288445b84b115ba 0x19f444a86f30b4e 0x74c1af8a2100d6 0x12c6363835e83a7)) (q (w 0x2784687823f04e9 0x23344eb8ccf058a 0x2a040b6423f91a2 0xe0c26480ce82db) (w 0x233c11f81d102da 0x56419981610d92 0x1e0c1df84150802 0x2b4c46b85451706))) (q (q (w 0x1fb433e8cd31166 0x1e5c45b88db1136 0x1c5c2be89bb0a56 0x1ac51088e511be) (w 0x12c446a835f03a6 0x28940e8816c819f 0x15f44dd88b711b6 0x288447288df0e2e)) (q (w 0x8fe1af81d300d6 0x10a41e488a70111 0x274207841110fe 0x27441b98075092a) (w 0x2b2a044c06b070a 0x1c04412840100b2 0x2344199873f066a 0x71c0e681d50112))))))) (q (q (q (q (q (q (w 0x233436488cf02da 0x33c469813f047e 0x235c2a284b111aa 0x1fb45038cd315a6) (w 0x217c45b88db1136 0x26ec295873d0a46 0x239446f87170afa 0xd7c0e9806b1442)) (q (w 0x2246fc88dc8113 0x1c5c291885f0a8a 0x1ac51088e511be 0x13c40a2408983a6) (w 0x217c43f828517c2 0x148c41886690cc6 0x27603588df0e2e 0x214c46987e9029d))) (q (q (w 0x226c50388d5013a 0x17a4334857d1376 0x148c41888db11c6 0x1b1c03588df0e2e) (w 0x10942d3897f0d7a 0x22dc1af81d30112 0x2262a28a2111ca 0x17a429287c90cd1)) (q (w 0xd4c1508c6c813b 0x11cc0688a20819f 0x15cc2bd81c1063e 0x15ec17d8c6f0aee) (w 0x1fc140858881a3 0xecc338860c828b 0x74e1e3840c82db 0x203211fc62f1aed)))) (q (q (q (w 0x1cc062427580c6 0xe1610d875080e7 0x12fa1e4c29f10b1 0x2e843fc4401827e) (w 0x215407a440f8c8a 0x238409f84ae81eb 0x4fc185442991ae 0x3822185c8df11c6)) (q (w 0xdec5804495836a 0x5e00b85ce86f7 0x12be1c181d50ba9 0x11c46508a6d0ca9) (w 0x864040814a8963 0xac608382b0897f 0x144c28c86bf1721 0xfa41f9861889e3))) (q (q (w 0x144e1b8881c87d3 0x245a104cc070411 0x241232ac9190b6e 0x13b432646c39b22) (w 0x1bce10d84f88d93 0xeae62d83ab06e5 0x1042393cb430c55 0x2544664411940e)) (q (w 0x1e0e4f08cce8ea3 0x2f523d9c2db15a5 0x323a3e4c64517ee 0x68432647cd841a) (w 0x15bc4e041a18866 0xdbc71a84811c56 0x20362f38c768fd3 0x182c30783b713f5))))) (q (q (q (q (w 0x183e1e286d68c17 0x20765dc8cb90b59 0x236c46b858511b9 0x20963f084c08b0b) (w 0x398a429c02314c1 0x27a2b4c5690b26 0x2a04fc0050126 0x184244acce711de)) (q (w 0x16b2106c3bb041a 0x237a453c5af13ca 0x8d232cc8e50cb2 0x191c1238677056e) (w 0x8d622287ff07aa 0x2c2a15bc7cd0de9 0x17f437843d5885e 0xcc03e47cd8492))) (q (q (w 0x92e12586f080fb 0x12b20d6c1ad08bd 0x2cdc58e445f89da 0x14740c144ad8b5a) (w 0x94400d867a8fff 0x2b4c12e401b84a6 0x2ea456942519c12 0x39b245bca510ac6)) (q (w 0x13b424248eb9142 0xc2417a48ef86fa 0x232627988c891e3 0x16c2479c1b5114d) (w 0x80c18b48f5963e 0x69c15048f7837e 0x9cc2ee84209213 0x24461c58d108bbb)))) (q (q (q (w 0x1bc2152c1b50549 0x11bc345466d8cda 0x20a4390878b055e 0x1974321882d104e) (w 0x14c009824303f2 0x38cc13283cf073e 0x15f44dd852b0f0e 0x216c1f6852f09c2)) (q (w 0x18040e242af8b6e 0x11be34d886087db 0x16b22c6c8550b19 0x1c5c21f46438af6) (w 0xb06160832c887f 0x1e5c39e865d85d2 0xd5c0a048278566 0x151c21384828283))) (q (q (w 0x109e72f8c4e86af 0x238c03582d711b1 0x241c38f890085af 0x252c38f89448a8f) (w 0x22ac08289069053 0x21561848808905b 0x22ae1be843316a5 0x204a38ec71d07b9)) (q (w 0x1c7c69448138aca 0x2334173828f1c8a 0x15d45918bba85cf 0x210c19c8c1e8aeb) (w 0x24ac0eb88428673 0x1c6473e41d78aca 0x86c12a82e7122a 0x1fdc46e42e791ba)))))) (q (q (q (q (q (w 0xa7c55a4719868e 0x3a60748343038a 0xda23fbcd570ea5 0x16c248ec29f156a) (w 0xda435c86f502da 0x1c6448e8cc082db 0x1c5c448491d8686 0x1c5c4834891912e)) (q (w 0x42a44bc003121a 0x27ea48ec719123a 0x34dc650890f09ca 0x1e4c3ca89bb0fc2) (w 0xe0c00c88108f27 0x220c03d8033095e 0xc1415a849915d6 0xbd417b82ff0602))) (q (q (w 0x86c38781050f26 0x10942c4401983a2 0x220c48785b300fe 0x393c13b89fb02da) (w 0x227461f83230a3a 0x22dc48981430032 0x245c18a81890cfa 0x1afc32a8c310436)) (q (w 0xc5438b891b0312 0x1c6448e82c31cfa 0x6646e821b0006 0xce439834714e1) (w 0xb9c0198347071d 0xd1c08540198032 0xce46e821b11a2 0xcc0f6811b11a1)))) (q (q (q (w 0x6646e821b0032 0x6470e407b94e6 0x66019807b051e 0xce27c898b15b5) (w 0x175436084c911a9 0x1dfc27085b70d16 0x1e0450582f71016 0x1ee0e8870f09f2)) (q (w 0x35b208dc28f14e5 0xd82161c0750842 0x1c5c45842e783da 0xc5635e82de860b) (w 0x12664b2871712bd 0xd1c16c83150591 0xb2218ac10b0006 0x7b40c4867d10e6))) (q (q (w 0xd8418a82d90006 0x13e442c88da895f 0x1e945718a271c22 0x71446b832d0666) (w 0xa9c46788dd11a2 0xc541aa835310a2 0x38c16c8a630032 0xc1a382c701be)) (q (w 0x21b416144c9895e 0x1b842e9889906ea 0x216417888db0612 0x233c3878e1104b6) (w 0x74c469425b8006 0x236c1e484250896 0x282c12d812703a2 0x1e943d187cf1376))))) (q (q (q (q (w 0x23440e288d7065a 0xa9c46788dd1012 0x6418a835310a2 0x37c07182d914c6) (w 0x12bc0018347058e 0x387408d80df8992 0x1af416440e381be 0xc53a838f068e)) (q (w 0x37e06f80e305b2 0x282c27c8bbf05d1 0xcb43d287a3144e 0x712071c1d10566) (w 0x67c61f8a331bea 0x96e2e28e1d036a 0xc1938aa51569 0x4bc58288fa858f))) (q (q (w 0x22dc12988b511fe 0x38c0e2890d189e 0xb1c0c4832111ba 0xd8c70e80190006) (w 0x96c46880e385ba 0x96e70e82e706d2 0xda2163c7af14a1 0x3874173825b199a)) (q (w 0x1c544b1425b86c2 0xb666608e8912ca 0xd0416c81ed0f7d 0x7b451942d98686) (w 0xb1e16389fa862b 0x10941a88b990cf5 0x1e7c0e988c10c5a 0xb1c494807f025e)))) (q (q (q (w 0x1e943e7876f062a 0x22dc1598947065a 0x223448b890312ba 0x7b40c486bf12ca) (w 0x96c16c80190006 0x2592097c3611c3a 0x714744819f01c6 0xda4519835113ea)) (q (w 0x96e70e812f036e 0x3a60df80e906b1 0x72607481c90389 0x30fc0a1801b0389) (w 0x28cc1b4825b0392 0x3874097845d036e 0x7260db8a328037 0x7240e282530fc9))) (q (q (w 0x3a212dce1d025e 0x7240db83690286 0x3a612d8e1d025e 0x67c4b180e3123d) (w 0x4bc0db83690286 0x3a2400d87151c3a 0x6e074834504b6 0x107a071cdaf09fd)) (q (w 0x344c6f440e98896 0x1e4447d412f8006 0x23fc1df83c706ea 0x1b0c45b861f0baa) (w 0x62400189051206 0x146440f8a508393 0x71418e82e30dea 0x37a40c480330bce)))))))) (q (q (q (q (q (q (w 0x206c40581c911ba 0x4bc12f877f0f02 0xa6414f870f0d7e 0x6c70e827705ce) (w 0x203a00dc3610032 0x233c67684f908ce 0x1c0c4f6827711b6 0xe341d681e711aa)) (q (w 0x204c1ba838917fa 0x37c00c8003145a 0x28842b98565051e 0x234c00d8577054a) (w 0x2b2019c01b14d2 0x234c00d892b06ca 0x272c365808e825f 0xd3c1f686d0811f))) (q (q (w 0x13dc2518823168a 0x272c1db808f0a42 0xcc09788d3143e 0x6c14780df0006) (w 0x23e08d801a8067 0x1f6c30e40338066 0x46e1ae88d681bf 0x19ea097cc6f0035)) (q (w 0x223c5108b230c0e 0x4bc14f808f0ae6 0xe6c3ec41c98036 0x139428188d503ce) (w 0xc1e482a50b56 0xe6c06f425b880a 0x37e12d842511ba 0x1fc7088a670b5d)))) (q (q (q (w 0x37c189425b8b1e 0x23c019801904b6 0x18b461b812f053e 0x37e00d81c90e16) (w 0x2854468855d0661 0x38c13242c78efe 0x322400c870f058e 0xd5406f870504b6)) (q (w 0x6c0e4812f068e 0x10a06fc033011e 0x83c22b85c30042 0x74446d860110b2) (w 0x1b1c0f34043838e 0xacc50588e105ea 0x10c13281270f02 0x234447188990612))) (q (q (w 0xc38788cf11ba 0xd1c14f828f0032 0x96c1b181b7036a 0x72409780df03ae) (w 0x6e019808f0036 0x1c7c48a4033915a 0x1c7c45f40439236 0x1a0c0c4408f918a)) (q (w 0x20b4082830481bf 0x1ea071c8970006 0x1c7c4af407b8566 0x1c7c496412792a2) (w 0x21c03d412f924e 0x1afc00d801911b6 0x32bc66484ac8033 0xc8c37a407b836e))))) (q (q (q (q (w 0x234400c88e08393 0x13fc1a386bd11ba 0x6c16f803300f6 0x16b200cc01b0216) (w 0x1a143258b1d0e12 0x1af42e08caf1172 0x6e08580190d7e 0x16b46ff89c71955)) (q (w 0x159407f807b1172 0xaf43ef40338d7a 0xdf4448848500fe 0x1fdc25684e5084a) (w 0x237a107c5ad0b5e 0x10940bf8753028a 0x14641678baf1122 0x83c56985630ac2))) (q (q (w 0x126436088d501c6 0x6c35f8033112e 0x2e7418e883a8037 0x50c4fd8b2502da) (w 0x19f435f85c103b2 0x1bbc67440338312 0x6400d8a510066 0x1bd41d984628037)) (q (w 0x1c243828b1d0b56 0xd4c1b186510c96 0xd1c00c8b1904aa 0x6c0db81ed0216) (w 0x235c3fe87948067 0x157446d81d105ee 0x39dc4758b65077e 0x2c6447082b30066)))) (q (q (q (w 0x1b0435e88d503ce 0x6bc12a80030e1e 0x42c1a388d10032 0x233c00d81ed0d7e) (w 0xce1b0801b8006 0xa8c3f240e3869e 0x76600d82de82db 0x6c1b080e307e1)) (q (w 0xcc72981d881c7 0x39ca107c01901c6 0x7642fa840f068e 0x6c0718033041e) (w 0x210a00dc01904aa 0x19147048a211042 0x6416f801b036a 0xce0da825c8033))) (q (q (w 0x67a00cc01906c1 0x6540a840e3853e 0xed40228007003a 0x16b42d88a79017e) (w 0x14740da8c3f0306 0x6600d80190646 0x29cc00c88bd115a 0x2a3c16f40198032)) (q (w 0x2fe14788ac8037 0x60e2bb81871159 0x29cc2b987f905bd 0xd3c1a981c51632) (w 0x65638481830c4a 0x6460c8856514e9 0xee40eccbd105bd 0xf6457d8a74841f)))))) (q (q (q (q (w 0x83e384820f0aca 0x235415982f90a49 0x10c442812f024e 0xf6435f86c10a8e) (w 0xa3c1a380030aca 0x15cc08e80e484b7 0x5f400588ad036a 0x96c13a80950d82)) (q (w 0xa3c35e88e10592 0xc03a8195041e 0x27bc1a3834f06aa 0x60c00c88cd0e12) (w 0x17740e540958422 0x6446680030b4e 0x4a404740e586c6 0x1af407288290086))) (q (q (w 0xd1c1aa83bf07c2 0x233438489ef0a8a 0xa3c10881830032 0x1c2458c8624811f) (w 0xcb43d0840a81cb 0x49c46a82b306fa 0x151c0218885025e 0xf6447086bf0d82)) (q (w 0xefc04786bd0aca 0xd1c001828f01ca 0x366a021c0950422 0xd4c0e28a751c2a) (w 0x23e00c88cd069e 0x10c04785a703b1 0x10641de4043812a 0x64433a827514ea)))) (q (q (w 0x71458c82030402 0x9bc13886290c4e 0x2334384834f06a6 0x231c539408f8032) (w 0x23c0218019119a 0x10c46380bf06c6 0x644668363011e 0xda41a98b5c8087)) (w 0x25616f808f8086 0x233454785ff1521 0x25438483470032 0x256047804306d2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76170591758951442801098784),(1,183),(11,7261360160768925175141195976376392),(12,1056815),(13,76473708513457102499684481),(15,12081045550),(19,102816686538897),(22,4169401058206027333664),(24,9335110970919221928151),(25,132506252443801),(26,46524764912514075155380629188968103953),(27,810742501195522185),(29,1835195),(32,8966171583096624423118),(33,9335110968717312532609),(35,12765709902292852490266),(36,100949475365906288218857486),(37,8302021240249109840075),(38,1058466323049701515),(42,777458383382388615679209488424),(43,9335065932723656450247),(53,63),(54,563016481593065534),(55,8486322022506594091054),(56,544755278406032920444406988938),(57,4219246330294658346999938901188744),(59,1058466873409659027),(60,9298240006267967250602),(61,139104932864145),(62,673463562802440916150704545799),(67,131951059410991),(68,15101305032),(70,101166815117469),(71,9335174026811697135745),(74,9335110970919355809921),(76,113259563843727),(78,2596448044912875701541385454092302),(79,8486434621845811880075),(80,8670983143871089336523),(84,100949475365900790123339790),(85,37783396492990289057349664),(86,1085495068646301872),(87,623996740063656312877886963864),(89,1062978719843835950),(91,85770296336475),(92,788221204657979531),(93,534854175943384603354314457224),(95,139104932855937),(97,96218677321870),(99,7674638252319962136712),(103,139099966275737),(104,9335065932719964946465),(105,1058470171273437386),(108,26901698881742490174849064),(111,136895842115635),(113,132506252026009),(115,103367622207080622914215958),(116,1085491219147604110),(117,9335147004664445804751),(118,65289927079803932852248712),(119,8892272009660383592600),(122,4746653365566915106095686178291726),(123,72846414644858892733243558),(124,113643639274792352479641625),(126,8302021240799134081227),(127,1139534415481405600),(128,1085497267669557417),(129,9150593984536695742522),(133,16913399937),(134,8634058124473125273682),(135,131955220553809),(136,14020088512500382474269),(137,123155504037921),(138,10805714972),(139,2535585960821670626636778223075368),(141,104580717454789898616406075),(142,117659959230615),(143,12987070831177098764368),(145,136353804386393),(146,4442229027421021012352150330933270),(152,74962293205220159091564751),(155,127005338452137),(156,127005002899502),(158,8080516174183870578843),(159,126457662332999),(160,8265136760399785795741),(161,136905372278944),(162,279805581928444819058503049233),(165,4722830383870988599310),(166,66800678634040638034854036),(167,108208011521560239842902054),(180,71032878391039350506381512),(181,1892472),(182,132506990682257),(183,9187564045424129376432),(188,96768433111086),(189,119857237680263),(191,123709286916303),(195,132505983885488),(196,2039922),(197,123707407597721),(205,4464621029226359275576),(206,85772108308513),(207,123706870669465),(208,38689205292378635322466321),(210,76473598085216232627986592),(214,123709487816849),(220,136349643120727),(221,13872496542762679066649),(222,222104838832168),(228,1121530463204868249),(229,75264561540101164989087905),(233,12322906976431257542670),(235,1139543211977171104),(238,11437499272096421175318),(239,986402131270672523),(240,1121519464933883937),(241,1058460275534078091),(242,1414193508872806442),(243,117659959230487),(244,9335169527061367455956),(245,136904298856605),(246,1121528813467213953),(250,1504317188130594886),(254,1058448728514699406),(258,1053944579802652841),(260,8892389113699075989684),(262,136355549880457),(270,136900943093920),(271,13355924648406880313355),(273,9335169527060629250201),(276,71032878224385271357874344),(280,1058470171944280203),(282,8892389103253648261258),(283,70730646913613845308473515),(287,13577366650333239771216),(290,101716571029674),(291,1085496716772851885),(293,5030634339232965133009376467329192),(294,11879653422),(295,1121528812595183789),(296,1085491219952566425),(309,8486430115490425069607),(324,1058442131310518414),(327,16980582641),(328,896306371543924372040243961903),(333,132503232192657),(334,136900540366993),(336,96218610139289),(338,123709018439833),(342,810744151738155161),(343,174245177230202167180350143428537725829158),(344,93694961032858202682998803),(347,75264635254997320633229446),(348,792727003308638254),(349,11745337497),(351,109417084915129649931706447),(352,11585348008035242885159),(353,936857583808274447),(354,1094477525197996179),(358,123709756670109),(359,123709555286161),(362,4464548965584470523936),(363,1117015858796429344),(365,123708548259985),(367,16644964481),(368,8892344073855182692552),(372,11437499272096421175334),(373,70729023428980979902038154),(374,70729023428980979902242951),(377,1085495067505434797),(381,85772108693537),(382,986391134543929499),(389,108208011521560239305146455),(390,172634801659954),(391,16979796113),(395,8633913992795529773222),(396,106390195037559124419862560),(406,172627285393450),(407,1008902535140999201),(408,172627285327898),(409,85768014356507),(410,1414216051008692274),(412,1139543211977138336),(420,1085497266528485544),(427,106390194929469434559586381),(429,1414162722278776874),(431,133056008265928),(432,16913465473),(435,936862535235518603),(437,220457719136328),(443,990912328102273181),(444,8486322008206566809616),(445,8892389116998886039767),(447,103375480398456633684475911),(450,576519580135317530),(457,4722780864068645797914),(461,128657490829387),(465,13208332681419164295238),(467,123155772473377),(469,1058466323519627468),(476,119860794843279),(480,6125867125761287662362824324538382),(481,16980517041),(482,138555109056627),(484,132506654998697),(486,37783396492986988307603485),(487,4722645732437975711782),(488,827043686533867342118183862342),(490,129205167054990),(491,1540279456911474758),(494,12987084341976047943712),(495,12987084341976316444704),(497,9150620988537844391975),(500,1630361895557537869),(501,6774587279018832520536411041497158),(503,990912328974688403),(506,233104854622267),(509,995409880751382726),(512,12618608887587165323286),(513,1090001416650145997),(517,1504246261309063238),(518,1504246261309063182),(519,76473524293741836055969961),(520,1932087675817869326),(521,1085496717980688557),(522,1558296054712647754),(531,16711393425),(532,103372086837130244748140566),(534,8892344074404871397580),(535,12550807727),(539,21270163250965454835942610632910028832),(542,1747449987371507729),(543,563012079788113946),(545,12987084341976316379168),(548,596756620066342474160625025158),(552,9298217470125204209820),(554,132505379938449),(559,106390084357094681826557981),(560,8265082710607321956496),(564,6936809416135599331503817682403334),(565,264946674716486426867945562182),(567,4612231017211802509374),(569,123709622419609),(570,34759827421229969580310534),(572,990912328639144083),(573,34457559077345613054541842),(574,111829918476942290041921591),(577,12987084341976316444752),(581,38689869393186286123597850),(586,132506252288153),(592,12765664863547799822362),(598,1121520017038639249),(600,284754017687192385712879280150),(602,8486322025807343861928),(604,1878064270491967514),(607,38689426612764127604891659),(608,1540279456911474710),(610,12618608887587232473170),(611,1761382),(613,1558295504352788506),(614,12987624843750588809241),(615,4722803382616941117472),(616,12987016787981636993041),(617,4612231017210124419128),(619,72846414689911934054695119),(624,3416435),(628,4722645736836559159318),(632,9187537018329411272911),(636,11142297321521979711530),(640,38690090731581227435180057),(642,139104932995244),(647,12618009843415447429145),(648,139104060407989),(649,9187564045424532250829),(650,9335142501614574313625),(651,75263491412736369298186390),(655,136903761952921),(657,27717009470),(658,12322888959833724805134),(659,37783101309046415067316241),(660,38690090862199910749888537),(661,28992077886),(662,28186771518),(663,27918336062),(665,9003105606939358675099),(672,990912328102002771),(682,1837521980522823709),(686,119857236893723),(692,76473524293742385409155241),(694,12987016787981905428497),(695,121510733349021),(696,28723642430),(698,9187564039927443488925),(702,28455206974),(704,1135009373095297180),(705,563013731606028350),(706,111834272426527463511351346),(707,12987016787981905813536),(709,15827788350986566361114),(710,38689574240771459292643390),(712,13208332681418425950255),(713,132505379938511),(714,9298217479472999424154),(716,316949224343263281998092230681),(717,123624987840968476690931730),(718,4722884429266077171738),(719,7708172398800220013494626989596701),(720,16979992751),(721,1504253408134668358),(722,38689426653311919024750614),(734,1010267275124060900622499700743),(737,1053969871657287846),(739,4612172460518826835997),(749,8892380109248801398926),(752,12987070831177367224352),(754,2596433184796258276661797782233110),(762,76473708761182573151494313),(763,1139543212648169617),(764,6774587278111916776881606179225670),(766,136905372786861),(769,1121528813467541680),(772,792729753027199111),(773,74961998034796980729086112),(775,931007081019862647212843343928),(778,27717009467),(779,7708172342585058639872490431930394),(784,132506923425997),(794,76473708761182573487063239),(797,6125881982250684735367682497757198),(799,33853944816845430664527916),(800,37480722275694266527842348),(801,1139534415279685789),(804,8892344071655622312096),(806,4722803380417380991008),(812,9298239935891034996798),(814,6369444191570174390305752890138674),(818,111230473644551595707138096),(821,8966135553749245378714),(822,72846525437937515333279914),(825,9298276029017135185952),(831,38689869460746876463071270),(836,4722888963654916128830),(839,123153423212631),(848,1761394),(850,9335137998015013798062),(851,614091105900292572028834799814),(852,36272091640008665385730100),(853,76473708761179823164465352),(857,4464548965584940433470),(858,74962256289213461229142160),(859,136355885244596),(860,16443654365),(861,1824026575072108616),(868,38690090776630969282052128),(871,71032730812578761746538665),(874,70729023446995928368906400),(875,113648177664733993184927800),(879,24764219454),(884,4722803382616404246560),(885,563003285842886688),(888,8597218666330316988586),(889,91277847448039477437923375),(893,12987232991552560046177),(899,1135039063265132714),(902,4722929496601989447742),(904,576519580135342127),(905,563012083009585200),(909,1067469673812541582),(910,12987052816778656350240),(912,213856219643910),(913,8486466158039661658246),(914,1837537373954220104),(915,129207046324394),(916,218254266155014),(917,98967791927438),(918,91277847263391892178780174),(919,222652312666118),(920,224851335921670),(921,224853617901608),(922,8929066404872709161106),(923,38689205305889983759122461),(924,38689611206323248063561770),(925,4612122918174683807776),(926,3547451),(927,702631916721365034),(928,7708226811946787259666526789640240),(929,8670956116774760177821),(930,4722830383871055749134),(931,38689205305888334693007386),(933,74961702814824861019668632),(934,3481873),(935,3514641),(936,113809051148334),(938,576523978181894170),(939,3514649),(940,123709823844509),(941,1914089222441812010),(942,106390084321065885076029457),(943,3514653),(944,122115527869590047027462184),(947,1058466322915647623),(948,1085487920612253835),(949,216059672625224),(950,4612208498113751253054),(951,3481963),(952,17531343052985563827470346),(954,17531121683048928624328710),(955,1085484072322023622),(956,3187043),(957,3219787),(958,38689795660246588066226193),(961,73450914353572713774268550),(962,58491143595840572172175143684769849376),(963,3547439),(964,1035945575932190859),(965,218258695880776),(966,138554573168849),(967,4722911475605067776056),(968,1085491219147604166),(971,3547447),(972,8892389113150192607367),(980,4612122915973915475997),(981,9298240006267967332527),(982,222656742391880),(984,12766200854575686836250),(985,1013431426891325585),(986,2332704912893443004169322554933273),(987,15975961310911032279054),(988,224306009833544),(989,810744151469572235),(992,9298240006267967209642),(993,32039633624114613744893962),(994,316944992623171196288982704190),(995,4722803380417380966432),(996,76473450479738995382894798),(997,981870491076845706),(998,75264524651092974677385389),(999,3481935),(1000,76473450479738995181469876),(1001,62266173752290751940788358),(1002,38689574245281106435366974),(1003,130305953980587),(1006,16174686254),(1008,3514711),(1009,4722848400468722704410),(1011,623996742093032377856596467912),(1012,601709891565230457882338771079),(1013,8929210537655118545042),(1014,3514715),(1015,123157450194977),(1016,623996742093032377856596476104),(1018,132506251927705),(1021,614091105974079552172769075408),(1023,136904298537113),(1024,35063091929836598069747738),(1027,11745468558),(1028,139104395559032),(1029,3449191),(1030,1612416773058781282),(1034,1932092074401251350),(1035,8302025744398761451680),(1036,198465338834984),(1037,3416427),(1038,9187491973536373014685),(1039,1085495068377948360),(1042,1932092624492707862),(1043,130872714015390714592428087),(1045,3911169165215450349574),(1047,8302021239699354034383),(1049,74962403881174953736159346),(1050,9335169527061703041229),(1051,3481969),(1052,1053958323832209555),(1054,4722888963653842223154),(1055,1103514963975757970),(1056,93695994050526330417889302),(1058,1085497266461343889),(1059,76473450488742895968469198),(1060,123709823770769),(1061,1085496715363344544),(1063,1058466323049865370),(1064,16174710961),(1065,114363102060679),(1066,9335137963369055051801),(1067,102816082436129),(1069,4722848421910810181674),(1070,8486488679886492393677),(1072,563013732679901246),(1073,129205167022126),(1074,1089987120515678387),(1075,12416426137),(1076,1121520013012082833),(1077,1139534415615172753),(1078,139103321661585),(1079,12765583798203610259485),(1080,64684246648843011349078095),(1082,104581012674759272432328730),(1083,1837521980254511180),(1084,102816082559129),(1085,4612122911575868964893),(1086,8117553796211801292946),(1091,68727597850716),(1092,1135044011470176425),(1097,8486322025807008301102),(1098,8117553791813754781834),(1101,235303877877822),(1103,138555109908595),(1104,1058470171944542347),(1105,1058466322848489614),(1106,1013430876397346969),(1107,1013430876330262681),(1108,136905037275306),(1109,2596403474235204747070208190103569),(1110,16107962497),(1111,111230030490289986723242032),(1115,1121528813467689120),(1116,1139547610023583904),(1117,138553499271261),(1121,101166815117457),(1123,123707407589521),(1124,12618117929805699014681),(1125,12618009843414642122777),(1139,1499222),(1140,8671005660219421343883),(1141,8670987648569691291822),(1142,113813212414094),(1143,103367622153040725921095702),(1144,93696215411453014768295958),(1145,123709823770777),(1146,8302030243050049241230),(1147,8634125667475641458857),(1150,8486515704233438339277),(1156,96218610114713),(1160,1085494517682487497),(1170,8117553796212875042955),(1173,1139543211977072800),(1175,1013431426757615773),(1213,1013431426891784399),(1214,100949475365906288218857546),(1216,113813011112078),(1217,968358042658816138),(1223,783720353071489158),(1224,136349643186265),(1225,8929237562002467578061),(1228,1013430327178813600),(1229,13577312604388730871887),(1232,13872496542763753201752),(1240,14020088509751603503133),(1241,128657693171867),(1243,131951059804241),(1245,3481959),(1248,1058466873409683663),(1252,977397681265098894),(1253,1085491220020134095),(1255,569517102945257209550647640198),(1261,13355924648408021327914),(1262,12765583798204147130397),(1263,11142671185715952746510),(1264,1094477525801844870),(1275,12416549017),(1277,1085491219751624864),(1279,1286268),(1280,3514721),(1281,132503500562592),(1282,1085491219751575712),(1283,3514703),(1284,7505115550093248009750285254524978),(1285,3449143),(1288,76473708765680674817704089),(1291,1013430876934668495),(1293,1139534415280070816),(1294,1040449725382910154),(1295,139103322103961),(1297,1139531116141191322),(1299,3481903),(1301,3449175),(1302,8634058125577939419334),(1305,12148146336),(1307,13577348635934797389872),(1309,139103053766856),(1310,9150593984536427307062),(1311,2892119),(1312,3416445),(1313,4427475311459307946008),(1315,98967926202540),(1320,1121528813467697312),(1321,842269349062525062),(1326,2176963526167573512214),(1329,1139534415481421978),(1331,10805313552),(1333,3416411),(1337,16644833409),(1338,136355549806721),(1339,1499250),(1340,8154433759264942268552),(1345,13208949687213974143014),(1346,1094495120404332698),(1347,128650578813027),(1350,13651153631026661179442),(1351,9335137971074227364009),(1352,9150670557827942449320),(1355,9298172442926029996188),(1363,972895730300797011),(1364,3449203),(1369,9298244509318241452204),(1370,76171219020309195453202601),(1371,9298244509318241714380),(1372,623996742093032377854448730280),(1373,1040449725315760270),(1374,131957099831405),(1375,34758904975928346160709654),(1378,113809252556943),(1381,17833685210871661313736710),(1385,123709890977992),(1386,968388282987135177),(1389,108203104088588605979025455),(1391,128654538793098),(1392,8633918497494601515146),(1396,1918659564040838266886),(1397,32340684347767820887670790),(1398,138550948733084),(1400,129207784136843),(1401,765690008891220007),(1404,1058466322848465038),(1406,129207784038539),(1408,123709622509772),(1414,65288783458239154064924822),(1415,2176968032516785356826),(1416,1139544862318485724),(1417,132506722099345),(1418,139100570198161),(1419,1139531116342493384),(1420,2040035),(1422,136904298930380),(1425,132506252378321),(1426,123709555318944),(1428,12349448352),(1429,123709823721632),(1432,101716906573991),(1433,1058466322915647686),(1434,120410617782426),(1435,123709823754385),(1438,114852565094406983399596124),(1439,4612122917624525439038),(1441,1859799),(1444,108202698242195238399959087),(1446,1135037413930541228),(1447,132506990739625),(1448,13356005721448725102666),(1450,9298244509318241820880),(1451,88518270001231),(1452,32947139645564275264667654),(1454,16711622828),(1455,101166412464273),(1458,8670987639222433071242),(1463,76171182131347190535807180),(1465,1121520017106231513),(1471,11812470841),(1473,8486466158589753508040),(1475,130307229155533),(1476,117581244339748101895807014),(1477,13208413754460270772294),(1479,8671005660219488985293),(1481,1058469622188753101),(1482,61147003124512628533347499552801423432),(1484,1121528814004240556),(1486,8707921672962785788108),(1489,1085497268139098280),(1490,123709354016928),(1491,8670983144970466771151),(1498,76171514199766513923891408),(1502,599233709255209296722970951818),(1509,9298240006267967611082),(1511,932341341543014539),(1512,1139543212648169648),(1514,76473450479738995181469900),(1519,37783101318056363772248104),(1520,124525262923408076350095440),(1521,8855265913380808163472),(1524,9335151511563212128460),(1526,120960977616923),(1530,1139534415280013472),(1532,1085497266998477000),(1533,1711506404987002972),(1534,132506990485703),(1535,132506990485680),(1536,132506722107537),(1540,16174686365),(1541,132503500464281),(1542,1630361895557636173),(1546,8929215044004330766538),(1547,8929282601297611768013),(1551,1085491220020125856),(1552,9298244509318174744777),(1555,1414189110826254383),(1560,2039894),(1561,136895707947033),(1564,120960977551443),(1565,1085496717980852429),(1567,136901010129049),(1570,1612416766616059942),(1571,2877773149089082458118),(1572,132502963167313),(1573,132502963200081),(1574,130306826453197),(1575,1376413),(1577,12416548984),(1578,623994928667413969166757707983),(1580,8486479672687237652682),(1581,1058466323519676623),(1583,1085491219214500000),(1584,986399382491603098),(1585,13651153627726985224245),(1588,1040445877025063113),(1589,1711436585998639196),(1590,16979951784),(1591,2072744),(1592,13208413748962376736809),(1596,121510599155912),(1597,1094495119531794579),(1598,132503232192687),(1599,9298244509318241714379),(1603,5111781311226121239401238533570702),(1604,132506990731433),(1605,5111781311226121239404537135620296),(1606,936862535235526801),(1608,9335169527061703000269),(1611,9335151511563212128465),(1612,1067467474789310662),(1613,15975961310911032246286),(1614,936862535436583047),(1615,12080971933),(1617,12322934001327489499150),(1632,1532072),(1635,37783396502006285545832488),(1639,1058448728716075162),(1641,123709890822301),(1642,102816485294234),(1646,932356186829086859),(1647,981904030141407378),(1648,8486322025257252274310),(1649,896312544523829383),(1656,614086269680446730454357508248),(1658,11342651537),(1659,932341891634348177),(1660,109413622153383),(1661,1049465169229701254),(1662,123709823328401),(1663,132506990543021),(1665,932341891634348167),(1666,132506990543023),(1667,85771571437601),(1671,113811198722191),(1675,9150670557827942441133),(1677,15975159617400802197518),(1678,3288653839),(1679,579425458483194356600140841094),(1681,1711436585663078508),(1682,8929066404873044705419),(1687,986402131404865678),(1688,1058470171944542378),(1689,1666447868322136114),(1691,108202661326189092844003375),(1693,129204025663563),(1702,9335146996416699236506),(1703,9298244509316563935374),(1704,8302030247448095752349),(1707,9187491979584358441120),(1709,1049465171377447046),(1711,1035947225669755014),(1712,15717511525130361974661126),(1715,1121528814205788361),(1716,129207784546474),(1717,79170139185167),(1718,113259361722383),(1725,96768768655499),(1726,133055739748507),(1727,83568722632727),(1730,933990),(1732,130870499870139428324483097),(1733,995415378779332754),(1737,111225640025575111036100625),(1739,1085495068646342832),(1741,1139543212648366256),(1742,8855450582408893153424),(1743,8634062630277010899082),(1746,71032730812578761746538634),(1747,1058470170803527855),(1753,1135028616763613340),(1754,111829881506892948957519927),(1755,136901010202784),(1758,835670),(1760,623994626140594960057253593254),(1761,123152886276113),(1762,1135039612953886896),(1763,1139543212648267957),(1764,38689574240771459292577806),(1766,1892438),(1767,127001713975385),(1769,1099002567986659442),(1770,1085491220020134100),(1771,1824007880823758854),(1774,1121528813870252141),(1775,75263897389748968135819408),(1776,990912328639144093),(1777,13355929156955920621615),(1779,1058466322915647630),(1781,8670983144970064019631),(1782,936862535503962257),(1788,1711436585461702748),(1792,4908922546521090517159659511070923),(1793,111834936590322284357967927),(1794,1117015867252736089),(1800,1085491219280551951),(1801,1892466),(1802,128104850071694),(1804,9298280541963685331113),(1806,16913268865),(1807,1013428127618662560),(1808,65288783476248604570755208),(1810,100949106403997718168330257),(1814,102816485367922),(1817,13208386729564038815782),(1818,1058466322848104590),(1821,8744810635517526139046),(1831,132503500431505),(1833,1139543212648358057),(1835,117654254460953),(1837,117657945514073),(1845,132503500464273),(1848,76473450479738993033724076),(1860,1135039612953878697),(1861,101166412406929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2540e28a8f14e9 0x23340218369011e 0xd1c1a783530032 0x23e34688e08087) (w 0x17045ea809910f9 0x103c0b686b71c2a 0x19146cd8e530202 0xd1c1aa85f51622)) (q (w 0xd3c1a98043038a 0xb7c00c88cd14e6 0x2d409a8184812b 0x37ac6b084250aba) (w 0x13c44e780c90b56 0xc040ea8d031a1e 0x2a40ee82f711a6 0x236c46f81e71132))) (q (q (w 0xd542c787ff14ce 0x1afc5ae828f03de 0x1d7c3d287cf0e9a 0xcb43d387a31416) (w 0x2384159826f0422 0x7146db81990d7a 0x6446683530086 0x235403a834f0e1e)) (q (w 0x22b400180950d82 0x377a021c095051e 0x35a438286f5163a 0x10c13682031152) (w 0xd3c0e28db706aa 0x64466835316ba 0xd1c46880951632 0xd544598003119e)))) (q (q (q (w 0x233446388ac8087 0x1ffc0f340b58032 0x32600186c1115a 0x324468870f157d) (w 0x9cc0e382710422 0x238405a83470086 0xd4c0e28b5d0d7a 0xa3c1a78019119a)) (q (w 0x168400188cf012a 0x2332021c019119a 0xd4c00c8095948e 0x157452e40b5869e) (w 0x1c2c71d8403038e 0xd5400c88cd17d2 0xacc05a8043068e 0x200446b40e591c2))) (q (q (w 0x3802093c3550aba 0x16ac0938c15142e 0x39434c86b10dda 0x72c36080c911aa) (w 0xd1c35e88f711c2 0x36dc190828f0086 0x6446680b518de 0x233404c82708193)) (q (w 0x2b416f40e58032 0x2411d80e511ee 0x324021834706a6 0x2d400c88cd118e) (w 0x2f3c176800a81cb 0x64466823704de 0x49e021834706a6 0x234c09f84f308d5))))) (q (q (q (q (w 0x2374471889911ae 0x365c21285a70082 0x62c02186f10cf2 0xda400188d505be) (w 0x3243628467016a 0x1002094c019119a 0x157419887a70fc2 0x19e46cb85a70082)) (q (w 0xb7c09488f70422 0xc46a81e7024e 0x324021834706aa 0xda40c584670d8a) (w 0x39405a8019119a 0x31bc1a3801b0d8e 0x10600c88cd0192 0x6446683470409))) (q (q (w 0x32416f40e58086 0x15741538a5c824f 0x38ec4238697038e 0x19d40f385a70e0a) (w 0x23dc36380ad0cf2 0x1040728369024e 0xd5400186c50b7e 0x31bc0cf8043068e)) (q (w 0x10605a8019119a 0xe5436880fb09c5 0xbb40ed855d14ba 0x169c71d8847038e) (w 0x19e433a84570b52 0x233400188f7015a 0xd1c1aa83530032 0x2d40648c6f0086)))) (q (q (q (w 0xb7c02088e10566 0x6c1b440e58192 0x324637834701ca 0x6e05a8019119a) (w 0x11fc2ae8855161d 0x71c0ed86d11132 0x23dc33a8d971c76 0x2384159801b05be)) (q (w 0x324637819f0082 0xd4c00c88cd0006 0x2d4021834706aa 0x2fa020ca730037) (w 0xc46780410036 0xd8400dc34711a2 0x233414a810a8083 0x42a021c01b0032))) (q (q (w 0x17f425a40b58036 0xc1b4814316ba 0x233405a80430082 0x7b470e40438032) (w 0x6c05a8043017f 0x9245ae40438082 0xa54021804106d2 0x2d405f8019119a)) (q (w 0x51200cc0410036 0x1be4344401b886a 0x15f43b786190faa 0x10600c83c700d6) (w 0xe043c583a30b19 0x216c11087750ee6 0x64296880b078e 0x33540fe872a8087)))))) (q (q (q (q (q (w 0xb1447040b5845e 0x3266d98088817f 0x834308820b02ad 0x42e0448cfc81cb) (w 0x44a093cccf1199 0x4a62c7819d084e 0x4be00c86df0cd1 0x64238869b0d11)) (q (w 0x153c31c870c826b 0x15bc49241458032 0x1fc135416d87b6 0x1abc470417d86f2) (w 0x6164f088e08307 0x23820c5c69111c1 0x19f416541918d26 0x75633e8490832b))) (q (q (w 0xf7a0ecc01907b9 0x1ab447041db8032 0x7be00c86e483db 0x23820fec0190dcd) (w 0x19f424742038902 0x83e33e8492841b 0x2382110c48911c1 0x64333422f8d2a)) (q (w 0x96e00c86628493 0x1bf212ec0190e01 0x6422142658032 0x9c600c848284d7) (w 0x1b4213ac0190dfd 0x6433442bd8cfa 0xb1e54288e0858b 0x1702164c67d107d)))) (q (q (q (w 0x6426742cb8cfa 0xb7e00c84e885b3 0x7a2173c0190a01 0x6429141e98cfa) (w 0xbe600c852a85db 0x14ba182c0190a59 0x642b843138032 0xc7600c857c862b)) (q (w 0x30521acc0190b3d 0x31ec470435d8cfa 0xde633e8c1686c3 0x32421c4c0190c29) (w 0x19f462a438d8cfa 0xe5600c864c871f 0x1cd21d1cd4d11c1 0x19f469243bd8cfa))) (q (q (w 0xf7e33e86b887bb 0x23821f0c67d1af9 0x646e443ed8a66 0x100600c867e87e3) (w 0x1ba2201c0190d11 0x19f40e544438032 0x11ae33e8a108397 0x1c42240c0190c2d)) (q (w 0x19f44c944838032 0x122600c8736890b 0x1d121e7c019079d 0x643a3448f8032) (w 0x124e00c87548923 0x1df221bc019086d 0x643c244998032 0x132633e8a08895f))))) (q (q (q (q (w 0x52a267c0190f1d 0x641c9414b8032 0x43600c810c8727 0x122a274c67d1069) (w 0x19f45de448b8032 0xf0600c83c089e3 0x179227bc0190b39 0x642d244ff8032)) (q (w 0x148600c885a8a03 0x21d2291c0190e71 0x643e3452b8cfa 0x14be00c87c48a5b) (w 0x49218cc0190631 0x6445741258032 0x151e00c86648a67 0x14520d2c67d0349))) (q (q (w 0x6441e45158cfa 0x15be33588e08a9f 0x3d22b8c67d0fd5 0x19f411140f58032) (w 0x103e20788e08447 0x2722b9c01910e1 0x643f1409d8032 0x162600c86d68afb)) (q (w 0x1662294c0190a51 0x19f41af458d8032 0x600c800086bf 0x1cfa214c67d0851) (w 0x6425f45998032 0x15a62b488e0897f 0x183a1c2c0190709 0x1e0c470459d8032)))) (q (q (q (w 0x168633e88648b3f 0x682075c0eb11c1 0x1fa447041a18032 0x169e00c86c88b4b) (w 0x1d02157c019055d 0x641ab45a98032 0x6600c88aa86af 0x7522e0c7b319f9)) (q (w 0x16dc4ed41d59b3a 0x17560df8ab48ba7 0x1ac2a8858b0629 0x154424083308b17) (w 0x16dc3ad433182c6 0x1ac2914481863a 0x177603583148a47 0x237c46c89b70491))) (q (q (w 0x23745438de28bcb 0x17a471945fd91b6 0x100e03584028bff 0x246448b8adb11f1) (w 0x181e15982de8c03 0x122a2bec2b30af9 0x18b4132448b82c6 0x1b62ad806c84cb)) (q (w 0xd7629c84a306b9 0x53229cca2b0609 0x205c3ac414d93ee 0x111c70f460f835e) (w 0x6bc3078cd30af2 0x183e36581e6888f 0x7aa308cd510b59 0x334a0f5c1af103a))))))) (q (q (q (q (q (q (w 0x152422146158a36 0x185e37c84428a93 0x235230fc1590925 0x89425a46398d42) (w 0x18f412e464b837e 0xf0e1e18d9a8c7b 0x11541b9803d018d 0xffc33b40c78546)) (q (w 0xda1ffc2a30c9e 0x12cc4fb8157069e 0xf403940378956 0xdc22a8373018e) (w 0xffc15188d9033a 0xd541a98199074e 0x1ed409d84b0806f 0xd1c4688163020a))) (q (q (w 0x22cc22c8e1f11aa 0xd7c44c88d705f6 0x15140cc85650aee 0xf600188cf06aa) (w 0xf4039c19d11b1 0x664068403d86aa 0x21ac01e40c7874e 0xacc32e403d818e)) (q (w 0x34651f871c818f 0x38840cb81410089 0x17411381c501e2 0x4ee238854e808b) (w 0xc4a0a0c5510941 0x102a0b1cdf91482 0x18bc24043ff877e 0x12ae1df8b3e8943)))) (q (q (q (w 0x1302258c2a505f5 0x238c27684b38a72 0x159c453453991aa 0x193e40a83148c9b) (w 0x6ce22681b30b65 0x474429897b11e5 0x113600180dd0242 0x233c46e8af31c65)) (q (w 0x19c46818adf11b6 0x202c19186f50bce 0xa4002806b060a 0x2be4164811d0a3e) (w 0x214c106836f08ca 0xac01188ed089a 0x194600180dd0242 0x2b8411c81c30329))) (q (q (w 0x6c40ab4195877a 0x113c0e4860d064a 0xb241b784a90ca2 0x147c429801d041a) (w 0xac01188ed023a 0x62400180dd0242 0x13b406884c0803b 0x12ca068c96b12a6)) (q (w 0x3ec03588e30d1e 0x7422688d508ce 0x113c5f48658803b 0x70e2f3842500d6) (w 0x28f4081821b03c9 0xbe43f0873d0982 0x176c4668195062a 0x1ac06881c308ca))))) (q (q (q (q (w 0xecc35f842511aa 0x1c41d340d19c26 0x3440cc80e5089e 0x83416484a30952) (w 0x170c35f8e130766 0x23b429b8531003a 0x119c07d88530846 0x2be40148005023a)) (q (w 0x37409080230056 0x196200ec44d0006 0x237443f88df1b86 0x4746c588f28053) (w 0x1c600180dd003a 0x484038846510a5 0x12341b8836f0006 0x108a038c0dd003a))) (q (q (w 0x8c015800507ca 0x1ac255842281a3 0x2c4446c88d711ca 0x119c03889cb01a2) (w 0xc09080230056 0x129c1b88d8b19be 0x8e06e801d091a 0x3ec46c81890a71)) (q (w 0x6cc107846700d6 0x740118cdf1b16 0x137c00180dd023a 0x8e043848e803b) (w 0x1d40498ac5119a 0x5fc025841c8057 0xf6c697404b88fe 0x255414086f280e3)))) (q (q (q (w 0x254c4458951122a 0xbe422187871202 0x3041008c4e81a3 0x1740d382931af6) (w 0x174150804480bb 0x3384032822713ee 0x69c00280030d96 0x2722022c093088e)) (q (w 0x11202ec4d90a0e 0x3384034898102da 0xc049805d0d96 0x2102022c01d000a) (w 0x236c46788d103a2 0x313a02ec3051416 0x174350406999ea 0x11446680fb068a))) (q (q (w 0x484365806b0232 0x482022c003000a 0x376001800509b6 0x5240d3820706d1) (w 0x313c00180050232 0x394433815681cb 0xc0028119034e 0x69c59440dd81ba)) (q (w 0x8e01188da81cb 0x23346b688cf0d96 0x69c09082a10006 0xc0028119008a) (w 0x51c6278e8b189e 0xc002811901ba 0x37624788da808b 0x69c081c31f1405)))))) (q (q (q (q (q (w 0x464022811d989e 0x1164c18003000a 0x46654886471571 0x1b04001834d064d) (w 0x17543238b4e828f 0x327a0a4c20b053e 0xe340a481470636 0x321a0a3c6c10d42)) (q (w 0x1d46b68621088a 0x374467415786da 0xd4408c40dd8006 0x39ac0ab80dc82db) (w 0x1b2c360816d04ee 0x1b04365816d0fba 0x55e61d820881bb 0x23620b6c4610fcd))) (q (q (w 0x5b60b6853f095e 0x11145fc862d0bf9 0x202c40d860102da 0xc5418283131402) (w 0x2acc47b85e7119a 0x6341a2806b02ae 0x6fc14f83690332 0x39ac60580dd0382)) (q (w 0x1a845a1838d028e 0xdb400186cb0d82 0x93c5cc8c7e81bb 0xdb415e8b83051e) (w 0x51e222800306e2 0x5b622283fd0691 0x106c2ec82f30389 0x11140a383c902da)))) (q (q (q (w 0x6243558c8a828f 0x51c222836d1c26 0xe347448c9e828f 0x22240e2416d8d7e) (w 0x5b415e828f06a2 0x6443f41958006 0x381446988db11b2 0x39ac0cc81a703ce)) (q (w 0x235414f85d506d2 0x194c08c40198006 0xd5400c88511522 0x6540c44019828e) (w 0x5b470940198032 0x175c5d140198032 0x140446941199912 0x1ac70281e711b6))) (q (q (w 0x2a440a48369034e 0x55c58c811910a2 0x235400c86470c42 0x346a00cc3550006) (w 0x1ac1e782f902fa 0x3741a680188233 0x6460481868033 0x640d78b248033)) (q (w 0x37615984828033 0x1b520a3c10511e1 0x9dc2d441499466 0x36120abc2ff06d2) (w 0x232407384cf0b96 0x22640f38309028e 0x1f8417c879705ca 0xc62073c06b062a))))) (q (q (q (q (w 0x2f420b6c8d9074e 0x26dc2a28dc718fa 0x7640ed88e5084a 0x13fa0bec4ed08be) (w 0x61e44c88d503ce 0x169c0cac18911c5 0x6ce46a88d9136e 0x1b4c46a81b901cd)) (q (w 0x7061a682ac81cf 0x30fa01dc03b11a1 0x115433b41c38362 0x1a2c1ba8aa68393) (w 0x159c2d941db8b9e 0xf64069876683cb 0x133444c40d396de 0x6fe0df82288403))) (q (q (w 0x7ba0d9c06b0365 0x81e2f785cf073a 0x371a104c06b0609 0x1f5c0f4420f8f92) (w 0x89e712887e83d3 0x238a114c4ed0e39 0x76211cc06b0b4e 0x83c3e841d989de)) (q (w 0x1ac0e88146841f 0x184430a88a6828f 0x15dc2d741a98352 0x1ac131424f9c3e) (w 0x986035826084c7 0xbd212fc06b04bd 0x1ac17842c980d6 0xbc603582f685cb)))) (q (q (q (w 0x134a16cc06b05b1 0x1ac16f42f380d6 0xb9e03582e685bf 0xbe2176c06b05d9) (w 0x1ac18942f580d6 0xbe6035831c85ef 0xfc2182c06b0729 0x1ac200431380d6)) (q (w 0xc760358442862b 0xb52192c06b0a4d 0x1ac39d42d580d6 0xd3603585828693) (w 0x10da1a8c06b0921 0x1ac0cd436d80d6 0xdc6035876c8337 0x133a1c6c06b0931))) (q (q (w 0x1ac3d4439580d6 0xb6035802c8767 0x1aca1c9c06b0725 0x1ac31d43cf80d6) (w 0xff6035886087e3 0x226a200c06b0a41 0x1ac43d443780d6 0x1116035852e8887)) (q (w 0x153a092c06b0249 0x1ac07a444d80d6 0x1156035852881eb 0x1962158c06b0561) (w 0x1ac0d0446180d6 0x51603581448343 0x4ba157c06b055d 0x1ac021412f80d6)))))))) (q (q (q (q (q (q (q (w 0x4d603581348087 0x11ba232c06b0b4d 0x1ac014446f80d6 0x176035805c8053) (w 0x1282036c06b00d9 0x1ac327448380d6 0x12460358606891b 0x1522068c06b01a1)) (q (w 0x1ac245449980d6 0x58e03581628917 0x1cb2240c06b0901 0x1ac30b44a180d6) (w 0x1ae035813a8947 0x294209dc0030779 0x242464f44a78aea 0x2be00180ae8957))) (q (q (w 0x15c21c5c38b06cd 0xf6c00484b70f12 0x12be36688e714ee 0x347a259c4250e25) (w 0x27c5a18d2f1142 0x12bc1ed80051576 0x2e469744b78126 0x12dc3918cdd0bc6)) (q (w 0x24e1ed80050126 0x21fc46d8d9311c5 0xf6c29f40b991be 0x1f7c41b80b8896f) (w 0x233446c84ed07ae 0xa6433c43d791c6 0x55419189f707ae 0x23540cc80930226)))) (q (q (q (w 0x356c1ba84af0242 0x119c1d784171abe 0x22c00283970012 0x2ec17d429980e2) (w 0xa642a140bb8332 0xdbc1d780bb03ca 0xf6c20b83971abe 0x2409081990116)) (q (w 0x2ee03884af000a 0x12bc090886702a9 0x44c1d38009000a 0x4860cc80710116) (w 0xd9a01fc03f189d 0x77c01f81210762 0x22c0498113074e 0x33c201fc0bb00e2))) (q (q (w 0x65c3ac81eb0952 0xf6c32685670a76 0xfc0cc807100b6 0x25ec2b182a480b7) (w 0x16c17d80bb91e6 0xfe038808b007e 0x24c569897b0715 0xfc2b88e1280b7)) (q (w 0xda201fc3db0012 0x1e1c1e0827710ce 0x1b2c16588eb05ea 0x2408983a70276) (w 0x22c03a8093119a 0xb1c0cc807100c2 0x48625783db007e 0x159c4bd85630961))))) (q (q (q (q (w 0x14ec41785ae8277 0x66401f81210276 0xfe038808b07b6 0x1e44467802b11b5) (w 0x16c25783db0012 0x233a015c071096e 0x1d402d808b0046 0x12bc04988cd00e2)) (q (w 0x62c4504023896e 0xeb40118ab700b7 0x25ec569820d0056 0x12dc2b285630ac2) (w 0x2b541ed85430012 0xf6c25b8ad312f6 0x10941de80d08047 0x22c00487770836))) (q (q (w 0xb2c450847f00c2 0xb1c29f85450d96 0x1c401f802307b6 0x13742578093119a) (w 0x18604580868057 0xae1ed802b0a85 0xf0413b844900c1 0x233400282f50f0e)) (q (w 0xac03880750126 0x150c29f84a5095e 0x242b88e1307b6 0x1861a383db0056) (w 0x18b45da8bfd072d 0x26dc12e88e30eee 0xc7442f84ed084a 0x236447282ed0692)))) (q (q (q (w 0x1c4045800500c2 0xac46a8023007e 0x150c29f84a50a8a 0x150c2b8805b07b6) (w 0x261ed80090056 0x1941ed872711d1 0x2392011c00900be 0xae46c88b30886)) (q (w 0xfe46e838511a1 0x56404988cd0046 0xe9a011c00902ee 0x5c41ed876901d2) (w 0x8a02dc00900be 0x34cc58b40619c26 0x2aa445088e50b6a 0xacc10488dd087e))) (q (q (w 0x237c03088d10afa 0x24c46688cf00b6 0xf6c4c0817702b2 0x16e257800900be) (w 0x2362030c4e105ed 0x2c5c5d388e50b8e 0x1c6c030868b08ce 0x228431485b50c5a)) (q (w 0x23342be82b311ba 0x260403281590126 0x233c02d841f084a 0x22cc02f83db095e) (w 0x240bb88d102e2 0x2a004c0231c26 0x21da011c00900ee 0x41c261859b0b46)))))) (q (q (q (q (q (w 0x1774340882480b7 0xc24082845505be 0x18621488d480bf 0x371a032c07904dd) (w 0xf2c10f40718aca 0x19e4105832680f3 0x8a045c3691466 0xa5404540938ece)) (q (w 0x163c08e81128117 0x41615d88cc81a3 0x41e1be84110bb9 0x2392090c5c90d0d) (w 0xbcc4ff4171910e 0xc4678309033a 0x65e47189910d42 0x131a0cec3090729))) (q (q (w 0x237a0efc8df0336 0xe540cd85e71626 0x82e505820883cb 0xacc174812b05e1) (w 0x83646188cc8257 0x4a644c8129032d 0x65e109821915d1 0x182a10fc30905e5)) (q (w 0x207c63c829f143a 0x307c62f85090a16 0x66a137c44b13f6 0xf3445942998612) (w 0xa4c36080ae853f 0x2be0cc8857035a 0x114c22c8b0117e9 0x2be0cc80af049e)))) (q (q (q (w 0x1a84179812d0921 0x36dc1b488e305fe 0x27fc62788d1051a 0x66405782fb068a) (w 0x236444c8003119e 0x4a446c40af8252 0x22459b4129835a 0x222096c5091602)) (q (w 0x4b609685ad059e 0x4a60cc812900e6 0xd141f8888707c5 0x1b043c3878d173a) (w 0x387c50288e505ea 0x1b2c2bd85670596 0x1a846698579125e 0x35b400181990a8a))) (q (q (w 0x4a408982fb088e 0x77a057c0af119a 0x139428588e30612 0x44c05785ad183e) (w 0x233c0cc88990252 0x11427140af8006 0xea41da80ed03aa 0x111c3fa8cd30d42)) (q (w 0x14342d685670b62 0x1b040b888e2808b 0x14342d6803d0a8a 0x1a840cc80af008a) (w 0x2ba01ec199025a 0x1b4350406980d2 0x238c1a988e501db 0x2bc18f8323038a))))) (q (q (q (q (w 0x1a4459803d11b2 0x66414b83688227 0x2d7c0e241298226 0x44e08981290332) (w 0x4a67388e530595 0x236436080ed11c5 0x2c5447240ed807a 0x44c18d88b301da)) (q (w 0x1fbc034c069015e 0x219c1d340ed807a 0xe9c08e80ae8227 0xe9a0b8c03d00d2) (w 0x3940e240d181a2 0xf403483a701da 0x1b2c05c40e5815e 0x2334176883111b2))) (q (q (w 0x1b040b881990542 0x394057803d00d2 0xf403480af0226 0x1a61aa83a6807b) (w 0x2be46e846f11c9 0x124a05cc59d11bd 0x123c46640e58aba 0x15f446e40ed80ea)) (q (w 0xf92089c8cd11a2 0x9720b8c0670a6e 0x756663825b0b2e 0x10ec1e786f904b5) (w 0x213418381ef03aa 0xbb41ca8a411062 0xdaa0eac4ed05ee 0xc44521879b0c7a)))) (q (q (q (w 0x77c169827483bf 0xc14624839483bf 0x23dc125823683df 0xc240f742378de2) (w 0x4400983148497 0x7dc0f9825e8023 0x89611288cc83ef 0xbc212fc8071199)) (q (w 0x37e0e88d3701be 0x235a05ac0b51199 0x151416c429781ce 0xb1e51582088543) (w 0x6fa18dc40916a1 0x23320dfc003050e 0x13b4375431f9b4e 0xa2e145864a8693))) (q (q (w 0x1021b3c43b0609 0x235c47288dd08e2 0xdb2020c8d5150e 0x17a40ea436b89da) (w 0xdbe1fd8a2c86db 0x2252170c91105c1 0x159450d853f031a 0x31a20c6c00907b2)) (q (w 0xbc21c2cad312f6 0x325c07f438b8656 0x6962b281d7034a 0x2e52075c0eb01fd) (w 0x3fe41884f509f6 0x85e10b82430c35 0xe9e1f4863104b5 0x10821d4c5f5081d))))))) (q (q (q (q (q (q (w 0x109404943af8b26 0xec618c82290a8a 0x112c6a787e701d1 0xb407f82d48783) (w 0x8fc1e840ff85da 0x1dec3b5839d074a 0x2fa4626870a85ab 0x1a1c345869908ce)) (q (w 0x16b41678ad2873b 0xe144e043cb836e 0x9460da8250879f 0xf464cc8ad31aad) (w 0xa4c14387ef0389 0xa1e0cc8369051a 0xbd43c3819704c1 0x95e12b832c832f))) (q (q (w 0xa361e58b730959 0xf5e2d78b2b08c5 0xe601c81930181 0x82450582c105e1) (w 0x85a060c2f50e7a 0x326451641938b76 0x2b2a10bc44f108a 0x338213fc27f04f6)) (q (w 0xd9a160c42319c6 0xe2c0a5436789f6 0xdb446a438b83a2 0x16941cb436d807a) (w 0xe5e4518af906e6 0x18940c68b8716dd 0xa5405643db87b2 0xeac16783ad012e)))) (q (q (q (w 0x2ccc049856315a6 0x112c00487991bce 0x9dc07688f4859f 0x7ac62f85af0116) (w 0x22e2258003035e 0x317a1d6c6a103cd 0xeaa1f1c45d0546 0x13121f4c99911fa)) (q (w 0xf5c27283f91872 0x2d521f8c5ad0b5e 0x75c2d7874b076e 0x9441378999116e) (w 0x106462c43b78896 0x27ec2d7836f11ea 0x2d921b7c44b04de 0x2b1404882210596))) (q (q (w 0x241ec884f1c6a 0x109c1aa867287f3 0x197c12e43fb8576 0xd544ff88bb0002) (w 0xbb442f8003091e 0x311a204c8db0aba 0x22ec12e400f801e 0x21142fb862d11ca)) (q (w 0x9dc46f840f889e 0x2334007848f0812 0x157446b816707f6 0x101406588d111b6) (w 0x102604d82ed10be 0x9ec13f87330b79 0xacc19584f903ee 0x74416482f105a2))))) (q (q (q (q (w 0xfec0b388cd0716 0x234446d88d711be 0x202c17a87970f0e 0xa8c20741f78412) (w 0x184c176885f03ee 0x23441fc855d0812 0x16d447541f782b2 0x38d423380910d16)) (q (w 0x20ac6da427b909e 0x9fe2e28dcd0212 0x21434382d3032d 0x1ca440287490b72) (w 0x7cc0e782570e62 0x233413f81dd05e2 0x15740b2816707f6 0x384c159827b11ae))) (q (q (w 0x1e5c30981f70b8a 0x82455482f50e7a 0x564202809b11a2 0xa4c40382ea810b) (w 0x32c00741978122 0x2dfc164400f809e 0x1bcc0a58277001e 0x13e466821b03a2)) (q (w 0x26c4688009032e 0x32e46d88dd080a 0x32c2ae83fb009d 0xbd43cb878711b6) (w 0x2374202809b11a2 0xbbc613404f810a 0x1e1c202800f0942 0x95a007c2f50e7a)))) (q (q (q (w 0x384a065c2f50e7a 0x1cf461341f38566 0x95e101853c83ef 0x65c46681f303ed) (w 0x237446882f50012 0x233400788dc83e7 0xacc4018192801f 0x73c0658dd71596)) (q (w 0x1e1c4ef84a103e2 0x59c17b881b05ea 0xe8435440cb919a 0x97436e849d07e6) (w 0x22ec2f08499069a 0xacc154835513fe 0x311c0e782f10592 0xfec466800f0196))) (q (q (w 0x235c2ae816502ce 0x237402785c503e6 0x1e5c2ee8a01010a 0x2344176885f05ea) (w 0x3e46c84050136 0x83457c81ff19f1 0x954048829319ee 0x151418e404f8006)) (q (w 0x2ccc562842500ee 0x177c46d407795f2 0x233447585b50b22 0x2161ba82091016) (w 0x13e46c8077009e 0xa241068a331661 0x954048829304e6 0x23545a18b648197)))))) (q (q (q (q (q (w 0xb6421284bd03c6 0x27742a58489077e 0x1fb41aa88b310de 0x64e06588d10bba) (w 0x1f0c23d821909ed 0xe8425e8497019a 0x402385e10726 0xc0c988e51176)) (q (w 0x177450087ed080a 0x23641a888d10c26 0x2334007804f11ae 0x2a0c47141938196) (w 0x106c0c485f706ea 0x21bc24483bf084a 0x17743f683551166 0x52a0e7c2091016))) (q (q (w 0x107c3e180750432 0x10941d083bf092e 0x402385e10726 0xacc0e788e51176) (w 0x236c0e8819305e2 0x28043f684050006 0x184c17a87970bba 0x235c46c835111a2)) (q (w 0x32c466800f009e 0x13c2498e12809f 0x1eea027c00f11a2 0x2440cb820505ba) (w 0xfc0c9c8cd041a 0x35fa007c04f001e 0x235431080c1029a 0x121c06b82950566)))) (q (q (q (w 0x91c00580970442 0xc7421289b70ece 0x38d429f801d0a8a 0xf644688009109e) (w 0x23541d8816a803b 0x84431582cb0d96 0x23442ee8a0109ee 0xec40ca403f87b2)) (q (w 0x2804027c6a111aa 0xfc02740978bba 0x1774500801d02b2 0x109468289b6803b) (w 0x151430c831d0c5a 0x119c2a1853d077e 0x206c1048aa90d16 0x4dc636404f85ee))) (q (q (w 0x8ec0278a8711b6 0xacc00488cd06a6 0xbd439e8c2711a2 0x13e46882b302b2) (w 0x237c31684251a09 0x15145a88619063a 0x206c2a1853d077e 0x16dc345846705ee)) (q (w 0x23941048aa911b6 0xaec44c40c1919a 0xf1403681bb1166 0x1afc06bc8e511c6) (w 0xbb442688cd0182 0x234415988dd11b2 0x1cf4159804f184e 0x237446c88d105ea))))) (q (q (q (q (w 0x424398404f82b2 0x1554092815f02b6 0xd5418c84ed1166 0x1a840c488d511c6) (w 0x56446885dd1402 0xd4c23288088183 0x1a8404380a711aa 0x21fc46d86f30296)) (q (w 0x384c0a6c8d10436 0xe8c1cc80c082b7 0x2ada060c1591446 0x26dc42e8295046e) (w 0x23544718465084a 0x233470986a10312 0x13ac392415f8006 0x2354399831d060a))) (q (q (w 0x1a8413c827d014e 0x1e1c46d86f30296 0x1cf4468821b06b6 0xc646e6419785ea) (w 0x65a0e7c5dd1402 0x78e472815f1c26 0x237443f804f0182 0x13e00788d9003a)) (q (w 0x109414a82370cf1 0xdac23288df0183 0x62446d88d511c6 0xc4668e130d42) (w 0x1e1c37b815b03e3 0x13c24981e305ea 0x236443f801d11ba 0x39200ec00f11a2)))) (q (q (q (w 0x56e468804f86aa 0x109414a8a3302dd 0x35c3ae849911be 0x2804466815b11ca) (w 0x235c176884d0bba 0xd54459415b90fe 0x7ce4db848903c7 0x7cc1a9812918dd)) (q (w 0x95446b88d911a2 0x21441dd86788253 0x54407980f106e6 0xbfc099889902aa) (w 0x1740e880fb05d2 0x1394468800311b6 0x3c60e7816a80bb 0x1094459801900ba))) (q (q (w 0x12641ac88df09ca 0x239445d875d0bc2 0x28043f6815b0252 0xbd439e87970bba) (w 0x236446882ed10be 0x3c43f801d11ae 0x22cc51984aa8033 0x238c0be829501ce)) (q (w 0x1a840c488d50366 0x3ce46b88d9119a 0x16d42e885e70785 0x82440581f30d4a) (w 0x236c0e8825511a2 0x2e2421e41299c26 0x202c1a684f50db2 0x177450085e10412))))))))) (q (q (q (q (q (q (q (q (w 0x4a44728001032a 0x384c46d80f303a2 0x280400186130032 0x7446b88d90bba) (w 0x178200cc00f10fe 0xd5447280d71866 0x236446682bb1132 0xabc2c840f391ae)) (q (w 0x236c2fe85b703a2 0xbdc40d82091016 0x309c07941298436 0x280415984930aba) (w 0x213417a873d0bba 0x3ce46e88d105da 0x6cc47180c108c9 0x1a84709818911aa))) (q (q (w 0x30646688d90006 0x52c46a80a708c9 0x86c46d86a10de6 0x78a0a8c8e311a2) (w 0x238c0a881cf0a96 0xbd43c381f3051e 0x54643f88d711a2 0x86c37980a70295)) (q (w 0x29c07888da814f 0x54447288bb0932 0x6446e80f30182 0x234446c88d710fe) (w 0x7400782f50f0e 0x237c3ae88e4801f 0x71200cc8d710fe 0xa541b48a33151e)))) (q (q (q (w 0x3c467401d8d4a 0xe94320400f8006 0xcb409782490482 0x238c5ae836904ee) (w 0x1cf437b835301fe 0xb418e849b05ea 0xaec3608e5a8183 0x23441c4884d01ae)) (q (w 0x22645868c4e81e3 0x3ec17f813306d2 0x23340e882f105d2 0x1e5c46882b301e2) (w 0x30401584e505ea 0xe24087802d1062 0x234c46d88df0566 0x30630988d111b2))) (q (q (w 0x10c42c3837d07d5 0x302079c4eb09ce 0xd4c00e40c1801e 0x22cc08e8898803b) (w 0x238c1e2806d0376 0x4be4728389109a 0xa5415182271199 0x4fc4658899187e)) (q (w 0x1f8409786c111aa 0x234c46d85dd140e 0xb2c00e88d111b2 0xa545ae8368803b) (w 0x740604133837e 0x11946e640c1801e 0x1afc00788e3021e 0x31ba0a8c8d90182))))) (q (q (q (q (w 0x4bc46841559ca6 0x3040a881550d7e 0x43c11c40c191b2 0x1afc0adc8d502a3) (w 0x1ac6e641b38d96 0x1cca035c2b30d36 0x266c3dc869f0c66 0x31c460686870936)) (q (w 0xb42c385e906ce 0x237c47182b3150e 0x280446888d311b6 0x202c17688310bba) (w 0xbdc40d82091552 0x30400788dd0377 0x13ac008847483c7 0x1a2c36088d50092))) (q (q (w 0x161c5438079181a 0x236c46f82b3005a 0x280450388d111a6 0x206c1048aa90bba) (w 0x23740f1807985ee 0x6ea0f1c0c1001e 0x78c46c407980f2 0x3c0ad86cb0377)) (q (w 0x56e46c81bb0d7e 0x23340a4c2950291 0x1bdc1a981290377 0x237446888d9025e) (w 0x37143e68b5c83c7 0xa3c001829506d2 0x7de61388cc83e7 0x78c46882b303e6)))) (q (q (q (w 0x78e46e82f50e7a 0xd4c39e814903ed 0x236409782b305ea 0x78c35f88dd11a2) (w 0xab2060c15b0182 0x13b42964149837e 0x43c46886a111aa 0x3c46c819502b7)) (q (w 0xbfc0f741958182 0x10cc43f82a31c9e 0x236400182d70ae6 0x238c46a84ed11c6) (w 0x236c0ca81890d42 0x3c46c88d31c26 0x40c636400f8182 0x234c47188db0ae6))) (q (q (w 0x233a060c28f0006 0xfa007c003001e 0xfe1ec853f02b2 0x21fc03b80910109) (w 0x151451d856d1146 0x23642ee8a01007e 0x22643658e5680ef 0x2f2c37d82d90596)) (q (w 0x177401f8a010a8a 0x1dc47283d911be 0x1de46f88d9001e 0x23540d886c11321) (w 0x152c24589b705b2 0x23441aa88b30912 0x16423687c2810b 0x277427b83510876)))))) (q (q (q (q (q (w 0x22cc199848910de 0x62048c5dd0fda 0x280404881ab010a 0x184c202800f0bba) (w 0x235c46f88d911a2 0x17a400b401980ee 0x235436588db150e 0x1344114849b0ab2)) (q (w 0x21fc4db88b30ada 0x280420281b1034e 0xd9c104880b0bba 0x66c6de407791be) (w 0x22644c8830905ce 0xacc46f88e300ee 0x2a1c46d407791a2 0x2fa434c86bf0d0e))) (q (q (w 0x15b42a2889507a6 0x237c0d881a710fe 0x82455485dd1402 0x323408940858012) (w 0xdd421289b702b2 0x13bc46581d9024a 0x226436088d503ce 0x23441598003010a)) (q (w 0x1dc2ee8a010fc2 0x216007801911b2 0x44c21283bf1bd9 0x22cc2ae848910de) (w 0x17743f688d10356 0x1b040c3409191ae 0x26dc24488b3034e 0xc04288d70122)))) (q (q (q (w 0x6446c807711a2 0x156c12e4077801e 0x1ccc18080c6810b 0x7e41418725119a) (w 0x13441d28277010e 0x21fc01485e50ada 0x226404288b30356 0x1dc4728abd0df6)) (q (w 0x1e5c39e883110be 0x177417a82ed1402 0x3c46888d911be 0x18bc04240198032) (w 0x54407f8dbc80ef 0x43c46988df11c6 0x1a2a048c6f70c26 0x17e440184bb0b72))) (q (q (w 0x235407984eb0f5a 0x12242ac80910d82 0x281c46881a71166 0x82455485dd1402) (w 0xb4087831d0936 0x24630988d311be 0x24444c8c331321 0x237c01688d10566)) (q (w 0x123c1c3409191a6 0x23340438d6b00fa 0x13f407887bd0bf2 0x226416a887f09de) (w 0x1bec24c85570356 0x184c04888e50056 0x2804503874f001e 0x126c17688310bba))))) (q (q (q (q (w 0x237c016810f063a 0xb600c88d311b2 0xb446e81b300f1 0x235a00cc01911b2) (w 0x234404b88b30912 0xb60d881a7136e 0x1ad403cc30903c9 0x238c4c8889911b6)) (q (w 0x3c01680031c26 0xb600c81890032 0x64016815b11c5 0xb646c80190312) (w 0x6437b836b0c71 0x1f646d88e311be 0x239401480770229 0xbb42f4885f00fa))) (q (q (w 0x3c46f88e311b6 0x64709802d11ba 0x18e200cc0190312 0x6446c402983b2) (w 0x10944c883048033 0xb614785f70362 0xacc165830d0c4d 0x23c58840778c8a)) (q (w 0x5b40be85450d4a 0xd5435088b311aa 0xb4500873d00ee 0x202446885dd05ea) (w 0xb600c800f06a6 0x71427682a11b8d 0xb43658e5311aa 0xb600c83531012)))) (q (q (q (w 0x22cc0158c4b0109 0x217c47282a30356 0x264410f407d85da 0x234a047c89911c6) (w 0x68446b8545007e 0x23c61986eb05b2 0x1f443f88e51132 0xfe0078019005a)) (q (w 0x234c6b386c102d1 0x10cc471862d01ca 0xac0368085084a 0x239401f81a71166) (w 0x1f443f82ed10be 0x3c00c88d1005a 0x109404988d2807f 0x80416b81a10a8a))) (q (q (w 0x177450089910ce6 0x1f443f81891132 0xfc0078019005a 0x233410984f8807f) (w 0x127413b82950c7e 0x10e431682750cee 0x156c1d984250742 0x69c459802b010a)) (q (w 0x184c32d88db007e 0x217c17a878711ca 0xb403e887f05da 0xfe007801911a2) (w 0xb447286bf011d 0x238a03ec03f1c26 0x1b404284251bba 0x1f40d388b30056))))))) (q (q (q (q (q (q (w 0xbb442f803f1c26 0x64007802d11ca 0x38cc36d82e8805b 0x1a1c14a8317038e) (w 0x4a454382b3119a 0xbd43cb88db11a2 0x1bdc1048aa91016 0x7c201fc3531012)) (q (w 0xbd43c3814d0dee 0x6401688dd007e 0x22644c8807880db 0xa3c404806d0362) (w 0x236c00c800f06a6 0x386418684b480db 0xacc466829501ae 0xbd439e800301ba))) (q (q (w 0x235a03cc2ed109a 0xac19880a702be 0x6c40d3887f1166 0x1fb446888dd001e) (w 0xbd439e87870bba 0x239401682ed10be 0x23940cb815e80fb 0x624339409190fe)) (q (w 0x234403c807d0122 0x236c036801911ba 0x18b4042407d805a 0xa8c0d588451166) (w 0x217c03688e500fa 0x1b600c800f05da 0x8e446a803f0d41 0x3c0d8887f0866)))) (q (q (q (w 0x1b4469802d11ba 0x300203ec019051e 0xe54212887f0bce 0x264418482d70342) (w 0xa3c404807d1132 0x1b4469801906a6 0x21fc219802a80fb 0x18e2048c1b1034e)) (q (w 0x6ac45983b309de 0x1e4014843310fe 0x1f447280911132 0x234446985dd1402) (w 0x1b446e8019001e 0x2bb425a4029805a 0x86c46682950006 0xf24636406d8422))) (q (q (w 0x373c16b842500fb 0x92a04bc809051e 0xa8c0d888991322 0xd4c04b8028814f) (w 0x1be46f140978032 0x23c2dd845502be 0x10f40d387791132 0x156c2a982d71166)) (q (w 0x73c6e7887f1176 0x237400788e3014e 0x206c04b88e50b8a 0x2344016802905ee) (w 0xb601486bf0032 0x29c4c881a110fd 0x24435f889911c6 0x25c007802d11a6))))) (q (q (q (q (w 0x7f2007c0190052 0xacc34d82e90242 0x3e00788d88033 0x286c44c84e50339) (w 0x190c19a4029943e 0xb6111851511ae 0x1a7c0e881cd00a9 0x4b42c482e90a66)) (q (w 0xb444c85730612 0x20c442687970e7a 0xc159838905ea 0xa4469861311a2) (w 0x238c46f88db0bd2 0x1561a78148805b 0x1a8446a801b119a 0x6e46d886d10fe))) (q (q (w 0xc048c6a10ae5 0xa4469802d0036 0x238c46f88db0bd2 0x22540fa88d28037) (w 0x15941ed82310b56 0x7442e688cd01ca 0x235407d82e903b6 0x1e5c4058aa909ca)) (q (w 0x66c17382df140e 0xacc2ee82f50412 0x236c2f488d10596 0xb6471830911be) (w 0x1a8446a84f30729 0xc2446d80978bd2 0x6d40d78899005a 0x6e47188df0036)))) (q (q (q (w 0x96c5f0863301b1 0x1a7c46a824f084a 0xe9c34385850d3a 0xacc0d281cd1716) (w 0x17a446885ff150e 0x202c176883111ba 0xbdc40d82091552 0x33c466402d91b6)) (q (w 0x234c436887f071a 0xb401488d30122 0xa600188db0bd2 0xacc0ee80fb03b5) (w 0x202c17a8797150e 0x235435082091552 0xc240cd84e50372 0x6c01481b51132))) (q (q (w 0x237c46d88e30bd2 0xc42d6401b91a2 0x13cc02f40298aca 0xc60d280ea805b) (w 0x235202fc01b001d 0x1ec45c802907e2 0x2444a40a78aca 0x35b424740c787b2)) (q (w 0xffc44a40cf810e 0x2c6446a8231027e 0x2d5c06788cd0d82 0x29c0d780c711a6) (w 0x1f84503807b0aca 0x29e46f88db0bba 0x1b04030805503cd 0x22e406788cd0312)))))) (q (q (q (q (q (w 0x15603d88db0006 0x1862ae84b90311 0x1f840538055035e 0x15646885dd05ee) (w 0x62454382b30739 0x182053c8d10aca 0x2344030c2f703d6 0x82455488db014e)) (q (w 0x111461840d780aa 0x235c06b88d3086a 0x237403d887f014e 0x82455488df11b6) (w 0x3c02f805580aa 0x2f7c1cc846280bf 0x348c1e583db054a 0x125c27288991726))) (q (q (w 0xc1c184830308ce 0xacc05c8a8d1342 0x239447182cb078a 0xbb442f884d11a2) (w 0x237c46d82091552 0x29e35083e880f7 0x6d444c8309012d 0x2a204bc8db014e)) (q (w 0x170443f85331a3a 0xc46a8573029e 0x237c46d88e30bd2 0x1ec04b86a111a6) (w 0x26ec3e7883711c6 0x237c46888e507ea 0x22640d6804480f7 0x6bc23e830911aa)))) (q (q (q (w 0x234414f83c50172 0xbb442688e311ca 0x2a5a022c2091552 0x6a44798089036a) (w 0x25e46b86a101ce 0x1940e082110b31 0x71c2da88cd037e 0x53c1858b49036a)) (q (w 0x234c35088d50ae6 0x1ec46b8045012e 0x238c1fa85e91376 0x234446f88db11ca) (w 0x17c00780458006 0x236c5438e0280cb 0x824554807b91a2 0xa0c1848034814f))) (q (q (w 0x21fc44c81e70372 0x15142af884911e6 0xb34459825d0222 0x17a411f8a37084a) (w 0x239447188dd157a 0x17743ab88df11b6 0x2354176885f1062 0x29e00180a70d42)) (q (w 0x184444c84e50531 0xcc445981af0352 0x239447188dd11ae 0x1fb446888df11b6) (w 0x217c17a873d0bba 0x15ca053c0a705da 0x21fc044812d0a36 0x2d5c21a85af0b62))))) (q (q (q (q (w 0x234c2f48461084a 0x237c46d88e311ba 0x29e05380a98006 0x19602f800f00ca) (w 0x16b404483b514f1 0x2e628e83230b62 0x35e1f4850b1331 0x35c06cc0e50311)) (q (w 0xc343e040d783d6 0x6fc0c48b190566 0xa34072c0cf119a 0x2d7404640eb91b6) (w 0x21a406788cd037e 0x239446d83591166 0x35c0c480eb11ae 0x239421b87ed11a2))) (q (q (w 0xbb442f82f50e7a 0x2c645e5408d91be 0x3940d783d9018e 0x2340d781b701b2) (w 0x234446d82f50e7a 0x151459583d0811b 0x22cc198825d11ae 0x79c01a40e583d6)) (q (w 0xf9c272850b093e 0xf5c2d683fd1166 0x36dc2a282ff189e 0x9dc1418df906d2) (w 0x237c001887f064a 0x46a01ac8d31132 0x21a4256828d0a8a 0x237405c80e5006a)))) (q (q (q (w 0x150201ac8e5157a 0x2d443458159077e 0x2aa454382b30926 0x237417b881b0412) (w 0x97446b85450312 0xd40d788b30662 0x236c47288dd157a 0x1fb43ab88d111be)) (q (w 0x217c17a873d0bba 0xf4201ac08d05da 0x192046c9990a32 0x17e007805f006a) (w 0x108413b829501d9 0x236c225863517a2 0xea430f8a6280cb 0x1c458881c50d6e))) (q (q (w 0x31ba038c3530aca 0x1c410782cb0752 0x3da032c8d100ca 0x71c0e888cd0fba) (w 0x22641d683090592 0x236c50f844b007e 0xbd43cb88dd11c6 0x302038c00300ca)) (q (w 0xfc46e40e58672 0x6d42b986a1007f 0x238c03888d301ca 0x194001835311b6) (w 0x15fa038c00f00be 0x16bc5c784730116 0x112c13789fb174a 0x22cc1e680968117)))))))) (q (q (q (q (q (q (w 0xb3c46b808b035e 0x236c468805f001e 0x25e03888e311ca 0x5240448c1f0ae5) (w 0xa5462f8a3308ae 0x2352072c8db0006 0x115c2928089183e 0x123c13b8c5f084a)) (q (w 0xf8c07288cd1ada 0x177450388d311b6 0xc2400c86a081cb 0x3940da88990ae6) (w 0x8243cb884d1552 0x25c46982f505da 0x234446d88e511c6 0x1c402f800f0006))) (q (q (w 0x25e1db836e8033 0x2adc0dc85e70729 0x235c350885d11aa 0x226445983090662) (w 0x112c04b81b5035e 0x17743f688e311a2 0xbd439e88dd11ca 0x2aa403d82ed10be)) (q (w 0x94404840eb8412 0x1fd404840ed8006 0x3b446b83311166 0x2aa403d80eb11a6) (w 0x8243f6873d10be 0x23742ee82f505da 0x234446d88e511c6 0x3c00c807b8006)))) (q (q (q (w 0x22200cc07100be 0x129c52888b7152e 0x234416780d880e3 0x2461478071035e) (w 0x180c249808917d9 0x37c46682950312 0x79c09f848d08ce 0x1e5c40586c111aa)) (q (w 0x234c17a820901b2 0x1c40da81af0122 0xa3c00188d111b6 0xacc036832c8123) (w 0x234417a873d11ba 0xa3c03881af0312 0x17c00c806d8122 0xb9c44c4019801e))) (q (q (w 0x238c014846b11aa 0x1572014c8d10566 0x39c25c85150c86 0xa446b82f70d96) (w 0xa670988e311a2 0x266436584850755 0xf5c2a2888680bf 0x235417388990b82)) (q (w 0x11342338b930d96 0x234470982b300be 0x17c03588d680bf 0x234401488e5078a) (w 0x3732014ce1311c6 0x384c159805f85ce 0x2460da889911a2 0x3c06fc8e30052))))) (q (q (q (q (w 0x69470940eb8032 0x23942378e1281db 0x237447188df01da 0x140c0bf824e81db) (w 0x3c650f8a1b01ce 0x22cc0d4844701cd 0x3c607888e50662 0x1fb429583550ab9)) (q (w 0x3ce46a8e130bba 0x3b446b80f10d96 0xbd439e82ed10be 0x238c46e85dd0fda) (w 0x4dc62740f791a2 0x148c46688b30422 0x239455e82910662 0x235c07888d301ee))) (q (q (w 0x238c46f88d101da 0x1cf42ee87ed11ba 0x206c176885f05ea 0x183c0ee40ed85ee) (w 0x24407640f79c26 0x3c075809191c6 0x9544c740eb8032 0x40e11688cc81ff)) (q (w 0x2332088c26d1199 0x99c466411384d2 0x30e06188cc822b 0x2f8a08dc2551071) (w 0x345c466412184aa 0x4a61ee88cc824b 0x233209bcdc11199 0x3694466414998fa)))) (q (q (q (w 0x53e21788cc829b 0x23320a8c6091199 0x4f4466415b848a 0x57e12a88ea827b) (w 0x23320b4c2311199 0x212c466416d8de2 0x61e3e988cc82fb 0x23320cac8c71199)) (q (w 0xcbc466419785fa 0x67636788cc8337 0x23320d0c8791199 0x27c46641a58b3e) (w 0x69e3d588cc813f 0x23320d5c3d51199 0x209c46641ad8cda 0x6ce52988cc8363))) (q (q (w 0x23320dcc28b1199 0xb0446641bf837e 0x4ce09988cc8383 0x23320e6c2871199) (w 0x87446640cb8196 0x76601e88d4839f 0x341a0edc0030579 0x23641aa8073061e)) (q (w 0xdb44724073801e 0x238c46d88df00e6 0x11420eec00f11b2 0x4746838e4f05ba) (w 0x18b4397876083c7 0x164463886290706 0x16d4108823d0432 0x57c0a5848f0562)))))) (q (q (q (q (w 0x1e5c176885f03a2 0xf64104880b05ea 0x28cc0f1832683cb 0x1f740e680cb0336) (w 0x8d41cb807503ca 0x66400183d90012 0x239447188db11a2 0x23640ee807303b6)) (q (w 0x32e007803d03b2 0x10943168cff0b01 0x341c20580851c9e 0x78c08e83bf1166) (w 0x234c09f857311ca 0x177442f8a070196 0x238c46d800305da 0x76446c81dd00e6))) (q (q (w 0x341a039c00f007a 0xd540f688510392 0xdc03b870b0a22 0xbd439e88d10c8a) (w 0x1de00788d903ba 0x11a042c3c508f9 0x78c08e83bf0aba 0x11e47288d711a2)) (q (w 0x29605880a504c5 0xbdc5358077008d 0x77403988d701ce 0x2364007803d11c6) (w 0xd4c5ae81cc808f 0xbfc58a889880e7 0x57c174812b019e 0x236c0e888d10596)))) (q (q (q (w 0xbd43cb80730312 0x77a039c047001e 0x17b42f587310e4a 0x2d2404182e90562) (w 0x226419181cd03a2 0x25f4465811f00a6 0x234c09f810f0092 0x236c01e82cb071e)) (q (w 0xbb442f87f30da6 0x202c51582f50f2e 0x23642ee8a070412 0x62447288df03b2) (w 0x11c00788d100e6 0x12e44ff855c8093 0x1ce17b81890dee 0x17b414284410589))) (q (q (w 0x1e743b283110346 0xbc40848dd70e52 0x226408281d105d2 0x143c0b381650d46) (w 0xacc238849308fa 0x3640c4818103b2 0x12446b807311ca 0x1b4c46d88d111be)) (w 0xbd43cb82ed1062 0x23641048aa91456 0x24c047001e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298167939325126901792),(1,183),(4,14698537099),(7,123157785010208),(8,517972787932028935),(11,7261360160768925175141195976376392),(12,126456319893536),(13,76473708756676224744898615),(14,4888642615820016397930478131109943),(15,12081045550),(17,1058466873409659014),(19,102816686538897),(20,614090803705735663965401514039),(21,1135030261869314080),(22,544998782669348889),(24,9335106467319594475680),(25,132506252443801),(26,76171514195260714870325303),(27,1139543211910078497),(28,435803256654214223140893081735),(29,1835066),(30,1761313),(31,76473450475237592429125687),(32,76170960693850508305948751),(33,1193230080741448620356065272052773300587347978),(34,623996742056143393309945446455),(35,9150643532931240771639),(36,8855495627751887945783),(37,557139214337006854426701906062),(38,1058466323049701515),(39,1139530560210165815),(42,76473745650164372164001847),(43,9335065932723656450247),(45,6774564996098088503714114320130071),(46,3456943576193482496766462901527158641222148143),(47,1040398038067462169),(48,9187491978484174512183),(50,626472622171607642007162798135),(52,139103254478881),(53,69820078313762045165002807),(54,9187564042676491206711),(55,8486322022506594091054),(56,1135044011470102688),(60,5111763977949802967829709345742903),(61,623996742093032377857737179191),(62,1139543212379734188),(66,916151800547920149614061641783),(67,131951059410991),(68,15101305032),(69,41875570509840670049815395764781506615),(70,1121520016971915424),(71,9150269676430492966967),(72,74962256307231710915280951),(73,1058466873409667279),(74,98967926177838),(75,8892384612299746959520),(76,113259563843727),(78,299615645461887276137289482254),(79,8486434621845811585070),(80,8670983143871089336523),(82,11142198237931459846161),(83,623996742056138889710318075959),(84,76171477301774766810341582),(85,37783396492990289057349664),(86,1085495068646301872),(87,1135035757078929521),(89,1062978719843835950),(90,1058448727105191982),(91,85770296336475),(92,136904298463385),(93,123709756661913),(95,842266599142613106),(96,76473450457214399169265824),(97,93469830922286),(99,8670960626971927068828),(100,1135030815988334748),(103,8855364976075572961327),(104,1085490665163071521),(105,76171182131347190535807111),(107,616565172442537433996521332791),(108,1121516164452147255),(110,517972784979566639),(111,74962256311735310542651447),(113,132506252026009),(114,596758131813971349048380039223),(115,963853891261915191),(116,1085491219147604110),(117,1117024661465915424),(118,614090803668842175817982410807),(119,8892272009660383592600),(120,517286693199877913207950095349818054893623),(121,76473192207303166423318587),(122,70730646931632084994351118),(123,93700274235634513877598263),(124,113643639274792352479641625),(126,8302021240799134081227),(127,770194710715220015),(128,1085497267669557417),(129,102815813951534),(131,463918595677175822),(133,123708481151121),(134,1053962173397303378),(135,131955220553809),(136,94019452526638),(137,97318255845422),(138,97318256042030),(139,2535585960821670626636778223075368),(140,69520835506133846121111594),(141,1053958323831988271),(144,8855265910081736278063),(145,136353804386393),(146,9150670557827942424622),(147,1058448728715903022),(148,6899902023371278147630),(149,93695994037013331371630617),(150,123709487841425),(151,76171477306212936569020471),(152,74962293205220159091564751),(153,9187564045425605607470),(154,4612231017210795745367),(155,623994626140594960057052217390),(156,127005002899502),(157,8302030249097363062817),(158,8080516174183534911534),(159,126457662332999),(160,104576695600647841765367834),(161,136905372278944),(162,563013732679770189),(163,93696215596118192817561625),(164,132503232192558),(165,463901001343385614),(166,71032730812578761746235438),(167,12550807598),(168,792726452680319022),(170,139104396075239),(171,940945656935814674875922874425),(173,101716369686574),(175,8670987648569691291695),(177,68727060914268),(180,1058470171943985198),(181,1892472),(182,8597218666330316947502),(183,9187564045424129376432),(184,1053958324973297819),(188,96768433111086),(189,119857237680263),(190,1085496715363221550),(191,123709286916303),(193,134704470073458),(194,842271545871089778),(195,62266173729764506728448046),(196,2039922),(197,15235440754),(198,76473229073770265968238778),(200,15235178610),(201,8634008573884255838254),(202,123707407343662),(203,986391134543765550),(206,71032730812578761746489390),(207,123706870669465),(208,102815075868718),(210,71031291678273249297186862),(211,9298240006267967332398),(212,123708950945945),(213,129205166784558),(214,72846525437937515333238830),(216,130872713745143950423285806),(217,842267148361449518),(220,8892366574258851520558),(221,8892384588106933993518),(222,222104838832168),(223,129208052719662),(224,69520872489714884996612142),(225,136901010071697),(229,75264192573692291899990131),(230,123157650718753),(231,136900540366894),(233,12322906976431257542670),(234,309521583996820999609073983521),(235,1139543211977171104),(236,704545),(238,9150666050929377624119),(240,1121519464933883937),(243,117659959230487),(244,626472621396740794924316057715),(245,136904298848413),(257,120410819158130),(259,113652235457531251960594505),(260,420),(261,311),(267,72846414689906435355443345),(272,120410684416114),(274,102815948431406),(276,12987052816778589241376),(279,14161436786),(287,13577366650333239771216),(292,1657386792527724592),(294,11879653422),(296,132506252435609),(299,990912328840200306),(302,208915598770268),(303,11610996782),(304,1360113478899417102),(306,208923115102324),(309,1585320401323032608),(312,1585320401323098192),(326,1121520016971530385),(327,16980582641),(331,981902376712478775),(333,132503232192657),(334,136900540366993),(344,11437373171306787553299),(347,75264635254997320633229446),(348,792727003308638254),(350,1117019165787865203),(351,109417084915129649931706447),(353,936857583808274447),(355,343),(356,1396146674501730326),(357,15436898419),(363,1117015858796429344),(365,123708548259985),(368,72846304040973788767707338),(370,1396146674501828646),(371,544983387359035417),(372,11437499272096421175334),(374,413),(376,1396146124410372118),(377,563016481593032760),(378,432),(379,416),(380,424),(381,85772108693537),(386,53332220182560),(393,481935193277063182),(394,517972787932479526),(397,896306371543924375888534757391),(398,53332488618016),(399,1058470170803527726),(402,4612194984014454849553),(408,940939013525403961419945697309),(412,1139543211977138336),(420,4612231007314721300512),(422,68727262158939),(427,12986944727089064566861),(428,940939013525403965817992208413),(429,1414162722278776874),(430,8117553800061971415155),(431,123709890822259),(432,986399381619105906),(440,563013732679901276),(443,990912328102273181),(444,8670983144970533838963),(445,8892389116998886039767),(447,103375480398456633684475911),(450,8523409193480704614602),(461,128657490829387),(469,1058466323519627468),(471,1085484072321990798),(472,871580820129416288927610495008),(476,119860794843279),(478,6899902032168378056819),(480,623996742093032377857737351310),(482,138555109056627),(487,71032915311551844602994890),(495,16443482227),(496,121510196109427),(497,132506251952273),(500,71032878418063697452327072),(502,9003029042994028437618),(503,990912328974688403),(506,233104854622267),(512,58830449360938),(513,63779392733266),(518,1504246261309063182),(521,1085496717980688557),(522,1558296054712647754),(534,8892344074404871397580),(545,563003285104230429),(546,3948067152569081397327),(550,63779392602162),(554,544999332492271641),(559,106390084357094681826557981),(560,1135039054674198608),(564,6936809416135599331503817682403334),(572,990912328639144083),(576,517973337956999210),(577,4612203994514123972650),(583,463901001410535438),(585,63225878470682),(586,132506252288153),(592,11142315338119445266446),(593,4612212999513684181024),(598,1121520017038639249),(601,941321049181347888),(607,3800385095994014294027),(610,12618608887587232473170),(612,7505115550093174195750185911320626),(613,1558295504352788506),(619,72846414689911934054695119),(628,9335169526510873321587),(632,579422134970316159343226077299),(642,139104932995244),(648,139104060407989),(649,9187564045424532250829),(651,75263491412736369298186390),(655,136903761952921),(675,13577938677313427013680),(692,76473450484238745779642482),(695,8338914725095779025010),(697,7896026202250874249295),(706,111834272426527463511351346),(709,4612167953620597448730),(710,36574286205931623916429337),(712,13208332681418425950255),(713,132505379938511),(714,9298217479472999424154),(720,950359589014364275),(736,123709756219537),(745,109412029908202684592807978),(750,428),(767,108203325485551235583762470),(796,933974),(804,8892344071655622312096),(848,1761394),(851,614091105900292572028834799814),(861,1824026575072108616),(889,91277847448039477437923375),(899,1135039063265132714),(905,563012083009585200),(912,213856219643910),(913,8486466158039661658246),(914,1837537373954220104),(920,224851335921670),(926,3547451),(929,8670956116774760177821),(936,113809051148334),(940,123709823844509),(951,3481963),(952,17531343052985563827470346),(963,3547439),(971,3547447),(984,12766200854575686836250),(987,15975961310911032279054),(997,981870491076845706),(1006,16174686254),(1014,3514715),(1016,623996742093032377856596476104),(1021,614091105974079552172769075408),(1023,136904298537113),(1029,3449191),(1030,1612416773058781282),(1036,198465338834984),(1037,3416427),(1049,74962403881174953736159346),(1051,3481969),(1064,16174710961),(1070,8486488679886492393677),(1073,129205167022126),(1097,8486322025807008301102),(1098,8117553791813754781834),(1103,138555109908595),(1106,1013430876397346969),(1107,1013430876330262681),(1116,1139547610023583904),(1117,138553499271261),(1125,12618009843414642122777),(1142,113813212414094),(1143,103367622153040725921095702),(1145,123709823770777),(1150,8486515704233438339277),(1160,1085494517682487497),(1173,1139543211977072800),(1213,1013431426891784399),(1240,14020088509751603503133),(1241,128657693171867),(1245,3481959),(1253,1085491220020134095),(1280,3514721),(1283,3514703),(1285,3449143),(1299,3481903),(1301,3449175),(1302,8634058125577939419334),(1329,1139534415481421978),(1331,10805313552),(1339,1499250),(1347,128650578813027),(1355,9298172442926029996188),(1364,3449203),(1369,9298244509318241452204),(1385,123709890977992),(1389,108203104088588605979025455),(1396,1918659564040838266886),(1397,32340684347767820887670790),(1400,129207784136843),(1406,129207784038539),(1417,132506722099345),(1425,132506252378321),(1434,120410617782426),(1438,114852565094406983399596124),(1444,108202698242195238399959087),(1446,1135037413930541228),(1448,13356005721448725102666),(1450,9298244509318241820880),(1451,88518270001231),(1452,32947139645564275264667654),(1475,130307229155533),(1509,9298240006267967611082),(1533,1711506404987002972),(1535,132506990485680),(1536,132506722107537),(1552,9298244509318174744777),(1560,2039894),(1570,1612416766616059942),(1573,132502963200081),(1577,12416548984),(1581,1058466323519676623),(1584,986399382491603098),(1585,13651153627726985224245),(1589,1711436585998639196),(1592,13208413748962376736809),(1599,9298244509318241714379),(1613,15975961310911032246286),(1614,936862535436583047),(1617,12322934001327489499150),(1632,1532072),(1642,102816485294234),(1647,981904030141407378),(1658,11342651537),(1661,1049465169229701254),(1687,986402131404865678),(1688,1058470171944542378),(1693,129204025663563),(1703,9298244509316563935374),(1709,1049465171377447046),(1716,129207784546474),(1717,79170139185167),(1718,113259361722383),(1730,933990),(1732,130870499870139428324483097),(1743,8634062630277010899082),(1753,1135028616763613340),(1762,1135039612953886896),(1769,1099002567986659442),(1770,1085491220020134100),(1776,990912328639144093),(1788,1711436585461702748),(1800,1085491219280551951),(1801,1892466),(1804,9298280541963685331113),(1807,1013428127618662560),(1810,100949106403997718168330257),(1814,102816485367922),(1860,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4cc165815f0039 0x3c0cc80470092 0x17200ec0470312 0x234c13885130b26) (w 0x1d8c0d18e25014a 0x3ec08487210a2e 0xbc40b382ff1132 0xacc24982e90256)) (q (w 0x1e1c17687f3007a 0x74415885dd140e 0x1e5c46d81990266 0x60445d88d705ea) (w 0x2364468801d01b2 0x7640238049051e 0x760238189001e 0x734379827706d1))) (q (q (w 0x234401f8078808f 0xe4391403f91ba 0xefc697887f112a 0x187444c80750146) (w 0x86c37981470942 0x15a431681bb03a2 0x234401e81990012 0x1e5c3c388dd11b6)) (q (w 0x76417b881b05ea 0xd4c1a781c510a2 0x6641a980370182 0x77401f88e3007a) (w 0xde00788d9003a 0x23640cc819301a1 0x113c42e87f08073 0x1d40518d4f10fe)))) (q (q (q (w 0xe40e886f30942 0x1e1c46e88db007a 0x3c468801d05ea 0x49201fc03703ba) (w 0x1260cc81bb04a6 0x1cc4121872504b9 0xd6c2f785f115d2 0x86c3798b49097e)) (q (w 0x23bc06681090092 0x239401f88d3098a 0x217c46e88db006e 0xbd439e878705da) (w 0x74104880b1456 0x236447184ed11a2 0xde0ee800f03b2 0x2c4c06280211ab5))) (q (q (w 0x28c43f844f042e 0x1bcc250827700ea 0xf40cc803903a2 0xbd43c388dd11b6) (w 0x77400788d1003a 0x2042344021806e 0x41c1bf80490856 0x4fc1e38357088a)) (q (w 0xdc46b802111a6 0x236447184ed03ba 0xbb43f988dd11b6 0x177450382091456) (w 0x8600e800f03b2 0x6640c981e10399 0xdc06e8188806f 0x3c468801d11ba))))) (q (q (q (q (w 0xc8c02340378042 0xdc09f88cb1132 0x8243c38a2b0042 0x236c00e88dd05ea) (w 0x7640cc88d111b2 0x33d4034401d801e 0xb9c44c834f038a 0xacc00781d906a6)) (q (w 0x238c00e8e1311a2 0xc0c08b81568043 0x20dc0fd85f310be 0x75417682f3089a) (w 0x13b4159819907ea 0x4bc46f403783b2 0x8447283c5006e 0x2364468800f11c6))) (q (q (w 0x7435f801d1c26 0x632007c003119e 0x384c1ec86cb06ba 0x1f200ec00f0aca) (w 0x1afc075835301de 0x23cc00e8031035e 0x7600c800f0aca 0x5fc62d8759018d)) (q (w 0x3c1ec83850126 0x3c35f80908043 0x115447140318042 0x139470986bf078a) (w 0x308444c8ad31396 0x3c010803104a2 0x7600c801d0063 0x235402780610109)))) (q (q (q (w 0x2aa446888d70d96 0x640078e130412 0xa400d401d803a 0x66400788b91256) (w 0x22c0224029803a 0x3c06b83e911b6 0x234400e803d0332 0x7ac45940378052)) (q (w 0x384c46b8359010a 0x1cf455480370042 0xbd4104885f0fda 0xa447282ed0bba) (w 0x740ec800f11a2 0x24ac076801a8043 0x29a014c00f1172 0xa40078097006a))) (q (q (w 0x22cc0f588e2806f 0xc446b833101e2 0x237401488e5006e 0xbb442f819911a2) (w 0xbd439e85dd0fda 0x7600e800f0042 0x8600780650035 0x554014c0df001d)) (q (w 0x66407240218042 0x238c0078019008a 0x94402f88988063 0xa4159806b11ae) (w 0x8447280311c26 0x234400e800f11c6 0xa635f80548043 0xc6010800f051e)))))) (q (q (q (q (q (w 0xc435f806d0069 0x3a010c021001e 0xd4c060401b8036 0xf40cc801d0036) (w 0x1ec05340198032 0x6600c800f0042 0x74a00dc091001d 0x6a018c43500fe)) (q (w 0x3ca00dc0190042 0x64007833903ae 0x7401088d10036 0xbd43cb80f6803b) (w 0xc2446880190006 0x3c00e81b51132 0x224019401d91c6 0x74007801b1842))) (q (q (w 0x6c200ec0190042 0xc2470980dd0fba 0xbd446e88e31132 0x234400c80210036) (w 0xa40074019803a 0x1afc01a401b8032 0x6e00c800f0036 0x3c00d86bf00d9)) (q (w 0x3e00188cf0032 0x30c200cc7510015 0x2f2c011401b80b6 0xbc200ec3d901a6) (w 0xeac170402183a2 0x8e365837907b2 0x17ea014c5851861 0x311463f40359032)))) (q (q (q (w 0x164c1d7841f06ea 0xe663f841e806f 0x3a01fc2db0215 0xd1c00740458652) (w 0x3c16581a7008f 0x7041b080188093 0x3c431809f07b2 0xf6418f82cb14ee)) (q (w 0xd14007404f801e 0xf601e82bc80ab 0x367a02dc48311c9 0x335419f81290b42) (w 0x11401d405d801e 0x237c02d88da8077 0x38b4007405b91ba 0x1861a0800e80bf))) (q (q (w 0x3a032c22b001d 0x218c00740698466 0x1b60c2800e80d7 0x3a039c177001d) (w 0x5cc007407782ea 0x1ee19e800e80f3 0x3a03ec33f001d 0x40c0074081844a)) (q (w 0x21619b800e8107 0x3a044c34b001d 0xd0c007408b8676 0x24e08d800e8123) (w 0x3a04bc479001d 0x330400740a3817e 0x29e094800e814b 0x3a058c137001d))))) (q (q (q (q (w 0x378400740bf829a 0x3160a7800e8183 0x1dc2026c04d001d 0x4f400740c7808a) (w 0x9e013800e8197 0x3a066c377001d 0x1d0c00740d1824e 0x35e0be800e81a7)) (q (w 0x3a059c0b3001d 0x65c00740d987de 0x37e1de800e81bb 0x3a072c413001d) (w 0x68400740eb833a 0x3be0d2800e81db 0x3a04fc09f001d 0x6ac00740f1834e))) (q (q (w 0x3de66a800e81e7 0x3a021c0450085 0x6e400740458366 0x3e05a800e81f7) (w 0x2d612f80c30389 0x11403682210add 0x1f43ee80dc80db 0x300405e80d68187)) (q (w 0x2f600780df0132 0x141206bc7dd0195 0x174c46b40dd81f6 0x40e46e88d311b6) (w 0x2d2082c0551165 0x28c07b800b0ea2 0x4260c880f0820f 0x2fa085caf1017d)))) (q (q (q (w 0x62205fc10b014e 0xb2c05f41178092 0x3ec0b68ab2817f 0x1f7470c80a481f7) (w 0x108206ec0dd0237 0xe62db8039101a 0x227a08ec2b702a5 0xec24380d914c6)) (q (w 0x2fea06cc045057a 0x14f4531885f0a8a 0x3dc03e85a105da 0x36601d80d911c6) (w 0x1084025897b0a79 0xaf469780fd0722 0x12e01d80d90ea2 0x3f62b281e90a7d))) (q (q (w 0x47e0e2801f02a1 0x3f4092c0a90075 0x13c46cf803b08fe 0x12c05380df00d6) (w 0xba093c0d9000e 0x2ffc1dd8113022a 0x37545698b4d16aa 0x135426e81271646)) (q (w 0x11fc07e808109be 0x29c03584f11b3e 0x12c06c800701be 0x32741b9402f8076) (w 0x158412b404b82fe 0x23f43a8804a814f 0x41c2df86a100da 0xec0538009009e))))))) (q (q (q (q (q (q (w 0x1340c581688013 0x9400f8178809b 0x3c07b804d01de 0x20c036401f80d6) (w 0x13607b80b4804b 0x16fc012822f00f9 0x132027c02f003e 0x2c027854300c6)) (q (w 0x7c2df80250146 0x6d40764025805e 0xb1c2628123009f 0x940028d9f08ce) (w 0x2435088d5003e 0xaf2002c03b005e 0x2638485ab0142 0x52400fc16d0159))) (q (q (w 0x3dc1dc800901e2 0x2fc007862b0166 0x28b2004c2cb00d6 0x112c274842d00ae) (w 0x11c108805a804b 0xbe002803b0012 0x356c32b84d7170d 0x44408980b10cee)) (q (w 0x112c1e086a70ea2 0xec0028009005e 0x40a017c0470102 0x84401782f90ede) (w 0xbe01d80050012 0x237c46d85ff11b9 0xbe44dd8179038e 0x2401788e3018a)))) (q (q (q (w 0x3ea02bc0050076 0x1b602380638fba 0xec004802f00ae 0xa5c4674009800a) (w 0x9340cf86a111c6 0x1401d8061038a 0x41a017c0810012 0x7140c880eb15fa)) (q (w 0x3c03e80f70112 0xbc03e80050212 0x27c083400f8012 0x3c02380a880af) (w 0x2401780570076 0x109407a88d2801f 0x5b403a80eb0cf2 0x13444986a10322))) (q (q (w 0x1f402b800f0292 0x14004802f01ee 0x1082004c08b000b 0x16aa007c7510722) (w 0x6b433782bd06f6 0x32c29a804701e2 0xb2c01d862b0166 0x237c2f48546805f)) (q (w 0x136176883111b6 0x9dc02680190781 0x1cc01d88e30196 0x14004802f00ee) (w 0x11c0924019808e 0x240178019009b 0x2400280d7000a 0x10643e584e28033))))) (q (q (q (q (w 0x4c403783e1031e 0xaf470f800f06f6 0x2cc024844b035a 0xb2c01d862b1ad2) (w 0x153400b400f813e 0x2cf40a28207026a 0x237c46b8a870bd2 0x236c46e88e5078a)) (q (w 0x213442f89bb008e 0x238c20282ed05f2 0xec01282bc802f 0x14007801700c6) (w 0x132007c0190012 0x5e00c800f017e 0x5ec22e8149030d 0xaf41aa87fb0a22))) (q (q (w 0x235c3d885450076 0x18b40ac85dd0fda 0x2a1c469839b0c32 0x237417c876f11b6) (w 0x10941894025817e 0x14401280410ff6 0x11dc31682410086 0x18642a283f708da)) (q (w 0x40c3d88a870996 0x237446988d70736 0x1fb43b7801711b6 0x3c05f85dd05f2) (w 0x56401d80090032 0x2540bc4009800a 0x17440e381bf00c2 0x237c2f482f91376)))) (q (q (q (w 0x11c07885b511b6 0x7a007c06b11c6 0x1ac00780178fba 0x60c08f400f8076) (w 0x1d4402582031ba6 0x1dc35088fd008a 0x3c03d80810b7e 0x6601d80050012)) (q (w 0x235c350804f01cd 0xec00c88cf11c6 0x31406540198012 0x972012c019000a) (w 0x2394459865f0aa2 0x11c02a84610a8e 0x236c46e88d70bd2 0xbb4418885f11be))) (q (q (w 0x96471800f004a 0xfb40708cdf1395 0x17c17180c31066 0x9400f86a10292) (w 0xec00785bf0032 0xae2007c009000a 0x7140ca824d0132 0x3cc0df806102b6)) (q (w 0x3c002806b0076 0x9603580d68033 0xbe00780190099 0x238c46982510ae5) (w 0x2400786a111b6 0x1a82017c03b005e 0x229445940098012 0x109402388e50b16)))))) (q (q (q (q (q (w 0x1ec422285730a8a 0x238c46e88d311ae 0x1fb400488d511b6 0x3c00c802f0bba) (w 0x1601d800502b2 0x1f740d6801f0179 0xec03581170166 0x16a004c2cb000a)) (q (w 0x844007c0470236 0x7e0048019800a 0x14f40bc8cfb0395 0x1c2d0836506c6) (w 0x37c07b807d011a 0x1401d801f00ba 0x314449401f8012 0x15440b1402f839e))) (q (q (w 0x235c47288df1166 0x6bc036804711ba 0x2a1c15f402f805e 0x10646d88d311ae) (w 0x2400f8019005d 0x140c4803b000a 0x844035800e8013 0x9408b400f800a)) (q (w 0xd940654019800a 0x3c01d8005011a 0x73c052401f8012 0x1a8c6c44025800a) (w 0x16406382ab0602 0x1c4c5a881f9047a 0x2d5c4598a87047e 0x16c47288df1132)))) (q (q (q (w 0x236c46788dd11a6 0x1dbc00f8025036a 0xbd417682f91062 0x6403c803b008e) (w 0x1400c80dd0012 0x5c08540198012 0x235200bc03b022e 0x235c47288b30282)) (q (w 0x56401d81eb0d82 0x242ee87ed008e 0x1dbc0208019000a 0x6400b804705f2) (w 0x1400482cb001e 0x3c00c801701ba 0x62400480050596 0x238a002c003000a))) (q (q (w 0x237c0688009815e 0x2140028e13008e 0x5e04881c4801f 0x66002813901ee) (w 0x4e4052400f801e 0x11c74480a4803f 0x64035800f000a 0x7c002400f8116)) (q (w 0x1600286bf001e 0x235a007c0870231 0x23944718c6b0aa2 0x15445982ed10be) (w 0x16c02382cb003a 0xaf200cc0470422 0x3c01d81b7025a 0x6600282110032))))) (q (q (q (q (w 0x7e14e81b70075 0x9740b0815d16b1 0x11c42a88141082a 0x3447288b311ae) (w 0x1a4309800b00aa 0x17743f688d5080a 0x7436082ed10be 0x2e00c82cb008e)) (q (w 0x235c23885510829 0xefc02a88e51166 0x2c00380ff0e46 0x23542ee87ed003e) (w 0x14165801d0d82 0x1940e28019008e 0x2c00f800e8017 0x8440028065038a))) (q (q (w 0x844023805b0032 0x11c16587068017 0x1322007c00b001b 0x2aa402382a70012) (w 0x2c03e800f0412 0x25940f380208013 0x237c6fc86c1121a 0x6628f811c801f)) (q (w 0xf7c00c800f11b9 0x217c04b8b350a8a 0x141048a0b05da 0x2aa40144007800e) (w 0xc8400f80070412 0x24c15380d501b6 0x24406f807d038a 0x2c004800d008e)))) (q (q (q (w 0x9943134007800a 0x40431180e88013 0x165446b834d11b2 0x3844324400b91ca) (w 0x33d404788d914ce 0x1d40058d6d0136 0x217c00482110296 0x239442881c505da)) (q (w 0xaf446d88cf078a 0xb2c0728047000a 0xc0c172400b800e 0x14c574400d8556) (w 0x120420080110c6e 0x109416b400f8296 0x9dc05686e30cf2 0x5424788d30592))) (q (q (w 0x3c57580130702 0x1a1c00685e7056a 0x74456d8c710b22 0x238c46e88e5150e) (w 0xbe44dd88db078a 0x141048aa91416 0x11c003800b119e 0x2b469880008017)) (q (w 0x10941df840d11a6 0x9dc108816f0c56 0x181446d848f0296 0xea006c0e5038a) (w 0x3e3028851015a 0x236418e801b0609 0xa6c0b784251c22 0x7140078d6d11a6)))))))) (q (q (q (q (q (q (w 0x1774503800d01ca 0xb2c00380470016 0x188c6304011800a 0x116c015800100fa) (w 0x5bc33a84251c22 0xa9c0078d6d0536 0x282c006801105e2 0x18142ee8209140e)) (q (w 0x39446d81c503a2 0x2c02382cb000a 0x85401a400f800e 0x46247814b03f2) (w 0x128c29e84670805 0x236401586190ad6 0x109470883bf0002 0x26ec01b80390846))) (q (q (w 0x237400282f90ede 0x1d446d8a8711ca 0x409f8c308003 0xdd41cf8c630022) (w 0x2a1c0e88adb0b22 0x2aa446d88dd11ca 0x3c17c82091376 0x1b4c023865b000a)) (q (w 0x646780070016 0xf2005c2ff01f1 0xb2c07281c50286 0x21446e2400f8332) (w 0x237456d85e7008e 0x236c17c89bb001e 0x1c0028001119e 0x289c130400180c2)))) (q (q (q (w 0x384401d400785f2 0x2144467800d02de 0xf140458008801b 0x281c42f88e5001a) (w 0x400285dd05da 0x1c1a004c2cb00c2 0x416580090116 0x2364533812c8013)) (q (w 0x11c004400d8136 0x3e15a8aea8013 0x4434d8c710d0e 0x8245548c630296) (w 0x2b6c0e88315073e 0x3712008c2f91376 0x2b6c2f3848f04ee 0xaa009c2f91376))) (q (q (w 0x26cc0b883e50182 0x23b4212844b00ce 0x4c03a82c30846 0x26ec56d85e71626) (w 0x237418a837505f2 0x3c178401383a2 0xc5446a81e70706 0x1aec135400f83a2)) (q (w 0x19840e1800f001a 0xbd42478c9b04ee 0xe7c50585dd1402 0x7442ff88e3062a) (w 0x318c02d8215037a 0x82455488e5150e 0x237456d88df0bda 0x236c00482f91376))))) (q (q (q (q (w 0x12cc20e400f800a 0xefc007807504b2 0x4c46f805b16a2 0x2a1c17c876f0002) (w 0x237418a837511ca 0x1446d81d10012 0x15422188b28003 0x446b58407001a)) (q (w 0x74418a83810cb6 0xc6c0074011800a 0x4fc46a801111be 0xbe43b7800111a6) (w 0x237418a88e5150e 0x1446d81d10012 0x8a2000c8cf008e 0x84469d4009821e))) (q (q (w 0x46206800f8492 0x4e08780550055 0x10d4008401591b2 0x237c43f80870f6e) (w 0x9c00588988023 0x44005c1b7007e 0x238c00a86cb11aa 0x281c418884d0d7e)) (q (w 0x234c17a85dd05da 0x4023800511ca 0x5635f80008023 0xec019849506bd) (w 0x235401688990033 0x4400a88e30d96 0x2c46c40118002 0x22cc46a845f0037)))) (q (q (q (w 0x5447180550d96 0x17741768a01109a 0x140088d6d11ca 0x21fa008c0470002) (w 0xe6c0188ca3001a 0x7e46e800511ae 0x237c43f80870649 0xac1df80cc8043)) (q (w 0x342c7810f1946 0x237c2ee8a07003e 0x237447288d30042 0x2400d401f800a) (w 0xdc42a2801f11aa 0x8400a83c511c6 0x21342ee8a0111be 0x4446e800505da))) (q (q (w 0x26469804711ca 0x2da00ac2510075 0x235c238810d00aa 0x23540168899002a) (w 0x2435f88e30d96 0x11c47280110002 0x462c780128013 0x9c048800b18a5)) (q (w 0x23640068a6711aa 0x2394176884d0022 0x2403f8d6d008e 0x110a006c00511a6) (w 0xbb442f89b11896 0x236453383e28023 0xa8c02a88b30022 0x1fc00686bf078a)))))) (q (q (q (q (q (w 0x239446980091ada 0x260238001000a 0xec423383cf11b1 0x1afc1e288e30806) (w 0x28041ec801d0b6a 0x11c36588d50bba 0xd7a006c0010012 0x6d447981a9152e)) (q (w 0x238c073834911b2 0x235400688d70d7e 0x11c47280090d96 0x156c055400d8002) (w 0x238c06984ed1166 0x1afc48888d511b2 0x241ec86cb0046 0x34000804711ca))) (q (q (w 0x4e36580008023 0x239446c834902d5 0x4c46a8001008e 0x23ca00ac01111ae) (w 0x226424a801b86be 0x1afc1e288e30b1a 0x235c00988d5002a 0x11c004800d0022)) (q (w 0x23cc44c400d8002 0xdc42a2803b005a 0x239435f83c511c6 0x2436588d511be) (w 0x11c00688dd0002 0x4e22f81048023 0x4c46c8c210035 0x1afc471802d1132)))) (q (q (q (w 0xbb446a87f30022 0x24472800d0d96 0xc46780470002 0x1ffc19181208003) (w 0x664002828d05f6 0x2a5c1af84ac8013 0x1c405c800905f6 0x40cc803b008e)) (q (w 0x3c46e400980aa 0x8421a8007081a 0x177450388d31ada 0x21fc46f82ed1062) (w 0x36cc1af4007810e 0x1c47981a90276 0xb442688990016 0xc46781d905da))) (q (q (w 0x401d804711ca 0x6400488e3000a 0x1c0168898800f 0xc467800911c6) (w 0x624000c00103b2 0x260008e12800f 0x238c31c820b028d 0x4002889911b6)) (q (w 0xc4678009000e 0x1c67a80a4800f 0x10d4140809c8017 0x2204483890b1206) (w 0x9440c4800511f6 0xec2e086a111aa 0x3600180070002 0x3e00380bb0075))))) (q (q (w 0x3c0008e130019 0x9440678d84801b 0x3c6b6800d0002 0x1401d80070b82) (w 0x18407180168003 0x322006c0070076 0x236c06788a70352 0xc00288cf0012)) (w 0x6d400580470002 0x680070076 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h55 h61 h79 h94 h95 h96 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573788 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z999 82),(R u98 Z1943 98),Z2680⟩,⟨⟨Z316,Z3901,Z316,Z316⟩,Z1192,Z2096,Z2922⟩,⟨⟨Z520,Z4041,Z520,Z520⟩,Z1397,Z2243,(R (R Z3201 u30 30) u61 61)⟩,⟨Z671,Z1765,Z2381,Z3539⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3806,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1044 u17 17),(R (R Z2009 u111 111) u119 119),Z2732⟩,⟨⟨Z359,Z3929,Z359,Z359⟩,Z1227,(R u34 Z2137 34),Z2971⟩,⟨⟨(R Z564 u79 79),Z4064,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u96 Z1438 96),Z2273,Z3317⟩,⟨Z795,(R u34 Z1810 34),Z2461,Z3591⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3835,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1083 18),Z2031,(R Z2778 u50 50)⟩,⟨⟨Z400,Z3955,Z400,Z400⟩,Z1273,Z2177,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z588,Z4122,Z588,Z588⟩,(R u96 (R u94 Z1527 94) 96),(R Z2327 u125 125),Z3342⟩,⟨(R u82 Z907 82),Z1855,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3652⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1153 u55 55),Z2059,Z2878⟩,⟨⟨(R u65 Z450 65),(R (R Z3978 u15 15) u79 79),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 (R u82 Z1331 82) 94),(R u123 Z2216 123),Z3089⟩,⟨⟨Z627,Z4155,Z627,Z627⟩,(R u96 (R u94 Z1643 94) 96),Z2356,Z3458⟩,⟨Z960,(R Z1900 u97 97),(R u123 Z2635 123),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3786,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),Z1971,(R Z2694 u114 114)⟩,⟨⟨Z329,Z3908,Z329,Z329⟩,Z1211,Z2109,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z532,Z4047,Z532,Z532⟩,Z1404,Z2254,(R u94 Z3223 94)⟩,⟨(R Z695 u30 30),Z1777,(R u63 Z2394 63),Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,Z2014,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z365,Z3935,Z365,Z365⟩,Z1236,(R u98 Z2152 98),(R Z2989 u50 50)⟩,⟨⟨Z569,Z4108,Z569,Z569⟩,Z1447,(R Z2297 u61 61),Z3321⟩,⟨Z816,(R u98 Z1826 98),Z2479,Z3596⟩⟩,⟨⟨⟨Z194,Z3848,Z194,Z194⟩,(R u94 (R u82 Z1107 82) 94),Z2043,Z2783⟩,⟨⟨Z406,Z3959,Z406,Z406⟩,(R Z1283 u81 81),Z2185,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,(R u94 Z1533 94),Z2332,Z3385⟩,⟨Z924,Z1867,Z2598,Z3680⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3878,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1158,Z2065,(R Z2884 u55 55)⟩,⟨⟨Z471,Z4023,Z471,Z471⟩,Z1346,Z2227,(R Z3094 u59 59)⟩,⟨⟨(R Z639 u15 15),Z4159,(R Z639 u15 15),(R Z639 u15 15)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2361,Z3489⟩,⟨(R Z965 u81 81),(R u34 Z1906 34),Z2652,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3792,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R Z1984 u55 55),(R Z2699 u114 114)⟩,⟨⟨Z336,Z3914,Z336,Z336⟩,Z1215,(R Z2115 u97 97),(R u123 Z2952 123)⟩,⟨⟨Z546,Z4054,Z546,Z546⟩,(R Z1420 u32 32),Z2258,(R u63 Z3246 63)⟩,⟨(R u94 Z703 94),Z1790,Z2436,Z3575⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,Z1065,Z2019,Z2756⟩,⟨⟨Z373,Z3939,Z373,Z373⟩,Z1247,(R u98 Z2160 98),Z3003⟩,⟨⟨Z574,Z4112,Z574,Z574⟩,(R (R Z1471 u30 30) u61 61),Z2307,Z3327⟩,⟨(R u96 Z820 96),(R u98 Z1836 98),(R (R Z2486 u111 111) u128 128),Z3633⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3860,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2051,Z2794⟩,⟨⟨(R u65 Z434 65),(R (R Z3965 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1290 18),(R Z2196 u59 59),(R u123 Z3068 123)⟩,⟨⟨Z614,Z4135,Z614,Z614⟩,(R u96 (R u94 Z1540 94) 96),Z2339,Z3399⟩,⟨Z935,(R Z1877 u33 33),(R (R Z2616 u55 55) u59 59),Z3686⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3882,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2076,Z2904⟩,⟨⟨Z497,Z4030,Z497,Z497⟩,(R Z1363 u59 59),Z2231,(R u123 Z3106 123)⟩,⟨⟨Z653,Z4163,Z653,Z653⟩,(R u98 Z1739 98),Z2365,Z3517⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2656,Z3756⟩⟩⟩,⟨⟨⟨⟨Z113,Z3800,Z113,Z113⟩,Z1037,Z1997,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R Z348 u79 79),(R (R Z3919 u15 15) u79 79),(R Z348 u79 79),(R Z348 u79 79)⟩,(R u96 Z1223 96),(R u34 Z2126 34),Z2965⟩,⟨⟨(R Z559 u79 79),Z4060,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u96 Z1427 96),Z2266,(R u63 Z3267 63)⟩,⟨Z777,Z1799,Z2456,Z3582⟩⟩,⟨⟨⟨Z172,Z3830,Z172,Z172⟩,(R Z1072 u81 81),Z2026,Z2767⟩,⟨⟨Z385,Z3949,Z385,Z385⟩,(R Z1260 u17 17),Z2171,(R Z3016 u114 114)⟩,⟨⟨Z581,Z4118,Z581,Z581⟩,(R u94 Z1479 94),(R (R Z2323 u111 111) u125 125),Z3335⟩,⟨(R Z825 u79 79),(R u98 Z1840 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3641⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3864,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1132,Z2055,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z443 65),(R (R Z3972 u15 15) u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2205,Z3085⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,(R u94 Z1551 94),Z2344,Z3439⟩,⟨Z949,Z1892,(R u123 Z2628 123),Z3716⟩⟩,⟨⟨⟨Z304,Z3886,Z304,Z304⟩,Z1185,(R Z2086 u33 33),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z511 u66 66),Z4034,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u123 Z1376 123),Z2239,Z3194⟩,⟨⟨(R Z665 u79 79),Z4167,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1752,Z2370,Z3528⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R Z2671 u50 50),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3773,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1000 82),(R u98 Z1948 98),Z2690⟩,⟨⟨Z319,Z3902,Z319,Z319⟩,Z1198,Z2097,Z2932⟩,⟨⟨Z521,Z4044,Z521,Z521⟩,Z1398,Z2250,Z3220⟩,⟨Z676,Z1766,(R u63 Z2385 63),Z3540⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3808,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1046 u17 17),(R (R Z2010 u111 111) u119 119),Z2736⟩,⟨⟨Z361,Z3930,Z361,Z361⟩,(R u96 Z1228 96),(R u98 Z2145 98),Z2972⟩,⟨⟨Z565,Z4103,Z565,Z565⟩,(R u96 Z1439 96),Z2276,Z3318⟩,⟨(R (R Z798 u15 15) u32 32),(R u34 Z1811 34),Z2472,Z3593⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3837,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1089 18),Z2039,(R Z2779 u50 50)⟩,⟨⟨Z403,Z3956,Z403,Z403⟩,Z1274,Z2179,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z590,Z4123,Z590,Z590⟩,(R u96 (R u94 Z1528 94) 96),(R (R Z2328 u111 111) u125 125),Z3343⟩,⟨(R u82 Z910 82),Z1860,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3661⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1154 u55 55),Z2060,(R Z2880 u55 55)⟩,⟨⟨(R u65 Z452 65),(R (R Z3979 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 (R u82 Z1332 82) 94),(R Z2218 u111 111),Z3091⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,(R u96 (R u94 Z1644 94) 96),Z2357,Z3469⟩,⟨Z961,(R Z1901 u97 97),(R u123 Z2640 123),Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3787,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1011 82),(R Z1979 u55 55),(R Z2695 u114 114)⟩,⟨⟨Z330,Z3909,Z330,Z330⟩,Z1212,(R Z2111 u97 97),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z534 u15 15),Z4048,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1410,Z2255,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z697 u30 30),Z1778,(R u63 Z2396 63),Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1058,Z2016,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z366,Z3936,Z366,Z366⟩,Z1239,(R u98 Z2154 98),(R Z2990 u50 50)⟩,⟨⟨Z571,Z4109,Z571,Z571⟩,Z1464,(R Z2299 u61 61),Z3323⟩,⟨(R u96 Z817 96),(R u98 Z1827 98),(R (R Z2482 u111 111) u128 128),Z3613⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3854,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1109 82),Z2045,Z2787⟩,⟨⟨(R u1 Z417 1),Z3960,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1285 u81 81),(R Z2191 u59 59),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z603,Z4129,Z603,Z603⟩,(R u94 Z1535 94),Z2333,Z3392⟩,⟨Z925,Z1868,Z2604,Z3682⟩⟩,⟨⟨⟨Z249,Z3879,Z249,Z249⟩,Z1161,Z2067,Z2897⟩,⟨⟨Z472,Z4025,Z472,Z472⟩,Z1347,Z2228,(R Z3096 u59 59)⟩,⟨⟨(R Z644 u15 15),Z4160,(R Z644 u15 15),(R Z644 u15 15)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2362,Z3491⟩,⟨(R Z966 u81 81),(R u34 Z1910 34),Z2653,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,Z1985,Z2700⟩,⟨⟨Z342,Z3915,Z342,Z342⟩,(R u96 Z1216 96),(R Z2116 u97 97),(R u123 Z2953 123)⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,(R u96 Z1421 96),Z2261,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u94 Z705 94),Z1791,Z2437,Z3577⟩⟩,⟨⟨⟨Z146,Z3827,Z146,Z146⟩,Z1069,Z2020,Z2757⟩,⟨⟨Z374,(R (R Z3940 u15 15) u79 79),Z374,Z374⟩,Z1248,(R u98 Z2161 98),Z3007⟩,⟨⟨Z575,Z4113,Z575,Z575⟩,(R (R Z1472 u30 30) u61 61),Z2309,Z3328⟩,⟨Z821,(R u98 Z1837 98),(R Z2487 u128 128),Z3635⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3861,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2052,Z2795⟩,⟨⟨(R u65 Z437 65),(R (R Z3969 u15 15) u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1303 18),Z2198,Z3071⟩,⟨⟨Z615,Z4136,Z615,Z615⟩,(R u96 (R u94 Z1541 94) 96),Z2341,Z3427⟩,⟨Z936,Z1880,(R (R Z2619 u55 55) u59 59),Z3688⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3883,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2077,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z498,Z4031,Z498,Z498⟩,(R Z1364 u59 59),Z2233,(R u123 Z3107 123)⟩,⟨⟨Z654,Z4164,Z654,Z654⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2367,Z3521⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z2664,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3801,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R (R Z2005 u111 111) u119 119),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z353,Z3922,Z353,Z353⟩,Z1224,(R u34 Z2128 34),Z2966⟩,⟨⟨(R Z560 u79 79),Z4061,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u96 Z1432 96),Z2267,(R u63 Z3269 63)⟩,⟨Z788,(R u34 Z1800 34),Z2458,Z3585⟩⟩,⟨⟨⟨Z184,Z3831,Z184,Z184⟩,(R Z1074 u81 81),Z2028,Z2768⟩,⟨⟨Z387,Z3950,Z387,Z387⟩,Z1262,Z2172,(R Z3017 u114 114)⟩,⟨⟨Z584,Z4119,Z584,Z584⟩,(R u94 Z1481 94),(R Z2324 u111 111),Z3337⟩,⟨(R u18 Z890 18),(R u98 Z1841 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3642⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1135,Z2056,Z2859⟩,⟨⟨(R u65 Z446 65),(R (R Z3975 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1322 82),(R u123 Z2206 123),Z3086⟩,⟨⟨Z624,Z4140,Z624,Z624⟩,(R u63 Z1566 63),Z2345,Z3445⟩,⟨Z950,Z1893,(R u123 Z2629 123),Z3718⟩⟩,⟨⟨⟨Z306,Z3895,Z306,Z306⟩,Z1186,(R Z2088 u33 33),(R Z2911 u128 128)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,(R u123 Z1387 123),Z2240,(R Z3198 u61 61)⟩,⟨(R Z666 u79 79),Z1754,Z2371,Z3534⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R Z2673 u50 50),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),Z1958,Z2691⟩,⟨⟨(R Z322 u15 15),Z3906,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1201,Z2102,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,Z1402,Z2252,(R u94 Z3221 94)⟩,⟨(R Z692 u30 30),(R Z1768 u33 33),(R u63 Z2388 63),Z3542⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3809,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,Z2011,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z362,Z3931,Z362,Z362⟩,Z1231,(R u98 Z2148 98),Z2977⟩,⟨⟨Z567,Z4104,Z567,Z567⟩,Z1440,Z2285,Z3319⟩,⟨Z814,(R u34 Z1813 34),Z2474,Z3594⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3839,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1100 u30 30),Z2040,Z2781⟩,⟨⟨Z404,Z3957,Z404,Z404⟩,Z1280,Z2181,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z591,Z4124,Z591,Z591⟩,(R u96 (R u94 Z1529 94) 96),Z2329,Z3349⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1862,Z2594,Z3663⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1155 u55 55),Z2063,(R Z2881 u55 55)⟩,⟨⟨Z455,(R (R Z3980 u15 15) u79 79),Z455,Z455⟩,Z1341,Z2223,(R Z3092 u59 59)⟩,⟨⟨Z637,Z4157,Z637,Z637⟩,(R u96 (R u94 Z1646 94) 96),Z2358,Z3471⟩,⟨Z962,(R Z1903 u97 97),(R Z2643 u119 119),Z3733⟩⟩⟩,⟨⟨⟨⟨Z88,Z3789,Z88,Z88⟩,(R u82 Z1012 82),(R Z1982 u55 55),(R Z2696 u114 114)⟩,⟨⟨Z332,Z3912,Z332,Z332⟩,(R u96 Z1213 96),(R Z2112 u97 97),(R u123 Z2940 123)⟩,⟨⟨Z541,Z4049,Z541,Z541⟩,Z1414,Z2256,(R u63 Z3235 63)⟩,⟨(R u94 Z700 94),Z1779,(R u63 Z2399 63),Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,Z2017,Z2753⟩,⟨⟨Z369,Z3937,Z369,Z369⟩,Z1242,(R u98 Z2157 98),Z2997⟩,⟨⟨Z572,Z4110,Z572,Z572⟩,(R (R Z1469 u30 30) u61 61),(R Z2300 u61 61),Z3324⟩,⟨Z818,(R u98 Z1828 98),(R (R Z2484 u111 111) u128 128),Z3620⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3858,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u94 (R u82 Z1113 82) 94),Z2046,Z2788⟩,⟨⟨(R u1 Z421 1),(R (R Z3963 u15 15) u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1286 u81 81),(R Z2193 u59 59),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z612,Z4131,Z612,Z612⟩,(R u96 (R u94 Z1538 94) 96),Z2335,Z3395⟩,⟨Z926,(R Z1874 u33 33),Z2610,Z3683⟩⟩,⟨⟨⟨Z261,Z3880,Z261,Z261⟩,Z1167,Z2070,Z2898⟩,⟨⟨Z486,Z4028,Z486,Z486⟩,Z1353,Z2229,(R u123 Z3100 123)⟩,⟨⟨Z650,Z4161,Z650,Z650⟩,(R u98 Z1735 98),Z2363,Z3495⟩,⟨(R Z967 u81 81),(R u34 Z1911 34),Z2654,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3794,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z1988,Z2707⟩,⟨⟨Z345,Z3916,Z345,Z345⟩,(R u96 Z1217 96),Z2117,(R u123 Z2954 123)⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,(R u96 Z1425 96),Z2262,(R u63 Z3265 63)⟩,⟨(R u94 Z716 94),(R Z1795 u97 97),Z2439,Z3578⟩⟩,⟨⟨⟨Z158,Z3828,Z158,Z158⟩,(R Z1070 u81 81),Z2021,Z2761⟩,⟨⟨Z375,Z3944,Z375,Z375⟩,Z1251,Z2166,Z3010⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,(R Z1473 u61 61),Z2311,Z3331⟩,⟨(R u96 Z822 96),(R u98 Z1838 98),Z2488,Z3637⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3862,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1129,Z2053,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z440 65),(R (R Z3970 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1308 18),(R u123 Z2199 123),Z3082⟩,⟨⟨Z616,Z4137,Z616,Z616⟩,(R u96 (R u94 Z1542 94) 96),Z2342,Z3432⟩,⟨Z937,Z1881,(R (R Z2620 u55 55) u59 59),Z3697⟩⟩,⟨⟨⟨Z300,Z3884,Z300,Z300⟩,(R (R Z1181 u95 95) u119 119),Z2080,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z506 u66 66),Z4032,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1366 u59 59),Z2235,(R Z3123 u128 128)⟩,⟨⟨Z663,Z4165,Z663,Z663⟩,Z1746,Z2368,Z3524⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),Z2665,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3803,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,(R Z2006 u111 111),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z356,Z3924,Z356,Z356⟩,(R u96 Z1225 96),(R u34 Z2131 34),Z2968⟩,⟨⟨(R Z561 u79 79),Z4062,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u96 Z1433 96),Z2268,(R u63 Z3270 63)⟩,⟨Z790,(R u34 Z1801 34),Z2459,Z3586⟩⟩,⟨⟨⟨Z185,Z3832,Z185,Z185⟩,(R u18 Z1077 18),Z2029,Z2773⟩,⟨⟨Z388,Z3951,Z388,Z388⟩,Z1264,Z2174,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z586,Z4120,Z586,Z586⟩,Z1490,(R (R Z2325 u111 111) u125 125),Z3339⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1850,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3644⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1140,Z2057,Z2872⟩,⟨⟨(R u65 Z447 65),(R (R Z3976 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u94 (R u82 Z1325 82) 94),(R u123 Z2210 123),Z3087⟩,⟨⟨Z625,Z4153,Z625,Z625⟩,(R u63 Z1568 63),Z2348,Z3446⟩,⟨Z951,Z1894,Z2630,Z3719⟩⟩,⟨⟨⟨Z307,Z3896,Z307,Z307⟩,Z1188,(R Z2089 u33 33),Z2912⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,(R Z1388 u95 95),Z2241,(R (R Z3199 u30 30) u61 61)⟩,⟨(R Z667 u79 79),Z1763,Z2376,Z3536⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z2678,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),Z1965,Z2692⟩,⟨⟨(R Z326 u15 15),Z3907,(R Z326 u15 15),(R Z326 u15 15)⟩,(R u96 Z1210 96),Z2103,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z528,Z4046,Z528,Z528⟩,Z1403,Z2253,(R u94 Z3222 94)⟩,⟨(R Z694 u30 30),(R Z1770 u33 33),(R u63 Z2390 63),Z3543⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1052,Z2013,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z363,Z3934,Z363,Z363⟩,Z1235,(R u98 Z2151 98),Z2978⟩,⟨⟨Z568,Z4105,Z568,Z568⟩,Z1444,Z2294,Z3320⟩,⟨(R u96 Z815 96),Z1824,Z2476,Z3595⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3841,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1103 82),Z2042,Z2782⟩,⟨⟨Z405,Z3958,Z405,Z405⟩,(R Z1282 u81 81),Z2183,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z594,Z4127,Z594,Z594⟩,(R u96 (R u94 Z1530 94) 96),Z2331,Z3384⟩,⟨Z917,Z1866,Z2597,Z3670⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3877,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1156,Z2064,(R Z2883 u55 55)⟩,⟨⟨Z460,Z4017,Z460,Z460⟩,Z1343,Z2224,(R Z3093 u59 59)⟩,⟨⟨Z638,Z4158,Z638,Z638⟩,(R u96 Z1649 96),Z2359,Z3488⟩,⟨(R Z964 u81 81),Z1905,Z2647,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3791,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R Z1983 u55 55),(R Z2697 u114 114)⟩,⟨⟨Z333,Z3913,Z333,Z333⟩,Z1214,(R Z2114 u97 97),(R u123 Z2941 123)⟩,⟨⟨Z542,Z4053,Z542,Z542⟩,(R Z1415 u32 32),Z2257,(R u63 Z3236 63)⟩,⟨Z701,Z1789,Z2435,Z3574⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,Z1064,Z2018,Z2755⟩,⟨⟨Z372,Z3938,Z372,Z372⟩,Z1245,(R u98 Z2158 98),Z3001⟩,⟨⟨Z573,Z4111,Z573,Z573⟩,(R (R Z1470 u30 30) u61 61),(R Z2302 u61 61),Z3325⟩,⟨(R u96 Z819 96),(R u98 Z1829 98),(R (R Z2485 u111 111) u128 128),Z3632⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3859,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),Z2047,Z2793⟩,⟨⟨(R u1 Z423 1),(R (R Z3964 u15 15) u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,(R Z2195 u59 59),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z613,Z4132,Z613,Z613⟩,(R u96 (R u94 Z1539 94) 96),Z2337,Z3397⟩,⟨Z934,(R Z1875 u33 33),(R (R Z2615 u55 55) u59 59),Z3684⟩⟩,⟨⟨⟨Z262,Z3881,Z262,Z262⟩,(R (R Z1177 u95 95) u119 119),Z2074,Z2901⟩,⟨⟨Z489,Z4029,Z489,Z489⟩,Z1355,Z2230,(R u123 Z3105 123)⟩,⟨⟨Z651,Z4162,Z651,Z651⟩,(R u98 Z1736 98),Z2364,Z3496⟩,⟨Z970,(R u34 Z1912 34),Z2655,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,Z1991,Z2710⟩,⟨⟨(R Z347 u79 79),Z3917,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u96 Z1222 96),(R u34 Z2119 34),(R Z2963 u125 125)⟩,⟨⟨Z554,Z4059,Z554,Z554⟩,(R u96 Z1426 96),Z2265,(R u63 Z3266 63)⟩,⟨Z719,(R Z1796 u97 97),Z2450,Z3579⟩⟩,⟨⟨⟨Z159,Z3829,Z159,Z159⟩,(R Z1071 u81 81),Z2025,Z2762⟩,⟨⟨Z378,Z3945,Z378,Z378⟩,Z1254,Z2170,(R Z3015 u114 114)⟩,⟨⟨Z580,Z4115,Z580,Z580⟩,(R u94 Z1478 94),Z2320,Z3333⟩,⟨(R u96 Z823 96),(R u98 Z1839 98),Z2499,Z3639⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3863,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1130,Z2054,(R Z2804 u114 114)⟩,⟨⟨(R u65 Z441 65),(R (R Z3971 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1311 u30 30),(R u123 Z2204 123),Z3083⟩,⟨⟨Z617,Z4138,Z617,Z617⟩,(R u94 Z1545 94),Z2343,Z3437⟩,⟨Z948,Z1886,(R u123 Z2622 123),Z3706⟩⟩,⟨⟨⟨Z303,Z3885,Z303,Z303⟩,Z1182,Z2083,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4033,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1367 u59 59),Z2236,Z3177⟩,⟨⟨Z664,Z4166,Z664,Z664⟩,Z1751,Z2369,Z3525⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z2666,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3805,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,(R (R Z2008 u111 111) u119 119),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z357,Z3928,Z357,Z357⟩,(R u96 Z1226 96),(R u34 Z2134 34),Z2969⟩,⟨⟨(R Z563 u79 79),Z4063,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u96 Z1437 96),Z2269,(R u63 Z3272 63)⟩,⟨Z792,(R u34 Z1802 34),Z2460,Z3589⟩⟩,⟨⟨⟨Z187,Z3833,Z187,Z187⟩,(R u18 Z1082 18),Z2030,(R Z2776 u50 50)⟩,⟨⟨Z398,Z3952,Z398,Z398⟩,Z1268,Z2175,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z587,Z4121,Z587,Z587⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3341⟩,⟨(R u82 Z906 82),Z1852,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3647⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1151 u55 55),Z2058,Z2875⟩,⟨⟨(R u65 Z449 65),(R (R Z3977 u15 15) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),(R u123 Z2212 123),Z3088⟩,⟨⟨Z626,Z4154,Z626,Z626⟩,(R u63 Z1571 63),Z2349,Z3456⟩,⟨Z952,Z1898,(R u123 Z2634 123),Z3721⟩⟩,⟨⟨⟨Z310,(R (R Z3897 u15 15) u79 79),Z310,Z310⟩,Z1189,Z2091,Z2921⟩,⟨⟨Z516,Z4040,Z516,Z516⟩,Z1394,Z2242,(R (R Z3200 u30 30) u61 61)⟩,⟨(R Z668 u79 79),Z1764,Z2380,Z3538⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z2679,Z3764⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
