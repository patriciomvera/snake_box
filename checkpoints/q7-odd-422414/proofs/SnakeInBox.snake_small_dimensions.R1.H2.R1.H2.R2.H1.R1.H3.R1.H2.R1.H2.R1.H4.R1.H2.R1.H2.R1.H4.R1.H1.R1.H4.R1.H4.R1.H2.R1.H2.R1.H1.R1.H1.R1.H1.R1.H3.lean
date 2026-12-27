import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2259379 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 417811) (lf 51133398278171) (lf 3309861)) (node (lf 5301723147) (lf 1548449) (lf 15101206689) (lf 3514795)) (node (lf 10268893321) (lf 1053955576194228362) (lf 13429788191944845393964) (lf 113259898847256)) (node (lf 843815) (lf 1728595) (lf 2039929) (lf 843815))) (node (node (lf 7305658333200028598407) (lf 16443187381) (lf 53332555817037) (lf 3506487)) (node (lf 97316511015049) (lf 56630687899719) (lf 1612345848116068390) (lf 3178861)) (node (lf 119857237680266) (lf 14832738445) (lf 62129722499121) (lf 1785946)) (node (lf 15637815465) (lf 133605361344659) (lf 14020102025498824900668) (lf 15637815465))) (node (node (lf 5033287691) (lf 8120639529) (lf 121510733455517) (lf 3227973)) (node (lf 10403094675) (lf 963883583378350214) (lf 136905372803303) (lf 3309941)) (node (lf 6936696433977169445004) (lf 113813011087502) (lf 1666395641519816786) (lf 119861129461846)) (node (lf 11879686315) (lf 1761367) (lf 8658067553) (lf 11879686315))) (node (node (lf 15944059559947) (lf 4094074909) (lf 6510338135) (lf 3408215)) (node (lf 1677910035) (lf 58829979639883) (lf 1630362445917274154) (lf 3383707)) (node (lf 123705863938193) (lf 123709085573321) (lf 13724918087124272185396) (lf 131957099724906)) (node (lf 7583703081) (lf 16711868617) (lf 3211535) (lf 7583703081)))) (node (node (node (lf 9799024774) (lf 16241819827) (lf 12765570287955624935450) (lf 3408175)) (node (lf 113809185431687) (lf 12685090993) (lf 194620672491619) (lf 3342691)) (node (lf 6789122479188201341064) (lf 6241755211) (lf 132507057873069) (lf 136349643374616)) (node (lf 15436406918) (lf 63227623530515) (lf 1693423836756607032) (lf 15436406918))) (node (node (lf 40133852274697) (lf 9002857885867424759956) (lf 68725987057749) (lf 3309881)) (node (lf 6493974569610265067656) (lf 56630687883271) (lf 127558852821158) (lf 3285391)) (node (lf 51129505521691) (lf 44535523139655) (lf 13577380161131920359472) (lf 1966192)) (node (lf 1400875) (lf 6241820755) (lf 139104664527037) (lf 1400875))) (node (node (lf 9597722763) (lf 16711622837) (lf 139103322218709) (lf 3211591)) (node (lf 12013723795) (lf 5436416071) (lf 136904835915945) (lf 3408249)) (node (lf 8117414155484147122316) (lf 53331750412361) (lf 134706483716307) (lf 131956025983066)) (node (lf 11879686285) (lf 1540282755446259734) (lf 3162371) (lf 11879686285))) (node (node (lf 95118293049483) (lf 8389107741) (lf 6376054863) (lf 3539287)) (node (lf 118207768879251) (lf 12175328519691929477130) (lf 129758144512202) (lf 3506559)) (node (lf 15100813465) (lf 123709085573265) (lf 136905641320629) (lf 136355548954736)) (node (lf 11216124826914660876304) (lf 15101239449) (lf 3522835) (lf 11216124826914660876304)))) (node (node (node (lf 9597689991) (lf 4094074931) (lf 120410684874907) (lf 3522863)) (node (lf 1187857) (lf 178126521466952) (lf 15705358563) (lf 3506535)) (node (lf 6107144219) (lf 14027432139) (lf 139104396091597) (lf 123155772080156)) (node (lf 3825606697) (lf 63228026183699) (lf 16712016057) (lf 3825606697))) (node (node (lf 110511187435657) (lf 170428060811302) (lf 68725987057693) (lf 3473723)) (node (lf 7674638256168252850312) (lf 113812943986823) (lf 1908841) (lf 3457393)) (node (lf 51131384569877) (lf 12322848423588720590862) (lf 132506990739632) (lf 119860592590926)) (node (lf 876587) (lf 16443416787) (lf 139104597409980) (lf 876587))) (node (node (lf 10403045515) (lf 4094058523) (lf 139103322218653) (lf 3342667)) (node (lf 15944596496403) (lf 15638012103) (lf 1117024664621465800) (lf 3539321)) (node (lf 53328528777241) (lf 62128917192781) (lf 133605831098546) (lf 128657893703776)) (node (lf 3288653839) (lf 14430036119) (lf 3293443) (lf 3288653839))) (node (node (lf 112711552868493) (lf 12684992669) (lf 12986944728738600452128) (lf 3490139)) (node (lf 117657945956486) (lf 129207314784459) (lf 1941613) (lf 119856431841296)) (node (lf 1417385) (lf 132505178579089) (lf 139104933028053) (lf 1417385)) (node (lf 16174686377) (lf 16711950489) (lf 3490077) (lf 16174686377)))) (node (node (node (lf 13355835527) (lf 93091568025198314593337364) (lf 120960977551514) (lf 3359031)) (node (lf 44533509529617) (lf 14228750536) (lf 57731273482279) (lf 3441003)) (node (lf 120407060603027) (lf 14832771277) (lf 1135037413930401964) (lf 136349911810076)) (node (lf 12416524455) (lf 133605361361107) (lf 68727329366077) (lf 12416524455))) (node (node (lf 900812294652502150) (lf 1515577) (lf 123709890977997) (lf 3350935)) (node (lf 5570224147) (lf 118211393151111) (lf 66527500755017) (lf 3359091)) (node (lf 103914386186389) (lf 114363102478534) (lf 1085497268139327664) (lf 131955220676686)) (node (lf 4094042157) (lf 1745045) (lf 1056863) (lf 4094042157))) (node (node (lf 13624369291) (lf 172627352502298) (lf 8265136760400524181660) (lf 3539279)) (node (lf 117108525703317) (lf 1908937) (lf 1925227) (lf 3391869)) (node (lf 88521223381137) (lf 62128917192721) (lf 66528306159669) (lf 128658296356966)) (node (lf 166029477330958) (lf 14430150809) (lf 3482023) (lf 166029477330958))) (node (node (lf 1171471) (lf 139100905906333) (lf 12987084341976316379168) (lf 3408225)) (node (lf 10330428900450345598996) (lf 120410416439435) (lf 68727060930637) (lf 136349106503696)) (node (lf 1368103) (lf 132506252353681) (lf 1135043461982863540) (lf 1368103)) (node (lf 1466419) (lf 1117010369560772760) (lf 3293473) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 942131) (lf 51133398212635) (lf 3326245)) (node (lf 5301723143) (lf 1515697) (lf 123709823778976) (lf 3539297)) (node (lf 10268876937) (lf 1053962173263995018) (lf 13429788193594314162220) (lf 119856968712216)) (node (lf 127004935774343) (lf 50033618231379) (lf 70926621024313) (lf 127004935774343))) (node (node (lf 1122313) (lf 12685058197) (lf 68725987057755) (lf 3522871)) (node (lf 97317584773263) (lf 56630687948871) (lf 1612345298024710182) (lf 3244397)) (node (lf 119857170497674) (lf 15906480269) (lf 13577380161132188991568) (lf 1835104)) (node (lf 15637881001) (lf 981902380739747986) (lf 14020102025498824769596) (lf 15637881001))) (node (node (lf 2885902347) (lf 8120639513) (lf 139103053766861) (lf 3260741)) (node (lf 12013707411) (lf 1035941177416278150) (lf 132506789404873) (lf 3342709)) (node (lf 8117288054694580748428) (lf 1712209) (lf 1666395641519816754) (lf 123159932829786)) (node (lf 12684992683) (lf 52232641470487) (lf 8658034801) (lf 12684992683))) (node (node (lf 24740957921293) (lf 8389107765) (lf 6510338127) (lf 3424599)) (node (lf 5838675991) (lf 58829979607051) (lf 1630361895557480490) (lf 3408255)) (node (lf 15100813469) (lf 132505178595529) (lf 13724936103172250435636) (lf 136355146301546)) (node (lf 7583703057) (lf 14430052505) (lf 3244303) (lf 7583703057)))) (node (node (node (lf 1543626759) (lf 16241811602) (lf 12765570287405265141786) (lf 3440943)) (node (lf 79174434898054) (lf 103366442483872) (lf 194621209362531) (lf 3359079)) (node (lf 1269787) (lf 7315497035) (lf 139104127639757) (lf 1277980)) (node (lf 1384489) (lf 63228026216531) (lf 1693423836756508728) (lf 1384489))) (node (node (lf 84122371432583) (lf 3825623079) (lf 53332555767837) (lf 3359035)) (node (lf 7674566190327676371080) (lf 12027664488512367419398) (lf 1044962122311188646) (lf 3375473)) (node (lf 51129237069845) (lf 52232104534087) (lf 132507057856689) (lf 1982578)) (node (lf 368683) (lf 7852433491) (lf 139104664395965) (lf 368683))) (node (node (lf 10403029131) (lf 12416524441) (lf 123709890928797) (lf 3162443)) (node (lf 12013756563) (lf 7047028807) (lf 136905372803273) (lf 3424633)) (node (lf 8117414157133615890572) (lf 62128917192783) (lf 134156727894226) (lf 136354072559706)) (node (lf 15906250925) (lf 12617996332616565440534) (lf 3187075) (lf 15906250925))) (node (node (lf 112710479093899) (lf 11658900734476825231388) (lf 1843297) (lf 3359067)) (node (lf 118207768879239) (lf 120410416455883) (lf 129758144512170) (lf 3539327)) (node (lf 15100813457) (lf 132505178595473) (lf 139104664576213) (lf 138554572243056)) (node (lf 11879686289) (lf 16711852185) (lf 3490073) (lf 11879686289)))) (node (node (node (lf 13355786375) (lf 4094107701) (lf 120960977617098) (lf 3211569)) (node (lf 26940249612303) (lf 1679561) (lf 16242229475) (lf 3539303)) (node (lf 6107127827) (lf 14832738507) (lf 139104396091565) (lf 126454307012636)) (node (lf 7046832169) (lf 12470512453668838203410) (lf 136905574121656) (lf 7046832169))) (node (node (lf 110512261177481) (lf 170428060811286) (lf 68725718556701) (lf 3506491)) (node (lf 7674638256168252833928) (lf 127008023060679) (lf 66528037642343) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 12322848423038629232654) (lf 1085497268139327664) (lf 123159127523406)) (node (lf 129204227498123) (lf 14295916693) (lf 139104597278908) (lf 129204227498123))) (node (node (lf 11476787339) (lf 4093992987) (lf 139103053717661) (lf 3359055)) (node (lf 29139004497941) (lf 13490512009) (lf 1080992019110232232) (lf 3187075)) (node (lf 53328528777233) (lf 53331750395921) (lf 2007157) (lf 131956428636256)) (node (lf 2886000655) (lf 118211594469526) (lf 3326211) (lf 2886000655))) (node (node (lf 112711552966797) (lf 16980091053) (lf 12987084341976450695200) (lf 3539291)) (node (lf 117657878806662) (lf 120410282221707) (lf 68727060930667) (lf 123154966773776)) (node (lf 1482921) (lf 132506252353737) (lf 139104933028021) (lf 1482921)) (node (lf 132503030800529) (lf 16711753881) (lf 3522845) (lf 132503030800529)))) (node (node (node (lf 11208417415) (lf 12416622771) (lf 120410617757850) (lf 3408183)) (node (lf 82209907429028706310520840) (lf 1630279) (lf 57731273252903) (lf 3457387)) (node (lf 120407060603019) (lf 15906513101) (lf 1135039063399170220) (lf 138548935098396)) (node (lf 11342766217) (lf 133605361377491) (lf 68727329235005) (lf 11342766217))) (node (node (lf 900812294652559497) (lf 3825639449) (lf 139103322218715) (lf 3547567)) (node (lf 3422773267) (lf 127007486173319) (lf 66527500754985) (lf 3391859)) (node (lf 103914386186381) (lf 936862535504150670) (lf 1990771) (lf 133054732320846)) (node (lf 7315267629) (lf 16443482325) (lf 25636634718) (lf 7315267629))) (node (node (lf 13624500363) (lf 172627352436762) (lf 9298154428528259072156) (lf 3162451)) (node (lf 954862087250813074) (lf 1646729) (lf 59930564976683) (lf 3416479)) (node (lf 10805813401) (lf 123709085573325) (lf 68727329415221) (lf 131956831289446)) (node (lf 166029074677774) (lf 15101255881) (lf 3514795) (lf 166029074677774))) (node (node (lf 1140973575) (lf 1135011022027194524) (lf 15101305041) (lf 3440993)) (node (lf 10330428900450345598984) (lf 129206509461643) (lf 68727060930605) (lf 138548129792016)) (node (lf 335911) (lf 8265082710607389065360) (lf 1117027414004367540) (lf 335911)) (node (lf 434227) (lf 1117015867118911640) (lf 3178789) (lf 434227))))) (node (node (node (node (lf 1204359) (lf 133602810945683) (lf 12765570287955625001034) (lf 3457325)) (node (lf 9961593089371192508422) (lf 1515681) (lf 1859683) (lf 3162467)) (node (lf 12416393365) (lf 1679437) (lf 139104396091627) (lf 128653061865496)) (node (lf 11275657350) (lf 63227757764691) (lf 1693423836756607080) (lf 11275657350))) (node (node (lf 13745036271623) (lf 16443220149) (lf 53332555816989) (lf 3211577)) (node (lf 97316510998665) (lf 47834057990151) (lf 128108608643271) (lf 3309933)) (node (lf 1286173) (lf 8707854109071898132620) (lf 13577380161132188991536) (lf 1884262)) (node (lf 15637749897) (lf 1089988771796639890) (lf 14020102025498287898684) (lf 15637749897))) (node (node (lf 5033385995) (lf 11511308765289616048152) (lf 121510733389981) (lf 3293509)) (node (lf 14161191059) (lf 1035945575462789254) (lf 132506789404841) (lf 3252619)) (node (lf 8117414157133615939732) (lf 53331750412365) (lf 1666395641519685682) (lf 126458467762266)) (node (lf 11611234445) (lf 1540282755446358086) (lf 8658034785) (lf 11611234445))) (node (node (lf 86321394720907) (lf 4094009373) (lf 6376087639) (lf 3473751)) (node (lf 5838659603) (lf 12175256455500821782538) (lf 130307900334283) (lf 3441023)) (node (lf 10805780625) (lf 114912858284177) (lf 139104933028083) (lf 138554169589866)) (node (lf 62125695672337) (lf 16711868569) (lf 3375377) (lf 62125695672337)))) (node (node (node (lf 4764852231) (lf 1482805) (lf 121510733439179) (lf 3457327)) (node (lf 113259362508938) (lf 630857) (lf 194621209395299) (lf 3424615)) (node (lf 1946378259) (lf 6241787981) (lf 139104127639725) (lf 113260167282716)) (node (lf 3288670247) (lf 50033618214931) (lf 16712114409) (lf 3288670247))) (node (node (lf 92919001325703) (lf 3825623063) (lf 68725987057741) (lf 3391803)) (node (lf 7674638247921714299016) (lf 118211393167559) (lf 127558852591782) (lf 3408241)) (node (lf 51131384569883) (lf 12322848423588720623686) (lf 132506789224625) (lf 2031736)) (node (lf 7181017131) (lf 1745107) (lf 139104127525053) (lf 7181017131))) (node (node (lf 11476770955) (lf 16711622825) (lf 139103322218701) (lf 3244363)) (node (lf 14161240211) (lf 14027399367) (lf 136905372803241) (lf 3449251)) (node (lf 1318945) (lf 53331750412305) (lf 134156727894194) (lf 138553095848026)) (node (lf 15906349229) (lf 14430134471) (lf 3195139) (lf 15906349229))) (node (node (lf 95118293082253) (lf 12685058205) (lf 53332555735073) (lf 3391835)) (node (lf 83573018345606) (lf 129206509478091) (lf 129758144315562) (lf 1179664)) (node (lf 1008894837687255184) (lf 132506252353741) (lf 139104664576181) (lf 138555109113976)) (node (lf 16174686381) (lf 16711950537) (lf 3244315) (lf 16174686381)))) (node (node (node (lf 10134610055) (lf 7852204085) (lf 990912328639266970) (lf 3309873)) (node (lf 44532435656719) (lf 1745097) (lf 16242262243) (lf 3359083)) (node (lf 6107127819) (lf 15906480331) (lf 132507057627309) (lf 128653330300956)) (node (lf 7046897705) (lf 120410953392339) (lf 2072701) (lf 7046897705))) (node (node (lf 110512261243017) (lf 170428060712982) (lf 68725718491165) (lf 3522875)) (node (lf 1204243) (lf 127007083520135) (lf 62129454243913) (lf 3506545)) (node (lf 85837127663781805736280076) (lf 114912858300615) (lf 132506990543024) (lf 126457662455886)) (node (lf 11544125578) (lf 1810645) (lf 139104060407996) (lf 11544125578))) (node (node (lf 13624270987) (lf 3422904347) (lf 139103053652125) (lf 3457359)) (node (lf 86321931657363) (lf 1712329) (lf 1117020816129196200) (lf 3219847)) (node (lf 53328528744465) (lf 62128917192777) (lf 68727597867123) (lf 136354475212896)) (node (lf 166029477363750) (lf 15101255893) (lf 3350935) (lf 166029477363750))) (node (node (lf 918828891648401546) (lf 16980091037) (lf 106390194929471084095471648) (lf 3318163)) (node (lf 1253401) (lf 129206375243915) (lf 62129722712141) (lf 128652524994576)) (node (lf 1482925) (lf 123709085524113) (lf 139104664330421) (lf 1482925)) (node (lf 16174686353) (lf 1117015867253227720) (lf 3178785) (lf 16174686353)))) (node (node (node (lf 13355901063) (lf 12685058227) (lf 1810525) (lf 3424567)) (node (lf 82209907429036952849072140) (lf 47834058006599) (lf 1612345848116297798) (lf 3506539)) (node (lf 85772310036618) (lf 14027432077) (lf 1974385) (lf 1687630)) (node (lf 15637749927) (lf 120410953375891) (lf 68726792364093) (lf 15637749927))) (node (node (lf 1138699) (lf 8120639541) (lf 123709890977949) (lf 3178821)) (node (lf 5570256915) (lf 127008023044231) (lf 66528037642313) (lf 3424627)) (node (lf 103914386137229) (lf 114363102478478) (lf 64329148424243) (lf 136353267253326)) (node (lf 7315365933) (lf 14832803989) (lf 8658067577) (lf 7315365933))) (node (node (lf 7453250302387237781643) (lf 172626681348122) (lf 9298167940976408625308) (lf 3342675)) (node (lf 954862087519248530) (lf 15638012041) (lf 1630362445917470794) (lf 3441021)) (node (lf 123705863938201) (lf 132505178595533) (lf 68727597867093) (lf 136354877866086)) (node (lf 1450033) (lf 16711950551) (lf 3547567) (lf 1450033))) (node (node (lf 43431850270727) (lf 1548473) (lf 15101304993) (lf 3473761)) (node (lf 101715094462613) (lf 129207314768011) (lf 68726792233005) (lf 85772107743256)) (node (lf 6912548903) (lf 8855378520966094717072) (lf 1135041812513849524) (lf 6912548903)) (node (lf 7717953587) (lf 1794139) (lf 3195173) (lf 7717953587))))) (node (node (node (node (lf 1204363) (lf 12081062034) (lf 12765570287955625000986) (lf 3359023)) (node (lf 113809185431691) (lf 1450145) (lf 63229100089443) (lf 3309923)) (node (lf 12416393353) (lf 5436448843) (lf 132507057873101) (lf 131951596797976)) (node (lf 15436415143) (lf 63228026200147) (lf 13872528070710125199416) (lf 15436415143))) (node (node (lf 22541666230281) (lf 16443154581) (lf 68725718605853) (lf 3277113)) (node (lf 114910844559497) (lf 56630151012359) (lf 127558852821190) (lf 3342701)) (node (lf 33537319477275) (lf 1695823) (lf 13577380161132188794928) (lf 1917034)) (node (lf 8560118009301034123400) (lf 1089990970819895442) (lf 139104664527069) (lf 8560118009301034123400))) (node (node (lf 5033517067) (lf 12416622745) (lf 139103053766813) (lf 3342661)) (node (lf 10403111059) (lf 1646665) (lf 136904835915977) (lf 3375481)) (node (lf 8117414157133615939724) (lf 62127843434573) (lf 1666395090623021106) (lf 128657491050586)) (node (lf 15906218155) (lf 1540282755446358038) (lf 8657969249) (lf 15906218155))) (node (node (lf 112709673787531) (lf 8389107757) (lf 6376087631) (lf 3490135)) (node (lf 5838659591) (lf 12175328513094859710474) (lf 130307900137643) (lf 3473791)) (node (lf 123705863905425) (lf 132506252353743) (lf 136905641320661) (lf 133057014022256)) (node (lf 62125695639569) (lf 16711950549) (lf 3490065) (lf 62125695639569)))) (node (node (node (lf 4765048839) (lf 3825639475) (lf 121510733439131) (lf 3506479)) (node (lf 113259362508934) (lf 696397) (lf 133606435250403) (lf 3457383)) (node (lf 1946378251) (lf 7315529805) (lf 130307900154029) (lf 119857237147676)) (node (lf 3825541159) (lf 63227757748243) (lf 136905641238713) (lf 3825541159))) (node (node (lf 92919001391241) (lf 3422871575) (lf 53332555702301) (lf 3440955)) (node (lf 7674638256168252850316) (lf 127007486189767) (lf 127008761233574) (lf 3441009)) (node (lf 51131384602653) (lf 12322848423588720623630) (lf 132506990739664) (lf 2064508)) (node (lf 352267) (lf 14832804051) (lf 139104597410012) (lf 352267))) (node (node (lf 13624254603) (lf 16711622809) (lf 123709890863261) (lf 3293515)) (node (lf 14161436819) (lf 1646791) (lf 132506789159081) (lf 3473785)) (node (lf 18143888220177) (lf 62127843434513) (lf 134156727763122) (lf 126458870415456)) (node (lf 3288686631) (lf 14430134423) (lf 3227907) (lf 3288686631))) (node (node (lf 112710479126669) (lf 16980091061) (lf 12987084341976450695248) (lf 3473755)) (node (lf 117657945956498) (lf 113813212455051) (lf 129207784521898) (lf 113259361976336)) (node (lf 160532187676712) (lf 123709085556881) (lf 134706483601589) (lf 160532187676712)) (node (lf 11879653521) (lf 15101141145) (lf 3293467) (lf 11879653521)))) (node (node (node (lf 11208351879) (lf 7852236853) (lf 120960977617050) (lf 3391797)) (node (lf 44533509398543) (lf 1745101) (lf 1892455) (lf 3391851)) (node (lf 10404368996933625331722) (lf 13758980237) (lf 1080994218401956012) (lf 131951865233436)) (node (lf 11879653543) (lf 133605092925651) (lf 68727329366109) (lf 11879653543))) (node (node (lf 900812294115631238) (lf 170427658059798) (lf 123709890978005) (lf 3244349)) (node (lf 1812127763) (lf 127008023109831) (lf 62129454243881) (lf 3539313)) (node (lf 103914654638235) (lf 113813078204559) (lf 132506722107568) (lf 128656685744206)) (node (lf 3288703019) (lf 2007253) (lf 1139544861982818492) (lf 3288703019))) (node (node (lf 11476885643) (lf 172627352502314) (lf 9298167940976811344076) (lf 3490127)) (node (lf 99516339658901) (lf 15638077641) (lf 1117024664621220008) (lf 3375485)) (node (lf 1297054836503805968) (lf 53331750363153) (lf 66528306159701) (lf 138553498501216)) (node (lf 166029477363726) (lf 16711868629) (lf 3449251) (lf 166029477363726))) (node (node (lf 918828892453707914) (lf 139100905971869) (lf 12987084341976450596896) (lf 3375457)) (node (lf 31338296188951) (lf 129207314800843) (lf 68726792478765) (lf 131951059927056)) (node (lf 12081004712) (lf 132505178546321) (lf 1135043461982863572) (lf 12081004712)) (node (lf 1080961228892078224) (lf 1008923978503880856) (lf 3244321) (lf 1080961228892078224)))) (node (node (node (lf 13356032135) (lf 16443154611) (lf 53332555817045) (lf 3473719)) (node (lf 82209907429036952849072136) (lf 56630151028807) (lf 1612345848116297766) (lf 3539307)) (node (lf 119857237680274) (lf 15906611405) (lf 62129722695729) (lf 1753174)) (node (lf 11879653513) (lf 133605092909203) (lf 14020102025498824900700) (lf 11879653513))) (node (node (lf 1812062219) (lf 3825541145) (lf 139103053766869) (lf 3195205)) (node (lf 82814444134824463330082835) (lf 1035945575865450695) (lf 66528037642281) (lf 3539315)) (node (lf 121508719730837) (lf 114363102445710) (lf 63228563054643) (lf 138552290541646)) (node (lf 90673421238059478307651596) (lf 16443416725) (lf 8658067569) (lf 90673421238059478307651596))) (node (node (lf 1155085) (lf 1548349) (lf 6510338139) (lf 3359063)) (node (lf 1237015) (lf 1663051) (lf 1630362445917470762) (lf 3359103)) (node (lf 10805813393) (lf 114912858316945) (lf 68727597867061) (lf 138553901154406)) (node (lf 7583703085) (lf 15101255833) (lf 3383707) (lf 7583703085))) (node (node (lf 5301739535) (lf 1548465) (lf 123709890896033) (lf 3490145)) (node (lf 10268893333) (lf 981897982156300426) (lf 13429734148749316948012) (lf 1245208)) (node (lf 319495) (lf 8855446076609772716176) (lf 1135043461982617780) (lf 319495)) (node (lf 63225475784723) (lf 51133398278219) (lf 3227941) (lf 63225475784723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbe1a584630659 0xcf23b8c2d50531 0x1a2a3b9c341059a 0x1b34305468b8dc2) (w 0x22a3bbc68d0eeb 0xd7c19e477980a6 0x1df636686ca8ef7 0x1dfe36586cd0d5d)) (q (w 0x129a3c0c2d507f5 0xf8c14c4783891e 0x181e37086068f0b 0x11dc36586cd0cf5) (w 0x1b2e25985848cf7 0x1e1e2ef86df0b75 0x1b7a3c4c6e10d8d 0x16ec33b86df8dc2))) (q (q (w 0x1b1a3c6c4770f17 0x1b2c24e878f8d16 0x1b8431547918966 0x1ca41ac86ec8c57) (w 0x1e562ec868e8f27 0x16ec36fc6df0d8d 0x1e263c486188f2f 0x135a3ccc2f70825)) (q (w 0xc443b8479b833a 0xa623cec33f0ee3 0x179a3cfc35f06ca 0x6040ea45e78d02) (w 0x1e8e30386aa8f43 0xd023d2c6e90b75 0x117c390479d8f3a 0x6c40eb47a78e46)))) (q (q (q (w 0x157c13185a08f53 0x12fc29247ab8b7a 0x1dfc29247ad83c2 0x1ebe27984b30b16) (w 0xd7414c47b18b7a 0x81a3d9c2cd0586 0x141429747b58436 0x1ee613a81468f6f)) (q (w 0x120c3ddc3ad0ee1 0x153a3dec419082e 0x1b6c33c47bf8aca 0x177c36b46798db2) (w 0x1f0e13a872e8f83 0x19523e2c6810cfd 0x1a0432b46558d66 0x18723e3c60f0caf))) (q (q (w 0x119439045d78bae 0x19ae370866a8f93 0x176c31947cb8cee 0x1f3e36d862c8f9b) (w 0x1b5a3e6c7cd0ce1 0x175432347d18cd6 0xa623e9c6030522 0xadc19c47d586c2)) (q (w 0x1f5621c87d48faf 0x120a372c6e50b75 0xfa414c844d06b6 0x112414c47d987de) (w 0xbac20c47db889a 0xf643c247dd8886 0x1f7e21d87bc8f0b 0x47a3f0c5d90c19))))) (q (q (q (q (w 0xa6208fc121000e 0x11a438f412186b6 0x1b8430c47e38e3a 0x1f9e2ed86208fcb) (w 0x197a331c6cd0cc5 0x31c079465f8dc2 0x183435986e68fd3 0x1fae0ec860d8b76)) (q (w 0x764308c5dd0c21 0x1fbe22182988fdb 0x17f23f8c6db0db1 0x18960b786250daa) (w 0x176e2ed867f08e9 0x180a3f9c63d0521 0x1c8a2eac16f0baa 0x1f3c30d460388c2))) (q (q (w 0x1fde11b82590feb 0x15323fcc67908f1 0x1b8432947fb8aca 0x1ff61b987da8ca7) (w 0x19843ffc6db0cd9 0x20062de872e8cc3 0x200e39185c50e59 0x1d562e185c70ea9)) (q (w 0x1872402c5110a69 0x1dd60ec861d8eea 0x88c1de813f01b9 0xce402a808a81bb) (w 0xc4c14c413f867e 0x88e1ad84830672 0x104a3e4c7c90e3d 0x12cc250480785f2)))) (q (q (q (w 0x180e301871e9013 0x1cac405c4870e4d 0x203e3d98536901b 0x14da408c5150a5d) (w 0x1352409c197033a 0x205629a853105ae 0x1da2374c6810dd1 0x1d563aa87530b8a)) (q (w 0x205e16a82d90a6d 0xd0416a831106fd 0x17643584819867e 0x16427684949037) (w 0x1d5c2138742903b 0xc6c28d481f8e22 0x1a5637086949043 0x1dfc2c548238d8e))) (q (q (w 0xaec19f477f8a46 0x9a40d8825a904b 0x20a636686bc904f 0x1b8435c482b8c5e) (w 0xa62416c6ab0dc3 0x1b6c30d482f872a 0x1f063e086b89063 0x1dfa419c343067d)) (q (w 0x1dfe2dc84f30966 0x20d60ed861d0461 0x20d241bc61d03b5 0x172241ac2030362) (w 0x42fd88398da6 0x1554396483b82de 0x1aee36d86ba907b 0x162241fc6e10d8d)))))) (q (q (q (q (q (w 0x16e435c85df0d8e 0x8cc3c485888d73 0x16e435c85450786 0x1ae60d881da8787) (w 0x1cba420c2db006d 0x1724000483d907a 0xb3416245c98b96 0x177c30c82328b97)) (q (w 0x15122efc6c703f2 0x1e242c546198aaa 0x172c19e4843846a 0x1b6c30445cb8682) (w 0xa62316c62d108b 0x80c12e484786c6 0x17762ee86349093 0x16e421882690b45))) (q (q (w 0x212e12185888c6b 0x1b5a426c1810945 0x214612c884f8c56 0x13ba2ecc5d90c3d) (w 0xd0230fc05700b2 0x154277485385ee 0x15541e1485580a6 0xd640f1852890af)) (q (w 0x162a42dc5b910b3 0x1414275485d8966 0x1c8c231871c90bf 0x218e3d382f710c3) (w 0x16ca432c5530b5d 0x16ba433c55304be 0x10fc3f748698a0a 0x15ea435c4130fdf)))) (q (q (q (w 0x60441a486d876e 0x15042788864906b 0x21c62a985b290df 0x1acc34d4873883a) (w 0x16ba43ac6310d37 0x1a3a43bc5b5044a 0x176625182310bb2 0x1382347c20304b1)) (q (w 0x1b6c34b48798362 0x137a43ec61b10f7 0x16d243ac25b10ea 0x1b3434c487f89e2) (w 0x150427186bd8d7a 0x220e2ee82569103 0x216a442c4c30a5d 0x1e8c0eb48879036))) (q (q (w 0x216e0f1885b0f47 0x8c234bc8450d2d 0xeec2da48458302 0x196e369865a9113) (w 0x1cfa325c6d30c95 0x10dc3ea488b8aaa 0x223617b841a8fab 0x169242ec5b910b9)) (q (w 0xe6c20d488f89e6 0x224e27985269123 0xd02346c6cd0d19 0x10e414c46cd856e) (w 0x6c00f83d2912b 0x225e1da82988037 0xce244cc31905aa 0x68426a489b855a))))) (q (q (q (q (w 0xa6244ec52f0a6a 0xf6c14c489f876e 0xae41e948a187aa 0x187630e81d49147) (w 0xa62452c3ed0531 0x20c433648a7859e 0x162441f85448cdb 0xebc14c48318aaa)) (q (w 0x225621b88949153 0x8ca3f6c7ed0da1 0x21bc26e47f58fea 0x22ae34d84e090df) (w 0xce2090c3610241 0x1fb442e48ad86ce 0x80c3fa47ed8302 0x20e431e47f59092))) (q (q (w 0x20ea41cc2910002 0x15fa457c1fb0402 0x16ae2d588b1844a 0xa623f6c1e30fd9) (w 0x6c443a48b386e6 0xa4c14b83f8916b 0x1f4e3e9816e916f 0x16ba45cc2d50905)) (q (w 0xeb420948bb876e 0x187630e8236917b 0xb02019c0330531 0xd6423b48bf859e) (w 0x1ad634086b49183 0x105c461c3bb0a95 0xbdc19c48c58732 0x232621d85b2918f)))) (q (q (q (w 0x105a465c2cf07a5 0x472466c41b0626 0xdbc24148cf8196 0x1b7c2c448d182d6) (w 0x234e2aa86df8b76 0x1b8a46ac78b08e5 0x16ec20288d78ffe 0x117c2e0842311b3)) (q (w 0x101c336823291b7 0x12b2336c38b0406 0x16ba46ec2d7059a 0x16418048df839a) (w 0x1462470c4170826 0x7c429848e3863e 0x239e27984dc91cb 0x23a600982d30071))) (q (q (w 0x20e2475c4c10a6d 0xa621c6c38d0706 0x229241cc3ef07d2 0xdb445948ed87ce) (w 0x14bc0e588e29167 0x19ec2c548ef8a6e 0x4401c467b8966 0xf4a008c0b3015e)) (q (w 0x5c09f48f1856e 0x14419e48f3867e 0x1f2c23948f580b2 0x142c27447cb880e) (w 0x19fe35a867e91ef 0x1ad625a83550a45 0x1f9e11987e70ccd 0x12a247cc34b0a45))))))) (q (q (q (q (q (q (w 0xd2423b48fb898a 0x16ec374866691fb 0x23fe37185ba8dd3 0x2352480c43111a9) (w 0x1b6c37149038846 0x1b8e2dd86d98db2 0x191c14849058b3e 0x241e01581088c8f)) (q (w 0x23ea484c6d70b41 0x60e0bb851b0306 0x16ea3ecc1690fb1 0x23ee35986e78dce) (w 0x1692333c6810ccd 0x1baa36cc5bb0db2 0x16ec12e890b8bba 0x243e3cb86ca921b))) (q (q (w 0x1bac311c63b0c45 0x90c488c5bb0466 0x9a436c491381c6 0xa6c1a183388db3) (w 0xcf400c8338922b 0x1e2e3c5846e922f 0x228c15c80150681 0x14001811c9233)) (q (w 0x247613482589237 0x247e19c89170589 0x148c358c8fb0d61 0x1ba637483c491f7) (w 0x18f2490c3cd0671 0x18f614886850da6 0xa42491c4b30939 0xd2c3c546418c82)))) (q (q (q (w 0x12a400f82c08f17 0x12ba493c4a7124b 0x16ba3cdc4a70f36 0xbb448f49298aca) (w 0x24b614c81211257 0x24be17884390825 0x104a322c6450521 0x87c2bf493185e2)) (q (w 0x19c2499c54b0aa2 0xed420946718d02 0x96448585ba926b 0x24de21f85ae9217) (w 0x13ac274805b05fd 0x24ee22485ae9273 0x235c203493d8ad6 0xed424148d78b76))) (q (q (w 0x250621b8798927f 0x16ba4a1c4b10a61 0xa8c19649458fb6 0x2526151876e928f) (w 0x252e1ee858d124d 0x14ba4a6c84f0b45 0xeec2d5494f8982 0x1b2e2e186ca8b57)) (q (w 0x1eb2425c5c51095 0x170c3c847ad8b86 0x23062e388c08f23 0x1f2a481c45f1205) (w 0xa4c11147cb88be 0x19ee2e2867a8447 0x22e8c5d10001 0x173400045d38ba6))))) (q (q (q (q (w 0x62e780008b9b 0x5ba05fc5e9017d 0x17f40b745cf8bf6 0x17ee2ff816e8bd3) (w 0x6fa0b7c60102dd 0x185c10c41bf8c0a 0x17f631f82908433 0x16ea148c6430521)) (q (w 0x1b6c10c45bb8dd6 0x6fe35981be8433 0x17c22f5c6810bd5 0x18ec2f945f18d02) (w 0x2fe31d80be8be7 0x17322ffc6d30d09 0x1b542f445cd8daa 0x17f636a85fc8bd3))) (q (q (w 0x17ea000c6c50001 0x1b1432045fb8d8a 0xa4635482908c03 0x17e22f7c6750bdd) (w 0x19d432745f98cea 0x174633a85d08c0b 0x174a30bc6750c89 0x15c40e45d38c72)) (q (w 0x18ee2e089028c73 0xce231fc4650cd9 0xa1c29a46418536 0x2415e83a28c87) (w 0xb844a34645819e 0x5c426a85368c9f 0x2274336c5190396 0x1a06088891c8ceb)))) (q (q (q (w 0x1532342c2810b65 0x14d2354c3a3019e 0x144444e46b3863e 0x1b4e175891e8d8b) (w 0x230a36ac6230465 0xec42a846db875e 0x15418146eb8a9a 0x230e19f8339103b)) (q (w 0x14bc29b81cb0a31 0x247614084829207 0x145a4a3c21d040d 0x254e2d98951839a) (w 0x1f44204493b9276 0x9a421381110b4a 0x255647984ac8fa3 0x1a224abc4850aa1))) (q (q (w 0x256e24589598ba6 0x113c1b781610905 0x25760b1848282c3 0x7e44afc3810a9d) (w 0x258e14085b492c3 0xe044ab49658a22 0xe0420b495783f2 0xc4420949678216)) (q (w 0x25ae15e83d292d3 0x15400182c5067d 0x1a0429e840692db 0xec42d9496f8b46) (w 0x25ce0e3851a92e3 0x25de274897589de 0x15024bcc0e3078d 0x141449c497b8aa6)))))) (q (q (q (q (q (w 0x13fc30b86a492fb 0x256424444ff837a 0x1b2c41188e68d4b 0x120a411c555090e) (w 0x13e43e9497f8686 0x13cc29144fb89f6 0x260e2ee86809303 0x15c44a9c9530b5d)) (q (w 0x25de17b8976930b 0x25be213811112dd 0x15ea4c3c2250b69 0x30406d4989844a) (w 0x16d206dc14b028e 0x13a24c4c5af1312 0x9d42da498b8626 0x263e13a85b2931b))) (q (q (w 0x263246cc2e111b1 0x7d429a499189e2 0xa624cac5051327 0x16d44cbc45308aa) (w 0x266e24285469333 0x22ea4cec5d50d4d 0x267e4c488bb876a 0x129a4d0c4f30b3d)) (q (w 0x14ba4d1c2b30986 0x14c24d2c2d1059a 0x14da4d3c53505ae 0x26ae25889a983ea) (w 0xcca4d6c48f1265 0xa9615283c90016 0x152a4d7c48f09d1 0xcb24d8c56b072e)))) (q (q (q (w 0x174a184c30d0612 0xcc419680410016 0x26ce13785b2861b 0xf141e480b90725) (w 0xe4c186865c936b 0xc361e283c90172 0xe4e08d82fd0831 0x197628382f109d1)) (q (w 0xba24dbc26d02ed 0x26e6198832d0082 0x14ba4ddc1f50515 0x1b6c49949bd8b4e) (w 0x27060cb8184937f 0x81a4d0c5551341 0xb4425449c3843e 0x9bc2d849c5895e))) (q (q (w 0x26bc1898938938f 0xb643db49c9891e 0x3341d249cb85aa 0xbc449789cd8832) (w 0x168a4e7c2970872 0x22cc24149d18dc6 0x275616c890293a7 0x1e0a4ebc2d90a5d)) (q (w 0x1c1d149d9859e 0x13e429149db85fe 0x27761ea89d289f3 0x277e14984c31205) (w 0x278618d82971311 0x10624f1c5111311 0xe9400380cd0602 0x110414c49e591c2))))) (q (q (q (q (w 0xc7c4b949e7888a 0x1e924b9c4e909de 0x19e42d245db8bb6 0x19e6218826908ea) (w 0x16ba00fc01f0309 0xb7c43749e98a22 0x21be20b84190702 0x7e254801f094d)) (q (w 0x27ae28383710a5d 0x13a24f6c3810825 0x132c14c49ef8a0e 0xf841eb829893e3) (w 0x143c02b81b493e7 0x129a287c4e909de 0x10a423749f5898e 0x129c167892693ef))) (q (q (w 0xfcc1f5829893f3 0x27f6283852e93f7 0xa624e6c9cd0825 0x105a4ffc5b50a16) (w 0xd2c3c64a018232 0x23de17888f69407 0x143413cc2790b69 0x281e45987b6940b)) (q (w 0x14d24fec8b313f9 0x1fbc4944a098686 0x283616a89de9417 0x283e18f83150825) (w 0xa6231ec63d0915 0xd2c4c04a118632 0x284e03680a89303 0x152a50ac5130b61)))) (q (q (q (w 0xb7c32046a98d52 0x25be134896e8c83 0x25dc4b982971399 0x1e641d689cc92ef) (w 0x28662838298942f 0x247a50dc2b7094d 0x1e6250ec339059e 0xbac4e64a1f875a)) (q (w 0x288e17682989443 0x6d2512c3f307d6 0x192c1734a27838e 0x14342d84a298fe6) (w 0xeec1d887989457 0x26164c28298945b 0x10624bbc2f712ed 0x142c4c44a2f93ce))) (q (q (w 0x14c19e4a318532 0x28d617d84ef1467 0xce250fc3b5143d 0xbb44f74a37855e) (w 0x28e600b818493df 0x104a51dc5550b45 0x17f43244335866a 0x192614a84588bfb)) (q (w 0x5f625d817d093d 0x158251ec22b0b0d 0x225a2b0c6170d82 0xb643cd46c18626) (w 0x29060658416947f 0x1dea521c3990a9e 0xc54297477b85da 0x291e1b589a8948b)))))))) (q (q (q (q (q (q (q (w 0x2872524c2ed0671 0xd744234a25944a 0xd8c2658902908f 0xd8c44d4a4b8532) (w 0x24ae149892a949b 0x14144e588bb0531 0x1f5c40e833e949f 0xa5c1fa481d856e)) (q (w 0xab44614a518526 0xc543364a538526 0x291652289028cdb 0x2392336c66d1139) (w 0x14144d34a55898a 0x22a618988a894af 0x280252cc4c1003d 0xeb41d34a018742))) (q (q (w 0x33406388f094b7 0x28fe51f84a694bb 0x6124f1c29713c5 0xabc4fa4a5f8036) (w 0x298618d829893eb 0x16cc2d7831b12a1 0x298e18a833892a3 0xf1a33fc67f0a51)) (q (w 0x1f3412d4a658716 0x288621c8a208f9b 0x28c2533c4911265 0xb3c4614a318fb6) (w 0xb3c4e588c294d3 0x1e5c2c54a6b8526 0x29b61f388b28f2f 0x120c537c3ed0fb5)))) (q (q (q (w 0x29ce2b685b294e3 0x1a7253ac56d0b61 0x177412d469d8cae 0x29e6311823494ef) (w 0x29ee14c831f0a5d 0x23b231fc0e30c7d 0xa1c40b4a7d86b6 0x2a060e585b094ff)) (q (w 0x164c2bec3b70af9 0x157c2ae84fa9507 0x2a1618b80748abf 0x1e6a543c111080d) (w 0x123c2774a89891e 0x2a3613485a49517 0x228c15c83ad0f39 0x12f425f84fa951f))) (q (q (w 0x113c2258298897b 0x20161b88804897f 0x2702548c4490b69 0xedc52149c1802e) (w 0x23c2521c8c3076a 0xfec1fa80e9073e 0x290e14b8a4287eb 0x10943e543f587ea)) (q (w 0xedc1d6854a8f97 0x16ca54ac48f1527 0xbdc50b4a97843a 0x10640668412942f) (w 0x2a6e4e084a89533 0x2a761f389fd11d9 0xfe2504c4f11411 0xda42414a9f9172))))) (q (q (q (q (w 0x2bc0cf88e89543 0x1e3c25040ab8156 0x3040a548e98b16 0xb7400840c1828e) (w 0x1b2a551c0b3034a 0x123c4ba4aa58efa 0xb6414c4975935e 0x2aa60888826954f)) (q (w 0x148a555c2af0531 0x195c1a3832d0616 0xd1e34586ab0d22 0x1762556c1750369) (w 0x31c1e9829b0302 0xbe43018125023a 0x121c3d3841110c2 0x176610188630e4e))) (q (q (w 0x228c06f81b10fe9 0x176438581190012 0x90c20882f90216 0x1e1437f89f30e5a) (w 0x180c3d3886105d6 0x1b522ecc8630e4e 0x212c45186d101be 0x7e406585530012)) (q (w 0x176439585510a96 0xbe443184970922 0x27cc39682430822 0x218417587850dfe) (w 0x153a2ecc6030f4e 0x12c41db858b0bbe 0x12bc256879d092a 0x37c004801b002a)))) (q (q (q (w 0x1c944788a5d056e 0x1cb437f82430bb2 0xbe420889f30f0a 0x180c2dc886305d6) (w 0x216a00dc7a710c2 0xc6c27687290352 0xa6424a84b106ba 0xb5425784ad0dda)) (q (w 0x5c044839b072a 0x1e402880091232 0x29743eb82b70682 0x17663d388610c06) (w 0x231c27482d514c1 0x1ca40f187a88dab 0x22414c86ed06ba 0x245c1a082d500f2))) (q (q (w 0xe6c24986d50e4e 0xae445183950bb2 0x1fd630188610f4e 0x224c2a088650e5d) (w 0x1ade2dc86b70d7e 0x1ada42dc1530e15 0x78c36a8727101a 0x1ca439284930c22)) (q (w 0xd7418d85d90fea 0x22414c84190dda 0xd041a182d51132 0xe6c1ca872b122e) (w 0x180c15c88a30702 0x1fd639187a710c2 0x16d42ee825f04b5 0x22c19e46b78d6e)))))) (q (q (q (q (q (w 0xf4c44c833490cb 0x16940fc8850866b 0xe5449a48518a9e 0x297630187a70532) (w 0x2264557c01b082d 0xa641ca872314ba 0xd7c1b287a70c06 0x31c0044a5d90c2)) (q (w 0x20f43c84ab1882a 0xa62559c72d090e 0x1e9a49ac7a7126a 0x9a445a4ab58826) (w 0x228c00a833a916b 0x213c4474ab78572 0x42c2dc8269104e 0x96c2a9894c9573))) (q (q (w 0x24065854f04d2 0x13b447a84930352 0x42c55c872712e6 0x279c18f870b0836) (w 0x1cbc49a8ab5083a 0x1f5c3d385b910d6 0x218452e8ab70e52 0x2184301889b0c06)) (q (w 0x20a44bd493594ba 0x1cbc12f86990b66 0x6c445a887509be 0x46c192870b09e2) (w 0x103e1c0810b081e 0x297443080870679 0xae4044833a90eb 0x22d620d87a68677)))) (q (q (q (w 0x12740ee84b10a65 0x1f843ca880d03ae 0x209c24886310aa2 0x14ce39284d90362) (w 0x154c31586d70c69 0x124c0d4854f04b6 0x1c9c287863589da 0xed414c831f0a66)) (q (w 0x46438582690826 0x1cbc45a810b0196 0xa6c156807910d6 0xe7449a8339067a) (w 0x21843eb87230f4e 0x22287c60314ba 0x180c19d850f10ea 0xcfa19dca5d10c2))) (q (q (w 0x1c8a287c2b90112 0x105a299c33b0036 0xed420b48758fde 0x253617589358532) (w 0xe7419f82ad0a66 0xbe452e850f0012 0x1e9c30188610676 0x153c0b9857e8a67)) (q (w 0x129c2568495030a 0x212e363884a92f7 0x31c43189d51299 0x14cc19b83d305d6) (w 0x29742878009073a 0x1e9c19d82f90c06 0x7d440b494d90c2 0xf4c063894d10ea))))) (q (q (q (q (w 0x241ce8533066e 0xbe452e86030a1e 0x14ce43087a70676 0x5e4271887d0469) (w 0x253651f84ad090a 0x20d455bc5510e55 0x6c44a687250922 0xb7c52e833f00f2)) (q (w 0x37c29988630e4e 0xbac30189f307a6 0x20d63d388610676 0x143c41a80c90011) (w 0xf4c17c8a5d0486 0xbac30189f30e5a 0x1bfc3d388610676 0x218415683e305b2))) (q (q (w 0x1aec43748358c06 0x27cc396486f90f6 0x2255cc4b3129b 0x20d41ce8abb8a1e) (w 0x1e9c17c8a5d0c06 0x2aba41ac33b10c2 0x20d414c87ef072a 0xcec17587230c06)) (q (w 0x1caa41ac8610f4e 0x32c2a889f31566 0x1a344264ab3873a 0x231440688e70d32) (w 0x124400482991566 0xadc15c82ad0e4a 0xbac16f86030536 0x1cbc43087a705f2)))) (q (q (q (w 0x1c9c2998729106a 0x2ada462c33b10c6 0x27cc064872d1046 0x124455d839d07a6) (w 0xb7c52e8603092e 0x21843d382f905d6 0x1ca419d88630e4e 0x231441a872f0a66)) (q (w 0xfd416c897a9567 0x32451f84951486 0x241ce83d313e6 0x1e9c43086030a1e) (w 0xfd4559872487eb 0xbe42998835118a 0x297419d886305d6 0x1dfa19dc7a710c2))) (q (q (w 0x275433643f586b2 0xce430189f30a67 0x2464558477f90c2 0x20d63d388610c06) (w 0x1ca43bf8899155e 0x1c8c3d3824307ea 0x1c9c397833b0dda 0x27cc39683d3092e)) (q (w 0xfd630187850dfe 0xd0444c80510829 0xfd43bfc2f90672 0x20d21fac7a710c2) (w 0xbac19c877f1132 0x218430183d307ea 0x1fe444743f58f4e 0x226443247f986b2))))))) (q (q (q (q (q (q (w 0xfd415c833b156a 0x23d241ac8610c06 0x20d443088b51132 0x1e9c4308835100e) (w 0xab41758896906b 0x180c1fa87a7106a 0x20d43918aaf10c2 0x80c2a143f58f4e)) (q (w 0x15044168522906b 0x16e4396883d0966 0x21961b18338905b 0x127434986110f51) (w 0x23bc29a84b103ba 0xcf420c8079063e 0x1ecc14c82ef11ea 0xa6c15c82ad0012))) (q (q (w 0xe541ce8727092e 0x1e9c1fa839b101a 0x14ca24ec8610c06 0x1e9c19c82eb1496) (w 0x218424e884710c2 0x1e9c1fa8395092e 0x543fa449d8c06 0x9a421887f88a67)) (q (w 0x240aa811b0e16 0xf3c1f287f50dfe 0x27cc17583190832 0x1bb439188610b72) (w 0x1e9c1ce872f0676 0xce2349c7290c06 0x27cc3d3886105d6 0x1bb41ac882d0d26)))) (q (q (q (w 0x1cbc27987230676 0x203424e87290e4e 0x180c3d3839b0e56 0xfd41e683f50702) (w 0xc6c51a43f58c06 0xae415680090532 0x218c43084e90c06 0x20845268298893b)) (q (w 0x71c24e88c70636 0xe5424984e909de 0x2184301839d0736 0x231a349c8630f4e) (w 0x21423fac7991132 0x13b424984f104d2 0x24516805709de 0xcd418c80c70532))) (q (q (w 0x42c20e89190b72 0x279c38588630836 0x1e6430187f5055a 0x13a2063c7a710c2) (w 0x9a414c8a0f0c6a 0x23d400480cb076a 0xab44f3870b018e 0x246420d810b0fea)) (q (w 0xfd443186930f32 0x1e9c43086030e5e 0x21aa063c4970e46 0x1b5219ac7f5055a) (w 0xe6c1ca8493093a 0x180c4318335073a 0x11e219ac7a710c2 0x78c3d4860f0f8a))))) (q (q (q (q (w 0xd8c385872902a6 0x106414c841d088e 0x14cc00480510fba 0xce41a0834300f2) (w 0x1bb439188610b72 0xe541ce87270676 0x31c19a86030f4e 0x17ec32643f5892e)) (q (w 0x18d62788526893b 0xc6c39481e30d6d 0xe0420783430f66 0x10640d8804b0216) (w 0x1cac393833b0dda 0x125c19a839b101a 0x1fbc1ce82b90012 0xfd41568299018e))) (q (q (w 0x1e9c301839510c2 0x154c0d8888087eb 0x78c29384f10b5e 0x1ea2207c5b906b2) (w 0xcfc03c881703ba 0x1ab4207872906c6 0xa64156886f0c12 0xb7c1758411081a)) (q (w 0xe54395880d07ea 0x218430183810736 0x1e9c19d86ed0e46 0x125c06383350e4e) (w 0x1e9c5578412866b 0xcfc00a813e87eb 0x103e15683631196 0x180c20787ef07e9)))) (q (q (q (w 0x1e9c19d872310c2 0x1c8a207c335018e 0x19f219ac33507ea 0x54c23c8ab9110e) (w 0x107422184470e16 0x103c3948359066a 0x1c8c3d386030b72 0x31e063833b0dda)) (q (w 0x1fbc44c82d912a9 0xadc19d872307ea 0x180c43080c70e4a 0x268c51f43358f4e) (w 0xbac24a89f30532 0x31c39282b710c6 0x180c1ca839b10c2 0x226420c43f58f4e))) (q (q (w 0x180c1fa87d70bb2 0x31c392872310c2 0x18d219ac3350f4e 0x125430384ed0d56) (w 0x1ca450d81e303b2 0x1b441218a78881f 0x20f437f80df0b0a 0x27cc3c288f10e5a)) (q (w 0x12bc258817907ea 0x16e43958495094e 0x180c0638725056e 0x1e9c1758863066a) (w 0x154c42543f590c2 0x32411a854f0fca 0x54256800902f2 0xa643ce824305b2)))))) (q (q (q (q (q (w 0x37c39686ff076a 0x6c4f98785082e 0xbe41fa839b11e2 0xadc39187a705d6) (w 0x180c43080c70e4a 0x241ce8414802b 0x1f5c3d380171132 0x218430182b70682)) (q (w 0x31c39280150bb2 0xe74004401b8e46 0x12bc24a87f50a66 0x218415b83410036) (w 0x31c39285d91122 0x180c3d380150e46 0xc7c4f3845c8037 0x1fd42768419072a))) (q (q (w 0xcd446e84af092a 0x1c8c2ec88910fae 0xd0400d80530f4e 0x1c9430182b7002a) (w 0x103a19ac861018e 0xc6414c8a4d05ae 0x1e43eb83430832 0x16e444882b70682)) (q (w 0x1c8c2ec833b0dda 0xd0400d80530f4e 0x1c9430182b7002a 0xcd40bc8861018e) (w 0x541ca877e802b 0x31c39282b70036 0x563d388610c06 0x1e8a00dc2f90831)))) (q (q (q (w 0xdea029c8930362 0xebc50840c78622 0x152a19ac41b0832 0xcfa19dc5511386) (w 0x13dc2d0437b8f76 0xf4c16782c2875f 0xfd61cd85508587 0xe6c2a5821f0aa1)) (q (w 0x103c1038550881f 0x233449a440f8736 0x12bc0ce81848823 0x18b412d445d894e) (w 0x14ce1d688a288f3 0x13a22ecc62d04ad 0x12b2301c4ef144e 0x232c208462d85b2))) (q (q (w 0x1a4e15b84ae8c9b 0xd0419e82cd0669 0x1ade15b845c8d5b 0x116236ac3810a8d) (w 0x1dfe2d985b1063e 0x15123d1c4870a81 0x17f415547a78406 0xdfe18c837e8557)) (q (w 0x15122fec78f10b9 0x18440ea45458d76 0x1ece10182308f1f 0xadc366837b11e1) (w 0x1eee15b84ac86f7 0x12ba2ecc5d903b5 0x104200cc0170032 0x1342208c3d30566))))) (q (q (q (q (w 0x80c42b44d185b2 0x1fd60c0874e8fcb 0x1fe614c839910e9 0xd8c48182d1067d) (w 0x10fc4b88874905b 0x12c429b484b852a 0x98c12b48518686 0xabc316485783f6)) (q (w 0x218615787da8c5b 0x120a431c8171431 0x21d600a886f94fa 0xb12440c2d10589) (w 0x18c41d4887859e 0x121c2a1406180c2 0x1ed45538592916b 0x23162a6854b019e))) (q (q (w 0x251c2d849198aca 0x2a4c48c49358a16 0x15342a580cf126a 0x2a4c46249198aca) (w 0x13ac18a84ee918b 0x11741e682c0926b 0x6d44aac003146a 0xa4c18d850709a6)) (q (w 0x24d4103817502e6 0xbd40da44d3819e 0x5d42c984d309d2 0x231449a82070f6a) (w 0x134e2a6854b019e 0x1c74462c07f0dd9 0x25ee1a7852892e3 0x11ca4e1c06f0165)))) (q (q (q (w 0x14242754a118862 0x290e2df85229433 0x16ea47cc5c711f1 0x17fc24648839106) (w 0x14dc18d85189497 0x22242bd45198a62 0xd6439c45798af2 0x109438d457b869a)) (q (w 0x1c405948898846 0x297616c84d480e3 0x19ea53cc8b30a6d 0xcba33dc15506b2) (w 0x14142984aa78ca6 0x1754344848a955f 0xb0e1cf82c29563 0xc0620d88cd0601))) (q (q (w 0x222438784310e99 0x1cee445873a9113 0x12ba445c5650b61 0xc7c28b4ab3890a) (w 0x257e2a9895e956b 0x2ae6149829508b5 0x22e240fc889103d 0x13cc39348899572)) (q (w 0x16c455a85b29573 0xdbc1ba8298956b 0x2aee0e3817686df 0xc643ed87ef08b1) (w 0x2255ec3bb132e 0x11d255fc0870112 0x86c2a64ac18696 0x12cc29242218442))))))))) (q (q (q (q (q (q (q (q (w 0x2b161e987e29587 0x2b1e14a88b313bd 0x6660cc81970515 0x2b2628981ed134d) (w 0x261e282898710d1 0x2af62d88abd0b69 0x2af2565c4c10a61 0x2b262898ac904e6)) (q (w 0x226412689bd0b25 0x14142d849bd899a 0x2b3e2c689b2959b 0xed414c8511138d) (w 0x132c2c68177159e 0x9242c949c7899a 0x26f40bb4acf8ae6 0x164a4dec9c7159e))) (q (q (w 0x7c429b4acf849a 0xa642b88ace95a3 0xb540f885310a22 0x271e4e3817715a2) (w 0x26f44e385731365 0x26f615788c29367 0x10224e3c2e10e41 0xddc14c4ad185c2)) (q (w 0x16fc27988fa95a7 0x9de13b85b291f7 0x135a56ac48f09a5 0x6c426f4ad785b2) (w 0x2b6e211872095b3 0x180a4ecc2d913b1 0x15a456ec207000e 0x2b7e247854b0aa2)))) (q (q (q (w 0x1ba24aac9550011 0xe044aa83a10f92 0xc6c38f848f15be 0x26bc285872f0b7e) (w 0x1ca454a829905da 0x123c54a829913de 0xabc15d82b70536 0x1b5c32f83c48dd3)) (q (w 0x52438584270b3e 0xe8406687210f92 0x224aac3810e3e 0x8944aa4ae1946a) (w 0x31435485530afe 0x1cbc4998ae10742 0xc7c191831b0a16 0x1ca44d785c309e2))) (q (q (w 0x123c14b89ef05da 0x97c0a449558e5a 0x123c56e49ef8e16 0x2b8626b801e95bb) (w 0x1ba44aa8a950531 0xa6c15b82bb055e 0x255602d81b48dd3 0xbfc2da82971265)) (q (w 0xb4416084111392 0x25540b881c3003e 0x1406780cb0192 0x16c27386e9091e) (w 0x1aa42b6820695c7 0xbfc14b86451266 0x16c5718009057a 0x81a322c48f0dd2))))) (q (q (q (q (w 0xa641cc854b0ade 0x2415a864505e2 0x191602d848f15c6 0x2b8e16080050745) (w 0x2b9615e839f0011 0x2b9e14c82f115c5 0xad449c83a10011 0x1bac5728ae70526)) (q (w 0x139c02d86450aa2 0x22322c6e9091e 0x276e4ed83a105fa 0x81a574c7c703b1) (w 0x29040044aeb800e 0x87c2d38aeb05fe 0x276c2a585511266 0x1ba414a82b3056a))) (q (q (w 0x123c322893509d6 0x32420882c0856b 0x135a208c0050196 0x60c49381711432) (w 0x15ac2088009057a 0xbf41cc854b0ade 0xa6437584eb0dd2 0x123c3228935056a)) (q (w 0x168421389ee8307 0x16f43c386d70b3e 0x152c3978553077e 0x16416083971362) (w 0xbfc2338003009e 0xa6436d81830e42 0x13ac49a84f1056a 0x1ba438e848f0c8a)))) (q (q (q (w 0x15bc56e41838e5a 0x123c37583970a96 0xbf60b98ae0856b 0xbf42bf82070a99) (w 0xad414c85070a16 0x1ba400180070582 0xad62478183135e 0x123c2778a27135d)) (q (w 0xad60c182b505fb 0x7544b881dd0159 0x14dc39442ff83b6 0x1bb44628331069e) (w 0x65c00f43bf815a 0x183c32b83bf0823 0xa6c42a804d05fe 0x60c27781a90e3a))) (q (q (w 0x1f8c16982d1059a 0x27140bc82b30dd2 0x60c17e848f056a 0x26bc2648aba8307) (w 0xa645738927126a 0x1ba42478ae5059e 0xad60c185690ace 0x1962166cadf0305)) (q (w 0x5243b7870b1306 0xf7406580c30e46 0x1c7414d82c10012 0x1410340c383f2) (w 0x1ca40da81c30186 0xc5418b8721129e 0xb7c17883110626 0x1ba414c8935059a)))))) (q (q (q (q (q (w 0x15440c185690ace 0x1cbc15a82cf091e 0x52606782068187 0x30e0c180c315a9) (w 0x81a15ac48f1231 0xad406180070ad2 0x60c24784d30306 0xefc3e382fe859b)) (q (w 0x5dc41081970336 0x1c740d481c7009a 0xacc4ed41c782f2 0x1ba427789350532) (w 0x60c15a80c30006 0x123c16686eb0aa2 0xa4c4a5801485a7 0x1ba414d8975038e))) (q (q (w 0x12a402d89af10aa 0xb4c0d981770992 0x15342b482b50186 0x71e2478183059a) (w 0x71a17ec8170531 0x1324254819710c6 0x16c0d989af02ee 0x1534375856905a6)) (q (w 0x60c15a80c3059a 0x130c14c40c3891e 0xc22e41838a0e 0x289c0d9c0c3091e) (w 0xb360d98aac838f 0x15fa169c00508b9 0x5242a686eb0b1a 0x1e0c24782cd0b2a)))) (q (q (q (w 0xb4c10342ff8186 0x101420e85b485a7 0x1ca42e187a50ce2 0x70c0e389af05be) (w 0xe7c3e4872d0702 0x153417f872f0aca 0xb4c2a883a10e42 0x12bc0ce82cd02ee)) (q (w 0xefe0618783091e 0x1c8a2b7cac90a69 0xd6438e86ff0fb2 0x161c294897b0486) (w 0x182c303877d0d56 0x2b437681e303aa 0xb5c16e80090032 0x1ca426b83bf0b86))) (q (q (w 0x1cbc2b2872d0ade 0x15342a8855305fe 0x5dc0e081c505a6 0x6a40d981c7059a) (w 0x12bc0ce81790962 0x2b60618783091e 0x30c15a8505147d 0x6ce24780ad09d6)) (q (w 0x153424780c305a5 0x67426b82950afe 0x5d40618783095e 0x13ac0d989350a36) (w 0x134a0cec48f015a 0x1e0c26382990ace 0x123c05689350186 0x2a540c1419d833a))))) (q (q (q (q (w 0x13ac0618783033a 0x1f4a056c48f015a 0xdf2013c029004e 0x26da014c295052e) (w 0xa4c41c40c384e2 0x6ce0f68176833b 0xde44b841c583e2 0x9240bb41c786ce)) (q (w 0x1caa169c24d059b 0xa4c41642d7815a 0xa4c181877285ff 0x131e2668518877f) (w 0x1aac20e887f0a4d 0x146e1a587870f16 0x1da13bc56d04ed 0x113c41c4567809e))) (q (q (w 0x181e1ea81208adf 0x10e4450460b8906 0x22cc1b781f68c8b 0x1dbe2a982288dd3) (w 0x227a3e9c5750531 0x226455e85b30636 0x13c542482185aa 0x20b62b58936809f)) (q (w 0x28ea431c5bf1125 0x16fc44748938b7a 0x11962328a64911f 0x27da327c4670c9d) (w 0xb54535489f88c2 0x24de2e38ac0924f 0x2602111c2970445 0x5c4263494b8b8e)))) (q (q (q (w 0x243e2e1890e898f 0xa92469c5bd11a5 0xa4c36942a588d2 0x1e2e2e3878a8da7) (w 0x23a28dc4630a35 0x3c2046c08d0006 0x1ad2047c0ef000a 0x170444f40ef8b8e)) (q (w 0x1186230897881e3 0x268235ac463126d 0x118c3c5489f8b86 0x236623388d88f17) (w 0x14a33cc5c10cf1 0x171c28d40538b7e 0x1bac2bf854c8a37 0x25e620e8416926f))) (q (q (w 0x24963c1848f1249 0x1ab24bdc487093d 0xa8c250498185ee 0x12a44e284d69307) (w 0x1c8c0b586ec9343 0x276e1a5834f136f 0x2556275895509d1 0x1cca03ec07d013d)) (q (w 0x1cb204fc6f3069e 0x27be25884b30b26 0x172a4fbc2691125 0x138a50cc00305f6) (w 0xd9c0b64a2785c2 0x15e450a416d86d6 0x113c4504a158a26 0x290625985869477))))))) (q (q (q (q (q (q (w 0x4cc06880d300c1 0xb3c44b4135826a 0x78c3764a6587a6 0x25e61c0897894d7) (w 0x1b8e2de86e31125 0x1b5c203895f0b45 0x101e3d287870ce2 0xc324afc2a30e39)) (q (w 0x2b4393430d8546 0x13245414a858e56 0x38c4214aad849a 0x80c11948438486) (w 0x164c56782cc9577 0x237e46f85b2859b 0x14c239ac1810e69 0x14da560c5930b52))) (q (q (w 0x7c42668ac99042 0x144455e8534959f 0x2b762b8829915ab 0x16c42d98511112d) (w 0x2b2656484cb15ba 0x2b242d8852b0b25 0x2b6435e854295bb 0x5da35ec203090e)) (q (w 0x2b3c56e8adf8ae6 0x5da564cac903da 0x2b24567c26f04e6 0x2b862b2859295bb) (w 0x1cce39982e10e85 0x2b740f884cd1581 0x16442984ac19592 0x16c2144cac10512)))) (q (q (q (w 0xa0c298458f8b1e 0xa2656082890b1e 0x60456c887d0461 0x5da2c7c203090e) (w 0x93412485918a26 0x1d2144c2891582 0x1d60a581450096 0x1c2a560c5c50f19)) (q (w 0x119c38e4ac98222 0x2b962e2846e95bb 0x1f1e0eb87c7065d 0x2b9e27882df09c1) (w 0x19323c7c78f0b75 0x16fc373464d8736 0x2bb611c828a95d7 0x15da577c201046d))) (q (q (w 0xe2c3d34577876e 0x1ea40c087588f4f 0x13cc56c4af183b2 0x2bd61db83f895e7) (w 0x102257bc2a30661 0x10a430b47cd8f9a 0x13e61a884f895f3 0x2bee21684290c8d)) (q (w 0x175257cc42d15f1 0x127a57ec241047a 0x2244124aff8302 0x2c062118474904b) (w 0x5ba581c2f71531 0xbdc48b4b058f56 0x21c17c833c960f 0x2c2e26085929613))))) (q (q (q (q (w 0x13b253bca770b75 0x2c3e2838b0d85da 0x2c463f182f70f91 0x1022030c0610139) (w 0x1b4a04ec5a509b6 0xa5c51044db86b6 0x16fc1ac8b009443 0x2c4e1ad88389603)) (q (w 0x2a1a58ac31b1071 0x20842414b17884a 0x158e1d585629633 0x274a265c4cb14f1) (w 0xfa41b74b1b87ce 0x15942d94b1d8906 0x2c8613285ce963f 0xdfe3b9837f0679))) (q (q (w 0x2b62591c4250bb5 0xc7c14c4b25890a 0x2ca629a8817164f 0x2cae120817b0461) (w 0x2cb649f8b290905 0x23b2597c16111d9 0x5ec4574b318872 0x2cce0d581af02fe)) (q (w 0x220a59ac4391071 0x123425148838362 0x23b2251c689001a 0x1222227c483089e) (w 0x151a59bc5cf0bfe 0x1b0c24485430ac6 0x158e2e785d50bfe 0x5bc24485590a85)))) (q (q (q (w 0x132416645598d0e 0x16ca59ccacf0d87 0x141429a4b3b8ad6 0x2a860b58aa0967b) (w 0x267a594c3b51651 0x2c5621d8483162a 0x1ab259fc3670a6d 0x2d06277885500ae)) (q (w 0x2d0e0e081cb09d9 0x14d429b851513e1 0x2b4e1b88ad293e3 0xcb25a2c1b104ad) (w 0x191c174829f0692 0xb644cb429f8ca2 0x2212174cae1163e 0x10742d9432d86ee))) (q (q (w 0x2674281437784be 0xcb619689988ca3 0x21e24ccc4cf0531 0xdd43ed487985c2) (w 0x59e0b38b1c86eb 0x11e60d884790f51 0x21324cec29b0959 0xb7401b4b1d8546)) (q (w 0x1bbc1a586f685bb 0x16fc3a9457b8af6 0xed416c83f68ddf 0x108c4e843f78b26) (w 0x13340f985368def 0x38c37f41f386d6 0x2d1e2b286a893a3 0x14a2586c50b1619)))))) (q (q (q (q (q (w 0x6043f546b18d62 0xd2c33f86b48fd7 0x2b6e56d872e8cff 0x10ae217842b0c8d) (w 0x10be0c08ae915ed 0x1c32323c1f91215 0x13fa574c7310222 0xc3e2cf85a3061e)) (q (w 0x176c3ff83070811 0x5da183c42111fe 0x1409144ff843e 0x3640a14b498006) (w 0x20dc11b4b4b8882 0x2d36101890a906f 0xc36329865f0619 0x69a4c1c1811305))) (q (q (w 0xe2c2a341898312 0x73428c4b4f8406 0x4542e84b518a62 0x147c0f44b538226) (w 0x1896312824496ab 0x5da5abc5690b25 0x25ea0e0c1a10382 0x9cc50a4b598302)) (q (w 0x1d84144876296b7 0x7c45674b5d8eca 0x5d41378ab496bf 0x29ae535872896c3) (w 0x1d2a5b1c61103b2 0x1d8c3b687191552 0x171c2e0876a8edb 0x2d960d887609553)))) (q (q (q (w 0x7de0b9817503ed 0x1cba42dc85b0dd9 0x6c42ec486390c6 0x2d9e0bc84ac8bb3) (w 0x2da637f81510e15 0x5da5b5c50514a9 0x55437f4b6d83d6 0x5443864b6f8dda)) (q (w 0x54438b47018e02 0x7ac1454b718e0e 0xbdc3014b7382be 0x2d6e0ba8b5a96eb) (w 0x28625bbc50512a9 0x2dca42ac60310aa 0xc5429a4b7384e2 0xdac0fa881d0fae))) (q (q (w 0xe616d803896f3 0x1d9e3b588d30ecd 0x1da23b5c2b7147d 0xd3455347678ece) (w 0x2a0455a4aa78cee 0x28ae1398a2a9503 0x2dee1e982cf07f5 0x1e725bec4b30f2d)) (q (w 0x15e45154b7f856e 0x1462286c2730a1a 0x15e60b881f1098a 0x7600e83d1117d) (w 0x56c45fc0c30515 0x2e0e0ee828a9703 0x1ac242cc4b310b1 0x7bc5b646b18966))))) (q (q (q (q (w 0x2bde2348af696db 0x2d6a58bc45f162d 0x5d42864b5b8512 0x2ab60b98aac8a1b) (w 0x23f227cc5bf09f1 0x170c56148fd88c6 0x2c0622f8b009587 0x24ea42cc5c310b1)) (q (w 0x5d450a493b8892 0x132e14a84ca942b 0x4d237bc5c10ded 0x11a41864135829e) (w 0x11a62e288fc861b 0x24ea233c46715a1 0x171c33f48fd8ad6 0x117e22f86f68cff))) (q (q (w 0x1f2a14fc463053d 0x278c3e944638222 0x1d4237bc7ef0b66 0x257c39247cb89e6) (w 0x21b643688c88fa7 0x6c45b281e30de9 0x24ee49f83f88deb 0x273238dc1110e35)) (q (w 0x274a4afc4830ee2 0x29a449d4ad187d2 0x1eb43d58ab094d3 0x2bda3d5c4f315e6) (w 0x22dc53447ad869e 0x14e1a78052916f 0x1c8a534c43b0905 0x155c1554ab190b6)))) (q (q (q (w 0x1574219859e8aaf 0x9644b08a8695e7 0x22824b0c62b0cd6 0x14a5c2c39b125e) (w 0xe6c209405383c6 0x27de21389f6970f 0x16d25c4c7a90e4d 0x53c3764b8b8fb6)) (q (w 0x1c825c6c6ff0e16 0x8e45c14b8f9592 0x2e461a58af69707 0x28ba50cc0871431) (w 0x1f7414c4b938236 0x5640844b95855a 0x21040844b9781aa 0x16e02d8a329083))) (q (q (w 0x2852519c6c50531 0x28565bb885f0386 0xce414983151139 0x70c5bb4b999186) (w 0x87c54b485f90be 0x2e6e4238338952f 0x2e7606580cd0aa1 0x2e7e39384670e39)) (q (w 0x2c225d0c6db08ad 0xe640904b0986d6 0x2e9617588ec9747 0x257256ecadd0e41) (w 0x228400a495d887a 0x1cbc53587ae974f 0x1ebe2dc87290e4e 0x1429983a71145)))))))) (q (q (q (q (q (q (q (w 0xa4c28589448a67 0x15602a833e9147 0x1ca25d4c3dd1265 0x2eae392872b1046) (w 0x16e436e877d0b09 0x283c4cf46dd8966 0x5421d83cf1142 0x1b7636e889e975b)) (q (w 0x239a179c2f30825 0x148c3558695101a 0x1e8a406c5b909e6 0x1aac20986e10702) (w 0x1554406852305be 0x1c9c27985b90966 0x20fc365480d8e56 0xf7439685550f46))) (q (q (w 0x155436e483f802a 0x5d40e6886c8dbb 0x145a436c43b133e 0x10ec4cf886d142e) (w 0x273228bc0151442 0x2752436c297062a 0x120c50e88951622 0x1f2400a83670da6)) (q (w 0xf541ed8a32913f 0x19d24eac36707ba 0x2e64156889d063e 0x19b416c8a44942f) (w 0x1062336ca1d05ee 0x1e6a5d7c2f911ea 0x2ec61cd83cd092a 0x2282179c2f311c1)))) (q (q (q (w 0x21224f0c3dd13c2 0x14d418a84150216 0x18442ee87a903ba 0x6c425885850da2) (w 0x5ac2dc801f12e2 0x1f8c1ee872d0aaa 0xe042bc80150906 0x1c9c45082030c32)) (q (w 0x15542c486c70dc2 0xf7c37f82430e5e 0x1f8c1ee872d0b72 0x228439589e3002a) (w 0x12543f1801507ba 0x464134870a9093 0xaf446682f30012 0x22841ed879b1762))) (q (q (w 0x162436487f10b42 0x541ef86ff0486 0x1ca439384f30fc6 0x1cbc39685550b72) (w 0x26245d88a0e8f37 0x1cac24a88490f36 0xf7445083db07aa 0x28fa3cdc7e3002a)) (q (w 0x1b842a084850cba 0xf342aa85890d8e 0x28c4497872f0702 0xf5439585b90f36) (w 0x1bfc12188a107b6 0x541ee872d07be 0x80c45a45418fc6 0x162436386e10f37))))) (q (q (q (q (w 0x16e44f1872f0aaa 0xf7c37f82431142 0x1f8c00a83dd0e5a 0x2126392872b0e4e) (w 0xb2419483a90555 0x203436e883f1046 0x3c45083050782 0x1b1c345849f1246)) (q (w 0xf7c37f824310ba 0x121c25987e3002a 0x155a155c72b0e4e 0x148c3d1832b0592) (w 0x2b14278838109ba 0xaac3978bad1312 0x248c24f829b001e 0x1a2c34a86e11036))) (q (q (w 0x12cc42e86c70d9e 0x1c9c24388490e52 0xf541e0872b0b72 0x1bfc12188a1060a) (w 0x541ee872d07be 0x3e2a087250fc6 0x1b1c37082030c31 0x1cbc1c0872910ba)) (q (w 0x3c518892f0cba 0x90c2a087250926 0xf541ed88a10dfe 0xf74396872b07be) (w 0x1cba007c7e3002a 0x104c4cf83811062 0x1bfc3b8831b0486 0xf7c1ea88a10e5a)))) (q (q (q (w 0x1f8c00a85b907ba 0x25a447042ab8e56 0x1cac10182aa8593 0x5a437f400f801e) (w 0xcae00a82ab8486 0x1f921d4c2eb1141 0x2e9a155c0150556 0x248420943c185d6)) (q (w 0x1caa1e0c00f0782 0x1cb4241871f0556 0x540078a2111da 0x1a3a155c3c10e5e) (w 0x186c2d987cf04be 0x90c1e182330aa6 0x274439586ff0406 0x20e420b810b0e3e))) (q (q (w 0x288447682ab0e5a 0xf0e00783c1002a 0x205c19f80a3027d 0xe941fc8005059e) (w 0x145c24183c3075a 0x288441c88ed0556 0x28e00a800f0782 0x54051835b174d)) (q (w 0xe5409042ab801e 0x1bfc12187e4874b 0x1caa1e0c71f0e56 0xf021e1c72f0aaa) (w 0x54051835b1072 0xaac396872f001e 0x3c00a80a314fa 0x1a3c41585468783)))))) (q (q (q (q (q (w 0x187c39584850406 0x97c09b810b023a 0x2a6420c83810b66 0xaac1b385168a83) (w 0x541e0800f0146 0x2c442a087988a2f 0x145c43a89850ae2 0xd6c15581210782)) (q (w 0x3c051836706c2 0x270429a400f802a 0x1a4c5bf881d062a 0x1e6c39240a38fae) (w 0x162436386e10146 0xf7c1ea86ff0486 0x2b743e480150b72 0x1c9c395872d0aaa))) (q (q (w 0x1e42155c495001e 0x155456e8bab0c82 0x1cac39284870e52 0x2b743e482ab0ed6) (w 0x125400787270e5a 0x127c51e88b48557 0x1abc34586e10efa 0x12cc24385230d56)) (q (w 0x1ca43b584f30e4a 0x1254155834306ce 0x1f2400a85b90e4e 0x1cac396855515ba) (w 0xbb445042ab801e 0x227428388a086c3 0xf061ed83610fae 0x145e00a83610fad)))) (q (q (q (w 0x1a2c2a0c1811011 0x1b2c19c86c70536 0x2b743e4801506c2 0xf0439485170e4a) (w 0x155456e87c9002a 0x1cbc155872b0e5a 0x2e9c3e442ab801e 0xaac2b8c35b0aaf)) (q (w 0xf740078add002a 0xaae00787c9002a 0x28e24a80a30ed5 0x2bfa30fc9d50029) (w 0x217425986c70d16 0x1c94243861f0e52 0x120c1ea832b0146 0xaac56e872b0f92))) (q (q (w 0x3c3968727002a 0x3c3e4801507ba 0x5456e87c90c0e 0xf6c51840a3801e) (w 0x28c00a83dd07aa 0x3e00787c90556 0x8cc00480df12d5 0x154c2a781f90196)) (q (w 0x1a64311877d0b12 0x1bfc12185b90d3e 0x2772051c01507be 0x28c47387290c86) (w 0x104c02c82df002a 0x1244007839b082e 0xa5c5078933090a 0x1c9c396872f11c2))))) (q (q (q (q (w 0x541d4800f0736 0x28e007839b0826 0x104c05183a90591 0x28e00780150736) (w 0x1214363869509b9 0xa642588a930b16 0x104c50782df148a 0x245a155c4f10b72)) (q (w 0xa64004864185d6 0x190c15583990742 0x120c1958727158e 0x3c3f18baf002a) (w 0x18b40b588f28557 0x1f8c00a83f9059e 0x188c4e882328d9f 0x7e4119c69f0e3e))) (q (q (w 0xedc242854f09ba 0xbac41c86cf1526 0x3c00a841305be 0x1b86396832b0fc6) (w 0x1b3c00486411071 0x13cc37083990742 0x3c5d782ab0e52 0x1cbc39687270fc6)) (q (w 0xaae00a84830146 0x1ec400a816b14d5 0xaac392866d0e52 0x1f8c00a84830656) (w 0x28c397872d0e4e 0x2a6448b80088557 0x1372320c7e3175e 0x5e4242823510fa)))) (q (q (q (w 0xb64167862d094e 0x5d410e807489bb 0x153c065811d040e 0xedc3de8807001e) (w 0x48424083990772 0x54155836906b6 0x28e05187e3001e 0x1a5424281b109c5)) (q (w 0x162446786c707ea 0x16d41958553026e 0xb2450784830b5e 0x16e4393872d11c2) (w 0x16416f80150146 0x3c1cd84170826 0x3c1cd84130752 0x13c43704059802a))) (q (q (w 0x3c36786430732 0xa6209bc0150906 0x4dc2488a9314fe 0x3c32082eb1072) (w 0x5424187270fc6 0x2e74103413780b2 0x1bb2155c4170aa2 0xe8400480890fda)) (q (w 0x1e439284910556 0x1ca4195879d0d9e 0x254c2b6883905f2 0xbac47e8299059e) (w 0x1f8c39684830c82 0x28c007813700b2 0x274438f4089802a 0xd6c47e8120826f))))))) (q (q (q (q (q (q (w 0x1f8c04482ab86ce 0x3c00a80a300b2 0x2261ee801480b3 0x2243f18ba50c81) (w 0x1f8c53e801500b2 0x16600a80590112 0x1640078b850029 0x1e645d186408113)) (q (w 0x16404487e31622 0x190a02cc00f002a 0x2ea2044c7d7062a 0x124430f8b99079a) (w 0x22841ea83dd0112 0x23c2044c0150906 0x2411a839f01be 0x12c42568179002e))) (q (q (w 0x1a64311877d0b16 0x5e15b85b90d3e 0x5c47389630e5d 0xb7c18a82ef090a) (w 0x1f5c15b8b7f147e 0x22841ea800f15ba 0x1cb41ef86ff0486 0x5424187c907ba)) (q (w 0x150200bc0590e52 0x1a2c56e83390536 0x1bfc121885d0d8e 0x541ee872d07be) (w 0x1eba051c0590f92 0x24cc1cf80090a1e 0x124405182ef07aa 0x1ca439380170e4a)))) (q (q (q (w 0xf7c37f82430112 0x228400783dd0e5a 0x16456e80150f92 0x2284051831512c6) (w 0x5c39287290906 0x1f2456e80150112 0x181c02c8727001e 0x1643e48add002a)) (q (w 0x12cc0c088e8801f 0xce412187250536 0xf7c1b086ff0fae 0xf04394872d0b72) (w 0x1f2456e83dd001e 0x2b742b88059002a 0x52007c01500b2 0x203a00bc00f0c8a))) (q (q (w 0x227c3944059850e 0x167c0bc84f30c5a 0x1b2431187f1046a 0x90c39385890da2) (w 0xb3c37f8137118e 0x10742dc847d1072 0x1f8c3ea843b0e5e 0x3c21b84390532)) (q (w 0xf0c044c017002a 0x28e00a800f0876 0x10e405188ed0e59 0x1bfa051c00f002a) (w 0x5421c82431072 0x283433642c9801e 0x1372195c2cf118e 0xd86167833905be))))) (q (q (q (q (w 0x124442e85df0a99 0x1ca427983610e4a 0x231c2a987270656 0x20e41678089026e) (w 0x1f8c3ea843b0e5e 0x3c21b84390532 0x1cb416480a3002a 0xb4402c4017802e)) (q (w 0x10e4476801680b3 0x207200bc00f002a 0x285c044c7d70626 0x1f24007801506ce) (w 0x1c92051c01715ba 0x28c394876b0dba 0x1cb420e8727092a 0xf6c3ed872f0e56))) (q (q (w 0x5400787c915ba 0x1f5c44e40a3802e 0xb264508313063e 0x5400787c906ce) (w 0x25ca195c01715ba 0x5400787db0626 0xcac28b84931142 0x1f2456e83db0146)) (q (w 0x5423d8017002a 0xf3453340a3801e 0x228436082230fae 0x28c56e83b508fa) (w 0x5400787db0f92 0x2b743e48a53002e 0x3c00a847b002e 0x24cc45489728657)))) (q (q (q (w 0x11f400743618db6 0x17f449143b9802a 0x88c37f829b0486 0x1f2400a83df0aae) (w 0x1c9400b8add0e5a 0x1ca41b08485091e 0x543ed83b90592 0xcac05187c9001e)) (q (w 0x541ed801715ba 0x5423d80170f92 0x5c3e483dd001e 0x1fc029400f802a) (w 0xf545c28a30802b 0x43408785c8802f 0xa5c1cc88e080a7 0x3ec06980268147))) (q (q (w 0x13044fc402781f2 0x88e27984e081f7 0x13042548197098d 0x225405142c994b2) (w 0x34c0fd82188657 0xd8638d874c8433 0xee62de85bf0ed1 0x1c8438e88d90e4d)) (q (w 0xf0e5b787228783 0x6c42de826914ed 0x1cfc39e870d15d2 0x1f3221bc00f0e6e) (w 0x131e007811104d2 0x1bf426ec2430f2d 0x131a28bc00f0e32 0x1374381454185c2)))))) (q (q (q (q (q (w 0x3c28b85410e96 0x1d2c2a0871889bb 0x1b6226ec4dd0b7a 0xee43a4870f09e6) (w 0x94c4474541801e 0x19c436b84e108ce 0x2bac3d287870d36 0x154600784f30b7e)) (q (w 0x155e0078647080d 0x123c18f86db08b5 0x16f447f45719392 0x6c43ff84c70e32) (w 0x3c56482e108ce 0x9a42de8556898f 0x2b2426387150ec6 0x1626413870a898f))) (q (q (w 0x16e6149829508ad 0x2d1427189570809 0x19ac31582e10362 0x11d22efc00f0d2a) (w 0x3c1a6807f154e 0x181e17087cc8bfb 0x3c0c0860d03b5 0x123c18f8ba08c1b)) (q (w 0xc64359461f9392 0x138c24289be8c57 0x23fc1e0887b0702 0x3c393841d0362) (w 0xf0638e872705c2 0x2272316c00f11a9 0x191e18c8641863e 0x1542335c1f50c55)))) (q (q (q (w 0x4442ab455185c2 0x1544394455784d2 0x1d845b286068aa3 0x2ae43944607801e) (w 0x1a560b1844e8cdb 0x150426e84b111dd 0x10dc26387470362 0xf7423d841d0ae2)) (q (w 0x227438b443787be 0x1c6438985170966 0x22741dc44c78aae 0x22743a443b9898e) (w 0x1d142de824316fa 0xc7c1dc874b0e06 0xf6c51d88a1086e 0x107423d83dd07be))) (q (q (w 0x1f2c3a943b9801e 0x1c8c2e083c0886f 0x15443b043c18772 0xf0439044c78f16) (w 0x137627988788783 0x107433583c311a9 0x1c742638517801e 0x17041da8457083a)) (q (w 0xf0439083e50e46 0x1e2c39443c18772 0x1d222a0c71d098f 0x22742a045518f16) (w 0xee439145718e46 0x1c7428b84c68cd7 0x19ac20e83e50b82 0xc6418f861f0ae2))))) (q (q (q (q (w 0xed41dc85b908ae 0xee639783c1083a 0x1c8a1e0c00f0f0d 0x3c3d287c508e6) (w 0xc7c4d8845888af 0x1922263c9c9091e 0xd2c39445178526 0xf6422c45718e3a)) (q (w 0x2ac45b481f50c56 0x1074391880308ae 0x1cf42e1873888af 0x1d2c2e187488b73) (w 0x1cb42e187288c3f 0x1d742e1875a8c93 0x1a6656482588cd7 0x191a34fc3db0fb5))) (q (q (w 0x1c8a28bc517098e 0x115a323c3b90d3e 0x1c5a22bc64708d6 0x2b245cf46b38f16) (w 0x3c47f87ff0d93 0x107422b846b0eaa 0x26a41e144578c8e 0xb643c0841d11aa)) (q (w 0x3c23583b507f6 0x1e14323846b1006 0x150422b83b908aa 0x11ba1fdc647083a) (w 0x1d543d287c50ae2 0x116428b800f08d6 0x11ac1da83b9083a 0x150222bc3fb0c8e)))) (q (q (q (w 0xfec22b8455149e 0x1c841dc841d0c8e 0x4440d887cc87f7 0xf743a887110e66) (w 0x2ba412d4457801e 0x1a0c33b85dd0bbe 0x1c0423985178362 0x25822a0c00f0e6e)) (q (w 0x145c38a85df8222 0x2dc228bc00f0cee 0x1504239846f0696 0x4443034541801e) (w 0x15042e387390e2e 0x107422b82890a2e 0xed43bf825f07ca 0xfec1ee83b90aca))) (q (w 0x1d0c144855088af 0xf7420e84570e62 0xee44cb83b907f6 0x1c3222bc3fb07c2) (w 0x145e0078ae912c2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(7,95),(8,515043509127709532471063355532),(10,563012083009576977),(11,76473708734155477426561224),(12,127008760782983),(13,990912328437547147),(14,13826056343),(15,127558852821160),(19,46524683763062574848258874891145756689),(20,1080981022584717456),(25,954875282531164297),(28,92369178402950),(39,111611974123661),(41,213856957980678),(42,936862535571259531),(44,72846267088928949446910086),(45,114363102224523),(48,370240508544743051130977787889309098033158),(56,62871706577759590912499848),(58,544755279439118145865691332752),(62,673463562802440916150167601159),(68,70730683838633239379574991),(70,13825605775),(71,14362542231),(78,517286689427102108695301729244003095109658),(79,8265069165717538734161),(81,8966171583096624423118),(85,62871485144761566481203340),(86,16309379303),(95,130869245464505973024653331),(96,8117414157133615882380),(97,12684951709),(99,8265082710607321956496),(109,544757697290793403921059741836),(110,121508719665298),(119,13577312604388663763017),(120,12987070831177098764368),(125,9187564043226314358990),(143,14631010459),(144,123709286916303),(154,5760432126539666074735619711574022),(155,14362542103),(159,936862535235272838),(164,14161445043),(176,123708816728209),(179,123709823328401),(182,8892272009660383592600),(183,222104838832168),(190,1612355193965133865),(193,8892398125847945208020),(196,70126183868681498328629382),(204,103365435777184),(206,15101141145),(217,132503232192680),(223,128452353101016640017219596),(224,128105185681579),(226,16174710961),(227,132506252353551),(249,1121528812259319953),(251,131953543487632),(268,126034796609696959603908633),(272,133605830893749),(273,13356005721448724906026),(281,1634924322680668210),(315,1139544311152943261),(316,1139540462862180509),(324,16980582641),(328,220457719136328),(335,67797402372312750923445173886997069834),(338,12619077196526933065735),(341,9335147004664445804751),(346,1139547611231772903),(353,73450730012249808406995078),(356,9298280541963685781730),(358,136905574121644),(361,16711622828),(363,15772475506),(366,1049431081818857606),(372,9335174031207529119901),(377,8634067138824709456011),(382,132505379897520),(383,9298244509316563935374),(384,8634062630277010899082),(387,38689205319406831163146266),(388,12322848430735546228806),(390,1022572930636017774983180320847),(391,63140926257732844179407098236942032968),(405,73450877631245545411035336),(406,76473450484245341574242449),(410,986403230916870298),(413,133605831098514),(419,888879638002563292213115723846),(432,1135026963334791195),(439,123709286916241),(442,1139534415615631505),(443,139104596238397),(445,1040449725315334286),(447,72543814313632103021019278),(454,27506272503542194532073478),(457,1058466873409249419),(466,8302021239699354034383),(468,1013430327111704779),(471,114852675792886373519163437),(476,9298253509369731408078),(479,8634058125027780444298),(480,3383424),(481,123155504037921),(506,1094498968963571890),(507,75264635291046463315312792),(509,9150679556780054995150),(515,4929066279031579845472555744329754),(519,1094498968963571858),(520,1044962122311016615),(533,1837521980522823709),(535,31133308234819711992725518),(539,8855491120847081283680),(551,1121520016233332893),(555,8966171583646313144526),(558,127008761233542),(559,563013731606028348),(560,1540284404713799705),(561,4722803382066782404637),(562,1540294300586926102),(563,12765628834750780792858),(564,12987052816778052313120),(572,481918148698914830),(590,181972664418344),(593,1010267275124060900622499700743),(606,37783396483989687744757812),(607,123709890822301),(611,42041764574133294031844151901581590684),(613,1121528813467541680),(616,136355549880550),(617,1121530463943221474),(621,8486515704233438339277),(622,13356005721448725045327),(636,13577366650333038387277),(637,37783101318056363772248104),(639,134702188298408),(646,1139547061408850093),(647,968388282986668167),(651,68626344792044326096867464001129922620),(652,9298244509318241452204),(653,9334899240155895947312),(665,8929206034605582499975),(674,1878064824006098994),(683,8965694149300797005853),(684,8195009592078595304595239553302568),(687,37783396502006285545832488),(688,36272091640008665385730100),(689,61479310120983581885907971940762877992),(691,918845935957803149),(695,123709890470041),(696,131955220553809),(699,138555110105330),(700,1135039612953878697),(701,1080977169931051089),(702,138554908754100),(708,1414216053290786842),(711,517973337956999224),(712,1139543212782157992),(725,136355885326525),(732,1117024662808698958),(733,28992077918),(740,213856219643910),(741,8486466158039661658246),(742,216055242899462),(743,213308745809960),(744,222652312666118),(745,224851335921670),(746,224853617901608),(747,3449143),(748,481918148833230862),(749,4722803383716721328160),(750,3547451),(751,1022612225890261608217790873629),(755,3514641),(756,216057524879400),(757,3514649),(759,3318043),(760,3514653),(761,3547421),(764,3318049),(765,218256548134952),(766,38689205310393034637312017),(767,3187043),(768,218258695880776),(769,129207784521866),(770,3318091),(773,1013430876867518624),(774,70375656734734),(776,3547439),(779,222656742391880),(780,13651153631026661179442),(782,225206372466475030),(783,1117024663614005338),(785,3547447),(786,4427475311459307946008),(789,132505983885488),(790,70375254491168),(794,13577871061738244931632),(796,1090000867430719627),(797,68725987041312),(798,4206317070399232901192),(799,34760011924705549935132697),(800,74962293182699961126068424),(801,132506990543009),(802,123709890978007),(804,16644964481),(805,3187019),(806,1094495120403939478),(807,100949254004974105169363023),(808,37480832969660159670714408),(809,3383631),(810,3481935),(811,3514703),(813,3187027),(814,1085496717980950733),(815,3383639),(816,2842967),(817,3449175),(819,3514711),(821,1117024664419311718),(822,131957099831405),(824,3514715),(826,623996742093032377856596476104),(828,37782916796577929243131933),(829,299615645461932319828600889361),(831,34155991763780352463994912),(832,1414199008578387997),(834,139104597278881),(837,3383655),(838,3449191),(839,172631043571738),(841,1040455773166624934),(842,136904298856605),(843,2973999),(844,1414216051008700466),(845,3481963),(846,2974031),(847,139103322218711),(850,3911169165215450349574),(852,9003105606939157643476),(854,986402131404865678),(856,38690090848697360352673840),(857,8855139770254943182876),(858,12987016787981905813536),(859,1040455773166624902),(860,166033436753934),(861,3416435),(862,522480785942208615),(864,14832722120),(865,1121530463137398953),(866,76473708761179823231574216),(868,12766200854579981811803),(869,1693419988130340967),(870,1040449725315760270),(873,8486488679886492393677),(874,1666447868322136114),(879,576527280542302264),(881,4612231017210527318076),(882,28186771550),(883,28455207006),(884,8301989711201145553064),(885,133605831123122),(887,1080987064529297504),(890,1080992563093446699),(891,626472622208528145703354466485),(922,126457662259239),(925,9298248997517256466510),(938,136355549806721),(947,76171477310785256680046648),(949,9150666051479267893455),(950,94909975115782904907792504),(951,6936804533563976482933),(952,14228791499),(953,113813011112078),(954,170977279655950),(955,2941231),(956,94017909022854),(957,1058459725644046478),(959,76473561110659443088392348),(961,1094503917638443206),(962,14430077081),(964,3088695),(965,62128917282895),(966,576514084926259232),(967,576512432571498534),(969,131951059804241),(970,3481959),(971,576527279736995896),(972,1058466873409683663),(974,116562125701262),(975,116562259992721),(976,166033168400426),(978,28723642462),(979,1666395641519759447),(980,166033436835854),(981,63145794622824019616750662465285308460),(982,100949475365900790123339790),(985,170432020283430),(986,12416606354),(987,1139543212648366288),(988,9335043381186522202252),(989,1044962121573064870),(991,1139547611231568050),(992,3121523),(993,12684861564),(994,3514721),(995,28412708595820634847920142),(998,28413151371721600210911258),(999,3416379),(1000,38690238400127003888533533),(1001,126457662332999),(1002,1013431426891784399),(1003,1040449725382910154),(1004,139103322103961),(1005,139103322218696),(1006,1139531116141191322),(1007,1139534415481012378),(1008,3481903),(1011,188570002669590),(1012,117658147283078),(1013,576517383460880398),(1015,139103053766856),(1016,3416445),(1017,213310893555784),(1018,126458870366247),(1019,270243467983274006),(1020,9335146996416699236506),(1021,1139547611231699122),(1022,1139543211977187537),(1023,3416411),(1024,16912490617),(1025,16644833409),(1026,1139543210634641553),(1027,990912328639307915),(1028,13208413754460270542886),(1029,128650578813027),(1032,1085495067505434797),(1033,132505111175335),(1034,9150670557827942449320),(1036,8855446075509857976462),(1037,3481969),(1038,70730683825120790760251596),(1039,1135030266030686301),(1040,16980254908),(1042,1040445877024596103),(1043,1414199009651957786),(1044,3449203),(1046,1139544312226996437),(1047,986406530055766216),(1049,113812742193233),(1050,203417436708962),(1051,225203073663025166),(1052,15101165721),(1053,1918659564040838266886),(1054,138555109056627),(1056,455612715245090992391564951686),(1057,4722911475605000470553),(1058,170431214977074),(1059,132505379938511),(1061,1139531116543705242),(1062,196819494387782),(1063,3121467),(1064,132502963167313),(1065,1058466322848465038),(1066,8671005666816961405130),(1067,172631714603050),(1068,13577348635934461796369),(1069,85771571437601),(1071,1139543212648317117),(1072,9335092956520846581959),(1073,13577938607485915627568),(1074,1085481323207401670),(1075,139102985822269),(1076,1139544862318485724),(1077,1139531116342493384),(1078,8929291605748087439565),(1079,1121520017039024288),(1080,139102986403957),(1081,139100838338653),(1083,139104060407989),(1084,1630362445917413455),(1085,3416427),(1087,139102986403949),(1088,1049465171377447046),(1089,576519582484234290),(1090,1085497268072218825),(1091,126458200121478),(1092,9298172442926029996188),(1093,1139547611231781052),(1094,1058466323049865370),(1095,14020088508102268911676),(1096,1094495120404332698),(1097,14020088512500852293692),(1098,123709890977992),(1099,14832730312),(1100,1810641),(1101,968388282987135177),(1102,9150670557827942711496),(1104,15101255884),(1105,1139544861915750605),(1106,136904298889420),(1107,14228750535),(1109,1914089222441615402),(1110,1085491219147604166),(1111,229707772936142854),(1112,1135043461982617789),(1113,132506252378321),(1115,5030617005654120920731282910216344),(1116,123709823721632),(1117,16980476117),(1118,120960977641674),(1119,828759099735015581),(1120,12987016787982039646225),(1121,8634058125577939419334),(1122,9664323599),(1123,1058466322915647686),(1124,1139544861244612796),(1125,118211594494102),(1128,123709823754385),(1129,563016481593081912),(1131,4722789871818260496410),(1133,563003285842837578),(1134,127007620407462),(1135,139104597278893),(1136,8634067138824709456076),(1137,1135037413930541228),(1138,132506990739625),(1139,13356005721448725102666),(1140,38690090808164962095530022),(1141,1121528813870252208),(1142,16711950540),(1143,9298244509318241820880),(1144,1040449725517127830),(1146,114363102093451),(1147,1139539913509396685),(1148,13577312604388730871887),(1149,4612194984016132948048),(1150,76473524289237686672859340),(1151,27918336094),(1152,4722929486155688968221),(1153,9298244509318241714380),(1154,4722929496601989464156),(1155,55616491349509745386070151),(1156,15200693646216236204092),(1157,576512433376870426),(1158,576512432705716250),(1159,544999334170386526),(1160,576512433108434966),(1161,4722911470107442429977),(1162,113813010128967),(1163,114363102478471),(1164,1139547611231772898),(1165,10470252679),(1166,123709823779005),(1167,8486466158589753508040),(1170,73450914556265487358607560),(1171,1139543211507310793),(1172,1139547611231781084),(1173,8671005660219488985293),(1174,71032878418060948539039944),(1175,1058469622188753101),(1176,1058466873409683661),(1178,129207784546474),(1179,9298276039463032750258),(1180,8707921672962785788108),(1181,74961702814824861019668632),(1182,1139544312227045589),(1183,123709354016928),(1184,8670983144970466771151),(1185,132506990280809),(1186,1139544861982859464),(1187,12685041810),(1188,100949475365906288218857546),(1189,111225787599529900205940815),(1190,14430077048),(1191,1121528814205984976),(1192,9335151511563212128465),(1193,9335151511563212128460),(1194,129758144512172),(1196,195164521971718),(1197,4206317070394803175430),(1198,123709756670109),(1199,73148314112430563275735200),(1202,1139543211641512097),(1203,120960976576539),(1206,69521130771167260804972683),(1207,7708172398800220013494627191185437),(1208,13825605647),(1210,76171292834334579537576138),(1211,623994928667413969166757707983),(1212,120406858768467),(1213,13208386729564038815782),(1214,76473450479738995181469900),(1215,123709823385681),(1216,1058466322848104590),(1217,1612345848116207695),(1218,76473745650166570851860680),(1219,1139543212648267957),(1221,1062978719844114637),(1222,139104060407965),(1223,139104597278877),(1224,139102986149997),(1225,132506990542993),(1226,1139543212648169617),(1227,139103053611165),(1228,1085495617529675945),(1229,1666456664415027250),(1230,127558852329543),(1232,9150666051479267508390),(1233,1085494518957662409),(1234,132506990485703),(1235,132506990485680),(1236,132506722107537),(1237,132505110978665),(1238,76171477315286115515269330),(1239,1094504467595583690),(1241,139104932995244),(1242,846853145309238580850876645446),(1243,10805313552),(1244,6775141880085588885621298107613254),(1245,1085470876638642321),(1246,70730683825116942402420937),(1248,11879637135),(1249,62871706577752443885592712),(1250,127008761258150),(1251,119853948723275),(1252,73450951463264434129682638),(1253,139104396075209),(1254,8929215044004330766538),(1255,8929282601297611768013),(1256,10201260055),(1257,1085491220020101280),(1259,132506990543049),(1260,133606435250377),(1261,88518270001231),(1262,1085491220020125856),(1263,9298244509318174605513),(1264,9335142496116680614097),(1265,9335169527061703000269),(1266,599233709292125307270466224332),(1267,121510733349021),(1268,1139544862318362829),(1269,1085496718383489169),(1270,120960977551443),(1271,1098979471732318311),(1272,9187564032779745624237),(1273,16711868620),(1274,1121523315976560841),(1275,14020088512500852285469),(1277,16711778457),(1278,8892389116998885998797),(1279,9335110968169972957372),(1280,1094495670428213395),(1281,4722875442960160907296),(1282,1139539913106366621),(1283,9335137998015416770772),(1284,132502963200081),(1285,9335174031210750632136),(1287,130306826453197),(1288,106390195055573523063111709),(1289,53199119357155448965939336),(1290,9335169527061703123170),(1292,8671005660219421368459),(1293,1044962122311327951),(1294,1035945575999725770),(1295,129207314849999),(1297,1058462474557808840),(1298,75264303276670885614444697),(1299,13355924648408021327914),(1300,32039633624114613744893962),(1301,139104597401773),(1302,1103511116020621519),(1303,986399382491603098),(1304,76473708765686172778922184),(1305,76473708761179823500034248),(1306,1058470171206344843),(1307,1040445877025063113),(1308,11275657359),(1309,123709890945181),(1311,1117024664487215302),(1312,113643749955257346237980728),(1313,13577366650333306880080),(1315,132506722099345),(1316,1058460275534569670),(1317,213862662881379),(1318,1085485721589465289),(1319,139104396075212),(1320,136354475983053),(1322,132506990731433),(1323,1139543212648112304),(1324,1121528813870399656),(1325,133055538421906),(1326,136355080093864),(1327,118211594223783),(1328,130306356682952),(1329,1067467474789310662),(1330,995413729243398294),(1332,1139534415481405600),(1333,16107307057),(1334,136905372737745),(1335,139104932864221),(1336,1139547610023592096),(1337,1139544311153000629),(1338,1139544312226742453),(1339,576512433376804890),(1340,1085495068646342832),(1341,8892375600151817486536),(1342,136904298864847),(1344,9335151511563211866289),(1345,9298280542513306992820),(1346,15503081578),(1347,12765570287955625000989),(1348,74962367014719950362837190),(1349,1094503917571096746),(1350,14020102025498287898653),(1351,968387729405624455),(1352,1139540463198052540),(1353,16309305557),(1354,133606435250389),(1355,139102986346675),(1356,120960977551507),(1357,1044962122311016591),(1358,1121528814138884321),(1359,74961702841849758124081304),(1360,123709823770769),(1361,70427603630808318149271692),(1362,1896081971362013287),(1364,138554572284001),(1365,1040448076048335047),(1366,1135044011537260713),(1367,1139543212648366256),(1368,123155772473377),(1369,127006881923171),(1370,9335151511563211866284),(1371,124258908258418),(1373,170432020283414),(1374,1139540462124204220),(1375,113809252556943),(1376,544988887534665760),(1377,13577348635934797389872),(1379,9298244509318174744777),(1380,10469728283),(1381,1121528814205984944),(1382,1139544862318485692),(1383,16980091048),(1384,1085491220019675289),(1385,132505379938449),(1386,9335137981520594567344),(1387,136355549880488),(1388,199018853261410),(1389,138553095626845),(1391,1139547611365474472),(1392,1139547611231748280),(1393,65894353330339971014918343),(1394,12987052816779059101776),(1395,1630433370859986986),(1397,233104854622302),(1398,103365905481785),(1399,170426852622355),(1400,1360215745761771534),(1401,114852675792889122365546525),(1402,1117027412125221016),(1403,12322888959833724805134),(1404,1824026575072108616),(1405,1837537373954220104),(1406,224858248519724),(1407,196819561537634),(1408,106390084321065885076029457),(1409,1058466873409659027),(1410,122115527869590047027462184),(1411,1058466322915647623),(1412,1085487920612253835),(1413,1121530463808970936),(1414,1139539912234213546),(1415,1085496716705767594),(1417,123709085573273),(1418,76473708765680674817704089),(1419,1558298803491717149),(1420,1139534415548350624),(1421,1121528813467697312),(1422,1612345298024849487),(1423,1139547611231649980),(1424,1747430194014388253),(1425,38689205319406831364472861),(1426,199026839224427),(1427,130306960687304),(1428,132505983910064),(1429,170432422887465),(1430,1085491219214500000),(1431,136904298438801),(1432,136904298963163),(1433,3422904359),(1434,123709890977945),(1435,3911169165217732329512),(1436,9335174031760170655916),(1437,1139544311153205436),(1438,1139543212648169648),(1439,1085495068646301872),(1440,8670987648569691422859),(1441,129206173704365),(1442,172630506700850),(1443,76473745663672971553325268),(1444,14631002247),(1445,66196547657538609962229900),(1446,576523980530745370),(1447,1666395090623094871),(1448,9298244509318241558704),(1449,222657211752454),(1450,91882384153824787821821968),(1451,1121529913448792245),(1452,1612351895698735207),(1453,139104463233197),(1454,1053910490579599466),(1455,139104395698353),(1456,1139544862251368629),(1457,1950190589710745614),(1459,127558852591655),(1460,85772108308513),(1461,1139543212648358057),(1462,12081045649),(1463,83572548182049),(1465,101166680875153),(1466,1058470171944542346),(1467,1139543212648317100),(1468,72846414748459278966317201),(1469,74961665925842512922214550),(1470,4722911480553876996152),(1471,1040449725651345550),(1472,828759099734991001),(1473,103364830896177),(1474,1094503917168582871),(1475,1094495670428688586),(1476,166041959661582),(1477,1139540463197946044),(1478,85772108693537),(1479,14631010331),(1480,100949475365906288218857486),(1481,986399382491603083),(1482,76472638732920062094139546),(1483,55616380669045303061651592),(1484,614091105900292572028834799814),(1485,1085484072322023622),(1486,133605830647955),(1487,12766200854575686836250),(1490,1121520016971915467),(1495,990912328505090187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2259379,get4 s2259379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2259379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1acc2a0c00f0bbd 0x15c423845178a2e 0x3c28b867716d2 0x15941ee82890e46) (w 0x4ca28bc25f07ca 0x26e406982a700a6 0x1a84351864b0bf6 0x23e433f81bb0a02)) (q (w 0x17cc329881b0962 0x1a0c33b867d15c2 0xd2c35a818b049a 0x28ac137874902ee) (w 0x1c3c3a281510512 0x145c39887430e06 0x11643bf830504be 0xed42ca841d098e))) (q (q (w 0xf941dc856507ba 0x3c22b84d907f6 0xee41fd83e1132e 0x34e21b875680a7) (w 0x1d5a099c1810eb5 0x235a0a8caa90dde 0x271c393418b801e 0xee639d873c860b)) (q (w 0xfee4fb884f0d01 0x11da1e2c00f0789 0x3c2394437801e 0x1026007840888af) (w 0x11d2202c00f0809 0x3c2384473801e 0x11be007846e88e3 0xf2a1e4c00f0791)))) (q (q (q (w 0x3c1e343cb801e 0x102e007840a878f 0xcc2197c00f065d 0x3c1994331801e) (w 0x11d600788c08667 0x244223bc00f11a5 0x3c48944c7801e 0x154600786de8a2f)) (q (w 0x1b922ddc00f0b75 0x3c47f45df801e 0x181e00787a48be7 0x2432323c00f0dcd) (w 0x3c4da464b801e 0x19f6007896e8ca7 0xc2233fc00f0fa1 0x3c33c4309801e))) (q (q (w 0x1a06007878c8cf3 0x2a1a1a3c00f068d 0x3c47d4683801e 0x19ee007867a8d67) (w 0x243a2edc00f0bb5 0x3c3e346b5801e 0x1b4600789048d9f 0x242a36cc00f0dc5)) (q (w 0x3c3e646db801e 0x101e00784068dbb 0x2b0236fc00f15c9 0x3c57546e1801e) (w 0x276007809c8dc7 0x2c8a372c00f1105 0x3c3c746e7801e 0x1bf600787ea8ddf))))) (q (q (q (q (w 0xc1a217c00f085d 0x3c53b4307801e 0x1c360078b4c8e03 0x1d9a387c00f16f9) (w 0x3c5084713801e 0x1cce00787968e37 0x280a39bc00f1201 0x3c3584739801e)) (q (w 0x13341268a82801f 0xa62358c28902e6 0xb3239dc9290a22 0x145428384910982) (w 0x1d6e33383c88e87 0x13427646918d22 0x8400482f5064a 0x8140c3808d011e))) (q (q (w 0x7d40f6803b02ee 0x1244266892d057e 0x1d0c29a894f0a5e 0x153c2a588b311da) (w 0xee1f883ed07ba 0xb7c19982a30e49 0x7640d4873509da 0x1994308865503ae)) (q (w 0x1364b883c70cd2 0xf740fa81370e3e 0x141c29a81dd07e2 0xfb41ee8491125a) (w 0xb32047c8ed1166 0x23c4a784c10a2a 0xec1c088b311da 0x2ebc15d8008811f)))) (q (q (q (w 0x130407d84a706ce 0x2e9450e40fb87ba 0x1c720c3c3dd06ce 0x1e5439282bf9306) (w 0x1c7c09b83c70cca 0xfc43da85930962 0x33c07d81870702 0x23c354803b0a9a)) (q (w 0x1f9c1e3403b87ba 0x146414389d2811f 0xec2c683ed0e76 0x163445988ed1022) (w 0xec2c68a9d0076 0x3ee0f689f08077 0xc96354856902ed 0x129e2848b430a69))) (q (q (w 0xee39583e70075 0x1c92266c5090921 0x146641b85158302 0xe040d4854f03f2) (w 0x12444b8804d09da 0x14bc1928a1d0b1a 0x7740fa81f1129e 0x3ec14c8b29063e)) (q (w 0x1cac360871f026e 0xfc41f683dd07ce 0x13644a803b08f6 0x1c7201dc03b07da) (w 0xf2433286550666 0x199644a895e864b 0xa0426583e707ba 0x21b414c427f84fe)))))) (q (q (q (q (q (w 0xa2c240847d0a6a 0x11f4143866488fb 0x9fc1f383dd07da 0x2c6a13fc03b0a76) (w 0xa1414184cb112a 0x1a4458e427f84fe 0x1774347447d8546 0x9a4265c6830ce6)) (q (w 0x1cbc1c58ac9084e 0xec14487210e16 0x1012332c27f02c6 0xf7438f467385be) (w 0x1b3a332c6650d23 0xcfa39dc2e10362 0x72c4754743810e 0x142456541cb929e))) (q (q (w 0x11bc1e086768a13 0x32410547678b8a 0x1df644c81428ed3 0x1dfe08388990165) (w 0x1e060fa83791659 0x1f6a3c3c4511631 0x40c059478d87de 0x6c4325478f8286)) (q (w 0xb5416788c68f23 0x1e6e1c5818a8f2f 0x1e8e2828a571715 0xdb44fe84c51465) (w 0x281a3d2c293052e 0x26cc39647af9332 0x1ef62608a9c8f63 0x27923e3c8611185)))) (q (q (q (w 0x80c04747c98876 0x1f2e1018236811f 0x2af213cc51304f1 0xc4449c47cd8a0a) (w 0x206c32347d189d2 0x155e21385568fc7 0x17ca1e5c6670795 0xdac29a45458a8a)) (q (w 0x1f9e45586468fcb 0x1fae0ce84bf15a1 0x14da3f6c42308ad 0xdc4059480d898a) (w 0x9245ab437180de 0x204634d8646901f 0x13cc2df83c11211 0xcfc1758aaa902f))) (q (q (w 0x11ca40dc79f067a 0x1e340b3447386b2 0x20ae21284089047 0x234405188b90531) (w 0x2ad2418caa102d6 0x29e241bc1750ae6 0x20fe3ed84490986 0x181a3f5c15d0fd5)) (q (w 0x270419f48498cae 0xb843f344ab8956 0x2176400872c8fcf 0x191a430c3130671) (w 0x1bd40ed48758fc2 0x226419c46f583b2 0x193e424864e90fb 0x21262e084310bb5))))) (q (q (q (q (w 0x181a415c1111055 0x1b423adc2a30eb6 0xdcc44a46d18aaa 0xe361c683c49107) (w 0xd4e1a983570fe5 0xcfc1abc2cf0d81 0xd5c241489f867a 0x5a1abc33d067e)) (q (w 0x2044271401787b6 0x22a659a81669023 0x22ae0e685ad11c5 0x181a45ac2030c95) (w 0xe0420548c18b7e 0x233e1af89f2919b 0x2852469c4250c59 0x58c3c348d58926))) (q (q (w 0x272c3ed48d784ea 0x1fbc516886891b3 0x1da1b1c363108e 0x1de05880b30092) (w 0x1eda479c2f71681 0x263247dcb3d0342 0xbdc3b948ff888e 0x42416d88969203)) (q (w 0xfa41f78a3085b7 0x225e0b280b287d3 0x1c8a482c8991651 0x1cba484c7290b8e) (w 0x1c9c38e87291296 0x18b44bc83c69217 0x1492486c5df0cc6 0x243e394872f0cda)))) (q (q (q (w 0x29c218bc3170acd 0xbd4276456794fa 0x244e56d87229223 0x27e2bd809f0ea5) (w 0x14ba2bdc5c10e5d 0x29b40e549219166 0x248e1a783308397 0xcfa496c0e30791)) (q (w 0x2a02499c3410622 0x64045494b8aca 0x120c49387da929f 0x1cf24abc36714d2) (w 0x266453c473d8b7a 0xedc4f0895e92c3 0xe642a7495f94d2 0x1d0c09f49638ad6))) (q (q (w 0x7bc125828a827f 0x25a62b2854a8e87 0x23f23a1c1650e85 0x170438d48fd852e) (w 0x25ae22189e28e37 0x1fb2239c5c708e5 0x16f457947ed8b82 0x21b618f886c92df)) (q (w 0x1e12179c80705e5 0x25b448f48078526 0x866130821892db 0x4fa1f4c3f107d1) (w 0x170439b413f8006 0x3e2e1800e8e6f 0x1c3a013c14f004d 0x8ec10c414f8b86))))))) (q (q (q (q (q (q (w 0x1b462de86d08433 0x5a387c5c70e71 0x91c0bb401787ba 0xc5418147398496) (w 0x604259884292e7 0x16cc18f888a9087 0x1dcc530833c92f3 0xebe13383ae9313)) (q (w 0xdb41d68a4f11c1 0x1d321d6ca6913a6 0x1be23a6c74b0b7a 0x29ca37cc6fb0b7a) (w 0x1f4c40446fb84de 0x1c7c39687290e4a 0xd842de8718931b 0x1d121b0c74d0222))) (q (q (w 0x1d0437887490f5a 0x1c642e187168de3 0x1c6602986a88e2f 0x14ba3a0ca9702ed) (w 0x141c3e885350382 0x18ec39741c1926a 0x47c025814a8e93 0x90c2a8404b8246)) (q (w 0x1eb648985da823f 0x1cb22bdc57b0e45 0x1c024cfc7251482 0x7044be49b19592) (w 0x1bb4121867a8383 0x1c9439686ff0e52 0xedc2bf467b8e46 0x1a7634e832e876f)))) (q (q (q (w 0x1c8a4d9c0e9172d 0x68429747ad8f5a 0x12c0a249b58a6a 0x26e615183c48097) (w 0x29ea4dfc2f91725 0xf1a4e0c3b51132 0x1f4c1e249c78702 0x10dc1a48afa9397)) (q (w 0x15452649d588ae 0x1d6a02ac2ad108e 0x22824f0c71f026e 0xec42e416182c2) (w 0x279626089c093c7 0x225439089e30aad 0x12fc38587db0e5e 0x1b5c54649f18a76))) (q (q (w 0x1ca433685bf0782 0x1cbc20e80ad13e2 0x2b625f870b0fb6 0x132a4f8c7ff0cf9) (w 0x1c7c1c582691592 0xfee10183fa8997 0x27c42f949f78e5a 0x1c841e086d70e56)) (q (w 0x16fc2dd85dd112a 0x2b43ed872f0e52 0x27da4f8c4bf0e16 0x2b439589f113ca) (w 0x1f6c39788950e42 0x1c82056c4bf0e16 0x1c2c397889507f6 0x1cac3ed872d097e))))) (q (q (q (q (w 0x10741ee84ca93e3 0x1f6c39788950e42 0x27c439584bf0e16 0x132c29d804c8997) (w 0xde44628af6809b 0x13c454643798686 0x19541bc870b113a 0x1c7c1e086d70c8e)) (q (w 0x278c026871d00a6 0x2b439284cb0a76 0x12fc44a87db0e5e 0x2c9c44e4379883a) (w 0x2b41bc8367127e 0x10745464379809a 0x278c25f870b0e5e 0x227427884cb0a76))) (q (q (w 0x11fc3ed80ad009a 0x1b5c134854093c7 0x2254390841d13c6 0x1f6c25f870b0e5e) (w 0x19021bcc3790996 0xde41dd82991166 0x1c82026c0ad009a 0x12fc38588950aae)) (q (w 0x1f6c39787290b7e 0x10ba056c4cb009a 0xcba1bcc07f03c6 0x13cc521432f85c2) (w 0x7bc0198076885f 0x1de28988848067 0x2032265c1b10e01 0x219c3d3454183e2)))) (q (q (q (w 0x190635d87cf0d1e 0x1c06282893d0f5d 0xe2c23286610d05 0xb0e00282c28cc3) (w 0x1ebe0d780810c19 0x127a4f1c0e515dd 0x25c24f8c195031e 0x23aa4fbc0790f3a)) (q (w 0x2cea4fccacb0636 0x1f5c02949fd88a6 0x14442da84430626 0x207640e80529407) (w 0x16cc40e839b14bd 0x12b440981770ada 0x293c15984c300ee 0x1de4108a030532))) (q (q (w 0x1e82409c5790365 0x1e5c14c481d8362 0x195c1994a03943e 0x14144c5897c940f) (w 0x1a2457e873292fb 0x191c3ca849f091a 0x27ec47683f69317 0x69416e43f78aca)) (q (w 0x2a544ec829885bb 0x28462118766941b 0x5561a681550d01 0xe6448d89e70f31) (w 0x14a248dc2951302 0x127417247e38fc6 0x267a0dec30b037a 0x15944bc42e5907a)))))) (q (q (q (q (q (w 0xc4e1898916893b 0xc4a48bc2ed0c05 0x199c1e343138632 0x20b442389b492f3) (w 0xbec02d84ec933f 0x17142e08b5c85f7 0xc6418f85388b83 0x19c02d805c936b)) (q (w 0x16e04388f505de 0x19e25481a31341 0x120a0d1c3810c31 0xe2c0474a179626) (w 0x237c59c8490811f 0x11345a388a30b66 0x228e47683e70aca 0x237e450896513b9))) (q (q (w 0x1ca21d6c9570759 0x153a359c72f0d66 0x27ca2d5c9470b56 0x2764360496593f2) (w 0x14c15b83390112 0xbb425381b48113 0xf4a253c35d161e 0x152c2a784a50192)) (q (w 0x96012807c894b 0x76a03ec8d111d9 0x2b4203dc17f00f6 0x2c6a4fcc19d112a) (w 0x23cc5ba4a219662 0x5660ac878e945b 0x8d23c7c2a30791 0x5a450b4a338486)))) (q (q (q (w 0x2cf452b87cc947b 0xd6e1ad8a488f9b 0x150a362c2930d89 0xe242a34a418b32) (w 0x1a8c2e4860103fe 0x147c28186510d42 0x10400681bb0326 0x25ec0ed86ef0596)) (q (w 0x191c3ca85bb0c22 0x204418585f30d76 0x9a436c400d890e 0x16fc13486da8327) (w 0xb2e278887883ff 0x1b6438684010a89 0x16c2185c5550406 0x19bc12f869b0596))) (q (q (w 0x6c417084670dba 0x10841a2846e8597 0xe2624e872a868b 0xd7c499806f0155) (w 0x108648c872a8157 0x1caa281c4470f71 0x259c2a243f587ea 0x1c8a328c203116a)) (q (w 0x1c92337c72d0dc2 0x1ca439686491086 0x171421b46a18dfe 0x1a8e21d87c68b8b) (w 0x1d422e0c5c70b81 0x113a2e3c5c107e2 0x1c7a225c44b1166 0x9a41ee87f701c6))))) (q (q (q (q (w 0x2c6c22587150222 0xb2438287590302 0x288424a85c70e8e 0x19945ae853b0406) (w 0x1d442c082890076 0x2772227c7610b82 0x10ec1d645c78d3e 0x1a7e02989dc875b)) (q (w 0x1ca235dc73d0e7d 0x1c9a2dfc72f0b7e 0x17043a846d98362 0x1e843bb8b588b83) (w 0x1b8614488028dbb 0x12b439247058af6 0x6043ed82cf0e2b 0x4da167c61d02f2))) (q (q (w 0x14ac16785c71072 0x5dc226821f0b62 0x7e436c82870e82 0x1c140f681f103ba) (w 0x1e419f8970859f 0x7c410d81768e7b 0x199442e473f83da 0x14b402684828e83)) (q (w 0x1d0442e859307da 0x1c1427f82cf0e7e 0x16fc167c1f103da 0x8244a586488e7f) (w 0xb3c39f8a81043e 0x14444b084fe859f 0x192445985350a26 0x20fc32444ff8ad6)))) (q (q (q (w 0x13fc2a585b30922 0xb3c1048207019e 0x12445cc871889ff 0x11243ed883f05a2) (w 0xb4439e85188e33 0x29943ed883f026e 0x1c641058769019e 0x5a40b5847f0a6e)) (q (w 0x2ad414588c90c56 0x5d410d821f152e 0xb3c0fc86d909fe 0x11fe24e88ec843f) (w 0x87c14488370412 0x93c11984de843f 0x152c1fb84850472 0x32406784f114ca))) (q (q (w 0x159458f849d1116 0x1d5441b8209040e 0x1b6437085c103f2 0xa4c56a421f843e) (w 0x127610f857a8467 0xa2c29d821b0411 0x16fc42e86650076 0x86e167821f093a)) (q (w 0xca10fc2ab06ad 0xb3e1b78483089a 0xc0432483dd1145 0x5dc167808b043e) (w 0x16fc13a827311fa 0x1400380cb019e 0x87414089470412 0x4c160421f8436)))))))) (q (q (q (q (q (q (q (w 0x14ec10442c1834e 0x87c10d821d0076 0x7c40bb42cf90ba 0xd5e21d84168603) (w 0x71c3d0880d0e49 0x2b2431884790fc2 0x1c9c0bb872104ae 0x9cc180825f03f2)) (q (w 0xd5c36c821f04ea 0x251c06580cf043a 0x1cf21b7c2cf0436 0x128437f829b1046) (w 0x8c439282430b06 0x7460e381d1101a 0xd0c1b3832f0e39 0x17640c087250a82))) (q (q (w 0x19543ca85d703a2 0x1c8412b86310c5e 0x7e439387b102ee 0x87c139830104be) (w 0x33c10e83570db2 0xb3c10d89470196 0x87e38281d186de 0x25a424886c302ed)) (q (w 0x251c10480cf0aca 0x8743aa815104e6 0x33e10d81d1043e 0x1304164880f0929) (w 0x21744828b1a82a3 0x1d720e8c57b0e82 0x1c92104c75f0b7a 0xec29d84950592)))) (q (q (q (w 0xd9c19e421b8af6 0xb3e0c0821a843f 0x12c427883e71241 0xec24386dd09be) (w 0x86c0ea860910f6 0x77428e82cf089e 0x86e36c81d10af6 0xb3e3b285bd0ec5)) (q (w 0xd9c52e88ef0905 0x1cac34f871e8603 0x289c19984870546 0x1c7a197c3fd05c2) (w 0x120c4ee834315ee 0x225447189d686af 0xcbc3a683571106 0x195c18086bb00fe))) (q (q (w 0x1e84304860f10f6 0x7743a081f10412 0x1be40f686d90af6 0x86c16781d103ea) (w 0x1d341b084668413 0xc0620e8895097e 0x7a197c97f0e75 0x274c296832b092a)) (q (w 0xc04197874d0906 0x1fc0eb86090ffe 0x7743a081f1064e 0x7440fa86f90db2) (w 0x824563821b059e 0x20043b642cf8af6 0x1e40eb86090f9e 0x120c44a84bf113e))))) (q (q (q (q (w 0x2b1c16786bb06ce 0x7743a0821b0412 0x74636c857b03a2 0x230c35182b100b1) (w 0x1f6c224843b12ae 0x1ff438e81d1089a 0xa1c59f405983a2 0x12a2104c1d112ae)) (q (w 0x82438e421b890a 0x237c57a86848413 0x1c744ab87d905b2 0x74414480590412) (w 0x82643b817680b3 0x164158c6e103a1 0xabc255853680b3 0x269c55e42cf8986))) (q (q (w 0x1a7427043018a6a 0x76c34b84de865f 0xc021abc181090e 0x8a20d9ca750366) (w 0x153c1d180c50506 0x1bec464844900a6 0x144c06781770ada 0x16419382b10366)) (q (w 0x884114436183a2 0xe8c41f80c50922 0x232422480530a9e 0xc9c067856d0df6) (w 0x5dc0e882b100b2 0x7440d9851306c2 0x6ce2c881d0819f 0x14442d9857505f9)))) (q (q (q (w 0xb2c393422183a2 0xb2e02c81d11592 0x1d1438182430b1d 0xa2416587470e96) (w 0x20fc41c84f103a2 0x107421d84510b4e 0xac40e885110442 0x6ce067872b0366)) (q (w 0x21ec39388790e41 0x1b644b881d70c12 0x7742788059064e 0x1f220d9c1b303ea) (w 0x6cc46488a10aea 0x744289851102ee 0x33c1588059064e 0x7441b98abc819f))) (q (q (w 0x1f6a0d9c2b1019e 0x8862da852f05b2 0x882165c6c90e41 0x74415880cf0366) (w 0x14e2067c1d1159e 0x22ac3ed88b3099e 0x33c0f882b10892 0x1f4c19241b383a2)) (q (w 0xf5438f8137060a 0x88619385411072 0xd0c3938305065d 0x26dc24142218442) (w 0x71e235807f038e 0x1b640e3822105f9 0x33c0f882b100b2 0x6cc2d784f113d2)))))) (q (q (q (q (q (w 0x2e3c12d41b383a2 0x14d2110c6090f9e 0x6cc2d481f11166 0x22ec15881d1019e) (w 0x6ce0e881b30b52 0xac40d982810759 0x238418241b383a2 0xd0c2d9832f0762)) (q (w 0x20fc53c84f10a22 0xc9c2628a55101a 0x1caa192c1f10e4e 0xa54390832b8656) (w 0x13c44b0887906ae 0x1c9c19383010466 0x6040ed860910f6 0x74402c83250e4a))) (q (q (w 0xac406781f10366 0x11240e342958db2 0x164119829512c2 0x33c0d982b103e2) (w 0x22bc12b405983a2 0x121429f8ab6819f 0xb0425641b38702 0x76c0eb817903ba)) (q (w 0x25c42b385be838f 0x76e02c890883a3 0x29ac25481790c39 0x80c35e88d10e4a) (w 0xf742c6813711da 0x16cc278855307e2 0x1cac24a8a6f0b6a 0x16436c81db08fe)))) (q (q (q (w 0xdd403e42958e4e 0xc12158c16b14e2 0x11e4367810b0fbe 0x1c9c53581d10e3a) (w 0x1b642b38a710686 0xb0614a825f00b2 0x76c16082810529 0x19220edc1db0562)) (q (w 0x2d820edc1db00b2 0x76c2df42958ada 0x8fc11a405980b2 0x9d43c341db82f6) (w 0x6a411081c68583 0x5dc24989cd0b1a 0x13a449485af09da 0x97c139826f04fa))) (q (q (w 0xf7441087710a16 0x74423d88b90532 0xb0453885670052 0x71e02c85bf0562) (w 0x3ec22d850712a9 0x124c1f382891166 0x112c29d888913ca 0xa2401d827f1636)) (q (w 0x2fa01dc059038e 0x5fc2e880d1071e 0x158c0b786bf16c6 0x76a05fc05909b2) (w 0x2fe05f817b0eea 0x25c41f68b0d0531 0x16040d481af017e 0x1cac1018595092e))))) (q (q (q (q (w 0x158a05fc059056a 0x9740bd862f1052 0x99413080bf0c3a 0x165424b858109b2) (w 0xad4395820303c6 0xfb44ff40bf80b2 0x5fc2f88135083a 0x1a3c3fb863302f6)) (q (w 0x1cac101871f017e 0x229205fc059056a 0x2fc0888721139e 0x19940b1816b0e16) (w 0x16415a82810dfe 0x26dc01d813707ce 0xec332846b0e52 0xec33285bf07ba))) (q (q (w 0x28d448b88ec817f 0xa0423f849314fa 0xec33285bf00b2 0x14545b140d1817e) (w 0x3ec33489ca81f7 0x4d64b8871f0716 0x4d432c86f10e61 0x11fc39583dd01f6)) (q (w 0x199405f85bf0502 0xec0b580d112e2 0x34447b88a481a3 0xa041f3847f0926) (w 0x199402c80bf0b7e 0x2fe42e803b8076 0xec02c87a30c91 0x22cc44240d184de)))) (q (q (q (w 0x29d454887db0926 0x1c1c5bb8505130e 0x5d401d87090b86 0x261a07dc26f00b2) (w 0x4d605f805911b2 0x139450e847d0b71 0x283433586a9090a 0x1984395856d14ea)) (q (w 0x1c5c450871f01c6 0x1124228861f0dd2 0x5d420e844d0876 0xec07d826f00b2) (w 0x3ee05f80d1026a 0x22e42d988a115e9 0x9bc01d80fb11a2 0x34409a81f702d6))) (q (q (w 0x272439540d1817e 0x4d64ce833081f7 0x1f320e3c03b0c91 0x71c0bb81ed04e6) (w 0xec42e80d100b2 0x74620e864081a3 0x34405f8b6b038d 0x1c0446a41db80b2)) (q (w 0x2fc0ed81c70f4a 0xee02c803b01a2 0x6743ed88bb13a5 0x192401d81690a0a) (w 0x5a4568405980b2 0xfc402c885c817f 0x166484803b8076 0xec02c82890af5))))))) (q (q (q (q (q (q (w 0x3463df872a80b3 0x71e0a689bb0785 0xee01d80591005 0x1661ee84650e3d) (w 0xde20edc289106d 0xb0c3954221869e 0x9fe22686a284bb 0x59e0ce80ad02cd)) (q (w 0x18f20cec03b0fc5 0x13841c5838309ea 0x181c3388811080a 0xb0601d86470d36) (w 0x1cba161c1eb12e1 0xc9638582b104d2 0x1cbc24289550cd9 0x164c2a985730a86))) (q (q (w 0x1f8c29384b109e2 0x177c41487290ae2 0x2cbc197c7230076 0xf0435582030492) (w 0xc9419743578076 0xf0435582030db6 0x92601d83570492 0x1c8c2d885710c69)) (q (w 0x1ca4158826f0ae6 0xd2c39143258076 0x65437f819d07e2 0x6ac3d9816f047e) (w 0x1cbc134825703a6 0x92408685d1064a 0x20404187290e16 0x175c2ee83570e3a)))) (q (q (q (w 0x80c2ef85bb0d56 0x7d401d820d0782 0x25c439582c303ba 0x74e2a98acc832b) (w 0xec08f88730c59 0xb0e1cd872a8493 0x1caa102c2050e55 0x153439543258ad2)) (q (w 0xd5e2a5872a865f 0x1caa1b0c54f0e55 0x14ec24a436f891e 0xde62a4872a86eb) (w 0x10da1cdc53b074d 0xec22b43a78076 0xf9e2b2872a8763 0x162a21bc56b0e55))) (q (q (w 0xec2c244498076 0x115e01d8586889f 0x1caa1cbc3970e55 0xe8439543998732) (w 0xe7e1cf872a8743 0x148a23cc03b0a4d 0xec2cf447b8076 0x11fe01d85a488fb)) (q (w 0x1682247c03b0a49 0xec23744958076 0x127601d85a288df 0x14a2105c53b0415) (w 0x14ec31c44a18076 0x12ae448872a8953 0x18b2249c53b0925 0xec26344bf8076))))) (q (q (q (q (w 0x131e494872a8987 0x1caa267c03b0a2d 0x26b439544e9927a 0x13fe3c1872a89eb) (w 0x15421e0c03b0781 0xec2dd45118076 0x145e01d85de8a2b 0x181a28cc03b0be5)) (q (w 0xec32345238076 0x149e01d864a8a4b 0x1caa294c6eb0e55 0xec33e452d905a) (w 0x14fe01d867e8a6f 0x27322a4c9af0e55 0x14ec4e7454b8a76 0x153e29d8a308a9b))) (q (q (w 0x1caa2a8ca890e55 0x2a5439545639526 0x15a629d89768acb 0x1caa2b5ca010e55) (w 0x134c395440f881e 0x15b601d868089a7 0x1caa2b9c9750e55 0xec1a345758ff2)) (q (w 0x15ee3fd872a868f 0x1caa2c1c9370e55 0xec2ed4585924a 0x162e445872a8b0f) (w 0x1caa2c7c53b1559 0x282c395433b8676 0x167e01d86da8b23 0x101e01d84070e55)))) (q (q (q (w 0x15f22d0c64d0e55 0x14ec58a457d8a76 0x27601d809c8b47 0x1caa2d2c03b0dc9) (w 0xba439545a7963e 0xad615a872a85d3 0x1caa2d4c03b0dcd 0xec37745b19516)) (q (w 0x16ee01d86fc8b73 0xc1a187c03b061d 0xec47443078076 0x16fe01d870c8b7b) (w 0x14322e0c53b0e25 0x14ec37b450d8a76 0x17665c2872a8b87 0x2d6a231c03b08c5))) (q (q (w 0xec39945db8a76 0x17c601d8a8c8bbf 0x21b22f9c53b1429 0x14ec4b546078a76) (w 0x14ce29d85328c13 0x17f2307cb9d0e55 0x14c39545fd8076 0x183601d860c80a7)) (q (w 0x1caa051c0a30e55 0xec0c5461d970e 0x1cac01d85568317 0xee629d83b88aaf) (w 0x1e6a30fc53b0d61 0x25a4395462d8076 0x18c6418872a8c5f 0x22d2319c03b10e9)))))) (q (q (q (q (q (w 0xec3ad46358076 0x18f6407872a8c73 0x1f9a320c03b1021 0xec46946478076) (w 0x192e01d864e8c93 0x15da326c03b1219 0xec48745778a76 0x196629d8a5a8c9f)) (q (w 0xfa2332c53b12bd 0xec2a243e98a76 0x19a64b1872a8a8b 0x1caa1d7c03b075d) (w 0x1bec395466b8e02 0x9de13b872a8cfb 0x1e4233fc03b13c1 0xec08f46818076))) (q (q (w 0x1a1601d89d4823f 0x26c234bc03b0f59 0xec3d7469d8076 0x1de03b872a8d3f) (w 0x1caa351c9fd0e55 0x276439546a9933e 0xfde1fb872a8d63 0x132a044c0890e55)) (q (w 0x129439544cb8076 0x1aee506872a894b 0xb922d5c5ab0e55 0xaac39542e58076) (w 0x55601d81548557 0x1caa35ec91b0e55 0xec4c546bf9146 0x3601d800c8d87)))) (q (q (q (w 0xd12185c03b0615 0xec32843458076 0x194653a872a8077 0x65214ac2950e55) (w 0x13c423f41958a76 0x9a404e825a8a77 0x125204ec111084e 0x1e4c23c4111909e)) (q (w 0x2b62364c7290e46 0x1b3e39287271016 0x48e0608123028d 0x130a0a3c0791065) (w 0x80c34046d98406 0xd842a985108db7 0x1b8612f887e8dbb 0x152a372c4310325))) (q (q (w 0x110c2a546e7917a 0x145a374c29705e2 0x119623286eb8cc6 0xef614b83bd05b5) (w 0x14e2377c1f906c1 0x58c30546f189e2 0x28d448b460b9476 0x1a5653e86948def)) (q (w 0x5760ae856f142d 0xc02211c4230b0d 0x144e139851303da 0x11fa2b7c34d0ecd) (w 0xd4423744fd89fa 0x2abc5af8acc86a3 0x1bee12581768df3 0x1bf655881f51209))))) (q (q (q (q (w 0x1bb4493856f0e39 0xa24396890503ea 0x114c20e87230532 0x1bf637e8455088e) (w 0x5e40c089c50e49 0x8c45c185b88e03 0x145431181b10e02 0x9d40a683750406)) (q (w 0x1c9c22984550532 0xc144de871c8e03 0x2374044871f0582 0x10740bc81810e4a) (w 0x22639382c70e42 0xf408a83bf173d 0x8d403c800b115e 0x7840ef86b90462))) (q (q (w 0x16e430886230ce2 0x6c439085150a46 0x77414582390e4e 0x22439381b10b72) (w 0x1c9c0d8841d029a 0xa6439482750e02 0x1bf4223845308aa 0x4dc127872c8113)) (q (w 0xb0611c8235029e 0x16e425981ab0d85 0xa2c17481dd0e5a 0x60413a814d0582) (w 0x3a160c5150c46 0x77439685bb028e 0x51e13a828b05d2 0x299419c83810ce5)))) (q (q (q (w 0x8e411a80df05aa 0xb0402982ad028e 0x145429186230ce2 0x53416b87250302) (w 0x1ca42238721083a 0x136422984550532 0xe6c06282da828f 0x37c07b88cb0dfe)) (q (w 0x6043d982370472 0xa640a685150c46 0x6640c240c58406 0xf0c256871d104a) (w 0xb541f182d90f16 0x31439282b3029a 0x3163948299083a 0x2d4c0d4807b02ad))) (q (q (w 0x122434384ef0bf2 0x1c7203dc48509b2 0x1ec24b89b910aa 0x1184202848505be) (w 0x1c7c316838b169e 0x1c84092841d018a 0x19c433385150c22 0x51c28b88290a46)) (q (w 0x111c22986fd0112 0x1ea203dc27508aa 0x1ec3914089812a 0x38c33040c588a2) (w 0x1c8438588a10e3e 0x107421d844d0dfe 0x2da43914147818a 0x31606281470333))))))))) (q (q (q (q (q (q (q (q (w 0x51e062878d1561 0xca159c78d0189 0x10fc22184ed0ee2 0x5dc39081a90e4e) (w 0x9bc34c82570b4a 0xce12f82730b5a 0x110c501851b0e39 0x1a642d287210e4e)) (q (w 0x1162160c5150bba 0x146c38e8b0d1406 0x1c9c0d48723076a 0xb0409386810c6a) (w 0x1c2c123828b03ba 0x14542ee80330e46 0xacc37e82030e52 0xb060a680c5028e))) (q (q (w 0x6041ba80670e49 0x93c3d9850d02f2 0x5dc0f5828b0472 0x177401987430582) (w 0x1bf410185150c46 0x51c062814d0566 0xc341d589b88067 0x1682033c65f0696)) (q (w 0x103c1fa860f0192 0x51e2a986ee8193 0x15b2159c16913f1 0x90c23b42c18686) (w 0xd2e4148516861b 0x1512016c02d0211 0x166c2a2439b8716 0x80c1c585bf0c5a)))) (q (q (q (w 0xefe3f885188757 0x4dc02c4405911e 0x103e37583c680b3 0x10f450b443f8e3e) (w 0xf2e1e585228887 0x1c7c1c080df081d 0x114e1b7845c881f 0x1b2222cc15b0285)) (q (w 0x12c40ce459b94d6 0x103e1e7840e8b5b 0x1d3c3a981e31039 0x161c30887510de6) (w 0xd64099460f8a2a 0xf441ec879c8267 0x1c940c087ca87a3 0x16ac2ebc5170bae))) (q (q (w 0x50422c877d0fae 0xbbe03582ef02b6 0x1e14177805107a1 0x37c20780ff07ca) (w 0xbbe00180ed01e6 0x9d44a388b106c1 0x28fa207c0530096 0x15c18f891106ea)) (q (w 0x12c12f85be8b57 0x42c20785d70b56 0xf641f2815b0236 0x29ac0eb440f8f0a) (w 0x17428a81a90c22 0xf8c360808d12e2 0x1763c2806b08b2 0x5dc02e81ef112d))))) (q (q (q (q (w 0x5043be826d04e2 0x4043c2806b081e 0x37c00e83cf01fe 0xc076815b01e6) (w 0x1cd40ec405d85de 0x145432b86110662 0x1b6402940ff8a46 0x37c11c80fd0096)) (q (w 0x2d4428387848203 0x7c4145827511ca 0x1c92198c15b0496 0xbd427681a90c1a) (w 0x175c2c143cf8a0e 0xdc44b883cf0922 0xcc426281a50f0a 0x81c145827507ca))) (q (q (w 0x56c0b9824b03e2 0x12a408d80528663 0x1ac22e81410296 0xf943c283e309aa) (w 0x35c001852b003a 0x2704035814a803b 0x741f180d70f0a 0x56c5c081ed02ee)) (q (w 0x46c080401d8186 0x3f439c80690282 0x17419880c3003a 0x3cc076815b05de) (w 0x205200ec0df0006 0xbc42a5405d899a 0x9845904069852e 0x43c08685a50b92)))) (q (q (q (w 0x5ec0bf86db0406 0x3ce0718a3281db 0xa6c24d84b10e29 0x3cc49685df02f2) (w 0x145431186ff0486 0x3f638f85230cce 0x204a080c3cd110d 0x5120a8cacb02a2)) (q (w 0x2dda14bc9e70232 0x1e5429242ef8a26 0xbdc3cb886a8663 0xd6c45043718586) (w 0xf3e44c87d686b7 0x103e15b83d50f39 0x11761b780050675 0xdb44ee81830c85))) (q (q (w 0x14c35882990aa2 0x11742b283a3081e 0x141b7801909fe 0x142c684d2800b) (w 0x1622984ff06de 0x661b789350d75 0x1f420c1c50b0d75 0xf34571436d8242)) (q (w 0xf361578a228747 0xf3407d891d0b69 0x60c274854906da 0x161207dc00506de) (w 0xd5c27a83dd0b1a 0x3ec002836f0746 0xf3449c82930307 0x158c2a4800506de)))))) (q (q (q (q (q (w 0x15940c1436d86de 0x15cc2088a788307 0xdbc14989c505a2 0xdb427380fb000a) (w 0x1bda002c5650032 0x60c1b782990636 0x162b2836d000a 0x1a9a00ccad30a69)) (q (w 0x47207dc50115fa 0x97208ec4191532 0x60e1cf83d3055a 0x172212ec3b516f5) (w 0xe6a149c0830102 0x261a108c211042e 0x154c197421792fa 0xcc6198849e8637))) (q (q (w 0x95a0e0c2170381 0x94030421784be 0x1861c0899a804b 0x604079436d8d6e) (w 0xdbe1c0814681e7 0xe6e450844d0905 0x51e28881470985 0x76a00ec0070039)) (q (w 0x112c58d41db84de 0xf3632c88f08747 0x1bd21e9c2af027d 0x1ab2207c079010e) (w 0x2164396441185f2 0x112e39486ed0e4a 0x1c9c535879310c5 0x17c4388444d8e52)))) (q (q (q (w 0x221a069c0d30eae 0xb5409f44538006 0x10440438ab1137e 0xecc54f413f88a6) (w 0x10f420a81430d2a 0x104402482f90886 0x28f21d9c13f029a 0x114e5c68443966a)) (q (w 0x1044043813f0766 0x22543ea83d2827f 0xf4e17c84190767 0x26fc15782d50671) (w 0xbe409f83d31562 0xdd209fc411010e 0xc1e786b70726 0x11343fa439385f2))) (q (q (w 0x10644f38055081e 0x14541e086110d56 0x2d2c1c98493145a 0x21c1e18ab10a06) (w 0x12ac0a684110092 0x2e32024c2f9027e 0x15621e84391072 0x15420a83a50905)) (q (w 0xbe40a6813f0092 0x1a82024c411010e 0x4041f783ed115a 0xecc44a82f90e3e) (w 0xbe420d80030036 0x6c44a87d51136 0xd0c307401b85f2 0xe540438b9b0672))))) (q (q (q (q (w 0x10741e7849311e6 0x6c17c84ab0832 0x1bb202ac4110092 0x183c20780d30266) (w 0x6c0248411010e 0xf0436b85150c22 0xbe4255849311e6 0x2bc40ee862a8037)) (q (w 0xa6400d85150c22 0x1545ca82ad137e 0x10741e7849311e6 0x12ac20880790832) (w 0x29aa00dc39505f2 0x6c20d4049810e 0x199c1e2401b85f2 0x21f414d871f0a46))) (q (q (w 0x106c20c83810036 0x287c4c4401b85f2 0x14402b82f909da 0x212439740558036) (w 0x21ac043c7230e16 0x172c1a18847072a 0x87c5588773067a 0x46c17c80031612)) (q (w 0xf22069c01b00a2 0x1c7c45782a90016 0x3240dc866703c2 0x132c291860d0b72) (w 0x6c40c086db0a4e 0x124439387250e52 0x42c01e805501a6 0x87c55840558036)))) (q (q (q (w 0x14408d82f91612 0x1ed41b040d38036 0xe6417983bb077a 0x1c55881991036) (w 0x14436687e90236 0xbe42d8814d0006 0xe02a801b00ae 0x46c001836908a5)) (q (w 0xbe400d8051067a 0x121436a886a8007 0x7fc41488f30e5e 0x1b6c10185170e4e) (w 0x34c39480030e16 0xbe43b9811b0216 0x1c8a001c01b00a2 0x21ac4a0872f0cf2))) (q (q (w 0x26241a585470702 0x23cc276848509e2 0x42c36d82030e4e 0xcf41a1877300ae) (w 0x1c2c02882f90006 0x16d2001c01b0236 0x1cbc33487ef1312 0x1a0412f826903f2)) (q (w 0x1c2c0018a850996 0x1543b9811b0216 0xe17c801b00a2 0x6e0018b030011) (w 0x129a028c2c3082d 0x1561ae850705f6 0x25e202bc8cd156d 0x47c26185230a7a))))))) (q (q (q (q (q (q (w 0x247a069c24301c6 0x1f4c199410190ca 0x1bc423f41338e3a 0x2c1c00d413f8686) (w 0xa8c50385228037 0xab621d867c843f 0xbce20e85b51225 0x150a17cc2490dfd)) (q (w 0x21c408f42fb8932 0x1cbc3e180c50697 0x3161218b6908ee 0x1cb45b4807b0695) (w 0x1594051435d88d6 0x21145bd825d0e4a 0xd840a381f901be 0x97628a86230586))) (q (q (w 0x1b7c1a189a90ae1 0x154c258825d1226 0xf0408f85df0cee 0x90c23583c306ba) (w 0x2b6a1aec72d018a 0x47c3c5855304ba 0x1cb4121871d08d6 0x4fc36f43698e52)) (q (w 0x154c258825d1226 0x177c1b486770dae 0x30c0f783c1023e 0xd7412f82750f86) (w 0x2da43968243018a 0x177a062c46b0786 0x464446413f8486 0x291c394425d873a)))) (q (q (q (w 0xd762ef814f0962 0x6c426f851f0b71 0x12140bc87b3150a 0x291c50d87bb0e52) (w 0x188c34d84b10e4a 0x145429285df06ba 0x31439682430786 0xe405940c588d6)) (q (w 0x1b40f588cf0a1e 0x5341e1824d05a6 0xdd41af8a488073 0x1c9415b84af13e6) (w 0xda61e181790302 0x80c3d980f7046d 0xda428a862301ef 0x1f0c489853a86d3))) (q (q (w 0xbb458684ed04be 0x774393828b04ba 0x2afc0da85bb0d72 0xd7c055805b00f2) (w 0xf0436b872516e6 0xd8202dc5150c22 0x16a102c205064a 0x66c3dd87250302)) (q (w 0x5dc0f780b31546 0x2ac55f839f040a 0xda44f9835f00de 0xf0c5b4803916e6) (w 0xe6062846b029a 0x67432b84b10269 0x16b431e405b8a46 0x2ae39481dd02ee))))) (q (q (q (q (w 0x16e0ec817900b5 0x14542dd86110e4a 0x1ca42b880ab032a 0x5dc14581c703ba) (w 0x2da401c871d0186 0x314169814d08d6 0x188c0c080f68073 0x2ae2c785150e4a)) (q (w 0x154c394851f0929 0x127c258859313d6 0x6a43938935090a 0x1b5c2dd860d0d72) (w 0x1a3428a86110782 0x117a059c1810a2e 0x18742c987210aa6 0x2a418c8311034a))) (q (q (w 0x154c40b40af815e 0x132454287290b26 0x1e4059872512ca 0xf0c037814d015e) (w 0x2ac4f98b6908d6 0xa2c12f82750f86 0x2da4169803903de 0x534062846b0786)) (q (w 0x10741eb80da8073 0xf84008834308de 0x1b40f583c10cee 0xe40ba817104e2) (w 0x53406283c316d2 0x934145401188d6 0x4437f403983de 0x6ac0d7883a8023)))) (q (q (q (w 0x7c43eb8a5c80df 0xf6c1ee89c10d82 0x2ae1b389dd165a 0x11e2057c243029d) (w 0x4439140b389f6 0x2b4468401182c2 0x664062c3db1142 0x28ec5c640118022)) (q (w 0x1c9206dc0110786 0x53c0ec829b16ce 0x1ca4535871d1246 0x12c432b86110dda) (w 0x25c42ef85230a2a 0x27741ee872d0486 0x2e341e1860b01b6 0x460a686ff0022))) (q (q (w 0x7400440db87be 0x1c8a09ac0eb003b 0xf0433b891308de 0x1e141a18311066a) (w 0x37409e815907c6 0x26cc09a81090272 0x1d0c017824b04ea 0x53400880db03de)) (q (w 0x1b4082814a81bb 0x4e606e80c2826b 0xa2c12380dd02ed 0x4f6008814d0272) (w 0x4f440389e70269 0x53409c828b0022 0x1b43bf8122826b 0x270a036c00702ee)))))) (q (q (q (q (q (w 0x12c3c281071132 0xa2c123806d020a 0x4d406e814d0022 0x241a025c0dd0186) (w 0x227c029406d81d6 0x115406582290aee 0x1e1414b80c10282 0x28405280a707ca)) (q (w 0x28606b89b30062 0x29644c88f500a5 0x29410585770451 0xf941f1811b132e) (w 0x2403281410296 0x91c06b806d0142 0x12c0a6801116da 0x1961c08ab68097))) (q (q (w 0x12e06e80c30095 0x1e14083882100e1 0x1ed411c86dc80e3 0x2a140a787248143) (w 0x10c423b8269080a 0x294038872e814b 0x93c396870b0472 0x5dc0a681eb0516)) (q (w 0x1c8c02580110e86 0x1294298407181b6 0x13c42a9805d0142 0x17c424e80c90586) (w 0xf042ab86d70e42 0x1cbc21882690dca 0x1cb403887290a26 0xa2c12787230e16)))) (q (q (q (w 0x5343a1817703d6 0x17602580db0022 0x1f042a1407184fa 0xf94396883d1126) (w 0x169439384eb090a 0x3a42d040a18406 0x154c1b089470196 0x1b5c390849d0586)) (q (w 0x29e12f83c10aae 0x73439784310142 0x97c00882730386 0x1c2c06d872300ba) (w 0x13440c440a18096 0x143c18b87d70183 0x7bc1a18571112e 0xbc4393402f805e))) (q (q (w 0x1c8426582c30826 0x11bc20e84250252 0x201401783c10cee 0x1c2c12f83e50f0a) (w 0x5dc0f7827b0e46 0x28402e804b01b6 0x11ba06ec01100e2 0xf042df86770252)) (q (w 0x1c8c385825f005e 0x17402580db02ee 0x37400880710142 0x2ddc5b58492805f) (w 0x1c41f2802e80e3 0x37410185a50e4e 0x44050817704f6 0xbe02e825f0096))))) (q (q (q (q (w 0x14d427883bf08fd 0xb0c1cb881f15a6 0x10c4368405d86c2 0x13c4391870b0e5a) (w 0xf9402e8ad30a6a 0x97c112821d0e5e 0xa2c13780db0096 0x534008824703ea)) (q (w 0x17600883d9005e 0x1cb421886e5014d 0x1cbc00887230e16 0xa2c13783e501b6) (w 0xbc123804b029a 0xd5427d40a18022 0x1574052800f0482 0x2a1423f849d0e4a))) (q (q (w 0xf0420286e50dae 0xf9421882690e5a 0x36c3918011041a 0x12144d08724801f) (w 0x154c27885431586 0x80c01985b30b6a 0x2b0c39240a58e5a 0x194414a84f105ae)) (q (w 0x89c03640a784de 0xcc05285b3030a 0x145c3558829014e 0x9bc1f2872d0782) (w 0x774385800f0e5e 0x91c0b9814d0142 0x1743948011005e 0x2cdc2a1400f8096)))) (q (q (q (w 0x36c391402f9656 0x150c105876e8097 0x1a242e48489016a 0x5fc59985d50b9e) (w 0x6bc0d58a8502f6 0x20a40eb87a903b2 0x1c9428a85170c22 0xdea02ec20d0b76)) (q (w 0x2a3c420406d87a2 0x35c03c897107a2 0x35c02e824702e6 0x2ac4136828b03ba) (w 0x4412380db001e 0xb40bb405d829a 0x72016c0eb0e72 0x3c558801101d2))) (q (q (w 0x67c145401d81b6 0x1e12050c24b0212 0x2840bb807380e6 0x5140a58b49003a) (w 0x3c5588011029a 0x1d4a052c05d01b6 0x1aac04d844d03c6 0x25c404f83c10bca)) (q (w 0x14e4276833d0dda 0x17c027831d0646 0x32c2df836080bf 0x17c0a1810b019a) (w 0x67c1f28785076e 0x1c06181b50116 0xb74011827504be 0x2ac40528271005a)))))))) (q (q (q (q (q (q (q (w 0x4402e80db001e 0x16fc2034007829a 0x97c3e187211226 0x50c0858ab104ea) (w 0x244a3878500d6 0x294138802d000e 0x17406d800f1562 0x422003c14d0022)) (q (w 0xb400e800704fa 0x440a680a504e2 0x17406d800f1562 0x46c08c8008800f) (w 0x13c51740239562 0x42401a802308b2 0xb400e827d1082 0x2ac4008814d04e2))) (q (q (w 0x1c02e80db001e 0x8c039802c806b 0x1c01a81450296 0x3c5588011029a) (w 0x279a003c05d01b6 0x3c558801107c6 0x1d5a011c00701b6 0x14c04f889308de)) (q (w 0x1245784035883a 0x1e43bc808b09da 0x184401a837f079e 0xf0428a86770dae) (w 0x1b0418f89b50e5a 0x67c16d825f07ca 0xdc4cb824b0142 0x440a682dd07c6)))) (q (q (q (w 0x1c06d800f1562 0x22a01ac01d0046 0x1b0444c837f11ea 0x1e14190814107c6) (w 0x42413e8ab1000e 0x36c007801d006a 0x1d5a01bc14d0022 0x11dc2e083b90f16)) (q (w 0x14e401b80530a22 0x226411c8023083a 0x1cb418f83e3132e 0x2ac40038785049e) (w 0x53400e80350212 0xde00880db001e 0x92c01b853515ad 0xc7c44c8109049e))) (q (q (w 0x740a680350f0a 0x42414180070022 0x440a6801d006a 0x7245a48140806b) (w 0x17401682710046 0x36c0078ab1029a 0x14a01bc011006a 0xc4c3c2404988ee)) (q (w 0x13c11c8048809f 0xf8c4cb872f0046 0xa2c127872d000e 0xd40168271006e) (w 0x440a68ab100ba 0xa2a003c0db001e 0xb0c4894023820a 0x1c06a820706c2))))) (q (q (q (q (w 0x36c0078ab10022 0x11ba016c59500ba 0x8a01ac5350686 0xd4278847f04be) (w 0x7141e086770dae 0x1740088007029a 0x155401687230047 0x3642ca857f0a22)) (q (w 0x3c5588011000e 0xd602e858101b6 0x15fc2aa802d0045 0x1604008800701b2) (w 0x3c558805d0b2a 0x250c227402381b6 0x1b5c011849509e2 0xa2c12f83c10d8e))) (q (q (w 0x1740e280350472 0x8e06d8723029a 0x9d428986fb0515 0xb60e28ab1029a) (w 0x1cbc01183e50e59 0x3c008805d005a 0xf94008402381b6 0x44075801c805b)) (q (w 0x2bc41768b42803b 0x5e401084ad011a 0x27dc28a861103b2 0x25c407f402183ba) (w 0xa6c15e82b9013e 0x1e1400e80d90042 0x8c1f184d70206 0x53414581dd005a)))) (q (q (q (w 0x174003817704e2 0x4406d800f1562 0xd617a8b428043 0x1aac01a844d0e45) (w 0x8400485950782 0x5340bb82710516 0x2ac400380d500ba 0x3c00887850046)) (q (w 0x1eec225402181b6 0x86c2a1403592e2 0x11bc59982d70b2e 0x1bb41ac87250d92) (w 0xd42dd81d703b2 0x20a43918729089a 0x145c33b86ab0c22 0x6840cb83c10a2a))) (q (q (w 0x69a01ac59503ba 0x1bb40bc83590b5a 0x1ca428a861103b2 0x40c01a8a6b0e46) (w 0x36c0078007005a 0xde01180110042 0x25c45478b7f0181 0x8c01a803700f2)) (q (w 0x2ac406c802d003a 0x4408180db001e 0x1c0828021000e 0xf0435540078022) (w 0x29ac2da84f108f2 0x8c394807b0f26 0x1cbc55882750096 0x1e06d800f000e)))))) (q (q (q (q (q (w 0x1c9a007c2e50e51 0x2e3c2df40118996 0x8603c85ba803b 0x1c9a011c2930b9d) (w 0x6e423f402d8db6 0x11ec247816f08da 0x157427c855f0c2e 0x1d9c2cb847a806b)) (q (w 0x8f4227803506aa 0x1fc435586c70482 0xd628c83c10bbe 0x189c13384fd0521) (w 0x127201bc2450c4a 0xde01b8213042a 0x177a024c967078d 0x12e121856d10a2))) (q (q (w 0x13e2d483291055 0x3e409581310d1d 0x188430d85eb0f9e 0x114320405d9576) (w 0x63c0ea40438086 0x7e40d9405f8322 0x60458e823700d7 0x194c32d87f280e7)) (q (w 0x195418484290692 0x149425f856d0cc6 0xf9c515408d8a2e 0x11243c487b28137) (w 0x10dc423409f8962 0xd625980348143 0x11c4052c34313bd 0x192060c41d13ce)))) (q (q (q (w 0x2564246406583f2 0x9e413b8176819b 0x36643088c281ab 0x1a4c50d8179013d) (w 0x36e15b835a813f 0x3761b187ef0035 0x3a644a87d5146d 0x3ae15783650671)) (q (w 0xf043b386d7061d 0xa34147842d0aaa 0x182441788e081f3 0x15b207fc3751346) (w 0x12141974103869a 0xebc27b855309be 0x95411b4105835a 0x19944a88a68820f))) (q (q (w 0x29a2084c43b075a 0xea430e411b8556 0x6ec26f41238c8a 0x107c300412b835a) (w 0x9440d184168263 0x15543688495083a 0x1e9433541358216 0x16d41bc885e8273)) (q (w 0x227209ec50510d2 0x50628287b705a2 0x22cc063813d0825 0x295c59e80190fde) (w 0x6a063c5050a5a 0xec42e2841d0686 0xd8c4d28100827b 0xbdc1b8850501ba))))) (q (q (q (q (w 0x23ec2968ad281bb 0x19c55241018a0a 0x962033c6ab0d5e 0x7e42a9810b0222) (w 0x44655b8357082e 0xe044a98a0f0b5d 0x50e2a185470aa6 0x19020a5c2eb12a5)) (q (w 0x27720acc1b112b6 0x58c45b417182c6 0xb220b9c3670fd6 0x626144818586ea) (w 0x27ec1f989c100d1 0x6562a68a028323 0xca0cbc89510dd 0x1bc0eb4033888e))) (q (q (w 0xa2a037c5150c22 0x66e0ee81cf042e 0xdf20cecb3100f9 0x2aca0cfc4831172) (w 0xa2a0d0c29b02f2 0x2a4509813b0e72 0xb7c0ac402b8056 0x4ae245812a8153)) (q (w 0xdac3f28a631185 0x23fc57384188277 0x77c45741a3888e 0x2bb411a41a583c2) (w 0x69e40e818103ba 0x41e0c081070c19 0x214c14c86bd0589 0x98c2d241ad9202)))) (q (q (q (w 0x139444e41b383fa 0x15b420e83430c3a 0x32416188cb097e 0x72602a8a028387) (w 0x736567865102ed 0x141406381f103da 0x73e2e9829e818f 0xd9c00d84391405)) (q (w 0x7ae450813683af 0x120c0ee8021113d 0x7b61b38163165a 0x272a0f8c4db1405) (w 0x120c0cf831113da 0x24ec16c88ee83fb 0x2ac51083ad0906 0x5ca102c3670566))) (q (q (w 0x5ce0b183a30c16 0x36444f83371439 0x3661b380ab0906 0x2afc1d084930c05) (w 0xc17b888d1302 0x1a5c290847e840f 0xa2c13a87c31226 0x95412982310472)) (q (w 0x188c2dd860d03ba 0x2e3c1e086d70a2a 0x1782105c7250302 0x2c106c0850b9a) (w 0x1cbc489847e8017 0xdac3f2899509e2 0x82c0ee82530e52 0x45400585bb0c1a))))))) (q (q (q (q (w 0xc9c05b87250e42 0x82e04883c10dae 0x77c0d285d50945 0x80c12a87a100be) (w 0x60411a8237041e 0x1c843948115020e 0x145431186110e4a 0x8da02fc5170d1a)) (q (w 0x244c0c0847f04a2 0x1f944ca84f10e5e 0x17c39281f506d6 0xf0436b85150c46) (w 0x42c103820b09b2 0x151c2428a2c80bf 0x2d3a083c88d0702 0xdb2103c0e70d4a))) (q (q (w 0x81c38f88f10a66 0x82e101849701be 0x2142a1821500dd 0x434485e30912) (w 0x63c0bf819b0ba6 0x82c55d82370472 0x41c3908113022a 0x17c24b8a850406)) (q (w 0x14542ee862309b2 0xc9c04885171052 0x2dc005405f8216 0xc437f406f807e) (w 0xbac23080b10532 0x1ab438f879f0702 0x80c1fa8529156e 0x1e4037823703f2)))) (q (q (q (w 0x60440e860d03ba 0x1c9c19380910362 0xc6248810b0e4a 0x80c3e1831b08bd) (w 0x8dc0d381f904a2 0x6c40c0860d00de 0x12440188721171e 0x184429186670e4a)) (q (w 0xc9c04885150c46 0x83e02f87270e46 0x17440f480450445 0x215c2f4816f0c26) (w 0x43c07680a8842b 0x212c14c870b01d6 0x85439787dd0346 0x8bc5a2825f0372))) (q (w 0x1ea435c818d02fe 0x184419380b700de 0x146443d85150bba 0x6c424b810b0122) (w 0x153 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(1,14698537099),(2,1058472921126355058),(3,1761313),(5,2877795668186798088202),(6,307043890381960378622180409382),(7,113648325319812956455591992),(8,15703965722),(10,563012083009576977),(11,1139539913442287831),(12,1085497266796888209),(13,1058466873409667279),(14,119857237352508),(15,127558852821160),(16,9597411376),(17,2914819775018672734223),(18,3033010250484760710086934307056586841747759118),(19,5679282685920724468779951402958865),(20,1080981022584717456),(21,435803256654214223140893081735),(22,15704416282),(23,61483082651646043738691925549800374316),(24,465557791658547609270476745569523311845403),(25,1139532216457388065),(26,4612231016111619711009),(27,7707625170668625273859073011679256),(28,1121499672650973329),(29,990912322330320938),(33,58830448975883),(36,12618563858737716748310),(37,8892123343589384388633),(38,132506252452040),(39,104575662474886724830101533),(40,990912328974418034),(41,995415378846400626),(42,132506923425997),(43,104580422126690152271659034),(44,103372345069027075898105947),(45,91282422285617300163133454),(46,34760048660537472014557206),(47,71032656976037579420074011),(48,1666456670857748530),(50,124252465029171),(51,7484508759695528735564745124012111),(52,8670960626972396986483),(53,6644457523),(54,1040449725315358862),(55,351295615885508623),(56,9335137998011389780083),(57,108210298300753607003856918),(58,544755279439118145865691332752),(59,76473450461718548955234418),(61,9335061429120135864353),(62,136904298954897),(67,1135030261869314080),(68,11142315350214140239889),(70,309519467786277807756434522144),(71,517963990765600790),(77,1139547610694393970),(78,114860719424487788259270685),(79,69823804979453879015858232),(80,9335156015710917484658),(81,8634067138824910782578),(82,9298244509318174548049),(83,911200342327382881062299246640),(84,69823546688973964262465559),(85,1085491219684516000),(86,15101305032),(87,66528037625881),(89,7464236253308889878526526742724648),(95,132506252443801),(96,58491143578514248248106271646279278624),(97,12684951709),(98,15101255825),(99,9335137998014544199794),(100,124259512541298),(102,4206335084793312657414),(103,94902890647218711393550342),(104,1139547609016713330),(105,66528171712537),(106,9335137989764784038002),(108,72846414743959527830970528),(109,1058472921126330575),(110,76473450479741194271842418),(116,8523409193480704614602),(117,1040445326933696657),(118,63229099565085),(119,13577312604388663763017),(120,12987070831177098764368),(121,1396182411851259929),(123,1396179108953858073),(124,37783396492998536334155853),(125,37481165011069980727779372),(126,14362542201),(127,42041866001037499714235459890570707059),(128,76473450479735143601938546),(129,53331615809553),(130,114861309107808598112428077),(131,111834309270469970332901426),(132,9335106467319594090611),(136,559615396757690417792672432188),(141,76473192180282117944770674),(142,990912328102019210),(143,8121122841),(144,123709286916303),(145,1013430327111704690),(149,109420847483397314911281197),(152,14647151694822637142088),(153,12323460982407812431886),(154,940946263575440282888371535899),(155,14362542103),(156,76473708761182573151199346),(157,72846414689906435355443345),(158,106394143082204136831983648),(159,8121024537),(160,76473708761182573487063239),(161,7505118023555179703296150748282930),(163,945822449852153878),(164,14161445043),(165,626471413208890030132980998347),(167,66528037625912),(168,9298280541963820024039),(170,53331615752209),(172,34458333921656550453231622),(174,123708950945945),(176,123709487816849),(179,15100747921),(182,8892272009660383592600),(183,222104838832168),(184,1085491220020125853),(185,8892384609550498128029),(190,1612355193965133865),(193,8486470658337264525426),(194,9298280541963685781619),(195,9187564042676491477199),(196,1121528814071767155),(197,50583642456090),(200,616566986015765828475464917107),(201,563016481593065501),(202,8670983144970533855347),(203,9187491979033931481248),(204,123155772538913),(205,11585384028585320652839),(206,136904298946705),(207,72543851202616101191286928),(208,127000237367335),(209,109417121713999877736587306),(210,508934798727790598),(211,93702893700318979666272278),(214,581901339779394358798319730802),(217,68727195131957),(222,269898132273184108093777444874),(223,128452353101016640017219596),(224,9335137998015014060238),(225,41210956511948211891989021212076154912),(226,16174710961),(227,8892339553210977157153),(228,132506923524303),(229,1121528813870391469),(230,1139540459640914034),(231,454634856566646314070058218571981205356550),(232,126039851265291479042154522),(233,1139543212648005749),(235,1085496717913841871),(237,139104932937909),(245,123708749578263),(246,1085491219147235431),(248,8671005666267541192911),(249,1121528812259319953),(251,131953543487632),(254,56829365167630458233721542523000848471),(255,563012079183962138),(258,8892384609550565236896),(259,7504776311600451459777816042815498),(260,1139540462862172328),(261,61481480581475225940488433811843072010),(262,2877773149089082458118),(263,69521499701519292951691291),(264,517963990765641781),(266,4036862296358253260626399832403324288572194822),(268,1878064819844915225),(271,463918595677175822),(272,508963388580814865),(281,1139543210634739888),(292,9334899244553942073369),(319,76473192207307015183794383),(324,16980582641),(330,1139542662825025650),(338,12619077196526933065735),(341,9335106467318923386994),(342,1139534415481184370),(344,139104932864145),(345,132506252435609),(346,1139547610694869106),(351,1612401923276464215),(352,14026547232),(353,120410953375858),(356,9298280541963685781730),(357,12766200861180407545948),(358,136905574121644),(359,8892371099300700741833),(361,16711622828),(363,15772475506),(372,9335174000970690699378),(375,139104396075234),(377,1062972671993020509),(380,9334899261597983449120),(381,111829918476949987696984103),(382,132505379897520),(383,9298244509316563935374),(384,1139543212715114672),(386,128657490829387),(387,436899196801646618),(389,563016481593057340),(390,68727597850649),(405,70730462468694406227099762),(406,76473450484245341574242449),(408,57181517660198),(409,1504245711217672206),(413,124258907996274),(418,1585320401255915597),(419,13245271208861257801798),(421,1139531664621248537),(424,1585329197751697485),(425,1747449987371507729),(427,134155586912370),(430,932324845579722808),(432,134154512908402),(439,64329081315379),(442,15705333875),(443,139104596238397),(452,1139547608681250930),(454,846778493143672122828983975942),(460,120410819158130),(461,1139534415212970144),(464,120410684416114),(465,1121528813467205789),(467,193520556703776),(469,563013181447528474),(470,1139543211977171104),(471,1711436585663029293),(472,193520556802080),(480,413),(481,123155504037921),(483,188022327492630),(484,188022327394326),(485,47834259308566),(486,69823509831548701609443443),(499,139104933027954),(500,1139539913441747059),(507,76473745564587181741637746),(509,563016481593057309),(516,1558296054712582170),(517,1558295504352788506),(528,1139547610694828146),(529,563003285842821152),(533,1837521980522823709),(535,13577366650333239771216),(539,139104664330354),(543,14361968662),(545,123709756661913),(549,13577920662914649423969),(550,13577938677313427341409),(551,206716307144808),(555,1693419988130267192),(560,1540284404713799705),(561,436899197137190941),(562,63228026216470),(563,12765628834750780792858),(564,12987052816778052313120),(567,193520556802128),(569,12987016787981905428497),(570,1585329197751205905),(571,68727597850680),(572,1657386792527724592),(574,1711436585663037532),(575,1711436585126035516),(583,1657386792527921200),(585,15436898419),(592,1657386792259289136),(595,1085496716705767562),(597,986406529451376754),(606,37783396483989687744757812),(607,6510313504),(609,3758506006),(611,1139547610761887858),(613,7181139994),(615,66526292361241),(622,13356005721448725045327),(637,37783101318056363772248104),(644,9187564045425672847533),(646,1139547060938580083),(648,8121122872),(649,16980517037),(650,432),(651,420),(652,416),(653,9334899240155895947312),(657,428),(658,424),(660,124259109585010),(667,114860719424487788796141597),(671,563009333156724765),(672,132506654998697),(674,63779392602162),(679,76473708734155476956676211),(683,68727127891997),(684,8195009592078595304595239553302568),(688,36272091640008665385730100),(691,1139547610023583904),(692,623994324019996184869802205299),(693,990912325082046578),(694,6510215200),(695,544988887400439825),(696,131955220553809),(698,9335038901779036323954),(700,1135039612953878697),(701,1139547610090455154),(702,138554908246131),(705,9298276030114096889970),(707,53332488618016),(708,1414216053290786842),(709,1139547610761625714),(711,1135044010798555251),(712,9335174027361318928498),(717,1657456619301240940),(719,4026941466),(721,76473708689116178658041971),(722,7181140018),(723,1139547609687883890),(724,436899197002973213),(733,6912606222),(734,4464580496828504932390),(735,7718010906),(737,626472622171535567917967384691),(739,1139543211977138336),(740,213856219643910),(741,8486466158039661658246),(743,213308745809960),(744,222652312666118),(745,224851335921670),(746,224853617901608),(748,1058469622188793970),(749,139104395567219),(750,3547451),(751,8121024568),(755,3514641),(756,216057524879400),(757,3514649),(759,3318043),(760,1711436585126035485),(761,9335169526511544582259),(764,3318049),(765,218256548134952),(766,3579082724901046714385),(767,3187043),(769,129207784521866),(770,3318091),(771,1067473522573025395),(773,123709488226461),(774,6912557070),(776,3547439),(780,13651153631026661179442),(782,990912328974811250),(783,136905372278899),(785,3547447),(789,132505983885488),(790,517964540790104090),(791,1139547610090717298),(792,8634089657373205602418),(793,303),(794,7717863450),(796,56630687948822),(797,68725987041312),(798,136904768397426),(799,34760011924705549935132697),(800,58830449360938),(803,486447589735653418),(804,53332421115933),(805,3948067152569081397327),(806,8080367511959551344662),(807,13577938677313427013680),(808,1139540460714762354),(811,3514703),(814,1085496717980950733),(817,3449175),(819,3514711),(820,1139531116543623282),(822,131957099831405),(823,136354474885152),(824,3514715),(826,623996742093032377856596476104),(829,9150666050929377345680),(830,139102986346610),(831,117657945563215),(832,7181058074),(833,1558296054712647709),(834,15054128499941815476256),(837,3383655),(838,3449191),(840,16711950422),(841,1040455773166624934),(842,136904298848413),(846,85768014364714),(847,6912860171),(849,1139527816330846322),(852,76473450484238745779642482),(854,986402131404865678),(857,1135039054674198608),(858,66528239034471),(860,166033436753934),(863,9335174021313937981554),(866,9335169526511208890573),(869,1693419988130340967),(871,1630431723404550252),(873,8486488679886492393677),(876,7717978134),(877,7718395930),(878,945853786403782712),(880,139102985756733),(881,28455182449),(883,990912328907702387),(884,9335110967620351402099),(892,1139544862318485736),(894,1139543211910078497),(903,62128917176352),(909,1585335794820972573),(923,68725986557981),(929,103365435662481),(932,138544975405088),(947,66526963794000),(949,9150666051479267893455),(957,1058459725644046478),(960,132506251952273),(962,14430077081),(965,62128917282895),(967,1540287703248658454),(969,131951059804241),(970,3481959),(972,1058466873409683663),(975,116562259992721),(979,1666395641519759447),(980,166033436835854),(981,63145794622824019616750662465285308460),(984,139104395559032),(985,170432020283430),(989,1044962121573064870),(990,1121528814138876129),(993,12684861564),(994,3514721),(998,1139543212648005808),(1001,126457662332999),(1003,1040449725382910154),(1004,139103322103961),(1006,1139531116141191322),(1010,1085497266461343889),(1013,132506251927705),(1014,1585335794821455904),(1023,3416411),(1026,1139543210634641553),(1028,13208413754460270542886),(1029,128650578813027),(1036,8855446075509857976462),(1037,8523382166934332252302),(1038,166033437286448),(1041,139103321661585),(1042,1040445877024596103),(1043,1414199009651957786),(1044,3449203),(1045,1558298803491651613),(1050,203417436708962),(1053,1918659564040838266886),(1054,138555109056627),(1058,170431214977074),(1059,132505379938511),(1061,1139531116543705242),(1062,196819494387782),(1065,1058466322848465038),(1067,172631714603050),(1069,85771571437601),(1075,139102985822269),(1083,139104060407989),(1084,1630362445917413455),(1085,3416427),(1088,1049465171377447046),(1092,9298172442926029996188),(1095,14020088508102268911676),(1098,123709890977992),(1104,15101255884),(1107,14228750535),(1108,123709756219537),(1111,229707772936142854),(1116,123709823721632),(1119,828759099735015581),(1120,28723617905),(1122,9664323599),(1123,1058466322915647686),(1131,16980385949),(1133,563003285842837578),(1138,132506990739625),(1139,13356005721448725102666),(1141,1121528813870252208),(1148,13577312604388730871887),(1151,139104060399773),(1153,9298244509318241714380),(1157,111230473644551600941629537),(1161,138553499271261),(1162,113813010128967),(1173,8671005660219488985293),(1174,188022327394329),(1175,1058469622188753101),(1176,1058466873409683661),(1177,113813212414094),(1183,123709354016928),(1186,1139544861982859464),(1188,100949475365906288218857546),(1190,14430077048),(1191,1040455768401371274),(1193,9335151511563212128460),(1195,1139543211977072800),(1198,123709756670109),(1206,8486466158589753491595),(1207,14020088512500382474269),(1208,13825605647),(1209,1067481769178652810),(1216,1058466322848104590),(1217,1612345848116207695),(1218,76473745650166570851860680),(1220,1067469673812541582),(1222,108208011521560239842902054),(1223,139104597278877),(1224,139102986149997),(1225,132506990542993),(1226,1139543212648169617),(1228,1085495617529675945),(1236,132506722107537),(1237,132505110978665),(1243,10805313552),(1251,188030649032726),(1253,1540357530223042642),(1256,10201260055),(1257,1085491220020101280),(1261,88518270001231),(1262,1085491220020125856),(1263,9298244509318174605513),(1265,170430141087763),(1267,121510733349021),(1271,1098979471732318311),(1272,1612345298024603689),(1273,16711868620),(1274,1121523315976560841),(1277,16711778457),(1281,129207314800844),(1282,1139539913106366621),(1284,132502963200081),(1287,130306826453197),(1288,563016480385097808),(1292,8671005660219421368459),(1295,129207314849999),(1296,1121528813467689120),(1298,75264303276670885614444697),(1299,13355924648408021327914),(1300,32039633624114613744893962),(1301,139104597401773),(1302,129207784661199),(1308,11275657359),(1310,123709823770777),(1312,111830250518345513156714546),(1315,132506722099345),(1317,213862662881379),(1320,136354475983053),(1324,1121528813870399656),(1333,16107307057),(1346,15503081578),(1357,1044962122311016591),(1360,123709823770769),(1371,124258908258418),(1373,170432020283414),(1375,113809252556943),(1377,13577348635934797389872),(1379,9298244509318174744777),(1380,10469728283),(1383,16980091048),(1385,132505379938449),(1387,136355549880488),(1388,199018853261410),(1389,138553095626845),(1391,1139547611365474472),(1403,12322888959833724805134),(1404,1824026575072108616),(1405,1837537373954220104),(1406,224858248519724),(1407,196819561537634),(1408,106390084321065885076029457),(1409,1058466873409659027),(1410,122115527869590047027462184),(1411,1058466322915647623),(1413,1121530463808970936),(1414,1139539912234213546),(1419,1558298803491717149),(1421,1121528813467697312),(1422,1612345298024849487),(1426,199026839224427),(1429,170432422887465),(1430,1085491219214500000),(1431,136904298438801),(1438,1139543212648169648),(1442,172630506700850),(1448,9298244509318241558704),(1449,222657211752454),(1450,91882384153824787821821968),(1452,1612351895698735207),(1461,1139543212648358057),(1463,83572548182049),(1465,101166680875153),(1468,72846414748459278966317201),(1476,166041959661582),(1479,14631010331),(1480,100949475365906288218857486),(1485,1085484072322023622),(1490,1121520016971915467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2259379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177426182390335 0x41410a40b78a2a 0x2dc0fc80bb0406 0x1ea435c818d02fe) (w 0x1b5c28a85dd0c22 0x6c428c887b0782 0x17a42f080848177 0x8dc133817b02fe)) (q (w 0x6c442b8623168a 0xe6420b40858bba 0x206c22080850406 0x1cbc05d8079007e) (w 0x146443d85150346 0xc9c048810b0362 0x22bc344812a8177 0x5fc05b80ed0ba6))) (q (q (w 0x18443d486b9031a 0x66e28c887b0a2a 0x21412f884b0e5d 0xd82042c5dd168a) (w 0x80c1cc84170776 0x1e440d808503f2 0x1c2c087810d0336 0x24428a80a90176)) (q (w 0x125c0858727064e 0x844349871e810b 0x14842c340bb86ea 0x564245840315b2) (w 0x6e40f4816f0176 0x2d4c5a286870c2a 0x6340bc817f045e 0xc9c03787a90d72)))) (q (q (q (w 0x21ec28a85dd0c22 0x44c24b87270a32 0x1a1c095406f822a 0x2dc5a988af0406) (w 0x1ea435c818d02fe 0x146443d85150c22 0x1fb43e140bb822a 0x8d40ee82390516)) (q (w 0x2ec106817f03aa 0x44c08a81b100de 0x125c0428721171e 0x1f1402f8727041e) (w 0x145431186110a46 0x17e39183270122 0x1c2c2b588250011 0x15b438d841d0686))) (q (q (w 0x161a037c0030762 0x2afc1a18b03083a 0x27ea05dc853118e 0x13b439686ff0c0e) (w 0x1c7c0d4813d125a 0x1c9454282b70c6a 0x199c5168485109a 0x145c34685230f8a)) (q (w 0x4ae14d82f709b2 0x4f602f87230176 0x18dc20480ef0261 0x13ac13582df09e2) (w 0x6ac109872909de 0x18d43d982ef0352 0x1c940c084930b7e 0x229c19f40ef8b2a))))) (q (q (q (q (w 0x1c7a098c79f0ef6 0x8c40c181a501ce 0xa2c58682390532 0x18340ee81a9035e) (w 0x4c403c8abf0b76 0x1a8c3cf89950e52 0x19c4092827501de 0x1aac28a86230a46)) (q (w 0x37c39281810782 0x3bc324870a81df 0x1fb439740ef860e 0x148c3e280ef0263) (w 0x17c09e87210e46 0x1ca4053817681df 0x7740fa81ef0e5a 0x9d45b9828b05d2))) (q (q (w 0x1cb44048728814f 0xce406889950536 0x16a416f83810686 0x29c385882b162e) (w 0xf0435585230ce2 0x8e409885170d1a 0x8dc11a81f90406 0x1f14392818101de)) (q (w 0x1c8c28a86230a46 0x1c7a053c13d0e42 0x82c05a80e5079a 0x118c13540b581be) (w 0x236c10985fb0c6e 0x18142e882e70722 0x5fc0c7821302de 0x6bc05a82371576)))) (q (q (q (w 0x16fc10186350356 0x188c19380a7150a 0x136428b88290a2a 0x4f43908723060e) (w 0xd7439640a780be 0x8b409b828b049e 0x20740d380c903ba 0x188c30887250922)) (q (w 0x2d5422b40b58a2a 0x154c396861315b2 0xd8406885e9090a 0x6e40c6822b156e) (w 0x2afc3d486b90742 0x1844334881b00f2 0x21ec1e086c70a2a 0x7ec0fc80910a32))) (q (q (w 0x148c3e2806e81df 0x13c40a8866c80df 0x1bc397413d8e5e 0x132c12f80b501de) (w 0x17c39186db0d02 0x15a037c0a70e4e 0x69c306800b05c6 0x6c436d87250922)) (q (w 0x15e340820103f2 0x54627084f105e5 0x1ae400582e30812 0x8040d88721045e) (w 0xec41ff815082b3 0x5463908723087e 0x1b456b8a390f75 0x1bfc3a1815116f2)))))) (q (q (q (q (q (w 0x1c8c393872d0492 0xe0420e818a80db 0x1f1403680d10b4e 0x1c8428c887b0a46) (w 0x97c02b81590262 0x6c434084cb03f2 0xc9c39187210db6 0x184429187c50ce2)) (q (w 0x146443d85150c46 0x17c03787270122 0x2c1c0454057814e 0x106420e85870686) (w 0x17e17b80031302 0x151c1c08a0f1405 0x6a427784ed090a 0x145c41482030c6a))) (q (q (w 0x1e4c2b6406d85ee 0x231a037c2d701ba 0x17c085812b0582 0x75404b858680bf) (w 0x1c2c076812d0d72 0x18440d88b450346 0x146443d85150bba 0x22e101810b0dda)) (q (w 0x1c9436784871481 0x13842ce83b0814f 0x2f42f78117008a 0x1cb4595861902de) (w 0x20a431185230f8a 0x6c428c887b0a2e 0x2d1413382690366 0x1cbc28a85dd0406)))) (q (q (q (w 0x62409e859a808b 0x1cbc5a280a7008a 0x14542ee82030116 0x145c41483c10d56) (w 0x1c8c1fe851910f6 0x25c2b640458e4e 0x22e392881d0c1a 0x10fa04bc1b10dda)) (q (w 0x174c1c0871f01ce 0x1074215841700a2 0x1c2c087810d097e 0x15d416381b10346) (w 0x42c28c887b0fba 0x6c4308808a817b 0x277c3c940d18a2a 0xbac2b682990686))) (q (q (w 0x107420b84190732 0x2f406880dd897e 0x1c9c376810b008a 0x11602b872300be) (w 0x121416f894f1311 0x6c42788ad909c2 0x16d420e84be817b 0x7e412f8669017a)) (q (w 0x184434084cb012e 0xc28c887b0a2a 0xaec2948b9a817b 0x1384004848505be) (w 0x167408c872915b2 0x1aac25f80dd0f56 0x146443d83c10dae 0x1cbc13381b10006))))) (q (q (q (q (w 0xb242cd4009892e 0x1cb409e8ad9090a 0x3440fc870b0012 0x1cbc34084cb104e) (w 0x1c9c02286db017a 0x177439186ed00be 0x21ec1e086ab0a2a 0x2642004c0570a32)) (q (w 0x161c23c870b083a 0x1e4c3948a6b0b52 0x12fa022c3c10d56 0x176c0388acf05e6) (w 0x1c8439180450a0a 0x148c3e2813100bf 0x15c00487210e46 0x14bc05086f8817b))) (q (q (w 0xbbc242849f0962 0x145c34680450a0a 0x4c416b87250302 0x1c8c29187c5017a) (w 0x28602b80090e42 0x213205ec4f10b6d 0x1b3c2438181001a 0x21ec28b868d0e4a)) (q (w 0x2f2006c1b10a32 0x100c2a284e10aa6 0x146443d841d0802 0x97c0d884bf017b) (w 0x14542ee8203168a 0x34448984be81a3 0x1c9c39087230db6 0x22e0d8808a81a3)))) (q (q (q (w 0x9d42a086a3108d 0x109433e870b02ee 0x144c04584bf083a 0x1c8428a8611008a) (w 0x1c9c06881310dda 0x1f1439187210142 0x2600480570a46 0x1cba022c7930cdd)) (q (w 0x1c8437687291602 0x22e14485f280af 0x1c72050c343074d 0x1e1437f40d18e1e) (w 0x1a1206ec94d0486 0x1c7c4f180e70ba6 0x1974045872f01ba 0x1a7c24980d10e52))) (q (q (w 0x8dc29187c50e3a 0x145431187b30406 0x1ca2068c7250302 0x37638e87230e1e) (w 0x1c8406e81c10e91 0x24249872301a2 0x1a2457e847681a3 0xc2c2a182670912)) (q (w 0x20a410184970aaa 0x2406e410f8a2e 0x2b3c0e98542825b 0x22e5b5808b090a) (w 0x12243438af9097d 0x1cb4234883d0a86 0x1f1439785171052 0xa0c28441518a46))))))) (q (q (q (q (q (q (w 0x150c2a98b0b059a 0x163c2608a59090a 0x20a4096808b02a2 0x1c8c38e82030a2e) (w 0x2426c80d1092e 0x1694053800c81a3 0x21ec28b88290406 0x8c35c40a78a32)) (q (w 0x3b41308265021a 0x184410185a50db6 0xcb437640238a2a 0x21e405e85fd09e2) (w 0x6c40d18721060a 0x97c28c887b0216 0x175434240bd8b4a 0x2f439781b304ce))) (q (q (w 0x1b6c59580230e16 0x148c3e282030b4a 0x8e05385150c46 0x8c396861f14b1) (w 0x4b4391871d014e 0x24068872706ea 0x1ce03983ca8047 0x1a7c4f180cd01ce)) (q (w 0x13640c082a3163a 0x145c34685150c46 0x80415385d2817b 0x37c2428237109a) (w 0x1a7c0c081c30192 0x145c34685150c46 0x37e3e9808c81a3 0x1c7434280d10e3e)))) (q (q (q (w 0x1f141fe82d70e4a 0x18ac49840d18a46 0x12c431e89f3038a 0x3241618485093e) (w 0x1a3406880bd0e3e 0x1c74063872f0a2e 0x31e16b87250302 0x1c2c02988e501a9)) (q (w 0x127c027871f0962 0xbbc242884d163a 0x1c940c0871d0a0a 0x148c338872105ae) (w 0x1f1409885170d1a 0x37406387210a46 0x26640bb404f8e46 0x19f40fa88051352))) (q (q (w 0xd3420e86ed0146 0x144c2b683b10686 0x31e29187c50e3a 0x12ac060810b0b11) (w 0x124432082df0c3a 0x1f140d880c9090a 0x1cbc28a85dd0a46 0x1a1c24586408183)) (q (w 0x23457c83290546 0x1f14234856d0762 0x37c38e408d8a46 0xb2409e8b2481a3) (w 0x1c7c046872d01a2 0xff4063872f0182 0x146443d81b10e3a 0x19440e28300811b))))) (q (q (q (q (w 0x264c37640c184ea 0x2b6c21185fd0686 0x13c438580c10e5e 0x1c8418286471056) (w 0x3742918671011a 0x1c7402787270362 0x2600480230e46 0xbdc20c810b00d9)) (q (w 0x41c085812a8047 0x107423986ed0176 0x145c3e288290046 0x1ca439182030a46) (w 0x11c1c38a2880db 0x2c5c31a830706aa 0x1c2c56485a91056 0x15a023c5230ce2))) (q (q (w 0x1f14023815f00be 0x136419380090a46 0x1b439087290e46 0x15e23a86ec808f) (w 0x1ca429187c502ca 0x1c7c3b5872480bf 0x1bfc12184cf029e 0x1ca41ba872d00be)) (q (w 0x202c392405f8406 0x26142a989f50a86 0x107408e82eb12a6 0x5940ad86ed08e6) (w 0x148c3e2872906ea 0x1b600185171052 0x1c2c07680a9046d 0x1454311820302be)))) (q (q (q (w 0x253c40c408d8db6 0x1c9c00682b7011a 0x236001859506ea 0x4dc326810b0059) (w 0x80c036808d0e3e 0x24023872300be 0x57c5c7802c80bf 0x1f14394805f00ae)) (q (w 0x2402387230a46 0x15e21885f0805b 0x15c385815f0b35 0x1b5c016872f0cda) (w 0x2439183c10d56 0x13cc02b402d808e 0xb601680dc808f 0x6c42d288670075))) (q (q (w 0x16a4390403b8406 0x56c3c9806f0e16 0x90c1ae405f82ca 0x1bfc392867b00db) (w 0x2402f82d70e5a 0x27bc57f405f805a 0xa1434687290e4a 0x10841f38517090a)) (q (w 0xb4004805f056a 0xe9a02fc02d009e 0x1be385815f0f26 0x17c004872f0e6e) (w 0x17e39185230f8a 0x13c437f81650b35 0x107414085b50492 0x1cb41e084bf0d56)))))) (q (q (q (q (q (w 0x57c022408d8012 0x1ca439780470e16 0x2341e086d70e4e 0x18ba022c05f0012) (w 0xfda046c57b0292 0xa142d3838913e6 0x11400480a98502 0x11c037402d805a)) (q (w 0x1f1436b87290e5e 0x2401685230782 0xb6391805f0e4e 0x1f32022c49305dd) (w 0x24023c2870502 0x282402b405f805a 0x7d40af870b010e 0x1be1e086d70e5e))) (q (q (w 0x21e37f830d0e59 0x1c8420e80230e39 0x1bfc31d84bf02aa 0x17c03786ed0e5e) (w 0x1c2a011c009005a 0x8c0ad806f8e6e 0x8e004805f0e5e 0x1543a48a030e41)) (q (w 0x8c016805f009e 0x362ca800c8047 0x13e0ad827505f1 0x1c9c28a8611012d) (w 0x1b437f405f8046 0x144c3d8805f02ca 0x1b6392802d0012 0x1f9438584f100ad)))) (q (q (q (w 0x1cbc02f81f502be 0x241e086d700da 0x40c376405f805a 0x17c38e800902ca) (w 0xd0c4d586ec80db 0x90c33781550bbe 0xa243d8806d0dfe 0x17c38e802d0a26)) (q (w 0x1bb40af806e80db 0x1b439783a7069a 0x2438e85230f8a 0x13c3d8405f80be) (w 0x13e01680090a26 0x19f42e18375059d 0xd0c2a0817704de 0x107421287210cde))) (q (q (w 0x19ba036c289097e 0x1bfa037c6ed069a 0x12e0fa81650096 0x24036871d00de) (w 0x1ec4144805f0046 0x13c385802d0a26 0x47c2cb8ad8809f 0x17fc37f80870916)) (q (w 0x19bc385835302b6 0x12fc37684310852 0x1c9c004872d0096 0x21ec027872f092e) (w 0xb4011805f0a32 0x71405088ea8013 0x240c484c10c7a 0x8c02f85230f8a))))) (q (q (q (q (w 0xbec22b4009805a 0x8e10185550f66 0x1bfa004c0090e45 0x1c7a016c7d9027e) (w 0x208c37683df0442 0x2bc37f404b8e4a 0xb438e804b009f 0x1cb439487250966)) (q (w 0x741bb8682805b 0x1c9a025c70b0e42 0x42408d405f814e 0x1be016800880db) (w 0x159c00b81fd0e3d 0x472043c43b0562 0x16ea04bc2f70006 0x25c050ca6b12e2))) (q (q (w 0xac421d808702c6 0x21e39285230cce 0xac439285670141 0x2be0e8862c812f) (w 0x2e3c1ee871f0d7e 0x1c8404b81630177 0x50a043c519010e 0x76c046880b0406)) (q (w 0x1a5405d40978876 0x1c9404b87210a32 0x21c24885171052 0xd3c32586908177) (w 0x25c39080bb0e3a 0x1c9439382b10dda 0x145c41484910e52 0x240378087810e)))) (q (q (q (w 0x1cb441e86ca80df 0x1ca439283c10d8e 0x2ee2ec81f0812f 0x12cc063c9830e3d) (w 0x1c7439487250e5a 0x1e5404b80bb0bb2 0x25e394872f0dc6 0x90c38f83df0dfd)) (q (w 0x1cb441e800f0f4e 0x145c41483c10d8e 0x182c2ab870a801f 0x2b40b488888177) (w 0x2ec07e815d147a 0x28205dc7210e5e 0x3462ab870b02c2 0x3c05d871d018e))) (q (q (w 0x12cc3ca80970e42 0x1c94397872d0dc6 0x1bc004800f8e52 0x202c41e8834812f) (w 0x145c41480c78e4a 0x794121802681ab 0x28f437686ff026e 0x25bc20e84351542)) (q (w 0xd0c4ae870b0be2 0x19b4259842f1586 0x1c94397872d0e4e 0x1aac29185eb0e52) (w 0x35406483c10dae 0x57402740d58922 0x1c9c390809d0e16 0x1ca4392872f0e5a)))))))) (q (q (q (q (q (q (q (w 0x14542ee85230ce2 0x13e06a83c10dae 0x2b406283ef0cfd 0x276c1a784830dda) (w 0x1c7425986b30686 0x1ca4392872d0e4e 0x2404b804f809e 0xf740f8409780de)) (q (w 0x1c8400e855681ab 0x1c2c13480d501bb 0x67405040d58d2a 0x2cbc05040df8e4a) (w 0x1cbc39285370e16 0x1c7a081c0df0e42 0x1c8408180d1017a 0x19c406a871d01be))) (q (q (w 0x14542ee872f1182 0x1ca439283c10dae 0x1c2c13480dc81a3 0x107445c819681bb) (w 0x1c2c04e85f10e42 0x107416540df8d2a 0x284597807d033a 0x1cbc336872701be)) (q (w 0xb7c1c0841480fb 0x16fc47385470216 0x145c414880b0406 0x286393851910f6) (w 0x37e0018ba50239 0x44438f83811396 0x1c8420e80a10192 0x1c2c04e82690be2)))) (q (q (q (w 0x1c9c336807d02c6 0x124439487250e5e 0x177429186710cce 0x3441e086d70a2a) (w 0x24037809700fb 0xcfc0ee802080df 0x1c941b38141167a 0x11e02383ac8043)) (q (w 0x70424981390399 0x14142898021008e 0x90c0c082348043 0xd9c37f86c503d6) (w 0x188c39687250fb2 0x25c409940478a2a 0x1c7c33f830502ce 0x1c7439285c7075a))) (q (q (w 0x360068726812f 0x2e3c20580651089 0x340648721060a 0x58c37f867f0486) (w 0x11c38e809702d2 0x145432b86710c46 0x1244392872d0a46 0x36004806f0042)) (q (w 0x120c49581ed08b5 0x11e1b380ab127e 0x58c38583fb0175 0x240eb8721008e) (w 0x1cb4397872500de 0x277438f4065801a 0xd0c1b98af7015a 0x25c42dd81dd165a))))) (q (q (q (q (w 0x195c38e87250f02 0x155c39040978a46 0x1c2c12180230bb2 0x5a40b186ff0cfe) (w 0x188c3638829012e 0x1c7428a83c10a2e 0x1c94397872d00ca 0x8e006806f0012)) (q (w 0x177a032c20501b1 0x32436989030962 0x1c2c121809d0e42 0x1940b481630dfe) (w 0x19c4396849106ce 0x1774393872f0a46 0x31c1e086d70a2a 0x19fa050c5171052))) (q (q (w 0x5c2055c2b30192 0x1c2c3f5867f00a6 0x1c740558721013a 0x1b5c41480c70142) (w 0xf0428b86710bba 0x1cbc39385230a2a 0x8c029c4910e4a 0x36006806f0012)) (q (w 0x2c6c51088890159 0x75c06e40238746 0xa2401181630e5e 0x4dc3e980728143) (w 0x1a341ee80738e3e 0x1c7428a85170c46 0x1c9401181690142 0x32403940a18512)))) (q (q (q (w 0x1c840c3871d00be 0x1b5c346870b013a 0x58c33886230bba 0x14541e0851702d2) (w 0x1cbc39380230a46 0x28424882890e4a 0x24037800d0047 0x1c7c26786fe801b)) (q (w 0x80c39680170b46 0x4dc121808e80df 0x1f6406d86ff0e3e 0xa42a7407385ae) (w 0xb5c1cd80c505aa 0xa41f480fc8053 0x1cb4037872100e6 0x36c0ca402985ae))) (q (q (w 0x10f40c9870a80df 0x1bfc454819f083a 0x24bc450871f099e 0x80c03785450702) (w 0x43c390406f85ae 0xa4397883d00de 0xa616b84d90e5a 0x80c26780170e3d)) (q (w 0x5e0b486ff05ae 0x10cc09a84bd08ad 0x1b1c36b88290432 0x145c28c819303fe) (w 0x5c397883d0782 0x1c2c16b82030e52 0x5a437f824302c6 0x18fa00bc72d0052)))))) (q (q (q (q (q (w 0x90c38f813700ba 0x9202ec72d0dfe 0x188c13080e11656 0x276c53589710bce) (w 0x148c28a801d0986 0x2e3c02e80db0e3a 0x1c2c12180170e42 0x58c0b589b70dfe)) (q (w 0xb5c101802902d2 0x1ca4006800908d6 0x271c0a340178e5a 0x11dc091871f026e) (w 0x1cbc22186ff0486 0x76291866700da 0x9653589711711 0x176084843b0c62))) (q (q (w 0x34c1e3836f023d 0x1c7c09b86ff099e 0x5437680c51152 0x7438e805d0e5e) (w 0x199c393872d0e52 0x7628a86110a46 0x3f41ea81210735 0x182c07e405d8fb2)) (q (w 0x1cbc04e870b02ba 0x1b8443c405d80ba 0xb2c5c7841d0996 0x1c7428c887b11ae) (w 0x1b5c00e872100ba 0x19c428a85dd0782 0x1be39687270a46 0x1c7403784dd0e5d)))) (q (q (q (w 0x1ca400e872100ba 0x148c33887270e5a 0xf0436b85150bba 0x47200ec51910f6) (w 0x1be001843b0296 0x6c45358063037d 0x17c409b8435004e 0x19b4134855d0246)) (q (w 0x154c037872f107a 0x17ac2928727023e 0x5ac1e086d70a46 0x58c385846b136e) (w 0x740b486ff0486 0x145430880250e5a 0x2512013c01d02d6 0xf6c45087d7062a))) (q (q (w 0x47c07e85530902 0x1cbc01286ff0e5a 0x1c2c0138721013a 0x740b4816302d6) (w 0x19c430885dd0dae 0x1c9c29185150782 0x5e0068009002e 0x2632031c0070e3d)) (q (w 0x145c3468181145a 0x1be39280070926 0x28ac0da8b0d1405 0x1a2c36386cb0aa6) (w 0x6045168485093e 0x1cb439484b30006 0xd1c07d40738e4a 0x6ec0c089830b7a))))) (q (q (q (q (w 0x15c403388f90942 0x1654039871d0fa6 0x1ca4259806309b2 0x1bc1fe87250e5a) (w 0x1cba033c0090e46 0x1f0c1454035806a 0x123c41581dd0e16 0x13ac30184f105be)) (q (w 0xcc450c8485036a 0x28ac0c0844b131a 0x1a343ff82390aa6 0x14640a786b50d56) (w 0x19c39083c10a2e 0x1ca425980350b2a 0x1cb43928007029a 0x402033c0090e46))) (q (q (w 0x21dc42d817700e2 0x144c28286fd11fe 0x73a037c7230012 0x195c05c838501ce) (w 0x3e42a286390d3e 0x20f4516871d0a46 0x136439284930406 0x1cbc1fe851d0e5a)) (q (w 0x13c42e88b0480e7 0x21340be84ed0552 0x12140d481b7035e 0x28b430685bb13c6) (w 0x188c1e086d70302 0xbdc28b868d0a2a 0xc25381ad00f2 0x1cc397872d0e4a)))) (q (q (q (w 0x18c391806700de 0x332047c009000e 0x2e40738b1d0d3e 0x23c38e89cb0c72) (w 0x1c9428b86630d1a 0x19c037807309b2 0x1be00480630e46 0x10dc0e2801910b5)) (q (w 0x1142d788770182 0x1c8c03385050dfa 0x20f43d340198012 0x17d45258330808b) (w 0x24452381570962 0x26404a81d880e7 0x1cc25882be811f 0x60404786ed1352))) (q (q (w 0x28441a180450aae 0x1a3441480190e5e 0x145428b80f50c22 0x19c037872101fa) (w 0x2403180070e5a 0x6626c87250e46 0x3dc033c9fb0dfd 0x1c940c080070dd2)) (q (w 0xb4c4f7833080df 0xf9c210809b090a 0x1c940c0806f00e7 0x6400485150c46) (w 0x2bec01b406f8e52 0x278c25b84b50ba6 0x6044c180830f66 0x252449680f10082))))))) (q (q (q (q (q (q (w 0x1c743e985711722 0x1c9400384930ad2 0xf0436b86770b02 0x1a3433185150c46) (w 0x1c8c29186570a2e 0xde397872900c6 0x2afc3cf83b51605 0x231c03c85bb14d6)) (q (w 0x1214426829b10a6 0xdc05e871d145a 0x145c346872500de 0xde00c800900c6) (w 0x2e3c3e1807b0b65 0x18c3d380af0aa6 0x1be2ca87210e46 0x20a428c818100e6))) (q (q (w 0xd6425040738a2e 0x9140ab84b703ce 0x2d4c00086290bee 0x6043d9823701ce) (w 0x118408a81130ab6 0x80c1c583ab0f4e 0x2892000c12500c6 0x11ba04ac0070f3e)) (q (w 0x2561f580950f26 0x27c42b084fb08f9 0xa841c1806b03f6 0x118411b823506a2) (w 0x25437f89d1125a 0x40c080bd0e3a 0x1cc397891301ba 0x1c9439480370e42)))) (q (q (q (w 0x1b5c35586770b02 0x198c28a86230782 0x1c8c28b88290d1a 0x600c800900c6) (w 0x124c07b865d00cd 0x40c085150c46 0xde39280090032 0xdc05e81c90e39)) (q (w 0x24000872500c6 0x55c047846e806f 0x45407385c90bea 0x80c1d580f7046e) (w 0x278c30883c10cee 0x145431187250302 0x37409289130e42 0xa243978723006e))) (q (q (w 0x2403180190002 0x7cc11c88be80cf 0x27445b7823503ea 0x2f438e805513f6) (w 0x60401b80dd00ce 0x188c00082890e5e 0x18c0a680190a2a 0x639287230012)) (q (w 0xf44a9840d0605 0x20ec499834106ae 0x77c03c829b0552 0x1ae44c6880913c6) (w 0x154c0c08b59103a 0x53c3658241047a 0x1c39484b3006a 0x124439387250e46))))) (q (q (q (q (w 0x188c30883c10d8e 0x18c28b868d0a2a 0x6639680010012 0x1bb408e802b0b95) (w 0x1e404982df0d5a 0x3cc35c84e10dfe 0x13c40c081b1103a 0x1c0a680030d52)) (q (w 0x188c30887270e4a 0x18c28c887b0a2a 0x144c33e8177038a 0x105c0658ab68057) (w 0xac4e583810676 0x145c33184910dfa 0x400c805f0e5a 0x19d2015c00900c6))) (q (q (w 0xbfc376836b0da6 0x207435c80790126 0x1c9c39280070302 0x2400085150c22) (w 0x11fa01ac02b0032 0x174c0dd826715f6 0x215c25c84bb1076 0x6c440e89830d3e)) (q (w 0x272c3c780b901ce 0xac39780350e3a 0xf0436b87270e4a 0x198c28a85dd0c22) (w 0x1cb400085170d1a 0xae00480630e46 0x291c05880131101 0x24c376836b0276)))) (q (q (q (w 0x207435c81dd00f2 0x1c94003814d0302 0x428a86110e4e 0x4e01580190012) (w 0xa941a480810719 0xb841a2864b043e 0x1c84009871d0fa6 0x1c9c39287230056)) (q (w 0x145c33183c10cee 0x2403185230cae 0x97c05a40138002 0x1844018868104b6) (w 0x198c28a85dd0c46 0x1c9c05381b10a2e 0xae14a808c8033 0x97c020800b034d))) (q (q (w 0x244c279888f09c2 0x78c00c802b0e5e 0x29c35c89e314d6 0xc9c0c081b1103a) (w 0x1c9c3928723029a 0x18441e086d70922 0x146443d85150c46 0x4c00480630002)) (q (w 0x97c067400b8e52 0x7740ef81e10516 0x93c0d8881d0106 0x252449680410dfe) (w 0x2c38e87d31722 0x1c94391814d0e52 0x14542ee86110e4e 0x148c32b85170cc6)))))) (q (q (q (q (q (w 0x4c000800900c6 0x25b44b9833c8017 0xbfc1b587e50032 0x77404980790dda) (w 0x5340c0881d0d72 0x1c9c3928723000e 0x2400085150c22 0x66009800b0512)) (q (w 0x7742588b510515 0x1bfc127881d1306 0x6438e87d3125a 0x1a34009800b0512) (w 0x145428b86110cc6 0x53439280010e4e 0x1e62000c00900c6 0x1562005ca2d00c2))) (q (q (w 0x55c28d85f903be 0x20a42ca81250f86 0x4a42cf40138a2e 0x78c28d4019825e) (w 0x6438587c30026 0xcc005871d0f16 0x188c4148b2b00de 0x145428b8519099e)) (q (w 0xb5c10184d9092e 0x2403187230002 0x1bf410440138b2a 0x4c394850500e2) (w 0x416b80090a1a 0x99c12b40138e5a 0x20a411e802f0356 0x145c23b86230bba)))) (q (q (q (w 0x1cbc41e82030a2a 0x136424b872d0026 0x16ca009c00105ae 0x1f0c502803915be) (w 0x27ec1e181990b2a 0x20a403786e90066 0x1c0a685170a32 0x3ac4f3401985ae)) (q (w 0x2ca005c00b05ee 0xa740bd80b70476 0x274449680f70db2 0x1aac101814d0dfe) (w 0x145c33185150c46 0x18c1e0867701e2 0x27ec2228068805f 0x2c38e8571005e))) (q (q (w 0x145c4148203000e 0x27ea005c72905ae 0x95c0d484ed05e2 0x10c42f8826909e2) (w 0xbe391870b0332 0x12c40fb857d0b25 0x29ac12784a10516 0x1ca400583c30f26)) (q (w 0x30c3558723029a 0x1b5c28a85dd005e 0x163c101872f0782 0x4c16b80090032) (w 0x8e436c400b8002 0x13040c889d1038e 0x1c01780c30016 0x642c7872f0406))))) (q (q (q (q (w 0x17741e086d70026 0x18c00082d70a2a 0x454103400b8012 0x1c8423283ab01ca) (w 0x18c28b88290016 0x6439784d9092e 0x2400082d70026 0x77401f87a88017)) (q (w 0x8e42f6828b022e 0x186423b85fb071e 0x1cbc41e81b3075e 0x1b5c0d883fd0346) (w 0x20a428a86110782 0x1cb428c887b0a2e 0x1c2c2d2825f0216 0x1c8403780448027))) (q (q (w 0x169459581270026 0x1c9c0a682030db6 0x20a428a86230a32 0x4e031872d0a2e) (w 0x8b419d8381087d 0x154c56c8511090a 0x4642d984f10d02 0x68c03d88ff0216)) (q (w 0x1c9c0d880070f86 0x1c8c396851910f6 0x1654004800b0026 0x1a0409385a48033) (w 0x21407784ca805f 0x4bc09480108063 0x1bf433e81768023 0xd0c2b885410a26)))) (q (q (q (w 0xbc01880110ece 0x53400c870b10b6 0x1cb439387230002 0x46004800b0026) (w 0x99c08281f90b49 0x16742b781bc8033 0x122c56c84e30086 0x173c2fb85ff02ae)) (q (w 0x16942678b2b0bf6 0x146443d86230d02 0x18c28a85dd10ae 0x2b4c4d440318362) (w 0x177c36e84b10732 0xd60fa828b0472 0x35c32084850b05 0xde20c814505be))) (q (q (w 0x8e456c85990a21 0x7142c1828b090a 0x1cbc396851910f6 0x35c5288074807b) (w 0x42c265803d02ea 0x1d9a01bc1b1006e 0xdc20e89e7014a 0xc40fc80350786)) (q (w 0x1c0a681250186 0x1ca42bc83fd0e46 0x1b5c39780190f56 0x1c9c39684970026) (w 0x146443d83c10d56 0x7d450487668063 0x1c2c42d84310be2 0x643d587290062))))))))) (q (q (q (q (q (q (w 0x1c8c24b80110e5e 0xf0436b86ab0e4e 0x4c396851910f6 0x4600080090016) (w 0x12c44c48a9b0515 0x121438e82df0472 0x191c2708511089e 0x16cc278855315b2)) (q (w 0x1f0c03d86a30b6a 0xf0436381b1029a 0x1654391851910f6 0xb2c48a83c88063) (w 0x97c0ac82df0ece 0x20ac212802f08ce 0x1c2c5c7869d02a6 0x145430887270362))) (q (q (w 0x21ec3ff85170cc6 0x1c8403187230a32 0x1eac133888e805f 0x12c411c85de806b) (w 0xde0fa89a90516 0xdc37680990111 0xd439485790186 0x1cbc4898a110686)) (q (w 0x44390802f0062 0x125c0a6872d0026 0x1aac39387230002 0x145430883c10dae) (w 0x24005851910f6 0x4e019803a8023 0x164447f83f30331 0xac2428ad909e2)))) (q (q (q (w 0x21ec39382890026 0x242a009c0090a32 0x163c042801f0962 0x121416486ab0db6) (w 0x4f428c887b15b2 0x38c11a402f8782 0x17540ab817b047e 0x6434386890bf2)) (q (w 0x1134048802f0916 0x2b6402b84850592 0x4c397813d10ae 0x6c43918497029a) (w 0xf0436b86ab0e4e 0x21ec28a85dd0c46 0x24031800b0a32 0x1462009c0010022))) (q (q (w 0x6628b882900de 0x162c03d825f0d39 0x121456c84f1098e 0x1c8c14480190056) (w 0x146443d87270362 0x1c8400880090016 0x24b437f40198026 0xce4145829b049e)) (q (w 0x1acc327834303ba 0x113401c801f0962 0x121438e82df0592 0x2b6432384e104be) (w 0x1cbc489813d08fe 0x4400987210032 0x1aac36b866310f6 0x6c41e085170a32))))) (q (q (q (q (w 0x534391800b0e4e 0x6000800900c6 0xb5c17b80db0dcd 0x2a2004c0010876) (w 0x34c156400b8076 0x22842a0871f02ee 0x5c396851302da 0x1c9c08e82eb0016)) (q (w 0x2403681630dfe 0x34000843b147a 0x287c09040038006 0x417b80e90036) (w 0xfb444a80de8013 0x2400080270d2a 0x20f408f872c8017 0x4dc02440118312))) (q (q (w 0x4409188270e3e 0x225433385dd0e16 0x148c28a81630dfe 0x2c10282b3158e) (w 0x4004872f0e4e 0xe00680030017 0x19c40258451131d 0x1a5406e40118a46)) (q (w 0x154c008872f008a 0x36c38f87a70716 0x1428b88290e42 0x16001800d0002) (w 0xf7438f813708c9 0x90c04f80fc8023 0x1bfc1ba80110e5a 0xa041a5872c8023)))) (q (q (q (w 0xaac13f84830152 0x463ec86ff0022 0xf0421386d70be1 0x5c33686950e16) (w 0xc39080110e5e 0x4e000800d000a 0x1b5c33885dd0139 0xf0429185150e16)) (q (w 0x44397801302e6 0x1400187270e42 0xb2001c001001a 0x42b389570052) (w 0x3a002c003029a 0x3540f88725008e 0xc003814d0002 0x1c2a008c0050e5e))) (q (q (w 0x1c8429b80450d2a 0x20a40088009150a 0x145c36b86710bba 0x1cbc1e085230a2a) (w 0xc0318001000a 0x255c00e400589b2 0x13a004c0010ace 0x24000806500fa)) (q (w 0x1c2c34a872c8023 0x2c390809d00ba 0x1c9c004872f0022 0x19c41e086d7029a) (w 0x1428a85dd0a46 0xb2001c0030002 0xa2002c0010042 0x260008017029a)))))) (q (q (q (q (q (w 0x80c28b88290116 0x25a002c00505ae 0x4006800f029a 0xacc18686fe8017) (w 0xb5c004810f0e42 0x1cb4002872f0016 0x1626c80030002 0x78c1a7807f00b5)) (q (w 0xac439480870dda 0xc38e80010512 0x2600285150c22 0x16a005c02300f9) (w 0x1bb403f8a6b069e 0x14543088001033a 0xf7402c400f8e52 0x1c741f8800f0e42))) (q (q (w 0xb5c29186670006 0x1400080090016 0x14004800b0f7a 0xb400040058002) (w 0xccc41189708013 0x1c943e983050cfe 0x2400083ad0e3a 0x1429186570006)) (q (w 0x340318007029a 0x14029804e800f 0x72003c0070002 0x140008017029a) (w 0x1ae40d083328013 0xc1446281b1144e 0x195c1d687810e42 0x21ec28a86110a46)))) (q (q (q (w 0x2400380010a32 0xc38e80050e4e 0x2aec07f81368017 0xa1c11982fc801b) (w 0x10ec00680a30502 0x1428a86230006 0x1bfc12180070012 0x1cb4000800b02d2)) (q (w 0xa041ea8076801b 0x345c780fd0db6 0x1cb4005816302d2 0x1c00080050e4e) (w 0x2b405f400b8012 0x2c0008009158e 0x28a006c007000a 0x1eca007c9d308ee))) (q (q (w 0xfe2008c62301da 0xcac413810b00a2 0x3c0b1870b0022 0x1cb439786ff0486) (w 0x225428a85dd0e4e 0x40048003158e 0x3400380050016 0x3f40b8870a801f)) (q (w 0x1cbc0268721013a 0xf0436b87270e5a 0x14542ee85230ce2 0x24563800d001e) (w 0x2c0038001000a 0x143198024800f 0x1c00082b10006 0x2e00a86ec8013))))) (q (q (w 0x2cbc005400d833a 0x1c84182853f0e16 0x19b43948727001a 0x14001871d0e5e) (w 0xe00380010012 0x13040e5863d02ed 0x8c1448579030a 0x1c00080050006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h61 h95 h96 h97 h108 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u23 := (R (R (R Z3963 u15 15) u79 79) u87 87)
  have u27 := (R (R (R Z3964 u15 15) u79 79) u91 91)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2259379 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u29 (R u27 Z1247 27) 29),Z2283,Z3495⟩,⟨(R u23 Z316 23),(R u96 (R u95 Z1635 95) 96),(R u108 Z2479 108),Z3763⟩,⟨(R u108 Z600 108),(R Z1901 u97 97),(R Z2778 u50 50),Z3928⟩,⟨(R u27 (R u23 Z935 23) 27),Z2064,Z3071,(R u27 (R u23 Z935 23) 27)⟩⟩,⟨⟨Z139,(R u82 Z1329 82),Z2331,Z3578⟩,⟨Z385,Z1754,(R (R Z2619 u55 55) u59 59),Z3810⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1949 98),Z2875,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u82 Z1009 82),Z2109,(R Z3199 u61 61),(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u27 Z1403 27),Z2362,Z3635⟩,⟨(R u65 Z437 65),(R Z1794 u97 97),Z2678,Z3848⟩,⟨Z718,(R (R Z2010 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z4114⟩,⟨(R u82 Z1103 82),Z2170,(R u63 Z3267 63),(R u82 Z1103 82)⟩⟩,⟨⟨Z249,(R u29 Z1506 29),(R u63 Z2388 63),Z3718⟩,⟨(R u27 Z515 27),Z1866,(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨Z818,Z2042,(R Z2989 u50 50),Z4158⟩,⟨(R u23 Z1189 23),(R u108 Z2257 108),Z3384,(R u23 Z1189 23)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z1283 u81 81) u91 91) u93 93),(R Z2300 u61 61),Z3538⟩,⟨Z333,(R u96 Z1643 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3774⟩,⟨Z612,(R u34 Z1910 34),Z2783,Z3938⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),Z2074,(R (R Z3094 u44 44) u59 59),(R (R (R Z969 u81 81) u87 87) u91 91)⟩⟩,⟨⟨Z159,Z1337,Z2341,Z3586⟩,⟨Z400,Z1766,(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨Z675,Z1959,(R Z2884 u55 55),(R (R Z3977 u15 15) u79 79)⟩,⟨Z1023,(R u34 Z2122 34),Z3221,Z1023⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1433 96),Z2367,Z3644⟩,⟨(R u65 Z446 65),(R u34 Z1800 34),Z2682,Z3859⟩,⟨Z722,Z2016,Z2946,Z4129⟩,⟨(R u82 Z1114 82),(R (R Z2195 u44 44) u59 59),Z3317,(R u82 Z1114 82)⟩⟩,⟨⟨Z281,(R u29 Z1510 29),(R u63 Z2399 63),Z3724⟩,⟨Z542,(R Z1877 u33 33),(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨(R u96 Z822 96),Z2046,Z2995,Z4163⟩,⟨(R Z1208 u32 32),(R u108 Z2262 108),Z3410,(R Z1208 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1293 18),Z2320,Z3543⟩,⟨Z353,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3791⟩,⟨(R u29 Z628 29),(R u98 Z1932 98),Z2793,Z3952⟩,⟨(R u18 Z981 18),Z2083,(R u108 Z3117 108),(R u18 Z981 18)⟩⟩,⟨⟨Z185,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2345,Z3594⟩,⟨Z404,Z1779,Z2647,Z3829⟩,⟨Z690,(R Z1983 u55 55),(R (R Z2907 u119 119) u128 128),Z4104⟩,⟨(R u29 (R u23 Z1038 23) 29),(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128),(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨(R u65 Z231 65),(R u29 Z1453 29),Z2371,Z3670⟩,⟨Z460,(R u98 Z1828 98),(R Z2694 u114 114),Z3864⟩,⟨Z790,Z2025,(R (R Z2964 u123 123) u125 125),Z4136⟩,⟨(R u23 Z1135 23),(R u108 Z2205 108),Z3325,(R u23 Z1135 23)⟩⟩,⟨⟨Z289,(R u96 Z1540 96),(R Z2457 u44 44),Z3739⟩,⟨(R (R Z563 u79 79) u91 91),Z1886,Z2753,Z3908⟩,⟨(R u82 Z906 82),Z2053,Z3003,(R u82 Z906 82)⟩,⟨(R u96 Z1226 96),(R u108 Z2268 108),Z3456,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1311,(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨Z373,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2598,Z3805⟩,⟨Z651,(R u98 Z1942 98),(R Z2804 u114 114),Z3959⟩,⟨(R u82 Z998 82),Z2096,Z3195,(R u82 Z998 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1394,Z2357,Z3613⟩,⟨(R u1 Z421 1),Z1790,Z2655,Z3833⟩,⟨Z703,(R (R Z2005 u111 111) u119 119),(R Z2911 u128 128),Z4110⟩,⟨(R u18 Z1087 18),(R u108 (R u98 Z2158 98) 108),(R u63 Z3235 63),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2377,Z3688⟩,⟨Z498,(R u108 (R u98 Z1839 98) 108),Z2700,Z3874⟩,⟨Z814,Z2031,Z2969,Z4153⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u108 Z2253 108),Z3335,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1546,(R Z2461 u44 44),Z3759⟩,⟨(R Z588 u44 44),Z1893,Z2767,Z3916⟩,⟨Z917,Z2057,(R Z3013 u114 114),Z917⟩,⟨Z1235,(R u108 Z2273 108),Z3473,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u29 (R u27 Z1248 27) 29),Z2285,Z3496⟩,⟨(R u23 Z319 23),(R u96 (R u95 Z1637 95) 96),(R (R Z2485 u111 111) u128 128),Z3764⟩,⟨(R u108 Z606 108),(R Z1903 u97 97),(R Z2779 u50 50),Z3930⟩,⟨Z953,Z2065,Z3089,Z953⟩⟩,⟨⟨Z141,(R u82 Z1331 82),Z2332,Z3579⟩,⟨Z387,Z1763,(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1950 98),(R Z2880 u55 55),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u82 Z1011 82),(R Z2112 u97 97),(R Z3200 u61 61),(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u27 Z1404 27),Z2363,Z3637⟩,⟨(R u65 Z440 65),(R Z1795 u97 97),Z2679,Z3849⟩,⟨Z719,Z2011,(R (R Z2934 u59 59) u61 61),Z4124⟩,⟨(R u82 Z1107 82),Z2183,(R u63 Z3269 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z261,(R u29 Z1507 29),(R u63 Z2390 63),Z3719⟩,⟨(R u27 Z522 27),Z1872,(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨(R u96 Z819 96),Z2043,(R Z2991 u50 50),Z4160⟩,⟨(R u23 Z1192 23),(R u108 Z2258 108),Z3385,(R u23 Z1192 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1287 u81 81) u91 91) u93 93),(R Z2302 u61 61),Z3539⟩,⟨(R (R Z347 u79 79) u87 87),(R (R u96 Z1658 96) u128 128),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3784⟩,⟨Z618,(R u34 Z1911 34),Z2787,(R (R Z3940 u15 15) u79 79)⟩,⟨Z970,Z2076,(R (R Z3096 u44 44) u59 59),Z970⟩⟩,⟨⟨Z172,(R u27 Z1343 27),Z2342,Z3589⟩,⟨Z401,(R Z1768 u33 33),(R Z2643 u119 119),Z3826⟩,⟨Z678,Z1969,Z2898,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u29 (R u23 Z1025 23) 29),(R u34 Z2125 34),Z3222,(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1437 96),Z2368,Z3661⟩,⟨(R u65 Z449 65),(R u34 Z1802 34),Z2690,Z3860⟩,⟨Z723,Z2019,(R (R Z2959 u123 123) u125 125),Z4131⟩,⟨(R u82 Z1115 82),(R Z2196 u59 59),Z3318,(R u82 Z1115 82)⟩⟩,⟨⟨Z282,(R Z1526 u32 32),Z2435,Z3733⟩,⟨Z547,Z1880,(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨(R u96 Z823 96),Z2047,Z2997,Z4164⟩,⟨(R u96 Z1222 96),(R u108 Z2265 108),Z3437,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3546⟩,⟨Z361,(R u98 Z1735 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3792⟩,⟨(R u29 Z637 29),(R u98 Z1936 98),Z2794,Z3955⟩,⟨(R u18 Z983 18),(R Z2089 u33 33),(R (R Z3119 u123 123) u128 128),(R u18 Z983 18)⟩⟩,⟨⟨Z186,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2348,Z3595⟩,⟨Z405,Z1780,Z2652,Z3830⟩,⟨Z694,(R Z1984 u55 55),(R Z2908 u119 119),Z4105⟩,⟨Z1059,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128),Z1059⟩⟩,⟨⟨(R u65 Z232 65),(R u29 Z1455 29),Z2374,Z3680⟩,⟨Z471,(R u98 Z1829 98),(R Z2696 u114 114),Z3866⟩,⟨Z792,Z2026,Z2965,Z4137⟩,⟨(R u23 Z1141 23),(R (R Z2222 u111 111) u123 123),Z3327,(R u23 Z1141 23)⟩⟩,⟨⟨Z293,(R u96 Z1541 96),(R Z2458 u44 44),Z3741⟩,⟨(R (R Z564 u79 79) u91 91),Z1887,Z2755,Z3909⟩,⟨(R u82 Z907 82),Z2054,Z3004,(R u82 Z907 82)⟩,⟨Z1227,(R u108 Z2269 108),Z3458,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3574⟩,⟨Z376,Z1746,Z2604,Z3806⟩,⟨Z653,(R u98 Z1943 98),(R Z2805 u114 114),Z3960⟩,⟨(R u82 Z999 82),Z2102,Z3196,(R u82 Z999 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u27 Z1397 27),Z2358,Z3620⟩,⟨(R u1 Z423 1),Z1791,Z2656,Z3835⟩,⟨Z705,(R Z2006 u111 111),Z2912,Z4111⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2380,Z3697⟩,⟨(R Z509 u66 66),(R u108 (R u98 Z1840 98) 108),Z2710,Z3875⟩,⟨(R u96 Z815 96),Z2039,Z2972,Z4154⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u108 Z2254 108),Z3337,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u23 Z306 23),(R Z1551 u93 93),(R u108 Z2472 108),Z3760⟩,⟨(R Z590 u44 44),Z1894,Z2768,Z3917⟩,⟨(R u27 (R u23 Z922 23) 27),Z2059,(R Z3015 u114 114),(R u27 (R u23 Z922 23) 27)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R u108 Z2275 108),Z3488,(R u29 (R u27 Z1236 27) 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1271,(R Z2297 u61 61),Z3531⟩,⟨(R Z322 u15 15),(R u96 (R u95 Z1638 95) 96),Z2488,Z3765⟩,⟨(R u108 Z607 108),Z1905,Z2781,Z3935⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),Z2067,(R (R Z3092 u44 44) u59 59),(R (R (R Z964 u81 81) u87 87) u91 91)⟩⟩,⟨⟨Z146,(R u82 Z1332 82),Z2333,Z3582⟩,⟨Z391,Z1764,Z2623,Z3816⟩,⟨Z671,Z1955,(R Z2881 u55 55),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z1012 82),(R Z2114 u97 97),(R Z3201 u61 61),(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1420 u32 32),Z2364,Z3639⟩,⟨(R u65 Z441 65),(R Z1796 u97 97),Z2680,Z3854⟩,⟨Z720,Z2013,(R (R Z2935 u59 59) u61 61),Z4127⟩,⟨(R u82 Z1108 82),(R (R Z2191 u44 44) u59 59),(R u63 Z3270 63),(R u82 Z1108 82)⟩⟩,⟨⟨Z275,(R u29 Z1508 29),(R u63 Z2394 63),Z3721⟩,⟨(R u27 Z528 27),(R Z1874 u33 33),Z2732,Z3883⟩,⟨(R u96 Z820 96),Z2044,Z2992,Z4161⟩,⟨Z1198,(R u108 Z2259 108),Z3392,Z1198⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1288,Z2307,Z3540⟩,⟨(R (R Z350 u79 79) u87 87),(R u34 Z1719 34),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3787⟩,⟨(R u29 Z624 29),(R u34 Z1916 34),Z2788,Z3949⟩,⟨(R u18 Z971 18),Z2077,(R u108 Z3111 108),(R u18 Z971 18)⟩⟩,⟨⟨Z175,(R u27 Z1344 27),Z2343,Z3591⟩,⟨Z402,Z1777,(R (R Z2645 u119 119) u123 123),Z3827⟩,⟨Z681,(R Z1979 u55 55),Z2904,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u29 Z1032 29),(R u108 (R u98 Z2145 98) 108),Z3223,(R u29 Z1032 29)⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1438 96),Z2369,Z3665⟩,⟨(R u65 Z450 65),(R u98 Z1826 98),Z2691,Z3861⟩,⟨Z777,Z2020,(R (R Z2960 u123 123) u125 125),Z4132⟩,⟨(R u82 Z1120 82),(R u108 Z2198 108),Z3319,(R u82 Z1120 82)⟩⟩,⟨⟨Z287,(R u96 Z1538 96),Z2450,Z3735⟩,⟨(R (R Z559 u79 79) u91 91),Z1881,(R (R Z2750 u119 119) u125 125),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z825 u79 79),Z2051,Z2998,Z4167⟩,⟨(R u96 Z1223 96),(R u108 Z2266 108),Z3445,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1303 18),(R Z2324 u111 111),Z3550⟩,⟨Z362,(R u98 Z1736 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3801⟩,⟨(R u29 Z638 29),(R u98 Z1937 98),Z2795,Z3956⟩,⟨(R u18 Z985 18),Z2091,Z3177,(R u18 Z985 18)⟩⟩,⟨⟨Z187,(R (R (R u27 Z1366 27) u31 31) u59 59),Z2349,Z3596⟩,⟨Z406,Z1782,Z2653,Z3831⟩,⟨Z695,Z1985,(R (R Z2909 u119 119) u128 128),Z4108⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),(R u108 (R u98 Z2154 98) 108),(R (R Z3227 u125 125) u128 128),(R (R (R Z1070 u81 81) u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z233 65),(R u29 Z1464 29),Z2375,Z3684⟩,⟨Z486,(R u108 (R u98 Z1836 98) 108),(R Z2697 u114 114),Z3868⟩,⟨Z795,Z2028,Z2966,Z4139⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u108 Z2250 108),Z3328,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1542 96),Z2459,Z3756⟩,⟨Z565,Z1888,Z2756,Z3913⟩,⟨(R u82 Z910 82),Z2055,Z3010,(R u82 Z910 82)⟩,⟨(R u96 Z1228 96),(R u108 Z2270 108),Z3469,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1319 82),Z2329,Z3575⟩,⟨Z377,Z1751,(R (R Z2615 u55 55) u59 59),Z3808⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1944 98),Z2859,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u82 Z1000 82),Z2103,Z3197,(R u82 Z1000 82)⟩⟩,⟨⟨Z194,(R u27 Z1398 27),Z2359,Z3632⟩,⟨(R u1 Z424 1),Z1792,Z2664,Z3837⟩,⟨Z714,(R (R Z2008 u111 111) u119 119),Z2922,Z4112⟩,⟨(R u18 Z1094 18),(R u98 Z2161 98),(R u63 Z3265 63),(R u18 Z1094 18)⟩⟩,⟨⟨Z244,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2381,Z3706⟩,⟨(R Z510 u66 66),(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3876⟩,⟨Z816,Z2040,Z2977,Z4156⟩,⟨Z1182,(R u108 Z2255 108),Z3339,Z1182⟩⟩,⟨⟨Z307,(R u96 (R u95 Z1633 95) 96),(R u108 Z2474 108),Z3761⟩,⟨Z594,Z1898,Z2773,Z3918⟩,⟨(R u27 Z926 27),Z2060,(R Z3016 u114 114),(R u27 Z926 27)⟩,⟨(R u29 Z1242 29),Z2276,Z3489,(R u29 Z1242 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1282 u81 81) u91 91) u93 93),(R Z2299 u61 61),Z3536⟩,⟨Z330,(R u96 (R u95 Z1640 95) 96),Z2499,Z3773⟩,⟨(R u108 Z611 108),(R u34 Z1906 34),Z2782,Z3936⟩,⟨(R (R (R Z965 u81 81) u87 87) u91 91),Z2070,(R Z3093 u59 59),(R (R (R Z965 u81 81) u87 87) u91 91)⟩⟩,⟨⟨Z158,(R u82 Z1334 82),Z2339,Z3585⟩,⟨Z398,Z1765,(R (R Z2641 u119 119) u123 123),Z3817⟩,⟨Z674,Z1958,(R Z2883 u55 55),(R (R Z3976 u15 15) u79 79)⟩,⟨Z1021,(R Z2115 u97 97),Z3220,Z1021⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1432 96),Z2365,Z3641⟩,⟨(R u65 Z443 65),Z1799,Z2681,Z3858⟩,⟨Z721,Z2014,(R (R Z2938 u59 59) u61 61),Z4128⟩,⟨(R u82 Z1109 82),(R (R Z2193 u44 44) u59 59),(R u63 Z3272 63),(R u82 Z1109 82)⟩⟩,⟨⟨Z277,(R u29 Z1509 29),(R u63 Z2396 63),Z3722⟩,⟨(R u27 Z532 27),(R Z1875 u33 33),Z2736,Z3884⟩,⟨Z821,Z2045,Z2994,Z4162⟩,⟨Z1201,(R u108 Z2261 108),Z3397,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1290 18),Z2309,Z3542⟩,⟨(R (R Z351 u79 79) u87 87),(R u34 Z1723 34),Z2525,Z3789⟩,⟨(R u29 Z626 29),(R u34 Z1917 34),Z2789,Z3951⟩,⟨(R u18 Z972 18),Z2080,Z3112,(R u18 Z972 18)⟩⟩,⟨⟨Z184,(R u27 Z1355 27),Z2344,Z3593⟩,⟨Z403,Z1778,(R (R Z2646 u119 119) u123 123),Z3828⟩,⟨Z687,(R Z1982 u55 55),(R (R Z2906 u119 119) u128 128),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u29 (R u23 Z1037 23) 29),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128),(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1439 96),Z2370,Z3668⟩,⟨(R u65 Z452 65),(R u108 (R u98 Z1827 98) 108),Z2692,Z3862⟩,⟨Z788,Z2021,(R (R Z2961 u123 123) u125 125),Z4135⟩,⟨(R u23 Z1130 23),(R u108 Z2200 108),Z3321,(R u23 Z1130 23)⟩⟩,⟨⟨Z288,(R u96 Z1539 96),(R Z2456 u44 44),Z3738⟩,⟨(R (R Z561 u79 79) u91 91),Z1882,(R (R Z2752 u119 119) u125 125),Z3906⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2052,Z3001,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1225 96),(R u108 Z2267 108),Z3447,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3564⟩,⟨Z363,(R u98 Z1739 98),Z2594,Z3803⟩,⟨(R Z640 u15 15),(R u98 Z1938 98),(R Z2802 u114 114),Z3957⟩,⟨(R u82 Z997 82),Z2093,Z3194,(R u82 Z997 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2356,Z3601⟩,⟨(R u1 Z417 1),Z1789,Z2654,Z3832⟩,⟨Z700,Z1997,(R (R Z2910 u119 119) u128 128),Z4109⟩,⟨(R u18 Z1077 18),(R u108 (R u98 Z2157 98) 108),(R Z3229 u128 128),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2376,Z3686⟩,⟨Z497,(R u98 Z1837 98),(R Z2699 u114 114),Z3873⟩,⟨(R (R Z798 u15 15) u32 32),Z2029,Z2968,Z4140⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u108 Z2252 108),Z3333,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z1545,(R Z2460 u44 44),Z3758⟩,⟨Z571,Z1892,Z2762,Z3914⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2056,(R Z3012 u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1231 u87 87),(R u108 Z2271 108),Z3471,(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1323 82),Z2330,Z3577⟩,⟨Z378,Z1752,(R (R Z2616 u55 55) u59 59),Z3809⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1948 98),Z2872,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u82 Z1008 82),Z2106,(R Z3198 u61 61),(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u27 Z1402 27),Z2361,Z3633⟩,⟨Z429,(R Z1793 u97 97),Z2665,Z3841⟩,⟨Z716,(R (R Z2009 u111 111) u119 119),Z2932,Z4113⟩,⟨Z1100,(R u98 Z2163 98),(R u63 Z3266 63),Z1100⟩⟩,⟨⟨Z247,Z1500,(R u63 Z2385 63),Z3716⟩,⟨Z512,Z1852,(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨(R u96 Z817 96),Z2041,Z2978,Z4157⟩,⟨(R u23 Z1186 23),(R u108 Z2256 108),Z3341,(R u23 Z1186 23)⟩⟩,⟨⟨(R u23 Z310 23),(R u96 (R u95 Z1634 95) 96),Z2476,Z3762⟩,⟨(R u108 Z595 108),(R Z1900 u97 97),(R Z2776 u50 50),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u27 (R u23 Z934 23) 27),Z2063,(R Z3017 u114 114),(R u27 (R u23 Z934 23) 27)⟩,⟨Z1245,Z2281,Z3491,Z1245⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
