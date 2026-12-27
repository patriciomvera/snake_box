import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 12214640694) (lf 155659) (lf 155659)) (lf 96218677297294) (lf 63228026216531) (lf 2072801)) (node (node (lf 5570256915) (lf 138552827412566) (lf 5570256915) (lf 5570256915)) (lf 3825655847) (lf 121510733373595) (lf 3506491)) (node (lf 1288047087694594062) (lf 106115557138589) (lf 1941733) (lf 3482023)) (node (lf 3288670247) (lf 50033081294923) (lf 1657386792527724592) (lf 10469531676))) (node (node (node (lf 13490069641) (lf 126456320278586) (lf 13490069641) (lf 13490069641)) (lf 106114751783085) (lf 5973385237) (lf 3514795)) (node (node (lf 14429708439) (lf 138553498501216) (lf 14429708439) (lf 14429708439)) (lf 35737953558553) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 53330676293663) (lf 12953526449) (lf 66528037642281) (lf 3416479)) (node (lf 15637749897) (lf 5436448781) (lf 133605898215603) (lf 105563719991326))) (node (node (node (lf 43432789811215) (lf 138551351017536) (lf 43432789811215) (lf 43432789811215)) (lf 8855301943827497320616) (lf 5839052823) (lf 3359007)) (node (node (lf 32437673615371) (lf 15436021862) (lf 32437673615371) (lf 32437673615371)) (lf 1414163272303001626) (lf 9298167940976811344076) (lf 3391835)) (node (lf 123708011454623) (lf 56630687948871) (lf 130307900334251) (lf 123154966773776)) (node (lf 1417261) (lf 114363102478478) (lf 1135041811574325428) (lf 12482723875))) (node (node (node (lf 82209907429036952849072140) (lf 15369617486) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852171315) (lf 66526963769429) (lf 3244331)) (node (lf 51131384569877) (lf 68723570860085) (lf 15101272225) (lf 3309923)) (node (lf 1482925) (lf 7047028807) (lf 139104396091627) (lf 14362001432)) (node (lf 15906250925) (lf 114912858316945) (lf 8121032761) (lf 123156980039726)))) (node (node (node (node (lf 1368201) (lf 131953610063926) (lf 1368201) (lf 1368201)) (lf 35737416622121) (lf 133605092925651) (lf 1843393)) (node (node (lf 10182981059645553156114) (lf 126458467762266) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3691307031) (lf 120960977551514) (lf 3375425)) (node (lf 87971601793166) (lf 9298023808194401697964) (lf 7047274535) (lf 3342709)) (node (lf 3288670217) (lf 99739700883462732043010058) (lf 16175145169) (lf 123155772080156))) (node (node (node (lf 2885902347) (lf 138550948364346) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 14832804051) (lf 3522833)) (node (node (lf 31337759301653) (lf 15705350250) (lf 31337759301653) (lf 31337759301653)) (lf 66524816023605) (lf 139103053766869) (lf 3342667)) (node (lf 35736342732817) (lf 614467) (lf 132506789404873) (lf 3383707)) (node (lf 58827831877675) (lf 15906480331) (lf 1099011914909499570) (lf 119857371365406))) (node (node (node (lf 43433863667727) (lf 15033172035) (lf 43433863667727) (lf 43433863667727)) (lf 63225878454323) (lf 118211661586583) (lf 3490079)) (node (node (lf 50031738707979) (lf 138554169589866) (lf 50031738707979) (lf 50031738707979)) (lf 103916399648939) (lf 9298154428528259072156) (lf 3244381)) (node (lf 1008911880453062800) (lf 127007486189767) (lf 129758144512170) (lf 133050571571216)) (node (lf 4094042157) (lf 53331750412365) (lf 991287) (lf 1876003))) (node (node (node (lf 7674566190327676371080) (lf 133054732320846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074901) (lf 66526963769369) (lf 3408175)) (node (lf 121506840682651) (lf 68723839311917) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 1368103) (lf 5436416009) (lf 139104127639725) (lf 1875992)) (node (lf 26941189349391) (lf 132506252353743) (lf 13872496542763149099064) (lf 128654538260526)))) (node (node (node (node (lf 1630351) (lf 105565599039546) (lf 1630351) (lf 1630351)) (lf 62125695688721) (lf 133055538430163) (lf 3195139)) (node (node (lf 30238650343447) (lf 14630715482) (lf 30238650343447) (lf 30238650343447)) (lf 828762948696850582) (lf 53332555817037) (lf 3506497)) (node (lf 18144022470681) (lf 35737953509409) (lf 127558852821190) (lf 3342711)) (node (lf 11879653543) (lf 129207314800843) (lf 1085497268139327664) (lf 131951865233436))) (node (node (node (lf 95118293082253) (lf 119859653066816) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849681) (lf 14564368533) (lf 3375385)) (node (node (lf 84628054252200188107194376) (lf 16242221170) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524816023577) (lf 139103053766813) (lf 3490127)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 1925227) (lf 95667175669776)) (node (lf 90068884478223274941366282) (lf 15906611405) (lf 68727329415253) (lf 126454441230366))) (node (node (node (lf 96217938927759) (lf 16107044931) (lf 96217938927759) (lf 96217938927759)) (lf 133603213615283) (lf 118761685827734) (lf 3227941)) (node (node (lf 120407194837147) (lf 16241328242) (lf 120407194837147) (lf 120407194837147)) (lf 103366643826842) (lf 1585320401323098192) (lf 3440993)) (node (lf 811043) (lf 15503794375) (lf 1941613) (lf 10603446296)) (node (lf 7315365933) (lf 62128917192783) (lf 843863) (lf 983075))) (node (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058227) (lf 123159866671304) (lf 3522863)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 133056343867619) (lf 3539307)) (node (lf 12282306727) (lf 15638012103) (lf 8855504637150434525356) (lf 16241279000)) (node (lf 1360112928808026126) (lf 123709085556881) (lf 1711436585662906428) (lf 138550143057966)))) (node (node (node (node (lf 891803995751956616) (lf 119859250413626) (lf 891803995751956616) (lf 891803995751956616)) (lf 35737416572945) (lf 6241820755) (lf 3326211)) (node (node (lf 47830836371475) (lf 128657893703776) (lf 47830836371475) (lf 47830836371475)) (lf 101167352037526) (lf 68725718605853) (lf 3195205)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 127008761233574) (lf 3187075)) (node (lf 11879653513) (lf 128657491869899) (lf 7718330419) (lf 10603487262))) (node (node (node (lf 112161729937549) (lf 128655746220096) (lf 112161729937549) (lf 112161729937549)) (lf 106114751733905) (lf 5973401683) (lf 3244315)) (node (node (lf 50029859676187) (lf 16913309820) (lf 50029859676187) (lf 50029859676187)) (lf 105565532881064) (lf 123709890863261) (lf 3342675)) (node (lf 106113677910173) (lf 1745101) (lf 1630362445917470794) (lf 9664225296)) (node (lf 129205167055019) (lf 1504246261309063182) (lf 112434528969722038816768052) (lf 10604183582))) (node (node (node (lf 13892837519) (lf 117661569302606) (lf 13892837519) (lf 13892837519)) (lf 1482805) (lf 53332287348809) (lf 3162407)) (node (lf 119857371906203) (lf 35738222026805) (lf 12986944727638820388896) (lf 3539297)) (node (lf 10773348927599370633250) (lf 15503909063) (lf 68727060930637) (lf 12482723864)) (node (lf 11611234445) (lf 62128917192777) (lf 8121131113) (lf 11677491246))) (node (node (node (lf 1812127763) (lf 128657222615126) (lf 1812127763) (lf 1812127763)) (lf 12685058197) (lf 1558296054712647706) (lf 3211577)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 893029) (lf 3375473)) (node (lf 127005875364007) (lf 14564270217) (lf 62129722695729) (lf 95667980976156)) (node (lf 96768768688294) (lf 8855446076609772716176) (lf 16980549821) (lf 113261912113206))))) (node (node (node (node (node (lf 1161964990027153418) (lf 15369420854) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1450033) (lf 50033618214931) (lf 2072769)) (node (node (lf 5570453523) (lf 123159932829786) (lf 5570453523) (lf 5570453523)) (lf 3825655831) (lf 120410684874907) (lf 3522875)) (node (lf 1288047087694561294) (lf 106115557073053) (lf 2007269) (lf 3506545)) (node (lf 3825541159) (lf 58829979639883) (lf 1657386792259289136) (lf 113260167282716))) (node (node (node (lf 1006739467) (lf 128655343566906) (lf 1006739467) (lf 1006739467)) (lf 97318524526737) (lf 6241820693) (lf 3547567)) (node (node (lf 118209782210711) (lf 15435874405) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023607) (lf 123709890978005) (lf 3162439)) (node (lf 18143888220177) (lf 12953526433) (lf 62129453998121) (lf 3473789)) (node (lf 1400875) (lf 7315628109) (lf 134156727894226) (lf 10603749406))) (node (node (node (lf 43433863553039) (lf 13825065027) (lf 43433863553039) (lf 43433863553039)) (lf 8855234388183685070992) (lf 12617969311018801217558) (lf 3408159)) (node (node (lf 50029859659787) (lf 138553901154406) (lf 50029859659787) (lf 50029859659787)) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3473755)) (node (lf 106113677893777) (lf 12027736546106405347394) (lf 130307900137643) (lf 126453501706256)) (node (lf 3288703019) (lf 114363102445710) (lf 991347) (lf 13825064995))) (node (node (node (lf 82209907429036952849072136) (lf 126457662455886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094107701) (lf 53332287332377) (lf 3309867)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 1013430876934635680) (lf 3342691)) (node (lf 1876141) (lf 4899528713) (lf 132507057873101) (lf 14630469656)) (node (lf 12684992653) (lf 123709085573321) (lf 8120901689) (lf 11677769774)))) (node (node (node (node (lf 1630345) (lf 133053121708086) (lf 1630345) (lf 1630345)) (lf 62125695688745) (lf 133605361361107) (lf 138554573062336)) (node (node (lf 14228553877) (lf 128657491050586) (lf 14228553877) (lf 14228553877)) (lf 101717107957927) (lf 120410617757850) (lf 3408193)) (node (lf 87971601760398) (lf 9298023808193998979228) (lf 6912794663) (lf 3252619)) (node (lf 7046832169) (lf 120410416455883) (lf 16175145137) (lf 15369207836))) (node (node (node (lf 5033385995) (lf 12885450816) (lf 5033385995) (lf 5033385995)) (lf 132503030849705) (lf 16443416787) (lf 3178773)) (node (node (lf 84628054144109948558278664) (lf 16107044965) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524279119897) (lf 121510733455517) (lf 3359055)) (node (lf 53328528777233) (lf 680003) (lf 132506789404841) (lf 9663873040)) (node (lf 58827831894059) (lf 13758980237) (lf 133605831098546) (lf 123155906297886))) (node (node (node (lf 10671497359) (lf 1876035) (lf 10671497359) (lf 10671497359)) (lf 92487031301390908245950482) (lf 118761685926086) (lf 3522847)) (node (node (lf 85231410240267290920763402) (lf 133057014022256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 103916399583387) (lf 9298167940976408625308) (lf 3318163)) (node (lf 319523) (lf 13893181639) (lf 129758144315562) (lf 9664659472)) (node (lf 3288702989) (lf 62127843434573) (lf 942183) (lf 15435874339))) (node (node (node (lf 7674638247921714299016) (lf 13825409102) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171285) (lf 103972048106303450790821912) (lf 3440943)) (node (lf 103914386186381) (lf 68723839311901) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 10847144912192706764834) (lf 7047159881) (lf 130307900154029) (lf 15435874328)) (node (lf 1360113478899417126) (lf 123709085573265) (lf 2072701) (lf 131953073193006)))) (node (node (node (node (lf 1368215) (lf 12482797626) (lf 1368215) (lf 1368215)) (lf 35737416605713) (lf 133055538446547) (lf 3227907)) (node (node (lf 47830836387863) (lf 138553095848026) (lf 47830836387863) (lf 47830836387863)) (lf 101167352135846) (lf 68725987057755) (lf 3522881)) (node (lf 35736342749213) (lf 1441187618913452080) (lf 127558852821158) (lf 3375481)) (node (lf 12416524455) (lf 119860593524939) (lf 1990771) (lf 133051376877596))) (node (node (node (lf 112710479126669) (lf 123158187999296) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 16443482325) (lf 3424537)) (node (node (lf 1269787) (lf 983141) (lf 1269787) (lf 1269787)) (lf 94300641405253634983526424) (lf 139103322218709) (lf 3539279)) (node (lf 53330676293657) (lf 1679561) (lf 59930565173323) (lf 100065222246416)) (node (lf 102816082665643) (lf 8707854109071898132620) (lf 68727329415221) (lf 128653464518686))) (node (node (node (lf 113810124972175) (lf 16241279043) (lf 113810124972175) (lf 113810124972175)) (lf 133603213631667) (lf 118211594469526) (lf 3260709)) (node (node (lf 120409073885339) (lf 138554706460786) (lf 120409073885339) (lf 120409073885339)) (lf 103366643761306) (lf 1585320401323098144) (lf 3473761)) (node (lf 434211) (lf 127008023109831) (lf 68727060930667) (lf 286744)) (node (lf 7315234829) (lf 53331750412305) (lf 843831) (lf 100067235512366))) (node (node (node (lf 1543675923) (lf 14362124374) (lf 1543675923) (lf 1543675923)) (lf 16443154611) (lf 1794139) (lf 3162419)) (node (lf 8117288054694580748428) (lf 106115557187757) (lf 133056612303075) (lf 3244397)) (node (lf 127005875314855) (lf 14564335817) (lf 9298240007367613317292) (lf 983064)) (node (lf 97318524510375) (lf 132506252353737) (lf 1711436585126035516) (lf 102266795671606)))) (node (node (node (node (lf 40133852274697) (lf 123157785346106) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446953) (lf 7852433491) (lf 3350935)) (node (node (lf 47832447049751) (lf 131956428636256) (lf 47832447049751) (lf 47832447049751)) (lf 100617260679318) (lf 68725987057749) (lf 3227973)) (node (lf 53328528793625) (lf 11806208974138999439392) (lf 1908841) (lf 3219847)) (node (lf 15637815465) (lf 6241755211) (lf 134706483716307) (lf 95668115193886))) (node (node (node (lf 1171471) (lf 131954281152576) (lf 1171471) (lf 1171471)) (lf 132504104607913) (lf 5973401671) (lf 3391773)) (node (node (lf 50031738724379) (lf 128658296356966) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 139103322218653) (lf 3359063)) (node (lf 123705863954589) (lf 1876173) (lf 1630362445917470762) (lf 113259361976336)) (node (lf 102266259734699) (lf 1504246261309030414) (lf 139104664576213) (lf 138549069316126))) (node (node (node (lf 13892968591) (lf 119860592590926) (lf 13892968591) (lf 13892968591)) (lf 3825639475) (lf 66526963769431) (lf 3211559)) (node (lf 119859250954395) (lf 35738222026797) (lf 15101305049) (lf 3162467)) (node (lf 1417385) (lf 1646665) (lf 68727060930605) (lf 12885426200)) (node (lf 15906218155) (lf 62128917192721) (lf 8121131097) (lf 113261375242286))) (node (node (node (lf 3422740499) (lf 131955757547606) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 1558296054712582170) (lf 3359035)) (node (lf 1302559) (lf 103916399599773) (lf 958565) (lf 3408241)) (node (lf 15503581351) (lf 15638012041) (lf 62129454063665) (lf 100066027552796)) (node (lf 792729753094504590) (lf 1728595) (lf 16980484317) (lf 117659958689846))))) (node (node (node (node (node (lf 1171593) (lf 126456051843126) (lf 1171593) (lf 1171593)) (lf 35737416622125) (lf 102158438002440724053245970) (lf 1974497)) (node (node (lf 1220629) (lf 14630559834) (lf 1220629) (lf 1220629)) (lf 3691405351) (lf 120960977617098) (lf 3277117)) (node (lf 88521357615255) (lf 139100905971869) (lf 1892455) (lf 3539313)) (node (lf 7046766631) (lf 50033081278475) (lf 16175177961) (lf 117658213859356))) (node (node (node (lf 1812045835) (lf 131953878499386) (lf 1812045835) (lf 1812045835)) (lf 132503030849709) (lf 7852433429) (lf 3383707)) (node (node (lf 14429905047) (lf 15436914790) (lf 14429905047) (lf 14429905047)) (lf 66524279136281) (lf 123709890977997) (lf 3211591)) (node (lf 35736342732825) (lf 869298094524989600) (lf 108807456308923179341512744) (lf 3506557)) (node (lf 32438747504683) (lf 14027432139) (lf 134156727894194) (lf 113260301500446))) (node (node (node (lf 25840603750411) (lf 14362001475) (lf 25840603750411) (lf 25840603750411)) (lf 8855301943827363070096) (lf 119311441748167) (lf 3440927)) (node (node (lf 50031738740763) (lf 131957099724906) (lf 50031738740763) (lf 50031738740763)) (lf 11584825526706189451290) (lf 9298167940976811344028) (lf 3490139)) (node (lf 123705863938193) (lf 12027736550504451858498) (lf 129207851638955) (lf 128652524994576)) (node (lf 4094009387) (lf 113813011087502) (lf 991335) (lf 14362001443))) (node (node (node (lf 82209907429036952849055752) (lf 128656685744206) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3825639445) (lf 66526963769417) (lf 3326251)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 1859683) (lf 3309929)) (node (lf 1876149) (lf 5973352521) (lf 132507057873069) (lf 15033171992)) (node (lf 15906218125) (lf 132505178595529) (lf 66528306077785) (lf 15369355310)))) (node (node (node (node (lf 1237135) (lf 12214796342) (lf 1237135) (lf 1237135)) (lf 35737416622097) (lf 133605361377491) (lf 3162371)) (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 1810525) (lf 3440961)) (node (lf 87421510402190) (lf 1581121) (lf 128108608643271) (lf 3277175)) (node (lf 3825541129) (lf 129206509478091) (lf 132506789224625) (lf 126454307012636))) (node (node (node (lf 15944059559947) (lf 113262583201856) (lf 15944059559947) (lf 15944059559947)) (lf 106114751783057) (lf 14832836821) (lf 3211543)) (node (node (lf 84628054252200188107210772) (lf 16108003440) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953443865) (lf 139103053766861) (lf 3408207)) (node (lf 53330676293661) (lf 811075) (lf 128108608430249) (lf 85771570872336)) (node (lf 58827026554891) (lf 14832771277) (lf 2007157) (lf 10604027934))) (node (node (node (lf 11745239183) (lf 15435874371) (lf 11745239183) (lf 11745239183)) (lf 102816619602099) (lf 118761685926038) (lf 3178789)) (node (node (lf 85232590957988797898440714) (lf 16107110512) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 102816351084699) (lf 1843297) (lf 3375457)) (node (lf 352291) (lf 127008023060679) (lf 1062978719843958954) (lf 138548129792016)) (node (lf 7315267629) (lf 53331750412361) (lf 942167) (lf 16107044899))) (node (node (node (lf 7674638256168252850316) (lf 138552290541646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 93091568025198314593337364) (lf 123709622509781) (lf 3457327)) (node (lf 121506572230797) (lf 68723570810909) (lf 133606435250403) (lf 3457387)) (node (lf 100617059377319) (lf 14027399367) (lf 9298240007368016167116) (lf 15704342552)) (node (lf 1360113478899417102) (lf 132505178595473) (lf 1711436585663037532) (lf 133052584837166)))) (node (node (node (node (lf 1630359) (lf 113262180548666) (lf 1630359) (lf 1630359)) (lf 62126769446957) (lf 1744981) (lf 3260675)) (node (node (lf 47832447000599) (lf 15369764960) (lf 47832447000599) (lf 47832447000599)) (lf 101167352135830) (lf 53332555816989) (lf 3547567)) (node (lf 53328528793629) (lf 1441187618913452064) (lf 1044962122311188646) (lf 3424633)) (node (lf 15637749927) (lf 128656686547147) (lf 7852679267) (lf 10469965852))) (node (node (node (lf 112711552966797) (lf 15369502784) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607917) (lf 14832803989) (lf 3490073)) (node (node (lf 17044376608779) (lf 1876088) (lf 17044376608779) (lf 17044376608779)) (lf 106115288719541) (lf 123709890928797) (lf 3162451)) (node (lf 53330676293649) (lf 1745097) (lf 59930565173291) (lf 102264245534736)) (node (lf 129204361732267) (lf 1695823) (lf 68727597867093) (lf 131951999451166))) (node (node (node (lf 113811198713999) (lf 983107) (lf 113811198713999) (lf 113811198713999)) (lf 102266796671155) (lf 1777753) (lf 3309861)) (node (node (lf 120409073901723) (lf 16912449656) (lf 120409073901723) (lf 120409073901723)) (lf 102816283967642) (lf 1585320401323032608) (lf 3490145)) (node (lf 434217) (lf 14430101703) (lf 62129722712141) (lf 11677319192)) (node (lf 11879686315) (lf 62127843434513) (lf 712759) (lf 102266258800686))) (node (node (node (lf 1812111379) (lf 15369683030) (lf 1812111379) (lf 1812111379)) (lf 12685090997) (lf 1558296054712647754) (lf 3309875)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 827491) (lf 3309933)) (node (lf 15503532199) (lf 15638077641) (lf 1974385) (lf 16912449560)) (node (lf 97318524510351) (lf 123709085524113) (lf 16980549869) (lf 105565330604086)))) (node (node (node (node (lf 1188989886728896521) (lf 12483076154) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 62125695639569) (lf 6241853525) (lf 3449251)) (node (node (lf 10256777044238889312274) (lf 133055940280416) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 1515577) (lf 68725987057741) (lf 3260741)) (node (lf 35736342749201) (lf 12953559225) (lf 66528037642343) (lf 3375485)) (node (lf 12416524425) (lf 6241787981) (lf 134706483716275) (lf 100066161770526))) (node (node (node (lf 17043571204107) (lf 133053792796736) (lf 17043571204107) (lf 17043571204107)) (lf 132503030800529) (lf 5973401623) (lf 3490077)) (node (node (lf 32437673615379) (lf 131956831289446) (lf 32437673615379) (lf 32437673615379)) (lf 33539064422427) (lf 139103053717661) (lf 3293529)) (node (lf 106113677910161) (lf 125358554317000) (lf 1630362445917274154) (lf 117657408552976)) (node (lf 128654538801323) (lf 1504245711217672206) (lf 139104664576181) (lf 11677319203))) (node (node (node (lf 113811198828687) (lf 123159127523406) (lf 113811198828687) (lf 113811198828687)) (lf 4094074931) (lf 53332287348761) (lf 3309863)) (node (lf 119859250970779) (lf 35738222026781) (lf 15101304993) (lf 3195235)) (node (lf 1482921) (lf 5436416071) (lf 110016382146554406048989228) (lf 548888)) (node (lf 12685025453) (lf 123709085573325) (lf 8121131065) (lf 117659421818926))) (node (node (node (lf 5570224147) (lf 133055269191766) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 1558295504352788506) (lf 3391803)) (node (lf 17044242358287) (lf 139100906021037) (lf 1876195) (lf 3441009)) (node (lf 15503646887) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 102265050841116)) (node (lf 96768768688270) (lf 50033618231379) (lf 1139544861982818492) (lf 119858981978166))))) (node (node (node (node (node (lf 1237129) (lf 128655075131446) (lf 1237129) (lf 1237129)) (lf 62125695688749) (lf 120410953392339) (lf 1974465)) (node (node (lf 15944596496403) (lf 15369715802) (lf 15944596496403) (lf 15944596496403)) (lf 3691405335) (lf 120960977617050) (lf 3350935)) (node (lf 87971601793174) (lf 139100905906333) (lf 7047274567) (lf 3309941)) (node (lf 3825606697) (lf 58829174300683) (lf 16175177905) (lf 119857237147676))) (node (node (node (lf 1812062219) (lf 12483231802) (lf 1812062219) (lf 1812062219)) (lf 106114751783081) (lf 14564368595) (lf 3178761)) (node (node (lf 117659959279767) (lf 15704342629) (lf 117659959279767) (lf 117659959279767)) (lf 35737953542169) (lf 123709890977949) (lf 3342663)) (node (lf 53328528777241) (lf 581699) (lf 108807751456828358694338600) (lf 3539325)) (node (lf 58827026571307) (lf 14832738507) (lf 134156727763122) (lf 117658348077086))) (node (node (node (lf 43432789794827) (lf 14630469699) (lf 43432789794827) (lf 43432789794827)) (lf 1466419) (lf 119311441748119) (lf 3473695)) (node (node (lf 50031738707987) (lf 15704457322) (lf 50031738707987) (lf 50031738707987)) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3539291)) (node (lf 1008911880453079184) (lf 118211393167559) (lf 129758144512202) (lf 131951059927056)) (node (lf 7315234859) (lf 1712209) (lf 991319) (lf 14630469667))) (node (node (node (lf 6493974569610265067656) (lf 131955220676686) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852204085) (lf 53332287234073) (lf 3359023)) (node (lf 103914654638235) (lf 68723839311925) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 125356406571176) (lf 7047094345) (lf 139104127639757) (lf 827416)) (node (lf 1433647) (lf 114912858284177) (lf 66527500640313) (lf 126455514972206)))) (node (node (node (node (lf 1368207) (lf 138550679928886) (lf 1368207) (lf 1368207)) (lf 62126769446959) (lf 119861130461395) (lf 3187075)) (node (node (lf 17044108140563) (lf 133055537627226) (lf 17044108140563) (lf 17044108140563)) (lf 100617327796375) (lf 53332555817045) (lf 3473729)) (node (lf 1318945) (lf 35738222010417) (lf 127008828350631) (lf 3309943)) (node (lf 7046897705) (lf 129207314784459) (lf 16174948529) (lf 128653330300956))) (node (node (node (lf 24740957921293) (lf 117660629778496) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607919) (lf 16443449557) (lf 3277079)) (node (node (lf 84628054252200188107210760) (lf 16241279077) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023593) (lf 121510733389981) (lf 3457359)) (node (lf 35736342700049) (lf 696393) (lf 1080992018976014504) (lf 86871082516496)) (node (lf 58827831861259) (lf 15906513101) (lf 68727597867123) (lf 15369224222))) (node (node (node (lf 13892722831) (lf 15704342595) (lf 13892722831) (lf 13892722831)) (lf 133602945179827) (lf 972895731106496662) (lf 3195173)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (lf 103366643826858) (lf 53332555800657) (lf 3408225)) (node (lf 417827) (lf 14430052551) (lf 129207784521898) (lf 10469212184)) (node (lf 4094009357) (lf 62127843434569) (lf 942135) (lf 16241279011))) (node (node (node (lf 7674638256168252850312) (lf 119861129461846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622771) (lf 123709622509769) (lf 3506479)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 128658297356515) (lf 3506539)) (node (lf 127005338443943) (lf 14564270279) (lf 9298240007368016167084) (lf 16107044888)) (node (lf 1360113478899384334) (lf 132506252353741) (lf 1711436585663037500) (lf 11677925422)))) (node (node (node (node (lf 1630375) (lf 117660227125306) (lf 1630375) (lf 1630375)) (lf 62125695672337) (lf 5973385299) (lf 3293443)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 68725718605909) (lf 3178821)) (node (lf 18144022437905) (lf 1441187618913386528) (lf 127558852591782) (lf 3449251)) (node (lf 12416589993) (lf 128657491853515) (lf 64329148424243) (lf 138548935098396))) (node (node (node (lf 94568470151309) (lf 126456722931776) (lf 94568470151309) (lf 94568470151309)) (lf 132503030833297) (lf 1761367) (lf 3522841)) (node (node (lf 32437673631771) (lf 16912449637) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719529) (lf 139103322218701) (lf 3277139)) (node (lf 88521357631633) (lf 1876169) (lf 59930564976683) (lf 105562780467216)) (node (lf 129205167038635) (lf 1504246261309063238) (lf 68727597867061) (lf 133051511095326))) (node (node (node (lf 11745353871) (lf 16912449603) (lf 11745353871) (lf 11745353871)) (lf 133053390684339) (lf 53332287348821) (lf 3326245)) (node (lf 102265185861787) (lf 1548349) (lf 1585320401054597152) (lf 3514795)) (node (lf 434221) (lf 15503843527) (lf 68726792478765) (lf 12214255640)) (node (lf 12684992683) (lf 62128917192781) (lf 13798705061769037660214) (lf 105564793733166))) (node (node (node (lf 5570207763) (lf 126458199326806) (lf 5570207763) (lf 5570207763)) (lf 16443187381) (lf 12765561280206010400794) (lf 3473717)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 860261) (lf 3285391)) (node (lf 12282355879) (lf 15638143177) (lf 62129722695761) (lf 86871887822876)) (node (lf 792729753094504590) (lf 8855446076609906966728) (lf 16980549853) (lf 12214362166)))) (node (node (node (node (lf 11342585993) (lf 15369453626) (lf 11342585993) (lf 11342585993)) (lf 62126769446929) (lf 7852466261) (lf 3482023)) (node (node (lf 12282224791) (lf 15033368672) (lf 12282224791) (lf 12282224791)) (lf 35737953558581) (lf 68725987057693) (lf 3293509)) (node (lf 53328528793617) (lf 12953559217) (lf 66528037642313) (lf 3391869)) (node (lf 15637881001) (lf 7315529805) (lf 134706483585203) (lf 102265185058846))) (node (node (node (lf 25840603766799) (lf 12885884992) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607889) (lf 5839151127) (lf 3522845)) (node (node (lf 50029859659795) (lf 133056342933606) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272303001642) (lf 139103053652125) (lf 3359067)) (node (lf 123705863954577) (lf 1630279) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 128655344107691) (lf 114363102478534) (lf 134706483601589) (lf 12214255651))) (node (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 3557187605) (lf 66526426882073) (lf 3326247)) (node (lf 1286173) (lf 68723839311931) (lf 15101272273) (lf 3228003)) (node (lf 1876137) (lf 5973286983) (lf 110016824868412175078228012) (lf 13825064984)) (node (lf 11879686285) (lf 132505178595533) (lf 8121032793) (lf 119858445107246))) (node (node (node (lf 3422773267) (lf 14362280022) (lf 3422773267) (lf 3422773267)) (lf 3825655859) (lf 121510733439131) (lf 3473723)) (node (lf 1288047087694594070) (lf 139100906021021) (lf 1908965) (lf 3457393)) (node (lf 1384489) (lf 1663051) (lf 1657386792527921200) (lf 105563585773596)) (node (lf 96768768655502) (lf 63228026200147) (lf 2072817) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8246bc40d0895 0x1f5a46cc7410422 0x1cda46dc211043e 0x236e46d8731041e) (w 0x21ac46ec3d1076d 0xcf246fc8cd113e 0xf0c1c688e186e6 0x174443f48e3878a)) (q (w 0x239e46d858291cb 0x2304474c5d31019 0x23b6394864091d7 0x23c607f88ef8d12) (w 0x23ce44b851d113d 0x1a2247ac4690ed5 0x23bc18b48f78e52 0x226c234876e91f3))) (q (q (w 0x31407f48fb919a 0x1ee4413812111fb 0x17143b548ff9122 0x240e2e2889e9203) (w 0x188c3494905912e 0x225a483c3190d27 0x1a4247ac8c111ea 0x242632483190c42)) (q (w 0x3fc47f80b305a1 0xc6434486250c82 0x1d2c09082a1043e 0x242e40687b90ee6) (w 0x242a486c7170e29 0x23d41f389030b8a 0x3405085190786 0xcf447d8013014a)))) (q (q (q (w 0x166c0468547071a 0x235c22584510b3e 0x17fc281845506aa 0x16ec2fc85f50c02) (w 0x243e10f83189207 0x1eac1f381190e82 0x244600680a10786 0xcf2489c0c51035)) (q (w 0x11c248ac38d1222 0x166c225891786e6 0x17d43008547077e 0xac448849198b76) (w 0x2446281838d067a 0x23cc48dc4ed0a21 0x17fc300889b0a36 0x2476006845091e7))) (q (q (w 0xdd41bb891f8786 0x1f8446d81ec9243 0x238c01d805b009e 0x15240d1891108a2) (w 0x17fc44d85f50c06 0x1a3438986250cce 0x23cc2f487150c3a 0x240c3b282b10b5a)) (q (w 0x140c2dd8601113e 0x245422949119232 0x187434689110b36 0xac448c85e90e2a) (w 0x16ec2d685030eca 0x227c2ff889b1206 0x199a479c8f30c02 0x14743f349118e52))))) (q (q (q (q (w 0x199c38a81ed0bd2 0x1a2434686250c3a 0x240409982b10632 0x1dcc048890a922b) (w 0x236c48a880d0f72 0x23342e288bc922b 0x3c14d89151247 0xec02d804f00b2)) (q (w 0x16b428188e3088e 0x249609084d6922b 0x1cbc28e821f0b05 0x1b4437e89250f62) (w 0x147415885e88da3 0x208237ec7b10ea2 0x249e2e28889018a 0x190407f80b305a2))) (q (q (w 0x48449286cd0c4a 0x1b4430e87150dfa 0xf1c1f389231216 0x1c05280a106fa) (w 0x167c48a8451011a 0x17e430185ff0b5a 0x14441c888f31206 0x16ec1c6833d1242)) (q (w 0x15240d189190a06 0x34471459f8bea 0x167c30ec44b08a6 0x1b322cfc5bb0a06) (w 0x1bf608186d191da 0x233238ac5c511d1 0x17143dc48e38b8a 0x23042e4880491d3)))) (q (q (q (w 0x166c30e47158e2a 0x167e2dd85030b3e 0x1b3430ec7290cf5 0x22f41ed87428cf7) (w 0x1ed41ed872e91e7 0x242e1a987149207 0x167a48ac5c5112d 0x3c1e1459f86aa)) (q (w 0x146428883751233 0x171443b89258692 0xe3419e859f10fe 0x140c2dd85f50a8e) (w 0x24ae2e288769253 0x1d82496c8f70ccd 0xe44242492f88d2 0x24a4276892a9263))) (q (q (w 0xa522cfc59f10fe 0xdd42974929853a 0x146428883bf02e6 0x140c2e288bb06a6) (w 0x14ba495c8c70bfe 0x17244034933832a 0x167c43c88c71256 0x24d648b83be9257)) (q (w 0xf0c49bc3a511c1 0x112c229800d1273 0x24f62e288ba9277 0x16ec281893b06a6) (w 0x24ac2cf8879118e 0x3c28c893c927f 0x1be24a0c3a50786 0x25041cb49438e52)))))) (q (q (q (q (q (w 0x24ac49f840d06aa 0x24ae2cf8879118e 0xd4c225893b1269 0x21e449584ef0b36) (w 0x16ec30085030b3e 0xf841f3833c8b3f 0x24d6158876c9257 0x167c49dc5c7118d)) (q (w 0xa6c2e388ea927f 0xcf41c685470b3a 0xd5c1a58017002a 0x23ae2fa85bb0a06) (w 0x1bca325c6230c95 0x157c32889418e16 0x250434d494582b2 0x8022afc3310abe))) (q (q (w 0x68c16949418372 0x167c2e888c0928f 0x252e12982949293 0x1d924a6c9110df1) (w 0x171c4a4445f88be 0x249429749498b3e 0x13b42888519032a 0x17fc28188eb1292)) (q (w 0xc622cfc59f127e 0x1c0432348eb841e 0x171441349258cda 0x171c466493f9042) (w 0x253e2e3889e9293 0x20fa4a8c1310eb5 0x180c2cf89538b8e 0x255e2e2883692ab)))) (q (q (q (w 0x20bc1a389210a22 0x151c1c6833d12aa 0x20fc2dd85f50a06 0x2486301859f1072) (w 0x20fc49084ed12ad 0x167e301859f1072 0x24862e285c710ed 0x239649088e51181)) (q (w 0x4844aac0c50201 0x25662e387dc92af 0x1754406495b8fde 0x17243fd495d8b8e) (w 0xf124afc95d10fe 0x67c14949399272 0x239a4b0c1730a2e 0x6ac0f648e78a3a))) (q (q (w 0x48408e874092c7 0x135c2f3858292cb 0x1a2436686f90632 0x259e0bd85168bcf) (w 0x42a4b4c3eb0785 0x13b4444496b827e 0x25b62e185c5111e 0x1934339c7190ce5)) (q (w 0x4324b7c1590496 0x10bc2d149718146 0xc4a4b9c409089a 0x9dc2e0497585be) (w 0x16dc17085ee92ef 0x82c290857e92f3 0xdb41b9845092f7 0x25fe492810092fb))))) (q (q (q (q (w 0x260608d80910205 0x1a224c1c26f04a9 0xc5415f89858c3a 0x42a4c3c12105be) (w 0x19b40f749898646 0x40c323898b8c3e 0x263e2138936931b 0x40a4c8c1790a25)) (q (w 0x265618b899391de 0x265e38f87210d9d 0x1b524ccc2ff05a1 0x2676348899b8dae) (w 0x1c04357499f89aa 0x1ac636b86b08d5f 0x7bc1dd89a18cde 0x269636884d49347))) (q (q (w 0x269e38f87210d15 0x1ca435f49a9862e 0x1a024d6c6cd1357 0x1c8433e49af8c42) (w 0x1b124d9c6431363 0x26ac38e49af935e 0xcc430d86a0936b 0xd4c1df49b78cae)) (q (w 0x12dc259833c9373 0x12de1c584888967 0x19b24ddc99d062d 0x262c347466d8c3e) (w 0x189433381ee9317 0x26f61ee833c8ccf 0x1aea4dfc2470581 0x171c46a46bb8e52)))) (q (q (q (w 0x19024e1c8811383 0x17243fc46419286 0x188c33849c590d6 0x1fec151887e8ce3) (w 0x175440749c7905e 0x272e0bc829a9393 0x20324e6c4ad0679 0x273e3ff87fb08b6)) (q (w 0x1c7a4e8c6bb0d99 0x1884324471f8e42 0x19e438d864e8c43 0x253c438464982b2) (w 0x253e43a81668cf3 0x59a4e9c6970661 0x171c41349d59172 0x171c3dc49d7902e))) (q (q (w 0x1ee24edc7a713b3 0x195a4eec79d0b92 0x1a8430dc1590c36 0x1692132c33104ca) (w 0x277e27e86578a06 0x7bc4f0c9110d99 0x27960dc81f893c7 0x20f24f3c1b90a95)) (q (w 0x20fa4f4c83f0b86 0x227a4f5c7f50b92 0x27be3ff89ed8b92 0x27c641785cd1079) (w 0x15224f9c99709b1 0x17243b949f589da 0x27e64c5831693ef 0x1aaa4fdc17903fd))))))) (q (q (q (q (q (q (w 0x27fe36689fd8e52 0x1c843604a018776 0x28161a983c29407 0x145a503c6af0c8d) (w 0x21d2504c16f0a56 0x145a505c8b50b8e 0x5e41004a0d82f2 0x208416e878c941f)) (q (w 0x1de417587f09423 0x285648481029427 0xace45986490565 0x168a324c4af01e5) (w 0x21f250bc4fd0a06 0x1e3250cc5d10b96 0x286e41087b1016e 0x2876178824d059d))) (q (q (w 0xf141b983a507f1 0x187c37f43f98786 0x220a510c583143f 0x288e3c488a10932) (w 0xf0a394c7290dd1 0x6ac1614a2586ae 0x83418c4a2785ca 0x28ae4c583189453)) (q (w 0xe5a516c94d0afd 0xf0c1e28a2f874a 0x15fc4a186e89463 0x23dc3744a338a76) (w 0x122c1d383948dd3 0x269c18a48f7890e 0x28de394871c946b 0x28e6137827505a1)))) (q (q (q (w 0x28ee18a89850581 0x183251ec1330ec1 0xc3268a3f8e32 0x69c0d68a4182b2) (w 0x29160d581f09487 0xc5a523c2b10ec9 0xa524c1ed125a 0x1bea306c60f0c1a)) (q (w 0x541e1460f8e3e 0x29360ea81be9497 0x19f4527c7210cd1 0x294e158876094a3) (w 0xa8e15082a30ee5 0x1fba52ac9850585 0x121a52bc8270356 0xf9419e4a5981aa))) (q (q (w 0x188e311868294b7 0x1c72278c4fd09e1 0x16408546838c3a 0x68c2a8854894bb) (w 0xf12530c5ef14bf 0x15842a44a638722 0x1aae4a186aa8ac3 0x7f230fc61f0d1d)) (q (w 0x187c37f49438372 0x1bfe2c083190c3f 0x2732532c21103d5 0x28b40f649cd8952) (w 0x299e38086ec945b 0x7740fe4a698cfe 0x6440fe4a6b83ae 0x29be0d5853c94db))))) (q (q (q (q (w 0x29a629e8a690585 0xf0a538c7210dd5 0x25340f64a7387ca 0x1bae52786ea929b) (w 0x1ad634b87190d69 0x83c3f5820d0e8d 0x154c2f94a4f83ce 0xa96152883e94eb)) (q (w 0x122a53bc0d10291 0x154c2c04a79881a 0x29f61a983c494f7 0x114a53fc4a50679) (w 0x2a0e0098a81802e 0x1134542c42d0679 0x20b2543c3ad12fa 0x263c2284a8980b2))) (q (q (w 0x11b4237833c931f 0x2a361aa84529517 0x41a547c2470535 0x56c15c4a9189c2) (w 0x2a56214833c9527 0x1ab254bc4a314fd 0x26f233ec67d0e42 0x25342c049bd87c6)) (q (w 0x189438e85f29533 0xc51f86968c4b 0xfcc19e46978662 0x28fe129829a87e7) (w 0x56254dc25305a9 0x13f427749b7936e 0x26ee4dd84d289df 0x13162628339098d)))) (q (q (q (w 0x1c0a263c3db09ad 0x10342264a9d8dae 0x2a8621985a2953f 0xefa551c40b090e) (w 0xdbc2264aa58722 0x1b442694aa788a6 0x122c1d384869553 0x2ab604980fe9557)) (q (w 0x190a557c2530b55 0x26cc0804ab18e42 0x2ace16f811d0582 0xe061c083850d2d) (w 0x2ad61ba836d0a2d 0x121255bc9b30585 0xbac18a4395872a 0x189631286be9573))) (q (q (w 0x27fc26846bf88ea 0x14e255dc3d10772 0x2ac43604abd8aa6 0x31423d88fd0d83) (w 0xfbe1f783f29563 0xfce1c180b908f5 0x1bb637687010d85 0xe0c380c53f08ea)) (q (w 0x9cc13d82ce957f 0x2b0e36884d69583 0x1041e98ac58202 0x2b2605b80fe958f) (w 0x2b2e038800500d9 0x11ea566c35308a5 0x29b41004acf8926 0x1824300830a94db)))))) (q (q (q (q (q (w 0x2b4e4d684d295a3 0x94c3ea4ad588f2 0x2b662b3854695af 0x15fa54eca9d0da9) (w 0x94c2d24adb8436 0x2b6e2908ada95bb 0x14ba56fc0d10211 0x2b862df81670aca)) (q (w 0xeda571c11b0ea9 0x2ab2572c4d713fe 0x2b0c07f4ae78c96 0x2bae1e8857c95d3) (w 0x1fbc576c5c50fcd 0x2bc6295851295df 0xf3426b4af382e6 0x2bde2e487d295eb))) (q (q (w 0x1d52571cae30f35 0x1a841984af988d2 0x1f5c09987548d43 0x15cc0ba8af095f7) (w 0x5c2894af182ce 0x2b8457fc51115fb 0x16fc2dd8af102b6 0x2b8619c84ed0b46)) (q (w 0x17b2578c9a70be5 0x1b4407f4b01932e 0x1b643498ab88da3 0x112c00a844c9607) (w 0xf0400883be960b 0xd5400683c4960f 0x2c0c2694b09951a 0x2c2e17282c09607)))) (q (q (q (w 0x2c362be8a9d09a1 0x2bba587c2cd0375 0xa62570c7e515c2 0x2c4e00b8b11802a) (w 0xa5258ac3d10b01 0x170258bc2930026 0x2c662d185ab04e6 0x159c5778b1b89da)) (q (w 0x2b863f28ae1067a 0x1d5258ec9ad09a9 0x65c14c4b1f8562 0x2c8e15b82929643) (w 0x1222592c1730a25 0xec42b5854f161e 0x13b4205833d0752 0x1a6e34d8330961f))) (q (q (w 0x1b5c39285d90bd9 0xf4458684d10daa 0x1fbc20789b90fb6 0x2be43f8849308e6) (w 0xcf41d48567075e 0x2bbc57085510fca 0x2bfa36ac7ef0fd6 0x1462593c15b0a5e)) (q (w 0x10244ad4b2986ae 0x1b5657086d51657 0x24ce28889330a31 0x256a596c51b0af9) (w 0x2b8436a87df081a 0x2cbe2ee85ee8dab 0xd64239840f15c1 0x2bbc3f284ed1266))))) (q (q (q (q (w 0x2c9c30085729663 0x1b543f08b310672 0x1b5657787e509da 0x17040ae852f15f9) (w 0xcf458785670b4a 0x24cc36a87df0816 0x2bbc2768ae10fca 0x158c595833c8acf)) (q (w 0x159e57087e50ace 0x152a36ac0a115c5 0xb1a570c1a306fe 0x12942424ae3818a) (w 0x31423d4afd871e 0x2c9e238844a961f 0x168a34fc69f0661 0x2cce2d68b3189ca))) (q (q (w 0x2cd61dc89ff09a9 0xf4c08f8b378082 0x2cee2388b049673 0x135a35ac6b50661) (w 0x1b5c3624a019402 0x2cf655c87788d8b 0x151a59fc46d1609 0x2c7c3eb4b418726)) (q (w 0x2d0e1e38582963f 0x256a5a2c2f505a1 0x2d1e2d1842f160a 0x256c5a4c3530895) (w 0x2bbc2768b469697 0x24cc1ac895a968f 0x17fc58c4b4d8fca 0x13b43f28b47169a)))) (q (q (q (w 0x1040804b4795de 0x2d3e00b829a969b 0x25da5a8c2a10631 0x140c2e049778a06) (w 0x15c628085708b83 0x15ca297c4ff0a5d 0x14042b645738a02 0x15be280856e8adb)) (q (w 0x14920d8c14d0361 0xc9c1a2452589ee 0xe261948388868b 0x16e2293c4f70a4d) (w 0x53c12545b989f6 0x157627c855c8497 0x5aa202c32b0809 0xc9c1a1416b8296))) (q (q (w 0x13a60a884e88687 0x13aa273c15109cd 0x53c4b744eb82a2 0xace3e882b292df) (w 0xe02521c14d1485 0x185c00143818652 0x186630c80028c2f 0xa308c6110005)) (q (w 0x185400146138c26 0x185632681588007 0x562326c64f02b1 0x194c0ac464f8ca2) (w 0x56632a81588ca3 0xcc2136c67704d9 0x1a7419846538d32 0x195638685d68663)))))))) (q (q (q (q (q (q (q (w 0x175a33bc70f0bad 0x1c8431d45d78e22 0x18ce38b86328c77 0x18f231ac6d70c69) (w 0x1a54314463d8dae 0x18de34a86368c53 0x1b6a31fc6950c7d 0x1c6435146958e32)) (q (w 0x196638c86588d33 0x184234ec71b0db9 0x1c6c32646118e36 0x194e38d86528c9b) (w 0x184a351c70b0dbd 0x1c2c32746138e16 0x1a6e385869a8c9f 0x1942001c6f70005))) (q (q (w 0x1bdc19846518dee 0x1af636586bc8663 0x1a7a30bc6cb0c2d 0x1a1c32f469f8d96) (w 0x199634386648cbf 0x13a230cc6870c31 0xcb427344e9865a 0x13ae19684ea89cf)) (q (w 0x139a274c4f509d1 0x13d427544e789ea 0x13ce27e84f289d7 0x24ca343c11f158d) (w 0x102c1c9860506ae 0xd6420746cb867a 0xe3c30289330daf 0x2d1c3f286cb0672)))) (q (q (q (w 0x2bbc2b384ed0a8e 0x1b6e50186ac8d97 0x260a36ec0bb1615 0x1a0c2f746df851a) (w 0x3c14d46f78582 0x1c3616e83148e17 0xb5416881d70379 0x1c4615e853c8e1f)) (q (w 0x1c5e18b861f0b01 0x1c6612586170ce9 0x2a8238dc1690531 0x10ac2d547218852) (w 0x281c08049838b4a 0xefa563c3bd1543 0x1b0423e4b0b872e 0x17cc51b8abc96a7))) (q (q (w 0x1f7c50984e50706 0x123425184b50e42 0x2cf251bc7f10aa6 0x138c3988119028a) (w 0xf1c1ea879b0eaa 0x1ac43e983b70146 0x1bc437785c90d26 0x1fc430287eb157a)) (q (w 0x2c7c3eb87e90c02 0x1bda59ec7ef0c12 0x1f543cd80c505be 0x17243e98aaf0146) (w 0x260c2d182470b5a 0x113419f8b3d09ca 0x1f7c1c1895b0896 0x1fc42a987ef072a))))) (q (q (q (q (w 0x18143f587db146e 0xcf430086090fae 0x1bde36587e90fca 0x1bdc51bc46d12b5) (w 0x1bde3f2833d1656 0x2d2a59ec2e90c35 0x2bbc37b8b2b146e 0x11ea37bc7e5067a)) (q (w 0x126405d85f3136a 0xcfc4994a3785ca 0x148428f89b69657 0x2d5624c83f29697) (w 0x24ca598c3fb1661 0xedc29c833f09ca 0x160437c89fd0e52 0x2d5e1e383f111b6))) (q (q (w 0x2c6439484e50a71 0x1afc2f983fb0e3a 0x1f9424684b91426 0xfca5acc5eb0672) (w 0x1de450984990c4a 0xf5437f46258bd6 0x1d5439888db0562 0x1bfe08787d7028a)) (q (w 0x4fc34988db062d 0x12642f9879b0e4e 0x1bfc3bc8a130c4a 0x2d5c5ac84e3021e) (w 0x1f5c3f587ef0aa6 0x1f941c186090c0a 0x1b2c3f486f715de 0x26e44ad46258bd6)))) (q (q (q (w 0x2b3237fc3dd074e 0x2c7c55c4b5787f6 0x12642f987270d26 0x1f5c2f587791426) (w 0x246428b4a138fde 0x256c2bf83530a36 0xac418c868f143e 0x284c0a2875511b6)) (q (w 0x138c08787ef0fae 0x18143f585530dfe 0x18943ed83dd0c12 0x1b2c3f486f715de) (w 0x1bfe27285aa8c4b 0x2ae2307c60f0bdd 0x1a4c3aa82b1024a 0x126417585f30e4e))) (q (q (w 0x284e3f786090fae 0xdfc1c189b90fb5 0x1f4c2d68adc96b3 0x2af42e485ef09ca) (w 0x1a2434587290e3e 0xeca5adc553062a 0x6f41cc81db03b2 0x2d6c16b8253059e)) (q (w 0x1c625adc7e908e6 0xb044bc808f008e 0x187438f80ff0202 0xc54344868b11da) (w 0x2d6c3ea80c505be 0x1f6408c85c90fa6 0x1fac2a985930f7a 0x1fa45ac87ef0562)))))) (q (q (q (q (q (w 0x2845484719876a 0x2af4376847c9523 0x24cc22984e507f6 0x2a4405983590142) (w 0x137c5ac87eb0fca 0x1bb636587e915de 0x40416b80b301ed 0x1bc4349864b062a)) (q (w 0x24cc01d84e5157a 0x26e41a983ab0786 0x1e6c08c87190fb6 0x1d541588b590dda) (w 0x1fbc509877912b6 0x137c27084db0fae 0x1bdc57787e50c12 0x1fa43f585530c4a))) (q (q (w 0xfec2d346258d96 0x189630286248ddb 0xf5438ccaa10771 0xfec37f4a138082) (w 0x18043f846ff848e 0x91c49446258c4a 0x2a462a98a369253 0x1f52550ca710a71)) (q (w 0xc543bc82df01a6 0x3443cd4aef9572 0x2bbc09281190ef2 0x1bc434987550562) (w 0x2c641bf84e50a72 0x256c2068aab090a 0x1f5c3f887eb0aa6 0x1fbc30486010c0a)))) (q (q (q (w 0xce436587e90fca 0x1bdc31287df094a 0x1b2e1ac84528c4b 0xc5237bc6930629) (w 0x1b1423c4aef963e 0x2d6e2e187ee963f 0x2a843564b5d8fda 0x154c1c186be9543)) (q (w 0x2d86360847896bf 0xc6a5b1c6af0779 0xc525b2c7270d26 0x17c25b3c0ff11de) (w 0x16bc24c82eb1352 0x76c2b949a98252 0x11425b5c54f16d3 0x1a7c37a4b6d811a))) (q (q (w 0x12c0854b6f8aba 0x156c2ac89b696e3 0x2dd6279893296e7 0x15f25bbc71f0bdd) (w 0x188c36e4b798aa6 0x2cc2434b7b8d8e 0xdfc059848896fb 0x2e061fd844c96ff)) (q (w 0x2e0e18c861f0b05 0x2e1605c849908f1 0x114a5c3c08b01f1 0x125c34f4b898022) (w 0xd1419784049717 0x20430c86a70d72 0x237423a847b004e 0x2e3e3f28166971b))))) (q (q (q (q (w 0x10125c8c12d1375 0xe0c23a46b58d6a 0x2e561a288dc9727 0xcf25cbc6190d4d) (w 0x11d25ccc4bd097e 0x13b41fd854706fe 0x1a4c3594b9b968e 0x1a9c0408618973b)) (q (w 0x11d423d8b9f8052 0x147c1c1853d172a 0x15442b38b0d0fd2 0x2e861e887bd0fb2) (w 0x2a825d1c33908e1 0x1a943708b9509d2 0x27d2550c6530d3e 0x4cc18a4b958346))) (q (q (w 0xcfc1fd844a974b 0x2ea646e8475174f 0x15725d5c4110895 0x14a42884bad8de6) (w 0x2be43f74baf869a 0x13b41a685109763 0x2ed61998b409767 0x2eba5dbc3830fd1)) (q (w 0x2eee2b38bb989da 0x2ef61ac817d0a31 0xd141db4bbf89da 0x11d423d8b9f1783) (w 0x246c3f483830a7a 0x2c341ad834d0a36 0x1ef43ec85511742 0x2e6a5cfc7e707a2)))) (q (q (q (w 0x2e8623984ed176a 0x1fa41c18b8d1575 0x26ac3948b9f1742 0x171c36687e713fa) (w 0xf4426885c512b6 0x1fbc1da87bd0fb2 0x2e365d88b5b0fda 0x17b25cfc60715f5)) (q (w 0x2e7c2694ba18b6a 0x10141978bc0976b 0xc30886b70d4a 0x11ec23a80270102) (w 0x1b344fe89ab0772 0x251c3ea432f89a2 0x17c416f853f05ae 0x2c643eb87f109ca))) (q (q (w 0x1ca438f86070bfe 0x106c5da86cd0d9e 0x2041fd86b5082a 0x1f9423d84750166) (w 0x1fa41c187d90fc6 0x26ac3f687d3177e 0xf245cf84d30d9a 0x1fa41c1832f079a)) (q (w 0x171c3f387d3177e 0x1fac2e285c912b6 0x1ef43ec8bb1171a 0xcbe5ad87ed0fde) (w 0x159a20ac4ed0a8d 0x2f041c187e91766 0x146c28f86530d4a 0x1f643f185510afa))))))) (q (q (q (q (q (q (w 0x237220dc7e7086e 0x2d041bf83331656 0x1ade1da84ed0a8e 0x2eda3dec60315f5) (w 0x1f9c20d8bc10d6e 0x10dc23987ef0fca 0x194c35287eb07a2 0x168a20dc7d90fc6)) (q (w 0x145a3eac5bb0812 0x17fc3f84947869a 0x2cb257dc32f0926 0x1fa44fe891b0df2) (w 0x1f9c3f68aa11782 0x1f8c32986a507a2 0x16f42d24b2b8fb2 0x2e3c5c6c24f0b7b))) (q (q (w 0x13b448d85690a5a 0xd3459583830fd2 0x15443f387ed06b6 0x266c3de84d69657) (w 0x2a8428f857d0e06 0x2cac2b387e90706 0x1fb43ec87e30aa2 0x1fc4247849116b6)) (q (w 0x17145d8832f0926 0x17243e985c712b6 0x2bec3f583d10fde 0x27f450f841a8acf) (w 0x1ef426b86cd0da6 0x106e3f583d106b6 0x1c0e3eb82d715dd 0x16ec3f1c59b164d)))) (q (q (q (w 0xcfc49987030bfa 0x1adc3f4838315ca 0x1b64366869313fa 0x106c30187bd09ae) (w 0x2bec3f583d10ace 0x2ec42e2895b0fce 0x1244249848f0fe2 0x2d6c3f6832f091a)) (q (w 0x13343f787e508e6 0x1a6c36484a0865f 0x158c1c785468837 0x159e1d580688943) (w 0x103434dc0a50d95 0x1f9c3e987ed0d6f 0x1fbc2e285c90b86 0xcbc3ef895b0d93))) (q (q (w 0xe8c1cd8538865f 0x2a862068b048737 0x112a373c61b0dcd 0x265c2694aef869a) (w 0x26742694afb8be2 0x1bdc36c4b2b862a 0xd4428c4b5b85be 0x3fa5d9c17d173f)) (q (w 0x2e425dac08d0c96 0xe9c5a04bb785ba 0x11425dfc4ed082a 0xccc5d14bc386b2) (w 0x2f164d280fe9747 0x169c5e3c0b3137d 0xabc4ba4bc9890e 0x86c1894bcb8436))))) (q (q (q (q (w 0x16dc2da8b73055e 0xb4a5e6c5f30be2 0x15f25e7c2f3036e 0xd345d545598ab2) (w 0x2942284bab866a 0x17243f387d3069a 0x189423787ef0b8a 0x1f843f3c95b16ba)) (q (w 0x94c149432f865e 0x2d865b080fe97a3 0x12bc255c4ab0679 0x153c1d88b68895f) (w 0x19840d84b698a8e 0x2845e146618c9e 0x2f561a7845097a7 0x2f5e1dc86ab0b01))) (q (q (w 0x13544cbc9970be5 0x95a5ecc49f05ca 0x2f6e14d829904de 0x2f7e04f8bdd82fa) (w 0x151a5f0c29d0631 0x2945e14be38ac6 0x10b41d688e097cb 0x2f9e16f831491c3)) (q (w 0x2b625f4c2df062d 0x26bc23c4ad9871e 0xc141838b8e97d7 0xc1e16f89ba860b) (w 0xb3a51aca350be1 0xc1a5c7c253036e 0xaf429f4bed8266 0x27f44d58ba897df)))) (q (q (q (w 0x1bda5f8c6cd1753 0x24407f46f785ae 0x2fd6046845297e7 0xb425fbc3ad0679) (w 0xf445bc4bf984a6 0x2fee1298b1696f3 0x18525fec0fd08f1 0x13ae2758bff8d2a)) (q (w 0x42a600c3530a21 0x1e6c39880530daa 0x1b56087811b0262 0x1d52398c4271261) (w 0x76c0dd4c038daa 0x247e1aa891e980b 0x1222603ca9d0b01 0x342294c09895e))) (q (q (w 0x1b344d5847507f6 0xdfc3aa86d509a6 0x1f6c1a989b90786 0x1cc2605c455065e) (w 0x302c48f4731885a 0x2f8a605c32f0fb6 0xdd44994be3871a 0x303e19a84c2981b)) (q (w 0x186a601cc0309a5 0x25ba608c2150436 0xdfc1e04c1384b6 0x2af45988474982b) (w 0x1a7c38385b89663 0x305e1d38a848e0f 0x306658683c716b1 0x13b448d8c0d1815)))))) (q (q (q (q (q (w 0xcbc3ed83530fca 0x176460c8b309817 0x1ca438f85ed0b5a 0x154c36686cf1356) (w 0x1fac60587e91806 0x1f845ae87ef0fe2 0x2bda598c32f0fb6 0x302e5668c03814a)) (q (w 0x2cc4606c7df081a 0xcbc3ed87ef16ba 0xe445844b3192b6 0x2cc45764b09881a) (w 0xddc48f4b318fde 0x13b448d893306ea 0x2d5a60cc3530fca 0x2d5e5ac8475014a))) (q (q (w 0x1b5447e8ad70b4d 0x2c9c3aa879b0b76 0x2b341b9808d0146 0x2b5e1a987e11692) (w 0x236c18c85e11685 0xdfc3eb83c5009e 0xfec23a86030f7a 0x26ac50f8b5715ae)) (q (w 0x1b3436986930c96 0xd4c5ae87e10db2 0x17243e9832f0fb6 0x2d0c3de84d29687) (w 0x30643f48c0d0fc2 0x2d7459887ef0fd6 0x2bb44ad832f0fb6 0x1fa63f08bb10fde)))) (q (q (q (w 0x296a598c38d077d 0x166c6004a5b87be 0x241c36c459b9692 0x2d0e1cb89b8920f) (w 0x2eec5dc8b9b0fbd 0x345664b579612 0xf0c5ab8b43081a 0x10245a34b5786a6)) (q (w 0x2bb25a3c7e5067a 0x134c36689ab16ae 0x1f845d187550daa 0xcbc3ed87e916ba) (w 0x13ba36ac4550fde 0x102421785a31816 0xf7c1f2833d168e 0x1fa45ae87e50daa))) (q (q (w 0x256c3f7832f0fb6 0x247c2048a5a87bf 0x2c2a36ac7e51692 0x1b545764755868e) (w 0xf7c4ac832f0fb6 0xf7e3f787e916ba 0x169236ac3a71529 0x2a7426b47e9848e)) (q (w 0xd5c1e249598afa 0x2d5e0d7853e968f 0x1fc424986c90fbd 0x2ca2364c7e107be) (w 0xd5c28b4b5982fa 0x1b244ad4b9b82fa 0xf9e1f388da8d93 0x24ca5d8c4270821))))) (q (q (q (q (w 0x26e25ddc51106ee 0xc142fe83af0752 0x24cc59385a112c2 0x17fc3f283330672) (w 0xf9c2c0430586a6 0x17f42048551067a 0x192c50f870315ae 0x135c36c86d30d26)) (q (w 0x1f941828b43078e 0x1f7c24a8779091a 0x1fbc30187e107be 0x1f6c5ae8c190fd6) (w 0xc1636485ff065e 0x166a1f3c7e31265 0xccc5a1837306ea 0x1f9418285bb07ce))) (q (q (w 0x2d742ff8c1906a6 0x2bdc19787db0d92 0x1fbc3f08af90fde 0xc163f78aed12b6) (w 0xf0c1f3c3c715d1 0x234050800d0f36 0x166e0598353159a 0x11c41a38c0308a5)) (q (w 0x1fbc2cd84ef0faa 0x103422a84871262 0xf7c24687e11542 0x1f6c18286c916ba) (w 0x160a182c95b065e 0xf6c263832f953a 0xc143de86c8868f 0x26bc16143058fc2)))) (q (q (q (w 0x166e123829287bf 0x131a182c7e70609 0x135a2ddc3db180e 0x66c297432f865e) (w 0x16d45b946c986ee 0x2ec23c47038b6e 0x1e6e27689328ef3 0x6e40ff817b09dd)) (q (w 0x1f6e1aa84508f7b 0xd5440285d10ff5 0x1f4a3efc3c306ae 0x1f86101820f03fe) (w 0x14743f1c5171009 0x1b4c50f85830a36 0x1ffc40689cf09ae 0x1dec24f880e8fcb))) (q (q (w 0x1ccc40481370bfe 0x1dea3f3c3d307a2 0x124c24a880f05fe 0xc1e24983068fd7) (w 0x135a3f7c90b12bd 0x2032485c2b1120e 0x26be18a895b8562 0x2b5e40684690ead)) (q (w 0x72c1d0842104c9 0x72e07280e3030e 0x201a132c5ff101d 0x10862a885530a96) (w 0x83440486070fe9 0x10ec26b4aed8422 0x127c581443b8776 0x1a4c4ad8ab895ef))))))))) (q (q (q (q (q (q (q (q (w 0x1fd424f84d30db2 0x4dc09e87570ef6 0x2c0e234880c95f3 0x160c473851b0fc5) (w 0x4bc18c868f143e 0x1fe439982b107aa 0x12c00780110eae 0x83c40681e700b2)) (q (w 0x18243fa86051012 0x239e2e2880c8fc7 0x201428b837708e1 0x114c228842711ce) (w 0x1f8c006800f0022 0x28023f1c95d0ff6 0x11342298455067e 0x2d760dc82d491cf))) (q (q (w 0x1f4a601cb0309ad 0x28823f1c7e300ae 0x135c40286d30a3a 0x2c14229845506b2) (w 0x180430181489443 0x301e02f87e30216 0xb942f885af1019 0x35420687f31016)) (q (w 0x2cc1fd84790ffa 0x203451088089817 0x302c0a4810f0c0e 0x1b3436789ab0e3e) (w 0x43c3ff849f09aa 0x1dec02f87e30216 0x2012510cc07101e 0x287c2c1851d06b2)))) (q (q (q (w 0xbac158831b0d1e 0x2034404875708a2 0x182430284e10fea 0x1f8c085810f1442) (w 0xc6e603880f0ef6 0x1ff420685cb1015 0x13843ff849f15aa 0xfec228880508aa)) (q (w 0x7fc541801702f6 0xc6c1018aed0fa6 0x2cc3bd8c07101e 0xc6e3f1810b021e) (w 0x1f4c0ff817b0e29 0x2fa2510c20315da 0x242a603c493133e 0x1d5c510880d08d2))) (q (q (w 0x4ec09c87ff0fea 0x1f8c085810f0636 0x1dec06887fc8637 0x302e00981fe9443) (w 0x30361018aed0fa6 0x1fe260cc0a112bd 0x306e1bf8383078a 0xf861e283e1072d)) (q (w 0x18044074c1d8786 0x125424c87ff183f 0x308e17285f29843 0x1d5c0878693135d) (w 0x4dc3bd87f305ba 0x3064085813d0fea 0x1fe24d7c7330fc6 0x11a426987e70fbe))))) (q (q (q (q (w 0x1d5c60183c7101a 0x42c087896b0ffe 0x1b6439987e31832 0x24e24d7c0d5135e) (w 0x2a341aa8451084e 0x83c4a187d2984b 0xf0c60e83ed1012 0x2be413249438406)) (q (w 0x250c00b87e11012 0x200c61287fb08ba 0x1d5c09e87f5021e 0x1f8c4b587ff0216) (w 0x20342348af884cb 0x20244a1c5ff101e 0x1fd408787e30fc2 0x250a3f0c757027a))) (q (q (w 0x25ac3ff8757021e 0x1ccc3f18c190216 0x201c60d847a9287 0x7f436681b91356) (w 0x83c1e887d31806 0x1fe400b89431012 0x43c05980db04ca 0x80c3ab813d0fea)) (q (w 0x1f8409b877b1842 0x25ac3ff89af0ffa 0x1ccc3f18c190216 0x25ac56b87fe84cb) (w 0x1f8639987e31832 0x1a4c40682b10631 0x30843f084d30db2 0x99409b877b0eae)))) (q (q (q (w 0x25ac3ff813d0fea 0x3064085810f0e66 0x2c0c5db47e18fc6 0xf1c3ef87f90fce) (w 0xc5c348899b1806 0x1ff406a87f305ba 0x4dc3bd87570fc2 0x1ffc09e87f504ca)) (q (w 0x42c087873312d6 0x273a132c7e31832 0x200c1e987f9184a 0xc6c13247df899a) (w 0x9943f187df139e 0x25ba3efc105099a 0xb04109821904c2 0x1f8616f8bed0be2))) (q (q (w 0x203440482b1121d 0x10043f0880f0bfe 0x1fcc3ab8ad50806 0x9940598801019e) (w 0x1c7c36c86230d26 0x5243ef84d30d9e 0x1334132805f0ff6 0xf4c18d4149861a)) (q (w 0x200c0a48c250ff2 0x41608282650fc6 0x87c0a4c907098d 0x203440484690562) (w 0x124c40785ff0eae 0x1ff2082c265020a 0x99402f810514ee 0x1fca02fc30d099a)))))) (q (q (q (q (q (w 0x2b7c06a877b176e 0x1f8c132810b181a 0x2240178158820b 0x2bc05582a7055a) (w 0x183400d862b00ca 0xf4c1c283810c2e 0xff41bf83c50ff2 0x1ff456a847b0806)) (q (w 0x18a431b89ab020a 0x1fdc26986d90d9a 0x23405988010f7e 0x117400a8265181a) (w 0x42c3ab80a10ff6 0x52200dc7e300be 0x17fc40688090562 0x9946068493101e))) (q (q (w 0x1d5c05087fb08ba 0x6c3f1805f0216 0x20244cd84c6805f 0x203c18b85ff0d22) (w 0x1dec3f9849f05ba 0xbc3fe8adf01aa 0x1fec3ab845d0036 0x17c0858c0d0142)) (q (w 0x288200dc2650fc6 0x2dca017c49f0926 0x1d5a02fc51f0a42 0x8740ac8617010e) (w 0x1094135805f0b06 0x38c2f881d3005a 0x1dec1728bd901ca 0x1fdc06a80d10fe6)))) (q (q (q (w 0x203405988010f7e 0x1b4c50f86d90c7e 0xbc26a86cf0e3e 0x20241ed8603101e) (w 0x99400d87f50c0e 0x97c2cb896e805b 0xb1407185f10106 0x5c60d406585ca)) (q (w 0x1943f981b9100e 0x1f4c0ff81fd0346 0x80c5768217043a 0x188c31f87e31002) (w 0x11ec367871f0db2 0x2cc01687fd08f2 0xf6c26a86cd1356 0xbc13286071012))) (q (q (w 0x6c3fa8603101e 0x202c1ff805e80cb 0x20142f8841505da 0x154428f851d0e06) (w 0x1efc3fb85810b06 0x148453d88071002 0x287c40680650b06 0xdfc367871f0da6)) (q (w 0xb43fe847908f6 0x135436689ab0166 0x994303880907b6 0x1fd4301880f005e) (w 0x543f2402d8036 0x42c60680a10026 0x1f8c016877b0272 0x181c40483db099a))))) (q (q (q (q (w 0x6e00d87f504ca 0xf5424184210b01 0x309427087f9160a 0x1f8c40180a10216) (w 0x202410f8601101e 0x18243fa82650c0a 0x287c16181a312be 0x2fa4344868f0c3a)) (q (w 0x3443f9877b05ba 0x180440780b301aa 0x9943028809043e 0x6c3ff86090fea) (w 0x108416685a6805b 0x17cc1bf83fb0b5a 0x1c7c23d84790be2 0x1a24345880b1356))) (q (q (w 0x87c05983171352 0x37c06d82eb1842 0x2024300880f101a 0x18243fa82650c0a) (w 0xb43fe801b0ffe 0x4ec60c810a805b 0x1ffc3f1802d0ef6 0x18243ff401b8036)) (q (w 0x1d5c09781310fea 0x43200dc2650036 0x6e3f1801b1832 0x17a2016c61f14f5) (w 0x1fc4b7402f8a4a 0x11a41588b2a80bf 0x21e49681ec80cb 0x22605e80c10c31)))) (q (q (q (w 0xaa4055c2e70629 0xc5413385f0820b 0x82430a414985ce 0x29545f441d3840a) (w 0x1514100421785be 0x185a10ec17b0a32 0x11da12fc0bf0186 0xcf2132c4d5135a)) (q (w 0xc52133c4b9096a 0x562135c2d9054e 0xb52162c2050412 0x186a176c2d304e2) (w 0x109c2d1431b855e 0x1340ff4381885e 0xff60498756870b 0xffe09a820d180d))) (q (q (w 0x29fa200c4ed0701 0x29341004403885a 0x8c40ff442183fe 0x14960b7851288ef) (w 0x18ae26989ad08e9 0x153c2a483a90725 0x1f7e4ff83b88e07 0x2daa3f0c00b00d1)) (q (w 0x17b23f1c41509da 0x4422845e58bca 0x5bc0fc47e58216 0x241e36684d28fcf) (w 0x3cc07a81e30071 0x243e05c81008073 0x29d24a1c12b0eed 0x1a0e1728a270d06))))))) (q (q (q (q (q (q (w 0x26a61aa804f0785 0x26be1ed89f314e9 0x11424e7c3e5077d 0x6ac4a649f38026) (w 0x10b4243494d94f6 0x295418b4a21867a 0x2936138830a944f 0x2fda52acbb108a1)) (q (w 0x29de24584890852 0x95253fc15b037d 0x2b5e2d585a304e6 0xf0a517ca2f0785) (w 0x155c2f7498f931e 0x2be620685aa95db 0x10342d182730b55 0x7160e28a4084e7))) (q (q (w 0x103413982550b55 0x28865558a209607 0xb610f802d17d1 0x205a5b5c1790531) (w 0x2dce16b82df05a2 0xb0a5dbc1330ec5 0x4a418b4bed94a2 0x109c2284bf785ba)) (q (w 0x1d02601c355151a 0x83c106889b07da 0x294652882be981b 0x30162a78c050a8d) (w 0x145a60cc6eb0a79 0xd4c28c4c1b86ee 0xf041b68a76983b 0xd3419e4a77878a)))) (q (q (q (w 0x29ec54e84d89843 0x183e307857e89b3 0x13f427f8c011149 0x2d461078b50984f) (w 0xd4c53e898f1599 0x109c2228938931f 0x24b649681ea9853 0x1142615c37f0a7d)) (q (w 0x1e42616c37706e2 0x11c42284c2f85ca 0x3c00885189863 0x30d61a684509867) (w 0x1d5261bc2d71491 0x2fa23aac33312fa 0x27c086497d841a 0xafc0b4859a9873))) (q (q (w 0x166e338862303d6 0x29ca61dc09f0531 0x164512434b8696 0x30f61a48c1a94e7) (w 0x5aa547c169151d 0x31063088c3f8cb6 0xea62a483a90a9d 0x1cba516c20f1459)) (q (w 0x1cea621c0430092 0x310e62187a5007e 0x31163fc85d310c5 0x311e3ff85d3112d) (w 0x2562624c3d50b05 0x1f7c26b495987a2 0x47c39b47df87a2 0x1222625c8330f42))))) (q (q (q (q (w 0x1fea626c38f094a 0x2012627c5d10ba6 0x313e62788770baa 0x134a628c0cf020d) (w 0x15942a44c53893e 0x27264e488808acb 0x203a62ac5d11179 0xee262bc8c30ba6)) (q (w 0x315443d4c5987a2 0x20b402487a098ab 0x3176458816698b7 0x317e113822102cd) (w 0x42a630c81f02cd 0x1b6c1dc4c6380ae 0x3c0fc46db88f6 0x1ebc0b34c6583fa))) (q (q (w 0x12645b28a7498cf 0x59a5b2c2eb0252 0x260c4bb4c69906a 0x15c0ff4c6b8b4a) (w 0x1462637c22518db 0xd044174c7189da 0x13b42894341906e 0x31d613a82ce98e7)) (q (w 0x31de0cb819303f1 0x108263cc429081d 0x152263dc201036a 0x29ac1694c7d8ad2) (w 0x9bc63a4a6b8366 0x65c0c981f698eb 0xf4c1ed886683ef 0x124c24a879698ff)))) (q (q (q (w 0x320620680da8f2f 0x320e3ca84690e9d 0x321644884690ec5 0xee2643c26f0535) (w 0x1b8c2744c8993fa 0xe0c1db4c8b8c36 0x32361c183b8876f 0x323e541801714a9)) (q (w 0x324605080570219 0x11d419f8b630d85 0x324e0bb829a96c7 0x2e2264ac0a10215) (w 0x35452ac01114aa 0x1e1c24f8892992f 0xbe416747978f2e 0x1c0e0dc87029933))) (q (q (w 0x1322376c5ad0dd9 0x288a64dc333066a 0x4c42dd47978f2e 0x5ec0ff4a2388d2) (w 0x2af264fcc33193b 0xfd419e4ca194e2 0x3460543f187e2 0x302e0da856487eb)) (q (w 0x1352651c4690ea1 0x6fc63b4ca587a2 0x14742bf4ca782b6 0x2fae05d8bea9953) (w 0x32ae3db85cf0f39 0x1ea2656c1330ea1 0xe0c23d4caf8706 0x32ce06984869963)))))) (q (q (q (q (q (w 0x67c65ac3770a5d 0x5ac0aa824a996f 0x1fc30b865d0cea 0x18740f582bf0586) (w 0x6ac18986891222 0x7b401382c282ab 0x55434489110c3a 0x14ea0aac1ab0626)) (q (w 0x124c3d44cb98356 0x1ddc09387509977 0xddc1b7891a997b 0x33061ac89da997f) (w 0x1eaa661cc6b0529 0x260c2e04cc58c0a 0x5f44ee4cc78b4a 0x330666084ed0a32))) (q (q (w 0x62664c3750a5d 0x332e02b809f02ee 0x227a22fc45b08bd 0x333622f877308ba) (w 0x21fc497c92f10e1 0xe0c4644ccf999a 0x334e12b829299a3 0x1ec466accc10f6d)) (q (w 0x1d4266bc5c50b86 0x6540ff4095812a 0x4445f94cd98336 0x13bc0b7816697e7) (w 0x19640b54cdb89fa 0x1cbc09a87aa99bb 0xf443fc496592ca 0x1243fc4cdf9012)))) (q (q (q (w 0xff61fe87fa99c3 0x100a3fdc3d109ad 0x2594625440388de 0x117e22f892e92cb) (w 0x2c62497c0a51925 0xcac35a4b19942e 0x1c1e27d87068d6b 0x192625c00d1711)) (q (w 0x87c5b240658266 0x15c60ed857096cb 0x26da649c17717b5 0x266c2694ce383a2) (w 0x21b41e9874c99cb 0xadc15a816699cf 0x33ae1c18a3699d3 0x29d2676c00d0531))) (q (q (w 0x14ea677c6cf0e3e 0x49c3bf4cf18aa6 0x144c5cf852e99e7 0x146c19f8a0c99eb) (w 0x230c28e88d499ef 0x33ee0dd854899f3 0x30ea373c6e70a4d 0xf5442e4cfd82ee)) (q (w 0x1444b54cff8e82 0x3406098875092d7 0x340e2a483a90ae5 0x16ea682c8b502cd) (w 0xe0c23e4d078aa6 0x342e1c1853e9a13 0x17c22d4c5bf0b51 0x28722dfcb85136a))))) (q (q (q (q (w 0x31aa4dac161037a 0x5cc2774d0d84a6 0x94c5e88d0f998e 0x344e25c8a8a9a23) (w 0x59a674c4fd19d1 0x9340b34d1589fa 0x1d241ea88689a2f 0x194632886849a33)) (q (w 0x168a342c05b168d 0x33bc6524b47881a 0x346e069848899df 0xb5416982fb1a2d) (w 0x347e02682009a3b 0x2a12690c253059d 0x2a16226845306de 0x13bc691c3590a2d))) (q (q (w 0x33b60078cec9a4b 0x349e68181e10a91 0x33d2694c1790525 0x5cc68b4d2b82fa) (w 0x1ec2696c2950532 0x1bb42f848e991d2 0x17143d846ed88f2 0x34c605282989a5f)) (q (w 0x1edc699c5c30f71 0x1edc66087b29a6b 0x31d463b8d149a6f 0x34e63b4816698ef) (w 0x59a69dc4410205 0x34546634d3d9152 0x21840b34d3f856e 0x350e05b87869a83)))) (q (q (q (w 0x258a6a2c10112aa 0x29a260cc1ab1832 0xe0c4414a698356 0x142c1dd4d4790ba) (w 0x350e0628d429a93 0x2c126a5c3831561 0x10c4344a95952a 0x26c04887609a9b)) (q (w 0x35462e9876a9a9f 0x20126a9c5d31111 0x201a6aac5cb0b9e 0x1caa6abc7f30356) (w 0x2032093c12b024e 0x202a095c8d10b9e 0x4ae09585c30b92 0x227a6acc5c30ee1))) (q (q (w 0x357644e8d5b8b86 0x357e05d80c50eed 0xff26b0c5c31121 0x32343fc43fd9a9e) (w 0x46c3a04d63900e 0x24944aa4d65822e 0x22540b34d6783da 0x27864f081ec9ad3)) (q (w 0xee26b5c8a502cd 0x209a4d0c1ed1342 0xfc6b34d6d8b86 0x2aac54284869adf) (w 0xddc46b4d71881a 0xdcc46b437186e2 0x305c550436d86da 0x10342438a7906e2)))))))) (q (q (q (q (q (q (q (w 0x329402486fc9ae7 0x35de02483bc9aeb 0x31f26bcc2510b79 0x2e3c69f4c7d836e) (w 0x41a6bdc31d056a 0x4260848d7d801a 0x1d926bfc20f062d 0x46418a4d818232)) (q (w 0x161c6934d838542 0x3c4c445878a92 0x262604f82950536 0xafc16080290361) (w 0x2636024898c9a4f 0x3d407880330981 0x83401f8a149b0b 0x293c46d883a9b0f))) (q (q (w 0x293e578897491b7 0x32e2578c1970481 0x6641204d898aa6 0x1ec20ccc06d00d2) (w 0x7e26c5c76b0232 0x16fa6c6c2cf0516 0x169a2dfc2eb0932 0x5845494d8f84a6)) (q (w 0x36461ef847a9527 0x5526c9c9bf0535 0x17242e282d90552 0x7840364d958b86) (w 0x5a467a406d83ca 0x68c0dd81eb02b6 0x79c27689f51b2f 0x21fc667890a9b33)))) (q (q (q (w 0x402485c76110e2 0x35ba6cdc0c5007e 0x151c43c4d9d8356 0xdfc27285510a66) (w 0x367e04f81068a67 0x16dc2754da181a2 0x17cc0e684eb8b5e 0x126c34f4da38be2)) (q (w 0x369e1588ba49b4b 0x151c6d4c39110dd 0x2cf61738b3c9b57 0x338a6d6cda70ec1) (w 0x338e2c1857f07ae 0x15626d7c0cf0211 0x161c632455987ae 0x27c0854db18372))) (q (q (w 0x216439e8053027a 0x21c42c183d107b6 0x36843c240538c12 0x3686249849f10de) (w 0x1c226d9c253102d 0x2fec4e347099822 0x23926dac603053a 0x28f45f44db78a0a)) (q (w 0x127424d86a09b73 0x1fa62d687e89b77 0xafc0e081a31a05 0x294c4ba4d279a4e) (w 0x365c2a44a5390fe 0xe7434f4d978c0a 0x15fc2c085b50a3e 0x365c2a885ef0be6))))) (q (q (q (q (w 0x1a3c488871f143e 0xa4a6cbc6890d16 0x349c0bc824718d6 0x21e443b84e50fba) (w 0x36dc27386e30cca 0x19940f38d968ccb 0x21cc42286890c3a 0x21e42f5887709ca)) (q (w 0x21ec6db84e70dc2 0x349e40b887f0c0a 0x365e2f7859b0e4d 0x205c16f8d2714a5) (w 0x21fc2e1887d12be 0x349e6868bfa94a7 0x257c2e1887d14a6 0x294e2f584e510fe))) (q (q (w 0x369257ac46515e9 0x93c4a74da5893a 0x146400881fe9b7b 0x26440bc858b1b7f) (w 0x13943ee860b12be 0x37062f58db710ee 0x16642ca8a61057d 0x1c7c344861d09ca)) (q (w 0x5fc4a745958d16 0x68c0d2856509d6 0x1694123824f057e 0x13943e288730b5a) (w 0x7040dd44eb90f2 0x15441d185490aba 0x15d427585ef0be2 0x21f443f860b12be)))) (q (q (q (w 0x1c7c6e081e70b2a 0x1394344868b0c3a 0x1a8c37988790bd6 0x13ae40b8db709ce) (w 0x36e22ccca5103d5 0xc3440b82df09d6 0x21f2275ca5310e2 0x21fc4af85c31a4e)) (q (w 0x17ac27284eb14a3 0x18146d6887089d7 0x1992529c20f10f6 0x17ac6e0895f0c0a) (w 0x165443e86890c3a 0x12742ae459590f2 0x21c443f8da312f2 0x8140e9887b0c0a))) (q (q (w 0xb7c2ca820f0412 0x1a5418687c510e6 0x36dc27386a30de6 0x139e345871f09d6) (w 0x21dc27281791b7d 0x294c3ee45959b6e 0x139c43f895f0b2a 0x80c528881705be)) (q (w 0x139e2f584e509d6 0x13ae2d785b71915 0x7e22d7c17b1651 0x271a332ccf514fe) (w 0x28f418a829d1a52 0xfd45b546a3861a 0x271e0b581ea8de7 0x1992292c52b0a49)))))) (q (q (q (q (q (w 0x26440bc8cf50336 0xdac26b452b92be 0x14aa332c3d90afa 0x14c46db887709ca) (w 0x17746cb452b89ce 0x17242e18155053a 0x83c0d5887f12be 0x205c16f852b0fba)) (q (w 0x154c6db87c5108a 0x139452884e710f6 0x162c2ca452b8bd6 0x36dc43b84e51322) (w 0x186c3938aec94a7 0xa742ee82af0b36 0x170c2e48d9502aa 0x3682530c1ab05be))) (q (q (w 0x1c7418a85f1021e 0x261c30e87a70d12 0x16dc6638247057e 0x29840e982590552) (w 0x21cc42282df0356 0x21c427384e50f8a 0x13a434a86e30c0a 0x21f452987dd1b6e)) (q (w 0x14ac4af887f0b86 0x349c40b44e78bd6 0x257c2e1887d09ce 0x139e27285eb10fe) (w 0x33d40cd819f0de5 0x1394295c99102f2 0x17fc6db887714a7 0x29fe3448dac94c3)))) (q (q (q (w 0x5a4576c17f19e9 0x144c0cf8b109653 0x93c4a781730a32 0x36642b485f50b4a) (w 0x21f443b84e51222 0x257c53087dd041e 0x21fc2e185ff10f6 0x15a66db84e71102)) (q (w 0x23ac16d82d90635 0x271a18dc20f062e 0x21e40d581eb1652 0xc6c34489110ad2) (w 0x13943e28873102e 0x29843ee820f10ee 0x197c2ff887b12be 0x36dc2e184e90dc6))) (q (q (w 0x21c443f85c9147a 0xc6e27388810c02 0x24444e3817d15d9 0x17e416786890346) (w 0x36d456e82530632 0x83c32f8a3d0636 0x21f427487dd0dc6 0x257c2e485c314c2)) (q (w 0x17fc438887b10fe 0x139427388810c02 0x1e9a18dcdb710ee 0x15402e873d023e) (w 0x144c66c8cf489cf 0x17d61fe87a68ad3 0x36942f2c5e509a1 0x2bb6588851894c3))))) (q (q (q (q (w 0x16540d189c70fb9 0x56c0bf819b1a06 0x21dc272851319ea 0x17244af86070c06) (w 0x170c27486e30cbe 0x36dc18d882f10fe 0x257c6db887702fa 0x33d40cf8aec9623)) (q (w 0x16d42f44b298a26 0x15641ec869f08c2 0x15dc2f64c8b8b06 0x177c2ec8da509a2) (w 0x266c37c8c8b0a3e 0x19bc488871f121a 0x211458886690cd6 0x2204304887110e6))) (q (q (w 0x1b84303887b0c06 0x20bc43f85c309d2 0x271a2bbcdb70636 0x165440b87dd0356) (w 0x5fc0cd819f1a22 0x13942898cf502ba 0x257c303860310ee 0x1b8c32f887d0b92)) (q (w 0x20bc43f85c309d2 0x19ae43c8db70636 0x2abc50e842b0b81 0x68c0d5881715ba) (w 0x5a40bc87dd03d6 0x36dc43b84e50cd6 0x170c43e895f0c06 0x21e418d882f10fe)))) (q (q (q (w 0x17646d285ec8857 0x1be453d857f07b2 0x10ac33489110e3e 0x21cc42288790aa6) (w 0x180c440860910e2 0x13a4370860710f6 0xc6c417887f0b86 0x2c3c6d5442b9b6e)) (q (w 0x15442998da510b2 0x15fc1ec83d10f4e 0x280c37c858300a6 0x205c33489110bc2) (w 0x10ac5288b110aee 0x257c2e184e90dc2 0x36dc2728873108a 0x180c440860910e2))) (q (q (w 0x20bc43f860710f6 0x56c69540538636 0x6ac43c8d030857 0x205c17082bf0346) (w 0x964663824704a6 0x1f7410582070c36 0x21f427485950dc6 0x1f14439895f0b86)) (q (w 0x22046db887709ca 0x21fc303887b0c06 0x14c101831b105e 0x11946d245338c3a) (w 0xb842bc85f10bd2 0x331c129881712f2 0x81c275861b04b2 0x1b8437187dd0416))))))) (q (q (q (q (q (q (w 0x170c43e84e90b2a 0x1f14439884512be 0x18244388db709ca 0x181c43d86031102) (w 0x80c18d882f10fe 0x14cc38e871300a6 0x186c15587608a67 0x165437187dd040e)) (q (w 0x61c4af85c309d2 0x21fc02982030a66 0xc6c417860710f6 0x14e6db87c510e6) (w 0x2d2a155c52b11c9 0x25e42bf81a90b6a 0x287c29d839b0bde 0x1a2c34787290e3e))) (q (q (w 0xb7c4ba8a4f0d12 0x36a442c431b8aa6 0x30e43d38049018a 0x85c52480b30076) (w 0x144c43b439b85be 0x14ce0b4851b0a12 0x2ca22bbc41f09a5 0x1774307457982fa)) (q (w 0x15e447245958bc2 0x331a2f4c95f0aea 0x68c56e82531582 0x14c6c4853b102e) (w 0x271a307c5530bd6 0x1cf2335c6150cb2 0x34c3c2471380aa 0x21fa50ec2eb16e6)))) (q (q (q (w 0x2392560c87d0b86 0x2ca65608b1189da 0x242a5a5c5e910f2 0xf0a485c871147a) (w 0x5a428781ef0076 0x30e60278a2496e7 0x25d42f785dd10fd 0x1c1437d86930e3e)) (q (w 0x322e2a982df14f6 0x266c2c185df09ad 0x34463478691143e 0xc642f085e3065d) (w 0x21c443f8a3d1a22 0x322e64588810c02 0xb7c2a985950635 0x21cc422887f0637))) (q (q (w 0x10822cac0530f8a 0xf4442c817900aa 0x3052688c3db0e7a 0x6ac4b1853f0076) (w 0xf4442c8d110fba 0x2204300887112be 0x205c64583c70b2a 0xc4a2cac53100a6)) (q (w 0x1bec349871f165e 0x269c1894c158e0a 0x15fc2ec85e10bde 0x257c69082d7182a) (w 0x154c29d81a310fe 0x269e29884f300a6 0x1cf260ac1a31855 0xf441ed88591872))))) (q (q (q (q (w 0x21c44858c8b878e 0x16544d388810c02 0x1ca45a5853109de 0x16562f4882f1222) (w 0xba44378b8b02b1 0x17bc50e839d05ce 0x148428f82530bda 0xc6c2bf88170bb2)) (q (w 0x21cc422855314f6 0x179a18dc0530f8a 0x18044388a3d1916 0x21fc4af831b1102) (w 0x2d2c29884f309de 0x17a42ca86f90e3a 0x15445ca431b905e 0x157e1d1855e873b))) (q (q (w 0x257c4728b290a55 0x83c3ee857510f2 0xe122cac82f0636 0x2a4c0df45e982f6) (w 0xe160bc83849217 0x13ba155c2ab12bd 0x165429882ab0bd2 0x83c10f87dd0e7a)) (q (w 0x15d4417831b0406 0xc6e24984d48557 0xf441ed871310b1 0x14ec39486f914f6) (w 0x14c0fc81ff0346 0x36f414945958aa6 0x165419082270442 0x14ac43e8b2910f2)))) (q (q (q (w 0x257c47285c302f2 0x220430488710aea 0x1656155887f0c06 0x1c4e30c86a70689) (w 0x15439e845f098d 0x21fc304887109ce 0x2de467b83ba89cf 0x1be4273885907a2)) (q (w 0x1bbc39486b11336 0xec43c85530a76 0x7e40ff8b290346 0x14c4af81790a56) (w 0x220430488710aea 0x165410182ab0c06 0x127c3c244e791ca 0x165616b82f514ea))) (q (q (w 0x10ac0ddc1bb1a05 0x23944af84e70aea 0xaac3018b2914a2 0x6ac69088168857) (w 0x17bc0f582d70346 0x154c2bf85d90a66 0x1c7437c86f10ce2 0x10ac43c860f0e52)) (q (w 0x21fc2e1887d12be 0x180c44084e70fba 0x36945d045338556 0x15f42ac83d90d3e) (w 0x29822acc71d0df2 0x1c742ac857b0a3e 0x25e46d98cc68a3f 0x81c28f815904b2)))))) (q (q (q (q (w 0x1be438e897b0a66 0x183c37787291336 0x21c43e28873108a 0x257c27387dd0c12) (w 0x154c43f85c310fa 0x180c440842b10f2 0x369432e45338556 0x19c438e89c70bda)) (q (w 0x36240d586f10e52 0x76456545598aa6 0xc8c1908d3f1a42 0x94c3018bd1063a) (w 0x19a41bf8ca08af7 0x15ec2878b73077e 0x1cf42ac8817136a 0xf441ed85d910b2))) (q (q (w 0x29ec2bf83c707b2 0x14c439884512f6 0x139c3ee860910e2 0x17142e488e512be) (w 0x154c43f85c310fa 0x180c440842b10f2 0x3482299c5330556 0x14ec40b81a30b2a)) (q (w 0x1bec394871f1b12 0x182443880530df2 0x156630188810aa6 0x1c7428f897902b1) (w 0x362437787291336 0x30e228fc2070aa6 0x2de42be8859078e 0x22042a9860910e2)))) (q (q (q (w 0x1f7443c85590c06 0x28fc00a85168af7 0x205c2bd851b02fa 0x14cc108873d0a3e) (w 0x21e42a9855912f6 0x23942e1887d0856 0x21fc27387dd12be 0x182430188711102)) (q (w 0x1f1443988450556 0xd4419e42ab80a6 0x21bc2508c33043a 0x16942d685f10926) (w 0x68c15f82471306 0x21c443a89f50a8e 0x181c41782df0c0a 0xaac43d85ff1102))) (q (q (w 0x16140bd8512843b 0x876155887b043a 0x118423286b508e9 0xc1c24980c7073e) (w 0x68c4378217180e 0x151c2a4837f0722 0x181443888730aa2 0x2fa434489ab10fe)) (w 0x181c41785ff1102 0x1a8c2ab10f6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(13,12215115830),(22,309519165923712737481087778833),(23,62481017768964913116192491671568973864),(28,66498447071048940483936400),(41,14362107990),(47,282280554095039643588122443803),(50,4464548965583463874585),(54,8744693534779314937998),(67,1445681871819456526),(68,15089733922307694649371),(74,711616573571579927),(85,11806479192865420779552),(130,11806479223652350337056),(132,10738720922),(147,79171347030045),(149,1982646),(164,114859759342597481028821024),(170,1271288134118283426971757827006145081196797986),(172,14905419600110310195234),(181,1324114369164148775),(204,4868293345967603203088656224075916),(216,10994736874783114616842),(221,76171182131347188320944300),(226,2028404386888390116774549011972106),(229,212523165492200682788326650029407069528578917757329434),(233,117269494144196338226946082),(251,833262149740863630),(267,37781330205425513064038426),(270,63144699078108942595454821094296043579),(293,11289920813158069854226),(303,14942272563556993196059),(306,240188176272891670371462545434),(307,1026944424931295389),(309,11806208973589042167833),(310,128150416794022560659816468),(313,1094498968963571893),(337,4362543159),(338,864726316652879897),(341,14362222678),(345,36269877760486248263516184),(354,122105197422654854925770786),(374,102816485294234),(386,1425454),(387,309514329630174497402702397472),(397,12987070831177367158816),(407,34155991763778153507848224),(408,14794739153262386675778),(416,8486466149785069477952),(417,1468229558850879559),(418,1468229559387750471),(419,34155991763778151360233489),(421,132505044328590),(424,39050656730653231975721547639262937120),(438,1094495120404390089),(440,1094502817254269129),(448,133605831155925),(450,1040432131049119889),(452,12175256455500821782538),(458,8634067138824709456076),(461,2620628876266304925965884201131082175868125216),(462,1094503917570334763),(468,129207784546474),(475,12322906976431257542726),(495,1562782060006162458),(496,70730204169238078947467406),(499,63169953139549035506647062),(503,1085492869623087313),(504,1026944424327389329),(505,104576031414278396255133725),(506,11812593815),(508,72543814295617704243101838),(510,117659958239255),(511,309514329630138468605683425297),(512,1094503917571219669),(513,8412728729038447386839),(514,12470512451469814947858),(522,1094504467595583690),(525,2515266406971510306941989988876316),(528,1053944579131490446),(541,871610736541905742518072639502),(559,123159664599129),(571,1085463728604979342),(592,1085496717980950733),(597,8412710713539419504797),(599,1026942225773822109),(601,1139536065151606984),(603,990912328437964954),(610,1135030266232520860),(611,12987016787981636993041),(620,2535581007247682056356713288040480),(628,194621209362531),(629,2535600817310809674953263623241762),(631,15705358563),(632,16242229475),(633,16242262243),(655,11419330890557600452357785333550205835935274565666),(658,1085494518957334697),(659,13282196222757367775272),(661,1080990919330029743),(663,131957033337000),(686,13429734148749316948012),(687,2515288693821595332952751874785324),(688,1139543212648317098),(690,1085496717980573866),(691,62871706699349633019265160),(692,8855477611151066710158),(694,1135039063399416012),(695,1135039063399415980),(696,1080994218401956011),(697,1135039063399170220),(699,12987034802380415344672),(700,131956899332279),(707,1135036313881682090),(716,18136064235226508149735462),(717,1072111691360620170398830813226),(719,1139545412208287850),(724,8966135550450710519986),(727,127008761307311),(732,13724918087124272185396),(733,34156139337730741036646417),(734,1139544311555596466),(735,37783211917454912755327005),(736,138554908508340),(747,15053083658781287170102),(754,7708187196958688130282974519984208),(755,1020099166546597742856454406176),(756,127005405601937),(762,963870386419318807),(774,1751936541212688394),(776,1769950939722170378),(777,1787965338231652362),(778,14315123789751604543522),(779,1823994135250616330),(780,1842008533760098314),(781,15089887040847405711394),(782,3383611),(783,3023169),(784,3514655),(785,3547451),(786,1094498417932353582),(788,3547409),(789,29319845736440270149992480),(793,3449113),(794,3514649),(795,3547417),(797,3416349),(798,3514653),(799,3547421),(800,3023135),(804,66196252509633430609363084),(805,3547423),(806,14499591230488700059682),(807,14647165183078376472610),(808,11695686131284848214050),(809,14499591248083033849922),(810,14757935753601934344246),(811,133606032556210),(812,3186983),(815,3350823),(816,2150183021712667094620374800023562),(818,111234162421339913628229664),(819,1860013037537509390),(821,411078048925814595148352666896638757109794),(822,3481903),(824,3547439),(825,3186995),(827,14905509706191610757174),(828,15034138720),(829,2892091),(830,2744635),(833,309519165923766777377276010522),(834,127007486197935),(835,3579064710499651502097),(841,3547457),(842,3187043),(843,247613398103517356855681761290),(844,3187015),(845,127008023134391),(846,3219811),(847,14942313105852063088706),(848,15052993570294320398402),(849,6490943066150783559806292129751100),(853,3023183),(855,3481935),(856,3514703),(858,282280555275775397087943393298),(859,1094501717742641335),(861,3383639),(862,3318105),(863,37782916774058281973399612),(864,2842911),(866,3514715),(868,131957033476273),(869,127008023134358),(872,1589788262728417302),(874,1026942225236975816),(875,1040451374918820039),(877,27808651518889292021841934),(878,11585118278274758623261),(879,102266997989527),(883,2434149150677748454006948261855266),(884,2974017),(885,2973999),(886,7708172377343631389729685710012442),(889,1040432681274704047),(891,1950162546862784544),(894,1589788262728384526),(895,133597307232307),(896,32342381650910976496189482),(897,8670987648019868377263),(899,297140974714950986839901093940),(900,112736502093620529255030818),(901,100617260548239),(902,11806208973589243494429),(903,1053945129088696474),(904,109411771653769707727052827),(905,252565762575990229080561827850),(906,1884342),(907,34156139261156903793066016),(908,24181431311140196295327758),(909,101167351906343),(911,3416445),(912,133605831188693),(916,3383659),(920,1058466323519676623),(938,8634058129426230091926),(956,12765561280206010277917),(971,1135030266030686301),(973,73451099037217024275710150),(990,8375664079363223412878),(1002,1139544311555875029),(1005,118761685901462),(1007,34155733468823776722681870),(1008,7674741838959682371724),(1009,76171292834334579537576138),(1010,972895727750733974),(1011,1040428282691272873),(1012,133605830336563),(1013,57128644878783260614418486),(1015,13893165238),(1021,12987016787981637378080),(1131,1094495120471548102),(1132,8264925050529462878257),(1133,8855301942176215605295),(1134,12322934001327489499206),(1135,100954161383896490955063366),(1136,125359158403281),(1137,16107044967),(1138,1884374),(1139,532377691032703401500782886926),(1140,15436333086),(1141,11806425149669892284448),(1142,3383583),(1143,2629919),(1144,1445673074652561430),(1145,8855473062466563088465),(1146,126458870415449),(1147,1053962723422486682),(1148,1292568831210160160),(1149,131956428636249),(1150,10551947470165694996502),(1151,708167595791306944670606041110),(1152,15436029976),(1153,8855148803293056737310),(1154,15436873824),(1155,1855536378965327904),(1156,1292568830941724704),(1157,1053947878404726955),(1158,3449209),(1159,10551947455322220896270),(1160,3383599),(1161,8264979067335235330075),(1162,126458870571104),(1163,123159866671313),(1164,114363102445735),(1165,1094503917638443206),(1166,118761685827727),(1167,118761685909711),(1168,15436791929),(1169,16108011632),(1170,2482463),(1171,8486484160887862321179),(1172,100615380738099),(1173,1026937277300465809),(1174,1445681871819456550),(1175,118209782366383),(1176,1058466873409683663),(1177,8855477612254001168582),(1178,1053908840372248633),(1179,1026940026280878283),(1180,8412692695292820635790),(1181,15704342615),(1182,128658296479850),(1183,15436562490),(1184,1058448728514674830),(1185,5829873742162616893457),(1186,2515288693821595256373964144181282),(1187,1044962121573015718),(1188,16107044951),(1189,1094477526137757846),(1190,309519165923712734181814820878),(1191,963869287847886934),(1192,864744459064320017),(1193,12885614656),(1194,10551947470165694996494),(1195,86441775180659589822799886),(1196,34156139369260888915304480),(1197,819690870134980633),(1198,1491031),(1199,1753270),(1200,1040440377856114857),(1201,11142315338119512449038),(1202,1008911880251637793),(1203,127558852591791),(1204,1013423728900579470),(1205,1013406134097330321),(1206,1058470721632542810),(1207,282280554095039643588122443794),(1208,968374535870169230),(1209,1094498968695120022),(1210,11806479192865622130736),(1211,138554908508345),(1212,14020088512500382261301),(1213,13577348635934796931113),(1214,96718677547955175890878481),(1215,1364608281359892494),(1216,10551974489564368805902),(1217,133605831123122),(1218,2629947),(1219,309514328670813196232205615135),(1220,106115154460831),(1221,1445681871819423758),(1222,23878056036510077672480790),(1223,8523422700980246069390),(1224,1044962122311065775),(1225,1445673074652528654),(1226,19647258394216945615552526),(1227,1589839395187032124),(1228,1139513522008596634),(1229,3514721),(1230,2892097),(1231,1445708812874547232),(1232,24181431311148993462222862),(1233,24181431293134594952708110),(1234,1292586425543950368),(1236,118211460325521),(1237,3383643),(1238,2892123),(1239,2535581007247682056356711945732113),(1240,3416379),(1241,2580767),(1242,8633945524040772264110),(1243,2028448957264014187371642338213922),(1244,1040449725382910154),(1245,29319845722916825407553568),(1246,1026944424327389391),(1247,1414228693312036890),(1248,16912449623),(1249,16913186940),(1250,13825917006),(1251,747804643539490373091471999016),(1252,138552827887740),(1253,1040432131183337622),(1254,1139536064883155144),(1255,1085481323207401670),(1256,2892119),(1257,14315123807345938333762),(1258,1135006073687965820),(1259,14362820666),(1260,10603913246),(1261,14362591262),(1262,12215107614),(1263,16309330098),(1264,1589797059895312398),(1265,1589797059895279630),(1266,1058448728581857446),(1267,1062978718233223343),(1268,16241918016),(1269,12886392896),(1270,15033172023),(1271,15033876576),(1272,133055269830720),(1273,118761685827751),(1274,1094504467595583658),(1275,450584),(1276,19647258394225192422604814),(1277,1040432131049119886),(1278,3383631),(1279,2892111),(1280,29319698112943135964528654),(1281,3416411),(1282,1040449725382910094),(1283,2744607),(1284,1085494517078286505),(1285,1876182),(1286,1044962120432017583),(1287,1040432130981970062),(1288,8486340029205837258813),(1289,34155069322960886986653713),(1290,19647110820264355939139598),(1291,16309330130),(1292,16242098279),(1293,8486340030308973068315),(1294,542282421638229936092956074045),(1295,3481969),(1296,8412701705241055789210),(1297,36574175493945280184918033),(1298,127007553347726),(1299,19647258443765338347929626),(1300,11806208971939372072977),(1301,19647110820272602746191886),(1302,34156139369243293977493518),(1303,8634058125027915120782),(1304,1053962173465280654),(1305,34156139382775536758947882),(1306,37783211921949166198521888),(1307,4612172457219889520669),(1308,102816753819802),(1309,19647258443769736931311642),(1310,963823652343128097),(1311,1094477526070509718),(1312,247607957051759260403119570954),(1313,264949393987766175309473579026),(1314,11142315338119445266446),(1315,1008872843427455033),(1316,19647258394225192691040270),(1317,114363102060686),(1318,9298023808193931870364),(1319,309517654212968340240143417392),(1320,1135031365274132566),(1321,1080990916444282979),(1322,1089990971020722319),(1323,837765196256469035),(1324,990912328639144095),(1325,1085492868750647503),(1326,113810192195734),(1327,129207783759915),(1329,1058466322848465038),(1330,11142342353119804178449),(1331,3481963),(1332,32644945066126123295170586),(1333,842269349196808334),(1334,96218677321870),(1335,13355929156954310008879),(1336,3416427),(1337,127007553347743),(1338,14020088508102268911676),(1339,8412701699742960402574),(1340,1094495120404332698),(1341,13577366650333239574576),(1342,1040449725315760270),(1343,124527255171759239680499772),(1344,118211594215574),(1345,14430126247),(1346,8412710711340798935190),(1347,8412710711340798976150),(1348,864778549226750016),(1349,1026944424662982860),(1350,118211594543254),(1351,100615380688935),(1352,37783101309053012942479389),(1353,12886417581),(1354,8412710711890890293448),(1355,1026944424931451080),(1356,34156139261147557071765518),(1357,1094477526070542490),(1358,3023201),(1359,1094495120471548054),(1360,133605361385687),(1361,1094498968963555482),(1362,1058466322915647686),(1363,118211594494102),(1364,1292586425544015904),(1365,120410617782426),(1366,10551929440923711389721),(1367,1094498968359362743),(1368,27808651491856696322809878),(1369,309504657042854804172140847118),(1370,127007620407462),(1371,1292566082363932698),(1372,11806479192865420607517),(1373,34155733486843123370377230),(1374,13356005721448725102666),(1375,32342381650910976496230442),(1376,16242098262),(1377,1292586425275514912),(1378,29319698112917294823981070),(1379,23879015370781403396653070),(1380,10551803340134145040406),(1381,936845490254913676),(1382,1040449725517127830),(1383,12765709902292852490266),(1384,1013413832088191132),(1385,1562802403186245664),(1386,29319845736440270149648410),(1387,1094498968359354550),(1388,1139539913509396685),(1389,13577348635934797078569),(1390,1099011914909311159),(1391,986376289995956366),(1392,129758143275051),(1393,11584965138294637936671),(1394,29319698112943136233275424),(1395,15975272198594319564825),(1396,29319698112917294823981078),(1397,13577312604388730871887),(1398,1040455771086053542),(1399,1040450275608510665),(1400,8855301948225745174700),(1401,1085494518957400233),(1402,12987052816778052313120),(1403,37782510927659966457446429),(1404,1094498968963571890),(1405,37783211944482009621430304),(1406,1058469622188753101),(1407,15571149026),(1408,1589839395724034140),(1409,8966135553749580988598),(1410,14497276114),(1411,13960339658),(1412,1094503916765896911),(1413,8634058125577939419334),(1414,34156139369260889183813712),(1415,12765561280205473407007),(1416,133606435217622),(1417,13356171447),(1418,13577312604388260962352),(1419,12349530290),(1420,1135040711928479954),(1421,76171292811814382176207058),(1422,1562802403186180128),(1423,1932094823784398874),(1424,824256049930616982),(1425,869295345343209638),(1426,1044962122311065769),(1427,8265109735504090824902),(1428,129207851728982),(1429,29319845722916825407619104),(1430,1657452763561164880),(1431,14020088512500382269497),(1432,1058460275534569670),(1433,133604756594787),(1434,29319845686895725909377038),(1435,240188175867049786649616834577),(1436,3579082724901046706193),(1437,1008924528259776712),(1438,123617277192009961460531234),(1439,123709488275666),(1440,8707921672962785788108),(1441,70730683825120790760251596),(1442,869297544366366874),(1443,1099011914909573335),(1444,1040450275608510671),(1446,10551893412126692425745),(1447,109413689344150),(1448,96718234826095207838384153),(1449,1292583126337929242),(1450,104576695564619044209549341),(1451,13355924648406880313355),(1452,127008761307319),(1453,13023964301730452537376),(1454,1058448728716075162),(1455,309519165923766794971811274812),(1456,27808651527870649867649046),(1457,60147454136610015368790030),(1458,309519165923762277076787503121),(1459,19647258430245742634549270),(1460,9298240006267967611082),(1461,1040432681274695830),(1462,118761685827607),(1463,2271899778577775247328590166507564),(1464,87971601760401),(1466,73148867577809767354663110),(1467,1878069771875745852),(1468,111225787599529900205940815),(1469,12802603387139589029917),(1470,120960977616923),(1471,120960976511003),(1472,118761685434451),(1473,34155991687204313848217632),(1474,12765709898993713274909),(1475,66498742345067554189582476),(1476,118211594076303),(1478,1139544311555612853),(1479,8966176069101918019757),(1480,29319845722916825407553565),(1481,12765628834750780817487),(1483,1472713364315717642),(1484,1139536064882999453),(1485,127558852665527),(1486,2744641),(1487,127008761258150),(1489,15034163405),(1490,11806353092076122865689),(1491,118761684885575),(1492,8377170021389043374715695199281226),(1493,8929264583050610270409),(1494,14610325769466728251436),(1495,1085494518957662409),(1496,133055538471123),(1497,127008761258167),(1498,1950141653927059482),(1499,981838051121045537),(1500,8966203116541158547657),(1501,8855477612254001307846),(1502,127008761372855),(1503,73450951463264434129682638),(1504,827042477460455760500823244872),(1505,127008090284182),(1506,29319845686869884500394006),(1507,1414228699687387195),(1508,777500098112323837167787278395),(1509,96718677800186443045756969),(1510,4237577169922119083631047376055497164277121058),(1511,1058452027854921882),(1512,1094477526137757862),(1513,127008090284191),(1514,118761685852310),(1515,34156139261164601313984526),(1516,37782916796570231252451357),(1517,1089973376687325334),(1518,1089998115900416150),(1519,1089998115900416159),(1520,1441253589946597408),(1521,1085496717980852429),(1522,127008090284215),(1523,11806479192865622130720),(1524,11806479192865622065184),(1525,11621863147636018077725),(1526,1364623676401860634),(1527,109411734719749163661615131),(1528,7160225445169943149278860122120266),(1529,10551785325185745502233),(1530,118211594469399),(1531,11806208973588706598929),(1532,1094478076094898330),(1533,133603213639863),(1534,104575478007447634317598735),(1535,13097638680886774136866),(1536,1044962122311327951),(1537,118211795869846),(1538,1058470170803519662),(1539,309514329630138468605683433504),(1540,8412701696994047139994),(1541,1085496717980590253),(1542,67707557569739948162424879),(1543,8265136760399987286172),(1544,123616834470152191827386402),(1545,282280554205729115229634494482),(1546,1630414677014831202),(1547,1026942225639629000),(1548,32644945066125572801159182),(1549,1040450824424702118),(1550,1040455773166624934),(1551,123707272953910),(1552,8523422700980582056135),(1553,14020088505352482938909),(1554,1026938926433222798),(1555,125908511481958),(1556,8412692696942356586638),(1557,1630414672719790122),(1558,128107534688406),(1559,8855139785649448001595),(1560,8265109735503419719830),(1561,15503999119),(1562,1040450275608436886),(1563,57124143269719434202447886),(1564,127007553347729),(1565,101167352037535),(1566,1040450824827379878),(1567,1765467132646457383),(1568,252559717282669742849288978442),(1569,927828394320977935),(1570,126457663111246),(1571,126458871070816),(1572,13577312602188029493265),(1573,14430126223),(1574,1058469622188712090),(1575,15436791990),(1576,842261101920100502),(1577,12987070831177165439005),(1578,131956832125040),(1579,138553901629564),(1580,12322934001327489499150),(1581,7600923336362504347663),(1582,1089970077414260850),(1583,1026926829993599151),(1584,837768498281513018),(1585,96218006151318),(1586,11812593834),(1587,810742502202261534),(1588,864790096045736000),(1589,1135040711928258738),(1590,96768768655519),(1591,1085463729074913439),(1592,1094503917571063974),(1593,1094503917638443174),(1594,102816753819818),(1595,8375664084311025746090),(1596,121510666354899),(1597,837765749569536142),(1598,1139539913509134509),(1599,1080977166776803345),(1600,8966086009753686999195),(1601,85768417255452),(1602,119853277724761),(1603,833266548525547670),(1604,1860030631871332366),(1606,12322906976431257542670),(1607,1089990971020861590),(1608,118209245339802),(1609,1089973376687399062),(1610,118208238706830),(1611,73147945028897312072712335),(1612,1139513522210095274),(1613,1135028616763613340),(1614,127005405601934),(1615,127008761053359),(1617,711635268088307742),(1618,12987016787981905813536),(1619,1053944579802652841),(1620,13577348635934797389872),(1621,133053122068510),(1622,711622071800832030),(1623,8043492043707663343646),(1624,12765628834750780792858),(1625,990912328639144093),(1626,131957033476264),(1627,131957033476281),(1628,13355929156955920621615),(1629,8043492053604476100638),(1630,711654509541335070),(1631,1094503917571219657),(1632,1094503917570736158),(1633,9298253512116161364118),(1634,132501755133982),(1635,1135040711928217778),(1636,131957033410728),(1637,891813343278653576),(1638,15033114711),(1639,15034138713),(1640,9298212923638247186507),(1641,8929061902373466046630),(1642,1058472916629209118),(1643,129203220455454),(1644,128104850071694),(1645,8634098642579275219111),(1646,1751956333764345895),(1647,8855364996965891448886),(1648,7600878243190485016591),(1649,33615797792288566055551687413644021402669643268130),(1650,1932097572630626336),(1651,9298086833846011830353),(1652,1022423230701822124),(1653,37782916841612276182507549),(1654,12349530255),(1655,309519165923789313519502458912),(1656,13356005721448725102634),(1657,7084252339176946802713),(1658,1080990919329906854),(1660,1135033558256984169),(1661,8707921672960638042284),(1662,101167352111263),(1663,8265069165717538734161),(1664,711622069653323793),(1666,98967590600824),(1667,309519165923789311318398599185),(1668,12765628834200420999194),(1669,13355924648408021327914),(1670,9298253512116429856951),(1671,623995230677273731467394228391),(1673,8412728729038313152669),(1674,124806650757288),(1675,8412557571359201657000),(1676,8929151952371149840465),(1677,990912328102273181),(1678,68915671624569631903293594),(1679,96218677297297),(1680,1094478076094898346),(1681,127558852731046),(1682,1053969871388991654),(1683,1135040711928275127),(1684,1040432681274720431),(1685,1080990919330029736),(1686,69823878640316744065187990),(1687,126454441386014),(1688,118209849516198),(1689,10604142622),(1690,16241639454),(1691,1040418382992457758),(1692,98967590600728),(1693,10551929462364255281166),(1694,1053941280395296874),(1695,623995229164649726271867469996),(1696,927840490828922958),(1697,981870484633411611),(1698,86446239585456102966550542),(1699,8265123242997524987979),(1700,12322888955985366671374),(1701,264946977058585753522872246294),(1702,8929151935873978343439),(1703,117651435413527),(1704,15435489304),(1705,126458467663927),(1706,15436529779),(1707,8633913996085943459883),(1708,16241336344),(1709,15033327712),(1710,16242180192),(1711,711654509138894875),(1712,14630674522),(1713,827014676003959742973000204302),(1714,1008885483583037465),(1715,225322920576877649162462814222),(1716,1008905284121591904),(1717,1035926881885814886),(1718,12483190842),(1719,225322920576877649162462814225),(1720,8966144560948835467414),(1721,8966167083895043580058),(1722,279803768724178316658479456278),(1723,12322780866295170981919),(1724,1139544311555645621),(1725,623995230714212259459847610546),(1726,87971601793167),(1727,11806425149670160719904),(1728,1008859097451470879),(1729,11806208974138932191257),(1730,41875225666782005104206695762565955729),(1731,19647110815760756311769105),(1732,109412398870107956040917039),(1733,1035914782559445025),(1734,56826413437437686773571754),(1735,1099011913835569335),(1736,27808651491857247890653210),(1737,94907429095759373452927002),(1738,2454436501159933558788927737159714),(1741,86441553675605619815735313),(1742,264946673646399610962649014289),(1743,100616052662426),(1746,122408351372412926619615298),(1747,11806461196059701379097),(1750,96721961320622768662257724),(1751,102815075917981),(1752,1135036313881764015),(1757,123315045737123898500644930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d821a5c34b0679 0x30cc1a5442b80ca 0x124c2d1886f0816 0x1c7c2f785f30b5a) (w 0x21d45f483510d16 0xb7c2c9860510e2 0x17fc4408607105e 0x28f4155887b17c6)) (q (w 0x181c417860510e2 0x10821a5c2ab10f6 0x139e0bd835180b6 0x24c42058a5b160d) (w 0x1234249886f0722 0x2204302887110ea 0x5dc0ff45338bfe 0x10aa2bdc05b0ab3))) (q (q (w 0x1c7c10e442b8a66 0x13b4344868b0c3a 0x14ce6768558843b 0x17c22acc391160d) (w 0xcf22cac9bb0bb6 0x21d45e4840b1766 0x1a2430e88e512be 0x12842e1887d091a)) (q (w 0x1c7c2ca849310de 0x294440b8be90d16 0x181c417887f147a 0x17fc440860510e2) (w 0x183e155887b1652 0x157420a81a50735 0x183c2d685ef0aa2 0x165424e8da50dea)))) (q (q (q (w 0x1c7c4cd87dd15ea 0x1a2c348821d10b2 0x21cc4228be90696 0x28f4472895f1102) (w 0x181c417860510e2 0x205c43f85c310fa 0x17fc43c8b2914a2 0x2bfa1a5c2ab10f6)) (q (w 0xafc0d185490b0a 0xc5412386890c3a 0x23942d685dd0b4a 0x20bc3028871147a) (w 0x21fc2e1887d0c0e 0x21e45948a51102e 0xe6e155887b0bfe 0x20bc302842b10e1))) (q (q (w 0x21fc2e1887d0c0e 0x10ae155887b10f2 0x8744a7824f0d45 0x18144388c0b0a4a) (w 0x23944af8607105e 0x205c43f85c310fa 0x21ec2ff8b2914a2 0x178c672421d8556)) (q (w 0x14962f88a350e4a 0x266c2f78af516dd 0x36b434586910e3e 0x814292849d0936) (w 0x10ac42c821d0fba 0x211443c834b0736 0x28f42ff888110e6 0x181c417860510e2))))) (q (q (q (q (w 0x876155887b10fe 0xd2e29884e711c9 0xec3d380890201 0x1f14422842100ae) (w 0x20bc3028871147a 0x23940bc88170c0e 0x36ec155887b12be 0x21141a5885915ea)) (q (w 0x181c4178a3d10e6 0x1814438887f0a62 0xaac43d85ff1102 0xafc157805e8697) (w 0x6ac0aa8557042e 0xd2c3ee8cb91b2a 0x1f144398845102e 0x8742e185c500a6))) (q (q (w 0x1a24394861d11da 0x1c7c2ca86911336 0x172451e83170d16 0x2204303882f10fe) (w 0x21ec30288710bfe 0x3054244405f8556 0x17c12980d305aa 0x124c24f886f0f0a)) (q (w 0x1ca438f8595091a 0x14c18b86890d16 0x28f44af85ff1102 0x181c417860510e2) (w 0x21ec43f85c310fa 0x2caa02fc21d0556 0xd2e29285dd0bb6 0x7e21cdc247130d)))) (q (q (q (w 0x5e4379842b9216 0x87429888e512be 0x21ec303805f0406 0x2dfc29f44e78556) (w 0x149630e87290586 0x139c3ee81ab14fe 0x123410e8053102e 0x28f41a5849310de)) (q (w 0x21c4303882f10fe 0x21ec2ff88810c0a 0x4450440538556 0x6f40bd894f03fe) (w 0xb4416a81d705ee 0x1e14029825301a6 0xd2c249849f10de 0x874298805f0406))) (q (q (w 0x23944af85ff1102 0x20bc3028871147a 0x21fc2e1887d0c0e 0x2aa2029c2ab10f6) (w 0x28fc04680ff08be 0x33c24987a702fa 0x2874168886f0166 0xbac40b878504a6)) (q (w 0x21f402982d705be 0x257c47285c3147a 0x21c4440882f10fe 0x21ec30285ff0c0e) (w 0x3c51f40538556 0x33c09c810880bf 0xaae060860c843b 0x152a22fc64f1759)))))) (q (q (q (q (q (w 0x3122273c563071a 0x260c2074549843e 0x280c37645578b56 0xec0ff455d8e3e) (w 0xc6e1ed831a8b2b 0x109403983650d2d 0x13542f883a10046 0x38c08080ff09a6)) (q (w 0x18844cd871d01ca 0xb04340861d0c7a 0x8e17280b7093e 0x39606284931789) (w 0xe8639e81310ec1 0x1de21f9c6c107e5 0x9fc1604425892a 0xa1415f45ab862a))) (q (q (w 0xa16488861d03d6 0x25d413f82810b31 0x9fe16f82850d12 0x1832142c0bd0555) (w 0x124c2f842ab812e 0x183e1088a7a8b33 0x1572327c92503d9 0x364234bc493018a)) (q (w 0x369416246a38706 0x3144df86968ddb 0x1bd61c18b0e8d2f 0x1bee0ea81e10a95) (w 0x2dbc392c1ab057d 0x107c383815704c2 0x1c7c2f985f1073e 0x1a2434583650c3a)))) (q (q (q (w 0xb7c18b8c07060e 0x1fc60943078926 0x2c9203fc2c3057e 0x17842bf441f833e) (w 0x9c413a82928e0f 0x1e9e024895484e3 0x7ba3e2c38314dd 0x2fb44b147dd8a12)) (q (w 0x2aa46cd48718356 0x173446848738926 0x124c44848758b8e 0x1bf426b487d91aa) (w 0x24c619f8516924b 0x33630986390199 0x32724c3c1ff0609 0x10fc36849a780b6))) (q (q (w 0x2d8221fcad509a6 0x10fe21f8439087a 0x233a177c65105dd 0xfc4ca465187b6) (w 0x15ae2b5854a8da3 0x15aa50ec1b91a3d 0x16c100456b836e 0x1b4610686d0947b)) (q (w 0x31fc39d83d10e8d 0x124c1e9885a94a3 0x1e72530c4d309ae 0x256c3ab4a6f99c2) (w 0xa943ad495b8546 0x1f1c06642a38546 0x10dc1fe8094819b 0xa960248102812b))))) (q (q (q (q (w 0x5b40ff4a7f8126 0x35643b94b258452 0x2cae2e188b49653 0x8de11b823d02cd) (w 0x22c211ec25f0589 0x10c524425f942e 0x83c58a4b4b841a 0x20b40218736962b)) (q (w 0x124c1c1826496c3 0x99646188891176 0x1cfa5b7c383159d 0x1eea5b9c74d0926) (w 0xbac4674b8b9976 0x26744754b958f22 0x243a5d6cca51743 0x123426a43f387e6))) (q (q (w 0x2fb6325890e9793 0xffa21fc0c5087d 0x2ec3c143ff87a6 0x5cc6694c0790b6) (w 0x5a414e8298982b 0xb0a63fc1ef0632 0x1a44340831703d2 0x1dec2e4879483d3)) (q (w 0x32760b98bd09917 0x636306818d0c29 0x2e52650ca1f0afd 0x1fca5cac31511d6) (w 0xcc0794cbb818a 0x33861068d9c99a7 0x224446a8493087d 0x33de52b88c699cb)))) (q (q (q (w 0xa0614082831319 0x199e34482890ccd 0x272681c5c310d1 0x1a242d54d118c5a) (w 0x16ae32188ed1362 0x20430986390195 0x32e43a8ac08103 0x230a309c17d09dd)) (q (w 0x94416846398926 0x21942a988669583 0x21dc2e688be9a3f 0x211c4db48779432) (w 0x26da50cc8850f8e 0x22ae3e688ab10a2 0x26de46484931115 0x78e18481e301e5))) (q (q (w 0x2b8a6cbc1150efd 0x7540b34ae38356 0x368605b81009b33 0x1d125f6cbed0d8d) (w 0x368e41187b31b36 0x1e1c02481151a89 0x36a640c885b0f52 0x36ae41381ab118d)) (q (w 0x36b644885c90ff9 0x36ce08a811f0e59 0x23126dac90f1b51 0x1eea6dbc8250356) (w 0x23526dcc82912aa 0x25326dec80f0b92 0x21743a08cff0086 0x2fb65f68b549b7f))))))) (q (q (q (q (q (q (w 0x250e6d989430e5d 0x36ce40a80490f3d 0x2b226e0c50102cd 0x36d43be4dc3822a) (w 0x209a6e2cd451b6b 0x2a626e3c7f30b92 0x222a54cc1a30aa2 0x47c4394da39b46)) (q (w 0x48408d875a90e7 0x32b60908cac9b93 0x1d8c3ac87a70ea1 0x17244664dcb8ebe) (w 0x35443ab4dcd9012 0x171c04987729aa3 0x46c08a874e9b9f 0xf445614cbd997a))) (q (q (w 0x11a44354dd194fe 0x170c3db4dd38ebe 0x21ac2e388589bab 0x21fc6e888cc9baf) (w 0x37462668ccf0ee6 0x253e68285c7129d 0x376639a87a70e7d 0x7bc290814b1881)) (q (w 0x2232290c2110b06 0x1482620c8250f4e 0x31441345218b8a 0x221c0b34ddb9122) (w 0x377e23488269bbb 0x32146e98dcb0f4e 0x1d2c234872a9b97 0x134c26a8dd307a6)))) (q (q (q (w 0x378e28e83469bc3 0x379641b85c5107d 0x379e3a585c70e79 0x37a643785c71121) (w 0x49c3a781310e59 0x171c67289d6824f 0x11a446a4ce5886e 0x36cc6da4deb8eea)) (q (w 0x377c3ac4db58f3e 0x276c53f87729bbf 0x1b6432584370b8e 0x37be24f87949bdb) (w 0x37c621b85c71386 0x135c269849319cd 0x37842498dea9be7 0x37be6f788d49beb))) (q (q (w 0x21aa6f9cdf51be5 0x170c62e4d039a06 0x32c64e88e498bb 0x374c1e888fa993b) (w 0x37d626684d309aa 0x1caa680c11f1a01 0x37de680872f0236 0x1d2c46689af118d)) (q (w 0x233426c88c69bf3 0x22042e888c289b3 0x1e542e387849bf7 0x37fe1458cf49bfb) (w 0x4c43b184930ee9 0x4c43a54e0196e6 0xe861d085c70ee6 0xb4a4a4c94910f5))))) (q (q (q (q (w 0x17144314e03819e 0x347c2f9486390d6 0x1b046584e0590da 0x22a704c1011c0f) (w 0x10d607880f7086a 0x2aa62498aa911f9 0x37463dc86071ba1 0x382e21b8dd70b8e)) (q (w 0xc92706c4371bad 0x1d2c119c1430466 0x341418188cd07b6 0x10dc0658b17049e) (w 0x383e3038df10b8e 0x13e44538cb91039 0x1a9434e865309d2 0x58c19e835b0686))) (q (q (w 0x2c5c193824f1a0a 0xe2c1fd840b0886 0xed424484870722 0x32c2e885c70b9a) (w 0x10dc0498aad0166 0x1aec394843713b6 0x135c36c86cd0c96 0x127424d848d1c1e)) (q (w 0x30e43a543439c16 0x2b2329c3c707b6 0x2cc31b80f5010a 0x194c26b8ae90db2) (w 0xc0c3038323119a 0x373c6f88a0b02ce 0x10dc2e388e513b6 0x21615a829d091a)))) (q (q (q (w 0x27621a1ce0b0686 0x38321a1c3430236 0x37b43d2465394fe 0x134c36c864b0ca6) (w 0x2af446346538686 0x1b8c1bf839109d2 0x1f44466808914ee 0x2cc4eb8a0b10aa)) (q (w 0x17342e385d10c0e 0x2ab4081803b086e 0x1ca436c864b0126 0x194c1a184d30d9a) (w 0x93c58b434393b2 0xd0c08d89da8ca7 0x46c67289c1086e 0x2054554885a8687))) (q (q (w 0x1b8e1088d068d77 0x168457484af16f9 0x14641e38ab50f2a 0x540068a250046) (w 0x5cc14c8293048e 0x275c42a87d11166 0x46c70588e50196 0x57c2e38093086e)) (q (w 0x11742f58343056e 0x26dc371888c8687 0x229e2f5849316e6 0x46c2f5834319c9) (w 0xd0c30189c08687 0x46c6e88dd68687 0x2b9a4e0c5c7086e 0x134c16886d90166)))))) (q (q (q (q (q (w 0x46c5fd8085063a 0x10dc065825308ba 0x21630189c10686 0xd0c04282b71939) (w 0xbcc5c74085886e 0x27060068a3e8687 0x29de0b984ed15d9 0x2c6c4b9828f15f1)) (q (w 0x103450b84ed19ea 0x2a0654082989553 0x14c2068aad814a 0x10bc5824ae7810a) (w 0x13bc5a38b19085f 0x10bc4bb4aed8d6e 0x29444738862885f 0x10c407c80311886))) (q (q (w 0x35c1a78471095e 0xa3454f8d7108a6 0x10bc2d185a71a2a 0x3e62068a17099a) (w 0x25dc19c84330729 0x103434d80f88863 0xad40298323063a 0x21408d860715ce)) (q (w 0x168e042805281f3 0x168c20682b71559 0x8444a640f981f2 0x2bb22d1c03f07b6) (w 0x3e4029840d1612 0x181c43d40f9810a 0x1e9c47686cd194a 0x220440b88590926)))) (q (q (q (w 0x23f46d4481790de 0x216636c864b1b6a 0x275463084931561 0x21646fa486f9bba) (w 0x310242cc4cd0f2e 0x192c0f78dd90422 0x218c26b86d90ce2 0x36a243dcc4314a2)) (q (w 0x192c4d58dc517fa 0x21646fa86d90d9a 0x2292440c4cd0f2e 0xe4c2a649778b8a) (w 0xd60ec803503ca 0x310c5288a0110c5 0x34f41c1886e83cb 0x29822a6cddd1a82))) (q (q (w 0x37cc5b98893190a 0x11a456a486f9bc2 0x31846828493018a 0x298608d8ddd13aa) (w 0x34aa556cdb91125 0x21ba558c60709da 0x1aea573cc430dfa 0x153235dc86d1ba6)) (q (w 0x80c19283030602 0x2b9c0a186bb131a 0xa54149808d02d2 0x15342d08d2a8a9b) (w 0x181c1fd88811562 0x2b2a2a6c11b01f2 0x2b9c28b80311992 0x5f414d808d0892))))) (q (q (q (q (w 0xc42d08dfe8063 0xad4191832114c2 0x205c1fd88810a9a 0x181c08d808501f2) (w 0x8ce18182328063 0x1536303885915ce 0x3e440b80310d35 0x21ea018c11b010a)) (q (w 0xa6432581691b96 0x1534437808d0db2 0x46c4408a610466 0x2342a646bb8c0e) (w 0xfec50b8a8102ce 0x205c58b824f0d76 0xc408d808501f2 0x361422a887a8a9b))) (q (q (w 0x5a406e801713e6 0x22c26680a50536 0xd407846bb856a 0x148426c403581ba) (w 0x229c10883270056 0x31046ec83bb0772 0x287c6e58101155a 0x23c338864b13fa)) (q (w 0x218c36c86cd0da6 0x310c528886f15ce 0x3746c240f18236 0x1aec2d0803501e2) (w 0x10244408a610116 0x205c266827d07f6 0x181c08d808501f2 0xc7419182b50062)))) (q (q (q (w 0xfdc03740358a9a 0x115423881e50672 0x113419f800b069e 0x169c1468b8908a6) (w 0xc8c1908035085e 0x133430380310a9a 0x46c04280f9102e 0x168422485188063)) (q (w 0x1be0b88298806b 0x205c01882b7014a 0xc607c80850236 0x134c5b988a70ca1) (w 0x2b8c3a240f189ae 0x40c01f873f0e6a 0x3c436c864b0c46 0x20a4062889283cb))) (q (q (w 0x231c2d1874a87ef 0x377c6f5846911f6 0x79608d84cd03ca 0x135c26388e311e5) (w 0x23ec18d874a885f 0x13346f58469190a 0x1486052805289b3 0x2eec228454d810a)) (q (w 0xd4c61385a10ca3 0xf0a35dc505159a 0x33b460189f3122e 0x14c2a6829906aa) (w 0x205e0188085099a 0x7b444682110e7d 0x188c16380fd018a 0x136407840fd8ce2)))))))) (q (q (q (q (q (q (q (w 0x24fc0d580fc81e3 0x3c436c864b1b46 0x46c661824703ca 0x285a078c4ef01f2) (w 0x3f60b38a6107f6 0x330c27e800f1849 0x11d440c41e58536 0x1b3432589ab1a8a)) (q (w 0xe43cb84d30db2 0x11541bf838d0982 0x1144045803b180a 0x300c61283fb0b42) (w 0x58c546835501ba 0x46c26681e501fa 0xd4c2048c308073 0xe43aa80f1159a))) (q (q (w 0xc8c30382b5099a 0x205c0428053014a 0xe60f380f90062 0x3f40b1804f1849) (w 0xad402980a50072 0xc407c8085102e 0xe601d86fc8063 0xc415b854d00dd)) (q (w 0x5746878b228063 0x3c615a8d3e80df 0x3e6129834317f6 0x3f6052817d147d) (w 0x14c66381e589de 0x3e612980f9136a 0xc604281e70062 0xd0e24f80b70d05)))) (q (q (q (w 0x22fa26ccc5d1a09 0x1d2a37ec5c30b8a 0x21663a488178b86 0x10bc47985c50e95) (w 0x10be47686cd09ae 0x21ee43483d30e91 0x22cc46a80230f29 0x220641388550fa2)) (q (w 0x1f7a45fc5c31195 0x309c32848e38092 0x6ac464465186a6 0x33241e14a619052) (w 0x2b9e0098cf49563 0x1bf446885cb1181 0xc42a68bdc8b97 0x245c55284108a9b))) (q (q (w 0x141432846fd884e 0x153401885ca8ca3 0x245e0ae8c148a9b 0x249602483d11249) (w 0xd645e18cb70a29 0xa62145c2d10516 0x13fc2884aed82fa 0x22fe45f88cc9613)) (q (w 0x2cc5e784f30515 0x135c36c864b0202 0x340c02488bf07a2 0x2bb415a831d09b2) (w 0x15343038053014a 0xa2e08d80850062 0x2b3422886fd09e5 0x148402983530ca2))))) (q (q (q (q (w 0xc404284cd0516 0xa2e01885cb0c0e 0x34b226cc5c31199 0xadc0af815b014a) (w 0xa2c04280530b96 0x3222042c0310a9a 0x333a145c6cd07a6 0x148622a84cd17ca)) (q (w 0xd4c2284085810a 0xc404285ca8a9b 0x36cc062885a8063 0x21608180ff0092) (w 0x2db237ec3531271 0x180c0184b23869a 0x13a41038bfe8063 0x362453d897912f6))) (q (q (w 0x170c66b87b30aa6 0x287c38f87b90b8a 0x1b3436986cf0e52 0x181c3da83d109ae) (w 0x1e7c3dd87ad0f32 0x319a103c0310f4a 0x17642f74b7d8ca6 0x187450f871d16f2)) (q (w 0x91c16b87250cfe 0x2df411c806f064a 0x1eec66087b30aa6 0x8cc3dc86070f6a) (w 0x1e7c3dc85c50f62 0x37fc635406f8062 0x29ec4bd851e96fb 0x139465c87290df2)))) (q (q (q (w 0x154c03782b716fa 0x1e643d18cc10f66 0x17143d883d10f5a 0x1e7c30387b50f72) (w 0x1ee46ea80310f76 0x43c65e8d010e5e 0x1be01887a5040e 0xc403784690f71)) (q (w 0x17b417184ea80df 0x1c7c6c4897b14ea 0x1b4c3678729143e 0x81e2a984d30d9a) (w 0x2f3e05286bb0529 0x147c2da85d919c5 0x29d42f6897907b2 0x1be438e84d112f6))) (q (q (w 0x32e437787291336 0x29432845b58aa6 0x1adc5c585b509ca 0x1eb43cc87a313b6) (w 0x1ecc3da87b90f76 0x1ee42348dd51982 0xc43cf806f0c0e 0x180c01887b91a5e)) (q (w 0x1bc5fd8d3480df 0x2944ed45b58062 0x170c3db817d147e 0x1eb601887b900de) (w 0x2ff65c784ef1a19 0xbcc3d685c30f6e 0xad415b8c670f72 0x180c03780310b6a)))))) (q (q (q (q (q (w 0x34e41808cbc8063 0x131c10889e280df 0x13b40dd45b5807e 0x1d3c12380228377) (w 0x6ec0b08233198e 0x33d40b485b50e56 0x1d4c3b381e709da 0x1dbc3ba87590eba)) (q (w 0x194c69c40238c0e 0xd0c395874f0466 0x1d64011876d0b46 0xc4303876f0eea) (w 0x171c35b87608047 0x1db410384930ec6 0x1d9c282802314ee 0x181c3b787730ea6))) (q (q (w 0x8e01887590eea 0x29ec5e783d10ebd 0x24442e386f90ec2 0xa4c0d5816903d6) (w 0xc94127876d0406 0x79c0378d390376 0x1dbc3ac87750ee6 0x8cc08780310c0e)) (q (w 0xd4599406f997a 0x1c743b08d890bde 0x19fc30e85c714ce 0x6ec3b685530e4a) (w 0xa4c192824705ae 0x1bc0b982390532 0x47c65e872b0466 0x1dcc3b78023021e)))) (q (q (q (w 0xc40f387590eea 0x170c3b940238c0e 0x34546e08cfa806b 0x2ca2037c3010606) (w 0x8e29080310046 0x19c44fe8d4903dd 0x31240ddc7050df2 0x24043b942078422)) (q (w 0x161a180c0310473 0x1bc192824303aa 0x8e011830080df 0x90e3ca81151101) (w 0x8e01880230ea1 0x25ec4bc851f0cd5 0x1ca433886f90e3a 0x6ac2a98d890de2))) (q (q (w 0x2df427284ed0eda 0x1d4c3b3827d0a0a 0x34e40e087730eba 0x1d643ba82b7056a) (w 0xc401186070ede 0x356401887731202 0x8e30180310ee6 0x1e1a0e0c211068d)) (q (w 0x1dca180cac911fa 0x3e43b843038062 0x8c0f385c30b8e 0x7b2011c0310606) (w 0x180c011403192fe 0x22ec2e888788047 0xc0e2a98a2281f3 0x6ac2cd8a7b185d))))) (q (q (q (q (w 0x1cb41ed87908687 0x148653a888c8a3f 0x168e3c685d10f09 0x31542e889af0e79) (w 0x147c24f82e501f2 0x154c5ec45b591e6 0x16d407c8c550b46 0x208c371882481f3)) (q (w 0x333c6fd80f90e6a 0x37e207cc127099a 0x147c24f82e50b8a 0x8441a145a391e6) (w 0xd0e396878f0f22 0xb946fc87251279 0x188c50f8343093e 0x168c26b86d90da6))) (q (q (w 0x16d62e288c28b47 0x844181465391aa 0x1cd44118825104e 0x2dec21243038eb2) (w 0xc0c41446e3990a 0x1d340e088ce8f0b 0xd0e28f83428383 0x183a3d6cced0215)) (q (w 0x1d2c46688c7143e 0x135c4e185c70da6 0x1eb21d0c3a10c1f 0x8c09c8881813e) (w 0x1b641ce859a92f3 0xf6c10882e517b2 0x1d2c3ca88cd09a6 0xe764eb85c71be2)))) (q (q (q (w 0x270a2cdc0a315d9 0x166c0298ccf073a 0x49c0118607099a 0x33e40e0439d92f2) (w 0x28c54041c1919e 0x16ec52f81ea8b37 0x1de439f45bb8422 0x26ac2dd87350e5a)) (q (w 0x134c36c86cd0ce2 0xfec20685a10f2e 0xa5414c81690b36 0x133447289230146) (w 0xe744bc81270046 0x91c371439d8c0e 0x166c14a8a9f07f6 0x320c6ef8ccf0146))) (q (q (w 0x13341ce84551bd6 0x29421cec9790046 0x14c30783c714e6 0x166e30381270046) (w 0x222c05988a91ae1 0xb9436e82c10e4a 0xa5412383030686 0x299446743438c46)) (q (w 0x287c1a1874d14c2 0x135c36c86d30ce2 0xa6435d816914a2 0x8c2cd80a3052a) (w 0x181c1ce8979024e 0x21bc33d86dc8687 0x2a7c12386bb190a 0x377c66780a3052a))))))) (q (q (q (q (q (q (w 0xd0c22a8deb1906 0x49c3038023099a 0x2fac36e434392f2 0xc0c2d18c83190a) (w 0xfec20686530f2e 0x25cc14a8b19048e 0xd0c07c84ef0146 0x13344bc8127073a)) (q (w 0x1eb207cc6070046 0x3e45ef43038146 0x3e607c85cb0046 0x30ea1a1c13d1101) (w 0xebc036439d82fa 0x2dc2036c56f0ada 0xd0c07c43af813e 0x28c08540f98046))) (q (q (w 0xe822b6c04b0687 0xe862668ccf14a2 0x23942b7c4ed16f9 0x22421d0c0530742) (w 0x99456a859b8b8a 0x22220e0c1c1114e 0x26ac23c82658b36 0x70470084d10d9a)) (q (w 0x218c1998393180a 0x10242d0851108e2 0x312c22a8cb707f6 0x181c52883a108a2) (w 0x34400780110536 0x2974083810b0166 0x13340f38139013e 0x70607c82b70046)))) (q (q (q (w 0x1e321d0c5a10a29 0x2a34218459b8b8a 0x3e2218c40d168e 0xb946fc45a38646) (w 0x147c4e185c71be2 0x14c2b787850c1e 0x49c15b84cd199e 0x3e630380f90382)) (q (w 0x28c0838c810d35 0x168c0e0802301f2 0x49e2068c4a81f3 0x28c083810b01b6) (w 0x7042d180f911ca 0x4f41d740f98046 0x8a07cc02301f2 0x3e42e580f917be))) (q (q (w 0x1d2c021886a81f3 0x147e6a687488383 0x35ca2b7c1e711b5 0x9f404a45a389fe) (w 0x16ee4528c5e812b 0x13aa307c4f70dcd 0x94c6bd44eb82a2 0x117e27c845e8cf7)) (q (w 0x3322afc4f90abd 0x47436840cd908e 0x1b7608e8d868da3 0x13aa0a9c1531b29) (w 0xb7c52744eb89f6 0x19ee301867a8dc7 0xee2373c12d15ed 0x325c085478587a6))))) (q (q (q (q (w 0x94c4c447ad820e 0x21be07c80230196 0x323a440cced12e1 0xa6444080a301aa) (w 0x3e401183230146 0x28c07c87ad10de 0x2ff23d6c02310de 0xa5407882f302fa)) (q (w 0x28c3d68253147e 0x8e01180f910de 0x8a07cc1db02cd 0x26b46fa41db8c06) (w 0x1d2c2e2874285e7 0x18240ed86788f5b 0x220606b848690df 0xfba453c09f14b9))) (q (q (w 0x44456443ef8946 0x25361ea894c91b7 0x25e63c680bb1111 0x33d24bfc16d13c9) (w 0x1bcc182498982f2 0x34142e285ba935f 0x278e43783048b77 0xe224f2c49309a5)) (q (w 0x26d466343898d52 0x2db2354c25309de 0x26ac5c249b5867e 0x2bf45458b049447) (w 0x6545734a4f881a 0x6566008c1d0ca2 0x12124a6c2111299 0x1e5c1bf8a5d881a)))) (q (q (q (w 0x154c3418a69091a 0x1eac44c82e5016e 0xb02341c7891036 0x29861728a5f816e) (w 0x226a532c1db1ab9 0x220a341c8a10d06 0xa6a35bcd9d0d6e 0x5f41ac8cb70742)) (q (w 0xc0c0858c4b1786 0x2bbc19e43a18146 0x2b9e22a8b8094ef 0x1fc63f881db1141) (w 0x2204576c7211631 0x193461f4aef881a 0x13e465c414f829e 0x9740c0814f09ea))) (q (q (w 0x2b8c16181f10392 0x29c433681ab12c6 0x31432186471362 0x6060ed8904829f) (w 0x1ee43d58de30e5d 0x32944d68cb084bb 0xc12326c0bb092a 0x10c4b141818302)) (q (w 0x10c6a389a0935b 0x1240a787a695ef 0xc143048a6495fb 0x131e08f84c694cb) (w 0x1aa433d80a51295 0x3f44f18a650c06 0x60233dca6513c6 0xc8c1ce41818c12)))))) (q (q (q (q (q (w 0x29844d987a68d53 0xa54328824710ba 0x2bbc4418651814a 0x181c341878909da) (w 0x43c30187f11036 0x60435487ab0646 0x76c304886f14ca 0x22624a5c67b060a)) (q (w 0x1ade3a0881b0d6e 0x19bc44186211b35 0x5a40b981ef1552 0xfc35b80a50532) (w 0x252c0a1874111b2 0x43c19186a90f56 0x181c44d886f0c06 0x19ec18281db1036))) (q (q (w 0x50e0c08a650c12 0x1d9444181110ca1 0x1a0c3c484ed15de 0xe843d587f11036) (w 0x181c0c08a650286 0x76c304860310de 0x36fa328c67b060a 0x93c0b3823311b2)) (q (w 0xa6414a81730d76 0x226c1828899014a 0x1ba341c81b112a 0x5cc12781670466) (w 0x13b40528299052a 0x22543f886510d06 0x181c0c08a650286 0x76c304860310de)))) (q (q (q (w 0x145a037c67b060a 0x2f940be8359196e 0xc14437818100de 0x6cc0b3406f8c0e) (w 0xc745fe80f08287 0x172c301825317f6 0x1bcc1268c5e81e3 0x36320c0c1790526)) (q (w 0xc8418e8ce90366 0x3c429584fd0302 0x16ea078c06f0c0e 0x24bc1138221049e) (w 0x60603785cb11ca 0x6060c0853300dd 0x32a110c11b0ee5 0x13f462f824f014a))) (q (q (w 0x14ac14986f316d6 0x604303806f02f2 0x23a44aa88888303 0x103422a842f0b8a) (w 0x2f6c4728c4b08a2 0x37dc008803b07ea 0x7fc026893f00ae 0x3c4037832102ee)) (q (w 0x2392119c1810c0e 0x13bc21a80dd0862 0x1ee40da81d90486 0x15c12382331a0a) (w 0x7fc0fc8bdb0536 0x1bc301817707ea 0xc8c19082b501e2 0x3c60c0831d056e))))) (q (q (q (q (w 0x1a6c0ecc5c700a5 0x13cc1fa829b0b42 0x5e40fc8ce9036a 0x1bc07889890642) (w 0x8ce3038181056e 0x445288b2d1419 0x1ca437c804d00b6 0x233446385530a76)) (q (w 0x68c0da823311aa 0x7fc0fc84e519d2 0x180c07881791312 0xadc190806f0c0e) (w 0x182448280f18302 0xa6c2d0869a8467 0x6d42798679014a 0x8cc0bc898903f2))) (q (q (w 0xc8415b80f11ad2 0x18240378181056a 0x32b43d0406f8c0e 0x4c439b40f19b92) (w 0x204409987588263 0x6d61e883b68303 0x30da119c4690eb5 0x90e16a82d10346)) (q (w 0x1dc215ac92d062d 0x1a4c47542b78562 0x135c19786d90bc2 0x187c475431d841e) (w 0x83c2ef85e30b06 0x4c6098875a8643 0x1e82191c3911809 0x1134029442f9b2e)))) (q (q (q (w 0x3292218c45508b6 0x17842c14435892a 0x4843bb45338632 0x121a217c42f025a) (w 0x4843d8453b8962 0xb7403245bb906e 0x19ee67b82c28ca3 0x141e28385091345)) (q (w 0xd2a284c5c51111 0x1aa6249868385be 0x1ade115816d03f1 0x1bb235dc04912c5) (w 0xd0441646ed820a 0x20dc34188c28683 0x22223f8c93f0b8a 0x18e62e287f10c72))) (q (q (w 0x1fc609a81330e55 0x21be3d98cb10f49 0x20d2496c7210981 0x1a5a3d7c7af0242) (w 0x2b1a4a5c9b105be 0x24a416049a386fe 0x24a63488681062a 0x1c924f1c13b0215)) (q (w 0x5dc1a84a65848e 0x2aa600b845086a3 0x56c14b8d2d04ad 0x13fc2978cb702ba) (w 0x300c2088a8c84af 0x145c65b829695df 0x16a214bcc1d0b42 0x7dc15c45a9849e))))))))) (q (q (q (q (q (q (q (q (w 0x23ac107898a965b 0x2c265848bba9317 0x2d22599c44516e9 0x107c48b4b6d8812) (w 0x2dd61c58a8a922f 0xcf204ac0950be9 0x13ca2fac46f116a 0x2dee0ca89b90722)) (q (w 0x2df64dc83a71685 0x1c8458c86d516d1 0x2e161ea802c8dab 0x1fe440387330fe6) (w 0x25325ddc809101e 0x354084494d8086 0x2f66094872a979f 0xe525b8c0a116e1))) (q (q (w 0x1cb25f5c3390816 0x1d3a5fec125025e 0xbac53a4bd997b2 0x300e61088d697ff) (w 0x208c4128bff1051 0x2843f24c158efa 0x187e30f8312985f 0x2f62618ca0f0609)) (q (w 0xa8c3fa4bd997fa 0x21b4658889297fb 0x14844454c379192 0x1ccc2e4874a8a43) (w 0xe0c0d589a09877 0x2476008891c987f 0x1ddc3da855319d5 0x31063d487a50f66)))) (q (q (q (w 0x231a62ac5c91169 0x31423c4c5d8b92 0x1b0647e86c118bf 0x1d7c10f82b10dc5) (w 0x219c39d886b105a 0xb7c03246e39a3e 0x20e4463876d18c3 0x24744b84c819132)) (q (w 0x32266a987fc9907 0x1d7a62ecc5d100d 0x6ac13f4c8f80ca 0x210409a84d4993b) (w 0x31843a84cb99142 0x32f63d587a10f72 0x37dc3b28d650f55 0x201c2e988ba9987))) (q (q (w 0x332609088309177 0x22444188c610ec5 0x1ec4b74c619106 0x234362892899c7) (w 0x154c16f899699cb 0x332666487a8932f 0x26ac38e8a751b99 0x1d6c08887a099d3)) (q (w 0x4643a741118efe 0x2ec1728d9099d7 0x2edc4184cf98706 0x20c416f8520976f) (w 0x223437a87b49a03 0xe0c3888cb08deb 0xc12388c7291356 0x1c842644d07844a))))) (q (q (q (q (w 0x343e5df84ed0762 0x2d2a49ec93d118d 0x22d268fc1ab05be 0x2444784d2b8b8a) (w 0x26fc2ae4d2f9b06 0xc1e3548306937f 0x34d619983350981 0x20b416f8c8f10d5)) (q (w 0x34e6302848d10ba 0x11d269ec1ab1695 0x6ac392853f0dfe 0x1ca44d5861d0706) (w 0x226442783068dff 0x1c7c2f884fb0dfe 0x164c5f486890d16 0xa2c26a430785be))) (q (q (w 0x1c961e980430517 0x266c2e48df3113d 0x6c4ad8be70d22 0x35060748c909a7f) (w 0x350469f80a318c5 0x14464a4d41898a 0x13146a0813700a3 0x1aa43a54d418c0a)) (q (w 0x256c5f34d458e82 0x320416f86ff0d12 0x8346a281370ada 0x12346a08305060e) (w 0x34e430284c50aea 0xc1e302848d18c2 0x1fc43b2812f0e81 0x1fc608780510dff)))) (q (q (q (w 0x1a8a640c10f0211 0xaec2e488c719ee 0x6c64080b318c2 0x43c3f886ff0ada) (w 0x181424682df060e 0x8cc31543079a72 0x27ac051844d07f6 0x20c41c1883f1066)) (q (w 0x1fc64a888328d47 0x1fc439b856d13d5 0xc1c41c86a3021e 0xc1e302848d1a72) (w 0xe9c2a385a1169d 0x114421484c10762 0x3182351c0a3089a 0x1fc6351848d1a7e))) (q (q (w 0x13143f88137185d 0x30ba3f8c3070c0a 0x27aa3f8c7f1021e 0x181418387f10d46) (w 0x174c46143078c0e 0x11d40518b808fe3 0x32e436689ab1b7a 0xe0c4508ce70e9a)) (q (w 0x2f4c3f8495190da 0x254409b856d101e 0x23243518dbc8fe3 0x1814262848d0fe2) (w 0xc1e30383071126 0x1a8e42e834b10d5 0x220a3f8ce071699 0xec449649519992)))))) (q (q (q (q (q (w 0x26fa496cbbf09da 0x26fe344868b0c3a 0x2616160898517cd 0x26961e989a51699) (w 0x27bc6a58ce51961 0x20325a7c0c51132 0x23414186c51252 0x1a2c6a58cb117ce)) (q (w 0x2d3c1a5894b118e 0xb7c65e80c50d46 0x30be2468cbc9703 0x27bc2e28be5112d) (w 0x2e046178121113e 0x2f9441b4b81891a 0x2e0441f89eb0b8a 0x3141ef8c5e9703))) (q (q (w 0x68c6f282df11d2 0x13041d883a70a96 0x24b458283fb0852 0x1814183848d1702) (w 0x3324341889087bf 0x12341ef88831062 0x2bb21efc3070c0a 0x181c1ef454b89ca)) (q (w 0x36f44fd863887bf 0xec182823111aa 0x1b1c3258aad0f4e 0x26943a682bb186e) (w 0x224c06288410242 0x1234450886d0f76 0x27ec496865293f7 0x181c1ef83070c0a)))) (q (q (q (w 0x20b416f8e04860f 0xe8409f86e287bf 0x1e9443585c90ff2 0x231c5c2874a8dc7) (w 0x27ac6e68bbb0b92 0x13741d049fb8576 0x32c24fdc9fb155b 0x2ec094874519d2)) (q (w 0x285c53b412985be 0xfec5af8c5c94ef 0x322c25a84b914ee 0x27ac6e682df0252) (w 0x1b8c4fd810f0742 0x3082094c48d060e 0x285c22584b50972 0x2d7c51b83fb1916))) (q (q (w 0xb7c62e83830aa6 0x27ee24689eb1b9a 0x27ec094813f0741 0x4a6183848d0dc6) (w 0xb7c5af83fb14ed 0x1e843d984b50972 0x1b8c0948c410f6a 0x1702094c307091a)) (q (w 0x169c4b7843304b2 0x6a4123808307f6 0x2f2c16182c118be 0x1c7434986231356) (w 0xf7c16f85c90e4e 0x219c432882d10d6 0x3142c9848d10be 0xe8608c872a84b3))))) (q (q (q (q (w 0x4a412c8be513f5 0x36c6414129860e 0x96409d87e484b3 0x1fa42f843df8146) (w 0xb7c6f245c18582 0x26ac311871d0b82 0x23a40628c5f0d8e 0x2c641fd871507be)) (q (w 0x123409484ef0e42 0xac45f341298576 0x2ab43d487630232 0x1a4c6d685c51112) (w 0x20c468088910e4e 0x4a6183848d0252 0x112c4fe833f076d 0x2d7c53a83fb0e3a))) (q (q (w 0x27bc6e68c5d07a2 0x1b8e07487e48b83 0x4a618381290c15 0x1bc4e247e58c12) (w 0x17943e8860e8fd3 0x15f453d836b0316 0x1b3437c871d09a2 0xf4428285530e22)) (q (w 0x373462e82e105c6 0x1bc2e089ef0e2a 0xc1c24687e50fd2 0x1bc6d6418b8252) (w 0x4a6094818b05c3 0x62e1fd837f0d7d 0x44c2df85dd17cd 0xf7c3638cd70d26)))) (q (q (q (w 0x1e3441b83fb0ef2 0x12346878b050e2a 0xb8e09485c50576 0x62e3f185510315) (w 0x22f416f8bbf1636 0x15f624688ad1076 0x12345df818b14ed 0x2346c588fc8317)) (q (w 0x26ac23c83fb089a 0x2f34393871d0c96 0x3143e5884d1146 0x335c06289bf106e) (w 0x229413383df06b6 0xaec246818b0e2a 0xb8c25a84b90afa 0x15f618381290b8a))) (q (q (w 0x11440b0828f198d 0x13b41a68573173e 0x20dc133828f977e 0x15f416f883513d6) (w 0x4a42e282e30972 0x2a415942e3860e 0x2fa40a4855b030e 0x308c1808be701c6)) (q (w 0x192c31f871d0226 0xf7c36389ab0f72 0xfec13e89bf0ef2 0x1e5458287150176) (w 0x4a415d848d1a1e 0x20fc16f8307119a 0x188447e40a985c6 0x1dcc16081190d02))))))) (q (q (q (q (q (q (w 0x11342d3808d048e 0x61c6714301818a 0x15f65f38be911fa 0x15f42dfc1190ee5) (w 0x192c31182c104c2 0xc041fd8c5f0d8e 0x9f445985930b5a 0x123416f80c5137e)) (q (w 0xb0c570847a84c3 0x1c9c38e86231356 0x15442ad82610be2 0x98606282df091a) (w 0x113404685bf11f9 0x192c4d5847907f6 0x9842f987270e3a 0x1c541ef87b9018a))) (q (q (w 0x2a425a84b90316 0xb8c466883f05be 0x4a418382bb091a 0x16ec2b687428153) (w 0x20dc31c8135021e 0xaec38a85c5112e 0x320c05186e28317 0x4843678ca484c3)) (q (w 0x1c5413087b91296 0x227c43588cd107e 0x2a4262892d0316 0x2a60948307091a) (w 0x62e0b284fd198d 0x1c52171c6090151 0xb8c496830180de 0xe4a054c1290152)))) (q (q (q (w 0x22245df8b690762 0x2a4448896d0b8a 0x1ad2054c3070252 0x4a620b83c9079a) (w 0x190c171c9b10d2d 0xf7e1438ae2860f 0x156e08d80911ae9 0x15f60548be51b79)) (q (w 0x16ee0908b1d161d 0x194a2dfc92f0609 0x136c054c0a90afa 0x17060898cea8afb) (w 0xa6a31cc9771169 0x34d4238463f8b42 0x15f40548697885a 0xd0e01d83428153))) (q (q (w 0x42a2becb930f65 0x1afe051897101d2 0x1f12371c06f13dd 0xf4444647118aa6) (w 0x1bd4462477990b6 0x1f161c18abc8deb 0x1f2e0908ad3161d 0x1f9622680a315ad)) (q (w 0xb743f4c5c50f29 0xaec494894b9422 0x1b043d2496d8e2a 0x2344b6497790b6) (w 0x26fe23c86c10d8a 0x322a4fdc6010151 0x28464f789eb025a 0x2bfa12cc2590e29))))) (q (q (q (q (w 0x2a2556c4fd09fe 0xec5b14ad38bfe 0x28c35f838308a2 0x9942468715127a) (w 0xb746c84ae190c6 0x193441d4aed8176 0x1d8a57fc8390efe 0x962032c2dd00ca)) (q (w 0x3292587c2bb17a6 0x31744f7838317e2 0x2b845874b1d9b9a 0x2f4c27787e507f6) (w 0xb7464747e58576 0x2174416886b0f06 0x1eac16e8b4e95c3 0x1db2587c8330f12))) (q (q (w 0x32c43c788c70ca2 0x2bfc6fa86cd1356 0x1eaa328cd5f161e 0x10bc41987890226) (w 0x44c3288ae08227 0x2344948dac8ca3 0xf446528bc51336 0x1ea444682dd1a86)) (q (w 0x216c41887871106 0x123456981130ca2 0x352a089c7e513f6 0x22643d58b991646) (w 0x1946246889510ba 0x21844bb8b231731 0x317c2be4977891a 0x19444bb82f30afb)))) (q (q (q (w 0x12fc25e8a7707f6 0x22f2179c48d0152 0x237c2e2889711ba 0x1b0c22886af067e) (w 0xe0c6a58cb1011a 0x218c474893d018a 0x1eaa179c48d05e6 0x3c441984bd9b02)) (q (w 0x1f944fd82f30ca3 0x2222089cad30226 0x22446d685c517ca 0x1943c341138226) (w 0xbce2fd8bbe80cb 0xfec228808d0d81 0x1b066608a77069a 0x25e23f2cb1f12d9))) (q (q (w 0xfec3f280bb0fd2 0x1c546f280a3089a 0x44c054848d05e6 0x1f54360833c8fcb) (w 0x2efc27685010762 0x252a360c0a9091a 0xfec58247e98576 0x1b044748de5137e)) (q (w 0x44c24687e51abe 0x44c17989148d83 0x1b0405484bb113e 0xec43ea84c28d83) (w 0x220a1d8cbbf09da 0x130e05486c10c02 0x20c2360c333181d 0x962032c89100ca)))))) (q (q (q (q (q (w 0x2a408983b10576 0x23a23f2c4c3099a 0x1946af8de5137e 0xec458283fb0fca) (w 0x133408980a9091a 0x9542d240658986 0x2e640b284fd0a06 0xbcc054426184c2)) (q (w 0x1f9615486148987 0x2e6445ec0a517a9 0x19426187150c72 0x2412032c1130152) (w 0x44c05482f30c02 0x10bc17982588987 0xaec054811300ca 0x9843d741138986))) (q (q (w 0x2845ea42599732 0x194261811304b2 0x130c07882bb0152 0x4c4419406580ca) (w 0x27cc5cf41138dfe 0x13b412cc34d0263 0x31c5cb8bc084c3 0x21bc2e283830192)) (q (w 0xcac3dc87990f66 0x192217c3d10afa 0x11c2032c0a90c06 0x19421684db0d82) (w 0x12c67f89a08987 0x15f642e86bf0076 0x15f43d5811915f9 0x2834182820f0356)))) (q (q (q (w 0x27bc2e485c5112e 0x1d9442e88991a8e 0x32fc48a457d913e 0x2e641bb836f0afa) (w 0x225444f88331136 0x130c25d8ad300ca 0x53429f457d8152 0x31c34e861109d2)) (q (w 0x32c419386a50192 0x26ac39488dd1782 0xf4426886cd13fa 0x27146e685050706) (w 0xc12063c71518ba 0xac450684d31742 0x219c3af88630266 0x23a2064c82d10d6))) (q (q (w 0x37941c18ccb0f96 0x278234eca0d127a 0x2b5426889bb057a 0xfec2b78a510dfe) (w 0x1afc542803b0096 0x1bd2352c48d0146 0x27f44d587a7085e 0x134c36c86cd0c96)) (q (w 0x123421b86a5195a 0xec35f8c5a885f 0x20e441d83831576 0x32434e8305085e) (w 0xddc1bc836f018e 0x10dc238833706b6 0x10b422a8593091a 0x12fc25d8ad300ca))))) (q (q (q (q (w 0x31e2be80a90986 0x23a43528ccb0609 0x1b341fd89ab18be 0xf4405284d1150a) (w 0x1c546f2892310c6 0xcdc1bc836f197e 0x10b422a848d08e2 0x2b4c032857d018e)) (q (w 0x2a426184bf0976 0xc145068dac818f 0xac42e28bad1112 0xddc1b78bb70ec6) (w 0x20c4441888d1732 0x31c443885b1122 0x123456984c30976 0xc12032c0650152))) (q (q (w 0x256c18c40c7941a 0x2a430180648193 0x2a630284c480cb 0x1ca458c84e50f89) (w 0x30545af871d07f6 0x1df4408882505d6 0xd6e40a88231052 0x31746e68bff1915)) (q (w 0xc54345871f1b7a 0x1dda1bcc9eb12b6 0x2f62217c751024a 0x130e050810b0096) (w 0x170421744d193d6 0xbac6de41118222 0x12344f583791916 0x136c0548be506f3)))) (q (q (q (w 0x349c1bc442f898a 0x2a41ad842f09de 0x13421adc48d00ca 0x1dfc09187370ada) (w 0xd6c08884c30eb6 0x13121adc4c509ba 0x10a459f437989ba 0xd6e262835b085f)) (q (w 0xd6c6878065127d 0x13765548a3e89a3 0x1c54051805f0215 0x28e458b871480bf) (w 0x168406c82d115a2 0x18145828b690ad6 0x10bc26483a709a2 0x136c1ad84c51a1e))) (q (q (w 0xd6c68784d100be 0xc202fc379098a 0x4943b1435b8346 0xe9e14e86f286f3) (w 0xc5c18a8dad0406 0x131464d8d7f0c4a 0xbac29087270d26 0x123441888930f0e)) (q (w 0x2a41bc8509111a 0x17c41887871122 0x2a468785088153 0x1314304805f1122) (w 0x2a61c1872480bf 0x208c18287351036 0x10b42384379902a 0x181434b8bd2885f)))))))) (q (q (q (q (q (q (w 0x50e1288142898b 0xae2264c3d3166d 0xfd45e144d1849e 0x18140a382310a43) (w 0x8f40804147898a 0x1b64349864b0632 0x377c15882e709a6 0x206c3ac88270696)) (q (w 0x204c408879f1b66 0x74a2b5c7c1103a 0x1a4c38e83190292 0x13a436389ab0d2a) (w 0x2afc23a815109ea 0xfec4ad8c5d0706 0x94c58289eb138a 0x15ac16982d10346))) (q (q (w 0x14140328593091a 0x181407480ef021e 0x51c262830500be 0x20645fc8dac828f) (w 0x3a40778065028e 0x51e302869700be 0x51c4148bf91b79 0x17c03280ef01d2)) (q (w 0x32c4013808081df 0x27f44d583b908ea 0xe0c1e984d50d9a 0x20402887348103) (w 0x204c3e080df01f6 0x371c118838480a3 0x1443cf84c90e6a 0xe0c302881b091a)))) (q (q (q (w 0x205440d81811046 0x19402f860501de 0x1e64040872e80a3 0x3172040c7b30f46) (w 0x20461d84c90706 0xb420a3c9ef138a 0x51a0a1c2d30286 0x1446d780df091a)) (q (w 0x19402f860501de 0xe16129892e82a3 0x17a20a8c05102a2 0x5460a884c58462) (w 0x36bc0a884c512c9 0x17c30280ef00a2 0x20641c28dac80a3 0xde2028c05100ca))) (q (q (w 0x1fc20a8c48d0c0a 0x83412982430166 0x20cc3a087ab028e 0xde6621885d1132) (w 0x90c69080b306b5 0x1cec351820d05ae 0xd6e1298c430f4a 0x26940808e070e89)) (q (w 0x8341a5874a898b 0x2cc5fc824305ae 0x310c1ad8081098a 0x2a439b408184a6) (w 0x1d32121c82d1072 0x20443688c90152 0xc141bc81470486 0x54430280df1b5e))))) (q (q (q (q (w 0x3bc02f8065091a 0x15b46e3408180a2 0x204077848d0ad6 0x18144148051060a) (w 0x1a641a2408180ca 0xee41de81d3079a 0x1b3434989fd0192 0x1d5c23484d30db2)) (q (w 0xb9c40087bf0092 0xe0c21b834b0b92 0x2a6246830518ba 0x11d41dc812909a5) (w 0x23b450186af0d9a 0x2d8a094c6430c8e 0x51e226845107f6 0x203409489810ee5))) (q (q (w 0x382405f80a91166 0x27740248c5d0706 0x14142c98437138a 0x3bc6d7830513de) (w 0x17c02880810c0a 0x3f46de89eb091a 0x3f46d640518102 0x19402880819032)) (q (w 0x2a60c0881a80a3 0x2a44198daf0979 0x3bc6d740bf8c0a 0x2a405f80f100be) (w 0x3bc02880650c0a 0x349c38a805180be 0x1442778065127e 0x2fe1fd862a80a3)))) (q (q (q (w 0x13aa028c60700a1 0x1c743e285ed15b6 0x1b0c4d58a1f14ce 0xe0c5af847505d2) (w 0x344c53b40ef8aa6 0x2de2094c4b50972 0x266c37c871d0bca 0xf442a986ef0e52)) (q (w 0x5442a587c482a3 0x3bc1fd81291036 0x20a44088825104e 0x123440f88151046) (w 0x299c3e242438a0a 0xe0c23a8dcd0d86 0x13944e28dbd18ba 0x99a1adc3fb091a))) (q (q (w 0x22d212cc4db04b2 0x22a441a88ad01de 0x4a407e835a81df 0x3bc12c812989fa) (w 0x141424689c51b7a 0x12d40948b1907f6 0x144121860b01fa 0x259a077c06500be)) (q (w 0x5ec28c412986b2 0x267c5a8424386b2 0x4dc3af810f14a2 0x42643380cf0212) (w 0x20603280ef0101 0x54455e84e50485 0x2094413881b0706 0x123440a88231052)))))) (q (q (q (q (q (w 0xb442d08c4a81df 0x33640cf832501d2 0x90c28b852f044e 0x3bc17a835902f6) (w 0x8c6e340ef8c12 0x37da011c81b060a 0xeb40038b1d00d2 0x34d454a8bc3123a)) (q (w 0x3b4217848d13de 0x3f44e28d3501d2 0x89e2178b0482a3 0x54416885a11265) (w 0x89c032802305ea 0x130419d8d3506b2 0x8c10e82270852 0x17c3048d3501de))) (q (q (w 0xb8403280510102 0x349c38a40238102 0x19401184ef127e 0x8c496893e8047) (w 0x2ee449f405180ca 0x24fc14780228103 0x344c1338dc70102 0x207c011805f0972)) (q (w 0x3192028c05100ca 0x48465240818406 0x1b54689826081df 0x8c38a84ed155a) (w 0x99a0a8c60500be 0x94c0c58d13117a 0x17e028805f02a2 0x546214842d1609)))) (q (q (q (w 0x8c02f892d0e29 0x1ffc077879c8047 0x1372077c7f91012 0x54410ec0a508e2) (w 0x10cc6c741519a6a 0x54401142278852 0x1804011c05100be 0x17e0328dc680a3)) (q (w 0x20e20a8c2f30045 0x8a12cc77f07e6 0x10bc58e42618bfe 0x12344e28dad1422) (w 0x98613080510d82 0x2ea2147c01b0f39 0xe0c65286cd08e2 0x8c30083b085c3))) (q (q (w 0x130a130c2610e2a 0x20418c42f3821e 0x83c1408bac8103 0x1ee217ac8cd0f72) (w 0x1e72192c89f0242 0xc942e487ff0242 0x91219dc10f1b5e 0x75407480ed00d2)) (q (w 0x247429081430402 0x2ad41bb852d06f6 0x23321adc17b0252 0x42415185c9175a) (w 0x172417a886a8213 0xd6c18289ed0212 0xbfc2468c551732 0x42601185ff0976))))) (q (q (q (q (w 0x2ea418284550639 0x2e641e886cd06b6 0x6c40480ef0706 0x203440187ff100e) (w 0x2efc08487fd0ff2 0x12ec02f82ff091a 0x8c2fd85ff04c2 0xcec02f40ef8e2a)) (q (w 0x8c13084bb01de 0x17ec1c989e680bf 0x17c4f540ef897e 0x1eca02fc0230c06) (w 0x10b45d44109995e 0x209465282e10d9a 0x206c360812d0bfe 0x8c246877d0c02))) (q (q (w 0x206440a83831022 0x1352130c0651046 0xf445d486cd0302 0x2eb406388208303) (w 0xdbc3ac82b10b8a 0x2a4412818106ee 0x12ec5cc881b0bfe 0x2044411838304c2)) (q (w 0x207c40c8815104e 0x17c0118065091a 0x17dc0f28adc8153 0x2a602f80230152) (w 0x1940548151127d 0x5464778d7e80cb 0x8720c0c2fd171d 0x19411380510d82)))) (q (q (w 0x9743da405180be 0x310c2b780310f62 0x3c22a806712ca 0x28fc26e8af10012) (w 0x2945fd81a3060a 0x2cc06780e901da 0x3bc07e8bf91a42 0x17fc02884bb05fe)) (w 0x17c05480650302 0x8e02f806f0046 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134346),(13,12215115830),(17,1094496220117393614),(22,309519165923712737481087778833),(23,62481017768964913116192491671568973864),(24,14508844018487257410519054),(26,942104),(28,1589849285690908694),(41,1753174),(54,76171182140358783877128334),(55,1581239),(63,52174511276858908223245567086349860904),(64,11806704430571753766944),(66,5801308950768048777592174132060182),(67,1445681871819456526),(68,15089733922307694649371),(74,963870386419064855),(85,11806479192865420779552),(95,63774416067403188022100000),(99,1044962120432017454),(100,1441251940679155744),(101,1982678),(102,65889777844154731103141898),(114,309514329630138465305336471574),(120,105563720261665),(124,1067478468093370536),(126,1094501717473976503),(130,11806479223652350337056),(132,8634058098081557733406),(136,105563720744993),(137,123158188392481),(147,133605361377423),(148,127558852731055),(149,1982646),(152,8523413694331284431046),(161,73450656103665879947215002),(163,534855082268526168386226962446),(164,114859759342597481028821024),(167,5821316506247402456388216608251918),(168,10588940040805330313248),(169,299613830707999702000601530415),(170,1271288134118283426971757827006145081196797986),(172,14905419600110310195234),(181,1324114369164148775),(192,9335147005211651268781),(197,138554774429874),(198,2028404385679464301660219855945737),(202,1080990919330291919),(204,4868293345967603203088656224075916),(216,10994736874783114616842),(218,100949475383920686996774982),(221,111527207249060129654824974),(224,927820696128970767),(226,2028404386888390116774549011972106),(229,212523165492200682788326650029407069528578917757329434),(233,117269494144196338226946082),(236,1753209),(237,106115153797167),(241,41875144472763757057525538908229812372),(244,1059696320886729280101571313679),(251,833262149740863630),(259,279805884750195533073965260814),(267,37781330205425513064038426),(272,65977207496735),(281,864757655418904640),(283,1085492866602901649),(284,1884184),(286,16617195810013112862227187352484438043),(289,127008761372847),(293,11289920813158069854226),(299,4908937405731013590832472214782102),(300,38883813485617791311710777597212483598),(303,15369650290),(306,15436824666),(307,1026944424931295389),(309,11806208973589042167833),(310,128150416794022560659816468),(312,103916131229862),(313,1094498968963571893),(319,37781330205429361757511722),(320,23878388113937700028153887),(322,14351864159359312584731),(325,240188175867049786649616719886),(327,12214255646),(331,330794342172799683370721218246018749218966),(337,12885368887),(338,10551893420373096783894),(341,117570471175457090184601610),(345,36269877760486248263516184),(346,19647258394225192691089440),(347,1089937637928083513),(354,122105197422654854925770786),(369,1032515439619671655611281924127),(374,102816485294234),(375,2515266397298923014271456770277404),(377,968361341528580129),(384,1884353),(385,968375087236645023),(386,1425454),(387,710651029405472784137509625887),(397,106390084321065885076029457),(398,299615645240530850851462701088),(400,36574175408367542557073440),(401,8670987648569691291822),(402,1008893186003181601),(407,34155991763778153507848224),(408,14794739153262386675778),(416,8486466157489234174016),(417,968374535937318927),(418,1468229559387750471),(419,34155991763778151360233489),(421,37783396411922745173442592),(424,1053956124741918895),(438,1094495120404390089),(440,1094502817254269129),(448,133605831155925),(450,1094492919501873327),(452,15052948530999511834634),(458,8634067138824709456076),(461,443220316574990212290379595807),(462,127005942538399),(464,648554082684100624),(467,1040432131049119801),(468,129207784546474),(471,100616052662417),(475,12322906976431257542726),(495,777458686794466667999950790679),(496,70730204169238078947467406),(499,63169953139549035506647062),(503,8892357587952935330001),(504,1026944424327389329),(506,11812593815),(507,9298140900131283918875),(508,72543814295617704243101838),(510,117659958239255),(511,309514329630133965006056054801),(512,1094503917571219669),(513,8412728729038447386839),(514,12470512451469814947858),(522,1094504467595583690),(525,2515266406971510306941989988876316),(527,1040455771153162409),(528,1053944579131490446),(530,12765583798204147130397),(533,70729244834951358517207206),(536,945838393240854617),(538,106389641527147222668673053),(541,871610736541905742518072639502),(543,29319845736439718850330655),(559,277331515939561726010775109666),(571,1085463728604979342),(592,1085496717980950733),(597,8412710713539419504797),(599,1026942225773822109),(601,1139536065151606984),(603,990912328437964954),(611,12987016787981636984849),(616,8965982412668405178536),(620,16107069552),(627,1085496716705767594),(628,194621209362531),(631,15705358563),(632,16242229475),(633,16242262243),(643,31738103154494604124217358),(644,126458467917914),(655,8929151952371149299727),(658,1022604971449958754996294475818),(659,13282196222757367775272),(661,1080990919330029743),(663,131957033337000),(665,911220587444230069240163860512),(669,1139531116342124698),(676,13577312602188029632529),(678,1040450275608486038),(683,1094498968896454834),(684,129207314809039),(685,279803768724178321057532600345),(686,1032515441575152628765896966170),(687,307042076882487431396084695084),(688,1139543212648317098),(690,1085496717980573866),(691,62871706699349633019265160),(692,8855477611151066710158),(694,968374535937319057),(695,1080969473349263407),(696,1080994218401956011),(697,1135039063399170220),(699,12987034802380415344672),(700,131956899332279),(701,113811735838895),(707,1135036313881682090),(714,96768768655375),(716,14020088509750865256508),(717,126454307168284),(719,1139545412208287850),(721,1094502817254269082),(724,8966135550450710536373),(725,86742825904327642453377050),(727,127008761307311),(730,138553901154425),(732,13724918087124272185396),(733,240188176272882659873069162527),(734,1139544311555596466),(735,118209782366254),(741,1982694),(747,15053083658781287170102),(755,1020099166546597742856454406176),(756,127005405601937),(762,8302012232500166361208),(774,1751936541212688394),(775,297137347494716228791800496162),(776,1769950939722170378),(777,128658095661223),(778,14315123789751604543522),(779,1823994135250616330),(780,1842008533760098314),(781,15089887040847405711394),(782,3383611),(783,1661864000654606384),(784,3514655),(785,3547451),(788,3547409),(789,29319845736440270149992480),(793,3449113),(794,3514649),(795,3547417),(796,1884389),(797,3416349),(798,3514653),(799,8966140052949014200470),(800,3023135),(804,66196252509633430609363084),(805,3547423),(806,279806791223248854758038175773),(807,1292559484488859662),(808,123158188507169),(809,16913318012),(810,14757935753601934344246),(811,133606032556210),(812,3186983),(815,3350823),(816,2150183021712667094620374800023562),(818,111234162421339913628229664),(819,11843057419692470886414),(821,411078048925814595148352666896638757109794),(822,3481903),(824,3547439),(825,3186995),(827,14905509706191610757174),(828,15034138720),(829,777497073694638756173210673178),(830,2744635),(833,37783396411922745173434400),(834,127007486197935),(835,3579064710499651502097),(841,3547457),(842,3187043),(845,127008023134391),(847,14942313105852063088706),(848,15052993570294320398402),(852,37783396411922195417620512),(853,3023183),(855,3481935),(856,3514703),(858,282280555275775397087943393298),(859,1085468127255675049),(861,91277847339953085911261215),(862,3318105),(866,3514715),(868,131957033476273),(869,127008023134358),(872,2398346971400487747601),(875,1040451374918820039),(877,27808651518889292021841934),(878,2398328957001978265617),(879,102266997989527),(881,15033966688),(883,4612122915974116999197),(884,2974017),(885,2973999),(886,29231426707906249435325580566021436396928479019040),(889,1040432681274704047),(891,1950162546862784544),(893,129206173704365),(894,69823878775441777262977166),(895,123154966519841),(896,32342381650910976496189482),(897,8670987648019868377263),(899,13577348635934797013040),(900,112736502093620529255030818),(901,100617260548239),(902,11806208973589243494429),(903,1053945129088696474),(904,896306371543924372040243961903),(905,252565762575990229080561827850),(906,1884342),(907,34156139261156903793066016),(908,24181431311140196295327758),(909,101167351906343),(911,3416445),(912,133605831188693),(914,29319845682389375690997777),(916,3383659),(920,1058466323519676623),(938,8634058129426230091926),(956,8855419053355559501905),(962,12322861933837510909966),(971,1135030266030686301),(973,73451099037217024275710150),(979,86441553765684210439553055),(982,15436218384),(990,8375664079363223412878),(994,109412398870107956041179215),(1002,1139544311555875029),(1005,118761685901462),(1006,11142306355109513519118),(1007,34155733468823776722681870),(1008,7674741838959682371724),(1009,76171292834334579537576138),(1010,960678044181140015910979174434),(1011,1040428282691272873),(1012,1035913680564756539),(1013,57128644878783260614418486),(1015,13893165238),(1021,12987016787981637378080),(1035,9664618512),(1068,16241524752),(1073,15436726350),(1080,32340979549718945017839630),(1081,309514329630174494103362068497),(1082,1982551),(1083,16242229462),(1085,8929151952371149709393),(1086,1135026960918650973),(1088,8117553796211801309340),(1107,113811735707807),(1109,594245071879327059109264850984),(1117,128658296979562),(1119,16242311280),(1131,1094495120471548102),(1132,8264925050529462878257),(1133,10551803339584254976022),(1134,12322934001327489499206),(1136,125359158403281),(1137,279803768576604378913216659487),(1138,1884374),(1139,532377691032703401500782886926),(1140,15436333086),(1141,11806425149669892284448),(1142,3383583),(1143,2629919),(1144,1445673074652561430),(1145,8855473062466563088465),(1146,126458870415449),(1147,1053962723422486682),(1148,1292568831210160160),(1149,131956428636249),(1150,10551947470165694996502),(1151,708167595791306944670606041110),(1152,15436029976),(1153,8855148803293056737310),(1154,15436873824),(1155,1855536378965327904),(1156,1292568830941724704),(1157,1053947878404726955),(1158,3449209),(1159,10551947455322220896270),(1160,3383599),(1161,8264979067335235330075),(1162,126458870571104),(1163,8929264587446643253417),(1164,114363102445735),(1165,1094503917638443206),(1166,14497276047),(1167,118761685909711),(1168,15436791929),(1169,16108011632),(1170,279803768576604364068803043350),(1171,8486484160887862321179),(1172,1059731987518848873676346228762),(1173,1026937277300465809),(1175,118209782366383),(1176,127558852329543),(1178,1053908840372248633),(1179,1026940026280878283),(1180,8412692695292820635790),(1181,15704342615),(1182,15705358442),(1183,15436562490),(1184,1058448728514674830),(1185,711654512695975969),(1186,2515288693821595256373964144181282),(1187,1044962121573015718),(1188,16107880560),(1190,37783101309046414865981457),(1191,117659825176744),(1192,8265123235304366096417),(1193,12885614656),(1194,10551947470165694996494),(1195,86441775180659589822799886),(1196,34156139369260888915304480),(1197,12214345785),(1198,1491031),(1199,1753270),(1200,1040440377856114857),(1201,11142315338119512449038),(1202,1008911880251637793),(1203,127558852591791),(1204,1013423728900579470),(1205,1013406134097330321),(1207,282280554095039643588122443794),(1208,968374535870169230),(1209,1094498968695120022),(1210,11806479192865622130736),(1212,8486484144393913065499),(1213,13577348635934796931113),(1214,96718677547955175890878481),(1215,8670811988390934077609),(1216,10551974489564368805902),(1217,133605831123122),(1218,309504657079788838461712367642),(1219,96768164479022),(1220,8855477611151603654824),(1221,34154552733070276633559054),(1222,23878056036510077672480790),(1223,8523422700980246069390),(1224,1044962122311065775),(1225,1445673074652528654),(1226,19647258394216945615552526),(1227,106692315775975039995224123),(1228,1139513522008596634),(1229,3514721),(1230,2892097),(1231,1445708812874547232),(1232,24181431311148993462222862),(1233,61355900246275644908060686),(1234,29319845682366284873023505),(1235,127007485984943),(1236,118211460325521),(1237,3383643),(1238,91277847339953085911261201),(1239,1040432681274703918),(1240,3416379),(1241,2580767),(1242,118761684787223),(1243,9298212975316300472413),(1244,1040449725382910154),(1245,29319845722916825407553568),(1246,1026944424327389391),(1248,1094477526070509711),(1249,16913186940),(1250,13825917006),(1251,747804643539490373091471999016),(1252,138552827887740),(1253,1040432131183337622),(1254,1139536064883155144),(1255,1085481323207401670),(1256,2892119),(1257,14315123807345938333762),(1258,1135006073687965820),(1259,14362820666),(1260,10603913246),(1261,14362591262),(1262,12215107614),(1263,16309330098),(1265,1013397337870090382),(1266,12987070831177367224352),(1268,16241918016),(1269,12886392896),(1271,15033876576),(1272,133055269830720),(1273,118761685827751),(1274,1094504467595583658),(1275,450584),(1276,19647258394225192422604814),(1278,3383631),(1279,2892111),(1280,29319698112943135964528654),(1281,3416411),(1282,1040449725382910094),(1283,2744607),(1284,1085494517078286505),(1285,1876182),(1286,1044962120432017583),(1287,1040432130981970062),(1289,34155069322960886986653713),(1290,19647110820264355939139598),(1291,16309330130),(1292,539769061058762446553242501160),(1293,8486340030308973068315),(1294,1058448728514674833),(1295,3481969),(1296,8412701705241055789210),(1297,15237573604870793191453),(1298,127007553347726),(1299,19647258443765338347929626),(1300,11806208971939372072977),(1301,19647110820272602746191886),(1302,34156139369243293977493518),(1303,8634058125027915120782),(1304,1053962173465280654),(1305,34156139382775536758947882),(1306,37783211921949166198521888),(1307,4612172457219889520669),(1308,102816753819802),(1309,19647258443769736931311642),(1310,113811198918822),(1311,1094477526070509718),(1312,247607957051759260403119570954),(1313,264949393987766175309473579026),(1314,11142315338119445266446),(1315,1008872843427455033),(1316,19647258394225192691040270),(1317,114363102060686),(1318,9298023808193931870364),(1319,8966176091094701007063),(1320,1080977169931051089),(1321,1080990916444282979),(1322,1089990971020722319),(1323,837765196256469035),(1324,990912328639144095),(1325,1085492868750647503),(1326,1094495670428688586),(1327,11584825526706189361181),(1328,11585118260681968443421),(1329,1058466322848465038),(1330,11585361481450796834863),(1331,3481963),(1332,32644945066126123295170586),(1333,842269349196808334),(1334,96218677321870),(1335,7600878300365559554063),(1336,3416427),(1337,127007553347743),(1338,14020088508102268911676),(1340,1094495120404332698),(1341,13577366650333239574576),(1342,1040449725315760270),(1343,86441406191725022686732313),(1344,968389380955103382),(1345,14430126247),(1346,8412710711340798935190),(1347,8412710711340798976150),(1348,864778549226750016),(1349,1026944424662982860),(1350,118211594543254),(1351,100615380688935),(1352,37783101309053012942479389),(1353,12886417581),(1355,1026944424931451080),(1356,71635164107590728847581198),(1357,1094477526070542490),(1358,3023201),(1359,1094495120471548054),(1360,133605361385687),(1361,1094498968963555482),(1362,1058466322915647686),(1363,118211594494102),(1365,120410617782426),(1367,1094498968359362743),(1368,8855486607906504507534),(1369,309504657042854804172140847118),(1370,127007620407462),(1371,1292566082363932698),(1372,11806479192865420607517),(1374,13356005721448725102666),(1375,32342381650910976496230442),(1376,1094478076094881946),(1377,1292586425275514912),(1378,29319698112917294823981070),(1379,23879015370781403396653070),(1380,10551803340134145040406),(1381,936845490254913676),(1382,1040449725517127830),(1383,12765709902292852490266),(1386,29319845736440270149648410),(1387,1094498968359354550),(1388,1139539913509396685),(1390,1099011914909311159),(1391,986376289995956366),(1393,94904624852840169098043423),(1394,29319698112943136233275424),(1395,118207567044691),(1396,29319698112917294823981078),(1397,13577312604388730871887),(1398,27808651491859996669722653),(1399,1089990971021189270),(1401,1085494518957400233),(1402,12987052816778052313120),(1403,304929226402487328758542961326874851360785),(1404,1094498968963571890),(1405,37783211944482009621430304),(1406,2170470394864720200476963125854239),(1408,1589839395724034140),(1409,8966135553749580988598),(1410,14497276114),(1411,13960339658),(1412,1080990919330308294),(1413,8634058125577939419334),(1414,34156139369260889183813712),(1416,133606435217622),(1417,13356171447),(1418,111225344855148633803726895),(1420,1135040711928479954),(1421,76171292811814382176207058),(1424,824256049930616982),(1426,824254950418817166),(1427,8265109735504090824902),(1428,1982488),(1429,1876083),(1430,7084382989203323306126),(1431,14020088512500382269497),(1432,1058460275534569670),(1433,4908937406033245095285073406222536),(1434,29319845686895725909377038),(1436,3579082724901046706193),(1437,1008924528259776712),(1438,123617277192009961460531234),(1440,8707921672962785788108),(1441,70730683825120790760251596),(1442,869297544366366874),(1443,1099011914909573335),(1444,1040450275608510671),(1445,23878683284360327426474001),(1446,10551893412126692425745),(1449,1292583126337929242),(1450,104576695564619044209549341),(1451,13355924648406880313355),(1452,127008761307319),(1453,13023964301730452537376),(1454,1058448728716075162),(1456,7600923328665922953231),(1458,309519165923762277076787503121),(1459,19647258430245742634549270),(1461,1040432681274695830),(1462,8966158070098450620623),(1463,104576695564622343550132250),(1464,118208238706833),(1465,9298140877039728304144),(1466,68917073739274662092333259),(1467,1878069771875745852),(1468,111225787599529900205940815),(1469,73148867564292370530435279),(1470,70730683838633239379574991),(1471,120960976511003),(1473,34155991687204313848217632),(1475,66498742345067554189582476),(1476,118211594076303),(1477,9298140884736309698590),(1478,1139544311555612853),(1480,29319845722916825407553565),(1482,792357796324418850233786949664),(1485,127558852665527),(1486,2744641),(1487,127008761258150),(1489,15034163405),(1490,11806353092076122865689),(1491,118761684885575),(1493,8929264583050610270409),(1495,1085494518957662409),(1496,133055538471123),(1497,127008761258167),(1498,1950141653927059482),(1502,127008761372855),(1505,127008090284182),(1506,29319845686869884500394006),(1507,1414228699687387195),(1508,1585388571379499040),(1511,120409073909919),(1512,1094477526137757862),(1513,127008090284191),(1515,34156139261164601313984526),(1516,85771571175457),(1517,1089973376687325334),(1518,1089998115900416150),(1519,1089998115900416159),(1520,1441253589946597408),(1521,1085496717980852429),(1522,127008090284215),(1523,11806479192865622130720),(1524,11806479192865622065184),(1525,8966171583096624423118),(1526,309517351944682983435171766286),(1527,109411734719749163661615131),(1529,10551785325185745502233),(1530,118211594469399),(1531,11806208973588706598929),(1532,1094478076094898330),(1533,133603213639863),(1534,105565330604089),(1536,1044962122311327951),(1537,601708682971479263127449272524),(1538,1058470170803519662),(1539,8043708243427744768027),(1540,8412701696994047139994),(1541,1085496717980590253),(1542,67707557569739948162424879),(1544,123616834470152191827386402),(1545,282280554205729115229634494482),(1547,1026942225639629000),(1548,32644945066125572801159182),(1549,1040450824424702118),(1550,1040455773166624934),(1551,123707272953910),(1554,1026938926433222798),(1555,125908511481958),(1556,8412692696942356586638),(1557,1630414672719790122),(1558,128107534688406),(1560,1040432130646196270),(1561,15503999119),(1562,1040450275608436886),(1564,127007553347729),(1566,1040450824827379878),(1567,264946674421302480245042307086),(1570,126457663111246),(1571,126458871070816),(1572,13577312602188029493265),(1573,14430126223),(1574,1058469622188712090),(1575,15436791990),(1576,842261101920100502),(1577,12987070831177165439005),(1578,1876023),(1579,138553901629564),(1580,12322934001327489499150),(1581,7600923336362504347663),(1582,15704965226),(1583,12765561280206010277919),(1585,96218006151318),(1586,11812593834),(1587,810742502202261534),(1588,864790096045736000),(1589,1135040711928258738),(1590,96768768655519),(1591,1085463729074913439),(1592,1094503917571063974),(1593,1094503917638443174),(1594,102816753819818),(1595,8375664084311025746090),(1596,121510666354899),(1597,837765749569536142),(1598,1139539913509134509),(1599,6491118844266153468700924303376398),(1602,119853277724761),(1603,833266548525547670),(1604,126458468417626),(1605,12215091228),(1606,12322906976431257542670),(1608,118209245339802),(1609,1089973376687399062),(1610,118208238706830),(1611,73147945028897312072712335),(1612,1139513522210095274),(1614,37782879758955350617096239),(1615,127008761053359),(1616,1914091971288039472),(1617,711635268088307742),(1618,12987016787981905813536),(1619,1053944579802652841),(1620,13577348635934797389872),(1621,133053122068510),(1622,86867928686625),(1624,12765628834750780792858),(1625,990912328639144093),(1626,131957033476264),(1627,131957033476281),(1629,6863008500583537827867),(1631,1094503917571219657),(1633,123155906691105),(1634,132501755133982),(1635,1135040711928217778),(1638,15033114711),(1639,15034138713),(1640,9298212923638247186507),(1641,66498483964537087903039633),(1642,1058472916629209118),(1643,129203220455454),(1644,128104850071694),(1645,8634098642579275219111),(1646,1751956333764345895),(1647,8855364996965891448886),(1648,264946673867810079443064709137),(1651,9298086833846011830353),(1654,12349530255),(1655,309519165923789313519502458912),(1656,13356005721448725102634),(1657,7084252339176946802713),(1658,1080990919329906854),(1659,1053944579064004651),(1660,309517351981630540618521722909),(1661,8707921672960638042284),(1662,101167352111263),(1663,8265069165717538734161),(1665,16242032718),(1666,98967590600824),(1667,132503030833198),(1668,12765628834200420999194),(1669,13355924648408021327914),(1670,9298253512116429856951),(1672,14462634693044667080722),(1673,8412728729038313152669),(1674,124806650757288),(1675,8412557571359201657000),(1676,8929151952371149840465),(1677,990912328102273181),(1678,68915671624569631903293594),(1679,309517351501898090115840081937),(1680,1094478076094898346),(1681,127558852731046),(1682,1053969871388991654),(1683,1135040711928275127),(1684,1040432681274720431),(1685,1876071),(1686,69823878640316744065187990),(1687,19647258425742143007178777),(1688,118209849516198),(1689,10604142622),(1691,1040418382992457758),(1693,10551929462364255281166),(1694,264943047090355745753244368913),(1697,981870484633411611),(1701,264946977058585753522872246294),(1703,117651435413527),(1704,15436529688),(1706,15436529779),(1707,8633913996085943459883),(1709,15033327712),(1711,711654509138894875),(1712,14630674522),(1713,827014676003959742973000204302),(1715,225322920576877649162462814222),(1717,1035926881885814886),(1718,12483190842),(1719,225322920576877649162462814225),(1720,8966144560948835467414),(1723,12322780866295170981919),(1724,1139544311555645621),(1726,87971601793167),(1727,11806425149670160719904),(1729,11806208974138932191257),(1735,1099011913835569335),(1737,94907429095759373452927002),(1740,1026919682966642856),(1742,264946673646399610962649014289),(1743,100616052662426),(1744,10551803340134145040398),(1746,122408351372412926619615298),(1747,11806461196059701379097),(1749,1053944575439527979),(1750,14631223386),(1752,1135036313881764015),(1753,7600896314764337471503),(1755,8855491099955487432747),(1757,123315045737123898500644930),(1758,16912924796),(1761,10551974491763392094230),(1763,12483739706),(1766,16107618416),(1767,5838725143),(1771,14362984526),(1773,981886981401468955),(1775,102261091672122),(1776,12987435648586110173216),(1778,15436611648),(1779,14362476560),(1780,14631485530),(1781,138546787393625),(1783,1134992876058189917),(1786,12987588805058301231136),(1790,14362574876),(1793,846779545692659869),(1796,264946977058585738679398121486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1462e485cf11a1 0x17e1338d131755 0xa6c14e82471475 0x2a60bc8b6b00cb) (w 0x1e72074c1fd0609 0x40a04ac3fd012a 0x3452a40ed8082 0x23ac3338a1481df)) (q (w 0x1241078281041e 0xa1c1418a3a83cb 0x89e32580ec843b 0x1b6212ec9b50775) (w 0x129c02f42618dee 0x119c350405f9162 0x23bc5f342e188c6 0x80c4d742f592aa))) (q (q (w 0xc5c6bf8315053a 0x1fb428f81ee8677 0x144405816902f2 0x147c49883ba86b7) (w 0x152428d835b10d2 0x1a3c48889fd143e 0x87c68c88690d12 0x1644c7435b8e92)) (q (w 0x202c05185cb1162 0x15b21bcc0cb00a2 0x14440583ad827e 0x15c18243b18196) (w 0xa74189835b07e7 0x20f42e583030216 0x14440580a300de 0x181446583790196)))) (q (q (q (w 0x13845e1435b8762 0x202c05185cb06b6 0x232a1adc0cb00a2 0x20f410f83798c0a) (w 0xec6028880b00de 0x1fb41bcc20f06f1 0x20f41d8874912d6 0x14440580a300de)) (q (w 0x325c5ee43b18196 0x28c2e5810b020e 0xff6028880b0196 0xbac217c60111a5) (w 0xd6c1fe813b0f26 0x202c037883d0762 0x5fc0b5435b80a2 0xa6c32e8a931a2e))) (q (q (w 0xa40b486170532 0x244408081ef03da 0x1a24046808f11da 0xfc10683190dba) (w 0x25fc279417f823a 0x2a4c68b8197083e 0xec60bc8b6b0536 0xec21fec03b1429)) (q (w 0xac40bf8305014a 0x1f3c42988b10ee2 0x20f42e5850511a2 0x14440580cb00de) (w 0x5fe42c835b0f6e 0x2f6a219c17917b5 0x1a2448881ef02d2 0x1fb401f820d1452))))) (q (q (q (q (w 0x1edc08e85cb0866 0x20f43b882b106b6 0x2344028880b00de 0x32c0bf80a510b2) (w 0x28aa0bfc0511016 0x21a4024837986f2 0xd6c3db811906a6 0x32c037883d0562)) (q (w 0x5e43f6816911a2 0x10ce028880b0b96 0xec024896910d1 0x1fb42198379089b) (w 0x5fc2e5816902f2 0xac41ad87b70232 0x202c037883d0ee2 0x22a1bcc8d100a2))) (q (q (w 0x2cc07980f704e2 0x17a418240f38202 0x1a2418c88eb0406 0x2a2c01980f311da) (w 0x51402f84e308da 0x4640bf85cb1162 0x1dc4158835b0f6e 0x202c065806f107a)) (q (w 0x232c1bc88d100a2 0x11bc61a405f8c0a 0x243c046888f152e 0x32c2e588b10206) (w 0x10ba079c35b0f6e 0xd6c3db81191572 0x202c037883d0562 0xd12138c8d100a2)))) (q (q (q (w 0xdfc1dc83bd079e 0x2dec24486a710d2 0x1e405a888f0c32 0x40c48780f30166) (w 0x1a2447689fd0202 0x214c02f879304e2 0x172c28288750f9e 0xd6c3db87710232)) (q (w 0x202c065806f107a 0x17e30288cb00a2 0x27f4079c25d0205 0x11b448e427191da) (w 0x22c401d805f07e2 0x261a1a2c0cb02fe 0x1a2418c88eb0406 0xfac236886904e2))) (q (q (w 0x17c46583c707e2 0x4640bf88b10c0a 0x1dc4158835b0f6e 0x202c065806f107a) (w 0xd141bc88d100a2 0x11341a9886880bf 0x2945ee42718092 0x8c467a84f31282)) (q (w 0x9c41828b2503fe 0x202c1bc834500be 0x1edc06585cb00a2 0x21a202fc17f06b6) (w 0x5fe01d8049140a 0x202c0ed820f1079 0x76e02f889d00a2 0x9c620b84390d69)))))) (q (q (q (q (q (w 0x1dc21a2c0a50fb5 0x17c44e88d108d2 0xde602483ba86b7 0xf3e1e4849109a9) (w 0x144405806f1079 0x10be0478618882f 0x2f6a219c0d31a39 0x5e418688b10762)) (q (w 0x105c028880b0b96 0x14440580cb014a 0x10e632781028763 0x1dc2226c1330ee1) (w 0x60c0f54463855a 0x144052880a88cf 0x73c0c644bd8196 0x18c0808079004a))) (q (q (w 0x98c01f810300c2 0xa40c181c4804b 0x4040f781ed00f2 0x98c32586710206) (w 0x21dc1aa83c280c3 0x12443483ed144a 0x943a480610076 0x214c4578319062e)) (q (w 0xec43f684170f9e 0x1b64314864b0d26 0x9602f889d09ae 0x172c027898f0195) (w 0x8343a484bd1162 0x105c1d887ed00c7 0x2c41b1801c831b 0x274153831504d2)))) (q (q (q (w 0xc31381d30c5e 0x1e469d802b0c1a 0xa941bc83b90202 0x8240c688690092) (w 0x18dc4fe8025041a 0x1b6436686930c96 0x1f3c42988af09ae 0x105c02f889d00a2)) (q (w 0x234a001c3b10fda 0x105c173801d8bfe 0x134c4ff83bc804b 0xbbc0b58dbb0a16) (w 0xa405a802b03e2 0x19c402482850c2e 0x186c32582a500f2 0x9416281d30cb2))) (q (q (w 0x1f3c42988af062a 0x227400183cd00a2 0x105c102820900be 0x9643483b10fda) (w 0x185c014871b03e1 0x1f3c42988af058a 0x1fb425e80511016 0x105c14e80790762)) (q (w 0x2c415387708163 0x19c432582a5004a 0xec43f68049082e 0x1bb400e402590d2) (w 0x9436c84d311a2 0x105c3e78853115e 0x21a41e683b10fda 0x9602f889d0006))))) (q (q (q (q (w 0x1b9415485b7005d 0x234c6dd8da50c36 0x172c46885050bfe 0x22743e78853115e) (w 0x814104857500be 0x134c20b83b10fda 0x1a44486899b005f 0x21a41e680250d1a)) (q (w 0x9602f889d0006 0x23b448686cd005d 0x12401281010c8a 0x21a41e683b10fda) (w 0x9602f889d0006 0x7b403c80290c31 0x23b448882a50202 0x118c59e402f8092))) (q (q (w 0xc6418b87cf115e 0x17fc4698dbb082e 0x17c44e8853115e 0xbc6dd801c8163) (w 0x214c45780b10d12 0xf341d887ed0f9e 0x17c44e800310d2 0x18418c401d804a)) (q (w 0x134c4dd86d90d26 0x21a40248025003a 0x22743e78853115e 0xec43f6841700be) (w 0xc6415b88d0803b 0x139c19e4025882e 0x109c60e8c3d09e6 0x7b422881690346)))) (q (q (q (w 0x5fc566835303de 0x12f41d887ed1162 0x1a2448885cb0196 0x7400183c7004a) (w 0x105c00e80630f6e 0xd6c3db83b10fda 0x1445ef880a8007 0x41a00ec0030b96)) (q (w 0x2342012c0cf026e 0x2274175849f0696 0x21ea017c41700be 0x266c26b83c714e6) (w 0x234415883190d22 0x1dc41ad805f113a 0x1e4c0128749041a 0x172c2ff88d3005e))) (q (q (w 0x1fb425e8003003a 0xc72001c4170762 0x63c307401d8642 0xbe233866a804b) (w 0x30f415881691455 0x2cc4213833d0ee2 0xd4c2a684f30076 0x21a40ca898f159a)) (q (w 0xc7406583c707a2 0x17c44e88b111a2 0x232c0ed84bd082e 0x1461d887ed0006) (w 0x32c1e8854d10d1 0x105c02f889d0642 0x232c25e83b10fda 0x234402884550006))))))) (q (q (q (q (q (q (w 0xc6403083168007 0x1d407f40518d26 0x172a030c08f015a 0x19c463f40038006) (w 0x113400140638d26 0xe02f889d082e 0x2a9202fc3d11401 0x314203ac37306de)) (q (w 0x124c23a40b18276 0x5fe1e9828a816b 0x63614d82cd0401 0x1d0444c8d9d0f55) (w 0x7440e382c2831f 0x73e4ad8bfc838b 0x25520edc2270d65 0x34ba113c0c516a6))) (q (q (w 0x83c5c1428b8232 0x2060dc8080856f 0xc12166c21f0b01 0x334a040ca290102) (w 0xe0c59c42ef8972 0x21e42ea8806863b 0x28541448a2a8643 0x902140c0490502)) (q (w 0x2792144c15d02c2 0x21a1adc4931602 0x21e10788eb0092 0x32921b1c8ed0201) (w 0x25450a43738926 0x105e24a847a8763 0x10a6214847f081d 0x14a226c03b0201)))) (q (q (q (w 0x116435044638b9a 0x2ec20b445988ae 0x7241348a40882f 0xc6403080ad0312) (w 0x73c1d8447f815e 0x84c10c87e48763 0x305a25cc317062a 0x12f61e083c306de)) (q (w 0x12fe0bb8a3f117d 0x252223fc47f0629 0xa4c25f828d125e 0xa340bc8922851b) (w 0xa3412988be851b 0x22340628824851b 0x7ae10781ea897f 0x11f2260c2d91821))) (q (q (w 0xe942b344c387f6 0x13266ef87fa898b 0x289226ec2ff1c05 0x83c4c344e7878e) (w 0x8940b344eb8406 0x81e1ea820689eb 0xc1228fc5cd105d 0x281c6bb45218402)) (q (w 0x33fc44d452d854a 0x124c18e454994a2 0x1e8462d8258863b 0x53c0804259905a) (w 0xf541dd414f818a 0x15fc1b380248777 0xc5447887b886cf 0x2f4451f829d011a))))) (q (q (q (q (w 0xc544c987b88a97 0x2f4451f829d011a 0x64c51c81668acf 0x1ca41bf8abc8ad7) (w 0xf141d283c28afb 0x16de00b8918874b 0xb0462f85970b31 0x190c4d88a030e3e)) (q (w 0x165e2498955018a 0x16666eb80fd10c5 0x279403080450199 0x1ee42b3854b14c6) (w 0x27c0068305199e 0x28fc4bf80a5002a 0x37c47686331336 0x1a343488171032e))) (q (q (w 0x2e940b3830b0d12 0x62c15d82d704ea 0x235441f829d04a6 0x333a030cbfb1526) (w 0x266c26b8455068a 0xfb43a580810d22 0x34842a28b07078e 0x2fec14e8d2700c2)) (q (w 0x349c2778773107e 0x342c48a2480c3 0x5f41ab8a3f0a2e 0xc941d7874a8103) (w 0x20fc030810f026a 0x43c453896480c3 0x3341d780f0819b 0x5451f40cd821e)))) (q (q (q (w 0x98469040f1802e 0xf1c2a2826189ae 0x3466783c3078a 0x3c45fd829d014a) (w 0x151422d82608a97 0x30941e283c700a6 0x152c14d800f0b6e 0x62c03080cd1bca)) (q (w 0x13bc5fd829d04a6 0x3c42ff8d270102 0x18142cc8081120a 0x2ad4297406180de) (w 0x2fe2040c9610a2e 0x169468684830bf2 0x94c1cb84ef155e 0xbfc30540cd97f6))) (q (q (w 0x151469082d501b2 0x2040668a630aae 0x341e183a5078a 0x94c00980a5013e) (w 0x604305418b81e2 0x2fec2a28c751a2a 0x986129829b02e2 0x9842d2859f1a19)) (q (w 0xe941e280cd0a62 0x62c14d800f02fa 0x62e0788bfb04a6 0x2c44066817d0101) (w 0xe941e284df068a 0x343407882530786 0x2065fd818b0c02 0x1662066c00f1381)))))) (q (q (q (q (q (w 0x18403780cd0102 0x15ac68a865680c3 0x64c1298a9b03ae 0xa5414d8bf904ea) (w 0x24d4463408184a6 0x3e628080f88317 0x15920ebc46d0be9 0x51417741b7836e)) (q (w 0x9d624c8cf884c3 0x2692042c0fb0109 0x53433042ef823e 0xa5e14b8acc88b7) (w 0xa5a103c043040d 0xddc12b429786a6 0x83447c810084af 0xbe468a4377807e))) (q (q (w 0xa2c3b942f985fa 0x66c02d8ab085fb 0x120e1ab8967134e 0x1b2a24cc2030b29) (w 0xd645844545881a 0x24ac4d4454b97a6 0xd4c37e89f28acf 0x1e222b5cc1d1866)) (q (w 0x23408145958176 0x167e02187468b33 0x255a2dbc45d15c9 0x36f2183c2df060e) (w 0x78c07a45c18926 0x224c57e882881eb 0x78e43687bb1192 0x17963ac82b1104d)))) (q (q (q (w 0x20522fac5c90ead 0x17de3d2885b018a 0x2c822fdc0c51a11 0xe0c113460f8322) (w 0x189e66888928c4b 0x20fa314c6211251 0x190458a4325864a 0xe0c29c462f8f4e)) (q (w 0x19066d689c518ba 0x124080823d00a1 0xa741cd423d8c96 0x8f21cdc1a3125e) (w 0x27941a586d905ce 0x204c40e8ddf0926 0x8f640c88150f82 0x1e943d587df0f69))) (q (q (w 0x25fc0cb8bd08c9f 0x124c436416d82da 0x1a4c18c89ea8caf 0x1ca4320465d8db2) (w 0x216a320c4d50d9a 0x8ac27a46578cae 0x5dc62581fe89eb 0x169c127860b09ea)) (q (w 0x1bc2ce8605142e 0x83439f459d8bfe 0x199e09b83ae8cc3 0x3e62a380f90a9d) (w 0x20b2335c20f0609 0x36ea346c83b07a2 0x1a5e26984d7079a 0x12342f985510b21))))) (q (q (q (q (w 0x164620685a3090e 0x64b7800108b5 0x28c3a882b10f71 0x72a22dc29d052a) (w 0x8a463341cb86ca 0x24bc4ee43658446 0x68c685469993b6 0x1a8e2f488e88d3b)) (q (w 0xd9412682511955 0xc4a126c6990d46 0x1c8c3498a1f0e0e 0x357c3be43138e4e) (w 0x1e2c25940b98172 0x2e440c43658976 0xb7441640b99a86 0x6ac43244b38f06))) (q (q (w 0x20fc6c187728977 0x1a8e65d87fc8d33 0x1a964af8af311c9 0x5cc5e8819f0a2d) (w 0x187e30f858082e7 0x134a166c3d50599 0xc5c18a84d50396 0x23b431d86890d9a)) (q (w 0x8a0e5c2dd0c86 0x4dc3a5463b94f2 0x18144b246a78f2a 0x93c04f89ca8d7f) (w 0x31bc636822b129e 0x23944af81790196 0x23940be829a8d83 0x27c4af46cb92be)))) (q (q (q (w 0x1bb614e839c8dab 0x23946fe81250e1a 0x257c037883f13ae 0x55237ac0530b8e) (w 0x199c14e8de7041a 0x235416f86f5073a 0x164c282827d0bfe 0x1f44037883f10aa)) (q (w 0x257c463830511ca 0xb1c30e86890196 0x2cc36a86cb048e 0x14c2e386c119ee) (w 0x14c2e3877313ae 0x5f4268829a8d83 0x13b4352839d013e 0x1bc06588e50d82))) (q (q (w 0x107c67a44d192be 0x23944af84d1073a 0x13b42bc895e873b 0xb1a20fc8e50196) (w 0xc140d18d770cfa 0x3e4605856506fe 0x260c2d4824702ce 0x1a94250833d0816)) (q (w 0xe744ed80dd083e 0x3c41ab89d71bae 0x5f45cf8519067e 0x32c472895f09da) (w 0x4c207cc0b31416 0x4c6276834d197e 0x1dcc41f82a31749 0x49609287888547)))))))) (q (q (q (q (q (q (q (w 0x1d639880750679 0x27a21cec5c3107d 0x379220fc0a30102 0x1346007801118e2) (w 0x2b022b2c4a70221 0x2a642a742f185e2 0x32fc19e45478a8e 0x9e407b454f8802)) (q (w 0x3446be8ade81ef 0x16a64a9882e84f3 0x31423e467d80de 0x83401f80508d4b) (w 0xed403080ca807f 0xa6c0cf8d168d83 0x1ee2365c4ff0532 0x2bba36ac7730232))) (q (q (w 0x5f40528bc3052e 0x2f9c47788fc8deb 0x1c1e0068a4a8def 0x2a32197c20f065d) (w 0x94c2ab470d814a 0x1c6e03781108aaf 0x3a6101820f01d1 0x30cc0ff858b0a25)) (q (w 0x5f4645472382f6 0x14641ac8dfc8e63 0x166e3ca859b0e62 0x15a6619817b0ad1) (w 0x67e289819f19e9 0x6861bd81a10a5d 0x29434d817d0c7d 0x1e542e28dfd0f1a)))) (q (q (q (w 0x2b521bdcc8b0b36 0x170c3ca459b8f2e 0x4321bdc37b0f26 0x63602b8177031a) (w 0x18fe475899d0ff5 0x1cc603d825b1481 0xb7c30684b91019 0x12e63fb87bf1002)) (q (w 0x264029898f0e29 0x18743fc86890972 0x2acc160803b0082 0x200416f81af0e62) (w 0x2343fb87bf1006 0x1d5a109c2130432 0xf425c808f811e 0x187431086890202))) (q (q (w 0xb7c10982c30d02 0x92c2e6809c807b 0x184415686750c5a 0x1ec12d87310c2e) (w 0x6bc0d4861d0582 0xf418b82170d12 0x1fdc3df880105be 0x25746128052807b)) (q (w 0x4043fc803b1006 0x23434488ed169a 0x27401e8314813b 0x164c095403d85be) (w 0x5ec62581fa813b 0x14dc23e87fd081a 0x257c38a85dd0bde 0xc1258083101a))))) (q (q (q (q (w 0x86430a8673013a 0x68c0d4825b0406 0xb0c1608be9062a 0x26c4501871f0d12) (w 0xf407f864311da 0xddc18288010f7e 0x87407f403d85be 0xf616f803d0b56)) (q (w 0xc38a80a10a89 0x9f42ea80530b9e 0x4ae2388bd28107 0x173c00184ed1865) (w 0x4aa0d4c27d0e2a 0x43406d81310276 0x2b5c20480a10216 0x1c5427681a90106))) (q (q (w 0x175402985cf0006 0x284029412b84fa 0xfec2cd41af8baa 0x138422985ff13de) (w 0x2f4c1ac854b08aa 0x43408780b3019e 0x6a409581af0216 0xc2ea805309da)) (q (w 0x20c6d687150b9e 0x314c4f7412b84fa 0x17fc64584e11b7a 0x1154087827d019e) (w 0x36c09d84708353 0x11f44d586cd0352 0x114c5d783fb0812 0x14c5e983590a96)))) (q (q (q (w 0x1c542e780030baa 0x2cc13e80831b5a 0x20fc16e82a283f7 0x13541e9874b027a) (w 0x1b1c4d586930d9a 0xe0c0878495082e 0x36b42e4812b118e 0x42a109c27d0106)) (q (w 0x21ac1c1810d03f6 0x1c542ea8053131e 0x172409588c7116a 0x28413e80831b5a) (w 0x14a0fdc5d500a6 0x378210cc5d5192a 0x4dc41f81cf16b6 0x21ac10987950272))) (q (q (w 0x84e08785c904fa 0xaf43ca81390545 0x1ca423d84170a7e 0x1b6436686931356) (w 0xf0c1bf83c709aa 0x36b4109835314fa 0x7ec272812b118e 0x21f410c810f1b7a)) (q (w 0x175402987150bfe 0x4e62e4808304fa 0x22d4109c0a1131d 0x9f42ea80530e2a) (w 0x1b340d4421d8b92 0x2cc6588bd31356 0x87443581af021a 0x36b443e8139104e)))))) (q (q (q (q (q (w 0x172409588c70106 0x175402987150bfe 0x27ba09cc21904fa 0x9f409c81a98c0a) (w 0x6be3008dbc8273 0x73c645874b16ca 0x50409d813f107e 0x231c13e80831b5a)) (q (w 0x172409c88cd0256 0x1ca434e80e88283 0x21ac6fa86cd0cba 0x73c2e4883f119a) (w 0x14c24a821304fa 0x36b445a87150baa 0x139409588c70106 0x27bc087813903f6))) (q (q (w 0x3a613e85c90282 0x197426b845517a5 0x3a435383db043e 0x1c542ea8053039e) (w 0x27bc0878139119a 0x172441f827d0282 0x29f2109c60301d3 0xc6c32086cd0afa)) (q (w 0x1c542ea805307b6 0x231c2a9827d1b5a 0x4f407442198b92 0x36f443e82190e96) (w 0x43c0a089ef0426 0x1394095808304fa 0x172409c88cd03f6 0x3a62ea8053192a)))) (q (q (q (w 0x1374645812d0869 0x180c685883f0346 0x1ab44fe8a710d9a 0x36b4435838318b2) (w 0x172409588c70106 0x18044f780e90076 0x4b6074805904fa 0x29c4685805714ad)) (q (w 0x27bc0968c590d5a 0x21ac1c1803b0c02 0x4ac46380e900b2 0x9f40418dad0b92) (w 0x2f5c29a89a0825b 0x1d2c18283d50422 0x4b427282430096 0x16443583830076))) (q (q (w 0x1754029871501d2 0x36b42e4812b118e 0x3732096c27d0106 0x4b613e812d0bfe) (w 0x27bc09a887d0c55 0x1d2c3038605107e 0x2f4c02583fb08aa 0x16443583831896)) (q (w 0x231c2ea805301d2 0x20c6d685c90256 0x4d613e8715025a 0xfca09cc04b01d1) (w 0x1d2c1ea8bd70422 0x4d446685530272 0x21ac1c1812d1b7a 0x231c074803b00b2))))) (q (q (q (q (w 0x1ee40418dad0256 0x27ba041c27d0b92 0x121c545848d09a6 0x3144cd8dad1556) (w 0x2fa401e86910166 0x22d413e85d500a6 0x3a608e84550b92 0x3a4095c5ff1b79)) (q (w 0x8c4117874b107e 0x4d42e487b904fa 0x181c4f540e98406 0x17fc6de812d993a) (w 0xc14463820304fa 0x17242e7800309da 0x31401e812a8273 0x20fc206811d1b5a))) (q (q (w 0x8c411780e90e96 0x9f42ea80530272 0x13b446381350f72 0x3a62e485cf0006) (w 0x2aac243834d0955 0x1e546d6840d11ae 0xf405980b7018a 0x8bc3a5883f023a)) (q (w 0x1ee42ea80530462 0x13b446388b5026a 0x3a42e485cf0006 0xf613e85ff1b7a) (w 0x36f401e812d0609 0x9f427688c70bfe 0x80c2e485cf0006 0x9f408f81a8807b)))) (q (q (q (w 0x68c2c38cf681d3 0x35bc1398dac823f 0x8d43a58d0501d2 0x9fc4f5823f0476) (w 0x14c2ff8dbd023e 0x173c001827d0baa 0x4d42e487b90576 0x3a6182803d0406)) (q (w 0x300460e858d1231 0xb7c6de411f86a6 0x21ac5a685ff0b56 0x4746d680c5023e) (w 0x1d2c682883f04e6 0x8c41158225045e 0x1754029803d01d2 0x1ee42e7800304fa))) (q (q (w 0x16aa01ec1350b92 0xa0c4c240e985be 0xb7c07488fd050e 0x36b40628607107e) (w 0x36f409a85c90f72 0x8844f7411f84fa 0x17243dc827d0c0a 0x4ac2ff811e8257)) (q (w 0xb7c17e411f826a 0x17fc6de8607107e 0x1ee413e8dad018a 0x14c581811e8257) (w 0x173c001827d0baa 0x1814238411f8576 0x330c574412d97d6 0x18141e383ed13de))))))) (q (q (q (q (q (q (w 0xdc4046812d0e0e 0x2a0c28b845308aa 0x121c05983591542 0x9f42ea8053081a) (w 0xc27685c90f72 0x172408f812b0b9e 0x2443b9411f826a 0x2df465f8c168257)) (q (w 0x8c1a983bf123e 0x296c4708b6c825b 0x1642096c023025a 0x188c38f85a7178e) (w 0x2bec36c86cf0b5a 0x27bc6de82df09a6 0x181c30285ff107e 0x1034246803d08aa))) (q (q (w 0x172445a811f025a 0xc13e85d500a6 0x72c6e1403d8b9e 0x322c4f7883f016e) (w 0xd342578a970c0e 0xf454f88d7011a 0x215445981350f72 0x47c096848d0fa2)) (q (w 0x175402985c9116a 0xf62e7800304fa 0x23464580b71789 0xfbc54384af13de) (w 0x1ee401e83c706da 0x4b4206848d026a 0x14c2e488b5023e 0x173c001827d0baa)))) (q (q (q (w 0x18143038324807b 0x1c542e48135007a 0x24447e403d84fa 0x4b607d8082823f) (w 0x108209ac26f1b31 0x183c09a413980ae 0x11d209accfd0536 0x7cc09a413d8d8a)) (q (w 0x5063558c48826b 0x34820d4c12f0ee5 0x47431241f385fe 0x209c43583fb1122) (w 0x312c09387b90e96 0x15c02680cd00b6 0x2344037883f0076 0x9bc59641fb918e))) (q (q (w 0x24bc14c8a3f1216 0x84e0378177014a 0x84a10cc6d5107d 0x2cd20fdc59303f6) (w 0x122c243837f091a 0x1b345e484848427 0x40438c88ed06fe 0x2512109c2130166)) (q (w 0x344a0421d873e 0x26cc6d042218026 0x9bc4e5422f94c2 0x8ee21782e0846b) (w 0x145a11fc349139d 0x2cc20c8c19b0322 0x3134599427f87ba 0xa0e23780d31966))))) (q (q (q (q (w 0x962143c1dd18ed 0xb3a12cc06f0e36 0x5e40fc8d29050e 0x24bc63889f0850f) (w 0x5e403789cb002a 0x31a40f089f48547 0x93c64f819b1b32 0x1bc41a8c7309da)) (q (w 0x7864f482a302f2 0xa8e2868cb7089d 0x78603781e10fad 0x27a215dc06f1215) (w 0x5041dd42ff80de 0x1bc02d87d68283 0xdb62e3882e869b 0x13d464f85a10b3a))) (q (q (w 0x20d400689cb04de 0x1bc41f87d705fe 0x1bcc12784f4873f 0x20d41cf83bf9a52) (w 0xe7e03782ff0fae 0x28342d082a30b51 0xfd464f80111396 0xa8e03782ff0fae)) (q (w 0x323441888d70b51 0x50437c833f13fa 0xf5428d8cb71892 0x20ca1f7c7371076) (w 0x20fc2ef84c70c02 0x1b3437c8a7b1082 0xcfc0a083bb13fa 0x20e410183ef141a)))) (q (q (q (w 0xbfc02b87a103c2 0xe7c41d83d50fae 0x1bc39b834d105a 0x786676839f0546) (w 0x66c0cb8b131419 0x7fc50781d5048a 0x1bc3eb817903c2 0x20fc497836c848b)) (q (w 0x9141158c69049e 0x78450781ff03aa 0x1bc17f87d702f2 0xd4c020882c83c3) (w 0x66c0518a0d0f42 0xec0ff806f0c1e 0x93c497424582f2 0x75433e824518d2))) (q (q (w 0x78401d8a0f03fe 0x1bc3eb81790e6e 0x2944e541d585fe 0x8a463482ff049e) (w 0x75403787d70446 0x17a4037883f06da 0x75603787d703aa 0x20ba0dec1e70379)) (q (w 0x1bc41f85c7014a 0x88e05d877e83c3 0x2a2c1c689b91201 0x8a63af87730ed2) (w 0x1d4439586bf19c1 0x29cc2b386f5060a 0x1843ad875906a2 0x1d7c3b6876900de)))))) (q (q (q (q (q (w 0xd400185f50ec6 0x2a2c11c89b90716 0x1da43af89bd0ee6 0x1d7c4de822908da) (w 0xa01ac46d0ed2 0x111458d42298b86 0x1da42f58b290f36 0x181411c846d08de)) (q (w 0x8e430087748473 0xc4c597861e8473 0x9162a983d5043e 0xc4c34983110675) (w 0xa8e2ee85ef0e4e 0x328217fc2031595 0xc462f7868f0bb2 0xa8c17f831312ea))) (q (q (w 0x1db42a985c90eae 0xcc17fc75905be 0x28dc3a782450e56 0x154c3b9875905be) (w 0x1d5a122c76d0706 0x170c2e4800301fa 0x1da454582450ee6 0x1d6c27084df006a)) (q (w 0x1dd4302876f0c12 0xa0a122c2390c02 0xc12141ccb3081a 0x49c534834d8842) (w 0xdfc51080b31506 0x1db43b48a5d081a 0x1d6416f82290eb2 0x1da4545846f0506)))) (q (q (q (w 0x18243ad84db0ee6 0x1dd4302876f0aa6 0x1d8c11c876d0c02 0x363c17f4229848a) (w 0x17242d6872b0eae 0x1be438e82cd0bde 0x2c6427285390e52 0x2974206837f0756)) (q (w 0xdec17585c30006 0x154c12287630452 0x13843ad87750ede 0x180426f860509b6) (w 0x11b43b48a8b0c12 0xd411c876d0ee6 0x34a201ac7731202 0x2f943ab4229848e))) (q (q (w 0x1dcc2e285c90ed6 0x8841824035806a 0x9162088b048473 0xa0e18b83130621) (w 0x976020825d01d9 0x1d8217fcc710005 0x12444e943118baa 0x2dc41884313891e)) (q (w 0x32b408783af0eae 0x1f82188c6ff0eca 0x2be4001438b8066 0xe7e2a78aa0871b) (w 0x1fe2171c2e30005 0x21aa1f7c7330082 0x2bda208c74b0082 0x1d0444d885d11b2))))) (q (q (q (q (w 0x105e18285491132 0xd221ac06f12bd 0x113e04a84458122 0x11d60118371152d) (w 0x2392222c4451a9d 0xe1638a85cb070a 0x30cc6768a9318ed 0x11ee1c2806f141e)) (q (w 0x162c0cd8cb51239 0x31940bd81290402 0x66e1c2847b12be 0x7d464f447b8372) (w 0x11ec279819b0b96 0x32c245c12703eb 0x12ae066895c8197 0x32e245887f0196))) (q (q (w 0xf544f786051b99 0x1bbc3588c8d0f0a 0x21fc12184e51a16 0x68c2558385019a) (w 0xe0c01d819b03ea 0x11ec46380cb1122 0x1343a540cb90d6 0x2ae2065c05b0196)) (q (w 0xc443ad419b839e 0x77c0ee8b8683eb 0xe161d0872e83bf 0xe14097811d0ea1) (w 0xe8601688c6870b 0x122e06282df0581 0x165a255c2df0585 0x167c43344b985be)))) (q (q (q (w 0x13764fa8002898f 0x1436037860913dd 0xa29acca30f71 0x93c001440d881a) (w 0x9461288002849f 0xa29bc5a50005 0x13b400145398b4e 0x13ce2c984f289db)) (q (w 0xa2a2c5a10005 0x102c00144098812 0x104e2c984128817 0xa129c2530005) (w 0x29e4001454b92e6 0x13c62c984f08afb 0xa2c3caa30005 0x28fc001458d9632))) (q (q (w 0x166e58d80028b23 0xa2cec7d50005 0x1c84001459f9236 0x105620a80028b43) (w 0x2f7a2d2c8d70005 0x2fec00145a78b26 0x17d63cd80028b57 0xa1c0c3810005)) (q (w 0x2c0c00144018802 0x9ce13980028c3f 0xa310c59317b5 0x31ac00146258fc6) (w 0x190668680028c5b 0xa339ccc70005 0x2d1c001469d9542 0x1aae56e80028d4f))))))))) (q (q (q (q (q (q (q (q (w 0xa35fcd210005 0x16f400146cf97a2 0x1b5654f80028b7b 0xa2d1c5a30005) (w 0x35e400146f59ae2 0xdc61b880028dff 0xa38dcb8d0005 0x164c2e5455d8aba)) (q (w 0x1c862c98d028b97 0x3ba395ca4f0005 0x164c57740ef8b26 0xa5e14b80028e5f) (w 0xa12bc59304ad 0x164c48b47319a4e 0x8e01180028e77 0xa07ec0fd0005))) (q (q (w 0x2974001474797d6 0x50e0a180028e93 0xa0c0c1810005 0x2a6c001474f9806) (w 0x1d665fc80028ea3 0xa030c0610005 0x164c5d840818102 0x33606680028ebf)) (q (w 0xa3b0c9df0005 0x5cc00140f181e2 0x18ee31d800282e7 0xa0b6c16d0005) (w 0x7cc0014307860e 0x4c6098800283e7 0xa178c2f10005 0x1344001454f8a9e)))) (q (q (q (w 0x7ee0fd800289a3 0xa3b4c5931925 0x49c00145578aae 0xefe1df8002824f) (w 0xa122c5930489 0x11d4001439f873e 0x11d6050818c8007 0x164e17c85f90a6d)) (q (w 0x3ec3b6c0830035 0x103447b447588ea 0x20b413a877e8ee3 0xfec2fd42759072) (w 0x1df603780948eef 0x16023c1c2bb03f1 0x4cc188436786ce 0x1e161e88ae48623))) (q (q (w 0x2b0a3c5c11b051d 0x201222eca7f08ba 0x18243fa47938b8a 0x1d5c00d879d0232) (w 0x1e6e12385388f33 0x1d5c3cc878b0ffd 0x1fd40e7847e8f17 0x1fd40e78be688ff)) (q (w 0x10244de47998f16 0x30fa3d7c44b123e 0x2e7406447b18086 0x17d41ea821f1ac6) (w 0x1fe43c588031012 0x23b44fe825c8f67 0x31425b87fc84bb 0x129c01144b78166))))) (q (q (q (q (w 0x1bf425b844c8f6f 0x1ebc26d8a8b08da 0x1c544af87ef11da 0x1e2c40187990d12) (w 0x182404e801b0f3a 0x1136300880f0fe6 0x1f1412581570361 0x1874394848b0586)) (q (w 0x19d427487990d12 0x1efc30b86e10cc6 0x3143fa82df0fee 0x181440485c5011e) (w 0x1e9c4aa88fd008e 0x27400d879d0f16 0x11343fc880d0fe6 0x137c1c58a8a811f))) (q (q (w 0xec34e814508a6 0x3fc0808733011a 0x103424380b3169a 0x1e743c5880300a6) (w 0x257404e84a70036 0x11343fc808f0ffa 0x23b43448798811f 0x307c30487f3011e)) (q (w 0xee404a81da811f 0x346c659837f081a 0x1ff419f87b282af 0x55c40283bb08de) (w 0x1edc28e89fd04ba 0x3241d88b830d12 0x23c04e878b039e 0x18243fa821f101a)))) (q (q (q (w 0x6c3ce8041076a 0x326302880907aa 0x120a0abc4ed1b61 0x6c606487f90c0a) (w 0x13941bf8abd100d 0x2a2c58489b91662 0x257c3f787af09be 0x6c43e9803f0de2)) (q (w 0x3243fc85c5100a 0x200c3fb87bf1002 0x203c00d879d0f16 0x203440486090fea) (w 0x32604e86010c0a 0x6c64af83eb1351 0x178430a8cdd1455 0x15fc4bd82e705d2))) (q (q (w 0x1fdc02887050506 0x1efc3c5820f1002 0x4c41ac85f483b7 0x20244018553100e) (w 0x76c0d88a6e8717 0x18243fa801b0f3a 0x324399880d1012 0x203c402895f0716)) (q (w 0x6c604e86050c02 0x80428d81a31465 0x5ec1ac89670406 0x202412184e50bd2) (w 0x257c1c580c90e66 0x18140ab8807101e 0x13404e808f0c02 0x32439981b10fa6)))))) (q (q (q (q (q (w 0x23e40685c5100a 0x17f2064c03d1b8d 0x88c418415786ca 0x76e2ca88828363) (w 0x88e3ca80bb1121 0x4921b2c36f1835 0x33cc41941258266 0x3ba092c1f5024a)) (q (w 0x164428f841f01aa 0x1fd2099c00d001e 0x1e4a099c133025a 0x1c520fac8030e9e) (w 0x12b40fa836f8a9e 0x7d640688030952 0x2024399823700d5 0x1ae40183d107a6))) (q (q (w 0x103411bc6010b19 0x145438a438b8702 0xe0423883710763 0x114c00985a50716) (w 0x10342c6441f881a 0x2ed4542444d8b42 0x113426984ad0db2 0x1a7422a838b0ffe)) (q (w 0x10343c580d50f3a 0x113624688030c3e 0x168c54180150761 0xec620688030dea) (w 0xec61d880b30899 0x1ffc1d5806b15c9 0xe2c49b833d0ff2 0xd5400584550702)))) (q (q (q (w 0xcfc093869d069e 0xec43a4841f06fe 0x2e401878b04e6 0x1fd2035c4cd08e1) (w 0x2af440486070336 0x29c43448c1f0f16 0x1e2c07f864311da 0x114c046806b0ffe)) (q (w 0xe3c40384ef06b2 0x2c27283330672 0x121c059874906fe 0x1e74659877b0d3a) (w 0x2892035c40d14b2 0x2cc276839507ce 0x314c407419b890e 0x23b440486cd0bfe))) (q (q (w 0x1fe43e982a5124a 0x66c27783910442 0x1d24005878b011a 0x32cc3bd8455024e) (w 0x1ffc2068a590f3a 0x1a74401806b1516 0x1f4c5378ac68443 0xcfc3fc83951282)) (q (w 0x1ac1108453151a 0xdfc3c58a590f3a 0x49c24380b30e92 0x1c52035c40d1506) (w 0x886206845306b2 0x2a0c139c2ff0e29 0xe2e2068221002a 0xe2c2778ba30335))))) (q (q (q (q (w 0x1e74440808f0ffe 0x1ac110808d0142 0x1e2c093869d08aa 0x1e6a035c40d0016) (w 0xb9457d82c10b5a 0x66e407878b0fe6 0xfbc3e98a1d09dd 0xcfc02f8a6f06b2)) (q (w 0x2fd43ce87f90f16 0x3543ce8a83178a 0x1dec31d80b30336 0x103425789cd182e) (w 0x188c1e8848d0016 0x100c3ff87fb0db2 0x11543fc880300d6 0x2a0c692419b8f16))) (q (q (w 0x2c06f84cb03ea 0xccc1b88403085a 0x200c206806b0336 0x2af41b7880683eb) (w 0x34c407857d06fe 0x13940fa877b0962 0x1fec36687290016 0x11543fc84030ffe)) (q (w 0x200c03583330f16 0x13b440341f58336 0x13944078abd0e2a 0x236c14742219012) (w 0x2c11084b10ef6 0x1b3439486d90c96 0x1fe420187ff0ff6 0x2343ab878b08aa)))) (q (q (q (w 0x1ac0cd8333150a 0x7d43f98803081a 0x2843ce400b9012 0xdfc31d80b3178a) (w 0xccc542808d0016 0x1e2c40483d10336 0x100c3ff848d081a 0x2e3fc880300d6)) (q (w 0x40c013860708fd 0x1bd4046875701fe 0x1fdc3df88010902 0x1b6431b864b0d26) (w 0x200c20187ff09a6 0x1ac24684550f16 0x9e005801b0f3a 0x1ccc53784770fa5))) (q (q (w 0xbbc08081271506 0x1e74013863b0166 0x10343fc800b0036 0x1ffc26986d90c96) (w 0x11543c588030806 0x12f2005c06b091a 0x1ac40188e1024e 0x2daa005c69d0016)) (q (w 0x21f444f402797c2 0x140c59586aa80d7 0x55c45c419b89fa 0xcdc16b82df05ba) (w 0x5520abc5010a06 0x22a42e185530546 0x180467d89d5116a 0x13f42828991060a))))))) (q (q (q (q (q (q (w 0x212c3e4850109fe 0x31a440f815704fa 0x66c0b1816502be 0x26243358605115a) (w 0x13f430288ad0c72 0x58c0b2815f18d2 0x7d662a880282af 0x1aac0fa415782ae)) (q (w 0x88628184fd1656 0x124c1c1813d0d01 0xfec4438861057e 0x97c3538c27048e) (w 0x6ac2e1894f0ec2 0x140c1828cfb1152 0xb7c0ab88950a02 0x27546348221103e))) (q (q (w 0x22d40b2816302be 0x1d8209ec4fd1a56 0x200a12ac16504aa 0x229409e8991007a) (w 0x207c27f84fd1a56 0x221a09ec5ff0442 0x30043538861036a 0x7ac337894f0d62)) (q (w 0x144c2888169067e 0x225427f850309fa 0x5940af8c6902ae 0x18e409e88ad02c6) (w 0x13f467d88a90356 0x58c182881f0a02 0x4f44c88638827b 0x4f627f84fd04aa)))) (q (q (q (w 0x1cba0abc0a50ed1 0x2cac09e415f814a 0x7d209ec1f50336 0x1ee209ec13d00de) (w 0x111c1a24163803a 0x23f40628b5282cb 0x6d60b288e48337 0x13cc55a840b0679)) (q (w 0x14645318707074a 0xf120fac13d001a 0x104c19c82ff072e 0x6d400681f5081e) (w 0x275a0b2c01302ca 0x540b241b58cf6 0x7d647f883e82cb 0x9ca053c165014d))) (q (q (w 0x29c0b284490026 0x8840b2809c8443 0x9562e7878a8443 0x5940098c1d1aa9) (w 0x29c110840d09e6 0x224c0cd882882cb 0x11240068a308337 0x29e053822102ca)) (q (w 0x29a0b2c5d50035 0x27c053801b025a 0x274422140a7814e 0x2032110c33f09ae) (w 0x2a7418d425f803a 0x203a139c3db14f6 0x1ffc3fe87f301ca 0xcf2151c79d0f16))))) (q (q (q (q (w 0x4f44de42bf827a 0xc6e09e8a8a85cb 0x166a19bc13d1271 0x4f40b3433d827a) (w 0xdbe09e84ae82cf 0x30921b8c13d0be9 0x4f44c7438b827a 0xe5e09e8c288723)) (q (w 0x296a1d2c13d07e1 0x4f468b43ab827a 0xf1609e8d2c8763 0x1bf21f7c13d0de9) (w 0x4f439543f1827a 0x104e09e8c088817 0x50a20fc13d16e9 0x4f43a74143827a))) (q (q (w 0x112609e8d128887 0x10ca133c13d04cd 0x4f46cc4433827a 0x11be09e8566889b) (w 0x13d223fc13d0ad5 0x4f42a74481827a 0x4d609e81348953 0xa03ac13d00e9)) (q (w 0x4f41cf4003827a 0xefe09e83be873f 0xc5209ec13d0805 0x170c42a4403967a) (w 0x12be2e48854895b 0x29e5a480a70a99 0x16c4d3858f1449 0x13b45f184a8896f)))) (q (q (q (w 0xcac19486a4897b 0x13b4250839e8997 0xcac19480b4873f 0x136e08c875c816b) (w 0xea20bac17505fd 0xe0423f44df8346 0x1a6a1c0c4ed014e 0x12bc3fb847f881a)) (q (w 0x13f62e3885489eb 0x211227fc2dd144d 0x13d627a84fd89fa 0x2154280c5c51099) (w 0x211227ac4f50a07 0x181442445118b8e 0x8ae11581fe8a27 0x1fda28cc4930695))) (q (q (w 0x215428884af17ca 0x153624985128a3f 0xcf436b817d05fd 0x13d425787f70802) (w 0x153438044018a3e 0x215c195832d0652 0x100442784f5108e 0x147e65382b8865b)) (q (w 0x19022a6c1a30659 0x2d4289454f98ee 0x204c4ba86891356 0xa7410182250a9e) (w 0x20ac0bc83bf03f2 0x211c25787f700de 0x211205ac85709ea 0x6ac40985c701fa)))))) (q (q (q (q (q (w 0x153405a87d9065a 0x213c25787f710aa 0x2d628185ff0802 0x21241e883110b6d) (w 0x1bc4158329064e 0x2d442884af0fee 0x2943fb42258eba 0xcb642a8511095e)) (q (w 0xcb4200c17d0b21 0x215428084af0fee 0xca426d8226865b 0x1fdc037882b0656) (w 0x204c27a8847095e 0x1643d144db865a 0x136e421803b09b6 0x2134280c0a50721))) (q (q (w 0x13f442a84db0b8a 0x136e25787f71086 0x283c42b81a30955 0x314037882b0c02) (w 0x237442486c70c46 0x35dc3ec80b510a2 0x211c26586c30d5e 0x136c196881309ea)) (q (w 0x12bc3fb8329064e 0x1a4c5fb44ab8a06 0x1e0439c86c7043e 0x2cc09d813f08fa) (w 0xca405189710216 0x2144037882b0656 0x211c1968813016a 0x1e8c25787f709ea)))) (q (q (q (w 0x894422421f8956 0x280c23e80b312e2 0xc9c42488dd0d5a 0x13d4423832b0652) (w 0x1e8c05a885109b6 0x89625787f70956 0x87e112821f09f9 0x1e04059813b1b3d)) (q (w 0x1e8c195847d0176 0xef43568a030996 0xc9c26d821f0076 0x204c27a88470652) (w 0x87e25787f7065a 0xc443c2846910a9 0x136c10f88490eba 0xca419380b510a2))) (q (q (w 0x12bc3fb806f1056 0xb7452f40b5895a 0xc6424c8102843f 0xcda112c6930c96) (w 0xc461a980a708da 0x27cc19a840f0679 0x13b43028b0906e2 0x33d2193c60105fe)) (q (w 0x13b42b9815b002e 0xea426e8605002f 0xca630084ed064e 0x180419386d70679) (w 0xce41ab8b408657 0xc9e19384ed0656 0x180419c86050c49 0xcac19483270a86))))) (q (q (q (q (w 0x11c0618100864f 0xca605a842e8187 0xd0a0b7c16f0455 0x193436d8259021e) (w 0x20ec41984950d1a 0x1dfc1c185ff0c02 0x9d442084730362 0x14c1da85310356)) (q (w 0x6c64f5883f0b8e 0x1e41b0802b0e25 0x238c492805f158a 0xae05a83d10092) (w 0x17e56581dd0481 0x1c436485170e29 0x3c0028011019a 0xc240cc80d301de))) (q (q (w 0x79c02f815d02b6 0x181430081450066 0x2e1c1448aca80bf 0x79c0a2860500be) (w 0x239202fc0330672 0x13b42c880ef814a 0x16ac0b3864102e2 0x276c3688de682bb)) (q (w 0x19c07e808d03c2 0x67418284ef0b22 0x153c3208171032e 0x3342d5816702ba) (w 0x39c07582f705f6 0x33c35f81f305ae 0x39e484810080cf 0x23434984eb004d)))) (q (q (q (w 0x2b1457486d90076 0x5e40f381d50ff6 0xe3c15f402787a2 0x5f41b284070826) (w 0x432075cbe50d36 0xcfc3c2404b8096 0x620aec4530862 0x1641c540198342)) (q (w 0x6761f689a88333 0x3fa0d0c1370ad9 0x45c3d041e1956e 0x45e1c2875b0e6e) (w 0x21020f9c0c503c1 0x46c08c88a10c12 0x2b6425441198f76 0x30d2115c4ed0daa))) (q (q (w 0x2f0a12cc2bf0952 0x170431542759746 0x259217dc9ef1b5a 0xbec08784c50216) (w 0x158c20a837f0c0e 0xdc42ff832706e2 0x5f400483fb081a 0x115425482ff08a6)) (q (w 0x2f0c1ac8c330262 0xc9c13a413189da 0x13b42ce822b04b2 0x2c242a284528457) (w 0x10ea12ccbc306b2 0xec464c42758d66 0x30b44a342fb82ce 0x4c1ac82fe8613)))))))) (q (q (q (q (q (q (w 0x28bc53e432b8262 0xcde07e8dcc865b 0xc5c18a818700fd 0x2f9a03fc6930c46) (w 0xae219ec493133e 0x180446743438b7a 0xe161bb830486c3 0x185a1d4c0b51485)) (q (w 0x2d430c43bd816a 0x105605a841a8827 0x1a7a198c0b50661 0x2d44e9441b816a) (w 0x10c605a86a0885f 0x184221dc0b50c19 0x2d4044447d816a 0x55605a81548113))) (q (q (w 0x54a24cc0b51b49 0x2d46dd4153816a 0xaae05a82aa8957 0x157a142c0b50509) (w 0x2d402844ad816a 0xb8605a82e080a3 0x1a5a22cc0b508b1 0x2d40e544af816a)) (q (w 0xfe05a803e8397 0x8ea189c0b50625 0x19c3a840b5816a 0x2b407084d280cf) (w 0x191447686330d9a 0xa84048828b17e6 0xcdc49140e18242 0x2e607d80b88477)))) (q (q (q (w 0x632064c27d0191 0x3ec227418d813e 0x5860b081de8517 0x18820efc11b08b9) (w 0x2dc1bb433782fa 0x37f44ed8de713ae 0xc5c15e81ec889f 0x11762068486857b)) (q (w 0xe2a08cc1190ee9 0x2440cd448780b6 0x1dd43dd811907f6 0xd640bd813908a6) (w 0x1a6a08cc80f18ae 0x194a0cdc4ef0a8a 0x90e497819b0486 0x114c20686270231))) (q (q (w 0x21b41218c5706b2 0x4c2104119890e 0x194a009c119001a 0x89a009c0130656) (w 0x141c2c1411987f6 0x2944e141bb8376 0x23542e288c30802 0x61c0e18c128487)) (q (w 0x100602684768387 0x1bec29783330725 0x145c302860f0d96 0x6e406681f909e2) (w 0x3400881770e06 0xcdc193439380b6 0x341c98768866f 0x138407a837a898b))))) (q (q (q (q (w 0x8c11784090116 0x23a4009845308a2 0x93c08b88e5127e 0x131414d8601048e) (w 0x1bc1c980dd066e 0x34008803b02ee 0x16e02d8057009a 0x49c07ac2ff11c9)) (q (w 0x188402d801102ee 0x3623d800d02ee 0x7fc14c819702cd 0xa640bb8c7b190e) (w 0x360bb800d1282 0x3d400680a508c5 0x5dc00680a5002a 0x56052838a801b))) (q (q (w 0x1d6202dc38716ad 0x2cc25f82d70b86 0x23b434880ff174a 0x11cc08d86310c6a) (w 0x252207ac06f1076 0x1ed425f85c30476 0x123c455422f88e6 0x134c0e481890922)) (q (w 0x9a434486cd0632 0x3fc5b3836911da 0x2bc056822f15d2 0x11a43da811b01ea) (w 0x84a057c06f1076 0x2e8c03a40f587a2 0xdac0124075814e 0xc5c18c87fb04c6)))) (q (q (q (w 0x2daa012c6890d9a 0x7342f94189846a 0x52459e8159132a 0x190c38f88ed0d12) (w 0xb144d741498206 0xfc36c41c98406 0x20c40628810839b 0x23f423e8d10845f)) (q (w 0x1bc04e42358186 0x1e2c08d808284d3 0x9bc29c411b80de 0x120c182426f84ee) (w 0x1bc4fb878a866f 0xd43b2411b8236 0x182408d86e286d3 0x11443af84528237))) (q (q (w 0xe2e5b98740870f 0xe1c12a8bcf0b4d 0xe4e1ac80a1021e 0x41c06782f30265) (w 0x28408d810f0216 0x20e41ea8c3e8267 0x204439b883b1062 0xbce2b7803b1512)) (q (w 0x21c430082df0e99 0xbcc09787350e8a 0xd430283050ade 0x42c089803b00ae) (w 0x28408d810f16e2 0x4c405980578266 0x2841ac8453081a 0x28408781070726)))))) (q (q (q (q (q (w 0x1dfa179c5cb0267 0x48e5ec87370246 0x1eb21c9c10f16e1 0x2cc02b84d1025e) (w 0xd4099810b020e 0xe4c08980a105e6 0x163202bc10f0236 0x1034205846d09de)) (q (w 0x44c30080570daa 0x28409982f30726 0x17c1a640578236 0x1a7418d840b022e) (w 0x32cc22e8a83024e 0x103402b811b0222 0x28602b811b0ca2 0x1a7405084490ca1))) (q (q (w 0x28602b811b0222 0x159402b811b0ca1 0x1922083c0570236 0xa24182808b00be) (w 0x18140348071009a 0x45c18d803308da 0x43c08384e30222 0x982097c0570236)) (q (w 0x95207bc03301ee 0x3dc06980070c42 0x24565816102ce 0x45c019812f003e) (w 0x138c236831b0222 0x28402b811b021e 0x15c08d8651020e 0x247c1228002800f)))) (q (q (q (w 0x99c1a7802106fa 0x194408b84e3096a 0x1c02b811b021e 0xe02b811b0222) (w 0x17c010c08b04c1 0x1c402683050512 0xcc224846d00d2 0xc18d8605022e)) (q (w 0x46c088810f0ca2 0x1b41d9405f80ae 0x3dc06e89410732 0x2b2c0b0824102ce) (w 0x17c00f8009000a 0x112401986051352 0x45c300846d0636 0x1c00186510222))) (q (q (w 0xe02b811b021e 0x272002cbc30b95 0x2c142048005014a 0x46c08b83a508da) (w 0x1132001c00300ae 0x160ff8201032e 0x46c02b80030ca1 0x1e09b8b708007)) (q (w 0x26228839708a5 0xf8200fc6c106a1 0x3172019cc3906ae 0x61c233405780de) (w 0x1a60d9830480bf 0xc5a036ca6b0609 0x108c20d407185b6 0x2b426983cf0392))))) (q (q (q (w 0x18c4366826b0632 0x2d6c4f2408b8d12 0x3762b483048143 0x1b34135861b095d) (w 0x23b410282090d12 0x24c0248a7f132a 0x109c15f409385be 0x45e4898882820f)) (q (w 0x7c208dc73b1311 0x2daa097c14d0296 0x11045004133800a 0x81403f4137887a) (w 0x5e40c4813282c3 0xec23b84108267 0x65e19f8ac6830f 0x6ce2ff84b911a9))) (q (q (w 0x61e1da8179030e 0x61c18280490365 0x224444f8325104e 0x3ec2e1839d013a) (w 0x6ce01d8132830f 0x1b7c31641c9811a 0x1e0a0ffc4ed0262 0x208c18e87350462)) (q (w 0x275c0bc83bf03fe 0x45c06286a307ee 0xec23b42018192 0xbbc41187351c12) (w 0x5e41df849303fe 0x206c4eb8dc71052 0x91627687228483 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,1761313),(2,833264898855452814),(3,118208171581585),(4,968387732626915470),(5,986406528108871734),(6,129207717257391),(9,9298127389335825121394),(10,118211393020046),(11,623994324093823700157685358706),(12,8855486602956554551438),(13,12215115830),(14,36574175444396339576037408),(15,1053959974441902255),(16,68009899696147034121912465),(17,995415378846400626),(18,4594116865210905763658227894359473756846702624),(19,38385170492560083569136931201177870362),(21,153825078034754829045910159355506726273055),(22,309519165923712737481087778833),(23,411078048925822023393198867443441444667426),(24,14508844018487257410519054),(25,8634116677870652891278),(26,15101255704),(28,1589849285690908694),(30,16173719607),(31,1072086299564918101250582765585),(37,87421510402193),(40,8782530966035846037480816169443342),(41,1753174),(43,15705055338),(45,13355924648407215857675),(47,1360118426701742121),(48,102816619053134),(49,1072111387911702669827462397966),(50,3752698912905893307607043270770714),(51,842273747042017394),(52,102815948431406),(53,1135030266030391389),(54,842268248410013742),(55,1581239),(56,11806208973588706730016),(58,8671010169317412757711),(63,71946777714161043026866710741162213408),(64,842273745968218226),(65,450590),(66,708167596529302768272017711126),(67,279798327561762288056119066655),(68,1842004685469507611),(69,169498570616144880998185893711505257876743658754208082965815304214),(71,123707273224246),(73,11419096710951787217666372131024796263469493248025),(74,117659959279639),(78,1491059),(80,309514329630174497402702463008),(83,127008090284239),(84,4685689757393953241241532473016346),(85,11806479192865420779552),(87,39880551945730570995532875262385659926),(88,1013412731167154326),(90,2028481147634191950832189986496522),(92,981886983817388059),(95,63774416067403188022100000),(97,10551947481160811274251),(99,1044962120432017454),(100,16174759991),(101,102816082419832),(102,102816619290738),(110,131956899332142),(112,240186966387719739778397323289),(114,309514329630138465305336471574),(115,19647110820264355939172366),(116,86745039536134485736423450),(117,71032915284528046003167386),(118,10551893412126692392977),(119,15436538007),(120,109413957820530),(121,6775032974612055878588697816588302),(122,542281209981927381692559122446),(123,557139516162480238034152538257),(124,15772336283),(126,1040449723973427314),(130,11806479223652350337056),(131,119311173255368),(132,8634058098081557733406),(136,105563720744993),(137,123158188392481),(139,8265123232001669980187),(140,63774194625391914270318606),(141,72544072590555586944688243),(143,86441553675610017862246425),(145,864776900026048537),(146,123158188490785),(147,120410952818802),(148,127558852731055),(149,65974388908055),(150,1302583),(151,166029410197518),(152,1058472920454709362),(153,1040432130981806222),(154,6752305564330484818070),(155,29319661219454985995214862),(156,1053944579131490463),(158,1013431426891849943),(160,34155991682703462462791694),(161,6936818041063652671602),(163,534855082268526168386226962446),(164,4561052310175672571901300630257953891300851726),(167,2170470394863982308192167309598734),(168,10588940040805330313248),(169,36573953939340721308172335),(170,155186539809358292502740654338078587346978),(171,968376186748395635),(172,14905419600110310195234),(174,4361238044940791857438637930659872),(175,981902930159788147),(176,589388003034407264476092094394349966934048),(177,391223208147612954149433638942),(178,12215115863),(179,12081004712),(181,1324114369164148775),(182,8670811988390866919538),(183,1085494515534733454),(185,8523287577596651708530),(186,1058472919314014322),(191,29319845682389374684241934),(192,9335110950026084720754),(195,4888632710486091961487052858056735),(196,1040432131384664214),(197,128649974521913),(198,102816619552927),(199,38884462527692584542482336373040078880),(200,127006882013353),(202,1080990919330291919),(203,60146974444675414242836494),(204,118211392823446),(205,8634098661821265633394),(206,132505581248657),(207,1080990919330046118),(208,968374535870193809),(212,65975060013073),(215,15100985468),(216,475416127140564098874016751663),(217,1040432130981806095),(218,777497074727710497187314499610),(219,1085496717980688557),(221,34155954793723862473629710),(222,128654404575279),(224,927820696128970767),(225,282280554205729115229970063378),(226,1414190210337841178),(228,1040432130980765711),(229,47688082829932397421023843468236267546),(230,874015893279257257266722889745),(231,12886392889),(233,117269494144196338226946082),(234,127005874454574),(235,1013429227600052344),(236,1753209),(237,8265123215508995792923),(239,29319661219454987001913369),(240,18136064199188913963876374),(241,343043510197258061073494111451476130127904),(242,34155069282441135797829663),(244,1059696320886729280101571313679),(245,11142342363015744405542),(249,27505276271257128777539606),(250,708167596012793995236951728150),(251,833262149740863630),(253,8634044601033013788786),(255,76170997645886005402083442),(256,2810221965602572478351021635659417125778612251),(259,4169432591649756012561),(265,542281209391555010140188172302),(267,37781330205425513064038426),(268,105563720450081),(270,2515288693821595278891962281033762),(271,11584848044704326213661),(272,492729455333725819393146093590),(273,981870488727281691),(274,1072108970650359255324858507286),(275,27506087995559712257204238),(276,1040432681274695731),(277,9335110974217487827058),(279,8043645209524696244251),(281,864757655418904640),(282,389298149470488493894053819065873750753298),(283,1017937225072656498),(284,129205166858286),(285,1080982120619196528),(286,296760455348787509586406979093914578059295),(287,1085494517682487497),(288,23021338342216273093587208804636859756792682635290),(289,1135009922716500082),(290,1085496718316134514),(293,11289920813158069854226),(294,842269348190101534),(295,100617462112370),(296,102816485367922),(297,102816619585650),(299,594281647309348227890413748339),(300,8855477605104021061746),(302,1022603762376443580140264611857),(303,450644330033311207345061486624),(306,15436824666),(308,1581171),(310,128150416794022560659816468),(311,115461137539186),(312,34458075608697675058839570),(313,309519165923789312967666040849),(314,1069686582993754852333218693134),(316,120407261962397),(319,1058469621383405766),(320,23878683261842879380979743),(321,309521583996838996413585424416),(322,1751932692922097691),(323,69823841746828046554751146),(325,1013409975407730711),(326,1080966727188471920),(327,12214255646),(331,4868350298766709493825410859974770),(337,5111721883151140974732571075592214),(338,10551893420373096783894),(341,14351814606019314769930),(345,36269877760486248263516184),(346,19647258394225192691089440),(347,34155991687204313848209440),(349,1053944579802718379),(350,6491118808599484406086204083363854),(351,14228750536),(354,122105197422654854925770786),(358,13577312604387052888081),(368,15052993577442018426905),(369,1032479775902164654429017956383),(370,123709286916303),(374,102816485294234),(376,869297544567668850),(378,309512515282083774287235506190),(380,1139535512979595432),(381,9334894775044209459368),(382,4427511344655111544858),(383,1058472919313989746),(384,1884353),(385,968375087236645023),(386,1425454),(387,309519467786282299260091490318),(388,1040449724912812182),(392,1040455223410811022),(393,14315123814493904920648),(397,123709622509772),(398,37782879903088132489469969),(400,128657223237738),(401,8670987648569691291822),(402,1008911880251441185),(403,1058472921126355058),(404,15089589791725851959306),(405,129208120172658),(406,70730683825120790693068942),(407,279805884528870633537433624608),(408,1805998431794724936),(411,131956899176494),(413,96722588789153246367678496),(414,309514329630138468605683499040),(416,8486466157489234174016),(417,76472896883739457244954738),(418,118761685901495),(419,34155991763778151360233489),(421,37783396411922745173442592),(424,1053956124741918895),(429,37783211994024354503131168),(432,131956495843440),(433,1860004240370647054),(434,127008157278374),(435,61146921975065661993044060364001869858),(436,14429192216),(438,117660630065216),(439,121510733349021),(440,8855495628300033245298),(441,106390084321065885076414496),(443,19647258389713345988214801),(444,12322785372643577421855),(445,1277980),(448,1058472920455176306),(450,52590671500199523250290705),(451,981902929555538035),(452,15052948530999511834634),(453,9298167939322576871440),(454,1017933926738837618),(456,1040449725315334286),(458,8634067138824709456076),(461,35726755085635240835725042118759505951),(462,12885844032),(463,8892389116448727556210),(464,4746393368536256137195623459061777),(467,1040432131049119801),(468,32342455257719094366240786),(469,132505379938511),(470,1013428125940572305),(471,100616052662417),(472,842273747646120104),(475,12322906976431257542726),(477,12322933991431280402446),(478,222653386473482),(479,8892371076209278574706),(482,8523238036351483216022),(487,12986944727088460570656),(495,777458686794466667999950790679),(499,63169953139549035506647062),(503,986406526230118514),(504,8523373161384681005198),(505,10671480878),(506,11812593815),(507,9298140900131283918875),(508,72543814295617704243101838),(510,43221496380180544797007894),(511,309514329630133965006056054801),(512,132502896558225),(513,8296297847301297351307029624668192),(514,12470512451469814947858),(516,118211795902578),(517,1058469622188793970),(518,120410953375858),(520,927820696128839695),(521,224852409729034),(522,307039356319764441765379637276),(523,4868357728522676066388554661232682),(525,1824012830304206920),(527,8302021240799134081227),(528,1053944579131490446),(530,12765583798204147130397),(532,121510397894811),(533,70729244834951358517207206),(535,1747451636638908488),(536,1837523629186318408),(537,8080516178031825715357),(538,1753281),(540,14508844018487257410486286),(541,213857293451274),(543,29319845736439718850330655),(545,69823546729544850863652978),(546,123698749366295),(551,4340896216634397539669908526587936),(556,15052993577442018517068),(557,7932924208287813410846),(558,990912328974418034),(559,277331515939561726010775109666),(561,1753203),(567,118211728760977),(570,118210050777247),(571,1085463728604979342),(574,216056316706826),(575,1040451924875731058),(576,132503232192687),(579,118211392954518),(581,94905288935630121780789279),(588,14942425704640249831496),(592,1085496717980950733),(596,1058472920589369458),(597,15053106169082507141192),(598,37480722275694266527842348),(599,1010265462141132823407404638240),(601,7600923335263932358715),(603,132506654990511),(605,8634004010904221769771),(606,8892389116448593272946),(607,8855419042361449373723),(608,1012669107979486760398422941730),(609,1558361475654434842),(611,8855364976076176875535),(612,106392334823842876836233248),(620,16107069552),(622,1062978720179241074),(623,129207784546347),(627,127007485706321),(628,194621209362531),(629,747675611052908593),(630,129208120270962),(631,15705358563),(633,15705333875),(639,19647221500734295821754394),(640,1040449725315604622),(644,126458467917914),(646,1581152),(652,37783396411922195417628704),(655,8633941019891523289263),(656,93469629595694),(658,1022604971449958754996294475818),(659,13282196222757367775272),(661,1080990919330029743),(662,23879015370789649801011222),(663,131957033337000),(665,911220587444230069240163860512),(666,86867928883230),(667,134155586650226),(668,134154512908402),(669,1139531116342124698),(674,124808731189362),(675,581900130225930512271197724686),(676,1080987069696835665),(677,1017931727581134962),(683,8338910223695779127410),(684,129207314809039),(685,279803768724178321057532600345),(686,1032495794575179479632694444058),(688,1139543212648317098),(695,1080969473349263407),(696,1080994218401956011),(699,12987034802380415344672),(700,131956899332279),(701,113811735838895),(707,1017933926604423282),(710,1135031365140103282),(712,842273746773524594),(713,9334903784442890092658),(715,2535585955985303143781221217329166),(716,1288112508703596558),(718,1139534964968824946),(719,1058473471284658290),(722,986407080079966322),(723,1040433780786192499),(724,14362869824),(725,102816686727282),(727,127008761307311),(730,138553901154425),(732,13724918087124272185396),(733,240188176272882659873069162527),(735,118209782366254),(741,1884275),(747,15053083658781287170102),(754,102258943934521),(755,1020099166546597742856454406176),(756,127005405601937),(763,8043708259925788049435),(765,104576031409769848825667615),(777,128658095661223),(778,14315123789751604543522),(781,15089887040847405711394),(782,3383611),(783,8338914727845095194738),(784,837770147146154099),(785,3547451),(788,710632896440371636154793197594),(790,1135031363327901810),(791,18777536180887004683810397234389057567),(793,3449113),(798,3514653),(799,279803768576604373966018437152),(805,3547423),(807,4868332964279510029748641118535694),(808,123158188507169),(809,16913318012),(810,14757935753601934344246),(811,9298140911124588765262),(812,3186983),(814,13024266107226715193376),(815,3350823),(816,8043428983966091583535),(818,111234162421339913628229664),(819,100615985537169),(822,3481903),(824,3547439),(825,1135031362992357490),(827,14905509706191610757174),(828,15034138720),(830,14362796096),(833,37783396411922745173434400),(834,127007486197935),(835,3579064710499651502097),(838,8855365002463449587776),(841,3547457),(842,3187043),(844,11806780964277292818463),(845,127008023134391),(846,120411020517490),(849,8043618185727237677083),(852,37783396411922195417620512),(855,3481935),(858,282280555275775397087943393298),(859,1085468127255675049),(861,91277847339953085911261215),(862,3318105),(863,846779546565165170),(864,117661637238967),(866,3514715),(868,131957033476273),(871,842274297670320242),(874,986407080079573106),(878,2398328957001978265617),(881,15033966688),(883,4612122915974116999197),(884,2974017),(885,2973999),(886,127005875232825),(889,1040432681274704047),(891,309512515282083774287235506198),(895,1139534963089514610),(899,13960339607),(900,112736502093620529255030818),(901,100617260548239),(902,118211594543287),(903,1053945129088696474),(904,896306371543924372040243961903),(906,1884342),(907,34156139261156903793066016),(908,24181431311140196295327758),(909,1139534962821079154),(911,3416445),(912,13825368142),(913,132506655146159),(914,29319845682389375690997777),(916,3383659),(920,1135031363462160498),(931,8634067138824910782578),(932,990912328974811250),(936,842273747041992818),(938,8634058129426230091926),(940,846779546565034098),(950,12215115806),(952,8634062633025789968498),(955,104579868404599722252656671),(956,8855419053355559501905),(958,117660697477143),(961,70729023469517774863589542),(962,34155733468823776722993184),(965,12214255649),(971,1135030266030686301),(979,86441553765684210439553055),(982,15436218384),(984,264946674421302480245042307089),(990,8375664079363223412878),(1006,11142306355109513519118),(1011,1040428282691272873),(1012,1035913680564756539),(1013,57128644878783260614418486),(1015,13893165238),(1021,12987016787981637378080),(1035,9664618512),(1073,15436726350),(1080,32340979549718945017839630),(1081,309514329630174494103362068497),(1117,128658296979562),(1134,12322934001327489499206),(1138,1884374),(1139,532377691032703401500782886926),(1140,15436333086),(1141,11806425149669892284448),(1142,3383583),(1143,2629919),(1145,8855473062466563088465),(1146,126458870415449),(1149,131956428636249),(1150,10551947470165694996502),(1153,8855148803293056737310),(1154,15436873824),(1155,1855536378965327904),(1160,3383599),(1162,126458870571104),(1164,114363102445735),(1166,14497276047),(1168,15436791929),(1169,16108011632),(1171,8486484160887862321179),(1172,1059731987518848873676346228762),(1175,118209782366383),(1176,127558852329543),(1181,15704342615),(1182,15705358442),(1183,15436562490),(1184,1058448728514674830),(1185,711654512695975969),(1188,16107880560),(1190,37783101309046414865981457),(1192,8265123235304366096417),(1193,12885614656),(1194,10551947470165694996494),(1195,86441775180659589822799886),(1196,34156139369260888915304480),(1198,1491031),(1199,1753270),(1201,11142315338119512449038),(1202,1008911880251637793),(1203,127558852591791),(1205,1013406134097330321),(1208,968374535870169230),(1212,8486484144393913065499),(1214,96718677547955175890878481),(1216,10551974489564368805902),(1219,96768164479022),(1221,34154552733070276633559054),(1222,23878056036510077672480790),(1226,19647258394216945615552526),(1227,106692315775975039995224123),(1228,1139513522008596634),(1229,3514721),(1233,61355900246275644908060686),(1237,3383643),(1238,91277847339953085911261201),(1240,3416379),(1241,2580767),(1243,9298212975316300472413),(1244,1040449725382910154),(1249,16913186940),(1250,13825917006),(1251,747804643539490373091471999016),(1252,138552827887740),(1253,1040432131183337622),(1259,14362820666),(1260,10603913246),(1261,14362591262),(1262,12215107614),(1265,1013397337870090382),(1266,12987070831177367224352),(1269,12886392896),(1271,15033876576),(1273,118761685827751),(1276,19647258394225192422604814),(1278,3383631),(1281,3416411),(1284,1085494517078286505),(1289,34155069322960886986653713),(1290,19647110820264355939139598),(1292,539769061058762446553242501160),(1293,8486340030308973068315),(1294,1058448728514674833),(1295,3481969),(1297,15237573604870793191453),(1298,127007553347726),(1299,19647258443765338347929626),(1302,34156139369243293977493518),(1305,34156139382775536758947882),(1306,37783211921949166198521888),(1308,102816753819802),(1310,113811198918822),(1314,11142315338119445266446),(1315,1008872843427455033),(1316,19647258394225192691040270),(1318,9298023808193931870364),(1321,1080990916444282979),(1323,837765196256469035),(1330,11585361481450796834863),(1331,3481963),(1334,96218677321870),(1335,7600878300365559554063),(1336,3416427),(1337,127007553347743),(1338,14020088508102268911676),(1341,13577366650333239574576),(1344,968389380955103382),(1345,14430126247),(1351,100615380688935),(1352,37783101309053012942479389),(1353,12886417581),(1362,1058466322915647686),(1363,118211594494102),(1372,11806479192865420607517),(1374,13356005721448725102666),(1375,32342381650910976496230442),(1378,29319698112917294823981070),(1379,23879015370781403396653070),(1380,10551803340134145040406),(1382,1040449725517127830),(1383,12765709902292852490266),(1388,1139539913509396685),(1393,94904624852840169098043423),(1395,118207567044691),(1396,29319698112917294823981078),(1397,13577312604388730871887),(1398,27808651491859996669722653),(1401,1085494518957400233),(1402,12987052816778052313120),(1405,37783211944482009621430304),(1406,2170470394864720200476963125854239),(1412,1080990919330308294),(1413,8634058125577939419334),(1414,34156139369260889183813712),(1418,111225344855148633803726895),(1426,824254950418817166),(1427,8265109735504090824902),(1437,1008924528259776712),(1441,70730683825120790760251596),(1442,869297544366366874),(1445,23878683284360327426474001),(1450,104576695564619044209549341),(1452,127008761307319),(1454,1058448728716075162),(1456,7600923328665922953231),(1459,19647258430245742634549270),(1461,1040432681274695830),(1463,104576695564622343550132250),(1465,9298140877039728304144),(1467,1878069771875745852),(1468,111225787599529900205940815),(1471,120960976511003),(1473,34155991687204313848217632),(1476,118211594076303),(1477,9298140884736309698590),(1480,29319845722916825407553565),(1482,792357796324418850233786949664),(1485,127558852665527),(1489,15034163405),(1491,118761684885575),(1497,127008761258167),(1502,127008761372855),(1506,29319845686869884500394006),(1513,127008090284191),(1516,85771571175457),(1522,127008090284215),(1523,11806479192865622130720),(1524,11806479192865622065184),(1526,309517351944682983435171766286),(1527,109411734719749163661615131),(1531,11806208973588706598929),(1538,1058470170803519662),(1539,8043708243427744768027),(1542,67707557569739948162424879),(1544,123616834470152191827386402),(1548,32644945066125572801159182),(1550,1040455773166624934),(1557,1630414672719790122),(1560,1040432130646196270),(1561,15503999119),(1564,127007553347729),(1567,264946674421302480245042307086),(1570,126457663111246),(1571,126458871070816),(1572,13577312602188029493265),(1573,14430126223),(1574,1058469622188712090),(1575,15436791990),(1577,12987070831177165439005),(1579,138553901629564),(1580,12322934001327489499150),(1582,15704965226),(1585,96218006151318),(1586,11812593834),(1594,102816753819818),(1596,121510666354899),(1597,837765749569536142),(1598,1139539913509134509),(1602,119853277724761),(1604,126458468417626),(1606,12322906976431257542670),(1608,118209245339802),(1618,12987016787981905813536),(1619,1053944579802652841),(1620,13577348635934797389872),(1626,131957033476264),(1627,131957033476281),(1634,132501755133982),(1638,15033114711),(1639,15034138713),(1642,1058472916629209118),(1643,129203220455454),(1644,128104850071694),(1645,8634098642579275219111),(1647,8855364996965891448886),(1651,9298086833846011830353),(1655,309519165923789313519502458912),(1656,13356005721448725102634),(1658,1080990919329906854),(1659,1053944579064004651),(1661,8707921672960638042284),(1667,132503030833198),(1669,13355924648408021327914),(1679,309517351501898090115840081937),(1681,127558852731046),(1688,118209849516198),(1689,10604142622),(1691,1040418382992457758),(1694,264943047090355745753244368913),(1701,264946977058585753522872246294),(1704,15436529688),(1707,8633913996085943459883),(1709,15033327712),(1712,14630674522),(1715,225322920576877649162462814222),(1717,1035926881885814886),(1718,12483190842),(1723,12322780866295170981919),(1727,11806425149670160719904),(1737,94907429095759373452927002),(1744,10551803340134145040398),(1747,11806461196059701379097),(1749,1053944575439527979),(1750,14631223386),(1753,7600896314764337471503),(1755,8855491099955487432747),(1758,16912924796),(1763,12483739706),(1766,16107618416),(1767,5838725143),(1771,14362984526),(1773,981886981401468955),(1778,15436611648),(1779,14362476560),(1780,14631485530),(1781,138546787393625),(1783,1134992876058189917),(1790,14362574876),(1796,264946977058585738679398121486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36f416f851913dd 0x1e0a12ac9eb101a 0x98614e80e70406 0x2343a2838b1a95) (w 0xec020813308ee 0x7541df824504c2 0x804120825502f2 0x3240c381e70bfe)) (q (w 0xfdc11e88268403 0xed408b822f018a 0x209c11e8828822f 0x235211ec81b1022) (w 0x22a120c83f060e 0x22dc6f587750562 0x22e3668af5060e 0x1d6c420846913c9))) (q (q (w 0x4c40ff808d0116 0x1b3412085c700a6 0x7fe15883688117 0x19e444f88a105ea) (w 0x8f412a808b1066 0x208a045c049076a 0x1a0a11ec81b16de 0x226441c88c7136e)) (q (w 0x22c0f1823d15fa 0x23b4501866d025e 0x45c08086430c8e 0x80418280490bfe) (w 0xed428280fb0192 0x22e07d8651030e 0x10ec160807b16cd 0x1a54274805b0112)))) (q (q (q (w 0x266c57a842f0956 0x1a24348861d0e52 0x91414e888b062a 0x22143e38505077e) (w 0x126c40c82df1122 0x369a02dc893093a 0x2143b188ed0d12 0xa141614085811a)) (q (w 0x286408286890c3a 0x1fc36c8af5085e 0x6ac5248209040a 0x12404281311116) (w 0x126c24e805b060a 0x17fc44982df0696 0xed46f480c91b5a 0x224440c88850f8e))) (q (q (w 0x22c44189511062 0x2a202dc0fb030e 0xc2314085814a 0x41604680a88117) (w 0x45e0bc842b077d 0x8a202dc60500b5 0x26c437b848b053a 0xb7c08288fd0c86)) (q (w 0x4c40294105818a 0xaea04dc08d0136 0x5e41df81f9048a 0x16c39041878462) (w 0x80660e846283c7 0x165c4f2899b03d1 0x41416f8455060a 0x209c46a80a7018a))))) (q (q (q (q (w 0x170c231839d113e 0x18142ff81e303d3 0x4ac57441e3813a 0x7ca114c455113e) (w 0x195c1a541f39b9e 0x181442e423d90da 0x21b416f886b047a 0x17fc02d8815105a)) (q (w 0x9862768b5884ab 0x1b644f286051035 0xc140ce8735007e 0x2074053845506a2) (w 0x98441488110f82 0x275c0f185ff04aa 0xec08c8b26807f 0xf0c199833906fe))) (q (q (w 0x4661a98b431372 0x2345748c0d031d 0xfb41d58409159a 0x31407d8119078e) (w 0x20ca0c7c0a708aa 0xfb4420873710e6 0xc143028119031e 0x984053845506a2)) (q (w 0xfc0f185ff04aa 0x75408289c2831f 0xb7c0f9426783ce 0x24ec4a981ab1386) (w 0x63c0298267060a 0x17fc12a8261007e 0x2e8c5a1403f83c6 0x1bdc450418f814e)))) (q (q (q (w 0x73c566808d15d2 0x63c1e383ab0812 0x31405384bd08aa 0x78c6e389eb0c0a) (w 0x78e01f82550bfe 0xfe0f1803f12bd 0x216c6b0826106a1 0x29240ce866083c7)) (q (w 0x7ce18283c30076 0xfb426b81cd0e7d 0x115444181f3078e 0x1f1c05383530c0a) (w 0x37a41828831110a 0x222c0f183050356 0x224c16f8d6104c2 0x206402d885b0bfe))) (q (q (w 0xfc6d6803f1062 0x18140018678807f 0x14c4a9803f0242 0x4ca01fc03f0006) (w 0x294310405b814a 0x92090c46302f2 0x19b42c181ed038e 0xf44107862f143e)) (q (w 0x136432388ed0fa2 0xc1402487a70b86 0x356c39085050242 0x4142e188d4838f) (w 0x35b40e38d60839b 0xcea0e3c09d007e 0xc1416f87a711de 0x233430081cd11aa)))))) (q (q (q (q (q (w 0xfc6b687210b86 0x71e6b0809d038e 0xfe41ed803b1589 0x73622a889f0e96) (w 0x12b202dc05500b5 0x1c142698367091e 0x2b1402883d90db2 0xb6419d41e3841e)) (q (w 0x23b40d2868903c6 0xec4aa8d6701ce 0x16c182820f0a02 0x13cc2f58531039a) (w 0x65406281e908aa 0x224444f80a706a6 0x118c26c88b30fa2 0x71c01f85050b86))) (q (q (w 0x9fc279405b9ada 0x29c1a9819503ae 0x16c0d2c5c308c6 0x22c04e81c7007e) (w 0x62428f405b873a 0x71e182818996d6 0x233c11588c515fa 0xac405780a1011a)) (q (w 0x141407d88fb0ede 0x226c446882500b6 0x23342e489491b9a 0x28601f8867007e) (w 0x2bf4182810506c1 0x23342828dcd0b92 0x22340508327118a 0x16c01f8867104a)))) (q (q (q (w 0x2be11286d88143 0x5720f1c5e50992 0x208c0cf85450706 0x209c0988b6b1396) (w 0x2340f1415d82f2 0x74182817902ba 0x209c40d89d707a2 0x942c1415d902a)) (q (w 0x11642eb402587a2 0xb6c16c80251822 0x124450f86890676 0x2f14574864711da) (w 0x31413e850511fa 0x6cc18241e387a2 0x14141c18afd0e32 0xc120d9c0c504fa))) (q (q (w 0xec02481e98266 0x231c0988053026e 0xf440f1808d0366 0x22cc3e8886b113e) (w 0x7e429882ba8367 0x2bac0bc86f3095a 0x177c1828203042a 0x7407285e7091e)) (q (w 0xf4465287fb15ea 0x23b43668647143e 0xfec34d40e591fa 0x14ac27688990bf6) (w 0xc140ff88ea83c7 0x280c34480e503c6 0x14c47e864311da 0x3960ae81b30b8e))))) (q (q (q (q (w 0x2dac4e5819b033d 0x740f1c30502f2 0x171c029813107a2 0x226457e81e283e7) (w 0x394046813103e6 0x171c029827d0a0a 0x272a072c15d0366 0x14ac27680a50336)) (q (w 0x564247841a8337 0xf642f182af09a6 0xc1400e88eb07ae 0xcec16d82d90336) (w 0x1f0c42f86890d9a 0x92c1de867482b3 0x114571815300f6 0x21940998305041e))) (q (q (w 0x23f401d808d0262 0x564476861d12aa 0x14c07287c310ba 0x9f40ae81b30b8e) (w 0x17ec5d383b681cb 0x280c357832b118e 0x2ba4321864708aa 0x3144af89ef11fa)) (q (w 0xd7c3fd41539b8e 0x26ac35786cd076e 0x1ae420285fb0d86 0x11c15584130626) (w 0xe0c2dd8719091e 0x54c04d8097118e 0x257445987d1101a 0x3144e289ef07a2)))) (q (q (q (w 0x130421840479b8e 0x178c23285e716ce 0x2ba4476848f0922 0x25e06288fd178a) (w 0x1fec57a807d04e1 0x23b450186cd0bf6 0x1abc136407d8c86 0x1cc60888dd05b2)) (q (w 0x8d4218833f00f6 0x11a423284511706 0x11542ef85db0bc6 0x123c04b808d0b92) (w 0x1ce1e885bb0922 0xcfc4d5877708a5 0x1cc3fd87850d9a 0xe0c2dd849100fa))) (q (q (w 0x25c0468131100e 0x11c2e488010f7e 0x257c4ae8dc707a2 0x11e07289ef138a) (w 0x1fea039c4ed0a55 0x1d8c64282b1015e 0x239a03ec1791122 0x272c01d819f0a8a)) (q (w 0x1f4046813316d6 0x1de400e830502f2 0x22444418de91b5a 0xc12023c04710b6) (w 0xfc023407d80e6 0x82023c0a100b6 0x138c236831b01ee 0x8605980b9028a))))))) (q (q (q (q (q (q (w 0x190c5388a531579 0xf5439a802101fe 0xc9c4118383078e 0x13aa04bc6011052) (w 0x1c141dc8a7b0076 0x25c2f282250d66 0x2840bc86011052 0x208c1c18023007e)) (q (w 0x25e02d8047064e 0x36cc10785e51429 0x28407d8097060a 0x114c01084c2812f) (w 0xf1c1ea833f0e6a 0x1acc36383b91aee 0xc146d9820f00a2 0xe0c04b808d0312))) (q (q (w 0x1f044eb88230046 0xc9c05080fb103a 0x270a010c05b008e 0x11c08286010026) (w 0x23aa009c02100b6 0x4c1828afd0316 0x28428288ed0d12 0x9f402d8047064e)) (q (w 0x72418240138042 0x4c3d3895511fa 0x180443640138042 0x6ac0e3402185be) (w 0x187447e82c3011a 0x8419d868911da 0x4c40a85f710ca 0x11c19380a101f6)))) (q (q (q (w 0x2940c4401380b6 0x18044494021864e 0x1240d58a4905be 0x37a40108305041e) (w 0x4c42d88191116 0x16c02383270142 0x203407481ae8027 0x8408f87728043)) (q (w 0x203a04bc0c5101a 0x23c3bd86011522 0x371c1c180970b92 0x4c62e8dad138a) (w 0x16c0508047064e 0xec04680088027 0xc141e3814f15d2 0x13b446283510232))) (q (q (w 0x29c1a984551612 0x209425f89491136 0x1cd2004c27d0a0a 0xf1c1ed83c3009e) (w 0x13b41a88305003a 0x275c05383531612 0x1372023c8271036 0xbc1b381a30aa2)) (q (w 0xcec47582db05b2 0x23b450f866d0d12 0x83c13e85050c8e 0x4c46e78052812f) (w 0xc1404b81f5011a 0x22cc3e8889f00e6 0x16c0098009008e 0x14a04bc0fb007e))))) (q (q (q (q (w 0x13b404b85c7032a 0x25e009805b007e 0x33dc107802f11d5 0xb6c16c8351060a) (w 0x23b433686890676 0x22cc13e85050c8e 0x148c197409b8fa2 0xb64189861507b2)) (q (w 0x114513843b05b6 0x10f421f8099041e 0x4cc029830519ee 0x255c046803b0722) (w 0x1f4444f809b03ea 0x2402380c51166 0x3ec01f805b0026 0xec1964045812e))) (q (q (w 0xf1c00e8899029e 0xd4c1a88119060a 0x25c02285c700a6 0xfc2828009008e) (w 0x26009827d00b6 0xd4401d814f0609 0x20944a488c50622 0x116193827d0a0a)) (q (w 0x28540b4808d052d 0xc142f2898b041e 0x29c18883510076 0x2352023c32713ae) (w 0x33da04bc2df0c02 0xb0c01d808d0266 0x18744aa88fd0133 0x25c19d868911da)))) (q (q (q (w 0xac4073409b818a 0xec1828035041e 0x171c029831106a2 0x11402380c50136) (w 0x16c01f8009064e 0x13c39f40098026 0x741e383db0786 0x1bc46154035860a)) (q (w 0xec17280511372 0xd4441831108da 0xd44182820f0356 0x2c2427284ed1116) (w 0x22346f480a706a6 0x1f1c44288191122 0x4c02d803f0012 0xd602a832c8013))) (q (q (w 0xec39983db1589 0x37340e683f90b92 0x1164f784550fde 0xf1c00e82291019) (w 0x11401a8305031e 0x29c3f78dcd13de 0x1166d680c512be 0xec0e782f5035d)) (q (w 0x2c2427680450622 0x257c6e387ef014e 0x4c02d803f1b5a 0x8cc3fd40098012) (w 0x23b419386cd1066 0x75457e87a71072 0x2044418850504fa 0x20fc02d882d13d6)))))) (q (q (q (q (q (w 0x4e01f80091076 0xf0c419808d07cd 0x53c01d83110722 0x65422a84ed1072) (w 0x9f428280a706a6 0x20c402d81d903aa 0x2441f8811045e 0x244f58013007e)) (q (w 0x14c2e382188013 0xfe07d80138006 0x22022c1790841 0x83c35d4009807e) (w 0xc4af403f860a 0xb740428384808f 0x2cc3434055816e 0x1e545f280eb08aa))) (q (q (w 0x205c413889f00aa 0x242e184630e42 0x7e41cd88d480ab 0x8c40bc85ff0de6) (w 0xf2424e84d480b7 0x26e17084ae810b 0x28604282a70c36 0x81446a8be70ee6)) (q (w 0x1b3415e85ff0412 0x191c476866d0d12 0x2be18287d11166 0xa9c0b582c513f1) (w 0x2d425740b9855a 0x2f9c348899b010a 0x11f41de865b0172 0x23543b982df0652)))) (q (q (q (w 0x2f405781030bfe 0x1c8413e85050182 0x16c18287d11166 0xaca057c5c308c6) (w 0x81412480b58142 0x2fa45f382c10412 0x1b342ff88d505be 0x190c47689b10d12)) (q (w 0x1c8413e80af0202 0x16c18287d11166 0xc1402485c308c6 0x1c84413889f00b6) (w 0x15602a85c308c6 0x1a2410183a70629 0x3b416f88ed132a 0x21ac3a5841111aa))) (q (q (w 0x15602a809c80b7 0xc12012c6f90049 0x40402480af8242 0x23b423180eb0166) (w 0xb6c16e8795004a 0x2e646687d10a0a 0x12b420a80b70389 0x1fec1b5841d0746)) (q (w 0x287c4cd8583194a 0x1a2434786910c3a 0x11cc05c833b0e2e 0xf4445985eb0a62) (w 0x83c05740b9919a 0x242e188cd0172 0x1c8404e8d6d00aa 0x2bc02a860a815f))))) (q (q (q (q (w 0xa40f840559ab6 0x1acc62c402982d6 0x83c2a3805106fe 0x161c5d982be815f) (w 0x3e405cc4ed0942 0x15400480bd873e 0x154004839f12be 0x23341e880ae81cb)) (q (w 0x2be02488b30fa2 0x12a40ec859d0885 0x182c00484ed15b2 0x13b40398305015e) (w 0x92057c0e500aa 0x257a012c68900e2 0x2405780718c3e 0x2852057c05509da))) (q (q (w 0x19e4098808d148e 0x1cc1828049041e 0x3944f7889b113e 0x289a057c055015e) (w 0x91418240e58166 0x2bc1958dd681db 0x1d4231405580aa 0xc8a057c0550012)) (q (w 0x15405784ed0b5e 0x2be1ce80558012 0x2bc02a832b0b51 0xe3c0eb8be480ab) (w 0x1a240248362815f 0xb7c054833b060a 0x121446a80b3088e 0x2f9409e86010912)))) (q (q (q (w 0x209c0578605119a 0x170c004805510d6 0x152057c09d08c6 0x56c67d40f78c0a) (w 0x5f417f8cf5002e 0x1cc2768c05071e 0x15407b80178c02 0x1c405780738012)) (q (w 0x1c600480af09da 0xd5c1f481a506e1 0x154038855907c6 0x1cc1ce80558012) (w 0x194402ac05513d6 0x22c02a407181f6 0x181400b804680e7 0x1cc004805500e2))) (q (q (w 0x13cc5de846280ab 0x1ce04e807180aa 0x18746d080991591 0xb7419d868911da) (w 0x7b204cc827016e 0x12410780251222 0x209c44f88cd19ee 0x2be18287d110d6)) (q (w 0x3de27b84f915d5 0x2a40e5808d1591 0x2a616f80b7093e 0x2bd42188461095d) (w 0x13cc5ac40f9810a 0x4660ca8462820b 0x1d2c20883d30425 0x15dc198411f90d6)))))))) (q (q (q (q (q (q (q (w 0x195433b84990be2 0x81403f86d90e4e 0x84c52483cd0792 0x61c1828cf70092) (w 0x17fc46a82df023e 0x22cc2828053081a 0x21ac13e889f104e 0x36844d981b48243)) (q (w 0x4ce41380b705ba 0x104402d83d3026d 0x21ac41381870e96 0x116420d814880b7) (w 0x4de21e8457099e 0xf3409b80930ee5 0x1fc36c8275010a 0x12452482050412))) (q (q (w 0x16c16f830519ee 0x1f4445985ff11aa 0x484435827d104e 0x3ec192800900e6) (w 0x2fba02dc055113e 0x1ca4244833b06fe 0x1b6436680b30d26 0x11fc66787fb004e)) (q (w 0x182c29584b109ca 0x233405780990f2a 0x24282886b00b6 0x209c07d832500e6) (w 0x9e02a88c7113e 0x16e20680a51599 0xfb41e08a671855 0x6d4227803b0cfe)))) (q (q (q (w 0x1e5405b82dd0266 0xc14463882701f6 0x22cc3ca80a919ee 0x291203fc8270fa2) (w 0x5a429f803b0dd6 0xf9428b837f0786 0x24e1a48529047e 0x25f46f383ed1871)) (q (w 0x24c1b785250d12 0x17fc46a82df00fe 0x139402d88c7104e 0x241a8830519ee) (w 0xe2429f407f80aa 0xc437880c10112 0x333c197405180a2 0x2e6c28d8a25078e))) (q (q (w 0x28b42aa80508113 0x2e6c28d80890076 0xd441828cf7041e 0x2d64272807f119a) (w 0x11cc01383b500b6 0x1f4445980730012 0x227c41380fb064a 0x2032013c055118e)) (q (w 0xbf2028c0270192 0x209c3ca80b705ba 0xccc59d407f901a 0x2262068747072a) (w 0x12c4652899711a9 0x257c03f8089091a 0x21ac463889f104e 0x1cc0048051119a))))) (q (q (q (q (w 0x9c02a80fb064a 0x2dc070877280a3 0x1a6203fc0a708aa 0x123426986d90d26) (w 0x1fc4af408988aa 0x49c273407f901a 0x115429d80b315d2 0x1034566808d014e)) (q (w 0x2cc07480fe8127 0x235416f808908ba 0x1034566808d0126 0x1e54406895f014e) (w 0x227c013805100fe 0x1cc07d8325104e 0x11fc00440278012 0x61c182405180e6))) (q (q (w 0x14602881d880ff 0x11fc0ec4089804e 0x11602680448127 0x257a026c5c90015) (w 0x1cc004804d0112 0x257a013c089004e 0x7ac3e6404d809a 0x2c4af40898296)) (q (w 0x2ba41e387068153 0x23405384550166 0x9c028883e815f 0x2922013c02713d6) (w 0x33dc024820f012e 0x1814466811b060a 0x13cc2e18721104e 0x1461ce8055004e)))) (q (q (q (w 0x9a04bc605004d 0x4f422140c18c02 0xfa070c4a3094a 0x287c1668de7008a) (w 0x154c344868f1222 0x171c16f88c70676 0x375c4eb89491386 0x25c060847f00a6)) (q (w 0xfe004805100aa 0x14401f8093107d 0x2dfc438403f8012 0xc14024820f1832) (w 0x231c16f80450aa6 0x375c4eb89491bce 0x47425385c71386 0x1804302800300a6))) (q (q (w 0x24013803f0222 0x14c4a9805501f6 0x37f201fc03f0006 0x14c2e389490132) (w 0x16c0138055094e 0x25c0048071007e 0x149400f8cf6808b 0xb7c19d84e50d12)) (q (w 0x275c4a488c716b2 0x16c02985c71386 0xfc0388097008a 0x254c060800900aa) (w 0x1c401f805b00a6 0xfac61c401f8012 0x19f408e805b1bce 0xfc038805b003e)))))) (q (q (q (q (q (w 0x3fa00fc0270012 0x11740598021088a 0x371c026800b01c2 0x1cc00f802712be) (w 0x2600f89eb0012 0x29c070841f0e91 0x7c02380088043 0x7e24a8aec8013)) (q (w 0xc12013c04f0029 0x74410e403f82ae 0xabc1878ca90b06 0x1d4c3b5851d0552) (w 0x116158876f0ece 0x24fa028c0090b95 0x31413240558012 0x1ce004805500e3))) (q (q (w 0x1e54258845d11c9 0x24e05b80b311aa 0x1034461853b1435 0x24c05989210b8a) (w 0x2407d807300aa 0x2941f7407380a2 0x247422a8ac48127 0x93c00240978076)) (q (w 0x2940bb892f0532 0x83c02481ba8133 0xc1205bc86b119a 0x25c05b80c18132) (w 0x21ac46688c107a2 0x386300889e816f 0x11bc0e640e9816e 0xd142048355119a)))) (q (q (q (w 0x3a407084cd0e1a 0x235438a88e50bfe 0x38603980510012 0x218c49e8afd1111) (w 0x25c04c40e98b8a 0x25e300889707a2 0x248c6bf804511d5 0x25e04b8304808b)) (q (w 0x17144918863008a 0x191c4768a1f0d12 0x12404b40458a62 0x4042e2892310c6) (w 0xac40564045808a 0x1dac046845500ee 0x18cc229844b0d6a 0x106419f835d0796))) (q (q (w 0x2b1c38c864507f6 0x10dc0808e09044e 0x31ea04bc3831146 0x2665928d6b02ee) (w 0x284c3a180970076 0x218c49e88890706 0x13bc38d85c51246 0x11413e80e9060a)) (q (w 0x15407085ff0012 0x24472805100e6 0x23ca04bc0090e2a 0x121c182801d004e) (w 0x17144918921014a 0x9c3008896804f 0x3842ff80090b8a 0x16d40048715012e))))) (q (q (q (q (w 0x227a013c00901c2 0x102c0228097816e 0x124018404591ca 0x7ec1828cf7041e) (w 0xdfc0cb84528063 0x1e342588749014a 0x40432189b1043e 0x13bc1c68247081a)) (q (w 0xc1404c8742815b 0x2b401d80490082 0x13bc38d80310b8a 0x17fc4918863008a) (w 0x2394206870d11ca 0x1061a883048063 0x2402a80310ca5 0x1c54013807300a2))) (q (q (w 0x268c3a440278012 0x2a9c229836f067e 0x3ec04980a501ae 0x3d444f4031881a) (w 0x1240604045919a 0x227c120803b00e7 0x26644885eb0c0a 0x96c10a821b0001)) (q (w 0x1a242458be91afe 0x78432188ed1362 0x31416f86f711fa 0x2b600683048003) (w 0x404686290f4e 0x9f404c88cd012e 0xb7c45985310012 0x209c44880c5004e)))) (q (q (q (w 0x227a04bc051076a 0x23f432182e30c0a 0x1ec0e1409985be 0x122c1618be717d2) (w 0x190c47689b10d12 0x5205bc0c505be 0x5605b81010076 0x224406288b30132)) (q (w 0x204cc27d104e 0x2644668001802a 0x144298809710d6 0x31438a827d1166) (w 0x2401388271122 0x245200ac00911ca 0x142404bc2df0a32 0x40204cc93f0c0a))) (q (q (w 0x316024892302a2 0x314182800d0c15 0x17ac49f82df0132 0x240138015124e) (w 0x218c4518000801b 0x9f429889230b8a 0x3449f80990a12 0x540138009124e)) (q (w 0x6004871500a2 0x2392006c57b0609 0x21aa000c0090002 0x1d2c49187a7033a) (w 0x7841bb820f016e 0x7ec52b8305042e 0xb7c13e88b31122 0x2ddc3214015927a))))))) (q (q (q (q (q (q (w 0xb7c37b88fd0bba 0x1b143bb858c8133 0x26404689290a96 0x17ac30289230aa6) (w 0x2662e2888905be 0x154c141820f0081 0x26443186051246 0x542e28889012e)) (q (w 0x1c416f84ef127a 0x4013800900aa 0x600488e500a2 0x600080090e29) (w 0x17ba00ac0b30125 0x2392013c4fb09f2 0x40288009002a 0x218c0398030802b))) (q (q (w 0x239420681270e1a 0x40288009002a 0x2792000c0090e2a 0x280c366847915ce) (w 0x56249864311da 0x600480011bc9 0x4018c00311c9 0x192c07940018012)) (q (w 0x2636689fd0db2 0x1aa028c17d1a45 0x1b8c1e88bc50c06 0x27146e68ddb0256) (w 0x182403780c90b92 0x124c3018dbc80ab 0xa8c3038cde80e3 0x3ec301806f0ffe)))) (q (q (q (w 0x104c03d82c680e7 0x1b340fe80f90346 0x26ac01d822d0c46 0x382406187330d8e) (w 0x124c00a831d159e 0xe0c1828603101e 0x257c098880715fa 0x1414039808d101a)) (q (w 0x1fe43fe86090ffe 0x1efc3f988010d46 0x156134806f00aa 0x103408f822d0bd1) (w 0x1b8c037804d12be 0x112039c60900aa 0x371c01e895f081a 0x1cc1828049009a))) (q (q (w 0x1542e7860900de 0x2a201ec06f138a 0x1bc02a803d04d2 0x11607d877c807b) (w 0x53c1bf86850609 0x201c01d83fb044e 0x4c41c88acd0ffa 0x141404680450016)) (q (w 0x1bc3f98269007a 0x1bc03884d2808b 0x143402ac0a708aa 0x1ff447e88ed0d9a) (w 0xf4022895f0016 0x11603787f304d2 0x10b4269803907e1 0x1154057845d091a))))) (q (q (q (q (w 0x1034566808d014e 0x10d401086e30073 0x23f2038c269007a 0x192c311830507be) (w 0x1540e686d9006a 0x36b41a980a7099a 0x13b462e85c9119a 0x376c286806f032a)) (q (w 0x10d402285c90192 0x371c01e826900e2 0x146c498403580de 0x7bc62483bb02d2) (w 0x1bc0238034807b 0x20c01ac06f0e2a 0x1561088272808b 0xd40378045051d))) (q (q (w 0x84402187dc806b 0x29c47a4045840e 0xc12038cccf08aa 0x5dc18240738372) (w 0x24e0bd830480f7 0xc1204bc9670609 0x5e4182409983f2 0x17602e83048153)) (q (w 0xc12057ca6d0609 0x1ef418240b79412 0x3163f383048187 0xc12064cc650609) (w 0x7dc18240d79282 0x3a6653830481c3 0xc12079c3f50609 0x25ac18240f999b2)))) (q (q (q (w 0x46e66d830481ff 0xc1208ec52b0609 0x2874182411f947a 0x4ae35b83048243) (w 0x1c3a099c1430609 0x4a4182413783ce 0x4f65ae83048253 0xc120a1c28d0609)) (q (w 0x12041824145849a 0x53e0b683048293 0xc1209ac1350609 0x63418241398272) (w 0x54e391830482a3 0x105a0abcc910609 0xa1c182415983ce 0x32e065830482b7))) (q (q (w 0xc120aec3bf0609 0x12dc182416d88ea 0x5be0b7830482ef 0xc12002c0050609) (w 0x318c18241798802 0x45e08b830482f7 0x6a0c3c00300a5 0x1b244c3418980de)) (q (w 0x2f4c04983f30252 0x2260a680888317 0x20e01a80010105 0x23a20a6c2111359) (w 0x47a0c6c0350002 0x27c03d800d026a 0x20c0c6801b001b 0x466b87b8826b)))))) (q (q (q (q (q (w 0x27c0f4418f806a 0x4d40c7805d013a 0x656041801a80bb 0xa3c0cbc0350001) (w 0x43ce419b8106 0x8020cec083006a 0x66c054805d09e6 0x3466a405d826a)) (q (w 0x17401a80010082 0x36a006c1350336 0x10604f804b0cce 0x2392025c0351bc9) (w 0x1c540c6809f0332 0xf1c61c890280bb 0xa5a09ac7b5003a 0xc6c1ee89190e0e))) (q (q (w 0xd4c05381350f56 0x1e743dc85c313b6 0x1eec5c58682826b 0x170c4ed805b0bfe) (w 0x1e8409a87b90f3a 0xd4000805d0f3e 0x4d46628083001a 0x1e84041805d001a)) (q (w 0x276a006c0350002 0x4006805b8006 0x4d60ca800d806a 0x6665cd858914e5) (w 0x2e6c1ab80590031 0x3409a817d013e 0x58436c401980ba 0x4d40cc801880b3)))) (q (q (q (w 0x1e82006c00d00ba 0x58a00cc0350002 0x1e943da87ab07a2 0x3d620680f480bb) (w 0x14a015c02b12b1 0xd400089d9007e 0x1eac1e88163033a 0x6400087a50f6a)) (q (w 0x14ca00cc00d006a 0xec3498a1f09d6 0x1fec32786d90da6 0x1e8423f81090a6a) (w 0x14c474807b006a 0x1eac1e887b90b8e 0x640ce87a50f6a 0x660cb800d031e))) (q (q (w 0x640cb805d0f41 0x6c00cc00d006a 0x642d3803f8106 0x12ec40a405d8b96) (w 0x12cc5134109801a 0xd440a8c070212 0x6fc0704135801a 0x302070ca930572)) (q (w 0x2a409c40c187e6 0x174060803e8273 0xfcc0f441618032 0x5860b088e482c7) (w 0xfc03e81390031 0x218a01fc05d02c2 0x2a0422a829d0c7e 0x4e6051840d0daa))))) (q (q (q (q (w 0x7044b881a101b5 0x7446081bb0076 0x83c09c886307a2 0x6402e87150096) (w 0x12e472800d007e 0x199c0d8847f1061 0x1b64338814d0e6e 0x4c441c82330ff6)) (q (w 0x20b43fa883f0146 0x3404180351022 0x53666f825e8273 0xfba0b0c00d0106) (w 0x68409a84b301ca 0x21ac084801d0a92 0x83c0068035102a 0x4e40b080a30262))) (q (q (w 0x12c02e8019007e 0x17c0c282b681cb 0x197c48889c703d6 0x1f442eb8dab004a) (w 0x3941e8801d104e 0x83c0b080a30262 0x17400c80830272 0x10dc0258505007e)) (q (w 0x15bc5b08c3e803b 0x16a2012c1b10cce 0x204202fc035003a 0x1fd4006882d004a) (w 0x375a012c083006a 0x137449d40e5801a 0x154401781a30356 0x22458a826305b6)))) (q (q (q (w 0x1a4c3388a1f1afe 0x179436c86d309ee 0x333431f87fb065e 0x17404180e507a2) (w 0x74029804b0a0a 0x7601f805f041e 0x248a017c0a302c5 0x131c61f404b803a)) (q (w 0x1e440d085490ade 0x23146db8383003e 0x28c23f8131111a 0xd441d80831012) (w 0x25240068867104a 0x6400e805d0096 0x7e482801d807e 0x6843c481db09fd))) (q (q (w 0x4c444c81ab02b2 0x226c10780a308fe 0x20cc00f803f0cf2 0x20c3ff881b006a) (w 0x3400c805d003a 0x2fa437487108033 0x2994149401d841e 0x1a2414e81690c3a)) (q (w 0x83c6bf8155056a 0x9bc070401f8356 0x28c5408b890816 0x20c01a800b081a) (w 0x6342e5801911ca 0x4ec04f817a807f 0x1760c983428097 0x239402580db02ad))))))))) (q (q (q (q (q (q (q (q (w 0xfc0c680190e2a 0x17e09f83ae807f 0x102c23684ef046d 0x22620680a30daa) (w 0x24f206dc13b04f1 0xc6c4b181ed09be 0xc64344891d1222 0x1c2c5c4829d0a8a)) (q (w 0x4ec4f183030076 0x2394051893f0032 0x83c0c687150b96 0xd46f2803f1246) (w 0x1714022874a81c3 0xb0454789f8808b 0x1143a189790086 0x35fc34489110c3a))) (q (q (w 0x83c1d680e10fd2 0x248c49f80a30112 0x172c47288631bca 0xfc0068019006a) (w 0x3fa01fc715031a 0xc9a022c019013e 0x5e01f8019002e 0x10c03186b30771)) (q (w 0x3440a873507aa 0x2940e34089841e 0x1ee44ed879d19ae 0xfc01a80010106) (w 0xfc0c5846281c3 0xf541d040e581c2 0x275c6f389c30b8e 0x58c05180531bae)))) (q (q (q (w 0x114072807d0c02 0x64006819503aa 0x2522022c0e1007e 0x3840228809005e) (w 0x1eea017c03f0106 0x34dc3d4801d0c02 0x1e843d285c308fe 0x276c3ce87b50f3e)) (q (w 0x6400680830f72 0xbc01a8001007e 0x355c05d8a26803b 0x2c19582dd0ffa) (w 0x2744af820f0ef6 0xd43fa87f3011e 0x9441c40458106 0xf5423f8831064e))) (q (q (w 0x17c2e3873700a6 0xd4416839d107e 0xbc00e8045001a 0xf2012c019007e) (w 0x287c02f88170382 0x1a24347891113fa 0x83c02288d517d2 0x170c413800d0e42)) (q (w 0xeb4044403d8c02 0x206419388230706 0x20544eb847f0146 0x11203ec045001a) (w 0x74012803d002e 0x5e00c803f005e 0x112044c6011385 0xfc017801d00be))))) (q (q (q (q (w 0x5a46c9405f8032 0x10c34489f90c3a 0x222c16e8bf70176 0xad205dc78f0e8a) (w 0x6ac107801f0296 0x1e1c1ea87b0803f 0x2ec00f82dd0e5a 0x7e1078083026a)) (q (w 0x32dc14d85450a29 0x2474008800f0d36 0x7c09d89e30606 0x141400c847f0146) (w 0xb4044401f807e 0x379c2e383d5118e 0x17c00f80531bae 0x9401e807d002e))) (q (q (w 0xfc00c800d008a 0xd8200bc01d005e 0x131c6db8a4905be 0x11fc1d683270ade) (w 0x20ec41284d91292 0xbc00e80171012 0x640068083006a 0x25344204017807e)) (q (w 0x204441687371072 0x5a00cc00d006a 0x7601a800100b6 0x7e00b80350225) (w 0x5a012c031002d 0x43c1d7402d8116 0x20c00b878b003a 0x2f6200fc01f005f)))) (q (q (q (w 0xc9a01ec1d50096 0x180400c403f81b6 0xd43ad8123007e 0x6a46f34019802e) (w 0xf401680190b8e 0x74012802f003e 0x5c3c581870006 0xc4a440198106)) (q (w 0x41a00bc019002e 0x1a6c0be8ba306ca 0x6344ed860517ca 0x4041879d002e) (w 0x181400b4001806a 0x76042809a8033 0x200fc5ff002d 0x962e5809d0b4e))) (q (q (w 0x199c01a80190225 0x6600080830f16 0xb608783af0225 0x2394017c0a307dd) (w 0x4012871501a2 0x2a0c0598064807b 0x28c206802f1502 0x379449f88e50fd2)) (q (w 0x1c540128035007a 0x104000402f8002 0x401280c0807b 0x230c3548888807f) (w 0xffc44840418b8a 0x7c020874b11aa 0xd46f2800d10c6 0x239401f8007127e)))))) (q (q (q (q (q (w 0x1e38a8001005e 0x279403b83cd04e1 0x38c21283cf09aa 0x24a431e86c51336) (w 0x23543ca88910446 0x7c3cb80411166 0x28c48280070fd2 0x218c6f2893f11ca)) (q (w 0x940068035005e 0x5c30280010e2a 0x7e10687b0800f 0xbe000809f02c5) (w 0xf4c06383fb0441 0x1d2c046858b04de 0x58c08b80e90572 0xd40ae807f01da))) (q (q (w 0x400b8007004a 0x2d2c05c8daa8083 0x333c02086670e96 0x346eb867901a2) (w 0x14c2e3883f05be 0x11fc4e189d7006a 0x5c00380250bfe 0x2e42020c0010336)) (q (w 0x36ac6678c5300b2 0xbc6fe8def017a 0x22cc41f82df0082 0x19e44e189d70b8e) (w 0x20c01a847f00a6 0x5c00380250bfe 0xf4c19e402f8336 0x270c6f489d71bce)))) (q (q (q (w 0x75414e86791bae 0x17fc006815d007e 0xf400b8007004a 0x20e201fc19b005e) (w 0x14c1c180a30262 0x2d842e3849302fe 0x20cc41888410e6e 0x3401a882d107e)) (q (w 0x5c00380250bfe 0x66c017803d0002 0x28c0984041807e 0x19e41ff89d6808b) (w 0x375c4e18de91bce 0xb7c11e404b801a 0x3440a886b10da 0xe0c249872480b3))) (q (q (w 0x206441188290e6a 0x1d34673801e80b7 0x2dca00fc8931192 0x1d2a02fc9b71a7a) (w 0x17c1a5889107fe 0x16402d801f05be 0x347c44c401f801a 0x206c42e88a10e82)) (q (w 0x1040258045003e 0x17fc006803d007e 0x66c00b8007004a 0x5c302802f0002) (w 0xd409280190003 0x600b86050002 0x1be41a0845504b9 0x80c2c18141068e))))) (q (q (q (q (w 0x1a344b287370076 0x48406b8099105a 0x20dc28e807b023e 0x50c3d0883f1066) (w 0x4039871500de 0x94c2c9860a800f 0x1c542e586bf029e 0x40398007061a)) (q (w 0x250c08a8144800f 0x944000400d8002 0x6617b8000802f 0x200fc0730001) (w 0x354000402581a6 0xd60678000805f 0x201ec2cf0001 0xb44000403f85a6))) (q (q (w 0x12e16a80008083 0x202cc2530001 0xb24000405b80d2 0x196165800080bf) (w 0x2034c5910001 0x30c00040738b56 0x1f63f5800080ef 0x203fc0d70001)) (q (w 0x28e4000406d80da 0x22663a80008107 0x204dc3b10001 0x1b3c00040b98d7e) (w 0x2f61e280008177 0x2060c6ff0001 0x3f400040c38e62 0x33e0998000818f)))) (q (q (q (w 0x2068c1370001 0x4f400040d38ea2 0x35e219800081ab 0x206dcb450001) (w 0x18400040e18eb2 0x38e17c800080c3 0x2072cc7d0001 0x6dc00040818102)) (q (w 0x336066800081d3 0x2076c0f10001 0xbc400040f182e6 0x3fe0a8800081fb) (w 0x2083c5570001 0x8e400041098d82 0x4560ad80008227 0x208bc2ed0001))) (q (q (w 0x60400040cb8196 0x4860b68000823f 0x2058c0b10001 0xbec000406780ce) (w 0x49612180008247 0x2098c23b0001 0x2bc0b340019332 0x37c006406d80da)) (q (w 0x1641c688e4815f 0x1c38a84ef0b96 0x37e0718560800f 0x224089807b0521) (w 0x26c01e80df0616 0x4ac06b80c91a0e 0x30a01ec06f003e 0xf427785cb0bfe))))))) (q (q (q (q (q (q (w 0x217a003c0070e2a 0x19c06c403d81ee 0x1c00f85cb01a6 0x16fc083407b8e2a) (w 0x1ec27785cb00b2 0x2392003c715000e 0x1b2003c0070242 0x2d543fc406d822e)) (q (w 0x23c403877b101e 0x2b4003407b8ffa 0x180400340898e2a 0x1c2e580c2800f) (w 0x1e04484ef0e2a 0x1a044c5c30195 0x1f467740ad866e 0x37346de8dad138a))) (q (q (w 0x261c06585c9009a 0x1b8c02b811b015e 0x182418f867306f6 0x35430180fd01b6) (w 0x2afa03ec04105ae 0x27143b88dad092a 0x13944af89ef18ba 0xdec29c853707f6)) (q (w 0x35430580010bf2 0x2b404e807d0082 0x1c22000c1a300b6 0xa7c24b85b90fa2) (w 0x9c53a85ef0b92 0x1c7418a831700f6 0x1bbc39486930d8a 0x36b41c1853d0de2)))) (q (q (q (w 0x31744e287710aa6 0x257c4f58dcd1b7a 0x3544ee80010c02 0x27403e804105ae) (w 0x11c0d1805b015a 0x64407940018096 0x33c4af825906b2 0x4003805f013a)) (q (w 0x1345f687fc804f 0x1ee04980988097 0x1c013803f03ba 0x314008819080fb) (w 0x5c03e816700da 0x9c003809d0002 0x40bb80068003 0x5bc00880b6802f))) (q (q (w 0x5c3b8895e804f 0xafa036c09d003e 0x16142c480370766 0x24c09481790a52) (w 0x6413d85390812 0x59a00cc05b000e 0x1c0118019004e 0x274020805b0002)) (q (w 0x1b44af801f0732 0x9c0674017802e 0x27400b800700be 0x52403d40178002) (w 0x1c0008017022e 0x1c0bb80ac8003 0x4a407c8cb4802f 0x1c4af869d024e))))) (q (q (q (q (w 0x13ac2c14019813a 0x1ca438c86f90076 0x36b41e88d0b0706 0x27ac4f78c5d138a) (w 0x4a4272851b13ba 0x2cc098809301ba 0x5c00f80010346 0x27400386010c06)) (q (w 0x1da00bc95f0032 0x192c10181010076 0x33c42a986f11466 0x146c4ee8dbd18ba) (w 0x68c06e812909ca 0x40598131003e 0x257c00b809d000e 0x4a42c58076802f))) (q (q (w 0x5c4af8153024e 0x40200cc007013a 0x36f46d689ef002a 0x1dc079803b13ba) (w 0x2cc0a981290b16 0x5c2ff86050002 0x241a000c019000e 0x44af40158926)) (q (w 0x182400686e28003 0x36012811106f6 0x25a000c0470001 0x24744af40178b16) (w 0x148400885170d92 0x1c00080930192 0x148400880168033 0x6400380930192)))) (q (q (q (w 0x22403f40018002 0x4054811d09e6 0x3340024019800e 0x8e05480bb0106) (w 0xdec1758b6713b5 0x17f4012800d024a 0xccc19a8571081e 0x9bc13b852f0852)) (q (w 0x3b400280f10a2e 0x8c0598065019a 0x454046829d0b7e 0x13b402c80690176) (w 0x2a40ea811d0032 0x118a002c0070002 0x13cc579809b0b7e 0x4002801f00b6))) (q (q (w 0x224618400d800e 0x360038001001a 0x1a4076801701e5 0x40548005001a) (w 0x5940294001800e 0x407f80010242 0x1a340ef875a8003 0x1e1d481f0800b)) (q (w 0x142006c00906e5 0x5f40528be504ae 0x6622a8be4802f 0x172c23180170139) (w 0x192c2cc8062802f 0x8240508402803f 0x1b34011c01d040a 0x6b40f840278d12)))))) (q (q (q (q (q (w 0xde32f832902d6 0x74c32c816b000d 0xa9c05540078412 0x7436c8693000e) (w 0xa9403c8209006e 0x12401388ed0202 0x1dca003c0271222 0x1964014401d804e)) (q (w 0x82416281d3077a 0x741ce4029825e 0x235445987d100de 0x7647685ff0b86) (w 0x98c17481830169 0x7418c831703de 0x23b433686890d9a 0x1bc1ce827d0c8e))) (q (q (w 0x170c46a88b30fa2 0x1e4014401d8bfe 0x37bc075806a8053 0x143c0744037913e) (w 0xa7422880bd0532 0xb9c57d8a3508aa 0x16c4235403b8b66 0x134c22f83cd0bda)) (q (w 0x266c013808509aa 0x19a433789110e3e 0x82416280290d7a 0x642694029840a) (w 0xec014801f0db2 0x40404680b3006e 0x9f4298801d054a 0x402485050aea)))) (q (q (q (w 0x1bc1ce84630b9a 0x235444f88b30fa2 0x5200cc5ff0b86 0x35dc0a389fd08aa) (w 0x2ef200ac0490706 0x5c231801909e6 0x1c8400b8605013a 0x57a00bcd330b96)) (q (w 0x5c0d2846300ea 0x13cc08c4019813a 0x662e580170032 0x4240af85891549) (w 0x27408283571736 0x22c2e580170032 0x660278032802f 0xbc2e58359070d))) (q (q (w 0x27400ec463013e 0xafc18485ca803f 0x312c48e84071746 0x5c0518971001e) (w 0x118a014c463013a 0x27c0868011070e 0xa604e80170052 0xa2019c1bd007d)) (q (w 0x7604e8017003a 0x24741c38c4d0635 0x118c00b810d003a 0x27404f810d0022) (w 0x29340194011802e 0x34c414d86011526 0x27c086800f0162 0x404e801108c6))))) (q (q (q (q (w 0x7c134801d002e 0xcac38a400f802e 0x15e2008c95f001e 0x5e00785ff09da) (w 0x763d585350c7d 0x39c0d180b301a5 0x18400e8049010e 0x7e000820f001e)) (q (w 0x7c014c29d00e5 0x19446f28923001e 0x2340598080803f 0x18400082a50202) (w 0x1840008049001e 0x180400f4033801e 0x5e00885ff002e 0x1641980051059))) (q (q (w 0x7e007832b12bd 0x1ffc3ab8023101d 0x228c01340239002 0x174c62b8c471aa2) (w 0x1a24366812f0046 0xa9432388ed0cda 0x1dea011c049142a 0xde407808f1572)) (q (w 0xee3bd8a230d11 0xfe00784ed0185 0x10600b80111bca 0x1a2027c00f00e5) (w 0x68c0f8816901de 0xa7418a82d70172 0x23b43368689009e 0x18402480330c8e)))) (q (q (q (w 0x14601f8001001e 0x14402dc03f11d1 0x5c00886510082 0x23ac09888e480a3) (w 0x23b4344804f053a 0x16c00780010066 0x181400b803f0082 0xfc018801100a2)) (q (w 0x20c2008c0170022 0x323419f84550b4a 0x1200bc37909ae 0x2002c0530bfe) (w 0x27ba00bc00f002e 0x4c400081e5029a 0x257c2ff89c5001e 0x2602018c9eb0ca2))) (q (q (w 0x1dcc3e8802711da 0x1242e482811166 0x11a432e89e48083 0x2c40680070ffa) (w 0x1043df88010eae 0x73c4f78c5d1b7a 0x27142828001001e 0xc44f586510022)) (q (w 0xab40d380a08083 0x23b450a84390d9a 0x1d5c3ff8103000e 0x1efc4008a6f0ff2) (w 0x2544e483210baa 0x1414018804100a6 0x27ac32880010022 0xa840488022800f)))))))) (q (q (q (q (q (w 0x142c013898c8047 0x9e152852d11da 0xcfc22a80bf08a5 0x9c0468015028e) (w 0x201464484930706 0x8c3df88010016 0x22ec62b8c471aa2 0x311400780010092)) (q (w 0x27ac32880110062 0x27740038c4f000e 0x4c200ac601000f 0x3c00081e50c0a) (w 0x1ff45f6877a8047 0x201c407800b011e 0x3c00080490046 0x4400a89eb138a))) (q (q (w 0x2774023895f000e 0x5c2ff868c800f 0x3c03080010092 0x23b436686470d5e) (w 0x20cc41c80050066 0x194400380110002 0xa740b480ba800b 0x410788eb03de)) (q (w 0x17fc0984015801e 0x17fc4a44017801e 0x1a240028015002e 0x12432388ed0cda) (w 0x1c03080010066 0x1ed2002c651001e 0x422d801d0bfe 0x3c003806100b2)))) (q (q (q (w 0x276c00287a10ca2 0x3c0634005800a 0x13bc316804e802f 0x1402c8011002e) (w 0x34200bc007001e 0x27941bd8de9004a 0x5c667867918a6 0x4401988ed0d9a)) (q (w 0x49432880590002 0x160078007000a 0x3c008c0c711d1 0x16003800513b6) (w 0x1c00780c71bc9 0x19b43448014802f 0xcc024864711da 0x5600780610002))) (q (q (w 0x181409880170022 0x14003800f0006 0x2522008c5a90007 0x1400980150c0a) (w 0x276c00880070006 0x27c04040038006 0x3792002c00f005e 0x3c4f58003008a)) (q (w 0x18b2003c83f06da 0xa540b886130686 0xdb402c80a300d2 0x27ac001883f000e) (w 0x4b40014007801e 0xa008c0030036 0x7aa009c011000a 0x1a2409189110346))))) (q (q (q (w 0x1a4475816902e2 0x4051845b0262 0x3c08f805901f6 0x150463c85fc802b) (w 0x48c071827704de 0x1a414a81710572 0x47c00a8107013e 0x4402c80070006)) (q (w 0x17200ac013001e 0x28c03482950c26 0x3c00880590006 0x252431f8678802f) (w 0x5400b8029199e 0x4403080070002 0xc016860b001e 0x157444140158022))) (q (q (w 0xbac22a868b0dce 0x1e5c1bd89f31572 0x204059803501da 0x3ec051845b00d2) (w 0x14007812500b2 0x18b200bc03f11ca 0x28c03482950c26 0x19e200dc00f00b2)) (w 0x4941bd86ed0dce 0x6c007810709de 0x3b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,13825999006),(2,14698340511),(3,13825998912),(4,874050957662197947152369704974),(5,986406528108871734),(6,294039690557658556271586042978902053478414),(7,115),(8,13825999030),(9,14698528960),(10,131956429406400),(11,76170997614343214011523104),(12,1053969321029132433),(13,1135035763387719839),(14,5111746643766496007884884715176001),(15,15772475574),(16,8523409192380924551282),(21,153825576495253248389362498283154331402271),(22,1008911881929482273),(26,10671595675),(27,792357795771133621612812091424),(28,571994494771501847447356047391),(29,794812517101953753096770732063),(30,1657437920154132577),(31,138554237575351),(35,1490977),(37,247746334760331185424340527662889221464078),(38,120408738046066),(41,1753174),(42,309519165923789312967598931985),(43,15705055338),(44,12282388594),(48,12281856078),(51,100616723734642),(52,100616455241842),(55,1581239),(56,123159194681433),(71,123707273224246),(83,127008090284239),(88,123705729720470),(96,139103388999794),(102,12282093682),(112,103366375194738),(114,139103993348269),(122,4442380051875163796432841204817934),(131,1017933376915955826),(147,120410952818802),(150,1302583),(152,131955824672880),(179,12081004712),(186,1058472919314014322),(196,12953313334),(231,12886392889),(239,29319661219454987001913369),(325,1013409975407730711),(338,10551893420373096783894),(384,1884353),(392,1040455223410811022),(429,37783211994024354503131168),(440,8855495628300033245298),(441,106390084321065885076414496),(448,1058472920455176306),(470,1013428125940572305),(510,43221496380180544797007894),(516,118211795902578),(588,14942425704640249831496),(630,129208120270962),(659,13282196222757367775272),(685,279803768724178321057532600345),(695,1080969473349263407),(719,1058473471284658290),(777,128658095661223),(808,123158188507169),(818,111234162421339913628229664),(819,100615985537169),(878,2398328957001978265617),(881,15033966688),(901,100617260548239),(906,1884342),(938,8634058129426230091926),(950,12215115806),(982,15436218384),(1141,11806425149669892284448),(1142,3383583),(1160,3383599),(1199,1753270),(1221,34154552733070276633559054),(1229,3514721),(1250,13825917006),(1262,12215107614),(1269,12886392896),(1271,15033876576),(1295,3481969),(1335,7600878300365559554063),(1382,1040449725517127830),(1413,8634058125577939419334),(1414,34156139369260889183813712),(1441,70730683825120790760251596),(1445,23878683284360327426474001),(1468,111225787599529900205940815),(1482,792357796324418850233786949664),(1489,15034163405),(1561,15503999119),(1575,15436791990),(1639,15034138713),(1750,14631223386),(1758,16912924796),(1766,16107618416),(1779,14362476560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x68c16b8b4b1bcd 0xd4033866701c2 0x6c0098ccf003a 0x1840038003002e) (w 0x4400a85ff0002 0x44001802d001e 0x1eb200ac6010027 0x5a414e898b0086)) (q (w 0x4c40348295075a 0x18402c80010146 0x174439e4017801e 0x24440f780430e86) (w 0x2e5409f86890ade 0x1c2c0b4829d0216 0x27c03480b1052a 0x18402c803f002e))) (q (q (w 0x1a200bc00f0002 0x14083809f0c26 0x3c00a80170036 0x4c00880070006) (w 0x1e3028012800b 0x3c04f80cd0215 0x440038005021e 0xe0438a40038006)) (q (w 0xc00783b500c2 0x59c1ab8174800b 0x3c27680c101ca 0x1840028c4e800f) (w 0xc003800f076a 0xed403089ea800b 0x2c2c09383c2800f 0x1a444cd84d7078e)))) (q (q (q (w 0x2e8c00388eb13de 0x11541a980010262 0xed403081cf014e 0x1804008c00f0006) (w 0xed40308715000a 0x257c2ff800f0006 0x3c00183b500c2 0x143008650800b)) (q (w 0x3c0038002800b 0x8401c889e800f 0xed4030895f009a 0xff41884013801e) (w 0x73c0988011041e 0xed40308381000e 0x460018001001e 0xfb45a186051745))) (q (q (w 0x29c2e4874b002b 0x5c00a8732802f 0x1c0e786dd0022 0x257c05380010702) (w 0x4c00783b500c2 0x23c01d40118006 0x1024238828b006e 0x234566875507f6)) (q (w 0x29c0098dad0022 0x144af8dbd0702 0x1c1da8061039e 0x1844ee8003001e) (w 0x1c540078003076a 0x3c00183b500c2 0xc1da8061008e 0x1843b64005801e))))) (q (q (q (q (w 0x3ec0078003076a 0x163018003800a 0x1e001806f003d 0x1e00383010005) (w 0x1604372820b0a4d 0xf445bc86650932 0x191c50f855b007a 0x24415288ed0d9a)) (q (w 0x3d43b140118aa6 0xac22a800906e6 0x1243a9800f086e 0x1ff2004c3d10002) (w 0xac0058455001a 0x41e881df00a6 0x42005c7bf001e 0x1bc3718dbd0b92))) (q (q (w 0x1d942a98008801b 0x1414098800d0eea 0xc02b800f0c0e 0x14037895f0002) (w 0x1bc4e28003000e 0x182400140098006 0x12c3bd40098012 0x154c00587ff011e)) (q (w 0x203440788071012 0x2453787f90eae 0x4003800500de 0x3c00186070a0a) (w 0x1c54001806f13ba 0xf0a002c00300de 0x30cc2cf837106ea 0x3c30384ed06ae)))) (q (q (q (w 0x15400c874a800f 0x4c2e48dcd1b5a 0x1bc00086e31b7a 0x1c02b86070c06) (w 0x277400180050c12 0x2c32000c00300de 0xd6c5a185d9078e 0x29c6d68ba30926)) (q (w 0x1ffc2a9895f0026 0x1e74406880f1012 0x1c400380570002 0x141430186070c12) (w 0x1c54002800300de 0x4b4000c00300de 0x11c00180010312 0x300de))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h67 h69 h76 h95 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4042,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1181 u95 95) u119 119),Z2076,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u1 Z424 1),Z4123,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u59 Z1350 59),Z2311,Z3595⟩,⟨(R (R Z748 u31 31) u47 47),Z1538,(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R u18 Z971 18),Z1854,(R (R Z2883 u55 55) u64 64),Z3947⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4059,(R u67 Z174 67),(R u67 Z174 67)⟩,Z1210,(R u34 Z2132 34),Z3337⟩,⟨⟨(R u67 Z556 67),Z4140,(R u67 Z556 67),(R u67 Z556 67)⟩,Z1400,Z2354,Z3641⟩,⟨Z787,(R u128 Z1650 128),Z2665,Z3875⟩,⟨(R u82 Z1012 82),(R u34 Z1918 34),Z2958,Z3966⟩⟩,⟨⟨⟨Z309,Z4078,Z309,Z309⟩,Z1230,(R u59 Z2190 59),Z3460⟩,⟨⟨Z632,(R Z4156 u124 124),Z632,Z632⟩,(R (R Z1470 u31 31) u61 61),Z2376,Z3735⟩,⟨Z813,Z1763,Z2733,Z3909⟩,⟨Z1076,(R (R Z2008 u111 111) u119 119),(R Z3017 u124 124),Z3985⟩⟩,⟨⟨⟨Z377,Z4107,Z377,Z377⟩,(R u18 Z1297 18),Z2235,Z3521⟩,⟨Z690,Z1507,(R u128 Z2480 128),Z3773⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2781,(R Z3929 u76 76)⟩,⟨(R u82 Z1115 82),Z2041,(R u59 Z3080 59),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4046,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1187,Z2093,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R Z484 u2 2),Z4127,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u59 Z1361 59),(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨(R (R Z774 u95 95) u111 111),Z1548,(R u59 Z2603 59),Z3849⟩,⟨(R u18 Z982 18),Z1874,(R u128 Z2902 128),Z3952⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4064,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,(R u98 Z2148 98),Z3399⟩,⟨⟨Z568,Z4144,Z568,Z568⟩,Z1407,Z2361,Z3670⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),Z2679,Z3881⟩,⟨Z1032,(R u98 Z1937 98),(R Z2962 u123 123),Z3971⟩⟩,⟨⟨⟨Z320,Z4085,Z320,Z320⟩,Z1242,Z2211,Z3465⟩,⟨⟨Z638,Z4161,Z638,Z638⟩,Z1478,Z2380,Z3745⟩,⟨(R Z829 u76 76),Z1778,(R (R Z2748 u119 119) u125 125),Z3915⟩,⟨(R u18 Z1087 18),Z2013,(R u63 (R u59 Z3025 59) 63),Z4002⟩⟩,⟨⟨⟨Z401,Z4111,Z401,Z401⟩,(R u18 Z1305 18),Z2242,Z3538⟩,⟨Z701,Z1515,Z2512,Z3801⟩,⟨Z917,(R u34 Z1812 34),Z2788,(R Z3933 u76 76)⟩,⟨Z1132,Z2045,(R Z3097 u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4050,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1192,(R (R Z2115 u73 73) u97 97),Z3319⟩,⟨⟨Z518,(R Z4131 u124 124),Z518,Z518⟩,(R Z1388 u95 95),Z2331,Z3618⟩,⟨Z778,Z1623,(R (R Z2641 u119 119) u123 123),Z3857⟩,⟨(R u82 Z997 82),Z1892,(R Z2908 u119 119),Z3957⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,Z1218,(R u98 Z2158 98),Z3432⟩,⟨⟨Z591,Z4148,Z591,Z591⟩,Z1413,Z2365,Z3686⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),Z2700,Z3900⟩,⟨Z1046,(R u98 Z1948 98),Z2971,Z3975⟩⟩,⟨⟨⟨Z334,Z4095,Z334,Z334⟩,Z1268,(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨⟨Z648,(R Z4165 u124 124),Z648,Z648⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),(R u67 Z1782 67),Z2753,(R Z3919 u76 76)⟩,⟨(R u18 Z1094 18),Z2019,(R u63 (R u59 Z3035 59) 63),(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z405,Z4115,Z405,Z405⟩,(R u82 Z1319 82),(R (R Z2275 u76 76) u124 124),Z3543⟩,⟨Z718,Z1527,(R (R Z2538 u81 81) u97 97),Z3809⟩,⟨(R u67 Z951 67),(R u98 Z1828 98),Z2802,(R Z3937 u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2052,(R (R Z3200 u61 61) u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4055,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1199,(R u34 Z2122 34),Z3327⟩,⟨⟨Z525,Z4136,Z525,Z525⟩,(R (R Z1392 u95 95) u123 123),Z2339,Z3633⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u82 Z1008 82),(R (R Z1904 u69 69) u97 97),(R u59 Z2927 59),Z3961⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4074,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1225,(R u59 Z2173 59),Z3445⟩,⟨⟨Z622,Z4152,Z622,Z622⟩,(R (R Z1446 u76 76) u124 124),Z2370,Z3706⟩,⟨Z806,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨Z1064,(R (R Z1982 u47 47) u55 55),Z2989,(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4103,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1288,Z2228,Z3498⟩,⟨(R (R Z666 u69 69) u73 73),Z1501,(R Z2461 u64 64),Z3764⟩,⟨(R u18 (R Z900 u2 2) 18),(R u67 Z1792 67),Z2767,(R Z3924 u76 76)⟩,⟨(R u82 Z1108 82),Z2028,(R u59 Z3073 59),Z4020⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4119,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3582⟩,⟨Z723,Z1533,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z961,(R u98 Z1840 98),Z2872,Z3943⟩,⟨(R (R Z1177 u95 95) u119 119),Z2063,(R u128 Z3216 128),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4043,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1182,Z2077,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u1 Z426 1),Z4124,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u59 Z1351 59),Z2320,Z3596⟩,⟨(R (R Z749 u31 31) u47 47),Z1540,(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨(R u18 Z972 18),Z1866,(R (R Z2884 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4060,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1211,(R u34 Z2135 34),Z3339⟩,⟨⟨Z557,Z4141,Z557,Z557⟩,Z1401,Z2356,Z3642⟩,⟨Z788,(R u128 Z1651 128),Z2666,Z3877⟩,⟨Z1023,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨Z310,Z4079,Z310,Z310⟩,Z1231,(R Z2192 u47 47),Z3462⟩,⟨⟨Z633,Z4157,Z633,Z633⟩,(R (R Z1471 u31 31) u61 61),Z2377,Z3738⟩,⟨Z817,(R Z1769 u3 3),Z2736,Z3912⟩,⟨(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63),Z3993⟩⟩,⟨⟨⟨Z378,Z4108,Z378,Z378⟩,(R u18 Z1299 18),Z2236,Z3524⟩,⟨Z694,Z1509,(R Z2483 u111 111),Z3774⟩,⟨(R u82 Z912 82),(R u34 Z1803 34),Z2782,(R Z3930 u76 76)⟩,⟨(R u82 Z1119 82),Z2042,(R u59 Z3081 59),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4047,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1189,Z2096,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z4128,(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,Z1369,(R (R Z2328 u111 111) u125 125),Z3615⟩,⟨(R (R Z775 u95 95) u111 111),Z1552,(R u59 Z2614 59),Z3854⟩,⟨(R u18 Z983 18),Z1880,(R u128 Z2903 128),Z3954⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4065,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1215,(R u98 Z2151 98),Z3412⟩,⟨⟨Z587,Z4145,Z587,Z587⟩,Z1410,Z2362,Z3680⟩,⟨Z792,(R u34 (R u1 Z1668 1) 34),Z2680,(R Z3895 u76 76)⟩,⟨Z1038,(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4088,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1259,(R (R Z2217 u111 111) u123 123),Z3467⟩,⟨⟨Z639,Z4162,Z639,Z639⟩,Z1481,Z2381,Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),(R u67 Z1779 67),(R (R Z2750 u119 119) u125 125),(R Z3916 u124 124)⟩,⟨(R u18 Z1088 18),Z2014,(R u63 (R u59 Z3029 59) 63),Z4005⟩⟩,⟨⟨⟨Z402,(R Z4112 u124 124),Z402,Z402⟩,(R u18 Z1308 18),Z2247,Z3539⟩,⟨Z705,Z1516,Z2513,Z3803⟩,⟨(R Z941 u3 3),(R u34 Z1813 34),Z2789,(R Z3934 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2046,Z3177,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4051,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1196,(R (R Z2116 u73 73) u97 97),Z3321⟩,⟨⟨Z519,Z4132,Z519,Z519⟩,(R (R Z1389 u95 95) u123 123),Z2332,Z3619⟩,⟨Z780,(R (R Z1628 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨(R u82 Z998 82),(R (R Z1900 u69 69) u97 97),Z2912,Z3958⟩⟩,⟨⟨⟨Z288,Z4070,Z288,Z288⟩,Z1222,(R u98 Z2160 98),Z3434⟩,⟨⟨Z618,(R Z4149 u124 124),Z618,Z618⟩,Z1418,Z2367,Z3688⟩,⟨Z796,(R u98 Z1735 98),Z2706,Z3901⟩,⟨Z1051,Z1955,Z2972,Z3976⟩⟩,⟨⟨⟨Z335,Z4097,Z335,Z335⟩,Z1274,(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨⟨Z654,Z4166,Z654,Z654⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3761⟩,⟨(R u18 Z887 18),Z1789,Z2755,(R Z3920 u76 76)⟩,⟨(R u18 Z1095 18),Z2020,(R u63 (R u59 Z3036 59) 63),Z4017⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1323 82),Z2276,Z3553⟩,⟨Z719,Z1528,(R (R Z2539 u81 81) u97 97),Z3813⟩,⟨Z952,(R u98 Z1836 98),Z2805,(R (R Z3938 u76 76) u124 124)⟩,⟨Z1156,Z2054,(R (R Z3201 u61 61) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨Z159,Z4056,Z159,Z159⟩,Z1200,(R u34 Z2125 34),Z3328⟩,⟨⟨Z531,Z4137,Z531,Z531⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3635⟩,⟨Z784,(R Z1632 u64 64),Z2647,Z3868⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),Z2946,Z3963⟩⟩,⟨⟨⟨Z300,Z4075,Z300,Z300⟩,Z1226,(R u59 Z2178 59),Z3452⟩,⟨⟨Z628,Z4153,Z628,Z628⟩,Z1447,Z2371,Z3716⟩,⟨Z807,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3906⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z1983 u47 47) u55 55),Z2997,Z3980⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4104,(R u67 Z345 67),(R u67 Z345 67)⟩,(R u18 Z1290 18),Z2229,Z3500⟩,⟨(R (R Z669 u69 69) u73 73),Z1502,(R u128 Z2473 128),Z3765⟩,⟨(R u82 Z906 82),Z1799,Z2768,(R Z3925 u76 76)⟩,⟨(R u82 Z1109 82),Z2031,(R u59 Z3074 59),Z4022⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4120,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3589⟩,⟨Z724,Z1534,(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u67 Z962 67),(R u98 Z1841 98),Z2878,Z3944⟩,⟨(R Z1178 u119 119),Z2064,(R u128 Z3217 128),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4044,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1184,Z2088,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u59 Z1356 59),(R (R Z2323 u111 111) u125 125),Z3602⟩,⟨Z751,Z1545,Z2594,Z3832⟩,⟨(R u18 Z974 18),Z1867,(R u128 Z2896 128),Z3950⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4061,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1212,(R u34 Z2137 34),Z3341⟩,⟨⟨(R u67 Z558 67),Z4142,(R u67 Z558 67),(R u67 Z558 67)⟩,Z1404,Z2357,Z3644⟩,⟨Z789,(R Z1653 u95 95),Z2670,Z3878⟩,⟨Z1025,(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨Z314,Z4081,Z314,Z314⟩,Z1234,Z2198,Z3463⟩,⟨⟨Z634,Z4158,Z634,Z634⟩,(R Z1472 u61 61),Z2378,Z3739⟩,⟨Z818,(R Z1770 u3 3),Z2745,Z3913⟩,⟨(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3023 59) 63),Z3995⟩⟩,⟨⟨⟨Z379,Z4109,Z379,Z379⟩,(R u18 Z1302 18),Z2240,Z3525⟩,⟨Z695,Z1510,Z2488,Z3799⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),Z2783,(R Z3931 u76 76)⟩,⟨(R u82 Z1121 82),Z2043,Z3085,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z4048 u124 124),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1190,Z2102,Z3317⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,Z1370,Z2329,Z3616⟩,⟨(R (R Z776 u95 95) u111 111),Z1606,Z2623,Z3855⟩,⟨(R u18 Z984 18),Z1881,Z2904,Z3955⟩⟩,⟨⟨⟨Z249,Z4067,Z249,Z249⟩,Z1216,(R u98 Z2154 98),Z3424⟩,⟨⟨Z588,Z4146,Z588,Z588⟩,Z1411,Z2363,Z3682⟩,⟨Z793,(R u34 (R u1 Z1669 1) 34),Z2683,Z3896⟩,⟨Z1039,(R u98 Z1942 98),Z2965,Z3973⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4091,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1262,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨⟨Z643,(R Z4163 u124 124),Z643,Z643⟩,Z1490,Z2435,Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,(R Z2751 u125 125),Z3917⟩,⟨(R u18 Z1089 18),Z2016,(R u63 (R u59 Z3030 59) 63),Z4009⟩⟩,⟨⟨⟨Z403,Z4113,Z403,Z403⟩,Z1311,Z2250,Z3540⟩,⟨Z706,Z1519,Z2525,Z3806⟩,⟨Z948,(R u98 Z1826 98),Z2800,(R Z3935 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2047,(R (R Z3198 u61 61) u64 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4053,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1197,Z2117,Z3323⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,(R (R Z1390 u95 95) u123 123),Z2333,Z3620⟩,⟨Z781,(R (R Z1629 u31 31) u64 64),(R Z2644 u123 123),Z3860⟩,⟨(R u82 Z1000 82),(R (R Z1901 u69 69) u97 97),(R u59 Z2914 59),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z293,Z4072,Z293,Z293⟩,Z1223,(R u98 Z2161 98),Z3437⟩,⟨⟨Z620,(R Z4150 u124 124),Z620,Z620⟩,Z1421,Z2368,Z3697⟩,⟨Z797,(R u98 Z1736 98),Z2707,Z3902⟩,⟨Z1053,Z1958,Z2977,Z3977⟩⟩,⟨⟨⟨Z336,(R Z4099 u124 124),Z336,Z336⟩,(R (R Z1282 u73 73) u81 81),Z2223,Z3495⟩,⟨⟨Z660,(R Z4167 u124 124),Z660,Z660⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3762⟩,⟨(R u18 Z891 18),(R u67 Z1790 67),Z2756,(R Z3922 u76 76)⟩,⟨(R u82 Z1103 82),Z2021,(R u63 (R u59 Z3037 59) 63),Z4018⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4117,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3560⟩,⟨Z720,Z1529,(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨(R u67 Z953 67),(R u98 Z1837 98),Z2859,(R Z3939 u76 76)⟩,⟨Z1158,Z2055,(R u128 Z3214 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4057,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1201,(R u34 Z2128 34),Z3333⟩,⟨⟨(R Z536 u3 3),Z4138,(R Z536 u3 3),(R Z536 u3 3)⟩,Z1394,Z2343,Z3637⟩,⟨Z785,(R u128 Z1645 128),Z2652,Z3873⟩,⟨(R u82 Z1010 82),(R u34 Z1916 34),Z2947,Z3964⟩⟩,⟨⟨⟨Z302,Z4076,Z302,Z302⟩,Z1227,(R u59 Z2180 59),Z3456⟩,⟨⟨Z630,Z4154,Z630,Z630⟩,Z1455,Z2374,Z3730⟩,⟨Z811,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),Z3907⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z1984 u47 47) u55 55),Z2998,Z3981⟩⟩,⟨⟨⟨Z346,Z4105,Z346,Z346⟩,(R u18 Z1293 18),Z2230,Z3505⟩,⟨(R (R Z670 u69 69) u73 73),Z1503,(R u128 Z2477 128),Z3767⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),Z2776,(R Z3926 u76 76)⟩,⟨(R u82 Z1113 82),Z2039,(R u59 Z3075 59),Z4023⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4121,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1341,(R (R Z2302 u47 47) u61 61),Z3591⟩,⟨Z735,Z1535,(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨(R u67 Z963 67),Z1850,(R (R Z2880 u55 55) u64 64),Z3945⟩,⟨(R (R Z1179 u95 95) u119 119),Z2065,(R Z3228 u125 125),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4045,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1186,Z2091,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,(R u59 Z1357 59),(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨(R (R Z773 u95 95) u111 111),Z1546,(R u59 Z2602 59),Z3848⟩,⟨(R u18 Z981 18),Z1868,(R u128 Z2900 128),Z3951⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4063 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1213,(R u98 Z2145 98),Z3351⟩,⟨⟨(R (R Z561 u73 73) u76 76),Z4143,(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,Z1406,Z2359,Z3651⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),Z2671,Z3879⟩,⟨Z1027,(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨Z315,Z4083,Z315,Z315⟩,Z1235,Z2200,Z3464⟩,⟨⟨Z637,(R Z4160 u124 124),Z637,Z637⟩,(R (R Z1473 u31 31) u61 61),Z2379,Z3741⟩,⟨(R Z828 u76 76),Z1777,(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨(R u18 Z1083 18),Z2011,(R u63 (R u59 Z3024 59) 63),Z3997⟩⟩,⟨⟨⟨Z400,Z4110,Z400,Z400⟩,(R u18 Z1303 18),Z2241,Z3536⟩,⟨Z700,Z1513,Z2511,Z3800⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1811 34),Z2787,(R Z3932 u76 76)⟩,⟨Z1129,Z2044,Z3091,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4049,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1191,(R (R Z2112 u73 73) u97 97),Z3318⟩,⟨⟨Z513,Z4130,Z513,Z513⟩,Z1381,Z2330,Z3617⟩,⟨Z777,Z1617,Z2636,Z3856⟩,⟨(R u18 Z985 18),Z1886,(R u128 Z2905 128),Z3956⟩⟩,⟨⟨⟨Z261,Z4068,Z261,Z261⟩,Z1217,(R u98 Z2157 98),Z3427⟩,⟨⟨Z590,Z4147,Z590,Z590⟩,Z1412,Z2364,Z3684⟩,⟨Z794,(R u34 Z1720 34),(R Z2699 u124 124),Z3897⟩,⟨Z1043,(R u98 Z1943 98),Z2966,Z3974⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4093,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1265,(R Z2220 u123 123),Z3489⟩,⟨⟨Z647,Z4164,Z647,Z647⟩,(R (R Z1495 u95 95) u125 125),Z2446,Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1781 67),(R (R Z2752 u119 119) u125 125),(R Z3918 u76 76)⟩,⟨(R u18 Z1093 18),Z2017,(R u63 (R u59 Z3031 59) 63),Z4011⟩⟩,⟨⟨⟨Z404,Z4114,Z404,Z404⟩,(R u82 Z1316 82),Z2254,Z3542⟩,⟨Z713,Z1525,(R (R Z2537 u81 81) u97 97),Z3808⟩,⟨Z950,(R u98 Z1827 98),Z2801,(R Z3936 u76 76)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2051,(R (R Z3199 u61 61) u64 64),(R Z4032 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4054,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1198,(R u34 Z2119 34),Z3325⟩,⟨⟨Z524,Z4135,Z524,Z524⟩,(R Z1391 u123 123),Z2335,Z3632⟩,⟨Z782,(R (R Z1630 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u82 Z1007 82),(R (R Z1903 u69 69) u97 97),Z2922,Z3960⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4073,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1224,Z2170,Z3439⟩,⟨⟨Z621,Z4151,Z621,Z621⟩,Z1425,Z2369,Z3703⟩,⟨Z805,(R u98 Z1737 98),Z2710,Z3903⟩,⟨Z1058,(R (R Z1979 u47 47) u55 55),Z2978,Z3978⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4101,(R u67 Z343 67),(R u67 Z343 67)⟩,(R (R Z1286 u73 73) u81 81),Z2224,Z3496⟩,⟨(R (R Z665 u69 69) u73 73),Z1500,(R (R Z2460 u47 47) u64 64),Z3763⟩,⟨(R u18 Z894 18),(R u67 Z1791 67),Z2762,(R Z3923 u76 76)⟩,⟨(R u82 Z1107 82),Z2025,(R u59 Z3042 59),Z4019⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4118,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1329 82),(R Z2298 u47 47),Z3568⟩,⟨Z721,Z1532,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u67 Z960 67),(R u98 Z1839 98),Z2871,Z3940⟩,⟨(R Z1176 u95 95),Z2058,(R u128 Z3215 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4058,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1202,(R u34 Z2131 34),Z3335⟩,⟨⟨(R u67 Z555 67),(R Z4139 u124 124),(R u67 Z555 67),(R u67 Z555 67)⟩,Z1395,Z2345,Z3639⟩,⟨Z786,(R u128 Z1647 128),Z2664,Z3874⟩,⟨(R u82 Z1011 82),(R u34 Z1917 34),Z2948,Z3965⟩⟩,⟨⟨⟨Z308,(R Z4077 u124 124),Z308,Z308⟩,Z1228,(R u59 Z2186 59),Z3458⟩,⟨⟨Z631,Z4155,Z631,Z631⟩,(R (R Z1469 u31 31) u61 61),Z2375,Z3733⟩,⟨Z812,Z1746,(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2005 u111 111) u119 119),Z3001,Z3983⟩⟩,⟨⟨⟨Z353,Z4106,Z353,Z353⟩,(R u18 Z1296 18),Z2233,Z3506⟩,⟨Z671,Z1504,(R u128 Z2478 128),Z3769⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),Z2778,(R Z3928 u76 76)⟩,⟨(R u82 Z1114 82),Z2040,(R u59 Z3079 59),Z4024⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z4122 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u59 Z1345 59),Z2309,Z3594⟩,⟨(R (R Z747 u31 31) u47 47),Z1536,(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z970,Z1852,(R (R Z2881 u55 55) u64 64),Z3946⟩,⟨(R (R Z1180 u95 95) u119 119),Z2070,(R u128 (R u127 Z3292 127) 128),Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
