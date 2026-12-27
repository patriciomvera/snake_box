import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2521993 : Store4 := (node (node (node (node (node (lf 155655) (lf 132504104607913) (lf 1008927827197329564) (lf 105565599039546)) (node (lf 7600842271574581174406) (lf 106115557138589) (lf 16443662547) (lf 7600842271574581174406)) (node (lf 102815008776339) (lf 1695823) (lf 3408159) (lf 102815008776339)) (node (lf 12416524455) (lf 16443416787) (lf 3375473) (lf 12416524455))) (node (node (lf 11208417415) (lf 7852236853) (lf 128108608643271) (lf 136354072559706)) (node (lf 10134659219) (lf 1745101) (lf 843863) (lf 10134659219)) (node (lf 157232243359758) (lf 62127843434513) (lf 3162419) (lf 157232243359758)) (node (lf 3288703019) (lf 118211594469526) (lf 3391869) (lf 3288703019))) (node (node (lf 9887797121271134789642) (lf 66524816023577) (lf 136905372803241) (lf 9887797121271134789642)) (node (lf 47830836387863) (lf 5973352521) (lf 136904768684216) (lf 47830836387863)) (node (lf 12953297049) (lf 123709085556881) (lf 3178821) (lf 12953297049)) (node (lf 1360112928808026126) (lf 119311441666201) (lf 136349106503696) (lf 1360112928808026126))) (node (node (lf 96216999387275) (lf 12685107371) (lf 1657386792527921200) (lf 96216999387275)) (node (lf 32437673631771) (lf 113813212455051) (lf 3326211) (lf 32437673631771)) (node (lf 1482925) (lf 133605361361107) (lf 3490139) (lf 1482925)) (node (lf 62126769446959) (lf 53332555817045) (lf 123155906297886) (lf 62126769446959)))) (node (node (node (lf 1204363) (lf 8855301943827363070096) (lf 193520556802136) (lf 113262583201856)) (node (lf 10035389090457605750792) (lf 851282596235411612) (lf 8121131123) (lf 10035389090457605750792)) (node (lf 120409073868939) (lf 1504245711217672206) (lf 3178789) (lf 120409073868939)) (node (lf 15637881001) (lf 14832803989) (lf 3506545) (lf 15637881001))) (node (node (lf 5033271307) (lf 12148170901) (lf 127558852821190) (lf 5033271307)) (node (lf 14161207443) (lf 118211393167559) (lf 8121131097) (lf 14161207443)) (node (lf 10671546511) (lf 53331750363153) (lf 3211577) (lf 10671546511)) (node (lf 11879686315) (lf 53332287332377) (lf 3383707) (lf 11879686315))) (node (node (lf 17043571204107) (lf 136902151184553) (lf 7315480619) (lf 17043571204107)) (node (lf 87421443301511) (lf 14564270279) (lf 16242131130) (lf 87421443301511)) (node (lf 15101075613) (lf 132505178546321) (lf 3211591) (lf 15101075613)) (node (lf 96218744414351) (lf 136904298930329) (lf 86871887822876) (lf 96218744414351))) (node (node (lf 113811198713999) (lf 35738222026805) (lf 132506789224625) (lf 113811198713999)) (node (lf 32437539397643) (lf 119860459298954) (lf 3547567) (lf 32437539397643)) (node (lf 1324114368224616454) (lf 1089990970954121427) (lf 3408225) (lf 1324114368224616454)) (node (lf 35737416572945) (lf 6241869853) (lf 123156980039726) (lf 35737416572945)))) (node (node (node (lf 2617368583) (lf 102266662445202) (lf 15101305049) (lf 119860592590926)) (node (lf 14027202705) (lf 175926223011888) (lf 136905641074869) (lf 14027202705)) (node (lf 8043618172539877081226) (lf 114363102478478) (lf 3326245) (lf 8043618172539877081226)) (node (lf 3959775243) (lf 5839151127) (lf 3162487) (lf 3959775243))) (node (node (lf 11476770955) (lf 16443187381) (lf 1908841) (lf 11476770955)) (node (lf 1220629) (lf 118211393151111) (lf 8120901689) (lf 1220629)) (node (lf 12953313437) (lf 114912858316945) (lf 3522875) (lf 12953313437)) (node (lf 12685025453) (lf 103972048106303450790821912) (lf 95667175669776) (lf 12685025453))) (node (node (lf 43432789811215) (lf 1116998273120764056) (lf 925805) (lf 43432789811215)) (node (lf 118208171532423) (lf 15638143177) (lf 208914457788476) (lf 118208171532423)) (node (lf 15101075601) (lf 8855446076609772716176) (lf 3457359) (lf 15101075601)) (node (lf 96768768655502) (lf 1558296054712647754) (lf 113260167282716) (lf 96768768655502))) (node (node (lf 96217938911367) (lf 4094124085) (lf 132506722107568) (lf 96217938911367)) (node (lf 85231410240267290920763402) (lf 14027432139) (lf 3522833) (lf 85231410240267290920763402)) (node (lf 126455112851590) (lf 5973385299) (lf 3539297) (lf 126455112851590)) (node (lf 97318524526737) (lf 123709890978005) (lf 1687630) (lf 97318524526737)))) (node (node (node (lf 9597689991) (lf 4094074931) (lf 1884387) (lf 133055269191766)) (node (lf 5570224147) (lf 106115490054320) (lf 991335) (lf 5570224147)) (node (lf 10478164998020038606860) (lf 53331750412365) (lf 3408175) (lf 10478164998020038606860)) (node (lf 102816082649227) (lf 118211661586583) (lf 3375481) (lf 102816082649227))) (node (node (lf 11476885643) (lf 1515577) (lf 132506789404841) (lf 11476885643)) (node (lf 954862087250813074) (lf 1035941177416278150) (lf 136904835801273) (lf 954862087250813074)) (node (lf 12953313425) (lf 132506252353743) (lf 3473729) (lf 12953313425)) (node (lf 1433647) (lf 123709622509769) (lf 113259361976336) (lf 1433647))) (node (node (lf 25840603750407) (lf 1414163272303001642) (lf 16108069036) (lf 25840603750407)) (node (lf 1253401) (lf 6107553867) (lf 3195139) (lf 1253401)) (node (lf 434217) (lf 12470512451469814947858) (lf 3211609) (lf 434217)) (node (lf 26941189365777) (lf 121510733439179) (lf 102265185058846) (lf 26941189365777))) (node (node (lf 6420178585566483398790) (lf 106115557187765) (lf 7852679219) (lf 6420178585566483398790)) (node (lf 102814874558611) (lf 14832771277) (lf 3391773) (lf 102814874558611)) (node (lf 7046766631) (lf 7852499029) (lf 3342697) (lf 7046766631)) (node (lf 106114751783057) (lf 121510733389981) (lf 1884262) (lf 106114751783057))))) (node (node (node (node (lf 141838208024582) (lf 132504104607889) (lf 1008927827197264028) (lf 113262180548666)) (node (lf 26939175854093) (lf 106115557073053) (lf 16309313747) (lf 26939175854093)) (node (lf 102815008776331) (lf 1504246261309063238) (lf 3473695) (lf 102815008776331)) (node (lf 15637749927) (lf 14832836821) (lf 3408241) (lf 15637749927))) (node (node (lf 13355901063) (lf 93091568025198314593337364) (lf 128108608643239) (lf 131956428636256)) (node (lf 14161191059) (lf 14228750536) (lf 1684412238985478230) (lf 14161191059)) (node (lf 157232243326990) (lf 62128917192781) (lf 3309875) (lf 157232243326990)) (node (lf 4094009387) (lf 1777753) (lf 3416479) (lf 4094009387))) (node (node (lf 112710479126669) (lf 11511308765289616048152) (lf 1080992019110232232) (lf 112710479126669)) (node (lf 47830836371475) (lf 7047159881) (lf 1990875) (lf 47830836371475)) (node (lf 15100780697) (lf 132505178579089) (lf 3195205) (lf 15100780697)) (node (lf 97318524510375) (lf 136903762043033) (lf 1245208) (lf 97318524510375))) (node (node (lf 113809185431691) (lf 12550758555) (lf 1657386792527724592) (lf 113809185431691)) (node (lf 50029859676187) (lf 120410416439435) (lf 3350935) (lf 50029859676187)) (node (lf 12081004712) (lf 133605361377491) (lf 3539291) (lf 12081004712)) (node (lf 62125695688721) (lf 53332555817037) (lf 131951999451166) (lf 62125695688721)))) (node (node (node (lf 9799024774) (lf 1466419) (lf 193520556802128) (lf 119859653066816)) (node (lf 9731956873) (lf 1441187618913452080) (lf 13724918087124272185396) (lf 9731956873)) (node (lf 8043618172539944263826) (lf 114912858267791) (lf 3195173) (lf 8043618172539944263826)) (node (lf 1400875) (lf 1761367) (lf 3539313) (lf 1400875))) (node (node (lf 1812062219) (lf 16443154611) (lf 127558852821158) (lf 1812062219)) (node (lf 14161240211) (lf 127007486189767) (lf 8121131065) (lf 14161240211)) (node (lf 87421510402190) (lf 62128917192721) (lf 3359035) (lf 87421510402190)) (node (lf 12684992683) (lf 66526963769417) (lf 83572547584016) (lf 12684992683))) (node (node (lf 17043571204103) (lf 136902151184537) (lf 199018853187658) (lf 17043571204103)) (node (lf 118208171548823) (lf 15638012103) (lf 208914994790492) (lf 118208171548823)) (node (lf 12953264273) (lf 132506252353681) (lf 3342663) (lf 12953264273)) (node (lf 96768768688294) (lf 8265118743802991411352) (lf 1277980) (lf 96768768688294))) (node (node (lf 96217938911371) (lf 35738222026797) (lf 132506990739664) (lf 96217938911371)) (node (lf 50031738724379) (lf 1679437) (lf 3195149) (lf 50031738724379)) (node (lf 127005338443943) (lf 981902380739747986) (lf 3473761) (lf 127005338443943)) (node (lf 62126769446953) (lf 6510321749) (lf 131953073193006) (lf 62126769446953)))) (node (node (node (lf 4764852231) (lf 133052988022930) (lf 15101305041) (lf 123159127523406)) (node (lf 1543675923) (lf 175926222979120) (lf 134706416484532) (lf 1543675923)) (node (lf 1286173) (lf 114363102445710) (lf 3211559) (lf 1286173)) (node (lf 102816082665643) (lf 119311441748167) (lf 3211639) (lf 102816082665643))) (node (node (lf 10403045515) (lf 16443220149) (lf 13282196222757367775272) (lf 10403045515)) (node (lf 15944596496403) (lf 127007486173319) (lf 66527500640313) (lf 15944596496403)) (node (lf 15100797085) (lf 123709085573321) (lf 3350935) (lf 15100797085)) (node (lf 11879686285) (lf 123709622509781) (lf 1179664) (lf 11879686285))) (node (node (lf 43433863553039) (lf 1116998273120665752) (lf 892973) (lf 43433863553039)) (node (lf 711652314142883974) (lf 8560262142083443769480) (lf 1711431637323710524) (lf 711652314142883974)) (node (lf 864778000343957648) (lf 1728595) (lf 3539279) (lf 864778000343957648)) (node (lf 96218677297294) (lf 1558296054712647706) (lf 119857237147676) (lf 96218677297294))) (node (node (lf 113810124955783) (lf 4094124061) (lf 1990771) (lf 113810124955783)) (node (lf 87421711769747) (lf 14832738507) (lf 3211543) (lf 87421711769747)) (node (lf 126455515504774) (lf 7852433491) (lf 3195235) (lf 126455515504774)) (node (lf 132503030849709) (lf 123709890977997) (lf 1753174) (lf 132503030849709)))) (node (node (node (lf 10134610055) (lf 7852171315) (lf 1982691) (lf 136353804124246)) (node (lf 3422773267) (lf 178126521466952) (lf 991319) (lf 3422773267)) (node (lf 8117414155484147122316) (lf 53331750412361) (lf 3457327) (lf 8117414155484147122316)) (node (lf 102266259734699) (lf 118761685926086) (lf 3187075) (lf 102266259734699))) (node (node (lf 13624500363) (lf 35737953542169) (lf 136904835915977) (lf 13624500363)) (node (lf 1237015) (lf 1035945575462789254) (lf 136905574121688) (lf 1237015)) (node (lf 15100797073) (lf 123709085573265) (lf 3506497) (lf 15100797073)) (node (lf 1360113478899417126) (lf 136904298930391) (lf 119856431841296) (lf 1360113478899417126))) (node (node (lf 43432789794823) (lf 1414163272303001626) (lf 15906472108) (lf 43432789794823)) (node (lf 12416393367) (lf 6107521035) (lf 3227907) (lf 12416393367)) (node (lf 160532187676712) (lf 120410953392339) (lf 3359067) (lf 160532187676712)) (node (lf 35737416622121) (lf 14698569931) (lf 105563719991326) (lf 35737416622121))) (node (node (lf 7600770206283894702214) (lf 106115557187757) (lf 64329148424243) (lf 7600770206283894702214)) (node (lf 120407060603027) (lf 15906513101) (lf 3490077) (lf 120407060603027)) (node (lf 3825606697) (lf 7852433429) (lf 3359083) (lf 3825606697)) (node (lf 132504104607919) (lf 123709890928797) (lf 1966192) (lf 132504104607919))))) (node (node (node (node (lf 1138823) (lf 7084346957107568115856) (lf 995415378645057692) (lf 119859250413626)) (node (lf 44533509398541) (lf 864795044787683484) (lf 1099011914909499570) (lf 44533509398541)) (node (lf 120409073901723) (lf 1504246261309063182) (lf 3490079) (lf 120409073901723)) (node (lf 12416589993) (lf 16443449557) (lf 3457393) (lf 12416589993))) (node (node (lf 13356032135) (lf 12416622771) (lf 128108608413863) (lf 136355683172466)) (node (lf 10403111059) (lf 1630279) (lf 2039929) (lf 10403111059)) (node (lf 10671579287) (lf 53331750395921) (lf 3326259) (lf 10671579287)) (node (lf 4094042157) (lf 53332287348761) (lf 3506557) (lf 4094042157))) (node (node (lf 918828892453732493) (lf 136902151184565) (lf 1117020816129196200) (lf 918828892453732493)) (node (lf 10256777027746147745798) (lf 7047028745) (lf 1990843) (lf 10256777027746147745798)) (node (lf 12953297041) (lf 132506252353737) (lf 3293509) (lf 12953297041)) (node (lf 97318524510351) (lf 136904298930389) (lf 113259898847256) (lf 97318524510351))) (node (node (lf 113809185431687) (lf 846779546229620890) (lf 1657386792259289136) (lf 113809185431687)) (node (lf 32437539397651) (lf 119860593524939) (lf 3482023) (lf 32437539397651)) (node (lf 56628003282983) (lf 120410953375891) (lf 3318163) (lf 56628003282983)) (node (lf 35737416605713) (lf 6510321755) (lf 1425454) (lf 35737416605713)))) (node (node (node (lf 1105927) (lf 1378164161628233746) (lf 193520556769360) (lf 123158187999296)) (node (lf 11879456911) (lf 1441187618913452080) (lf 136905641320661) (lf 11879456911)) (node (lf 8043618172539944263818) (lf 114363102478534) (lf 3260709) (lf 8043618172539944263818)) (node (lf 3959791659) (lf 5973401683) (lf 3309941) (lf 3959791659))) (node (node (lf 2885902347) (lf 12685090997) (lf 127558852591782) (lf 2885902347)) (node (lf 14161436819) (lf 127008023060679) (lf 8121032793) (lf 14161436819)) (node (lf 10671595673) (lf 123709085573325) (lf 3391803) (lf 10671595673)) (node (lf 11611234445) (lf 53332287234073) (lf 85771570872336) (lf 11611234445))) (node (node (lf 43431850270727) (lf 136901614182553) (lf 199018852991018) (lf 43431850270727)) (node (lf 118207768879239) (lf 14564335817) (lf 208914994790460) (lf 118207768879239)) (node (lf 15100747921) (lf 8265082710607389065360) (lf 3162443) (lf 15100747921)) (node (lf 792729753094504590) (lf 9150593986187708924056) (lf 102265050841116) (lf 792729753094504590))) (node (node (lf 113810124955787) (lf 35738222026781) (lf 132506990739632) (lf 113810124955787)) (node (lf 50029859659787) (lf 6241755211) (lf 3244303) (lf 50029859659787)) (node (lf 127005338427527) (lf 1089990970819895442) (lf 3490145) (lf 127005338427527)) (node (lf 62126769446929) (lf 6510321741) (lf 1523770) (lf 62126769446929)))) (node (node (node (lf 2617434119) (lf 1482805) (lf 123709823844560) (lf 131955220676686)) (node (lf 1812127763) (lf 1441187618913452080) (lf 136355885252788) (lf 1812127763)) (node (lf 10478020865789331144716) (lf 113813011087502) (lf 3309863) (lf 10478020865789331144716)) (node (lf 96218878664843) (lf 119311441748119) (lf 3252619) (lf 96218878664843))) (node (node (lf 11476787339) (lf 16443154581) (lf 136905372803303) (lf 11476787339)) (node (lf 99516339626131) (lf 127008023044231) (lf 13872496542763149099064) (lf 99516339626131)) (node (lf 12953313433) (lf 132505178595529) (lf 3375425) (lf 12953313433)) (node (lf 15906250925) (lf 136903762043093) (lf 102264245534736) (lf 15906250925))) (node (node (lf 25840603750411) (lf 1531963) (lf 7584194637) (lf 25840603750411)) (node (lf 963853893275631750) (lf 1663051) (lf 3162371) (lf 963853893275631750)) (node (lf 1008893188419813520) (lf 63228026216531) (lf 3162451) (lf 1008893188419813520)) (node (lf 1450033) (lf 1558296054712582170) (lf 123155772080156) (lf 1450033))) (node (node (lf 113811198697607) (lf 4362575925) (lf 7852679267) (lf 113811198697607)) (node (lf 87421711769739) (lf 15906480331) (lf 3244315) (lf 87421711769739)) (node (lf 3288670247) (lf 6241853525) (lf 3211625) (lf 3288670247)) (node (lf 106114751783081) (lf 123709890977949) (lf 1785946) (lf 106114751783081)))) (node (node (node (lf 11208351879) (lf 4094107701) (lf 1892455) (lf 123159932829786)) (node (lf 5570256915) (lf 1679561) (lf 942183) (lf 5570256915)) (node (lf 1302559) (lf 62128917192783) (lf 3506479) (lf 1302559)) (node (lf 95669055742090) (lf 118761685926038) (lf 3219847) (lf 95669055742090))) (node (node (lf 7453250302387237781643) (lf 66524816023605) (lf 136904835915945) (lf 7453250302387237781643)) (node (lf 17044108140563) (lf 5973286983) (lf 136905574121656) (lf 17044108140563)) (node (lf 15101075615) (lf 132505178595473) (lf 3522881) (lf 15101075615)) (node (lf 1360113478899417102) (lf 123709622509721) (lf 123154966773776) (lf 1360113478899417102))) (node (node (lf 43433863667727) (lf 1414163272302936090) (lf 1974385) (lf 43433863667727)) (node (lf 12416393353) (lf 12175256455500821782538) (lf 3285391) (lf 12416393353)) (node (lf 1417385) (lf 133605092925651) (lf 3391835) (lf 1417385)) (node (lf 26941189333009) (lf 990912328639266970) (lf 113260301500446) (lf 26941189333009))) (node (node (lf 7600842263877932630150) (lf 103916399665309) (lf 7718199347) (lf 7600842263877932630150)) (node (lf 102814874558603) (lf 15906611405) (lf 3522845) (lf 102814874558603)) (node (lf 7046897705) (lf 14564368595) (lf 3457387) (lf 7046897705)) (node (lf 132503030849681) (lf 123709890863261) (lf 1982578) (lf 132503030849681))))) (node (node (node (node (lf 1204359) (lf 8855234388183685070992) (lf 1843297) (lf 131953878499386)) (node (lf 10035389090457605750796) (lf 864795044787617948) (lf 2007157) (lf 10035389090457605750796)) (node (lf 120409073868947) (lf 1504246261309030414) (lf 3522847) (lf 120409073868947)) (node (lf 15637815465) (lf 16443482325) (lf 3482023) (lf 15637815465))) (node (node (lf 756688309946753158) (lf 12685058227) (lf 127008828350631) (lf 756688309946753158)) (node (lf 12013723795) (lf 12027736550504451858438) (lf 8121131113) (lf 12013723795)) (node (lf 10671579279) (lf 62128917192777) (lf 3473717) (lf 10671579279)) (node (lf 7315234829) (lf 66526963769429) (lf 3539325) (lf 7315234829))) (node (node (lf 1171471) (lf 136901614280857) (lf 1117024664621220008) (lf 1171471)) (node (lf 118207768879251) (lf 14027399367) (lf 1794235) (lf 118207768879251)) (node (lf 15100780689) (lf 123709085524113) (lf 3342661) (lf 15100780689)) (node (lf 97318524477583) (lf 136904298930377) (lf 119856968712216) (lf 97318524477583))) (node (node (lf 96217938927759) (lf 1548349) (lf 132507057856689) (lf 96217938927759)) (node (lf 50029725442067) (lf 113263389532298) (lf 3514795) (lf 50029725442067)) (node (lf 56628003266567) (lf 133605092909203) (lf 3375457) (lf 56628003266567)) (node (lf 62126769446957) (lf 53332555816989) (lf 105564793733166) (lf 62126769446957)))) (node (node (node (lf 1543626759) (lf 102816485367955) (lf 1585320401323098192) (lf 131954281152576)) (node (lf 14026940559) (lf 175926223011896) (lf 136905641320629) (lf 14026940559)) (node (lf 8043618171440365453450) (lf 936862535504150670) (lf 3309861) (lf 8043618171440365453450)) (node (lf 3959808043) (lf 5973401623) (lf 3342709) (lf 3959808043))) (node (node (lf 5033385995) (lf 12416622741) (lf 127008761233574) (lf 5033385995)) (node (lf 7748434236364146507923) (lf 127008023109831) (lf 8121032761) (lf 7748434236364146507923)) (node (lf 10671595665) (lf 132505178595533) (lf 3506491) (lf 10671595665)) (node (lf 15906218155) (lf 66526963769369) (lf 86871082516496) (lf 15906218155))) (node (node (lf 25840603766799) (lf 864792845361676440) (lf 1941613) (lf 25840603766799)) (node (lf 118208171532435) (lf 15638077641) (lf 208914994659388) (lf 118208171532435)) (node (lf 15101075609) (lf 8855378520966094717072) (lf 3359055) (lf 15101075609)) (node (lf 96768768688270) (lf 1794139) (lf 105563585773596) (lf 96768768688270))) (node (node (lf 113811198697611) (lf 4362575931) (lf 132506990543024) (lf 113811198697611)) (node (lf 50031738740763) (lf 7315529805) (lf 3457297) (lf 50031738740763)) (node (lf 95668787273862) (lf 1089990970954113170) (lf 3514795) (lf 95668787273862)) (node (lf 106114751783085) (lf 6510321693) (lf 1572928) (lf 106114751783085)))) (node (node (node (lf 4764917767) (lf 3825639475) (lf 194621209362531) (lf 136353267253326)) (node (lf 3422740499) (lf 12953526449) (lf 991347) (lf 3422740499)) (node (lf 10478164998020038606868) (lf 1712209) (lf 3359023) (lf 10478164998020038606868)) (node (lf 102815948431499) (lf 119311441649815) (lf 3342711) (lf 102815948431499))) (node (node (lf 13624270987) (lf 9002857885867424759956) (lf 132506789404873) (lf 13624270987)) (node (lf 954848893111279762) (lf 963883583378350214) (lf 136905641238745) (lf 954848893111279762)) (node (lf 15100797081) (lf 114912858284177) (lf 3408193) (lf 15100797081)) (node (lf 15906349229) (lf 119311441764505) (lf 105562780467216) (lf 15906349229))) (node (node (lf 43432789794827) (lf 33539064422427) (lf 7584194605) (lf 43432789794827)) (node (lf 963857191810515078) (lf 6107537483) (lf 3187075) (lf 963857191810515078)) (node (lf 1008911880251703440) (lf 63228026183699) (lf 3277139) (lf 1008911880251703440)) (node (lf 35737416622125) (lf 1558295504352788506) (lf 1294366) (lf 35737416622125))) (node (node (lf 113811198828687) (lf 4362575901) (lf 7852679251) (lf 113811198828687)) (node (lf 120407194837147) (lf 13758980237) (lf 3375389) (lf 120407194837147)) (node (lf 3825541159) (lf 7852466261) (lf 3309929) (lf 3825541159)) (node (lf 132503030849705) (lf 121510733455517) (lf 1835104) (lf 132503030849705)))) (node (node (node (lf 13355835527) (lf 7852204085) (lf 7047274535) (lf 131956025983066)) (node (lf 5570453523) (lf 1745097) (lf 942167) (lf 5570453523)) (node (lf 157232243359766) (lf 53331750412305) (lf 3522863) (lf 157232243359766)) (node (lf 102266125508746) (lf 118761685827734) (lf 3375485) (lf 102266125508746))) (node (node (lf 1155085) (lf 35737953443865) (lf 136905372803273) (lf 1155085)) (node (lf 17044108140551) (lf 7047028807) (lf 136905573990584) (lf 17044108140551)) (node (lf 10537345169) (lf 132506252353741) (lf 3547567) (lf 10537345169)) (node (lf 1360113478899384334) (lf 136903762043081) (lf 131951059927056) (lf 1360113478899384334))) (node (node (lf 81605370723237347941498886) (lf 1414162721943142426) (lf 1657386792527921232) (lf 81605370723237347941498886)) (node (lf 1269787) (lf 120410416455883) (lf 3293443) (lf 1269787)) (node (lf 1482921) (lf 118211795902611) (lf 3473755) (lf 1482921)) (node (lf 35737416622097) (lf 1810525) (lf 119857371365406) (lf 35737416622097))) (node (node (lf 7600842271574581174410) (lf 103916399599773) (lf 16443662563) (lf 7600842271574581174410)) (node (lf 120407060603019) (lf 14832738445) (lf 3359007) (lf 120407060603019)) (node (lf 11879653543) (lf 14832804051) (lf 3506539) (lf 11879653543)) (node (lf 132504104607917) (lf 1008927827197329612) (lf 2031736) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a62de81e30bd1 0x179e0f181ed0bcd 0x179c2d881e10b6d 0x16de18e83028b63) (w 0xc422f3c2cd0545 0x13fa313c315058e 0x18a629a84ff8b52 0xa42315c5a90a69)) (q (w 0x13a429e462d8c52 0xa4c273853a8a7b 0xf04151462f8a0a 0x18c62d485168783) (w 0x159a319c01b0015 0x16a4295463589fe 0x18de00e816e8a57 0x111a28bc62b0a2d))) (q (q (w 0x6c189462b8306 0x18ee17885e68c73 0xcdc151463d8626 0xb8415143378662) (w 0x141e27485068c7f 0x140a320c1e10525 0x1032321c51b0b0e 0x3bc09046458656)) (q (w 0x192624d85fe8c8f 0x18f418a464b8be6 0x126624c85f88c7b 0x63c0de464d8bfe) (w 0x103425984648c9f 0x14d42b385810526 0x14862cd85208967 0x19460ad820d0a12)))) (q (q (q (w 0x194e16584250889 0x125232ac26f0519 0x89410846578462 0x196e29585348cb3) (w 0x137626e850d02b5 0x2a286c37d0c75 0x168c2b4463b8332 0x1dc2f8465d8b42)) (q (w 0x15bc2b6465f8bca 0x102c331c53b0cc3 0x15462c385508ccb 0x14da333c6350815) (w 0xa44334c5a10b46 0x3ec07f800a8cd7 0x3e407e800a81ff 0x3f62d4855a81f3))) (q (q (w 0x139c297455b8ace 0x19be2d1852c8cdb 0x19b42b046718a02 0x19ce07e859e8cdb) (w 0x3ce07980f50015 0x144414d84e30a8d 0x19d6157830c81eb 0x146a1e0c3b70781)) (q (w 0x14e40df851b89ca 0x434004810a8cef 0x43619682a28217 0x73a28fc4e90a3d) (w 0xf243254679832a 0x16862d185a08cf7 0x12fa273c4e70a09 0x7bc0b145058786))))) (q (q (q (q (w 0x19fe03b81ce8cfb 0xa6a340c1030015 0xef433d46838a82 0x56c27185108cf7) (w 0x14460fa867c89c7 0x2a285c50b02b5 0xa4233ec1030202 0x1ac09546858cc6)) (q (w 0x4aa081c1030d0f 0x7ec14c468980ee 0x19de33b82908d17 0x159c2a7c5a90a9d) (w 0x1a3e2d1855c8d1b 0x1e2348c5510a05 0x1e6189830d006e 0xbcc1f9810b0079))) (q (q (w 0x1a4e31781228217 0x111234ac199039d 0x1a5e237846d059e 0x1a6616682d108e1) (w 0xc5416682f106a1 0x13942c2469b8626 0x17541f4861c8d3b 0xa7c15083508bab)) (q (w 0x15ee2d4857a8d3f 0x9722d4c2b30625 0x942350c273031e 0xba2128c25302be) (w 0xbec22d425385e2 0x624351c47108da 0xbec22284708d4b 0x1a5e34b845b053a)))) (q (q (q (w 0xa3a353c1850409 0x33c00546a98cd2 0x1352356c0d10d57 0x56c00185090b36) (w 0x1ac60ea846e8d5f 0xa42359c18f0381 0xa35ac1bd0a2e 0x35226ac4d709aa)) (q (w 0xc4a26bc0050012 0x6a40cf46b78046 0x14b42d185188d73 0x74c35c81d08a33) (w 0x196e32d825c8a5b 0x57c10082890531 0xcd4151428982ba 0x13a627485308d73))) (q (q (w 0x174a298c44f09a1 0x14ac2cf46bb84e6 0x139627285388d7b 0x161235fc18b03a5) (w 0x161c2be44e589ca 0x6ac0d881ce8b0b 0x1b0e0bf81ce8d83 0x1552362c2270421)) (q (w 0x15322aac5410b36 0xa6c16e85410b36 0x150619c841485bb 0x7842f581df0b7d) (w 0x1144268454d8372 0xee4154839e8bd7 0x1b2622884628d8f 0xa8a365c2af0629)))))) (q (q (q (q (q (w 0x1dc18843f387e6 0x1b3e154830c8d9b 0x1112368c1610411 0x1116235846f030e) (w 0xee61d983b90545 0xa8a369c2b10741 0x113c35846d5878e 0x130411884928d63)) (q (w 0xfc41f946d78976 0x10c424384ba87e3 0x12fc0c4844287e7 0xccc08646d98976) (w 0x1b6e03b8314821b 0x125236ec3390619 0xd1415146df8466 0xd1e1a382a28dc3))) (q (q (w 0xada07ac0f502b5 0x1a1420446e38592 0x100415084028d0b 0x100e2b785888803) (w 0x1626019801d0015 0x1b962f2804f0b65 0x1022373c1f9039d 0x168c28046e98c6a)) (q (w 0x96c33881208dd7 0xb1c21646ed84de 0x9dc14746ef859e 0x1bce17e845a8de3) (w 0x11c2225c4510895 0x3bc08f46f5886a 0x1576375855c8def 0x1bae07783d50dee)))) (q (q (q (w 0x1b8236ac3c50da9 0x38c1ea433f867e 0x6d437946e185b2 0x157a37cc47108d6) (w 0x10322bec57d0b0e 0x38408f46fb8c6a 0x1bfe15783a08dfb 0x74a380c3e507a9)) (q (w 0x156c20446c38d86 0x15b2382c3d30e07 0x60c0b744038806 0xc0a2b6c429085e) (w 0x47a383c40d0d1a 0xc7422f47098df6 0x1c3618d840c8e17 0x13422a3c5470535))) (q (q (w 0x18d408f470f8cd2 0xe6c011839c8c6b 0x1c4e139825a8e23 0x1c5638882b90735) (w 0x1b6238bc31d08c5 0xeec20a47198776 0x156e2ad840a8e37 0x1c7617e82fb0829)) (q (w 0xada38fc24702c5 0x1c86214842b004a 0x18ae214862b085d 0x102a391c4350975) (w 0x3bc12f47258ace 0x1ca624384ce8e4f 0xa6a395c0ef07a9 0x163424545458a8a))))) (q (q (q (q (w 0x1cb61dd87148b1b 0x144182868d0815 0x15562aa829a8e5f 0x2a2b0c56f0ac1) (w 0xabc1cd4731814e 0x1cd635e84ce8e67 0x48239bc43508d5 0xe1c36f473980a2)) (q (w 0x42e1fe810a8dbf 0xa26fc4df0005 0x136400144e189c2 0xe26d800289b3) (w 0x56a26dc50902b5 0x149c111415b8a1e 0xa6e2a1829a8447 0x128a284c5930945))) (q (q (w 0x1644251450f8b2e 0x13e62d184f88947 0x13ea277c58709dd 0x14fc27844fb8ade) (w 0x13f629f84fc89e3 0x15ca251c59b0945 0x167427545278b3a 0x13662ce84d889d7)) (q (w 0xa6a285c59d0a15 0x1654001429b8b3a 0x137e2b284de8007 0x149229fc5650a89) (w 0x14cc27045258a66 0x14ce0c1865289c3 0x1052085c2ff0215 0x3ac389454385e6)))) (q (q (q (w 0x1596136828e8a8b 0xa5c2b7c2fd08dd 0x95e12b844c8ae7 0x9741ea844909a5) (w 0x134e337868f0b42 0x7fe0ff820102c5 0xba22c3c6910241 0xc4c1868591806e)) (q (w 0x11c40da845a8b27 0x19cc1ea459588d6 0x9cc1f480eb09a2 0x166e24687228b2f) (w 0x118a2cec3e90dc1 0x1c3c14845a38d3a 0x1a46054836a8ca7 0x43a2c3c5870609))) (q (q (w 0xc842c34713800e 0x10d437c473b80a2 0x113c0ea86528e7b 0x194e21a846b08e2) (w 0xf4a1e2c3c50b35 0x9240b1473f8ce6 0x15741e94741848a 0x3ac39f84ce8e87)) (q (w 0x1544184473f84e6 0x169c29e82948613 0x151423d83d2852b 0x19ac267447b899e) (w 0x19ae24483e904ee 0x15da3a2c0bb073d 0xfa439f45778a7e 0x1d1e14081628e7f))))))) (q (q (q (q (q (q (w 0x15123a4c45108bd 0xfa423e84770e6a 0x1cd621a872088fb 0x12fa3a5c3530739) (w 0x11ea3a6c239090e 0x119223dc3e901d6 0xf4a3a7c29309ca 0xd623a8c0e307d2)) (q (w 0x114426545558aaa 0xa941a9839a8ea7 0x2a41b6475587a2 0x10a23abc39f0736) (w 0x80c2384759855a 0x1d76054800a8eb7 0x10222bcc4e30af1 0x1d86267875f8cba))) (q (q (w 0x1d8e14786630811 0x10aa3b2c17f02dd 0xe7a3b3c42f0596 0x199c08f4769856a) (w 0x334063800a8ed7 0x1db6012816e819b 0x1dbe14f82c70ead 0x1dc614f82ad0ead)) (q (w 0x10de14e84370b29 0x163a3a1c743023d 0xfdc151477389c6 0x121c25e43f787f2) (w 0xa3c26782390eeb 0x15c42b4853d0b42 0x194e32983170816 0x194a3bbc0d10ed1)))) (q (q (q (w 0x15dc2194653886a 0x102c32e84d08aef 0x10a232ec3ef04e6 0xe7a3b6c42b0eda) (w 0x84a3bcc2ad077e 0xed415140ad815a 0x10ec3ac477b877e 0x10a416487208eb3)) (q (w 0x1c861c386d68593 0x179e1c182f90bcd 0xa3a3bec24d02c5 0x9bc148477f84de) (w 0xa7c16786d68f03 0x132c1f9845e8f07 0x15a42d0856b0d3a 0x1a16137868487e7))) (q (q (w 0x194a354c6a9099d 0xa0c3a3478584de 0x1e1e18e87488e8f 0x10a223dc27308f5) (w 0x124425f4789855e 0xac431c839e8f17 0x194031800a8c73 0x1e3e20184628f1b)) (q (w 0x133a3c8c0350621 0x7ac27144898912 0x85c32841eb83ce 0x1e4e16a831089c7) (w 0x122a29fc53f0b19 0xddc29f458d8ee6 0x88626884cb0442 0x19d4235c2f508d5))))) (q (q (q (q (w 0x1ae23b9c32f086a 0x10fc2ca46b9865e 0x1b3a3cac2a3066a 0xd9c1ce4335866a) (w 0x196605386588d9f 0xc4a3cbc18508e1 0x164615786750b22 0x1032235c46b0b29)) (q (w 0x1e6622f85958806 0x1db23cdc2b30629 0xdf41b6476d886a 0xe7c05487328f3b) (w 0x29437f479f855e 0xb4431540ab8156 0x8c40b147a18852 0x10f412684c08f47))) (q (q (w 0x1e962018464849b 0x2a3d3c32b0c8a 0x19b412e47a985c6 0x1eb621a84288f57) (w 0x13023d7c4c30dad 0x9e40b147b18492 0x1ed61c284928f67 0x1916195878f0c89)) (q (w 0x1d723c7c0eb07a5 0x7442f2475d8042 0xd8e1b185fc8f6f 0x1932342c3e50d09) (w 0x17fa3dcc64b055e 0x19943c047bb8482 0xcc417447bd87ca 0xdf431e4331862a)))) (q (q (q (w 0x1efe36982b1073e 0x1b22387c70f0f01 0x9043b147c189ca 0x87c2674241875e) (w 0x1e0213ac275051e 0x1f1613787c38cb6 0xfee1fe83fb0545 0x1f1e134823b051d)) (q (w 0x1d923e4c2770b95 0x73a3b2c01d038e 0x77c3de47cb83fa 0x1f3e03485e48f9b) (w 0xc523e8c1f3039d 0x5c40e947d380de 0x7f40e847d58d86 0x1f660b5842a8faf))) (q (q (w 0xc12348c37d0d21 0x60c0b847db8d1a 0x1f7e0b581ca8fbb 0x1a823d9c27b0f65) (w 0x38c09047e181d6 0x1a8435e85ea8fc7 0x1c8425d46a184e6 0xe6c3ae839e8e43)) (q (w 0x94e12983128fcb 0x1436189850d073d 0x1f9e15886d30db6 0x1e020d1c1a30d5d) (w 0xf723e0c1ed0f82 0x3443f342e785ce 0xec3ea47e780ee 0x1fa61898311055e)))))) (q (q (q (q (q (w 0xac4369837d073d 0x1fae157842e8563 0x15b2156c2ad0545 0x594357456d855e) (w 0x100c207416582ce 0x143437f41678d92 0x6ea207c2af0d96 0xb2c1cf450d8a2e)) (q (w 0x7c217451785a2 0xc5c3c947ed803a 0x1fbe21a842a8f27 0x2ce07380b3022d) (w 0x39e029805d0b5d 0x39c2ee804f0b71 0x16be190846481cf 0x1e623f8c3bb0bed))) (q (q (w 0x1f6c2064799863a 0xfbc20447db863a 0x182402e85da8fe7 0x73c2c481ca8feb) (w 0x99426282128b13 0xfa414a85ea8427 0x1d9c15b47f784ee 0x6140c081ca8ff3)) (q (w 0x1ff626385f48ff7 0x1ffe18f832b0c29 0x171e31083af0b8d 0x1222310c33f08e1) (w 0xa7c2024295852a 0x200616c83028913 0x200e06880710255 0xf4415283090abd)))) (q (q (q (w 0x2016355812a8613 0x4aa403c4c506d9 0x201a404c0d1003e 0x201e1d0839f06fa) (w 0x174a405c4c50bf9 0x84a406c3e507de 0x14c2053c265014e 0x98c0e945318b42)) (q (w 0x122614e8488901f 0x34a2eac80d0ba9 0x10aa388c39d0e22 0xd1a406c4c50836) (w 0x6bc0b143478682 0x7dc0f981629023 0x2056150834c9027 0x67a40bc31d0815))) (q (q (w 0x5743fd81d1006a 0x10da3fdc1850302 0x11b221bc29f067e 0xcfc20a4819886a) (w 0x207616c83d49037 0xae21a4c3490545 0x207e1b68757000e 0x12e40c482d1088d)) (q (w 0x5a40ac820c8313 0x26c26f85150a46 0x6f412c825d0022 0x14d4318852b0376) (w 0x9720acc18f051a 0x18c429581bd0056 0xa340ac85350377 0x63c0dd4159831e))))) (q (q (q (q (w 0xa3621e842a8377 0xb4615b800706d5 0x145619d80690621 0xa161428161050d) (w 0xa1e00280250fc9 0xd3a410c2cf088d 0x1c521a7c29f0542 0x72a411c39b0596)) (q (w 0x1bc3f44825806a 0x209641281d08fd3 0x209e0c3818303a1 0x1a52414c4410d45) (w 0x5e42bb469580d6 0x17ec18e85f08aef 0x20b602e85f09057 0x2c41058487046d))) (q (q (w 0x168408b825b099e 0x2c613984f90cde 0x1dba27cc3950d21 0xefc3b84691859a) (w 0x1dbe00287e8877f 0x2023f4c15d1051 0x201a03fc07f000a 0x9cc23e4081898e)) (q (w 0x1fde0f687f688fb 0x17e00184ed00bd 0x12f2276c1fd0c41 0x130c2fe46218466) (w 0x1c4a414c5f5100f 0x10943ee4713800a 0xcac2fb482f804a 0x20c609c813d0b66)))) (q (q (q (w 0x67a419c6610811 0x20d60e58825035e 0x17aa41bc2d90b2d 0x20ee2b488398b42) (w 0x111e2158767088d 0x184a2bcc5790865 0x10ba41ec5bd0642 0x130c2fa47f98ff2)) (q (w 0x7442998312907f 0xff61fe83b88a67 0xa62249c3810925 0x1e6a0fac24903ea) (w 0xcac2d9479b80ea 0x20ee41d88169083 0x20e2421c0bf09c1 0x12fa422c56907de))) (q (q (w 0x1ed426047298e52 0x92421e84bd0f6b 0x1e7e3cf800a8493 0x174a299c0770a65) (w 0x484323884781c2 0x184c16c861c9093 0x211e07788469097 0x2092426c2d90dd5)) (q (w 0x63c2f6484f82e2 0x3ac07785c890a3 0x215607185cc90a7 0x175c2e180c10be5) (w 0x6f432186468183 0x11c242bc04f0c87 0x7841484859867a 0x107c0bc843290b7)))))))) (q (q (q (q (q (q (q (w 0x107e21e87b082f3 0x24002824701a5 0x122c292858e8867 0x183a21ec21b041a) (w 0x1df2245c54d0b62 0x19c3e54247848e 0x163e3d583d48a4b 0x16c6077804f0241)) (q (w 0x151a3bec18f10ad 0x1c323d5c3ed07d6 0x5f42bc470d8756 0x117c161840c82fb) (w 0xc7416e445f864e 0x117c1f283ed07d6 0x1a7433085eb0d92 0x14dc29c853b0b42))) (q (q (w 0x16a216ec4510522 0xf94205406580ca 0x15e603781ce88bf 0x152e270854b054d) (w 0x20ca2d4c2e30eb9 0x133c35485a50962 0x12ac25487628b4b 0x10d425e45a58b4a)) (q (w 0xa360b5828c8ec7 0x1ac626886b10521 0x1ec640c81af0d45 0xf522d7c1ed0b5d) (w 0x1b9a419c4d10892 0x159c40b46e78316 0x117e195845e90af 0x1daa42ec1d50521)))) (q (q (q (w 0x1a2a42fc0ef07ca 0x1b82113c227044a 0x743ee46e18aba 0x218e086841490c3) (w 0x1ce2432c3e70f1d 0xbf415148678a0e 0x21a61c1846f0d32 0x1caa435c33908e1)) (q (w 0x15641d8486d85b2 0xb7422643b18536 0x15ec0c784510376 0x9bc0f082910a6a) (w 0xb761a183488377 0x86c1a1c18f04b1 0x133c17783770a7e 0xb0429585a109a2))) (q (q (w 0x1ef434285350a6e 0xbbe1f2826f0522 0x97412c809b09c5 0xd2624b86188137) (w 0x9721bbc05d0c8d 0x14660c7864f0a32 0x15661f286e90b61 0x186624d849f0c49)) (q (w 0x1792312c07503a1 0xe4431a45898b12 0x1d0a31ac7050812 0xe3e31a838d071e) (w 0x17f231ac3e5099d 0x6c440c46e9893e 0x10d42fd41b1836e 0xc742df47058bf2))))) (q (q (q (q (w 0x17e22dfc7ff0b72 0xc7c30844a18942 0x1d0e204840d07ca 0x7c60c981f1039d) (w 0x170a3ffc82d0bad 0x17409147bb8f76 0x31426c84f2905b 0x21c618e85fa90df)) (q (w 0x1c5a2d1c5a30a05 0x100c385471783c2 0x1e9440b470b902e 0xf942dd47a5863a) (w 0x1b8637087e290e7 0xe3a43ac5070fc5 0xc7c3e6438f81de 0xca407a47cd8b66))) (q (q (w 0xca621a84c081eb 0x44600280070221 0x3c243bc0ef0bd9 0xe04e800309ea) (w 0x27630c83490c35 0x17ca078c4510c29 0x6dc35143498942 0x123c25e44f588da)) (q (w 0x186e0c787268c33 0x17e2265c6730995 0x21e62fe8727893a 0x1cea43ac8750ac5) (w 0x16e243dc2d901c6 0x1f8a2d8c5dd0b62 0x167243ec3e70cce 0x14c4237487590ea)))) (q (q (q (w 0x17141d786168a63 0x17041d785aa90ff 0x1024205887f063e 0x134243fc3e50b57) (w 0x171c3a140f181e2 0x171e2d5887f10e6 0xffa3a1c7a1073d 0xa841e6487385f2)) (q (w 0x1f6e02e87da879b 0x19d23a1c2af0e85 0x208439987710b52 0xabc3c487a10c56) (w 0xabc1cf4447888e 0x18ae157863c8b53 0x80421cc4390d45 0xbd42c9420182ba))) (q (q (w 0xbd6157867508de 0x1b8e01183970dc5 0x174a3d0c1e30f4d 0x187a37ec6fd0dee) (w 0x6e424547a78bd6 0x9260af82488917 0xc12166c2cd0f05 0xa7c40a4783863e)) (q (w 0x17643f085de902b 0x1a823f0c4c50986 0xa943a2482181d6 0xa0c0f782988e8b) (w 0x1d0c0c184468507 0x96a223c7890fd6 0x20823a1c27301c2 0x17642e485df07d2)))))) (q (q (q (q (q (w 0xe8c3a5487f8bc6 0x16c415786dc9103 0x163c27382d505b2 0x1f8442983e90a5e) (w 0x17242ef818f04e6 0x40b445b18bb2 0x5d428586510a26 0x9740e081a50432)) (q (w 0x146c0c7864f0c36 0x3bc28085030cde 0x5d60c582588003 0x70642988470bbd) (w 0x86602e800106ed 0xa4230dc31d1001 0x14f4320450d8a1a 0x16562ca84648dbb))) (q (q (w 0x16542b884af0db9 0x1902257c1e1081a 0x12b4258846509ca 0x8a408d459583c2) (w 0x190601d87908453 0x1b761f2826f0b49 0x1b52186c6b90619 0xdb436946d585be)) (q (w 0x1aa2158c0070562 0xdc18946d384de 0x144433c81628f23 0x19e624687188a23) (w 0xae23f0c1cf0bc9 0x29417348838596 0xb7c1dc42e78012 0x221e06d80d2910b)))) (q (q (q (w 0x16cc2f683210f81 0x222e2fd88898be2 0x17b4029826d0a31 0x17c42e585b30bca) (w 0x223e1f88414911b 0x1052367c0cf0d9d 0x17ac2fd43d987b2 0x8e424386a89123)) (q (w 0x17ea449c4c10976 0x16be2f885b30b5e 0x10ac44ac17f0fd1 0x1cb244bc76d086a) (w 0x166e1dd859b06ba 0xe1e1bf83870909 0xe6a396c1990fa9 0x7c0054899858e))) (q (q (w 0x16cc3e085ec9137 0x227e039812a913b 0x74c44648a181a2 0x1be4237882f03aa) (w 0x1314445839f098a 0x101401c871d0bde 0xe741b3837f021e 0x4ec09e8127024a)) (q (w 0x43e06f84c50266 0xb640c7826f0b1d 0x77c2dc85bb0b6a 0x4960ea81cf0bca) (w 0x17c42d980530a31 0x49c13985ca824f 0x172c35085fa8a33 0x43a350c5e50b73))))) (q (q (q (q (w 0xd9c44d410f8826 0x1ab41ce839f0256 0x82c0ba46ad821e 0xbcc0bac237007a) (w 0x2420280b705fe 0xb940228174816f 0x58c05b82a10712 0xb9205bc82703e6)) (q (w 0x6a401e417585e6 0x61c05b82050366 0x1684268844f08de 0x121c29a85370a56) (w 0xf7c13786a9051e 0x1eec2f686f902ea 0x94426282850826 0x17940d981ce816f))) (q (q (w 0x49417f8127008a 0xf7c12e818b007a 0x172a022c26f02ea 0x1142fa812781d6) (w 0x9bc14785350a56 0x17343fb8606808b 0x1140d9c6050b6a 0x4a42f787bb016e)) (q (w 0x4f409b813b098a 0x14d4318864e808b 0x2de2f6826f0516 0x2dc0ea846f0a99) (w 0x101438e85ef0f76 0x1a1c1bf80470bca 0x1314022839d0256 0x4f409b84130276)))) (q (q (q (w 0x17d43c785ca808b 0x9bc145853501fa 0x8e40ea85ed016f 0x120438e84bf08de) (w 0x166c38a840506a6 0x104c24483df0e7a 0x131408786ad008a 0xa1629a828e84a3)) (q (w 0x462145c25d0a56 0x944445403f807e 0xf2128c13b098a 0x158c0c584fd007e) (w 0x9cc16c881d0b1e 0x182c2e7860901d6 0x13141ef82510c02 0x4f4356810f02ea))) (q (q (w 0x9bc0c786b4807b 0x2084307403f8366 0xfc300860b0b9e 0x12fc39182390916) (w 0xe7c2f284810572 0x11c094806b073a 0x1426283df007a 0x11409e84890276)) (q (w 0x1e9a01ec10f0d5a 0x1684347803f87a6 0xf6099803c808b 0x54a087c82f0fc9) (w 0x75428c4175819a 0x1b7c32b88470532 0x1cc424285b1070e 0x8c1cc82b90842))))))) (q (q (q (q (q (q (w 0x11120d9c4c50912 0x120c202842f0e3a 0x946244839b06fe 0x1be42f281b302e9) (w 0x1eec36941758826 0xf7c0ba82030bde 0x121400580c7090e 0x122415c84210732)) (q (w 0x8c39884130df2 0x101438e846f0bda 0x1cc415c8421070e 0x43c12884890046) (w 0x131401e84130df2 0x11143b4800a818f 0xd9c1bf84050e3a 0x11ba0bac489073a))) (q (q (w 0x1ec04681b3906a 0x5d401180c70a5a 0x43c262803d04a2 0x176a046c4130df2) (w 0x139c29a88490caa 0x31e327851d0c62 0x17b406380b70fe9 0x7f438f8152816f)) (q (w 0xa5c05b85e503e6 0x11bc25f81d50472 0x1c5438e83530902 0x166c39e8441080a) (w 0x13141ef86f9011a 0x2362098489007a 0x211c28080b10b95 0x195c24a85d70dfa)))) (q (q (q (w 0x1cc424283870dbe 0xd9c213839d0176 0x1f94143800b0572 0xf424483df0a5a) (w 0x211c2dc40b1898a 0x2c42f285d7016f 0x2c6046803d07be 0x6842ab817b09b9)) (q (w 0xdcc1ac878104ea 0x31e04f828f099e 0x11429a825b04ba 0x140427f866f0b42) (w 0x9bc2eb88471092 0x5d626285ed08e6 0x7e00f801b073d 0x5d42f7815100f6))) (q (q (w 0xe2c2f680b1008e 0x23401e84c507be 0x179405b887e8163 0x9bc449810f0a5a) (w 0x9462288836816f 0x183c2e7860b0c12 0x174440e85d285cb 0x19bc347825d04e6)) (q (w 0xbce42386fd0a02 0x17742e482510bc5 0x62c17942518bbe 0xa5c1ce81cf0176) (w 0x43c00584c106ce 0x1a84262852d050e 0x2dc1728251108e 0x31c12d40b7898a))))) (q (q (q (q (w 0x19bc137825d008a 0x140427f85350b42 0x31e12888471092 0x7c03d815105ca) (w 0x11cc1c580b7008e 0xf7c04680b10bda 0x492046c4c5007a 0x14d412e87810316)) (q (w 0x2c628084ff0cde 0x2c42f887390b65 0x175c42384c507be 0x42c20240b784de) (w 0xa2c1bf810f8316 0x2dc0a687bb0e22 0x131413785d7108e 0x7ec0cd40b78012))) (q (q (w 0x1c74085846f0352 0x53c388837f080a 0x17ba092c0090826 0x2de2628125016e) (w 0x13fc2d085350d61 0x9bc2eb88490a02 0x7ec4178824824b 0x544069807f073e)) (q (w 0x1fe0048005029e 0x11c03f81250bdd 0x104c37c83df016e 0xe7c44384be80ff) (w 0x1cf438a82b90902 0x2dc03f85ec816f 0x131401e84130912 0x1fe0468009000a)))) (q (q (q (w 0x2de2f880510b65 0xa3c1a980450a6d 0x2dc0a687bb0e22 0x211c1c5826f02ea) (w 0xf4c35d412584a2 0xfa022c68f008a 0x14bc29585610b3e 0x1442d6403f84ba)) (q (w 0x212401f82730ba2 0x42c0c580450a02 0x1c441a9837f080a 0x4942f7814f02a2) (w 0x211c00484c507be 0xd4c388410b84a2 0x17bc280814f008a 0x42c02381751092))) (q (q (w 0xf7c1c58251108e 0x1afc01f410b8012 0xe741cf8353105e 0x39c37e85e50176) (w 0x9bc12888470162 0xdfc087803e8163 0x2c40a6871106a6 0xe2c13780c71126)) (q (w 0x24262847307be 0xfe12888470216 0x212441280e70bc9 0x12ec4178501052e) (w 0x12041cf8045097e 0x54438880d306a6 0x211c0048005029e 0x11c01f404584a2)))))) (q (q (q (q (q (w 0xe2c02282e5018e 0x17b4085847307be 0xf4262808d00fe 0x10fc21b864c807b) (w 0xf420986f907f6 0x131444585ee807f 0xfc01e8149028e 0xfe07783d2807b)) (q (w 0x58a022c6f70aba 0xea40f9853f042a 0xbbc34285e5075a 0x8e423786a903aa) (w 0x12fc17582f905fa 0x208c1bf848107fe 0x185c44987850882 0x18242e2826f0482))) (q (q (w 0x11cc1ef86130c22 0x171c2fb407f807a 0x2363c0853b0cc2 0xa3c0ea85310a6d) (w 0x17bc13787bb011a 0x2c63c085ee811b 0xf442b180c78a7a 0xc7c3de40e785b2)) (q (w 0x75407385f48217 0xdfc1ff82fd08de 0x1cf421f871506a6 0xf7c37c808d01cf) (w 0x4c4096807f025e 0x21ca03fc03d0802 0x4bc03f808d902a 0x200203fc03d0802)))) (q (q (q (w 0xb642a780fd0eaa 0x158c43385c0821f 0x175c077872b0dba 0x17d416c85f70bde) (w 0xf7c37c85f101ce 0x175a092c03d00fe 0x159c07e82d90e56 0x5d62fa85f70b56)) (q (w 0x12041ff8573097d 0xf439e882306fe 0x5042f881750df2 0x1fc20083df024a) (w 0x17fa046c03d011a 0x17bc2fb826f0b4a 0xf42f883df01ce 0x217c30840e78df2))) (q (q (w 0x21342fa41258c26 0xe7405d85d7024a 0xc5c17c83ff06fe 0xf403f83df01ce) (w 0xf4200808d028a 0x16f441e87c080ff 0x1c92046c60d0c46 0x2342df80e7821e)) (q (w 0x182c2df87c0811b 0x23430e85bb0c3e 0x10041ef85f1025e 0x1942046c03d00fe) (w 0x5ec0f38217012e 0x1e0414786f704b6 0x169c29e850709d2 0x1824077826f01e2))))) (q (q (q (q (w 0x43e2ee86150c22 0x9bc39586730bd5 0x188c30e884b0bc2 0x21c407341258c1a) (w 0x494239810f0bea 0xf403f83df011a 0x43e07385f4811b 0x113402386e70bc9)) (q (w 0x16142de864706ee 0x158c2af873b0a0e 0x1784228872b01de 0x496311861d1096) (w 0xf7c07381450b7d 0xc7408740e78802 0x4941ef80e70c3e 0x10041ef81310be2))) (q (q (w 0xf601e807f011a 0x17b203fc4c50bd9 0x104401ec4c5007a 0x9cc2c7408d8bee) (w 0x43e16c80e781d6 0x15c2092c1310801 0xe8c1ef8409018e 0xffc17c886903aa)) (q (w 0x23401e8383080e 0x9bc3af80f0818f 0xc740b340f18c12 0x16320b3c6850c1e) (w 0x13440bd837308a6 0x9bc13a877f0c6a 0x17ac228825682eb 0xf440b381750c1e)))) (q (q (q (w 0x15c429e881d05b2 0x16842b3857b01fa 0x1e9a0b3c4090ad2 0x17ba0bac60b04de) (w 0x5d41d181670dba 0xe8c20485690b42 0x11cc1ef80c701e2 0x31e046803d0746)) (q (w 0x31c04684070249 0x175c43685f4818f 0xe8c204856701fa 0x23406385f107be) (w 0x1c8a01ec07f007a 0x157440e407f891e 0x31e11c8728811b 0x16ca078c2f90add))) (q (q (w 0x132c40e4125828a 0x19cc40e416788a2 0x156c39541758bd6 0x90627585748353) (w 0x1caa128c2d90895 0x8f426d42578e06 0xa2e07e8856847b 0x1cba14bc66910b5)) (q (w 0x57421c42b9863e 0xac026800285cb 0x3f418283d1103a 0xc7c20585670a9e) (w 0x234090400385b2 0xe7c1a98308809b 0x1614128408d873a 0x5b421742ef8abe))))))))) (q (q (q (q (q (q (q (q (w 0xa5c2f542f3856a 0xdfc1c18714852f 0xbe601e8715103e 0x17f417ec4970bfd) (w 0xfec1fe877085ff 0x1d8c21a87b48613 0xbe61f882f886b3 0x5c21b9c2d90899)) (q (w 0x9143c54377803a 0x39e1f480e686ff 0x163a03fc07f02c5 0x1b842e6438381d6) (w 0x1e3a1c3c6050c06 0x21840e743898cda 0x1bdc42a43a98396 0x14409143ad823e))) (q (q (w 0xb7e16f867487f7 0xc1a1fec277099d 0x8c424943ff8e8a 0xc22200c7230652) (w 0x8c4127430987ea 0xfd61528306849f 0x101621a88951019 0x101e32386290efd)) (q (w 0x1552208c0630625 0xc1a1c6c371071a 0x145c221441380ba 0x109e07081208843) (w 0x10de416831d0df5 0xb400a81770345 0x4840df81bd012a 0x874283851f0246)))) (q (q (q (w 0x1cdc0da86f4802b 0x68e2ca84ae805b 0x14f414980150521 0x6d603587d0802b) (w 0xc74206868d060d 0x18603081f0837b 0x167221cc2530629 0x1a343c142ef85de)) (q (w 0x4aa221c31f0816 0xce40164445901e 0x24604883508897 0x17821a8c55d07ad) (w 0x1792229c5bd0efa 0x1eec2f7448983a6 0xda640f8368892b 0x191a257c4ed0bc9))) (q (q (w 0xc12265c0ef06a2 0xf7c2a88415062e 0xb64090804d0a06 0x13ae338825c89bb) (w 0xeb637e83ad0c09 0x118a276c0050871 0xe4408f446383da 0x145e19e846e8723)) (q (w 0xae228cc3e50811 0x8b431042b985b2 0x14761228618845b 0x93e25d824f0981) (w 0x10b2298c2450531 0xddc0e543f587ea 0xf9440b4377839e 0x14fe18e840c8a77))))) (q (q (q (q (w 0x17ba2a6c7650625 0xb641eb45558b5e 0x157e34585ee8aaf 0xa3c0f281e90479) (w 0x13bc2b5423d8522 0xbe2277c087081a 0x9a17cc71b0776 0x604045801901ba)) (q (w 0x1304169842d0626 0x661e3843b0556 0x73a013c74b07a5 0x1e2436584690076) (w 0x7aa045c06b0ede 0x139438b40dd84d2 0xcac2d181208303 0x60442d42ab809e))) (q (q (w 0x7b431687388303 0xdb61c0836c85a7 0x188a1e3c79d097e 0xae221dc5bf107a) (w 0xe443a844e587ca 0xe4607e84ff01c6 0x16322b7c5350bae 0x9d426881a706f6)) (q (w 0x167c08c811707fa 0x175c071839109ee 0x5ec1f4849b093e 0x17bc37882770522) (w 0xf941c741178ade 0xdee190830684eb 0xe3e2f684c50dd1 0xe1434c833f0795)))) (q (q (q (w 0xe163b183290dea 0xe4618a82f10625 0x1e21fec44108e1 0xccc00c40798822) (w 0x6d60ca81b48033 0x19e2087c3e9021d 0x2a41734411853e 0x1e6002807885cf)) (q (w 0xd62155c1e30555 0xae4001435982c2 0x77c31681208007 0x19fc2f241df809e) (w 0x19d22b7c1d509ef 0x18ac3f245738bce 0x1fac3f682af000a 0x114432e45758ada))) (q (q (w 0x17622c6c31d0b0b 0x15740904387870e 0xf942fb455d87a6 0x17c430d85fa8b1f) (w 0x5bc0bf82e48b2b 0x1f640c387de85cb 0x7c60f885e4830f 0x155a145c28b07a5)) (q (w 0xae42fa455781de 0xae62f885d70b66 0xe32163c2c70699 0x1bec09042c18582) (w 0x1676137870e8b37 0xff22d1c3390c81 0xc6c3d543fd83ee 0xcd218dc409081a)))))) (q (q (q (q (q (w 0xcd615486b90f22 0x16ae26886bd04b9 0x17ec2e5887b0b65 0x16be16c83048b5b) (w 0x181407188530b99 0x21dc2fa45b1908e 0x16ee3f185f48b6b 0x1462190c32108c5)) (q (w 0xdc3cf44638746 0xde31c86750626 0x16f640c82fb0de9 0x1596136865b0ac9) (w 0x74c3ea802509d9 0xd5c2a541d380ee 0xf44009802b06aa 0x3f42d78303103a))) (q (q (w 0x1bda009c2d90a9e 0x1ada015c77f0c52 0x1bc39643038036 0x57c3684355800a) (w 0x125c05f824282bf 0x142c32884df0a52 0x2fe04b821702b6 0x31422788190941)) (q (w 0x87c3e385ff099a 0x136426d823d09e6 0x7a40ea826f09aa 0x1fa4326415b83ca) (w 0x17cc3df840f02e2 0x14d42cf815b0186 0x12c29581cd0be2 0x1bb412d804700a2)))) (q (q (q (w 0x17940c58191017e 0x75405d826f03be 0x18d20e6c1e503d2 0x14142fb85f5090e) (w 0x21e432681430986 0x170c08a840f0b96 0x30c05e80930be6 0x124025808302b6)) (q (w 0x1ce409085f1008e 0x13ec27385350b3e 0x73412e852f0a56 0x20e11c80bb04de) (w 0x13cc106849f0189 0x137c26c823f0a46 0x12c04b8217017e 0x13fc295812104b6))) (q (q (w 0x1f1429a8191031a 0x20e13780830522 0x1334227881308d9 0x83421a82150436) (w 0x2fe24f86490942 0x17cc3df840f0fa9 0x129c21e40bf817e 0x11e41bc81ed08c2)) (q (w 0x17ec22885eb099a 0x25c26f8523017e 0x11c024804b0316 0x48412e825b0be2) (w 0x14ac2d0869d0e72 0x14d429b853909fe 0x2ec13781df0bca 0x7b404185fa8093))))) (q (q (q (q (w 0x9bc0248781051e 0x10d41ac86a28093 0x12e239872705fe 0x10741c2838b0a11) (w 0x90c06c8377094a 0x14a40c584a50fd2 0x20fa041c2390096 0x12ac266844907ae)) (q (w 0x83404f80830bfe 0x17ec290804b0bfa 0x7b411c84db0a16 0x63410b81d503d2) (w 0x97412d8781051e 0x19bc34785a10a6a 0x12408f850109fe 0x12613781df0bca))) (q (q (w 0x10ea025c6630efd 0x6fa041c3170e36 0x2fe0f1846502f2 0x1e243f584690a99) (w 0x843df40c3855e 0x3163f5856d0c6e 0x121208ac3910545 0x12341ce84bf0cb2)) (q (w 0x1dec20c879506ba 0x11043cb84c082b7 0x6361ae871482f3 0x6fe1dd833f068a) (w 0x63614f83b50319 0x1bfa0e6c8990e29 0x1b40058367019e 0x8a20f4c62b00e6)))) (q (q (q (w 0x18aa106c2110d8a 0xabc08a421180ee 0x856117811a822b 0x85e2ff87bb0529) (w 0xfd210dc6e3049d 0x1c4a0e3c047038e 0x87e068812b0262 0x8a60d581b10751)) (q (w 0x106c214830b058d 0x1f441bb808f098a 0x1a8c17d815d0326 0x10e211ec46d08e2) (w 0x8fe3f582af0392 0x1d02121c4c505fd 0x1ecc1bb868b0326 0x8f412187e9086a))) (q (q (w 0x1a5c0c18824847b 0xa561d481ab033e 0x214c2eb804d0be1 0xf3c2bc81b5070e) (w 0xd9c09483a0836b 0x172c43e800b0bae 0x11c32582ff0bee 0xc5c00e882f036a)) (q (w 0x1754023846f0396 0xa0c36081b70356 0x8f434584f5079e 0x6ae419825c803b) (w 0x15a427480fd0b42 0x17dc20585710ace 0xf3c2ea826710a6 0x121417f41b58bda))))))) (q (q (q (q (q (q (w 0x17b442983d306a6 0x113c268859f01fa 0xc5c0d9846f0846 0x8cc1138267036a) (w 0x740b182810baa 0x8f427a82950402 0x14ca0dac3cf0d16 0x6de20585c7062e)) (q (w 0x3f42d081270355 0x15c42b3856909d2 0x17b41e785d5036e 0x6d409c81350bee) (w 0x80400e81630502 0x13d4133823d052a 0x14427401d8d16 0x10d41148377033e))) (q (q (w 0x1a2c27a801d0fd2 0x87c1a4401d847a 0x6341a44127879e 0xf9415c82dd10f2) (w 0x10e421a83cf0bee 0x20bc0b881c9024e 0x65411e87fb079e 0x10d41d481af08de)) (q (w 0x46a093c01d0e82 0x20541a680b901e2 0x1c4312811102aa 0x17da05cc08f000e) (w 0x3042eb85ed10be 0x1ec19784c902b6 0x74125823d079e 0xd22047c08f062e)))) (q (q (q (w 0x1dc0948883073e 0x49c29680b9011e 0x6540d781ad08de 0x12e412283a90452) (w 0x10d421f824b0e82 0x7600e823d079e 0x109a047c1fb0479 0x10e205cc7430ce2)) (q (w 0x1ec2078c3150076 0x20bc1894111886a 0x10a2093c47103a2 0x56e37a84350616) (w 0x158c237853d10b9 0x165c07583d5089e 0x7320c6c26f07d2 0x150420a881b06ba))) (q (q (w 0x6d614f8334835b 0x6de0fd86cd02a5 0xce40e5c2af006d 0x9bc063877e83a3) (w 0x1441ff83fa818f 0x87e0fe885880a3 0x89e1f083e30d05 0x10d444b851d0835)) (q (w 0x8ce23984c88453 0x13c07084eb084d 0x8f619c8310809f 0x1fa125c0230871) (w 0x9bc12d407f805a 0x123c2fe425b81de 0xa0e24285fc8503 0x17f214ac4730835))))) (q (q (q (q (w 0x11fc2fe42b98906 0xb761ae85fc858f 0xdba17fc3610bf9 0xd9c2fe430b88e6) (w 0xd1624085fc866b 0x1b5a1a6c48d0bf9 0x11cc3ab435788e6 0xd761e285fc86b3)) (q (w 0x1a42166c4730599 0x11cc1df436188e6 0xdbe239872086cf 0x272124c4730491) (w 0x11cc223409d88e6 0xe1620885fc86f3 0x17f2158c4730561 0x1b3c2fe403d807a))) (q (q (w 0xefe2398400870f 0x124a1b4c47306d1 0x14742fe43c588e6 0xf1e23983c6879f) (w 0xdb21eac4730f39 0x7a42fe436d88e6 0x6fe0df85fc83d3 0xc22056c4730159)) (q (w 0x6b42fe430988e6 0x1fe03f85fc835b 0x1c22280250101 0x15f4226402581a2) (w 0x9603880248103 0x23a038c15d0d49 0xd5435543d7827a 0x20021fac0250d12)))) (q (q (q (w 0x1c2c2a78013057e 0x17ec20584510ace 0x12742fb85f10bea 0x10ec09884c70baa) (w 0x202c1eb813d0272 0x1a6c1bf85108027 0x924157800b022a 0x33c14a81390eb2)) (q (w 0x1a2440583f5027a 0xf5c121801300ee 0x943404013804a 0x4e00982438202) (w 0x23604684430fe1 0xfa42fb81330b95 0x17d416c808d07ca 0x197c02382fd098e))) (q (q (w 0x4ac03385b30372 0x2c067880b0486 0x194c4484067804a 0xf9429b82170b42) (w 0x17bc2fa85f70522 0x1f5440581030196 0x4c012819900d6 0x19c34a81d5098e)) (q (w 0x17ac382824e811b 0x14dc2ff85a10776 0x172c148866b07d2 0x23409985ef0bea) (w 0x202c36181030196 0x1a540ea84c70026 0x66401287d5083a 0x17ba046c06700d6)))))) (q (q (q (q (q (w 0x23400981330f92 0x22c00185f08207 0x172c097815f0b66 0x17d42fb827707ca) (w 0x131c00982550bde 0x9403587d50d2a 0x99c109880b052a 0x6640048243011a)) (q (w 0x6aa001c10300ce 0x4e07583e904e6 0x19fa012c3890a89 0x1dc365800b0076) (w 0x19e3bd87228077 0x7ec41287dd0d45 0x2d408d406b800a 0x1fbc0e181108117))) (q (q (w 0x116405ac2fd011b 0x6bc0cd8727052a 0x44644b82fc8207 0x11640cc8727052a) (w 0x672081c1af0206 0x11643938295016a 0x20a405ac1af0206 0x57e1a985568207)) (q (w 0x6ae34383a10bae 0x13e41e884150b1d 0xe8c25a421786a6 0x85c141839b090e) (w 0x8342bf85610356 0x43c16c85cb089a 0x202c2f685f10c96 0x20bc2118009100e)))) (q (q (q (w 0x113c2188467104a 0x1164379819b0316 0x202c0cf80310072 0x2d40d7845b05f6) (w 0x17ba0d5c5990206 0x7540fd85ed0caa 0x66c29a81ab0d46 0x2d40d784591016)) (q (w 0x8361b985f08357 0x62c22781ab0af6 0x157a081c64d0206 0x167c266826704de) (w 0x17b4255820d0af6 0x202c0cd818b089e 0x40c11c81af08b2 0x2d440385f5016a))) (q (q (w 0x8b410a41038bfe 0x16ca0d5c4350ec6 0x1f5c2fb81d50216 0xd2417c85ef106a) (w 0x172c0d5806b02e2 0x1bcc0c585f1021e 0xd40188039000a 0x2044140829d033e)) (q (w 0xbec405819b07fa 0x6bc22c810308b6 0x2d440585ed016a 0xc605a88070bea) (w 0x19040cf87271015 0x6bc018845b065e 0x23404e880a806b 0x202c14a8035047e))))) (q (q (q (q (w 0x19040cf819d098e 0xc40d7845b065e 0x1c1a018c1af08b2 0x1d443fe4035863a) (w 0x1d842b3847701fa 0xe8c13b83ef0fe6 0x17dc00185d70b96 0x1c9a01cc2fd0776)) (q (w 0x1ae13b83ef0ca6 0x9140aa81f90531 0x131c02385ba813b 0x58c0c981ef039e) (w 0x92428387b3013a 0x17bc3f987270ae2 0xf0c2e583a30072 0xeec2fb80030bae))) (q (q (w 0x9442f8403985fa 0xa543a9857508ea 0x7fa04ec7fd0e4e 0x1ac2de85ef0452) (w 0x1c9c3bd80390bf6 0x2742e583bb0bee 0x159c2b4857b0b42 0xeec2fb83ef0fe6)) (q (w 0xe42e583a3076a 0x27609e85d68073 0x17ea01cc03905f9 0x1fcc03585691072) (w 0x9b41d183ef05fa 0x1ae01c85ed0b96 0x17dc05ac3bb05f9 0xa741e6406b80d6)))) (q (q (q (w 0x9cc42287f28207 0x17dc01c85ed0746 0x225a01cc5cb016a 0x17ea05ac5bd03f6) (w 0x1dec14a80b50072 0x1c9c03585ef05fa 0x4dc09e84948073 0x2d624f85f280d7)) (q (w 0xeec05a40398072 0x17b2085c4970bfe 0xb7408641559016 0x55201bc39b006e) (w 0x55602383530996 0x7540f682f50bf5 0x5541d080bb0d26 0x175c16a88850bea))) (q (q (w 0xcb402381330cea 0xdc1dc83b30c56 0x1ee40a485ef092a 0x16cc325864d05fa) (w 0x10c43a74037828e 0x12fc25d81ed0472 0x74443183810bf6 0x55638d83170e66)) (q (w 0x14627f854f00a1 0x66e21884350aa9 0xa4c0f686a30bf5 0x93c11c815d030a) (w 0x14d42c0819b0982 0x50c0aa85f100a2 0x16cc0a483170bde 0x17cc0a383090e36)))))))) (q (q (q (q (q (q (q (w 0x4cc2eb82fd093e 0x13320aac7270216 0x9bc0cec5370b42 0x6ae24384510f02) (w 0x17bc02480ef1051 0x55409985d70292 0x4ce2f681470b66 0x4ca01bc143006d)) (q (w 0xd22099c1551016 0x15e20a1c64d0776 0x4442fd4195832a 0x1dec2f94111852a) (w 0x1c9a0d7c49f05fa 0x7be14a81d18aea 0x44439341ff8542 0x1ffc0f080148223))) (q (q (w 0x51409785ef0bae 0xe8c29f85710602 0x10412080be841b 0x1e0c16284570052) (w 0x191402980870112 0x8342d987a103c6 0x147c278854f0d3a 0x14fc2b885670ad6)) (q (w 0xe408983a3063a 0x6bc175810b0bee 0x44417e84a50bca 0x17cc0ff81ae8053) (w 0xa42f84041893e 0x10c43a440298082 0x1a743c4832b0083 0x1c9c2b585f10bf6)))) (q (q (q (w 0x17d428c84e5011e 0x16cc2fb8295098e 0x1e1c3824053828a 0x7f42de40878862) (w 0xa942ca87fc8113 0x11443cc84310852 0x14fc2b3854f052a 0x1c9c04485f10bf6)) (q (w 0x1a43158726811f 0xf2c0298157011e 0x17dc01c83a30206 0x6bc150829d0216) (w 0x2d2029c5d70052 0x14e02982fd0786 0xc7c2fd80890b65 0x2072047c5f1063a))) (q (q (w 0x14fc2b380fd07ca 0x17c405b80890bf6 0x3bc15080470c56 0x14c2f680b50e4e) (w 0x42c2fb81af0bae 0x1462044c0290746 0x22432384ff0ace 0x175c08585f70746)) (q (w 0x23a044c0530bda 0x2c2047c31705be 0x6bc2de81d503f6 0xa941bd40b18052) (w 0x16cc05b81890852 0x1d1c0a28299052a 0x17ec2f880390492 0x10c43ba84cc817f))))) (q (q (q (q (w 0x15ac34e878708a2 0x1dfc11c85690b42 0x75405f85ef04de 0x159c2a785d70d92) (w 0xb7c2f8856b0d3a 0x15c429e80b10bf6 0xa405a808f081a 0x42c2fb83a3035e)) (q (w 0x17b404485f50e4e 0x1042fd405380a6 0xf741c987ad0852 0xfe414a82f301fe) (w 0x10342b5869d0072 0xe8c0d78029011e 0x14c178810b0bee 0x2242fa81af0e4e))) (q (q (w 0x40a020c2fd016a 0xad43934053825a 0x200c07b83d50742 0xa4020800701a2) (w 0xa5421440898072 0x5f2047c12b072e 0xafc14984ef034e 0x17ec2aa81ed0642)) (q (w 0x11c0e383070b7a 0x1a743e3819b011e 0x159c2b5853d0a9e 0x17c418f840d0ae2) (w 0xe8c24e87270422 0x17b425282a10bee 0x14c1e185c30006 0x3cc08581af0052)))) (q (q (q (w 0x17bc09785b30112 0xa602080390262 0xe4014812d0795 0x6bc150829d0216) (w 0x1e8c39140298082 0x14e0fb81f30652 0x22629e859f018d 0x23e07e85a10025)) (q (w 0xc32058c06d0c65 0xc3a05fc1b50c7e 0xd42079c063066e 0xc5207bc6f701de) (w 0x35c00d802307b6 0xba418a41118152 0x6c01180050227 0x4441b582a101ae))) (q (q (w 0x1fac39340d78152 0xa54096c75d0223 0x7420abc0d706c6 0xd6c1cc81570fa6) (w 0x55e06b8363052a 0xa540ab82e30259 0x17b2096c0d706c6 0x15e20abc5f501ee)) (q (w 0x15b4061806f01e2 0xb540ab40c3852a 0x30c0b983550fa6 0x15b40b940c38fca) (w 0x58c21985048337 0xd540b5806106f2 0xb540ab80210336 0x30c34f8063062a)))))) (q (q (q (q (q (w 0x1f9401080d30b26 0xdb42eb83530176 0xd6415082950152 0x4b406b83950732) (w 0x18606b82950222 0x1142fa40639016 0x17d2022c3530bda 0x17a422940c3825a)) (q (w 0x1f4c2f283e50c46 0x3ca088c0f705aa 0x17b407b811105aa 0xb7405f83530186) (w 0x175c0308063008a 0x2ec06b8399025a 0x2c00d8438808b 0x11409683990152))) (q (q (w 0xf64187401b81ae 0xba2022c35b021a 0x1c9a030c30f0a86 0xcb416e82e90d96) (w 0x18cc0228061021a 0x35c1cc83950152 0x4cc0a940618036 0x43417e82dc80c7)) (q (w 0x6c030839900f2 0xe6403c40bf81ae 0xf1a061c0d700c2 0x4341ad82dd01b6) (w 0x6c06b80bf0186 0x2a4030800501a6 0x175c1aa8156817f 0xa5406d850506f2)))) (q (q (q (w 0x43419c82dd0702 0x1f4c022831305aa 0x1406980bf00de 0xe541cc801b00c2) (w 0x2a41a980bb01ae 0xc1ad82328037 0x14b2022c01b021a 0x35426b8021098e)) (q (w 0xc2c00d8077026e 0x92a010c0a9008a 0xbfc09b80d509ae 0x2a403b802105ba) (w 0x44a010c10d0036 0xcb409b812909ae 0x43417f82dd0036 0x2a409b80d50046))) (q (q (w 0x11608682dd0036 0x3542b686d90c99 0x2d2030c2950152 0x4dc030801b01a2) (w 0xdf41c083390666 0x114010801b021a 0x2a409b80d48043 0xe640948312808b)) (q (w 0x112030c0210036 0x8400d80610606 0xe441ed82e88043 0x35426b80730046) (w 0x1792022c01b0152 0x24401d40618faa 0xee3c4856d059e 0x117a048c1a30bfd))))) (q (q (q (q (w 0x1ea205fc6c90806 0x30e00d80d10152 0xec16784bb0c99 0xe4418982a30d72) (w 0x34401080a90252 0xe641ac82b9068a 0x114061801b072a 0x72c391803a8187)) (q (w 0xb7414a872705fa 0x2a406182a10702 0xe5400d80d10042 0x12fc325403b808a) (w 0xdac1c084f901b6 0x2a400d803b0196 0x2a401d80c90f52 0x1b6c2b6403b8036))) (q (q (w 0xc52022c0d10732 0x1142f940b18162 0x201c14a849f0e4e 0x102a022c03b0036) (w 0x1b4188831707e6 0x17ec00583e508a2 0x19242fa87230bee 0xdac14f83810576)) (q (w 0x2a41cc80230be6 0x13e401d80210036 0x2a40584021808a 0x6e00d803b0042) (w 0x17d42d9832b017d 0x18f2010c5f70bf6 0xe6a011c397076e 0x217c2f6403b8036)))) (q (q (q (w 0x1162eb85f70bea 0x34a054c4190505 0x16a2058c0050282 0x1dec00dc7330036) (w 0x6a061c773017f 0x118c06340c98776 0x3562b9801a818f 0xabc00d83b30c79)) (q (w 0x36e1c982d081af 0x15e02b80ed0241 0x202a076c0bd1085 0xd1c38d40f3852a) (w 0xafc017854a81ef 0x6f42cd8095002e 0xc7402e87db086e 0x47c314828e802f))) (q (q (w 0x2563178120805f 0x9540e084eb0759 0x446275811e821b 0x44e00d83b50229) (w 0x45637a881506ad 0xde2094c2530d95 0x26a096c01b0786 0x13a4148828f02f6)) (q (w 0x19943bf41378a7a 0x4742d8414187ca 0x2c600480b082a7 0x6fa0abc2e502e5) (w 0xf5437f416b8672 0x5740b841738036 0x5c6393880682bb 0x1be03782e30d96))))))) (q (q (q (q (q (q (w 0x66e2f7889d0bf5 0x17b42e585850bed 0x17cc24f88068347 0x17ca037c06f034f) (w 0x127c3dc87270226 0xb8c4038627062a 0x1bc1ad81ee8227 0x354393406f900e)) (q (w 0xb8c403806f07ba 0x1c6038828880df 0x44a037c06f034d 0x48a019c06f0066) (w 0x1d43df406f8176 0x10d4029811480eb 0x5ec0d084e281ab 0x456228870a8227))) (q (q (w 0x6861f286670c8d 0x5760cf815d0a59 0x14fc10e82c302f9 0x14d42b382910526) (w 0x19e2de806682fb 0x3b602b80ed023d 0x191c37b805b10dd 0x8c00d405b80ae)) (q (w 0xf541d04023881e 0x3ec1ee419f873e 0x14942f240fb86ca 0xb741a680a8834f) (w 0x1b1c154803a8153 0x6be0fe85e48077 0x1403282b30661 0xa1c00f852c80cb)))) (q (q (q (w 0x7cc2f24005800a 0x64e0c985e4803f 0x14620dac26b0521 0x9d41c7404b8096) (w 0x7063e885e4837f 0x17ea0e3c435043d 0x17c42f685cb0b1a 0x136428981688397)) (q (w 0x17dc1f285a482d3 0x7462f785ff04de 0x6320f1c5f50bda 0xb642d985cb0696) (w 0x3bc2f780490266 0x17c42fa81e30bda 0x6000864683c7 0x132c1a980cd0dfd))) (q (q (w 0xb84066c2d5008e 0x164433a83130206 0xaa0f7c2af0036 0xb7424a86ff0176) (w 0x7bc19786b90782 0x75404a402b8036 0xef417a8047092a 0x6c015833901ae)) (q (w 0xbf42f685ef01de 0x9d42fb402b83c6 0xae015864a812b 0x1e418980cd0205) (w 0x6c08e85910cea 0xac2fa4079855e 0x17ca066c5fb0057 0x5f423241038036))))) (q (q (q (q (w 0x3742a3417d863a 0x12c41d584b3005e 0x1c2427f83e107c6 0xbe07786f70ed6) (w 0x14fc38680990719 0x13fc34785670aae 0x154411140998a02 0x24c0f585b704d2)) (q (w 0x16c2a382a5012e 0xebc1d5839f0e9e 0xe8c25684a90962 0xf8c1f0802f0176) (w 0xe8202dc31d0352 0x159c15280fd02be 0x26402d853f006a 0x2ec16c81a907c6))) (q (q (w 0x17b418e85ff005e 0x17dc2f8864b0c92 0xbe17e80cd0bea 0x4cc2e584510b2d) (w 0x17d42f885ed05b2 0x34a017c0cd005e 0x103c01181290012 0x166a011c06900ca)) (q (w 0x1a6c02385b30656 0x17dc1d187b90bf6 0x1e418b8090806b 0x17dc01a80230bca) (w 0x6c3dc85fb023a 0x8e2fa80ef0c96 0x19ec0238495080d 0x17b400d802301ae)))) (q (q (q (w 0xbc01585f50c96 0xfb420540238bde 0x16040be402b8632 0xc6a017c535036a) (w 0xac3868547074e 0xbf440380228057 0xd617e88068047 0x16e1f3826d0705)) (q (w 0x196227819d051d 0x44a03cc8070b69 0x9743bf8781012e 0x13fc337853504b6) (w 0x246077826f0a02 0x1932049c62910b5 0x220428c40238046 0x13fc347856707a6))) (q (q (w 0x1baa04cc3e50a02 0x3361f2885f0f26 0x102203fc17900fd 0xffc09140d7844e) (w 0x159c2a785710a0e 0x44e13a85f281bb 0x158c07e83a30111 0xb641f2870104ae)) (q (w 0x17d42f680ef0be2 0xe72044c5f70046 0x16f4033877b078a 0x119400a858a80cf) (w 0x1ba00ac05d03c2 0xe8c2a9839d0a0e 0x1be18e81bd060e 0x2062077c4eb0241)))))) (q (q (q (q (q (w 0x9bc11c848700ca 0xa4194872300a6 0x19414a889680cb 0x2240b885ed0046) (w 0x7b4028802e8243 0xb0c1f58576805f 0x5c33b8455102e 0x540f0818101ba)) (q (w 0x56137838b00ba 0xe74173813f01a5 0x5e1fb82a306b6 0x16843bf874d0999) (w 0x1e1c2c585830a7a 0x114413783570862 0xbcc0d180170542 0x542f282950eb2))) (q (q (w 0x17ec415802f0b66 0x12942f885ed0052 0x8c20e81210112 0x2240b880b5023a) (w 0x5e4038088802b 0x172c43a8151016d 0xd42fa85f10266 0xfa423c8024805f)) (q (w 0xe741a980258e7e 0x5542e585f50216 0xd62f6849f0be6 0x19bc34785a108f5) (w 0xd405d83ad0a02 0x5542fa85ed0b96 0x2dc3e585fa806b 0x21d40c58175008e)))) (q (q (q (w 0x1794087827307d2 0x17b409985cb0432 0xd42fa85f10b6a 0x161a01ac807083a) (w 0xf7c38d83170892 0x11e408884cf099a 0x172c07080b904e6 0x20c183405d82aa)) (q (w 0xe7c1ef83bf054a 0x11e405d84cf073a 0x17cc05c827300ba 0x140c2d08551093e) (w 0x16cc05b87390a02 0x17b42e5815101c2 0xd40aa810b0be2 0xf94426402f805e))) (q (q (w 0x17b42f885f50bee 0x16cc0a585c2806b 0x143c04c84e501da 0x17c42fa841d0716) (w 0x17dc08984a50b6a 0xd405d85ed0bea 0x25c12f405d805e 0x73c015818b09c2)) (q (w 0x3c0fc84e90ace 0x16cc2b180fd008e 0x1394380804d00ae 0xb642f283e50132) (w 0x1742ff864b0432 0x17dc20e80350176 0x16d42f885f5005e 0xa2c2fd402b8bda))))) (q (q (w 0xd4c01483bf07ca 0xa42f885f5073a 0x10d43ad85b2806b 0x17c418b882b063e) (w 0xd405d8045009b 0x16d417e849f0be6 0xbc08e802b0bee 0xe7c1ad82ac8057)) (w 0x1442d94035873a 0x1e1c412858103f2 0x1ebc2188705084a 0x51883a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34458149404667973065760782),(1,118210050777247),(2,972895729495695495),(9,14021083914119762370589),(10,554659404363947973620892442655),(11,67707446821770992806273055),(12,1121523315909451977),(13,127008090284239),(14,616566985941942809087406628955),(15,132503030833198),(16,1080987070502142000),(17,136352328269855),(18,517963990430081053),(19,104580053358461655569883162),(20,1777779),(21,8523377660035230810143),(22,1121528813870252205),(23,8523409185232622403615),(24,1941675),(25,14698537099),(26,8523382169133892862102),(27,136354543034525),(28,14563901555),(29,1013428677844263113),(30,995415378846400626),(31,12765561280206010277919),(32,14563917939),(34,8265123232005831131158),(36,292766413452689425),(37,3579078226248617910328),(38,9187518993483929755729),(39,18136064221712409658892305),(40,186345023612156755078258612797760339245734751273345055),(41,9187564043225642967215),(45,29319808766378283138105373),(47,23575750664013640577925126),(48,1035921382314131502),(49,1013415479879073936),(50,75264524642081923037405243),(51,616566985868115293249096302707),(53,136354542641209),(55,532377689667644339495916265486),(56,8892199940522480312476),(58,968387731083411591),(60,102262232047643),(63,9187564043225643221106),(64,190772515782698),(65,75264487699076176057335889),(67,13577925162657395777615),(68,67707889606682459985420319),(69,66497856869814173953056908),(70,9187564043226314039467),(71,15386444716749303013405),(72,86744633824861753241231383),(73,1292595219824869423),(74,1008856350149009439),(76,10589399454699049672730),(77,777460801270952862130324717608),(78,15101075486),(83,6936818043812565958807),(84,9187514494833447551090),(85,1040449725315375251),(86,116010557792371),(88,869281600038428811),(89,85837127803408787347546131),(90,1753203),(91,113259361591311),(95,1121523315238363340),(96,117658348617751),(97,1121528813870309583),(98,8523413693780991525032),(99,7708187255898544153432273302593595),(100,1121523315909517519),(102,62567150477273188897382422),(106,5050916748231932685836004621418611),(107,14316258721599868043336),(109,65894464010804413272228039),(110,106695673542748772845740046),(115,409868251980709917),(119,2213875024314985824270),(120,981898531509198990),(121,1859771),(122,240185758052290522645981888529),(123,9187491979584224264337),(124,102814874558598),(125,8117553798961654112403),(126,3383643),(127,120407060603014),(129,127008090218582),(134,539789615453954977121853235222),(135,409871000759779357),(136,2213875024314985824278),(138,508963939007823951),(139,864777995981348893),(146,12953296912),(147,8892267506061763010702),(150,72544072590571531473723507),(153,1843357),(155,130870426123699379027410986),(160,3579078221850571399224),(161,15436882137),(169,981886983817388059),(171,132502829457542),(172,282281158963813853720190779439),(173,75264524642109966758838415),(174,69520097604860550063407238),(178,31131758528153741401669642),(179,4280153582442151272474),(180,3763315956463528132614),(181,75264524637605817912795250),(184,1884379),(185,69823509831548701609443443),(186,4169378541857157906458),(195,1040455770481967273),(196,131957033476281),(198,72845454887184323333021725),(201,102815948431406),(202,932341891634405515),(205,1080969476168613968),(207,8043748798918967836787),(208,3579078221850168516622),(211,1085460979356147758),(213,1103444035475300400),(214,72846267147486191104483442),(215,132503030603822),(216,1121528813870096557),(217,8892267494516890919078),(219,4888575760105759737261835827740816),(221,508960088569372719),(223,53332421566495),(224,1085462629361762350),(227,9187564043225038971025),(229,1080977172750106721),(230,8486475169637500330190),(232,1117015865775841339),(233,8486484172436359430303),(239,2398346971400487780369),(244,69823472938063306794721394),(248,842268247806033966),(250,1121502422705234089),(256,132506654875817),(265,6936818043812565958802),(269,616564264862611905650470617239),(272,940870701837821535947617566792),(286,1085491219147604110),(291,136901614207129),(292,1121523313761656947),(294,1121523315305160857),(295,9187523502581048737944),(301,11584965141593776865311),(314,436899197472956447),(322,226503757889592),(326,1121523315976298665),(330,1859699),(331,508957339790311471),(333,216059672625224),(341,34156139337708199907377169),(344,8043748803866770071667),(352,4206258514807782735890),(355,16443531378),(356,8560329705974532849870),(358,136903225057395),(361,34155069282443883503108113),(371,8117553794013985955987),(375,4169405563454921891869),(377,1040455773166362759),(380,75264118786712700137881800),(382,2031731),(385,114363102060679),(404,1121528813870317752),(410,118211661160562),(415,132506252378321),(417,1414163272303001647),(420,1884374),(423,1080981022584717456),(427,1121523865061326963),(428,8043753311868605218931),(430,9187564043226247241842),(432,981902930294153331),(435,9187519000082476769395),(436,569518312498392242719450267763),(439,1121523865396904051),(443,1035924683063902376),(450,75264487744117670493724786),(451,972895727683526770),(456,113813212414094),(468,1049465168827113642),(470,10552519497145680912406),(472,36271058496239748084465688),(479,9187564043225643245683),(487,1121523863517569138),(504,123709890977992),(507,121510733349021),(514,1121528813870080169),(519,1040449725315334286),(521,12322785372643577421855),(527,1121523315305357481),(528,8855486620552029077654),(531,1288061931101593614),(545,3579082724901046591502),(549,9187564043226247192749),(561,193528609906779),(565,132506722107595),(574,517963990497189917),(580,93469629595694),(581,1080969473349263407),(588,1884281),(593,1751966233396035670),(599,8892375602350840225838),(613,3357676757270472679438),(617,126034796753831389603258394),(622,68010046756633732484120590),(628,3547451),(635,932341891298746414),(637,3514653),(638,3547421),(639,3383583),(644,1765477032278147158),(646,2398346971951317467174),(650,1013423729169260689),(651,1085497266461343889),(652,193520556793944),(653,3481903),(659,3219811),(661,3383611),(664,1121502422705283248),(669,1585329197751689295),(670,3547457),(679,3383631),(680,3481935),(684,29319808829425378581012497),(685,190771777732688),(686,3394610782210705539086),(688,3514715),(690,2398342472749400956954),(694,8523413693780991524998),(695,932338592024764462),(706,508960089576005661),(708,792727003308638254),(715,486438792501616669),(717,3579064711049407315982),(718,486439341653450800),(720,3416445),(721,1085491219147350155),(725,3984911084076289835034),(726,8855139796093399326751),(730,119859249930267),(732,8855139767503949258778),(757,208914793332796),(797,842269349062525062),(800,114363102224523),(801,27505239328232134907518990),(803,1288079525166702606),(805,2031830),(806,2031846),(816,3514721),(823,3416379),(830,102815008776326),(834,3579078226248617910320),(839,3416411),(849,132506721845420),(851,7084382987553988771984),(855,1918659564040838266886),(857,1360119526213337102),(858,2398346971951317467150),(860,132505379938511),(874,9187491979034602627275),(881,119310837670039),(882,95667175546895),(887,127007620407462),(890,1121528813870252208),(891,1288079525166702614),(895,1040449725517127830),(896,1558298803491651610),(898,136904834941030),(900,3579064711049407315990),(905,981886983818403975),(908,75264635363109005894017224),(909,1121520017039089872),(913,1121530463808970968),(915,1884275),(922,75264524642109967228846280),(931,106115557032093),(937,208914994831452),(940,1121523315976626377),(945,1121530463808970936),(947,127008761258150),(948,1040450275608019079),(949,3579082725447916797974),(950,9187564043226314031272),(953,9187564043225576104141),(955,1040450275608092807),(956,1121523315238314134),(958,3357573160184586690577),(962,75264524642039040540418107),(964,1044962122311327951),(966,113809252556943),(970,1121528812595175628),(973,1040445326933483655),(978,4169432588352093806640),(983,1121523865262686420),(987,96768164479022),(990,3579078221850571399216),(991,968387729405624455),(993,2398346977998698528794),(998,43524908584347951105007663),(999,113809185431598),(1001,932356186829086859),(1002,1035924132972314758),(1008,96768432914478),(1010,972895730300936330),(1011,968387731083485319),(1012,136905372336297),(1013,1040455773166624934),(1014,127008760782983),(1015,1121528813870399654),(1017,193520556769309),(1020,8523413693231168536710),(1023,113260301246479),(1026,7932816108707785031814),(1027,1794162),(1028,968383331963191431),(1029,1532018),(1038,1558296054712623130),(1044,933978),(1045,131955220553809),(1046,1288072927291629590),(1048,106113543315537),(1049,114860718424669976130838554),(1053,508960090381475900),(1056,79172421296209),(1064,12482633771),(1074,12765583798204147130397),(1077,1085495068646301872),(1082,409870998880624654),(1092,927843787484307521),(1095,1013430327178821832),(1099,1121528813870399662),(1103,932332544376094855),(1104,968387730009702535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521993,get4 s2521993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x153c2c080870f5d 0x2c02885e50826 0xe7415082a506ca 0x10743b48035073e) (w 0x2d4028c04d0be2 0xbf4014802b0176 0x1daa02bc02f0bee 0x46a02ec0e107de)) (q (w 0x28407d82e705ee 0x1d1c1fb80b10016 0x1d6402e85cb01fe 0x17b408e8295000a) (w 0x16014841f009a 0x364153800d01a5 0xa6c1d883650a92 0xa9415e82ed0736))) (q (q (w 0x15441ba8413060a 0x374281840b081a 0x142f287ff105a 0x107408e838b00a2) (w 0x129401485f10056 0xbc2fb82fd009a 0xac40380b500ae 0x3600d80b4800b)) (q (w 0xbe002802b8052 0xdc009c0130b95 0x1f4c00540378bee 0x416a85e50f36) (w 0x11c1a983350996 0x201c20786ff0bea 0x107405d864b055e 0x62f6802f000a)))) (q (q (q (w 0x159c01b84630035 0x13fc337868f0b42 0x201c2fa86f70a02 0xbc00280010c96) (w 0xbc40340018bda 0x17d40a78094806f 0x4742f980c1006e 0x1e34420404d8bda)) (q (w 0xcd42fb85fb0b36 0xeec2da8773008e 0x2fc20786ff0746 0x2ec026801b100e) (w 0x136000802f000a 0x17d42f982750bd9 0x17dc0a4801280a3 0x19bc34785a100a2))) (q (q (w 0xdc2fa86f70a02 0x35a009c04d0bda 0x128c27f83270ace 0x17dc37b85fb0e12) (w 0xeec2fa85b50ee6 0x6c40380bf0746 0x129402680130716 0x1420e85ed0002)) (q (w 0x163938001805e 0xaac0924013900e 0x17941f284510b72 0x4c2da85f50bee) (w 0x6540ae402f8bf6 0x58c0ea8075039e 0x5141e78021016e 0x9cc0fa85cb0842))))) (q (q (q (q (w 0x19342fc849d04ce 0xd2404c8647008e 0xbc2fb85b50002 0x1f5201bc0130bea) (w 0x20ec0c585f100ea 0x191c02380370b56 0x41a485b50132 0x17d401785f707ca)) (q (w 0xbe2fd84510026 0x16842b382210a31 0x140427f83270646 0xbc05d811f008a) (w 0x17dc08e83e508a2 0x4c2da85f50bf6 0x424c85f9093a 0x74018846c805f))) (q (q (w 0x17d432687e906ee 0x7ec0008005100e 0x1a4093401d805e 0x1403c4031867a) (w 0x9c419280f4800b 0x6840ec81dd06e2 0x1df42ac855d01de 0x17940c785b30dca)) (q (w 0x204380403787ca 0x145c188844f05aa 0x11602387ff067a 0x1acc04f82db02c9) (w 0x1a3c28d825f0e02 0x140c0d282710cde 0x190c2ae80ef0a02 0xdc10180450c8e)))) (q (q (q (w 0x140b885f507ca 0x742f2818f0bf2 0x17dc0178001023a 0x7609980058bda) (w 0x21ac09381c90751 0xce400081fb0366 0x2ec013402f800a 0x167c28080fd075a)) (q (w 0xfa4139875309a6 0xec38c85cb090e 0xd242f681430bea 0x4002864d0bf6) (w 0x9e009801d02a6 0x5442fa85ad0be1 0x4c00e8027000a 0x2dc0a184dc804f))) (q (q (w 0x13a01bc5f50be2 0x172c2d9885104e6 0x9c01785e50bda 0xdc0028151003a) (w 0x4c00e815302a2 0x201a000c0050002 0xdda002c1710056 0x63c2f281fb00e2)) (q (w 0x6e40b740138316 0x9e0b685e4803b 0x812017c1b900f9 0x6642f240378372) (w 0x1360e485e4808b 0x1792027c0770bc9 0x70c2f24051838a 0x1760dc820680af)))))) (q (q (q (q (q (w 0x1792034c1b90d4d 0x6e42b640718fce 0x1de28a85e480eb 0x225a03ec1b90ed9) (w 0xa342f240818372 0x25617985e4810f 0x179204bc1b902ad 0x6e40624099830e)) (q (w 0x2de0e985e48163 0x179205cc1b70bc9 0x14c2f240bb8c76 0x23604685e480a7) (w 0x1792001c0030bc9 0x71c2f240c581aa 0x35e0ae85e481ab 0x1792018c0310bc9))) (q (q (w 0x20c42c2406580ca 0x102a06cc1310b96 0x2cc43287f30582 0x14bc27d85610cc2) (w 0x4c073825d05ae 0x9cc09a85c30e4e 0x4c42e580eb07de 0x175c2fb80d90bf6)) (q (w 0x40a009c5ed0002 0x23a059c3a3074a 0x15c42b3856909d2 0x17d400980b30fe6) (w 0x172c2fb85ed000a 0x175c09a85c30262 0x1f406240058002 0x80414a803905fa)))) (q (q (q (w 0x4c40e58171100e 0x42eb8139000a 0x156c40e40138bee 0x4c2fa80eb07ce) (w 0x16cc00285f1063e 0x17dc09881390b96 0x1600085ed0bae 0x17d407583e902e9)) (q (w 0x17d423e80248027 0x404e8004804b 0x160c5856e8003 0x198429a859f018d) (w 0xc201cc52f0a56 0x1c4c44f4031835e 0xf943c2407d8606 0x32c1df839c811f))) (q (q (w 0x42f7409d8786 0xabc1c880be8167 0x3160f4801a817f 0x31e00080230bad) (w 0x32e40381d10be9 0x36600082fd0bda 0xfa030c0d700c1 0x3f402f825b013e)) (q (w 0x167c0c8800f09d2 0x17ac2d586470b4e 0x3341f280490122 0x5c422885f50b6a) (w 0x17dc2fd87270602 0x17bc2f6826f0bae 0x1ef4414400f8002 0x1f3c2d981ed0656))))) (q (q (q (q (w 0x17b42fd85f7001e 0x3e39380010bde 0x169a01fc18b0135 0x167426881e7026e) (w 0x62c137845107ca 0x17dc40385f5016e 0x42f785ed0bf6 0xac007c00f0e4e)) (q (w 0x16cc195819a80bf 0x20a2048c5fb0002 0x1f3c05f85f3037e 0x3c02f85f70122) (w 0x62c09b400f81b2 0x169c0ea81e709ee 0x11441f285eb0b3a 0x175c40385f504de))) (q (q (w 0x17b42fd85f7001e 0x3e02f80010bde 0x165c2d982d500ed 0x114402481710bea) (w 0x17ec09985cb01c2 0x3c00085ef0bda 0x7b4228859c80bf 0x4ec2fa85b307d2)) (q (w 0x1c9c02f85d7100e 0x17b42fd81330b96 0x17e00780010bde 0x1dc19d86d5111d) (w 0x12408b85b30bea 0x38406480190be6 0x172c02f85d70046 0x42f7800f0266)))) (q (q (q (w 0xac02f40198bda 0x16ac002859c80bf 0x17d422880eb07d2 0x9b400c805f100e) (w 0x17b42fd81330b96 0x1600780010bde 0x16cc39380790091 0x42f780050062)) (q (w 0x2a435c400f8bda 0x964030820b0c82 0xf941a4803900e2 0x17bc2f6826f0bea) (w 0x13c326818b0002 0x175c3938807016e 0x18200cc005001e 0xce409985a300fa))) (q (q (w 0x201c05b80190bee 0x3c2eb804f0e4e 0x66015800f800a 0x14018c08f1051) (w 0x6400785ed0bde 0x12600085d70046 0x1fc23583c90171 0x17dc19c813310d6)) (q (w 0x8c38280d50092 0x1422e80010bae 0x8e00c800f083a 0x1262f6800103a1) (w 0x8f42e582d50319 0x12202fc3390266 0x17d402f85f7011e 0x64011804f100e))))))) (q (q (q (q (q (q (w 0x42f785ed001e 0xac3264005800a 0x3e00085ed0196 0x17cc00d83b30189) (w 0x31c32684970936 0x17ba007c5ff001e 0x17ec00085ed0376 0x21443e14019800a)) (q (w 0x4cc2e5826d01c2 0x17ec0f080190bee 0x142eb85ed0bde 0xe412e40198002) (w 0x9bc2fa85b507ca 0x42f78727100e 0x14428800f0bda 0xc414a80808047))) (q (q (w 0x17bc00280230057 0x8e00785ed0002 0x15405e823b0d5d 0x15940eb81db00b2) (w 0x21443e180ef0222 0x77c2d9814d0b86 0x4cc2e5826d01c2 0x175c00c80230bee)) (q (w 0x1400085ef0bda 0x1cc06887be8033 0x17dc0dd85fa8047 0x1400085ef0bda) (w 0x1ae417083108063 0xd0c10580a90f2a 0x17d41f280390e4e 0x30c137806d0066)))) (q (q (q (w 0x75c01c809a8067 0x12c34283e502f6 0xe1c40383a30bea 0x8c019800b0e4e) (w 0xd22019c26f0186 0x17dc42880330056 0x1400085ef0bda 0xae00780310032)) (q (w 0xd240a1803b0e31 0x17b42fd81e10356 0xac00280010bde 0x1b402f4031801e) (w 0x8c1c385f50016 0x17b41a48143100e 0xac00c80010bde 0x2d2011c7270062))) (q (q (w 0x3c01580230192 0x5dc00881688063 0x14340ac80e501d2 0x9b442887c30d6a) (w 0x17ec09985cb03c2 0x1400085ef0bda 0xc40158023083a 0x5fc16387ee8023)) (q (w 0x4ec03480370ec6 0xce422586f50062 0x401580230022 0x1600c800f000a) (w 0x17bc2eb80150bed 0x175a007c0050002 0x1400085ef002e 0x4bc0e5400f801e))))) (q (q (q (q (w 0x17dc00780050122 0xe1401e80f6801f 0x44041819a8023 0x3c0008349007a) (w 0x19340b88727000a 0x201c13680128023 0x4cc2f882fd0b96 0x1400085ef0bda)) (q (w 0x1c6a009c5fb001e 0x1de401a83f10682 0x1c6c1a082e6802f 0x53400b83f101a6) (w 0xa5404a8759004a 0x14014849f0be6 0x172c2f680110026 0xbba00bc00f0266))) (q (q (w 0xe2c2848527082e 0x4cc2e584a5083a 0x6408b85f28033 0x16cc00b88070bea) (w 0x172c13680e105a6 0x17b409985f10bae 0x4c00280010bde 0x109a008c011001e)) (q (w 0x1ffc2e5826d0126 0x17bc2f681330bae 0x3c00880050002 0x3e007813b0bf6) (w 0x1400088890bdd 0x201a007c5fb001e 0x404485f7002a 0x6b2008c0b3000a)))) (q (q (q (w 0x12741a48807007a 0x4400780050bf2 0xd2400880c70776 0x19405940138bae) (w 0xa1200ac00f0bda 0x109c19484ff0472 0x1ffc2e5802904da 0x42f785ed0266)) (q (w 0x31c00a800f000a 0x18a00bc0110026 0xf2421a8001095e 0x3c1ae833f00fe) (w 0x9bc0864019818e 0x4cc060880710a2 0x6400085ef0bda 0xcfc03f83bb0792))) (q (q (w 0x31c008801706ba 0x462eb800f0026 0x4e17e80150e4d 0x10b4377809d056d) (w 0x9340b1801d005a 0x1c8c1188435000a 0x5600780290652 0x5412781850fd1)) (q (w 0x439384350652 0x3c17e80110026 0x1ddc39340138052 0x4424f80290be6) (w 0x5640380138026 0x43c07e85a11065 0xa3c29a853707d2 0x542fa80eb00d6)))))) (q (q (q (q (q (w 0x17c409985cb04da 0x1400085ef0bda 0x1f8200bc0d90022 0x7540bd81e5007e) (w 0x110c0a087bd008e 0xe409785b3063e 0x4416c83e504de 0x42f78013002e)) (q (w 0x17dc00285f10bda 0x1f3200cc0150bea 0x42f78011025e 0x17dc00285f10bda) (w 0x6600c80150bea 0x46420580850b65 0x13f42b381a70522 0x3f40c588510a7a))) (q (q (w 0xb6440e805b0ac6 0x542fa83e701d6 0x17dc00c85cb04da 0x42f78011001e) (w 0x4600285f10bda 0xcfc1ae816b0691 0x40c685ee8033 0xb6409985cb0bda)) (q (w 0x142f880150bea 0x4c00b80110032 0x162638001801e 0x2007c20f0001) (w 0x9f4000401184f2 0x5608480008027 0x200bc1070001 0x98c0004019820a)))) (q (q (q (w 0x8e0808000803b 0x2012c2650001 0x984000402b9016 0xce0c980008063) (w 0x201ac0450001 0x65c000403784f6 0xee13f80008073 0x201ec67d0001)) (q (w 0x84c000403f814e 0x1260f88000808b 0x2025c0f90001 0x2ec000404f880a) (w 0xe001800080ab 0xaa000c0f30001 0xdc02240598e4e 0xd841b481cc806f))) (q (q (w 0x1141c08718808b 0x1161dd8361039a 0xa7c1b782cb06b1 0xeec02282f90e36) (w 0x5c00a800a808b 0x56020839c8017 0xabc3f5804d01e1 0x164020801a802f)) (q (w 0x13617e802a8037 0x2d202dc0950169 0x16414a8005002e 0x12dc0518236802f) (w 0x2d4007839f0742 0xa5404381630852 0x16402680310066 0xb241c980ae80bf))))) (q (q (q (q (w 0x109425e84c1046a 0x21c0b1800f00be 0xcc02c804d052a 0x12dc1ac80b480bf) (w 0x58c24880050852 0xcc02c8295010e 0x1b8c2604061809a 0x28411b8061084a)) (q (w 0x58c018800f00be 0xcc02c8295010e 0xe7a02fc017009a 0xd5a030c4290312) (w 0xd7c030842501b6 0x1f92030c367015e 0x86a031c4290312 0x17cc0308063084a))) (q (q (w 0x17c123822f093e 0x14c4002800f006a 0xa5404381630062 0x5c026803300b2) (w 0x17dc08a85f0801f 0x10c04583df0bf6 0xa540438163028e 0x10e0198059009a)) (q (w 0x17d42e588750be1 0x1bc2fb405f8bae 0x175c1af85fb0be2 0x17c0a380430546) (w 0x10c4152804700f6 0x1d9c21787b70ff2 0xc400b800f0856 0xa5402a8035000a)))) (q (q (q (w 0x2fc05a400f80b2 0x1640078051009a 0x17dc1f287a4802f 0x7542fd85f50be2) (w 0x51c0a482088063 0x10e23a8166806b 0x17c417783e901c6 0x175c028c5f50b96)) (q (w 0x1401885fb006a 0x15c2158431002e 0x13414a8087001e 0x162007c03300b2) (w 0x74007829500b6 0x5cc09680d2801f 0x6e00d80b4802f 0x2d200ec041097d))) (q (q (w 0x9401f80ad002a 0xa5404c81630076 0x12200ac00f00b2 0x17c42d68875008e) (w 0x175c0b185f50b96 0x16400a82950132 0x5600d8005001e 0x9411582250039)) (q (w 0x3c00a804d0026 0x175c02885fa8027 0x4e002801b0026 0x2c05a80ab002d) (w 0x560098059052a 0x17c41f4804305dd 0x175c2fd85f50b96 0x37c00a800b0096)))))))) (q (q (q (q (q (w 0x43f6400b8026 0x3c00580270912 0x1622000c02b00b2 0x1cd4033803f014a) (w 0x7c0e082cd02b6 0x13c0b1802d0362 0x1640158295011a 0x1a8c02080528017)) (q (w 0xac21a800b02c2 0x602c804d0002 0xac00080030169 0xe00885308003) (w 0x1fac3c481830161 0x20ac06e853a8017 0x17cc2e581330bee 0x142fa849f10ea))) (q (q (w 0x3e2f880290bf6 0xa54007808105f9 0x175c39380010ffe 0x363938029001a) (w 0x67a007c2b5033d 0x8c01e82b501a2 0x9dc14b40118032 0x172c2fd83ef0027)) (q (w 0x409785f70bde 0xbc4024015801a 0x8200bc00d0002 0x54000848b000a) (w 0x17cc0088726802b 0x3441584011893e 0x7604080008037 0xbf400a82950e4e)))) (q (q (q (w 0x344404819e802b 0x1c9a003c005000e 0x7e000829500ea 0x3440118019001d) (w 0x7600e82fc801f 0xe02e800302c5 0xda010c0390492 0x924010800302c2)) (q (w 0x409c801705fa 0xa5400e8015001a 0x4e401740038e4e 0xc00480cf0256) (w 0x2d400a800d0002 0x1e003800c8007 0xf4001c0b50006 0x3c3934009801a))) (q (q (w 0x2d4004800d0006 0xc450801e8007 0x6c01e4009801a 0xc00680090032) (w 0x4ec0064003816a 0xd3c38d40098006 0x3e1dd836f06ae 0x17d438283e90025)) (q (w 0x107400785ef0b96 0xc0008005008a 0x25c3f78726800b 0x240008295000a) (w 0x2d4001813305fa 0xa540058726800b 0x1c05a80050002 0x4f40064001816a))))) (q (w 0x3400880010006 0x56 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h27 h59 h80 h91 h95 h117 h125 h126 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u53 := (R (R (R Z4045 u27 27) u91 91) u117 117)
  have u62 := (R (R (R Z4049 u27 27) u91 91) u126 126)
  have good : Claims4 f s2521993 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1226,(R Z2378 u126 126),Z4050⟩,⟨Z351,Z1538,(R u125 Z2944 125),Z351⟩,⟨Z656,Z1958,Z3462,Z656⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3826,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1306 18),Z2623,Z4131⟩,⟨(R u65 Z434 65),(R u98 Z1739 98),(R u63 (R u59 Z3035 59) 63),(R u65 Z434 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2021,Z3553,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),(R (R Z2222 u111 111) u123 123),Z3874,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z272 u2 2),Z1413,Z2691,(R Z272 u2 2)⟩,⟨Z519,(R u34 Z1810 34),(R (R Z3122 u123 123) u128 128),Z519⟩,⟨(R u80 Z815 80),Z2052,Z3632,(R u80 Z815 80)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2258,Z3916,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z329,(R u125 Z1482 125),(R (R Z2881 u55 55) u64 64),Z329⟩,⟨Z621,Z1882,Z3327,Z621⟩,⟨(R u82 Z910 82),Z2096,Z3739,(R u82 Z910 82)⟩,⟨Z1191,Z2330,Z3972,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1234,(R (R (R Z2458 u16 16) u47 47) u64 64),Z4067⟩,⟨(R Z378 u16 16),(R Z1551 u126 126),(R u62 Z2966 62),(R Z378 u16 16)⟩,⟨Z664,(R (R Z1984 u47 47) u55 55),Z3488,Z664⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3831,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z201 1),(R u82 Z1322 82),(R (R Z2641 u119 119) u123 123),(R u1 Z201 1)⟩,⟨(R u65 Z447 65),Z1777,(R u59 Z3074 59),(R u65 Z447 65)⟩,⟨(R u80 Z755 80),Z2029,Z3582,(R u80 Z755 80)⟩,⟨(R u82 Z1103 82),Z2236,Z3881,(R u82 Z1103 82)⟩⟩,⟨⟨Z302,Z1438,(R u53 Z2710 53),Z302⟩,⟨Z543,(R u98 Z1827 98),(R (R u125 (R Z3175 u117 117) 125) u126 126),Z543⟩,⟨(R u80 Z819 80),Z2056,Z3644,(R u80 Z819 80)⟩,⟨Z1167,Z2268,Z3940,Z1167⟩⟩,⟨⟨Z336,Z1501,Z2904,Z336⟩,⟨Z626,(R (R Z1903 u97 97) u117 117),Z3339,Z626⟩,⟨(R (R Z941 u17 17) u27 27),(R Z2111 u97 97),Z3759,(R (R Z941 u17 17) u27 27)⟩,⟨Z1199,(R u62 Z2339 62),Z4025,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1282 u81 81) u91 91),(R u80 Z2474 80),Z4104⟩,⟨(R u80 Z399 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z3007,(R u80 Z399 80)⟩,⟨Z670,(R (R Z2008 u111 111) u119 119),Z3496,Z670⟩,⟨(R u53 Z1043 53),(R u59 Z2186 59),Z3850,(R u53 Z1043 53)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1329 82),Z2647,(R u65 Z226 65)⟩,⟨Z459,Z1790,(R u59 Z3081 59),Z459⟩,⟨(R u80 Z806 80),Z2041,Z3596,(R u80 Z806 80)⟩,⟨(R u82 Z1113 82),Z2247,Z3900,(R u82 Z1113 82)⟩⟩,⟨⟨Z309,(R Z1443 u91 91),(R u62 (R u53 Z2755 53) 62),Z309⟩,⟨Z556,(R u98 Z1839 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z556⟩,⟨(R u80 Z823 80),Z2063,Z3684,(R u80 Z823 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3949,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z343,(R u62 Z1507 62),(R (R Z2910 u119 119) u128 128),Z343⟩,⟨Z639,(R u98 Z1932 98),Z3399,Z639⟩,⟨(R (R Z967 u81 81) u91 91),(R u34 Z2119 34),Z3764,(R (R Z967 u81 81) u91 91)⟩,⟨Z1211,Z2356,(R (R Z4038 u27 27) u91 91),Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1293 18),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4121⟩,⟨(R u1 Z421 1),(R (R Z1654 u95 95) u128 128),(R u63 (R u59 Z3023 59) 63),(R u1 Z421 1)⟩,⟨(R Z695 u16 16),Z2013,Z3538,(R Z695 u16 16)⟩,⟨Z1063,Z2211,Z3858,Z1063⟩⟩,⟨⟨(R u65 Z237 65),Z1394,Z2680,(R u65 Z237 65)⟩,⟨(R Z509 u66 66),(R Z1795 u97 97),Z3117,(R Z509 u66 66)⟩,⟨(R u80 Z811 80),Z2045,Z3617,(R u80 Z811 80)⟩,⟨Z1129,Z2254,Z3906,Z1129⟩⟩,⟨⟨Z317,(R (R Z1469 u31 31) u61 61),(R (R (R Z2801 u114 114) u117 117) u126 126),Z317⟩,⟨Z565,(R u53 Z1866 53),Z3319,Z565⟩,⟨(R u18 Z891 18),(R Z2088 u33 33),Z3726,(R u18 Z891 18)⟩,⟨Z1185,Z2307,Z3965,Z1185⟩⟩,⟨⟨Z347,Z1527,(R u59 Z2916 59),Z347⟩,⟨Z650,(R u98 Z1942 98),Z3452,Z650⟩,⟨(R u18 Z974 18),(R u34 Z2134 34),Z3800,(R u18 Z974 18)⟩,⟨Z1216,Z2364,(R (R Z4044 u27 27) u91 91),Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1228,(R Z2379 u126 126),Z4053⟩,⟨Z356,Z1540,(R u125 Z2955 125),Z356⟩,⟨Z658,(R (R Z1979 u47 47) u55 55),Z3464,Z658⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3827,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1311,Z2624,Z4137⟩,⟨(R u65 Z441 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u59 (R Z3042 u27 27) 59),(R u65 Z441 65)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2025,Z3560,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),Z2223,Z3875,(R u18 Z1081 18)⟩⟩,⟨⟨Z288,(R Z1418 u27 27),(R Z2696 u114 114),Z288⟩,⟨Z525,(R u34 Z1813 34),(R u127 (R u125 Z3162 125) 127),Z525⟩,⟨(R u80 Z816 80),Z2053,Z3633,(R u80 Z816 80)⟩,⟨Z1156,Z2259,(R (R Z3923 u27 27) u91 91),Z1156⟩⟩,⟨⟨Z330,(R u125 Z1493 125),(R (R Z2883 u55 55) u64 64),Z330⟩,⟨Z622,Z1893,Z3328,Z622⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2102,Z3741,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1192,Z2331,Z3977,Z1192⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1235,(R (R (R Z2459 u16 16) u47 47) u64 64),Z4069⟩,⟨(R u80 Z384 80),(R (R Z1627 u16 16) u31 31),(R Z2989 u50 50),(R u80 Z384 80)⟩,⟨Z667,Z1991,Z3489,Z667⟩,⟨Z1023,Z2170,Z3832,Z1023⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),(R (R Z2642 u119 119) u123 123),(R u1 Z205 1)⟩,⟨(R u65 Z450 65),Z1778,(R u59 Z3075 59),(R u65 Z450 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z2031,Z3589,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2240,Z3895,(R u82 Z1107 82)⟩⟩,⟨⟨Z305,Z1439,(R (R (R u53 Z2721 53) u55 55) u61 61),Z305⟩,⟨Z545,(R u98 Z1828 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z545⟩,⟨(R u80 Z820 80),Z2057,Z3651,(R u80 Z820 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2271,(R (R Z3944 u27 27) u91 91),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z340,Z1502,(R (R Z2906 u119 119) u128 128),Z340⟩,⟨Z628,Z1905,Z3373,Z628⟩,⟨Z950,(R Z2112 u97 97),Z3761,Z950⟩,⟨Z1200,(R u62 Z2341 62),Z4030,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1285 u81 81) u91 91),(R u80 Z2476 80),Z4105⟩,⟨(R u1 Z408 1),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z3016 u114 114) u126 126),(R u1 Z408 1)⟩,⟨Z671,(R (R Z2009 u111 111) u119 119),Z3500,Z671⟩,⟨Z1051,Z2198,Z3852,Z1051⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1332 82),(R Z2671 u50 50),(R u65 Z231 65)⟩,⟨Z460,Z1791,Z3091,Z460⟩,⟨(R u80 Z807 80),Z2042,Z3613,(R u80 Z807 80)⟩,⟨(R u82 Z1114 82),Z2250,(R (R Z3901 u27 27) u91 91),(R u82 Z1114 82)⟩⟩,⟨⟨Z310,(R Z1445 u91 91),(R u62 (R u53 Z2762 53) 62),Z310⟩,⟨(R Z559 u91 91),Z1850,(R u62 (R Z3202 u61 61) 62),(R Z559 u91 91)⟩,⟨(R u80 Z824 80),Z2064,Z3688,(R u80 Z824 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3951,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z344,(R u62 Z1510 62),Z2912,Z344⟩,⟨Z645,(R u98 Z1936 98),Z3424,Z645⟩,⟨(R (R Z969 u81 81) u91 91),(R u34 Z2125 34),Z3767,(R (R Z969 u81 81) u91 91)⟩,⟨Z1212,Z2357,(R (R Z4039 u27 27) u91 91),Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1297 18),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4122⟩,⟨(R u1 Z423 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u59 Z3024 59) 63),(R u1 Z423 1)⟩,⟨Z722,Z2016,Z3540,Z722⟩,⟨(R (R Z1071 u81 81) u117 117),(R (R Z2217 u111 111) u123 123),Z3866,(R (R Z1071 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1406,Z2681,(R u65 Z239 65)⟩,⟨Z512,(R Z1796 u97 97),(R (R Z3118 u123 123) u128 128),Z512⟩,⟨(R u80 Z812 80),Z2046,Z3618,(R u80 Z812 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2255,Z3908,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z318,(R (R Z1470 u31 31) u61 61),(R (R (R Z2804 u114 114) u117 117) u126 126),Z318⟩,⟨(R u80 Z597 80),(R u53 Z1872 53),Z3321,(R u80 Z597 80)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2091,Z3733,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1187,(R u125 Z2319 125),Z3966,Z1187⟩⟩,⟨⟨Z348,Z1528,Z2922,Z348⟩,⟨Z651,(R u98 Z1943 98),Z3456,Z651⟩,⟨(R u18 Z981 18),(R u34 Z2137 34),Z3801,(R u18 Z981 18)⟩,⟨Z1217,Z2368,(R (R Z4046 u27 27) u91 91),Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1229,(R Z2380 u126 126),Z4055⟩,⟨Z369,(R Z1549 u126 126),(R Z2962 u123 123),Z369⟩,⟨Z660,(R (R Z1982 u47 47) u55 55),Z3465,Z660⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3829,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1316 82),Z2630,Z4165⟩,⟨(R u65 Z443 65),Z1746,Z3071,(R u65 Z443 65)⟩,⟨(R u80 Z751 80),Z2026,Z3561,(R u80 Z751 80)⟩,⟨(R u18 Z1087 18),Z2230,Z3878,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z299 u66 66),Z1433,(R Z2697 u114 114),(R Z299 u66 66)⟩,⟨(R Z536 u27 27),(R u34 Z1815 34),(R u127 (R u125 Z3163 125) 127),(R Z536 u27 27)⟩,⟨(R u80 Z817 80),Z2054,Z3639,(R u80 Z817 80)⟩,⟨Z1158,Z2261,Z3928,Z1158⟩⟩,⟨⟨Z333,(R Z1494 u95 95),(R (R Z2884 u55 55) u64 64),Z333⟩,⟨Z624,(R (R Z1899 u97 97) u117 117),Z3335,Z624⟩,⟨Z924,Z2103,Z3756,Z924⟩,⟨Z1196,(R u62 Z2332 62),(R (R Z4017 u27 27) u91 91),Z1196⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1259 u17 17) u27 27),(R (R (R Z2460 u16 16) u47 47) u64 64),Z4070⟩,⟨(R u80 Z387 80),(R (R Z1628 u31 31) u64 64),Z2994,(R u80 Z387 80)⟩,⟨Z668,(R (R Z2005 u111 111) u119 119),Z3493,Z668⟩,⟨(R u53 Z1032 53),(R u59 Z2173 59),Z3848,(R u53 Z1032 53)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1325 82),(R (R Z2645 u119 119) u123 123),(R u1 Z211 1)⟩,⟨(R u65 Z452 65),Z1780,(R u59 Z3079 59),(R u65 Z452 65)⟩,⟨(R u80 Z804 80),Z2039,Z3591,(R u80 Z804 80)⟩,⟨(R u82 Z1108 82),Z2241,Z3896,(R u82 Z1108 82)⟩⟩,⟨⟨Z307,Z1440,(R (R (R u53 Z2724 53) u55 55) u61 61),Z307⟩,⟨Z547,(R u98 Z1836 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z547⟩,⟨(R u80 Z821 80),Z2059,Z3661,(R u80 Z821 80)⟩,⟨(R Z1178 u119 119),Z2275,Z3945,(R Z1178 u119 119)⟩⟩,⟨⟨Z341,Z1503,(R (R Z2907 u119 119) u128 128),Z341⟩,⟨Z633,(R u34 Z1910 34),Z3385,Z633⟩,⟨Z962,(R Z2115 u97 97),Z3762,Z962⟩,⟨Z1202,(R u62 Z2343 62),(R (R Z4034 u27 27) u91 91),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1288,(R (R Z2482 u111 111) u128 128),Z4110⟩,⟨(R u1 Z417 1),(R (R Z1632 u16 16) u64 64),(R (R Z3017 u114 114) u126 126),(R u1 Z417 1)⟩,⟨(R Z692 u16 16),(R (R Z2010 u111 111) u119 119),Z3505,(R Z692 u16 16)⟩,⟨Z1052,Z2200,Z3854,Z1052⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1334 82),Z2678,(R u65 Z232 65)⟩,⟨Z491,Z1792,(R Z3097 u64 64),Z491⟩,⟨(R u80 Z809 80),Z2043,Z3614,(R u80 Z809 80)⟩,⟨(R u82 Z1115 82),Z2252,Z3902,(R u82 Z1115 82)⟩⟩,⟨⟨Z314,Z1447,(R u62 Z2767 62),Z314⟩,⟨(R Z562 u91 91),Z1852,Z3317,(R Z562 u91 91)⟩,⟨(R u80 Z825 80),Z2076,Z3697,(R u80 Z825 80)⟩,⟨Z1182,(R (R Z2300 u47 47) u61 61),Z3952,Z1182⟩⟩,⟨⟨Z345,(R u62 Z1513 62),(R u59 Z2914 59),Z345⟩,⟨Z646,(R u98 Z1937 98),Z3445,Z646⟩,⟨(R u18 Z971 18),(R u34 Z2128 34),Z3794,(R u18 Z971 18)⟩,⟨Z1213,Z2359,(R (R Z4040 u27 27) u91 91),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1299 18),Z2594,Z4124⟩,⟨(R u1 Z424 1),(R u98 Z1735 98),(R u63 (R u59 Z3029 59) 63),(R u1 Z424 1)⟩,⟨Z724,Z2019,Z3542,Z724⟩,⟨(R (R Z1072 u81 81) u117 117),(R (R Z2219 u111 111) u123 123),Z3868,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z244,Z1407,Z2682,Z244⟩,⟨Z513,(R u34 Z1801 34),(R (R Z3119 u123 123) u128 128),Z513⟩,⟨(R u80 Z813 80),Z2047,Z3619,(R u80 Z813 80)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2256,Z3909,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R (R Z1471 u31 31) u61 61),Z2859,Z320⟩,⟨(R u80 Z608 80),(R Z1874 u33 33),Z3324,(R u80 Z608 80)⟩,⟨(R u82 Z906 82),Z2093,Z3735,(R u82 Z906 82)⟩,⟨Z1188,(R Z2324 u111 111),Z3969,Z1188⟩⟩,⟨⟨Z349,Z1532,(R u59 Z2928 59),Z349⟩,⟨Z652,(R u98 Z1948 98),Z3458,Z652⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3806,(R u18 Z985 18)⟩,⟨Z1218,Z2370,(R (R Z4047 u27 27) u91 91),Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1231,Z2435,Z4061⟩,⟨(R Z377 u16 16),(R Z1550 u126 126),Z2965,(R Z377 u16 16)⟩,⟨Z663,(R (R Z1983 u47 47) u55 55),Z3467,Z663⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3830,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1319 82),Z2636,(R Z188 u66 66)⟩,⟨(R u65 Z446 65),(R Z1770 u33 33),(R u59 Z3073 59),(R u65 Z446 65)⟩,⟨(R u80 Z752 80),Z2028,Z3568,(R u80 Z752 80)⟩,⟨(R u18 Z1095 18),Z2235,Z3879,(R u18 Z1095 18)⟩⟩,⟨⟨Z300,Z1436,(R Z2699 u114 114),Z300⟩,⟨Z542,(R u98 Z1826 98),(R u127 (R u125 Z3166 125) 127),Z542⟩,⟨(R u80 Z818 80),Z2055,Z3641,(R u80 Z818 80)⟩,⟨Z1161,Z2266,Z3930,Z1161⟩⟩,⟨⟨Z334,Z1500,Z2898,Z334⟩,⟨Z625,(R (R Z1901 u97 97) u117 117),Z3337,Z625⟩,⟨Z936,Z2106,Z3758,Z936⟩,⟨Z1197,Z2333,Z4019,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1267,(R (R Z2461 u16 16) u64 64),Z4075⟩,⟨(R u80 Z388 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2995,(R u80 Z388 80)⟩,⟨Z669,(R Z2006 u111 111),Z3495,Z669⟩,⟨(R u53 Z1038 53),(R u59 Z2180 59),Z3849,(R u53 Z1038 53)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1328 82),(R (R Z2646 u119 119) u123 123),(R u1 Z212 1)⟩,⟨Z455,Z1789,(R u59 Z3080 59),Z455⟩,⟨(R u80 Z805 80),Z2040,Z3595,(R u80 Z805 80)⟩,⟨(R u82 Z1109 82),Z2242,Z3897,(R u82 Z1109 82)⟩⟩,⟨⟨Z308,(R Z1441 u91 91),Z2753,Z308⟩,⟨Z551,(R u98 Z1837 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z551⟩,⟨(R u80 Z822 80),Z2060,Z3680,(R u80 Z822 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2276,Z3946,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z342,(R u62 Z1504 62),(R (R Z2909 u119 119) u128 128),Z342⟩,⟨Z634,(R u34 Z1917 34),Z3395,Z634⟩,⟨(R (R Z964 u81 81) u91 91),(R Z2116 u97 97),Z3763,(R (R Z964 u81 81) u91 91)⟩,⟨Z1210,(R u62 Z2345 62),(R (R Z4035 u27 27) u91 91),Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1290 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4112⟩,⟨(R u1 Z420 1),(R u80 Z1649 80),(R u63 (R u59 Z3019 59) 63),(R u1 Z420 1)⟩,⟨(R Z694 u16 16),Z2011,Z3536,(R Z694 u16 16)⟩,⟨Z1057,Z2205,Z3857,Z1057⟩⟩,⟨⟨(R u65 Z233 65),Z1337,Z2679,(R u65 Z233 65)⟩,⟨(R Z507 u66 66),(R Z1794 u97 97),Z3111,(R Z507 u66 66)⟩,⟨(R u80 Z810 80),Z2044,Z3615,(R u80 Z810 80)⟩,⟨(R u82 Z1120 82),Z2253,Z3903,(R u82 Z1120 82)⟩⟩,⟨⟨Z315,Z1455,(R u62 Z2768 62),Z315⟩,⟨(R Z564 u91 91),(R u53 Z1860 53),Z3318,(R Z564 u91 91)⟩,⟨(R u80 Z828 80),Z2083,Z3703,(R u80 Z828 80)⟩,⟨Z1184,(R (R Z2302 u47 47) u61 61),(R (R Z3964 u27 27) u91 91),Z1184⟩⟩,⟨⟨Z346,(R u62 Z1516 62),(R u59 Z2915 59),Z346⟩,⟨Z648,(R u98 Z1938 98),Z3451,Z648⟩,⟨(R u18 Z972 18),(R u34 Z2131 34),Z3799,(R u18 Z972 18)⟩,⟨Z1215,Z2362,(R (R Z4041 u27 27) u91 91),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1303 18),(R u59 Z2603 59),Z4129⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),(R u63 (R u59 Z3030 59) 63),(R u1 Z426 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2020,Z3543,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1074 u81 81) u117 117),(R (R Z2221 u111 111) u123 123),Z3873,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨Z247,Z1411,Z2690,Z247⟩,⟨Z517,(R u34 Z1802 34),(R (R Z3120 u123 123) u128 128),Z517⟩,⟨(R u80 Z814 80),Z2051,Z3620,(R u80 Z814 80)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2257,Z3914,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z323,(R (R Z1473 u31 31) u61 61),(R (R Z2880 u55 55) u64 64),Z323⟩,⟨Z618,Z1880,Z3325,Z618⟩,⟨(R u82 Z907 82),Z2094,Z3738,(R u82 Z907 82)⟩,⟨Z1190,Z2329,Z3971,Z1190⟩⟩,⟨⟨Z350,Z1534,(R u125 Z2943 125),Z350⟩,⟨Z653,(R u98 Z1949 98),Z3460,Z653⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3808,(R u82 Z997 82)⟩,⟨Z1223,(R Z2376 u126 126),(R (R Z4048 u27 27) u91 91),Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
