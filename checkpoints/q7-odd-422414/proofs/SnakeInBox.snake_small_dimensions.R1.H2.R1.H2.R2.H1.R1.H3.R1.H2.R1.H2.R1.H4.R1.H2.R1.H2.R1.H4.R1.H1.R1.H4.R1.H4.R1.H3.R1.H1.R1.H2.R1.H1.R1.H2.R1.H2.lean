import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 548871) (lf 132503030800529) (lf 53332555817037) (lf 3162419)) (node (lf 1187857) (lf 68723570860077) (lf 62129454243881) (lf 131951596797976)) (node (lf 50029859659795) (lf 129207314768011) (lf 4722875450107926216784) (lf 14630469678)) (node (lf 98967590600866) (lf 133604958691475) (lf 136905574121688) (lf 15435874405))) (node (node (lf 13355786375) (lf 7852204085) (lf 1135028616763703500) (lf 3277145)) (node (lf 3422773267) (lf 614467) (lf 1117024664621220008) (lf 131951865233436)) (node (lf 121508719730837) (lf 15906611405) (lf 4501537042520553046098) (lf 15704342586)) (node (lf 12416524455) (lf 16443482325) (lf 2072701) (lf 138554572243056))) (node (node (lf 11476770955) (lf 12416508055) (lf 4722803383716721393696) (lf 3342711)) (node (lf 117108525703317) (lf 127007083520135) (lf 62129722712141) (lf 16107044894)) (node (lf 35736342749209) (lf 114363102478478) (lf 112434528969722038816768052) (lf 13825065027)) (node (lf 94569476931722) (lf 66526963769417) (lf 1056887) (lf 94569476931722))) (node (node (lf 918828891648401546) (lf 136901614280857) (lf 65427989127267) (lf 131951059927056)) (node (lf 119307280507017) (lf 15638143177) (lf 1080994218401956012) (lf 1335392)) (node (lf 10805805208) (lf 114912858284177) (lf 8121147495) (lf 138552290541646)) (node (lf 26941189349391) (lf 67626072629275) (lf 8658034753) (lf 26941189349391)))) (node (node (node (lf 1335431) (lf 131953274978448) (lf 68725987057749) (lf 3178821)) (node (lf 114910844559501) (lf 68723839311901) (lf 136905372803303) (lf 10469228572)) (node (lf 120407060603027) (lf 1053962173263995018) (lf 132507057856721) (lf 15704342574)) (node (lf 10847144904496058220550) (lf 133605361344659) (lf 136904768684216) (lf 16912449637))) (node (node (lf 11208417415) (lf 16443154611) (lf 1135028616360984732) (lf 3211625)) (node (lf 14161191059) (lf 1679561) (lf 4501501009324950700106) (lf 286750)) (node (lf 8117414157133615939724) (lf 1695823) (lf 134706483716275) (lf 16912449594)) (node (lf 11879653513) (lf 14564352199) (lf 4722929499900524331068) (lf 11879653513))) (node (node (lf 13624270987) (lf 101167016493206) (lf 1859683) (lf 85771570872336)) (node (lf 17044108140551) (lf 15503777927) (lf 110016824868412175078228012) (lf 376867)) (node (lf 53330676293663) (lf 53331750412365) (lf 139104664576213) (lf 15704342595)) (node (lf 7315267629) (lf 16711885013) (lf 1007727) (lf 7315267629))) (node (node (lf 43432789811215) (lf 67624059232283) (lf 128108608643271) (lf 85772107743256)) (node (lf 119309428007049) (lf 58829979639883) (lf 7584211047) (lf 16107044899)) (node (lf 811043) (lf 1080978823360118984) (lf 66528440393817) (lf 128657491050586)) (node (lf 495422350444249102) (lf 4501428942383386017818) (lf 3162371) (lf 495422350444249102)))) (node (node (node (lf 89070240874630) (lf 11289920812058490978322) (lf 68725987057693) (lf 3293509)) (node (lf 7674566190327676371080) (lf 103915929829532) (lf 136904835915945) (lf 10469507100)) (node (lf 119857237680266) (lf 7315628109) (lf 132506990739632) (lf 16912449582)) (node (lf 15503515783) (lf 7852466261) (lf 8389615707) (lf 136354877866086))) (node (node (lf 92919001325703) (lf 16443220149) (lf 6376087631) (lf 3244397)) (node (lf 12013756563) (lf 1630279) (lf 130307900334283) (lf 524318)) (node (lf 423355959239458830) (lf 4058707078566841499662) (lf 134156727894194) (lf 786496)) (node (lf 15637749897) (lf 14497235142) (lf 139104127525053) (lf 15637749897))) (node (node (lf 7453250302387237781643) (lf 35737953443865) (lf 128658297348258) (lf 9664151568)) (node (lf 10268893319) (lf 7047159881) (lf 132507057873069) (lf 524323)) (node (lf 35736342732817) (lf 62127843434513) (lf 139104933028021) (lf 119860592590926)) (node (lf 11611234445) (lf 16711884953) (lf 909407) (lf 11611234445))) (node (node (lf 43432789794823) (lf 549472143847800858) (lf 127558852821190) (lf 10201022488)) (node (lf 7969822186296669536392) (lf 129206509478091) (lf 7449960527) (lf 16643981347)) (node (lf 1859747) (lf 63228026200147) (lf 66528305946681) (lf 138553095848026)) (node (lf 35737416622121) (lf 120410684874907) (lf 3350935) (lf 35737416622121)))) (node (node (node (lf 4764852231) (lf 1089970077883973778) (lf 121510733389981) (lf 3342667)) (node (lf 7674638256168252833928) (lf 576496490458316832) (lf 132506789159081) (lf 10469769244)) (node (lf 103914386186389) (lf 13758980237) (lf 1085497268139327664) (lf 14630469690)) (node (lf 7046766631) (lf 14295916693) (lf 8255332411) (lf 136355146301546))) (node (node (lf 900812294652502150) (lf 12416606375) (lf 53332555800657) (lf 3162487)) (node (lf 86321931657363) (lf 127007486189767) (lf 1062978719843958954) (lf 786462)) (node (lf 18144022470673) (lf 114912858267791) (lf 2007157) (lf 16107044928)) (node (lf 58827831877675) (lf 14094483606) (lf 139104060407996) (lf 58827831877675))) (node (node (lf 95118293082253) (lf 16711622837) (lf 860261) (lf 119856431841296)) (node (lf 1237127) (lf 13490512009) (lf 139104396091597) (lf 13825761358)) (node (lf 53328528744465) (lf 62128917192721) (lf 1117027414004367540) (lf 128656685744206)) (node (lf 15906250925) (lf 1794139) (lf 8658067553) (lf 15906250925))) (node (node (lf 79174434898054) (lf 35738222026797) (lf 127008761233574) (lf 119856968712216)) (node (lf 32437673631771) (lf 129206375243915) (lf 7449731119) (lf 475182)) (node (lf 1482915) (lf 16309199059) (lf 136905641238745) (lf 16107044960)) (node (lf 62125695688721) (lf 120960977551514) (lf 3309861) (lf 62125695688721))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318323159184) (lf 68725987057755) (lf 3309875)) (node (lf 97317584773263) (lf 68723570860061) (lf 66528037642313) (lf 133051108442136)) (node (lf 32437673615371) (lf 1053962173398221003) (lf 4722875450107926216752) (lf 786478)) (node (lf 1368103) (lf 16309248211) (lf 136905574121656) (lf 16107044965))) (node (node (lf 10134610055) (lf 7852236853) (lf 995415378645057692) (lf 3318163)) (node (lf 5570256915) (lf 680003) (lf 1925227) (lf 133051376877596)) (node (lf 6936696433977169445004) (lf 14832738445) (lf 4501528034770401509426) (lf 16107044922)) (node (lf 11342766217) (lf 14832803989) (lf 4722929499901061333084) (lf 136355683172466))) (node (node (lf 13624254603) (lf 1466519) (lf 4722803383716721328160) (lf 3187075)) (node (lf 954862087250813074) (lf 15503843527) (lf 62129722712109) (lf 16241279006)) (node (lf 53328528793625) (lf 114363102445710) (lf 139104933028083) (lf 14630469699)) (node (lf 1417261) (lf 53332287234073) (lf 1056879) (lf 1417261))) (node (node (lf 918828892453707914) (lf 136901614182553) (lf 65427989127207) (lf 133050571571216)) (node (lf 119307280490633) (lf 15638012041) (lf 1135037413930401964) (lf 15435874339)) (node (lf 10805772432) (lf 132505178595473) (lf 7986896999) (lf 14630518874)) (node (lf 61026184060943) (lf 4501428942933745877066) (lf 8657969249) (lf 61026184060943)))) (node (node (node (lf 1204363) (lf 1466419) (lf 53332555767837) (lf 3195205)) (node (lf 114910844559497) (lf 95509714816837451367415836) (lf 132506789404873) (lf 10940022812)) (node (lf 120407060603019) (lf 1053962173398212746) (lf 132507057660081) (lf 16107044910)) (node (lf 11342766215) (lf 1089990970819895442) (lf 1121530463204868280) (lf 128658296356966))) (node (node (lf 13356032135) (lf 12685090997) (lf 6510338139) (lf 3309929)) (node (lf 10403111059) (lf 1745097) (lf 4501501009324950700074) (lf 1335326)) (node (lf 8117414155484147122316) (lf 61028331806795) (lf 134706483585203) (lf 548928)) (node (lf 15637815465) (lf 14564352151) (lf 139104664527069) (lf 15637815465))) (node (node (lf 11476885643) (lf 1515577) (lf 63229100089443) (lf 9663922192)) (node (lf 1252013892092182534) (lf 1035941177416278150) (lf 110016824881924623227781164) (lf 1335342)) (node (lf 18143888220177) (lf 53331750412361) (lf 139104664576181) (lf 16107044931)) (node (lf 7315365933) (lf 14564368537) (lf 1007711) (lf 7315365933))) (node (node (lf 43433863553039) (lf 67623924883483) (lf 128108608643239) (lf 10200793112)) (node (lf 6789122479188201341064) (lf 99740291179273090748661770) (lf 7584211023) (lf 16107462768)) (node (lf 1368227) (lf 941365585509941392) (lf 66528440393785) (lf 131956025983066)) (node (lf 495421800352890894) (lf 121510733439179) (lf 3187075) (lf 495421800352890894)))) (node (node (node (lf 1105927) (lf 12148170899) (lf 139103053766869) (lf 3342661)) (node (lf 7674638247921714299016) (lf 138551150149804) (lf 128108608430249) (lf 10469531676)) (node (lf 119857170497674) (lf 14027432139) (lf 1085497268139327664) (lf 524346)) (node (lf 1035920284480454790) (lf 14564368595) (lf 8389615675) (lf 138553901154406))) (node (node (lf 110511187370119) (lf 16443154581) (lf 6376087583) (lf 3211631)) (node (lf 14161240211) (lf 56630151012359) (lf 129758144512202) (lf 548894)) (node (lf 423355959239426062) (lf 4058707078566841466894) (lf 134156727763122) (lf 827456)) (node (lf 8560118009301034123400) (lf 118761350283414) (lf 139104597410012) (lf 8560118009301034123400))) (node (node (lf 86321394720907) (lf 66524816023593) (lf 133056343859362) (lf 9664200720)) (node (lf 10268893319) (lf 14027399367) (lf 139104127639757) (lf 1335360)) (node (lf 53328528777233) (lf 62128917192781) (lf 136905641074869) (lf 13825212494)) (node (lf 15906218155) (lf 136903762026649) (lf 576527830432464990) (lf 15906218155))) (node (node (lf 43433863667727) (lf 549471593488007194) (lf 127558852821158) (lf 10201071640)) (node (lf 7969822190145161576584) (lf 113813212455051) (lf 7449960495) (lf 16644333688)) (node (lf 10773348927599370633250) (lf 63228026183699) (lf 4722911483303528562776) (lf 827488)) (node (lf 62125695688745) (lf 120960977617098) (lf 3162391) (lf 62125695688745)))) (node (node (node (lf 2617434119) (lf 1482805) (lf 139103053766813) (lf 3277139)) (node (lf 1812127763) (lf 576496490458251296) (lf 136904835670185) (lf 10469810204)) (node (lf 103914386186381) (lf 14832771277) (lf 1990771) (lf 786490)) (node (lf 7046832169) (lf 14832836821) (lf 8255266907) (lf 138554169589866))) (node (node (lf 1138699) (lf 12416606359) (lf 53332555800609) (lf 3252619)) (node (lf 99516071190675) (lf 113812943986823) (lf 129207784521898) (lf 827422)) (node (lf 35736342749213) (lf 113813078204559) (lf 68727597867123) (lf 16241279040)) (node (lf 58827831894059) (lf 1777753) (lf 1139544861982818492) (lf 58827831894059))) (node (node (lf 112710479126669) (lf 12416524441) (lf 893029) (lf 9664462864)) (node (lf 1253401) (lf 14564335817) (lf 139104396091565) (lf 14630469667)) (node (lf 53330676293657) (lf 132505178595533) (lf 1135041812513849524) (lf 131955220676686)) (node (lf 12684992653) (lf 67626206978123) (lf 8658067521) (lf 12684992653))) (node (node (lf 113259362508938) (lf 35738222026781) (lf 1908841) (lf 10201333784)) (node (lf 50029859676187) (lf 129207314800843) (lf 110620845065368920025317422) (lf 524334)) (node (lf 1417385) (lf 14295916691) (lf 136905641238713) (lf 16241279072)) (node (lf 62126769446953) (lf 120410617757850) (lf 3326245) (lf 62126769446953))))) (node (node (node (node (lf 1138823) (lf 131953275011240) (lf 53332555816989) (lf 3277117)) (node (lf 97316510998665) (lf 68723839311925) (lf 108807456308923179341512744) (lf 136349643374616)) (node (lf 50029859659787) (lf 981897982156300426) (lf 4722875450107926020144) (lf 827438)) (node (lf 56628003282983) (lf 14698569875) (lf 136905573990584) (lf 16241279077))) (node (node (lf 11208351879) (lf 12416622771) (lf 1135028616763703452) (lf 3195235)) (node (lf 10403094675) (lf 811075) (lf 59930565173323) (lf 136349911810076)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 4501537041969656250418) (lf 16241279034)) (node (lf 15637749927) (lf 16443416725) (lf 4722929499901061333052) (lf 138554706460786))) (node (node (lf 10403045515) (lf 12013854871) (lf 4722803383716452892704) (lf 3219847)) (node (lf 1237015) (lf 13893165191) (lf 68726792478797) (lf 16643981342)) (node (lf 35736342749201) (lf 113813011087502) (lf 136905641320661) (lf 786499)) (node (lf 4094009387) (lf 66526963769369) (lf 1056863) (lf 4094009387))) (node (node (lf 1171471) (lf 33539064422427) (lf 4353927054535982596166) (lf 136349106503696)) (node (lf 119309428007061) (lf 8560262142083443769480) (lf 1135039063399170220) (lf 15436374118)) (node (lf 319523) (lf 132505178579089) (lf 1684412239321120870) (lf 14630559834)) (node (lf 495422350444281894) (lf 4501428942933745877018) (lf 8657969217) (lf 495422350444281894)))) (node (node (node (lf 1335435) (lf 63225878454323) (lf 68725987057741) (lf 3227973)) (node (lf 114910844690577) (lf 139100905971869) (lf 132506789404841) (lf 10469359644)) (node (lf 85772310036618) (lf 1679437) (lf 132506789224625) (lf 16241279022)) (node (lf 15503532199) (lf 1744981) (lf 8389615731) (lf 131956831289446))) (node (node (lf 84122371432583) (lf 12416622741) (lf 6510338127) (lf 3342697)) (node (lf 12013723795) (lf 1745101) (lf 4501501009324950503466) (lf 376862)) (node (lf 8117414157133615890572) (lf 61028331806735) (lf 133605898215603) (lf 13825065024)) (node (lf 12416524425) (lf 14564253847) (lf 139104664527037) (lf 12416524425))) (node (node (lf 13624369291) (lf 35737953542169) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 10268893331) (lf 1646665) (lf 139104396091627) (lf 475171)) (node (lf 35736342732825) (lf 62128917192783) (lf 134706483601589) (lf 16241279043)) (node (lf 11879686315) (lf 16711885001) (lf 974959) (lf 11879686315))) (node (node (lf 25840603750411) (lf 549472143847866410) (lf 128108608413863) (lf 10939990040)) (node (lf 7969714099905612644488) (lf 99740291233316286277107722) (lf 7584210991) (lf 16241279011)) (node (lf 1400995) (lf 1080978823225868432) (lf 66528440295513) (lf 133055537627226)) (node (lf 1450033) (lf 121510733439131) (lf 3293443) (lf 1450033)))) (node (node (node (lf 1543626759) (lf 16308936883) (lf 121510733455517) (lf 3211591)) (node (lf 7674638256168252850316) (lf 35738222010417) (lf 136905372803273) (lf 113260167282716)) (node (lf 51131384569883) (lf 14832738507) (lf 132506990543024) (lf 548922)) (node (lf 1384489) (lf 14832804051) (lf 8255332459) (lf 131957099724906))) (node (node (lf 92919001391241) (lf 9002857885867424759956) (lf 6375989279) (lf 3285391)) (node (lf 14161436819) (lf 12027736542807803314182) (lf 129758144512170) (lf 13825064990)) (node (lf 1318945) (lf 4058707078016750108686) (lf 1099011914909499570) (lf 15435874368)) (node (lf 1400875) (lf 14497235094) (lf 139104597409980) (lf 1400875))) (node (node (lf 112709673787531) (lf 66524816023577) (lf 133056612294818) (lf 9664225296)) (node (lf 1253527) (lf 14564270279) (lf 139104127639725) (lf 1335363)) (node (lf 53330676293661) (lf 62128917192777) (lf 139104664330421) (lf 13825253454)) (node (lf 12685025453) (lf 136903761928345) (lf 8658067577) (lf 12685025453))) (node (node (lf 113809185431691) (lf 1548349) (lf 1044962122311188646) (lf 10201096216)) (node (lf 7969822190145161560200) (lf 129207314784459) (lf 7449927759) (lf 16912449571)) (node (lf 1384611) (lf 12470512450370236071954) (lf 4722911483303528431672) (lf 15435874400)) (node (lf 35737416622097) (lf 990912328639266970) (lf 3178789) (lf 35737416622097)))) (node (node (node (lf 9597689991) (lf 3825639475) (lf 139103053717661) (lf 3342675)) (node (lf 3422740499) (lf 576496490189815840) (lf 1080992019110232232) (lf 126454307012636)) (node (lf 121508719730843) (lf 15906513101) (lf 65428794531891) (lf 827450)) (node (lf 7046897705) (lf 16443449557) (lf 8255266875) (lf 133057014022256))) (node (node (lf 2885902347) (lf 1515687) (lf 4722803383716721393744) (lf 3277175)) (node (lf 99516339626131) (lf 15503794375) (lf 1941613) (lf 15435874334)) (node (lf 53328528793629) (lf 114363102478534) (lf 68727329415253) (lf 16643981376)) (node (lf 58827831861259) (lf 66526963769429) (lf 1139544861982818492) (lf 58827831861259))) (node (node (lf 112711552868493) (lf 16711622825) (lf 958565) (lf 126453501706256)) (node (lf 48932092846103) (lf 15638077641) (lf 132507057627309) (lf 14631067738)) (node (lf 53330676293649) (lf 114912858316945) (lf 1135043461982617780) (lf 133054732320846)) (node (lf 15906349229) (lf 51133398212635) (lf 8658034801) (lf 15906349229))) (node (node (lf 113259362508934) (lf 68723839311931) (lf 66528037642343) (lf 126454038577176)) (node (lf 50031738724379) (lf 120410416439435) (lf 1974385) (lf 548910)) (node (lf 1482921) (lf 133605361361107) (lf 136905641107641) (lf 16643981408)) (node (lf 62126769446929) (lf 1810525) (lf 3162407) (lf 62126769446929))))) (node (node (node (node (lf 1204359) (lf 131953275011216) (lf 68725718605853) (lf 3350935)) (node (lf 114908697043081) (lf 68723839311917) (lf 108807751456828358694338600) (lf 138548666662936)) (node (lf 50031738740763) (lf 1053955576194228362) (lf 4722875450107657584688) (lf 15435874350)) (node (lf 56628003266567) (lf 16309182611) (lf 1121530463204868280) (lf 16643981413))) (node (node (lf 13355835527) (lf 12685058227) (lf 1135028616763637916) (lf 3178857)) (node (lf 12013707411) (lf 11953940565911115726914) (lf 67627280850987) (lf 138548935098396)) (node (lf 8117414157133615939732) (lf 8707854109071898132620) (lf 134706483716307) (lf 16643981370)) (node (lf 12416589993) (lf 9003002018649834406036) (lf 4722929499901061201980) (lf 138555109113976))) (node (node (lf 11476787339) (lf 1368215) (lf 4722803382616941264928) (lf 83572547584016)) (node (lf 17044108140563) (lf 127007486173319) (lf 110016382146554406048989228) (lf 16912449566)) (node (lf 53328528793617) (lf 1712209) (lf 136905641320629) (lf 15435874371)) (node (lf 7315234859) (lf 12691900403601361141784) (lf 1007735) (lf 7315234859))) (node (node (lf 25840603766799) (lf 67624059232299) (lf 4353927054535982596134) (lf 138548129792016)) (node (lf 119309428072601) (lf 1663051) (lf 7584211051) (lf 15704809578)) (node (lf 417827) (lf 132505178546321) (lf 2039929) (lf 126458467762266)) (node (lf 495422350444281870) (lf 4501428942933745811482) (lf 8657838145) (lf 495422350444281870)))) (node (node (node (lf 1335443) (lf 63225878437907) (lf 53332555702301) (lf 3260741)) (node (lf 6493974569610265067656) (lf 139100905906333) (lf 136904835915977) (lf 10469457948)) (node (lf 119857237680274) (lf 6241755211) (lf 132506990739664) (lf 16643981358)) (node (lf 127004935774343) (lf 6241853525) (lf 8389615723) (lf 133056342933606))) (node (node (lf 92918464454791) (lf 16443187381) (lf 6510338079) (lf 3178861)) (node (lf 14161207443) (lf 14228750536) (lf 4501501008774590709802) (lf 475166)) (node (lf 423355959239458838) (lf 4058707078566841499718) (lf 134156727894226) (lf 14630469696)) (node (lf 15637881001) (lf 14161600663) (lf 139104664395965) (lf 15637881001))) (node (node (lf 13624500363) (lf 66524816023605) (lf 133606435250403) (lf 9664053264)) (node (lf 10268893331) (lf 5973286983) (lf 132507057873101) (lf 1335354)) (node (lf 53328528777241) (lf 53331750412305) (lf 139104933028053) (lf 16643981379)) (node (lf 12684992683) (lf 14564270233) (lf 974943) (lf 12684992683))) (node (node (lf 25840603750407) (lf 549472143847866394) (lf 127008828350631) (lf 10200924184)) (node (lf 7969822190145161576596) (lf 120410416455883) (lf 7449960551) (lf 16241680498)) (node (lf 1466531) (lf 1728595) (lf 66528440164409) (lf 136354072559706)) (node (lf 35737416622125) (lf 121510733373595) (lf 3326211) (lf 35737416622125)))) (node (node (node (lf 2617368583) (lf 16308920467) (lf 139103053766861) (lf 3162443)) (node (lf 7674638256168252850312) (lf 576496490458316848) (lf 136905372803241) (lf 119857237147676)) (node (lf 103914654638235) (lf 15906480331) (lf 132506722107568) (lf 13825065018)) (node (lf 3825541159) (lf 16443416787) (lf 8255332443) (lf 133056611369066))) (node (node (lf 110511187435657) (lf 1515699) (lf 53332690018385) (lf 3309941)) (node (lf 7748434236364146507923) (lf 13893181639) (lf 129758144315562) (lf 14630469662)) (node (lf 18144022470681) (lf 114912858300615) (lf 133605831098546) (lf 15704342592)) (node (lf 58827026571307) (lf 14497136790) (lf 139104597278908) (lf 58827026571307))) (node (node (lf 112710479093899) (lf 12416622745) (lf 827491) (lf 113259361976336)) (node (lf 1237139) (lf 15638012103) (lf 130307900154029) (lf 13825064995)) (node (lf 35736342700049) (lf 53331750363153) (lf 1135043461982863540) (lf 126457662455886)) (node (lf 11879686285) (lf 1117012018828214424) (lf 8658067569) (lf 11879686285))) (node (node (lf 113809185431687) (lf 35738222026805) (lf 127558852591782) (lf 113259898847256)) (node (lf 1269787) (lf 120410282221707) (lf 7449927727) (lf 16912769148)) (node (lf 1417379) (lf 14698586323) (lf 4722911483302723125304) (lf 15704342624)) (node (lf 62126769446959) (lf 120960977617050) (lf 3260709) (lf 62126769446959)))) (node (node (node (lf 10134560903) (lf 4094107701) (lf 139103053652125) (lf 3178841)) (node (lf 5570224147) (lf 581699) (lf 1117020816129196200) (lf 128653330300956)) (node (lf 121506572181645) (lf 14027432077) (lf 65428660183123) (lf 15435874362)) (node (lf 11879653543) (lf 14564368533) (lf 8255135803) (lf 136355548954736))) (node (node (lf 10403029131) (lf 1515671) (lf 3579091739248066953248) (lf 3309943)) (node (lf 99516339658901) (lf 13490512007) (lf 68727060930667) (lf 15704342558)) (node (lf 18144022437905) (lf 936862535504150670) (lf 68727329415221) (lf 16912449600)) (node (lf 129204227498123) (lf 53332287332377) (lf 1056891) (lf 129204227498123))) (node (node (lf 112711552966797) (lf 16711622809) (lf 1892455) (lf 128652524994576)) (node (lf 84122774184073) (lf 14027399305) (lf 139104127393965) (lf 786467)) (node (lf 88521223381137) (lf 132505178595529) (lf 8121147507) (lf 136353267253326)) (node (lf 15906218125) (lf 67626206978075) (lf 8658034785) (lf 15906218125))) (node (node (lf 113259295359110) (lf 68723570860085) (lf 62129454243913) (lf 128653061865496)) (node (lf 32437673615379) (lf 129206509461643) (lf 62129856716849) (lf 13825065006)) (node (lf 1482925) (lf 120410819158163) (lf 136904835801273) (lf 16912449632)) (node (lf 132503030833297) (lf 53332555817045) (lf 3326247) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0a3d4c3830761 0x1bea3d5c65b03f2 0x194a3d6c1f903fa 0x1eb63d6864f03ee) (w 0xd34275842d065d 0x13a427587568f5f 0x5940b484668f63 0x1ece16d82ae88cf)) (q (w 0x1ed61a282d30681 0x1c1a3dbc56108c9 0x1c2a3dcc78d09da 0x1ee63dc84e909ee) (w 0xa723ddc06703cd 0x11f43be47bd83ea 0xf1433e47bf8eea 0x1f0e083812e8f83))) (q (q (w 0x1b14393842b0292 0xf1434047c58ede 0x1e23e3c79f0ef2 0xd741a047c9808e) (w 0x1e443e087748f97 0x1f36083871a8f83 0x11c23e7c2db07ad 0xf3c15747d1889e)) (q (w 0x11f42b085728fa7 0x52421784448fab 0x1d9c083871e8faf 0x1f6e2cf85d28fb3) (w 0x1f763c683590cb9 0x1f7e36083590c95 0xfca3f0c4e90ba5 0x69425047e385f6)))) (q (q (q (w 0x1f9e01183428fcb 0xd0c3f4c3130f65 0xd741b082ae8fd7 0x183431d86308fdb) (w 0x1112264c2a70992 0xd1c28347ef868e 0x1fce0fb829c8fe3 0x1c623fac0d3076d)) (q (w 0x1e323fbc59b0b3a 0x4c23fcc4e709de 0x1ff60a487fb820e 0xfe23f5c7eb0689) (w 0x10bc35b47ff808a 0x10cc35c48018856 0x79a400c8010ec6 0x1ab435788038376))) (q (q (w 0x5240a2865a900b 0x17d43218600900f 0xa5a300c1730422 0x8bc2ae480984fa) (w 0x20360fb81e49017 0x203e16982db076d 0xb2c408c35b055d 0x74c2da481385a6)) (q (w 0x9f414c4815839e 0x143a40bc5d90292 0x133425b4819899a 0x20761c987e89037) (w 0x14ca40fc3d10b11 0x96c07548218a86 0x1ae42f386b09047 0x19cc2f3867a904b))))) (q (q (q (q (w 0x4240858010904f 0x1c642c887289053 0x1c4c2f3871a9057 0x20be2ed877e905b) (w 0x20c63b185e70e5d 0x20ce36788290e31 0x4236ec6dd0021 0x1b4c00848358dee)) (q (w 0x20de37080108da7 0x184a367c6cf0021 0x20e62fd82a70be2 0xfe241dc2c30679) (w 0x1f4a41ec41705de 0x2c08747d38796 0x82c137410f8222 0x20fe20b82ae8223))) (q (q (w 0x1ac2420c3d10b09 0x16342d348438536 0x182630482a6908b 0x17ea37bc6f70301) (w 0xfe22f8c1730be2 0x2bc1fb45fb85fa 0x21262a18584908f 0x143a425c3850769)) (q (w 0x157c39d484d89b2 0x2c4008484f8e7a 0x214e2a1853090a3 0x1cf242ac44f0969) (w 0xd0a42bc5db0baa 0xadc1a148598586 0x21762a1858090b7 0x217e2ee85e50e79)))) (q (q (q (w 0x1cf2430c4d90a29 0x1df2431c7310bbe 0x218e43185e70bc2 0x219638384890e15) (w 0x1e2433c1330d59 0x21a61a1833d0092 0x1fdc390859f0ed1 0x1bfc21a86ac8fef)) (q (w 0x21b617e83f290d7 0x21be36084e70d7d 0x21c635e84f50d69 0x21ce35a84f10d7d) (w 0x21d636385930d5d 0x21de13e827b0d4d 0x21e638f827b0d39 0x21ee351827b0e49))) (q (q (w 0x21f634682890e21 0x1bec43fc4f90e59 0x220e36580109103 0x1af236cc6d90021) (w 0x1afa442c775085e 0x1dda443c6c30896 0x221c217877b0896 0x1b8421786aa9113)) (q (w 0x107c147812a8dc3 0x22361bd83b49117 0x5ac0c9488f8796 0x67c0d285168327) (w 0x144416e849e9123 0x13a43ca48938a2a 0x3e434e489589de 0x1e7a44bc71f0d7a)))))) (q (q (q (q (q (w 0x217e42f87790bbe 0x226616d82e10a2d 0xd1416d831306d9 0x13cc385489b8686) (w 0x139c384489d8f2a 0x115244ec89d09da 0x1d8a44fc04d096e 0x228634c877f080e)) (q (w 0x228e0e781dd096d 0xdb2452c31d09c9 0xd0a453c2ab055a 0x6ec13848a9858e) (w 0x1402456c2831157 0x80a457c4bf08fa 0x12fc2d148b1834e 0x22d61bb82ae9167))) (q (q (w 0x79a45bc1af05c9 0x171445748b983da 0xa0c2d448af8ba2 0x22f60dd81ea9177) (w 0xc2fa86430bd1 0x14ec36248bf82e6 0x7d40f348c18d8e 0x2112462c5d11187)) (q (w 0x17a400148c78506 0x12fc2d445e98bd6 0x23261a385048bd7 0x9c2465c5cb04e1) (w 0xe5421448cd836a 0x23460f6829a919f 0xa72469c2750531 0x6ec38748d583da)))) (q (q (q (w 0x10442d348d78e4e 0x236e1af82ae91b3 0x104446ec2830b4d 0x114a46fc5cb0b8a) (w 0x13425d445382e2 0x231c34c48e18096 0x239617d834491c7 0x12dc473c4bd0b51)) (q (w 0x11c02484ba91d3 0xd640fc850691d7 0x12d2476c5d10b8a 0x10bc35a48ef899a) (w 0x10d435c48f1885a 0xbec478c8f10ea6 0x14e42d948f39002 0x23de13d829891eb))) (q (q (w 0x16ca47cc1f70a09 0x7dc28348fb899a 0x19ac217867a91fb 0x240603281e691ff) (w 0x20fa481c4bd0a09 0x24161f9883f8826 0xeca370c6e10021 0x23d2483c7d3019e)) (q (w 0x1ab2484c521097a 0x20fa485c703085e 0x10bc35f490d856e 0x8c42d9490f8eee) (w 0x12f425449118b72 0x24561af83429227 0x143a48bc4bd0b71 0x172c25749198916))))) (q (q (q (q (w 0x9d414d491b8ba2 0x247e1d085b8923b 0xfea30bc6430c2d 0x7d4330492185f6) (w 0x24960fb89238e16 0x1ac2491c7ad1245 0xadc1db4927885e 0x249e49387309253)) (q (w 0x1412495c38307f5 0xb0c1a2492d897e 0x24c60228340925f 0x1a42499c2b7055d) (w 0xac1dc49358506 0xe6c15749378052 0xc6c40783b51273 0x24f615b833c9277))) (q (q (w 0xb2c49fc2d50769 0x250e40e83b69283 0x127a46ec53b11b9 0x251628785150356) (w 0xa424a3c39d055d 0xb141dc494983aa 0xabc1cd83f69297 0x253e16a82ae929b)) (q (w 0x168a4a8c31507ed 0x6ec3894953897a 0x255e1ca82ae92ab 0x16042c4822f0ab5) (w 0x8240bd820692b3 0x82603581e6840f 0x1622484c9090951 0x11f4281495b88f6)))) (q (q (q (w 0x16140d7849c92bb 0x1124254495f8b02 0x258e25f850092c3 0x1572336c66d0021) (w 0x5d400849658462 0x259e23d858282eb 0x5ca4b4c1f903d1 0x14e42d348399072)) (q (w 0x25b61ce85b292d7 0x1cfa203c4070b51 0x109a4b7c5d90bce 0x1112212c425055a) (w 0xe0c1da442786b2 0x105c17a83f892e3 0x25d63e987f492e7 0xfdc4bbc3a10a5d))) (q (q (w 0x9ec14d497986fa 0x25f617d833c92f7 0x126c4bfc3cd0b01 0x16040d785849303) (w 0x24fe49f83b89307 0x167c3ce83830ed5 0x172c09749858b32 0x262607b812e930f)) (q (w 0x174a4a8c95107f5 0x17642e9498b8abe 0x11da4c7c42b131b 0x14ba4c8c2dd05a6) (w 0x7742d94993889e 0xfcc0268306932b 0x178414c499787ee 0x266e19084e29333))))))) (q (q (q (q (q (q (w 0xe9a4cec5e50ba5 0xcc24cfc3af075a 0x12a24d0c4eb069a 0x268e2c784e7097e) (w 0x269601082d90071 0x122428b41ad835a 0x26a608383e6934f 0x166c17480fb07cd)) (q (w 0x143c0ec899a9357 0xba4257499b8a2e 0x26be0348130935b 0xc124d8c0f9025d) (w 0x19a24d9c2af06ee 0xe24dac6470272 0x7604c8095003a 0xf9a4dbc2c30771))) (q (q (w 0x24c24dcc5910806 0x181c30c4931809a 0xbae00182eb0bde 0x1c1c4ddc5610ba5) (w 0x12ca4dfc7b9137b 0x270e17889c189a6 0x12824e2c3830e01 0x15342a2818109a2)) (q (w 0x27261a68500938f 0x272e29c820b0a65 0x1a44e6c34f0661 0x27462028440939f) (w 0x11ca4e9c5910e21 0x275e0c689d5891a 0x11024ecc34b0889 0x100c22049db878a)))) (q (q (q (w 0x277e23d846493bb 0x64a4f0c3fd0881 0x50c33749e3833e 0x279e20185a293cb) (w 0x174a4f4c4110881 0x27b638389eb89ea 0x27be35687c30df1 0x14e42a489e70e21)) (q (w 0xa9a4e9c54913a6 0x3bc33746138c26 0x27ce2c985d293e3 0x27524e9c9d30e05) (w 0x27560c084e5031e 0x271c238802b08e5 0x15342a489d502f6 0x271e156844f0a5e))) (q (q (w 0x27ba4eac2430769 0x27be35684330286 0x1c0a3eac7d50e15 0x31406a866f13de) (w 0xfa24fac39d076a 0xdd41f2840105d6 0xc2f786070c3a 0x19bc4f780c9018e)) (q (w 0x1b2437e83b50796 0x10ac2cf838d0946 0xbae37c86ad020e 0x31406a89ef0cdd) (w 0xec19482eb13df 0x1ede23e87b685d7 0x19ba4fbc70b0f72 0xbac38149f981aa))))) (q (q (q (q (w 0x27d429982170022 0x279a175c51b0d96 0x1c442c88539097a 0x27dc38349e78a92) (w 0x27de0ad829893eb 0x1c024fdc3470885 0x14242c042eb85d6 0x27f6201843c8a13)) (q (w 0x11f44e449ff8e22 0x10c42e94a0189ea 0x1c2c26687110b22 0x158427a84bd1402) (w 0xec41e487030e1e 0x16442e94a038e0e 0x281e3ed86f8940b 0x280a504c47d08c9))) (q (q (w 0x1c0417586ff0596 0x280e141826e85d7 0x3dc10586f90b26 0x14cc36588290d1a) (w 0xfcc20983a10e22 0x42175c2eb07f6 0xed416580ad05fe 0x279c29748298762)) (q (w 0x27ac37f49e78962 0x1c044f387029417 0x28363dc85d293cf 0x279c180885107ed) (w 0x1b2c29785370742 0x1c1a175c2eb0962 0x3ec35647d58faa 0x283e06c83b493cf)))) (q (q (q (w 0x28142b0870f0792 0x2846381842b0e0e 0xbaa509c15b0881 0xcf2508c7011422) (w 0x10f250ac341004e 0x8c1a24a17868e 0x1bfc50cc94b058a 0xbac3838a1109ea)) (q (w 0x2806500870e9423 0x28641e486ff0e06 0xbac266870b141e 0x284438884bd0e0e) (w 0x12c44e9852e9423 0x284625e87011422 0x1be250dc1550881 0xe6c5074a1d93e6))) (q (q (w 0x284650882eb07e6 0x12c4297839d141d 0x1402175c2eb1422 0x274c3804a11868e) (w 0xbac227852f097a 0xfcc026885093a7 0x14dc1d089d312f2 0xbac22789c70a5e)) (q (w 0x178c38142eb8d96 0x1c0a4e3c70b10a3 0x271c26687110bb2 0xb2c1d842eb85d6) (w 0x14e42d149c7941e 0x1c442eb852f13a7 0x28860a38442943f 0x1d4356864f06b2)))))) (q (q (q (q (q (w 0x1b2c1a08a150022 0x259c2804a238856 0x280437f834d04ba 0x60451186ff0e0e) (w 0x1b2c2948217042a 0x100c3dc870b0bae 0x259c4e9853292cf 0xc7418b84bd143e)) (q (w 0x133c38585d709ae 0x134c38884030b22 0x14124b3c2eb055e 0xeec21e4a01869a) (w 0x288e02381c0943f 0x1c0a512c9bb0e1d 0xfcc380496792ce 0xabc190831712ce))) (q (q (w 0x634239496785d6 0x6042ae8a278922 0x113c29785370452 0xabc26984d712ce) (w 0xf92175c6cb05d6 0x1be43568967820e 0x19ba515c42b1453 0x100c5154a2d84be)) (q (w 0x28be26987110b22 0x1ab24e4c5e31391 0x4f42214a31828e 0x28d62c986f89467) (w 0x10f251bc2e707c5 0x171c5144a39869a 0x8dc2c24a298b9e 0x11cc0d085889477)))) (q (q (q (w 0x8dc29841a18922 0x151c10a8530947b 0x183630682a6947f 0xaba520c56d0a01) (w 0x28be175836f145e 0x28ba521c2c708f1 0x11e2517c2eb06f2 0x27123f2c4710fca)) (q (w 0xbae38182eb145e 0x271a517c4890b01 0x1ab2522c34d143e 0x10ac4fe4a47825e) (w 0x29260ad844493fb 0x27f2525c3fd0879 0x150c2d949fd869a 0xd1c18d89ff149b))) (q (q (w 0x12dc21580470682 0x5ec0c949ff85e2 0xed42be82490382 0x4410b80d70a66) (w 0x12dc36589ff149f 0x1ab24ffc2f11432 0x4406789e593ca 0x27bc1da4a518d96)) (q (w 0x27be17589ff0776 0x1bfa4ffc2e7096d 0x271c1dd870b13fa 0x1a340a7844093fb) (w 0x294e52683fd083e 0xf4433789fd0e22 0x10ac4f789c70776 0x12da4f7c2af05d6))))) (q (q (q (q (w 0x1b2c50c8931149e 0x1bfc4358a4493fb 0xfcc1fe831b13fa 0x27bc380895105ea) (w 0x1c0c38582af05d6 0x9ce083827293df 0x57432749fd8df2 0x293e0168090948b)) (q (w 0x14ca52ac1a50939 0x27ba52bc547042a 0xf5a428c70b10a2 0x27be1d883b901aa) (w 0x177421585911449 0x1572512c7030e1e 0x2c40e0853302fe 0x1c044a8804b0022))) (q (q (w 0xbc450c84b7144a 0x168415782eb0d96 0x184630882a6944b 0x29661a685dd0879) (w 0x100c38082f507e5 0x271c1dd8a5907fa 0x1c0c51286ff10d6 0x1ee438582af0e0e)) (q (w 0x1572512c8510e1e 0x296629785370452 0x281a52dc59f0df1 0x17743dc87030856) (w 0x1c2c428870f0ac2 0xbd448248518e0e 0x15842ee857294bb 0x21443804a5f88fa)))) (q (q (q (w 0xabc512871114ba 0x7260e484c890a3 0x288a512ca4b0b71 0x12dc1a08515039a) (w 0x1bea511c2f106b6 0x29862208a4b82b6 0xeec1e88a638cde 0x176437f8431138e)) (q (w 0xabc4288a230806 0x288e38186cb05d6 0xf141da80cf0cdd 0xd6c4a24a658776) (w 0x214415782eb14cf 0x1c0c2158a0b1446 0x1c3c2b085d50b22 0x602505ca230e0e))) (q (q (w 0x89c451850f092e 0x14cc2da83150636 0x281a511c543149a 0x1c0c43584f50bbe) (w 0x25142b0835b0dfe 0x282c3888a230e1e 0xabc38382eb0d96 0x100c2214a0b90a2)) (q (w 0x29a608386f89447 0xc6c0e081cd0a29 0x1b2c4a883f30096 0x1102535c2f5096e) (w 0x29ac3804a6d8776 0xbac15788511416 0x282e0a486fa90a3 0x28c42214a6b8d5a)))))))) (q (q (q (q (q (q (q (w 0xd1c1b18a6f8c9e 0x29ce11f858494e3 0x21442a283c9076a 0x26a62cf89a894eb) (w 0x29de2cf80fd07cd 0x14a450788290965 0x21441ce82eb0d96 0x193c2018a209053)) (q (w 0x25141a383630d5a 0x1c3c1d882b113ea 0x288650b894493eb 0xe7453a82eb13e9) (w 0x112442885490e22 0xe744e388290a6e 0xbec4e3482990a2 0xe74414870107e6))) (q (q (w 0x242c38188510742 0x82c0da89fc9053 0x27f62b08a0c93eb 0x1ab24dfc591137d) (w 0x26fa4fac59113ea 0x1c3c17584031442 0xeec3f187010e06 0xbac1cd85b30e22)) (q (w 0x26fe4288a751052 0x26fc37f84f51439 0xbac1cd85b30e22 0x29d4387856110a2) (w 0xe9a4dfc8290e0e 0x27542994a1d8182 0x4324dfc9bf1052 0x12dc1fd804b0162)))) (q (q (q (w 0x28863f182fb082a 0x1c0a53cc4130b65 0x21ac51087010856 0xbac4148533137e) (w 0x13c182482990a2 0x27e2428c4b50966 0x1c0a4dfc6fb04aa 0x16cc3884a218bbe)) (q (w 0x1a3253dc3fd0806 0x28844144a339466 0x4ba414ca750e1e 0x73c0e04a21827a) (w 0x2c4507801094eb 0xe7429b86cb12f2 0xab402783050a5e 0x29fe16183b094fb))) (q (q (w 0x14bc42a839d14fa 0x20a4175844f0966 0x16e44fa871094fb 0xabc17a83150e02) (w 0x12cc0278a7514fa 0x20a442a844f0a6e 0x143a365c6cb05d6 0x9544cc48298912)) (q (w 0x11460b8845093eb 0x115210cc16f0431 0x5b40e0445582e2 0x29d60b78a748383) (w 0x1f5a242c4590909 0xa7c15a47d78bce 0xbb615082ec856b 0x1502243c459090d))))) (q (q (q (q (w 0x59c108454188ba 0x132e22d84ca8423 0xdd2263c45b098d 0x5940c443758546) (w 0x5a60b4844c8313 0x222a226c0cf111d 0x10cc3e1405f80be 0x223e21589b89117)) (q (w 0x1ff2213c5e3084d 0x59c30047fd885e 0x18062c988ac82cf 0x227a456c591131d) (w 0x16441f1489f82e2 0x26e62f38440931f 0x26ba53ec42d0889 0x10ac4ee49af886a))) (q (q (w 0x2a0e217812e9503 0x1402542c5e30a01 0x10ac1f24a8789d2 0x28962ef8a249513) (w 0xa2f6c5ed0005 0x17d40b940038bde 0x17d62fb81728bdf 0xa9a0b9c5f902e5)) (q (w 0x183c15345f78c16 0x13ee31984fa854f 0x15922fcc63d0ac9 0x19042b2460b8c7e) (w 0x159631c85648c1f 0x17f22f9c6430be5 0x190c2b245fd8c86 0x189632286248acb)))) (q (q (q (w 0x18322fbc6450bed 0x18d42fa460d8c76 0xa9e31a82a68beb 0x18422f6c6230bd9) (w 0x181c2ff46118c46 0xe30380028bff 0x420b5c16b0021 0x5c4008417982f2)) (q (w 0x5b60b6801082e3 0x420b7c16f0021 0x1b54008417782ee 0x188e35580108c0f) (w 0x42319c6e50021 0x1bac00846358dde 0x18ee34580108c73 0x4231ec6f30021))) (q (q (w 0x1934008463f8dce 0x2600481808023 0x602006c00d0301 0xa940b4400f801e) (w 0x176c404416988ae 0x115e21689a08303 0x2032320c4331351 0x12c44f464389da)) (q (w 0x19360a389ae8c8b 0x220a345c5d91501 0x174a355c341008e 0x127c28b46d589de) (w 0x127e27181d902f6 0x1b96006800902dd 0x1a32373c59b0ba5 0xba41f146eb81fa)))))) (q (q (q (q (q (w 0x1bce19085148ddf 0x12b2404c4d91289 0x9f414d426584ca 0x227e17483e8901b) (w 0x14da4bbc39512ed 0x1b9a4d0c531072e 0x13c42e949a989e2 0x2a2e09886ac9503)) (q (w 0xcf4546c0490611 0xac41974a8f8686 0x145c0ec84e29523 0x95414c4a938a1e) (w 0x22743738708952b 0x2a660ee84e0952f 0xa1c2f84a9b8b6e 0x101e1418406953b))) (q (q (w 0x28ba54fca810e11 0xde453f4aa18a8a 0x279e4f383e69547 0x1bfa552c4490a6d) (w 0x2a9e17382e91076 0x187246ac8d50a29 0x220a30ec3750006 0x2aa6006800f0012)) (q (w 0x82c555c36f0a65 0x2abe25e8960955b 0x2a96105836f1549 0x145a558c4891335) (w 0x174a559c48911a2 0x163c2e94ab58b3a 0x12340ea8202956f 0x136428785150b72)))) (q (q (q (w 0x35c06c88829573 0x2af616483b89577 0x174a55fc44b0a41 0x2b0e2af8ac18b2e) (w 0x174a562c0c5025d 0x11242904ac789d6 0x263e174898e9593 0x2b2e2d484bd0a29)) (q (w 0xf92463c8c70df1 0xa6437d4acd81fa 0x2b4625e8500959f 0x12ec569c1d309c9) (w 0x27c256bc4b315ab 0x1bec12589bf04aa 0x2b6606283b693e3 0x148256dc98b0e1d))) (q (q (w 0x18443154add8a72 0x2b86266885095bf 0x297a571c0491105 0x2ac4414ae58a76) (w 0x174a573c3b5141e 0x1345734ae98b2a 0xddc575c3f307ee 0x2bbe125829c95db)) (q (w 0xfc44988a151105 0x2bce2cc85d295e3 0x241e48380d31105 0xcba57ac4bf0b49) (w 0x1c2a57bc4f105d2 0x8ac5544af9958e 0x16cc2db84d515f7 0x2bf62a789830b0a))))) (q (q (q (q (w 0x1c1c57fc5630ba5 0x2a6e54d85b29603 0x153c2d94b038a9e 0x2b5e17d8ad6960b) (w 0xed2583c36f0769 0x165c5634b098482 0x8c42dc4b0b8abe 0x2c3e1188558961b)) (q (w 0x30a588c59707c5 0x2c4e0968129014a 0x16e258ac0270771 0x2a62587c5b3161e) (w 0xff453d85b705d6 0x1ab254cc2af0a92 0x1c2c1a686fb0fae 0x12ca58cc6ff162f))) (q (q (w 0x291414d4b1b862a 0x144428781ed06ca 0xa3c0e084b4948b 0x29ec2dc868d0a4e) (w 0x132a58ec3fd080a 0x1bea0e3c4a9038e 0x13642dc8275148a 0x12345224b1f87fa)) (q (w 0x9d414786fb1552 0x136453d85b90a96 0x2916202868d07fa 0xde453d8aaf0a5d) (w 0x2abe52282af0a92 0x1bec590c1551371 0x16cc20f868d1647 0x7545544b2589b2)))) (q (q (q (w 0xd1c2878515091a 0xd3c21f4b27887a 0x7fc37d864f02aa 0x1454346848d1552) (w 0x16e418d841f0a1e 0x10fe592854b164e 0x2c9c2da4b2589b2 0x14cc22482151226)) (q (w 0xabc2a483790a5e 0x15843838aaf164a 0x1c3427882e91502 0x149c17c84b29227) (w 0x23ea58eca7b163a 0x113c29389450636 0x2c9e51b84b2964b 0xde41578b1d164a))) (q (q (w 0x1c2417586cb06de 0x2c64386870f1226 0x244e38887010dfe 0x244a58cca390e15) (w 0x2a7a489c70114b6 0x8041b54b25899a 0x2ca624685110a1e 0x1ebc00cc0190569)) (q (w 0xad61a684eb0662 0x2b6a585cb0b0e1d 0x2ca45544adb8b2e 0x2ca62aa82ad051e) (w 0x133447d8b0f0b72 0x13d427887070e12 0x1a34585870b15b6 0x1bfc38183fd080a))))))) (q (q (q (q (q (q (w 0x6742424b2b8a36 0x12165358440833b 0x244c38887031656 0x2b3a489c7010e06) (w 0x16e41d2827513e2 0xff43878a7b161e 0x13c43858709099a 0x146c21d8adb09d6)) (q (w 0x107420f82ae959f 0x16d2596c5b91657 0xa7413a89f10466 0x7fc55486fb0536) (w 0x145432781ed0402 0x27c62218347069e 0x29a61f38a690d59 0x1c242668a6b13e1))) (q (q (w 0x2b0c27584f10e16 0x1c3c38086ff159e 0x2b3e1b783e293e3 0xd3425e8a410ba5) (w 0x113c1b78b269483 0xba45344b278d96 0x1c1c534cb270e12 0x2904593c5d30ac2)) (q (w 0x25842974b2f8e02 0xba42a4837912c3 0xbac26c8709055e 0x2cbc3858b27097a) (w 0x1c0452d87010dfe 0x1c444f8870d0e1e 0x14540ea85b8964f 0xbe418983150382)))) (q (q (q (w 0xbac42884b50966 0x1c1c3858709089e 0x1bfc27a84eb09e2 0x174c2b082b4965f) (w 0x1c242cd8b3185d2 0x1b2a599c3c105d6 0x2a663868a99163a 0x167c54c8b310e11)) (q (w 0x1c343858b330df2 0x1c1420085f70c2a 0x2a661e083bd0dfa 0x28762a483791439) (w 0x2c7c4df81b101e5 0x2aa413a82990496 0x1bec1478a7b0a96 0x1a341fe84d90b72))) (q (q (w 0x2a6450e82af080a 0xff421d84050d1a 0x27c43868b2f164e 0x1c0c48983c50cde) (w 0x1c4438086ff0e1e 0x17dc30a82b49227 0xad42418500856b 0x1ab45058a7c856b)) (q (w 0x1bfc381870b069a 0x2c9438844838776 0x26fe2cb870f0abe 0x9224b6c39b12d9) (w 0x27c6115822701aa 0x27c4512832b13cd 0x11ac0e6848d1552 0x12cc25b85150a1e))))) (q (q (q (q (w 0x107c18a831b0d1a 0x25b41578b0f07ae 0x13d427887070e12 0x146c2cb89bf1586) (w 0xeec388870f0e06 0x15241c9896088d7 0x1c24157859b05d2 0x258625e82eb09b2)) (q (w 0x2aa24dfc36f1451 0x10fc38349f183fe 0xeec38785d30ac2 0x296c4b0896d055e) (w 0x1c0c235870d165e 0x244c24187110dfe 0x13c4561443f8e02 0x2c3a235c4cd0e12))) (q (q (w 0x146c2358a2592da 0x258437f446b8e1e 0x1c443868b2f0e02 0x167c52289bc92c3) (w 0x25844b686f9055e 0xff4235870d165e 0x1c0c4898483087e 0x1c4438086ff0e1e)) (q (w 0xcbc30a8018887f 0xf0421c85f70662 0x120e29d85a288d7 0x244e25e82eb0e1a) (w 0xf8c158836f0761 0x2bc1c549618f5e 0xaf44dec3b70762 0xaac42884531453)))) (q (q (q (w 0x1c4421f84cd0552 0x72c2634a998776 0x11c20e5c5a3108a 0x2a62263c2bd0916) (w 0x110a54cc3d90652 0x1c2428d8a99026a 0x279c3464a9989e2 0x193c245843f02be)) (q (w 0xd1c195834f0a1e 0xca438884cd1532 0x1c1c585870b07b2 0x2b6c278870909ea) (w 0x279e38783c50cde 0x72a54cca6b0885 0xd2458ec60d0c62 0x2a6427886fd0e0a))) (q (q (w 0xf0458589e70a76 0x279e3878adb077a 0x4d4287848b087d 0x133421e8441068e) (w 0x1c2c1ec83290e22 0x1c2427a87071616 0x2c7e4f38adb09e2 0x18c4306837107c5)) (q (w 0xcac1a583490396 0x2c7c21e853b09e2 0x2c2c38786fd0e0a 0x2ca20e5c9e715b6) (w 0x2c3c2d985b90556 0x13c43838709099a 0x1c443468adb09ea 0x72c1fe8403080a)))))) (q (q (q (q (q (w 0xca428d8b0b0e16 0xcae15e84708397 0x1c324f3c4eb1481 0xeda520c1cb14d2) (w 0x3545208a69857a 0x279c57c85610e0e 0x1c3c1e2866f0776 0x113c26349e78e16)) (q (w 0x28e051837495b7 0x1c341758adb13d9 0x143a1baca810e12 0x1442585c2d705a6) (w 0x70258fc51505ba 0xbe41898515039a 0x215422784b310a2 0xdd42e984f50e0e))) (q (q (w 0xf641948a810e12 0xdd64f381cb0e1a 0xed2593cadb05d5 0x35426c82af06f2) (w 0x12f42d1871114d2 0x2ca606a87070e1a 0x2cbe164819108f1 0x1b2c17c83871106)) (q (w 0x113c56d84b310a2 0x2ca452087069663 0x279c1ba85610ad2 0xeec38783c50cde) (w 0x28c1f14a418396 0x6419740a3911e 0x186c05140198662 0x1c142d184c5054e)))) (q (q (q (w 0xeda051c2e90dfa 0x3545948a411616 0xeec1ba85610ad2 0x1c3c1e2866f0396) (w 0xb243fa432f93ce 0x13162278a5886eb 0x121230dcb271661 0x2c94385432f865e)) (q (w 0x1fd62018711158e 0x1c24447c44f0965 0x1c1c23582e705d2 0xffc20086fd0e0a) (w 0x1234468851093cf 0xa3437d8aa913da 0x1c2c2dc8275051e 0x1a341fe87f5158e))) (q (q (w 0x10ec2018711080a 0x10e4568443b865e 0x1fd6386870b13ce 0x186c38482e908d5) (w 0x15842b687070fea 0x1bf4382843b0b9a 0x1c341ec870f0652 0xcbc1ff84010396)) (q (w 0x11ae1bc852e8877 0x12a422484c7155d 0x12f4593870905d2 0x11da30dc4030e22) (w 0x234615e87f5831a 0x2b82235c54908d5 0x174c2788709089e 0xf641948707148a))))) (q (q (q (q (w 0x72c563870b0e1a 0x27ac19784030e22 0x290606a83b693cf 0x1c1c19785cd0c35) (w 0x1c3438789e70ac2 0xaf423b461b8396 0xabc24688d0955f 0xa3c14685491552)) (q (w 0x291430d85b914f6 0x1c44202868d07fa 0x72c386832f0806 0x1c3c4f385610e0e) (w 0x18541a680188c37 0x6637e87050bee 0x185610a854b0a61 0x1f4426a84931552))) (q (q (w 0x641748709089e 0x1c1c38682cd057a 0x1c2417482b48033 0x1c1425e801905d6) (w 0x10040e5870d0dfa 0xcbc201871107fe 0x1c3c4f385610b9a 0x6630d870b069a)) (q (w 0x2aa40c6849308ed 0x1c1c15e828f051a 0x4d422241cb8b72 0x72c20183d9087e) (w 0x186c385834d0032 0x1a3421d89e70ac2 0xff420184050e22 0x663878329065e)))) (q (q (q (w 0x15d20e5c1550df5 0x17dc3148573033a 0xad61468aa8833b 0x672197c1091105) (w 0x2b6c365419d8a76 0x1f4c57344018706 0xfcc1fb830105ea 0x133c17a84b28877)) (q (w 0xb2449b8476887f 0xfdc18081091106 0xd94289449387e6 0x70432681cd0c9e) (w 0xfe402580f70d5a 0xabc26782f5096e 0x15cc23d849306ee 0x14ec346819d059a))) (q (q (w 0x1bf43828411081a 0x1c24200870d07fa 0x1c1c275870b09e2 0x2bb20cec70109ea) (w 0x133447d8b0f073a 0x1c44204819c859b 0x1c2c3848401059a 0x13d427584f10e0e)) (q (w 0xff400c87010e1e 0xe140858882833b 0xee2200c3f307f2 0xc64048449381a6) (w 0x294406989e48a27 0x6760ce85d28c37 0x242468c0d91579 0x92418c80e701d2))))))))) (q (q (q (q (q (q (q (q (w 0x193c3f4899707ae 0xe7422782d508de 0x14cc29b83b90c9a 0x2c406b86ad00fe) (w 0x13457388d11106 0xe0c1f983f701ee 0x15842af87070e1a 0xff43878329033a)) (q (w 0x25d2073c0190e02 0xc041578883057a 0xdd420040e985ea 0x10ec576838501d2) (w 0x13d427887070e12 0x1c04208868d0ba6 0xf1433783bb07fa 0x1c2c166870881d3))) (q (q (w 0x7220cec4eb09e2 0x11f428085070622 0x1c440ce85d28393 0x1c041fe851b01d2) (w 0x3a638780e70032 0x3a20cec38315d5 0xeec0ce870d0abe 0x1c0438783fd01ce)) (q (w 0x17c431640e78032 0x24ac085842881d3 0x10ee15e83b086eb 0x169a316c0e70909) (w 0x24de37d86f904fa 0x11da4f3c1490531 0xaf4245893f048e 0x1f4417083b0948b)))) (q (q (q (w 0x1a32528c6cb057a 0xc041fd810b118e 0xeec5328a0f1106 0x2b2426348c78a76) (w 0xddc58e830d055e 0x1c1425188c706de 0x1c041de83c10dfa 0x1c3454f853b09fa)) (q (w 0xaac1ba43bd93da 0xe0c36583010552 0x283c4418a9f06eb 0xef41c1819d14ca) (w 0x1c041dd80e70b42 0x39e387862d0032 0xb3441f82bd1481 0xef60e781c0859b))) (q (q (w 0x241c1d948c78b72 0xece463883f1616 0xecc1bb83eb161d 0x12cc25a82f50602) (w 0x2a7c26682cd08a6 0x18b41e2866f0776 0x1c4400c87010e1e 0xaf44f642cd81ce)) (q (w 0xe0c0ce83b1107e 0xeec0738711059a 0x39e31680190e02 0x2be2166c10b1255) (w 0x3544b840e781ce 0x39c2af870d0767 0x18b41dd83c50cde 0x6638780190e02))))) (q (q (q (q (w 0x1c34073c5990df1 0xd40d9462d8032 0x231e29c8a5e8367 0x11ca483ca350e21) (w 0x111251ac47905ae 0xd1c2874abd869a 0x2bae52d87009593 0x113c447831510a1)) (q (w 0x2c7616483b695f3 0x186c592ca830d59 0x1b2c16a83b9018a 0x1be407b859d0e12) (w 0x6741fb83f3009a 0x18b600c862d0706 0xeec593cb0b0761 0x164c3888b23099a))) (q (q (w 0x2882591c59d0e12 0xed406286ad01f2 0x1c2c1a6843d0776 0x20fc20d868d1646) (w 0x164c38687110706 0x2062510c3fd0b32 0x2c9c591c2db05c2 0x288437c4b27899a)) (q (w 0x6457580190c5a 0x18b629385b48033 0x288606980cf1105 0x2142575c0b9016d) (w 0xb84549462d8c5a 0x15c62b885a69653 0x2cc615582d31379 0x1c02514c2ab1451)))) (q (q (q (w 0x5a42904b33940a 0x2cd626c8b0e82d3 0xcc259bc30707f1 0x643814b3985d2) (w 0x106420a82ae8033 0x2cec24789589677 0x2b4a59ec68d082a 0x2b4e25984bb0642)) (q (w 0x2aca59fc3cd055d 0xd342214b4193f6 0x27aa5a2c70b1687 0x2b1a4f5c7070ac6) (w 0xeda5a3c7070ac6 0x125440c4b49857e 0x2d2e1a3834d0e16 0x16ca56fcadf090d))) (q (q (w 0xb9c4844b4d89b2 0x24261fb83f906de 0xd1c1a68ab10e15 0xaf41e683b6969f) (w 0x8f41d4858896a3 0x12c45a9c47108e6 0x4c25aac3f707f2 0x143c5058b5501ee)) (q (w 0x1c2c2448347065a 0x13d4383801909d6 0xac1c28882865b 0x25625aac47108e6) (w 0x2d5e2448a2f072e 0x2d54258850f103a 0x12241fb83f90602 0x11cc11e8588903b)))))) (q (q (q (q (q (w 0x2d6617a82ae96ab 0xb541d483c907e6 0xdaa5adc47116aa 0x144428781a713e2) (w 0x154c1f984b113e3 0x16245ab82ab055a 0x12245ad8a2f12b2 0x133c1b2850e96bb)) (q (w 0xeec505844496bf 0xfcc1c98b3e96c3 0xcb45b08b5c967f 0x13d427587070e16) (w 0xcb638180190652 0x2cfc2588ac916c1 0x3dc326864f16be 0x122440e8b5d16b6))) (q (q (w 0x207638180190652 0xaba564c4cf0965 0xf241574b3f892a 0xcb42e94b5b879a) (w 0x702196c7010d5a 0x12ec26b8b5d8096 0x2b141db4b5f8966 0xfe407b8b5f08d2)) (q (w 0x256424782af05ea 0xeec3eb4ac595da 0xd340a48ac516c3 0x1c1c40e870b0df6) (w 0x1c3400c832d0ac6 0xcb638086ad0e06 0xcaa40ec48f08e1 0x36458e432b891e)))) (q (q (q (w 0xe140258882958b 0xbd41f983f90976 0xec25b1c32b055e 0xabc44182bd070a) (w 0xaba5b2c2f50602 0x25621e9c3d507a6 0x2d0443e841514da 0x12241fe8a0b0df6)) (q (w 0xe844ac4a6d8032 0x2da62448a2f16cf 0x1ece1cd831b0f65 0x2dae155849512b1) (w 0x143a536ca6d13d9 0x2da45ad87b3099e 0x29b42b187070912 0x2cf2536c70d0032))) (q (q (w 0x2cf61fe8443027a 0x64536870b069a 0x1c2c1a683fd143e 0x1c2c5a3870314da) (w 0xcb4381870d14da 0x2aa2196c7010d5a 0x16240ea8a6d834e 0x12242dc85110aa2)) (q (w 0x11da5a3c4cd11f6 0x2c74164848f0052 0x2d9617a8b65055e 0x2db626a88a30b71) (w 0x16245b7c23f076d 0x134c157848f057a 0x10041c2810d0c8a 0x2b141f983f916c6))))) (q (q (q (q (w 0x2d8e00c8afd16ca 0x1fba5b2c4d3055d 0x1334244850f1416 0x19140e04b718776) (w 0x134c5b684b70966 0x2d8c5ad82f512e6 0x2d7425d4b638032 0x2d8c4f54b5d96da)) (q (w 0x2d8e19687010e1a 0x20fc20d8b4b1465 0x641968b6307fa 0xcb635687030e02) (w 0x162423983771611 0x2b7a519c48912b2 0x140428282d10336 0x110c2228409081a))) (q (q (w 0x117c2b386fd0e0a 0x282c00c8711069a 0x66e00c8a330e16 0xe1456fc10907ed) (w 0x2c2620082f71106 0x28cc38584bf0335 0x66e00c871109e2 0x1bec43e87e91565)) (q (w 0xf245ad8b0907e6 0xea4164866f0286 0x64244847107a2 0x21f638484550336) (w 0x19ba519c3bb14f9 0x640a18ab387a2 0x1c2c1a68b4b888a 0x11540cd83bb10fa)))) (q (q (q (w 0x13c457f419b8e12 0x66c580487d8e12 0x1ab438187010e1a 0x66e196870909e2) (w 0x2d8e1db824108e9 0x2d525b9c32d153d 0xbdc5734b758912 0x22fa573c3f307ee)) (q (w 0x1c4291820d041e 0x13c43d78333094a 0x23a038c4c3069a 0xedc06a81610072) (w 0x1be40fd80710562 0x2aa40ed86fb0f5a 0x16cc2dc85390aa2 0x140428384bd03da))) (q (q (w 0x13c436486fd0e0a 0x114381834d0032 0x220c01d82f707f2 0x2c24573836f070a) (w 0x11ec2478491055e 0x2d5400c8ac515da 0x158c3838b750e16 0x1c24356870d16e6)) (q (w 0x66c00c832d08aa 0x1fa428740718e02 0x2d6c1e483f309b2 0x7ee24484710752) (w 0x8361a683bb1695 0x12962a882590b05 0x640fd820d0e15 0x1c340cd80711602))))))) (q (q (q (q (q (q (w 0x115435687030e02 0x1c6196870909e2 0x66e00c8b4f1679 0x1c340cd887d0e0d) (w 0x645a7843c8337 0x66c58083bb07fa 0x66e38484f10e1a 0xaf40fdcb630b11)) (q (w 0x1c1c5ad848f041b 0x20fc20b85d30ac6 0x115427880710336 0x1c3400c832d0e12) (w 0x1c635687030e02 0xfe20cdc2f51381 0x39c038432d96ba 0xb744ac40718e1a))) (q (q (w 0x2b0438640e78556 0x27c2364c0710a47 0x14e42a982ad12a6 0x122451789590b12) (w 0x13ac383870b1452 0x174c388832909ea 0x165c38187110806 0x6403883d90e1a)) (q (w 0x9f45a08b4490fb 0x1c1c50586f90df6 0x64356887d0ac6 0x1c438884030e1a) (w 0x9642c2487d8e06 0x16e24e0c55312a7 0x2b0626a8a0b851e 0x29ba573c2e71621)))) (q (q (q (w 0xd1c18d89f106ce 0x143c1fe85890aa2 0x13345a38489145e 0x27c600c87030652) (w 0xad62db89830569 0x1244588c25d0b11 0xad42a88aa9167b 0xff4202868d1582)) (q (w 0x27c4385834d1532 0x21f400c870300e2 0x14440d38588856b 0x3ca4f8c4cd092e) (w 0x15445544a99806a 0x165c15a89ea968f 0x219215ac70d00e2 0x156a432c4f509d6))) (q (q (w 0x1b225a5c49d02fa 0x165c54046c989d6 0x2d7603887090e1a 0x2d725b1c34d12c5) (w 0xa3c5544b5d856a 0x13c45684b73851a 0x16e4385834d0e12 0xff4202868d16e6)) (q (w 0x1c1c248848908f6 0x1c2c4b0870d0ac6 0x2d742b187070912 0x1c24174870d0b2e) (w 0x21f43818071056a 0xd1c5484b778032 0x16e2548c50f08e2 0x2aa451482af09be))))) (q (q (q (q (w 0x153c2a88b3d16e6 0x2d742b185810e0e 0x1c341fe84050d1a 0x21f4381807107b2) (w 0x2a425aecb770032 0x154459e8aa909be 0x2d142c0854f055e 0x97c33786fb02b6)) (q (w 0x11541ec85891452 0xad438482e909e2 0x6443e870300e2 0x165c5808b5d16ee) (w 0xad438484f10e1a 0x292c34542b580e2 0xeec00c83d10cde 0x291a43ec071056a))) (q (q (w 0x122458c4a47818a 0x2c061dd89b89523 0xf4433786fb02b6 0x2dcc56885bc9633) (w 0x28e41fe84050d1a 0x1224248870b069a 0xeec038847b0af2 0x1734381887d0e22)) (q (w 0x29f25a2c2b50032 0xf441dd866f1496 0xd34426870a96bb 0x1c445a28b5d068e) (w 0xad45ad870310fa 0x2b043464b458032 0x174a5aec3fd080a 0x2dc43854b7790ca)))) (q (q (q (w 0x1c4415a80190d92 0x165c54f86ad10fa 0x1c0c5a2870d00e2 0x1c34038859713d6) (w 0xb541d486ca80e3 0x26fc36542b58fa2 0x100c0388019079a 0x1c41e686cb138a)) (q (w 0xb5c1d846c98032 0xdbc4e2c6cb10fb 0x254a4f5c5c71456 0x7fc3274a2b8a8e) (w 0x2d161a3834f0a2a 0x27aa5b8c5c707c5 0x1c4436487110806 0x14e449b4b7980e2))) (q (q (w 0x2de42e38581126f 0x1c4436480190806 0x27161c189c496f3 0xe0c1ba8abb0769) (w 0xe2429b4b7b833a 0x2dfe2278b5496fb 0x1b245bc8b7b0e01 0x1b2603887030e22)) (q (w 0x107c37c86eb1511 0x1b2c5268a7b06de 0x171c5ad83cd09a6 0x2d744f546eb8a86) (w 0x260c2c08a2b1552 0x1bae2a187030dd6 0x27ae175883f1499 0x27ac1e689c50b01)))))) (q (q (q (q (q (w 0x1b242a186eb0e02 0x1c1a364c01900e2 0x12fc54246eb9522 0x26fc29749c5869a) (w 0x27ae567852e937f 0x1bac22f8451137d 0xeec201857900e2 0x56c4dc49bf8032)) (q (w 0x2a460ff8518950b 0x9f45a04b7989ba 0x160c12f8a629683 0x100c49b84030032) (w 0x1c444df85c70776 0x1a3249bc7030d92 0xff420285b716e6 0x1c1c3758491137f))) (q (q (w 0x2dc61b78b708dd7 0x2dc453d84d9162d 0xba422f84510a5e 0x1bea53dc3bb0e12) (w 0xff42db827513ee 0x1bac2c18a610496 0x2d6c1e8866f14f6 0x1c400c85430776)) (q (w 0x1bae3648703126e 0x100c5b88329138d 0x2d8c3858489092a 0x1c2417485cd0032) (w 0x171c459493788f6 0x137455448b38806 0x19bc549850f04c6 0x6421e8a61068e)))) (q (q (q (w 0x28a530c7110806 0x1c428d83c3077e 0x171c5308a2d0806 0x22cc38585890a8e) (w 0x1c4449b85810a72 0x28e00c80710e12 0x72e5b981cb0d19 0x72c459cad10b69)) (q (w 0x260c2e6834d0886 0x1c42a1858108f6 0x11444f549378032 0x171c49b870b0912) (w 0x150c2c0870905d2 0x26fc00c80710146 0x1bac05185431306 0x1b24381801900e2))) (q (q (w 0x1c2c24484508147 0x11ec2bc89c50a5e 0x8dc29946eb8e12 0xfca4e2c583126f) (w 0x2aa24f5c321062e 0x1464327820116f2 0x10f4516c347069e 0x28e438589c50a8e)) (q (w 0x27ac1dd85cd0dd6 0x1c41c1801916b6 0x298620b8a4c8dd7 0x2d6c4f586eb0e22) (w 0x1c0c03880190706 0x1bae05187010d92 0xee453dc0c51505 0x15e4297845108d2))))) (q (q (q (q (w 0x2c5e1e8866f0286 0x1c2c4e285471459 0x50c58b8a33069a 0x27ac33780f70d5a) (w 0xe0c5ad83d107ee 0x1b24381801900e2 0x1bac1fe80a30e02 0xe0c4f58b5a8dd7)) (q (w 0x12244b1870a938b 0x11ec16b89c7169e 0xec438887090652 0xff44e9858092c7) (w 0x274e38884bf033a 0x2ac4516c31b055d 0x8ec29b4a33857a 0x16242a28a3308a2))) (q (q (w 0x258c4e9870b0b02 0x6741c183b50762 0x1c438485c70b9a 0x21f441f49638032) (w 0x150c2c0819d0706 0x28c38086eb12c6 0x1c0c00c80710d92 0x16445bb80188147)) (q (w 0xad44f646c98146 0x1b2454f80a300e2 0x2a0215ac0a30b22 0xf3436587090b1e) (w 0x1c0405180190706 0x1c2215ac071056a 0xad438846c9956e 0x134c529866e856b)))) (q (q (q (w 0xeec3818b5b07a2 0x1bae03882b50032 0x1b9a43ec0a30ba5 0x1bac38484f10146) (w 0x2d6c4e28a608dd7 0xad4375870112c7 0x279215ac01900e2 0x1c22375caa904c2)) (q (w 0x13c4432870716fe 0x1c415a887d09ea 0x164047487d8032 0x145c2688a6c938b) (w 0x241c43e49d38a1e 0x9d40e5829890fb 0xd3437d88b30496 0x11ec2c289830e06))) (q (q (w 0xad42a1858110ca 0x219600c887d00e2 0x72c459c4db0b69 0x28c54f41cb8dd6) (w 0x16d45a28afa8147 0x136452646eb899a 0xdf441f8907855e 0x1c042cd80a293cb)) (q (w 0x1c24228852f13ca 0x12540e584430dd6 0x1c0c432870b0912 0x150c2c285811306) (w 0x6403882b510fa 0x16dc0ee8afa8147 0x161405183fd149a 0xad443e85431306)))))))) (q (q (q (q (q (q (q (w 0xcaa00cc01900e2 0x2b243dc4071889e 0x28e178883b08a6 0x13bc44e84890e0d) (w 0x133c15741cb8e12 0x1bae1dd8484856b 0x1c0a432c2c308e1 0xe4c3f146eb8dd6)) (q (w 0xc5418b85b290fb 0x27b62b187071076 0x20ec55487b316d9 0x115423b82f1031a) (w 0x1c1c43282c3094a 0x28ce5ad870d0ac6 0x229a529c0651515 0xbfc19e834500ea))) (q (q (w 0x28bc120847908aa 0xedc1cb8abb0b0a 0x1c1c53f82c3137a 0x1ab2530c70d0ac6) (w 0x29b61a080650ff6 0x1bfa540c1d30381 0x29ac37c801914da 0xb143f383b694db)) (q (w 0x1ab432086f88fcf 0x257a536ca6d05ce 0x2a7e1578a8b8a9e 0x2a2a55bc41d15f9) (w 0x21943834a8b8556 0x1c2422a81cb09de 0x2aee1cb82ae8397 0x1bfc1ec8a610a45)))) (q (q (q (w 0x220a291c6eb0032 0xd1257dc07700ea 0x28bc4538afb146e 0xdbc4de839706f6) (w 0x165c1ec8a7f0586 0x29c437f4a378e1a 0x29b451b87b90032 0x1bac38180190dfe)) (q (w 0x12240c945238a46 0xbfc0e04a37892e 0xcf452589fa94db 0x220c06a82fd0cde) (w 0xb0c5628385076e 0x1bfc2b1870714fe 0x2bec5374afd8032 0xbec19e8345068e))) (q (q (w 0x2ba2537c0190dfe 0x29bc0e5c7090396 0x2bf453f82c3070a 0x2ba600c86ff0e1a) (w 0x2c5e1d083970fc5 0x1bac2918ae90e01 0x2c0c1574ae98e06 0xd0402381c09607)) (q (w 0xabc1d08aec968b 0xc7445280e70a12 0x16ac16e8580969f 0x2d145a7832d107e) (w 0xbec25984bb03a6 0x2bf400c86ff0396 0xaba0e5c70d0e02 0x1b5257ec83f160a))))) (q (q (q (q (w 0x72a582c7090b2a 0x1c0c2918ae908a6 0x2b8c1a141cb8dd6 0x148e161883b0fce) (w 0x148a05ec0bd0469 0x2832574ca7f070a 0x3dc5294b458b2e 0x2d3e36a870894a7)) (q (w 0x298a5b1cb3b07f1 0x20ec1788a638fa6 0x2dc61dd80190dfe 0x2bc1db4b778e06) (w 0x148e53f82c30a46 0x2dde00c86ff16ee 0x2dee15784d3161d 0xd125bfc347143d))) (q (q (w 0x229c1bd8afb15ce 0x29fc161836f137a 0x2ddc5bf87010e1a 0x2b9e38180190dfe) (w 0x2d125bbcac30e19 0x72c387855f15ce 0x2dc2573c7010e1a 0x5a25b8c3bb142e)) (q (w 0x14ec56184fb0c4a 0xe541cb88fb0e22 0x2dc453f89bd06de 0x128c2af845f0586) (w 0x1c042cb80190dfe 0x298a0b4c4fd0e1a 0x2ddc50b83bb0146 0x6437f870f0776)))) (q (q (q (w 0xaac15b89bc8147 0x1896023834089f7 0x1102531c2ff0976 0xdec1da8a650c36) (w 0x133c1578a631106 0x1bfc38787e7128a 0x29c405184530032 0x1c3c0b480a309f6)) (q (w 0x2b9c38080190dfe 0x20ea051c1cb0e06 0x1bfc1dd87d5142e 0x1c3c386853b0032) (w 0xadc48984b282d3 0xbec574833d08a6 0x1c342c680190dfe 0x29fc1c28a6e8c37))) (q (q (w 0x1f5600c86ff0586 0x1ee423e8ad10965 0xd1c3ea870708a6 0xbec38781690c36) (w 0x5a638580190dfe 0x1ecc3f1839316f5 0x20fc196461b85b6 0x20ec19e8453056e)) (q (w 0x2bc537491385f6 0x20fc15b880f0762 0x186c3ea8453065a 0xbec0b487111226) (w 0x21f20b4c0190dfe 0x5a4381461b8736 0x1f3a0b4c0a30396 0x1f541ad861b0fa6)))))) (q (q (q (q (q (w 0x1bfc17d87031076 0x163424147d58032 0x12f426687110907 0x1c3c3ea84530966) (w 0x28c17d870d0396 0x28e0b480190dfe 0x26f41bd8afb114d 0x19ba0b4c2c314fe)) (q (w 0xeec1e283b71442 0x1f561788ac886f7 0x21f653187e71105 0x229e17d8a5307f1) (w 0x1f8c1fc80b315e1 0x2b3c4f7491385f6 0xb840248309055a 0x148c41d8343154e))) (q (q (w 0x1c3438485950396 0x28c22a88650586 0x288638080190dfe 0x28841a3843d0e05) (w 0xf144fc83b69443 0x35c4db49f98776 0x94157888306ee 0xd0c17082ef05fa)) (q (w 0x299616185231076 0x11e44fc8a21142e 0x1c3c38182c310ca 0x1bfc05184550396) (w 0x14ec4224a178032 0x288619b83f2908b 0x285c537c6d50e0d 0x157c05187090b2a)))) (q (q (q (w 0x28e38681cb0e1e 0x59a0e5c2ab0845 0xadc3654167843a 0x12162428702843b) (w 0x285e5258ab30a45 0x150630886370a81 0xbac15782f1111d 0x18de227807108d6)) (q (w 0xd841e88aa3055d 0x285c327866f06ba 0x24e250bca311496 0xcbc2144a31862a) (w 0xfec15482ab06ea 0xbec36587e31432 0xb8443e432f8706 0x1f443f2838705ba))) (q (q (w 0xdd6161844f14a2 0x110a43ec2ef0fa5 0xeec2918347142e 0x285e38780190dfe) (w 0x1502525cb0707c9 0xd02111c2230722 0x2bec4418a5185fe 0xe1c06b83b494e3)) (q (w 0x1f9c538864e954f 0x29ac221834706b2 0xde42a2852e94e3 0xd0c17989329567) (w 0x193c4418afb0682 0x110c1a383590fce 0x88c2d1493394d6 0x2acc49942238b52))))) (q (q (q (q (w 0x1c2c5538a7108a2 0xec2499c70f0776 0xd74157421d843a 0x1bfc1978b3294e3) (w 0xcbe38880a30032 0x285c00c89330dfd 0x24ce38180a3090a 0x2902503ca070e01)) (q (w 0x15843838a178586 0x1c041ba8a969593 0x19bc56482c30f52 0x1bfc1dd8567078a) (w 0x2b241974a978032 0x1bfc1dd83c50cde 0x24cc54b87b90032 0x1b2438180a3090a))) (q (q (w 0xf143378ac90e22 0x1ee400c86ff0776 0x1c0c0518485152e 0xbc43e5432f9266) (w 0x8741c18a068d93 0x174a3e5c0190dfe 0xeec1e2866f1592 0x2a5c3dc80190dfe)) (q (w 0x1ea4486819c940f 0x1c042cd8a06921b 0xcbc3e58709121a 0x19bc5648a970f72) (w 0x12141dd8933078a 0x28c38180190dfe 0x1f2e18b850e865f 0x24361ad84891076)))) (q (q (q (w 0x236a499c2f10679 0x149c43248db86b6 0x281e2448a2f14fe 0xed42c2823b0a69) (w 0x2a4a29ac3790a8a 0x2a5e157835f092a 0x193c35681470ff5 0xd04380806500ea)) (q (w 0x193e49882f31256 0x12dc1ad87e70d55 0xe1c1bc82eb055e 0xd7c49e46ab843a) (w 0x1c242c786d4927b 0x16242a389d28dab 0xbfc35549d38b02 0x1f9c4e98883092a))) (q (q (w 0xde446d821d070e 0x193c54b49d3843a 0x2a9c29a88830df2 0x1c3c4e98a0708a2) (w 0x6437f83bb0fce 0xd6c5598a968a6b 0x281c4e984510a6a 0xeec38780190dfe)) (q (w 0xcbc0518703090a 0x2c8c4b682ae890b 0x69c28b4535899a 0x23ec1ca86ca8c9f) (w 0x281c2288976940f 0xd6c28482af149a 0x150c2c08495145e 0x14540ea85b4940f))))))) (q (q (q (q (q (q (w 0x89426c8aa91567 0x11442358531055e 0x28bc4c1858513a6 0x281c2a18581092a) (w 0x1c0c38784851632 0x6437f832f0146 0x20ec5468342890b 0xde436549d38586)) (q (w 0xde446d4a07855e 0x2a3a546ca7f0a46 0x281a554c2a9056e 0xcf2355c6ab05e2) (w 0xadc3f3834315c6 0x8741c386ab06be 0x2a3438385610daa 0x127a10ec0190dfe))) (q (q (w 0x874388449f862e 0x1aae3e58a92843b 0x87224fc49f1289 0x121419780a30dd6) (w 0x1241bd8440843b 0x1bfc36ac343067a 0x11ac15746eb8032 0x251417584d908a2)) (q (w 0x6437f86eb0586 0x1bae53589fb0ace 0x1bac1af82b70da9 0x2c7a36ac0190dfe) (w 0x29ac36a46eb899a 0x1c0c1978485043a 0xc544ab40a38146 0x11ec5088a64843b)))) (q (q (q (w 0xcbe161886508f2 0x121644e858d15fd 0x1c1c36ac48910c9 0x1f2e2af85630e1e) (w 0xbbc232847b1525 0x255e1a183410562 0x244a4fcc2c313f1 0x100c38083fd0fde)) (q (w 0x6437f87030146 0x12fc19787068fdf 0x1c2422a889d090a 0x1c0400c86ff0fde) (w 0x1c3438180a30806 0x2d7c56b432f8e16 0xd140118b1d08a6 0xbec1fc8401058a))) (q (q (w 0xa458482ae8803 0x148c1db847905ba 0x1c1c161886515da 0xeec2008455090a) (w 0x104434683fd065e 0x28c38884030e02 0x1c3400c86ff0e06 0xd6c1af88b4865f)) (q (w 0x1c041fe89130fc6 0x1bfc38180a30806 0x14ec2b944018032 0x219436a847b0e1e) (w 0x1c442c68a6f0f96 0x6437f87cb0e12 0x1b544fc870e890b 0x1f2c2428a6f0fdf))))) (q (q (q (q (w 0x163400c86ff0e06 0x100422a87090e22 0xcbe388870d065e 0x1ab44418a7b1295) (w 0x21b41fb80f70212 0x104434683fd0706 0x1c0419780190dfe 0x1c0c05187110806)) (q (w 0x10060c88a42865f 0x11da242c38915bd 0x27b2388c191058e 0x12445b985bd063a) (w 0x29845198b5b0af2 0x157c2b1870f0e0e 0xe4c1c547cb8e1a 0x1be63fd86f89107))) (q (q (w 0xb0c1db80af14fd 0x19437c86ac9227 0xb0c22283470686 0x1c0c38080190dfe) (w 0x14440cf84768df3 0x13342dc8b73091a 0xe5c1ce8a7e93db 0x2cc05589b693f3)) (q (w 0x28461e48ab6940f 0x2d742598a6d0969 0x2d145a78a33899a 0x165c37c870708a6) (w 0x101434687cb0e1a 0xff419787030e02 0x290e00c86ff0146 0xd1438782ff06f5)))) (q (q (q (w 0x26f44f681691422 0xeec38182c30a46 0x10e41e081c882d3 0x114c5198a0c8393) (w 0x1f2c386859702d2 0x1c0c38084050d1a 0x6437f80a307fa 0xdee120858482d3)) (q (w 0x26f41db83970fca 0x29fc51484790fde 0x115453783bb0586 0x1f2c52181690e12) (w 0xcbc1fe80190dfe 0x1014346870d0b2e 0x5a638180a30e02 0x1f2e23882e10fc9))) (q (q (w 0x26fa3f7c2ad1669 0xd124f6cb5d168e 0x28c1fe82fb114e 0x229e00c86ff0586) (w 0xfdc4db80f7148d 0x20f45298344941b 0x28341bb82af05de 0x11e453282dd0586)) (q (w 0xb0c453845510ca 0xcbc0b480a307fa 0x2072453c0190dfe 0xbec196481d8572) (w 0x5a400c86ff07fa 0x28c4538453065e 0xcb618e82ae82d3 0x1c1c2b181691609)))))) (q (q (w 0xdd20b4c70d114e 0x1bfc2278a330c6e 0x1c0c38080a30032 0xbaa1bac32f02d2) (w 0x150c52689ed1302 0x1c041fe85610e1e 0x12641af881885d7 0x16e42938b730d96)) (w 0xff451984cd11f6 0x24cc4050d1a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,70375053058094),(14,515043509127709532471063355532),(47,9334975834338937225364),(56,1121529913650503881),(81,70375053164590),(94,73751411801025943633633427),(115,9298280542512233455817),(116,13318999609771288756258),(135,14631010459),(136,806211407535628314),(179,34458075464564892649193490),(180,1089941484876447776),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,95117554827398),(188,99515601338502),(192,562985691509096496),(196,1324114368224616454),(201,126455112851590),(205,1139539913509396685),(206,1094495670428696622),(208,1121523315976634537),(214,109413823348873),(217,70124486732194071539032209),(224,11544125578),(227,60482389129095748591603422651593867307),(228,11693395909564975410766462952783132671579639152706),(229,995415378108162204),(253,9187523510829668040902),(259,16107577488),(260,4058639506978097152017),(262,9187523510829668040905),(264,1378164161628233746),(268,133052988022930),(270,121510196502728),(273,1427417854162581457445396562946634865632149570),(306,302090619030650835145106874395),(313,4501415413990170116127),(339,14794739153262386675778),(346,1085497818096500936),(358,1094495119531548811),(373,5132051339615400530832843944468526),(374,12175328519691929477130),(405,136904701657289),(406,130306356682952),(407,1134977481150152736),(442,71032915279976611646390304),(445,1121530462130725015),(473,133605361385625),(478,12684976266),(489,136903761952921),(512,127008761307271),(515,38690238463185095252992029),(530,138553297944732),(531,4169401061505165950993),(541,127008090243273),(543,1085496717980950733),(550,14295441555),(552,15705358563),(553,16242229475),(554,16242262243),(555,508960089509019662),(563,531485236149411875),(565,139104530219221),(577,4722929499351238410332),(578,1094495670428213395),(579,13282196222757367775272),(585,115462009725063),(588,5132051341429416845866762236551214),(591,623996742093032377856596467912),(594,139104932921525),(610,76171477315286115515269330),(611,132506655146185),(612,2515288693821595292415957181939756),(613,13429788193594314162220),(637,1089990971088298185),(644,9187577559523492823249),(649,62871706699349633019265160),(657,1040450275138723886),(666,1139543212648243404),(672,2434178864865468816033824912195636),(690,1751966233731678310),(696,316950433490470847659435851833),(756,14351864145614343323654),(757,38690238463187845106073660),(758,14942159955973048975366),(759,14315123789751604543522),(760,15089887040847405711394),(761,3186967),(762,14794739135668052885538),(763,14499591248083033849922),(764,1801505829632753766),(765,990912328437547147),(766,3186983),(767,3350823),(768,4612167936026263920666),(771,80273610948675),(772,14315123807345938333762),(773,1819520228142235750),(774,14647165200672710262850),(775,1837534626651717734),(776,14942313105852063088706),(777,15052993570294320398402),(778,139104530219189),(779,3187019),(781,1058466323519676623),(782,282275719461735382393766887430),(785,80273610948638),(786,936862535503929483),(790,5132051339918259620950751416254652),(793,1035908187906162790),(794,1089951383434608754),(796,1080944184179867760),(797,702641815480746012),(798,1116972981198831736),(799,1053922586415644778),(800,414381198463688735),(801,508942495175229478),(802,1090000867430719627),(806,436892596644823057),(807,1085495067505270953),(822,684627416971264024),(837,563003285842886688),(853,9298244509318241714379),(868,1058459725644046478),(871,80273610948666),(873,80273610948672),(874,1121528813870399695),(876,927821796849270862),(878,981864992377716826),(880,80273610948703),(882,810746350761476242),(883,4722897968105995878491),(885,1139543212648112304),(887,36876185524866912287866959),(889,1085489020191482032),(891,1135006073687965820),(892,69823509439673407459672096),(904,127558852665479),(980,133605361385670),(981,79172421287985),(982,9664602161),(983,508960089509019718),(984,126457662546031),(985,14832836817),(986,113813011112078),(987,4464621033075656900678),(988,16108011631),(989,4058499894839557218321),(990,4722659247634904252433),(991,1117019159009239136),(992,1117019161626460249),(993,3468397745861227175958),(994,9150566911255912128534),(995,1117024659184681049),(996,94017909022854),(997,9150666051479267909830),(998,52782665293851),(999,1117012018828288152),(1000,1094503917638443206),(1001,14564294809),(1002,1085496717980852429),(1003,436897547735801887),(1004,1035947767907999771),(1005,4722897968105123438651),(1006,8855473062466563088465),(1007,1080943081916342302),(1008,4722915986902954598494),(1009,1058466873409683663),(1010,9150666051479267770566),(1011,118761216139399),(1012,119311240405195),(1013,977397681265098894),(1014,116562259992721),(1015,9335169527061703000269),(1016,7711315545692685795376),(1017,4722875425365424463904),(1018,127558852591785),(1019,15705260155),(1020,131956831281259),(1021,3468397745861227175950),(1022,3579078213603831308302),(1023,990912328101912715),(1024,1785951),(1025,4058765613815044628494),(1026,495454786104311822),(1027,79169199546399),(1028,76473708761179823231574216),(1029,1135043461982617785),(1030,4722929468561154244640),(1031,14027399318),(1032,1085484072456282312),(1033,8892366588004559020166),(1034,139104596893867),(1035,4612122903329330626591),(1036,1139543212648366288),(1037,1139543212648120490),(1038,1121523315976560841),(1039,136904768422041),(1040,1139547611231568050),(1041,6235720156976914792584),(1042,1056798),(1043,10201604120),(1044,1121528814205984976),(1045,138553095839802),(1046,1056826),(1047,138547122929729),(1048,14630789210),(1049,707150362641645626),(1050,1134987379708313724),(1051,80273610948704),(1052,2028448957264014187371642338213922),(1053,127007553347786),(1054,1139531116141191322),(1055,139103053766856),(1056,136905573728409),(1057,576493740873744414),(1058,4722929499351238279228),(1059,990912324880752787),(1060,1139547611231617208),(1061,120411019985043),(1062,1139543212446843085),(1063,136355683164224),(1064,8707921672962785788108),(1065,1139547611231699122),(1066,1094504467595583658),(1067,16644055165),(1068,127007553347726),(1069,114363102470286),(1070,1139547611231748312),(1071,16644964481),(1072,1139543210836205744),(1073,2031745),(1074,127558852821199),(1075,423363655887929358),(1076,936862535235272838),(1077,13825204270),(1078,990912328639307915),(1079,131957099716638),(1080,126457662529566),(1081,128656685785118),(1082,16912441374),(1083,1134992872366907451),(1084,1035913683047817277),(1085,1089956879381569597),(1086,986407629298950297),(1087,113257147269167),(1088,13825335360),(1089,1089990971155439762),(1090,15435874399),(1091,1089999759597133854),(1092,1089999759597133919),(1093,409860003831472150),(1094,118761551216787),(1095,1094504467595583690),(1096,132505111175335),(1097,9150670557827942449320),(1098,131957099716711),(1099,126454307012635),(1100,132505715417264),(1101,8855414550312466382990),(1102,16108044399),(1103,36876185524866361928048666),(1104,1135026963334561885),(1105,129206173802669),(1106,1135039063399211180),(1108,1040445877024571527),(1109,4501487472134567878682),(1110,563014831990120539),(1111,37783396483988588099002448),(1112,101716705247376),(1113,1139544862318100653),(1114,120410684883144),(1115,65289669010057027776749704),(1116,797197610338566158),(1117,38690238463185095320100893),(1118,4058765613814977445902),(1119,2028404384168011861222355525255174),(1120,1135043453391888414),(1121,4058576456033222402062),(1122,3505174133821935853582),(1123,1103448436743397464),(1124,7711315545692685828144),(1125,427874953908797466),(1126,770182610516664346),(1127,1135028616293875868),(1128,15503868039),(1129,851250702679736352),(1130,72846488431803294284185632),(1131,136347495784491),(1132,38690238463189493702164509),(1133,132505379938511),(1134,316950433490470860304020889629),(1135,4612208489316852654109),(1136,129207784136843),(1137,386275982495474813114642038843),(1138,1058466322848465038),(1139,8744333220418295660604),(1140,581892875490488782517126791228),(1141,129207784038539),(1142,4169432588352294871057),(1143,1139543212648317098),(1144,1687647),(1145,15772246111),(1146,139104060407925),(1147,4722659249284775673885),(1148,38689795687284129957158959),(1149,1139544862318485724),(1150,38689795687281930933903407),(1151,10201325592),(1152,644075223075119146),(1153,8744333213820420489264),(1154,1139531116342493384),(1155,76473745663681218024734920),(1156,42041298039075053200664932276153180258),(1157,778286),(1158,1121528813870244045),(1159,15704342623),(1160,139104060407989),(1161,127008090218643),(1162,1085481323140268174),(1163,139102986403949),(1164,1085497268072218825),(1165,481939042574352426),(1166,851250702679670816),(1167,1139545411738575036),(1168,1058466323049865370),(1169,131951059542065),(1170,1080943079768596527),(1171,778304),(1172,118761148981398),(1173,133605361270938),(1174,38690238422653799192199216),(1175,127007486197902),(1176,114363102093451),(1177,1058460275534569670),(1178,702630265642000443),(1179,134156727763129),(1180,121510599164104),(1181,121510129442966),(1182,132505044336841),(1183,14094508182),(1184,8486448143091195101318),(1185,950374433964998806),(1186,9150670557827942711496),(1187,134704738697416),(1188,103915929870492),(1189,115462613680263),(1190,8080651300866335768730),(1191,119311240364231),(1192,120410617782426),(1193,136905573990581),(1194,58828167438379),(1195,343044673596305119625230918826234414424162),(1196,9298280542513307254996),(1197,136903694680169),(1198,38690090848701209583083568),(1199,9187577558973267247304),(1200,4381302565914079940212204117811274),(1201,1139547611231641817),(1202,1135043461982617789),(1203,36875705900513246224801823),(1204,4169459582458442948622),(1205,9039481125597648486460),(1206,139104060383445),(1207,16912490593),(1208,133605361385622),(1209,1139539913039519898),(1210,112163474841735),(1211,133605831188693),(1212,1094498968963555482),(1213,4722659249284238802973),(1214,1058466322915647686),(1215,136905574121673),(1216,136905573867689),(1217,136905573990569),(1218,1080979917300957243),(1219,553960348433203222),(1220,698109621436669974),(1221,4722915988552356315230),(1222,4612235522460495913054),(1223,37782879889577884168896591),(1224,127007620407462),(1225,1099011915513651410),(1226,1139544860908822701),(1227,8634067138824709456076),(1228,544971293066723360),(1229,9298244509318241820880),(1230,4501537040870950027329),(1231,9003002016999626956948),(1232,133605831123122),(1233,563012083009732682),(1234,109412682498185),(1235,1121528813870252208),(1236,4722897966455855997007),(1237,32342234076958386618097693),(1238,36876296263881448235851818),(1239,355801964828901393),(1240,3468253615829677219862),(1241,7785453852792479875210),(1242,5756068777307792465944),(1243,127007687565462),(1244,3579091739248066830368),(1245,4722915988552020713566),(1246,1089990971088339142),(1247,76473560858391335515414574),(1248,136903694917813),(1249,1139539913509298381),(1250,53199119357155448965939336),(1251,1035946675645563080),(1252,4169459615997977436239),(1253,133604756594739),(1254,33249039131134402605752334),(1255,33249039131134402605867025),(1256,38689205319406831901343773),(1257,8634116677870720508108),(1258,14497235123),(1259,132506655146153),(1260,38689205319405182030258208),(1261,38690090776634818377809945),(1262,38690238350587407987572768),(1263,8596714223584733315142),(1264,8154037394664548139040),(1265,126455716831366),(1266,76473745663681217957617864),(1267,4722803367771655045151),(1268,38690238350587407785787421),(1269,130306826453197),(1271,1117009269914927302),(1272,9335174030111171870889),(1273,4722929497701635309627),(1274,544971293066526745),(1275,4722803367771655045145),(1276,134705678295247),(1277,7711315536895518933024),(1278,72544035255679487509848158),(1279,129758144053323),(1280,38689795687284131098124336),(1281,4612235490020875804698),(1282,4722929497701635309659),(1283,127007485812883),(1284,36574359983911165934452806),(1285,1139540462862180509),(1287,14497235079),(1289,38689205319407381657427993),(1290,114363102478471),(1291,127008090218649),(1292,115462614106247),(1293,38689205319407381657427997),(1294,76473524199155797715034265),(1295,8006463442074871758928),(1296,8117553796213345214663),(1297,38690238350587407987507232),(1298,9335169527061367455961),(1299,136904701657257),(1300,1089998118048170185),(1301,136905506881717),(1302,121510263660744),(1303,1121530463808970968),(1304,121510599155912),(1306,127008761258150),(1307,1121528814004134022),(1308,38689795628729639025442895),(1309,136905573990579),(1310,134156727894201),(1311,136905506963637),(1312,14497136793),(1314,132506655015113),(1315,680095223866720282),(1316,38689205319405182097301529),(1317,65287528831902926060085274),(1318,1139547611231781084),(1319,62870046267194771252543623),(1320,1058460275534053515),(1322,1080992019110232231),(1323,136905506832565),(1324,9298276039463033012434),(1325,8255135790),(1326,9335110967620082966728),(1327,544999334170386520),(1329,1058470171206344843),(1331,74962293209726506625507528),(1332,127008090169494),(1333,6509936673),(1336,954878033860821137),(1337,136905573990551),(1338,103915862712458),(1339,3468402267055859392541),(1340,1139544861982810325),(1341,680096872194629658),(1342,4722803380417381130272),(1343,127008090243279),(1344,15906201738),(1345,436866758121570326),(1346,3579091739248066830361),(1347,4722875449008146145360),(1348,4501442453732627988506),(1349,9335174029561080512725),(1351,8634058125577939419334),(1352,8892393620597372199057),(1353,9298244509318241714380),(1354,4722911454162711740441),(1355,76171514199766512648708300),(1356,65288783422205408773849233),(1357,9335151511563212128460),(1358,1012672734756945604285477224482),(1359,76473745650164371560169672),(1360,9187573055923462799573),(1361,1094501717541298383),(1362,133597307232307),(1363,16309223571),(1364,1053962173532463305),(1365,134156727500883),(1366,134156726722611),(1367,127558852616358),(1368,76171514199766513923891408),(1369,9335151512113102061741),(1370,4722897968105995878459),(1372,76473450461721297466007696),(1373,134704336044232),(1374,38689795628729638756933664),(1375,36876591452328371157786706),(1376,1139539913106366621),(1377,4722911481653858386011),(1378,15503917191),(1379,4722915986902954524751),(1380,7969925769086152663086),(1381,596749969572003696644192960572),(1382,36875705900513246224801821),(1383,7785075489943191248970),(1385,9298240006267967611082),(1386,76171182140359338062610634),(1388,14497136663),(1389,1094507216374653129),(1390,9039454100151123853394),(1392,76473450479738995181469900),(1394,4612231017211802476632),(1397,63475173277808086433841299),(1399,833236304170188832),(1401,4722897970854976274491),(1402,38690238463189494776291388),(1403,3948026620171965292614),(1404,73450951463264434129682638),(1406,9335174027361318961352),(1408,8006323828837021392928),(1409,76473745650166570851860680),(1413,132506990485703),(1414,1139545411738632373),(1415,9335169527061367455956),(1416,136904768684201),(1417,544757697290793403921059741836),(1418,115458788417671),(1419,1103511116020621519),(1421,1062978719844114637),(1422,127008089751687),(1423,132506990485680),(1424,3579091739248066830365),(1425,1139543212648243401),(1426,436874454770073622),(1427,1139543212648186057),(1428,76171219020326789786992841),(1429,139103053611165),(1430,1139540461520126109),(1431,15503999111),(1432,1089990971088314569),(1435,70730278001249820706291850),(1436,33249408066022474269712398),(1437,121510733349021),(1438,136904701575337),(1439,1121528814004502732),(1440,338961285132181299076296216168329539706912),(1441,38689795628729639025369120),(1444,118760745910407),(1445,623995835435588178280642674888),(1446,1139544862318362829),(1448,136904701452438),(1449,1121523866068074707),(1450,1121523866068074712),(1451,76171514204273961841918163),(1452,1058466323184050376),(1453,16711885004),(1456,977334450822586399),(1457,986399382491603098),(1458,1139541013624946888),(1459,76171514217785310546993368),(1460,76171514204273961841959128),(1461,9298280542513911234761),(1462,1139539913106604205),(1463,14497136825),(1466,1121528813870399704),(1468,8892375593004521857169),(1470,1094498968963268755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x296c3dc82eb0ba5 0x1c0424c83750e0e 0x1c0c051832f02d2 0x160a175c0190dfe) (w 0xcf21bac49104ba 0xabc1d4831d062e 0x26fc29789811306 0x1c3c2358543149a)) (q (w 0x251231bc3fd0ac2 0x2aa415784d9149a 0x174a365c45108d6 0x1c1c22884ef0c6e) (w 0x5a400c86ff0df2 0x166c38180a3065e 0xbae38082eb0e12 0xc4c15782471321))) (q (q (w 0x194433463786f2 0xedc0628637068a 0xeec161852314fe 0x6437f816905d6) (w 0x150c4c189be8a47 0x1ee437381c88c6f 0x1c1c19785a10e16 0x1c0c1ff87050dfa)) (q (w 0x236c36541c98146 0x287456481c90932 0x1c3c1e285230cde 0xff400c86ff0c6e) (w 0x10143468169065e 0xeec38180a30e02 0x31459241c985d6 0xee2175c0f7136e)))) (q (q (q (w 0x11ac1eb82b7148e 0x3dc3e982eb08a2 0xfcc1fb87e305de 0x1c0c0ce838312c6) (w 0xcbc0b480a307fa 0x29ac00c86ff0392 0x146c5b540198e06 0xe0c15b83b08147)) (q (w 0xb545918a8e82d3 0x15442c2419d8552 0x1c0c2f386fa8393 0x16cc3d9858085d7) (w 0x12662bc85b2865f 0x143c291c5ab0b01 0xbac00c4637892a 0xabc190850e8033))) (q (q (w 0x136424c850e85d7 0xabc1c989968933 0x1a361ce855a8cdf 0x1b2e17081ab0941) (w 0x5aa373c44f0fc9 0xeda014c029015e 0x27841fc46f9858a 0x1c0e20189b88e03)) (q (w 0xfea382c1b503cd 0x26e2383c2fb0712 0x101422147098822 0x219e22784ba8e17) (w 0xb141db83930fd5 0x139c49648a79296 0x17ae2c785ea925b 0x4c24dfc07303cd))))) (q (q (q (q (w 0x7dc14d49ed80e6 0x3fc0818002941b 0x93c14282989423 0x40408285ec9467) (w 0x4162028b208203 0x5ca430c36510c1 0x2bca521c1ef03e2 0x6c42c44a478ac6)) (q (w 0x14ba529c9a5035a 0x203252dc39d0726 0x113c52d4a6183ea 0x29ae11385b694cb) (w 0x2b4a536c4690a1d 0x2cc1f94a6f887e 0xa342db4a8d87f2 0x2b261898308956f))) (q (q (w 0x2692568c5e70ba5 0x269604880950352 0x29609480a50259 0x2640d882e30039) (w 0x7540ec85b895af 0x223c2278ad495bf 0x2b8e0ea851495ab 0x4c21f3c2e907cd)) (q (w 0xaba573c0fb0866 0x23b43604ae98572 0x242c157847b06b6 0xddc40784770c96) (w 0x2864011802500ee 0xb0c1a280450dc2 0x20044788a071076 0x203c19648ed885e)))) (q (q (q (w 0x2012576c97d0966 0xd6c402c6c103f2 0x1dc157864b1216 0x28541a2880f00ca) (w 0x114c576890f0ba2 0x252c1bb88ed0706 0x23c4400842f058a 0x148447a86c695e3)) (q (w 0x172c2e785c5125a 0x2bee0a9868891eb 0x28543d98af107f1 0x200447882c5076e) (w 0x1e41a04af18d72 0xee449d8a2095ff 0x23a42f5890e9443 0x1b8402586af0506))) (q (q (w 0x2ac50786c70d12 0xff41cd883f1676 0x172c2e283f307f6 0xabc1bb8a210d82) (w 0x1b82474c8f11002 0xfdc0558b0581b2 0xbf419b83b10f66 0xddc4788a2111d2)) (q (w 0xd841b18801055e 0x1b82474c8f106ba 0x2c261fa8b078156 0x230452f8437150d) (w 0x10de362847d0b8a 0x12aa58cc3f31001 0x1abc25e8b258376 0x172c2e883ed064e)))))) (q (q (q (q (q (w 0x23c403a83409667 0x1dc19f4b3591d2 0xfec4004b45858a 0x233646684b6968f) (w 0xabc1908601121e 0x1a2414183f30736 0x2ac08483b50d5e 0x242c3638b4701ee)) (q (w 0xe1419e82b7120a 0x23a447888010b96 0x2d3c59a86e0969f 0x2cd647488f1168a) (w 0x2d3e16280770685 0x77403181611349 0xe7424f85b7128a 0x2ac08483b516b6))) (q (q (w 0x23cc161838507de 0xd0c15b82af089a 0x23a45a786e105de 0x23c44008b3505fa) (w 0x269641f83f680c7 0x255e2e785d112ad 0xbbc15789791112 0xb0c44288f308a2)) (q (w 0xd0c15b8063134a 0x23a45a786e1070a 0x20044788b3505fa 0x2d7606b83b880c7) (w 0x1b841c280630676 0x2cd417e88e9169e 0x7a2031c8f11002 0x35c5824b5f8306)))) (q (q (q (w 0xbf45b5c3b9160b 0xadc4008b3516e3 0x17444844b7391e2 0x1b12484c5cb0b9e) (w 0x11ec23e82e516b6 0xe145a786e085cb 0x200417e88e916e6 0x20025b9cb3511e2)) (q (w 0x28225b8c8f116e2 0x117c228846b1112 0x1af2504c5cf0ba2 0xf243628a090586) (w 0xb1437080ab076a 0xddc1fb8b710562 0x23cc5b982af107e 0x200459a82fd05de))) (q (q (w 0x2dce03186c111e2 0x14dc5ad84370d85 0x12fc05580b1076a 0x268a21bc3850d8e) (w 0xabc21b89791112 0xadc44284510dc2 0xb9c35c82c3058a 0x23c440082fd05de)) (q (w 0x18c3608b730d8e 0x18e59a88f3121e 0x1b0c1c1897914b1 0x1b1c36283c515ca) (w 0x1b841c28b6a92f3 0x18c40088f1169e 0x23c44748b3505fa 0xd6445740639002))))) (q (q (q (q (w 0x2d6c594849e915f 0x23a6478833d0762 0x20044788a191611 0x23a43d98b711347) (w 0x192c35c88af0d82 0x117c48786c700c6 0xec45ad86c50772 0x1ecc02283f4915f)) (q (w 0x23a617e833d068a 0xec440088f1115e 0x23a43d989a2915f 0xee445782ef067a) (w 0x22be40088f10762 0x2bfa46fc8c111bd 0x18c1d68b191276 0x268e47888af058a))) (q (q (w 0x268c1da80ab07f5 0x22bc16288010dc2 0x2d9c2c049a391e2 0x119423d88df15cb) (w 0x1b1c2e785d1075a 0xadc59d86890562 0x1b0c35c880111e2 0x1abc15789771112)) (q (w 0x2d1c498831b1276 0x22bc15b845f08a2 0x111a46fc9a311e2 0x237c43644478776) (w 0x237e40088f11346 0x117c360895f12f1 0x25dc1d0888912ae 0x117c22883ef0736)))) (q (q (q (w 0x113447f833b066e 0x1b8415b82ef055e 0xb1440088df05fa 0xcee35c88f1115e) (w 0xed43608b5b093d 0xcec1fb80ab086e 0x117c228890f0d72 0x1b8415b82ef066e)) (q (w 0xb1440088df05fa 0x257a19bc8f1115e 0x148219dc9591696 0x172c2e784379182) (w 0x14fc29e8838893f 0x174425585210372 0x120423f85cb0b9e 0xfe44ef899a88ff))) (q (q (w 0x204c15782f31262 0xac416282b70dc2 0xe1422f85cf0ba2 0xcdc1c1888906ee) (w 0x10da290c8f11002 0x173c19e82ef152e 0x236c47888010b96 0xddc1b788f10a42)) (q (w 0xcdc1c188890d86 0x2d6c07344379002 0x8c5784521855e 0xa0c20885ea8a7b) (w 0x1b8408586af0d12 0xfe419d83ab15e2 0x148415482ef0636 0x1b1c35c88f10b8a))))))) (q (q (q (q (q (q (w 0x20041c18377070a 0xbbc19e45218d82 0x2a1a29fc80111e2 0x18c32583590b8a) (w 0x1b82457c4bf0d72 0xb9400f833d05fa 0xabc5ad83b7115e 0x117c47885210a7e)) (q (w 0x1b1c24f8377070a 0x222421b86c1121e 0xdbc40083830d86 0xea419d401f866e) (w 0x10dc24f801f056e 0xe0c1bb86c31112 0x2004478833706de 0xc74531401f88be))) (q (q (w 0xb1415b86e1055e 0xb9647988f10966 0xc74452893d055d 0x12ec0e982e512fa) (w 0xe0c1bb84530966 0x23cc40088f1070a 0x25f43d983b0866f 0x12f445d44378fc6)) (q (w 0x1b8402584b70d5e 0x172c2e28a210156 0x23cc1fd83fd1432 0x10dc15b8b3b0d12) (w 0x127e40088f10fc6 0xa0c15789eb1199 0x2ac1da86af0736 0x1a2424f89310dc2)))) (q (q (q (w 0x3dc21b82b71676 0xcdc3f18a1907f6 0x172c363801f11e6 0x7e22f880111e2) (w 0x127e21b82b71209 0xd1401180470dc1 0x114c25d82e515da 0x127c1c2838306ee)) (q (w 0x127e40088f111e6 0x20f4157835f1009 0x14f437080451216 0x174419e834500ca) (w 0x243c031864b11e2 0x127c4008377070a 0x1602290c45f003e 0x7e447a453f95ba))) (q (q (w 0xd1c409831d0d82 0xfe401f836f1666 0x1b0c48780630c96 0x117c24f83831112) (w 0x20fc1c282c50dc2 0x148415b82af003e 0x242c400837711e2 0x1b0c484890e8a43)) (q (w 0x7c24f83831112 0x14841f583f108be 0x8c43445219002 0xadc1af893f0686) (w 0x1a2413d88ca900b 0x1abc49381090376 0x3dc5b882c50dc2 0x201448289a505fa))))) (q (q (q (q (w 0x243c400806311e2 0x148422f801f093e 0xabc50486c4900b 0x2dc415882b71606) (w 0x200447883f305de 0x148422f801f093e 0x54c22348af8d82 0x106c15b86890762)) (q (w 0xd6445783fd107e 0x23c42e288050d82 0x18c32586b91002 0x7e4858521003e) (w 0x29fc0a9c8e91609 0x1af416189b7088f 0x148640088f1003e 0x2d6c15784c70f95))) (q (q (w 0xb0c47982ef08aa 0xe0c478801f0d7a 0xfe2402c80106ee 0x201441d88ed0f66) (w 0x7c35e86b911e2 0x1b02402c5211002 0x242c0c188af92d2 0x20f41578991127a)) (q (w 0x20ec1a288ed00ca 0x18c32586b90ba2 0x23c400f86bd0586 0x22ee400852106ee) (w 0x115415780291469 0x22ec47982ef05fa 0xe0c1bb8805076e 0x1af416188010a42)))) (q (q (q (w 0xeda290c8f1003e 0x15ca402c3b10052 0xeec5ad86c51182 0x11c423c847b100a) (w 0x173c2e286c308aa 0x148400f86bd0586 0x200417e82ef11e6 0x2c144db457391e2)) (q (w 0x200417e85730706 0x15ce478801f0d7a 0x1ecc370838507e9 0x20ec4008805004a) (w 0x23b447882c3068a 0x1ae400f86bd0ae6 0x14f41c286e09177 0x22ec23c8455086e))) (q (q (w 0x24ac47882c3068a 0x1ae400f86bd11da 0x10a229ec8010ae6 0xfe41bb83211676) (w 0x11e422a8437096e 0x24ac41d85211322 0x11c40086b911da 0xb0c2b983450a7a)) (q (w 0x10de478801f0d7a 0xc6c157893d115d 0xd14032883b07f2 0x18c32585d10586) (w 0x242c40086b911da 0x23c400f86bd0ae6 0x29fa031c4370306 0x14f4031837711d2)))))) (q (q (q (q (q (w 0x23c400f86bd0586 0xb0c223401f9002 0x18e47889b71002 0x200447881530771) (w 0xa0c4b541538762 0x1b84058871b0a66 0xc6c59d89310d32 0x24141f9877f07fa)) (q (w 0x172c2e282ef12a2 0xadc162801f085e 0x10de40088f102a6 0x1a641058a030e35) (w 0x1dfc20a853301ee 0x127c3f18b171256 0x200403185cb11e6 0x54c15b8437055e))) (q (q (w 0x111e00f842f11e2 0xed4056886d0dc1 0x114452d89a112ee 0x200421b82af088e) (w 0x54c15b82c500c6 0x2c141da443791e2 0x6ec25744478736 0xb9c38d890b0a43)) (q (w 0x172c2e8844707e6 0x243c00f842f1002 0x18c44284371112 0xff420a88e2888f) (w 0x172c2e28af48a7b 0x19c46245738506 0x196c48589270376 0x1a642b9877906c6)))) (q (q (q (w 0x14e41fa810b1262 0x1dfc21b858115ca 0xadc17e89050792 0x7c21788f102a6) (w 0x277c48784471002 0x222415885cf0ba2 0x54c0318885086e 0x20042e2853c8ae7)) (q (w 0x21b429d801f085e 0x1dfc38d85730efa 0x200422382fd120a 0x1dec4788153056e) (w 0x111e00f842f086e 0xfec1da804b160d 0x111c479861b0976 0x23c40a982c51002))) (q (q (w 0x111e031843708a6 0x14f61778a6f0fc5 0x243c3bf86011215 0x10dc22989050a7a) (w 0x2cec34c80f700c6 0xbbc1fd83f30e36 0x54c15b8447055e 0x2004478801f085e)) (q (w 0x54e03a86e080c7 0x79c21bc1bb0e35 0x10bc3d5890b0ba2 0x114c576890f003e) (w 0x1941d5838308be 0x114370807707e2 0x20041bb87eb070a 0x111e47880630752))))) (q (q (q (q (w 0x1dd423b847b0a0d 0x9403b87ab088e 0xcf402283470dc2 0x17442e283f10fd6) (w 0xe1400f842f11e2 0x18c1d4880106ee 0x200447983f8888f 0x1eac2e881e88a7b)) (q (w 0xbbc19e835d1216 0x11e43e5818316b6 0x10bc47887eb00ca 0xea44008377003e) (w 0x1dfa2b9c4fd00c6 0x17ec47848af925a 0x22ba2fdc4471002 0x171416d836d107a))) (q (q (w 0x200448784fd11e2 0x10bc3d584470a7a 0x1efc28348bb803e 0x22ec19e82ef16b6) (w 0xea447885d10b8a 0x18c1c184550ae6 0x1eac223853d1002 0x246a45dc01f085e)) (q (w 0xd1c19e82e7086e 0x17ec37080771176 0x242c1d4838511e2 0x15cc4428889121e) (w 0xe0c00f842f08aa 0x111c29e880100c6 0x20041bb88f10fd6 0x143a21bc0630752)))) (q (q (q (w 0x172c2e884a9097a 0x131c17088851112 0x1fa44878455055e 0xe0c17388f305de) (w 0x20041bb84370ef2 0x18c00f842f11e2 0xcf449e8810888f 0x10dc3bc84470ae7)) (q (w 0x7c21788f10752 0x10de400806306ee 0x20f43d588af121d 0x8c37080450a7a) (w 0xe142e283b7068a 0xd1c21b880100c6 0x23c41ad877906ba 0x2a1a223c01f085e))) (q (q (w 0x1d142e284bf08fe 0x1dec1b786df0ee6 0x10bc40080630706 0x11fe442830d003e) (w 0x172c2e78add0b65 0x18c1c1877b06de 0x1dfc00f842f1002 0x243c444871b08fe)) (q (w 0xb0c442845305ca 0xd6c18e8779088e 0xe0c1c288f1068e 0x20040318377055e) (w 0x1b82172c01f085e 0x1f9c1a084478ffe 0x18c1c288f105ca 0x111a172c4371002)))))))) (q (q (q (q (q (q (q (w 0xadc1db83450046 0x18c1c288f105ca 0xeda172c4371002 0xbbc15782b7160a) (w 0x10dc47882fd06ee 0xb96172880100c6 0x54a19bc49f066d 0x18c1c288f100ee)) (q (w 0x6ec46241539002 0x196c217871b124e 0xcdc487806502a6 0xb941f588f11076) (w 0x7c217880100c6 0xfac47883411216 0x54e400806305ca 0x1efa21bcb5f1321))) (q (q (w 0xcdc44485070a7e 0x17442e28437110a 0x1dec1b785cb0b9e 0xb743d983470706) (w 0x19c1af87790f56 0xabc1b0865b1216 0x18c1bb82e50636 0x10bc47881531002)) (q (w 0xc4c1b5401f803e 0x54e44183b680c7 0x28b2172c0ad02dd 0xcde1fd83f9072a) (w 0xd0a21bcac90685 0xb5416544479286 0x127e4a083b888ff 0xe0c29b453d870a)))) (q (q (q (w 0x14bc11485368a7f 0x25444a645c58706 0x17460fe880c8b97 0x25ea2fdc15b0cf1) (w 0xe1c57546df82a2 0x252c1c983b68dc3 0xd8c32d4773858a 0x1eae0fb81f50ef2)) (q (w 0x1efe1da893f0b95 0x1ffe25d8a810965 0x11e2400c2e108ed 0xb4c19b48118586) (w 0xaba442c3450682 0xbec25d4889857a 0x22ee0fc81e4915f 0x6160c38185117d))) (q (q (w 0x16dc2da83210845 0x22fe18d836c830f 0xb0c4978447136d 0xe4c1d487ea888f) (w 0x231649482ae9183 0x232e17082d7076d 0x11fa466c1bb04d9 0x11fe1dc83b5004e)) (q (w 0x237e012802708f1 0xee41da82bd0b95 0x238e0fb81e68b97 0x2452476c705096d) (w 0xdf44d242bb8576 0x122423948f1855e 0xad644c82b491e7 0x143a184c3150611))))) (q (q (q (q (w 0xc5c25d48f5892a 0x175c4f948ff896a 0x1ac039864a9213 0x1ad403386569217) (w 0x21ac00c490f9216 0x2456039813290d7 0x2af248dc68b0e5d 0x51c32949278bc6)) (q (w 0x1a52494c7310d62 0x250638b86b501f2 0x1a824a1c4eb1391 0x253639186c101f2) (w 0x24a24abc4d10969 0x25e609a8099100e 0x1ac2280c5d70a01 0x18d24cdc72d00e6))) (q (q (w 0x1b3a4d1c00d0012 0x2726007800d0012 0x277e1f683950715 0x3c004800d0c45) (w 0x3400786d29407 0xc742714a098012 0x110a271c5110a2e 0xd3c59c4a19869e)) (q (w 0x28b622784789443 0x1562537c44f08e5 0x135425a491f923e 0x155e48f8556950f) (w 0x247e1a783590eb5 0x2b2620184050d4d 0x274634789d10e31 0x2b763b783c50cf1)))) (q (q (q (w 0x2bb61da857d0a65 0x2bc638d84050d1d 0x127a57ac4cd0a21 0x25441834b05870e) (w 0x100c5444b0787f6 0x1a5c20887709613 0x150c2da4ac99592 0x138619084e09633)) (q (w 0x2aaa511c3591445 0x2b244504aab8a72 0x16d427085b69143 0xc6c41f842289c3) (w 0x12da564c3a11656 0xb8452a4b2989a2 0xfe252ac5830b0a 0x2cd61808b338216))) (q (q (w 0x141a59cc4030b4d 0xab41b54b4789da 0x2d7e0d385109697 0x2d9e03a80770c45) (w 0x15843618b190d89 0x7dc4ae4b6b8ac6 0x804501495d89ee 0x14a42294b7183fe)) (q (w 0x2dce01b80ec8a53 0x145c26d819f1405 0x13e40f44b778a1e 0x2ddc46d86b5121e) (w 0x2dee0c182ab0916 0xaba4fcc9f911b5 0x2c3447d4b7f9342 0x16743574b0d899a)))))) (q (q (q (q (q (w 0x125428c4b818d7e 0x15845b586c503aa 0x2e0e26d89190d7a 0x1b143618543065d) (w 0x1ab25c2c5610ac6 0x11dc58f81ed16f6 0xb4c1b38b850d7a 0x136c0bf8b8305ba)) (q (w 0x16d456485b896f7 0x173c2e0870a9593 0x2e0e35886b902aa 0x15241f98313055d) (w 0x12242884b858706 0x158c36286bd170f 0x2e0c35b4b898abe 0xd1c2d78b851707))) (q (q (w 0x20fc5c145af9592 0x2e2436185af0b66 0x2b2414781d50d12 0x2b8a2d7c4db068e) (w 0x2e0e2d78ae389b6 0x1afc35a890f1441 0x192c35684b71076 0xc5428a8b71039a)) (q (w 0x1af415786b90d6e 0x16e45b583a1107e 0x5fc2d78b830b6a 0x2dec2e785cd09b6) (w 0x5742f384428b5f 0x1ae400f83470d62 0x16e41fe83670c96 0x75458f45cf89b6)))) (q (q (q (w 0x2b0a2e7c4db0b9e 0x21cc55a4a218862 0x179c18d8b6d0d7e 0x7c35c836b00c6) (w 0x173c35886af0b5e 0x16cc4fc88928b5f 0x236c1ad841315fa 0x27e438586b693f3)) (q (w 0x16bc00f86b90bce 0xd1c0bd864b02a2 0x1ac4147868903aa 0x54626d85cf1592) (w 0x16be2f381550e15 0x2694385c04d0219 0xf14335844d07e6 0x16cc1cb86c5088a))) (q (q (w 0x16bc35b8afd0826 0x1ae415781550bce 0x1ac40a88365003e 0x173c564828f0d12) (w 0x2b320a8c4db068e 0x7c54245af8b3e 0x19ac54286b08b9f 0x16242d58b5e93f3)) (q (w 0x27e255ac4971306 0x1ae400f83fd04c6 0x179c22249f98776 0x160c2d5850e959b) (w 0x125c55a87b313f2 0x27de2f389f693f3 0x260a55ac4971621 0x15442c04b5f8a9e))))) (q (q (q (q (w 0x2cac47b868896d7 0x1ae42f3815b0b6e 0x8ac13086b10cd6 0x2dee24a85510496) (w 0x16125c1c4cd0b69 0x280c2a88b6b16f6 0x1ac25b5c6af156a 0x13645ad4b7b820a)) (q (w 0x15e45c4c5b3170b 0x1adc5bd86889717 0x1ae45c5883f1656 0x2dac1dd8495003e) (w 0xeec2e786b896f7 0x98433586b107fa 0x280a2e7c5510b06 0x2dec5b585cf13f2))) (q (q (w 0x92c4fb86b08b9f 0xf4c33586b90b06 0x16dc2d9827509b2 0x27e648781e693ef) (w 0x1ab427788871649 0x2ddc23984bd0d7a 0x27dc2a184550a1e 0x1abc40c86bf0b3a)) (q (w 0x1ae40ae8acc910f 0x1ac41a383bb003e 0x27de4438b710c96 0x1ae435885e71491) (w 0x13641e9866b003e 0xd1c1dd89f70a22 0x173c5bd8b6b110e 0x27de2a885b2910f)))) (q (q (q (w 0x15442db822b0b05 0x173e5bd85cf110e 0xb2a443c367055d 0x29261c589bd000e) (w 0x1612381c01f0e05 0xc5c298823716b6 0x113c51e4acd8962 0x2dae20b85b2947b)) (q (w 0x15fc0d782e10941 0x29541d5824896ef 0x15fc2988533089e 0x113c4af4a558af2) (w 0x1fc41934b7b8a62 0x12740bd81c10082 0x7dc276888f096e 0x1b0435885e50d5a))) (q (q (w 0x2ce435c47f188f6 0x17943f882f50d6e 0x164c358827d0d82 0xff42d347f18d5e) (w 0xabc13e85930fe2 0x14e42a185450d8e 0x17943578a5516f6 0x1ada3f8c6c10d62)) (q (w 0xb543e84a558806 0x6345014b3985c2 0x2dee227852f0a8e 0x2dec501849108e5) (w 0x74c4eb8a0296f7 0x113c44784bb15aa 0x77409586889717 0x12f4272840703be))))))) (q (q (q (q (q (q (w 0x188a203c6c70b22 0xb243114b8d842e 0x2e460278217171f 0x2e4e16483870c45) (w 0x113c0278b910a6e 0x2c405685ca9723 0x2684180837d171e 0x2e4447f82bd055e)) (q (w 0x101c3574b8f889e 0x25dc25a8a0312ae 0x175422788ff055e 0x13925cac6c50d8e) (w 0xe945ca817b13ae 0xde4235852f0a9a 0x2e3c35b8305009a 0x12d447f82bd055e))) (q (q (w 0xc16161844f1722 0x11ac297854d1715 0x153622782ad06f2 0xa0c0fb81551085) (w 0x4ac34486b90d62 0x85429882310466 0x177436383210d5a 0x1ac2421c6c50d82)) (q (w 0x6c4049890b11c6 0x280c0c684730356 0xc7426986c11086 0x13e42a682af099e) (w 0x12c02086ad0d5e 0x74c16186b511d6 0xc1425d81b5111e 0x2d9452c4843889e)))) (q (q (q (w 0x223c2278b930a9a 0x24a2a6c843060a 0x7ac0f2890f03da 0xd4428b86c09087) (w 0x24c325890b0666 0x13e4421490b89f2 0x1ad447580410d5a 0xb4c18284bb036a)) (q (w 0x28d40c182c305b2 0xc143ff844f0a9a 0x74c5bd4305889e 0x1536182844f111e) (w 0x1ad415887af0d71 0xc4c18b88290d82 0xabc47f854d05ce 0xc142a385450586))) (q (q (w 0xb045c6454d889e 0x113c5c985370a9a 0xb045c9852e8583 0x205442a42c1889e) (w 0x8545138a0309aa 0x153622785430a62 0x6fc25a8acd0975 0x210e22783050582)) (q (w 0x123c51a82390b11 0x210c2a282af05aa 0x289c50181bf11fe 0x113c18282c1042a) (w 0x67c0d1890a9087 0x10450188a50d5a 0x2222452c6b503a6 0x113c42189a111fe))))) (q (q (q (q (w 0xac400f88a49217 0x13c44788eb0586 0x6fc501849108e6 0x151c2a682c11216) (w 0x113c18288430a62 0xabc44c81a08a9b 0x11cc0cf854d099e 0x6fc4478a030922)) (q (w 0x26842a3890b009e 0xc1416088430a62 0x122c15742c1889e 0xaa456a4305899e) (w 0x151c2a583050942 0x280c10a85311342 0x69402781bf111e 0xb043e8844f08f2))) (q (q (w 0x702421ca810a9b 0x242e2a688a582fe 0x157424784890fe1 0x242c42183970a56) (w 0x188a3f8c2c10fa2 0x2b3605a8a818322 0x153456687f10a61 0xb0422784790b42)) (q (w 0x11e410b8a808fe3 0x2b361c385369503 0xb04227854d1502 0x2dee0a8851495ab) (w 0x237c04988bb0c95 0x13b416e82e30c46 0x2dec36084a115aa 0x14dc3f886c70a86)))) (q (q (q (w 0x7443568a810a62 0x210c4858a03039a 0x6940c181b50a9a 0xb043e8844f08f2) (w 0x135430a8a0283a3 0xb043e88479034a 0x153622781d1096a 0x24c325890f12d1)) (q (w 0x60c54088eb05fe 0x74425d82c108f2 0x14c435684ed089e 0xaac16e82e30aba) (w 0x1f4423c81a50942 0x7640bf86c10582 0x153447f84e503be 0x1ab622781d1096a))) (q (q (w 0x1abc540804d080d 0x14bc1be83990d6e 0xabc2a289771342 0x1b042eb86ad091e) (w 0x23fc25a82c10fa2 0x1b1c22781d10976 0x8544d044078a9a 0x101c4ab83051406)) (q (w 0xb043e88479034a 0x74622781d1096a 0x44a160c48f055d 0x91c1db4305809a) (w 0x153617d8340880f 0x1ab64b7882f0e61 0x16f6595828f0b79 0x19aa3f8c2dd0941)))))) (q (q (q (q (q (w 0x2d410c482f878a 0x1e6a05ac2290a56 0x2cc1da484385d2 0xec416b89c69177) (w 0x296c1bc89d491bf 0x744361490b9342 0x15842af86bd12df 0x160c1ce82b49503)) (q (w 0x62215ac58909c6 0x18a42fe85f70002 0x11640cc84870c4e 0x192c0ae86b88003) (w 0x152c55b44e3900e 0x201e26985b88c4f 0xaba56ac5e3168d 0xc7425b4b7b8aa6))) (q (q (w 0x9ba5c6c3131717 0x2e3e2c9828301f2 0x174a5c8c0bf01e9 0x15541574b9389e6) (w 0x2e5627988028aab 0x2b242db831d128d 0xa6a4a3c2db0f66 0x16e25cbc27b02aa)) (q (w 0x2e66192805b0522 0x24a24efc0b313bd 0x152453c44e389c6 0x29e62ed880c9253) (w 0x24b25bcc36516f1 0x3c372492d8bae 0x2e6e1af88f48dcb 0x17aa422c5d51089)))) (q (q (q (w 0x10c44d545eb8bae 0x28761e58a1c9357 0x1fea598c2db1661 0xb6c0ce44338866) (w 0x1fee00f8018833b 0x2d0a519c5d51465 0x16745924b438bc6 0x25762ee895c964b)) (q (w 0x174222ec45d0a81 0x55438445418bca 0x1c262ea898a8ba3 0x169a4c5c5e3158d) (w 0x175c2834b9d8bb6 0x2a562ef8a94973f 0x6125d0c42b0885 0x177c222416582ca))) (q (q (w 0x17602e8b98830b 0x1f246ac5e111a9 0x287203dc07b000a 0xf3427d407d883a) (w 0x2d0e2168b42943b 0x412592c4f31649 0x10b449341058856 0x29862ed8a60924f)) (q (w 0x26b2384c58d0e11 0x10b44c54b9989e2 0x26a621889a89317 0x2a52406c5e71019) (w 0x17943f94a9582b6 0x176191805c8fe7 0x14c25a0c5e71681 0x2c525d1c9a10aba))))) (q (q (q (q (w 0x1c0864b158046 0x13a43db4ba5800a 0x2e9e17d88848f6f 0x12825d4c2cb076d) (w 0x7025d5c473146a 0x2eb625a84b3009e 0x160a074c0e9090d 0xd443a94baf8462)) (q (w 0x23fc27243518cb6 0x3c31e4bb1896a 0x2a4a5d9c009001a 0xed2192c50f064a) (w 0xb8c01c4bb5872e 0x136c2ab88b2976f 0x2eee1f583b09773 0x24006800f02e1))) (q (q (w 0x2efe007816a977b 0x18122adc3970ab5 0xe8419d45f58bea 0x18161c1852e8677) (w 0xa5e0c383141d 0x25ac2c24bc38192 0x2f1e5a186c0978b 0xed41dc82d51271)) (q (w 0x2f2616484769273 0x2f2e16e82db0b11 0x140a5e6c0d50cd5 0x7e43254bcf897a) (w 0xf9455585a697a3 0x1b0c0e886be9557 0x1a36346858897a7 0x9745de4bd58b06)))) (q (q (q (w 0x13c4954bd784b2 0x26542db4bd98096 0x34004863e932b 0x240b64bdb801e) (w 0x2436c4bdd801e 0x1e2a5efc00f001a 0x1a5a5f0c4f709e6 0x4c42198be381f2)) (q (w 0x2f9e2a1858297cb 0x16740dd84f30959 0x1d4c1748762895b 0x2fae2ce827097d3) (w 0x19025f1c10717c5 0x16543904bed85d2 0x3141da4bef8b32 0x19c42ef89da97e3))) (q (q (w 0x1b724edc01f0e36 0x2fce31d8837080a 0x2fd6006800f0012 0x340078009106d) (w 0x3f4083868897ef 0x2fee07d868e97f3 0x3400780090c65 0x268e00789a297fb)) (q (w 0x2e525ffc06715cd 0x7c2e94c0180ce 0x198c60086c29807 0xd8c28b4c058f2e) (w 0x30261c187be980f 0x302e16b82e10f51 0x303616982db0f51 0x2b40b782fd11bd))))))))) (q (q (q (q (q (q (q (q (w 0x2f043d4853308d2 0xabc51883a112ee 0x2544604892b1816 0xcd2607c38307ee) (w 0x9f42f54335886a 0x304e17283b49823 0x305613a81f7052d 0x121e2318199090d)) (q (w 0x305e06780d302d9 0x3066356855110c5 0x108260dc0730ea5 0x3076093812300b6) (w 0x4ca60fc4f70ba5 0x20741574c2180ce 0x309620d85b69847 0x1eb649287ad0e71))) (q (q (w 0x249627c84f30eb1 0x812613c4bf1649 0x30a604a80910352 0x170413b824f052d) (w 0x41c0338130849f 0x30b603284329857 0x2a72617c4090c21 0x11842814a9d850a)) (q (w 0x1034204861288c3 0x27661e089d89863 0x622617c40d185d 0x5e0f281e7002e) (w 0xaba0c4c2e70c81 0x17f400b4c33946a 0x9d414b45ef8bde 0x17f612587f2852f)))) (q (q (q (w 0x1322454c0771151 0xbec54644c98622 0x30de1738456986b 0x2852014c2fd0051) (w 0x15ac14c4c3985f6 0x15ac2e385a68ad7 0x1d417e83408ad7 0x30f608185e89877)) (q (w 0x160a61fc1ed14f1 0x176c14c4c418912 0x12c0864c4384fa 0x311e17884b6988b) (w 0x164c6014c49899e 0x133c17a84b69897 0x251416b850e989b 0x2e762018b9c989f))) (q (q (w 0x1f0a511c5d71445 0x123457a442f885e 0x31462f3829a8f87 0xaba629cb1f107d) (w 0x179c5cb4807900e 0x31562a185b6972f 0x22fe3da88bf0681 0x20a262bc1f714f1)) (q (w 0xba42564c59868e 0x226419082ae98b7 0x3fc61e48998a2a 0x279e2f389e6987b) (w 0xaba62ec07303d5 0x153c46d4c5f89b2 0x318e1f884ba98c3 0x17b2592c4bd1649))))) (q (q (q (q (w 0x16da632c06f00da 0x1452633c2af0a92 0x15246194c69899a 0xe6c44c4c33889e) (w 0x100c0838aaa9133 0x100c4224aab8b26 0x23ac025888498d7 0xbec3ff8c6d8976)) (q (w 0x31c66178a4298df 0x2112635c27d18d5 0x4445554c7384fa 0x12da555c593020e) (w 0x283263ac1cd03b2 0x2cfa63bc5e704fa 0x2cfe28a851709ba 0x2cfc443c365110d))) (q (q (w 0x9b4050816698f3 0x31444540a184e2 0x9b602c809482cf 0x31ee117822b0b69) (w 0x2caa63ec43f15f9 0x21245f38c5505c2 0x1274170858498ff 0x256a640c4a50aa2)) (q (w 0x113c30a495b8776 0x32161b389189907 0x145a619c4d31865 0x1382643c48b06ce) (w 0x11f45a344e18aa2 0x2cb66428b2c9913 0x97c24783d50b11 0x323603984329917)))) (q (q (q (w 0x2df230ec09f0c39 0x95c5c84b7d842e 0xad615a8510991f 0x3246351853b0d4d) (w 0x1fe63fc88950f15 0x16462c785910ed1 0xa2a44ac91b0e7d 0x104095428b8bea)) (q (w 0x163c2c687968beb 0x21cc0e888709237 0x324e18682ae90e7 0x32560ee81d5170d) (w 0x139e27884e70eb5 0x247c32b834d0cc1 0x13e427b8756923f 0x32660378100992f))) (q (q (w 0x1de264dc9150ebd 0x80428b4c9d8bae 0x32861b18497193f 0x5ca651c9270e59) (w 0x345ee4ca584a2 0x1544130858497bb 0x311e2698c46994f 0x32a601a826301e1)) (q (w 0x32ae2cb859b0f2d 0x1452656cbe10ba5 0x8043724caf89b6 0x13343cc4cb183fe) (w 0x7dc3bc4cb38f3e 0x32de0fb8a00996b 0x1d6a104c1f50411 0x194a65cc4f909da)))))) (q (q (q (q (q (w 0x1f0a65dc72d00d6 0x32e45ef87570402 0x32f627c892509ee 0x1afa65fc2991411) (w 0x100c5d04cc19352 0x330e0fb899a9743 0x331633384030cb1 0x18ba52aca550d8d)) (q (w 0x102c309462f8bd2 0x15bc14e440b881e 0x15be4bd8694881f 0x331e3a880fd0d29) (w 0x10ca664c5930ee1 0x25ec34b4ccb80ce 0x10cc0f18a7892f7 0x1d82666c59f0ba6))) (q (q (w 0x32343b14ccf94f2 0x9c2668c71b0ea6 0x334e14d81e183c2 0x1ac44cd84330e5d) (w 0x5240984cd58e26 0x3366244858899af 0x9b2628c14918a1 0x16543b6426d83fe)) (q (w 0x4a2655ccab0ed2 0x1c0894cdb80b2 0xd8c1364cdd800a 0x1e842c9872299bf) (w 0x2dee5bd858499c3 0x1612671c05b0249 0x16643ae4ce58a9e 0x336e1478cda99cf)))) (q (q (q (w 0xc124f9c9f30e45 0x492674c327014a 0x33b620a8ceb8182 0x3002677c0bf01d5) (w 0x42436c4cf183ea 0x167c6644cf38216 0x33d61fe8b0c9993 0x145a46bc8d70f31)) (q (w 0x157c3ae4cf7891a 0x2a6612d8a9899f3 0x33ee26a828f1631 0x314267ecc8d0ebd) (w 0x290a628ccd703c6 0x176c6664cd78436 0x33fe0298090999b 0x4a2680c5e51419))) (q (q (w 0x26ec3ba4ce999d2 0x5540ae86489a07 0x9842a385849a0b 0x342620187929a0f) (w 0x16443b8859b0f35 0x1d6425f875a8b23 0xa3c14689c89a17 0x1b142b086bc9a1b)) (q (w 0x2400786389a1f 0x55434a4d11801a 0x1b6c3a188389a27 0x76c09248398eca) (w 0x13dc4dd4d158526 0x346609e86909a2f 0x20a2139c1bb04e5 0x10144d54d1b89b2))))) (q (q (q (q (w 0x34762cc87129357 0x6ac68fc1cd17b9 0x1c942ce87969a43 0x34962e98d2397de) (w 0x1d62693c5950f35 0x1e62694c7170b3a 0x1922695c7270b3a 0x1b02696c13d028e)) (q (w 0x164c3904bd197a2 0x22c04283269a5f 0x16742c78728810b 0x178c2ec87a08117) (w 0x1c8c0dd87948b1f 0x1ca421986c69a63 0x34b457d864a9a67 0x34b61a6892c95f7))) (q (q (w 0x34d638b80730d5d 0x1b0a69bc5630f15 0x33244154d398b32 0x1c62664c5d31057) (w 0x1ada573c68f15ce 0x1bda69dc6af0b3e 0x1e9237bc9c90b26 0x1c9269ec5990b26)) (q (w 0x163669e87290b1a 0x23c189803706d1 0x4e434c4d3f812a 0x1af44dd86c48273) (w 0x30ae0a38c2a9a83 0x350e340815b0e71 0x165e2cb859f0e49 0x35160a481430ce5)))) (q (q (q (w 0x165c38c85990ed9 0x5240ad866a9a8f 0x19e42cf86709a93 0x35361468a089a97) (w 0x3c00680090db9 0x50c09e86689a9f 0x19ac0a786889aa3 0xf143af4d519aa2)) (q (w 0x166c1f34d538cee 0x35561e2872687cf 0x355e39784330e25 0x223a6acc2590391) (w 0x1e9a6adc86703a6 0x19c26aec687078a 0x10443524d559aaa 0x1a5420887609abf))) (q (q (w 0x357e6af87a69ac3 0x1daa0efc1df0125 0xd343e34d639686 0x359622084431aa6) (w 0x5660a381590cd5 0x56432581430c8d 0x1d8468585a882b3 0x4a41d180c29a17)) (q (w 0x22c69743a38246 0x359e17d87fe9a5f 0x35a638b888b0ea1 0x35a26b5c6e510a5) (w 0x16743914d69922a 0x13345d64d6d8f2a 0x35c607b8a829adf 0x246e48d8d270f49))))))) (q (q (q (q (q (q (w 0x22e0458d2f0f35 0x349e38f859d0f15 0x25024c4c98907f5 0x35ce099812f00e6) (w 0x202a6baca5b14b1 0x2c5c2ae480b962e 0x35e62018b429aef 0xee2699cd330ee1)) (q (w 0x41c3b8446f88de 0xc5c28a4d7b8e52 0x35fe4e9883b1afb 0x14b46c0c7cb076d) (w 0x10826c1c9b70586 0x15843934d858636 0x41c3284d878e3e 0x4cc09780670cb2))) (q (q (w 0x362e15683d69b13 0x363606b80d902e1 0x363e2af85610f1d 0xfd26c8c5630f45) (w 0x157c3324d938216 0x1d741a786629b2b 0x1c8c219876a9b2f 0x36061618d809b33)) (q (w 0x29fc51480291075 0x21943e587e50fe2 0xcca014cbab0586 0x1e426cdc073069a) (w 0x174c6c8cd8f1b22 0x367e2af879e9b3b 0x1e3267cccf90ebd 0x158c3ae4da18ac6)))) (q (q (q (w 0xe5c4de4da38eae 0xeda6d2c2c314fe 0x245df4da78586 0x36446564bbf801a) (w 0x1c5c2cf87509b53 0x26164c287229b57 0xed41dc82d507ad 0x36be15e8ad89b5b)) (q (w 0x3492578caf10e31 0xac44f74d259b22 0x36ce2b0898a9b63 0x16e26dac9bb0d79) (w 0x30843234db793c2 0x357e6af84409b73 0x174a6ddc1090c79 0xac0c94dbd8b1a))) (q (q (w 0x36fe2f586c08057 0x37064d8888b0d2d 0x11ce0c681ab08e5 0x1a826e1c16d0975) (w 0x1daa6e2c64906b2 0x109c3914dc78bd6 0x10444224dc98ca2 0x37362b087989b97)) (q (w 0x23c04a82df0071 0x2ede0d88bb685bf 0x2bda697c5a11a5d 0x166c5cc4af78862) (w 0x10b621689d89733 0x23324ecc42b1445 0x116407448cd8b3a 0x288e0bf8bb881d3))))) (q (q (q (q (w 0x30aa5c9c59d1725 0x116c2644bb98856 0x30ae27c8cb68993 0x3082104c4f90411) (w 0x166c1394c21828a 0x166e2ef857484e7 0x245265bc4f903cd 0x17042b54435886a)) (q (w 0x10ae2158aaa8ad7 0xf9a216c5df0859 0xb6c07343e78862 0x10c62f28c2a81cf) (w 0x10aa555c1ff18f1 0xaac5a5442b8bb2 0x2c5401381529697 0x74e0e98bdc82a7))) (q (q (w 0x198c615c5990ca1 0x1a0c2cc867098f3 0x19fc2ce86709b9f 0xfcc10b870a9ba3) (w 0x19626e9c53707ee 0x7a26eac6510b3e 0x4fc3244dd789da 0x19264da866a827f)) (q (w 0x4fa4d8c1371361 0x14da09fc649026e 0x17ac39049b5815e 0x13d43ad4dd98e52) (w 0x174c3d8c7b10f1a 0x357e6af877c9bb7 0x37763cd84ef0f25 0x377e3ba84f50ea5)))) (q (q (q (w 0x1ae26f0c4f50ec1 0x4e657d865b0272 0x197a2bbc5770e4d 0xac456c4afb80ce) (w 0x27664ec865095b3 0x2ab61378aad0b5d 0xa26f1c5611211 0x21944088d81034a)) (q (w 0x21961c183f28053 0x1a3c3288bff0e31 0x36060fc87ba97ff 0xaba6f2c0731729) (w 0x32b400c443b8876 0x379e0628434995b 0xe0c6e9897714b1 0x37a60f68b949ba7))) (q (q (w 0x1e4a6f5c4f10ead 0x167c3b34de19bc2 0x1f6c3b34ded8e3e 0x1a240a5864a9bdf) (w 0x1aba09fc13f0c92 0x16644d1414b9a72 0x16643bd46499392 0xff43f14d398e36)) (q (w 0x37ce2cc87229be3 0x16643934df58f3a 0x16743bb4df78f46 0x15843be4df98e36) (w 0x2f8c35b4dfb8eea 0x3f41f34dfd97f2 0x2ffe5ff86ae9bff 0x2622700c0ab02d9)))))) (q (q (q (q (q (w 0x2ec24c4c3830602 0x13a43e34bb182da 0x11f42bb4e038f82 0x14cc1ce8dac8aef) (w 0xe1c553821701ae 0x381e06b884a9c0b 0x19b4704c2550fe5 0x19b2705c6d30c72)) (q (w 0x1ac2706c6d304aa 0x5826a2cd451a92 0x383e04b809300a6 0x7aa0d1c1a30325) (w 0x36f2661c1e51986 0x9542cd4e118f72 0x1c4c0ad86708b37 0x9240be81929c27))) (q (q (w 0x3842405c80b1aee 0x9f454a4e119b22 0xfcc0268e0a9c2b 0xff41c18e0507ee) (w 0x1ee470884411992 0x385433e4e0b8032 0x361c2b087930e6a 0xe842994e0b9c16)) (q (w 0x382e6a28e0a9c2b 0x35743e38e031bc5 0x1f1e7058d550f82 0x357617d8ad31519) (w 0x1c4a701c27d0e49 0x378e39a873f1bc6 0x361c2b08c770f25 0x36d263bcde30ba6)))) (q (q (q (w 0x646f18c770292 0x382e1fe89b898ef 0x3541c1849f0fc6 0x31dc415808b1bc6) (w 0x385e3e38e110f72 0x385c70cc14910e9 0x31de3dc8de318ee 0x2d8a70bc9bb0e69)) (q (w 0x1ee44f94e1b8216 0x31dc3d0878d0ac2 0x9f45ce876693e7 0x174c6c385610ad2) (w 0x15843c945699056 0x1ee46f185d30ad2 0x3541da83831056 0x1f1c70889f30776))) (q (q (w 0x15843dc88ac8ad3 0x15a43d0876b0f1a 0xeec06a83b50706 0x15a63e38e1113e6) (w 0xcfa3e3cabd0e59 0xfe41d7883f06c2 0x22b603a82fd07f6 0x1fcc21382550c8d)) (q (w 0x2af6704867c93e7 0xaba5cec3c51b71 0x26ea63bc2b7107a 0x1ee439a8db98b3e) (w 0x9546a589ba9bc7 0x22b43e34e118fe6 0x109c32987db0e5e 0x1c4c3398561078a))))) (q (q (q (q (w 0x37bc38f47c78e6a 0x222c3b34def9c22 0x37bc6c385611a1e 0x22b448a86769bdf) (w 0x27cc3f982550cd6 0x22b46a949f3818a 0xf143358b9d122a 0x1f1c6f789f3018a)) (q (w 0x31400c87b90ad2 0x36e439747c781aa 0x24563dc87350e26 0x6455e8e110031) (w 0x294603a8a5093e7 0x2d1c1a3834d1b56 0x109c4ce8dd50fee 0x2af623e856103ee))) (q (q (w 0x1edc2248b650965 0x1fdc15882ff056e 0x1edc6cd8daa8f6f 0x26ec6a38d3b06f2) (w 0xeec1da83b70562 0x2cac66d47b7957a 0x2d960488c29006e 0x1f7403a815f00a6)) (q (w 0x11141a68757068e 0xf925cec1050d3a 0x10e638f859f0872 0x7dc2e9856d168d) (w 0xed41b784391b37 0x167c0838b9d0776 0x1edc38f86bd0ece 0x643dc891513e6)))) (q (q (q (w 0x1cea21cc5690f8e 0x15846048af395e6 0x1c025cec7350e26 0x2c8434a4db985fa) (w 0xc041fc83fd0836 0x36e438b859d0eb2 0x7dc4ce8b47069a 0x1c5a6dcc47d0ac2)) (q (w 0x2d0c4428ce799ce 0xc0447583f907fa 0xed41c184531a46 0x646dc83bb1376) (w 0x37be49387569b73 0x384670583f905fa 0x1d5c2cc834d1b35 0xddc1c18c770f1e))) (q (q (w 0x38441dd83b5076e 0x10e45ce8db90e3e 0x643dc85690f8e 0x2cac67582ae8873) (w 0x1d45b2836106ba 0x322435e47c780a6 0x1a243e386b5069a 0x5540a48d4509c6)) (q (w 0x6448a8b6583ee 0x7b46444915826a 0x1cb40248d3f069a 0x106c02987c707f2) (w 0x138c358813d0d22 0x4d400c87351a8a 0x10e409a8b65122a 0x212a21cc0190ad2)))))))) (q (q (q (q (q (q (q (w 0xf14339884b81aa 0x1c1c39d49158776 0x26ec2ce85990e6e 0x1f6c39789151946) (w 0x245636985610e26 0x2cac66d8d4d024d 0x48a5b2c035006e 0x96c0078059051e)) (q (w 0x2e45b280eb04ae 0x1ac4066813d0d22 0x245409a8d4509c6 0x1ee42b487350da6) (w 0x167c36e49158872 0x57c0754b658d9e 0x25ea5cec0b901d7 0x68c5ce89d10b3e))) (q (q (w 0x2d9410b80cd0492 0x25ee6a38dd51a96 0x19dc6e787071ba1 0xbec5ed47079c1a) (w 0x5dc0bc87010b3a 0x33436786d902ea 0x5bc0b582488e03 0x114c6b38d2293a3)) (q (w 0x14dc4908450973b 0x32265ce82170712 0x1c5c2cc8c090eb9 0x1c1c38089d11912) (w 0x92c12a834d12f6 0x7dc3f98427168e 0x1c0600c89bb08fa 0x1c1e6a38aa716c9)))) (q (q (q (w 0x5e406a8c090c91 0x381c336817502ee 0x1c041dd83c50e0e 0x85c37047019376) (w 0x1f6c6c780d71c0a 0x2a9a370c7670e3e 0x4146c787078776 0x1d9c370869d133a)) (q (w 0xfdc1c48d9c8dc3 0x212c3e04c899c16 0x1b863708c890776 0xe241fb87071c15) (w 0x167c2cc87670f1e 0x1c0438f86330dc2 0x1b8648a84390f72 0x336c093828d001d))) (q (q (w 0x2e401a80371656 0x52c20d84848e03 0x188c3448db51a76 0x245437081550292) (w 0x10e63dc85690872 0xd1c1a68a510e59 0x1b862138653088a 0xeec1e283b30ce5)) (q (w 0x1cbc39b873b0dc2 0x385c2cf859d0b32 0xeec1da43b38e26 0x1c1e46385328dc3) (w 0x1b844dd85990e76 0x1b4c05880ab0166 0xece39a87130766 0x1a440858de30e5d))))) (q (q (q (q (w 0xecc38986b1027a 0x3464358484b8f72 0x1cba48ac109118f 0x212c36989150fb6) (w 0x1cd438985610766 0x76404243b38f72 0x2446148b2b055e 0x57c19f82b7012a)) (q (w 0xd1c1a687dd0eae 0x174c6c7844500fa 0x1d9c082869d13e6 0x26ec022803f009a) (w 0x15a43dc84390766 0x26741c18d8e80fb 0x13403e8e0b07e6 0x1f63dc84390766))) (q (q (w 0xd1c1a689310ead 0x1ee44dd807d1b36 0x1f621c83b30032 0xf146a580d50f6d) (w 0x19aa3dbcded157a 0x3543f98255025e 0x153432f484b818a 0x24566e486570b3a)) (q (w 0x68e4f181a30125 0x12ec1f9852d0491 0x2c843ac875d07fa 0x1c5c34a859d0b32) (w 0x212c48a81a30682 0x2d1c1258347069a 0x3dc23e87f3084e 0x12c01f804d03ee)))) (q (q (q (w 0x11403e87b70216 0x15a43dc80190766 0x21e414d41a38872 0x42c0fb81a31097) (w 0x641d9807d0f6e 0x68e21c85690f72 0x19ac6e789891ba1 0x348a48ac0c501aa)) (q (w 0xed41c184530976 0x68c1dd83c5122a 0x134025807d0f6e 0x10e41d980190f72) (w 0xbc4193407d8ad2 0xabc595805d09a6 0x24fc2a4854b08a2 0x14cc29b83470fba))) (q (q (w 0x363c222869d093e 0x1ee44dd85d3020a 0x127c43e8e048347 0x2a344ce8d8f076a) (w 0x1b840d187671c16 0x18cc05880ab0166 0x10e41d987b91376 0x25ea0d1c07d0ad2)) (q (w 0x109c3f9824b04aa 0x2d9405580b30dc2 0x188a3dbc01903ee 0x3dc06280ab130e) (w 0x1c1e3838b9c90fb 0x2cc383856f0e2d 0x27422b7c10d0162 0xd3443e856f0212)))))) (q (q (q (q (q (w 0x11f43f98b470496 0x1f8c6f7456f83ee 0x18cc6938e0b0166 0x19b22b7c0190ade) (w 0x18d2383c0ab01aa 0x2cc1c186cf0b32 0x15bc1e287070dc2 0xecc03e81a30f6e)) (q (w 0x1ee46da407d8872 0x10e41d9807d0292 0x34ec08586888347 0x188c08486888adf) (w 0x5240d1856f1a76 0x10e41d9807d02aa 0x68e0af87c680fb 0x1e543ce83011255))) (q (q (w 0x167c2ce85990ed6 0x1e3439187b91376 0x27f43c643b380fa 0x30344c289048873) (w 0x1e542cf876b0a9a 0x1c8c2cc879d0b3a 0x15bc4f6875a8adf 0x13402284390d82)) (q (w 0x642b483b301ee 0x33460443b380fa 0x1a8413d8a950d02 0x1e741c483f70836) (w 0x26ec2cf85990ed6 0x10e631c87230e72 0xff41f984b10b71 0x64c0bd82910882)))) (q (q (q (w 0x9ec4cc824b0492 0x14dc29986a10a96 0x1dac3ca879d0212 0x26ec2cf859d0b32) (w 0x2c405580b30dc2 0x15a41d986390872 0x1e3439187390f72 0x52436043b380fa)) (q (w 0x1f603e87390766 0x106c33e88791529 0xe0c60483f701aa 0x10e61bc85328767) (w 0x13fe22284ff0539 0x15a639b85950e75 0x15be389859f0e5d 0x19f62288b7d1a45))) (q (q (w 0x174a3dbc5990e2d 0x52434444ff89fe 0x1ad23e3c8c702aa 0xfda43ec72d0292) (w 0x52435e48c78836 0x227c39649158e6a 0x245244fc7370e5e 0x524311497b9376)) (q (w 0x5242b749878da6 0x1c8c2cf876a933b 0xabc55384fa93a3 0x1f8a27dc44d0fa6) (w 0x315c3d349ed93c2 0x27f63f0879e93e7 0x2e5a55ec8d704e1 0x1c9c5cec70f03ee))))) (q (q (q (q (w 0x322623181e89853 0xadc1b08189067d 0x30c09583fd1656 0x199403280530346) (w 0x11ac30a8c0103ce 0x13a4228879911ae 0x1e7c38781f70f22 0x1c9c6c8800b0e7a)) (q (w 0x68e66586648313 0x1ed43648b2b18cd 0x62417f81a300ea 0x1d7c61486a51b22) (w 0x1c9c4f989fd191a 0x1e7c3c8870f0e7a 0x7dc3b786c5123a 0x1f439e879f0e1e))) (q (q (w 0x1b140398cb68313 0xbf4180875f11ae 0x27f46c881891256 0x1e7c38781f70f22) (w 0x38120c4c07d0e7a 0x1dbc08286a50172 0xe1c60483bb016e 0x364406b8aa7042e)) (q (w 0x1e7c0c4863d0fc2 0x62603e873d0f22 0x11041dd8a7b1495 0x1dbc39386c5020e) (w 0x27f62cf87268347 0xfe420d8b9d0d49 0x34ac2c983010f4e 0x1cf44fe876f0e4e)))) (q (q (q (w 0x27f64fe876e973b 0xff417d8b430ebd 0x37dc1c483f707f6 0x2e7431e89fd1a56) (w 0x6260c4807d0f3e 0x1f6a5cec07d0345 0x1c9c3c884e91b22 0x30a603e876f0f3e)) (q (w 0x1d7c49887b514e1 0x7dc3dd8c8d0cca 0x1e44274870f11ae 0x1b143938045009a) (w 0x1e9c614845108d6 0x6243b78b9d0806 0x29c603e879f0e7a 0xde43e283bb17e1))) (q (q (w 0x134c1a382af088a 0x13425b89310f6a 0x1c9c67e804b008a 0x29c438786c50ede) (w 0x2e7420187a71852 0x1f439e81890ede 0x3644088853e94e3 0x1e4427484510ba6)) (q (w 0x1c9c352827b0f3e 0x28343cf4b9d8e7a 0x42c38786a504f6 0x1f439e872714e2) (w 0x36443f04a718312 0x2fc63c884510a6e 0x36447028c4709f5 0x2fc456081c10ba6))))))) (q (q (q (q (q (w 0x13a438187a71656 0xb5424f80b10f22 0xed41dd810f0772 0x1dbc3cf80ab0166) (w 0x1f439e8a710c7a 0x24146af44fb8312 0x127c1dd82fb05aa 0x4241da8b9d0772)) (q (w 0x18f405580b309f6 0x62407b807d14e2 0x24e4062898889f7 0xe0c48283f30552) (w 0x1c3a4c4c04d0d8a 0x1a9413d873d141a 0x1dbc4c4863d0212 0x37dc2c9859f0f4e))) (q (q (w 0x62427d87271a56 0x62603e873d0f3e 0x62427dc1490d89 0x2ea203ec07d0e7a) (w 0x6261c582ab0726 0x262639a84ef0e6d 0x18fa312c04f0c49 0x1d9a538c63309de)) (q (w 0x36a400c4b9d9376 0x6260c4849e9753 0x1af42668ccd0f25 0x1c7c3ab82ff0966) (w 0x367427b84f90e6a 0x364422980191752 0x20241574bf180fa 0x30a613e856a9013)))) (q (q (q (w 0x2aa44044c678806 0x32343ab8aa991b6 0x1e4c2358ca39a1e 0x361c2b0873518ce) (w 0x2fc403e8019195a 0x13bc33f4ceb88a2 0x41c525467f8f82 0x1cd463387929a33)) (q (w 0x1c7a693cd870ac2 0x34fe00c8d87183e 0x13dc39a8ccd0d79 0x353669f80190ba6) (w 0x353400c8c1f0f25 0x18943da8ac89a9b 0x314425b8275008e 0x1af43ab810705fe))) (q (q (w 0x174c27b84f90e6a 0x6403e8d4d099a 0x2022628cceb1a7e 0x2c9c4f78d4d9026) (w 0x15245608d6f0a4e 0xff420288fb0d3a 0xde45858d4c9abf 0x1f0406a86e1076e)) (q (w 0x13346af84410776 0x158439a8c670f26 0x33ac5f88d3f18a2 0xe1c52c4bf180fa) (w 0x242c6338ca3106a 0x32b46c385610e6a 0x2fc403e84511752 0x73c5114c518032))))) (q (q (q (w 0x1e4a675cd6f11de 0x1cd438f878f18d6 0x33ac00c85d309ee 0x1f462884531b22) (w 0x5bc4778ba298d7 0x5e60b8816d02f2 0xf3c533c4cf14cd 0x35c702849f0fa6)) (q (w 0x31ac0bc8387154e 0x2fc65f8807d18a2 0x1d9a4eec9dd0e7d 0x2fc4628c0191a2e) (w 0x1fdc2668db697e3 0x6bc1244c6b9056 0x133457a8893034a 0x35364dc856e9a7f))) (q (q (w 0x357e12489e31a7d 0x352c2948d8f81aa 0xa3c12582551ade 0xff457888fb0532) (w 0x15bc63582751a9a 0x1f441587f70b3e 0xde44098c4e95e3 0x204e06a86e1076e)) (q (w 0x133457883bb1aaa 0x167c2cb882b0fee 0x35ba578cbf100fa 0x363a627c8ef039e) (w 0xa646a585290496 0x313c1fe8a9511f6 0x1cbc6358d4d04ea 0x14a603e882b0fee))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648864107700828045351),(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,88860106484765013867577384),(12,770094),(14,515043509127709532471063355532),(15,95),(20,9150675063626660593871),(21,126457193234599),(46,1139523417747366029),(47,9334975834338937225364),(49,941365585442832528),(56,1121529913650503881),(61,13825605775),(62,74962256289163979581562974),(66,71334740848004539675189385),(69,16913350779),(80,2474736252199820223822533220450344),(81,9298280541962477576307),(82,8117414157133615882380),(90,16443400371),(94,73751411801025943633633427),(115,1135044011537080521),(116,297137347494716228791800496162),(117,55616380669045303128760456),(128,122407096840658888262115334),(130,436899197540114461),(135,14631010459),(136,806211407535628314),(156,10470162465),(159,85772108693537),(165,16241352734),(168,1139543210903052318),(169,8929205998867360899207),(172,83572548182049),(178,2089335797133173826439968242941962),(179,680093575471693855),(180,1094495120471482569),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,95117554827398),(188,74962367019223544285446278),(192,562985691509096496),(194,4464548966684519170080),(195,9335151499467107565724),(196,73148498570856949995421830),(201,126455112851590),(205,1139539913509396685),(206,9335137988668561154249),(208,1121523315976634537),(209,5030577362252870464646180965679136),(214,109413823348873),(217,70124486732194071539032209),(224,11544125578),(227,60482389129095748591603422651593867307),(228,1139547609419415733),(229,995415378108162204),(232,133606435250206),(233,130304208887976),(239,71636529450430093679771784),(240,36874451373274354178801679),(253,9187523510829668040902),(259,16107577488),(260,355820107844632593),(262,9187523510829668040905),(264,1378164161628233746),(268,133052988022930),(270,121510196502728),(273,1427417854162581457445396562946634865632149570),(295,4464648029931456340016),(306,302090619030650835145106874395),(310,72845455256526777952116878),(313,3948013091778883608607),(325,2515266397298923014271456770277404),(331,851250702679736368),(339,14794739153262386675778),(346,76171514199765411257778348),(349,1085481323139809415),(352,1121524415823773900),(358,1094495119531548811),(367,435805674616520401644369838214),(370,98416425255046),(373,8892375600151817486536),(374,12175328519691929477130),(386,119860391796882),(388,1053963823470960778),(402,9298244509318241714317),(405,136904701657289),(406,130306356682952),(407,9335174031760506552529),(410,4058639521273291726862),(411,986403230916870298),(413,5111783788315420822729688700616904),(424,927820695659610193),(442,136905574113449),(445,1121530462130725015),(465,465519862336850895076083253388),(473,5132051338104280307438587793383489),(478,12684976266),(489,136903761952921),(499,481935743771074586),(512,127008761307271),(515,14497136807),(517,123314123386407213708361757),(519,38690090875711259589083168),(530,138553297944732),(531,4169401061505165950993),(533,73446855664506345412321311),(534,544988886527975456),(535,3579078210303484485654),(536,4169450602749730758703),(537,409860003831472142),(538,355810211233259542),(539,70730204160228680669446282),(540,134156727787698),(541,1040450275407184076),(543,1085496717980950733),(547,127007485771918),(550,14295441555),(552,15705358563),(553,16242229475),(554,16242262243),(555,508960089509019662),(558,297140974714950986839901093940),(560,316948619769650501590033653808),(563,531485236149411875),(565,139104530219221),(567,1040456322586566806),(569,127008761061545),(575,1035943376841785487),(577,4722929499351238410332),(578,1094495670428213395),(579,13282196230454150496295),(585,115462009725063),(588,76473745654662473696542925),(591,1035943376841785478),(594,139104932921525),(598,486447588594638895),(610,76171477315286115515269330),(611,132506655146185),(612,307042076882487431396084695084),(613,13429788193594314162220),(624,76473745650166568704188588),(625,1179681),(627,131955220668523),(637,1116958684795641889),(639,21270122678718304475098229727021170720),(640,4612194985665668907088),(644,9187577559523492823249),(649,62871706699349633019265160),(656,36876296263881447094837295),(657,9335174027911947329752),(660,2765605500619545577912491221472252283759296544),(666,1139543212648243404),(670,8486488675484553076870),(671,133605831172274),(672,4612194960923368357905),(678,1058466322915647630),(682,1139545409590984885),(683,9150688575525389566132),(685,1135041812513841332),(690,1751966233731678310),(692,133056611442752),(693,37783396511001936975593504),(695,14630740032),(696,316950433490470847659435851833),(697,1085484072322023622),(699,5030354530930031306396609131528248),(710,16913416315),(711,138554572284001),(712,138554170359931),(715,16241352795),(717,36574359997414816984080409),(727,3468402267056396263453),(734,9335151509361906786461),(738,133605831172277),(741,1040451924539949206),(743,1139547611097038878),(744,4612122919274195460125),(756,14351864145614343323654),(757,563012083009683516),(758,14942159955973048975366),(759,18278953995425891386640759308260016162),(760,15089887040847405711394),(761,3186967),(762,66497856824778177679360139),(763,14499591248083033849922),(764,1801505829632753766),(765,8043465016613079097377),(766,833228057832972320),(767,3350823),(768,4612167936026263920666),(770,134156727894235),(771,80273610948675),(772,14315123807345938333762),(773,1819520228142235750),(774,14647165200672710262850),(775,1837534626651717734),(776,14942313105852063088706),(777,15052993570294320398402),(778,139104530219189),(779,3187019),(781,1058466323519676623),(782,282275719461735382394102431750),(785,80273610948638),(786,114363102224523),(787,1139544311152943261),(790,5132051339918259620950751416254652),(791,13466420430076284846086),(793,1035908187906162790),(794,1089951383434608754),(795,76473745654663023385247945),(796,1080944184179867760),(797,702641815480746012),(798,1116972981198831736),(799,1053922586415644778),(800,414381198463688735),(801,508942495175229478),(802,1090000867430719627),(804,1089970077414260859),(806,436892596644823057),(807,1085495067505270953),(822,684627416971264024),(823,70730278001255868154872008),(830,1053968771339935867),(831,74962034928244989530677272),(837,563003285842886688),(838,76171514217785310546690228),(853,9298244509318241714379),(854,2064513),(868,1058459725644046478),(869,1117024664621359281),(871,80273610948666),(873,80273610948672),(874,1121528813870399695),(876,927821796849270862),(878,981864992377716826),(879,4722659249284238778385),(880,14094090329),(882,98968060395688),(883,74962367014719950362837190),(885,1139543212648112304),(887,36876185524866912287866959),(889,1085489020191482032),(891,1135006073687965819),(892,118761148563591),(896,626446022704158281875865084041),(897,4612122917624928018464),(898,770176012641493006),(899,698140964632444952),(900,563016481593213022),(901,111610900471954),(904,127558852665479),(953,117111881121927),(980,133605361385670),(981,7711671320714378879023),(982,131951059410991),(983,508960089509019718),(984,131956832059503),(985,14832836817),(986,113813011112078),(987,113257952993358),(988,16108011631),(989,4058499894839557218321),(990,4722659247634904252433),(991,120410617364630),(992,1117019161626460249),(993,9335137998015349260457),(994,9150566911255912128534),(995,10469777441),(996,94017909022854),(997,9150666051479267909830),(998,52782665293851),(999,1117012018828288152),(1000,1094503917638443206),(1001,14564294809),(1002,1085496717980852429),(1003,436897547735801887),(1004,1035947767907999771),(1005,4722897968105123438651),(1006,8855473062466563088465),(1007,1080943081916342302),(1008,4722915986902954598494),(1009,1058466873409683663),(1010,9150666051479267770566),(1011,118761216139399),(1012,119311240405195),(1013,977397681265098894),(1014,116562259992721),(1015,9335169527061703000269),(1016,1117024664621293736),(1017,508942495779250208),(1018,127558852591785),(1019,15705260155),(1020,131957100691567),(1021,46),(1022,3579078213603831308302),(1023,129207784521866),(1024,1040450824424702118),(1025,4058765613815044628494),(1026,118760544723082),(1027,9335110968169972957372),(1028,76473708761179823500034248),(1029,41875712511468207738962431517922607238),(1030,4612122903329330561056),(1031,14027399318),(1032,127008761307302),(1033,5030639293411195490883389797482585),(1034,139104596893867),(1035,4612122903329330626591),(1036,1139543212648366288),(1037,1139543212648120490),(1038,1121523315976560841),(1039,136904768422041),(1040,1139547611231568050),(1041,6235720156976914792584),(1042,1056798),(1043,10201604120),(1044,1121528814205984976),(1045,16913219707),(1046,1056826),(1047,684613670324084766),(1048,14630789210),(1049,707150362641645626),(1050,1134987379708313724),(1051,80273610948704),(1052,539769061058762446553242501160),(1053,127007553347786),(1054,1139531116141191322),(1055,139103053766856),(1056,136905573728409),(1057,9298212923638247186507),(1058,563016481593065532),(1059,990912324880752787),(1060,1139547611231617208),(1061,69518990588509006684618784),(1062,1139543212446843085),(1063,136355683164224),(1064,8707921672962785788108),(1065,1139547611231699122),(1066,1094504467595583658),(1067,16644055165),(1068,127007553347726),(1069,114363102470286),(1070,1139547611231748312),(1071,16644964481),(1072,1139543210634641553),(1073,2031745),(1074,133605428519114),(1075,1094503917571096746),(1076,936862535235272838),(1077,1687598),(1078,990912328639307915),(1079,131957099716638),(1080,126457662529566),(1081,133604488110110),(1082,16912441374),(1083,1134992872366907451),(1084,1035913683047817277),(1085,1089956879381569597),(1086,113256207859745),(1087,113257147269167),(1088,13825335360),(1089,1089990971155439762),(1090,986402131404865678),(1091,132505379938449),(1092,127007821758663),(1093,409860003831472150),(1094,118761551216787),(1095,1094504467595583690),(1096,132505111175335),(1097,9150670557827942449320),(1098,9298140851200600834080),(1099,126454307012635),(1100,1085489020795486384),(1101,8855414550312466382990),(1102,16108044399),(1103,579421832443335015148236046362),(1104,138553096110173),(1105,129206173802669),(1106,12148105354),(1107,113809520967815),(1108,1040445877024596103),(1109,4501487472134567878682),(1110,76472638696859375479431307),(1111,1058470171944542378),(1112,101716705247376),(1113,1139544862318100653),(1114,120410684883144),(1115,65289669010057027776749704),(1116,797197610338566158),(1117,118757658902675),(1118,4058765613814977445902),(1119,8855432564711244300430),(1120,119311173279886),(1121,4058576456033222402062),(1122,972894081637777558),(1123,1139531116342124698),(1124,7711315545692685828144),(1125,15638012054),(1126,481918149437308975),(1127,1135028616293875868),(1128,15503868039),(1129,851250702679736352),(1130,72846488431799445993488416),(1131,136355146301483),(1132,38690238463189493702164509),(1133,132505379938511),(1134,316950433490470860304020889629),(1135,1049465171511754958),(1136,129207784136843),(1137,4169459592354651783182),(1138,1058466322848465038),(1139,8744333220418295660604),(1140,8080651300866537078923),(1141,129207784038539),(1142,71335294236765365886902286),(1143,1139543212648317098),(1144,9335146996416699236506),(1145,1121528813870399654),(1146,1121528814205796553),(1147,4722659249284775673885),(1148,38689795687284129957158959),(1149,1139544862318485724),(1150,38689795687281930933903407),(1151,129207784546474),(1152,644075223075119146),(1153,8744333213820420489264),(1154,1139531116342493384),(1155,76473745663681218024734920),(1156,4612217505313207337019),(1157,16309305557),(1158,1121528813870244045),(1159,113259361722383),(1160,139104060407989),(1161,127008090218643),(1162,126450683093025),(1163,139102986403949),(1164,1085497268072218825),(1165,138554707361915),(1166,851250702679670816),(1167,1080977169931051089),(1168,1058466323049865370),(1169,131951059542065),(1170,128656685785135),(1171,508960090113040416),(1172,1139544312226996437),(1173,133605361270938),(1174,563012083009585200),(1175,127007486197902),(1176,114363102093451),(1177,1058460275534569670),(1178,702630265642000443),(1179,134156727763129),(1180,121510129402006),(1181,121510129442966),(1182,132505044336841),(1183,14094508182),(1184,113260167282715),(1185,508966138500882511),(1186,9150670557827942711496),(1187,139102785249468),(1188,103915929870492),(1189,115462613680263),(1190,131951865233435),(1191,119311240364231),(1192,120410617782426),(1193,136905573990581),(1194,58828167438379),(1195,1085496717980573866),(1196,9298280542513307254996),(1197,136901546549337),(1198,4464621031976145002543),(1199,9187577558973267247304),(1200,4381302565914079940212204117811274),(1201,1139547611231641817),(1202,1135043461982617789),(1203,36875705900513246224801823),(1204,4169459582458442948622),(1205,9039481125597648486460),(1206,139104060383445),(1207,129208119345182),(1208,133605361385622),(1209,1139539913039519898),(1210,112163474841735),(1211,133605831188693),(1212,7674638245172531699743),(1213,569491108199053144606880022561),(1214,1058466322915647686),(1215,136905574121673),(1216,136905573867689),(1217,136905573990569),(1218,131955556311152),(1219,657601420891791393),(1220,128658296397888),(1221,549504033309335631),(1222,4612235522460495913054),(1223,37782879889577884168896591),(1224,127007620407462),(1225,1099011915513651410),(1226,139104597278893),(1227,8634067138824709456076),(1228,544971293066723360),(1229,113253993013263),(1230,981852345241706527),(1231,9003002016999626956948),(1232,133605831123122),(1233,1089970077414260850),(1234,1139531116342476954),(1235,1121528813870252208),(1236,576525630670856271),(1237,3948040130970779901981),(1238,36876296263881448235851818),(1239,355801964828901393),(1240,3468253615279787155478),(1241,7785453852792479875210),(1242,1094498966211584147),(1243,127007687565462),(1244,3579091739248066830368),(1245,4722915988552020713566),(1246,1089990971088339142),(1247,4058639506978097152031),(1248,136903694917813),(1249,1139539913509298381),(1250,53199119357155448965939336),(1251,1035946675645563080),(1252,98967590600762),(1253,133604756594739),(1254,33249039131134402605752334),(1255,33249039131134402605867025),(1256,131956026073200),(1257,8634116677870720508108),(1258,14497235123),(1259,132506655146153),(1260,43525941701105167991521312),(1261,684613669988286496),(1262,623960469005151065381060214816),(1263,133055739748507),(1264,8154037394664548139040),(1265,126455716831366),(1266,76473745663681217957617864),(1267,436884902009831455),(1268,38690238350587407785787421),(1269,130306826453197),(1270,4766908538071592604516642221391904),(1271,1117009269914927302),(1272,9335174030111171870889),(1273,623996737628375285744263356448),(1274,544971293066526745),(1275,1139547610761887925),(1276,7600707137191037755434),(1277,7711315536895518933024),(1278,136354072584312),(1279,129758144053323),(1280,38689795687284131098124336),(1281,98967590600734),(1282,4722929497701635309659),(1283,127007485812883),(1284,98967590600768),(1285,1139540462862180509),(1286,4722875425365692899360),(1287,14497235079),(1288,123615100291544634567647238),(1289,38689205319407381657427993),(1290,114363102478471),(1291,127008090218649),(1292,38689205319407381053177873),(1293,38689205319407381657427997),(1294,1121529362753642697),(1295,8006463442074871758928),(1296,4722911481653858361423),(1297,9335169527061702738093),(1298,9335169527061367455961),(1299,136904701657257),(1300,1089998118048170185),(1301,136905506881717),(1302,1094503917571063974),(1303,1121530463808970968),(1304,121510599155912),(1305,563016478237302816),(1306,127008761258150),(1307,1121528814004134022),(1308,38689795628729639025442895),(1309,136905573990579),(1310,1099011915513651385),(1311,136905506963637),(1312,14497136793),(1313,122105197422654854925770786),(1314,132506655015113),(1315,4722884457306845331515),(1316,599232500292505204447992463560),(1317,65287528831902926060085274),(1318,1139547611231781084),(1319,62870046267194771252543623),(1320,1058460275534078091),(1321,1121515067826962569),(1322,1135026959375114270),(1323,136905506832565),(1324,9298276039463033012434),(1325,133605831155925),(1326,9335110967620082966728),(1327,544999334170386520),(1328,4611978784841914384401),(1329,1058470171206344843),(1330,1094503917571219669),(1331,74962293205222906998137032),(1332,127008090169494),(1333,1139544860908757171),(1334,8892393620048891740359),(1335,1094503917638443174),(1336,8634112134683976319087),(1337,136905573990551),(1338,103915862712458),(1339,3468402267055859392541),(1340,562985691509030944),(1341,680096872194629658),(1342,4722803380417381130272),(1343,127008090243279),(1344,129200737411102),(1345,436866758121570326),(1346,3579091739248066830361),(1347,1139539913509019818),(1348,4501442453732627988506),(1349,9335174029561080512725),(1350,120960977551507),(1351,8634058125577939419334),(1352,8892393620597372199057),(1353,9298244509318241714380),(1354,544988885588344857),(1355,76171514199766512648708300),(1356,7969754636150751019153),(1357,9335151511563212128460),(1358,123617277192009961460531234),(1359,76473745650164371560169672),(1360,9187573055923462799573),(1361,1094501717541298383),(1362,133597307232307),(1363,16309223571),(1364,626472622171603138407065878735),(1365,1121528812594897041),(1366,40546382799059404216483635499561623578),(1367,127558852616358),(1368,76171514199766513923891408),(1369,9335151512113102061741),(1370,136905372663977),(1371,1139544860908757149),(1372,76473450461721297466007696),(1373,134704336044232),(1374,74962034441838634165821466),(1375,36876591452328371157786706),(1376,1139539913106366621),(1377,4722911481653858386011),(1378,15503917191),(1379,4722915986902954524751),(1380,1139540462124204220),(1381,596749969572003696644192960572),(1382,133605830836371),(1383,7785075489943191248970),(1384,4501537039220810170433),(1385,9298240006267967611082),(1386,4169432588351288246319),(1387,70427603630808318149271692),(1388,14496096279),(1389,1094507216374653129),(1390,9150566928848098377817),(1391,139102986313901),(1392,76473450479738995181469900),(1393,1139543210836074669),(1394,9298280542513307295960),(1395,8043483009567219245070),(1396,1040448076048335047),(1397,63475173277808086433841299),(1398,9187573038877945249942),(1399,833236304170188832),(1400,41210733363323592810509888427037253664),(1401,73144734984653170192941115),(1402,1139543212648366256),(1403,481935193277063238),(1404,73450951463264434129682638),(1405,8633724803119682150415),(1406,9335174027361318961352),(1407,7674777890846378377350),(1408,8006323828837021392928),(1409,76473745650166570851860680),(1410,8966153560996902494342),(1411,8634062630277010899082),(1412,4612235510914348630042),(1413,132506990485703),(1414,1139543212648267957),(1415,9335169527061367455956),(1416,136904768684201),(1417,544757697290793403921059741836),(1418,14094033031),(1419,1103511116020621519),(1420,1139547611231781052),(1421,1062978719844114637),(1422,127008089751687),(1423,132506990485680),(1424,3579091739248066830365),(1425,1139543212648243401),(1426,1067411942136045615),(1427,1139543212648186057),(1428,1085496716369961130),(1429,139103053611165),(1430,76473450484245341574242449),(1431,15503999111),(1432,133055538405577),(1433,990912328102027403),(1434,1058466873409249419),(1435,70730278001249820706291850),(1436,1094503917571219657),(1437,121510733349021),(1438,136904701575337),(1439,9187564032779745624237),(1440,41377110001486067257503549450413891616),(1441,508960090381475872),(1442,936862535503716487),(1443,4722875446807511826479),(1444,118760745910407),(1445,117112015798416),(1446,1139544862318362829),(1447,114363102011527),(1448,136904701452438),(1449,1121523866068074707),(1450,1121523866068074712),(1451,76171514204273961841918163),(1452,1058466323184050376),(1453,16711885004),(1454,14094483603),(1455,1139547609419653289),(1456,977334450822586399),(1457,986399382491603098),(1458,981864992377716859),(1459,932325396946477086),(1460,76171514204273961841959128),(1461,1139544861982810317),(1462,1139539913106604205),(1463,14497136825),(1464,1085466478122246174),(1465,65289410570967669760229521),(1466,1121528813870399704),(1467,131957033476281),(1468,1085495067303846033),(1469,9187451438390478045365),(1470,133605831172243),(1471,1094498967956816050),(1472,15704481822),(1473,1139544862318485692),(1474,1139547611097571545),(1475,1121528814205984944),(1476,9335174031760841998553),(1477,1058460825156141226),(1478,129206643695786),(1479,562982392370028573),(1480,65288783476248604570755208),(1481,4722897966455855734831),(1482,481917598943272974),(1483,436884901942657053),(1484,481939042305957930),(1485,1121528814205788361),(1486,569518309251359912295639269466),(1487,4612194985665400274992),(1488,4722929486155488034848),(1489,9298276039463032750258),(1490,10470252679),(1491,1058466322848104590),(1492,74962330094207449487589470),(1493,9150666051479267508390),(1494,129758144512172),(1495,1121523863249158325),(1496,623994324019996159026714984582),(1497,1116991675178483832),(1498,134704671662230),(1499,128103306305670),(1500,3579078210304491118609),(1501,995415928669298886),(1502,124806650757288),(1503,98967590600871),(1504,133605361385607),(1505,1012654900665982928595003260938),(1506,616559428347356915480281186364),(1507,8854874055127276453918),(1508,127558852329607),(1509,136903225057464),(1510,10133684248),(1511,8744333213820420685872),(1512,1080943078694838302),(1513,127001244287006),(1514,9298280542513306992820),(1515,136904432885932),(1516,133605361016971),(1517,1053941280395296874),(1518,98967590625448),(1519,927840490828922958),(1520,128658296397871),(1521,981870484633411611),(1522,65892212976519090115174414),(1523,1139547611231748280),(1524,981897975645864011),(1525,481918149437243418),(1526,3948017612972643278879),(1527,15704481907),(1528,41210733363323592810514405221005508640),(1529,8043483057952845250653),(1530,8043591158639566749789),(1531,98967590600800),(1532,85768014356507),(1533,702611573541429275),(1534,1035926881885814886),(1535,8043483056847964200992),(1536,3947868970543292342289),(1537,70376932425838),(1538,73148645811492583603830831),(1539,1085495067438088337),(1540,133605360877718),(1541,133606300934345),(1542,133605361328329),(1543,133606300934298),(1544,4612194984015327404091),(1545,972892980246560902),(1546,6973445782741283438639),(1547,94018513068170),(1548,16443154561),(1549,927794302950825999),(1550,5111707026057354508643886771110033),(1551,4722915986902283436079),(1552,3468280645673778593809),(1553,9187519004480322003148),(1554,1139544860841705629),(1555,4612194984015730008111),(1556,37783396511001936975585312),(1557,79173092532240),(1558,644064778452729887),(1559,122408351372412926619615298),(1560,123315045737123898500644930),(1561,76473598089726430331855014),(1562,1058466873409659027),(1563,914292853273387022),(1564,1058466322915647623),(1565,986402681496150155),(1566,117570471193471488694116358),(1567,797205857883873312),(1568,1121530463808970936),(1569,562985691509096480),(1570,94018714427538),(1571,1139539912234213546),(1572,1085496716705767594),(1573,576529479699906619),(1574,1085496717511073962),(1575,1139543212648317117),(1576,69521277984785145543770202),(1577,9335137998564434337968),(1578,1139547611231649980),(1579,4612194960923368480800),(1580,1121528814205984849),(1581,3984978655114472939567),(1582,4058639506428005761055),(1583,1139543212782420168),(1584,9335174032310597722319),(1585,8670987648569959596187),(1586,122406174417886809864421391),(1587,309521584218150399996185763872),(1588,1139543212648169648),(1590,8670987648569691422859),(1591,129207784661199),(1592,170157800778040553344717729201773397532706),(1593,4612231017210392879163),(1594,129206173704365),(1595,9335038906177552965786),(1596,133050571644944),(1597,139104060121269),(1598,626472924403067052012930293960),(1599,9335174031207529119901),(1600,76473745650164369412497576),(1601,1139544312159985845),(1602,1085497268072161425),(1603,1085494517279621265),(1604,35969601890166022993207310),(1605,136904701452441),(1606,3357663238224448061471),(1607,7969808679346547925128),(1608,9298248970029465772060),(1609,14228717645),(1610,1121528813870096557),(1611,126457662529583),(1612,1002758937318736161087940681743),(1613,614080523592900711648399187990),(1614,131950053400672),(1615,1085495067505139857),(1616,1121528812259319953),(1617,23112760260770606487520719188839438955680608149536),(1618,1000285777286411091199117246489),(1619,1139547609419391129),(1620,75263602025642968384438417),(1621,133056612221051),(1622,8634112124787297796190),(1623,1139543210835968173),(1624,1085466478256726161),(1625,9335169524304802873450),(1626,1080916691489529903),(1627,355810761995796494),(1628,131955220668463),(1629,927820692370874383),(1630,76472158959926164293804079),(1631,54408008319294779116945440),(1632,8633652752125667172382),(1633,7600567525602522120230),(1634,9298140877039728304144),(1635,8043708243427744768027),(1636,9298140868245044707422),(1637,3357573159633824243729),(1638,2535593382718844513869897874538527),(1639,76169927045596515364372512),(1640,8043708210440315338783),(1641,2596450506284257890817111471898639),(1642,981897972759781408),(1643,122108185952827929656680482),(1644,1121528813870317752),(1645,76472675437228434505547921),(1646,14631002247),(1647,72845418363038630533013646),(1648,138554572234864),(1649,66498483964537087903039633),(1650,1139547609419653304),(1651,133054732394574),(1652,4787193425973211725245748555784332),(1653,9335169527061703123170),(1654,66196547657538609962229900),(1655,55617266144289887205113992),(1656,3947895998188370518033),(1657,8080601732130087682126),(1658,1139543212647948381),(1659,1085494517749383337),(1660,1117025762320244814),(1661,9335174031210683146397),(1662,614080523592887207447593484319),(1663,62870046285209169762017416),(1664,508942496047685664),(1665,69517957543829729566261342),(1666,702640713217089569),(1667,1121529912375025817),(1668,9298194897145512566875),(1669,5111761502068839011908662646652988),(1670,1139514620849135674),(1671,136354877857822),(1672,1080962878159519856),(1673,7600761173241754034209),(1674,623988277693590458920372224148),(1675,4722915988551550877743),(1676,534835436190948770284218834975),(1677,9335174030110903369933),(1678,8255332416),(1679,98967926169768),(1680,128105185681579),(1681,16242262139),(1682,74962330094207449487491166),(1683,623996741686695040446748123168),(1684,128656685883470),(1685,136355146326136),(1686,4612194984015663063088),(1687,15704498299),(1688,1080992560945946667),(1689,1135026961186553870),(1690,113253590360079),(1691,1053968764628787306),(1692,16241352800),(1693,14630739998),(1694,138554706452539),(1695,626472622171607642004008599702),(1696,74961886894908745120989214),(1697,1080947480969617441),(1698,10201341985),(1699,16242131067),(1700,83569393803297),(1703,981883686357368922),(1704,85772108308513),(1705,9150512885652569923662),(1706,1116976276981882938),(1707,981819905286594574),(1708,139104932790453),(1709,1094503917571096749),(1710,76171182131347190535807123),(1711,5132063720829809803300137117859974),(1712,9298086840441269624910),(1713,72543592394193635277135904),(1714,5030631855189759344536765025976352),(1715,1058470171944542346),(1716,65894057650919864000569366),(1717,76473745663672969002844328),(1718,131957099815024),(1719,1139543212648317100),(1720,698111270704111638),(1721,62265435517668605521289238),(1722,9298276039463033053394),(1723,76171477324293313964662964),(1724,4612194978517702271008),(1725,1135026961186545691),(1726,1085481873164558512),(1727,72846414748459278496555184),(1728,4169459582458711498769),(1729,74962367014717749728796822),(1730,1135028616763703505),(1731,136354877857850),(1732,65891770254654724016168982),(1733,1117012018358452376),(1734,15234949258),(1736,136355684073591),(1737,8117553796212875042955),(1738,1116971880411979792),(1739,8929151952371149709393),(1740,8855419001674150436878),(1741,21270122686145945190425857843626778671),(1743,1117024656970113136),(1744,1080990362393010288),(1745,1089997567486255182),(1746,9039994594235728462031),(1747,127008090218646),(1748,614091408131747426202332938287),(1749,119860592861262),(1750,1117009269914534038),(1751,127008090169367),(1752,1117009269914927175),(1753,4501550551669362401359),(1757,74961481197161656525832312),(1758,9298248954636101599326),(1759,8855000164164052680734),(1760,65892212976519090115174422),(1761,8670987639219748421766),(1762,8855139796093801996316),(1763,72543592520302671315025980),(1765,4612231017210728382493),(1766,1117021358435156071),(1767,133051108515864),(1768,128653062004760),(1769,9298276039463033069724),(1770,119856432111632),(1771,508933149326360590),(1772,9298212917591000186938),(1773,72544035606963557046861918),(1774,1135035764393869423),(1775,126457662529632),(1776,1135033563760001135),(1778,3947959048583220944927),(1779,680086977596620831),(1780,797195961876471822),(1781,1035941171442835558),(1782,126458467934310),(1784,1058466323049865309),(1785,131949650665584),(1786,133057014095984),(1787,136355683197048),(1788,15704481888),(1789,136354877857888),(1790,119857236893723),(1791,3948017612972643278877),(1792,770200758566076550),(1793,1089939836951339069),(1794,136355750543507),(1795,14698610835),(1796,4464621008332886638617),(1799,62870636558501530330816648),(1801,83569393745953),(1802,1094496219781808306),(1804,1134974732572565537),(1805,986399382491603083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a41dd881315b9 0x351c41587f7099a 0x14a603e8bf115e2 0x314a409cd170c65) (w 0x28cc6384af18b62 0xe14180881297e3 0x2ea44f083f707f2 0x19b2629c5290032)) (q (w 0x1b841fd80d50602 0x31ae1dd8e07078a 0x13dc27c88850ead 0x204c18088eb0ba6) (w 0x314c1dd8e071b52 0x14a46c8801908a6 0x314e1a786509027 0x31c638f84f50e2d))) (q (q (w 0x29aa68bc8910325 0xe0c1fb42298452 0x1e4a535c5291026 0x361c2b087351852) (w 0x29ac1fe85d31a97 0x1b8406a867e9a9b 0x14a44f083c518d6 0x363e6f5878a8cff)) (q (w 0x29ac6a683830cfd 0x1cd233fc5291026 0x19fc2e985610766 0xcf21d9c5291026) (w 0x23c417d835f1616 0x2f843ab84cd12e6 0x641d984f709f2 0x1f433f85291026)))) (q (q (q (w 0x348a33fc58d0767 0x114c1d9807d19d6 0x35cc5c0467f8cfe 0x5bc17e8c09018a) (w 0xfdc1fd85370836 0xe0c33e801908a2 0x19fc29483b30116 0xfdc63589e08767)) (q (w 0x14a41c185290766 0x246c5d443b38cfe 0x1cfc20886908cfb 0x114c47083b28cff) (w 0x13dc00c48138cfa 0x36f44ee87030f26 0x246e2c68c511b22 0x1c1c37080b30225))) (q (q (w 0xecc409891b078a 0x1b6417d8dc29027 0x114c31989bb09ea 0x19fc46e491b8b1a) (w 0x1c4c39d873f0d22 0xa2446c467f8b1a 0x1a546f885a691b3 0x1a7434784f510ee)) (q (w 0x27a464848d991b2 0x1d8246cc58d11b2 0x23643c984f513da 0x2cc0848dbd0cfe) (w 0x19fe22988e11236 0x381c370816d18c5 0x19fc1dd83c50e0e 0xecc33e881311c2))))) (q (q (q (q (w 0x1d6233ecd9108a6 0x19fe6c784ef09ea 0x922383cbe10031 0x1c1c69248139a2e) (w 0x236611582908e0f 0x114c33e8ceb0e0d 0x1fdc656467d80fa 0x328a46ecd270e0f)) (q (w 0x11ac3838d870ac2 0x64228807d11ba 0x1c1e33e87f718a2 0x15846a58d090ecd) (w 0x2c4059853691bb 0x19cc2b08ad09237 0x11041e287c11ba2 0xff420b893901aa))) (q (q (w 0x42c5f083f31ba6 0x14fc0b78019009a 0x1144383891b0706 0x1d82383c3b30cfa) (w 0x34d403987c18b26 0x90c29949dd90ea 0xfcc21489390742 0x12dc26684cf0706)) (q (w 0x5e4026804b0216 0x19f4383807d0766 0xfbc63a49e18a52 0x34fc0d38bbd15be) (w 0x127a1f7c54b1abe 0x246c29983ef1016 0x278405880ab0166 0x19f438383b300fa)))) (q (q (q (w 0x56c32343b38a52 0x267469d43ef82ba 0x2942323c5d30a53 0x13dc323467d86c6) (w 0xecc00c89150ac2 0x158457987128c8f 0xecc00c891509ee 0x1b0c52386ae8e0f)) (q (w 0x245427b87070292 0x2962383c3b30032 0xfec20d830108a2 0x14c676838307ee) (w 0x1f1c2718d45026a 0x85c0668aea933b 0x1c1c4ce89870712 0xecc32387c71a8a))) (q (q (w 0x42c0848986819b 0xecc32387c7019a 0xece4bb8420819b 0xd0a323c393055d) (w 0xd8c61d470786c6 0x1e4460f870e933b 0x3346fb80cd1b22 0x1e9c17f881a93c3)) (q (w 0x79c4068799036a 0x52403381f51802 0x206e362879109ee 0x100c157846b0f4d) (w 0x68c22882f3056e 0x1d433e83410686 0x52440d866506c6 0x68e393876f0d8a)))))) (q (q (q (q (q (w 0xcd240dc27d0855 0x68c67e49e985ce 0x1f43b789fd0e4e 0x18f439e86c50292) (w 0x68e4f080cd0e1e 0x302417e80c51935 0x27840d1870f1256 0x18f439e86c50292)) (q (w 0x2ec2ae41a3819a 0x381429988db1012 0x2a9c05b893f073e 0x85c03e838701ae) (w 0x1c3c67e81a313c2 0x1cf40a4876f0e4e 0x302205dc0cd0d8a 0x278405d855d81ae))) (q (q (w 0xcdc4be40bb8346 0x9543de41a385f6 0x1ffc16384528e1f 0x278600282fb11ca) (w 0x1c3b9838b1295 0x54e003815293db 0x14b423b8b770491 0x152421c4a6b9022)) (q (w 0x2b4602483428873 0xfca566c2171599 0x35c29e4aeb85ee 0xbf449883f88a7b) (w 0x20140b8881095e7 0x265a402c2c31226 0x7dc281491395d6 0x101e203847695d7)))) (q (q (q (w 0x122e2458ba9857a 0x307e4cb830107e5 0x274a61dc2dd080d 0x257a628c83b062a) (w 0x18940e0433b8676 0xab41be899698c7 0x5c40bb8bb098d7 0x222644487a89763)) (q (w 0xc0a054c0a90185 0x13ac3ca4303862a 0x371c3b44c9189ce 0x328e0dd8cb69937) (w 0x32b60138023076d 0x1dc265bc01f1b81 0x1b1c3cd876117da 0x1afc5fc83e69a13))) (q (q (w 0x1e7a68bc6b70d6a 0x1ac2692c5d50bae 0x330435a45418a82 0x7c4b34cc18d6e) (w 0x1d7c2b0875692cf 0x34fe1b789669a4f 0x1ae26a5cb4b1b09 0x35363bb8be90c82)) (q (w 0x1d4a406c80d0d61 0x52439b487d90fa 0x5243974d5f8eee 0x1cb413e8d0a9ae7) (w 0x57432b4d0b8d5a 0x1d8a6c7c7530e5a 0x2fb43604d9d9a9a 0x36d632086b09b53))))) (q (q (q (q (w 0x1afa6b9cd730d6d 0x4dc3584db79abe 0x19a209bc6910ce6 0x7c48446698282) (w 0x17ee2fd872e9213 0x326a6dcc01f0881 0x1c0a64dc72f04fa 0x1d843a8872d10fa)) (q (w 0x342e68587608e07 0x36d413e81491b7d 0x326c6dc8db705d2 0x36a66d4876a9b6b) (w 0x996174826507cd 0x28126dec1491685 0x6ec1044a05803e 0xaa415584209b7f))) (q (q (w 0x12bc55283e29b83 0x7c17481bb119a 0x12be00f8a1887c7 0x174a50cc547145d) (w 0x55c32d4aa598ce 0x14521f7c3ef0cf6 0x108418d8321187e 0x371e1fe8d3e98cf)) (q (w 0x372639684f10e6d 0x37463b484f10ea1 0x1d4a6e9c56b0ebd 0x206c3bb4de39036) (w 0x21cc6e48de309e2 0x29e40f68aca9bc7 0x319a565c82b07fa 0x1b12633c45112ee)))) (q (q (q (w 0x2a9600f86b9154a 0x2a946668c8d1ba5 0x374e00c801f04fa 0x37ae00f83fd1562) (w 0xc6c2108aa11ba5 0x7c41583fd1bd6 0x1afa633c6ad18ce 0x15c44f34dd387c6)) (q (w 0x26fa2b8c01f0882 0x26fe0f6886b0376 0xe4422e8221102d 0x110c22085a70696) (w 0x1084186801f04fa 0x1dbc5a0845112ee 0x1d0c35b87510ae2 0xff413e8c670ec6))) (q (q (w 0x7c356882b0a36 0x1ac45f687368443 0x884397872d08bb 0xf8c435422187fa) (w 0x21f441583fd0d7e 0x357a1f1c27d0442 0xf8c40bc3fd17da 0xb2a1f1c22110fa)) (q (w 0x319e1db80f30042 0x21f41fe83e308b9 0x35cc3b143e38442 0x88611083e308bb) (w 0x8861108de31ba1 0x2be422783210765 0xf8e08885328767 0x374641583fd11cd))))))) (q (q (q (q (q (q (w 0x2b2e13e8d4b1595 0x280a552c6ad1549 0x145c28a849709a2 0x28ac5b889fb1a97) (w 0x20ac1fe86b9154a 0x27ee00f86ad1596 0x10841ca83a107c5 0x20ac61f85150636)) (q (w 0x27ec6e8810704fa 0xf8e13e82210d5a 0x2dc24fdc01f1a81 0xc6c6a54aa59456) (w 0x271c1ca8a2b0842 0x370441589fb154a 0x138c11083b30d5a 0x35463349fb87c6))) (q (q (w 0x15843be8aa584be 0x50450287750cf6 0xf8c09a89fb0292 0x8841d986ad1b82) (w 0x21ae646886a87c7 0x27ee1f186b10e5a 0x2b2e00f882b1375 0x35145658aa50e79)) (q (w 0x1cc439a89fb026a 0xecc3568dc107c6 0x92c5e243e38442 0xc6c37949e793ce) (w 0x15c44f3876e8de7 0x1adc3978d7304fa 0x20ac1fe83e30ec6 0x13d439a43e38d5a)))) (q (q (q (w 0x13d43b349e78e5a 0x377c4f3881b0ea2 0x8841d983e310e2 0xf8e5f687768443) (w 0x36124fdcacf0769 0x2512552cab11542 0x2812565c31b0642 0x31d43794acf9a4e)) (q (w 0x7c4c64bc5862a 0x1cfc0a4886a931b 0x1dc436387610efe 0x7c4c742218442) (w 0x263e69f843a90d7 0x319e39e85610e69 0x139e2738c910eb1 0x139c648cd251991))) (q (q (w 0x20ac6854d4b803e 0x37462b685009b0b 0x1b0436284bf069a 0x36746da881b0d7e) (w 0x352c2738d251b0a 0x37446da4d8587fa 0x1cf439b834d097e 0x361439687310e72)) (q (w 0x139c69283fd1a96 0x326e11083fd1936 0x992660c9671981 0x7c6ed4265897e) (w 0x1dd448a88dc9a97 0x34944158d4b0ac2 0x1cf440d86c491bb 0xecc46e8d4b8efa))))) (q (q (q (q (w 0x324246ecc9b0442 0x88464d83b30f62 0x2b1c3a84c91803e 0x239c57c4ac7803e) (w 0x9f456385610ece 0x1dac692882b07fa 0x158464848e78ede 0x23743b783b30ece)) (q (w 0x139c50248dd9936 0x20ac6ed83b30442 0x1cda563c01f0442 0x9f4396873904ca) (w 0x17ae2f58da884cb 0x1e5439b8dbd0d7d 0x9946ce8d0b0bd6 0x88441583fd0766))) (q (q (w 0x142132cac70b9a 0xff44b545eb80f6 0x2374110882b12be 0x271a46ec2651b82) (w 0x1ac46e0882b1b8e 0x99613288dd04fa 0x9942eb85db0e71 0x1cc5f242658442)) (q (w 0xc6c1918ad691bb 0x1604234852e92d7 0x50e0a18b42958f 0x110a563cac70761) (w 0x324600f876b0bae 0x3242527ccad149d 0x1d8c1a683fd1ae6 0x884132876b0ea2)))) (q (q (q (w 0x258600f896084cb 0x1dfc1d9879b05d2 0x1e843b8882b07fa 0x88613287610442) (w 0x271c1b789670d8d 0x20ac1fe82211b82 0x2812110c2650ee2 0x4ec33442658ac2)) (q (w 0x32460fb80188cd3 0x8843a983bb0e05 0x7c3568cc88e07 0x29e440b8dd29937) (w 0x22640f6882b04fa 0x8841cd84210636 0x1cda40bc3fd0766 0x6440b899b172a))) (q (q (w 0x22640f687030766 0x8841cd84210636 0x205e1d98de3003e 0x1c0c40b8db51b39) (w 0xecc35683bb07fa 0xf8c35c47038442 0xff46b989b887c7 0x1d8c00f872f0776)) (q (w 0x1d42381c2210e06 0x205e33f86ad159e 0x1dd43bc85611211 0x342e2b0878c959f) (w 0x21ac3ca8db30f15 0x21ac3cc4acf959e 0x19fc4158945159e 0x1d8c6b9844090d7)))))) (q (q (q (q (q (w 0x29641b7881710d6 0x7c35683bb08a2 0x9961328774902f 0x1ab4132897b0d15) (w 0x21c2132cd4b003e 0x9944f38ddf1036 0x251447342658776 0xff440b82650e5e)) (q (w 0xc8418d8dc11056 0x1c0c110839b0842 0x1cb4509867684cb 0x1bbe37786be8e07) (w 0x1de240bcd450881 0x29e40f688991922 0x1cc435c867b0282 0xf441cd84210636))) (q (q (w 0x9941e88817003e 0x8841dd83fd0d5a 0xd343b54265803e 0x6d43dd481b8ea2) (w 0x1d8c64686b890d7 0x262c4a287a091cf 0x34241d987930ac2 0x1d8441583fd0f4e)) (q (w 0xc846e0877f0f66 0x994110839b0842 0xf44509868692f7 0xff439f86ad12f6) (w 0x884132877f0776 0x6ec5f54221803e 0x331c34a875904f6 0x1fdc2e942658e5a)))) (q (q (q (w 0xf92509c01f12f7 0x99400c4acf803e 0x237400c4265803e 0x1ad246ec01f1a1e) (w 0xf92648c7511116 0x1e2a1f2c01f17f2 0x323400c478b9b9a 0xafc4ba4cc7803e)) (q (w 0x1d8c56e84409a13 0x2a1433b4add803e 0x34966ff8698950b 0x1ddc34c8be914ed) (w 0x17ec56e4a77803e 0x2b7618d850e8bf7 0x14cc21184690b56 0xec412184390a6e))) (q (q (w 0xdbc1f24d4b876a 0xf961fe87f71a96 0x218421181110871 0x2f8c4d78659137e) (w 0x1adc0aa827b09e2 0x1cbc34b87630ed2 0x4463fb83e50ea2 0x284c46e87c714ed)) (q (w 0x99633f886304ca 0x19fc1328b9d0edd 0x1fdc11083fd0222 0x3462088c01f10c6) (w 0x9ec54a867701aa 0x1cb43af86950d6a 0x3592132c01f0ea6 0x35452543e5803e))))) (q (q (q (q (w 0x1fdc1f1801f07ca 0x1ae21f1c86317f2 0x1f1c39886990276 0x1fdc1f1826491bb) (w 0x358c3b1426591ba 0x44446e82650ea2 0x122c693411187fa 0x7c4318b2b0ba6)) (q (w 0xf8e2458b2a84cb 0x26fe00f886312f5 0x1e2e6878bed0f15 0x9941fe89bf07c6) (w 0x99611087f70222 0xdbc4dfc0d50769 0x19fc4c788729427 0x107c3fb83fd04ca))) (q (q (w 0x9961108111083a 0x300c2b083e30ecd 0x1d443b7876909e2 0x218c3fb822104ca) (w 0x1fdc66042658222 0x7c273897a87c7 0x32446d78b2a8cff 0x7c4b386ee92f7)) (q (w 0x10ec1b7897b0ddf 0x88420f841d0fee 0x1e2c693497b87fa 0x19fe1fe867f12f6) (w 0xff421d836f0ddd 0x351221dc41d083e 0xf8e6a683e31426 0x343c63381491bf5)))) (q (q (q (w 0x19fc43e843b07c6 0x218c3fb822107fa 0x2d0a088c2650222 0x1d443b1876b1ae6) (w 0x4461fe82650222 0x9963a984f10eed 0x1e7a097c01f025d 0x33c07643e39a16)) (q (w 0x59c1db443b8172 0x7460e882bd02cf 0xaba33fc01f0fb5 0x113c190846b03a2) (w 0x2b3a0e8c22115f2 0x377c68146ef8b3e 0x218c3be81d10f17 0x1f6e00f859f0222))) (q (q (w 0x113c190846b0845 0x34fc4c9497b95f2 0x8841fe8af90b56 0x1f6c3b1498f8b3e) (w 0x72e15481ca8fb7 0x358a377cbf90ddd 0xc6c37787511012 0x271c1b783950846)) (q (w 0x8841fe897b0396 0x1d42377c7db0222 0x74426688099ac6 0x74611083fd15f2) (w 0x292e00f8c970031 0x1bac31681ed1239 0x1cbc6b184cd164e 0x2cac525867f0ea2)))))))) (q (q (q (q (q (q (q (w 0x88420f886307fa 0x4443ed86ef03a2 0x13345858166923b 0x2d2606c8b48973b) (w 0x1f40668b9d0edd 0x24746878b2b1692 0x44411086ef03a2 0x74600f87db10c6)) (q (w 0x1a62377c59f12cd 0x1ae22d7c01f0b5e 0x4443be878b131e 0x218c3b1801f0b3e) (w 0x1e2c3e381d08f17 0x80407a81588f8f 0xa3c5de81a70352 0x1bac316828d0242))) (q (q (w 0x133442882af164e 0x48620e841f026a 0x8e437280371721 0x138c6a287d1034a) (w 0x11e426a85ab0a62 0x4d457c844f057a 0x1ec40a48d4082b3 0x319c2e94239803e)) (q (w 0x167c11c801f0b3e 0x2cac0ac87b110c6 0x7443c587c70242 0x1e2c6b982210222) (w 0x34943a9411183a2 0x7463bb87630243 0x2b144b585eb02ed 0x205412f832302c2)))) (q (q (q (w 0x61c115829103aa 0x2b1c1c383950846 0x150c2c088490606 0x8e61108111021e) (w 0x744878be51a2d 0xa440b0801903aa 0x89418d832304be 0x11ac2988423030e)) (q (w 0x21241fe823908a2 0x4440e585431306 0x89646e801f0442 0x232c228823b0a61) (w 0x21241128b2b091e 0x88408885430b02 0x8e62a18a3c844b 0x87411588a30521))) (q (q (w 0x21242a181cb030e 0x179c39c4303872a 0x222c35c43238bc6 0x2f1c64844798ec6) (w 0x11e440480c51116 0x1bbc35c4479818a 0x97c6a245d38ec6 0x125446584790ba6)) (q (w 0x237c1b783031656 0x21241fe82250472 0x88408885430b02 0x896689872c8223) (w 0xff453b88dd0881 0x7c08888630776 0x72c4bd8aca8473 0x1d8c50d86968607))))) (q (q (q (q (w 0x108c18182390e5e 0xe6c1dd83fd10c6 0x11e600f82210222 0x205a2e9c3fd1b39) (w 0x107c1dd83fd0fa6 0x8842e9801f10c6 0x17ea2e9c4790222 0x174a2f5c7630fa6)) (q (w 0x88423c841f0a6a 0x4843bb44798222 0x1ce40aa86a08243 0x7c22082251316) (w 0x297c4e5826e8ba7 0x1dd407e827b06de 0x1cc434c87790b5e 0x349a137c59f0efa))) (q (q (w 0x174c2d7c3e31472 0x167c11c897b04de 0x11e442f83bb07fa 0x8e600f81110442) (w 0x1cbc3b18b210d2d 0x4441dd83fd0472 0x5046464239803e 0x19ec3a980190d72)) (q (w 0x44439887d3003e 0x9be1108239083e 0x350c4c58a850e59 0x7c42f87028ba7) (w 0xff46a484408bf7 0x115a316c01f10be 0x1cdc39c82e91336 0xff42fd80190c5a)))) (q (q (q (w 0x4443e9801f0776 0x88411c841f08f2 0x174c22045fb84de 0x1f4c00f885f0776) (w 0xf5c59c85ae8ba7 0x217c1cd83bb07fa 0x17ec2e987d3003e 0x4441fe859f04de)) (q (w 0x88411c841f08f2 0x217c11c841f0bd6 0x44411083fd08f2 0x14d420f83028473) (w 0xa440ea889884df 0x20a42288853044e 0xc6c1108543030e 0x8e41cd84230642))) (q (q (w 0xd346a144798222 0x110421e82250b5f 0x11e4112c01f0646 0x8e409083d10776) (w 0x2ab2090c3fd0222 0x20c422040fd81fa 0xff41dd8697029e 0x53e1e886790ec6)) (q (w 0x11e600f81110472 0x44411c8121029d 0xf341108b2b003e 0x1a62090c1110472) (w 0x167c13a854301fa 0x259c2e740fd803e 0x2ef4113853306de 0x206424b84b31146)))))) (q (q (q (q (q (w 0x3f4112859f0a86 0x11e407ec3d10776 0x108c18d8321062a 0x4842a1839b030e) (w 0x44411c83fd0442 0x44411c83cd1656 0x178439f41118442 0x1a22090c8570f4e)) (q (w 0x4dc334866b029a 0x243c3d681e6826f 0x88600f87e0829f 0x89625f85d70b45) (w 0x1c5c32884af0e35 0xe6c55883d68473 0xff411c44799b82 0x1ab409a81110b47))) (q (q (w 0x1c6c6aa84408ba7 0xe5470a4441803e 0x174c0af84408bd7 0x1ab409a811107fa) (w 0x168a2e9c425154a 0x11e40af85a38d5a 0x174c1cd84210636 0x11e621281350222)) (q (w 0x4c22e9c01f139d 0x12bc3334131803e 0x4442d145fb8ec2 0x7fc10089c88b47) (w 0x3bc1ce8c1c8c5b 0x95c10a80bf046a 0x19a61ca8938846b 0x8d431686f3055e)))) (q (q (q (w 0x9d406a813101ee 0x1abc69a84410ae2 0x11e42c883fd0e4e 0x1ca42ed80190b46) (w 0x109438d8dc10e26 0x2a9211ac01f0222 0x8d611a8ab10f66 0x1aba212c01f13f5)) (q (w 0x1c4c38d84418292 0x8d6088823508f3 0x1c5c3908d871351 0x48611a81110242) (w 0x8e451f862d0de5 0x108438d86af0292 0xff439487130bb6 0x8d422889770222))) (q (q (w 0x58c1d141218242 0x4440908718846b 0x640fb8d2c8243 0x1ca438987230e36) (w 0x8e600f87170e42 0x8e21d1c01f0885 0x4c2090c1210222 0x1754664423981ee)) (q (w 0x361c63887290e4e 0x7c08881210766 0x1c6c70989da8887 0xe541cd89c68b23) (w 0x176e0a289ae8b47 0x1c0e4e3852712bd 0x163e2c78c9d0efd 0x10845ad83a112bd))))) (q (q (q (q (w 0xeac409478b9b82 0x85452b8a2b000a 0x125c5eb89c90382 0x143c25984b718ea) (w 0xc6c19083150de6 0x110c08885a30842 0x1f1e09083b31b82 0x12e43e8cd350e09)) (q (w 0x640fb8c710e06 0xff450f801f0e46 0x1c5c391834d0e26 0x1e2c1908315003e) (w 0x110c088871b0f8e 0x1ab409083b31b82 0xece5a187228243 0x110e38b89ab0d5d))) (q (q (w 0xeca181c3030765 0xff459c8adb02b2 0x4840888b2b0e2e 0xece039813082b3) (w 0x1df2381c7f30eb5 0xba421244fb89f6 0x1f1e5de8d6a8f17 0x1c6434784430e35)) (q (w 0x332221c1110e42 0x1f6e00f8b490916 0x17843ed83cf0b21 0x164638d87270e26) (w 0x25841e78e131685 0xba438d85910e46 0x1fdc2218b2b0e42 0x4441fe87190e2e)))) (q (q (q (w 0xc0c21145918242 0x72c4bd81550b46 0x164409083fd0e36 0x44434787130e2e) (w 0x1f6e0aa8b428607 0x19c439182550aed 0x2d2468483bb04de 0x564066871f1b0e)) (q (w 0xc0c20f8b2b0e36 0x1c4c2f085910242 0x56600f81110e4e 0x232c228823b10a5) (w 0x2d6c4248581091e 0x150c221841f1656 0x1f42137c12102b2 0x13e437984b703da))) (q (q (w 0x257a181c3150e2e 0x108c2d883031602 0x25ec0aa85a3030e 0xff4347871b0396) (w 0x6408887130a86 0x7c090815904de 0x260451589c88033 0x107c67d8b2b16b6)) (q (w 0x44413780190a86 0x292200cc12102b2 0x48600c89c70b46 0x5663af84f10f31) (w 0x9be3b084f10f35 0x1112099c01f0265 0x7c21e4303803e 0xfa600f83e8887b))))))) (q (q (q (q (q (q (w 0xcca198c01f0661 0x7c4dc4333803e 0x109e00f84268887 0x2b0a222c01f0e11) (w 0x7c5a04577803e 0x178600f8a468b23 0x6122e8c01f0ba1 0x7c5904185803e)) (q (w 0x1c2600f8be48de7 0x30823e8c01f1725 0x7c66647e1803e 0x204e00f89ba9013) (w 0x362240bc01f1399 0x7c4d84857803e 0x228e00f8d6890bf 0x227a066c01f0199))) (q (q (w 0x7c03e489f803e 0x13fe00f84fe80fb 0x2ea48ec01f1b35 0x136c346401f803e) (w 0x2ee5c38c410912 0x1452346c0f90261 0x4ca4b0c4d118ea 0x1c245734967818a)) (q (w 0x25de173833092d7 0x222c5fd497b87e6 0x19c0994981825e 0x1d45ad8804931f) (w 0x26a6497883b06ba 0xcca0a9c02302a5 0xff41d149ab95b2 0x26c60298124935f)))) (q (q (q (w 0x26e61df83c30c25 0xa724ddc5c10605 0xfc16f49cb8b82 0xba419849cd83da) (w 0x276e0328132939f 0xd0a4fdca0d0ff5 0x26ac0994a1b80ea 0x21ec14c49ab8b9a)) (q (w 0x1d7250fc73b0b82 0x2166032807310b2 0x2d8c1bb8317055d 0x3dc062876d0f7e) (w 0x287c09881330866 0x1b0c39281350f7f 0x57c34686a2943f 0x216450f82550d06))) (q (q (w 0x4d46c887a3190e 0x1e7428a86c30e4a 0x287e39d870d03ee 0x133c4d18b5b16f5) (w 0x6d40dd879712ae 0x1e1412582950142 0x7bc0f887250b8e 0x1cec38681f70f3a)) (q (w 0x28636187250f7e 0x35c12c82130491 0x383c02c86351346 0xa560af8a530126) (w 0x97c06a8bb50b09 0x2d6c157829502c2 0xd045a78317146e 0x194039875d0686))))) (q (q (q (q (w 0x125424b84530142 0x145428b8a1f0912 0x1c3436181f70f3a 0x268a14ac1350e76) (w 0x96412f81ad03be 0xed41db83970b0a 0x77e06b888c835b 0x5823dfc1f70e75)) (q (w 0x1fea446c09300b2 0x26c065495780e6 0x4cc0f481310036 0x161c654849c8197) (w 0xadc15783970732 0x19c03986630eba 0xa9c22f830d0196 0x187c31085f30aca))) (q (q (w 0x3541e383b5076e 0x1d343c280db04be 0x1cec0a483bb0b9a 0x159c27e877b0d86) (w 0x159606c86f88197 0x30f42f9c0c7025d 0xabc18686090bd2 0xadc392895f072e)) (q (w 0x1e141da8447076e 0x1cec0a486ed0e9a 0x1bc03286830ef6 0x1b0c039875d00da) (w 0x187e45687a48bd3 0x6d40f28463173e 0x14c17e835300a2 0x1a8c3b686090c1e)))) (q (q (q (w 0x217c4458c3d1422 0x1734376874d0f0a 0x19c331806f00ca 0x4bc07b80730eba) (w 0x1dec39d8149018a 0x17a406b86350e4a 0x1594341856709fa 0x17a636180730eba)) (q (w 0x17a409980dd0539 0x5241dd80cb0d06 0x1dec36185c10e76 0x1a0c50b875c8197) (w 0x1e8c48e83c5069a 0x171c2e680cb1b22 0x1dec2e0873b0776 0x52420787a28197))) (q (q (w 0x37636185c10e76 0x324c153440f8ef6 0xed424a8621072e 0x35440f83c70b0a) (w 0x159c1dd80db04be 0x161424a8aba81b7 0x5241868aef0b12 0xed43bd85c10e76)) (q (w 0xcce0398332878f 0x1e942a881c31345 0x94454e85850be2 0xa7414d824b049a) (w 0x17a62e086ed0f0a 0x2d62c280b50491 0x5241e385e90c25 0x2ad43bd86c30e76)))))) (q (q (q (q (q (w 0x103c06d86830776 0x1e143a680cb0f3a 0xabc2a989a2878f 0xd0470782f303fe) (w 0x194039875d06c6 0x52409985e98d86 0x2ad43bd86c30e76 0x18862c484950b0a)) (q (w 0x2edc31087e10cc5 0x35c31a823f0b12 0x1cec1e380c501b2 0x103c06d83bb0d86) (w 0x1e143a680cb0f3a 0x36e06b86348197 0x36a1e3cb970d45 0x232c24e40db81b2))) (q (q (w 0x188661f87a4881f 0xe3418183c30195 0xd743ce82af0f7e 0x217e1a383028df3) (w 0x1dec456c1490d85 0x65c0f24a118e76 0xd8c1b086f8832f 0x28443bd85c1068e)) (q (w 0x1cc3ae80d50d06 0x32a37cc6c30e1a 0x1c343bd83c3077e 0x130c23084aa8197) (w 0x171c2e685c1036e 0x30bc30f876c836f 0x1bb43a687850202 0x934652446181ee)))) (q (q (q (w 0x1bb43c284610fe6 0x1d7403780db0e76 0x32c2e08db900e6 0x354341870d0f7e) (w 0x4bc508877b0d86 0x32c4dd8355036e 0x2844062877b0f7e 0x29443cb80d50d06)) (q (w 0x1cc3ae80db0df2 0x29ca0dbc6c30e1a 0x287401c83ad0bd2 0x1e744ce8ca10686) (w 0x36c3c78d91036e 0x1d7403280d501b2 0x1be4361870d00e6 0x1b0c38686f910b2))) (q (q (w 0x1b0c50880c50266 0x36c4c7866281b7 0x1c340628a110d86 0x2edc1e981ac81b7) (w 0xadc04b8317055e 0xd0c14a8c070a2a 0x36445a78ca10682 0xd8c0f680db088e)) (q (w 0x1cec38681f50cc6 0x6de1c289b6835b 0x15aa14ac9bb0ef5 0xac05a44619862) (w 0x28605085148957 0x12540f689a708a6 0x1d7403984c3892e 0x17a60f685170e1a))))) (q (q (q (q (w 0xe344d1861119ad 0x136c26c82af091a 0x1e9428a8c870a2e 0x17a46c887a317e2) (w 0x1bb43a687851b72 0xd1c386873b0b82 0x1d741a4834b1b2e 0xe360f6877b052a)) (q (w 0x268c5ad89c1055d 0x125c24a84db09b2 0x102c5ca828a8bd3 0x87c2d0877b0be2) (w 0x1cec2e0829d0536 0x1e143a686ed0e1a 0x1e8c1e98ca6843f 0x94412989a30d06))) (q (q (w 0x79a129c73b032a 0xa6c129821f038a 0x1cec2e685c1053a 0x13643cb870d00e6) (w 0xa0e2c4cd09b6 0x79c04d801b007a 0x1cc21a813103d2 0x7143d28c310007)) (q (w 0x1734376874d0f0a 0xa543ae834b0e1a 0x1c9200dc38d0ef6 0x1e9439d803d94f2) (w 0x170414d82750b72 0xe3400d83fd0e76 0x6e3bd85c11b72 0x26e3bd85c11b71)))) (q (q (q (w 0x133426c84551845 0xe743928a790f4a 0x92c4148c4119b2 0x71639d85c1053a) (w 0x1db420185b90f49 0x1a0c3e9831705de 0x20ec1618255076e 0x36c3bd81c50f46)) (q (w 0xff400d8295068e 0x9d414e86c30136 0x7162e0873b0536 0x17a426c8b5b0b11) (w 0x1e9210fcd910b72 0x9d40e2821f007a 0x170414e829b0496 0xf604d83fd0e76))) (q (q (w 0xd04173861d07d1 0x41c032806f00da 0x7161ff87fd1116 0x129422a8a271345) (w 0x20a424484cd09b6 0x1e946348d7e843f 0x1dec0db876d0806 0x145a129c63501b6)) (q (w 0x1dc1298d910986 0x6b4331806500ea 0x26c01e81ed03ea 0x1cec14a83470036) (w 0x28200dc6c30e1a 0x7b40d680650672 0x2d412f86830196 0x114c6c88ab50326))))))))) (q (q (q (q (q (q (q (q (w 0xedc1da82b70586 0x6c1dd80db0aca 0x26e4468096807b 0x32b416584950a2d) (w 0x97c4d18a530136 0xed401580b504b2 0x364455a80db076e 0x1c340fa866303da)) (q (w 0x6c1dd803d0e76 0xedc25583b48143 0x32c341825f035b 0x36c6c88ab50142) (w 0x2d5a050c01b0776 0x1dec1da80dd043e 0x1e2a06ec3bb01b6 0x1e5c1bb876d0806))) (q (q (w 0x171c26e84d1055e 0x87e06d83b50ef6 0x86c2f88e0308c1 0x1bb43a687851346) (w 0x145210dc73b0ef6 0xaf401e875d043e 0x36c06e81ed076e 0x87e00d80a10776)) (q (w 0x634246825b0365 0xddc646876c8367 0x145426c82af0e4a 0x1d74361821b0f4a) (w 0xf040f781f1007a 0x36c1db82bd076a 0xf1434181b30776 0x198c3bd89a70f46)))) (q (q (q (w 0x7b439d870d03ea 0x86e050801b01ba 0x86c10f8caf0f49 0x6c05080dd03da) (w 0x1cc1dd89aa8143 0xd1c06ec6c30e1a 0x28400d803d0eba 0xf62a78a2e8037)) (q (w 0x28641481d9134d 0xc0a10dc4d1170d 0x17342e0821f923a 0x65407442538b8e) (w 0x154425e89a30a06 0x170437685b70b72 0x117c38687bf0b9a 0x245c28140e98f46))) (q (q (w 0x6ec2f781e50332 0x1e140748ac10f2e 0x1efc2e685c10dda 0xd54392845f0e1a) (w 0x6c3ce877b052a 0x9dc13c887b04ea 0x1cec392827d0f4a 0x65c2f740e987fa)) (q (w 0x17040748db8832b 0x1cec2e08a0d0ef6 0x3a6386801b0f3a 0x1f4c34182551395) (w 0xb0c6d384551266 0xd1c1a6875d0052 0x170407485670606 0x1efc06d873b0ef6))))) (q (q (q (q (w 0x3a6386801b0f3a 0x1e743bd834d01b9 0x1d7206ec0e90036 0x3a41dd80dd1b4e) (w 0x69420740dd81b6 0x3a61da8589016a 0x3a412f80cb0d05 0x1e743df80db0776)) (q (w 0x3746c8870d0036 0x1cec2fe80e88197 0x6c3ce80db0e1a 0x1e5a0cbc0dd1b22) (w 0x1efc2e689331006 0x1c94386801b0f3a 0xea4460806510be 0x2d6c065877b0b82))) (q (q (w 0x30120ccc0dd1b22 0x1fa41ae831d0966 0x1c3400d879d0f7e 0x36441e48b5b08a6) (w 0x1e5a0d2c72501ba 0x7145ca876d0fc6 0x1efc6dc83fd0b8e 0x1cec386801b0f3a)) (q (w 0x32c2e0874d0dda 0x66436187250ef6 0x1902065c197034a 0xb9c177876d038a) (w 0x69406580650682 0x1bb43a687250d86 0x1c3439d877b0b8e 0x3746c8819716b6)))) (q (q (q (w 0xf4412f80e88197 0x65c1dd830281bb 0x1e74065875d069a 0x22b43bd85c10036) (w 0x300a00dc77b0e76 0x13e460140cb89da 0x226044812c81d3 0x33fa0cbc4eb1805)) (q (w 0x38c04c419980ea 0x32a0d2c05b024a 0x2cd46a341c58bca 0xa2e4f483f284b7) (w 0xc0a14ac0730669 0x2a521c6c34d0bca 0x32ac60143c184ea 0xb6c16a897c8817))) (q (q (w 0x12ae2768d8088c3 0xfa2261c83f0e7d 0xd1c0c244dd85ce 0x17be63d85848bd3) (w 0x76e0ea81db0131 0xfa22fec3b30ff5 0x18bc265461185d2 0x18761a38af68997)) (q (w 0x187e50485e717ed 0x196c3bb8c010d71 0x1cdc60086b08c5f 0x18d631785e70ca6) (w 0x23bc3fd81ed105a 0x114c60c861f039a 0x162466c8585092e 0x187a320c6ad1092)))))) (q (q (q (q (q (w 0x125426d85811832 0x187a341c6ad1736 0x1a0c15784d918f6 0x218c32086ad034e) (w 0x1364287857b1566 0x1ab40d38683055e 0x1906431864111b6 0x145c28a849518bd)) (q (w 0x1ab443188db0c82 0x1de42f287308c83 0x190632083238646 0xe54341c23f0769) (w 0x1ab4431854f0b0a 0x8ac30f84db0b66 0x218c2a785851306 0x1bb635686410646))) (q (q (w 0x218c2a783950b6d 0x161437686830d5a 0x1ab432088630a9e 0x16d457182028c83) (w 0x14542878579092e 0xc8c1e486ad11b6 0x1ab45ad84d90c82 0x190643186410646)) (q (w 0x1a0e3ba85e70e69 0x1bb63bb85e70e6d 0x187a327c4970c9d 0x1be63568ae30456) (w 0x148e5cd84950a45 0x16e44888ae30c3d 0x148c41f474d8d5a 0x1e1632785888a47)))) (q (q (q (w 0x162e60c82610b15 0x1e2e3bd85e70e75 0x1be6431864f0df1 0x1d32256c4ad0ff5) (w 0xc8c65086ad170a 0x1be42c288630c82 0x136c30f8c190b6e 0x218c1918ca10e9a)) (q (w 0xc8a37cc6ad0c82 0x17ba3c7c64106c6 0x14540ff861f1832 0xc8c650878f0d5a) (w 0x187a2f7c8630c82 0x17bc26d85ab12a6 0x32843c786f90d5a 0x17be43186410646))) (q (q (w 0x1fac0328b951059 0x133415786ed05aa 0xe6c0f686ad09b2 0x1be42f788990ff6) (w 0x9223d1c3230f1e 0x89c19e83ad0056 0x20a463d85b51462 0x187c60c87a31736)) (q (w 0x32842f7839b1556 0x190435688630646 0x1d4a015c78f0df2 0x17be015872d0bce) (w 0x112c2e185c108c9 0xdcc107852488cb 0x132a107c5c10b7e 0x83c4d681bd0372))))) (q (q (q (q (w 0x119c2d085c30b7e 0x1704232829f0566 0xc8c27e86ad0b86 0x11ec254844b0bde) (w 0x2d6c18684d90a1e 0x1ab42e185bf0896 0x17bc17488630646 0x2d6c0888b4c8373)) (q (w 0x20c40dc878b0a86 0xc8c431802b0d5a 0x20fc24c866e8223 0x1ab43768111079a) (w 0x1a0c19188630056 0x20c407e84528223 0xc5441f85b50966 0x12642bc83fd083e))) (q (q (w 0x2c8c29a84cd1032 0x218c01586ad0222 0x20a207ec82d0646 0x218c35680fd170a) (w 0x179c32d40fd8646 0x17bc015806b1976 0x29d425b863480d7 0xac03186ad1592)) (q (w 0x7b441682190016 0x1ecc28589f7149a 0xb6c43183230d5a 0x259c124411181fa) (w 0x138c30f819f0373 0x16cc0ea857d104a 0x1ecc28589f71592 0x3f416d83230d5a)))) (q (q (q (w 0x1bb2088c8630222 0x7fc30f419f939e 0x27dc0888201037b 0xc8c43186ad0a16) (w 0x20c2088c0fd0f66 0xd1c2f785c3139e 0x1ab41b285350dda 0x14d44cb80fd0646)) (q (w 0x1ab444383650726 0x3f43d983230056 0xdbc29c8abe841f 0x10fc1f985b30dda) (w 0xc7403185c10b7e 0x2d2c483878b06d6 0x218c35683230056 0x15e457a819e8567))) (q (q (w 0x114c15988310b66 0x241c18e8b870d06 0x4441078b4b06d6 0x218c01586ad0b86) (w 0x1ecc1a385ef0646 0x221a088c0fd05b6 0x218c19180fd0792 0x1ae3fd811100d6)) (q (w 0x160207ec0690661 0x67e517811191be 0x114c34182b30a31 0x2de42dc8c9503aa) (w 0x1ac42e82a9082e 0x2092107c6ad10c6 0x18dc157437392ae 0x1ac19184170826))))))) (q (q (q (q (q (q (w 0x1442225c6ad10c6 0x11964318323092a 0xb4c5e5806b16dd 0x105c20982af0896) (w 0xaba225c6ad10c6 0x187c2a784db041e 0x2ad435684a50b02 0x83e191806b10c6)) (q (w 0x1d32233c4cd18f9 0x187c0ea88610566 0x114c26c85b91222 0x1a0c1bb89e5055e) (w 0xac107848911be 0xc8c0358ab50896 0x1192015c6ad10c6 0x187c26d85b903aa))) (q (q (w 0x2ad40158495094a 0x1ab4431832300d6 0x136c505402b8896 0x35140a08730841f) (w 0x112e41288270567 0x21740d089f108a9 0x2ad41914465892e 0x145a24cc86300d6)) (q (w 0x12541b3858b037a 0xc8c03586ad1656 0x2374271849910c6 0x329c30f41bd8896) (w 0x237422581bd041e 0x218c191806b0d5a 0x10cc416406b8932 0x20c4412806b06e6)))) (q (q (q (w 0x1bfa015c5ef0056 0x2aac32b8d8f0f7a 0xf4015872d17be 0x92c517855108ca) (w 0x1364611406b99b2 0x236c0508829177a 0xf4232855100d6 0xac601406b945e)) (q (w 0x1654191c563037b 0x268c5fe8a7106e7 0x3c006800917b6 0x160426d864f0aa2) (w 0x217440c850f0b12 0x11962b18c028897 0x29c442989a30b2a 0x243728bdb17fa))) (q (q (w 0x13345de800f001a 0x112c24b802b09b6 0x214c1b989a28933 0x29c431f8bbd0dca) (w 0x245ee8bfd11de 0x125c5de800f001a 0x20f420543738896 0x36c2b1884a8817)) (q (w 0x24c410c82490816 0xbcc1938b2b09c6 0xac2a7857b055e 0x4c206dcbe11632) (w 0x4fc14e440b80ce 0x16142de824b04be 0x7fc0f6802b01b6 0x23bc3fd89e303ae))))) (q (q (q (q (w 0x14540e68b1908a6 0x12641b98ae302ee 0x119206dc44b092a 0x36c39a873b0ad2) (w 0x23bc01587fb17c2 0x7345718b1908a6 0x36e24c851506e6 0x153c157831515fd)) (q (w 0x2c24a85b50b72 0x2b8c22581ff01b6 0x36e24c851506e6 0x285456f85230611) (w 0x2c6422988ef000a 0x36c28a81cd15c6 0x16da06dc49906e6 0x356406d413f907e))) (q (q (w 0x5de5cd8afc81b7 0x1cc206dc06b01b5 0xa64271802b0746 0xd1c13a84e30056) (w 0x32fa184c0db06c6 0x339446d4373851e 0xc2606d83090496 0x112e1af84db1591)) (q (w 0xac22583a317ed 0xc241b184e3068e 0x2d7c46d430981b6 0x1c62184c0db0612) (w 0xc22225ccb71302 0x136c2d943099ab2 0xac1b983fd17ea 0x92c271898304ea)))) (q (q (q (w 0x14240bb43738456 0x16141b1835b06e6 0xc241fe8c610b6e 0x133456440db81b6) (w 0x12cc189885082ef 0x53446988b28613 0x97c2de86770d2a 0x16042c284950496)) (q (w 0x2ad46ac8bdf09b6 0xdce64b86fe829b 0x1c5c232c5991805 0x150c1b9875d1b46) (w 0xac035872d029a 0xfac25c406b81b6 0x36ac26a8815132a 0x14bc12c81af17be))) (q (q (w 0x536424885d0a86 0x2f3a0d7cd2919ce 0xa5c58c43738b92 0x1cb401581f706e6) (w 0x1bfc23d824b08a6 0x6bc229884910ba 0x5320d7c06b0eb6 0x6bc6948ce7089e)) (q (w 0x6be2eb8760829b 0x208a14bc3fd0885 0x4c2018c03101a2 0x8c076437380ca) (w 0xba427885d287d7 0x16c1b280988933 0x12e605c812486cb 0x2eba265c02b1b71)))))) (q (q (q (q (q (w 0x11a42c045098456 0x5f40bf82048a33 0x14961dd85d08a47 0x25a22b4c3590745) (w 0xbbc574457d89da 0x162e3f683410686 0x300a270c17f09c1 0xc5419e459589e6)) (q (w 0x170601583028b6b 0x1b022e1cb950f29 0x1c2c1fb45d18262 0xba407e45d787e6) (w 0x1e543ad891f09ce 0x36431c45ef8cc2 0x41c391461f81ae 0x136c44946358ed6))) (q (q (w 0x14d4035463782f6 0x193e16d836c8c83 0x2212337c5630035 0x1534691468385fa) (w 0x3a43fd46ad9a8e 0x16e40e784b481d3 0x106c1e3877a8ddb 0x1fea1e3c7251a8e)) (q (w 0x32e015801b0196 0x25122cac02b0b29 0x2c2c3208ceb08d2 0x1e5c26686c91032) (w 0xd8c19483430b2a 0x1e743fd88090f4a 0x284436187250196 0x1b0c5088c2d0036)))) (q (q (q (w 0x206431046f98e4a 0x25f42298469180e 0xd8c3928a111ace 0x16543cb4621933a) (w 0x1fec37c876d0c42 0x1be6065879d0036 0x1e5c2cac5950ff5 0x114c67546ff8036)) (q (w 0x2cac1af8b9b1232 0x1a8c13a84cd0b72 0x298436f829b0f4a 0x1c9450887fb03ea) (w 0x1be433186ff0056 0xc22065c0cb0f3a 0x13345c3845308ce 0x3a2233cc690dd6))) (q (q (w 0x32c3ae802b0036 0x2c5c47d401b8e76 0x32e1af88db107e 0x32c3568a150f91) (w 0xbec25b873b0c42 0x163469184cd1a8e 0x17240f340e98036 0x1884133829a8c43)) (q (w 0x1c34133c5bf00e6 0x1c943618a110c43 0x31a40f680e90eba 0x1cec00d8d230b1a) (w 0x25ec039870c8cc7 0x20fc47d8b0f072e 0x1d7426684670dd6 0x7b43104467868e))))) (q (q (q (q (w 0x6c0a587251422 0x119c074875d0e76 0x52c3928d3d0b92 0x3a400d8d231a8e) (w 0x240c25940e98cc6 0x99e0fb826688cf 0x1c94310c75d0e1a 0x1cec00d814b1422)) (q (w 0x31b2331c0e90f3a 0x31bc33146a385f6 0x198e00d8d231a8e 0x5c41a389030c89) (w 0x4c403289e10a9a 0xf1c1fc8a8d01ee 0x284417d870d03ee 0x1c9469e85c90b7e))) (q (q (w 0x6c6918d470296 0x198c074879d0e76 0x1cec074879d0c42 0x1c9400d8a110296) (w 0x3a618985128037 0x3c21e3c0ab108d 0x57c5b940f18066 0x31a40d588188a27)) (q (w 0x373c6aa859a8357 0x188647c87fa8b37 0x16fc3f18a010e2d 0x7b46a3841b0b92) (w 0x348c2668723097a 0x1ab620d88068cc7 0xe741fb8a0f1065 0x351c20d8597072e)))) (q (q (q (w 0x106c69186ad0b6e 0x1ab600d85991a8e 0x1b0e6a38377118d 0xda463c802f0131) (w 0x133415686630c9a 0xfc469c87171a46 0x20cc07b8d2305f6 0x351c361814b0b2e)) (q (w 0x198c1bb83f28cc7 0x106c36181170236 0x16ca08dcd0d1a8e 0x3d46e74663872e) (w 0x3d64cc824b04aa 0x14d4361c9270e45 0x193463c802f01ea 0x351c3f18717055a))) (q (q (w 0x283a017c1491a46 0x34e46fb802f0776 0x46408b814b0cc6 0x9d42cb80f71066) (w 0x46c57e8d0d0e26 0xbe1568d470836 0x46c0178663118d 0x16643568d470836)) (q (w 0x70425b402f8036 0xbc15784d305ea 0x351c69186ad051e 0x7041f884b6805f) (w 0x351c15f80d90772 0xecc38b40f59a46 0x20ca1d9c7fb0237 0xbc560859701ea)))))))) (q (q (q (q (q (q (w 0x16646a3841b1a46 0x98c40f40f58036 0x1b0c69c43f18936 0x50458883bb1646) (w 0x2c3c24d83f11b9e 0xfc615585991a46 0x198e1548d090d9d 0x343438983f1005d)) (q (w 0x3d41fc82fb0e2e 0x16646a38d230836 0x166a07ac14b0036 0x4ac093806102be) (w 0x166a030cdf70b8e 0x16e21f8cdf70b8e 0x3d66a3841b01ea 0x2a0c63c80c501d5))) (q (q (w 0xb6c50a40eb8c9a 0x31438b80f105f6 0x348c6a38a8301d6 0x18407b88330066) (w 0xaa40a585970292 0x106c5608d390e26 0x6c2cc8d231a8e 0x8bc07a85ad0a72)) (q (w 0xbc15585590466 0x18617d87b48067 0x6c2cc83f10e25 0xce69c80330a72) (w 0x106c5608b110c91 0x126c1e68d231a8e 0x106c56085510c92 0x348c01780331a8e)))) (q (q (q (w 0xcc6128d468067 0x3c61548d0881d7 0x20cc08c81170061 0x198a018cd0d0b2e) (w 0x3ac01888c7070a 0x6c2cc802f1a8e 0x5042df829a805f 0xc40fb87fa8063)) (q (w 0x133439182750e26 0x6c2cc8d2301ea 0x106c2db802f1b9e 0xbe0a580331a8e) (w 0x5da018c3db0661 0x1f0a019cc690dd6 0x236c03d40eb83da 0x234044407b910e))) (q (q (w 0x153c4a785888113 0xeec493408d8b06 0xfe446783fa81eb 0xf6e3d98898822f) (w 0x1ae21f8cd471805 0xace6a2867b0566 0x6f22cbc1f71259 0xe5c1c5459b89da)) (q (w 0x1e840fb873e8b5b 0x220c2d685848cc7 0x1ab652a86b88cf7 0x1b0e3ad8a0d0e59) (w 0xd4648f83510ef1 0x1be609a808f09c5 0x204449782ff08a9 0x1c2e2af8c028dff))))) (q (q (q (q (w 0x1dda110c5610441 0x276438c470d939e 0x1d8a392c7230e52 0x18bc38d474d8b3e) (w 0x22840e8871a8ebb 0x1db614a87fa83a3 0x1dee23d8aeb0ff5 0x1e2e12c85471881)) (q (w 0x1e3e1a283130685 0x15ca0d7c1af0eb5 0xde43cbc8db15a2 0x2d723cec2c314fe) (w 0x1d7a3d1c2c3070e 0x263c32947a59c12 0xaac2a7813e8f7b 0xaac1bb89a48f7f))) (q (q (w 0x201e4ae87fa8f87 0x208e1948b5b01b5 0x2096389859d0e6d 0x14fc1c1846f08a1) (w 0x150c2ba8d2a88df 0x16fc1c185330a72 0x1fdc0458d230b8e 0x20fc48945758496)) (q (w 0x11440b882c3057a 0xe0c5538bc10f52 0x1fdc0458d230a7e 0x209e247883e8f53) (w 0x15d62ba83bb0f51 0x1ea62a4837d0a65 0x34c2416ca1b10d1 0x20c60f581e903ee)))) (q (q (q (w 0x1c6a41ec8c711b9 0x20946af81490b3a 0x19442ce865e908f 0x19c0398d290b16) (w 0x212e22887f700ca 0x348c3fb824708dd 0x2e04423884b0372 0x1fec3fb808b0f52)) (q (w 0x1fda0dcc5751a46 0x6e669181b90a7e 0x1fba237c5430a5d 0x1c29e452f882e) (w 0xcce27c83328a7b 0x15a20d9c2010365 0x13e414a45698bc6 0x3362ef80cc852b))) (q (q (w 0x307a2bac86d1225 0x17642d345df90da 0x168e15585a28bb3 0x27ea2f1c0051059) (w 0x57c0d245e58bca 0x13fe2f384fe834b 0xa3d4ca6b136d 0x179c2b8400389f2)) (q (w 0x6be0d786c28ae3 0x33214dc02b0535 0x177411040cd8ace 0x2ee0bf80ba8443) (w 0x3202241c5d50905 0x13b466145d584b2 0x179e16187a88bbb 0x1c5206ec0d501b9)))))) (q (q (q (q (q (w 0x2c62361c7490b3a 0xd0a3d4c5b70642 0x3dc1b947ef93b6 0x211e3f68b4e905b) (w 0xcb63da832d0681 0x1c6a425c5270761 0x30ca42cc77f1896 0x164c38d485f831a)) (q (w 0x2fa407e48638efe 0x20cc34740fd8652 0xf641fe841107f2 0x1ae407e865a90d3) (w 0xcda07ec7770ea6 0x14ca442c0450092 0x384c38d488d8476 0x1454690850e9127))) (q (q (w 0xc2647f84cf0612 0x44c087803f0259 0x226668a8126821f 0x2036357880d0d8d) (w 0x1ad43a881070e2d 0x18460838610915b 0x1dac459cc8d0e45 0x1c8c3fe8738919f)) (q (w 0x44a469c7790ed6 0x210c3b848df808a 0x4d409488dc9087 0x13ee27d873c9207) (w 0x1d4a489c30915c1 0x2932386c7630e1a 0x1a2a48bcc5503ba 0x24662b387191aaa)))) (q (q (q (w 0x1ac436081fd0c95 0x1f4c21d41fd901a 0x228e06288a2901b 0x19da48ecc1b0d71) (w 0x1d823d2c75b0f4a 0x1cc3ad491f8806 0xeec345494f8d82 0x257606780b692a7)) (q (w 0x21dc34782890e51 0x21de13e85708513 0x1d42087c10f024d 0x12f4218491f923e) (w 0x25ee0fa865892d3 0x26060af805b0251 0x2084159868b0e7d 0xe1c55382170776))) (q (q (w 0x12ea4c7c72f0e62 0x386a0e9c4b303a6 0xbc148499585fa 0x16e4488804b039e) (w 0x134c20b8973096e 0x16346918d4705ea 0x1c8c4498926882f 0x105c29a83d31a72)) (q (w 0x16641dd858d1a46 0x96c01749998036 0x16346918d470836 0x96e1de84b6805f) (w 0x186c2308417055d 0x348c6a3899919ce 0x339c4a18df4877b 0x34e416e82d712fa))))) (q (q (q (q (w 0x11ec09f8b83097a 0x7242c0822b18f6 0x15441de8d231a8e 0x23642c2413f8b1a) (w 0x2bf42a787bf09aa 0x16346918d47055e 0x7260178417077a 0x16346918a870c91)) (q (w 0x50c0a5494388a6 0x37d42078c171b9e 0xff469181bf19ce 0x13544a181cf0b72) (w 0xb5c24d897d0c92 0x34e40e4848f05ba 0x4fc2c68d231a8e 0x1a3c3ed87128287))) (q (q (w 0x1cec43d8a0c8393 0x16640e4449b9422 0xff401785bf0936 0x339c6fa81c99a72) (w 0x13540e785b90ff6 0x1634691813f0c92 0x162411e8476839f 0x73c6b384530572)) (q (w 0x2bf40a183bd037e 0x348c09f864909aa 0x73e6a384170b1a 0x11de38985990e75) (w 0x16fc0e48c150b71 0x37d43fd84770b1a 0x73c25b82fb19ce 0x163409f864909aa)))) (q (q (w 0x16241258d471a46 0x2c420e4c143077a 0x50e0e48143077a 0x34144a489af0b71) (w 0x2c7c1a388871a72 0x11dc57e82ab11ea 0xbc09f8143099a 0x351c691858d082e)) (w 0x13f8b7e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648864107700828045351),(1,1012658830855564870146263875615),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,88860106484765013867577384),(12,133605495619790),(13,1982578),(14,515043509127709532471063355532),(15,9150620973145621790817),(20,9150675063626660593871),(21,129),(23,16241631355),(24,37178527655730861717446670),(25,1139543212648005808),(30,9335174030110903435477),(46,1139523417747366029),(47,9334975834338937225364),(48,1058466322848489614),(49,941365585442832528),(53,1139547611097399374),(56,1121529913650503881),(61,132505379938447),(62,9150666050923337351265),(66,71334740848004539675189385),(68,66498631664601462463430801),(69,16913350779),(70,9335174025161289031864),(77,62870636653080970997645448),(80,1121528813870252205),(81,9298280541962477576307),(82,8117414157133615882380),(84,954879131560116373),(90,9187451442237694853270),(93,75264561580636857687212205),(94,73751411801025943633633427),(101,9335137998014544224463),(102,126452830773345),(109,9335174030109896728654),(110,136905305669785),(115,1135044011537080521),(116,7564079388915934544008),(117,9335137998015349202993),(120,13490135175),(122,977343248056573984),(126,70730204155692639543099472),(128,122407096840658888262115334),(130,436899197540114461),(135,66498963705985443386523794),(136,9187577553474769535182),(139,9298145413631751454874),(141,7600319792987393744922),(144,8486497689285307252936),(151,17594266632214),(152,17594266632206),(153,17594266599438),(155,10470228001),(156,10470162465),(159,16712089723),(165,16241352734),(166,9335174016365329604686),(167,8855364976076042657834),(168,1139543210903052318),(169,133055537864839),(172,1117021364273741935),(178,2089335797133173826439968242941962),(179,7969885202600484405279),(180,1094495120471482569),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,9335137998013873062076),(188,74962367019223544285446278),(192,562985691509096496),(194,544988887132012576),(195,9335151499467107565724),(196,73148498570856949995421830),(201,126455112851590),(202,18278953995427402691493735433433858082),(203,576527830432489551),(204,62871780292669494613074056),(205,1139539913509396685),(206,9335137988668561154249),(207,9187577559522083487950),(208,1121523315976634537),(209,8670956116774760267930),(210,4462667441652123926058495919726737),(213,1139543212648169641),(214,9187514495381257126038),(215,76171182000661426809987104),(217,1085494515131949201),(219,1040451924338589843),(220,15704932475),(222,8188248174),(224,11544125578),(226,549504033309073455),(227,60482389129095748591603422651593867307),(229,121510666248348),(232,9298212975323011842144),(233,1058470170803470504),(237,7674696810111240904840),(239,14497259667),(240,36874451373274354178801679),(253,9187523510829668040902),(254,9298239956231529955358),(259,16107577488),(260,355820107844632593),(262,9187523510829668040905),(263,1139543211641249949),(264,1378164161628233746),(268,133052988022930),(269,9187564045425672847533),(270,121510196502728),(271,21270122686145945190439363693699784736),(272,67078330392679),(273,1427417854162581457445396562946634865632149570),(274,4612235521361185693788),(276,139102986346675),(282,465519862226156918735029534860),(284,85214298890254),(295,4464648029931456340016),(297,299617459219596615550576746528),(301,1062978718233239690),(306,128656685785184),(307,304567404733485990960005644319),(310,72845455256526777952116878),(311,1135035762783256687),(313,3948013091778883608607),(324,138548934615101),(325,544759813722319172255359426574),(330,355825057190502431),(331,995348849868939296),(333,35738154827808),(339,14794739153262386675778),(345,1245217),(346,76171514199765411257778348),(349,1085481323139809415),(352,1121524415823773900),(358,1094495119531548811),(367,435805674616520401644369838214),(370,98416425255046),(373,8892375600151817486536),(374,12175328519691929477130),(385,576514084523606048),(386,119860391796882),(388,72846451619429427644571828),(401,67077927714919),(402,9298244509318241714317),(405,136904701657289),(406,1067469673812541582),(407,9335174031760506552529),(408,495439944778072078),(409,360331405596942367),(410,4058639521273291726862),(411,986403230916870298),(413,623997044361407791259945992392),(424,131955220938833),(434,72845344589573134576918664),(441,78617229123610),(442,136905574113449),(445,1121530462130725015),(454,4169401058206027358240),(465,576514084792041504),(473,927773411223265306),(480,851246856536596505),(483,120960977133715),(489,136903761952921),(493,132505983983792),(497,1117024664419229808),(498,614090802635468669987398058016),(499,481935743771074586),(500,549489187821797402),(501,65287897906425678936473735),(503,83572547919905),(504,1089990965181988974),(512,127008761307271),(515,127558852739270),(517,211686776753045521),(519,1080992019109970070),(523,16242024571),(530,7969669046863015927882),(531,508960090112655377),(533,73446855664506345412321311),(534,544988886527975456),(535,3579078210303484485654),(536,4169450602749730758703),(537,409860003831472142),(538,355810211233259542),(539,70730204160228680669446282),(540,139104530112690),(541,7969714102104837218440),(542,576514084792107088),(543,1085496717980950733),(544,53330676498465),(545,436899747295928352),(546,68727597850734),(547,127007485771918),(549,981870482821472278),(550,14295441555),(552,15705358563),(553,16242229475),(554,16242262243),(555,508960089509019662),(558,14630469665),(560,1058466323519627465),(562,576525631207882811),(563,581900130225998084411711160368),(565,139104530219221),(567,1139547611231699154),(569,127008761061545),(571,16241352768),(572,475169),(575,1035943376841785487),(577,563016481593196636),(578,1094495670428213395),(579,13282196230454150496295),(581,132506655064265),(585,115462009725063),(588,3948040130970779901969),(591,1035943376841785478),(594,139104932921525),(597,508932599234945041),(598,59380809154619),(599,4722803382616336891921),(604,66496823744058005826723980),(609,995415927594909760),(610,76171477315286115515269330),(611,132506655146185),(612,307042076882487431396084695084),(613,53332488683552),(622,914297800673083418),(624,9335174029561348718773),(625,1179681),(627,131957100494959),(637,16643981345),(639,302093037066712476841127903264),(640,4612194985665668907088),(644,136904768463029),(649,65289410557456870878118033),(652,9187577554025263595719),(656,36876296263881447094837295),(657,16107610289),(658,977349845126225949),(660,119855022612513),(663,9335169527061702992077),(666,1139543212648243404),(670,126458535723155),(671,133605831172274),(672,4612194957623021518865),(678,1058466322915647630),(682,1139545409590984885),(683,9150688575525389566132),(685,1135041812513841332),(686,133605360877715),(690,14497210503),(692,508960090381090833),(693,37783396511001936975593504),(695,14630740032),(696,2535603294399629561840217857720351),(697,1085484072322023622),(698,1053963273782313099),(699,576527280475324507),(702,508932598966394894),(709,8523382166934332252302),(710,16913416315),(711,16913399937),(712,5050916748228279694518374927654944),(714,8188248171),(715,4612194984014522097711),(717,67078129066031),(721,126458669998286),(726,1103514964244193426),(727,8855121755855695503393),(730,995409880751382726),(734,9335151509361906786461),(736,53332220182560),(737,72544182757539843632652302),(738,133605831172277),(741,1040451924539949206),(743,1139547611097038878),(744,1080925485367771150),(745,4058720588815631900689),(746,9335174029561080225960),(747,990912328638890130),(748,4612235521360111829052),(749,355820106770759697),(750,927803648799752230),(751,990912328639283339),(752,576523981604839483),(753,114363102445707),(754,62126769537056),(755,73451099019194927775269014),(756,941318849084194848),(757,133605495578802),(758,14942159955973048975366),(759,594281948618137126052138016799),(760,15089887040847405711394),(761,144132232251121683),(762,66497856824778177679360139),(763,14499591248083033849922),(764,1801505829632753766),(765,623984044792780634108541501472),(766,43432857034778),(767,3350823),(768,4612167936026263920666),(770,134156727894235),(771,80273610948675),(772,14315123807345938333762),(773,1819520228142235750),(774,14647165200672710262850),(775,1837534626651717734),(776,36876185511350615042121759),(777,15052993570294320398402),(778,139104530219189),(779,3187019),(781,1058466323519676623),(782,941311152100073542),(783,131951529902192),(784,4722875450107926020161),(785,80273610948638),(786,114363102224523),(787,1139544311152943261),(790,1085466478122246202),(791,8633724797622929457199),(793,1035908187906162790),(794,1080983764852793371),(795,9335169526511208628397),(796,1080944184179867760),(797,702641815480746012),(798,1116972981198831736),(799,1053922586415644778),(800,9335174030111171772494),(801,508942495175229478),(802,1090000867430719627),(803,119311173255368),(806,436892596644823057),(807,1080983221607956624),(817,1135039055814598703),(820,121510330728598),(822,684627416971264024),(823,16241320039),(829,9187568539678109270162),(830,1085496716705276043),(831,576525630872182843),(833,986402128183541899),(837,563003285842886688),(838,265729972281516046),(849,1058470171944542347),(853,9298244509318241714379),(854,138553095594014),(865,15704481859),(868,1058459725644046478),(869,1117024664621359281),(871,80273610948666),(873,80273610948672),(874,1121528813870399695),(876,927821796849270862),(878,981864992377716826),(879,4722659249284238778385),(880,14094090329),(882,98968060395688),(883,74962367014719950362837190),(885,1139543212648112304),(886,9335115480016877224109),(887,414381199000559647),(889,436899747295928349),(891,1135006073687965819),(892,792711609139134497),(895,8929264576999940276363),(896,626446022704158281875865084041),(897,72543149586752627638919200),(898,770176012641493006),(899,1085481322938507406),(900,8043483010116975058958),(901,576527830633832558),(902,70730204155673946905772046),(903,38690090632493787752112145),(904,127558852665479),(914,76171182054740908705267744),(934,119855022604347),(942,1053921484084740143),(950,495439394686681119),(953,117111881121927),(957,8596759261230744305729),(962,9187564043775399035049),(965,1121529914053157045),(967,113813212414094),(971,1085484072321990795),(974,8966203114341128593547),(977,133606166618259),(978,614090802635468642497459511328),(980,9335174031760976093372),(981,7711671320714378879023),(982,131951059410991),(983,508960089509019718),(984,131956832059503),(985,14832836817),(986,113813011112078),(987,113257952993358),(988,16108011631),(989,4058499894839557218321),(990,5312950549445173567510),(991,1139547609620979900),(992,1135020364050055227),(993,139102919499930),(994,9150566911255912128534),(995,9335174031206992150696),(996,94017909022854),(997,9150666051479267909830),(998,52782665293851),(999,1117012018828288152),(1000,576525630670594095),(1001,14564294809),(1002,1085496717980852429),(1003,436897547735801887),(1004,1035947767907999771),(1006,8855473062466563088465),(1007,1080943081916342302),(1008,292759816382890001),(1009,1058466873409683663),(1010,9150666051479267770566),(1011,118761216139399),(1012,119311240405195),(1013,977397681265098894),(1014,116562259992721),(1015,7674777888639838052374),(1016,1117024664621293736),(1017,508942495779250208),(1018,127558852591785),(1019,15705260155),(1020,131957100691567),(1021,46),(1022,3579078213603831308302),(1023,129207784521866),(1024,1040450824424702118),(1025,4058765613815044628494),(1026,1040450275071049862),(1027,544997684567400513),(1028,309520676490623888115099762719),(1029,41875712511468207738962431517922607238),(1030,7526992244335807979656),(1031,14027399318),(1032,127008761307302),(1033,576527830633791591),(1034,139104596893867),(1035,4058720588815631785998),(1036,1139543212648366288),(1037,8855419053355559501905),(1038,1121523315976560841),(1039,136904768422041),(1040,1139547611231568050),(1041,1139547611097325772),(1042,15704481856),(1043,9335174025712856965339),(1044,1121528814205984976),(1045,16913219707),(1046,85221747982367),(1047,684613670324084766),(1048,72544182748535942845612046),(1049,707150362641645626),(1050,1134987379708313724),(1051,80273610948704),(1052,539769061058762446553242501160),(1053,127007553347786),(1054,1139531116342100001),(1055,139103053766856),(1056,136905573728409),(1057,9298212975317508284491),(1058,563016481593065532),(1059,116562125267079),(1060,1139547611231617208),(1061,1103515514604028102),(1062,1139543212446843085),(1063,136355683164224),(1064,8707921672962785788108),(1065,1139547611231699122),(1066,1094504467595583658),(1067,8043428960324376846358),(1068,1134977482761289824),(1069,114363102470286),(1070,1139547611231748312),(1071,76473598089726430331855017),(1072,1139543210634641553),(1073,16912441440),(1074,133605428519114),(1075,1094503917571096746),(1076,66196141712057802028720186),(1077,6309281895559110844433),(1078,990912328639307915),(1079,131957099716638),(1080,126457662529566),(1081,133604488110110),(1082,16912441374),(1083,2535603294399629561840217790611487),(1084,1035913683047817277),(1086,13825064993),(1087,113257147269167),(1088,13825335360),(1089,1089990971155439762),(1090,986403230782185611),(1091,132505379938449),(1092,8966158071747785162956),(1093,409860003831472150),(1094,1099011913835552919),(1095,1094504467595583690),(1096,132505111175335),(1097,10201022497),(1098,9298140851200600834080),(1099,126454307012635),(1100,76170444013849974603464852),(1101,8855414550312466382990),(1102,16108044399),(1103,70730204155680543035883546),(1104,138553096110173),(1105,8043708240676885102623),(1106,12148105354),(1107,113809520967815),(1108,1040445877024596103),(1109,4501487472134567878682),(1110,119860592492571),(1111,1058470171944542378),(1112,101716705247376),(1113,72539681657421261376323615),(1114,120410684883144),(1115,65289669010057027776749704),(1116,797197610338566158),(1117,118757658902675),(1118,4058765613814977445902),(1119,8855432564711244300430),(1120,119311173279886),(1121,4058576456033222402062),(1122,972894081637777558),(1123,1139531116342124698),(1124,7711315545692685828144),(1125,15638012054),(1126,481918149437308975),(1127,72543592461740479976046623),(1128,15503868039),(1129,1080983764852793358),(1130,72846488431799445993488416),(1131,136355146301483),(1132,103916265373852),(1133,132505379938511),(1134,1277985),(1135,119857170497679),(1136,129207784136843),(1137,4169459592354651783182),(1138,1058466322848465038),(1139,8043212805136261177376),(1140,8080651300866537078923),(1141,129207784038539),(1142,71335294236765365886902286),(1143,1139543212648317098),(1144,9335146996416699236506),(1145,1121528813870399654),(1147,4722659249284775673885),(1148,38689795687284129957158959),(1149,1139544862318485724),(1150,38689795687281930933903407),(1151,129207784546474),(1152,644075223075119146),(1153,990895282450432033),(1154,1139531116342493384),(1155,76473745663681218024734920),(1156,563014832191553595),(1157,16309305557),(1158,1121528813870244045),(1159,113259361722383),(1160,139104060407989),(1161,76473450479738995181469876),(1162,126450683093025),(1163,1139547611231649965),(1164,65892065542212178110005280),(1165,133605830647955),(1166,113256140496911),(1167,9298140911124588765262),(1168,1058466323049865370),(1169,131951059542065),(1170,128656685785135),(1171,508960090113040416),(1172,1139544312226996437),(1173,133605361270938),(1174,563012083009585200),(1175,127007486197902),(1176,114363102093451),(1177,1058460275534569670),(1178,702630265642000443),(1179,134156727763129),(1180,121510129402006),(1181,121510129442966),(1182,132505044336841),(1183,14094508182),(1184,113260167282715),(1186,9150670557827942711496),(1187,139102785249468),(1189,115462613680263),(1190,131951865233435),(1191,1080977167783157775),(1192,120410617782426),(1193,977349845126438944),(1194,58828167438379),(1195,5301854223),(1196,9298280542513307254996),(1197,136901546549337),(1198,7748434236364347834515),(1199,9187577558973267247304),(1200,1085496716772851885),(1201,1139547611231641817),(1202,1135043461982617789),(1203,83015275634702),(1204,8744265651027836411951),(1205,981870482821472270),(1206,139104060383445),(1207,129208119345182),(1208,133605361385622),(1209,1139539913039519898),(1210,112163474841735),(1211,914291202865094670),(1212,7674638245172531699743),(1213,8043428983966091583535),(1214,1058466322915647686),(1215,136905574121673),(1216,66498484090637877469454481),(1217,136905573990569),(1218,131955556311152),(1219,657601420891791393),(1220,128658296397888),(1221,549504033309335631),(1222,563017031550353505),(1223,9187573043273776914496),(1224,127007620407462),(1225,1099011915513651410),(1226,986402131270672523),(1227,8634067138824709456076),(1229,113253993013263),(1230,1085487920612253835),(1231,9003002016999626956948),(1232,133605831123122),(1234,1139531116342476954),(1235,1121528813870252208),(1236,9187518994034289942662),(1239,995365892903272480),(1240,66496823744058005491163275),(1241,7785453852792479875210),(1242,1094498966211584147),(1243,127007687565462),(1244,123314123386405014953541657),(1246,1089990971088339142),(1247,14497235097),(1249,1139539913509298381),(1250,53199119357155448965939336),(1251,1035946675645563080),(1252,98967590600762),(1254,3407841001077535926276414782881841),(1255,4058765631409378418702),(1256,131956026073200),(1257,8634116677870720508108),(1258,14497235123),(1259,132506655146153),(1262,1135020364049801231),(1263,133055739748507),(1267,126457662529600),(1268,7489873533320495882254),(1269,130306826453197),(1270,1089990970483851399),(1271,1117009269914927302),(1273,623996737628375285744263356448),(1274,544971293066526745),(1276,7600707137191037755434),(1278,136354072584312),(1279,129758144053323),(1281,98967590600734),(1282,576529479699906651),(1283,127007485812883),(1284,98967590600768),(1287,14497235079),(1289,14496768083),(1290,114363102478471),(1292,9187573055923462799541),(1293,936862535235281035),(1294,1121529362753642697),(1296,4722911481653858361423),(1297,9335169527061702738093),(1298,9335169527061367455961),(1299,136904701657257),(1300,1089998118048170185),(1301,136905506881717),(1302,1094503917571063974),(1303,1121530463808970968),(1304,121510599155912),(1305,563016478237302816),(1306,127008761258150),(1309,136905573990579),(1311,136905506963637),(1312,14497136793),(1313,122105197422654854925770786),(1314,132506655015113),(1316,599232500292505204447992463560),(1317,15436726383),(1318,1139547611231781084),(1319,65289668825384701358342279),(1320,1058460275534078091),(1322,1135026959375114270),(1323,136905506832565),(1324,9298276039463033012434),(1325,133605831155925),(1326,9335110967620082966728),(1327,544999334170386520),(1328,4611978784841914384401),(1329,1058470171206344843),(1330,1094503917571219669),(1331,74962293205222906998137032),(1332,127008090169494),(1334,8892393620048891740359),(1335,1094503917638443174),(1340,562985691509030944),(1341,680096872194629658),(1342,4722803380417381130272),(1343,127008090243279),(1344,129200737411102),(1345,436866758121570326),(1348,4501442453732627988506),(1349,9335174029561080512725),(1350,120960977551507),(1351,8634058125577939419334),(1352,8892393620597372199057),(1353,9298244509318241714380),(1354,544988885588344857),(1355,76171514199766512648708300),(1356,7969754636150751019153),(1357,9335151511563212128460),(1359,76473745650164371560169672),(1360,9187573055923462799573),(1361,1094501717541298383),(1363,16309223571),(1364,626472622171603138407065878735),(1365,1121528812594897041),(1367,127558852616358),(1368,76171514199766513923891408),(1370,136905372663977),(1371,1139544860908757149),(1372,76473450461721297466007696),(1374,74962034441838634165821466),(1376,1139539913106366621),(1378,15503917191),(1380,1139540462124204220),(1382,16309305491),(1383,549489738181656602),(1384,936862535571259531),(1385,9298240006267967611082),(1386,4169432588351288246319),(1387,70427603630808318149271692),(1389,1094507216374653129),(1390,1085497268139434189),(1391,139102986313901),(1392,76473450479738995181469900),(1393,1139543210836074669),(1394,9298280542513307295960),(1398,9187573038877945249942),(1400,9335137990317962666160),(1401,990912328505090187),(1402,1139543212648366256),(1403,481935193277063238),(1405,8633724803119682150415),(1406,9335174027361318961352),(1409,76473745650166570851860680),(1410,8966153560996902494342),(1411,8634062630277010899082),(1412,4612235510914348630042),(1414,1139543212648267957),(1415,9335169527061367455956),(1417,544757697290793403921059741836),(1418,14094033031),(1419,1103511116020621519),(1420,1139547611231781052),(1421,1062978719844114637),(1422,127008089751687),(1423,132506990485680),(1425,1139543212648243401),(1426,1067411942136045615),(1428,1085496716369961130),(1429,139103053611165),(1430,76473450484245341574242449),(1431,15503999111),(1432,133055538405577),(1433,990912328102027403),(1434,1058466873409249419),(1435,70730278001249820706291850),(1436,1094503917571219657),(1437,121510733349021),(1438,136904701575337),(1439,9187564032779745624237),(1441,508960090381475872),(1442,936862535503716487),(1443,4722875446807511826479),(1445,117112015798416),(1446,1139544862318362829),(1447,114363102011527),(1448,136904701452438),(1449,1121523866068074707),(1450,1121523866068074712),(1451,76171514204273961841918163),(1452,1058466323184050376),(1453,16711885004),(1456,977334450822586399),(1457,986399382491603098),(1458,981864992377716859),(1459,932325396946477086),(1460,76171514204273961841959128),(1461,1139544861982810317),(1462,1139539913106604205),(1464,1085466478122246174),(1466,1121528813870399704),(1467,131957033476281),(1470,133605831172243),(1471,1094498967956816050),(1472,15704481822),(1473,1139544862318485692),(1475,1121528814205984944),(1476,9335174031760841998553),(1477,1058460825156141226),(1478,129206643695786),(1479,562982392370028573),(1482,481917598943272974),(1483,436884901942657053),(1484,481939042305957930),(1487,4612194985665400274992),(1488,4722929486155488034848),(1489,9298276039463032750258),(1490,10470252679),(1491,1058466322848104590),(1492,127558852739273),(1493,9150666051479267508390),(1494,129758144512172),(1496,9298240006262598221958),(1497,1116991675178483832),(1499,128103306305670),(1500,3579078210304491118609),(1501,995415928669298886),(1502,124806650757288),(1503,98967590600871),(1504,133605361385607),(1505,1012654900665982928595003260938),(1506,1085496717645291693),(1508,127558852329607),(1510,10133684248),(1512,1080943078694838302),(1513,127001244287006),(1514,9298280542513306992820),(1515,136904432885932),(1516,133605361016971),(1518,98967590625448),(1519,927840490828922958),(1520,128658296397871),(1521,981870484633411611),(1523,1139547611231748280),(1524,981897975645864011),(1525,481918149437243418),(1526,3948017612972643278879),(1527,15704481907),(1529,8043483057952845250653),(1531,98967590600800),(1532,85768014356507),(1534,1035926881885814886),(1535,8043483056847964200992),(1537,70376932425838),(1540,133605360877718),(1541,133606300934345),(1542,133605361328329),(1543,133606300934298),(1544,4612194984015327404091),(1545,972892980246560902),(1555,4612194984015730008111),(1556,37783396511001936975585312),(1557,79173092532240),(1558,644064778452729887),(1559,122408351372412926619615298),(1560,123315045737123898500644930),(1562,1058466873409659027),(1563,914292853273387022),(1564,1058466322915647623),(1565,1040450275205783750),(1567,797205857883873312),(1569,562985691509096480),(1570,94018714427538),(1571,1139539912234213546),(1572,1085496716705767594),(1573,576529479699906619),(1574,1085496717511073962),(1575,1139543212648317117),(1576,8634116679520659046607),(1577,648571678091763770),(1578,1139547611231649980),(1579,4612194960923368480800),(1580,1121528814205984849),(1581,3984978655114472939567),(1582,4058639506428005761055),(1583,1139543212782420168),(1585,114363102232747),(1586,122406174417886809864421391),(1587,136354877857856),(1588,1139543212648169648),(1589,8966171583096624423118),(1591,129207784661199),(1593,4612231017210392879163),(1594,129206173704365),(1595,9335038906177552965786),(1597,139104060121269),(1599,9335174031207529119901),(1601,1139544312159985845),(1602,1085497268072161425),(1604,35969601890166022993207310),(1605,136904701452441),(1606,3357663238224448061471),(1607,7969808679346547925128),(1610,1121528813870096557),(1611,126457662529583),(1612,1002758937318736161087940681743),(1613,138553095798894),(1615,1085495067505139857),(1616,1121528812259319953),(1617,3947959048583220944910),(1622,14496686215),(1624,1085466478256726161),(1625,9335169524304802873450),(1626,1080916691489529903),(1628,131955220668463),(1630,76472158959926164293804079),(1634,9298140877039728304144),(1635,409871000759697439),(1637,3357573159633824243729),(1639,76169927045596515364372512),(1640,8043708210440315338783),(1641,2596450506284257890817111471898639),(1642,981897972759781408),(1644,1121528813870317752),(1645,76472675437228434505547921),(1646,14631002247),(1647,72845418363038630533013646),(1648,138554572234864),(1649,66498483964537087903039633),(1652,4787193425973211725245748555784332),(1653,9335169527061703123170),(1654,66196547657538609962229900),(1655,55617266144289887205113992),(1656,3947895998188370518033),(1657,8080601732130087682126),(1658,1139543212647948381),(1659,1085494517749383337),(1660,1117025762320244814),(1661,9335174031210683146397),(1662,614080523592887207447593484319),(1664,508942496047685664),(1666,702640713217089569),(1667,1121529912375025817),(1671,136354877857822),(1672,1080962878159519856),(1677,9335174030110903369933),(1678,8255332416),(1679,98967926169768),(1681,16242262139),(1683,1117019165250478158),(1684,128656685883470),(1685,136355146326136),(1687,15704498299),(1688,1080992560945946667),(1689,1135026961186553870),(1690,113253590360079),(1691,1053968764628787306),(1692,16241352800),(1693,14630739998),(1699,16242131067),(1703,981883686357368922),(1704,85772108308513),(1705,9150512885652569923662),(1706,1116976276981882938),(1707,981819905286594574),(1708,139104932790453),(1709,1094503917571096749),(1710,76171182131347190535807123),(1712,9298086840441269624910),(1715,1058470171944542346),(1718,131957099815024),(1719,1139543212648317100),(1720,698111270704111638),(1721,119853277724705),(1722,9298276039463033053394),(1723,76171477324293313964662964),(1724,4612194978517702271008),(1725,1135026961186545691),(1726,1085481873164558512),(1727,72846414748459278496555184),(1729,74962367014717749728796822),(1731,136354877857850),(1733,1117012018358452376),(1734,15234949258),(1736,136355684073591),(1737,8117553796212875042955),(1738,1116971880411979792),(1740,8855419001674150436878),(1743,1117024656970113136),(1744,1080990362393010288),(1745,1089997567486255182),(1746,9039994594235728462031),(1747,127008090218646),(1749,119860592861262),(1750,1117009269914534038),(1752,1117009269914927175),(1755,15704342561),(1756,576514084792107040),(1757,74961481197161656525832312),(1758,4169401060405050613791),(1759,3947959051882494025745),(1761,8670987639219748421766),(1762,8855139796093801996316),(1764,128656685785152),(1765,4612231017210728382493),(1770,119856432111632),(1771,508933149326360590),(1772,9298212917591000186938),(1774,1135035764393869423),(1776,1135033563760001135),(1778,3947959048583220944927),(1779,680086977596620831),(1780,797195961876471822),(1782,126458467934310),(1785,131949650665584),(1786,133057014095984),(1787,136355683197048),(1788,15704481888),(1790,119857236893723),(1792,770200758566076550),(1795,14698610835),(1804,1134974732572565537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125409f83cd10b9 0x72626886f68287 0x1bdc0ec8c0d0a1d 0x20ac24a813f034e) (w 0x224c2c9873e839f 0x16fc2fd43bd87de 0x145c0e7858887df 0x1254155846111b6)) (q (w 0x1bda24dc08b1056 0xaac5558367193e 0x12bc38b45fb892a 0x16fc1f785930ca2) (w 0x98c0e48b1e87df 0xef41e98589039e 0x1254154849b07de 0xff42fd88630116))) (q (q (w 0x151c4bf41438286 0x50e09f84950286 0x7261cd87b305d5 0x1514214832115b9) (w 0x4fc0e485811676 0x2f1437b41cf9056 0x4fc2a28547055e 0x73e0e784970116)) (q (w 0x98e6268bd90381 0x20ac09f808b178a 0xabc1be893685d7 0x73c415858505d6) (w 0x98a0e7c143027e 0xf6c51882af18ea 0x20ac04581cf0736 0x31220e7c143027e)))) (q (q (q (w 0x75441187b318c6 0x20fc00c83db1706 0x1fdc194806b0a86 0x73c0a1883f0032) (w 0x320c24e4143827e 0xa420e7c17d0a12 0x20fc3fb81cf1656 0x1bca131c13f0286)) (q (w 0x21542b7895f0776 0x1a5c13182eb902a 0x50c1fe859f0ec6 0x150c41f8b2b0fee) (w 0xbaa131c5b1027e 0xa443fb813f0a86 0x73c131868f0e36 0x1fdc0a183fd0b62))) (q (q (w 0x98e09f883f1656 0xe6c1ca89931515 0x1fdc5958263030e 0x4fc2a18143107e) (w 0x260c12c87c6830f 0xa460e5818684c7 0x4fc2a182631091 0x36e42d7843c85d7)) (q (w 0x13541e682ea877b 0xe0c49c42eb830e 0x61c15481b90476 0x4fc58c82eb0522) (w 0xbac6058be685d7 0xa4609f8291030e 0x13542a1826318fd 0x2c64148841b0fee))))) (q (q (q (q (w 0x98e0c383cd027e 0x532148c3cd030d 0x1cc4412897d1686 0x16fc14c83fd0e72) (w 0x4d40ed8138829b 0x92c13a8143029a 0x217417182d705ba 0xa444c187c7051e)) (q (w 0x61c2d88c7b0a86 0xa3c0e58263027e 0x31ec14889830f8e 0x16c40c3813f0a86) (w 0xb84424414d84c6 0x61c0a68be70397 0x302c415414d827e 0x1cb20c3c14d027e))) (q (q (w 0xb320edc739069a 0x1f0438b42638602 0xeec1ea83bc8523 0xff443185890b7e) (w 0x53414881870286 0xa6423085888533 0x534045882b030e 0x139462284b6830f)) (q (w 0x14cc24e80b102f6 0x45c1be83a10b0e 0x2b4c59d844f055e 0x38041da411785f6) (w 0x285431283831256 0x45c190831b096e 0x35446dc411785f6 0x2cec08b83bb07a2)))) (q (q (q (w 0x50c1fe813f0b7e 0x218c0c3808b1056 0x198c5cb4117829a 0x164c35388630e7e) (w 0x61c4158b3b0ff6 0x338214cc14d0286 0xb3614888631686 0x1a3c16681550e25)) (q (w 0x218c08b82991676 0x534415814307fa 0x264c4af4117830e 0x10a41be839b0742) (w 0x2cec0a1808b027e 0x2bb214cc14d1056 0x24ac5d880ab0162 0x285425b838317b2))) (q (q (w 0x2d0c0aa873e859b 0xc8418d82cd0522 0x218c08b829905ea 0xff409f8b3b0d4e) (w 0x50c670808b1056 0x1cfa08bc14d0b26 0x1fea0aac8631c32 0x164c39f82918fe6)) (q (w 0x45c0c381550496 0x50c0a68ce10b26 0x5560a48712822f 0xe8c38b83470a99) (w 0x30220c3c0651686 0x4c409980f7018a 0x21d40aa882b027e 0x61c0a6811710c6)))))) (q (q (q (q (q (w 0x16fc431887502aa 0x3384045882b07fa 0x45e0a681170286 0x28fa0a1c34d0e45) (w 0xbd45ad414d889e 0x45c09f886502ab 0x14da0c3c08b1056 0xfdc17280ab02e2)) (q (w 0xe0c5078301076a 0x22c08b829990ca 0x61e0c3813f1056 0x260a0a3c1470815) (w 0x6e411486e512c6 0x150c08b87f7122e 0x2082166c13f030e 0x260a16bc0b30162))) (q (q (w 0xb34269854316b6 0x45c09f8187149a 0x14240e581ce85c3 0x133417087c70456) (w 0x245c5268c55059a 0x45e09f8117030e 0x152c11486470a65 0x1b945de8b7e827f)) (q (w 0x45c4fe413f827e 0x240078b64830f 0xd2c61841cb801a 0x1b120e7cdb90606) (w 0x24f2114c66b04aa 0xb3615b88db15a2 0x892170c3bb1781 0x348c38542258a72)))) (q (q (q (w 0x192c0dd88c285c7 0x1ac40328b670ff6 0x1e8c228853685d7 0xbaa190c217070e) (w 0xc8435787fb09e6 0x7245b442eb8d7e 0x13b43fd43bd8912 0xed423680b487a7)) (q (w 0xf5606a825f076e 0x3b21edc4f30ff5 0x1a3a116c0f3045a 0x2f8c38c80fb17f2) (w 0xfbe2a1898281f7 0x10f634a827b0e59 0x15bc39c82210e69 0x126e08b8c0288db))) (q (q (w 0x49224ec049064d 0x29e10c80b1014e 0x1a82257c3ef0f8d 0x81a272c6c10276) (w 0x20120ebc1d70122 0x1f9c41d83430092 0x14264958018840f 0x1bb22a5c0071609)) (q (w 0xc744d345af89aa 0x28ec29945b1970e 0x17ee033868c8b7f 0x20409c86990d72) (w 0x17ec21386c08c93 0x198c21386a08cc7 0x198e04081390c92 0x1a5e35089090d4d))))) (q (q (q (q (w 0x17ec36388751319 0x20409c88590d2e 0x2e5c35846978b1e 0x17ee04085fb17a2) (w 0x30bc31584870af9 0x15a4283856d05a2 0x1a4c34d81f900ce 0x1a846e286890d4e)) (q (w 0x1a5c32486630bf6 0x2062c780810272 0x141a09cc56d090d 0x1b7c38d448785a2) (w 0x1f1a2b4c6990e62 0x315442483ef0456 0x15f6227891a8adb 0xed20a2c1450815))) (q (q (w 0x304a2c7c3790796 0x17ee1bc89a114b6 0x224a184c43f0611 0x606015829d0302) (w 0x18ae30d8461055d 0x1f4c1e582f10ae5 0x299a324cda70586 0x19243e983cf07a2)) (q (w 0x34c36946498e5a 0x22e428a4663819e 0x1a5e3fd84f7036a 0x80a222c4f90889) (w 0x2cda34dcc690356 0x13dc3fd46a7969a 0x300a376c7350dcb 0xacc1e886f798ce)))) (q (q (q (w 0xedc2b78cd50056 0x9c51686ed0046 0x1ce2376c7fb004a 0xd1c1ac89330a6a) (w 0x194c27188950606 0xeec39886ed00ee 0x9c011802b076e 0x1c2e1c18b148ddb)) (q (w 0x42436946ed8dda 0x2374346473b808a 0x2b42be8c088f83 0x113c475853f0da6) (w 0xacc09940ad8dda 0x31402486630f8f 0x1ac40328c091256 0x1cfc14185d88fb7))) (q (q (w 0x1f8c41f83fd0e62 0x25c423f853908c2 0x2c405587130a66 0x11439d86d30d22) (w 0x2b41c186ed0fb6 0x118426187e28e77 0x1c4c4b8847f0b26 0x1bb402286d30156)) (q (w 0x2b639d80ad0706 0x24ac490804900fd 0x2b63768383015a 0x198c35880650f8d) (w 0x263c1eb44c3818a 0x85c05b8533074a 0x11fc1dc82b7076a 0x1bb436983870986))))))) (q (q (q (q (q (q (w 0x192423640b7815a 0xed405b83d10e7a 0xe1c261847f0652 0x2de05686ed0da6) (w 0x1c4a1ebc02b0ded 0x1cbc205846d820e 0x11fe32987fb015a 0x2d6c261c5450b7d)) (q (w 0x11fa2dfc2af06f2 0x1a5a23fc6b109c6 0xabc39a8c49099e 0x2c429983b5073a) (w 0x2cc05583b9056e 0xacc34546498da6 0xb5c1e8873f0e62 0x192439c8a5f0e7a))) (q (q (w 0xee429c83bb0672 0x2cc0558533076a 0x1d436980b70162 0x1cbc376806508fe) (w 0x15b205bc735015a 0x2c6c57042d7922e 0x2ce41574339899a 0x5dc40c447f94ca)) (q (w 0x19264128c028adb 0xdf45d28b3b0fc5 0xfa2331c2ab174e 0xac32443e9820e) (w 0x198403386c08c93 0x120e20184828d2f 0x1bb636081490ef1 0x1e4a37bc5430f51)))) (q (q (q (w 0x1ea638f873b98ae 0x1c6c3bc8c570efd 0x1f9e08b81bc8fb7 0x14ca412c4890e21) (w 0x1e3c157837d0a8a 0x123c16380230486 0x199a42ac4470e22 0x109c328885998ae)) (q (w 0x2156385885490f7 0x9240e0817f014d 0xf440b18b8d063e 0xddc58e82af16ee) (w 0x8c5d28b3b0fc6 0x23940d1897d00ee 0x644002885508aa 0x20942478401058e))) (q (q (w 0x179c4f640a78e22 0x6440028d8d163a 0x29e41280a70802 0x1d9a0bfc0670ccd) (w 0xbaa163c6bd1012 0x30c0928bff0e12 0x220c2288a3f19ba 0x24cc18c82b30ff6)) (q (w 0x874032816305de 0x28545ad83d1079a 0x252c3b988a7169e 0x1c2b280d9058a) (w 0x2d6c2b240c3814e 0x1592061c0c306b6 0xbae01583030776 0x179e05380c30fba))))) (q (q (q (q (w 0xc5c526887b11a5 0x226c0328b5b043a 0x28541c183cd0776 0x252c17583470fbe) (w 0x19bc2b280d9058a 0x1ee43f385e70186 0x229a10ec0a70186 0x874175c07701b2)) (q (w 0x1de40fb875c843b 0xbac3fd80c3043a 0xac337849a8bcf 0xbc40da8b8a8937) (w 0x1ae42f387bb1266 0xb145ad82eb0cb6 0x7dc05387b90aca 0x1fec061821d0ef2))) (q (q (w 0x194c1ac8302814f 0x3643b983bb108e 0x29c39c87310aca 0x1592053c0c30056) (w 0x29e05382b307a2 0x25d43f680e91689 0x4d40168077058a 0x33ba061c0d10ee6)) (q (w 0x30c271421d84ae 0xbc417787f68187 0xc0e38588a685d7 0x1fdc0dc82431a46) (w 0xdf44d787e28bcf 0x32c46d88630b1a 0x28541a3836309c6 0x96a1bec02b05f6)))) (q (q (q (w 0x20ac1af8177099a 0x5de1be8005142a 0x5dc17585350ac9 0x5de2f3837d1056) (w 0x252a1bec1f715a9 0x1f3c1c9866f81b2 0x1d3438d4709814e 0x11f43888dec8e9b)) (q (w 0x17043a6471188f6 0x1c2406880c30606 0x2742061c3470776 0xc0e0c381770e22) (w 0x68a061c0c30ac9 0x364162880f174a 0x179c0618d47005e 0xac47e87fa8187))) (q (q (w 0x5dc4e885c90e13 0x30c61c83030ade 0x2d3c6ea43038bce 0x2744181874d06b2) (w 0x179c0618c3902ee 0x118440280cc8187 0x5b4546883f1a72 0x16346a38df705f6)) (q (w 0x5de08b80c31a46 0x18dc03e8cb503cd 0x70403280ad18ea 0xac48280610ff6) (w 0x6d408b80c30b92 0x6e417d8b7d089e 0xc0e0bb82170712 0x14cc18188a51aed)))))) (q (q (q (q (q (w 0x85c0dc81170712 0x60c321430382ee 0xabc3758a3513a2 0x6e46ad844f05d6) (w 0xbae415856f042e 0xbac2f3c0cd0e99 0x7040e688150a92 0xc0c0c3882b0ff6)) (q (w 0x5b40bb81b50186 0x22bc31f41778186 0x2d940b886cf0b3a 0x12dc2d5880a85d7) (w 0xbec3f18533089e 0x6e408b838916fa 0x30c0bb82eb042e 0x61c06185e68607))) (q (q (w 0x16aa2f3c44f0b57 0x85c0dc844f0606 0x18de061817705d6 0x3c3a6885f0199) (w 0x14c425a861509aa 0xc0c0c3882b0c6e 0x5dc17582170372 0x1fb403c43038186)) (q (w 0x20fc15c832d12fa 0x12ec54684530826 0x16346a382fb096e 0x5dc17583031a46) (w 0x11846d341778186 0x12f43108df485d7 0x2bcc32283470196 0x114c175883f07f2)))) (q (q (q (w 0x348c2c684770d46 0x5dc17e85c90056 0xbae17e88648197 0x33415c85731b05) (w 0x34ac209883f1bf2 0x45c06181b90116 0x5dc06582eb05fa 0x11de0228c088607)) (q (w 0x2e9c1a083ed1275 0xbf4175830308ee 0x298a065c0cb02ee 0x13344e881f71192) (w 0xac25987fb097a 0xbfc415856f0b92 0x179c0bb80cb0fee 0x32e06587f71a8e))) (q (q (w 0x72c0c6877b14dd 0x15bc2e4802b1906 0x274426a84bd1a8e 0x5de41587f7099a) (w 0x27440bb88071bd9 0x15bc0c384bd099a 0x12da0bbc7f71056 0x26d20c3c2ff0c4a)) (q (w 0x223c17f8b6505ca 0x1fdc0bb85ab089e 0x5de06580c31a8e 0x72e05780ab1241) (w 0xbec06181710ffd 0x30e06581770396 0xc0e41f846102d1 0x4dc07b8a8310c5))))) (q (q (q (q (w 0x354495826310ea 0x32c06282eb0606 0x4de061817705f6 0x1140d182db1875) (w 0xbec49782c31076 0x1a8c09b845305d7 0x32a061c1770186 0x30e06181b90486)) (q (w 0xbcc02a862500a1 0x6f2028c0751262 0x35d450740cb89f2 0x5de2a086c0826f) (w 0xabc169884b098d 0x217415780711526 0x16c45ad8aa1145e 0x2ef447943038912))) (q (q (w 0x1e3c15743ed977e 0x12ee616834288ef 0x81c6288b391461 0x150600c82c3067a) (w 0x150446d87b31545 0xde426145418032 0xbc44b081c08987 0x1e122b7c35b1892)) (q (w 0xde44e345ab892e 0x1b4a2e4c2ab0792 0x179e41a863918ae 0xde423bc2c308ed) (w 0x14641d8462194fe 0x161e44685868a33 0x18de69189211a8d 0x102a0adc15b0e1d)))) (q (q (q (w 0xfea31fc33701ee 0x288a321c23912ee 0x13fa34dc69b15c6 0x2bc447d43c5878a) (w 0x36406b86d289ff 0x1c4664a82928e1f 0x6a3aec4ed0df5 0x9f445542e385c6)) (q (w 0xb3615582cc8ee7 0x1792103c2c3040d 0x8ec2c4477b84fa 0x1f3e516801a8f0b) (w 0x222237bc6f70035 0x1ffe20c841516b6 0xa6229fc53f0035 0x10ac00d480588fe))) (q (q (w 0x1994034875e8857 0x201e09886b48ccb 0x6a29bc5370035 0x14343f8480b9042) (w 0x6a286c4710686 0xac625454b8a96 0x28450c83ec8fe3 0x20860158a04902b)) (q (w 0x1d843a888090e2d 0x5da412c82b0196 0x1b1c32586af02ae 0x141a0abc66b0d62) (w 0x65a0bbc02b09d6 0x13e43fd41978056 0xbf459d8d929097 0x217e3f6834090ab)))))))) (q (q (q (q (q (q (q (w 0x1b12232c02b08c9 0xe0c00d482f905e 0x86628d82188707 0x6a10ac2150035) (w 0x14c400d45478a8e 0x14ce299801a8a63 0x1562227c44f0035 0x146c22a45598a36)) (q (w 0x14b6296801a88ab 0xa72293c5270035 0x146c1c5429d8056 0x150e2a1801a8717) (w 0x6a2a4c5490035 0xe0400d437986f2 0xe261c4801a8703 0x6a1c3c3870035))) (q (q (w 0xac282452b8a56 0x16a601585a88a0b 0x1692281c02b0a05 0xac1d145a58056) (w 0x169e01585a68747 0x6a2a2c5450035 0xac2834217842e 0x213e28d884e8a0f)) (q (w 0x6a322c51b0c89 0x146c22948639256 0x21ee28d895888a7 0x29f2446ca590035) (w 0x293400d48938056 0x229652b801a912b 0x2c3a262c4c50035 0x146c4de48a78a36)))) (q (q (q (w 0x230e550801a915f 0x6a235c46b0035 0x24a400d48c995b6 0x15de015857691a7) (w 0x6a472c51b16d1 0x223c00d407180e2 0x23d628d8a28911f 0x6a111c02b0445)) (q (w 0x146c07348fd92c6 0x246e28d8b3081cf 0x6a494caa70035 0x146c512492b9456) (w 0x178601585e0926f 0x6a373c6e70035 0x5a400d494394b6 0x252628d8a1c82d3))) (q (q (w 0x6a242c4850035 0x23c400d45c58b8a 0x1b7e01586de91e3 0x155a4a5c51b15c9) (w 0x146c4ef45578a36 0x19fe015867e92b3 0x6a4b0c02b168d 0x2e8c00d485390a6)) (q (w 0x25de5e0801a92c7 0x288a302c6050035 0x2c6400d497f8a36 0x242e485801a9307) (w 0x6a4c6cbe70035 0x303c00d498f97b2 0x2666604801a9327 0x1f424d0c02b1441))))) (q (q (q (q (w 0x315400d47d18056 0x2126424801a9347 0x6a30ac6150035 0x219c00d49ab947e) (w 0x21ce439801a90cf 0xf924d6c02b19a5 0xac40943e58056 0x26be28d8d909027)) (q (w 0x368a014c51b0051 0x146c67c49b58a36 0x163628d858c9377 0x34e24dec51b1b49) (w 0xac03e49c18a36 0x272e566801a80fb 0x6a4eccb7d0035 0x146c67544398872))) (q (q (w 0x14be28d852e93b7 0x6a0a9c51b02a5 0x146c4f6417982f2 0x62628d818893bf) (w 0x7a0a5c51b0295 0x157400d401f8056 0x6600c801a8abb 0x6a4f0cc6b0035)) (q (w 0x33ec00d486590ca 0x2226444801a93c7 0x2d5a19dc51b0675 0x146c05d49e58a36) (w 0x27b628d8a488177 0x6a237c46f0035 0x241c00d485d90ba 0x156e28d855a920f)))) (q (q (q (w 0x6a47bc02b11ed 0x1e2c00d49f194de 0x27de28d8bd48f17 0x6a33dc51b0cf5) (w 0x146c441479d8f3a 0x27ee28d8d469107 0x16b237fc51b0dfd 0x1e8c00d45ad8a36)) (q (w 0x105e28d84168f47 0x6a48bc9170035 0xa6400d44af895e 0x1426284801a8533) (w 0x6a313c6270035 0xac0e743ef87de 0xbe28d802e839f 0x6a2b4c02b0ad1))) (q (q (w 0x98c00d42e185c2 0xc86190801a84c7 0x121a09fc13f0035 0x150400d44878056) (w 0x27f60158ba08a83 0x6a1dec51b0779 0x11fc00d457d8afa 0x56e015815a88ff)) (q (w 0x1a6a056c0ad0035 0xac10f469b8a36 0x161e2c3801a843f 0x6a310c6210035) (w 0x130c00d42d785ae 0x17ee2fd801a8987 0x6a4b8c9710035 0xac233458f8b1e)))))) (q (q (q (q (q (w 0x23e601588f888cf 0x6a181c3030035 0x146c31b4137826e 0x17262e4801a8c6f) (w 0x6a24dc51b0935 0x146c1f846638cc6 0x2dc00d43f18056 0x1c2e385801a816f)) (q (w 0xae28d802b05c5 0x6a171c5eb0035 0x1ffc00d451b8b7e 0x17ae402801a8b7f) (w 0x6a3ffc8150035 0x53400d48059a0e 0x53665c81bc8037 0x1cda3edc7db0e61))) (q (q (w 0x1cbc358871304e6 0x28061ea881e902b 0x37612f80dd07a2 0x16a2502cbef0379) (w 0xd1c1d14a0b897a 0x1c5c2788720941b 0x17d602585f49423 0x16e42db84d90aa9)) (q (w 0x1e2c22889aa8aab 0x29408981288b6f 0x17560be85d4814b 0x16f250ac7f90379) (w 0x158c33f45bd89be 0x286644e81bc942f 0x27fa50ec2a91b15 0x38c04849ff836a)))) (q (q (q (w 0x28861fe83a2943f 0xa4a511c0b10a65 0x7545784a2583aa 0x245e26d89171306) (w 0x6f21b3c3671521 0x13dc0de4a2997c2 0x28b624a83669457 0x136c5168b2b041d)) (q (w 0x28d66aa84ca945b 0xa7251bc7f70379 0xd6c28a429d83da 0xdc4064a3989b2) (w 0x4d4595841f1477 0x26251ec2b309c6 0x237251fc1ff00b2 0xf3c2894a3d947a))) (q (q (w 0x14c4c38023148f 0x4d44bc8097023e 0xacc01b88dd147a 0xf3c1594a4989c6) (w 0x8045048c8f149b 0xdc51f81491492 0x4d446e84e30566 0x8046478bf69493)) (q (w 0x4d446e8037147e 0x3b4011883694a7 0x25e404b811f00a6 0xacc01b813514a6) (w 0xabc27188871492 0x237420e841f147a 0x107415982af079e 0xaba4bcc8dd083e))))) (q (q (q (q (w 0x237420e841f149a 0x2d9c1f5807e9493 0x26404b811f00a6 0x47c6478b70823f) (w 0xacc44380371492 0xabc51e813509c6 0x237420e841f12f2 0xb5616a8800823f)) (q (w 0x1fea0a6c14d0ff5 0x273c39743eb8b36 0x107e6588092883b 0x1e82400c3470b81) (w 0x24d439f49798d16 0x13bc0de49358512 0x273e27481bc89df 0x28aa51ec55f0379))) (q (q (w 0x3644ef4a498ac6 0x294e12f881e93bf 0x1d452bc987106d 0x288416b4a5989c6) (w 0xde42b987df03fa 0x30c1d583af1492 0x5743fd86230092 0x1b1435e86b10c96)) (q (w 0x292601180af019a 0xbac11f89bd0b09 0x192c5e6815b0d8a 0xeac3fd86b10c46) (w 0xbae0578a490046 0x1b540c18dd70d81 0xbac22a46d59022 0x2f340ad86c50daa)))) (q (q (q (w 0x192c35881f51492 0x2122175c0650ff6 0xbac3ce81fd047e 0xeac5e6815b0d8a) (w 0x192c358815d1492 0x2bc01187fb0c46 0x56e06181bc8047 0x178c1a287ed0045)) (q (w 0xdec37f415d8d72 0x28bc1b6807505d7 0x157c35e86c5040e 0xbac4af437b8ac6) (w 0xf1236ac07505d7 0xbaa1e2c6c50452 0x1b041e286d50046 0x1ae45e686b10186))) (q (q (w 0xe5c1bd80d50566 0x188c15582ad06f2 0xbae1d580af0aca 0x49434484050745) (w 0xd0c021804d068e 0xebc0118163068a 0x2bc1d585650c46 0xe6406a82b30d72)) (q (w 0x8e1bb86b7072a 0xebc01183631435 0x2bc1d585650c46 0x8ec429402385d6) (w 0x1fb450d423b9092 0x1f4228823a85d7 0x217410f86c48477 0x8ec10382dd0ff6))))))) (q (q (q (q (q (q (w 0x21bc17587df02ae 0xbf417f82af0716 0x1ae435880c305e6 0x1e5c36080d50566) (w 0xeac2b286230046 0xcfa0abc3af015e 0x572103c0750fda 0xebc311802302ae)) (q (w 0x8e05783ab0aca 0x19406a80c50f8d 0x215a0abc3450046 0x1ef43f0801105fa) (w 0x1bfc4c886208023 0x55c271801082bb 0x2bc01183ab0aca 0x166a008c7fb018a))) (q (q (w 0x8ee391871f0ac6 0x1fec0ae801f0fb5 0xe541238a9b0cf6 0xd8c1598379072e) (w 0x159405783430fda 0x1d411f80d50756 0xbfc17e82f30022 0x1fba0abc157009a)) (q (w 0x222c36e83770fda 0x1b4c33681410d9e 0x159406a801102ae 0x8c05780c50756) (w 0x8e51487fa8023 0x492057c0c31455 0x1c4a0abc043009a 0x2bea0aec6530102)))) (q (q (q (w 0x26c216ec7fb07b6 0x52439c42eb82be 0x461d7801086f7 0x1c4a1cac08b0379) (w 0x1cf2144c9350512 0x29e438d43998f8a 0x196c66283a28757 0xf164e78778875f)) (q (w 0x2372202cbef1429 0xd020abc13502ae 0xf2c3f54621941a 0xe2c00c43ad875a) (w 0x125e24b881e8cdb 0x19b233dc02f0379 0xc22336c2ad0832 0x13e44d043098faa))) (q (q (w 0x37e40de46d58ff6 0x1e76228853e8dff 0x6f23dec2f316b5 0x7a42558139094e) (w 0x116c26085f70c52 0x121c1c7850512c2 0x4e621383a303f2 0xa843fd83db0a41)) (q (w 0x1c5425186c3054a 0x29fc0088da683f3 0x243422dcb5b054b 0x129e0f6829a890f) (w 0x11fa255c2950df9 0x15ca260c44f0faa 0xa841f445058c36 0xe842f542a38546))))) (q (q (q (q (w 0x232421f8605055e 0xa7c14a43e9889e 0xb0c28245218542 0x1d02282c2fb054a) (w 0x243449b45218a42 0x15ce15284cd0a6a 0xbec3f1893d1675 0x167c15145eb8706)) (q (w 0x17de53d893a8547 0x1c54151c2a30d65 0xa7c3d787448c0b 0x113c637461b8542) (w 0x241423081688c53 0xa6a0b4c38305f6 0x237438a869304f6 0x2c0a361c72b0216))) (q (q (w 0x186c3a547af8826 0x17dc1b9854c8c37 0x248407b86b30292 0xe0c3a2872b0fc6) (w 0x1b0a3e2c61b0e82 0xbf443186fd03ee 0x1f14190866f0c0e 0x1d2c1c1861b0e82)) (q (w 0x17dc359461b8e56 0x218c68280f71262 0x267417e886d132a 0x186c3a2872b059a) (w 0x219c3a445f78706 0x13d627a84f10e8e 0x13d419a80730df9 0x1acc150829f009a)))) (q (q (q (w 0x31421a86fc89eb 0x1acc0a484f51332 0x1d044c787450e56 0x12c446a44f58bee) (w 0x4dc33a834704aa 0x1f4c30388930e9e 0x14f41dd8b5b0a6a 0xfa414c82f50e82)) (q (w 0x186c27a838305f6 0x1d1439586b30292 0x107c32a413790ca 0x193401083130632) (w 0x1d04183853f0b8a 0x36433784510772 0x13d43a2870b11a2 0x3dc432861b0d66))) (q (q (w 0x95609b838307ee 0xee44f5831314d9 0x35c4ec853d060e 0x4dc12a86070642) (w 0x13d41c1861b10ca 0xeec3798692826f 0x1cac494855d0212 0x43212ac3fd0e8a)) (q (w 0x3644cc89390832 0x4dc27a83830c0e 0x15c209bc13704aa 0x18143a142558806) (w 0x2e2416b4137826e 0x13dc37e43078a86 0x166438a43198e8e 0x158c18c81bd026e)))))) (q (q (q (q (q (w 0x181a18cc1370e8e 0x6dc41d8461110a 0x1d3c05382a5125e 0xc6409b81bd0abe) (w 0x4de151874305f6 0x3140088d711241 0x1cac3598149026e 0x4de15187430e8a)) (q (w 0x4dc27685050e95 0x1c5418c82a30e86 0xbd44d983f6826f 0x1acc09b85208547) (w 0xa943d9883a826f 0x4dc0fc87488633 0x12ac3a041378dfa 0xa7c35981370186))) (q (q (w 0x6340e941378542 0x7e622789f1042a 0xa7e09b80c71785 0x1452150c019060d) (w 0x2cf45044307910e 0x13542698b5b1ab2 0x124412e89f687d3 0x636248818d13e2)) (q (w 0x35e2038c0710a35 0x1cfc39880dd0566 0x1cb4268873907d2 0x107e26b8b5b054a) (w 0x2cd459d848f1295 0x11843e0869088c3 0x107c3978e070da6 0x1c4c1f486b11336)))) (q (q (q (w 0x1c45ad82a5158a 0x63450486fb09ae 0x76c280407187d2 0x220439c847b0e62) (w 0x12f41528cd90b12 0x1c412c83e90e7e 0x76c15985c080e3 0x133c18b831d1076)) (q (w 0xeec5ad83d10e62 0x754102407180e2 0x166408d401d803a 0x2d8a08dc7fb0186) (w 0x64416a837716b2 0x4320c6cac511a2 0x152a12cc3f9151a 0xfa61c383b9056e))) (q (q (w 0x2d3a20fc2fb10c5 0x19a4210446186c6 0x6de06b81b68843 0x5bc02689050115) (w 0x24fc1dc80b10592 0x1fdc0dc83831332 0xabc23f8a68809b 0xb240c887ce8957)) (q (w 0x13d64e5816c89af 0x23fc269888f05f2 0x135c227846b0956 0xe1c2fd84c485f3) (w 0xed2280c44f0016 0x11fc255852186f2 0x6c4049814e8957 0x258c00681f908e6))))) (q (q (q (q (w 0x1fec65c844f11d6 0xa2462e81ae8363 0x259411989030bea 0x8545d585310306) (w 0x32e44b781b102fa 0x10428487fb099e 0x6fc447831d14c6 0x14040b6804b009e)) (q (w 0x23fc0da82ad09ae 0x32027c44f0956 0x6fc2278a271356 0x13c22784ab11fe) (w 0x23fc26b84f505f2 0x1cba027c44f0956 0x111a0b6c7311612 0x326409741af818a))) (q (q (w 0x2c320d8c1370266 0x37240de41f98672 0x8ce44b8130842b 0xbe60d58b0d17bd) (w 0x5ba0fcc1f91225 0xce62b1853f1396 0x4ba239c8cb155d 0x5044e88263129a)) (q (w 0x187c06287390d82 0x5066f980d50d02 0x1a0425883c10b75 0xabc3e98943073a) (w 0x20fc482877905ea 0x26143cf8971127e 0x1ce408b8ce113a2 0x5066f98d6d0282)))) (q (q (q (w 0xcf41d880750c9d 0x10dc4974345868a 0xf0616187ca873b 0x37cc08b84391b59) (w 0x2cc05880ab19c2 0xf8c6cf857c886f 0x14ca255c437037a 0xa0c2ec85390a3a)) (q (w 0x24141fe87a1171e 0x2d6c0de82f504b2 0x2c25583b5127e 0x1c8c05980b10156) (w 0x1b0408486a10ef2 0x253c3fd4259886e 0x1c8c350868d140e 0x1ce427281090d82))) (q (q (w 0xf4412c42838212 0x96605583e312e2 0x45c21bc07d0ef1 0x11440038259037a) (w 0x6f212cc7b913b2 0xdcc19644ab9be6 0xbec3f184130966 0x12ac3fc87b11aba)) (q (w 0x139412c856308a6 0x1b0405980f70e72 0x153212cc78d0212 0x114431587e30636) (w 0x2ac29f89710a96 0x2412055c0b30162 0x1de2058c3e905f6 0x4f635086c1027a))))))))) (q (q (q (q (q (q (q (q (w 0x157412cc28304b1 0xe1430f85ca8507 0x1572209c2590016 0x104e20982591b42) (w 0x1a82255c6ed0e71 0x1a5c3fd44b18d1a 0x13d62e187fa89cb 0x1eb427a8079174d)) (q (w 0x1fec12c800b000e 0x2862272c4e50e46 0x13d61418df30826 0x4f4280c94d0ba1) (w 0x19422982b916c6 0xbec5d38d6712fa 0xdfc27287ed09ea 0x4f614182590016))) (q (q (w 0x4f431b89211431 0x4f6209828304b2 0x53212cc4350ff5 0xa0c6f9813d0826) (w 0x53620587fa827b 0xa0e39c827d0e45 0x2e621bfc8090ff5 0x1d6a0e3c2e9038e)) (q (w 0x4f43b587a3191a 0x1de436087390292 0x1c03e87230ff6 0xf4449444138ef2) (w 0xa0e14187a089cb 0x25e2209c4e50825 0x85c09e876b1016 0x1de436087390292)))) (q (q (q (w 0x139649483bb070e 0x10e43d0828304a9 0x504272879f1b5a 0x4f43b5838701ae) (w 0x1b0439c8149042e 0x17b2141c4130ef2 0x4dc3064413826e 0xa9e09b82a689cb)) (q (w 0x184a27ac1370c11 0x4dc111451d826e 0x40609b81008447 0x30ba0b2c13702c9) (w 0x4dc63245bb826e 0x132609b84c88b87 0xa2e2c1371371 0x4dc0e74003826e))) (q (q (w 0x4de09b8138839f 0x12a209cc9fd0f41 0x99438644a989e2 0xa9444189b689e3) (w 0x10de1e884368b97 0x1ac43988067026d 0x4de27686530e6e 0x218a2e8c68d0d21)) (q (w 0xd6432845ed85fa 0x11417e87b48beb 0x376439145f78bda 0x175c18d89308bf7) (w 0x17b408583830016 0xb8c12189388c0b 0x175c2fb8605055e 0x17b41c1800b0216))))) (q (q (q (q (w 0x1e5c1c988e885c7 0x56a1c9c2c3054a 0x1fea2f6c7fb17c2 0xe4c2f645f797c2) (w 0xbf449e89948bdb 0x5160a287fa8c0b 0x197430286bd112e 0xb8c2f685630e6a)) (q (w 0x1ae22f6c393133a 0x114a302c65b0816 0xb8c2f686a30726 0x17b63d6829a8727) (w 0x158c49787a91b41 0x1e32303c04505fa 0x181c0e28a2b125e 0xe4c17180c305fa))) (q (q (w 0x2422303c7fb008a 0x24bc39a46098eba 0x1c4c39f86090ac6 0xb8c17e86070e72) (w 0x181e46e80450726 0x1c8c35086df0cc1 0xa6c0ae46098e72 0x1fec3d6860909da)) (q (w 0xa2446e839300ea 0xd120aec6070d06 0xbf442a82a9056e 0x181e407833c868b) (w 0xd140088995056e 0x5761c9815d05fa 0x4441f8c770c0d 0xbf41fd83f90f86)))) (q (q (q (w 0xb6c1d8434582ba 0x256441f82b70686 0x17b409b87388727 0x236c3f68ac904ea) (w 0x24c43da832d068e 0xe4c1f9837711ba 0xbf4497845318de 0x42c3fd815d05c6)) (q (w 0x6f209bc345008a 0x31bc5f0415d935e 0x30d46e142e38ff6 0x2a3409b8171026e) (w 0xd161c183f685fb 0x1cfa1c9c02d01d1 0xfee363877f0292 0xcd22f6c9fb0645))) (q (q (w 0xd1c44943359086 0x133c0c3856e8c0f 0x32244b0418786b6 0x182640987a68adf) (w 0x6f2306cc970379 0xfbc207461390e2 0x255439b43ef90ba 0x30e417d82fc881f)) (q (w 0xd8c45489868c37 0xdec360461f8cfa 0x138c30f83d306f7 0x187c425887c8c3f) (w 0x110622087128c3f 0x7aa31bcbbd03a5 0xd3432141eb8306 0xa9450e862a8c9f)))))) (q (q (q (q (q (w 0x19562b188208c57 0x19a62d88b5b145d 0x2ee24480bb0569 0x19d62d88b5b19b1) (w 0x1a0e3a884eb0ed5 0x19d633a822f0cd1 0x6f2349c0f70c99 0x2cac2aa46a19376)) (q (w 0x17b43ab4555851a 0x1ace1008cf68d47 0xcc41d183dd0261 0xf0c26443dd869a) (w 0x249c1d18431077e 0x7dc28343bf869a 0x10c6236872e8787 0x8b2236c8e70ff5))) (q (q (w 0x13ea116c0d3005a 0xf2426144c9908a 0x5de23e81768d87 0xa92276c4ed08c9) (w 0x2d8a1d6c447075a 0xe1c51146ed85ee 0x1c366c381bc8dfb 0x25e04b831f011d)) (q (w 0x13620b804f0099 0x1f4a38ac4511119 0x219415984e30726 0xe4e3858977026a) (w 0x25dc1c98a4d1675 0x157c33d439391ba 0xe4c1e884fb0cf7 0x1dc43e87fb09f2)))) (q (q (q (w 0x23743e9805b0122 0x138c159802d026a 0x69c0ea80088727 0x22da385c0990252) (w 0x1641578009057e 0x32b404842bf80b6 0x3b407980c1057e 0x34c0168393045a)) (q (w 0x4d415988dd09c6 0x138c09a8a4e8727 0x30415f472b8566 0xb411680f301da) (w 0x1cac15980d309c6 0x1dd215fc8dd026a 0x874004472b922a 0x2640698a3f0402))) (q (q (w 0x1f4c02d8135005a 0x1d0615f84e311ba 0x36dc37f87d10881 0x14b439588ff0ac2) (w 0x92410281c10fea 0x44c052870b03aa 0x9c0128007000a 0x1dc43e87fb09f2)) (q (w 0x4d404880990a46 0x1b2c27188dd00b6 0x2c540a9866d0e82 0x13ec0698393000e) (w 0x24403b809907a2 0x1f4c02d8135005a 0xacc15f84e311ba 0x138c01682b282a7))))) (q (q (q (q (w 0x24b425b8db68383 0x3a41a385b907f6 0x75468f81ed063a 0x8b407981a70012) (w 0x32b407882af012e 0x3b406088870956 0x237415981c101a6 0x19b409a84e302a6)) (q (w 0x1c0788a0f055e 0x34c07680c10fda 0x237415981c1026a 0x5da074c15309c6) (w 0xb2404b872b03da 0x7041a38135004e 0x21f43e983d109f6 0xf2c44384ab0fda))) (q (q (w 0x54c27182b301d2 0x5de24982b281db 0x88420b83831055 0x12ac1e884fb0fa6) (w 0xacc07483cb110e 0x35ca116c15309c6 0x11242548be905d2 0x5ec01284a108ea)) (q (w 0x12fc5128293012e 0x13c0928db7017e 0x70409a838b0226 0xc7c1e882db11ba) (w 0x221c25587ed10fa 0x141fd84e30796 0x16cc116872b009a 0x1c0a987b3063a)))) (q (q (q (w 0x3a43e980ed02ee 0x2192012c2b301a6 0x1cac0268025147a 0x3b40bb85b3045a) (w 0xf4427d87b301a6 0x13ac3e9831d0fd2 0x1fb443e88870956 0x138c15980e90796)) (q (w 0x63c124402582a6 0x1d32026c2b301a6 0x14ac02640978a52 0x297c39582c90772) (w 0x24089812501ca 0x25942ac828f10ca 0x4d401285390462 0x34c46e8007000a))) (q (q (w 0xf4427d87b30776 0x12ac3e9831f0fd2 0xacc07483cb110e 0x2192003c15309c6) (w 0x13ac00380a50cf6 0x1fa418f887d0956 0x1f4c27d88870fda 0x3a43d983d10796)) (q (w 0x54c15988dd09c6 0xfd2003c135000a 0x295a004c3850212 0x237400380091666) (w 0x1364258464804b 0x4dc284887d08f2 0x1c52b810b004a 0x322c39540d391ba))))))) (q (q (q (q (q (q (w 0x34c2af856309f6 0x2cec09b810b0a12 0x2374159800714ae 0x1f4c28940d3804a) (w 0x34c06780b91676 0x237415980250832 0x20f41fd402589c6 0x34e46e83850212)) (q (w 0x23c0d380d501e5 0x1f4c157800d006e 0xbdc05f80c119b6 0x14c0ab810b0092) (w 0x34c1fd8a570836 0x23741598007026a 0x2892072c02509c6 0x14c1758129017e))) (q (q (w 0x23c1698bbb01d3 0x1f4c15780370122 0x14c02482f719da 0x138c46e82b3026a) (w 0x28ec59d408f8b42 0x89c44c40ed8832 0xe144ae80ed024e 0x4d40478a570172)) (q (w 0x138c46e82b3000e 0x42452b408f8b42 0x94072808f0216 0xe2012c00711ba) (w 0xe604880950352 0x1aba047c93f055d 0xe2a072c68f0276 0xab418d831f0972)))) (q (q (q (w 0x3041758a5681db 0x3b4157842103be 0x138c46e8007026a 0x1ab2089c2b301aa) (w 0x279427d88450666 0xe2c15683690ff6 0x36dc02781130166 0xd1c2d0827d15ee)) (q (w 0x21f4012845d08f2 0xb4c00382cb0562 0x44e1d482b301aa 0x16b415688fb06d1) (w 0x2cc38041278716 0x49c02741298876 0xa3c146800c824f 0x54e57b8db68277))) (q (q (w 0xfec5958129024e 0xd1c09a83a90226 0x9422e84e311ba 0x1c16582b110fa) (w 0x44e15980d505a6 0x21f4012861d08b9 0x13ac2bb41278562 0x36dc02784ab0253)) (q (w 0xf4444384fb024e 0x35408983b50796 0x9422e84e30566 0xb4c00382cb10fa) (w 0x3b4059838a8227 0xba425f84ac81db 0xfec22e804f1b6e 0x13ec25582210e56))))) (q (q (q (q (w 0x10da093c2b307a2 0x13ec003872b0442 0x1f920bbc2b307a2 0x49c0bb85b30a4e) (w 0x237409a83b901da 0x221c3d983d1079e 0x1f4c18e83cb09c6 0x11e401280d50566)) (q (w 0x3b6159811310fa 0x2902093c3790761 0x3b6159811301da 0xabc18d88bb0249) (w 0x4d421d8513010e 0x1bea043c0b9019e 0x21f41a382b10666 0x2cc1dc80ed0d62))) (q (q (w 0x1f4c3d9831f024a 0x4d406780b9010e 0x21e27188dd0566 0x1cc4089c84f1315) (w 0x227a0bbc2b307a2 0x884395418f8dce 0xdbc4f741a989f6 0x10c40bb81a9031e)) (q (w 0x221c39c86b1004a 0xf3c271887d01da 0x54a0bbc2b307a2 0x21f422e8153911e) (w 0x5dc15882cb0226 0xf443f487d3063a 0x941598347079e 0x221c39c873110fa)))) (q (q (q (w 0x44e00380ed09c6 0x54c012838b137d 0xb2c1578313063a 0xacc1a382b105a6) (w 0x21c012887d08ba 0x44c5208113000e 0x279c19140878566 0x284c37741138e56)) (q (w 0x54e35884790566 0x4ec01a82010df1 0x237c0a9840307f6 0xacc09a810f024a) (w 0x14c012873108ba 0x138c46e800714ae 0x36dc30f857682a7 0x47c47283e709f6))) (q (q (w 0x1cc422e815307fa 0x47e35880250862 0x47a0a9c61f1b91 0xf2c43e8113089a) (w 0x44e46e82b30182 0x44c08fc0d50b1d 0x21c15582ad06d2 0x47a043c2b301da)) (q (w 0x273c1bd40ed8ac6 0xacc152872b01da 0x47e2a285328227 0x44c1e2417786f2) (w 0x1f4c152872b01da 0x138c1ae83630fda 0xed2043c0870566 0x1b940de40ed870e)))))) (q (q (q (q (q (w 0x44e39584fb0ac2 0x1cc20c7c4ef1b6d 0x14ec24185a504fa 0x257c11284aa8353) (w 0x345958cdf07f6 0x6646db8035006e 0xacc09a807514a2 0x7061fe84e311ba)) (q (w 0x70452b80cf01d9 0xf440038019100a 0x98400740ed8566 0x2e422680ef1556) (w 0x2102007c3d1019e 0x14454b855304c2 0x3c52b8a510382 0x2524595833b1942))) (q (q (w 0xf4427188dd000e 0x3e07681350566 0x20340c4c0d50311 0x3c09082a9006e) (w 0x138c46e800701da 0x3e09a82b307a2 0x27b2076c0070311 0x2e4226849f0a26)) (q (w 0x237400380ed019e 0x3b615983d109c6 0xed415780b319c5 0x48606780b9089a) (w 0x48452b8a51031d 0x1c2b180ed1292 0xf4439584e311ba 0x44c09a800f0566)))) (q (q (q (w 0xaba076c025010e 0xc140ec80c1010a 0x2894074800d025a 0x66404a8035006e) (w 0x4d452b8a5900a6 0x21627188dd0566 0x62606783e90241 0xbac51288df0129)) (q (w 0x3a20c7c053021e 0xb6404c809111be 0x14c06a83b70596 0x20140c48a57010a) (w 0x1c00780ed05ae 0xf4427188dd004a 0x44c09a80870566 0x289403f8094801f))) (q (q (w 0x3bc05981230456 0x21c0038135076a 0x21605c80cf0016 0xf4427d84450ff5) (w 0xc6443e8019010a 0xabc1fd805b062a 0x3c22680251656 0xc9c25e84ac810b)) (q (w 0xc2c076c2e90167 0x1174005857d1b6e 0x13ec43e86d510fa 0xf44503847908ba) (w 0x21402d8121024a 0x9409a8a47055e 0x3c22680cf010e 0x21646e84e30172))))) (q (q (q (q (w 0x132405cc3d51295 0xfec23c827d07fa 0xa9400c88f51656 0x33e46e800f004a) (w 0x54c05c857709f5 0x23d459580cf0e62 0x117446e80850032 0x2e600782a5004a)) (q (w 0x63a067c25f1401 0x3bc087822b0276 0x2a641da838b0182 0x21c012813501aa) (w 0x21452b84e311ba 0x49a089c0b9000e 0x2cc1574121933e 0x8c411580ef0242))) (q (q (w 0x7546db800d05d2 0x2544338035006e 0x43c46f804b0122 0x21c09a812502ae) (w 0x21f4012845d08f2 0x295c029800f054a 0x138c46e8007010a 0x36da059c1130172)) (q (w 0x11c3fd88671946 0x2440f680650092 0x21c09a80df0132 0x3c152887d08f2) (w 0x1c0428a5700a6 0x2374059811309c6 0x2640d380f281bf 0x127404a4099806a)))) (q (q (q (w 0x4ec0068a2503ba 0xedc15e82af0132 0x3c043813501be 0x1c0428a5700a6) (w 0x30405f80b909c6 0x33a204cc8dd0166 0xdc00682af03b2 0x237c0488095006a)) (q (w 0x2fc06080991206 0x295c02980b90166 0x1c09a88dd09c6 0x2560428087004a) (w 0x240c09688df143d 0x26627188dd026a 0x28c418c86d510f9 0x641e884fb079e))) (q (q (w 0x21c04c8a310632 0x9422e83cf001e 0x1c0428a5700a6 0x26604a84e311ba) (w 0xff4595884507f5 0x316c6db40b391ba 0x69407484bd09a6 0x11e409a80b3064e)) (q (w 0x2ce27188dd00a6 0x219c0d28de91b6d 0x21f43fd80b30032 0x2964024804711be) (w 0x11e4007808700ca 0xf3c157802508ba 0x295c1e884fb0796 0x138c46e8007010a)))))))) (q (q (q (q (q (q (q (w 0x12604c8275012a 0x13c0ab80ed1b6d 0x2374029845d0032 0x6a205cc87d09c6) (w 0x55c19340c1897a 0x37e27188dd00a6 0x28c408e80b30ff5 0xfec05c80c101be)) (q (w 0xd407080e30276 0x12423b809110fa 0x13ec029809904ea 0x11e422e8a57055e) (w 0xf3c1e888dd09c6 0x4d404280950796 0x3c0438025000e 0x39468e400f8566))) (q (q (w 0x295a012c02f0b32 0x16740698db704c6 0x237423c80970b26 0x1e003800f004a) (w 0x13c2007c4d31129 0x23041dc4025923a 0x109c32f4035876e 0x33641178a2e8093)) (q (w 0xb5c413885c80a7 0x21e20d8698810b 0x2202048c44f03f1 0x2562e687fb104a) (w 0xdf204bc77b0ef1 0x9d42f2409988f6 0x2e63e687628167 0xa72060c13d0c71)))) (q (q (q (w 0x208439440d38496 0x38661f851681bf 0x25aa071ccc70e4d 0x1cc4b540e591ba) (w 0x80a074c8dd0ff6 0x2e0c596855702fa 0x3b6266897f0066 0xa3c14d80eb1765)) (q (w 0x3ae0768275051a 0x157c3b784fb01c5 0x83c4888bbc81c7 0x27ec07181bc81e7) (w 0x1fd4158829481c7 0x189c10789c9091a 0x41c390801905d2 0xca404887fb01d2))) (q (q (w 0x1fec039813101c6 0x19444c087d2821f 0x1c841748499084a 0x6413a80d5009e) (w 0x1c9c201856b1232 0x2e421881071af6 0x4c42e3832901ee 0x3a43fd8073021e)) (q (w 0x24451b411381c6 0x43c64d411d8652 0x1442087c0070226 0x1cc2248b251172) (w 0x1fec0dd848d13ae 0x189c10787691a9e 0x44e19480190122 0x7bc2168a331071))))) (q (q (q (q (w 0x1da40dd81e703e2 0x1fec03988a3009e 0x9f42b58409081a 0x1c6419481130ee2) (w 0x1cbc08e81138ede 0x38c087876308ba 0x1cbc0898c9b01d2 0x38c087876308ba)) (q (w 0x15dc39340e381d2 0x1dbc4fa867881d3 0x38e42580e2821f 0x1c9a089c9fb0d41) (w 0x1940d7411d947a 0x48e346888b0243 0x1cf409180eb0d49 0x38c089811d0aee))) (q (q (w 0x15dc3af40eb93f6 0x20c052411381c6 0x31442868a1b00b6 0xd8c16189d31afe) (w 0x2964fd811c8107 0x35fc092c275094d 0x33c46ca83630106 0x157c3cc81230d4a)) (q (w 0x19fc42787fb08aa 0x115408989d7014a 0x28c418c408381d6 0x29615285731646) (w 0x3ae4fd80e30d41 0x1df43d389530549 0x19fc06f41138abe 0x20e04180eb0226)))) (q (q (q (w 0x11a457a81250ad9 0xeec6a98a4111ea 0x9d407640df83f2 0x78c082829b0d2a) (w 0x1fec3a9872d100e 0x22b4396808301be 0x1fea06fc0e30ea6 0x20c06f80eb924a)) (q (w 0x1c82076c0a501bf 0x1c1c16e411387b6 0x44c161843300ca 0x37e06f808301da) (w 0xa941dd868b0e35 0x37c04a80ed8e52 0x5fc09841138106 0x194699412386c6))) (q (q (w 0x1fec40481230686 0x26da091c2c3020e 0x194c1b7867d0e1e 0x1cc439f8bb902da) (w 0x41c4fd81230df6 0xdfc3cd41238b9a 0x44c09183db0e6e 0x20c06f80950b9a)) (q (w 0xde44ea84388107 0x11a442682ae81bf 0x2182089c167057a 0x131c5ef82af03fe) (w 0x221c089861513ae 0x189c5de411381be 0x10f44d64123841e 0x22b438b872d01ca)))))) (q (q (q (q (q (w 0x39607187fb1b56 0x2f7a092c8010ea5 0x83c31381250d66 0x33c432b801901ca) (w 0x2443ac87fb0e5a 0xeec07180830e2e 0x1fec67886570226 0x2443ac87170e5a)) (q (w 0x1fd2048c0e30106 0x1bcc31d40e5891a 0x2ae403b883717e6 0xb0c4e985e30686) (w 0x25b2089c2a50776 0x236c4a3813f03ba 0x5ac408412786b6 0x2ae403b8123025b))) (q (q (w 0x274c2f183430226 0x1e8c2a084c1024e 0xb0c07282a5033a 0x2ae403b86d28227) (w 0x49c4e985e30686 0x3942a084c10226 0xa9416187a3033a 0x4d62da8a8e824f)) (q (w 0x2460488083024d 0x1d4c3b0891f0ad5 0x1d8413e875f06fe 0x24407187170e5a) (w 0x1f5423f82a48277 0x3b409d4153889e 0xb0c25d40918122 0x2a0c3d5862e81db)))) (q (q (q (w 0x236c1bc89b7018a 0x55e08380ed06c6 0xd8c3298bb90e61 0x54c3fd80ed02ae) (w 0x20e04880830276 0x2943b483db0055 0x38c04187510ede 0x38c0418751024e)) (q (w 0xf2c03d89328123 0xb0c08783ad0fa6 0x1ee38c827d054a 0x1fec03d87d10ed1) (w 0x1c643b8876f0abe 0x79c230897a80f7 0xd0c2f180650dba 0xeec3b185e90ff6))) (q (q (w 0x1cbc15282c30f46 0x54c3b483db0ede 0x54c3b487fb0376 0x38c3a8809100f6) (w 0x1c041872f0e32 0x1c9c094872280f7 0x87a041c7190e2e 0x38e3fd80919972)) (q (w 0x331c3ad89bb07d5 0x49e2af8196821f 0x1d8c094c34d01c5 0x27ec3a8876f0ed6) (w 0x27ec03d8083021e 0x43e34181bc8107 0x3a209dc0cb0ff5 0x1ec38c872307a6))))) (q (q (q (q (w 0x54e1b9889a81d3 0x111c49782ff1b19 0xa422a8c2d02af 0x20c03d855f0ede) (w 0x55c014416781d2 0x19fc44e8c2d0053 0x59c074808300f6 0xf4c0b383f08107)) (q (w 0x1c03d80830ed6 0x27ec3ae81bc8107 0x20c427807b0e72 0x3a666387228107) (w 0x1ec3ad807b0ed6 0x1c9c094871a82af 0x1d7a094c5c70e2e 0x331c0944167998e))) (q (q (w 0x844209860282db 0x1b4139824f013a 0x13c3ac87fb03ee 0x10cc4458015018a) (w 0x4a40b3816d0dae 0x1d8c40d80e2802b 0x562e380150ede 0x1fec69a80311b79)) (q (w 0x5438d834d0276 0x54275867f09d6 0xc46d583ea8063 0x99c3fd4031802a) (w 0x1d4438c810f00db 0x20c03d80150062 0x31401a401582ae 0xb0c2198a8300ca)))) (q (q (q (w 0xc639186350ef2 0x178c32880770d9d 0x87c1a383590686 0x1c6c16187a30ff6) (w 0xd62e680c30e4e 0x1ec22783c10549 0x1ff204ec0150106 0xd43be83990242)) (q (w 0x1ec04180150062 0x10c095869881c7 0xe7413a827b060a 0xe7c032829b125e) (w 0x1ecc31787ed0866 0x1fec1a381f704a6 0xa9416187a301da 0xc401a809d01c6))) (q (q (w 0xc600a808300f6 0xd0c32c80770db9 0x87c1a383590bc6 0xb0c3d187630ff6) (w 0x1734018876f0ed6 0x54061808300f6 0xbfc475892e8063 0xa0c22784010c72)) (q (w 0xd42ca8794806b 0x20c03d83eb0186 0x5601880150186 0x1c4c3978c8d0df5) (w 0x1cc2018c0150e5a 0x10cc032844714f6 0x10e613873e806b 0x1c4c21880350e5d))))))) (q (q (q (w 0x560038031002a 0x632018c0f90299 0x288459a863d0d26 0x190c1c280310d4a) (w 0x1c9c3be8665069e 0x6f42af89bb1b2a 0x282c25b4031802a 0x11c59a830107fa)) (q (w 0x10341d1403580fe 0x17140e740778692 0x1ee03b824d0be2 0x1641368ced110d) (w 0x1f0c453405982be 0xa6a03fc41b099a 0x104c621824d1486 0x1f4a041c27d0192))) (q (q (w 0xdc0778b6305ea 0x87412b8037817e 0x57c01a80591766 0x9f404186850366) (w 0x4cc062807f0f4e 0x40c07f86a5031a 0x1bc43c380f701f2 0x1cc098855f0ff6)) (w 0x157c4dd87270ff6 0x18c031002a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,36271648864107700828045351),(1,123615579857358102141861919),(3,33),(4,990912328102027411),(6,98967590600843),(7,9335174026811630264434),(8,14161666199),(10,136354945777695),(11,88860106484765013867577384),(12,121510666289266),(13,1121525515335147634),(14,4868293348386008226625727820341388),(15,1117019161760940129),(17,128658296488054),(18,8634058124470977691695),(20,74962256311735309334331507),(21,128650981564526),(23,10537099379),(24,2765620475870267177097727875265208687870083103),(25,1139543212648005808),(26,4766908536860822178068979547848764),(27,319901816254478317456547294232722122350729),(28,515043508537341656271311437958),(30,9335174030110903435477),(33,76166496081821336859009071),(36,70727473618714073590595616),(38,64878904205371),(39,129208119640178),(40,936862535705043083),(41,1121528813870317749),(44,596753294007457792766359249038),(46,1139523417747366029),(47,9334975834338937225364),(48,1058466322848489614),(49,941365585442832528),(53,1139547611097399374),(54,37178638273130614130737183),(56,1121526615115620416),(59,563003285037490208),(61,170157800778005888907665418252958143086617),(62,1117024664419352673),(64,76171181775499037560397841),(65,1393932698656106566027065400805656793813499914),(66,9335174024612539990130),(67,1139532216457232412),(68,66498631664601462463430801),(69,16913350779),(70,9335174025161289031864),(71,116562327077014),(72,39881018352019772192298728357137604640),(74,9298140911125527789599),(75,8855000158114926780448),(76,8596691698438227107887),(77,62870636653080970997645448),(80,1121528813870252205),(81,9298280541962477576307),(82,9335137998015349514355),(83,16711803015),(84,954879131560116373),(85,8486488647446805201010),(86,1058466318552809536),(87,113807373164591),(88,5132031531063651993603050761773170),(89,103911432658976),(90,9187451442237694853270),(91,8671005656366835449920),(92,119853210132507),(93,76171514199764861501964403),(94,73751411801025943633633427),(96,1080984316354281584),(97,1695867),(101,67078128787503),(102,126452830773345),(103,136904701575321),(105,101716704370720),(109,9335174030109896728654),(110,16712073369),(111,139102718173298),(112,72846340857849055340355616),(114,132506654916777),(115,1135044009322422387),(116,8854941608571931197471),(117,15705161839),(120,13490135175),(121,76473450484243144698560669),(122,977343248056573984),(125,119857236664347),(126,70730204155692639543099472),(128,14942272545964605792262),(130,436899197540114461),(136,9187577553474769535182),(137,76473450461720197886525505),(139,2039931),(141,554005978232905754),(142,1116959785515597882),(143,1121513419297931378),(145,76473450443706896271777906),(146,941365577724313632),(147,549505682711126095),(150,8523413689378851078278),(151,17594266632214),(152,17594266632206),(153,17594266599438),(154,8634071641874446803142),(155,14698537099),(156,76171181577333509278269472),(157,8188248143),(158,131956093378672),(159,626464158805286995980201558130),(160,16107135088),(161,1080917242319331386),(162,35736208490513),(163,436875004458778641),(165,8255332382),(167,8855364976076042657834),(168,1139543210903052318),(169,594276810720540463993266102298),(170,1121525514530136267),(172,1117021364273741935),(173,13892501614),(174,1117019159613300846),(178,255045873156951779398740230154),(179,74961001415147364190257183),(180,1139539913039536242),(181,91819019944070),(183,98416089710726),(184,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,136903493304434),(188,74962293205176722878677106),(192,684615867199586352),(194,544988887132012576),(195,132506923425997),(198,8671010166564472438919),(201,126455112851590),(202,18278953995427402691493735433433858082),(205,1139539913509396685),(206,9335137988668561154249),(207,9187577559522083487950),(208,1121523315976634537),(209,8670956116774760267930),(213,1139543212648169641),(214,9187514495381257126038),(216,122407096755090495409217558),(217,1085494515131949201),(219,127008291545235),(220,15704932475),(222,8188248174),(226,549504033309073455),(227,60482389129095748591603422652600541260),(228,1085495068377948360),(229,1058466322848080019),(232,9298212975323011842144),(233,1058470170803470504),(235,72543223819644666194804872),(237,1080977166776803392),(239,14497259667),(240,36874451373274354178801679),(245,752161614064861198),(252,9335137998015014060238),(253,9187523510829668040902),(254,9298239956231529955358),(259,7822351843439678726283),(260,355820107844632593),(262,9187523510829668040905),(263,1139543211641249949),(266,1053955570690605120),(267,12013690994),(268,98968060182643),(269,9187564045425672847533),(270,6678442016945168629896),(271,2474753587291223978450729214271520),(273,20771662185251023817211120256314605640),(276,1116976274834137118),(281,8486204891525504294926),(282,465519862226156918735029534860),(284,85214298890254),(285,8855473050372807278639),(297,299617459219596615550576746528),(298,2535603294399629557336618230349855),(300,43432857034774),(301,1062978718233239690),(305,1058466319492538482),(306,128656685785184),(307,304567404733485990960005644319),(311,1135035762783256687),(321,131951261270128),(324,16912711741),(325,544759813722319172255359426574),(328,62126769504288),(331,995348849868939296),(332,1058466873409732722),(333,35738154827808),(335,15089589791725851959306),(336,9335174030110030938226),(337,581898317464809291229072408714),(338,15503917263),(339,1805998431794724936),(346,76171514199765411257778348),(349,1085481323139809415),(352,1121524415823773900),(355,4665493988480298377269181057196064),(358,132505044328587),(362,127008157278374),(363,1139547609688113266),(367,435805674616520401644369838214),(368,120405583872089),(369,1035952173807689839),(370,98416425255046),(374,12175328519691929477130),(380,626470506329994821431278796878),(382,8670960626971927199878),(385,1121528813869990002),(387,1085497266796888209),(388,1085496717980836020),(396,127008425763018),(400,128656753188978),(401,67077927714919),(402,9298244509318241714317),(405,136904701657289),(406,1067469673812541582),(407,9335174031760506552529),(408,495439944778072078),(409,360331405596942367),(410,5111746641949638961770324522426382),(411,986403230916870298),(412,8338914685510407348327),(418,120960977158258),(424,131955220938833),(434,72845344589573134576918664),(435,8892393620596902437009),(441,78617229123610),(442,136905574113449),(444,14295916658),(446,4169432588351288385583),(448,117112149532786),(449,14698569842),(452,120410684416114),(454,4169401058206027358240),(458,138554169540718),(465,53332488618016),(469,563002734341914656),(471,9298140877038586953744),(473,927773411223265306),(478,76171514199764863985188979),(479,20605326109424016363271511973206163481),(481,4169459613797343305775),(483,120960977133715),(491,1117019159613259840),(494,279807697917613565728107257870),(497,1117024664419229808),(498,74962256181087482048905248),(502,9187564043223227007144),(503,76473745650164371559727218),(512,127008761307271),(514,1080992568865374323),(515,127558852739270),(517,211686776753045521),(519,128647155802155),(521,1823976541990764550),(526,65890515934622652018720782),(527,1058466322848104562),(533,37783138157505163148353567),(535,3579078210303484485654),(536,119851062648859),(537,409860003831472142),(538,355810211233259542),(542,927827290380279867),(543,1085496717980950733),(545,436899747295928352),(549,981870482821472278),(551,129208120270962),(552,15705358563),(553,15436898419),(554,15705333875),(555,508960089509019662),(557,136904701501644),(562,64878904459323),(563,71032730740470035249758256),(565,139103389261938),(566,981837500626984992),(567,1139547610090717298),(569,127007083249814),(571,1040448076048302222),(572,475169),(575,1058472920589369458),(578,990912325082046578),(579,136905372786895),(581,132506655064265),(587,1121528810715816089),(589,136896916078695),(591,1035943376841785478),(594,139104932921525),(599,9335174016363585175666),(600,72541305065464343868727310),(609,136903694917746),(610,76171477279255118197964914),(611,132506655146185),(613,53332488683552),(619,129208119517298),(622,914297800673083418),(624,9335174029561348718773),(626,1787984033285242952),(627,131957100494959),(630,531487985532100655),(634,1747451636638908488),(637,16643981345),(639,76473561187229983072297136),(640,1080949679992340494),(641,508967238281003056),(642,1085496718316495055),(643,508967238012370992),(652,9187577554025263595730),(653,136902889504882),(654,1837523629186318408),(656,118761551216754),(658,977349845126225949),(659,134705409843314),(661,134704335839346),(663,9335169526510470668403),(664,134155586650226),(665,134154512908402),(666,1139543212648243404),(667,124258908258418),(670,126458535723155),(671,124259512238194),(673,139104933027954),(674,136905641074802),(675,136905640812658),(676,139104664330354),(677,1035941174060408946),(678,1058466322915647630),(682,1139543210299138205),(685,1135041810433212531),(686,120406859210866),(690,14497210503),(692,85768349810705),(693,37783396511001936975593504),(695,294663885563072229661584252942),(696,2535603294399629561840217857720351),(698,1053963273782313099),(707,75264635327072511286501490),(709,8523382166934332252302),(710,16912441459),(711,117108257243250),(712,5050916748228279694518374927654944),(715,4612194984014522097711),(717,67078129066031),(721,126458669998286),(723,563017031415988284),(724,563017030879117372),(725,1121528812863619241),(727,1139539913509404845),(728,1121528813870227632),(731,1121528814071357554),(733,14942425704640249831496),(734,9335151492319476555933),(735,9187519001732012286066),(736,53332220182560),(737,14942074387581001416719),(738,15052993577442018426905),(740,1121522765348323442),(741,8523377660582100615283),(743,1139547611097038878),(744,5755672413811272572942),(745,4058720588815631900689),(746,1139547611030405301),(747,990912328638890130),(748,4612235521360111829052),(749,355820106770759697),(750,927803648799752230),(751,990912328639283339),(752,63229301415995),(753,114363102445707),(754,62126769537056),(755,623994320736079376242646048800),(757,8892389109850852008050),(758,119854485848167),(759,594281948618137126052138016799),(760,15089887040847405711394),(761,144132232251121683),(762,648580475258544186),(763,15705358447),(764,1801505829632753766),(765,9298240005709217890362),(766,43432857034778),(767,3350823),(768,4612167936026263920666),(770,648571126053863450),(771,941305654340608032),(772,9298275974035111002215),(773,1819520228142235750),(774,1035941172181123119),(775,1837534626651717734),(776,36876185511350615042121759),(777,1035941172181123102),(779,3187019),(781,1058466873409667279),(784,7637861851712319094816),(785,80273610948638),(786,114363102224523),(787,1139531664151781490),(788,1058472920723611762),(789,9150643533480661213336),(790,1085466478122246202),(791,8633724797622929457199),(793,1035908187906162790),(794,1080983764852793371),(795,1058456975187476648),(796,1080944184179867760),(798,1116972981198831736),(799,542280911034456776324998750225),(800,9335174030111171772494),(801,542281209871170356056636514318),(802,1062974317032202355),(803,119311173255368),(804,128650780196928),(806,436892596644823057),(807,4442367672172428807261992662589454),(810,563013182722728027),(817,71032472535644278411550834),(820,1121530463808970928),(823,14094557319),(826,1121528813870031024),(831,64878568759355),(837,563003285842886688),(838,265729972281516046),(843,1080943082922696719),(845,76473708761182572010143859),(849,8486484171882576592974),(851,5132053817309458581753037564625034),(853,9298244509318241714379),(854,138553095594014),(857,1085494517749325969),(865,16711852146),(868,1058459725644046478),(871,80273610948666),(873,80273610948672),(876,927821796849270862),(878,981864992377716826),(879,292766414593564689),(880,14094090329),(882,909415),(885,1139543212648112304),(886,8080597252170094690443),(887,414381199000559647),(889,436899747295928349),(891,1139547608681250930),(894,134150821666930),(897,72543149586752627638919200),(898,770176012641493006),(900,508967238012371009),(902,1117019159613259834),(904,9298280541963484111028),(906,76171477274750968814780530),(914,76171182054740908705267744),(925,623991297203883063285142380576),(950,495439394686681119),(953,37783433350432045056516122),(957,563012080190840864),(962,1121523865061056663),(965,1121528813870030962),(967,113813212414094),(974,1053968771340189810),(977,127007485747314),(978,614090802635468642497459511328),(983,626472924366164547869290889416),(986,113813011112078),(987,113257952993358),(988,16108011631),(989,4058499894839557218321),(990,1121515618120065163),(991,1139547609620979900),(993,139102919499930),(996,94017909022854),(1001,14564294809),(1003,436897547735801887),(1004,1035947767907999771),(1006,8855473062466563088465),(1007,1080943081916342302),(1009,1058466873409683663),(1011,16711073902),(1014,116562259992721),(1016,68727396483131),(1017,508942495779250208),(1018,127558852591785),(1019,15705260155),(1021,46),(1022,3579078213603831308302),(1023,75264524642104469267742834),(1025,4058765613815044628494),(1027,927784406339502094),(1029,1139547609016713330),(1032,127008761307302),(1033,67078330368103),(1034,1053962163867500591),(1035,4058720588815631785998),(1036,1139543212648366288),(1037,8855419053355559501905),(1038,1121523315976560841),(1041,1139547611097325772),(1044,1121528814205984976),(1045,16913219707),(1046,85221747982367),(1047,1116976276981882910),(1048,72544182748535942845612046),(1049,707150362641645626),(1050,1134987379708313724),(1051,80273610948704),(1055,139103053766856),(1058,563016481593065532),(1059,116562125267079),(1061,909391),(1063,136347428741184),(1064,8707921672962785788108),(1065,1139547610090455154),(1068,623965305298594712272333176848),(1069,114363102470286),(1070,1139547610493419634),(1071,954876934013198478),(1073,120410080493682),(1074,120960977551474),(1076,66196141712057802028720186),(1077,6309281895559110844433),(1080,126457662529566),(1081,113257348980766),(1082,16912441374),(1083,2535603294399629561840217790611487),(1084,1035913683047817277),(1085,9298280537014675341427),(1087,113257147269167),(1091,132505379938449),(1092,8523382169133691535474),(1094,9298276030116244635762),(1096,132505111175335),(1099,126454307012635),(1102,16108044399),(1104,138553096110173),(1106,136903292002418),(1107,9335169523761758765171),(1108,1040445877024596103),(1109,4501487472134567878682),(1110,119860592492571),(1111,981903480251269235),(1112,101716705247376),(1113,72539681657421261376323615),(1114,120410684883144),(1118,4058765613814977445902),(1119,8855432564711244300430),(1121,9187564043225643262066),(1122,972894081637777558),(1123,1139531116342124698),(1126,481918149437308975),(1127,72543592461740479976046623),(1128,15503868039),(1129,1139540462795399282),(1131,136355146301483),(1132,103916265373852),(1133,132505379938511),(1134,1277985),(1136,129207784136843),(1137,4169459592354651783182),(1138,76171514199764863985320051),(1142,71335294236765365886902286),(1143,1139543212648317098),(1144,9335038901779036323954),(1145,1121528813870399654),(1146,1040451375187173491),(1147,292766415130460189),(1148,4169459615996366561327),(1149,1139544862318485724),(1150,1139547609621012594),(1152,644075223075119146),(1155,76473745654662473360932978),(1157,15168348274),(1159,113259361722383),(1163,9335174030110097776754),(1165,119860794826867),(1166,113256140496911),(1167,9298140911124588765262),(1168,1058466323049865370),(1169,131951059542065),(1170,128656685785135),(1171,508960090113040416),(1172,14496718962),(1173,136903694655602),(1176,114363102093451),(1180,121510129402006),(1183,14094508182),(1184,113260167282715),(1185,124259378307186),(1186,9150670557827942711496),(1187,139102785249468),(1188,1121516167875862643),(1190,131951865233435),(1192,120410617782426),(1193,977349845126438944),(1195,5301854223),(1197,136901546549337),(1200,508963937866612783),(1203,83015275634702),(1204,8744265651027836411951),(1207,129208119345182),(1209,1139539913039519898),(1210,112163474841735),(1217,1139547610761625714),(1220,128658296397888),(1222,1139547610493157490),(1223,120407999996018),(1224,127007620407462),(1225,128107802738802),(1227,8634067138824709456076),(1228,120406859235442),(1229,113253993013263),(1233,1139547609687883890),(1234,1139531116342476954),(1235,1121528813870252208),(1236,9187518994034289942662),(1237,136904365744242),(1239,136354877857907),(1241,7785453852792479875210),(1242,1035941171979771982),(1243,127007687565462),(1245,1117005965272440910),(1248,8255332448),(1249,1139539913509298381),(1250,53199119357155448965939336),(1251,1035946675645563080),(1252,98967590600762),(1254,3407841001077535926276414782881841),(1260,124259511984242),(1261,9335169526511544582259),(1262,1135020364049801231),(1263,119860660068467),(1264,8634067138824910782578),(1265,9335174026808475754610),(1266,76171514199764863649734771),(1267,126457662529600),(1268,7489873533320495882254),(1269,130306826453197),(1272,1058473471284396146),(1273,623996737628375285744263356448),(1276,7600707137191037755434),(1277,14630740083),(1278,563003285842821152),(1279,129758143275051),(1281,98967590600734),(1282,128650780237934),(1287,14497235079),(1288,128656685785146),(1291,517974437200093243),(1294,136354006147224),(1299,136904701657257),(1302,9335174030107010637969),(1303,1121530463808970968),(1305,563016478237302816),(1306,9150269661035786354720),(1308,1139543210769096880),(1313,122105197422654854925770786),(1314,132506655015113),(1317,15436726383),(1321,16712007833),(1322,1135026959375114270),(1326,9335110967620082966728),(1328,4611978784841914384401),(1340,562985691509030944),(1341,680096872194629658),(1344,129200737411102),(1348,4501442453732627988506),(1349,9335174029561080512725),(1350,120960977551507),(1353,9298244509318241714380),(1354,544988885588344857),(1355,76171514199766512648708300),(1359,76473745650164371560169672),(1364,626472622171603138407065878735),(1365,1121528812594897041),(1368,76171514199766513923891408),(1370,136905372663977),(1371,1139544860908757149),(1374,74962034441838634165821466),(1376,1139539913106366621),(1378,15503917191),(1383,549489738181656602),(1386,4169432588351288246319),(1387,70427603630808318149271692),(1391,139102986313901),(1393,1139543210836074669),(1402,1139543212648366256),(1403,481935193277063238),(1406,9335174027361318961352),(1409,76473745650166570851860680),(1411,8634062630277010899082),(1414,1139543212648267957),(1417,544757697290793403921059741836),(1419,1103511116020621519),(1428,1085496716369961130),(1429,139103053611165),(1431,15503999111),(1434,1058466873409249419),(1437,121510733349021),(1438,136904701575337),(1439,9187564032779745624237),(1441,508960090381475872),(1442,936862535503716487),(1445,117112015798416),(1448,136904701452438),(1449,1121523866068074707),(1450,1121523866068074712),(1453,16711885004),(1456,977334450822586399),(1457,986399382491603098),(1459,932325396946477086),(1461,1139544861982810317),(1462,1139539913106604205),(1464,1085466478122246174),(1466,1121528813870399704),(1472,15704481822),(1478,129206643695786),(1482,481917598943272974),(1483,436884901942657053),(1487,4612194985665400274992),(1490,10470252679),(1491,1058466322848104590),(1492,127558852739273),(1494,129758144512172),(1496,9298240006262598221958),(1499,128103306305670),(1500,3579078210304491118609),(1502,124806650757288),(1503,98967590600871),(1508,127558852329607),(1510,10133684248),(1513,127001244287006),(1515,136904432885932),(1518,98967590625448),(1519,927840490828922958),(1520,128658296397871),(1525,481918149437243418),(1526,3948017612972643278879),(1527,15704481907),(1531,98967590600800),(1534,1035926881885814886),(1544,4612194984015327404091),(1556,37783396511001936975585312),(1557,79173092532240),(1558,644064778452729887),(1563,914292853273387022),(1564,1058466322915647623),(1569,562985691509096480),(1571,1139539912234213546),(1574,1085496717511073962),(1575,1139543212648317117),(1577,648571678091763770),(1579,4612194960923368480800),(1580,1121528814205984849),(1583,1139543212782420168),(1587,136354877857856),(1588,1139543212648169648),(1591,129207784661199),(1593,4612231017210392879163),(1602,1085497268072161425),(1606,3357663238224448061471),(1610,1121528813870096557),(1611,126457662529583),(1616,1121528812259319953),(1624,1085466478256726161),(1625,9335169524304802873450),(1628,131955220668463),(1630,76472158959926164293804079),(1635,409871000759697439),(1637,3357573159633824243729),(1639,76169927045596515364372512),(1640,8043708210440315338783),(1642,981897972759781408),(1644,1121528813870317752),(1656,3947895998188370518033),(1657,8080601732130087682126),(1658,1139543212647948381),(1662,614080523592887207447593484319),(1664,508942496047685664),(1671,136354877857822),(1672,1080962878159519856),(1677,9335174030110903369933),(1678,8255332416),(1683,1117019165250478158),(1684,128656685883470),(1685,136355146326136),(1687,15704498299),(1688,1080992560945946667),(1690,113253590360079),(1691,1053968764628787306),(1693,14630739998),(1703,981883686357368922),(1707,981819905286594574),(1708,139104932790453),(1712,9298086840441269624910),(1718,131957099815024),(1719,1139543212648317100),(1725,1135026961186545691),(1726,1085481873164558512),(1734,15234949258),(1740,8855419001674150436878),(1743,1117024656970113136),(1744,1080990362393010288),(1749,119860592861262),(1752,1117009269914927175),(1757,74961481197161656525832312),(1758,4169401060405050613791),(1759,3947959051882494025745),(1765,4612231017210728382493),(1770,119856432111632),(1774,1135035764393869423),(1776,1135033563760001135),(1778,3947959048583220944927),(1779,680086977596620831),(1788,15704481888),(1790,119857236893723),(1795,14698610835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc27f83971349 0x1fe29780330dd6 0x1ca434782891b95 0xc601881bc813b) (w 0x2d2c1d183fd114d 0x2704615869b069e 0x2fe2c684cd0f6e 0x3214316883f1619)) (q (w 0x133407b807f017e 0x542cc858d0236 0xc4425871680ff 0x2d2c45340bf80fe) (w 0x326266869b0836 0x1a540648a610ec1 0x13e432b81f50dbe 0x1fc01880150ff6))) (q (q (w 0x1b840c240c9817e 0x2b8c2eb8347078e 0x16e41cb8cbd041e 0x20fc15788fb161a) (w 0x1d7c29784cd190a 0xdc10e40e389f2 0x4c01a805917be 0x19dc20981b302be)) (q (w 0x310c54a8a430496 0x1b5c3aa87fb1466 0x3fc4a080c504fa 0x4c409980f70206) (w 0x38c3b08a7903c6 0x1fec27c875f0ea6 0x1fc01880bf0192 0x16640654013802a)))) (q (q (q (w 0x2cd41518b628063 0x1c5c0938726806b 0x4545a140378e46 0x1c8c08d802f0d1e) (w 0x1c5c38d80370bca 0x18f2017c0130e46 0xfdc0c68037870a 0x3dc2fe4059966a)) (q (w 0x1a9420d805900ff 0x1663cf85e504f6 0x1642af804d005d 0x1360178013002a) (w 0x1d6c4dd84ed0ff5 0xbc009804d00b3 0x2fe4f9879e809b 0x1fec05f855f0061))) (q (q (w 0x164026802f0026 0x119a009c02f0026 0xd3469a81f7186e 0xc63fd802f89d6) (w 0x66c23f846b1111 0x1312026c015089e 0x13422783831216 0x4e009804d802a)) (q (w 0xb944f888e11325 0x13c26b853f048a 0x141400a404f889e 0x20b40d140598026) (w 0xa941618029079e 0x4c00a80298c56 0x166c391405980b2 0x4c02c8628817f))))) (q (q (q (q (w 0x32c3964013802a 0x4c3fd884f1a3a 0x14140144013809a 0x4c31480150026) (w 0xd8419e4013802a 0x1c00940298572 0x136263883e8027 0x1154393871b013a)) (q (w 0x13622a804c80b3 0x157c35280f91579 0x2114137409d97de 0xa2404e8a0502b2) (w 0x4c00a8059009a 0x255c346404d87fa 0x11942af89bb0d4a 0x2fbc02684e7023a))) (q (q (w 0x1154263404d8026 0x1dec3d340598026 0x4740de855f1b3e 0x2cec02c8bef09ce) (w 0x4c00a804d0836 0x106c639877e809b 0x11e427d88dd0292 0x13600a83fd009a)) (q (w 0x166009802b0e4d 0xaba064c3770029 0x14bc4cb80c9098e 0x3260098455002a) (w 0x324144809d0379 0x1340098bef00b2 0xfdc37688b480b3 0x36ec1fb409d8216)))) (q (q (q (w 0x2cbc04e803711a2 0x2fbc0de84550abe 0x54009804d00b2 0xde0098455098e) (w 0x1e7c46b807311c5 0xac026c7fb0ebe 0x4c07580370026 0xac42782148057)) (q (w 0x5aa015c01317de 0x100409b8811036e 0xac0098455006f 0x36c4145402b802a) (w 0x1fec41f807313c2 0x132a02cc383148a 0x16ec2d382a70722 0xd240de85f90c16))) (q (q (w 0x1fec03986430696 0xe0c02c87a704fa 0x34ac393878708be 0xac0ac875f0efa) (w 0x13400984fb002a 0x26da026c01302b2 0x4dc1c180371b1a 0x134071c0150193)) (q (w 0x10442b8404d8056 0x1a3c04587290512 0x134015801500b2 0x4c508871b0e2e) (w 0x3541fe8a348117 0x23444198999068a 0xac04583d90706 0x1fea045c71b002a)))))) (q (q (q (q (q (w 0xe0c32180ed9a6a 0xd34077ca110e2e 0x1c5c38d808b0e46 0x22e00a802b0026) (w 0x3fe12c8941025d 0x3fc062807f1331 0x1fea085c02b002a 0x42c3ac843d1156)) (q (w 0x3fc062899901ee 0xac00a808b0026 0x5c444640ff8b8e 0x42e4f084850aea) (w 0x42c59d8de7127d 0x43e1c188d100b2 0x231c1fe88770ec1 0x1fec0878cf3068a))) (q (q (w 0x4c2e685c701fe 0xe0c468808b009a 0xe52026c02b002a 0xac009801500b2) (w 0x3fc69481bc81ff 0x13400980eb0026 0x3e430087fa809b 0x259c49f40eb8d32)) (q (w 0x42c3fd8b3b123a 0x99402c877f01d6 0x234402687770ea6 0xac00a80130706) (w 0xd34258404d8116 0x1d6a02cc0730c86 0x139c02c843d1a02 0x5bc0b8853e80b3)))) (q (q (q (w 0xe0c20d84850aea 0xe0c468805901d7 0x3fe00980150ff6 0x2cec49f80d507c9) (w 0x234402c810b07fa 0x4c07f87fb0706 0x134045802b002a 0x24740dd88e281ff)) (q (w 0x3fc3bb87790ff6 0x4c045804d09ce 0x13601580e3000e 0x54015810f0ba1) (w 0x4c39b871309e6 0x13437d899b0e5a 0x76c1c186428117 0x1cc400a802b0116))) (q (q (w 0x1cb4009873709e6 0x1c02686fb1336 0x4e00a802b0192 0x56009845313b5) (w 0x2fbc00989af0045 0x4c0ae4015802a 0x4c3dc89fb0047 0x114c018402b802a)) (q (w 0x4c00a87230e2e 0x4c015845318de 0xae00989af08ca 0x26bc01584650e35) (w 0x5400987b90026 0x4c4d78015080a 0x542c68022802b 0x8e0098a4b002b))))) (q (q (q (q (w 0x4c015c6e50f21 0x4c372871e809b 0x38e37287928117 0x13400989df0199) (w 0x114c1718023002a 0x8e00a80230026 0x5401186e50ee9 0x34740ae40158026)) (q (w 0x1cd437280150026 0x1c3200ac013002a 0x204c3b340238026 0x8c083876f009b) (w 0x106c1a240ff8026 0x3e407b87a70d4a 0x1e4c4638896821f 0x45607b85610706))) (q (q (w 0x6f208dc8c70d31 0x3fc011810f022a 0x221a07fc0150026 0x23ec6ea81ab0a92) (w 0x642e98123021f 0x20ac3fb871703f2 0x45638d80150186 0x18d40618dbd0e2d)) (q (w 0x1c641ef83e1022a 0x45638d80ff01f6 0x1fec0918209021d 0x30c0fc88ad0032) (w 0x43e07d882b0fee 0x1dac061806d1159 0x167c00a826b021e 0x332087c0ff022a)))) (q (q (q (w 0x266438d811581b2 0x54087872701ee 0x149c5d6411d8026 0x106c463820f0b66) (w 0x13f469586a51966 0x49e08a89988243 0x4a64b986eb11e1 0x2c1c20d852b0d4d)) (q (w 0x7b4094869f0372 0x3dc06680050536 0x30c13480f90b3a 0x16e42938c4e800b) (w 0x37e4094c4cd11f6 0x484002811b010e 0x1607c859d01ee 0x1dfc090c0f7024d))) (q (q (w 0x1e7a002c0050f4e 0x1b6061875f00da 0x1d4c3fd82670ef1 0x14061806d0242) (w 0x43c07f80150026 0x30c1d94005823a 0x1fb442d82ae80db 0x8c002806c81ff)) (q (w 0x1fec67e876e821f 0x5e446d8930823b 0x24a42b280df003e 0x2aa200fc1870a6a) (w 0x1df2090c45108d6 0x7e08e8121003e 0xde4162884702a5 0x1df403e866f0aca))))))) (q (q (q (q (q (q (w 0x1e9c00f876f02ce 0x43c00280150026 0x349c6468766803f 0x4763fd81bd0ac2) (w 0x37c0bc82cd055d 0x61c29a89290aca 0x54009811d0242 0x4764ab8d2681bf)) (q (w 0x140098131037a 0x1f7426e8b448243 0xdbc3fd8253068e 0x15841f180cd0cde) (w 0x6f42b087670eea 0x43c00f80df0026 0x1e4a06fc121000a 0x4c00f80df1026))) (q (q (w 0x30c2fe8daa803f 0x14fa00fc005003e 0x4dc1c1866f02de 0x47409840df93b2) (w 0x5c46c680b0821f 0x4dc33780df08a2 0x2c60de8383021e 0x4c05886090f25)) (q (w 0x2c600f8005002a 0xfca087c2e1124d 0xc1c41f80630252 0x133446986eb18d2) (w 0x110c17080cc80c7 0x221c17c83fd123a 0x133403188d303fe 0x1cc487875f1a52)))) (q (q (q (w 0x2c406187fb0262 0x4c00a8005003e 0x3c452e808e823b 0x1e9403e81150b1e) (w 0x99c098891d0ebe 0x30c1c181410ff6 0x43c03e406d80da 0x30c6948d6d1bf2)) (q (w 0x14009811d00da 0x7e00f80150162 0x2cec15889e910c9 0x4545d2893f0772) (w 0x1b61c180cd024e 0x1f609889dd0ff5 0x2c4002801f0186 0xeec1fe8298800b))) (q (q (w 0x1df200fc9271686 0x9f400a876f0856 0x1c32058c0050e4e 0x1dd2078c5a11056) (w 0x9f412a810f9026 0x20ac00980f1009a 0x13605880050b42 0x14f406c83010d9d)) (q (w 0x34bc07b899910c6 0x8c061807d0186 0x5400285a10026 0xc0438a4023809a) (w 0x1f6352863d082a 0x36403e8127021d 0x15744cc8863068a 0x4c07c80f70706))))) (q (q (q (q (w 0x164c02680150b42 0x1db203ec0050046 0x2cec158886505ce 0x127c49f83b9174a) (w 0xca409780c51332 0x14e42ec40b18706 0x107c3f186fd07fa 0x37c33784510c7a)) (q (w 0x164c058875f026e 0x2c63be838304fa 0x19bc693895700d9 0x15843ba8383019a) (w 0x1f42c981bd0162 0x1400a80130046 0x8e0458005809a 0x197415d83631289))) (q (q (w 0x3340988ccb00ca 0x13343b38775020e 0x292c3fd8be109ee 0x14011802b0f72) (w 0x4c00280e30026 0x4c52580048057 0x1340b485f6809b 0x540158013000a)) (q (w 0x4341b980aa809b 0x4dc2f5841f01ee 0x37846ee84e90f42 0x4c015804d0f26) (w 0x10aa015c005002a 0x13dc163404d84fa 0x1f4c462406d8b9a 0x1b43fd407d8b1e)))) (q (q (q (w 0x4c00280230056 0x31342d184288047 0x2c4c782630bae 0x18fc32e402b8706) (w 0x24e2045c36306be 0x5c41c481cb030e 0xb8c045861b1872 0x325c27b813705f6)) (q (w 0x5400280230ff6 0x1400985f70026 0x1600280130f72 0x1cd438986e50cfd) (w 0x140098c670e5e 0x231c20d81288047 0x1400983d68117 0x3e404586908157))) (q (q (w 0x1cfc2fe871301ee 0x1c4c39680ab0b26 0x22e00a80050046 0x1cb4045801f0e71) (w 0x143988023002a 0x2c5c37e86d2803f 0x2b45d381370cc6 0x1fb445f88648117)) (q (w 0xbec2a6808b11b6 0x279c00f408b815a 0x4c00280150116 0x262432440158046) (w 0x4c0028c67002a 0x234c4434005800e 0x3362009c4cd0356 0x20a42678b5b1162)))))) (q (q (q (q (q (w 0x1fea00ac0a1134e 0x7b45c681b513f2 0x206457a891b06d6 0x199c6bd864c803f) (w 0x512011c77f0ec2 0xeec1d787d70172 0x541a38b4b10f6 0x560028489003e)) (q (w 0x7b42e083ab0045 0xabc43d85b10776 0x12241a380e71696 0xcbc2a78886803f) (w 0x14a045c4cd1032 0x1acc26783ed16b6 0xfb2029c0a11052 0x1c4455a80890436))) (q (q (w 0x31411783a50896 0x27941da8cd9145e 0x39c44383bd0792 0x14244808b00a6) (w 0xf41574015802a 0x243c0f4408996b6 0x2242d881ed0ff6 0x1447981830656)) (q (w 0x269c44882028157 0x2ac00f80b18142 0x1400a845511e6 0x1acc25283ec803f) (w 0xf2055c4890142 0xf605588870792 0x2ae450844303a1 0x38e3b080730669)))) (q (q (q (w 0x1c643a88de50ed1 0x39c34583aa81cf 0x1fec5aa83bb01c6 0x11c415889a703da) (w 0x115400f803d0912 0xed2071c005002a 0x221c1e489e5048e 0x23cc00f803d01c6)) (q (w 0x56002801508aa 0x21440d084d1177d 0x113c4f8830908fe 0x4fa00dc4890036) (w 0x2c40d382d50392 0x217405089a71a36 0x317a00fc489131a 0x7c5a5832f05b6))) (q (q (w 0x7e244854310ba 0x602058c5ab0ffd 0x38e2a385830496 0x38c3888b130155) (w 0x7b41928ab102c6 0x6c54982ad134e 0x2c41dd8489003e 0x7c058802307a2)) (q (w 0x34c66c401f800a 0xdac11e89908047 0x7c66c80230b62 0x3f45b08005002a) (w 0x5400d801f068e 0x1e2c1f6401f800a 0x1400a80a10d66 0xf244614023803e))))) (q (q (q (q (w 0x5400f8023110e 0x1fcc6cc4015800a 0x161412587fb121e 0x2f7200fc005002a) (w 0x12cc25a83150b5e 0xabc45784d308d2 0x123c00f85510a9e 0x17a00fc0050922)) (q (w 0xed407b80fb0152 0x2f5c06e823f0262 0xabc3fd8b55121e 0x15442c4801511ea) (w 0x1400f85810a9e 0x8e2f7876a803f 0x11ec3fd892312c1 0x92c148405f8046))) (q (q (w 0x3f4011805f0b12 0x1400a8351003e 0x1f5c05c8604803f 0xeec00a83510ff6) (w 0x4e43b5401f803e 0xd4449185070047 0x176c32d405f802a 0x7a2054c7530172)) (q (w 0xc44168838f0002 0x8c47c87d70746 0x1fec491805f121e 0xd44054845f0ace) (w 0x600f8005002a 0x7e40d88b30eb5 0x2b7c0eb8b2b02c1 0x2f7c09880650136)))) (q (q (q (w 0x123c1a3834d115a 0x7c00280150922 0x2edc3fd8001002a 0x146ac80cf158a) (w 0x1d4c236871a8003 0x233a000c0010047 0x2adc5ef405f869a 0x41434a8b2b0b7a)) (q (w 0x123c40d805f16b6 0x1fec2bc83bb0922 0x543fd8cd1000a 0x1fcc00f40018002) (w 0x2474098405f8ff6 0x5402f80b90ff6 0x1400085890496 0xdc41ff8a888003))) (q (q (w 0xa6c13c85f10a3a 0x19dc3f98251049a 0x1d5438b86d7115a 0xd341a9835503ee) (w 0x1408b881b003e 0xf4400a87fb19a2 0x1c8a000c0050002 0x7e646807307ba)) (q (w 0x7e00f837d0ed5 0x7e00f837d0eb5 0x22bc15883330e05 0x16242c0824b0a9e) (w 0x23b200fc01f08f6 0xcc40fb84d505ce 0x1d4c3bc8bf7004a 0x35643fd801f123a)))))))) (q (q (q (q (q (q (q (w 0x134c4ff401f967a 0x9419881f703ce 0x1d4c3bc891d16b6 0x400f87fb16c2) (w 0x3a2000c005002a 0x1dec3b0401f869a 0x17e3ad8717004b 0x1dfa00fc81b003e)) (q (w 0x1ca204bc71b012e 0x1daa04dc71913fa 0x1dec3b840a9998e 0x26c0548cc70157) (w 0x7e04b801f00be 0x1c5a000c0150002 0x331c3ad405f8286 0x26e13a8d00812f))) (q (q (w 0x64054c0b31345 0x25e40d805f012e 0x25c00c8b6105ad 0x400f87fb19a2) (w 0x1c7a000c005002a 0x147c0e340158bda 0xffc27286310c22 0x158c69b878117da)) (q (w 0xd2c0de84fd022e 0x6f200fc1170692 0x25e0028117136a 0x34dc17489570661) (w 0x5404b801f0cfe 0x114c00285a103f2 0x45c191871e802b 0x7c50b8792803f)))) (q (q (q (w 0x1fc44ab89b4812f 0x5400f80970866 0x24ac4e44015800a 0x19445558953156a) (w 0x17243948717069e 0x1ca420183a30542 0x331c3b040978542 0x5404b804d0542)) (q (w 0x1d9a00ac0050002 0x54000804d8bda 0x133c24a851a812f 0x1962058c5150a2e) (w 0x7b40fa80b1110e 0xa843b885c914f2 0x152a058c7fb0e32 0x2d41da40cf81ae))) (q (q (w 0x125c1e881ac816b 0x1ec33c80d501a7 0x310c3b286db0496 0x6ec0f381f103de) (w 0x1dc43a887fb00e6 0x2c43b487190542 0x540028001012e 0x158c05f87fa802b)) (q (w 0x1a8c66381170e3e 0x13400a80050002 0x15bc05f404d8002 0x1fec3918d3503ee) (w 0x25e08b871f00be 0x2d6c16b40b1800a 0x7dc667800f801e 0x643fd8c8d0eb6))))) (q (q (q (q (w 0x5400080050162 0x331c04b40b1809a 0x1d8448f8c10817f 0x1d6c05487590eb6) (w 0x2c404b8019017e 0x13400a80050002 0x166c0fb856e809b 0x1d443b587fb00e6)) (q (w 0x1408b87671036 0x8c0008015009a 0x2db407286368003 0xe8c17382b107fa) (w 0x19441a388170666 0x12240458819094a 0xf3447240158ff6 0x5544f24023877a))) (q (q (w 0x13601183f707f2 0x13204bc1911791 0x1400a80050472 0x1c5c3fd8d35009e) (w 0xa2c1d48b74802b 0x2a619582b1107e 0x190c1f983470d55 0x2c62448b750752)) (q (w 0x19a45ad855b0769 0x8c05840bf8b62 0x122422a84710152 0x1c5c3fd8d350163) (w 0x314a06bc015000a 0x1c5c18180ef0c5a 0xdd41f640e38f16 0x3963c58543122e)))) (q (q (q (w 0x1400a80d701c5 0x141c5eb895a802b 0x19c41df81c30fae 0x1fec06e802f03ee) (w 0x17c39187170b42 0x2b14434402f8946 0x1f5c1d182e70776 0xbc39480ed0662)) (q (w 0x5402f8717000a 0x11ec0fd402f8002 0x1f5c28382b10776 0x1c5c3fd81f70666) (w 0x1ca42cb87fa81af 0xbc22a80d681c7 0x5402f8723000a 0x113c018402f8002))) (q (q (w 0x3d404240318e2e 0xc439080e30e2e 0x54391805f005e 0x101a00ac001000a) (w 0xccc3eb82b10776 0x1fec40c8347005f 0x17e05484708063 0x1cc01880a988aa)) (q (w 0x132018c4890ff6 0x1cc058407f80fe 0x4018807f0ff6 0x49468d4031800a) (w 0x1ae03583bb16b6 0x1224026809719e5 0x19d412080be80ff 0x23cc14d81ed0176)))))) (q (q (q (q (q (w 0x358403f80b188aa 0x1ac3b0827d0b22 0x5400280010062 0x1ae56f82048063) (w 0x344405dc30116d9 0x4f45628d590c72 0x15e42698b6a81af 0x2ec5de40e396b6)) (q (w 0x2b147038d5902e2 0x123c248883f01c6 0x8fc239883e8177 0x2cf42c480d7047a) (w 0xbd402e832681cf 0xf345ad883f09a6 0xd1c1a8834d01ce 0x43fd802f094a))) (q (q (w 0x26cc327402f800a 0x16bc06b81d3001a 0x2ec41f8d590336 0xbc247849101c6) (w 0x1400087fb00e6 0x1540b08ad6801b 0x2cbc0358639013a 0xd441a6813d107e)) (q (w 0x115451380dd068e 0x14247883f1606 0xfc16f814e805f 0x2741fc8161008a) (w 0xdf4698863905ee 0x289c3fd8b2f00d6 0xe14002883f1606 0x123c01786430002)))) (q (q (q (w 0x1fec03980dd08f6 0xc400684550002 0x2534098402f800a 0xa3c0b0801c807f) (w 0x2c0c02e84df0b72 0x1561e6820c803b 0xd441a6801d1a21 0x2d4c321401d868e)) (q (w 0x129402a883f003a 0x3422a8a27005e 0x43fd80dd00e6 0x1402006c031000a) (w 0x8e401a401d9676 0x255c247801d0a02 0x741a68708803b 0x2d4200ec00508f6))) (q (q (w 0x140459a8b3b1bce 0x4f431c87fb00e6 0xd604b834d005f 0xbe0028097005d) (w 0xbb41c7861709e9 0x1f5c1d182cf061e 0x2ec401d83330662 0xf0c3278459070a)) (q (w 0xd401787fb00e6 0x141ec801d012e 0x4251800d0062 0xbe59d803e803b) (w 0x20a01acb2f0181 0x27401a4055818e 0x123c22a802f007e 0x743fd8073000a))))) (q (q (q (q (w 0xf0a017c0010062 0x11ec3fd802f069a 0xec02a8434805f 0x1e0c3d080350d02) (w 0x11c201ac4550dd2 0xd41a683330562 0xbc22a87fb14a6 0x4002800d003a)) (q (w 0x2f7a006c031002a 0x38c41f85af1ab2 0x7624784910176 0x2f5c269808d0fe9) (w 0xfe45b6864517be 0x2a32017c4a50602 0x74a01ace0702aa 0x1b64180802f144e))) (q (q (w 0x7404b84a5006a 0x20fc1e68ba8805f 0x9400ec01d005e 0x137c5ef402f8eb6) (w 0x2c0c05984e10b72 0x1154513875b107e 0xbc01284550656 0x14018800d0eb6)) (q (w 0x190a006c0150002 0x146c03989eb18b2 0xbe1c18a450ff6 0xe0c2df80590ff5) (w 0x193a018c005009e 0xc42ba80c112ae 0x13c1c188d1005e 0x400a800d000a)))) (q (q (q (w 0xd144688cf28063 0x16441fe8d610706 0x268a01fc0e50ec2 0xeec3fd82970136) (w 0xfc3ad8025010a 0x1400a800d0062 0x7c002400d8002 0x35bc0e68032802b)) (q (w 0x8ca018cc4f11de 0x922019c41b0bc2 0x18cc12e80d90316 0x28b404e821917fa) (w 0x1a3434e403f8aaa 0x1cc104865d007e 0xc469b81bb0ac6 0x197201fc7fb08a6))) (q (q (w 0x2ff426d83670412 0xf3424a8ab51ab2 0x158c69b81bb007e 0x6f422980310ff6) (w 0x5408b853d0066 0xce00287fb00e6 0xfe1bb83c9138d 0xc1a02ac3cd0145)) (q (w 0xabc59d83f9062e 0x19740f6813101ee 0x6ec119820903ce 0xabc21f85631a6e) (w 0x1cc2298055007e 0x1408b81bd0ff6 0x40068033002a 0x40c18782ec8067))))))) (q (q (q (q (q (q (w 0x2e5422b86191686 0x1cc0fb80030262 0x158c6d086e30ff6 0x34019801507b2) (w 0x1408b81bd0002 0x1d5c2f087168007 0x1e12001c00d0006 0x26644c9895116b6)) (q (w 0x23f40cf40158706 0x2662019c3830a86 0x1cc01fc2391bce 0x2cec24a80e080b3) (w 0xc02c87fa80bb 0xac22840598002 0x5406c853f0db2 0x5601980cf1332))) (q (q (w 0x24c17a8cb10f39 0x8420c805b10ca 0x127c1dc808f174a 0x4bc09880c500ca) (w 0x3dc2058657110e 0x22942e487fb002a 0x23f408840158706 0x1d6c01283830a86)) (q (w 0x16438b8005002a 0xe000800d0006 0x3cc01a8b3502e9 0x7b432d85690836) (w 0x2bd404584cd012e 0x247405484890062 0x1424487530ff6 0x142c5eb82b4801b)))) (q (q (q (w 0x238432280531652 0x20dc302804b0602 0x13404b803501ee 0x563fd80230912) (w 0x4cc33a80c5017d 0x1ddc0dd81e703da 0x343fd891d002a 0xc38d80050002)) (q (w 0xe1459a8836801b 0x3e408d8699010e 0x5604b813101ee 0x140c0cd84bd15f9) (w 0x5423d848f0176 0x1dda00ac7fb03ee 0x24740fb80151006 0x1dfa00ac7790ff6))) (q (q (w 0x343bc80150ef6 0xc38d8001000a 0x342f08774801b 0x1d4a006c0030e36) (w 0x343fd891d007e 0x2362000c0030002 0xe9c26a85850232 0x153c3df87c306ee)) (q (w 0xcac41f82af15fa 0xe0cd8b5b0336 0xe841e385df02e1 0xddc28c83b5141e) (w 0x34160887a801b 0x560b8812c801b 0x8615283c908ed 0x9600882e50a6d))))) (q (q (q (q (w 0x1fec492804f0035 0xae4a480208037 0x12e4a48b5b153d 0x13e3608c570d8d) (w 0x14e19489c30c81 0x16627b806d0e69 0x16e38980010d5d 0x16a006cb5b0019)) (q (w 0x100c2c8406b88f2 0x1c5c27c806a80db 0x1ce15587ae80d7 0x20e161878f08b5) (w 0x340413a89691305 0x21e1e882a4810b 0x1ae436080850d69 0xcc15040858d62))) (q (q (w 0x5c40b588f28067 0x1ce15680728117 0x1545ad81df055d 0x2361c0811e80ab) (w 0x1fec68780af0d79 0x2954639408f800a 0x25bc05285050d8e 0x2a040e286c10d72)) (q (w 0x1abc35887fb0186 0x24e002808f0d8a 0x1f7c45485e30029 0xb0c360821f068e) (w 0x6f42af83210d72 0x1afc27980c30d8a 0x1afc279815a802b 0x26e00287fb0126)))) (q (q (q (w 0x44c3638a551851 0x1b1404d855f0192 0x1abc3588093002a 0x1ae43fd8005011e) (w 0x8ea00ac007000a 0x23e3fd8015022e 0x45c049c3230e69 0x12a04dc7b9002a)) (q (w 0x114c63780151386 0x28e3dc815a8097 0x28c6d085630e75 0x23c04d804b0ff6) (w 0x108c4f184ae8097 0x96a051c00f16b6 0xc6c26986f70c4a 0x1b0c0518c4705e2))) (q (q (w 0x542ea8169001e 0x381c292868e801f 0x4dc20f86cf1066 0x1c4c00a80a707b2) (w 0x29623d85868147 0x1884054c0750e49 0x1ca438c840305fe 0x1b3c4a98928815f)) (q (w 0x1ca40518719015e 0x54053871b001e 0x12c00740a38096 0xd0468080ac801f) (w 0x42414484290636 0x85c1c4808d1242 0xbec17e80c11762 0x5405387fb026e)))))) (q (q (q (q (q (w 0x2d6c29080fe811b 0x332c32986c9015b 0x1cbc05b842f018a 0x543fd86b10e62) (w 0x2e7c05280ac815f 0xd1c1b6854506f2 0x2d6c3da8341055e 0x2963fd81f7002a)) (q (w 0xd041b68a7b0159 0x2ce08380150f6a 0x2cc03a81470ccd 0x2ac08382ff0ff6) (w 0x29c5ad89291762 0x7dc53c8015011a 0x1d430240ab8ff6 0x2ac05c877f014a))) (q (q (w 0x2d6c4948bb105fe 0x2343fd87b9015e 0x3c00a80a70146 0x2b434b40758096) (w 0x10bc3fe80c500ca 0x5403a87790ed6 0x12c04687fb015e 0x29203ac00f0146)) (q (w 0x1ae40fe86c716ce 0x2ec417f80750d82 0x540538b5b1252 0x12c04687b9015e) (w 0x12da03ac00f0146 0x1b24196866710d6 0x1dc461682f1055a 0x7dc53c81f70d8e)))) (q (q (q (w 0x2343fd87b9015e 0x1d402580a3001e 0x1943648696814b 0x1b043bc876b0ffa) (w 0x2340578075014a 0x1fec02580a3001e 0x1840148078801f 0x4dc17d82fd107e)) (q (w 0x311c4d487c88053 0xa422d802b05e2 0xa60078015014e 0x29c17d831905f9) (w 0xaa025c00f002a 0x1c4c358872f185a 0x186025800f002a 0xbc405489a900f1))) (q (q (w 0x29c38d845b0056 0x12c014800f002a 0x2c4b385ca80eb 0x116c17889a900f2) (w 0x54053802b00ca 0x1d4027804b001e 0x2e3fd802900c2 0x26ac0e982f108b5)) (q (w 0x3c005844f144e 0x1f9a005c007002a 0x3e00a800b113a 0x1fca014c89d02b5) (w 0xa6c13b8279032a 0x7dc0dd86e30f02 0x3c6d08d370ac6 0x23c3fd800b113a))))) (q (q (q (q (w 0x250c545400f8136 0x276419c86328057 0x114400a80a7026e 0x2052025c00f0016) (w 0x11443fd88530416 0x18600a800b001e 0x7942e181f302e5 0x1bba03ac165117a)) (q (w 0x4bc3978713013e 0xa0413f80750862 0x1cfc25f84030b52 0xc84369803b00c2) (w 0x1cdc20787310e5e 0x1b4439987390e6a 0x5405381170e26 0xa402587fb113a))) (q (q (w 0x17d2030c00b001e 0xea43de85c1040e 0xac00883ef0776 0x1b3c391845108de) (w 0x1e600a80a70642 0x170c0d8809f159d 0x5cc418806f0202 0xa1428184630902)) (q (w 0x12fc20185fb050e 0x1c640fb80790e52 0x1c84391871f0e36 0x5408b86cd0e3a) (w 0x1be01487fb113a 0xcfa024c0490eed 0x1fec2e083471202 0x18bc3fd80490376)))) (q (q (q (w 0xeec1d487bd040e 0x4410b816f07de 0x29c23788530056 0x1bc228889d002a) (w 0x2c00780290096 0x1263fd806103ee 0x217a03cca790f35 0x3542c7807d05e6)) (q (w 0x1f42f9868680fb 0x1e2437a803b00ea 0x7dc0dd81e700ca 0x9dc13c8cf10cce) (w 0x1fec0fb8d7b0536 0x5405385e718ae 0x1cec19087fb113a 0x1fec0fb804900f2))) (q (q (w 0xa4025806100de 0x81a024c00b001e 0x441f783a90f7a 0x2faa015c46f0056) (w 0x18e401587a104fa 0x18d467882830cc2 0x1bc0248d310f2a 0x1fec014804b00c2)) (q (w 0x2c2288015014e 0x1f7c2e04049801e 0x5bc1f7802b0776 0x11bc4298011042e) (w 0x1b0435c8c570d8e 0x3c02486af0d62 0x2c00a80a708a2 0x1946ab400f8ff6))))))))) (q (q (q (q (q (q (q (w 0x5422a8083006e 0x112440580428057 0x1b4c10b89d90712 0x20a01bc0a7026e) (w 0x1cbc021c43300ca 0x1ce439b802b006e 0x1fec00580150e26 0x194418402b801e)) (q (w 0x207440880210306 0x1fec44e801508aa 0x86005800f0056 0xec01bc29f0265) (w 0x183c33886cf00ca 0x159c04387a30106 0x54366845f014e 0x84005800f0052))) (q (q (w 0x85c1c4880a8053 0x5c40b785308093 0x150c05381370092 0x12e1b980828093) (w 0x3c00580430ed1 0x10e00a80210092 0x1860dd89010105 0x7dc005889d0086)) (q (w 0x3c01487fb0056 0x162c42c4043802a 0x6ec0f3806500ce 0xe24299854500f2) (w 0x29c09b85e7042e 0x1fec0fb889d002a 0x12c62b8d7a80cf 0x10c03387fb002a)))) (q (q (q (w 0x3c01580210052 0x18d402540298016 0x18e2015c015026e 0x84014802b0506) (w 0x860078015014e 0x1b0435f81f700c1 0x3c01086af0d62 0x1fec005889d002a)) (q (w 0x13dc32a400b800e 0x31bc38f87190e52 0x114c00580530ff6 0x13dc50b400f802a) (w 0x1fec63787710f26 0x54229800b00a6 0x10cc0f08a788043 0x56c2b187d90ece))) (q (q (w 0x8402c809304fa 0x45c3fd8c6f001e 0x7a007c453002a 0x543fd800f17c2) (w 0x3c5f087e6803f 0x2f2010c0150ff6 0x2ff413a88790426 0xa6c2bf85790c66)) (q (w 0x143c65080511556 0xd6c26c865d03da 0x208c1e48cf11472 0x842b18d370e6a) (w 0x29c19480db003e 0x3c00a800b0ff6 0x8cc02e8008803f 0xd6c177834100ca))))) (q (q (q (q (w 0x1e4c39a863300aa 0x4dc01085630e3e 0x7c0058015014e 0x1e4c3ec87728013) (w 0x842b18d370e3e 0x2f8400f80090126 0x5408b87fb001e 0x260058015090e)) (q (w 0x2c19481870c81 0x236c09a400f802a 0x11bc4a183a9120e 0x1240ce800f08a2) (w 0x2c00a832901b6 0x5c401283b6801f 0x146c49482cd056e 0x5400580a716b6))) (q (q (w 0x24005801f830e 0x9622880de8043 0xa654b8b5b0985 0x4600882430a6d) (w 0x2d411b857b0a61 0x12f40c9850f0022 0x1a2c1dd8223156a 0x14432889fd06ae)) (q (w 0x1b3c014830d06b6 0x1ca438c84030642 0x45c2b3871d0e36 0x3c0128451014e) (w 0x2c00a80210012 0x33c402886668023 0xae39f88350f36 0x1b4c0288bb90ca5)))) (q (q (q (w 0xa41ad87310e5e 0x8401280110642 0x29c0058009001e 0x1eea021c7fb002a) (w 0x14459f865903da 0x1da436e8d4f0376 0xd02024c35b055a 0x29e403281ed1afa)) (q (w 0x8d2025c35b0262 0x5ec12e84970526 0x1b74024805700a2 0x12c07b810701f6) (w 0xa41ad802b0086 0x942db80110642 0x29c007802117c2 0x2400587fb002a))) (q (q (w 0x2600a800b090e 0x1af427b849b0029 0x7c008c7fb0012 0x7d4480401f8016) (w 0x144179864b0682 0xc8401488db0c46 0x9f4466820b02ee 0x6ec008800f0d8e)) (q (w 0x1af427b801f0d7e 0x5400587fb014e 0x121c00486b10d5e 0x26003800b002a) (w 0x2e69d82e10b81 0x3e2cc85630195 0x6fc5ad8b3d17b9 0xc0432284b712e6)))))) (q (q (q (q (q (w 0x2ec04b84a50da6 0x1cd403883850006 0x243968643001e 0x2cac560400f800a) (w 0x3e0078d568023 0x2040b080390ca5 0x1041548b63066e 0x12dc0068645008e)) (q (w 0xc0406e80710966 0x634348400d9762 0x3409880f701f2 0x6f42b18735070a) (w 0x3c219872f0c86 0x1cc40ed899b000a 0x166465c86b10e5a 0x3600487fb00d6))) (q (q (w 0x106c01a8b350c45 0x565cb8688801f 0xc05d8097001e 0x1ae40de85630d7a) (w 0x4035859903ee 0x11ec56a40038012 0x23d40088a02801f 0x3c25280f5167a)) (q (w 0xc00a81f7069a 0x7dc0de85630d7a 0x1ad41a680910d8a 0x1ac2cc86c10d72) (w 0x1fec65c800d0002 0x34000804f0012 0x243fd8cb900d6 0x361c1864e8007)))) (q (q (q (w 0x1cc44cd84330e5e 0x1c4c39c86b10e5a 0xc00487fb1972 0x1b1423e8ad4801f) (w 0x1b0400486b5069a 0x21402740118d7a 0x1ae44b781f70022 0x3c00086af0d82)) (q (w 0x243fd8cb90006 0x53c02289cc8007 0xbdc0b083f903ce 0xe1420786d3013a) (w 0x266c39c84e70c9e 0x20fc004872d0e62 0x140018073055e 0x3745138b2f0d62))) (q (q (w 0x6f42b187350656 0x2427386fb17de 0xc22a86b1000a 0x2420e872c801f) (w 0xdc03b85c48023 0x2b142f386730076 0x249c1dd8e0701ba 0x1cd4008800f0e7e)) (q (w 0x1bec4cd81bd0ac6 0x1cc439b81db000a 0x1ccc39c86b10e5a 0x139c02d8bef0da2) (w 0x5a007c0090006 0x17142ff87f304a2 0x2c0c186838d03ee 0x5600484e7107e))))) (q (q (q (q (w 0x2bdc158809908e9 0x17740c180150d6e 0x1af406e832b0cd6 0x1b1436381bd0ac6) (w 0x1fec0dd809118ae 0x1b0435c86bf069a 0x3c00086bb0d6a 0x139c5f7845500b6)) (q (w 0x42007c0090006 0x1cdc0ed899b001a 0x439c872d0e62 0x3c004800309ce) (w 0x214362400d8ff6 0xd3462b80910d8e 0x1ad436086b91702 0x1fec00686af0d62))) (q (q (w 0xe0048003001e 0x194c39b80690021 0x3600486b10e5a 0x3352007c0051a1d) (w 0x25bc5c040118012 0x1c00140158296 0x1400786128007 0x18c5c040178012)) (q (w 0x5c0a58d3b10ea 0x344016821d16e2 0x1ae43628009019a 0x4ea00bc0050006) (w 0x2435a86c50abe 0xe0c085401f800a 0x9f42b583fd0d5a 0x1abc36286c7037a)))) (q (q (q (w 0x2400288730d62 0x189c1078a028043 0x25bc01080eb0032 0x5c0d98009003e) (w 0x25d200fc003000a 0x280c1b289c5004e 0x344016821d16e2 0x5c0d98015003e)) (q (w 0x48a00bc0050006 0x2e0420d80310026 0x6f40a58d3b10ea 0x240018871001e) (w 0x181c3594013800a 0x64313820f1406 0x157c540802101d6 0x6f435c882f0d8a))) (q (q (w 0x2435a87fb09f2 0x660018013002a 0x191a00fc017000a 0x23440c88a1d05aa) (w 0x4c00f8021958a 0x57c00c4017802e 0x4c0108005002e 0x2a009c01702be)) (q (w 0xd3c06681bd0296 0x192c35a86c50d72 0x140048871001e 0x2f4a00bc0130017) (w 0x1b140de855f1b7e 0x13e400b80150d5e 0x1ac43fd80090d6a 0x4e00280130c96))))))) (q (q (q (q (q (w 0x1ad200bc22911ed 0x6600480050196 0xb845b88cf50de5 0x18c35c800b019a) (w 0x52c69d88751702 0x1a2436280030012 0x6f400286b10026 0x1ad43fd84f9001e)) (q (w 0x37f2005c009000a 0x6ec13880f71332 0x642af8bd301aa 0x1ac4344827b0d8a) (w 0x5c00280150d5e 0x4c34487fb0016 0x1c00286b10d5e 0x60048000800b))) (q (q (w 0x1832005c25f01a5 0xfc396400f8012 0x45c00785631336 0x1fec64b80010e6a) (w 0x400880050012 0x3e00487fb192e 0x1400488710fcd 0x2f340054013801e)) (q (w 0x7bc53c400b8cd6 0x1aa4621825100f6 0x158c01986c70d76 0x1ac435786b90026) (w 0x2c35e80090d6a 0xc002800f0ff6 0x3e1e6848a8017 0x3c04487051719)))) (q (q (q (w 0x122440c8af503da 0x3e001800910fe 0x3c22a805f0019 0x122401e8653069e) (w 0x266c398872d0006 0x2c3fd800910fe 0x19145a9400d800a 0xd402686430116)) (q (w 0x20a41a384330e5e 0x1cb42448071012e 0xc011800910fe 0x103c0f588f2801f) (w 0x21fc006800f08aa 0x1fec03580031336 0x3600480050016 0x13e400e88ad100d))) (q (q (w 0xf44878001124a 0x2c00487fb0006 0x3582007c00d000a 0x1d4c3b0859100fe) (w 0x4492809509f2 0x1fec035800d001e 0xc00580050012 0x1cb40178010801b)) (q (w 0x343fd801b0002 0x2c00280030012 0x173c0a880a08003 0x2cd4045400d8006) (w 0x3e2448097006a 0x46363827d0161 0x1044356800f0d11 0x8c36386b90b22))))) (q (q (w 0x2c001800d0022 0x435886af000a 0x28464a8946801b 0x3e24485cf10ba) (w 0xe6c4f0806d0d6d 0x269c44386b91186 0x1b1c104864b16e2 0x1e2c3fd81bb001e)) (w 0x1ad40068bd312de 0x2c00086af0d62 0x1c00280030012 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h91 h95 h97 h107 h112 h114 h136
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1227,Z2331,Z3553⟩,⟨Z353,Z1509,Z2654,Z3936⟩,⟨Z631,Z1898,(R Z2880 u184 184),(R Z4024 u87 87)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2100,(R (R Z3118 u123 123) u128 128),Z4141⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1303 18),(R Z2376 u112 112),Z3729⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1666 1) 34),(R Z2699 u114 114),Z3957⟩,⟨Z716,(R u98 Z1948 98),(R Z2933 u185 185),(R Z4060 u93 93)⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3177,Z4164⟩⟩,⟨⟨(R u65 Z226 65),(R u91 Z1375 91),(R Z2458 u176 176),Z3857⟩,⟨Z498,Z1782,Z2756,(R Z3977 u79 79)⟩,⟨Z783,(R (R Z2008 u111 111) u119 119),Z2989,Z4079⟩,⟨(R (R Z1070 u87 87) u93 93),Z2240,(R u63 Z3233 63),(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R Z296 u66 66),Z1436,Z2596,Z3914⟩,⟨Z600,(R u98 Z1839 98),(R Z2802 u114 114),(R Z4000 u112 112)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z2044,(R u63 Z3023 63),Z4113⟩,⟨Z1132,Z2296,(R u63 Z3271 63),Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1233 u87 87) u96 96),Z2341,Z3632⟩,⟨Z395,Z1516,Z2678,(R Z3940 u79 79)⟩,⟨Z651,(R Z1903 u97 97),Z2897,(R Z4029 u87 87)⟩,⟨(R Z941 u27 27),Z2109,(R (R Z3122 u123 123) u128 128),Z4151⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1323 82),(R Z2381 u112 112),Z3794⟩,⟨(R u65 Z441 65),(R u98 Z1735 98),(R Z2721 u181 181),(R Z3961 u79 79)⟩,⟨Z721,Z1958,Z2947,(R Z4064 u93 93)⟩,⟨(R u82 Z1008 82),(R u107 Z2198 107),(R Z3201 u190 190),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u91 Z1391 91) u123 123),Z2488,Z3896⟩,⟨Z517,(R u107 Z1792 107),Z2778,(R Z3981 u87 87)⟩,⟨Z787,Z2013,Z2997,Z4093⟩,⟨(R u18 Z1089 18),(R u107 Z2252 107),(R u63 Z3238 63),(R u18 Z1089 18)⟩⟩,⟨⟨Z309,Z1457,Z2623,Z3918⟩,⟨Z611,Z1866,(R u63 Z2811 63),Z4009⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2058 u112 112),Z3074,Z4128⟩,⟨(R (R Z1154 u31 31) u151 151),(R Z2302 u173 173),Z3317,(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1259 u27 27),Z2345,Z3639⟩,⟨Z401,(R (R Z1547 u93 93) u96 96),Z2682,(R Z3946 u96 96)⟩,⟨(R (R Z668 u79 79) u93 93),(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128),(R Z4033 u87 87)⟩,⟨(R u91 Z963 91),(R u34 Z2131 34),(R u63 Z3127 63),Z4156⟩⟩,⟨⟨Z175,(R u82 Z1332 82),(R u63 Z2396 63),Z3813⟩,⟨(R u65 Z449 65),Z1746,Z2732,(R (R Z3966 u79 79) u96 96)⟩,⟨(R (R Z748 u31 31) u143 143),(R Z1982 u167 167),(R (R Z2960 u123 123) u125 125),(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z1012 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3223,(R u82 Z1012 82)⟩⟩,⟨⟨Z244,Z1411,(R (R Z2537 u97 97) u114 114),(R Z3902 u93 93)⟩,⟨(R u91 Z546 91),(R u34 Z1813 34),Z2783,(R Z3987 u96 96)⟩,⟨Z791,Z2021,Z3004,Z4104⟩,⟨(R u82 Z1108 82),(R u107 Z2259 107),(R u63 Z3244 63),(R u82 Z1108 82)⟩⟩,⟨⟨Z318,(R (R Z1471 u31 31) u157 157),(R (R Z2641 u119 119) u123 123),(R Z3924 u93 93)⟩,⟨Z615,Z1881,(R u63 Z2820 63),Z4013⟩,⟨(R u82 (R u65 Z866 65) 82),Z2070,Z3087,Z4132⟩,⟨Z1187,Z2320,Z3328,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1286 u93 93),Z2364,Z3670⟩,⟨Z405,(R (R Z1629 u31 31) u160 160),Z2692,(R Z3952 u112 112)⟩,⟨Z703,(R u98 Z1938 98),(R Z2911 u128 128),(R Z4055 u93 93)⟩,⟨(R u18 Z974 18),(R u98 Z2152 98),(R u63 Z3137 63),Z4160⟩⟩,⟨⟨(R Z191 u66 66),(R u91 Z1369 91),Z2446,Z3850⟩,⟨Z486,Z1778,(R Z2751 u125 125),(R (R Z3972 u79 79) u112 112)⟩,⟨Z779,Z1991,Z2965,(R Z4075 u96 96)⟩,⟨Z1032,(R (R (R u107 Z2222 107) u111 111) u123 123),(R (R Z3227 u125 125) u128 128),Z1032⟩⟩,⟨⟨Z287,(R u91 Z1424 91),(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨(R u107 (R u91 Z558 91) 107),(R u98 Z1829 98),Z2793,Z3994⟩,⟨Z795,Z2031,(R Z3015 u114 114),Z4109⟩,⟨(R u82 Z1115 82),Z2276,(R u63 Z3267 63),(R u82 Z1115 82)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1502,(R (R Z2646 u119 119) u123 123),Z3930⟩,⟨Z621,Z1888,(R u63 Z2826 63),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z903 82),(R u107 Z2093 107),Z3111,(R Z4137 u112 112)⟩,⟨Z1192,(R (R Z2326 u111 111) u125 125),Z3495,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1229 u87 87) u96 96),Z2332,Z3560⟩,⟨Z387,Z1510,Z2664,Z3937⟩,⟨Z632,(R Z1899 u97 97),(R Z2881 u184 184),(R (R Z4025 u87 87) u112 112)⟩,⟨Z917,(R u107 Z2102 107),(R (R Z3119 u123 123) u128 128),Z4145⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1306 18),(R Z2377 u112 112),Z3756⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1668 1) 34),Z2700,Z3958⟩,⟨Z718,(R u98 Z1949 98),(R Z2937 u185 185),(R Z4061 u93 93)⟩,⟨(R u82 Z999 82),(R u98 Z2161 98),(R Z3198 u190 190),Z4165⟩⟩,⟨⟨(R u65 Z227 65),(R u95 (R u91 Z1379 91) 95),(R Z2459 u176 176),Z3866⟩,⟨(R Z509 u66 66),(R u107 Z1789 107),Z2757,(R Z3978 u79 79)⟩,⟨Z784,(R (R Z2009 u111 111) u119 119),Z2992,Z4083⟩,⟨Z1076,Z2241,(R u63 Z3234 63),Z1076⟩⟩,⟨⟨(R Z298 u66 66),Z1440,Z2603,Z3915⟩,⟨Z606,(R u98 Z1841 98),(R Z2804 u114 114),Z4005⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2047,(R u63 Z3029 63),(R Z4124 u112 112)⟩,⟨Z1139,(R Z2297 u173 173),(R u63 Z3272 63),Z1139⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,Z2342,Z3633⟩,⟨Z398,Z1525,Z2679,Z3942⟩,⟨Z653,(R Z1904 u97 97),Z2901,(R Z4030 u87 87)⟩,⟨(R u91 Z951 91),(R Z2115 u97 97),(R Z3123 u128 128),Z4153⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1325 82),(R u63 Z2385 63),Z3799⟩,⟨(R u65 Z443 65),(R u98 Z1736 98),(R Z2722 u181 181),(R Z3962 u79 79)⟩,⟨Z722,Z1961,Z2948,(R Z4065 u96 96)⟩,⟨(R u82 Z1009 82),(R u107 Z2200 107),Z3220,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1394,Z2499,(R Z3897 u79 79)⟩,⟨(R (R Z536 u27 27) u43 43),(R Z1795 u97 97),Z2779,(R Z3982 u87 87)⟩,⟨Z788,Z2016,Z2998,Z4095⟩,⟨(R u18 Z1094 18),(R u107 Z2253 107),(R u63 Z3239 63),(R u18 Z1094 18)⟩⟩,⟨⟨Z310,Z1467,Z2624,(R Z3919 u79 79)⟩,⟨Z612,Z1875,(R u63 Z2814 63),Z4010⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2059 u112 112),Z3075,Z4129⟩,⟨(R (R Z1155 u31 31) u151 151),Z2307,Z3318,(R (R Z1155 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨Z88,(R u91 Z1264 91),Z2361,Z3641⟩,⟨Z402,(R (R Z1548 u93 93) u96 96),Z2683,Z3947⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1932 98),(R Z2908 u119 119),(R (R Z4050 u93 93) u96 96)⟩,⟨(R Z966 u87 87),(R u98 Z2145 98),(R u63 Z3128 63),Z4157⟩⟩,⟨⟨Z176,(R u82 Z1334 82),(R u63 Z2398 63),Z3820⟩,⟨(R u65 Z450 65),Z1765,(R (R Z2747 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨(R (R Z749 u31 31) u143 143),(R Z1983 u167 167),(R (R Z2961 u123 123) u125 125),(R Z4071 u96 96)⟩,⟨Z1021,(R (R u107 Z2218 107) u111 111),(R (R Z3224 u125 125) u128 128),Z1021⟩⟩,⟨⟨Z275,Z1412,(R (R Z2538 u97 97) u114 114),(R Z3903 u96 96)⟩,⟨(R u107 Z547 107),(R u98 Z1826 98),Z2787,(R Z3988 u96 96)⟩,⟨Z792,Z2025,Z3007,(R Z4105 u112 112)⟩,⟨(R u82 Z1109 82),Z2265,(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u82 Z1109 82)⟩⟩,⟨⟨Z320,(R (R Z1473 u31 31) u157 157),(R (R Z2642 u119 119) u123 123),(R Z3925 u96 96)⟩,⟨Z616,Z1882,(R u63 Z2821 63),Z4014⟩,⟨(R u18 (R Z900 u2 2) 18),Z2083,(R Z3092 u188 188),(R Z4133 u112 112)⟩,⟨Z1189,(R (R Z2323 u111 111) u125 125),Z3422,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1288,Z2365,Z3703⟩,⟨(R u1 Z417 1),(R (R Z1630 u31 31) u160 160),Z2693,Z3953⟩,⟨Z705,(R u98 Z1942 98),Z2912,(R (R Z4056 u93 93) u112 112)⟩,⟨(R u18 Z983 18),(R u98 Z2154 98),(R u63 Z3138 63),Z4161⟩⟩,⟨⟨Z194,(R u91 Z1370 91),Z2448,Z3854⟩,⟨Z488,Z1779,(R (R Z2752 u119 119) u125 125),(R Z3973 u79 79)⟩,⟨Z780,Z1997,Z2966,(R Z4076 u96 96)⟩,⟨Z1038,Z2223,(R Z3228 u125 125),Z1038⟩⟩,⟨⟨Z288,(R u91 Z1428 91),(R u34 (R u18 Z2560 18) 34),(R Z3909 u112 112)⟩,⟨Z565,(R u98 Z1836 98),Z2794,Z3997⟩,⟨Z796,Z2040,(R Z3016 u114 114),Z4110⟩,⟨(R u82 Z1119 82),Z2284,(R u63 Z3268 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z1503,Z2647,(R Z3931 u112 112)⟩,⟨Z622,Z1892,Z2829,(R (R Z4019 u87 87) u96 96)⟩,⟨(R u82 Z906 82),(R u107 Z2094 107),Z3112,(R Z4138 u112 112)⟩,⟨Z1200,(R (R Z2328 u111 111) u125 125),Z3496,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1230 u87 87) u96 96),Z2333,Z3602⟩,⟨Z391,Z1513,Z2670,Z3938⟩,⟨Z633,(R Z1900 u97 97),(R Z2883 u184 184),(R Z4026 u87 87)⟩,⟨Z924,(R u107 Z2103 107),(R (R Z3120 u123 123) u128 128),Z4147⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1316 82),(R Z2378 u112 112),Z3767⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1669 1) 34),Z2706,Z3959⟩,⟨Z719,(R u98 Z1950 98),(R Z2938 u185 185),(R Z4062 u93 93)⟩,⟨(R u82 Z1000 82),(R u98 Z2163 98),(R Z3199 u190 190),Z4166⟩⟩,⟨⟨(R u65 Z231 65),(R u91 Z1381 91),(R Z2460 u176 176),Z3868⟩,⟨Z512,(R u107 Z1790 107),Z2761,(R Z3979 u79 79)⟩,⟨Z785,(R (R Z2010 u111 111) u119 119),Z2994,(R Z4085 u112 112)⟩,⟨(R u18 Z1081 18),Z2242,(R u63 Z3235 63),(R u18 Z1081 18)⟩⟩,⟨⟨Z300,Z1455,(R Z2615 u179 179),Z3916⟩,⟨Z607,Z1850,(R Z2805 u114 114),Z4006⟩,⟨(R u18 (R u1 Z833 1) 18),Z2053,(R (R Z3042 u27 27) u43 43),Z4125⟩,⟨(R (R Z1151 u31 31) u151 151),(R Z2299 u173 173),(R u63 Z3273 63),(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1242,Z2343,Z3635⟩,⟨Z399,Z1545,Z2680,(R Z3943 u87 87)⟩,⟨(R (R Z665 u79 79) u93 93),Z1905,Z2904,(R Z4031 u87 87)⟩,⟨(R u91 Z952 91),Z2117,(R u63 Z3125 63),Z4154⟩⟩,⟨⟨Z172,(R u82 Z1328 82),(R u63 Z2390 63),Z3800⟩,⟨(R u65 Z446 65),(R u98 Z1739 98),(R Z2724 u181 181),(R (R Z3963 u79 79) u87 87)⟩,⟨Z723,Z1968,Z2958,(R Z4067 u96 96)⟩,⟨(R u82 Z1010 82),(R u107 Z2205 107),Z3221,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1406,Z2511,Z3899⟩,⟨(R u91 Z541 91),Z1799,Z2781,(R Z3985 u93 93)⟩,⟨Z789,Z2019,Z3001,Z4097⟩,⟨(R u82 Z1103 82),(R u107 Z2257 107),(R u63 Z3241 63),(R u82 Z1103 82)⟩⟩,⟨⟨Z314,(R (R Z1469 u31 31) u157 157),Z2630,Z3921⟩,⟨Z613,Z1877,(R u63 Z2815 63),Z4011⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2063 u112 112),Z3079,Z4130⟩,⟨Z1182,Z2309,Z3325,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u91 Z1265 91),Z2362,Z3644⟩,⟨Z403,Z1617,Z2690,Z3949⟩,⟨Z681,(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128),(R Z4051 u93 93)⟩,⟨Z970,(R u98 Z2148 98),(R u63 Z3135 63),Z4158⟩⟩,⟨⟨Z184,Z1337,(R u63 Z2402 63),Z3823⟩,⟨(R u65 Z452 65),(R Z1770 u43 43),(R (R Z2748 u119 119) u125 125),(R Z3969 u79 79)⟩,⟨Z777,(R Z1984 u167 167),(R Z2962 u123 123),(R Z4073 u96 96)⟩,⟨Z1023,(R (R (R u107 Z2219 107) u111 111) u123 123),(R (R Z3225 u125 125) u128 128),Z1023⟩⟩,⟨⟨Z277,Z1413,(R (R Z2539 u97 97) u114 114),Z3904⟩,⟨(R u107 (R u91 Z548 91) 107),(R u98 Z1827 98),Z2788,Z3991⟩,⟨Z793,Z2028,Z3010,Z4106⟩,⟨(R u82 Z1113 82),Z2269,(R u63 Z3265 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z330,Z1500,(R Z2644 u123 123),Z3926⟩,⟨Z617,Z1886,(R u63 Z2823 63),Z4015⟩,⟨(R u82 Z901 82),(R Z2088 u43 43),(R Z3094 u188 188),(R Z4135 u112 112)⟩,⟨Z1190,(R Z2324 u111 111),Z3488,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1290 18),Z2374,Z3706⟩,⟨(R u1 Z420 1),(R (R Z1631 u31 31) u160 160),(R Z2696 u114 114),Z3955⟩,⟨Z707,(R u98 Z1943 98),Z2916,(R Z4057 u93 93)⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),(R u63 Z3139 63),Z4162⟩⟩,⟨⟨(R u1 Z211 1),(R u95 (R u91 Z1372 91) 95),(R Z2456 u176 176),Z3855⟩,⟨Z491,(R u107 Z1780 107),Z2753,(R Z3975 u79 79)⟩,⟨Z781,(R (R Z2005 u111 111) u119 119),Z2971,(R Z4077 u96 96)⟩,⟨Z1043,Z2235,(R Z3229 u128 128),Z1043⟩⟩,⟨⟨Z289,(R u91 Z1429 91),(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z575,(R u98 Z1837 98),Z2795,Z3998⟩,⟨Z797,Z2041,(R Z3017 u114 114),Z4111⟩,⟨(R u82 Z1120 82),Z2285,(R u63 Z3269 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z1504,Z2652,Z3934⟩,⟨Z628,Z1893,Z2859,(R Z4020 u87 87)⟩,⟨(R u82 Z907 82),Z2096,Z3113,(R Z4139 u112 112)⟩,⟨Z1202,Z2329,Z3498,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1232 u87 87) u96 96),Z2339,Z3613⟩,⟨Z392,Z1515,Z2671,Z3939⟩,⟨Z634,(R Z1901 u97 97),(R Z2884 u184 184),(R Z4028 u87 87)⟩,⟨Z936,(R u107 Z2106 107),(R Z3121 u123 123),Z4149⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1319 82),(R Z2379 u112 112),Z3793⟩,⟨(R u65 Z440 65),(R u34 (R Z1729 u2 2) 34),Z2709,Z3960⟩,⟨Z720,Z1955,Z2946,(R Z4063 u93 93)⟩,⟨(R u82 Z1007 82),Z2166,(R Z3200 u190 190),Z4167⟩⟩,⟨⟨(R u65 Z232 65),(R u95 (R u91 Z1384 91) 95),(R Z2461 u176 176),Z3895⟩,⟨Z513,Z1791,Z2776,(R Z3980 u79 79)⟩,⟨Z786,Z2011,Z2995,Z4091⟩,⟨(R u18 Z1083 18),(R Z2247 u43 43),(R u63 Z3237 63),(R u18 Z1083 18)⟩⟩,⟨⟨Z308,Z1456,(R Z2616 u179 179),Z3917⟩,⟨Z610,Z1852,(R u63 Z2808 63),Z4008⟩,⟨(R u18 (R u1 Z838 1) 18),Z2056,Z3071,Z4127⟩,⟨(R (R Z1153 u31 31) u151 151),(R Z2300 u173 173),(R u63 Z3274 63),(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1254,Z2344,Z3637⟩,⟨Z400,Z1546,Z2681,(R Z3945 u93 93)⟩,⟨(R (R Z667 u79 79) u93 93),(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),(R Z4032 u87 87)⟩,⟨Z953,(R u34 Z2128 34),(R u63 Z3126 63),Z4155⟩⟩,⟨⟨Z173,(R u82 Z1329 82),(R u63 Z2392 63),Z3810⟩,⟨(R u65 Z447 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2726 u181 181),(R (R Z3965 u79 79) u93 93)⟩,⟨(R (R Z747 u31 31) u143 143),(R Z1979 u167 167),(R (R Z2959 u123 123) u125 125),(R Z4069 u96 96)⟩,⟨(R u82 Z1011 82),(R u107 Z2211 107),Z3222,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1407,Z2525,(R Z3900 u87 87)⟩,⟨(R u107 Z542 107),(R u34 Z1801 34),Z2782,(R Z3986 u93 93)⟩,⟨Z790,Z2020,Z3003,Z4099⟩,⟨(R u82 Z1107 82),(R u107 Z2258 107),(R u63 Z3242 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z317,(R (R Z1470 u31 31) u157 157),Z2636,(R Z3922 u87 87)⟩,⟨Z614,Z1880,(R u63 Z2817 63),Z4012⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,Z3081,Z4131⟩,⟨Z1184,Z2311,Z3327,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u91 Z1277 91),Z2363,Z3661⟩,⟨Z404,(R (R Z1628 u31 31) u160 160),Z2691,Z3951⟩,⟨Z700,(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128),(R Z4053 u93 93)⟩,⟨(R u18 Z972 18),(R u98 Z2151 98),(R u63 Z3136 63),Z4159⟩⟩,⟨⟨Z185,(R u95 (R u91 Z1368 91) 95),Z2440,Z3848⟩,⟨Z455,(R u107 Z1777 107),(R (R Z2750 u119 119) u125 125),(R Z3971 u79 79)⟩,⟨Z778,Z1985,(R (R Z2964 u123 123) u125 125),(R Z4074 u96 96)⟩,⟨Z1027,(R (R (R u107 Z2221 107) u111 111) u123 123),(R (R Z3226 u125 125) u128 128),Z1027⟩⟩,⟨⟨Z282,(R u91 Z1423 91),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨(R u107 (R u91 Z554 91) 107),(R u98 Z1828 98),Z2789,Z3993⟩,⟨Z794,Z2029,(R Z3013 u114 114),Z4108⟩,⟨(R u82 Z1114 82),(R Z2275 u112 112),(R u63 Z3266 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z333,Z1501,(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨Z618,Z1887,(R u63 Z2824 63),Z4016⟩,⟨(R u82 Z902 82),(R u107 Z2091 107),(R Z3096 u188 188),(R Z4136 u112 112)⟩,⟨Z1191,(R (R Z2325 u111 111) u125 125),Z3493,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1299 18),Z2375,Z3725⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1663 1) 34),(R Z2697 u114 114),Z3956⟩,⟨Z715,(R u98 Z1944 98),Z2926,(R Z4059 u93 93)⟩,⟨(R u82 Z997 82),(R u98 Z2158 98),(R u63 Z3140 63),Z4163⟩⟩,⟨⟨(R u65 Z225 65),(R u95 (R u91 Z1373 91) 95),(R Z2457 u176 176),Z3856⟩,⟨Z497,(R u107 Z1781 107),Z2755,(R Z3976 u79 79)⟩,⟨Z782,(R Z2006 u111 111),Z2972,(R Z4078 u96 96)⟩,⟨Z1059,Z2236,(R u63 Z3232 63),Z1059⟩⟩,⟨⟨Z293,(R u91 Z1430 91),Z2594,Z3913⟩,⟨Z593,(R u98 Z1838 98),Z2799,(R Z3999 u112 112)⟩,⟨Z814,Z2043,(R u63 Z3019 63),Z4112⟩,⟨(R u82 Z1121 82),Z2286,(R u63 Z3270 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z1507,Z2653,Z3935⟩,⟨Z630,Z1894,Z2869,(R Z4022 u87 87)⟩,⟨(R u82 Z910 82),Z2097,Z3117,(R Z4140 u112 112)⟩,⟨Z1224,Z2330,Z3506,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
