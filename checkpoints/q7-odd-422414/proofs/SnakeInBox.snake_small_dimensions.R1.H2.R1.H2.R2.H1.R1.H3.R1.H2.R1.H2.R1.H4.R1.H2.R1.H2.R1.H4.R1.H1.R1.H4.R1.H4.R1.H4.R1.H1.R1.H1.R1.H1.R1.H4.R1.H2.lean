import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 6510223433) (lf 1925307)) (node (node (lf 783713206245908618) (lf 15436791894) (lf 783713206245908618) (lf 783713206245908618)) (lf 133602945163411) (lf 66526963769429) (lf 3350935)) (node (lf 6715326495144419672198) (lf 9150449853405433594008) (lf 193520556802136) (lf 3219847)) (node (lf 10671562897) (lf 1646787) (lf 132507057856689) (lf 10940039198))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 102157552558725185994768402) (lf 3195139)) (node (node (lf 3422773267) (lf 15436873824) (lf 3422773267) (lf 3422773267)) (lf 16443187381) (lf 136903762026649) (lf 3162451)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 860261) (lf 117657408552976)) (node (lf 864778000343957648) (lf 4899528713) (lf 16443662515) (lf 136350046027806))) (node (node (node (lf 5033287691) (lf 12885729344) (lf 5033287691) (lf 5033287691)) (lf 96768768655502) (lf 14564368595) (lf 3522841)) (node (node (lf 117110136348821) (lf 16913309820) (lf 117110136348821) (lf 117110136348821)) (lf 101167352037526) (lf 990912328639266970) (lf 3440993)) (node (lf 102814874558611) (lf 106115557138589) (lf 1908841) (lf 10201096216)) (node (lf 1482915) (lf 6107521035) (lf 112434528969722038816768052) (lf 15033172003))) (node (node (node (lf 918828891648401546) (lf 1884227) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607913) (lf 119311441748119) (lf 3244331)) (node (lf 84023517546404981246148614) (lf 106115288719541) (lf 123709890977949) (lf 3482023)) (node (lf 12684861589) (lf 106115557171377) (lf 130307900137643) (lf 100066027552796)) (node (lf 127005875298439) (lf 15906513101) (lf 1693419987324829752) (lf 12886327360)))) (node (node (node (node (lf 1597575) (lf 123157516910646) (lf 1597575) (lf 1597575)) (lf 96218878664843) (lf 132506252353741) (lf 1711436585663037532)) (node (node (lf 10035389090457605750792) (lf 136353804124246) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8929061901273685835922) (lf 66526426767385) (lf 3473729)) (node (lf 48929945346057) (lf 1531963) (lf 123709890961617) (lf 3441021)) (node (lf 15100797073) (lf 1745097) (lf 1085497268139327664) (lf 105563719991326))) (node (node (node (lf 7305658333200028598407) (lf 15369453626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686315) (lf 118211795902611) (lf 3350935)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 136903761928345) (lf 3424599)) (node (lf 32437539397651) (lf 33539064504349) (lf 1908965) (lf 16107307024)) (node (lf 319523) (lf 99135754527527676485877768) (lf 16309313715) (lf 12214255651))) (node (node (node (lf 11476770955) (lf 16107700288) (lf 11476770955) (lf 11476770955)) (lf 35737416572945) (lf 14832836821) (lf 3408159)) (node (node (lf 17044108140563) (lf 16644882552) (lf 17044108140563) (lf 17044108140563)) (lf 31339772813337) (lf 68725987057755) (lf 3162467)) (node (lf 120409073885339) (lf 139100905971869) (lf 132506789404873) (lf 123155503644696)) (node (lf 1482925) (lf 1679437) (lf 136905641320629) (lf 1916963))) (node (node (node (lf 1140973579) (lf 1966147) (lf 1140973579) (lf 1140973579)) (lf 1466419) (lf 972895731106496662) (lf 3162419)) (node (lf 87421443301511) (lf 106115288719513) (lf 123709890863261) (lf 3506547)) (node (lf 157232243359766) (lf 106115490054320) (lf 1941613) (lf 13087506460)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 136905574121688) (lf 14631157850)))) (node (node (node (node (lf 1335443) (lf 15704965174) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 132506252353681) (lf 16980549869)) (node (node (lf 14026940557) (lf 15369715802) (lf 14026940557) (lf 14026940557)) (lf 4094107701) (lf 123709622509769) (lf 3178821)) (node (lf 10330573028832560988168) (lf 1414162721943142426) (lf 123709823844560) (lf 83572547584016)) (node (lf 15100780697) (lf 1876181) (lf 1990771) (lf 119857371365406))) (node (node (node (lf 40134926082057) (lf 133053390143546) (lf 40134926082057) (lf 40134926082057)) (lf 11879686285) (lf 8043744303020015894674) (lf 3326221)) (node (node (lf 12013756563) (lf 1917157) (lf 12013756563) (lf 12013756563)) (lf 1396146124410372118) (lf 1794139) (lf 3391835)) (node (lf 32437673615379) (lf 68723839311917) (lf 128108608643239) (lf 85772107743256)) (node (lf 1368227) (lf 14564335817) (lf 2007157) (lf 12885426211))) (node (node (node (lf 11476885643) (lf 14362001475) (lf 11476885643) (lf 11476885643)) (lf 132503030849709) (lf 14832803989) (lf 3522847)) (node (node (lf 30238247673863) (lf 16644915320) (lf 30238247673863) (lf 30238247673863)) (lf 66524816023607) (lf 68725718605853) (lf 3211625)) (node (lf 120407194820747) (lf 9298010295745849426076) (lf 136905372803273) (lf 15704719384)) (node (lf 1368103) (lf 7315529805) (lf 9298276040563618513108) (lf 16241279011))) (node (node (node (lf 2080497671) (lf 16643981379) (lf 2080497671) (lf 2080497671)) (lf 92484965266054652776169490) (lf 1777753) (lf 3424567)) (node (lf 118209782161559) (lf 136901614297241) (lf 9298167940976811344076) (lf 3252619)) (node (lf 10671579287) (lf 680003) (lf 132507057873101) (lf 15369207836)) (node (lf 3825606697) (lf 663567) (lf 2072819) (lf 1884334)))) (node (node (node (node (lf 2617434119) (lf 138550679928886) (lf 2617434119) (lf 2617434119)) (lf 8633913990596238000266) (lf 1728595) (lf 139104664395965)) (node (node (lf 1543675923) (lf 133055537627226) (lf 1543675923) (lf 1543675923)) (lf 12685058227) (lf 119311441666201) (lf 3342661)) (node (lf 14563877013) (lf 12550824107) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 12953264273) (lf 127008023060679) (lf 1666395641519685682) (lf 15436333086))) (node (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (lf 97318524477583) (lf 6241820755) (lf 3277077)) (node (node (lf 1220629) (lf 16242221170) (lf 1220629) (lf 1220629)) (lf 100617327796375) (lf 1558296054712647754) (lf 3244381)) (node (lf 50031738707979) (lf 106115557187741) (lf 127558852821158) (lf 11678187544)) (node (lf 368681) (lf 14564270217) (lf 68727329415253) (lf 14362001443))) (node (node (node (lf 24740957921293) (lf 15033172035) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607919) (lf 1540279456911474710) (lf 3260709)) (node (node (lf 30238650327047) (lf 16913399932) (lf 30238650327047) (lf 30238650327047)) (lf 66524816023605) (lf 105180088500219139439820828) (lf 3244397)) (node (lf 8043618172539877081226) (lf 1441187618913452080) (lf 9150666052578913616040) (lf 138548666662936)) (node (lf 127005875314855) (lf 14027432139) (lf 2039929) (lf 16912449571))) (node (node (node (lf 96217938911371) (lf 119861129461846) (lf 96217938911371) (lf 96217938911371)) (lf 133602945179827) (lf 66526963769431) (lf 3391803)) (node (lf 100615985488007) (lf 136902151184553) (lf 9298154428528259072156) (lf 3449251)) (node (lf 10671595673) (lf 1728707) (lf 132507057627309) (lf 133051376877596)) (node (lf 12416524455) (lf 1504246260973486094) (lf 1990891) (lf 16644423800))))) (node (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 5436416017) (lf 1794235)) (node (node (lf 783713206245908614) (lf 15705227350) (lf 783713206245908614) (lf 783713206245908614)) (lf 6863008549520194945170) (lf 66526426865689) (lf 3375425)) (node (lf 7895918115861830975622) (lf 9150418326558640242840) (lf 193520556802128) (lf 3375485)) (node (lf 12953313433) (lf 1679555) (lf 132506789224625) (lf 11678236702))) (node (node (node (lf 11208417415) (lf 119859250413626) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 102158438002440724053245970) (lf 3260675)) (node (node (lf 5570256915) (lf 15705309280) (lf 5570256915) (lf 5570256915)) (lf 12685058197) (lf 136904298930377) (lf 3277139)) (node (lf 1269787) (lf 35738222026797) (lf 893029) (lf 119856431841296)) (node (lf 1008893188419813520) (lf 5973352521) (lf 134706483716307) (lf 138549069316126))) (node (node (node (lf 2885902347) (lf 15369502784) (lf 2885902347) (lf 2885902347)) (lf 96218677297294) (lf 14832804051) (lf 3391773)) (node (node (lf 954848893111279762) (lf 1917158) (lf 954848893111279762) (lf 954848893111279762)) (lf 100617260679318) (lf 1810525) (lf 3490145)) (node (lf 120407060603027) (lf 139101174472885) (lf 66527500509225) (lf 13087473688)) (node (lf 1417385) (lf 1053962173263995074) (lf 112434676557187076642734132) (lf 15033720928))) (node (node (node (lf 918828892453732493) (lf 1884355) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607889) (lf 119311441649815) (lf 3309867)) (node (lf 87421443301523) (lf 101717107974297) (lf 139103322218709) (lf 3359091)) (node (lf 8117414155484147122316) (lf 12953559225) (lf 15772442827) (lf 102265050841116)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 136905641238745) (lf 1425475)))) (node (node (node (node (lf 1204363) (lf 12214640694) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 132505178579089) (lf 1711436585663037500)) (node (node (lf 10035389090457605734408) (lf 138552827412566) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1482805) (lf 123709622509781) (lf 3506497)) (node (lf 10330573011789929414664) (lf 1414163272303001642) (lf 15101305049) (lf 3506557)) (node (lf 15101075615) (lf 1876169) (lf 132506990543024) (lf 10603749406))) (node (node (node (lf 13745036271623) (lf 15436562490) (lf 13745036271623) (lf 13745036271623)) (lf 12684992683) (lf 133605361377491) (lf 3449251)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828646) (lf 9150593986187843240136) (lf 3490135)) (node (lf 32437539397643) (lf 68723570860077) (lf 1941733) (lf 133050571571216)) (node (lf 352291) (lf 14027399367) (lf 16309182643) (lf 12215148598))) (node (node (node (lf 10403045515) (lf 133053792796736) (lf 10403045515) (lf 10403045515)) (lf 1369121227708629008) (lf 16443449557) (lf 3440927)) (node (node (lf 17044108140551) (lf 16913318012) (lf 17044108140551) (lf 17044108140551)) (lf 66524279136309) (lf 53332555816989) (lf 3228003)) (node (lf 102815008776339) (lf 139100905906333) (lf 132506789404841) (lf 10201374744)) (node (lf 1876141) (lf 5436448843) (lf 139104933028053) (lf 1917091))) (node (node (node (lf 1140973575) (lf 1966275) (lf 1140973575) (lf 1140973575)) (lf 32439284441139) (lf 118761685926038) (lf 3391797)) (node (lf 100615985504407) (lf 136902151184567) (lf 139103322218653) (lf 3539315)) (node (lf 157232243359758) (lf 1597507) (lf 68726792233005) (lf 117658213859356)) (node (lf 1384489) (lf 8707854109071898132620) (lf 136905574121656) (lf 15033811040)))) (node (node (node (node (lf 1597587) (lf 16107618358) (lf 1597587) (lf 1597587)) (lf 6862972516324592599178) (lf 1008921229187940496) (lf 16980484317)) (node (node (lf 11879456905) (lf 15436824666) (lf 11879456905) (lf 11879456905)) (lf 7852204085) (lf 136904298930391) (lf 3195205)) (node (lf 10268893333) (lf 103916399648939) (lf 1859683) (lf 85771570872336)) (node (lf 12953297041) (lf 1026937276964864194) (lf 64329148424243) (lf 123155906297886))) (node (node (node (lf 900812294115631238) (lf 136351925076026) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 8929188018558074372242) (lf 3457297)) (node (node (lf 14161240211) (lf 1966181) (lf 14161240211) (lf 14161240211)) (lf 101717107957927) (lf 51133398278219) (lf 3440987)) (node (lf 32437673615371) (lf 68723839311901) (lf 128108608413863) (lf 86871619387416)) (node (lf 1400995) (lf 15638077641) (lf 68727597867123) (lf 12886237248))) (node (node (node (lf 13624369291) (lf 14362894422) (lf 13624369291) (lf 13624369291)) (lf 106114751783081) (lf 16443416725) (lf 3178789)) (node (node (lf 47832447000599) (lf 16913350780) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136297) (lf 68725987057749) (lf 3309929)) (node (lf 8043618172539944263826) (lf 9298023808193998979228) (lf 136905372803241) (lf 16107372568)) (node (lf 1324080283297005574) (lf 5436448781) (lf 9150688575524852891828) (lf 16241680498))) (node (node (node (lf 96216999387275) (lf 16644595832) (lf 96216999387275) (lf 96216999387275)) (lf 92487031301390908245950482) (lf 53332287348821) (lf 3506487)) (node (lf 100615985488019) (lf 106115288703129) (lf 8265136760400524181660) (lf 3375481)) (node (lf 10671579279) (lf 811075) (lf 132507057873069) (lf 15436316700)) (node (lf 7046832169) (lf 614471) (lf 2072811) (lf 1917102)))) (node (node (node (node (lf 4764917767) (lf 105565599039546) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 63228026200147) (lf 1139544861982818492)) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 136903762043033) (lf 3457353)) (node (lf 119309428007061) (lf 12550758555) (lf 8929260084949279064226) (lf 102264245534736)) (node (lf 15100747921) (lf 127008023044231) (lf 1666395090623021106) (lf 15704768542))) (node (node (node (lf 1006739467) (lf 117660629778496) (lf 1006739467) (lf 1006739467)) (lf 96218744414351) (lf 7852433491) (lf 3211543)) (node (node (lf 29139004497941) (lf 16643981413) (lf 29139004497941) (lf 29139004497941)) (lf 828762948696850582) (lf 1558296054712647706) (lf 3318163)) (node (lf 87421711769747) (lf 139101174472891) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 68727329415221) (lf 14362632278))) (node (node (node (lf 42333143965709) (lf 15033983072) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849681) (lf 1540279456911376406) (lf 3326245)) (node (node (lf 47830836371463) (lf 136355683172466) (lf 47830836371463) (lf 47830836371463)) (lf 66524816023593) (lf 123709890978005) (lf 3309933)) (node (lf 1286173) (lf 175926223011896) (lf 15906726115) (lf 86871887822876)) (node (lf 100617059360903) (lf 14832738507) (lf 1693419988130267224) (lf 16912769148))) (node (node (node (lf 96217938911367) (lf 123159664394326) (lf 96217938911367) (lf 96217938911367)) (lf 102816485367955) (lf 53332287348761) (lf 3440955)) (node (lf 118208171532423) (lf 136902151184537) (lf 1843297) (lf 3506553)) (node (lf 10671595665) (lf 1859779) (lf 9298240007368016167084) (lf 136349911810076)) (node (lf 15637749927) (lf 1712209) (lf 1990875) (lf 16912859260))))) (node (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 1342096881098178570) (lf 6510223377) (lf 1135040162709586106)) (node (node (lf 1187857) (lf 16107880534) (lf 1187857) (lf 1187857)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3408193)) (node (lf 7896026202252887867526) (lf 9150449853405433495704) (lf 193520556769360) (lf 3391869)) (node (lf 15100797081) (lf 1745091) (lf 132506990739664) (lf 100066161770526))) (node (node (node (lf 13355901063) (lf 123157785346106) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 120410953392339) (lf 3293443)) (node (node (lf 5570453523) (lf 16107962464) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 123709622395033) (lf 3359063)) (node (lf 32437673631771) (lf 35738222026781) (lf 958565) (lf 15436218384)) (node (lf 1008911880251703440) (lf 7047094345) (lf 134706483585203) (lf 1425443))) (node (node (node (lf 5033517067) (lf 15436611648) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 16443416787) (lf 3490077)) (node (node (lf 954862087519273109) (lf 1966310) (lf 954862087519273109) (lf 954862087519273109)) (lf 1515577) (lf 53332555817045) (lf 3514795)) (node (lf 102814874558603) (lf 106115557073053) (lf 1621353596925313064) (lf 117657945423896)) (node (lf 1482921) (lf 981896882577490058) (lf 139104933028083) (lf 1884195))) (node (node (node (lf 1171471) (lf 1916995) (lf 1171471) (lf 1171471)) (lf 7084346957107568115856) (lf 118211661586583) (lf 3326251)) (node (lf 100615582834835) (lf 136901614297269) (lf 123709890928797) (lf 3391859)) (node (lf 1302559) (lf 12953559217) (lf 15772442795) (lf 105563585773596)) (node (lf 8486322024707362447522) (lf 15906611405) (lf 136905641238713) (lf 1597614)))) (node (node (node (node (lf 1335435) (lf 15369420854) (lf 1335435) (lf 1335435)) (lf 102816082649227) (lf 132506252353737) (lf 1711436585662906428)) (node (node (lf 11879456911) (lf 123159932829786) (lf 11879456911) (lf 11879456911)) (lf 3825639475) (lf 136903762043093) (lf 3522881)) (node (lf 10330573028832560988180) (lf 1414163272303001626) (lf 15101305041) (lf 3539325)) (node (lf 10537345169) (lf 1745101) (lf 132506722107568) (lf 13087522846))) (node (node (node (lf 22541666230281) (lf 15704997946) (lf 22541666230281) (lf 22541666230281)) (lf 15906218155) (lf 120410953375891) (lf 3514795)) (node (node (lf 12013723795) (lf 1884389) (lf 12013723795) (lf 12013723795)) (lf 1396146674501828630) (lf 8265118743802991411352) (lf 3539287)) (node (lf 50029725442059) (lf 68723570860061) (lf 2007269) (lf 136349106503696)) (node (lf 417827) (lf 14564270279) (lf 133605898215603) (lf 12482723875))) (node (node (node (lf 11476787339) (lf 136352327729216) (lf 11476787339) (lf 11476787339)) (lf 106114751783085) (lf 14564368533) (lf 3473695)) (node (node (lf 30238650343447) (lf 1966314) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 68725718605909) (lf 3309923)) (node (lf 120407194820755) (lf 9298023808194401697948) (lf 136904835915977) (lf 15369175064)) (node (lf 1876149) (lf 7315497035) (lf 139104933028021) (lf 1966115))) (node (node (node (lf 2080514063) (lf 16241279043) (lf 2080514063) (lf 2080514063)) (lf 63225610018867) (lf 118761685827734) (lf 3359031)) (node (lf 118208171548823) (lf 101717107875993) (lf 139103053717661) (lf 3309941)) (node (lf 157232243326990) (lf 581699) (lf 1639370194458083372) (lf 119857237147676)) (node (lf 3288670247) (lf 663627) (lf 136905573990584) (lf 1425509)))) (node (node (node (node (lf 873787397950750854) (lf 133053121708086) (lf 873787397950750854) (lf 873787397950750854)) (lf 8633913991695816810658) (lf 1080987069898653840) (lf 16980484285)) (node (node (lf 7674638247921714299016) (lf 15705260122) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 93091568025198314593337364) (lf 123709622509721) (lf 3227973)) (node (lf 12416393367) (lf 12685107379) (lf 1594329250314862626) (lf 86871082516496)) (node (lf 15100780689) (lf 1630279) (lf 1666395641519816786) (lf 10604027934))) (node (node (node (lf 900812294652502150) (lf 138550948364346) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 8929206032956583854226) (lf 3522833)) (node (node (lf 14161436819) (lf 1966309) (lf 14161436819) (lf 14161436819)) (lf 101717107957911) (lf 51133398278171) (lf 3490139)) (node (lf 50029859659787) (lf 106115557187765) (lf 127008828350631) (lf 10200834072)) (node (lf 1466531) (lf 14027399305) (lf 66528306159701) (lf 1335363))) (node (node (node (lf 13624500363) (lf 14630469699) (lf 13624500363) (lf 13624500363)) (lf 132503030849705) (lf 1761367) (lf 3195173)) (node (node (lf 30238650327059) (lf 16242311282) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136281) (lf 68725987057741) (lf 3342697)) (node (lf 8043618172539944263818) (lf 1581121) (lf 8855486620552901755048) (lf 133051108442136)) (node (lf 100617059377319) (lf 7315628109) (lf 9298262528114529304756) (lf 16643981347))) (node (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (lf 102816619602099) (lf 66526426882133) (lf 3522871)) (node (lf 118208171532435) (lf 136902151184565) (lf 9298167940976811344028) (lf 3408249)) (node (lf 10671546511) (lf 1630403) (lf 139104396091597) (lf 15704752156)) (node (lf 7046897705) (lf 614415) (lf 2072795) (lf 1966254)))) (node (node (node (node (lf 10134610055) (lf 12482797626) (lf 10134610055) (lf 10134610055)) (lf 3020251149) (lf 63228026216531) (lf 3162371)) (node (node (lf 3422740499) (lf 138553095848026) (lf 3422740499) (lf 3422740499)) (lf 12685090997) (lf 136904298930389) (lf 3359055)) (node (lf 14563877001) (lf 846779546229620890) (lf 8929278099347788546210) (lf 105562780467216)) (node (lf 15101075609) (lf 963880284776317062) (lf 16443662563) (lf 16107421726))) (node (node (node (lf 1812045835) (lf 119859653066816) (lf 1812045835) (lf 1812045835)) (lf 96768768688294) (lf 6241853525) (lf 3424537)) (node (node (lf 10182981059645553156114) (lf 16644874360) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101167352135846) (lf 1558296054712582170) (lf 3375457)) (node (lf 87421711769739) (lf 103916399665309) (lf 127558852591782) (lf 102264782405656)) (node (lf 1384611) (lf 1663051) (lf 68727597867093) (lf 14630469667))) (node (node (node (lf 9887797121270329483274) (lf 827459) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132504104607917) (lf 1540278906820018198) (lf 3162407)) (node (node (lf 47832447049751) (lf 138554706460786) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023577) (lf 123709890977997) (lf 3342701)) (node (lf 10478164998020038606868) (lf 175926223011888) (lf 130307900334251) (lf 10940022812)) (node (lf 127005875364007) (lf 15906480331) (lf 1693419988130267192) (lf 12215238710))) (node (node (node (lf 711647915559436422) (lf 14362124374) (lf 711647915559436422) (lf 711647915559436422)) (lf 102816619585683) (lf 66526426882121) (lf 3506491)) (node (lf 118209782210711) (lf 136901614182553) (lf 1585320401323098192) (lf 3539321)) (node (lf 12953313437) (lf 630857) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 12416589993) (lf 6510223437) (lf 1990843) (lf 102266795671606))))) (node (node (node (node (node (lf 1335431) (lf 119858981978166) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 53331750363153) (lf 2072701)) (node (node (lf 10035389090457605750796) (lf 133055269191766) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8929061900174174208146) (lf 66526963769369) (lf 3440961)) (node (lf 1253401) (lf 9150449853405299277976) (lf 1585320401323098192) (lf 3416479)) (node (lf 12953313425) (lf 1679561) (lf 132506990739632) (lf 102265185058846))) (node (node (node (lf 13356032135) (lf 12483076154) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 133605092925651) (lf 3326211)) (node (node (lf 10134659219) (lf 133055940280416) (lf 10134659219) (lf 10134659219)) (lf 9002857885867424759956) (lf 136904298930329) (lf 3408215)) (node (lf 50029859676187) (lf 68723839311931) (lf 1876195) (lf 15704653840)) (node (lf 1008911880117485712) (lf 7047159881) (lf 16309313747) (lf 1425571))) (node (node (node (lf 9597722763) (lf 15705047104) (lf 9597722763) (lf 9597722763)) (lf 35737416605713) (lf 14295916693) (lf 3359007)) (node (node (lf 1237015) (lf 16242229362) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 53332555817037) (lf 3539297)) (node (lf 120407060603019) (lf 139101174472877) (lf 136905372803303) (lf 119856968712216)) (node (lf 1876137) (lf 1053954476615417994) (lf 136905641320661) (lf 1884323))) (node (node (node (lf 17043571204107) (lf 1917123) (lf 17043571204107) (lf 17043571204107)) (lf 8855301943827363070096) (lf 118761685926086) (lf 3211569)) (node (lf 118207768879251) (lf 106115288719529) (lf 139103322218701) (lf 3424627)) (node (lf 1288046537603203086) (lf 12953526449) (lf 1062978719843958954) (lf 10469531676)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 136904835801273) (lf 14362722390)))) (node (node (node (node (lf 1597579) (lf 15436529718) (lf 1597579) (lf 1597579)) (lf 129205167055019) (lf 132505178546321) (lf 1711436585126035516)) (node (node (lf 14026940559) (lf 14630559834) (lf 14026940559) (lf 14026940559)) (lf 4094074931) (lf 119311441764505) (lf 3547567)) (node (lf 84628054252196339615170568) (lf 1414163272302936090) (lf 15101272273) (lf 3383707)) (node (lf 12953297049) (lf 1876173) (lf 1085497268139327664) (lf 117658348077086))) (node (node (node (lf 40133852274697) (lf 16107651130) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 133605092909203) (lf 3547567)) (node (node (lf 14161207443) (lf 1917029) (lf 14161207443) (lf 14161207443)) (lf 1396146674501730326) (lf 9150593986187708924056) (lf 3359067)) (node (lf 50031738724379) (lf 68723839311925) (lf 128108608643271) (lf 138548129792016)) (node (lf 811043) (lf 15638012103) (lf 1099011914909499570) (lf 12483584058))) (node (node (node (lf 13624270987) (lf 138551351017536) (lf 13624270987) (lf 13624270987)) (lf 97318524526737) (lf 16443482325) (lf 3490079)) (node (node (lf 47830836387863) (lf 16242262130) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 68725718605901) (lf 3342691)) (node (lf 102815008776331) (lf 9298023808194401632412) (lf 136904835915945) (lf 15436283928)) (node (lf 1026919682631073954) (lf 6241787981) (lf 136905641074869) (lf 1966243))) (node (node (node (lf 2080497675) (lf 16241942642) (lf 2080497675) (lf 2080497675)) (lf 63225878470707) (lf 118211594469526) (lf 3408183)) (node (lf 100615582834823) (lf 136901614297257) (lf 139103053652125) (lf 3342709)) (node (lf 1288046537603203086) (lf 614467) (lf 139104396091627) (lf 123155772080156)) (node (lf 7046766631) (lf 663623) (lf 136904768684216) (lf 1876142)))) (node (node (node (node (lf 1543626759) (lf 136351656640566) (lf 1543626759) (lf 1543626759)) (lf 8633859947400709554314) (lf 1080987069898621072) (lf 139104664527037)) (node (node (lf 1204243) (lf 16107913306) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 136903762043081) (lf 3293509)) (node (lf 14563877015) (lf 12685107371) (lf 133606435250403) (lf 11678122000)) (node (lf 15101075613) (lf 5839069255) (lf 1666395641519816754) (lf 15369224222))) (node (node (node (lf 900812294652559497) (lf 12885450816) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524510375) (lf 1744981) (lf 3227925)) (node (node (lf 7748434236364146507923) (lf 16241279077) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107859607) (lf 50033349713947) (lf 3539291)) (node (lf 50031738740763) (lf 106115557187757) (lf 127558852821190) (lf 10939990040)) (node (lf 1859747) (lf 15638143177) (lf 66528306159669) (lf 1597603))) (node (node (node (lf 7453250302387237781643) (lf 14631329882) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751783057) (lf 1540279456911474758) (lf 3227941)) (node (node (lf 47830836371475) (lf 16644964472) (lf 47830836371475) (lf 47830836371475)) (lf 35737953542169) (lf 68725987057693) (lf 3178861)) (node (lf 8043618171440365453450) (lf 35738222010417) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 127005338443943) (lf 7315496973) (lf 9298276040562678857908) (lf 16644333688))) (node (node (node (lf 96217938927759) (lf 16913031292) (lf 96217938927759) (lf 96217938927759)) (lf 100617462112403) (lf 53332287348809) (lf 3359035)) (node (lf 118209782145171) (lf 136901614280857) (lf 9298167940976811278492) (lf 3424633)) (node (lf 87421510402190) (lf 1663171) (lf 139104396091565) (lf 16107405340)) (node (lf 11879653543) (lf 581647) (lf 2072763) (lf 16241770610)))) (node (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 63228026183699) (lf 3187075)) (node (node (lf 5570224147) (lf 15033213024) (lf 5570224147) (lf 5570224147)) (lf 12416622741) (lf 123709622493337) (lf 3457359)) (node (lf 14564139161) (lf 1548349) (lf 827491) (lf 9664225296)) (node (lf 15101075601) (lf 1035937878814244998) (lf 16443662547) (lf 133051511095326))) (node (node (node (lf 2885787659) (lf 123158187999296) (lf 2885787659) (lf 2885787659)) (lf 96768768688270) (lf 7852433429) (lf 3490073)) (node (node (lf 99516339626131) (lf 16912449637) (lf 99516339626131) (lf 99516339626131)) (lf 101167352135830) (lf 1558295504352788506) (lf 3408225)) (node (lf 102815008792731) (lf 103916399599773) (lf 127008761233574) (lf 105563317338136)) (node (lf 1417379) (lf 6107537483) (lf 68727597867061) (lf 14631067738))) (node (node (node (lf 95118293082253) (lf 1876163) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 119311441748167) (lf 3309863)) (node (node (lf 47832446984199) (lf 138555109113976) (lf 47832446984199) (lf 47832446984199)) (lf 66524279021593) (lf 139103322218715) (lf 3285391)) (node (lf 10478164998020038606860) (lf 175926222979120) (lf 15906726059) (lf 11678220316)) (node (lf 127005338427527) (lf 14832771277) (lf 1693419988130136120) (lf 12483674170))) (node (node (node (lf 783705509597364358) (lf 15369683030) (lf 783705509597364358) (lf 783705509597364358)) (lf 133603213631667) (lf 66526426882073) (lf 3522875)) (node (lf 118209782145159) (lf 7084382990303170461848) (lf 1585320401323098192) (lf 3187075)) (node (lf 15100797085) (lf 11953940565911115726914) (lf 132507057856721) (lf 10603487262)) (node (lf 15637815465) (lf 5436448785) (lf 1925339) (lf 105565330604086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x191a470c3b10725 0x238e34186478e1e 0x121c3a748e582d2 0x2294243875291cf) (w 0x4dc0b448e991ae 0x1a36317868c91d7 0x239c45048ed86be 0x18b434548e79192)) (q (w 0x1bda477c64f06be 0x23ce34388f18df2 0x209247ac35f0bba 0x12641c948f7826e) (w 0x23e637c86c08933 0x177c28288fb8dee 0x23fe32386bc91fb 0x1af2480c70f0de5))) (q (q (w 0x1c3c33b49038e1e 0x19b2482c6bd0cef 0xb1415f49019202 0x24261ec88e0920f) (w 0x90a328c62f0ca1 0x132c3bb490b841e 0xc943bb490d912e 0x244609b816a921f)) (q (w 0x194c334c6ff0cd1 0x5da139c1bb04e6 0xb44155491381fa 0xebc2998556922b) (w 0x24661938358922f 0x161a48dc2a10bad 0x11b248ec58d07c2 0xe7a48fc3ab0762)))) (q (q (q (w 0xa5c14149218756 0x249633b86829247 0xc9c1ad89278616 0x24ae2b785849253) (w 0x1a5231bc6f10c6d 0x13641bf86b90de2 0x1ae60ee853889b3 0x5b2496c49b0bdd)) (q (w 0x1afa497c35d11c6 0x52498c7050e0e 0x1b0a499c8530f76 0x24d634586c38d8a) (w 0x1b8434f49378a06 0x19c631586708d3f 0x1a1249cc8ff0a05 0xd7449dc7050e0e))) (q (q (w 0x50c0a38014927b 0x24fe38786ae828f 0x18b433e49418d7a 0x19e638386789287) (w 0x250c35a49458c92 0x1ebc0a388229287 0x1efc00a4147903e 0x5040a287bf90ae)) (q (w 0x1c0a0a3c1470292 0x24dc1ae4149927e 0x1f6c43b8014928f 0x20e43d980148fb7) (w 0x1f0c42d80148f67 0x207c3d780148f87 0x207e09d813d0f5f 0x139e27384e30725))))) (q (q (q (q (w 0x8f2247c48f0931 0x21de12c849983ba 0x54a215c42b08cd 0x19b20a9c1550016) (w 0x240415741558e1e 0x252e47985de9293 0xabc4a6c1550d05 0x25463168672929f)) (q (w 0x192c4a9c6f90d51 0x1a924abc45b12ab 0x256637986a58e1e 0x524adc6710c95) (w 0x22223d5c8030f56 0x257641d880505a2 0x1af24afc1dd0585 0x1c1c38249618d4a))) (q (q (w 0x18b6316864e8e0b 0x73a327c49b0bd9 0x1eec0e74963849a 0x1a441bf47bb90fe) (w 0x6ec314865a92cb 0x196e2e285ec8c53 0xd724b1c25312c5 0x6d41614967926a)) (q (w 0x1e40bb49698362 0x11ba4b6c14f12d7 0xda24b7c37506f2 0x19e4337497184b2) (w 0x1a76387869c92e7 0x12ea4bac7070d61 0x17142f44977883a 0x22142a3888092f3)))) (q (q (q (w 0x75c2a5853c92f7 0x1fc42a387f492fb 0x6c40da82bc92ff 0x260e14c82bc9303) (w 0x15a4abc95702d9 0x26161ed84dd02a6 0x26040ee898312c5 0x26060ee853c92c7)) (q (w 0x224a4c1c1dd0485 0x1df24c3c8c7083a 0x212a4c4c327064a 0x180c2fe883d083a) (w 0x1d7c19987fa9317 0x1dd419988d2931b 0xdd41bd853e931f 0x264e477816c9323))) (q (q (w 0x26563cc85470f39 0x1e9e3d387e50029 0x25a64b789690029 0x265e3b781271119) (w 0x24724ccc20d047d 0x10a4235499b84a2 0x79e0d881e6933b 0x162c2c383b30aad)) (q (w 0x7541298240933f 0x1e6409287729343 0x14b42f549a39056 0xedc2c649a58a52) (w 0x11e43fc49a78762 0x134444649a98fce 0xc024d5c76f1156 0xc0a180c305038a)))))) (q (q (q (q (q (w 0x1b9a182c1c30392 0x1c3c37146e78df2 0x161c1f0857c8dc7 0x26b60e382010b1a) (w 0x7924d7c1fd04c9 0xde423441e583f2 0x24ec1ad446986ea 0x26ce49d860c9363)) (q (w 0x141a4dac7070cdd 0x18ac384450791f6 0x15f2315c6f70c1a 0x1c1437a46f78a56) (w 0x26e6341835a936f 0xd6c4ddc9250619 0x26fe37f861c937b 0x177a4e0c5410bb9))) (q (q (w 0x121c2ef45b58b6a 0x27162d987a09387 0x162a372c7070dc9 0xb4442349c7848a) (w 0x27143d149c991a2 0x187c30e8000938b 0x187e2d985988c3b 0x272e15789010bc1)) (q (w 0x90c12082290431 0x6c40d98242939b 0xb443ab49cd939a 0x249418749cf859e) (w 0x9841a8836893a3 0x27560e181c513a7 0x275e3ee82d10fc1 0x19fa4ecc2cf0ff9)))) (q (q (q (w 0xb544e1462f8c5e 0x141e24385070cff 0x146e0db85270a35 0xd7a4e1c6770e05) (w 0x23ec2f049db85a2 0x277e101824293bb 0xaaa4f0c20f047d 0xb443c4497392e6)) (q (w 0x20e4168887293c7 0x279e137859a93cb 0x8fa4f4c44b0ba5 0x8fa4f5c22b045e) (w 0x9bc18649ed83ee 0x27c6173836893df 0x16124f9c5490b09 0x1bfc35049f58ad2))) (q (q (w 0x15042f046a18d22 0x27e62a0853a93ef 0xe4a4fdc2d51099 0xcb43b249fd89ba) (w 0x25264a485dc93ff 0x155a500c4490725 0x280e2c2858b03fe 0x281624584910725)) (q (w 0xb043ff4a0788d6 0xe4a504c2c505aa 0x26d435844a38946 0x271e2b489c6936b) (w 0xe4a505c1c3060d 0xa842ea4a0d8886 0x27f2507c5e90bde 0x11fc2ef49fd89b6))))) (q (q (q (q (w 0x17b410085549423 0x7fc2f74a138bd2 0x90c104826703fa 0x8441214a158482) (w 0x1d0c39b8014942f 0x44df86908e6f 0xa942eb469186fe 0x6f400a46198c32)) (q (w 0x26fe2068392837b 0x28662f4852d141d 0x146250dc62f0619 0xeb41ce45198a4e) (w 0x259e4b38500943b 0x13d627a838d09ed 0x5a227bc8ff0a01 0x1c1c3244a1f819e))) (q (q (w 0xc344a2816a9443 0x26d41564a23864e 0x26d620e826f0976 0x28961df83c10d21) (w 0x289e1d983ab0a79 0x287c514c945061d 0x124c2354a2b824a 0xab44ad816c945b)) (q (w 0x28c6199835a945f 0x15f24a5c94b06b5 0x9842c3457d87ca 0x28d62a3858c9467) (w 0x28de22d89610a09 0xe4a510ca210d61 0x1632252c4a5093e 0x28ee1228a398a82)))) (q (q (q (w 0x12742514a3d8bc2 0x26fe20489be8947 0x16342c282330af9 0x5410481ce947f) (w 0xe4a520c1df03ae 0x290e4d385870af2 0x24241c983e10acd 0x23fc28249098762)) (q (w 0x1b4202816b148b 0x29260928168948f 0x90a525c4c90979 0x250428049ed93da) (w 0x1b1437449418976 0x1aaa526c6b50b2a 0x256c156495192a2 0x1402528c169149f))) (q (q (w 0x5b2354c6a911f2 0x5a247cc45912aa 0x152c29c4a53948a 0x10042824a5583b2) (w 0x1a6634c837e94af 0x19b252cc0f10e71 0x24ec307466d9206 0x296e2bf85e89207)) (q (w 0x1aaa52ec3270fbd 0xe7c23346ab8d8a 0x1b1c3468a3094bf 0x19d6347867494c3) (w 0x298e233802508d5 0x297a532c32d0619 0x23fc0b54a5f94c6 0x124c28848ff8a06))))))) (q (q (q (q (q (q (w 0xafc01181e694cf 0x3740b44a69857a 0xf941f0851094d7 0x296e52d851094db) (w 0x1162537c1fd0581 0x2bc15f4a7192a6 0x14e40fc85ee94e7 0x76429c4a758a9e)) (q (w 0x1a5634a837e94ef 0x14dc29c80270739 0x29ee2a385e894f3 0x1f8253ec49314bd) (w 0x7ec2aa4a7f931a 0x1832541c5ef1503 0x4dc25e4a858b62 0x11bc07884ae950f))) (q (q (w 0x1a5c1bf4a8988ce 0x2a2e47d85da8d2f 0x1ad2350c6a106fd 0x298428046b58d8a) (w 0x275c16e8a5894c3 0x23cc1ad49d78fc2 0x2a3618f836894b3 0x1412547c5410b0d)) (q (w 0x151c2c24a9187f6 0x2a560bb87829527 0x1c5a54bc2dd1295 0x263403687e1033e) (w 0x1c0c324860d02d6 0x1abc358870f0e0e 0x1fec3af81270976 0x1ac6036816a8d5f)))) (q (q (q (w 0x146a387c2eb0bd9 0x6dc28c451b86f6 0xa1e0da82868a33 0x17420f1c1b103c5) (w 0xde421845d18a5a 0x174e29685d28863 0x14722eac52d0ba9 0xdd41ce451d836e)) (q (w 0xa160da8284873b 0x84a21ac3790869 0x6cc10a42138366 0x8660d98218842b) (w 0xf1210bc1b3042d 0xde421943c586ee 0x7a60d881e88867 0x245a144c1b50511))) (q (q (w 0xdd41cf49178a52 0xa0e0da8282873f 0x175a48dc52d1235 0xddc1e345d78a5a) (w 0xdde1bb83c2878f 0x15621e1c5290aa9 0x14ac2bd45558a52 0x155e29485568ab3)) (q (w 0x7922bdc1b51245 0x14b44f441e58362 0x27a61ba8a1c9247 0x81230cc44f0c31) (w 0x14842a242058356 0x170e29285c28a8b 0x9c22e0c5250b81 0x148c2b64271835a))))) (q (q (q (q (w 0x10861b884208adb 0x74a211c3710845 0x6bc28a41d38352 0x287603c8a168a2b) (w 0x9ca490c3751241 0xd844b14273835a 0x282616e8a0892c7 0x2612520c1b31481)) (q (w 0xdbc512498589d2 0x285603c8a14944b 0x2312c6250001 0x188400046278c4e) (w 0x631180008c43 0x6ea311c6530375 0x195c0dd46538caa 0x6ee32c81ba8cab))) (q (q (w 0xdfa14ac66b0529 0x1a6c1d4437f8d26 0x190e38386428753 0x18f214ac7070529) (w 0x1b84319463d8df2 0xea637083a88c67 0x191231fc6c50c7d 0x1a3c31a46458d8a)) (q (w 0x190634786408c6b 0x197232bc6ff0d91 0x1c0431046598dfe 0x194e38086528c43) (w 0x1b2a1bfc70106fd 0x1bc432a465d8de2 0x19ae37886948cab 0x6ea000c6df0001)))) (q (q (q (w 0x1aec31241bb8dbe 0x1a3e35d86968c4b 0x1992318c6810c61 0x1a0431346658d02) (w 0x6c60d880148c4f 0x520e0c1c10029 0x6cc00a41b7836e 0x6d60da80148367)) (q (w 0x520dfc1bf0029 0x1e0400a46818f6a 0x1a563e380148d27 0x5234bc7d30029) (w 0x1d7400a469b8f9e 0x1b163eb80148d77 0x73a00ac7cb0029 0x340e74007800e))) (q (q (w 0x4600881ce801b 0x14520e7c7b7039d 0x146228ac51f06e6 0x149c28e451986f6) (w 0x1b260fd89168a3b 0x6da30cc52d0c31 0xdac34041b786f6 0x73e42f81ce8d03)) (q (w 0x1a52349c78d0d25 0x21bc34b469590c6 0x1a6e435869a8d2f 0x1b1235dc7690d75) (w 0x219c00a46c590e6 0x1b2e1f38984802b 0x11d623e84750d1d 0x1f7236fc12f14c9)))))) (q (q (q (q (q (w 0xad42bd46e181fa 0x3400381b48af7 0x1be6192835a8de3 0xd9c37fc3e50b15) (w 0x1c1e16e835e8e03 0x11623aec68d06b9 0x5b23c0c5df12b2 0x49c53547b580da)) (q (w 0x163411986f68f6f 0x171c53d47c78b0a 0x1b8637087828f97 0xc9c3e7c2dd06b5) (w 0x1f5e481835c8fa7 0x1b3a218c0af0861 0x23cc2f0485f8c4e 0x1614122854106be))) (q (q (w 0x1c3d349178b16 0x287a3d3c00d0022 0x65c39c875f024e 0x151c51f4985833a) (w 0x241e134890694cb 0x16342b482450fad 0x29c23ebc5470b0a 0x2a32538c64b08fe)) (q (w 0xe6c2374a8d858a 0x2a6e24e87ca9533 0x289254ec5f90fe5 0x12ec25e8a9f883e) (w 0x2a8e0a484ba9543 0x1e9a3c0c0d30f01 0x2a963f782f505f2 0x162a553ca210975)))) (q (q (q (w 0x2aa6122860f0ad2 0x2aae3fa8a7b0fe1 0xcb40978aa30c19 0x2ab630087f29547) (w 0x10745518aaf8fbe 0x13943af84c30fce 0x1fe42d984db0fd2 0x138c3fd8a9d0fee)) (q (w 0x2ac63f287ef0726 0xfd4137816f0dc1 0x18bc49f84bd0dbe 0x183438687030ca2) (w 0x16cc3ef832d025e 0x11ac55686e1818e 0x110c22484c31562 0x136c3f484e50ebe))) (q (q (w 0x1fec54e87f70ff2 0x1f943f7839309c6 0xe4c224844f1556 0x12ea271c7e50fde) (w 0x164e30686df0b26 0x59e22c895502cd 0x1344199893d0c19 0x33c538493d8b66)) (q (w 0x1e0c20e898514e3 0x26160ce87390316 0x6c2555c0d308b1 0xb543c04ab1803e) (w 0xccc31585de8f03 0x23e2315c5b309a2 0x59a559c47f019e 0x1c5c067806d024e))))) (q (q (q (q (w 0x62c0cf875f0f06 0x35c5124167832e 0x12fc1f9845d01b6 0x1924325897512a6) (w 0x1d7c036812702d6 0x6140c887170f06 0x11fc23e87390336 0x115a06bc7a50fda)) (q (w 0x25d44a984bf07e6 0x49c0b586490c96 0x1c5c3c1875f00da 0x35c0cd81850322) (w 0x1e0c067845881af 0x1a3c36d4ab58d4a 0x2ae61128ab78ada 0x194c55dc6d10a89))) (q (q (w 0x91c124832f157b 0x1bcc1af835b0bba 0x217c28a4abf8d06 0x165406580c9026a) (w 0x191c371816d02d6 0x16cc16e806d157e 0x28c426889b28193 0x5fc3af898d0197)) (q (w 0x181c2d980c90f06 0xb743d287e30fda 0x217e0368ab28193 0x11fc0b3498d8f06) (w 0x1fca0b3c19d0e72 0x2ace3fd89b38be6 0x263438b4abf8c56 0x2afc3af819502fe)))) (q (q (q (w 0x35c39c847f05ba 0x35e20e81670fc2 0x18043fd84d10dc1 0x1d7c3f981678be6) (w 0x1fea4c6c1970dc3 0xd6c2f9860114ba 0x5a432386830fe6 0x297409b8aae94bb)) (q (w 0x5fc3704a5d8f06 0x26343f089d714ba 0x35c3f3846b018e 0x12ec26887fa81af) (w 0x19243f989750be6 0x1e0c036812702d6 0x65c0c587170ebe 0x1fe406b8419033e))) (q (q (w 0x1f943f78393086e 0x159a370ca9d0fee 0x80c1de85130ad2 0xc3c25f85950c16) (w 0x19e44ba86e50e0a 0x104438b86b10c92 0x16cc09b83270fea 0x17cc30087fb0fbe)) (q (w 0x26363f987830fc2 0x2afc24480c91565 0x1d7c39c871705ba 0x26340bf81850312) (w 0x106428886e10fc2 0x10dc27187f901ae 0x1fdc3f287ef0726 0x17fc3f940c9953a)))))))) (q (q (q (q (q (q (q (w 0x32421bc7e901af 0x1b862688aa28193 0x1d7c379817f1569 0x10742d9862b0bbe) (w 0x26143f08ab305ba 0xb74193894a8c57 0x1ce43158436931b 0x11c4245849f0fce)) (q (w 0x1f943f783930192 0x32654e87f70ff2 0x2a941b385730b0d 0x275e09b86b08c57) (w 0x13443af817f0f06 0x1a1432387050c1a 0x1f84193835b0d06 0x16c42f782c50c56))) (q (q (w 0x1f7c3f88a7b0a8e 0x1fd420887170c02 0xe4c24e84e30a22 0x32606487e50fde) (w 0x138e16285b10bd9 0x32655980c90fe5 0x164e268812f0b25 0x10da315c42508d5)) (q (w 0x134425d40c98192 0x217c39c4a5d824e 0x217e0ca81910e2e 0x181c2d984d10d5d) (w 0x59c23546af8ebe 0x1f9c35784190fe6 0x1f840c589850f06 0x162c3af8245127a)))) (q (q (q (w 0x102428883e509d2 0x1fa40648ab30fea 0x59e54e87f70ff2 0x1612357ca4d0971) (w 0x1acc47885db0a82 0x1b34266868e930b 0xfcc1cb85150972 0x1a9437184570b2a)) (q (w 0x16142a085db0de6 0x16cc1e48571130a 0x1fbc3d34397883a 0x29361f784fc8f4f) (w 0x25d44a986bf08ae 0x258422b4aa38d66 0x12e41f683f309fa 0x74429c4aa39546))) (q (q (w 0x10745514aa58a82 0x2abe076846a9547 0x13b627684ef0725 0x1e9a277c5130b35) (w 0x2bc21a4ab584be 0x15b255fc46d08ce 0x2b06304860d044a 0x2a860b580171541)) (q (w 0x14da561c6d90ad9 0x2b1e1cc8ac58a92 0x176c304854113e9 0x2b262f987fa93eb) (w 0x2a8609b8aa111d5 0x2a8655086010fbd 0x1c343818651127e 0x106455787831582))))) (q (q (q (q (w 0x1b6436685150d5e 0xfb41fe866b0d1e 0x1fcc3d287e30fda 0x60c53f46af88e2) (w 0x2a843c14a7f82f2 0x24fc382860d14fe 0x1b1c35e86bf0ca2 0x181c2d986af0a06)) (q (w 0x1fcc3d287ed1566 0x1ce44d48481090a 0x2aea357c7f9090e 0x177c20d81f506fe) (w 0x24fc47884b90bb6 0x12e24d4c7030e12 0x1b644c2866b0836 0x26a43048ac10ad2))) (q (q (w 0xfec1f6840107fa 0xdf4560466b8b66 0x18a436a86dd0a8a 0x177c11281f50522) (w 0x23c4304860d0bb6 0x13f435f86c10e0a 0x1fb455985b30cd6 0x1fd43fc87a50fc6)) (q (w 0x14542cb41f58d5e 0x7d42648ab28523 0xdf61cc853683eb 0x19ae1d783ab0b09) (w 0x1abe2c583b30b0d 0x7d60fa8a9d0fed 0xf1a36ac2630b19 0x7d421b498587ba)))) (q (q (q (w 0x1654052842083eb 0x3fc54c44218b2e 0x29fe49885009353 0x24d42804a998c1a) (w 0x1b6c5604aa186b6 0x1a842104ab38d1e 0x14fc1d785388843 0x2aee15285d68d43)) (q (w 0x11b2565c3fb0b09 0xa641424acd8736 0x2b4649c8168959f 0x1d7c0bf885f0f05) (w 0x35c3f4841d0dc2 0x1fac3fc87f70b66 0x1f7c3f387fb03ea 0x32242fcaad153a))) (q (q (w 0x1036288840d0812 0xb743f98571122d 0x143c50284950e72 0x1fbc3f2840d08e2) (w 0x1fe40fa87eb10be 0x2afa556c7e10fea 0x1fc4569c3890732 0x1fac42f850b02ce)) (q (w 0x142e06b8aad03ea 0x2ab61c385490f8d 0x1032285ca9d0a15 0x59e064816709ba) (w 0x27d638288f113e9 0x49c35886490c96 0x1e0c06b87e909a2 0x65c0c587170ebe)))))) (q (q (q (q (q (w 0x1fec3fb85b3033e 0x11c406484090ff2 0x7d43f5850b02ce 0x65c06b84f882cf) (w 0xe1c1c48491081a 0x1fac285885f02ce 0x35e54e87f503ea 0x59e324897514b9)) (q (w 0xaf206bc9b301ad 0x16c42f541f584fe 0x1c141ad860d058a 0x140c36386bf0d1a) (w 0x812206c7d707f6 0x2b32248c6550cc2 0x151c206450b81f6 0x1d7e1758368881b))) (q (q (w 0x140c3ebc9310c1d 0x78a3f4c4d7065a 0x1fe629c8537004e 0xb0c1608297050d) (w 0x78607c81e110bf 0x16140fe8ab50825 0x15441c949b38b0e 0x125c2468392956b)) (q (w 0xdf62a6837c95ab 0x153629b83ad14f1 0x128625484a10725 0x151c53d844f141d) (w 0x11241ef88e08953 0xe242a88a0e91c3 0x2b662b8858495af 0xd6a56dc2fb0bdd)))) (q (q (q (w 0x14cc1604add864e 0x2b86193835c95bf 0x2b8e2e682e50bd5 0xece1c483b3141d) (w 0x26cc17e85730f4d 0x2b5c50785ef0b9e 0x1fc43fa854714f6 0x151c5074ae58fde)) (q (w 0x2b943f887f5071a 0x11ec39c80d70fde 0x10dc3fd84c91546 0xb0a3fdc7eb0fee) (w 0xb942f64ae584fa 0x2ba615285d495cf 0x156c2b98a750f4d 0x17bc2e7838d1366))) (q (q (w 0x1fbc2a38a7b141e 0x1fec3f38ad30fea 0x1fc421b84b101ae 0x7f42f747fb8be6) (w 0x26ce2b785530b0e 0xe3450785470fe1 0x1fec3f78ad70192 0xe340644aeb81ae)) (q (w 0x2bac3fa40c98712 0xf0c0e285d495d7 0x25fe4bf80d695db 0x25fc3fa89bf1255) (w 0x1fbc3fd80c915d6 0x42a3fdc7f30fca 0x16ec063812f017a 0x2b0401781770fbe))))) (q (q (q (q (w 0x1b7434c86390c02 0x1b431380010f06 0x1fb4032806b00d2 0x2b541e487a50fc6) (w 0x1ce43f987e50fde 0x11c455187e70936 0x35c3fb84370992 0x1a42000c1230ff6)) (q (w 0x21c01583a1007a 0x107c000808907f2 0x1fb452584b90836 0x2b541e487a50fc6) (w 0x126c39c87e50fde 0x35c3fb8aa30fce 0x1a7436386410c6a 0x1afc38286bd127e))) (q (q (w 0x11c421b84c909fa 0x106c54f40018ff6 0x13409b8a94807b 0x118c11482130fbe) (w 0x1f9429b89090c02 0x2892034c1230fde 0x16542cd85b90142 0x144c0344087807a)) (q (w 0xbc01e84bb010e 0x41fa80890056 0x1af431a893f0dc6 0x91427e87170d8e) (w 0x16142c383fb0816 0x1e943f687f30ae2 0x1fbc56a87f50a8e 0x126c39c848d0fca)))) (q (q (q (w 0x13242388aa30fce 0x1fec06b87f7086e 0x1a656f846e8003 0x2b22043c32712cd) (w 0x1fc43f587f30002 0x42e4df8ad88003 0x1fbc25180c90fea 0x1fec06b80010fca)) (q (w 0x2b9a000c7f312fe 0x26c430640c98b92 0x84e23082be81af 0x5a221bc3270819) (w 0x17e4000448d819a 0xcdc1b440018fe6 0x16ee13f8a688b73 0x164a1bec51706f9))) (q (q (w 0x7fc1e14593865a 0x1c5e2b883928c73 0x199a3d2c5cf0bd9 0xe4a125c24b0ca6) (w 0x151c0f34667888a 0x11ec55541e78aa6 0x1afc4fa86c08fbf 0x24c430647e58a02)) (q (w 0x1fb62d9860c8fd7 0x5b23f7c8fb0a01 0xa3413947f181ba 0x1a3c37685c0851b) (w 0x10bc07b846a8b83 0xf761ee85848ddb 0x1b1a3f9c42f08d5 0x37447547fb91da))))))) (q (q (q (q (q (q (w 0x183c2b4858891db 0xa0e14c828291f7 0x14121eec3dd0f8d 0x110421a490988f2) (w 0x27d635586e892ff 0xbf62a782fd0bdd 0x116254ac1f703c5 0x107422b4a9f883a)) (q (w 0x2b262d9894a9557 0x23e6067841d11f1 0x17b256fc943061d 0x1b447c4ae78b9a) (w 0x2bbe0668a2e95d7 0x2bc61c983e50b09 0x14da4dac0d31369 0xbe42f74af38a8e))) (q (q (w 0x1f5e3eb850095eb 0x17ac57bc44b0ba9 0x2bee26b8a9895f3 0x6c257ec12f0975) (w 0x21a057c023015e 0x1fec28240878992 0x298626b8a608ff7 0x2bfe19984d712cd)) (q (w 0x2b82580c2dd102d 0x183a581c4c9126e 0x80c11f4b05865a 0x2c262028502960f) (w 0x2a82585c90315c1 0x189a550c48705ba 0xd6a586c1310266 0x1832587c2d9065e)))) (q (q (q (w 0xa4e197835b0526 0x2c4619389d115c1 0x139627484e50725 0xb5e19082d706b5) (w 0x2034008800d0f55 0x2c562ad85849627 0x1c6258bc5b30b29 0x2c5429b4b19880a)) (q (w 0x2044409880f075a 0x201a58ac3b70762 0x8e454a4b1b8bfe 0x13243f24a95803e) (w 0x132c4a047e58b66 0x2c4e0038b12963b 0x128c0858547101d 0x2b6456a4b1f893a))) (q (q (w 0x2a8c40788050a8e 0x1324238880d1006 0x13245514ad99012 0x2c8640488051547) (w 0x12e23f2c4710fc9 0x24fc5558b2387e6 0x107430487030d4a 0x1c645758784964b)) (q (w 0x13443b0819502fe 0x281439d8805164a 0x16cc3f28809094a 0x15a42b8856f1032) (w 0x2044238880d1006 0x1c1c3ff47e5902a 0x1d8424a81970e76 0x1c1e26484d11012))))) (q (q (q (q (w 0xb7c01880bd021d 0x9c432a80c70b26 0x106c147846f1566 0x16542cb8419083e) (w 0x195c33486370a2a 0x1cec56086d70db2 0x200c50284950792 0x202c3d48801101a)) (q (w 0x1834304822508e2 0x98c58c40318b66 0xc9c40487ff09fa 0x1b0c383860d0062) (w 0x18bc49f86e30e0a 0x1bd437d868d0c82 0x9142ed86fd0de6 0x16cc2c2858b0a82))) (q (q (w 0x206440a84710fca 0x204430087fd0be6 0x205c2498ad88063 0x17cc40c88150062) (w 0x2a8c40c40319022 0x2c7c40440bd8be6 0x11c44068803017a 0xc440288151022)) (q (w 0x4e41f984be817b 0x145404e86cd0c4a 0x11642ca85990036 0x1a9449f86e31556) (w 0x16142a085db0de6 0x2f440b87e50b66 0x1ff40188805083a 0x20042f986011032)))) (q (q (q (w 0x205440884710f52 0x20442fc88111636 0x1d4120401b9026 0x12bc21b87fe8063) (w 0x164c3b0817902fa 0x17e430088150ffa 0x13244078813162a 0x4dc523409d9012)) (q (w 0x24fc382809c817b 0x1b1c35e86bf0c5e 0x1e141fd84c909fa 0xe342ff8807017a) (w 0x102440486010ffa 0x6c409840b0e32 0x17cc40c409d88e2 0x1fb204ec09d021f))) (q (q (w 0x14144044271864e 0x177c37d86c30a1e 0x205c1fd8471058a 0x13243f58504851f) (w 0xda4287831f1012 0x11c440b85b3051e 0x156c2c3428f87f6 0x123c59042df8a6e)) (q (w 0x11c44068803094a 0x204c12c828e894b 0x26343ff428f8fba 0x11c440b85b3051e) (w 0x96c209428f8e76 0xa3c2a3849d05be 0x1ff440a8807094a 0x18042fc85ff1032)))))) (q (q (q (q (q (w 0x204c407801b0be6 0x2c5404e83930fba 0x8fa00dc803101a 0x94411f409d84b6) (w 0x6e00d881085bf 0x1ffa27ec4c909f9 0x18de40b873b0fa6 0x127e24e849f032e)) (q (w 0x128a320c0cf12ad 0x43a24ec49d0216 0x1414363868d15c2 0x96430087ff0ffa) (w 0x2a4c2c383fb048a 0x20243ee84710ae2 0x204c4078547093a 0x19a6401880d1022))) (q (q (w 0x104c36bc25b0481 0x2a4c2ae82428e0f 0x29e401080270e0e 0x12743348ad5073a) (w 0x2c5440688030a8e 0x204c40788110036 0x18043fe46698fba 0x1b1c3468ae10e0f)) (q (w 0x1ffc38c84050a0a 0x1f4e122825904b6 0x11c449588190b1a 0x1f963ee88131022) (w 0xa3a3f5c1d70a71 0x1ff440a8807094a 0x19a430085f90bfe 0x1f9440885f31032)))) (q (q (q (w 0x20541478806894b 0x1ff424785f90bfe 0x8f403a820f13d2 0x19a43ee801b0482) (w 0x200c40685f31032 0x1f4c27d84131022 0x1f7458a85f31032 0x6c29984711022)) (q (w 0x1d6409880f094a 0x8f4147c55f0b15 0x12943e9853300ea 0x6c23885f31032) (w 0x1f74409880f1022 0x204c2b8858a80eb 0x1f4c087448f9022 0x204c3ee848f094b))) (q (q (w 0x16cc54547d39022 0x17e440c881509fa 0x17fc2a088070be6 0x12941fd88170b0e) (w 0x19a403a85710fa6 0x11c440888130fba 0x1cec5048ac880eb 0x1ffc24a8463064e)) (q (w 0x42c12c88050a66 0xe34204848f072e 0x202c400880d1006 0x1f74407801b08e2) (w 0x1d44048669102e 0x1ff42f988191026 0x201c2fc88150c02 0x1d821cbc8110bfe))))) (q (q (q (q (w 0x1ab4370868d093e 0x28144028aab083a 0x201c2d983970726 0x17fc40c87fd102a) (w 0x200c2f986010bf2 0xe5458a8471101a 0x19a440b88110036 0x10c200dc0751012)) (q (w 0x203458940758882 0x10c60fd81e8872f 0x5aa247c1d70479 0x2bb4509449f824e) (w 0x2bc23644a5941e 0x7444e540af88ce 0x19a629b853f0a82 0x1f4e0e18251133d))) (q (q (w 0xd721ecc3d90825 0x253c1af47dd93a2 0x202e4bf846c8fcb 0x69a495c0ad0369) (w 0xeb41cf494f86ce 0x10b44abc46f08d6 0x28260ee82c0931b 0x283e0d981b10485)) (q (w 0x69a4a7c11f129d 0xb3c3f24a1384b2 0x14fc0fd81e28fcb 0xc941ae41e38a6e) (w 0x25ce4b9830c9517 0x1662405c80b08dd 0x269445e4ab384de 0x2b6613782aa9583)))) (q (q (q (w 0x11b2575c25d0b71 0x1832576c3b7075e 0x8429f44e389c6 0x16cc2ee4b13803e) (w 0x24ca58cc8f1162b 0x41258dc0f901e6 0x24aa082c0030016 0x2c7e16082bd01f2)) (q (w 0x14e24dbc9b70c15 0xfec51c4b218a8e 0x1c5e4d387169473 0x1a5a592c4d70a01) (w 0x2c9e45c800d000e 0x2ca6129824d0de1 0x1c0d981b10479 0x1f2595c1cf001a))) (q (q (w 0x12c5584b2d8096 0x2502558c23f047a 0x17f41424b2f883a 0x445954b31863a) (w 0x1c00686929657 0x2cce3cb80110f2e 0x1eca4dbc9b70bb9 0x210c003800d0022)) (q (w 0x2cde03d87b2966b 0x161c2c683e10ded 0x2cee18b823c9673 0x2cf6071814b02ed) (w 0x2cfe03c807b0381 0x6ca59bc079166d 0x8f4120820900f6 0x1fbc2ef4b4184a2))))))))) (q (q (q (q (q (q (q (q (w 0x2d16350839c9687 0x2d1e0fe81f90479 0x2d26121820b1399 0x1df25a5c5770fa5) (w 0x267a5a6c4c90996 0x104a5a7c1cb0ae6 0x121c3a34b51871a 0x2bb42ab4b539136)) (q (w 0x2d564df858c95db 0xf1c5abc4c10c09 0x2d662b78586878f 0x2d6e07d807b02ed) (w 0x2d7620284d70a0d 0xb0a5afc0fd12d1 0x10142824b6183b6 0x2d96264894096c7))) (q (q (w 0x2d343b684d71139 0x2d9e202872c969b 0x202a5b4c5b31131 0x2b4598480b8bfa) (w 0x1aa454f4b6b863a 0x2db618d82428d53 0x2dbe1c3838909f1 0x4024d5cb4d1355)) (q (w 0x9025a6c46b14c6 0x14e25b8cb1303be 0x2dce30085fd0a3a 0x2dd600e80230481) (w 0x9445994b779256 0x17e428d4b7984aa 0xedc5404b7b8ace 0x2a0a5bec5eb0bda)))) (q (q (q (w 0x2df42ea844b0712 0x2d461c48b509507 0x105620a8387082d 0x86220bc2370579) (w 0x70c5a38241009a 0xda25bfc1fd03f2 0x26fc556433b8676 0x161a556c3890702)) (q (w 0x26fc2884b818a8e 0x139c52d861a9707 0x1e0e5bc878294b7 0x173430d829d0bd5) (w 0x2e16207839296f3 0xe7a353c7050d4d 0x2e1e21a8abf000a 0x8045c4c3b70aa9))) (q (q (w 0x13243c84b8b8bce 0x2e3e2a78538971b 0xd3a3c0c47f0f01 0x16e21a6c34d0392) (w 0xd2c30d434f85d6 0xbac15e4b9189da 0x205c23f873a9727 0x2e5e01380ae972b)) (q (w 0x2e660e58235133d 0x1d225cdc2eb0bdd 0x22a25cec47908fe 0x2e7e5ce875708f6) (w 0x2e8643d84870e89 0xa1a5d1c4870e65 0x169614d85a5016a 0x2e960a681510361))))) (q (q (q (q (w 0x2e7e5cf8ba11111 0x24ca5d3c29b0579 0x3dc3494ba992d2 0x119c1d78a5e9757) (w 0x228c23d8750975b 0x9341a38368975f 0x2ece026823c9763 0xb0415e80ad050d)) (q (w 0x2ede1cf846c976b 0x1e7a5d9cbb30481 0x112c38b4bb98bf2 0x1c5e2f78b390bd6) (w 0x2eee5da83150579 0x107454f89f50b35 0x7fc0fd824093eb 0x2efe2a98b38977b))) (q (q (w 0xebe23383af0bdd 0xa9a4ccc0791331 0x183405c82690b62 0x19e4382815d061a) (w 0x251a5e0c32d0c86 0x3a43d54947864a 0xdec28e40e981c6 0x1d623080748a3b)) (q (w 0x2a02230c52b0af9 0x3f458d457d8a52 0x2c6e5ce8ba09503 0x1bc2074c0eb01d1) (w 0x72c5a546f18022 0x2e7610582de9697 0x2b5a5b0c0ff16c1 0x125c1d74ad78716)))) (q (q (q (w 0x78600281e0875f 0x2df22e0c5250b81 0x70c5a74b7d934a 0x2e460e58b90969f) (w 0x290a5d0c1c3177d 0xc0414a438396 0x73c37840818102 0x1bc6301880a8107)) (q (w 0x217a3e9c1cb0fa5 0xccc06b480b83b6 0x2f0e1828368977f 0x2f1601385330861) (w 0xda25e3c6c30a01 0x1cba5e4c2e10686 0x10143894bcb880a 0x2ecc1168218979b))) (q (q (w 0xb841b44bcf847a 0x1f25e9cb2b17a3 0xb845954bd5803a 0xe1c37b4bd785ce) (w 0xb9c17087a6870f 0x14a4295858697b3 0x16c420c85ae97b7 0x7740ea899e97bb)) (q (w 0x2ecc03e824097bf 0x2f8e00e82c097c3 0xe1c2ab4be197c2 0x2f960ee8b7c870f) (w 0x3cc5f3c2810585 0x2fae0288ab097d3 0x15525f6c5650a39 0x1fb25f7c5390d42)))))) (q (q (q (q (q (w 0x1ac0444bf18292 0xa942f5402b8056 0x2fce19687ec80d7 0x1b125fac011141d) (w 0x22f4003800d0022 0x2d165a2853e97ef 0x222a5fcc18b114d 0x2d125fdc8870b66)) (q (w 0x1fbc2f04bfd8a3a 0x2ffe222846a8fdf 0x2f561208bb317a9 0x25c2600c20b0479) (w 0x5243064c03863e 0xcd45954c0594ba 0x9741a74c07866e 0x27c613089f09813))) (q (q (w 0x2812605c0f1057d 0x7dc0fa44e989d2 0x16cc46041f58b76 0x2c9a2ddc8bd1172) (w 0x4436287db0b66 0x16ee2dd8007001a 0x1c0068011036d 0x9d40414c0d8a4e)) (q (w 0x304600881b0981f 0x16e2609c1cf001a 0x11142ea45b9849a 0x1dec268889a982b) (w 0x1de42688898982f 0x306e0ea8c069833 0x111e2238445054d 0x201260ec5b3102d)))) (q (q (q (w 0x50418e4b95972a 0xeb450043398672 0x2806235846f12de 0x2eaa60fc47f153d) (w 0xe544fc4bab96c2 0x2f8e00f8be293f3 0x308624984a70205 0x175613f82750ba9)) (q (w 0xafa611c1db0485 0x309613e831d0156 0xafa1c3c3871671 0x77415e4c2781ee) (w 0xb040ec8c0e9853 0x2be45cd4c2b857e 0x30be129848e985b 0x1e7c618c5f90f35))) (q (q (w 0x2bde57b85ee9867 0xbe42a78c358bd6 0x30be1078c2e986f 0xb5423f80d31395) (w 0x30e617c85ea9397 0x2d1261dc0fd1411 0x30f628e81e103ba 0x303261fc26f0559)) (q (w 0x31062f58c3905ea 0x310e17282ef1819 0x24ee1ae893b0fd9 0x4400680070029) (w 0x1c0d94c459162 0x9dc15e4c478022 0x312e092876c9893 0x2626c16b1222))))) (q (q (q (q (w 0x151c3fc4c4f92e2 0xd1c2f98c4498a3 0x192a1a1cc4f0686 0x28ca629c5970dce) (w 0x17142f546178c2e 0x154c30b8c4e8b8b 0xd0c2a98c390686 0x185e09b8c4a8687)) (q (w 0xbd42b785771889 0xd0a61cc34305f2 0x17cc4334c4b86c6 0x15442f38a5b18ab) (w 0x161a62bc5290bca 0xd0c6258c5706ce 0x172c1b38b549897 0x14ac2ba84a30bd2))) (q (q (w 0xbe46258577039e 0x296a62bc34305ea 0x315c2f2855106c6 0x15dc2ba81cf0946) (w 0xbe417a8c4b0a56 0x2f6c5954a5b8686 0xbe417a87a704b2 0x23c2094c4b8686)) (q (w 0x315e00281e90482 0x31660df81e91765 0x316453189b51101 0x13cc09783850886) (w 0x224c40784c30ee6 0x24007869489e7 0x1d3c2798b91136b 0x80c11e44f3918e)))) (q (q (q (w 0x1abc2794c5983a2 0x13fa279c58b07be 0x34c23d8a9f12c2 0x245068a6289ff) (w 0x7a45d987ae941b 0x208c27f8821141a 0x20c4412873d0ffa 0x130c1ef8c5709e6)) (q (w 0x17dc30d85f50002 0x17942a385e707f6 0xb142c386af0b16 0xd0c17c82fb05d6) (w 0x17c412e81cb14b6 0xd0e61c8c4b068e 0x13ce06e80cd0e89 0x1e9a27fc3df0825))) (q (q (w 0x186c12c825d0542 0x22f2ca330b0e 0x2b6440847a784b2 0x20b428286c70cea) (w 0x1d42506c8cf058a 0x245cb4a33890e 0x28cc46840098006 0x28360e88a0d1467)) (q (w 0xc00f8219047d 0xbcc50688a294b7 0x2f5c5bf8bcf1656 0x1d6a506c52b0002) (w 0x1232531c12f026e 0x2e5e5318ad912b6 0x1e6a61cc1270ec5 0x1d444088895172e))))))) (q (q (q (q (q (q (w 0x14e40e888cf105a 0x7a25cbc2c50a3a 0x7960fc81e514b6 0x1cf43c380cf1041) (w 0x1cec067880483f3 0x2f3c0004a5b89e6 0x7965cb81e51897 0x65c0f28bd717b1)) (q (w 0xfec506819d0316 0x14ac2bb87a70b1a 0x17dc2f983430bca 0x161a0f2c5f10bea) (w 0xd861b085e58c2a 0x3400880070d29 0x1e9c2c34a0d915a 0x7961b081e50c26))) (q (q (w 0x7960f285e506d1 0x7921b0c011164d 0x37415741e58f4e 0x2c9e092848c8bcb) (w 0xd6a500c0c71401 0x10c1024b97859e 0x15125ebc30b061a 0x10745594bd9874e)) (q (w 0x166425a860c9567 0x19e43728705061a 0x199436e856c896b 0x14a42f44665840a) (w 0x24644234c578a5a 0x240c48c4c5b91a6 0xccc2688c049207 0x317603b809c980b)))) (q (q (q (w 0x12f2505c1c91415 0x17cc4414adf95be 0x1b6e36d856c98bf 0x1a62630c4d30d1d) (w 0x295a631c4d509a6 0x13546304a57890a 0x31962c88bb498c3 0x319e29b83ab14f1)) (q (w 0x645eb81b903a5 0x55461f826f15b2 0x640e94c698cee 0xb4c165862883a7) (w 0xb4e0a089328597 0x8fa314c0c702d1 0x2c4c1ce4c6b8422 0x1082636c6a10a7e))) (q (q (w 0x121426484d50dc6 0x2b2406b86830902 0x151c2f5442186b6 0x31c625385ec98df) (w 0x2b0a5c7c1d7171d 0x271c1ae4ac38caa 0x8b459c49c78c1e 0x198c6344c739702)) (q (w 0x31a602186250cbe 0x26e263ac5f91105 0x17fc43c49b98cee 0x26e41868883026e) (w 0x2014443826f064e 0x221263bc83b0f1e 0x8fc2af88811702 0x24441ae8065048a))))) (q (q (q (q (w 0x19f433b862d0d06 0x17fc43c8137061a 0x9bc3c78883064e 0x31d463b895d110e) (w 0x31de402883b1042 0xc2c04d801918d1 0x19dc61f8ad9061a 0x9bc1ad868302aa)) (q (w 0x31e6206888498d3 0xc9c3dc885118d1 0x31e444047b9910e 0x31a619388790992) (w 0x31a463cc5ff1105 0xb3c3a2818510f6 0x201441d87b912ba 0x1ee64108c7718ea))) (q (q (w 0x26fa4aec18f14b5 0x25744754c699536 0xc3c0328b0692bb 0x1941204b0782d6) (w 0x19443178b0698ef 0x24441fa8a4a960f 0xc3433e862d0d6a 0xfb42814c7b826e)) (q (w 0x25d435e8a4b18fb 0x1dac4ae86490c8e 0x9bc2648c7b065a 0x296a4aec137100a) (w 0x19f431688eb033a 0x4dc4ae830d10f6 0x31ee410880504de 0x31ec63ccc7910f1)))) (q (q (q (w 0x21ea63dc8870f1e 0x1dac63c895d032e 0x221c3c78c7b065a 0x25763dc8c751042) (w 0x31e6187894502dd 0x31ee2e482f50bd9 0x1b1c43c862f0dbd 0x101444185030bfe)) (q (w 0x21ec390876b09ae 0x9bc0c5818702fa 0x20844028c75110e 0x1872390c95d0f72) (w 0xe8c34847b981b2 0xec21f8099002e 0x1404281860d07a6 0x57c0ae816b02d2))) (q (q (w 0x191431686c30e06 0x135c186867d0cee 0x2b4201dc32d024a 0x25c204cc1370992) (w 0x27020aec299052e 0xed42c643d38b62 0x2dd403e43b58776 0x10fe00f84308777)) (q (w 0x170a402c4cb15f9 0x317c44545c38876 0x2b4632c862292bb 0xd72390c72112b9) (w 0x3164185495d848a 0x31fe2a88b5498b3 0x9bc62ccc5915b1 0x1a0c33b89ee9903)))))) (q (q (q (q (q (w 0x15a41fd8a929907 0x16c4238860b0a0a 0x22144bd8c6f0bde 0x11c453d4c859102) (w 0xfec30585050b62 0x25ec5c0858d0ad2 0x290a643c881110a 0x31bc38b85ef0896)) (q (w 0x21fc442897b1702 0xe4a521c88110a6 0x269e2c589a707ca 0x1f9a3dcc0d50f71) (w 0x170c2cd47218e42 0x1b3c37785150b2e 0x1bbe2b7858a8b87 0x269a644ca5b0f1d))) (q (q (w 0x11c428849a78892 0x318436685149917 0x35c5648421090a 0x318619380d68843) (w 0x21ec1938421110d 0x2fec428887d1042 0x1086444888b18ea 0x220c07785171689)) (q (w 0x1c8444081dd1412 0x222416e8745058a 0x220243ec4210fce 0x1f9c39080eb1412) (w 0x1c341228b0698eb 0x132409b87ed1276 0x17fc5fe493b864e 0x22040ee8a0901de)))) (q (q (q (w 0x2224410893b10f2 0x1f9c390887b110e 0x24ec63a878e9277 0xb1416e874510fa) (w 0x108644588890842 0x25ec44185170d71 0xbbc3dd47459102 0x15e455a47bb85ca)) (q (w 0x2e1243ec58b0b1a 0xa3249dc87d0816 0x286187830b0142 0x1a2c38286c31909) (w 0x9441ae87bb0d0a 0x222c193887b048a 0xa3639084211042 0x1a2c38286c3190d))) (q (q (w 0x21ee193887b0d0a 0x21ec1ad82c51485 0x20844458327051a 0x260a146c7e70842) (w 0x2dda210c0650406 0x77450482bd1766 0x20ec146888490f7 0x2df414d8a82851b)) (q (w 0x2444210830e92f7 0x86411e4421826e 0x317c1464a439766 0x24ce0728932851b) (w 0x196c2e283b70c71 0xf0c1db85ec8c73 0x29da32dcae30b9a 0xa7415e4a778402))))) (q (q (q (q (w 0x28745404ab58532 0x1084134878f0586 0x1c840ee8821096a 0x1a0c33b86470d0a) (w 0x914162887a896b 0x2b8e1938ae106b6 0x221c5fd84b510f1 0x222444585f90bfe)) (q (w 0x214c4408ae31106 0x20ec410888b064e 0x1d1425ac7e70e42 0x145a047458e42) (w 0x10843dd839d0f1e 0x191c33b8ad70bde 0x1a0c43c849d1302 0x77457185ff0a8e))) (q (q (w 0xa34429887f1102 0x20ec410888b064e 0x22143a28721096a 0x220c2f988830fce) (w 0x10860ea8bb4851b 0x1df225ac7170b0d 0xd6a38bc7790b66 0x132444d474585a2)) (q (w 0x11e446847bb91be 0xcf419f83968fcf 0x2b8e032892e90ff 0x23f24adc95b0bc9) (w 0xfdc22d4b07880a 0x1af432886a50fe2 0x81c0004b778d8e 0xdb41b8845c96fb)))) (q (q (q (w 0x2ff61208000970b 0x318a62fcab10001 0x2203c505080e 0x9241af4c75847a) (w 0x2ade2918ab6990b 0x293e06e8a4f14d5 0x1832643c04902c5 0xfc42824c8d8992)) (q (w 0x32462a388c2991f 0x8bc5c04c93919a 0x10143944c95846a 0x140423c872c992f) (w 0x2f344844c999612 0x2f2c4844c9b8ef6 0x326464d84d711be 0x326e20e8a5c9933))) (q (q (w 0x8fa64ec1d50001 0x1cea127c207049e 0x1cfa580c9cf1602 0x1cca4fdc9cf13f6) (w 0x327e22a8a5b01a6 0x311e0e7800d188d 0x13de3db84cb09ed 0x15be394856f0e4d)) (q (w 0x1c621b0c8b906c1 0x26123dbc72d05a2 0xaf202ac0550ac2 0x132439145618362) (w 0x2e343d149858e5e 0x32860ec8bb4971b 0x328e29285210bb5 0x201a652c5470bdd)))))))) (q (q (q (q (q (q (q (w 0x2ae243cc87901ba 0xf46304860d07a2 0x2ae61bd83750a6d 0xb4a2f2c94d0bc9) (w 0x4dc3fe42d3828a 0x32a60fd8bb4994f 0x2b2a2b0c1b50ac1 0x18ec0704acb8a82)) (q (w 0x17562ea85ec81c3 0x1a5231dc4c91195 0x1a655c00f0026 0xcf45994cad85ee) (w 0xb445fb4b33867e 0x4434d4caf872e 0x166a658c00d000e 0x2ce2659c26f083a))) (q (q (w 0x225265ac587046a 0x31ba65bc8d30992 0x1c343064cb98b92 0x32f62e485ea9977) (w 0x311a65fc5751525 0xd0c4684cc18452 0xda2661c8d3119a 0x1c3df4cc584ba)) (q (w 0x68a663c011001a 0x32c2131c36904c6 0x22446634cb1916a 0x33262438832998f) (w 0x101439684870e21 0x237a665c5010a06 0x1cf2666c759090e 0x135c3bd4cc99992)))) (q (q (q (w 0x14042648bca999f 0x13246664cd18a0a 0x11ec4454cd39996 0x333c46f4cd58eb2) (w 0x334e6698cd0999f 0x183266bc47b0e9d 0x2226445888917f6 0x23aa5fdcac10105)) (q (w 0x11aa66cca9f12aa 0x2d4c5b1444b8896 0x26166658cd3130a 0x167c2d582130e1d) (w 0x17ac29885ae8427 0x119c2f1853696c7 0x118c2998b9a8bc7 0x2e4c5b1859d0bc6))) (q (q (w 0x14fa2cec213057e 0x17ac03482b908c6 0x16742d485a10e1e 0x4dc44e40698426) (w 0xf7c2784213906a 0x3dc07f81b68b3b 0x2d8e1a08bd08bc7 0xf1a66dc4050e55)) (q (w 0xeb42578449071a 0x2c405a846f08d6 0xf1e42f82c30016 0x22ec46f803b0ef5) (w 0x337641988710faa 0x2eea650c1c51941 0x9841b481c503b2 0xd1c6624cdf85ce))))) (q (q (q (q (w 0x73c0038c10998b 0xeb42574c11801a 0xda2257c46b08de 0x338615e8a6903ee) (w 0x2ffe4918bff0ba5 0x984671c54b1671 0x16c430d4ce58386 0x9423189e899cf)) (q (w 0x33a6093882293d3 0x3c460585ab08d5 0x2924475876c99d7 0x7640ff853899db) (w 0x16cc23c8afa83b3 0x232c46387731102 0x274e0e189d295f7 0x33be5e584d71799))) (q (q (w 0x33c63a9847b1109 0x20825d7cbaf1105 0x2c4a679c73d08f6 0x164c44d4cf58b52) (w 0x237c3bd88db19ef 0x1af44c24cf99066 0xadc4c881be99f7 0xaa464f4cfd81e6)) (q (w 0x2ab61c58aac993f 0x30da085c38f0215 0x3f45d54c37838a 0x267e5ed899e9757) (w 0x2b0a1d9c38b0765 0xe2463f4ac38a46 0x1a6175806898ff 0x21f267ec0f919f9)))) (q (q (q (w 0x72c49d487d8396 0x30b61758c2c9277 0x25ea541c9a51505 0x2f6c25a497b934a) (w 0x42e1c1810a896b 0x240a1d9c3b10765 0xe0463f4903864e 0x269e5ed89a698ff)) (q (w 0x140212fc25f1275 0x6ca49dc50519de 0x311a677c0f901e6 0x4bc58e4cff845a) (w 0x34062bb858a963b 0x2bb40e282e71951 0x340e10f830a9953 0x28aa682c8f91139))) (q (q (w 0x17cc4664a2b865a 0x1df6097877c9a0f 0x342641184d10ec5 0x233219cc27d0671) (w 0x7fc6164d0b8c02 0x2a7c4494c2d838a 0x2e165c288509a1b 0x343e441847f0ea1)) (q (w 0x34463b9812f1125 0x2eea689c2530fe9 0x7143fa8d1583aa 0x344e1738d1306d2) (w 0x8f418983bb0575 0xc4e0ea89a11766 0x230c1ddc1dd17dd 0x345e3fa8d130a3a)))))) (q (q (q (q (q (w 0x346641084791049 0x2094411847913e9 0x3132410c8211062 0x1e7436389f58ca2) (w 0x22944d58c970a06 0x33743d048219042 0x40c0c788211152 0x3124063817504d2)) (q (w 0x303450482bd17c6 0x194046824d06ce 0x144c2b28983047a 0x18040ee8bef0bfe) (w 0x344c3fa8d17118a 0x33761dd80009043 0x2b40814d178a3a 0xd9c50482bd17c6))) (q (q (w 0xeec2b28983047a 0x231468b800103ba 0x344c410819d0316 0x77455a8bba9043) (w 0x7744c8887a9777 0xc7268bc0011a27 0x8f411f82b302e6 0x267c5ed8b2b045a)) (q (w 0x27c44b8825905c2 0x1fbc4514d1b8002 0x163430185411356 0x2f6c595824f011e) (w 0x98c12c82c505c2 0x27c468d80010346 0x93e4688b9f1042 0x1e32131c2e9189d)))) (q (q (q (w 0xb4c437874311f2 0xce418e8ab1028e 0x93c0ed82b300ca 0x8b42b9823d047e) (w 0xb844cf8bdb1656 0x346c000897104b2 0x98c5cf89f10612 0xcb441241479042)) (q (w 0x1b0c305893b0ede 0x177c37a86fb0e0a 0x232446788d30b66 0x93e5cf817d030e) (w 0x1944169c9a302d5 0x17843cd83398dfa 0x16342a088c9173e 0x19412c81a3011e))) (q (q (w 0x1d0458684068fdf 0x1d24388874b0e6a 0x18240fc80cf01b6 0x1c14361816d02d6) (w 0x1bf437a86fb0ca2 0x234c44185b30bbe 0x64c468879b119e 0x8fc032824f0fde)) (q (w 0x2cac2b4822d0ae6 0xb14170899f17b6 0x51c000897104b2 0x20841318b9f13e2) (w 0x9045f68c6c81b7 0x40ee8259047a 0x301a06dc82101b6 0x20840008bdb1a2a))))) (q (q (q (q (w 0x36c19a836506c6 0x93e1c3899e828f 0x1f5a131cafb1141 0x98c45488df199e) (w 0x5b43cc42638ad2 0x267a1c3c70d0ca2 0xd94131c31f04c6 0xd8c0a389d5173e)) (q (w 0x2682203c82101b6 0xd1459581d517c2 0x101c0c9817d0682 0x45dd836517b6) (w 0x101e41080db06c6 0x31e2131cbbb04c5 0x1a4c3d786bb024a 0x1945f180c701ca))) (q (q (w 0x9045d982bb0406 0xca15dc31f047a 0xe1c4444033876a 0xe1c30743b580ca) (w 0xed4450847911be 0x17fc11f89ab00ca 0xcc09080c70abe 0x98c23882bb03b6)) (q (w 0xd44127815d0546 0x27544cf8569046a 0x101c0cc8183031e 0xd940a380011776) (w 0x208406d831f06c6 0xacc596831c8067 0x81c11e823f03b6 0x27c44b88bd11656)))) (q (q (q (w 0x9645ed819f0316 0xd8c1898c0681b7 0x2f6c0cf818b01b6 0x147458940db84b2) (w 0x8b4105807d0fa6 0x48611e82411766 0x233c2d983390bbd 0x234c4648d0f0f36)) (q (w 0x8b42b9823f00ca 0x2cac0908bdf03ba 0x27c44b88bd1058a 0x2f6c0cf819d032e) (w 0x62c00080db04b2 0x902090c8210066 0x134438b414797c2 0x182c5b4860f0c16))) (q (q (w 0xaee036872484c7 0x40c15f42d385a6 0x157c11f807d0016 0x93c0ae814703b6) (w 0x27544cf823506a2 0x36c09083631776 0x62c0cf800104b2 0x20840198197033a)) (q (w 0x36e30088c28067 0xcc090c5f91185 0x7742d482bc828f 0xd9c12981470776) (w 0x222a189c0330002 0x140219cc8ab08f2 0x229444b83638992 0x1dda1dacb9f11b2))))))) (q (q (q (q (q (q (w 0x221441787531456 0x1af41da819711b2 0x1943ce816d0c8e 0x16a416180c719fa) (w 0x86417482e70776 0x8f45d9887b0406 0x7742fd82411322 0x42fc8313028e)) (q (w 0x93a0a3c0330bfa 0x9644b889d51732 0x93c0fd8a428627 0x140445041fb9672) (w 0x26ac582870b0d86 0xed63b988d3173e 0x2c143cd89f50e19 0x1dcc1da84d10316))) (q (q (w 0xed644988d300ca 0x16341fd85051141 0x22a2203c5e10a82 0x23c435e840706c6) (w 0x2e7c488864b0c8e 0xed40be81970f36 0x25c4162882d1126 0x8fc032823511a6)) (q (w 0x7ec3e98569045a 0x17f400082590bf6 0xed601981470bf2 0x101e6778be71681) (w 0x9045ba8cf50585 0x101c03e825903ba 0x162c10c808f080f 0x8f44c88bb30482)))) (q (q (q (w 0x412c81dd179e 0x51c2fc83b50bfa 0xd140fd43b58066 0x412c89710626) (w 0x344a349c5f90bfa 0xba4349800104b2 0xce0198147076a 0x51e1ba83851511)) (q (w 0x1cba1dac4c91125 0xc3a38bc7a300da 0x108239ac23f0406 0x9341b44421838a) (w 0xb9c6504345868a 0x1e7432489108e97 0x4bc61d8bb51782 0x1944b1836709a2))) (q (q (w 0x17fc4c1823d112e 0x7741dd851d0aca 0x236441787770002 0xcc685874b116a) (w 0x49418647d7918a 0x94c5f747ef865a 0x264415e887b0b52 0x178c161482183ba)) (q (w 0xd9c1dd8bb30b52 0x40ee882105ce 0x1f5e46280330fae 0x2226173825310f5) (w 0x225c64b813714a5 0x1e7441788a511d2 0x5f40c78a09018e 0x8f41b38257032e))))) (q (q (q (q (w 0x14742b286010bfe 0x264444483bb0fae 0x1f5e00088c503ba 0xb0c1b38bb30bc5) (w 0xeec3eb85a91042 0x40ee89911112 0x2d522d4c8c50066 0x13445f945e3884a)) (q (w 0x137455683928faf 0x274a26dc5ff09b6 0x104a26ec1c505ce 0x163448e8821923e) (w 0x3f40c581871952 0x23c2c6493b84b2 0xadc11f81a31952 0xc4c5e7822d05d2))) (q (q (w 0x13744cf893b03f6 0x1f5c3ed496384b2 0x1efc3d786c50d2e 0x31c03983870d76) (w 0x309c60582bf0346 0x57417081db00ca 0x157c595823d047e 0x2f6c4b185ff0ae6)) (q (w 0x96426e899f1276 0x16a4019800101b6 0x32a42f1895692c7 0x2f3c0ed82b712de) (w 0x267c5ed86050626 0x232a189c25909ba 0x19e44ba8cf904c6 0xe1c3cc816d0c92)))) (q (q (q (w 0x19415f831f018e 0x8fc0ae82e117a2 0x17fc5a7855f1656 0x15a449d89630626) (w 0x9645ed84dd133e 0x36c01985a90002 0x32a4410858c84c7 0xd142bc8bcf056e)) (q (w 0xc4e12c81fb0fa6 0x2caa1a2c2e70841 0x64c189857316c6 0x267c5ed8263032e) (w 0x96401980db068a 0x16ba131c5a90002 0x247c1c984270896 0xacc4b78aed0b1a))) (q (q (w 0x1f4c2bc8bcf056e 0x1a4c28c81fb05ce 0xcc13185f90bfa 0x16a4000825917b6) (w 0x3f40c583c683f7 0x101c5f68b1300fa 0x81c105858b011e 0xb841748b2b19fe)) (q (w 0x9045d9888910f6 0x7ec0ee823d1322 0x16a4000825917b6 0x7ee68380338066) (w 0x27c412c8b4b17a5 0xace101830a84c7 0x1e42170cd191065 0x230a189ca630c2e)))))) (q (q (q (q (q (w 0xb9c68a43458be6 0x2f242f88b2b04c6 0x412c8b4b17b6 0x12ba131c033118a) (w 0xb0c0c580b516a2 0x23c1ce80f700fa 0x340401081bf05d2 0x14fc5d98241176a)) (q (w 0x7745e48b2b1322 0x14a42a4800104b2 0x17dc0f28cdf0a3a 0x98c2f981fb0be2) (w 0xde40a340338066 0x7545d941478702 0x7ee1408c2683cb 0x2ea2131c07318d5))) (q (q (w 0x29fc64642e781e2 0x2d442f42e98992 0x1dc0d343878586 0x101e0788932878f) (w 0x11c423c846b0519 0x53454089688897 0x2ac2038736829b 0x33244758b52880f)) (q (w 0x137606380f10e66 0xc1a173c2e70e6d 0x15840de81c1020e 0x51e22a814705ce) (w 0x244a173c62f0e69 0x46c183457980f2 0xb0c05b81d5053e 0xa0421781fb0dda)))) (q (q (q (w 0x11045db411b81ee 0x166a0fdc4350712 0x272220c1ad035e 0x83400045a980e6) (w 0x1a4e54f88c68bc7 0x255a26ec0fd09b9 0xb6c64241fb83f6 0x20ac05e87248e6b)) (q (w 0x1a4c063896b0f32 0x11e466886bd0d4a 0xaec0b64693851a 0x33443cc86c70ca2) (w 0x7ec06380f111ce 0x17cc2d486930af2 0xcc00088c30422 0x2c06d88c509f6))) (q (q (w 0x12460d584908d27 0x328c16d82230142 0x23c41ad860f161e 0xc9c346862f0e0a) (w 0x1b1c35f86c1010e 0x234c2648501108a 0x7923e9c2a908f2 0x48434941e584aa)) (q (w 0x16cc19382e88d27 0x1f6a48fc8cb1043 0x1ecc3d786971042 0x11e448f88449043) (w 0x36c019828d1056 0x247e46185f3118e 0x1c1442282711195 0x18ec41585010d7e))))) (q (q (q (q (w 0x36c1a288c70066 0x13242d98c6084e3 0xb1401988451196 0x94438288fa8c77) (w 0xb8c1ad83610d0a 0x1d5449084c9064e 0xcc31d884b11ba 0x11c42368487118a)) (q (w 0x283231dc2c501ee 0x18ec5a588e705c6 0x309c0ea86c91056 0x112c23680b5070e) (w 0x51c07b827108e2 0x36c27d8033123e 0x9c646280010d26 0x4e41748bdd1281))) (q (q (w 0x234c3e98cb7064e 0x21142fc85910a32 0xcc14686950502 0x1a4c138882b0be2) (w 0x46c0a3413981b6 0xa3423c81388237 0x1a4c00082710236 0x46e06d84fb0066)) (q (w 0xa1c14d82990c35 0x9540ea823c8273 0x46e08d889284e3 0x29ca31dc5b31531) (w 0x17fc4614693816a 0x914570411b8236 0x3c43238cfa8fa7 0x1efa26ec1fb09ba)))) (q (q (q (w 0x10745b247bf9042 0x211404388ca9043 0x411f82451056 0x46c028804b1126) (w 0x1372473c03301b6 0x121c14680010b52 0x2c02888e708f2 0x36c462811b0066)) (q (w 0x212c410884e89bb 0xb6c10d82729043 0x18bc1ad830d061e 0x14942df86c70d1a) (w 0x132417485010c76 0x20844658087064e 0xa3404b81231056 0x13743df82a91126))) (q (q (w 0x255c08d803301b6 0x13743df80b30156 0xba608d803301b6 0x101c22580b3028d) (w 0xba423c8487051a 0x46c27d803309ba 0xcb431d411b81b6 0x230c2ff811a828f)) (q (w 0x5440a6411b868a 0x48408d414d88aa 0x4862248a5e8237 0x19f41ad89070619) (w 0x744e642e98d16 0x17ec30185ff10be 0x2a2a203c0050006 0x2dbc2be44dd93a2)))))))))) (q (q (q (w 0x1efe0cb8b9b1726 0x119a410c0f71319 0x1fd2473c37906ea 0xc1a47dc245047e) (w 0x6d42b082c301d6 0x6f60e081bd0362 0x241e294852b0b09 0x11b42d585330585)) (q (w 0x29dc650491f88d6 0x24ce08a81009243 0x30fa49dcc9f1911 0xb7448b49639202) (w 0x2636017869092d3 0x35a3f9c0f50fe5 0x35a4cfc3330b66 0x17bc2f482c50b62))) (w 0x71c17f89a493a7 0x151c2a649f1839a 0x27d60fb8ba08a9b 0x28ae62885470a72)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(3,1026919682631073927),(4,118761685573767),(6,1026919682631073931),(8,1026919682631073939),(10,128652659474566),(13,14564114486),(21,10035389090458142646279),(24,792729752825897095),(25,16644579511),(29,2535548817783202240660741470543901),(30,284756435538809090376894529542),(42,15906463915),(52,9187573050424830730423),(53,1121523863249158325),(58,119861331779735),(64,95668115996815),(65,1026919683100868776),(67,37782510941183410327478320),(76,37782510941179011878084630),(78,1085463728873414798),(80,52174511276858908223245567086349860904),(87,7969961822627082592394),(94,3579078226248215027729),(100,1121529912375042229),(101,37783211917445566571151389),(107,4612208486566060326968),(109,1884347),(112,118477903405421912725274630),(116,716156463526002742),(130,963870386017198219),(133,8892389116998885998797),(135,129204831092790),(141,9150620989088540336225),(144,69521389057112789134934210),(156,76473487377727441545355410),(163,309521584070576447957808668701),(164,3121499),(166,8080642278820653785222),(169,981886983952629915),(170,3383607),(174,1085473625216540847),(179,10588994098295986184221),(216,873790146729820294),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(221,14794739135668052885538),(222,614076899472173896322188918918),(223,873793445264703622),(224,873797843311214726),(231,107214464712872),(233,161630893957143),(236,1040455771018895529),(240,8929264565456209174663),(241,8523413684433464967302),(242,1085468127255666827),(243,9187564044322335940742),(244,1035927981128999046),(250,73450729886136926427553966),(252,7896044219949998620695),(253,73148498570861897797746822),(258,163830185680906),(265,9298140900131283918875),(266,1053944579064430763),(267,1053937981860438154),(268,1053944578930204810),(293,30225064172449968842620944),(295,623996742093032377854448730280),(303,9187564032778806075537),(305,1058442681200550027),(312,1085468127255675049),(313,282280554095039643588122443794),(321,851282596369686674),(322,1089971177462849682),(323,1089973376486105234),(324,1089973376620322962),(326,117660630597718),(327,1085496716772638891),(328,1666526483470770226),(329,14020966716625669070901),(330,126034796609696959604080660),(345,1414224295265525810),(349,126453501124623),(357,123617129618052973334986786),(361,86446682442476294964903967),(363,1441187618846318617),(367,1085463729074946190),(368,9150593984536695742522),(371,130872714015405558066536474),(372,129361814882671981649944602),(382,1121523315305160857),(384,1116998273120780440),(386,1116994424628682904),(393,981871590654828571),(412,9298167937122211668057),(413,1139516821147680944),(417,139104932995265),(418,2072806),(422,1135012671898730652),(423,9187347846252058771629),(432,1089970077414260850),(433,1585335794821455960),(443,128657491853515),(446,9187573052624927908041),(447,14499591248083033849922),(451,8929174493463661822102),(459,819754099772031030),(462,117661167575174),(463,126457260597382),(468,128452205653182433972502536),(471,1121514518809747640),(473,1135044011537080521),(474,1035947769452044381),(477,74962256293718160435437736),(481,1080992019110232232),(482,119860459298954),(483,67706930236360894685839503),(488,7707625169459994638185018889404482),(489,1693488165703065656),(492,1008921229120831632),(494,9298244509318241714379),(515,986388935453491335),(518,616566985867709923647262564412),(522,131956429430928),(523,6789226075725338370219),(528,8929061902373466005673),(529,12470512451469814947858),(533,1094495120471548102),(536,1049465169229701254),(537,1089988771796639890),(538,1089990970819895442),(539,616566985867709923647262564411),(543,1049465169229701263),(544,203417369329699),(547,7859263338288086687922),(549,63475689917244338323857497),(560,1135037413930541228),(564,118761685803158),(570,122408203798455938494070850),(582,1288059732078313497),(583,1040428282691272873),(584,3689583026114675408906),(588,1040432131049119914),(590,616566986015765833424005963970),(591,1288079523287638030),(592,9187505488733100589209),(593,9187505493132019597506),(594,5111783787408652626005325860470984),(596,623997044361412295409798979800),(599,74961665925842512922214550),(602,623997044324478254521815269548),(620,2028478672963555933725056765018140),(621,623994626103886146435678953666),(622,19647258443765338347905050),(625,114857140314784724117061689),(626,8412728729037172129949),(627,9335079445721964413122),(628,68917073748281861346967709),(630,9335079443521531822237),(631,1666456664415027250),(633,963853886832238615),(634,1135030266232520860),(635,29319808829440772280672285),(638,12987070831177367224400),(639,1008927826593251472),(643,36574286124867379909812249),(645,1040450275608092807),(650,2900067),(652,15705358563),(653,16242229475),(654,16242262243),(674,197919140020264),(678,75264524642109967430238402),(682,1117024664621220008),(683,1117020816129196200),(684,1135039063399415980),(688,7158165463545855164550),(694,200118431744044),(695,139104126894096),(700,7932924206644854997131),(701,837771247530205330),(702,1080992019110232231),(713,940939013525403965817992208413),(718,9298167940976811344081),(722,134704335896755),(724,1085463728873414795),(730,13872496542212319518776),(732,869297544769167533),(733,76171477310752275358351477),(736,297140974714950986839901093940),(737,123324084749819053097779250),(738,1139547611231748280),(744,1135043461982863572),(745,1117027414004367540),(746,623997043402050974995499638963),(747,1135043461982617780),(753,12550758539),(754,11843201539279130247199),(779,981870484633411611),(780,136355885326525),(782,14351864145614343323654),(783,13651153631026661179442),(784,14499438098204019736582),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,157240296464410),(789,986407080080089238),(790,3514655),(791,3547451),(792,3350797),(793,3481873),(794,3547409),(795,792356585627828945952193339446),(796,76473745663680668939780273),(797,37783396492990289057349692),(798,3449113),(799,3514649),(800,3247018808625449869326),(801,3416349),(802,3514653),(803,3383583),(807,1121530462063755417),(808,3547423),(809,14499591230488700059682),(810,14647165183078376472610),(811,3187043),(812,3186983),(813,626472924366146514227314466984),(814,3252579),(818,490934143778381834),(819,9039931532844889342146),(820,571996609764109550677930729494),(821,132506990485703),(822,2892087),(824,3449143),(826,3547447),(827,3383611),(828,3416379),(831,13872496542762679066649),(832,80273610948675),(838,3547457),(839,14942313105852063088706),(840,2028448957264014187361744988487686),(841,116010826260627),(842,126453636219014),(843,1089951383434608754),(844,15052993570294320398402),(845,131951194357894),(846,3383631),(847,3481935),(848,127008761258150),(850,3383639),(851,3121495),(852,34760196396652087829258262),(853,3514711),(855,132506990485680),(856,157232243359761),(858,3514715),(860,1044962122311065775),(861,702641815480746012),(865,3514721),(866,1116972981198831736),(868,136355079839911),(869,557139818393957665187208216715),(874,1085495067505336465),(875,1085463728604979342),(877,222108664299564),(879,11585118278274758623261),(880,4612208486017445355549),(881,3383667),(882,3416435),(883,3449203),(886,1094493471136735379),(887,1139543212648169648),(888,968382784086392978),(891,1135037413930401964),(892,1441187618846343197),(895,1085489020191482032),(896,8892326053408620945593),(898,3416445),(899,129204830552118),(903,1121530462130938039),(907,1134993977180651535),(912,117660227911766),(922,1441218405574451217),(923,684627416971264024),(930,1441218405574606903),(933,8929264569304701395113),(942,238048629981232),(943,1121502422705299632),(958,9297861642867312123931),(960,4464634531228745654297),(961,1085466478122352670),(978,1121515068766748853),(979,16174817457),(981,819735405792378934),(983,837749804301860922),(985,864771402066083904),(986,157232243326993),(987,9150404794861318774800),(988,117570471175457090184601610),(989,9298276025712023183453),(991,343046002946022601982329708066717163774130),(993,1008886590141939808),(995,9298244509318241714380),(997,9187573055923462799573),(999,1441218405574606873),(1001,1441249195926757435),(1003,114852565094406981922807837),(1005,1134987379708313724),(1006,2398346977998698528794),(1007,12618009843415447429145),(1010,2398324453952576495638),(1011,1117021356958621783),(1012,4612172460518827057181),(1013,1044962122311000233),(1014,14020088512500852293692),(1015,11585118260681968443421),(1016,1288077325875011598),(1017,1094493471136538771),(1020,8560329705972183711912),(1021,3579064711051689263152),(1026,12765583798204147130397),(1029,73146875099735434166681735),(1039,6862904954082770862138),(1040,8486488680434569994374),(1071,8929061901822569136274),(1083,8892371081157080899754),(1084,8043744286519219970071),(1085,8523269561548874842287),(1086,75264524556531677361733805),(1087,6973711533059362496566),(1092,8523269566496677159081),(1136,1026942225639678146),(1137,2629919),(1138,176473696845846),(1139,14497276099),(1140,1117024664016846937),(1141,1288079525166702614),(1142,10551947485560669921311),(1143,157784281120816),(1144,3449209),(1145,3088705),(1146,4464634540573453647920),(1147,8264979067335235330075),(1148,34759975017706601956188174),(1149,131952805003313),(1150,4464634536726706651192),(1151,3579082725447916797966),(1152,3088695),(1153,37782916774043986778587184),(1154,2892091),(1155,16175112400),(1156,1585333595798167632),(1157,1058448728514674830),(1158,1080983767806124125),(1159,1080949676838461499),(1160,1288079525166702606),(1161,968374535870169230),(1162,11437526296992653131814),(1163,72846488431799447537066040),(1164,11806479192865622130736),(1165,1135043461982617785),(1166,132506722082992),(1167,73450840764777346622742678),(1168,8929264587446643253417),(1169,1117027414004408500),(1170,2629947),(1171,1445688469694595114),(1172,4611978784842518511658),(1173,873796744135131270),(1174,1121523864993988761),(1175,2398346971950243561486),(1176,3121505),(1177,6826115049276268757126),(1178,2892097),(1179,176478126571600),(1180,157786428899408),(1181,7896026205551489114135),(1182,37783396492986988710199325),(1183,3383643),(1184,3579082731499056414746),(1185,2842939),(1186,2580767),(1187,29319845686888028321480733),(1188,36574286156372784414244886),(1189,4464634531777360658488),(1190,2629943),(1191,8265118727857723637904),(1192,2810167),(1193,3449175),(1194,2810143),(1195,1035946125889290374),(1196,3088727),(1197,10588822942266880737311),(1198,175933739245628),(1199,1040432131183337622),(1200,2892119),(1201,13909362977973501091862),(1202,14315123807345938333762),(1203,3579082729848245289008),(1204,72846488431799447537066009),(1205,788217356300238987),(1206,842269348257251467),(1207,14430003350),(1208,1085473625686343855),(1209,18136064262251954405949466),(1210,3416411),(1211,12765664863547799822362),(1212,1139547611231748312),(1213,623997044361407791257462661287),(1214,1085494517078286505),(1215,1089990971155439762),(1216,1044962120432017583),(1217,1040432130981970062),(1218,106394770402113081545195617),(1219,1089997568291299411),(1220,1134992872366907451),(1221,864793938631483456),(1222,136126905203957675241519840365291285585926),(1223,1135035759427330109),(1224,15503745190),(1225,2398328957551734079502),(1226,136904835317790),(1227,8265123215508995563547),(1228,842269899086880907),(1229,1085495067303862445),(1230,972895731307430035),(1231,37783396492987538466078749),(1232,869295345141883022),(1233,1035930179481075739),(1234,16711983288),(1235,8892326058356624605360),(1236,1040449725516931207),(1237,1135030266030686301),(1238,76171219020309195453202601),(1239,7084382987553988771984),(1240,209461327659064),(1241,9335174030111171870889),(1242,15436636306),(1243,37783396497499936803749944),(1244,173177443942456),(1245,1445688469694595098),(1246,2398346977999235465242),(1247,8892357587952331268290),(1248,1693481561117065272),(1249,3121467),(1250,9298275992726473170974),(1251,940931152814725640233459130428),(1252,1117021363333701687),(1253,4464580488031405129753),(1254,8633913992245169733770),(1255,1116976274834137143),(1256,1445688469694529562),(1257,75264192533107112520720444),(1258,76171218835662161023672476),(1259,1288079525166702609),(1260,6863008486290155315225),(1261,1441218405574565936),(1262,1589837195895308344),(1263,96218408665131),(1264,1058448728581857422),(1265,7084261359569871495198),(1266,1116999922856960055),(1267,13651108582383788974135),(1268,14564253847),(1269,103915594293390),(1270,96218677321870),(1271,11585073225236054728730),(1272,1121522214183026840),(1273,1085497268072218825),(1274,9298280541963685273767),(1275,1693481561116835896),(1276,1040455769877454919),(1277,1116998270905163831),(1278,8412728729038447247554),(1279,7084252354570109820987),(1280,8412710711340798935063),(1281,74962293209726508034818248),(1282,8412728726839155589314),(1283,68917073721256414553850006),(1284,1040432681274695830),(1285,1116998273120706712),(1286,126455918198952),(1287,7158124910807975280774),(1288,13872496542762007986201),(1289,72846045570359781437407376),(1290,5050914267817201515230301978230923),(1291,1058442130840731787),(1292,9298280542513307254996),(1293,1950091627960090650),(1294,1058442130840871051),(1295,1288077324264357913),(1296,2842911),(1297,37781330205426611837419534),(1298,247615514018863101733507317766),(1299,127007620407462),(1300,1292566082363932698),(1301,623997044324487282064853745838),(1302,1121520016703504534),(1303,2066283061724846407694),(1304,1441220604597829661),(1305,1117021360649674841),(1306,1121528813870252208),(1307,3579064714900986707990),(1308,132502963167313),(1309,132505110650929),(1310,113647919311233919278841905),(1311,76171219020335037466517712),(1312,571997214079711165617330774162),(1313,8633913992795529773222),(1314,157786428866640),(1315,436897544447148049),(1316,1288061931101593622),(1317,12765709902292852490266),(1318,1585320401323098183),(1319,3209985700644520189978),(1320,2066283061724846440470),(1322,1085494518957400233),(1323,193522167455817),(1324,207262304403512),(1325,963870386016215063),(1326,12765709898993713274909),(1327,8486475169637500256450),(1328,4612122915974116999197),(1329,711654509138894875),(1330,623997044324487282064988283088),(1331,1121520017039089872),(1332,8486331036855090659496),(1333,1288077325875011610),(1334,130307229155533),(1335,824256049930616982),(1336,10588976081698453446681),(1338,1121523315976634537),(1339,1040455771153162409),(1340,8560329705974331408578),(1341,1121530463808970968),(1342,75264118786712700272050370),(1344,824246153117778006),(1345,623997044361407791257462669479),(1346,1711502556964552764),(1347,12765561280205473407007),(1350,106114683740217),(1351,132506990280809),(1352,193528073035864),(1353,1121528814205984976),(1354,100067437764751),(1355,4464634531777360658457),(1357,9187573055923462873301),(1358,1990830),(1359,12618090910408166268950),(1360,4464548965583463874585),(1361,4612203985716957085783),(1362,127008760471591),(1363,1292583676697788442),(1364,114856845130850747745271857),(1365,12618090910408166268998),(1366,9298244509318174744777),(1367,972895731106177177),(1369,111829918476942290041921591),(1370,103916131229862),(1371,4021768552223655608364),(1372,15571148995),(1373,1135043461982617789),(1374,31737992437986521172475938),(1375,8929206035155875692742),(1376,15369437304),(1377,4021732510230617849890),(1378,1085494518957547718),(1379,1085494518957662409),(1380,37783396492985339442855992),(1381,132506989699153),(1382,1040450275608019079),(1383,1089975025887764626),(1384,10884029392041627942946),(1385,8929264583050610270409),(1386,9187505488733838868674),(1387,9298280542513911234761),(1388,11437499272096421175334),(1389,1121523865061171353),(1390,1441220604597854264),(1391,27808651491857247890653210),(1392,1441220604597854256),(1393,5276061572045281157142),(1394,842273746773524627),(1395,1139547609419415733),(1396,1135041812513849533),(1397,1085473625619234989),(1399,2066283061724846432270),(1400,596757225045801650684908077250),(1401,1121528813870399686),(1402,1121523865061171369),(1403,76171514217785310546690228),(1404,76171514204269013099806900),(1406,12765561280206010277917),(1407,4612122915974116933661),(1408,1116992773347090489),(1409,37782510941179012280967216),(1410,14020088505352482938909),(1411,4464634536726706454545),(1412,193520556802065),(1413,37782916774043986845720624),(1414,123615100291544634567647238),(1416,4611978784841981575194),(1418,13872514559911175979064),(1419,13651153631026661310546),(1420,15532721526545035624504),(1421,1008923974476701785),(1422,3579078226249758760989),(1423,7158165463547197513866),(1424,1121528813870399654),(1425,1558296054712647751),(1426,1585335794821431325),(1427,10551803352778528759833),(1428,564559297937638673671957897362),(1429,8412526042313250930856),(1431,34760196396652087829258266),(1432,56826413423925238221193362),(1433,6973711525362110013470),(1434,864790096045736000),(1435,7084337941660231131200),(1436,9298244509318241452204),(1437,851283145722814630),(1438,842260551761551502),(1439,7158151948349799022735),(1440,72844938756707060769087634),(1441,4464634536726975152184),(1442,1040455773099180166),(1443,101716571013289),(1444,6862977020473640075402),(1445,9335169526511208620205),(1446,65289927304997658451706002),(1448,123159598211216),(1449,9150566928848098377817),(1450,72846340947976033335263408),(1451,623994928445985477490598428826),(1452,1139543212648366256),(1453,968370137823658119),(1454,309521584107469915760302956561),(1455,7932924197847889428614),(1456,968374537145409671),(1459,1116971880478941265),(1461,56826413423925238221193367),(1462,842269348727054478),(1463,1135028616763613340),(1464,1040455770549117063),(1465,1044962120163614886),(1467,13023797680638599094294),(1468,9335174027362191507637),(1469,1062978720112394410),(1470,12550774955),(1471,1053944579802652841),(1472,1121528814205984944),(1473,72846193360509896266252482),(1474,188030850195478),(1475,599232500292505206097327055048),(1476,1117024664621359272),(1477,131957033476281),(1478,9298140884736309698590),(1479,1121523315976298665),(1480,76473561164692741804105885),(1481,1121502422369714342),(1482,9150548930945954291766),(1483,1441187618913443865),(1485,1121523865061171383),(1486,1085496714558021774),(1487,1117015867252736089),(1488,9298280541963685331113),(1489,5829855740962542395422),(1490,8080547694432385982598),(1491,1103483076057931942),(1492,6752183951195412414550),(1493,64986515114354246910296094),(1494,8597218685024632193218),(1495,1053965472469549145),(1496,1139516820946280621),(1497,96768768655499),(1498,8929061902373466046630),(1500,129203220398110),(1502,128104850071694),(1503,4612208486566060294173),(1504,8458230325794783856397525666996250),(1505,74960522106096258035064984),(1506,128106460790951),(1507,235851754471512),(1508,1139516820879220912),(1509,1134986279256858705),(1510,702640713217220636),(1511,8744810635517526139046),(1512,869298094457921712),(1514,6494042135150621548688),(1515,11585897383967863488556),(1516,197919140159528),(1517,16175112368),(1521,101167351849095),(1522,75264635363083714307678375),(1524,1094475325906346131),(1525,7158129430351393734795),(1526,16242204843),(1527,9150666051479267508390),(1528,12802603403636021887036),(1530,4624869764775942602002249773301894),(1531,1116991675178483832),(1532,1089977223366983776),(1533,6789212565475876470904),(1534,11812520078),(1535,9150688575523980214422),(1536,1058442681200779430),(1537,1085473625417834557),(1538,37783211917454912755327005),(1539,68915893012529460567990440),(1540,9187564022332975931565),(1541,968375087236792473),(1542,124806650757288),(1543,8412557571359201657000),(1544,1026919682631073959),(1545,8412526040113757872262),(1546,1135041812513841332),(1547,9150566931049000927325),(1548,8929206002164486258781),(1549,564558995558641344821335548071),(1550,9150404784419448447030),(1551,103367622207080622914215958),(1552,75263934283211826116313222),(1553,824254950485901447),(1554,6936818046012461760659),(1555,968375087236792467),(1556,1040432681274720431),(1557,69823878640316744065187990),(1558,76171514204247570341306537),(1559,8671010152272834715817),(1560,16308748318),(1561,10604134430),(1562,9298280542513306992820),(1563,9298280542513239957673),(1564,6862891406993494630427),(1565,8523364137141049614495),(1566,599233709697931143498830307487),(1567,11437499272096421175318),(1568,9187577554575019221164),(1569,1121521114201645228),(1570,128654941454504),(1571,1026919682631098536),(1572,828762948898177171),(1573,1067481767030948006),(1574,10552519480646496935950),(1575,132504104698040),(1576,75264524642109965081100456),(1577,1292596872448065586),(1578,2072771),(1579,16711983320),(1580,52178486817342868605389232924977979442),(1581,96723363782131353471352880),(1582,1085463728873529489),(1583,873795096142897298),(1585,123315045737123898500644930),(1586,6863017558368784269427),(1587,8560329705974331482306),(1588,616567590700032066023480500418),(1590,1040455773099180175),(1591,1121530463808970936),(1592,1121530462734844057),(1593,623997044324487282614945054891),(1594,11812552870),(1595,96768768655375),(1597,1121529912375124149),(1598,193520556802123),(1599,9187564041576979701936),(1600,6369444191570174390306302847287351),(1601,11843327642267988451354),(1603,66497856824778177679360139),(1605,123709823778905),(1606,14020088509750865256508),(1607,193520556769295),(1608,136905372811497),(1609,16712024297),(1610,1121528813870096557),(1611,131951059804241),(1612,106394770402078996147478615),(1613,104576695600647841765384221),(1614,12282306727),(1618,1121528813870317752),(1619,6863008500583537827867),(1621,15436636294),(1622,75264044819568778020069511),(1623,74960116241692341310070841),(1624,131953476337832),(1625,111829881506892948957519927),(1626,9298244509318241558704),(1627,1135035763588341853),(1628,9187573055923462537397),(1629,1945623766286172220),(1630,1121529913448792245),(1631,9335174030110903369933),(1632,1026919682966642856),(1633,128655813476472),(1634,1139543209829400749),(1635,981883686357368922),(1636,9150422813660022513722),(1637,12987624804171660402780),(1638,9298275989428407902297),(1639,9298275991627162722397),(1641,106394770402076797124223067),(1642,9298122867041077305433),(1643,1035911483689214039),(1644,34759975017706603835285526),(1645,1089950282312065105),(1646,9150666051479267631272),(1648,69520355917831526730317998),(1649,76171219020334484220641449),(1650,9298244509318174482601),(1651,1139540462862303349),(1652,8043618117555973234715),(1653,8966090515552203628697),(1654,10552519480646496935958),(1655,7158160953350030549130),(1656,1080981568514433113),(1657,7896044216647773003834),(1659,63145348291007673556275872826944610333),(1663,1067478468093370536),(1665,11585046203638290464813),(1666,5111706999458292928189618999992334),(1667,2072816),(1668,8043618171438351753274),(1669,1966267),(1670,103371644061172647422779414),(1672,1035947771532107803),(1673,1040432681274704047),(1675,127005942538416),(1676,8265105217604838694970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29f2529c1d115b1 0x109e24987cb084e 0x151c2e782ff0bdd 0x16ba539ca7b14ea) (w 0x1a6a53fc443089e 0xa52544c14b029e 0x205dc0bb04d6 0x28fc5e2826b8486)) (q (w 0x12ec44a42958552 0x2a66341893f1517 0x27ec14a88fb06be 0x247c40842958986) (w 0x23ee2fc85f1147e 0x204c558c9830001 0x11b42fc829511f6 0x110c27c838f0832))) (q (q (w 0x17e442385f108d6 0x2f1450a8000852b 0xa5453d85e9123e 0x55c0018051073e) (w 0x11ac236842f0b3e 0x62c0b9817116de 0x17c40bf81850312 0x520abc1230bfa)) (q (w 0x8fc000417181f6 0x233247dc245052b 0x27ec3ff4a158bf2 0x55e286815693f7) (w 0x520b8c0f502e1 0x11b40bb842f0042 0x55c2fc817108d6 0xd7c10189d082e3)))) (q (q (q (w 0xf6c2c58057048a 0x26242868a6d07ce 0x9144dd835e93a3 0x1b2453f8bb304d2) (w 0x13e422184670a5e 0x2dbc5de855713a2 0x14342fc8907147e 0x4297c5f11312)) (q (w 0x26ee2fe85f9105a 0xaca3bec77d1139 0x2746153805704d2 0x13e406183e707b6) (w 0x18c4e840c38016 0x30c1c6845106ee 0x18e5de8251001a 0x15a061c3db06ed))) (q (q (w 0x18c13282310452 0x183c2b4858b03fe 0x1a0c34286770e0a 0x1df406b835b0b62) (w 0x28fc06184c31312 0x2c044dd882d120e 0x17c41a6850d0bf2 0x211c46683010bfa)) (q (w 0x6242fc80fd02ea 0x2a72031c18b030a 0x230a031c06312d6 0x17c42fc826594ca) (w 0x5c40318c570a1a 0x8c4133437782ae 0x15e02b823f13da 0x1dd2118c9b9061d))))) (q (q (q (q (w 0x80c1188895025e 0x62454e898900ae 0xb3c3a84057905a 0x17f41bb881300ae) (w 0x6142f885f90186 0x211c0ab81710316 0x2a7202bc18b0bf2 0x15e0b8805700f2)) (q (w 0x167c1cf891f0bd1 0x15c07e846b08da 0x5c4001815700c6 0x2a2a02bc5f116de) (w 0x5fc02b406392ea 0x30e5e280ae80af 0x13e429f8a6d1405 0x2dbc23384430b4e))) (q (q (w 0x520abc9070be2 0x13e45368a03159a 0x17e4235842f0886 0x5c648385f116de) (w 0x2341bbcbcf0b15 0x9400089cd00fa 0x17f402b815702e2 0x17c44838a3f0186)) (q (w 0x1f2046c50d0bf2 0x94412d81a1195a 0x17b41b38001139a 0x297c536859f0b16) (w 0x109c532855309f2 0x241c51f80c3011a 0x2dbc02b85fd0bf2 0x1dda046c50d0be2)))) (q (q (q (w 0x33b430b86491782 0x246c2eb88d30f36 0x24ac2d78a7f0c32 0x10bc29a846b018e) (w 0x2bc00481b1073e 0x2dbc2fc84c3139a 0x2342fe80570be2 0x7c40dd41578002)) (q (w 0xa4c10d85250d46 0x183421d842315c2 0x6b4469817186b6 0x1a0c186830f014a) (w 0x191c33c870500c6 0x30c430b8c4d0c92 0x17f441685911312 0x11b20ddc5f10bf2))) (q (q (w 0x1f4149c021003a 0x1940dd8847033e 0x130c22a882d02ae 0x55e02b85fd0bf2) (w 0x30c1edc9cd0001 0xf9e469898913a6 0x19e4187832d0ee9 0x108e30b8ced0c92)) (q (w 0x11ac11f80c70406 0x6c42f7842f06ce 0x17e44e680090186 0x17e43cd80010bfa) (w 0x17c41f3884911b2 0x5c2061c5fd0bf2 0x18c18681ab014a 0x1c1433c8989061e)))))) (q (q (q (q (q (w 0x29632486470d06 0x5c63cd8617189a 0x1f40cf884911a6 0x115406180650526) (w 0x20b42fc85f10b22 0x17e4261808d02ae 0x23ea046c5fd00ae 0x1a0c1878ae10406)) (q (w 0x30e32486470cf2 0x429786b10f6d 0x185c2fe81530186 0x54e2f889891862) (w 0x55e10186cb09f1 0x2c045a682310886 0x30c430b81530336 0x2c2fe85f11312))) (q (q (w 0x8a412c821482a7 0x13e453686cb0b16 0x14340ce8b4d0886 0x54c46942298016) (w 0x17e42f88229108e 0x1a0c4e341538bfa 0x313432486470e0a 0x8a62f889891862)) (q (w 0x11b412c8bc51765 0x6740cf81010102 0x234a040c00b0006 0x19404088470452) (w 0x241c51f84c302a6 0x20628685f90be2 0x167c23689330bd9 0x17c45328a5f073e)))) (q (q (q (w 0x20b20a9c9070bf2 0x2dbc2fc81530102 0x17f402b850d0be2 0x206046800b0006) (w 0x1a141ad806d0f6d 0x31c235841900c6 0x262430b80c319da 0xd6c20c8a988453)) (q (w 0x8a40cd8b01169a 0x17c422a89890376 0x8a62fc879b0c2e 0xc3c33e86b51515) (w 0xcb403687128463 0x18c3248c4d0462 0x110c27c86cb0406 0x6740cf8b4d0832))) (q (q (w 0x17c42618229108e 0x1e6c30b800b0bfa 0x10645a642298bf2 0x211c324819d00c6) (w 0x8a403281bb189a 0x130c22a879b0c2e 0x17c4469800b0bf2 0x277c11840638bf2)) (q (w 0x11ac2368419178a 0x30c6768001018e 0x30e4c4879b0c2e 0x106422181570461) (w 0x262406189d282af 0x17e403185f10986 0x6ee5d980008187 0x17b42f48bc506ce))))) (q (q (q (q (w 0x2d34080859f08da 0x8a60058003033a 0x21240b880650185 0x164426184550452) (w 0x234c03185f90be2 0x20441685f90be2 0x15c2fe85f9011a 0x16ac36482c280c7)) (q (w 0x52040c46b08da 0x24161408d81fe 0x2342358ba90b56 0x23637685f908aa) (w 0x16a42ab88770341 0x108c101800103ca 0x20406380f11862 0x682061c08d0bf2))) (q (q (w 0x11b412f870f01e2 0x297c1cf800d0b3e 0x109c53280c90aa6 0x17c44838a3f0006) (w 0x234a114c50d0bf2 0x241c51f82290186 0x14342f88b6f0bf2 0x30e02b8063011a)) (q (w 0x33b4063815708d5 0x26240b88065014a 0x17c42c884c308aa 0x17e43cd86170bfa) (w 0x1c3c2d087be814b 0x294424803300d2 0x30c469808d0be2 0x18c2f880570bf2)))) (q (q (q (w 0x15e2fe85f9105a 0x230a031cae1108d 0x143448384e5155a 0x233402b85f90be2) (w 0x4dc25d40578bf2 0x2964758a2100d3 0x23443a883271541 0x17e4061c8a3108e)) (q (w 0x11b4149839e82af 0x55a0b8c0fd1226 0x17e4261890704ca 0x15c27a817d02f2) (w 0x2d442ce42298be2 0x13d40bd82290463 0x2462114c5f100ae 0xc9c34187031552))) (q (q (w 0x17e411488d284cb 0xbc404042298be2 0x992040c0f119d6 0x4dc16886b10c8e) (w 0x204442388d10e4e 0xf6a132c8950f36 0x54c00180090526 0x29942a88bad085e)) (q (w 0x241c51f808104ca 0x17c42fe85f90986 0x99602b8229034a 0x19443cd89d70e4d) (w 0x22544518ccb0d8e 0x13c438085ec86cf 0x29945d684430b3e 0x17c44838a3f00ae))))))) (q (q (q (q (q (q (w 0x9940c783670bf2 0x8c411484f50986 0x8c62fc85f100ae 0x2040c08102ad) (w 0x99643e815784a2 0x17e42f8823111a5 0x86404e80008463 0x54c12f80030526)) (q (w 0x15445d6842f0886 0x130c0c680c314ca 0x8a411884f50bfa 0x17c44838a3f00ae) (w 0x264451409d8bf2 0x11ac0638c31112a 0xfec1ef84f10886 0x17c411485f9013a))) (q (q (w 0x96c000409d80ae 0x34221825e82a7 0x29942a980c9175a 0x28fc261808d0102) (w 0x2742fc85f1120e 0x30a040c0570462 0x11ac52f80f114f6 0x103c2788443089e)) (q (w 0x130c04e808107be 0x8c402b85f90be2 0x17e4118819311a6 0x28542f8805709ea) (w 0x15e2fe85f9105a 0x23443a883e512d1 0x14242498495140a 0x17e445188b1108e)))) (q (q (q (w 0x2b82040c05708e2 0x2852046c2450d1a 0x1e9c4d340818102 0x20402b8509013b) (w 0x17e446685f91146 0x1b1c34680628103 0x234c23884c30a02 0xf7c2fc89a7048a)) (q (w 0x15c22484fb09e2 0x17e446685f10102 0x13c41ef809c80c7 0x23342f884fb0892) (w 0x18c02b80810bf2 0x15e2fe85f9105a 0x15a031c2d50cd1 0x239202bc5f910ce))) (q (q (w 0x1bfa040cb97019a 0x2b42bd409d87be 0x30e1788c0a815b 0xd7a114c90f1091) (w 0x2bf43ba42319602 0xd9e093848c84bf 0xc21edc1c319c5 0x77c29f403183be)) (q (w 0x63c18143df8736 0xf9e10681b287cb 0x1b62090c4430241 0xf1c0bb440f8cba) (w 0x108e0fe8638878f 0x2e1a03ac075057d 0x48602b8a5f0242 0x109e3eb89c30dbd))))) (q (q (q (q (w 0x113e27284e915a5 0x11461fa83ed11fd 0x12ee0b583f10a05 0x1adc49f86510d7a) (w 0x6ca228c451097a 0x13a61618b6101ee 0xb0c16282691379 0x2bda278c1dd1412)) (q (w 0x2e0463785470aee 0x13e600e8c2289eb 0x2bd2090c9fd0241 0xbd43d245098aa6) (w 0xbe457c85088a1b 0x14261a181c50aa6 0x14be52d893b0f09 0x2fea29ac17f0ec9))) (q (q (w 0x1d42d7455784f2 0x15ee4aa845c80eb 0x16763b9832d1055 0x2bf22cfc01f03d1) (w 0xbd459545a19286 0x10fc11f42f985f2 0x23ac61c443f847a 0xa8460a45a782d2)) (q (w 0x113a2d5ca7b194a 0xa8417f444f89c2 0x18044fa8b7285ff 0x102465f45d78a8e) (w 0x24444718adc8c33 0xb945d385ec8c73 0x1a8e28e853e8cbb 0x2672364c277184d)))) (q (q (q (w 0x154433346cb81ee 0x140a333c5ef0bda 0x5aa36cc3fd098e 0x7f421046ed824a) (w 0x1c0612d872a8dff 0x1c4e1728ba718dd 0x1e96001800b0205 0x28e21c80a30d21)) (q (w 0x28d221cc5cb14f5 0x236a2e5ca930466 0x15cc5c04691881a 0x1efe03c82de8f6f) (w 0x27b243bc00b17d5 0xee401a487d841e 0xee607f87b2806b 0x307c2d989591421))) (q (q (w 0x20fc268853491f7 0x77429f45358992 0x243e5b6817691ff 0x1eca48cc5b31421) (w 0x248fc0fb01ea 0x494527493384aa 0x1aac555493b84de 0x256651084be92ab)) (q (w 0x25a62a3849d14f5 0x1e006800717e9 0x151c55c499d973a 0x1cfc06987fe9373) (w 0x89410f830e9377 0x270e58089fa937b 0x214a4e3c26f12e5 0x2ae453c485391ce)))))) (q (q (q (q (q (w 0x14724ebc54713a3 0x154c4bc8a751366 0x4dc4ac89109367 0x33b42d3882293bf) (w 0x27d626587908b4f 0x1f24fdc20b188d 0x280e4d081d51766 0x1aa508c54b0b19)) (q (w 0xbd465e406b853a 0x2856010839c85eb 0xbfe2f482ff0bdd 0x167e11f859f0479) (w 0x12f2510c0b50509 0x7cc55e4a5b8996 0x14ec1d58a1483e7 0x152c0eb8a110482))) (q (q (w 0x220c30087208a77 0x9142a088f48e43 0x2c9247ac58b0b0a 0xbcc4b84a1593ba) (w 0xcfc19e8b2a85e7 0x11cc23b869894cb 0x14144b08a9e88e7 0xc9426e447788f6)) (q (w 0x1a660978a5a89bb 0x482370c5b30dc1 0x99a52dca670926 0x299e5d9824300e6) (w 0x29c2472c8e506b5 0xc9c56f4a6d883a 0x234c268877494e3 0x20cc168881a94f3)))) (q (q (q (w 0x225c09b882e94ff 0x59e0b383669517 0x123a1b3c9450fdd 0x254461f47ef84aa) (w 0x2b7254cc0d308b6 0x329254ecc3f129a 0xb443aa88db0942 0x21bc45c82c5059e)) (q (w 0x2aa606e845c953f 0x3a255ec1dd1029 0xb3c57740e985a2 0xbb41718cc6959b) (w 0x269e47089a695bf 0x2bb62498c710205 0xf0c1c483b70ba9 0xf0e13a827f186a))) (q (q (w 0x8f42eac2510105 0x32aa577c27504e2 0x9f40da82b91322 0x418c824295eb) (w 0x2bd415a8be30572 0x41068aee95eb 0xae457a82b5134a 0x2b542508102856b)) (q (w 0x261e4c384588573 0x342a57accf11149 0x111421a42b5856a 0x17b24bfc97f0bda) (w 0x2e343c94aed95da 0x2be664b88a495ef 0x2bee17785531869 0x2bec1608c2b12f5))))) (q (q (q (q (w 0x9d413f808305de 0x14e44564275856a 0x25ee12c8bda84ff 0x19464b893902d9) (w 0x1aa444b4afb942e 0x2c3e09b84509603 0x2282589c5871199 0x216e42d825910f6)) (q (w 0x108e0fb84231769 0x21ee0e58c690b95 0x32e2596c06d0e31 0x1d40644b4f85ca) (w 0x1d617282790b92 0x116a064c9b910d5 0x303a435c47b01a6 0xb0415f85b903aa))) (q (q (w 0x1e3e5d5878e96c7 0x30821b3c3671491 0x31c1b34a498316 0xbac5c982c104d2) (w 0x2e4c1db857c96cb 0xbd613c8c7b05ea 0x33840fa8c2d0785 0x12920fac2eb0ebe)) (q (w 0x29244bf8103075e 0x173c11b8603184a 0xcd45e882f50b9a 0x2f940ed81dd1826) (w 0x62c15a82bd03aa 0x26940ce85b916c6 0xad416041d585d6 0xbd61758b93056b)))) (q (q (q (w 0xaf21d7c2550a75 0x154c2c642b5856a 0x12962958cfe8787 0x31fa085c38d0215) (w 0x14410453b8716 0x16e600788768afb 0x21ea2e7c2090f7d 0x239c05747bf9372)) (q (w 0x20864dc8968815f 0x269a2ebc5f70bad 0x2a043c7487797b6 0x21ee4838a3e8f1f) (w 0x2eb2483c8e714bd 0x137c26d496991ce 0x101e0ed840689b7 0x319a05dc3290175))) (q (q (w 0x73c00343299572 0x73e1bc8666800f 0x28a0f9c52103e5 0x239c09040a386e2) (w 0x161c29885668243 0x15cc16f804f16f6 0x137e128820b047a 0x175a08dc5d90235)) (q (w 0xb2405d45d79372 0xb260e484f48177 0x153227ac2e50cb5 0x94c501454d9372) (w 0x196e2a384b484a7 0x1e12333c4791685 0x91463b497f93c6 0x278e16a8b42934f)))))))) (q (q (q (q (q (q (q (w 0x33a22d1c5a308cd 0xbac2114a038c2e 0x1d2a211c1c50066 0xcc175854f0b8a) (w 0x2fec60882bc8a9f 0xcc17585d91582 0x108e2a784228b8b 0x13d413c89e90d45)) (q (w 0xb045c981c515ce 0x227ac03305d6 0x1e745b2874b83ba 0xcc3bb882f11b2) (w 0x28fe46281970316 0x13e429f85651399 0x28fc3a582b494bf 0x1712540c03305d6))) (q (q (w 0xcc1a7875f066a 0xcc0ea81f4869f 0x2a0a0eaca81147e 0x2a040ea83350bfa) (w 0xcc1758a3f056a 0x13d20fac5f703ab 0x2ec40ee85c50be6 0xbac0fa84230002)) (q (w 0x7d646281d50066 0xcec1a3854f0b89 0x23140fa875f1792 0x75601982eb03aa) (w 0x24ac5f1802514bd 0x30a450482f51322 0x231401982eb03ba 0x2bec3ce41f58fea)))) (q (q (q (w 0x11c1f584c3114a 0x158c50e8a170572 0x27a429f851d0ab6 0x2ca42ab84150cba) (w 0x344c444824d04ae 0x2e4c16080c70fea 0xcc17585d91582 0x2c007800303aa)) (q (w 0x1fd20eac8c503ea 0x75646281d503ba 0x2b0412c8c1b12e1 0xbac15a81d50bb2) (w 0xae600081f58066 0xf6217acc950cb5 0x162c2b383c50816 0x15442b9820b09be))) (q (q (w 0x17fc1a18c350b8a 0x344c2fc851b0a12 0xbac00081d504b2 0xa045ab433b8066) (w 0x21e2c1b10d26 0xcc17581d510b6 0x72419d88c287d7 0xbac00082591a26)) (q (w 0x1aea20ac1d50066 0x1daa211c7db164a 0x108c613888b164a 0x1e3c0b686470d7a) (w 0xfac0ea80010686 0xafc0638be300ca 0x183a211c03305d6 0x237226fc9870d4e))))) (q (q (q (q (w 0x137c3d187591a0a 0x1bdc2fc85ff1356 0x108c22a84ad071a 0x1cc047858b0ad2) (w 0x31c23881170346 0xa9415f85510e1e 0xd0c1a8815d00d6 0x9644b8831f1a26)) (q (w 0xcc17582b90002 0x108e032841503aa 0x64c1a082530b89 0x44b88be30846) (w 0x105401982eb03aa 0x2b5420580948847 0x25600787a50092 0x1b1c32885a71329))) (q (q (w 0x8642ff89ab0a02 0x45c01a81a3012a 0xafc38780c708e2 0x5741a0806b054a) (w 0x8fc4d081db188e 0x2b0420a84230482 0x9644b883430bb2 0xbac0ea82b90002)) (q (w 0x162a01ac3eb0066 0xe345a8828f0dee 0x154438780fd095a 0x57403582a5057e) (w 0x2b0411f89eb188e 0x60c0c389710bb2 0x96401a817d13aa 0xbac1a182b90002)))) (q (q (q (w 0xf1204ac1d50066 0xf642098383013a 0xcec11a858b0d5e 0xafc160815d0b8a) (w 0x2f8c0ba817300f2 0x61c0be89d5012a 0x412c8971006a 0x7541a182eb0572)) (q (w 0x171c38740358066 0x8d42c5850f137e 0x2b040ae82870b8a 0x7d44b880350bb2) (w 0xcc17581d504b2 0x29f420481ce812b 0xafc524810314b6 0x1f4007800b012a))) (q (q (w 0x14ec689818b04a6 0x17645608259033e 0x2f8c01a819d03aa 0x75204ac03305d6) (w 0x25416f41038f4e 0x40c3af822b03aa 0x302413a41178066 0xd0c17585d91582)) (q (w 0x20bac03303aa 0x65c0ba8351022e 0x40c3af83430532 0x5d601981d5006a) (w 0x16320fac9b905e9 0xd40ea8b9b0a1e 0x862115c0330206 0x2bb4287800b051e)))))) (q (q (q (q (q (w 0x254152823f0e1e 0x154c0f3834f0b8a 0xd40c581d50456 0xaf401181030ebe) (w 0xcc1758175057e 0x70c08b8a688047 0x1d7c0ba81f50046 0xbac0ea83430206)) (q (w 0x13243a340238066 0x1414281847b19aa 0x49c228403388aa 0x27741b140358996) (w 0x1d1c0668806812b 0x17e02f81628207 0x45e39e82dd1065 0x5d63f581ff091d))) (q (q (w 0x5620eac1f714dd 0x2c03e41598096 0x25fc3d041e7800a 0x94e53f87fc8457) (w 0x204c42482d111ad 0xa3e1d5841284eb 0x2da14cc2d115b9 0xccc41a42b981ce)) (q (w 0x58a175c9890ec6 0x1752023c04702b2 0xc9c585415984aa 0xcee134895e85eb) (w 0x1644289851b0b36 0xd462f988d8869f 0x2bc21e2cc1911b9 0x1c821f5c44911c2)))) (q (q (q (w 0xf0a146c28d0046 0x84453343c384aa 0x14142008c628817 0x86c24844018a02) (w 0x1056186830b0086 0x108e39982dd0f41 0xb1415f8c0b01fa 0x123e1ea84d88893)) (q (w 0x21ea256c1df0485 0x12a226cc5850c26 0x109a26fc54707d6 0x10743c044f584de) (w 0x14ee1788c708a13 0x211c40889db11a1 0x154616888108a9f 0x154e0938a630ec5))) (q (q (w 0x13ac3b8876909cd 0x185c2a988228aaf 0x158e55381688aa7 0x22b9c20f0001) (w 0x1ad417445c592be 0x9861308a108b8f 0x19e461f8a8d13dd 0x175632586710c92)) (q (w 0x184e3a382cf1079 0x1d8230bcca7100d 0x14fa24fc49f0fe2 0xfbc282465b97da) (w 0x1af4325895308b6 0x61c5e646a78c8e 0x1e9c51a470f82fa 0x1da62c88ad68ebf))))) (q (q (q (q (w 0x1dae5c083e11469 0x1dc64048a4f0f25 0x12fa3c0c5b31565 0x11e422b478f826e) (w 0xb0c1008c0e90b7 0x23aa160c5290582 0x222656e887b91c6 0x287a405c0051015)) (q (w 0x222e3ac87a30426 0x2822470cb1b152d 0xfb425c498781e2 0x8045f749898832) (w 0x1c3c47e49958a72 0x2686077880a8e1f 0x2b1a49ac93515b9 0x1f1c1c983ab0b46))) (q (q (w 0x29ec4bc839306fa 0x2f6c3b58ad50f96 0x2c821bec5471372 0xb0a2d1cc11181a) (w 0x14012885f0632 0xb0e5f6865b168a 0x78232dccd71141 0x2d140108025121e)) (q (w 0x1c6a010c1dd11fe 0x6140c088251612 0xd961b28c068f8f 0x14da3e5c0c702ed) (w 0x23c2fe851d051e 0x70c10382df0b3e 0x161c2c68b3907c2 0x12c598428f8046)))) (q (q (q (w 0x60c00f807d03ce 0x81c19b823d05be 0x2caa00fc0230392 0x12e5ed836505e6) (w 0x12c19bcce51185 0x25200fc607003e 0x2563a8804b890e 0x23c44688b15119d)) (q (w 0x17f43038cd30d82 0x33941b28971058a 0x2f6c45188c30c0e 0x7c303828f0a82) (w 0x25c410382f8803f 0x2e842a383650b3e 0xa3c5ed8023003e 0x2c64453401f8c0e))) (q (q (w 0x265c24685fd0c96 0x1e4c40487491152 0x123404a88d0891b 0x15045ed802305f2) (w 0x7c0cc81870326 0x181c258828f058a 0xc142a3843e812b 0x6640118095040e)) (q (w 0x7e303828f003e 0x7c4b8833706c9 0x285200fcbdb0c0e 0x17cc3dd409585aa) (w 0xa3e2ff83c4840f 0x12f433083c10409 0x19dc49f8655061e 0x28c45df86830b7e))))))) (q (q (q (q (q (q (w 0x816097833305ba 0x151c453849d13a5 0x81446d88c7086e 0x1f442ff8899078a) (w 0x233c43788b9116e 0x2374425833302b6 0x81646a87551062 0xc1603d80790d2d)) (q (w 0x284a050c3570141 0x7a19bc2410dae 0x1ed43cf401f84b2 0x123630088ce887f) (w 0x1e7a258c2d5055d 0x257c0638cef02da 0x191c33b830b04d2 0x194101835b0d06))) (q (q (w 0x90411e8bb3058a 0x146c43781dd1a26 0x135c28146558fee 0x1b4395819b114e) (w 0x1bb4593875507e2 0x205433e862d0d86 0x90410181dd061e 0x49419687f7047e)) (q (w 0x1de43cf88dd118e 0x1c0446a46619062 0xd7434186470d62 0x914092832d0fee) (w 0x212c12c88d48d2f 0x23743fb86610d2e 0x198641887790f3e 0x87401f805b0cc9)))) (q (q (q (w 0x1b7234bc15f0c1e 0xf5c02e856d0c62 0x183c34b821d007e 0x190c467828f02be) (w 0x192433c830f0e0a 0x1bb446e832d024a 0x19843bc879f00ca 0x2fe4425403f9062)) (q (w 0x1a1435f835d0a06 0x236c550884a80bb 0xfec66d8a93030e 0x178412c8a8e843b) (w 0xb5455084871096 0x96c4a746318fee 0x236c5c08c6f14f6 0x140c36088f10c62))) (q (q (w 0x183c2d88569043a 0x229c26b87f70c1a 0x28d446d421d8ef2 0xfec66d848704b6) (w 0x1c2c3618503164a 0x231c0ee8815043a 0x135c3fb88d5066e 0x18c63aa8779114e)) (q (w 0x28c2050c2d10141 0x236c33b80a10d16 0x8fc4638203086e 0x91c12486bd0d86) (w 0x336c4a38503048a 0x60c0c0884b0e56 0x229c26b88d50c62 0x1de419687f7116e))))) (q (q (q (q (w 0x150c24483a88143 0x22c1fb805b156e 0x814124802d0112 0x28c4344863310da) (w 0x2374425875505ba 0x4a44c6808a805b 0x1642b5802b0256 0x183c0168247137a)) (q (w 0x16f433b87050c66 0x35c34186850d12 0x21b43e882dd1462 0x2374418832d116e) (w 0x2082016c84b0eaa 0x231c46a860d0b62 0x16645c805d0e0a 0x212c12382490409))) (q (q (w 0xb402c88da80b7 0x62c0c4872b00b6 0xcb401f88cf030a 0xa3c3bc88dd1062) (w 0x4bc44c402d919e 0x2adc28889bd13fa 0xb7448b85bd08e2 0x15a454989f311b6)) (q (w 0xffc14782f50c1a 0x1c1401683fb0806 0x1a1446388d50cee 0x1cac02d835d0d06) (w 0x62c0c487551096 0x21bc45c886d030a 0x20c4196803f119e 0x1d52016c77911ba)))) (q (q (q (w 0x8c0c18815043a 0x9cc20a405991aa 0x22dc2df873505a2 0x251c1ad8691048e) (w 0x1c1430680591096 0x1afc463868d0c5e 0x336c04b85030d8e 0x1dc18288d50e56)) (q (w 0xb445380a109ae 0x1fdc3bc832d007e 0x65c016c8dd1062 0x1663038309007f) (w 0x2a7c168876b11b5 0x23544638d13102a 0x19dc341835b058a 0x2c441938245061e))) (q (q (w 0x1663fb80591096 0x132402dc5ff1131 0x22e2f988ce80bb 0x20c2050c2f1057d) (w 0x96c46a42058c02 0x83c02c8830843b 0x257a02cc7f70406 0x3ac5044273852e)) (q (w 0x180456e8830851f 0xc162a38c72857f 0x336a1d4c1dd15c9 0x237210ec7f7043a) (w 0x2c0c02d43ff8be6 0x964425808b11ba 0x1fdc467821d11aa 0x8762468831048a)))))) (q (q (q (q (q (w 0x174281817b19b5 0x1a341ff88cf0d8e 0xafc1ff405d919e 0x5f442582cf00ba) (w 0xd8202ec8cf0eaa 0xc9c14b865514ee 0x82c67788dd12be 0x212c11e8bb30be6)) (q (w 0x21bc01181dd1a26 0x231c467821d0fee 0xafe2f9802c843b 0x205418488cf00ba) (w 0x1764678205043a 0x123402e8179057d 0x4dc02d405d919e 0x114409b820480b7))) (q (q (w 0x23742ff88990992 0x233c02e879f0be6 0x20544c3875480bb 0xb143fb82d105ba) (w 0x236c2498ca4840b 0x17445382c5040a 0x20841508ca4840b 0x3f421f421d8926)) (q (w 0xc263fb895f018e 0x298c1e2869709b9 0xc040c881850ef2 0x17445382970612) (w 0x1c1432186830c8e 0x2264102835f0d0a 0xc2646e884b064e 0x2f021ffc06d0c71)))) (q (q (q (w 0x1de41a683c5025e 0x5fc418889911ba 0x87418483ff0f3e 0x180446e88991062) (w 0x233c34285f30bfe 0xd84395820506be 0x954128825b1096 0x229c3fb88b904b2)) (q (w 0xc26122888700ba 0x7de0ff81f70a79 0x2e220ffc30911a9 0x15c446743098926) (w 0x22e4502850f0b16 0x17445381ff10de 0xffc3cf434d910e 0x2264425817f040a))) (q (q (w 0x17fc418803f005a 0x1cac04588dd0c02 0x221c1a685110822 0xfe467805d114e) (w 0x2b4c272848d0059 0x22e401f84db10ee 0x221c02e88a710de 0xb646a808b03fe)) (q (w 0x199201fc601057d 0x12f410f8045079a 0x2b84341893f05ea 0x226443d8ae0808b) (w 0x20c42f985ff11ba 0x33c0cb884b0c02 0x1d54016817f0f3e 0x174453803f0322))))) (q (q (q (q (w 0x20455e823c805b 0x1e7c0c8875500b2 0x17cc46e832702fe 0x20c43fb802d048a) (w 0xfc0cb884b0c02 0x1e7c02d805d114e 0x1804418803f02fe 0x28d2016c05d114e)) (q (w 0x233a01fc5470652 0x692016c8c7005a 0xa7c3d28047089e 0x210c41c82e3156a) (w 0x2cdc614895f03ba 0x2122023c0730046 0x11c59a805984a2 0x25d438285930eca))) (q (q (w 0x4dc0b786490cf2 0x17cc2ff884f107a 0x1ecc3c485f9005a 0x31c300881b166e) (w 0x8f40328c29168e 0x8c4af898303ba 0x1f412d8848808f 0x8f4023800b01e6)) (q (w 0x257c01181dd1306 0x13a42fc82c2808f 0x11c108883903ba 0xfdc0b640478046) (w 0x1bcc32886a508b6 0x213423f85e10dfa 0x1cfc41d85411886 0x2d2429e853f0f12)))) (q (q (q (w 0x3e400e80ef16c2 0xb140238003004a 0x8c4af8c29018e 0x13e2023c60103ba) (w 0x77442f87b30586 0x2d1a02dc0230c02 0x2ed41838a770aca 0x18040ee802304ee)) (q (w 0x16a02ec107008e 0x59402e885f0f4a 0x1764083860103ba 0xeac2c4884880b7) (w 0x2d1c2ae8981073a 0xc1c53b81d50402 0x28744958b1f052e 0x176402d878903c2))) (q (q (w 0x180402381dd1072 0x212202dc1070046 0x82c11e805d82b2 0x9dc5da82ef166a) (w 0x180402381dd1086 0x1ce011805b109a 0x1cc14387131091 0x11c0ee805b109a)) (q (w 0x17202dc0230c02 0x1f84023884304ee 0x19443da405d8046 0x144c2d985970dd6) (w 0x2d1438e884d109e 0x1e2412d87130be6 0x72406380eb0816 0x174143885f036a))))))))) (q (q (q (q (q (q (q (q (w 0x9a40ee88390dfe 0x1cfc4d0802d008e 0x8c3f0860100b6 0xa5c17689fa80bb) (w 0x1cfc02e8d13047a 0x11c0ee884300b6 0x11aa02dc0230fc2 0xa1c0568b8b016a)) (q (w 0x1760e48251176a 0x102c02785810acd 0x17404182770382 0x210c41c86b907be) (w 0x1bfc02381dd0046 0x13e4c186010bf2 0x213c0b685b318a5 0x102c38985f3109a))) (q (q (w 0x2f8c3c480c71256 0x9dc14b8b3f10be 0x77442188390106 0x17e4016804704d2) (w 0x16403280230c02 0x8c4c1804f0a26 0x13e30085f90dfe 0x330413b83b910bd)) (q (w 0x210c37f804f0422 0x11c30081dd0046 0x159453b404f8bf2 0x8f414b820b0106) (w 0x17e402d804f1a26 0x1f840ee8843008e 0x11e01188470046 0x8640df80e51415)))) (q (q (q (w 0x9e40ac404f8046 0x1cf202ccc291a26 0x1e9c39f405b8c02 0x180439e8ae100bb) (w 0x16cc2ed86fd0d1a 0x17e401685f30eb2 0x1504249875708e2 0x15c42c582450216)) (q (w 0x1d0c24589bf140a 0xb2039c7530e9a 0xc7c67340818bf6 0x1ce03987508117) (w 0x96465a8bc31671 0x62c39940ad8046 0x194451887b50e7e 0x10ac02b40e58d1a))) (q (q (w 0x42c26d8abe8217 0x42e28884670886 0x176122893d00b9 0x2cec39e416f8b1a) (w 0x1cec4e184f512e2 0x23c42ee82c51a26 0x15a430487090002 0x1504299805d0b16)) (q (w 0x12a43ab85b302de 0x1cc43a38057005a 0x42c1cc84e513fa 0x1d643a685110986) (w 0x15e3a180730e9e 0x13d439e86010ea1 0x42e3ac80230e76 0x2efc1628d131385))))) (q (q (q (q (w 0x13442d9810b0e7e 0x1d3c3ab802d00ba 0x30a202ec7390eb2 0x270c511810b84d2) (w 0x1cf409b83ff058a 0x1b43a880010c02 0x65c0bf873f0e66 0x1c443a7805d0e62)) (q (w 0x1763ac80570822 0x39465d832d00b5 0xffc02d40e589a2 0x65c0bf873f0e66) (w 0x104438880e50e62 0x31c3a8875900ae 0x16ac16285b1145a 0x1d3c02e8ca514f6))) (q (q (w 0x173c5a6405780e6 0xa8415b87f90b46 0x329453d8b2114ea 0x1d4202dc46b0a8e) (w 0x15e02b87470bfe 0x15e02b85f90ea1 0x1d4c02b85f30ea1 0x1761628d1280af)) (q (w 0x1ce19384e315b9 0x3162072c4351699 0x5be13786750c5e 0x25920d2c4c914e1) (w 0x1a8a0dfc4c5098e 0x34c40941d58bfe 0x243458041ff8ea6 0x1dd2100c8a503fe)))) (q (q (q (w 0x17f40164205832e 0x9de06680568417 0x3312143c5a508d5 0x8c0e481c307ca) (w 0x17540b442b78686 0xb8e2f8802c857f 0xe0417ac493120d 0xa5c1b4434d86f2)) (q (w 0xeae2fc802c86c3 0x234213bc27709e5 0x189c2e143b98c02 0x13d442643c581aa) (w 0xffe06e8b7687cb 0x3012201c3f50979 0x11c422440b883a 0x4dc193830c8857))) (q (q (w 0x122e2f988ca887f 0x7c413782c70829 0xfdc1f88a3683e3 0x33c23d86a702da) (w 0x12361288c00882b 0x137620289390f69 0xb2271cba30f41 0x1724016427984f2)) (q (w 0x13e62d7802c89e7 0x174228bc5170059 0x16442e945438b22 0x14762c8851c8ad7) (w 0xa122c4c5ad0059 0x164421a42858b22 0x10ce2c88432886b 0x1812217c42f0059)))))) (q (q (q (q (q (w 0x164414445a58b22 0xa06140802c8513 0x248a28dc5910a35 0x164450c45ad8b22) (w 0x16f654d802c8b5f 0x2b4a254c5910951 0x16440f045bf8b22 0xece2c883b283c3)) (q (w 0x2ba22e4c59110bd 0x16442dd45cf8b22 0x17462c88bec8b77 0x30da2e9c5911879) (w 0x16445ff45f18b22 0x10862c884208bf3 0x7ea1c3c591070d 0x164409c41fb8b22))) (q (q (w 0x17ee2c889208273 0xb22fec591159d 0x16442d546058fe6 0xb262c882c88b57) (w 0xb2318c5910dfd 0x164460a465598f6 0x19965a7802c8cc3 0xb2348c5911869)) (q (w 0x1d401646a38f7e 0x137e2c884de80eb 0x82376c5911015 0x16444d040218b22) (w 0x1c062c88a208dff 0xb0a1bec37d0059 0x2fa401642c38b22 0x113e2c8844e8e17)))) (q (q (q (w 0x392016c0590059 0x16440ea40598b22 0x756114882e81cb 0x30c078849b050d) (w 0x25c2061c2f10c9e 0x7d61a1825903ea 0x1448780270de1 0x3042013c07b01f6)) (q (w 0xa1e21a8391088e 0x234a1c8c1c31359 0x22aa21ac895003e 0x180c21a4447999a) (w 0x18042c8c18b086b 0x52388cd0b0bee 0x52c0a7872b8c02 0x9c395414f804e))) (q (q (w 0x58415180c48e57 0x11ac05b8119089a 0x124c56483b8816f 0x211c3a881a7059e) (w 0xb4456440c588e2 0x11c4062849b0772 0x2f1458940c5908e 0x8d411e80c5015e)) (q (w 0x1dc1548c45045e 0x82c0a780f502ee 0xc5c18f88d30e22 0x267a062c6010bee) (w 0xc240d3411985a2 0x31bc2f5864f0bda 0x31414e811911a2 0x5dc03b8a790eea))))) (q (q (q (q (w 0x1c444238603112a 0x2dc21485cf11a6 0x17dc0a780f5062a 0x82c300851d02ea) (w 0xcfc62240b7862e 0x14740ba80b7067a 0x230c18b820b0c02 0x281a05bc6010e56)) (q (w 0x163418e8413016a 0x2dcc54a823b123a 0x3d40bb80770026 0x180428e8ac7029e) (w 0x261445140c58416 0xd6c4c7817902fe 0x1bf437d868d0d86 0xee416885b30bba))) (q (q (w 0x234c388884700ee 0x233406285410a8e 0x17dc45880b71186 0xaa4301820b0c02) (w 0x53c39580f502ee 0x3165af87aa816f 0x36a0b0c6011021 0x31407a81610752)) (q (w 0x1d42013c027016e 0x3b406388470fca 0x914388860112da 0x83412181d11332) (w 0x1804408802700f2 0x316013814f0af2 0x1cfc28385b30755 0x13ba0a7c84d107e)))) (q (q (q (w 0xac29c802f007a 0x247412282390112 0x1cfc0a7854715aa 0x164c1fc876502f2) (w 0x1a7449f86e30e0a 0x1afc42486350c5e 0x140420286c70d7a 0x20e43d88841107e)) (q (w 0x1c7429a80651086 0x11bc1ca817700ee 0xeac137846b08e2 0x1d92015c0c51036) (w 0xac0bf849307ca 0x206c427846b0756 0x168436f402b818a 0x29ec22f8af2805f))) (q (q (w 0x187c2d88513109a 0x1b8c42485990b36 0x20fc20285030d7a 0x9bc017876502fe) (w 0x1c740158419085e 0x213c0bb80770a6a 0x20fa015c0c51036 0x21343618a2d06c6)) (q (w 0x1b7c27a84710cfa 0x2cc3b2826f08d6 0x20f4015813b0756 0x31440d884f0bfe) (w 0x24c01b402b923e 0x14f41db81f7023a 0xe6c28582410052 0xac3d98b3703be))))))) (q (q (q (q (q (q (w 0x2a146374029923e 0x213416287031092 0x1b7c27a89730cee 0x20f43b28535065a) (w 0x25ac0918151027a 0xae062881b04de 0x1b7c01bc5ff1079 0x31440d884f0eca)) (q (w 0x20f429a8b08807b 0x5fc38e883f0bfe 0x19e4427803d02f6 0xac4339866f0d86) (w 0x213c137802b018e 0x28740e880c51036 0xa642383ab0052 0x4f44b5402b908a))) (q (q (w 0x24e0c28056807b 0x94c08ec40d105d 0x1f1c363868d06b6 0x53e412883509ae) (w 0x10b4402888f03e1 0x126c23586050832 0x23440f883aa82c3 0xd6c16881611176)) (q (w 0x1af4346862f127e 0xb9c36341618d8e 0x5d64b38501048a 0xb3c129849b0e79) (w 0x1cf20fbc47114c2 0x25041678419155e 0x3140a7422f94c2 0x53c08e8cc8829f)))) (q (q (q (w 0x1d8c41181f7045e 0xac1758825106a 0x21ca015c9ab018a 0x4761bd80630192) (w 0x58c0318af30ef5 0x234c17188770a3a 0x283c1088049119a 0x118c08680b9023a)) (q (w 0x8fc0bb8b5b08e2 0x2bcc18082868093 0x3043ba40b988ce 0xc043088393054e) (w 0x2f1402d8587123a 0x2f6c52080b908ca 0xb8c14485bf0a3a 0x84410488cd11a6))) (q (q (w 0xc7c02488e7141e 0x8fc1ad8add0df2 0x554122863f0d06 0x1f2c15787e50ce6) (w 0xb3c08380c502ee 0x1260eb81d116b6 0x239c06384710239 0x1e40d8837512de)) (q (w 0x6c2024cb5b0092 0x16e5ad896f12d6 0x2a7441985b311e9 0x234c64985830b02) (w 0x28745d98539119a 0x4362d9867e8173 0xc1456e88330e7a 0x84445188cd11a6))))) (q (q (q (q (w 0x914175823f02fe 0x1a0c379835f06b6 0x2e40e882af02aa 0x25ac06380ed00f2) (w 0x8744ce40b9818a 0x24f4417882d1066 0x20d4411802b0ec6 0x1a0c0aa8ad91052)) (q (w 0x27b4122835b03a2 0x1442dc82eb0486 0x2e40918151027a 0xaa403c800f018a) (w 0x4762f9882c8173 0xd7c341815515b2 0x20b40248750829f 0x25ac10880ed0bea))) (q (q (w 0x53c12285b9047e 0xaa403c800b018a 0x30fa024c1d10172 0x20b405cc68302aa) (w 0x1444b580c706be 0x28745d98243048a 0x12603c80c50092 0x4f42dc82eb12b9)) (q (w 0x270c6528752827b 0xb1415480ed08c6 0x8cc2b388cc829f 0xd543a9818104ce) (w 0x17cc49688d083ef 0xac641813c8413 0x16a40d3820905d6 0x14c02885b903ee)))) (q (q (q (w 0xf4049812302a2 0xb44167814f02ee 0x12429b87eb058a 0x314154835500f2) (w 0xac2a387528057 0xf7c16789c30e6e 0x3f41aa80ed01ea 0x17cc54e87da8057)) (q (w 0xac02487af002a 0xd5407a80c707be 0x144643402b818a 0x14e0ee82c28093) (w 0x9645d984311671 0x10ca049c0030046 0x118437b84c1071a 0x2c116855f0bea))) (q (q (w 0x157c461413d80a2 0x15e40158810829f 0xf120a8c51d12d6 0xac448a828b01b2) (w 0x15bc36b81d11482 0x18b433886e70d62 0x2334188867d0cf6 0x53c101852b04de)) (q (w 0x2c43387c910ca 0x854303804d0072 0x157c2fb882d045a 0x160432e83ba8073) (w 0x9042e48463094a 0x77435c88ff0bf6 0x854026800b0a3a 0x2042026c55f045a)))))) (q (q (q (q (q (w 0x1e6c09b804d0072 0x854028814f02a2 0x157c2fb882d045a 0x20b409b803882a3) (w 0x53c0a880531022 0x157c11685f7042a 0x44c08a82a68073 0xe43cd896b020a)) (q (w 0x14c5a282891482 0x53c28e852b02a2 0x144005800310ce 0x17dc10a86110c2a) (w 0x140a01cc55f045a 0x132c2028311120a 0x1dd44518727025e 0x22540be818b030e))) (q (q (w 0x2ecc1628a528227 0x19ec12c89710ce2 0x1e6c09b8311119a 0x211c408826f0226) (w 0x8544168039008e 0x8b410185f70c2a 0xe62af8895029e 0x157c01c85e30b49)) (q (w 0x77427480528073 0x5460cf801e8227 0x263c0fbc0bf02c5 0x54442382d1136e) (w 0x6cc5a2802700fa 0x12945b882410b66 0x15042a5858111a2 0x14742b485391642)))) (q (q (q (w 0x118418b831b112a 0x1bdc1f488d30ab2 0xc6408988110bee 0xe411682170432) (w 0x9e2af814f10ce 0xb440a8c971108d 0x1c2447885dd058a 0x16cc0fb8a790c12)) (q (w 0x2ce425288d10a82 0x75c0ef81b1060a 0x44c4088027046e 0x1bdc2ac88d307d2) (w 0xc6c18b831908c2 0xe410c82170bee 0x53c1168569112a 0x300a013c55f10ce))) (q (q (w 0x18bc56c830b058a 0x234430f86eb0cea 0x9645d9830503a2 0xe613788d30406) (w 0x23443a8849b0b55 0x1b9c341861f172e 0xc9c185867b0cee 0x20441378039108e)) (q (w 0x4f4260804d0832 0x11842ac88d300a2 0x17d410c8215105a 0x157c10180270c06) (w 0x9e0a78055045a 0xe659082370609 0x1365e785810a71 0x2d1202ac0c102c5))))) (q (q (q (q (w 0x26c430740c18476 0x12442382eb14f2 0x129414e8461053e 0x86410a82e316fe) (w 0x157c013820b045a 0x2c143ba41138ad2 0x106412f893f0e06 0x29e45d9853109f2)) (q (w 0x24c12c82f3015a 0x15642b4882d0226 0xa5c37b838d1236 0xb8c230829f0092) (w 0x2dfc252829d0432 0x82c2af822d042a 0x157c17188d3004e 0x2042af8895004e))) (q (q (w 0x9e420b4049804e 0x79401684a5049e 0x82c10a82190a56 0x8b42af82e30ab2) (w 0x2042af88948227 0xc9c0a8413d804e 0x228c264860f063e 0x234c2f084710a22)) (q (w 0x8542b48541105a 0xf84105855908c2 0x157c11682e30dee 0x1bcc09e80270092) (w 0x316c416414f8e06 0x2ce4122825902a3 0x82c10a8683029e 0x8b42af82e30ab2)))) (q (q (q (w 0x5fc619414f804e 0x132453c81371146 0x211c1938903061e 0x80c2b4824504b2) (w 0x20b41168559042a 0x9c17188d30416 0xbcc42341e58abe 0xc3c3a8831f064e)) (q (w 0x25ac3cd8137019a 0x74452082af018e 0x20b446981e51766 0x53c0aa86771022) (w 0x156410a82030a56 0x864028800b001e 0x82c171822d0abe 0x4f401380490226))) (q (q (w 0x97a007c55f1186 0x29e420c860f0292 0x20b4469834109f2 0x2aec5d984a50a62) (w 0x964130858d0506 0x211c4b8831f0126 0x8542b4881105a2 0xe3410c800b0ab2)) (q (w 0x157c11686f707c2 0xb14089820b05c6 0x20444a8027001e 0x157c468855f004e) (w 0x199428c8074801f 0x1a0c33b81e48093 0x310412282c502a2 0xe42a3830518de)))))))) (q (q (q (q (q (q (w 0x8541e184a509e6 0x156400786f707c2 0x9c10582e3045a 0x22542af88c30abe) (w 0x3e2af80270102 0x9da013c9611555 0x29b450f4051833a 0x1dac12c8a2a80eb)) (q (w 0x123c30540938686 0x2042089c5b30fda 0x79c080413d8be6 0xb1456e88188203) (w 0x43a0a4cca50872 0x43e3ff81490c6e 0x2444063862b100d 0x43c34186470f6a))) (q (q (w 0x18040cb8b830ffa 0x2044407801b089e 0x1e140ca8b2d0e32 0x200c409819102fe) (w 0x43c3834149901a 0x203c00d81971706 0x200c40981911022 0x2e5447c410f901a)) (q (w 0x13ac27084a9100e 0x1ed43238683021e 0x1cec0a487210a5e 0x203c00d880d0322) (w 0x204c0ca8b2d0e32 0x182a087c17f0f0a 0x20420a4c6850e0a 0x546087814f8756)))) (q (q (q (w 0x79644a84cb0ee9 0x2104c0131369 0x136430d421598ba 0x2e441a583b70762) (w 0x85e0e485ad0aee 0x211a10cc5570c35 0x944628421d8be6 0x8b646181c31702)) (q (w 0xb8c15485f30a3a 0x2804334422f8aee 0x186c27582090956 0xe141c1887313ca) (w 0x16b41c0837906ea 0x72c0e48471042e 0xadc2f9851d0aee 0x2b12104c22f0696))) (q (q (w 0x315427642178cd6 0x17cc28e82170396 0xac3cd42338aee 0x19cc31688eb0002) (w 0x147442382d1187e 0x11ac44a882d018e 0x209417088fc846b 0x1cf447a819107f6)) (q (w 0x176a127c81b04a6 0x1b0c23c85051596 0x97e37186f30dd2 0x9863c981790e91) (w 0x97c130817f0f35 0x2acc375865111da 0x17dc1548509049e 0x8bc2d885f3056e))))) (q (q (q (q (w 0x15dc1a582330c36 0x17cc2fa889508aa 0x93c11a8720849f 0x17cc2fb85f50552) (w 0x15ac2228209056e 0x8cc30d822f0392 0x17cc46885770696 0x2d2c0004209845e)) (q (w 0x826171822f0412 0x15ac1c9809d0c35 0x15dc35781cb0392 0x20cc49d877a813b) (w 0x2cbc3c8422f8f42 0xc4c3b88a4f08f2 0x1e1a119c2a904de 0x208c4128d1909ee))) (q (q (w 0x8d615487210ec6 0x1dc452789f50eb5 0x8d413783130466 0x8be1548721045e) (w 0x11ac30d84430139 0x45411785f908d2 0xc0c0ce811f0306 0x17dc1718cc5058a)) (q (w 0xaa41a1834704ba 0x17d42bb81c30392 0x1784468409d8412 0x320c37c422f8dfa) (w 0x1be41928c828467 0x1dd4423882d025e 0x17d44e48235912a 0xb8c2fb809d0412)))) (q (q (q (w 0xb8c28e822d0be6 0x27615485770be6 0x1772104c12f1135 0x93e168822d94b2) (w 0xaaa104c2090ef5 0x20e9c2ad03a6 0x1804423425d80ee 0x9862f988a284bf)) (q (w 0x18a2133ca1d0001 0xb1456e42798ca2 0xa1e12d876a8507 0xa261c5852913a1) (w 0x1c6c39e85b316b9 0x20cc41a8763104a 0x1af45268aaa8547 0xade359893f12a6))) (q (q (w 0xfb41f9802709f9 0x9e20e82b70972 0x1eaa15bc51d0651 0x1472173c1c113ca) (w 0x2c743bb43099216 0x149c1444313905e 0xd063f388a28513 0x168a1a3c07b0959)) (q (w 0x9446528a7b0542 0x10743ef425184aa 0xde64d982fe8697 0x31121c0c7bb1151) (w 0x5212ac8cd04aa 0x9ec00a414b8296 0x31141d788cc8707 0xe6e1c68542870b)))))) (q (q (q (q (w 0x342a1d4c14b02ed 0x278446643af84b2 0x17dc1d789e10b22 0x574060831c875f) (w 0x180428e83db1656 0x9645ed807b02e6 0x301c6178ce48183 0x30612c8bdb0182)) (q (w 0x3046588c2f1199 0x3062fb83af066a 0xc7219ac6010a39 0x8e4608817306c2) (w 0xa245a281d70476 0xebc060807b066a 0x1ec19a8b448183 0xebe2d989c082e7))) (q (q (w 0x18040a583830639 0xe0e11d807900f6 0xa741528c6f1199 0x23c42a885dc853b) (w 0x150453c87ed0e12 0x234c44a8cb50b66 0xee418f8847119a 0x29943018601053a)) (q (w 0x8e41448c110706 0x17dc0b981d703ba 0x2cf417341738182 0xc5c11f42399386) (w 0xa7630188948513 0x1a1438287ed14f2 0x180446888d306ba 0xcf4144824504be)))) (q (q (q (w 0x23843a6425f863e 0x2cd42dd8bf7000e 0x75c12a82408513 0x5e414482a590fa) (w 0xc7c12f835302fe 0xa943008c4484bf 0xa7620e829c8513 0x91459c42a58b2a)) (q (w 0x1c342a0868d06b2 0x2334468860b136e 0x6141a042e791a6 0x16cc48c85df0ea2) (w 0x103c2b6435391a2 0xd6415282230a2a 0x1bf4379868d0dc6 0x23442d983d506a6))) (q (w 0x88c23e81f2854b 0x23c41ac85df0bba 0x1fb438687090d1a 0x1f244e482e7054a) (w 0x234c42385b31022 0x1c84144828b11a2 0x2898c02 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(3,8412526041763293757582),(4,118761685573767),(6,1026919682631073931),(7,1941675),(8,1026919682631073939),(10,128652659474566),(13,14564114486),(15,596757829361011390874142089307),(16,69823804974937088873193587),(17,1581239),(19,37783175050993862403883095),(20,623991603198879142425498484791),(21,4685796232327512740683547532599351),(22,72846304054465343981478002),(23,37782326473739374294351901),(24,1040428282691068039),(25,106394770266968805148909648),(26,53332421107741),(27,129205501902912),(28,623997044324487282064853688491),(29,2535548817783202240660741470543901),(30,788217356501565579),(31,9187564043226314358960),(34,309512818472796393025531371546),(35,15503646784),(36,75264524655616365983866994),(37,37783396443450693088903193),(38,596758736424482141547269578918),(39,41210814433556603670356409465697288326),(40,1013416022721683479),(41,8523359632991129526387),(42,66498779238556251163148428),(43,123709487775768),(44,4422100148680620480214831994126451),(45,64986219916900675764797586),(46,1040432131049119801),(47,66497856833785376934101137),(49,571996609764109550677863374870),(52,12765561280206010277919),(53,136904768463029),(57,940931153109909574209830920251),(58,36574249204354882658844697),(64,1794162),(65,1026919683100868776),(67,37782510941183410327478320),(69,1139540462861721661),(70,1950155953819623483),(73,616566985978867840576105488566),(74,309521583664748076134960439321),(76,37782510941179011878084630),(78,139104395567159),(80,1121496924475826326),(81,2028471242300489109506482273075206),(82,3394610782212584628246),(86,623996742093032378955101233304),(87,972895730300936330),(91,7932942221043364347959),(92,11843327641718031310870),(93,126034796605192810220724249),(94,3579078226248215027729),(96,571992982802480551465258836083),(97,1121514517198987417),(98,118210050777247),(100,16711999683),(101,37783211917445566571151389),(107,4612208486566060326968),(109,1884347),(112,118477903405421912725274630),(114,1040451923734741107),(116,48060446713487482973331513),(128,55011954648223085820502150),(129,8043600154838469697559),(130,963870386017198219),(133,1040432681274695731),(134,113643639274792353150722073),(135,1013409982253522998),(137,4237311749011185027091816076414821594164592668),(139,9150422813657874776121),(140,37783396492987538466070557),(141,1035928528602734689),(142,16980066362),(144,69521647356570215791648968),(156,76473265944722270825103475),(158,16980033590),(163,309521584070576447957808668701),(164,1445724207648178236),(165,8633918487047965851782),(166,8080642278820653785222),(167,12214747190),(168,123707273224246),(169,16174686353),(170,3383607),(171,16174686381),(172,8892357563211104788655),(174,1085473625216540847),(176,32246777420166897564718185228442777482318039097373),(179,37782289539703984942719001),(183,1072109273214080734491128037431),(184,69521204589664903401562266),(185,571992982581065577735075782771),(186,3549773284930045095105665733976090),(210,309514329630111447007919161370),(216,873790146729820294),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(221,11812520075),(222,614076899472173896322188918918),(223,117269494288334069109948482),(224,873797843311214726),(231,75264524628593670587252920),(233,11438305414780385902632),(234,1080969476168712253),(236,1040455771018895529),(240,8523233532200489115763),(241,8523413684433464967302),(242,1053962170041901149),(243,86871284777103),(244,1035927981128999046),(248,6368961371981203987926392372650033),(249,3874140543242767532066),(250,9187564043224099520687),(251,66497856869814173953056908),(252,7896044219949998620695),(253,69521278376613707965841523),(255,1080963976328306711),(256,4868332967907173238595727886319703),(258,128657961525276),(259,9150643526327190954077),(260,9150566931048664883227),(261,1532018),(265,9298140900131283918875),(266,132502560956561),(267,1085497268072366281),(268,76473561164706486102229020),(270,16980115520),(276,1080969474154668091),(277,9150449851754554531870),(278,4464634540573453680696),(279,15939103901042480971832),(280,11807033199947460124720),(281,284745856294081232964065402906),(282,579421831927114445547595300919),(284,41209962555020880676701610278856474681),(293,30225064172449968842620944),(295,4464634540573453680695),(296,75264524642111066874454191),(297,9150449853955188408377),(298,1053941280730898604),(302,10671497359),(303,2810231493508643376159987187965744301791625331),(304,16980377696),(305,1058442681200550027),(306,9187564032779745771693),(307,129203757637771),(309,11409866894),(312,1085468127255675049),(313,8523229028602338467990),(314,1117024661869609017),(315,1013393482733314071),(316,238054401105946),(319,127558718603430),(320,100617327632498),(321,1441253593973268539),(322,819754100241612915),(323,9187564043224904753297),(324,23021416394822806537497661772500961280890929831996),(326,14362820694),(327,8523224525002308313241),(328,1666526483470770226),(329,118761685377159),(330,11812552846),(332,11806479223652350386231),(334,1053945124860125267),(337,41875712459459914017266282041876889655),(345,1414224295265525810),(346,1121499123901980838),(347,8634121188617576128627),(348,64987511238522682488291475),(349,126453501124623),(351,477898052143236709364611104790),(352,8597025012095827361942),(353,8523359632990861049971),(356,75264524642086874934255731),(357,123617129618052973334986786),(361,86446682442476294964903967),(363,1441187618846318617),(367,1085463729074946190),(368,9150593984536695742522),(369,2072690),(372,129361814882671981649944602),(373,1135009371148263485),(377,8892199941622327533721),(378,9187514500331140169928),(380,75264044855604722401665196),(382,1121523315305160857),(383,75264192533143952200892568),(384,1116998273120780440),(386,76171514199766513923522731),(388,8375664078812863381619),(393,72542412068288044726943826),(404,1044962122311319761),(410,15235244147),(411,72846045561347634380341390),(412,9298167937122211668057),(413,1040432130981806131),(416,1117021365481447511),(417,139104932995265),(418,2072806),(419,1040427732599824519),(421,103367400765086945107173401),(422,1121522766153703619),(423,111834013960417611940257874),(424,16108052604),(432,869298094323687600),(433,1585335794821455960),(434,8412584596256037658792),(435,4611951758295274070038),(443,72846414644858892733243558),(444,5132066196709777698117437411999896),(446,9187564043225575850098),(447,14499591248083033849922),(448,9298276029017134923869),(450,70730683861149036144091308),(451,7785363769252576936051),(456,9298244509315087335593),(459,819754099772031030),(461,1135043461982560371),(462,117661167575174),(463,126457260597382),(468,70729060245894187747197062),(469,1925234),(471,13873000950870357991480),(473,1135044009322422387),(474,1035947769452044381),(476,16644530296),(483,554655172496268449266531500182),(488,7707625169459994638185018889404482),(489,1693488165703065656),(492,1008921229120831632),(493,9298244509318174343337),(494,9298244509318241714379),(495,1040455773166362759),(499,7158178969948368552070),(501,72846340947973834647601346),(511,1589819052812328991),(512,123323420671525002857349186),(513,1558296054712188943),(515,120408805597319),(517,309520072913274905323253260317),(518,616566985867709923647262564412),(522,53332152672281),(528,6863017558368448749683),(529,9150296712868308394014),(531,37783396492986988307562525),(533,12886401088),(538,76171219020330637070917807),(539,616566985867709923647262564411),(543,94905288935630121780789279),(544,203417369329699),(547,9298276029012705771609),(548,74961333740315296645193758),(549,63475689917244338323857497),(552,436899747496976410),(569,123314123386405015691821122),(570,122408203798455938494070850),(571,34760196392146288641253398),(581,15772467324),(582,1085496714558021798),(584,3689583026114675408906),(588,1040432131049119914),(590,616566986015765833424005963970),(591,86444911419900391755866126),(592,9187505488733100589209),(593,9187505493132019597506),(594,130304208887976),(596,623997044324473769616368926835),(599,74961665925842512922214550),(600,11437526291493953937430),(602,623997044324478254521815269548),(605,12987795910717440516122),(621,72846304054487886520344770),(622,436899743470370833),(623,5111783787106089120697293175537779),(625,9150296712870456139806),(626,8412728729037172129949),(627,9335079445721964413122),(628,532372856547274895651708911754),(630,9335079443521531822237),(632,571983612963129057768741756954),(634,37783396492986988307603485),(638,12987070831177367224400),(639,1008927826593251472),(644,36574286205931623916429337),(646,1121515068766822581),(650,2900067),(651,129208120270962),(652,15705358563),(653,15436898419),(654,15705333875),(663,963870386419859479),(669,1121530462734835865),(673,1135043461982617715),(674,197919140020264),(678,9187564043226314383574),(679,11807033228537447759920),(681,8043618172539943247899),(682,1117024664621220008),(688,7158165463545855164550),(689,3394610782210705539094),(694,200118431744044),(697,15772115115),(701,1292580927314640918),(702,1035948325248360595),(708,124808731189362),(713,940939013525403965817992208413),(718,1035930179346604093),(719,8486322025807343861928),(721,75264524642111064458494120),(722,1135035763589070963),(723,10552519497145680912406),(724,1085463728873414795),(725,76171514199764863649734771),(727,9298280537014675341427),(730,13872496542212319518776),(734,9187564043226247241842),(736,297140974714950986839901093940),(737,123324084749819053097779250),(738,127005875388566),(739,104881067035475740862144538),(740,6863013045421294633075),(741,1121528813870252205),(744,15235113075),(745,579425761747684947183067717747),(746,710635919714376543991970873366),(747,1121528813870080169),(753,12550758539),(754,11843201539279130247199),(760,9298280536463375671411),(764,9150688560678224183411),(766,851280397144834163),(777,8043645190834743615543),(779,8043618185727237677083),(780,9335174030110903509197),(782,14351864145614343323654),(783,13651153631026661179442),(784,14499438098204019736582),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(790,3514655),(791,3547451),(792,6863013051470286495859),(793,3481873),(796,37782289463144991978414094),(797,37783396492990289057349692),(798,3449113),(800,3247018808625449869326),(801,3416349),(802,3514653),(803,3383583),(808,3547423),(809,14499591230488700059682),(810,1121515067424546930),(811,3187043),(812,3186983),(813,1035951069798801495),(814,1121515066753458342),(816,1135041810433212531),(819,4464634536726975143992),(820,571996609764109550677930729494),(822,2892087),(824,3449143),(826,3547447),(827,3383611),(828,3416379),(831,13872496542762679066649),(832,80273610948675),(838,3547457),(839,14942313105852063088706),(840,9298280537012527595635),(841,116010826260627),(842,126453636219014),(843,7708018837112275191202441546907665),(844,12765583798203610259485),(845,131951194357894),(846,3383631),(847,3481935),(848,127008761258150),(849,9187564043226246914162),(850,3383639),(851,1292586425275572246),(852,34760196396652087829258262),(853,3514711),(856,157232243359761),(858,3514715),(860,1044962122311065775),(861,702641815480746012),(865,3514721),(866,1116972981198831736),(868,968375087236817043),(869,972895731307700371),(874,1085495067505336465),(875,1085463728604979342),(876,193520556793933),(877,222108664299564),(879,11585118278274758623261),(880,37783396492986989851140125),(881,3383667),(882,3416435),(883,3449203),(886,6863013050369096867955),(887,1139543212648169648),(888,968382784086392978),(892,1441187618846343197),(895,6863013050369298194547),(896,950359589014364275),(898,3416445),(901,824250001945419890),(903,477892914430121004347462975516),(905,9187564043223428407462),(907,1134993977180651535),(912,14362787926),(922,1441218405574451217),(930,1441218405574606903),(933,15503646887),(942,238048629981232),(943,1121528813870252225),(948,9298280541962477576307),(949,1121528813870227632),(958,9298140883638609731611),(960,916113412467674390415538610231),(961,1085466478122352670),(967,12765556771658043711519),(979,16174817457),(981,819735405792378934),(983,837749804301860922),(986,157232243326993),(987,9187564045425672847533),(988,117570471175457090184601610),(993,1008886590141939808),(999,1441218405574606873),(1001,1441249195926757435),(1003,114852565094406981922807837),(1005,1134987379708313724),(1006,2398346977998698528794),(1012,4612172460518827057181),(1013,1044962122311000233),(1014,14020088512500852293692),(1015,1085494515534741673),(1016,1288077325875011598),(1020,8560329705972183711912),(1021,3579064711051689263152),(1026,12765583798204147130397),(1039,6862904954082770862138),(1040,75264635367615354703216865),(1065,14497112150),(1069,12618117935304398225478),(1077,12618009843414642122777),(1083,1085489020795371696),(1084,8043744286519219970071),(1087,6973711533059362496566),(1092,37782289463144991978414102),(1093,708177872841491411419981119575),(1136,554661820739554943554306932761),(1137,2629919),(1138,2398346976348290105366),(1139,14497276099),(1140,1117024664016846937),(1141,1288079525166702614),(1142,10551947485560669921311),(1143,157784281120816),(1144,3449209),(1145,3088705),(1146,72846488431799449416114232),(1147,8264979067335235330075),(1149,309521584070549423609117614102),(1150,4464634536726706651192),(1151,1040455772025577647),(1152,3088695),(1154,2892091),(1156,1585333595798167632),(1157,1058448728514674830),(1158,1080983767806124125),(1160,1288079525166702606),(1161,968374535870169230),(1162,11437526296992653131814),(1163,72846488431799447537066040),(1164,113643639274792352479641625),(1170,2629947),(1171,1445688469694595114),(1172,4611978784842518511658),(1174,1121523864993988761),(1175,2398346971950243561486),(1176,3121505),(1177,16174686377),(1178,1589839392301080632),(1179,176478126571600),(1182,37783396492986988710199325),(1183,3383643),(1185,2842939),(1186,2580767),(1187,29319845686888028321480733),(1188,36574286156372784414244886),(1189,4464634531777360658488),(1190,2629943),(1192,2810167),(1194,15827824379233628250182),(1195,1035946125889290374),(1196,1292583126337929242),(1197,10588822942266880737311),(1199,1040432131183337622),(1201,13909362977973501091862),(1202,14315123807345938333762),(1204,1049465171511795922),(1206,842269348257251467),(1207,14430003350),(1210,3416411),(1211,12765664863547799822362),(1213,132506520658095),(1214,1085494517078286505),(1215,7084369466306188484638),(1216,1044962120432017583),(1217,1040432130981970062),(1218,106394770402113081545195617),(1220,1558361475721683025),(1221,864793938631483456),(1223,1135035759427330109),(1224,15503745190),(1225,2398328957551734079502),(1226,9150666051479267647654),(1229,1085495067303862445),(1233,1035930179481075739),(1234,16711983288),(1235,96218407903247),(1236,1040449725516931207),(1237,1135030266030686301),(1239,7084382987553988771984),(1241,9335174030110903435433),(1244,136905372786883),(1245,7084369463005371957271),(1246,1414190210337841178),(1247,8892357587952331268290),(1249,1116998272919207993),(1250,9298275992726473170974),(1251,34758831188952601950732314),(1252,1117021363333701687),(1253,4464580488031405129753),(1254,8633913992245169733770),(1255,1116976274834137143),(1256,1044962122311319752),(1258,76171218835662161023672476),(1259,9187564043226314358984),(1260,6863008486290155315225),(1263,3357676757270472679438),(1265,36574286124867380446683161),(1267,13651108582383788974135),(1271,11585073225236054728730),(1272,1121522214183026840),(1275,1693481561116835896),(1276,1040455769877454919),(1278,8412728729038447247554),(1279,7084252354570109820987),(1281,8043618171432042995739),(1284,1040432681274695830),(1285,1116998273120706712),(1286,126455918198952),(1287,7158124910807975280774),(1288,1085494517749383337),(1293,1950091627960090650),(1294,1058442130840871051),(1298,247615514018863101733507317766),(1299,127007620407462),(1300,1292566082363932698),(1302,1121520016703504534),(1303,2066283061724846407694),(1305,1117021360649674841),(1306,1121528813870252208),(1308,132502963167313),(1309,132505110650929),(1310,113647919311233919278841905),(1312,571997214079711165617330774162),(1313,8633913992795529773222),(1314,157786428866640),(1315,436897544447148049),(1317,12765709902292852490266),(1319,3209985700644520189978),(1320,2066283061724846440470),(1322,1085494518957400233),(1323,193522167455817),(1325,616563661211475943816483635394),(1326,12765709898993713274909),(1328,4612122915974116999197),(1330,68915745429563624255717533),(1333,1288077325875011610),(1337,5050916748232006472816148891484312),(1340,1135035759427559515),(1341,1121530463808970968),(1347,12765561280205473407007),(1348,1080966725577695366),(1349,1080983769818849307),(1352,193528073035864),(1353,1121528814205984976),(1356,284752808613717738307371589657),(1358,37783174906860530037088278),(1361,4612203985716957085783),(1362,127008760471591),(1364,12617964804669589348383),(1365,12618090910408166268998),(1366,9298244509318174744777),(1367,972895731106177177),(1368,127005875323022),(1371,4021768552223655608364),(1372,15571148995),(1377,4021732510230617849890),(1379,1085494518957662409),(1380,37783396492985339442855992),(1382,2398324455051618361358),(1384,10884029392041627942946),(1386,9187505488733838868674),(1388,11437499272096421175334),(1389,1121523865061171353),(1390,1441220604597854264),(1391,8043613682685285965914),(1392,1441220604597854256),(1393,5276061572045281157142),(1397,1085473625619234989),(1399,596756014607177867081553363110),(1402,1080987070233772121),(1403,9298167939323516395550),(1404,131956428898385),(1406,12765561280206010277917),(1407,4612122915974116933661),(1409,37782510941179012280967216),(1410,14020088505352482938909),(1411,4464634536726706454545),(1414,123615100291544634567647238),(1415,436899747497205791),(1419,13651153631026661310546),(1423,7158165463547197513866),(1424,1121528813870399654),(1425,1558296054712647751),(1429,8412526042313250930856),(1433,6973711525362110013470),(1434,864790096045736000),(1436,9298244509318241452204),(1438,842260551761551502),(1439,7158151948349799022735),(1440,72844938756707060769087634),(1441,4464634536726975152184),(1442,1040455773099180166),(1444,6862977020473640075402),(1448,123159598211216),(1449,9150566928848098377817),(1450,72846340947976033335263408),(1452,1139543212648366256),(1456,968374537145409671),(1459,1116971880478941265),(1461,56826413423925238221193367),(1464,1040455770549117063),(1465,1044962120163614886),(1468,9335174027362191507637),(1470,12550774955),(1472,1121528814205984944),(1473,72846193360509896266252482),(1474,188030850195478),(1477,131957033476281),(1479,1121523315976298665),(1487,1117015867252736089),(1488,9298280541963685331113),(1490,8080547694432385982598),(1495,1053965472469549145),(1497,96768768655499),(1500,129203220398110),(1503,4612208486566060294173),(1506,128106460790951),(1507,235851754471512),(1509,1134986279256858705),(1514,6494042135150621548688),(1515,11585897383967863488556),(1516,197919140159528),(1517,16175112368),(1528,12802603403636021887036),(1534,11812520078),(1539,68915893012529460567990440),(1542,124806650757288),(1543,8412557571359201657000),(1544,1026919682631073959),(1547,9150566931049000927325),(1550,9150404784419448447030),(1556,1040432681274720431),(1561,10604134430),(1565,8523364137141049614495),(1567,11437499272096421175318),(1569,1121521114201645228),(1570,128654941454504),(1571,1026919682631098536),(1572,828762948898177171),(1573,1067481767030948006),(1575,132504104698040),(1579,16711983320),(1583,873795096142897298),(1585,123315045737123898500644930),(1586,6863017558368784269427),(1590,1040455773099180175),(1591,1121530463808970936),(1594,11812552870),(1598,193520556802123),(1600,6369444191570174390306302847287351),(1601,11843327642267988451354),(1605,123709823778905),(1606,14020088509750865256508),(1607,193520556769295),(1608,136905372811497),(1609,16712024297),(1610,1121528813870096557),(1611,131951059804241),(1612,106394770402078996147478615),(1613,104576695600647841765384221),(1614,12282306727),(1618,1121528813870317752),(1623,74960116241692341310070841),(1624,131953476337832),(1625,111829881506892948957519927),(1627,1135035763588341853),(1632,1026919682966642856),(1633,128655813476472),(1636,9150422813660022513722),(1637,12987624804171660402780),(1638,9298275989428407902297),(1639,9298275991627162722397),(1644,34759975017706603835285526),(1646,9150666051479267631272),(1650,9298244509318174482601),(1657,7896044216647773003834),(1659,63145348291007673556275872826944610333),(1665,11585046203638290464813),(1667,2072816),(1668,8043618171438351753274),(1669,1966267),(1670,103371644061172647422779414),(1672,1035947771532107803),(1673,1040432681274704047),(1675,127005942538416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c42ee82af102d 0x5fc3b042a591e2 0x211c45189490666 0x1b0401988d111a6) (w 0x15542c583fb054a 0x150c1c489d10a82 0xa9c11b800f0b62 0x180c0538301063a)) (q (w 0x31c00a8b3d04f6 0x1c841d482390296 0x7440e286010a3a 0xd04354403383be) (w 0x6144d588951146 0x41430180c702f2 0x1804390803312da 0x11744fc85dc8067))) (q (q (w 0x1a0c34386a511e2 0x3a44e140a786be 0x147414e80a681d3 0x4fc0bb80e9018e) (w 0x234c42385b3131e 0x904106824511a2 0x180439080330486 0x180428e8289070a)) (q (w 0x17dc060817304be 0x275c2a687688067 0x180428e88cd014f 0x82060c5f70066) (w 0x5cc06081dd0612 0x27fc42740c18002 0x96451a40e985d6 0x23443af88cc820b)))) (q (q (q (w 0xc9410c88c0827f 0x14b41c5831f064e 0xeac458414b8a56 0x435c8a0c82e7) (w 0x7340e385290a4e 0x1ae400041c58396 0x52c09b89c6841b 0x224430088290756)) (q (w 0xb144d28cae8433 0x8de0e581c7039a 0x8e64f884a718ad 0x2cd411b82191161) (w 0x20340e581cd038e 0x149c13f4219838a 0x8640e8825f8a52 0x9fe24a8aae8433))) (q (q (w 0x52c56c894d0e89 0x20340b980331052 0x72c0e68b35046e 0x8643cb8239117a) (w 0x22b43fc825f03a2 0x71c0e285270a52 0xeac0aa8ad88067 0x52c45887450d06)) (q (w 0x1fe401980c51052 0x1e5c12f88ad03a2 0x8dc11c88bd0432 0x14a429381c5101a) (w 0x72c0e681c7166a 0x2f6c2ff82548067 0x72c0e68001116a 0x54c20940338066))))) (q (q (q (q (w 0xe3c1c5858517b6 0xce019852b0a52 0x22d20a5c0ff0dd9 0x445a897b0066) (w 0x23ac09b89588067 0x71619c88de82e7 0x3a607482eb1035 0x17742f085b30389)) (q (w 0x71e0198392838b 0x29020e5c03309cd 0xcc4df41cd8066 0x8de01984a28433) (w 0x32008c0330021 0xcc254400d8066 0x97e0198ad48473 0x1272144c0330941))) (q (q (w 0xcc276429d8066 0x20e0198082854b 0x2d52173c0331705 0xcc59543098066) (w 0xd4e0198c0e8667 0x311a1c1c033180d 0xcc26d43858066 0xe2e01989fc8713)) (q (w 0x20821c7c03309c9 0xcc00343938066 0xbe601982f8800f 0x73a090c0330241) (w 0xcc53241cf8066 0xec60198cc08753 0x30421dbc03314b5 0xcc57743bb8066)))) (q (q (q (w 0xf1601983ea8787 0x137a0acc03302b1 0xcc2d143e18066 0xd96019836487cb) (w 0x942016c0330059 0x34c25840338066 0xdc41b98b1684a3 0xd601a885487d3)) (q (w 0x277c1f5c5ff10a9 0x103e0368601103a 0xdc41b781950e3e 0xdbc207441790ca) (w 0xfaa207c86506e2 0x66c43a874102ce 0x1c7c208825b0dde 0xdc420b8767081e))) (q (q (w 0x17fc432416790ca 0x59c42c8035081f 0x2b7440e40358ece 0x63c41b44178c02) (w 0x1bcc33f87410532 0xfa437586e30d1a 0x1edc17c44298b66 0x2b82217c25903ea)) (q (w 0x20dc1938add03e2 0x1bac346862f085e 0x9bc214859b10e2 0xdc442e83730756) (w 0x2164300881d006a 0x21d201ac86502ce 0xd643280350be6 0x59e1b8837313cd)))))) (q (q (q (q (q (w 0x10a61b8836f0f1d 0x219201ac0350fc5 0x5fc42c44318756 0x1b7c25c87670992) (w 0x17cc2ff887510aa 0x1bac374862f0d6a 0xdc41b7826f02ce 0xd43c5843110ca)) (q (w 0xd4300881c806b 0xd7c41b403590ca 0x15042c6824504b2 0x1bcc28285e107f6) (w 0x1ab4352868d0d7a 0xdc41b6847908ae 0x21a401a886082cf 0xdc41b6885a806b))) (q (q (w 0x4bc0bf87668867 0xdbc21484bf0f16 0x17cc432436f86e2 0xb140b388708873) (w 0x123450e8b1f1886 0x21943f181dd0042 0x10c41b5886910c2 0x59e42880351002)) (q (w 0x200407e895f0fc5 0x218442c8167006a 0xbc450487e282cf 0x31c23d88710e82) (w 0x21445c284570866 0xd4400837106da 0x21d4162841686d7 0x21943f185f31412)))) (q (q (q (w 0x8c41b836b01fa 0x1aac43080351002 0x166c37586e90d1a 0xdc41b9816704d2) (w 0xfaa0b3c8590862 0x152c1a9881d0852 0x219424681670f16 0x20043f1886103ba)) (q (w 0x1ed438f436d806a 0x282468980c704b6 0xd440081670f16 0x2d6443a43eb90c2) (w 0xb1414b841702b2 0x20dc434836d07d6 0x1f8c01a88010046 0x1a3432886b510ca))) (q (q (w 0x9a42cd86eb0dd2 0xdb6218837106e6 0x19441af89a702d9 0x1944c943718d1a) (w 0x8445d98983048a 0xdac5b080f70d02 0x31c16283710d5a 0x1e2c1b6895f1852)) (q (w 0x2164011883702ce 0x1f8c01a880103ba 0x219207bc86510c2 0xdbc07b41678c02) (w 0x10c41f486e90d6a 0x3dc207885481ef 0x3dc21c887481ef 0x3de4388167103a))))) (q (q (q (q (w 0x151c3898c430d21 0x21944348b21091a 0x77407b84310872 0x21843f180351002) (w 0x1bc09a816a806b 0x59e19a820a81ef 0x5aa19ac6b10e49 0x342c417436b91de)) (q (w 0x177c2db81f286db 0x3d43ed436f8bc2 0x283c00040fb81f6 0x4dc514816886e7) (w 0xd7c4ec873c87d3 0xd8c363868d010e 0xfae1ef8000810f 0x2202207cc290001))) (q (q (w 0x2d442d744178cb6 0x11ec2824429946a 0x51e26b81468863 0xfb652583ed09f9) (w 0x10ce07b87b9037d 0x1b6a21ccc4918c9 0xf3402082270c4a 0x57c307809f002e)) (q (w 0x1c140b48a5d097a 0x1a14323893f0c86 0x27e01a84d10d06 0x2332221c3ab1199) (w 0x33454e444d8bfe 0xb14472444f859e 0x117e2e288c488af 0x1be2230c95f1189)))) (q (q (q (w 0x60464b40b98172 0x2292231c90d0a06 0x5e42268463030a 0x22944868b2288c7) (w 0x107422e818502f2 0x1af4352893f0886 0x2214226889708c6 0x189c2398aaa88bb)) (q (w 0x12e409683f3077e 0x1a9449f841d12ee 0x243428186bd0886 0x6143bb88a515f2) (w 0x117406f818102f2 0x22cc3e68097110a 0xd4409844d112e 0x140c0b08946812f))) (q (q (w 0x1ddc4528af9121a 0x20bc0bc8229030a 0x212422680c50302 0x25c40980e30306) (w 0x9a450d40978fea 0x118436381d5025e 0x1fc2818d0b06da 0x22943bb890d15f2)) (q (w 0x6140bc818102ee 0x2c0028183012e 0x25e071844d112e 0x38c04b80b108bd) (w 0x38e68388d881bf 0x1ddc226889709a2 0xd42096c0970276 0x9bc44b841d005e))))))) (q (q (q (q (q (q (w 0x58413f888482c3 0x20bc05988cd0756 0x1ddc22680051512 0x37c40980970276) (w 0x31f434c4161825a 0x27bc33e86b50d86 0x60c0ea84430453 0x204c0968161114a)) (q (w 0x4ec417877701be 0x1404b81231512 0x1c2a04bc44d112e 0xd3c01040df83ba) (w 0x1af406381ff0dc6 0x5ec57c843108ee 0x10743a988c50002 0x110c04b888509f6))) (q (q (w 0x2292096c44d112e 0x117a096c12d02fe 0x804063816184fa 0x2bd448686a90626) (w 0x107404b8189114a 0x113444b8443110a 0x8c0d3427d825a 0x11344428af50402)) (q (w 0x13c403f41a7812e 0x20bc0ea812f118a 0x3cc424817702c2 0x225c00580050046) (w 0x4b413e8777089a 0x58616780b880ff 0x204c0b0818b1091 0x1fc0ff836d02c3)))) (q (q (q (w 0x4b43bb827d034e 0x25c3a98443110a 0xaa4069816080ff 0x58422f881282c3) (w 0x2ac0588a89105e 0x1ddc13e81a700fe 0x1d4c0028885025a 0xc4203fc443012e)) (q (w 0x91c1e084b70922 0xd7c1fc834f0492 0x18bc34e86e305ae 0x141436386bd0d1a) (w 0x212445988a515f2 0x1ca4000836d0046 0x1ddc21388d8825b 0x28b40bf88d70be6))) (q (q (w 0x11c41ca86b9025a 0xb145c5806500ee 0x2824489846b08de 0x9a405880b506da) (w 0x2314466845f0002 0x25c3a9844d112e 0x1de03f80f50886 0x754167812f0465)) (q (w 0x62c0bf88490eee 0x13d446c40b1905e 0x11340588896816b 0x2dc22180970ea6) (w 0x1dc409807f0016 0xcb41a840b18002 0x1ddc486812f0452 0x2b72096c82f112e))))) (q (q (q (q (w 0xd440b0c4c9126e 0x5ec4248af9059e 0x2c4452812d02fa 0x233400080b7105e) (w 0x1d4c22688970016 0x204c03f8443012e 0xb3c37c407780ee 0x1d1447187f080ff)) (q (w 0x2c61d588c2812f 0x2de52b80350865 0x11d2073c0e708d5 0xd431241a7806a) (w 0x7fe01a862683ab 0x2592100c0350d1d 0xd41bf4229806a 0x9f601a861c8467))) (q (q (w 0x170213fc0350c41 0xd458642d7806a 0xd3e01a8ab68627 0xea1a8c03518c5) (w 0xd43dc403b806a 0xdfe01a83d086db 0x6fa1dfc0350801 0xd408941bf806a)) (q (w 0x44e0ad8a02806b 0xeda1e0c1650aa5 0x8c22543b7869a 0x6f601181bc87a3) (w 0x100606e857b14d5 0x2ce2219c4d701ad 0x2342225cbb3178a 0x2044423882d0532)))) (q (q (q (w 0xe444ea445d91a6 0x9f613e82288723 0x117e28c85891351 0x1fea230c1dd0e25) (w 0x119e04284639796 0x10a62a380330851 0xdde0ee825b06ed 0xeac00e86010dd9)) (q (w 0x20ac4d187dc803b 0x17241d54469908a 0x76c00e890b000a 0x76c161882a800b) (w 0x11d62ff889a88e7 0x11de48c85ff1115 0x11d423b85ff0e8d 0x11d614680c711d6))) (q (q (w 0x1ccc3d089190f45 0x343223ac28d08ea 0x1c161865d08e2 0x23c423a8631080e) (w 0x1a0c34386470d4a 0x11cc0018b4906be 0x3bc1208245051a 0x1406380f901fe)) (q (w 0x76c00e890b0486 0xc9c4938ae0800f 0xaf413482c31196 0x11cc00382c50406) (w 0x91400280ff0486 0x76c00e890b0482 0xeac2f980230856 0xc2c021830c800b)))))) (q (q (q (q (q (w 0x764a6835e800f 0x2292021cc8306b9 0x170c20c81a5145a 0x3dc1fa81ff097e) (w 0x31c0b5801704de 0x1f3410d816901aa 0x19ec37386b5112e 0x9d4535828d0e8a)) (q (w 0xd6c16383550552 0x19f431686770d06 0x2a2c417804313de 0x92c033836c802f) (w 0xb3416380170c46 0x1a0c0b5816906b6 0x10c33e86770c5a 0x20bc3e688b313de))) (q (q (w 0x5bc00040179516 0x19e10781e28087 0x1e32077c3ab0029 0x3fe06380dd02ee) (w 0x215a0b4c4c90d51 0x21cc3ed87810bfe 0x1b9443380c90be6 0x1b0c64c416f8cde)) (q (w 0x1f0c43380c90be6 0x6140c0867d02f2 0x48c3c687430622 0xac407f80dd01a6) (w 0x9bc10181d102de 0xdd429f40ff8366 0x3bc0d981b701fe 0x264207fc7af0f56)))) (q (q (q (w 0xaa40d980ff0476 0xac448085da81ff 0x25bc47380c708e2 0x17cc43987db0b66) (w 0x15040e8869b1372 0xa3455c853f002a 0xaa413781e301fe 0x6cc3d78375036e)) (q (w 0xc3c4a1897681ff 0x5de47f800082df 0xdd40db80ff1006 0x5da077c0ef0366) (w 0x3fe0db81b306ea 0xdd40db80670029 0x19e07f80ef0366 0x1a52077c4791489))) (q (q (w 0x2a942f0406780ce 0x1a9433a86f304a2 0x18c1ca845b0d5a 0xb5406985ff0a3a) (w 0x30fc301882c80c7 0x177c2d988d281ff 0xb5407f81550de6 0x51c38740ff8bea)) (q (w 0x62c2d9882d1146 0x3343cd88d3018a 0x1c842fa82d501fe 0x19a031c02300c6) (w 0x4e2748b610026 0x29ea07fc9310a05 0x12d20d2c76b04be 0x6ce4dc85470592))))) (q (q (q (q (w 0x26e43b5825f1949 0x76e0668a50836f 0x6920f1c3b51195 0x6de0db89b90542) (w 0x83e44b84c911b1 0x282210dc2d503b5 0x9bc10d427384e6 0x17cc0f184508437)) (q (w 0x24943a242759126 0x1b0c05b42bd93de 0x13243ec88bf0c5a 0x106c242827c816f) (w 0x140428183cb0082 0x1b0c0b58a87100a 0x106265862d0d6a 0x8f416281d10555))) (q (q (w 0xc4418f820306d2 0x9bc339867d13de 0x33244f1873c84fb 0xdb40b642c39066) (w 0x1b64281822907e2 0x1772163c62d0d86 0x1a2c37d835f03e6 0x260400042c7858e)) (q (w 0x20f409b881a8593 0x1c413f80e0859b 0x1c607b891111d6 0x2070c4c90fd9) (w 0x87c561407b80f6 0x9fe640800081ef 0x21aac399038d 0x7f41d840c5818a)))) (q (q (q (w 0x13020fec2410486 0x20a1c42d0286 0x11c4e1435d8b52 0x1a5c18743b185ba) (w 0xb2c2ee43b5825e 0x126c6498ada8797 0x10ae2fb843487eb 0x3542fa80411129)) (q (w 0x9f415f88d301b2 0x20b413781250076 0x9640c787750856 0x22bc3e488cd0002) (w 0x1e6c011881109f6 0x1061fa88d10306 0x4dc228818f03c9 0x60c3cd8081112a))) (q (q (w 0x104105882d0082 0x11441718cb68083 0x60c3cd8895026e 0x234c00f88cc87eb) (w 0x41fa882d0bee 0x1dd21fac89509f6 0x158c0938435831e 0x204406e85f7196e)) (q (w 0x10740c1879b0046 0x104441889507ea 0x294265843488e7 0xfd420e8473105a) (w 0x10444180dd112a 0x60c3cd80231022 0x10d21fac5f50083 0x9bc1fa88d30076)))))))) (q (q (q (q (q (q (q (w 0x204445787c9105a 0x180c0c1879b0046 0x10602080810082 0x3d621680f508d5) (w 0xc00482931399 0x230c0c984288007 0x1e6c01d8775119a 0x17d446988af0f92)) (q (w 0x2044040882d04de 0x121c46886030046 0x11c427d80410ea2 0x10a40f483368013) (w 0x61c46682590722 0x3d400a817d00f2 0x17d430180030012 0x2ebc24388d10102))) (q (q (w 0x1d4401184fb08e2 0xadc04040038082 0x23344618547020a 0x104c047823e8013) (w 0x4fc56380930072 0x9642ec80231186 0x2042fa851d119a 0x230a004c00909f6)) (q (w 0x2344001808100c6 0x204402087510012 0xfc432040038046 0x261ff843107de) (w 0x744280866d04a1 0x2740be8a4303ca 0x12a00ac2590bee 0x5446980ad0a82)))) (q (q (q (w 0x1e6c44a85d905aa 0x220c00188cd0012 0x8c40880410ea2 0x5f43f48774802b) (w 0x7c1fd8569105a 0x2344661813f1702 0x964004879b002a 0x225427d88c3119a)) (q (w 0x1043a888830006 0x252004c0231022 0x234c05688d10a82 0x1b0c13e82e306fa) (w 0x1dd40f2812f0a02 0x1043a880231022 0x10ac4168259112a 0xc46680091186))) (q (q (w 0x2f4393400989f6 0x240be879b0326 0x13ec466842b105a 0x167a004c003112a) (w 0xdf432a8587094a 0x2e8421585a51922 0x234401182590686 0x2ebc3a88487119a)) (q (w 0xc00484710082 0x19d4156400389f6 0xe00180008013 0x1a0c3798a3d0a9d) (w 0x151200ac5d90006 0x17dc4168ad903de 0xf3c46982010da6 0x16d428285b3074a))))) (q (q (q (q (w 0x23c436185df0bc2 0x1a0c343868b02aa 0x744625401f915e 0x2a4400a4041848a) (w 0x5633981550d86 0x12e311865903a5 0x9bc031cad903da 0x233400a88af0f92)) (q (w 0x20b2049c28b0552 0x1172049c0930bee 0x24c04accb70c06 0x153c42387450442) (w 0xc2ec82a9003e 0x311404e80948127 0xc46685d9003e 0x230a049c0930552))) (q (q (w 0xaa42a782451422 0x20b204ac0030bb2 0x186c2fb804115b2 0x23f42d885b311a6) (w 0x54049809507f6 0xaa42a788cd0986 0x7c3a2831f0bb2 0x223200ac003108e)) (q (w 0x1db441e889d15fe 0x5cc1f98400803f 0x24e1d588d08083 0x2b2204ac3fb122d) (w 0x24d41b140ad864e 0x7a6122835e827f 0x1a9c1ff8c8f02d9 0x208c0b4883483db)))) (q (q (q (w 0x107426480a482d3 0x8863f783e48403 0x8fe4658aa31125 0x2092128c4990001) (w 0xb7c000416982d2 0xade1f28cb08527 0x7c219bc8f71119 0x49c2b141f186ae)) (q (w 0xb845518834824f 0x3362170c28d1046 0x326c3b0435781ba 0x49a1c8c151100e) (w 0x205c3bd8c1701ba 0xe441fb8aa887df 0x194435586b5093e 0x16cc2ca86eb0dd2))) (q (q (w 0x1d821c8c41d07de 0x134468481a706ae 0x2fc44bb41a7899e 0x147c28a86cd034e) (w 0xfbc1c883c101d2 0x5443b041a7883a 0xd5e19386e1057a 0xa3a1c8c1fd1411)) (q (w 0xa044af428f85e2 0x3bc3da404f809e 0x256c3f840ef880a 0xbc627880008503) (w 0xe460ee82730721 0x27ba02ec24500b9 0x213440b88df064e 0xfc60c8827687df)))))) (q (q (q (q (q (w 0x17721f9c0c709e1 0xfcc2d3408b8116 0x295404143f58782 0x8f400985d1052e) (w 0x123412d82631a26 0x79c2e443f783ba 0x137406383ff8722 0xfdc0ee81650e36)) (q (w 0x17cc17088350992 0xcea170c825105a 0x12cc3a8859b01e2 0x3bc1fc8487051a) (w 0x420280bd00da 0x193434f86490dca 0x295c11486570a2a 0x131447586470d7a))) (q (q (w 0x4dc22884c7115e 0xddc04786d681df 0xf4219dc5f303ba 0x3bc0638377870e) (w 0xe5419d8727017a 0x147445188d10a7e 0x417081dd0be6 0x22a41c0845081df)) (q (w 0xce407883768677 0x22ac3978985017a 0x42a05ec1370676 0x19e4444843f058a) (w 0xce2085c8eb0c92 0xc8c134836f0026 0x80c1ad835f0622 0x98c689823d058a)))) (q (q (q (w 0x1f6405e8a5704b6 0x1a0c35e810b1156 0x192c323867911e2 0x77402388eb0c92) (w 0xb8409b80ef0676 0x21412540bd8002 0x1f6445f81eb06d6 0x20c03282c503ce)) (q (w 0x172419383230642 0x257c13983911412 0x123405e80c709e2 0x4dc0ee804702ca) (w 0x216077800105c2 0x2f64518cb708a1 0xb8409b80ef010a 0x120416340858002))) (q (q (w 0xcbc1988135090a 0x132406b84511686 0x94c08e88350b66 0x1eb440d88330ffa) (w 0x1142077c825104e 0x47645488d1040e 0xdb420c806f13bd 0x121451281bf08d6)) (q (w 0x35406c828d08e2 0x29445278015018e 0x114413782d1098a 0x228c3e488af1022) (w 0x47410e81370be6 0x5604280ef026e 0x1a2c339806306bd 0x29441918321016e))))) (q (q (q (q (w 0x206413782d1057a 0x114426487d9117e 0xc9c15e4063826e 0x18c455880900df) (w 0x13242284063826e 0x18c41f884f016f 0x3bc09b80150676 0x7cc4c94015810a)) (q (w 0x177c38d83a700da 0xa3437e83f70bba 0x1eb40ee88fb06e2 0x18e198832f0b66) (w 0xe442e483f703cd 0x2160ee80c703f2 0x1a0c38d86470f69 0x18c146835b07ee))) (q (q (w 0x1cf408b808511f6 0x2efa031c83302ca 0x1d8c684893d00ba 0x20d42d980630322) (w 0x176419882d0be6 0x4e2031c08b11c9 0x7746148c651892 0xdc437e8062810b)) (q (w 0xc7c2fc861a80c7 0x1bb42788273168a 0x2141628063018e 0x1a8402685410396) (w 0x17cc28e88d10d72 0x42a031c1dd1322 0x21609b832707e6 0x9a40c880e90619)))) (q (q (q (w 0xb1416e8c290eb2 0x14c1fb807c8117 0x774120823d1766 0x192433c808a80a7) (w 0x96c38b891106d6 0x21446f8053048a 0x4dc03185a5000a 0x40b2804700ba)) (q (w 0x1b445ec405d802a 0x23c432985dd0bbe 0x192c13682470492 0x1b43da8acd1326) (w 0x1cf413b81950e36 0x18e3d688270322 0x18c3b18d090231 0x94c2f988350b66))) (q (q (w 0x206c419882d0ffa 0x2342031c05d002a 0x6443a8408b8be6 0x20444e4821b046a) (w 0x100a045c08b0be6 0x1ad40c88911182e 0x113c33e87570c5a 0x213440b88df07de)) (q (w 0x194403840d5826e 0xd5c3eb841f0e1a 0x1ea440c8761034e 0x4dc16e82d102a2) (w 0x1d8404f863880e3 0xaf41ad87a91032 0x2942077c13701d2 0x3bc0a8826f07e2))))))) (q (q (q (q (q (q (w 0x1c606a813700e2 0x13d439f81910ec9 0x1c43ff884f0436 0x18c09b808b01aa) (w 0x234a00ac01500ba 0xb8c1d5882d010a 0x20b202ec001008e 0xb8a031c0150756)) (q (w 0x2dc40c4071802a 0xeac05e408b9012 0x54031813700e2 0x27c0c8877480c7) (w 0xc9c444863904ee 0x4dc17188d308ba 0x20b43e488111392 0x17403183ab108e))) (q (q (w 0x13c0334015802a 0xc411e89910756 0x96c0ee802d1766 0x2d4c16e8ac88063) (w 0x90a027c89b0e8e 0x31c108892f00ca 0x282421c81b5048a 0x2b7c37f8c291a26)) (q (w 0xfd202ec1dd10ae 0x191c382803502b6 0x1a0c34284890906 0x13c16e8add1296) (w 0x16cc193805d0e8e 0x7742f9848d113a 0x13e44d8823111e 0x44c18983510069)))) (q (q (q (w 0xaf41d3843d0e0a 0x252c06b868501b2 0xa6454e8327049e 0xb442f9889d0b66) (w 0x223c3de804f100e 0x22541d5889b1046 0x560008015107a 0x176a027c0850001)) (q (w 0x9142a08ae111e6 0x1762d9858b0b0a 0x23c45708a3b0bb5 0x182c38687090d1a) (w 0x16cc193805d0ad2 0x18e00a882e80bb 0x54031804f01c5 0x204c03780e280c7))) (q (q (w 0x54031882f026e 0x5444b801511ae 0x110a031c0151092 0x200ac063002a) (w 0x7741ff40638722 0xff426a850280cf 0x2162ff801480e3 0x121429081ff06a1)) (q (w 0x4cc09881ab01b2 0x2a74564824f01ae 0xc9c2d9806f1252 0x35637f8000813f) (w 0xd3a06cc465070d 0x1c452b84d30446 0x1b0c57087ed0c16 0x1bd437d868d0e0a))))) (q (q (q (q (w 0x1c62d983270dfa 0x28243a880f10519 0x176c16282dd08f2 0x1ae42a080710bba) (w 0x17d446985b30a3a 0x1c6000882d11a2 0xb442fa809f11a5 0x20b4038881104de)) (q (w 0x21400a88d11146 0x1582038c085108e 0x204fc1dd0872 0x20400a40318062) (w 0x109410c407180e2 0x3c4288885308d6 0x8b2071c455092a 0x16cc07180570762))) (q (q (w 0x2d142a0838b064e 0x1ae44c886a111a6 0x40ee85f5080e 0x5446688d1105a) (w 0x211c042851d00e2 0x15e00a8081010a 0x1dd2071c5f50029 0x20b440882bd024a)) (q (w 0x21407180e911a2 0x2a7446940e380ae 0x270c13b85f5105a 0x54071810f0322) (w 0x20402b808500e2 0x560428847002a 0xd1202bc6ed0001 0x544154071802a)))) (q (q (q (w 0x3be32c822881c7 0xa34407814b0235 0x35c31d82d108f2 0xc9c46485b30002) (w 0x78a085c82b1196 0x54450810b0bfe 0x54464407180e2 0x5403888c28227)) (q (w 0x45e00a88c280e3 0x1dcc08dc1910e9d 0x45c00a848a823b 0x4960a4835a822f) (w 0xb743a741318ad2 0x26f409b80348267 0xe9c0d0834f02b6 0x23c428885dd0822))) (q (q (w 0x148c1ea86770e0a 0x1a1434384c3087a 0x35c09284710d06 0x59409980ad15ba) (w 0xd619385b309f6 0x3da02ecc8b00b9 0x18341ea84690356 0x2b8434287050c16)) (q (w 0xb6c16c83270b66 0x19440b282d281ef 0x182c0cd870d0267 0xc9c2d9858b0ad2) (w 0x6bc2cb4135848a 0xf541118ac3035a 0x1bac386860b0c1a 0x3dc09a84110266)))))) (q (q (q (q (q (w 0xd419385b302ca 0x54038811701c6 0x3de08982db05b2 0xcd208dc1070235) (w 0x191c02e89a30822 0x2b7406b86830986 0xc9c01a811b01ee 0x59408985b301c6)) (q (w 0x231408b8071002a 0xe8c1bf4035802a 0xd3a038c5030a02 0xd442240e38746) (w 0x148c3054035802a 0x5405840f78a4a 0x26bc6524015806a 0x2a4c2b8825f0852))) (q (q (w 0xd64dc85cb146a 0x22ac3978213148d 0x17cc28e86b88227 0x46e17286c8822f) (w 0x4ce1f084970471 0x69412f866108d5 0x125c3b441358ed6 0x52617784208273)) (q (w 0xbdc5c08577072d 0x26cc652803305fe 0x2e020adc5470036 0xc9c16285b10262) (w 0x20646528a7b0066 0x73c4b441318036 0x1442d3419b8bde 0x10941aa41a1832e)))) (q (q (q (w 0x182a0d2c46b08da 0x19e4382832b1a06 0x5b451786490596 0x1b3c3728290834f) (w 0x9bc0b681a70c92 0x69e2ff800282db 0x67413b83670409 0x204445188d304de)) (q (w 0x69c01185f50bfe 0x17fc41641ab8102 0x258c33f41ab8356 0x1d1c44e85b305aa) (w 0x17cc04541ad9136 0x8c40888070c2e 0x83c228408b89f6 0x4dc46685f3035f))) (q (q (w 0x6fe41781ab112e 0x1d62081c1030359 0x33435a86c307da 0x40c09b82bf04fa) (w 0x2f1c13e41038046 0x40c0c783c11356 0x2da081c25909f6 0x13ec5a98447026e)) (q (w 0x18b436184ba835b 0x63c1e089ab04fa 0xc2f98103035a 0x9640d5808b09f6) (w 0xf02081c001037e 0x16cc22882c3031e 0x20b42f988350992 0x22c08188331046))))) (q (q (q (q (w 0xeac001408b8356 0xd9c46c408b8116 0x17cc0cb877700a2 0x8c40988cd04de) (w 0x40e417808b114a 0x63c45584f50edd 0x22a410d87490be6 0x202444683371146)) (q (w 0x6b604581ab0046 0x8c03a819d0e75 0x1c3413c846a80eb 0x206437087d70832) (w 0x1d8403a828d0be6 0x205c4038617021e 0x6ac01188110036 0x6543914075835a))) (q (q (w 0xd9c0b6876d00da 0x17cc44e80510b66 0x1ef4447889b112a 0x14415f406d84de) (w 0x1b409b800104b2 0x40c0d581ad00ea 0x1b742a083ca80db 0x15a4112856d0b0e)) (q (w 0x12f4304860d079a 0x192c4ba870511e2 0xf0468485a70c92 0x20d42d98051032e) (w 0x20b400082590be6 0x20cc41187fd104a 0x40c03688270f5a 0x1b604581ab0046)))) (q (q (q (w 0x1c9a03ac3ab1145 0xcb40cf830f0d2e 0x190c33c87050eea 0x29e402888eb0c92) (w 0x4dc17188d3032e 0xeac44a882d1022 0x6ac045806d00ea 0x6bc452406d8046)) (q (w 0x225c09b88cd0be6 0x107406e80408117 0x79c02c4041826e 0x744286819d0486) (w 0xc4415882b70406 0x19e43388257049a 0x144324864b0baa 0x10414684930342))) (q (q (w 0x59409b826f0116 0x8c409844d112e 0x233400085f30be2 0x402020c82f00da) (w 0xf7c12f81a5011e 0x1dac18282df014e 0x41417d82f90a3a 0x40fa85ff04b2)) (q (w 0x26e41a181650046 0x169202cc06d0082 0xd0c02c8001085e 0x110c020c06d0082) (w 0x1a8c04c807480b3 0x20b446988950a5e 0xbec17c837d07f6 0x964082842f0102))))))))) (q (q (q (q (q (q (q (q (w 0x1641a1800103ea 0x594011806d0082 0x166268802e8083 0x2312001c0031145) (w 0x104449406d8082 0x1d600185ff026e 0x10415d81990e9d 0x9f4066862d02d6)) (q (w 0x1d40368259057e 0x8c40780030756 0x20aa03ac0010082 0x1d603a808b8082) (w 0x409b8259057d 0x1d402080511126 0x104011808b101e 0x230c1d5806d0bfe))) (q (q (w 0x89c07140418082 0x14042818b0507ae 0x1914361870302be 0xbc33e86770836) (w 0x1dcc2ce8d110dbe 0xbe44984c91056 0x1e62028caaf0519 0x1043ce406d8082)) (q (w 0x22e23c814680eb 0x4b204cc42d01cd 0x229403a817d0bfe 0x33646683ab119a) (w 0x271427182d5160d 0x38e3998bb90f42 0x38c073c42f0001 0x3340c781930e2a)))) (q (q (q (w 0x38e020806d0be6 0x1e8427a81a70f21 0x1e1c071875b1772 0x39c02085f30f46) (w 0x1d1a071c0cd00da 0x232a080c7310b26 0xd2c44e4103805e 0x9bc01741058eb2)) (q (w 0x5f42ff88cb1056 0x43e1d585f301c6 0x1df4104810d0201 0x23c4000825904fa) (w 0x1b0c317893f0e0a 0x1b1c35e86bf0d82 0x60c15185ff130a 0xeac2f9817d030e))) (q (q (w 0x43c07380e3019a 0x2232071c003019a 0x209445484f50bfe 0x98445580e70756) (w 0x228c0be876f1142 0x10406680e30f26 0x20cc67b88de819b 0x1b60c5806c81c7)) (q (w 0x2080c1df0001 0x8ec000407980f2 0x43e0eb8000821b 0x20a3c99b0001) (w 0x25f4000415f839a 0x5b65a0800082d7 0x20c7c3330001 0xe0c0004193967e))))) (q (q (q (q (w 0x6862e98000833b 0x20d2cc3b0001 0x9c4000415d82ba 0x6b613180008357) (w 0x20d7c3c70001 0x4c00041bf971e 0x72e17c80008027 0x20e6c3a90001)) (q (w 0x1fbc00041d785e6 0x77e3f5800083bb 0x20f5c3c30001 0xd94000415982b2) (w 0x7e65b8800083eb 0x2010c0210001 0xb400042058dae 0x81e2468000805b))) (q (q (w 0x2104c3e70001 0x5d4000405b80b6 0xce019800082eb 0x2015c02b0001) (w 0x9540004211850e 0x13602680008437 0x201cc0390001 0xd1c00040298052)) (q (w 0xf601e8000843b 0x2111ca430001 0x112c00040df81be 0x89e2148000844b) (w 0x2114c4610001 0x7f4000422d851e 0x8e6139800083fb 0x2002c0050001)))) (q (q (q (w 0x45c00042218442 0x19e0338000822f 0x20a4c1490001 0x2f54000405380a6) (w 0x27e04f80008477 0x20a5c14b0001 0x4c4000415b82b6 0x4c6020879a8003)) (q (w 0x8f62898cb30a2d 0x33401181a71011 0x1c142c983aa834f 0x1af435f862f127e) (w 0x206420285030d8e 0x69c40384cb0be6 0x1d8440487fd1022 0x1e140c3871902fa))) (q (q (w 0x33601180cd0082 0x1e4203ac0750316 0x65c3ad84f50bfe 0x1e1c06685f30f46) (w 0x4c461980410f42 0x4c6066818b0082 0x1b4073818b0f35 0x33402080750262)) (q (w 0x1b40c5878480db 0x8e0118041019a 0x1e8c1938af701ad 0x8c00a87988083) (w 0x1d6011884480db 0x25623c80951211 0x12143e280190145 0x2b64003861f09aa)))))) (q (q (q (q (q (w 0x42c03780ad153a 0x19dc0aa82d104de 0x1c1407b86830dc6 0x33619382990d0a) (w 0x39e202817b0e49 0x20ac24580cd0755 0x232445085f300ea 0x4c60e8826a819b)) (q (w 0x2ec0f7821f0921 0x1c1858125049e 0xb4413785b315b2 0x3dc341867702aa) (w 0xeac3a286850e0a 0x61446587730e9e 0x1d4415817f05d6 0x2ee066806d0be6))) (q (q (w 0x2322066c0231091 0x147c2cb40bb8176 0xb3c0ed40f78a4a 0xd3c33b8d0282fb) (w 0x23b44a2843e830f 0x33cc06981688317 0x209415487210e7a 0xb3c069800882d3)) (q (w 0x2608287590d5a 0x1e64449813704e9 0x4162ff882b1142 0x65e16780d31539) (w 0x1d3c16780e702c1 0x224c465802f02f2 0x20ac13788a1108a 0x41401185ff0be6)))) (q (q (q (w 0x19dc13f402f8756 0xd6c2c1868302aa 0x73c22282c50bd2 0xedc17a82e70812) (w 0xd3424981390242 0x16408e40e78be6 0x65c2ff8893083a 0x232c19380e70e42)) (q (w 0x1d4415826f0be6 0xbc46280bb0552 0x2143ce402f8756 0x2b4205dc023005e) (w 0x1cd43e781d30646 0x1ca43a9868d0cea 0x14942db86c70f9a 0x23a446b88fd0a0a))) (q (q (w 0x5ec57c81791386 0x4b4452826f0552 0x2ec2ff8849114a 0x235a073c023105e) (w 0x5fc3bb8897016a 0x2ec2ff85f3105e 0x24941ac40b581ce 0x2ff410182450616)) (q (w 0x271402040bb84d6 0x1e844bf85f30bfe 0x61a020c7890552 0x1a0c21e848907aa) (w 0xc9c056812501ae 0x17cc3d189c50532 0x9bc3d081910e66 0x74c0dc8bd681cf))))) (q (q (q (q (w 0x4160ea865f0cc6 0x55433b89150032 0xaf4341812b0252 0x1d6c19286f90172) (w 0x9bc3bf87a101ce 0x25fc3c387890082 0xbc04282a90f42 0x332458340418046)) (q (w 0x20940bd871b02f2 0x8c15482531066 0x3a42198762810b 0x17cc41a85b3010a) (w 0x2094419881b04a6 0xda042c0230552 0x1c842d986670992 0xaa42f98029109e))) (q (q (w 0xdc0bc89c2806f 0x1c8201bc84d0552 0x17cc014884f0116 0x213441f80370eca) (w 0x214011802f0552 0x19d402540378082 0x119c36382470492 0x1cbc45f87d9130a)) (q (w 0x16dc47e404b999a 0xb446668bcb0096 0x1a2c36189848097 0x9bc2ff804b0532) (w 0x28c30f404b82f2 0x19dc37183d5000e 0x49406b848901a2 0x1bc0568a9d0d06)))) (q (q (q (w 0x22ac14c85b3064e 0x12c3a487c1113e 0xb44137817b02f2 0x26c082404b8be6) (w 0x30fc00381a90032 0x1a0c0aa867715b2 0x3a4037c745057a 0x8c168804b0be6)) (q (w 0xdc020808504de 0x22408487568097 0x1942028179077e 0x26c05d872d03fe) (w 0x74400c824502a6 0x2b6413f800707de 0x55433b86330d86 0x2a7434186890d16))) (q (q (w 0x1f5413782a915ba 0x1e46f83271176 0x17cc0038179139d 0x140c0a98b66800f) (w 0x55433b86c304fe 0x6656e86830d16 0x251c281890503e1 0x273c0c0872d080a)) (q (w 0x17cc46f8ccf0032 0x22a4003877b064a 0x21401b804b1176 0x1e02080b50046) (w 0x66003817f0081 0x20d408c85ff1a11 0x206c00c87630be6 0x246200cc0231066))))))) (q (q (q (q (q (q (w 0x270c39f89bb12c6 0x213c0148721030a 0xb4403740378552 0xbc2f980e9006e) (w 0x1c00c817f04de 0x38a01bc0230082 0x19dc49f87050bfe 0xc941ad86830d0a)) (q (w 0x21340bf877b0be6 0x1040038019006e 0x6144e740198046 0x8c01b884d0032) (w 0xd62003c0070082 0x663468043048a 0xaba003c0070755 0xa84606403792a2))) (q (q (w 0x11c417e8ca514f6 0x105406e81ed0e7a 0x1c01788250f0e 0x2600488aa8083) (w 0x22943ce820f161d 0x10e2f9882f112e 0x65c3a981790eed 0x1a0c0aa82aa8097)) (q (w 0xb3c05d835b03a2 0x1be0c0825d0ea6 0x1b1c31788b303e1 0x2be428181611606) (w 0x2364107832700de 0x9bc0148897114a 0x236402c804a80df 0x1c844248897083a)))) (q (q (q (w 0x20bc021826f00de 0x17cc01782a90046 0x2440b140438bfe 0x29ec1138a3508a6) (w 0x4cc12f81c70066 0x21a025c1391372 0x16bc12284710936 0x151c025838d0ed6)) (q (w 0x132420680e9063e 0x104053404b8046 0x1144091804b0e42 0x1c01782a90f0e) (w 0x1324011881b0086 0x208c2f98835104a 0x159410e40418bfe 0x3a4025881f07d6))) (q (q (w 0x20d441284c9081a 0x89a025c0231036 0x5a4551818108e2 0x208c020804b0e42) (w 0x17cc1548825106a 0xbc00380430bfe 0x20f416680b68083 0x8c3c4883f109e)) (q (w 0x1be0c682268097 0x11c414482110225 0x5f44d5875900de 0x22ac44e821308a2) (w 0xbc02189b90f46 0x17fc025804104de 0x7b2042c0070be6 0x11c424d872110f2))))) (q (q (q (q (w 0x113c3b6874700de 0x1e4444687bd0076 0xee13782a9111e 0x24b2043c4c9086d) (w 0x1d2439086830506 0x10fc227818b0cee 0x21401d80870f26 0x17fc2f982a90096)) (q (w 0x1c01780430a8e 0x2e0201dc04104de 0x2a8c2ad84710066 0xa441e8721014e) (w 0xa6154883f109e 0x89c23581ad01f5 0x118a025c0330b56 0x1dac10882cf048a))) (q (q (w 0x11c424d825f0eb2 0x12e45589b90096 0x1bac07482450eb9 0x156c11e81791702) (w 0x12c39080a70012 0x10413782a9113a 0x17fc021803b0052 0x8c01780070be6)) (q (w 0x184c00c86c68013 0xfec238849b0a0a 0x12e0bd8035044e 0x1c840cb81790e8d) (w 0x10dc04389ab0096 0x89a025c3270552 0x7da042c1810936 0x97c0c9806b07c6)))) (q (q (q (w 0xcc1358221006a 0x1dbc091820302a6 0x27bc185827f03a2 0x55433b82ab0b26) (w 0xd6c35b870d0d06 0x2143a482cf0032 0x9bc2a389b90266 0x2343754019864e)) (q (w 0x29c2ad823d1702 0x12c44680190e42 0x10401d80290012 0x17cc01782a90046) (w 0x2600380430bfe 0x329417e82f707c9 0x11aa00cc9b90512 0xa624d80ed0b56))) (q (q (w 0x1c02181570f6d 0x5a004c009005e 0x20bc46c879d064e 0x5e2ff80cd0be6) (w 0x1c0c390849300e5 0x16433b841d0d06 0x5fc3bb84d10dbe 0x9bc154889711b2)) (q (w 0x5c06685ff105e 0x5e00380090be6 0x2e0415b855b037d 0x329415080330f6e) (w 0x26e4004829d0726 0xbc00380170a8e 0x126c04c40078756 0x1d4403f87748013)))))) (q (q (q (q (q (w 0x8c00a89c4802f 0xd600388cc805f 0x211a01dc0071185 0x20b2020c023000e) (w 0x543cd4043800e 0x8d2025c0070046 0x1c01185f502f2 0x28e4484405985a2)) (q (w 0x19cc33a86c3045e 0x27411181d115b2 0xb440218007006a 0x3bc0e940738082) (w 0x24240f783a5079e 0x245407b85b50a02 0x1b8c47886c3045e 0x1a1c345868d02aa))) (q (q (w 0x1cc122835f0d06 0x228c168826f0682 0x1ce00380410086 0x1842ba83e30b15) (w 0xa940e0813b03ee 0xc7c00b803d02f6 0x63c0aa868306b6 0x88c0e8810f15b2)) (q (w 0xd456383eb013a 0x1c28e802b12de 0xd241e9861a802f 0x130c0f2804d0a72) (w 0x1b0c48a8ccb03a2 0x1a1c345815511e2 0x54c10d82310d06 0x1642fa8017048a)))) (q (q (q (w 0xb4445180730e42 0x10401a809d0552 0x10c13780070a3a 0x1c468803b0096) (w 0xf634181e8802f 0xb4400380230469 0x5c025817f0bea 0xb8c00388d10082)) (q (w 0x2b641628c6e802f 0x14e41f281d10b9a 0x151c04e851d037e 0x34c01b886a809b) (w 0x1d1a01bc8250e7a 0x13454c867312aa 0x15d412f8721006e 0xbdc2fa83c516f2))) (q (q (w 0x31bc23883ad058a 0xe541f285cd14f6 0x14e429b81df03a2 0x27400382a90a3a) (w 0xd400b85470192 0xde201bc03b05c6 0x151c30c82370032 0x8c01b803b0192)) (q (w 0x5c01a809d0552 0x29cc08a8134802f 0x6cc1848493036e 0x662a380c9007e) (w 0x74446883af0a71 0x1a1c0aa88f115b2 0x147401d8add0d06 0xb444684037800e))))) (q (q (q (q (w 0x5c4698007006e 0xde0218041000e 0xfe003801711a5 0x5842388989155d) (w 0x20444a84c906c6 0x4fc0408894809b 0x1b0c0268a3300b3 0xa64341868b127e)) (q (w 0x13645188d105a2 0x23441a082d100b1 0x12c02687211146 0xaa40208043007e) (w 0x1c9a026c037000e 0x5fc53c8775076a 0x10419380170312 0x190c0038081112a))) (q (q (w 0x1a0c34286770e0a 0x10401f88d10532 0x1c01b80430096 0x126c0374037809a) (w 0x1aec0af835c807f 0x2401f82f7044e 0x4043a8892d0936 0x14742278b21014e)) (q (w 0xec01b85470192 0x1e6c00b88d3006a 0x1c4168023108e 0x10dc44a84d70102) (w 0x211c451882d010e 0xd4003802311a6 0x2601b803b002e 0x16c0a183d907b9)))) (q (q (q (w 0xac0148215035e 0xe40808ba50732 0x14745908537014e 0x10dc44a84c30102) (w 0x211c451882d010e 0x1c011800911a6 0xdc2a380c9002e 0x62004c0350076)) (q (w 0x147405384930066 0x10ec1d082d68033 0x1164305811108b6 0x1a1c35287050c7a) (w 0xc9c57086830d0a 0x1c843a882cf01a6 0x124c253828b0ad2 0x86c54983c908e2))) (q (q (w 0x8640e382450066 0x6435185bd1672 0x2ab44698847105a 0x176406485470012) (w 0xd400b803b006e 0x1e01182a9000e 0x4e412f86cb038d 0x5e00388128013)) (q (w 0x231402785ff112d 0x33446c882f0f3a 0xa646685f3002e 0x3f42be814d00b5) (w 0x3f42e4874b03f6 0x99c28e402b8296 0x1d2c0f080210d36 0x5c03b802b118a)))))))) (q (q (q (q (q (w 0x1e40da40178052 0xa603185c500f6 0xaa00bc0170885 0x3e402b40358afa) (w 0x88c37787a2806f 0x81450580ad011e 0x54c68b874b0062 0x1e1c00387850f42)) (q (w 0x8c00a87890846 0x1e4c271806d002e 0x8c00a818d032a 0x6d422f83ea8063) (w 0x1e0c0f38bb90376 0x8e403185c500ce 0x1e143a5801701e2 0x1f4c3d1403b800e))) (q (q (w 0x19c2f9868d0476 0x2424619879b0d8e 0x1e4c202803b051a 0x1e243c387a10322) (w 0x1e143a580310e2a 0x1b40038023002a 0x8ec03382e28077 0xd7c56e82450f46)) (q (w 0x1d2c01187890f0e 0x151201fc0070f0a 0x8cc1a786d10372 0x177409284cf0912) (w 0xc9c3f680ad099a 0x17fc3d1802f0f22 0x1e1c3d0879b0be6 0x8c00a87890f2a)))) (q (q (q (w 0x1a1c38288f11866 0x1ccc01f802f8d0a 0xc43c4803b0846 0xc6011801500da) (w 0x1e8c3c882451279 0x3542f985ff00a6 0x1e8400b8c330f36 0xc43ad806d0f12)) (q (w 0x1c01180150f0a 0x1ccc01786f88077 0x1e243c3803b0846 0x8c00a80310eb6) (w 0xbe003880e802b 0x4dc06385c700d1 0xa341008327083a 0x30c465889303c6))) (q (q (w 0xbc1d585f30bfe 0x1d4461882b1142 0x224c205828c8063 0x232c2ff80c30b62) (w 0xbc1d585f30a76 0xc403a88c3023a 0x2c3a018c107002a 0x17cc2ff889303c6)) (q (w 0xee461882b1142 0x4dc0cd80c708ad 0xe7c449840908da 0x1da42ff8327076e) (w 0xeac00285f31196 0x124c461882b005e 0x1d401d8015002e 0x159c2bf8510807f))))) (q (q (q (q (w 0xb141de84c30bde 0x80c0b980a508e2 0xfa420e8cd91112 0x232c2ff83271126) (w 0xeac2f980cf0a36 0xa34461882b0e9e 0xc400b8015007e 0xc63cc80750076)) (q (w 0x20b401dc2071819 0x834114874b0292 0x5c2a380070ffa 0x8c02387fe807f) (w 0x45c0ad4041800e 0x5c2a380070046 0x52401d851c8087 0x410682290e96))) (q (q (w 0x1c01f80410086 0x54000c0170a8e 0x8a41f2403b8062 0x55c01989330036) (w 0x94201fc017000e 0xca428b8811060a 0xb8c01f8a3506fa 0xec00b8547000e)) (q (w 0x228200ac031002a 0xc64d588450216 0x2284465808b0ee5 0x5e4146882b1192) (w 0xc201dc02f006a 0xc6011803b02f2 0x1d3c19385b311c1 0x211441588c91196)))) (q (q (q (w 0xc401780350046 0x22840f1810a8063 0x8c2f98031108a 0x2042018c8c3002a) (w 0xc1a01dc0070bfe 0x8e407a803f823e 0x8407e802b034a 0xec2ff851d14aa)) (q (w 0x5c01880150046 0x132c09781748087 0x1cec3b08487064a 0x1ff44048817100e) (w 0x6040bd82050e96 0x5400b800704ba 0x3fc646404b8082 0x13660e83270992))) (q (q (w 0x1014026813d1031 0x1ff44048719100e 0x12bc1ce404d800e 0x15742c78b51144e) (w 0x5ac2a582ed14aa 0xe1c00881590356 0x6f407982390b8a 0x5c1038267013e)) (w 0x13e3a5801503c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136904701329523),(1,15705309377),(2,15772082311),(3,1523767),(4,5111783787105498716785698864783475),(6,98967590600843),(7,1941675),(8,98967590600851),(9,7932924208294927843466),(10,13020643486),(11,1966266),(12,5111783787106199814674732801245299),(13,14564114486),(14,170978420654128),(15,623989487689375270816709279792),(16,8523413693229624975475),(17,1581242),(19,37783175050993862403883095),(20,8523269560997508202642),(21,7932937721841783554163),(22,1085494516138827890),(23,15436562614),(24,9150621011632555769971),(25,1121528813870317745),(26,69521315270121649077477491),(27,837770146676269171),(28,76171514199766513923932331),(29,14698365110),(30,226511274123320),(31,9150562447244609880232),(32,15503671360),(33,9150593987286012477555),(34,309512818472796393025531371546),(35,15503646784),(36,75264524655616365983866994),(37,74961924220795238963691665),(38,614085967375065221317027323969),(39,5030619483347809491758572199084147),(40,7969939298029527048278),(42,66498779238556251163148428),(46,4888617853996325480650741540986939),(47,66497856833785376934101137),(53,136904768463029),(56,940940819941223587256963137620),(60,10671480971),(64,1794162),(65,98968060395688),(73,16643981426),(74,871582634144947686614732644408),(75,36573216069578322816000014),(79,571986937915114554884334076019),(80,1121496924475826326),(87,972895730300936330),(88,1884274),(94,76170960720874303482224666),(96,8523359635189951357043),(98,14429937823),(101,37783211917445566571151389),(108,64987548226604016281632883),(109,1884347),(111,1040432129908039794),(112,114852565094406982325723196),(114,1040451923734741107),(116,1135012671697158205),(123,203417369485362),(128,15503515783),(129,623991301078077671164384911410),(134,11476983951),(141,1121514516997644435),(147,3394610782210705563670),(152,11409670183),(154,41875732783973081597015271591294189683),(156,9298280541962410467443),(159,37782510941183410327478328),(163,132506722082989),(164,1121498574078943347),(167,12214747190),(168,123707273224246),(169,16174686353),(170,3383607),(171,16174686381),(172,132503232209073),(174,132504104640691),(179,1859771),(182,8892204436974610931858),(183,284754017687187867269845041178),(184,69521204589664903401562266),(187,127008761233591),(206,869298644482130088),(208,70730683807090447654051955),(210,1040449723772100767),(213,132503433461929),(215,67706930164301651246252182),(216,873790146729820294),(222,74960558977053760920043654),(224,873797843311214726),(226,7626810007714493832351594782195768),(229,1121502422503915692),(230,851283145722757277),(235,1085473625686319257),(236,1040455771018895529),(238,132506654687401),(240,8523233532200489115763),(241,1135033564565086301),(243,86871284777103),(245,8892172917275649982630),(249,3874140543242767532066),(250,106115557187752),(251,66497856869814173953056908),(252,127008761053319),(254,101716906524814),(259,132506923147430),(260,873801143523885190),(261,1532018),(267,1085497268072366281),(268,1085491219483205826),(274,623994626214435982846222237835),(277,9150449851754554531870),(278,1121523313090486425),(284,127005875413142),(287,76170813119843491595878487),(306,9187564032779745771693),(307,129203757637771),(309,11409866894),(315,1013393482733314071),(320,3209985700643714883598),(322,819754100241612915),(326,14362820694),(329,132502762373262),(330,11812552846),(345,1414224295265525810),(346,1121499123901980838),(347,1121523312889266344),(348,64987511238522682488291475),(352,8597025012095827361942),(356,127558852591799),(369,2072690),(372,129361814882671981649944602),(376,69822218266651494795665434),(384,1116998273120780440),(416,1117021365481447511),(417,139104932995265),(425,842273747646120104),(432,869298094323687600),(437,2398328957551734112270),(441,873778601589293190),(450,98967590625448),(452,8892371098751817441474),(455,1013431425616593053),(461,1135043461982560371),(462,117661167575174),(469,1925234),(473,1135044009322422387),(476,16644530296),(477,98967590600871),(493,9298244509318174343337),(498,9187564043223227007144),(501,127008761372807),(517,309520072913274905323253260317),(519,127005942538418),(523,1035951073960067161),(531,37783396492986988307562525),(544,203417369329699),(548,74961333740315296645193758),(639,1008927826593251472),(644,36574286205931623916429337),(654,15705333875),(663,963870386419859479),(697,15772115115),(738,127005875388566),(741,1121528813870252205),(747,1121528813870080169),(753,12550758539),(754,11843201539279130247199),(766,851280397144834163),(820,571996609764109550677930729494),(827,3383611),(838,3547457),(841,116010826260627),(858,3514715),(865,3514721),(866,1116972981198831736),(869,972895731307700371),(874,1085495067505336465),(880,37783396492986989851140125),(881,3383667),(888,968382784086392978),(896,950359589014364275),(898,3416445),(912,14362787926),(930,1441218405574606903),(933,15503646887),(979,16174817457),(1014,14020088512500852293692),(1083,1085489020795371696),(1087,6973711533059362496566),(1144,3449209),(1146,72846488431799449416114232),(1150,4464634536726706651192),(1177,16174686377),(1195,1035946125889290374),(1221,864793938631483456),(1223,1135035759427330109),(1225,2398328957551734079502),(1226,9150666051479267647654),(1249,1116998272919207993),(1250,9298275992726473170974),(1253,4464580488031405129753),(1256,1044962122311319752),(1259,9187564043226314358984),(1275,1693481561116835896),(1303,2066283061724846407694),(1305,1117021360649674841),(1322,1085494518957400233),(1328,4612122915974116999197),(1340,1135035759427559515),(1366,9298244509318174744777),(1368,127005875323022),(1380,37783396492985339442855992),(1393,5276061572045281157142),(1397,1085473625619234989),(1406,12765561280206010277917),(1433,6973711525362110013470),(1434,864790096045736000),(1436,9298244509318241452204),(1441,4464634536726975152184),(1442,1040455773099180166),(1461,56826413423925238221193367),(1465,1044962120163614886),(1470,12550774955),(1487,1117015867252736089),(1488,9298280541963685331113),(1503,4612208486566060294173),(1534,11812520078),(1550,9150404784419448447030),(1575,132504104698040),(1583,873795096142897298),(1590,1040455773099180175),(1591,1121530463808970936),(1594,11812552870),(1610,1121528813870096557),(1614,12282306727),(1646,9150666051479267631272),(1650,9298244509318174482601),(1675,127005942538416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3642358239007d 0x14fc01080fd034a 0x1d2c027851d14aa 0x104021804b009a) (w 0x5c01880150046 0x8c02088448043 0x11fc56488ca8063 0xa342f9832505ba)) (q (w 0x230c41587730e9e 0xec0bf8185006a 0xd601880150042 0x36407e850f08d5) (w 0x684469882d00ba 0x17fc2fa838901ca 0x5c01080350e96 0xd601880150076))) (q (q (w 0xd601a85ff11a1 0x5201dc239060d 0x270a01fc02102fe 0x2efc20c841d00a2) (w 0x206460e84d10dc2 0x201c40887610be6 0x1c01187fd0036 0x1124146401b8062)) (q (w 0x1b845df8269083a 0x232c2d984d1084e 0x20ac44987730be6 0xb145df40439186) (w 0x20d404f85b309a2 0x208c3b185f304ce 0x540f08031105a 0xacc0d5404b8e96)))) (q (q (q (w 0x1a0c00882690cee 0x3cc1ad82390b8a 0x3a404f81bd058a 0x8c2f9820704ce) (w 0x10c025874b03c2 0x5400d81650062 0x12e00b8035007e 0x3f40d281850075)) (q (w 0x12c28e81a114aa 0x594011801b0086 0x5401a80170042 0x1b1200dc03f0062) (w 0x1d2c178826701e6 0x226c192812f000a 0x20cc40b88d11192 0xc401f801b0ef6))) (q (q (w 0x1601a8015000e 0x1a4c00885e7028d 0x46c09d800902e2 0x3f4015813912ae) (w 0xdc46185f30292 0x1400b8001005e 0x105c0134009802a 0x224c0bc8009051a)) (q (w 0x17cc2ff81e31196 0x5fc00088a11186 0xba004c005002a 0x17fc081401b8002) (w 0x28413488c30be6 0x2400d822d01d6 0x8b44508015000a 0x54002801b030a))))) (q (q (q (q (w 0x255c05981ae8043 0xdc01180fd0056 0x17cc2ff823e804f 0x9c14688c3082e) (w 0x54004801b09f6 0x864508021000a 0x1b2c008821904c9 0x5c01584930236)) (q (w 0x1400a801b0292 0x3cc03c81b08023 0x9141748c75052a 0x2bf410180450d6a) (w 0x1074268812f02de 0x17cc2ff88cb1126 0x1dcc41588c3064a 0x2400d80370062))) (q (q (w 0x441468015000a 0x600280010042 0x40a740058162 0x40404009800e) (w 0x3ac519813e8023 0x225445188d3105a 0x11c1d58029058a 0x4171802d01be)) (q (w 0x540048017000a 0x104002401b8022 0x540bf801a8043 0xb2423f89f6804f) (w 0xe743a8828d11e2 0x3e407580fd0d0e 0xb14014809306b6 0xeac556802d01be)))) (q (q (q (w 0x9c07480210036 0x5c002800105c6 0x6e01180150012 0x1d2c177816d056d) (w 0x124002802d01be 0x400a83ab0022 0x600480170036 0xdd41bd817710c5)) (q (w 0x600080071006 0x9ec00040058c06 0x2619e8000800f 0x2008c6010001) (w 0x51400040158ae6 0x6e18d8000802f 0x2010c1410001 0xc7400040238bee))) (q (q (w 0xa61058000804f 0x2015c3170001 0x178c000402d96fa 0xc618c8000805f) (w 0x201ac3150001 0x262c0004037867e 0xfe37880008077 0x2020cb6b0001)) (q (w 0xd4c000404396e6 0x1260ce8000808b 0x2025c1670001 0x2bac000404d9666) (w 0x1462eb8000809f 0x2029c1cd0001 0xad4000405790fe 0x16e0f5800080b3)))))) (q (q (q (q (q (w 0x202ec1f50001 0xee400040638582 0x1a6104800080cf 0x2036c0c50001) (w 0x36c000406f8182 0xbbc64e80588003 0x1d6168836a80e7 0x2e840e58049189d)) (q (w 0x840e040498f4e 0xb9402c4077802e 0x1cc016810d070a 0x17f41b0828480f3) (w 0x1261a1804880f7 0x1fe01b80090775 0xa040c0111199 0xf8c0b140038822))) (q (q (w 0x2160d1841309fe 0x204446889cb0ea1 0x21428780af0e42 0x79c5fe81d10a66) (w 0x162c0fc80690006 0x15042a4829f001e 0x17459c836903ae 0x8c67287a7070a)) (q (w 0xbc01680810002 0xd6a001c0150a3a 0x24cc1ed40858bca 0x234c53c87ec810f) (w 0x1d143428705112a 0x3844694089908e 0x1a1438288a3112a 0x182045c8470e8a)))) (q (q (q (w 0xc040fb82a70736 0x2fc0ca8191071e 0x22e0458810811b 0x54469409191a2) (w 0x177422081f28127 0x1b8c478841906be 0x1af436082b90d1a 0x12142818a330d8e)) (q (w 0x228c44a84c911fa 0x16cc19888f507f6 0x8c04383850516 0x41f58069005a) (w 0xb4404980150a3a 0x85c04688470122 0x2fc017802b001e 0x1a40168087070a))) (q (q (w 0x1474011800507d6 0x5400180010102 0x23600a881080d3 0x54046806911a1) (w 0x2364c7808880d3 0x140348091908e 0x234400a80030046 0x228a034c0151022)) (q (w 0x71437d86c3012a 0x152049c84705a2 0x23d4204821900c2 0x65446985b3108e) (w 0x1560c8838f1386 0x1c8402a80931021 0x211c046881080ab 0x27442a088d100aa))))) (q (q (q (q (w 0x3c015821700d2 0x8c0438385000a 0xbc01680810002 0xc400180150a3a) (w 0x3403e826a8007 0xdc03f8009032a 0x340448810801b 0x41f5831f0116)) (q (w 0x77402e88d10a3a 0x2b8c59a400d8002 0x2406e824504d6 0xdc029807f009a) (w 0x49a004c31f00ae 0x1d9441e803b09a2 0x4c2007c005109e 0xb4404b808500ca))) (q (q (w 0x102a007c0dd001e 0x20644038761183a 0x3e002800f0ffe 0x1e8c4e280cb0eb5) (w 0xae3c4822b0f22 0x24015800f11a1 0xc7c02e800d0e42 0x7740118027000a)) (q (w 0x4400180010102 0xc0c0cc81e68013 0x1740ae829506d2 0x2040ee87a700f6) (w 0x17a006c0030002 0xa4c235807d10ee 0x564020800b0152 0x77414287010106)))) (q (q (q (w 0x31c517400b8002 0xa541128065007e 0x3dc2408070801f 0x1b8c38286c31686) (w 0x1a1434584c90b66 0x228c44a88d30d06 0xb44007824506be 0x211a015c8471022)) (q (w 0x3c1568245003a 0x6440a889c304ee 0x3c01588d0801f 0x72400381c10f36) (w 0xd413480230016 0xc006800507d6 0x4428e80090002 0x23446840078102))) (q (q (w 0x1c005c8471022 0x2400680050046 0xb4414040078022 0x55401e8294801f) (w 0xb4451782ad00ca 0x211c3cd881101ba 0x34003872111a2 0x44001800904d2)) (q (w 0x1e00d80038052 0x228c1a082d114c1 0x2044468884711a6 0x2ac059846e8013) (w 0x6e03e8372801b 0x24400ec08f0da9 0xa5463a800d0a66 0x360008c5f0042))))))) (q (q (q (q (w 0x14cc2978b9f0cd1 0x740cc819f058a 0x31d40ee805d189e 0x1e6a00ec29500ce) (w 0x1c8400e8847001e 0x19c0f38811001a 0xa5462f81d100ca 0x1c001800118ea)) (q (w 0x14008851d0102 0x1d4408400d8046 0x9ac423806500ce 0x8400b801b0202) (w 0x1e9c0a9879b0016 0x14011800d048a 0x48c00080810022 0xe01480070006))) (q (q (w 0x33744ca81d91a2d 0x4001804b0e96 0x940098b44800f 0x14e40bb804500c6) (w 0xb4017851d14aa 0xc003874b002a 0x160447a400b8002 0x264c29c89c50b06)) (q (w 0x103c06382c50096 0x19403382450b8a 0x2c5588c7500b6 0x1c011874b008e) (w 0xe01480010006 0x4d402080ab18bd 0x32540ab83b313ae 0xe402883e50b96)))) (q (q (q (w 0x4401180290a3a 0xa5c63740078002 0x2f43cd400b8536 0x48c03b8019003e) (w 0xcc238800b004e 0x1ac59c8049048a 0xe408080070392 0x4428e80050086)) (q (w 0x8c04080290a8e 0xf92005c0010006 0x1e463a808102ae 0x1cc02c82e503fa) (w 0x4001800b0e96 0x13c0c183028007 0x72400381c30006 0x5e43ba400b8102))) (q (q (w 0x14243a881850012 0x204446988950b66 0x8c3908011000a 0x1c005806d00ce) (w 0x1b4000806f0392 0x1601480810006 0x2ac4008851d18d9 0xc036806f005a)) (q (w 0xa400080050e96 0x400888668003 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h39 h55 h59 h80 h95 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),(R u39 Z2016 39),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R Z350 u103 103),(R Z4118 u51 51),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1277,Z2235,Z3613⟩,⟨Z559,Z1443,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3868⟩,⟨(R u80 Z808 80),(R u98 Z1730 98),Z2898,Z3962⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1087 18),Z2086,Z3319⟩,⟨⟨(R u1 Z423 1),(R Z4135 u51 51),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1329 82),Z2265,Z3697⟩,⟨Z615,Z1501,(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨(R u80 Z824 80),(R u34 Z1803 34),(R u125 Z2945 125),Z3979⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4071,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3439⟩,⟨⟨Z504,Z4152,Z504,Z504⟩,(R (R Z1392 u95 95) u123 123),(R Z2324 u111 111),Z3760⟩,⟨Z650,Z1538,Z2647,Z3926⟩,⟨(R u82 Z903 82),(R u39 Z1867 39),Z2989,Z3999⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4091 u51 51),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1226,Z2200,Z3521⟩,⟨Z536,Z1421,Z2359,Z3830⟩,⟨(R u80 Z709 80),Z1643,Z2736,Z3944⟩,⟨Z963,(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64),(R Z4019 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1052,Z2051,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4122,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1287,Z2243,Z3617⟩,⟨Z574,Z1447,Z2472,Z3876⟩,⟨(R u80 Z812 80),(R u98 Z1736 98),(R Z2908 u119 119),Z3966⟩⟩,⟨⟨⟨Z139,Z4058,Z139,Z139⟩,(R u82 Z1103 82),Z2094,Z3328⟩,⟨⟨(R u65 Z440 65),Z4139,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,Z2269,Z3719⟩,⟨Z624,Z1506,(R u98 (R u82 Z2583 82) 98),(R Z3914 u56 56)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1824,(R u125 Z2956 125),Z3983⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4075 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1199,(R u98 Z2154 98),Z3462⟩,⟨⟨Z513,(R Z4156 u51 51),Z513,Z513⟩,Z1397,Z2332,Z3765⟩,⟨Z654,Z1545,Z2679,Z3931⟩,⟨(R u82 Z910 82),Z1905,Z2995,(R Z4007 u53 53)⟩⟩,⟨⟨⟨(R u39 Z304 39),(R Z4095 u56 56),(R u39 Z304 39),(R u39 Z304 39)⟩,Z1235,(R Z2218 u111 111),Z3553⟩,⟨Z543,Z1426,Z2370,Z3840⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),Z2753,Z3948⟩,⟨Z967,(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128),(R Z4024 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4045 u53 53),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,Z2057,(R u125 Z3208 125)⟩,⟨⟨(R u80 Z394 80),Z4126,(R u80 Z394 80),(R u80 Z394 80)⟩,(R u18 Z1299 18),Z2254,Z3632⟩,⟨(R Z590 u16 16),(R (R Z1473 u31 31) u61 61),(R (R Z2482 u111 111) u128 128),Z3895⟩,⟨(R u80 Z816 80),(R u98 Z1742 98),Z2912,Z3971⟩⟩,⟨⟨⟨Z161,Z4062,Z161,Z161⟩,(R u82 Z1114 82),Z2112,Z3380⟩,⟨⟨(R u65 Z449 65),(R Z4144 u53 53),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1367 u31 31) u59 59),Z2276,Z3735⟩,⟨Z630,Z1515,Z2624,Z3918⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z2965,Z3987⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4081,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1212,(R u98 Z2161 98),Z3467⟩,⟨⟨Z520,(R Z4160 u53 53),Z520,Z520⟩,Z1401,Z2339,Z3794⟩,⟨Z659,Z1551,Z2690,(R Z3935 u53 53)⟩,⟨Z917,(R u34 Z1917 34),Z3012,Z4011⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4099,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1256,Z2223,Z3575⟩,⟨Z548,Z1430,Z2376,Z3854⟩,⟨(R u80 Z751 80),(R u34 (R u1 Z1668 1) 34),Z2782,Z3954⟩,⟨(R u18 Z981 18),(R u55 (R u39 Z1968 39) 55),(R u127 (R u125 Z3151 125) 127),(R (R Z4028 u23 23) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1074,Z2064,Z3222⟩,⟨⟨(R u1 Z408 1),Z4130,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1319 82),Z2258,Z3641⟩,⟨(R u80 Z604 80),(R u125 Z1491 125),Z2537,Z3901⟩,⟨(R u80 Z820 80),Z1780,(R (R Z2935 u59 59) u61 61),(R Z3975 u51 51)⟩⟩,⟨⟨⟨Z194,Z4066,Z194,Z194⟩,Z1161,(R u34 Z2122 34),Z3417⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,Z1381,(R (R Z2297 u47 47) u61 61),Z3745⟩,⟨Z638,Z1529,(R (R Z2642 u119 119) u123 123),(R Z3922 u23 23)⟩,⟨(R u18 Z890 18),(R u98 Z1840 98),Z2971,Z3995⟩⟩,⟨⟨⟨Z261,Z4085,Z261,Z261⟩,Z1217,(R (R Z2193 u47 47) u59 59),Z3493⟩,⟨⟨Z529,(R Z4164 u56 56),Z529,Z529⟩,Z1407,Z2351,Z3813⟩,⟨Z670,(R (R Z1628 u31 31) u64 64),Z2699,Z3939⟩,⟨Z952,(R u98 Z1932 98),Z3071,Z4015⟩⟩,⟨⟨⟨Z340,Z4114,Z340,Z340⟩,Z1265,Z2229,Z3591⟩,⟨Z555,Z1438,Z2380,Z3861⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1694 65) 98),Z2795,Z3958⟩,⟨(R u82 Z998 82),(R (R u39 Z1980 39) u47 47),(R u127 (R u125 Z3161 125) 127),(R Z4032 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4037,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u39 Z2018 39),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R Z351 u103 103),(R Z4119 u53 53),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1282,Z2239,Z3614⟩,⟨Z560,Z1444,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3873⟩,⟨(R u80 Z809 80),(R u98 Z1731 98),Z2904,(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z2088,Z3323⟩,⟨⟨(R u1 Z424 1),(R Z4136 u53 53),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1331 82),Z2266,Z3703⟩,⟨Z618,Z1502,(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨(R u80 Z825 80),(R u34 Z1810 34),Z2946,Z3980⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4072,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3452⟩,⟨⟨(R Z507 u66 66),(R (R Z4153 u51 51) u53 53),(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1393 u95 95) u123 123),Z2329,Z3762⟩,⟨Z651,Z1539,Z2667,Z3927⟩,⟨(R u82 Z906 82),(R Z1899 u103 103),Z2991,Z4000⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4092 u51 51),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1228,Z2205,Z3524⟩,⟨Z539,Z1423,Z2367,Z3833⟩,⟨Z722,(R u80 Z1644 80),(R u125 Z2743 125),Z3945⟩,⟨Z964,(R u98 Z1944 98),Z3111,(R Z4020 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4042,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,Z2053,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4123,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1288,Z2250,Z3618⟩,⟨(R Z587 u16 16),(R (R Z1469 u31 31) u61 61),(R u80 Z2474 80),Z3878⟩,⟨(R u80 Z813 80),(R u98 Z1737 98),(R (R Z2909 u119 119) u128 128),Z3967⟩⟩,⟨⟨⟨Z146,(R Z4059 u51 51),Z146,Z146⟩,(R u82 Z1107 82),Z2102,Z3333⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1363 u31 31) u59 59),Z2270,Z3722⟩,⟨Z626,Z1509,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R u125 Z2957 125),Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1205 u23 23) u56 56),(R u98 Z2157 98),Z3463⟩,⟨⟨Z517,(R Z4157 u51 51),Z517,Z517⟩,Z1398,Z2333,Z3769⟩,⟨Z656,Z1546,Z2680,Z3932⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z3003,(R Z4008 u53 53)⟩⟩,⟨⟨⟨(R u39 Z307 39),(R Z4096 u56 56),(R u39 Z307 39),(R u39 Z307 39)⟩,Z1236,(R (R Z2219 u111 111) u123 123),Z3564⟩,⟨Z544,Z1427,Z2371,Z3841⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1659,Z2773,Z3950⟩,⟨Z970,Z1955,(R (R Z3119 u123 123) u128 128),(R Z4025 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4046 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1070,(R Z2059 u103 103),(R u125 Z3211 125)⟩,⟨⟨(R u80 Z396 80),(R Z4127 u51 51),(R u80 Z396 80),(R u80 Z396 80)⟩,(R u18 Z1303 18),Z2255,Z3633⟩,⟨(R u80 Z592 80),Z1478,Z2488,Z3896⟩,⟨(R u80 Z817 80),(R u98 (R Z1745 u66 66) 98),Z2922,Z3972⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4063,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),Z2114,Z3395⟩,⟨⟨(R u65 Z450 65),(R Z4145 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1369,Z2281,Z3737⟩,⟨Z632,Z1516,Z2630,Z3919⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z2966,Z3988⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4082,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1213,(R u98 Z2163 98),Z3488⟩,⟨⟨Z522,(R Z4161 u53 53),Z522,Z522⟩,Z1403,Z2341,Z3799⟩,⟨Z667,Z1552,Z2691,(R Z3936 u56 56)⟩,⟨(R (R Z940 u23 23) u51 51),(R u34 Z1918 34),Z3015,Z4012⟩⟩,⟨⟨⟨Z329,Z4100,Z329,Z329⟩,Z1259,Z2224,Z3578⟩,⟨Z550,Z1432,Z2377,Z3858⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1669 1) 34),Z2783,(R Z3955 u51 51)⟩,⟨(R u18 Z983 18),(R u55 (R u39 Z1970 39) 55),(R u127 (R u125 Z3152 125) 127),(R (R Z4029 u23 23) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),Z2070,(R Z3229 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),Z2259,Z3656⟩,⟨Z607,(R u125 Z1493 125),Z2538,Z3902⟩,⟨(R u80 Z821 80),Z1792,(R (R Z2938 u59 59) u61 61),(R Z3976 u53 53)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4068,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1167,(R u34 Z2125 34),Z3424⟩,⟨⟨Z471,Z4149,Z471,Z471⟩,(R Z1388 u95 95),(R (R Z2299 u47 47) u61 61),Z3756⟩,⟨Z645,Z1530,(R Z2643 u119 119),Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),Z2972,Z3996⟩⟩,⟨⟨⟨Z262,Z4086,Z262,Z262⟩,Z1218,(R (R Z2195 u47 47) u59 59),Z3496⟩,⟨⟨Z530,Z4165,Z530,Z530⟩,Z1412,Z2356,Z3816⟩,⟨Z671,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u125 Z2731 125),Z3940⟩,⟨Z960,(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),Z4016⟩⟩,⟨⟨⟨Z343,Z4115,Z343,Z343⟩,Z1267,Z2230,Z3593⟩,⟨Z556,Z1439,Z2435,Z3863⟩,⟨(R u80 Z805 80),(R u98 (R u65 Z1695 65) 98),Z2801,Z3959⟩,⟨(R u82 Z1000 82),Z2011,(R u127 (R u125 Z3162 125) 127),(R Z4033 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1046 u23 23) u53 53),(R u39 Z2020 39),(R u125 Z3175 125)⟩,⟨⟨Z353,(R Z4120 u56 56),Z353,Z353⟩,Z1285,Z2240,Z3615⟩,⟨Z562,Z1445,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3874⟩,⟨(R u80 Z810 80),(R u98 Z1732 98),(R (R Z2906 u119 119) u128 128),Z3964⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z2091,Z3325⟩,⟨⟨(R u1 Z426 1),(R Z4137 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),Z2267,Z3716⟩,⟨Z621,Z1503,(R u34 (R u18 Z2561 18) 34),(R Z3912 u51 51)⟩,⟨(R u80 Z828 80),(R u34 Z1811 34),Z2948,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4073 u51 51),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,(R u98 Z2151 98),Z3456⟩,⟨⟨(R Z511 u66 66),(R (R Z4154 u51 51) u56 56),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1394,Z2330,Z3763⟩,⟨Z652,Z1540,(R (R Z2670 u51 51) u56 56),Z3929⟩,⟨(R u82 Z907 82),(R Z1900 u103 103),Z2992,(R Z4005 u51 51)⟩⟩,⟨⟨⟨Z300,(R Z4093 u53 53),Z300,Z300⟩,Z1229,Z2211,Z3525⟩,⟨Z541,Z1424,Z2368,Z3835⟩,⟨Z724,(R u80 Z1646 80),(R u125 Z2744 125),Z3946⟩,⟨Z965,(R u98 Z1948 98),Z3112,(R Z4021 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4043,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1063,Z2054,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u80 Z387 80),Z4124,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1290 18),Z2252,Z3619⟩,⟨(R Z588 u16 16),(R (R Z1470 u31 31) u61 61),(R u80 Z2476 80),Z3879⟩,⟨(R u80 Z814 80),(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),Z3968⟩⟩,⟨⟨⟨Z158,(R Z4060 u53 53),Z158,Z158⟩,(R u82 Z1109 82),Z2103,Z3337⟩,⟨⟨(R u65 Z446 65),(R Z4142 u51 51),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1364 u31 31) u59 59),Z2271,Z3724⟩,⟨Z627,Z1510,(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2958,Z3985⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4077,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1210,(R u98 Z2158 98),Z3464⟩,⟨⟨Z518,(R (R Z4158 u53 53) u56 56),Z518,Z518⟩,Z1399,Z2335,Z3773⟩,⟨Z657,Z1549,Z2681,Z3933⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),Z3004,(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4097,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1239,(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨Z545,Z1428,Z2374,Z3848⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R (R Z2776 u53 53) u56 56),Z3951⟩,⟨(R u18 Z971 18),(R u55 (R u39 Z1961 39) 55),(R (R Z3120 u123 123) u128 128),(R Z4026 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4047,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1071,(R Z2061 u103 103),(R u125 Z3212 125)⟩,⟨⟨Z402,(R Z4128 u53 53),Z402,Z402⟩,Z1311,Z2256,Z3635⟩,⟨(R u80 Z597 80),(R u125 Z1480 125),(R (R Z2511 u51 51) u53 53),Z3897⟩,⟨(R u80 Z818 80),Z1746,(R (R Z2933 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4064,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),Z2115,Z3399⟩,⟨⟨(R u65 Z452 65),(R Z4146 u56 56),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1370,Z2283,Z3739⟩,⟨Z633,Z1527,Z2636,Z3920⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),Z2968,Z3991⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4083,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1215,Z2170,Z3489⟩,⟨⟨Z524,(R Z4162 u56 56),Z524,Z524⟩,Z1404,Z2343,Z3800⟩,⟨Z668,Z1606,Z2696,Z3937⟩,⟨Z948,(R u34 Z1922 34),Z3016,Z4013⟩⟩,⟨⟨⟨Z332,Z4101,Z332,Z332⟩,Z1262,Z2226,Z3579⟩,⟨Z551,Z1433,Z2378,Z3859⟩,⟨(R u80 Z755 80),(R u98 (R u65 Z1689 65) 98),Z2793,(R Z3956 u53 53)⟩,⟨(R u18 Z985 18),(R u55 (R u39 Z1974 39) 55),(R u127 (R u125 Z3153 125) 127),(R (R Z4030 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1082 18),Z2076,Z3317⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1325 82),Z2261,Z3680⟩,⟨(R u80 Z609 80),(R Z1494 u95 95),Z2539,Z3903⟩,⟨(R u80 Z822 80),(R Z1794 u103 103),(R u125 Z2943 125),(R Z3977 u56 56)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4069,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3434⟩,⟨⟨(R Z484 u2 2),Z4150,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3758⟩,⟨Z646,Z1532,(R (R Z2645 u119 119) u123 123),Z3924⟩,⟨(R u82 Z901 82),Z1852,Z2977,Z3997⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4087,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1223,(R (R Z2196 u47 47) u59 59),Z3498⟩,⟨⟨Z531,Z4166,Z531,Z531⟩,Z1413,Z2357,Z3817⟩,⟨(R Z694 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2733,Z3942⟩,⟨Z961,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R Z348 u103 103),Z4116,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1273,Z2231,Z3595⟩,⟨Z557,Z1440,(R (R Z2456 u47 47) u64 64),Z3864⟩,⟨(R u80 Z806 80),(R u34 Z1719 34),Z2804,Z3960⟩,⟨(R u82 Z1007 82),(R u39 Z2013 39),(R u127 (R u125 Z3163 125) 127),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,Z2029,Z3177⟩,⟨⟨(R Z377 u16 16),Z4121,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1286,Z2242,Z3616⟩,⟨Z565,Z1446,(R (R Z2461 u16 16) u64 64),Z3875⟩,⟨(R u80 Z811 80),(R u98 Z1735 98),(R (R Z2907 u119 119) u128 128),Z3965⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1095 18),Z2093,Z3327⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1337,Z2268,Z3718⟩,⟨Z622,Z1504,(R u98 (R u82 Z2577 82) 98),(R Z3913 u53 53)⟩,⟨(R u80 Z829 80),(R u34 Z1813 34),(R u125 Z2955 125),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4074 u53 53),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1196,(R u98 Z2152 98),Z3460⟩,⟨⟨Z512,(R Z4155 u51 51),Z512,Z512⟩,Z1395,Z2331,Z3764⟩,⟨Z653,Z1541,Z2678,Z3930⟩,⟨(R u82 Z909 82),(R Z1901 u103 103),Z2994,(R Z4006 u51 51)⟩⟩,⟨⟨⟨Z302,(R Z4094 u53 53),Z302,Z302⟩,Z1234,(R (R Z2217 u111 111) u123 123),Z3546⟩,⟨Z542,Z1425,Z2369,Z3837⟩,⟨(R (R Z746 u16 16) u47 47),(R u80 Z1649 80),(R Z2749 u119 119),Z3947⟩,⟨Z966,(R u98 Z1949 98),Z3117,(R Z4023 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4044 u51 51),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1064,Z2056,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u80 Z388 80),Z4125,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u18 Z1293 18),Z2253,Z3620⟩,⟨Z589,(R (R Z1471 u31 31) u61 61),(R u80 Z2479 80),Z3881⟩,⟨(R u80 Z815 80),(R u98 Z1740 98),(R Z2911 u128 128),Z3970⟩⟩,⟨⟨⟨Z159,(R Z4061 u56 56),Z159,Z159⟩,(R u82 Z1113 82),Z2106,Z3339⟩,⟨⟨(R u65 Z447 65),(R Z4143 u53 53),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1366 u31 31) u59 59),Z2275,Z3733⟩,⟨Z628,Z1513,Z2623,Z3917⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R Z2962 u123 123),Z3986⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4078,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1211,(R u98 Z2160 98),Z3465⟩,⟨⟨Z519,(R Z4159 u53 53),Z519,Z519⟩,Z1400,Z2337,Z3774⟩,⟨Z658,Z1550,Z2682,(R Z3934 u51 51)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),Z3007,(R Z4010 u56 56)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4098,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨Z546,Z1429,Z2375,Z3849⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2781,Z3952⟩,⟨(R u18 Z974 18),(R u55 (R u39 Z1964 39) 55),(R (R Z3122 u123 123) u128 128),(R Z4027 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1072,(R Z2062 u103 103),Z3221⟩,⟨⟨Z406,(R Z4129 u56 56),Z406,Z406⟩,(R u82 Z1316 82),Z2257,Z3639⟩,⟨(R u80 Z598 80),(R u125 Z1482 125),Z2525,(R Z3900 u23 23)⟩,⟨(R u80 Z819 80),(R u39 Z1751 39),(R (R Z2934 u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4065,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1156,Z2117,Z3415⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,Z1375,Z2294,Z3741⟩,⟨Z634,Z1528,(R (R Z2641 u119 119) u123 123),Z3921⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z2969,Z3992⟩⟩,⟨⟨⟨Z244,Z4084,Z244,Z244⟩,Z1216,(R (R Z2191 u47 47) u59 59),Z3491⟩,⟨⟨Z525,(R Z4163 u56 56),Z525,Z525⟩,Z1406,Z2345,Z3810⟩,⟨Z669,Z1617,Z2697,Z3938⟩,⟨Z950,(R u34 Z1924 34),Z3017,Z4014⟩⟩,⟨⟨⟨Z334,Z4102,Z334,Z334⟩,Z1264,Z2228,Z3589⟩,⟨Z554,Z1436,Z2379,Z3860⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),Z2794,(R Z3957 u56 56)⟩,⟨(R u82 Z997 82),(R u55 (R u39 Z1977 39) 55),(R u127 (R u125 Z3154 125) 127),(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4052,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),Z2083,Z3318⟩,⟨⟨(R u1 Z421 1),Z4133,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1328 82),Z2262,Z3684⟩,⟨(R u80 Z610 80),Z1500,(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨(R u80 Z823 80),(R Z1795 u103 103),(R u125 Z2944 125),Z3978⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4070,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),Z3437⟩,⟨⟨Z491,Z4151,Z491,Z491⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3759⟩,⟨Z647,Z1534,(R (R Z2646 u119 119) u123 123),Z3925⟩,⟨(R u82 Z902 82),(R u39 Z1854 39),Z2978,Z3998⟩⟩,⟨⟨⟨Z287,Z4090,Z287,Z287⟩,Z1224,Z2198,Z3505⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,Z1414,Z2358,Z3823⟩,⟨(R Z695 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u125 Z2735 125),(R Z3943 u23 23)⟩,⟨Z962,(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R Z349 u103 103),Z4117,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1274,Z2233,Z3596⟩,⟨Z558,Z1441,(R (R Z2457 u16 16) u47 47),Z3866⟩,⟨(R u80 Z807 80),(R u34 (R Z1729 u2 2) 34),Z2897,Z3961⟩,⟨(R u82 Z1009 82),(R u39 Z2015 39),(R u127 (R u125 Z3164 125) 127),Z4035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
