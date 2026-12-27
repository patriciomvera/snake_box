import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2576518 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (lf 53328528777233) (lf 35738221944865) (lf 2007269)) (node (node (lf 95118293082253) (lf 86871887822876) (lf 95118293082253) (lf 95118293082253)) (lf 7046766631) (lf 8560262142083443769480) (lf 132507057856689)) (node (node (lf 46731190542357) (lf 105564793733166) (lf 46731190542357) (lf 46731190542357)) (lf 96768768688270) (lf 5973385299) (lf 1711436585662906428)) (node (node (lf 120407194837147) (lf 126458199326806) (lf 120407194837147) (lf 120407194837147)) (lf 12685058197) (lf 53332555817045) (lf 3211577))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (lf 88521223381137) (lf 581699) (lf 66528037642343)) (node (node (lf 87420906365063) (lf 138548935098396) (lf 87420906365063) (lf 87420906365063)) (lf 1400875) (lf 14027432139) (lf 134706483716275)) (node (node (lf 87421443301511) (lf 13087752250) (lf 87421443301511) (lf 87421443301511)) (lf 62125695639569) (lf 1761367) (lf 3482023)) (node (node (lf 1286173) (lf 15369764960) (lf 1286173) (lf 1286173)) (lf 66524816023577) (lf 121510733455517) (lf 3195205))) (node (node (node (lf 9740205152083120300038) (lf 9664225296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 811043) (lf 1745091) (lf 1630362445917274154)) (node (node (lf 114910844559501) (lf 133051511095326) (lf 114910844559501) (lf 114910844559501)) (lf 129204361715851) (lf 5436448785) (lf 991347)) (node (node (lf 48932092846103) (lf 123158187999296) (lf 48932092846103) (lf 48932092846103)) (lf 132503030800529) (lf 53332287348821) (lf 3277083)) (node (node (lf 1302559) (lf 1876088) (lf 1302559) (lf 1302559)) (lf 12685107379) (lf 9298167940976408625308) (lf 3342675))) (node (node (node (lf 9597722763) (lf 95667712540696) (lf 9597722763) (lf 9597722763)) (lf 1026919682631073954) (lf 1646665) (lf 139104396091627)) (node (node (lf 5570256915) (lf 15033720928) (lf 5570256915) (lf 5570256915)) (lf 12685025453) (lf 1080987069898653896) (lf 2072819)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 123709622493337) (lf 3326245)) (node (node (lf 87421510402190) (lf 138554706460786) (lf 87421510402190) (lf 87421510402190)) (lf 68723839311901) (lf 123709823844512) (lf 3260771)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (lf 53330676293657) (lf 1441187618913386528) (lf 7047274535)) (node (node (lf 918828891648401546) (lf 105563585773596) (lf 918828891648401546) (lf 918828891648401546)) (lf 89464347826477860678582280) (lf 7181262859) (lf 1085497268139327664)) (node (node (lf 810733705035423890) (lf 119858445107246) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737416622125) (lf 5973385237) (lf 16980484285)) (node (node (lf 120407060603019) (lf 14362280022) (lf 120407060603019) (lf 120407060603019)) (lf 12416606359) (lf 68725718605909) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (lf 123705863938193) (lf 1630403) (lf 66528037642281)) (node (node (lf 96217938911367) (lf 102265185058846) (lf 96217938911367) (lf 96217938911367)) (lf 32438747488267) (lf 15906513101) (lf 16309182643)) (node (node (lf 118207768879239) (lf 12483076154) (lf 118207768879239) (lf 118207768879239)) (lf 132503030849709) (lf 5839151175) (lf 3178761)) (node (node (lf 85837127663781805736280076) (lf 133055940280416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12953526441) (lf 139103322218709) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 123154966773776) (lf 92919001391241) (lf 92919001391241)) (lf 1859747) (lf 1745101) (lf 15772442795)) (node (node (lf 7674638247921714299016) (lf 11678277678) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1417261) (lf 6510223377) (lf 942167)) (node (node (lf 119307280507029) (lf 131954281152576) (lf 119307280507029) (lf 119307280507029)) (lf 8855234388183685070992) (lf 66526426882073) (lf 3490077)) (node (node (lf 1288047087694594062) (lf 131956831289446) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 12550758555) (lf 53332287299617) (lf 3473755))) (node (node (node (lf 10403045515) (lf 13087473688) (lf 10403045515) (lf 10403045515)) (lf 10847144904496058220550) (lf 5973352521) (lf 139104396091565)) (node (node (lf 10403094675) (lf 15436374118) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 50033618231379) (lf 1990891)) (node (node (lf 32437673615379) (lf 16107044931) (lf 32437673615379) (lf 32437673615379)) (lf 4094107701) (lf 1008925627771322520) (lf 3326247)) (node (lf 35736342749213) (lf 106115557187741) (lf 1859683) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (lf 106113677910173) (lf 106115557105825) (lf 128108608413863)) (node (node (lf 25840603766799) (lf 119857237147676) (lf 25840603766799) (lf 25840603766799)) (lf 15637749927) (lf 1053954476615417994) (lf 1990771)) (node (node (lf 17044108140563) (lf 126455514972206) (lf 17044108140563) (lf 17044108140563)) (lf 26941189333009) (lf 16443416787) (lf 3187075)) (node (node (lf 102815008776331) (lf 15369715802) (lf 102815008776331) (lf 102815008776331)) (lf 12349489302) (lf 68725987057741) (lf 3375425))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (lf 123708011454617) (lf 598083) (lf 132506789404841)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 90068884532266470469812234) (lf 15906480269) (lf 68727597867123)) (node (node (lf 14429642899) (lf 131953878499386) (lf 14429642899) (lf 14429642899)) (lf 106114751783057) (lf 119311441649815) (lf 3162391)) (node (node (lf 121506572181645) (lf 15436914790) (lf 121506572181645) (lf 121506572181645)) (lf 106115288604825) (lf 139103322218653) (lf 3359055))) (node (node (node (lf 1138699) (lf 128652524994576) (lf 1138699) (lf 1138699)) (lf 1417379) (lf 1630279) (lf 62129722712109)) (node (node (lf 1204243) (lf 12886237248) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 62128917192721) (lf 8121131097)) (node (node (lf 6789122479188201341064) (lf 14362001475) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11289920812058490978322) (lf 53332287234073) (lf 3440927)) (node (node (lf 88521357615247) (lf 131957099724906) (lf 88521357615247) (lf 88521357615247)) (lf 35738222026797) (lf 1585320401054597152) (lf 3375457))) (node (node (node (lf 13624369291) (lf 10201374744) (lf 13624369291) (lf 13624369291)) (lf 11745419399) (lf 15638012103) (lf 8855504637150434525356)) (node (node (lf 12013723795) (lf 16107462768) (lf 12013723795) (lf 12013723795)) (lf 1360113478899417126) (lf 133605092925651) (lf 1925307)) (node (node (lf 50031738740763) (lf 983107) (lf 50031738740763) (lf 50031738740763)) (lf 7852171285) (lf 1558296054712647706) (lf 3408175)) (node (lf 53328528793625) (lf 139101174472877) (lf 8929278099347788546210) (lf 3391851)))) (node (node (node (node (lf 1597587) (lf 3342711) (lf 1597587) (lf 1597587)) (lf 123705863954585) (lf 106115490054304) (lf 1044962122311188646)) (node (node (lf 3154239495) (lf 128653330300956) (lf 3154239495) (lf 3154239495)) (lf 12416524425) (lf 6241755211) (lf 7718199347)) (node (node (lf 10256777027746147745798) (lf 11677925422) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 62125695688721) (lf 14564368533) (lf 3293443)) (node (node (lf 8043618172539944263826) (lf 133055537627226) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35737953542169) (lf 123709890977997) (lf 3506497))) (node (node (node (lf 13355901063) (lf 10939924496) (lf 13355901063) (lf 13355901063)) (lf 8265006124671624741008) (lf 696393) (lf 59930564976683)) (node (node (lf 114908697059465) (lf 15369224222) (lf 114908697059465) (lf 114908697059465)) (lf 102815948431499) (lf 183623811121166) (lf 112434528969722038816768052)) (node (node (lf 14429642887) (lf 12885450816) (lf 14429642887) (lf 14429642887)) (lf 132504104607917) (lf 118761685926038) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 16108003440) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3539279))) (node (node (node (lf 2885804043) (lf 138548129792016) (lf 2885804043) (lf 2885804043)) (lf 1876137) (lf 118210990497927) (lf 68727060930605)) (node (node (lf 1812127763) (lf 14362632278) (lf 1812127763) (lf 1812127763)) (lf 11879686315) (lf 132506252353737) (lf 8120901689)) (node (node (lf 7969822190145161576584) (lf 15033172035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824083) (lf 119311441764505) (lf 3178789)) (node (node (lf 720663361889681550) (lf 133057014022256) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723570860077) (lf 123709890896033) (lf 3490145))) (node (node (node (lf 95117487743115) (lf 131951596797976) (lf 95117487743115) (lf 95117487743115)) (lf 8486285992611741450374) (lf 14027399305) (lf 1657386792527921232)) (node (node (lf 14161436819) (lf 1335416) (lf 14161436819) (lf 14161436819)) (lf 97318524510351) (lf 133605092909203) (lf 68727329235005)) (node (node (lf 85232590957988797898440714) (lf 119861129461846) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16443154611) (lf 14698569931) (lf 3162419)) (node (lf 18143888220177) (lf 9298023808194401697964) (lf 958565) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (lf 53330676293661) (lf 35737953509409) (lf 1892455)) (node (node (lf 112710479126669) (lf 10940022812) (lf 112710479126669) (lf 112710479126669)) (lf 3825606697) (lf 1663051) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 11677491246) (lf 86321931657363) (lf 86321931657363)) (lf 96768768655502) (lf 6241820755) (lf 1711436585126035516)) (node (node (lf 102814874558611) (lf 128657222615126) (lf 102814874558611) (lf 102814874558611)) (lf 16443220149) (lf 53332555817037) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 614467) (lf 62129454243913)) (node (node (lf 96216999387271) (lf 10603487262) (lf 96216999387271) (lf 96216999387271)) (lf 32438747504683) (lf 14832738507) (lf 134706483585203)) (node (node (lf 10671562903) (lf 117660227125306) (lf 10671562903) (lf 10671562903)) (lf 62126769446929) (lf 5973401683) (lf 3514795)) (node (node (lf 33537051025421) (lf 126458870415456) (lf 33537051025421) (lf 33537051025421)) (lf 11511308765289616048152) (lf 139103053766861) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 13087408144) (lf 84122371432583) (lf 84122371432583)) (lf 1368227) (lf 1679561) (lf 1630361895557480490)) (node (node (lf 114910844690577) (lf 10604183582) (lf 114910844690577) (lf 114910844690577)) (lf 8633859947400709554314) (lf 6510223433) (lf 991335)) (node (node (lf 84628054252200188107210772) (lf 15369502784) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132504104607889) (lf 53332287348809) (lf 3293467)) (node (node (lf 17044242358287) (lf 16912449637) (lf 17044242358287) (lf 17044242358287)) (lf 12685107371) (lf 1843297) (lf 3211609))) (node (node (node (lf 10403029131) (lf 102264782405656) (lf 10403029131) (lf 10403029131)) (lf 1368103) (lf 5436416071) (lf 132507057873101)) (node (node (lf 5570453523) (lf 1876003) (lf 5570453523) (lf 5570453523)) (lf 11879686285) (lf 1008921229187940496) (lf 2072811)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 3825639475) (lf 123709622395033) (lf 3162407)) (node (node (lf 1318945) (lf 16912449656) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 123709823778976) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 53330676293649) (lf 1441187618644951072) (lf 6912794663)) (node (node (lf 1171471) (lf 10469531676) (lf 1171471) (lf 1171471)) (lf 11879653543) (lf 99740291233316286277107722) (lf 132506990543024)) (node (node (lf 954862087250813074) (lf 123156980039726) (lf 954862087250813074) (lf 954862087250813074)) (lf 26941189365777) (lf 7852433429) (lf 16980353213)) (node (node (lf 120409073885339) (lf 138552827412566) (lf 120409073885339) (lf 120409073885339)) (lf 12416508055) (lf 68725718605853) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (lf 123708011454621) (lf 1663171) (lf 108807456308923179341512744)) (node (node (lf 711647915559436422) (lf 105563719991326) (lf 711647915559436422) (lf 711647915559436422)) (lf 58827831894059) (lf 14027432077) (lf 133605898215603)) (node (node (lf 14429659287) (lf 15369453626) (lf 14429659287) (lf 14429659287)) (lf 106114751783081) (lf 5839151127) (lf 3244301)) (node (node (lf 121506840682651) (lf 15033368672) (lf 121506840682651) (lf 121506840682651)) (lf 12953526425) (lf 123709890928797) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 9664503824) (lf 110511187435657) (lf 110511187435657)) (lf 434217) (lf 1876173) (lf 1062978719843958954)) (node (node (lf 7674638256168252850316) (lf 12482723875) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703019) (lf 7583965201) (lf 843863)) (node (node (lf 119307280490633) (lf 133053792796736) (lf 119307280490633) (lf 119307280490633)) (lf 8855301943827363070096) (lf 66526963769429) (lf 3522845)) (node (node (lf 1288047087694561294) (lf 133056342933606) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 846779546229620890) (lf 1585320401323098192) (lf 3490139))) (node (node (node (lf 11476787339) (lf 117657945423896) (lf 11476787339) (lf 11476787339)) (lf 11745435815) (lf 7047159881) (lf 132507057627309)) (node (node (lf 12013707411) (lf 15704342563) (lf 12013707411) (lf 12013707411)) (lf 15906218125) (lf 63228026183699) (lf 1990875)) (node (node (lf 50029859659795) (lf 16107724912) (lf 50029859659795) (lf 50029859659795)) (lf 3825639445) (lf 1794139) (lf 3375401)) (node (lf 53328528793629) (lf 106115557138589) (lf 106994141352965631956762658) (lf 3309929)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (lf 123705863954589) (lf 106115288670369) (lf 127008828350631)) (node (node (lf 2080514063) (lf 123155772080156) (lf 2080514063) (lf 2080514063)) (lf 12416589993) (lf 1053962173196812426) (lf 7852679251)) (node (node (lf 17044108140551) (lf 128654538260526) (lf 17044108140551) (lf 17044108140551)) (lf 62125695688745) (lf 14295916693) (lf 3195139)) (node (node (lf 120407194820747) (lf 126458467762266) (lf 120407194820747) (lf 120407194820747)) (lf 12349390998) (lf 53332555702301) (lf 3408193))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (lf 123708011454609) (lf 630851) (lf 1049465172316979368)) (node (node (lf 44531361898509) (lf 119857371365406) (lf 44531361898509) (lf 44531361898509)) (lf 102816082665643) (lf 8707854109071898132620) (lf 68727329415221)) (node (node (lf 10671546503) (lf 133053390143546) (lf 10671546503) (lf 10671546503)) (lf 132504104607919) (lf 118211661586583) (lf 3211543)) (node (node (lf 121508719730837) (lf 15704342629) (lf 121508719730837) (lf 121508719730837)) (lf 864792845361676440) (lf 139103053717661) (lf 3408207))) (node (node (node (lf 1006739467) (lf 131951059927056) (lf 1006739467) (lf 1006739467)) (lf 1482915) (lf 4899528711) (lf 68726792478797)) (node (node (lf 1543675923) (lf 1335363) (lf 1543675923) (lf 1543675923)) (lf 3288702989) (lf 132506252353741) (lf 8121131065)) (node (node (lf 7969714099905612644488) (lf 14362894422) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550840499) (lf 66526963769369) (lf 3473695)) (node (node (lf 88521357582479) (lf 133056611369066) (lf 88521357582479) (lf 88521357582479)) (lf 35738222026781) (lf 12986944727638820388896) (lf 3408225))) (node (node (node (lf 7453250302387237781643) (lf 15369175064) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15503581351) (lf 13490512009) (lf 9298226494919463764140)) (node (node (lf 14161207443) (lf 16241279011) (lf 14161207443) (lf 14161207443)) (lf 1360113478899417102) (lf 118211795902611) (lf 1794235)) (node (node (lf 50031738707987) (lf 1597560) (lf 50031738707987) (lf 50031738707987)) (lf 12416622771) (lf 1558296054712582170) (lf 3457327)) (node (lf 35736342749201) (lf 139101174472861) (lf 827491) (lf 3457387)))) (node (node (node (node (lf 873787397950750854) (lf 3424633) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677910161) (lf 106115489988768) (lf 127558852591782)) (node (node (lf 3154370575) (lf 131951865233436) (lf 3154370575) (lf 3154370575)) (lf 15637881001) (lf 5436448781) (lf 63228563054643)) (node (node (lf 87421443301523) (lf 138550143057966) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446957) (lf 16443482325) (lf 3326211)) (node (node (lf 8043618172539944263818) (lf 14630715482) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 66524816023605) (lf 139103322218715) (lf 3522881))) (node (node (node (lf 13356032135) (lf 95667175669776) (lf 13356032135) (lf 13356032135)) (lf 319523) (lf 11953940565911115726914) (lf 58830516477995)) (node (node (lf 114909770817679) (lf 126454441230366) (lf 114909770817679) (lf 114909770817679)) (lf 129204227498123) (lf 183623408467982) (lf 1135041812513980596)) (node (node (lf 7895918115861830975622) (lf 13087801408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030833297) (lf 118761685827734) (lf 3424537)) (node (node (lf 8117414157133615939724) (lf 16241279077) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1414163272303001626) (lf 9298167940976811344028) (lf 3162451))) (node (node (node (lf 5033287691) (lf 85772107743256) (lf 5033287691) (lf 5033287691)) (lf 1482925) (lf 127008023044231) (lf 110016382146554406048989228)) (node (node (lf 3422740499) (lf 14630469667) (lf 3422740499) (lf 3422740499)) (lf 12684992683) (lf 123709085524113) (lf 66528306077785)) (node (node (lf 7969822190145161560200) (lf 15033983072) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16308986035) (lf 123709622509769) (lf 3195173)) (node (node (lf 87971601793174) (lf 16107110512) (lf 87971601793174) (lf 87971601793174)) (lf 68723570860061) (lf 123709622460577) (lf 3514795))) (node (node (node (lf 95118293049483) (lf 133051108442136) (lf 95118293049483) (lf 95118293049483)) (lf 1384489) (lf 15638143177) (lf 1657386792527921200)) (node (node (lf 7748434236364146507923) (lf 16912449571) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524477583) (lf 8043744303020015894674) (lf 68726792364093)) (node (node (lf 87421711769747) (lf 123159664394326) (lf 87421711769747) (lf 87421711769747)) (lf 12685090997) (lf 14698569883) (lf 3277107)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 1876195) (lf 3260781))))) (node (node (node (node (node (lf 548871) (lf 3441009) (lf 548871) (lf 548871)) (lf 35736342700049) (lf 1441187618913452080) (lf 7047274595)) (node (node (lf 112711552966797) (lf 95667980976156) (lf 112711552966797) (lf 112711552966797)) (lf 7046832169) (lf 58829979623499) (lf 132506990739664)) (node (node (lf 99516339658901) (lf 13087653934) (lf 99516339658901) (lf 99516339658901)) (lf 96218677297294) (lf 7852433491) (lf 16980549869)) (node (node (lf 120407060603027) (lf 131955757547606) (lf 120407060603027) (lf 120407060603027)) (lf 9002857885867424759956) (lf 68725987057755) (lf 3391803))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 123705863938201) (lf 680003) (lf 62129454243881)) (node (node (lf 96217938927759) (lf 10940039198) (lf 96217938927759) (lf 96217938927759)) (lf 58827026571307) (lf 13758980237) (lf 16309313747)) (node (node (lf 118208171548823) (lf 119859250413626) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 5973401671) (lf 3547567)) (node (node (lf 51129237069837) (lf 128657893703776) (lf 51129237069837) (lf 51129237069837)) (lf 12953526453) (lf 121510733389981) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 117657408552976) (lf 110510650499207) (lf 110510650499207)) (lf 1400995) (lf 1745097) (lf 15906726115)) (node (node (lf 6493974569610265067656) (lf 138549069316126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8633913990596238000266) (lf 5436416017) (lf 991319)) (node (node (lf 84628054252200188107210760) (lf 126456722931776) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7084346957107568115856) (lf 66526963769431) (lf 3375389)) (node (node (lf 10551681742394114621454) (lf 16913309820) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 102816351084699) (lf 53332555800657) (lf 3359067))) (node (node (node (lf 11476770955) (lf 105563317338136) (lf 11476770955) (lf 11476770955)) (lf 56628003282983) (lf 7047028807) (lf 132507057873069)) (node (node (lf 82814444134824463330082835) (lf 1876131) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906250925) (lf 1080978823225868432) (lf 2072795)) (node (node (lf 50029725442067) (lf 15704342595) (lf 50029725442067) (lf 50029725442067)) (lf 4094074931) (lf 1008925627905638600) (lf 3211559)) (node (lf 18144022470681) (lf 106115557187765) (lf 123709555343520) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 106115557171377) (lf 128108608643271)) (node (node (lf 17043571204103) (lf 13087506460) (lf 17043571204103) (lf 17043571204103)) (lf 12416524455) (lf 120410282221707) (lf 132506722107568)) (node (node (lf 954862087519248530) (lf 11677769774) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695688749) (lf 14564368595) (lf 1139544861982818492)) (node (node (lf 102815008776339) (lf 123159932829786) (lf 102815008776339) (lf 102815008776339)) (lf 12013854871) (lf 68725987057749) (lf 3277117))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (lf 106113677861009) (lf 1728707) (lf 108807751456828358694338600)) (node (node (lf 783705509597364358) (lf 10603749406) (lf 783705509597364358) (lf 783705509597364358)) (lf 58827026554891) (lf 15906611405) (lf 1099011914909499570)) (node (node (lf 10671546515) (lf 126456320278586) (lf 10671546515) (lf 10671546515)) (lf 97318524493969) (lf 5839052823) (lf 3522833)) (node (node (lf 103914386186389) (lf 138553498501216) (lf 103914386186389) (lf 103914386186389)) (lf 12416524441) (lf 139103322218701) (lf 3342663))) (node (node (node (lf 900812294115631238) (lf 15369109520) (lf 900812294115631238) (lf 900812294115631238)) (lf 10773348927599370633250) (lf 1876181) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 12483584058) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009387) (lf 62127843418129) (lf 1684412238985478230)) (node (node (lf 119309428007061) (lf 12885884992) (lf 119309428007061) (lf 119309428007061)) (lf 1466419) (lf 53332287332377) (lf 3359007)) (node (node (lf 1288046537603203086) (lf 15436021862) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1548349) (lf 1585320401323098144) (lf 3539291))) (node (node (node (lf 13624270987) (lf 119856968712216) (lf 13624270987) (lf 13624270987)) (lf 127005338443943) (lf 14027399367) (lf 9298240007368016167116)) (node (node (lf 14161191059) (lf 15704809578) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 1990843)) (node (node (lf 32437673615371) (lf 16241279043) (lf 32437673615371) (lf 32437673615371)) (lf 7852204085) (lf 51133398212635) (lf 3162411)) (node (lf 18144022437905) (lf 139101174472885) (lf 133606435250403) (lf 3342697)))) (node (node (node (node (lf 1597579) (lf 3277175) (lf 1597579) (lf 1597579)) (lf 88521357598865) (lf 869298094524989600) (lf 127558852821190)) (node (node (lf 3154255887) (lf 15369207836) (lf 3154255887) (lf 3154255887)) (lf 11879653513) (lf 1679437) (lf 7852679219)) (node (node (lf 47830836387863) (lf 131953073193006) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622097) (lf 14832836821) (lf 3227907)) (node (node (lf 120409073901723) (lf 128657491050586) (lf 120409073901723) (lf 120409073901723)) (lf 11946737814) (lf 68725987057693) (lf 3440961))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (lf 7084274890716363292816) (lf 696387) (lf 1080992018976014504)) (node (node (lf 82209907429036952849072140) (lf 123155906297886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96218878664843) (lf 183623811153990) (lf 68727597867093)) (node (node (lf 118208171532423) (lf 12483231802) (lf 118208171532423) (lf 118208171532423)) (lf 132503030849681) (lf 118761685926086) (lf 3277079)) (node (node (lf 6936696433977169445004) (lf 15705350250) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1531963) (lf 139103053652125) (lf 3457359))) (node (node (node (lf 2885787659) (lf 133050571571216) (lf 2885787659) (lf 2885787659)) (lf 1417385) (lf 98531217821732469624815622) (lf 68726792478765)) (node (node (lf 3422724115) (lf 1597603) (lf 3422724115) (lf 3422724115)) (lf 7315365933) (lf 123709085556881) (lf 8121032793)) (node (node (lf 7969822190145161576596) (lf 14630469699) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170899) (lf 103972048106303450790821912) (lf 3490079)) (node (node (lf 87421577519247) (lf 15704457322) (lf 87421577519247) (lf 87421577519247)) (lf 68723839311931) (lf 123709890961617) (lf 3440993))) (node (node (node (lf 9887797121270329483274) (lf 126454038577176) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 127005338427527) (lf 14564335817) (lf 9298240007367613317292)) (node (node (lf 12013756563) (lf 16241680498) (lf 12013756563) (lf 12013756563)) (lf 1360113478899384334) (lf 133605361377491) (lf 1135040162709586106)) (node (node (lf 50031738707979) (lf 16912449603) (lf 50031738707979) (lf 50031738707979)) (lf 12685058227) (lf 1558295504352788506) (lf 3506479)) (node (lf 53328528793617) (lf 139100905971869) (lf 860261) (lf 3506539)))) (node (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 123705863954577) (lf 106115221553312) (lf 127008761233574)) (node (node (lf 87420906365067) (lf 133051376877596) (lf 87420906365067) (lf 87420906365067)) (lf 15637749897) (lf 7315628109) (lf 13651113095330339110962)) (node (node (lf 10268893331) (lf 105565599039546) (lf 10268893331) (lf 10268893331)) (lf 62125695672337) (lf 14832803989) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 138553095848026) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 35737953443865) (lf 123709890977949) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 102264245534736) (lf 13745036271623) (lf 13745036271623)) (lf 352291) (lf 1646787) (lf 1630362445917470794)) (node (node (lf 114910844559503) (lf 128653464518686) (lf 114910844559503) (lf 114910844559503)) (lf 102816082649227) (lf 1712209) (lf 1103514964915290292)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (lf 106114751733905) (lf 118211594469526) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 16242221170) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1414163272302936090) (lf 9298167940976811278492) (lf 3277139))) (node (node (node (lf 2885902347) (lf 86871619387416) (lf 2885902347) (lf 2885902347)) (lf 1876141) (lf 963880284776317062) (lf 110016824868412175078228012)) (node (node (lf 5570224147) (lf 14631067738) (lf 5570224147) (lf 5570224147)) (lf 11611234445) (lf 132505178546321) (lf 66527500640313)) (node (node (lf 1269787) (lf 1876035) (lf 1269787) (lf 1269787)) (lf 16308920467) (lf 123709622509721) (lf 3260709)) (node (node (lf 87971601793166) (lf 138554572243056) (lf 87971601793166) (lf 87971601793166)) (lf 68723839311925) (lf 123709823844560) (lf 3539297))) (node (node (node (lf 112710479093899) (lf 10201530392) (lf 112710479093899) (lf 112710479093899)) (lf 3288670247) (lf 14564270217) (lf 1657386792527724592)) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (lf 96218744414351) (lf 8929206032956583854226) (lf 1711436585663037532)) (node (node (lf 87421711769739) (lf 14362124374) (lf 87421711769739) (lf 87421711769739)) (lf 12416622741) (lf 990912328639266970) (lf 3309875)) (node (lf 53328528777241) (lf 1581121) (lf 1908965) (lf 3342701))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3457393) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528744465) (lf 1441187618913452064) (lf 7047274567)) (node (node (lf 918820095555379338) (lf 102265050841116) (lf 918820095555379338) (lf 918820095555379338)) (lf 7046897705) (lf 7181393995) (lf 132506990739632)) (node (node (lf 117108525703317) (lf 117659421818926) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 5704933397) (lf 16980484317)) (node (node (lf 102814874558603) (lf 133055269191766) (lf 102814874558603) (lf 102814874558603)) (lf 12416606375) (lf 53332555816989) (lf 3473723))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 106113677893777) (lf 811075) (lf 66528037642313)) (node (node (lf 96217938911371) (lf 95668115193886) (lf 96217938911371) (lf 96217938911371)) (lf 58827831877675) (lf 14832771277) (lf 16309313715)) (node (node (lf 10268893319) (lf 123157785346106) (lf 10268893319) (lf 10268893319)) (lf 97318524526737) (lf 5973401623) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 131956428636256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622745) (lf 139103053766813) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 119856431841296) (lf 110511187370119) (lf 110511187370119)) (lf 1466531) (lf 1876169) (lf 130307900334251)) (node (node (lf 7674566190327676371080) (lf 11677319203) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8633913991695749628042) (lf 7584096337) (lf 942183)) (node (node (lf 84628054252200188107194376) (lf 128655746220096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 8855301943827497320616) (lf 53332287348761) (lf 3391773)) (node (node (lf 1288047087694594070) (lf 128658296356966) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 12550824091) (lf 53332555735073) (lf 3391835))) (node (node (node (lf 13624254603) (lf 10201096216) (lf 13624254603) (lf 13624254603)) (lf 56628003266567) (lf 4899528713) (lf 139104396091597)) (node (node (lf 10134659219) (lf 15435874339) (lf 10134659219) (lf 10134659219)) (lf 12684992653) (lf 1728595) (lf 2072763)) (node (node (lf 50031738724379) (lf 15705071722) (lf 50031738724379) (lf 50031738724379)) (lf 7852171315) (lf 977398781112287384) (lf 3309863)) (node (lf 18144022470673) (lf 106115557187757) (lf 1013430876934635680) (lf 3178857)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 88521357631633) (lf 106115557171361) (lf 128108608643239)) (node (node (lf 1140973575) (lf 117658213859356) (lf 1140973575) (lf 1140973575)) (lf 11342766217) (lf 981896882577490058) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 15369355310) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 14832804051) (lf 3162371)) (node (node (lf 120407194820755) (lf 14630559834) (lf 120407194820755) (lf 120407194820755)) (lf 12349489318) (lf 53332555767837) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (lf 123705863905425) (lf 1859779) (lf 132506789404873)) (node (node (lf 783713206178758790) (lf 13087522846) (lf 783713206178758790) (lf 783713206178758790)) (lf 58827831861259) (lf 14832738445) (lf 2007157)) (node (node (lf 118208171532435) (lf 128655343566906) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849705) (lf 119311441748167) (lf 3391763)) (node (node (lf 121506572230805) (lf 15435874405) (lf 121506572230805) (lf 121506572230805)) (lf 106115288703129) (lf 123709890863261) (lf 3162443))) (node (node (node (lf 900812294652502150) (lf 126453501706256) (lf 900812294652502150) (lf 900812294652502150)) (lf 1384611) (lf 1026937276964864194) (lf 68727060930667)) (node (node (lf 7674638256168252833928) (lf 12885426211) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315234859) (lf 62128917192777) (lf 8121131113)) (node (node (lf 119309428072601) (lf 138551351017536) (lf 119309428072601) (lf 119309428072601)) (lf 63225878437907) (lf 66526963769417) (lf 3408159)) (node (node (lf 88521357615255) (lf 138553901154406) (lf 88521357615255) (lf 88521357615255)) (lf 35738222026805) (lf 1585320401323032608) (lf 3318163))) (node (node (node (lf 11476885643) (lf 123155503644696) (lf 11476885643) (lf 11476885643)) (lf 15503532199) (lf 14564270279) (lf 9298240007368016167084)) (node (node (lf 10403111059) (lf 16107044899) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 120410953392339) (lf 1925339)) (node (node (lf 50029859659787) (lf 16241942642) (lf 50029859659787) (lf 50029859659787)) (lf 4094074901) (lf 1558296054712647754) (lf 3359023)) (node (lf 35736342749209) (lf 106115557073053) (lf 8634112179769926238370) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3309943) (lf 1335443) (lf 1335443)) (lf 106113677910169) (lf 106115490054320) (lf 127558852821158)) (node (node (lf 2080497671) (lf 126454307012636) (lf 2080497671) (lf 2080497671)) (lf 15637815465) (lf 5436448843) (lf 64329148424243)) (node (node (lf 47830836371463) (lf 133052584837166) (lf 47830836371463) (lf 47830836371463)) (lf 62126769446959) (lf 16443449557) (lf 3260675)) (node (node (lf 120409073868939) (lf 131956025983066) (lf 120409073868939) (lf 120409073868939)) (lf 1515577) (lf 123709890978005) (lf 3473729))) (node (node (node (lf 11208417415) (lf 9663963152) (lf 11208417415) (lf 11208417415)) (lf 8264866511433774596240) (lf 630857) (lf 1925227)) (node (node (lf 97316511015049) (lf 10604027934) (lf 97316511015049) (lf 97316511015049)) (lf 129204361732267) (lf 183623811153934) (lf 68727597867061)) (node (node (lf 14429708439) (lf 138550948364346) (lf 14429708439) (lf 14429708439)) (lf 106114751766673) (lf 972895731106496662) (lf 3293463)) (node (node (lf 8117288054694580748428) (lf 16107044965) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33539064422427) (lf 9298167940976811344076) (lf 3490127))) (node (node (node (lf 1812062219) (lf 9664659472) (lf 1812062219) (lf 1812062219)) (lf 1482921) (lf 127008023060679) (lf 68727060930637)) (node (node (lf 5570207763) (lf 14362001443) (lf 5570207763) (lf 5570207763)) (lf 7315234829) (lf 132505178579089) (lf 8121032761)) (node (node (lf 7969822186296669536392) (lf 14631329882) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16308936883) (lf 123709622509781) (lf 3522847)) (node (node (lf 720663361889681550) (lf 138554169589866) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723570860085) (lf 123709890961569) (lf 3473761))) (node (node (node (lf 86321394720907) (lf 128653061865496) (lf 86321394720907) (lf 86321394720907)) (lf 15503515783) (lf 15638077641) (lf 1974385)) (node (node (lf 14161240211) (lf 983075) (lf 14161240211) (lf 14161240211)) (lf 1360112928808026126) (lf 120410953375891) (lf 2072701)) (node (node (lf 85231410240267290920763402) (lf 16913031292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12148170901) (lf 121510733439131) (lf 3522863)) (node (lf 53330676293663) (lf 139100905906333) (lf 893029) (lf 3539307)))) (node (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (lf 123708011454623) (lf 1597507) (lf 1908841)) (node (node (lf 96216999387275) (lf 10469965852) (lf 96216999387275) (lf 96216999387275)) (lf 8560118009301034123400) (lf 7315496973) (lf 16443662515)) (node (node (lf 118207768879251) (lf 12482797626) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 9003002018649834406036) (lf 3416479)) (node (node (lf 8043618172539877081226) (lf 15033213024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 66524816023593) (lf 139103053766869) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 105562780467216) (lf 40133852274697) (lf 40133852274697)) (lf 417827) (lf 1679555) (lf 1630362445917470762)) (node (node (lf 114908697043081) (lf 131951999451166) (lf 114908697043081) (lf 114908697043081)) (lf 129205167055019) (lf 6510223437) (lf 1135041811574325428)) (node (node (lf 13745439023113) (lf 119859653066816) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 1777753) (lf 3244315)) (node (node (lf 8117414157133615890572) (lf 983141) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3293523))) (node (node (node (lf 5033385995) (lf 10939990040) (lf 5033385995) (lf 5033385995)) (lf 1876149) (lf 1035937878814244998) (lf 110016824881924623227781164)) (node (node (lf 3422773267) (lf 15033172003) (lf 3422773267) (lf 3422773267)) (lf 15906218155) (lf 132506252353681) (lf 13872496542763149099064)) (node (node (lf 17044376608779) (lf 1876163) (lf 17044376608779) (lf 17044376608779)) (lf 8929061900174174208146) (lf 119311441666201) (lf 3309861)) (node (node (lf 87971601760398) (lf 16241328242) (lf 87971601760398) (lf 87971601760398)) (lf 68723839311917) (lf 1013430876934635680) (lf 3162467))) (node (node (node (lf 112711552835723) (lf 138548666662936) (lf 112711552835723) (lf 112711552835723)) (lf 3825541159) (lf 15638012041) (lf 1657386792259289136)) (node (node (lf 15944596496403) (lf 102266258800686) (lf 15944596496403) (lf 15944596496403)) (lf 96768768688294) (lf 1744981) (lf 1711436585663037500)) (node (node (lf 102815008792731) (lf 15369683030) (lf 102815008792731) (lf 102815008792731)) (lf 16443187381) (lf 1810525) (lf 3326259)) (node (lf 35736342732817) (lf 35738222010417) (lf 1941733) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x242a4f2c4f50a69 0x19724f3c8490632 0xc8c48049e98bee 0xc5c41f49eb8632) (w 0x12d24f5c9eb1076 0x11d422749ed898e 0x27c64f5867e93df 0x1e444f9c82f0e99)) (q (w 0x27de2a9887493eb 0x10224fcc82f0f21 0x154c43c49fb93ea 0x71a4fec9db134e) (w 0x24d40fb89ff82e2 0x1e6a500c99b1186 0x27dc4d1479b8e4a 0x1c8c3cc49f7939a))) (q (q (w 0x206a501c7550816 0x5c4493481b903a 0x281e23a8568940b 0x113a504c5ed0c29) (w 0x20bc3b74a0b8abe 0x283e0fb85d0941b 0x72c508c9f30fa1 0x1e0e41787829427)) (q (w 0x13444274a158fa2 0x27e43b74a179392 0x28661cb83908edf 0x200250dc2910c69) (w 0x1c943ab4a1d905e 0x1e8c40987f88eaf 0xc1232ec43b0cba 0x283440047a3857e)))) (q (q (q (w 0x287e18b840a8ff3 0x28864cb85871135 0x288e3b988090ea5 0x2242512c3d31135) (w 0xe42513c40707a6 0x4a429d4a29821e 0x1b0c36289809457 0x27343658988945b)) (q (w 0x5c40e44a2f945a 0x246436289069463 0x27c631089f09467 0x22a451ac2ab05e5) (w 0x7cc4244a37914e 0x1b7433f4a3983ee 0x1f44400840b0ba2 0x8740ef46dd8f22))) (q (q (w 0x26642f689929477 0x1de251ec6c10d86 0x9341a88759103e 0x28fe09b81e08ef3) (w 0x290623886110c65 0x1afa521c3d50809 0xf5c37f46bf86fe 0x12a43434a458d6e)) (q (w 0x18a433d4a478d1a 0xb402743138626 0x11b423a853a9493 0xec22b82789497) (w 0x293e236845e949b 0x1e42528ca230391 0x87c0ef4a538f06 0x295e139861694ab))))) (q (q (q (q (w 0x296620489f50395 0x1f4a52dc5630bc9 0x77a52ec825104e 0x4940ed4a5f824a) (w 0x76a530c8a7120e 0x236400d4a638246 0x299e0538a6592a6 0x1e64534c7db0fb1)) (q (w 0x1024536c5cf14d7 0x1ed640487b494df 0x1792538c33f0839 0x1f6c3db4a7389b2) (w 0x12e453ac7750f6f 0x28442e74a7785ea 0x2094413879294f3 0x29f641787c494f7))) (q (q (w 0x1c8c3c44a7f8fa2 0x2a0e41387849503 0x2a043e54a858e9e 0x255c46e801a9503) (w 0x2a1e53e882291bb 0x2a2647e89770035 0x234649d88d10035 0x2386470895b0035)) (q (w 0x233649088cd0035 0x1ea2545c17b02fa 0x2a363b0843b0e3a 0x2a3e2d685a9089d) (w 0x282a548c2ab1179 0x9cc17f4a0b8ab2 0x29ac2044a938666 0x1dce3908772952b)))) (q (q (q (w 0x66254bc79705ea 0x6a0ccc19b0022 0x278a0cdc44f11ca 0x1d32472c98b0d8a) (w 0x48c0a8474d943a 0x1c943bb4a998756 0xe5254dc2f50eef 0x168c2274a9d84e6)) (q (w 0x2a7e41388248b47 0x1d6a550c7230ea9 0x2a8e12687811042 0x2a964bd86c51355) (w 0x1dd2553c32504c1 0x1c8e3aa82f50e46 0x1d564bf88d904c1 0x98246cc79f0875))) (q (q (w 0x24d247ec9c511fa 0x230a554c9230d8a 0x2ab64588aab8d8a 0x1c76126871d0ec1) (w 0xdae21d836b0f52 0x76a3b0c0a703b9 0x2ac60c68aaf8236 0x2a62553c32b154d)) (q (w 0x28343e84ab3842e 0x14e255bc2f5156b 0x91c1ca4ab989ee 0xafc17f4abb8486) (w 0x2afe05381e0957b 0x10b429e4ac18322 0x1b044a54ac38852 0xccc20b4ac5929a)))))) (q (q (q (q (q (w 0x2b2652e85d2958f 0x76a565ca970811 0x20bc3d84acd831e 0x12e4568c7d1159f) (w 0x2b5641387c695a7 0x12e456bc7b50ea5 0x9b4318861a95b3 0x2b6e19c841a84db)) (q (w 0x91c1c74add87e2 0x6cc0864adf8486 0xe3a0d9c3810a3a 0x39c0d94ae186ea) (w 0x56e0ad81590bc2 0x128c2cc819900e5 0x9cc5708aa68367 0x1b144bf44a395be))) (q (q (w 0x6b40864aa79382 0x76c28c838101d2 0x10640918a9902b6 0x186a0adc3ab0462) (w 0x9cc1824a9984e6 0xf541e988a095bf 0x24b41e9889695c3 0x22741e9893295c7)) (q (w 0x22141f0891a95cb 0x10a4217861c95cf 0x2bae50181ca95d3 0x2a8e4df8aa30745) (w 0x2bb646489050035 0x2aee5618abb0035 0x3a428e81af0219 0x2bbe1bb810c835f)))) (q (q (q (w 0x2bc644981631319 0x2bce17a8a230395 0x2bd62da83f70379 0x156457bc4f30a71) (w 0x9e6121827895f3 0x1a2c34384770c65 0xde434f835e95f7 0x1b2c36389868d3f)) (q (w 0x22ec0b0889695fb 0x11ec3464aff925a 0x1c844034b0188ea 0x26b42c5898c9607) (w 0x12a433a4b059126 0x20bc3f746758bfe 0xf6c15583bc960f 0x2c2e18a840a9613))) (q (q (w 0x1fba586ca970815 0x20bc4074b0f943a 0x1a1c2548672901f 0x20be12c829b0d1a) (w 0x494588c20d03b5 0x2c564fc87ee9627 0x2c5e214842d0a6d 0x76a58cca7b080d)) (q (w 0xa6c2404b1b82f6 0x2c761bd83fa8903 0x2c7e09a812f0035 0x101a590c5ff0ce5) (w 0x294c1dd4b238f22 0x207c3874b25880e 0x9340038759164f 0xa9615282ad1653))))) (q (q (q (q (w 0xbda595c3070d15 0x1dbc2044b2d8556 0x1c3c0034b2f85e6 0x1fbc320470f8e22) (w 0x1fbe54f88028e23 0x2382388c7270e21 0xb641624b31831e 0x2cd641387709667)) (q (w 0x294c1de4b378f0a 0x2ce61fd841694a7 0x95412b8b3b867e 0x24d41558918967b) (w 0x1c96392878a967f 0x208a3c5c3db1121 0x11dc2714b418f06 0x1ec25a1c6870d16))) (q (q (w 0x1c843cb47b1943a 0x19f42058721900e 0x167e2cf85a2900f 0x1fca2d1c5170d79) (w 0x2d163c38a1d9012 0xef25a3c2ab0c81 0x1fc25a2c641168a 0x1a0c3384b49904e)) (q (w 0xf343c283bc8d07 0x18bc342471f8e3e 0x1fe63fc82f28f0b 0x1eea3f8cb350fe1) (w 0x2cd63cf87bb903e 0x33a3d7c81f0f5d 0xc544294b4b88fa 0xbbc18b8b4d922a)))) (q (q (q (w 0x2d364f58b4c969f 0xe425a8c64f0e05 0x193c33e4b53869a 0x2d5e2cc844e96ab) (w 0x14f25acc3db1111 0x113a5adc0370076 0xa5c3194b5d8a2a 0x113a5afc6850d16)) (q (w 0x156c2274b618a2e 0x84c2f14b638aae 0x2d9e07b819c96cb 0xe52595c64d1655) (w 0x9541d94b69869a 0x2db62cb8b5696d7 0xbca5b7c2c10609 0x9e25b8c7870ee6))) (q (q (w 0x2dce1ca8391051a 0x2dd609681db01ea 0x217e434885f0035 0x2dde20e837b0835) (w 0x1c9e39388230e05 0x10ec0038b270f3d 0x3fc01f803d0f3f 0x7e40a181450202)) (q (w 0x14e428785e0807b 0x406127801a807f 0x7720a2c4d9089d 0xd6c1ca424f813a) (w 0x179425385e0964f 0x2a36546824c96f3 0x2dee2f184750bc1 0x223a5bec7250775))))))) (q (q (q (q (q (q (w 0x7725bfc97902ce 0x17ba5c0c09d043a 0x11bc22e45ef8bf6 0x2a5654a85cc9707) (w 0x16ee2dd84490b79 0x202a2dec4d10ba1 0x13d429c4b858fb6 0x2e2600580ac970f)) (q (w 0x2ac2515ca0b1455 0x11bc29c4b8b8432 0xcc41804b8d8a7a 0x2e4650885cc971f) (w 0xd541c84b93838e 0x2e5e413874e972b 0x2e6611984d50bc5 0x2e6e23b846d0c35))) (q (q (w 0x101a5ceca850779 0x8a42724b9f87c2 0x112422285dd0bc2 0x19ce25686729743) (w 0x1c9e2b787270f89 0x2e8e29985310a3d 0x172a5d2c33f0d0d 0x2e9e26384b715a2)) (q (w 0x13a5d4c64f0c79 0xa645d5c02f08e6 0x2ebe1118418975b 0x27fc3e3cb970f8d) (w 0x113a5cbc1710ae6 0x5125d8c5630ac2 0x58c2b9414589a6 0xb943394bb3890e)))) (q (q (q (w 0x1f225dac68d0d0a 0x15bc3f9c7f31012 0x2ede24388098c86 0x1a1c5dcc66b089d) (w 0x28442e84bbb9602 0x13245dfc1c9177b 0x5840e34bc18126 0x20c40f3885a9787)) (q (w 0x32c014804e978b 0x16142b94bc7819e 0x15c453f85cc9793 0x2f3610a81de9797) (w 0x19e23eccb850fb1 0x19f2267c623099e 0x6040ee4b85898e 0x2f4626385ce979f))) (q (q (w 0x2f4e04e821503ad 0x2f562e88ad10969 0x2f5e25b8ad70395 0x19e25decbbd038d) (w 0x1b0c4884bd9898e 0x185a5eec91917b7 0x17425efc26f0c62 0x154c2e64be18986)) (q (w 0x2f961f9841897c7 0x21823d4c7a90875 0x29ec3814be78256 0x2fae22f853497d3) (w 0x2e7a5f6ca11038d 0x2fc63ee8bef8f36 0x14e25f9c3db1109 0x17325fac5350072))))) (q (q (q (q (w 0xf6c1dd4bf197e2 0x2fae5fa8bea97ef 0x2ef2508ca110391 0x84c4534bf982e2) (w 0xdc13c4bfb910a 0x21825fec38f0722 0xa4c1c94bff845e 0x300e1d4838e9803)) (q (w 0x172a602c26f0c2d 0x209441387d3098e 0x19e43f786fc904b 0x302636a86d1180f) (w 0x185430b803b08b9 0x185450d861c9817 0x303636986fe9437 0x173a607c0e30ae1))) (q (q (w 0x5c41df4c118fa2 0x305602180c69827 0x15ca60bc093114d 0x4ac2b44c1982e2) (w 0x10ea60dc5350a7a 0x7ec20347a78f4e 0x28400d4c1d8742 0x5f458f81df02f6)) (q (w 0x298445388851076 0x78c0fb82030416 0x232629089051192 0x24c25b8ad10b9d) (w 0x10ea58fc4c903ea 0x2b4c2e84b35966a 0x24041a1883a983f 0x1f2a610c1f703ea)))) (q (q (q (w 0x27e43e247cb8fb6 0x24041d08be68f8b 0x308e0ae857093f3 0x30962f185150bc9) (w 0x722613cb410e01 0x114425c4c298126 0x24c56c81c89857 0x30be049883a985b)) (q (w 0x2bba524c28f1491 0x9242f74aef81d6 0xd7e123835e8bdf 0x1af227dc42d09f5) (w 0x9242f846bd8c02 0x1176214845c8be3 0xb1227ec42d09f9 0x91416142c5848a))) (q (q (w 0x123e215848e8587 0x117a520c5fd1481 0x180435d445f8852 0x1afe30086be8d77) (w 0x19c2163c245058d 0x10ac24846718bfe 0x10ae21584928923 0x19b2249c5fd0c69)) (q (w 0x17fc33746358bfe 0x18ce2fe86328cdb 0x2d32337c2470d3d 0x18042d1469f87fa) (w 0x2cce1228b328b47 0x29325a6c4291705 0x17d43154a4d8486 0x115621084548c57)))))) (q (q (q (q (q (w 0xac2245c4230915 0x17d431642b1847a 0x1ae62fc86b88c5b 0x197a1a8c23f06a1) (w 0x17dc32d465f8bee 0x13b621284ec8cb7 0x17aa134c23b04d1 0x47c57c42418482)) (q (w 0x2160428af48bd7 0x2dba341c5ff0d05 0x10a45274af5814e 0x1de611f8778949f) (w 0x2a8a251c40d0945 0x16ac5d04aa391ee 0x6ce2d781b295f3 0x1a152c23d0549))) (q (q (w 0x1c6c00347198e32 0x1c4e38980068e37 0x1a38ac715000d 0x1cbc07240078e2e) (w 0x1c5e3ac824c81cb 0x932397c75b0499 0x1d7c12647598eba 0xa263b58288849b)) (q (w 0x10ea3adc7a10875 0x2054366443b8f4a 0x1d7e40b86cc8ebb 0x1d1a366c8190d99) (w 0x209c0724747904e 0x1cee40e873a81cb 0x1cb23a4c7db0e91 0x1e7439e472d8f3a)))) (q (q (q (w 0x1d2e3ce874a8e7b 0x1cc23b5c81f0fbd 0x207c3b14731903e 0x1db640f876c8ec7) (w 0x1cba389c8210e25 0x20843ad472f9042 0x1c5640987148eb7 0x1fea3cec7ff0fc1)) (q (w 0x1ffc00347a18ffe 0x1d663ff8758800f 0x1cda21dc7ff0875 0x1f3c3a147378f9e) (w 0x1e963e787be8e87 0x1e9a38cc7cf0e31 0x1e3c3b447a78f9e 0x1dfe3c7877e8ed3))) (q (q (w 0x6a38dc78f0e35 0x94c00d42438486 0x926124801a84a7 0x6a122c2450035) (w 0x94400d4247848e 0x1e3e469801a84a3 0x6a3dfc8a50035 0x23d400d47cf91d2)) (q (w 0x1f7e478801a8fb7 0x6a3f0c8830035 0x23b400d47fb91f2 0x6e41c801a8fff) (w 0x982006c00d04c1 0x5c13040138026 0x98646a8260802f 0x9062f984270481))))) (q (q (q (q (w 0x17c22f7c42f0bdd 0xa4452045f18bf6 0x92621782489027 0x9823c7c41f0f1d) (w 0x12a4341426192be 0x1efe45787be8d07 0x1f6a3e7c9630f9d 0x25ac3ef47db92de)) (q (w 0x1f8644687e08fbf 0x1ffa3fdc9730ff5 0x210c00d47ff92ce 0x6ce25781b28037) (w 0x5a40ac1f51781 0x2b543d94817870a 0x954319868c9033 0x20765af8b2105ca))) (q (q (w 0xe5240fc16717ed 0x3412348218066 0x121c2ba48278026 0x220e1e984069073) (w 0x2e5a452c4ad0d15 0xe8420548d3890e 0x13b43d2877c91ab 0x2fcc38048e986a2)) (q (w 0x2dca476c57f0b5e 0x1902478c00b01e6 0x1c8433e48f5876e 0x1f1c0e448f98812) (w 0x98c1c949678126 0x22141148c2e9483 0x2e0e56b81c896df 0x5740ee4ba18976)))) (q (q (q (w 0x2fce2b98bc18116 0x2c825fbc5571465 0x30be342868d05ca 0x1c72618c7c70ae9) (w 0x2b9c2044c3387be 0x2cc41d4c3593d6 0x2e5c0d488a7043a 0x12ec25e85e503c6)) (q (w 0x14e4228810f096a 0x1d2c3da8a330a6a 0x59c2b987cd0f92 0x16ac287888507b6) (w 0x121c47f857f0a2a 0x1c0c54385728167 0x30de1ed858b02ce 0x77c30d838b0839))) (q (q (w 0x1144045861f060e 0x12d425b86790cfa 0x1fd45a487b71006 0x27fc09b88a69007) (w 0x43c25a87b90eae 0x13c429a853908a2 0x178425e81e31466 0x1840db4c398bba)) (q (w 0x106a61dc17d03ba 0x2fdc61c4c3d87de 0x1ba448984870166 0x246c482890f089e) (w 0x242437688ff0dc2 0x162c5d940b38dd6 0x11442f48a1a97ef 0x2b3c58384b50c7a)))))))) (q (q (q (q (q (q (q (w 0x13544f5867d1002 0x132c4034c39897a 0x218441d89eb0742 0x78c48082250452) (w 0x39c1c0810a900f 0x39e0ed81b70376 0x30fe120871b0fc9 0x16bc26a82290bc5)) (q (w 0x310e0ae81ba9883 0x2bb2622c3070811 0x2bb60098017001a 0x24c5c1cb83096d) (w 0x3126005819c988f 0x22c0ef4c4b815a 0x24c2658b82989b 0x1ba42438912989f))) (q (q (w 0x1de4131828898a3 0x43c06d813f072a 0x21840fc803d034e 0x20ec51986d30aba) (w 0xd0c157834d0d6e 0xeec476861f060e 0x208c5da868b077a 0x245439e874b0e4a)) (q (w 0x195432787cd14fa 0x243c6288c370ae6 0x1a444638903121a 0x24643748913092a) (w 0x59c25384ad0afe 0x23fc2d7888507b6 0x14fc370891b0dda 0x290a09fc0b316f2)))) (q (q (q (w 0x1a2c47683070da6 0x29f448a879b1046 0x30dc2b9864f0f9a 0x12b42bf8919090e) (w 0x16bc4428167094e 0x121c4b385728513 0x87c11988a71076 0xa24480813f03c6)) (q (w 0x15fc2d7888502ce 0x246c37489130166 0x4fe37688ff0dc2 0x286a144c1ed189d) (w 0x5f42f480ad006a 0x4dc0ef80e71752 0xa22401c64f1006 0x218440188a702e2))) (q (q (w 0x22141158b790aba 0x121c61c8c371466 0x134c41d89150c9e 0x243c25e84d50956) (w 0x244c059844917ba 0x23fc370891b0dd2 0x2d4a144c13f0dda 0x1c9434583bb0826)) (q (w 0x193c3e6810f122a 0x30dc2b98b970c9a 0x22140b8858b07b6 0x78c10f822b114e) (w 0x1c04681c889a7 0x84c3de883b114e 0x38c44284ed1882 0x15d415785890b16))))) (q (q (q (q (w 0x240c1de83bb0ae6 0x2fea046c1e3118e 0x29f4046817102ce 0x101c3c889f30f06) (w 0x134c48083d50742 0x28cc290855d10c2 0x17742f181e318a2 0x1a4448c813f0512)) (q (w 0x246c05986e91226 0x23637688ff0dc2 0x2ce1ae812d0721 0x4fe3278487186d) (w 0x2422144c34d1431 0x14f2046c08d0dd6 0xf3420d44d388b6 0x2a1c2b84589860e))) (q (q (w 0x23b636089189007 0x28660468967922e 0x1c9e32784870e4d 0x1c025a9c7c70ae1) (w 0x200e1ed81671006 0x15c25eec7b50975 0x2fee380881f0d2e 0x30e60e389f5080d)) (q (w 0x28a2628c10f0a75 0x13942ee4a29869a 0x315605081de98a7 0x297a62bc4bd0bc5) (w 0x162c4014a5f8432 0x196432b8a8c9007 0x106417083488caf 0xf9c20d4659883a)))) (q (q (q (w 0x193c33c4c598672 0x1a4c613881e98b7 0x207a349c58b0d32 0x14e234cc7cd0e4a) (w 0x59c5fd4c5d89ce 0x1c8433f4bfb8b16 0x162c2b84c5f8816 0x3e44784c6182c6)) (q (w 0x27ac46a886091e3 0x78c11582251202 0xeac5d748d58452 0x6ec074810a98c7) (w 0x319e228853c98cb 0x13b2634c0350a79 0x1eb43e084550872 0x8c02b80e10e36))) (q (q (w 0x31ae4f6856f0ae6 0x2a52576c90f15d9 0x2cd42764c6d8406 0x31be0118454966b) (w 0x2182638ca690b95 0x24041048539024a 0x20ec6108343114e 0x173425e84c90d16)) (q (w 0x49429c4c738b96 0x16cc2da844e98eb 0x16d638e87fc8b67 0x245a63bc209080d) (w 0x246448d86e10d82 0x2326464886098f3 0x15bc22884e70a69 0x14d407984fc98f7)))))) (q (q (q (q (q (w 0x18bc30a4c7d8a76 0x139c2b84c7f88ae 0x320e1a1841a9903 0x246a464c2091191) (w 0x1ba44894c858dc2 0x31e46048c878c9e 0x131c47689171232 0x17b463f4c09922a)) (q (w 0x322e07084ec9913 0x323634584770d0d 0x90427687a50fc5 0x2f242b7863d01c2) (w 0x1bf44118a7d160e 0x244c2438c85191f 0x324648b864d0dd2 0x324e22d82770c39))) (q (q (w 0xc1c1a1840b1201 0x2f24645856e992b 0x12dc63784b49917 0x1a2c64a883a98df) (w 0x31bc25e85c90992 0x1f343e4879b0f6a 0x10ec3d587bd1916 0x243464786530eb6)) (q (w 0x244c63c84871206 0x1b643688c910dd2 0x152c2a2854f0d86 0x302448c88ed122e) (w 0x121c6358ba68ca7 0x2b3c53e86e91226 0x172c36186c50fa2 0x24644638903098e)))) (q (q (q (w 0x302632988ed122e 0x246a635c3430d19 0x141422786fd0cce 0x1934487890509fe) (w 0x8c0708c3e9917 0x15cc2b7863d00ae 0x29f458384b5096e 0x121c2e587d1159e)) (q (w 0x221407388a6987f 0x23fc61b817114c2 0x246c2e681e30dda 0x199c25684b114d2) (w 0x13fc645844f1056 0x15bc0ae80e1166a 0x243448789050ae6 0x23fe32689171206))) (q (q (w 0x31e43d386b50df9 0x208c31e82410fc6 0x23fc3e48a7d143a 0x244c48c8903121a) (w 0x23fe32689170dd2 0x110c31786e1185d 0x12f426184bf11fe 0x231c481864d187e)) (q (w 0x244c24386c50ca6 0x246436189110dd2 0x23b448b8c09122a 0x13b421c8c6e91ff) (w 0x1c38987bd0f56 0x15bc02b802301c2 0x29f425a84b70ae6 0x8e2e587d1159e))))) (q (q (q (q (w 0x30842b48a63114d 0x17340f1868b18e6 0xd5c1c844398b86 0x1b7c576839713f2) (w 0x187c318833b0686 0x206c48c86850d16 0x13fc28284390faa 0x57407084e7166a)) (q (w 0x240c48685730ade 0x245c3748913090e 0xd0c46489008873 0x1e1421c47ab8d16) (w 0x1eac2e687d114fa 0x130c25f84c91076 0x121c47f8023097a 0x1b1448886e91226))) (q (q (w 0x302448a86c31466 0x246446389030ca6 0x14ea011c8ed122e 0x161464244398256) (w 0x8e47689170046 0x1072329c3eb0025 0x1eae11387858686 0x245a463c13909a5)) (q (w 0x232648c86c10dd6 0x1fb2011c0231212 0x115c29a47ed8e3a 0x1c0452e85cc91db) (w 0x101c53585cc91ff 0xa7e024829e920b 0x185a486caef02ad 0x31b2487c61d08e2)))) (q (q (q (w 0x116c29d4a6187a6 0x302653c81c694d7 0x178a610c0f50721 0x114430a4c3f828a) (w 0x30d44804c6d8c3e 0x22145738c1c986b 0x24040ff8c3495cf 0x2ffa60ec83b110a)) (q (w 0x2b9e4808c1d15ce 0x19f4504864f1225 0x11b44f889eb1222 0x23425e84db08ee) (w 0xe7c18f840493e3 0x1c0435b86b50cae 0x235457346578e06 0x30fc2ab85e091ab))) (q (q (w 0x177426c8a1895cf 0x11142368c7c9433 0x111422b8c7c97ff 0x102c1028be6983b) (w 0x20ec4f589f90f36 0x27c426d8a4b101a 0x72a4f8c08d1202 0x4dc4538c6116de)) (q (w 0x14d429d84e7021e 0x29f4361891108ae 0x78c46a879113e6 0x242448a89f10bbe) (w 0x246c48c86eb1432 0x28cc4b3808d0ab6 0x2f6a2efc0231216 0x27c42f248d588ae))))))) (q (q (q (q (q (q (w 0x246c48c8a73122a 0x28cc4b3808d0ab6 0x14d24f8c0231216 0x235648c84f511aa) (w 0x30ba4fccc8917b5 0x2f6c50cc4430c5e 0x259c046891913f2 0x177c4f885d91466)) (q (w 0x201a4fcc0231216 0x245446a85bf190e 0x156c2ef89f113f2 0x259c0468443088a) (w 0x242c519891b1232 0x305c25b45df8046 0x15bc3e487b5026e 0x24445048913090e))) (q (q (w 0x139c27a89090d86 0x11b4525883b0a6a 0x15fc25e847709b6 0x156c48c85e10bca) (w 0x242c5198967011a 0x2b5463048078046 0x30a4273874f122b 0x242423681630a6a)) (q (w 0x2342ad86eb0bba 0x27c446a85be93e3 0x8cc44288a71076 0x201c0f1822b043e) (w 0x23422184450ab6 0x246c51985df12ce 0x28ca2efc0231216 0x2b5c25b48d58ab6)))) (q (q (q (w 0x24c2438bd693e3 0x282441d88a71226 0x11dc26d810f026e 0x115c2ee853b097a) (w 0x24643618a331222 0x8c4858967011a 0x2324484880703c6 0x8c485808d11aa)) (q (w 0x1b1448c483b92ce 0x23565a981c69193 0x43c09b88a702c6 0x115c29a853b09ce) (w 0x232448386c31222 0x78c4b3808d1232 0x221440385d70afe 0x20ec2cd89090b62))) (q (q (w 0x8e2ef80231216 0x113a2efc71d1021 0x29aa2d0c5a50b42 0x116429d4807826a) (w 0x12dc3d8867c9077 0x229e52e8702910b 0x23262ca83db0b9e 0xe541c9837306bd)) (q (w 0x242e09982771213 0x78429d808b1855 0x244e09c8a6a9223 0x259e30a846f1815) (w 0x27be28a84a713dd 0x10224fcc3d5080d 0xd641ca4a0987aa 0x5625a9c1311467))))) (q (q (q (q (w 0x2a042b84b6f8092 0x2f6e1ea8a9497af 0x1a2a5f3ca7f0ae5 0x2c643804c17897a) (w 0x30d623a8a189633 0x6fa637c7d90b9d 0x29a42e84c7385c6 0x32162638c5a98f3)) (q (w 0x12e2643c3e7082d 0x1dac38b4c898f72 0x2fee1ed8bfa9917 0x1c02647c7d90cf9) (w 0x139c29e4c918d62 0xc6c18f871c992b 0x325e1b18778863f 0x27fa64cc2270831))) (q (q (w 0x177c35c4c9b8eae 0x13e409885388bbf 0x327e27c8538993b 0x13f2650c5450ba1) (w 0x1f6433f4ca38a1a 0x329e26885bd194b 0xef2654c12d03b5 0xd341c74a819502)) (q (w 0x32b63db87f49957 0x16f2657c307082d 0x23fa647c4d1191e 0x1742658c5950402) (w 0x48c0ef4ca5994a 0x22625280889967 0x2f4265ac1670ae1 0x17b450d4cb794d2)))) (q (q (q (w 0xdc07982429973 0x2f6e2c28bda81e7 0x32ee20386d30e01 0xb4c24d850906d5) (w 0xb4e0d481a70506 0x17421b5c55d0a75 0x1ee43ee84b90a4a 0x14962ca8bf08a13)) (q (w 0x2b25f8cad30b95 0x440058cbd85de 0x33061e98408997f 0x2822661c06f0489) (w 0x1c0a662c58514da 0xa841804cc787b6 0x332e24385729993 0x2d52666cbe91411))) (q (q (w 0x18ac36f4ccf8e42 0x154c1d089048c57 0x334e3b782f299a3 0x33560b4816d0e35) (w 0xe6c66bc3dd080d 0x101c1b6870099b3 0xc3c38b436d87ba 0x294c5044cdb8612)) (q (w 0x5bc38c4cdd87aa 0x16ac227416f82d6 0x33862ee8cdf8b5e 0x101a530c58714c1) (w 0x932671c3cf0732 0x2f2a672c309061e 0x28c1814ce78b0e 0x33ae19a84e299d3)))))) (q (q (q (q (q (w 0x3312676c3350601 0x172a677c20b062a 0xc025f3c17117ce 0x14545ab4cf18652) (w 0xc0c599830496af 0x33ce19a83029667 0x5fc67ac21303b9 0x33e6243864299ef)) (q (w 0x173467dca7f0add 0x33fe56884b699fb 0xec420e4d018b9a 0xcdc61e4d03867a) (w 0x341e1f584189a0b 0x3a60dd80e9037d 0x33c14e847f178d 0x11fe36d86fc853b))) (q (q (w 0x1b6e0ef80350a75 0xbca684c7d10b99 0x59c5844d0b8632 0x343e0b181c89a1b) (w 0x2202688c5110d79 0x2d045a84d138402 0x2d4268ac3db1612 0x14ea564c4d11592)) (q (w 0x2bea079c53501e6 0x1fe268bc2550652 0x12423fccb550556 0x294c2044d198dde) (w 0x346e651853a94a7 0x2cca68ec0f1048d 0x2b3268fc30500de 0x11bc22f4acd825e)))) (q (q (q (w 0x348e29e85391a43 0xb345944d2589ee 0xc8c6678a08859b 0x349e1398392999f) (w 0x34a612282430609 0x1022695c2ab1349 0x2cc2696c3d303fe 0x34ac4934b318326)) (q (w 0x1902695c6f30dde 0x4bc0ed47f18fe2 0x21ac097885e9a5f 0x34ce22b844e9a63) (w 0x95c146835f0721 0x14f269ac90904f2 0x9945944d379a36 0x1f642e9426584ce))) (q (q (w 0x165468a426796aa 0x2ca618c883c8ba7 0x321a69cc76f05e1 0x11c429d4d3b8672) (w 0x1cac03a4d3d88f6 0xf6c44d40758e2a 0x14e401a8d208e57 0xcc4844d218a7a)) (q (w 0xd430e4d3f9a6a 0x3e429c4d418066 0x35162b485389a87 0x351e27985150a71) (w 0x29926a4c3151411 0x7846a5c133025a 0xee41318caa9a9b 0x32ae3bb872505e2))))) (q (q (q (q (w 0xe4c1c781331a39 0x9541458b389a9f 0xe3c099827904ae 0x98c5b44b398722) (w 0x354e17680129aa3 0x3556389876504d1 0x355e0b280ff034d 0x27226acc4cb1859)) (q (w 0x20d26adc9850d96 0x19fa6aec0950136 0x132c4244d5f8996 0x131c67f85d09ac3) (w 0x22ac0fa883e99ff 0x5fc0ed4d639282 0x22fc0b0889a9acb 0x16542e64d679262))) (q (q (w 0x35ae26384b69ad3 0x1f6a6b6c09b1155 0x35be4de8013001a 0x35c619583250019) (w 0x35ce17f82db0589 0x24ac009800d1199 0x35de05481de9aeb 0x206425b4d798242)) (q (w 0xbfa6bec5731af7 0x4c00682450486 0x5c6ba4d7f84c2 0x35fe00b8d7e9aeb) (w 0x15de2bb850f09f9 0x22e400680130f7d 0x2d543d884b69b03 0x132c6c1c4870f63)))) (q (q (q (w 0x22e400b8d809b0b 0x4c00b88d09b03 0x23426c3c943001a 0x12a45904d898152) (w 0x7826c5c6870d1a 0x36226c6c11b031a 0x2a41224d89814e 0xca417f8303056a)) (q (w 0x3646487845c9b1f 0x185a6c9c5ed0c39 0xa3417f4d958bda 0x85462a4d978526) (w 0x366e228861c9b33 0x54a27dc50f09f5 0x3d41ca4047808e 0xc1415b8b329b3b))) (q (q (w 0x368605681e09b3f 0x368e2c285871141 0x19fa6d2c21903bd 0x13d40ce4c6f98de) (w 0xe54139845e9b4f 0x36ae26385d09b53 0x15a26d6c44909c5 0x154c42d4daf8a1a)) (q (w 0x154c4364db1913e 0x34f43194db39336 0x36de0a2868c9b6b 0x36e6248857d0de9) (w 0x221a6ddc3730729 0x12da6dec9270b0e 0x1f941204dbf959e 0x121c25a4dc18e3a))))))))) (q (q (q (q (q (q (q (q (w 0x371624384b69b87 0x6fa6e3c17b1a5d 0x37262d785e30956 0x34ba6e5c4f91a45) (w 0x29c00d4d2f831a 0x346a6e6c0a9014a 0x7826e7cb5b0076 0x1f226e8c1350152)) (q (w 0x2f762b7845117ba 0xe526e9c1371575 0x13242e84dd584e2 0x2740508aba9baf) (w 0x346c6344dd9826e 0x65455d8d1b806a 0xd40f04ddb8322 0x36826efc53b1bbb))) (q (q (w 0x4d46ee4de19a3a 0x112427e8d449bbb 0x16544ce4d458886 0x274a6f1cda31122) (w 0x14542dc4de58d62 0x34de3768d368b73 0x379e2f08b790b7d 0xc126f4c3e50831)) (q (w 0xf0c6cb43c98792 0x110c22285be9bd7 0x2c166f18b049bdb 0x22f26f1cded16f5) (w 0x14fc2f04def8c9e 0x81c6474df18afe 0x9d41814df38aa6 0x17c430b4df59a82)))) (q (q (q (w 0x113a6fbc6f10dda 0xc0a6fcc4d509b6 0x36026fdc031006e 0x36b26fec32f0652) (w 0x1ac1624dad888a 0xa3412a8d970606 0x188433d428d8526 0xcec1a08d808c43)) (q (w 0x380602581529bff 0x111421e81451431 0x2f5e0b38bd69c07 0x113a702c1450bb9) (w 0x11ec2494e0789ba 0x92c1a84e098536 0x1c643b3877d04d2 0xee41de802101be))) (q (q (w 0x28343c182f105e6 0x92e15584050f22 0x1e0c17980570779 0x10141258791141a) (w 0xaac31f424b8556 0x382e2c288b28efb 0x1c32706c071033d 0x3ca707c5b307ee)) (q (w 0xba457d40f38076 0x15244374e1184ba 0x151c4d545498a8a 0x21aa2a4c54910fa) (w 0x2172709c97b0aa6 0xea420e4e158aa6 0x4b46ce8ca89c2f 0x1a8c07c835e9b3b))))) (q (q (q (q (w 0x112427246a386f2 0x64c1214e19888a 0x384c4c44e1b831e 0x121c4eb4e138a92) (w 0x387e55d8a649c3b 0x90a710c1310f7d 0x1ac17f4e238026 0xe3c078835e9c4b)) (q (w 0x19c43864e278726 0x16a622485a91c53 0x132715c45f0a75 0xfac6c04e2d88f2) (w 0x38941814e2f87de 0x110c5d88a729c4b 0xcfc19c8d809c63 0x38d626f8d5c9c67))) (q (q (w 0x1b0471bc6e91181 0x389c1e0838e9c73 0x6440c68e1e9c77 0x331271ec137147e) (w 0x141344e3f8406 0x1f9c3f487630eb6 0x162fa82810c5a 0xec140c4730099)) (q (w 0x22d2239c53b02b2 0x1f9e51c88350416 0x72a3f4cb630bc9 0x1abc1c24a398136) (w 0xeec38080fd069a 0x1d1c5418a9f034e 0x80c537438587b6 0x156c5ab46af87a6)))) (q (q (q (w 0x17c621785f094df 0x15da341c2e50d05 0x19c044457781ee 0x19ce2ff86728113) (w 0x358a5abc1371a95 0x5c41347e78fce 0x352e0908d98904f 0x2ffa6b1c1391ba9)) (q (w 0x28fc6a64bff88ea 0x28ae0078a2a9a9b 0x242a59ac4251669 0x974707490b8016) (w 0x31a60188c689b33 0x9925ddc25d1775 0x98441342658476 0x34de3798d36904f))) (q (q (w 0x1a4a68bc25d1a2d 0x824668469387b6 0x346668c848e99a3 0x37564d681eb1141) (w 0x7226bac92b1ae9 0x9c44844e0f9542 0x390e1f08b189c83 0x3122322c6450be1)) (q (w 0x29a42e64c498012 0x105a723c5951c8b 0x2162724c3a507da 0x13244194e4b8992) (w 0x389416f82c49c9b 0xe9420b4e4f85fe 0x394e01880aa9ca3 0x2342590c4431641)))))) (q (q (q (q (q (w 0x2e5272ac0150032 0x12842474b95825a 0x395e1ba83908943 0x223c4bd88c91315) (w 0xea41d28aec9cb3 0xd7c005827895db 0x1a1a72dc3751c76 0xe4a72ec5fd0bfe)) (q (w 0x2c843194e5f8062 0x1f4c54f8b509643 0x398e0bd8ca89cc3 0x4b4732c35d0729) (w 0x942734cd891ccf 0xd5c1ae8d87056a 0x193c31f4e559caa 0x39b613082429cd7))) (q (q (w 0x7f44444e6f8026 0x39ce32485f09ce3 0x39d630b890f0925 0x39de30f84511531) (w 0x32a25cacb95002d 0x77273cc12d1842 0x39f60538e7b82fa 0x314a73fce1b147d)) (q (w 0x314e22284490a1e 0xf25f2c21117c9 0x1fb4316403d80a2 0x1fb61458e268c5b) (w 0x34a2740c2111a0d 0x28ea741c12d0266 0x5c6944a3b814a 0x4c00b87ce9d0b)))) (q (q (q (w 0x35c619583251ae2 0x3400980170ff5 0xe94744c9c11d0f 0x3a3614983251d17) (w 0x30826c8cd910c39 0x193c6474c21825a 0x29945ab8ac29d1f 0x12c46174e91801e)) (q (w 0x16144a74c2f8d0a 0x144628885389d27 0x394e1818e251ca5 0x27c274ac2b705fd) (w 0x7160e289f1890e 0x190a74bc12b0721 0x29f45fb47f38fe6 0x16bc5b14e999046))) (q (q (w 0x3a762658b549d37 0x27044de86b11389 0x2a243588d6e9d3f 0x3400980170ff6) (w 0x21c1764e9f9d3e 0x5c12440878c6a 0x3a862fd800d0026 0x90a751c353104d)) (q (w 0x132c42a4ea5802e 0x227c2c5899a9d4f 0x1e363ac878c9d53 0x2f42755c4f517e9) (w 0x44c38d4e619cc2 0x2d443f78b549d5b 0xcdc19e8ea28fdf 0xfa40c183ca9d5f))))) (q (q (q (q (w 0x3ace18f87a89d63 0x1efa75ac6f10be1 0x11bc5ae4eb780d2 0x2d7629c853d1586) (w 0x2b7a75cc06305d9 0x358c7104ebb80d2 0x3af65348daa9c43 0x3ada72fc0331cbd)) (q (w 0x4ac42e4eb78062 0x3b0618c88349d7f 0xe42590cb211b15 0x9cc1c74ec38262) (w 0xe4c1378ea29d8b 0x1b0c4614ec78722 0x1b0c45d4ec99176 0x3b3625e84b89d97))) (q (q (w 0x3b3e2e68a5d1921 0x932768c6c11185 0x1ba445e4ed38d6e 0x4dc6934ed59182) (w 0x148409a8d309daf 0x2a5e54b84049db3 0x21cc009801710bd 0x72a76dc873001a)) (q (w 0x343ff452d8a5a 0x3b764da80170026 0x1dbe179876f0809 0x3b7e00b800d0489) (w 0x340604a84871a01 0x2242770c355071d 0x7245188ee382c2 0x28d2773c7231dcb)))) (q (q (q (w 0xe3a3f8c2ab0fe2 0xaac5a24ee98486 0x20f42c38d00968b 0x24bc4438927124a) (w 0x3bae243898c9a03 0x3b8a776c60b0971 0x2a3c2f04eef82e2 0x3bce36087fa9de3)) (q (w 0x5c0068ef58fb6 0xce4300837f0026 0x1b845d286870e1a 0x3be61d28e869def) (w 0x3bee00b86c11add 0x238277ccef9074a 0x3bf60098017001a 0x3bfe10081fd1061))) (q (q (w 0x21ea77cc3a91df1 0x3c0794f018d82 0x1b044d540f38012 0x3be2782c9a91e07) (w 0x5c44404ef98bfe 0x1b044cd4f0782ce 0x221a785c9991e13 0x19a477c4f0d82c6)) (q (w 0x1a1a77bc6e11dee 0x3c3e2068ef98e12 0x1dc4788cad51765 0x2a3c1798991112a) (w 0x15fc26c85b11c6a 0x7b40f888489e27 0xbcc5118a309e2b 0x213477d88569e2f))))))) (q (q (q (q (q (q (w 0x3c547858f170122 0x1b843728e331e26 0x3b6c1308343060e 0x35d43718edd0556) (w 0x6a77dc3390dce 0x111c04a8f138026 0x77c096813309c6 0x3bf278cc4a70116)) (q (w 0x2ad41794efd9342 0x170c2a98f190b96 0x35f278cc4bd0afe 0x21342438167012a) (w 0x16c45478991112a 0x3a2478c8efd09b2 0x35d476d82ab1df6 0xe945768edd04c2))) (q (q (w 0x1b8c37286e70756 0x104c1838ba50afe 0x1a1c19c83330686 0x3bdc3838685097a) (w 0x343e74aed9e1e 0x2e964d88013002e 0x35f65768ef9082d 0x106277bc6c11351)) (q (w 0x5c6b74ef987da 0x38d45b883bc9df7 0x12da5b8c2ab1e0e 0x39253ac2f314ea) (w 0x3fc088834f09d6 0x1d3c15182a904ca 0x2446878f171dce 0x21dc45e8f071132)))) (q (q (q (w 0x78c118821f0456 0x21441b083ed0832 0x26cc4b289d3138e 0x357451a40e59dba) (w 0x3c1c1df87870ee6 0x1b8437180e50556 0x8c19c8343060e 0x2bb46be833f0666)) (q (w 0x1b0449a40e58dca 0x394132c93301ff 0x396c20c821f0456 0xccc3708bfd069a) (w 0x1b9c5768d7d067e 0x2443918d0e81cb 0x87c11588a9110e 0x35d41f6841903c6))) (q (q (w 0x28c454842a9907a 0x1dd45418aa1077e 0x3c1c6ae82f50ee2 0x98c15481e30456) (w 0x1b8437185f10c2e 0xd0c19c83330046 0x2bb46be8307067e 0x2dc4342434f8dce)) (q (w 0xfcc1f687091dba 0xd3c20c84eb879a 0x17c430b82630552 0xccc01186e10dc6) (w 0xc1c19f83430672 0xd3e3738aed1afa 0x17841c8853112cd 0x39e41f6870b06be))))) (q (q (q (q (w 0x2bb4373821f0832 0x1b8c2f886150852 0x1b8c27547098dc2 0xccc0118339060e) (w 0x29da275cd7d067e 0x205a385c4bd1c6a 0x14c42b3813b0a32 0x1c1c38285dd08de)) (q (w 0x8c438586850bfe 0xd341c884eb0832 0x11441548709069e 0x185c30a826304ee) (w 0x1b8437185f101ca 0x8c19c8343060e 0x2bb46be833f0666 0x396c5fe40e58dce))) (q (q (w 0x1b9c10f87090832 0xccc19f8aed0dc2 0x3b8c1de42a99afa 0x3b921a7c3cd07e6) (w 0xd3c20c81e30456 0x1dc43ba8a831542 0xaa44598091146a 0x265449288470556)) (q (w 0x1b94373802301ca 0xd0c1838aed0dc6 0x3c5a072cd7d0666 0x39478242a98122) (w 0x1f2c66540e58dc2 0x39143ba434f8f12 0x98c0f18e1305e2 0xe3c20c8123026e)))) (q (q (q (w 0xef41a683cd0722 0xaac2e1834f077e 0x227c360889c869f 0xd3e1a7858709d7) (w 0xd3e1a7816709d5 0x1c164e986c113a9 0xc1c37086e3069e 0x35f419980e50046)) (q (w 0x34021a7caed17ca 0x20f410085c30992 0x218c2a98707910e 0x35d41f68419042e) (w 0x1b8c372834f126a 0x8c19c8343067e 0x35f419986e701ca 0x1b947858aed17ca))) (q (q (w 0x7d4154434f8dc2 0x215446087098556 0x1c24461470b93a6 0x1c2c36089d510ae) (w 0x3c2c1328343060e 0xccc0728023069e 0x1b9c37286e11afa 0x11d44f240e58dc6)) (q (w 0x26c509434f88da 0x26c25d470997a2 0x205e10d841a8e47 0x76a35fc5170d7d) (w 0xc5c20449678062 0x2bb604d82f49523 0x16da5b8c09b15e5 0x2f960dc81b50106)))))) (q (q (q (q (q (w 0x340618a809115d5 0xd4435c877f1021 0x2e402646b986ce 0x1846a940b988f2) (w 0x27ac4a4477f80d6 0x2fa45214811969e 0x2fa6327877c969f 0x223c2d789531761)) (q (w 0x33b26a9c55d12fe 0xcdc20d4d7d814a 0x296e10c8a5a9cb7 0x15ca5b5c25b16d5) (w 0x27cc39c4a819502 0xbac17280ca8e73 0x3c3e1318e749dc7 0x72278cc57f0375))) (q (q (w 0x3c760b88f1b8122 0x1e9a78fc2ab0551 0xe8463b4f218b1a 0x30ce1ee8c3298ef) (w 0x35e4791c17d14c9 0x3c8e79181dc9e4b 0x2d4202cc0590561 0x131c5aa45c78b8e)) (q (w 0x16442c687a89e4f 0xbc402c82f49e53 0x2f862a78be080b3 0x389a790c5911e41) (w 0x1adc6e04f2b8d22 0x302a796c6ff0d62 0x9a2605c61508da 0x3cbe17882f30042)))) (q (q (q (w 0x3c9e3cb8b031e4d 0x1bf223fc47f0b95 0x3c9c2044f319e42 0x60e0c18a649e4f) (w 0x3cba557c17b155d 0x71a799c7170ec6 0x2940ee4f35821e 0x127624e865c9e6f)) (q (w 0x243c30e8d4108b9 0x3ce62c285ce8cbb 0x12e222ac7ad08a9 0x5f412747ad9cee) (w 0x3cee36887009cef 0x2c6441586d91c89 0x1b444824f3d8e02 0x1c3a482cf3d0da6))) (q (q (w 0x5844474f3d82da 0x1c0c59584089e7f 0x211426f868a9657 0x101c3e28c189e83) (w 0x3d1626f868c9e87 0x17942f085ab1bf1 0x223c5d8cc411762 0x7cc0f4897b108a)) (q (w 0x254c4bf81e303ee 0x2dfa7a3c1ef10d6 0x357a7a4c15d19ea 0x2abc4474f4b8646) (w 0x299410281ff10d6 0x29405480a7108a 0x1bc5324f4d83c6 0x46c0bd81d69e9f))))) (q (q (q (q (w 0xc046fd8f4e9ea3 0x18e42b94f4f81de 0x3c944474f538e06 0x3bc10281ff10d6) (w 0x3d340f181df03ba 0x25ec62b8b549e4b 0x1e5c2bf85851606 0x193c1ea8a43169e)) (q (w 0x315e1f78754969f 0x7241de808b1991 0x3d5604583029993 0x3d5e1f583af175d) (w 0x73262bc3eb18ad 0x3ce27acc3bd150a 0xcd47a74f5b89a2 0x3c940ee81df108a))) (q (q (w 0x1ba44c14f5d9e9a 0x7c234879e9ebf 0x126c029850b01a6 0x71c2e685cf0e02) (w 0x208c0d481a70392 0x1e0c3a48aa114d2 0x5842ca83bb0f12 0x1614604405387b6)) (q (w 0x1bac4bc40d382e2 0x1e7e17181b48937 0x1aba7b0c7c71765 0x27cc61446af898e) (w 0x3d8e19184090f22 0x32d27b2ccb70f31 0x5841dd4f678b0e 0x77408d8a669ed3)))) (q (q (q (w 0x35e47914a6783b6 0x3d3c0ee4f6b9ea2 0x29c0bd8a649e9f 0x8346bc8f6b14ce) (w 0x3d3e7a781de94cf 0x19f27b5c519037d 0x15846fc4f6d89a2 0x1a0a7b7c5e10bc6)) (q (w 0x1a0e2f1870d0dc6 0x1f747b8c7571851 0x1ddc5764f738b9e 0x3dde2438b449eeb) (w 0x1a2c58084ad089d 0x3dee37489869ef3 0x1c0279ec1691e79 0xc645aa4f7d8b0a))) (q (q (w 0x3e06333844e9eff 0x1a2a7c1c30705e9 0x137c2f14f858cc2 0x14547bc4f87843a) (w 0x3e2e04d8f589f13 0x126a7c6c2a119b9 0x25ec0fb89050b0a 0x126e4c4892307aa)) (q (w 0x21ac0f18f4d1965 0x25e42c28cd1120a 0x248c1ea897b0dd6 0x3e3e24d88b11312) (w 0xbdc25d82ab0915 0x33543d78025004e 0x72c79488d902da 0x163404d8be10392)))))))) (q (q (q (q (q (q (q (w 0x29a448285850b22 0x1e644f98a0d159e 0x25440fb84070f22 0xf544bd88d712fa) (w 0x3e3c48389891246 0x121c540416d9316 0x78c531815d0917 0x1614668890510d6)) (q (w 0x260c15586eb12f2 0x248c1ea897b0dd2 0x22c47c789071312 0x261a0b6c98b02da) (w 0x26240b687af8d82 0x3e3e2f68d9082db 0x339224dc49b1161 0x126c4c54f919e42))) (q (q (w 0x3e4e1068a628937 0x16544bc888f0302 0x1a470f4f958b0a 0x298c0ef88450142) (w 0x3e5448281e30416 0x48c49183d512f6 0xe5c4c5849b0166 0x26240b683a110d6)) (q (w 0x261c360898882db 0x26240b687ae8937 0x3e567a983bc82db 0x1d727cbc4871831) (w 0xc5c793443b8876 0x38c35c475d87aa 0x381e26b8e069e4f 0x325a7ccc2ab0771)))) (q (q (q (w 0x325e1de83b901be 0x3e6e04582a115bd 0xe3c7128dfb1a39 0x24f27cec2731a4e) (w 0x3e6c1de416d82da 0xeea7cdc1711462 0x1b843d74a299452 0xbfa7d0c9891f3f)) (q (w 0x5b27d1ce25058a 0x474532416d9f42 0x301614d8c049f4b 0x325a2dac5b50cbd) (w 0x92c3c8839f0f06 0x29d232fc2ab0812 0x3ea604a8fa7890e 0x137631784dd0d19))) (q (q (w 0x19447d5c6d70cf5 0x1b04581865f0496 0x194618b84090f2e 0xefa7d6c53f1b55) (w 0x98c0eb815d16d2 0xaac51a82f10116 0x33227d7c7770e4a 0xdec1c74cc982e2)) (q (w 0xe5c7ce4fb186ea 0xf545048407060e 0x26243608f7a9f67 0x3d247c68ade9f6b) (w 0x3e360b6893d1246 0x2d5c6c886a70729 0x22c47c680a70152 0xf5437589791f36))))) (q (q (q (q (w 0x1e443c189f304e6 0x254c491893d1f66 0x2dac5338b7e9f1b 0xa8416288b1077a) (w 0x3e7417f8e251992 0x3e34375830712f2 0x3ed4360898704e6 0x1e444f987831312)) (q (w 0xf5451789531f66 0x241c491898b127a 0x3326367867a94cf 0x2d5c18a8b811089) (w 0x84c04581db165e 0x2dfc0b888b11e92 0xf540b686eb12f2 0x3e360ae893d1246))) (q (q (w 0x197c18383151e81 0x25f44a8864d0caa 0x248c1ea816d11ae 0x3cb43be465f927a) (w 0xc3c1848a1d1046 0xef466e87870f06 0x197c7c682ab07aa 0x260c1558651130a)) (q (w 0x25f44a886910dd2 0x24f449183d511ae 0x299c51786031312 0x19464c487af1316) (w 0x197e6128f790bc9 0x1d5c533c09b1461 0x26247cf86509e5b 0x2d1e2438b468ca3)))) (q (q (q (w 0x19ea7a0c26b1c4d 0x182417a4f798c0a 0x3dbe1178f6e9f1b 0x21142b0820510d5) (w 0x25fc7c385e1187e 0x3d1c45881e312a6 0x22c40f18f5c9f37 0xe843b74f5d9e8e)) (q (w 0x3d24531808b10d6 0xaac2438a8102ba 0x1b044c386e91306 0x248c1ea81e302da) (w 0x24f47a388b112f2 0x241c4c4876f8ca2 0x5b47cd857f1eba 0x3d2649e898b0ca2))) (q (q (w 0xaac51a8b370779 0x7ec52d886a966f 0x223c0a2844f1f3f 0x22c42ce85970b32) (w 0x254c4bf8f471f36 0x211426f865e9f67 0x3e6c7ae8907062a 0xc1c0f1895312fe)) (q (w 0x5b43288fb31e92 0x13647cf465f927a 0x22c42d88a8f111e 0x254c4bf8f471f36) (w 0x19440b6893d0cbe 0x5f40fd888e89b3 0x7747b78b5710d6 0x3c947a6884503be)))))) (q (q (q (q (q (w 0x22c40f1895312fe 0x1ba4485465f9e8e 0x5f43fc8a651306 0x223c53180951cc6) (w 0x248c10281ff10d6 0x12f47a388b11316 0x197c48381e30bc6 0x3d2649e816d0ca2)) (q (w 0x2d3c3608f7b1305 0x21147b7886b0742 0x25fc4c48a2f1e92 0x78c4c5892312a6) (w 0x261449e816d0ca2 0x1eba7a4c97909b2 0xc5c4c48f490dd6 0x5b449e865f120e))) (q (q (w 0x197e26c89850ca2 0x3c943b7c76f120d 0x194449e8f471162 0x28ec3b747af8afe) (w 0x3d1c458816d0246 0x261a3b7c651127a 0x260c54f86e91922 0xe845218b4f0f26)) (q (w 0x1ebc422876f10d6 0xf5426c898503c6 0x15fc328893d1246 0x37e452d476f92f2) (w 0x7ec0ff886b108a 0x165c2cc888f089e 0x22c44a9897f0b3a 0x3d347a747af9e8e)))) (q (q (q (w 0x1dbc1838317120e 0x22c432f89890f5e 0x78c0b6893d1e8e 0x262c26c89850ca2) (w 0x2e4478e416d9f42 0xb5c03a44d98b0a 0x444089849f00aa 0x2f0c0d483bd0e06)) (q (w 0x1d5c3a58725153e 0x5841ed87dd0fa6 0x227435888a080ab 0xc5404a82f280eb) (w 0x1b1436489de8ca3 0x278c2c2899a8cbf 0x1d2e50985d08d63 0x25323b7c6c51335))) (q (q (w 0x114430d47af8d8a 0x296e3628e889487 0x2d3e38a873f02f1 0x288e0e58a2305ed) (w 0x2bca5c8c6c71399 0xc0c0114c918122 0x17342958bec9e93 0x149c46a4bed9796)) (q (w 0xf8a293cbed0a46 0x1940de43e38f1a 0x98c02e82f68f1b 0x1324263885291ab) (w 0x2e4e0b18b9297db 0xbda7a6c2930605 0x3d763b98f4f8136 0xc0a7bdc1151471))))) (q (q (q (q (w 0x21f27cdc32d04d6 0x1b044e04f9f9e02 0x9840098ede9f43 0x3ece334868a9dbf) (w 0x3ed619d8341104d 0x2e4a7dbc16f19c9 0x26f477d4b938b0e 0x3ee604a88549df7)) (q (w 0x3eee18a8095165d 0x25225c2c3171709 0x25441f4fbd898e 0x2e143ec8bd09f7f) (w 0x26c2438ba08fb3 0x31be2638c6e9f83 0x211a7e1c4871791 0x23127e2c8590b0a))) (q (q (w 0x58c4cb4e0b9c16 0x161c7b04fc79136 0x265c4e8809b0392 0x3f2644d88bf1f8e) (w 0x161c7b0cf611a1d 0x164c2c787a89f97 0xa8413182f69f9b 0x3f4636088549f9f)) (q (w 0x27827e9c7571a1d 0x1b044cc4fd58d82 0x3f6636088c09faf 0x33ba7edc1710a4d) (w 0x11447664cef8992 0x29f454f8bfa9d9b 0x3f7e1378e269fbb 0xe4a7f0c6c513a9)))) (q (q (q (w 0xbd42058263072e 0x10bc21486149fc7 0x3f9e581867a9fcb 0x6ea0c1c1870305) (w 0x1b0442b4fe98102 0x3c4a7f6c8551fd7 0x2272789c00d002e 0x2c0cf4fef8b2a)) (q (w 0x20c0db4ff18012 0x3fa61fb8fe89fe7 0x383625980e91c19 0x389a0a8c10502a1) (w 0x91c7744ff58522 0xa3e14783929dd3 0x266c4f185851fb5 0x2cfe59f89d49fef))) (q (q (w 0x23561c988d50e31 0x4625b7c3ad16dd 0x161448247338e66 0x8f411d82f69ff3) (w 0xe9c1ab8e969ff7 0x3ffe1b08ce49ffb 0x268a706ce0d0375 0x400e4d590018d86)) (q (w 0x38438a873f02ed 0x80c105883281c3 0x1c5632f849a82ef 0x1f6a39fc11d0f7d) (w 0x5c3f050058d82 0x272a803c013001a 0x260657e89810d92 0x1f7a57ec17d17a5))))))) (q (q (q (q (q (q (w 0x2f4e009800d002e 0x263c46d89551519 0x275c2c28994a013 0x40360ba8718a017) (w 0x4032147c28f02b1 0x206460c500d82e6 0x366e1318d9aa01f 0x2534808c6c31289)) (q (w 0x40560f58888a027 0x2222609c2ab1825 0x1cc446c50178b0e 0x4066362893c8e63) (w 0x1fce15587f31831 0x3b7a80dc2e90d0d 0x5840e4501d85b2 0x1f32810c1eb203f))) (q (q (w 0x58c6274fd39fa6 0x26c8105023890e 0x408649788bd1132 0x224404d81eb1dc9) (w 0x2752812c9251166 0x343a813c9350556 0x2142814c58714f2 0x20ca815c83d0556)) (q (w 0x3a22816c1eb03ea 0x22fa817c3f107da 0xbd40e48ec19d82 0x266a818c7770eae) (w 0x27544f1889f1a1a 0x5845845033926a 0x278c44f88c3206b 0x343c8125037926a)))) (q (q (q (w 0x37566ea88c4a073 0x40ee49882ab13a1 0x40f649b8a311189 0x21246b080950ff1) (w 0x3f4e7e98bf6a07f 0x2436095890d1d2d 0x41060e58a850771 0x410e12b825b0691)) (q (w 0x20d23c2c22d0f09 0x24ca689d02d1a26 0x22a2385c6c10e16 0x1fe445f50458136) (w 0x24c2823c8a9118a 0x16543844b299652 0x40a62639028a093 0x221a825c1eb1785))) (q (q (w 0x413e772904da072 0xc6441e81611065 0x1ee425b50519ace 0x40e440f88a8a0a7) (w 0x409481e85cf1c9a 0x1dd45418aa114d2 0x357417a8d5d0ee2 0x3cfe79f8922a073)) (q (w 0x215a82ac82316a1 0xf9c72d50579e3e 0x3f6c7868526a0b3 0x1b142c3889e8a4f) (w 0x43c82545278a4e 0x13660fa84d8a097 0x1ae282dc339082d 0x2fec38080d50a0e))))) (q (q (q (q (w 0x2a7c0d3881f18c2 0x1d3c3a38a8315aa 0xf6c04881e71a1e 0x21e4104894881ab) (w 0x7dc0f888648a0f 0x7dc104885c8d73 0x218c533885ca0bb 0xcf4745505f90da)) (q (w 0x3a2e20d8419066e 0x5c009800d11b9 0x266c5c9889ea0c3 0x1b1408a887c9727) (w 0x7c40f5885a822b 0x21740fe8880a0c7 0xd0c11b5065a0c6 0x2f4a833c419082e))) (q (q (w 0x1b144ed4bd39372 0x98c0878b70a0d3 0x121c810506b8722 0x17443ee8757204a) (w 0x3f267e484c719fe 0x3f22810c09b2051 0x1b143aa50298136 0x299c423506d9d12)) (q (w 0x8ec6aa506f907a 0xc6433f82f50c52 0x24c453389969aab 0x35563618d54a0e3) (w 0x24d2830c99120c1 0x417c53390738aa6 0x154c744505f9b66 0x215c2a98830a0eb)))) (q (q (q (w 0x41de2e685cf0992 0x215c83cc6c51089 0x1dbe3b78978a0f7 0x41ea40bc337102d) (w 0x81c422507d812a 0x2134789507f90d6 0x216c1038832a103 0xfc440b4eff9dfe)) (q (w 0x1b147fb8aa8a107 0x154c4f14ff78a42 0x4114826508590fe 0x41cc431504d9152) (w 0x2ab47bd887ca0e7 0x1f743ab85210d8a 0x421e2ca889e9ef7 0x17442e685851c95))) (q (q (w 0x27742ca889aa113 0x3cb679687dca117 0x231444083851b01 0x368c8268f071e5a) (w 0x1f743ab87d30ad6 0x41dc2c290848ad7 0x421e84389e29b47 0x22c26d1cda32111)) (q (w 0x230a844c8451e36 0x1b0477d508d9fb2 0x4246113841ca11f 0x5bc7695093867a) (w 0x44c465891f126a 0x17e40e581c91462 0x228404d8d0e82df 0x173c26389fc9da7)))))) (q (q (q (q (q (w 0x217284ac5c30b9a 0x20c284bc1f5040e 0x426684b883503e2 0x315a84dc33920d9) (w 0xea45384a5b94b6 0x276c56489d494e3 0x99c4ea509d90ae 0x1b2c4e7509f93b6)) (q (w 0x1b1444750a19316 0x260a852c89f2147 0x23943b7888f1a1a 0x429e81986c51552) (w 0xbd2854c095108d 0x265c42390a90632 0x21f41038856a157 0x2612856d07f0d8a))) (q (q (w 0x172c2639069a0d2 0x1ba4853878914d2 0x226a857c5c3160a 0x389a858c87903fa) (w 0x1d3c79a50b39f62 0x42d60b083850722 0x332a85bc27d04d1 0x42a85cc1c90f8e)) (q (w 0x6d60da81bb0a3a 0x147629086eb0e29 0x42ee19b833917d9 0x42f611383370829) (w 0x418261ec2271879 0x3fda85fc3ef07d6 0x1d2a7fbc1f10a3a 0x3a3a860cd5d17da)))) (q (q (q (w 0x402c4cb8e8f8632 0x430e37b85851f8a 0x1c5264cc3f31931 0x3fdc29090c58dc2) (w 0x431e37687149fef 0x3fde7fb90c98a42 0x4302865c031164d 0x223a866c33d067e)) (q (w 0xce4029841707de 0x235c4a8897d1246 0x14e24bec7551316 0xec69150cf8a2e) (w 0x105a868c3930a7a 0x1fe472c830718ae 0x261404d864f098e 0x170c4c589231306))) (q (q (w 0x434e18c87f89cb3 0x8da86ac09109a2 0xfec20c8417067a 0x3d7a86bc25504ae) (w 0x299c3a78ad51996 0x262c49181710b0a 0x27fc8124f5f92f2 0x43663ee8757209a)) (q (w 0xfbc20b82e30379 0x3241738416a1b7 0x436c11b50dd866e 0x35d42c28b96a1b7) (w 0x425286fd06111fa 0x43662e18b0521b2 0xbd4837831920e1 0x43863ee87770eae))))) (q (q (q (q (w 0x3a24871c6c31361 0x368c6d950e5904e 0x7244f987d10ba2 0x5741138d5d17da) (w 0x4092873c1bd037e 0x1d5c874d04d1e5a 0x2c1484a87dd21d7 0x3b7424390dea1db)) (q (w 0x36cc6eb50dfa0c2 0x368e83b8da31f8a 0x2a0c3e88be32065 0x170c582874f13e6) (w 0x40940b88bca97c7 0x2c145f1905f209a 0x40ce0f8813d0b86 0x16140b885531795))) (q (q (w 0x418447e8d751d12 0x40f44ce50ef83e2 0xfbc209879ea07b 0x35745098da28f3f) (w 0xfbc1f590de9427 0x89c5b88307082a 0xe3c08782631426 0x2fb425c50f18722)) (q (w 0xfbc85e50f39aba 0x17c6aa909ea17b 0x12dc86183190842 0x40f4838906f0972) (w 0x2b3c581905f0392 0x44408987770eae 0x284c3ee87d10fae 0x4f46ae8bed1b46)))) (q (q (q (w 0xfbc657507183e2 0x19646ae823715e6 0x184429e4caf85de 0x2f8c04d904ea13f) (w 0x430e0f8813d21e2 0x1eac04d8be30395 0x43c1c68a131cea 0x105a878c1f1027a)) (q (w 0x439a87ac3392036 0x4252873c3ef00f6 0x43de5828be321d2 0x145441390f521ce) (w 0x18442b4844d0a32 0x14f429c8abb08ae 0x1aa446390f10726 0x430c1ab835d0d4e))) (q (q (w 0x1bac7af813d0b86 0x430e37481f11fee 0x43c61c585330c39 0x113c29d8611148d) (w 0x97463f83390ad2 0xcdc11380ce948f 0x2924567845121e6 0x425422187d11436)) (q (w 0x439c2bf85b7094e 0x9dc121807b148e 0x42c12e90f1072a 0x13c4352903321de) (w 0x170c21684e709f2 0x3fdc3758f5f027a 0x430c1d286e903e2 0x72c61e8be2a1cf)))))))))) (q (q (q (q (q (q (w 0x284c86f83370136 0x1ab261ec1f1027a 0x184c2b490df8a2e 0xe5429e853908ae) (w 0x3d7c09e85c321ce 0x30f408781f11fee 0x1bac37490c3074a 0x35745088da2a1cf)) (q (w 0x106c0de822702ba 0x1732508c3ef00f6 0x28445828be321d2 0x146428a88270672) (w 0x15a42fe8abb0a7e 0x243c30b88c70a72 0x1a9c35483871cea 0x30f408790e706ba))) (q (q (w 0x4f42e190c3074a 0x7c47fb86eb1ebe 0x43c8684a118dd2 0x2ff41ab86a9187a) (w 0x3fdc3758f5f05de 0x2f8e50886e903e2 0x2c0420d822720e1 0x42c2b483ef0f3e)) (q (w 0x139c278903321de 0x2c0798ff116b6 0x170c177839516e6 0x7c47fb8f5f027a) (w 0xe9461e810f1422 0x1e7e37586e917c6 0xba43ee81bd21d5 0x12f457d85d105d6)))) (q (q (q (w 0x20760f8881d0672 0xcdc066822721ed 0x209c40e907109c2 0x113422485190a2a) (w 0x116429f8ff10ad2 0x14e46918d211756 0x43c3cf86a90a7a 0x28445f183a5187a)) (q (w 0x3d7c09e85c30dd2 0x1e7e0f88ff70dd6 0x43c86b90931425 0xea42e1826f0726) (w 0xcf484890d6903b 0x35748708da29423 0x292c5038e2a97c7 0xe4435490d09fe3))) (q (q (w 0x20745088a13021e 0x170c7af879f0752 0x1bac7fb81f1027a 0x24dc0b8899c8f3f) (w 0x275486a8856903b 0x41cc842855313fa 0x10641f58e6e9ebf 0x99a737d0bd044e)) (q (w 0x1b0c4ed50338632 0x41c62e885bd142e 0x36cc4fe8f5b10ad 0x4f42e190850aa6) (w 0x430e25385b6a127 0x1ee1f7807b0379 0x223c682c2271a09 0x13642e6884500aa))))) (q (q (q (q (w 0x248c3aa8e130b0a 0x25e44c588d712a2 0x435e0f8813d0b86 0x438649686c31269) (w 0x13c5d6847d0a75 0x211c0b8883c88fb 0x2eb60e581c70122 0x922873c4490ad1)) (q (w 0x1e7a874c1310272 0xfac728479f8dda 0x96c32c8349046e 0xaac04d8a22a1d7) (w 0x2262877c8cd0ffe 0x41264eb89d12092 0x43de2ca81611a29 0x1f742b587572049))) (q (q (w 0x1744264902a8ad7 0x2fec4ef502585e6 0x42142a98db31b62 0x1f44815c5cd20e6) (w 0x27cc5418ad5153e 0x26c58281cb0e9e 0x4f42e18a130f56 0xc1c84850f983e2)) (q (w 0x284c87c8b7121b2 0x43c1c782630dde 0x424609e81f10f3e 0x418474f83cd1ef9) (w 0x89c6828c8311fa 0x3a7c582902a9d3f 0x2a0c56a8a9f0fa2 0x26c0e5874f13e6)))) (q (q (q (w 0x7c409e85c31426 0x40ae08786ef1d3f 0x154c4fb86c713bd 0x43f68478e88a1f7) (w 0x43ee09e85c321f5 0x284c87fcd0521f9 0x1b0c4e55101a1b2 0x1bbc88049cb8d82)) (q (w 0x4f484883a52056 0x40ae087879f03e2 0x107411b83ef0ca5 0x2bcc1838e5d082e) (w 0x40dc4ea46539aba 0x3fbe7f789e095e7 0x2bcc2a986c10b9a 0x1d3c4f98a830fa2))) (q (q (w 0x43bc32987ab1472 0x4f42e187150262 0x98c3cf810f03e2 0x32bc83a4653806e) (w 0x170c17790eb2182 0x2762657c1f1027a 0x2bcc2e886c1098e 0x1d3c4f98a830fa2)) (q (w 0x1b044de50759472 0x2a0c81b50919382 0x28e483a874f0aa6 0x42447379037a092) (w 0x7c472c8131195e 0x98c3cf810f1fee 0x40ac1c78653006e 0x2e8c5dc868a806f)))))) (w 0x174407e8339097a 0x1aec087814321fa 0xca7 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,1425454),(27,2810156623910404786451094879792567775412871193),(30,3122293541407430269144091266337316039026720785),(31,8302007728900605739158),(35,65289410570967669760229511),(41,20771215915279992755492794126762762269),(42,480499473145944359174848778923432426545168),(44,747805852612901954708832616486),(58,9298248970029465772060),(61,66498041301226114029617291),(66,9334975834338937225364),(67,343044507442768502263795587876567878074506),(68,111611974123661),(70,1094498417932353582),(89,133603012108435),(92,941344690694856838),(105,309514329630138465305336471574),(106,20771621551100221182406549306788233233),(112,1683603422718953213516427619811334),(114,139104396050625),(115,544757696257681158551681302668),(116,8117414157133615882380),(121,118761685573767),(127,12483190842),(128,873791246241448070),(138,83568722436119),(159,4612194984015260246045),(162,8892357587952331268290),(168,55617266144289887205113992),(173,1013416029702004872),(182,117660630597718),(183,389313934844046507426483036266706684289038),(187,702640713217089569),(193,7896048723000072126550),(204,981886983952629915),(205,64080595611984007657504902),(215,121508115734677),(217,557139818393957665187208216715),(218,465519862336850895076083253388),(226,264946674421090795667916505102),(288,194621209362531),(289,873790146729820294),(290,873792345753075846),(291,873796743799586950),(292,124804368777350),(293,155186539809360769894013406616960666820642),(294,14905419600110310195234),(295,720663361889640587),(296,873793445264703622),(297,873797843311214726),(304,107214464712872),(306,16241868858),(307,2535581007247682056356713288040480),(308,1324114368224616454),(310,1085494517078286505),(316,1035923583082487942),(320,896308694488260742),(324,10066796595),(326,1053944579802652841),(327,7969822195093433688214),(334,70427603630808318149271692),(335,70124486732194071539032209),(338,2170465435547780508135207559380998),(340,225322920576877649162462814225),(344,10994736881380184383498),(353,1053937981860438154),(354,1053944578930204810),(355,1053944579064422538),(358,16616688737389691836617105506075492358),(361,212523165492200682788326650029407069528578917757329434),(393,13577348635934796931113),(399,123616834470152191827386402),(423,1094495120404390089),(424,1378164161628233746),(431,1089973376486105234),(437,1013428126947156118),(438,114859759342597481028821024),(450,69289822828910869351608530264234631194),(484,842269348727054478),(497,2515266397298923014271456770277404),(533,128657491845258),(540,118761685827737),(541,2434171433598455653919885563068482),(554,15053002578592818323462),(558,117661167575174),(559,126457260597382),(569,4381532844222440085561630317002896),(574,64986588856281901023961222),(575,7708187196958688130282974519984208),(576,65289669010057027776749704),(581,32342160285461448380203034),(583,119860459298954),(584,128656552321162),(585,131957033337000),(589,16242098262),(590,2515288693821595332952751874785324),(592,119860794843274),(593,8523422688884410425519),(615,13577312604388663763017),(617,1040449725516660871),(620,309514329630174494103362068497),(622,1085494517279621265),(629,16241623068),(630,12470512451469814947858),(637,995415378779332754),(638,1089990970819895442),(643,8855301930079440609313),(644,15938423776683032313870),(648,1103500670391722134),(654,1794135),(658,37782510927659966457446429),(659,56220806433130451476676639),(662,10551929462364255281166),(676,123155503587415),(693,32247190064265525077327715989058024848809313820704),(699,133055739748507),(708,106113609998385),(719,9335079443522806939842),(720,8412710713539151020189),(721,134706416525492),(724,626471413208890032881357258924),(729,9335079443521531822237),(730,2515296122368525333366585419956258),(732,8265136760400859725980),(733,1135030266232520860),(734,12987016787981636993041),(739,940872212958198065235281543201),(745,309519165923789295375412863002),(751,2434178864865468816020628893401122),(757,118211795427475),(759,15705358563),(760,16242262243),(784,13577348635934797389872),(789,62481017768964913116192491671568973864),(790,2434149150677748454006948261855266),(793,128108541313192),(794,1135039063399416012),(802,16242286819),(808,1360122824748253201),(809,79614792155901174929760012019575828658473335309591445160475985712090288750617),(811,4237577169922119083631047376055497164277121058),(812,72542670448848202592682128),(813,13429734148749316948012),(814,1040455773099180175),(815,1982551),(822,1135039063399415980),(823,134702658117778),(824,1080994218401956012),(825,1135037413930541228),(826,1135039063399211180),(833,76473561115164140616687776),(841,4612203982417885093917),(844,12802603387139589029917),(847,1080959577744744497),(849,134704335896755),(855,34155733486830477644267549),(856,1135026960918650973),(860,864774697848676383),(861,138554908754100),(862,134706416484532),(863,138554908549305),(870,1837534626316075094),(877,7969961801734012715143),(878,1020099166546597742856454406176),(898,16242262122),(899,4746623645332425949806445384384559),(900,34155733486820580227538966),(901,40213893416902412143462889460840398895),(903,14351864145614343323654),(904,1860046026913169450),(905,14499438098204019736582),(906,1982678),(907,14315123789751604543522),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,1878104952422088730),(912,3023169),(913,1504242962169978911),(914,3547451),(915,37783101309053563839332412),(917,8855139785649448001595),(918,3547409),(919,14499591230488700059682),(920,10293733599277256081474),(921,14462634676551925514246),(923,3318039),(924,2351385),(925,3449113),(926,3547417),(927,5829860261057596014622),(929,3318043),(931,3416349),(932,3514653),(933,29319698112917294823948302),(934,3023135),(938,963869287847886934),(939,3547423),(940,14794739135668052885538),(941,14499591248083033849922),(942,309519165923789298674753200160),(943,1819520227806593110),(944,788217906391629963),(945,3186983),(948,3350823),(949,3187043),(950,3186987),(951,14631485530),(953,3481903),(955,3547439),(956,34458075442046894512341010),(958,13355929156955920621615),(959,584376614251204040031361687691),(961,3383611),(962,1085473625417654417),(965,8043483046404751335483),(966,66497856824778177679360139),(967,80273610948675),(973,3547457),(974,3285347),(975,623995229164528081794001788953),(976,3285357),(977,1058448728514674830),(978,3318099),(979,14942313105852063088706),(980,15052993570294320398402),(981,1085473625417687185),(982,12323465468966217580558),(983,12885614656),(984,37783101309046965628436494),(986,3481935),(987,3514703),(989,3187027),(991,711649014735487006),(994,2842945),(995,2842911),(997,3514715),(999,1035908187906162790),(1004,34156139337732941200875552),(1005,1089951383434608754),(1007,1080944184179867760),(1008,702641815480746012),(1011,1008911880251637793),(1012,68917073721255315042222240),(1014,8929061902373264695465),(1015,37783101309053563100954672),(1016,32644945066125572801159182),(1017,264948790484262715057731133471),(1020,309519165923712734181814820878),(1021,80273610948728),(1023,1053922586415644778),(1025,4612208486017445355549),(1027,1040450275608092807),(1028,32342381650910976496189482),(1031,3383667),(1032,8855301942176215605295),(1033,15637995687),(1034,436897544447148049),(1035,869298093786652817),(1036,2842959),(1037,3449209),(1038,9298140900131283918875),(1039,11585118278274758623261),(1040,97866602373255),(1042,1715933586945441880),(1043,1026919683100868776),(1047,76171219020309195453202601),(1052,1558304301049856026),(1053,972895730502123655),(1071,684627416971264024),(1089,11806208973589243494429),(1090,4169450593403546238990),(1106,1085489020191482032),(1107,1589839395187032124),(1123,127008023134343),(1124,37782916796570231252451357),(1126,837749804301860922),(1128,864771402066083904),(1129,32342160285460896812359702),(1130,551307616501095960417572125566296085610502),(1132,14315123807345938333762),(1134,981864992377716826),(1136,1008886590141939808),(1138,16913186940),(1140,34457559077345611443757074),(1142,1040450275608510665),(1144,126457998590099),(1146,109411771653769707727052827),(1148,34156139261156903793066016),(1150,1135006073687965820),(1151,37783211944482009621430304),(1154,37783396411922745173442592),(1156,1089973375546343570),(1157,1089998115900219527),(1158,65289927314005957083865224),(1159,127008761258150),(1160,100953275899622720009322576),(1161,127008090284167),(1162,15385147557460469604381),(1203,720663361889624199),(1214,23021338319071921384502029610943924352942359183391),(1216,16242229462),(1253,16242229369),(1266,1094495120471548102),(1267,8264925050529462878257),(1268,13429788191944845393964),(1269,864786795631353905),(1270,1504264404458881094),(1271,1026942225639678146),(1272,1292591923034980366),(1273,3383583),(1274,2629919),(1275,1035951069798907993),(1276,11806479192865622130720),(1277,1292568831210160160),(1278,1080987066072694873),(1279,10551947470165694996502),(1280,708167595791306944670606041110),(1281,1292568830941724704),(1282,8264979067335235330075),(1283,1008925627771396248),(1284,11806479192865622065184),(1285,8412692696941886718105),(1286,3383599),(1287,12986944725439260139551),(1288,5111721875595354611154390537666705),(1289,41875103823753442969047033909250088982),(1290,2892091),(1291,8855473062466563088465),(1292,9298244509318174605513),(1293,8855477612254001168582),(1294,3481963),(1295,11806425149669892284448),(1296,8855419025868775497821),(1297,14206428078128464511811598),(1298,8855139778499468304443),(1299,792347517355601883927392223264),(1300,11585383973610343055383),(1301,8412683683694915035271),(1302,15436791929),(1303,1884374),(1304,10551947470165694996494),(1305,102815478497427),(1306,11142315338119512449038),(1307,747772005199160331514836926478),(1308,1288055334098952214),(1309,1013406134097330321),(1310,1058470721632542810),(1311,118208171557006),(1312,12349259815),(1313,127558852329543),(1314,14020088512500382261301),(1315,2687554254885209708748682713057992151741431958),(1316,109962371203209),(1317,118211527385238),(1318,7933005284633293947047),(1319,126457864577158),(1320,1364608281359892494),(1321,19647258443765338347929626),(1322,1013416029701980302),(1323,127558852821167),(1324,19647258394216945615552526),(1325,64684652643874409897328797),(1326,3121505),(1327,1013428124329910414),(1328,29319808829428677921341469),(1329,87971601793177),(1330,963850593868234838),(1331,10551947470166701637663),(1332,3514721),(1333,1040450275608019079),(1334,1445708812874547232),(1335,68917073748282960992985282),(1336,132504104542368),(1337,1085491219751575712),(1338,2951812344557387202574),(1339,2951794330158877687822),(1340,1292586425543950368),(1341,3121473),(1342,3383643),(1343,2892123),(1344,27808651491857247890653210),(1345,3416379),(1346,2580767),(1347,3121499),(1348,1134987379708313724),(1349,6862904954082770862138),(1350,2028448957264014187371642338213922),(1351,9335079445721964413122),(1352,11806425149670160719904),(1353,1085494516742742186),(1354,29319845722916825407553568),(1355,19647258430254539801411598),(1356,127558852591791),(1357,1950085030084919310),(1358,127005539819670),(1359,3416445),(1360,3514655),(1361,4427475311459307946008),(1362,15034138720),(1363,1876182),(1364,14362820666),(1365,10603913246),(1366,14362591262),(1367,720663362091032723),(1368,842261101920067731),(1369,869282149525782664),(1370,2892079),(1371,1589797059895279630),(1372,986407080079573139),(1373,968356393055764614),(1374,1058448728581857446),(1375,788217356300238987),(1376,842269348257251467),(1377,14430003350),(1378,16241918016),(1379,1085473625686343855),(1380,2535581007247682056356711945732113),(1381,19647258394225192422604814),(1382,986406526632845459),(1383,3383631),(1384,2892111),(1385,194069171585038),(1386,3416411),(1387,2744607),(1388,157785287868430),(1389,1085473625686253728),(1390,1139543209829310624),(1391,127005338452110),(1392,1134992872366907451),(1393,8486340029205837258813),(1394,8929061886975671803965),(1395,72846193360509896198996128),(1396,15503745190),(1397,19647110820264355939139598),(1398,1360113478899384351),(1399,116560246309013),(1400,8265123215508995563547),(1401,777502515631768517173306130479),(1402,1058442130840871051),(1403,972895731307430035),(1404,1080987620124303517),(1405,8892393619499202773160),(1406,5866771764703841624203),(1407,8486340030308973068315),(1408,132505715417264),(1409,3481969),(1410,1135030266030686301),(1411,3383659),(1412,94905289007684416478355482),(1413,11806208971939372072977),(1414,19647110820272602746191886),(1415,3023211),(1416,716158662750707862),(1417,968361341596418201),(1418,2974017),(1419,118761685803158),(1420,37783211921949166198521888),(1421,720663362091008147),(1422,9298010295746184970396),(1423,436899746356125713),(1424,623994626325274099663716581544),(1425,1855518784631537696),(1426,19647258443769736931311642),(1427,133603213492374),(1428,8855274904080005603375),(1429,7708108003858232444792497196466208),(1430,11142315338119445266446),(1431,19647258394225192691040270),(1432,8265127720761850642528),(1433,8633913992245169733770),(1434,282280555275775397087943393298),(1435,32340979549718945017839630),(1436,5111736730875826035722638203281564),(1437,5111763965556690314089785361506460),(1438,76171218835662161023672476),(1439,1053944579064004651),(1440,3121467),(1441,8892393616199057277072),(1442,32644945066126123295170586),(1443,13355929156955450859567),(1444,3416427),(1445,65591900464948588764602508),(1446,119311374540934),(1447,1825580289944514897476308764278790),(1448,14020088508102268911676),(1449,118210050703507),(1450,13577366650333239574576),(1451,87421308977238),(1452,7084252354570109820987),(1453,118211594215559),(1454,8412710711340798935190),(1455,8892393619499203035336),(1456,9039931536143424225474),(1457,8412728726839155589314),(1458,1013430876397363357),(1459,8043730777923791315082),(1460,11141300275),(1461,105565532823704),(1462,8412728729038447247554),(1463,7969754636150751019153),(1464,1771099121151472033814),(1465,1035925782508257414),(1466,8486285988213157945478),(1467,106115020226720),(1468,123709555318944),(1469,123709823721632),(1470,1950091627960090650),(1471,8043744272225300602907),(1472,1013397337668722827),(1473,2951812335760220307470),(1474,13577312604388260847663),(1475,1094495120471548054),(1476,783707158931955850),(1477,1013412731167121555),(1478,118211594494102),(1479,869290946759630990),(1480,15436021875),(1481,539789009663046245628638388246),(1482,8412544054512267288723),(1483,27808651491856696322809878),(1484,1013430876196315281),(1485,127007620407462),(1486,1292566082363932698),(1487,11806479192865420607517),(1488,2730433392477196206094),(1489,73752592532275843088703636),(1490,1035926881885814886),(1491,4169401060405654667278),(1492,13356005721448725102666),(1493,109412682498185),(1494,708167595791243854139286085654),(1495,869298094524833945),(1496,68917073626653331433922705),(1497,12765628834750780399645),(1498,76171219020335037466517712),(1499,3948044635120968810538),(1500,72846525415409622799892653),(1501,72846340898429289400500397),(1502,29319698112917294823981078),(1503,29319698112917294823981070),(1504,87971600752655),(1505,10551803340134145040406),(1506,5756068777307792465944),(1507,515043509127709532471063355532),(1508,12765709902292852490266),(1509,29319845736440270149648410),(1510,716156463458951310),(1511,986376289995956366),(1512,1585329197751697440),(1513,1080962878159519856),(1514,3579064711052293357600),(1515,11621863147636018077725),(1516,1657386792527921249),(1517,309514329630174497402702397472),(1518,7342218522535402225678),(1519,132506655146153),(1520,1585333595798052896),(1521,2810220602312338421318658997729115638656663583),(1522,41875225666782005104206695762565955729),(1523,240188176272918691969226989599),(1524,109412398870107956040917039),(1525,8486475169637500256450),(1526,131951059804241),(1527,15975443353523779272733),(1528,3579082729849252003854),(1529,104577987070891935062900751),(1530,118761685926023),(1531,12765709907790410276893),(1532,240187873930747283524966146070),(1533,940939013525403965817992208413),(1534,1035929081311772840),(1535,1089990971021205705),(1536,97318121816214),(1537,106114818842790),(1538,127008761127081),(1539,37783212016548400826384464),(1540,29319845686869884500394006),(1541,8560329705974331482306),(1542,14020088512500382269497),(1543,12765561280203929632787),(1544,1855536378965262368),(1545,94904624852840169098043423),(1546,62870046267194771252543623),(1547,132506990280785),(1548,12765561280205473407007),(1549,8265109735504090824902),(1550,8929264583050610270409),(1551,3579064711052024610830),(1552,101165741334675),(1553,1558330689396105298),(1554,123709354016928),(1555,1418702609883824188),(1556,1288047087694594065),(1557,183631797157902),(1558,2951794321361710825489),(1559,9298244509318241714317),(1560,1292583126337929242),(1561,123617277192009961460531234),(1562,9298244509318174679241),(1563,4612172457219889520669),(1564,19647258430245742634549270),(1565,8117288055794293702795),(1566,23021260271908244398046142503883287013582719623190),(1567,72846193360509895997669536),(1568,123708816728209),(1569,8117414157133615824923),(1570,1441249191900184608),(1571,2951812335760220307473),(1572,981886983818403975),(1573,539798078599207464527251759242),(1574,87971601760271),(1575,4169297444625050714129),(1576,118761685827607),(1577,8855450584058294853776),(1578,720663361621205127),(1579,7896075762190894997590),(1580,1085473625619144864),(1581,13577366650333239771216),(1582,118761685434451),(1583,34155991687204313848217632),(1584,12765709898993713274909),(1585,106115489833113),(1586,4462655056206179564921321405194380),(1587,118211594076231),(1588,118211594018951),(1589,1085495067505336465),(1590,127008760471623),(1591,4169432588352093552672),(1592,1932097572630626384),(1593,66497856851808571939332244),(1594,972895731106177177),(1595,11806461196059701379097),(1596,1932097572362125344),(1597,104580053358429769665429575),(1598,8929206035155875692742),(1599,1085494518957662409),(1600,1558361475721682970),(1601,1085473625686147217),(1602,13577366650333239771233),(1603,869297544769175725),(1604,237499880882190),(1605,13097638680886774136866),(1606,132506990485680),(1607,34156139337730741036646417),(1608,14508844000472858901004305),(1609,127008761372807),(1610,118210788769875),(1611,6368958896100940945220405467365416),(1612,1139516820946133137),(1613,15975290227836303171606),(1614,133605160050835),(1615,1094493471136465043),(1616,12987052816778589241376),(1617,1089990971155439762),(1618,34155991763778153507848224),(1619,34155991763778151360233489),(1620,87971601793171),(1621,130873008645351149733797930),(1622,2974031),(1624,37783211944479808718872593),(1625,87971601784974),(1626,12765561280206010277917),(1627,1932106369059225632),(1628,73451099037217024275710150),(1629,940931148534689183821508083744),(1630,648596970684858415),(1631,80823769489455),(1632,11806208973588706623517),(1633,873792346357121158),(1634,309514329630138468605683433504),(1635,14020088505352482938909),(1636,13577348638134156230704),(1637,1558304301117038618),(1638,309517654212968340240143351840),(1639,309519165923712737481087778833),(1640,4464548965583463874585),(1641,1445681871819456526),(1642,123615100291544634567647238),(1643,11806479192865420779552),(1644,11806479223652350337056),(1645,117269494144196338226946082),(1646,37781330205425513064038426),(1647,8412728729037172129949),(1648,68917073725758914401157277),(1649,11806208973589042167833),(1650,122105197422654854925770786),(1651,29319808829438021958082586),(1652,792729752825897095),(1653,72846045714490915384860847),(1654,1085463728873414798),(1655,37782510941170765541007377),(1656,1085463729074946190),(1657,1085463728604979342),(1658,1013397337870123150),(1659,1013412731167154318),(1660,1630361895557619754),(1661,1589821252104241226),(1662,29319845736440270149992480),(1663,4169401058205691543566),(1664,19647110815760756311769105),(1665,869287647553724561),(1666,106114483200145),(1667,869295895300276381),(1668,1855536378965327904),(1669,11142342353119804006414),(1670,94905289007702009469853725),(1671,10551947455322220896270),(1672,134706416476340),(1673,711654512695975969),(1674,309519165923766777377276010522),(1675,1085497268004839597),(1676,13691871370),(1677,73148055835457595490033799),(1678,873796744135131270),(1679,8633913992245169840270),(1680,1035946125889290383),(1681,1035946125889290374),(1682,8486488680432355401862),(1683,127005942472854),(1684,7158124910807975280774),(1685,1008926719497068587),(1686,11806208973588706598929),(1687,968376734960574611),(1688,48060409819999336426815512),(1689,69823878766432928203858114),(1690,73148498426724169733521542),(1691,968382784086392978),(1692,1445681871819456550),(1693,1085473625619234989),(1694,128107534688406),(1695,73148498426724169733521551),(1696,127008760782983),(1697,972895729025728659),(1698,599230686903771275052352454802),(1699,995413729444282515),(1700,96718677547955175890878481),(1701,87421443252359),(1702,716157012677836886),(1703,873799493921005706),(1704,10066747431),(1705,8302030247994227081244),(1706,4103748197735740698328856430880566353256857606),(1707,703177750965524787600633831443),(1708,4169279430226541232145),(1709,131956832125040),(1710,86871082655759),(1711,1657386792259026961),(1712,1008885488952279121),(1713,118209446797447),(1714,842261101920100502),(1715,8855274911783164182555),(1716,12987070831177165439005),(1717,1504264404458881038),(1718,864777994169081871),(1719,8929034874177625145458),(1720,69521647212432485109850214),(1721,70729134154481968390389898),(1722,837768498281513018),(1723,788217906391597191),(1724,788217906391621767),(1725,190770636734478),(1726,1085463728873529489),(1727,8412526042313250930856),(1728,810742502202261534),(1729,37783101309053013345042446),(1730,37783101309053011197304846),(1731,864790096045736000),(1732,7084337941660231131200),(1733,9298244509318241452204),(1734,842260551761551502),(1735,72844938756707060769087634),(1736,1040455773099180166),(1737,1094503917571063974),(1738,1094503917638443174),(1739,101716571013289),(1740,76473561164692741804105885),(1741,127008760193063),(1742,91270203826323),(1743,6862977020473640075402),(1744,52594139911488624389079174),(1745,106394770266968808303108128),(1746,1013397337601654926),(1747,601703846640862854327546560650),(1748,7379593943677947527302),(1749,1585329197751664672),(1750,123159598211216),(1751,1008925627704213656),(1752,702645111263797276),(1753,981868288160776281),(1754,1049465171444301974),(1755,72846340947976033335263408),(1756,5111766453829513031604081840570506),(1757,101716973633686),(1758,8264979100320718872634),(1759,227054520451086),(1760,282281160255261575416230772770),(1761,1504261105521393734),(1762,1504261105521393678),(1763,968361891486474387),(1764,8301958174457740894356),(1765,8966153565944704819334),(1766,788217355763310608),(1767,73148055835466941607329927),(1768,968370137823658119),(1769,968361340858089606),(1770,9298167906338033598497),(1771,1585320401054203921),(1772,968361340858146959),(1773,599227965676726780499659473039),(1774,968383331963191431),(1775,7969961801183921356935),(1776,480374841093338395980164317318),(1777,9298172442926029996188),(1778,8929278042715825545322),(1779,76170628652458287555674268),(1780,869297544769216672),(1781,851283146326794409),(1782,1135028616763613340),(1783,8633787863964255625246),(1784,123705796304985),(1785,36574175493945280184918033),(1786,1040455770549117063),(1787,1044962120163614886),(1788,8412728724089973784721),(1789,96768768532615),(1790,8892141388779454971934),(1791,8892141388778314014750),(1792,65289410570967669760229521),(1793,76171219020334487710736585),(1794,72846193360509896266252482),(1795,8892357580805304238225),(1796,131957033476281),(1797,9298140884736309698590),(1798,321263112565330333312722423503567937839244),(1799,1932061834408574990),(1800,8892366575357960495272),(1801,123159664853081),(1802,5829855740962542395422),(1803,106114684625056),(1804,131955691233424),(1805,8080547694432385982598),(1806,1135035757280059467),(1807,675620217716523094),(1808,64986330633393365083832350),(1809,564559297457987292910505312390),(1810,96768768655499),(1811,1089973376754548902),(1812,626471413208890030131974209708),(1813,8486475169636828758150),(1814,941344690761965702),(1815,7121294485151041167390),(1816,72846193360499449428967577),(1817,8892199937224012447774),(1818,8892344068353730928655),(1819,129203220398110),(1820,129203220455454),(1821,1089975026021990566),(1822,7932942212246130442326),(1823,309514329630138468605683433501),(1824,8929061897423448850567),(1825,37783211921949165929889821),(1826,1932097572630626336),(1827,15827869418528436387869),(1828,139101174407344),(1829,1134986279256858705),(1830,702640713217220636),(1831,8744810635517526139046),(1832,106115490029744),(1833,6494042135150621548688),(1834,601696894136758918143689146432),(1835,103916198338710),(1837,869298093786661009),(1838,16175112368),(1839,12349202567),(1840,37783101309056312685330464),(1841,87971601817747),(1842,133601804075155),(1843,133601804148883),(1844,73449327879534231757643840),(1845,13356005721448725102634),(1846,54408008319316225365721222),(1847,4624867290104531573915252033724550),(1848,7084252339176946802713),(1849,16242204843),(1850,1080990919329906854),(1851,720663362090967179),(1852,101165808476307),(1853,720663362090942603),(1854,788217906391654539),(1855,66196621597642790024626310),(1856,869295895300268189),(1857,7158124917955404873866),(1858,4624869764775942602002249773301894),(1859,1026919682631073912),(1860,98967590600824),(1861,869298092914122872),(1862,869296444787777656),(1863,309519165923789311318331490321),(1864,878289348310679638),(1865,9298023757610624966720),(1866,1058442681200779430),(1867,118209849475225),(1868,14056981992950078890013),(1869,68917073748281861346967709),(1870,13577366650333239312401),(1871,188590895154783602743243581691244149892482603457650710),(1872,124806650757288),(1873,1026923531391565992),(1874,564559297457987292910505246854),(1875,1089950282312196177),(1876,981870489063325789),(1877,1094495120471548039),(1878,1012654900665982928595003260938),(1879,8412584595155989176465),(1880,7121285483450149871763),(1881,18777373889419200718953653516160606242),(1882,16242204859),(1883,5829869268257387700254),(1884,71333560125763489681858699),(1885,1040427732599791755),(1886,1932106369059192864),(1887,968360791436935192),(1888,8855148803289835233310),(1889,118209849475219),(1890,127005942497455),(1891,8523422685585539956886),(1892,15436333086),(1893,126454441386014),(1894,183632469221390),(1895,309521584070576447957808676896),(1896,10604142622),(1897,708177870553815886262413033503),(1898,86869069873182),(1899,1040449723772035231),(1900,7932816107608877383704),(1901,810742502202212376),(1902,1053941280395296874),(1903,1026919682631098536),(1904,101167217819795),(1905,8744693534779314937998),(1906,86446239585456102966550542),(1907,4421951548721748129503201106059278),(1908,873799492578656390),(1909,1008926170479853643),(1910,1504258905759604750),(1911,981870484633411611),(1912,76472970819351583693226144),(1913,80273610948723),(1914,133050705985670),(1915,133055940337760),(1916,1139516820946329760),(1917,1089970077414260850),(1918,1008905284121591904),(1919,702645114417979425),(1920,133051108499480),(1921,15033327712),(1922,16242180192),(1923,711654509138894875),(1924,14630674522),(1925,16242131034),(1926,6862891406993494630427),(1927,1080990919329906727),(1928,15385066493217536729117),(1929,8412526040113757683728),(1930,1008885483583037465),(1931,225322920576877649162462814222),(1932,6936696433977169379421),(1933,10551749296938616569873),(1934,86441553675605619815735313),(1935,264946673646399610962649014289),(1936,122408351372412926619615298),(1937,529886699713699103678827380822),(1938,64683988425928083304095761),(1939,4427745561524495343667),(1940,123315045737123898500644930),(1941,837770697841623155),(1942,13023811176043781554207),(1943,91284746525813397331984424),(1944,8215316761691995404733564278341698),(1945,50180425894263872336332128754988285986),(1946,1288112508703596570),(1947,788217906391629969),(1948,12987070831177367158816),(1949,14020088512499308765244),(1950,117570471193471488694116358),(1951,7896044218846057586715),(1952,8929061902373264679081),(1953,1866207010990629628061817726304287),(1954,1085495068646047889),(1955,963817603619627039),(1956,96768164479022),(1957,1657386792259166225),(1958,833262149673730190),(1959,1360112928808026143),(1960,5903674262249740066958),(1961,7708172341677700124820318760296474),(1962,96768768655375),(1963,106115020071065),(1964,18136064199188363872485390),(1965,106390084321065885076029457),(1966,1914055682974597151),(1967,2810220604971565213778071706994158239465332761),(1968,32342160285446053338259470),(1969,34154552751076428336021521),(1970,1445717609303212064),(1971,12765583798204147130397),(1972,11584825526706189361181),(1973,66498926925102680015872140),(1974,13577312604388260708369),(1975,8412728728487013326993),(1976,1950076232918056977),(1977,29319845686869884500394001),(1978,1950085030084919327),(1979,32644945142687316960469018),(1980,13577312604388663779376),(1981,13024112968348790546464),(1982,14020088509750865256508),(1983,111225787599529898594918417),(1984,76473450488747293545136322),(1985,1360184397399375886),(1986,1139543212648169648),(1987,1085491220019667089),(1988,72846193342493847952310448),(1989,18136064221712409658867734),(1990,11142306355109513519118),(1991,8966176092743229816966),(1992,170157800778040553344717729201773397532706),(1993,87421711761561),(1994,63145348290970494991996903881989120026),(1995,12765628834750780629023),(1996,11585037196439035723823),(1997,96218610016398),(1998,1040438178899951791),(1999,16241590296),(2000,1876083),(2001,8633913992795529773222),(2002,7895895597313065795670),(2003,32342123342427107184951310),(2004,32342123342427107184951313),(2005,13577348635934797013040),(2006,1585386373430124576),(2007,1072104436920664117441204715567),(2008,12685058214),(2009,1139543210835968173),(2010,8892357563211104788625),(2011,136128068075627420567365118791552516448262),(2012,1089950282311655439),(2013,2398346971401226027025),(2014,1080969470195408960),(2015,864770297587687439),(2016,32342123297390560148709402),(2017,12765709907790813421594),(2018,9298140877039728304144),(2019,8855419025868774957083),(2020,326709956585003488763126069200169239576590),(2021,32342344752886790433775630),(2022,123314123386407213708361757),(2023,1360181106917629966),(2024,133050571628560),(2025,37782879876034095910985742),(2026,138554706460793),(2027,133055537684570),(2028,133051511152670),(2029,29319845736439718850330655),(2030,1032566825940000651199203729437),(2031,8929264565456276455593),(2032,15704342615),(2033,792372904576340262918207832078),(2034,15571148995),(2035,1914091971288039472),(2036,76472675437228434505547921),(2037,9664618512),(2038,16241524752),(2039,9298248970028995846237),(2040,569520125850228175412657307782),(2041,66498483964537087903039633),(2042,8929273572655531196585),(2043,53332152672281),(2044,37783396411922195417628704),(2045,166029410197518),(2046,133605092663449),(2047,122108185952827929656680482),(2048,126458870571104),(2049,15436873824),(2050,1089951383434608761),(2051,8412526040113757782044),(2052,539769061058762446553242501160),(2053,9298212975316300472413),(2054,122407096840672632358789126),(2055,12359732910583863271455),(2056,126456723087424),(2057,15436611648),(2058,7084252339176946802719),(2059,7084252339178893434944),(2060,117660630065216),(2061,1085495066230128813),(2062,1026919682966642856),(2063,10551803340134145040398),(2064,34155733482316980600168477),(2065,34156102417190208386867217),(2066,479167755728066641604647177466483084361742),(2067,1053944575439527979),(2068,326709956585003488763126069200169239576607),(2069,2810213792511162565243965418858295384720269337),(2070,702640713216827423),(2071,1139516821281767544),(2072,8782877617357913024862267493269518),(2073,20771479611373011405674195255560503313),(2074,94905289007684416478371869),(2075,23021349504840699103005218134625231531004926304278),(2076,23021081822384697206137886634634061775296170082336),(2077,8855491099955487432747),(2078,708177872841491411418101317646),(2079,4543616315732389673539115950669871),(2080,148570638214948524917793144846),(2081,1080963428250927248),(2082,837756396002205711),(2083,41875550106091177529371455989481717774),(2085,10552217707035870093341),(2086,5801308944722386652871190804553760),(2087,47524322875165791460320789022583808014),(2088,4868238866329340970683740094455835),(2089,237499880914958),(2090,15200680128819680215100),(2091,2920964120877392280165894985089055),(2092,869297544030847121),(2093,1085473625686343853),(2094,711652310518341665),(2095,47524322875165791312746859523658219551),(2096,981883686357368922),(2097,702645111263338527),(2098,711654513232846881),(2099,596754805902741702082668232856),(2100,16107880560),(2101,55617155495290711841177631),(2102,117659825176744),(2103,708167595791243854139286085648),(2104,871582331692235436864420708369),(2105,837753100084912186),(2106,23021349504840699103005218134625416186836052860950),(2107,12987192454206232166432),(2108,117657408839696),(2109,14362476560),(2110,117657408233487),(2111,7895891089862395871265),(2112,810742502202146832),(2113,1139516820207952017),(2114,1134990677303369817),(2115,1134992876058189917),(2116,708166385832406592823859871770),(2117,9298239962829606887517),(2118,16241639454),(2119,1089970077414260857),(2120,1982693),(2121,7140032174808780426753548086411289),(2122,12987588775371487281184),(2123,711652310518079505),(2124,711652313672720417),(2125,8892294519963214291112),(2126,39881586313959245351701369235456884768),(2127,8597223188074167853206),(2128,138553901891708),(2129,117658214146076),(2130,14362574876),(2131,777502515631912663149721124911),(2132,981863889644150799),(2133,91282754799923772919242790),(2134,963853892805468193),(2135,41875611087035650562578689669290721327),(2136,8855139800492855271457),(2137,1089975026156241062),(2138,31240590312500690952978364753428865053),(2139,1324114368828596230),(2140,32342160285446053338234894),(2141,869292046472192081),(2142,869295894763380881),(2143,8043649714780571410522),(2144,4868169537453723652733766253928470),(2145,9298167940976811344081),(2146,2072790),(2147,1753275),(2148,1531991),(2149,1094477524929470599),(2150,32071215803282431206867387668578426902),(2151,1103500120501665942),(2152,1035946125889568918),(2153,309519165923712734181747466254),(2154,309519165923789295375412879377),(2155,2810190656799577427041747412167060521385975833),(2156,2810220602312338421319868218696635446781534230),(2157,304929558446005616180900176293864406155408),(2158,62871263891930617895567496),(2159,8966135552649935339698),(2160,15436562490),(2161,15436914809),(2162,1035926882355609768),(2163,1008925627301560472),(2164,124808999395466),(2165,39881383611199166591653308433398169744),(2166,2810220603309908524591118787540837820950380575),(2168,8523413693781260050583),(2169,100954161086624829144612911),(2170,1085495066498629805),(2171,309519165923789295375412879389),(2172,23021349506199170256743602489226061877261042393110),(2173,1089997560171143193),(2174,133052987965608),(2175,8929093425370827563153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576518,get4 s2576518 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576518 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114432985c50971 0x31fc2fe8ae90c3a 0x14d22e2c57f0c2e 0x11c40de8b010af6) (w 0x2bec34682eb0c66 0x39341f7833904ba 0x3f425e8e4b0b2a 0x43ec0a190fd0ba2)) (q (w 0x1f4483b857f0b8a 0x1d4c4f9873b0f6a 0x30f46ae81cb0ea2 0x43c0f8813d0e2a) (w 0xe5c3cf902b0be2 0x3f601b838b074a 0x1f442e6857f0ca5 0x28e43a889f30e76))) (q (q (w 0x2bca2bdc10f03e2 0x26c68281cb150a 0x17f42bd85531d0e 0x185c574890f0c3a) (w 0x15ee2f8810f03e2 0x1d3c54189cb15e5 0x15ec87e8d051472 0x3f408781f10e2a)) (q (w 0xe941cb879f2056 0x3d7a07ec0370716 0x215a2bdc13d0b86 0x15ec86045c58d86) (w 0x41d2329c10f03e2 0x34148434c3da1fe 0x27f44e08e870e12 0x4f42e18c3d0aa6)))) (q (q (q (w 0xe9407e865303e2 0x43c3cf902b006e 0x43c37790f8806f 0x1744263908a81fb) (w 0x4f437790d88ca7 0x3f4875822703e2 0x43c09e85c305de 0xd7c1c68fb10832)) (q (w 0xdc1c4879f01e2 0x12ec241857c81fb 0x91c22885330312 0x30f60788ae90c3a) (w 0x15fc61e90fb2049 0x1dcc3da87d120ee 0x4e40e5875313e6 0x4f487c87151aba))) (q (q (w 0xe341c4810f03e2 0x15f261ec79f0be2 0x2447f64caf8312 0x39363ee87570396) (w 0x170c83383431879 0x39441838389027a 0x3c41af838d1f62 0x7c481b4c3d8f3e)) (q (w 0x3f461e90eb044e 0xe341af8fb10832 0x43c01b80f10712 0x1e7c09e85c305de) (w 0x3c62648854806f 0xf3485f816f1ef9 0xc1c188830b082e 0x413c81e906f05ea))))) (q (q (q (q (w 0x1f4c3bb8757153e 0x4f46ae8da30fba 0xe4c13180fd83e2 0x14f20b7c6ef006e) (w 0x25f487a80f91026 0x39741ba882706be 0x1e7c0b78343082e 0xd341c981f11fee)) (q (w 0x113a0b7c0370722 0x9dc63f825300fa 0x281c617430b84be 0xc2c13c8db501e6) (w 0x6f4044857d09de 0x1c540ae857f1586 0x2a8453481c920ee 0x419c18382f50eea))) (q (q (w 0xdd41aa83771ca2 0xe442e182ef04b6 0x35742f8839304c6 0x43d422688268113) (w 0x14e463f86110ad2 0x2c27b82790a7a 0x3f4044835f12fa 0x7c47fb85c305de)) (q (w 0x98c1c8834d027a 0x5bc2f880370726 0x184434340898f3e 0x3e417482790a7a) (w 0xd7c4be83fb0016 0xd0c3d5841706ea 0xe441c9834d0112 0x3fdc3cf803705de)))) (q (q (q (w 0x70c1df408983e2 0x1d5c392904f209a 0x341432587dd0542 0x183474f848f0ba2) (w 0x1a2c34384bd09c6 0x209c19c866515f6 0x14fc2b4844d0892 0xd3429e853908de)) (q (w 0x24241ca801101f2 0xe9437790d70b86 0x7c43cf80370112 0x138a07ecff7027a) (w 0x323434582ed0956 0xce433283ef0542 0x1d5c82790fd05ee 0x368c6ae87dd0eee))) (q (q (w 0x192a0b7c2630b86 0x103c30780c500da 0xaec33282ed0d0e 0xd0c72e801300f2) (w 0x113c279853c8387 0x1a2c34384d71026 0x70c12180170cca 0xe9413b84dd08fa)) (q (w 0x70e1a18e5d1586 0x9e457d86650019 0x5bc1a18e5d0386 0xbbc37790d701fa) (w 0x7c47fb879f006e 0x3f604483a5027a 0x15a428a84491b71 0x3e429e853908de)))))) (q (q (q (q (q (w 0x24241ca801101ea 0x14f4308868c82df 0x291c22484ef09c6 0x4f42e190fd0672) (w 0xaee2f88c7f1586 0x24cc4f088c91139 0x1f743928af30d82 0x1a1c25e864d0ba2)) (q (w 0x14e4308853f18d6 0x291c68284ef0a7a 0x17c409e85c321fa 0x1bd415d83431586) (w 0x170c09e83a502de 0x14ec2868bba8577 0x43f401d8b5b0672 0x2b0c15d82791b6a))) (q (q (w 0xe9407e849b02de 0xdc2e182ef0112 0x4f40f88ff70f3e 0x2fb45698da28113) (w 0x341487640fd9aba 0x14f422880fd0577 0x39d475086ef21ae 0x3f60f8813d0b86)) (q (w 0x26fc4f18053113d 0xc2e49a897111ee 0x278c4cd84d910ad 0x348c24d4389926a) (w 0x2c1aa80f901fa 0x1e7c01b8909072a 0x425207ec0891fee 0x10641138b050ad6)))) (q (q (q (w 0x170c12d83a51cae 0x209c27090dc891f 0x29342b4844d0892 0x2bc29e85391756) (w 0xe441af801101f2 0x123c15d90fc8937 0x22413185c317c6 0x4f40f8879f006e)) (q (w 0x276207ec0fd0dde 0x194c2e642bb8d82 0xc1c576877514d2 0xdd420c8417044e) (w 0xbbc1d290eb0722 0xaec843448f8b86 0x227a2b5c5cd1b56 0x23dc4f1908700aa))) (q (q (w 0x18360f8893512e2 0x3f42329c09b19fd 0x17459f84211aaa 0x98c17b90f32076) (w 0x2b3c58181c91cea 0x1f443eb87770eae 0x174408881130fba 0x15ec6ae8bed2182)) (q (w 0x22417780fd0be2 0xc2a2bdc1f10f3e 0x123c1aa85531cde 0x98c13b849b04be) (w 0x170c1c88393069a 0xdc04482ef0e2a 0x123e09e81f10f3e 0x278444e859500a9))))) (q (q (q (q (w 0x1b044b6893311e6 0x421a02ac1f10c1a 0x15484a856b0aa6 0x123c1d290fd1a0a) (w 0x1e7c09e81f10162 0x276a247c57b0112 0x278c42b89d521aa 0x1e7c4e5857b926a)) (q (w 0x1836247808901fa 0x25f649b82ab13ad 0x106411389cb0615 0x9e4005835f06ea) (w 0x7c41c88393069a 0x272c8434a0785de 0x34544ea4a4d8b9a 0x27f46d88161210e))) (q (q (w 0x293483990850aa6 0xe9487e8d0500aa 0x123c30680b1140e 0x170c01b808901fa) (w 0xde3cf81f1027a 0x387a02acb9113bd 0x3d3a044c90904ee 0x272c02a40fd8556)) (q (w 0x242401d8d3480ab 0x95c7ef448f91e2 0xea43cf80550c1b 0x114464a4037806e) (w 0x72c25d856f021e 0x1f443ab8acf14fa 0x121c04d85cd0fba 0x266c4c489e30b0a)))) (q (q (q (w 0xf94847498993aa 0x281e1a18c87082e 0x1e45d18bb905d9 0x9442dd81090572) (w 0x2ba430e83e71a0a 0xe941c586bb21fa 0x4c41a18e5d140e 0x1c545098c7f0272)) (q (w 0x1e7c2f88989021e 0x1bc437985c3027a 0x1e60f88ff7006e 0x105c3ee83071535) (w 0xf041318d5d1b46 0x1bcc1c88393140e 0x26640788dc48213 0x1f4456786c113a6))) (q (q (w 0x3f2a15ccd5d1b46 0x266444e83c18136 0xae468286c113a6 0x1e408483a521fa) (w 0x1bcc7fb81f11312 0x4f401b879f0de2 0x1d2a03cc79f00aa 0x2614084c09b098e)) (q (w 0x3a8c7578c868d77 0x1b0438489d88e97 0x39bc3798989160a 0x170c848874b071e) (w 0x284e1c58e74940f 0x1aec09c8131140e 0x7c47fb810f2182 0xdc37885f100f2))))))) (q (q (q (q (q (q (w 0x3e0c20b4a078f3e 0x1f741f48777149b 0x2fb432c85d1046e 0x2a6e2e182ef1aba) (w 0x98c54d90910e95 0x26223a5c3910726 0x274a15cc6f30572 0x1b045d38f0b090e)) (q (w 0x1bcc4c48fc7160a 0x1f743ab809b0392 0x43f415c8d050ad6 0x1bc4503874b074a) (w 0x3fdc3cf80370b86 0x1e603c813d03e2 0x15215cc2bb13b5 0x38ea03cc0790f3e))) (q (q (w 0xcfc20b825704de 0x15ae02a82bb8752 0x276a3a5c4c70571 0x42415c49898d82) (w 0x954763810f0213 0x15ac02a83a904b2 0x1e7c0f8803700f2 0x43c7268da280f3)) (q (w 0x1bcc69d8ec70f56 0x1f442648dbe940f 0x34146d188571537 0x36c450383a521fa) (w 0x7c404d84871f96 0x4f43798db31382 0xdc2a986f113aa 0x1e7c02a879f00f2)))) (q (q (q (w 0x16143798db2940f 0x387a384d0850e12 0x2d3c6d9805109ee 0x72484a85950b0a) (w 0x1ee456787570fa2 0x14e429d84510972 0x1c2408781110226 0x276c489809b098e)) (q (w 0x4214709897111ee 0xed40f8813d0b86 0x1e42a9853f006e 0x1e7c02a8a071fee) (w 0x281c3cf856a940f 0x276c08787088ad7 0xea412c82551d8e 0x154c503856b00aa))) (q (q (w 0x4f43cf803700f2 0xfc482d403783e2 0xc1c154885680f3 0x266c5c984171932) (w 0xbbc8178935167e 0xc1c3858f0a8553 0x170c83384171932 0x34752456b8dca)) (q (w 0x38ec384c01304c2 0x1e4154856b07da 0x3942fe86e50576 0xce460b8bbc8553) (w 0x3a244cd81710cd2 0x5c45d0456b926a 0x274c4cc809b090e 0x1c2e36089330d82))))) (q (q (q (q (w 0xe2c30e84510ad6 0x17c408782a9074a 0x1b9437082bb0dc6 0x1c3400a85b28553) (w 0xde470f90670d02 0x9dc1f683551ca2 0x1e41c88393104e 0x15ae072862f0bfa)) (q (w 0x1a2c25e8f2d0ba1 0x3a244cd86690672 0x1434523479f926a 0x14ec29e8ac31df6) (w 0x114438a86c10c3a 0xe943cf85f10e16 0xaec37282a90ad6 0xaa637086e30b86))) (q (q (w 0xde4386868101c9 0x1521bcc3ed1ca2 0x3fdc01b86e10552 0xdc373813d03e2) (w 0x326418390568553 0x370a2b5d067082e 0x14d43a984510f6a 0x1c2e08790f113fe)) (q (w 0x1c2c29d84511f81 0x19a419c868b097a 0x5c42b583a51d12 0xaec372902f1b66) (w 0x27542e18e130a7e 0x1b8402a86e30be2 0xaa42a986e720e6 0xaa601b81f1027a)))) (q (q (q (w 0xbca2b5c4870ca5 0x1ddc3b382f7216e 0x174424487dd0e32 0xaac04d84c70ca6) (w 0x248c4c181110226 0x235c4a889850d76 0x574818465383e2 0x174403d86bb8fba)) (q (w 0x170c5f682371aba 0x3240458fc880f7 0x1ee03d870b9a0a 0x227a3cfc6e1006d) (w 0x235e4ed899b2042 0x14e429e846f0ad1 0x2b4e361892c940f 0x1e7c15481f10211))) (q (q (w 0x143c3864109821e 0x13f412d83ed0ce2 0x3e4351835f1a8a 0x96c1f68e288ce3) (w 0x3d486d86588d47 0x1a8c1af88270936 0x112428b85190a2a 0x1b8c29c8a07089a)) (q (w 0xe4c13b83910c1a 0x126c37286708937 0x4f42e182ef0722 0x1b8c32981090f3e) (w 0x3fdc1548603006e 0x14bc70486148937 0xb9403d841a8a2f 0x4c1f8870d05d6)))))) (q (q (q (q (q (w 0x138422685130a1e 0x170c0448d4509fa 0x15ac76e407b8dc6 0x40a22b5d06117a6) (w 0x3dc076844f010a 0x974561807b09e6 0x307468886e30ad6 0x98c37283a50a2e)) (q (w 0x17c473a827708fa 0x6f203dc3a90dc6 0x8dc6ae85d10d76 0xb9420d870b17da) (w 0x1454270870d05d6 0x11bc2d184490a32 0x1ec29c853d140e 0x9dc23e856b07e2))) (q (q (w 0x170c3728e7504c6 0xea41d286e30be2 0x7c409e86530936 0x180c3cf82a91fee) (w 0x1ee08480370dc6 0x26c6d989f120bd 0x27f44ea84c70dca 0x1b8c0f8813d0b86)) (q (w 0xaa401b807b0aa6 0x1ec3cf805480f7 0x216722878880f7 0x1af2084cdbd1249) (w 0x1ea11bc5a30a22 0x1e2201bc0370dce 0x1474705407b9c8e 0xdc09e8f7b0b9a)))) (q (q (q (w 0x12ec2288c1a8553 0x1c64276809909fe 0x90463f87e30f4a 0x5d40b984e70bd2) (w 0x2c1c665856f0c86 0x17343e88acf14fa 0x1bac4598e0b090e 0x228c45685c30c06)) (q (w 0x3b2c15586911162 0x230c45486e9117a 0x230c7ec80370552 0x181c25c4099806e) (w 0xc3464542a98cfe 0x2d5452283130482 0x38e445e864f17d2 0x2a7c46186c30d82))) (q (q (w 0x1f5c3e98b071606 0x22fc26385d10fa2 0x231445b88a30132 0x38ba04cc0371152) (w 0x1bfa186c4191422 0x170c186446f8d9e 0x3602186c037027a 0xc341d283a91a0a)) (q (w 0x419484b8835006e 0xdc09e809903c6 0x2642a988c28133 0x18c46c54099806e) (w 0x262186c255067e 0xdc4618fd90dc2 0x11f6376908c8133 0x2cda01bc0370132))))) (q (q (q (q (w 0x226c42983db0122 0x277449889d11ace 0x20f487b88328133 0x2f4a24dc64f191e) (w 0x2c22288cf5707de 0x14446b3889b00f6 0x1ee4ee893113a2 0x145e7ab83ef1db9)) (q (w 0x1f741c887572095 0x165402985cd069a 0x23ac4d985171132 0x146649789d712ca) (w 0x414441e85d31065 0x2cda24dc49b0632 0x21640b080910632 0x126e24d89371142))) (q (q (w 0x147601c85311699 0x15ae76d83eb20c9 0x1bac41884d910d9 0x89c42d45d38686) (w 0x21e486a90f71062 0x21dc20c84170ba6 0x28541de45d38dd2 0x194e2c281710b9a)) (q (w 0x194c338c6eb10d9 0x21dc15585d3079a 0x1ba401b886310fe 0xd3413190388d47) (w 0x429c0878e970726 0x1f743ab8725175a 0x170c3758b050b9a 0x10641168baf0dd2)))) (q (q (q (w 0x194a35dc417060e 0x42fc6ba88fd0556 0x194e1e68f5707de 0x3a5c1a68f992099) (w 0x1f743ab8725214e 0x170c3298b050b9a 0x1a8c35d8519079a 0x4102329c6eb0dd2)) (q (w 0x174c41883cd0122 0x21fc43b8a110556 0x43c37485c310c6 0x9bc1c7834d0726) (w 0x88c866841c8ba7 0x43c2e986bb07f6 0x95c12a826f0726 0x15aa2e9c0370ca6))) (q (q (w 0xb842e188311422 0x15ae0f18419083a 0x40b44268f571e25 0x171c5aa465383ea) (w 0xaac655880d105a 0x145c2888d7511fa 0xb8418383cd1eae 0x14460f18419083a)) (q (w 0xfec44f8ffd2145 0x194c1a185108b8f 0x78c20c841d05c2 0x15ec09590788a23) (w 0x9bc19f833d0726 0xb842b585c70a22 0x7ac0fa8419083a 0x1ba401b85d303c6)))))))) (q (q (q (q (q (q (q (w 0x16f418c8ab68a23 0xd3402945c78122 0x26dc029889a8ba7 0x2774498896911de) (w 0x275487b889e8d47 0xfec20a46bb93b6 0x1af679f9088882b 0x212c41b80531065)) (q (w 0x171c42c883d1082 0xe4c1a682630d46 0x1d5c5d6810f0722 0x88c58285cd0fba) (w 0x1a8e2e182ef0cb2 0x3f72385c10f1471 0x1f443e9885b0e4a 0x20c42e687ab0fba))) (q (q (w 0x21b42c284d90ad6 0x1e7e431887f10f6 0x3bec1e685851d9d 0x2ebc1f790bf11fa) (w 0x357482747a59eae 0x221c0b18924906f 0x1f743ab88369097 0xe243d28b050b9a)) (q (w 0x1bbc3cf860d0b86 0x10621c4c0370a22 0x78c816865307de 0xdc3cf87850712) (w 0xe2637785110c1a 0x1e7e7ab87a51d11 0xdd43d2ce970e29 0x1074170879f07f6)))) (q (q (q (w 0x3e7c351822d0832 0x3d5c87e46a3806e 0x107417084eb0f3f 0x1a8c0f181eb0832) (w 0xdc37783891f3e 0x43f21c4c5110c1a 0x3d5c5d786a387de 0xc2c1a690b4906f)) (q (w 0x24d47449087113e 0x174c44e49f193c6 0x25b447989bb1266 0x174e38a86c11d2e) (w 0x10444f88a159faa 0x1a5465849f18672 0x277c42b889f0616 0x2bb61e68a1513c6))) (q (q (w 0x20dc3c289f1082e 0x27c4576841893e3 0x20dc68988370f0a 0x183401b8f9f0f0a) (w 0x341c76d49f18a22 0x20c442d90bd044e 0x21e443b90d521ee 0x41aa576c86310fe)) (q (w 0xcdc1fd8fb106ea 0x171a5a6c41d060e 0x174c713885904c6 0xbbc18390430132) (w 0x126c03d45c78af6 0x171c20b83cd0a32 0x1ee01b8aed106e 0x1ec1168b4d0831))))) (q (q (q (q (w 0xdc4f88aed106e 0x1ee288860d0712 0x20dc03d81eb09d5 0xdc1c489f115da) (w 0xc2a03dc5110c1a 0x1c5450a8e97069a 0x12e4636867e8713 0x1dd450687b71002)) (q (w 0xae404d84c705ea 0x1c7c20b449b860e 0x3c7c78e83070e9e 0x13ae0b882ab03ea) (w 0x20c43d583c11b61 0x21dc43684eb0ad6 0x209c74b43c190c6 0x3f6c2758c57109a))) (q (q (w 0x194c6ba88fd0b0a 0x2ebc28b83ef217e 0x1aa429c45119eae 0x14660958e970a2f) (w 0x149e2a285271335 0x21144bc84eb1245 0x344c28c85271306 0xc341e087850a22)) (q (w 0x14fc01b86e90dd6 0x4ac23943c180f6 0x3a242a28c5708e7 0x3d5c5d78e2707de) (w 0x352288c53f0446 0x215c44f899b02c2 0xe2206ac9e3126a 0x1e1428883899a26)))) (q (q (q (w 0x183403d80371f3e 0x1ba47cf43c18782 0x1e7a293c0370a33 0x1ba43068511217a) (w 0x1341bb81568a23 0x14441c4415786be 0xe26374807b0a4e 0x14e40aa851315dd)) (q (w 0x1c542b5c12b1d2e 0x14443748389045a 0xe2603d853f0a4e 0x14464c590d51245) (w 0x21e443b90d51061 0x2612293c86310fe 0x14464c188450a22 0x115c111804d1219))) (q (q (w 0x14ec278826f08e6 0x4ac48985390726 0x15ec2a285270a22 0x284457644738a7e) (w 0xf041c484730b86 0x1bfa2e3c03700f6 0x32ac327882d0da2 0x23f45e98e890556)) (q (w 0xc1c19e8edd1aea 0x3d5c5d7841d079a 0x24d22e9d0bd045a 0x248a35dc9e30d76) (w 0x2614447898b21ee 0x15ac35d85451306 0x171c11685d30d77 0x1ec29f803708e6)))))) (q (q (q (q (q (w 0x55a239c3890782 0x14ec29c845701f2 0x14440958e971226 0x14fc2bd85270a8a) (w 0x183441b41578c1a 0x55c7cf822d0d76 0x14fc1e0838908e6 0xbd203dc03700f6)) (q (w 0x20043bb8acf1dda 0xc646af8157901a 0xf0636188748713 0x1ba402a447390fa) (w 0x213a2e3c07b0af7 0xcf420a45c58b8a 0x11ca20ac25704aa 0x43922e9c07b006e))) (q (q (w 0x213a35dcbaf07de 0x24b44e789c721aa 0xd5c35d479f9392 0x14423dbc2ef17fa) (w 0x1e7c1c9812b0d96 0x1074288c33f0516 0x2ff23cfc7b70446 0x3d5c20e833d0d76)) (q (w 0x439235dc22305de 0x1ede1778bfd06ae 0x171c03d86bb0f3d 0x14c44b46bb8ba6) (w 0x273c4738961135e 0x1b0c1854053925a 0xbbc5fe834d00a6 0x14e03d86bb1a26)))) (q (q (q (w 0x9541fd8511082d 0x1ec2e3805304ae 0x1eda029c6bb0ba6 0x8b420c841d05c2) (w 0x1aec029822d082a 0x3792029c5d300f6 0x1ec02a44158c9e 0x13445aa405380a6)) (q (w 0x22fc41a880d00f7 0xc1c719833d1956 0x2ebc20e83cd1c5e 0x217411182ab1eae) (w 0x1ba445e88c5006e 0x122a288c0531152 0x1bac45985c79e0e 0x16541ed86e9117a))) (q (q (w 0x22f415585111102 0x14c45488c50dd2 0x2cd2029c053211a 0x2f242b8848501c6) (w 0x1d3c5418ad51826 0x3c747ed854b0a9e 0x19c42c284d902e2 0x21dc20d883103c6)) (q (w 0x21c437483391a0a 0x218c43f887d10ba 0xea41d28edb07de 0x1a4401b80530756) (w 0x1ba4682852689b3 0xea41d28edb10ba 0xdc02983ab09b2 0x14c1d5887d1e02))))) (q (q (q (q (w 0x3cec2e644d9806e 0x1e243c18a691046 0x14461ed85951612 0x21dc36086e910f5) (w 0x418c42d81610a22 0x218c43f887d09b2 0xdc02983ab10ba 0x21f43708f0080a7)) (q (w 0x1446029803709b3 0x3e7c293c6e100a5 0xdc02983f318c6 0x1aee18c8ca68ba7) (w 0x1e7e1f6833d200d 0x13ac3dbc6e51335 0x1b8c4ea893510ae 0x235a275c3ab0f0a))) (q (q (w 0x2242275c4eb0dca 0x14423c2cbc313fe 0x13ae02985d309d6 0x98c1df8f5d0f0d) (w 0xaac0b08393069a 0x274c44e812b1d2e 0x1b8c36087151266 0x14441d585d300a6)) (q (w 0x1e7a275c4eb0a4e 0x106420e889507e2 0x13ac0f181eb205a 0x14441d585d300a6) (w 0x230c3708fd883d7 0x21f2029c1eb00a6 0x3a8c3d241eb806e 0x1bb44e08d3b0576)))) (q (q (q (w 0x98c24d44eb8756 0x3b1c1c9849b990e 0xeac4e087150256 0x13ac02986f10be2) (w 0x13ae02981eb0dda 0x13ac02a86ed00a5 0x1b04376887a89d7 0xde01b84eb00a6)) (q (w 0x1144288c4c90971 0xe4c69d849a8a4f 0x1c544de812b1d8e 0xeac37685f10d82) (w 0x14c37884eb006e 0x9bc14b86168937 0x1e7e52882f28ba7 0x28b23d2c895200d))) (q (q (w 0x1541d5835b1d2e 0x13ac24d8053006e 0x215c7b689da806f 0xdc23e80528937) (w 0x21344138390806f 0x173483f8207026e 0x1f7474485530d8a 0x3b742c282ab1956)) (q (w 0xc1c6ba8edb11fa 0x10741e683ef217e 0xdc1088e810832 0x14e374830d0dd6) (w 0x2c148538e130109 0x113450340858b86 0xe441ab86a9104e 0x1aa484f447d826e))))))) (q (q (q (q (q (q (w 0x11f41c8839321ea 0x3bfc042447d826e 0x11f4375805309d7 0x170c01b86e9061a) (w 0xcfc8728bfc80a7 0x3a0420c841d07de 0x260a23ec2ef0422 0x353241bc9c70d96)) (q (w 0x9e40048e5f033a 0x4dc868839309ea 0xbbc51780b30a42 0x21c601b805308fa) (w 0xd5c43882551675 0xbbc029847d1672 0x1b2462b4053806e 0xe4423ecd6f026e))) (q (q (w 0x3a0420c835f07de 0x20ca438c2111cc6 0x42a441e8859103e 0x30846f048d7812a) (w 0x105c72b835f0022 0x1c9446b82f5060e 0xbbc83b87dd0eee 0x2c1477f80371216)) (q (w 0x98c1c8834d0b86 0x235e09b8ac30726 0x1bbc15d88710e2a 0x11f2438c03700a6) (w 0x60420c81db07de 0x11f61088e631d02 0x3fba486c0530e29 0x29324f8d0870d82)))) (q (q (q (w 0x1f741af877706ea 0xbbc05690770022 0x7844f88a118116 0xe4c56182631c36) (w 0x242c48681370722 0xaec37a847d1dfe 0x11f60298871006e 0x14e23e805300a9)) (q (w 0x174a23ec6c51305 0x1074438cc030d4e 0x14c486c65904de 0x285601b821105de) (w 0x434a526c64f1be5 0x20cc44d8a51812a 0x1caa576cbed0b2a 0x1cae1558cab16aa))) (q (q (w 0x214c32a83110ef1 0x1c0c2fc836701be 0x1c047cc83bd16a2 0x1cac1838417079a) (w 0x2fb434882ab15da 0x165481940df8e4a 0x37c41e88871262 0x25468540df97da)) (q (w 0xc4642c897d13ba 0xd9e43c85471309 0x2bb641984d11135 0x1c02577cb51132d) (w 0x16541ed8b3b8d9e 0x214444c89d50d76 0x1f7406f892f13a2 0x1f4c54f87d71606))))) (q (q (q (q (w 0x1ddc1888bed0ba2 0x37e5f685d10fba 0x384c09b85170721 0xdc2e180df0a7e) (w 0x285477f86e900a6 0xe4c09b8a2e81bf 0x84420e86590516 0xbbc02980df006e)) (q (w 0x225c365888e8623 0x1b2c56488448a2f 0x16541ed88371ab6 0x232250aca1715da) (w 0x356c28b8ac98c9e 0x24c228bca15106e 0x145c41e892f1d1e 0x3bfc2e18e132142))) (q (q (w 0xf6c361909c8a2f 0x20de50b8aed0b2a 0x226444d83190e55 0x1b0c4e3472b9066) (w 0xf6c84e8f99142b 0x1c94581872b0b2a 0x20dc2e887dd0fae 0x2d3636189ce906f)) (q (w 0xc645264b4f93c6 0x20f44978931126a 0x1a647b34a4d90c6 0x14e427384f51b66) (w 0x293441b853f1b62 0x14c28b8137169e 0xc4459c834d1dfe 0x1ba401b80df05de)))) (q (q (q (w 0xc46526893681bf 0x3a0420e87ed0cb1 0x14c01b82ef0422 0x235c01b451781be) (w 0x1c54377851701be 0x1a6606f805501be 0x1c0a395caed0e55 0xf6c380909d082a)) (q (w 0x1f4c5818a9f0e56 0x27c42e687dd0fae 0x105677f8a4d0572 0x105620a8fd513c5) (w 0x98c37a8a111cfd 0x4dc1c883931586 0x42146d88e130b2a 0xdc2e1890b082a))) (q (q (w 0x37c28b86991dfe 0x14e06f805500a6 0x276c06fc6c31391 0x5f472f8ee8882b) (w 0x3dfa28bc1db03be 0x215c4ed89d51606 0x174447286c50fae 0x145c0998ee88d33)) (q (w 0xcf413045178166 0x39dc28b841d1d02 0x42ba28bc21b217a 0x1cae37585c31c26) (w 0xfec1ab8391026e 0x106420e83370686 0xdc02985170436 0x2740c981dc8fdb)))))) (q (q (q (q (q (w 0x3ba413b8d4e906f 0x18d42548ee291af 0x4cc62a44a98cda 0x284609b81de9393) (w 0x39e438a8a4d9bb2 0x14c01b821b0fda 0x564147804c80a7 0x2aec21e84410aca)) (q (w 0x1a40598e5f1dd2 0x85c09181db03be 0x18340268ab2851f 0x34fc1af8377087a) (w 0x39e41c88e5f1dd2 0x48c0ed81df00d2 0x672026c28f042e 0xa3e05985170dd6))) (q (q (w 0x39e470f86c90fb5 0xa3c0ed81df00d2 0x77c034804d1a96 0x14c10b812303b6) (w 0x13601b85c305de 0x14e3fd86c516ad 0x1fec02986c51c3d 0x14e01b82111cc6)) (q (w 0x6d41f78aa70025 0x76c0ee813700c2 0xea41d583a502fa 0x260a147c2111cc6) (w 0x42b43ee86991f5e 0xc1c85d83390b96 0x342c283ef0836 0x2aa4553876f0dd2)))) (q (q (q (w 0x6041d483a511ca 0xa3c029813303b6 0x170c70980370422 0x350228bc04d0756) (w 0x31cc20d45658d4e 0x111c2db800d07de 0x13c42b4810b0886 0x170c28b853b18d2)) (q (w 0x398c1d483ab074a 0x77c01a81db0302 0xa3c02982110266 0x266a029c037009a) (w 0x212147c9930d86 0xeac0298eff0dd6 0x260a28bc6e9009a 0x1a64422898514a2))) (q (q (w 0x1ba45f688e51552 0x170c70980531dfe 0x145a34cc04d0756 0x437a3f6c037026e) (w 0x294629e8a070c26 0xd7427c8c9d072a 0x170c37584eb1576 0x1fb402680530756)) (q (w 0x2aec51744eb8dd2 0x13ac13c839506ba 0x1fb402683a905de 0x22445a3889889d7) (w 0x275c5a3899c95db 0x1f445838aed198e 0x291a59cc7d3153e 0x1a1c271860f0892))))) (q (q (q (q (w 0x2ce4326868b191a 0x1124503460f960a 0x1a2c64686a909c6 0x2ce4307864d072a) (w 0x2c1437484130756 0x173438384e38dd6 0x1ba400a83ab1dfe 0x14c2e186eb160a)) (q (w 0x39741d283a90026 0x13ac28b804d0826 0x138c839460f8fda 0x3974009860f1b46) (w 0xea41d285c30dd6 0x104c1d580531dfe 0x13ac00a87ed009a 0x3fc434744e38a2e))) (q (q (w 0x368c59c84f10c9a 0x2c146da8eff1a46 0x1ba420983ab0b86 0x138c37587ed0752) (w 0x4384029804d0a2e 0x343444a44e389c6 0x4c47e90611dba 0x28fc0378eb88c1f)) (q (w 0x1934307825d0efe 0x368c3ee8b390e4a 0x1a6418886eb160a 0xe9401b85c30dd2) (w 0xeac0298eff0752 0x13ac0268413081e 0x1aa4463431189c6 0x4cc13b83950a2e)))) (q (q (q (w 0x1862271c0370622 0x1aa41ca44eb8d56 0x37740f0853d0066 0x138c51786eb033a) (w 0xc44004800b0266 0x106a188c053006e 0x312a19cc3392036 0x4dc0ed81df00d2)) (q (w 0xbbc37486eb010a 0xeac0298eff006e 0x2b2029c311009a 0x9e46ce408580d2) (w 0x1a40ce42798016 0x138e6828a5a8623 0x172c3ee8725214d 0x2c14174868b097a))) (q (q (w 0x170c70984e3163a 0xce2271c3431906 0x367400b853d1026 0x138c09b8a4d09f2) (w 0xd0c3748e5d0dd6 0x1341d483ab074a 0xce601b80530436 0x9246828e6d1ce9)) (q (w 0xea41d28e631cee 0x32a2271c21b1392 0x11e40274517831e 0x1caa307c0c50196) (w 0xce401b805309c6 0x367219cc04d0756 0xd7427c8c9d14a2 0x170c19c8137149a))))))))) (q (q (q (q (q (q (q (q (w 0x14c10d804d0756 0x29345174339806e 0x14c10d833904f2 0x1341d4803705de) (w 0xce65fd899a80a7 0x24d44f1889f13be 0x1a66029871489c7 0x2d742be806d0159)) (q (w 0x388a383c44909de 0x1c1c5038a4709ee 0x17c40b78e1b03c2 0x4dc561890b0dde) (w 0x3d9c474881e8e0f 0x3f5449986b50d6e 0x1b7c36080751e16 0x2a7c27187d51036))) (q (q (w 0x1c943e88a7d0fa6 0x170c58285cf0fba 0x154c5fd887a80eb 0x42146d890731b66) (w 0x29f454f84e300ea 0x1f743e887d30e4a 0x1a1c25e861f0b9e 0x34400b86650d16)) (q (w 0x1d62e18b051cba 0x351400986651685 0x1bd403a89090486 0x148409b8ac30e0e) (w 0x170c1778e5d0d32 0xea41d583a5072e 0x844026841303c6 0x1d601b80531216)))) (q (q (q (w 0xc64068c095156d 0xae44f88fed20ee 0x1bbc2f88e7504c6 0x78c10880750752) (w 0xdc02683ab00a6 0x24cc1ed889c8e0f 0x1b3c7ea86c10e02 0x1c9453e8a9f09c6)) (q (w 0x1f743e887d30d76 0x2c142e682b91fda 0x1f446d146bb8b86 0x14e42738cb514fa) (w 0x14fc6d890731b66 0x4dc3838b050d76 0x8442e180750e2a 0xeac02981e3006e))) (q (q (w 0x1d60298055009a 0x76a35dc3ef15b5 0x1aec87e470782fa 0x77a395c3a9074a) (w 0x1dfe09b81db010a 0x77403086a30369 0x1a8e7318ef502fa 0xbbc485877f0e29)) (q (w 0x1d603a8053006e 0x4dc13c8d3f03bd 0x14c03a80548fdb 0xe2c574825080eb) (w 0x70c37a49f1825a 0x1c545268acd1b3a 0xb9c307809d13e2 0xea41d5872b163a))))) (q (q (q (q (w 0x320c4e48053009a 0x1d41a180370436 0x398c73b8ef48e57 0x9e477a4a479392) (w 0x2c74173860f013a 0x320c1a1872b148e 0x1341d483ab05de 0x1d410d89c900a6)) (q (w 0x2724351472b806e 0x1d2c5f846a38436 0x14f429c84510a7e 0x2b340458b0501ee) (w 0x4dc52681db03be 0x86c39586a30d32 0xeac1d4805300ea 0xdc2e1804d074a))) (q (q (w 0x14e04a8856809b 0x35041ca83c703c1 0x431c026407584ee 0x113427e8a068d33) (w 0x34ec1c88ec706b2 0x149c69b46a38de6 0x148471e808b026e 0x28cc7e783ca8a4f)) (q (w 0x4dc7f6852706b2 0xdc2908e3d0116 0x1f443bb8acf009a 0x1442293c5cd0fba) (w 0x368c3e88fed159e 0x149c29f853b08a2 0x22c0e886a3081e 0x148409b80751c7a)))) (q (q (q (w 0x17c43798b050d32 0x85c10881e30de2 0x170c02680370dda 0x2e601480b88a23) (w 0x3ada293c2ef1021 0x49476c41d583aa 0x1cae2238e028d47 0x35c23a5c0151d21)) (q (w 0x148471e48119362 0x291e1068f509363 0x38c2528c20f1ced 0x4dc7104a5b887a) (w 0x2b3672e8afa956f 0x18b256dc37b1cad 0x1434629462d8bea 0x12762fb849c95f7))) (q (q (w 0x340259cc2211761 0x79c8114b4383e6 0x2e468288ec096b7 0x27c22dac5f70b69) (w 0x3bc0ea49f18266 0x1d2e00c874a83ab 0x3e2252dc44714b5 0x80c2924b939cba)) (q (w 0xdc10d85108a4b 0x3bec36487548a23 0xe9487e475587ca 0x1bb462c82bb175f) (w 0x2ec43aa84189763 0x144462c86ed0576 0x64455d4755809a 0x4dc69781db00ea)))))) (q (q (q (q (q (w 0x17c4288875500eb 0xdc02686ed0de2 0x1d5626484b68a23 0x134376851100a9) (w 0x76c6ed81de8a23 0x4b41224bb19a5e 0x4c46b4bb98266 0x2b3c6158d369777)) (q (w 0xd645f6808b0fa2 0x86c51f81370722 0x2f243798da29793 0x2f2610b821b03c6) (w 0x7440ca8dcf1361 0xd645e48be3826e 0x2f2609b83930722 0x18403582ed21f9))) (q (q (w 0x34dc31a8ddd1c3e 0x4dc29085c31a8a 0x28fc65f86f3147e 0x43f2035c3a50752) (w 0x35141ca83c5010e 0x6540c8818d17c6 0x84409b85c300d6 0xe941d482170436)) (q (w 0x2f24378840f0826 0x1a64288804d006e 0x1a6409b804d1762 0x13602686ed006e) (w 0x339a035c2df1dbd 0x81c431408782ce 0x2e545dd42df907a 0x410c72842ed84c2)))) (q (q (q (w 0x11f44ea43c587da 0x103e19e8e1687db 0x132288c3a51df1 0x3d46f04635a18a) (w 0x16f21afc35f0022 0xae47f6831901a2 0x242c1af839504c6 0x14843a5813700aa)) (q (w 0x1b9c10d83c503c6 0xbbc01b804d0c6a 0x3d9c53f909481a3 0x139c3728db30b0e) (w 0x14fc6d890730a72 0x8440f1813701a2 0x13431a86e7042e 0x34602686e1006e))) (q (q (w 0x36d412b83a91fe9 0x34437086e701ca 0x13431a8037026e 0x35142dc853a878b) (w 0x2e5417683791026 0x4dc1c880790726 0xaec37282170422 0x1e607285fd0dc2)) (q (w 0x204c29d8daf0a79 0x1e41d2835f072a 0x1b84072890b1a7a 0xbbc06886e7078a) (w 0x1d2c09b804d0b86 0x85c10d86350a42 0xea473c4079806e 0x4dc0ef87ed1a7e))))) (q (q (q (q (w 0x281c226801681a3 0x3dc841840f0756 0x242c04480851cf2 0x144429086e701a2) (w 0x4dc0ed81df00d2 0x39e472f8aba81a3 0x4dc0ed81df00d2 0x1e437080d085db)) (q (w 0x170c01b804d0c6a 0x193c4d2403785de 0x1e681f89a4809b 0x34601b821f1549) (w 0x2a921afc6ef09c5 0x1bb45794379806e 0x4540e5874f1506 0x45604886e90d8a))) (q (q (w 0x2a0c37686eb214d 0x1af21e2c6e90e9e 0x41ec08a83c50dda 0x8ac1198231155a) (w 0x3440f1871506f2 0x45637189a481a3 0x2142068d0c501a1 0xef4155903b0632)) (q (w 0xde61e6874f1506 0x37a21e2ce7911ad 0x30942b345b9874a 0x196231ac5e50acf) (w 0x2dc20e46998c1a 0x48c1d5815b1b4a 0x1af60b388a0816f 0x1fb6492858b110d)))) (q (q (q (w 0x15f22b3cb010acd 0xd6475848d78a1a 0x21dc0f688509603 0x16ac7b585e0972b) (w 0x211c0f6886c9763 0x7b44194bbb9166 0x2440f38d0e9793 0x230442a8999113a)) (q (w 0x2fc60f68f1c97c7 0x21725fec171166d 0x7944504bc5978a 0x79444d4c03918a) (w 0xf947444c17917e 0x7945e143e787ce 0x30961f58e889843 0x30f644f8c2f9a0a))) (q (q (w 0x2f265e281e51791 0x15862f08561187d 0x137c1a185670bc9 0x17842d186828acf) (w 0x3441d484188b47 0x188632786208d07 0xc4c52285f31b81 0x1fe2625c64f17d2)) (q (w 0x315e83e8c538996 0x1ba44728aa91306 0x315c4ea4c6ba0f6 0x23945548c6b0d8a) (w 0xcdc834907b0dd2 0xc1c1d2868320da 0x34420c841b0dda 0xe9484d4c578e2a))))))) (q (q (q (q (q (q (w 0x1a0c62b84190836 0xa2c438468381a2 0xaac23e4871945e 0x1e1c3b982f1167e) (w 0x3ec413186eb214e 0x21c423ed06d07d6 0x1bb417083071552 0x1ba417787150d06)) (q (w 0x162c68a48718e2a 0x2dfe447876f16fe 0x2dfa62bc1610f3d 0x239455489830dd6) (w 0x31ae0b38d1496ff 0x1bac44f876f1d52 0x2aa45bf86c513aa 0x41b41f7906911ca))) (q (q (w 0x107437683a916ee 0x1c5434180d110e2 0x17945a58bc690e3 0x1c5437488709697) (w 0x1c543768aa890e3 0xc1c170847c96ff 0x1bb43748683083a 0x1c5443880d114e2)) (q (w 0xfb223ecb7f05de 0x41f43da84b7090e 0x1dbc85384bd0f0e 0x159c35d86eb0c6a) (w 0x28bc552906d0e56 0xdc23e83a50756 0x34453886ed0dd2 0x332a068c71510e2)))) (q (q (q (w 0x59c4c943ed82ba 0x1b84068447d912e 0x9ac55e40d18e2a 0x18d61398e748acf) (w 0x1a0e4918545124d 0x8a310c6211021 0x1b0c5d248718c6a 0x9cc5748f9c9247)) (q (w 0x2b325bfc023157b 0xe9420c4acd9642 0x17ec75084a31643 0x31b6192832b0c6a) (w 0x18d413986a7071d 0x8c209832b145e 0x1732639c0d10e2a 0x2a947098c878b0a))) (q (q (w 0x322c11590a49917 0x27cc7ac87d107b6 0x1dbc55689ff02e2 0x43c4f888e51552) (w 0xea431a86a7072a 0x3e7415082c50756 0x2ba417f8e250116 0x28bc13986eb0606)) (q (w 0x8c37481e318e6 0x27c638a80d10dda 0xc941f586211db9 0x107420c83070656) (w 0xcac1928c248c43 0x35ca192c41d0832 0x31b4139841b1c4a 0x1ba44f88a2f184b))))) (q (q (q (q (w 0x1c5406886ed0046 0x2cf47088acc93e3 0x3e8a59ec333158e 0xa466c58acd0522) (w 0x2ee65dc8e651b1d 0xc0c6fd85650729 0x2ee4055833304e6 0xb6c20d80bb0acb)) (q (w 0x3894181868b058a 0x9cc72782ff15d2 0x28bc37680230666 0x1c544f886e901a2) (w 0x2cf41f7829093e3 0x1bb40118333158e 0x305c43c4ac78dd2 0x2ee6601887e967b))) (q (q (w 0x86c10f89e7134d 0x2bee57d84fc982f 0x306a639c6ed00a9 0x712645c4290882) (w 0x114462841c582c6 0x18943118a8c98a3 0x3c8411589a28c47 0xf6c20c824d112e)) (q (w 0x1bfc37e83cd07b2 0x239c36786290c4e 0x291436189af12c2 0x2a3637589928c4b) (w 0x268a64accc70b16 0x8ac43a884f1be6 0x32aa64cc223044e 0x32ae0118ca78556)))) (q (q (q (w 0x10641e683eb1022 0x203464a88971932 0x1b0c49686250cf6 0xf2312c3070c9e) (w 0x21d426687cf021e 0x213c6b183911d86 0x204419883571ffa 0x239c1ed8ca70046)) (q (w 0x1cf418389af12c2 0x18841e68caa807b 0xf444b8c990832 0x19ec5aa86d50dae) (w 0x189441688291606 0x271c327892d060e 0x16144c9403d8d86 0x225c11586eb1346))) (q (q (w 0x13363278c9516a2 0x22ec57f8a291841 0x24b4118821f10ea 0x8b44fb4621912e) (w 0x268c4648d69142e 0x78c49688970c42 0x213c2de89a2845b 0x88c113822b13ee)) (q (w 0x1d5c3928a69045a 0xf34266882d1056 0xf420e841703c6 0x273c49689c70c9e) (w 0x15463989f10d86 0x303c1df403d81be 0x1be43758993201a 0x1b7a116c96111ce)))))) (q (q (q (q (q (w 0x1c6411686fd1be2 0x1904120805b0fc6 0x29f4583881b0efa 0xc4c3148801100a) (w 0x28d417880211e66 0x239c34887770e4a 0x291415589af12c2 0x312a010c3d90c9e)) (q (w 0xf6401087f7101a 0x1902010c8e70d22 0x1c9458383bd0ada 0x19ec4c9880d1002) (w 0x2d4437f86cf0dd6 0xaac32786c30042 0x3cbc3b487e48043 0x2c0c3be83130482))) (q (q (w 0x208c4148777160e 0xaac4d18021105a 0x20443278023006e 0x1b0c4e7892d138e) (w 0x1a4463983070826 0xf41d2839700aa 0x16e04988588043 0x29746b4422d918a)) (q (w 0x3cc41264313992a 0x19e452286cf0c4e 0x1f5c3e98b03153e 0x285c838831d0642) (w 0x225c64c8227109e 0x239c4d189f70626 0x78c36189af12c2 0x32547b8882c8627)))) (q (q (q (w 0x225c45d8aff109e 0xc4c115821f0466 0x193c361892d03c6 0x11f42c58cca8627) (w 0x208c53e86eb1326 0x2e941f78897192a 0x271c32783130836 0x8436189cf125a)) (q (w 0xeac1d2805518e6 0x8606f803d0752 0x331c01ec6eb1d51 0x1bac4cd4313913e) (w 0x8ac4d58f5b063b 0x341442b89e303c6 0xefe1d283a91d12 0x2fa2185c30b1355))) (q (q (w 0x3a3433d80230c0a 0x332a1ecc64f060e 0x1bac754899b02ce 0x227c189882314fa) (w 0x276c4ea864f126a 0x29a4849431393c6 0x2d54647880b0dd6 0x13444f1864f060e)) (q (w 0xc72266c9db10ae 0x34722b6cb510b0a 0xe3c1c981391c4a 0xfbc1f58e8904d6) (w 0x21f448c84cd082e 0x84411189ab03d6 0x27c40f1822b044e 0x3de45f441eb92e6))))) (q (q (q (q (w 0x8c65387f7101a 0x107419283cd060e 0x193c49a81eb0832 0x1e9a0f5c9e313b6) (w 0x121437e85710a0a 0x2ea4126858502e2 0xc8430283d71336 0x133c33c856d0dd6)) (q (w 0x2c1c5818a9f0936 0x1f5c3e984d114fa 0xefc4d588c30fa2 0x25c447b822b0422) (w 0x276c4ea864f137e 0x341442b82c913c6 0x9361d283a91d12 0x244461813714a9))) (q (q (w 0x20041ec42c98116 0x28d43b88a0d1692 0x8c01b89ab0592 0x93420d83071d1a) (w 0x3a241f78d0510ae 0xc4c0f583a50752 0x276c4e6893513aa 0x27c402a802113c6)) (q (w 0x13942f2402198e6 0x378c1a785e483d7 0x95c7a0424d8ab6 0xc8611590008627) (w 0x2d8c2d78c651b91 0x862bd8020864b 0x3d6c1a7c6ef1335 0x8ac11389ab10ae)))) (q (q (q (w 0xdc77b43bf83c6 0x105e379899887b3 0x274c44e88c116b6 0x8cc242c6c11fda) (w 0x8c01b8ef7043e 0x3e7224dc2b90de2 0x18d457483a90ba6 0x1bc42f8849b04e6)) (q (w 0x1b3c6af449b8042 0x162c54f8b030e02 0xc641ed874f0ea6 0x24cc44e8be31332) (w 0x314a266c6c11fda 0x274c49984cf8632 0x3f546ae86c11fda 0x13362668fd48adb))) (q (q (w 0x87c119856d0dde 0x126c01180371dee 0x16f61d4860c8af7 0x162c0b383850e9d) (w 0x28f4499889d1786 0x3f542f886c11c72 0x3b5c6938e27021e 0x1bbc17f84a30826)) (q (w 0x18d42fd85f10c92 0x78c4f8857b04e6 0xae4010849b0b7a 0x126e03c8926870b) (w 0x1bac58244a3934e 0x22d44d281611a2a 0x411a2bdc893124e 0x22f476088350996)))))))) (q (q (q (q (q (w 0xf6c7b446059aba 0x22cc2c58c6a8c43 0x189645488bd1102 0x2a7c5818cc90df9) (w 0x244687874f0ea6 0x20f43f689250c9e 0x189e443892f1652 0x1e244298aa11e35)) (q (w 0x22fc4d38b090466 0x24c444d89d11ace 0xc64048879e8c53 0x23140b0823310b2) (w 0x86c60b84a28cf3 0x189a10dc6e9043e 0x8c30281e30dd6 0x2e4458444a38dd2))) (q (q (w 0x35743278a3515da 0x357c2c58b3a8df3 0x21444ca83db0632 0x2c0c3b986f91132) (w 0x1d4c5418b49153e 0x1bac6ae8ee50e9e 0x15ec11986050946 0xdc10d86e903c6)) (q (w 0x18a41c286ed0046 0xdc37481e30436 0x86e1c286ed0046 0x25f44d6821f0cf1) (w 0x86c4ee89371142 0x1ba40f18023006e 0x39d210dc3850dda 0xe3c7ce86a70656)))) (q (q (q (w 0xe52251c27315d2 0x18d471286a721d2 0x9cc25183a90826 0x844f883850436) (w 0xe1601b8f048437 0x115c2988b7903d5 0x9bc14b8ec70c32 0x1074170865904b2)) (q (w 0x103c84741eb8832 0x1074170838503d6 0x17c410d841907ca 0x8c4f880210de2) (w 0x21ec0f2889c87cb 0x8c7ec8b710d82 0xdd456d8e97021e 0xf9485983fb04c6))) (q (q (w 0x106420e830705c2 0xdd610d89f105da 0x2146348ca314d5 0x76c0ef8a4d032a) (w 0xae2042c1371a5e 0x86c3788085090a 0x43f21f2c9f10042 0xe9410d83e520b2)) (q (w 0x1bd21f2c3750752 0x76c3bf8a4d031e 0xae2242c90b026e 0x26c59b45318ada) (w 0x35d41ed81610adb 0xc1c19b87a51dba 0x37e45b1803e8c53 0x284c01fc4d51586))))) (q (q (w 0x2c74173825d1696 0xeac1d286290836 0x3f542f880230752 0x3bdc24285311fb2) (w 0x27c41ba821b0042 0x14c61f28023006e 0xfc32cc2e7178d 0x43f412e8337102e)) (q (w 0x4dc3bf8ef71bc6 0xeac1d2821b1216 0x8c01b83750752 0x27c401086ef07ca) (w 0x6798a62 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,36271648864107700828045351),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(16,138554573111489),(17,1425454),(27,12952805423),(30,1094460479747588189),(31,68917073721255861844885649),(35,65289410570967669760229511),(38,8634085101539662078048),(41,79172890648591),(42,1982694),(44,747805852612901954708832616486),(45,1134986279256317967),(53,1067478468093370536),(58,8523413693779649233055),(60,4746638487918032430671427696721967),(61,111225787599529899735777297),(66,73148535450823854782677151),(67,29319808829438023770046493),(68,73148535320199122744590422),(70,1094498417932353582),(76,343044507442723927354699666677722037739551),(89,133603012108435),(91,8301904115868982517905),(92,114910240563337),(104,14362877999),(105,309514329630138465305336471574),(106,5111707018198156017450140559597599),(111,131956831363184),(112,1683603422718953213516427619811334),(114,139104396050625),(115,544757696257681158551681302668),(116,8117414157133615882380),(120,1089950282312065105),(121,118761685573767),(126,11142315338119445266463),(127,12483190842),(128,873791246241448070),(132,8265123232005697019962),(138,139103254167648),(159,4612194984015260246045),(162,8892357587952331268290),(168,55617266144289887205113992),(171,13614161041142954975246),(173,1013416029702004872),(182,117660630597718),(183,5111766453829660628064772706992278),(187,702640713217089569),(193,7896048723000072126550),(204,981886983952629915),(205,64080595611984007657504902),(215,121508115734677),(217,557139818393957665187208216715),(218,465519862336850895076083253388),(225,328071252469929851680385100756328996061329),(226,264946674421090795668117831694),(234,85222285762590),(245,326709458286860922800509747272213568159888),(269,9298239983173860819065),(278,1134993977180651535),(283,1103514964042612886),(288,194621209362531),(289,873790146729820294),(290,873792345753075846),(291,873796743799586950),(292,124804368777350),(293,155186539809360769894013406616960666820642),(294,76171292766769587997114524),(295,720663361889640587),(296,873793445264703622),(297,873797843311214726),(304,107214464712872),(306,16241868858),(307,2535581007247682056356713288040480),(308,1324114368224616454),(310,1085494517078286505),(316,8486285992611271663763),(320,896308694488260742),(324,10066796595),(326,1053944579802652841),(327,15436824666),(328,623994626214575596633694003372),(334,70427603630808318149271692),(335,70124486732194071539032209),(338,2170465435547780508135207559380998),(340,111233498338550510164246542),(344,10994736881380184383498),(348,16242311280),(349,1090003616478535849),(353,1053937981860438154),(354,1053944578930204810),(355,1053944579064422538),(356,68010010322535288118845455),(358,16616688737389691836617105506075492358),(361,212523165492200682788326650029407069528578917757329434),(367,6862873421734660751393),(374,118209849327775),(389,623989486508621500718818525215),(390,9298244509318174482601),(392,8043618171440365453455),(393,1089973376754507945),(398,16308437082),(399,123616834470152191827386402),(400,8486371557155699368032),(402,2542591242822390511428033577924570663590494348),(412,7708172398803540427430645098569757),(423,15771566170),(424,1378164161628233746),(431,7708172398804795333012040434548856),(435,8855401009271242760281),(437,1013428126947156118),(438,114859759342597481028821024),(442,623994928667224794889643589753),(444,47690922706501800334697931714337300506),(450,133055940927535),(452,34155991790795351010713614),(479,871580819169978451304943386737),(480,126454038732824),(482,8523269561547331199114),(484,842269348727054478),(492,1089994268078972975),(497,2515266397298923014271456770277404),(498,623994928667224796538911031417),(499,869298644482064504),(502,1558330690402746459),(519,106114214789265),(522,16108011632),(523,133053457252442),(533,128657491845258),(540,118761685827737),(541,2434171433598455653919885563068482),(554,15053002578592818323462),(558,117661167575174),(559,126457260597382),(567,14020088512500382638140),(569,15436283928),(574,8486484144393913065499),(575,7708187196958688130282974519984208),(576,65289669010057027776749704),(578,5111766453829918882481805177651359),(581,32342160285461448380203034),(583,73148498539327906729279638),(584,128656552321162),(585,131957033337000),(589,4746638500612454566952378854408239),(590,307042076882487431396084695084),(592,119860794843274),(593,8966198610739957530799),(596,76171182140358783877128334),(614,41875590750147011709624165753330475055),(615,37783101309035418944151566),(617,1040449725516660871),(620,16979787800),(622,1085494517279621265),(625,7708172398804795333002694585712760),(629,73450803871286449283686566),(630,12470512451469814947858),(637,995415378779332754),(638,1089990970819895442),(643,8855301930079440609313),(644,15938423776683032313870),(648,139101174407328),(651,120407261962387),(652,15771828248),(654,14564253847),(658,4612122915974116999197),(659,1080969473349263407),(662,10551929462364255281166),(664,623994928667409447422168105081),(676,123155503587415),(688,72846193360509894789431449),(690,2709868612208576140025674769516597226247413898),(691,1058448728581857449),(693,7969961814928219406489),(694,32340979549718945017880602),(699,133055739748507),(701,343045005903316438603692272835307753963567),(708,106113609998385),(719,9335079443522806939842),(720,8412710713539151020189),(721,626470808192514832617520373920),(724,626471413208890032881357258924),(729,9335079443521531822237),(730,307042983687456028022492430370),(732,106115422920864),(733,1135030266232520860),(734,1089998116370202793),(738,15436218384),(739,391236204469162750377305006122),(745,127008761061545),(751,2434178864865468816020628893401122),(757,118211795427475),(759,15705358563),(760,16242262243),(770,5111761502068101277265799122640926),(774,1089998115900424361),(775,435805674616520401644369838214),(784,11585118260681968443421),(785,18777475348516194467834805788690710562),(786,4746623645332499790841330591457310),(787,21925134043908903526335634288261075964377040158751),(788,318536366836370611091672199251988975050783),(789,62481017768964913116192491671568973864),(790,297137347494716228791800496162),(793,128108541313192),(794,1080990919329964200),(802,16242286819),(808,1360122824748253201),(809,477896845173195353846318374943),(811,4237577169922119083631047376055497164277121058),(812,4219236430703500610211267434709137),(813,13429734148749316948012),(814,1040455773099180175),(815,1982551),(822,1135039063399415980),(823,134702658117778),(824,133600864059416),(825,1135037413930541228),(826,1135039063399211180),(828,623994928667224789391078817913),(833,8265105217604838694970),(841,4612203982417885093917),(844,4908937405125148588855170555969680),(847,1080959577744744497),(849,968361341193633816),(855,34155733486830477644267549),(856,1135026960918650973),(860,864774697848676383),(861,1085473624679514269),(862,9297861642867312123931),(863,138554908549305),(870,1837534626316075094),(877,7969961801734012715143),(878,1020099166546597742856454406176),(892,2219288533457557294088377194991332577281328688705091100719),(898,16242262122),(899,720663362091008139),(900,1026919682631073959),(901,1288112509710237727),(903,14351864145614343323654),(904,1860046026913169450),(905,14499438098204019736582),(906,1982678),(907,14315123789751604543522),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,1878104952422088730),(912,3023169),(913,1504242962169978911),(914,3547451),(915,37783101309053563839332412),(917,9298244509318174744777),(918,3547409),(919,14499591230488700059682),(920,10293733599277256081474),(921,14462634676551925514246),(923,3318039),(924,2351385),(925,3449113),(926,3547417),(927,5829860261057596014622),(929,3318043),(931,3416349),(932,3514653),(933,13087531094),(934,3023135),(938,1504255606821888014),(939,3547423),(940,14794739135668052885538),(941,14499591248083033849922),(942,309519165923789298674753200160),(943,1819520227806593110),(944,788217906391629963),(945,3186983),(948,3350823),(949,3187043),(950,3186987),(951,14631485530),(953,3481903),(955,3547439),(956,34458075442046894512341010),(958,13355929156955920621615),(959,7932883666001871372422),(961,3383611),(962,86446239585456102966550550),(965,8043483046404751335483),(966,66497856824778177679360139),(967,80273610948675),(973,3547457),(974,3285347),(975,14508844018487257410519054),(976,3285357),(977,1058448728514674830),(979,14942313105852063088706),(980,15052993570294320398402),(981,1085473625417687185),(982,12323465468966217580558),(983,12885614656),(984,37783101309046965628436494),(986,3481935),(987,16979525722),(989,3187027),(991,711649014735487006),(994,2842945),(995,2842911),(997,3514715),(999,1035908187906162790),(1004,34156139337732941200875552),(1005,1089951383434608754),(1007,1080944184179867760),(1008,702641815480746012),(1011,1008911880251637793),(1012,68917073721255315042222240),(1014,8043618171438351753274),(1015,37783101309053563100954672),(1016,32644945066125572801159182),(1017,264948790484262715057731133471),(1020,309519165923712734181814820878),(1021,80273610948728),(1023,1053922586415644778),(1025,4612208486017445355549),(1027,1040450275608092807),(1028,32342381650910976496189482),(1031,3383667),(1033,15637995687),(1034,436897544447148049),(1036,2842959),(1037,3449209),(1038,9298140900131283918875),(1039,11585118278274758623261),(1040,97866602373255),(1042,1715933586945441880),(1043,1026919683100868776),(1047,76171219020309195453202601),(1051,986376289995858059),(1052,1558304301049856026),(1053,972895730502123655),(1061,8043618171433854951451),(1071,684627416971264024),(1080,1080990919329906734),(1089,11806208973589243494429),(1090,4169450593403546238990),(1106,1085489020191482032),(1107,1589839395187032124),(1123,127008023134343),(1126,837749804301860922),(1128,864771402066083904),(1129,32342160285460896812359702),(1130,551307616501095960417572125566296085610502),(1131,8117553800061904306330),(1132,14315123807345938333762),(1134,981864992377716826),(1136,1008886590141939808),(1138,16913186940),(1140,34457559077345611443757074),(1142,1040450275608510665),(1144,126457998590099),(1146,109411771653769707727052827),(1148,34156139261156903793066016),(1150,1135006073687965820),(1151,37783211944482009621430304),(1154,37783396411922745173442592),(1156,1089973375546343570),(1157,1089998115900219527),(1158,601711403165136749300100104336),(1159,127008761258150),(1160,100953275899622720009322576),(1161,127008090284167),(1162,15385147557460469604381),(1169,1035926881885814905),(1203,720663361889624199),(1214,9298212957725321977899),(1216,16242229462),(1220,16107069552),(1240,968376734893326470),(1252,87971601719431),(1253,16242229369),(1266,1094495120471548102),(1267,8264925050529462878257),(1268,13429788191944845393964),(1269,864786795631353905),(1270,1504264404458881094),(1271,1026942225639678146),(1272,16913187009),(1273,3383583),(1274,2629919),(1276,11806479192865622130720),(1277,1292568831210160160),(1278,1080987066072694873),(1279,10551947470165694996502),(1280,708167595791306944670606041110),(1281,1292568830941724704),(1282,8264979067335235330075),(1283,8265109735504090431638),(1284,11806479192865622065184),(1285,8412692696941886718105),(1286,3383599),(1287,12986944725439260139551),(1288,118208238706830),(1290,128658296479850),(1292,9298244509318174605513),(1293,8855477612254001168582),(1294,3481963),(1295,11806425149669892284448),(1296,8855419025868775497821),(1297,14206428078128464511811598),(1298,8855139778499468304443),(1299,792347517355601883927392223264),(1301,8412683683694915035271),(1302,15436791929),(1303,1884374),(1304,10551947470165694996494),(1305,102815478497427),(1306,11142315338119512449038),(1307,747772005199160331514836926478),(1308,1288055334098952214),(1309,1013406134097330321),(1311,118208171557006),(1312,12349259815),(1313,127558852329543),(1315,716158662683549838),(1316,109962371203209),(1317,118211527385238),(1318,968361891486384273),(1319,126457864577158),(1320,87421711687819),(1321,19647258443765338347929626),(1323,127558852821167),(1324,19647258394216945615552526),(1325,1085491218744606873),(1327,1013428124329910414),(1328,29319808829428677921341469),(1329,87971601793177),(1330,963850593868234838),(1331,10551947470166701637663),(1332,3514721),(1333,1040450275608019079),(1334,1445708812874547232),(1335,68917073748282960992985282),(1336,132504104542368),(1337,1085491219751575712),(1338,2951812344557387202574),(1339,2951794330158877687822),(1340,1292586425543950368),(1341,3121473),(1342,3383643),(1343,2892123),(1344,27808651491857247890653210),(1345,3416379),(1346,2580767),(1347,3121499),(1348,1134987379708313724),(1349,6862904954082770862138),(1350,133606098649178),(1351,9335079445721964413122),(1352,11806425149670160719904),(1353,1085494516742742186),(1354,29319845722916825407553568),(1355,19647258430254539801411598),(1356,127558852591791),(1357,1589823999741927438),(1358,127005539819670),(1359,3416445),(1360,3514655),(1361,4427475311459307946008),(1362,15034138720),(1363,1876182),(1364,14362820666),(1365,10603913246),(1366,14362591262),(1367,720663362091032723),(1368,842261101920067731),(1369,869282149525782664),(1370,2892079),(1371,7932901688646181142558),(1372,986407080079573139),(1373,968356393055764614),(1374,127005942481071),(1375,788217356300238987),(1376,842269348257251467),(1377,14430003350),(1378,16241918016),(1379,76171292838835427835576366),(1380,309519165923789306921090285597),(1381,19647258394225192422604814),(1382,76171219020333934464827560),(1383,3383631),(1384,2892111),(1385,126456320434234),(1386,3416411),(1387,2744607),(1388,157785287868430),(1389,12685058198),(1390,1139543209829310624),(1391,127005338452110),(1392,1134992872366907451),(1393,8486340029205837258813),(1394,8929061886975671803965),(1395,72846193360509896198996128),(1396,15503745190),(1397,19647110820264355939139598),(1398,896339318646545811890508259356),(1399,940906973449409311594649436220),(1400,8265123215508995563547),(1401,777502515631768517173306130479),(1402,1058442130840871051),(1403,972895731307430035),(1404,1080987620124303517),(1405,73148867537270222741454992),(1406,5866771764703841624203),(1407,8486340030308973068315),(1408,869297543829495955),(1409,3481969),(1410,1135030266030686301),(1411,3383659),(1412,94905289007684416478355482),(1413,11806208971939372072977),(1414,19647110820272602746191886),(1415,3023211),(1416,716158662750707862),(1417,968361341596418201),(1418,2974017),(1419,118761685803158),(1420,37783211921949166198521888),(1421,720663362091008147),(1422,9298010295746184970396),(1423,436899746356125713),(1424,106115490029728),(1425,1855518784631537696),(1426,19647258443769736931311642),(1427,133603213492374),(1428,8855274904080005603375),(1429,7708108003858232444792497196466208),(1430,11142315338119445266446),(1431,19647258394225192691040270),(1432,8265127720761850642528),(1433,8633913992245169733770),(1434,282280555275775397087943393298),(1435,32340979549718945017839630),(1436,8412728714190879137937),(1438,8855148809893817745441),(1439,1053944579064004651),(1440,3121467),(1441,2398328957001978265617),(1442,32644945066126123295170586),(1443,13355929156955450859567),(1444,3416427),(1445,557135888315051691075982991500),(1446,138553901154425),(1447,16913318012),(1448,14020088508102268911676),(1449,118210050703507),(1450,13577366650333239574576),(1451,87421308977238),(1452,7084252354570109820987),(1453,4169446095848346984465),(1454,8412710711340798935190),(1455,8892393619499203035336),(1456,9039931536143424225474),(1457,8412728726839155589314),(1458,1013430876397363357),(1459,8043730777923791315082),(1460,11141300275),(1461,105565532823704),(1462,8412728729038447247554),(1463,7969754636150751019153),(1464,1771099121151472033814),(1465,1035925782508257414),(1466,8486285988213157945478),(1467,106115020226720),(1468,123709555318944),(1469,123709823721632),(1470,1950091627960090650),(1471,127005942480942),(1472,1013397337668722827),(1473,2951812335760220307470),(1474,13577312604388260847663),(1475,1094495120471548054),(1476,783707158931955850),(1477,1013412731167121555),(1478,118211594494102),(1479,869290946759630990),(1480,594267439737468380210417491995),(1481,8892326058356624605360),(1482,8633760852811381481503),(1483,27808651491856696322809878),(1484,1013430876196315281),(1485,127007620407462),(1486,1292566082363932698),(1487,11806479192865420607517),(1488,2730433392477196206094),(1489,73752592532275843088703636),(1491,4169401060405654667278),(1492,13356005721448725102666),(1493,109412682498185),(1494,708167595791243854139286085654),(1495,1089977225112289448),(1496,8301994203254759858316),(1497,12765628834750780399645),(1498,76171219020335037466517712),(1499,3948044635120968810538),(1500,9297870667662847082529),(1501,8043492068451037167649),(1502,29319698112917294823981078),(1503,29319698112917294823981070),(1504,87971600752655),(1506,5829873772406635765784),(1507,515043509127709532471063355532),(1508,5829873772406635765791),(1509,29319845736440270149648410),(1510,716156463458951310),(1511,986376289995956366),(1512,1585329197751697440),(1513,1080962878159519856),(1514,3579064711052293357600),(1515,11621863147636018077725),(1516,1657386792527921249),(1517,309514329630174497402702397472),(1518,7342218522535402225678),(1519,132506655146153),(1520,1585333595798052896),(1521,708174850526816272957429399599),(1522,41875225666782005104206695762565955729),(1523,240188176272918691969226989599),(1525,8486475169637500256450),(1526,131951059804241),(1527,15975443353523779272733),(1528,86441553675605619748577297),(1529,104577987070891935062900751),(1530,118761685926023),(1531,12765709907790410276893),(1532,240187873930747283524966146070),(1533,940939013525403965817992208413),(1534,264946673683342639256731639822),(1535,1089990971021205705),(1536,97318121816214),(1537,9297870667660967288857),(1538,127008761127081),(1539,37783212016548400826384464),(1540,29319845686869884500394006),(1541,8560329705974331482306),(1542,14020088512500382269497),(1544,1855536378965262368),(1545,94904624852840169098043423),(1546,62870046267194771252543623),(1548,12765561280205473407007),(1549,8265109735504090824902),(1550,8929264583050610270409),(1551,3579064711052024610830),(1552,10551803339584254976022),(1553,1558330689396105298),(1554,72544183293541875830874272),(1555,1418702609883824188),(1556,1288047087694594065),(1557,183631797157902),(1558,2951794321361710825489),(1559,7121294485150973960312),(1560,1292583126337929242),(1561,123617277192009961460531234),(1562,9298244509318174679241),(1563,4612172457219889520669),(1564,19647258430245742634549270),(1565,8117288055794293702795),(1566,7121294485150168449052),(1567,72846193360509895997669536),(1568,123708816728209),(1569,8117414157133615824923),(1570,1441249191900184608),(1571,2951812335760220307473),(1572,981886983818403975),(1574,87971601760271),(1575,4169297444625050714129),(1576,118761684787223),(1577,309519165923618152542258733070),(1578,720663361621205127),(1579,146091433479693359695507202062),(1580,1085473625619144864),(1581,13577366650333239771216),(1582,118761685434451),(1583,34155991687204313848217632),(1584,12765709898993713274909),(1585,106115489833113),(1587,118211594076231),(1588,118211594018951),(1590,8855477593009259143328),(1591,4169432588352093552672),(1592,1932097572630626384),(1593,1884347),(1594,972895731106177177),(1595,11806461196059701379097),(1596,1932097572362125344),(1597,104580053358429769665429575),(1598,8929206035155875692742),(1599,1085494518957662409),(1600,1558361475721682970),(1601,1085473625686147217),(1602,13577366650333239771233),(1603,12987070831177367224352),(1604,237499880882190),(1605,1008924528125477059),(1606,132506990485680),(1608,14508844000472858901004305),(1609,127008761372807),(1611,6368958896100940945220405467365416),(1613,15975290227836303171606),(1614,133605160050835),(1615,1094493471136465043),(1616,12987052816778589241376),(1617,1089990971155439762),(1618,34155991763778153507848224),(1620,87971601793171),(1622,2974031),(1623,8117553796212875042955),(1625,87971601784974),(1626,12765561280206010277917),(1627,1932106369059225632),(1628,73451099037217024275710150),(1629,940931148534689183821508083744),(1630,648596970684858415),(1632,11806208973588706623517),(1633,873792346357121158),(1634,309514329630138468605683433504),(1635,14020088505352482938909),(1637,1558304301117038618),(1638,309517654212968340240143351840),(1639,309519165923712737481087778833),(1640,4464548965583463874585),(1641,1445681871819456526),(1642,123615100291544634567647238),(1643,11806479192865420779552),(1644,11806479223652350337056),(1645,117269494144196338226946082),(1646,37781330205425513064038426),(1647,8412728729037172129949),(1648,68917073725758914401157277),(1649,11806208973589042167833),(1650,122105197422654854925770786),(1652,792729752825897095),(1653,72846045714490915384860847),(1654,1085463728873414798),(1655,37782510941170765541007377),(1656,1085463729074946190),(1657,1085463728604979342),(1658,1013397337870123150),(1659,1013412731167154318),(1660,1630361895557619754),(1661,1589821252104241226),(1662,29319845736440270149992480),(1665,869287647553724561),(1666,106114483200145),(1667,869295895300276381),(1668,1855536378965327904),(1670,94905289007702009469853725),(1671,10551947455322220896270),(1674,309519165923766777377276010522),(1675,1085497268004839597),(1676,13691871370),(1677,73148055835457595490033799),(1678,873796744135131270),(1679,8633913992245169840270),(1680,1035946125889290383),(1681,1035946125889290374),(1682,8486488680432355401862),(1683,127005942472854),(1684,7158124910807975280774),(1685,1008926719497068587),(1686,11806208973588706598929),(1687,968376734960574611),(1688,48060409819999336426815512),(1689,69823878766432928203858114),(1691,968382784086392978),(1692,1445681871819456550),(1694,128107534688406),(1696,127008760782983),(1697,972895729025728659),(1699,995413729444282515),(1700,96718677547955175890878481),(1701,87421443252359),(1704,10066747431),(1705,8302030247994227081244),(1707,703177750965524787600633831443),(1708,4169279430226541232145),(1709,131956832125040),(1710,86871082655759),(1711,1657386792259026961),(1712,1008885488952279121),(1713,118209446797447),(1714,842261101920100502),(1717,1504264404458881038),(1718,864777994169081871),(1722,837768498281513018),(1723,788217906391597191),(1724,788217906391621767),(1725,190770636734478),(1726,1085463728873529489),(1727,8412526042313250930856),(1728,810742502202261534),(1729,37783101309053013345042446),(1730,37783101309053011197304846),(1731,864790096045736000),(1732,7084337941660231131200),(1733,9298244509318241452204),(1734,842260551761551502),(1735,72844938756707060769087634),(1736,1040455773099180166),(1737,1094503917571063974),(1738,1094503917638443174),(1739,101716571013289),(1740,76473561164692741804105885),(1741,127008760193063),(1742,91270203826323),(1743,6862977020473640075402),(1744,52594139911488624389079174),(1745,106394770266968808303108128),(1746,1013397337601654926),(1747,601703846640862854327546560650),(1748,7379593943677947527302),(1749,1585329197751664672),(1750,123159598211216),(1753,981868288160776281),(1754,1049465171444301974),(1755,72846340947976033335263408),(1757,101716973633686),(1761,1504261105521393734),(1762,1504261105521393678),(1763,968361891486474387),(1764,8301958174457740894356),(1765,8966153565944704819334),(1766,788217355763310608),(1768,968370137823658119),(1769,968361340858089606),(1770,9298167906338033598497),(1771,1585320401054203921),(1772,968361340858146959),(1774,968383331963191431),(1775,7969961801183921356935),(1777,9298172442926029996188),(1779,76170628652458287555674268),(1781,851283146326794409),(1782,1135028616763613340),(1783,8633787863964255625246),(1786,1040455770549117063),(1787,1044962120163614886),(1788,8412728724089973784721),(1790,8892141388779454971934),(1791,8892141388778314014750),(1792,65289410570967669760229521),(1794,72846193360509896266252482),(1795,8892357580805304238225),(1796,131957033476281),(1797,9298140884736309698590),(1798,321263112565330333312722423503567937839244),(1799,1932061834408574990),(1801,123159664853081),(1802,5829855740962542395422),(1804,131955691233424),(1806,1135035757280059467),(1807,675620217716523094),(1810,96768768655499),(1811,1089973376754548902),(1813,8486475169636828758150),(1814,941344690761965702),(1815,7121294485151041167390),(1817,8892199937224012447774),(1818,8892344068353730928655),(1819,129203220398110),(1820,129203220455454),(1823,309514329630138468605683433501),(1824,8929061897423448850567),(1825,37783211921949165929889821),(1828,139101174407344),(1829,1134986279256858705),(1831,8744810635517526139046),(1833,6494042135150621548688),(1834,601696894136758918143689146432),(1837,869298093786661009),(1838,16175112368),(1839,12349202567),(1840,37783101309056312685330464),(1841,87971601817747),(1843,133601804148883),(1844,73449327879534231757643840),(1845,13356005721448725102634),(1848,7084252339176946802713),(1849,16242204843),(1850,1080990919329906854),(1852,101165808476307),(1853,720663362090942603),(1854,788217906391654539),(1857,7158124917955404873866),(1858,4624869764775942602002249773301894),(1860,98967590600824),(1861,869298092914122872),(1865,9298023757610624966720),(1866,1058442681200779430),(1868,14056981992950078890013),(1869,68917073748281861346967709),(1870,13577366650333239312401),(1872,124806650757288),(1873,1026923531391565992),(1875,1089950282312196177),(1876,981870489063325789),(1877,1094495120471548039),(1878,1012654900665982928595003260938),(1881,18777373889419200718953653516160606242),(1882,16242204859),(1885,1040427732599791755),(1886,1932106369059192864),(1887,968360791436935192),(1889,118209849475219),(1890,127005942497455),(1891,8523422685585539956886),(1892,15436333086),(1893,126454441386014),(1894,183632469221390),(1896,10604142622),(1897,708177870553815886262413033503),(1898,86869069873182),(1899,1040449723772035231),(1902,1053941280395296874),(1904,101167217819795),(1906,86446239585456102966550542),(1907,4421951548721748129503201106059278),(1908,873799492578656390),(1909,1008926170479853643),(1911,981870484633411611),(1912,76472970819351583693226144),(1913,80273610948723),(1915,133055940337760),(1917,1089970077414260850),(1918,1008905284121591904),(1921,15033327712),(1923,711654509138894875),(1924,14630674522),(1926,6862891406993494630427),(1927,1080990919329906727),(1928,15385066493217536729117),(1930,1008885483583037465),(1931,225322920576877649162462814222),(1932,6936696433977169379421),(1934,86441553675605619815735313),(1935,264946673646399610962649014289),(1936,122408351372412926619615298),(1937,529886699713699103678827380822),(1938,64683988425928083304095761),(1939,4427745561524495343667),(1940,123315045737123898500644930),(1941,837770697841623155),(1945,50180425894263872336332128754988285986),(1946,1288112508703596570),(1947,788217906391629969),(1948,12987070831177367158816),(1950,117570471193471488694116358),(1953,1866207010990629628061817726304287),(1954,1085495068646047889),(1955,963817603619627039),(1956,96768164479022),(1957,1657386792259166225),(1958,833262149673730190),(1961,7708172341677700124820318760296474),(1962,96768768655375),(1963,106115020071065),(1964,18136064199188363872485390),(1965,106390084321065885076029457),(1968,32342160285446053338259470),(1969,34154552751076428336021521),(1970,1445717609303212064),(1971,12765583798204147130397),(1972,11584825526706189361181),(1975,8412728728487013326993),(1977,29319845686869884500394001),(1978,1950085030084919327),(1979,32644945142687316960469018),(1982,14020088509750865256508),(1984,76473450488747293545136322),(1986,1139543212648169648),(1987,1085491220019667089),(1989,18136064221712409658867734),(1990,11142306355109513519118),(1991,8966176092743229816966),(1992,170157800778040553344717729201773397532706),(1993,87421711761561),(1994,63145348290970494991996903881989120026),(1995,12765628834750780629023),(1996,11585037196439035723823),(1997,96218610016398),(1998,1040438178899951791),(1999,16241590296),(2000,1876083),(2001,8633913992795529773222),(2002,7895895597313065795670),(2003,32342123342427107184951310),(2004,32342123342427107184951313),(2005,13577348635934797013040),(2006,1585386373430124576),(2008,12685058214),(2009,1139543210835968173),(2010,8892357563211104788625),(2011,136128068075627420567365118791552516448262),(2012,1089950282311655439),(2013,2398346971401226027025),(2014,1080969470195408960),(2015,864770297587687439),(2017,12765709907790813421594),(2018,9298140877039728304144),(2019,8855419025868774957083),(2022,123314123386407213708361757),(2025,37782879876034095910985742),(2026,138554706460793),(2027,133055537684570),(2028,133051511152670),(2032,15704342615),(2033,792372904576340262918207832078),(2034,15571148995),(2035,1914091971288039472),(2036,76472675437228434505547921),(2037,9664618512),(2038,16241524752),(2041,66498483964537087903039633),(2044,37783396411922195417628704),(2045,166029410197518),(2046,133605092663449),(2047,122108185952827929656680482),(2048,126458870571104),(2049,15436873824),(2050,1089951383434608761),(2052,539769061058762446553242501160),(2053,9298212975316300472413),(2055,12359732910583863271455),(2056,126456723087424),(2057,15436611648),(2058,7084252339176946802719),(2059,7084252339178893434944),(2060,117660630065216),(2062,1026919682966642856),(2063,10551803340134145040398),(2067,1053944575439527979),(2074,94905289007684416478371869),(2077,8855491099955487432747),(2082,837756396002205711),(2089,237499880914958),(2090,15200680128819680215100),(2094,711652310518341665),(2096,981883686357368922),(2100,16107880560),(2105,837753100084912186),(2109,14362476560),(2111,7895891089862395871265),(2112,810742502202146832),(2113,1139516820207952017),(2115,1134992876058189917),(2118,16241639454),(2119,1089970077414260857),(2124,711652313672720417),(2130,14362574876),(2133,91282754799923772919242790),(2136,8855139800492855271457),(2140,32342160285446053338234894),(2143,8043649714780571410522),(2145,9298167940976811344081),(2148,1531991),(2149,1094477524929470599),(2151,1103500120501665942),(2153,309519165923712734181747466254),(2160,15436562490),(2161,15436914809),(2163,1008925627301560472),(2164,124808999395466),(2174,133052987965608),(2175,8929093425370827563153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576518 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133637784cd0571 0x22744998ad91841 0x114404586c110f6 0xe2c09c861b0c1e) (w 0x2d2c25e803f021e 0x97419b841b05ce 0xea41d583a5211e 0x3f642668de30926)) (q (w 0x14c437786791dee 0xea41f28023006e 0x86c01089f106ea 0xf9631288be86eb) (w 0x13364d6857b134d 0x14c643181e516e1 0x2dc40f2856d10ed 0x226a298c53102c2))) (q (q (w 0x3dd43fb8aed0c9e 0xf9429888871132 0x23140b08f8a8a63 0x14c449b88a112fa) (w 0xe443758263021e 0xfec1ab8ffd1f62 0x10741e6830705c2 0x8c37482ed0832)) (q (w 0x2c6d38c6887f7 0x1afc356453180d2 0x32741ae853d0c26 0x14c470f84f91b3a) (w 0x4dc0ed81df00d2 0x5846ac45318a42 0x186c44c885108a2 0x2a0c5a487730df2)))) (q (q (q (w 0x28e4313874f0ea6 0x1a9c73a456d87ca 0x2642b6810f072a 0xde4772456d87ca) (w 0xc1c5948b910836 0x189c1318ee686f3 0x2f241bc80990ada 0x267204ccd5d07ca)) (q (w 0x2284462885916b6 0x26604c89dd13ae 0x218c49281e50389 0x7320e2c887125e) (w 0x11440e28ad91dde 0x37e45b184f10a6a 0x183c04580af002a 0x135401f810f0272))) (q (q (w 0xb9c12e8b4b097a 0xf94314841b163a 0x13341d483ab074a 0x1d3a0e2c023006e) (w 0x300c769841b0e3e 0x21fc4ce8161066e 0x22844be88fd118a 0x1bac04c81c5126e)) (q (w 0x14c4266824d0926 0xfec1d283ab0752 0x1ba43768023006e 0x86c01089f106ea) (w 0xf0c16d8b1c8133 0x31b420e841b05fe 0x8410d809904e6 0x86e1ec80228133))))) (q (q (q (q (w 0x231c802424d8456 0x61c77b8bb109fa 0xb6458081b50316 0xe94631834905c6) (w 0x8c01b841b0752 0x43fc1f4824d0832 0x93420c83a50752 0x844f886ed07d2)) (q (w 0x1ba403c418b8132 0x269c4f386c11352 0x8ac1138927135a 0x62c01180370132) (w 0x76c0be8e1e80f3 0x148448581371cc6 0x9363608932836b 0xb9e1558f171fad))) (q (q (w 0xb9e17386c113a5 0x193c1bac4870fe1 0x9341738bbb172a 0xc6442a424d9aba) (w 0x93612682e78d82 0x24cc42a90d313a5 0x16742f184bd0d82 0x357401b8ef7049a)) (q (w 0x3f6415c8fd50046 0xeac4f88099036a 0x840c580790d32 0x2de460e844e849b) (w 0x24cc5f8899886f3 0x2a843608fed10f6 0xc941bc43c38eea 0xfbc20d82e31762)))) (q (q (q (w 0x39d457485fb1d42 0x98c17382f486f3 0xe941d58ef706f2 0x8c01b85bd0d32) (w 0xeac7ec83c30572 0x1a641268d5d0dde 0x62c03c81b50046 0x9364f880210132)) (q (w 0xb9e7178b211b01 0x2ebc20c83eb211d 0x8403c85bd0787 0x2641268d050316) (w 0x38242758394849b 0x31a4535827708b6 0x76c0be81df1c3e 0x148409b82ed1cc6))) (q (q (w 0xf9630288be87b3 0x21644ce81ed1e2d 0xfa649b897d10fe 0x24bc41e8d851249) (w 0x42fc5fe8edc899b 0x113a275c3cd07de 0x1a946e48b6311da 0x4c473a8ae90216)) (q (w 0x2de4699456d8716 0xc942bdcac30a76 0x9745d8856d1586 0x13ac20d834905c6) (w 0xeac1d2849b099a 0xea41f286eb1aba 0x27c41ec8037121a 0xb8e01180210dd2)))))) (q (q (q (q (q (w 0xf3432781711eed 0xc6420d8851108e 0x1bac17183071652 0x1ba44f883d907ca) (w 0xfa2171c0230042 0xeac17188590632 0x24341f286eb1aba 0x8437489f107b2)) (q (w 0xc1c78f42e38046 0x265c1f781ed0836 0x27445e9887910a6 0x1bac1f282e31262) (w 0x24341d283ab0752 0x841ec86e90046 0x1bac27542e393e2 0xfac1838d750136))) (q (q (w 0xc966828419083a 0x121c5a285890fe1 0x4184327809b02e2 0x35d45e988fd1dba) (w 0xb9c19283a50dd6 0xf64171840f1a0a 0x8c03c824d0dd2 0x26401089f10316)) (q (w 0xea41958f9c80f3 0x31bc56787ac8317 0x3bdc6d18bed0fa2 0x265c5f68bf8849b) (w 0x93449889a713fa 0x1840de857f1c72 0x43c874837700d2 0x88c693838f1c4e)))) (q (q (q (w 0xcc40f1822b0422 0xc1c63684130822 0x1bbc56f82ff0116 0x2642f886490de2) (w 0x9cc574818b0c6a 0x26603c802113e2 0x30942098e2521d1 0x1a9c37684a3072a)) (q (w 0x18d404c82238bda 0x1e41398ae90316 0x1fba03cc02113e2 0x30a405a81a50346) (w 0x2d5440687570e5a 0x357442b83190996 0x87c119889f1186 0xbd204cc1e30456))) (q (q (w 0x2d5440687771e1e 0x7ac18c84cb0752 0x1bc44ea809910ae 0x2d648c809b13b6) (w 0x2d4745840f07cd 0x275404c80851186 0x24644ed86f10be2 0x2b5454f835e810b)) (q (w 0x72459f874f1506 0x58418c82c90f3e 0x8cc44f88c310ae 0x276c0f1822b043e) (w 0xdc4d58085126a 0x27c401089e31232 0xfc2f1409980f2 0x34547ac857f021e))))) (q (q (q (q (w 0x3a2c1e68c3d02c2 0x230c04d84cf10ae 0x270424289d5167e 0x24d42de891913b6) (w 0x1dfa05ac9e3010a 0x98c1bc41a39216 0x2a7c3b984e305ea 0x1d3c3a98a8315aa)) (q (w 0x230c0b881ed0392 0xc64164887d0346 0x1a6442b83a50756 0x21449a85bd13b6) (w 0x2d4377899b13c6 0x246401b89ab0132 0x69603c89f10042 0x10346f186591639))) (q (q (w 0xbb40da80b7007e 0x245205bc5bd026e 0x5c40e4874f0d26 0xeac2ae856a83d7) (w 0x7ac0f2887d049b 0x277c4f1889f0136 0x2dc461899b126a 0x270401b89ab1d16)) (q (w 0x30bc03c89f10042 0x2d437781a51d16 0x27c404285bd0132 0xdc4d589e30042) (w 0x133a042c0791232 0xf6429840998592 0x1bac0e240b585da 0x215c11980b507f6)))) (q (q (q (w 0x1ba44ea89350132 0xdc4d589e313b6 0x21437680791232 0x103c61789f10042) (w 0x26442b82331d16 0x1ba437689d5126a 0x246401b89ab010a 0x1e44ed89e313e2)) (q (w 0x1f441df84e2810b 0x27cc5418ad5153e 0x3b5c4618a310e9e 0x22c636841303c6) (w 0x2b7c17f89351336 0x17c473986f10dde 0x9cc73a89db13c6 0x27c403c89730316))) (q (q (w 0x39d41118021010a 0x25cc04282730316 0x864f8802100f2 0x26b203cc53f18b9) (w 0x341a042c91b006e 0x40d44e94099874a 0x3a2205ac89d1266 0x29c462c83e71642)) (q (w 0xdc10f8ef6816f 0x1d3c2c58f10834b 0x23045f18999038b 0x1b044f0889d13a6) (w 0x1bcc0d28ef70466 0x3bda0f5c0370de2 0xdc0f582238456 0x69401141eb8046))))))) (q (q (q (q (q (q (w 0x1ad435b88e8834b 0x162c6ab8c610e02 0x2d431086ef1332 0x1d1c5418ad5153e) (w 0xf6c0b081c90e9e 0x21ec44e89331182 0x3574171c6c113c2 0x69410d82310466)) (q (w 0x8c0f189f10a42 0x8c01b822303d6 0x27547e9899a834b 0x7ae44f86f10de6) (w 0x2b5454f835f15e5 0x5840e4874f1506 0x230c6ae81eb126a 0x8ac10f8233113e))) (q (q (w 0x278c48c80371356 0x1d20d2c1e3034a 0x367203ac6f10be2 0x12140d180890386) (w 0x77c1d5806900ea 0x148409b82ed03b6 0x16e484740758576 0xb8a0e1c2bb18b2)) (q (w 0x9342908d5d1792 0x2c720f5c1c31fb2 0x10745e3868b05d6 0x320c1a184dd09be) (w 0x86c12681eb0447 0x69403a82bb0386 0x70e01089f100aa 0x17942f183431725)))) (q (q (q (w 0xf0a0f5ce351aba 0x69415d81c30d76 0x113a0e1c02100aa 0x1bbc2cb85990e56) (w 0x93411180d48437 0x2b9c10d857f016e 0x26ac4e0897313e2 0x3a2205bc021006e)) (q (w 0x230c05b86bb0132 0x69403a80230386 0x844f880550576 0x8c01b900080eb) (w 0x20f40488d0e816f 0x3c720d2c925110e 0x213c4c98b09150a 0x271c496889715fe))) (q (q (w 0x3b2c0e1c6c3139e 0x1bac119821f03c6 0x1bb401186e9016e 0x8c01b832100ea) (w 0x1e241648e0e85c7 0x2bcc461885702c2 0x8ac10f8233113e 0x78c17189351356)) (q (w 0x8c01b89f10dd2 0xc42171c0750dda 0x76c0ef82790dd6 0x2f240e14279826e) (w 0xba458e41c39d96 0xd0c26f841d0d16 0x9340e182eb9906 0x9e43758023016e))))) (q (q (q (q (w 0x1bb437482e314e2 0x2de4f880750042 0x230c75482eb01a9 0x1bac05b89e31356) (w 0x8c01b89f104f2 0xb8c53880750dda 0x248c74440b78042 0x29c405b86bb0132)) (q (w 0x2a0205bc02105c6 0xf6c0b380d59dd6 0x26944c68b050556 0x84449380851126) (w 0x70e0118037043e 0x2bc415583db01a9 0x224c4d2898d160a 0xdc4938085116a))) (q (q (w 0x3560e180858046 0xf6c783858b0915 0x231445e88b30556 0x692108c8a91102) (w 0x2494443892f038a 0xc13441a5926e 0x8fc39787790eca 0x17cc2fb877c8007)) (q (w 0xb441b2827d0006 0x28d460983bd05ee 0x1e843bd40038556 0x127c1b883510cb6) (w 0x355c38187010546 0x162c1de81a9034e 0x226443b83db0c42 0x8fe00181c593ae)))) (q (q (q (w 0x26744ca8b091121 0x2a7c3b98eef047e 0x1d4c3a38a831692 0x6960d28ee50e9e) (w 0x8c41198d5d0422 0x180c348867701aa 0x1ba40e181e30046 0x2d243b9800281ab)) (q (w 0x8c63a787531506 0x21240b880911e3a 0x249c45a89a5131a 0x70c06a822b044e) (w 0x180c374869103c6 0x350206ac023006e 0x1a435d8e1f1d42 0x77c1d2853102f6))) (q (q (w 0x148409b82ed03b6 0x6920e1c6e9061a 0x88c6ae82111792 0x1a4433b8085049a) (w 0x8c374830d0c06 0x8c2042c6eb01aa 0x1bec3f941a582e2 0xc1c3ce87f10482)) (q (w 0xd941a8841b0ef6 0x304c1de80db079a 0x12ea111c1710556 0x1dcc3da82f71b36) (w 0x73424382230f0e 0xaac0f58171034a 0x3b741308efd20c2 0x35d417388fd1d42)))))) (q (q (q (q (q (w 0x70c04286bb0132 0x1bac011803701aa 0x2dc30186ed061a 0x27c403a86910dd2) (w 0xea418940758042 0x13c486786ac810b 0x36d43468a4b089e 0x393c1c583871586)) (q (w 0xa441d48d170cd6 0x1ba43768ac70bde 0x397417789f100aa 0x2de01080750666) (w 0x2ac09b821f02dd 0x2ec2b28e731a82 0xadc16d868b0836 0xeac6bf806b0566))) (q (q (w 0x38940c58f9d074a 0x9cc17f8ae90606 0x1d41998e5d016e 0x1b9c010c9f10042) (w 0x1d651b88bc80d7 0x215c0b082c90f3d 0x2de0118b3f113e 0x2da03fc07f0965)) (q (w 0x8c4ed88570632 0x3563708054816f 0x7e441a416f8042 0x62e5e48bc51102) (w 0x161c5e88a7f1995 0x3bbc45941c382ce 0xe1401141eb9e0e 0x26c0d28a668447)))) (q (q (q (w 0x843708222834b 0x2d6c37289248447 0x24bc4548887107a 0xc6462b42319262) (w 0xae43608fed113a 0x3574155908d016e 0x8c438280b78046 0x8cc11581e30dc6)) (q (w 0x344111821f0042 0x84370806b0046 0x68c84190fc80d7 0x8401180d10a22) (w 0x8c20d1c16f0b7a 0x106c2d183370b62 0x2da118cd7507e2 0x168c20d40b78316))) (q (q (w 0x396a11fc5b107e6 0x2dc382427987e2 0x8fc12690fd04f2 0x88c2de81a30462) (w 0x1b9c01180d10a22 0x840b786e300d6 0x18d2035c0210dc2 0x1b8437385f1010a)) (q (w 0x840b786e300d6 0x18747668fb280d7 0xbdc724826321fa 0x1e7c3b987b5060e) (w 0x42347728eef0ea6 0x357438282650556 0x88c10f822b0466 0x17c415d86e503c6))))) (q (q (q (q (w 0x1b9c01186e30dc2 0x216010816f00d6 0x3bf41308a8f15cd 0x344042851115ba) (w 0x1b8415d8023006e 0x84072862f0bfa 0x281a042c16f00d6 0xe5410f80f91b5a)) (q (w 0x2ec22e81310156 0x3ecc01a82510756 0x38941818e2715ba 0x39246bf8ae90c3a) (w 0x18bc042833304e6 0x39415d85f10bfa 0x1b8c03586e10dce 0x3b0a010c02102de))) (q (q (w 0x10b4645406b86b2 0x9ac7124085887a 0x2ee1ae8ec2816f 0x22aa068c1311571) (w 0x20fa072c6b920ba 0x82c6e6416f840e 0x82442f41a39b12 0x247410488628447)) (q (w 0x8ce1078ca88463 0x2a3211fcebd0f31 0xf54668824d8b0a 0x1b0c4e7894510ea) (w 0x31cc02a802121c2 0x48c0d181de84cb 0x854558427983c6 0xa460958e1e84fb)))) (q (q (q (w 0x24ca151c0a51799 0x3e448442bb87aa 0x13d469140f9872a 0x4ac4e78bdb1326) (w 0xc5c51690e10d86 0x1f3a164c0212022 0x213c45d8b7514a2 0x82c0fb86c3112e)) (q (w 0x404416481e30406 0x31cc02a80230042 0x93448242c984ca 0x93656983d50d86) (w 0x213c45d81230545 0xb4610581f70d86 0x4044168824d1699 0x99463980550592))) (q (q (w 0x29443ef424d8042 0x93612680de8593 0x193c48285c9180d 0xf544c989c70b0a) (w 0x438436186d10daa 0x13d43749011169a 0x15140b6812b0a72 0x31cc02a824d0a7e)) (q (w 0x37e06f802104ca 0x2202126c12b1f49 0x1cfa132c191030e 0x34e420442d18246) (w 0x1b5c3cd8a1e85c7 0xc5c2e88ca50fba 0x287a175c4c705cf 0x1b5436c867f0e42)))))))) (q (q (q (q (q (q (q (w 0xc46263830d862e 0x93c0b7c16f10c9 0x272a190c1e314c6 0x5a06fc0df0dc2) (w 0x16cc7f481b907ea 0xc9608180490096 0x217c3df82d103b5 0x48c0fe886485a3)) (q (w 0x78c0be81df1112 0x405445541fd80d2 0x151429c816c8657 0x2d5c55d43318a7e) (w 0x48c42d4349831e 0x4f4503435182fa 0x1cd4276811909fe 0x37438d80070f82))) (q (q (w 0x1d5c4ff8a31003e 0x17345e587dd09ce 0x19fa00fc1710b86 0x217a1afc40b0dae) (w 0x4f41d942918522 0xa44774810104a6 0x2162908085027b 0x28ba148d017127d)) (q (w 0xd9607b80ef1a46 0xcac10181f71101 0x25140fb88ba8657 0xb421bbc6c306e3) (w 0x20e449f42d18412 0x7dc3df4379928e 0x9e4111438591a2 0x161c357422391a2)))) (q (q (q (w 0x9e649a8919062e 0xe1e303860914ed 0x215c04584d10712 0x253418b8a51147e) (w 0x1ed4154438b8042 0x299c04d87531606 0xc5c1c588c3098e 0x273448c8935145e)) (q (w 0x31cc4cd8279113e 0x37c4ed8021129a 0x2dca13cc0550dd6 0x28bc02a813106ba) (w 0x9e606f82790ff6 0x43c3ee87571401 0x25c447b801f0b9a 0x7e461899b126a))) (q (q (w 0x19fc1e883cf0c45 0x28fa154cb030812 0x3204691438b814e 0x30243e8810f14fa) (w 0x27521d2c4c717a2 0x120c24380730582 0x348c03b84e70aea 0x1f44087885714fa)) (q (w 0x1ce2e88bbd102a 0x27cc3c882a90ea5 0x15446718eb28553 0x14ec52780ca8753) (w 0xea443e812b0442 0xc1c191885700ee 0x23dc4f987910552 0x131c4e689bf12e2))))) (q (q (q (q (w 0x4442aa43a98a7e 0x1d6c3d487c30e36 0x25c29d845f08c2 0xea45008a31021e) (w 0x25c447b80730a7e 0x144010894d137e 0x160c26389cd0d96 0xe942c3889f0b02)) (q (w 0x9e41c588c302e2 0x276c6398935145e 0xaa2039c0df1336 0x27c51888570646) (w 0x160c2c080730116 0x266c2638171074a 0x276c4df897111ee 0x24d4010894d139a))) (q (q (w 0x28bc1c588c318e6 0x15437580df04f2 0xdf40a683b280e7 0x32741ca80fb04d6) (w 0x4c41ae84f90176 0x1fec51780550177 0x37c010827900e6 0x161c1d28a2e80e7)) (q (w 0x65c461889f1336 0x37c4ed8191030e 0x227a07dc07302ba 0x61e49a817d0386) (w 0x27540c383a51185 0x57407d8a2f1336 0x1ba406f89db00e6 0x20646e140fb80aa)))) (q (q (q (w 0x161406a89e2830f 0x35606f899b01f6 0x35407dc6eb00a9 0x1ab437086be81ab) (w 0x3541b287fa832f 0x1fea039c0df00e6 0x215c4618e6314a2 0x80c10581f7113e)) (q (w 0x37c4a6807303c6 0x143471540738042 0x33b206ac4fd088a 0x1b0c4c940df813e) (w 0x35606a8d228387 0x161413cc3d51209 0x1b0c4a289cf0553 0x31cc01086e121c2))) (q (q (w 0xcbc05b436580aa 0xe964788d22816f 0xea6197826b05fd 0x3e420e1c3650385) (w 0xf4c1de436599b2 0x70e07d81c28757 0xd2629081930691 0xefe10582091061)) (q (w 0x78c1908123049e 0x93c16888d0849f 0x78c0e08ca903b6 0x37fc0fb8d86849f) (w 0xd42168c5c30fce 0x7f40ef82030412 0xdda0fec1e300d2 0x93e0e18021049e)))))) (q (q (q (q (q (w 0x7f45ba8085145d 0x2160f185c30042 0x21401083770385 0x20fa042c1c3049e) (w 0x5de0bb88890402 0x3bc0bd81df014a 0xddc0f181fd0446 0x2140e18021049e)) (q (w 0x22e40fb8942810b 0x101c14483ba8387 0x77a0fec7990f12 0xd347cc42238426) (w 0xa260058d1a849f 0x3492190c3071c49 0x144c0a943518262 0x10b4214853486ef))) (q (q (w 0xc1c180869e8787 0xe5409183b287b3 0x40412182471dd2 0x3d451f43e584a6) (w 0xfa60de823487cf 0xfc62fe85ff0d09 0xe521f9c6730d15 0x14e429d86a90c22)) (q (w 0x1036602860c87f7 0x1c42207ca4d0efd 0x25cc22744118542 0x333a209c55b1382) (w 0x25426744198996 0x10760ff88308837 0x76a242c13518a9 0x814419449b8aee)))) (q (q (q (w 0x4bc64f449f83f6 0x107620e885a8947 0x1336429820510f1 0x133e12181011ce9) (w 0x1fba271c2ab1f75 0x116429b44eb8646 0x144e1f08b508a23 0x3a7229bc2050035)) (q (w 0x144c49b45558646 0x1596443892f1262 0x146e287851b0d59 0x15ae0c681910fbd) (w 0x14d22b6c1350db5 0x25ac227459788da 0x1c8420245999372 0x3b6076810a8b47))) (q (q (w 0x4322dcc1911701 0x4360a9815906fa 0x1ba437083fb1769 0x29f42b890aa8b7b) (w 0x98c2058791141a 0xe441ca8023072e 0x15fc2de83d915be 0x16fc22586a909ce)) (q (w 0xf6637085390a1e 0xaac2decadf0045 0x253c1ed84871502 0x247449f8889128e) (w 0x1ba4370857f07b2 0x24037845f0dda 0x14e429d84f9033a 0x87c0e881cf1bda))))) (q (q (q (q (w 0x17940f18213043a 0x73e0ae86ed0dc2 0x379c0ce812f1a8d 0xf6601a819a83a3) (w 0x221a20ec49f0839 0x28422e4c86303f6 0xf6429d45f380d2 0x5ec50881d51496)) (q (w 0x17640e081d10b56 0x25f47d441d1894e 0x7564eb8859133a 0x24bc0c3c1871995) (w 0x332c4ce43d9924a 0x17cc0e845f793ae 0x73c2ec86ed0dc2 0x32746ef8aba839f))) (q (q (w 0x92428d41d1826e 0x73c0e845f39a3a 0x181635e899c83a3 0x247449f8cb51111) (w 0x283456a87910816 0x98c29382f50ee2 0xe441ca8bb5072e 0x2342df844b07f6)) (q (w 0x143c354845f0116 0x14ec0f08abf09ce 0x1ba42bf81370a72 0x37b45c080090dda) (w 0x87c2ec81e30dc2 0xef43c18b2287f7 0x183657789948c13 0x7460e881cf07f5)))) (q (q (q (w 0x7441fdc13703b5 0xaac53a41d1839e 0x15c4306460f890e 0x2a7c56a85f70c23) (w 0x74410983fa8c43 0x393c34541cf839e 0x1ef4141875883a3 0x28241b682cb0bf2)) (q (w 0x101c380850509da 0xd4018853a8bf3 0x27cc53389948c47 0x102466e87910556) (w 0x251c09f894e8c4b 0x189e4a48889127e 0xf6c4488ccb1131 0x1d3c5418ad5077a))) (q (q (w 0x22fa314ceef0f0a 0x22cc45e8881027e 0x8f407185f88c93 0x2b841de86210776) (w 0x27cc3c88a9f1506 0x3bbc77286598e9e 0x6cc2df465b8c92 0x15c43c546798542)) (q (w 0x184234ccad50c42 0x1e243c187cb1046 0x139c2878679077a 0x1aa440983948c23) (w 0x237233cc5390a76 0x4e43df87ff11a6 0x3cc1ca46ad821e 0x1ab429c8e1f0d52))))))) (q (q (q (q (q (q (w 0x3ce64e86e90a42 0x1e6c4118cbb1155 0xf6c3e68a7d0042 0x22044618f071996) (w 0x1abe37488b3117a 0x1d3c54f8ae11655 0x265235ec9f30f22 0x3bbc01182ab038a)) (q (w 0x18cc5498234838b 0x2a7c0e280b701be 0x1d3c15087471506 0x4ac35787850c52) (w 0x1b843488679021e 0x19dc0f180f30dd2 0x275c469899c81bf 0x37c08781c5918a))) (q (q (w 0x1ba41f88bb50cf2 0x78c2ec86e11bda 0x14e206fc57f039e 0x19643c2810f0c22) (w 0x1484570865b0116 0x1bb437086910afe 0x184637486491dde 0x1b8430880210c4d)) (q (w 0x15fc0f180f30dd2 0x8c3548da88c23 0x43c76985390a76 0x121c3e68b970eae) (w 0x275c4ce86050bee 0x2406f8611118a 0x73c374857f01e6 0x37e0f186e11bda)))) (q (q (q (w 0x1bb44548f350cf1 0x78c37486e1176a 0x3ce376892b0bb2 0x3cc2b280211239) (w 0x1f3453e87571046 0x24bc44381631766 0x15fc06f88a9124a 0x1b840e786ed0dd2)) (q (w 0x84456c8bac81bf 0x1bb437486e11c6a 0x20ca079c4df097a 0x8a108c1f303d2) (w 0x12e4045809b171e 0x196415087b50c4e 0x3bbc3c286290ea6 0x21b20e2c1c50c92))) (q (q (w 0x79459e8877027e 0x58c1ec413f8c92 0xf664548925110e 0x282449f8dc3128d) (w 0x1ed43c883070666 0x27cc150827305fe 0x1e1431480230ea6 0x12f41ec86af01e6)) (q (w 0x2162079c6e90dda 0x3cc4628605185a 0xf6437084df0316 0x3ce37486ed097a) (w 0x4fc44881871131 0x7145dc86491dde 0xf6409580f309ca 0x14d429c8451021e))))) (q (q (q (q (w 0x379c25e850f17d6 0x37b406f85e516f2 0x1b84348857f0a42 0x37e0e786ed0dd2) (w 0x22fc41a84191155 0x234c4da40f3917a 0x5c42b841c59322 0x8a4627885887b3)) (q (w 0x16c25b461183c6 0x18442f284bd1bf2 0x5c42b987c90f6a 0x275c4ce89dd090e) (w 0xf6202dc9c5118a 0xa3c308c9ff0f8e 0x14d408784e71d92 0x337c2388d3d0c5e))) (q (q (w 0x78c2ec83f1176a 0x35ec66544718afe 0x21340b884870126 0x137c4c888b9136a) (w 0x1792314c4bd028a 0x16ac2bf862908e2 0x213420c894288e3 0x18a66708599136a)) (q (w 0x27544e883d50cad 0x1e4447589b3128e 0x27cc2128487153e 0x27fc3088b970e9e) (w 0x20fc1ea8b508c23 0x208c614885110a6 0xf643e68a7d0eae 0x1844087853909ce)))) (q (q (q (w 0x106449f461182e2 0x18444ca8847132e 0x3cc31484610c23 0x78c2ec822b0452) (w 0x11c42d785ab0afe 0x1b8437481cf01be 0x22ac102885c8bb3 0x20d4010812b01e6)) (q (w 0x22e466f8df91496 0x1712079c5ab0dd2 0x1f343ab81cd0126 0x18545dd817107b2) (w 0x8427386a50c22 0x292c29a810f0256 0x1394230847708da 0xf5482a41cd8dd2))) (q (q (w 0x84665894314fa 0x26444da89b902e2 0x179407981cd1bf2 0x16bc2d5857f0bb2) (w 0x1ba40e780df08e2 0x15fc238805b0dc2 0x16ac0e786e90dc2 0x1cac870405b81be)) (q (w 0x1ec2079c92b19be 0x20f419180930996 0x7361158229123a 0x14d4352861521c1) (w 0x7342f2847708da 0x337c24380f31262 0x22a4492892f126e 0x73c06f805b1256)))))) (q (q (q (q (q (w 0x16e37686e90dc2 0x21dc06fc3d519a1 0x3ce4d2894713aa 0x33120e6c1370cf1) (w 0x26944a388510992 0xfc40e68bb4839f 0x430a0e6c6e10dd2 0x83c0e684619b5a)) (q (w 0x11b6370805b0b76 0x2b3c53e8bf30975 0x1aec1a183f288e3 0x14e409785f287e7) (w 0x16dc6d6850f14a2 0x11b42b681cd094e 0x736370805b0b76 0x2b3c53e8c7b1b85))) (q (q (w 0x128c544446d890e 0x19e223bca510ada 0xfc45da85ab8256 0x73411c86e10dd2) (w 0x16c230802100b6 0x37c42e42398dc2 0x171645a88ab1186 0x26344cd8279127d)) (q (w 0x19e408785c511a6 0x16ac3f386e901e6 0xfc45da81cd0afe 0x1ba4370805b08c2) (w 0x41841558f168bb3 0xcfc1838e331dba 0x21bc78a88b48be7 0x194c77e4611a132)))) (q (q (q (w 0xcfc3088f571c66 0x184404c85f28c23 0x1a2c19980231aba 0x8e42ec86bb0ce6) (w 0x16c23081cd0b76 0x1d5204cc6e90dc2 0x21642438093201e 0x26b446289d7133a)) (q (w 0x1ba4370857f0132 0x251a04cc1cd00b6 0x24fa11cc9a503ee 0x5c40c3433383ee) (w 0x16ac2bf85c4830f 0x1ba437083f1176a 0x24fc06f886c8bb3 0x234c06fc98d1336))) (q (q (w 0x1ba433c80f3021e 0xfc45da857f0b56 0x7342ec86e90dc2 0x7bc43745f380b6) (w 0x17642f980e51282 0x1b841f88bb50b56 0x17660e6805b0dd2 0x3cc2e2818701bd)) (q (w 0x14d429c84510256 0x12f425385b70a1e 0x1ba4370857f0bb2 0x66a06fc1cd00b6) (w 0x323441384a70a36 0x5c0068ea10026 0x19cc6c5829b07e6 0x1eac1138e5d16ee))))) (q (q (q (q (w 0x1ba437083431a0a 0x16dc19a88a481e7 0x173c2878023097a 0x1d5c3e8853914ce) (w 0x2e5c3e68a7d021e 0x253c24381f71832 0x26b446289d7133a 0x73404c80f301be)) (q (w 0x16c2dd86e90afe 0x358466740998dc2 0x37e4a089a71092 0x2fb40e6c46d1821) (w 0xc8c0e7422781be 0x89c4a389d110a2 0x24fc5f68cce839f 0x26344ca8847132e))) (q (q (w 0x11b43e841cf839e 0x23843ff84c717a2 0x29442b688dd0fbe 0x13aa0e7c1cf041e) (w 0x269442483d51ac2 0x214a113c941134e 0xd0e1ea820b16a2 0x2d540be876113d5)) (q (w 0x208c1a1894911a2 0x24fa1a1c1e31002 0xd0a1f9c8470416 0xd0e0f1856d08da) (w 0x251c275c20b10a1 0x89c5f683f30686 0xfce23690548687 0x23843ff84c707aa)))) (q (q (q (w 0x294446e87df11a2 0x73c0f1856d0686 0x16ec374857f0946 0x73e02d86e10132) (w 0xf5460c8a8716a1 0x26344d28eeb116a 0x7f21a1c941134e 0x30641ea810f0f96)) (q (w 0x5c42e2c8d30a37 0x73426388bf1292 0xf5445345d9890e 0x265c49f8bd10c9e) (w 0x317431045d98bb2 0x2f4460487d3021e 0x27440b883d5098e 0x176445e8995128e))) (q (q (w 0x176637483430dc2 0x7dc45f84c707e5 0x181c31643f387aa 0xb2c142846507ae) (w 0x3214320847f16a2 0x28743e8882316aa 0x1f2453e81871606 0x233c60c84c70c9e)) (q (w 0x121c1f988ab1292 0xb2e19988b2850b 0xa1411cc2391179 0x73c1a185d90596) (w 0x16c04c86e90afe 0x216423b88c4839f 0x7340f1820b03ee 0x26744ee894f098e))))))))) (q (q (q (q (q (q (q (q (w 0x15fc0e789ad13ae 0x1b8402d85bb0dd2 0x81c43c40998132 0x29440ed8853024a) (w 0x73e0f187df02fa 0x208c33e858916a1 0x262142c64f1002 0x15b446640998042)) (q (w 0x732199c20f14a2 0xcca1ebc4c90416 0x1b7a199c6ed0946 0x7c3ea83a11036) (w 0x2cd42a685050b9a 0x1484665856f02d6 0x12fc24389290d22 0x12f45da861f0986))) (q (q (w 0xccc45481f7039a 0x24bc2dd83d7107a 0x15fc02d8927124a 0x218c37486e11256) (w 0x173200fc6ed0132 0x7c53e87d120e6 0x22a40fb88cd00a2 0xf5c41e82210666)) (q (w 0x249c49286e9125e 0x16ec04c86ed0afe 0x33f20b5c6e100b6 0x121c5fa84e720e6) (w 0x1bb4374857f125e 0x3274110816b07e7 0x20f419988a903ee 0x24bc48e85bb07ae)))) (q (q (q (w 0x16c49389250dd2 0x2642bf86ed0dc2 0x28e40a085cc82d7 0x1e6c3ab87d10816) (w 0xcd43e68a7d0046 0x218c14e801f060e 0x73425e892b176a 0x5ac19988a903ee)) (q (w 0xf5c41e807700a2 0x2494374892f123a 0x264376857f124e 0x2334370805b0b76) (w 0x2ed464e85ab07e6 0x22a40fb81cd097a 0x24741eb883d0666 0x249449585bb0afe))) (q (q (w 0x16c49386e9125e 0x7e37686e10132 0x19cc6ba833f0d15 0x78c16f86bb1eae) (w 0x20f423084c9039a 0x16ec2bf801f01e6 0x249c374892f124a 0x1bb4370809900b6)) (q (w 0x2d44200891c803f 0x2004411828516aa 0x131c0e6846d03c6 0x24bc49b801f1262) (w 0x16c04c8927124a 0x1bb437486e10afe 0x12dc5e08cca803f 0x16e2438acf14fa))))) (q (q (q (q (w 0x2665af853105d9 0x2ed45c98cdf0d02 0x156c2eb80f387e2 0x1bb437486e10baa) (w 0x83c4244141803e 0x114c6e18471098a 0x13b459a87bd000e 0x1c040ba81730a0a)) (q (w 0x29f454f8ccb0ade 0x28243c88793159e 0x129c1ea8b93060e 0x256446f8941092a) (w 0x16ec2db89ad133e 0x15fc29084870282 0x1b8400f85150d22 0x337c25680988283))) (q (q (w 0x17542ad85d716c6 0x5044c6899102d7 0x506370801f0dda 0x1b844d289b502d5) (w 0x7c0a086ed0dd2 0x8c19a883e8283 0x22244558d0d1852 0x5ae78383071412)) (q (w 0x5ac4508cc1129d 0x1f343cd87570e4a 0x5ae1838f071996 0x30a40118335108d) (w 0x3bbc1ea86bd0c4a 0xc1c459899d127e 0x8c19a885082e7 0xf5435e86251852)))) (q (q (q (w 0x5ac45e89d7128e 0x337c18381731e0e 0x17542ad83f11726 0x1e6c504416b8afe) (w 0x30645c987cd060e 0x250477588b5094e 0x16dc4d6898d134a 0x14542bf814102d6)) (q (w 0x50637086e9003e 0x4dc53e83ed03b5 0x1f820b5ca090f22 0x76c3b0812f026a) (w 0x7f20b9c15d02ce 0x5cc66587cb026e 0x5d60b583d50d3e 0x2d2c067829905d9))) (q (q (w 0x12bc0b5830702ea 0x5ae2bf85bf0c4e 0x1c0c0baca7b13f1 0x21cc32783a107aa) (w 0x337c2cc84131286 0x14542bf816b0b5e 0x175c2ad855d0baa 0x101c3e28cca82d7)) (q (w 0x337c57083a10c0a 0x27144a789e310fe 0x156c2ae857f02d6 0x22440ba8cc682d7) (w 0x21b466f864f0742 0x26744cb893f1336 0x15fc0b581759322 0x23a20b5c55b0aba)))))) (q (q (q (q (q (w 0x1d1c34c83bb1aae 0x1ad43c887930f06 0x2c644fc81670d6e 0x337c1ea83a11132) (w 0x26544a389d510ee 0x156c0b589b513ae 0x1a442bf85210aba 0x5ae374801f0dc2)) (q (w 0x1e6c4fc839705d9 0x83c1ea8b51105a 0x269406f8941134e 0x15fc0b585bb135a) (w 0x37e0a086e10dd2 0x189c3248f070b89 0x5c428d416b890e 0x337c45c81c51286))) (q (q (w 0x5ae243857f02d6 0x337c57083a11e85 0x253c4f1887f118a 0x15fc243816b138a) (w 0x2aea0b5c57f02ea 0x31c0d980bb005a 0x2144150810f060a 0x24c30487850046)) (q (w 0x66432c808b0136 0xf5432d83a1095e 0x21dc5b18cdf1dde 0x22f44eb894713aa) (w 0x156c2eb816b136a 0x15fc29085d50aba 0x1bb437486e10d22 0xd0c4d6402d803e)))) (q (q (q (w 0x50406f802d0177 0xb637486e10afe 0x3ca06fc1fb1131 0x1ba437085d50ab6) (w 0x3ce0f1801f0dda 0xe5c194824b0045 0x3ff417686031dfa 0x2684348856916be)) (q (w 0x1ba44d288df12b2 0x250437089ad07aa 0x2ed45c98297060e 0x268422184a7095a) (w 0x1ba437080f30b6e 0x7c01681e30a2a 0x193c18b87f081e7 0x77444d80230116))) (q (q (w 0x5060ae816702e6 0x8c5a88a3b0999 0x29f41558823026e 0x121c0a08ccb1502) (w 0x22420a0c3d503c6 0x5040b5c86d03f6 0x9641d982ec8283 0x15fc0a08cdf04be)) (q (w 0x5062ad855d03c6 0x21fc66f81fb1141 0x156c2ae8141138a 0x189c4a18cde8283) (w 0x21dc66f80de82e7 0x156c0b98141136a 0x3cdc01140df8aba 0x332c5a3815d0283))))) (q (q (q (q (w 0x2d444118a7d160e 0x269c11383d50c9e 0x26b44c689a51282 0x1b842bf80f301be) (w 0x7c01681e30dd2 0x22cc0f4889081bf 0x5d657085c701e7 0x222443281e51155)) (q (w 0x5d615581748367 0x5d445e81e91131 0x62c19a80230366 0x156c1f88b9319be) (w 0x5d62bf85d50aba 0x2a0419a82ab0045 0x129c1ea81711726 0x250477588b50fce))) (q (q (w 0x16dc4d6898d134a 0x5d628a857f02ea 0x19240c5c1ef10b5 0x21ca09fcbb9027e) (w 0x4fc66f88b903de 0x2ec2ae855b02e6 0x15fc01680df02ea 0xb600f86e90dc2)) (q (w 0x121c0b383db1501 0xb6010802c8177 0x37e0ae8f930ad1 0x24fc4a3813f9996) (w 0x1f443cd8a7d1412 0x14fc2bf85cd0fba 0x170c2db84430b76 0x332c49f41738a2a)))) (q (q (q (w 0x2cdc3b883d515aa 0x352c4284175946a 0x5d44a387ff0416 0x5f40bd81a30046) (w 0x77c0ed808b02ba 0x21da0bac1e3024a 0x15a20e2c9470412 0x16ec2bf817302ea)) (q (w 0x14542e185b70886 0x16d41cf89e282e7 0x102c2fb83b70c82 0xf3c3cd8a7d160e) (w 0x2a543ee87d107a2 0x23ec4eb853f0b9a 0x49458d8a88839b 0x216443f8a511a96))) (q (q (w 0x7340f1820b0412 0x275c4ce894f090e 0x19dc5c9830702e6 0x12542dd86e90afe) (w 0x14542e185b7094e 0x5ce370802d003e 0x2f6c4a484c704cd 0x141432a85de83bb)) (q (w 0x1c0c14188ef136e 0xdb44fc8b511efa 0x193c47a41e587aa 0x7740f2894916a2) (w 0x1e6c66584870ade 0x1f445838a7d0fba 0x7762e687d3153e 0x79649f83d50c19))))))) (q (q (q (q (q (q (w 0x1f4453e85c3027d 0x32a09fc53f0b9a 0x8c42880a5041e 0x2f6c18b8323060e) (w 0x79409f894713a2 0x14fc2e687d3153e 0x25246a5869e827f 0x5ec5d381cf0346)) (q (w 0x5d40ef81db0116 0x1f420bac1e3024a 0x141c26385cb00b6 0x5d60f1848702ea) (w 0x7920e7cc711055 0x1ffa0f2c997104a 0x29446a581251636 0x82c104885110ee))) (q (q (w 0x78c0f28175128e 0x28fa09fc53f027e 0x22c3e8805b0356 0x121c2638ba70b96) (w 0x4fc4eb899d13ba 0x14fc374857f02e6 0x12bc25384430b76 0x7c28a85c30b6e)) (q (w 0x22aa02dc6e1005a 0x282449f89471f2e 0x1f743e8879b14fa 0x3ff4168413f8b9a) (w 0x4fc3f380e50676 0xc1c14b85c30dd2 0x7dc0e6413f8a7e 0x26744a788c5090e)))) (q (q (q (w 0x2e4c183813f13ae 0x1ba42bf8677176a 0x16dc25384950896 0xb400f85150b86) (w 0x22aa09fc05b0dc2 0x121c0ee8c190552 0x5ce2e687d114fa 0xf541de80dd0bf1)) (q (w 0x251c0b889ff07b2 0x2a7c0b988bd11d6 0x1e6c3ab872514fa 0x17343ee87d10fa6) (w 0x131c0e78b5082e7 0x5d61ea81f7117e 0x22ac0d5c4c717cd 0x8e424381751292))) (q (q (w 0x5ce2e181e502e6 0x277446284870355 0x4fc0b989d7133a 0x1a442bf852100b6) (w 0x7c29f86e90dc2 0x262016c021005a 0x337c2eb89ef0dc2 0x24ac5b184ad0ab6)) (q (w 0x2fbc416405b8dda 0x221c1d0805b0aca 0x337c49a88630b92 0x1ba42bf855d0ab6) (w 0x1bb437089371256 0x29f406f857280b7 0x14fc2bf85cd0fa2 0x16c49384870a2a))))) (q (q (q (q (w 0x26637686e9125e 0x2bf46a5817b1199 0x82c092883d03b6 0x26448e81e30462) (w 0x16ec2db89270886 0x249400f851500b6 0x1bb4370802d123a 0x2fdc3e2840a80b7)) (q (w 0x218c2e488870742 0x24ac2ae8cdf126a 0x4ac40983928133 0x37e23d85691836) (w 0x139c3cd840b072e 0x7dc2e68cfd0fba 0x11ec1838099124e 0x14fc2bf8bb51726))) (q (q (w 0x7c49589ef0a2a 0x1ba44978925090e 0x22a43708937123a 0x266376805b005a) (w 0x24bc4438e990ac9 0x1044180413f926e 0x8c04587d1060e 0x1f645d38bd104ce)) (q (w 0x3a6c49381f7098e 0x264498864f027e 0x15fc48e805b1152 0x24dc495801f0a7e) (w 0x24bc49284870dc2 0x84376802d0dd2 0xb60f7893a803f 0x4dc01088af0d5a)))) (q (q (q (w 0x15744348019002a 0xf0c56189210b6e 0x1bb400f8441087e 0x7e2bf86e10dd2) (w 0x2ea02dca1513a9 0xf547dd40998556 0x13ac4d2413f8556 0x5d654d85ce82e7)) (q (w 0x21220d5c4c9012a 0x7361df886f040a 0x73e4ea8b3f0915 0x392c42c831503a9) (w 0xb2c4c641d5876a 0x7961cb89f883bb 0x8a113c4c91ee5 0x2a1c66542678136))) (q (q (w 0x37bc45f428596a2 0xb463118c14853b 0x27020c5c1e90315 0x1344d342dfa1c6) (w 0xc067318a4c809b 0x265a199c64f168d 0x121c5d4433f898e 0xf4c361889e8687)) (q (w 0x8bc2f243bf95c6 0x116451543d789b6 0x7160e289a487db 0xfce0b383d31501) (w 0x22d2173c30d05cd 0xcac4a0889303d2 0x404c0fb9002861b 0x47c0a9432b9d92)))))) (q (q (q (q (q (w 0xed41df44018206 0x104609c883a877f 0x114e49f82031121 0x5be0e6816f1281) (w 0x2522230c2ab176d 0x16e4418446d944a 0x11c60fd81ff10be 0x1f841328b81093d)) (q (w 0x9960e0847110b6 0x11c642e81fb1101 0x4d40ef80a10839 0x11c2132cd2f04ca) (w 0x253a0c5c1b30316 0x3820d9c8a103d2 0x15bc6658057011e 0x1f445678a7d096e))) (q (q (w 0x15e24384c90b9e 0x2f72047c27519d1 0x38629c853b09ce 0x11c613b8139164d) (w 0x187223bca5110bd 0x26b213ac45b04ea 0x11342db404d809a 0x7cc614447b8896)) (q (w 0x22247b0894688ff 0x136c10e85e48917 0x24c1918aea893f 0x22040ff8834895b) (w 0x26ac0fb88c2895f 0x13ae24380e0899b 0x14e2108c211095d 0x3a6c60e449b8936)))) (q (q (q (w 0x4c412244af99be 0x230a282c3951ac6 0xd34592430b8616 0x9cc6938395072e) (w 0x14561498efa8a0f 0x24cc5728167166d 0x3d84443451b913a 0x3c32298c925125e)) (q (w 0x72a2b2c1c713fe 0xb54316456d8126 0x24ca2c4c67f0cfa 0xc41444417882e) (w 0x266437289e08b33 0x16d62c385950b57 0x27822dbc3e10e01 0x314425c45bb8dce))) (q (q (w 0x171615180228b7f 0x6da2bdc50f0af5 0x1b8c2f845c780ee 0x3dc03487da8bab) (w 0x12ba2ebc1df03b6 0x25bc4de84af8b3a 0x15342a887a88bb3 0x17de37389328be7)) (q (w 0x1b944cc45f993c2 0x16d62da889c8c0b 0x22744cc820f179d 0x77a303c5950b0a) (w 0x30ac30d4609825e 0x28c44fa89f88c1b 0xc1c7ce80228c23 0x10245488407072e))))) (q (q (q (q (w 0x186e2dd8ae48c2b 0x43c2b6462187c2 0x14140988d428c4b 0x25bc71282ff0fb6) (w 0xf1603483c48c53 0x9cc48b8fb905e9 0x3ee4306463384c6 0x2c0c7a5861f0c66)) (q (w 0x1e443cb8a0d159e 0x190642a83231d4e 0x191630b86450d0d 0x8c6cb8e7314ad) (w 0xa4c32289d90c82 0x844a580550536 0x190638a81370726 0x8642ae849b0bc1))) (q (q (w 0x8746268aca8937 0x98c1398633122e 0x4dc010894b00aa 0x367452646338e2a) (w 0x19041d94649843a 0xe54324839306e6 0x102c3c88a0d0c66 0x4dc24d887b0742)) (q (w 0x277c38a80211296 0x22740bd8dd88c67 0x7ec0ef81db10aa 0x21ec31981e3040a) (w 0x4dc010894b0936 0x18c46bf46338e2a 0xe543228b6b06e6 0x8c1398ed70936)))) (q (q (q (w 0x26f4191831513b2 0x4dc010894b00aa 0x276224dc3070e2a 0xc5c2ab88131b6e) (w 0x175c48b85390a7a 0x8744e48a3b0c92 0x26f4183849b10aa 0x4dc010894b12de)) (q (w 0x34bc572449b8e2a 0x190610e8a4d1cc6 0x2c6ce82730efd 0x2240ca82888c8b) (w 0x76c03486450fb6 0x4dc32f805503be 0x252c24d86330c82 0x16ea144c7150042))) (q (q (w 0x188444e464187c2 0x126c31982890426 0x2272144c0211296 0x126e010894b0c82) (w 0x2dac751827b04d1 0x1c641c983950ece 0xbd4179805d04c6 0x44c4f98a0d0392)) (q (w 0x2d0c3c8810f0222 0x7cc04883150816 0x30142b385f084f7 0xe545b58ea30526) (w 0x2baa2b3c2731a4e 0xaf41838adf0116 0x4e409887db1c4a 0x8c1398567021e)))))))) (q (q (q (q (q (w 0x26f443d83a104f6 0x180c4ef88f312da 0x844a581f300aa 0x9ee14488c10e2a) (w 0x3bec19484931bed 0x349c31483a7075a 0x1574535896f04e6 0x154095836b08ae)) (q (w 0x1bcc5f145678e2a 0xc54204879113e6 0x89424d8567122e 0x252c7f681f304f6) (w 0x126e14488c10042 0x5846148aa103f9 0x894095889d15ca 0x1c54010894b03e6))) (q (q (w 0x159e49982891182 0x1b8c310cb6b1f45 0x8c4f08f9d04e6 0x102c58589f9060e) (w 0x1544b789f30f22 0x24cc14488c103e6 0x844a5887b0742 0x2ac7a6463393be)) (q (w 0xdcc00580110766 0x9cc69383951212 0x191637789d28c83 0x26643c88a0d146a) (w 0x24418a8f1d1616 0x7cc02a8641122e 0xe8449982891182 0x277c010894b10f6)))) (q (q (q (w 0x18cc3128fed0c66 0x7cc24d85670c4b 0x2304010894b1fda 0x15ec29c449b8512) (w 0x159e095855d0bc2 0x3fb40f9827b0c49 0xa2446080211296 0x1544de849b0ace)) (q (w 0x8bc2b3427b8e2a 0x1c5402a89bd0937 0x3d144ec456784f6 0x26c5868307062e) (w 0x23040f7827b1026 0x844a583a10512 0x9cc48b826313be 0x1e0c05a457b80aa))) (q (q (w 0x2e7c00887911a6e 0x227406489e1015e 0x310425886670cc6 0xc1c18b89d90d16) (w 0xe8414488c103de 0x9dc4ef80211296 0x2d8c02a8273122e 0x9ec4b785571bf2)) (q (w 0x14ec2ad8a49137a 0x159c38a887b0af6 0x2bc04d8b0c815f 0xe8414488c103de) (w 0x844a5856710f6 0x9cc48b826313be 0xf2c57240af80aa 0x334064822900c6))))) (q (q (w 0x8a457240b5879a 0x1840348b4b0796 0x101c52483cd016a 0x27643c884dd09be) (w 0xc1c18b89f30542 0x26c58681cb1446 0x43c098838d0fb6 0x9dc1378917015e)) (w 0x9ec02a826304e6 0xe8414488c103de 0x844a5856710f6 0x57c9df0e2a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4036862325767564787853464871448045751810342926),(2,36271648864107700828045351),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,133605495619799),(16,193),(17,1425454),(22,878307482668359705),(27,12952805423),(30,1094460479747588189),(31,68917073721255861844885649),(35,65289410570967669760229511),(38,9298240005718076661856),(41,79172890648591),(42,1982694),(43,145656971797817563039802907948494673379345),(44,747805852612901954708832616486),(45,15705358442),(53,118210050850963),(57,131956831469665),(58,747786512751789650465547075598),(60,118207567044691),(61,111225787599529899735777297),(63,71334740861516989502693515),(66,126452830773345),(67,29319808829438023770046493),(68,73148535320199122744590422),(70,1094498417932353582),(71,1040428282691068039),(76,37782879880570133010571293),(87,133056007823474),(89,133603012108435),(91,132502896582795),(92,114910240563337),(93,37782879880570133010530333),(104,120411020517523),(105,309514329630138465305336471574),(106,73148498570861897797746822),(111,70428194111296502173941944),(112,65289927034732198289293326),(114,864778000075071521),(115,544757696257681158551681302668),(116,8117414157133615882380),(118,954879131560116373),(120,1089950282312065105),(121,8043492070646436339745),(124,1089987120783999126),(125,1884379),(126,11142315338119445266463),(127,12483190842),(128,873791246241448070),(132,8265123232005697019962),(134,534854175943384603354314457224),(138,139103254167648),(158,64986921005758319512567894),(159,37782879758955350080094225),(160,720663361889640494),(162,8892357587952331268290),(168,55617266144289887205113992),(171,13614161041142954975246),(173,1013416029702004872),(181,8043483061248158343201),(182,117660630597718),(183,1008911879848984609),(185,8634085111984552419361),(186,29319845686892974311612430),(187,864776900026572833),(193,7896048723000072126550),(195,32342160285472444234817567),(197,864778000343957537),(203,8966135552649733808306),(204,981886983952629915),(205,64080595611984007657504902),(209,58034896418080613427060769),(210,282282671486287045049010356255),(213,3579082722150455705617),(215,121508115734677),(217,9298023790048297885727),(218,73148535450823304087330973),(225,1031429878388105249),(226,8634085138375918829601),(230,1008889889078911009),(231,4746544413541805826861176191410202),(232,72846414644858892733243558),(234,5111746641950376894593562957013039),(238,8265123235304366096417),(242,11806749441829015871520),(245,981871590654828571),(254,129360597014754399646646298),(264,711654512695713825),(269,623994626103886146435678953666),(273,1013397337870090382),(275,3579082699059637731345),(278,1134993977180651535),(280,7084387477404552478753),(281,716158662750658705),(283,1103514964042612886),(284,8634085138376321482785),(287,1445717609303179296),(288,194621209362531),(289,873790146729820294),(290,873792345753075846),(291,873796743799586950),(292,124804368777350),(293,155186539809360769894013406616960666820642),(294,689133765377704022),(295,11585361481450796834863),(296,873793445264703622),(297,873797843311214726),(304,107214464712872),(306,4564074531561704300151951996756001),(307,11677196303),(308,1324114368224616454),(310,1085494517078286505),(314,1040455773166362759),(316,37783396411922745173434400),(317,133056007635058),(318,842260551761551505),(320,896308694488260742),(322,37783101309053563839152154),(324,133056007757938),(326,1053944579802652841),(327,15436824666),(328,8043645193034236928064),(334,8855491084563197567006),(335,70124486732194071539032209),(337,788217356233130129),(338,2170465435547780508135207559380998),(340,37783396411922195417620512),(344,10994736881380184383498),(348,16242311280),(349,8929061869933241573437),(353,1053937981860438154),(354,1053944578930204810),(355,1053944579064422538),(356,72541415948638605697663088),(357,8043645194133748531233),(358,16616688737389691836617105506075492358),(360,534855084408654759800486330503),(361,212523165492200682788326650029407069528578917757329434),(367,1884389),(369,19647258394225192691089440),(371,36574175444396339576037408),(373,36574175444400737622548512),(374,118209849327775),(384,968361891486474385),(389,623989486508630527713980334112),(390,1008911880251736097),(392,36574175444401287378362400),(393,1089973376754507945),(398,16308437082),(399,123616834470152191827386402),(400,96218408640561),(402,42041460236456695129922967692427534473),(405,1035951072483721249),(408,63475689917244338323857497),(409,109412398870107955571154991),(412,7708172398803540427430645098569757),(415,1080983763846643793),(417,13356005721448725102683),(420,986406526565703814),(423,15771566170),(424,1035948325248065670),(431,911220587444230069240163860512),(434,29231426707906249435325580566021436396928479019040),(435,8855401009271242760281),(437,1013428126947156118),(438,114859759342597481028821024),(440,8486367051903113371681),(442,32644945142686766466457614),(443,65289853522512868277403784),(444,104580717454782197068726298),(450,58034269170230913495998497),(451,3874280170224311721998),(452,34155991790795351010713614),(453,968370137823658123),(466,8486470643493857550470),(468,132502896591017),(469,11584848044703789326362),(479,1035913680564756539),(480,126454038732824),(481,14497276099),(482,69822624248195737183281295),(484,842269348727054478),(491,1013428676904296593),(492,12765561280206010277919),(497,2515266397298923014271456770277404),(498,7158201479148734595206),(499,968372336846856334),(500,36557664572243207490983329423959392396),(502,8412683683695116361863),(504,16175112400),(505,27808651491859996669722653),(509,118208238706842),(512,65289927079803932852248712),(518,1089998118584795305),(519,7932883666001871388806),(520,118761685852295),(521,8302012232500166361208),(522,16108011632),(523,133048558108730),(524,37783101309038718284464145),(525,4612194984013112664081),(526,702645114417717281),(533,128657491845258),(540,118761685827737),(541,2434171433598455653919885563068482),(553,8043645193034236903457),(554,15053002578592818323462),(558,117661167575174),(559,126457260597382),(560,32342381650910976496066607),(566,8855301932278463569979),(567,14020088512500382638140),(568,1094501717473976455),(569,15436283928),(571,48060594291948071934803992),(573,1135033015212941530),(574,8486484144393913065499),(575,1288065229636452369),(576,65289669010057027776749704),(578,968361891486376071),(581,4746559263381078040972071046209550),(583,73148498539327906729279638),(584,128656552321162),(585,131957033337000),(589,8523422706478341103761),(590,307042076882487431396084695084),(591,1013428676904345745),(592,119860794843274),(593,1094493471136538771),(596,76171182140358783877128334),(598,34154552733062029826506769),(599,599232802892935526924194168989),(614,1008893186003181601),(615,72544072590559982507868294),(617,1040449725516660871),(620,16979787800),(622,1085494517279621265),(625,32341164021669329054728209),(629,65289927034740444693749774),(630,12470512451469814947858),(637,995415378779332754),(638,1089990970819895442),(642,64986920942723869862838410),(643,571981194188769816107741872154),(644,15938423776683032313870),(648,7969961829224621981831),(649,114852565058373786924490781),(650,8929057396574412701810),(651,120407261962387),(652,15771828248),(653,40212919786951734956949775539509780494),(654,14564253847),(658,4612122915974116999197),(659,1080969473349263407),(662,10551929462364255281166),(664,4746623645332425715597820526059534),(667,44131105699797613446176793),(676,123155503587415),(682,13577366650333239451665),(688,72846193360509894789431449),(690,86445058993852977741291542),(691,133056007708786),(693,8855279415932480438384),(694,1288047087694561297),(699,133055739748507),(708,500915584819723041118006952914951292125218),(715,972895731106586825),(716,1089990971020664967),(719,9335079443522806939842),(720,8412710713539151020189),(721,1661864000654606384),(724,626471413208890032881357258924),(725,133049229394010),(729,9335079443521531822237),(730,1089956879381831773),(731,14020088509750529499165),(732,1013412731167056011),(733,133053457334386),(734,127005002678318),(735,12323397936960361390094),(738,716156463458951214),(739,66496823744058005491163275),(740,6862891440529069260833),(745,127008761061545),(746,16980525283),(747,73147797333347532121620594),(748,73148535495878545505493106),(751,2434178864865468816020628893401122),(757,118211795427475),(759,15705358563),(760,16242262243),(761,123314123386405014953541657),(763,139104462192698),(764,133049229393978),(770,139104462192730),(771,599211039165649095810855215197),(772,968361891486392462),(774,12323470003356264169486),(775,32342123342433154566053902),(776,309512515282083774287235506190),(778,96722588838692842268753952),(781,8928926761394664644669),(784,579413973687921528972961431704),(785,118761685377159),(787,623994323983066653078063677499),(788,599228268941275924474543259762),(789,62481017768964913116192491671568973864),(790,297137347494716228791800496162),(794,1080990919329964200),(802,133055604736106),(808,1360122824748253201),(814,1040455773099180175),(815,1982551),(822,1135039063399415980),(823,134702658117778),(824,133600864059416),(826,1135039063399211180),(833,8265105217604838694970),(841,4612203982417885093917),(847,1080959577744744497),(849,968361341193633816),(856,1135026960918650973),(860,864774697848676383),(870,1837534626316075094),(878,1020099166546597742856454406176),(899,720663362091008139),(900,1026919682631073959),(901,1288112509710237727),(903,14351864145614343323654),(905,14499438098204019736582),(906,1982678),(907,14315123789751604543522),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(913,1504242962169978911),(914,3547451),(915,37783101309053563839332412),(917,9298244509318174744777),(919,14499591230488700059682),(920,10293733599277256081474),(921,14462634676551925514246),(923,3318039),(924,2351385),(925,3449113),(926,3547417),(929,3318043),(931,3416349),(932,3514653),(933,13087531094),(934,3023135),(939,3547423),(942,309519165923789298674753200160),(943,1819520227806593110),(945,3186983),(948,3350823),(949,3187043),(950,3186987),(951,14631485530),(953,3481903),(955,3547439),(956,34458075442046894512341010),(961,3383611),(962,86446239585456102966550550),(966,66497856824778177679360139),(967,80273610948675),(973,3547457),(975,14508844018487257410519054),(977,1058448728514674830),(979,14942313105852063088706),(980,15052993570294320398402),(983,12885614656),(986,3481935),(987,16979525722),(989,3187027),(991,711649014735487006),(994,2842945),(997,3514715),(999,1035908187906162790),(1005,1089951383434608754),(1007,1080944184179867760),(1008,702641815480746012),(1011,1008911880251637793),(1012,68917073721255315042222240),(1014,8043618171438351753274),(1020,309519165923712734181814820878),(1021,80273610948728),(1023,1053922586415644778),(1025,4612208486017445355549),(1027,1040450275608092807),(1028,32342381650910976496189482),(1031,3383667),(1037,3449209),(1038,9298140900131283918875),(1039,11585118278274758623261),(1040,97866602373255),(1043,1026919683100868776),(1047,76171219020309195453202601),(1051,986376289995858059),(1052,1558304301049856026),(1061,8043618171433854951451),(1071,684627416971264024),(1080,1080990919329906734),(1089,11806208973589243494429),(1090,4169450593403546238990),(1123,127008023134343),(1126,837749804301860922),(1128,864771402066083904),(1129,32342160285460896812359702),(1130,551307616501095960417572125566296085610502),(1131,8117553800061904306330),(1132,14315123807345938333762),(1134,981864992377716826),(1136,1008886590141939808),(1138,16913186940),(1148,34156139261156903793066016),(1150,1135006073687965820),(1151,37783211944482009621430304),(1154,37783396411922745173442592),(1156,1089973375546343570),(1157,1089998115900219527),(1159,127008761258150),(1160,100953275899622720009322576),(1161,127008090284167),(1203,720663361889624199),(1214,9298212957725321977899),(1216,16242229462),(1220,16107069552),(1240,968376734893326470),(1252,87971601719431),(1253,16242229369),(1266,1094495120471548102),(1268,13429788191944845393964),(1269,864786795631353905),(1270,1504264404458881094),(1271,1026942225639678146),(1273,3383583),(1274,2629919),(1276,11806479192865622130720),(1277,1292568831210160160),(1279,10551947470165694996502),(1280,708167595791306944670606041110),(1281,1292568830941724704),(1282,8264979067335235330075),(1283,8265109735504090431638),(1284,11806479192865622065184),(1285,8412692696941886718105),(1286,3383599),(1287,12986944725439260139551),(1292,9298244509318174605513),(1293,8855477612254001168582),(1294,3481963),(1295,11806425149669892284448),(1296,8855419025868775497821),(1299,792347517355601883927392223264),(1303,1884374),(1304,10551947470165694996494),(1305,102815478497427),(1306,11142315338119512449038),(1308,1288055334098952214),(1309,1013406134097330321),(1311,118208171557006),(1312,12349259815),(1313,127558852329543),(1315,716158662683549838),(1317,118211527385238),(1318,968361891486384273),(1320,87421711687819),(1321,19647258443765338347929626),(1323,127558852821167),(1324,19647258394216945615552526),(1325,1085491218744606873),(1327,1013428124329910414),(1328,29319808829428677921341469),(1329,87971601793177),(1330,963850593868234838),(1331,10551947470166701637663),(1332,3514721),(1333,1040450275608019079),(1334,1445708812874547232),(1335,68917073748282960992985282),(1337,1085491219751575712),(1340,1292586425543950368),(1342,3383643),(1344,27808651491857247890653210),(1345,3416379),(1346,2580767),(1348,1134987379708313724),(1349,6862904954082770862138),(1351,9335079445721964413122),(1352,11806425149670160719904),(1354,29319845722916825407553568),(1355,19647258430254539801411598),(1356,127558852591791),(1358,127005539819670),(1359,3416445),(1361,4427475311459307946008),(1362,15034138720),(1363,1876182),(1364,14362820666),(1365,10603913246),(1366,14362591262),(1367,720663362091032723),(1368,842261101920067731),(1369,869282149525782664),(1370,2892079),(1371,7932901688646181142558),(1374,127005942481071),(1375,788217356300238987),(1376,842269348257251467),(1377,14430003350),(1378,16241918016),(1380,309519165923789306921090285597),(1381,19647258394225192422604814),(1382,76171219020333934464827560),(1383,3383631),(1384,2892111),(1386,3416411),(1387,2744607),(1389,12685058198),(1391,127005338452110),(1392,1134992872366907451),(1394,8929061886975671803965),(1395,72846193360509896198996128),(1396,15503745190),(1397,19647110820264355939139598),(1401,777502515631768517173306130479),(1402,1058442130840871051),(1403,972895731307430035),(1404,1080987620124303517),(1405,73148867537270222741454992),(1406,5866771764703841624203),(1409,3481969),(1410,1135030266030686301),(1411,3383659),(1413,11806208971939372072977),(1414,19647110820272602746191886),(1415,3023211),(1416,716158662750707862),(1417,968361341596418201),(1418,2974017),(1419,118761685803158),(1420,37783211921949166198521888),(1423,436899746356125713),(1427,133603213492374),(1430,11142315338119445266446),(1431,19647258394225192691040270),(1432,8265127720761850642528),(1433,8633913992245169733770),(1434,282280555275775397087943393298),(1435,32340979549718945017839630),(1436,8412728714190879137937),(1438,8855148809893817745441),(1439,1053944579064004651),(1440,3121467),(1441,2398328957001978265617),(1442,32644945066126123295170586),(1444,3416427),(1446,138553901154425),(1447,16913318012),(1448,14020088508102268911676),(1449,118210050703507),(1450,13577366650333239574576),(1451,87421308977238),(1452,7084252354570109820987),(1454,8412710711340798935190),(1455,8892393619499203035336),(1456,9039931536143424225474),(1457,8412728726839155589314),(1458,1013430876397363357),(1459,8043730777923791315082),(1460,11141300275),(1461,105565532823704),(1462,8412728729038447247554),(1463,7969754636150751019153),(1464,1771099121151472033814),(1465,1035925782508257414),(1468,123709555318944),(1469,123709823721632),(1470,1950091627960090650),(1471,127005942480942),(1472,1013397337668722827),(1473,2951812335760220307470),(1474,13577312604388260847663),(1475,1094495120471548054),(1476,783707158931955850),(1477,1013412731167121555),(1478,118211594494102),(1481,8892326058356624605360),(1484,1013430876196315281),(1485,127007620407462),(1486,1292566082363932698),(1487,11806479192865420607517),(1488,2730433392477196206094),(1489,73752592532275843088703636),(1492,13356005721448725102666),(1493,109412682498185),(1496,8301994203254759858316),(1502,29319698112917294823981078),(1503,29319698112917294823981070),(1511,986376289995956366),(1512,1585329197751697440),(1514,3579064711052293357600),(1515,11621863147636018077725),(1516,1657386792527921249),(1519,132506655146153),(1520,1585333595798052896),(1522,41875225666782005104206695762565955729),(1525,8486475169637500256450),(1526,131951059804241),(1530,118761685926023),(1531,12765709907790410276893),(1533,940939013525403965817992208413),(1535,1089990971021205705),(1536,97318121816214),(1537,9297870667660967288857),(1538,127008761127081),(1540,29319845686869884500394006),(1541,8560329705974331482306),(1542,14020088512500382269497),(1545,94904624852840169098043423),(1549,8265109735504090824902),(1550,8929264583050610270409),(1551,3579064711052024610830),(1553,1558330689396105298),(1555,1418702609883824188),(1558,2951794321361710825489),(1560,1292583126337929242),(1561,123617277192009961460531234),(1562,9298244509318174679241),(1563,4612172457219889520669),(1564,19647258430245742634549270),(1565,8117288055794293702795),(1567,72846193360509895997669536),(1568,123708816728209),(1569,8117414157133615824923),(1570,1441249191900184608),(1571,2951812335760220307473),(1572,981886983818403975),(1575,4169297444625050714129),(1577,309519165923618152542258733070),(1581,13577366650333239771216),(1583,34155991687204313848217632),(1584,12765709898993713274909),(1585,106115489833113),(1587,118211594076231),(1588,118211594018951),(1593,1884347),(1594,972895731106177177),(1595,11806461196059701379097),(1596,1932097572362125344),(1598,8929206035155875692742),(1599,1085494518957662409),(1603,12987070831177367224352),(1604,237499880882190),(1606,132506990485680),(1608,14508844000472858901004305),(1609,127008761372807),(1611,6368958896100940945220405467365416),(1613,15975290227836303171606),(1614,133605160050835),(1616,12987052816778589241376),(1617,1089990971155439762),(1618,34155991763778153507848224),(1620,87971601793171),(1622,2974031),(1623,8117553796212875042955),(1625,87971601784974),(1626,12765561280206010277917),(1627,1932106369059225632),(1628,73451099037217024275710150),(1630,648596970684858415),(1633,873792346357121158),(1634,309514329630138468605683433504),(1637,1558304301117038618),(1638,309517654212968340240143351840),(1639,309519165923712737481087778833),(1641,1445681871819456526),(1642,123615100291544634567647238),(1643,11806479192865420779552),(1644,11806479223652350337056),(1645,117269494144196338226946082),(1647,8412728729037172129949),(1650,122105197422654854925770786),(1653,72846045714490915384860847),(1655,37782510941170765541007377),(1656,1085463729074946190),(1657,1085463728604979342),(1658,1013397337870123150),(1659,1013412731167154318),(1660,1630361895557619754),(1661,1589821252104241226),(1665,869287647553724561),(1668,1855536378965327904),(1671,10551947455322220896270),(1676,13691871370),(1679,8633913992245169840270),(1680,1035946125889290383),(1681,1035946125889290374),(1683,127005942472854),(1684,7158124910807975280774),(1685,1008926719497068587),(1686,11806208973588706598929),(1687,968376734960574611),(1688,48060409819999336426815512),(1691,968382784086392978),(1700,96718677547955175890878481),(1701,87421443252359),(1704,10066747431),(1705,8302030247994227081244),(1709,131956832125040),(1710,86871082655759),(1711,1657386792259026961),(1712,1008885488952279121),(1713,118209446797447),(1714,842261101920100502),(1717,1504264404458881038),(1718,864777994169081871),(1723,788217906391597191),(1724,788217906391621767),(1726,1085463728873529489),(1728,810742502202261534),(1729,37783101309053013345042446),(1731,864790096045736000),(1732,7084337941660231131200),(1734,842260551761551502),(1735,72844938756707060769087634),(1736,1040455773099180166),(1737,1094503917571063974),(1738,1094503917638443174),(1740,76473561164692741804105885),(1742,91270203826323),(1743,6862977020473640075402),(1744,52594139911488624389079174),(1746,1013397337601654926),(1749,1585329197751664672),(1750,123159598211216),(1753,981868288160776281),(1757,101716973633686),(1761,1504261105521393734),(1762,1504261105521393678),(1763,968361891486474387),(1764,8301958174457740894356),(1765,8966153565944704819334),(1766,788217355763310608),(1768,968370137823658119),(1769,968361340858089606),(1770,9298167906338033598497),(1771,1585320401054203921),(1772,968361340858146959),(1774,968383331963191431),(1781,851283146326794409),(1786,1040455770549117063),(1788,8412728724089973784721),(1790,8892141388779454971934),(1792,65289410570967669760229521),(1794,72846193360509896266252482),(1795,8892357580805304238225),(1796,131957033476281),(1797,9298140884736309698590),(1798,321263112565330333312722423503567937839244),(1801,123159664853081),(1802,5829855740962542395422),(1804,131955691233424),(1806,1135035757280059467),(1807,675620217716523094),(1810,96768768655499),(1814,941344690761965702),(1819,129203220398110),(1820,129203220455454),(1823,309514329630138468605683433501),(1824,8929061897423448850567),(1825,37783211921949165929889821),(1833,6494042135150621548688),(1834,601696894136758918143689146432),(1838,16175112368),(1839,12349202567),(1840,37783101309056312685330464),(1841,87971601817747),(1843,133601804148883),(1844,73449327879534231757643840),(1845,13356005721448725102634),(1848,7084252339176946802713),(1849,16242204843),(1850,1080990919329906854),(1852,101165808476307),(1853,720663362090942603),(1854,788217906391654539),(1857,7158124917955404873866),(1858,4624869764775942602002249773301894),(1865,9298023757610624966720),(1866,1058442681200779430),(1869,68917073748281861346967709),(1873,1026923531391565992),(1876,981870489063325789),(1877,1094495120471548039),(1878,1012654900665982928595003260938),(1882,16242204859),(1885,1040427732599791755),(1887,968360791436935192),(1889,118209849475219),(1890,127005942497455),(1891,8523422685585539956886),(1892,15436333086),(1896,10604142622),(1898,86869069873182),(1899,1040449723772035231),(1902,1053941280395296874),(1904,101167217819795),(1906,86446239585456102966550542),(1908,873799492578656390),(1909,1008926170479853643),(1911,981870484633411611),(1912,76472970819351583693226144),(1913,80273610948723),(1917,1089970077414260850),(1921,15033327712),(1923,711654509138894875),(1924,14630674522),(1931,225322920576877649162462814222),(1932,6936696433977169379421),(1936,122408351372412926619615298),(1937,529886699713699103678827380822),(1938,64683988425928083304095761),(1939,4427745561524495343667),(1940,123315045737123898500644930),(1941,837770697841623155),(1945,50180425894263872336332128754988285986),(1947,788217906391629969),(1948,12987070831177367158816),(1950,117570471193471488694116358),(1955,963817603619627039),(1956,96768164479022),(1957,1657386792259166225),(1961,7708172341677700124820318760296474),(1962,96768768655375),(1965,106390084321065885076029457),(1969,34154552751076428336021521),(1970,1445717609303212064),(1971,12765583798204147130397),(1972,11584825526706189361181),(1975,8412728728487013326993),(1982,14020088509750865256508),(1984,76473450488747293545136322),(1986,1139543212648169648),(1987,1085491220019667089),(1990,11142306355109513519118),(1991,8966176092743229816966),(1993,87421711761561),(1994,63145348290970494991996903881989120026),(1996,11585037196439035723823),(1997,96218610016398),(1998,1040438178899951791),(1999,16241590296),(2000,1876083),(2001,8633913992795529773222),(2003,32342123342427107184951310),(2005,13577348635934797013040),(2006,1585386373430124576),(2008,12685058214),(2009,1139543210835968173),(2010,8892357563211104788625),(2011,136128068075627420567365118791552516448262),(2012,1089950282311655439),(2013,2398346971401226027025),(2014,1080969470195408960),(2015,864770297587687439),(2017,12765709907790813421594),(2018,9298140877039728304144),(2019,8855419025868774957083),(2022,123314123386407213708361757),(2025,37782879876034095910985742),(2032,15704342615),(2033,792372904576340262918207832078),(2034,15571148995),(2035,1914091971288039472),(2037,9664618512),(2041,66498483964537087903039633),(2044,37783396411922195417628704),(2045,166029410197518),(2047,122108185952827929656680482),(2048,126458870571104),(2049,15436873824),(2052,539769061058762446553242501160),(2053,9298212975316300472413),(2057,15436611648),(2060,117660630065216),(2062,1026919682966642856),(2063,10551803340134145040398),(2067,1053944575439527979),(2077,8855491099955487432747),(2082,837756396002205711),(2089,237499880914958),(2094,711652310518341665),(2100,16107880560),(2105,837753100084912186),(2109,14362476560),(2111,7895891089862395871265),(2112,810742502202146832),(2115,1134992876058189917),(2130,14362574876),(2136,8855139800492855271457),(2140,32342160285446053338234894),(2148,1531991),(2149,1094477524929470599),(2160,15436562490),(2163,1008925627301560472),(2164,124808999395466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576518 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22742038b9f0c35 0xe363798932816b 0x7246878161082d 0x227405a879113e6) (w 0xe8414488c103de 0x12c64ef80211296 0x12c411485d915cd 0x1c5402a896f137a)) (q (w 0x15ee2b3887b04f6 0x15411485d90bc5 0x21ec258871504f6 0x16fc0e544b18ace) (w 0x8a2dfc9f3159e 0x16fc3c88a1f0c52 0x37e405e85570c46 0x15ec4ec84b1097a))) (q (q (w 0x9ec4b789bd0116 0xe8414488c103de 0x844a5856710f6 0x2f605789df0e2a) (w 0x102c50f83071e91 0x37e42ab85bf0f22 0x15ec25889d9097a 0x7bc13d896f137a)) (q (w 0x21ec1d082891182 0x1c54010894b0ace 0x12c605e80af13be 0x43a404483550a09) (w 0x3bec2f887a30582 0xc0c19a83271cea 0x26c0118f9b15be 0x25bc05780bd0962)))) (q (q (q (w 0x230438a865f00aa 0x1792044c27b0512 0x4c457b40af9726 0xdc18b894a817b) (w 0x2cd213dc0891352 0x462144c5010a46 0xbd40e4802501b2 0x125c39844b18396)) (q (w 0x26c25d84b10b7e 0x27cc5068acf08a2 0x102c09587910a76 0x277c2a986d910f6) (w 0x261c29f896d1376 0xdc4a581f70cbe 0xde04489a91182 0x1fa24bc09b0971))) (q (q (w 0x160c2e7407f8cd6 0x844a544b1897e 0x173453481fc8a03 0x4e409887da8a47) (w 0x15ee088871a8acf 0x2baa189c2930625 0x2304072887b0742 0x349c76b810f0256)) (q (w 0x14041fe80891352 0x2b7c04589df0e2a 0x15413982ff060e 0x23040728aea8bb3) (w 0x26a408781370256 0x186e28083fd0112 0x317c3cc86d518f1 0x215410584d10816))))) (q (q (q (q (w 0x3bec194832713b2 0x186c1ca829306e6 0x22c18385d9072e 0x2244d48adf05fe) (w 0x9cc4ef87150a02 0xb6428a44d180aa 0x6f42d989e08a2b 0x243c57283d50b67)) (q (w 0x17c41dc80eb01ea 0xb7416d89331212 0x25bc4de82b3056e 0xd3426882a10a02) (w 0xb6e02a8273072a 0x12f4263868913b1 0x17c42a986470ba2 0xeb4602829b10f6))) (q (q (w 0x1e0c53482db1df6 0x2244d487910f32 0xe541b9851513be 0x134402a82730726) (w 0x13447398c0485b7 0xee602a82730726 0x3ac07a890f0b65 0x242457285f113f2)) (q (w 0xacc15b82dd1266 0x101c1e683b91df6 0x14044b789bd05b6 0xe541b9839709a2) (w 0x3ae02a82730726 0x82c46080a510a9 0x145418180eb03ee 0x26a41c9839506e6)))) (q (q (q (w 0x15413985010112 0xcd442a40eb89a2 0xe8457586350126 0x39418985f1060e) (w 0xb0471288c110f6 0x159c09b812b057a 0x9cc26880eb021e 0x26a402a871513be)) (q (w 0x3ae28083fd0112 0x4ea15bc1370e29 0x21ea09dc0090022 0x7dc10488c10246) (w 0xb0628080891352 0xbc215bc2b71181 0x197c4c342db84fe 0x3ac04d891685bb))) (q (q (w 0x153421d4313856e 0x12642a985510773 0x10ee25b85d10b9e 0x33921dcc5530771) (w 0x31dc30d814306de 0x1404479875f0742 0x1d4439d80eb122e 0x130c25f83b90f22)) (q (w 0x1ed44f987d10876 0xadc08781cb0ea6 0x21ec30182c10626 0x26a416e85210256) (w 0x12664dd896d0112 0x3c84268c5810b55 0xee42e684990f4e 0x180c21d84c3097e)))))) (q (q (q (q (q (w 0x2244d4896d1376 0xb74095887b0a42 0x27cc3e887530f6a 0xb0408783130396) (w 0xb3215bc055056e 0x36402e802504fe 0x72c0e482f505e6 0xb061b487570eee)) (q (w 0x26ec20584090136 0x245c28088f312da 0x17443ee879b01d6 0x102166c0891352) (w 0x101c1b7814708ce 0x336c39a81190732 0x17c38780070e52 0x72406c852d004e))) (q (q (w 0x26c51c8497096e 0x2b3c1668315061e 0x1f443cd87570e7a 0x25b44dd85d10fba) (w 0x140404489a911e6 0x17e2020c0eb122e 0x51e28083cf07ba 0x182c2e68ad10975)) (q (w 0xbdc1f182691e52 0x1c6402e815f00be 0x3643bb809b1e7a 0x1d8c38e87571472) (w 0x3840a680de80bf 0x13f45f284870b02 0x1b9c34682211332 0xf2c1ac80b50de6)))) (q (q (q (w 0xa841db82b11266 0x944c3887b05ee 0x17c00081170226 0x336c3d3876d09fe) (w 0x101c1e6814719ca 0xadc479896d1376 0x130c04d80f1097a 0x2244d48041097e)) (q (w 0x1404184830f060e 0x1d5c51c877702ba 0x241202fc0eb122e 0x13747c040b59e52) (w 0x272c05a89e10d16 0x25b44dd896f137a 0x37e28080891352 0x37c1d1811311a9))) (q (q (w 0x1cbc3d3878109fe 0x25b44dd8ce50e3a 0xc3c18382b711e6 0x36407589170612) (w 0x37e28083ff072e 0x17c06f839b13bd 0x14043bb87571472 0x245c04d80f1097a)) (q (w 0x10425f84c301d6 0x3ffa02fc0891352 0x18c427f8efb0f4e 0x1a343348667089e) (w 0x278406fc68b09ba 0x173402a89df06ca 0x25bc4de805f0fba 0x1404479896d1376))))) (q (q (q (q (w 0x3c425e80eb122e 0x26a402084bf0986 0x37a02fc3070112 0x25b44dd896f137a) (w 0x3ac48b850111e6 0x1adc31540df860e 0x3c8438e87eb0736 0x180c06f89e11e52)) (q (w 0x25b44dd805513be 0x19dc04489a911e6 0x3ac48b8309061e 0x29a408bc5cd0a02) (w 0x17c3ca87991036 0x12fc26180f1097a 0x17e04489a90082 0x27cc40d87d1022d))) (q (q (w 0x12f402f81c90ea2 0x3ac48b809b01e2 0x26a402084bf0986 0x1604302405f8112) (w 0x2244d4871d0f52 0x1404205840906d2 0x45e4dd896d11e6 0x51e280839f13bd)) (q (w 0x51c08b83d10bed 0x45e280840b0812 0x1ea47e6858102f1 0x174003871b0e82) (w 0xbcc51a80d9004a 0x283451c81c905ea 0x274c08b879113e6 0x23cc4b689bb0cc2)))) (q (q (q (w 0x245c04d80891352 0x17438d400781d6 0xbd417980d9004a 0x27cc5068a390392) (w 0x28241c6405d8136 0x16144cc805d0f22 0x26ec00389e11e52 0x245c28088f312da)) (q (w 0x10425f84c301d6 0x1e02f80891352 0x26a42c28a09082d 0x19ba08bc5010112) (w 0x1a2c1c88fb506aa 0x27820a3c70d0dce 0xe5c1e68147022e 0x14044de840b0812))) (q (q (w 0x134208bc57f056e 0x1e4402e87a91e52 0x25b44dd8007022e 0x245c07884bd11e6) (w 0x10425f84c301d6 0x1e02f80891352 0x1f743cd82c10815 0x17c00385cd152a)) (q (w 0x23cc4b689bb0136 0x245c28080891352 0xda003c8c101d6 0x26a44ef854f0a96) (w 0xde07589170112 0x13bc4cc858509d5 0x19ac332844f13a6 0x2244d4896f137a))))))) (q (q (q (q (q (q (w 0x2d2020c2b70a72 0xe9c38e8ec70576 0x26ec4de8efb06c2 0x2244d488f312da) (w 0x1a2a02fc2b70a02 0x245c460809b0082 0xdc183853b08ae 0x15429f82b701d6)) (q (w 0x106003865f130e 0x9bc31883ad053d 0x13bc0d28998816b 0x3b1c4e9844f1266) (w 0xe9c7c2868b0cce 0x26f402f8efb13c2 0xc3c30188c112de 0x115c29c854f0612))) (q (q (w 0x261c29f82b70a76 0x154c43d80b50cbe 0x215404489a913be 0x14040758917062a) (w 0x1540038037060e 0x1047d989e080bf 0x1c01b830700be 0x36642da85ce806f)) (q (w 0x32342df82370fa2 0xadc04489a912de 0x1c32f89870a7e 0x230407589170136) (w 0x19a412d8037097a 0x102416087b88083 0x11443c884970816 0x25b44dd853b0b7e)))) (q (q (q (w 0x14fc15b850111e6 0x245c04d865f130e 0x266202fc8c101d6 0x16fc27787d11e72) (w 0xadc04489a90a72 0x230407589170136 0x381c32f89870a7e 0x12f402f831510aa)) (q (w 0x14040758917000e 0x45e4de896f006e 0x266467284b10f4d 0x3bec27787d106c2) (w 0x21ec05a85390b7e 0x1044ef85530a9e 0x25b44dd811713c2 0xadc04489a911e6))) (q (q (w 0x26c32f89870a7e 0x381c27f83071182 0x12f402f831510aa 0x14040758917000e) (w 0x1544de896f006e 0x22742ca8e42800f 0x1b64368887b041a 0x14e42eb89df0aa6)) (q (w 0x2244d48715100e 0x14fc00382b70a02 0x1b9c247403780aa 0x3ac4c0853b0a72) (w 0xc5428d4041856e 0x85410688551f72 0x26644ef855310f6 0x1b942eb89d30dce))))) (q (q (q (q (w 0x1c5440385390dc6 0x14fc01b89e10082 0x245c28080891352 0xde00382b701d6) (w 0x2f5444e820f01e1 0x26644998487010e 0x114427389d30dce 0x14e437186e50bae)) (q (w 0x2244d488070a76 0x1c0208037056e 0x15c44cc40418e2a 0x3ee40ae83490c0e) (w 0x29f425c89110116 0x26a42e887d1159e 0xdc07589170112 0x1144403804113c2))) (q (q (w 0x1c29d853909ce 0x149202fc715056e 0x83c43d889d0742 0x175c02f80f1042a) (w 0x1c544ef88070a72 0xadc28080891352 0x1044f08037000e 0x2c1d2404180aa)) (q (w 0xc54125864480bf 0x83c43d88550742 0xd2444e81db1626 0xaa448289990b2a) (w 0x26a4479896d07aa 0x3ac48b85010112 0x1544858603056e 0x21e49989df000e)))) (q (q (q (w 0x83c0788fb91f4d 0x26a4530889d036a 0x245c15585010112 0x37a05ac93301d6) (w 0x2f5425e84c3097e 0x26a429e8451090e 0xc5442a82b70112 0x274c3728999016a)) (q (w 0x15404389e10dc6 0x3ac48b8007006e 0x8542b440df8a02 0x215406f850d0bae) (w 0x266463f80b5062a 0x1b8c37285f113a6 0x224485808713c2 0xadc07589170a02))) (q (q (w 0x1c02a8041006e 0x5fc10781da806f 0x165448289de8083 0x140404489a907c2) (w 0x26642c28056810f 0x215437886f313a6 0x2784043889d0082 0x25b401b83b50dce)) (q (w 0xadc04489a911e6 0x1e38a80070382 0xde1558a0913d1 0xed402c864f0b75) (w 0x2904075891704f6 0x1db43fe80371266 0x162438b871d086e 0xda414382d51e66)))))) (q (q (q (q (q (w 0x102c204867d072e 0x1f5c3cd87771606 0x26ec65285d10fba 0x140404489a911e6) (w 0x1c4ec827b056e 0x18b201bc0eb122e 0xb6c7994057850e 0x26a4263803680b3)) (q (w 0x180c00389d90112 0x140404489a905d6 0x3ac48b800713b2 0x22418889a8806f) (w 0x276407589170a02 0x1e4ef8037000e 0x1e6c20582c10811 0x1e6c3bb8fe2806f))) (q (q (w 0x1e0038054810f 0x3e4c0bd8d4b0fb5 0x21ec44e885515fa 0x824101820b1182) (w 0x140415b800703ee 0x33c2003c0891352 0x6bc0a94089814e 0x52c06740b58bc2)) (q (w 0x3ae04180df836e 0x76a078c4c7183d 0x84c6b24117842e 0x5362c2856e828f) (w 0x21920afc82116e5 0x13240ba41af83da 0x6d6139861c82eb 0x8a10bc3c903c1)))) (q (q (q (w 0x34742423785ea 0x8a42f0426f8026 0x127c778427b8b62 0x15fc6654287843a) (w 0x16c410985e0853f 0xade1e189528563 0xaee0b88c311461 0x1ed42ee84bd096d)) (q (w 0x72485c87530afe 0x159449242c1890e 0x14ac0e342cd8f0a 0x260c6c1898a85ab) (w 0x299216dc6f10dce 0xb766a58a5104fa 0x2992175cf471161 0x22c45c58d4b0b72))) (q (q (w 0xb74458431192f6 0x25ec10481f710d6 0x7a4188886a85bb 0x24f40b681fb0406) (w 0x2d5c02043118042 0x223c010816d1702 0x8449e82eb0622 0x1040bf82ea8083)) (q (w 0x223c010893d02da 0xc4444782dd0622 0x106010816d127a 0x22c40f18a471e45) (w 0x2114100888f03ea 0xb76020897b20fe 0xb7453280691f25 0x223c0fa88b1155e))))) (q (q (q (q (w 0x25ec83f88450402 0x318a16ec1e30082 0x77c0148ab3035a 0x22c416e8121022e) (w 0x41fc0fa893d111e 0x78c4bd820b0402 0x5b20d6c041108a 0x76c014817f02b6)) (q (w 0x6b40f1812103be 0xb76010893c8403 0x211410088b103e6 0xa40ad42018082) (w 0x24f4458812103be 0x80444781ff03ce 0x6b4020884503c6 0x21ac10282dc8243))) (q (q (w 0x48602088450242 0x15820adce1901cd 0x30ea100ca5b19be 0x25e20a4cd530292) (w 0x5242f0859d05b6 0xc5410089850996 0x76c532808b120e 0x60c5588cf71e4a)) (q (w 0x7cc435888f1162 0x5b449e820503fe 0x21140d681210042 0x25fc4a981e30082) (w 0x16142438b1e8083 0x52608181b68243 0xd1a084c1090a61 0x334a0c1c25704b6)))) (q (q (q (w 0x6b618b8a1f0136 0x2a3c12bc56307ad 0xc8c03d425b9ede 0x806112820080f7) (w 0x24fa16dcb6d0bc1 0x150c3d442dd944e 0x1ce40a142eb8a82 0x13b406e80d7038e)) (q (w 0x50e2a385d081bb 0x24fa15cc6ed0571 0x162c44c40f381e6 0x3cc16e431193ae) (w 0x7a444f42dd924a 0xd1e3628313929a 0xd564cb81711261 0x2a921b2c6b91281))) (q (q (w 0xc5c178436f826e 0xe36363800685e3 0x38021cfc4e70ae9 0x2be427043a38442) (w 0xede8398daa874b 0x178a1dcc21316f5 0x9321e4c5b1044a 0x35ac4d64127824e)) (q (w 0xf5e1948826849b 0xd4e1a983a905fe 0xd921c4c4cb0711 0x39443788b503de) (w 0xd4e15e835281cb 0x22d21b2c367134d 0x2b5c39143679c16 0x70c4d043e39472)))))))) (q (q (q (q (q (q (q (w 0x2fb46b089a68387 0x78c06287e687ff 0x26b404c8892882f 0x2c14493898d134a) (w 0x10de10e8a4c8133 0x27cc0b182d518c1 0x1e4446182d594fa 0x142c2ef443b8d8a)) (q (w 0x16dc1b6830908cf 0x1d144118023034e 0x25cc0b182d51f3a 0x1b2446189bf11ee) (w 0xc1c1cb858b0d8a 0x2e7c1f084090506 0x1c0c16b8466891f 0x6a40d385b706da))) (q (q (w 0x58c16a87451046 0x123c47388bb135e 0xf845cf84090506 0x162c36286cb0d92) (w 0x6a6362843b129a 0x12e216ac6e90cbd 0x432449a42d78996 0x1a5c7be443b8d8a)) (q (w 0x2b5454f83bb07b2 0x28c40b8874f1506 0xe459343d98b0a 0xcc86544678076) (w 0x2a409981e0891f 0x24c42b4497832a 0x22ac0f3883e8933 0x104a0f3c2111112)))) (q (q (q (w 0x5ec11942118aae 0xd4600583508467 0x2ea044c2b50111 0x110c1f640bb8b16) (w 0xfb61f88b5e856b 0x86a1f8c3c317d5 0x7d4113421b8b36 0x9960f18264844f)) (q (w 0x9ba209cfe51815 0x884075426184c2 0x9be22283a481d7 0xad21c4c0950711) (w 0x7cc25642b5888e 0x17e098805e874b 0xa137c44904dd 0x27ec0e4400382e2))) (q (q (w 0x32222c091062a 0x2c421d7c3b1075e 0x8fc50f43b18302 0x127e1838f54847f) (w 0x33e2256c1671125 0x275225cc5750d36 0x278c44f899b17ee 0x137637089bc89a3)) (q (w 0x1dc42f18ad5053d 0xa7e3078a35097a 0x15d42b7815d1e31 0x13ae04a885289c3) (w 0x452276c6eb0719 0x151c5ea41158556 0x8c6118892689ff 0x24fc4a082910915))))) (q (q (q (q (w 0x78c0dc818a8917 0x66403181be8a03 0x69449b4063833e 0x66646289d7133a) (w 0x142e43183a11269 0x20fc42c8cc5108d 0x5c441c450d907a 0x3bbc5ce8ee48a2b)) (q (w 0x3b9442581c88a37 0xa2e1458c008a4b 0x14060f180630a01 0xaea295c069033d) (w 0x267449b89d7090e 0x44055452d918a 0x38744ce45318016 0x9364ee824d0a83))) (q (q (w 0x150e0f181bb0619 0x2e12266c4cd1299 0x311a2a3ca670e9a 0x22d44d388491ac2) (w 0x152e4c689a5090e 0x14364248bed0a19 0x153631e8cad096d 0xda2a7cc9b0fed)) (q (w 0x26c08981c91f6e 0x1f741ee87571472 0x41cc2c28c87120a 0x232c48f892910c6) (w 0x1f145fb4551924a 0xf8449b4563973e 0x6f22b2cae1110e 0x6e20dec0610a56)))) (q (q (q (w 0x3a4c49f406380c6 0xf5e19783d68373 0x159e11080830375 0x33322b4c20f1391) (w 0x8845d5458987aa 0x17722d5c0cb0192 0x23421f6c3ed0ab6 0x5b20c7c193031e)) (q (w 0xc5c011416d8042 0x25040ff88488b67 0x3ca20bbc1771126 0x16d62e685d10986) (w 0x16de42e83a11185 0xb4a2dcc1371d7d 0x1bb41c642d388d2 0x2c0c7d5840488d3))) (q (q (w 0x16ee41688290f36 0x16fe3818b410779 0x2d8c6fc84df04dd 0x2d82137cc410fd2) (w 0x9ee2d8827b16f6 0x3b44460801f1559 0x175e45c88af16da 0x17660ac837d02a5)) (q (w 0x177e0b18f07110d 0x16c444a888d151d 0x3bbc2ef89248bef 0x17e6364816c8bbf) (w 0x5b2302c6c512e5 0x1b425946078d96 0x186e0f98f628c17 0x189645f81e91135)))))) (q (q (q (q (q (w 0x19f22d1c5a30cf9 0x2d8c60e4629862e 0x173c16985cc8c57 0x1e443e88409080e) (w 0xf4c3a789f30e8e 0x215c12d89aa85a7 0x7ec0ff820310fa 0x7a0ffc9c112e6)) (q (w 0x82c42b462d8dd6 0x372c51746339356 0x2c6e5463d80aa 0x227c10788568c83) (w 0x192637680068c8b 0x2e7c54e813703cd 0x41ec36186d3109e 0xd3441f81a110ae))) (q (q (w 0x1c94411881f0e02 0x8c3e68a7d0f36 0x2ec0b382ab1996 0x8441f83e10b16) (w 0xd740778a9c8343 0x194e0f9844481df 0x195627885590a71 0x216c437820310c9)) (q (w 0x19660fd88928caf 0x2d9232dcc270779 0x46c661465f99be 0xa8c79b8d7d1af2) (w 0x1986360894c8547 0x361a331c6ed1589 0x95c5b64665874e 0x214c0f988be8ccf)))) (q (q (q (w 0x8040d746699292 0x6be4a1893b107e 0x20c4421884d0401 0x6be0d781ef03e6) (w 0x6e637586e10371 0x1dc08583810375 0x259c5e7410b8022 0x5c42ba43818302)) (q (w 0xc5404880368cd7 0xe5414d8ea28123 0x230a337c5fd0726 0x27fa339c87d03de) (w 0x390233bc9f913ea 0xe9c0a846798016 0x1a0618b8ca48cfb 0x250c343c1e91129))) (q (q (w 0x17942f0803f0bae 0x15740f381e304ae 0x22e201fc30d0316 0xc4a343c9430d0e) (w 0x19540038ed10d82 0x2b0c26d84d5089e 0x62c186812b03ce 0x1a189c0210d0e)) (q (w 0x15742f246898d82 0x62c18681e30626 0x7a43f0468d8042 0x95c16d469791a2) (w 0x1a66053802285b7 0x39d234dc12b1a4d 0x227a352c6170536 0x1bac00346ad8d82))))) (q (q (q (q (w 0x73e0e789348d5f 0x1a35bc6e9000d 0x1bb449a46b98dc2 0x1af637089ac8d77) (w 0x21221f8c59707e1 0x20ca2cbc3ff199e 0x21640d0c8470342 0xfac1f780168d7f)) (q (w 0xe410b890a87d7 0x9cc0da8d91006a 0x9240548b32842f 0x1b461098e6287df) (w 0x298a36dc21d1e6d 0xbec30646df8432 0x8a413742fb8116 0x4e45938b3284df))) (q (q (w 0x266a306c00904e2 0x1bac07186f98a2a 0xa9c1b182830ef2 0xef41dd8409080e) (w 0x27cc5418ad50f22 0x25344ef89bf0e9e 0x38e4ea80211186 0x1f2c27384f50df1)) (q (w 0x8c30681fd1a46 0x84461894d0136 0x71c087808b13aa 0x230c34880e30392) (w 0x5c418e40e380aa 0xf5437089e2854f 0x253446182a701c6 0x2042d440e38042)))) (q (q (q (w 0x31046fc827b1762 0x158213dc5b10bc6 0x178a153ca5b16da 0x88406f40af815e) (w 0xc76542901e81bf 0x17ca2b0c3731539 0x9cc519457b8af6 0x183604986108b53)) (q (w 0xf237cc59d0bc1 0x20343cd8b9f0da6 0xf8432786ff18b6 0x144c2bf85e103c6) (w 0x1bec367803c8df7 0xf8432785130dfe 0x16dc37584d0807b 0x28ba268c22f043a))) (q (q (w 0x17845b6801f157a 0x1bdc5cf839709a2 0x27044b98a7d09b6 0x21f40918a3a89a3) (w 0x7a40fd85e10bae 0x134626d84d103c6 0x17842eb84a31499 0x2e7c0f181e90082)) (q (w 0xc1c26886c50dae 0x18a45aa8c5b011a 0x208c414879b1606 0x18dc26d803d105a) (w 0x38c35d403d8c9e 0x1b5c4b98615145e 0x1e6c581840718b6 0x874289882d1052))))))) (q (q (q (q (q (q (w 0x17742f2857f03c6 0xf61f08637007a 0xbea046c0210cc5 0x24f217dcd5f0c3e) (w 0xa6c72a44a38f5e 0x8455e82ff1bea 0x1ba456244d184e6 0x7b42b644db8042)) (q (w 0x94408e8b6a8a27 0x2b1208ec021058a 0x3f4c44442c58042 0x18b44a7893f037a) (w 0x4ec0f686e10dd6 0x3ec41be83a710ca 0x389419486ed0026 0x250c45585310156))) (q (q (w 0x18a60108031107e 0x134235dc0211cd1 0x2a741b983d70d4e 0x251c4a1829b0c52) (w 0x9cc16286bb09b6 0x122a14dc0211202 0x1bac28f81bd1c0a 0x14740f685330c5a)) (q (w 0xe9c54e88650276 0xd5c7d8837f06fa 0x389419486ed0026 0x2a6401a80ab016e) (w 0x136c4a1893b0536 0xb1435d85311156 0x8441f890104e6 0x2af41ab83d68157)))) (q (q (q (w 0x250c05580b79d8a 0x2ae01082c51202 0x4ee7358b0f18b5 0x4ec14dc6e1129d) (w 0xd42f48a990c3e 0x389415088d11bea 0x251c480827305fe 0x844a482c509b6)) (q (w 0xdce375893e8277 0x357c4008acf1b8a 0x20fc4a484cb0c3e 0x20045aa829a86ff) (w 0x2a6422882d7159e 0x136c4a3830706fe 0x25242658901058a 0x4ec010883f0156))) (q (q (w 0x9cc16286bb0a62 0x2ac4a484cb1202 0xdca055c021107e 0xb5c3d98b4919f2) (w 0xa5c2f48a9908a2 0x251c4a4834b0ba6 0xa8441f82c509b6 0x2ac1818adf05b2)) (q (w 0x4ee010890104e6 0x1d5c51f81cb1155 0x174436287dd127a 0x842648553040e) (w 0x18b41f48ae6840f 0x844a1893b147e 0x19410389412032 0xdf47d8883f00de))))) (q (q (q (q (w 0x2dc1d38865129a 0xd5c54e810f1286 0xb6409d832f1b0e 0x9cc055830315be) (w 0x1960108901058a 0x253403285052031 0x4ec1978d8706ae 0x2ac56f830305b2)) (q (w 0xb1448082731276 0x24c45540658042 0x8414986648157 0x81e01084a28277) (w 0xa2c055c1370155 0x9cc04583030042 0xd5c0558a9c8537 0xb64103829b1b0e))) (q (q (w 0x1940458adf0606 0x844808273107e 0x153c67c4065858a 0x1bac316893f0a02) (w 0x27c48e8adf0542 0x4c487486ed1156 0x3ec426d8947026e 0xdf409d8a9d021e)) (q (w 0x3b1413986a50bd2 0xcb46c382c506ae 0x844808335064e 0x844a6901900ca) (w 0x2af4376811c8157 0x23441ae8a9d09b6 0x24ec17f8e25058a 0x194055808f04e6)))) (q (q (q (w 0x2342032c0211202 0x2ae01081390262 0x1a2209dc6e90d11 0x1bb43444207803e) (w 0x1aba162c87d0537 0xcbe43e82d98d82 0x216c1a5c26f1061 0x21cc15580bb1f76)) (q (w 0xf5428c887710d2 0x21740498fd286e7 0x8ac10f883110b6 0x311210fc1e31732) (w 0x19343e6868b0f36 0x162c61b81670ae6 0xe5c05b437f87aa 0x197c42e834b0c1a))) (q (q (w 0xdcc011837f10b6 0x78c37a821f10ca 0x218c5b1855b15ce 0xcbc4368487058a) (w 0x136443f851910ee 0x21cc4348557028a 0x87e197887d040e 0xc8c2dd8c0d0b45)) (q (w 0x106c265806507aa 0x30dc42d826f1062 0x21fc10f88790c9e 0xcbc436848709b2) (w 0x21a443982c510c6 0x87e28c887710fa 0x16ec3cd84030c29 0xb1636986ff105a)))))) (q (q (q (q (q (w 0x1bfc3cb86cf1fcd 0x21f410f83c0865f 0x381427883f0843f 0x279400f434b8bba) (w 0xdcc10d8c7c86e7 0x86e2ee85350a1e 0x115c5b6801f1f3d 0x11cc43985dd0436)) (q (w 0x3b1210dc869043e 0x15b42dc4373869a 0x17843dc81e30eae 0x1bac436801f1b86) (w 0x1ba4087821f10ee 0x13c429c853508a2 0x137c0a288311f3e 0x21a4439821b097a))) (q (q (w 0xe3443a421b843e 0x16a4489885e874f 0x125c2338afa8783 0x14e429d821b10be) (w 0x4dc51d8ac1043e 0xfa464e838c87d3 0x4dc56083c110ea 0x119c29d43c1843e)) (q (w 0x217c4038875071a 0xfa6351821f031a 0x2c41f48b8903c1 0x217a1f8c3c10d46) (w 0xfa40f083f10c46 0x217a1f4c6a3043e 0x20c410e84851a5e 0x6441fd43e987d2)))) (q (q (q (w 0x21fa201c3e907e3 0x1ee4488441b8dc2 0x22c0e984cb010e 0x78c0c88865062e) (w 0x2e0441884031362 0x21841f480090322 0x86c43c821f0782 0x18e4371887683a7)) (q (w 0x21fc2ee84bd11f2 0x15d465a857f0b16 0xf4c3c88a5314fa 0x21b442d83231a5a) (w 0x5f441881e309ce 0x77c29c815d0326 0x219409b8a3f086e 0x21e400881d310c6))) (q (q (w 0x1ee21e0c21f0436 0x76c48881e3010e 0x218434f84cb026e 0x27405380691062) (w 0x21e410f83c10116 0x2b21e0c8650436 0x87c31181db043a 0xfa617783c10d46)) (q (w 0x34b43c88acf1221 0x20c410984cb10b6 0xfa401186db03b6 0x219410d8879043e) (w 0xf0435181d310c6 0x21e419181e107d3 0xf0435188650436 0x76418b83e88807))))) (q (q (q (q (w 0x20c451d821d10c2 0x219410d88790806 0x14e20ecc3c10d46 0x100e42f83e981ee) (w 0x6744038eab074d 0x84c29c80f710be 0x74c1e086a303be 0x100a0e9c1d9043e)) (q (w 0x1a8c0ec81d30c46 0x9ba0e9c21f0782 0x7cc418887310d2 0x21940e9818b10ba) (w 0x193c2f6887683b3 0xc1c14b867b0c6a 0x217c3cb8e251606 0xf5464e861504e6))) (q (q (w 0x187c43c886510d2 0x76410d89130836 0xa5e10f88631f3e 0x2c1c43b83430ce1) (w 0x295c3c88d950bd2 0x21fc1ea861504e6 0x2194434829709b2 0x21e47cf81d910c6)) (q (w 0x43c5c342978436 0x27cc5338a3910da 0x136443f8a090f22 0x219414b8861062e) (w 0x76443181d310ba 0x87c10d88791f3e 0x1bc443b41d988e6 0x1d3c54f8b51052f)))) (q (q (q (w 0x1674087818b038e 0x86c43c821f170e 0x15fc0ec81d310ba 0xa5a1a1c87f003e) (w 0x76410d8879050a 0xa1643f886d0afe 0x71c4f987910c29 0x21d422b853b021e)) (q (w 0x16745b6818b071a 0x21a44398343050a 0x219410d8879043e 0x7a142c1d310ba) (w 0x58c33842978b3a 0xa5c0e9885d10b6 0x216a0b1c2851f3e 0x21940b183e1052e))) (q (q (w 0x12bc1d3428590fe 0x58c1f0885b050a 0x2194434887310fe 0x16b431583a682c7) (w 0x166c4398869151e 0x58c2cd801f02c6 0xa1637381d882c7 0x216a14bc6f103b1)) (q (w 0x21a4439826f007a 0x21fc432821b10f2 0x58c2ee84bd050a 0xf614b8877043e) (w 0x221424386f310d9 0xf441883230126 0x21e414b88770c9e 0x74c42e88650436))))))))) (q (q (q (q (q (q (q (q (w 0x177425e887f03b2 0x3e7c10f8163050a 0x10242dd832e807b 0x74e010803c82c7) (w 0x9120eccd93000d 0x11da10dc17d02f6 0x41740f189c91cc6 0x73443783fd0cae)) (q (w 0xabc2448642839b 0x1bb456f8054850b 0xabe75d8c72852f 0x358c3fd81310c79) (w 0xcbe02a8a2f06b6 0xd0e077848f0ff5 0x1fec01a81391a6d 0x9cc1a1871516a6))) (q (q (w 0xabe157832f15be 0x2d4c3fd8eb504e9 0xcbc37682730e2a 0xa2c75a8e74865f) (w 0x1ed417d428b84e6 0x43c0e587531606 0xd4c4ed84cb0516 0xc1c04582731382)) (q (w 0x230c04f885703e6 0xa2e1778065014e 0x3ec46f5812b0765 0xa2c1e58ec5153a) (w 0xa5c139871505fe 0xcbc15780210dda 0xa5e15f828b98e6 0x4b43768a9d00a9)))) (q (q (q (w 0x29c05487fb06b2 0x28c04f87fa855f 0x91417c8df485f7 0x25cc1458055057a) (w 0x91214bc2970be2 0x25cc14582bd091e 0xabc0588531052e 0x1bb45a987148163)) (q (w 0x215c17d828b05fa 0x190400340b18162 0x1a341a3816c8517 0x3dba14bc8ab076a) (w 0xabe2ae82db003e 0xb6e55683470081 0x14842ae82b7055d 0x79c34381e305b6))) (q (q (w 0x3dba157c30d0316 0xb6e4578a5b0bae 0x247217cc1cd10c9 0x189c48e4297852e) (w 0x20d40f7883085f7 0x8140f9885c85fb 0x333c4ea42fd85fa 0x5c41ea83ba865f)) (q (w 0xd1e1ea83bc8687 0xf62194c3291d29 0x3854461435387aa 0xe3627a800686b7) (w 0x17c21abc357000d 0x1a8400343a78d22 0xf6635580068783 0x13f21fec6a7000d))))) (q (q (q (q (w 0x13c400344038d22 0x119e27c80068837 0x1a239c6a9000d 0x2cc003435d86ba) (w 0x11de3488c1c8167 0x2ffa244c6911215 0x327400344978d22 0x134665c80068947)) (q (w 0x15da26cc6911211 0x1a4438a44f18d22 0x13e6348898089eb 0x1a02ac69100a9) (w 0x1a442cc4197832e 0x3e634880f889fb 0x103206ac69101a9 0x7c003440d8d22))) (q (q (w 0x11c62388006803f 0x328a280c6910ba9 0x123c00345198d22 0x147635e8006891f) (w 0x1a0dcc1b9000d 0x1a4433c40e381c6 0x85e34882168a3f 0x1a2a7c655000d)) (q (w 0x399c00340ef81de 0x12be34884ae8aa7 0x1a05bc0b7000d 0x1a44344456d9f1e) (w 0xd2e1a580068ae7 0x8da003c2af000d 0x199c7b7423793d6 0x11b62368930855f)))) (q (q (q (w 0x20ba25cc4870971 0xf6c7ca457784aa 0x4a1edc1670b16 0x207a193c32d064e) (w 0x5f455f432d97ae 0x2b0c55f82428b33 0x1bc3c642439ba2 0x251c05d88888b37)) (q (w 0x3a40cf81ba8177 0x73610481cc81d3 0x39a2d1c44321cd 0x31a2d4c44f0956) (w 0xb841fc45b98296 0x174604a860e8b77 0x17822eac59d003d 0x7fc44f45ed8aba))) (q (q (w 0x18cc4a641ff929a 0x17de2fb870c8be3 0x24744438203124d 0x12b6256898c8c4f) (w 0x18a644f81671335 0x3c00a838512b5 0x18b636284cc8c57 0xcee19d8081019d)) (q (w 0x2502104c2090cb1 0x82617c82091ce2 0x29c05481a311c1 0x238410588d08347) (w 0x1ac44d542f98036 0x3c622880f08c67 0x253a31cc6f1074d 0x66a31ec56516b2)))))) (q (q (q (q (q (w 0xa6c4e0419b94a2 0xf4c2fb89c48537 0x180422383cd07aa 0x137c84045f78bfe) (w 0x97c18383150d1e 0x17fc2fe825d04b2 0x39747c383448c03 0xb7c3608a57003e)) (q (w 0x97412c85fb1382 0x92a320caa70bfa 0x23f44da864f058a 0x270436084dd0d6e) (w 0x17dc4af895d11c6 0x97c12c8d871256 0x19044dc829b04ba 0x17f452b80230c06))) (q (q (w 0xb7c31a85b30bf6 0x361c2fd86411372 0xb1612e825f04b2 0x137618b86011371) (w 0x5c459b86b71369 0x1924495809b0bee 0x13744c889c10d82 0x17f42fd8a570046)) (q (w 0x9641628d811b0e 0xb1616f825f04ba 0xb1226ec55d18e9 0x3972162c9c105b2) (w 0x112c223868519d6 0x16ce16285ff0bfa 0xaac5408c431129 0x26d42c28e3f090e)))) (q (q (q (w 0x1abc35b899108f6 0xf5416289a11f42 0x97412c88fd1b0e 0xd1406180c104be) (w 0x1a1472e84bd060e 0x24ac1fc85ff0bfa 0x97c12e82590536 0x1ae2060c5b30046)) (q (w 0x30606080c39f42 0x1cc1a2c1390a3d 0x16ce7d086b688f7 0x17f42fd8a5705bd) (w 0x398c4e4819a85bf 0x82c0e188952102 0x8c3ae81e30406 0x23f42d989b505be))) (q (q (w 0x112c223892b0186 0x9646c3895f089a 0xb144d0825d04be 0x8414d80c11372) (w 0x30e11486f88183 0x173a0cdc38511c1 0xc1c57541c399f6 0x19c03881b684b3)) (q (w 0x88611085c680e3 0x97631e85651239 0xc3212fca011299 0x7a038c1e300e2) (w 0x304137429b8806 0x11242d2829a84df 0xb7e060844e858b 0x167a1c2c0c11415))))) (q (q (q (q (w 0x3045b144478182 0x11360608a1a8897 0x5a0a2c0c10289 0x30400940178182) (w 0x36060800c8027 0x30fa227c0c115cd 0x3044f745658182 0x168606085a08b3f)) (q (w 0x209a268c0c109a1 0x3046fc45a58182 0x171e0608ea28b67 0x3dba2fbc0c116b9) (w 0x30459c45fb8182 0x17fe0608b6c8bfb 0x337a300c0c11d35 0x304703463d8182))) (q (q (w 0x126e060849a8c83 0xa1a130c0c104c1 0x30410042878182 0x195606087e88403) (w 0x407212dc0c104b5 0x30438446578182 0xebe06083ae8cb3 0xfaa1ebc0c107ad)) (q (w 0x30432f43eb8182 0xa9e06082a68cbf 0xaba13dc0c104f5 0x3041a542af8182) (w 0x12be06084ae8697 0x2da16dc0c105b5 0x30419340b78182 0xc960608324864f)))) (q (q (q (w 0x29ba2d4c0c10b51 0x18f42b240c18182 0x110e21f84490886 0x101a2bbc5771599) (w 0x108c33546659866 0x108c0a64667884a 0x1ae44ba414d884a 0x59c67a888a8cd7)) (q (w 0x1b0c4b8467182ba 0x25945d4866a8cf3 0x1a1636289508cf7 0x70e21284230385) (w 0x70c343c5850cd5 0x19044ac88410416 0x8449c841f028a 0x51625e86af12aa))) (q (q (w 0x1a1e357868712a9 0x172c2a7854512a1 0x7343e888ad0246 0x15bc0e18a7d03ee) (w 0x109421185c30d0e 0x1abc4aa80211272 0x1abc00f86848387 0x108c21084b48a8b)) (q (w 0x22b4109888a896b 0x2b542ba866702ce 0x15142f084b50f66 0x70c4ac8649123e) (w 0x25542128423028a 0x12d625e89710d5e 0x128c56f8dcd1159 0xa8448181f70416))))))) (q (q (q (q (q (q (w 0x2024230890512a2 0x109c21185850d8a 0xf543578955084a 0x222a105c0211272) (w 0x1cac31e81e306fe 0x82c4ac85dd0bca 0x1adc4b286b912ea 0x107c2118649123e)) (q (w 0x1abc4aa80211272 0x247a105c4b512e2 0x197c32488ad0cce 0x256444587cb0e56) (w 0x190c2c2858b0fea 0x109c20f84231012 0x1abc4aa8975084a 0x240c15586b712ca))) (q (q (w 0x192448f86b712ca 0x222c32f88ac88c3 0x5341ed866712b2 0x1e4c3c18a7d153e) (w 0xe5c18384050f22 0x118413980b703a2 0x192450c891f07aa 0x25d40108939083e)) (q (w 0x1adc4b286af12aa 0x25642ab8684880b 0x51425e820b0386 0x51635c8971080a) (w 0x5140e1c67912c1 0x131c0e684fe828b 0x24e4211842112b2 0x219c0a289690042)))) (q (q (q (w 0x109c211867a839b 0xd1a105c14512d2 0x1ae456f89750542 0x1c940b880211272) (w 0x1ed439189030f9a 0x1abc4aa86670f92 0x108c2108649123e 0x48c0eb41c38386)) (q (w 0x28fc4a881cd041a 0x15d47b3815d1116 0x25644f687b315aa 0x247c21284230842) (w 0x25a435789550c92 0x7360e188ad028a 0x247c357867112a9 0x7340e188ad0c92))) (q (q (w 0x287435b820a8387 0x108c0e185750f92 0x70e3578955084a 0x210434f80051abd) (w 0x2e0436586c5046e 0x4dc3c789511cfa 0x84c0ed8e630266 0x24e421a84310866)) (q (w 0x20043dc87770042 0x59c445815d159e 0x199c45684250aea 0x22c25d87b315aa) (w 0x10840a289690386 0x247c35789550846 0x53433540058c92 0x1abc4aa800512b2))))) (q (q (q (q (w 0x22c25d87b315aa 0x1621184210386 0x1600286c112e1 0x72a0a2c3d31ed1) (w 0x1e6c3ab840b093e 0x140888eac829b 0x70e31c86488223 0x23420e6c6b9129d)) (q (w 0x75e119856914a2 0x18dc15580bb0399 0x73621f826e8177 0x24c2105ca030391) (w 0x2840f0420d8572 0x62c13782fc846f 0x83c180434781ca 0x10165ce81c68603))) (q (q (w 0x219441f81ed1155 0xb443442fd85fa 0x64315402d915e 0x10160b88404883f) (w 0x4400582331b41 0x2162210c12d02f6 0x7b44d6842384de 0x25dc4628c0303e2)) (q (w 0x7c61028b0a83db 0x33e2212c6b913b9 0x1b140b64427960e 0x10ce7708f2a8863) (w 0x894200829902a9 0x8a112c1030aba 0x26243574299953a 0x101c1418c96886b)))) (q (q (q (w 0xa0e3cd87250812 0x2742230ca9d00e5 0xd345be449f9b8a 0x11843ee846d02ce) (w 0x2b42e782b9041a 0x269c44d8a2107fe 0x3e4c0f1821503c2 0x2c08b8ca90dbe)) (q (w 0x46c21a89970022 0x80c1988522815b 0x252444d89311442 0x45e4ed802108da) (w 0x45c4d384dd20d1 0x57407b856b02f6 0x46c0058435015a 0x45e1398552815b))) (q (q (w 0xae651090b10b99 0xcc62c28a6d13f1 0xae2230c1e31b8d 0xa2a1b2c9a706ca) (w 0x10844c4812d022e 0xe5c34f840a896b 0x1f7405981170f36 0x26146ad81430d92)) (q (w 0x84c4d383ff096a 0x2b443c81e3041e 0x2ce73180211292 0xd9415c80791ecd) (w 0x83e44d8997134e 0x2744011869f0495 0xe8436186b7022e 0x23bc4ed84151312)))))) (q (q (q (q (q (w 0x844a483b508da 0x1405680b310f2 0x27444c486b68573 0x101c3c88a0d165a) (w 0x8c045839704c6 0x28ec0ef8e791b3a 0x29a410782b9043a 0x11b40fd81fd0f96)) (q (w 0x21e4010812d1292 0x226c0b383b5015a 0x83421a89970166 0x2ce2ae8538815b) (w 0x8364c2811f08ce 0x127a107c26f20d1 0x17542f186b7097a 0x11fc3a987b520d2))) (q (q (w 0xd5410788530126 0x10d44cb80190c92 0x844a480ad117e 0x10d43068996841f) (w 0x24c421280ad117e 0x8ac4a481e30c92 0xe5c107822910a6 0xd961ea84248573)) (q (w 0x8c7628ec31ab5 0x24c41aa8365088a 0x78c05688bf086a 0x8a4429822b1292) (w 0x19241ae82b9041e 0x16b42f1420f9312 0x6a4212422b8caa 0x2b421a8997000e)))) (q (q (q (w 0x2624106820f1136 0x2fdc21241a98042 0x2b410788bf1136 0x265c4c486b713a2) (w 0xd7414c420d886a 0x343c0e3809b021e 0x265c10687cd0eae 0x10d445f8fc71136)) (q (w 0x2b41078b3d1312 0xa2a106cd5b038f 0x71c106820f8262 0x14e20d4c9890352) (w 0x1415241c7823e 0xa960028718841b 0x236215cc0050f4d 0x143874355800a))) (q (q (w 0x10d6002871286cb 0x92a23fc00519a9 0x14790424b800a 0x12d60028f28893f) (w 0x127227fc0051e79 0x147e6449d800a 0xde00280368a47 0x1722a2c0050be5)) (q (w 0x14175405d800a 0x154e00285b485d7 0x242169c00505a5 0x142bd4091800a) (w 0x15ae0e085de800b 0x75a14dc29b09f5 0x841f241d78042 0x6f600881bc87cb))))) (q (q (q (q (w 0x22f44288445128d 0x20d418a8074888b 0x79a03ac0231156 0x235a0d7c7e7035e) (w 0xebc0a844fb8b3e 0x31419e833711fa 0x21644a780430106 0x26b46ea81f503ee)) (q (w 0x2de20a8c8c503c6 0xad416f81510aba 0x153c0f189771512 0xfaa0a8c1ed10fe) (w 0x7c08181bf1a06 0x7dc42c894f0106 0x15744d68dd503ea 0x119c5c6853905be))) (q (q (w 0x78c4bb815103eb 0x7b443f854f118a 0x25dc0fa41518d5e 0x21fc2a788c503c6) (w 0x844a741f583da 0x188c2ae89ad03ee 0x1abc0a881f51512 0x54646281ed10fe)) (q (w 0x5440f6c6c113c5 0x17bc1ec88c682a3 0x246348b3283eb 0x1adc6b1827108e6) (w 0x139c1c6852c866f 0x150440e8ba0867b 0x55c1c3867e875f 0x6440be825c82af)))) (q (q (q (w 0x29c56f8b4e870f 0x86415340a780de 0x6cc2fe887e854f 0x7420d9c19903de) (w 0x8a0e8c273066a 0x25dc26f81d10366 0x23143248021129e 0x21fa0d9c6b70c06)) (q (w 0x15741cb87bb01ba 0x2dc4c583550a7e 0x8c29485030582 0x2e8415d84c50982) (w 0x7cc62381992172 0x15040d98859045a 0x270c30186b713ae 0x267449b8021129e))) (q (q (w 0x3764628649103a 0x8a0d9c12d0515 0x1bc428f41d19f32 0x982018c6b70062) (w 0x36ec18183930526 0xe4c13880091b3e 0x8b613880310f46 0x1e8c11681390bf1)) (q (w 0xc635b82710062 0x7bc4d385fd10f1 0x25ac312866903ee 0x22a2116c949117e) (w 0x253a130c91d03ee 0x101215dc8c503ee 0x1efc0878127005a 0x49e010874b1c3e)))))))) (q (q (q (q (q (q (w 0x237454483d50d92 0x234416386ef0dc6 0x9241508021036a 0xb0646682450852) (w 0xb040da86b7058d 0xb0612284290492 0x1924163c57312e5 0x1f3a160c2450582)) (q (w 0x28c21f5c2c108d2 0x25ca202c58514f2 0x1f3a234c7cf0d86 0x2a22260c2c109da) (w 0x49c05586b907aa 0x1b2c3638a651a46 0xfac46687cf085a 0x130446e82c10542))) (q (q (w 0x358c00c80ab848a 0x11ac02b41278a0a 0x10242058dab06d2 0x349a122c7910fa2) (w 0x33945bf42c18ac2 0x5c448e43eb860e 0x10d4399446b927e 0x4a402185d88983)) (q (w 0x140e36084cc89db 0x39a282c1d310dd 0xada073c5570c02 0x84621f85210422) (w 0x125e31e84970ba9 0x43608683770a71 0x11e2af8129008d 0xe521bbc55d0169)))) (q (q (q (w 0xcc27e8c6908e6 0x2840bb81350762 0xa41bb80a18042 0xdde0f1813503b6) (w 0xddc2ec855d0141 0xa6014813503c6 0x28629d85190a79 0x3121bbcfc51091)) (q (w 0x77a062c0cd0956 0xa609a81e30052 0x2c05086f30911 0x232066c45b026a) (w 0x76c0b7817f04ca 0x4d401081e3090a 0x132c307417f8052 0x252449f894704cb))) (q (q (w 0x149c045891d107e 0x211c14f88508763 0x149c1d88205107a 0x2a40e9844f0046) (w 0x77c0b7801f0116 0x3c01081e3090a 0x5740bf8029026a 0x14f41c686b70053)) (q (w 0x76c066813508b6 0x76a066c13503c6 0x33402a417f89e2 0x20fc0fc8888819b) (w 0xa40ed41f9883a 0x33409a81e30d6e 0x1682014c0cd0d5e 0x84072830d056a))))) (q (q (q (q (w 0x1792066c029001e 0x3c0f180cd0182 0x3c0e6844a8183 0x15740c580cd85fa) (w 0x840f180c10bce 0x140c35740c18052 0x8401480c1039b 0xa4c170800c8183)) (q (w 0x12020ddc0cf0376 0x20416f800d08b2 0x31a040c00f0106 0x78c168429f8c46) (w 0x179c15a863c85a3 0x840f182d10fce 0xa7a15ac029001e 0xbf42f3863d008a))) (q (q (w 0x840f182b501ca 0x18f2022c029001e 0x78c07285e70822 0xa7e014800f0042) (w 0x179c31e81b1008d 0x41c0404047801e 0x10c276815902a6 0xa7c09480470fce)) (q (w 0xa401081e3008a 0x4a4021810c808b 0x78c022818b03ce 0x116014800b0042) (w 0x32023c3711345 0x4a419d83410cfa 0x20c0f18043019e 0x1f9c186800f070a)))) (q (q (q (w 0x8401480450aba 0x67c0dd8e5e801b 0x60c0058009091e 0x78c06380a3019e) (w 0x2063f3830d0106 0x202051c261124d 0x31a427e82c5001a 0x10c06380c10016)) (q (w 0x3c1c2808303c6 0x157401087e7061a 0x112006c029008a 0x340c580e5019a) (w 0x1782006c0290042 0x1f9c0f3855d0c7a 0x3c01081e305fa 0x11600684790052))) (q (q (w 0x3942d985570a75 0xbc01580450086 0x34014800f0042 0x4e453580548057) (w 0x16cc2ab8bf50836 0xa4007802105fa 0xa4c32b402f801a 0x1442021c303060a)) (q (w 0x17842ce863d0536 0x54c007800b020e 0x78c017855d0252 0x4a42ae810d0056) (w 0xac00581e3005e 0x11636184cc805f 0x3940948a6b0655 0x206014802f0042)))))) (q (q (q (q (q (w 0xa4017845b0655 0x4a429e40c18042 0x84014802f01ca 0xa40178044819b) (w 0x1b9428c40458042 0x121c165410d8d72 0x18642f4854d1dd6 0x95404580330926)) (q (w 0x193c2dd83f9018a 0x1adc0db8239020a 0x12f40f18403033e 0x12ac23a830d0056) (w 0x1f9c2ac8641045a 0x114023800902a2 0x2c006859f021a 0x2041c280c1019a))) (q (q (w 0xbc0728129001e 0x133416c80210052 0xae014802f0042 0x13343618471008d) (w 0xa4010802f0056 0x11c28c84d2808b 0xac37986c3008a 0x20426681290016)) (q (w 0x84014802f01ca 0x14f420186488057 0x1bcc361804708b6 0x156426681290016) (w 0xa401780e50102 0xb6407440458042 0x1334255802b008a 0xc34040859f070a)))) (q (q (q (w 0xa4006802f01ca 0x840f18009001e 0x13dc0c2857c8013 0xa601081cc801b) (w 0x30a015c2bb1359 0x7bc00d803d0aba 0x8446887bf03e6 0x78c2f6402f8012)) (q (w 0xbf2022c0290b3a 0xbc00a804504de 0xaba017c0290042 0x840c581e7002a) (w 0x11434b87be808b 0xa40048021005e 0x62c2ae81c6805f 0xbf2022c4f70042))) (q (q (w 0x167413785e10aba 0xa40178019008a 0xfea014c02103c6 0xa4004834903c6) (w 0x1984101889e8053 0x65a017c0210d82 0x14f46ce8e790c26 0xbc040c28b008b)) (q (w 0x82409281e318ea 0x840ce80f701ea 0x2ec4a3402f8052 0x3dc07a80808183) (w 0x3dc0178c751e06 0x49401481e3033a 0x78c0ed80210412 0xbe0108209024a))))) (q (q (w 0x5dc017809d03bd 0x78c0108209024a 0x13a040c301005f 0x30e06380cb052a) (w 0x84004846105f1 0x5bc09281e30e0e 0xbe01780810042 0x112c040c4970bc1)) (w 0x18b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,492781045625923436017268661065435272437774),(2,16617317561419300461217300369379508230),(3,864778000343646241),(4,14429511713),(6,8117553798961654112403),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(15,121510666362994),(16,193),(17,1425454),(20,14698602529),(21,9298167925029865488417),(22,878307491057958945),(23,1008924526514528289),(24,15772016775),(27,8782530966035846037480816169443342),(30,1013428126544494616),(31,7932964729695451136033),(32,14362001441),(33,833264898855452814),(34,38385860193551130308584265259641102450),(35,8486511185786645037089),(38,9298240005718076661856),(41,79172890648591),(42,1884275),(43,297137347494716231541116469282),(44,50180425894265383641185104880162127906),(45,15705358442),(46,124836680528061379620634655),(47,126458267025555),(49,4462669911486872350414054800654482),(50,15502671918),(53,118210050850963),(56,554663636010172039685301428257),(57,131956831469665),(58,6125867114276492340011549262594062),(60,118207567044691),(61,111225787599529899735916561),(63,72845898136035275971076235),(64,557138912105551949669023875229),(66,126452830773345),(67,130871754289266088239955982),(68,1085463729074856075),(70,1531968),(71,1040428282691068039),(72,1072086299564918101250582765585),(76,623992510225402346361575964719),(80,8043748798918967836787),(81,8265006138415519318049),(83,9297947230505981272188),(85,94018043199622),(86,131952066846832),(87,8892344067806392090784),(88,102816082419832),(89,1013428127752462486),(90,557138306314228841378277933192),(91,1085494516138762354),(92,114910240563337),(93,475416127398890580097058168879),(94,118761685950611),(96,579413972580797082240150888495),(97,515043508537341656271311437958),(98,557138912068631437175061479581),(104,120411020517523),(105,309514329630138465305336471574),(106,69521278376613707965841523),(110,623994626103872631784277508210),(111,4462667441651053929332178511077516),(112,65289927034732198289293326),(113,579425459552997396244916035616),(114,1008911880251703329),(115,37388939196707607036540660095317639308),(116,4462669911486872350414054800588938),(117,4462667441652123926058495919726737),(118,954879131560116373),(119,1040427731593093234),(120,7342313101426514198542),(121,8043645194137707954209),(124,950361787097858163),(125,1884379),(126,11142315338119445266463),(127,12483190842),(128,873791246241448070),(132,4746638510285410789952951438008334),(133,4462655047742850250367179798225035),(134,139102785265810),(136,15089589791725851959306),(138,9335061360394082050091),(139,1040427731861528690),(142,579414578150831333537158873222),(144,4612167956919937654801),(147,7932901688647523549322),(157,1925241),(158,64986921005758319512567894),(159,37782879758955350080094225),(160,720663361889640494),(161,12986944724889504055321),(162,11584848044704326213661),(163,1013412731167154326),(164,66496823744058005826723980),(166,1072108970650359255324858507286),(171,4169428075403664547854),(173,39881302521167578875452785532247081100),(175,1035925782508257423),(177,309521583996838996413585424416),(181,8043483061248158343201),(182,14362820694),(183,1008911879848984609),(185,8634085111984552419361),(186,3579082722149448949774),(187,1008911880117420065),(191,8154411228072598749299),(195,32342160285472444234817567),(197,864778000343957537),(199,8080538682834816122944),(204,41875428490870182496116642493294305312),(205,67706930159792552986853409),(208,65892213201735360400810000),(209,67706930236360894014677025),(210,282282671486287045049010356255),(212,131956496031856),(213,3579082722150455705617),(214,34154552733070276901994527),(215,8892195421527541555231),(217,1035946122466713714),(218,127008761233583),(220,864753807128240192),(222,4462669911486872341406305186078859),(225,1859771),(226,8634085138375918829601),(231,579412159856177469099264671770),(232,11585338963452659982386),(233,123709487775768),(234,5111746641950376894593562957013039),(235,87421711687744),(236,1058472919313989746),(238,8265123235304366096417),(242,11806749441829015871520),(243,864778000343892001),(245,981871590654828571),(246,16912449651),(248,11806208971939372015633),(250,8634098661820996837490),(252,7084252369418885275673),(254,129360597014754399646646298),(255,1139516269310967841),(256,1085491218274820249),(259,121510666363001),(260,1008911880117485601),(261,19647110820264355939172366),(262,264949393471234821048244518918),(263,126458266804338),(264,123709488128120),(267,8523413693229088104563),(269,7158106903557298151558),(271,1013429227599626264),(272,66496713050082214595928203),(273,1013397337870090382),(274,68010010214469245141696659),(275,436899743470403601),(277,9335065929424651698336),(278,1080969474289303585),(280,8265006138415116664865),(281,87421711704209),(283,716157013214765191),(284,8634085138376321482785),(287,34155733468816078933450784),(288,194621209362531),(289,64986219916900675764797586),(290,560805281397815644977810959200937048293408),(291,873796743799586950),(292,124804368777350),(293,18943669410322057190275958781101072418),(294,827020117424760866123944001550),(295,11585361481450796834863),(296,873793445264703622),(297,873797843311214726),(299,123708548259985),(300,53497365846896096621805582),(301,1139534413803233425),(302,1135012671697158205),(303,708167596012793995236951728150),(306,279806791001743793642212040718),(307,11677196303),(308,1324114368224616454),(310,1085494517078286505),(311,1013428126678753425),(314,1040455773166362759),(316,37783396411922745173434400),(317,5132043911673191955881274715119761),(318,842260551761551505),(320,896308694488260742),(321,8782565638935674197615564604915744),(322,1630361895557357579),(323,9335065929973467701393),(324,34458075608697675058839570),(326,1053944579802652841),(327,15436824666),(328,8043645193034236928064),(331,7084387480707046834209),(332,127005539614766),(334,8855491084563197567006),(337,72844938756699913473695889),(338,1823976541990764550),(339,8892344073853705904281),(340,37783396411922195417620512),(344,1139534415279677597),(347,14497112150),(348,1824012830304206920),(352,127005741146262),(353,1053937981860438154),(355,1597555),(356,72541415948638605697663088),(358,86446239720617418101612566),(361,47688082829932397421023843468236267546),(362,1925207),(363,1504264402646474766),(365,72846082387277389140992030),(366,792347518684199853932508037176),(367,116561924391106),(369,19647258394225192691089440),(371,36574175444396339576037408),(373,15052993577442018517068),(374,118209849327775),(376,11142342363015744405542),(381,623994323983066653080077697088),(382,864778000075456545),(384,118208171581585),(389,623989486508630527713980334112),(390,1008911880251736097),(392,9298212941231439978587),(393,968388829454237729),(398,11621714496409299034126),(399,123616834470152191827386402),(400,96218408640561),(402,5131929998821941100668092343787657),(403,810745251450986635),(404,1085496714558021798),(405,1035951072483721249),(406,37782326473739374294351901),(407,4746393368536256137195623459061777),(408,309514329630138468605683499040),(409,109412398870107955571154991),(411,968376186211197042),(412,7708172398803540427430645098569757),(414,41875428483450099079947748289670283278),(415,1080983763846643793),(417,94905288935630121780789279),(418,968376186211197043),(419,64986921005764917521293345),(420,986406526565703814),(421,596756620472206877527929012338),(423,15771566170),(424,126458535796883),(425,2535585955985303166299219354181646),(426,1747451636638908488),(427,12148170866),(429,711652310518538270),(430,12013690994),(431,911220587444230069240163860512),(434,1751918947952836614),(435,9298167939323516395550),(437,1013428126947156118),(438,114859759342597481028821024),(439,123155973857376),(441,127005942472755),(442,32644945142686766466457614),(443,9298167939322576871440),(444,104580717454782197068726298),(447,4888575735318684794046332956573725),(448,986376289995956359),(450,977399330331181209),(451,9298023791699646570557),(452,508963939410108433),(453,968370137823658123),(463,1558361475654434842),(465,65289410557456870878118033),(466,4169256925422543880209),(467,15705333875),(468,132502896591017),(469,11584848044703789326362),(471,5111746641951926421080908937551886),(475,106392334999492059604664352),(476,1013430875927601309),(479,1035913680564756539),(480,134705409581170),(481,14497276099),(482,69822624248195737183281295),(484,1139534414742790297),(491,1085466478256726191),(492,124808731189362),(493,940939013525403961419945697309),(497,2730433400723600564246),(498,873785748683309190),(499,968372336846856334),(500,972895727415115923),(501,1000325373997522221778801664034),(502,72846488530935822803460304),(503,579424551788798115483334361226),(504,968376734960574603),(505,27808651491859996669722653),(510,15235178610),(511,131956428898385),(512,65289927079803932852248712),(513,981901281160478835),(514,309514329630138465305336471566),(518,1040455771220156531),(519,7932883666001871388806),(521,1044962122311319761),(522,16108011632),(523,554655172533157426116802183201),(524,37783101309038718284464145),(525,118211795902578),(526,702645114417717281),(527,1008913531800895521),(528,95668183212179),(529,76170628638935390354374672),(530,131949717766256),(531,1860045476553515050),(533,128657491845258),(536,14362820729),(537,837770696901943411),(538,1769933346462318598),(539,1013428124329853073),(540,118761685827737),(541,712762),(545,1085491219013042333),(546,4746559263987459479714847820873754),(547,1139532216458084546),(549,1013429227600052418),(550,1080990919330169030),(551,8892344074404871291040),(553,8043645193034236903457),(554,15053002578592818323462),(558,117661167575174),(559,126457260597382),(563,118211661160562),(564,1035935126477947014),(565,8043645209524696244251),(566,8855301948774091194429),(567,14020088512500382638140),(571,8523377665534265466995),(573,72544035647527843087147105),(574,8486484144393913065499),(575,15089702383366206349318),(580,1040433779175383155),(581,4746638510285632150885134487511054),(584,128656552321162),(588,79172890517519),(589,1040455223410368657),(590,37480722275694266527842348),(591,14942425704640249831496),(592,119860794843274),(593,118761685409906),(596,76171182140358783877128334),(598,8265123215508995792923),(599,69823768112991732306780275),(600,1585320401255899168),(602,15053106169082507141192),(604,896373164769245056595105497114),(608,25993159608410576154345478),(614,1008911880251441185),(615,72544072590559982507868294),(616,8855495628300033245298),(620,837760800223543411),(621,1925184),(622,1013428127752511641),(624,856711332602670283501880361034),(625,32341164021669329054728209),(629,1080943082922696719),(634,1753203),(636,15436791923),(637,66196695470210570413162650),(639,14351832620417824284678),(640,16980402291),(641,1008911880251400225),(642,118207701319704),(643,571981194188769816107741872154),(644,15938423776683032313870),(645,837753097937174585),(646,41875550200192757538778503187186057232),(649,1288046537536094225),(650,12765628834200420835359),(651,120407261962387),(653,539789007449265794708884676622),(654,123153624744032),(657,15052993577442286829597),(658,86446239720617418101612558),(659,1080969473349263407),(661,8043618172539877081231),(664,86871284777103),(667,44131105699797613446176793),(672,1135035763588563019),(673,554663635604325655665584472097),(674,15052993577442018426905),(675,2292179709580933125888004757651487),(676,123155503587415),(677,4868357728522675850199276651282458),(679,968391028141899890),(680,296757131589196120772567925162057333473311),(681,123323420671525002857349152),(682,13577366650333239451665),(689,309517351944619946234595237917),(690,8892344074404669964448),(691,66498484090637877469454481),(692,87421711687815),(693,981886983817388059),(694,8671010163816297185394),(697,991347),(699,76171219020333935068840108),(708,37782916774043986778521632),(715,39881383489863208576787750924763750432),(716,788217356501565579),(717,8117414163180929843339),(719,121510599205058),(720,995415927595483293),(721,123159866613912),(722,98968060395688),(724,36558070272440550529311621302948413592),(725,515043206896254627164032450700),(729,1013426478418247825),(731,711652308370792478),(732,537328847096122236276697055372),(733,9298023808194401697969),(734,127005002678318),(735,37782916774041237999403034),(738,716156463458951214),(739,102816351092904),(740,6862891440529069260833),(744,32342123342433154566053905),(745,127008761061545),(747,1013431425616298014),(757,118211795427475),(760,1008911879311917089),(763,995413729243398294),(764,14362820723),(765,1013430875457790097),(766,1013416579323601041),(767,1013431426891710658),(768,8302030247998388715677),(770,1597527),(771,14362820711),(772,968361891486392462),(773,71334740861516985543000203),(774,309512515282083774287235506193),(775,32342123342433154566053902),(776,309512515282083774287235506190),(778,96722588838692842268753952),(781,4169256927621567168529),(784,579413973687921528972961431704),(785,118761685377159),(787,8265006138415385100321),(788,981870488727281691),(790,1008911880251170849),(793,1135030266030391389),(794,1080990919329964200),(798,1013431425616593053),(800,1085484072456175761),(802,725166959234351120),(804,1532018),(808,1360122824748253201),(809,2398346971400487780369),(810,8302003221452083970208),(812,98967590600871),(813,37783211921946417352228890),(814,1040455773099180175),(815,8301971691855974490269),(816,12885844032),(817,12886433856),(818,8296297847301297351307029624668192),(822,1135039063399415980),(823,1049441529058607254),(825,711652312061845537),(826,1135039063399211180),(827,309512515282083774287235506198),(832,279805884528870633537433624608),(833,8265105217604838694970),(838,118208104464417),(841,4612203982417885093917),(843,58034195383254618657267743),(844,87420772114478),(845,1040449723772035225),(849,968361341193633816),(850,1080990919330046118),(854,10469924892),(855,1794162),(859,1925234),(860,2072690),(863,76170370118778489259122704),(870,1837534626316075094),(872,123705729720467),(877,1013406134097363089),(878,1020099166546597742856454406176),(879,123705729695897),(901,1288112509710237727),(910,15089887040847405711394),(913,1504242962169978911),(914,3547451),(915,37783101309053563839332412),(917,9298244509318174744777),(923,3318039),(929,3318043),(932,3514653),(933,13087531094),(939,3547423),(942,309519165923789298674753200160),(945,3186983),(948,3350823),(949,3187043),(951,14631485530),(953,3481903),(955,3547439),(961,3383611),(973,3547457),(975,14508844018487257410519054),(983,12885614656),(987,16979525722),(991,711649014735487006),(997,3514715),(1007,1080944184179867760),(1011,1008911880251637793),(1014,8043618171438351753274),(1020,309519165923712734181814820878),(1021,80273610948728),(1023,1053922586415644778),(1025,4612208486017445355549),(1031,3383667),(1038,9298140900131283918875),(1039,11585118278274758623261),(1051,986376289995858059),(1071,684627416971264024),(1080,1080990919329906734),(1089,11806208973589243494429),(1123,127008023134343),(1126,837749804301860922),(1128,864771402066083904),(1129,32342160285460896812359702),(1134,981864992377716826),(1136,1008886590141939808),(1138,16913186940),(1151,37783211944482009621430304),(1154,37783396411922745173442592),(1160,100953275899622720009322576),(1161,127008090284167),(1214,9298212957725321977899),(1220,16107069552),(1252,87971601719431),(1273,3383583),(1276,11806479192865622130720),(1279,10551947470165694996502),(1282,8264979067335235330075),(1283,8265109735504090431638),(1284,11806479192865622065184),(1286,3383599),(1287,12986944725439260139551),(1292,9298244509318174605513),(1295,11806425149669892284448),(1303,1884374),(1304,10551947470165694996494),(1305,102815478497427),(1306,11142315338119512449038),(1308,1288055334098952214),(1309,1013406134097330321),(1311,118208171557006),(1313,127558852329543),(1317,118211527385238),(1318,968361891486384273),(1320,87421711687819),(1321,19647258443765338347929626),(1324,19647258394216945615552526),(1327,1013428124329910414),(1328,29319808829428677921341469),(1329,87971601793177),(1331,10551947470166701637663),(1332,3514721),(1337,1085491219751575712),(1342,3383643),(1345,3416379),(1348,1134987379708313724),(1349,6862904954082770862138),(1352,11806425149670160719904),(1355,19647258430254539801411598),(1358,127005539819670),(1359,3416445),(1361,4427475311459307946008),(1362,15034138720),(1364,14362820666),(1365,10603913246),(1366,14362591262),(1367,720663362091032723),(1370,2892079),(1371,7932901688646181142558),(1374,127005942481071),(1377,14430003350),(1380,309519165923789306921090285597),(1381,19647258394225192422604814),(1383,3383631),(1386,3416411),(1389,12685058198),(1396,15503745190),(1397,19647110820264355939139598),(1401,777502515631768517173306130479),(1402,1058442130840871051),(1403,972895731307430035),(1409,3481969),(1410,1135030266030686301),(1411,3383659),(1413,11806208971939372072977),(1414,19647110820272602746191886),(1417,968361341596418201),(1418,2974017),(1419,118761685803158),(1420,37783211921949166198521888),(1430,11142315338119445266446),(1431,19647258394225192691040270),(1432,8265127720761850642528),(1434,282280555275775397087943393298),(1439,1053944579064004651),(1441,2398328957001978265617),(1442,32644945066126123295170586),(1444,3416427),(1446,138553901154425),(1447,16913318012),(1449,118210050703507),(1459,8043730777923791315082),(1460,11141300275),(1461,105565532823704),(1463,7969754636150751019153),(1464,1771099121151472033814),(1468,123709555318944),(1469,123709823721632),(1471,127005942480942),(1473,2951812335760220307470),(1485,127007620407462),(1488,2730433392477196206094),(1489,73752592532275843088703636),(1502,29319698112917294823981078),(1503,29319698112917294823981070),(1511,986376289995956366),(1512,1585329197751697440),(1516,1657386792527921249),(1519,132506655146153),(1520,1585333595798052896),(1533,940939013525403965817992208413),(1540,29319845686869884500394006),(1545,94904624852840169098043423),(1549,8265109735504090824902),(1553,1558330689396105298),(1558,2951794321361710825489),(1562,9298244509318174679241),(1563,4612172457219889520669),(1564,19647258430245742634549270),(1572,981886983818403975),(1575,4169297444625050714129),(1577,309519165923618152542258733070),(1581,13577366650333239771216),(1587,118211594076231),(1594,972895731106177177),(1599,1085494518957662409),(1603,12987070831177367224352),(1604,237499880882190),(1608,14508844000472858901004305),(1609,127008761372807),(1616,12987052816778589241376),(1623,8117553796212875042955),(1625,87971601784974),(1626,12765561280206010277917),(1627,1932106369059225632),(1630,648596970684858415),(1634,309514329630138468605683433504),(1643,11806479192865420779552),(1644,11806479223652350337056),(1645,117269494144196338226946082),(1650,122105197422654854925770786),(1655,37782510941170765541007377),(1657,1085463728604979342),(1668,1855536378965327904),(1676,13691871370),(1679,8633913992245169840270),(1680,1035946125889290383),(1681,1035946125889290374),(1683,127005942472854),(1684,7158124910807975280774),(1685,1008926719497068587),(1686,11806208973588706598929),(1687,968376734960574611),(1688,48060409819999336426815512),(1691,968382784086392978),(1700,96718677547955175890878481),(1701,87421443252359),(1704,10066747431),(1710,86871082655759),(1711,1657386792259026961),(1713,118209446797447),(1718,864777994169081871),(1723,788217906391597191),(1732,7084337941660231131200),(1734,842260551761551502),(1735,72844938756707060769087634),(1736,1040455773099180166),(1742,91270203826323),(1746,1013397337601654926),(1749,1585329197751664672),(1750,123159598211216),(1753,981868288160776281),(1761,1504261105521393734),(1762,1504261105521393678),(1763,968361891486474387),(1764,8301958174457740894356),(1766,788217355763310608),(1768,968370137823658119),(1769,968361340858089606),(1771,1585320401054203921),(1772,968361340858146959),(1774,968383331963191431),(1790,8892141388779454971934),(1796,131957033476281),(1798,321263112565330333312722423503567937839244),(1801,123159664853081),(1807,675620217716523094),(1810,96768768655499),(1814,941344690761965702),(1819,129203220398110),(1820,129203220455454),(1825,37783211921949165929889821),(1833,6494042135150621548688),(1840,37783101309056312685330464),(1841,87971601817747),(1853,720663362090942603),(1854,788217906391654539),(1857,7158124917955404873866),(1876,981870489063325789),(1885,1040427732599791755),(1892,15436333086),(1896,10604142622),(1898,86869069873182),(1899,1040449723772035231),(1902,1053941280395296874),(1908,873799492578656390),(1909,1008926170479853643),(1913,80273610948723),(1921,15033327712),(1924,14630674522),(1931,225322920576877649162462814222),(1939,4427745561524495343667),(1957,1657386792259166225),(1961,7708172341677700124820318760296474),(1965,106390084321065885076029457),(1970,1445717609303212064),(1971,12765583798204147130397),(1987,1085491220019667089),(1990,11142306355109513519118),(1993,87421711761561),(2001,8633913992795529773222),(2006,1585386373430124576),(2008,12685058214),(2013,2398346971401226027025),(2014,1080969470195408960),(2015,864770297587687439),(2017,12765709907790813421594),(2018,9298140877039728304144),(2025,37782879876034095910985742),(2032,15704342615),(2037,9664618512),(2041,66498483964537087903039633),(2044,37783396411922195417628704),(2045,166029410197518),(2048,126458870571104),(2049,15436873824),(2052,539769061058762446553242501160),(2053,9298212975316300472413),(2057,15436611648),(2063,10551803340134145040398),(2067,1053944575439527979),(2077,8855491099955487432747),(2082,837756396002205711),(2089,237499880914958),(2100,16107880560),(2109,14362476560),(2115,1134992876058189917),(2130,14362574876),(2140,32342160285446053338234894),(2160,15436562490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576518 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b0c26e82051a61 0x10b400a893b1086 0x33600480210a42 0x1374525850f05bd) (w 0x7e40e940f5824a 0x8406280f50253 0x78c066844b0bc2 0x5460f1865481eb)) (q (w 0x15740be807d01cd 0x1f429b88d080fb 0x371c2f3855d043e 0x2401081e30b5e) (w 0x39e010812880fb 0x297c0ed806916cd 0x39e073812509ba 0x1f40a8412983c6))) (q (q (w 0x2d203ec0cd0252 0x15745898a5f0172 0x404102803d0d46 0x84468801b04a6) (w 0x78c6e380cd0012 0x2c4c227815a807b 0x2d42d780f4816b 0xf40be8e7b00c2)) (q (w 0x39c066807d03c6 0xf6017802903c6 0x16cc63a84f31499 0x4942ae8b1703c6) (w 0x7c0bf84dc80c3 0x4942ae80610bce 0x78c2f2406183c6 0x78c00f85e280fb)))) (q (q (q (w 0x2e60f185e2816b 0x180433081fb0d59 0x3bcc01080190172 0x74c004807d016a) (w 0x78c526406180c2 0x2bda03ec1e30c12 0x192c76e40b5825e 0x1f7c18b86750ff2)) (q (w 0x94c12881011512 0x234412480ab119a 0x22c0528023016a 0x842d9828700fa) (w 0xf0c26f84bd0012 0x112c00c8a4c80fb 0x18426a84a100fa 0xf4017802903c6))) (q (q (w 0x78c0088a4c805f 0x62a017c03d005e 0x54137403d84de 0x4f2030c02f0626) (w 0x14842d9844b017a 0x1f626a80090042 0x1f4016855d0785 0x18601780610042)) (q (w 0x47c20082251c59 0x1f62ae800903c6 0x1efc00d81f311a1 0xa40f180808037) (w 0x1f400d80150aba 0x18417e81e70012 0x15ba030c021005e 0x1ecc56a851506ce))))) (q (q (q (q (w 0x100a040cdc3090e 0x112425384ab0292 0x8e428186b6816b 0x28c25e86f70102) (w 0x184228802903ba 0x2062738021005e 0x2e620080f70649 0x2f61fb83f50025)) (q (w 0x121c3d98ad509c2 0x1dc37182391b86 0x20401580b90336 0x78c273852f16de) (w 0x7743f3830d097a 0x2421484510052 0xbc03080e50256 0x11bc62d40818042))) (q (q (w 0xac1ea822d0c9e 0x2a7c40086b9099a 0x370c3d98acf0d82 0xa40ee80a3097a) (w 0x1f9c2ac864108a2 0x20429c84cd0852 0x8403080e50256 0x4ec11c4081805e)) (q (w 0x8403084cd0102 0x41c1104081805e 0x2d407b84028173 0x9cc1938e24816b) (w 0x5c45a280230582 0x121c327872706ce 0x1adc23382390336 0x139c0ee87e70012)))) (q (q (q (w 0x1b0c02380210056 0x133401583d5045a 0x14f405a86b90042 0x1f9c320830d03c6) (w 0x8407283850ab2 0x20405180290256 0x84017806101ca 0x2d620d8534808f)) (q (w 0x10e2066c6b70471 0x394040841f008e 0x11e010802f00c2 0xb7c25383e9036d) (w 0x78c20083a3017e 0x61a040c103023e 0x198435b82390372 0x77405184bd08a2))) (q (q (w 0x11c45580291282 0x14f4017802100c2 0x167c25581b701ee 0x47c0818081070a) (w 0x1f9c18680e503c6 0xbc0108061083e 0x2fe01086608103 0x8c6b6860f0199)) (q (w 0x14ac20b8307064e 0x18c2a181050296 0x77405180e503c6 0x3363f3830d00ee) (w 0x1c941de82ab00c9 0x8e41bc87cd01cf 0x139c60d40f589a2 0x3341e6807301ea)))))) (q (q (q (q (q (w 0x250405184bd017e 0x1904455802908d6 0x24040819b008e 0x3942cf855f0fce) (w 0x840178061083e 0x370c07387b881eb 0x33435b83cd0472 0x22ac23581dd0146)) (q (w 0x3d4228845f0cc2 0x39425e855f0b3e 0x66c023841f0052 0x2401780610102) (w 0x4ac29c40cd8042 0xaa073c0290806 0x8e40c385850d72 0x12f422880e70d6e))) (q (q (w 0x25040ee80a301ca 0x20402388ab0052 0x334010802f00c2 0x18421c80e48057) (w 0xac0668021005e 0x2fc095854e8057 0x18407280470056 0x1ab2015c02f0042)) (q (w 0x2532023c29703d2 0xf417e40618ce6 0xbc01ec0e5005a 0x42c0db40818042) (w 0xbc010832a819b 0x39c2ae85e681cf 0x78c0408055003e 0x3fca040c02b0052)))) (q (q (q (w 0x17ac29c82df01ee 0x7a073c11f0206 0x8431e80f58a06 0x3de00c802f0052) (w 0x8a080c55f0745 0x12cc3268b4501de 0x1adc11c842b090e 0x1b040ee815d0022)) (q (w 0x15741e680a3099a 0x20c07381b7037e 0x78c08082df01ee 0xac01780290042) (w 0x2042f5811f0032 0xa0420040e78206 0x1f9c2ae822506d6 0x2401081e301ce))) (q (q (w 0x47c01f811f005e 0x175a01fc02f0042 0x7c23b84af008e 0xa401081e30bce) (w 0x148415b802b005e 0xa407a40478102 0x39e0178021008e 0xbc077c0210a05)) (q (w 0x2e8c05a40f5808e 0x3de19a8022816b 0x19342548101968a 0x55405a82df0966) (w 0x4c243838306f6 0x12c1708239017a 0x31c06586b70092 0x18c0ae852b079a))))) (q (q (q (q (w 0xac0f181b700e2 0x7740518521056e 0xfc0cd80770052 0x11c3f3830d0012) (w 0x3d40738021005e 0x33c149815880c7 0x182c06540b58092 0x2f400985bb05d2)) (q (w 0x14ec22b82df016a 0xadc01581e30256 0x66c03b80810a42 0x39c3f38009007e) (w 0xc340318107020a 0x2060178021008e 0x4c16f82e51c19 0x31c06580490096))) (q (q (w 0x41c04085430a56 0x1dc0738063020a 0x11c18687e70336 0x840f18521056e) (w 0xac01780290012 0x14ac2dc404b807e 0xc340f18543037e 0xa401582070fce)) (q (w 0xfc0cd8077099a 0x15743f3830d0012 0x18e010802f0096 0x8e4326830706e9) (w 0x7c35b84b301d6 0x27c29580230d82 0x28c015808b00da 0x157c16f802903ba)))) (q (q (q (w 0x1dc266841f0ab2 0xc34004803f0336 0xbc025855d0fce 0x40433640818042) (w 0x57425984870c9a 0x1adc11080710472 0xc3403b81dd003e 0x2f436080210fce)) (q (w 0x32c024814b05c2 0x18c1e68081018e 0x66c16f84cd00ee 0xc343f380a3083e) (w 0x12c2ae85590abe 0x2401081e3007e 0xfe015802f0052 0x19b2024c0690199))) (q (q (w 0x1adc21584b305d2 0x30c02480e90d82 0x156c30080830886 0x11c22580610aae) (w 0xb40c582fd0456 0xbc015803f01ca 0x2401081e30052 0xae07786490053)) (q (w 0x78c2f585b30bc9 0xb62ae8521056e 0xb43df85fd0d2d 0x240108521056e) (w 0x1792016c02b0aba 0xb40f3801b00fa 0x2401081e30aba 0x6e010803d0056))))))) (q (q (q (q (q (q (w 0xb601086630051 0x2de434686f30189 0x78c1a3855d0bca 0x5401580290042) (w 0xa200dc02d0036 0xae00d81e307e2 0x240f18d2f1ba5 0x26015801b0052)) (q (w 0x76c08d8a510ffd 0x5f40bd87fe8037 0x80c44c8d4b0036 0x251c11c81c502e6) (w 0x6e01081e30b86 0xa627b812f0a71 0x1022015c2b30045 0x28144c6402d87a2))) (q (q (w 0xf62068634805f 0x2a7201fc0431a4d 0x8a023c11d06ba 0x299c08780498a0e) (w 0xf4c2c382d304be 0x266c4d58935113e 0x1b0433089bf11ee 0x12e2b581c1061a)) (q (w 0xfe13982c1007d 0xfc283808b0211 0xe5c61c810f0d6e 0xbbc2b58065016e) (w 0x1ae40e0830d04ba 0x161c16940638096 0xc4d98899134a 0x2a0c2b581090916)))) (q (q (q (w 0x1dcc7fd874f1692 0x70418685250ea6 0xe01186030d6e 0x164c15c83eb0811) (w 0xf4c0a2839706c6 0xb741698be10b1e 0x249449f899b1122 0x3fec001898f131a)) (q (w 0x2a0c3b987910fa2 0x14943a7875313e6 0xc3403180230136 0xe025856b0382) (w 0x12e0458cf30931 0x6d424384511741 0x278a031c3a713aa 0x18c038c6e306a6))) (q (q (w 0x1f60b882730096 0x275459f84b91825 0x206011893502e2 0x2a0c56a8b4900e2) (w 0x8c04d8a670e9e 0x26ac266893500fa 0x70436086611336 0x387c1ae812680e3)) (q (w 0x23c71282ff023a 0x24bc090883d066a 0x9cc05b843b0d6e 0x5c440e89211552) (w 0x22c679407d805e 0x89c497883d2172 0x24dc13985850d6e 0x12c85c4083924e))))) (q (q (q (q (w 0x319a051c9d50c66 0xebc71282ff023a 0x18441838337067a 0x2d61cb81c10416) (w 0x43c428837711a5 0x22c049803f19e6 0x28c362816d016a 0x19405b86b715d2)) (q (w 0x1ae403e808304e6 0x1ae203ec07105de 0x159c1c2408380e2 0x121c09080e1107a) (w 0xf3409586b7125e 0x16144828551003e 0x207449089351552 0x574017846b02e2))) (q (q (w 0x3f0c497402f8136 0x402c13c40a3924e 0x6944d2894713aa 0x2b5435b81990146) (w 0x20c01781c90e9e 0x70403e80230136 0xe03880030c06 0xc004862d0081)) (q (w 0x389412340038382 0x2a74160835d07ae 0x7404b81cb021e 0x36c61c401d84e6) (w 0x7423f83650776 0x12d43b58241050a 0x2c1c5348be106aa 0x1e443cc89f30f06)))) (q (q (q (w 0x1adc1cb8995080e 0x263c46d8603016e 0x24941ea899b12ae 0x764ce85910b1a) (w 0x2cb401284ff0779 0x27cc50687831472 0xd548048cd90f22 0xc2414187dd17c2)) (q (w 0x26541558b2f061e 0x74011809b0d6e 0xf54482858d0b22 0x263c46d86b9133a) (w 0x77449f899b124a 0x7040388003131a 0x9cc02580628007 0x20200ec6c10dc6))) (q (q (w 0x2a0c56a8b490dc6 0x740118a670e9e 0x7607f81710d82 0x4c452c83210ff5) (w 0x141c025810f0272 0x2fec44f402f84e6 0x2a0c56a8a9f04de 0x299c329874f1fd6)) (q (w 0x278c1ea802f0046 0x1b0427a866112e6 0xc07f801d02e2 0x18e00484f4803b) (w 0x43c12c401d803a 0x20f41608fa30126 0x80413783b316d6 0xe5c139891d1242)))))) (q (q (q (q (q (w 0x158c4434071851a 0x247405b839700e2 0x118c22a4071925e 0x44c3918dc500ba) (w 0xc545a187b90f22 0x142c41e809103e2 0x221c100826f10c6 0x1c4011809b1fa6)) (q (w 0x1b1424386b9126e 0x247449a892f1552 0x180c49089291196 0x176001801d0d6e) (w 0x19dc038c10f0a0d 0x2dc06e839707aa 0xbbc0b881c100ca 0x126c0e9407d8d72))) (q (q (w 0xf5430884450742 0x1b140b686b90332 0x26c0d2894713aa 0x1740b8807d0046) (w 0x7435b86030382 0x188405b405d8006 0x181431e407d84e6 0x178c2f285b1186a)) (q (w 0x1040d7800709be 0x1adc02e81e30012 0x7600181c1003a 0x3cc0f7820110d9) (w 0x17649f89570382 0x2062b580710599 0x211c160810f0a25 0x804137886d0766)))) (q (q (q (w 0x27e43c889f30102 0x17405b8397051a 0x1ae44ce83d50d6e 0x266c36089570ede) (w 0x7449f89250006 0x3eec13788468107 0x8c04d82ab0a36 0x1ae44ce83d50106)) (q (w 0x24fc49289570ede 0x1b0435b899500ba 0xe00e80031336 0xdca00ec53109b1) (w 0x2a0c33b8343072e 0xf5403889ff0e9e 0x11c055405d82e2 0x23c17f8ae90d6e))) (q (q (w 0xcd413980b71c4a 0x15ac12e8c38808f 0x20e280803c80e3 0x19fc17982cf0489) (w 0xc5c2a38b030ee6 0x1d4c4f988f7098e 0x26c53386c11312 0x3c0c30180830046)) (q (w 0x23e02e81ec8107 0x26244f184c70809 0x8a049c09b0d82 0x3c0c0018093011e) (w 0xc07f8f090106 0x23e371827a8107 0x2c0c7a5846500ad 0x1d4c10583d1079e))))) (q (q (q (q (w 0xc8c2658c2d0c36 0x5c424c88571462 0x204011405791ee 0x18543c889f314ce) (w 0x9bc4b9889f07a6 0x25cc4ed84f500ae 0xc07f86c10c06 0x23a02bcf090106)) (q (w 0x18c02b40818452 0x17421240578cc2 0x274430181a50046 0xc49889970d6e) (w 0x5343ee408380ae 0x24e28583b7011f 0x349c54e83fd0d49 0x24a051c273012f))) (q (q (w 0x9cc051810f0256 0x2aa426382e70046 0x19fa049c935124e 0x1b32051c4c7048a) (w 0xf3c051831f05d6 0x2c0c3c8861507a2 0x2ef43a989f30b06 0x5c430189ff1812)) (q (w 0x22c01f40ab898e 0x121c0d28b830046 0x8a05ac1710c06 0x1adc4ea40bd807e) (w 0x131c055810f016a 0x26fc47b89731356 0x18dc08e80b48157 0x2af424e82ff1c4a)))) (q (q (q (w 0xadc4898bd904e6 0x1b5401183070636 0x34c36e85810a7e 0x2f446d58be105ce) (w 0x2c0c362816d098e 0x27fc4f987d10ea6 0x18541ea851c8187 0x27cc3c880c312b6)) (q (w 0x30e04980ab13fe 0x91c38682e51c49 0xd741e085a503ea 0x275c1e686a5051a) (w 0x141c69382c1153a 0x2d4011827300ba 0x2b0c0b884c705ce 0x2d6362816d0d6e))) (q (q (w 0xd740fa809f048d 0x349c54e803f0d4a 0x152c0d2802304e6 0x2b0c35b80b5134a) (w 0x180c0e080c3021e 0x1b140b6801f02e2 0x36aa049c0930156 0x21b46d983a1011e)) (q (w 0xc84575408f9336 0x1a941ae81f5048e 0x349c54e808b072e 0x9cc047812b007e) (w 0x25a047c9570d6e 0x8c139808f021e 0x26343b7833f05ce 0x15c00180931336)))))))) (q (q (q (q (q (q (q (w 0x9bc2b5408f8106 0xe5c34d850a8127 0x20f41378070812f 0x20c35c8097074a) (w 0x1c602b808f1242 0x1144285812b06d5 0x411418b83e315d6 0x20c0e080710046)) (q (w 0x23c35b892f090e 0x2cc1d9407180ae 0x2a74352828d07b2 0x25e1398d270582) (w 0x20f429e8093073d 0x12dc39184cb08a2 0xc5c01b87b90f9a 0x43c04b8023208a))) (q (q (w 0x2aa4497848700e2 0x70449089291196 0x23c35b80030106 0x108c12e407180ae) (w 0x15044728615189e 0x9cc02e86b915d2 0x15c04786b70106 0x226202ec07102e2)) (q (w 0x25f425e88770792 0x3c5c1af83a107a6 0x287c54889d51412 0x8c0d283170136) (w 0x27cc581879100ba 0x1adc04186030ea6 0x1760388057011e 0x8c045810f007d)))) (q (q (q (w 0x1745338a3113fe 0x25c011405d80e2 0x3894183816280e3 0x267446e83d50c9e) (w 0x25c35c81310272 0x26544cd892504e6 0x20442340938d6e 0x15ac36b899d1abe)) (q (w 0x6b440683cd07aa 0xaac01b8b2f0f3e 0x24c01183170136 0x24944cd89950ede) (w 0x17446d898f12ae 0x23c35b80030106 0x1adc4a3400380ae 0x180c03281a5006f))) (q (q (w 0xc02b891d127e 0x25cc2fe80608007 0x1043628aa520f6 0x7dc0e080070012) (w 0x414110400783e6 0xc02b800680bb 0xc00480410f5e 0x9cc00e803e8007)) (q (w 0x12fc2c885ce800f 0xfe2a28552803b 0x15e00e83990e3a 0xe641348ce51595) (w 0x142a94061873a 0x27e43cc8a69003a 0x10d4152876500c2 0x161ea81130222))))) (q (q (q (q (w 0x278a030c0571545 0xcd43728abd03ca 0x20e40080a28103 0x8a047c6ef0005) (w 0xb40414093807a 0x1bc75d402d8f22 0xc601e80310492 0x111c037cc7f09e9)) (q (w 0x2cfc32d4083874e 0xc2c0b08695005e 0x1b0427a89e3113e 0x20c12e80978382) (w 0x15fc047800301fe 0x10fc37285c08107 0x6d413340a38882 0x115c0b082d3203e))) (q (q (w 0x26fc47b89ab113e 0x278a055c6c109ea 0x227c26384471592 0x262405589ab13aa) (w 0xe9c04180ff0d82 0xc051857f011e 0x28e07e89d48107 0x25da037c3a700dd)) (q (w 0x24844b9895b04f2 0x1be047806e8157 0x1d74059c1b50045 0x26ac4ea89e308ae) (w 0xe9c36084f51312 0x2ac2d0806f01fe 0x23c00180830b4e 0x1be0e085030afe)))) (q (q (q (w 0x26aa041c6e50005 0x9743608097210e 0x20e04780ff0106 0x6d419a809f0b55) (w 0x130203bc07717be 0x28c51c8057004a 0x1e6c3bb875713f2 0x1c0c2df882d02d2)) (q (w 0xc3c184868b0c9a 0x2cfc04d8b2f060e 0x1fec02880770046 0x132406889131fd6) (w 0x17342e7853f097a 0x23dc4df86c909ea 0x1b9436089e307aa 0x2af40e84025874e))) (q (q (w 0x1c041cb83070d2a 0x1c9454f89f91412 0x943ee87d30f36 0x1b044f183d513aa) (w 0x14cc07c40258dca 0x72c087800680ef 0x1ee43cd87570102 0x1dc2be84830976)) (q (w 0x9cc0ae84510096 0xbe0e0802f036a 0x1e443e8805713f1 0x32425e84b7159e) (w 0xb7c05c887d009e 0x123403680670906 0x23dc4df8189195e 0x168c26b80de8097)))))) (q (q (q (q (q (w 0x3440c28491094a 0x72a006c7fb001a 0x1f740b48757000a 0x21f42a28a0f177e) (w 0x1c7424f84c300ba 0x1fc009836119ca 0x13bc2bc82df0c82 0x3402881890096)) (q (w 0xc1c18783091926 0x26c7dd8b2f1fd6 0x16440178023167e 0x26ac4f183d5004a) (w 0x1b0427a89bf11ee 0xe9c5ef86e50c06 0x23c037808301fe 0x2862002c2c70006))) (q (q (w 0x1463f862f0826 0x23c1d380030dca 0xb450682f2800b 0x276c59f809b062e) (w 0x8c47b89351356 0xe9c301803d0d82 0x19840318005011e 0x9cc2198ee8800b)) (q (w 0xc00286ae801b 0x4e0238022800b 0x9611d82f111dd 0x8a444f831d15e5) (w 0x2cfc04d8fbb1fd6 0x278c1ea802f0046 0x31fc2ff86e5089e 0x25cc27a83a70382)))) (q (q (q (w 0x278a017c6c1126a 0xc5c59783d50dca 0xf40118b3f0136 0x1b0449a802f13b6) (w 0x23c0028003074e 0x18c00186af0cc2 0xfca001c0030d5e 0xd1404240058b0e)) (q (w 0xc02a402f8046 0x11e114827a807b 0xa3a025c00321c1 0xd5c021404f82e2) (w 0x4e41388d630726 0x1adc07140438046 0xf40018a2f0382 0xf435c40518096))) (q (q (w 0x1460018051169a 0x1aba02ec1c101c5 0xf435b4067807a 0xf547fc900080df) (w 0x9bc306884e80ff 0xdfc28288970742 0xd2c227855d0bb6 0x9bc44b408192c6)) (q (w 0x193c30d8c37109e 0x121c00f8081082a 0x1b0c4c9896307aa 0x1b0c4c9807f1ff2) (w 0x13c1ea805b00ba 0x1bc02880030096 0x19c0018a2f007a 0x15c403c8c86807b))))) (q (q (q (q (w 0x1d3c4f98ad50fa2 0x9ac2d2404b8b0a 0x13e1c8839306ae 0xf6001803d2025) (w 0xf40048003145d 0xf60048a2e8007 0x200c2c586950659 0x10f4214844c80a3)) (q (w 0x187c521405d885e 0xbd46af82d704c6 0x178c5bd84e480cf 0x6e00d89a480df) (w 0x24c203ccf5b139d 0x249441e89371eb6 0xc6404a8f8c80ff 0xf6c4c940818712))) (q (q (w 0x24d419c89e28107 0x226440f8994810b 0x29cc31e408f93ae 0x133a04bc44f0c02) (w 0xafc011409f8492 0x2a605480228147 0x8a055c2ef0585 0x9cc01140b5857a)) (q (w 0x29605280228173 0x8a061caf50045 0x34a401140c584da 0x3266fe8022818f) (w 0x8a065cd890045 0xa3401140cd9b1e 0x3466e68022819f 0x8a069ce250045)))) (q (q (q (w 0x28ec01140db9d06 0x37e76b802281bb 0x8a071cab70045 0xbbc20740e58752) (w 0x3a61c5802281cf 0x8a075c2750045 0xbbc0af40ef824e 0x17e177805e81e7)) (q (w 0x8a044c0890045 0xbbc0e740f587ae 0x3fe10b802281fb 0x8a080c2a30045) (w 0xfbc011410399e6 0x41e73e8022820b 0x8a084c6db0045 0x2c4011410b9ba2))) (q (q (w 0x2de05b80228163 0x8a08dc3290045 0x1664011411d8486 0x4860d18022823f) (w 0x8a092cd1f0045 0xbbc21041279f46 0x45e08b80228253 0x1d2053c0a70045)) (q (w 0xcdc011407585de 0x4f66bb80228277 0x8a0a2c2c10045 0x11ec011407d80fa) (w 0x1e00380228293 0x8a0a5ce530045 0x34011404f809e 0xc60188022801b))))))) (q (q (q (q (q (q (w 0x102011c3450045 0x7c22740418012 0x1463498050829b 0x5da0a8c121018d) (w 0xc4544153955e 0x85408041558042 0x24c2080c1770412 0x13542254159847e)) (q (w 0x56e10e82870456 0x78c090815302dd 0x8f40124121814a 0x54e3578366804b) (w 0x3dc057415f9cc2 0x1ec42340af89be 0xe9c049407b932a 0x840018ec881ef))) (q (q (w 0x8dc2b48c4882c3 0x48c04341698266 0x189c5458f9282df 0x3c9a0b8c0210462) (w 0xc4465a870109d2 0xd9a047c995011e 0x1e645348bd10dde 0xf5436388bb0c2a)) (q (w 0x22bc45f88b5118a 0x1b8c01081550006 0x22aa0aac6b709b6 0x5b20b9c0210006) (w 0x230c5558093005e 0x55400188b5074e 0xb9c461402f8042 0x22fc45a84c7005e)))) (q (q (q (w 0xbe01081730006 0x57a049c0210005 0x22f435c88c507aa 0x22a445588bf116a) (w 0xbc0aa80210126 0x2b429f80f0805f 0x136404585390a7a 0x4dc05c80bd01f2)) (q (w 0x24e01784f50292 0x4dc1a883490239 0x47609185c481e3 0x136405c80f101a9) (w 0x3c0a011c023026e 0x33141a740938126 0x35649a86e313c6 0x22c26c83e70729))) (q (q (w 0x409c17882f304c6 0xc5c0168a0d01aa 0x1b1c263893511ee 0x24c01086c10cc2) (w 0x244206ac02f026e 0x21c64440f19f5a 0x9747b28a908293 0x17e20aac021160a)) (q (w 0x149c04340d581aa 0x57e09b808b1bb2 0x2cba06ac0d51311 0x1b944d683d51a56) (w 0x249c5988a3f0116 0x5220b9c0211282 0xc5c1ff8849012a 0x4544d64177934e))))) (q (q (q (q (w 0x12b41e9805114a6 0x5da08ac98d1126 0x4a418080a108a2 0x268c2448173022a) (w 0xbc49381370d8e 0x269c0108941062e 0x24e2fc809301aa 0x32c08f80431ba5)) (q (w 0x8409b8065041e 0x28fc021818e81ab 0x194049820f0196 0x3d9a08ac02f0042) (w 0x2f4427387d114fa 0x24fc62482911a46 0x28fc06a8889022a 0xbc09b820f0196))) (q (q (w 0x24c0108065123a 0x8403289450c0e 0x10e05480428197 0x1a64082407380e6) (w 0x45c06f80bd0d4a 0x4dc03986b70172 0x139c61180e880e7 0x4dc2908d231c3e)) (q (w 0x2f443e88a7d0086 0x6cc49b89250b0a 0x2c1465b81fc81ab 0x3a408f838702ba) (w 0x4dc29080211c3e 0x1abc35c80d50276 0xbc04980cb0366 0x2a434c8e1e8197)))) (q (q (q (w 0x4dc0658117017a 0x32e01780930a42 0x109c3e840d5945e 0x1b143b78dab13aa) (w 0xa641fe865c820b 0x41208ac0b9017a 0x1a642f485bd0542 0x48c1f28d910a92)) (q (w 0x17435781150266 0x35435b80b9022e 0x24c065816d005e 0x2a434c824680bb) (w 0x404a054c0bd0532 0x1e44c940cb8042 0x25404381570fba 0x55418083ff0a1a))) (q (q (w 0x32c18b86af0d72 0x24c0178021026e 0x24fa03cca2f00ba 0x3efc30740cb8d5e) (w 0x2ee05d81d70a4e 0x1adc4a386af127e 0x356010891d1f7a 0x93403f8cc500f5)) (q (w 0x21c3dc87dd101a 0x554180850d012a 0x1abc35b84c70d72 0x8406a8317026e) (w 0x1ee049805d005e 0x247203fc09d03c1 0xdc04ec0210176 0x3ef402e80930177)))))) (q (q (q (q (q (w 0x84065802f0042 0x85441e40cb8126 0x21c045809503be 0x5642858ca10fba) (w 0xc5c0b689350d06 0x1ec06584c7005e 0x5741d540d580ba 0x22c0ef81e10c8a)) (q (w 0x28343c18a350ca2 0x23dc81389d5005a 0x35435b83170d8a 0xbc0b686030126) (w 0x17403c807b0196 0xaac35b8fe0805b 0x941b483d100b2 0x17d43cd87771522))) (q (q (w 0x36ac340850b0fba 0xb40918549047e 0x180c049802f098e 0xc5c03d816d00f2) (w 0x41a2012c05d0196 0xbc012809300e6 0x16609b80a8805b 0xffc29384eb0c1d)) (q (w 0x121c002889b0602 0x1adc4cb89d12076 0x24c401089490d5e 0x1ce0c9807e80bb) (w 0x149c27580870a11 0x5b4010894907fe 0x24c012802d00ba 0x24c3574079805e)))) (q (q (q (w 0x226c2b482c880f7 0x274481d8487000a 0x1e403d89970d6e 0x24c401089490126) (w 0xb40178025015a 0x50c55a865080f3 0x1203fc3ff10a6 0x226c03d8997090e)) (q (w 0x274481d807f14a2 0x48c3ef88790d6e 0x1740b680790266 0x252449880ad005a) (w 0x24c0178021004a 0x9430389a2804b 0x224c1808596805b 0x26940268eeb186e))) (q (q (w 0x263435c89ad0d6e 0x249c01686af134e 0x9401780211282 0x2c5431f402d8126) (w 0x1ae44d6804d1412 0x17a42de83070542 0x364434c80d3134a 0x4cc09b88e10ada)) (q (w 0x249c08b80b90152 0xbc010894112b6 0xb60168093004a 0xc5c5048b150665) (w 0x1adc4d2851d005f 0x249c04986af131a 0x944a089a7005a 0x93c1c740258042))))) (q (q (q (q (w 0x1e441cb82630f06 0xc5c548824b05c6 0x10fc2d4402d8556 0xee42f186df0892) (w 0x84c2ce818100de 0x95c2eb85fa809b 0x4cc09e405d915e 0x1b4408383e500df)) (q (w 0x67408540798426 0x1ee290874b07ca 0x29a03fc4190341 0x1ec074807f0d72) (w 0x37403c86b700b6 0x148409b81b30e96 0x28bc809841521c2 0x58402a80250042))) (q (q (w 0x64234407f81f6 0xf92007c00f002a 0x87428b88371392 0x3b41e68dc8802b) (w 0x1e0c225855d0776 0x102c1f287910c46 0x5f41a683570836 0x3cc690839702ba)) (q (w 0x84c11182ed03b6 0x6cc09b90e1004a 0xc5c0b08055145e 0x84809807f082a) (w 0x1b0c04088568033 0xeec6a88aca8103 0x204427847d012a 0x2a443c88a0d0f06)))) (q (q (q (w 0xc5c21b8019077e 0x438409b81b30d5e 0x1545179013082a 0x58403f80250042) (w 0xc42b6400f801e 0x4cc0968137024a 0x9406e8109014a 0x30200cc00f0172)) (q (w 0x54018c93f0d6e 0xf14659407f83ae 0x414a040c2190dbe 0x20f42658095010e) (w 0xa740b14093862e 0x34c462830707aa 0x4e405c86b9013e 0x1b0471c80710262))) (q (q (w 0x2ab445f88a91156 0x8400180251186 0x18a40244071801e 0x227c377813707a6) (w 0x1b0407b84f5126a 0x1c403c800f00ca 0x132c197409f804a 0x2aa483d88e50d8a)) (q (w 0x1ae4054813702da 0x6404f86b7022e 0x66038800f00ca 0x640d4805920d1) (w 0x66007802500e2 0x16dc44083d30495 0x166451805d04de 0x1646ae82651069))))))))) (q (q (q (q (q (q (q (q (w 0x1abc18b8ed51166 0x22fc45488ab0d82 0x180c01288c3155a 0x640108003001e) (w 0x1abc05d893e80b3 0x198403f883f0996 0x6402c8021123a 0x21444f405d804a)) (q (w 0x19a038c0150602 0x2c0c0388feb00a6 0x1e0c5678a7d153e 0x1e443c98797141a) (w 0x13d418b89e31412 0x1eda033c6c1126a 0x3fac02984cb0c1e 0x19c371815b13aa))) (q (q (w 0xc5c36084f5126a 0x128c233804480cf 0x874022c43706ba 0x1adc49784870126) (w 0x2aa43578137124a 0x17403386b680e3 0x94007801900b2 0x87409b8044810b)) (q (w 0xf4c02390a4808b 0xbc01688e5079a 0x1dbc36288f713aa 0x180c00a804502da) (w 0x16402e806700e2 0x214012800f0032 0x39c08688c6805f 0x11e09482130562)))) (q (q (q (w 0x1e0c1318b690775 0x59c04a87911596 0x21444ca83d31a5a 0x8ec17140939132) (w 0x27e1558317005a 0x20cc44884cb0ba1 0xc5c049809f07a6 0xe541ec8618813f)) (q (w 0xd401988c71c12 0x88c07382ed0c46 0x4dc04f81290426 0x3c30180250d5e) (w 0xf4c02690a48067 0x2754307802d1336 0x1b14265809511ee 0xbc019816d20f6))) (q (q (w 0xc5c0338071010a 0x3c301802500ba 0x2772016c0590032 0x2cbc23683d5008e) (w 0x1adc29384eb2076 0x6a44c49069086e 0x16401689491262 0x3c01280210032)) (q (w 0x251c265809c801f 0x66010883f127e 0x25cc45786c50e95 0x3c012c0210006) (w 0xb60048aac801f 0xbe0108003001e 0x822019c03d001d 0x4740a085bd0436))))) (q (q (q (q (w 0xf60f189c90242 0x11e1198a5107c9 0x97202cc063001d 0x2a0c1de86c503fe) (w 0x6c1558b2d0ee2 0x367413180590d6e 0x574045806907ca 0xf41048a631966)) (q (w 0x11c020802102e2 0xbc01981e31392 0x30c092401b801e 0x42405c80a501b6) (w 0xb54020403d81ba 0x98c6ce405d801e 0x9741f28317152e 0x22c034839705f6))) (q (q (w 0x1b7c659808104b6 0x78c4e480470042 0xcc00d803d002a 0x19e02e800f005e) (w 0xf4010807f1239 0x18a475480fc80e3 0x1ae412e86c511ca 0x19c03885c902d6)) (q (w 0x5401e805d00b2 0x844e480470036 0xbc020800903c6 0x17c200dc00f0066) (w 0x104010803d8d8a 0x2a202ec01b001e 0x1e46ce841d0246 0x19e0f180b900ca)))) (q (q (q (w 0x2752038c0210f5d 0x41ec55488e518a6 0xd40ec86b90d8a 0x1a465e848904ee) (w 0x78c36f8cb30116 0x19c29380410012 0x3c017803300ba 0x6203fc0210036)) (q (w 0x21940fc86b7009a 0x21f200cc00f0042 0x136362907b040a 0x19c03f80590032) (w 0xbc019801b00ba 0x41a400780410012 0x219200cc00f0012 0x10200dc41d03f2))) (q (q (w 0x3e00780190c0a 0x6601080031da1 0x23141ea81531209 0x22d445588a91186) (w 0xbe35c80210006 0x3c10080338032 0x4e360801280b3 0x25c46186c1005d)) (q (w 0x84001800f155a 0xbc1148032805f 0x91c0fa80ea805f 0x3242988e3701a6) (w 0x51405e8299000e 0x10c405c800f0256 0xc01788c30067 0x1ae202ec1610042)))))) (q (q (q (q (q (w 0xc1c462814b000e 0x22ac454840b13f2 0x375a003c0b90042 0x6f42de407f86b6) (w 0x3ec41be80e30b36 0x32431e814506ae 0x1abc03e872b155a 0x6471b80b70d72)) (q (w 0x1e64534807f116a 0x2e402e85b7000e 0xbc41a88ab001e 0x1e010800302c2) (w 0x38e43c88a0d00e9 0x357402c85b71616 0x230c0178835000e 0x1e01080031156))) (q (q (w 0x3a00cc22f05b5 0x230c01980138026 0xbe010800302c2 0x1fc45a86af0299) (w 0x8d441a86c1155a 0x584461800f0026 0x16dc441879914d2 0x220445488ab005e)) (q (w 0x4e0108003000e 0x148a017c6af03d5 0x1b641cd85cd0e3a 0x29a43c88be1080e) (w 0x1e243c18309061e 0x22d401783bd14a6 0xaac7dd88350032 0x230c00786c11daa)))) (q (q (q (w 0x22041e988b71146 0x8400188a91156 0xaac01783bc8033 0x1e4436087831daa) (w 0x4c00c85b71106 0x230c003888107a6 0x8400188ab1152 0xe0108003005a)) (q (w 0xeca003c01d007d 0x2e40814013829e 0x66001800f014a 0x36b45cd8a0708b9) (w 0xeb45ef86470d1e 0x3d407280c50c62 0x51414c80f9002e 0x30c00683e5025a))) (q (q (w 0xc244800f0236 0x4c6ce400d8172 0x37c03b8539028a 0x187407f81370046) (w 0x2e400683a717be 0x15400180210032 0x145c1f2400d801e 0x4e091821500e6)) (q (w 0x168c2fb8d190af9 0x1cc1f2802909ee 0xc00981370692 0x154001848909ea) (w 0x5e18a88508027 0x667dd86ef204d 0x24d44f1885707aa 0x4c37280bf0d82))))) (q (q (q (q (w 0x1b8c07e4013801a 0x1441e9858713c6 0x24d44cd8629113e 0x3405f801d8d82) (w 0x15424480470026 0x522011cf030006 0xa604a83150992 0x4a405084510291)) (q (w 0x14c09b83150992 0x1b0427a8feb003a 0xc009800d017e 0xa006cf030046) (w 0x1444f14013802a 0x24d44cd889f02b6 0x272436084f5008e 0x340098003043a))) (q (q (w 0xf9403684fa8027 0x178c2b285e10702 0x16740c08129179e 0x56001800f0426) (w 0x37c0a280cf0765 0x15427a86ef026e 0x3400782a70042 0xf4c00c401d8006)) (q (w 0x215c00e8015113e 0x4c05f86c1126a 0x4dc27a4015801a 0x18a444f83d30092) (w 0x24d44a6805500f2 0x3400a80210d82 0x142c58540198006 0xc540b7401d907a)))) (q (q (q (w 0x7641e801d012a 0x3c109809709e9 0x278a006c00d0006 0x3eec02890270dc6) (w 0x215c006889f07a6 0x1b0449a894d1336 0x5400980210032 0x804102885e801b)) (q (w 0x31c0a888d101a2 0x3c0108e63020e 0x4e0f1800300de 0xc00780210201) (w 0xa9c00d40138026 0x4cc4e481db1892 0xc0f1800f0042 0x36031800c802b))) (q (q (w 0x5a402340198d5e 0x3435c401b8006 0x47c02183e48047 0xb60018137001a) (w 0x1b0c4e782a91325 0x278c677899a805f 0x404c011802f10ae 0xb418090e10042)) (q (w 0xc00c8a2f0366 0x130c1444033801a 0x12c42e78c8701ae 0x1f2c53481a71ece) (w 0x266c31481fd0e92 0xbc4df89e3113e 0xcc1df8023160a 0x438451781372006))))))) (q (q (q (q (q (q (w 0x3401080192026 0x20c44b402f8006 0x3aa43c18a9f0d86 0x16243e587910f26) (w 0xe5c18381fd13f2 0x1934027857702ba 0x1ec1f6808901d2 0xefc09b81b300b6)) (q (w 0x2d3c010901321c2 0x84c1a585db0d72 0xc35b801f029a 0xbc5178019001a) (w 0x2d3c0d084e3001e 0x53410983bf0d72 0x28bc0d984370032 0x1adc02d901321c2))) (q (q (w 0xc0078021005e 0x3435b401f801a 0x41ec2648330805f 0x2a94472876f1552) (w 0x45c0168065072e 0x7c00686b9016e 0x6400d8003001e 0x5d42438036805b)) (q (w 0x253c41f8fbf0b0a 0x1ae40108941127e 0xb400c801b001a 0x1e6c6a4801c8067) (w 0x121c2c281aa803b 0x24944978937107a 0x402c2718fc4806f 0x266c6778856807f)))) (q (q (q (w 0x7541ea803f120a 0x4fc4d24037806e 0xdc49389ad1092 0x6c01680330d6e) (w 0xb600c800d0d72 0x2aa47098a612149 0x48c09b83070ede 0x2a4066812706de)) (q (w 0x45c03280b90d6e 0xce001800f001a 0x3401080311239 0x24d448289368063) (w 0x15044be8004806f 0x3f2002c8a1133a 0x24144cd803f8c52 0xbc04c8037000a))) (q (q (w 0x97458280330062 0x8435c8019005a 0x532002c01f001a 0x1b14018816d0426) (w 0x1abc010894d00ca 0x3c00f800d000a 0x183c4ea402d8006 0x2aa418a80950d8a)) (q (w 0x41ec25e816d0ede 0x1e400d865f029a 0x1ae439586af0426 0x3c00680030d6e) (w 0xbe016801f000a 0x2a7c36283db011d 0x2aa4852878314fa 0x1e4c0b688e50ede))))) (q (q (q (q (w 0x2a420381370f22 0x1adc05b8117072e 0xbc12e802d0d5e 0x3c00f800d0d72) (w 0x2cd2018c0210006 0x15bc0b28495098a 0x20b47a9844b1b8a 0x1ad407087b90f9a)) (q (w 0x121c04a801d1f76 0x1fb441e850b1c86 0x2494443892f126e 0xb435b8929126a) (w 0x8435c802f04ba 0x4dc02285210062 0x34357814d0432 0x14001800f003e))) (q (q (w 0x5e00b8092803b 0x5c1558fbb0d7d 0x1adc0228137003a 0x97401680050d5e) (w 0x7c00686b9005e 0x1601880210006 0x1b140b3858b01f9 0x23943b78aa9214a)) (q (w 0x974018800502da 0x1ae435b86af005e 0xf2002c00d0042 0x6402080210036) (w 0x1b1407e4017800a 0x26412e8b0508a6 0x298c0ae86b90d6e 0x8400980170412)))) (q (q (q (w 0xc00c804103c6 0x102009c005001a 0x80400d804d00e2 0x4c00c80410012) (w 0x28ba00bc00f000a 0x240f180af00ce 0x3c00280030026 0x2474060893e8037)) (q (w 0x1a465e401d8042 0x107409186df1b4a 0x2aa4362803e803f 0x7c7c3857f0ede) (w 0x6c00e802304ba 0x4c35b8017002a 0x1400480410032 0x34001800f0042))) (q (q (w 0x161da8003804a 0xa004c6e70005 0x28c001400d8de2 0x4e1e38002801f) (w 0xa00ac1950005 0x63400140178322 0x6e1e580028033 0xa002c00502f1)) (q (w 0x1924001401d8de6 0x8e0158002803f 0xa012c0b50005 0x34dc001402b86b2) (w 0xbe6c68002805b 0xa018ca330005 0x171c00140339a5e 0xf60358002806f)))))) (q (q (q (q (q (w 0xa01fc27d0005 0x19bc001404196a6 0x11604680028087 0xa023c0b10005) (w 0x70c0014049828e 0x13602a801e8007 0x2dfa027c5851a11 0x2e443886a50ba6)) (q (w 0x11e360804680a3 0xe026800300a1 0x10c01c80ef1b21 0x2f7c30b80b3006e) (w 0x3c0118025074e 0xe02680030172 0x13400180470b79 0x83417b4003803e))) (q (q (w 0x98c1cb8b0c801f 0x8e0988031007a 0x963ab870b010d 0xc2418780570cc9) (w 0xc63c887d1000e 0x44413482ad05ed 0x3a01cc1130ed2 0xc3c66d876304d2)) (q (w 0x3c1cc8cd6801f 0xe400387dd0f36 0x28e406c8113061e 0x26c01889f30392) (w 0x182003c031141a 0x3e1b483df04fe 0x121c018c01d1335 0x14fc29d845107c6)))) (q (q (q (w 0x26fc47b871d0aa6 0x26c0e589f30fa2 0x10e00e86328073 0x278c4d5803906da) (w 0x27cc3c8874f153e 0xe6001809b0396 0xe2023c04b0061 0xc3c003887d0256)) (q (w 0x8433086030612 0x278c4d589bf11ee 0x3436089d50012 0x2baa01cc00309ea) (w 0xe45b88a59001e 0x26c0e589f30fa2 0x23dc01086610006 0x1b044f189ab137e))) (q (q (w 0x1654002400f8012 0x14fc02740058b0a 0x121c39180e1159e 0x14018c0310136) (w 0x1d0c08c8001004e 0x1c0878ce50e6e 0x26fc47b89e30c06 0x606c800313aa)) (q (w 0xbdc34e863b0e45 0x14ec13184e708a2 0x2b3c40783930a72 0xe5c1b1853f0eee) (w 0x2c6447f882d1046 0x1acc1ee80430e02 0x26ac001809b0002 0x608789d513c6))))) (q (q (q (q (w 0x26c00080470391 0x43c4f189ab0006 0x14ec22880308003 0x26ac02185cd0a7e) (w 0x26c01287dd13c6 0x2754007810f0002 0x1b2427a8661001a 0xc00480210d82)) (q (w 0x43c1318c908003 0x1c8c228802d0c3a 0x24418a87b90046 0x3f4c44f826f10ae) (w 0x278c4ea899b090e 0x1b0427a88f7137e 0x3400e83a7017e 0x24001809b0002))) (q (q (w 0x60318ed100aa 0x2b2002c45b0141 0x4dc043815f062e 0x32f401740078116) (w 0x3c2007c011007e 0x1ee43ee89ab098e 0x4dc51f80070d82 0x1984000800309ea)) (q (w 0x1402a40239312 0x13d409980150032 0x8c00b801907ca 0x282011c0630002) (w 0x7400581351bba 0xd405084f4804b 0x3c0c0148fea804f 0x4dc0508dd908a2)))) (q (q (q (w 0x2b6c00d4029808a 0x2dac5ef80ab0cb2 0x3c02f8041007a 0x28fc01480110056) (w 0xe9c0008003026e 0x13d4011800d003a 0x4cc01381e0801f 0x400e800f0016)) (q (w 0x4dc0028dd28017 0x13d400c8015002e 0xe52002c0010016 0x54050803b0026) (w 0x4dc00c80171ba6 0x13e40058001001f 0x160108063000a 0x4bc10e8cbd03c1))) (q (q (w 0x276a005c0110066 0x27544f188570aaa 0x1e003880d0ae6 0xe541c98b6b006d) (w 0x2b2c02a826317be 0x278c44f831507c2 0x2400386c11fd6 0x2c024808b1bb2)) (q (w 0xe9c09b8a3f008a 0x4002800d09ea 0x9427a40038006 0x12001c0010006) (w 0x18c00180010dbe 0x3c27a40038042 0x600f80010006 0x10b40004003887a)))))))) (q (q (w 0x1e2148000800b 0x7a004c4410001 0x1c60d400b8d92 0x254c00280090006) (w 0x7a001c00b0002 0xc4a982110d82 0xb0002 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h39 h59 h91 h95 h124 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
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
  have good : Claims4 f s2576518 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,Z792,Z1620,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z287,Z3940,Z287,Z287⟩,(R u18 Z974 18),Z1850,Z2898⟩,⟨⟨Z472,Z4019,Z472,Z472⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z648,Z4118,Z648,Z648⟩,(R u82 Z1331 82),Z2330,Z3582⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,Z814,(R u34 (R u1 Z1663 1) 34),Z2652⟩,⟨⟨Z331,Z3960,Z331,Z331⟩,Z1023,(R u98 Z1932 98),Z2947⟩,⟨⟨Z543,Z4052,Z543,Z543⟩,Z1201,Z2170,Z3335⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,Z1413,Z2362,Z3633⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3904,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1732 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z395,Z3978,Z395,Z395⟩,Z1065,(R u39 Z2015 39),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,Z1227,Z2224,Z3446⟩,⟨⟨Z724,(R Z4150 u124 124),Z724,Z724⟩,(R u125 Z1480 125),Z2381,Z3706⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3922,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R Z916 u66 66) 82),Z1799,Z2781⟩,⟨⟨(R u1 Z424 1),Z4000,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1113 82),(R Z2058 u103 103),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z621,Z4091,Z621,Z621⟩,Z1288,Z2262,Z3496⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4166,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1516,(R (R Z2484 u111 111) u128 128),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,Z796,(R (R Z1630 u31 31) u64 64),(R u59 Z2603 59)⟩,⟨⟨(R Z296 u66 66),Z3946,(R Z296 u66 66),(R Z296 u66 66)⟩,Z995,(R u39 Z1868 39),(R Z2908 u119 119)⟩,⟨⟨(R Z506 u66 66),Z4024,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1184,(R u34 Z2132 34),(R u125 Z3212 125)⟩,⟨⟨Z653,(R Z4122 u124 124),Z653,Z653⟩,(R u91 Z1370 91),Z2335,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,Z818,(R u98 (R u65 Z1689 65) 98),Z2665⟩,⟨⟨Z343,Z3965,Z343,Z343⟩,Z1037,(R u98 Z1943 98),(R u125 Z2957 125)⟩,⟨⟨Z547,Z4057,Z547,Z547⟩,Z1212,(R u59 Z2184 59),Z3351⟩,⟨⟨Z695,Z4138,Z695,Z695⟩,(R u91 Z1425 91),Z2367,Z3641⟩⟩,⟨⟨⟨Z184,Z3909,Z184,Z184⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),(R u125 Z2744 125)⟩,⟨⟨Z402,Z3982,Z402,Z402⟩,Z1076,(R u39 Z2020 39),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z595,Z4075,Z595,Z595⟩,Z1231,Z2233,Z3456⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4154,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u125 Z1493 125),Z2453,Z3738⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3927,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z941 u27 27),(R u34 Z1810 34),Z2794⟩,⟨⟨(R u65 Z437 65),Z4006,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1120 82),Z2065,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z630,Z4095,Z630,Z630⟩,(R u18 Z1299 18),(R Z2275 u124 124),Z3506⟩,⟨Z780,Z1529,Z2488,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,Z806,Z1646,Z2630⟩,⟨⟨Z308,Z3951,Z308,Z308⟩,(R u82 Z1000 82),(R Z1901 u103 103),Z2912⟩,⟨⟨Z513,Z4028,Z513,Z513⟩,Z1188,(R u98 Z2151 98),Z3318⟩,⟨⟨Z658,Z4126,Z658,Z658⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2343,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3895,(R u65 Z125 65),(R u65 Z125 65)⟩,Z822,(R u34 Z1714 34),Z2680⟩,⟨⟨Z353,Z3970,Z353,Z353⟩,Z1048,(R u98 Z1950 98),Z2966⟩,⟨⟨(R u91 Z554 91),Z4061,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1216,Z2205,Z3422⟩,⟨⟨Z715,Z4142,Z715,Z715⟩,Z1437,Z2371,Z3680⟩⟩,⟨⟨⟨Z194,Z3913,Z194,Z194⟩,(R u82 Z902 82),Z1746,Z2757⟩,⟨⟨Z406,Z3988,Z406,Z406⟩,(R u18 Z1087 18),Z2031,(R u59 Z3074 59)⟩,⟨⟨Z612,Z4081,Z612,Z612⟩,(R Z1259 u27 27),Z2241,Z3463⟩,⟨⟨Z752,Z4158,Z752,Z752⟩,Z1502,(R (R Z2460 u47 47) u64 64),Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3932,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u91 Z960 91),(R u98 Z1828 98),Z2802⟩,⟨⟨(R u65 Z446 65),Z4010,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1151 u31 31) u55 55),Z2093,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z634,(R Z4099 u124 124),Z634,Z634⟩,(R u18 Z1308 18),(R (R Z2299 u47 47) u61 61),Z3538⟩,⟨Z784,Z1541,Z2539,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3857,(R u65 Z32 65),(R u65 Z32 65)⟩,Z810,(R (R Z1655 u95 95) u128 128),(R Z2644 u123 123)⟩,⟨⟨(R u39 Z319 39),Z3956,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u82 Z1010 82),(R u34 Z1910 34),(R u59 Z2928 59)⟩,⟨⟨(R Z536 u27 27),(R Z4032 u124 124),(R Z536 u27 27),(R Z536 u27 27)⟩,Z1192,(R u98 Z2158 98),Z3325⟩,⟨⟨Z667,Z4130,Z667,Z667⟩,Z1406,Z2357,Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3899,(R u65 Z129 65),(R u65 Z129 65)⟩,Z828,(R u34 Z1720 34),Z2710⟩,⟨⟨Z386,Z3974,Z386,Z386⟩,Z1057,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2989⟩,⟨⟨(R u91 Z558 91),Z4065,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1223,(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨⟨Z720,Z4146,Z720,Z720⟩,(R (R Z1469 u31 31) u61 61),Z2377,Z3688⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3917,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z909 82),Z1781,Z2768⟩,⟨⟨(R u1 Z417 1),Z3996,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1103 82),Z2054,(R u59 Z3081 59)⟩,⟨⟨Z616,Z4085,Z616,Z616⟩,(R u91 Z1273 91),Z2253,Z3488⟩,⟨⟨(R Z772 u111 111),Z4162,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1509,Z2476,Z3762⟩⟩,⟨⟨⟨Z276,Z3936,Z276,Z276⟩,Z966,(R u98 Z1838 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),(R Z4014 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1158,Z2106,Z3196⟩,⟨⟨Z643,Z4114,Z643,Z643⟩,(R u82 Z1323 82),(R u125 Z2319 125),Z3553⟩,⟨Z788,Z1548,(R u34 (R u18 Z2561 18) 34),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,Z793,Z1623,Z2594⟩,⟨⟨Z288,Z3942,Z288,Z288⟩,(R u18 Z981 18),Z1852,Z2901⟩,⟨⟨Z486,Z4020,Z486,Z486⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z650,Z4119,Z650,Z650⟩,(R u82 Z1332 82),Z2331,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,(R u34 (R u1 Z1666 1) 34),Z2653⟩,⟨⟨Z332,Z3961,Z332,Z332⟩,Z1025,(R u98 Z1936 98),Z2948⟩,⟨⟨(R u91 Z544 91),Z4054,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1202,(R u59 Z2173 59),Z3337⟩,⟨⟨Z679,Z4135,Z679,Z679⟩,(R Z1418 u27 27),Z2363,Z3635⟩⟩,⟨⟨⟨Z172,Z3905,Z172,Z172⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z399,(R Z3979 u124 124),Z399,Z399⟩,Z1072,(R u39 Z2016 39),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z588,Z4072,Z588,Z588⟩,Z1228,Z2228,Z3447⟩,⟨⟨Z735,Z4151,Z735,Z735⟩,(R u125 Z1482 125),Z2435,Z3726⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3924,(R u65 Z225 65),(R u65 Z225 65)⟩,Z917,(R u34 Z1800 34),Z2782⟩,⟨⟨(R u1 Z426 1),Z4002,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1114 82),(R Z2059 u103 103),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z622,Z4092,Z622,Z622⟩,(R u18 Z1290 18),Z2267,Z3498⟩,⟨⟨Z777,(R Z4167 u124 124),Z777,Z777⟩,Z1525,(R (R Z2485 u111 111) u128 128),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z797,(R (R Z1631 u31 31) u64 64),(R u59 Z2614 59)⟩,⟨⟨Z300,Z3947,Z300,Z300⟩,(R u82 Z997 82),Z1877,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4025,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1185,(R u34 Z2137 34),(R u125 Z3213 125)⟩,⟨⟨Z654,Z4123,Z654,Z654⟩,(R u91 Z1375 91),Z2339,Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,Z819,(R u98 (R u65 Z1692 65) 98),Z2670⟩,⟨⟨(R Z348 u103 103),Z3966,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1038,(R u98 Z1944 98),Z2958⟩,⟨⟨(R u91 Z548 91),Z4058,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1213,(R u59 Z2186 59),Z3375⟩,⟨⟨Z701,(R Z4139 u124 124),Z701,Z701⟩,(R u91 Z1426 91),Z2368,Z3644⟩⟩,⟨⟨⟨Z185,Z3910,Z185,Z185⟩,(R u18 Z891 18),(R u98 Z1740 98),(R Z2749 u119 119)⟩,⟨⟨Z403,Z3985,Z403,Z403⟩,(R u18 Z1077 18),(R u39 Z2021 39),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z606,Z4076,Z606,Z606⟩,Z1234,Z2235,Z3458⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4155,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R Z1494 u95 95),(R (R Z2456 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3929,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u91 Z948 91),(R u34 Z1813 34),Z2795⟩,⟨⟨(R u65 Z440 65),Z4007,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1121 82),Z2083,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z631,Z4096,Z631,Z631⟩,(R u18 Z1302 18),Z2276,Z3508⟩,⟨Z781,Z1538,Z2512,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,Z807,Z1649,Z2636⟩,⟨⟨(R u39 Z309 39),Z3952,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1007 82),(R Z1904 u103 103),(R u59 Z2915 59)⟩,⟨⟨Z517,Z4029,Z517,Z517⟩,Z1189,(R u98 Z2152 98),Z3319⟩,⟨⟨Z659,Z4127,Z659,Z659⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2344,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,Z823,(R u34 Z1715 34),(R Z2697 u124 124)⟩,⟨⟨Z357,Z3971,Z357,Z357⟩,Z1051,Z1955,Z2972⟩,⟨⟨(R u91 Z555 91),Z4062,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1217,Z2211,Z3424⟩,⟨⟨Z716,Z4143,Z716,Z716⟩,(R Z1446 u124 124),Z2374,Z3682⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3914,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z903 82),(R u39 Z1753 39),Z2761⟩,⟨⟨(R u1 Z408 1),Z3991,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1088 18),Z2051,(R u59 Z3075 59)⟩,⟨⟨Z613,Z4082,Z613,Z613⟩,(R u91 Z1262 91),Z2242,Z3464⟩,⟨⟨Z755,Z4159,Z755,Z755⟩,Z1503,(R Z2461 u64 64),Z3759⟩⟩,⟨⟨⟨Z244,Z3933,Z244,Z244⟩,(R u91 Z961 91),(R u98 Z1829 98),Z2804⟩,⟨⟨(R u65 Z447 65),Z4011,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1153 u31 31) u55 55),Z2094,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z637,(R Z4100 u124 124),Z637,Z637⟩,(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3540⟩,⟨Z785,Z1542,(R u34 (R u18 Z2551 18) 34),Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3860,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z811,(R (R Z1656 u95 95) u128 128),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u39 Z320 39),Z3957,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1011 82),(R u34 Z1918 34),Z2932⟩,⟨⟨Z539,Z4033,Z539,Z539⟩,Z1197,(R u98 Z2160 98),Z3327⟩,⟨⟨Z668,(R Z4131 u124 124),Z668,Z668⟩,Z1407,Z2358,Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3900,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z2719⟩,⟨⟨Z388,Z3975,Z388,Z388⟩,Z1059,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3013 u124 124)⟩,⟨⟨Z560,Z4066,Z560,Z560⟩,Z1224,(R (R Z2221 u111 111) u123 123),Z3434⟩,⟨⟨Z721,Z4147,Z721,Z721⟩,(R (R Z1470 u31 31) u61 61),Z2378,Z3697⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3918,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z910 82),Z1792,Z2776⟩,⟨⟨(R u1 Z420 1),Z3997,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1107 82),Z2055,Z3085⟩,⟨⟨Z617,Z4086,Z617,Z617⟩,(R u91 Z1274 91),Z2254,Z3489⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R Z4163 u124 124),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1510,Z2479,Z3763⟩⟩,⟨⟨⟨Z281,Z3937,Z281,Z281⟩,Z970,(R u98 Z1839 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z455,Z4015,Z455,Z455⟩,Z1161,Z2112,Z3197⟩,⟨⟨Z645,Z4115,Z645,Z645⟩,(R u82 Z1325 82),(R u125 Z2321 125),Z3559⟩,⟨Z789,Z1551,(R u98 (R u82 Z2577 82) 98),Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3828,(R u1 Z11 1),(R u1 Z11 1)⟩,Z794,(R (R Z1628 u31 31) u64 64),(R u59 Z2596 59)⟩,⟨⟨Z293,Z3943,Z293,Z293⟩,(R u18 Z983 18),Z1860,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z497,Z4021,Z497,Z497⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),(R u125 Z3208 125)⟩,⟨⟨Z651,Z4120,Z651,Z651⟩,Z1337,Z2332,Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,Z816,(R u34 (R u1 Z1668 1) 34),Z2654⟩,⟨⟨Z334,Z3962,Z334,Z334⟩,Z1027,(R u98 Z1938 98),(R u125 Z2955 125)⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,Z1210,(R u59 Z2178 59),Z3339⟩,⟨⟨Z680,Z4136,Z680,Z680⟩,(R u91 Z1421 91),Z2364,Z3637⟩⟩,⟨⟨⟨Z174,Z3907,Z174,Z174⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),(R u125 Z2731 125)⟩,⟨⟨Z400,Z3980,Z400,Z400⟩,Z1074,(R u39 Z2018 39),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z590,Z4073,Z590,Z590⟩,Z1229,Z2229,Z3451⟩,⟨⟨(R Z746 u47 47),Z4152,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1490,Z2446,Z3733⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3925,(R u65 Z226 65),(R u65 Z226 65)⟩,Z924,(R u34 Z1802 34),Z2783⟩,⟨⟨Z429,Z4004,Z429,Z429⟩,(R u82 Z1115 82),(R Z2060 u103 103),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z625,Z4093,Z625,Z625⟩,(R u18 Z1293 18),(R Z2270 u124 124),Z3500⟩,⟨Z778,Z1527,(R (R Z2486 u111 111) u128 128),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,Z804,Z1643,Z2623⟩,⟨⟨Z305,Z3948,Z305,Z305⟩,(R u82 Z998 82),Z1887,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4026,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1186,(R u98 Z2145 98),(R Z3229 u128 128)⟩,⟨⟨Z656,Z4124,Z656,Z656⟩,(R u91 Z1381 91),Z2341,Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,Z820,(R u98 (R u65 Z1694 65) 98),Z2671⟩,⟨⟨(R Z349 u103 103),Z3967,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1039,(R u98 Z1948 98),(R Z2962 u123 123)⟩,⟨⟨(R u91 Z550 91),Z4059,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1214,(R u59 Z2190 59),Z3399⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,(R u91 Z1428 91),Z2369,Z3651⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3911,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),Z2753⟩,⟨⟨Z404,Z3986,Z404,Z404⟩,(R u18 Z1081 18),Z2027,(R u59 (R Z3042 u27 27) 59)⟩,⟨⟨Z607,(R Z4077 u124 124),Z607,Z607⟩,Z1235,Z2236,Z3460⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R Z4156 u124 124),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1500,(R (R Z2458 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3930,(R u65 Z233 65),(R u65 Z233 65)⟩,Z950,(R u98 Z1826 98),Z2800⟩,⟨⟨(R u65 Z441 65),Z4008,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1126,Z2088,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z632,Z4097,Z632,Z632⟩,(R u18 Z1303 18),Z2285,Z3517⟩,⟨Z782,Z1539,Z2525,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3855,(R u65 Z30 65),(R u65 Z30 65)⟩,Z808,(R Z1653 u95 95),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u39 Z310 39),Z3954,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1008 82),Z1905,(R u59 Z2916 59)⟩,⟨⟨Z519,Z4030,Z519,Z519⟩,Z1190,(R u98 Z2154 98),Z3321⟩,⟨⟨Z660,Z4128,Z660,Z660⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2345,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3897,(R u65 Z127 65),(R u65 Z127 65)⟩,Z824,(R u34 Z1716 34),(R Z2699 u124 124)⟩,⟨⟨Z377,Z3972,Z377,Z377⟩,Z1052,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2977⟩,⟨⟨Z556,(R Z4063 u124 124),Z556,Z556⟩,Z1218,(R (R Z2217 u111 111) u123 123),Z3427⟩,⟨⟨Z718,Z4144,Z718,Z718⟩,Z1447,Z2375,Z3684⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3915,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z906 82),Z1770,Z2762⟩,⟨⟨(R u1 Z414 1),Z3992,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1094 18),Z2052,(R u59 Z3079 59)⟩,⟨⟨Z614,Z4083,Z614,Z614⟩,(R u91 Z1264 91),Z2247,Z3465⟩,⟨⟨Z761,(R Z4160 u124 124),Z761,Z761⟩,Z1504,Z2472,Z3760⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3934,(R Z270 u2 2),(R Z270 u2 2)⟩,Z962,(R u98 Z1836 98),Z2805⟩,⟨⟨(R u65 Z449 65),Z4012,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1154 u31 31) u55 55),Z2102,(R u125 Z3175 125)⟩,⟨⟨Z638,Z4101,Z638,Z638⟩,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3542⟩,⟨Z786,Z1545,(R u34 (R u18 Z2557 18) 34),Z3808⟩⟩⟩,⟨⟨⟨⟨Z88,Z3861,Z88,Z88⟩,Z812,(R (R Z1657 u95 95) u128 128),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z328,Z3958,Z328,Z328⟩,(R u82 Z1012 82),(R u34 Z1922 34),(R Z2937 u61 61)⟩,⟨⟨(R u91 Z541 91),Z4050,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1198,(R u98 Z2161 98),Z3328⟩,⟨⟨Z669,Z4132,Z669,Z669⟩,Z1411,Z2359,Z3620⟩⟩,⟨⟨⟨Z146,Z3902,Z146,Z146⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1730 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z389,Z3976,Z389,Z389⟩,Z1063,Z2011,(R Z3015 u124 124)⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,Z1225,(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨⟨Z722,Z4148,Z722,Z722⟩,(R (R Z1471 u31 31) u61 61),Z2379,Z3703⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3919,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z912 82),(R Z1794 u103 103),Z2778⟩,⟨⟨(R u1 Z421 1),Z3998,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1108 82),Z2056,Z3091⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,(R u91 Z1277 91),Z2256,Z3493⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4164,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1513,(R (R Z2482 u111 111) u128 128),Z3764⟩⟩,⟨⟨⟨Z282,(R Z3938 u124 124),Z282,Z282⟩,(R u18 Z971 18),(R u98 Z1840 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z459,Z4016,Z459,Z459⟩,Z1167,Z2115,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z646,Z4116,Z646,Z646⟩,(R u82 Z1328 82),(R Z2324 u111 111),Z3560⟩,⟨Z790,Z1606,(R u98 (R u82 Z2583 82) 98),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3829,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z795,(R (R Z1629 u31 31) u64 64),(R u59 Z2602 59)⟩,⟨⟨(R Z295 u66 66),Z3945,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z985 18),(R u39 Z1866 39),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z498,Z4023,Z498,Z498⟩,Z1182,(R u34 Z2126 34),(R u125 Z3211 125)⟩,⟨⟨Z652,Z4121,Z652,Z652⟩,(R u91 Z1369 91),Z2333,Z3594⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,Z817,(R u34 (R u1 Z1669 1) 34),Z2664⟩,⟨⟨Z340,Z3963,Z340,Z340⟩,Z1032,(R u98 Z1942 98),(R u125 Z2956 125)⟩,⟨⟨(R u91 Z546 91),Z4056,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1211,(R u59 Z2180 59),Z3341⟩,⟨⟨Z694,Z4137,Z694,Z694⟩,(R u91 Z1423 91),Z2365,Z3639⟩⟩,⟨⟨⟨Z176,Z3908,Z176,Z176⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),Z2733⟩,⟨⟨Z401,Z3981,Z401,Z401⟩,Z1075,(R u39 Z2019 39),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z591,Z4074,Z591,Z591⟩,Z1230,Z2230,Z3452⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4153,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u125 Z1492 125),Z2450,Z3735⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3926,(R u65 Z227 65),(R u65 Z227 65)⟩,Z936,(R u34 Z1803 34),Z2793⟩,⟨⟨(R u65 Z434 65),Z4005,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1119 82),Z2064,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z628,Z4094,Z628,Z628⟩,(R u18 Z1297 18),(R Z2273 u124 124),Z3505⟩,⟨Z779,Z1528,(R Z2487 u128 128),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,Z805,Z1644,Z2624⟩,⟨⟨(R u39 Z307 39),Z3950,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z999 82),(R Z1900 u103 103),(R Z2911 u128 128)⟩,⟨⟨Z512,Z4027,Z512,Z512⟩,Z1187,(R u98 Z2148 98),Z3317⟩,⟨⟨Z657,Z4125,Z657,Z657⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2342,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,Z821,(R u98 (R u65 Z1695 65) 98),Z2679⟩,⟨⟨(R Z352 u103 103),Z3968,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1043,(R u98 Z1949 98),Z2965⟩,⟨⟨Z551,Z4060,Z551,Z551⟩,Z1215,Z2198,Z3403⟩,⟨⟨Z704,Z4141,Z704,Z704⟩,Z1432,Z2370,Z3661⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3912,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),Z2755⟩,⟨⟨Z405,Z3987,Z405,Z405⟩,(R u18 Z1083 18),Z2028,(R u59 Z3073 59)⟩,⟨⟨Z610,Z4078,Z610,Z610⟩,Z1254,Z2240,Z3462⟩,⟨⟨Z751,Z4157,Z751,Z751⟩,Z1501,(R (R Z2459 u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3931,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u91 Z952 91),(R u98 Z1827 98),Z2801⟩,⟨⟨(R u65 Z443 65),Z4009,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1129,Z2091,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z633,Z4098,Z633,Z633⟩,(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3536⟩,⟨Z783,Z1540,Z2537,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3856,(R u65 Z31 65),(R u65 Z31 65)⟩,Z809,(R (R Z1654 u95 95) u128 128),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u39 Z318 39),Z3955,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1009 82),(R u34 Z1906 34),Z2922⟩,⟨⟨Z530,Z4031,Z530,Z530⟩,Z1191,(R u98 Z2157 98),Z3323⟩,⟨⟨Z664,Z4129,Z664,Z664⟩,Z1394,Z2356,Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3898,(R u65 Z128 65),(R u65 Z128 65)⟩,Z825,(R u34 Z1719 34),Z2700⟩,⟨⟨Z385,Z3973,Z385,Z385⟩,Z1053,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2978⟩,⟨⟨(R u91 Z557 91),Z4064,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1222,(R Z2218 u111 111),Z3428⟩,⟨⟨Z719,Z4145,Z719,Z719⟩,Z1455,Z2376,Z3686⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3916 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z907 82),Z1780,Z2767⟩,⟨⟨(R u1 Z415 1),Z3995,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1095 18),Z2053,(R u59 Z3080 59)⟩,⟨⟨Z615,Z4084,Z615,Z615⟩,(R u91 Z1265 91),Z2250,Z3467⟩,⟨⟨(R Z771 u95 95),Z4161,(R Z771 u95 95),(R Z771 u95 95)⟩,Z1507,Z2474,Z3761⟩⟩,⟨⟨⟨Z275,Z3935,Z275,Z275⟩,(R u91 Z963 91),(R u98 Z1837 98),Z2859⟩,⟨⟨(R u65 Z450 65),(R Z4013 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1155 u31 31) u55 55),Z2103,Z3177⟩,⟨⟨Z639,Z4102,Z639,Z639⟩,(R u82 Z1322 82),Z2309,Z3543⟩,⟨Z787,Z1546,(R u34 (R u18 Z2560 18) 34),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,Z813,Z1659,Z2647⟩,⟨⟨Z329,(R Z3959 u124 124),Z329,Z329⟩,Z1021,(R u34 Z1924 34),(R u125 Z2945 125)⟩,⟨⟨Z542,Z4051,Z542,Z542⟩,Z1200,Z2166,Z3331⟩,⟨⟨Z670,Z4133,Z670,Z670⟩,Z1412,Z2361,Z3632⟩⟩,⟨⟨⟨Z159,Z3903,Z159,Z159⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1731 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z392,Z3977,Z392,Z392⟩,Z1064,(R u39 Z2013 39),(R Z3017 u124 124)⟩,⟨⟨Z567,Z4069,Z567,Z567⟩,Z1226,Z2223,Z3445⟩,⟨⟨Z723,(R Z4149 u124 124),Z723,Z723⟩,(R (R Z1473 u31 31) u61 61),Z2380,Z3704⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3921,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z914 82),(R Z1795 u103 103),Z2779⟩,⟨⟨(R u1 Z423 1),Z3999,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1109 82),Z2057,(R Z3097 u64 64)⟩,⟨⟨Z620,Z4090,Z620,Z620⟩,Z1286,Z2258,Z3495⟩,⟨⟨(R (R Z775 u95 95) u111 111),(R Z4165 u124 124),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1515,(R Z2483 u111 111),Z3765⟩⟩,⟨⟨⟨Z283,Z3939,Z283,Z283⟩,(R u18 Z972 18),(R u98 Z1841 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z460,Z4018,Z460,Z460⟩,(R (R Z1177 u95 95) u119 119),Z2117,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z647,Z4117,Z647,Z647⟩,(R u82 Z1329 82),Z2329,Z3561⟩,⟨Z791,Z1617,(R u98 (R u82 Z2586 82) 98),Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
