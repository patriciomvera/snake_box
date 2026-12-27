import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2576214 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603487262) (lf 155655) (lf 155655)) (lf 1026919682631073954) (lf 98531217785703672605851654) (lf 132507057660081)) (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8707709976289488486540) (lf 113813011087502) (lf 8389566557)) (node (node (lf 14161436819) (lf 133054732320846) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 1540278906820018198) (lf 3424567)) (node (lf 1286173) (lf 103916399648923) (lf 1585320401323098192) (lf 3195253))) (node (node (node (lf 4764803079) (lf 133051511095326) (lf 4764803079) (lf 4764803079)) (lf 8486322024707362447522) (lf 7047094345) (lf 1099011914909499570)) (node (node (lf 43432789794823) (lf 117660227125306) (lf 43432789794823) (lf 43432789794823)) (lf 96218677297294) (lf 123709085573321) (lf 3260675)) (node (node (lf 47832446984211) (lf 131956428636256) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 66526963769417) (lf 3260741)) (node (lf 1288046537603203086) (lf 106115557187757) (lf 958565) (lf 86871082516496))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 58829174300683) (lf 2040039)) (node (node (lf 113811198697607) (lf 15369502784) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 47834460741651) (lf 3522833)) (node (node (lf 118209782210711) (lf 136354877866086) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558569) (lf 136904298930329) (lf 3277139)) (node (lf 15100780697) (lf 1441187618913452080) (lf 62129454243913) (lf 138548129792016))) (node (node (node (lf 110512261243017) (lf 11677491246) (lf 110512261243017) (lf 110512261243017)) (lf 837765199679471754) (lf 15906513101) (lf 13872496542763149099064)) (node (node (lf 3422724115) (lf 868419) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 6241820693) (lf 3326245)) (node (lf 32437673615371) (lf 106115288703129) (lf 53332555767837) (lf 3359079)) (node (lf 811043) (lf 1859779) (lf 7181459499) (lf 133051108442136)))) (node (node (node (node (lf 1335431) (lf 102265185058846) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 113812943986823) (lf 132506722107568)) (node (node (lf 918828891648401546) (lf 12214640694) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417102) (lf 62128917192783) (lf 139104664527037)) (node (node (lf 46731190542357) (lf 14362124374) (lf 46731190542357) (lf 46731190542357)) (lf 93091568025198314593337364) (lf 14430134423) (lf 3277117)) (node (lf 33537051025421) (lf 103366643826842) (lf 193520556769360) (lf 3252619))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 7047028745) (lf 112434676543674628493180980)) (node (node (lf 113809185431691) (lf 126456320278586) (lf 113809185431691) (lf 113809185431691)) (lf 35737416622097) (lf 123709085573265) (lf 3350935)) (node (node (lf 47832446984199) (lf 868453) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501828630) (lf 119311441764505) (lf 3211591)) (node (lf 10671595673) (lf 139100906021045) (lf 2007269) (lf 102264245534736))) (node (node (node (lf 22541666230281) (lf 1335402) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123400) (lf 13893197963) (lf 1990871)) (node (node (lf 1187857) (lf 133053792796736) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 16309199059) (lf 3522841)) (node (node (lf 7896026205551422750854) (lf 16643981418) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136281) (lf 9150562459341049888920) (lf 3473751)) (node (lf 12953264273) (lf 106115557171377) (lf 108807751456828358694338600) (lf 100065759117336))) (node (node (node (lf 1812062219) (lf 123156980039726) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 1695823) (lf 16712114361)) (node (node (lf 5570224147) (lf 16241279043) (lf 5570224147) (lf 5570224147)) (lf 102816485367955) (lf 16443416787) (lf 3244331)) (node (lf 102814874558611) (lf 136902151184553) (lf 15101305045) (lf 3539303)) (node (lf 1859747) (lf 1679561) (lf 139104396091597) (lf 95667980976156)))) (node (node (node (node (lf 1597579) (lf 113260301500446) (lf 1597579) (lf 1597579)) (lf 100617059377319) (lf 118211393151111) (lf 7852679251)) (node (node (lf 17043571204107) (lf 131953610063926) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510351) (lf 53331750395921) (lf 139104597409980)) (node (node (lf 954862087519248530) (lf 131955757547606) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154611) (lf 66526426882133) (lf 3440961)) (node (lf 14832607389) (lf 1548349) (lf 63229100089443) (lf 3473785))) (node (node (node (lf 10134560903) (lf 12483584058) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 13490512009) (lf 139104933028053)) (node (node (lf 96217938927759) (lf 136351925076026) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446957) (lf 132505178579089) (lf 3547567)) (node (node (lf 87421443301511) (lf 16242221170) (lf 87421443301511) (lf 87421443301511)) (lf 12416639155) (lf 136903762043081) (lf 3342667)) (node (lf 10671562897) (lf 139101174472885) (lf 1612345848116297766) (lf 113259361976336))) (node (node (node (lf 84122371432583) (lf 16241680498) (lf 84122371432583) (lf 84122371432583)) (lf 90068884532266470469812234) (lf 7315497035) (lf 1761463)) (node (node (lf 10035389090457605750796) (lf 13826023502) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106114751733905) (lf 16309182611) (lf 3440927)) (node (node (lf 10330573028832560988168) (lf 138554572243056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 66524279021593) (lf 14832722075) (lf 3318163)) (node (lf 864778000343957648) (lf 1597507) (lf 136905372803241) (lf 13087473688))) (node (node (node (lf 11476770955) (lf 11677810734) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 1504246261309030414) (lf 1121530463204868280)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 133603213598867) (lf 16443482325) (lf 3506479)) (node (lf 102815008776339) (lf 9150449853405433594008) (lf 14832803997) (lf 3342701)) (node (lf 1417379) (lf 1876181) (lf 1135037413527748780) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 15369224222) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 1646665) (lf 16443662547)) (node (node (lf 43433863553039) (lf 105565599039546) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688294) (lf 101553901283135817486237712) (lf 3162371)) (node (node (lf 47830836387863) (lf 15033213024) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 66526426882121) (lf 3547567)) (node (lf 1288046537603203086) (lf 35738221912093) (lf 1089996469384528034) (lf 3219847))) (node (node (node (lf 11208351879) (lf 13825064995) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 15638012041) (lf 9150688575524852891828)) (node (node (lf 113810124955787) (lf 113262583201856) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783085) (lf 132506252353681) (lf 3293449)) (node (node (lf 118207768879239) (lf 16913309820) (lf 118207768879239) (lf 118207768879239)) (lf 828762948696850582) (lf 123709622493337) (lf 3490127)) (node (lf 15100797073) (lf 139100905906333) (lf 15503777959) (lf 9664544784))) (node (node (node (lf 110511187370119) (lf 16912769148) (lf 110511187370119) (lf 110511187370119)) (lf 102816082649227) (lf 14832738507) (lf 66527500640313)) (node (node (lf 14027202705) (lf 15033983072) (lf 14027202705) (lf 14027202705)) (lf 8855234388183685070992) (lf 7852433491) (lf 3178789)) (node (lf 1269787) (lf 106115288719513) (lf 14765605018) (lf 3490145)) (node (lf 1008911880117485712) (lf 811075) (lf 7315742819) (lf 15369175064))) (node (node (node (lf 13624270987) (lf 138550143057966) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 114363102478534) (lf 942187)) (node (node (lf 12013723795) (lf 13825253454) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 48934106488855) (lf 3309875)) (node (lf 12550660251) (lf 4094124083) (lf 139103322218709) (lf 3457393)) (node (lf 1876137) (lf 56630687899719) (lf 1657386792527724592) (lf 131951865233436))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940039198) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 98531217821732469624815622) (lf 132506990739664)) (node (node (lf 24740957888523) (lf 113261912113206) (lf 24740957888523) (lf 24740957888523)) (lf 1433647) (lf 1712209) (lf 8389566525)) (node (node (lf 7748434236364146507923) (lf 136353267253326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852204085) (lf 14564384979) (lf 3473719)) (node (lf 15944730714125) (lf 103916399583387) (lf 1585320401323098192) (lf 3277173))) (node (node (node (lf 1543626759) (lf 136350046027806) (lf 1543626759) (lf 1543626759)) (lf 8486322021408760414342) (lf 5436416009) (lf 2007157)) (node (node (lf 43433863667727) (lf 123157785346106) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 132505178595529) (lf 3285391)) (node (node (lf 30238650327047) (lf 133055940280416) (lf 30238650327047) (lf 30238650327047)) (lf 31339772698647) (lf 66526963769369) (lf 3293509)) (node (lf 10671579287) (lf 106115557187741) (lf 1876195) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 12175328511995280900106) (lf 2040023)) (node (node (lf 113811198828687) (lf 126456722931776) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 63227757748243) (lf 3326229)) (node (node (lf 7896026205551489900690) (lf 138553901154406) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 35737953558553) (lf 136903761928345) (lf 3342675)) (node (lf 12953297041) (lf 175926223011896) (lf 66527500755017) (lf 86871619387416))) (node (node (node (lf 900812294115631238) (lf 13087653934) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 15906611405) (lf 1693419987324829752)) (node (node (lf 5570207763) (lf 1597546) (lf 5570207763) (lf 5570207763)) (lf 63225878470707) (lf 7852433429) (lf 3211559)) (node (lf 10404224881745549475850) (lf 136902151184565) (lf 53332555702301) (lf 3424615)) (node (lf 1368227) (lf 696397) (lf 7181262891) (lf 136349643374616)))) (node (node (node (node (lf 1597575) (lf 105563719991326) (lf 1597575) (lf 1597575)) (lf 56628003266567) (lf 118210990497927) (lf 1085497268139327664)) (node (node (lf 918828892453707914) (lf 15369420854) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899384334) (lf 53331750412305) (lf 139104664395965)) (node (node (lf 10182981059645284720658) (lf 15369683030) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12416622771) (lf 972895731106496662) (lf 3350935)) (node (lf 51131384569877) (lf 103366643761306) (lf 15101305049) (lf 3375481))) (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 2751782921) (lf 14027399367) (lf 139104933028083)) (node (node (lf 87420906365063) (lf 12483117114) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446959) (lf 132505178595473) (lf 3449251)) (node (node (lf 87421443301523) (lf 1876074) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501730326) (lf 123709622509769) (lf 3293511)) (node (lf 10671595665) (lf 103916399599773) (lf 1892455) (lf 105562780467216))) (node (node (node (lf 40133852274697) (lf 16107044899) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 927853687049044106) (lf 1990839)) (node (node (lf 26939175854089) (lf 136352327729216) (lf 26939175854089) (lf 26939175854089)) (lf 106114751766673) (lf 14295916691) (lf 3244315)) (node (node (lf 1253401) (lf 16912449642) (lf 1253401) (lf 1253401)) (lf 66524816023605) (lf 9150593986187843141784) (lf 3490135)) (node (lf 15100747921) (lf 12953559217) (lf 132506789404873) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 11677769774) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 44535523106831) (lf 16712016057)) (node (node (lf 3422773267) (lf 16241942642) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 14295916693) (lf 3359023)) (node (lf 10537361555) (lf 136902151184537) (lf 15101305037) (lf 3211625)) (node (lf 434217) (lf 1745097) (lf 139104396091565) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 117658348077086) (lf 1335443) (lf 1335443)) (lf 96218610196615) (lf 127007486173319) (lf 7852679219)) (node (node (lf 17043571204103) (lf 133053121708086) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 62128917192777) (lf 139104597278908)) (node (node (lf 1237015) (lf 133055269191766) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 53332287348809) (lf 3473729)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 106994141370980030466244642) (lf 3506553))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 3825541129) (lf 14564335817) (lf 139104933028021)) (node (node (lf 113810124972175) (lf 138550948364346) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 132506252353737) (lf 3383707)) (node (node (lf 100615985504407) (lf 16643981413) (lf 100615985504407) (lf 100615985504407)) (lf 100617327796375) (lf 119311441666201) (lf 3359055)) (node (lf 12953313433) (lf 139101174472877) (lf 1612345848116068390) (lf 117657408552976))) (node (node (node (lf 92918464454791) (lf 16643981347) (lf 92918464454791) (lf 92918464454791)) (lf 102816082665643) (lf 6241787981) (lf 1117025763931635894)) (node (node (lf 10035389090457605750792) (lf 14362001475) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607913) (lf 8929188018558074372242) (lf 3473695)) (node (node (lf 12416393367) (lf 136355683172466) (lf 12416393367) (lf 12416393367)) (lf 106115288719541) (lf 14161633435) (lf 3375457)) (node (lf 1008893188419813520) (lf 581699) (lf 132506789159081) (lf 113259898847256))) (node (node (node (lf 13624254603) (lf 131953073193006) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 1504245711217672206) (lf 1024115)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 16443416725) (lf 3522863)) (node (lf 10671579283) (lf 9150418326558640242840) (lf 16980353229) (lf 3285391)) (node (lf 1482915) (lf 1026937276964864194) (lf 1974385) (lf 117658213859356)))) (node (node (node (node (lf 1006706695) (lf 126454441230366) (lf 1006706695) (lf 1006706695)) (lf 127005338427527) (lf 5436416071) (lf 16443662515)) (node (node (lf 25840603750411) (lf 12482797626) (lf 25840603750411) (lf 25840603750411)) (lf 792729753094504590) (lf 123709085573325) (lf 3187075)) (node (node (lf 47832447000599) (lf 15369764960) (lf 47832447000599) (lf 47832447000599)) (lf 16443220149) (lf 66526426882073) (lf 3178821)) (node (lf 157232243359766) (lf 68723839311901) (lf 827491) (lf 3416479))) (node (node (node (lf 13355835527) (lf 13825761358) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 8560262142083443769480) (lf 9298262528114529304756)) (node (node (lf 113811198697611) (lf 117660629778496) (lf 113811198697611) (lf 113811198697611)) (lf 97318524526737) (lf 8855378520966094717072) (lf 3326217)) (node (node (lf 118208171532435) (lf 15435907174) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 136903762026649) (lf 3539279)) (node (lf 15101075615) (lf 7084401006900703232156) (lf 1044962122311188646) (lf 131951059927056))) (node (node (node (lf 92919001391241) (lf 100067235512366) (lf 92919001391241) (lf 92919001391241)) (lf 837765199746654370) (lf 15906480331) (lf 1693419988130267224)) (node (node (lf 7674638247921714299016) (lf 1876163) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320592) (lf 6241853525) (lf 3195173)) (node (lf 17044376608787) (lf 136902151184567) (lf 120960373571738) (lf 3514795)) (node (lf 319523) (lf 1630403) (lf 7315742795) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 936862535504150670) (lf 942139)) (node (node (lf 14161207443) (lf 126457662455886) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 1540279456911474758) (lf 3326259)) (node (lf 12550627475) (lf 4094124059) (lf 139103322218701) (lf 3482023)) (node (lf 1482925) (lf 56630687948871) (lf 1657386792259289136) (lf 133051376877596))))) (node (node (node (node (node (lf 1138823) (lf 95668115193886) (lf 1138823) (lf 1138823)) (lf 30239724216359) (lf 118211393167559) (lf 132506990739632)) (node (node (lf 42333143965709) (lf 117659958689846) (lf 42333143965709) (lf 42333143965709)) (lf 26941189316623) (lf 53331750412365) (lf 8389369917)) (node (node (lf 15944596496403) (lf 138552290541646) (lf 15944596496403) (lf 15944596496403)) (lf 4094074901) (lf 14430134471) (lf 3506487)) (node (lf 33537051025429) (lf 102816351084699) (lf 193520556802136) (lf 3309941))) (node (node (node (lf 2617368583) (lf 138549069316126) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 7047159881) (lf 66528306159701)) (node (node (lf 87420906365067) (lf 12483076154) (lf 87420906365067) (lf 87420906365067)) (lf 35737416622125) (lf 114912858284177) (lf 3293443)) (node (node (lf 47830836371463) (lf 136354475212896) (lf 47830836371463) (lf 47830836371463)) (lf 30239992635415) (lf 123709622509781) (lf 3342661)) (node (lf 10671579279) (lf 139101174472891) (lf 1908965) (lf 95667175669776))) (node (node (node (lf 1122313) (lf 15436374118) (lf 1122313) (lf 1122313)) (lf 15637881001) (lf 13893214411) (lf 2039991)) (node (node (lf 6420178585566483398790) (lf 12885770304) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751783057) (lf 12470512450370236071954) (lf 3424537)) (node (node (lf 7896026202252887867526) (lf 16107044970) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524816023607) (lf 9150593986187843240136) (lf 3359063)) (node (lf 15100780689) (lf 175926223011888) (lf 66527500754985) (lf 10939990040))) (node (node (node (lf 1138699) (lf 113261375242286) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 14832738445) (lf 16712114409)) (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 92487031319405306755432466) (lf 14564368595) (lf 3309863)) (node (lf 102815008792731) (lf 136901614280857) (lf 68725987057693) (lf 3457383)) (node (lf 1400995) (lf 11953940565911115726914) (lf 1941613) (lf 138548666662936)))) (node (node (node (node (lf 1204363) (lf 10603749406) (lf 1204363) (lf 1204363)) (lf 88858040197222780681601030) (lf 127007083520135) (lf 1990771)) (node (node (lf 918828892453732493) (lf 126456051843126) (lf 918828892453732493) (lf 918828892453732493)) (lf 1360112928808026126) (lf 62127843434513) (lf 139104127525053)) (node (node (lf 954848893111279762) (lf 126458199326806) (lf 954848893111279762) (lf 954848893111279762)) (lf 12685058227) (lf 1777753) (lf 3375425)) (node (lf 10478020865789331144716) (lf 846779546229620890) (lf 15101305041) (lf 3424633))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 14564270279) (lf 139104664576213)) (node (node (lf 96216999387271) (lf 131953878499386) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688721) (lf 132506252353741) (lf 3482023)) (node (node (lf 100615582834835) (lf 16107044965) (lf 100615582834835) (lf 100615582834835)) (lf 1396146124410372118) (lf 136904298930391) (lf 3342663)) (node (lf 12953313437) (lf 139100906021037) (lf 57731273252903) (lf 9664225296))) (node (node (node (lf 9740205152083120300038) (lf 16107462768) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 58827026571307) (lf 1679437) (lf 1892567)) (node (node (lf 44533509398543) (lf 138551351017536) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607917) (lf 16309215443) (lf 3391773)) (node (node (lf 48929945346057) (lf 133057014022256) (lf 48929945346057) (lf 48929945346057)) (lf 66524816023593) (lf 14832787659) (lf 3539287)) (node (lf 15101075609) (lf 12953526449) (lf 132506789404841) (lf 105563317338136))) (node (node (node (lf 2885902347) (lf 15369355310) (lf 2885902347) (lf 2885902347)) (lf 4094009357) (lf 1504246261309063238) (lf 136905641238745)) (node (node (lf 5570256915) (lf 16643981379) (lf 5570256915) (lf 5570256915)) (lf 102816619585683) (lf 14832836821) (lf 3440943)) (node (lf 102814874558603) (lf 136901614182553) (lf 16980386013) (lf 3309929)) (node (lf 10773348927599370633250) (lf 1876169) (lf 139104127393965) (lf 102265050841116)))) (node (node (node (node (lf 1597587) (lf 123155906297886) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 7896134315035445444742) (lf 7718330451)) (node (node (lf 25840603766799) (lf 136351656640566) (lf 25840603766799) (lf 25840603766799)) (lf 96218744414351) (lf 53331750363153) (lf 139104060407996)) (node (node (lf 17044108140563) (lf 136353804124246) (lf 17044108140563) (lf 17044108140563)) (lf 12416622741) (lf 66526963769431) (lf 3506497)) (node (lf 1302559) (lf 68723839311931) (lf 1035953273856082082) (lf 3539321))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 15638077641) (lf 139104664330421)) (node (node (lf 113811198713999) (lf 12885450816) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446953) (lf 123709085524113) (lf 3178761)) (node (node (lf 118208171548823) (lf 16644874360) (lf 118208171548823) (lf 118208171548823)) (lf 12282388647) (lf 136903762043033) (lf 3440975)) (node (lf 15100797081) (lf 139101174472861) (lf 1612345298024710182) (lf 123154966773776))) (node (node (node (lf 110510650499207) (lf 16644333688) (lf 110510650499207) (lf 110510650499207)) (lf 96218878664843) (lf 7315628109) (lf 2039929)) (node (node (lf 9731956873) (lf 14362894422) (lf 9731956873) (lf 9731956873)) (lf 132503030800529) (lf 1744981) (lf 3490079)) (node (node (lf 14564139161) (lf 138554706460786) (lf 14564139161) (lf 14564139161)) (lf 101717107974297) (lf 14765670602) (lf 3440993)) (node (lf 1008911880251736216) (lf 614467) (lf 136904835670185) (lf 117657945423896))) (node (node (node (lf 10403045515) (lf 133052584837166) (lf 10403045515) (lf 10403045515)) (lf 11611234445) (lf 114912858300559) (lf 1024107)) (node (node (lf 14161191059) (lf 117661569302606) (lf 14161191059) (lf 14161191059)) (lf 8929043885775664726162) (lf 9003002018649834406036) (lf 3162419)) (node (lf 102815008776331) (lf 9150449853405433495704) (lf 14832738461) (lf 3375473)) (node (lf 1417385) (lf 1630279) (lf 1657386792527921232) (lf 123155772080156)))) (node (node (node (node (lf 1543577607) (lf 10604068894) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 7047028807) (lf 134706483585203)) (node (node (lf 43432789794827) (lf 13087752250) (lf 43432789794827) (lf 43432789794827)) (lf 96768768688270) (lf 132505178595533) (lf 3195139)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 16443154581) (lf 66526963769429) (lf 3195205)) (node (lf 157232243359758) (lf 95509714816837451367415836) (lf 860261) (lf 3383707))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 1663051) (lf 9298276040562678857908)) (node (node (lf 96217938911367) (lf 123158187999296) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849709) (lf 1728595) (lf 3457297)) (node (node (lf 100615985488007) (lf 131956831289446) (lf 100615985488007) (lf 100615985488007)) (lf 35737953558581) (lf 136904298930377) (lf 3211601)) (node (lf 10537345169) (lf 9298023808193998979228) (lf 1908841) (lf 133050571571216))) (node (node (node (lf 110511187435657) (lf 102266258800686) (lf 110511187435657) (lf 110511187435657)) (lf 783720904639398026) (lf 13758980237) (lf 1693419988130267192)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 7852466261) (lf 3260709)) (node (lf 17044376608779) (lf 101717107875993) (lf 14094516378) (lf 3539297)) (node (lf 352291) (lf 1663171) (lf 7315742763) (lf 10201415704))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 114363102478478) (lf 876603)) (node (node (lf 12013756563) (lf 13825294414) (lf 12013756563) (lf 12013756563)) (lf 4094074931) (lf 1540279456911474710) (lf 3424565)) (node (lf 12550627467) (lf 3959840795) (lf 9298167940976408625308) (lf 3506545)) (node (lf 1876141) (lf 47834057990151) (lf 132507057856721) (lf 136349911810076))))) (node (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 127007486189767) (lf 132506990543024)) (node (node (lf 918820095555379338) (lf 123157516910646) (lf 918820095555379338) (lf 918820095555379338)) (lf 1360113478899417126) (lf 53331750412361) (lf 139104664527069)) (node (node (lf 29139004497941) (lf 123159664394326) (lf 29139004497941) (lf 29139004497941)) (lf 7852236853) (lf 118211661586583) (lf 3522871)) (node (lf 51129237069845) (lf 103366643826858) (lf 193520556802128) (lf 3342709))) (node (node (node (lf 4764852231) (lf 11677319203) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 5973286921) (lf 66528306159669)) (node (node (lf 96216999387275) (lf 15369453626) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622121) (lf 132506252353743) (lf 3326211)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828646) (lf 136903762043093) (lf 3162439)) (node (lf 87421510402190) (lf 103916399665309) (lf 1941733) (lf 100065222246416))) (node (node (node (lf 13745036271623) (lf 868387) (lf 13745036271623) (lf 13745036271623)) (lf 15637749897) (lf 13758980235) (lf 1990887)) (node (node (lf 7600842263877932630150) (lf 131954281152576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132504104607919) (lf 14430150867) (lf 3490073)) (node (node (lf 7896026205551489900678) (lf 16241279082) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136297) (lf 9150593986187843240088) (lf 3424599)) (node (lf 15101075613) (lf 175926222979120) (lf 108807456308923179341512744) (lf 95667712540696))) (node (node (node (lf 1812045835) (lf 117659421818926) (lf 1812045835) (lf 1812045835)) (lf 3020251149) (lf 15906480269) (lf 16712114393)) (node (node (lf 3422740499) (lf 16107724912) (lf 3422740499) (lf 3422740499)) (lf 102816619602099) (lf 14832804051) (lf 3326247)) (node (lf 10671595675) (lf 106115288604825) (lf 12839492372788570325020) (lf 3506535)) (node (lf 1466531) (lf 1679555) (lf 110016824868412175078228012) (lf 86871887822876)))) (node (node (node (node (lf 1335435) (lf 13087522846) (lf 1335435) (lf 1335435)) (lf 88859811084653856798556166) (lf 127008023109831) (lf 7852679267)) (node (node (lf 1171471) (lf 12214681654) (lf 1171471) (lf 1171471)) (lf 97318524510375) (lf 62128917192781) (lf 139104597410012)) (node (node (lf 954862087250813074) (lf 14362165334) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170901) (lf 53332287348821) (lf 3408193)) (node (lf 14832345243) (lf 102816283967642) (lf 123709823844560) (lf 3449251))) (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (lf 3288670217) (lf 15638012103) (lf 139104664576181)) (node (node (lf 113809185431687) (lf 133053390143546) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 123709085556881) (lf 3514795)) (node (node (lf 118207768879251) (lf 16241279077) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957927) (lf 123709622509721) (lf 3162443)) (node (lf 15100797085) (lf 139100906021021) (lf 1612345848116297798) (lf 13087408144))) (node (node (node (lf 9740205152083657170950) (lf 16241279011) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 58827026554891) (lf 6241755211) (lf 1892535)) (node (node (lf 10035244958226898321416) (lf 13825065027) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132503030833297) (lf 14430134419) (lf 3359007)) (node (node (lf 10330573028832560988180) (lf 136355548954736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 66524816023577) (lf 14832787611) (lf 3244381)) (node (lf 15101075601) (lf 106115490054320) (lf 136905372803273) (lf 10201096216))) (node (node (node (lf 5033385995) (lf 126455514972206) (lf 5033385995) (lf 5033385995)) (lf 7315234829) (lf 1504246261309063182) (lf 136905641238713)) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 16443449557) (lf 3457327)) (node (lf 12550643867) (lf 9150449853405433594024) (lf 16980353237) (lf 3244397)) (node (lf 1384611) (lf 1745101) (lf 1080994217999302828) (lf 105563585773596)))) (node (node (node (node (lf 873787397950750854) (lf 10604027934) (lf 873787397950750854) (lf 873787397950750854)) (lf 100616656707719) (lf 8486466154191170060422) (lf 7718199347)) (node (node (lf 43432789811215) (lf 138550679928886) (lf 43432789811215) (lf 43432789811215)) (lf 792729753094504590) (lf 62128917192721) (lf 1139544861982818492)) (node (node (lf 30238650343447) (lf 138552827412566) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 53332287348761) (lf 3522881)) (node (lf 17044242358287) (lf 35738221977629) (lf 8929260084949279064226) (lf 3187075))) (node (node (node (lf 10134610055) (lf 1597603) (lf 10134610055) (lf 10134610055)) (lf 7046766601) (lf 15638143177) (lf 9298276040563618513076)) (node (node (lf 96217938911371) (lf 13087801408) (lf 96217938911371) (lf 96217938911371)) (lf 62126769446929) (lf 132505178546321) (lf 3211529)) (node (node (lf 100615582834823) (lf 16912449637) (lf 100615582834823) (lf 100615582834823)) (lf 12282388631) (lf 136904298930389) (lf 3457359)) (node (lf 12953313425) (lf 139100905971869) (lf 128108608413863) (lf 126453501706256))) (node (node (node (lf 92919001325703) (lf 16912449571) (lf 92919001325703) (lf 92919001325703)) (lf 102815948431499) (lf 14027432139) (lf 66528306077753)) (node (node (lf 11879456911) (lf 15033172035) (lf 11879456911) (lf 11879456911)) (lf 132504104607889) (lf 6241820755) (lf 3522847)) (node (node (lf 7969822186296669536392) (lf 138555109113976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 14765670554) (lf 3473761)) (node (lf 1008911880251736208) (lf 680003) (lf 9150634525732254580904) (lf 123155503644696))) (node (node (node (lf 11476787339) (lf 136351119769646) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 113813078204559) (lf 1024059)) (node (node (lf 10403111059) (lf 123159127523406) (lf 10403111059) (lf 10403111059)) (lf 8929061901273685835922) (lf 1761367) (lf 3277107)) (node (lf 10671579275) (lf 1531963) (lf 16980353181) (lf 3441009)) (node (lf 1482921) (lf 47834058006599) (lf 1657386792527921200) (lf 10469851164)))) (node (node (node (node (lf 2617319431) (lf 131951999451166) (lf 2617319431) (lf 2617319431)) (lf 6715398561535624495238) (lf 4899528713) (lf 16309182643)) (node (node (lf 25840603750407) (lf 113262180548666) (lf 25840603750407) (lf 25840603750407)) (lf 96768768655502) (lf 114912858316945) (lf 3227907)) (node (node (lf 47830836371475) (lf 15033253984) (lf 47830836371475) (lf 47830836371475)) (lf 9002857885867424759956) (lf 53332287332377) (lf 3227973)) (node (lf 157232243326990) (lf 106115557187765) (lf 893029) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 58829174317131) (lf 2040051)) (node (node (lf 113810124955783) (lf 12885729344) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783081) (lf 63227757764691) (lf 3490065)) (node (node (lf 118208171532423) (lf 133056342933606) (lf 118208171532423) (lf 118208171532423)) (lf 66524279136309) (lf 123709622395033) (lf 3162451)) (node (lf 12953297049) (lf 1581121) (lf 66528037642343) (lf 136349106503696))) (node (node (node (lf 110512261177481) (lf 105564793733166) (lf 110512261177481) (lf 110512261177481)) (lf 837764100167843978) (lf 14832771277) (lf 1693419988130136120)) (node (node (lf 1812111379) (lf 15436636262) (lf 1812111379) (lf 1812111379)) (lf 8855301943827363070096) (lf 7852499029) (lf 3309861)) (node (lf 32437673631771) (lf 136901614297241) (lf 1810525) (lf 3342691)) (node (lf 417827) (lf 1728707) (lf 7181459531) (lf 131951596797976))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 114363102445710) (lf 2072701)) (node (node (lf 14161240211) (lf 131955220676686) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 1540279456911376406) (lf 3359031)) (node (lf 6862900449933387776138) (lf 103916399648939) (lf 1843297) (lf 3539313)) (node (lf 1876149) (lf 98530627489893313900199942) (lf 132507057856689) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25663da82ad10d1 0x217a2cfc59f0bcd 0x1eaa4adc2ad056e 0x256e4ad87a50556) (w 0x16ba4aec48908d9 0x16c24afc3d307b2 0xfca4b0c1db03c2 0x10ac23e49638866)) (q (w 0x256c2fd49658902 0x25a604a828892cf 0x1b3a3b0c79d0ec1 0x25ae38686cf8f3a) (w 0x1d8c4b6c78f0dd9 0x24742df892492df 0x25ce3ce870c92e3 0x1c5a4bac0f70711))) (q (q (w 0x25e61e389778d62 0x1b541e386af0e29 0x25f63c7878c92f7 0x260632e897f8e22) (w 0x1e3c3bb4983878e 0x1ac43ca47778f1a 0xfca4c2c6d70cbe 0x1e7437549878a66)) (q (w 0x262e367878a9313 0x1e344c6c78f0ea9 0x197c4c8c589131f 0x26562df865a9327) (w 0x67c4cbc6cf0ea5 0x1e2a4cdc5891333 0x1e3432f499d8f3a 0x1e743a9478d8d56)))) (q (q (q (w 0x26864cb8588933f 0x1e824d1c7610f15 0x1b7a4d2c81f092e 0xf940f687230ea2) (w 0x197c4bf83c6934f 0x1d9635687649353 0x1bfa375c9730dd5 0x262c0cd499d933a)) (q (w 0x11fc22b89629357 0x26be3ce8774935b 0x127e24f84a507e5 0x1dba36bc6b10dad) (w 0xf942f3871f0f12 0x1afe3ad86be8bcf 0xe2a3b7c209050d 0x26243ba49b18496))) (q (q (w 0x26d615583c69367 0x26de377877b0da5 0x12024dcc4970b11 0x16fc4b349ad935a) (w 0x79c178801692cf 0x1bd63cb86f49377 0xc9a0a0c141034d 0x1ddc2fb49bd868a)) (q (w 0x26dc0ce49bf8cc6 0x270e08b819e9383 0x271613982770d21 0x271e45e856d1199) (w 0x272635686ef0515 0x67a4e5c19f0da6 0x22ca4e6c3c512d6 0x8024e7c8cd0746))))) (q (q (q (q (w 0xebc44c49d186c2 0x5a4e7c9cf076a 0x1d624e9c8d5107e 0x275e38a89d58eb6) (w 0x276e1e289d98b0e 0x1ce24eec77b0e6d 0x277e37887398eb6 0x161a4f0c6ab0e01)) (q (w 0x23cc00b49e3932e 0x20d400b49e590b2 0x236400b4835916e 0x20c400b48439086) (w 0x12841f94831913a 0x15e41f949e78ad6 0xd9c4e849e98af6 0x15cc222855893a3))) (q (q (w 0x14a6294898693d7 0x1bba4c3c9d70789 0x272438946ef8d5a 0x27b624d83f29393) (w 0x27be008801502fd 0x27c61ee83df0aa9 0xcaa4f9c79d0dfd 0x25fc32f49f5933a)) (q (w 0x27e64bb83c493ef 0xcac4fdc9f30e19 0x27fe357870493fb 0x1a3a500c6d50656) (w 0x1d1a501c5a70b52 0x281e3688a058f1e 0x1e743a24a0989fe 0x1b42506c78b1417)))) (q (q (q (w 0x1ac43bf4a0f93c2 0x1c5e38b8a118bf6 0x27fe36a89ff0659 0x1d320a4c0f70291) (w 0x20b400b4a138d62 0x1ac4379482d9102 0x285650287348d63 0x245250bc47109fe)) (q (w 0x286645d8885068a 0x225250dc57307e5 0x287644388850a2a 0x1b5250fca0b0ea5) (w 0x25cc3a246d58d5e 0x22f41a289248e8b 0x1d642c34973910e 0x21644e846af8d5e))) (q (q (w 0x28861d083a51272 0x216443c82b90401 0x30c14e4a239272 0xb9435186f6944b) (w 0xafc43c46a38dba 0x20fc1004a239446 0x1c6c1f2483f9216 0x7940f38386944f)) (q (w 0x169c2d486909453 0x274651489d11457 0x216649c88590401 0x24e61b0836713a2) (w 0x1aa60f686a90dc1 0x155a370c73308e1 0x9c41c34a2981f6 0xe22516c3a1079e)))))) (q (q (q (q (q (w 0x5e40d34a2f874a 0x21a412c88429463 0x28d605b81a69467 0x1acc3704a3782ea) (w 0x1d4a370c70d0d67 0x30c0d346b38d66 0x28ee16383ce9473 0xf1251ec2e10711)) (q (w 0x1e743994a3f9392 0x1b4a520c7530f3b 0x284c27f4a4393ba 0x1d943a44a138e0e) (w 0x1c064b68700948b 0x1e4062496d8516 0x105a062c47f08f2 0x28240cf4a4787b6))) (q (q (w 0x292e40288671493 0x285e4098a171021 0x252a526c4490aa9 0x67a527c7f70736) (w 0x11c447a4a5192f6 0x1ab43a3873709fe 0x67c36886d30d56 0x218c00b46ab942e)) (q (w 0x20ec00b48299052 0xc3c088483b91a2 0x294e12c829c942f 0x181c30284350bad) (w 0xe7c173838694ab 0x10cc21b860894af 0x296e356877894b3 0x2976433851510ed)))) (q (q (q (w 0xdc2209c41308fd 0xdca1b8c37503ee 0xf1a1bac1f503f6 0x12f42ae4a5f8552) (w 0x17da531c43d14c3 0x181449049b39366 0x299e208804294cb 0x11dc534c5290a15)) (q (w 0x133c097855d088a 0x29ae26383f288ef 0x17c2536c48308fd 0x192449f4a6f8b4e) (w 0x191c4894a718c9a 0x29d65388a73921a 0x29de18583130711 0x1a6253cc7010519))) (q (q (w 0xc36c8a7b8f2e 0x9341278a7d83da 0x29fe2de865c849f 0x1f5a540c5230cbd) (w 0x24944b981b30692 0x6cc3ea4a838642 0x2a1e38683c4950b 0x2a264a483451189)) (q (w 0x2a2e31f86431225 0x254c546c6491229 0x192c4894a8f9516 0x19244494a91910a) (w 0xf12548ca910ca2 0xa549c2890dd6 0x291a34cc69b0d32 0x9c41e7469b8856))))) (q (q (q (q (w 0x2a56130825d0742 0x69a54bc03f08fd 0x198a514c1731452 0x11f254cc32b133a) (w 0x97a34dc4810d36 0x6442be4a9b84e2 0xa8454d829e953b 0x2a7e273857c9537)) (q (w 0xa82550c3910785 0x2a6c551c1e303ca 0xd0c1a287e29537 0x8860f18220954b) (w 0x2a9e42d834510bd 0xfca554c1790aad 0xd2432f4aab8946 0x2a061a48a80955b))) (q (q (w 0xf1c557c9fb1379 0x2ace1a283c69563 0x2ad624b82ad0bf5 0x1cca55bc5bf0cc5) (w 0x1ab43894733935e 0x26be311868e8d5b 0x299a55cc041053d 0x1de2533c2390482)) (q (w 0x1a4a356c3c70d5a 0x202a55dc6230722 0xd144774abd868a 0x193c2cb4abf916e) (w 0x15bc50d45978c96 0xa22560c5551437 0x18e44e249b39366 0x13bc31c4ac383f6)))) (q (q (q (w 0x2b1e4fd8328958b 0x4bc2854ac98786 0x1a4a565c0150a52 0x17944d74acd8622) (w 0x2b0e561825c935f 0x2932567c17b0aad 0x120428284051436 0x1a3a282c0110892)) (q (w 0xa72568c6950636 0xa72569c27704f6 0x1a5456ac27304f2 0x8e414e4ad395a6) (w 0x8e401e822295af 0xa8256cc29d0542 0x14242ae4adb80f6 0xd245424add834e))) (q (q (w 0x1552542c3211432 0x1a3a56fc56f0992 0x15cc23085550c32 0x134a56fcadf07e6) (w 0xd5c1e74ae189d2 0x2b96251847e95c7 0x17ba573c4a503b1 0xb0414f4ae98c02)) (q (w 0x2bb62f2869495d7 0x172c3014aef8722 0x2bce0bc838e95e3 0x157257ac4f10d29) (w 0x1cfa57bc3dd07be 0x2be638d873f8f2e 0x1cba57dc5bd0b5d 0x46c3eb472f8f2e))))))) (q (q (q (q (q (q (w 0x279e2b489e695fb 0x20a257fc4a70b1d 0xe22580c0bf0186 0xe943494aa19542) (w 0x21cc15487ba9607 0x2c1e14182ab160b 0x232a582c95b1609 0xf40d34b098692)) (q (w 0x154c0d34b0b817e 0x2c3e266855c961b 0x12023b1c78f0ec5 0x15ac1f9440f881e) (w 0x16fc4fa865c9623 0x13b41f949f58692 0x2c5620284789627 0x175a58bc4590aad))) (q (q (w 0x2c6630186070486 0x1496292852b07e5 0xfca58dc701050d 0x10b41f94b1d8a7a) (w 0x2c462b48b10963f 0xb6a590c51b0cbd 0xe3a16dc2dd03ea 0x27cc3ba42dd85c2)) (q (w 0x2c96311865c9647 0x12024f6c4a113d9 0x129c23c4b278186 0x1bce50886f29653) (w 0x1f163e887c5002d 0xf940018a7b0e35 0x41402580470e37 0x11e0a781510212)))) (q (q (q (w 0x12e345831b0c79 0xfca082c1ef002d 0xbbc1c741ef8966 0x2846277868e8c7b) (w 0x165253dcb1b0659 0x17c1f945958b46 0x261c2c24b1b83f2 0x1df63ad877c9657)) (q (w 0x1612596c64910cd 0x15b43494b2f8a2e 0xca44fd83c69663 0x2cd604a87a69667) (w 0x1a8c0f64b3790b6 0x2ce617f86130d47 0x2cee0cd8a0709f9 0x1612137c26f134d))) (q (q (w 0x2c5c2ae4b3d932e 0x3f41c0817e962f 0x2d0608c819a967f 0x126024835102a1) (w 0x155c2aa807d0895 0xca4507819e86a3 0x2d161cd83c29687 0x2d1e188861d0c71)) (q (w 0x17c24fbc9f70785 0x5e41c445f188c6 0x2d2e16986049693 0x13fc50fca1f0b11) (w 0x14fc29c83f2969b 0xa8c2de8608969f 0x2d461a783c70cc6 0x7ba58ec5371639))))) (q (q (q (q (w 0x9ec2f841ef895a 0xe1a5a9c6090c06 0x6725aac3110636 0x268604b848b1342) (w 0x198a5abc15f0335 0x26462df85231322 0x11f256bcad70541 0x1d625acc07d00ea)) (q (w 0x124c2fa47598efa 0x290423645c18b82 0x290c0cf477d8b12 0xb841944b5b88de) (w 0x2d7e507832896bb 0x26342c24b618336 0x67a3a3c4ff0e8e 0x17d24c6c4fd140e))) (q (q (w 0x28240cd4b638912 0x16225b2c1271413 0x1d642fa4b67890e 0x1c941f24b698b0a) (w 0x2dae0ac819a8e4b 0x217a5b6c55f0b09 0x267c37f4b6f869e 0x267e19486ff8b0a)) (q (w 0x2d325b8c127033d 0x1d6c3a54b738236 0x2dd61d2885c8e97 0xfec5bbc4890ef9) (w 0x1c1e38c870696f3 0x11e25bdcb5110bd 0x1d1a5bec47d0076 0xb4c1e747478236)))) (q (q (q (w 0x2e06244858696ff 0x105e23c8b7d082d 0x17e24cbc9970339 0x116c2aa4b838912) (w 0x125c2c34b8588c6 0x1dec3ab8588970f 0x66a3bcc5f50ef2 0x11842c74b89824e)) (q (w 0x1d443c24b8b88c6 0x2e361f286290e46 0x13f25c7c5bf0b5d 0xf925c8c755140a) (w 0x7343e3471f8e3e 0x2e4e42d8aa70692 0x1f1a5cac9e316d5 0xf925cbc4ff0232))) (q (q (w 0x2a9c1e147238e46 0x179e13585e69733 0x16045cdc98f0cb5 0x1a54348855f0c46) (w 0x2e665cc885e973b 0x2e7e2378a410b0d 0x1cdc3bd86d30339 0x2e8604b84710e6f)) (q (w 0x2be62628af907c9 0x1572359c6b30b11 0x157c2c34ba382fa 0x2e9e08c8b4c974b) (w 0x1a3a5d4c1270651 0x25fc1e14bab8ade 0x15e43474bad8cc6 0x2dd65ba8aa6975f)))))) (q (q (q (q (q (w 0x1a3a1d1c3a30711 0xfec4ae49e993d2 0x2ece04b819c9763 0x285a5dac343078d) (w 0x7a42ca4a1781e6 0x87e0f1821e8b2b 0x18ea31cc5a90c71 0x7a42cc463b8b52)) (q (w 0x10561ed84148b33 0x96a17ac1e705e9 0x79412f425b83ca 0x9760f2825c84bf) (w 0x88a269c3df09a5 0x79c17b422383c6 0x18de2d4863685ef 0x982179c1e705e5))) (q (q (w 0x169c2f7426183ca 0x112e1ee844a8bdf 0x2c122ebc5a50bad 0x2e45804b05877e) (w 0x2b861ef8ae09603 0x165a562c5a91589 0x16a45a341e983d2 0x12e278804a8b2f)) (q (w 0x18a22e3c59d0b8d 0xf4c20146298b42 0x110e1ea84428807 0x1722128c1dd04a1) (w 0x77c17245c98b3a 0x8360ed820c85cb 0x83a262c3d70989 0xf4c200420f83b6)))) (q (q (q (w 0xffe1e983fe8803 0x2ba20f0c1e10b25 0x288449c45938b4e 0x288654289149273) (w 0x2b62542c1e51529 0x168459c4a959546 0x93e0ee824e9547 0x2b0a23bcaf708ed)) (q (w 0x145c5b94ac383ca 0x1a96352800295b3 0xa353c6a70005 0x1a7c001469d8d3a) (w 0xe35080028d3f 0x7b2350c6d903d9 0x1b740f646d98db6 0x7b636f81ec8db7))) (q (q (w 0xf92184c6fd0611 0x1c841f246dd8e3a 0x1b363cd86cc87cb 0xc22362c78f0d89) (w 0x1dec35e43098f1e 0x1b1e3ad86c68d7b 0x1b22360c7190d81 0x1e5c39346c98e32)) (q (w 0x1bf63cc87808dbf 0x1b6234ec7990d39 0x1e6436e46d98f32 0x1a7e3c4869e8dbb) (w 0xa38cc7890e3d 0x1dcc36d40038ee6 0xf963b983e48db7 0x1caa35cc7510d71))))) (q (q (q (q (w 0x1d44352471d8ea2 0x1c7e3a887228d4b 0x1b0a35dc70b0d75 0x1c2c37346c38e16) (w 0x1bee38586fa8dcf 0x5a353c70b0d4d 0x7cc00b41e383c6 0x7960f2801683e7)) (q (w 0x5a0f3c1e7002d 0x200c00b41f183e2 0x1c8642280168e17 0x5a391c851002d) (w 0x215400b4727909a 0x1d4642480168e57 0x80200bc7a3002d 0x3c10040098012))) (q (q (w 0x4e0098200801f 0x782100c8370401 0x16520f0c59b07b2 0x168c2cc459b87c2) (w 0x7a61f081e88b33 0x12a2cbc4e90b2d 0x236c100404b8b52 0x164e23085928403)) (q (w 0x1c82385c80f0e15 0x23ac391472191be 0x1c9e47387268e47 0x1d42395c8ef0e55) (w 0x1ebc00b475191c6 0x1d6e1d289d0802f 0x1c7a3b9c1df1545 0x18223bdc5190a22)))) (q (q (q (w 0x29bc13d81f50bae 0x1e0633a88788baf 0x1e26007800903cd 0x269a3c7c3930785) (w 0x9722e1c5c30b8a 0x9cc12e45c580f6 0x3fc3cbc38f0712 0x25c5254799801a)) (q (w 0x1e8e35286f88f37 0x1ebe32f8a0d09f9 0x2cc2401c67d10b9 0xd0c43c885f074a) (w 0x1d3438383290cea 0xbbc42d811b09fa 0x111420b483785c2 0x21263bd81ec908b))) (q (q (w 0x146c368897d0cc5 0x73440287c71682 0x256c356484d8376 0x2e4c426885f12ce) (w 0x129c25488730b7e 0x219c325886f0906 0x1ab631f88770c92 0x16fc0dd8b7b10e5)) (q (w 0x1e2c5a08663100a 0x27844f986d50e22 0x46c17083290e0a 0x14e427787c70c42) (w 0x1ab42c78b930a1a 0x1924433859510de 0x5641a8863f10ee 0xfcc2b484c90aae)))))))) (q (q (q (q (q (q (q (w 0x192c42d886310da 0x21362f48b188d5b 0x218c22b8adf0f01 0x1e6a3c0c87110da) (w 0x72c40287a5024e 0x14342a483fb036a 0x1e04422858f10ca 0x219c35683ef0ad6)) (q (w 0x192c324863f10b6 0x11ca356c86f10c6 0x67440247818e6e 0x182413d8a6e8f37) (w 0x191c35648518c06 0x1a4c13e85ee8d5b 0x1a9a473cbaf10ab 0x269e0cf8125023e))) (q (q (w 0x9724e8ca5b0bf1 0x8c43544a0d80ee 0x2b7e15183c49547 0x25fe1e3897f0cc5) (w 0x181c30182a30b7a 0x4c004882895d3 0x1cdc2374b39801e 0x2d1e04b848d0e6f)) (q (w 0x17e25b9c3a50d29 0x12342378b7b8bb6 0x296c386879d012e 0x19d44384bb78e26) (w 0x2eee25e85569773 0x2c025dec1191675 0x46c3d74bbf89a2 0x2f0627486928f5f)))) (q (q (q (w 0x13f25e1c3af0d25 0xe40f14bc58236 0x1ebe1a487ae978f 0x26325e4c71f0ed9) (w 0x197a5e5c51b0232 0x1e2c5e6c3c31576 0x1d345058977179f 0x1b643b585c697a3)) (q (w 0x2f4e28d878c8ed7 0x21c25eac1790ab1 0x1ab443ac8750cf2 0x1b44308878c97af) (w 0x20a23c6cb41177a 0x2f662a98b5916fa 0x1f1c40280971795 0x20a25edc1cd0376))) (q (q (w 0x1a3a5eec17702e6 0x2f7e318885590aa 0x15625f0c1590aad 0x2f9621e8be382b2) (w 0x15525f3c6310d1d 0xf1a5f4c4bd087a 0xc6c31c47178e2e 0x28f60ac8a3c97d7)) (q (w 0x2fae3478beb0d29 0x2fb638a89d50b11 0x2d2c59cc86d1671 0xf0c4bb873a9697) (w 0x2fac2768a1097df 0x181c21a86049423 0x2fce18e815697e3 0x11ca5fac2a3078d))))) (q (q (q (q (w 0xff61fe84ff0046 0x196c33183030c51 0x114c227846c97ef 0x1ac01186a6889f) (w 0x1312011c47108da 0x2fe627d84ff01d2 0x3a426280230e85 0x112a074c4fb09fe)) (q (w 0x1d3c2b34bfb88b6 0x1ac22145678e32 0x1622035c47108da 0x11542f344438912) (w 0x179e2df85f50bf6 0x2cac42f83b11695 0x1c66151839104f2 0x1d3e1e189d70b09))) (q (q (w 0x2faa5a5c0650d31 0x8c3984bfd8a9e 0xc4431c473180d6 0x5e45c4880497ff) (w 0x1a0c1e14c0182b2 0x287e50f84fc9807 0x30161c783ad04b9 0x3012603c3810d25)) (q (w 0x116c34786950c3a 0xe2a604c44b0aa6 0x18741c44c0b874a 0x2cf45c44c0d8d26) (w 0x2cf60ac8179100a 0x1612607c07f0895 0x191c43a4b919722 0x304e33e88709823)))) (q (q (q (w 0x2d9442d4c1590ba 0x5640bc88050c96 0x305443783fb0aae 0x219c52e88751822) (w 0x305e03f825c982b 0x3a427d84d91329 0x1d543ce8a0b12fa 0xfec24485810ea6)) (q (w 0x306e0b783889833 0x18125dccbb910f1 0xeb459c85d30e32 0xe3c1c582eb0d1a) (w 0x2cf42ae844b00fe 0x286c2b98c1310ba 0x218c325885b1772 0x3064439846910da))) (q (q (w 0x30444378c150abe 0x219c52e88750c1a 0x1c66430882710ee 0x2e6259cc5650b09) (w 0xe2c59ec391074a 0x1564604807f0c96 0x2e663a6897708d2 0x1584243809d0e35)) (q (w 0x16142c4819d089e 0x201400c8b6b023e 0x5bc0bc88290fd2 0x21745cc815902fa) (w 0x218443588710cfa 0x1d3436b84d1104e 0x28143aa874913ba 0x21bc1fd84bd09f6)))))) (q (q (q (q (q (w 0x1fa62e98602889f 0x113c5dc48299632 0x297438c887510ee 0x1d545b688671822) (w 0x1c6425e84fb140a 0x219c608886f07f6 0x191c437444f94ba 0x2dae18682f48e33)) (q (w 0x21d25ccc38f0716 0x113e2278c098c92 0x1e1c2cf83e317ed 0x8b418186a90ee2) (w 0x17ec4ca866304d6 0x1d5c3aa8a5b12fa 0x9ae2df858116d2 0xe2a181c9e30335))) (q (q (w 0x3fc269459f82da 0x14fc5cb47718ab2 0xfec27d4b978a1a 0x305625e84fa9827) (w 0x134c3ccc1010f31 0x163c2598bd69833 0x307e2f48bea983b 0x3fc610c44b0ab1)) (q (w 0x308e1a884d3001a 0x20da55dcabb0785 0xe3a41bc4bd0c3a 0x5e4607c559181e) (w 0x2ef40ac8c0e984b 0x12f441b8c25100a 0x21c433e885d06a2 0x14ac29f88670f8e)))) (q (q (q (w 0x11a44318c1d0a1a 0x21a443a86ad07d2 0x146c41b4c0f889e 0x21c40da8c250f8e) (w 0x218c35683e906a2 0xf1c3258b92906f 0x256c41b8805176e 0x12f442e8bdb10be)) (q (w 0x1e9443883510cfa 0x11a4431858f096a 0x21d435683e910ee 0x303c439844f10d2) (w 0x17e241bc875165a 0x25f452d865f135e 0xd3c1e387110e26 0x1e9442f895b091a))) (q (q (w 0x2dba42fc1b90376 0x1e2c3d28663039e 0x2e5c5258a0b012e 0x201408c85bf07f6) (w 0x303c439850d10be 0x14ac43388771772 0x1ab441b853f0f8e 0x1c64227886910ea)) (q (w 0x113c434856d10ea 0x1aa43c3444f9772 0x20de04e8a7c8e33 0xfca42fc33b0785) (w 0x289a2b8c5750ae2 0x1722035c06b0e5e 0x17a434745759792 0x14c429383f28b93))))) (q (q (q (q (w 0x150c29d83f28a4f 0x1cbe5f08b888a87 0x117c4b14a4b897a 0x1dc42aa496389da) (w 0x2cb60b585568ee3 0x1a4a1cac3950789 0xbd25b7c6330752 0x2e5e1c3838b01fa)) (q (w 0x2f5a31dc31b0c75 0x9f43494bb787d6 0x2f5e08b819a9793 0xe2a5edc45f07e5) (w 0x17ac3484be182f2 0x113c31f8874981f 0x30761d083ce889f 0x309623c842d082d))) (q (q (w 0x2c060478b010f35 0x1e6a613c4450ee1 0x12f42ae815917ba 0x2df41fa808f09f6) (w 0x2f123cdc47908fa 0x2f7c1f94bc58a2e 0x2f7e1f78c2697bb 0x2f9e50d8be707e5)) (q (w 0x269e0ce815d134d 0x291c01f803502ad 0x291e3ac85f8806b 0x13f427d802b0801) (w 0x30a603b847c8057 0x2f62615c5970d2d 0x263c2c24bd981fe 0xac415a86a8985b)))) (q (q (q (w 0xe1a618c3c7185f 0x7245534c33874a 0x2c4e22c8b12986b 0x157261bc0fd0aad) (w 0x180a61cc4d102f6 0x12745554c3b88b6 0x128c2e788509557 0x128c58a4c3d87e6)) (q (w 0xfa41f78544987f 0x175e22d85d69883 0x2142621c30d05e5 0x175c58c4c459876) (w 0x311e178838e8baf 0x216c1a48c350f8d 0x30d46168662986b 0x297432584970f4a))) (q (q (w 0x21bc43985bf0c92 0x1e9631f88770c8e 0x25f433e8b750cc5 0x16042f28755173a) (w 0x16fc3d28b6904d6 0x1834413886b10e6 0x2974323886f0c96 0x19fc31f88770c92)) (q (w 0x18841c0855684d7 0x160631684c90d26 0x16041f9849d1089 0x271412e47a59436) (w 0x209e1c4838b0c36 0x1e6c2248b3d1802 0x282c42e87a50946 0x1d4c33e89770dae))))))) (q (q (q (q (q (q (w 0x216c43685850eba 0x192452e88670c96 0x218c2ca863f10ee 0x113c432826b10e2) (w 0x21a443a8bb90c8e 0x1e6e38f878484d7 0x29b2435c5150b11 0x21ce047886f87ea)) (q (w 0x27540cf84ff0b12 0x1e2c3c986d71416 0x132c2ab4a6d8f2a 0x2cb62688b2c96d3) (w 0x307a5bacb9b0b11 0x5cc4024b9b87de 0x23c0ac8b01033a 0x87e11c821e9603))) (q (q (w 0x17ba52ec63f14b9 0x2f642aa4b9d87de 0x3006230844513d6 0x188407e83811885) (w 0xe3c4014c1f8aae 0x2f642ac844904ba 0x21c43258c1f0c3e 0x1a4c13e844f10ca)) (q (w 0x1e944014bd98d1e 0x30042f78bd90946 0x21b4347869304fa 0x113c432826b0abe) (w 0x21d443888630b2a 0x1e966088c091772 0x30ca536c12714d9 0x197c19d8aa7150a)))) (q (q (q (w 0x21740bc880514da 0x216c52685570cfa 0x21a432586190c36 0x113c432826b0abe) (w 0x188c604886710e2 0x21d43d2862b10ee 0x1d642fd426b9772 0x217624b89b90f4b)) (q (w 0x9aa536c40908fd 0x21a443a8c0914ba 0x29764dd838884d7 0x67a542c56b184d) (w 0x15ac3b84aa78232 0x2cc25eccb1d0a5a 0x1c3432f8b3d0c46 0x2cf636886cf12fa))) (q (q (w 0x67c2ab8bbf1009 0x2e4c08d8b3d1602 0x21dc286864b10b6 0x1f1c29e852b10ce) (w 0x10b423f808f0a7e 0x15b42c788750d5a 0x9ac5db89ed1772 0x218c436844f10ca)) (q (w 0x2d0a135c8711006 0x18bc349444f822e 0x1ab62fe868e8a57 0x1f1e1f984630c05) (w 0x17a4301866d0d1d 0x200e08084d28cdb 0x2bfa402c4570ee1 0x9ec34848658ada))))) (q (q (q (q (w 0x125c52389b890db 0x1e963d2858890eb 0xfcc087853309a5 0x21de22e80888a67) (w 0x291e01e80fb03c5 0x782580c675111d 0xe2a0f0c60f0bb2 0xd3c44a4b3d84b2)) (q (w 0x2ede2a984809727 0x1d3a5dcc67710f5 0x7b25dfc523069e 0x1572600c2a5054e) (w 0xc341c74c0982f2 0x3c4164c118716 0xe2a60fc88b0026 0xa4c10f4c2782de))) (q (q (w 0x2460f421f8072 0x307e5a781d08527 0xa7a61ac3af0d29 0x65c5a64c49815a) (w 0x5cc09581a6832f 0x313605d84809897 0x313e56b82230541 0x1552628c0410541)) (q (w 0x1a4a629c55901fe 0x4645244c55876e 0x13b427285569493 0x3166061847e98af) (w 0x316e2ca86210ca5 0x18a262ec2eb070d 0x290423747198e32 0x151c1f5854a98bf)))) (q (q (q (w 0x152e3cd8bf68a8f 0x5bc1d78c0d0aad 0x222c149479b8aee 0x318617883888527) (w 0x11f423f8459163d 0x2c7e05a829e88b3 0x25fe15585bf12fd 0x16ca631c5b90445)) (q (w 0x16fc4d1c6631346 0x9e413d869498cb 0x31a611e822298cf 0x31ae05780a91059) (w 0xe1a636c2150531 0xfca637c38b01fa 0x18e2638c9eb080e 0x18a2639c61909d2))) (q (q (w 0x1be43c282e50cee 0x286c2ab46f985fe 0x31de251847898eb 0x295263cc31105e9) (w 0xa2a63dc1f5057a 0x5cc0d346f38de6 0xc341de413b8276 0x27f41e34c7d84f2)) (q (w 0x31fe07c81e693fb 0x15742ac84e717b5 0x97a640c42b17b7 0x2a6c627822303ea) (w 0x29f2641cc4f00f6 0x9645cc426584ca 0x7940f182a0990b 0xf6c1ee8b26990f)))))) (q (q (q (q (q (w 0x27f61a189fc9913 0x11f24b6c96d0659 0x29f2640c4811902 0xb72105c20b040e) (w 0xb76143832d0496 0x322e17a83110d21 0xa1a5dac2ab1769 0xb3460e4c8d8dd6)) (q (w 0x1c344f98326991f 0x18ee345863a9923 0x1572649c3911525 0x3ec0d34c9589a6) (w 0x15dc2ac4c9782e6 0x30141c44c9982ce 0x134c2738558980b 0x340a24c9b9746))) (q (q (w 0x9ec2f74c9d800a 0x32861e78691193f 0x2b92651c2091239 0x132463a4ae58812) (w 0x10bc23f4ca587e6 0x31d2653c4a310a2 0x2bdc1f5856f1782 0x32a605f84129783)) (q (w 0x180a655c5ed0d29 0x12345d04cad8b9e 0x26ce15589b2995f 0x32c604c80a30f41) (w 0x32c440880950f61 0x32ce1fd84709963 0x1de265ac48d0bf5 0x328c44347798912)))) (q (q (q (w 0x317e62f85889947 0x13f265bc3fb1491 0x49c5a14cb9824e 0x202c5f78bb09977) (w 0x204c40f881b1022 0x32f6244846e97df 0x23fc49e83fb08e5 0x22e4051880a997f)) (q (w 0x13ec30a85ae9983 0x1ef416288c88c2b 0x3c00487229987 0x157c5b94cc59262) (w 0xae40044cc78bca 0xae43c44cc9857e 0x244184ccb857e 0xa62666c8a7001e))) (q (q (w 0x3c00481e503c6 0x1d45e34ccf8402 0x33325e3c29d0532 0x31bc5e34ccd8026) (w 0x333e0098cce99a3 0x1c2a668ccd10715 0x4c40c8009001e 0x13c431c4cd39032)) (q (w 0x20d266ac6950d22 0x9640048cd78026 0x335a66cc8c104a6 0x335e4608009001e) (w 0x1814304846114dd 0x4ac0b881a694df 0x95405e81e482e3 0x95615e8299053e))))) (q (q (q (q (w 0x1572616cc2d0cbd 0xfec45d4cdb8202 0x191c3248cdd9186 0x3386189838699bf) (w 0x338e11f823b0531 0x2e5a520ca410b11 0x30c2254ce5875a 0x18e2673c55d162e)) (q (w 0x271413b8af595ea 0x2f265e4868e99d3 0x31ea675c5970a9e 0x2b541c54c7b8bd6) (w 0xc2c6704ced84a6 0x18de57a863699c3 0x2bd6245849711fd 0x2642677c1ef0c11))) (q (q (w 0x1e742374cf1892e 0x1ee415d878899e7 0x2c5c2254cf59256 0x2f40d34cf78aba) (w 0x4ea67dc13f19f3 0x33ec0f284cf19ce 0x4ee12c817915ee 0x69a673c2f50711)) (q (w 0x339a063cc7f018e 0xbd41c74ce794ee 0x33fe315869099fb 0x17ba680c3fb1105) (w 0x340e349869108c6 0xa7a682c3a9070d 0x191c62d4d078476 0x1884323859498b7)))) (q (q (q (w 0x3fe00a8c6101fe 0x21d22cac54f0c41 0x84c6244c618a46 0x84c05682969893) (w 0x12d41f94d098582 0xf414f4d0b895e 0xaf46694d0d806e 0x7c0274cd38586)) (q (w 0x1ae40f64d0f884e 0x34406982671a1e 0x2a4057870a8d73 0x17de2df85f68e17) (w 0x28542364d118556 0xebc6134a1589f6 0x344e1d283ce984f 0x11c42138021009d))) (q (q (w 0x109e24580d30b12 0x208268aca1b0d29 0x1f40bf4d178cf6 0x18cc1d486909a33) (w 0x34762e28a769a37 0x207431f86791041 0x208433c881c9a3f 0x348e1b48d129a43)) (q (w 0xfca692c1ef0b1d 0xa8c4bc4d27896e 0x34ae0b785569a53 0x1eba4efc9df0515) (w 0x157c34a47af8a36 0x34be1d0838a9a5b 0x34c6458851b0f95 0x34ce44a851b0f91))))))))) (q (q (q (q (q (q (q (q (w 0x34d63e2851b0e55 0x34de28a851b0fad 0x34dc3f185171249 0x241c29187d49a6f) (w 0xfac1f784ba9a73 0x34dc69c89148977 0x1f4c28b88f49a73 0x247c28b87dc9a77)) (q (w 0x1f8428b89229a7b 0xae41d983ce9a7f 0xa7c03b82989a83 0x129c25c8cb09a87) (w 0x90c11e829e9a8b 0x329e1f48ca6847b 0x247c3ee8d3d0e8d 0x29be2e88a6e8e8f))) (q (q (w 0x2c4e4b18b1308f1 0x2d4e21b857716a5 0x20744dc81191331 0x2d4c0d687b9128a) (w 0x247c28687dd0386 0x26b40478b1312c6 0x243c27688e31256 0x2a9c40e49998b16)) (q (w 0x2d4e04787dd154f 0x1d1c49d85ad0515 0x190424b82ad0bf6 0x19143dc8871111e) (w 0x296c5a981b70186 0x1d743ab86b10dae 0x23c48f89450b0a 0x46c171896c8e8f)))) (q (q (q (w 0x223c4a388ab0412 0x191431f8c0b1276 0xb1c12e88710c82 0x1d1c30482a3059a) (w 0x1f742af89990afa 0x23c22484370a1a 0xfa42a884ed135a 0x24ac4b184791626)) (q (w 0x162c2a3890f11c6 0x76405981d485c7 0xa244d888aa886f 0x2cc4388b05072a) (w 0x30f4553808f0186 0x10dc0c885771296 0x1d744bb86b10dae 0x151c17188c50b0a))) (q (q (w 0x14343ee855f121e 0x13b44d6808f123e 0x162c58983e90aa2 0x238c495896308f2) (w 0xb8e05b8a528323 0xe241c5825918fd 0x10de2af8556872b 0x16741e983f70ae9)) (q (w 0x157c57685f88aeb 0x224424488828afb 0x1d1e039808a8b17 0xfca438c0a31105) (w 0xf842cc496d8c6a 0x7a62d181e88b33 0x291a2c9c27b0b25 0x13c431d45a387be))))) (q (q (q (q (w 0x21de03988768c77 0x318a2f8c5a70be1 0x8ac68749998082 0x1c2e059870a8457) (w 0x1e224d8c62d1755 0x184c37c47898026 0x291e2518cac8df3 0xd42553c1fd18f5)) (q (w 0x145c5d34aed93e2 0x11662768458960b 0x31c2589caf717b5 0xfc45e04b5387b6) (w 0x29be0fa8a6e87e3 0x21122bac3fb0ae9 0x15bc2c0484587d2 0x82e0ed820a8b03))) (q (q (w 0x33d22e1c59d0b85 0x27c46114ba791c6 0x2f0629b8bd89757 0x50e0a18007028d) (w 0x3fa0a3c2010f11 0x258c22c40ff85e2 0x1e260068c8488b3 0x11c25ecc2770bdd)) (q (w 0x2f6e1fd848b0132 0x2ffa611c3751839 0x229c6664bff8c36 0x14003817e914f) (w 0x30f61ba83ce82ff 0x16de02085b718d1 0x318e482848b0f81 0x333c638c353079d)))) (q (q (q (w 0x32161fd85b298f7 0x1812666c203053d 0x250a67ac5a50b4e 0x1a6a687c90507f6) (w 0x16fc4ab4d4780fe 0xf243484d499286 0x43e279810e8793 0x23da6a5c0bf15c9)) (q (w 0x2a5a6a6c7b5091a 0x16fc4a94d4f8182 0x16fc4a44d51927e 0x4c6434d539276) (w 0x804664800f1aab 0x1caa6abc2b9057e 0x24d4004800f0026 0x356e2248c809ab3))) (q (q (w 0x74a61dc4571875 0x22a6aec4ab094e 0x2d406d446788ce 0xcbe19783869abf) (w 0x7ec52b85c50711 0xb4c5714d61873e 0x17ac31b8c0e95c7 0x358e2b686948c6f)) (q (w 0xa026b2c25319a1 0xcbc14b4087810e 0xcbe17381468503 0xe7c52b828f079d) (w 0x1c2636d8708851f 0x2ae60608ab90901 0x359e1b482bf079d 0x11e26b4cd331109)))))) (q (q (q (q (q (w 0x1972612cc2507b6 0x336c1c44d6b8b7e 0x56c3534cdb82f6 0x5bc2ac4d6d82ba) (w 0x35c610b83389adf 0x340c66a8b9d0c71 0x35ce1fd8500973b 0x35d65ce827b19a9)) (q (w 0x10da6bbc2ad0f41 0x19d440e4d79897a 0x35f60bd8bc69af7 0x3a26bfc3fb1021) (w 0x35ec41240e987f6 0x146c08d8a989af7 0xea41c44a998692 0x1ec03f8b0e9b03))) (q (q (w 0xf064e483c09b07 0x1f6400780130f89 0x1d423e2c7d90012 0x24ac009800f0012) (w 0x36161298c6e8fb3 0x361e009800903c9 0x220a6c4c2130531 0x23f26c5c8fb0412)) (q (w 0x20c26c6c89f0cfa 0x25bc1454d8f8cfa 0x16441fd80990b6a 0x1c8c4e982091076) (w 0x18fc321872108f2 0x238c3228641105a 0xf6c00582a30b26 0x218c1ee80150022)))) (q (q (q (w 0x4400a80170d22 0x19f43ec45918016 0x43418f883b914e 0x19e4457410d85ee) (w 0x6460c8867d05ef 0x3418f80f519ee 0x644063431f82e6 0x340098173063e)) (q (w 0x31e276810d000e 0x974006807f1929 0x74c0638be102f2 0x31e27683f3085a) (w 0x43633c85851245 0x2c743498577018d 0x18fc32186450a86 0x169c2f485ff0ce2))) (q (q (w 0x2dfc51d85910d22 0x31e1e782cd05ae 0x4c66286790fb1 0x31c2d4862b0c66) (w 0x31e1e782cd16fe 0xecc0c8c67b114d 0x251a18fc3b1074a 0x22aa2c8c67d0cf6)) (q (w 0xe9417bc59105ee 0x229a063c0c70c7e 0x79418f83870cfa 0x243ec8201198a) (w 0x17ac00781470026 0x31c1b483630b4e 0xf24302431f8c7e 0x31c3358669063e))))) (q (q (q (q (w 0xc7e1d28690818f 0x21a1e4c10119ed 0x19e4455408784c2 0x45c3ea42618cf6) (w 0x244214591824e 0x2212335c00f0026 0x16462c887c90232 0x3312335c91b0cd5)) (q (w 0x8244e548638026 0x22541048940914f 0x2dfe255860892df 0xcaa64ac0a308e5) (w 0x49c4ff4cc5824e 0x364e12582869b23 0xf0a6cac2ab0789 0x4e40f24d978686))) (q (q (w 0x28c4e5412f825e 0x366e051819e9b33 0x248a6cec67b1245 0x29426cfc9270ce6) (w 0x1e1a6d0c2a9012a 0x256c46346fb8df6 0x2b1c5da495b960e 0x84c14f4ac78686)) (q (w 0x368e04a819c960f 0x1eca6d2c0951025 0x1f526d3c2ad036e 0x19d448b4da98396) (w 0x36b661787869b57 0x36be15d82c1107d 0x243a5b3c52116cd 0x28644da4db18cea)))) (q (q (q (w 0x36d6089819a9b67 0x265a6dbc4d1159d 0x294a4cbc58702b2 0x2ec14e4a53814e) (w 0x36ee5558b7c9b73 0x2a46dec44908f9 0x37060e089069b7f 0x20fa6e1c0c11901)) (q (w 0x12026e2c2c3057a 0xadc65a4dc78082 0x3726101832c996b 0x20fa6e5c1cd120d) (w 0x23c14f4dcd86ce 0x374624d88449b9f 0x2862542c3ef1509 0x48c34c4dd38c7e))) (q (q (w 0xc341858a3a9bab 0x161c2f28d2c9baf 0x1c5452d89d50bf2 0x19f44874d2d8e26) (w 0x2fc450d4dd99142 0xe46344ddb8d1a 0x1b3c3868d9698d3 0x17443384ddd97ae)) (q (w 0xc345664ddf86da 0x378631f8914959b 0x35aa6f1c62b0d25 0x2fc468a4d6b8c46) (w 0x379e31f89129bcb 0x181c52c846307e5 0x29fe4be8a7e9bd3 0x1eca6f5c2d716fd))))))) (q (q (q (q (q (q (w 0x37526f6c095039e 0x18c45554dd5823a 0x344459189bc9bdf 0x1e0c3144b238412) (w 0x27c04d86a49be3 0x37d631686929be7 0x204a6fbc5911025 0x37a26f6c1bb1bda)) (q (w 0x14342c74de989da 0x37ee25386089bf3 0xa226fec20914e9 0x12c46934dff936e) (w 0xb54167883e8963 0xc5c18986909a4f 0x228433d8a909c03 0x198c26e86289c07))) (q (q (w 0x12dc30444dd8cba 0x340a703c5cb1c0b 0x18bc41f4e098c66 0x383627483509c17) (w 0x383e15480990511 0x38464a4867512ad 0x1faa709c3450785 0x1e8c1724e15868a)) (q (w 0x2c0658088968f47 0x2312340c68113ed 0xaa45594e178cea 0x167e12c859e9c33) (w 0x2e24507ca0f1989 0x28f651e83289c37 0xe241c782730779 0x1a7c3658162877b)))) (q (q (q (w 0x67c4db828c82c7 0x26de24180da8d97 0x247a70ec6791295 0x30414f4e1f8cea) (w 0x388e04a89ca9c43 0x33c0688423009d 0x38964b5819c819f 0x389e1e983d70a01)) (q (w 0x80c142829f04d5 0x1e8a714c2a3011e 0x297a3d1c1df01d6 0x37fc5b84e2b92ee) (w 0x38be5e3826a9c5b 0xd04718c2b3078d 0x282c60a855a9c67 0x16243be8753087a))) (q (q (w 0x49c5af8b889c6b 0xe76384839c9c6f 0x2b5a384c0951c59 0x2544e64e398176) (w 0x38f619e8c009c77 0x251a71fc05d01b5 0x9aa720c6750ce6 0x282c65c4e4399da)) (q (w 0x391e06082a09c8b 0x372271dc2a91c75 0x37261c7829905c2 0xa72724c0c115ad) (w 0x12243dd43cb8796 0x1ee257acaf50f62 0x46c5644e4b8cea 0xb543044e4d8686))))) (q (q (q (q (w 0x394625585d11c9f 0xaee12982bb0539 0x1f72438c871100d 0x1f0a729c7e50cea) (w 0x1f2272ac7c91976 0x1f325c9caa51726 0x1f0a552caa51612 0x2c2627b85910236)) (q (w 0x361a72bc1191b35 0x35b26c3c201001e 0xdb40ab4e59813e 0xea43354e5b80b6) (w 0xe640f64e5d875a 0x26d41e2834d0696 0xb540a34e5f8556 0xbfc3d14e61859e))) (q (q (w 0x399633c87229cc7 0x2c008801511c6 0x23f433c89009ccf 0x251433c894c9cd3) (w 0x218e49888629cd7 0x39be3ec8e6d8cf2 0x39c63df83450f4d 0x39ce1e283c30552)) (q (w 0x2fea4e8c9d10da5 0xaac5c14e7580fe 0x1c8c33c87509cef 0x39ee33c88c49cf3) (w 0x24ea73ec6791255 0xfec73fc93f0cf2 0x3c427981109d03 0x36c66d8891681e3)))) (q (q (q (w 0x55a741c4f3142d 0x15843924e8580c2 0xe5c1e14e878ac6 0xa3438089bc9d13) (w 0x3a2e33c890e8e03 0x277e10489df1965 0x1d3a746c96b1689 0x1dca747c515068a)) (q (w 0x167432d4e9181de 0x8cc3504e938b42 0x27ec66242338d32 0x3a561cc86a093f7) (w 0x1a0274bc9fb078d 0x120c18146818d0a 0x3c1978d808d0b 0x3a6e32388fa9d33))) (q (q (w 0x2db271ece3d0785 0x174c5bf4e9d93aa 0xbf43d14e9f85aa 0x29e653c832c9d43) (w 0x3a2751cb6f05e9 0x3212074c79d1416 0x19d44a24c858412 0x14543314ea592a2)) (q (w 0xbac1c44ea7868a 0x1ff670a87fc9d53 0x385644183451205 0xcb2755c5770d29) (w 0x3abe1c38ead85c2 0x1c6a758c3910d21 0x9c46c344bf897e 0x2e7416981469d67)))))) (q (q (q (q (q (w 0x244a75ac3a51456 0x19e44914eb79d16 0xecc31b4eb9923e 0x3af60df87f69d77) (w 0x255270ec6731c39 0x387670e89470cea 0x252c4a280c71291 0x22c433e89489d7f)) (q (w 0x207433e88089d83 0x7ec1d88d029d87 0x35de6bb881e9d8b 0x3b1e33a86771155) (w 0x3b2633e86751165 0x3b2e43d867d111d 0x3b3648f867d1145 0x3b3e0fb81fb05b1))) (q (q (w 0x3b2445586771295 0x3a1c35d84269da3 0x19ec33b89549da7 0x3b5633988ae92ab) (w 0x1bc276bc9551166 0xb4c68946af8d5e 0x3b6e16683ce9db3 0x3b761e782d703a5)) (q (w 0x22b276fc67d0f95 0x16fc74d4ee18cfa 0x3b8e1fd893c9d37 0x2322772c5bf10b9) (w 0x361c6194e7b9cf6 0x3ba604a819e9dcf 0x245a775c0010989 0x204a776c7e50a2e)))) (q (q (q (w 0x3b52777c7b31b46 0x1ef24aac64b12aa 0x3b244a54ed58956 0x3b844a2495592aa) (w 0x9ec75581d29d93 0x3aea755c3cf0596 0x192c17b4ebb83f6 0x32de0518cb69dc3)) (q (w 0x3b72778c64b1c39 0xe246c3816f06a6 0x31c75d832f070e 0x2e7276ec3a51456) (w 0xe94515832f1ac2 0x17b45ec83869de7 0x7ec7558cd50662 0xa0c76e86451de6))) (q (q (w 0x192c1d2814b0afe 0x24ea755cee11de2 0x200a76ec8a90cfa 0x15dc695838907e2) (w 0xb440e9880382de 0x3bc41d2864b1a26 0x13dc75583571dc2 0x23ca755c14b0afe)) (q (w 0x1ef233bc89d0cee 0x1c92779c9010916 0x147e24784930a3e 0x266e05184891335) (w 0x33ca6b0c2e71ac1 0x3b6a679c7530916 0xd5c76c43b38766 0x21b64368d029db7))))) (q (q (q (q (w 0x2bb277ac3dd1359 0x6444314ef789d2 0xc843288e028323 0x3be63288eb69c07) (w 0x345a755c64b1d56 0xb62404c8090c96 0x3bd424042d984f6 0x3bd618781569a2f)) (q (w 0x1fda55ac5bf1569 0x14545204efb8cfa 0x2176156885c9483 0x15724e0c9c10511) (w 0x55a54fc559153e 0x19e43ee4efd89d6 0x265e2af89969dff 0xcbc6198d611b0d))) (q (q (w 0x3c061d28a2b191e 0x3b3c16c864519a9 0x344c141864b1e02 0x3c067708ef1074a) (w 0xb4c32586451ae9 0xe946898f0103ee 0x1f12780cee11de2 0x72416582d11ac2)) (q (w 0x3aac1418d131e02 0x1f823e2cef11dc2 0xd643ee864b0cf2 0x243a1acceab0f8a) (w 0x19d43a847c59a7a 0x2e40d34d3d93ca 0x9fe13f84669d57 0x256a078c31d01e1)))) (q (q (q (w 0xc8458444678506 0x2c260638eba92b7 0x25d2422c3e71089 0xf9c6e8497581f2) (w 0x295667a8a549ba3 0x18da2bcc57911cd 0xebc401463783f6 0x152e749854a9007)) (q (w 0x15e235cc1dd0d71 0xd4c14745798c5a 0x239e67a8de8851f 0x326a6f4c48b08dd) (w 0x361c1c34ebb80f2 0x139c1f78c209e03 0x2832610ccf709a6 0xb9c75a4f0384e2))) (q (q (w 0xe94605838904e2 0x3ad41c34f059de2 0x358466a827b04ba 0x5e47824f07874a) (w 0x19147788d1306b2 0x3c2613b8d869e0b 0xd4c1ad8cd517c2 0x28ac1ac8f0506ae)) (q (w 0x3b9a1a9cef1074a 0x3b3c6ba4359828e 0xd4e1a982f686b7 0x286c3498b9b12d9) (w 0x3b3c638496d83fe 0x192c1a94ee78762 0x3c16138825c86a7 0x192c0dd83531b3d)))))))) (q (q (q (q (q (q (q (w 0x3c2e33d88a29b3f 0x19aa786c3571a25 0xe9431b8d611db6 0xcec1ad8d128cd7) (w 0xe9466a85e5137e 0x241c0d98d37124a 0x25c40db89591dce 0x3c2c32781bb1242)) (q (w 0x3c2a1adc1bb1246 0xa0c491835b0cd6 0xd6e6cf83530376 0x19ae2fd87331965) (w 0xd6a399c67d123d 0x5bc1d1435b8c96 0x26fe6bf881a92b3 0x303a6bfce4b0f81))) (q (q (w 0xd4c75c4d9f8c46 0x9dc75a8f0c9db7 0x28ac60583891e12 0x30ca75ac3a519aa) (w 0x2bb46ae8bd90662 0x3c1c5c5858f1a26 0x2cc40be8ac515c2 0x7340e3856d02f6)) (q (w 0x358475a83a519aa 0xd6c7788edb0506 0x200c0e9435b85ee 0x3b6e76f87dc9ac3) (w 0xd6a76fc3fb1205 0x2dca1adc6450c96 0x2a162b68a85193e 0xe1a64fc9dd1965)))) (q (q (q (w 0x34c44504ee78662 0xe841cf8d589a63 0x389e71388d29e0f 0x3c2e487851b0fb9) (w 0x1dde2fb87771329 0xce2786c2bf04d5 0x2b40e94f0f826e 0x228428a88a29e23)) (q (w 0x243428d87da9143 0x249c28a89169e27 0x24f415687b69e2b 0x387e70f89269e2f) (w 0xd6e328835b04d5 0x3ad478481a50501 0x344c638835719aa 0xce2140c3a51456))) (q (q (w 0xcbc6c0828f0346 0xf3415c82bf1aea 0x68e1d28a2b0502 0x3b92140c2c51ac1) (w 0x1c8439580170a2a 0x4dc4e98a330e4e 0xa8c0d182830502 0x3dc52b8259058a)) (q (w 0x36041e6828f0672 0xafc15c832f1aea 0x3bc41d28a2b06b6 0x2eac5c28694802f) (w 0x2b8400b8a850ada 0xa3c31a833901ee 0x35d4436832f1b02 0x28ac1e682b9057e))))) (q (q (q (q (w 0x5e778835b074a 0xd5c66a8f091dcd 0x28ac00b8d1318e2 0x5e3288ef1074a) (w 0x2b8c1638aa718f5 0x3dc325801681ef 0x3bc41d28a2b06b6 0x3674451401785ee)) (q (w 0x68e0dd8ecc81ef 0x248202fc05f01b5 0xa064a789110a2a 0xa3e1fd84891699) (w 0x247a1abc8a3113e 0xd5c33e88fd051e 0xd5e45088b0851f 0x34c4760867d1e15))) (q (q (w 0x193c325801686b7 0xf361298d86802f 0x1562393c2111a85 0x3a62450c44902ee) (w 0x336252bc38b075a 0x321a542c38f1b02 0x2c40ec4ae39912 0x31ee3258e7a98e3)) (q (w 0x34c6176817b1809 0xbb46024d61801a 0x295c12b8e989aeb 0x31ee00b8c7a94af) (w 0x1f826cec5e50d2d 0xe445434e999dfe 0x10144f583f2950f 0xe241258c929d6b)))) (q (q (q (w 0x2de47344c93871e 0x326c21e84491d6e 0x26544d78d1096f3 0x19440068b78935f) (w 0x194464d4b798c96 0x192c5bc8e7e9dcb 0xe2417681e496f3 0x1e643904ee78716)) (q (w 0x25f452d8557135e 0x2cac38887130abe 0x2bdc7738391078a 0x31ec1558ef116f2) (w 0x26be0be872184d6 0x5ec5bcc64b1cf1 0x24c2390c721135e 0x192c77c49af9cfa))) (q (q (w 0x39aa390c7210a2a 0x1c863908c7b8c96 0x2312646cc8d0789 0x2e42735c8990cfa) (w 0x15742ac84bd0abe 0x39f628a8e029723 0x226433d864b1191 0x1c863908ee09dff)) (q (w 0x3241608e6d174d 0xeb419981d9052e 0xe541c783af0752 0x3400882590c96) (w 0x11241478edc8667 0x34e41998dd91722 0x69c0a081130266 0x3bc42bf8017016e)))))) (q (q (q (q (q (w 0xbbc73d41338e42 0x350a199c259071e 0xe2c1c883c50546 0x1e41504ba784b2) (w 0x27545c0855f0ab2 0x38e47348ba70e2a 0xccc4d78a570422 0x5c12c838f05de)) (q (w 0xc1c6d684dc85df 0xcce32e83c3078e 0x15fc5c88449051d 0x16c40f085f6851f) (w 0x1b8c3af820d0562 0x1a9c1a6834b0d42 0x265433186990d3a 0x25f44af89611d26))) (q (q (w 0x1d5c3aa876114b6 0x36320f0c5bf0ea6 0x12242af85590892 0x782106c5890b0a) (w 0x1941478125023e 0xa0c1908e03041a 0x836325893e83c3 0x20240f088a90cf6)) (q (w 0x4cc1778e7d1dfe 0x4ce3908ef1002e 0x4ce099817d1dc1 0xe3a0f0c64b0e45) (w 0xa3e57b81e703ca 0xa3c418867b03c1 0x157c5df8e9883c3 0xbbe09680fb159e)))) (q (q (q (w 0xbbc19c833b1759 0x84473d851505da 0x192c75b89af1b0e 0xe3c6c08391075a) (w 0xbbe00a82ed1dce 0x8323afc5bf1dc2 0x19443af893b0cf2 0x1c84778801703c2)) (q (w 0x5ec77041e18266 0x4ce09981e116f2 0x31ea0f0c5770aad 0xe4442f41338266) (w 0x1c861878192841b 0x25220a0c0b70281 0x4cc32589530cf2 0x1d7e0be872a8267))) (q (q (w 0x36a404c07f1851 0x4b419c485f80b6 0x24fe1a68e30825b 0x1c9a426c84d07e5) (w 0x127442647278586 0x84414c495f87de 0x3464d49618586 0x2cf47734b7980fe)) (q (w 0x3b9c5bc838a967b 0x79c6024b7995ee 0x1ef442f87e0974f 0x2aac2e9860890bf) (w 0x376a63dc3f31853 0x2cac1518dad99ea 0x2aaa701c3910abe 0x28e42254e31898e))))) (q (q (q (q (w 0x13545134a35946a 0x3403284d30d32 0x10b4218815680cb 0x337666e88b88863) (w 0x12dc3de86790f71 0x2cac15182a90c16 0xe2c2e983910d1a 0x26bc2af807f14ae)) (q (w 0x3014176828e896f 0x39f628a8ef89cdb 0x39ec1f98e6d096e 0x15742b7826b135e) (w 0x2bdc00b8557162e 0x170a25bc1331c3a 0x19e42d9884711c2 0xa8c152828510be))) (q (q (w 0xd2c1a783c508e6 0x2f444bb89dd0eca 0x122c242874d0e92 0x135471a84fb0906) (w 0x12f475b84d307f6 0x39ec2ac843d0ca2 0xe4473f8e7d1cd2 0x1cc2248a570716)) (q (w 0x39b43cc807900fe 0x156425b826b002e 0x3b92142ce1d1406 0x153470e8e6d0f32) (w 0xa1617b84b7050a 0x182225bc72714ad 0x4c55585bd0586 0xa3c22582ef0996)))) (q (q (q (w 0x155c2ac8b9b096e 0x2cf428a83a91c06 0xbdc4d78e7b1d6e 0x19445538af7002e) (w 0xa1609982851c3a 0xa3e2e98b1b0875 0xbbe0f881051075 0xa1225bcaab08f1)) (q (w 0x5f473c42858c96 0x1a6a142c28502f6 0xbda2d9c07d00ea 0x363c3a84285850a) (w 0xa1632582848b87 0x12fa58dc1e11199 0x12ac6df44bf8986 0x2cf6250858e8987))) (q (q (w 0x2b8a6c7c1771d55 0x9641c74ae38186 0x340be8c9a9b7f 0x380e22385549937) (w 0x38d61ed83dd08f1 0x1dc25b4c17316d1 0x3112736c3ef08b6 0x180a2ebc5d70b4a)) (q (w 0xe3a2d2c5a50b4e 0x5f42ac4337866e 0x2d642ac4c45888e 0xaac4e44e7d8892) (w 0x133c5674eab936a 0x380e7018aec9dc3 0x1c5a772c4491935 0x116c5084ee7856e))))))) (q (q (q (q (q (q (w 0x7160e287e69de3 0x27b24adc95b1bed 0x129c6fbc49b0af2 0x3bfe1668d869df3) (w 0x2bb278cc13b071d 0x69a78dc3ef0992 0x1b140234f1d993a 0x1e9c65a8890808f)) (q (w 0x9646274cb59106 0x3c8631f8b969e3f 0x69a791c4a117b9 0x4fe09f8f25817e) (w 0x1f02793caa510f9 0x33cc2c34f29812e 0x2eca679c48b0132 0x25124f1c48b13c6))) (q (q (w 0x28040cd4f2b9702 0x3cbe1648e069e5b 0xf1a798c34b0d41 0x6240684f339726) (w 0x3cde1048a3e9e6b 0x1ede3db82090f4d 0x3ce61758253028d 0xe2252ec59f14b9)) (q (w 0x1e5a79cc38b1e72 0x92c1c64f3b9376 0x2e4c1e04f3d8722 0x5a40f283869e7f) (w 0x5a62cf8a5d1376 0x33422cfc25903c9 0x29761e182a30722 0x22426c9c2a31b25)))) (q (q (q (w 0x27f27a0c93d0412 0x28046cd4f43822e 0x25c15b8a509403 0x17662ec85f69e8b) (w 0x119c24680990de5 0x28027a3c8c70f56 0x29741e34f49822e 0x3d2e056804294bb)) (q (w 0x308a7a4c2091e91 0x3d361d28d0310da 0x201c4488caf0f4d 0xb1c6b2875a9e9f) (w 0x3bfa7a8c3a51476 0x31c40d34eff85a6 0x25ae4b58d9498e3 0x2c727a9c2030535))) (q (q (w 0xa74135466d8cda 0x3d5e5b888209eab 0x256e2c8895b100d 0x140253cc20914f1) (w 0xbc21d4f59940e 0x32ec4084f5b8076 0x22327aec8f51106 0x3d7e486881b1976)) (q (w 0x2bda7b0ccb11975 0xe411149ef93de 0xda41b18cce9ec7 0xa64634829c9ecb) (w 0x2214453890c98d3 0x36943d94f679026 0xe941b18b969b4b 0x28ac1e64f699a26))))) (q (q (q (q (w 0xe946918f6906c6 0x25c0cf43cd9a26 0x3dae15b89cc9ed3 0x2a423f4f6d812e) (w 0x104c22487229edf 0x11542fc441388fa 0x123c3a987750b0e 0x3dce05184709ee3)) (q (w 0x1ef27bac49701a5 0x3d40c94f77856e 0x34b669683c69ef3 0x67a7bdc34f14a1) (w 0xfd423f4dff9bfe 0x1c6a7bfc9011efb 0x8ca270c4e101be 0x394033826d003a))) (q (q (w 0x67c06880d3033a 0x992119c301012a 0x39403680290452 0x67c0ce828b0512) (w 0x8a618086d70d62 0x394014806d0d4d 0x366c0ce828b0512 0xa605186cf1312)) (q (w 0x1d72132c5eb10c5 0x9b62c487bd1c56 0x25dc1e382290789 0x53c06f819a8453) (w 0x4ac39140df822a 0xd8443141158262 0x34ac76b471b86ce 0x3b5e08b8a909c57)))) (q (q (q (w 0x3e062728d2b05ed 0x974080813b09a5 0xebc0f08c270712 0x3e0e0b28f811c3a) (w 0xe2c13b86951c39 0xeae0b28f830756 0x23ac49880f50a65 0x2fb62448bec8a67)) (q (w 0xe221d5c3ab05ed 0x34ac0b784d30202 0x3e0417b8f83875e 0x2aec5904f859c3a) (w 0x1b44367897d0e1a 0x14b47784abb869e 0x3bc647589310a4a 0x66c0ac85030aad))) (q (q (w 0x25f43868bcc9f0f 0x2f3a5e6c6d10d9e 0x3b5c7c34bcf8e1a 0x2084286834f179a) (w 0x1f844a984f70756 0x24c4508845b0a52 0x13827c3cf8511d6 0x53c0a8801b00d2)) (q (w 0x1b5c36489c30336 0x264c616879508a6 0x188c1a481170cbe 0xed400b86931126) (w 0x10643f08f871192 0x284422d83f30a52 0x24bc475893112a6 0x3e04286884f11d2)))))) (q (q (q (q (q (w 0x3bc449183ab1042 0xebc17b43ab9f0a 0xeac293845b0d2a 0xeae7c288eb1262) (w 0x3e141d585031c55 0x155428187708757 0x14ca1d5cf810756 0x1fc0c9838d061e)) (q (w 0x34ac6b784e500e6 0xbdc0b683af188a 0x248a0b6c3ab1c3a 0xeae24184890b1e) (w 0x1c9434b8029150d 0x17e420e85e508a2 0xeac7b9846f0bf6 0x1cec26a84e509d2))) (q (q (w 0xaac05182290efe 0xa649788e9109e 0x36721dac4890d65 0x296c1e28e770722) (w 0x16243ae875712ee 0xb92228c4890556 0x2152299c6290df6 0x13bc27683ef0be6)) (q (w 0x5645a088208d67 0x2f3417b8c751552 0x1f841a788eb1262 0x14dc29c891312a6) (w 0x143447589310a4a 0x13b427283ef07d6 0x20846ee8a908a6f 0xbdc63a8aa902b2)))) (q (q (q (w 0x24c40a5854709ee 0xe4427283eb11d6 0x14dc27784ed0d26 0x108474345398caa) (w 0x198c2c485850d4e 0x25f44ea811f0136 0x1c4438a819b033a 0x35c237dc3c3179a)) (q (w 0xcec1a28893026e 0xe0439180190df6 0x1fec4318a4d02b2 0xea45678aed18ea) (w 0x23a449782f702da 0x13941f5850d109e 0x1a4c1c8868f04fa 0x14dc49184ef09da))) (q (q (w 0x14e43f085291226 0x5b6475893107de 0x14de392842117ed 0x5b44108aa905ed) (w 0x38ea0b6c4ed09ca 0x394441087bd0232 0xea44318aed1552 0x1a3c13e84e505ee)) (q (w 0x1acc4a686930722 0x149c48984ef09da 0x1f8447583ef1262 0x5b60b689530a76) (w 0x254a29cc5230b09 0xab44b4453b8c82 0x1bee08085568d67 0x24c4431832f1a09))))) (q (q (q (q (w 0x2846114877e92d3 0x2a1e39d86c101a5 0x79a5fbca0b09f9 0x33da682ce470176) (w 0x391a6b8c17b01f6 0x367617681e7066a 0x3a198c331071d 0x38ae12c8ced15ae)) (q (w 0x2f545d5845b0c09 0x33da73bcddb0ba2 0x284c1944f739472 0x3e0618986929427) (w 0x69a7c2cc9709a5 0x246aa4f879a1a 0x9640f14d55801e 0x36c039827e83c7))) (q (q (w 0x2ec6a34f8988fa 0x3e2e12d825f000a 0x97450680051a8d 0xdb41b28d869a8f) (w 0x3e3e6708b969f1b 0x19c42e8823f0c11 0xd943384f918ba2 0x3d6e7ad8ae49f27)) (q (w 0x2d6440480bb0101 0x3de42ab4f958892 0x256c0cd416b82d6 0x97403f8c9a9ef3) (w 0x18840f48c5a9f2f 0x1f3408d887c83d3 0x3c9e5c98f2698b7 0x2e6a7ccc56d1755)))) (q (q (q (w 0x56459d4f9b8af6 0x116c5c28559097a 0x19be337843a9f3b 0x33f27cfc5e915d9) (w 0x2eba67ec00d00fe 0x341c6674baf8c62 0x1a4c33883131a0f 0x18c42f585fd0c02)) (q (w 0x35140f78be704d6 0x27c450184ad0966 0x3e86047856d0b1e 0x11ca12dcf9704b5) (w 0x28144ee850117d2 0x2dc409386d10da6 0x10f40ac87809f2f 0x3e8e4f8855518ea))) (q (q (w 0x1f643198f810ce1 0x1ab433845fd8bfa 0x3e0650d86928d5b 0x4c51486871f21) (w 0x18c47c84a298b4a 0x1694572800907e6 0x11f42248a291cf2 0x28a632188450c7e)) (q (w 0x3e443448b9705ed 0x2fc6a38e790026 0x169451480c30172 0x190432186450c7e) (w 0xfcc50d8b689453 0x19c453b82f696d3 0x7cc0b98b690b9e 0x190c422863f0b4a)))))))))) (q (q (q (q (q (q (w 0x3e9651486330c82 0x13d26dec0b91b79 0x11fc18c803f161a 0x2fc1f98a1b1f02) (w 0x18cc7d28d4b16fa 0x190c42285a51452 0x2f9a514c6411b7a 0x2dbc17b4dbd948e)) (q (w 0x18c47c885a50012 0x132c27a4fa58bd6 0x3e94737831903e6 0x112431886931f22) (w 0x18fc20b83f31436 0x190c4228dbd0bd6 0x3e4473743198b4a 0x13d62f58689082f))) (q (q (w 0x3944044816b03ad 0x39f427a8e790026 0x2114432863f0b4a 0x105a044c5eb0c86) (w 0x17ac31f80890d0e 0x15342a881028113 0x40c66d82f68207 0x2d64224855c8207)) (q (w 0x50c08181f309a6 0xc5418983650d26 0x22431986710616 0xc641f585cf1eb6) (w 0x21146de85eb1452 0x190431f86450c86 0x27c2044ce350b4a 0x12040478b13132e)))) (q (q (q (w 0x236c1ed84a30906 0x40e25388d907ba 0x238c31f867911d5 0x40e081880e8287) (w 0x399207bce5d01ed 0x2400780130c7e 0x169c2f5868d0bfa 0xa8c67a8be6801f)) (q (w 0x12742518cd7078a 0x7f45f340138722 0x161c3ae89770026 0x40c24e84a30906) (w 0x129c31f80f7001e 0x17ac68a400f8112 0x4e08184a303fa 0x3de51581471e01))) (q (q (w 0x4c07b863f0321 0x3e02007c089001e 0x7e455586310946 0x161c75c40138206) (w 0x39ec1e1871513aa 0x19c419d80130722 0x1744555863f0c62 0x129c241800f03f2)) (q (w 0x75a007c0890206 0x3e0425584a7076e 0x128c00781ff0c66 0x37ba007c0890206) (w 0xdb473740138b52 0x27542c485171d32 0x39ec75b83c30e2a 0x190c75c80f78676))))) (q (q (q (q (w 0x129c2418bc90c7e 0x1a4c35683130722 0x3c2af81030026 0xa8c4ed400f8112) (w 0x28ac67a855f0722 0x40e4608a031236 0x40c2518e671435 0x5ae31f8483094e)) (q (w 0x18fc3498e670025 0x2dac57982f68323 0x129c081849d16d2 0x351c31f81910906) (w 0x1a3c2f582830c86 0x128c32281430026 0x1804683414382d6 0xc4c334868f0bd6))) (q (q (w 0x322406180130d5a 0xc540a1826a862b 0x129c081816b0322 0x1904044800f0906) (w 0x22615e8d64801f 0x39a2081cf9f0d1d 0x15620a1c00f0c7e 0x66a0b5c68d0706)) (q (w 0xf120c8c09b1baa 0x385445c4315856e 0x146c08c84fc8633 0x12762558606882f) (w 0x241a27ac64b1ba5 0x25ec0ce45fd8b0e 0x236e2e686088c03 0x27324bdc03f0875)))) (q (q (q (w 0x67c367870d1c7a 0x9745068f1c932f 0xe8415c8cd093b7 0xec20a43a184a6) (w 0x28a61d28daa882b 0x204c4ad8b5f17ad 0x308a5acc7d5110a 0x1ec144825d0546)) (q (w 0x30cc1c486ef0496 0x113c0cf82e10da6 0x22143ea895b0692 0x219c6ec83a5122a) (w 0x17743594b699026 0x1b4c52d86ef0bf2 0x85414f4c23855a 0x321e5838c8699eb))) (q (q (w 0x341e14e8f630531 0x28c26b2c2ab1e85 0x23c3ea89fd0226 0x25dc6d94def8556) (w 0x157c2c3875d0c7e 0x4c44e98ee51142 0x26447a8179034e 0x5c40d887b3092e)) (q (w 0x221410483bf1bde 0x22866ec808f10ce 0xb76358870705b9 0x15942f28b73122d) (w 0x1dfc2c385f90abe 0xab424b82dd0eba 0x1fcc08981b70f66 0xb760bc81ad034e)))))) (q (q (q (q (q (w 0x22ea6d9cde11225 0x8246ec88a105ba 0xb760478867110a 0x17742da85c107fd) (w 0x1a74394890f0bc2 0x296c143832b023a 0x1c4c4c489f30ec2 0x234c41e89b50e1a)) (q (w 0x28c04f809b0412 0x3a2c6f343ff8556 0x221445d83ff1432 0x170643382dd1026) (w 0x1f541a48e8b151d 0x364c60545e18392 0x147c2c347299a26 0x1ca448b85651672))) (q (q (w 0x1c0c38286ef13aa 0x3cb419581591ada 0x1fcc3ea895b0bc2 0x27c2e081c30392) (w 0x376416e88131b4a 0x824469883d1212 0x219a16ec867110a 0x27f43ea451f9bda)) (q (w 0x5e40d38113036a 0x22ec155808f1b4a 0x204c6b28da88b83 0x147c45d85c10372) (w 0x8246ec82dd120e 0x375216ec867110a 0x204c7b3819d02ba 0x147e44288d3107a)))) (q (q (q (w 0x1fcc1cc86a10362 0x1bc43ea86d5037a 0x28fc1a18341067a 0x22ec1558eab0516) (w 0x8242d5883d1212 0x36ca2f0c867110a 0xcac48b83490ce6 0x1b4415189e11a26)) (q (w 0x1f544ad89c31ece 0x17840db81c91026 0x221410485ab1bb2 0x13a339c2dd10ce) (w 0x1bcc11b804f8852 0x1bc435f84971eea 0x3aaa394c2ad0516 0x38cc1cc81ed067a))) (q (q (w 0x20f448488bb147e 0xab414589890e1a 0x1ad435287291b96 0x234c41e851f02ba) (w 0x1bc436a8eef01ca 0x48c4ad82090516 0xab416e8f67022e 0x16ac43386730f66)) (q (w 0x370228fc813110a 0x3aac51f8233092e 0x147c3f981bf1176 0x24244098f6712b6) (w 0x1afc2d588d3107a 0xab414586f10daa 0x221410486730f66 0x22ea119c2dd10ce))))) (q (q (w 0x6d43ea8bb50376 0x1c922d5c8670a3f 0x53426d87290d76 0x1bcc2c3801d0852) (w 0x125c7b88f751372 0x234c48485ab120e 0x1c3437889d50d7e 0x1ecc156828b1312)) (w 0xec8670412 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,9335174030109896728768),(9,76473745672688416541237442),(11,16644579511),(14,35560378420225992982515738455102906382),(17,8296332496021207130562548075782162),(20,344405968933519757765236859420712928403487),(21,846849518089030855946956030024),(26,569517707961641409315949715604),(35,4694442991860514126867617576783566700420407306),(36,84629271881429188815798289),(37,136355885326525),(39,9740353770871360397318),(47,62871559003804801206173836),(50,329428892308288283059520311762498661531654),(53,55497419007051623021921723318199173186),(67,39216363952735839507381492535377657994),(68,8892204445222357557421),(98,62871780463815627174445190),(99,139104932995265),(103,5517469059042582719095983793340422),(111,86448526675474818955157523),(116,68623707732133345900019043124610875426),(120,134700644655253),(123,41377130241825962327963899613218996284),(127,1099011912359174291),(129,9335151512112028336334),(130,873791246241448070),(134,12987597822153831710808),(135,1103480874954039442),(138,8928940288138948984946),(150,6789226075724599992467),(151,7932973744041330139274),(153,9150666050926625734753),(157,968376735967305887),(159,968387730009702535),(160,7932924206644854997131),(161,9335174030109896605774),(163,1026919683100868776),(164,7896026205551691227270),(177,163425615864559321056148537350),(180,73449401725068867697614982),(181,9335119965472079437995),(182,76473487292155195501846575),(184,842260551761551502),(191,837756402579759239),(200,7890565457472276409610088747319311),(203,240186967199489090452912824335),(209,106115355631712),(226,1013396787307986972),(240,139102315061402),(241,58639802121817036587942022),(242,873792345753075846),(243,873796743799586950),(244,74962403921707350382624946),(246,14905419600110310195234),(247,8892357587952331268290),(248,873793445264703622),(249,873797843311214726),(256,107214464712872),(261,2089335797133173826439968242941962),(262,175934545535041),(263,10847144907794660253702),(271,100067437764751),(272,1035927981531660455),(273,1035927981128999046),(276,8782530966338704686193726175043598),(277,1188999232510689289),(281,529893954117243586633303646294),(286,128104850071694),(295,2170465435547780508135207559380998),(296,10994736881380184383498),(298,72844938756707060769087634),(301,1089988769246183595),(302,95669055742090),(303,102266125508746),(304,1523827),(306,76473487400254785128300658),(309,1425454),(310,4908699685272983355842388927381551),(311,18112759891526742782501742838389424141),(319,130302598029450),(320,9150666047630171045977),(322,9150620989088540336225),(327,40047374898444427758836872034806734993),(329,819754099772031030),(349,842269349196734606),(364,8855504605810728960144),(365,1080969475564880016),(366,529893954117243561893620793359),(369,842269899086880907),(370,11289920815357093109778),(375,7158174469095842463878),(377,837769598330101906),(378,1089971177462849682),(379,1982650),(385,3579082725447916797974),(388,127243722429311588778786836),(394,1441214007528095761),(396,9150512907648506642489),(399,1139544861982597307),(407,8412557571359201657000),(408,842274847426166938),(409,511837851484241252484701048062706379587618),(411,842273747041992855),(424,990907380568522946),(425,106115153797167),(427,9150593984536695742522),(428,76472970675220451356410024),(429,1117010367815549017),(440,1116998273120780440),(442,1116994424628682904),(458,58639839069350577686372486),(462,2515266397298923014271456770277404),(464,873804443132747949),(465,869297544366366874),(469,73148129626917696531210319),(473,1139543209829400749),(474,4169401058206027399182),(478,76169411027718040785748122),(480,19647258430254539801411598),(484,927839939864977546),(485,869298643676774542),(486,626472924439766858985140256943),(498,14794739153262386675778),(504,139102516641946),(510,103375480398456633684475911),(511,291300483519092162199400298352145716207631),(512,12027736546106405347334),(513,12027736550504451858438),(519,1040449725315760270),(521,73148535419309650628165746),(522,963883583378350223),(523,12618117929806504124441),(531,479173073410974450647488144720672986374158),(536,7416487435122425118868),(539,14094123101),(545,1585329197751664719),(549,113263389532298),(551,2066283061724846432270),(552,5132053810958133362695615984181295),(556,8412710712440109154446),(563,1080969473349263407),(571,68916704750315353595338895),(590,1085497266461343889),(591,8412670175645416308881),(600,8892357580805304238225),(603,72846193301955953345216706),(605,1080981022584717456),(607,19109680895795185690677187267669344262),(609,132505043869835),(610,1522279351851835410),(617,1089988771796639890),(622,931043344219167655751412285492),(624,16617236399593237087901235419493253126),(634,1094492370080809017),(642,9335079440223466274955),(655,792349635115919296843135508527),(658,8412728726839155589314),(659,9187505488733838868674),(660,8412692696941886718105),(661,1139544311153000629),(665,307044495029234019142147137554),(667,4549863866991713334727723922855662039916445762),(668,1585333595798208537),(669,133056410091634),(673,9187505488733100589209),(675,1117015867454570648),(677,62476231120297846563851675032787419202),(691,307039356319737415769300418588),(696,1026942224498704541),(698,297137346941367964621597106216),(700,9335147007962980720844),(702,111230510303786039700488240),(704,1139544311555858619),(709,8855364996965891448886),(712,963870386016215063),(713,15906513073),(714,9003105606939358675099),(715,136355885244595),(716,1982691),(717,1884387),(719,7158178969948368552070),(721,116009685147786),(722,16175112400),(729,8486466158036507517062),(731,128106460790951),(736,306289690972417540617949634775254735044623),(737,102264380407942),(738,95669055742107),(739,13282160193960348811304),(740,1139544862318362829),(747,76171477306276165937881288),(748,111225640025577310462435376),(752,4340911079169087969237626700611598),(755,4103505916690493054526937070523963172245274690),(759,131957301805228),(760,138554371711148),(763,13577348635934797389872),(766,12987516751861974220880),(768,2398328957551734112270),(778,886468435529128895567408848966),(788,13724936101522781667380),(795,9335169527061702738093),(796,1117027414004367540),(797,134706416558269),(798,1094477526070542490),(821,279805884750227058823260405774),(822,5132066196709630097145450672554178),(823,616568194240501072015941640328),(825,529893954117243579486478065750),(827,16913031354),(832,4612231005115496538168),(834,7711175922554062979094),(844,14351864145614343323654),(845,8486466158039661658246),(846,14499438098204019736582),(847,14647012050793696149510),(848,14315123789751604543522),(849,2312442300355490579888528234397714),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,529900602323420399103912361998),(854,626472924513770026206316077240),(855,166582521921616),(856,3547439),(857,11142342353119804121105),(860,3033037474736217297269997036726999103628779534),(861,3350793),(862,3481873),(863,3514641),(864,3547409),(865,3350805),(866,3449113),(867,3514649),(868,3547417),(869,1734183115005848895502),(870,3416349),(871,3383583),(874,3514655),(875,3547423),(876,14499591230488700059682),(877,14794739135668052885538),(878,14499591248083033849922),(879,3187015),(880,1445699466153213966),(883,3350823),(885,2629935),(887,3481903),(889,34155991687194967395319822),(890,3186995),(892,1819518576525467666),(893,120958292803731),(894,3219829),(895,170980568432728),(896,299601136580997818180438376462),(899,3547447),(900,26296165934664916056399889),(901,932325396946477086),(907,4169432579004432842800),(908,2515308503280075497716417898545186),(909,8929093428119875035250),(910,3318087),(911,14942313105852063088706),(912,66497856869826268782346380),(913,1089951383434608754),(914,15052993570294320398402),(915,1085468127255666827),(917,1116972981198831736),(919,10552528517534444871711),(920,55497418957532510145617503549334413330),(921,15033172027),(923,2951834876848101343246),(924,3514703),(927,3187027),(930,2810177),(931,918845935957803149),(933,3514711),(935,3579082729848245289016),(936,80273610948714),(940,3023201),(941,9334921798841869369497),(943,9150427318912206028920),(944,3383655),(945,3449191),(946,3481959),(949,2271889873848535090615370251567138),(951,11142297321521979711530),(952,1089992070465749194),(953,4316799350066922192914),(955,36574286196933771584536624),(956,4169450606599229603919),(957,122408203798455938494070850),(958,3579064711052628934726),(960,2914918868503522131982),(964,8929066404873044705419),(966,299616249371394748043229347865),(967,1441187618846343197),(971,842270998531358858),(972,116011027513491),(973,139104529899677),(974,3383631),(977,282270278373146871828672757766),(978,4169432588351825379376),(983,4464634531228745654297),(987,8486322008206566809616),(994,1008923974476578905),(995,596757225045801650684908077250),(1004,98967590600810),(1012,1085497266528657577),(1022,9150404801458388541468),(1025,1139543760994525341),(1026,8929215041255417454797),(1028,114363102224523),(1043,76473524055024664103305354),(1044,74962293209726508034818217),(1046,819735405792378934),(1048,837749804301860922),(1050,864771402066083904),(1051,136126074233601554334350604022784301588486),(1053,102266662387880),(1055,963869287847886934),(1057,1008886590141939808),(1058,1035945575999725773),(1060,20106601897586841678289148997976522786),(1062,5132063720829625326867595944067266),(1064,1135039612819472588),(1066,1139544862251253964),(1068,1135006073687965820),(1070,4169432588351825109009),(1071,4908858160339018662918310913572880),(1073,1089970077414260850),(1074,1139543211977146575),(1077,1585333595798167632),(1078,1139544862250991793),(1079,113808983597127),(1080,7600878300365559554063),(1081,113804889874447),(1082,4169450602750334599185),(1083,111611974123661),(1107,31131869213123432016953358),(1133,1085494517749383337),(1139,8892326058356624605360),(1180,7121285487298574753916),(1183,1441218405574451217),(1194,16912957623),(1196,106115422896285),(1197,963870386419859479),(1198,12322934001327489499206),(1199,5132063720829625326864846963671234),(1200,1085468127255675049),(1201,1026942225639678146),(1202,113813011112078),(1203,911181903773496907051444265040),(1204,626470806790395641032617558130),(1205,1292595219824869423),(1206,626472622208528135257591349429),(1207,9150620988537844391975),(1208,9150621011627119288416),(1209,9150593972441799458873),(1210,103366643605651),(1211,3547457),(1212,238048629948464),(1213,70125667467947568205463687),(1214,3449209),(1215,36574175471422335386845231),(1216,1445722008624889912),(1217,4464634540573453647920),(1218,1292599621294161976),(1219,194068164870192),(1220,3383599),(1221,3088671),(1222,3247018815222519611406),(1223,3088737),(1224,36574175471427284195803161),(1225,4464634536726706651192),(1226,13872496542763753201752),(1227,67128042189048957772431842428108062734),(1228,109413622153383),(1229,34155733468823774910734358),(1230,3088695),(1231,29319845722911877269700630),(1232,3579064710499651502097),(1233,36573843430029008950460454),(1234,8855148803293056737310),(1235,1012721393541574235948121825294),(1236,4464634531777360625712),(1237,207260022423574),(1238,68916778559838786648817806),(1239,1982693),(1240,139104530301141),(1241,34156139369243293977493518),(1242,1441214007528063023),(1243,6493907013966452818001),(1244,1585329197751664657),(1245,8965991420966902775942),(1246,11437526296992653131814),(1247,8486430102296889712670),(1248,1771099123350428139534),(1249,1288059732078305294),(1250,139104596893867),(1251,995401079087431744),(1252,1445681871819423758),(1253,1771099121151404851214),(1254,2398346971950243561486),(1255,851266649557827642),(1256,1292595222710714416),(1257,963850593868234838),(1258,3514721),(1259,2892097),(1260,176478126571600),(1261,529893349359176874090021732504),(1262,3481935),(1263,255041945181199821217651351566),(1264,3449143),(1265,3579082724898160984081),(1266,1134987379708313724),(1267,8412728729037776216258),(1268,76473561164708137047490754),(1269,139102114128026),(1270,8412728724089973891266),(1271,107214867251356),(1272,1802435),(1273,3383607),(1274,299616552525258912430752473110),(1275,4464634531777360658488),(1276,238048629981232),(1277,11843201539279130247199),(1278,2398324453952576495638),(1279,1292563332980850710),(1280,23878351220449002249248790),(1281,16980418780),(1282,3449175),(1283,2810143),(1284,3247018808625449877526),(1285,3383639),(1286,95669055742095),(1287,10588822942266880737311),(1288,7484456751704997779061102092738574),(1289,26599578080273431238426646),(1290,26599578134329822517215302),(1291,116560246309013),(1292,9150548936445525671993),(1293,1139536064882999490),(1294,9150593984536427307062),(1295,3579064714901121007638),(1296,9150548918297141125175),(1297,9298028306845622304814),(1298,932341891634380959),(1299,14315123807345938333762),(1300,7896075762192169656406),(1301,16980418748),(1302,869297544769192109),(1303,1139516821147631770),(1304,102815008735374),(1305,67706745750898610778406958),(1306,7527185909015792271510),(1307,842269348257251467),(1308,932341340804694166),(1309,1085473625686343855),(1310,93698687838109396166205462),(1311,2398346971951317434382),(1312,1508772402132869200),(1313,2744607),(1314,2941271),(1315,1121528814205788361),(1316,3247018808625449869326),(1317,10552528449914211328031),(1318,120960373612683),(1319,1134992875118403645),(1320,2398328957551734079502),(1321,842269899086766219),(1322,9150670557827942449320),(1323,76472970648196653763477643),(1324,132505715417264),(1325,3481969),(1326,96721223748140282277273656),(1327,1441187618644942865),(1328,13557252179),(1329,10335445067),(1330,8707908161061572706400),(1331,64987400553562886739443847),(1332,564565645425489045818807885974),(1333,8412683687543608770754),(1334,936862535436583047),(1335,1135044011469701289),(1336,14429339750),(1337,117655395418198),(1338,7651246166),(1339,102816753819802),(1340,31131869222130632009891854),(1341,16624574910307145563291670),(1342,2028404384168011861222355525255174),(1343,1896143544348737592),(1344,13872496542762679066649),(1345,9150593954294085918775),(1346,626455695217627941818929987648),(1347,12359678843745009254408),(1348,1116998267818156087),(1349,16711041110),(1350,136355750281302),(1351,8053997654),(1352,7651115062),(1353,2398346971951317467150),(1354,8486322025257252348046),(1355,936862532081139847),(1356,4464580488031405129753),(1357,837765749099577482),(1358,9298167940976408625341),(1359,9298167931629888307354),(1360,11806758478171301486648),(1361,123616539322239865447612450),(1362,1116998270905163831),(1363,9335169526511208620205),(1364,120960373448863),(1365,8892357580805304344770),(1366,13872496542762075086873),(1367,11843354666614263267366),(1368,36572404372303933834919974),(1369,1441218405574565936),(1370,111225640025575111036100625),(1371,13872496541113814548536),(1372,932356185352691847),(1373,86749762600709384632279065),(1374,7084261359569871495198),(1375,1116999922856960055),(1376,9335079437474352136386),(1377,626472622208469595058162983050),(1378,1117027414004408500),(1379,34154552728568326877552662),(1380,2398346976349900914710),(1381,68916704763853643288092819),(1382,139102986346675),(1383,120960373448851),(1384,139104060407989),(1385,1139531663749259406),(1386,103915594293390),(1387,96218677321870),(1388,3579060207452397428761),(1389,788221204657979531),(1390,968384981230633102),(1391,175933739245628),(1392,1103514963975757970),(1393,7637740263871517638790),(1394,1085481323139809415),(1395,67707557569797681046585496),(1396,72846488431799447537066040),(1397,788222854663643278),(1398,120960373604556),(1399,139102985756733),(1400,1085497268072218825),(1401,102816283967647),(1402,1080977169931051089),(1403,1597594),(1404,282280555201983913344918634514),(1405,1612416766616289350),(1406,8264825944947636494359),(1407,1085491220020134095),(1408,16912924726),(1409,1139544860908855483),(1410,3579060207452397232153),(1411,792729753027199111),(1412,1139543762806513837),(1413,932336942758183047),(1414,950371132476932238),(1415,133605092835482),(1416,1026944424931295426),(1417,1026935627563204762),(1418,968388282987135177),(1419,14094540954),(1420,74962293209726508034818248),(1421,7748497288408465375296),(1422,9187505493132019597506),(1423,932341891634348177),(1424,13872496542762007986201),(1425,299615645646426766220475121711),(1426,1693488158186733624),(1427,932356186829086879),(1428,1085491219147604166),(1429,3579082729848245289008),(1430,133605428011155),(1431,1585320401323089945),(1432,139104597319868),(1433,2398328961401300058134),(1434,6715263390866586460175),(1435,6715398548333900587023),(1436,1585335794821431325),(1437,3247018815222519644182),(1438,1013430876934627529),(1439,6973675491067398676618),(1440,1288077324264357913),(1441,2066283061724846407694),(1442,1441220604597829661),(1443,4169319985712931749905),(1444,103366643826847),(1445,14352192925980401221638),(1446,3579064714900986707990),(1447,8412728726838417309849),(1448,931027632500442595834974445593),(1449,76473081513324626279194778),(1450,134702725243050),(1451,1288061931101593622),(1452,529893348768790945002611425306),(1453,2951834876848101310478),(1454,1396214294534086678),(1455,1292563883072307222),(1456,2066283061724846440470),(1457,13577312604388730871887),(1458,3247018808627060531226),(1459,1585333595798102089),(1460,42041865934176344295185756751248670734),(1461,1089975025887764626),(1462,193528878342232),(1463,1139547609687875765),(1464,1288077325875011598),(1465,1139540462862344379),(1466,4464634540575601393744),(1467,4169401058206027432006),(1468,73147908139928159322849414),(1469,13577312603837364265008),(1470,114363102478471),(1471,1085495067438088337),(1472,1585329197751697487),(1473,13577312604388260962352),(1474,15906521293),(1475,1585329197751697425),(1476,1288077325875011610),(1477,130307229155533),(1478,2515308503280075497729613917339700),(1479,13208413754460270772294),(1480,7453178213453494149142),(1481,1116992773347090489),(1482,5718927562596719779862),(1483,8929070911221921120426),(1484,8929066404872709161106),(1485,9335169527061703000269),(1486,76473708765688919074701484),(1487,3579082725451138416654),(1488,2951834874649078087697),(1489,115462278439051),(1490,193528878342224),(1491,626456299680519723188659241094),(1492,11437373169657520209951),(1493,8929215041255417430220),(1494,4464580488581832212536),(1495,1139547610761928917),(1496,100949475365906288218857546),(1497,1288072926217846801),(1498,11806425149669825175577),(1499,950373334117474446),(1500,102266796220470),(1501,14765211731),(1502,3247018815222519644185),(1503,4464548965583463874585),(1504,75264561522086766211317954),(1505,1139544860908806301),(1506,12618009843415447429145),(1507,7158129430352400441490),(1508,139104597278893),(1509,4464503924087350042638),(1510,86749762600709384699387960),(1511,124528694463666546408955960),(1512,103674724075314193145274424),(1513,15532703509395867631641),(1514,120959836577951),(1515,1288059732078313497),(1516,131957301805227),(1517,100949106403997718168330257),(1518,626472924366137526820678467778),(1519,1089992070465708237),(1520,103366643761311),(1521,14765604891),(1522,14764564507),(1523,76473745632148872733720770),(1524,14764630091),(1525,9335169527061367455956),(1526,1445717609303179343),(1527,326709291889925485768097604504793173655582),(1528,132506990485680),(1529,74054676273597726984421512),(1530,175933739245624),(1531,1860035030454779926),(1532,103375628089503363965288518),(1533,130305953980554),(1534,76473708765686721662312603),(1535,136355885252787),(1536,122105197422654854925770786),(1537,1441220608087564344),(1538,9334894772295564476554),(1539,9335151500564941398171),(1540,115462278439071),(1541,1139516821147566234),(1542,76473524199153047258488986),(1543,1139544862318100653),(1544,102816485294234),(1545,12618036865563303231567),(1546,1540347076943732806),(1547,111612108570795),(1548,8929188018558074314926),(1549,103366643826845),(1550,869297544769175725),(1551,4624946528242012137263275554603152),(1552,8929188015255713890442),(1553,86744597003439445391958033),(1554,8486479672687237652682),(1555,139100771664029),(1556,596756015529623169253990858921),(1557,76473708738656327737770163),(1558,4464634536726975152184),(1559,123616834470152191827386402),(1560,1012731670370424791560442249250),(1561,1139516821147631786),(1562,1139540462862295197),(1563,120960373383315),(1564,133604220297363),(1565,132506722083019),(1566,74960522106096258035064984),(1567,1085485721589465289),(1568,1117015867454570701),(1569,851282596369686674),(1570,120960037904523),(1571,1094477525197996179),(1572,792729753027223687),(1573,87421443268750),(1574,932356186829086859),(1575,8486322025257252274310),(1576,896312544523829383),(1577,14765605011),(1578,1139544860908757149),(1579,14564368538),(1580,936862535235526815),(1581,7084369463005371957271),(1582,1094478076094881962),(1583,3579064711052628934670),(1584,36574175493945280184918033),(1585,9298086833846011830353),(1586,36574175471422335722389542),(1587,139102986313901),(1588,8597218666330316988586),(1589,7637771781922016583734),(1590,1040428282691272873),(1591,103366643761299),(1592,554655172496268449266531500182),(1593,136355885244596),(1594,9335079437474217869466),(1595,1085481323207401670),(1596,1103514961828012178),(1597,596756015529623170903258300585),(1598,9298023808193931911324),(1599,873796744135131270),(1600,8412647653798116016270),(1601,69520097636387947350704262),(1602,108202698242195238399959087),(1603,58639396293446314056859786),(1604,113812541137055),(1605,76473487377709849090875538),(1606,2398346971951317467174),(1607,1085473625619234989),(1608,1445686270402904102),(1609,56523849801464234482458638),(1610,12322780866295170981919),(1611,116009148244110),(1612,139101778206877),(1613,1089988771125354635),(1614,963870386017198219),(1615,15680196381248863199246),(1616,76473561182709339269857464),(1617,8486511180284925698087),(1618,76473524235177996792119450),(1619,1135039611141693582),(1620,1040445877024710791),(1621,1139531665762648237),(1622,1121528814205796553),(1623,4169319983513908494353),(1624,927828394320977935),(1625,12322888959833724805134),(1626,911196412064095052748571549750),(1627,31133086873890275574669337),(1628,12617969311018801094687),(1629,3209985700644520189966),(1630,12322934001327489499150),(1631,827016490278240978391219650574),(1632,7600923336362504347663),(1633,8929021365024385925136),(1634,11437373169657520111647),(1635,1139516821147066461),(1636,8412584591307564245127),(1637,564559297937638673671957897362),(1638,96768768458791),(1639,8412526042313250930856),(1640,7158183480145401471146),(1641,8892141388779454971934),(1642,9335169527061367193780),(1643,864790096045736000),(1644,58035339234529919429312576),(1645,111063292403859),(1646,8486466157489234174016),(1647,1094480267869478976),(1648,102816753819818),(1649,101716571013289),(1650,76473487157030168680571050),(1651,73146948904731627220058258),(1652,76473708765660331235451051),(1653,9335169510015111635099),(1654,842269349196808334),(1655,72846340947976033335263408),(1656,36574175471427282584936465),(1657,3579082724901046837265),(1658,1040428282691264654),(1659,115462546604170),(1660,788217356300238983),(1661,968370137823658119),(1662,73147502307052189104947339),(1663,1139547611231781052),(1664,7600878270131204579382),(1665,1139544862250991788),(1666,512565815771121345115649622159),(1667,8486322025807343861928),(1668,788223404620783751),(1669,8412728724089973784721),(1670,96768768532615),(1671,9298194954321929101383),(1672,111225640025577860217970735),(1673,1139516821147680944),(1674,9335115476166841483452),(1675,8412692695292820635790),(1676,7490215850328657715346),(1677,1139547610761617589),(1678,6899915549015916511403),(1679,16711401502),(1680,16241639454),(1681,9335174003719671251113),(1682,72846193360509896266252482),(1683,8892294512816187121750),(1684,238056146214968),(1685,120960373448861),(1686,626454483561325360477209296944),(1687,869297544030929050),(1688,9334894775044343488650),(1689,9150404799260976144438),(1690,74959009283906837427200087),(1691,1117015863091470423),(1692,1117015867252736089),(1693,7896134288640320413774),(1694,138548264124550),(1695,8929233021562488823895),(1696,1139516820946280621),(1697,96768768655499),(1698,8892344068353730928655),(1699,8486466158037782855851),(1700,9298276032309361516649),(1701,1085481323139948679),(1702,8265069165717538734161),(1703,936862533691826311),(1704,9150675058121249792105),(1705,1117019159009247337),(1706,68915929865478614002499726),(1707,8412584591307564245134),(1708,1116991675178483832),(1709,8412647649397385052299),(1710,8892272009660182266008),(1711,62871780364736984255660168),(1712,1139513522344280211),(1713,139104060448956),(1715,1121502422705234089),(1716,9150548930945954291766),(1717,13873054991866326212664),(1718,123615100178952994481725446),(1719,120959836577949),(1720,927844337710162058),(1721,12618036865013211848726),(1722,76471457997163262328856714),(1723,8855148803289835233310),(1724,10335526995),(1725,16912728094),(1726,7158178970498392998043),(1727,16912613392),(1728,1139513522210095258),(1729,133605092581515),(1730,846779546028318867),(1731,1026919682631098536),(1732,792729753094529159),(1733,8486430115490425069607),(1734,13825949774),(1735,113810125013131),(1736,10588822941716789379103),(1738,1441214007528095791),(1739,1441187618913443865),(1740,2914801762269296582678),(1741,1288072927291629590),(1742,512565816066305284040427913354),(1743,1139543209493766261),(1744,2398328957001978265617),(1745,1288055334031802385),(1746,7895918111459421577231),(1747,64684652508729581664346159),(1749,138552827273302),(1750,9335137990316284944560),(1751,7896017208799139078230),(1752,16913186902),(1754,157240296464410),(1755,133605428256915),(1756,932341891634380939),(1757,72846193301955953345183879),(1758,626472924403067048163364405442),(1759,842270998598467723),(1761,68916409579914167814668423),(1762,8892294512816187367510),(1763,932356184748441735),(1764,767579348133044891700750114838),(1765,963876433397809238),(1766,64684652625860011387723862),(1767,96768768655375),(1768,1035951623716331725),(1769,8966081495708430155833),(1770,117570471175457090184601610),(1771,1085473625216540847),(1772,14362820694),(1773,76473450448211047400054960),(1774,2398346975798534291481),(1775,9187577559522083152025),(1777,1139547611231649980),(1778,76473450484243692709707952),(1780,12322861933837510909966),(1781,1085495067438227601),(1784,14757953769650516557876),(1785,122406174417886809864421391),(1786,1139544311153205436),(1787,626471110977408107626031079618),(1788,123709823778905),(1789,1085495068646301872),(1790,513457640211603495),(1791,1771099123350428106766),(1792,139104060121269),(1793,120960373604491),(1794,1085495067035435153),(1795,1085494517279621265),(1796,9335174029558261653676),(1797,76473598089713781719760982),(1798,9039895505147516256450),(1799,11142189240628413808657),(1800,16913465464),(1801,1441218405574606903),(1802,9150512902143969075257),(1803,12885925952),(1804,11806461178466844139537),(1805,3209985700643714883610),(1806,2064626),(1807,16913268832),(1808,932341891634348167),(1809,1771099121151404851217),(1810,176473696845838),(1811,188030850195478),(1812,3288653839),(1813,68915671611061580860604555),(1814,26296165934664916056399886),(1815,7158129427602614665262),(1816,72846193315468951720419522),(1817,1441187618577784849),(1819,3209985700644520189978),(1820,932341341543014539),(1821,2398346971400487747601),(1823,62871559003796005113151628),(1824,1982589),(1825,842268248410013742),(1826,15237406969485557424159),(1827,932341341542989959),(1828,932341341543014535),(1829,9664700432),(1830,3210026235790281293849),(1831,1085495067505139857),(1833,16912678936),(1834,450657932477955240280648253454),(1835,10551929466763308425241),(1836,1012654901145611788609271324687),(1837,75263602025642968384438417),(1838,9335061411529963667552),(1839,8194885798074592952549515871928349),(1840,8892357563211104788625),(1841,289712426013869455805281026054),(1844,16242032718),(1845,12886425664),(1846,1090001416717254861),(1848,9150404794861318774800),(1849,96723215973965195295293487),(1850,130305953980587),(1851,189339823411245041700353088614673518629259874636472479),(1852,133050705985670),(1853,16241918016),(1854,120960239394955),(1855,16242229350),(1856,1089997559499972679),(1857,134702188167317),(1858,65289410679062857111486612),(1859,123314123386407213708361757),(1860,1441187618644992029),(1861,14362239062),(1862,1292601816894603293),(1863,36573585126071831024336951),(1864,4316911943906366947368),(1865,206716307021912),(1866,960671696029296936800586317853),(1867,26296534905579585715617823),(1868,16241590296),(1869,8966045427874118049870),(1870,235860076011608),(1871,1085481323140030609),(1872,282270278483854357868694290438),(1873,626472924439888456175079284882),(1874,16913399920),(1875,113643491624268673533354039),(1876,1094478076094881946),(1877,4169256925423617753102),(1878,1396214294466838550),(1879,93698687838172068329078806),(1880,139104597409853),(1881,1026919682966642856),(1882,626466576583175281590834577562),(1883,16242098262),(1885,73147908135406415270502539),(1886,106113140604956),(1887,869262905857409130),(1888,16644522104),(1889,12483543070),(1890,1139544862251032757),(1891,1523837),(1892,16107651184),(1893,12483739702),(1894,15033909344),(1895,1080963428250927248),(1896,2064570),(1897,2158003674857811199545077173846992892750257682380247670798),(1898,8929309614098476843024),(1899,513457638600810519),(1900,9335137974922652352681),(1901,12483493912),(1902,15436562534),(1903,9150512868060786516039),(1904,120960708993171),(1905,8855473044873370263623),(1906,1089988771460898955),(1907,4169432579004432842769),(1908,1288055334031769617),(1909,1522279351851835399),(1910,9298122867041077305433),(1911,86446092020557445413068826),(1912,626470808192514848562787999858),(1913,8929151952371149709393),(1914,65288783476259049662759048),(1915,1103502869280702668),(1916,76473524235189542268297410),(1917,10469466140),(1918,65289853522526062416937096),(1919,8892357570357997478059),(1921,97318457401487),(1922,97318457401482),(1923,9150454359204419666040),(1924,1067478468093370536),(1925,963853891262038105),(1926,106114751733806),(1927,6789226075724599992455),(1928,67706302970499545359835271),(1929,8486466127797655748697),(1930,9298167937122211668057),(1931,8855473062466562695215),(1932,7932942222693705703578),(1933,133605428469966),(1934,64684246680382504472526987),(1935,69520134529876093897367686),(1936,9187325328253854843050),(1937,42041886280969409677244766961652039874),(1938,932332544376094855),(1939,1116998272919207993),(1940,9297807599670978142223),(1941,12987588750082719842383),(1942,2066283055127776673814),(1943,1085494517279613073),(1944,960678044181140015910979174434),(1945,11807033199947460124720),(1946,673463562138358127848027463694),(1947,31132238202052500923998222),(1948,73450656103665879947215002),(1949,73449401720558119835222150),(1950,842270997188419627),(1951,5030488237821493635886841556418574),(1952,8855473083357954695207),(1953,2398324453952576544793),(1954,34155069282441684479819793),(1955,594269252609454745176567570470),(1956,31132754692872166214721561),(1957,59848285179029953738506375),(1958,626472622282310604104041676952),(1959,594266230811594686652995780634),(1960,76473450295073266436792473),(1961,792729753094307879),(1962,96768432914478),(1963,86447125038209080540717070),(1964,1292580927314640918),(1965,72846340893923491622494343),(1966,529900603209179365515435851790),(1967,569517102317950776764696772622),(1968,4178567610929197779327296697917471),(1970,75264044855604722401665196),(1971,4665484102188652691194403675619342),(1972,1288072926217814033),(1973,34154552751075877976154126),(1974,34155069282443883503075345),(1975,936862535235281035),(1976,1855545175393804336),(1977,7748420728314311917706),(1978,82211125134830995513655304),(1979,8928872712701510950961),(1980,86446092128651537480409114),(1981,36572404336261940998488078),(1982,114363101986887),(1983,8929160958470892666951),(1985,76473487305666550717440157),(1986,8929188018558074085518),(1987,6494042131302062342279),(1988,586846450401634976841080094856),(1989,8486466158038588162219),(1990,9187505471138766872729),(1991,8929070911222122463402),(1993,9187577554574280925337),(1994,936862533691736203),(1995,66494130168096287231303694),(1996,76473487328184548854448332),(1997,9335169527061703041229),(1998,71636972302845518765350934),(1999,9335137999114122969294),(2000,76473745654665222408093711),(2001,5132014196880455362742932077797390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576214,get4 s2576214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8dc21484db04dd 0x1bcc2fc858701a2 0x125c7b88f751372 0x1dd437889d50d7e) (w 0x536156828b1312 0xbec0a6851f120d 0x8cc00e832b065a 0x1bb44c489e10e1a)) (q (w 0x19cc3d982ad0516 0x20f4484820905ba 0x76433888511a6 0x7448686471d6d) (w 0x33542f28c60803b 0x2e044834233922a 0x294211bc55f0ada 0x22143ea895b0686))) (q (q (w 0x40417a426f9026 0x26e41158f7485bb 0x120c0aa858e8457 0x17ec02780d282ab) (w 0x13c2b68154809f 0x375435a822b120e 0x1b40918117040a 0x3684359826f1d56)) (q (w 0x20f44098da51dde 0x1b3c155888511a6 0x1af452d870d1312 0x26d438a89d50e26) (w 0x1ecc433801d0676 0x8242e0828a809f 0x221475b8647121a 0x1c344c482ab077e)))) (q (q (q (w 0x219c00e833b136a 0x23c649406d9bb2 0x54c1b681a70b2e 0x20fc0bc855703b2) (w 0xc4c1d783ad0d1e 0x17e4696855f0bca 0x1b44838497170e 0xefc6ec87b3009e)) (q (w 0x27543898a5b0556 0x7419d89b50e2a 0x19041b8404f90ce 0x741df890d0362) (w 0xb84579406d809e 0x82414383270496 0x2624155888500da 0xcec4da870d13e6))) (q (q (w 0x1b66ec8867003a 0x82419581cb12b5 0x26d438689f3110a 0x13c433801d0676) (w 0x72c1b8415380da 0x243400e83bf0c82 0x17820a9c04f02a6 0xcec1df888507fe)) (q (w 0x241c5398867003a 0x13c036881302a6 0x92c7c7404f9d16 0x747b38dff0c8e) (w 0x376402788bb074a 0x1ecc15681951b4a 0x33a47c7406d90ce 0x1bcc24b8dca82a7))))) (q (q (q (q (w 0x1ecc6d285bf055a 0x5561b581c9122a 0x157c69c8585120d 0x2f645b98cff039e) (w 0x5644ea8c0b13d6 0xcac79688f50e0a 0x5544ad806d1402 0x2214323890d0412)) (q (w 0x7419d88670be6 0x376402788bb074a 0x22ea036ceb7032a 0x1b4409804f0366) (w 0x241c67887b282ab 0x2434115c1bb036e 0x24543ea833b0c8e 0x31842f28e0084df))) (q (q (w 0x1ecc0dd89070466 0x9bc48a83a5036e 0x369c0aa87d5003a 0x22ec6ec806d1026) (w 0x3ada036c867009e 0x5566ec83a519fe 0x20fc0aa82771e41 0xe94036836906c6)) (q (w 0x746ec804f1176 0x13e1b08dcc803b 0x1a8a00ec01d1b61 0x1e544bb83c305fa) (w 0xad415887730cba 0x296c2ec85b080db 0xf1c38687130ec2 0x18fc48a85bf00da)))) (q (q (q (w 0x244c41e890901ce 0x16fc5928d0280db 0x2434036890e82ab 0x1b61bb83270656) (w 0x2974547825302a9 0x5561e183910be6 0x1e2c4878675122e 0x235403689f30e1a)) (q (w 0x244c32384f5121a 0x22ec6ec801d110a 0x86c723406d9d16 0x2e1c66385f88467) (w 0x5e479c426f892e 0x8aa189c90b1ace 0x24540d987d51442 0x382c436422b8626))) (q (q (w 0xe8449c43138572 0x245c46a8313079e 0xafc1b383ce8627 0x19d406481d30626) (w 0x15fc48785f30456 0x34e455b43138302 0x3ce43c58369122a 0x3cb4195815913e6)) (q (w 0x204c0e4833b12b6 0x221416281b7079e 0x244c323890d1216 0x1b47458dd9003a) (w 0xcec4c843618afe 0xafc6b383cf122a 0xd8c0b78f3886c7 0xc4c3f981bf0faa)))))) (q (q (q (q (q (w 0x22141b087b3092e 0x244c323890d1216 0x1b47458dd9003a 0x1b44878dd91452) (w 0x245431189f48627 0x191c48685f31e9a 0x256c33a89170faa 0xc4c48381bb039a)) (q (w 0x243c745891300da 0x244c31f8dd9110a 0x179418f406d9d16 0xdac67585548627) (w 0x245c5ac82371272 0x33241e786750676 0x2d1c21e8eb705d6 0x2b472387b311ea))) (q (q (w 0xb841c280fd13a6 0x80c6ec801d1216 0x1d4c03a890f00da 0x564047819d0d9e) (w 0x35ac48643619026 0x3adc48b86471a06 0xcec7b289150cea 0xe1c1298291079e)) (q (w 0x674368897d06c2 0x742f9890b011e 0x204c0ac890f1bb2 0x19744ad89aa86c3) (w 0xafc1e7833b009e 0x188c31785bf1b0e 0x242c31f8d03122a 0x191c48688130be6)))) (q (q (q (w 0x746ec838704a6 0xa5a1b1c90f1b56 0xe1407e82eb1996 0x7448588d506c6) (w 0x56403682031bb2 0x376214bceb706c2 0x243214bc29702f2 0x7444286470456)) (q (w 0x113a115ceb71bb2 0xcec02787d51b9e 0x221479c82bf079e 0xb8403682031216) (w 0xa5c1c582530712 0x8ac4098dd9003a 0x2e746b38d86809f 0x8ae1298d030622))) (q (q (w 0x243c514804f1d6d 0x7ec704404f9bb2 0x256c51e8bd6852f 0x376444281b91026) (w 0x374a1b0c1cb0faa 0x191c4868155009e 0x19d433c8eb7122e 0x7446a870d0f16)) (q (w 0x55602788bb1bb2 0x5544f986cf06c1 0xadc3d983c30722 0x241c02788bb078e) (w 0x8dc34a85e516c6 0xadc3d98b1f11ea 0x1b410183c70546 0x22ec1e18391003a))))) (q (q (q (q (w 0x296c0278675122e 0x1a4c311865d0f22 0x1ecc58f88f5046e 0xf1c1c882a3056e) (w 0x22ec03682030786 0x24342df8675122e 0x740278eb70c8e 0x2e2c5b1890682ab)) (q (w 0x8dc34788550bca 0x118442242378be6 0x36ba1b0c68f10aa 0x1ecc58f886d0752) (w 0x157c2b68907170e 0x143411b88f506c2 0x296c32e86630c46 0x554388871312fa))) (q (q (w 0x245c03682030be6 0x191c48685bf0cea 0x766ec801d1d6e 0x1d544bb897d0665) (w 0x24242df801d0eba 0x19e433a88bb107a 0x13c75b8647121a 0x3adc6e98679151e)) (q (w 0x2f4409401d809e 0x7600e890e809f 0x1b61d48b550d21 0x1daa0aace0119a9) (w 0x10ac20a42378462 0x85446d829f0b76 0x16f44c143338b9a 0xd8e30386030546)))) (q (q (q (w 0x1c42033c06702c5 0x834356436994fe 0x3bba106c6310d26 0xdca1b8c15902f2) (w 0x1d6c7c782451a3a 0x2c2406386091a26 0x87c23f43ff874a 0x2cc23f421f8b76)) (q (w 0x105668e8ce08167 0x10ae12e807b13b5 0x28c6d28deb11e9 0x219c215881316d2) (w 0xf3c1228367018e 0x24441698dd9074a 0x270c027442b803a 0x1d7407f86d713a6))) (q (q (w 0x34e44c985890c46 0x23c3ea8915120e 0x33bc2c68df4809f 0x350c3048483009e) (w 0x31c48588d5053e 0x8ec12283670676 0x13e1d282d3079e 0xe2c0ac8be116b1)) (q (w 0x37641d2838705c2 0xcec1b3804f0856 0x221441f82d3079e 0x24446ec83a51d6e) (w 0x191c52a404f803a 0x3adc0fa85eb059a 0x10ae00e8911018e 0x2c0c27ac54f03d1))))))) (q (q (q (q (q (q (w 0x13c175862f1b02 0x244446a80c70856 0x13e6ec8eb7003a 0x7dc17584f51e71) (w 0x2cc42bb81d68857 0x274c58380ad017a 0x20fc6e28cd104b2 0x235434980ff0856)) (q (w 0x30342ad40ff9216 0x5bc0bc81d68857 0x2aac258844b0856 0x29642e98d250c12) (w 0x242c2f4868707e6 0x371466882590c5a 0x37146f288d50c5e 0x235407f862f107e))) (q (q (w 0x13c6ec8eb71216 0x3adc31f801d1222 0x67c0918d6c81ff 0x13d604b842b833a) (w 0x204c171844b17a9 0x23d43d98e8709ea 0x120c55584b10b0e 0x174c6928609120e)) (q (w 0x16041f9841914b2 0x24242e486470b36 0x221446988d5107a 0x37141d787f31216) (w 0x275438686cf0752 0x18fc50c83c30e2a 0x376400e89111d6e 0x147e02788bb0722)))) (q (q (q (w 0x2fc424189e90bf9 0x147c2af868d0c0e 0x28641e1871513aa 0x3adc48588d50c7e) (w 0x37141c8804f1176 0x744888dd90752 0x18141b483c28a3f 0x18ac34489151432)) (q (w 0x20fc6e2851f0c46 0x376407f83910752 0x22ec75b801d1222 0x2a0476940ff809e) (w 0x2645b382a90b0e 0x275447a87b3120e 0x7bc3ce897d0d7a 0x1c542418aab0962))) (q (q (w 0xd8c38687110e26 0xebc34483c30fe6 0x234c46a89090722 0x38621b4c6231216) (w 0x7bc3d9890713b2 0xd8c2af84830962 0xd8e48588d50d2a 0x186c5768d47070d)) (q (w 0x182228fc6470c32 0xf1c3d982a30962 0x1a1c28f455b9c32 0x28641b483630bd2) (w 0x188c315862d122a 0x3adc00e8911110a 0x219c02788bb1bb2 0x156a1b4c22501fe))))) (q (q (q (q (w 0x23d228fc90b11aa 0x122c413838b1012 0x182469387b306e2 0x2cc448385870906) (w 0x1c3438a86cf13aa 0x23541f985d30a3e 0x1a4c231855f1216 0x1a4c2b788670d22)) (q (w 0xdc63068a8f068a 0x12ce4f484b30fd1 0x161c32384831051 0x157c34684b3120e) (w 0x12ce32a890b11aa 0x184304823f02ad 0x161c3ea850d0906 0x147e2e98bbf0b0a))) (q (q (w 0x1ecc04c82a9084d 0x182455584b111ea 0x34e40308157047e 0x1be432f8a810a1a) (w 0x1584743871f0d76 0x2424483851f0ac6 0x89448588d311aa 0x1af4388897d0f3a)) (q (w 0x195438a89d50e26 0x174c20c83c30e1a 0x147e0478a30884f 0x2d3c151895b1e7e) (w 0x174c2138d2519de 0xfcc088811301ce 0x8242c089bd0656 0x191c6db890d0b36)))) (q (q (q (w 0x2444485888511aa 0x1fcc6ec8eb7003a 0xf0c386865513e6 0x12cc2e4804f1176) (w 0x1c544ea83af10ce 0x3adc1b883910786 0x3764442801d1222 0x1834547804f1176)) (q (w 0x20fc1b48dd31d6e 0xda607f804f1d6e 0x36041b8c5c5070d 0x3adc1b482eb0752) (w 0xe2207fc0ff1bb2 0x28641b1436986e2 0x188c3168867122a 0x17ac607808919fe))) (q (q (w 0x221446a80ff075a 0x376475b801d1222 0x766d8804f1176 0x34541d483ad199d) (w 0x3fe65a887c809f 0x216a1b1c6471099 0x33442f2887d1a22 0x21b43488ca104ee)) (q (w 0x198c311833b1a06 0x1d5452d897d0cb6 0x22442df88810eae 0x23c0ce43718b0a) (w 0x143c2898724884f 0x225455b888c8967 0x1c343c58b508ab7 0x13643088bf88b1b)))))) (q (q (q (q (q (w 0x2a522d5c74309f6 0x16c612c87890c8e 0x17060f4804b1551 0x171632385990b75) (w 0x2b722ecc5170b11 0xb0c58345e180fe 0x1e246b88c208bfb 0x1cc2339c1791462)) (q (w 0x3a427d83e30982 0x1d4c33e879d1416 0x29f2074c3fb0b12 0x8bc00d8269060a) (w 0x5441e380df029e 0xacc7984305833e 0xabe1e283c3055e 0xf8e2488495144d))) (q (q (w 0x2c0c2ab85970711 0x155a24ac56d074a 0x3aea260c5551a32 0x5a351c2a100ea) (w 0xc141e146b58c8a 0x1aee28d8a48860b 0x1afe45883451131 0x26d2379cf571125)) (q (w 0x224c4648953068a 0x1cc63cd88028e53 0x1d0e1c4804b0aad 0x1dae31f861b0c32) (w 0x17c613e868d0be1 0x1e462258e4903cd 0x1e463c8807915ad 0xe1c3d9c61b0d21)))) (q (q (q (w 0x19d44518923124e 0x9ec138867d0cf2 0x29523eac91f04f2 0x3cb23f4c1f50bd6) (w 0x49c45e8d130676 0xb840ac88151646 0x9dc1c3838b17c2 0x8240fa8e5d0bca)) (q (w 0xcec1e789728fe7 0x1fcc683826a9027 0x7d472e8691138a 0x33123f9c91d110e) (w 0x205438388690412 0xe1c0bc879504a6 0x188c30d876b0cba 0x24844b888130fe6))) (q (q (w 0x249448e89070fd2 0x18fc3238649110e 0x248c493864b1cba 0x19f433c86751146) (w 0x1f5648f81f50faa 0x16ea143c2ab050d 0x2cc40e947f3881a 0x1a3634686870aee)) (q (w 0x2e145768d5d17b1 0x15b434a8c330b1e 0xb0c6364813874a 0x136117804c904f) (w 0x2bb2117c6470b35 0x38941e24829898e 0x36c02e81d4907b 0x15b42bb8a1b0116))))) (q (q (q (q (w 0x11542128724908b 0x17e42fd858909b6 0x72c49184890b0e 0x28408e87bd0d4e) (w 0x6740cd8bb3013a 0x1f843678a5b13aa 0x377438687130e2a 0x24bc474884f078a)) (q (w 0x216e75a847e88ab 0x20842c7848316b5 0x14f45e5895290cf 0x244c3f0811910ce) (w 0x132c26781cd07e6 0x23ac4988557097a 0x314c21e8821012e 0x35442fa453d8ada))) (q (q (w 0x1794241864d0c86 0x5fe4a6817f16e6 0x5fc391817d05ed 0x20845d986d314b6) (w 0x73c3de81c70b1e 0x23ac26385251a4a 0x56448089310ada 0x57c24a88ae82ff)) (q (w 0x156421e8b470c86 0x71c3de87fb02fe 0x149469281cf129a 0x15b448088eb1262) (w 0x2faa0bfc4c71042 0x15b41f78b8b1516 0x1b442208046892b 0x45c5eb8349168e)))) (q (q (q (w 0x5643fd80171126 0x251c2ac894d038e 0x3bc44a98f9b0fc2 0x1254286852d0a5e) (w 0x213c22681cf0f7a 0x2084480892f11d2 0x5fa023c4f70ada 0x11c2b6855518a6)) (q (w 0x11c03e844a892b 0x14f40bf407d892a 0x73c3de807d0aae 0x11e2b68901008e) (w 0x340bd879919ed 0xb34169886280fb 0xb3627b8ed682ff 0x125605e82130541))) (q (q (w 0x55a29ec5771add 0x84c57545f580b2 0x21b6150826a90cf 0x55a14dc2130535) (w 0x190c26980fb01ea 0xfa4030854306da 0xd4c63c488587d6 0x8a43ae4353863e)) (q (w 0x228605182ab1702 0x22be1a1811714a1 0x2ac245dc3450c01 0x5941c548f5868a) (w 0x35442fd4165875e 0x7ec0fb89689203 0x24262df8716920f 0xc8e4e68323147d)))))))) (q (q (q (q (q (q (q (w 0x55a485c343089d 0x92c4e040d581aa 0x2436649838702b2 0x5641c8896b0339) (w 0x24361558c93121a 0x244630986170f5d 0x1bae5da86eb050d 0xcaa489c975034d)) (q (w 0x25ae08b89318686 0xaa404a89c914bd 0x1454309865e9307 0x169c34b49ab9752) (w 0x3d645b849c98b52 0x258c47349d3824e 0x276615e814691cf 0x1d1a1fbc3f7097d))) (q (q (w 0x9d412e445d88ba 0xeb4655427581b6 0x290c64a457b8af6 0x353449049f59b36) (w 0x1b3c6da4a1995ea 0x28a608f819a9443 0x28f611d8a771b0d 0x171610a85cd0b89)) (q (w 0x145c2e6c11b09fd 0x16ce00285b29487 0x259423e85931a29 0x2dcc22d8bd894ab) (w 0xc441c48a550aa2 0xe84681829f1aae 0x115c23f4a73874a 0x2d423f4a7f8902)))) (q (q (q (w 0x241433a88fc952b 0xd7c2a185f49563 0x2c7459e8f9886bf 0x232255bc3f30ada) (w 0xcac4b5833b1a26 0x67c15186d113c2 0x15cc5ef4af39396 0x120c611819c9647)) (q (w 0xbc3de847f012a 0xbe01a815700a2 0xba4c0c9811369 0xcec1a787e1026e) (w 0xe0c5ce402f9302 0x30410c8ad30542 0x1c8c690802f04d6 0x31d45678aa902b2))) (q (q (w 0x18d427984e909de 0x253442a8d510c46 0x3b944a388eb135e 0x1ad473d8e1d1646) (w 0xfac27b864512a6 0x412017c2f70c9e 0x2b3c10882c31c42 0x23ac31a84e910c6)) (q (w 0x13ce0608ae489df 0xc6c1c4817b0e46 0x23ac31c8bff07e6 0x26042b784ee9303) (w 0x2eaa277cee51646 0x2c965cd8aed09d2 0x1ef47798ba11a41 0xe24164815902f2))))) (q (q (q (q (w 0x1a1c5ff892317e2 0x13c40258a1b0ada 0x13bc73483fb164a 0x19445488e7f154e) (w 0x23ac4d783210c9e 0x3482277c2f71c3a 0x5e43de8b3d93c6 0x2fc41c482c902b2)) (q (w 0x15b43438bff1246 0x157c278804b1436 0xbdc70e88eb135e 0x2d665e68bd68097) (w 0xd142fa8e990a46 0x248c73d87231a42 0x28ec03d813b02b2 0xc741c483f31a4a))) (q (q (w 0x133c18d831716aa 0x165c27485090a06 0x2e6c5768b2518e6 0x23ac4d78e690096) (w 0x224c4a982f71c3a 0x20245aa404b89de 0x23ac31c8aab1302 0x2b4c2fe8d548637)) (q (w 0x2b3c52687230182 0x2e6c18d863509d2 0x15cc18d431d91d6 0x26bc025831d09e2) (w 0x218a025c2f71c3a 0x2245f8831b8586 0x23ac50d863b0d0e 0x1dc461d8baa8113)))) (q (q (q (w 0x18cc0a184690112 0x31c33386650c62 0x38744d7804b0c86 0x2fec0b5404b85ee) (w 0x1ab411d8ce31a86 0x190c0818bab09ca 0x18242e4868f0d26 0x35f20b5c5d10586)) (q (w 0x50c62b831d8706 0x18240b584691556 0x2f2443182c30ba2 0x31c4758b6f0d26) (w 0x17ac18d860889df 0x15cc6de8aab09e3 0x23ac50d85cf0ade 0x173c2788cac8c6b))) (q (q (w 0xfec521889289e3 0x39fc3228a8b1d32 0x297412986411f1a 0x1d4c19d89771416) (w 0x258c2c386710eba 0x18d473484f10906 0x286c2e7855f05ee 0x15b449188eb135e)) (q (w 0x13c670e80c71cf6 0xd941fd8ad91d31 0x19c45458e7f06cb 0x120c4b186410286) (w 0x18cc2b68923018e 0x286c2e786451126 0x18d64758e1d135e 0x39fc545848b06c9)))))) (q (q (q (q (q (w 0x31c32081430ce2 0x224c319856d1246 0x26bc50d85cf0c8a 0x25e21b2c8eb1c3a) (w 0x43474c875d0686 0x1ef41b2850d0a86 0x18d430482a30592 0x157c4a386451126)) (q (w 0x26bc50d85cf0ae6 0x31c73d856d11d6 0x22427843659c3a 0xbdc4d78e1d06ca) (w 0x2244d784ee8113 0x22602582f71c3a 0xe0c14f84750ab1 0x236c4138333042a))) (q (q (w 0x30461042158586 0xe0c14f80070667 0x1c9c4b08211050a 0xb0c2cc82150ca6) (w 0x5e478c436585ee 0x112c06085fc89df 0x13c63c485590e46 0x13c477082150ca5)) (q (w 0x23ac161831d0b32 0x30c60f886489e3 0x112c14f8b1f1246 0x1944393821106ca) (w 0x254c4d7855909e2 0xebc58180891736 0xeb443182c3063a 0x23ac70e804b0d26)))) (q (q (q (w 0x2f345c4436585ee 0x1a4a278c515068a 0x38741b283a90096 0x128c7bf436585ee) (w 0x23c04b84ff1cd2 0x224c69086f3024e 0x286c3298f2f0f7a 0x1d7436b88eb135e)) (q (w 0x14542c287531416 0x157c04489531d6e 0x38741b2856d1246 0xeb418d8dda8c6b) (w 0x2cf218dc8eb0752 0xbd41c4815902f2 0x1ef4734844b19b6 0x96430484b11556))) (q (q (w 0x218c5cb82c30ba6 0x23ac50d85730abe 0x18dc2b689230ade 0x26bc17b83650636) (w 0x267a356ce1d0112 0x3a645528523059a 0xb841878dd70bea 0x142c2a7838919ce)) (q (w 0x254c69086350816 0x23ac50d855f0112 0xd9418d856d1246 0x224c70e89af05ee) (w 0x2f433942cd8d5a 0x2ae468682cd0276 0x9644738cdb0e46 0x26bc1b2831b19a2))))) (q (q (q (q (w 0xb3617b88eb1c3a 0xe2417484f303cd 0x96416685510896 0x23ac50d857319a2) (w 0x26bc17b83650636 0x2b2a166c6ad1c3a 0x740f98405099e 0x14547ca8f5b0fc2)) (q (w 0x434779850d0a46 0xf1c38a89d50b0e 0x164c73d808d068a 0xa8c16382c90bfe) (w 0x251c44986ad059a 0x286c2b9855f12a6 0x15b4491857711d6 0xc6c34880890c6e))) (q (q (w 0x12c70e89af06ca 0x3c3c3f0408d85ee 0xf1c1978b510676 0x18dc15182c30b26) (w 0x12c4d7831b0d22 0xa1410c86b51cf6 0x25f43ae89770c9e 0x2a4428a85850eaa)) (q (w 0x254c17b808d0642 0x15b4491855f0112 0x32ca025ce1d06ca 0x3040568e691de6) (w 0x1e74025829f011e 0x86428a85850ea6 0x193c1428a911cfe 0x15b4491808d0642)))) (q (q (q (w 0x2244a983650abe 0x2bec124404b9c3a 0x1b441ae80570ec6 0x1e040ce87e10bbe) (w 0x5e469080a3196e 0x39a461083fb02b2 0x1c002894705ee 0x3a0c6038c748113)) (q (w 0x286c0b6815709d6 0xce412485d307e6 0x23ac1ae8057026e 0x12740578f88811b) (w 0x25dc52f87bd0956 0x16f412386630f2a 0x248c241826c83e7 0x7cc6fd860916fe))) (q (q (w 0x2c8c0468e99069e 0x1cc412d89690112 0x2a4473f87e91cf6 0x26bc32780170ca2) (w 0xc84025826b1c3a 0x25a2044c65505ee 0x19443f4821704b6 0x387432a864f0112)) (q (w 0x232044c2f70096 0x1f844b48f9b042e 0x145428d825b1246 0x2a443f48e7b0e62) (w 0x22432780170ca2 0x12c1358e1d135e 0x19144a982f70642 0xaa4114873a8113))))))) (q (q (q (q (q (q (w 0x120c6a287bd1966 0x163c3f081cb1cd2 0x213c286851b10ca 0x12c135892f11d2) (w 0x2366908e1d0ada 0x120c114873b1965 0x163c15480951cd2 0x72c5a787bd10ca)) (q (w 0x24bc474884f135e 0x15b4025826b11d6 0x35d408241f39c3a 0x39a45a08ee502b2) (w 0x7cc74c8cb71576 0x9ac4758d21011a 0xbdc3278e7f0096 0x28c2046ce1d0ada))) (q (q (w 0x1e6419b87231d76 0x25a40468aa902f2 0x248c12d856d1f36 0x194454887e91cf6) (w 0x2243278017050a 0xbdc190864512a6 0xbd2044c04b1c3a 0x1fc602808d959a)) (q (w 0x2f543cc8b9904db 0x9b2166caa902f2 0x9b62ab85590f32 0x5f41c1863704b9) (w 0x7ec672431b84da 0x1b3c6d187bc865f 0xf0c3f0870d0396 0xc445cb43659bba)))) (q (q (q (w 0x13ce197869306d2 0x5642ab87991731 0xc6c279839106ca 0x15b41668d2104d6) (w 0xd1470e82f70096 0x34921b2c89312a6 0xd9231ac3f314b2 0xc6c27943658112)) (q (w 0xd9446483a50637 0x12c70e82f70ada 0x22418d43658112 0x19ce70e82f70096) (w 0x25442f8ed51cd1 0x674045808f0146 0xbdc0ac817d1bba 0x3e22356c04b04d6))) (q (q (w 0x12ac24e8b7f048e 0x91e04780950f7a 0x1bcc00e8ee11731 0xb34224825d048e) (w 0x120c42f42478ab2 0x11bc03c89c31bd2 0x91c734844b0146 0x1ab42ac843d0e8e)) (q (w 0xf0c38686cf0f3a 0xebc73d8863068a 0xe441d283a9075a 0x2e6c1668d210ce6) (w 0x12c1358e1d05ee 0x248c4a980891126 0x824201424786ca 0x11c414681230e5a))))) (q (q (q (q (w 0x178c6cd86f30856 0x33cc35886d70f3a 0x161c3de875d0ea6 0x23a442784830962) (w 0x28c0ca889311d6 0xda420a8ef48807 0x280408981170fc2 0xd1473f88630412)) (q (w 0x39ec2e585d30872 0xbdc20183ff0c12 0x224c025826b128e 0xd9449189530112) (w 0x1064473856f0abe 0x18dc2bb87fb1436 0x23ac4d782471bb6 0x2bc0f343659c3a))) (q (q (w 0x260c1c687bd05d2 0x8242a88449141a 0x39fc43184b708fe 0x172c2e9842f068a) (w 0x128c1ff86091cf6 0x9ac17b83651cd2 0x254c04488930096 0x376c31b856f1436)) (q (w 0x387447589af048e 0x97450685e086cb 0x20840bc8be104b6 0x91c6ed863706ca) (w 0x23ac17b89af1c3a 0x17ac12d42478096 0x376c3218bf117c2 0x18221b2c2cd1436)))) (q (q (q (w 0x248c3fd81430806 0x15dc47384190b9e 0x157c50d856f0ada 0x3a621ffc0c711d6) (w 0x32c444282a9115e 0x4c2588aed0f7a 0x39ec44985d10c12 0x1a4c31883f3018e)) (q (w 0x34841ff86950bd2 0x22412388eb06ca 0x26bc4a3804b04d6 0x1a541328e1d05ee) (w 0xd9469083ff16de 0x12c135808911d6 0x387412389af128e 0x190c5d5401385ee))) (q (q (w 0x395a132c3eb0946 0x1c345458e990d9e 0x5b410681431bbe 0x1184344826507e6) (w 0x218c2e886090c0a 0xffc5b78013075a 0x31c73d83651a42 0x23ac17b89af048e)) (q (w 0x12c1358e1d128e 0x1a3403640138112 0x5fc16b824b0636 0x23246ff83a5018e) (w 0xbdc44988af022e 0x12c0a5819504d6 0x22670e80130546 0x39fc4a983fb0d75)))))) (q (q (q (q (q (w 0xc8432786451522 0x12c13580a30112 0x39ec08c8f7a841b 0x191435a8a9112a6) (w 0x4c15180890642 0x101c320896c8113 0x224c7a182091cfe 0x39ec43183a9120e)) (q (w 0xb3c16a847f1e0a 0x1ef425584c305ae 0x39a4044808f012a 0x387447582f7041a) (w 0x12c00982a304d6 0x3adc1048e968113 0xd1420384051cfe 0x9ac475895312da))) (q (q (w 0xbdc70e83a90096 0x8342a18142841b 0x218c22289071126 0x11fc23e8f051cf6) (w 0x130c16b82cf05aa 0x25473487bd0956 0xbdc4d7808f0146 0xa8c1358e1d11d6)) (q (w 0x2243f0804b0026 0x150c29a8b22841b 0x31c4d78e690286 0x49c54542479c3a) (w 0x190473f82091b32 0xa8c13588eb048e 0x2243f0804b0026 0x37f414542659126)))) (q (q (q (w 0x294438681271312 0xa8c1358345078e 0x224c106804b0026 0x4321b2c26512a6) (w 0x1bcc28a86cf0ea6 0x3bcc2c343ff9246 0x10c42fa89d5018a 0x272c14581130de2)) (q (w 0x7453a85290412 0x248c348859307fe 0x25b4188830f0abe 0x1c6c1b4831b039a) (w 0xe94584817f05ae 0xbdc4d783651192 0x9ac70e894711d6 0x65402580130546))) (q (q (w 0x224c10680890fc2 0x2e6a0bfc26512a6 0x3874132817f0ae6 0x43428a892282ff) (w 0x75a132c55f0ada 0x96c4b4831b85aa 0x9945cd8c6703e6 0x254c73d82290eba)) (q (w 0x1ad454888031cfe 0xc8432786450ca2 0x2243f0820d02fe 0x23a442782f7032a) (w 0x9ac70e8947125e 0x22602580130546 0x9042c7815703b1 0xcc419b859305aa))))) (q (q (q (q (w 0x39ec0b6868f12d2 0x13ac570825b1006 0x194435a87991832 0x9ac1668aa918ce) (w 0xbdc044882102f2 0x5fe02580131c3a 0x30640028d4b19ed 0x5e43278651050a)) (q (w 0x1fc5cc41f385ee 0x87a106c07d0896 0x157410684a316a6 0x16643298c190b96) (w 0x39ec1c88f3e843f 0x23c6058be11596 0x153423f8f050e46 0x30fc25184050892))) (q (q (w 0x87c53882091a96 0x224c13581790ae6 0x15b4491895303e6 0x26bc0bf8a1b0ade) (w 0x208470e82f711d6 0x12c00982a30112 0x2e647818adc8483 0x87c120807d041a)) (q (w 0x20840bc895303e6 0x12c00982f70112 0x23ac4d78a1b0ae6 0x5fc2b689230ade) (w 0x3c145f041f39c3a 0x8346de8ee50be2 0x19143218c190aba 0x5fc2b9856f03e6)))) (q (q (q (w 0x4c044882102f2 0x23ac17b89af1c3a 0x149469240138096 0x2260be87228097) (w 0x286c5cd8a6b15d9 0x12e2b6804a82ff 0x1f8446481c90f79 0x272c57982ab055a)) (q (w 0x2e642f78bfc83e7 0x142c5458ac3065e 0x1f8400e840b0a52 0x23ac0898117024e) (w 0xfac1f48007000a 0x2f6427942418642 0xb561f583e917d6 0x251c70e82650a75))) (q (q (w 0x1ca41d282d486cb 0xbdc70e83650c82 0x29d41418013129a 0x82438687531cfe) (w 0x25340cf81f30d9e 0x4c14182410642 0x7ce70e89af05ee 0x1024120c49f08fd)) (q (w 0x28c04a8e690f7a 0x23ac4d781f3011e 0x5541e741f387d6 0x39a216ac3a5079a) (w 0x120c24480ad08fe 0x253467889910f7a 0x1a241c343658026 0x21545f58c7917b2))))))))) (q (q (q (q (q (q (q (w 0x17ba1e6c3eb07d2 0xd92197cbd9065e 0x2fcc34843658692 0x75a201c15519aa) (w 0xeb443182131e96 0x4e420183a50752 0xd943f080590a52 0xf342b685771246)) (q (w 0x23ac4d78a8b151e 0x9ac1978195000e 0xbdc00983e903e6 0xc8400e840b1c3a) (w 0x2e54610436594ea 0x1c00284690912 0x18ec07b86708873 0xe246768391074a))) (q (q (w 0x120424184350aa2 0x304204847f135a 0x25342af84391cd2 0xfac55b8923024e) (w 0x26bc1b284f711d6 0x9ac1978d1b05ea 0xbdc00983e903e6 0x3de19080071c3a)) (q (w 0xeb41c18ad710c5 0x2eac34a85570182 0x9ac1978d1b01ee 0x4c1f4832103e6) (w 0x13dc2698e1d05ee 0x3de1f5800706ca 0x23c21c84131cd1 0x1fcc1ff8923086a)))) (q (q (q (w 0x194c2af856d0436 0x49c07b8953079a 0x7cc135836509ee 0xbdc70e85990642) (w 0x1c009894d128e 0x177c5c740f7832a 0xfd4206877d1cfe 0x86404780590086)) (q (w 0x464135819d0fc2 0x10e445081590226 0x213c7348c210912 0x4c4a6892f11d2) (w 0x5c73d8007000a 0x15b449185150abe 0x1d4c3b0875d0dae 0x19144a98eb704ca))) (q (q (w 0x38744a380f71126 0xa8c241890083e7 0x30414f847f0c9e 0x56c51443658432) (w 0xaac72f82291be6 0x7cc204836504d6 0x1d5c4bb86d714b6 0x15dc13287fb0eba)) (q (w 0x24bc474884f1c3a 0x3adc009894d128e 0x191400b8e7b12a6 0x34420f9c0f71126) (w 0x8741438e7f0bba 0x4c4a689470406 0x215210ec6ef14b6 0x1f8409b833917fe))))) (q (q (q (q (w 0xfac1f4833b069e 0x16402143cd92a6 0x6743f08113011e 0x1c343678b410336) (w 0x253470e83cd136a 0x47c6f943ff8026 0x1b4c72f819b033a 0x213c1ff821d0e26)) (q (w 0x4c4a6892f11d2 0x34a43bf421d92a6 0x3041b283cd053e 0x56410e826b0432) (w 0x3e0c2ab84090ff6 0x5c73d81f31756 0x387475b84d30c8a 0xfa40038013129a))) (q (q (w 0xbdc07b889307d6 0x3de07b88930ca2 0x69c05f86511841 0x5e40038005027a) (w 0x9740fd82f483e7 0x8760038005180a 0x78453989ed15cd 0x308408a8d4f007a)) (q (w 0x2f409d81a71f0a 0x5e40f98b99043a 0x38741f580f71042 0x4c47582f7135e) (w 0x1a3a07bc007000a 0x286c0038c7515c2 0x23ac70e89af01ee 0x7ce1c88694822b)))) (q (q (q (w 0x2e24367870d0786 0x4540ac81791a42 0x254c5b98e7b068a 0x286c0098bdd065e) (w 0x23ac70e89af01ee 0x45617b8eb71126 0x26bc07b8a1b17d5 0x218a1b2c8eb1c3a)) (q (w 0xf361d683831a12 0xd9468d83ff8d2a 0x5646908b470f7a 0x39a46108aa9087a) (w 0x2f7c73684d30ee2 0x253417b811507de 0x286c00380050026 0x23ac70e89af01ee))) (q (q (w 0x28c0f989cc822b 0x39ec69082ab024e 0x134c7348b731552 0xbdc1f78bdf1cda) (w 0x286c0038013129a 0x23ac70e89af01ee 0x8745cc41f39d6e 0x21521b2c00702f2)) (q (w 0x1c63a840d95c2 0xcbc5b944139436 0x2e24367870d0e52 0xd94690841302b2) (w 0x45413581f317ba 0x4c4a682f71d6e 0x38744d780f71436 0x142a08ac89311d6)))))) (q (q (q (q (q (w 0x10440b6870d1442 0x2dcc5768e7b0e52 0xfcc5ee832f098e 0x3dc50d8013129a) (w 0x9ac08a88eb135e 0x387417b83651a42 0x1044222847a82db 0x25473487bd093e)) (q (w 0x23ac4d7808f0146 0x2dac34a41f387de 0x38745b98e7b121a 0x3a8c486441385ee) (w 0xbdc70e8e7b0e52 0x13ca21ac013129a 0x17b412e8435074a 0x67436784130e1a))) (q (q (w 0x4c4a6816d03e6 0x3dc50d8007000a 0x9ac08a88eb135e 0x387417b83651a42) (w 0x116c209416d82b2 0x156426383f303e6 0xd94690816d18ea 0x4c4a682f704d6)) (q (w 0x26bc07b8a1b000e 0x5b608a88eb1c3a 0x31e46c086430c71 0x116c347800707de) (w 0x26bc07b8a1b0ab2 0xbdc08a88eb1c3a 0xac408e883683e7 0xf1c0cd819d056a)))) (q (q (q (w 0x19743ca89770dae 0x19343498d510c46 0xea45b78953068a 0x24bc474884f05f2) (w 0x286c00c8013129a 0x23ac70e89af01ee 0x34840ac81151126 0x39a473d82f702f2)) (q (w 0xf347bb84548563 0x18e40ac86930722 0x3dc50d8013129a 0x224c4758e1d135e) (w 0x5e469083ef02da 0xac47348e7b05ee 0xac608a864303e6 0xad6060841114fd))) (q (q (w 0x1c9466186d709e9 0x148428e8d130efe 0x35445ba831716c6 0x122432189530c72) (w 0x11c2f286231246 0xefc3268b731606 0x1fec15a8e690562 0x7cc0bc816f1a42)) (q (w 0x213c17b83ef089a 0x4c4a6892f11d2 0x38744d780f71436 0x5b408a889311d6) (w 0xa8c583804e808f 0x11fc6a884830e2e 0x304208864d068a 0x254c5b98aed1cf6))))) (q (q (q (q (w 0xfcc5ee832f098e 0x224c08a816d008e 0x286c009894d05ee 0x23ac70e89af01ee) (w 0x19440178eb6808f 0x286c00983f3005f 0x13e4758e1d135e 0x286c02782b517bd)) (q (w 0x23ac70e89af01ee 0x1944023404f808e 0x1ef456883fe822b 0x5e421e8d21168e) (w 0x3084736877102b2 0x4c4a683ef022a 0x3dc50d8007000a 0xbdc4758e1d135e))) (q (q (w 0x103208ac04f1cd2 0x4c1f98aed098e 0x26bc07b8a1b000e 0x45402788eb1c3a) (w 0x45635a8046809f 0x34841c080a31219 0x308473681790d2a 0x4c4a68e690ca2)) (q (w 0x3dc50d8007000a 0x11c4758e1d135e 0x39ec027826b05ee 0x19445ef4115822a) (w 0x26bc07b8a1b022a 0x45602388eb1c3a 0x2bb45ea80291a41 0x253417b8e690896)))) (q (q (q (w 0xfcc027826b000a 0x4545ee80171cf6 0x26bc47580f71436 0xbc0238e1d0026) (w 0x286c023811507e6 0x23ac4d78e1d01ee 0x34c439140178026 0x5c32781328053)) (q (w 0x31cc42a402f8026 0x248c2b68557188a 0x295c0fb8013005e 0xa0c01489af02fa) (w 0xbe70e82f7002e 0x1fc42a8597071d 0x15b42ab8559188a 0x1914017404782fa))) (q (q (w 0x13e0bd8088805f 0x175434883ad10c5 0x1743de40898cca 0x1f844ea8157170e) (w 0x92c3b786eb0de2 0xaac338863b18de 0x26d202ec2090abe 0x150c3f040f79922)) (q (w 0x3dc19d834300ba 0x15b410489230112 0x2b3c63a8e7f065e 0xba463f80f313d6) (w 0x1f43cc864105c2 0x253447589af180a 0xbc44982830026 0x1c8c17b804f1c3a))))))) (q (q (q (q (q (q (w 0x31145ee405d802e 0x95c1c640899436 0x33f464d4115875a 0x17bc68d864302db) (w 0xfa40178017009e 0x23ac009805d0112 0x22670e89af05ee 0x2240fd82f50229)) (q (w 0x13c70e805d001a 0x17601782f7002e 0x31e417a81fb1a05 0x3872044ce1d16d6) (w 0x1dba08ac2f71b02 0x7ce1558d110bba 0x22408a8a7102d9 0xbdc00b804f001a))) (q (q (w 0x26243898a5b03e6 0x254c1df87290e1a 0x2534017889300ba 0x2b3a044c9470026) (w 0x387453a879904ca 0x224391894705ee 0x262452d89d503e6 0x1ca438687130e2a)) (q (w 0xbc449805d12a6 0x4c4a68947077e 0x54a017c283002e 0xba460e89c50cd2) (w 0x1c8c014825d1e0a 0xe941c48c0b0506 0x13c70e802f1192 0x248a014c2f7002e)))) (q (q (q (w 0x340c2b6868706a6 0x3403f82570ab2 0xe9460583890052 0x4c70e802f1192) (w 0xa617b8017009e 0x248c32786450265 0x1e442ac402f8ada 0x295c1c7802f188a)) (q (w 0x3874006878904b2 0x13c00988eb135e 0xbdc014826b002e 0x25dc18a87bc805f) (w 0x11b469f873b1cb6 0xeac2c783fb142a 0x115c32086671cfe 0x4c4a68e690896))) (q (q (w 0x10f407a80fb097a 0xe447708eb70ab2 0x18e41c483ad10c6 0x155c0808d810996) (w 0x13c70e802f0e46 0x365a02ec2f7002e 0x248c74c8bc50e8a 0x27ac1f98ab7110a)) (q (w 0x18e4322889300ba 0x132c25e88eb135e 0x218c1c88ee11d6e 0x4041c483ad1b02) (w 0x13c01787230aae 0x17617b8e1d002e 0x17442a8e6d0d1d 0xbdc77080131c3a))))) (q (q (q (q (w 0x17600b802f0e46 0x140421f80230965 0x1e74505846d09f6 0x12245c083fb0ea6) (w 0xadc4c38b868047 0x39a434d80b50f7a 0x15341c483910046 0x23a442784bd0202)) (q (w 0x4c4a68947125e 0xbdc014826b009e 0x5c017872301ba 0x38742b689230abe) (w 0x8e73f805d1d6e 0x1ef405a84a500bd 0xf1404582a3056e 0x36041c883ad10c6))) (q (q (w 0xb04759405f8712 0xcbc62788451a36 0x19140d880b50576 0x254c69f84830f7a) (w 0x9940868587170e 0x25344a388eb135e 0x157c014826b0026 0x38742b689230ae6)) (q (w 0x8c67b805d1d6e 0x5c027802f1cf6 0x3a143f0408985ee 0x116419d834310c6) (w 0x34840478ba919da 0x3cc51a88930de6 0xb8463f82ed05d2 0x25dc36b870700be)))) (q (q (q (w 0x33dc2ae80890eba 0x13c009894d0046 0x15cc00b802f0e46 0x15dc47589af1436) (w 0x39ec02e8eb71c3a 0x8e17b802904d6 0x25dc3118eb10785 0x14541a2875d185a)) (q (w 0x224c197895304ca 0x3adc011864f0c82 0x157c17b8013128e 0x38742b689230ae6) (w 0x432011ce7b00ba 0x35442918663131e 0x2a3c5488e99154a 0x33dc2028acb1516))) (q (q (w 0x8c27b84cf0c9a 0x15cc50d856d1246 0x387473d805d0abe 0x25344a388eb135e) (w 0x1c8c17b804f0026 0xe22011c017005e 0xbe1d28c0b0456 0x13c014826b0046)) (q (w 0xbdc4d78e1d002e 0x15d403540138026 0x17ec26d85630a26 0x1cec2448b810b12) (w 0x2eaa00bc77f0eba 0x17e42f28baf100a 0x38742b6858f0906 0x13f40ae83f68047)))))) (q (q (q (q (q (w 0xff408c8b4109fe 0x1504226843d1d32 0x8c2868b1d1782 0x1c343678017123e) (w 0xe441d783c50fee 0x24a417b89af1c3a 0x19e447188e1108e 0x1cec23484f70026)) (q (w 0x5e32a877f0e9a 0x15b434a8e6d156d 0x12242be8b808047 0x340c3188023123e) (w 0x26bc70e8945002e 0x13dc009867911c6 0x2eaa00bc77f0eba 0x1a5434985e90c62))) (q (q (w 0xa623484f71c3a 0x120c2458e4f0f71 0x17442af8587009f 0x1dc422b860280bb) (w 0x377c31886891756 0x17e2e8850d0f8a 0xa402f804f0b11 0x19e470e857f00ba)) (q (w 0x1d7423484f70026 0x32cc73f40298ba2 0x12b458e86411f42 0x238c4d78e1d0906) (w 0x163a027c0130cf2 0x247c2b6804f0cda 0x1f6411280170052 0x19e447189af1c3a)))) (q (q (q (w 0x5e39d81950026 0x8e59886310045 0x1a4c607855f1e55 0x182c16787b88053) (w 0x2514241848b0b9e 0x286c3438b810b0e 0x2512027c8e30abe 0x1a542f285eb1706)) (q (w 0x8c48f8029009e 0xbdc4d78e1d075a 0x13dc009867911c6 0x3e4a014c77f0eba) (w 0x2cbc2c287dd0a1a 0x157c50d85cf123e 0x2dbc31982970046 0x387401480170752))) (q (q (w 0x19e447182f7135e 0x5e3ae84f70026 0x157c014c5150b09 0x2cc4349891f00bb) (w 0x17e00986791c3a 0x2512035c2c90c11 0x226244855f164a 0x387428a85890b0a)) (q (w 0x25243ae846909ee 0x17ba086c0130cf2 0x15b434a8b251cda 0x387402f810d123e) (w 0x25243ae846909ee 0x383208ac0130cf2 0x238c31d863907de 0xea423480130cf2))))) (q (q (q (q (w 0x3082099c2f71c3a 0x49420f808500ca 0x3440ac80e508e2 0x2ecc04b8f6901a6) (w 0x163c24184b90f72 0x21541a884cb09ca 0x15b43478e6d1f32 0x238442389291c3a)) (q (w 0x13dc009867911c6 0x12fc27d406588d2 0x269c04e80a108d6 0x16242c284851d0e) (w 0x19448f8b670a2a 0x1c4c36786bd0266 0xebc1e287f70e1a 0x24a417b8e1d0722))) (q (q (w 0x1d3439d88e1108e 0x19e400b89490eba 0x15ec77b40658026 0x7ec48f86390ada) (w 0x19402f8115021a 0xbdc70e80171292 0x1d7423480130cf2 0x1963278e7e802f)) (q (w 0x8a2042c5fb0b7e 0x32cc032409d8146 0xa7c10c828480cb 0x25c3dc82c90c9e) (w 0x2144a28065011e 0x211c470809d04d6 0x25241a2888f1252 0x25dc1e380130cf2)))) (q (q (w 0x296c3a9879d002e 0xfec30a40658eae 0x193c3048e7f0b7a 0x122c4a287b90592) (w 0x1d8403284830912 0x27413587531416 0x1454494884711c2 0x19e44a48345111e)) (w 0x5c4bb83c70026 0xcb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,9335174030109896728768),(9,1982578),(11,130572917134368228944248863),(14,14362787926),(17,626472924439924505864966783164),(20,1585333595798208599),(21,846849518089030855946956030024),(23,626470808745953186375074701466),(26,569517707961641409315949715604),(35,9335169525961117360267),(36,84629271881429188815798289),(37,626470506071762926246175539394),(38,9740205157030922625030),(39,58491163880734216963666230487699693647),(46,1585388572990251095),(47,12987606839254127157335),(50,7160304681492116355161697045315615),(51,163425615864559321056148561926),(53,1085495067505189009),(54,1139540460647653546),(62,113262248444051),(67,39216363952735839507381492535377657994),(68,344406966361648637975800384035868100927567),(70,9335142493365351112850),(78,8782530970267750569991162705494047),(89,936862535235395729),(98,62871780463815627174445190),(99,139104932995265),(103,5517469059042582719095983793340422),(106,65288783350142316842197135),(111,86448526675474818955157523),(116,155185875094005305429377127046689518272535),(120,134700644655253),(123,34154552733074675485499430),(127,911196412064140109638250856502),(129,9335151512112028336334),(130,873791246241448070),(134,130573139206955466928873551),(135,1103480874954039442),(150,6789226075724599992467),(151,7932973744041330139274),(157,968376735967305887),(159,968387730009702535),(160,7932924206644854997131),(161,9335174030109896605774),(163,1026919683100868776),(164,7896026205551691227270),(166,18777373921602618687869157904683769870),(170,9335169527061367193785),(177,163425615864559321056148537350),(178,1139513521471742109),(180,73449401725068867697614982),(181,42041886290877161822192269071052300457),(184,842260551761551502),(191,5132063721132262610142523981103298),(200,7890565457472276409610088747319311),(203,240186967199489090452912824335),(209,106115355631712),(226,1013396787307986972),(240,139102315061402),(241,58639802121817036587942022),(242,873792345753075846),(243,873796743799586950),(244,74962403921707350382624946),(246,14905419600110310195234),(247,8892357587952331268290),(248,873793445264703622),(256,107214464712872),(261,2089335797133173826439968242941962),(262,599225246221020122068079198362),(263,10847144907794660253702),(266,4888632711090628757351508185833641),(270,626470806790391138532568809607),(271,189339732067392708518920700883767269197170915520397466),(272,1035927981531660455),(273,1035927981128999046),(276,8782530966338704686193726175043598),(279,1990883),(281,1040445325121503367),(283,2271889873848535090615370587144226),(286,128104850071694),(288,68916594069875103345287310),(291,9187568552321351884878),(295,2170465435547780508135207559380998),(296,10994736881380184383498),(298,72844938756707060769087634),(301,1089988769246183595),(302,95669055742090),(303,102266125508746),(304,1523827),(309,1425454),(310,626470808007898769793784045722),(311,7464798320403150999799123879002129),(314,515036255499018370953050669192),(319,130302598029450),(320,9150666047630171045977),(322,9150620989088540336225),(323,11142342363015744405542),(327,40047374898444427758836872034806734993),(329,819754099772031030),(333,6494042137350382928007),(343,960738189015586725194300145681),(346,968387733096882311),(349,842269349196734606),(358,76473487305651705297092767),(362,626470808598221604499569901743),(364,8855504605810728960144),(365,1080969475564880016),(366,1089987120515678387),(369,842269899086880907),(370,11289920815357093109778),(375,7158174469095842463878),(377,837769598330101906),(378,1089971177462849682),(379,1982650),(385,3579082725447916797974),(386,29233222134314316329596799643072931737703702249482),(388,127243722429311588778786836),(393,1139544859096866925),(396,9150512907648506642489),(397,72846045637914876232056988),(398,7158187983745028841627),(399,1139544861982597307),(401,160950341097570203948334440462),(407,76473487395751187111698614),(408,842274847426166938),(409,599227663002527496126927552647),(411,842273747041992855),(424,990907380568522946),(427,9150593984536695742522),(428,76472970675220451356410024),(429,1117010367815549017),(431,41376846263335430834019385453212500103),(432,76473561182723634733170895),(433,5132063721434494065044532141555906),(434,76473487157030168277803143),(436,846779546229653676),(440,2821370972585495376894619756300612719921004598),(442,1116994424628682904),(458,58639839069350577686372486),(462,2515266397298923014271456770277404),(464,873804443132747949),(465,869297544366366874),(473,1139543209829400749),(474,4169401058206027399182),(478,76169411027718040785748122),(480,19647258430254539801411598),(484,927839939864977546),(485,869298643676774542),(497,117269494288329120636485649),(498,14794739153262386675778),(504,139102516641946),(512,12027736546106405347334),(513,5132063721132078088643744392986760),(519,1040449725315760270),(522,842274847291981996),(523,12618117929806504124441),(531,157239759593498),(533,1012721392766761445256419581966),(536,7416487435122425118868),(539,14094123101),(545,1585329197751664719),(549,113263389532298),(551,2066283061724846432270),(552,5132053810958133362695615984181295),(556,8412710712440109154446),(558,111611974221965),(563,1080969473349263407),(571,68916704750315353595338895),(586,788223404620898439),(590,1085497266461343889),(591,8412670175645416308881),(600,8892357580805304238225),(601,123314123386405015691821122),(603,72846193301955953345216706),(605,1080981022584717456),(608,8117513250619136376978),(609,132505043869835),(610,1522279351851835410),(617,1089988771796639890),(622,931043344219167655751412285492),(624,16617236399593237087901235419493253126),(631,968376736168665247),(632,5131994359914743288121347778273306),(642,9335079440223466274955),(655,102815008735247),(659,9187505488733838868674),(660,8412692696941886718105),(661,1139544311153000629),(665,307044495029234019142147137554),(667,4549863866991713334727723922855662039916445762),(668,1585333595798208537),(670,139101778436253),(673,9187505488733100589209),(675,1117015867454570648),(677,62476231120297846563851675032787419202),(685,931005871429744064899861381174),(691,307039356319737415769300418588),(696,1026942224498704541),(700,9335147007962980720844),(701,1139534414541709485),(704,1139544311555858619),(709,8855364996965891448886),(710,124528251687765581851271193),(712,963870386016215063),(713,15906513073),(714,9003105606939358675099),(715,136355885244595),(716,1982691),(717,1884387),(719,7158178969948368552070),(721,116009685147786),(722,16175112400),(725,15054083459546891345990),(728,56523997470041351514079371),(729,1035945575932190859),(731,128106460790951),(736,5030639285249986815648382261280927),(737,102264380407942),(738,1085494517078286505),(739,13282160193960348811304),(740,1139544862318362829),(742,12617969311017995788313),(747,76171477306276165937881288),(748,1585320400987488281),(755,4103505916690493054526937070523963172245274690),(759,131957301805228),(760,15906611389),(762,65289410679054060817121415),(763,13577348635934797389872),(766,1085463728806281351),(768,2398328957551734112270),(788,13724936101522781667380),(794,596756016009297068013580206256),(795,9335169527061702738093),(796,1117027414004367540),(797,134706416558269),(798,1094477526070542490),(821,279805884750227058823260405774),(823,616568194240501072015941640328),(827,16913031354),(832,4612231005115496538168),(834,7711175922554062979094),(844,14351864145614343323654),(845,8486466158039661658246),(846,14499438098204019736582),(847,14647012050793696149510),(848,14315123789751604543522),(849,599227663445343942683814674571),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,529900602323420399103912361998),(855,166582521921616),(856,3547439),(857,11142342353119804121105),(858,1581239),(860,3033037474736217297269997036726999103628779534),(862,3481873),(863,9150449853946866901047),(864,3547409),(865,3350805),(866,3449113),(867,3514649),(868,3547417),(869,1734183115005848895502),(870,3416349),(871,3383583),(874,3514655),(875,3547423),(876,14499591230488700059682),(877,14794739135668052885538),(878,14499591248083033849922),(879,3187015),(880,1445699466153213966),(883,3350823),(885,34154552728566677274673177),(887,3481903),(890,3186995),(892,1819518576525467666),(893,120958292803731),(894,3219829),(895,170980568432728),(896,299601136580997818180438376462),(899,3547447),(900,26296165934664916056399889),(901,932325396946477086),(907,4169432579004432842800),(908,2515308503280075497716417898545186),(910,3318087),(911,14942313105852063088706),(912,66497856869826268782346380),(914,15052993570294320398402),(917,1116972981198831736),(919,10552528517534444871711),(920,139102583742621),(921,15033172027),(923,2951834876848101343246),(924,3514703),(927,3187027),(929,9150688557929915105434),(930,2810177),(933,3514711),(935,3579082729848245289016),(936,80273610948714),(940,3023201),(941,9334921798841869369497),(943,9150427318912206028920),(945,3449191),(946,3481959),(949,134706483388570),(951,11142297321521979711530),(952,1089992070465749194),(953,4316799350066922192914),(955,36574286196933771584536624),(956,4169450606599229603919),(957,122408203798455938494070850),(958,3579064711052628934726),(960,2914918868503522131982),(964,8929066404873044705419),(966,299616249371394748043229347865),(967,1441187618846343197),(971,842270998531358858),(972,116011027513491),(973,139104529899677),(974,3383631),(977,282270278373146871828672757766),(978,4169432588351825379376),(983,4464634531228745654297),(985,1139544312226742451),(987,8486322008206566809616),(994,1008923974476578905),(995,596757225045801650684908077250),(1002,15033802848),(1004,98967590600810),(1012,9335169526511208628397),(1017,8560329705973458714759),(1022,9150404801458388541468),(1025,1139543760994525341),(1033,42041399443712358804527816650343547032),(1044,990910129817370828),(1046,819735405792378934),(1048,837749804301860922),(1050,864771402066083904),(1053,102266662387880),(1054,2398346971950243594254),(1055,963869287847886934),(1057,1008886590141939808),(1058,23112537226091711309225848918644823268824831869066),(1060,20106601897586841678289148997976522786),(1062,5132063720829625326867595944067266),(1064,1135039612819472588),(1066,1139544862251253964),(1068,1135006073687965820),(1069,5132014195369371911300114533269646),(1070,4169432588351825109009),(1074,1139543211977146575),(1075,788222853254332551),(1077,1585333595798167632),(1078,93469629595694),(1079,113808983597127),(1080,7600878300365559554063),(1081,113804889874447),(1082,4169450602750334599185),(1083,111611974123661),(1090,616567287988871729611703394457),(1107,31131869213123432016953358),(1117,36572404367796484641603598),(1146,4464404830053416173606),(1156,36574175471417937340334128),(1157,2398324455051618361358),(1160,4464630027627306311705),(1161,6936818032266620067982),(1176,11437274089914821189654),(1180,7121285487298574753916),(1183,1441218405574451217),(1194,16912957623),(1196,106115422896285),(1197,963870386419859479),(1198,12322934001327489499206),(1199,5132063720829625326864846963671234),(1201,1026942225639678146),(1202,113813011112078),(1203,911181903773496907051444265040),(1205,11437274089914821238809),(1206,626472622208528135257591349429),(1207,9150620988537844391975),(1208,9150621011627119288416),(1209,9150593972441799458873),(1210,103366643605651),(1211,3547457),(1213,70125667467947568205463687),(1214,3449209),(1215,36574175471422335386845231),(1217,2398328957002448101393),(1218,1292599621294161976),(1220,3383599),(1221,3088671),(1222,3247018815222519611406),(1225,4464634536726706651192),(1226,13872496542763753201752),(1227,67128042189048957772431842428108062734),(1228,109413622153383),(1229,34155733468823774910734358),(1230,3088695),(1232,3579064710499651502097),(1233,36573843430029008950460454),(1234,8855148803293056737310),(1235,1012721393541574235948121825294),(1236,4464634531777360625712),(1237,7626953570371634246551086041587743),(1238,68916778559838786648817806),(1239,1982693),(1240,139104530301141),(1241,34156139369243293977493518),(1242,1441214007528063023),(1243,6493907013966452818001),(1244,1585329197751664657),(1245,8965991420966902775942),(1246,11437526296992653131814),(1247,8486430102296889712670),(1248,1771099123350428139534),(1250,139104596893867),(1251,995401079087431744),(1252,139103590645948),(1253,1771099121151404851214),(1254,2398346971950243561486),(1255,851266649557827642),(1256,1292595222710714416),(1257,3210102802481504575502),(1258,3514721),(1259,2892097),(1260,72846193157825370428661928),(1261,529893349359176874090021732504),(1262,3481935),(1263,255041945181199821217651351566),(1264,3449143),(1265,3579082724898160984081),(1266,1134987379708313724),(1267,8412728729037776216258),(1268,76473561164708137047490754),(1269,139102114128026),(1270,8412728724089973891266),(1271,107214867251356),(1272,1802435),(1273,3383607),(1274,2914918868504595914774),(1275,4464634531777360658488),(1276,238048629981232),(1277,11843201539279130247199),(1278,2398324453952576495638),(1279,1292563332980850710),(1280,23878351220449002249248790),(1281,16980418780),(1282,3449175),(1283,2810143),(1284,3247018808625449877526),(1285,3383639),(1286,95669055742095),(1287,10588822942266880737311),(1288,7484456751704997779061102092738574),(1289,26599578080273431238426646),(1291,116560246309013),(1292,1080987069696835665),(1293,1139536064882999490),(1294,9150593984536427307062),(1295,3579064714901121007638),(1297,9298028306845622304814),(1298,932341891634380959),(1299,14315123807345938333762),(1301,16980418748),(1302,869297544769192109),(1303,1139516821147631770),(1304,102815008735374),(1305,67706745750898610778406958),(1307,842269348257251467),(1308,932341340804694166),(1309,1085473625686343855),(1310,68915671633577930871070874),(1311,2398346971951317434382),(1312,1508772402132869200),(1313,12618009843414642122777),(1314,2941271),(1315,1121528814205788361),(1316,3247018808625449869326),(1317,10552528449914211328031),(1318,120960373612683),(1319,1134992875118403645),(1320,2398328957551734079502),(1321,842269899086766219),(1322,626466576287982333267644129422),(1325,3481969),(1328,13557252179),(1329,10335445067),(1330,8707908161061572706400),(1331,64987400553562886739443847),(1332,564565645425489045818807885974),(1334,936862535436583047),(1335,1135044011469701289),(1339,102816753819802),(1340,31131869222130632009891854),(1341,16624574910307145563291670),(1342,2028404384168011861222355525255174),(1343,113813212414094),(1344,13872496542762679066649),(1345,9150593954294085918775),(1346,626455695217627941818929987648),(1347,12359678843745009254408),(1348,1116998267818156087),(1350,136355750281302),(1353,2398346971951317467150),(1354,936862535235526801),(1355,936862532081139847),(1356,4464580488031405129753),(1357,837765749099577482),(1358,9298167940976408625341),(1359,9298167931629888307354),(1360,11806758478171301486648),(1361,123616539322239865447612450),(1362,1116998270905163831),(1363,9335169526511208620205),(1364,120960373448863),(1365,8892357580805304344770),(1366,13872496542762075086873),(1367,11843354666614263267366),(1368,16913121358),(1369,1441218405574565936),(1370,111225640025575111036100625),(1373,86749762600709384632279065),(1374,7084261359569871495198),(1375,1116999922856960055),(1376,9335079437474352136386),(1377,626472622208469595058162983050),(1378,1117027414004408500),(1379,34154552728568326877552662),(1380,2398346976349900914710),(1381,68916704763853643288092819),(1382,139102986346675),(1383,120960373448851),(1384,139104060407989),(1386,103915594293390),(1387,96218677321870),(1389,788221204657979531),(1391,175933739245628),(1392,1103514963975757970),(1393,7637740263871517638790),(1394,1085481323139809415),(1396,72846488431799447537066040),(1397,788222854663643278),(1398,120960373604556),(1399,139102985756733),(1400,1085497268072218825),(1402,1080977169931051089),(1403,1597594),(1404,282280555201983913344918634514),(1406,8264825944947636494359),(1407,1085491220020134095),(1408,16912924726),(1409,1139544860908855483),(1410,3579060207452397232153),(1411,792729753027199111),(1412,1139543762806513837),(1413,932336942758183047),(1414,950371132476932238),(1415,133605092835482),(1416,1026944424931295426),(1417,1026935627563204762),(1418,968388282987135177),(1419,14094540954),(1420,74962293209726508034818248),(1421,7748497288408465375296),(1423,932341891634348177),(1424,13872496542762007986201),(1425,1139543760994689229),(1426,626472622319213125841209442510),(1427,932356186829086879),(1428,1085491219147604166),(1429,3579082729848245289008),(1430,133605428011155),(1431,1585320401323089945),(1432,139104597319868),(1433,2398328961401300058134),(1434,6715263390866586460175),(1435,6715398548333900587023),(1436,1585335794821431325),(1437,3247018815222519644182),(1439,6973675491067398676618),(1441,2066283061724846407694),(1442,1441220604597829661),(1443,4169319985712931749905),(1444,103366643826847),(1445,14352192925980401221638),(1446,3579064714900986707990),(1447,8412728726838417309849),(1451,1288061931101593622),(1452,42041297796418856121498676444105228313),(1454,1396214294534086678),(1455,1292563883072307222),(1456,2066283061724846440470),(1458,3247018808627060531226),(1462,193528878342232),(1463,1139547609687875765),(1464,1288077325875011598),(1465,1139540462862344379),(1467,4169401058206027432006),(1468,73147908139928159322849414),(1469,13577312603837364265008),(1470,114363102478471),(1472,1585329197751697487),(1474,15906521293),(1475,1585329197751697425),(1476,1288077325875011610),(1477,130307229155533),(1478,2515308503280075497729613917339700),(1479,13208413754460270772294),(1480,7453178213453494149142),(1481,1116992773347090489),(1483,8929070911221921120426),(1484,8929066404872709161106),(1486,76473708765688919074701484),(1487,3579082725451138416654),(1489,115462278439051),(1490,193528878342224),(1491,626456299680519723188659241094),(1492,11437373169657520209951),(1493,8929215041255417430220),(1494,4464580488581832212536),(1496,100949475365906288218857546),(1497,1288072926217846801),(1499,950373334117474446),(1500,102266796220470),(1501,14765211731),(1502,3247018815222519644185),(1503,4464548965583463874585),(1505,1139544860908806301),(1506,12618009843415447429145),(1507,7158129430352400441490),(1510,86749762600709384699387960),(1511,124528694463666546408955960),(1512,103674724075314193145274424),(1513,15532703509395867631641),(1514,120959836577951),(1515,1288059732078313497),(1516,131957301805227),(1517,100949106403997718168330257),(1518,626472924366137526820678467778),(1519,1089992070465708237),(1520,103366643761311),(1521,14765604891),(1522,14764564507),(1523,76473745632148872733720770),(1524,14764630091),(1526,1445717609303179343),(1527,326709291889925485768097604504793173655582),(1528,132506990485680),(1530,175933739245624),(1531,1860035030454779926),(1532,103375628089503363965288518),(1535,136355885252787),(1536,122105197422654854925770786),(1537,1441220608087564344),(1538,9334894772295564476554),(1540,115462278439071),(1541,1139516821147566234),(1542,76473524199153047258488986),(1543,1139544862318100653),(1544,102816485294234),(1545,12618036865563303231567),(1546,1540347076943732806),(1547,111612108570795),(1549,103366643826845),(1550,869297544769175725),(1551,4624946528242012137263275554603152),(1552,8929188015255713890442),(1553,86744597003439445391958033),(1554,8486479672687237652682),(1555,139100771664029),(1556,596756015529623169253990858921),(1557,76473708738656327737770163),(1558,4464634536726975152184),(1559,123616834470152191827386402),(1560,1012731670370424791560442249250),(1561,1139516821147631786),(1562,1139540462862295197),(1563,120960373383315),(1564,133604220297363),(1566,74960522106096258035064984),(1568,1117015867454570701),(1569,851282596369686674),(1570,120960037904523),(1571,1094477525197996179),(1572,792729753027223687),(1573,87421443268750),(1574,932356186829086859),(1575,8486322025257252274310),(1576,896312544523829383),(1578,1139544860908757149),(1580,936862535235526815),(1581,7084369463005371957271),(1582,1094478076094881962),(1583,3579064711052628934670),(1585,9298086833846011830353),(1586,36574175471422335722389542),(1588,8597218666330316988586),(1589,7637771781922016583734),(1591,103366643761299),(1592,554655172496268449266531500182),(1593,136355885244596),(1594,9335079437474217869466),(1595,1085481323207401670),(1596,1103514961828012178),(1597,596756015529623170903258300585),(1598,9298023808193931911324),(1599,873796744135131270),(1600,8412647653798116016270),(1601,69520097636387947350704262),(1602,108202698242195238399959087),(1603,58639396293446314056859786),(1604,113812541137055),(1605,76473487377709849090875538),(1606,2398346971951317467174),(1607,1085473625619234989),(1610,12322780866295170981919),(1611,116009148244110),(1612,139101778206877),(1613,1089988771125354635),(1614,963870386017198219),(1615,15680196381248863199246),(1616,76473561182709339269857464),(1617,8486511180284925698087),(1618,76473524235177996792119450),(1619,1135039611141693582),(1620,1040445877024710791),(1623,4169319983513908494353),(1624,927828394320977935),(1625,12322888959833724805134),(1627,31133086873890275574669337),(1628,12617969311018801094687),(1629,3209985700644520189966),(1630,12322934001327489499150),(1631,827016490278240978391219650574),(1632,7600923336362504347663),(1634,11437373169657520111647),(1636,8412584591307564245127),(1637,564559297937638673671957897362),(1638,96768768458791),(1640,7158183480145401471146),(1641,8892141388779454971934),(1642,9335169527061367193780),(1643,864790096045736000),(1644,58035339234529919429312576),(1645,111063292403859),(1646,8486466157489234174016),(1647,1094480267869478976),(1649,101716571013289),(1651,73146948904731627220058258),(1654,842269349196808334),(1655,72846340947976033335263408),(1656,36574175471427282584936465),(1658,1040428282691264654),(1659,115462546604170),(1660,788217356300238983),(1661,968370137823658119),(1662,73147502307052189104947339),(1664,7600878270131204579382),(1665,1139544862250991788),(1666,512565815771121345115649622159),(1667,8486322025807343861928),(1668,788223404620783751),(1669,8412728724089973784721),(1670,96768768532615),(1671,9298194954321929101383),(1672,111225640025577860217970735),(1673,1139516821147680944),(1675,8412692695292820635790),(1679,16711401502),(1680,16241639454),(1681,9335174003719671251113),(1682,72846193360509896266252482),(1685,120960373448861),(1686,626454483561325360477209296944),(1687,869297544030929050),(1689,9150404799260976144438),(1690,74959009283906837427200087),(1691,1117015863091470423),(1692,1117015867252736089),(1693,7896134288640320413774),(1694,138548264124550),(1696,1139516820946280621),(1699,8486466158037782855851),(1700,9298276032309361516649),(1701,1085481323139948679),(1702,8265069165717538734161),(1703,936862533691826311),(1705,1117019159009247337),(1706,68915929865478614002499726),(1708,1116991675178483832),(1709,8412647649397385052299),(1711,62871780364736984255660168),(1712,1139513522344280211),(1713,139104060448956),(1715,1121502422705234089),(1716,9150548930945954291766),(1718,123615100178952994481725446),(1720,927844337710162058),(1721,12618036865013211848726),(1723,8855148803289835233310),(1724,10335526995),(1725,16912728094),(1726,7158178970498392998043),(1727,16912613392),(1728,1139513522210095258),(1729,133605092581515),(1730,846779546028318867),(1731,1026919682631098536),(1732,792729753094529159),(1733,8486430115490425069607),(1734,13825949774),(1735,113810125013131),(1736,10588822941716789379103),(1738,1441214007528095791),(1741,1288072927291629590),(1742,512565816066305284040427913354),(1743,1139543209493766261),(1744,2398328957001978265617),(1750,9335137990316284944560),(1755,133605428256915),(1756,932341891634380939),(1757,72846193301955953345183879),(1759,842270998598467723),(1761,68916409579914167814668423),(1763,932356184748441735),(1764,767579348133044891700750114838),(1768,1035951623716331725),(1771,1085473625216540847),(1772,14362820694),(1773,76473450448211047400054960),(1774,2398346975798534291481),(1775,9187577559522083152025),(1777,1139547611231649980),(1780,12322861933837510909966),(1781,1085495067438227601),(1784,14757953769650516557876),(1785,122406174417886809864421391),(1787,626471110977408107626031079618),(1788,123709823778905),(1789,1085495068646301872),(1791,1771099123350428106766),(1793,120960373604491),(1794,1085495067035435153),(1795,1085494517279621265),(1799,11142189240628413808657),(1800,16913465464),(1801,1441218405574606903),(1802,9150512902143969075257),(1803,12885925952),(1804,11806461178466844139537),(1805,3209985700643714883610),(1806,2064626),(1807,16913268832),(1808,932341891634348167),(1809,1771099121151404851217),(1811,188030850195478),(1812,3288653839),(1813,68915671611061580860604555),(1814,26296165934664916056399886),(1815,7158129427602614665262),(1816,72846193315468951720419522),(1817,1441187618577784849),(1819,3209985700644520189978),(1820,932341341543014539),(1821,2398346971400487747601),(1823,62871559003796005113151628),(1824,1982589),(1825,842268248410013742),(1826,15237406969485557424159),(1827,932341341542989959),(1829,9664700432),(1830,3210026235790281293849),(1833,16912678936),(1834,450657932477955240280648253454),(1836,1012654901145611788609271324687),(1837,75263602025642968384438417),(1840,8892357563211104788625),(1841,289712426013869455805281026054),(1844,16242032718),(1845,12886425664),(1846,1090001416717254861),(1848,9150404794861318774800),(1849,96723215973965195295293487),(1850,130305953980587),(1851,189339823411245041700353088614673518629259874636472479),(1852,133050705985670),(1853,16241918016),(1854,120960239394955),(1855,16242229350),(1856,1089997559499972679),(1857,134702188167317),(1858,65289410679062857111486612),(1859,123314123386407213708361757),(1860,1441187618644992029),(1862,1292601816894603293),(1863,36573585126071831024336951),(1864,4316911943906366947368),(1865,206716307021912),(1866,960671696029296936800586317853),(1867,26296534905579585715617823),(1868,16241590296),(1869,8966045427874118049870),(1870,235860076011608),(1871,1085481323140030609),(1872,282270278483854357868694290438),(1874,16913399920),(1875,113643491624268673533354039),(1876,1094478076094881946),(1878,1396214294466838550),(1879,93698687838172068329078806),(1882,626466576583175281590834577562),(1883,16242098262),(1885,73147908135406415270502539),(1886,106113140604956),(1887,869262905857409130),(1888,16644522104),(1889,12483543070),(1890,1139544862251032757),(1891,1523837),(1892,16107651184),(1893,12483739702),(1894,15033909344),(1895,1080963428250927248),(1896,2064570),(1900,9335137974922652352681),(1901,12483493912),(1902,15436562534),(1903,9150512868060786516039),(1904,120960708993171),(1905,8855473044873370263623),(1906,1089988771460898955),(1907,4169432579004432842769),(1908,1288055334031769617),(1909,1522279351851835399),(1910,9298122867041077305433),(1916,76473524235189542268297410),(1917,10469466140),(1918,65289853522526062416937096),(1919,8892357570357997478059),(1922,97318457401482),(1923,9150454359204419666040),(1924,1067478468093370536),(1925,963853891262038105),(1926,106114751733806),(1927,6789226075724599992455),(1928,67706302970499545359835271),(1929,8486466127797655748697),(1930,9298167937122211668057),(1931,8855473062466562695215),(1933,133605428469966),(1934,64684246680382504472526987),(1935,69520134529876093897367686),(1936,9187325328253854843050),(1937,42041886280969409677244766961652039874),(1938,932332544376094855),(1939,1116998272919207993),(1940,9297807599670978142223),(1942,2066283055127776673814),(1945,11807033199947460124720),(1946,673463562138358127848027463694),(1947,31132238202052500923998222),(1948,73450656103665879947215002),(1949,73449401720558119835222150),(1950,842270997188419627),(1952,8855473083357954695207),(1953,2398324453952576544793),(1954,34155069282441684479819793),(1955,594269252609454745176567570470),(1956,31132754692872166214721561),(1959,594266230811594686652995780634),(1960,76473450295073266436792473),(1961,792729753094307879),(1962,96768432914478),(1964,1292580927314640918),(1965,72846340893923491622494343),(1966,529900603209179365515435851790),(1967,569517102317950776764696772622),(1968,4178567610929197779327296697917471),(1970,75264044855604722401665196),(1972,1288072926217814033),(1973,34154552751075877976154126),(1974,34155069282443883503075345),(1975,936862535235281035),(1977,7748420728314311917706),(1980,86446092128651537480409114),(1982,114363101986887),(1987,6494042131302062342279),(1989,8486466158038588162219),(1995,66494130168096287231303694),(1996,76473487328184548854448332),(1998,71636972302845518765350934),(1999,9335137999114122969294),(2001,5132014196880455362742932077797390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576214 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16242c2808900bd 0x13dc70e851500ca 0x25241e2839108d2 0x4c33c801712ee) (w 0x2ecc04b8f3480cb 0x1ee43fb8945091a 0x2cc40e581c1164a 0x1f74032891f0ada)) (q (w 0x19e470e8949069e 0x1b5c23484f70026 0xf141c883c70d82 0x19a032c01712ee) (w 0x34407281250312 0x19e5d980971ed2 0x32cc042c6411cfd 0x2265b886d313ba))) (q (q (w 0xd3c4fb86111779 0x3a6478581591a42 0xe4409b8337027a 0xbdc70e83a51cf6) (w 0x4c33c86451292 0x33a069c6511d6e 0x1adc374825104ce 0x6740ae869d0d3e)) (q (w 0x1c3438986cf0d7a 0xf14549811f0232 0x2bc3dc82a91c76 0x23844238377011e) (w 0x1fdc1d28e7b0722 0xeb43ec8225075e 0x38741d480130cf2 0x3bf2067c01905ee)))) (q (q (q (w 0x10241f98c7509ca 0x3964f580570086 0x105c785861113ed 0xd3c1e1870d1416) (w 0x348406780e51d32 0xce41c08c211e4a 0x39ec1c889af01a6 0x9ac3228949074a)) (q (w 0x85c328825b1d6e 0x1f646b088e3020a 0xea40098679075a 0x1ee2067c2f71c3a) (w 0x1942c782a90972 0x155c7cc8d2109ca 0x247c0d3856d008e 0x3aec19b84471cd2))) (q (q (w 0x5f464d8ee5050a 0x3adc12d80cf000a 0x39ec1d686510c9e 0x19e43228949074a) (w 0xbdc6b0826b0026 0x96c19840659c3a 0x131c63a40cf8ca2 0x2efc48f40d387d6)) (q (w 0x192072c55f0ada 0x5f470e83ad019e 0x3c9461040cf85ee 0x13f4690811302f2) (w 0x3c2c5908611082e 0x4c33c82f71d6e 0x41432881159d32 0x1c44505897d019e))))) (q (q (q (q (w 0xcec1ae83c30e1a 0xe444718d6100ca 0xeb43ec83a51cf6 0x252417b8e1d0752) (w 0x19600986790c8a 0x3082067c2ed0259 0xce41c0837f1b3a 0xd740678105026e)) (q (w 0x964351412d8422 0x238c1ae80cf025a 0xeb43ec80650422 0x38741d480130cf2) (w 0x39a2067c65105ee 0x5e451c864f1d02 0x13f420b81131a42 0x18443868a0b09f6))) (q (q (w 0x3c2c1a789f70786 0x194475b80cf1d32 0x38741d28e7b0722 0x19e4322894905ee) (w 0x3c8a032c0650026 0x238c47e814317be 0x212067c56d0b1e 0x14343e280cf07f6)) (q (w 0x244427e85011292 0x3adc726811b0c2e 0x1c34505814b135e 0x19444783430786) (w 0x39ec1c880130cf2 0x21617b8e1d074a 0x34944a2412d8c86 0x83c28685bf123e)))) (q (q (q (w 0x1b8c4fb865d1502 0x94069869d0c26 0x5640ae815b1592 0x25ac6ee8117033e) (w 0x3b8417a84ef1a42 0x214096894901ca 0x238442389af0506 0xeb43ec822511c6)) (q (w 0x1c344f986cf0752 0xd0c1e1871112fa 0xebc3fb8065111e 0x39ec1c880130cf2) (w 0x21617b8e1d074a 0x12a468584af1051 0x247c2c782cd03a2 0x26bc0728f0b0a46))) (q (q (w 0x194042814b11c6 0xebc1d28e7b0722 0x4c33c8e1d05ee 0x12bc5ee40e58a1a) (w 0xb340e884b9096a 0x1f12099c56d0b1e 0x2524099813d8c86 0x238c4d7850d01ca)) (q (w 0xe9403280850296 0x19e470e82f7075e 0x193473f40e58026 0x3934099c209003a) (w 0x25244fb8613137a 0x21413580e5025a 0xd0c1e1870d13e6 0xbdc1d28e7b0722)))))) (q (q (q (q (q (w 0x19e4032888f1c3a 0x33f45d340858026 0xd945548bd50f32 0x4cc4de40e582f2) (w 0x1c3456489f3024e 0xe444fb83c30c26 0x19e4032888f068a 0x38741d28e7b0026)) (q (w 0x1d3c48f412d85ee 0x39ec1c8855f0ada 0x19e470e82f7074a 0x39469041338026) (w 0xea4471826b025a 0x19444783450266 0xe9473d80130cf2 0x247a096c2f71c3a))) (q (q (w 0x1ee40da8e691bd2 0x69c0d88a39011e 0x1c34564879d0226 0xe444fb83c30c26) (w 0x5e409680850fba 0xd140998bd5087a 0x4c33c8065111e 0xbdc70e83a51cf6)) (q (w 0x12c18e80d28297 0x163c5c585930bde 0x12e1d6852f0d1e 0x1a9c08580830319) (w 0x3a1c36186a91ada 0x247c2c485850842 0x49c331801d0096 0x25f44ea8123023a)))) (q (q (q (w 0x1c546908ac90d9a 0x189c312870f0e22 0xf0c0a586230c26 0xd14099812d13ee) (w 0x211c49489af1292 0x39ec1c888e311c2 0x8941d787f7074a 0x38741d483ad0fb2)) (q (w 0x1f74032888f05ee 0x20e0098679010a 0x39a467b83fb1829 0x2f9c2528d5e8217) (w 0x42c59185ef0116 0xc743dc878900b6 0x282c1e282a3056e 0x238c3ae875312ee))) (q (q (w 0xe9473d83af0722 0x1941d483ad0fb2 0x1f7404186431d6e 0x38744d782f7010a) (w 0x42e0098679128a 0x16c772808b1abd 0x1ee447e8bdf0582 0x26e4221855f0906)) (q (w 0x251408585850b12 0xebc1d483ad0fb2 0x19e404287dd0c86 0x39fc70e82f70026) (w 0x5aa085c0830c82 0x376c30284690d12 0x42c2e882c3048e 0xeb43ec88e3135e))))) (q (q (q (q (w 0x2143ee82f70752 0x387404180130cf2 0x5e45b28d208217 0x39fc5cc83fb02b2) (w 0x3adc12d864100fa 0x238c123864308d2 0xeb40418065111e 0x1f7408582f71c3a)) (q (w 0x4760098679010a 0x289c2158e590321 0x162469084931d0e 0x158c36789d501ca) (w 0x1c3438a855f0ac2 0x25141558d951656 0x24a4085826b023a 0xe4447188e1108e))) (q (q (w 0x1fdc1d28e7b0752 0x223c70e82f7075e 0x42e009867900ca 0x47615480951e6d) (w 0x11a41fd80970d55 0x190c75b80cf024e 0x39fc0da84831a42 0x72c320858f0f72)) (q (w 0x42c48f856d0a82 0x38741d289af0106 0x1f74032888f05ee 0x20e0098679010a) (w 0x12ea067c3fb1f2d 0x190c31c83eb02fe 0x11a4067801d0096 0xbdc1d488e3135e)))) (q (q (q (w 0x2143ee8065111e 0x14342c780130cf2 0x12e70e856d0106 0xadc4a483451211) (w 0x12844a285ef17ce 0x12c47e88650936 0x26bc2b6858f0906 0xe9473d83ad11c6)) (q (w 0x19444782f71c3a 0x19e43dc80830a1a 0x12442c3404b8026 0x27542158e870e4a) (w 0xf0c38687150d9e 0x42e1a285210a3a 0x2514123848b0111 0x3adc09389cd056e))) (q (q (w 0x247c08589490c86 0x211c49487b90096 0x39ec1c888e311c2 0xbdc1d787f7074a) (w 0x1f74032888f1c3a 0x20c0098679010a 0x48e2e886088097 0x2514617848f0965)) (q (w 0x211c49484830246 0x30bc4a2412391c2 0x161c0448e870286 0x1d4c1e1833d0246) (w 0x2dc44e686cf0e1a 0x190c75b8513024e 0xe4447088471252 0xeb43ec83a51cf6))))))) (q (q (q (q (q (q (w 0xbdc1d787f70752 0x1434032888f1c3a 0x4c33c891f0106 0x2514202828e8113) (w 0x123c1f9848311fa 0x34c2c3844d090a 0x10ac0ac8e870e4a 0x1c5436789d5033a)) (q (w 0x14741e1801d0e1a 0x25241a285150a42 0x24a44d7891f0112 0xe4447188e1108e) (w 0xebc3fb83a51cf6 0x20c2868065111e 0x19e41d687d90582 0xbdc70e83a90026))) (q (q (w 0x19e404287dd0396 0x49c7b540898026 0x193410a8eb7128a 0x39ec1c885990ada) (w 0xea41d687d9074a 0xbdc032888f1c3a 0x39fc00986790f72 0x2522096c0890096)) (q (w 0x247c08581338c82 0x1ee40258e7f025a 0x238442389290112 0x1fdc1d28e7b0722) (w 0x223c70e82f7075e 0x20c009867900ca 0x252428a8eb68097 0x4c33c86410c9a)))) (q (q (q (w 0x153428540898106 0x3ad45558855025b 0x4bc069885b0c72 0x155a097c9eb0ca6) (w 0x17bc31d8be7110a 0x4bc1b681430ce2 0x9644f58c810112 0x23f456b823d0706)) (q (w 0x1f641d288e3135e 0x19470e83a9075a 0x4c33c80850fba 0x22617b80830a1a) (w 0x134c2d180f51cb5 0x18c418e85570f12 0xb0412486710c76 0x190c11e836d00b6))) (q (q (w 0xea41d687d911c6 0x2143ee80651c3a 0x1ee417b80830a1a 0x12c0478089012e) (w 0x2e02097c0130cf2 0x5fa0a1c4890bce 0x8f40a189451c0a 0x1c4c38a8a5b13aa)) (q (w 0x148428e83c3003a 0x4bc4a483450a2a 0x24a44d78e411cfe 0x39ec1c888e311c2) (w 0x20c032888f074a 0x25c3dc82c108d2 0x1f64025808f0112 0xea40098679075a))))) (q (q (q (q (w 0xb0467a82f71c3a 0x1f6404480970f72 0xea40098679075a 0x12c04782f71c3a) (w 0x2f7463985568113 0x126c250838310aa 0x25c47e886515ae 0x15b42c781cb0f72)) (q (w 0x12c0478089123e 0xeb43ec88e3135e 0x2143ee8e1d0752 0x20c28680130cf2) (w 0x4c4082404b85ee 0x2a1a044c1a702e2 0x39fc4a28cb3056e 0x238c4d786411cee))) (q (q (w 0xeb43ec83a51cf6 0x19e417b8e1d0752 0x11475b8e690026 0x14544a4836d02ae) (w 0xe3c75b848b0522 0x40426784cb123e 0x1ee46b881b501ea 0x2c43a88e6919ee)) (q (w 0x22404780bd0186 0x12c69081790f12 0xea41d687d911c6 0x2143ee80651c3a) (w 0x20c28680130cf2 0x189c184404585ee 0x67406886b90306 0x190436786bd1292)))) (q (q (q (w 0x39fc38687110e26 0x28fc5498323064a 0x38ec04a811d078a 0x120c3dc8d210552) (w 0x15b42c781cb01ca 0x1fdc1c888e31252 0x9ac032888f044a 0x1f74041850d008a)) (q (w 0xea41d687d9010a 0xbdc1d783a51cf6 0x12e70e80130cf2 0x39fa044c0950215) (w 0x25141e08af10412 0x161c5c3808f0906 0x157c50d85f1034e 0x34840bc82cd026a))) (q (q (w 0x211c49482a90112 0x9ac3fb88e311c2 0x247c28a801d008a 0xf0c38a89d50096) (w 0x20c032888f068a 0x19e41d780850fba 0x39ec1c889af0026 0x22617b8e1d074a)) (q (w 0x44450b800d1809 0x27ac75a8aca8163 0x346069807d0f32 0x90c0ab85070875) (w 0x161c24180db047e 0x33f42af8a1b1746 0x3014506826d00e2 0x2c406882f51732)))))) (q (q (q (q (q (w 0x7402288e301a6 0x2754025891f0a2a 0x223c1a283c30e2a 0xebc041850d00ca) (w 0xe9473d8391135e 0x1f6404487b900b6 0xbdc70e83a9075a 0x4c33c80850fba)) (q (w 0x22c4db858680e3 0x23f4226856314ce 0x23c0518113144e 0x6740cd81910ea2) (w 0x24a40ac817b02fa 0x223c3fb88e1108e 0xebc022826b00ca 0xea41d687d900b6))) (q (q (w 0x2143ee82f71c3a 0x348403880130cf2 0x275404487b90362 0x7438687150d9e) (w 0x1454290851d0786 0x1944478391068a 0x1f74041804b123e 0xbdc1d28e7b010a)) (q (w 0x16e70e80130cf2 0x16c038c6431291 0xe3a044c0130cf2 0x22e0888a1702f6) (w 0x15bc3188ddf17b9 0xb32058c3eb07de 0x55c0eb80611436 0x265a068c36d1cb6)))) (q (q (q (w 0x348438f8e690146 0xfcc072844d1646 0x238442389291436 0x144c135888f0722) (w 0x44c48f8eb70a1e 0x96c058808b01a2 0x12c02d89490112 0x20c2868e7b008a)) (q (w 0x1f6403280850fba 0xe941d783a9075a 0xbdc009867911c6 0x39e2069ce1d135e) (w 0x75c224849f12f6 0x3943b88bab159e 0x221403086710c76 0x34406983e90baa))) (q (q (w 0x22412d80b10116 0x12c02d894906da 0x1434022806511c6 0x1f6404287dd0106) (w 0xebc1d283a9075a 0x26bc009867905ee 0x2f4c36840459c3a 0x3c2c1a7878c8097)) (q (w 0x56400986791d32 0x3adc17b81791a42 0x16c1aa8f0e80b7 0x86432886451292) (w 0x5ec3a881fb06d2 0xbdc022838902fa 0xce2030c0130cf2 0x19609b821706ba))))) (q (q (q (q (w 0x3c42b9835f1435 0x3c244e2869519aa 0x238c09b80650fb2 0x5ec3a8816f070e) (w 0x2522032c38902fa 0xe24322865100b6 0x19e4022806100ca 0x38744d782f70026)) (q (w 0x53c0c583c280c3 0x2522041cb2f00cb 0xccc2fe40858c8a 0x9dc12e8b9d0ca2) (w 0xbb44d7838b1e12 0xbdc1738cd5000a 0x16a044ce1d008a 0x19e44a480890ca2))) (q (q (w 0x22e32280610026 0x17a044c6450111 0x9ac3118d110eb2 0x9ec4a28cd1132a) (w 0x238c17b8e1d0c6e 0x4c33c8949008a 0x31dc47e40b18bca 0x286c2a883f507f6)) (q (w 0x183c32b86930b5e 0x238c4d78e1d0c46 0x34602280130cf2 0x196c2de831b0491) (w 0x1f645ce805701a2 0x193c19a8e7f0162 0xe141df897d0ec6 0x25244018eb70112)))) (q (q (q (w 0x22c19d864519aa 0x18417380130cf2 0x2c670e804505ee 0x2b140ab805103ad) (w 0x2c43aa805f1d06 0x19e419d86451292 0xb9c1df80450026 0x3adc045813700c2)) (q (w 0x2c670e82f71006 0x120c3dc805101b5 0x162415180cd011e 0x1b443aa83c7033a) (w 0x86413540cd8e22 0x23c0f680431be6 0xf0c0ce82690462 0x1644bb86d7078e))) (q (q (w 0x286c3ae83f5023e 0x1a4c02f84fb1676 0x198c31186110c4e 0x3344be8a050cbe) (w 0x38744a48cd504fe 0x23844238929135e 0x114009867911c6 0x2c43228137000a)) (q (w 0xb9c0098679123e 0x18404481590116 0x387417b88031d6e 0xadc3bb405f832a) (w 0x219432789451cfe 0x2b144a487b906a2 0x39b42f286230b2e 0x1a5459880230396)))))))) (q (q (q (q (q (q (q (w 0x26bc70e805f0ada 0x114009867911c6 0x22c17b806105ce 0x259c04a8a1080bf) (w 0x39fc66882b704d6 0xd44432864f128a 0x25243dc84830b26 0x72c5c5858f0b2e)) (q (w 0x15b434a8b310046 0x211c49489af1c3a 0x4c33c88e311c2 0xe1404583bf008a) (w 0x143403082f70112 0x1454042408b80be 0x19e402f808b123e 0x34843288eb70026))) (q (q (w 0xbdc030808902f2 0x5f43288b7880bf 0x184176805f0ea2 0x114009867905ee) (w 0x252202fc6b51cf6 0x18674c8f2716b2 0x3874286852f0a5a 0x5641df805f111e)) (q (w 0x5e469080130cf2 0x131c1a8408585ee 0xd42044cd0b0952 0xcba045c50b0822) (w 0x4e404584c71a4a 0x2e2c2c7808903a2 0x5e41df805f010a 0x5ec0be875102de)))) (q (q (q (w 0x238c02282f70d2a 0x38744d780130cf2 0x219415b8944810b 0x72c5a783c70f72) (w 0x1b3c02d83450e1a 0x39b45c4894906a2 0x21475b802315c2 0x17c44788e3135e)) (q (w 0x4c33c817b02b2 0xbdc34a81791a42 0x8e70e80450d26 0x16e17b832f1c39) (w 0x3a643e283430105 0x1c343a9805b048e 0x1b4436784690d8a 0x49c5c48aed1292))) (q (q (w 0x3adc5708e6d09e2 0x56402f888f11c6 0x34840b787f702f6 0x1a4c17b869502f2) (w 0x8c48f8e1d008a 0x3a02dc0130cf2 0x38c428540838a4e 0x1f742de81390c12)) (q (w 0x238c4d78a810cba 0x4c33c805f111e 0x2edc28540858822 0x66c0ce8113011e) (w 0x2fd4042408982b2 0x1b44367897d0e1a 0x188c0bc8d210112 0x247c70e80450d26))))) (q (q (q (q (w 0x5f43a884110046 0xd1402d82f702f6 0x4c33c805f111e 0x2f345eb8e98810b) (w 0xd14042850d0a52 0x26bc70e80831292 0xefc02f888f11c6 0x3484009867902b2)) (q (w 0x20e02d82f702f2 0x1434298852900c1 0x223c47189af1c3a 0x19e40ac83bf00be) (w 0xbdc0bc8d210026 0x4e42fa406180b6 0x18e454083170fba 0x17d2042c6231292))) (q (q (w 0x2f5c0cd87dd0226 0x21418b87950dae 0xfcc03086430c72 0x26bc0418f9f098e) (w 0x56402f888f11c6 0x34840bd817d0ea2 0x1a4c078869502f2 0xbdc0b78e1d008a)) (q (w 0x4c33c8023123e 0x1a5402f832f00b6 0x18617b8e1d008a 0x20e06d805103a9) (w 0xadc042c9d11765 0x34b41a280708113 0x1ee405680830546 0xad473484890112)))) (q (q (q (w 0x11842f4894506d2 0x247c02d80610bda 0x179413f8c790046 0x11470e86950d26) (w 0x5641df805f111e 0x5bc0bd817d0ea2 0x5e469080130cf2 0x17cc197402385ee)) (q (w 0x8c2b982f700be 0x2bc572405b9c3a 0x1434205843a80c3 0x1d7400b8585003a) (w 0x17fc164826b013a 0x238442389290546 0x22602a80130cf2 0x142c2de8c851d6d))) (q (q (w 0x1d4c2c2850d0876 0x9ac36886cf0ec6 0xec01b8e7f033a 0x2114703808f015a) (w 0x12c40308e690112 0x15402d8945181e 0xefc02f888f008a 0x5ec0be875102b2)) (q (w 0x157c17b81791a42 0x238c4d78a1b0ae6 0x15b448f854f0ade 0x387434380130cf2) (w 0x12dc19740558046 0x1ee44f188fd0812 0x1d440ac805f00aa 0x5e4690817b02fa)))))) (q (q (q (q (q (w 0x286c2b9855f05ee 0x15442b788e3135e 0x3874011856d123e 0x90202ac0130cf2) (w 0x29a202dc409015e 0x49c3ee801d0816 0x223c4718113022e 0x100c33781568113)) (q (w 0x1a4428587c500b2 0xd1432e408b8a1a 0x12244a285cf1292 0x10ec23f85bd1cd2) (w 0x223c0458031006e 0x15434880f10c46 0x25f41818483008a 0x1d4c2c2850d0da2))) (q (q (w 0x153c044819b0d9e 0x1d442b988e31436 0x26bc02f817b02fa 0x5e4690816f02b2) (w 0x15b448f855f05ee 0x4c33c8e1d0046 0x13c42281d68117 0x39a400b810d0546)) (q (w 0x102c204803b1d6e 0x1b5c24187530116 0x2240cd83030d9e 0x153c48f80550d22) (w 0x157c2b98a1b0ada 0x5f469087510046 0x5640bd817902de 0x238c17b89af1c3a)))) (q (q (q (w 0x17c02280130cf2 0x31c44224017877e 0x285c2fa80ad0592 0xe24673821d0c6e) (w 0x15b42b986430716 0x286c00380050aee 0x122c4a287b90a06 0x17c17b84830912)) (q (w 0x26bc02283f1077e 0x38742b6891f11c6 0x308473480130cf2 0x1400b8cf7000e) (w 0xd9409d8be08047 0x3ccc714844e809f 0x17d41a289bd1d32 0x285c32185031292))) (q (q (w 0x223c1c48ce705c2 0x238c4d78a1b07e2 0x30840278d2119ee 0x17c00b8005000e) (w 0x1c1c4bb82f7008a 0x247c01185870eba 0x19e470e85770ada 0x33dc284855f0026)) (q (w 0x1c00280171842 0xe241978c8a8047 0x2fc05781d6809f 0x38742bb856d077e) (w 0x154572804e80ab 0x17c17b80070046 0x286c2b98045002e 0x19e470e88e3135e))))) (q (q (q (q (w 0x9741c540238026 0x272c6f981ed04c6 0x39fc09382ab0412 0x3c3208d21128a) (w 0x1f744a481710a86 0xd0c1a0833d068a 0x223c47088471252 0x11400b83bf00be)) (q (w 0x387447189af0ae6 0x3b943a880dd1d6e 0x4c33c802305ee 0x26ac099400f84d6) (w 0x8244f9897d1cfe 0xf1c74b870d0e22 0x15b448f805f111e 0x9ac00986791c3a))) (q (q (w 0x25142f5849c80ab 0x15415182ab108a 0x49c6d087b9093e 0x223c47189af1a42) (w 0x5c1f883bf00be 0x3adc70e8573008a 0x4c33c82f71dca 0x2522007c00f04d6)) (q (w 0xf1c28a82a30246 0x275438685850b0e 0x2b2438289f3072e 0x1f7202ac1271752) (w 0x15419d83431d0a 0x3cc17484590fb2 0xe546c2838905c2 0x1d444898d21001e)))) (q (q (q (w 0x11417b8eb71dca 0x157c00b805f111e 0x247c47189af1436 0x38742bb87f70ada) (w 0x3e01180130cf2 0x10144b289ad0259 0x1d4202aca1b07e2 0x1544b2844912ea)) (q (w 0x11400b82f7001e 0x238c70e89af1436 0x3e01180130cf2 0x251408e83970299) (w 0x2e425b87b91a42 0x24a44d784490152 0xfc447188e1108e 0x15b448f8045002e))) (q (q (w 0x23c70e85770fee 0x17c4478209001e 0xe2a02ac0130cf2 0x39fc02a86431586) (w 0xfc417b826b0c9a 0x286c2028045002e 0x19e44718e1d135e 0x242c74c40558026)) (q (w 0x1d4469082e108ee 0x1543c480c30712 0x223c02282f7135e 0x5c009867900be) (w 0x156007808f0046 0xefc05a80c303ad 0x22e70e85770ada 0x5343ee80d50f71))))))) (q (q (q (q (q (q (w 0x2a4c10483970dd6 0x190433482ab1cfe 0x2fc466a89450cce 0x9dc4e280f305d2) (w 0x25d41258f0504ba 0x211c494838b0712 0x26bc50d804511c2 0x1fdc2b6891f11c6)) (q (w 0x9ac0478e1d0aee 0xbdc77287510116 0x5c011800f00aa 0x4c33c805f111e) (w 0xe241e48750801f 0x3c03e80558f12 0x11402f80170046 0x22e17b80130cf2))) (q (q (w 0xbdc02280170711 0x16142918e98813b 0x1ee469089d50362 0x26f415480a30e0a) (w 0x247c2af88f50e02 0x92c1708e690ada 0x193473f82090716 0x1d442b9820d1936)) (q (w 0x9ac045809d1c3a 0x5c011800f00aa 0x17c44782f7008a 0x326c03880130cf2) (w 0x1540458751041a 0x38742b98023001e 0x114009867905ee 0x232007c01700be)))) (q (q (q (w 0x3c2ab83890202 0x11417b8e1d002e 0xb742ab400f80be 0x204c78840178712) (w 0x2b141b385fd09d2 0x359c1e78b9d0c72 0xe143a8825d1992 0x5ec0bc816f02fa)) (q (w 0x2e5c13b8f09002e 0x21200bcb0316e6 0xad43dc8e69091a 0xb1469087511cda) (w 0x5f44a2832f0546 0x344c0ac817b02f2 0xc5c1c483691476 0x179400b81fb0622))) (q (q (w 0x26bc70e8b731606 0x3c462805f008a 0x5e17b80130cf2 0xcec08a842f0a15) (w 0xb1c3048d0d1d7e 0xcbc2f98a3b1ea2 0x3c46280451c82 0x28144be83030906)) (q (w 0x1d4c2c2850d0da2 0x153c044819b0d9e 0x1d442b988e31436 0x26bc02f817b02fa) (w 0xbdc0bc8d2102b2 0x5c2b6891f0abe 0x8e00986791c3a 0xa441628a5515e9))))) (q (q (q (q (w 0xda401182d5058e 0x3c46280451866 0x153c04483030aa2 0x1d442b988e31436) (w 0x26bc02f817b02fa 0xbdc0bc8d210abe 0x387400b856d123e 0x8e0ac80130cf2)) (q (w 0x1ee45be848b1cd1 0xc2c7628d1305ae 0xc0c241802318f2 0x154469087510112) (w 0x5ec0bc817d0a9e 0x231402f82f702b2 0x286c2b9855f001e 0x15b448f88e3135e))) (q (q (w 0x4c33c8e1d002e 0x1abc3b7405583f6 0x19347348e7f0916 0x9ac12e8a0d0a0a) (w 0x375c06387b9043e 0x344c02782a305ae 0xe2453b824b05d2 0x1140fd80551816)) (q (w 0x3c462805f111e 0x286c2b9855f05ee 0x247c2b788e3135e 0x19e470e80170ada) (w 0x3bfc614404f8026 0x307202ac32f1e12 0xbc12e8f050cd2 0x15418f8cd5148e)))) (q (q (q (w 0xbd40068cdb0896 0x238c50d85730712 0x2e5c70e80170ade 0x11402789af00be) (w 0x4c33c800f118a 0x16c47e402f85ee 0x5541b5848903a6 0x28b413b8303128a)) (q (w 0x1d4401180891612 0x5f42a783851a42 0xbc0ac817b02f2 0x15dc48f804f172e) (w 0x15cc50d856f0ada 0x3c46280170abe 0xbdc4d78e1d00be 0x114009867911c6))) (q (q (w 0x243c78584fc801f 0x5e05186ca8027 0x2052011c5a71e11 0x2fdc386402f97de) (w 0x14543998356808b 0x58a027c6551bb2 0x6c0c2882f1136 0x5440a7837b00d2)) (q (w 0x1b241e1819f01be 0x13f43a689770dae 0x31202ac1191676 0x19f43dc405b9ede) (w 0x2f94239405f8f52 0x1d2436b89dd033a 0x3b22038c4fb0e9a 0x13c50f40858bd6)))))) (q (q (q (q (q (w 0x3a044cdd91d9a 0x19240f4408b8c96 0x3b44007862d0992 0x27625e8e44811b) (w 0x306a058cefb0fd9 0x19d43ec40c5875e 0x3361418a23057e 0x380a068c3ef0af1)) (q (w 0x191479040d3949a 0x3962d28b1881ab 0x8da078c2011aa9 0x7ec20a40f38b3a) (w 0x16e002805a81eb 0x3e72080c1751c55 0xf9c4af410b88c6 0x40605b8100821b))) (q (q (w 0x45604a82a91079 0x2e2408cc6490039 0x2522091c08b001e 0xf0c096c3450c7e) (w 0x48c097c6cf0e1a 0x252c3fb888f0736 0x564045800f118a 0x3a099ced102de)) (q (w 0xaac10741358c7e 0x140428c85ad01e6 0xb9426e80ef1972 0x1b6437b87830dc6) (w 0x331471b82270db6 0xe5c324801d024e 0xd141e383c304d2 0x2814386813512ae)))) (q (q (q (w 0x1b44367897d13c2 0x225c42b89370246 0x4cc33a88cd0ffe 0xddc007860d0116) (w 0x34f400c816f02b2 0x4ce768817d02f6 0x3c5428d81cd0fc9 0x100209bc95709ee)) (q (w 0x16b410785c71336 0x1b7c26280ef065a 0x289c373876d0e82 0x135c743871f07ca) (w 0x4e620e85850ac6 0x1f9409c81cd124d 0x196c32f82350692 0x282425e81e90c46))) (q (q (w 0x18344ab813709fa 0x4cc00c800b001e 0x1b3c3a989e112fa 0x48c3688a051c4e) (w 0x5640be817b1a7a 0x5bc3ff84f7024e 0x3c31f89371da2 0x247c3e28b38826f)) (q (w 0x13f4748865e8287 0x5360e6891e8297 0x188c0f441538a2a 0x4c3ee84bd1642) (w 0x5564a484f7001e 0x252431181530cbd 0x12f40a98cb882d7 0x3c0aa816b03d2))))) (q (q (q (q (w 0x5564a4812709ee 0x5320a9c1531291 0xd243ee81531672 0x1fdc09a894902aa) (w 0x28143a981370cea 0x48c36886cf12fa 0x34f4005816f02b2 0x3b44099817d02f6)) (q (w 0x3c3a181e88247 0xef2099c8f31da2 0x58c3d1818105f2 0x2dc40758069004e) (w 0x2b2438686cf1712 0xd141c483910786 0x23c40938377119a 0x1f9209bc1cd10ae))) (q (q (w 0x140478a8137082e 0x4de09384f71972 0x73446683451541 0x3c5428d87e5029b) (w 0x25dc0a6415389ee 0x4cc25e81370e9a 0x3b44091895709ee 0x22c580800f0c1a)) (q (w 0xbfc00d87a2829b 0xd243d781511752 0x398a0aac069024e 0x33145d4865f004a) (w 0x96443c416b80d2 0x3b4400c809f1a7a 0x1a9c3c2853682db 0x56c2b0816d0d4a)))) (q (q (q (w 0x23341d1838f0ffe 0x1624229816b068a 0x1f940a689270b0a 0x2dc4034815302aa) (w 0x1c1c3a9878b1712 0x282c4bb86d70d92 0x12f426881370e9a 0x3c30689570266)) (q (w 0x48c27b8ed106ee 0x215c478808b1602 0x10f44ae4133926e 0x58c0348b70826f) (w 0x2b2438680eb0d9e 0x9aa0a6c1270786 0x18fc09941538146 0x3cf46ff4133801e))) (q (q (w 0x1fc6404155939a 0x28c47e838f0f2e 0x48c7688155011e 0x24ac0458b01024e) (w 0xa0c099867511c6 0x824323893a82ab 0x23f4051816d8d96 0xe3c3cb824b0986)) (q (w 0x49c0918ed1001e 0x4cc33a808b1602 0x5541558ea50506 0x5560998675118a) (w 0x1b445028a6109f9 0x247c0e68f0a82e3 0x5c432089490a2a 0x67c36582091276))))))))) (q (q (q (q (q (q (q (w 0x23f20b8c12709ee 0x1fc0b880a31902 0xe3c3cb824b00ee 0x2c040918ed102aa) (w 0x19d4471892b0116 0x3a03bc2830266 0x1dc3dc809502da 0x2c0409381330cea)) (q (w 0x92c1c740778116 0x2c040918ed100ee 0x4bc0cf40778116 0x1b3c5c4412f801e) (w 0x2d14564870d0f46 0xe9c4a487f7068a 0x3c30682f90c7e 0x19d4470812706ee))) (q (q (w 0x4b40a641558722 0x23844238377001e 0x49c1c8812f0126 0x22c58081230712) (w 0x4b609986751da2 0xadc4a48a6f1d49 0xf0c1e283450546 0x4b45c486cf0e1a)) (q (w 0x5541de8d870302 0x4bc04980911256 0xe441c78273118a 0x49c76881230712) (w 0x4cc33a808b1602 0x4b6323800e8123 0x219a097c76b0c41 0x4bc2688d3d015a)))) (q (q (q (w 0x3b441c78259001e 0x2e241a28e8c829b 0x18fc3fb815d1292 0x5343ec83a702aa) (w 0x4bc2688d3d0032 0x2443dc812d0b36 0x4cc33a800f118a 0xe3c12c838904e6)) (q (w 0x3b440458b010246 0x50a048c07704d6 0x50e33a81cf0392 0x5361fd809713a5) (w 0x50a0aac0c1160d 0x14043dc8a0b0ea6 0x55447e83fb029a 0x4bc25e84d11a7a))) (q (q (w 0x13dc007859b1276 0xe8c3fb8259024e 0x4cc33a892b1b0e 0xe24139839f019a) (w 0x22c5808123071e 0x24403b826b1da2 0x3c08c800f0c8e 0x360c3cb40778116)) (q (w 0x5e41c7800f0276 0x24676880771af6 0x23341a180450785 0x33e2022c7e50236) (w 0x96469e81238262 0x255a099ced102f2 0x1163f280450a36 0x46c1e187450025))))) (q (q (q (q (w 0x19d43ee88c51292 0x3a009caa5008a 0x5e457b8b490b82 0x24403b8d7b1da2) (w 0x4cc0094045826a 0xe3c58087970376 0x35ec5a4839102f2 0x24400e8ed100ee)) (q (w 0x134425e81350116 0x276a09dc00f008a 0x22c09d8259036a 0x5e41c78b4904e6) (w 0x24476880771af6 0x69c0898b908277 0x9cc3cb8a0d00fe 0x35ec0bc838f1692))) (q (q (w 0x384428a8ed100ee 0x22c048801d026a 0x3e1a09dc13b1c3e 0x4c05e839f019a) (w 0x4ec12c81331a7a 0x4d402284bd09a2 0xe441398091003a 0x35ec0bc8b49071e)) (q (w 0x3c7688b0100ee 0x191c46140138116 0x198c46385bf008b 0xf0c66c88cb0586) (w 0x1d3450589770f16 0x164c2c7407789fa 0x143469c856d0d1e 0x13dc007829f00ee)))) (q (q (q (w 0x3c9c1c8838f1b02 0x4c1c483a50116 0x3c3b581e9097a 0xf4005811309ee) (w 0x514007863f034e 0xf60d3808b09ee 0x3ec0f4868b0aad 0x13dc0d3803d002a)) (q (w 0x4c1c4800f0c7e 0x33dc26881e4807b 0xf406180bd15ee 0xf61c78259001e) (w 0xbfc27180e10a65 0xd24556814f0652 0x1c1c364851b0236 0x1de505878b0e9a))) (q (q (w 0x276a01ec1790079 0x5e45a4838f075a 0x13dc009808b007a 0x246323896e807b) (w 0x191c48e40fb8a2a 0x13f410480fb0267 0x1c344f98a0b0656 0x14545c8413b8786)) (q (w 0x32320a1c8cb138e 0x39c45c882a901f6 0x13f207dc13b1506 0x1c3450580fb143a) (w 0x12f431f81431ce6 0x156408981b50362 0x283403f81a71812 0x22c007826b180a)))))) (q (q (q (q (q (w 0xe4401e84f70cfe 0x4c5a483a5075a 0x3ee0bc838f0496 0x79409584d11ee5) (w 0xe3c07d82590246 0xf4007817915ee 0x3ee4ea8442807b 0x2cc43498b6d1d99)) (q (w 0x4ee32f86230257 0x1c08881570a1a 0xeea0a2c1a90262 0x27540a2816d8352) (w 0xf1c388871512fa 0x3b041df82a3047e 0xefc0b6414583ea 0x2f414d416d83ea))) (q (q (w 0x25f44ea813a82e3 0x9ac70c87110e2a 0x6c4027805f02e2 0x97c0a2816d036a) (w 0x234002801303ea 0x3b2c76083450016 0x26e4042413b8116 0x1c5462089d5010e)) (q (w 0x17c0888e1902ae 0x6c40d48ecd009e 0x4c40038005036a 0x1a3a042c2831d82) (w 0x3b3431185850abe 0x27540da850d0cbe 0x1c4438a815712fa 0xee413e83c30222)))) (q (q (q (w 0x319476440878722 0x363476e8aa707f6 0x10c62c82030436 0x55c2a284310866) (w 0x6a40da8111009e 0x4c400384f7017a 0x367c32f41459d82 0x55c0d8850d05b6)) (q (w 0x5b40d4811082db 0xa8c1e3871112fa 0x21c0a2826b010a 0x4c09d836f1076) (w 0x4c400383bf09ee 0x3b041a2800b011a 0x216045803d1d96 0x172476689b91d91))) (q (q (w 0x286c32f862313d2 0x1c544ea871112fa 0x4ee0da804e810f 0x9ac15b82551d91) (w 0x17b40438e19078e 0x17c41d81fd07e6 0xcc02c805100ae 0x2c0468007010a)) (q (w 0x4ec0458ecb068a 0x4c27b803d1d82 0x17c04383c28067 0x18bc34b81b10722) (w 0x7fc0058a1b001e 0x3b746548d8c80af 0x2f1a042c97f08a2 0x21413581b105be))))) (q (q (q (q (w 0x116c2ac81b51d9a 0x1724764805708c2 0x1c1df8a1b07e6 0x22c76583450016) (w 0x3c31781ff03ee 0x140fd825f0026 0x2163238edc80af 0x4ec5e884fb07f6)) (q (w 0x3ca043c00f09ee 0x198c1cc882f07f6 0xf0c1e3878f09f6 0x1d544bb8a0b12fa) (w 0x4ac0a2c75d0ea6 0x326405880870be2 0x17cc6a58d8d0896 0x13dc09d80050bde))) (q (q (w 0x3c31782f903f6 0x1612043c41907d2 0x15b40588ecd028a 0x1a3c6c683b70abe) (w 0xbe42f98d4b0d22 0x4ae20c800f0c5e 0x1e3c15b81b10f51 0x110c3ae8977078e)) (q (w 0x36342258c990162 0xa8c512826a828b 0x1be20b6c3c7136a 0x137c22981718e3e) (w 0x16142c480e707a6 0xcac27d8e930cbe 0x282c4be89d5137a 0x1c34388871513e6)))) (q (q (q (w 0x1024021820302da 0x6d47668145017e 0x164043812b1d92 0x12f402b83e90832) (w 0x7ec317825f03d2 0x2341a2813b0066 0x13dc009800f1d82 0x1401e808b1d96)) (q (w 0x3c31f81310016 0x1bdc71986da8067 0x1e5445282e512ee 0x27dc1cb83990726) (w 0x59c31180b11642 0x155c0f481db01de 0x17c25e832b0652 0x2f3c0dc84fd13e6))) (q (q (w 0x3c306856d17a2 0x3b6c1a1811b0026 0x2c760808b1d96 0xcc01e813506b6) (w 0x59c058405789ee 0x25dc364855700ca 0x30b43ca84bd0abe 0xd0c08d8b210f5e)) (q (w 0xf0c1bc832880b3 0x1d3403b89770e0e 0x188c0f484bd09fa 0xd6c02b8ecd00b2) (w 0x46c1a181351d82 0x183400580331db6 0x13dc009867f001e 0xce045803d1d96))))))) (q (q (q (q (q (q (w 0x10840f6889b0e3d 0xde417e845309be 0x197c33181db044e 0xcac19485851d26) (w 0x282c38387530f16 0x13dc04484fd0e9a 0x15e13485150afe 0x20c402ccb4b0d41)) (q (w 0x1643a84065905e 0x166032867d108e 0x19615981b100bd 0x21e1cb81a90161) (w 0x226494867d1149 0x25dc1e18057078d 0x14541a284fd0e9a 0x23633e889a80af))) (q (q (w 0x137c5c640e791c2 0x16142c4841b08a6 0x25f44ea84fb0cbe 0x1c3438887151416) (w 0x19402c412b8a2a 0x4ac1e183c704d2 0x39c044800f0c1a 0x198c2d6808480b3)) (q (w 0x282c4be832709f6 0x1c3438882ff13e6 0x16404383c313ee 0x46c09081291db6) (w 0x3c25e84d100ae 0x16628a83450cfe 0x1960f483e10c41 0x5cc05883931061)))) (q (q (q (w 0x157c069855702ce 0x19431189f7185a 0x4c007851500b2 0x3b041a2803309ee) (w 0x166045803d1d96 0x34c317817305dd 0x27c400780650aae 0x13f2042c0130ada)) (q (w 0xd6c08d808797a2 0x21425e81b51db6 0xd1402c8ecd0ada 0x3b2c27b80131d82) (w 0x18fc019803d0116 0x3840b84033801e 0x53c19484df0842 0x3b041a487af0cc6))) (q (q (w 0x16142c48453026a 0x1b2438387530f16 0x2245e2874d1416 0xf4765811b01ce) (w 0x2be202cc5170116 0xca4521841f01c2 0x1c1c5058151029e 0x135c3ca878b0d92)) (q (w 0x264c616865f08a6 0x3b0403283490c46 0x22427b800f0c1a 0x22c765811b01ce) (w 0x18fc042c4bd0a2e 0x16601e800f00b2 0x39ac02c81b31db5 0x39ac0d1803d0066))))) (q (q (q (q (w 0x2a62019c03d0066 0x166104803d8b7e 0x1dc1be87071751 0x21465c8bbd0e9a) (w 0x4c33f800f0c1a 0xcc761808b1d96 0x1652070c3490caa 0xe941c48b03045e)) (q (w 0x4ae28a8c2c8253 0x152209dce750aa9 0x27b42f7858f07d2 0x27c40b481d319de) (w 0x91409d8155163e 0xafc68989390476 0x2dcc13b802306d2 0x28ac61980330cfe))) (q (q (w 0x18b4315862f074a 0x4c27b81290c32 0x15b40e94023801e 0x30b4519413b831e) (w 0x73c69b817b0e56 0x8ec14f813b015a 0xafc689833b1272 0x19fc1b48d870506)) (q (w 0x30cc03d8a2b0066 0x4a4315862f0c46 0xe24011855f001e 0x386a056c013074a) (w 0x4ac411889512de 0xcec13581cd0faa 0x7d4516825306e6 0x191c011855f015a)))) (q (q (q (w 0x4a4311862f0c56 0xe94619838902b2 0x4c019808b001e 0x16b404a820e8047) (w 0x1b94196865b00be 0x1a943d186230392 0xcfc1a380651db6 0x20bc25e8085004e)) (q (w 0x13fc0ae815b02d6 0x2e245b88b571972 0x1b5c3838a0b12fa 0x16143ae87530eaa) (w 0x2c409a8ec10a2a 0x157c2b685771d9a 0x13dc009800f0c1a 0xcc761812701ce))) (q (q (w 0x21604580231d96 0x197c11a8eeb0271 0x16242b083e30e7e 0x196c65c84ff0b0a) (w 0x25f44f08a050ea6 0x2c439786d10d9e 0x18340e481bf00be 0x49c0738089001e)) (q (w 0x38476540ad8a2a 0x4d476085150116 0x1a641f140e18046 0x16142c480930ac2) (w 0x20bc36b875316e2 0x5740ad874d1416 0x49c59d84fd02be 0x19431180ac8127)))))) (q (q (q (q (w 0x17c0588093097a 0x38476d81c9037e 0x3b2c27b800f0a2a 0x3b0c07380890116) (w 0x21409a8ec10066 0x188c02540938046 0x13dc00780650e5e 0x3b6c1a480331d86)) (q (w 0x3b040498ecd039a 0x8c7658085026a 0x57c03b404b8116 0x12c25e8b3b09fa) (w 0x71c76d835b0162 0x3b040498ecd039a 0x3b2c7618127026a 0x3c306808b0046))) (q (q (w 0xcc27b80130cfe 0x12e28d80548047 0x3b244f68f451b19 0x21c2868d250b1e) (w 0x12c76d81cb00be 0x15c766856d1406 0x3c1ef84bd0992 0xcc76181270026)) (q (w 0x39ac0458ecb068a 0x27b4576404b8046 0x27bc2aa858f08ae 0x13c1ad856d0382) (w 0x18b42d480330a1a 0x195427b804b00ca 0x29f202ac00f0026 0x1a401381db05fa)))) (q (q (w 0x13fc134822701da 0x2dc419583291972 0x1c1c50583c71712 0x1e543c589770dae) (w 0x188c02a89f70cbe 0x19541a2804b00ca 0x39c04484f7001e 0x3b0c09380231cd6)) (w 0x12e0458ecb0066 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,242),(9,2064562),(11,2914797255920890142742),(14,14362787926),(17,12953469015),(20,1585333595798208599),(21,846849518089030855946956030024),(23,326709292092769393077737896796455703085086),(25,11946680407),(26,569517707961641409315949715604),(30,36574175471421784959795225),(34,133603548512320),(35,9335169525961117360267),(36,84629271881429188815798289),(37,102266527752279),(38,9740205157030922625030),(39,1008923976758403161),(44,36574175471421784959868953),(45,7674777888649368551563),(46,1585388572990251095),(47,12483428368),(48,1085481323139833991),(50,9150684072474041794738),(51,3189376805062066332831583849902155996778979345),(53,1085495067505189009),(54,1139540460647653546),(56,544720216863701650227771727886),(59,849264348114804446113095409689),(62,113262248444051),(65,37222603098597377640277616519279640711),(67,5131994359914411246737367526473750),(68,1523813),(69,183),(70,12483125315),(72,9150679535333000208423),(78,15237960912789815353375),(88,12483526684),(89,936862535235395729),(98,139100771729565),(99,139104932995265),(102,9298028306845622722732),(103,66494720499940390758244366),(104,1139544312495481045),(105,14765670539),(106,1121499673859096746),(111,86448526675474818955157523),(114,9150670557827942711496),(115,1523779),(116,155185875094005305429377127046689518272535),(120,8412526041763293757582),(121,277330306866150144393750085666),(122,102816753819822),(123,34154552733074675485499430),(125,1932106369059192911),(127,911196412064140109638250856502),(128,8412557569709665673355),(129,9335151512112028336334),(130,873791246241448070),(133,8744679977246288764950),(134,626472622171585122908306514120),(135,1103480874954039442),(138,2398346971400487780369),(140,16308944982),(142,31132238202052500856758289),(145,788217356300263559),(148,9335151513209727836338),(149,4464634536726975143992),(150,231),(151,8966135548799899549850),(153,133605695996000),(154,249),(155,12323339334091253866566),(156,17678218866634086520540377054267893648052905503532632466702342),(158,1121519462718980185),(159,968387730009702535),(160,7932924206644854997131),(161,5030584812260816537106019697295382),(163,1026919683100868776),(164,7896026205551691227270),(165,511841506800300719987525046715560516452374),(166,31133049957884130555584529),(169,95662813470735),(170,932341891634372743),(177,163425615864559321056148537350),(178,1139513521471742109),(181,34348745257497599698115149610225852366472685510671),(203,240186967199489090452912824335),(226,1013396787307986972),(240,139102315061402),(241,58639802121817036587942022),(242,873792345753075846),(243,873796743799586950),(246,14905419600110310195234),(247,8892357587952331268290),(248,873793445264703622),(261,2089335797133173826439968242941962),(263,10847144907794660253702),(272,1035927981531660455),(273,1035927981128999046),(276,8782530966338704686193726175043598),(279,1990883),(281,1040445325121503367),(295,2170465435547780508135207559380998),(301,1089988769246183595),(302,95669055742090),(303,102266125508746),(304,1523827),(309,1425454),(311,7464798320403150999799123879002129),(314,515036255499018370953050669192),(319,130302598029450),(320,9150666047630171045977),(323,11142342363015744405542),(329,819754099772031030),(343,960738189015586725194300145681),(349,842269349196734606),(364,8855504605810728960144),(369,842269899086880907),(370,11289920815357093109778),(377,837769598330101906),(385,3579082725447916797974),(386,29233222134314316329596799643072931737703702249482),(393,1139544859096866925),(396,9150512907648506642489),(398,7158187983745028841627),(399,1139544861982597307),(427,9150593984536695742522),(428,76472970675220451356410024),(432,76473561182723634733170895),(433,5132063721434494065044532141555906),(436,846779546229653676),(440,2821370972585495376894619756300612719921004598),(442,1116994424628682904),(462,2515266397298923014271456770277404),(464,873804443132747949),(473,1139543209829400749),(474,4169401058206027399182),(485,869298643676774542),(498,14794739153262386675778),(512,12027736546106405347334),(519,1040449725315760270),(531,157239759593498),(536,7416487435122425118868),(539,14094123101),(545,1585329197751664719),(549,113263389532298),(551,2066283061724846432270),(558,111611974221965),(563,1080969473349263407),(586,788223404620898439),(591,8412670175645416308881),(600,8892357580805304238225),(603,72846193301955953345216706),(608,8117513250619136376978),(610,1522279351851835410),(622,931043344219167655751412285492),(624,16617236399593237087901235419493253126),(632,5131994359914743288121347778273306),(655,102815008735247),(661,1139544311153000629),(668,1585333595798208537),(670,139101778436253),(675,1117015867454570648),(677,62476231120297846563851675032787419202),(685,931005871429744064899861381174),(691,307039356319737415769300418588),(696,1026942224498704541),(701,1139534414541709485),(704,1139544311555858619),(709,8855364996965891448886),(710,124528251687765581851271193),(712,963870386016215063),(713,15906513073),(715,136355885244595),(716,1982691),(717,1884387),(719,7158178969948368552070),(725,15054083459546891345990),(728,56523997470041351514079371),(729,1035945575932190859),(731,128106460790951),(737,102264380407942),(738,1085494517078286505),(740,1139544862318362829),(742,12617969311017995788313),(747,76171477306276165937881288),(748,1585320400987488281),(759,131957301805228),(763,13577348635934797389872),(768,2398328957551734112270),(788,13724936101522781667380),(794,596756016009297068013580206256),(798,1094477526070542490),(821,279805884750227058823260405774),(827,16913031354),(832,4612231005115496538168),(834,7711175922554062979094),(844,14351864145614343323654),(845,8486466158039661658246),(846,14499438098204019736582),(848,14315123789751604543522),(850,14942159955973048975366),(852,15089887040847405711394),(856,3547439),(857,11142342353119804121105),(858,1581239),(863,9150449853946866901047),(864,3547409),(866,3449113),(867,3514649),(868,3547417),(869,1734183115005848895502),(871,3383583),(874,3514655),(875,3547423),(878,14499591248083033849922),(879,3187015),(880,1445699466153213966),(887,3481903),(890,3186995),(892,1819518576525467666),(893,120958292803731),(894,3219829),(895,170980568432728),(899,3547447),(900,26296165934664916056399889),(901,932325396946477086),(907,4169432579004432842800),(908,2515308503280075497716417898545186),(910,3318087),(911,14942313105852063088706),(912,66497856869826268782346380),(914,15052993570294320398402),(917,1116972981198831736),(920,139102583742621),(923,2951834876848101343246),(924,3514703),(927,3187027),(933,3514711),(941,9334921798841869369497),(943,9150427318912206028920),(945,3449191),(946,3481959),(949,134706483388570),(951,11142297321521979711530),(953,4316799350066922192914),(956,4169450606599229603919),(957,122408203798455938494070850),(958,3579064711052628934726),(960,2914918868503522131982),(973,139104529899677),(974,3383631),(977,282270278373146871828672757766),(978,4169432588351825379376),(985,1139544312226742451),(987,8486322008206566809616),(995,596757225045801650684908077250),(1012,9335169526511208628397),(1017,8560329705973458714759),(1022,9150404801458388541468),(1046,819735405792378934),(1050,864771402066083904),(1053,102266662387880),(1055,963869287847886934),(1057,1008886590141939808),(1060,20106601897586841678289148997976522786),(1062,5132063720829625326867595944067266),(1064,1135039612819472588),(1066,1139544862251253964),(1068,1135006073687965820),(1070,4169432588351825109009),(1074,1139543211977146575),(1077,1585333595798167632),(1078,93469629595694),(1079,113808983597127),(1080,7600878300365559554063),(1081,113804889874447),(1082,4169450602750334599185),(1083,111611974123661),(1107,31131869213123432016953358),(1117,36572404367796484641603598),(1146,4464404830053416173606),(1157,2398324455051618361358),(1176,11437274089914821189654),(1180,7121285487298574753916),(1183,1441218405574451217),(1194,16912957623),(1196,106115422896285),(1197,963870386419859479),(1198,12322934001327489499206),(1201,1026942225639678146),(1202,113813011112078),(1206,626472622208528135257591349429),(1207,9150620988537844391975),(1208,9150621011627119288416),(1209,9150593972441799458873),(1211,3547457),(1214,3449209),(1215,36574175471422335386845231),(1217,2398328957002448101393),(1218,1292599621294161976),(1220,3383599),(1221,3088671),(1222,3247018815222519611406),(1225,4464634536726706651192),(1226,13872496542763753201752),(1228,109413622153383),(1230,3088695),(1232,3579064710499651502097),(1233,36573843430029008950460454),(1234,8855148803293056737310),(1235,1012721393541574235948121825294),(1236,4464634531777360625712),(1240,139104530301141),(1241,34156139369243293977493518),(1242,1441214007528063023),(1244,1585329197751664657),(1245,8965991420966902775942),(1246,11437526296992653131814),(1247,8486430102296889712670),(1248,1771099123350428139534),(1250,139104596893867),(1251,995401079087431744),(1252,139103590645948),(1253,1771099121151404851214),(1254,2398346971950243561486),(1255,851266649557827642),(1257,3210102802481504575502),(1258,3514721),(1259,2892097),(1260,72846193157825370428661928),(1262,3481935),(1263,255041945181199821217651351566),(1264,3449143),(1265,3579082724898160984081),(1266,1134987379708313724),(1267,8412728729037776216258),(1269,139102114128026),(1270,8412728724089973891266),(1271,107214867251356),(1272,1802435),(1273,3383607),(1274,2914918868504595914774),(1275,4464634531777360658488),(1276,238048629981232),(1277,11843201539279130247199),(1278,2398324453952576495638),(1279,1292563332980850710),(1280,23878351220449002249248790),(1281,16980418780),(1282,3449175),(1283,2810143),(1285,3383639),(1287,10588822942266880737311),(1289,26599578080273431238426646),(1292,1080987069696835665),(1293,1139536064882999490),(1294,9150593984536427307062),(1299,14315123807345938333762),(1301,16980418748),(1302,869297544769192109),(1303,1139516821147631770),(1304,102815008735374),(1307,842269348257251467),(1308,932341340804694166),(1310,68915671633577930871070874),(1312,1508772402132869200),(1313,12618009843414642122777),(1314,2941271),(1316,3247018808625449869326),(1317,10552528449914211328031),(1319,1134992875118403645),(1320,2398328957551734079502),(1321,842269899086766219),(1325,3481969),(1329,10335445067),(1330,8707908161061572706400),(1334,936862535436583047),(1340,31131869222130632009891854),(1341,16624574910307145563291670),(1343,113813212414094),(1344,13872496542762679066649),(1346,626455695217627941818929987648),(1348,1116998267818156087),(1350,136355750281302),(1353,2398346971951317467150),(1354,936862535235526801),(1355,936862532081139847),(1356,4464580488031405129753),(1357,837765749099577482),(1358,9298167940976408625341),(1359,9298167931629888307354),(1360,11806758478171301486648),(1361,123616539322239865447612450),(1364,120960373448863),(1365,8892357580805304344770),(1366,13872496542762075086873),(1367,11843354666614263267366),(1368,16913121358),(1369,1441218405574565936),(1370,111225640025575111036100625),(1373,86749762600709384632279065),(1374,7084261359569871495198),(1375,1116999922856960055),(1376,9335079437474352136386),(1379,34154552728568326877552662),(1380,2398346976349900914710),(1382,139102986346675),(1384,139104060407989),(1386,103915594293390),(1387,96218677321870),(1389,788221204657979531),(1391,175933739245628),(1393,7637740263871517638790),(1394,1085481323139809415),(1396,72846488431799447537066040),(1397,788222854663643278),(1398,120960373604556),(1399,139102985756733),(1403,1597594),(1406,8264825944947636494359),(1407,1085491220020134095),(1408,16912924726),(1409,1139544860908855483),(1410,3579060207452397232153),(1411,792729753027199111),(1413,932336942758183047),(1414,950371132476932238),(1415,133605092835482),(1416,1026944424931295426),(1417,1026935627563204762),(1418,968388282987135177),(1419,14094540954),(1421,7748497288408465375296),(1423,932341891634348177),(1427,932356186829086879),(1428,1085491219147604166),(1429,3579082729848245289008),(1430,133605428011155),(1432,139104597319868),(1433,2398328961401300058134),(1434,6715263390866586460175),(1435,6715398548333900587023),(1436,1585335794821431325),(1437,3247018815222519644182),(1439,6973675491067398676618),(1441,2066283061724846407694),(1442,1441220604597829661),(1443,4169319985712931749905),(1444,103366643826847),(1446,3579064714900986707990),(1447,8412728726838417309849),(1451,1288061931101593622),(1454,1396214294534086678),(1455,1292563883072307222),(1456,2066283061724846440470),(1458,3247018808627060531226),(1463,1139547609687875765),(1464,1288077325875011598),(1465,1139540462862344379),(1467,4169401058206027432006),(1469,13577312603837364265008),(1470,114363102478471),(1472,1585329197751697487),(1474,15906521293),(1476,1288077325875011610),(1477,130307229155533),(1479,13208413754460270772294),(1480,7453178213453494149142),(1481,1116992773347090489),(1483,8929070911221921120426),(1486,76473708765688919074701484),(1487,3579082725451138416654),(1489,115462278439051),(1490,193528878342224),(1491,626456299680519723188659241094),(1492,11437373169657520209951),(1494,4464580488581832212536),(1496,100949475365906288218857546),(1500,102266796220470),(1501,14765211731),(1503,4464548965583463874585),(1505,1139544860908806301),(1510,86749762600709384699387960),(1511,124528694463666546408955960),(1512,103674724075314193145274424),(1514,120959836577951),(1515,1288059732078313497),(1516,131957301805227),(1517,100949106403997718168330257),(1520,103366643761311),(1521,14765604891),(1524,14764630091),(1526,1445717609303179343),(1528,132506990485680),(1532,103375628089503363965288518),(1535,136355885252787),(1536,122105197422654854925770786),(1537,1441220608087564344),(1540,115462278439071),(1541,1139516821147566234),(1542,76473524199153047258488986),(1543,1139544862318100653),(1544,102816485294234),(1545,12618036865563303231567),(1547,111612108570795),(1551,4624946528242012137263275554603152),(1553,86744597003439445391958033),(1554,8486479672687237652682),(1555,139100771664029),(1557,76473708738656327737770163),(1559,123616834470152191827386402),(1560,1012731670370424791560442249250),(1562,1139540462862295197),(1563,120960373383315),(1564,133604220297363),(1566,74960522106096258035064984),(1569,851282596369686674),(1570,120960037904523),(1571,1094477525197996179),(1572,792729753027223687),(1573,87421443268750),(1574,932356186829086859),(1575,8486322025257252274310),(1576,896312544523829383),(1578,1139544860908757149),(1580,936862535235526815),(1581,7084369463005371957271),(1582,1094478076094881962),(1583,3579064711052628934670),(1585,9298086833846011830353),(1588,8597218666330316988586),(1589,7637771781922016583734),(1591,103366643761299),(1594,9335079437474217869466),(1595,1085481323207401670),(1596,1103514961828012178),(1597,596756015529623170903258300585),(1598,9298023808193931911324),(1599,873796744135131270),(1600,8412647653798116016270),(1601,69520097636387947350704262),(1603,58639396293446314056859786),(1604,113812541137055),(1607,1085473625619234989),(1610,12322780866295170981919),(1611,116009148244110),(1612,139101778206877),(1614,963870386017198219),(1615,15680196381248863199246),(1616,76473561182709339269857464),(1617,8486511180284925698087),(1618,76473524235177996792119450),(1619,1135039611141693582),(1620,1040445877024710791),(1623,4169319983513908494353),(1624,927828394320977935),(1625,12322888959833724805134),(1627,31133086873890275574669337),(1628,12617969311018801094687),(1629,3209985700644520189966),(1630,12322934001327489499150),(1631,827016490278240978391219650574),(1632,7600923336362504347663),(1634,11437373169657520111647),(1636,8412584591307564245127),(1637,564559297937638673671957897362),(1638,96768768458791),(1640,7158183480145401471146),(1641,8892141388779454971934),(1643,864790096045736000),(1646,8486466157489234174016),(1647,1094480267869478976),(1649,101716571013289),(1654,842269349196808334),(1656,36574175471427282584936465),(1659,115462546604170),(1661,968370137823658119),(1664,7600878270131204579382),(1665,1139544862250991788),(1666,512565815771121345115649622159),(1667,8486322025807343861928),(1668,788223404620783751),(1670,96768768532615),(1671,9298194954321929101383),(1672,111225640025577860217970735),(1673,1139516821147680944),(1675,8412692695292820635790),(1679,16711401502),(1681,9335174003719671251113),(1682,72846193360509896266252482),(1685,120960373448861),(1687,869297544030929050),(1689,9150404799260976144438),(1690,74959009283906837427200087),(1692,1117015867252736089),(1693,7896134288640320413774),(1694,138548264124550),(1696,1139516820946280621),(1699,8486466158037782855851),(1700,9298276032309361516649),(1701,1085481323139948679),(1702,8265069165717538734161),(1703,936862533691826311),(1705,1117019159009247337),(1708,1116991675178483832),(1709,8412647649397385052299),(1713,139104060448956),(1716,9150548930945954291766),(1718,123615100178952994481725446),(1721,12618036865013211848726),(1723,8855148803289835233310),(1724,10335526995),(1725,16912728094),(1726,7158178970498392998043),(1727,16912613392),(1728,1139513522210095258),(1731,1026919682631098536),(1732,792729753094529159),(1733,8486430115490425069607),(1734,13825949774),(1735,113810125013131),(1736,10588822941716789379103),(1738,1441214007528095791),(1741,1288072927291629590),(1744,2398328957001978265617),(1750,9335137990316284944560),(1755,133605428256915),(1756,932341891634380939),(1757,72846193301955953345183879),(1759,842270998598467723),(1761,68916409579914167814668423),(1763,932356184748441735),(1764,767579348133044891700750114838),(1768,1035951623716331725),(1771,1085473625216540847),(1772,14362820694),(1774,2398346975798534291481),(1777,1139547611231649980),(1781,1085495067438227601),(1784,14757953769650516557876),(1785,122406174417886809864421391),(1787,626471110977408107626031079618),(1788,123709823778905),(1789,1085495068646301872),(1799,11142189240628413808657),(1800,16913465464),(1801,1441218405574606903),(1802,9150512902143969075257),(1803,12885925952),(1807,16913268832),(1808,932341891634348167),(1809,1771099121151404851217),(1811,188030850195478),(1814,26296165934664916056399886),(1815,7158129427602614665262),(1817,1441187618577784849),(1819,3209985700644520189978),(1820,932341341543014539),(1823,62871559003796005113151628),(1825,842268248410013742),(1827,932341341542989959),(1829,9664700432),(1830,3210026235790281293849),(1833,16912678936),(1834,450657932477955240280648253454),(1840,8892357563211104788625),(1845,12886425664),(1848,9150404794861318774800),(1849,96723215973965195295293487),(1850,130305953980587),(1854,120960239394955),(1859,123314123386407213708361757),(1860,1441187618644992029),(1863,36573585126071831024336951),(1866,960671696029296936800586317853),(1869,8966045427874118049870),(1870,235860076011608),(1871,1085481323140030609),(1872,282270278483854357868694290438),(1874,16913399920),(1875,113643491624268673533354039),(1876,1094478076094881946),(1878,1396214294466838550),(1879,93698687838172068329078806),(1886,106113140604956),(1888,16644522104),(1889,12483543070),(1890,1139544862251032757),(1891,1523837),(1892,16107651184),(1893,12483739702),(1894,15033909344),(1895,1080963428250927248),(1896,2064570),(1900,9335137974922652352681),(1901,12483493912),(1902,15436562534),(1903,9150512868060786516039),(1905,8855473044873370263623),(1907,4169432579004432842769),(1908,1288055334031769617),(1910,9298122867041077305433),(1916,76473524235189542268297410),(1919,8892357570357997478059),(1922,97318457401482),(1923,9150454359204419666040),(1926,106114751733806),(1929,8486466127797655748697),(1930,9298167937122211668057),(1931,8855473062466562695215),(1933,133605428469966),(1934,64684246680382504472526987),(1935,69520134529876093897367686),(1938,932332544376094855),(1939,1116998272919207993),(1940,9297807599670978142223),(1942,2066283055127776673814),(1945,11807033199947460124720),(1948,73450656103665879947215002),(1949,73449401720558119835222150),(1952,8855473083357954695207),(1953,2398324453952576544793),(1954,34155069282441684479819793),(1955,594269252609454745176567570470),(1956,31132754692872166214721561),(1959,594266230811594686652995780634),(1961,792729753094307879),(1962,96768432914478),(1964,1292580927314640918),(1965,72846340893923491622494343),(1966,529900603209179365515435851790),(1967,569517102317950776764696772622),(1968,4178567610929197779327296697917471),(1970,75264044855604722401665196),(1972,1288072926217814033),(1974,34155069282443883503075345),(1980,86446092128651537480409114),(1982,114363101986887),(1989,8486466158038588162219),(2001,5132014196880455362742932077797390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576214 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c025863f1d81 0x82400b89028097 0x92c4a0826b1a8e 0x1efc0478aea802f) (w 0x1561fd814d13a6 0x84c02a8dc31205 0x356400b825903ca 0xe246c0838f075a)) (q (w 0xf7c27b854f0a9a 0x208c0938935097a 0x134404588950066 0x3c00986471282) (w 0xb0c63d40578096 0xa72042c3610b92 0x23c109823903c6 0x21448180cf00aa))) (q (q (w 0x24d425e83df09ee 0x250400784c909a2 0x1a4c1d683a91ab2 0x14042408ede80ab) (w 0x55c5028037007e 0x1f8c368833b00a6 0x37745c48f2d0e56 0x1efc0ac817d0aa6)) (q (w 0x5c104811d071e 0x3564088805504d6 0x1a4c1c883ad0752 0x191c3cd894100ae) (w 0x12f402584f70026 0x208c09380231196 0x134404588950066 0x3c28681350992)))) (q (q (q (w 0x14e0be8dbe802f 0x253c3df8c231dd1 0x24d42418aab093e 0x3c30c801680ab) (w 0x1124204872a802f 0x27ac640847f07e6 0x24d46cd890300aa 0xe4456f8b0680ab)) (q (w 0x36041c4872b1ab2 0x154135805319da 0x25dc36b8b71011e 0x132459d874d02b2) (w 0x25240938cb909a2 0x3c41188951196 0x8c01980130116 0x5c25e83df0096))) (q (q (w 0x25dc0ac8aa0802f 0x32e4093874d1676 0x3c31f801680ab 0x24943428478802f) (w 0x286c2b685510812 0x56447789350abe 0x27b424f81d680af 0x272a042c8ef126a)) (q (w 0x9ac3df896f0552 0x11fc04780c1015e 0x11141f98409010a 0x208c49a80570aaa) (w 0x3c1202bc8ef1196 0x1efc042cbf10592 0x24945c089e3129e 0x1a2c343856d070e))))) (q (q (q (q (w 0x240c1f48aed0abe 0x24e00780130c7e 0xeb41c18d091ab1 0x25c34a826b0f7e) (w 0x286c7d18b850146 0x240c1fd809307e6 0x1cac367875300ae 0x5640be817b1712)) (q (w 0x191c3b5879b1282 0x194093862f0c5a 0x24d4411889511de 0x22c00780170c7e) (w 0x8c01984f70026 0x365466f40178096 0x11a405189f5197e 0xf1466b40578c8e))) (q (q (w 0x9ac18e82a30582 0xe441d6884d00ae 0x2b0434a843d08ae 0x191c1f38573170a) (w 0x1b3c38686d313ba 0x210a049c1590336 0x2afc2af856d0256 0xfcc576800b1102)) (q (w 0x2d1c3d540ad8caa 0xc7415183c5118e 0x1c34049805704d6 0x66c36986cf13ba) (w 0x1a541c8843d02b2 0x115c4268573170a 0x15e32383e71582 0x1e9c7d18d0902a5)))) (q (q (q (w 0xa4c4168b4707f6 0x15c0938891111a 0x115c1d68383109a 0x2e145608695087a) (w 0x195405683e70ae6 0x5f40ac864708d2 0x2143d3405782f6 0x287444389a106e2)) (q (w 0x2161f48655111a 0xa8c2de85bf14c9 0x24744b983c70cba 0x1c343a98029117a) (w 0x2e2436886cf12fa 0x1a1c2b68387010a 0xfa4576855f0d16 0x11a4011808b00ae))) (q (q (w 0x18b431785a90c46 0x5f40ac86470026 0x195427b80650ed6 0x15e025800f002e) (w 0x157c2b6812b1029 0x27dc6fc802e810b 0x115c34a884d0722 0x15541f48b85087a)) (q (w 0x202c1a2808515da 0x191c02b8807101e 0x11a401180330116 0x19431685a90c46) (w 0x4c00b865509ee 0x2af4403402f801e 0x109417e80f280af 0x1c3432e865f0786)))))) (q (q (q (q (q (w 0x76c15282ab12fa 0x294465d86d10d9e 0x49c0518d9b1402 0x21f40938142810b) (w 0xf0c4eb80288127 0x35ca056c80b102a 0x221c48e80af824e 0x1c5450589d50052)) (q (w 0xf0c04940cf8e1a 0x157c32a80ad019e 0x24c1c883888127 0x19fc045800f0c8e) (w 0x5c02580230066 0x4c2b6854f097a 0x2232049c02f0a9a 0x13ec056c3fb0c8e))) (q (q (w 0x49c070ca0b019f 0x14540148b910ea6 0x3c049897300ae 0x195401180330116) (w 0x153c2af84bd002e 0xbc2a680130ada 0x168418388488127 0x294404283c304d2)) (q (w 0x280410281db0146 0x49c6cd86cf0e1a 0x3cb4112820e810b 0x647b4814d1846) (w 0x20d43d581590012 0x115c5898ad1118e 0x349402381cb0906 0x1b942bd858f1716)))) (q (q (q (w 0x14543bd87cd117a 0x49c32a850d0a36 0x113445f88b5118a 0x2dc2023c8c107e6) (w 0x1c1c3c580f382d6 0x2cec3a68a0b0dae 0x183445a804709fa 0x11e0938377001e)) (q (w 0x140437283fb041d 0x282c35281eb198a 0x77c07587a313e6 0xe441e18ac90e1a) (w 0x1a405081590712 0xddc6cd8b711712 0x167426e40a1824e 0x83c37186fd0dba))) (q (q (w 0x27241f9844d010a 0xfec113839105fa 0x14041e383c3005a 0x28143868cc51752) (w 0x1b44367897d13c2 0x1444093867f0142 0x1eb2016c0550a32 0x235c4e980970396)) (q (w 0x145401683d30f9e 0x183402380550a36 0x5c02580230026 0x132426884bd07be) (w 0xb6049800f005e 0x72c22b8be31e9d 0x2874699858f1a4a 0x11e44584f70a1a))))) (q (q (q (q (w 0x19540238bd109f5 0x222c43e83f3015a 0xcc009808b005a 0x12f41ef80170046) (w 0x24c007802f0992 0x3c5e880ce805b 0xbc25e80170026 0x8c045887d0126)) (q (w 0xf1c27c86e0808f 0x224415b8f45012e 0x163c69287a70906 0x143450e8d330396) (w 0x13dc045887d008e 0xf7c00b86550046 0x24c007802f0992 0x2152023c02d07da))) (q (q (w 0xbc009800f0c32 0x21601683e90126 0x282067c3fb0265 0x235c280874d0dae) (w 0x21469288bd019e 0xf7c02580230c1a 0x3c01784c9097a 0x49c01683ed0126)) (q (w 0x5c28a850d008e 0x5ac02a88b4805b 0x1b5c383878b16e2 0x32e459d874d1416) (w 0x18340238127005a 0x12c1bb8023001e 0xb601784bd002e 0x13ec023c647137d)))) (q (q (q (w 0x12f42348bcf1416 0x191c40d40859016 0x120c15b87170b7e 0x72c2c7881f0f42) (w 0x14543e188151a4a 0x202c042850d0a36 0xcc009802d1032 0x13241ef80170046)) (q (w 0xb6049800f005e 0x1b5c36080670789 0x120c3bf82b712ee 0x34942c780ff1122) (w 0x13dc2868a1d0cb2 0x20ac445887f08d2 0x19e32a8e71068a 0x19c04b80ad00e1))) (q (q (w 0xd1432a83771ce2 0x181c13f808280cf 0x9ac02982c9105a 0xfec038808f0146) (w 0xf7c2588647111a 0x222c26484d1097a 0x110c070875280e3 0x221c06280711122)) (q (w 0xcc02b80670396 0x12c25e84c90126 0x8c32a8f27001e 0xd14009802f07be) (w 0x28740458017005a 0x13dc1a280670396 0x132425e83df0096 0x3c9c049800f005e))))))) (q (q (q (q (q (q (w 0x5c01680570caa 0x19e04580330046 0x14c54282c9190d 0x110c047826b118e) (w 0x1b5c3a98b711b36 0x2cec3a68a0b02b2 0x72c45e85151972 0x5340224053824e)) (q (w 0x19c43e80530f56 0x13440168f2700ae 0x3c01783df097a 0x8c01980130116) (w 0xb600b86550096 0xbe57f8df70b1d 0x5643e689eb169d 0x19fc65c8b3b00ee))) (q (q (w 0x143409388b71182 0x15542228c1e808b 0x3140178045097a 0x4c007860d0ada) (w 0x5c02583770066 0x22dc460808b10fa 0x116011802d1172 0x197c32d83470271)) (q (w 0x1b3c4be89e10ea6 0x2e245b280190da2 0x188c3f78159106a 0x194695855701a6) (w 0x195427b860d097a 0x21f409388bf116a 0x36dc00b85150116 0x14e00780230096)))) (q (q (q (w 0x20d457289eb1949 0x26e4224808f118e 0x1b5c3a9855916e2 0x2cec3a68a0b02b2) (w 0x3c6db80531972 0x22dc460804b0026 0x22e4045887d024e 0x22f428a87ab005a)) (q (w 0x19e00b8023008a 0x12f4038c76b00c9 0x282c5c48cb902b2 0xa43ae87530dae) (w 0x22f428a80670abe 0x12c27b800f008a 0x22c43e80170caa 0x23c7be40458046))) (q (q (w 0x1b5c5058b7109fe 0x127c28a875d0ea6 0x157c2b789c70052 0x230400b80130cfe) (w 0x22c43e8127116e 0x114011802d1172 0x3c9c286898480cf 0x5640e5802f1712)) (q (w 0x1942ab88bd0c46 0x4c00784bd00a6 0x21f400b865509ee 0x22e445b88c10116) (w 0x19c0228023005a 0x23c536883480a7 0x32945b88449094a 0x56436b89eb0ab2))))) (q (q (q (q (w 0x4c65c8b3b0e9a 0x21f409388b71182 0x19c6db80450116 0x8c01688b90096) (w 0x22f2022c053001e 0x1142868515005e 0x230445b88b900ce 0x5c0118013001e)) (q (w 0x191c4b84045805a 0x127c3da82b70e2e 0x2b941408a6d0906 0x25cc0078b71011e) (w 0x22c50e85150046 0x14e27b80170caa 0x14c367870d1541 0x329426484491086))) (q (q (w 0x1144f585570ab2 0xbc4b9804b1b6e 0x3c00989f10a1a 0x195404585150046) (w 0x16b42004053802e 0x19c077850080cf 0x1bd426e82e500cf 0x1aa4350871d0f0e)) (q (w 0xbf41cc822703da 0x281438683c3078e 0x1b44367801912fa 0x38dc79688430fea) (w 0x5640be816f1712 0x28744b9812700a6 0x22c01789191082 0x13dc009867f0c1a)))) (q (q (q (w 0xb432a83770046 0x146428a850d008a 0x12c6db89f1002e 0x3a6c38b4053801e) (w 0x7bc3d888ff056e 0x163c0e58f1b0906 0x234447b87d31c2a 0x146c28a8a0300a6)) (q (w 0x4c045800f0a1a 0x11401680170caa 0x21c5e68a4a80a7 0xbf44fb4083824e) (w 0x19403486230f46 0x12f45b88ba9004e 0x21c5e689f309fe 0x18342788bcf17a2))) (q (q (w 0xddc27b8013001e 0x49c00b86550096 0x220c70a8082810b 0x5c32a80130116) (w 0x20e0298045005a 0x56432f898b1711 0x12f403285570c46 0x12c27b800f00aa)) (q (w 0x14c02280170caa 0x3a1c4bb8c3080ab 0x4ac3ca83970926 0x24e32f89f71326) (w 0x1aa43ca839913f1 0x124c392854b185e 0xa42c484530ac2 0x265431183608143)))))) (q (q (q (q (q (w 0x16fc050875512fa 0x19fc007860d111a 0x1ff41a6834b09ee 0x1954009804b018a) (w 0x2244444882b10fe 0x191c00b83450116 0x114007808300a6 0x9ac1cc81148143)) (q (w 0x39c406086a91ada 0x10640308ae51d0e 0x132403240ad8032 0x13dc009800f0c5a) (w 0x2df2067c0170caa 0x34e009868f08c2 0x14c44880a10125 0x1fac444882b10fe))) (q (q (w 0x20b40698623018a 0x1144f5815909e2 0x36dc6228013002e 0x1114045800f0096) (w 0x13c44168dbb0106 0x111462289eb02b2 0x11406780170116 0x12c0418db713e2)) (q (w 0x34e0098a03001e 0x2f34180834d0159 0x3a1c6b689a7022a 0xaa4114875d0052) (w 0x1e9c04780c104d6 0x20b400c806115ca 0x27c432a8aab1cfa 0x20ac43f84191406)))) (q (q (q (w 0x188c04940ad9112 0x2b444880a110aa 0x21fc41588890fd6 0x14c02280170116) (w 0x12c062800f1b6e 0x280c06780d307e6 0x24e04189f10026 0xd1404383d70109)) (q (w 0x5c0098093024e 0x152042c053008a 0x1560228017068a 0x11140ac8b4f1ef1) (w 0x21e4f885550aae 0x27ac23d8159084d 0xfd42c88b4f088a 0x21c25e84fb09fa))) (q (q (w 0x27c427b8bd1179a 0x31145be882c810f 0x21c7938b4f088a 0x154443802f13da) (w 0x27c46db80851406 0x22c00780530106 0x12c01180330026 0x11406780170caa)) (q (w 0x15342a8807080a7 0x1954029804b001e 0x3a5202ac01709ee 0x24fc34c82af072e) (w 0x1e9c092811f02ba 0x23c635819f033a 0x20ac43f89651872 0x25dc36b80551112))))) (q (q (q (q (w 0x1fac50d80290eba 0x222c4408883110e 0x5c025808b001e 0x15b42af8045005a) (w 0x15600980530aee 0x235c36b870701e5 0x32e459d8b910e9a 0x19425e854f0a9a)) (q (w 0x3c306865f0c46 0x1954025837709ee 0x49c00980530ada 0x5c0228055068a) (w 0x1a40138ea080e3 0x2e245d48e2709fe 0x1c1c50583c316e2 0x1e543c589770dae))) (q (q (w 0x13dc007860d00e2 0xd14093804b06ee 0x1c600b804500aa 0xe5c03480250f45) (w 0x2dc45c48cc51752 0x25dc36b87070786 0x1943458388804b 0x23c0ac89650a9a)) (q (w 0x13dc0078b711712 0x286c02a86550096 0x1c428a88d91236 0x14c009856d002e) (w 0xb9400080668107 0x1c743c386f509ba 0xe640f686a90d42 0xf0c1e3822705fa)))) (q (q (q (w 0x27843868cc51752 0xd1409386d10d9e 0x943a687950106 0x246446b88410fea) (w 0x183403885150a32 0x12c1bb867f001e 0x14c2bb856d005a 0x11402a83450026)) (q (w 0x943ae4001802e 0x233c47b87f10052 0x15dc02a83450002 0x114029855f0ada) (w 0xddc009800f0c1a 0x601680170096 0xbfc2d68aaf0785 0x2fe4314802b072e))) (q (q (w 0x1b7c39f8785097a 0x289c38f856700ca 0x114c26f84210c46 0xa42c486630cbe) (w 0x18343a6875d0f2a 0x13dc009867f001e 0x202c403802d0caa 0x402b8817101a)) (q (w 0x145404580330046 0x38cc24c4025802e 0x1b7461786a90e7a 0x1162b084531d0e) (w 0x10642498363103d 0xa42c48483008a 0x200440788190caa 0x11628a8817101a)))))))) (q (q (q (q (q (q (q (w 0x4842d687731379 0x12f420e84fd0056 0x1aa4032872d0b56 0x198c32f82310c46) (w 0x1d4c3aa8a0b12fa 0x4c0078397008a 0x1954025837709ee 0x205c4008807019e)) (q (w 0x9a43838515005a 0x944bb83c3078e 0x5c00080571016 0x5e04580330046) (w 0x744216870b1a2d 0x20646e88b4f07e6 0xbc6db8647101e 0x1f9c00b88150ada))) (q (q (w 0x20644078811018a 0x3c01680cf0002 0x8c01984f70026 0x22c08c80018096) (w 0xec42954013801e 0xe945158358802f 0x9679488248047 0xae40a85391045)) (q (w 0x18a016cacd028d 0x366a019c1570392 0xaec135404593fe 0x14e02b88228097) (w 0x253a02ac6bf10f5 0x15e44888c7068a 0x3532031c34919e1 0x180a033c46f197a)))) (q (q (q (w 0x3152038c6070486 0xb0c4ec40838c5e 0x21e1a28ac8810b 0x2f3a049cd050541) (w 0x2864de834513e6 0x2b60bb81731069 0x33e0918c4b1069 0x30c23e8d4f1619)) (q (w 0x153461a81d881a7 0x233459380d90b26 0x19d401f8d0d1536 0x34c4628a391616) (w 0x3860618c97106a 0x3ae2a98dc71535 0x325c41a80e102f2 0x19d458d40e18186))) (q (q (w 0x36455489e703b2 0x353c68688c51536 0x22dc51c80cf1616 0x39aa06cc0c31182) (w 0x4a06cc0d902f2 0x2b441a8a3901f2 0x19d446640d981b2 0x27b425384e910aa)) (q (w 0x29fc2a688c501c2 0x28e4067803f164e 0x20d406988c1116e 0x33e06c80c3192e) (w 0x2b40bb80eb01b1 0x33a056c0c302f2 0x230445b80ad1ab6 0x3b8c47f40ad8186))))) (q (q (q (q (w 0x2234093881a819f 0x366109826a81a7 0x1f1a070cbb9112d 0x1f6a075c4ed12c6) (w 0x304c27e888d0236 0x231c24488b881df 0x3e624488ac81e7 0x3fe47f89df1279)) (q (w 0x13ec65c8d0101a5 0x34e27d89bf09fa 0x122447d85f71205 0x16fc33541158bf2) (w 0x4766b4855a8233 0x48604c82ad13bd 0x23144478ab31291 0x4e617080128267))) (q (q (w 0x4a09dc51b0b19 0xbac0094143870a 0x38dc40a4145801e 0x327c369414d910e) (w 0x54e7b4848b012e 0x3aa20abc42309c1 0xe7c62e415d873e 0xaa404a822882d3)) (q (w 0x5b6782827482d7 0x207a016ca030059 0x24aa0b8c7bb012a 0xdc54b41738cea) (w 0x7e40fe883a806f 0x26c4555807082eb 0xaac3d2407183f2 0x60e4ea802882ff)))) (q (q (q (w 0x61600280bb1e3d 0x62622f84630c15 0x300a0c5cd0d04d5 0x4ac2c2875d12ee) (w 0x6465f689b4831b 0x68e1798c430e41 0x221c3eb8a991249 0x75605d872a838f)) (q (w 0x77e1a482e1089d 0x45c5eb834916bd 0xeb42f5869483c7 0xfec28a84fe83d3) (w 0x10f42af8b9e83d7 0x15520f6c55d0aae 0x1b3c21e8753174a 0x7b40ac819d0e6e))) (q (q (w 0x7be1a4832a83db 0x11fa0f9c51b0b99 0x7de304829f0b6e 0x1d4c27f886f0b11) (w 0x80636886cf140a 0x3961f485e901c9 0x3a106c56d0ab1 0x2784756420f8c92)) (q (w 0x1dd43a9826e8423 0x2f44dd8a2e842b 0x50c6684217834a 0x186c6814143874a) (w 0xfec7af4219874a 0x34cc10c85c51492 0x39545158f65089e 0xcec324801d05c2)))))) (q (q (q (q (q (w 0x86635a83a5079e 0x1c143a5804709fd 0x208c403851b0652 0xec7ae8e550432) (w 0x3ce417089bb1c42 0x23c14a8143145e 0x7466882590676 0xf3c51583a11eca)) (q (w 0x192435a895b074a 0x8c31781288077 0x28ac51e823b070a 0x85c01d4047874a) (w 0x334412c8047053e 0xee1d283cf0742 0x50e3df80971205 0x19fc1d089390075))) (q (q (w 0x198201dc3a5079e 0x3cb436885ad12fa 0x188c407819916ca 0x4a404781a511be) (w 0x11c1c2829f0c8e 0x4469a88ef0676 0x46c00a863f0016 0xf3c33f89390fa2)) (q (w 0xec440801d074a 0x51a0ccc1590d6a 0x6961c38ce302d2 0xb842278c09101d) (w 0x66414f8a2f011e 0x24e43e881a5008e 0xf3c19d8a2b0cfe 0x1ad444083dd074a)))) (q (q (q (w 0x203a023c03b07be 0x6cc0ac82e11c6e 0x94c1ba8f39070e 0x1ad4440833b03ea) (w 0xf3c01d863f008e 0xe9451586b5003a 0x8c3178d028077 0xec16382bf0572)) (q (w 0xe94681403b874a 0xee01d800e808f 0x2714138862b1879 0x30f20ccc3a50d6a) (w 0x1ad45b98de305b2 0x15b40d2c1f5074a 0x73e007803b039e 0x73c0638375191d))) (q (q (w 0x208a0e7c6b5039a 0x53409588951c6e 0x86659b819c842f 0x26943ca8e370dae) (w 0x157c4c9865f03d2 0x4e40a682170a2a 0x6cc0e7803b003a 0x1ad41b5833b0392)) (q (w 0x205404a8cba842f 0x157c09588870f6a 0x28bc13b82e116e6 0x7410b81591816) (w 0x6cc01d826b039e 0x85e35a833b0392 0x207a10cce370431 0x8646bb87a110ea))))) (q (q (q (q (w 0xa428a875d0dae 0xb846978159029a 0x4a44e285e50abe 0x188c18f8b03181e) (w 0x3c1d2801d042e 0xec35a826b039e 0x85e19d81c90366 0x1b444f080911989)) (q (w 0x1efc0938095033e 0xdac10b88951046 0x9ac007801d0676 0x7240d9803b0d6a) (w 0x344c13d87b28123 0x3c1d28091145a 0x63c5f081d28123 0x344c1d982cb034a))) (q (q (w 0x66469781cf0076 0x63e1d2800f0122 0x2440c7863f06e5 0x1ad40fd81f5001e) (w 0x15b42bb81d28123 0x2440118d2305a2 0xe940488d030c66 0x31c023418f818e)) (q (w 0x31e4006825c808f 0x18cc5cb8b490333 0xe9435a818f008e 0x11e31f80910076) (w 0x2441d2803b06d1 0x248409088f6831f 0x21a448e88870f6a 0x6640c741219432)))) (q (q (q (w 0x11c5818b6f172e 0xec1d286b50c7e 0x16440d40478122 0x1f0c403881f1046) (w 0x6663118312831f 0xda42b6861b1605 0x11c04883a50ca6 0x3aba0d2c6b50076)) (q (w 0x1b2c368824b13c2 0xf20e7c209033e 0x23ec48187d31b16 0x4a201ec8ff1106) (w 0x194c10bc62f05d6 0x24842df81c68433 0x71e4928ca3123a 0x5646058c170ab9))) (q (q (w 0x16143ae86d70336 0x2dcc5c285ee8437 0x340c2cb821b0abe 0x71c0488d39074a) (w 0x9ac0c7895b034a 0x1ad400e80470076 0x86e30d8652831f 0x2441d2818f06d1)) (q (w 0x112412e418f8076 0xe940bc8be11722 0x9ac0e38d390122 0x7402381a50076) (w 0x97210ec18f0d6a 0x224210fcbe11b1e 0x1f6a112c7df0236 0x89e3f1879f156a))))))) (q (q (q (q (q (q (w 0x22544468ab50f4d 0x87a115c2270236 0x2441d2821d0226 0x89210ec18f0076) (w 0x66408a422b8456 0x22344a08f17155a 0x2d3406783fb044e 0x1d5452d897d0456)) (q (w 0xf450c85890eae 0x71c0c781b7043a 0x34e435a801d04d6 0xf601d81a5008e) (w 0x2f6c067c21f0fa5 0xe942c487530f3a 0x6dc3cf81130122 0x34e413587db12b6))) (q (q (w 0x1ad400e81a5008e 0x122c06741158076 0xec048879f022a 0x256c0db83a50226) (w 0x87c44140cf8d6a 0xe94048848b022b 0x4520c7c03b0d6a 0x16243a9879d17b6)) (q (w 0x46c44687a7031e 0x9ac04883a5019e 0x740d280471a72 0x256c0db81130076) (w 0x2bf444340cf8d6a 0x69435a801d019e 0x1dbc0658a78819f 0xda448f82e1049e)))) (q (q (q (w 0x1fd43da81070092 0xec1d281ad036e 0x235c48c891d0122 0x221c1a48151029e) (w 0x1dba024c9250d6a 0x1a7412586b7009a 0x56403480951816 0x12440a8f2d039e)) (q (w 0x13f4071841f0042 0x1d2c0a7815109fe 0x1c0c38286ef0d8e 0x221c3eb83490656) (w 0x328c48e884111ae 0x34e413583a5124a 0x1ad400e81a5008e 0x8a010c0cf0076))) (q (q (w 0x37ac1e7824501ea 0x8a024c3a505ae 0xcec68982d30432 0x160a026c0910d6a) (w 0x186c2418b030abe 0xf3c12283690c12 0x194c10b802305a6 0x24401d83a50d6a)) (q (w 0xcac38289d50197 0xf41358209009a 0xec0d280471a72 0x4a2026c021019e) (w 0xca454082e10c46 0x1d54329870712fa 0xd2435a80cb0eba 0x34e401e804d1282))))) (q (q (q (q (w 0x8406781a5008e 0x8c19d8ed8809b 0x194c38382170656 0x33c04880cb0eba) (w 0x1343ed82090042 0x11c69c803d04d6 0x13601d86b5034a 0x244024873103a5)) (q (w 0xf601d81a5007a 0x201c01e8cb71105 0xec00e8d3904d6 0x22343e48047034a) (w 0x2d3201ec6b5009a 0x2f82024c3fb0916 0x1e9c02488831a8e 0x134446803d036e))) (q (q (w 0x69469c80cf0042 0x24401d83a5003a 0x340a010c6b5008e 0xf61b48b9d0622) (w 0x82023c2010335 0x85c0074021825a 0x1d6c68982390046 0x25b2026c0210122)) (q (w 0x32e2dd83db0fe6 0x52421880eb0065 0x17fc2dd83db0196 0xe14566830f00da) (w 0x8c10b865306d2 0x28ac35a80c705a6 0x1d6c02681b31a26 0x8401d83a50122)))) (q (q (q (w 0xda410d8d028067 0x3c12026c03d0c8e 0x3b3c02680d500f6 0x1d6c0e48d130d6a) (w 0x8401d83a50122 0x8bc2cc40338066 0x262410a40338066 0x1edc53d404d8d66)) (q (w 0x1ee096881a80db 0x205410a89890ede 0x1ad440387a1103e 0xf2065cc0b0496) (w 0x49c03686470c82 0xe9435a804d0f4e 0xb84605824b04d6 0x5c4716403d945e))) (q (q (w 0x9ac35a803d1122 0x1ed201ecc0b0496 0x32c01e88870e12 0x92c151826b0d6a) (w 0x85c12d403d9816 0xcc605803d1dfe 0x344c0e681c90366 0xec04880210eb6)) (q (w 0x1ad400e83a51456 0x14543ae89b88043 0x2545b886d71d9a 0x3b2409a8ec100be) (w 0xbcc07e86fa8067 0xee009856d159a 0x814662822d0515 0x1b4c37786d113c2)))))) (q (q (q (q (q (w 0x1eec04c80fe807b 0x229a026c4691122 0x2544a88943055a 0x23c23f8cb080db) (w 0x32e2b685568123 0x201a067c4a708f9 0x18bc76240d58376 0x13602688fe81c7)) (q (w 0x612075c2330ebd 0x84400940f58116 0x208c0938b890da2 0x22c44a815902f2) (w 0x3fe10789150406 0x3ac07a872b1c8e 0x66c0bc882281d7 0x67c41140f582b2))) (q (q (w 0xe3a08ac08f0186 0xc3438686cf01ea 0x2b541518d59078a 0x3c1c4658391053a) (w 0x27841518dc881eb 0x208c368817b139a 0x30c06081150e56 0x225407a808f0176)) (q (w 0x22c78388cb0722 0x3fe07f80f58716 0x3fc72381d50541 0x3a07ac0f502f6) (w 0x1cac0bd80ff988e 0x45656b8e390182 0x193448a812701e9 0x28e413c88231a0e)))) (q (q (q (w 0xbb463f8d59112a 0x5ec637838f1822 0x4544778007001a 0x36e406081f081eb) (w 0xe2c6ac827915aa 0x3d408a88ef1822 0x2452075c0f501d6 0x253c7b68127161e)) (q (w 0x332c04287bf1196 0xa8414c80a700f2 0x311c075890311de 0x208c1c58391071e) (w 0x225449a8c110202 0x27fc7b440a78c7a 0x3d40938a8c81eb 0x208c1c782e11206))) (q (q (w 0x225449a8c110202 0x8e452987bf0406 0x29c31e80050446 0x362478340a781d6) (w 0xeb470840f59992 0x304414c82131ab2 0x2dc454641158716 0x1c3468486cf0286)) (q (w 0xa8c13c83c51ab2 0x208c1c880eb022a 0x18f4608838b112a 0x304449a80f51196) (w 0x2f456a40f58716 0x2f424a8d58817b 0xe2c05389bb01ea 0x3c477838f1822))))) (q (q (q (q (w 0x2f66c88b70814f 0x4c07ac9bb001d 0x2332003c00d000e 0x19d449d41159c2e) (w 0x2ac41fd8d0f0253 0x5266a989448287 0x3a0b8c4cd001d 0x1884007418f85d6)) (q (w 0x696264800e8333 0x3a0e7c4d1001d 0x187400741d38c3e 0x7c630d800e83ab) (w 0x3a102c2f1001d 0x3440074211961e 0x84e4d8800e81a3 0x3a10acc0d001d))) (q (q (w 0x2cb400742178b02 0x86e652800e8433 0x3a10ecdb7001d 0x3cec007421f9e72) (w 0x196032800e8447 0x3a017c02f001d 0x4bc00742278c1a 0x5e00b800e825f)) (q (w 0x3a041c083001d 0x574007407180e2 0x5a60b4800e82bb 0x3a115cef9001d) (w 0x39c43d5400f81c6 0x8b60bc8cfa81c7 0x1a117c17119ed 0x2b8c1174231802a)))) (q (q (q (w 0x8b60bc822d0462 0x50451b80b70b61 0x68205bc179045a 0x4d444a414193fe) (w 0x294055882c8343 0x228c02a812a8157 0x2ffc000422d9162 0x8be2f582790d22)) (q (w 0x2fc2118c2a913bd 0x84c190801d045e 0x83c0fe8a1b0bd6 0x6641d68c42845f) (w 0x541ef83e1181e 0x238c33e889c8333 0x8455f812a8467 0x740cc86230466))) (q (q (w 0x8bc47788d9041e 0x666190855f0ada 0x1a5413c812d0fd1 0x66609a85eb0332) (w 0x8be0fa82531a0d 0x280a119cd3b11ed 0x5cc42c42358ada 0x7fc0fe81f902e7)) (q (w 0x7fc0ba4235846a 0x20fc747888a82eb 0x4d4107808b126a 0x1a44501855f0722) (w 0x8d448d85a70b52 0x7e40ba802319ae 0x7e40b981fd03fe 0x1ee2011c1ff03fa))))))))) (q (q (q (q (q (q (q (q (w 0x1f020b9c81d1dd2 0x3c544ab406d80da 0x7e60e9801282eb 0x24ec10482ad1c45) (w 0x225a0fec88f0f72 0x3a940fe867500da 0x8c555803680db 0x3b4456682f2806f)) (q (w 0x51476841fd8026 0x8d601183f283ff 0x27b211bc0231435 0x8c5a7423b8046) (w 0x260118008847b 0x320211fc0230ae1 0x8c0a342418046 0x86e011821a828f))) (q (q (w 0x31d2121c0231581 0x8c69242458046 0x92601189e6848f 0x361a128c0231555) (w 0x8c42642558046 0x96e01184b684af 0x87a086c0230219 0x8c730421f8046)) (q (w 0x9960118b1084c7 0x3c2133c0230961 0x8c08040f18046 0xbe011802e8203) (w 0x8aa042c0230109 0x8c31a422b8046 0x7be08d81ee8047 0x542134c9731751)))) (q (q (q (w 0x55e229814f02ae 0x9b646981271c4d 0x9be3e781b511ad 0x120c2de806b0f59) (w 0x11cc23685af012e 0x389c3a489dd0eca 0xf641ea83d3024e 0x1ae09688dd11a6)) (q (w 0x1f3c1a181b71169 0x26440687ad0362 0x1ce41ea8473192a 0x218410485b50ece) (w 0x4b446e83d307b2 0x9ce0e98cf684e3 0x1ac40682e302f2 0x4c0a28085041e))) (q (q (w 0x22035c46901ce 0x2140cc80c1160e 0x4c0a288f101ea 0x61447083d10cea) (w 0x4b403588cf0642 0xd1445a400981ce 0x182409a82d311da 0x17a412882350ba6)) (q (w 0x9c44678071042e 0xb840cc8327028e 0x19d4009814511e2 0x8242da87690e0e) (w 0x166c0048861011a 0xf4c09688dd11c2 0x155a004c3d907a2 0x82035c56d03a6))))) (q (q (q (q (w 0x9bc4064071841e 0x13ec13681f30a2a 0x291446983d707a6 0xf4c09a88ed171e) (w 0x237400488e507b2 0x21fa004c12d041e 0x22f2004c0090116 0x43a046c9270042)) (q (w 0x2482073c1930382 0x43e2af856d0052 0x7ba0c9c99d0cbd 0x2412741c18412) (w 0xe0048002849f 0x159a136c0090d49 0x241f2426f8012 0x9d60048a2684e3))) (q (q (w 0x82a13bc0090e49 0x246b6420b8012 0x9ee0048df284f3 0x1e8a0b1c00902c5) (w 0x24114427d8012 0x9fe00483048453 0x5aa074c00901d1 0x240ab416b8012)) (q (w 0x10401c847a8013 0x10623480668073 0x16a033c517196d 0x320c120405b880e) (w 0x44002840f030a 0x55e05d808b0892 0x442dc8adb0481 0x2ec0ab869b189a)))) (q (q (q (w 0x2e2205dc449000a 0x9020abc1271eb2 0x15620c2c0110892 0x92402d42418892) (w 0x16e05d801104ca 0x1b603681271601 0xa066bd801d04d6 0x2ec04584491652)) (q (w 0x90402d856d0152 0xa02142c1850172 0x2e402d856d0152 0x90404580bb030a) (w 0x994142842f10a2 0x15b42b580110492 0x9941248b150482 0x16e22480110482))) (q (q (w 0x31da108c4490421 0x8dc01989d307ea 0x447688ecb1d86 0x2a404780bb04d6) (w 0x7402d81850172 0x12f42ac808b0422 0x75a019c4490aba 0x2e405485770042)) (q (w 0x1564108805b030a 0x2c02019c0330892 0x1b412d83f513a6 0x614054808f0022) (w 0x139c25e8211003a 0x11242ae80330ab2 0x4b405d826b0116 0x61405c80331af6)))))) (q (q (q (q (q (w 0xcc10785b28067 0x5dc0be8ec280b7 0x1454766406d8066 0x4d4760822b16ca) (w 0x5640088ed11d96 0x103c00e847d02fa 0x16c24083f50116 0x1b401980750892)) (q (w 0x16e07480488067 0x317a036c3490011 0x3bb402440758132 0x245c3f2811b122e) (w 0x2e604c82308153 0x162405dc13502e9 0x5de2bf879d0ea6 0x11944f2859f0101))) (q (q (w 0x5e45ea8123153e 0x2ea040cc4b11e6 0x22cc33d805b0afe 0x215c236843d0102) (w 0x9ac0d483fb0afe 0x2a40d988cd0172 0x122c0bb89170916 0x23c0bb8cb280b7)) (q (w 0x16e48b848b00b6 0x16c412812702a5 0x19140ba405b922e 0x2063ce87530b12) (w 0x3242bf80251966 0x16c44b89170916 0x2062bf80808153 0x122c040851f1965)))) (q (q (q (w 0x2a402d8897122e 0x16c44b811312aa 0x16c05d804880b7 0x1612024c57f122e) (w 0x282c4ea84fd1af2 0x58a02dc70d0e2a 0x1a40a880df0036 0x4c1c28af68037)) (q (w 0xf7c60485c28103 0x27ba054c1e507ba 0x79405489f10aee 0x79404081e50cee) (w 0x2a6164826a8103 0x7f205cc5651d79 0x13f425e8013186e 0x2d5c3688a050abe))) (q (q (w 0x8445581bf0fee 0x243c09380b91296 0x207435a888f041e 0x4d44a440b98366) (w 0x243c05c80bb8a2a 0x26544a240b9841e 0x4d423f894904a2 0xfd447183fb11fa)) (q (w 0x324096893a8193 0x1354047875512fa 0xc3a084c509b2 0x2dc4013884700d2) (w 0x2e24076822709fe 0x282c27e875d0dae 0x49c05c85850ea6 0x6cc40e86b5111e))))) (q (q (q (q (w 0x243c05d820f121e 0x15fc09e4003841e 0xc3ee85231292 0x1c1c5ae8064804f) (w 0x1614095875d0c46 0x524163860880cb 0x176433184830b7a 0x1c144f989d50f16)) (q (w 0x83c487811b0652 0x4d44a48349004e 0x1ad444780030fba 0x9e096801305c2) (w 0x45c1a4813916c1 0x2ee0e181728173 0x16242c2801f0011 0x27843a981510656))) (q (q (w 0xd2436886cf0d8a 0x2e40b080bb0a46 0x9c1358929108e 0x45c3fb81351292) (w 0x1f7435a888f103a 0x37c0b140098006 0x1a404f86c70daa 0x78c194844f0e0a)) (q (w 0x24455895905c2 0x9ac423881d022e 0x1ad44478349004e 0x1f7409a89490a46) (w 0x1fdc0d687f70006 0x7fc2bb80168013 0x46c107890e802f 0xc3ee86b5111e)))) (q (q (q (w 0x114c1388df0804f 0x198c08481070852 0x16242c28b39155a 0x27543c5814f02a2) (w 0xca438289f30d8e 0xd24009822705c2 0x2401380b98a46 0xc3ee81351292)) (q (w 0xe49486b5111e 0x9aa004c3a104d5 0x3a45a6402784a6 0x2efc341812a8177) (w 0x1b2064c34f0d02 0x5441958585003e 0x58436487070ea6 0x2d94582874d1416))) (q (q (w 0x61c2c2401f9486 0x1b243a9814f0036 0x7c3a68a0b0dae 0xd245218b651492) (w 0x394c0108eda8037 0x1b54386827e803f 0x1cfc13a406d8d8e 0xaf411740e997f2)) (q (w 0x41e1368c0081db 0x4260ee81db0519 0x276032809d0ea5 0x45e09389ff1711) (w 0x4ae5c080291205 0x363476e815300bd 0x4f65078b7080bf 0x53e093820f1bb1))))))) (q (q (q (q (q (q (w 0x228a0a8c1f30f99 0x157c0a9c8b10052 0x1b3c25e87530982 0x5860ca819f131a) (w 0x5ce0ed82871095 0x49c28a809d0051 0x5de7a9826a813b 0x11fa024c0490f81)) (q (w 0x65c1da418584a2 0x21520c3c5150912 0x6560ea868f08b6 0x157c34981d50aad) (w 0x384c009809d0722 0x65e093851500b6 0x22c40cb803b1145 0x22c02a887b1bb2))) (q (q (w 0x65e0ac88b3041e 0x1fac0a7c14f1591 0x8640fe41a98ffa 0xd140a741bf8aee) (w 0x6a40df895701c2 0x57c1be837b0116 0x125c77340e1832e 0xe440ea8692829f)) (q (w 0x1de42ed8b7682bf 0x7ac221893c832f 0x38dc6ec41a98a2a 0x3b2c10782e1068a) (w 0x3840458ec10026 0x329c2eb80ce81c3 0x3b1c07040cf894e 0x42411440e19cd6)))) (q (q (q (w 0x3e444f41098d62 0x2a4c57789b281f3 0x17ac14941bf8556 0x76e01d8ed08387) (w 0xbca0f2c67d0005 0x58c009801701ba 0x2dc45c48069013e 0x5e0c0882f0d6a)) (q (w 0x106c2298ec704dd 0x13fc0a9886b09ae 0x1b3c50287531972 0x49c0c080170da2) (w 0x22c4452857f1bb2 0x157c61b8012802f 0x32e40a98161097a 0x8045028753011e))) (q (q (w 0x15fc09386d10d9e 0x5860f28ecc81bb 0x313a001c003123d 0x7da0b1c48118a2) (w 0x9f205ac4ab016a 0x27c196832b05f6 0xf2a034c0690412 0x3504650808f04be)) (q (w 0x37419d8bff033e 0x33dc1f5855f013a 0x91458b81e10aae 0x340e780fd024e) (w 0x83c1798dd906ae 0x22747688013001e 0x22c445186b510f6 0x67a006c161026a))))) (q (q (q (q (w 0x1b5c383819b00d2 0x157c3ae8152813b 0x3f40938557013a 0x83c1798dd9039e) (w 0x3b441138013001e 0x4b4454800d04d6 0x4d435a816110f6 0x3f423a8b90801b)) (q (w 0x31a414e82f30c12 0x3e35a82c71bae 0x13fc4358873033d 0x5c3a6875d01ba) (w 0x3e2c007826b013a 0x4c45888a31152 0xd5c0068ed10332 0x83c6ec8127026a))) (q (q (w 0x58443d812d044e 0x23c666400f8d6a 0x2740cf832d04d6 0xb5c3a686d70e0e) (w 0x3c44f805f03d6 0x4d445888a31152 0x49c00982e1001a 0x4b4113820f1bb2)) (q (w 0x3635a816110f6 0x34007c6b503b5 0x5e24185d8801b 0x17e3a687070381) (w 0x1ea445880631151 0x3476140638f96 0x6cc0b08062813f 0x4b4764809f036e)))) (q (q (q (w 0x2e2031cecd026a 0x46c6ec40dd8236 0x2c476d80b9041e 0x18c06380891d82) (w 0x3b4404f81ad0366 0x3e00780639d9a 0x88204fc4bd01dd 0x30413540c78506)) (q (w 0x3be14c826a8183 0x9aa07ec2c304d5 0xa0c12e4181858e 0x67e12c826a8337) (w 0x9aa061c0c304d5 0xae413541b78582 0x7de56b826a83cb 0x9aa0fecc8904d5))) (q (q (w 0x334c13541ff99a2 0x84651c826a8403 0x9aa110cc5904d5 0xa0c5d342299afa) (w 0x87e10f826a845f 0x9aa111c2830445 0xa0c6a3423198d2 0x3c6078826a846f)) (q (w 0x9aa080c10104d5 0xa0c03e4241963e 0x48e091826a80fb 0x9aa066c0cd04d5) (w 0x2b4135415582aa 0x24e049826a815b 0x9aa042c08504d5 0xa0c0b642499892)))))) (q (q (q (q (q (w 0x486141812082db 0x9aa053c0a704d5 0x167c13540eb81d6 0x966627826a84a7) (w 0x9aa076c0ed04d5 0x2d413540b7816e 0x96e54a826a816b 0x21ea0b1c16304d5)) (q (w 0x18e35a806302c2 0x34031800f01a9 0x3ec3c9400d8d6a 0xd5a007c5bf0cc6) (w 0x15444c897f041e 0x18e458800d0642 0x1c3426f8a0b01d1 0xd147098e8f13ee))) (q (q (w 0x3a666e815081ab 0x2ca054c0a90169 0x90407c40b38956 0x26f443582a30406) (w 0x25dc38389d5078e 0x1ea475387950f26 0x16fc107814f003a 0x3b0445688991dba)) (q (w 0xc8402a801305c2 0x228c096800d026a 0xee190803a816b 0x22a205aced1016a) (w 0x22b405a8063025a 0x18e768803b026a 0x2eb41c981ab0161 0x83c0a7804f0f72)))) (q (q (q (w 0x19f476183450292 0x39ac7608ecd1d92 0x18e00680e100c6 0x68c17981fb10ed) (w 0x59c64c82190356 0x4b403140b58aee 0x347354063826a 0x3b4401d806281f3)) (q (w 0x340708ec28077 0xb42a8812280c7 0x7dc0ec825902c6 0x3406180a91f16) (w 0xb601d81990642 0xf1c2d58aa30cc5 0xc1c4bb8a0b12fa 0x1d743a987550732))) (q (q (w 0x157c0a98e8f045a 0xb444f810307f6 0x7c40e980b50fda 0x228c45483570026) (w 0x20bc45288b100aa 0x7409680f9001a 0xc8401d8063041e 0x6142c98212801b)) (q (w 0x7dc43689990442 0x30c0fe8f8b1eaa 0x83c09681990642 0x2d4009402d8076) (w 0x35201dc0630642 0x2ec1c98485090e 0x3634058884707f6 0x19f40448edd009e))))) (q (q (q (q (w 0x3b04190801d1d9a 0x4b407c800d0076 0x984031802d041e 0x60a006c32103b6) (w 0x26f405087050abe 0x83c104801d009e 0x3407c83211dba 0x4b400982e11d9a)) (q (w 0x3619081db1d82 0xb612682a50edd 0x3b2c76881350019 0x1244a1400d8116) (w 0x1261bb800c8077 0x30aa027c0710019 0x3142bb81e11cea 0x340b783af0a7a))) (q (q (w 0x18e0c7800c80ab 0x32038c0f50019 0x5ec006408982fa 0x2c60b7800c8153) (w 0x3205ac1790019 0xe0400640bb870a 0x3861c3800c81ab 0x3207ac38b0019)) (q (w 0xe3c00640f9875e 0x9e013800c81f7 0x320a4c19f0019 0xdfc006414f840a) (w 0x54e02489ce82a3 0x320b0c2150019 0x3fc0064163842e 0x59e5d1800c81ff)))) (q (q (q (w 0x320b7cbe10019 0x390c006417983fe 0x5f6695800c82f7 0x320c1cc270019) (w 0x87400641858452 0x67e024839c831f 0x32025c04b0019 0x87c00641a3845e)) (q (w 0x7c6111800c83b7 0x320fdcaa90019 0x2f5400641018202 0x5960b2800c83fb) (w 0x3203ec07d0019 0x1240a540098012 0x7fe604800c8297 0x1da062c0c50019))) (q (q (w 0x4bc00640778092 0x5160a2800c825f 0x32102cbc30019 0x5a4006415d82ba) (w 0x7a60f4800c82d3 0x32010c0210019 0x29c0064007800e 0x84e608800c814f)) (q (w 0x32075c0eb0019 0x3b4006421584a6 0x2de05b800c81db 0x32046c08d0019) (w 0x124034400d9462 0x126024809c80d3 0x5ec04ec1f701e1 0x2f640ea869683ef)))))))) (q (q (q (q (q (w 0x3142bb89eb03c2 0x75a062c0b101f2 0x20412a8155036e 0x13c0628007028a) (w 0x4ba062c149004e 0x73e10a8071039e 0x57412a8f0d02aa 0x23320aec149004e)) (q (w 0x19410ac675068a 0x155c02d855f0266 0x740e981270a2a 0x5540ae82a3041e) (w 0x384404082550176 0x2c0470f8d7b0026 0x166c0628007028a 0x75a032c149004e))) (q (q (w 0x4d403240818162 0x3160db824880cb 0x54467b81d51a05 0x19401380130176) (w 0x61c5b241338292 0x35ec70881430a2a 0x2c047528e1f1562 0x194107801d0266)) (q (w 0x12c0eb4065826a 0x4c03880c1013a 0x1940c1804f028a 0x2404041338066) (w 0x30404e817b0096 0x4cc00381451a7a 0x55a004c0650066 0x25041fd8bb117d2)))) (q (q (q (w 0x1d4c09581a90abe 0x15c18c8a0513ba 0x38dc36886d30d9e 0x65a025c1271712) (w 0x223c50e85bf07f6 0x224444a888d1106 0x14540074057803a 0x204440d882300a6)) (q (w 0x33743be400f903e 0x21c21e88b901e6 0x3d428a83911722 0x12c0938159014e) (w 0x4c1708057001e 0x56407a400f803a 0x49c043814d0722 0x205449288bd12e6))) (q (q (w 0x4c170800f110e 0x23c0bb400f803a 0x8409a800e8097 0x3e0048065041e) (w 0x49c5b8804b0659 0x54a025c7070dae 0xa8c63e83c51c2e 0x19d401d40538722)) (q (w 0x20670f80030392 0xb844bb80530095 0x257453185008097 0x3d4025873b0e9a) (w 0x4dc2aa404b824e 0x1b4c25e855f13ba 0x5645c481570606 0x2c1472980810096))))) (q (q (q (q (w 0x4c0a18489024e 0x3a9470f8ab11af6 0x3c107801d1602 0x2604580650012) (w 0x240a007c0fd02a9 0x14544118941015e 0x12e00e80d3143a 0x1c40ed800f04e5)) (q (w 0x52400980bb02a2 0x23c45d400f8012 0x2741008cd70526 0x14e07e81810546) (w 0x6946d681891539 0x41403c81670ab2 0x5e47aa823101b2 0x2140a380ef1c5e))) (q (q (w 0x3c0098063029e 0x26045800901da 0x7da007c39101e9 0x84c07d81e70182) (w 0x2ec009406581fe 0x27606a80128103 0x3ccc0f0805b1c3d 0x6dc1518d3903b2)) (q (w 0x1c4078818b0246 0x7e4056812f00c6 0x8440bd815d0226 0x74061803300ca) (w 0x2405a859b016e 0x74c0808cf6814f 0x2b605a8013028a 0x7ca004c0a70012)))) (q (q (q (w 0x22c00440a780ee 0x29b411a4009826a 0x6942ab40af8476 0x30405740b78ad2) (w 0x166c10781cf1ba2 0x2405b803300ca 0x2be0a481ce80cb 0x3ea05dc21303ed)) (q (w 0x166c05780c183a6 0x157403c80ba8187 0x3fc07d81e70186 0x4a057c59b015e) (w 0x33dc2b6816102a2 0x25c72580248177 0x2ac40a18b0113a6 0x18c12a80c51af6))) (q (q (w 0x9c67b84bd0026 0x7405780050176 0x960048065041e 0x302013c1cb01c5) (w 0x2bc0028cf7004a 0x8c46fd400580ca 0x2060408004804b 0x8f4216825b03a1)) (q (w 0x8ac2b68235005e 0x2c0204bc0d1009e 0x24c1018d7b022e 0x25c04e80e105c2) (w 0x2a41078dd1003a 0x140ac80090162 0x938102 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1458263),(1,15033966698),(2,8486376072300266209326),(3,1589395),(4,126458871169070),(6,10671538318),(7,11409768509),(9,178),(11,1585381974309789721),(13,164713282907293163062530234141672109973526),(14,14362787926),(15,117660697427992),(16,16980295873),(17,72846082657523057020125360),(18,596756620472148312038458081326),(19,74961702715731372411396112),(20,1585333595798208599),(21,106394622720041111435591705),(22,91277847448042775972798509),(23,9335065932173967745218),(25,1695883),(26,569517707961641409315949715604),(27,8892285520461480255623),(28,936862535503896711),(29,76170813101845037817012303),(30,86743637538542289527496718),(32,100953570727747032017616910),(34,23878314304442856693293078),(35,512550096709808468041637511190),(36,130870426294833415283007510),(37,56829527426906984994210541569772888146),(38,39881505337842623694847602782835703855),(39,2072769),(41,40046685217280370731944852557622788122),(42,1139547058992406685),(43,5030631862445970980740651492843574),(44,36574175471421784959868953),(45,11843503302996367433750),(46,1585388572990251095),(47,103669853607938883508887577),(48,1085481323139833991),(49,1482931),(50,1035941726769070126),(51,31133418915283602346598425),(52,6287829258592844106737360927113231),(53,139103321874586),(54,583992998906572183929797398953037060554762),(56,106664641511558),(58,29319698112943136233086993),(59,103669964369482964613390361),(61,10604036126),(62,13825630255),(64,8486376072301138657326),(65,139102986346653),(66,1085466478256726062),(67,4464404832802530803734),(68,1269899),(69,183),(70,1008923972597448768),(72,7674737334260475486223),(73,72544035611503444584808494),(78,1548443),(79,846820507891173687014948790351),(80,626464155262989642046305091622),(83,37481165033577533101498393),(85,6715330995445109481526),(86,13825728558),(88,1286299),(89,1085481322938622097),(90,1302683),(91,15101239450),(92,36573695829036676816248854),(94,3209981194295308443662),(99,1035927981128998959),(100,37783396411920547626623001),(101,139103322128538),(102,9298028306845622698030),(103,76171477306276167078764686),(106,12685041819),(110,36573695829054270747156505),(111,86448526675474818955157523),(112,12617924778),(113,9150449851753615007760),(114,9335169526511208890573),(115,4969747492410194540301355496652940),(116,56829162303914597028922508728223662135),(117,1117006518450847790),(118,1085493966248714286),(123,34154552733074675485499430),(124,16980091037),(129,9335151512112028336334),(131,2028401908288117789427740214116358),(132,130869909614858717284786190),(133,8744679977246288764950),(134,76473708761179823164465352),(135,106394807259574079132139607),(138,16913006656),(140,299615645461887276137289482254),(142,7626800098753644282063944331755574),(144,4868347825001918953385699486392367),(148,15436062822),(150,231),(154,249),(156,51),(157,124528251687765581784162329),(158,3209985700643714883598),(159,968387730009702535),(160,16624574865262352122691598),(161,1135033563759697991),(162,181),(163,98968060395688),(165,62480652685583583982843168605641965590),(175,1139531666165227581),(177,16980394197),(178,139099630723229),(180,12953493674),(181,130869909614858166656557073),(182,62870452059533946307805231),(183,12617859231),(184,1761491),(185,11142914320168420458531),(186,9298276029016866521177),(190,14765670557),(191,34155991763778153507987503),(193,16979935389),(194,873795096142897198),(198,309521583406471141107037642808),(199,1802387),(200,34155733468823776118898735),(201,1400686012351053880),(202,9335133486168042725555),(204,139104395567159),(205,94569476735023),(207,307039355139001662269479469084),(208,12214796342),(209,76471716120960510832197679),(210,1745107),(223,626464154967913794460453257230),(224,93696215596118192817561625),(225,76473450488722002629951542),(226,1013396787307986972),(227,5030631862445970836595770831593519),(233,1728691),(234,16443400371),(239,6604479344181581651982),(241,4464359791307088150553),(242,106114751766574),(244,139104395952301),(245,103367622153040725921095702),(246,7748069404107633582094),(247,11437526309087280939033),(248,873782999367335983),(252,211),(253,14765670559),(254,14765605023),(255,14094516383),(258,139104597278877),(261,255045873156951779398740230154),(262,139103322063002),(263,215),(266,9298023770805703745591),(269,1139522869334130842),(274,8855256894083166822423),(275,115),(277,1139534414810308802),(281,8265105228602035347534),(282,116561924391106),(283,8486466158037648629807),(286,1013429226861772953),(287,121509458231453),(289,1139526168003281090),(290,1139526167869014170),(291,8892344074404938547394),(295,264949393471234821048244518918),(296,1085484072456282306),(299,626472622171585114112280559810),(305,1085466478256726161),(306,123709890822338),(307,1085484072456175761),(308,51512615428902368443526764086327394335),(311,37480390175749196260900892),(315,1837523629186318408),(316,15089589791726120427526),(317,14942074387581001416719),(323,11142342363015744405542),(396,9150512907648506642489),(539,14094123101),(549,113263389532298),(558,111611974221965),(563,1080969473349263407),(675,1117015867454570648),(709,8855364996965891448886),(717,1884387),(740,1139544862318362829),(768,2398328957551734112270),(832,4612231005115496538168),(856,3547439),(858,1581239),(866,3449113),(871,3383583),(874,3514655),(887,3481903),(892,1819518576525467666),(895,170980568432728),(908,2515308503280075497716417898545186),(924,3514703),(933,3514711),(945,3449191),(960,2914918868503522131982),(1050,864771402066083904),(1070,4169432588351825109009),(1074,1139543211977146575),(1077,1585333595798167632),(1080,7600878300365559554063),(1083,111611974123661),(1146,4464404830053416173606),(1157,2398324455051618361358),(1176,11437274089914821189654),(1197,963870386419859479),(1207,9150620988537844391975),(1209,9150593972441799458873),(1211,3547457),(1214,3449209),(1215,36574175471422335386845231),(1217,2398328957002448101393),(1220,3383599),(1233,36573843430029008950460454),(1236,4464634531777360625712),(1242,1441214007528063023),(1246,11437526296992653131814),(1247,8486430102296889712670),(1248,1771099123350428139534),(1253,1771099121151404851214),(1258,3514721),(1264,3449143),(1269,139102114128026),(1273,3383607),(1275,4464634531777360658488),(1277,11843201539279130247199),(1278,2398324453952576495638),(1282,3449175),(1283,2810143),(1285,3383639),(1289,26599578080273431238426646),(1292,1080987069696835665),(1294,9150593984536427307062),(1312,1508772402132869200),(1313,12618009843414642122777),(1319,1134992875118403645),(1320,2398328957551734079502),(1348,1116998267818156087),(1356,4464580488031405129753),(1368,16913121358),(1373,86749762600709384632279065),(1375,1116999922856960055),(1379,34154552728568326877552662),(1380,2398346976349900914710),(1396,72846488431799447537066040),(1398,120960373604556),(1408,16912924726),(1429,3579082729848245289008),(1432,139104597319868),(1433,2398328961401300058134),(1434,6715263390866586460175),(1439,6973675491067398676618),(1441,2066283061724846407694),(1442,1441220604597829661),(1456,2066283061724846440470),(1464,1288077325875011598),(1469,13577312603837364265008),(1474,15906521293),(1476,1288077325875011610),(1480,7453178213453494149142),(1481,1116992773347090489),(1492,11437373169657520209951),(1501,14765211731),(1503,4464548965583463874585),(1512,103674724075314193145274424),(1517,100949106403997718168330257),(1554,8486479672687237652682),(1581,7084369463005371957271),(1585,9298086833846011830353),(1589,7637771781922016583734),(1614,963870386017198219),(1617,8486511180284925698087),(1620,1040445877024710791),(1623,4169319983513908494353),(1628,12617969311018801094687),(1629,3209985700644520189966),(1632,7600923336362504347663),(1659,115462546604170),(1672,111225640025577860217970735),(1679,16711401502),(1692,1117015867252736089),(1694,138548264124550),(1700,9298276032309361516649),(1701,1085481323139948679),(1713,139104060448956),(1716,9150548930945954291766),(1725,16912728094),(1727,16912613392),(1733,8486430115490425069607),(1738,1441214007528095791),(1741,1288072927291629590),(1744,2398328957001978265617),(1750,9335137990316284944560),(1781,1085495067438227601),(1799,11142189240628413808657),(1800,16913465464),(1807,16913268832),(1819,3209985700644520189978),(1823,62871559003796005113151628),(1830,3210026235790281293849),(1833,16912678936),(1849,96723215973965195295293487),(1860,1441187618644992029),(1870,235860076011608),(1871,1085481323140030609),(1874,16913399920),(1929,8486466127797655748697),(1934,64684246680382504472526987),(1938,932332544376094855),(1939,1116998272919207993),(1942,2066283055127776673814),(1952,8855473083357954695207),(1953,2398324453952576544793),(1955,594269252609454745176567570470),(1956,31132754692872166214721561),(1965,72846340893923491622494343),(1967,569517102317950776764696772622),(1968,4178567610929197779327296697917471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576214 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3b4012814500a5 0x2404080eb0126 0x612012c00502b2 0x332029c0050102) (w 0x83c010805303ca 0x2bb2029c08102d2 0x2cc434a81d5170a 0x15b404480b1167e)) (q (w 0x394a049c0130113 0x78c71b8caf004e 0x2ac47528b010286 0x2a22013c01d1c22) (w 0xb840134097842a 0x24c0ac809d01c2 0x94107808100a6 0x24c6bd8009000a))) (q (q (w 0x260048005004a 0x4c0c280630109 0x4d400280090102 0x26107895a800b) (w 0x1405a80650159 0x9608e8890800b 0x12013c0e91195 0x9a444340058116)) (q (w 0x18e132855680a7 0x4f2032c9fb0785 0x4b40024081868a 0x28140258052800b) (w 0x11fa029c01d13c2 0x20ca042c08f0956 0x64a049c1dd02e6 0x2760f7851b0692)))) (q (q (q (w 0x3a2202ac0550305 0x281c0f540a98696 0x29478e40ad9b36 0x140d180a58362) (w 0xe44125816e815f 0x25dc3588d950512 0x362c49887d28177 0x1f0463180748183)) (q (w 0x1d64938175120a 0x129c05f8ca9019d 0x221c03387c8817f 0x290a033cb431ebe) (w 0x201c4df882300ee 0x30e33f87c3102a 0x21f445c8f491185 0x220a062c7cd1016))) (q (q (w 0x2e4a066c7d30686 0x2d140e240d1826a 0xaa44f987a10e1a 0x209400289fd0656) (w 0x230c02f802681a7 0x4d479340278f9a 0x1409680c500bf 0x36609c8ac6818b)) (q (w 0x472982e11215 0x1455880a31602 0x4170806681c3 0x7400280a301a2) (w 0x26c036406792b6 0x30409e870513e6 0x220c6c580cd0466 0x19c47c88390fa6))))) (q (q (q (q (w 0x4b4107801d12b6 0x30a033c0c5000a 0x746bd8d1f025a 0x19e1138067041e) (w 0x4170805f1685 0x74002887d1982 0x2d0a02fc20f12b6 0x417080a301a2)) (q (w 0x2aec0d0406d800a 0x366c03687c90ada 0x155a036c0e1000a 0x15b40448ac902be) (w 0x220c066800105c2 0x19c02f80e100da 0x17e107895b003a 0x208c09689bf014d))) (q (q (w 0x19fc107801d026a 0x35ec40387c3044e 0x9a02fc08b00be 0x7409a88cb025a) (w 0x9e43e8005041e 0x19e05a81710195 0x7f2013c08b004d 0x46c06c406d8abe)) (q (w 0x3063eb88870137 0x6443e9809b1105 0x2e43fc409b8182 0x3a944a7892d00aa) (w 0x224449087df044a 0x83c00e8d390136 0x9c00281351e4e 0x1ffc0d580748137)))) (q (q (q (w 0x24dc5c880b9087a 0x384472980c90236 0x2d40028d391c3e 0x5bc03f819a80eb) (w 0x46c7268b910722 0x417080b5000a 0xc9c2af86fe8183 0x1f8c3ed82090142)) (q (w 0x417080050182 0x24741fd80a68183 0x3043eb88f7124a 0x740cc867f044e) (w 0x3c9c107812d1a72 0x17c013809b026a 0x4d400e802700ea 0x40a03ac05f041e))) (q (q (w 0x188c2af8a0b013e 0xf0c4fb8bbf0e1a 0x34018816c813f 0x2ac05280af04ce) (w 0x27c1c8816f03b2 0x166c44b805502c6 0x221c44a812d0192 0x1f403a88830f92)) (q (w 0x3c9c04d8027016a 0x1409a8d39003a 0x383a018c05f041e 0x1c0c12587c10dde) (w 0x293c194816f0cea 0x394c726811b0722 0x65400040559562 0x15b410680cb003a)))))) (q (q (q (q (q (w 0x17c05a803100ce 0x154170800080eb 0x4d4793802700ea 0x17c0dc81af003a) (w 0x2c0203ec031000a 0x1d6107807d00ea 0x112c64e80790019 0x834123854907d2)) (q (w 0x2d405b80670ada 0x2c04170805480cf 0x83c00e81b90002 0x3c9c03a81af00ce) (w 0xc4013805f026a 0x232a013c08b000a 0x21f446388c300b2 0x9ec37c40318f9a))) (q (q (w 0x13f426c8a5101be 0x3c4c4d4881b0fb6 0xca4195896f0412 0x25f43628093004a) (w 0x1b3c4c489f31416 0xaac4da870d0e22 0x74793803112b6 0x13641838718804b)) (q (w 0x27415282a71972 0x3d0c032851b00ee 0x24b4425894f1e82 0x9440f88910fbe) (w 0x4b409a8f270062 0x83c00e867f000a 0x11fa012c2270116 0x8241fa813d011e)))) (q (q (q (w 0x22f446188cb0036 0x20cc45f87cd10fa 0x3d6a00dcf271016 0x5140a380710ba6) (w 0x70a02ac1990002 0x1e9c5748e9f028a 0x146d08055112a 0x70202ac0330116)) (q (w 0x206c411813b13e6 0x6c02a87c3100e 0x740b1825104ae 0x166c002802512b6) (w 0x9c0458f27025a 0x4d410785471a72 0x2843ae805c8037 0x20c073820480ab))) (q (q (w 0x74443b80f90162 0x63c216847f01ae 0x30942a481e90046 0x83c43281630ada) (w 0x6c11580e50b36 0x9409a812d004e 0x1406c8ea48037 0x6c08a40239ca6)) (q (w 0x281428d814a804b 0xf44b782a512fa 0x32ec09e8a510da2 0x5c23f403d96e2) (w 0x1c141fa8e1f13aa 0x23c5d48a13019e 0x401e851b05c2 0x140118e111ca6))))) (q (q (q (q (w 0x744ad8b010116 0x94793801b041e 0x9c0458135025a 0x2754340802a802f) (w 0xcac40a87050a46 0x24412882301a6 0x1f0c403881b0412 0x3c9c012812d002e)) (q (w 0x6c0458005026a 0xcc79281a28013 0x3a9200bc005016a 0x6e5808e53158e) (w 0x2d4019813f00e1 0xc400e80238026 0x4d4013808b0012 0x22f2012c005025a))) (q (q (w 0x405c80b500d6 0x8dc62d81650fde 0x941078199003a 0x22fc0968009000a) (w 0x9c045887d0f9a 0x608a81351196 0x1c1469c8e9d038d 0x7e419480cb03f6)) (q (w 0xb8405a80170226 0x8c00e8013000e 0x4d47938009000a 0x96013808b025a) (w 0x5c0b1803703e1 0x1400380b50066 0x166c0138009002f 0x25fa012c025025a)))) (q (q (q (w 0x1444880231ad2 0x22340008f270012 0x4d40128895025a 0x166c00b80270116) (w 0x5e013812d0012 0x352c05f823f03b1 0xfc00d81fb0166 0x74792811b03f2)) (q (w 0xcc10782e100e2 0x147298013016a 0x9c04581350012 0x5c58080170002) (w 0x2602780018116 0x394a00bc1291285 0x28c708801303be 0x4d40048b01000a))) (q (q (w 0x2455880010d6a 0x1f0200dc0091af6 0x254404a85bd1bd6 0x19d465d8a991a92) (w 0xc17083490412 0x38440098e53002e 0x1ad4002820f003a 0x24096801b0002)) (q (w 0x33c7524023826a 0x4f454c808f0b7e 0x394c00b83490412 0x8c107801d1c22) (w 0x6c00086b5000a 0x35ec09a8009025a 0x1ad40048b010012 0x3743ff40098002))))))) (q (q (q (q (q (q (w 0x7c0468e11126e 0x1ad41df8021003a 0x4d410780030cea 0x6ec0008009035a) (w 0x2c02001c0010012 0x1ad4001820f0042 0x2b446140018002 0x632001c8b91196)) (q (w 0x2e22004c5150d02 0x162c08c401b80d2 0x220c44688710556 0x21f444388951122) (w 0x278436a801a803f 0x89c00286ed0de2 0x16fc7a3401b824e 0xd144b74023918e))) (q (q (w 0x9e52889cb004b 0xd1417082ab1665 0xae70880131d4a 0x3842018c3191ec1) (w 0x945a14037812e 0x2e22012c0a3008a 0x9bc13b86d504f2 0x135c1fc84530e0a)) (q (w 0xa4435832d0032 0xb8441a8cb909fe 0x1c019874d0eba 0x145410480490026) (w 0x22f446588c30006 0x89c0028833117e 0x1740504003824e 0x12428a8054807b)))) (q (q (q (w 0x23ec6c5890311ee 0x1400982e1004a 0x93a01fc127044e 0x2e246ca819f02b6) (w 0x1b54386802d050e 0xcf438289f30036 0x3dc19680270682 0x25244a7896f0556)) (q (w 0x14499894110a6 0x6e00982e1024e 0x275465c810f1775 0x1c140ac82ab0e96) (w 0x14545d48e371666 0x19fc002801b068a 0x6e00982e1024e 0x182404882a3004d))) (q (q (w 0x95c2e9840900c2 0x6640b1814704a2 0x51403880190036 0x49c002859b0026) (w 0x18449040198066 0x1c44f580f70436 0x4c3da815905c2 0x328c4b98da11e5a)) (q (w 0xc01f80330032 0x14107801d024e 0xe33f8135025a 0x14c5e8875500b9) (w 0x82a00cc01d0096 0xa94220870d0152 0x18043c087eb0d9e 0x22240ac80b1033a))))) (q (q (q (q (w 0x1e40398e3e8037 0x9e67b82450aba 0x122c3d3801b04c6 0x6425e81ed0906) (w 0x2874447887d0002 0x47c00f83fb10e2 0x22544438883015a 0x14096888d026a)) (q (w 0x514001820f003a 0x82a00cc01305c2 0x67423982a500de 0x1d3436887350212) (w 0x741fd804b00a6 0x270422081068037 0x564013402d8f02 0x122c3d38263005a))) (q (q (w 0x6c25e81ed0906 0x81c00c834b049e 0x21f4444882b0002 0xfec00f8871111e) (w 0x220c056811f024a 0x223409a8895110e 0x83c00e8005025a 0x4c17081450006)) (q (w 0x98c13386088033 0x260c4d187a70b7a 0xfec50e889510fa 0x7c0b1888d1106) (w 0xc107801d026a 0x514096859b000a 0x11ca00dc0190026 0x1d8c39c85b50bbe)))) (q (q (q (w 0x93c14686ed0de2 0x6400d834d0696 0x21c4447887d1112 0x2b408f812507f6) (w 0x4d444a88871106 0x74002812d111a 0x365200cc003041e 0x3e002805b001e)) (q (w 0x3e0078159008d 0x7d406d81bd08b9 0x1406380390472 0x44200dc00100a2) (w 0x6942a280350306 0x58c11a401f8002 0x102400f8243088a 0x6c00781130086))) (q (q (w 0x1e9c635805102da 0x5fc42e833b0906 0x400285bf12fe 0x223444a88870b36) (w 0x5141078a1d003a 0xcc0098071000e 0x74c0be81d6800f 0x5ac3ae80290abe)) (q (w 0x94412b80610f4e 0x1c4003889102c6 0x14096859b0026 0x221c43e88891056) (w 0x83c00e8135112a 0xe00c80330006 0x24143e083f50109 0x246d08a131976)))))) (q (q (q (q (q (w 0xac28a82e1015a 0x4c70f8017006e 0x1408a81271c22 0xc107801d1602) (w 0xf2001c135025a 0x2754107801d0a2a 0x206c10489bd0e0a 0x1400982e1025a)) (q (w 0x35ec411880b100e 0x22c09a8003102a 0x83c05e801c8007 0x230c3d58209012a) (w 0x4c170800510fa 0xc09680010396 0x42c06a8d62800f 0xbc286823d13d6))) (q (q (w 0x1409380250062 0x40e5801305c2 0x4b4107801d000e 0x3e001856d026a) (w 0x16fc68885dd037d 0x2240314019800a 0x14fc2e4810d03aa 0x644488247047a)) (q (w 0x2254446816b0efe 0x222444787a7166a 0x58c09a800f1056 0x72c00980050ada) (w 0xc096859b0002 0x33c5584007800e 0x49c0408025011e 0x83c07b801d1d4a)))) (q (q (q (w 0x82409a8e11006e 0x2c0408a812d002e 0xb840018005000e 0x82403d40078026) (w 0x4d4154882311ea 0x202c40381cb0f42 0x1400982e1000e 0xe04580030002)) (q (w 0x1042c3843d00d9 0xaac05d873b0eba 0x3e0988f24800f 0x1dfc48f8b7b0081) (w 0xaac05d80070e76 0x38c0898b32800f 0x23c04c800d0f4e 0xaac00982e1000e))) (q (q (w 0xcc00781f0800f 0xc0d88000801b 0x1405a800c801f 0x824011400d8002) (w 0x21f446188cb1172 0x240c6c588f48033 0x4840268057000e 0x4c10782e1003a)) (q (w 0x4b40018a190032 0x1409a800f08ce 0x2f6a003c003001a 0x22e4465848b1482) (w 0x6645e88c30f56 0x14544f9896f0659 0x39cc595870d143a 0x21c492401b803a))))) (q (q (q (q (w 0x44c151801b110e 0x5bc0d383911b5a 0x7ec03f80790abe 0x2d40e98cf703fe) (w 0x7400c80070006 0x4b40078135041e 0x1e00982e1000a 0xdc01d80090039)) (q (w 0x387c08a820f1602 0x4d40038e111562 0xc006800f025a 0x22c0018001036a) (w 0x2003c04f0007 0x502004c0030392 0x254104843702b2 0x5c09382e103a6))) (q (q (w 0x1458080131afe 0x83c00e812d000e 0x2600480030d6a 0x49c01480490eb9) (w 0x245808e11002e 0x4d40968007000a 0x1ad4113820f003a 0x387c0038d7b0006)) (q (w 0xc00081b3000e 0x60008003039a 0x4400040038016 0x1e00a8000800b) (w 0x2352004c3dd0001 0x2afa005c001041e 0x13dc0938b610042 0x220469e81350016)))) (q (w 0x56400982e10116 0x7e4000880f0aba 0x1400180070012 0x7e4004855d016a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h55 h59 h61 h80 h109 h117 h123 h125
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576214 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3961,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R Z916 u66 66) 82),Z1769,Z2901⟩,⟨⟨Z244,Z4037,Z244,Z244⟩,Z1126,(R (R Z2010 u111 111) u119 119),(R u61 Z3183 61)⟩,⟨⟨(R u65 Z452 65),Z4111,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),(R (R Z2196 u47 47) u59 59),Z3575⟩,⟨Z671,Z1479,(R (R Z2456 u47 47) u64 64),Z3843⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,(R u1 Z92 1),(R u1 Z92 1)⟩,Z965,(R u34 Z1811 34),(R Z2963 u125 125)⟩,⟨⟨Z318,Z4054,Z318,Z318⟩,(R (R Z1181 u95 95) u119 119),Z2042,Z3323⟩,⟨⟨Z528,Z4137,Z528,Z528⟩,Z1341,Z2240,Z3637⟩,⟨(R (R Z750 u31 31) u47 47),Z1528,(R u34 (R u18 Z2561 18) 34),Z3897⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),Z1868,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z345,Z4072,Z345,Z345⟩,Z1214,Z2068,Z3399⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,Z1399,Z2268,Z3703⟩,⟨(R u80 Z816 80),(R (R Z1628 u31 31) u64 64),Z2653,Z3917⟩⟩,⟨⟨⟨Z187,Z4020,Z187,Z187⟩,(R Z1075 u117 117),(R u98 Z1943 98),(R Z3095 u59 59)⟩,⟨⟨(R u1 Z414 1),(R Z4093 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,(R u34 Z2135 34),Z3496⟩,⟨Z632,Z1432,Z2342,Z3784⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1695 65) 98),(R u61 Z2718 61),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,Z1779,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z296 u66 66),Z4042,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2019,Z3221⟩,⟨⟨Z472,Z4116,Z472,Z472⟩,Z1311,(R u123 Z2212 123),Z3602⟩,⟨Z679,(R (R Z1496 u95 95) u125 125),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),(R u34 Z1815 34),Z2990⟩,⟨⟨Z330,Z4059,Z330,Z330⟩,Z1190,Z2046,Z3328⟩,⟨⟨Z532,(R Z4143 u117 117),Z532,Z532⟩,(R (R Z1364 u31 31) u59 59),Z2253,Z3644⟩,⟨(R u80 Z804 80),Z1533,(R u98 (R u82 Z2587 82) 98),Z3902⟩⟩,⟨⟨⟨Z158,(R Z4008 u117 117),Z158,Z158⟩,Z1021,(R u109 Z1893 109),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z353,Z4076,Z353,Z353⟩,Z1218,(R u109 Z2096 109),Z3439⟩,⟨⟨Z564,(R Z4160 u117 117),Z564,Z564⟩,Z1404,Z2273,Z3721⟩,⟨(R u80 Z820 80),Z1643,Z2671,Z3923⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4025,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),Z1958,(R u123 Z3101 123)⟩,⟨⟨(R u1 Z421 1),Z4097,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1267,(R u98 Z2151 98),Z3521⟩,⟨Z650,Z1438,(R u109 Z2356 109),Z3792⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),Z2793,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3969,(R u65 Z30 65),(R u65 Z30 65)⟩,Z948,Z1790,(R u61 Z2918 61)⟩,⟨⟨Z302,Z4046,Z302,Z302⟩,Z1158,Z2026,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4120,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1323 82),Z2226,Z3616⟩,⟨(R u80 Z713 80),Z1500,Z2499,Z3862⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),(R u98 Z1829 98),Z3003⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,Z1197,Z2053,Z3339⟩,⟨⟨Z543,Z4148,Z543,Z543⟩,(R u123 Z1371 123),Z2257,Z3670⟩,⟨(R u80 Z808 80),Z1539,(R (R Z2616 u55 55) u59 59),Z3906⟩⟩,⟨⟨⟨Z172,Z4012,Z172,Z172⟩,Z1048,(R u34 Z1911 34),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R Z377 u16 16),Z4080,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1225,(R u109 Z2109 109),Z3463⟩,⟨⟨(R Z590 u16 16),Z4164,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1414,(R u109 Z2311 109),Z3756⟩,⟨(R u80 Z824 80),Z1659,Z2691,Z3927⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4029 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),(R (R Z1983 u47 47) u55 55),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1280,(R u98 Z2160 98),Z3542⟩,⟨Z656,Z1443,(R u109 Z2362 109),Z3817⟩,⟨(R u82 Z902 82),(R u98 Z1742 98),(R Z2804 u117 117),Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,Z3974,Z88,Z88⟩,Z960,Z1799,(R u123 Z2941 123)⟩,⟨⟨Z310,Z4050,Z310,Z310⟩,(R (R Z1177 u95 95) u119 119),Z2034,Z3317⟩,⟨⟨Z519,Z4133,Z519,Z519⟩,(R u82 Z1331 82),Z2231,Z3620⟩,⟨(R (R Z746 u16 16) u47 47),Z1514,(R Z2539 u117 117),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3993,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),(R u98 Z1841 98),Z3015⟩,⟨⟨Z341,Z4067,Z341,Z341⟩,Z1210,Z2057,Z3357⟩,⟨⟨Z547,Z4152,Z547,Z547⟩,(R Z1388 u95 95),Z2262,Z3686⟩,⟨(R u80 Z812 80),Z1546,(R u123 Z2640 123),(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z176,Z4016,Z176,Z176⟩,Z1063,(R u98 Z1936 98),Z3091⟩,⟨⟨(R u80 Z399 80),Z4086,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1231,(R u34 Z2125 34),Z3488⟩,⟨Z618,Z1426,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3762⟩,⟨(R u80 Z829 80),(R u34 (R u1 Z1669 1) 34),(R u61 Z2705 61),Z3933⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4033,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),(R (R Z2005 u111 111) u119 119),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u65 Z446 65),Z4106,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2179,Z3560⟩,⟨(R u109 Z660 109),(R u61 Z1454 61),Z2367,Z3829⟩,⟨(R u82 Z909 82),Z1754,(R (R Z2883 u55 55) u64 64),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3962,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,Z1770,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z255,Z4038,Z255,Z255⟩,Z1129,Z2011,(R u61 Z3184 61)⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,(R u18 Z1303 18),(R u123 Z2199 123),Z3577⟩,⟨Z676,Z1481,(R (R Z2457 u16 16) u47 47),Z3847⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3979,(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,(R u34 Z1812 34),Z2965⟩,⟨⟨Z320,Z4056,Z320,Z320⟩,Z1182,Z2043,Z3324⟩,⟨⟨Z529,Z4138,Z529,Z529⟩,Z1349,Z2242,Z3639⟩,⟨(R u80 Z751 80),Z1529,(R u98 (R u82 Z2577 82) 98),Z3899⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,(R u82 Z1009 82),(R Z1877 u45 45),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z346,Z4073,Z346,Z346⟩,Z1215,Z2080,Z3420⟩,⟨⟨Z561,Z4157,Z561,Z561⟩,Z1400,Z2269,Z3706⟩,⟨(R u80 Z817 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2655,Z3919⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4021,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,(R u98 Z1948 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z415 1),(R Z4094 u117 117),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1248,(R u34 Z2137 34),Z3500⟩,⟨(R Z643 u45 45),Z1433,Z2344,Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1723 34),(R u61 Z2720 61),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3966,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,Z1781,(R Z2911 u128 128)⟩,⟨⟨(R Z298 u66 66),Z4043,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2020,Z3222⟩,⟨⟨(R Z483 u2 2),Z4117,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1316 82),(R Z2218 u111 111),Z3613⟩,⟨Z690,(R (R Z1497 u95 95) u125 125),(R u80 Z2474 80),Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z973 18),(R u98 Z1826 98),Z2992⟩,⟨⟨Z331,(R Z4060 u117 117),Z331,Z331⟩,Z1191,Z2047,Z3333⟩,⟨⟨Z539,(R Z4144 u117 117),Z539,Z539⟩,(R (R Z1366 u31 31) u59 59),Z2254,Z3649⟩,⟨(R u80 Z805 80),Z1534,Z2594,Z3903⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,Z1023,(R Z1901 u117 117),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z359,Z4077,Z359,Z359⟩,Z1222,(R u109 Z2097 109),Z3445⟩,⟨⟨Z565,(R Z4161 u117 117),Z565,Z565⟩,Z1407,Z2274,Z3722⟩,⟨(R u80 Z821 80),(R u80 Z1646 80),Z2679,Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4026,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),Z1965,(R u123 Z3106 123)⟩,⟨⟨(R u1 Z423 1),Z4098,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,(R u98 Z2152 98),Z3536⟩,⟨(R u109 Z651 109),Z1439,(R u109 Z2357 109),Z3794⟩,⟨(R u18 Z891 18),(R u98 Z1736 98),Z2794,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z949,Z1791,(R u61 Z2919 61)⟩,⟨⟨Z305,Z4047,Z305,Z305⟩,Z1161,Z2028,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,(R u82 Z1325 82),Z2228,Z3617⟩,⟨Z722,Z1503,Z2513,Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z984 18),(R u98 Z1836 98),Z3004⟩,⟨⟨Z335,Z4064,Z335,Z335⟩,Z1199,Z2054,Z3341⟩,⟨⟨Z544,Z4149,Z544,Z544⟩,Z1381,Z2258,Z3680⟩,⟨(R u80 Z809 80),Z1541,(R (R Z2619 u55 55) u59 59),Z3907⟩⟩,⟨⟨⟨Z173,Z4013,Z173,Z173⟩,Z1051,(R u34 Z1916 34),(R u123 Z3068 123)⟩,⟨⟨(R Z378 u16 16),Z4081,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1226,Z2114,Z3464⟩,⟨⟨(R u80 Z597 80),Z4165,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1421,(R u109 Z2320 109),Z3758⟩,⟨(R u80 Z825 80),(R u34 (R u1 Z1663 1) 34),Z2692,Z3928⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,(R u98 Z2163 98),Z3543⟩,⟨(R u109 Z657 109),Z1444,(R u109 Z2363 109),Z3823⟩,⟨(R u82 Z903 82),(R u98 (R Z1745 u66 66) 98),Z2859,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3975,(R u1 Z89 1),(R u1 Z89 1)⟩,Z962,(R u34 Z1800 34),(R u123 Z2942 123)⟩,⟨⟨Z314,Z4051,Z314,Z314⟩,(R Z1178 u119 119),Z2039,Z3318⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,(R u82 Z1332 82),Z2233,Z3632⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1516,(R u34 (R u18 Z2551 18) 34),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),Z1850,Z3016⟩,⟨⟨Z342,Z4068,Z342,Z342⟩,Z1211,Z2060,Z3359⟩,⟨⟨Z551,(R Z4153 u117 117),Z551,Z551⟩,Z1394,Z2265,Z3688⟩,⟨(R u80 Z813 80),Z1547,(R Z2643 u119 119),Z3914⟩⟩,⟨⟨⟨Z184,Z4017,Z184,Z184⟩,(R Z1071 u117 117),(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z402,Z4090,Z402,Z402⟩,Z1232,(R u34 Z2128 34),Z3489⟩,⟨Z619,Z1427,(R (R u109 Z2327 109) u125 125),Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1689 65) 98),(R u61 Z2708 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),(R Z2006 u111 111),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u65 Z447 65),Z4108,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),(R (R Z2191 u47 47) u59 59),Z3561⟩,⟨(R u109 Z663 109),(R u61 Z1457 61),Z2369,Z3830⟩,⟨(R u82 Z910 82),Z1763,(R (R Z2884 u55 55) u64 64),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3963,(R u65 Z24 65),(R u65 Z24 65)⟩,Z922,Z1777,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z262,Z4039,Z262,Z262⟩,Z1135,Z2013,(R u61 Z3187 61)⟩,⟨⟨Z460,Z4113,Z460,Z460⟩,(R u18 Z1305 18),(R u123 Z2210 123),Z3578⟩,⟨Z677,Z1490,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3848⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3980,(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,(R u34 Z1813 34),Z2968⟩,⟨⟨Z328,Z4057,Z328,Z328⟩,Z1184,Z2044,Z3325⟩,⟨⟨Z530,Z4139,Z530,Z530⟩,Z1355,Z2250,Z3641⟩,⟨(R u80 Z752 80),Z1530,(R u98 (R u82 Z2583 82) 98),Z3900⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R u82 Z1011 82),(R u109 Z1880 109),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z347,(R Z4074 u117 117),Z347,Z347⟩,Z1216,(R Z2089 u45 45),Z3434⟩,⟨⟨Z562,(R Z4158 u117 117),Z562,Z562⟩,Z1401,Z2270,Z3716⟩,⟨(R u80 Z818 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2656,Z3921⟩⟩,⟨⟨⟨Z194,Z4022,Z194,Z194⟩,(R u18 Z1081 18),(R u98 Z1949 98),(R u123 Z3099 123)⟩,⟨⟨(R u1 Z417 1),Z4095,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1260,(R u98 Z2145 98),Z3505⟩,⟨Z647,Z1436,Z2345,Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),Z2753,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,Z938,Z1782,Z2912⟩,⟨⟨(R Z299 u66 66),Z4044,(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2021,Z3223⟩,⟨⟨(R Z507 u66 66),Z4118,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1319 82),Z2223,Z3614⟩,⟨(R Z692 u16 16),(R Z1498 u125 125),(R u80 Z2476 80),Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),(R u98 Z1827 98),Z2997⟩,⟨⟨Z332,Z4061,Z332,Z332⟩,Z1192,Z2051,Z3335⟩,⟨⟨Z541,Z4145,Z541,Z541⟩,(R (R Z1367 u31 31) u59 59),Z2255,Z3651⟩,⟨(R u80 Z806 80),Z1535,Z2604,Z3904⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4010,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1027,Z1905,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z363,Z4078,Z363,Z363⟩,Z1223,(R u109 Z2102 109),Z3452⟩,⟨⟨Z574,Z4162,Z574,Z574⟩,Z1412,(R u109 Z2307 109),Z3724⟩,⟨(R u80 Z822 80),(R u80 Z1649 80),Z2680,Z3925⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4027,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1093 18),(R (R Z1979 u47 47) u55 55),Z3111⟩,⟨⟨(R u1 Z424 1),Z4099,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1273,(R u98 Z2154 98),Z3539⟩,⟨Z652,Z1440,(R u109 Z2358 109),Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),Z2799,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,Z1794,(R u61 Z2929 61)⟩,⟨⟨Z308,Z4048,Z308,Z308⟩,Z1167,Z2029,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z513,Z4122,Z513,Z513⟩,(R u82 Z1328 82),Z2229,Z3618⟩,⟨Z724,Z1504,(R Z2537 u117 117),Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),(R u98 Z1837 98),Z3010⟩,⟨⟨Z336,Z4065,Z336,Z336⟩,Z1200,Z2055,Z3351⟩,⟨⟨Z545,Z4150,Z545,Z545⟩,(R u123 Z1382 123),Z2259,Z3683⟩,⟨(R u80 Z810 80),Z1542,(R (R Z2620 u55 55) u59 59),Z3909⟩⟩,⟨⟨⟨Z174,Z4014,Z174,Z174⟩,Z1052,(R u34 Z1922 34),Z3071⟩,⟨⟨(R u80 Z384 80),Z4082,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1227,Z2117,Z3465⟩,⟨⟨(R u80 Z610 80),Z4166,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1423,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3760⟩,⟨(R u80 Z826 80),(R u34 (R u1 Z1666 1) 34),Z2693,Z3929⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1108 82),Z1988,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1285,Z2166,Z3553⟩,⟨Z658,Z1445,(R u109 Z2364 109),Z3826⟩,⟨(R u82 Z906 82),Z1746,(R (R Z2880 u55 55) u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3976 u117 117),(R u1 Z90 1),(R u1 Z90 1)⟩,Z963,(R u34 Z1802 34),Z2948⟩,⟨⟨Z315,Z4052,Z315,Z315⟩,(R (R Z1179 u95 95) u119 119),Z2040,Z3319⟩,⟨⟨Z524,Z4135,Z524,Z524⟩,(R u82 Z1334 82),Z2235,Z3633⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1525,(R u34 (R u18 Z2557 18) 34),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3995,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z1852,Z3017⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,Z1212,Z2064,Z3395⟩,⟨⟨Z555,Z4154,Z555,Z555⟩,Z1395,Z2266,Z3690⟩,⟨(R u80 Z814 80),Z1552,Z2647,Z3915⟩⟩,⟨⟨⟨Z185,Z4018,Z185,Z185⟩,(R Z1072 u117 117),(R u98 Z1938 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z406,Z4091,Z406,Z406⟩,Z1233,(R u34 Z2131 34),Z3493⟩,⟨Z620,Z1428,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1692 65) 98),(R u61 Z2709 61),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4035,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4109 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1293 18),(R (R Z2193 u47 47) u59 59),Z3566⟩,⟨(R u109 Z664 109),(R u61 Z1466 61),Z2381,Z3831⟩,⟨(R u82 Z912 82),Z1764,Z2897,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,Z1778,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z295 u66 66),Z4041,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2016,Z3220⟩,⟨⟨Z471,Z4115,Z471,Z471⟩,(R u18 Z1306 18),Z2211,Z3579⟩,⟨Z678,(R (R Z1495 u95 95) u125 125),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3849⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3981,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),(R u34 Z1814 34),Z2969⟩,⟨⟨Z329,Z4058,Z329,Z329⟩,Z1187,Z2045,Z3327⟩,⟨⟨Z531,Z4140,Z531,Z531⟩,(R (R Z1363 u31 31) u59 59),Z2252,Z3642⟩,⟨(R (R Z776 u95 95) u111 111),Z1532,(R u98 (R u82 Z2586 82) 98),Z3901⟩⟩,⟨⟨⟨Z146,(R Z4007 u117 117),Z146,Z146⟩,(R u82 Z1012 82),(R u109 Z1887 109),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z349,Z4075,Z349,Z349⟩,Z1217,(R u109 Z2091 109),Z3437⟩,⟨⟨Z563,(R Z4159 u117 117),Z563,Z563⟩,Z1403,Z2272,Z3719⟩,⟨(R u80 Z819 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2670,Z3922⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4023,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1082 18),(R u98 Z1950 98),(R u123 Z3100 123)⟩,⟨⟨(R u1 Z420 1),Z4096,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1262,(R u98 Z2148 98),Z3506⟩,⟨(R u109 Z648 109),Z1437,(R Z2354 u45 45),Z3791⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1731 98),Z2778,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3968,(R u65 Z29 65),(R u65 Z29 65)⟩,Z940,Z1789,(R u61 Z2917 61)⟩,⟨⟨Z300,(R Z4045 u117 117),Z300,Z300⟩,Z1156,Z2025,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),(R Z4119 u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1322 82),Z2224,Z3615⟩,⟨(R u80 Z701 80),(R (R Z1499 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z982 18),(R u98 Z1828 98),Z2998⟩,⟨⟨Z333,Z4062,Z333,Z333⟩,Z1196,Z2052,Z3337⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,Z1369,Z2256,Z3661⟩,⟨(R u80 Z807 80),Z1536,(R (R Z2615 u55 55) u59 59),Z3905⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4011,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1039,(R u34 Z1910 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R Z374 u16 16),Z4079,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1224,(R u109 Z2103 109),Z3460⟩,⟨⟨(R Z588 u16 16),Z4163,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1413,(R u109 Z2309 109),Z3745⟩,⟨(R u80 Z823 80),(R (R Z1654 u95 95) u128 128),Z2690,Z3926⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4028,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1095 18),(R (R Z1982 u47 47) u55 55),Z3112⟩,⟨⟨(R u1 Z426 1),Z4100,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,(R u98 Z2157 98),Z3540⟩,⟨(R u109 Z654 109),Z1442,(R u109 Z2361 109),Z3813⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),(R Z2802 u117 117),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3973,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z951,Z1796,(R u61 Z2931 61)⟩,⟨⟨Z309,Z4049,Z309,Z309⟩,(R Z1176 u95 95),Z2031,(R Z3228 u125 125)⟩,⟨⟨Z518,Z4123,Z518,Z518⟩,(R u82 Z1329 82),Z2230,Z3619⟩,⟨Z735,Z1512,Z2538,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z986 18),(R u98 Z1839 98),Z3013⟩,⟨⟨Z340,Z4066,Z340,Z340⟩,Z1202,Z2056,Z3352⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,(R u123 Z1383 123),Z2261,Z3684⟩,⟨(R u80 Z811 80),Z1545,Z2630,Z3912⟩⟩,⟨⟨⟨Z175,Z4015,Z175,Z175⟩,Z1057,(R u98 Z1932 98),Z3086⟩,⟨⟨(R u80 Z387 80),Z4085,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1228,(R u34 Z2122 34),Z3467⟩,⟨⟨Z615,Z4167,Z615,Z615⟩,Z1425,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3761⟩,⟨(R u80 Z827 80),(R u34 (R u1 Z1668 1) 34),Z2697,Z3931⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z1997,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u65 Z443 65),Z4105,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1287,Z2170,Z3559⟩,⟨(R u109 Z659 109),Z1447,(R u109 Z2365 109),Z3828⟩,⟨(R u82 Z907 82),Z1751,(R (R Z2881 u55 55) u64 64),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3977,(R u1 Z91 1),(R u1 Z91 1)⟩,Z964,(R u34 Z1803 34),(R u123 Z2954 123)⟩,⟨⟨Z317,Z4053,Z317,Z317⟩,(R (R Z1180 u95 95) u119 119),Z2041,Z3321⟩,⟨⟨Z525,(R Z4136 u117 117),Z525,Z525⟩,Z1337,Z2236,Z3635⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1527,(R u34 (R u18 Z2560 18) 34),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3996,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),Z1855,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z344,Z4071,Z344,Z344⟩,Z1213,Z2067,Z3397⟩,⟨⟨Z556,Z4155,Z556,Z556⟩,Z1398,Z2267,Z3697⟩,⟨(R u80 Z815 80),Z1606,Z2652,Z3916⟩⟩,⟨⟨⟨Z186,Z4019,Z186,Z186⟩,(R Z1074 u117 117),(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4092,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1234,(R u34 Z2134 34),Z3495⟩,⟨Z621,Z1430,Z2329,Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1694 65) 98),(R u61 Z2717 61),Z3936⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),(R (R Z2009 u111 111) u119 119),Z3177⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),(R (R Z2195 u47 47) u59 59),Z3572⟩,⟨Z665,Z1478,Z2435,Z3832⟩,⟨(R u82 Z914 82),Z1768,Z2898,Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
