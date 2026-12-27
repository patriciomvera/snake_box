import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133056342933606) (lf 90119) (lf 90119)) (lf 15637749927) (lf 63228026216531) (lf 139104597410012)) (node (lf 25840603750407) (lf 132503030849681) (lf 120960977617098) (lf 3457327)) (node (lf 963853893275631750) (lf 103916399648923) (lf 57731273482311) (lf 3457387)) (node (lf 10551960966121102950414) (lf 127007486173319) (lf 16175177905) (lf 105563585773596))) (node (node (lf 13355786375) (lf 129204361715851) (lf 6241820755) (lf 8657969249)) (node (lf 10035244966473436872712) (lf 133602810945683) (lf 68725987057741) (lf 3350935)) (node (lf 32437673631771) (lf 68723570810909) (lf 66527500754985) (lf 3252619)) (node (lf 53328528793625) (lf 129207314800843) (lf 134156727894194) (lf 105564793733166))) (node (node (lf 2885902347) (lf 12685025453) (lf 12617996332616565440534) (lf 3293453)) (node (lf 10403094675) (lf 12685058197) (lf 139103322218701) (lf 3408207)) (node (lf 102814874558611) (lf 139100905906333) (lf 1630361895557480490) (lf 3408255)) (node (lf 123708011454623) (lf 13758980237) (lf 139104933028053) (lf 113262180548666))) (node (node (lf 9887797121270329483274) (lf 35737416622125) (lf 16711852185) (lf 3473695)) (node (lf 954862087519248530) (lf 106115288604825) (lf 6375989279) (lf 3440993)) (node (lf 86322065875085) (lf 12953559225) (lf 132507057873101) (lf 128652524994576)) (node (lf 1324083581899038726) (lf 13893214353) (lf 66528440393785) (lf 126457662455886)))) (node (node (node (node (lf 1204359) (lf 136355683172466) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 120410953392339) (lf 1139544861982818492)) (node (lf 87420906365067) (lf 106114751733905) (lf 120410617757850) (lf 3162419)) (node (lf 10330428900450345598996) (lf 846779546229620890) (lf 13208400238713586335814) (lf 3342701)) (node (lf 88521357582479) (lf 126458200121478) (lf 65428794531923) (lf 128653330300956))) (node (node (lf 11208417415) (lf 1053944578930204810) (lf 14832804051) (lf 3187075)) (node (lf 97316510998665) (lf 3825639475) (lf 105180088500219139439820828) (lf 3473729)) (node (lf 32437673615379) (lf 139101174472891) (lf 13282196222757367775272) (lf 3424633)) (node (lf 18143888220177) (lf 981897982156300426) (lf 68727597867123) (lf 1572928))) (node (node (lf 10403029131) (lf 15906218125) (lf 14430134423) (lf 3211543)) (node (lf 14161207443) (lf 35737953542169) (lf 139103053652125) (lf 3342675)) (node (lf 120409073885339) (lf 1581231) (lf 129758144315562) (lf 3539327)) (node (lf 123705863938193) (lf 15906611405) (lf 1117027414004367540) (lf 128655343566906))) (node (node (lf 112710479126669) (lf 35737416622097) (lf 136353804877976) (lf 3195173)) (node (lf 17044108140551) (lf 864792845361676440) (lf 12987084341976450695200) (lf 3539297)) (node (lf 121508719730837) (lf 869298094524989600) (lf 139104396091597) (lf 85772107743256)) (node (lf 127005338427527) (lf 16175079629) (lf 13872528070710259515448) (lf 126458199326806)))) (node (node (node (lf 2617319431) (lf 58827831894059) (lf 133605361377491) (lf 210015311806558)) (node (lf 113810124955787) (lf 8855301943827497320616) (lf 68725987057755) (lf 3178809)) (node (lf 10268893321) (lf 35738222026781) (lf 127558852821190) (lf 3457393)) (node (lf 720663361889681550) (lf 58829979639883) (lf 65428660052019) (lf 1294366))) (node (node (lf 92918464454791) (lf 7315234859) (lf 2007253) (lf 3293443)) (node (lf 1204243) (lf 7852204085) (lf 123709890977949) (lf 3178821)) (node (lf 50031738740763) (lf 139100906021037) (lf 136905372803241) (lf 3219847)) (node (lf 53328528777233) (lf 6241755211) (lf 68727597867093) (lf 1835104))) (node (node (lf 11476787339) (lf 1360113478899417126) (lf 15101255893) (lf 3522841)) (node (lf 7748434236364146507923) (lf 66524816023593) (lf 6510338135) (lf 3359067)) (node (lf 120409073868947) (lf 1433759) (lf 68727060930667) (lf 95667175669776)) (node (lf 160532187676712) (lf 1504253957890457614) (lf 8121147495) (lf 138550948364346))) (node (node (lf 1171471) (lf 62126769446957) (lf 51133398278171) (lf 3326245)) (node (lf 10256524826167014998022) (lf 1414163272303001642) (lf 1859683) (lf 3424615)) (node (lf 8117414157133615939724) (lf 1736908) (lf 1135037413930401964) (lf 105563317338136)) (node (lf 3288670247) (lf 131956429406412) (lf 16712016057) (lf 131956025983066)))) (node (node (node (lf 2617434119) (lf 10994736881380184383498) (lf 981902380739747986) (lf 8658067521)) (node (lf 7600842271574581174410) (lf 63225878437907) (lf 68725718605901) (lf 3473723)) (node (lf 6789122479188201341064) (lf 68723570860061) (lf 1908841) (lf 3391859)) (node (lf 35736342749213) (lf 120410416455883) (lf 134706483716307) (lf 119857371365406))) (node (node (lf 1812045835) (lf 7315234829) (lf 47834326425623) (lf 3514795)) (node (lf 3422740499) (lf 12685058227) (lf 121510733389981) (lf 3293509)) (node (lf 87421711769747) (lf 106115557073053) (lf 59930564976683) (lf 3473789)) (node (lf 53330676293649) (lf 7315496973) (lf 136905641320661) (lf 1982578))) (node (node (lf 13624500363) (lf 11745452175) (lf 15101255833) (lf 3522845)) (node (lf 117108525670547) (lf 11511308765289616048152) (lf 6376087631) (lf 3244381)) (node (lf 51131384602653) (lf 35737953509409) (lf 68727060930605) (lf 113259361976336)) (node (lf 12081004712) (lf 113813078204559) (lf 7986798679) (lf 136352327729216))) (node (node (lf 43432789811215) (lf 91882494582086001678942224) (lf 12765570287955624935450) (lf 3244331)) (node (lf 118208171548823) (lf 12685107379) (lf 15705358563) (lf 3309929)) (node (lf 18144022454287) (lf 47834057990151) (lf 1657395039200706664) (lf 136349643374616)) (node (lf 7046897705) (lf 131956429389968) (lf 14020102025498824900668) (lf 131956428636256))))) (node (node (node (node (node (lf 155655) (lf 136354877866086) (lf 155655) (lf 155655)) (lf 12416589993) (lf 50033618214931) (lf 139104597409980)) (node (lf 43432789794823) (lf 106114751766673) (lf 990912328639266970) (lf 3506479)) (node (lf 963857191810515078) (lf 12550824107) (lf 65427989127239) (lf 3506539)) (node (lf 10551960965571011592206) (lf 127008023044231) (lf 16175145137) (lf 119857237147676))) (node (node (lf 10134610055) (lf 129205167022219) (lf 7852499029) (lf 8657969217)) (node (lf 9731956877) (lf 133603213598867) (lf 68725987057693) (lf 3375425)) (node (lf 50029859676187) (lf 68723570745373) (lf 66528037642313) (lf 3342711)) (node (lf 35736342749201) (lf 120410416439435) (lf 134156727763122) (lf 131953073193006))) (node (node (lf 5033385995) (lf 15906250925) (lf 12618104422856248672278) (lf 3244303)) (node (lf 14161191059) (lf 16443220149) (lf 123709890863261) (lf 3457359)) (node (lf 120407060603027) (lf 7084401006900703232156) (lf 130307900334251) (lf 3441023)) (node (lf 88521223381137) (lf 1810637) (lf 139104933028021) (lf 119859250413626))) (node (node (lf 9887797121271134789642) (lf 62125695688749) (lf 16711950489) (lf 3490079)) (node (lf 1237015) (lf 136902151184553) (lf 1843297) (lf 3473761)) (node (lf 103914386186389) (lf 12953559217) (lf 132507057873069) (lf 131951059927056)) (node (lf 1324114368224616454) (lf 16175079631) (lf 66528440295481) (lf 131955220676686)))) (node (node (node (lf 1204363) (lf 1400875) (lf 133605092925651) (lf 1056887)) (node (lf 87420906365063) (lf 132504104607913) (lf 1810525) (lf 3277107)) (node (lf 10330428900450345598984) (lf 1548349) (lf 13208400238713586335782) (lf 3285391)) (node (lf 10805829783) (lf 7047028807) (lf 65428794531891) (lf 131951865233436))) (node (node (lf 13355901063) (lf 1417261) (lf 16443416787) (lf 3195139)) (node (lf 11879456909) (lf 4094074931) (lf 123709890978005) (lf 3506497)) (node (lf 50029859659795) (lf 103916399665309) (lf 136905372803303) (lf 3449251)) (node (lf 35736342732825) (lf 1053955576194228362) (lf 66528306159669) (lf 1687630))) (node (node (lf 11476770955) (lf 1433647) (lf 14430036119) (lf 3277079)) (node (lf 12013756563) (lf 66524816023605) (lf 8265136760400524181660) (lf 3359063)) (node (lf 120407194820755) (lf 1581215) (lf 1062978719843958954) (lf 83572547584016)) (node (lf 123708011454621) (lf 15906480269) (lf 1135041812513849524) (lf 131953878499386))) (node (node (lf 112711552966797) (lf 62126769446959) (lf 136354475966616) (lf 3227941)) (node (lf 47830836387863) (lf 1116998273120764072) (lf 1585337444088922144) (lf 3162467)) (node (lf 6936696433977169445004) (lf 696397) (lf 139104396091565) (lf 86871619387416)) (node (lf 95668787273862) (lf 15101173905) (lf 13872528070710259417144) (lf 136353804124246)))) (node (node (node (lf 1543626759) (lf 58827026554891) (lf 120410953375891) (lf 8658067577)) (node (lf 113811198697611) (lf 8855234388183685070992) (lf 53332555816989) (lf 3211577)) (node (lf 12416393367) (lf 68723839311931) (lf 127558852821158) (lf 3482023)) (node (lf 1318945) (lf 50033081278475) (lf 13651122103080490647634) (lf 102265185058846))) (node (node (lf 92919001391241) (lf 4094042157) (lf 1745045) (lf 3326211)) (node (lf 1812111379) (lf 4094074901) (lf 139103053766869) (lf 3195205)) (node (lf 50031738707987) (lf 139100906021021) (lf 136355549880550) (lf 3375485)) (node (lf 53330676293661) (lf 7315497035) (lf 68727597867061) (lf 1884262))) (node (node (lf 13624270987) (lf 1360113478899417102) (lf 16711868629) (lf 3244315)) (node (lf 1220629) (lf 66524816023577) (lf 6510338127) (lf 3391835)) (node (lf 120409073868939) (lf 105565599940766) (lf 62129722712109) (lf 1179664)) (node (lf 1417385) (lf 1504253957890424846) (lf 8121147479) (lf 123158187999296))) (node (node (lf 17043571204107) (lf 35737416572945) (lf 50033349713947) (lf 3162407)) (node (lf 10256777027746147745798) (lf 1414163272303001626) (lf 63229100089443) (lf 3457383)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1135039063399170220) (lf 126454038577176)) (node (lf 3825541159) (lf 123159128408208) (lf 136905574121656) (lf 136354072559706)))) (node (node (node (lf 4764917767) (lf 129204361732267) (lf 1089988771796639890) (lf 8658034801)) (node (lf 7600842271574581174406) (lf 1378133375302656018) (lf 51133398229021) (lf 3506491)) (node (lf 1269787) (lf 68723839311925) (lf 66528037642343) (lf 3424627)) (node (lf 53328528793629) (lf 129206509478091) (lf 134706483716275) (lf 123155906297886))) (node (node (lf 1812062219) (lf 11879686315) (lf 65426781003799) (lf 3547567)) (node (lf 3422773267) (lf 12148170901) (lf 139103053766813) (lf 3342661)) (node (lf 87421711769739) (lf 139101174472877) (lf 1630362445917470794) (lf 3539325)) (node (lf 88521357631641) (lf 1679563) (lf 136905641320629) (lf 2031736))) (node (node (lf 1155085) (lf 11745419407) (lf 16711868569) (lf 3359007)) (node (lf 99516339658901) (lf 106115288703129) (lf 6376087583) (lf 3318163)) (node (lf 85835946946058649289785356) (lf 11806492703664571351072) (lf 13429734148749316948012) (lf 119856431841296)) (node (lf 1368103) (lf 113813011087502) (lf 13798705064518622167126) (lf 138551351017536))) (node (node (lf 43433863553039) (lf 132503030849709) (lf 12765570287405265141786) (lf 3309867)) (node (lf 118208171532435) (lf 12685107371) (lf 16242229475) (lf 3342697)) (node (lf 17044242358287) (lf 56630687883271) (lf 13577380161132188991536) (lf 86871887822876)) (node (lf 11879653543) (lf 1728595) (lf 14020102025498824769596) (lf 136354475212896))))) (node (node (node (node (node (lf 141838208024582) (lf 136355146301546) (lf 141838208024582) (lf 141838208024582)) (lf 15637815465) (lf 63227757748243) (lf 139104597278908)) (node (lf 43433863667727) (lf 132504104607917) (lf 120960977617050) (lf 3522863)) (node (lf 1253401) (lf 12550824091) (lf 65427989127207) (lf 3539307)) (node (lf 88521357615247) (lf 117661570228358) (lf 132506990739632) (lf 123155772080156))) (node (node (lf 11208351879) (lf 837765199746654346) (lf 7852433429) (lf 8657838145)) (node (lf 9731956873) (lf 102266662445202) (lf 68725718556701) (lf 3408193)) (node (lf 32437539397643) (lf 95509714830349899516968988) (lf 66528037642281) (lf 3375481)) (node (lf 53328528793617) (lf 129206509461643) (lf 133605831098546) (lf 136351119769646))) (node (node (lf 5033517067) (lf 12684992653) (lf 12618104422856248573974) (lf 3457297)) (node (lf 10403111059) (lf 16443154581) (lf 139103322218653) (lf 3490127)) (node (lf 102814874558603) (lf 9298023808194401697964) (lf 129758144512202) (lf 3473791)) (node (lf 106113677893785) (lf 1941709) (lf 139104664330421) (lf 123157785346106))) (node (node (lf 86321394720907) (lf 35737416622121) (lf 136354475983060) (lf 3522847)) (node (lf 17044108140563) (lf 136902151184537) (lf 1585337444088922204) (lf 3490145)) (node (lf 103914386186381) (lf 12953526449) (lf 139104127639757) (lf 136349106503696)) (node (lf 127005338443943) (lf 15101190289) (lf 13872528070710259515496) (lf 138552290541646)))) (node (node (node (lf 9799024774) (lf 58827026571307) (lf 118211795902611) (lf 1056863)) (node (lf 113810124972175) (lf 132503030800529) (lf 53332555817045) (lf 3309875)) (node (lf 84122774184073) (lf 35738222026805) (lf 13208400238713586106406) (lf 3375473)) (node (lf 87421577519247) (lf 1663051) (lf 65428660183123) (lf 136349911810076))) (node (node (lf 13356032135) (lf 3288703019) (lf 14295916693) (lf 3227907)) (node (lf 11879587985) (lf 7852171315) (lf 123709890977997) (lf 3522881)) (node (lf 32437673615371) (lf 139100906021045) (lf 132506789404841) (lf 3473785)) (node (lf 53328528777241) (lf 1053962173263995018) (lf 68727329415253) (lf 1753174))) (node (node (lf 13624254603) (lf 26941189349391) (lf 118211661586583) (lf 3375385)) (node (lf 14161240211) (lf 66524279119897) (lf 9298167940976408625308) (lf 3424599)) (node (lf 120407194820747) (lf 1532079) (lf 129207784521898) (lf 85771570872336)) (node (lf 8265006124671624773784) (lf 1695823) (lf 1135043461982617780) (lf 133053390143546))) (node (node (lf 918828891648401546) (lf 62125695688721) (lf 1794139) (lf 3260709)) (node (lf 47830836371475) (lf 1531963) (lf 1843421) (lf 3260771)) (node (lf 8117288054694580748428) (lf 178126521466952) (lf 139104127393965) (lf 1245208)) (node (lf 126455112851590) (lf 16174915729) (lf 16712114409) (lf 123159932829786)))) (node (node (node (lf 2617368583) (lf 58827831861259) (lf 133605092909203) (lf 8658067569)) (node (lf 113810124955783) (lf 1466419) (lf 68725718605909) (lf 3359035)) (node (lf 101715094446217) (lf 68723570860085) (lf 127558852591782) (lf 3506545)) (node (lf 18144022470681) (lf 58829979607051) (lf 13651122103080490647602) (lf 105563719991326))) (node (node (lf 92368641532038) (lf 7315267629) (lf 16443482325) (lf 3350935)) (node (lf 3422724115) (lf 7852236853) (lf 121510733455517) (lf 3227973)) (node (lf 50031738707979) (lf 106115557138589) (lf 136355549880488) (lf 3391869)) (node (lf 35736342700049) (lf 7315628109) (lf 13724918087124272185396) (lf 1917034))) (node (node (lf 11476885643) (lf 1360113478899384334) (lf 14430150809) (lf 3375389)) (node (lf 86321931657363) (lf 66524279021593) (lf 6510338079) (lf 3490139)) (node (lf 6862900449933387776138) (lf 1581121) (lf 68726792478765) (lf 102264245534736)) (node (lf 1482921) (lf 12322848423038629232654) (lf 7986896999) (lf 126456722931776))) (node (node (lf 17043571204103) (lf 62126769446953) (lf 12765570287955625001034) (lf 3211559)) (node (lf 87421443301523) (lf 1414163272302936090) (lf 194620672491619) (lf 3178857)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 1974385) (lf 128653061865496)) (node (lf 3825606697) (lf 131955221430416) (lf 2072701) (lf 138553095848026)))) (node (node (node (lf 4765048839) (lf 129205167038635) (lf 1089990970819895442) (lf 8658034785)) (node (lf 1187857) (lf 1378164161628233746) (lf 68725718605853) (lf 3522875)) (node (lf 17044376608787) (lf 68723839311917) (lf 62129454243913) (lf 3342709)) (node (lf 18144022437905) (lf 129207314784459) (lf 134706483585203) (lf 128653464518686))) (node (node (lf 2885804043) (lf 12684992683) (lf 65426780905495) (lf 3383707)) (node (lf 5570256915) (lf 16443154611) (lf 139103322218709) (lf 3342667)) (node (lf 102815008792731) (lf 139101174472861) (lf 1630362445917470762) (lf 3359103)) (node (lf 88521357631633) (lf 14832738507) (lf 139104664576213) (lf 2064508))) (node (node (lf 15944059559947) (lf 792729753094504590) (lf 16711950549) (lf 3408159)) (node (lf 117108525703317) (lf 136902151184565) (lf 6376054863) (lf 3375457)) (node (lf 85837127663781805736280084) (lf 11806492703664571285536) (lf 13429788193594314162220) (lf 123154966773776)) (node (lf 56628003282983) (lf 15101190349) (lf 2039929) (lf 119860592590926))) (node (node (lf 25840603750411) (lf 132503030849705) (lf 121510733439131) (lf 3359023)) (node (lf 118208171532423) (lf 12685107355) (lf 16242262243) (lf 3359083)) (node (lf 10551960966121102983190) (lf 127008023109831) (lf 1657395039200706608) (lf 1277980)) (node (lf 12416524455) (lf 50033618231379) (lf 14020102025498287898684) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 138554572243056) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 12470512453668838203410) (lf 139104060407996)) (node (lf 81605370723237347941498886) (lf 132503030833297) (lf 120960977551514) (lf 3211569)) (node (lf 31337759301653) (lf 12550758555) (lf 65427854647335) (lf 3244397)) (node (lf 10805829787) (lf 126457663250566) (lf 1990771) (lf 126454307012636))) (node (node (lf 13355835527) (lf 1053937981860438154) (lf 1745107) (lf 3162371)) (node (lf 11879456911) (lf 1482805) (lf 68725718491165) (lf 3440961)) (node (lf 50031738724379) (lf 106115557187741) (lf 13282160193960348811304) (lf 3408249)) (node (lf 53330676293663) (lf 129207314768011) (lf 2007157) (lf 1523770))) (node (node (lf 9597722763) (lf 15906349229) (lf 14430134471) (lf 3490065)) (node (lf 12013723795) (lf 1515577) (lf 139103053717661) (lf 3539279)) (node (lf 120407060603019) (lf 1581243) (lf 129758144512170) (lf 3506559)) (node (lf 106113677893777) (lf 1679501) (lf 1135043461982863540) (lf 126456320278586))) (node (node (lf 95118293082253) (lf 62125695688745) (lf 123159665344664) (lf 3178789)) (node (lf 47830433718291) (lf 136901614182553) (lf 12987084341976450695200) (lf 3514795)) (node (lf 103914386137229) (lf 12953460897) (lf 139104127639725) (lf 138548129792016)) (node (lf 127004935774343) (lf 16174932113) (lf 113643749955258445950943288) (lf 123159664394326)))) (node (node (node (lf 1006706695) (lf 58827831877675) (lf 133605361361107) (lf 974943)) (node (lf 113811198713999) (lf 132504104607889) (lf 53332555817037) (lf 3326259)) (node (lf 10268893333) (lf 35738222026797) (lf 13208400238163494748198) (lf 3408241)) (node (lf 10671546511) (lf 50033081294923) (lf 65428660183091) (lf 138548935098396))) (node (node (lf 84122371432583) (lf 4094009387) (lf 1810645) (lf 3285391)) (node (lf 6493974569610265067656) (lf 4094107701) (lf 139103322218715) (lf 3547567)) (node (lf 50029859659787) (lf 103916399599773) (lf 136904835915945) (lf 3187075)) (node (lf 35736342732817) (lf 1679437) (lf 68727329415221) (lf 1785946))) (node (node (lf 10403045515) (lf 26941189316623) (lf 118211594469526) (lf 3424537)) (node (lf 14161436819) (lf 35737953443865) (lf 6510338139) (lf 3490135)) (node (lf 120409073901723) (lf 1532063) (lf 1941613) (lf 86871082516496)) (node (lf 8265006124671624773776) (lf 1504253957890457670) (lf 8121147507) (lf 136351925076026))) (node (node (lf 918828892453707914) (lf 35737416605713) (lf 51133398278219) (lf 3309861)) (node (lf 47830836371463) (lf 33539064422427) (lf 1843361) (lf 3309923)) (node (lf 8117414157133615939732) (lf 1745101) (lf 1080994218401956012) (lf 102264782405656)) (node (lf 1384489) (lf 16175079569) (lf 136905641238713) (lf 126458467762266)))) (node (node (node (lf 4764852231) (lf 10994736874783114616842) (lf 133605361344659) (lf 8658067553)) (node (lf 113811198697607) (lf 63225878454323) (lf 51133398294557) (lf 3391803)) (node (lf 12416393365) (lf 68723570860077) (lf 127008761233574) (lf 3539313)) (node (lf 18144022470673) (lf 12175328519691929477130) (lf 13651122103080490516530) (lf 113260301500446))) (node (node (lf 92369178402950) (lf 7315365933) (lf 1761367) (lf 3482023)) (node (lf 1812127763) (lf 12416622771) (lf 139103053766861) (lf 3260741)) (node (lf 85232590957988797898440714) (lf 139101174472885) (lf 1925227) (lf 3416479)) (node (lf 53330676293657) (lf 6241755149) (lf 139104933028083) (lf 1966192))) (node (node (lf 13624369291) (lf 1360112928808026126) (lf 16711950551) (lf 3391773)) (node (lf 99516339626131) (lf 11511056563710483300376) (lf 6376087639) (lf 3539291)) (node (lf 1286173) (lf 35738222010417) (lf 68727060930637) (lf 105562780467216)) (node (lf 1482925) (lf 13893165199) (lf 7986896983) (lf 131954281152576))) (node (node (lf 25840603766799) (lf 62126769446929) (lf 12765570287955625000986) (lf 3162411)) (node (lf 87421443301511) (lf 1414162721943142426) (lf 133606435250403) (lf 3260777)) (node (lf 1302559) (lf 56630687948871) (lf 62129722695729) (lf 131951596797976)) (node (lf 3288670217) (lf 131956429406352) (lf 68726792364093) (lf 128657893703776)))) (node (node (node (lf 11208302727) (lf 129205167055019) (lf 1744981) (lf 8658034753)) (node (lf 10035244966473436872716) (lf 133603213615283) (lf 68725987057749) (lf 3309885)) (node (lf 17044376608779) (lf 68723839311901) (lf 66527500755017) (lf 3211639)) (node (lf 35736342749209) (lf 120410282221707) (lf 134156727894226) (lf 1425454))) (node (node (lf 5033287691) (lf 15906218155) (lf 12618104422856248672326) (lf 3178765)) (node (lf 5570453523) (lf 12685090997) (lf 123709890928797) (lf 3359055)) (node (lf 120407194837147) (lf 139100905971869) (lf 1630362445917274154) (lf 3383707)) (node (lf 123705863954589) (lf 15906480331) (lf 139104664576181) (lf 105565599039546))) (node (node (lf 24740957921293) (lf 1450033) (lf 15101239449) (lf 3440927)) (node (lf 954862087250813074) (lf 136901614280857) (lf 6376054815) (lf 3408225)) (node (lf 85837127663781805736280076) (lf 11806492703664302850080) (lf 139104396091627) (lf 126453501706256)) (node (lf 56628003266567) (lf 16174932173) (lf 66528440393833) (lf 123159127523406))) (node (node (lf 43432789794827) (lf 132504104607919) (lf 120410684874907) (lf 3408175)) (node (lf 711652314142883974) (lf 103916399648939) (lf 1892455) (lf 3391851)) (node (lf 10551960966121102983182) (lf 118211393151111) (lf 1657395039200673840) (lf 102265050841116)) (node (lf 11342766217) (lf 63227757764691) (lf 139104664527037) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8613682770f41 0x1e843a8826b0ead 0x1e8626983ce8ea3 0x14223f5c5d90fd5) (w 0x1dc129480b8ba2 0x196e39f865a901b 0x146c3d9480f8d46 0x204e39f86a29023)) (q (w 0x5f240ac80f06b9 0x18ec35648178262 0xd7c31c86aa8d5b 0x1cac39448198cc6) (w 0xd7a40ec6a71037 0x13dc288481f84ee 0x208e39f867c9043 0x13ac394872b0dc1))) (q (q (w 0x69c26a84ea8e53 0x146c2e885e4904b 0x1fbc09887c6904f 0x20ae32d86dc9053) (w 0x1cf4308482d8302 0x1cfc36e463d8c7a 0x20c639f873c905f 0x13ac419c6110dba)) (q (w 0x1a5639f8694906b 0x18dc37948378dba 0x1c92287c50f0de7 0x209c30888319062) (w 0x204c33e48278ba2 0x20e61d084808cfb 0xdc241dc2010a69 0x1cfc386483d8776)))) (q (q (q (w 0xdc2420c73d107f 0x18ec332484387c2 0x191e3738646908b 0xd7a423c8230e19) (w 0x1d1c308484984d6 0x184431d87488e8f 0x1c4c33046658cca 0xc443c5484b8d02)) (q (w 0x17442e987e8909b 0x1fa43f588028fd3 0x1fae098817e8fd3 0x174c3dd484f834e) (w 0xf6a429c7ad10a3 0x17443d94855907a 0x84412948578f76 0x69c0d1875c90b3))) (q (q (w 0x2176151800c90b7 0x199c344c72f0d11 0xda42fc1d1053a 0xadc152401f803e) (w 0x218634a86a2856f 0x19b6317866d03a1 0x1214431c4271079 0x1c8435a4865890e)) (q (w 0x12a6254836d0db2 0x60235ac5b70b45 0xdb236cc35d101e 0x762317c62f0d6e) (w 0x1cdc36f42db85b6 0x1b9c37246b78e6a 0x13a4434c6ab10cf 0x1b0e38986c290d7))))) (q (q (q (q (w 0x1a0c362c6e70d89 0x21be19b81d890db 0x1a92438c82b09d1 0x32439c7350e6e) (w 0x1b4243ac141028a 0x21de36e86d18e7e 0x1a5a43cc6390d35 0x21f632e887b8e6e)) (q (w 0x1cca43cc8790da9 0x21ac1ae487f8da2 0x4e409d800c9103 0xdb431a86ba9107) (w 0x12f41b848858ce2 0x12b41b848878982 0x1d0e3a186109113 0x117c445c3dd06e1))) (q (q (w 0xb6e17082da911b 0x223e25b8399090d 0x2192448c45506e1 0x18dc3404893895e) (w 0x225635482550d03 0x1eba44bc0910019 0x534006489989ae 0x20742f4489b8296)) (q (w 0x1ec426787ae913b 0x228614a82f2913f 0x228e257883d0901 0x197c366c72b0d99) (w 0x1b2a452c4450cbf 0x18ec34246cb8e7e 0x229e23188528d0b 0x1b72454c4b706e1)))) (q (q (q (w 0x1cdc39a48ab8d96 0x198e31c8662915b 0x1f9e3f385d30ff5 0x18e631c86e509d1) (w 0xdb23fdc88d0f55 0x116445348af8d62 0x74431a8670914f 0x19c61d184868c6b)) (q (w 0xf6a334c66903a1 0xd3c3d3444d889a 0x87e10f85489163 0x151a459c5b70b41) (w 0x22541ae48b589ee 0x22de26884e8912b 0x1b7445cc73f0d7d 0x22f639b86d29177))) (q (q (w 0xf4c45fc6c30cc1 0x79429685149183 0x1eec30e87b09187 0x1ec431287a8918b) (w 0x23264528180918f 0x1e3a465c3a30901 0x1cf2466c3130622 0x204e308835d1026)) (q (w 0xc443c348cf863e 0x20640c048d18f8e 0x95442581809033 0x2356332818091a7) (w 0x235e1ed83bb07f1 0x15fc46cc6370e21 0x8f4123854891b7 0x237e1e2857291bb)))))) (q (q (q (q (q (w 0x1ec2470c02b0019 0x1cfc37e48e389a2 0xc6410882f48dfb 0x2396134835e8e7f) (w 0xeb238dc72b0e35 0xf142b848e78776 0xbaa474c5850ae3 0x1eb2175c1d303ae)) (q (w 0x25400648e391c6 0x1ec426a879091d7 0x225e04a889691db 0x1eaa477c7250bd5) (w 0x1cbc31348f189a6 0x744002866711e7 0x836106821311eb 0x95a109c7370e31))) (q (q (w 0x10cc07047198422 0x94c33e835c81c3 0x18a4313800491ef 0x18a6456870e8c4f) (w 0xf6a387c5a90b2d 0x1cdc33f48f98712 0x218417a46978d2e 0x1834189835b10c3)) (q (w 0x1f3c10887a491f7 0x23c647887b08f4b 0x1a7247ec14f0909 0x1a54399463b8c76) (w 0x23fe1d083da8d3b 0x151a480c51b0bd5 0x20fc35f49038abe 0x1c4431b86a88d7f)))) (q (q (q (w 0x1c4618586048c6f 0x157c300483f8b4e 0x22a625988a8920b 0x10c42e449078902) (w 0x242e0a884849213 0x1802380c7130e01 0x1722486c6070586 0x243e30386010586)) (q (w 0xa9237fc7370dfd 0x10ac20d49118572 0x24562c0856e9227 0x3d607b80f50019) (w 0x245e185854f0c0d 0x94a48cc63b05e1 0x225c4784847908e 0x246e21a8606912f))) (q (q (w 0x207a444c4ab1111 0x9a43b1481f8c1a 0x92c13587a38f46 0x1e8e3a887a2923b) (w 0xdc248fc5510bf9 0x15442be492188a2 0x1bc639586f09247 0x1e02492c37d07b5)) (q (w 0x10bc1b849278632 0x10c41b849298786 0x24b61bf844e9257 0x14fa497c929090d) (w 0x91c2b749318e02 0x180449ac6051267 0x1eac26c87ae926f 0x1447986b09273))))) (q (q (q (q (w 0x14642f946b186da 0x1eac26e87ac91e7 0x221644281d09277 0x120249ec4310c01) (w 0x1b9c38a493f884e 0x250e21a859e9283 0x18124a2c40f090a 0x1dc3a94947895e)) (q (w 0x12124a5c79f1293 0x5f24a6c489077a 0x19724a7c4df01d6 0x21f40bf49518e6e) (w 0x254e18981a305e6 0x20c630888310bd1 0x139a4aac5cf0b52 0x22f43a048339066))) (q (q (w 0xe3c1c986b092af 0x256627b859e871f 0x253c4adc87d05e9 0x91c300495d8242) (w 0x120402b83aa92bf 0x91c0ec43ab890a 0x186418f835a92c3 0x187c44e835a92c7)) (q (w 0x25961f78752913b 0x14ea4b3c28b0b09 0x252c0c049698aa2 0x25b630584e692d7) (w 0x1b4a4b7c3130f79 0xff435846d392a2 0x117c1b849518806 0x25ce22e837092e3)))) (q (q (q (w 0x11e24bac3e906e1 0x13aa4bbc3910246 0x25ee0bf89799056 0x4840be497d80f2) (w 0x146c39485ea92ff 0x1d2c0cb87688bd7 0x26061be844e8e53 0x139a4c1c49108f1)) (q (w 0x261e23b898590ee 0x26261cd85650a89 0x7aa372c9410dc9 0x250628885170402) (w 0x262e27588bb079d 0x197e221865f0301 0x5f24bcc97902f9 0x1d0430848a5914a))) (q (q (w 0x263e11f8224931b 0x20ca4c8c4a31065 0x1cdc3a049938922 0xdb239ac6110e6a) (w 0x1ccc2fc46bb8d76 0x1cf441784e48e83 0x1b3e37386ce8e7b 0x1d22417c22310b9)) (q (w 0x184417b89958c76 0x20ae415817c932f 0x266637486ad12c5 0x24b41bf802307b5) (w 0x267618c82f29337 0x202a420c8410c21 0xb41c2480b8a36 0x2686288899f8a26))))))) (q (q (q (q (q (q (w 0x145a4d1c3810a2d 0xa9241dc5111076 0x16dc30049a585fe 0x26a609882f6934f) (w 0x26ae1ce84ad0901 0xdb24d6c13108f1 0xaf42e646b98d72 0x18422e6c59f0b4a)) (q (w 0x22ec274473d8e7a 0xe3a4d7c07907a2 0x1b521fec40307fa 0x265430844038dce) (w 0x1b9e4cc84e68dab 0x151c2a280590751 0x1b5636a82f2932b 0x16f44ccc4bd0c01))) (q (q (w 0x26ce15c81d89363 0x255e308895708ed 0x1802255c4ab1071 0x8f411249b5910e) (w 0x5fa4dcc2ff136f 0x23040bf49bb80f2 0x7fc00f48c180f2 0x7fe1aa87a2803f)) (q (w 0x23b23d1c6251049 0x136c40b4825912e 0x225e2678982902f 0x25b24c1c62109d5) (w 0x1354427496d89a2 0x26f63128880909f 0x25f24c5c4d31315 0x133c4c9497d89c2)))) (q (q (q (w 0x25e626a89789327 0x23024c3c4cf130d 0x186446748c189c2 0x17ae30e85ea919f) (w 0x12318c6310009 0x18ac00246338c66 0x1631680048c57 0x742316c66703a1)) (q (w 0x19bc0e846678cd6 0xdb6359836c83a3 0x176a335c71f0bb5 0x1d2430845db8e46) (w 0x18463a286108cdf 0x193a32bc7370cad 0x1c4c322464f8e56 0x194635786508c8b))) (q (q (w 0x1baa32cc6af0cb1 0x1cbc33946af8e5e 0x19de39786768ce7 0x19a2315c7310c55) (w 0x1cc41b646698e62 0x16390800486db 0x1bb2333c7210ccd 0x1c2c37b46b38e16)) (q (w 0x190636d86408dd7 0x1ae2318c6db0c61 0x1a8434746b98db6 0x18ce35086328d1f) (w 0x2572350c3c51229 0x6944be46db832a 0x1bde30b89928ddb 0x1b022f5c5d10bd5))))) (q (q (q (q (w 0x49c4ce470b917a 0x1c7e188835a8e27 0x15f2390c63d0d45 0x18dc2be47239082) (w 0xa1414581d88e57 0x1cc621489428e5f 0x1cde2d0842b0b49 0xf543a2c8bf02fd)) (q (w 0x245649a89988e93 0x11e249ac31d0c69 0x127409385fd10fe 0x1c044b449438632) (w 0x25f646c857c92bb 0x10624c9c0c90831 0x1cac1ae4999819e 0x267608d81708e57))) (q (q (w 0xf424dfc3fb0b45 0x1c8a3a2c0790e8a 0xeec24047238aa2 0x270e25684111383) (w 0x5f24e2c383089d 0xd6a4e3c7470cc6 0xb8c0ec49c98d5a 0xccc30249cb85ba)) (q (w 0x8fe11f8572939b 0x27462a289cf8a9a 0x274e04580890019 0x1be24eac375071d) (w 0x67432f49d78d72 0x157c4ca465f81d6 0x276e0ce894e93b3 0x90419ac33503b1)))) (q (q (q (w 0x155c44249dd8512 0x15442bc49df8ab2 0x17062e0893693c3 0x278e1c6811b090d) (w 0x26824e8c3a113a1 0x18dc2bf49e58a56 0x127423b49e786be 0xb0c30349e98246)) (q (w 0x5c406080de93d7 0x9c22740c182ea 0x27be0fc852693db 0x27c626384c906e1) (w 0x1c224f9c5cf0e8d 0x10bc49e49f58c6a 0x156a4fbc90f127b 0xa40f5455b8e0e))) (q (q (w 0x27e627b85cc8e0f 0x167a4fdc4f70a89 0x16824fec5bd0816 0x4c31949ff8b7e) (w 0x28061e983cf007e 0x27be2f289ef0bd1 0x280e2b0839d0a89 0x17ec502c6b709cd)) (q (w 0x2826435835a940f 0x762505c3a7090d 0xaf41524a0d857a 0xbf617e8606941f) (w 0xd7a508c87102f9 0x33420d4a138d46 0xe744d58a15890e 0x228250bc36f095a)))))) (q (q (q (q (q (w 0x286624285a30236 0x7aa50dc3131025 0x11444ba402d805a 0x28761c6848683d7) (w 0x20fe418883f06b5 0xdc250fc6350e39 0x8fa510c4b9096a 0x8fe2a2854d0792)) (q (w 0xb1c511c5a70be5 0x1ab4456835b0bf6 0x289627486e90dbe 0x289e3338679042d) (w 0x14a2512c52b1449 0x1adc2fe452993ae 0x1ade251831909d2 0x14424ebc5690c01))) (q (q (w 0xdc2016c513005a 0x15842a24a29873a 0x28b622983709457 0x1202517c46106e1) (w 0x23743034a15942a 0xc4c1ad4a318ace 0x50e0a184849467 0x23d251ac31306b9)) (q (w 0xcf43034a378532 0x170c19686049473 0x1d0c38d85929477 0x28f628c85108b27) (w 0x159c51fc3410c0d 0x290e18989bc9483 0x2892522c8a9134d 0xefc2404a478626)))) (q (q (q (w 0xce419a4a498792 0x16ec14f85a2866b 0x29362b586029497 0x22a41b88569134d) (w 0x26642d04a4f881e 0xdf428849998b3e 0x294e213883894a3 0xdc252ac3991429)) (q (w 0x19a43434a578736 0x17041b8427984f2 0x1a1e1b78a548b83 0x121a52ac6e50af9) (w 0x15944874a599442 0x10bc5294a5b86e2 0x28ae1cd8a2a94a7 0x21ba52ec5a90bf5))) (q (q (w 0x9d431a486f8676 0xaa442f4a5f84e2 0x287e50f85b494c3 0x1222531c5b90b3d) (w 0xdc20a8c41702a2 0x24f41b84a6587be 0x14b44b34a678abe 0x15e437284ea94d3)) (q (w 0x29b61c083da94d7 0x50a537c52b0059 0xe0428a4143882e 0x1076213841c94e3) (w 0x29ce1b78569121d 0x24ca53ac3c506e1 0x24ce3028601078a 0x15fa53bc4150549))))) (q (q (q (q (w 0x110a53cc9830dca 0x4e40c84a7b8802 0x29fe200843e94fb 0x2272540c3a30019) (w 0xbd244ec5a90b9e 0x221c52d487990f2 0x2a0e494860094b7 0xbd2542c6c50e05)) (q (w 0x15ac4e54a878c76 0x2a2e1ee89729513 0x260a2e5c4310b95 0xa0c0ec4a5594aa) (w 0x81429a4a8d8512 0x16cc2d889de840b 0x16ce27b883a8b63 0x290a547c4110f71))) (q (q (w 0xdf442b4a438922 0x128c3734a9190a6 0x2a4e2d187b88dcf 0x2a5618f84a31379) (w 0x104c22783d90911 0x2a5e16987ba87b3 0x21ae248886b1469 0xeb254cc4f70a99)) (q (w 0xf6a54dc3db07c2 0x11fe496837f08fe 0xdfc54ec42710a9 0x14944ef437f925a) (w 0x16a454949df8a46 0x18dc4914a9f8b4e 0x2a8e1698a089543 0x2a96197832b03b1)))) (q (q (q (w 0x2a9e165831b06b5 0xc6c1ad82b10bf5 0x984132862c9553 0xc4c4308a349557) (w 0x4ac0978630955b 0x130c25f8370955f 0xc34164835a9563 0x98413281d09567)) (q (w 0x2ade2ea863c956b 0x28f255cc493130d 0x109c2cf4a3d89e2 0xd443c84abb8862) (w 0x6e4134886a957b 0x2afe1a8879e90d7 0x2aea560c08f0f3d 0x24c1ed4ac389ee))) (q (q (w 0x2b1e2138418958b 0x1ee2564c3c50a91 0xae43024acb9576 0x2b3e1a587a8959b) (w 0x9dc3a94ad18f22 0x2b561f187b695a7 0x2b5e24380cd0901 0x1ee256cc33f0c09)) (q (w 0xd2c3c842a18542 0x232607588c895b7 0x144a56ec45d12e9 0x109c4c94adf83ca) (w 0x139c43b84749327 0x2b8e1f5897095c3 0x35e06b814102dd 0x273e4fd84f7139d)))))))) (q (q (q (q (q (q (q (w 0x1682572cac306e1 0x29ea573c29f0b76 0x136c0bf4a7b8bae 0x223c1b84ae98246) (w 0x2bb6027800c95d7 0x247a0d8c1b10ef5 0x2bbe18c873f0d3a 0x952578c8a90909)) (q (w 0x2bd63428af383b6 0x74c12081ed04b9 0x8444234af78686 0x8c57648479246) (w 0x2be61dd83f295db 0x2bee1b8842f0909 0x167a430c86106b9 0x17e2507c5a5141e))) (q (q (w 0xe1c22745558aaa 0x2bf620885a4870f 0x10442cf82bd0b49 0x2c0611788f495ff) (w 0x104457f82a50b49 0x2bee4a68afa95ff 0x2a8613b8aa11469 0x151240fc1b5103d)) (q (w 0x145a4c7c54d131e 0x63c4764b0386fa 0x52c1ec87ac831f 0x1ec4268889f104a) (w 0x63e0c788ed11e2 0x534006847f11e1 0x23b40c7889f0322 0x11fe3d884d10f5a)))) (q (q (q (w 0xe8c0a6844d0911 0x238c47880fd001a 0x63c44f88ed08fe 0x64407d87ac889b) (w 0x23b40c7844d0296 0x63e3d884d1113e 0x23d2226c37d1281 0x132a23fc1df03ba)) (q (w 0x122630286030792 0x23b2412c2110f69 0xfe20c3c18f030e 0x62c0c743f98786) (w 0x104c540418b91da 0x62c57d837f125e 0x61c3d884cf0f5e 0x62e1098596830f))) (q (q (w 0x2602109c68504a1 0x9422cbc92510c6 0xdf428a467d8cfa 0x61e0c388f091c7) (w 0x2c1601280270a2d 0x32583c42706e1 0x6240c2889f07b2 0x23c404a8091031e)) (q (w 0x121a0c2c8ed030e 0x1eb20c3c13f0976 0x6163d884d1030a 0x6261b8840f15e1) (w 0x17ca0c7c52b0a25 0x144c01681fd0862 0x1346545818487b3 0x17602e805f11e9))))) (q (q (q (q (w 0xef415c89a50a95 0x17e2b286010c06 0x17c2a5cabb06e1 0x16dc2d0859f019e) (w 0x151c1df854c80bf 0xf141dd8544913f 0x2143a7454b8a96 0x1dc3ac48ed80f6)) (q (w 0x29aa3acc8ed0f2e 0x21446a48ed8c42 0x1ea442d879091e3 0x269625184e690b7) (w 0x15e22b1c5630a8d 0x18842bc4a6b8c2a 0x246648c866e9613 0xf42585c6310cf5))) (q (q (w 0x13dc28b470b8e16 0x2c3e27b8512961b 0x151a48dc91b0b91 0x246c2e34b118ace) (w 0x246e2af85848b8f 0xf42589c391079d 0xf1c0ba4b158722 0x10541c34b178986)) (q (w 0x2c662db8602870f 0x46258dc1a90ea5 0xf242b740e181c2 0x26fe2d389be963b) (w 0x1812151c2a30f71 0xdc258ec603163a 0x9ec0ec4b1f87d6 0x22a4265427b84fa)))) (q (q (q (w 0x10d44f883c3110e 0x86e10d85628997 0x7621f9c36f07e5 0x27ac4824563851a) (w 0x132c30349eb8abe 0x14ac2c244cb8c06 0x2c8e02b81549643 0x11e2592c3910f31)) (q (w 0x5242424b278722 0x138c0c28a429653 0x17c410385349487 0x17c6108853c840f) (w 0x5ca595c52f0a25 0x33c1524b2d8616 0x2cbe27b805e819f 0x143e279850f0c21))) (q (q (w 0x18221fac36f07e9 0x2cc61b784bd0ade 0x23642bf89df0af9 0xfbc3ac4b338c22) (w 0x185c4354b3587c6 0x2cde29888e890d7 0x2b62294c3750a51 0x24a40ba4ad98b7e)) (q (w 0x36c1b480ab1673 0xd9c141828903b2 0x181a141c36306ca 0x128c3da87bd0aca) (w 0x94c27382110916 0x198432d86810dba 0x2cee0cd812102fe 0x1eb2026c04d00dd)))))) (q (q (q (q (q (w 0x61426f806f88ae 0x1ed41058548967b 0x1a044918253167f 0x1ef4330861511b2) (w 0x1edc303819d12d6 0xeec1e2875301d6 0xfac3b6875907d2 0x1e7c2318a8b12e6)) (q (w 0xd2c3c88b3d0692 0x6944bd496b9252 0x5c4141811b0ea6 0x1ef430b8b3b0efa) (w 0xf1c1e284670c0e 0xd8c1b3825f06de 0xd2c3c883490f3e 0x1ec449483470f4e))) (q (q (w 0x1edc30b88da8507 0x14642c187bd0cc2 0x6842f986050302 0xdc43b6843101d6) (w 0x24a41b28283145e 0x2cf43d6896b0f62 0x97c1b1834b0f22 0x25e4090877c8507)) (q (w 0x10cc07581a102ea 0x28bc1b886210eda 0xa3c05583e10f6e 0xa0c042894b0f56) (w 0x97c3d6896b0f62 0xd243cf836306ce 0x1e4449483470f4e 0xf843d542838696)))) (q (q (q (w 0xd963cf80851296 0x2cec0bf899d0ef9 0x13ac374884506ca 0x68430387bd0c2e) (w 0x1db41e383c50f62 0xa0c22d8a2d08ae 0xd9c12f8b3d1252 0x1e441a4879f06c6)) (q (w 0xa0e1a387a70696 0x48446dc1710ef9 0x97c53c496b8236 0x236a4bdc72f0f6e) (w 0x16c08d81210916 0x219c04f817f09d2 0x1ee202dc6470cc6 0x153c3da88b513e6))) (q (q (w 0x94c2be820b0422 0x1d4c02d86830e2a 0x204430d879f1296 0x1edc30d825f12f6) (w 0x2192323ca8d0e5e 0x1ebc3be87158962 0x5fc3f5811b0242 0x20f420f836c9023)) (q (w 0x153c0f185490cea 0x149428d83b90022 0x27c050857d0a46 0x82c10887b50afe) (w 0x1914340825304aa 0x1ec4408866111b2 0xd8c1b3825f0c8e 0x186c3cf83470f4e))))) (q (q (q (q (w 0xa0c3dd872f0f6e 0xd241a587911296 0x2b22008ca8d0ea6 0x1ed44b880a18776) (w 0x1a0c129820b0422 0x19bc57a851486db 0xf4c1b983770f66 0x117c44587ad0f56)) (q (w 0x1b141028459114e 0x6743d8876d06da 0x1e9c12f8011034a 0x1edc30d879f068e) (w 0x252c14187bb0e5e 0x1d4c1a4834b0f22 0x11444454011951a 0x13843d687ab040b))) (q (q (w 0xa4a1b6c18509be 0x1eaa1dcc975163e 0x13dc42b4647810a 0x1ed2397c54d0f72) (w 0xe3459f48b589ee 0x94c1e8854f0422 0x236434086c30afa 0x17162e2837091b7)) (q (w 0x75c46f83c50c0a 0x1ee445a802c91bf 0x18442e78857108e 0x236c46f86070f7a) (w 0xa3c3db85350c36 0xd1c3d3836304be 0x440ea82830f76 0x1e7c042892906da)))) (q (q (q (w 0x22d61a587910692 0x1ec43b6845f0771 0x7541a481a5033a 0x1e441b6801103ae) (w 0x20843dc43b98696 0x1d1c2e7885711b7 0x23040bf83730cc6 0x282c036497b8f76)) (q (w 0x4c44b587af078e 0x1d4c1b6897b0236 0x16c40887b092d7 0x84412986830cc6) (w 0x184c1dc896b0f6a 0x160c2c086070f7a 0x21445a87530526 0xd243cf836304be))) (q (q (w 0xa0c3dd83470f4e 0xdb400881d703aa 0x24a41b3834b0f22 0x215c54885149023) (w 0x1a0c12a874703b6 0x160c3d888c500b6 0x1d4c14983b907c6 0xd243cf836304be)) (q (w 0x75414183470f4e 0x1e441b6801103ae 0x20443d583670696 0xa4e2d987b880b7) (w 0x1ed42e788571522 0x107c3de88471666 0x237c1b888c50c0e 0xa3c1f283e10f6e))))))) (q (q (q (q (q (q (w 0x1e7c1b1825f00b6 0x1eec1a387a70692 0xdb400882a70506 0x1eac494834b0f22) (w 0x1c1c28a405b9022 0x215c4298a910b2e 0x181c20f87bd1666 0x14d446f8371118a)) (q (w 0xd9414783e50f6e 0x1eac02d80711296 0x75415389291022 0xa0c3dd836d0022) (w 0xd241a583630f22 0xf14495401184be 0x16e49484cb0c0a 0xa0e18881b31101))) (q (q (w 0x1a82147c36f08cd 0x11244c943638486 0xdb61a4879e86cf 0x26b21dcc6191469) (w 0x1854491458389b6 0x35e19580d68b67 0x247a350c61314b9 0x135c53d47078c2a)) (q (w 0x220626c89769023 0x26ea45ac4db13d1 0x136c3f548df89c2 0x1fae2eb8a7e89b7) (w 0x23b248fc613154d 0x188427448ed89a6 0x248e31089e089d3 0x2a824b5c61515dd)))) (q (q (q (w 0x6cc54a49778c46 0x21ae267886a92f7 0x14a24cec1d3166d 0x186c413452986ee) (w 0x25563098954904f 0x1d1239ec6210e79 0x137c32f474589c2 0x26b630e8aa28cbf)) (q (w 0x2aa24ddc62114a9 0x137c46449e18c32 0x264003809a9193 0x26e26b87ea8133) (w 0x2ab226bc4d309d1 0x134c39e44e98c32 0x197e2e9865e8e7b 0x26b235bc6170d6d))) (q (q (w 0x186450d47eb836e 0x143e2ea850e935b 0x291a423c615108d 0x189451249e98c4a) (w 0x286e18888129417 0x21a512c5d70c79 0x27b2043c0050c86 0x240aa46438046)) (q (w 0x122c24249ed800e 0x208427b899e946b 0x267e279850a9043 0xea2523c3a1125d) (w 0x14d42894a558776 0x19a434982d694bb 0x151402c822494f7 0x19d40f04a7f8a8e))))) (q (q (q (q (w 0xb0e16185f283c3 0x2a562a3889f0ae5 0x2a8600383a511f1 0x2932551c3910a81) (w 0x24822e3c56b0b8e 0xc8c0e84aa78986 0x2ab62d487ba9553 0x153c2a8821f0f69)) (q (w 0x179e28d85e6843f 0x167a04bc09714d9 0x5242434a6d8822 0x1c1c31485b29593) (w 0x2bbe46c85b28c53 0x1a8251ac3fb1469 0x17ea39ac6130e6a 0x1ccc4dfc477137e))) (q (q (w 0x2bd63a3863d0806 0x17ca39ac5cf0e69 0x2cce171852f0b96 0x2cde30989df0bc9) (w 0xf6629583d906e1 0x16124afc95f0c09 0x1e0a59dc5f30bfe 0x5fc26d8b3d8242)) (q (w 0x21be437805a967f 0x1fb25a0c5b70be5 0x2cf25a1c7df0722 0x14c459d4b3d8262) (w 0xa2e02d886f0516 0x272c145486f9512 0x16142f78a4c9397 0x272c19d82850516)))) (q (q (q (w 0x20943d3428590de 0x5bc024806c8517 0x187441a404982ea 0x49c098877a8bdf) (w 0x1db407587ac904b 0x1eaa4e5c79110df 0x136a526c7b5162a 0xf42544c2531096)) (q (w 0x19ba58ac25310da 0x104457d42138426 0x135c042882c9677 0x1d262708748905b) (w 0x2c025a2c6150c21 0x2d1e12a8251007a 0x2c425a4c29f13fd 0x9ac1ae421d843a))) (q (q (w 0x2d2e1e585729623 0x2d3613480771031 0xa742da868f0e39 0x1d443eb468f855a) (w 0x80c1484751923a 0x26e400582a48523 0x221c2df860705fe 0xf4a17fc5cd0b4a)) (q (w 0x21e423c49b986ee 0x2d3e245817090f3 0x24d25a8c49f0d71 0x297c38e49358636) (w 0x2d422dac2b10b6a 0x7a44d1471d8942 0x94c00a81e29347 0x2bbc354401584a2)))))) (q (q (q (q (q (w 0x5aa577c35d14bf 0x19cc00a416b80ca 0x1c0429e40158c5a 0x281c2f08a0896a3) (w 0xbd44f185409413 0x189a4f1c6950dfa 0x14ac2f94b53825a 0x2cae0f28b2a96ab)) (q (w 0x2d122adc6670ab5 0x19ba5abc55116a2 0xe6c2a44a87950e 0x15841ce85488737) (w 0x22b445e89be96b3 0xbd443e8182937f 0xbcc31c869a90fb 0x135418c81210946))) (q (q (w 0x124450846398c2e 0x284630b84d50262 0x25c2296c52d1235 0x7a412e4b5b878a) (w 0x2d7e219817496bb 0x179a5b0c5b70c09 0x199446f4b638c36 0x13dc51583d88ccb)) (q (w 0x2d962a785f087b3 0x18b45a9c12916a5 0x2466108891896cf 0xdc25b4c6af09e9) (w 0x16ac2ca4b6b8ad2 0x165637781d109ea 0x16ae040807d0c61 0x27da5b6c5bd0c09)))) (q (q (q (w 0x94a5adc4af16b6 0x4c44df4b6f9096 0x1544974b718922 0x22845b84b738a9a) (w 0x90c2a448a18262 0x9ac577423b8476 0xdc2121c6250626 0x8441784aef87da)) (q (w 0xbc405d8a6096e3 0x27c45b040bb85ea 0x27d64fa855c96eb 0xece1d987090ab9) (w 0x26b22aec01916a5 0x21426d470984d6 0x2de62d58ab496ef 0x84442c869705e9))) (q (q (w 0x2dee03381748d2f 0x1ee25bec3730a29 0x194c09b485d90ba 0x212c12b4005800a) (w 0x14c43db41378302 0x9cc1af453183b2 0x139c21d882a8ca7 0x12442fd482b930e)) (q (w 0x2dfe2eb87b89097 0x2e0612382411641 0x1eda5c1c6170f79 0x14525c2c7b30a56) (w 0x18543fc4b878a5e 0x2e2e2ec87b29713 0x1e425c6c42f08cd 0x2a5c3b646478c8e))))) (q (q (q (q (w 0x2df60ed8b7c952f 0x204a5c7c0850301 0x16dc4cc4b9184d6 0xe6e2b2839a9727) (w 0x15fa52bca570a89 0x18ac32448419082 0x20ac4194b9581e6 0x1b3c23884429057)) (q (w 0x11c63a38833138e 0x2e5e134807b11ed 0x15f24bec97d0cc1 0x1b9426b4b9984d6) (w 0x12443ad4b9b9732 0x21145744b9d8ece 0x20ae098882a973f 0x1ef25d0c131138d))) (q (q (w 0x5c2435c75310d6 0x1bdc3de4ba380ce 0x2e9e09887a6974b 0x2e8a5d4c06902d9) (w 0xcfc0b74ba38682 0x1e944024bab81b6 0x159c1a08b188f4b 0x2e463118b908acf)) (q (w 0x1eb25d6c92902d9 0x14bc2f94baf9716 0x6cc50d42e785ce 0x9140b64bb18c4a) (w 0x4d43184bb3868a 0x159452b41358266 0xffc3584bb586e2 0x2ee60cd8780976f)))) (q (q (q (w 0x22024d4c2111351 0x17543d948818926 0x1ec25dec7b91777 0x2e7c36b4b839706) (w 0x1d12440c8810336 0x1f3a5cfc3910246 0x179e3e387cb0bce 0x2efe0cd81a50e99)) (q (w 0x2f060eb83371639 0x201e3108617100d 0x6c65df81b10e9d 0x1e125dfc19b12fd) (w 0x6843b84bc3832e 0x6dc3b54bc5834e 0x3ac2384bc7834e 0x29a62af8a6888e3))) (q (q (w 0x78a5e4c3770ffd 0x157c53f4bcb83e2 0x2f3e55d85cc979b 0x1fd63e881310fe9) (w 0x2f463e385d10f9d 0x20025e9c36f08d5 0x2022400c5cf0ba2 0x14d452848098baa)) (q (w 0x2f561df84868a6b 0x200640088091005 0x202619381c706d1 0x23ba5ebc2230a99) (w 0x2f6628d88ef8c7a 0xeaa5edc37d10a9 0x181c2e4856d0856 0x17442f7456d8c0a))))))))) (q (q (q (q (q (q (q (q (w 0xac22583848b93 0x1dfc09187c297bb 0x174428d884097bf 0x2f861368a789083) (w 0x1d42124c2491695 0x13744dc47518496 0x26e626c8b1289bb 0x2cca26ac4d5177d)) (q (w 0x188c4244b1383aa 0x2cce26984ea9093 0x171a25ec4bd1229 0x68c5a645c783ae) (w 0x2d2e0cb8b9e922b 0x29e2141c6250505 0x134c4164b4d8c42 0x18e60cd863889a7))) (q (q (w 0x23c2373c6170dcd 0x182c504482d89c2 0x1996270866491e3 0x1652504c5d3166d) (w 0x133c45045958b9e 0xbfe17f859e899f 0x2cca062c0c515d9 0x185c42548a18c3a)) (q (w 0x136626c8b269097 0x2e6225ec5bd0979 0x18543914aed8c46 0x2c9e3118b9a8e47) (w 0x133a373c1b30dcd 0x49c55c44cf8c2e 0x2cce2a887f69573 0x2d7a59bc0eb12fd)))) (q (q (q (w 0x6743a644bf897e 0x1ca6394876a9733 0x25fa5cdc83d1429 0x6545cc4b9f832a) (w 0x117c4ba4b998e52 0x1d745e1879a977f 0x1b4445a41b18362 0x2f8e10582f49787)) (q (w 0x2f9620889ab1241 0x294458182010a69 0x211e13688468a6b 0xbca581c4110901) (w 0x2fa618c8be78242 0x2ba2460c1211181 0x1f0c3bf875500ee 0x19d400181e295d3))) (q (q (w 0x7c4001c66910be 0xbd412b82330556 0x1a0410888591352 0x4c432e866110f6) (w 0x1dec0d4874e97d7 0x1362394cb990e52 0x49c24984d710ee 0x1e4e574879290ef)) (q (w 0x2ba60428beb16ed 0x1e525ccc1a51305 0x168a5e2cbc5178e 0xe8456b4435886a) (w 0x1244502884a978f 0x5ae0e1816a9097 0x1f7233ec67d06b9 0x2122502c7c11742))))) (q (q (q (q (w 0x29e437485e30d5a 0x263a2f1c26b09d6 0x2ee43ca4a798742 0x2fb620585a29773) (w 0x2ee40d981a70ef5 0x2fbe25d84849773 0x5ca5f8c0350231 0x1c8447241738576)) (q (w 0x194e16886528577 0x2f34481823d0b8d 0x1c8610a82f48b8f 0x20fe31e86a3107d) (w 0x217a15ec2bd1599 0x13c47c48e5845a 0xafc1a148f980ae 0x32c06685a4959b))) (q (q (w 0x2fce1cc8482979b 0x1812202c405176d 0x25ca4afc95f0686 0x15944da4bb78732) (w 0x2fb62de8bec97eb 0x15bc0eb82470ad9 0x12bc1d58409121e 0xe7c240456d830a)) (q (w 0x91c48489468adf 0x2fde25789f703ae 0x2852338c14d0ce1 0x121a1dfc36f077e) (w 0x242a1cfc39f02a6 0x15bc1d5490b8826 0xeac1d384808adf 0x24841e289f697f3)))) (q (q (q (w 0x13843d54bfb88ae 0x27041d544e18f22 0x243c1e2856c9383 0x137c3c8456d92ea) (w 0x222c0c244df8f5a 0x1384487c18508a2 0x38c4e244df89be 0xf7425e888a89c3)) (q (w 0x22240c249c587c6 0x1e66412879897fb 0x1ed43a989770f4d 0x211a5ffc7b70f7a) (w 0xd3c3e8484780f6 0x300626f88cd063e 0x207e13b8a5f103d 0x297e1b7840f0755))) (q (q (w 0x300e0d581b50e99 0x1e9a602c34b09bd 0x1cfe3da877d0e7e 0x14ac28981fb1339) (w 0x11640c24c0794de 0x302e27681849813 0x22643d6890f1271 0x303e22b8184981b)) (q (w 0x27021d6c3ad07b5 0x30340c284111112 0x1edc0f581849823 0xc4c13b87549827) (w 0x22b446c85f90b66 0x16a42f487270e5a 0x18362a8860f0c1a 0x1ed2307cc09152d)))))) (q (q (q (q (q (w 0x3032306c60f0c1a 0x6bc4bb460f90ca 0x20143b287cf0f1a 0x183c0a7813f0c1a) (w 0x27042048b1f0f72 0x303426f81851816 0x137c5678c131822 0x10242b6414f8f7a)) (q (w 0x53c25789c10822 0x115c4878c0d030a 0x2b540a7c93b030a 0x207c3b6456d830a) (w 0x1ea454b87b50ea6 0x6140a783e5180a 0x22340c2456d8ada 0x15b63de814f0ada))) (q (q (w 0x15b449b84311115 0x302c0a783dd07c6 0x13440a7456d830a 0x222452f414f8ada) (w 0x15b65fe893889a3 0x614581839d1241 0x15b449c893b029e 0x1f34600889c8c1b)) (q (w 0x1ef447d87cf0efe 0xf142a48c030416 0x1144490883d163e 0x614432811b027e) (w 0x15b449c814f09be 0x15b654b860d1276 0x2b3a307c0c301bd 0x15b63b684df0ada)))) (q (q (q (w 0xd3c2b68c0f1275 0x1c9e487856d89be 0x2264445840f0955 0x15b40a787270f5a) (w 0x1c9c3d6472d830a 0xe0447f47279132 0x19c456b800d012a 0xe844e884fb1112)) (q (w 0x53c26f872d0e4e 0x6142b683e307ba 0x223449d8c0907bb 0x15121eec18507ba) (w 0x2fec0c244df878a 0x6141ee84af07ba 0xf7630689391276 0xf746068a531115))) (q (q (w 0x1eda0a7c185029e 0x1ef43da877d12d6 0x1eac46f8752830b 0x1eac03c875287bb) (w 0x68c0cc874c8adb 0x235403c875a8c1b 0x53c502814f1742 0x53c09884768ce3)) (q (w 0x1dc40ca87948e4f 0x67c3b4472d8f02 0x207e5be82548f9b 0x20ca432c6d309b1) (w 0x20ca44cc14f11e2 0x69c3d84833829e 0x53c43888de913b 0x227644e879090e3))))) (q (q (q (q (w 0x28f247dc6df09ad 0x26e429d892306e6 0x1ce445c86fd11b2 0xe4438385510e66) (w 0x1c1c43f84d88a77 0x133e43d84ce8e73 0x26142c1487f8cba 0x1f322c1c14f034e)) (q (w 0x2ccc3fc47cd8332 0x243e11285488ff3 0x1ec249cc39112d1 0xb2c316493b9772) (w 0x25ae31189e692d3 0x1eea4c2cbc50f61 0x17c24e0c7b70c36 0x21343eb49e78dfa))) (q (q (w 0x281654b835e909b 0x22cc2cf82b914ed 0x13960a784e4947b 0x1daa53bc1230ef9) (w 0x1cb43e6877d0356 0x1df40cc87908e5b 0x21cc58847cd8f52 0x2cce1a6879e90e7)) (q (w 0x10d25bec34d0f4d 0x53c4d744298852 0x53c432817e886b 0x26be0f28b8690cb) (w 0x2e1e1c181e90a2d 0x1ff21e9c14f07a5 0x7f428a47f98ff2 0xe0c0f385149773)))) (q (q (q (w 0x21ce4398706978b 0x237a21ac1a50869 0x2e243fe4bfd8346 0x9dc40c4807900e) (w 0x1a9a5c4c14f00f2 0x214599464f8c9e 0x1dec0d7874e9803 0x255e0a789569807)) (q (w 0x132a592cb250f39 0x1c2c23a4c058abe 0x300a385c14f0722 0x173c3dd460d8c1a) (w 0x5f2604c7b91807 0x53c0c0417d829e 0x10fe0a7843e8303 0x139a275c14f09d5))) (q (q (w 0x53c0bf44e7829e 0x60e0a7818282ff 0x11da23cc14f08f1 0x53c23a4477829e) (w 0x11160a7844488eb 0x11ea221c14f0885 0x53c220447b829e 0xf460a783d08883)) (q (w 0xf521e7c14f079d 0x53c36c43d5829e 0x23560a788d48db3 0x2062469c14f11a5) (w 0x53c4674819829e 0x26f60a789bc919f 0x260a4a9c14f12a5 0x53c4aa4983829e))))))) (q (q (q (q (q (q (w 0x25fe0a7897e92ab 0x18f22f5c14f0bd5 0x53c418463d829e 0x19be0a7866e9063) (w 0x26323a1c14f0e85 0x53c3a3498d829e 0x18460a786108e8f 0x265a500c14f1401)) (q (w 0x53c4e34997829e 0x250e0a78942938f 0x27a24f9c14f13e5 0x53c35b49e9829e) (w 0x282e0a78a0a8d6f 0x1faa55bc14f156d 0x53c4dd47eb829e 0x26b60a789ac9377))) (q (q (w 0x25ea41ac14f1069 0x53c287497b829e 0x164e0a785928a1f 0x286a512c14f1449) (w 0x53c1414a1b829e 0x209e0a788268507 0x2c52526c14f1499 0x53c59f4b15829e)) (q (w 0x1cd60a78734967f 0x1b525a6c14f1699 0x53c43c46d5829e 0x2bd60a78af490f3) (w 0x17ba391c14f0e45 0x53c5a245ef829e 0x2d5e0a78b56968b 0x1c2248cc14f1231)))) (q (q (q (w 0x53c4094709829e 0x26fe0a789be9027 0x21f2478c14f11e1 0x53c109487d829e) (w 0x20ae0a7882a8427 0x2a1a373c14f0dcd 0x53c48a4a87829e 0x2ec60a78bb0922b)) (q (w 0x2e42238c14f08e1 0x53c2e44b91829e 0x2f860a78be08b93 0x4da5ecc14f17b1) (w 0x53c5cf4137829e 0x2cde0a78b36973f 0x23ba4d2c14f1349 0x53c4c848ef829e))) (q (q (w 0xaee0a782ba9323 0x281a425c14f1095 0x53c4204a07829e 0x178e0a785e29083) (w 0x2e82452c14f1149 0x53c5c74ba1829e 0x2e660a78b98971f 0x2b8241fc14f107d)) (q (w 0x15ac2e5414f829e 0x11122e5cb2116aa 0x49c43c4ae18d9e 0x303630a87b69817) (w 0x602607c0790301 0xc7c2fd4c1180ee 0x84458a4c138c16 0x203c0bf4b158722))))) (q (q (q (q (w 0x21b643683d2982b 0xfc260bc5191699 0x4840bf43f18776 0x2dbe5b781809833) (w 0x1b742754c1b80ee 0x2f43584c1d8cb6 0x193c08446b18842 0x7cc580464f9092)) (q (w 0x94c05b80410032 0x1a140c0817f04aa 0x178a00cc2af108a 0x641ae40418c16) (w 0x5f200cc6ad06be 0x2ce07281090166 0x18743a3886709c9 0x178e16d836889cb))) (q (q (w 0x19ba305c0ab02e9 0x4ec0b64b01908a 0x8444cb4c1f80ca 0x308645d83d2932f) (w 0xc7c5884c2389d6 0x2036136880c984b 0xf42613c19d0ee1 0x10044ab4c298d7e)) (q (w 0x30ae200847a92af 0x30b63d486230f6d 0x11ea617c61f0f75 0xef41d44c318da6) (w 0x1b1c422817e877b 0x30be61787a89867 0x26ca61ac23d03b1 0x7f45b085a31702)))) (q (q (q (w 0x14ac288851509fa 0x24f44ba49b396aa 0x30bc56e88c6986f 0x8dc11882f4918f) (w 0x8de54b87a88463 0x30be3d984f30f69 0x2afa463c8c71859 0x30cc1e84c2d80f6)) (q (w 0x15ae2b58a3e9867 0x28fe0988c3109b5 0x5fa509c63d1425 0xeec4ca4c3980ee) (w 0x236430849958a8a 0x30f607584429877 0x26fa61fc2770af9 0x67c4a749bf893a))) (q (q (w 0x310621d817c929f 0x19ba0c5c18b1319 0x24c430849c99392 0x310e24884e69263) (w 0x2eb221ac3910869 0x3540b64c458146 0xb0a624c00d188f 0x24bc56342c3857e)) (q (w 0x292c113800b00b2 0x184202cc34d03ae 0x18f43a042278e02 0x11e23a0c5510c2a) (w 0x297c1b84c4b8926 0x2c72626c3e507d6 0x1d1a2e1c1d70b86 0xe444984b1d8d8a)))))) (q (q (q (q (q (w 0x167418284849263 0x313e1c8847a8b3b 0x1ebc3d587b50802 0x4c10788f498a3) (w 0x271c0bf82f5007a 0x263443d87470cc6 0x1ecc42b890098a7 0x2642480c7bb0c36)) (q (w 0x49c62549918c2e 0x315657087469897 0xacc47a4c5786ee 0x4240fb800f0466) (w 0x604085835f0166 0x2ce4e58818801f 0xd6c137827312d1 0x1914371410986ba))) (q (q (w 0x121204fc09f09d6 0x18b2085c4811646 0x1c7a0fbc3210646 0x3c1ad42b38332) (w 0x1916463898c801f 0x21e247ac199119d 0x89c2a048798626 0x25a604d87ae844f)) (q (w 0x2c8e3f881310f95 0x2bb22adc3b50ab5 0xc340e846378c6e 0xe94110854c98b3) (w 0x153627d85c68443 0xd4a2adc2350ab5 0x30541ae45c78496 0x1dc4be817e982b)))) (q (q (q (w 0x2dce1d08b7292fb 0x2c42614cc290af9 0x6437446378c6e 0x2bbc532809898b7) (w 0x317622f8a5a8133 0xf52056c0ad0c15 0x68c608460b810a 0x9dc40a88de9823)) (q (w 0x20cc51a8442902b 0x16ca51ac7430d9a 0xfac4b94c5f84d6 0x1361e0804c98c3) (w 0x2b8657088c70e8d 0x136a631c4931065 0x124421a4b019602 0x48c62088b4886b))) (q (q (w 0x1e4445ac6d10cb6 0x109450f4c418d46 0x304c4f085fd0472 0x1954399815f02ba) (w 0x175c3c88123116a 0xd740fa849d0ba6 0x31043d48963063e 0x1244415415f918e)) (q (w 0x22dc1348c5a8473 0x2741a6879f1296 0x118417444258922 0x75c57785b916aa) (w 0x1ba427342e983a6 0x118442148b58922 0x744167876d116f 0x2c442d587ab055e))))) (q (q (q (q (w 0xd343cf84d31092 0x21140be81810256 0xba43db88b50d5a 0x8ac5bf84250ea6) (w 0x2ebc2e987bb0f22 0x124446387a9086e 0x99400c44258f62 0xd344f0862d0f3e)) (q (w 0x5ec35688ad0c4e 0x261c37486df0086 0x3bc21d896d029e 0x1ec4248842501da) (w 0x1e4411587a9118e 0x10ee1a6894a884b 0x21ba269c88b0f55 0x287e21b8791114e))) (q (q (w 0x19c0e484bf09a5 0xcbc600834d1296 0x462f8218865f 0x199c33a867903c6) (w 0x234c18d81f30cd2 0x9ac4248b1116de 0x196c351866111b2 0xcbc59980018302)) (q (w 0x109456e87b7143e 0x8ac3c887bb0efa 0x57c2e985d9118e 0xb7c059422b8f52) (w 0x2ce2dd8b55058e 0x310c1b883e90f61 0x7641018b550b72 0x97c00c86e90166)))) (q (q (q (w 0x1e442fa852b11d2 0x2dfc27b85d30f76 0x317a059c437175e 0x9ac00c832f8e2e) (w 0x13dc3da80b30f6e 0x10dc5d7879116fe 0x418e86d88167 0x22d43d888a71396)) (q (w 0x1e442ec826b0032 0xf644104001886e 0x14bc00087b7180e 0x1e7c0598ae703b2) (w 0x1eec5bf85f5069a 0x621b8baf0ba6 0x252c04283e70f55 0x5f2059c34d0f3e))) (q (q (w 0x7441068aaf01da 0xd7418d831d002a 0x563568685108a 0x5445a8c610f61) (w 0x17645bf8b0f0f6a 0x1edc13585d30f76 0xcba1ecc437175e 0x5613585d9002a)) (q (w 0xdc412483c91659 0x295c33e81410186 0x88c00685a50e6e 0x13dc54a882f0416) (w 0x76c0f380150f6a 0x20413587ab07b2 0xd343cf894b010a 0x7bc29780b30f6e)))))))) (q (q (q (q (q (q (q (w 0x174c3dd8b7f0bea 0xeb200ac437175e 0x21d420c838106de 0xc22059c1450282) (w 0x2143d580b300b2 0x292c14f80710f3e 0x2a941a68ae709ee 0x2ebc000801503b2)) (q (w 0x10dc3c887bb0efa 0x8ac5bf846d0ba6 0x1e9c3d4815f118e 0x10c44ba84668003) (w 0x1663db801596aa 0x23e2059c38b0af1 0xeec1ed4141800e 0x8ae5bf8c548447))) (q (q (w 0x1a1a124c3fb087d 0x2fec5cd429f896e 0x103c2d1432f8862 0x65c3ab43ad8b7a) (w 0xf6630687810f2a 0x12f220cc5b70b3d 0x65459b442586de 0x167e30b89a4897b)) (q (w 0x28ca2d2c4b714e5 0x188c588460d8c32 0x19e60de8c1e8ccf 0x139a33ec5d31879) (w 0x185c62146878c42 0x1e0630b884a8db3 0x1c3a1dfc3c9077d 0x232c2b7470f8b9e)))) (q (q (q (w 0x20be4658bf88adf 0x194a425c6231849 0x18845f046538c3e 0x22d62e88bd890eb) (w 0x160a30bc617140d 0x69443845838c4a 0x185630a887290e3 0x255a311c6231711)) (q (w 0x174c27248738bae 0x232e2ec8c5689cb 0x317231bc6250c6d 0x68423848d388c6) (w 0x179e5e885e688e3 0x20d2420c61b1081 0x189444c48f98c4a 0x2266136897c8c4b))) (q (q (w 0x20d230fc61f107d 0x231c1ae483f8bb2 0x186c45a495786aa 0x188e0d186228c37) (w 0x308a2e5c1d70b95 0x188441a48b58c42 0x13b62768bfa92fb 0x14ea44cc6211131)) (q (w 0x24144d9453b8922 0x1dc1348c14934b 0x2c8417485709367 0x18141e48b1885d3) (w 0x15c6421894a8793 0x1ea2503c34f0f21 0x2c145ed4a1f868e 0xc5c2aa444d889a))))) (q (q (q (q (w 0x109c53383aa8aab 0x2d3a519c97507d2 0x292e23d84750236 0x137235bc5510d6d) (w 0x2a962ec8a57963a 0x1fb45a181310e89 0x5723f6c75d079a 0x1b4c0bf4aaf820e)) (q (w 0x21fc427447788ee 0x15844ca46d38626 0x1eac4dc87b48ac3 0x2ecc0b7484f9172) (w 0x1dbc16987ce90ff 0x1f7409887c08edf 0x4c462747978f2e 0x2cf44ad8b3e8fbb))) (q (q (w 0x2cfc5ef817e95cf 0x1fdc3f687c4960b 0xf423e2c79b0fbe 0x25844d3417982f2) (w 0x15844ec47df96c2 0x1f642f587d68fdb 0x5fa2f5c7d30faa 0x21243db47d38cc6)) (q (w 0x2d8412389a68fab 0x1f6654283d08faf 0x5fa3fbc4930b05 0x73c0704961983a) (w 0x1ab41af87a881c3 0x1f424ecc8c70dd2 0x1f46466877f063e 0x2aa2466c377087d)))) (q (q (q (w 0x2f243f142af855e 0x2aa64d781d8950b 0x28542a485651459 0x1204243842700aa) (w 0x26dc2a44b0f874e 0xe744dbc5650c0e 0x1332587c4b7161e 0x32c35a4b118786)) (q (w 0x2c1c2d140cd819a 0x168e0ec85bf057a 0x17f44f082350c59 0x27861ae835b03ea) (w 0x27c41b885690c0d 0xca4199872c960f 0x2cb60a487148e5b 0x1a762fe869d05e9))) (q (q (w 0x15fa59bc3eb1241 0x1afe28d84dd0d7e 0x1df43a98b4b0f69 0x2c6658c87b89687) (w 0x29aa5a5c39107a1 0x20943bf4a6b8aa2 0x1dfe59e87c30246 0x20963b081970f11)) (q (w 0xf763a3866307b9 0x1eba59ec211150d 0xcf43d44b4f8262 0x157c4d8897496ff) (w 0x20560d188149363 0x2e263b2851b0ebd 0x14b25cdcba70f5d 0x199c3db427d84fa)))))) (q (q (q (q (q (w 0x196c36e84e68a5b 0x49c1888a86974f 0xe1e00483869767 0x7ce0fc81f30a15) (w 0x2992285c3c51641 0x4844b04bc994a6 0x18fa5e8c79100ee 0x18c12a81810aba)) (q (w 0x258434288450072 0x1ba42ac8557013e 0x260c13689bb00ee 0x2f443c5877b0f1e) (w 0x201c04e81b10f62 0x18e27b8bcc8073 0x2db2030c3b700c1 0x279c351409d898e))) (q (q (w 0x6c65018560813f 0xf521dbca5306e1 0x7ec53745578d8a 0x2e320c7c18f1642) (w 0x26f20fdca2f12e6 0x68c3c8455d8366 0x309a31fc7a90ea6 0x1d2a3bdc757177e)) (q (w 0x1dec0cf81a3177e 0x139624884e48ef7 0x642385c4910e15 0x5c23c7c08b01ee) (w 0x2c03280df0582 0x27b45108838900f 0x15fa4ddca47081e 0x1dc00c49e79876)))) (q (q (q (w 0x16dc1e4407784d2 0x27b603b866e8793 0x291e306880f102d 0x10fa529c26b1699) (w 0x5e423c4b6d8d96 0x11e61358a1282f3 0x25aa5e8c0410bdd 0x1ae42ca496b84ee)) (q (w 0x21a643489828b2b 0xf661ec83e51275 0x9cc15480b918a5 0x26b44e486d5138e) (w 0x3a416c4bd98626 0x217c31886930b9e 0x2e415481d10cd2 0x153c5908b8a97bf))) (q (q (w 0x2acc3dd85f901e6 0x18b408486490562 0x97c18986270c56 0x215a158c26f04e6) (w 0xdfc2cb81ed133a 0x1ccc15880ed0f5a 0x1a5412e87ab0d46 0xbcc038807900ea)) (q (w 0x82c10a8bdf12a6 0x26cc3cf85f50a6e 0x9cc12f80e30626 0x116c42b495384de) (w 0x3943d6876d0b2e 0x1cc03a82b101da 0x237c0bf87ab00e2 0x1a5433186a30e66))))) (q (q (q (q (w 0xc4c4a982f50d36 0x175c07942b181c6 0xb3c3468649053a 0xaa45ef86310c56) (w 0x5fc17980750172 0x854107865b0d2a 0xac41ae84e90d46 0x9ec2c240f38626)) (q (w 0xa9c15685f90a9e 0x21445c5829d0a56 0x2aec532427b8bae 0x1eb42cb84f9177a) (w 0x177c347427b84f6 0x162c21182770af6 0x1edc2a887070bf2 0x2e4318868d04f6))) (q (q (w 0x1eac038807300ea 0x236446f817f05e6 0x1aa432d8695115a 0x2f6429b86a30d4a) (w 0xc4c30c89b30f3e 0x3cc3db427b81c6 0x9ec1dc835b04ee 0x3ce30c8bd90626)) (q (w 0x302429585cb11d1 0x19aa13dc5871776 0x177427f8015086e 0x169c29c85f8854f) (w 0x2bfc3d785a108f6 0x41415384f9175e 0x1ee434985dd05b2 0x14dc2fa82c704f6)))) (q (q (q (w 0x7a4321825c854f 0x1ebc208856f001a 0x17ec29c848b08f6 0x214c42b85e10bf2) (w 0x2c405f82a70f76 0x1a2413d87b9053a 0xb1c31686690f6e 0xaa412f827304ee)) (q (w 0xd6c105820f052a 0x1a8c17a82f30772 0x196c43d88bd115a 0xbb4079817d0cba) (w 0x26cc3cf85f50a6e 0x2c630c8bd90626 0x3ce09d80890321 0x28f213dc50b1459))) (q (q (w 0x3ec4c042a78b6e 0x254048800d082a 0x24440b942ad97b6 0x6f40794173854a) (w 0xa9e1538b6081e7 0x1bbc2d684f50b25 0xe4c1c88631071e 0x5f403a8b528563)) (q (w 0x19c59840758302 0xfac58f892b097e 0xd765598b6685b3 0x284a1c7cb7314f1) (w 0x2c2a1c9c265059e 0xbcc11882170172 0x22a4482441185ea 0x13a60d98c62897f))))))) (q (q (q (q (q (q (w 0x303a29cc2d30c3d 0x174c41a4585833a 0x172e45f8b4a8b5b 0xa2efc5d315c1) (w 0x216412b82ab04ce 0x198443d868105ee 0x8440c1887d0cba 0x4b4094862a8007)) (q (w 0x98c0f180030cea 0x8445b7813704ce 0x4de3a888588007 0x189c24581f70d41) (w 0x47400b83fb090a 0x60433e811b023e 0x211436782d502fa 0x8ac4aa81950e66))) (q (q (w 0x1df431e866f0e8e 0x5e2eb85870f5e 0x1d0208ec3190e69 0x181a08fc5cf0b52) (w 0xf8c4ca41f78602 0x99e58e89b884c7 0xb5613b81a31359 0x2b922f0c42b126d)) (q (w 0x1ee22fdc4f71406 0x124443c4619961a 0x123424788ae8c87 0x19e42198806891b) (w 0xf243dc448f8276 0x17e02f87b88793 0x1ee2324cafd0f71 0x18843d844cf899e)))) (q (q (q (w 0x187427546218f6e 0x12bc1f18a328c3b 0x231c1a3828a8cd7 0x1a3e60687bc8d13) (w 0x184e3dd86130f79 0x184a349c2851189 0x65c573469595ba 0x82401083848d4b)) (q (w 0x1bbe25784848043 0x1eaa34ac6951705 0x1a4c34a475187c6 0x1d463a88693918e) (w 0x231a29fc7d90a7d 0x221c34947d98696 0x209457348078d2a 0x1a943c1479d8f3a))) (q (q (w 0x14fc1c88b250eb6 0x1e9c59a83ef0f3a 0x1a4c3a886890fb2 0x231c19e83290616) (w 0x1a5440386010a9e 0x2c143cc82f48a7f 0x1a0c43d86630f26 0x25d434946838cfe)) (q (w 0x1a5429f85ff127a 0x14fe34986950cd6 0x14fe29f805b0d29 0x1452268c4d10f71) (w 0x94c0ed825f0042 0x14fc4e0402184ae 0x1a4e54587588d13 0x1a56136819d1835))))) (q (q (q (q (w 0x1a5c3d7811b1125 0x2a2c3d5807b162a 0x1e9c630875304da 0x14fc31087b50f6e) (w 0x231c02d83290616 0x16fc5e046898d12 0x14fc344868e8b7f 0x1a2619e805a8a7f)) (q (w 0x17b410586830041 0x15240ec84fb142a 0xd842a289a70c02 0x1594185833b066e) (w 0xdc422b805b107a 0x2a2c1fa8693110e 0x31841a586890e52 0x231c1a3853f0d1e))) (q (q (w 0x2fd44b9402195ba 0x1516010861286c3 0x151429f888713d5 0x1a3e01089c08d07) (w 0xd1c53f46838d06 0x76419d8c048d27 0x1a0c29f88c70d1e 0x270219dc0210c26)) (q (w 0x14fc01088c714d2 0x153219dc5450676 0x1a3c60289b10652 0x231c01085450676) (w 0x30da010c53f0496 0x14fc4e0833b8abe 0x8601084630c26 0xa145c1453f8c42)))) (q (q (q (w 0x14fe46380210a7e 0x23122a2c6b50f71 0x231c1b680210a7e 0x14fe3e987468043) (w 0x5e21c3c3870f71 0xd6447741798722 0x18f438685230afe 0x21429f43598042)) (q (w 0x1e42e5453f8042 0x844f3454d8b0a 0x1d3c0cf874a8b97 0x6d40d1876a8c27) (w 0x2e6c1ee46138c26 0x8452b46218042 0x4c418982f28d07 0x254403f83d08d1f))) (q (q (w 0xff61bc837507fa 0x152a34bc19b0d6d 0x16ec3dc46a589ee 0x16862d087b88b77) (w 0x13f227bc4f70f71 0x166c3dc44fd8b0e 0x16662cc87b88b37 0x13aa1afc02106bd)) (q (w 0x8427344eb8042 0x16de2db87b889cf 0x17a22dec5bd0f71 0x842f245e98042) (w 0x102e20587b88bcb 0x106a207c40f0f71 0x105c3dc441b8b0e 0x105620a87b8882f)))))) (q (q (q (q (q (w 0x15e22bec0210af9 0x842fe45798042 0x15ee010857a8bfb 0x1ee22fcc0210bf1) (w 0x841ad45b98b72 0x15fe010857e86b7 0x206235ac02111a9 0x161c48947298042)) (q (w 0x13ee2c384fa8e97 0x20ca3a7c5871211 0x25143dc47518042 0x17362e687b88eb7) (w 0x1bb23b5c0211315 0x269c3dc46ed8042 0x1e4e01089788f07 0x1ee23ccc021130d))) (q (q (w 0x270c3dc4425884a 0x1f4e4fc87b88f3b 0x18f23ecc9fd0f71 0x84418463d8042) (w 0x206601089ee900f 0x1d0a337c0210cdd 0x844c647438042 0x1d1e0108746904b)) (q (w 0x1ee2308c0210c21 0x1cdc3dc47318e62 0x20c601089c68e6f 0x27ca419c0211285) (w 0x27ec3dc48798042 0x224e50c87b890fb 0x1ee245fc5871429 0x26643dc48c5949e)))) (q (q (q (w 0x5460a887b8918f 0x296a46ac587142d 0x161c4fb48df8b0e 0x24260108ab691d3) (w 0x1ee2489c58714e5 0x8455949439586 0x50e0a187b8928b 0x1ee247bc02111ed)) (q (w 0x152c3dc495195fe 0x20d601088348a97 0x1ee24a9c9cf0f71 0x8428741898312) (w 0x164e01085928a1f 0x2892459c8b30f71 0x8450d49798042 0x208641087b8930f))) (q (q (w 0x1ee24c5ca6d0f71 0x161c589498d93fe 0x26665a087b8932b 0x1ee217fc2ff0f71) (w 0x29143dc499d941e 0x1b5601086d4934f 0x26e60108af50f71 0x1ee24e0cb3b0f71)) (q (w 0x161c5ad49c39692 0x24660108918938f 0x1ee2409c0211025 0x2dd43dc49cf96c2) (w 0x27ae59787b893cf 0x19924f7ca990f71 0x8410946658042 0x20ae010882a8427))))) (q (q (q (q (w 0x2a1a416c0211059 0x845cb49f38042 0x2456010891493ef 0x11c244ac0211129) (w 0x842f344718042 0x20062c388008bcf 0x1ee24acc9590f71 0x8455c49f997ca)) (q (w 0x23be01088ee93f7 0x1ee215dc0210575 0x845d049fd97da 0xefe2c383be93ff) (w 0x13b22d2c5870b49 0x840a744ed8b0e 0x283e2c38bf6829f 0x21c250acbcd0f71))) (q (q (w 0x8450248718042 0x285e52f87b8940b 0x1ee250ccb030f71 0x8433845678ace) (w 0x6601080188ce3 0x284a439c02110e5 0x2e4c3dc4a138042 0x106620c87b89437)) (q (w 0x1ee2159c0210565 0x846294a25989a 0x1c7e010871e9467 0x422007c021001d) (w 0x8446541098042 0x28f60108c289197 0x1ee2113c021044d 0x84498459d8b3a)))) (q (q (q (w 0x29160108c629263 0x28d241fc021107d 0x841154a358042 0x8411c422b8b0e) (w 0xba617487b88473 0x2ca4e2c9c50f71 0x844df40b38042 0x161c14f49bf8f72)) (q (w 0x10762c3841c853f 0x234a197c587065d 0x840c548d38b0e 0xeb61d687b88317) (w 0x2052527c0211549 0x844d948158042 0x155601085549367 0x258252bca630f71))) (q (q (w 0x1f5c3dc49618042 0x33606687b88faf 0xf7221ac0210869 0x26c43dc43dd8042) (w 0x296e56c87b89363 0x2eca3efc7df0f71 0x844e44a5f8042 0x1afe01086be9393)) (q (w 0x30fa395c0210e55 0x844cb4a638042 0x1a76010869c932f 0x2c3a534c0211601) (w 0x168c3dc45878b0e 0x29b60108ba68b47 0x1ee24f0c02113c1 0xa9c3dc46d38da6)))))))))) (q (q (q (q (q (q (q (w 0x27604e87b8854f 0x27b21c9c0210725 0x8459e49ed8042 0x18e03187b894e7) (w 0x1ee253ccae50f71 0x8423c42ad855a 0x1de010807688f3 0xac21aec02106b9)) (q (w 0x2f3c3dc42b18042 0x26ee4dd87b894ff 0x13a2430c02110c1 0x842d644e98042) (w 0x5e01080168b5b 0x99a214c4290f71 0x17ec3dc40218042 0x16fe2df87b884cf))) (q (q (w 0x1f2a2fdc6a50f71 0x1d443d846a5909a 0x213619f8c348f73 0x181c30285690b89) (w 0x18442798b508b8b 0x20de41b84e6950f 0x24c63da89310f55 0xbd23eec3fb0fb9)) (q (w 0x49c1888493106e 0x1f2428787c6906f 0x2a1e2ea8a868a1f 0xa5c5b882b50315) (w 0x267a0c5c66f0c76 0xb6a15ac5cf0a36 0x8da54cc33d16f6 0x49c4394aa58696)))) (q (q (q (w 0x66c0d98ad09567 0x1e7c4258a1e956f 0x2aee24587509573 0x2b0e44387b11806) (w 0x1ec2503c19b140d 0x25544c88a9708b2 0x2b6660187bb0efa 0x26442518a0b1775)) (q (w 0xf143034ae1863e 0x20d2573ca2d15cb 0x17b45e28af59776 0xcc40ec83c50c02) (w 0x242c1cf800d15ce 0x28b451d84570f62 0x242e28587b6873f 0x1ea44de866704be))) (q (q (w 0x1ba4356830b0652 0x1d445dd8ae509ce 0x24a41cf87af0926 0x6b4516834d0f3e) (w 0x116c3b684570f62 0x443d443298efa 0x28b43db8ae10a16 0xca43de89911776)) (q (w 0x1db422b87b1035a 0x1ab455c877d08b6 0xca43de859f0dd2 0x115c3b687b1035a) (w 0xca61a6877d08b6 0xe7e355886709d5 0xca455ccc031069 0x1d4a503c77d140e))))) (q (q (q (q (w 0x1ef20d4c1a907d6 0x1ea411b8ad90c3e 0x11643b681a9068e 0x1df450387b11242) (w 0xca460187bb1252 0x281e1f487b68653 0x2b9e135851b1699 0x297c3db85a50f5d)) (q (w 0x1e9c1888c031722 0xb2413089f494bf 0x27245d88393150e 0x15a40c78bbb0f66) (w 0xebc3d383110aea 0x6cc52f84fd0f6a 0x27d63de879f0516 0x27d43db88690ccd))) (q (q (w 0x6cc52f845b0eda 0x1ef43d3877d0622 0x21a63cf83290516 0x11643b681a914bd) (w 0xa2c43487b108ae 0x1e7c3de83290efa 0xdbc22b88de90d3 0x1edc245891291bf)) (q (w 0x244e6018b910ea2 0x181c1a1823d0141 0x8f62b28355121a 0x2eec12f826b1215) (w 0x8f424587510aba 0x237c3d881b31226 0x1df4188879f10d2 0x8f63de83290f4e)))) (q (q (q (w 0xd443d787f70f21 0xd0c518838d073a 0x1e9c494890d0c0e 0x1ec42b283550652) (w 0x2ae23fbc77d11be 0x20d2434c77d0366 0x1bb43a948df8366 0x294412d87ab015e)) (q (w 0x90412285ed0a26 0x2434303860103b2 0xf141a887911656 0x1e440e680370242) (w 0x2eec1a88b871656 0xd543d3848b11be 0x1df427187f709fa 0xde194886908b6))) (q (q (w 0x2af40908aaf09a9 0x1ab4422865906b6 0x1db401b84e70dd2 0xc440d9886908b6) (w 0xde19487a70efa 0x300c11b81a91391 0x1ec422b84590eda 0xc441aa823d006e)) (q (w 0x1ef419487a70efa 0x8dc0d989c8806f 0x28b444887b11806 0x1df418883551242) (w 0x289a0e6c3290f4e 0x9ac1388707024a 0x18ec45682f105e6 0x1b7c2d7858b0f6e)))))) (q (q (q (q (q (w 0x185c0fa8ae10dd2 0x25ec56c89910b3e 0xc440d984a30dce 0xdc19487a70efa) (w 0x6ac56c423d839a 0x1ec422b84590eda 0x1df40e68037047a 0x129416689de806f)) (q (w 0x4744aa85f90bca 0x1eec3be8319155a 0x300c31e87330e4a 0x13b43de411d8f4e) (w 0x11444ba87b7023a 0xca422b84590eda 0x8f61a4894a839b 0x2ae212dc97d0f6d))) (q (q (w 0x1df40e687b1035a 0x1ec40d6883489ab 0x17c22d7c77d039a 0x196637e89e3122e) (w 0xc2c08d8bd50c0d 0x19642c782f105ee 0x260c37486dd0c76 0x22a41a4879f0516)) (q (w 0x1ef2178c7b50f4e 0xca43d382f10d6e 0x1ec40d680370f52 0x1354516877d039a) (w 0x301a178c7b50b5e 0x9fe142850b04fe 0x21dc3d583490899 0x9fc3db82f10f5e)))) (q (q (q (w 0xca43d387b509fa 0x1df40e687b1035a 0x1ea426a8453145a 0x9fe2d78bbb006e) (w 0x312c105838d0a91 0x1b7431d86d105ee 0x124c2c884e70dd2 0x1eba178c12713f6)) (q (w 0x15941a482f10b0e 0xdc3d483290f4e 0x1df40e687b1035a 0x9fc2d784d5145a) (w 0x162c5f48ada84ff 0x128c37486170c76 0x9fc3de83190b3e 0x1e9c3be81ad0b5e))) (q (q (w 0x1ec401b87a90652 0x66c56d41ad839a 0x1db422d8c03106a 0x1ea40e687b1035a) (w 0x22fa01bc77d006e 0x175c41a41ad927e 0x2adc01b81cd8f5a 0x12dc45f427f8efa)) (q (w 0x1db2178c36f073a 0x1eac3fd83e51636 0x11431986bb06ea 0x1b5417a8c2b0532) (w 0x49c24d849702b2 0x100c1a387a71566 0x175c337863b0e8e 0x2b8c3a940458f5a))))) (q (q (q (q (w 0x6ac0d7876d02b3 0x11602287a90653 0x25c444383c511d1 0x9fc3d8837588c6) (w 0x1eec4948538892f 0xd3c4e5449b8eda 0x1d1c3678811092e 0xdc3d687af0bae)) (q (w 0x41c02e815a89ab 0x49c38f8945059e 0x1a8c26a87a70622 0x6c022863d0caa) (w 0x1df413f87b10136 0x204424b876d01ce 0x1ebc2eb87470d9e 0x1eda02ec0370f5a))) (q (q (w 0x175c1888b9107de 0x1d4c1a8879f1162 0x11424b89cb00ba 0x1b3c04d88110036) (w 0x1ebc3d685d70e8e 0x1df401b827f0f62 0x1761a589ca808b 0x17444688d318a1)) (q (w 0x1ea41a387a7024e 0x1b3c2018811008a 0x175c3be87af0e8e 0x9fc3d880370f5a) (w 0xefc4b8876c808b 0x175c3dd88e90a72 0x1ec425780370f5a 0x6b202ec04504fe)))) (q (q (q (w 0x1ec402284af10c6 0x228a083c03704fe 0x1ec4022810708ba 0x6ac02e410784fe) (w 0xefc4b8876d0efa 0x11401b84af11d2 0x2b3c02ec27f0f62 0x23a41df89711396)) (q (w 0x1ec402284af020e 0x2ba083c03704fe 0x22c12f81d90062 0x12ac1fa857d066e) (w 0x228c4a389370f6e 0x704006832f0cd6 0x20bc5cf87910296 0xd1c1fd87a7090a))) (q (q (w 0x198c36787a90886 0x18f43a3805d0e1a 0x153c1df89710eda 0x1df450788e9009a) (w 0x12bc0d687ad0bae 0xdc13f87b1008a 0xdcc2884031820e 0x232c2f6822b0f66)) (q (w 0xbc43d5860109fa 0xc44b98bb7077e 0x11425781ad020e 0xdc3d6827f0f62) (w 0x12b41dd81ac8063 0x1b3c40887af12e6 0xdc3d685d70e8e 0x1ec455b8990808b))))))) (q (q (q (w 0x1ef43be8045009b 0xdc3d685d70062 0x1ef4026877c808b 0x233c13b8a06809b) (w 0x6a43a9834b0f52 0x1eb42eb877d163e 0x1174231876d1396 0x1ef4022804d12e6)) (q (w 0xdc3d685d70062 0x25d450487b6808b 0xb2c35085f9094a 0x117c1a587a9063e) (w 0x1c94399877d154a 0x1eb42eb8aad0c7a 0x1143dd8955006e 0x281a026c0310f7a))) (q (q (w 0xc7c47a85f90aee 0x1ed408f87b680bb 0x12743d788d5177e 0xc8c53d41078d42) (w 0x25c402e81070642 0x1343c889cb01d6 0x17940fc87330efa 0x175c556863d0e4a)) (w 0x1eec4aa80370f5a 0x13601887bd008a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,475416732267682800230327599136),(1,155187536831858786468136517592989080600582),(2,27202970889757340920266758),(7,53174921293809348404454691480333893642),(8,1581233),(10,9187564043225508806808),(11,3164365419753731131055779013140502),(12,130868618266211813188427790),(15,11208425609),(16,531483586009358406),(22,1044962122310992040),(24,16979820659),(27,14429683827),(28,623994323613861535828511416337),(32,36574396877392163977420832),(34,16711385203),(36,544755279439118145865691332752),(38,123705528049687),(44,9187518997881372737648),(45,2072764),(47,1139547610694828146),(48,9887873682463994781706),(49,1058472916428152946),(55,16711950422),(58,117578587760862821385158673),(59,15975173127648921772049),(67,23575750664013640577925126),(75,1040445326933483655),(76,1085484070107070607),(77,1540294300586926150),(78,1139527816330846322),(79,11843296142911737389103),(80,15772262570),(86,8117414166479464726673),(88,309517350985362219609727647761),(89,1657386792527667271),(93,777460801270952862130324717608),(96,544757697290793403921059741836),(98,10403111055),(102,1139547605325471858),(103,116010960453811),(107,8117409665079062012051),(112,304924905965468774488509382595634906923144),(121,716158662482206859),(122,87421443301514),(131,63142893871844625496440933933600178205),(132,117277610963797497126060049),(133,66499000698567076326113426),(142,74960263707532697849962521),(143,4612231017211802509372),(154,1824007880823758854),(155,747788326361744865268194467854),(160,1035945575932190859),(161,990912325082046578),(167,3579082731498653696032),(168,986399381619105906),(172,15100747792),(175,475416732267682800230327386141),(181,56825306493165181198278795),(185,66497783073830679860101260),(188,856755456439438584738924994591),(190,1288047087694594070),(191,1288047087694594062),(192,1288047087694561294),(193,1288046537603203086),(194,623994323982787374919075618842),(195,1139531115805270173),(196,1139531115939446898),(197,35667554911698757915942959),(199,9187564045975429071022),(214,990912328907702387),(216,1085496717980844237),(230,117655462486048),(232,222104838832168),(240,1765436345381347334),(245,16175079639),(249,13208400238163494641705),(251,9335115471767922434203),(253,136904030470348),(255,1080959577744744497),(258,15101255887),(259,16108036281),(262,32340684347767820887670790),(265,531451147463245862),(269,1085496717980590253),(270,1139539913509134509),(271,7453326875124634099821),(272,1058470171138973835),(273,113813212414094),(275,531483586479079466),(277,63227757641750),(280,1414190210337841178),(283,136352327991353),(284,37782510941182860168790047),(285,129206173704365),(286,106112536010767),(287,9298240006267967611082),(289,309519165923789298674753200160),(292,1540347078956998726),(301,131949314973728),(305,8892393622247848026330),(307,1085496718316494962),(316,33851841631294956146851856),(317,1121528813870309552),(318,9335137998015349252265),(319,10469924961),(321,3579082717203458818077),(322,139104932995265),(325,128655343083563),(327,123159665287320),(328,8855301948225745174700),(329,9150666053678626553970),(335,9335038907277064642675),(336,99517816004722),(337,102816350888050),(339,76473745587108479151587442),(342,8523364152535822884978),(343,14905532195049669197853),(344,170160791906136730934856969286545731371014),(345,11806208973589243486237),(346,108203325485551235583762470),(347,102266997989522),(349,4353724366160713220113),(350,139102986346675),(353,136904768463029),(362,37783285803501053144195089),(364,626470204061668936626499461265),(365,106115288629401),(371,1121530463137374361),(372,5111783787106199814656589785342066),(373,136352328261805),(382,1139540462862295195),(383,5030621957716767762566969776496754),(404,123699420471325),(407,9335156006915562758259),(410,106115557032093),(413,139104396075233),(428,4464643552721047658529),(429,1441187618913452064),(430,53170438334111096570304130470648160262),(431,1441187618644951072),(432,1139547611298881761),(433,15906717873),(434,112711619043343),(435,14631461015),(438,1581102),(442,139103321661555),(447,968387729405624455),(451,8486470661086043594866),(455,8670987648569691291822),(457,4353724361212508241945),(461,1139539912234213546),(463,21542740000),(469,8634067138824709456076),(470,1139531116543623282),(473,15053101672080754696236),(475,129207314800844),(476,11806479192865622065184),(478,995415378242396298),(484,1139547608681250930),(487,183623744045126),(488,183623744045070),(489,183623744012302),(490,1504245711217672206),(492,932350686586437665),(494,7600707141588010393626),(504,131956429406411),(505,123159598186640),(508,131956429529232),(510,826971452515137567476683431967),(513,3514715),(514,34759827421229969580310534),(517,118211795902578),(519,120410819158130),(520,52174409879666170436268455658409508870),(522,118211661160562),(523,120410684416114),(524,1139547610090717298),(525,963886882650996851),(526,119860928594035),(530,9335133493865563725938),(532,121510330515570),(538,37782879903088132489469969),(541,102814001127439),(543,1540295949585891398),(544,1540278906820018198),(545,1540295949585891350),(546,1540295949585793046),(550,8523413693781327339694),(568,4353868500592926908441),(570,1558296054712647754),(571,27808651527870649867649038),(572,4353940543891233431584),(573,1558295504352788506),(575,31131758528153741401669642),(580,76473561110659443088392348),(582,1747449987975569480),(583,66496823753066854281781387),(589,9335169477575424090144),(596,29017651170518961222123548),(597,8670983144970466771151),(606,10551929455767118389273),(607,1139544862318485723),(613,16980476092),(615,1032479775902164654429017956383),(616,8634089656823047635058),(617,15101231182),(619,12987016787981905813536),(620,12765628834750780792858),(621,10551947470165694996494),(622,1504258906229694478),(623,129207784546506),(624,1040449725516537879),(626,563016480385097815),(627,193520556802080),(628,531478088451104797),(629,23623114784),(630,139103322169459),(635,129208120270962),(637,15436898419),(638,15705333875),(645,1121528813870227632),(647,70730646787462470421659686),(660,297137346941367964621597106216),(662,11806997106822836772896),(664,1121524412400894064),(666,9150666051479267893455),(669,571966081251154743316013768764),(671,4353787411606687440922),(674,1139547609016713330),(677,15772434546),(678,32342123337914160232185873),(682,14020088509751536082989),(683,1932087675817869326),(685,33853944816850376856051752),(686,3579082717203525926941),(688,8892389113699881304269),(689,1085466478122467473),(691,9335174026808475754610),(693,1139543211641249949),(694,113259361591311),(695,1053963273782313099),(696,954876932133216271),(700,202317723697256),(701,1657386792527921200),(702,202317723697200),(703,202317723664432),(705,29319845736432572427624479),(706,10551893411576533925905),(707,626472924181629545439391236211),(713,531488535422451794),(714,503638009949164751317350483943600819634216),(715,1040449725315334286),(716,134705409843314),(717,134705409581170),(718,9039895508444775866482),(720,134155586650226),(721,9335043405376784760946),(722,9335169526510470668403),(725,1823983689688825871),(726,66526963752992),(728,37783396502006285545832488),(729,1657393389933256752),(730,297140974715081595626671513649),(731,139104933027954),(732,136905641074802),(733,136905640812658),(734,139104664330354),(735,9335133493863415980146),(736,9335174029561348980940),(737,9335174029561348718773),(738,1139543211641372853),(739,105565599809583),(740,66527366488096),(741,64878770192432),(742,9298276030116244635762),(749,15053083661530871677014),(751,864757654747660310),(752,76473413581743949264609484),(753,7121289985950399856793),(754,1693419988264583272),(755,931005871798895159290219675704),(756,1693419988264583224),(757,614090803521236679880784412704),(759,66528373121056),(760,13355929156955920621615),(764,1711436585663037500),(765,15772475506),(766,1711436585126035516),(773,12322780866295170981919),(774,11806479192865622130720),(775,954879131560116373),(776,3473526),(777,711652313672458273),(778,309519165923766780676683456544),(780,1058472919313989746),(781,66528037625912),(782,193522167455776),(783,76472675203018157963280416),(784,65894058065304361803972639),(785,34155069282441684479819793),(786,37783396411922745173442592),(787,213856219643910),(788,4612194984015327363120),(789,216055242899462),(790,213308745809960),(791,220457719136328),(792,222652312666118),(794,224853617901608),(795,34156139337718097458356256),(796,4612122900030191558685),(797,3547451),(798,3383414),(799,105563720646689),(800,3318029),(801,309514329630111447007919161370),(802,27918860406),(803,113260301246479),(804,1017933926738837618),(807,279794095989311702883111190548),(808,3547417),(809,11806461178465904492561),(811,3416349),(813,3383583),(815,36573216146123571549315086),(817,3514655),(818,4353787403360283082769),(819,11806425149670160719904),(820,216057524879400),(821,139104395993307),(822,220455571390504),(823,3539062),(824,4422075381112613534924437964709910),(825,3186983),(827,3186987),(828,8117283551094550700171),(830,12618117929806504124441),(832,3481903),(833,531481386717667342),(834,3547439),(835,1585329197751697440),(836,16980123805),(839,94905288935630121780789279),(841,8707921672961107804332),(842,34153888587224431340994577),(843,37783101309056310470500381),(846,37782916774041237999403034),(848,14020088512500852293692),(850,8855301948774091194429),(854,3547457),(855,3187043),(856,28110587807869520008265734),(857,3285347),(858,531442350296317966),(860,222656742391880),(861,224306009833544),(863,36574175471421786570489870),(865,3481935),(866,3514703),(869,3383639),(870,3449175),(871,3514711),(872,3383643),(873,309519467786282299260091490318),(874,531457745338384410),(876,1585335794821455904),(877,26296350451642499535708185),(882,3023201),(885,3285353),(886,436892596644823057),(887,1139534415481421978),(888,3449191),(889,3481959),(891,563014831117656096),(894,3383659),(895,3416427),(896,3481963),(899,14020088508102268911676),(900,37783285803501053144326176),(901,37782879903088132691189774),(903,13651153631026661179442),(904,139104597278781),(905,11585118278274758623261),(906,123709756252314),(908,11142315338119445266446),(909,3449203),(910,1824026575072108616),(912,11585037196439035527179),(913,563014832191529008),(915,12765561280206010277919),(916,19647110820264355939139598),(917,4169450585156269506592),(918,9334903784441547784225),(919,9150643517534453555314),(920,124259646742642),(922,563016481593065532),(923,124259109585010),(924,309519165923766794971609792538),(926,531486884947001423),(927,94909310753730187271462938),(928,4612217506962676211772),(929,3440758),(930,2914918847612801204241),(931,3506294),(932,23879015370781403396653070),(933,1103499570611110003),(935,136355884990579),(936,64877696352288),(940,927828394320977935),(941,1017933926604423282),(949,436892599530864672),(951,9150422813657874776121),(957,8892344059006942453791),(959,8043618172539943247899),(960,4612208489316584226848),(961,1139547610761887858),(967,5903674260600472608903),(969,436866758121570326),(971,8043708259925788049435),(972,3579082731498653351962),(974,1013430327111688306),(976,1504255607157899334),(977,193520556580895),(978,9150639005139001606187),(988,123153221910560),(994,4746638510286148794878871739301920),(998,105563720744993),(1000,1135009371148263485),(1001,76171477279255118197964914),(1002,11806997106822568337440),(1003,1139547609687761010),(1004,1139534964968824946),(1006,104579868404599722252656671),(1007,9335174018562608398450),(1011,1117015867252465760),(1012,136354878636151),(1013,4464548965583463874585),(1014,9335137998015014060238),(1018,9298140900131283918875),(1020,9298240005718076661856),(1021,15100747854),(1024,136354877857907),(1027,66528373276728),(1028,7121285486749087408273),(1029,13208413754460270772294),(1030,11142342353119804121105),(1031,2629919),(1032,1540294300586926102),(1033,531460494184546336),(1034,34155069282443883503108113),(1035,10551947470165694996502),(1036,931039717331014837722797621320),(1037,3449209),(1038,3088705),(1039,91282459710525253729247246),(1040,8671014676764995207282),(1041,3383599),(1042,3407990),(1043,66528239034471),(1044,8486484160886587252763),(1045,29319845736439718850330655),(1046,4353787411606687440918),(1048,531442350296350742),(1049,4612172457219889520669),(1050,7919640608),(1051,29319808725842586815954973),(1052,1058466873409683663),(1053,1117024664487215302),(1054,1736907),(1055,56631359103008),(1056,66528037625904),(1057,14228775057),(1058,3547423),(1059,37783101309046414865981457),(1060,11806425149669892284448),(1061,96718677764131256539545629),(1062,1139514621050552477),(1063,1860115302789636166),(1064,16643973207),(1065,16644751479),(1066,116562125701262),(1067,16644882551),(1068,11142315338119512449038),(1069,1008911880251637793),(1070,842271545871089778),(1071,4206091864026900660242),(1072,19647258443765338347929626),(1074,264946977058585738679398121486),(1075,3514721),(1077,76167639734914062353915951),(1078,166581313781774),(1079,117657944973335),(1080,3579082724898160984081),(1081,517964540790104090),(1082,4169432588349073522705),(1084,28723585139),(1085,3416379),(1086,1062978720179503218),(1087,5111711971772808855189187672096916),(1088,32342344752912628957028366),(1089,87421711769734),(1090,3099395317540793450536),(1091,16980386013),(1092,15101305051),(1093,15101231311),(1094,15101190297),(1095,1139531116141191322),(1096,14430077081),(1097,777500097263769101223275757627),(1098,19647258394225192422604814),(1099,12765709902292852490266),(1100,279807093454505574191325200401),(1101,120407194820742),(1102,123155906043937),(1103,129207784546474),(1104,1585333595798102048),(1106,35666521727369954298380310),(1107,15100747895),(1108,16980353243),(1109,2892119),(1110,3416445),(1111,213310893555784),(1112,1302586),(1113,1139547610090455154),(1114,4169401053257620783118),(1115,136903090446481),(1116,3383631),(1117,2892111),(1118,3416411),(1120,23878867747289217819189265),(1121,1085494517078286505),(1122,9335174030110098088050),(1123,9003029041347177382002),(1124,35666521727369954298372110),(1125,56630687948822),(1126,12618104427804050997327),(1128,8486340029205837258813),(1129,1139539913441747059),(1130,8670983144970533838963),(1131,8855446075509857976462),(1132,3481969),(1133,1058473471284658290),(1134,129206173802669),(1136,109411541598346),(1137,1044962121573064870),(1138,34456304550111119189278738),(1139,128657491845258),(1140,1139547061006073971),(1141,932332543839166602),(1142,4169450606599229530144),(1143,66528373178424),(1144,309521584218150400545941585952),(1145,136905573728361),(1147,19647258394225192691040270),(1148,64877696131104),(1149,15348200029416728420384),(1150,990912328639144095),(1151,1058466322848465038),(1152,1693489814769115192),(1153,1139543212648317098),(1154,1139544862318485724),(1155,139102919475402),(1156,27716903015),(1158,139104060407989),(1159,71335294236807155785498762),(1160,103916332540050),(1162,2398328957001978265617),(1163,139102985756733),(1164,4353913519544891490351),(1165,1139543212648366256),(1166,1080943079768596527),(1167,11806479223652350337056),(1168,15101255884),(1169,13577366650333239771233),(1170,1040449725315760270),(1171,7084252354570109820987),(1172,221),(1173,2007244),(1174,968389382498336903),(1175,14698496154),(1176,8634004032897743020074),(1177,1139544862251368668),(1178,1842040971433844776),(1179,9335151511563212128460),(1180,109412398870107956041179215),(1181,1008911880251736097),(1182,16980476117),(1183,120960977641674),(1184,1040455772025503878),(1185,129208120156274),(1186,11806208973589042167833),(1187,1139544861244612796),(1188,79167991570447),(1189,95667175546895),(1190,120410617782426),(1191,10551929459065653248025),(1192,8338914727845094899826),(1193,76171182131349938308202610),(1194,68727597850680),(1195,1441187618913386528),(1196,1099007517198532722),(1197,1292566082363932698),(1198,15680295474736128606282),(1199,76473561092630749182853276),(1200,436866758121570318),(1201,11806479192865420607517),(1202,16175079440),(1203,1085497268139204777),(1204,1540350927046369350),(1205,4169432570757491458065),(1206,12987043809579670102048),(1207,138542827675707),(1208,15101165721),(1209,16711950540),(1211,37783101309038718284464145),(1212,27716902999),(1214,64878770135072),(1215,10551803340134145040406),(1216,1040449725517127830),(1217,193521630584864),(1218,1008911880251703329),(1219,4353724367810047770653),(1220,1139539913509298381),(1221,1099002568590942322),(1222,1139534962686836850),(1223,8670987639222433071242),(1225,119861130453143),(1226,9298280536463375671411),(1227,4353913518994531672090),(1228,1139547610493157490),(1229,968389382498762887),(1230,1017928976990093426),(1231,108203214805083494590242854),(1232,1044962122311319758),(1233,1040455772629491847),(1234,626472924513770032253898473670),(1235,1139547610761879666),(1236,94904624852840169098043423),(1237,1058469622188753101),(1238,4612217478921505341472),(1239,1121523314097250473),(1240,1139543212648308850),(1241,19647258389713345988214801),(1242,139104597410017),(1243,626468692387795519981942587530),(1244,440744437271403397362414485530),(1245,581898015011997952938223919218),(1246,3579082717203525926944),(1247,1032495794575179479080858001434),(1248,120410952908914),(1249,1139534963089514610),(1250,1139539363686375538),(1251,9335169517714377220211),(1252,531460494184611872),(1253,117658348617751),(1254,1139544860908806301),(1255,1139547609687883890),(1256,76171182131347190535807180),(1257,87420973490319),(1258,225331384385924658206408327174),(1259,1139544862318362829),(1260,1589876225336541216),(1261,10551929440373620023313),(1262,869298643810885777),(1263,37783396483989687744757812),(1264,960756330244797690802749276192),(1266,9187564043226314358990),(1267,1139547607540146290),(1268,5050916748228279694518374927654944),(1269,1139547610694869106),(1270,4353724361211904253969),(1271,1058472919582457970),(1272,16980353181),(1273,531457745338318874),(1275,23878683284360327426474001),(1276,1058469622188793970),(1278,1139528917520367730),(1279,4353841461399285653526),(1280,15090940898005362073618),(1281,1085496717980950733),(1282,11807033183448947097632),(1283,15101173872),(1285,5050916748228279694518374927663136),(1286,134702188298408),(1288,37782510941167465194053654),(1289,531460493916110880),(1290,124255217016946),(1291,8634067138824910782578),(1292,990912328974811250),(1293,76473745587107379573063794),(1294,120960977158219),(1295,1531968),(1296,14832853149),(1297,136904768422005),(1298,8634089657373205602418),(1299,32038452888361113923944458),(1300,129207314841803),(1301,1085496717980852429),(1302,16711868620),(1303,16711778457),(1305,19608283304225738142793010508399329298),(1306,66194370752553738039459862),(1307,284744042610167870445854998534),(1308,1139540462862344349),(1309,1139547609687875765),(1310,4169450592853790425102),(1311,27506087995559712257204238),(1312,1139539913106366621),(1313,37782510941170765541015584),(1314,531478088450834461),(1315,309512515282083774287235506198),(1316,130306826453197),(1317,856711332602670283501880361034),(1318,1504330932227366926),(1319,56630687948814),(1321,4169432588350281605152),(1322,119860593516682),(1323,1121520566325100658),(1324,120410080518298),(1325,1139531664151781490),(1326,9150666051479267508390),(1328,4206114382025037512722),(1329,1657386792527601681),(1330,16174973135),(1331,139104396075212),(1332,4353841461399285653518),(1333,1657393389933256808),(1334,157786428899360),(1335,9187564043226314031272),(1336,1044962121035858055),(1337,4353913519544891465754),(1338,1941716),(1339,85768014127131),(1340,129208120082546),(1341,2361439975203838165016),(1342,5903674262249538740366),(1343,1135043460707532914),(1344,986402131471908998),(1345,16980541676),(1346,8855473096552094556231),(1347,517973337956999210),(1348,225322920576877649162462814222),(1349,16711950543),(1350,106114953126033),(1351,120410953375858),(1352,136353335009399),(1353,134154512908402),(1354,9298240006267967209642),(1355,136349642924089),(1356,5131994381678654996955002714620049),(1357,70730204160225928333607050),(1358,116012369887374),(1359,945853786672275573),(1360,8671005660219421343883),(1361,13355924648408021327914),(1363,123709890945181),(1364,9187518989085011468460),(1365,1747432393037717551),(1366,136347831410803),(1368,15101304989),(1370,1819489987075645487),(1372,136347160158240),(1373,121503954509856),(1374,1433630),(1375,1302574),(1376,113809185431598),(1377,1139547059998580768),(1378,932356186829086859),(1379,119861130453138),(1380,990912328102273181),(1381,15168348274),(1382,7084401006901038776476),(1383,1302592),(1384,524318),(1385,79172421034033),(1386,15101190256),(1387,120960977551507),(1389,1581086),(1390,16712081633),(1391,1044962122311000233),(1393,15100747921),(1394,139102986543292),(1395,36574175471427283189096480),(1396,2312459644815663563120083462258719),(1397,1139531116476752026),(1398,1657386792527601711),(1399,16174973073),(1400,139102919475354),(1401,1360178899908419598),(1402,126451555508256),(1403,38219199569457789008807764962986541190),(1404,123159128400016),(1405,14698561690),(1411,1139543211104501917),(1412,1657386792527921249),(1413,164378196393990),(1416,1135030266232471708),(1418,32342123337929554938683406),(1419,8301958174457740894356),(1420,1139547610761625714),(1423,15101231249),(1425,8855419042361449373723),(1427,279807093454708262015361998880),(1428,990912328639144093),(1430,123709756498077),(1433,1531950),(1434,1085491215857999887),(1435,15101255825),(1436,846764701413179532),(1439,86446239585456102966550542),(1441,8633778867208884707359),(1442,233104854663281),(1443,6125438744705404038538038238920710),(1445,1504261105521385486),(1446,508963939007463456),(1447,119850727104539),(1449,1751932692720738310),(1450,1121530463808970936),(1451,4612217505313006043178),(1452,1085496717511073962),(1454,8523188491806907154567),(1455,8117526762517664342156),(1457,113643491687329515422146616),(1458,13356510121307851415599),(1460,213862125977699),(1461,139104396091604),(1462,1860051523129196614),(1464,11585037196439035723823),(1465,1058470171944542347),(1467,86441553765684210439553055),(1468,19646963250823612227272719),(1470,1433658),(1471,139100905775168),(1472,1121528813870096557),(1474,136904834941030),(1476,9150620967646654177296),(1477,15436013655),(1478,123160135123096),(1479,10551893420373096783894),(1480,4353940543891501867040),(1482,3172948079714691530758),(1484,1585329197751197713),(1485,119859249930267),(1486,9298140877039728304144),(1489,76472675437228434505547921),(1490,1134971983793709088),(1492,66498483964537087903039633),(1493,76472675473257231524511897),(1494,720662262378037388),(1495,15436791927),(1496,4353868486297396838429),(1498,1139539913509339343),(1500,1044962120432033961),(1501,15436013683),(1503,16175079577),(1505,15237573604870793191453),(1507,1058466873409659027),(1508,132506923524303),(1509,1324114368828596230),(1512,4464621025926280765472),(1513,136354475909272),(1515,1058470170803527819),(1517,1040449725651345550),(1518,13826056343),(1521,1414224295265525786),(1523,11584825526706189361181),(1525,5821333838919515698717910129434638),(1527,1139531116342124698),(1528,455612715245090992391564951686),(1529,8117553796213210980506),(1534,10551893430268634284049),(1535,76171182126821595641552928),(1537,16643973235),(1538,139104396075196),(1541,27808651491857247890653213),(1543,10551893412126692392977),(1544,10551830369978246414353),(1547,1049400842094247968),(1548,10551803340134145040398),(1552,194069104476174),(1557,12765664862997775466522),(1558,87416476147727),(1559,128658296430691),(1560,1292583126337929242),(1561,2914918847612801204238),(1564,10551749296938616569873),(1570,5903665253400882323599),(1571,66496823744058005826723980),(1572,544741980111323183732053065862),(1575,12765628834200420999194),(1580,14905261979072161218600),(1583,13577366650333239451695),(1584,16711950481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c202ec3191161 0x17431e8733020e 0x1df401b87ad0bae 0x1ef43dd827f0f62) (w 0x1ac2075c0450062 0x149c118837b024a 0x1db4166811d0c6a 0x1ae43d386f901d6)) (q (w 0x122c25388fd0d76 0x1df402e86a10bf2 0x7e4337863b0e66 0xe2c40887af12aa) (w 0x1c943dd85e50456 0xfec0228aad0c7a 0x1ec4026844307fe 0x1ef43a386cf04fe))) (q (q (w 0xdc3d685d70062 0x1eec00b876c80bb 0x1ec40268811008a 0x1ef43a386cf04fe) (w 0xdc3d685d70062 0x41a00bc05d0f22 0x25c41d786b9055e 0x110c1c583ff002e)) (q (w 0x9fc3d8804d0456 0x2ab44aa85e503f2 0x1ccc36780450f76 0x1ef431e87470e4a) (w 0xdc3d685d70062 0x1fc0c140178efa 0xffc457840516a6 0x8ac221838b06f2)))) (q (q (q (w 0xc63a386cf0cc6 0xfac01bc56d07a5 0x1163d586c50f22 0x29ec348855516d1) (w 0x1c3c2c9829705ae 0xc4022843906ee 0x22341a387ab0f4e 0x1ccc3a3879106aa)) (q (w 0x17940fc87430e36 0x173c2d4863d0e4a 0x11643d6810512aa 0x13d2018c971075e) (w 0x1abc3138b530e42 0x18b42ac8818808b 0xc4c2fc80450dea 0x206418e811e808b))) (q (q (w 0x1acc375866d09ea 0x1404022829b0d16 0x10e41c5870f0b26 0x18ec3a1871b0e66) (w 0x1c942f281f90cde 0xb2c2e785a90c7a 0x11607680ef12aa 0x1edc3d383130e81)) (q (w 0xfec5df8b290f6a 0x1eb44b4843f11aa 0x12a449a8734809b 0x204422183ff0d76) (w 0x1ea4026838b008a 0x1eb455883af0062 0x5c0ab845912e2 0x1d1c367879109c6))))) (q (q (q (q (w 0x18f439285e503f2 0xc64aa85cf0b52 0x164a008c01106d1 0x1ed4210869309e2) (w 0x259c3db874113be 0x1a842fc854f0692 0x441858339066a 0x1db411b82cd0396)) (q (w 0x1ccc2f285190062 0x255431e82c70e4a 0x5c2ee85cf0b52 0x46c5f987aa8063) (w 0x31843a989db0b0a 0x204422187af07f6 0x175c3a386630d9e 0x1eb443784c30eda))) (q (q (w 0x1eec22b897308c6 0xc63c880170062 0x1e4435a8a8b0ad9 0x115c3d685d718c2) (w 0x31844378753033a 0x1163b6879108ae 0x1ea4197833d128d 0x1ebc242811b129e)) (q (w 0x1b3c33e881107f6 0x1eb443787470cc6 0x1eec3b684c50f22 0xc43de80451806) (w 0xc43de84ed002e 0x1b145a587ae808b 0x1fec4e387b50ada 0x2b8c453888d0e8e)))) (q (q (q (w 0x1ef4022846311a6 0x18ba018c7910062 0xac43258475092a 0x1c3c00d80b901e2) (w 0x5dc20088110136 0xebc22c87ad020a 0x1d1c20186cf12e2 0x22343d587430e36)) (q (w 0x2ab42f28523104e 0x18f439283750f7a 0xc45df87b7114e 0x106a022c4630f76) (w 0x4fc241816d0186 0xeec1e380450f5e 0x11644b8845f1562 0x11600b8031037e))) (q (q (w 0x1b2026c13f0e29 0x64412280470146 0xf6a023c16d02de 0xe344ea87ab012a) (w 0x11c08d88831856 0xdcc00d80e301ce 0x1b3c201843f0886 0x300c3d688790802)) (q (w 0x117422884330f76 0x1ebc3b6836f083e 0x5c0df8045009a 0x284145401b8062) (w 0x1e7c0da89f70416 0x11e1a583510f52 0x145202ec6cd0e85 0x11c3b6406d8a32)))))) (q (q (q (q (q (w 0x1eac58f875306e2 0x11409e801b1116 0x25ba04dc031002e 0xd2c16287a90c12) (w 0x26c1858b170182 0xf14022813d0f4e 0x6fc00d8371078e 0x11a04dc031002e)) (q (w 0x26c0b8834f0616 0x222c1e387530f56 0x6fc00d8371163e 0x1143b680170062) (w 0xf041b8401b9252 0x109c00b814902e2 0x1eec11b89548063 0x21bc2eb8a34808b))) (q (q (w 0xf0451640478f5a 0x1ef4307816d008a 0xc419983270656 0x5245648b29084e) (w 0x6840238a21002e 0x52400d87b10eda 0xeec52c4031802e 0xc400b81491122)) (q (w 0x2ca42138464808b 0x6c3d887510916 0x11e3d685d7002e 0x11c04dc1a7143d) (w 0x11e022801b0f62 0x296420d83c1188d 0x28bc230894d0972 0x5240188045008e)))) (q (q (q (w 0x1e8c3d44031802e 0x1b7400d87b1068e 0x1e443d685d70c7a 0x6c04d87b0808b) (w 0x116c3dd8c030bde 0x1e4400d87b1008a 0x1a451d80c0808b 0x11e199836f17a6)) (q (w 0x10c400b801b06e2 0x122c00b83330c0a 0x39e2eb84708137 0x300c51684c9008d) (w 0x68400b809b0ea2 0x1ebc3b680e70f5a 0x11e00d87b10062 0x181c51d83cb0181))) (q (q (w 0xccc51684530992 0xb140eb80488137 0x2f4c56186050e9e 0x5c19980470136) (w 0x1db407387ad0342 0x6c3d880310f5e 0x1d4c03b8b32808f 0x32024c3470f52)) (q (w 0x46c0a2817d09c2 0x1074024806902e2 0x21145dd801701ae 0x300c51686d90dd2) (w 0xc43d787bd0dee 0x302024c01b0f62 0x28b400b8049078e 0x1ef437b8c0308a6))))) (q (q (q (q (w 0x39c3d681a1008e 0x1ec401887af0eda 0x87c3cf40498036 0x53c3db838d0cce) (w 0x17f43d485891416 0x124418583270f02 0x1ba43568c031776 0x26e36c86df115a)) (q (w 0x1bdc04d89290091 0x1db40d080470f7a 0x5c01887af008a 0xc63c8801b0f62) (w 0x1db43d482e50021 0x1ef2022c1a1034e 0x11e185833d0d42 0x7e418b831514f5))) (q (q (w 0x2ab44aa87350bca 0x2a62024cc030f76 0x1d4c3de8011022e 0x6840d2876d0092) (w 0x1ec400b8751008e 0x1ccc39287bb0036 0x11e3d48c030c7a 0xb1c40385a70c09)) (q (w 0x1652024c33d0022 0x47c2918559052e 0x259c3db89df104e 0xc2c19a85f90a9e) (w 0xb1c0fc85190022 0x2554250849f0bca 0x11c02487bd155a 0x6c3d880170f52)))) (q (q (q (w 0x18f439987250f76 0x1e8c60187430e36 0x1ec4601863d0dba 0xc43d387910036) (w 0x1a0c3d940319252 0x11e3d689950bae 0x1ecc535887d0f69 0x127c1e984dd0a52)) (q (w 0x1d1c39e870d0d8a 0x12043d740498c7a 0x17cc4d0853b0b32 0x2e2c43e852f0f6a) (w 0xd943d580470092 0x24a41e288430776 0xebc1f687ad0f6e 0x1774517845b08c2))) (q (q (w 0xd2c3c883490616 0xcd40f7833d0f7a 0x66c3be82e506d2 0x11e0c9834b0f22) (w 0x1263be848b0505 0x287a04dc8430ea5 0x1b7427540d780ee 0x1d4a075c65b01cf)) (q (w 0x11643b683eb033a 0x29d430340f19242 0x1df43b6833d08aa 0x22740cd81a10f52) (w 0x3c63c880f10f62 0x41e0d081b715a1 0x1df40d5819515a1 0x41c3d884c5023b))))))) (q (q (q (q (q (q (w 0x5643d8411f8eda 0x5160d981af024b 0x2b6c0cd81970249 0x47c0a2c1450f52) (w 0x56630d87b2823f 0x47e08f89f10ef9 0x3c42d38853100d 0x443dd82c70c0a)) (q (w 0x22743d4833d008a 0x1ec408f81930f22 0x220c624404595c6 0x22605180890116) (w 0x28e044810f0321 0x28e051816300b5 0x3d40ec82030231 0x5d433c833f0682))) (q (q (w 0x28e04480af0146 0x3d40c8816500b5 0x22604480a300ca 0x220c5d18bab03b1) (w 0x114044802f0066 0x1df2022c11f0326 0x1db2022c045028a 0x562044c045023a)) (q (w 0x109c21287b712b2 0x24ac00d87bb046e 0xfac6308b1f07de 0xd2c3d481b70f62) (w 0x1ea2051c0450eda 0x28c3c8819f0d12 0x116022876d0112 0x444b88117162d)))) (q (q (q (w 0x69419e876d0f62 0x64c3c8863f033a 0xd2c044c0450ea6 0x1e7c03d8a4c8147) (w 0x1b143d9835110fa 0x1ebc2e587470a36 0x1eec0c383c504ee 0x6c4b888a70f6e)) (q (w 0x2efc231845f107a 0x1ec43b6888d0ff6 0x28c3d481b9036a 0x22602287530112) (w 0x1df40cb81af15a1 0x11602287530112 0x66c0cb81250ed9 0x1df41a58791032a))) (q (q (w 0x28e43e87b28113 0x1ea40d983290f61 0x2272044c77d0112 0xda400687a90f1e) (w 0x64c0b3816101aa 0x2bea078c08900ca 0x1ea43d7836902ca 0xdc444e84e5084e)) (q (w 0x28bc07a87ad0f76 0x1ec407881191122 0xf1c02287bd0326 0x25c4055808900ca) (w 0x19e407a4065878e 0x2b44ee87a9113a 0x2240c981191252 0x9041a783448157))))) (q (q (q (q (w 0x64c494817081e3 0x8ec487410f8112 0x18a41b887b5078a 0x1ebc52a83510922) (w 0xc4c087813b027e 0x2274078834f0f4e 0x2bbc54687b70f52 0x2ac06e80db1086)) (q (w 0x2bc12f8ae30f62 0x1143de819300ca 0x1c2c3da40ab8112 0x113c14987af07f6) (w 0x119401885331432 0x9c011820907e2 0x1c402287bd004a 0x22419a87ab0f62))) (q (q (w 0x64c44e87a906d2 0x26e439787b4804b 0x124409887390e6a 0x14402984870f5e) (w 0x24443dd8025001a 0xc2c0b481630f4e 0x1ea41b48809008e 0x1edc4e98791113a)) (q (w 0x3544218aef0f56 0x29c02287bd01ba 0x22457187b10156 0x31408c40258326) (w 0x64c0328025175a 0x2272012c0ab0112 0xcd459c402795c6 0x45c044819305c2)))) (q (q (q (w 0x2bc57782908063 0x274c09c8c44808f 0xbac44e8351008e 0x224403480310f52) (w 0x64c22c845508b6 0x14601281170112 0x44c09c8c450321 0x64c0138053822e)) (q (w 0x9e3d480250112 0x2b2032c36f163d 0x2bc02389290482 0x19444e835113a6) (w 0x2240c9836f004e 0x9e3d48025022e 0x11c4038427153d 0xd3c02989d3056e))) (q (q (w 0x1eec42982eb06a2 0x9c4b88a2f113a 0x22402287bd0326 0x1ea40288025058e) (w 0x11e15b8a9e804f 0x21fc0b782b901a1 0x10bc21380470272 0x64c08b80450f7a)) (q (w 0xdc40448113069e 0x22743dd8853100e 0x9c0348971145e 0x9416380890f52) (w 0x19c018402780a2 0x94044802705b6 0x642013c0a5004b 0x1ea444e88830222)))))) (q (q (q (q (q (w 0xbc0448193066a 0x2b8c01380250066 0x4340b580f48063 0x2240c988830322) (w 0xc40138025005e 0x4545468368804f 0xbe044819301b6 0x5d403380a90bc5)) (q (w 0x22743d4802f1252 0x945718031004e 0x2082012c0890326 0x1ecc3da80278a32) (w 0x1eec35f88470b96 0x118c3d5826d0f5a 0x1edc00d8459114e 0x252c3d88bbf111a))) (q (q (w 0x1e7c1a58791034a 0x1ef41a387a70692 0xbe0128753008a 0x172c3da851b0145) (w 0x9dc1e287bb0e46 0x117c453883d08c6 0x2efc3db801b12e2 0xbc3d481b90f62)) (q (w 0x943a980450f7a 0x15441c88a3c804b 0x16c45768abe805f 0x23bc403870d0a4a) (w 0x67c3c883590c7a 0x1143de87a9046e 0xfbc3db80250eda 0x2cdc63088530f76)))) (q (q (q (w 0x12641fe40318696 0x1ed451287af02f2 0x232c22287b312b2 0xc43c889cb0cfa) (w 0x1d1c36286cf0806 0x943b680450f7a 0x2c7c21384310036 0x214c3dd83e50f56)) (q (w 0x24a459b87ad18c2 0x6740da8ad08063 0x943b680310ea6 0xc408387b08063) (w 0xdb2012c0250eda 0x143411b85cb049e 0x240428d837709ba 0x18f439287bb0f66))) (q (q (w 0xdcc278883a8063 0x1eba010c0211272 0x29e43da802109a2 0x1b0c37987010062) (w 0x1edc00d87bd168a 0x207448040218f56 0x250c3d4823706b6 0x274212830b067a)) (q (w 0x2c7c1f287b70042 0x2b8c1f5802507de 0x2cdc63088530f5a 0x272c4ff40218036) (w 0x1ad2018c0250f22 0xc43d380250876 0xce01087911396 0x943d482370c19))))) (q (q (q (q (w 0x11631e86a30696 0x222c04e849b16fd 0x1e9c02287bd0036 0xce0128033069e) (w 0x272c38a811b1061 0x1ebc012804d0f22 0x214a019c2050066 0x193a019c033040a)) (q (w 0x1edc0b6879f01a6 0x220c0f583c706a2 0x38c01281bf01fa 0x1e443118a06808b) (w 0x1d4c3d48237008a 0xcc3d5876d0042 0x38c4298aa71242 0x1ebc2a68ada808b))) (q (q (w 0x20f41498a190f6a 0x113c071804503d6 0x1eac3b680210ea6 0x2a9c42b801b0066) (w 0x2c52022c85308a2 0x7fc3da804780f6 0x1ea41a882930f3e 0xd3c1a581eb0f4e)) (q (w 0xcac06f40518ea6 0x46c3d38a4b02da 0x1b046198a3f117a 0xa4c3da8a4d0722) (w 0x941f484ef078e 0x248442b801b0f56 0x15b44298451154e 0x10541fd80330042)))) (q (q (q (w 0x6c0228a8f0f5e 0x1443c8405390a6 0x11454787af00a6 0x6c01987ab0042) (w 0xd6a022c85310ae 0x5c43d482370616 0x6fc44183c70696 0x35c3cf4051804a)) (q (w 0x1e4426d87a7069a 0x1b1c356884500a2 0x843a9802507aa 0xe0c1b98aa71242) (w 0xe44429804510ae 0x642028c0330f56 0x1e440df80539106 0x32032c07100f2))) (q (q (w 0x1443d781430ade 0x111c553801b0f6a 0x1141c1844b00ca 0xcc3d5885310ae) (w 0x25aa028c0210ea6 0x1edc3d482370a32 0xbfc2b0833d15be 0x227c2b28607109a)) (q (w 0x14427b89ab0fa6 0x2a9c2288045088e 0x9442988571242 0x6c01980210ea6) (w 0x15b45348b7c808b 0x14601283510f22 0xd1c3c88a690f4d 0x1e42032c0250696)))))))) (q (q (q (q (q (q (q (w 0x2263d680251192 0x1e4051cabd0f3d 0xaec3cf40a580f6 0x19402887a9046e) (w 0x29402280250f5e 0x843a980330f56 0x1ecc4d58a7880a3 0x22432f837707f6)) (q (w 0x1963c8801b0f5a 0x194490839d1431 0x211433740658036 0x2a3c4a6811b02fe) (w 0x11a400d80251242 0x1eec3b68065142e 0x1e4400d84b10f56 0x843a98051009a))) (q (q (w 0x1d4c05280450066 0x11601987ab0042 0x1463d9887d1499 0x1ebc3a38a4f0d8a) (w 0xf143d58c2d009a 0x11643d6888d0776 0x6c0228971114e 0x142032c0210ea6)) (q (w 0x1b146168051949e 0x25dc56740898e8e 0x2245d7887d0f6a 0x1eb4012813d0f4e) (w 0x27dc46e828a8113 0xb043d483450f3e 0xd2c1a783510616 0x1ef4044816d02e2)))) (q (q (q (w 0xf1c26987b70f06 0x2a2c41e83e9078a 0x115c4b9845d1252 0x1940108753004a) (w 0x6c02687af037e 0x1961858c04809b 0x2872044c457175d 0x22e43d783d10962)) (q (w 0x2054351811b0262 0x1e4401283130772 0x25ca052c277009a 0x1ef42628783078a) (w 0x843a9801b014a 0x29e19e89ce814b 0x20843cf80030f69 0x1ecc012852f135e))) (q (q (w 0x76403580c08007 0xc19a801105ba 0x1b0c1e9837306f2 0x272c5278c0f0cc2) (w 0x115c4b9845d0f5a 0x1d4c00d802508c6 0x15b405287a90396 0x1eac02687910042)) (q (w 0x1e9c3db8a8b1252 0x2234019400395ba 0x112035c0030067 0x1c52052c00308b2) (w 0x2a633286210236 0x843a980a510a6 0xc0268791004a 0x2a2052c06b0f56))))) (q (q (q (q (w 0x843a987ab004a 0x2144026879100d6 0x30143db40038006 0x2a61998ae480d7) (w 0x117c41e83c500a1 0x15b43d584590f5a 0x1b0c3c884630066 0x2cb43d789710c22)) (q (w 0x229c026801b014a 0x11602280338042 0x1ed426e85fb0f65 0x1e4330854d0d86) (w 0x1eb44e584d3181e 0x94022845708ba 0x843a9804d0f22 0x6c0528b2d0f5e))) (q (q (w 0x215a010c0330eda 0x248442940338112 0xbe4152404592e6 0x1f5a026c2bd0c0a) (w 0x219c27340519152 0x48c29f40798d56 0x29a43c840a58332 0x2702055c7a70f5e)) (q (w 0x2532062c951142a 0x17342568a4903ee 0x192454784571242 0x16744c540d19596) (w 0x28b2069c0c50c92 0x2c4206aca8f129a 0x2a3c2e680d50292 0x22a439884e3018a)))) (q (q (q (w 0x34c06280d10f62 0x34e1dd8a1881a3 0x38c242811b0f25 0x2a3c47e8791004a) (w 0x34e06989210f62 0xd343cf86470e91 0x113c49683730f56 0x9447e879101a6)) (q (w 0x121408d8a19071a 0x1dac3d840d3951e 0xe0c3d584f913f2 0x94227892d06e6) (w 0x28641c680d1151e 0x3563c987b081a3 0x3f43c8810b0042 0x2406980d101c6))) (q (q (w 0x2a3c242811b004a 0x2a4c218883c81a3 0x15c068800d0196 0x24a45478a19090a) (w 0x1df4460875280af 0x32e012802115c6 0x15c3d68025107d 0x1b744298b6c81a3)) (q (w 0x254c20384d700be 0xe5c1d7836b0762 0xe3401f86bd0d92 0x943d083d31402) (w 0x14dc02b87ad08da 0x260a01fc4f70aea 0x1ecc01f88b90dba 0x13aa01fc02501a2)))))) (q (q (q (q (q (w 0x9c2f2405f804a 0x10fc1fd89590b4e 0x1b7437086cb1036 0x27943dd885300be) (w 0xf3402b87ad09ee 0x942d687ba804f 0x272c23080570f5a 0xda02fc05702ee)) (q (w 0x17c1b883cd07da 0x9c5d787470d8a 0x1eb4076803f0f6e 0x157c4d3402780ae) (w 0x9c06587b0806f 0x15c0bb89cb0f4e 0x1fc2088578804f 0x48418c8c190a7e))) (q (q (w 0x1ec442280210efa 0x25f433788d910f6 0x943de8b45104a 0x27ac149403f8f4e) (w 0x3bc29b87b7007e 0x1ecc46d8519087a 0xdcc02b87ad06ee 0x86c4a0403f804e)) (q (w 0x25644ce8a0d0012 0x280c1b8840f0e6e 0x186446d8201007e 0xdcc1bb87b309ee) (w 0x9e02b87ad004e 0x175c6018a2d0f59 0x17e0128834807f 0x34600d80cb8f62)))) (q (q (q (w 0x940e6403f807e 0x13f2069c01b0f62 0xfc1b7844d0b0e 0x3445dd87bd01a6) (w 0x191c08d896081af 0x940c38a590f22 0x1ec400b80d70776 0x1ef43cf803f0036)) (q (w 0x6c3d880251572 0x1ec40128ab881af 0x2bd206ec01b01b7 0x22ec52640df804a) (w 0x11343d5807b09d6 0x1e7c01284fd01be 0x9a41cf895681bf 0x181c185833d0f52))) (q (q (w 0x37c26480250aca 0x37e3de879f06de 0x243a078c36f1085 0x13242b28a410776) (w 0x2dc41858a4a81eb 0xe44551858f0b1a 0x123c07a87b50516 0x1eac5bb8791037a)) (q (w 0x18ec36886fd01e2 0x20d437486dd108a 0x37c3a9806909d6 0x35c3d780dd08b6) (w 0x6c3d880250f4e 0x5c3de84c90f3e 0x132405480d3007e 0x2a601f87bd002e))))) (q (q (q (q (w 0x1a1445c881f07a5 0x1d4c37486dd00f6 0x1eac12f83ed09d6 0x1edc5c283df0a16) (w 0xfc00d87b1004a 0x2eec2ea80dd0f3e 0x82c050407b81a2 0x14540ed825101af)) (q (w 0x1e7c12f8b4d0a32 0x944c186e90d0a 0x7c0368a5281bf 0x6f41a580af0f52) (w 0xf3401280710c8e 0xcd40e38010803f 0x81c2978a530f52 0x1b62ba80250a32))) (q (q (w 0x14540ed80d704ad 0x1a143cf80df003e 0xf1c01289830dd2 0x191c0de8052803f) (w 0x2f741c183d300e2 0xfdc036801f06e6 0x2eec3cf803f002e 0x3442eb87ad08b6)) (q (w 0x22e41e6857501ba 0x6c3d889830dba 0x238a00fc02500f6 0x1ba428c868515e6) (w 0x1d4c4c1887504da 0x945ed80f100e2 0xfc1b7801b0f62 0x175c3d68bbb0f3e)))) (q (q (q (w 0xb2029c07b01a2 0x317c28c87a9132a 0x1ed427e88d91246 0x1eac4c1801f0dc6) (w 0x3445dd807b00a6 0x1e7c00d87b1004a 0x7e06e80a90bea 0x7a016c2810a15)) (q (w 0x245c1794053869a 0x11ec3b585910166 0x1b7436886e90c76 0x1b64c186e311b2) (w 0x181c2a4830b17c5 0xe341c887b50aca 0x124424687bd00da 0x1ba431d87a70916))) (q (q (w 0x85a036c0251306 0x164417982f7045e 0x19ec036872709b2 0x18ec36886270c62) (w 0x1e4c37486dd01ca 0x1fc01687b71306 0x2f6c3d5856d0106 0x4c41b7802500e2)) (q (w 0x116c3b6805f1776 0x1e4402987a701a6 0x6c3d8803f0496 0x940988961003e) (w 0x1e9c3c8801b0f62 0x288c2fc402d80a6 0x236449185510a32 0x17e36f88ad0dc6))))))) (q (q (q (q (q (q (w 0x132c22383411551 0x2d72036c90d120e 0x3412f80710416 0xee4189896105ea) (w 0x2b5c3d4811b028e 0x18ec3568349125e 0x1ef401284eb0dd2 0x2eec1e283bb00da)) (q (w 0x1e4400f801b0f62 0x5c25c80530f4e 0x34c01687af007e 0x6c3d88025106a) (w 0x6c3d880251572 0x1ec200bc01f06a2 0x1f6a00fc02504b6 0x2092016c7d1124e))) (q (q (w 0x135a01fc707115a 0x4c461840538916 0x103c1b8406d902e 0x145c47f822309fa) (w 0x1f443df40238046 0x174221402d805a 0xfec0718baf00bb 0xac01480230f5a)) (q (w 0x8e4c980c90206 0xa63ae8b9d09cd 0x1ea2011c4490045 0x1a1c3d8407b88f2) (w 0x22ac220407f8f6e 0x1043dd408389d6 0x2540158a9c8083 0x8c06484490202)))) (q (q (q (w 0x3dc54083668057 0xae01180c90056 0xac1ed4095925e 0x238404a8023031a) (w 0x8c0648095029a 0x115442a402386ce 0x714008402b8896 0x28ac0d84095866a)) (q (w 0x204c21185b48153 0xfe3a0803f1392 0x2662057c3df1459 0x151429784471772) (w 0xcc419682f903b2 0x3260f386188167 0x34627b8acb0899 0x34e54783a1120d))) (q (q (w 0x28b206bc4b30b81 0x2f9a06ec5b713ae 0x1c439440df8622 0xdf4228885481e3) (w 0x37649480dc81eb 0x3de0be880f06b5 0x4063f08bfd0ebd 0x41e13b81a31425)) (q (w 0x42e0bf880f06bd 0x4364e883a109bd 0x552087c41315f5 0x1e52088c48715ae) (w 0x184c3b88757033a 0x4562dc84668227 0x1e9a08bcacb1435 0x1a8c29641199486))))) (q (q (q (q (w 0x21400c411d8c7a 0x21043d9411f8cde 0x4963db826b0f76 0x179209dc1bd14f9) (w 0x23cc584413d8a3e 0x24920a2c54f0bfe 0x7d405d414991ce 0x1ab431d895706b6)) (q (w 0x56637d852682ab 0x1a0438c8b790425 0x11bc46641618c22 0x1d1c36286cf079e) (w 0x58e3f187ff150a 0x1e624880790c19 0x1dfa0b2c3fb0a89 0x17445b1416782ee))) (q (q (w 0x5ae2ea899e82d3 0x4f20b6c1a51131 0x66c522413d8ba2 0x5d6176867082df) (w 0x94a0bcc299132d 0x216a0c1c95705de 0x4844f9418d8ef6 0x243457b86068327)) (q (w 0x241c454840914ea 0x1541a48147069a 0x24c00383a3124a 0x1ed40128a32832b) (w 0x1b5414b82990f22 0x76c0f6850f03de 0x65e5dd8373000e 0x97412f88130f51)))) (q (q (q (w 0x2eec27d8b73032e 0x654016811b158a 0x1541a483d9069a 0x53404983a3124a) (w 0x160412e4197828e 0x7540eb81ed0ae6 0x13342a48429054a 0x31444483c309f2)) (q (w 0x51c0ca81971432 0xd34005800700aa 0x24bc04983a3124a 0x21bc45240938746) (w 0x24fc44540e181c2 0x15ba0cac3a31112 0x66621381979252 0x1ea20cbc40f032d))) (q (q (w 0x664421819b97fe 0x54c0a3814d07b2 0x24a40d6419d8692 0x24c0ce8a65032e) (w 0x6b4462419d8746 0xf1414f89a6833f 0x241c454819f0b82 0x67604983a3033a)) (q (w 0x74c175803501c1 0x243430387910686 0x21440818a751086 0xdbc2f040358f5a) (w 0x22943cd4035806a 0x7545f889cb0106 0x10b4302895f057e 0xf9c53281cf0856)))))) (q (q (q (q (q (w 0x241c45483fb006a 0x46c1d18ac506e6 0x1c005810302a6 0x51c0a6834907b2) (w 0x1eb40ce8851032a 0x66453240358126 0x1ef434b87b08107 0x1edc3da87a70efa)) (q (w 0x65401a80830f22 0xd60a3814d02a6 0xd42a483c5076d 0xe8c49780550746) (w 0x121c245807e806b 0x24e1d1892e8107 0xe63a980390f4d 0x2dcc55084fb00ad))) (q (q (w 0x1d4a070c093009e 0x252c0bf41039872 0x5020cac7470cc6 0x3145d74141818a) (w 0x13e40a041999776 0x506049815301c2 0x153c18588a90c0d 0x1e9c2f882f50f7a)) (q (w 0x30bc3da828b0e7e 0x19bc31d81470236 0x13e40cc88250dfe 0x1e7c070809302a6) (w 0x1e42070c141006a 0x6520a0c093029a 0x24c08d80351086 0x27bc0cb8141004a)))) (q (q (q (w 0x38404980550746 0x222c4d380388283 0x65c4218a7514ca 0x51c01a879f10a6) (w 0x13c492814d02a6 0x24c02a83a313de 0x27ca01cc14101c2 0x1d2c14587a70e22)) (q (w 0x1e7c00589071152 0x1eb42eb811b006a 0x13c1d180e1124a 0x50604981530072) (w 0x1e9c3de831913e5 0x5043cf828b0efa 0x54c0a3811b006a 0x24943d680390bae))) (q (q (w 0x24c02783a301c2 0xd405083b6806b 0x3201ac09300aa 0x184201cc035178e) (w 0x13e0b585d50de6 0x22e412a850707a5 0x24e38b870d0d0a 0x1414281886d04a9)) (q (w 0x2982049c0930afe 0x18b2050c1f5045a 0x204c509831d05a2 0x38631e86a3123e) (w 0x1ea20a0c03d144d 0x1ef401287af0232 0x51e27b899c8233 0x54e2488a6d09b5))))) (q (q (q (q (w 0x17641bb85570e8d 0xcfc4f885c482d7 0x114c49480c0832b 0xa2417183688183) (w 0xae0158596832f 0x19ba087c14b021d 0x20d43d8414b8d5a 0x67e2b28782833b)) (q (w 0x46413583ed0f6d 0x215c5dd8a2d033e 0x190c3de41198f52 0x1ed427c8391054e) (w 0x1ea449481190516 0x1ebc5dd87ab10ae 0x1e7c1a5834f0f62 0x4fc08d837f06a2))) (q (q (w 0x22c0de80fd0322 0x686185805a8233 0x1ef436b863b05ea 0x1e641c8849108f6) (w 0x17ec1fd828b0f6a 0x113c3d787b10f56 0x32c08c8383002e 0xd443cf834f004a)) (q (w 0x64409f811b06fe 0x3404581bd01fa 0x2ea2045c34f0f4e 0x2bba065c3a9077a) (w 0x4ec0de8c4501b2 0x1ec206cc0fb0272 0x113c1b987ab116a 0x27c44db40fd804a)))) (q (q (q (w 0x2c541b887bd0f6a 0x1ec43d5826b1486 0x32c3d487a70f5e 0x9407e840d0186) (w 0xd443cf834b069e 0x1c409c81bd021e 0x22c07d813b011a 0x30c06c87b68187)) (q (w 0x24a4247408b8116 0x22c07980f9037a 0x60c01d847e8117 0x1a1431e86a30426) (w 0xe0454d403b8cde 0x4ac4184007800e 0x2114328800e8187 0x1e4c374812d0d5a))) (q (q (w 0x13dc3f640cb89d6 0x1ebc53b883081b3 0x103c52b40f38042 0x5dc11c800081f3) (w 0x2e042178b5e81fb 0x1df2087c06715de 0x124c41541198042 0x1ec43d3877d0257)) (q (w 0x1e3209cc7ad0f5e 0x1f9c3e787f30256 0x1df2095c7ad0ba6 0x4ee3d787b102de) (w 0x5be3d985c90f75 0x272201fc313007d 0xfc3db41838622 0xfe3d487a70f6a))))))))) (q (q (q (q (q (q (q (q (w 0x255a0d1c0270f55 0x3ac60741a595a6 0x6a661084ea834f 0x6a20d3c1a70ea5) (w 0x15b441a81a9887a 0x55613081548357 0x1db43a983ed1121 0x124c18887eb10e2)) (q (w 0x1ea43be87a70f76 0x4ac0b387af0f62 0x4ae09d81771276 0x76446183730ed5) (w 0x24a41c88a5b0ad6 0xf3406c87b50f62 0x1ec424888f082cf 0x1ea43dd87bd0626))) (q (q (w 0x4ac0b387a7035b 0x5dc1a9412b802e 0x22843dd412b8256 0x4ac3d8874710ce) (w 0x214a095c7af004a 0xaca0b3c12b03d6 0x15b43be8ae3152e 0x29a401087a9035f)) (q (w 0x59c33786ad0f4e 0x6320b3c12b079a 0x4ac0bb816707de 0x2b8c3aa412b8f5e) (w 0x4ae09587aa82cf 0x424329830f18b1 0x1a32084c6270c62 0x29920c6c29d0b56)))) (q (q (q (w 0x91c49e41b1898e 0xf7c532805b0b46 0xaac05c818c8367 0x24a446181b2836b) (w 0xa844c641b386fa 0x8844d181d9001a 0x6de27b827d0436 0x9220dcc8530275)) (q (w 0x5cc34d8a930d9e 0x15402582f50016 0xf5c12e820b0452 0xd8c0f288c306e6) (w 0x27430081d90616 0x6e40d881950ad6 0x4c41f18a650b7a 0x6cc42987ad0f4e))) (q (q (w 0x4ac0bb8353036e 0x2fac26d404b802e 0x1e4c52387fc80ab 0x102c11b898101c6) (w 0x4c41ef8a651122 0x5c3d387a907c6 0x1ec20b9c12b0096 0x1e9c1f187bd0472)) (q (w 0x4ac02581730f5a 0x19bc0aa89ac8097 0x9402587ae8257 0x25f40b9c7b70097) (w 0x9400d87b11806 0x29a4038802a832b 0x6ce09887928363 0xdcc36887dd089d))))) (q (q (q (q (w 0xe444c1876b0dba 0x6cc07185fb0f6a 0x1ec43d588530f4e 0x25f43d841b38f5e) (w 0x6ce0ca81730366 0x20ca0dbc425163d 0x1df40db87bd0aa2 0x4c43a280210ea6)) (q (w 0x1ebc3d587a70722 0x5cc0d985fb0f6a 0x3fa0d9c1950096 0x165c01581490016) (w 0x2582003c08f000e 0x1ec454888d700e2 0x1c020879e8017 0x1edc0bb87b10016))) (q (q (w 0x8143d7813110a6 0x1e9c548883b09ee 0x6cc0ca804b10a6 0x1060ca85fa8017) (w 0x1d72025c1b1152d 0x23e43cf8007020e 0x1e0bb804b08f2 0x1eb4025c5ad0f61)) (q (w 0x6cc0b987bb000e 0x1e3d380410016 0x23e07a807114d1 0x27fc18880ed1465) (w 0xb4401087b50efa 0x1df207fc1310596 0x1eb407f80210306 0x1e9c00387bb011e)))) (q (q (q (w 0x1ebc00581b30082 0x2bc2003c0250f52 0x16941b884bf0856 0x1064d687bc8017) (w 0x20d2047cb0b042d 0x13dc00380c510a6 0x6c07fc7b1002e 0x103c03181468293)) (q (w 0x20c2031c4f70eb6 0x1e9c010877d0242 0x13dc06288530346 0x31607f80070292) (w 0xe041f1801b0525 0x3fc06288890072 0x1ec201cc025000e 0x16b43d640c589ce))) (q (q (w 0x51e45483aa81ff 0x28d20a4c4f10b41 0x214a0b9c8310236 0x15c07f418380ae) (w 0x36c0d8c7bb032b 0x16f458340db800e 0xc2c18886050efa 0x9406d87b08367)) (q (w 0x51e1f6814681b7 0x9ac0ff8ae30eed 0xcbc49941b78f3e 0x36a0dcc4af0cd6) (w 0x6bc60c41bd8036 0x6f40c141bf8efa 0x1a8c0df41bd800e 0x843a386630c7a)))))) (q (q (q (q (q (w 0x6f60de80db0f4e 0x6fe15480b91465 0x7d409080df12fe 0xb44e488130efa) (w 0x19bc31d87470cc6 0x6f60de87a8805b 0x6920e0c0db07c6 0x25e418886a307ca)) (q (w 0x1e9c010877d0f6e 0x13f40e085350f5a 0x69606d8039037a 0x36c0d280391389) (w 0x214c01641bd837a 0x15c3d380210f6a 0xe406d81bd034a 0x1e01287a9000e))) (q (q (w 0x302a016c3110325 0x2bd201cc4930622 0x1d4206dc7b1000e 0x11fc0b041938e3a) (w 0x24640968129052e 0x20143cf87a514e6 0x58621088848253 0x69610782350a79)) (q (w 0x98a027c1f1009d 0x157c4f9811b0016 0x301418589030416 0x1c40084fb0f4e) (w 0x1cc0bf400b81b6 0x3a4072835d0c62 0x744316827900ea 0x2e00587bc80eb)))) (q (q (q (w 0x1d320decbbf0ed9 0xb4c0de41c195c6 0x13a0e5c0db037b 0x1e1c3b480750a42) (w 0x1a8c2ba80210f12 0x284c3a386630c7a 0x13e5df824b1002 0x18d42f883b3044d)) (q (w 0x1d843af84f30422 0x1e7c134826507de 0xc3c0e58a13009e 0x1eec06d8311061a) (w 0x191437f800b0aea 0x2e3d380071002 0x28da027c2991465 0x37c116803d0026))) (q (q (w 0x1df4016897f1832 0x19bc31d87470cc6 0xb4416588131002 0x36a0e5c8011392) (w 0x1e9c00581cb0042 0x15fa005c7bb000e 0x15e20e5c51b06ae 0x169c30181cd8a9e)) (q (w 0x1c3418581cb0bce 0x146c400863d0e4a 0x1f1c3dd800b0f96 0x9dc0b341cf800e) (w 0x73c4e488130ede 0x200400580db0f96 0x72c3b94167800e 0x73e46982d30eee))))) (q (q (q (q (w 0xc443be84c50c3d 0x73e31e870d039e 0x198c01681411831 0x73447441418e8e) (w 0x9c40a0877d098a 0x1ddc3b9851b04d6 0xb2c400863d0e1a 0x7020eac2d105a6)) (q (w 0x23a0e0c78b04ee 0x8b401e80130532 0x25fc60c80df049a 0x18ec3a38663005a) (w 0x234c0ea408f8cde 0x14dc0e789c91026 0x1c400800b0f76 0x4020e7c16701b6))) (q (q (w 0x1fbc571888d0262 0x22340b188728203 0x15fa0b1cb230fe2 0x1eb408081630a36) (w 0xd5c3b681b908b2 0x198c31e870d05a6 0x740f041d58e8e 0x13cc3348509003b)) (q (w 0x146c4248275056a 0x75e35288d10f12 0x1d20e4c1c905b1 0x72448e876304e6) (w 0x7243af41e18eee 0x169c0e686088393 0x41c0e4851b02d2 0x1a8c0eb84c503c2)))) (q (q (q (w 0x198c31e87250e1a 0xc2c3a186f10e8e 0x284c187830d0622 0x58c3d6410783aa) (w 0x6e408084590c36 0x1d1c33181d5020e 0x19a400e880a8203 0x13cc15a81a504d6)) (q (w 0x763ba87770ee6 0x48406f804f011d 0xb2c337863b0382 0x8440989c905a2) (w 0xb2c16982d1003a 0x73c08089c91026 0x2c3dd80db02ce 0x191437f87430de2))) (q (q (w 0x2e3de80071002 0x1d944f6826f00e9 0x2efc3bc894507de 0x1f3c4d6860d03ea) (w 0x198c31e86a30aea 0x1dbc4aa401d8e8e 0x36c00e8bbf0016 0x13e00580071002)) (q (w 0x1cd42fc81f50ab5 0x13c18989ad0c1a 0x1ccc00e85a9123e 0x1c400863d0d46) (w 0x14dc06d85750016 0x7d41648074803b 0x13c5df8778809f 0x1bfc0d281290496))))))) (q (q (q (q (q (q (w 0x19144e486630d46 0x26b43a3890909e6 0x200c3e788050626 0x2c06d80071002) (w 0x1dba00ec01d0aea 0x2722027c955177e 0x13c1898801037a 0x2c00380db003a)) (q (w 0x26b40478118803b 0x4f40b0404f9002 0x15443ff84f30b26 0x17e41da8235009e) (w 0x1c9439981f50596 0x18f44d689c90e6a 0x1e9c18985a91002 0x1c00e80db0f76))) (q (q (w 0x28ca005c7a90016 0x20c436a80b9052e 0x1bbc5f78784803b 0x1df400187b0809f) (w 0x6540278a8f0f5a 0x1ef4090811b0016 0x13e5cd87a70f76 0x232a03ac0210f61)) (q (w 0xd6a047c16b02f6 0x1f6453240db858e 0x16f457740df89f2 0x1eaa080c9050ada) (w 0xfec3d787b5189e 0xe1c08084f9133a 0x5fc07184031252 0x40641887470cc6)))) (q (q (q (w 0x1eac57188a10f61 0x5dc08089cb07ba 0x215c418863d0dba 0x299a080c0070016) (w 0x37e06f810787be 0x1d4a039c0730211 0x3b4039810987ce 0x4c08080df0f5a)) (q (w 0x20c4351866302fe 0x1c42b863d0e8e 0x215c12d40df8016 0x1ec401081ae8203) (w 0x198c0bf863d0d46 0x1c08088570e8e 0x13c3d387bb01be 0x406003816e81bf))) (q (q (w 0x1ec2094c2050f61 0x40409489cb0ff6 0x37c1e688571062 0x1ef4027800702ee) (w 0x1d4c571804a81bf 0x1eb44e580ed00e6 0x198c0bf801300ae 0x1e9c3dd81770e8e)) (q (w 0x215c418863d0d46 0x1c00580df009e 0xee405c80a0809f 0x1a8c34782f50c1a) (w 0xc4c32e865b10f6 0xf45ca40738262 0x1b544f982d30172 0x4c3d383130c1a))))) (q (q (q (q (w 0x198c5cd883102fe 0x215c31e87470d46 0x1eec0278007086e 0x27cc07688e4807b) (w 0xb445cd88310daa 0x1e9c18980410c1a 0x1fa431e86a3123e 0x1c3dd803d0f5a)) (q (w 0xf602785f50016 0x14245831f13c1 0x2dc07784870c4e 0x23c465838d0086) (w 0x18f439986a308da 0x2ad407040058236 0x247c03e85ab0c4e 0x12a020c63d0d46))) (q (q (w 0x4843be87bb0042 0xf43d380570f5a 0x2e4472403d8016 0x1b544f988310596) (w 0x27240fa803d0f76 0x215c3d38313135a 0x1e0058007009e 0x196c005c6dd0db1)) (q (w 0x10e36f84e6807b 0x232a003c0070f51 0x94003404b8346 0x1d9c3fa86ec800f) (w 0x204a027c7fd0fca 0x23e48d825f00ca 0x28627b80a914f1 0x16dc1f98b6b1505)))) (q (q (q (w 0x16ec16f85f28153 0x1f0421a87c881bf 0x97c1dc87550f86 0xdc4374850b0d5a) (w 0xfcc3e2804f0f46 0x5c05081770152 0x241c2404f800e 0x3862a289a5009a)) (q (w 0x76409c82c30159 0xba42958287051a 0x10bc219842701c2 0x13c57785b908a6) (w 0x13e00380170142 0x15b43d781530f4d 0x18d42ed40ad8f7a 0xbcc0fa822d0552))) (q (q (w 0x18ec4ab835b05ea 0x20d43d186e90d5a 0x10dc49489cf0616 0x10f442740e18bba) (w 0x20d43d187930dba 0x1e9c09880e10f5a 0x13fc4f587b10f5e 0x4062fd87b481c3)) (q (w 0x1edc18984910e72 0x1e9c09887bd0f56 0x13c00b87af01c2 0x28b2027c7b1000e) (w 0x2e943d740e1833e 0x2eec27d87ed0263 0x4f60278bbb04b6 0x1ebc3de856d0da5)))))) (q (q (q (q (q (w 0x58622980dd15de 0x1ef4245855f0f05 0x1eb43d782391056 0x4f400387a702c2) (w 0x124426788fa82c3 0x1eac3db87bd0626 0x7a0b1c92901c2 0x1ebc3d38163175e)) (q (w 0x13c003813d02c2 0xe442488582827b 0x1e9c3da87ab0f7a 0x58627c8929054e) (w 0x1eb411c81170f79 0x1ebc27c87a702c2 0x13c003813d002e 0x8fc243404f8f62))) (q (q (w 0x4f64ad817e822f 0x6a40b0c0eb0301 0x59e577875282c7 0x7a0b4c1991069) (w 0x15c027401f8332 0x23140a3416b802e 0x69a01bc0370152 0x208417440a98356)) (q (w 0x1eaa0a3c52b0502 0xd4c01b81470152 0x1c00b804f02ee 0x7ea01bc16b0f5a) (w 0x36c0a240a9896e 0x2a44e787830616 0x1ba437186ad11b2 0x14644d040a99306)))) (q (q (q (w 0x152c3da855111da 0x1eac3db80a90f7a 0x1834163805e81b7 0x1ed44c186e90d5a) (w 0x1ef418980db09ee 0xdc3d387b70152 0x1c00b804f02d6 0x17e5d78834806f)) (q (w 0x2ba41b640a980ae 0x1eac3d387b501b7 0x13fc00d85fb0f5e 0x1df4090853e828b) (w 0x1eac3d380210306 0x51400d83490f3e 0x5ae3ce8a2c828f 0x21ec09085fb0e7d))) (q (q (w 0x5dc3238c190cba 0x1db20bdc7a70efa 0x1edc14589cb0d2a 0xa144f584630ea6) (w 0xc0bd87bd18c2 0xd243cf816b0f5a 0x6c0a2814702ee 0x40427f80da8007)) (q (w 0x36e3d387ab0f5e 0x8e43de833d13cd 0x5c06d41018272 0x191c0b1883481b7) (w 0x15c3d683490f3e 0x36c3d887ab002e 0x1c62001c1770006 0x25206dc8591796))))) (q (q (q (q (w 0x22343d8409585ca 0x272c3dd80030b5a 0x3209cc1770f5a 0xe343cf8097158a) (w 0xfec20a8a3f00aa 0x26043d787b500e2 0xdf402b85fb0b2e 0xc27f80e30272)) (q (w 0x1d202ac7a7002e 0x2e6c090877d02e6 0x1e9c3d688531062 0x1b74275812880eb) (w 0x15c3d788170cb6 0x5c001805500ea 0xe644f740558f4e 0x36c1128a2f0f6a))) (q (q (w 0x18ac04a867503a6 0x5fc60c812d0efa 0xc01a87a709fe 0x1d1c33180170692) (w 0x15c402a866f0d0a 0xc02a84610692 0xa2c08d813c80eb 0xc2c1cc89ef14b2)) (q (w 0x74c0088225145e 0xd43d38095038a 0xb9423083490ae2 0x25e001801700aa) (w 0x122c0888399145d 0x1ec206dc03512da 0x196c36e80db114e 0x1d404b877d1832)))) (q (q (q (w 0xc1a4836d0ae2 0x1eb407680ef0f4e 0x1540bb89cb08c2 0x118c08087b080eb) (w 0x1eb44e580750f5e 0x1543d3801702ee 0x1c44b087b080eb 0x15c2cb84571736)) (q (w 0x5c00180e300ea 0x12d4242407580aa 0x5f42b8811b081e 0x13ac37488450302) (w 0x1df40908792812f 0xd2403a87a7012e 0x1ec204bc003002e 0xc04b80db9516))) (q (q (w 0x138c080409780aa 0x36c3d787ad0f4e 0x15400b8003012e 0x115c5cd80d48007) (w 0x15403a800300ae 0xf8c3d84003802e 0x1d65a7896080ab 0x1ef2001c0250005)) (q (w 0x1ed43db828b16ae 0x28e204bcbbb185e 0x12cc42140d58976 0xe343a980d50222) (w 0x2a1c2a0880d0a9e 0x8443d98c2f0f6e 0x209437f866f0d0a 0x5dc00180971776)))))))) (q (q (q (q (w 0x1df2080c7b5006a 0x2a1c60c854f01aa 0x8440bb87b30c8e 0x2eec3a386630202) (w 0x35600187b5012e 0xa5c19286310d3d 0x8c4040807d0172 0x55c4ff89a914e6)) (q (w 0x1ebc5cd80ab150e 0x5dc1aa87b30276 0x94337863b0422 0x9406a80031776) (w 0x1ed400180970bea 0xc27c801e81ab 0x76403380c0803f 0x65c008809505ba))) (q (q (w 0x1d4c1858857038e 0x6140b6869d0dee 0x8e424885510f5a 0x1ed410880030f7a) (w 0x2e6c3d787b10f3e 0x29ca008c7b7003e 0x2ac4ff8997036a 0x19e5cd87af02ee)) (q (w 0x106445984150549 0x16fc0338857175e 0x1ed400184f90022 0x9400f879f01aa) (w 0xe8404140118692 0x1eac0d1882c803f 0x2ebc31e86dd003e 0x7e08d8b9b00ae)))) (q (q (q (w 0x30e43dd88b70ea5 0x1d1c36e86630c3a 0x2ebc4e587ab0c7a 0xc0bb8057004e) (w 0x27442140278f3e 0x1eac4a587bd067a 0x14fc09d8a690dee 0x19e3d787b10f3e)) (q (w 0x24a40a980e10f79 0x215c3d781770c8e 0x38424584e68107 0x196c01e86dd0f7a) (w 0x30e404d403d90ae 0x215c2298083007a 0x7c01387af00ce 0xc3d880170f3e))) (q (q (w 0x5ba041c0110692 0x8e424587bd014e 0x1eb45d7813b1056 0x7c01387af0106) (w 0xd243cf87b1002e 0x382013c0030022 0xf43d740839252 0x20c40be8baf00ae)) (w 0x1ec400b801f004e 0xc1a4879f0022 0x23 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,475416732267682800230327599136),(1,127006546542623),(2,298108125003755608480471631405645127999515),(3,136352328269855),(5,1855551772463685664),(7,53174921293809348404454691480333893642),(8,72543814187519758985068575),(10,9187564043225508806808),(11,115),(12,130868618266211813188427790),(13,1843315),(14,2393609091780912297203548415057946),(16,1843357),(17,14161666199),(18,33),(20,106394770294026689950515216),(21,1040449725315358862),(22,4353724367809645109277),(23,37783101309053013277933582),(24,7895918115859615932475),(25,15436882039),(26,14698537099),(27,4685791277847899815895538187108383),(28,29319808766378283138105373),(29,1315884173849652448676884134030009013759074322),(31,4868357718850088553029545476636704),(32,20771641897874848416299840694980304902),(33,228704928890912),(34,15101165687),(35,32342123337929554938683409),(36,8154163495452168118320),(37,4766908536861891958603820527378463),(38,1139544860908740754),(39,554663031657942712200563261471),(40,1139547609620652146),(41,12987503185538090393632),(42,16174932064),(43,14698602610),(44,9187518997881372737648),(45,2072764),(46,64877025181718),(47,126458199285792),(48,9887873682463994781706),(49,8671010166568230797426),(50,139104396075069),(51,37222805925168688296714084859506843674),(53,139103993036912),(54,27506087995559712257204246),(55,16711950422),(57,5821361075715594215946346037501975),(58,8043217297738960199694),(59,15975173127648921772049),(60,37782510941170765541081120),(61,7084081211186662989856),(63,1585399025262886944),(65,1139547610694738034),(67,23575750664013640577925126),(68,136904634540151),(69,1008924524702572689),(71,76473450479742287004311584),(73,35969712561610071856242702),(75,76171182126845787716345903),(76,1085484070107070607),(78,1139527816330846322),(79,11843296142911737389103),(80,132506923622514),(81,376862),(82,35666669341873083636768797),(84,1035948318469660704),(86,623987673857896962909553295391),(87,136905372655823),(88,309517350985362219609727647761),(89,76473745609623726764548210),(93,777460801270952862130324717608),(97,4353841446555811495955),(98,193529079627808),(100,8671010155020405497970),(101,240180014842900530925645537302),(102,1139547605325471858),(103,116010960453811),(104,8671010164368804790386),(105,9335110967620418527346),(107,76473745650166570784825548),(108,76473450479741743960539250),(109,16711802976),(110,1139547611097391218),(111,1121523862712033394),(112,9335174026811630346354),(115,27649646624),(117,19261038624),(120,43221496380180544797007894),(121,8302016682761398771734),(122,1040455223410811022),(123,19647258430245742634549270),(124,1121520566727778418),(126,475406758408210971463319289887),(127,117655865139232),(129,10552186154348875866138),(131,139104396075215),(132,16174931984),(133,19647110820264355939172366),(134,9298240006267967594703),(135,75264524642080826546430097),(136,66499000662538279307149450),(137,864778000075456545),(138,9187582053775727329394),(139,76171182131347190535766170),(140,1843228),(142,8854968615874769313824),(143,35666226556955573975515167),(146,1117024664418787375),(149,2535593388762514358733212714614816),(152,1135026960784433184),(154,1824007880823758854),(155,747788326361744865268194467854),(158,18136064199188913963876366),(160,160630890776129821769755996205689275146269),(161,990912325082046578),(164,134152364900451),(165,2629750),(167,3579082731498653696032),(168,986399381619105906),(169,37782510941167465194053646),(170,8782565628357388804037725246537760),(172,15053047625036465766440),(175,475416732267682800230327386141),(176,436866758121537550),(177,35969122193742118038790158),(178,1139547606868705363),(179,16174972944),(180,8486520207831185760288),(183,136354877677600),(185,66193042492399337527828502),(186,539804122121329703680636870678),(188,35667554911686112726695955),(191,1288047087694594062),(192,1288047087694561294),(193,136354139660402),(195,1139531115805270173),(196,1139531115939446898),(197,35667554911698757915942959),(198,34456304550110018872164367),(199,9187564045975429071022),(201,14942425714535854309408),(204,1035952173807517815),(205,76171182126824896995655712),(206,15033352224),(207,9335174026811630264434),(208,2072637),(209,71032472504107534267965463),(214,623996741465653867135373893664),(216,1117013111762329632),(217,76473450412123417850912827),(219,8855450560958617231384),(223,160631056828217248377323481002062494515223),(229,111225640025575108888731705),(232,222104838832168),(249,13208400238163494641705),(253,136904030470348),(258,15101255887),(262,32340684347767820887670790),(265,531451147463245862),(270,1139539913509134509),(273,113813212414094),(275,531483586479079466),(283,136352327991353),(286,106112536010767),(289,309519165923789298674753200160),(307,1085496718316494962),(317,1121528813870309552),(322,139104932995265),(325,128655343083563),(327,123159665287320),(337,102816350888050),(342,8523364152535822884978),(345,11806208973589243486237),(349,4353724366160713220113),(350,139102986346675),(362,37783285803501053144195089),(371,1121530463137374361),(372,5111783787106199814656589785342066),(382,1139540462862295195),(413,139104396075233),(429,1441187618913452064),(431,1441187618644951072),(432,1139547611298881761),(455,8670987648569691291822),(457,4353724361212508241945),(461,1139539912234213546),(463,21542740000),(470,1139531116543623282),(475,129207314800844),(484,1139547608681250930),(494,7600707141588010393626),(508,131956429529232),(513,3514715),(517,118211795902578),(519,120410819158130),(523,120410684416114),(524,1139547610090717298),(530,9335133493865563725938),(538,37782879903088132489469969),(568,4353868500592926908441),(571,27808651527870649867649038),(572,4353940543891233431584),(575,31131758528153741401669642),(580,76473561110659443088392348),(597,8670983144970466771151),(606,10551929455767118389273),(613,16980476092),(615,1032479775902164654429017956383),(621,10551947470165694996494),(622,1504258906229694478),(627,193520556802080),(628,531478088451104797),(629,23623114784),(635,129208120270962),(637,15436898419),(664,1121524412400894064),(671,4353787411606687440922),(674,1139547609016713330),(686,3579082717203525926941),(689,1085466478122467473),(691,9335174026808475754610),(701,1657386792527921200),(702,202317723697200),(717,134705409581170),(720,134155586650226),(729,1657393389933256752),(731,139104933027954),(732,136905641074802),(734,139104664330354),(736,9335174029561348980940),(737,9335174029561348718773),(739,105565599809583),(751,864757654747660310),(756,1693419988264583224),(757,614090803521236679880784412704),(759,66528373121056),(760,13355929156955920621615),(765,15772475506),(773,12322780866295170981919),(776,3473526),(778,309519165923766780676683456544),(782,193522167455776),(786,37783396411922745173442592),(795,34156139337718097458356256),(796,4612122900030191558685),(797,3547451),(798,3383414),(800,3318029),(803,113260301246479),(811,3416349),(813,3383583),(817,3514655),(819,11806425149670160719904),(823,3539062),(825,3186983),(827,3186987),(832,3481903),(834,3547439),(839,94905288935630121780789279),(846,37782916774041237999403034),(854,3547457),(858,531442350296317966),(863,36574175471421786570489870),(872,3383643),(874,531457745338384410),(876,1585335794821455904),(877,26296350451642499535708185),(882,3023201),(889,3481959),(891,563014831117656096),(895,3416427),(896,3481963),(899,14020088508102268911676),(900,37783285803501053144326176),(905,11585118278274758623261),(908,11142315338119445266446),(913,563014832191529008),(915,12765561280206010277919),(917,4169450585156269506592),(918,9334903784441547784225),(923,124259109585010),(931,3506294),(936,64877696352288),(940,927828394320977935),(941,1017933926604423282),(961,1139547610761887858),(971,8043708259925788049435),(977,193520556580895),(988,123153221910560),(998,105563720744993),(1002,11806997106822568337440),(1003,1139547609687761010),(1004,1139534964968824946),(1007,9335174018562608398450),(1020,9298240005718076661856),(1033,531460494184546336),(1034,34155069282443883503108113),(1037,3449209),(1041,3383599),(1042,3407990),(1044,8486484160886587252763),(1045,29319845736439718850330655),(1046,4353787411606687440918),(1048,531442350296350742),(1050,7919640608),(1051,29319808725842586815954973),(1052,1058466873409683663),(1057,14228775057),(1058,3547423),(1060,11806425149669892284448),(1061,96718677764131256539545629),(1065,16644751479),(1066,116562125701262),(1067,16644882551),(1070,842271545871089778),(1071,4206091864026900660242),(1072,19647258443765338347929626),(1074,264946977058585738679398121486),(1075,3514721),(1077,76167639734914062353915951),(1079,117657944973335),(1085,3416379),(1088,32342344752912628957028366),(1091,16980386013),(1092,15101305051),(1093,15101231311),(1094,15101190297),(1095,1139531116141191322),(1096,14430077081),(1097,777500097263769101223275757627),(1098,19647258394225192422604814),(1099,12765709902292852490266),(1101,120407194820742),(1107,15100747895),(1108,16980353243),(1113,1139547610090455154),(1116,3383631),(1118,3416411),(1122,9335174030110098088050),(1123,9003029041347177382002),(1125,56630687948822),(1132,3481969),(1141,932332543839166602),(1143,66528373178424),(1147,19647258394225192691040270),(1151,1058466322848465038),(1152,1693489814769115192),(1154,1139544862318485724),(1158,139104060407989),(1160,103916332540050),(1162,2398328957001978265617),(1164,4353913519544891490351),(1167,11806479223652350337056),(1172,221),(1175,14698496154),(1176,8634004032897743020074),(1178,1842040971433844776),(1179,9335151511563212128460),(1188,79167991570447),(1189,95667175546895),(1195,1441187618913386528),(1198,15680295474736128606282),(1199,76473561092630749182853276),(1201,11806479192865420607517),(1202,16175079440),(1209,16711950540),(1215,10551803340134145040406),(1216,1040449725517127830),(1218,1008911880251703329),(1219,4353724367810047770653),(1220,1139539913509298381),(1221,1099002568590942322),(1223,8670987639222433071242),(1227,4353913518994531672090),(1228,1139547610493157490),(1229,968389382498762887),(1238,4612217478921505341472),(1240,1139543212648308850),(1241,19647258389713345988214801),(1242,139104597410017),(1245,581898015011997952938223919218),(1246,3579082717203525926944),(1247,1032495794575179479080858001434),(1248,120410952908914),(1249,1139534963089514610),(1250,1139539363686375538),(1252,531460494184611872),(1253,117658348617751),(1254,1139544860908806301),(1255,1139547609687883890),(1259,1139544862318362829),(1260,1589876225336541216),(1267,1139547607540146290),(1268,5050916748228279694518374927654944),(1269,1139547610694869106),(1270,4353724361211904253969),(1272,16980353181),(1275,23878683284360327426474001),(1276,1058469622188793970),(1278,1139528917520367730),(1279,4353841461399285653526),(1282,11807033183448947097632),(1285,5050916748228279694518374927663136),(1288,37782510941167465194053654),(1291,8634067138824910782578),(1292,990912328974811250),(1296,14832853149),(1300,129207314841803),(1302,16711868620),(1303,16711778457),(1306,66194370752553738039459862),(1313,37782510941170765541015584),(1326,9150666051479267508390),(1329,1657386792527601681),(1330,16174973135),(1331,139104396075212),(1335,9187564043226314031272),(1336,1044962121035858055),(1337,4353913519544891465754),(1338,1941716),(1343,1135043460707532914),(1347,517973337956999210),(1348,225322920576877649162462814222),(1349,16711950543),(1351,120410953375858),(1353,134154512908402),(1354,9298240006267967209642),(1355,136349642924089),(1360,8671005660219421343883),(1361,13355924648408021327914),(1365,1747432393037717551),(1373,121503954509856),(1375,1302574),(1376,113809185431598),(1379,119861130453138),(1382,7084401006901038776476),(1386,15101190256),(1389,1581086),(1390,16712081633),(1393,15100747921),(1395,36574175471427283189096480),(1397,1139531116476752026),(1399,16174973073),(1402,126451555508256),(1404,123159128400016),(1420,1139547610761625714),(1423,15101231249),(1427,279807093454708262015361998880),(1433,1531950),(1434,1085491215857999887),(1435,15101255825),(1439,86446239585456102966550542),(1441,8633778867208884707359),(1443,6125438744705404038538038238920710),(1450,1121530463808970936),(1452,1085496717511073962),(1458,13356510121307851415599),(1474,136904834941030),(1476,9150620967646654177296),(1477,15436013655),(1478,123160135123096),(1479,10551893420373096783894),(1480,4353940543891501867040),(1484,1585329197751197713),(1485,119859249930267),(1495,15436791927),(1496,4353868486297396838429),(1498,1139539913509339343),(1501,15436013683),(1503,16175079577),(1505,15237573604870793191453),(1508,132506923524303),(1512,4464621025926280765472),(1515,1058470170803527819),(1527,1139531116342124698),(1537,16643973235),(1544,10551830369978246414353),(1547,1049400842094247968),(1557,12765664862997775466522),(1559,128658296430691),(1561,2914918847612801204238),(1564,10551749296938616569873),(1583,13577366650333239451695),(1584,16711950481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x23fc1b889bb0711 0x460128010803f 0x2e6a013c00315e9 0xf600184f902d2) (w 0x2e4155818d02fd 0x265c53988310cc6 0x252c0a940958e8e 0x29e1f386468137)) (q (w 0x1c6405f839508fd 0x22f434082f7112e 0x1984119831510f6 0x2a2423b813d0cba) (w 0x124404d80a709b6 0x66414287af0f7a 0x9c01e809510ae 0xd243cf82110f66))) (q (q (w 0xc0bb84f90f6a 0x28d43d640278022 0x30e408487aa807b 0xf45e481a28137) (w 0x46c5cd8057175e 0x9c001801115ea 0x299457780ac804f 0x19c42b828508a6)) (q (w 0x441a48af500ae 0x26a01ec0270006 0x2ebc3a3853f0cc6 0xd243cf8027007a) (w 0x943d880110006 0x9e00d80118f4e 0xd401088890221 0xf61d081770022)))) (q (q (q (w 0x5dc44682051395 0xcc4ff40678022 0xc01e80670f5e 0x14fa01ec7a70022) (w 0xc1a4879f0066 0x68c5cd87ab0022 0x1eb2033c03d004e 0x1ecc3d580570096)) (q (w 0x1eb2013c003004e 0x20a43cb8b371196 0xc0bb883102ea 0x19c01380330022) (w 0x1e9c0088003007a 0x840084027804a 0x6c0908094807b 0x443d387b50efa))) (q (q (w 0xc01384f90332 0x941a4879f007a 0x12e1f280108037 0x198c3d3823d167d) (w 0xcc00d804b0e8e 0x9401e80030022 0x2b8c59b89ca8097 0x440bb803301e6)) (q (w 0x1eaa001c01b0006 0x9c00187af1686 0x9401e804b0036 0xe641e18a188007) (w 0x6e27c81988023 0xa5c0c5847305ed 0x5e2013c66f0c76 0x9c0e8847f026a))))) (q (q (q (q (w 0x2a1c2a08553072a 0x77441286ff185e 0x2b6a013c7b303be 0x33c20c40038006) (w 0x7a43cf403d9166 0x19e12c879e8097 0x29ba04ac24b131d 0x92c1c7409b8496)) (q (w 0x2661258098814f 0x342055c24b031d 0x92c0db40ad8496 0x2460488aa08173) (w 0x30641c840f1115 0x1b74070848b0189 0xc2c4e740c58c7a 0xf0c0cf40cf8916))) (q (q (w 0xc2c4f3848881a3 0x3ce2db8b9101ab 0x2e4418581fb139d 0xc2c2b28b188203) (w 0x1b62080cb910202 0x15ea088c69b10ce 0x2aec486412984d6 0x4d624889e8825b)) (q (w 0x45a09cc0030f51 0x25208bc3a7029a 0x27ac03181171452 0x223c2e0406389ee) (w 0xae42e141179152 0x28b209dc8b3007a 0x1e0a09ec37d0446 0x1aac2a7886700a6)))) (q (q (q (w 0x2c9a029c6670c6e 0x273c58c848b0a9e 0xab2029c0530616 0x2e620a2ca2d06de) (w 0x51e1af86ab10ce 0x226c00684170909 0x17c414a8148829b 0x1804185854f1232)) (q (w 0x28b40fd41498c0a 0xf415c82bd0792 0x28b400a41539166 0x26c2b481fd145e) (w 0x5629585130156 0x56204dc92913ad 0x12c53840ab926a 0x55e25189e88097))) (q (q (w 0xd451081430019 0x1212025c52b0096 0x1c3c84143881e 0x4c43d841598006) (w 0x5ae55f815882d3 0xc200ec1f30039 0x34400f87af145e 0x54c27c87a7018a)) (q (w 0x2eba062c16b002e 0x54c27c80c50106 0x1d2062c16b002e 0x1c4033839b076e) (w 0x5c0a984f9018a 0x1e443d887a702d6 0x1d4c1f0801e80cf 0x5c0b482d500ae)))))) (q (q (q (q (q (w 0x1edc3d380030f52 0x7e03387bd0f22 0x124426786df00fd 0x7c5d780570f5e) (w 0xc4c3c887b1002e 0x1ea43d380670f7a 0x2fc393401f8006 0x18ec36880870d1e)) (q (w 0x1cec39982150026 0x1cc383869d09b6 0x2e6c50884910162 0xfc0cc85510f5e) (w 0xf3400f84f90f6a 0x1edc00b816b0bba 0x1ef418987910f62 0xc3d487a700ce))) (q (q (w 0x290c02b87ae8027 0x1d4c13b82d5175e 0x19c3de80131582 0x1e9c3db87b10f22) (w 0x2afc00b80030f52 0x7e1b780d68027 0xe0457580cd0019 0x7e01a801f10aa)) (q (w 0xcfc0ec82e7051d 0x273c3eb89370efa 0x1ebc415848b0926 0x1e9c09e87ad003e) (w 0x2662033c5b70f62 0x9dc0a382c7182e 0x1ea40338ac10ea6 0x17ec3d887b70006)))) (q (q (q (w 0x19e0b58013002e 0x224c1c6895d0d31 0x18e43be8a210902 0x3e454984f1052a) (w 0x66a039c5b9081e 0x1cc42140758006 0x4f43d680fd0f5e 0xfc18980751582)) (q (w 0x1ea42ee80670f7a 0x1ec43db87a70006 0x4c00b85fb0f6a 0x4e01280a302d6) (w 0x8b413a82a90281 0xb440986d51392 0x1d4a016c1210622 0x2a2c003403f87ca))) (q (q (w 0x2afc00180130f22 0x28bc4e58a108027 0x1ec40578bc90f5e 0xf7c53387bd0f4e) (w 0x4c0018791000e 0x19e55f801307c6 0x2992039c0170bf5 0x2c408d8b9b0eb6)) (q (w 0x1d4c00b81530f7a 0x1ea4009800707ce 0x13e43da87a70006 0x32a033c0a300ce) (w 0x28bc163876d1396 0x1ea42db89990136 0x15d45c280170f4e 0x1e4400380af09fe))))) (q (q (q (q (w 0x1d603380130006 0x1ebc251804b0ef9 0x1d43de813513d2 0x19c3d387a90026) (w 0xc3c88007002e 0x9455f801300aa 0x18f438681ca8027 0x12e3d9811d08f2)) (q (w 0x4c00181250f51 0x1c4046813680cf 0x1fe2f787ba80eb 0x94033816f00a9) (w 0x19e01a814c80ab 0x27f44c080fb0099 0x24a4156840b0b7a 0x214c0c187af035a))) (q (q (w 0x1e9c3d88017106a 0x1360ac80550006 0x1df41888b9115a9 0xc3d487a70042) (w 0xab2043c04d0026 0x173c2e987ad08a2 0x21c026815900aa 0x170a026c0250f76)) (q (w 0xc2e340559222 0x114c07940878026 0x134009810101a6 0x28e1888b90811b) (w 0x109427c8457118d 0xc4c09540b18b6e 0xbbc099803a817f 0x24404a838d1856)))) (q (q (q (w 0xc341878a2d0f5a 0x1d1c40989890806 0x2eec3d7826b02d2 0xc3d487b70f66) (w 0x29c04387a7009a 0x1eba01dc4fb0026 0x1df4013838d030e 0x9ac4c38213044e)) (q (w 0x25c5dd828b0f6a 0xc3d487b7185e 0x1e9c01d8013010e 0xee04687b6804f) (w 0x1e9c3db87090f79 0x9c00981390076 0x38442183f88077 0x1ef2046c04d08a6))) (q (q (w 0x15c3d7808d1486 0x1ec43db8baf04d6 0xec09c80130f4e 0x4ec3de403b804e) (w 0x1ec43db87b50486 0x4c00187a90f4e 0xec27c8027009a 0xa9201dc073004f)) (q (w 0x23ac00f405580aa 0x1542a28ac7006a 0x7e0268087028a 0x105c0338bef0091) (w 0x24da004c0cd0012 0x1df44f881bb051e 0x16dc3d88191106e 0x8c06385448093))))))) (q (q (q (q (q (q (w 0x12602487ae8047 0xc2c37f8b651631 0x1c403a88f70cfe 0x33400480230092) (w 0x54c0a284f1003e 0x9ac12187bd002e 0x1ec43db828b0f6a 0x13400187a90f4e)) (q (w 0x4c01d8027010e 0x7e13481088013 0x1eba011cbaf135a 0x9e3de81351792) (w 0x1ef401380af0045 0x1ea40268013020e 0x27a013c7a70006 0x1e0c0d9835b0a9e))) (q (q (w 0x13e45aa8929058e 0x5c2db815309e2 0x1e9c00187a9009a 0x2ea01dc0130f6a) (w 0x290c0fa82610222 0x5c02b87af00f2 0x50a024c7bd0626 0x1ebc1b8877d027e)) (q (w 0x4d41ef848b0946 0x124011801713d2 0x9c145803b0f7a 0xc3d487a70f62) (w 0x13400480870026 0x4e08a8b548013 0x260048a8b0099 0x1df2011c0891721)))) (q (q (q (w 0x1e9c3db80210146 0x22013c0030f52 0xdc0544009804a 0x1ea43c887b1009e) (w 0xee00b80090006 0x14c3de4049957e 0x9ac3d781251486 0x1ea43d387ab00ae)) (q (w 0x12400b80090006 0x2f443dd404d80be 0x1eba02ac0490272 0x90c52187b500c6) (w 0x1e9c3d580530f7a 0x13400b803b0012 0x154024813904d6 0x7201dc7b10f6e))) (q (q (w 0xacc18886f309e6 0x1844351802d0242 0x1ecc5dd863d0efa 0x1ea43d387910042) (w 0x2afc3db803b0006 0xf74571886e803b 0x1eb45d781211196 0x843d580570efa)) (q (w 0xec00487a70f22 0xc200ec7b3003a 0x1d4c22b8baf15c6 0x2e6c3be8311102a) (w 0x843d587af000e 0x1ea43d387910f6e 0x74004803b0006 0x8c0924007957e))))) (q (q (q (q (w 0x1edc010877d0622 0xec00187a90f4e 0x9d40df4007800e 0x261c41886d51392) (w 0x1df401681210622 0x1e9c3db80210f22 0x2afc01d80030f52 0x74013803a803b)) (q (w 0xa2c0938860803b 0x15c2fd83110f5e 0x300c429826b0efa 0xc3d487a70042) (w 0x5ac00e80070076 0x1840ae40238f6e 0x190442f80b502b6 0x195c43d81d105e6))) (q (q (w 0x85432e82cf0592 0x1b6c4bf80f7041e 0x2b8c3d6886f0eda 0xc3d4831100ae) (w 0x1e9c010877d0242 0xae40b240278ea6 0x221c1e4806d12be 0x16dc571804510de)) (q (w 0x115c3d6815f0f7a 0x1ed401387af0722 0x20543a980170bf6 0x1e443be83110242) (w 0x1ea43d380210f56 0x8c00e80090006 0x9e3db80070076 0x8c00e85d700dd)))) (q (q (q (w 0x3184011401d8076 0xc444fb40238076 0x1eac3a9877d0516 0xc3d487a70042) (w 0x17ec016cabf0012 0x1c01d801d0046 0x2a2003c025004e 0xc02787b1002e)) (q (w 0x118c00ec1390012 0x115c0ac402382b2 0x12f43b64027803a 0x21143d380210efa) (w 0x1eb400e80230cde 0x9c5d7401d804e 0x1ec200ec791003a 0x4e40048003006e))) (q (q (w 0x2b74003401d803a 0x943c8801d02b2 0x1ec2011cabf003b 0x13a43d7402780fe) (w 0x2722018c0030f52 0xc440038bbf046e 0x215c01380210efa 0xde3d380030f52)) (q (w 0xee3d880170361 0x22c3a98269008d 0xa2c1c880390efa 0x6b406c8abf0f6a) (w 0x9c0c188530f5e 0x1ea43d387ab0f62 0x5c00e80090006 0xb2013c007006e)))))) (q (q (q (q (q (w 0x7400385fb07de 0x940138037002e 0x94133805e804f 0xb6003801700ae) (w 0x1ef42db84bb0291 0x9430880bf0e02 0x1c4628bee806f 0x7409f8017004e)) (q (w 0x27dc50b8166808f 0x1ef44f483130916 0xa2c01b8baf008e 0x15c55f802d0f6a) (w 0x5c0138007003a 0x943d380030f52 0xde3d880090f56 0x4b42b38531011d))) (q (q (w 0x15d437b87bd0abe 0x1c01280030f52 0x21aa023c027002e 0x7400380dd0116) (w 0xc3d48027002e 0xdc3d787b10f4e 0x2ebc02340498046 0x1ebc00b80070142)) (q (w 0x2c6415c803c808f 0x1ef42a784f11166 0x9c37b8931044e 0x1ed41c88025002e) (w 0x139a01ec0090f56 0x1ab4433835b019e 0xb1c55187050e06 0x1ef400a899909e2)))) (q (q (q (w 0xf45d7852b026a 0x12402387b50516 0x1c01b87af0046 0xc3d48027002e) (w 0x243d580250f4e 0x5545d840158f62 0x273a011c3110cde 0x1444cc8acd1252)) (q (w 0x9c29580170006 0x55c3de4037800e 0xa2c011801b006e 0x1c00e802d157e) (w 0xc3d48017004e 0x1df43d880250f4e 0x26fc021401b802a 0x1ef40888713052a))) (q (q (w 0x1c0508baf01ba 0x1ea41888017004e 0x124c01280310006 0x6c3d781270f62) (w 0x8e00a877d0f4e 0xe4401c828b157d 0x6c3d780230f6a 0x743d880150efa)) (q (w 0x1eac3d380030f52 0x1c0138add0012 0x1e56384188007 0xa004c2ed0005) (w 0x2ccc0014015868e 0x7619680028037 0xa011c85d0005 0xc2400140278602))))) (q (q (q (q (w 0xc61998002805b 0xa01bc0090431 0xc0c0014039869e 0x10e1828002807b) (w 0xa023c3070005 0xbec001404985f2 0x13e1518002809b 0xa028c3310005)) (q (w 0xbf4001405582a2 0x1864e1800280bf 0x2031cbd70005 0x87400140018012) (w 0x1b6396800280cf 0xa037c9cd0005 0x2400240038166 0x265478a7e800b))) (q (q (w 0x9e013847d139d 0x1df43de831f12ad 0x46203ac7a90042 0x52c03a40798246) (w 0x22cc013841880ff 0x21e22b89ca804f 0x1eda044c9630ef9 0x43d7408b9202)) (q (w 0x1eea000c7ad0f7a 0xa2025c7a90096 0x6a014cb3507ce 0x83412b408d905a) (w 0x9ac18f872a811f 0x7600e85c28123 0x2aac33981e3011d 0xc6c1ad408f84ca)))) (q (q (q (w 0x1ba4356808f0592 0x2e3c05b80e909d6 0x214073865b02fe 0x95a04ac0e71046) (w 0x22e40054037806e 0x102005c3910c16 0x19dc01b40978102 0x641308aab08fe)) (q (w 0x1d443fc40378d0a 0x1d842be8c610bee 0x1c345c8826b0b66 0x18a04fc01b0c7a) (w 0xc7c30a4063874a 0x11e43db40a18946 0x1ec402987b68147 0x1ea400d87ab014f))) (q (q (w 0x299a054c017130a 0x5c04180a9051e 0x2a600b85b706c2 0x181c2de856506e1) (w 0x472059c0170c0a 0x215c49480b30616 0x8dc00b85fb0bd6 0x2ce00d89850152)) (q (w 0x2be205ac01700ad 0x16f4026854915de 0x157c49489050c0e 0x2ce05980b7802e) (w 0x1a9c40d80731201 0x1ea400d80251092 0x1eda054c0a9046e 0x2cc00b80a91362)))))))) (q (q (q (q (q (q (q (w 0x1b404e8b1e8153 0x1b600b87cd0226 0x21408f80930f65 0x1eac00d87b704d6) (w 0x261403987a90f22 0x6c13481668127 0x6437484ea8167 0x215c3d884530166)) (q (w 0x1eac00d8085033a 0x11c5ac40b38f22 0x139a05dc9c106e2 0x2fe00c84910dd2) (w 0x2cc04940c58f5e 0x24e03987a9130a 0x2ebc3d5808d0f21 0x1cc4c280931396))) (q (q (w 0x1ef401080888127 0x2e3c32d86a30113 0x1df405287ae8167 0x2cc437802100ae) (w 0x1a8a059c0170036 0x2ca063c77d1786 0x1ea405487ab0066 0xce3c880730126)) (q (w 0x9ac13489650f6d 0x2e3c32d86a300ea 0x2a454b80870036 0x24c3d480330f56) (w 0x29a019c0250f22 0x21e00d801701ba 0x21c11b81a11391 0x2343d540938f56)))) (q (q (q (w 0x261404980a79396 0xc402d40938f52 0x1ebc054c8810efa 0x1ed43d58085016a) (w 0x1ec2059c01b0f62 0x1eb432387ab02c6 0x6c01980930166 0xbc3d74093930a)) (q (w 0x9ac3da87bd00ae 0x6c04280170f6e 0x1ec402b80c4805f 0x5c13d825f0f7a) (w 0x1b62059c01b010a 0x15c04a87af13b2 0x1ec43da87bd0eda 0x5c01780b3046e))) (q (q (w 0xcc3d584ff0036 0xbe04987a9130a 0x272c32381610f61 0xbe4c2801b005e) (w 0x1eaa049c9850339 0x26140498857010e 0x2e3a043c02f0f52 0xfec0a7409381d6)) (q (w 0x38c0058373089e 0x1ebc24883910126 0x1ed43de87b100ae 0x21c3d580170036) (w 0x232005c9850066 0x2c3d58baf1396 0x2e3c88985005e 0x1df41c881231865))))) (q (q (q (q (w 0x1ed402b80210f5e 0x1eac00d8017010a 0x29c017c00b0066 0x1edc18586668067) (w 0x11426083e9139e 0x162022c0170036 0x1ef4044884b058e 0x1df432d86a3008a)) (q (w 0x214c32380210302 0x272c0198b8b0f52 0x2c00d802f0f5a 0x25ca005c791004a) (w 0x5c2db888713ae 0x2e01c800a805f 0xce00b85b706c1 0xdc2022c0170105))) (q (q (w 0x169c244804d0736 0x215c06987bb0bd2 0x5c4fe801b015a 0xb42a184ca809b) (w 0x1eea016c04d0062 0x215c2d085a70bd2 0x13600b801b015a 0x46c42181030f21)) (q (w 0x5c4fe804d005a 0x1812016c0450036 0x13600b859b1252 0x210c5318b890251) (w 0x1343ec85470a9e 0x196c0168049007a 0x2b4353881b0d46 0x11450286a911b2)))) (q (q (q (w 0x6c00b87b704d6 0x2c02282370f52 0x119a016c00b040a 0x12402d403d884e) (w 0x5c01ec03d0a8a 0x1cdc5da402d805a 0x22a022c01709ee 0x1f54026c6a71036)) (q (w 0x7641c080c880b3 0x18403180670046 0x8e00b84f7008a 0x1ea4016823700b1) (w 0xb600580230036 0x8dc3d4804d1091 0x6c01680330f6e 0x27f2011c00b0046))) (q (q (w 0x41c011402d8092 0xc1e440238016 0x1ec2001c017145a 0x1edc3d48849073e) (w 0x2714019c2370036 0x5c011800b0006 0x124c037877c8007 0x3544de40458916)) (q (w 0x9ac3d887af008a 0x16dc4c580b10f52 0x13e43ec87b70036 0x11600b80230006) (w 0x215c11b807b0035 0xe3db8003008a 0x5c532802d00b5 0xe001800b005b)))))) (q (q (q (q (q (w 0x1161478b8d0b81 0x1142128a751369 0x8c00b80030b6e 0x2c00b89c50066) (w 0x245408440458046 0xc017803c8093 0xeb2017c045002e 0x5c1b881890086)) (q (w 0x15a402f888e807b 0x1ec201ec8a9007a 0x1e443b687af08e2 0x214c02287ad007a) (w 0x27140058003005e 0xe0058023002e 0xe001806d1309 0x1ebc3d880bf0f79))) (q (q (w 0x28b400884570036 0x1e4409e8071002e 0x6c3db87a904d6 0x432011c0030016) (w 0x1b943d1402f89ee 0x1ed401ec7bd18be 0x5c01787b70f62 0xc3d487910036)) (q (w 0x154404840438016 0x843da87bd0efa 0x10c3d4801b0f6e 0x5c0058003005e) (w 0x1edc04f87bc8087 0x21143d487911822 0x10c00080730cde 0xc00d80231396)))) (q (q (q (w 0x4c16380488047 0x1e4400b801b015e 0x2bc4e587a907c6 0x266a009c00b0046) (w 0x20d406d4023951e 0x1540068023175e 0x4c00b83a1006a 0x44516400d8016)) (q (w 0x14740c94011802e 0x1d409481d10f62 0x1a8c38682c9063a 0x18f405183931722) (w 0x1ed43de826b0aa2 0x1ea43b687b70f66 0x6c0068011175e 0x3600980030016))) (q (q (w 0x2f2427c80f914c9 0x4c0058017001a 0xc7423f8b46801b 0x1a14040807d0592) (w 0xe4c23c8b910186 0x1ebc3de866f0d6a 0x6c135876d0f66 0x25241f08a2c8023)) (q (w 0x115c3d840238036 0x8c00c86e90db2 0x3400187af0f7a 0x1ea43db826b0016) (w 0x1e42011c7910036 0x272c5d787b70022 0x4c00187a90046 0x4600580af001a))))) (q (q (q (q (w 0x11c43d880791061 0x2ebc3c8876d0f5e 0x3400887ad1396 0xe2c055400d8026) (w 0x11e41c985df1392 0x1db43dd87bd11de 0x6c05a87ad1396 0x1ea400682370006)) (q (w 0xf8c235401189fe 0x1ad407189810816 0xaec36e87b70052 0x5c00d863d08f2) (w 0x211403e800e8027 0x1ad43b686a30c9a 0x4c4e5863d0cde 0x8dc001801b0022))) (q (q (w 0x3e3d4800b001a 0x3d2008c0170305 0x1edc019826b01e2 0x6c3d4800d046e) (w 0x8dc48a81090016 0x34429801b0f52 0x8406340138016 0xfec205846b0112)) (q (w 0x1ebc00980e31302 0xc42987bd0022 0x5c3d4800d046e 0x2e3c8800f0016) (w 0x1ef435a80c3012d 0x6c05a87af0f76 0x2c42b87a90006 0x4bc01b400f801a)))) (q (q (q (w 0x2724422831b02fe 0x3a407280410cde 0x1db43d987bb0f7a 0x14dc00780570f5e) (w 0x1ea411b80030036 0x5c006800b10ae 0x22437b87b0801f 0x18f435187af0f7a)) (q (w 0xc00784f90012 0x2c42b87a9046e 0x102004c017001a 0x20c402e8081017a) (w 0x272c3dd87bd0d6a 0xc00d80090f5a 0x3400588570f52 0x5401c80250f22))) (q (q (w 0x99a004c45b0007 0x11c2a4400b802e 0xc51783c5125e 0x360018a2f073a) (w 0x1eec3db8ae70f65 0x1cc00d87a90f62 0x115405d400f801a 0x1372008c003002e)) (q (w 0x191c27586dd1172 0x1eb43d887ab0f66 0x3c039801b0022 0xf9c03b87528023) (w 0x1ec43dd861d0dd2 0x3c00887910f52 0x28ba006c00d0036 0x3e001801701a2))))))) (q (q (q (q (q (w 0x3c004800102d1 0x12c00d4009801a 0x1edc004807310ae 0xc404e8a64801f) (w 0x1572008c0170efa 0x1ec4008849300ca 0x1ea405b801f0f5e 0x5a4007800d0036)) (q (w 0x116c5d7400d801a 0x1cc42b800c801f 0x118c00140098012 0x5c060400d8012) (w 0x1afc3d54011895e 0x1d643dd87b30f6e 0x1ea419d80b90022 0x2b8c4fc87ad00e6))) (q (q (w 0xc08280170036 0x2a52008c00d0012 0x76c1058a5d03a6 0x9ac18f889511ee) (w 0x843db86470efa 0x2c01787a90f7a 0x2400b801b09ee 0x12aa005c011001a)) (q (w 0x11640014011881e 0x1dc36384dc8027 0x191c3d58ae30ea6 0x7e001801b0f66) (w 0x1eb400f80111115 0x5c00587a90026 0x2943be400b8012 0x6c3d780210f56)))) (q (q (q (w 0x5c00585fb10ae 0x463d4800d0012 0x1c5c18581cb00d5 0x9a403b89b30216) (w 0xc57187531292 0x48c00d87b30f76 0xfa009c0210efa 0x1ebc009807f04d2)) (q (w 0x17ec42b87a90022 0x5c00d800d0016 0x2601287910012 0x28bc17384b70fbd) (w 0xc00b801d0b6e 0x16dc04d8a2e8017 0xf2006c003002e 0x6c3da87b70016))) (q (q (w 0x128c18f8a0a8017 0x70c08785628023 0x5c29580df05d2 0x1ba43d140138006) (w 0x1df4009875300ee 0x2c00687bd0022 0x1eaa005c01b0f52 0x1ef40138053022e)) (q (w 0x1ea400d877d0142 0x2427c87b50f62 0x273a00fc7b7002e 0x1ef2010c0310976) (w 0x9ac00f80210e46 0x243da87a90f6e 0x5c02b8baf0036 0x5c4628418803f))))) (q (q (q (q (w 0x1eac002853e8043 0x7c01087bd14ca 0x13e43d98baf01f2 0x1ec402b87ad0016) (w 0x2400b801b0f52 0x13c22d8006800b 0x1e00180171166 0x76402883c9145d)) (q (w 0xc00e85b705ce 0x116c000400b802e 0x2c3de87230003 0x1ea400187b704d6) (w 0x2e00d80090f6a 0x4c3a9800113d9 0x343de80110efa 0x243d480030016))) (q (q (w 0x3c09840018036 0x1ec400084f9000e 0x1e440048003000a 0x1ea45e8801a8003) (w 0x1edc00087bb0f62 0x1e000803a800b 0xb432380a90f55 0x1ebc00487b50036)) (q (w 0x1ec43dd800701fe 0x62003c0050002 0x3b448f8097011e 0x5cc351868101de) (w 0x1eb431e86110cde 0x1eec3de80570306 0x6c3d487b10f6a 0x13fc0008009002e)))) (q (q (q (w 0x1a4448400b800e 0x1d4c08d81c302e2 0x191c3d5843510ca 0x3624880030036) (w 0x3401584550131 0x6c3d780031252 0x3442987b8801b 0x1894185831f0efa)) (q (w 0x1eec3de87af0922 0x2c3d487b10f6a 0x40048005000e 0x140b787b0800b) (w 0x601287910002 0x1ea43a988a713d9 0x40018ae30036 0x5401c80250f22))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h27 h55 h61 h91 h95 h104 h108 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u108 (R u104 (R u98 Z1836 98) 104) 108)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4155,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1000 82),Z2076,(R (R Z3224 u125 125) u128 128)⟩,⟨Z317,Z1218,(R (R Z2323 u111 111) u125 125),Z3540⟩,⟨(R Z562 u91 91),Z1479,Z2597,Z3806⟩,⟨(R Z749 u31 31),Z1791,(R u104 Z2901 104),Z3946⟩⟩,⟨⟨(R u65 Z118 65),Z1065,(R u34 Z2122 34),(R u63 Z3272 63)⟩,⟨(R Z378 u40 40),Z1271,Z2343,Z3613⟩,⟨Z621,Z1519,Z2656,Z3854⟩,⟨Z784,Z1892,(R (R Z2960 u123 123) u125 125),Z4019⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1113 82),(R Z2192 u44 44),Z3378⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),Z2369,Z3682⟩,⟨Z650,Z1546,(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨Z813,(R u98 Z1938 98),Z3003,Z4053⟩⟩,⟨⟨(R Z270 u2 2),Z1184,(R u108 Z2265 108),Z3464⟩,⟨(R Z510 u66 66),Z1437,(R u63 Z2402 63),Z3760⟩,⟨Z702,(R u95 Z1633 95),Z2782,Z3913⟩,⟨(R (R Z938 u17 17) u27 27),(R u104 Z2041 104),Z3075,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z2091,(R Z3229 u128 128)⟩,⟨Z328,Z1225,(R (R Z2328 u111 111) u125 125),Z3553⟩,⟨(R Z588 u44 44),(R Z1498 u125 125),(R Z2615 u55 55),Z3817⟩,⟨Z755,(R (R Z1796 u97 97) u100 100),Z2915,Z3956⟩⟩,⟨⟨(R u65 Z128 65),(R Z1074 u81 81),(R u98 Z2148 98),Z3318⟩,⟨Z391,(R u18 Z1290 18),Z2351,Z3617⟩,⟨Z630,Z1530,(R Z2671 u50 50),Z3860⟩,⟨Z788,(R Z1900 u97 97),Z2966,(R (R Z4035 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1121 82),(R u108 Z2200 108),Z3424⟩,⟨(R u65 Z447 65),Z1406,Z2375,Z3706⟩,⟨Z654,(R u127 (R u95 Z1588 95) 127),(R (R Z2750 u119 119) u125 125),Z3886⟩,⟨Z818,(R u98 Z1948 98),(R Z3015 u114 114),Z4060⟩⟩,⟨⟨Z288,Z1190,(R u108 (R Z2273 u100 100) 108),Z3489⟩,⟨Z517,(R Z1441 u91 91),(R Z2459 u40 40),Z3764⟩,⟨Z716,(R Z1658 u128 128),Z2793,Z3918⟩,⟨Z962,(R u104 Z2051 104),(R Z3094 u44 44),Z4118⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1038,Z2102,(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63)⟩,⟨Z341,Z1230,Z2332,Z3581⟩,⟨(R u108 Z600 108),Z1503,(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨(R Z772 u111 111),Z1866,Z2928,(R (R Z3964 u27 27) u91 91)⟩⟩,⟨⟨Z173,(R u18 Z1083 18),(R u108 (R u98 Z2157 98) 108),Z3325⟩,⟨Z406,(R u18 Z1303 18),Z2359,Z3632⟩,⟨Z634,Z1535,Z2691,Z3868⟩,⟨Z792,(R u34 Z1910 34),Z2977,(R (R Z4041 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1151 u31 31) u55 55),(R u108 Z2250 108),Z3439⟩,⟨Z455,Z1412,(R u63 Z2388 63),Z3733⟩,⟨Z663,(R u127 (R u95 Z1599 95) 127),Z2755,Z3900⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1982 u40 40) u55 55),(R u63 Z3023 63),Z4064⟩⟩,⟨⟨Z300,Z1197,Z2283,Z3496⟩,⟨(R Z533 u27 27),(R (R Z1469 u31 31) u61 61),Z2488,Z3787⟩,⟨Z721,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R Z2804 u114 114),Z3925⟩,⟨(R u18 Z971 18),(R u104 (R Z2058 u100 100) 104),(R u108 Z3117 108),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1048 u17 17),(R Z2112 u97 97),(R u63 Z3268 63)⟩,⟨Z350,Z1254,Z2337,Z3594⟩,⟨Z612,Z1510,Z2647,Z3835⟩,⟨Z780,Z1880,Z2946,Z3971⟩⟩,⟨⟨(R u1 Z199 1),(R u18 Z1095 18),Z2185,Z3337⟩,⟨(R u1 Z420 1),(R u82 Z1319 82),Z2364,Z3639⟩,⟨Z645,Z1540,Z2710,Z3877⟩,⟨Z797,(R u34 Z1924 34),Z2994,(R (R Z4047 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1169 95),(R u108 Z2256 108),Z3458⟩,⟨Z492,(R Z1418 u27 27),(R u63 Z2396 63),Z3745⟩,⟨Z687,Z1623,Z2768,Z3906⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1997,(R u63 Z3035 63),Z4077⟩⟩,⟨⟨Z309,Z1205,(R Z2300 u61 61),Z3521⟩,⟨Z545,(R u95 Z1474 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3799⟩,⟨Z726,Z1764,(R (R Z2880 u40 40) u55 55),Z3938⟩,⟨(R u18 Z985 18),(R u104 (R Z2063 u100 100) 104),(R Z3199 u61 61),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4156,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1007 82),Z2077,(R (R Z3225 u125 125) u128 128)⟩,⟨Z318,Z1222,(R Z2324 u111 111),Z3542⟩,⟨(R Z564 u91 91),(R u95 Z1484 95),Z2602,Z3808⟩,⟨(R Z750 u31 31),Z1792,(R u104 Z2904 104),Z3951⟩⟩,⟨⟨(R u65 Z125 65),Z1069,(R u34 Z2134 34),(R u63 Z3273 63)⟩,⟨(R u104 Z383 104),Z1280,Z2345,Z3614⟩,⟨Z622,Z1520,Z2664,Z3857⟩,⟨Z785,Z1893,(R (R Z2961 u123 123) u125 125),Z4030⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1115 82),(R Z2193 u44 44),Z3385⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2370,Z3684⟩,⟨Z651,Z1547,Z2733,Z3883⟩,⟨Z814,(R u104 (R u98 Z1942 98) 104),Z3004,Z4055⟩⟩,⟨⟨(R Z272 u2 2),Z1186,(R u108 Z2268 108),Z3465⟩,⟨Z512,Z1438,Z2435,Z3761⟩,⟨Z703,(R u95 Z1634 95),Z2783,Z3914⟩,⟨(R (R Z941 u17 17) u27 27),(R u104 Z2045 104),Z3080,Z4110⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1023,Z2093,(R u63 Z3233 63)⟩,⟨Z331,Z1226,Z2329,Z3559⟩,⟨(R Z590 u44 44),Z1500,(R Z2616 u55 55),Z3823⟩,⟨(R u95 Z756 95),(R u34 Z1802 34),Z2916,Z3957⟩⟩,⟨⟨(R u65 Z129 65),Z1076,(R u98 Z2151 98),Z3319⟩,⟨(R u104 Z395 104),(R u18 Z1293 18),Z2356,Z3618⟩,⟨Z631,Z1532,Z2678,Z3861⟩,⟨Z789,(R Z1901 u97 97),Z2969,(R (R Z4038 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z226 65),Z1129,(R u108 Z2205 108),Z3427⟩,⟨(R u65 Z449 65),Z1407,Z2377,Z3716⟩,⟨Z657,(R u127 (R u95 Z1589 95) 127),(R Z2751 u125 125),Z3895⟩,⟨Z819,(R u98 Z1950 98),(R Z3016 u114 114),Z4061⟩⟩,⟨⟨Z293,Z1191,(R u108 (R Z2275 u100 100) 108),Z3491⟩,⟨Z519,(R Z1442 u91 91),(R (R Z2460 u40 40) u44 44),Z3765⟩,⟨Z718,(R u34 Z1723 34),Z2794,Z3919⟩,⟨(R (R Z964 u81 81) u91 91),(R u104 Z2052 104),(R Z3096 u44 44),Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1039,Z2103,(R u63 Z3265 63)⟩,⟨Z342,Z1231,Z2333,Z3582⟩,⟨(R u108 Z601 108),Z1504,(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨Z777,Z1867,(R Z2933 u61 61),Z3965⟩⟩,⟨⟨Z184,(R u18 Z1087 18),(R u108 (R u98 Z2158 98) 108),Z3327⟩,⟨(R u1 Z411 1),(R u18 Z1305 18),Z2361,Z3633⟩,⟨Z637,Z1536,(R (R Z2694 u100 100) u114 114),Z3873⟩,⟨Z793,(R u34 Z1911 34),Z2978,(R (R Z4044 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1153 u31 31) u55 55),(R u108 Z2252 108),Z3445⟩,⟨Z459,Z1413,(R u63 Z2390 63),Z3735⟩,⟨Z664,(R u95 (R Z1600 u91 91) 95),Z2757,(R (R Z3901 u27 27) u91 91)⟩,⟨(R u82 Z906 82),(R (R Z1983 u40 40) u55 55),(R u63 Z3024 63),Z4070⟩⟩,⟨⟨Z302,Z1199,Z2294,Z3498⟩,⟨(R Z536 u27 27),(R (R Z1470 u31 31) u61 61),Z2499,Z3789⟩,⟨Z722,Z1746,(R Z2805 u114 114),Z3934⟩,⟨(R u18 Z972 18),(R u104 (R Z2059 u100 100) 104),(R (R Z3119 u123 123) u128 128),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1053,(R Z2114 u97 97),(R u63 Z3269 63)⟩,⟨Z351,(R (R Z1256 u17 17) u27 27),Z2338,Z3595⟩,⟨Z618,Z1513,Z2652,Z3837⟩,⟨Z781,Z1881,Z2947,Z3972⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1103 82),Z2186,Z3339⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),Z2365,Z3641⟩,⟨Z646,Z1541,(R (R Z2721 u55 55) u61 61),Z3879⟩,⟨Z804,(R u104 (R u98 Z1932 98) 104),Z2995,(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨Z247,(R u95 Z1172 95),(R u108 Z2259 108),Z3460⟩,⟨Z497,Z1432,(R u63 Z2398 63),Z3756⟩,⟨Z692,(R Z1629 u31 31),(R Z2776 u50 50),Z3908⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),(R Z3042 u27 27),Z4078⟩⟩,⟨⟨Z310,Z1212,(R Z2302 u61 61),Z3524⟩,⟨Z551,(R u95 Z1475 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3800⟩,⟨Z735,Z1766,(R Z2881 u55 55),Z3940⟩,⟨(R u82 Z997 82),Z2064,(R Z3200 u61 61),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4160,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1009 82),Z2080,(R (R Z3226 u125 125) u128 128)⟩,⟨Z320,Z1223,(R (R Z2325 u111 111) u125 125),Z3543⟩,⟨Z565,(R u95 Z1485 95),Z2603,Z3809⟩,⟨Z752,(R (R Z1794 u97 97) u100 100),(R (R Z2907 u119 119) u128 128),Z3952⟩⟩,⟨⟨(R u65 Z126 65),(R Z1070 u81 81),(R u34 Z2137 34),(R u63 Z3274 63)⟩,⟨(R u104 Z386 104),(R (R Z1282 u81 81) u91 91),Z2348,Z3615⟩,⟨Z626,Z1526,Z2665,Z3858⟩,⟨Z786,Z1894,(R (R Z2964 u123 123) u125 125),Z4032⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1119 82),(R Z2195 u44 44),Z3395⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2371,Z3686⟩,⟨Z652,Z1548,(R (R Z2747 u119 119) u125 125),Z3884⟩,⟨Z815,(R u104 (R u98 Z1943 98) 104),Z3010,Z4056⟩⟩,⟨⟨Z275,Z1187,(R u108 (R Z2270 u100 100) 108),Z3467⟩,⟨Z513,Z1439,(R (R Z2456 u40 40) u44 44),Z3762⟩,⟨Z705,(R u95 Z1637 95),Z2787,Z3916⟩,⟨Z950,(R u104 Z2046 104),(R Z3092 u44 44),Z4113⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1027,Z2094,(R u63 Z3235 63)⟩,⟨Z335,Z1227,Z2330,Z3560⟩,⟨Z593,Z1501,(R Z2619 u55 55),Z3826⟩,⟨Z761,Z1852,Z2926,Z3959⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1077 18),(R u98 Z2152 98),Z3321⟩,⟨(R u104 Z399 104),(R u18 Z1297 18),Z2357,Z3619⟩,⟨Z632,Z1533,Z2680,Z3862⟩,⟨Z790,(R Z1903 u97 97),Z2971,(R (R Z4039 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z227 65),Z1132,Z2211,Z3432⟩,⟨(R u65 Z450 65),Z1410,Z2381,Z3719⟩,⟨Z659,(R u127 (R u95 Z1594 95) 127),(R (R Z2752 u119 119) u125 125),Z3896⟩,⟨Z826,Z1958,(R Z3017 u114 114),Z4062⟩⟩,⟨⟨(R Z296 u66 66),Z1192,Z2276,Z3493⟩,⟨Z525,Z1447,(R u108 (R u104 Z2472 104) 108),Z3771⟩,⟨Z719,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2799,(R (R Z3923 u27 27) u91 91)⟩,⟨(R (R Z967 u81 81) u91 91),(R u104 Z2053 104),(R u108 Z3111 108),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1043,Z2106,(R u63 Z3266 63)⟩,⟨Z344,Z1235,Z2335,Z3589⟩,⟨Z605,Z1507,(R (R Z2645 u119 119) u123 123),Z3831⟩,⟨Z778,Z1872,(R Z2934 u61 61),Z3966⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u18 Z1089 18),(R u98 Z2160 98),Z3328⟩,⟨(R u1 Z414 1),(R u18 Z1306 18),Z2362,Z3635⟩,⟨Z638,Z1538,(R (R Z2699 u100 100) u114 114),Z3874⟩,⟨Z794,(R u34 Z1922 34),(R Z2989 u50 50),(R (R Z4045 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1154 u31 31) u55 55),(R u108 Z2253 108),Z3451⟩,⟨Z486,Z1414,(R u63 Z2392 63),Z3739⟩,⟨Z665,Z1606,Z2762,Z3902⟩,⟨(R u82 Z907 82),(R Z1984 u55 55),(R u63 Z3029 63),Z4073⟩⟩,⟨⟨Z305,Z1200,(R Z2297 u61 61),Z3500⟩,⟨Z539,(R (R Z1471 u31 31) u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3793⟩,⟨Z723,Z1751,Z2859,Z3935⟩,⟨(R u18 Z981 18),(R u104 (R Z2060 u100 100) 104),Z3177,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1058,(R Z2115 u97 97),(R u63 Z3270 63)⟩,⟨Z353,(R (R Z1259 u17 17) u27 27),Z2339,Z3596⟩,⟨Z619,Z1515,Z2653,Z3849⟩,⟨Z782,Z1886,Z2948,Z3976⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1107 82),Z2190,Z3341⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),Z2367,Z3670⟩,⟨Z647,Z1542,(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨Z805,(R u98 Z1936 98),Z2997,(R (R Z4049 u27 27) u91 91)⟩⟩,⟨⟨Z249,(R Z1178 u119 119),(R u108 Z2261 108),Z3462⟩,⟨Z498,Z1433,(R u63 Z2399 63),Z3758⟩,⟨Z694,(R Z1630 u31 31),(R Z2779 u50 50),Z3909⟩,⟨Z924,(R u104 Z2039 104),Z3071,Z4104⟩⟩,⟨⟨Z314,Z1215,Z2309,Z3536⟩,⟨Z556,(R u95 Z1476 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3801⟩,⟨(R Z747 u31 31),Z1789,(R (R Z2883 u40 40) u55 55),(R (R Z3944 u27 27) u91 91)⟩,⟨(R u82 Z998 82),Z2065,(R Z3201 u61 61),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),(R Z2089 u33 33),(R (R Z3227 u125 125) u128 128)⟩,⟨Z323,Z1224,(R (R Z2326 u111 111) u125 125),Z3546⟩,⟨Z568,(R u95 Z1487 95),Z2614,Z3813⟩,⟨(R u95 Z753 95),(R (R Z1795 u97 97) u100 100),Z2912,Z3955⟩⟩,⟨⟨(R u65 Z127 65),(R Z1072 u81 81),(R u108 (R u98 Z2145 98) 108),Z3317⟩,⟨(R u104 Z389 104),Z1288,Z2349,Z3616⟩,⟨Z628,Z1529,(R Z2670 u50 50),Z3859⟩,⟨Z787,Z1898,Z2965,(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1120 82),(R u108 Z2198 108),Z3397⟩,⟨(R u65 Z446 65),Z1394,Z2374,Z3688⟩,⟨Z653,(R u127 (R u95 Z1583 95) 127),(R (R Z2748 u119 119) u125 125),Z3885⟩,⟨Z817,(R u104 (R u98 Z1944 98) 104),(R Z3013 u114 114),Z4059⟩⟩,⟨⟨Z287,Z1189,(R u108 (R Z2271 u100 100) 108),Z3488⟩,⟨Z516,Z1440,(R Z2458 u44 44),Z3763⟩,⟨Z714,(R u95 Z1640 95),Z2788,Z3917⟩,⟨Z953,(R u104 Z2047 104),Z3093,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1032,Z2096,(R u63 Z3242 63)⟩,⟨Z336,Z1228,Z2331,Z3561⟩,⟨(R u108 Z595 108),Z1502,(R Z2620 u55 55),Z3827⟩,⟨(R u95 Z767 95),Z1854,Z2927,Z3960⟩⟩,⟨⟨Z172,(R u18 Z1081 18),(R u108 (R u98 Z2154 98) 108),Z3324⟩,⟨Z400,(R u18 Z1299 18),Z2358,Z3620⟩,⟨Z633,Z1534,Z2682,Z3866⟩,⟨Z791,Z1905,Z2972,(R (R Z4040 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1135,(R (R Z2222 u111 111) u123 123),Z3434⟩,⟨(R u65 Z452 65),Z1411,(R u63 Z2385 63),Z3722⟩,⟨Z660,(R u127 (R u95 Z1595 95) 127),Z2753,Z3897⟩,⟨Z827,(R (R Z1979 u40 40) u55 55),(R u63 Z3019 63),Z4063⟩⟩,⟨⟨(R Z298 u66 66),Z1196,Z2281,Z3495⟩,⟨Z530,Z1455,(R u108 (R u104 Z2479 104) 108),Z3773⟩,⟨Z720,(R u98 Z1739 98),(R Z2802 u114 114),Z3924⟩,⟨Z970,(R u104 Z2057 104),Z3112,Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1046 u17 17),Z2109,(R u63 Z3267 63)⟩,⟨Z345,Z1242,Z2336,Z3591⟩,⟨(R u108 Z607 108),Z1509,(R (R Z2646 u119 119) u123 123),Z3832⟩,⟨Z779,(R Z1877 u33 33),(R Z2935 u61 61),Z3969⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),(R u18 Z1094 18),Z2170,Z3335⟩,⟨(R u1 Z417 1),(R u82 Z1316 82),Z2363,Z3637⟩,⟨Z643,Z1539,Z2700,Z3875⟩,⟨Z796,(R u34 Z1923 34),Z2992,(R (R Z4046 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1155 u31 31) u55 55),(R u108 Z2255 108),Z3452⟩,⟨Z491,(R Z1415 u27 27),(R u63 Z2394 63),Z3741⟩,⟨Z671,Z1617,Z2767,Z3903⟩,⟨(R u82 Z910 82),(R u104 Z1991 104),(R u63 Z3030 63),Z4075⟩⟩,⟨⟨Z308,Z1202,(R Z2299 u61 61),Z3517⟩,⟨Z543,(R (R Z1473 u31 31) u61 61),Z2525,Z3797⟩,⟨Z724,Z1763,Z2872,Z3936⟩,⟨(R u18 Z982 18),(R u104 (R Z2062 u100 100) 104),Z3197,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1064,Z2117,(R u63 Z3271 63)⟩,⟨(R Z377 u40 40),Z1268,Z2341,Z3603⟩,⟨Z620,Z1516,Z2655,Z3852⟩,⟨Z783,Z1887,(R (R Z2959 u123 123) u125 125),(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1109 82),(R Z2191 u44 44),Z3372⟩,⟨(R u1 Z426 1),(R u82 Z1325 82),Z2368,Z3680⟩,⟨Z648,Z1545,(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨Z807,(R u98 Z1937 98),Z2998,Z4050⟩⟩,⟨⟨Z261,Z1182,(R u108 Z2262 108),Z3463⟩,⟨(R Z509 u66 66),Z1436,(R u63 Z2401 63),Z3759⟩,⟨Z695,(R Z1631 u31 31),Z2781,Z3912⟩,⟨Z936,(R u104 Z2040 104),Z3073,Z4105⟩⟩,⟨⟨Z315,Z1217,Z2320,Z3538⟩,⟨(R Z559 u91 91),Z1478,Z2594,Z3803⟩,⟨(R Z748 u31 31),Z1790,(R (R Z2884 u40 40) u55 55),Z3945⟩,⟨(R u82 Z999 82),Z2067,Z3221,Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
