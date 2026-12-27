import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8633913990596238000266) (lf 16174948497) (lf 3318163)) (node (lf 113811198697607) (lf 133603213631667) (lf 6376087631) (lf 119857371365406)) (node (lf 50029859659787) (lf 846779546229620890) (lf 1941613) (lf 113262583201856)) (node (lf 10805813401) (lf 1663051) (lf 576527280676700264) (lf 10805813401))) (node (node (lf 13355835527) (lf 26941189349391) (lf 1745107) (lf 113259361976336)) (node (lf 5570224147) (lf 1499191) (lf 133056612294818) (lf 704547)) (node (lf 6862900449933387776138) (lf 1581239) (lf 7449927759) (lf 16643981379)) (node (lf 1384611) (lf 981897982156300426) (lf 8255266875) (lf 1384611))) (node (node (lf 13624254603) (lf 11745452199) (lf 1745049) (lf 113259898847256)) (node (lf 1237015) (lf 1515577) (lf 1044962122311188646) (lf 126455514972206)) (node (lf 52228882915343) (lf 12953559201) (lf 1085497268139327664) (lf 16643981398)) (node (lf 127005875364007) (lf 1695823) (lf 909407) (lf 127005875364007))) (node (node (lf 43433863553039) (lf 132504104607919) (lf 120960977617098) (lf 10469687324)) (node (lf 819742003801809042) (lf 136902151184537) (lf 1925227) (lf 133053121708086)) (node (lf 35736342749213) (lf 127007486189767) (lf 136905641320661) (lf 15704490090)) (node (lf 15637881001) (lf 62127843434513) (lf 3195173) (lf 15637881001)))) (node (node (node (lf 1204363) (lf 11879686315) (lf 63228026216531) (lf 3244397)) (node (lf 7600842271574581174410) (lf 8929061901273753084066) (lf 6375989279) (lf 133051511095326)) (node (lf 102815008792731) (lf 68723570860085) (lf 132507057873069) (lf 126456722931776)) (node (lf 12953329817) (lf 99740291179273090748661770) (lf 16712114409) (lf 12953329817))) (node (node (lf 7305658333200028598407) (lf 61026049777679) (lf 1810645) (lf 128652524994576)) (node (lf 12013707411) (lf 30239992635415) (lf 65427989127207) (lf 15704809578)) (node (lf 8043618172539877081226) (lf 1532079) (lf 4722875450107926216784) (lf 126457662455886)) (node (lf 1482921) (lf 7315628109) (lf 4722929499901061201980) (lf 1482921))) (node (node (lf 11476885643) (lf 792729753094504590) (lf 2039961) (lf 128653061865496)) (node (lf 47832447000599) (lf 66524279136281) (lf 66528037642343) (lf 136351119769646)) (node (lf 423355959239426062) (lf 869298094524989600) (lf 4501537042520553046066) (lf 131956025983066)) (node (lf 8486322024707362447522) (lf 4058707078566841466894) (lf 8658067521) (lf 8486322024707362447522))) (node (node (lf 87420906365067) (lf 106114751733905) (lf 120410617757850) (lf 131951865233436)) (node (lf 1253401) (lf 67624059232299) (lf 4501501009324950700106) (lf 12482797626)) (node (lf 18143888220177) (lf 126457663258823) (lf 136355885252788) (lf 136355683172466)) (node (lf 58827831861259) (lf 14027448521) (lf 3309863) (lf 58827831861259)))) (node (node (node (lf 1105927) (lf 12685025453) (lf 120410819158163) (lf 83572547584016)) (node (lf 97317584773261) (lf 12416622771) (lf 1712289) (lf 12214255651)) (node (lf 120409073885339) (lf 68723839311917) (lf 131957301805228) (lf 136352327729216)) (node (lf 352291) (lf 113813212455051) (lf 8389615731) (lf 352291))) (node (node (lf 900812294652502150) (lf 495422350444249102) (lf 52232641470487) (lf 9664692240)) (node (lf 14161207443) (lf 531455546046595094) (lf 4353927053985891008550) (lf 1335420)) (node (lf 6936696433977169445004) (lf 1433759) (lf 132507057856721) (lf 136353267253326)) (node (lf 30239724216359) (lf 13758980237) (lf 1056887) (lf 30239724216359))) (node (node (lf 86321394720907) (lf 35737416622097) (lf 67626072694811) (lf 10201563160)) (node (lf 47832447049751) (lf 94300641405253634983526424) (lf 136904835915977) (lf 12214362166)) (node (lf 10805829775) (lf 811075) (lf 134706483585203) (lf 128658296356966)) (node (lf 3825541159) (lf 113813078204559) (lf 3162371) (lf 3825541159))) (node (node (lf 113809185431687) (lf 7084346957107568115856) (lf 14832853197) (lf 10940039198)) (node (lf 6789122479188201341064) (lf 549472143847866410) (lf 130307900334283) (lf 12483076154)) (node (lf 10625612834976674545680) (lf 1646791) (lf 8121147447) (lf 10625612834976674545680)) (node (lf 102815948431499) (lf 14027448465) (lf 3277107) (lf 102815948431499)))) (node (node (node (lf 10134560903) (lf 15906349229) (lf 119860996235410) (lf 95667175669776)) (node (lf 7674638256168252850312) (lf 16443187381) (lf 106994141370980030466244642) (lf 12885426211)) (node (lf 120407194820747) (lf 106115557138589) (lf 7584210991) (lf 14630469699)) (node (lf 1400995) (lf 129207314800843) (lf 8255332459) (lf 1400995))) (node (node (lf 5033385995) (lf 97318524510351) (lf 531476438915366934) (lf 95667712540696)) (node (lf 7748434236364146507923) (lf 12282388647) (lf 127008828350631) (lf 11677491246)) (node (lf 8117414155484147122316) (lf 576496490458316832) (lf 132506990739664) (lf 15435874390)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 1007727) (lf 88859811084653856798556166))) (node (node (lf 918828891648401546) (lf 35737416572945) (lf 4501428942383386017818) (lf 100066027552796)) (node (lf 100615582834823) (lf 136901614297241) (lf 132506789159081) (lf 12214640694)) (node (lf 720663361889681550) (lf 1745101) (lf 134156727763122) (lf 15436054630)) (node (lf 15637749927) (lf 114363102445710) (lf 3293443) (lf 15637749927))) (node (node (lf 113810124955787) (lf 92487031319405306755432466) (lf 14832803997) (lf 105563719991326)) (node (lf 50031738724379) (lf 12550824107) (lf 129758144512170) (lf 133053390143546)) (node (lf 10805829785) (lf 15638077641) (lf 7986798679) (lf 10805829785)) (node (lf 129204361715851) (lf 132505178579089) (lf 3178821) (lf 129204361715851))))) (node (node (node (node (lf 1138823) (lf 3288703019) (lf 8855378520966094717072) (lf 3162467)) (node (lf 113811198828687) (lf 133602945163411) (lf 6376087583) (lf 126454441230366)) (node (lf 50031738740763) (lf 1548349) (lf 68727060930667) (lf 12885606464)) (node (lf 10805813393) (lf 50033081294923) (lf 4722911483303528562744) (lf 10805813393))) (node (node (lf 11208417415) (lf 61026184060967) (lf 14832804051) (lf 9664380944)) (node (lf 3422773267) (lf 31339772698647) (lf 827491) (lf 1335382)) (node (lf 8043618172539944263826) (lf 1581231) (lf 7449927727) (lf 1015875)) (node (lf 1417379) (lf 1053955576194228362) (lf 8255135803) (lf 1417379))) (node (node (lf 10403045515) (lf 96218744414351) (lf 16711852185) (lf 10201251864)) (node (lf 17044108140551) (lf 35737953558553) (lf 127558852591782) (lf 128654538260526)) (node (lf 3468132018089646800910) (lf 12953526449) (lf 1990771) (lf 1015894)) (node (lf 127005338427527) (lf 61028197523471) (lf 576527830432464990) (lf 127005338427527))) (node (node (lf 25840603750411) (lf 132503030849681) (lf 990912328639266970) (lf 119857237147676)) (node (lf 819738705199775878) (lf 7084382990303170461848) (lf 61030211084363) (lf 136351656640566)) (node (lf 18144022437905) (lf 113812943986823) (lf 136905641320629) (lf 133057014022256)) (node (lf 15637749897) (lf 14027448525) (lf 3227941) (lf 15637749897)))) (node (node (node (lf 1335435) (lf 12684992683) (lf 50033618214931) (lf 3252619)) (node (lf 7600842271574581174406) (lf 8929061900174174208146) (lf 1810641) (lf 136350046027806)) (node (lf 120407194837147) (lf 68723570860077) (lf 130307900154029) (lf 128655746220096)) (node (lf 12953329809) (lf 99740291233316286277107722) (lf 136905641238713) (lf 12953329809))) (node (node (lf 84122371432583) (lf 216198623455920142) (lf 2007253) (lf 131951059927056)) (node (lf 14161191059) (lf 65424633258023) (lf 4353927054535982596166) (lf 16107462768)) (node (lf 1286173) (lf 1532063) (lf 4722875450107926216752) (lf 128656685744206)) (node (lf 1482925) (lf 14027432139) (lf 4722929499900524331068) (lf 1482925))) (node (node (lf 13624369291) (lf 1450033) (lf 16711753881) (lf 131951596797976)) (node (lf 30238650327059) (lf 66524816023605) (lf 136905372803303) (lf 11677958190)) (node (lf 423355409148067854) (lf 581699) (lf 4501537042520552914994) (lf 133055537627226)) (node (lf 8486285992611741450374) (lf 4058707078016750108686) (lf 8658034801) (lf 8486285992611741450374))) (node (node (lf 113809185431691) (lf 132504104607913) (lf 1810525) (lf 133051376877596)) (node (lf 10268893333) (lf 67624059232283) (lf 4501501009324950700074) (lf 113262180548666)) (node (lf 35736342732825) (lf 113263121064070) (lf 8121147507) (lf 16241361010)) (node (lf 90068884478223274941366282) (lf 132505178595529) (lf 3309867) (lf 90068884478223274941366282)))) (node (node (node (lf 1543626759) (lf 11879686285) (lf 133604958691475) (lf 85771570872336)) (node (lf 7674566190327676371080) (lf 12685058227) (lf 14765654176) (lf 12215148598)) (node (lf 102815008776339) (lf 68723839311901) (lf 7584211051) (lf 12885917760)) (node (lf 417827) (lf 129207314784459) (lf 8389615723) (lf 417827))) (node (node (lf 900812294652559497) (lf 495421800352890894) (lf 65426781003799) (lf 85772107743256)) (node (lf 12013756563) (lf 531454995955236886) (lf 128108608643271) (lf 100067235512366)) (node (lf 8117288054694580748428) (lf 864793395251757214) (lf 132507057856689) (lf 13825441870)) (node (lf 56628540153895) (lf 14832771277) (lf 1056879) (lf 56628540153895))) (node (node (lf 112710479093899) (lf 62126769446959) (lf 4501428942933745877066) (lf 86871887822876)) (node (lf 87421443301523) (lf 101717107974297) (lf 136904835915945) (lf 113261912113206)) (node (lf 87421577519247) (lf 11953940565911115726914) (lf 133605898215603) (lf 131956831289446)) (node (lf 11879653543) (lf 114363102478534) (lf 3187075) (lf 11879653543))) (node (node (lf 96217938927759) (lf 1466419) (lf 14832853149) (lf 95668115193886)) (node (lf 1269787) (lf 549472143847866394) (lf 130307900137643) (lf 126456320278586)) (node (lf 88521357631641) (lf 15638012103) (lf 7986896999) (lf 88521357631641)) (node (lf 129205167038635) (lf 132505178595473) (lf 3309875) (lf 129205167038635)))) (node (node (node (lf 13355786375) (lf 15906218125) (lf 133055135768722) (lf 100065222246416)) (node (lf 7674638256168252833928) (lf 12685058197) (lf 133606435250403) (lf 12886237248)) (node (lf 120409073901723) (lf 106115557073053) (lf 7449960551) (lf 15435874371)) (node (lf 1466531) (lf 120410416439435) (lf 8255332443) (lf 1466531))) (node (node (lf 9597722763) (lf 11879702695) (lf 531476438915268630) (lf 100065759117336)) (node (lf 86321931657363) (lf 12282388631) (lf 127558852821190) (lf 113261375242286)) (node (lf 8117414157133615890572) (lf 576496490458251296) (lf 132506990739632) (lf 15704342614)) (node (lf 127005338443943) (lf 14832738445) (lf 1007711) (lf 127005338443943))) (node (node (lf 1171471) (lf 62126769446929) (lf 121510733439179) (lf 102265050841116)) (node (lf 100615985488019) (lf 136902151184565) (lf 1080992019110232232) (lf 126456051843126)) (node (lf 1318945) (lf 14228750536) (lf 133605831098546) (lf 131957099724906)) (node (lf 12416589993) (lf 113813011087502) (lf 3326211) (lf 12416589993))) (node (node (lf 113811198697611) (lf 133602945179827) (lf 14832738461) (lf 10603749406)) (node (lf 32437673615379) (lf 12550824091) (lf 1062978719843958954) (lf 136351925076026)) (node (lf 10805829777) (lf 1908937) (lf 7986798647) (lf 10805829777)) (node (lf 129205167022219) (lf 16174948553) (lf 3244363) (lf 129205167022219))))) (node (node (node (node (lf 1204359) (lf 3020251149) (lf 1728595) (lf 3309923)) (node (lf 6420178585566483398790) (lf 133603213598867) (lf 6376054863) (lf 128653464518686)) (node (lf 87421711769747) (lf 35738222026781) (lf 110016382146554406048989228) (lf 119859653066816)) (node (lf 12953329821) (lf 58829979639883) (lf 576527280676700216) (lf 12953329821))) (node (node (lf 13355901063) (lf 61026184060943) (lf 16443416787) (lf 119856431841296)) (node (lf 5570256915) (lf 65424767508519) (lf 893029) (lf 14631067738)) (node (lf 8043618172539944263818) (lf 1581215) (lf 7449731119) (lf 13825130574)) (node (lf 1482915) (lf 1053962173263995018) (lf 4722929499901061333084) (lf 1482915))) (node (node (lf 11476787339) (lf 11745452175) (lf 2040009) (lf 119856968712216)) (node (lf 30238650343447) (lf 66524816023607) (lf 127008761233574) (lf 131953073193006)) (node (lf 423355959239458838) (lf 12953526433) (lf 65428660052019) (lf 126458467762266)) (node (lf 127005875298439) (lf 4058707078566841499718) (lf 8658067577) (lf 127005875298439))) (node (node (lf 25840603750407) (lf 132504104607917) (lf 120960977617050) (lf 126454307012636)) (node (lf 819742003801809030) (lf 9150418326558640242840) (lf 59930564976683) (lf 12214829110)) (node (lf 35736342749209) (lf 127007083520135) (lf 134706483601589) (lf 136355548954736)) (node (lf 1400875) (lf 132505178595533) (lf 3260709) (lf 1400875)))) (node (node (node (lf 1335443) (lf 11611234445) (lf 102158438020455122562727954) (lf 3187075)) (node (lf 7600842271574514024582) (lf 3825639475) (lf 1810593) (lf 10604216350)) (node (lf 120407060603027) (lf 68723570860061) (lf 132507057627309) (lf 131954281152576)) (node (lf 7084274890716363292816) (lf 120410416455883) (lf 16712016057) (lf 7084274890716363292816))) (node (node (lf 110511187435657) (lf 495422350444281894) (lf 1745045) (lf 133050571571216)) (node (lf 10403111059) (lf 531455546046693414) (lf 4353927054535982596134) (lf 16644333688)) (node (lf 3394471143134332141580) (lf 1499311) (lf 4722875450107926020144) (lf 131955220676686)) (node (lf 98967590600866) (lf 14832738507) (lf 4612235521360850026556) (lf 98967590600866))) (node (node (lf 13624500363) (lf 35737416622125) (lf 136353670561944) (lf 133051108442136)) (node (lf 30238650327047) (lf 66524816023593) (lf 132506789404873) (lf 102266795671606)) (node (lf 88521357615247) (lf 614467) (lf 4501537041969656250418) (lf 136354072559706)) (node (lf 8486322021408760414342) (lf 114912858300615) (lf 8658034753) (lf 8486322021408760414342))) (node (node (lf 87420906365063) (lf 132503030800529) (lf 68725718605853) (lf 136349911810076)) (node (lf 10805780631) (lf 67623924949019) (lf 4501501009324950503466) (lf 12482953274)) (node (lf 35736342732817) (lf 126457260597382) (lf 8121147495) (lf 16644014200)) (node (lf 90068884532266470469812234) (lf 114912858284177) (lf 3326251) (lf 90068884532266470469812234)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 133605361344659) (lf 86871082516496)) (node (lf 7674638247921714299016) (lf 12148170901) (lf 1859683) (lf 12482723875)) (node (lf 120407194820755) (lf 103916399665309) (lf 7584211047) (lf 13825065027)) (node (lf 811043) (lf 120410282221707) (lf 8389615707) (lf 811043))) (node (node (lf 2885787659) (lf 97318524510375) (lf 65426780905495) (lf 86871619387416)) (node (lf 14161240211) (lf 12416639155) (lf 128108608643239) (lf 102266258800686)) (node (lf 8117414157133615939732) (lf 1581121) (lf 132507057660081) (lf 14630469718)) (node (lf 30239724199943) (lf 15906513101) (lf 1056863) (lf 30239724199943))) (node (node (lf 112710479126669) (lf 62125695688721) (lf 4501428942933745877018) (lf 10940022812)) (node (lf 100615582834835) (lf 136901614297269) (lf 136905372803273) (lf 12214517814)) (node (lf 10671579287) (lf 1679561) (lf 134156727894226) (lf 133056342933606)) (node (lf 12416524455) (lf 936862535504150670) (lf 3227907) (lf 12416524455))) (node (node (lf 113810124972175) (lf 63225878470707) (lf 121510733455517) (lf 100066161770526)) (node (lf 32437673631771) (lf 549472143847800858) (lf 129207851638955) (lf 128655343566906)) (node (lf 88521357631633) (lf 13490512009) (lf 7986896983) (lf 88521357631633)) (node (lf 129204227498123) (lf 16174948557) (lf 3211577) (lf 129204227498123)))) (node (node (node (lf 10134610055) (lf 8707709976289488486540) (lf 133055538421906) (lf 102264245534736)) (node (lf 1812127763) (lf 16443220149) (lf 128658297348258) (lf 1335363)) (node (lf 120409073868947) (lf 864795044787683500) (lf 7449960527) (lf 15704342595)) (node (lf 1859747) (lf 129206509461643) (lf 8255332411) (lf 1859747))) (node (node (lf 10403029131) (lf 97318524477583) (lf 4353854987594686316566) (lf 102264782405656)) (node (lf 117108525703317) (lf 12282290327) (lf 127558852821158) (lf 11677646894)) (node (lf 1302559) (lf 576496490189815840) (lf 132506990543024) (lf 16107044950)) (node (lf 127005875314855) (lf 15906480269) (lf 974959) (lf 127005875314855))) (node (node (lf 25840603766799) (lf 132503030849709) (lf 121510733439131) (lf 105563585773596)) (node (lf 100615985488007) (lf 136901614280857) (lf 1117020816129196200) (lf 128655075131446)) (node (lf 18144022470681) (lf 1630279) (lf 2007157) (lf 133056611369066)) (node (lf 15637815465) (lf 1712209) (lf 3178785) (lf 15637815465))) (node (node (lf 96217938911367) (lf 133603213615283) (lf 995415378645057692) (lf 113260301500446)) (node (lf 50029859659795) (lf 12550758555) (lf 129758144315562) (lf 12483264570)) (node (lf 12953329823) (lf 1646729) (lf 7986667575) (lf 12953329823)) (node (lf 6862972516324592599178) (lf 14027399313) (lf 3342667) (lf 6862972516324592599178))))) (node (node (node (node (lf 1335431) (lf 7315267629) (lf 50033618231379) (lf 3342691)) (node (lf 7600842263877932630150) (lf 6863008549520194945170) (lf 6376054815) (lf 131951999451166)) (node (lf 87421711769739) (lf 68723839311931) (lf 132507057873101) (lf 12885729344)) (node (lf 10805780625) (lf 50033081278475) (lf 576527280676601912) (lf 10805780625))) (node (node (lf 13356032135) (lf 61026049810471) (lf 14295916693) (lf 126453501706256)) (node (lf 10134659219) (lf 65424767508503) (lf 1892455) (lf 15436374118)) (node (lf 8043618171440365453450) (lf 1532087) (lf 1974385) (lf 119860592590926)) (node (lf 1417385) (lf 5436448843) (lf 4722929499901061333052) (lf 1417385))) (node (node (lf 13624270987) (lf 11745419407) (lf 1646745) (lf 126454038577176)) (node (lf 47830836387863) (lf 66524279136297) (lf 1908841) (lf 133052584837166)) (node (lf 423355959239458830) (lf 12953460897) (lf 4501537042520553046098) (lf 128657491050586)) (node (lf 6715398561535624495238) (lf 4058707078566841499662) (lf 8658067569) (lf 6715398561535624495238))) (node (node (lf 43433863667727) (lf 132503030833297) (lf 120960977551514) (lf 128653330300956)) (node (lf 819742003734659206) (lf 1531963) (lf 61030076604459) (lf 105565599039546)) (node (lf 35736342749201) (lf 127007486173319) (lf 134706416484532) (lf 16107143280)) (node (lf 58827831894059) (lf 114912858316945) (lf 3309861) (lf 58827831894059)))) (node (node (node (lf 89070240874630) (lf 15906218155) (lf 133605361361107) (lf 3219847)) (node (lf 97317584773263) (lf 4094074931) (lf 14832771233) (lf 11678277678)) (node (lf 120407060603019) (lf 68723839311925) (lf 130307833036972) (lf 133053792796736)) (node (lf 319523) (lf 129206509478091) (lf 136905574121656) (lf 319523))) (node (node (lf 900812294115631238) (lf 495422350444281870) (lf 16443482325) (lf 136349106503696)) (node (lf 12013723795) (lf 531455546046693398) (lf 4353927054535982366758) (lf 1015843)) (node (lf 88521223397517) (lf 1499295) (lf 4722875450107657584688) (lf 133054732320846)) (node (lf 1368103) (lf 15906480331) (lf 1056891) (lf 1368103))) (node (node (lf 42333143965709) (lf 35737416622121) (lf 1794139) (lf 136349643374616)) (node (lf 47830836371463) (lf 66524816023577) (lf 132506789404841) (lf 105565330604086)) (node (lf 10805829787) (lf 680003) (lf 134706483716275) (lf 14630748250)) (node (lf 8486322024707295297670) (lf 114912858300559) (lf 8657969217) (lf 8486322024707295297670))) (node (node (lf 96216999387271) (lf 132504104607889) (lf 14832853205) (lf 10469998620)) (node (lf 10268876937) (lf 67623924883483) (lf 4501501008774590709802) (lf 119859250413626)) (node (lf 35736342700049) (lf 14027399367) (lf 8121147479) (lf 35736342700049)) (node (lf 129204361732267) (lf 16174948559) (lf 3162419) (lf 129204361732267)))) (node (node (node (lf 9597689991) (lf 12684992653) (lf 133055538430163) (lf 10939924496)) (node (lf 7674638256168252850316) (lf 16443154611) (lf 63229100089443) (lf 12483584058)) (node (lf 102815008776331) (lf 103916399599773) (lf 7584211023) (lf 704579)) (node (lf 1368227) (lf 129206375243915) (lf 8389615675) (lf 1368227))) (node (node (lf 5033287691) (lf 11879702699) (lf 531476438915366982) (lf 10939990040)) (node (lf 14161436819) (lf 12416639143) (lf 128108608413863) (lf 105564793733166)) (node (lf 8117414157133615939724) (lf 576496490458316848) (lf 132506789224625) (lf 827478)) (node (lf 56628540203047) (lf 14027432077) (lf 1007735) (lf 56628540203047))) (node (node (lf 774704907479523466) (lf 35737416605713) (lf 4501428942933745811482) (lf 95667980976156)) (node (lf 87421443301511) (lf 136901614297257) (lf 136905372803241) (lf 119858981978166)) (node (lf 10671546511) (lf 1745097) (lf 134156727894194) (lf 136354877866086)) (node (lf 11342766217) (lf 114363102478478) (lf 3285391) (lf 11342766217))) (node (node (lf 113811198713999) (lf 92487031301390908245950482) (lf 121510733389981) (lf 102265185058846)) (node (lf 50029859676187) (lf 549471593488007194) (lf 129758144512202) (lf 131953878499386)) (node (lf 10805829789) (lf 1712329) (lf 7986896951) (lf 10805829789)) (node (lf 129205167055019) (lf 14027432081) (lf 3350935) (lf 129205167055019)))) (node (node (node (lf 11208351879) (lf 1433647) (lf 1744981) (lf 105562780467216)) (node (lf 3422740499) (lf 16443154581) (lf 133056343859362) (lf 13825761358)) (node (lf 120409073868939) (lf 1581243) (lf 7449960495) (lf 16107044931)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 8255266907) (lf 10773348927599370633250))) (node (node (lf 11476770955) (lf 11879702671) (lf 2040021) (lf 105563317338136)) (node (lf 954862087250813074) (lf 828762948696850582) (lf 1044962122311188646) (lf 119858445107246)) (node (lf 17044242358287) (lf 12953559217) (lf 132506722107568) (lf 16241279062)) (node (lf 127004935774343) (lf 8707854109071898132620) (lf 974943) (lf 127004935774343))) (node (node (lf 43432789811215) (lf 132503030849705) (lf 120410684874907) (lf 113260167282716)) (node (lf 711652314142883974) (lf 136902151184553) (lf 1117024664621220008) (lf 131953610063926)) (node (lf 18144022470673) (lf 56630687948871) (lf 68727597867123) (lf 136355146301546)) (node (lf 12416524425) (lf 44535523123217) (lf 3178789) (lf 12416524425))) (node (node (lf 113810124955783) (lf 133602810945683) (lf 6376087639) (lf 10603905054)) (node (lf 32437673615371) (lf 102816351084699) (lf 129207784521898) (lf 12885450816)) (node (lf 88521223381137) (lf 15638012041) (lf 2039929) (lf 88521223381137)) (node (lf 8633859947400709554314) (lf 132505178546321) (lf 3342675) (lf 8633859947400709554314))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbe12a825b0d6d 0x1dbc30c82530c3d 0x145428b87288ee3 0x1b0403b86268ee7) (w 0xd6a3bac5150a32 0xdbc1eb477786ee 0x15b4255477987b6 0x1d4c28c86c08ef7)) (q (w 0x145429186c48efb 0x174117477d8efa 0x1e06128833c8eff 0x512258c1b70961) (w 0xf9c1eb47838206 0xcf23c3c0770f0b 0xb142c1478984b6 0x1e3624d84ba8f17))) (q (q (w 0x14ba3c7c2cf0679 0x168c2e1479184b6 0x1e5628a85c28f27 0x11823cbc2c50559) (w 0x76426f47998732 0x1dde1d587768f37 0xfb41ad479d87b2 0xd7421b43e787ce)) (q (w 0x1e860db822c8f3f 0x19a23d1c2530679 0x7dc33b47a5860a 0x131c2c041f78ce6) (w 0x3c20a83a48f4f 0x167c2d086ee8f53 0x15b42b787388f57 0x144c28d87528f5b)))) (q (q (q (w 0x1d5c2bc87408f5f 0x40c0a347ad8f5a 0x1b242b786bc8f63 0x15bc2be86e28f67) (w 0x1d042b886d48f6b 0x1e741ed47b78f6a 0x15b42b886da8f3b 0x1b8c2bd87568f73)) (q (w 0x79c11747b98f72 0x1ef633986770f77 0x1efe0cd8285001d 0x17ba3e0c3f107b1) (w 0x9dc2ef85ef8c1a 0xc1c19b4277833e 0xa6614c85688f87 0x12ba3e2c2530459))) (q (q (w 0x13242c347c78992 0x1f2e2b685c50f93 0xa1a3e6c0c50291 0xc1c19c47cf8522) (w 0x124c21087768fa3 0x12f23e9c46708ca 0xc8c33947d58382 0x1a8c00747d7864a)) (q (w 0x1acc04186d28fb3 0x1f7623f86808fb7 0x1f7e086810f001d 0x1f8637785950df9) (w 0x3a352c6a5001d 0x1a6c00747e38d62 0x1a5e34b800e8fcb 0x11c43f3c3e906b5))))) (q (q (q (q (w 0x1fae1c684668fd3 0x1fb624084850e69 0x48e09280090245 0x1c04092c3e306b5) (w 0x1a3424387428fdf 0x19f424387248fe3 0x19e424387028fe7 0x1224242867e8feb)) (q (w 0x46400747f38fe6 0x15bc3b647f7822a 0x15f436747f98e86 0x15f433f47fb8e06) (w 0x1a4c00747fd8cea 0x1b5416287408d27 0x15f437247ff8e06 0x200e237835a9003))) (q (q (w 0x17c2402c5910b51 0x175e2f282790bae 0x6b22f2c6a30359 0x15bc37d45f18d62) (w 0x15bc34546a38dda 0x11243db46b18cfe 0x19d42b8868a900f 0x1a1c28b867c9013)) (q (w 0x20361cd84669017 0x1f92407c32b0dcd 0x1c3a408c70100f2 0x1c42409c7110ad6) (w 0x1c3a40ac6cf0ae2 0x13e240bc7030aea 0x171434648198936 0x17242e287109037)))) (q (q (q (w 0x1ccc1f78766903b 0x1cf42658738903f 0x1b0426586c49043 0x20962e686b69047) (w 0x209e32885c70c95 0x1af2414c1490ce5 0x212415c673090e 0x20b61ec83d3008e)) (q (w 0x124c1e983ad06b5 0x1bd42d18746905f 0xf8c41747ab8f56 0x1aec24486729063) (w 0x1f763ee867e9067 0x1f7424384830e69 0x20d61cd84608fbb 0x20de34385130d09))) (q (q (w 0x19f241cc1c10985 0x1a1241dc6830a42 0x19da41ec67d0a3a 0x16442cb86890502) (w 0xc14337483f8d1a 0x16442e14841860e 0x19ac18286f89087 0x195c18986ca908b)) (q (w 0x199c1898760908f 0x212e29287009093 0x121c3a0484d8d6e 0x132c405484f8d16) (w 0x1a3c00748519076 0x1a7e34f800e90a7 0x215634484970d09 0x72a42bc50d0a71)))))) (q (q (q (q (q (w 0x76429f41cb832e 0x14543ad485983a6 0x15cc39f485b8a36 0x3d4332485d8af2) (w 0x14fa42fc6f30d06 0x1b12430c37706f6 0x1b0a431c75b0a3e 0x218e43185190a26)) (q (w 0x2196105821909f9 0xf62433c55f0b09 0xc4c19c486986ce 0x21b60f382f490d7) (w 0x6ac172486f861a 0x16d43c04871834e 0x6dc02e823290e7 0x21de13a82f290eb))) (q (q (w 0x9c243cc4c90a51 0x6dc3a2487b83b6 0xc342d5487d8dae 0x220613a82b290ff) (w 0x160a441c60d0ba1 0x157c3454885898e 0x152c21882ae910f 0xdf401744318b76)) (q (w 0x1d7c162870a86fb 0x221e443868c9113 0x222e2e08251045d 0x2446c30d1009) (w 0xdb22e8c5d30ba2 0x36c00745d386de 0x140c2d540db81ba 0x223e01283d881bb)))) (q (q (q (w 0x152a448c55d0b4d 0x9d417848938abe 0x225616482b085e3 0xf5a44bc2c30561) (w 0xbd22e9c3db0ba6 0x1ffc19c489983ca 0x22762da87d09137 0x6bc158489f8586)) (q (w 0x228e125833c9143 0x229616182c50c9d 0x722453c49709dd 0x79c36441c9832e) (w 0xb1435b48a98df6 0x6dc15848ab8d66 0x22be1648584915b 0x4443ef808103f9))) (q (q (w 0xfac1ad48b1808a 0x22d60db82329167 0xf6a24fc19d093d 0x11c27f48b78732) (w 0x157c21848b9808a 0x22ee162833c8863 0x16d445ec3050671 0xab613a82ac917f)) (q (w 0x8c2460c2c50cf1 0x31415748c3836e 0xaba463c2c9118b 0x47423248c984ea) (w 0x233620784609197 0x3a467c3eb07b1 0x14e206bc0d701a6 0x16ec27748d1899a))))) (q (q (q (q (w 0xc0c19d48d38b82 0x235e2af873291ab 0x214a3f4c46f0fd1 0x11a246cc07f0106) (w 0x131c2c348db8732 0x1e262da878891bb 0x237e3fa80830d6d 0x238636282510c55)) (q (w 0x2382471c21f04a6 0x16d43e448e18ee2 0x4643f247c98b7e 0x23962308467016a) (w 0xf5c041832f039d 0x11c41ad83e906c2 0x1a6c01388e508de 0x121438083990fea))) (q (q (w 0x239e381847f0e0a 0xfa41f1880311c9 0x239c1ed83d300fe 0x121438087f50732) (w 0x200e381847f0e0a 0x11c41ad83e907a5 0x1c043fa88e508de 0x1c0c23f8705090a)) (q (w 0x23a60f3822c91cf 0x1fd4473807f07b5 0x239e38184850e02 0xd6a475c7710a59) (w 0x11bc23888ed86e2 0x9c3fb846711df 0x11fc382869b11ce 0x23a2473c7f50e06)))) (q (q (q (w 0xb2438848e98ee2 0xfbc474870c91e3 0xf6437386b707e2 0x1704013832b0662) (w 0x200c38587f5035e 0x23a638184850e02 0x12841ad83610975 0x3c1c687a90822)) (q (w 0xd841ec47a98736 0x11bc1ad83e911e7 0x73c0ec87a908ca 0xe341978331038e) (w 0x1fd434d88e90fee 0x121438088e71006 0x1ea6381847f0e0a 0x79c25d849511a5))) (q (q (w 0x73c0e386e703b2 0x237c1e8832f0656 0x1a6c3d4808300fe 0x1c0c24287010fea) (w 0x239c1c088030e16 0x1ea6210835a839f 0x1fba296c5030a59 0x119a3f7c70107d2)) (q (w 0x10c1eb480388e2 0x239e238835a91a7 0x1182474c46f08c1 0xc3432e48f588e2) (w 0x23e6214835a91ef 0xf5a47dc3b306ee 0x1fc40848fd8106 0x14b438948118e02))))))) (q (q (q (q (q (q (w 0xf741f7870d0ee2 0x1c2c2e085b507b2 0x14f40ee84dc91ff 0x140427649018a72) (w 0x240e3fb87f489db 0x1c14482c47f0e05 0x24262428702920f 0xe64483490b8e02)) (q (w 0xcc43fa490d9216 0x243c43686b6921f 0x16ec32e8713061a 0x1b9c486870b01e6) (w 0x243e08587f490db 0x19e4488c1770925 0xe9424183ad0756 0x2434025890f0e0a))) (q (q (w 0x243e08d87f4921b 0x1c14241832b0cf1 0x21b6486886d121e 0x243606485bf1129) (w 0x23fa487c44506b5 0xcc40bd8399079a 0x1fd4484870102b2 0x108447648ff90da)) (q (w 0x123423288ff07b2 0x21b41c687f502b2 0x21b648389090e02 0x1b3c38481b71219) (w 0x18fc388832f0986 0x237c1bd8447088a 0x11bc1ad87030fea 0xe3443683d1039e)))) (q (q (q (w 0x5443fa41cf920e 0x21b41e781cf0926 0xf3e1d68464839f 0x16920e7c1cf1215) (w 0x2042436c5390a02 0xf4c1ed87ef0822 0x121423088df8e02 0x23fe0e787030fea)) (q (w 0x241a486c7ef07a5 0x11bc48648ff91fe 0x121423f87010e0a 0x23fe0e788ff0e06) (w 0x1a6c1eb80211205 0x240e38288ff039e 0x242a473c46f11cd 0x23bc47f49039206))) (q (q (w 0x1c1448184670e0a 0x1182477c905039e 0x1c0c23f87050842 0x73e47781cf0fde) (w 0x73a47fc061045d 0x73e47788fb1212 0xb8a477c2750a95 0xcc435b49038522)) (q (w 0x241e24a84e8920b 0x5560e781550fe9 0x73c1b8815707b1 0x11bc1ad87ef0fea) (w 0x11942428701071a 0x1c0c23f870502aa 0xf6421087ee82ab 0x2c407180251022))))) (q (q (q (q (w 0xe6c06d80d702aa 0x11fc38284850e02 0x73c3fa869b0e06 0x118401288de81af) (w 0x11fc06b870511ca 0x73c3fa8703090a 0x2c440883d681b7 0x36c23787ef039e)) (q (w 0x1c043fa847f0e0a 0x55606b8703090a 0x1fdc0a9802507a9 0x55c0aa846882af) (w 0x1a6c06d846f0fde 0x121438087f5039e 0x35c381847f0e0a 0x36e1f4812481af))) (q (q (w 0xf4a092c5c10f75 0x18dc007415587de 0x444185f882af 0xa742b441cf86a6) (w 0x6860d0800e86a7 0x11322fcc3fb06b5 0x1c9231bc35506b2 0x1a6e3f6872708fe)) (q (w 0x124a3f6c2550461 0x121439d47f586ee 0x121431047f78e56 0x121435e48838c46) (w 0x121439648df8d76 0x6dc15948e58e7a 0x1bb423f86ee9213 0x1ce423f87449217)))) (q (q (q (w 0x1af423f86be921b 0x190c23f86449227 0x1acc1618638922b 0x246623685aa922f) (w 0x246e39e847f0e91 0x155248ec37106d5 0x103c232891f885e 0x248e182833a9243)) (q (w 0x186a492c39907a5 0x67a493c6b300ba 0xf3c23445d78bae 0x121c0638144879f) (w 0x24ae140855a9253 0xbca496c4b9093d 0xfdc249492f860e 0x102422a49318316))) (q (q (w 0xde41b784c29267 0x24de24d8554926b 0xe8a49cc0f51251 0x24ee23284610096) (w 0xce2435c5c910d5 0xee4287493d8b9a 0x144c28184e8927f 0xdd401844e98b26)) (q (w 0x132c29f43758036 0x250e49381489283 0x73a4a2c10308ad 0xd6a0e7c40b080e) (w 0x243a203c4470882 0xfd42fc440b887e 0xe1407b84568bf3 0x85449f490f8b3e)))))) (q (q (q (q (q (w 0xd6a4a3c53f0a72 0x2526430853b0a1a 0x1ddc1ad83b509f5 0x17c0a3494b86ee) (w 0x253e07a8144929b 0xade2c582b70979 0x162e308815f0c65 0x26c04b80170061)) (q (w 0xf6400f882c802f 0x234e02588d292a3 0x170a4a9c5250b85 0x1d41ec49558ada) (w 0x18e4064843a92af 0x256e02f814892b3 0x10ea4aec5c50d95 0x3440a2495f81a2))) (q (q (w 0x170c2ca86ca92c3 0x259626784bc92c7 0x131c2554967837a 0xc0c09c865692d3) (w 0x25ae2d285a708da 0x25b636085210b85 0x170a4b7c0f31251 0x6fc4b249718b2e)) (q (w 0x12f20dfc1ad0a22 0x13243bd4965804e 0x25ce3eb86b68ef7 0x21e6362877d10f1) (w 0x21e24bac3070d69 0xf7421f86c902aa 0x1b04280836d07a6 0x25de2ca85c290f3)))) (q (q (q (w 0x258a4bcc1fb0f7d 0x1aec2bc84810a42 0x1afc43c86bd0d82 0x258e24a84aa90f3) (w 0x25ee143800903f9 0x1ad42cb830d05e5 0x9cc059800f023e 0x1a3c3ef865701e6)) (q (w 0x118421786cb0ab2 0x19ca3efc87908d2 0x16544b548798656 0x25f6215855492d7) (w 0x1f7e3ef897f89e2 0x260618680f905e5 0x170a4c1c1870109 0x1b0435e89858af2))) (q (q (w 0x261e35f85951226 0xf4a4c4c103125d 0x25da4c5c3d70042 0x262a4c6c6bd0af2) (w 0x148435d898f87de 0x1f7c36089870efa 0x1ad23efc97f0d96 0x264617d898792e2)) (q (w 0x1f7e4bf88e90fbd 0x124a474c2ff03f9 0x126c4be497f82b6 0x10fc36447df8fbe) (w 0x170a3efc7df12ba 0x262c1b649938b8e 0x25e40fe499587a6 0x171c4c64997808a))))) (q (q (q (q (w 0x12043be86c10d8a 0x25564aa86c8931b 0x265435d898d0d95 0xd6c1d78507076a) (w 0x31c21d498d8fbe 0x266e22486391333 0x1afa474c04911d1 0xee41d7898d08c2)) (q (w 0x25ea4c6c7df06b6 0x12f401381bd12f2 0x6b42b484d30976 0x15542ad84ff052e) (w 0xebc285898d0936 0x1f7e34787df06b6 0x10da4bdc10308a9 0x267635d898d86be))) (q (q (w 0x265435d88df1319 0x101420583af076a 0x1b043ef86bd0af2 0x2686283840a933f) (w 0x10da4d1c1870c71 0x14a24d2c35f0ada 0x237c4d249a787c2 0xed435e89950d76)) (q (w 0x1b243ef8405075e 0x1f7c3d486c1133e 0x269628387a8933f 0x158c1ad850b0359) (w 0x15f435949a9884a 0x240fe84fe9357 0xd6c20c83af0a16 0x134c0de84bc935b)))) (q (q (q (w 0x158c13d8556935f 0x13fc47484669363 0xd6c1d783b90a16 0x20a2474c49b081e) (w 0x56c1eb80d100b6 0x1acc249836b0ce6 0xed4002832b0976 0x134c4d783af0772)) (q (w 0x26a41ad8419135a 0x267c24d868f084a 0x1f7c35e847f089e 0x26b621084189353) (w 0x26a44d9c557016e 0x1f7c4cf849b089e 0x12417e81fc9353 0xee428584ff08ce))) (q (q (w 0x1afc207835b075e 0x126c3ef868f1352 0x9c1b549a9933e 0x26de25d89b5897a) (w 0x13124dcc3670989 0x25aa3cdc4bb0f36 0x2ac36585570aba 0xee41de80b5016e)) (q (w 0x1f7c280835b0832 0x25ae227899f0936 0xc1c4ddc10305e9 0x1f7c210896a937b) (w 0x3c26f896492d7 0x119c2b480490352 0xebc1dc855709fe 0x103c20a835b11d2)))))))) (q (q (q (q (q (q (q (w 0x26a43cd896b0d7e 0x267c24d87df0d1e 0x131400f83d891d3 0x2694474496586ce) (w 0x268436247df8fbe 0x257436486cb0b8e 0x62431c47df8fbe 0x23a635988ab0592)) (q (w 0x5124b5c77d12ed 0x171c365499f818a 0x25ae2bc896a934b 0x36c4d4c38f1329) (w 0xe4c47a49bf86b6 0x18624e0c6bf11eb 0xf741f084930306 0x158c13d85589387))) (q (q (w 0x26fc46f896a938b 0x1b0436289a50d7a 0x25ae365835b1382 0x18e24aac59512a9) (w 0xa5c2b449c1859e 0xce24e3c5550ab6 0x16024e4c2cf02d6 0x272e264856d0b96)) (q (w 0x6b44cb85630ab1 0x14e429e84d70412 0xf9427e83d71316 0x8240fe4997871e) (w 0x13dc27c82f9072e 0x15e41af89630ab6 0x14e429e84c70d7a 0x265c35d852107ea)))) (q (q (q (w 0xd6c36087df0d1e 0xfd4480496392d6 0x25ac1ad87df12c6 0x25a64b4853892c7) (w 0xaba4b5c33d0d6d 0xd64205499781a2 0x47c23449cd92c6 0x26464c88464939f)) (q (w 0x251243cc8790d69 0x3e422b49458b46 0x10ac4b149d18b46 0x26464c886be93a7) (w 0x25dc3be83ef1201 0x1b042b687990d7e 0x1b243ef84290d96 0x25524eac963139a))) (q (q (w 0x14844c886c10a42 0x10a436589d50d76 0x2734364856d12c6 0x25564e985590d82) (w 0x21e607b80f910f1 0x7f419781ab050d 0xbe402480b30242 0xe6423a84fd08d2)) (q (w 0x5ac45f49918f32 0x237c4c88912917f 0x1a3c4e9855912aa 0xe82347c9630fbe) (w 0x255627c84f7009a 0x1a3a4b1c0d10d65 0x1a3e4e686c912ba 0x1e624c8c4290925))))) (q (q (q (q (w 0x24bc35b49cd88de 0x16244db49d38b2e 0xd6c1c789c713ab 0x126c27b855512fa) (w 0x14e2347c7df0d1e 0xb0c19e49d78996 0x12760ce849c93b3 0x71a145c19b0515)) (q (w 0x67425041c7832e 0x7f60cc81fc8943 0x7fa100c1990401 0x65c0e641ff8332) (w 0xa260cd8288839b 0x1dca143c19b050d 0x66c3e747758eea 0x238619a88e08f9f))) (q (q (w 0x7aa46cc07911b1 0xd341c541eb8322 0xe261a683888717 0x9e20c8c19103d9) (w 0x129428241ed8326 0x10361a7840c84f3 0x12620dcc18f0371 0x120c3c14499832a)) (q (w 0x9de0c982768a0b 0x10c23c1c1991161 0x165c43744318ade 0x22c62cb892e90df) (w 0x73a497c4891299 0x15f44af41cf869e 0x20c61aa8830929b 0x170a421c5c91085)))) (q (q (q (w 0x121c4cd495f8afa 0x20ce41988289337 0x6fa414c82b1051 0x176400041bf800e) (w 0x176e2ed80008bb3 0x67a000c5d50001 0x17840cf45d58bbe 0x17862f1819e8bbf)) (q (w 0x180a0cfc5e7033d 0x183c2ef45e38c1a 0x630580008bbf 0x17622f0c60b0bc1) (w 0x17dc2f645d98c02 0x176e2fb85da8bcf 0x3a0cbc197001d 0x67400741a5834a))) (q (q (w 0x6660cc800e833b 0x3a0cdc19b001d 0x1a7400741a38346 0x17de338800e8bdb) (w 0x3a300c6a7001d 0x195400746038d56 0x1836356800e8c17 0x3a307c6a9001d)) (q (w 0x1c0d6400f8c2e 0x2e00581ac800f 0x1262006c00d0359 0x1f0a0d6c4a306a2) (w 0x15c43cb44998b92 0x185e24389608947 0x1f1232ac4831289 0x15c446346718a32)))))) (q (q (q (q (q (w 0x1a9e0ae89388d3b 0x1a3a354c4871299 0x101421b46ab8f52 0xd7c36085790d1e) (w 0x244c35e89bf0d76 0x1ab635583590d82 0x262c1eb804510a5 0xfd435d838f09fa)) (q (w 0x1e5e360877d0a42 0x1ada3e1c35d07a5 0x1f1636583470b92 0x1b042bc82fd130d) (w 0xe4c27e847108ce 0x14f413281fc90a7 0x1b1435b82fd07ea 0x1b2c42989a50b92))) (q (q (w 0x119c27e88df0092 0xe4c35e89bf0f2e 0x1f7c356841508e2 0xbf635583590d1e) (w 0x1062355c1c5050d 0x1ecc3d346ad816e 0x15744ea86c9136e 0xe3c1ac86ad0aae)) (q (w 0x13dc34787a90726 0x1e5e17e87df0936 0x14f436483471049 0x26942ab86c513aa) (w 0xeb424987970d5a 0xd641c983ab071e 0x126c27b868f0f52 0x170a17ec2fd0fbe)))) (q (q (q (w 0x137429f47978a36 0x13762878215034e 0xbf43d4c49d0aa9 0x10841ad842b104b) (w 0x1c0cd485386b6 0x40c49449458016 0x258631c8673129b 0x261e0ad818102ee)) (q (w 0x170a4edc3ad07ad 0x1ab42ab49dd8b3e 0xd6417e849d13bf 0x2612412c82510a6) (w 0x14f24f0c6bd1226 0x277c2aa49e38772 0x1b0428d89e093bf 0xbf436186bf0b3e))) (q (q (w 0x2796183833a93c3 0x1b22474c8e90b09 0x13942d649e792ba 0xc342cf82f508ae) (w 0x11ac23d865701f2 0x1b2c2da855d0d86 0x6244b044e58d6a 0x124c35e815b02fa)) (q (w 0xfd418f86b509ca 0x171c2e486c50d6e 0x139642982fd0d96 0x27822d6c5d90be5) (w 0x139635f882509ca 0x1af446f85931309 0x146c230838d0d96 0x17ce23886c30d82))))) (q (q (q (q (w 0x11c41d582fb08cd 0x19cc0688438904b 0x2094249844d02f2 0x11c41ac82810d66) (w 0x1af42bc840510a6 0x1b12412c6c109ca 0x258636083f51396 0x2584249832711d1)) (q (w 0x127441285570aba 0x17cc35e857908e2 0x1b0427282fd10a6 0x46c3f548258d92) (w 0x11c4412882b11be 0x1e5a412c4e510a6 0x168436086bd0af2 0xbf436188250d6a))) (q (q (w 0x124c0bc844c8f2f 0x1e5c41588df07c6 0x1394429847106b2 0x15e41f1899c8f2f) (w 0xe3446c83d4904b 0xd7c06386bb0ce6 0x15e421b843906ba 0x2652412c82507ab)) (q (w 0x237c1f188e9871a 0x1e5c2248639104a 0x17cc20284150d7a 0x214c27282fd0d82) (w 0x124c0c4844c8be7 0x172c35b86c507ea 0x11c41ac86c90b9a 0x1e5e2f9885309ca)))) (q (q (q (w 0x20961fa89a50d89 0x1504132826b000d 0x26942e486c50d6e 0xe541d786cb0336) (w 0x118405985630b12 0x25861e785550ab6 0xe3430c805f0d75 0x3cc32b84670306)) (q (w 0x31c4948149129e 0xf524c2c15b08e2 0x18e44b08405082a 0x1e5c41284490d7a) (w 0x127436085f30b6a 0x214c272847105fa 0x139607b861687ab 0x156a2f9c423123d))) (q (q (w 0x279a3cbc557084a 0xe1427448538ac2 0x258643185c2923f 0xe924cec51d0b85) (w 0x27861ec83d3008e 0x1ecc2e149e98966 0x1afc2cf851d0816 0x10a436183c11276)) (q (w 0x143a4f5c2fd06b6 0x27b629c853f042a 0x25dc43183ef13d2 0x102c3d986cb089e) (w 0xf544f586bb05fa 0x1b0c27486c493d3 0x4840c289d289d3 0x13a41f78493029e))))))) (q (q (q (q (q (q (w 0x2cc36586b501e6 0x119441a838105f6 0x9cc4f486bf08c2 0xbf41ad84290ab2) (w 0x10ac4f586bb092a 0x13a61ad897d06b6 0x13a24bec0c7129d 0x1192274c35b0842)) (q (w 0x103c48949d3829e 0x1ad445588be93d3 0xcac19786b70cae 0x1b2423283250216) (w 0x22fe489882b0c72 0x13a44f484410816 0xcea274c35b0852 0x24624f4c771108e))) (q (q (w 0x26743614919861a 0x243a4f7c7b313d7 0x115a487c65708da 0x1dc43c7487990f2) (w 0x2c420c49f18c72 0x27d60c1849293e7 0x7fa4fbc47b07ee 0xc4c2d549f9808a)) (q (w 0x27f6189833a93f7 0x5f40bd86b70ee2 0x243c33949ff82b6 0x4ac48c86b50656) (w 0x1f5c475490f8b3e 0x27dc30c83c700be 0x243c32b847b1386 0x140c43184e9070a)))) (q (q (q (w 0xf1e17e86c30d8a 0x1acc193887f0d69 0xcbc4d548eb8d52 0x11b447586730b86) (w 0xcec193897491d7 0x19cc35486b3121f 0x6140bb876f0d6e 0x27dc249861902b6)) (q (w 0xd74475865708f6 0x1dbe1f183d30d7a 0xcf243cc46d10f1 0x261c35a48eb922e) (w 0x1adc35e88eb064e 0x27dc0c281810ee2 0x124c0ad88790cae 0xf8c3b78381075a))) (q (q (w 0x167c27483c70d76 0x1b0c362850310c6 0x11b44fd43c785fa 0x245e28286b48edf) (w 0x9bc30c815f0289 0xee423d853d0cae 0x1ad424980d10206 0xc8418f81890d66)) (q (w 0x11ec32b497587ea 0xfd40ad81610926 0xc9c4de86b4930f 0x139c41480d10d66) (w 0x1aec1eb805b13ba 0x1af42cf8381070a 0x228c29e44e78ce6 0x124c0c086569357))))) (q (q (q (q (w 0x22aa43cc3b910f2 0x14f44d5824b121e 0x1adc4c384e710f2 0xfd42cf867312ea) (w 0x23744a344e78d7a 0xcbc0bc88ab0926 0x1ecc22684e7064a 0xd6417e86c30d92)) (q (w 0x245a273c4e907ea 0x18e406388eb064e 0x19cc19788ea90f3 0x56c1a386b710f2) (w 0x14fc4a3824b0926 0x1af427384cb0892 0x13a41fa83d505fa 0x21e62b885c289cf))) (q (q (w 0x16121e3c4e7078d 0xf1c36544e7859e 0x22ae07b8928878f 0x6240c286390cae) (w 0x59449448eb82b6 0xbe0eb802e921f 0x5220ebc4cb128d 0x57c02f891781a2)) (q (w 0xc9c33986570d66 0x258a4bac11b0222 0x170a4b1c7d70642 0x25d435a89878b42) (w 0xf1c35f82fd0d86 0x1aec35e87b30c32 0xfd41f1846710c6 0x11c417e83f70756)))) (q (q (q (w 0x25d627483c70d7e 0x2124dec5930b85 0xf5c4c584670086 0x26f428e86bb071a) (w 0x5e40c386c30d96 0xd6417e87b3089a 0x1afc4ba84710926 0x24f24bac4e9078e)) (q (w 0x44435a49bd8606 0x21ac19c8657060e 0x195c08586729387 0xb3c4e1816b02ca) (w 0x15f419086b29387 0x164c1fa88630b86 0xe341eb49fb8d86 0x52402d805f0d76))) (q (q (w 0x6243398639018e 0x27ec249815b02fa 0x27ee23889310c32 0x1b1443188e10a59) (w 0x1b0c1ee83f707ea 0x164c4b04a018d96 0x281636186cb1407 0x27fe0bb89ff0cad)) (q (w 0x1ad24b7c96f08cd 0x27fc3398985064e 0x1b14502857d0d66 0x261623884930d96) (w 0x119c0a7896f0ce5 0x26142658539075e 0x124c0ad84490c72 0x11c44fd86b71402)))))) (q (q (q (q (q (w 0xeac230496f8d96 0x25d44b786bc930b 0xf5417e83c70d7e 0xf8c46f43c789d2) (w 0x118420a88d892df 0x20ac46f838d07ae 0xf1c489847112de 0x9cc34e43c789d2)) (q (w 0x110435985590c72 0x1adc19087d70842 0x214c21f86c90b9a 0x1b22274c3c706b6) (w 0x1b2c36285c503ae 0x20941ea82fd134a 0xf1a17ec3c709d2 0x1f1429f469d934a))) (q (q (w 0x1b2434e86c50996 0x20941ea849312ba 0xbf617e83c709d2 0x5f435e88eb0ce5) (w 0x170a1e3c5c90d6e 0x24ca274c56b0b36 0x145c2e1469d8b36 0x209607c84548f8b)) (q (w 0x19cc429c0c70871 0x6040bb863911b3 0x11b418985a891d7 0x1ada499c55f0b36) (w 0x25760c2818113e2 0x13fc4b7c20f0a21 0x23624d2c4f712eb 0x10e246cc63902fa)))) (q (q (q (w 0x219a4b1c56b12c6 0x27ee16789f18ad6 0x18e44b186cb0d6e 0xd6c35e84090882) (w 0x258e36482fd0d8e 0x26324ffc15f028d 0x157c4e5498d8812 0x50e02f81429403)) (q (w 0x2582502c5990b85 0x62446c4a078732 0x282619386b291b3 0x267636185991339) (w 0x24a2505c59d0b85 0x22bc3594a0d82c6 0x1ada507c56b0642 0x1b2c2af8a0f1386))) (q (q (w 0x11044e1c63908ca 0xd6c4b186bf0842 0xbf436386c911f2 0x108422088be92c7) (w 0x22fe47c835b12c6 0x24f24b1c46d1119 0x28461678a0f860e 0x26023e2c7c50d89)) (q (w 0x5222a2c59b0a8a 0x3cc2324a13818e 0xe040798466942b 0x22fc21f835a942f) (w 0x26961cc89a49433 0x115250dc0f30c2d 0x257222ac0f708da 0x14e24aec18302b6))))) (q (q (q (q (w 0x157c2b585070f4e 0x287624a854c8f4f 0x9e250fc40508a5 0x9bc29f42798c12) (w 0x288624d89c68c13 0x176a511c49b09ed 0xf241e280370026 0x10ec050840d0bfe)) (q (w 0x13343c64013886e 0x103c34740378fbe 0xe4c27b40a186b6 0xe4c05043c58a0e) (w 0x1e3401b84cd1446 0x28841ab868e806f 0x10361cf84668143 0xd5428845ff823e))) (q (q (w 0x288c27f87df041e 0x12427f468f8936 0x12f23efc39f08ce 0x7fa512c4c506e6) (w 0x2552513c20f009a 0x28a624d8a23075a 0x28ae23380b50835 0xd64238839311ea)) (q (w 0x1b2422389c2945b 0x223432b49c3917e 0x1b242af846b08e6 0x27ec46c86b6911b) (w 0x1b243e984470c72 0x106c05a87b30d7a 0xd5c44689c3080a 0x1b2c3638a2d117e)))) (q (q (q (w 0x1b241fa87a6911b 0x1ecc3e287a79432 0x23662fc8492917f 0x1b2c45f83570f8a) (w 0x1ecc35f840911d6 0x157c4b186570d7a 0x22fe36486bf0d96 0x157c2fc837b10d9)) (q (w 0x11e42e185170d8a 0x22fc235847b11f2 0x223435f89630cae 0x1b2c363855f0f66) (w 0x21b63d989eb0d92 0x1ad2446c37b13d9 0xdc43c6486d90da 0x25b417e84cd117f))) (q (q (w 0x27ac43688eb8f66 0xe0450f486d8f66 0x1062050c68f0142 0x1f124b1c3a10012) (w 0x1b1a436c7b310da 0x210c35b47a78f4e 0x1e9c4f748438312 0x18e44578a088f4f)) (q (w 0x1b1c2af87b3088e 0x1b2c43687a70d92 0xd9442c81c68f4f 0xde24d8037144a) (w 0x1ecc4f588eb0f4d 0x21b64f486b68f4f 0x211e32b88471391 0x195c35b816d10d9))))))))) (q (q (q (q (q (q (q (q (w 0x211c4d1486d8c32 0x21b64ae86b710da 0x1e9e3d987a70f89 0x1acc17e844712b1) (w 0xdc360835f064e 0x1ecc35e83fb064e 0x165c35a85930d86 0x1b1c17e85950d7e)) (q (w 0xde36587a70b22 0x1a3e347845b1441 0x132422389c10b0d 0x1b243fa868f0d82) (w 0x1adc36282fd06ae 0x1b0c2ca86bf0f66 0x1e9c2c886c70b26 0x1ad418f80370d96))) (q (q (w 0x1a3e36587a70b2e 0xdc362886d0d91 0x17c41940378d1e 0x19cc31c8619018e) (w 0xdc0be81890316 0xf0435e868f02b6 0xd5426689ec806f 0x11dc23a835a8d1f)) (q (w 0x13fc1dc896e88eb 0x9c0e346b589ee 0xd6a3d3c4bd0976 0xfe429c48338726) (w 0x141c27b486d8a0e 0x256626a835a91d7 0x13fc285804903f9 0x134425d495d89ee)))) (q (q (q (w 0x12ec1b889b692db 0x112c221835a92df 0x112e50a86168887 0xbd24d1c5070a71) (w 0x28ac23049c181ea 0x272608684649387 0x1af42ba8a2d1339 0x1b1c01b86bf0816)) (q (w 0x27a61048270933b 0x27be1ab83591431 0x170c29085171045 0x15cc4c648238b36) (w 0x1af42ba882293f7 0x208e4ce86c7006e 0x1f144d1c5f91345 0x15d420589ef0b36))) (q (q (w 0x267436380370d7a 0x1af42ba89eb1046 0x1f16363899d0b36 0x1a3a411c4150ab5) (w 0xecc1ad499d86ee 0x158c13e855893d7 0x1f1422282fc9413 0xe043e14037806e)) (q (w 0x270a3e1c43708a6 0x1f164d286b506b2 0x28563cc84211385 0x10da50fc50706b5) (w 0xdc44ca4a2b8812 0x10843cc4a2f87a6 0x28ce1c689c29463 0x7f251ac38f06b5))))) (q (q (q (q (w 0x1ac1ed4a37841e 0x10bc21287989473 0x1f161cc87c4884b 0x1f0a51dc47508cd) (w 0x1141eb4a3d8812 0x29061ce84ff147f 0xf4a518c4291461 0xe3c4754a4386c2)) (q (w 0x29162cd8a3c91d7 0xd6a523c55f1009 0xeb447c4a498826 0x1b0e50186c29497) (w 0x280e2ac80b308c9 0x1552526c39d07ad 0x4742344a4f8ac2 0xe3c3c24a51882a))) (q (q (w 0x294e1d785388f0b 0x22ca52ac38f07a5 0x13544f648b387ca 0x26a252bc35b07d6) (w 0x12744ef49a986aa 0x296e068850494b3 0x27b226ec3af09b9 0x13744804a5394a6)) (q (w 0x170c050877c89bb 0xf6a050c6cb0b2a 0x157c2c04a5d86ce 0x297e0e289b88b03) (w 0x130a4e4c4151391 0x130a530c1c506ce 0xdec3cd4a6383a6 0xd844b64a658976)))) (q (q (q (w 0x299e0e981c692db 0x163a534c3b506b5 0xf62535c4d305ae 0x102421c4a6d86c6) (w 0x1e7e204879e94df 0x29c635e8a130ce5 0x1aec4f780db1479 0x1b1a51ec595006e)) (q (w 0x1adc3048a3d0142 0x1d43398a7102ca 0x1afc4f083d900b6 0xdc431c86bd0f66) (w 0x101c235847306f6 0x27dc2498a190816 0xdc35d89ef01b6 0x113251ec1830d96))) (q (q (w 0x27bc06d83d906e2 0x266a539c0370d76 0x1b1c53986bd0aea 0xf641ae837105fa) (w 0xdc35d89ef01b6 0x15d40638a6e9337 0x29d650986bc94e7 0x1af4414c0c71051)) (q (w 0x16c53a4a778ce6 0x60433986391336 0x36c249815b02ee 0x266e01b86bb13de) (w 0x1f5a53ac55f115d 0x14fc125896b027a 0xb2453a86c70142 0x11ac538832f0d66)))))) (q (q (q (q (q (w 0x1b241bd86cb0d7e 0x102c3d984070c72 0xf6402d847313c2 0x266c23d8a1906e2) (w 0xdc35d89ef01b6 0x5bc0b189728143 0x186420386390142 0x2864cd847b147a)) (q (w 0x1af420485750f85 0xdc35d89ef01b6 0x1b2c35f846d0b22 0xf4a3e1c0a10cae) (w 0x25ae50c8371140e 0x1aec4f780db08e2 0x1af42ba8591006e 0x25824b9c6cb0f86))) (q (q (w 0x16442a1840b145a 0x258635e85750d96 0x28b422688631085 0x15d42a189ef06aa) (w 0x124c4b0896b0d7a 0x1aec4f780db12e6 0x1af42ba8591006e 0x27b2421c6cb0f86)) (q (w 0x28641bd8371124a 0x9c24b0c9ef01b6 0x143404781d302fa 0x14e429f84bd14ee) (w 0x56c22484cb0c72 0xf5c02d84710926 0x11c4519496b871a 0x27bc421896112e7)))) (q (q (q (w 0x1f0c2a180370d76 0x5f442386b68f87 0x18e41ec805b14e2 0x111c1b8815b0d92) (w 0x36c23e8493088a 0x28401b86bb13de 0x1f0c36382fd06aa 0xf4c1cc86c28143)) (q (w 0x11141b889610f66 0xdc35d89ef01b6 0x1b1c17e83550d96 0x270a01bc0a10f86) (w 0x1b0e20580a188e2 0x163a3d9c37113c1 0x263435e47c38856 0x1b041ea86c70b62))) (q (q (w 0x1b1435d84cb09aa 0xdc2e286c90b8e 0xee41a3849287ab 0x1adc2e286c90816) (w 0xf5429c853f0b92 0x1b2c2e386c50d7e 0x10fc2fc43d5806e 0xf542e286c90d83)) (q (w 0xdc36585c70d8a 0x210e13a88c487ab 0x211e1ad83b90a71 0x28ba1e3c3c7006d) (w 0xeb44b0c3b913ae 0x1afc20583c70926 0x1b141f785c50d92 0x1b2c1ea80370b8e))))) (q (q (q (q (w 0xd6c210893a878f 0x19cc02f882887ab 0x236430c815b02fa 0x11c449886bd0c72) (w 0x1adc2058449087e 0x17142e486c50d92 0xdc35d86cb0b8e 0x12844b54619878e)) (q (w 0x102c17e8a2d11d2 0x1b2c2e386c5088a 0xf1e30c83c7006e 0xf1c35dc3e30815) (w 0xde01b89e70c32 0x12b21e3c42b0acd 0xec402c4567892a 0x1afe24d879a8c33))) (q (q (w 0x1b1601180b1032d 0x1b2636e851d0da5 0x11a2365c1e5045d 0x1f6a3cdc399082a) (w 0x1b8a414c5170a32 0x126c27f496b859e 0x266e1ec86d2931b 0xcea296c5130a59)) (q (w 0x165c36649e784b6 0x3762c980dc93df 0xcea503c067045d 0xc3c19c4a1984a6) (w 0x93c2ea430f8596 0x4042ec424d849a 0x11e41ad424f81fa 0x15cc5054a3388f6)))) (q (q (q (w 0x145c414899a9417 0x111c273863a9337 0x16f42d982610d9e 0x1b8c2af85250d66) (w 0x145c36f86e5088a 0x147436e878d0dc2 0xdec1b885210db6 0xdec28b86df0a7e)) (q (w 0x8ec26144e786ee 0x7c11e8a66947b 0x31c0b38148847b 0x98433a861b0d9e) (w 0x148c35987db00ee 0x8f427884bf0db6 0xf4c2e0853f0a72 0x1b823edc05b0da6))) (q (q (w 0x19d43c68a6794e6 0x1b7c28a88290db6 0x17041cc86d70fb6 0x1b6a3edc6d307a6) (w 0x144c28d86df133a 0x1b543ce87db0dba 0x139c36984470c76 0xd5c1bd837106ee)) (q (w 0x10ac2108a0289cf 0x1f6e1ac89e10852 0x1acc1ec82470989 0x1b6c28e86d30a3e) (w 0x20a625086dd0a36 0xd6c1d7823f0a79 0x20434988290fb6 0x139c1e983d9008e))))))) (q (q (q (q (q (q (w 0x144c36f851f0d66 0x1f6e36e851d0da6 0x148c27c82370d65 0x14f426586db093e) (w 0x20a63ed89a10a72 0x280e2dc85b30b49 0x19640bb8a730ce9 0x18ec36a8a0308da)) (q (w 0x10a42af84070926 0x1404283835b0dca 0x1b843ed84e70b82 0x16f42d985809407) (w 0x14e426386e10b03 0x1b9441486e31406 0x280e29086d29053 0x14fa2c0c4c70b01))) (q (q (w 0x29c62658a3d947a 0x1b8c37285811479 0x149436d86b314e2 0x1b5c49286d30a42) (w 0x16063ed86e11052 0x20a621584210aa9 0x155411f84f10a79 0xe3c1ad842b0842)) (q (w 0x160427383d307b2 0x1acc29086d30fb6 0x1aca51ec6db0a46 0x206436982350a4a) (w 0xd6c28388eb0a7a 0x28f424d84c51052 0x16063ed84e70b02 0x28f628b8a550da5)))) (q (q (q (w 0x1b3c36681670f61 0x1b5c2e083230652 0x1dc30d805b1462 0x145c36985190d66) (w 0xd6c1ec899b0cea 0x1b7c28b86d3147a 0x160627387db0b02 0x1b7a3edc3310ce9)) (q (w 0x266e2c0851707ea 0xcc449b8a670ce9 0x1acc29086db0b82 0x101c36a863b0a4a) (w 0xcc45068674947b 0x1b5431d861b01e6 0x23ec203840108ca 0x1acc28b86df0b02))) (q (q (w 0x266c1ad84210a4a 0x10ac51e4a0d89ce 0x1b5c273835b0842 0x27924cdc99b141a) (w 0xfbc2c04a0d84a2 0x1aca51ec99b0da6 0x28f436f85190662 0x299e24d8828947b)) (q (w 0x1b7c04085190d65 0x10c05a83e50d26 0x1e64233879d06b6 0x23ec2738a310732) (w 0x29c64cd86d30b02 0x266c36980db0b01 0xca428286cc94eb 0x14640b180c70d66))))) (q (q (q (q (w 0x1b7c30d86d50c76 0x29d41f783f10882 0x28f433a8a710dae 0x266e2c0899b0da6) (w 0x28f628983ef0dbd 0x1b7428e86d30b02 0x1ec1ed45819336 0xd6c21088349337)) (q (w 0xf5c47d84e707ca 0x126c4a54a7180f6 0x7e451887990836 0x145428986db0dba) (w 0xf5c47d8a710dbe 0x1b824a5c07b0012 0x16f424d8a719456 0x160436a835d0b82))) (q (q (w 0x1b6c36e81f909fe 0x1b5c36f85150a26 0x1ec1eb83ef1296 0x29d64148a709297) (w 0x27b253bc9e50dc9 0x16f453a4a798966 0x29e42c0835d0b82 0x1b7c273835b0b02)) (q (w 0x1b7428d86db0a26 0xe441ce86d70daa 0x16044a583cd0736 0x252e51586d68723) (w 0x141c370835b1462 0x16f452084fd0936 0xe741ae84e70b82 0x160436d86d50dba)))) (q (q (q (w 0x147c29185190dbe 0xe7451f83910d66 0xe44359851f0dba 0x16f45338a7094eb) (w 0x1b6c2c0835d0b82 0xf941ad8a310dae 0x1b7436f86d514ea 0x1acc28f85230a32)) (q (w 0x16021c8c4e70722 0x1b542e085bd0f3e 0x13f411b853c8f3f 0x1b7c35983e50a0e) (w 0xe3c36d85150a46 0x141c259853894e3 0xf5a53ac8eb07ca 0x29ee27e8a79848a))) (q (q (w 0xd644a5c9c31295 0x126c37086d5071e 0x13fa53ec3b906ba 0x16f453d8a7d14f2) (w 0x1464359838f0b82 0x16045388a750dbe 0x288c4a586e094eb 0x1b5453a88fb076a)) (q (w 0x16f41ac838f14e2 0x252e2c0835d0b82 0xd6c518879f0dad 0x1e7e37084e71296) (w 0x101c36a89990c75 0x16041ae85c10b7a 0x1b3413989889333 0xca42ac86750d9e)))))) (q (q (q (q (q (w 0x10ac2dc83310646 0x1b94273835b0842 0x299c36d85230d66 0xd6c51886d70f3e) (w 0x24b23cfc4e71296 0x2841ad492d8a86 0x252e4cc86748143 0x10a42108465022a)) (q (w 0xd9c34984e706b6 0xe442c0851b0db6 0x1182538c79f0dba 0xe3423880a1082a) (w 0x1a4c2738a7106b2 0x1b7428d86db06ce 0x2861c885810f3e 0x29c623380b508c1))) (q (q (w 0x16c30d80f713fd 0x11ec1eb87870cb2 0xd6c1d688fd0cea 0x139c2e0842911f6) (w 0x1e7c36e851f0d66 0x1b924ffc0a10dae 0x14f4125833b0626 0x14043b786e494eb)) (q (w 0x604367865914ea 0x113446c815b0312 0x139c2dc85b306b2 0x1e7c36e85130dbe) (w 0x139e4ff80a10dae 0xe441d288fd1295 0x1b7428f86b30142 0x1b72050c4e70f3e)))) (q (q (q (w 0x284a1c8c79f147a 0x11241eb863b00b6 0xebc47e867502ce 0x98c367861b13da) (w 0x132c4eb853f04c2 0x1b6c36a83910142 0x144c28d86b30dbe 0x17043cf86dd0a3e)) (q (w 0x10fc4d1840a8143 0x1b74273c4cb0723 0x1b7c29086db0a3a 0x1dbe05086d30a2e) (w 0x14ea3cfc1bb0979 0x13dc27e84b3046e 0x186c0b38a769297 0x1b7c2d9824b04c6))) (q (q (w 0x1b3c19886750a2e 0x1acc19486cd0646 0x27fe05086d30a4a 0x27fc29e83ab1331) (w 0x149435983310cea 0x28436985170dbe 0x1b7c29286b31296 0x1b7429086db0a2e)) (q (w 0x160405086d30a3a 0x1b340b28a108b03 0xc8c19486750d9e 0x101c372863b0662) (w 0x1dbc37185810a0e 0x149436e86df0d66 0x284369851d0a2e 0x160604183d88143))))) (q (q (q (q (w 0x11323b7c42113e5 0xfc4249494b8fea 0x27ce4fb84069333 0x26c0f1837f002d) (w 0x7360ec81cc802f 0x27fe038806b0d25 0x25d6511849b12e9 0x25bc51ec37b06b5)) (q (w 0x208a53ac49b14ce 0x155a53bc6930f7e 0x29ba53cc27d0ac6 0x85c02c4a6f8aea) (w 0x51a53dc133026a 0xd6a53ec0f70906 0x16d419c4a7f86c2 0x2a0e0f384ea9503))) (q (q (w 0x223426e4a858a02 0x2a261f583d2950f 0x13ba545c8a10989 0xb0c4394a8d83ce) (w 0x2a3e0f3888a90e7 0xc142da82c30671 0x2a4e16182ae9523 0x27aa057c0af0335)) (q (w 0x27ae23484670846 0x156c2aa8297050d 0x2a5e2df8a92952b 0xaca54cc25b13c9) (w 0x16d44ec4a9b835e 0x225e2df8896953b 0x12ec26281d9038d 0x1d241f98624953f)))) (q (q (q (w 0x2a42550c25304a2 0x5b44914a9182d6 0x2a8e0b787889247 0x13da552c38109dd) (w 0x130a51bc4ff146e 0xc9406b4aa786f6 0x2aae3ff833c9553 0xf6c1eb836f13d5)) (q (w 0x2abe1cc84fe955b 0x14aa558c2550c39 0x94c4ec4ab3898e 0x2ade0db84ae956b) (w 0x2ae600f80210989 0x13f255dc253045d 0xf4451b46cb8d96 0x106c2118466957b))) (q (q (w 0x2b0602d8124957f 0x106a218c2750861 0xd8c467441b8846 0x27b41b983d8919f) (w 0x32454b49ed87d6 0x2b0e26584bc952f 0x12f43d381d50f85 0x18944398914958b)) (q (w 0x5f40bd817901ae 0x11fc3ee887382b6 0x2a760b78a9c958f 0x36c564c47b0925) (w 0x27f2565c441080e 0x1d3c565866302da 0x1a6c2da8a9d0c8a 0x101a4fecac708fe)))))))) (q (q (q (q (q (q (q (w 0xfc403a849313b6 0x2454064889693b7 0x1f744fe862513b6 0x225e563847f0d36) (w 0x2641ec81e306e9 0x246c03a89db0a7e 0x9441298aa10c4a 0x1a6c3ee88970496)) (q (w 0x8c20f1cac708fe 0x32444a489780b6 0x276e1928704912b 0x78e23f87dd03c6) (w 0x2ad24fec3250fb9 0x198c565891502de 0x95434d85b51246 0x27f406b832b1216))) (q (q (w 0xfbc1f8891b0c4a 0x27f634d847f0fba 0x2a863ee82c313b5 0x11243a682c513b5) (w 0x276e3ee8aa10c8a 0xd84550ca4b0925 0x1d1a563c3d707b2 0xc9451180d7151e)) (q (w 0x242c3a684310e96 0x16c4ed832b0892 0x20bc1e880750c4a 0x78c0db890d158e) (w 0xee43a787dd0d36 0x27f4249842906b6 0x13f43a349db88fe 0x35c445812503ca)))) (q (q (q (w 0x16c19583251216 0x1a6c03a862504aa 0x11344eb891b0fba 0xd6c1e883b913b6) (w 0x6dc4868ac7105e 0x10a423f869b03c6 0x2a9a092c9fd0926 0x6bc092890b86c2)) (q (w 0x1a6c0f181b7121a 0x49623f87dd10e6 0x1b5a0f1c2510675 0x11fc3ee8125065e) (w 0x16fc2da8866824b 0x21ce4308a1e90cf 0x1aec249490d8a7a 0xdb61b9836c9237))) (q (q (w 0x1f724edc2c50931 0x244e09289130662 0x1e3a4fec2c310d5 0x135429c478f8b6a) (w 0x1f3c51e858e943f 0x76c29f8510947b 0xdec2c782e3034e 0x13fc221835b0eee)) (q (w 0xbe453c831f09f2 0x155c2aa80b7147a 0xebc27f42e39052 0x22c43b34a3d89f2) (w 0x1e42547c6f70e1a 0x1e4628b85cf07c2 0x185431189290c21 0x2a6439947918f22))))) (q (q (q (q (w 0x1e462e787910c42 0x1bac30e892f0ced 0x2b1e2e38970954f 0x1c0438987fb0a2e) (w 0x56c5478aa70f22 0x119c04a849301e6 0x131435683750fe6 0x262c55c81c30662)) (q (w 0x6a4139819903fa 0x2dc17c82870356 0x29041b58a9e8f23 0x3c2547c00303f2) (w 0xa543e787910302 0x48411b801b004a 0x70c26286ad08ce 0x6ac0fe83310332))) (q (q (w 0xc8c05b82f9050e 0x141c26d8a8f03fa 0xee41da83af077a 0xa1c0d581a906aa) (w 0x131c05b8a3d05f2 0x13dc1c989de846f 0xbe43e7858f046e 0x155405b82e3147a)) (q (w 0x185211bc8290aae 0x1882171c06100ce 0x136e171867d00ba 0x28623c8c0670291) (w 0x10e2553c5c70626 0x200a566c0d10afa 0x3d432f48038726 0x19a2567c6eb0cfa)))) (q (q (q (w 0x2b4637b868701ea 0x1cd2569c50909f1 0x1d9a56ac6d70afa 0xd644ef4ad78b9e) (w 0x1ad427b84670a22 0x19e256cc04d0092 0x1a5a56dc70100ce 0x2b76006800b000e)) (q (w 0x17da2a5c4090a95 0x2b7e00680070016 0x1f922f1c5e30359 0x2b86003800b001a) (w 0xa622d2c46d0b49 0x143a571c5570f2e 0x2b9629d853f076a 0xdaa573c3670051))) (q (q (w 0x126c2624ae9944a 0x1c241af870295d7 0x2bbe24d84bc95db 0x14fa578c4230831) (w 0xf3c1d14af38bf2 0x235c3974af588d2 0xe1c1c181ce91af 0xd541ab847c839f)) (q (w 0x13aa1c3c7f50707 0x132425644eb892a 0xfdc1fe835a95ef 0x2be61078ade87fb) (w 0x119a57dc1ef15a5 0x14ba57ec39f021e 0x239c3404aff8a32 0x2162580c68d0b2a)))))) (q (q (q (q (q (w 0x136425e84bb06de 0x2c0e3cb835a89b3 0x482582c4cb0a75 0x168c4124b078096) (w 0x2c2618f8678904b 0x163a585c1e71549 0xffc1ad42df85be 0x2c3e2658682961b)) (q (w 0x26ca588c11108c9 0xdec26f49b389e2 0x22fa589c58d03c2 0x2451b48bf86f6) (w 0x2b7c0de81bb050e 0x15542ad856312f2 0x2b642fb4b158936 0x17da2a8c0b70aa2))) (q (q (w 0x49421b4a8f951e 0x19cc2be8a8f082a 0x2b7c0de81bb0cea 0x10142a885570ac6) (w 0x19fc24d8a3d162a 0xe3c511850b076a 0x155a092ca6706b6 0x12f22a8c5550aa2)) (q (w 0x23ac2a88589024a 0xd7424d8a6706b6 0x2922092c36106ce 0x7d451185f7071e) (w 0xd841b38125041e 0xd6c20985f6824b 0x49427f8a3d073a 0x4961b083670936)))) (q (q (q (w 0x2b7c2a8c4d30979 0xe3c511850b162a 0x15842b1835b147a 0xd9c24d81250aaa) (w 0x1694329412586c2 0x2d434081390b2a 0x29042fb450b882a 0x15a414e850a8b4b)) (q (w 0x105405589df0aba 0xed434689c70b4a 0x172c28083b9077a 0x23ac1c786871446) (w 0x142e345849b06b2 0x86c10c81390ca5 0x165428085111232 0x20a41ad45a58d1a))) (q (q (w 0xd9c1b081250a16 0x6ec57441258936 0x49424d8adf03fa 0xdcc1b5450b809a) (w 0x142c0d381ef0f4e 0x126c002827f0506 0xcb40fe450b824a 0x271a524c1a71233)) (q (w 0x1ab61d083590d5a 0x2a3e24d8125009a 0x2b7c0f789530ce5 0x1a3441f85c51492) (w 0x103c2aa8565050e 0x1ac4547839306b6 0x142c2fb83650fe6 0x1a2c092867d0936))))) (q (q (q (q (w 0x24841ad450b809a 0xd94356849b0726 0x126c28587bf05fe 0x106217fc04d024a) (w 0xe4c285c36b000a 0x10542fb46ad86b6 0x1ab41aa836512aa 0x13417f855b0f2e)) (q (w 0xbfe092849b09e6 0x20fe20a839f0bed 0xd944e3896392c6 0xbfc51e812506ae) (w 0x141b54a498936 0x69c56984de951f 0x2a3c2fb81bf136e 0xe7c20785550aca))) (q (q (w 0x29241ad84f9024a 0x2a3e24d82ff147a 0x2a3c1d0800306d5 0x126c17f8a3d1492) (w 0x142c4e342ff824a 0x29260928a670936 0x103c2aa8565037d 0x269c30a4a8f86b2)) (q (w 0x137c2e581dd012a 0xef41da86871016 0x6c547835b078a 0x26dc1b584c71572) (w 0x140434581250cfa 0xbfc27f8a23041e 0x6e1b88a490936 0x28f451184d315f1)))) (q (q (q (w 0xdc41ad86ad136e 0x158c2b081250936 0x25e40fe42ff8036 0x134c25e80270376) (w 0xdae00d849b15be 0x1e9c01382830bed 0x69c0f78589097a 0x15841ad8a3d06d6)) (q (w 0x126c2ad801b0ac6 0x257a17fc2ff06e2 0x9ec33b86750b2e 0x171c24d855714f2) (w 0x1ab21b5c4cb0d0e 0xa1c1968a3714ce 0x126c2aa8557016e 0xef41408236877b))) (q (q (w 0xd944db885106d6 0x2dc33f87f30bee 0x1a3417f85550aae 0xbfe00d81250936) (w 0x13fc1cf89b30aa9 0x126c17f81f509f2 0xd942b088ec86cb 0x26bc56f81f5147a)) (q (w 0x126c00d82ff04f6 0x25e451e88ec86cb 0x126c2b08563050e 0x6c17f80090006) (w 0x126c1b2823706ca 0x28f44b143658036 0xbfc001812509fe 0x126c1b287970ab6))))))) (q (q (q (q (q (q (w 0x25d41aa89d486d7 0xbfc1b5804d024a 0x126c00d83650aae 0x134c25e81d310e6) (w 0x1340fa8a2315be 0x155c3cb856306d6 0x126c00d82ff06ca 0x141c266835a8037)) (q (w 0x137c1aa8974824b 0x1e5c2b182ff824a 0x2a7c56f827b0aae 0x1340fc81f51446) (w 0x126c26281d90006 0x17da0fac01b0f1a 0x155c0fe80b70386 0xd962b18a790aaa))) (q (q (w 0x9f42fb81c303f9 0xdae2aa8557016e 0xd941b5856505fd 0x76410784f315be) (w 0x6c3c6849b098a 0xc9c0fe42ff83ea 0x1e2c33c43bd8382 0x1e3426381fd063e)) (q (w 0x1a2c34685c50aba 0xdac1de88090cea 0x13140fa81ab06ca 0x4d2356c49b0036) (w 0x3e423586530302 0x18d42cb845908a6 0x2d434087dd115e 0x70c0fb85f7107e)))) (q (q (q (w 0x19d440486ad043e 0x1a3420285c5077a 0x159414e829f138e 0xd941b5868b0aba) (w 0x6c24d84c50356 0xbfc511838103ea 0xa7635585f683ef 0x16242b4429f816e)) (q (w 0x7d414f85570f2e 0x7640fb8adf03e6 0x6c3c6849b098a 0x141418a9e853f) (w 0x156a14ec4c5053a 0x7bc0f9829d053e 0x7640fa81f715be 0x6c3c6849b098a))) (q (q (w 0x704194828683df 0x136c3f641f58356 0x22e41ce80950c2a 0x6c26281af053a) (w 0x146424d81ef09fe 0x95429541f78ce6 0x2ae404a8615053f 0x14640fb8281153e)) (q (w 0x15a42ab81f50ce6 0x137c1ab837906fe 0x1e3426281d9098e 0x1a1c2e385010036) (w 0x86c10a81ab0d1a 0x7bc27c8a3d0a22 0x158411b40958936 0x6c3c684d106b6))))) (q (q (q (q (w 0x7de24d81ef147a 0x19dc14e804b0b49 0x109c34081f70502 0x1e5c2aa81f5081e) (w 0x13441ad85610be6 0x14442e381ab012a 0x6c262878d0d0e 0x7bc27f8a3d09f2)) (q (w 0x49204ac68d0936 0x1e3404a81f594ce 0x126c0f784f90036 0x2b7c13f8796812b) (w 0x13140ec8ad3024a 0x7bc27c801b0f1a 0x1afa0fbc0950936 0xd6a10dc3570ac2))) (q (q (w 0x155410d89c709a2 0x28f400d878d016e 0x7dc04a849b03de 0x15a40d58510812b) (w 0x155c3cb835b09a2 0x13e451e81f7012a 0x126c00d878d03de 0x25619681ca8037)) (q (w 0xf5a0f7c04b0251 0x1dc1eb41f78732 0x165c346421b87e2 0xde426f42818cee) (w 0xbfe06d83d6853b 0x2c3a1b2c355080d 0xdae33a88090af6 0xdfe1f7840109b5)))) (q (q (q (w 0x1a0c2d2c01b0d11 0x1aae2b6856b0ce7 0x2b942c7842b10e5 0x1afe1aa89ec8d5b) (w 0x267a3c5c4d715c9 0x179c2fe483f82ba 0xc9c19786768bcf 0x214652589608bfb)) (q (w 0x1b4c439c3b107ad 0x16c03389270126 0xdd41ec49618d66 0x249c4b086d304d2) (w 0x1acc1a3805b00ce 0x9a619286750646 0x19d407a815d028d 0x18ec18f86cd064a))) (q (q (w 0x1962134c44904d2 0x102c1a382691592 0x258624386d484d3 0x186c06381631285) (w 0x112420589310c76 0xc9433a89610646 0x258413486d511f6 0x1f4a134c3250cea)) (q (w 0x11ec203494388e6 0x267e2e2897092c7 0x1edc05086e30dca 0x26ce07a886e934f) (w 0x9a418f89a70d99 0x9a6192867512c2 0xc344d3c0f505e5 0x19c36949c78b2e)))))) (w 0x27b628f85c293ab 0x1b523ddc51f0f75 0xa49890a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1315899153751414424690787493712843790826881058),(11,70427603630808318149271692),(13,1094503917570736158),(23,900811744359817350),(27,11677712430),(74,1035928530884812934),(80,12214722614),(87,98416425255046),(107,12885680192),(109,14228791503),(110,4722929494952654897212),(145,981886983952629915),(146,8892398125847945208020),(161,28412671490639663965847569),(170,132505044336838),(171,684627416971264024),(200,10994736881380184383498),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(214,194621209395299),(220,10847144907794660253702),(223,71637378225854510466957447),(227,819750800968704134),(228,1035927981531660455),(229,1035923583082487942),(230,1049465169229701254),(231,2028466291749516073564784185065478),(235,9187564044875917402320),(241,4722659249833927507985),(245,10994736874783114616842),(246,11289920815357093109778),(247,8043694749126906568850),(250,8966203117640938758375),(251,1058466322915647630),(254,837765199746654346),(255,1053937981860438154),(256,1053944578930204810),(269,113813010899089),(283,9187577560622870315190),(286,100067437764751),(294,117269494144196338226946082),(295,122407096840658888262115334),(308,106115087343670),(315,282280554095039643588122443794),(316,14610325769466728251436),(320,102265185591326),(323,837769598330101906),(324,1089973376620331187),(325,1089973376486105234),(332,136355885252793),(334,1117024664621293736),(335,38689795687284131567624209),(342,4353949547791953354790),(347,9187582057624823603383),(367,1121530463204679849),(369,711647911263723535),(376,4501523500931586908202),(382,133604085973038),(383,116562125734030),(391,4722929499347882516512),(425,136355885252797),(434,1646745),(437,8892380082307343507486),(438,128108541304966),(442,109412682498185),(446,92368641532038),(447,1085482419764977679),(449,121510666248348),(451,119860257620124),(452,12175328513094859710474),(453,12175328519691929477130),(456,136905372819688),(478,8523220015355098620042),(482,1085496717980950733),(483,16443654324),(487,120410617782426),(490,8634067138824441004232),(499,116562259992721),(510,14228791441),(515,1671321),(517,2040012),(518,1058466873409224843),(525,133055739748498),(530,1103511116020621519),(536,309521584070567438007828676663),(545,16711778457),(549,66499000698512643587309599),(554,37783433291899545095233565),(570,121510733349021),(588,562985691509096496),(590,15705358563),(591,16242229475),(592,16242262243),(593,544971292731129894),(600,35667370426252419142180911),(620,1085494518957547689),(621,927828394320977935),(622,74962293200719307437859016),(626,3357699264821437128733),(627,136905372819687),(628,4722911481653858386011),(629,8375371309099063795754),(630,8744306190573187448874),(642,409860003831472150),(645,8043735295270669844679),(662,4722929494952654798896),(674,37783322706010695080042525),(677,36876591452328370083913778),(680,1121523315976249510),(691,8375353294700285845542),(704,936862535235526815),(709,5756068777307792465944),(722,1058472916629209118),(726,11326598117525976858630),(744,14351864145614343323654),(745,1035941727305842822),(746,14315123789751604543522),(747,2312442300355490579888528234397714),(748,14942159955973048975366),(749,15089733908562725388294),(751,14499591230488700059682),(752,14647165183078376472610),(753,213862662881379),(754,98967590600790),(755,2711851),(758,80273610948675),(759,3186995),(760,98967590600828),(761,133605831188693),(763,711649014735487006),(764,16174973137),(766,12281397278),(767,1058466873409495179),(768,1035908187906162790),(769,1080944184179867760),(772,1085495067505336465),(773,702641815480746012),(774,1116972981198831736),(775,1053922586415644778),(779,391843406298734618),(780,914325292021031050),(795,16644677784),(810,414381198463688735),(824,508942495175229478),(825,1058432781501906974),(839,1085496168560591049),(841,819735405792378934),(843,837749804301860922),(845,14631419999),(846,4243174525901812195354),(847,927821796849270862),(849,136351925067834),(850,981864992377716826),(851,391845605254864921),(852,47833453879327),(853,1058432781971808286),(854,75264524669134861514440876),(856,136350046019614),(858,1080993118353596618),(861,16711819471),(863,1085496166949920910),(864,16712081617),(865,1121529362820792522),(866,116009685147786),(868,1053955574717079606),(869,71335294236765365886902286),(951,14631461015),(952,864786795631353905),(953,126457662546031),(954,1035906536960811024),(955,14228791499),(956,113813011112078),(957,4464621033075656900678),(958,131956831797359),(959,4058499894839557218321),(960,4722659247634904252433),(961,66196326350660617758793871),(962,1058459725644046478),(963,932357836364963985),(964,4169392038360845123601),(965,9187564044872226013353),(966,1094503917638443206),(967,4464539943539661078553),(968,3468343696068628963350),(969,4722897968105123438651),(970,4722915986902954598494),(971,133605831123122),(972,1058466873409683663),(973,8966176086145690189971),(974,116562125701262),(975,1044962122311000233),(976,4058747597217511890986),(977,4722875425365424463904),(978,8855139778499468304443),(979,8560329705972183711912),(980,1099011915446534354),(981,128657491705979),(982,16644882551),(983,131956831281259),(984,3468397745861227175950),(985,8634058125577939419337),(986,136351656632407),(987,16644489335),(988,136354878374007),(989,481917598943272974),(990,460566288716981280709896552462),(991,1094477525801844870),(992,113812742217870),(993,136904768659640),(994,8929305124793776562383),(995,36574359983911165934223398),(996,544997684231790648),(997,563016481458937912),(998,3468235601431167705102),(999,837771247731761298),(1000,4722929468561154310176),(1001,120960977207450),(1002,1044962122311065775),(1003,12952387614),(1004,80273610948694),(1005,100067302621214),(1006,14631026783),(1007,1058470172011749515),(1008,119859250683962),(1009,80273610948732),(1010,864771402066083904),(1011,116562259992780),(1012,121510733422799),(1013,990912328437964954),(1014,4169459582458442948622),(1015,954878032853188672),(1016,10604216415),(1017,13825720415),(1018,14765596832),(1019,128656685744223),(1020,16644014199),(1021,105565331054656),(1022,100066162303006),(1023,1116998272918667321),(1024,100063880601687),(1025,129207314784410),(1026,4722929496602459209788),(1027,12215066743),(1028,1116992773750186014),(1029,1080977170870689822),(1030,990912328437547147),(1031,105563787100218),(1032,7084265876919165763648),(1033,1117025761380720704),(1034,1116998272918937664),(1035,133053792837696),(1036,1094504467595583658),(1037,86870076629022),(1038,136352327803005),(1039,114907287519310),(1040,1121524407836917846),(1041,1094498968963268755),(1042,3468402267056396263453),(1043,131951596937240),(1044,16309305557),(1045,95668115595310),(1046,62871780463815627174445190),(1047,7822356349788219818144),(1048,954876934214959264),(1049,1058466323184050376),(1050,990912328639307915),(1051,1080992564033478686),(1052,1044962120432017583),(1053,1035941174596984862),(1054,1053955573106466846),(1055,3468235600881277681689),(1056,85766269542459),(1057,35667554695511681882382361),(1058,8929061886975671803965),(1059,8892375600151817486536),(1060,1053928081825734717),(1061,927847083804196911),(1062,927847088032440384),(1063,136350046027871),(1064,75264524597064074880721096),(1065,4353854987594685997081),(1066,8929278060856559296542),(1067,1085495067505434797),(1068,132505111175335),(1069,131957099716711),(1070,16241320039),(1071,8486340030308973068315),(1072,16174882992),(1073,131957100232815),(1074,129206173802669),(1075,563016481593090104),(1076,1040445877024571527),(1077,562985691307573277),(1078,1085496718383489169),(1079,4612167936026263920666),(1080,1116994424628682904),(1081,936862535705018509),(1082,33249260316405307319509009),(1083,4501523500931586908186),(1084,4722915988552020639799),(1085,7084382987553988771984),(1086,8486484158686758821927),(1087,38690238463185095320100893),(1088,4353949547791886106646),(1089,113259362115600),(1090,8596759265629327753272),(1091,1116979576859156510),(1092,9150639008432972570679),(1093,3505174133821935853582),(1094,1085496167017054409),(1095,936862532081139847),(1096,9039481125597648617532),(1097,37783433413511580656222258),(1098,4464643538426188316697),(1099,644075223075119142),(1100,770182610516664346),(1101,614076294640081469416294285344),(1102,4612113896130075885600),(1103,37782437037097581587726361),(1104,752166012715458582),(1105,797207507151290400),(1106,1116976274834137143),(1107,36876480744837932821069866),(1108,9150422825756194070571),(1109,3357699252176986284057),(1110,4353895502947090292758),(1111,4722911483303528161305),(1112,562985691509047322),(1113,132505379938511),(1114,4058747597217444741134),(1115,1058466322848465038),(1116,129207784038539),(1117,4722911454162376327200),(1118,4722659249284775673885),(1119,133606435250377),(1120,7084261359569871495198),(1121,4058747597217511890958),(1122,4353683833214512390169),(1123,4464643520833666670617),(1124,4353949547791953354774),(1125,990912328639144083),(1126,1094495670428672202),(1127,1085481323139809415),(1128,1085497268072218825),(1129,114363102093451),(1130,851250702679670816),(1131,1089984367642452046),(1132,132505916833952),(1133,1058466323049865370),(1134,1049409090042642488),(1135,113261375381550),(1136,1080959577744744497),(1137,1080943079768596527),(1138,131955220676703),(1139,14832853192),(1140,8486488676587890385096),(1141,1085496717980852429),(1142,14228750535),(1143,36876591452328369479704631),(1144,9150449786876590481433),(1145,1040445877025054862),(1146,129207314825421),(1147,7084252354570109820987),(1148,14832730312),(1149,1810641),(1150,936862535503962271),(1151,4058639506978097152017),(1152,9150670557827942711496),(1153,7084382990303103352984),(1154,105563787100206),(1155,8375371309099063795786),(1156,4353895502396998934550),(1157,127007486189734),(1158,1085496717041336496),(1159,391848903789723673),(1160,120960239001757),(1161,14630510679),(1162,119856968753176),(1163,3468379729263694438414),(1164,837770147548979338),(1165,136903963304096),(1166,13826056326),(1167,4612194984015730270287),(1168,1094498968963555482),(1169,4722659249284238778385),(1170,1058466322915647686),(1171,6715398548333900587023),(1172,391830761847865369),(1173,1094498968359362743),(1174,124807925784691),(1175,355801964828901393),(1176,120960037953681),(1177,38690238458685343916367901),(1178,127007620407462),(1179,1099011915513651410),(1180,3209999198797743497241),(1181,8634067138824709456076),(1182,544971293066723360),(1183,130307833176236),(1184,1121528813870252208),(1185,120407261946010),(1186,810746350761476242),(1187,1085496168627806416),(1188,1085495067773632685),(1189,1117013668095328408),(1190,3357699267020460384281),(1191,3468253615829677219862),(1192,62871780463815627778539664),(1193,4722915986901679333423),(1194,8707921672962785788108),(1195,936862535235395729),(1196,1121528814004502732),(1197,3468343687822224572433),(1198,71032730754029767500349595),(1199,4722915982503632887863),(1200,100061933912095),(1201,14832345241),(1202,1040455772696862855),(1203,1085494518957400233),(1204,596758433233287575521941274694),(1205,9150404751430072582169),(1206,1121523315976560841),(1207,127558852821198),(1208,4722929497701635309627),(1209,1089991520575676621),(1210,8966198612941531087050),(1211,4722929497701635309659),(1212,8966176068551625236614),(1213,36875705900513246224801823),(1214,28412966760142583349092377),(1215,14765654049),(1216,4612235507613666000925),(1217,52594213716480966937100422),(1218,990912328639324365),(1219,4722897968105995878459),(1220,37783433278374451018612767),(1221,114363102478471),(1222,1094503917571096746),(1223,132505044336775),(1224,14295892128),(1225,4612235522460697346142),(1226,1035942277397692616),(1227,4353823445353052389407),(1228,120960171901073),(1229,932356186829086859),(1230,132506856513737),(1231,4612231018860868517947),(1232,136905372836075),(1233,1085496718383546573),(1234,8855495625552529318092),(1235,4501275802401721540637),(1236,1058472370229600461),(1237,72846488431803294284185632),(1238,14631461010),(1239,1121523315976364201),(1240,1121529913046130869),(1241,4612167936026263937053),(1242,8560329705973794537671),(1243,1044962122311254216),(1244,1040455772629418119),(1245,4501415414540529909791),(1246,851246854389039136),(1247,1058472370498035912),(1248,4501275802401184669725),(1249,1089992070801293514),(1250,1121529911972389045),(1251,562982392370028573),(1252,1094495670428213395),(1253,66528239034471),(1254,1058466323251216591),(1255,986403780672577675),(1256,3468402267055859392541),(1257,990912328638931103),(1258,7600878243190485016591),(1259,1121528814205984976),(1260,4722659247085215547417),(1261,4612230989720387510320),(1262,4722897968105995878491),(1263,1099011914909565140),(1264,8634058125577939419334),(1265,1085489020191482032),(1266,4722929468561154244640),(1267,4722875425365692776465),(1268,7084346957107501006992),(1269,986403230916870298),(1270,4722915986902551871535),(1271,837769594638655542),(1272,576529479901274168),(1273,10537345169),(1274,120960238985361),(1275,13758603409),(1276,1053937981860438159),(1277,4243215059397970157647),(1278,4611978782641884471321),(1279,7637771781922016583734),(1280,563016481593237607),(1281,927841586246377526),(1282,4722897970854976381022),(1283,4058639506978097152031),(1284,1121529911972421813),(1285,4722884457306845331515),(1286,38690238206452975504982033),(1287,4612230989720387518496),(1288,4612230989720387321881),(1289,3468379716619243560974),(1290,8929282598548832641226),(1291,120960976511003),(1292,4722875425365692899360),(1293,698105774689484831),(1294,8375371313497579864114),(1295,1121528814205796553),(1296,9150679564477508780242),(1297,1094504467595583690),(1298,127008761258150),(1299,1067481768171782315),(1300,73450951463264434129682638),(1301,4353949567035755913286),(1302,133056679338189),(1303,126457797533898),(1304,129207314849999),(1305,14832697501),(1306,1058462474557808840),(1307,8670987639222433071242),(1308,932356186828841099),(1309,986399382491603098),(1310,129207784546474),(1311,936862535503929483),(1312,1058470171206344843),(1313,1040445877025063113),(1314,515045622607832818453649776727),(1315,4722929499351238279228),(1316,100061934116918),(1317,14832722120),(1318,1058460275534053515),(1319,1121529913046376658),(1320,1094495119531794579),(1321,1085496168627699915),(1322,1058460275534569670),(1323,9187564044874642219212),(1324,9003105611338009493716),(1325,3357699267022003896351),(1326,1040445326933213319),(1327,1040455772629557383),(1328,1044962121035997319),(1329,1044962120431968425),(1330,1117024664487215302),(1331,133606435250389),(1332,130306356682952),(1333,1121530463137489065),(1334,936862535436583047),(1335,517965640301731862),(1336,120960977551507),(1337,4243174525351787487257),(1338,1094503917571129548),(1339,601707171482019217629267410998),(1340,1121529913046163637),(1341,544755278406032920444406988938),(1342,409845160357371918),(1343,1040448076048335047),(1344,427877702755090464),(1345,36876296268389996135145519),(1346,71633356313175553191927855),(1347,74962293200719307437867211),(1348,1085481323207401670),(1349,69823804902843752720556054),(1350,36876296263881447094837295),(1352,3505174140419878133785),(1353,4353724365611158675478),(1354,8966135548799832473746),(1355,3505273222910215340057),(1356,38690238422629056958955537),(1357,752166012648308758),(1358,3505174138220385083409),(1359,8523413684433464967302),(1360,114362834026656),(1361,4169392038360845066257),(1362,7489927593560938135594),(1363,4612194960922563051549),(1364,10671087680),(1365,614076294640081469416294187040),(1366,986402131404865678),(1367,1058470171944542378),(1368,6862837375892594237487),(1369,8596759261230744305712),(1370,38689795484593007452487705),(1371,35667370430758767548620847),(1372,127008760782983),(1373,4169459592354651783182),(1374,581900130410785320858819879050),(1375,8929210536005851103378),(1376,5276250742471822540847),(1377,1121528813870399654),(1378,75264192600716640389611694),(1379,4612217505313207337019),(1381,113810192179353),(1382,423386199232012319),(1383,7600896314770914394139),(1384,8855274911783164182555),(1385,1085496717980573866),(1386,119858982215770),(1387,131950053392449),(1389,7600923336362504347663),(1390,837768498281513018),(1392,864790096045736000),(1393,1117026313418776754),(1394,1085496168627437740),(1395,69823103782471361639809159),(1396,8523413688832652263558),(1397,1094503917571063974),(1398,1035933472713662528),(1399,1094503917638443174),(1400,121510666330258),(1401,132506722140336),(1402,8634062630277010899082),(1403,36574359983911165934452774),(1405,1085496717980590253),(1406,1058466873409249419),(1407,4722875446807511826479),(1408,995405479415865374),(1409,1094498967956816050),(1410,1121528814205984944),(1411,7490215850328657715346),(1412,102814940921886),(1413,61357486846451205206925359),(1414,1085484072456257681),(1416,990912328639144093),(1417,16108036281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1862547c17b0925 0xc8413446198082 0x27962e489e484d3 0x2512296c5c70a59) (w 0xfac50f4945801a 0x287e2e28a4687d7 0x2b3206ec5c701b9 0x11fc5374a47890e)) (q (w 0x1156241845494df 0x1ec24c0c5951301 0x12044fd47b18906 0x27ee2ba8a2a8903) (w 0xc3a455c15d1155 0x121c48b430f8b8a 0x28ae2d08a82922f 0x1a72418c3591061))) (q (q (w 0x17144f8469d88fe 0x2a0e2e78a9893e3 0x1e2a457c57d115d 0xd54474478b834e) (w 0x24ce2e2893291d3 0x16a2429c48710a5 0x11fc22c4a998b92 0x29ce2418a729593)) (q (w 0xafa509c4871425 0x121421b43bd877a 0x50e2428142959b 0x26aa361c43f0d85) (w 0x15c45454ad98b9a 0x224001808a9517 0x38400280e48113 0x3862ca84548117)))) (q (q (q (w 0x28aa072c47f13f5 0x172450644558a3e 0x28362e78ab493f7 0x25c2429c56f10a5) (w 0x173c3d14a2b8b92 0x11fe23f8a44956b 0x155a502c5751409 0x482522c7970ad2)) (q (w 0x2bca56fc003000a 0xe6410d4af984c6 0x2a661898a98961f 0x26d23bdc5150ef5) (w 0x2ab24dac78d0936 0x12dc0e64b158732 0xd7c56641cd804e 0x1ccc1af8758962f))) (q (q (w 0x2c6e02685d29633 0x2c761eb83811591 0x2c7e25e8a2509bd 0x1db2590c18b0c29) (w 0x7f2591c7590992 0x2c9627c84f7009a 0x1442564c4091591 0x1832593c4f9147a)) (q (w 0x2ca6003800b001a 0x174a574cae90989 0x1d0a595c003073a 0x287a596c73f0abe) (w 0xf842964b2f88da 0x2c006819c9663 0x340cb4b33800e 0x1d9c2af8762966b))))) (q (q (q (q (w 0x2ce61c6840a966f 0x297259dc491145d 0x11b406e4a5d8102 0x2cfe0888466967b) (w 0x273a06ec31301b9 0x10c2fb49cf873e 0x2d0e22480de9683 0x18525a0c01d1681)) (q (w 0x28043434b4584aa 0x2d2650f868a968f 0x19f25a5c5150d05 0xd7c0094b4d86be) (w 0x2d3e00d86848027 0x16442c98b518d12 0x171c2af85a696a7 0x16442a44b558a06))) (q (q (w 0xb7c16d8b3296af 0xb5c59942df8b1e 0x2b144764b5985aa 0x140c14f4ac58996) (w 0x18e432586110992 0xf642c0894700ea 0x18d42e085c50c8e 0x19044928649090e)) (q (w 0x18f214fc643090a 0x17142d5830d0656 0x190a31cc5030b76 0x11ac31c4b5b890e) (w 0x245231ccb5b0c6a 0x192431c863308e6 0x18e4222864e8c73 0xd84492899d0c96)))) (q (q (q (w 0x11bc238835b0ca2 0x279a31cc8fb122a 0xa7c32749e78626 0x18e4205837106f6) (w 0x1944238846f06b6 0x5b44f3429f922a 0xc9431f46398b6a 0x18cc24186350c72)) (q (w 0x11e430886450ca2 0x36c1f887e90c96 0x2a6214fc29f07de 0x121432149158abe) (w 0xa7e14f89e78c82 0x1c005800d02ad 0x2a6621a814882af 0x3400580070c1d))) (q (q (w 0x34003819896bb 0x2c003869e96bf 0x6dc369469f801a 0x147c3a84b618e52) (w 0x3d43314b638a46 0x2d9e26587a696cb 0xbd25b4c05d0461 0x167443b4b6b8b42)) (q (w 0x2d960818b6490ef 0x1cba5b6c2750de9 0x3143214b6f80c2 0x15ec2574b7181a2) (w 0x15dc15744af836e 0x79c36e4b7384ea 0xf402c4b758d9a 0x194a02cc13b026a)))))) (q (q (q (q (q (w 0x196a5bbc0f90206 0x31c3764b7981ee 0x1b525bdc63d0cee 0x2df65b8863b018e) (w 0x2c00680070c01 0x2e0602e8a7c96ff 0x14fa5c1c05d0f75 0x13c429c4b8587e6)) (q (w 0x12241e54b87928e 0x2e2e06882b09713 0x8b241fc0f5107d 0x59419c4b8d83ca) (w 0x19c1184b8f8586 0x148c2e14b918a4a 0x2e5602e81489727 0x1cfa477c40911dd))) (q (q (w 0x1c325cbc5770afa 0x1caa5ccc8e30ee2 0x11525cdc5250a3e 0x258c33044558a06) (w 0x191c0b28682973b 0xd7c29083c8973f 0x2e8e2d184569743 0x5525d2c1c3097d)) (q (w 0x16c3d848ed91da 0x2ea602e867e974f 0x26e25d5cb2d0b05 0xe0432a41c38386) (w 0x2eb64f286ec9373 0x21a25d7c4151195 0x144c5634bb180e2 0x2ed61cc8a709767)))) (q (q (q (w 0x13ba5dbc3991315 0xf5a50bc2f5142e 0x26ea5dcc06b0736 0x17424ddc3070b2e) (w 0x92c4f24bbb81fe 0x2efe1cc898e977b 0x15425e0c4cb0b1d 0x172419c41bb8376)) (q (w 0x178413c4551860e 0x17861fa840684f3 0x19825e1c42b0ad1 0x12cc1ec4bc581ea) (w 0x14f25e3c3ef0a7e 0x23a452b4bc98802 0x26541ab88ec9797 0x22442ab4bcd87de))) (q (q (w 0x165c40c849b0a02 0x13f2448c3070b92 0x17925e7c507071e 0x11243214bd18a12) (w 0xe643ee4bd38586 0x2f4c3ff4bd58fe6 0x188c4f9866097af 0x5940b381610c86)) (q (w 0x2f5c33f855117b3 0x2f6e37687030daa 0x2f762ad87970831 0x2f6a5efc2c50aa1) (w 0x6143e94bdb8662 0x3d43308be188e6 0xf8c4744be381e6 0x25ce1ac897297cb))))) (q (q (q (q (w 0x2f8e0818be30e69 0x2f6a59ec30d1679 0x3342e84bdb8646 0x2f9e15383388ba3) (w 0x29b25f4c5cd1175 0xcf21f6c35b07da 0xc144d34beb8b9e 0x2fb626a8af2934f)) (q (w 0x23625edcbdb0e85 0x11041fe4bef887e 0x146c5054bf18926 0x2fd612989e497e7) (w 0x1ab44a4c42b1291 0x1cf44108b051782 0x10fc5794b058e72 0xcca5fbc73d1042))) (q (q (w 0x23ac5624bf997b6 0x29fa562c49b0f1a 0x126c4758a9f1052 0x10044c8890c97f7) (w 0x94439e862302f6 0x1264486c24b04a6 0x1d0c3818bf90d7a 0x2ff63ff86ed17b6)) (q (w 0x21845ffc3b906b5 0x264446c88618a7a 0x5ec601c4011803 0x126412582510c46) (w 0x1d0c0db86710e7a 0x2362338c73b03ce 0x100429e899117fe 0x1cf4311899d02f6)))) (q (q (q (w 0x1264125825304a2 0x1ffc5fe86710e72 0x1c0c5fc86bd0daa 0x19c63768bdb0e86) (w 0x15025e9cbd30931 0x11241dc83bb002e 0x5ec20084930816 0x94c128873d0c46)) (q (w 0x19c45e985418496 0x1af436a870317f2 0x19c6376874317b6 0xab25e9cb7d0561) (w 0x2e12111c2230b7a 0x20845c242ad84de 0x3ec5dd4bf98e7a 0xaac0d885d505ee))) (q (q (w 0x2fea0d8c233036a 0x6d61f7849b12ca 0xd845c38951097d 0x1134476826f099a) (w 0x124c5ce847b10c2 0x1ce433081851322 0x149439283ef0a46 0xaae35e85190e7a)) (q (w 0xaac18680f510ed 0xaae39f867f0e86 0x6d415588210721 0x1cf439d87390e4a) (w 0x146428f85230a4a 0xbd20dac6bd0daa 0x19fc5f182ab8b2e 0x2e1e3a186ed0ce2))))))) (q (q (q (q (q (q (w 0x1edc5ed81b512e1 0x1bb43a187410b8a 0x14b439d4b9d8ce2 0x1cf43118a3104aa) (w 0xf741f783f101b6 0x1fcc3ee84730926 0xc343308185173a 0x2f6c35e86ed170e)) (q (w 0x17425c3c6710e86 0x2bdc39e40cb8196 0x2f9424a81b7179a 0x2f544c684ff0e72) (w 0x1cec4cf87f30fba 0x1edc5c381e503ce 0x1d0c35e86d50e82 0x1bb45ed8671036a))) (q (q (w 0x92c0db8bf68ba3 0x171c4cfc22f0466 0x102a57bc6d50b86 0x1743118b8793ee) (w 0xbd4186866115ee 0x2bde33f8be30b2e 0xbd418583090361 0xeb420541b18b2e)) (q (w 0x62c1f883d70926 0x19c02e87250c46 0x1c5c57b81b100b6 0x2f8c36a86a10e6e) (w 0x11c420541b18cfe 0xc2e0c5891b0613 0x267e1178255133d 0x2bde0c284731235)))) (q (q (q (w 0xc2c311805d133d 0x1b540d887f30fba 0x268429e41b18cfe 0x2df24cfc6230802) (w 0x2f8c0a589a18892 0x19c42e8867f173b 0x1e142054bbb8dda 0x19c02e87250c46)) (q (w 0x1fb439e478580b6 0x1ce45f281b7179a 0x2f54185898d0c46 0x1e145dd87f30fba) (w 0x6c40f281e70e76 0x1d0c35e86d50ba2 0x2f6c33881b50cfe 0x2f8c17b41b18dda))) (q (q (w 0x9d433f87430b2e 0x25c2185c73f0daa 0x17463a185c5172e 0x2f5427f849516ad) (w 0x2e5c3a18b2d0ba2 0x2e722e8c73f04ea 0x7942e887410f0a 0xc2c0f3873b0daa)) (q (w 0x1e1635e867f036a 0x2f8c330830d10ed 0x1e143f987dd15ee 0x79c39d85d10e82) (w 0x6c439f830b03ca 0x1b54376867f036a 0x19c43a18bdb0d7a 0x6d623d840a8363))))) (q (q (q (q (w 0xf74296430b8926 0x19c419281b08ba3 0x2ab40248a368363 0x19c3928399131a) (w 0x19c624d86bd00b6 0x1cf4311818311b1 0x124a3c2c25304a2 0x2d5e0bd87ed8802)) (q (w 0x27d245fc8bf06b5 0x2df433f4b9d8802 0x2f6e0c589989777 0x130a430c42910c1) (w 0xfbc29f4be386e2 0x2fee200862297ef 0x1cf25fec32d0361 0xcbc33f4c0597ea))) (q (q (w 0x22e40248aac980f 0x28dc605c4ff1813 0x98c29e4c0d8732 0x82410a84fc981f) (w 0x14fc28689589823 0xfe458649598a7a 0x99c2f243f992b2 0xcb435e4b0d84da)) (q (w 0x15ac39f4c138362 0x305e06a87d8982b 0x14fa468c3ff11a1 0x2bfa1ffc4cd07fe) (w 0x2eb43814c198992 0x1ce43d68b92975b 0x1c0c37685c90b2e 0x79413988909727)))) (q (q (q (w 0x165c08182f505e6 0x248445f42f3860e 0xf14338814701e6 0x1c0c37682f30e6a) (w 0xcbc33f849b043e 0x1c0c3768c050362 0xc1c15542f39726 0x103c22642ab83ce)) (q (w 0x11d43e984650302 0x40c07a87350cc2 0xaac079832f0cfe 0x1cec50c873d133a) (w 0xc1c2e481b105e6 0x304c5c987030dda 0x264409242f38e86 0x190c29e853f030e))) (q (q (w 0x92c31182cf0802 0x17244f289fb0672 0x27b439d4671860e 0x15ac5fa873d0ce2) (w 0x165c5c982f30e7e 0x1c0c37687430b92 0x3012179cc130e82 0x19c63a18be5179a)) (q (w 0x126c4c68c09146d 0x2f543f987dd0ce2 0x1c0c0d886ed065e 0x19c61798c13043e) (w 0x188c448c47313e9 0x3d41f7888b0cc2 0x19fc3f987dd0282 0x1c0c0d882ab065e)))))) (q (q (q (q (q (w 0x1cec60286ed03ce 0x1c0c37687430ce2 0xcea0a0c2f31826 0xaae2e487dd121a) (w 0x2f543f98a3111d9 0x6c41558a2d065e 0x301438186ed060e 0x304c38186ed0e86)) (q (w 0x3002155c14105e6 0xb3c2008643030e 0xce439e824b0c46 0x165c5aa89e513f6) (w 0xaac39d83070b92 0x1d0460981410e7e 0x50637687030e86 0xc2a155c0670f61))) (q (q (w 0x1d0a179c3f10306 0x9444cf4671975a 0x50438186710496 0x1d0c6028bfd0d7a) (w 0x2ff435e87030dda 0x19fc2a089e48ce3 0x2ff435e81e71376 0x1d0c38186ed0e6a)) (q (w 0x1506338873b0282 0x103c31187851705 0x11cc3e984650306 0x2dac07980f50cc2) (w 0x1bb43a1830703ce 0x1e16338873b0e06 0x2c1429e84971509 0x188c160873d0802)))) (q (q (q (w 0x27ec19c824b04a6 0x17242cb873f13ca 0x1c0c3768743060e 0x19c439d851f0282) (w 0x5043c28c068283 0x5060d885411826 0x15061298bf90c45 0x6c2338c2831045)) (q (w 0x2f942054785865e 0x222e0c38bf09047 0x23b60bb810b0fa5 0x5045ec87850cfd) (w 0x17e418541418e06 0x1ab429d478588f2 0x1ebc42d87508d5b 0x216e16283388f5f))) (q (q (w 0x24362c985950e8d 0x1d2a4cfc2c50cb1 0x15d43b449bb8b22 0x16b40f649f58ade) (w 0x2a1602f89168b5b 0x2e1245dc2511175 0x147c5024b05899e 0x64c05185ac940b)) (q (w 0x2d5648b86dc8b5b 0x20dc343801b1695 0x26ee2ca89ba9697 0x2e4e2c985910eb9) (w 0x20ea5d6c6170dc9 0x199a5e6c83d0036 0x148c28f86651032 0x265e2be899697e3))))) (q (q (q (q (w 0x19c48b4bf984e6 0xdc56d814897fb 0x144c3a44c058cf2 0x302602d8916980f) (w 0x304e28e85130e59 0x306e36d84cb0dbd 0x26ec3a7859b0ed5 0x307629187289377)) (q (w 0x1941274c1f8a4a 0x308e2c986e49843 0x30962be85790db5 0x254e2e189531839) (w 0xfcc26b826d0a7d 0x27564ea8674983b 0x18ea613c05b1425 0x18fa4b5c8a512d6))) (q (q (w 0x18d2478c8a511e2 0x2b4a614cb7d0192 0x132c5624c2b83e6 0x2d7e0058b5e958b) (w 0x230a616ca3509ed 0x9b44a24c2f8a46 0xb143d14c3184ce 0x2b6c48b86ce8f47)) (q (w 0x30d612888fe9867 0x30de29285190e59 0x30e631782c50c35 0x19e261dc6170dbd) (w 0x18430f4c339866 0x3dc3a44c3d8e02 0x164439f4c3f8cd2 0x19d442d868a9883)))) (q (q (q (w 0x31161898a1e9887 0x2ada623c4db122d 0x296c33c4ab786be 0x3d430b4c498e0a) (w 0x16f42dc854a9897 0x31365a886828a97 0x2792627c5970e9d 0x168c2e187b1044a)) (q (w 0x2b6c3d8870498a3 0x1b5a629c6e70cf2 0x184a62ac73501a2 0x16c53e4c5789ca) (w 0x1c40e28ae698b3 0x2512573c02b01b2 0x140944c5b852e 0x126c43141298006))) (q (q (w 0x165c37b4c5d8efa 0x40c3664c5f8ece 0x318e02a813298c3 0x313a632c2511705) (w 0x22a43af4c4f8b46 0xa961528b909153 0x1e8a633c4cf0a7d 0x9b458247a38b9a)) (q (w 0x31462e48c50960b 0x2772634c5cf1431 0x30543a049dd8a3e 0x15dc33949f593ea) (w 0x164c3ad46738af6 0x167c3b04c158ece 0x1d222cfc90d0e9e 0x1792486c7670b2a)))))))) (q (q (q (q (q (q (q (w 0x267c3364315862a 0x1b4c1628730933f 0x2006400874298d7 0x309439c857b0da9) (w 0x1ce42ba8754984b 0x15b43414c6d90ba 0x10242a64c6f8d16 0x92c19b4c7184ea)) (q (w 0x31ce40a85c2866f 0x1b9a63ac5630b1d 0x165c3734c778b3a 0x31ee1048b5e98f3) (w 0x15dc33a4c7d83ba 0x15cc36d4c7f8d12 0x16643b04c818aee 0x25140068bdc9907))) (q (q (w 0x1d342b886d6990b 0x1bec2d0875e990f 0x1a142d086769913 0x2d165a286869917) (w 0x1a2a646c94517b9 0x1bec3b6866d1366 0x323e2cb86f49367 0x1bf2648c0f5125d)) (q (w 0x1b72649c5a10b26 0x1d6a64ac6cd0b42 0x1a3264bc6f703ce 0x19da64cc6850b26) (w 0x1bda64dc6eb00ce 0x16743444ab19562 0x1f8662787e0993b 0x1daa627c6730ce9)))) (q (q (q (w 0x1be264fc59d0b2e 0x328664f86fd0b22 0x328e36685710df5 0x1d12652c5950c49) (w 0x32943184ca78b2a 0x32a62b78730994b 0x18f25e2cbc50dd9 0x1d92655c6450b46)) (q (w 0x1b32656c6df0ae2 0x3232657c6d70b46 0x193a646c00d1666 0x284a658c56f018e) (w 0x83c5114cb380ce 0x15bc2f24cb5931a 0x32a66548724996f 0x32e639a85790e89))) (q (q (w 0x1cd63a6856f0e69 0x32ee39e856f0ec9 0x284a647cc93191d 0xe6451b4cbd80ba) (w 0x1bac2828726997f 0x22e45954cc18f22 0x2e4c641876a9987 0x324c64787609727)) (q (w 0xa6621282989907 0x1d3a212c4250ad1 0x1bea649c6fd0206 0x1872662c6f30ada) (w 0x51402e86250206 0x15b43aa4cc78292 0x26cc3af4cc98ad6 0x332e2b987689367))))) (q (q (q (q (w 0x1d8225bc4b70a7d 0x1d5a666c6fd03ce 0x1d92664ccc91996 0x7ec27f4ccb8ad6) (w 0x2c0038b3483f7 0x1bac2d18726966b 0x9ac2678ae4999f 0x9448e4cd1834e)) (q (w 0x253c2828662923b 0x6f40ee84bc99a7 0x17fc20d89ce99ab 0x13fa20dc9bb1726) (w 0x16443a145ff8332 0x335e2ba867e939f 0x33663a985790e79 0x336e33285790cc1))) (q (q (w 0x337631780610e61 0x2e625b7cb6f0c59 0x54c5a04b99843e 0x2d061508c2882a7) (w 0x2e2a5d0c4851741 0x16fc54c4b8b8afa 0x106e004841a9533 0x225243fc59710fd)) (q (w 0x166c47748958ae2 0x27b62d089ec91df 0x2fb213cc4a504f1 0x149461a44a586ae) (w 0x78e0b381e297db 0x2ada5cac1671729 0x166c6384ab78a42 0x30d6292822e9853)))) (q (q (q (w 0x11fa244c4890f21 0x146c453447f8aea 0x229e2d08a168f23 0x4a4c9c5911325) (w 0x2b40a94013890a 0x106e20d8ca082a7 0x22ea477c57d11dd 0x15e455b48bb8b9a)) (q (w 0x2ade2be8c28942f 0x1e421fcc26707f1 0x120c4ee45998b32 0x4e2bc80128907) (w 0x18ba3c8c20f16bd 0x2ca24eec6230ade 0x8240ff4b5f996e 0x2d365a686828413))) (q (q (w 0x30a6379835f0dd5 0x1892598c2551661 0x1132638c61d0b46 0xc345974cb79322) (w 0x337e07c866e965f 0x3386377846d0cb5 0x1a0431281630c89 0x33960b1861299c7)) (q (w 0x19ba2c5c58b0c69 0x19a2673c68d02ba 0x270a674c68702ba 0x3392675c4930eee) (w 0x2362672c58b02ba 0x1ecc65b4ced8882 0x33be1f08ba08f67 0x2ba23d9c6370f65)))))) (q (q (q (q (q (w 0x1c005800d032e 0x1d4c290872c99e3 0x146c3aa47738ee6 0x146c3ac4cf38eba) (w 0x14843994cf58ec2 0x1ccc02f8a1299ef 0x1d0c34686310ca2 0x33ee03d8b2a99f3)) (q (w 0x191c332897d0d05 0x1bca4bec7390de6 0x1d1a67ec6f50a36 0x18a267fc7450a36) (w 0x33a43254d0180ba 0x34162c887669a07 0x8e627e823907ad 0x196c30e8b810ddd))) (q (q (w 0x19340ae866a9703 0x342603387ba9a0f 0x1d62685c51d0e51 0x1ef43424cf799ee) (w 0x194c0b486148f7b 0x1bca2c5cce50b16 0x19da672c6f70a2a 0x167437b4c9d993a)) (q (w 0x343e2ce86fa9a1b 0x2d965bb8b650d01 0x1d5a5bbcb810ced 0x2c9a5c0c7650a2a) (w 0xb3c55a4b278332 0xe6435a8a709a23 0x34560358b2a9a27 0x1a92526c06b1499)))) (q (q (q (w 0x1c12352c6970b46 0x3c268bc6e70b46 0x168c3a4437d86fa 0x12a41184d198dee) (w 0x346e1cc85d28953 0x2b363808aed1599 0x3476384851b0e15 0x183a51fc04d147d)) (q (w 0x291268fc6010a36 0x34860ce81a50336 0x348e37985210dd5 0x1d42576caed0e01) (w 0x31043a14d0b9a16 0x2c642cb8c289883 0x146c290872a9853 0x146c3424d0b9a16))) (q (q (w 0x10c2e94d258d06 0x2d42ad4d278096 0x165c3994d298166 0xa0464d80671a57) (w 0x2ee61f98bb89a5b 0x1f72697c46b1371 0x27943f84d31865e 0x34d619787f29a67)) (q (w 0x34ca69bc40f01b5 0x56c57b80d704a2 0x11cc48d81830c2a 0x34ce33b8adf1056) (w 0x34cc57b84870281 0x34d4196832f15be 0xcbc0944af7864e 0x1cea57bcaf7064e))))) (q (q (q (q (w 0x1982699c685090e 0x121c5e286ed10de 0xcbc41187f2978b 0xe644f589249a73) (w 0x34f622a868c9a77 0x1a1c2fe8d3b1a66 0x13442658495090e 0xc8426184c50282)) (q (w 0x2bdc69c81c506ce 0xcbc3f9832d1056 0x18d257bcd31064e 0x121c0ad81810f1e) (w 0x124c41480da8f1f 0x28dc1b3849e9a73 0x34ee0018399116e 0x34fe06d8a6d06b5))) (q (q (w 0x248469c878f15bd 0x215469e478f88de 0x2f943418d3f0f1e 0x34cc42787f3093a) (w 0x1e3e243868704a6 0xd9c26284951a79 0x2bdc343878f038a 0xcb441580d70fe6)) (q (w 0xc840a084870bfa 0x24023c7c32f1a66 0x233c1c0886909da 0x17043c7898f07de) (w 0x79c57b87f30b76 0xcbc196882b1a66 0xc840a084870bfa 0x185412887bc89db)))) (q (q (q (w 0x1704276805b00e2 0xcb441580d70fe6 0xc840a08487065e 0x1e3e51880da89db) (w 0x1fcc27683991316 0x101c31a44ed865e 0x13b619384ec919f 0x190257bc38d1315)) (q (w 0x36c4c54d3982ca 0x13b62768d309a7b 0x94c1cd8ac10ba5 0x121c2fe86870bee) (w 0xcb406b81411056 0x13b46998321064e 0x34d4197849d0ce2 0x6740a9879a9583))) (q (q (w 0xcb40a08cbf090e 0x54e2768321064e 0x2f94276840701bd 0x346c0a9800900f2) (w 0x28ba0a9cac109da 0x32fc0ce8a710fd2 0xcb41cc84ed064e 0x12642fe479b9582)) (q (w 0x2e6415f84870582 0xc840e580d70282 0x154c28887f1034e 0x114415846909fa) (w 0x349c1938cc31a2a 0x54c3cd807b00f2 0x13b468d839917ca 0x1166988d351582))))))) (q (q (q (q (q (q (w 0x54e3418b470d11 0x17da0e5ca010e7d 0x1a0a24cc7d9090e 0x1a1a3cdc739090e) (w 0x272a500c73d090e 0x213c2438689110e 0x20ac22a87f09397 0x50424385fd10aa)) (q (w 0x1141908327065a 0x1f146998a010f36 0x1fcc3ee8045093e 0x115655f8468808b) (w 0x203242ac32d146d 0xebc4e14abf8232 0x121439849c386b2 0xcbc0224ac18e82))) (q (q (w 0x2cec5ea8a86808b 0x1f741f788e90816 0x22325a3c045150f 0x124c51788e717aa) (w 0x2d1c3ee83ef11d2 0x4e40c64045808a 0x13741bd8a52911b 0x1125a3ca2f0732)) (q (w 0x18d2022cd35065e 0x50424386771422 0x234c2334cc381ae 0x330c3f84d1b8736) (w 0x1264538838d080e 0x13b442783211a36 0x56c3ee87f3064e 0x29c424c4cc38926)))) (q (q (q (w 0x330c205838d1a36 0x13b63f987dd09da 0x94c5e287bb0bf9 0xcb4190882b01ae) (w 0x34cc02d8a01064e 0xd6c1b0892507b2 0x11c423784730fe2 0x1143f987dd09da)) (q (w 0xd845ea8a888bfb 0x11c4237835b133a 0x1fcc3ee85fd09da 0x14aa022c32f008a) (w 0xfbc3f944ed84a6 0x56c4f245fd808a 0x2d142438622978b 0x19da5a2ca0104aa))) (q (q (w 0x5044f28cc3890e 0x330c3764d3181ae 0x34c40b788ce8ddb 0x35c0a084870c2a) (w 0xcb419383210ee2 0xfc42fe8a010fe2 0xcbc02287f307c6 0x17f64c2893a808b)) (q (w 0x2dca467c18901ad 0x233c31a4985818a 0x19d421882c9058a 0x19d2467c045090e) (w 0x2a1a4b0c04512c2 0x259624c84a112ca 0x20ac25f8b451565 0x2ec41b38081003e))))) (q (q (q (q (w 0x12842e085b510d2 0x12fe6998a010a06 0x272e3cd89cb0395 0x12644b28a01097e) (w 0x1fc44b9840b109e 0x12fe3f988350926 0x1bb424388cf0d11 0x12fa467c0450362)) (q (w 0x1fc424988cf1196 0x1fcc4b9840b109e 0xdc43478a64897f 0x280424381ca919f) (w 0x233c3cd8b4702a6 0x101c25f8421089a 0x1fcc4b9840b109e 0x28520a9c4a10fe2))) (q (q (w 0x54c0e5c7f317aa 0x18d4164843082a7 0x6c437684870d12 0x20aa243c961008a) (w 0x14a45a284c7174a 0x140c2e085b50a5a 0x232c24c89cb1402 0x20d423083cd090e)) (q (w 0xfc41ee84070842 0x36c1f78a0107c6 0x213c3f887f302a6 0x1aec0e58d330942) (w 0x54e3ee87f302a6 0x35c0c48b5b0c69 0x72e4b082c9058a 0x16d423088dd14a5)))) (q (q (q (w 0x2bdc24c44878b7e 0x121c207841506b6 0x346c24981cb133a 0xcca243c1530fe6) (w 0x254424c818b175e 0x242c3ce8247003e 0x346c022844d06e2 0x20a225fc1530fe6)) (q (w 0xe3420384bf120e 0x16ec2e084610702 0x101a294c7f302a6 0x105425f849915ee) (w 0x28042818529081e 0x1fcc0a98d1b090e 0x124c3f8884f1a66 0x2d1c3e58a00890f))) (q (q (w 0x124c0e584870f36 0x72e3f8884f0fe6 0x346c538898b0931 0x228448544878fe6) (w 0xa4c02c44998b7e 0xbec09082870356 0x54c02285590166 0x10b421587d3106a)) (q (w 0xf8c06d8491081e 0x1fcc0a981cb07e2 0x10ae5a08bba8397 0x72c3f98b39090d) (w 0x72e0e587f30d76 0x2f543cc8d37090d 0x1f740a981cb0fe6 0x19bc54886fc82a7)))))) (q (q (q (q (q (w 0xb24203829e8397 0x121e4b0815308e2 0xdc4492899d168d 0x12643e4879a897f) (w 0x101c21584bf1402 0x1fcc3f48961008a 0x54c237847106b6 0x11c4205884f090e)) (q (w 0x53c0a9c7dd02a6 0x186c54186cc890f 0x15e01e80568933 0x21aa294c32b0df9) (w 0x292436945bf82d6 0xc940a945c1808a 0xd64207893a8ddb 0x1f2602d87ba8f37))) (q (q (w 0x1cca3e5ca910dd5 0x5bc30947dd890a 0x1bb406b47f182d6 0x20ae0d18b268fe7) (w 0x244c41ac32b0361 0x54a427c153008a 0x274c42748a18656 0x124c0bc844d0842)) (q (w 0x232e42788e702a6 0x54c233814d07ad 0x233e0ad8788829b 0x20aa451c8a30a7d) (w 0x464206482b833a 0x23843f8833c881b 0x5ec467888291bb 0x5e40be80d712d6)))) (q (q (q (w 0x1d0a467c04502a6 0x121432f47dd8fba 0x2a7432049078cc2 0x237c24282510da6) (w 0x35c19583310362 0x5e40bd817d1106 0x1cba46fc153008a 0x241a49dc73f090a)) (q (w 0x170423984850f96 0x1fd406b81b1053e 0x114192832b088e 0x237c42788cb02a6) (w 0xdc40a8879c92a3 0x54c4a888cb06ae 0x25964b5833c92c3 0x254442784bf1195))) (q (q (w 0x160403a88dc897f 0x54c2da83710f3a 0x12fc4a888cb06ae 0x25ac14f884f08e6) (w 0x2584249429f808a 0x2aa44658447053e 0x2ce40a6429f82a6 0xa7c46f884f091a)) (q (w 0x12fe265896e829b 0x1140d884850f95 0x2a5c06b45818b82 0x1e2a2dac15302fa) (w 0x2d9c26584bd03a6 0x1e7647384928f17 0x213c14f814d088a 0x2a8a14fc48b029b))))) (q (q (q (q (w 0x1e223e5c0d711e2 0x5bc02280e912d6 0x44c08b86028f13 0x96c2e8814c8227) (w 0xe961d283da822f 0x17463168a830df1 0x232e3168aa30c99 0x219c3178aa30c9d)) (q (w 0x219e465804512d6 0x2a0a465c7d3109d 0x27f432548dd82da 0x1143b386df0cd2) (w 0x184444f861c91bf 0x239406e8aa8913f 0x1fdc3ee846f0bf2 0x54c2358473120e))) (q (q (w 0x11bc3f3814d109e 0x1f9e0a683b3109e 0x5342fc84210bf9 0x220a2fec7e7109e) (w 0x24ec3cd83fd11ba 0x213c0a682c50862 0x12143758aa90b82 0x46c08581b1120e)) (q (w 0x54c02288cf1196 0x239456087e7109e 0xbf22fec7dd0bfa 0xfa40a981e70662) (w 0x19a418682f5029a 0x3cc08d810b0dee 0x1d6c2dd840f08ca 0xfa41ad83c1103e)))) (q (q (q (w 0x54c42787e707c6 0x16ee0a685fd07de 0x1b7c0a982c51551 0x1fde022814d07de) (w 0x10c4467c32b0ded 0x207c2dd87630fee 0x1d9439e83c102a6 0x17f41f780450dbe)) (q (w 0x3245b94431829a 0x1fde08b86108b77 0x2a8c3f8889d0c39 0x103c232810b0fee) (w 0xd6c0a9814d07e2 0x1fc60a683e907c6 0x1fc431487890c91 0x10c40a683f1058a))) (q (q (w 0x1f9e3f3884f0bfa 0x1f9c30d8aa30c75 0x11437680d712d6 0x10c40a685fd07e2) (w 0x1fc61f184068fcf 0x17f43f3889d829a 0x193c37687ca8fcf 0x1f9c371862f113a)) (q (w 0x5342fe83f1008a 0x25ac43347cb8862 0xfc402286ed01ae 0x1f2c218814d0bfa) (w 0x5342fe83e3080e 0x18c43c484308ddb 0x1bb42fe814d07e2 0x101c37686510fe6))))))))) (q (q (q (q (q (q (q (q (w 0xcac2fe814d07c6 0x56c46f443182a6 0x19222fec15302ee 0x2db42da46ed8fee) (w 0x6c4376889f022e 0x174424c815b008a 0x194208bc15b008a 0x17f408b86e50396)) (q (w 0x45e022815302ee 0x232a0e5c8e70f35 0x197c0ad810b08e6 0xb0c18385811502) (w 0x17044f387dd0dd6 0x6c4242884f02a6 0x121c2324485808a 0x213c24780db081e))) (q (q (w 0x1fa448d4487829a 0x213c0a684870933 0xfbc08b44878862 0x1214243814d07e2) (w 0x10c424c884e822f 0x2aa42428117029a 0x10c208bc8a102a6 0x54a08bc1170892)) (q (w 0xb0c2df443191da 0x17040a9832501ae 0x1f744f38431120e 0x2732218c69b053e) (w 0xe644ba89bf081e 0x45c02281b11226 0x10c41f483ef07c6 0x244c0d84485829a)))) (q (q (q (w 0xd9c45b4045808a 0x29c4415807f090f 0x269424f88e7157e 0x54c24280450732) (w 0xfa41f783e3022e 0x116450814d0862 0x220a1f4c5e10299 0x241c14f888b0c72)) (q (w 0xc9406b87dd0216 0x1141f488e502a6 0x200c20340d78d36 0x1a6c08b804501ae) (w 0x1160a680450fe2 0x1b7206bc3b509ed 0x11443c41178ae2 0x54e02285c2829b))) (q (q (w 0x1d9a14fc8f10d9d 0x1d3a1f4c5cb0b8a 0x145c3ad443199be 0x79c61a44859826) (w 0x1c2c59e87128933 0x1606386865d0e0a 0x1d922dac04519a5 0x184a2dfc5c50b8e)) (q (w 0x25ea2e0c16702c2 0x11463945d1808a 0x18e612987ba8bfb 0x1a6e34081610cc5) (w 0x197431f815d0cf1 0x1e260b286328ddb 0x2b1a3cdc04513a1 0x45c3af47cb808a))))) (q (q (q (q (w 0x1f760228976822f 0x14123f3c40501c1 0x2ef429e47f3818a 0x1c0428e870a8fef) (w 0x219e0f38a06909f 0x1c2243cc3b313c5 0x1d12441c7010a42 0x240244ec7270a42)) (q (w 0x170a44fc3b30772 0x1c222e1c0450b7e 0x1caa450c7110ada 0x30ba242cc13090a) (w 0x6cc15848cb84aa 0x15ec36942c7858e 0x172438648dd8e52 0xeec00b48df8b8e))) (q (q (w 0x61418540178766 0x1d4c2bd86de91cb 0xfa61f4876c91db 0x1b3a3c4c1610f11) (w 0x59c31048f1865e 0xda483c7010cfa 0x512489c0450556 0x98c1ff4145808a)) (q (w 0x1e4e022879287ff 0x5122e8c5a30ba1 0x1e94386491b818a 0x1db42e687128f4b) (w 0x5ac32945cd903a 0x1bb637687890c6a 0x1c4a40ec0dd0d0d 0x54a49dc66f02c2)))) (q (q (q (w 0x16fc1f449518b3e 0x16fe022879487d3 0x1c123cac15d1235 0x8ba4b0c74f0b92) (w 0x6dc30d497795b6 0x26741ad497b8c4e 0x51a4e5c47908f6 0x1142294147808a)) (q (w 0x237c56b871288a7 0x27460b3868291bf 0x24ba4a9c04512a5 0x92c5c6492f82ce) (w 0xeb41dc887909fa 0x19c0a349d3836e 0x256e022895a93c7 0x2fa23e6c0450f99))) (q (q (w 0x31424449e78496 0x194c0b6861493fb 0x281e55a872c9403 0x1cc22e0c5c11401) (w 0x15dc3b448d791ae 0x15ac3714a018ae2 0x1d7a500ca010dc2 0x1d8250ac7310a3a)) (q (w 0x522524c7330a3a 0x11421b4149808a 0x52e022814a886f 0x10ea22bc04508ad) (w 0x11421e443b808a 0x10e60228438887b 0xf2222cc04508b1 0x1141e543c9808a)))))) (q (q (q (q (q (w 0x253e022894e8797 0x13a24afc04512bd 0x11450544e9808a 0xde02280369417) (w 0x2092515c0451455 0x1144c34825808a 0x29960228ba2930f 0x2eca41fc045107d)) (q (w 0x1144f64a81808a 0x2a1e0228bf293db 0x25c24c9c0451325 0x1145024971808a) (w 0x2a460228c04940b 0x314254bc0451729 0x1146634a9d808a 0x25f6022897c9547))) (q (q (w 0x1cfa022c0451981 0x21442054aa99156 0x5f43444ab387de 0x172402d870f1426) (w 0xfbc1d7876b07ae 0x2aa43354abf82b6 0x1d2c0be81850d12 0x193455f89d711d2)) (q (w 0x102c249873f0892 0x1daa554c3ef1566 0x1114554870f0b92 0x624509864c9553) (w 0x1cbc0c5862d00be 0x1c3c0be86891552 0x1cfc0ad876b0b92 0x2afe19286889567)))) (q (q (q (w 0x9843638b6f1426 0x1124430864d04de 0x1dac2e4870f0926 0x2aa65598aa90e7e) (w 0x9bc5ab80170c11 0x341c0b486890c5a 0x4ac20584490c9a 0x17243878ab31552)) (q (w 0x239433540178ed6 0x1dac2e4870f002e 0x3d40a340178d82 0x240a559c15f1553) (w 0x14fc16f8b5903b6 0x141c24e84cb1782 0x12ac38441db8a1a 0x12ae2d985b115da))) (q (q (w 0x2c6437284af0eb1 0x16cc25585c90e86 0x18fc50986789207 0x4e43768cf90b92) (w 0x2fc19784db03de 0x240c19382830282 0x84c608825d05fa 0x11245998c310422)) (q (w 0x2b0624e8495088a 0x5bc563c33119f1 0x12ac2e486510c62 0x9ec481803704c6) (w 0x12ae24a84491582 0xe5c1df803f09f9 0x2240458029033a 0x9ec13f81c9064a))))) (q (q (q (q (w 0x9841328033128a 0x26fc1b484ab04de 0x127426384d711ea 0x76c29e89d70a72) (w 0x15642aa85f90816 0x10e201fc449088a 0x10ac33a41db8b62 0x230c410439796fa)) (q (w 0x136c1cb81db0daa 0x984192832105fa 0x111429385b304de 0x1c0a0edc24b0892) (w 0x10da215c7430b92 0x2b32255c5b11632 0x76c21584ab0b92 0xe444df85070a7a))) (q (q (w 0x17e422285b1093a 0x32421c41db8816 0x16c431f86cf0957 0x194425586e49187) (w 0x10ac2d888c30b92 0x2f0428682df16b2 0x102c0ed89d70996 0xfc20284490bf2)) (q (w 0x346c1b3819683b7 0x12fc25e84bb07de 0x2ce451742df8996 0xae40e444ab87de) (w 0x5ec19941c98476 0xd1c4a2827104fa 0x4e4195818c8477 0x8441338287017e)))) (q (q (q (w 0xcc444642118356 0x8ec149829504c6 0x8461a38211128a 0x30c404480330051) (w 0x9ec197832d0576 0x135c0cd81c90422 0x294c22f83950a7a 0x2dc22483af0762)) (q (w 0x124c22284ab06d2 0x4bc02b40298816 0x14f41df80910426 0x15e15a87ce8067) (w 0x6c4044c3970871 0x163c26b894504f6 0x53c019850d00ae 0xf14014846705f6))) (q (q (w 0x11242d884930816 0x155c05b82df080a 0x17e40ed89df007e 0x1b942e486ce8053) (w 0x18fc2e486508067 0x1d642e48708807f 0x246202843680af 0x10ea097c46d0f35)) (q (w 0x7262d8814f8192 0xbf425e81e709d5 0x2b8412f885903b7 0x23641a3870b0dce) (w 0x140457285b30b5e 0x11142b185f90a72 0x76a108c0290b12 0x1bf42f8825f03a6))))))) (q (q (q (q (q (q (w 0x16bc10885c90ec2 0x111457285630b66 0x16242fc85390a02 0x53c01941db8052) (w 0x74c261832706ba 0x172421586510be2 0x84657285b1066a 0x18fc1ae81c90d9d)) (q (w 0x9ac26183270856 0xb7c5ee423b83a6 0x8ec00689451666 0x158c22481db0422) (w 0x215c014858915ca 0xa42c485f90816 0x19e40b18a1283b7 0x1840e486cf065e))) (q (q (w 0x18fc57687010c3e 0x9ac13682fd0856 0x724349421184be 0x2c34f835f0642) (w 0x1c5bf8157001a 0x1e1088ae10bca 0x72467c832f0dc9 0x2c64136863102de)) (q (w 0x172421586510be2 0x14345178007066a 0x102c5798a530a72 0x1e22484450bf2) (w 0x4ba005c3970291 0x3334117412f870a 0x18431841578b66 0x84661e85c90e66)))) (q (q (q (w 0x8ee3998cb30d19 0x16242b181db000d 0xa42c483910052 0xa61328958800f) (w 0x76e4ef85631909 0x9b639985c90e01 0xa562848c110a79 0xad634685c90cf1)) (q (w 0x1e00b843f000d 0x7240ab83270065 0x55e2e4824b006e 0x13f419781e512ed) (w 0xc9c37387bb0e16 0xfc2d981c90066 0x72602b826d06be 0x26b40ac8a09024d))) (q (q (w 0xc400180050032 0x2b6c1fc809315c2 0x10ac0e4805b187a 0x275c5258a2f0776) (w 0x14e426b88610496 0x12342228a330892 0x102c1dc8017087e 0x31c0a14019800e)) (q (w 0x5a419882b501ee 0x6401b82630c3e 0x218421589610cba 0x112401f8a2f04da) (w 0x275c2228a4b1466 0x66003840b0772 0xc62e48263158d 0x27a403084fd02ad))))) (q (q (q (q (w 0x172402b835f0c62 0x274c0194093806e 0xfe40ed832f093a 0xc401b823b0126) (w 0x642e4866f02d6 0x14e451784d704da 0xee44eb805710c2 0x292c2058a33007e)) (q (w 0x10ac21f84450892 0x122c00380170b66 0x660038309000e 0x28bc24e84db0d95) (w 0x9bc13589d703b6 0xd6c43083b90496 0xdc1928a4b0052 0x5c00c85b30646))) (q (q (w 0x1c2458445087e 0x1e003844511ce 0x10fc00bc8e719d5 0xc619f8341094a) (w 0x123429e89c306b5 0x5a019c3490922 0x10fc2228033068e 0x5e00385430062)) (q (w 0xd0c25288e717dd 0x10ea00bc017068a 0x1eec3a8403186be 0x11b441240338de6) (w 0x194c34686770812 0x24e432240578d02 0x62400380570cc6 0x5c0ad817d030a)))) (q (q (q (w 0x5142828b788127 0x1c00b8057024f 0x50e0ad817d030a 0x24e00b80930ddd) (w 0x31c31980e10ca1 0x15c04984090286 0x1c0c4818502fa 0xc840d84057802e)) (q (w 0x50e19180368127 0x24a0abc46d1371 0x1740a4405780ae 0x7265d4862282d3) (w 0x2ad202bc31f00ad 0xda11dc253054a 0xca401b42df8662 0xbf64f9866a85f7))) (q (q (w 0x52219fc5b10679 0x3dc3ca434182c6 0xf5c0d788968687 0x12fc25e824b0d8e) (w 0x12845798a530faa 0x102c1c8843f07ea 0x132c5cb86e10b7a 0x3cc0a2434598da)) (q (w 0xda61968036868f 0x239c32688ab0e95 0xc2c22284490cd6 0x5221cac6bb0926) (w 0xc8437043f980b6 0xc9c422448b972e 0xda2248cb970dc2 0x1c3c24884a59432)))))) (q (q (q (q (q (w 0x2e5c37085b10916 0xe540ad83450ec6 0x1b821a2c6890e7e 0x1b1a245cb97065a) (w 0x18b4063848b152e 0x6040c1870f0c9a 0x1cfc1ca8345030a 0x112432643458d12)) (q (w 0x1a241a2872f1966 0x19321cac73f068b 0xe540b2816105fa 0x59c1a242fd8d12) (w 0x1a2439f82fd0c5a 0xbf65cb86e106d2 0x1b8417e83210e1d 0x21ac33542fd972e))) (q (q (w 0x2e5c19786e0868b 0x1e0436342fd85fa 0x122e03583d8872b 0x1daa17ec2fd13e9) (w 0x2406f4491977a 0x135429f44eb8006 0x275c10a89408a1b 0x18ce28c8152842b)) (q (w 0x54a349c2fd02a5 0x16c0a5469f8a4a 0x1e5631986c68d97 0x1e523cdc26f1805) (w 0x11cc4dd82fd0646 0x172c34947cf8926 0x26ea422c7690ec6 0x211442bcca11622)))) (q (q (q (w 0x23ec210872f0a2e 0x27dc20583fd07e2 0x1d8c2e587cf0ec6 0x27dc20587690f36) (w 0x58c55f47cf82b6 0x1f3e32687cf0c5a 0x1f3e3e78d07157d 0x9bc316815f157d)) (q (w 0x124c519866b10c2 0x17843e7815b06ca 0x145c0a945e18f9e 0xbf43e5876a8f9f) (w 0x1b1c28c831f0df2 0x17862f087630646 0x19aa422c5c90d25 0x1784387816d12c6))) (q (q (w 0x32843ca48598c5a 0x584344832b0662 0x172417e89f30cd6 0x21642f0870f0ed6) (w 0x131c16285868f2b 0xbf419785390dc2 0x11243b484070772 0x1a243b585c90802)) (q (w 0x1d8c4f9866b02c2 0x21642f0870f0f2a 0x2e4c51689ba8f2b 0x22363ca888a90b3) (w 0x1b8437c89db0ed5 0x1d8c12d832f0656 0x18b40b3868907ea 0x11243b48407111a))))) (q (q (q (q (w 0x56c24985e10e1e 0x211438747958f2a 0x255c39748458bc2 0xff41b888450a4a) (w 0x59434484791466 0x5ac335816f0c5a 0x178438787950c9a 0x1d8c28c8844911b)) (q (w 0x594344888d16ae 0x1e54326816f0c5a 0x18ca422c5e10e1e 0x21143b5488d8b9e) (w 0x19340b2868905be 0x21162f0870f0f2a 0x5ac33584731376 0x178438787950c9a))) (q (q (w 0x14408381329187 0x108442b88449207 0x19ac461849307fa 0x19340b7816b0c5a) (w 0x56c2f0870f0f2a 0x21160338b888f2b 0xd6a42bccf302a5 0x12f44b681d50f86)) (q (w 0xdc449241d589a6 0x46c233437786ee 0x230e0b1863e8f87 0x114a49cc3e10791) (w 0xe041e544538812 0x25de0648a6e92af 0x54a4dcc3ef0429 0x278c01b459b8b36)))) (q (q (q (w 0x1124487865093a7 0xe44250896e93b7 0x28662248cf89413 0x258255fcc2707ad) (w 0x286455f8b3914e6 0x27dc0ad81770d1a 0xfc21580190616 0x173420583f50892)) (q (w 0x3dc4ed4a1991be 0x10ac55f8b3912c2 0x5ac46f840b07ea 0x112401f8a190cde) (w 0x14a24edc7130b9a 0x276c15a8a190862 0x102422c85cd1672 0x16bc1c08b3912c2))) (q (q (w 0x237c2e6842b0032 0x28660d483c68a53 0x250443d82710b1e 0x265447e84cb1372) (w 0x150c2468b570a52 0x102c1fa84450032 0x276c15a88df0b9a 0x14a442888d88a53)) (q (w 0x102c1fa843f088a 0x2582294c8df0b9a 0x150c3ac84810d86 0x14a4136842b0032) (w 0x2822428c8df0b9a 0x642a188510996 0x214629485cd11be 0x25a243dc48112c1)))))))) (q (q (q (q (q (q (q (w 0x16cc2d88761092e 0x275c58c87590032 0x102c1fa8851075e 0x14a42e6842b11be) (w 0x125c516887a892f 0x21441d789d70eb2 0x642a1852904da 0x173420583f50856)) (q (w 0x1204136449791be 0x25842658709137e 0x642a18a2d0722 0x102c215843f088a) (w 0x125c2e488df0b9a 0x29bc06488f08a53 0x125c2e48449007e 0x173446f80190856))) (q (q (w 0x214453982b490a3 0x112401f842b0032 0x2afa428c8df0b9a 0x187a43dc3f5071a) (w 0x19c02f86b7181e 0x9b424b85c91426 0x239c249815b10f6 0x21444b083f5088a)) (q (w 0x102c2158449007e 0x150c4e188df0b9a 0x21444b088e70032 0x237c2e6840b088a) (w 0x2d5c1088904807f 0x2584473803f056a 0x125c2e4844510a2 0x255a01fc5cd11be)))) (q (q (q (w 0x150c36142118b66 0x237c13680190422 0x2bb401f885112c2 0x12fc24b85c90b9a) (w 0x642a185290942 0x25844b985cd11be 0x642a1840b10a2 0x114a00cc5cd11be)) (q (w 0xc58d403f8702 0x1b3a108c1ff13f2 0x275c4d4426d94b6 0xad61f588b306b6) (w 0xcca1f5c275132d 0x25ac14f442b857e 0xc161828876853f 0x124a229c32d0dbd))) (q (q (w 0x5ee0bd849787fa 0x32ca294c32f0dbd 0x2b4461d45cd82ca 0x21e19880868d87) (w 0x51a428c01902a5 0x15e40a9487b80ba 0x16d409386ee91bf 0x13dc1d58954824f)) (q (w 0x23c62ce81528b6b 0x2762482cd0b02a5 0x329c3ac495782ca 0x26dc1b784ba92c3) (w 0x25a663587008977 0x7ae1c485e703d5 0x54a1c4c5c70e65 0x58432f45e78b8e))))) (q (q (q (q (w 0x10ce219814492d7 0x54a4cbc3f30a79 0x1e0417d49b78f6e 0x265a4e1c3350032) (w 0x276e5828b0d17a2 0x27e633f81c9028d 0x2f640a0832b0cfd 0xc7c0494a09866a)) (q (w 0x318a504ca090e06 0x1a7c392447b88f6 0xd945198cec94e7 0x20d61978834957f) (w 0x51a049c0930281 0xc5c18a414180b6 0xc5e19481b0862b 0x2b0639d857d0db9))) (q (q (w 0x27cc33083130e85 0xa9c32181690c46 0x282419e833b0586 0xcac33f86d50b62) (w 0xca401b831f0e06 0x9442a042a78362 0x27cc32145418496 0xdc2a082a6958f)) (q (w 0x6c418f87030652 0xa9e3db86d50af6 0x92c1288bfb1281 0x1504152833e8a83) (w 0xa9c392823b0e7a 0xca433f8703006e 0x28240d8832b063e 0x8ee36a87b7184a)))) (q (q (q (w 0x54a152c2db18e9 0x164c2f342a78b26 0xcfe5048aaa85b7 0x6c22a0c25312ad) (w 0x1ffc55a4aab863e 0x19fc2a086430892 0xc7c00c87030656 0x1af436a8a090362)) (q (w 0x2b5e2c88152959b 0x2b1e33082c3158d 0xf5c1ec838d14fd 0xd844924adb87ce) (w 0x28240054ae186b6 0x22ec3a04af78cfe 0x2c6e18f87029633 0x2b32147c28f0bad))) (q (q (w 0xb6a2ebc1b10652 0x1ffc43542db8a26 0x2b362bf8a090e06 0x2f0255fc181157d) (w 0xb1449e43c7878e 0x27cc45d8622927b 0x10043c086229177 0x1af42eb873d1412)) (q (w 0x1b541628019062e 0x319a593caab0e06 0x26ac28485e513ce 0x127c50482c5164e) (w 0x2aac38180190942 0x26ae36a85d70e7a 0x1c0c50489c30c45 0x29ca4e1c1b11556)))))) (q (q (q (q (q (w 0x127c35e89c313b6 0x2aac00c8c410942 0x8ec2eb873d062e 0x26ac3a083c70582) (w 0xf1e24f85d70e7a 0xb7419581c915ed 0x175c39e84cb0d5a 0x6a413881b1093e)) (q (w 0xc5c35e83c70356 0x28243118b191556 0x1c0c18b86bd0daa 0x8ec44242dd9556) (w 0x2cb459388a30032 0x1cf450487410ffe 0x2aac38180190bae 0xcf41898ac6878f))) (q (q (w 0x1ab636a8a090676 0x2aac38180190e86 0x100429f488585ba 0x132c442824b1147) (w 0x1cf424f82dd078e 0x8ec53942dd8bae 0x1cf41f783170d7a 0x54a1e3cc410bae)) (q (w 0x26ae11d88859882 0xc5c35e87250a4a 0xcfe19f87028e4b 0x2aac19f81d516cd) (w 0x147c39c873b11d6 0x14fc12589ab0a46 0xc5c35e85d70e7a 0x75639283c705ba)))) (q (q (q (w 0x2eaa16ec51f02a5 0x1d04263823b0ffe 0x175c39e81d50996 0xcfe07989f883ab) (w 0x22120eacaab03a9 0x8ec0ea87390a46 0x620eac3170d7a 0x6c40ea83c7863e)) (q (w 0x282426b889a83ab 0x6c42eb873d078e 0x164c16e47258e06 0x1d0c504886a910b) (w 0x2f5c18a86610e06 0x6c436a87030e4a 0x1af218acaab0606 0x221439d4725910a))) (q (q (w 0x26ae56687429137 0x28244d588bb0cc1 0xca435e87030daa 0x28c0f648bb8362) (w 0x9342f78145118a 0x190c1cb830f12ca 0xca433f86bd1176 0x282435087370656)) (q (w 0x150c11d82e70daa 0x6c43a183c703aa 0x28e3ff87030e82 0x1ce439d849b1855) (w 0x28a0f6c5230a3e 0x148c0a940a39556 0x17be2b38236849b 0x14244ac83b70439))))) (q (q (q (q (w 0x15842f2835b03e6 0x75411d85ef0ac6 0x135c18a84c70362 0x6dc291873d09aa) (w 0x175c05188210daa 0x1d0c1e3823b1136 0x7ce0d882fb0362 0x876291856714f1)) (q (w 0xc560db85230acd 0x2b4c153c2a70e75 0x8742f28c7b062a 0xca435e8523036e) (w 0x75411d86d51042 0x131c0d88743078e 0x175c39e81f303ba 0x87629187a083e7))) (q (q (w 0x1c92051c1f30145 0x1d0c0d883c7062e 0x1e9a0f9c73b0476 0x28c0ea87390936) (w 0x9c218ac1f3062e 0xf1c0d481ab0d5a 0xc5c12581b10e86 0xcfa26acaab0e06)) (q (w 0xcfe50483010656 0x92c19f81e50439 0x12f210ec73d161a 0x1ce418a849b03a6) (w 0x7ce0f980a303aa 0xf1c50488d50439 0x175c26a87030496 0x1b540f98aab0362)))) (q (q (q (w 0x72210ec3170d7a 0x30c461781c9906a 0x1af40f9821d04fa 0x75436a824b062e) (w 0x7ce0d885d70e7a 0xf1c61786ad0391 0x72636a81b10e86 0x72412888a30c45)) (q (w 0x7cc05185d70e7a 0x2b920e4c1b11636 0x6a40d587a70936 0x126c1b78b02843b) (w 0x1d0c1e3889b0f1a 0xc5629f853b076a 0x8ec0f68509054d 0x7540d88743078e))) (q (q (w 0x28c2eb873d0a76 0x25e427f41ed83e6 0x126c25d81bf079a 0xc540f68ae50f1a) (w 0x14ec1da81b10476 0x72439c821d0a7e 0x75405181f3043e 0x1af2051c5d70e7a)) (q (w 0x28e0d880a30652 0x19620d8c81b0d15 0xf4a0dfc61b1922 0xcd442841c9875a) (w 0xc1c2cb85aa83ab 0x8761fd88e683db 0xf6411dc3711495 0xc9400c42a787ae))))))) (q (q (q (q (q (q (w 0xf6411d8492862b 0x1eec3ad423b87ae 0xcfe0a38686862f 0xdbe2308b0708c9) (w 0xa9a1e6c69b0e09 0xfc424983f100ee 0x199c0b0870a87f7 0x1bec16286e68977)) (q (w 0x6441b815289ab 0xfc42238aa08a77 0x179622388e68baf 0x24cc3b145ef9116) (w 0x1c3433487490eca 0x21444d185190ece 0x26ec4fa8c2d0966 0x175c4d48a2314aa))) (q (q (w 0x264422389f30bde 0x101c1dc844907e2 0x188e1fd80371116 0x1d7c33389330eb9) (w 0xb743a3870b0ec2 0x190e2cf801913ea 0x1a6e38881610cd9 0x282434d856f10a1)) (q (w 0xc9c454822e8d43 0x24c22488070ade 0xdc4288807064e 0x1f9c2ad46ad8b3e) (w 0x183c00684b304fe 0x251c3a387610d0a 0x2d8c1e98b0504ce 0x1ab45f888630a3e)))) (q (q (q (w 0xfc431182090c86 0x27cc2f785d70496 0x222c20383b90892 0xdc035807100b6) (w 0xfc41eb83fb00ea 0x26a44a8400d8bae 0xc8440384070efa 0x1f82104c44907d2)) (q (w 0x178430b4267863e 0x30fc3a48a2301ca 0x146443180a10d0e 0xf4c1ae826702a6) (w 0xdc1eb80750412 0xee4190880703e6 0x9bc224840707d2 0x17bc4f9800d17b6))) (q (q (w 0x361f883fb0bae 0x1b843448795122d 0x1d2408186f681cb 0x1c3c3d1876883e7) (w 0x11ac0f642098dc2 0x9fe10c893e84cf 0x16fa1fdc57702a5 0xe6c55645e18b8e)) (q (w 0x83c27982008c47 0x2142100c249147e 0xbf442846438642 0x1af602e88ca8d5b) (w 0xbf4198869f006d 0x1c9617e869e8dab 0x54c07283c30875 0x1a2437080d105fa))))) (q (q (q (q (w 0x1c94363832d0e7e 0x141c15a40e58daa 0x19ac4308910856b 0x1e5419e88bd0496) (w 0x1c3c00c832b0df2 0xcbc37082c5064a 0x1d8a1e1c3250e1e 0xdc3ca83c30f46)) (q (w 0x1c3c19786e10662 0x8243b143c3864a 0xcbc19880370f2a 0x18b2104c57f064a) (w 0x8241e184010f02 0xcc401b8795058a 0x1c3c00c832f0dc2 0x1b043b44209864a))) (q (q (w 0x99c54742098412 0x94429e862d0a02 0x8243b589e50496 0x1be419880370f2a) (w 0xc9438780190656 0x1d8c5fa876a8413 0xcac37c87950412 0xc943878331006e)) (q (w 0x1be4183876a8413 0x1e5452d873e84cf 0xcea1e1c2090d12 0xcd400c879504ce) (w 0x15fe19a86ac84cf 0x3cc0818b150e95 0x185c36ac2090d12 0x1cbc3ae80770e7e)))) (q (q (q (w 0x1b842bf85170a26 0x96c363862d065a 0x1a243ca826704a6 0x802133c6f90412) (w 0x265c1eb83d9039a 0xcb41318077170a 0x6416e41cd87e6 0x2a743b54201866a)) (q (w 0x99c3b181cd006e 0x1e5410486890df2 0x12445c2457f85fa 0x32fc492849f0966) (w 0x7341f986f90f2a 0x8043ae44919772 0xdc2bf874b0922 0x99c3b182fd039a))) (q (q (w 0x80610080368923 0xb1432684430ed1 0x1cfa39bc2c30aff 0xf944a0474181a2) (w 0x1e8616287370ed2 0x131c26585870ed1 0xd7421d873e8b0f 0x1cdc15881af098a)) (q (w 0x1d2c0798aad071a 0x1e5417e83c3028a 0x33cc10486890e82 0xf0e25082fd03aa) (w 0x215c17e85870979 0xcd400c84a105fa 0xbf43d088568b0f 0x1b842c383350032)))))) (q (q (q (w 0xf0c11f8247065a 0x1d74100832d0dc2 0x99c3b186f905fa 0xe740fc84fe8403) (w 0x1e5430b873e83f3 0xcb437082090d12 0x824344805d0d8e 0x1e5436a81470daa)) (q (w 0x18b410082090d12 0x1daa11fc6f90922 0x1be43ca803713f6 0x1f445c7857e8787) (w 0x1b845e7876b060e 0x8fc1e1832d048a 0x1e54248862d0402 0x6437c82090d12))) (w 0x8061338763066a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,136905371951218),(5,6715326495136432775182),(6,932342440383422609),(7,657604719695413264),(9,18943730260034305006467365772215205922),(11,1121528813064822913),(12,1572993),(13,1094503917570736158),(20,9187564032779745763501),(23,900811744359817350),(24,531481386717667350),(25,70730646787455322119593998),(27,1425454),(31,7489927596308710514775),(34,65894058065251029718654998),(43,1121528811319730305),(44,544755279439118145865691332752),(67,7600774709883522072710),(68,6715326495142204596306),(69,100066162573463),(72,116006396289094),(73,1523798),(74,1035928530884812934),(80,12214722614),(81,1491030),(87,98416425255046),(101,117570471175457090184601610),(107,1058470171273437386),(109,14228791503),(110,4612194984015327404061),(112,562999986703556637),(114,1089941486756053071),(137,8855279415932480438384),(139,1117021362663121002),(145,981886983952629915),(146,8892398125847945208020),(147,8043618171432110120982),(148,981886983952621703),(151,4612167953620597694493),(160,78617229123610),(161,1581102),(162,17594266632214),(163,17594266632206),(164,17594266599438),(165,17044175241230),(166,576527830633791543),(167,531472589483597849),(169,70376932425838),(170,132505044336838),(171,7489941093911238008861),(180,211686776753012753),(189,120960507437201),(200,10994736881380184383498),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(214,194621209395299),(216,136350046101534),(218,16711917725),(220,10847144907794660253702),(221,1121523315976298665),(223,450657327719861500639225053215),(225,1040455772629491847),(227,819750800968704134),(228,995409880751382726),(229,8966171582546465898696),(230,1085481322133446801),(231,2028466291749516073564784185065478),(234,67078129041473),(235,9187564044875917402320),(237,75264598406563865749192872),(241,4722659249833927499793),(245,262466865186225998015146319882),(246,4722929492202868973627),(247,8043694749126906568850),(249,8855419042361449373723),(250,8966203117640938758375),(251,1058466322915647630),(252,1058470171138973835),(253,1058470170803527819),(254,837765199746654346),(255,1053937981860438154),(256,8929156479061058273345),(260,16241647730),(264,8634112168221497196715),(266,1121528813870252205),(269,113813010899089),(270,132505984000209),(273,34760712756848120325087279),(283,9187577560622870315190),(284,71335294263840300300902575),(285,114363102134414),(286,100067437764751),(294,576527830432407599),(295,122407096840658888262115334),(308,12953460790),(310,475423984568077760959764234271),(315,282280554095039643588122443794),(316,277331515939561726010775109666),(319,130307833176253),(320,102265185591326),(323,837769598330101906),(324,1089973376620331187),(325,1089973376486105234),(327,2312442301262406305528384630046738),(330,1085496716772851885),(332,9150688571675958173881),(334,1117024664621293736),(335,1116998272919207993),(338,1121529913448865973),(339,121509995208846),(341,3357663238224448061471),(342,1085495067438227601),(346,9187564045424398033101),(347,9187582057624823603383),(355,4464643547222281363478),(365,68727396507755),(366,576527830432440367),(367,1302574),(369,711647911263723535),(376,4501523500931586908202),(377,136903090479249),(381,1531950),(382,16241320050),(383,116562125734030),(386,4243043903368260198426),(388,16711917787),(389,136903157612701),(391,563016478237302816),(394,1302657),(395,72544182757539843632652302),(411,797207507151323192),(415,8855148785696508166158),(416,139625333820366862),(417,409857804741091353),(418,73145768033848692396458016),(419,85214298890262),(425,136355885252797),(434,1646745),(436,1499182),(437,8892380082307343507486),(438,128108541304966),(439,66499000698567076326113426),(442,109412682498185),(443,129207314800841),(446,455612715245090992391564951686),(447,1085482419764977679),(449,121510666248348),(451,119860257620124),(452,113258355630158),(453,12175328519691929477130),(456,136905372819688),(458,599215572010157218385327554577),(459,100066162573335),(466,70730204160229230425260170),(478,571983915489858026226276548746),(482,1085496717980950733),(483,1532033),(484,495439944778039310),(485,495439394686681102),(486,8043645194137707954209),(487,120410617782426),(490,8634067138824441004232),(499,116562259992721),(500,16644964481),(501,4243142982560129671199),(502,7822351844535633559687),(508,78617229123606),(509,576527830231138359),(510,14228791441),(511,1085494517279613073),(515,1671321),(517,2040012),(518,1058466873409265803),(525,16241483899),(530,9150688571675958173876),(533,475425196925401661345327464598),(536,981870488995717147),(537,4390716948342334808090),(539,64877025181766),(540,64877025181718),(541,64877025083414),(542,531472590289027094),(545,16711778457),(549,66499000698512643587309599),(553,131953140301878),(554,1089991519904153746),(555,549489738181591066),(556,549489187821797402),(570,121510733349021),(573,7563885732483294199953),(575,7674777843014132523095),(576,517970588104056911),(577,4722897966455654309919),(578,131957100494959),(579,8671010166567827783815),(580,355810211233259542),(581,936862535235281035),(587,120960507445393),(588,3947959048583220944910),(590,15705358563),(591,16242229475),(592,16242262243),(593,544971292731129894),(594,6752084853856768852000),(596,35969601890166022993207310),(597,1121528813803233487),(599,4058752127206894788655),(600,35667370426252419142180911),(603,8892371089404491858087),(605,8633941003393546067999),(607,1121528813870399694),(618,9150449853946866901047),(620,1085494518957547689),(621,927828394320977935),(622,74962293200719307437859016),(626,3357699264821437128733),(627,136905372819687),(628,576527280475324507),(629,86871620378763),(630,38689795687284131567771695),(642,409860003831472150),(645,8043735295270669844679),(646,1121528812326690992),(660,131952066560054),(662,563012083009585200),(669,72544183117882244614504478),(672,38689795484593007452479513),(674,37783322706010695080042525),(677,4280162600086766542898),(680,562985691509096480),(691,8375353294700285845542),(704,72544183234994528905068603),(709,711654513233231905),(716,517972787932512298),(717,576525631207882843),(719,15705260155),(722,1058472916629209118),(726,282270278373146871828672757766),(730,8707921672962785812686),(733,4243142982560129671193),(735,576527830432489575),(736,711654512695713825),(737,9150665993198171504750),(742,3210089288933306523673),(744,414381199000559647),(745,1035941727305842822),(746,14315123789751604543522),(747,932356734034583697),(748,14942159955973048975366),(749,15089733908562725388294),(751,14499591230488700059682),(752,563017031550378087),(753,213862662881379),(754,14832853145),(755,563017031550378094),(758,80273610948675),(759,14698094737),(760,98967590600828),(761,133605831188693),(763,711649014735487006),(764,16174973137),(766,74960485185556822413393984),(767,8670987639219748421766),(768,1035908187906162790),(769,1080944184179867760),(772,1085495067505336465),(773,702641815480746012),(774,1116972981198831736),(775,1053922586415644778),(779,391843406298734618),(780,111611974123661),(785,986402128183541899),(793,576527830432489519),(795,16644677784),(796,4169446081556575019022),(801,100613502189678),(810,414381198463688735),(824,1094498968963309715),(825,1058432781837066270),(839,1085496168560591049),(841,1089941486756053102),(843,837749804301860922),(845,9150449837458353037343),(846,517964540790104090),(847,576527830432210991),(848,74960485068459932760940575),(849,136351925067834),(850,8043618165941666365563),(851,391845605254864921),(852,47833453879327),(853,1058432781971808286),(854,1089976671128141934),(856,136350046019614),(858,1080993118353596618),(861,16711819471),(862,4169428061659701960721),(863,1085496166949920910),(864,16712081617),(865,4868238873582969729425642809983007),(866,116009685147786),(868,1053955574717079606),(869,78617161973782),(886,864778000343957537),(914,8928800659505586757679),(922,136354072551514),(951,14631461015),(952,864786795631353905),(953,131956832059503),(954,1035906536960811024),(955,14228791499),(956,113813011112078),(957,544997684231815238),(958,131956831797359),(959,4058499894839557218321),(960,4722659247634904252433),(961,66196326350660617758793871),(962,1121528813198770333),(963,932357836364963985),(964,702645109115854879),(965,75264524655623515695136942),(966,1094503917638443206),(967,129207314817231),(968,130304208887976),(969,576525630872182843),(970,16241279009),(971,133605831123122),(972,1058466873409683663),(973,132504104468625),(974,120410483523744),(975,1044962122311000233),(977,4464621008333423632416),(978,8855301932278463569979),(979,8560329705972183711912),(980,1099011915446534354),(981,128657491705979),(982,16644882551),(983,131957100691567),(984,409860003831472142),(985,74962034874232586770841752),(986,136351656632407),(987,16644489335),(988,136354878374007),(990,579412159856348615777823473678),(991,1094477525801844870),(992,113812742217870),(993,990912328102273183),(994,8929305124793776562383),(995,36574359983911165934223398),(996,644073574545883183),(997,563014832191553595),(998,247715573772001294),(999,576527830432489551),(1001,120960977207450),(1002,1044962122311065775),(1003,12952387614),(1004,80273610948694),(1005,100067302621214),(1006,576529479699906651),(1007,1058470172011749515),(1008,14631256187),(1009,80273610948732),(1010,864771402066083904),(1012,121510733422799),(1013,990912328437964954),(1014,132505916407953),(1015,954878032853188672),(1016,14027448473),(1017,3357573164031870754841),(1018,14765596832),(1019,72846488431801645016768544),(1020,16644014199),(1021,105565331054656),(1022,100066162303006),(1024,12214829175),(1025,129207314784410),(1026,4722929496602459209788),(1027,12215066743),(1028,1116992773750186014),(1029,1080977170870689822),(1030,990912328437547147),(1031,105563787100218),(1032,7084265876919165763648),(1033,1117025761380720704),(1034,1116998272918937664),(1035,133053792837696),(1036,1094504467595583658),(1038,594258976039025263973394268189),(1039,114907287519310),(1041,136904634491087),(1042,414381199000559645),(1043,131951596937240),(1044,16309305557),(1045,1080993112984207494),(1046,62871780463815627174445190),(1047,7822356349788219818144),(1048,113813212414112),(1049,1058466323184050376),(1051,1080992564033478686),(1052,1044962120432017583),(1053,1035941174596984862),(1054,1053955573106466846),(1055,265742616665235481),(1056,85766269542459),(1057,35667554695511681882382361),(1058,4058639521273291857951),(1059,8892375600151817486536),(1060,1053928081825734717),(1061,927847083804196911),(1062,927847088032440384),(1063,1053955575388168256),(1064,105561304514670),(1065,544983389170819097),(1066,8670987639222433144970),(1068,16242024571),(1069,4722911454162711928864),(1070,16241320039),(1071,8486340030308973068315),(1072,132505983910064),(1073,131957100232815),(1074,129206173802669),(1075,33249407998450885525364767),(1076,1040445877024571527),(1077,562985691307573277),(1078,1085496718383489169),(1079,4612167936026263920666),(1080,1116994424628682904),(1081,936862535705018509),(1082,33249260316405307319509009),(1083,517946946456313882),(1084,132505983885488),(1085,211686776753045521),(1086,8486484158686758821927),(1087,4722929492202868924445),(1088,4353949547791886106646),(1089,1035941176878686272),(1090,576529479699882031),(1091,1116979576859156510),(1092,9150639008432972570679),(1093,14765203601),(1094,549504033309073455),(1095,936862532081139847),(1096,120410483171473),(1097,37783433413511580656222258),(1098,544983387358937113),(1099,644075223075119142),(1100,770182610516664346),(1102,1035947774887977050),(1103,9150670554528803823816),(1104,1117019164310954048),(1106,1116976274834137143),(1107,544759810032956857159256596522),(1108,9150639005139001606187),(1109,409875396927135769),(1110,4353895502947090292758),(1111,4722911482202070376473),(1112,562985691509047322),(1113,132505379938511),(1114,4058747597217444741134),(1115,1058466322848465038),(1116,129207784038539),(1119,1094503917571178700),(1120,7084261359569871495198),(1121,7084234306634415071249),(1122,4353683833214512390169),(1123,4464643520833666670617),(1124,4353949547791953354774),(1126,1094495670428672202),(1127,131952066560058),(1128,1085497268072161425),(1129,114363102093451),(1130,851250702679670816),(1131,1117025762320228430),(1132,132505916833952),(1133,1058466323049865370),(1134,1035941176207663182),(1135,576527829895536727),(1136,1080959577744744497),(1137,1080943079768596527),(1138,136903157883037),(1139,14832853192),(1140,1035948324778795213),(1141,1085496717980852429),(1142,1080990366620901488),(1143,4280162589091381600311),(1144,576525631207882811),(1145,1040445877025054862),(1146,129207314825421),(1147,7084252354570109820987),(1148,14832730312),(1149,1810641),(1150,936862535503962271),(1151,4058639506978097152017),(1152,9150670557827942711496),(1153,66496823753066854013345931),(1154,8634112167668653965430),(1155,7600923336367873310753),(1156,4353895502396998934550),(1157,127007486189734),(1158,131956026073200),(1159,391848903789723673),(1160,120960239001757),(1161,6419876808651683659807),(1162,37783433413509929845137437),(1163,391843406298734606),(1164,837770147548979338),(1165,247715573772009497),(1166,13826056343),(1167,4612194984015730270287),(1168,1094498968963555482),(1169,4722659249284238778385),(1170,1058466322915647686),(1171,6715398548333900587023),(1172,391830761847865369),(1173,1094498968359362743),(1174,124807925784691),(1175,355820106770759697),(1176,120960037953681),(1178,127007620407462),(1179,1099011915513651410),(1180,4169459600052776476686),(1181,864776898683871263),(1182,544971293066715168),(1184,1121528813870252208),(1185,120407261946010),(1186,98968060395688),(1187,1085496168627806416),(1188,1103514415427616941),(1189,1117013668095328408),(1190,3357699267020460384281),(1191,265729972281516054),(1193,8486430085806564491311),(1194,8707921672962785788108),(1195,4722659247085215539225),(1197,355801964828868625),(1198,71032730754029767500349595),(1199,576527829895405623),(1200,126458467934310),(1201,14832345241),(1203,1085494518957400233),(1204,9150512907648506642489),(1205,7600761162795520892959),(1206,1121523315976560841),(1207,127558852821198),(1208,576529479699906619),(1209,133055605498061),(1210,8966198612941531087050),(1211,517963990765592601),(1213,8486322008206566809616),(1214,69520097528291110731694112),(1215,14765654049),(1216,562999985160208413),(1217,52594213716480966937100422),(1218,4243016880121228550169),(1219,576525630872313915),(1220,37783433278374451018612767),(1221,114363102478471),(1222,1094503917571096746),(1223,132505044336775),(1224,14295892128),(1225,563014832325795950),(1226,1035942277397692616),(1227,1085497266461343889),(1228,120960171901073),(1229,932356186829086859),(1230,132506856513737),(1231,9150404801458388541468),(1232,136901411725335),(1233,1085496718383546573),(1234,8855495625552529318092),(1235,4501298320399858393117),(1236,1058472370229600461),(1238,14631461010),(1239,1121523315976364201),(1240,1121529913046130869),(1241,74962034730089907481411631),(1242,8966176093294126809288),(1243,1116992771736944750),(1244,1121528813870244013),(1245,16242131067),(1246,851246854389039136),(1247,1058472370498035912),(1248,4501275802401184669725),(1250,1121529911972389045),(1251,562982392370028573),(1252,1094495670428213395),(1253,1085496168560697501),(1254,1058466323251216591),(1255,8255332438),(1256,8486213898726973644817),(1257,783669768019501082),(1258,7600878300365559554063),(1259,1121528814205984976),(1260,4722659247085215547417),(1262,136349106495504),(1263,1099011914909565140),(1264,8634058125577939419334),(1265,355810211233259546),(1266,562985691509030944),(1268,7084346957107501006992),(1269,986403230916870298),(1270,576525630670594095),(1271,837769594638655542),(1272,68727597850680),(1273,10537345169),(1274,16644980855),(1275,13758603409),(1278,2914833287466285522969),(1279,7637771781922016583734),(1280,136355683680375),(1281,927841586246377526),(1282,576523981403381807),(1283,72543149586752627638919200),(1284,704545),(1285,576523981604839483),(1286,4169256924873861890073),(1287,4612230989720387518496),(1288,4612230989720387321881),(1289,391830761847857166),(1290,1117021364273741935),(1291,3837386685927263756335),(1292,16443654313),(1293,698105774689484831),(1294,8375371313497579864114),(1295,563016481593065532),(1296,9150679564477508780242),(1297,1094504467595583690),(1298,127008761258150),(1299,1067481768171782315),(1300,73450951463264434129682638),(1301,563014831989858363),(1302,133056679338189),(1303,126457797533898),(1304,129207314849999),(1305,14832697501),(1306,1058462474557808840),(1307,8670987639222433071242),(1308,932356186828841099),(1309,986399382491603098),(1310,129207784546474),(1311,114363102224523),(1312,1058470171206344843),(1313,1040445877025063113),(1314,1117026313418735794),(1315,47834259185695),(1316,128656685891695),(1317,14832722120),(1318,1058460275534078091),(1319,1121529913046376658),(1320,1094495119531794579),(1321,1085496168627699915),(1322,1058460275534569670),(1323,9187564044874642219212),(1324,9003105611338009493716),(1325,3357699267022003896351),(1326,1040445326933483655),(1327,1040455772629557383),(1328,1044962121035997319),(1329,1044962120431968425),(1330,414381198463688730),(1331,133606435250389),(1332,130306356682952),(1333,1121530463137489065),(1334,936862535436583047),(1335,63228026216470),(1336,120960977551507),(1338,1094503917571129548),(1339,601707171482019217629267410998),(1341,544755278406032920444406988938),(1342,409845160357371918),(1343,1040448076048335047),(1344,563014832191529019),(1345,4612194960923368357905),(1346,3210089283434741751825),(1347,576523981403512891),(1348,1085481323207401670),(1349,69823804902845401987997718),(1350,36876296263881447094837295),(1352,62266764043590907841478678),(1353,4353724365611158675478),(1354,8966135548799832473746),(1355,292759816382890001),(1356,4390716941745265041422),(1357,752166012648308758),(1358,309520676490623888115099762719),(1359,8523413684433464967302),(1360,114362834026656),(1361,65893320006336896987029526),(1362,7489927593560938135594),(1363,4612194960922563051549),(1364,265729972281516046),(1366,986402131404865678),(1367,1058470171944542378),(1368,8855274904080005603375),(1369,265729422391386126),(1370,508942495779250208),(1371,4243192539750297198647),(1372,127008760782983),(1373,4169459592354651783182),(1374,581900130410785320858819879050),(1375,16174522521),(1376,128655075237994),(1377,1121528813870399654),(1378,616567590700050082070049243310),(1380,4501523517975896342554),(1381,113810192179353),(1383,7600896314770914394139),(1384,8855274911783164182555),(1386,119858982215770),(1387,576529479699947630),(1388,72846488431799445993488416),(1389,8523382166934332252302),(1390,837768498281513018),(1391,837756402579759239),(1392,71032915284526398413856972),(1393,1117026313418776754),(1394,1085496168627437740),(1395,8523328107792261324935),(1396,1040455772562309254),(1397,1094503917571063974),(1398,1035941176878358592),(1399,1094503917638443174),(1400,121510666330258),(1401,132506722140336),(1402,8634062630277010899082),(1404,1085495067773624465),(1405,1085496717980590253),(1406,1058466873409249419),(1407,4722875446807511826479),(1408,995405479415865374),(1412,102814940921886),(1413,61357486846451205206925359),(1415,1058466322848276625),(1416,990912328639144093),(1417,16108036281),(1418,1058466322848104590),(1419,531481386717691983),(1422,515045623493308057539496787994),(1423,9150666051479267508390),(1424,869283249371987984),(1425,1117019159747502185),(1426,8707921672960638042284),(1428,1116991675178483832),(1429,1058472370161959051),(1431,4612231017210325721117),(1432,4612194984014454841361),(1433,124806650757288),(1434,98967590600871),(1435,1090003059340124272),(1436,136903896195275),(1437,126457730384033),(1438,4612194984015260246045),(1439,990912328102273181),(1440,711652309847171095),(1441,1121483178768482438),(1444,74959230550247482564509726),(1445,1094506661450473502),(1446,8486430102296889712670),(1447,1094501713648107550),(1448,1040418382992457758),(1449,1040418383730794526),(1450,70728875539728028401917966),(1451,132505916399761),(1452,1121521114201645228),(1454,1053941280395296874),(1455,1116991675178483831),(1456,8486430115490425069607),(1457,128658296397871),(1458,981871590654828571),(1460,4058499894839288782865),(1461,481918149437243418),(1464,83566574952471),(1465,517946396499173398),(1466,8633913996085943459883),(1467,539798078008911648115460005920),(1469,837756402310529047),(1470,100065758928919),(1472,1117024664419237999),(1473,3947868970543292342289),(1474,1085495067438088337),(1475,16711393425),(1477,391843957598109727),(1479,4722659249834464370713),(1480,355810761995763743),(1481,16242262139),(1484,1080969473349263407),(1485,128656685785135),(1486,132505916383377),(1487,8486213926217247629345),(1488,463918595744325646),(1491,644064778452729887),(1494,6715173337014974275610),(1495,1094495670428459155),(1496,1040445877024596103),(1498,1058466873409659027),(1499,1058466322915647623),(1502,797205857883873312),(1503,1085496717511090311),(1504,1121530463808970936),(1505,16645005492),(1506,725148263845945392),(1507,8892371099850389192846),(1508,132506990280849),(1509,616566985978863333128657305807),(1510,1094487969752801310),(1511,1085496716705767594),(1513,55011733134119581199417375),(1517,120960172171409),(1518,1094498968896159890),(1519,4612230989720387510304),(1520,120409476538522),(1521,127558852616358),(1522,126458535731405),(1523,38690016845524641283047447),(1524,544971292731113504),(1525,508942495779258400),(1526,355820107844632593),(1527,136905372696736),(1530,4612194960923368480800),(1531,132506722099376),(1532,806192165813674015),(1534,3210089283435748392991),(1535,130306960687304),(1536,132505111232672),(1539,1080983764786307162),(1540,644062579161038879),(1541,8670987648569691422859),(1542,8670987648569691291822),(1544,129206173704365),(1546,131957099815024),(1547,6752197464743073595478),(1548,38690090848697359412887599),(1549,9187527987483609186358),(1550,1121528812259319953),(1551,126457662529583),(1552,1002758937318736161087940681743),(1553,100063813394486),(1554,15436529783),(1556,8486430117692468551751),(1557,1085496717980688557),(1559,463901001410535438),(1561,510089331340244634863277563936),(1563,131955220668463),(1564,9150404794861318774800),(1565,72542264296171569928200218),(1567,8855419025868774957083),(1569,614073271440088705760091176990),(1570,4612231017210392879133),(1571,510079054068505587746496315423),(1572,539799891397330277704535564320),(1573,3209999211442194341917),(1574,711631420401696798),(1575,1058445978594369566),(1577,539804123892523433959388209184),(1578,981884780364947479),(1579,386280816944244037240253308944),(1580,644064776640782365),(1581,134702188298408),(1582,1094506666081501295),(1583,131953878589552),(1584,6863008500583537827867),(1586,3947895998188370518033),(1587,1085494517749383337),(1588,508942496047685664),(1590,16242229367),(1591,1117019162029252638),(1592,981886983012835344),(1594,1121529913448792245),(1595,864793391291850816),(1596,864793391426134080),(1598,128105185681579),(1599,1089971175985963038),(1600,126456051982451),(1601,15704998011),(1603,1117012566570098778),(1604,1117021362931589240),(1605,1053944577990287390),(1606,1094494568299462824),(1607,128655343722619),(1609,981886981669904411),(1610,1053944579600900150),(1611,8855491099955487432747),(1612,128653464657950),(1613,7600896314764337471503),(1614,1089973375009251358),(1615,16241352763),(1616,16241868923),(1617,1116994974384054330),(1618,119856432111632),(1620,136353267245134),(1621,981886983549706264),(1622,1117024661198004336),(1623,981886985562972214),(1624,9150269673130078494743),(1625,3210089279036695240729),(1626,1094503917571096749),(1627,1117007070220255384),(1628,126458467901530),(1629,136355548946544),(1630,3209945155602215018513),(1631,71032730817082911062605962),(1634,1117019163908300858),(1636,136355684073591),(1637,1117024656970113136),(1638,1053944575707963435),(1639,981897980947685454),(1640,1085496168560468137),(1642,1040455771018895529),(1643,86869405491230),(1644,131956831346800),(1645,126454307151900),(1646,9150512881256066572303),(1648,8043618171438351753274),(1649,8043492068451037167649),(1650,1080990366889271354),(1651,711654511353274393),(1652,8855148809891132743705),(1654,132505916407961),(1655,4169428079254035374094),(1656,8523413688831377244328),(1658,128658296504431),(1659,126457662636143),(1661,1058472370162229387),(1662,1053968769125048378),(1663,1053968771272532058),(1664,8633724803119682150415),(1665,8855148809893817745441),(1666,131949650665584),(1668,3947959048583220944927),(1669,128658297176175),(1670,1080966173405634672),(1671,1116994970424639603),(1672,4464621008332886638617),(1673,8855495625552529318035),(1674,1058472370161983627),(1675,981890284366291008),(1676,1080983769819603056),(1678,1053968769527701568),(1679,8634112134683976319087),(1680,1117026308049682566),(1681,1035941176476033082),(1682,1053968767246000158),(1683,1035941724151701638),(1684,133605830647955),(1685,113257952690235),(1686,7600896314768699547663),(1687,995407124186488863),(1692,7600743148397011410975),(1693,599234011486632664189098901639),(1694,116562125734023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc19a801901c9 0x8fe068843c81cb 0x1da2072c20101c9 0x171c2e28763000e) (w 0xdc39282018ed6 0x8f448542458646 0x124c4308a33054e 0x99e1f78321030a)) (q (w 0x1e542498141054d 0x82434480f507de 0x62441f864c8787 0x1d54133866b0786) (w 0x1a4c28c85230ec6 0xc8437082090d12 0x9143978323006e 0x80437c80e50e1e))) (q (q (w 0x8062dc822e81cb 0x19c10082e90675 0x327c37c42018b5e 0x94c10040e581ca) (w 0x8261cc8c0a8403 0x1baa117c31f01c9 0x6043fa424593c6 0xba6244803684cf)) (q (w 0x23121e1c0d9182d 0x132425744918586 0x15fe1f388f2895f 0x25122c3c8fb10c1) (w 0x26ec0a9425d84ba 0x1a4e3be81528cd7 0x193236ac2530a59 0xbf237cc6510b22)))) (q (q (q (w 0x1cde0a987258aea 0x93600c824d006d 0x241239fc44301bd 0x15b42df47419906) (w 0x1bcc2cb87588b7f 0x3dc21980e08e97 0x2f044a48ae48867 0x6c25286870996)) (q (w 0xcec12587250ffa 0x21ac18982c10866 0x1e84219868a8f43 0x10cc34147a18ade) (w 0x19e23d0c5790f42 0x10ce00c87a10866 0x104c21181ef0271 0x126c49b89df084e))) (q (q (w 0x1745c3861e83df 0x108e2b787110f62 0x1adc2be832d0d9d 0xc9c37344238846) (w 0x197436786790846 0x852211c4330afa 0x36c18546c18d82 0x201c00547a18da6)) (q (w 0x1b8a3ddc57d0cea 0x249c2be856f170e 0x19643dd857d0652 0x10cc193857d0cea) (w 0x12d463a8b328f77 0xafa25acb59037a 0x9ec4e287d18ede 0x154e2a987d08fcf))))) (q (q (q (q (w 0x4ec09888fb11a5 0x37c02980ed01d6 0x21cc09c40538d2e 0x2e1c51980db010a) (w 0x14c00480a7015a 0x9448e837106b6 0x156419685610986 0x2474029873e814f)) (q (w 0x29c14184c3004a 0x153c2c7405389a6 0x134c2a98053057e 0x2d643f3831d191a) (w 0x2e1c30e4053896a 0x29c18181e301d7 0x113c3b785590b12 0xcb401b82bf0cee))) (q (q (w 0x1bcc2be86cd0e4a 0x29e2b786fb0af2 0x131c19684ed006d 0x163c2be86cd0b7a) (w 0x15bc37d8bc10dee 0x1bdc28185790de6 0x1bec053854f1782 0x1c9424d86f50ade)) (q (w 0x1872053c5790de6 0xcb401b8b87152e 0x1b3405382d916f6 0x19dc2b786fb0afa) (w 0x108c3dd84330cb6 0xf7436a40a78032 0xdc0a4805b07b2 0x4c648f86ea81db)))) (q (q (q (w 0x4c4076844916f5 0x12542b786fb0cee 0x1bcc392849b0dea 0x1b0437b40ed8af2) (w 0x29c0e084b901da 0x108c227872500a6 0x15e4379857d0d9a 0x15bc37d84330cb6)) (q (w 0x158c5e040538f76 0x1b0456e40a785aa 0x1872076c967014e 0x11241798b7b02d2) (w 0xdc2b786fb0cee 0x1b342bc86f30faa 0x112431e41318afa 0x1bec33b86eb1966))) (q (q (w 0x1bcc3ea80370262 0x15f4366856f0af2 0x94c2de852a8263 0x15840f7413b8dee) (w 0xe3c106820b06b6 0x140c37a8cb509f2 0x4ec1b441c18a02 0x131c07686f70382)) (q (w 0x4c42698add09a2 0x1bec4d885790de6 0x113c2be86cd0ade 0xe0465a413b8e4a) (w 0x140c21a86f5108a 0xdc64d84ed0292 0x2b7409d86eb065a 0x26c409884c709a6)))))) (q (q (q (q (q (w 0x1bec02980ed0dee 0x1b34379865b0cee 0x15f42de80190f76 0x10cc2b785790e4a) (w 0x112432340538846 0x15e43d6894d01db 0x26fa098c5790d06 0x349a09dc0db14da)) (q (w 0x4c465c41c18006 0xf6c1d583d88263 0x82e1c4872c83df 0x836315887b006d) (w 0xe2659485c50be1 0x19f2211c5c50e61 0x34405144359a72 0x2461af8090896b))) (q (q (w 0x14fa25cc5af10b5 0xca451344d789ae 0x168438544ed8602 0x122c41644f98dce) (w 0x140e1938c828917 0x197433c815f0c3d 0xc7c641452b8b82 0x183c2c987e28aa7)) (q (w 0x17c61ac89a28b1f 0x6202bc0570031 0x5d44814017802e 0x11ee0c1847a82eb) (w 0x24e236ac5251089 0x14543e3473f8a2e 0x1eee2b588928edf 0x32163c571058d)))) (q (q (q (w 0x148c45a400d830e 0x1f461aa889e8f8f 0x10ea2cdc5750b35 0x15ec48447d58aea) (w 0x15062e785408fcf 0x122a2bfc3570afd 0x172c60c448b8006 0x12962e784a48fff)) (q (w 0x4a2e7c0190bf9 0x1d41eb40138a42 0x6419d45fd87e2 0x15b43b7481b866a) (w 0x1eee2c887ba8edf 0x7b22dfc5cb0b7d 0x6424141ed8b92 0x208622386ec8907))) (q (q (w 0x1f4c4a1882d91ce 0x154c641832b02b6 0x164c25d48358b3e 0x326441a81111276) (w 0x320c2a9859f0656 0x140c30b80a28977 0x140c36e85538976 0x154c372483581e6)) (q (w 0x3cc28188350b26 0x20d661186dc8aa7 0x7fa422c9bd0ed9 0x10bc02685690356) (w 0xc04194846508d2 0xc7c38982c5108a 0x320c25d8b930ab2 0x1db428188350b3e))))) (q (q (q (q (w 0x21142028a46908b 0x211628188350aa6 0x71c00f857f0c61 0x69c1b084c302d2) (w 0x12ec02681ff15ea 0x320c194803701a2 0xf3c1ad84d108d2 0x167c28188350aa6)) (q (w 0x156c24e85590ac2 0x1cca0ffcb93108a 0x52402d80670afe 0xc0418181e30c62) (w 0x12742b0835b03fe 0x16bc2ad8559079e 0x3442a9859f0976 0x2e4c4228503106a))) (q (q (w 0xc7c3898329006e 0x2ff439941ff9906 0x2ec4035858e8aff 0x215e1f3859f15b6) (w 0x23a452b8c691829 0x18c42bf83e710ae 0xdc2cf85af03c6 0x320c18f87130652)) (q (w 0x18c41c683ec8aff 0x52402d805d155a 0xca410881f10346 0x524033873310ae) (w 0xc0c18081690c62 0x7fc20a840f0afe 0x2e4c4228329006e 0x154c2cf8c830976)))) (q (q (q (w 0x7c6281883501a2 0x23a42c7836306b5 0xf9c42b8a3f07b2 0x52402d80670e56) (w 0x167c5c9840f082a 0x7fc46a830083ff 0x154c64184bb0b5e 0x164c281883501a2)) (q (w 0x2b6c39541ff83e2 0x10bc24e805b00ce 0x7fc2ac855b08ca 0x154c06881491726) (w 0x164c25d8503106a 0x5220ffc59f03e2 0x140c41a80d10976 0x13b410c850e8423))) (q (q (w 0xfcc4cb83d7071a 0x84402d80670e56 0x7fc1258253182a 0x154c2cf8c830e16) (w 0x320c18f81f10b26 0x7fc0b4862883ff 0x20d406881f10b26 0x320c17d84bb0a06)) (q (w 0x1db20f8c5030146 0x32620ffc75f0b26 0x7c664181f10656 0x84638e85a10dd1) (w 0xba21b1c1b71129 0x230433a42e98652 0x12ee12d8bea87db 0xf5a276c0f30281))))))) (q (q (q (q (q (q (w 0x1bea287c77914d2 0x5f43e945539552 0x17143a7411b8236 0x1714317457f8e9a) (w 0x2d343b7458f8c62 0x19fc34586870d06 0x1bec2e286fc8edf 0x1a2c20487ba908b)) (q (w 0x171c33448578d02 0x184677485b8cde 0x21ce2bc897c90c3 0x224e34185790cfd) (w 0x22562bc81310de5 0x173639485cd0c8d 0x14e2394c4cf0f3d 0x141c2da853d18fa))) (q (q (w 0xb3c37d45b5947a 0x40c375479f8c7a 0x1c4a44dc67d0e4e 0x219a44fc7050b2a) (w 0xfb4345486784a6 0x135626a86cc87db 0x1b7c38682c50ec9 0x1b342bd86f29147)) (q (w 0x22f64c086529177 0x230634380670e59 0x210432d83130df9 0x1a042ca868c9083) (w 0x97612f825c9197 0x234e39885210ead 0xa1620a82850ab1 0xe6406d87e91199)))) (q (q (q (w 0x1e4427f48cd924a 0x2a842fe44f789ee 0x1c222fec38707e2 0x1d623c8c70d0a2a) (w 0x1c3a479c7670a2a 0x7f2481c6e70b3a 0x119c02481210662 0x1b92482c4f314e2)) (q (w 0x165c389490993de 0x10a447d88469217 0x211e47387e08853 0x247e2db8c29086d) (w 0x24ce32885970c79 0x211a49ccd2b0dd5 0x97c26b4847888a 0x135e24d891e84bf))) (q (q (w 0x10142db8b170e95 0x26343c18904923f 0xf8c47481f71446 0xddc518846706b6) (w 0x26c411b47838732 0x101426b85638ac6 0x320c0d5878311ea 0x102c65088470fc2)) (q (w 0xd6c65a8be489af 0xe641bb8a310f06 0x102c48f88f48f07 0x1f8464187831272) (w 0x13da3c1cca1108e 0x1e0c24d895d0376 0x328420588030726 0x6ee26b8c830fc2))))) (q (q (q (q (w 0x135e30e85970c61 0x19ba0ddc1bb0125 0x13da3c1c65b0b2e 0xb3c34548038ac6) (w 0x4444a148478c6a 0x1a1c16d86848223 0x37606e865291d3 0x2d22482c83b02a5)) (q (w 0x86a48fc68908d6 0x111c3ce45d78bae 0x252613a8980927f 0x6c24a6c52310a1) (w 0x3743464951800e 0xc8433c846b1466 0x1ff43588b4f088a 0x207206ec6871126))) (q (q (w 0x28cc329868d08d6 0x132c214481d8cf2 0x112437684a492b3 0x194c19086790626) (w 0x2564343868d1466 0x25e628c836892cb 0x194c1908c450cf1 0x22124bec68b0d1a)) (q (w 0x6419680370d62 0x25f43448b4f0d1a 0xc842358a3312ca 0xdae1b5842892cb) (w 0x20742e4833710f1 0x1a3419a86530626 0x75c1f688f91466 0xcd440e801b07de)))) (q (q (q (w 0x214219bc965169e 0x20741b58337107a 0x2d3c4b28b01066a 0x147c3eb401b8036) (w 0x1a044a8836b0fba 0x150c4b2868d11ce 0x6e00d8679169e 0x1a1c5a580dd0bcd)) (q (w 0x1a34580801b01bb 0xcde22486ec8037 0x19e41b5c88d006d 0x19da2f3c31f0652) (w 0x19fc2f38409104a 0x1a04580846b0ca6 0x31fc3448a3311ce 0x179e34389650036))) (q (q (w 0x179c00d8959123d 0xc4c584481d8d1a 0x1a2c5978677103a 0x6c34485e712b2) (w 0x194c34688e70d02 0x28bc33e401b9466 0x23ec525867f0902 0x6c34188e70d02)) (q (w 0x24122f3c6890903 0x239c1ac8a59137e 0x179c2a189511602 0x1a26205801b1126) (w 0x20761898b090ced 0x1a242ae85a9061a 0x194c3468b0108d6 0x179c2a189511466)))))) (q (q (q (q (q (w 0x254458089048d13 0x1a2463785e70a86 0x2ffc48048258036 0x6c41283ef1322) (w 0x20742d548258d12 0x1a34580846b10fe 0x150c4a88a330ca6 0x1a2448085010bce)) (q (w 0x374412848f0036 0x6e580868d0bce 0x188206ec5210c81 0x1a12247c6271742) (w 0x144c37a44998932 0x3e422b45e78dee 0x1c96392866a8d13 0x189240ec1bb02a5))) (q (q (w 0x1b5a412c70502ce 0x584334487998c2 0x10d4380487f8d0e 0xad61ac82b4886b) (w 0x14361ad88b30a19 0x16d247cc49b1a51 0xddc1ad45b5878a 0x28cc48843779462)) (q (w 0x643ee87129203 0x45446d49058a4a 0x24463808811082a 0x1c4c407c597101d) (w 0x6446f8708923f 0x1fec0a949518e06 0x21344a8849b0ce2 0x1b403480730fca)))) (q (q (q (w 0x21a034c3c10032 0xf0403489511572 0x1a6389880f1222 0xf0403483311099) (w 0x1a624d88b91222 0xf04034888312a1 0x1b9a034c91f1222 0x15e4482406d9216)) (q (w 0x204438280370e06 0x1c24002806900fa 0x1ce00f802115d6 0x17ac0c882030461) (w 0x1a6437f8101049e 0x3440db87c70296 0x345c2d183270d9e 0x19e400884e100b6))) (q (q (w 0x148c381870500e6 0x7c0108aeb0e12 0x6401b852302a6 0x2bac38487030af2) (w 0x10f203ec01f0042 0x2e841e583df039e 0x2bb419686cf01a2 0x20430f87011106)) (q (w 0x1c0c2bc807d00de 0x4434c870700b6 0x7c0108aeb0e12 0x4638280730cf2) (w 0x20b2037c0211199 0x24447a407d88e6 0x10ec063863f080e 0x19e4466870115da))))) (q (q (q (q (w 0x2bac38487030af2 0x7c01080730022 0x10c08687e48023 0x2341948c788043) (w 0x220c00883c112a2 0x1ce38988db0e02 0x840348469008e 0xc9c40e40218022)) (q (w 0x1f942398afc810f 0x129c0088021082a 0x23655486e68043 0x197433c807d1551) (w 0x1b3c416891680fb 0x119c03e86e7064e 0x1a433c805b008e 0x105403940478042))) (q (q (w 0x1a400880470fca 0x23d42034047894e 0x19e402d808d0dda 0x1f9420a811d0cba) (w 0x4401080470086 0x34454d402180d2 0x1b3c3fd8ae904e6 0x23e433888db0ab6)) (q (w 0x126c45c87e5082a 0x19e400880210e12 0x2e62010c70300d2 0x54a023c3f107de) (w 0x1a1a034c0191206 0x1ce386862b02ce 0x1f630f8abf1185 0x5940b38abf0c21)))) (q (q (q (w 0x10242e8407d80fa 0x157c13a854a811b 0x31e53388be8123 0x14405f829b026d) (w 0x1dc45c140518012 0xc9c19686e7006e 0x714575870b0c3e 0x2984265870d06ce)) (q (w 0x15bc38885790e12 0x2c2c01b41918642 0xc9c19683db0dce 0xd9c0e284c5092a) (w 0x6440e7c32100e2 0x2bac385832f0cf2 0x15e438481c506ce 0x1c0c2de85b7102e))) (q (q (w 0x54a0c8c3210fca 0x13e416e420389f2 0x11d43cc42318e16 0x1c2c2418704849f) (w 0x262c1ad838f071a 0x19e403883e714da 0xcb401b8321065e 0xc9c00c823087bf)) (q (w 0x120e19680370642 0x2c54207824f15bd 0x60c4c8424f86ae 0x21a438445eb87e2) (w 0x1a663c983f10a46 0xf7c241824f0e0a 0x1b9c19780710032 0xcb401b8321064e)))))))) (q (q (q (q (q (q (q (w 0x1c400c869887bf 0x1c22241c3210e0a 0x147c0e781e70b32 0x2c5422a870b0702) (w 0xcbc0388adf0906 0x1c3c19680370dce 0xc8419383df1206 0x79c2cc41cf8bd6)) (q (w 0x1c241c0838f0e16 0x29b4434898b06b6 0xf7c38781cf07ce 0xc9c19686e7006e) (w 0x64419087e500e2 0xf7e0818458839f 0xe6438283810812 0xc8419380688907))) (q (q (w 0x1a619680370a46 0xc9c101c0190405 0x2f453d45998642 0x14ac31f813b08f2) (w 0x4a43d8815b02c6 0x1b9c1c783990e0a 0x19e430f805d064e 0x148c2cc8011065e)) (q (w 0xc84253832d006e 0x112431f40bd80d2 0x1ec43ff81630e22 0x11c127870d0e0a) (w 0x174373813b131e 0xf7400884a70cf2 0x1a42cc80bd1316 0xcb401b83270a46)))) (q (q (q (w 0x46190832f0c3e 0x190c28c83ef0e19 0x240c19680371316 0xd9c0e284c50936) (w 0x6440e780110e12 0x120c19083270fca 0x1c0c24d870f1206 0xcbc33c83270dce)) (q (w 0x1c241b381c5098a 0x1f940c881cf0022 0xcb401b82310642 0xc840c88019064e) (w 0x1ce448786468023 0x243c32440478d06 0x1a02034c73b0d0a 0x17434340bd904a))) (q (q (w 0x594345413b8c56 0x3404c41918c9e 0xeb61d6898a8463 0x2d8c049813102a5) (w 0x120e1c78a3688f3 0x11e623c88df0de5 0x190a1d6c3b30759 0x132c53043b38376)) (q (w 0xe341f1898a8b33 0x235409c43e38816 0xafc13d80bf11c2 0x4a40088019065a) (w 0xeb421f83e3064e 0xc84418818d02b6 0xc2cc8b13065e 0xec45d88449000a))))) (q (q (q (q (w 0x71420586bb1316 0x21a400e8a6106ce 0x7cc43d40bf8d76 0x238457f86870c56) (w 0x1ca094c4c7006e 0xdc470812915fe 0xc8400c83f1065a 0x140088a61098e)) (q (w 0xf8c193832f0006 0xdaa094c3dd0b32 0x29542054139865a 0x297c05f84a10252) (w 0x6423c40bf86ce 0x2d8c04981bb0642 0x26fc249815b006e 0x2fc19684451496))) (q (q (w 0x4a62b080db1316 0x2fc22289bf0f51 0x10fc00284190252 0x11c196824c8253) (w 0x440dd83210206 0x2fc6368003000a 0x9360dd894c808f 0x4a405f8c6d0765)) (q (w 0x1a0c023874486d7 0x11e2248129017e 0xdc023852306d5 0x9343794047865a) (w 0x2fc6368321008e 0xcbc094832d006e 0x11c05f8822808f 0x744474047864e)))) (q (q (q (w 0x1d3c2918792817f 0x2a743a241298eb2 0xdae44a8092849b 0x21a126c24d0d05) (w 0xeb6190801910ba 0x2efc1d8c3270fc1 0x1bc65043b38a06 0x1dfc140406f8fc2)) (q (w 0xcb40f28037065e 0x143c26b84fd04b6 0xe6462f85b907ce 0x14008806f176e) (w 0xecc19387e10006 0xcbc12743b38a06 0x32843f0806f0766 0x1942037c503064e))) (q (q (w 0x32821d9c6450b2a 0x6ac48c43e3864e 0x6ec20a8559084a 0xf8c14181f1064e) (w 0x1bc0cc83270fc2 0x1684557860e88f3 0x1666352819d0d2e 0xa640d48095057d)) (q (w 0x19c42ac849b084a 0xa0c0f881bb082a 0x1bc19384790b32 0xc9c65083270fc2) (w 0x320c4c68b2a812b 0xc9c23380490086 0x210419d42998736 0x135c128816708e6)))))) (q (q (q (q (q (w 0x1ec01080370502 0x109600c806b00f2 0x109423cc8fb07ad 0xc9c19082990a06) (w 0xec41f180950736 0xe7451f84fc812b 0x2c405688da8533 0x1bc0ce8854815b)) (q (w 0xec40568399064e 0x2a5c140406f812a 0xdc26b80790042 0x126c67d8d151656) (w 0x30419383210412 0x328403783b1012a 0xaec04a406f864e 0x2082037c06f03e2))) (q (q (w 0x9cc3dd40958642 0x1dc35a8862815b 0x54c1e98c5d07a2 0x1e1c4cb80970ade) (w 0x292c1dc83bb0d36 0x6404a84070892 0xfc40378a0902b6 0xc84376852b001a)) (q (w 0x2e419381228577 0x26c20480ef015a 0xeec20b869b079a 0x101c220844911ce) (w 0xfc4504815b012a 0x1bb449d800d01aa 0xaec3ca83210a56 0xc8429586ed1116)))) (q (q (q (w 0x26e0b0860a812b 0xac11840ad839e 0xf5a015c3f100e2 0x1ac00680970082) (w 0xfc404a802b015a 0xc8429586ed02b6 0x25661b885080e3 0x214204dc09b0fc9)) (q (w 0x2b62ca865f0a4a 0xdc2ca85190d41 0x24fc2eb84490cc6 0x170449d815b07e2) (w 0x197c32983350f12 0x48e2b5899281df 0x10144e680db15c1 0x25cc3e284950a8e))) (q (q (w 0x19b20e7c6630a86 0x2440e741238246 0x19842af85910ad6 0x24419686588123) (w 0x197c28c86570cb6 0x145433285270a2e 0x195c19485130cce 0x24633681230a32)) (q (w 0xcc42e580ef0671 0x197416283291082 0x145c19686590646 0x48e33685190cae) (w 0xb420e7c7f10925 0x17642fa856b0186 0xa340cf85df04ee 0x1b640f488b1013e))))) (q (q (q (q (w 0x95c12c86d10d22 0xcec18385a105ea 0x261c1838339060e 0x51204fc1450b92) (w 0x17244c3809f17ce 0x15f4051409f860e 0x2b0a0cfc2a10187 0x7f20f4cb351666)) (q (w 0x141c14a853d0472 0x8c61f28bcf071e 0x144c64485270b85 0xca407242578ebe) (w 0x2e4c46d89ba84b3 0xa36062816884ef 0x33b214ac9310815 0x2fba15dc36511ce))) (q (q (w 0xc9c07242d18612 0xcee11786ac81cb 0x9c2072c0e50dc1 0x250410a8bc11432) (w 0x1c3c16082cf0ed2 0x1b1c2918755045e 0x5bc00c8394842b 0x8bc387864d0c5a)) (q (w 0x1b840378152872b 0xe5416182150763 0x193400c82fd07de 0xec210ac22f0e1e) (w 0x1c3c00c82fd0586 0x8543b185190f02 0x18b40b786c70032 0x856117870f0c9a)))) (q (q (q (w 0x8bc38780190f01 0x21c3b443958d8e 0xe5416182cf0dc2 0xbf410a872f0a4a) (w 0x18b40b786c70032 0x21e117870f0c9a 0x1c3c3ca80190679 0x60c1a24215845e)) (q (w 0x854125876b1802 0x8bc38787950802 0x2ad43b14087810e 0x1c3c3ca86c7010e) (w 0xb0c0724087845e 0x8bc387864d010e 0x222c0068586810f 0x12cc4f484fa81cb))) (q (q (w 0x20bc214850703ba 0x264420385871496 0x123407283ef06ca 0x1d742918755045e) (w 0x1d8c292872f0a3e 0x85604386c70a32 0xefc267821304e1 0x141c2f8838f0a7a)) (q (w 0xfbc0728215080e 0x1d743b187550e5e 0x147c28c85230a4a 0x84e043822f0d8e) (w 0x84c19d8859080d 0xf62043c259010e 0x13c0f54213896e 0xbd422b8205006a))))))) (q (q (q (q (q (q (w 0x6240e74035825a 0x4b61b08a88809f 0x1f2a0eec1dd14c5 0x645c741eb8a2e) (w 0x2b0c65b4205866a 0xcb435b421587de 0x58c0b4422f8642 0xbf628c822e84b3)) (q (w 0x1a2219dc2531a11 0x15ac16d434588da 0x98447e818c872b 0x126c1e28a7484c3) (w 0xeee1318b848763 0x54a1dfcaeb010d 0x10b402843d3984a 0x191a028c10702ea))) (q (q (w 0x17c36940dd81ba 0xd8c34141078c36 0x5d631a86750d16 0xf8e32580c90dbd) (w 0x15f456081e70d99 0x271c33344178146 0x109618a8685157e 0x6dc15980c90145)) (q (w 0x10943c586490ea2 0x1d842a182750942 0x1b7410f85b1000e 0x10963ad80190642) (w 0x109445485c51999 0x6418f821f0dea 0x10942e38760884b 0xc7c2248844884b)))) (q (q (q (w 0x115e21281e70032 0x1bbc3c283430cb5 0x171c37b82d117de 0xc845ba8ccd108a) (w 0x115c31e83250cee 0x6418f842503ce 0x108e21187328687 0x115e31885c70c55)) (q (w 0xc8437285c70dbd 0x171c343448d8032 0xa3433b44b38d1a 0x62c0be863d0c3a) (w 0xc841e38b750312 0x56c21281e70032 0x171432743438686 0x640c484258ca2))) (q (q (w 0x13ee2038396896f 0x140e37285c50dc5 0x6c42c78169018a 0x56c0be8057096e) (w 0x140a2a3c0190642 0x16c40d884b7118a 0x12de00c817d0642 0xd22119c5b30465)) (q (w 0x163600c80570b1a 0x137635f84dd07ad 0x16340d880670846 0x14fe02d837f0a7e) (w 0xf640ef82e106e9 0x62c1f880990692 0x19c02e820b08ae 0x16c00c83e90966))))) (q (q (q (q (w 0x62c07282148133 0x108c2c78bc70426 0x25040d8806700ba 0x2641bf853f0d1e) (w 0x300204cc01900b6 0x10b402c41df8316 0x61455f834910e2 0x52202cc0190642)) (q (w 0x3dc0a2420b96fa 0x64190850281ef 0x85619281b08427 0x84c2c788750361) (w 0x22d21bac3430b66 0x161c5f7442d8b66 0x151c00c832506ea 0x1d642e2875686eb))) (q (q (w 0x1bcc17886da8a07 0x1c2a184a10f16 0xd0c00c83210b5e 0x87c1ba83c70606) (w 0xc6419289b285e3 0xf5229fc0190712 0x17e4097857f08de 0xc6c29e866d07ea)) (q (w 0x2114211853f0432 0x267400c8cd1078e 0x17143af83750a06 0xfbc600412f85e2) (w 0x6c2097c12f0433 0x6140be866d1382 0x642d785c5025e 0xbc442283030686)))) (q (q (q (w 0x174559412f878e 0x6433782150607 0xc6c1c443d5908a 0x334409783d50632) (w 0xf1c178858f0a06 0x2f22097c01906ea 0x640c5849304fe 0x151a097c12f0802)) (q (w 0x19ba13fc0190316 0x2644d985c51566 0x6c418f8845025e 0xbc62c78019064a) (w 0x4bc1788a3300b1 0x9fc60085f907ea 0x30042008503133a 0xd0c109842d04fe))) (q (q (w 0x6409783250132 0x8ce1a1823280b3 0x10043c2858b028d 0x19d40818c0117de) (w 0xbc600c83210d9a 0x2fbc41f87850cc9 0x6dc34186f30c8e 0x1e2c119887d05e2)) (q (w 0xb8400b85430942 0x9fc1a48059000e 0x4bc18f83250132 0x16610f80190642) (w 0xc94341805d0065 0x12843c580590496 0x6419080070a86 0xfbc1eb4033843e)))))) (q (q (q (q (q (w 0x25ec18f80328133 0x1c2a184a10f16 0x164137821f0642 0x6dc13440338032) (w 0x8b400c80590066 0xd0c02c824b0b66 0x1d842e2875e8067 0x8b62ad8086825f)) (q (w 0xd0c12585b311fd 0x6402c826f0b1e 0x1f2415342338066 0x8cc21183ef0926) (w 0xcc09783c7108a 0x164125826f0a8e 0x9bc5e440338032 0xc0c32c40598032))) (q (q (w 0x58c4fe412f8c36 0x72e0e580868467 0x9a63b085c70eb5 0x12ca154c2a90291) (w 0x19d2170c45700ba 0x21bc37b42f1864a 0xc0e09e876715a2 0x171c328883f0df9)) (q (w 0x58c14643038606 0x9a4181848c8687 0x6419284b3063e 0xcc1f48b8710b6) (w 0x9a601983e90892 0x115c2248343104d 0x123419284b304d2 0xce00c803307d2)))) (q (q (q (w 0x58c06282e10291 0x6419284b308ae 0x171c37e4269891a 0x20fc42d43038dee) (w 0xc7c1818269170e 0x123400c83250966 0x141c5924269904e 0xc7c2fc802908fa)) (q (w 0xe1c4ac849f087e 0x5c5f787850a86 0xcc10f8269000e 0x100430440078032) (w 0x18d41cb8168802f 0x62c0ad83210c22 0xa6003801902fa 0x56c17087cd0965))) (q (q (w 0x15c00c817d0316 0x1b32014c029000e 0x19d449383c71552 0x87c19080290cb2) (w 0x5f40c2818b02b6 0x163a003c0070032 0xfa400c826f0686 0x2da42c740298426)) (q (w 0x642d9824b04de 0x8cc2c7405787d2 0x30041f784010846 0x6419281b100ae) (w 0x1c1f484250426 0x163c14681b080af 0x15c0ad818b02fa 0x1c00c8213084a))))) (q (q (q (q (w 0xc9401481b080af 0x9a600384250032 0xc9442288430361 0x84c00c85b1063e) (w 0x28a4170c087051b 0x9a429e83ef043a 0xb240db85030066 0x87600384250426)) (q (w 0x14f40d88233103d 0x84c2e28527062a 0x1c02c858f084a 0x46c537857e8467) (w 0x2dcc422411b8032 0x6c405180c90236 0xb2400c83210052 0x21c00384250426))) (q (q (w 0x3262a384928053 0x322014c0290465 0x3262938061103e 0x46e18f849b1649) (w 0x140c08d821d0051 0x6ac0038213036e 0xa600c821f0066 0x6419085bb0145)) (q (w 0xa9a10ec2130592 0x163a119c423103e 0x6411980610f36 0x18602d8527000e) (w 0x124c20080c90b1d 0x186003827f00c2 0x874064c31f1089 0x6446c8a67010e)))) (q (q (q (w 0x12dc15481b0843b 0x6410e815b02fa 0x84c16481b70a06 0x1840198007084a) (w 0x17cc09240618b8a 0x300210ecaef0936 0x1e9a119c5310a66 0x10a2134c0190642)) (q (w 0x874170427f97c6 0x6bc164802900c2 0x6dc28184250066 0xa600380570426) (w 0x108453784610afd 0x6419088d90146 0x13c414682a304fe 0x10940d7821f04d2))) (q (q (w 0x15c10981b70a06 0x6c2030c033000e 0x1840ad817d0f9a 0x1c10984250032) (w 0x26400b8cdc80c3 0x18402d826909e2 0x140c019821f0032 0x1c02b8213036e)) (q (w 0x20fc06440178052 0x6140be866d0362 0x84c00c80170466 0x5e0038029084a) (w 0x5c04381f515dd 0x6dc28181af0066 0x5e00380570426 0x253a030c31f1649))))))))) (q (q (q (q (q (q (q (q (w 0x12dc33681b10546 0x640ad818502fa 0x14dc24940c98426 0xb0418c8a330692) (w 0x16c441f88c50cda 0x85413a80070032 0x1c21282130032 0xc7c42282750192)) (q (w 0x140c08d8087099a 0x87c0d58213036e 0x32600380330032 0x16cc1e4835d0985) (w 0x84c0db8503035e 0xfbc66e842307ba 0x16402b80c90a72 0xfa40148007002e))) (q (q (w 0x27f40d84017800e 0x84c1a4831502b6 0x108c19082e5084a 0x64132853d07de) (w 0xcc00b83890a12 0x27f2014c00707d2 0x84c19281b10b16 0xa400c831b084a)) (q (w 0x16429e83ef0846 0xfa41c482650a12 0x1c0198019002e 0x6420081de802f) (w 0xc941a181b08053 0xa42c784250426 0xfa400b801904d6 0x6246764007800e)))) (q (q (q (w 0xfa40038019002f 0x21c55b80a28053 0xc84030811b092a 0xf1c4228213043e) (w 0x640c482bb0afe 0x15e01983e9000e 0xa402b82650b0d 0x101a014c3e90032)) (q (w 0x1c01480578a0e 0x101a014c3e90066 0x6400380170fa2 0x1c224802907d2) (w 0x5e353863a800f 0x1e00c80070285 0x1c0a94019936e 0x2e4a019c7b90053))) (q (q (w 0x2400281f10f7e 0x1860c2811080b3 0x1c4c38583950e19 0x56c2eb852a8193) (w 0x15bc224869a8237 0x1bb433c82e70126 0xdc08d87008363 0x46e37685190a2e)) (q (w 0x1c4a0efc70d02a6 0x30020fac00712e2 0x394426821384c6 0x7d408d870d0802) (w 0x46e376852b02b6 0x46a10ac00712e1 0x15bc34d411b8362 0x6c619b86b11412))))) (q (q (q (q (w 0x1c0210ec8cb02a5 0x24fc10e423392d6 0x14ac0ad8b4b07fa 0x1c37684410362) (w 0x21fc0918152843b 0x77c003859502c2 0x24ec49f83cd0b2a 0x56c220821d07fa)) (q (w 0xcdc0d886ed0a56 0x6c4454123800e 0x77e295815386ca 0x1c3ee421d8dda) (w 0x98c056803684cb 0x101c1dc853d001a 0xaec33783cd1116 0x1bb40ad821d02c2))) (q (q (w 0x14ac09184010362 0x98c4268264815b 0x101c1dc853d001a 0xf3420081b11116) (w 0x24ec091815b0576 0x2b433c86ed0a56 0x48e003869e815b 0x1ccc3938a9d0dd5)) (q (w 0x19420d8c7e10246 0x1caa134c6490b26 0x1d42135c7330b26 0x97c01b427f8b26) (w 0xa3600383d284bf 0xa8e31381670e11 0x1b9a154c00712bd 0x1604373411b8236)))) (q (q (q (w 0x1c28b852e8583 0x18540b2861085c3 0x5bc0b3863485cb 0xc1c43b42e585ca) (w 0xc5600387ce8607 0xc665108565126d 0xfea18dc52506d1 0x20640434343800e)) (q (w 0xdd600388f08693 0x158a1c3c5950e65 0x1c56b43898936 0xf260038952878f) (w 0xa2a0a6c0070299 0x9ec043428b8a86 0x9f613e808684f7 0x21a1e9c557010d))) (q (q (w 0x156404343d58aaa 0xfee24d808687d3 0x1282211c7bf010d 0x153c04344258a86) (w 0xcf6003833c885b 0x160a22bc0070b09 0x103c043448d800e 0x104e2098086881f)) (q (w 0x21a20ec5430839 0x1c2d54415882a 0x128600385a68937 0xa22259c0070b51) (w 0x158404342898a86 0xa0e1418086896f 0x201219cc0070671 0x150c40b44c3800e)))))) (q (q (q (q (q (w 0x14be2a188128a07 0x21a24fc543093d 0x248404345319256 0x14de51080868a67) (w 0x22ba29cc78d010d 0x1e5c043453f800e 0x13a600384e88a8f 0x21a2a7ca23010d)) (q (w 0x2944043455593be 0x15662a18a2c8aaf 0x21a2adc0071415 0x272404345619052) (w 0x8de11b80868ac7 0x21a2b2c00713b1 0x1c491457f92ea 0x160e53b80868b03))) (q (q (w 0x1e4a2c2ca75010d 0x1c57f4587800e 0x163e57180868b1b 0x21a2ccca45010d) (w 0x150c59b45a1936a 0x16a654a80868b4f 0x2a1a2d5c00713d9 0x26c404345af800e)) (q (w 0x16ce5ee80868b63 0x25ca2e0cac5010d 0x263404345c38a86 0x171e5d780868b8b) (w 0x21a2e4c0071409 0x1c62145cb979a 0x17ae62e80868bbf 0x27d20f1c00703c5)))) (q (q (q (w 0x150c63645f18a86 0x17d62a18cc88be7 0x106a304c5431941 0x19c4043441b8a86) (w 0x183e69080868c17 0x34ea316c5431939 0x150c50046438a86 0x195e2a188d68c9b)) (q (w 0x21a2cdc0070b35 0x1c4ab4661991a 0x76e0ed80868ce3 0x2212152c2a5010d) (w 0x1c39b4689800e 0x29c04346918a86 0x1a662a189ba814f 0x1be234dc5431725))) (q (q (w 0x1c3a0469f8a86 0x1a9652780868d43 0xb7222ac54308a9 0x150c39242dd800e) (w 0xa1404346ad800e 0x1ade4018086850b 0x21a094c0070251 0x31c04346bf91f2)) (q (w 0x860108086818f 0x1a4a319c0070c65 0x150c13b4693800e 0xeb62a183ac84ef) (w 0x19aa127c24f010d 0x21a003c0070a86 0x2b404343b18762 0xc6618c8086815b))))) (q (q (q (q (w 0x187a043c389010d 0x1e9437b43899872 0x19ae61b80288a87 0xa2363cd0b0051) (w 0x1a6c01446d98ee6 0x1be624280288dc3 0xa2381c55d0965 0x147437a47079106)) (q (w 0x1934014470f8dd6 0x1cae5cd80288e4b 0xa2397c51f006d 0x301c3a34737833e) (w 0x1b7428986de8e73 0x1d062b985868e77 0xa23a8c0a10051 0x1404250475590c6))) (q (q (w 0x1d8e19286ce8ebb 0xf1c37247698cea 0xf1e05080a30aea 0x250a3b5c8070ea1) (w 0x1dc60bb810b8216 0x1b5a3bfccaf0051 0x1b9448485950f86 0x1b923c3c0290f03)) (q (w 0x222c30d478984ca 0x19d40ae815f0c76 0x1b6a3c6c659064a 0x16543b547938a9e) (w 0x23ec49f876b8dae 0x19d40ae863b0f1a 0x56c3728659064a 0x1dae3b586e48f1b)))) (q (q (q (w 0x186c0b5863b0bde 0x19643c686cf02da 0x1e563db82648f1b 0x101a3cbc9f30f19) (w 0x2424014447b88f6 0x15602a84068f37 0x1b6c36e84c70b41 0x28c5d08b3105c2)) (q (w 0xf1c36983dd04aa 0x13c24982670dbe 0xc9433a8927157e 0x1b940ad83230d66) (w 0x9563cb861b0f1a 0xb8436e84c90f25 0x96c1da86e30a5a 0x1ddc22483dd0da6))) (q (q (w 0x1b7c1e384070882 0x1b3c55f8493039e 0x1e34372815b04aa 0x1e3212ac7970c36) (w 0x1e1a12ac25512c6 0x19d402887710742 0x95431d86cf02ca 0x1edc1f883f70142)) (q (w 0x1463c6815b170e 0x2e1c133c7b70ea1 0x18436b42e18f1a 0x14417089090b2a) (w 0x1464bf878d0dca 0x11cc22287950dad 0x1e3437280511466 0x5bc3b440518142))))))) (q (q (q (q (q (q (w 0x18ec028861b02c6 0x1e2436b405184aa 0x2843db8b1104ab 0xff42108b8711f6) (w 0x2843e586e485c3 0x100417086cd0dbe 0x99a170cb870f6e 0x11cc36b86e50b2a)) (q (w 0x60c5c382e10926 0x243c228843884cf 0x1b34014831f0d9e 0x18ec33a83970b0e) (w 0xcac3bf42e18146 0xb8622782e107ef 0x4440bb88530ce9 0x11cc3cd8b11080a))) (q (q (w 0x1b8c05182e10dae 0x2a5c17d42e18c76 0x2843db82e087fb 0x11063ed86b285c3) (w 0x201c3b880a107ed 0x2a0c3b143f785c2 0x42602881090d9a 0xa45f68865082d)) (q (w 0xa6c367831d0d66 0x4dc192832b0662 0x1b943c081090266 0xfd41db87a10dbe) (w 0x102c21f88fb0eee 0xc2c133861b0142 0x256a084c17707ee 0x1fac36b4137872e)))) (q (q (q (w 0xe5c0a280f30206 0x19d402884490816 0x1b342228a330212 0xc7635d88e48537) (w 0x186c0288449026d 0x1b4c084867504ce 0x60456541378536 0xede09b82e10537)) (q (w 0x1e6a083c267020d 0x19d21fac6df0a2e 0x41e1db8109020e 0x5241cb8abf07e9) (w 0x14405187b5020e 0x1b4c09b81090cea 0x4443b54107876e 0xb861708137820e))) (q (q (w 0x10fc1cb895b0f41 0x42433a805105c2 0x4de09b82670c36 0x14419489270015) (w 0x99c08381090cea 0x2cfa084c1370302 0x6ec01441378726 0xb8648b80a284cf)) (q (w 0xa21dbcb630051 0xb145b943f58a46 0x105e397802887ef 0x1cda228ccfd0051) (w 0x1eac014452d8d32 0x1d4628c83428d67 0x1f5a3b1c6330c95 0xcbc02847698a32))))) (q (q (q (q (w 0x1dde33580368ed7 0x18cc01b477f8662 0x1e1e4a786588f03 0x6fa259c46b0965) (w 0x1b3402881090bde 0x1a620dfc13d072e 0xa223c4c69b06ee 0x157c29f42938526)) (q (w 0x1e4e2af84568f1b 0x23ba3cac5170dbd 0x145c51547978abe 0xb545ac8cf08f43) (w 0x144c01442d585ae 0x1236263848c8f4b 0x18f2064c0c90e21 0x23dc38944c78f1a))) (q (q (w 0x164c01447a99082 0x1eee2b580288f6b 0xa23dfc5ab006d 0x30421c47c39126) (w 0x1f16449867f080a 0x37c02386b10871 0x2c433f84050182 0x1f1e03780288873)) (q (w 0x101c342855916a1 0xcb43e3872f135a 0x1f1621c87c50162 0x3643e28b430d61) (w 0xda21cc0b10872 0x1eb445b832d076e 0x2c406f8047003a 0x1bc1fa47c580de)))) (q (q (q (w 0xdc30085790f93 0x1f1406c83c3065a 0x93409443c38162 0xdc01485230de6) (w 0x11c193832d0f5a 0x2c4008806f01be 0x2bc2d940df8786 0x107406f80d9033a)) (q (w 0xe9206fc0b10786 0x106420e8359077e 0x24d4207835a874b 0x22dc05f81ef084a) (w 0xe940f7c01d098a 0x37c262819d003a 0x26b206fc6c50162 0x1bb417283f11122))) (q (q (w 0x27cc00743a58162 0x59c1d280d90136 0xc84058801101be 0x11cc0e7409b8872) (w 0x37e0ad807101b3 0x106020804b0265 0x2a8a025c0df1359 0xdc093804102fe)) (q (w 0x13ac02580c1065a 0x10642138af10872 0x106058809b064e 0x266c01b8a391545) (w 0xe961fc83da81bf 0x304193804101bd 0x10e404d84eb0096 0x3041d240418162)))))) (q (q (q (q (q (w 0x2c421c84eb0096 0x10604d80410736 0x11741cd83f91559 0x12c23980708097) (w 0x43c05681448097 0xc84025846701e6 0x1cbc680404b8736 0x15d421e409b806e)) (q (w 0x30419380930096 0x1041ae8439080a 0x10f2025c0b1135a 0x945a140df96be) (w 0x69406f80b10082 0x12c0d087d90346 0x304020835d004a 0x2fa020c0b1080a))) (q (q (w 0x9445b87af07de 0x1b84207404b803a 0x9445b80bf01b6 0x39c02587b7003a) (w 0x8c0f780410162 0x10405880e7004a 0x76020808b0892 0xa2011cc830051)) (q (w 0x210437340259932 0x6dc5c540418f52 0x1d2428a87448097 0x26b205fc5050117) (w 0x218a00ec0b1003a 0xb7431440df8652 0x686319868681cf 0x26b20d1c42101b5)))) (q (q (q (w 0x5e4223849311ce 0x223a058c0b101c6 0x68c00e80b100fe 0x7203fc01d065e) (w 0x116c578401d865e 0x38e1988a9e8163 0x1a320d1c5770cd5 0x50a0d2c68104ca)) (q (w 0x182401441ef986e 0xf0e47585b4874b 0xdc39785231899 0xdc3978a8c87f3) (w 0x13841088351069a 0x89419e42118dd2 0x11d40868134883b 0xfec47580c68873))) (q (q (w 0xd3c1a683de88bb 0xd341a586d487bf 0xd3c1a58436898b 0x10de28d87b4869f) (w 0x1ba433d85a307bd 0x16d625b835a87bf 0xd461a8834b0ef5 0x19ae38b857d069d)) (q (w 0x1b42362c3fb1819 0x1c8a36ac66b065a 0x1ba413980f31162 0x1bfc298822d08ca) (w 0x19ac36883fb0642 0xd6c1c98a368a63 0x17b40e28a25064e 0x19ac36883fb0c16))))) (q (q (q (q (w 0x14c420787df0bdb 0x14040f6453187f6 0xc9c1cf86e90a9e 0x11ac23787230bda) (w 0x1b4419086ff0a62 0xc9c10841ed8cd6 0x7b438e866b0da2 0x7b633586d1065a)) (q (w 0x2232108c3510e35 0xc8437f83270376 0x1b5410887210d72 0x84633586d103da) (w 0x1c6c10885790e2d 0x12ac38a421183da 0x7b436a86b9098a 0x84438f832f0cf6))) (q (q (w 0x2142108c66b0da2 0x148c19087230b2e 0xc9c37486d50d72 0x1c842b6866b0da2) (w 0x7b60f6871b0422 0xef2108c45d0761 0x6ae0d5827b0b1e 0x1c64193832f07bd)) (q (w 0x7b633586d103da 0x19ea1a8c59510a1 0xd2c1e543b1865e 0x3cc46d434b869a) (w 0x76060801d028a 0xec20f6c69103d9 0x19ac368834b00ce 0x1c5403781ec8697)))) (q (q (q (w 0x1c5c33586d10696 0xd3c38b41ed8d72 0x1b4419681ed0b7a 0x12dc14e41ed8cd6) (w 0x14241d0886901b6 0x251427b8349147a 0x8b42d4829705f2 0xc29c81d907aa)) (q (w 0x7141fd8ab9000a 0xfec2b04297877e 0x1414b841905f3 0xd2651e80c6852f) (w 0xfec54f83bf0482 0xfec1a44241852e 0x137c1aa857e852f 0x9ec2d88547024a))) (q (q (w 0xa5c026854f09ee 0xefc29c81d907f6 0x16241e9404d8482 0x1662092c3fb0572) (w 0x49415e82b90356 0x90429c83bf07f6 0x1361fd8349009a 0x9c0cb839d0b41)) (q (w 0x14440d38b1f09be 0xd8451a402787f6 0x14dc2c485a0824b 0x1341fd850b07aa) (w 0x4944aa83550357 0x15842a7804d07f6 0xbe40d5412587f6 0xc9c00481fc8357)))))))) (q (q (q (q (q (q (q (w 0x8d462d87a70b66 0x15fc579855503a6 0xfec1aa8a2506e6 0x49410784f3009a) (w 0x16920fec2f9052e 0x124c0a8815b0016 0x71c0d485690892 0xee41218483064e)) (q (w 0xd6c1da8a4106ce 0x143c02d83fb0aaa 0x13cc02681fd0356 0x2e17c8297024a) (w 0x1360d484d30ad1 0x12f402681db163d 0x6ac475800b0aaa 0x83c17c81fd06b6))) (q (q (w 0x2e1fd8297024a 0x51a026c5870e09 0x167412241259936 0x6ae196803700de) (w 0x26941cc80d7176d 0x71e18f871281af 0x27f20edc32d13a5 0x18438941fd82ca)) (q (w 0x18609e816519ce 0x4862338a710241 0x18fc30f81630cf1 0x1dcc133420f85ca) (w 0xd7435480a2846b 0x90e1fd85988483 0x1a32122c32b0fc1 0x5ac0b2866f0216)))) (q (q (q (w 0x4c3ac410b82b6 0xd6c2c283dd083e 0x320c3fa84930e66 0x11cc5ed89310c12) (w 0x1a340b1863100c2 0x113c0ad86af064a 0x7b408587130e86 0x4c1928ce68027)) (q (w 0x914009c10b0e26 0x1a340b281c680c3 0x4e00987e100c2 0x1ccc3b085c10eb1) (w 0x87c292872f0a46 0x42e005859e80c3 0x1b7c3b28bdf0ded 0x1a4a0e3c7670e1a))) (q (q (w 0x12d436f4245843e 0x228c014841d0292 0xcac343427b866a 0x51214bc64b02ca) (w 0xae60f681491842 0x1f6215ec5790959 0x15ec04985830c16 0x1df217cc5790ae6)) (q (w 0x33a448d43498652 0x185c39e434b8d0e 0xc8c4d3870c869b 0x43433481150d0e) (w 0x47437b82751a1a 0x3cc1a6434f8dbe 0x1c3443f83558d0e 0x2daa1b9c10d022a))))) (q (q (q (q (w 0x3cc35f875b192e 0x43408e85430dee 0x15d439e43a1806e 0xef6112881a8763) (w 0x6ac1d880291552 0x19a437b868701e6 0x1c3443f811d0a86 0xdcc36f810d022a)) (q (w 0xa21b9c0370742 0x1df408e8cd918be 0x343401443a1865a 0x1b7c08a835487ab) (w 0x17bc31543558742 0x19a43438d0302be 0x45408683550743 0xf7e61d873c86ab))) (q (q (w 0x3cc35f8863065a 0x10661aa81150d0e 0xf7a20fc32d069d 0x3cc20f83730642) (w 0x10641aa81150d0e 0x10662bb83d487bf 0x4341d083df0051 0xd5435f81f1022a)) (q (w 0x15f439e441f8166 0xc8436f841f0907 0x47419086df0832 0x45408683a107be) (w 0x7c424180288833 0xcb41a786df0d7e 0xd54059841906e6 0x45408683a107be)))) (q (q (q (w 0x20e464b80368167 0xd84268830705ea 0xe8c217835b0ece 0x11941f48cbb07f6) (w 0xa0c30583cf08d2 0x16dc0598009082a 0xec4190870d0dee 0x158a086c4830dbe)) (q (w 0xc1c2ae85b70966 0x105414183e90ece 0x45637b83210e1a 0x45417ac4830dbd) (w 0x33640868ad10762 0xc9c17a410d827a 0x1a1c0cf8528822b 0xb7a086c115021a))) (q (q (w 0xe844a74115986e 0xe8462542f58cd2 0x1a1c37b84730cd2 0x1054059834f88ca) (w 0x344c61b43558e7a 0xcc401b85eb10c6 0xd540868c5f0052 0xfa4183870286ab)) (q (w 0x105419082830e1a 0xd5436f43738ece 0x1bdc62f837286ab 0xd54059846508d6) (w 0x110c3254355882a 0xc7c1a9870d03fa 0x1cb421786870602 0xa1419584f5006e)))))) (q (q (q (q (q (w 0x11941e7832911b6 0x108c11683270dbe 0x10542348355000a 0x13ba0fec0090166) (w 0xc040f283290bd6 0x11141a94285892a 0xfa4217835b050a 0x8b40fe875b00b2)) (q (w 0x11941c083550846 0x2400283cf08d2 0x1dda02cc4150166 0x7f6686810d065a) (w 0x271c3b3428580b2 0x1bdc33483310d0e 0x5cc54286868603 0x18ac1be815b0602))) (q (q (w 0x5ce36f872d000a 0x56c0bf894f0cd1 0xb421c82f482ff 0x2bc054817f01e2) (w 0x34434380050012 0x9cc0b983310d0e 0x1400480af0152 0x6a414986df0dee)) (q (w 0x1ddc02c82890522 0x164686810d050a 0x4343bb402d8e7a 0x1c32054c0591a1a) (w 0xf8c05483231526 0x1cf4139810d0dbe 0xcb4016c02d0c96 0x2a404a80368153)))) (q (q (q (w 0x3434086802d0642 0xcb43df402d80b2 0x25646d875b0dee 0x2a63ad85ab0ded) (w 0x1b7a0b9c2f50d0d 0xcc439e8095069e 0x236c08680a9006e 0xb605b80b3005a)) (q (w 0x32fa04ac52505f5 0x34340868009143a 0x1d6a054c40500b2 0xdc37b810d0b56) (w 0x5fc05488da82ff 0x16437b82750166 0x245c02780728153 0x5fe19886870e7a))) (q (q (w 0x18ac0bf83410c95 0x1cf4198868701a2 0x2c5456d87ae82ff 0xe8448b428580ee) (w 0x1cf40bfc17f08e6 0x104414283310d0e 0x116c55642858166 0xde40d784c08513)) (q (w 0xd6c1b083d90566 0x1ebc1448467071a 0xa1402d8b15084a 0x3442088059021a) (w 0x1cf405983310d0e 0x2dc0f8810d0052 0x6be22980b3162a 0xa1613a83290ded))))) (q (q (q (q (w 0x16c0d7832d0dbe 0xa1402c428980b2 0x1b7a0d7c453035e 0x6bc03b832d02fe) (w 0x1cf419886870512 0x6be0f8875482ff 0x240028085162a 0x5fc05b810d0166)) (q (w 0x302458a42858656 0x2de05b81af0513 0x2dc1d0847b052d 0xc7c386832b0d0e) (w 0x1cf4055810d0166 0xa1419386df02fe 0xcbc05486de8157 0x2a205bc0ab02fe))) (q (q (w 0x4ea054c0ab02fe 0x6be0bf8037016e 0x212142c317006d 0x2e641428b15016e) (w 0xdc0598009000a 0x6bc05586f702fe 0xc8405486de816f 0x4343aa40a9816e)) (q (w 0x2ac686817f016f 0x2b4419f41af80b2 0x127c1b08a3b0742 0x32fc492805b00ea) (w 0xf9c0d78399162a 0x10440bf80ab0152 0x2a602c80b30012 0x236c02c8277016d)))) (q (q (q (w 0xcc4055c0b30152 0x25b423a8464816f 0x228c01488db0f5e 0x109413b8b730542) (w 0x43406086f711b6 0x30605980a900b2 0x192c0bfc2c31309 0x1c3406080b90176)) (q (w 0x2dc34386f700b2 0xc8c05980a9005a 0x2b441a5402d8156 0xe84568834c8173) (w 0x114c05b8687005a 0x236c3aa83290156 0x16405980a904ee 0x341402c402d821a))) (q (q (w 0x1cb408680950052 0x4341ea4095805a 0xda2054c059012a 0xb40fe40ab8912) (w 0x119a05bc059012a 0x4cc10b80550c32 0x2ec0c08473026a 0x25437b80b302e6)) (q (w 0x614248870c8183 0x2e436f82751286 0x1b7c06880c10c96 0x1bdc08680b3016e) (w 0x1cf43438059012a 0xb408a80a880b3 0x2c3be405980b2 0x1d9c132809590c6))))))) (q (q (q (w 0x15f402c87490662 0xcac68c40a98dbe 0xdc02c8c370052 0x56455e80e28167) (w 0x1bdc55b8179092a 0xa43ad877d0656 0x2400286990b92 0x15f406980590e92)) (q (w 0x2de01b873d0dbe 0x2cc05b80a90e79 0xcc436f873d0afa 0x2ce4c087668153) (w 0xa2054c32f0151 0x2de2be80591a32 0x1df443189490d7d 0x1bdc02c8749016e))) (w 0x44c19887670e7a 0x2a40828669000a 0x54c32f0dbe 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(3,119854687215726),(5,129208120197234),(6,113811332997265),(7,657604719695413264),(8,932345737978658880),(9,68177975582745),(11,55011732994509641951207453),(12,136351656657006),(13,121509457936414),(14,71032472508609487110930463),(16,8670956108524597166144),(17,128655343665262),(18,1053929182143037470),(19,337599989632957480938758012656420830462066),(20,8188248174),(21,932333094064758919),(22,1080984320984899696),(23,900811744359817350),(24,531481386717667350),(25,1117019163639890030),(26,1360489752121910333479434318603987711279972369),(27,1425454),(31,7489927596308710514775),(32,105565599793213),(34,65894058065251029718654998),(35,136903090692231),(37,3800421123141765816351),(38,8043645172144388177979),(39,120960172171417),(40,12214255649),(41,475416732267682800230327599136),(42,86321931624589),(43,132507057873049),(44,131956093378672),(48,75264524421377503683010607),(52,8633787878807192477722),(54,105565599522880),(55,13893034107),(56,7637776292119451017247),(57,8855301933380123099169),(62,8892195420977785741343),(63,14161666199),(67,1121525515335147634),(68,6715326495142204596306),(69,1080990369036755034),(70,4243165518152532975647),(72,9150287690829002579996),(73,1523798),(74,1080983769014222959),(76,132505044336782),(77,8633859932003519160335),(79,30242472477686442374165415390542512145),(80,12214722614),(81,1491030),(83,9187564043223428407410),(84,1080951332012187760),(85,824202164665835542),(86,864778000343646241),(87,98416425255046),(88,121510196502674),(89,8854941608570589167645),(94,8043645194136902647841),(95,594280740134890721262868619286),(97,12214788151),(99,129208120082546),(100,9150666053126252814400),(101,117570471175457090184601610),(107,8855495625552529318023),(108,986402128586317977),(109,14228791503),(110,1035941174194331672),(111,131957100339311),(112,562999986703556637),(114,132505043935377),(115,8633724811920540033040),(117,1121498572333203472),(118,136904633532440),(119,47758325767878492989693980),(123,409845160357371926),(131,102266796482614),(132,12215099446),(133,127008223748210),(136,120409073909917),(139,1117021362663121002),(141,7084387480707046834209),(144,66499000662538279307149450),(145,67078128787503),(146,510087517065621115426339807258),(147,8043618171432110120982),(148,8486484126802800762927),(150,1085494517682487497),(151,55011880825167410387869727),(152,69521278119891482815455264),(155,8670960626971792859293),(156,824225809937866817),(157,8855148803294063091727),(160,78617229123610),(161,1581102),(162,17594266632214),(163,17594266632206),(164,17594266599438),(165,17044175241230),(166,67078330368055),(167,531472589483597849),(169,86871687438366),(170,132505044336838),(171,7489941093911238008861),(180,211686776753012753),(186,614087779435502952667635114014),(189,120960507437201),(191,4243043903368260214809),(200,9150296712871999447073),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,974903),(208,8855148791199837839390),(209,8855364963981750362159),(210,981871588105109534),(213,56221802674417212552634394),(214,194621209395299),(216,539804123670856209171780730911),(218,16711917725),(220,10847144907794660253702),(221,16711630971),(223,66195551632394933783224343),(224,126457729998987),(225,1040455772629491847),(227,74962256118055784667807776),(228,995409880751382726),(229,8634062631926278717554),(230,1085481322133446801),(231,120960171901081),(234,67078129041473),(235,9187564044875917402320),(237,824202164665835546),(238,127006882013353),(239,7084261378817767251998),(241,292766964282286097),(244,9187564043223227007144),(245,563014832191299643),(246,67),(247,131955221340271),(248,15704932475),(249,8855419042361449373723),(250,864756007023673403),(251,1058466322915647630),(252,1058470171138973835),(253,1058470170803527819),(255,136355146326136),(256,304567404733485990960005644319),(257,8633941019887026421824),(258,292766964819157017),(260,1058470171944542347),(261,819738697212878862),(262,72541969292395322546577434),(263,864778000075456545),(264,1085496718316494962),(265,1085481871150940305),(266,68727396483131),(268,132505044123808),(269,113813010899089),(270,864778000342982686),(273,34760712756848120325087279),(278,124258908258418),(279,12281446446),(280,8892389103253648261258),(281,7600923335263932129311),(282,9187559539075588767862),(283,9187577556224219463794),(284,71335294263840300300902575),(285,114363102134414),(286,100067437764751),(287,4353823459647710224415),(288,109413621227551),(289,9150643533478043730034),(290,1080990362594361391),(294,38219726835336763110071001809206763552),(295,4766908538978287230469930816168050),(298,981884782244642870),(299,74962034730071763123617905),(300,211686226594545681),(302,1085466478256726191),(303,1121528812326428718),(304,40047212626786383767648961849900335248),(306,68727396483163),(307,136901680873582),(308,128653062004760),(309,128656685883470),(310,475423984568077760959764234271),(316,277331515939561726010775109666),(317,41210936098284319352232472753111040031),(318,102816485367922),(319,1053968765031506022),(320,102265185591326),(321,100617327632498),(323,837769598330101906),(324,581898014790398278840720031775),(325,837768498751094899),(326,126456052007022),(327,2312442301262406305528384630046738),(330,136903963189393),(332,1062978718636040331),(333,13892821145),(334,1117024664621293736),(335,1116998272919207993),(337,8486367044206531452959),(338,1121523863517569138),(339,121509995208846),(340,67077591982135),(341,3357663238224448061471),(342,1085495067438227601),(346,1121528814138679501),(347,9187582057624823603383),(348,122407096755090495409217558),(349,132505849299097),(350,4058752127208774098982),(352,72544183234994530919088192),(355,544992183451983894),(360,136905372688544),(362,9187518993483393589420),(365,68727396507755),(366,67078129016879),(367,1302574),(368,819685370898931726),(369,711647911263723535),(370,711652313672458273),(372,842216563175317526),(376,106115086336030),(377,136903090479249),(380,8338914685510407348327),(381,1531950),(382,100612898152512),(383,116562125734030),(385,4612203968122623287322),(386,4243043903368260198426),(388,16711917787),(389,136903157612701),(391,563016478237302816),(394,67078129066063),(396,9150643533480057020530),(397,12281831503),(398,136903090774173),(411,1121501870935998497),(412,35738154893344),(413,34156102363165156679475231),(414,35737886392352),(416,139625333820366862),(417,67077927714871),(418,4612235507614672707613),(419,85214298890262),(420,131956831903855),(424,864759855851618395),(433,4464575984431777832985),(434,1646745),(436,1499182),(437,8486484160890346070048),(438,128108541304966),(439,66499000698567076326113426),(442,64878904459323),(443,129207314800844),(447,1085482419764977679),(449,121510666248348),(451,113257952796750),(452,9150449851753615007760),(453,12175328519691929477130),(456,136905372819688),(458,563016481593237611),(459,100066162573335),(464,8855423530570867408929),(466,102262501171310),(470,1121496920247615591),(472,131949382230128),(473,119856968982552),(475,1053968764830138415),(477,1085495067438080145),(478,4095469951327802753039),(479,1058472919313989746),(481,1085496717980836020),(482,1085496717980950733),(483,12214755382),(484,1035941172181123119),(485,495439394686681102),(486,8043645194137707954209),(489,134155586650226),(497,8855256894083166822423),(500,134154512908402),(501,4243142982560129671199),(502,9150449851754554531870),(506,67078128984111),(507,4464630015532946874390),(508,783713204232380446),(509,129208120270962),(510,842208866526740497),(511,1085494517279613073),(515,1671321),(517,2040012),(518,1058466873409265803),(519,120410819158130),(521,117112149532786),(522,120410684416114),(523,95665699864683),(525,9329139827),(526,4095469949128779497487),(529,842271545871089778),(530,15705333875),(532,132506722214088),(533,475425196925401661345327464598),(534,134705409581170),(536,981870488995717147),(537,475416732267682800230327386141),(538,7600923336368410181665),(539,68727396458599),(541,64877025083414),(542,531472590289027094),(544,100059182383134),(545,16711778457),(549,66499000698512643587309599),(552,8634112156673135001658),(554,986399379404505203),(555,66528373276728),(556,549489187821797402),(558,1085496718316396658),(572,121509928059022),(573,707149814161375377),(575,7674777843014132523095),(576,995405479415799838),(577,131949382205495),(578,131957100494959),(579,8671010166567827783815),(580,355810211233259542),(581,7674777888649368551563),(582,1049405241550602296),(583,69520835334965726346870798),(584,4353724365611158724633),(587,120960507445393),(588,579403693870284048920748474382),(589,563017030879117372),(590,15705358563),(591,15436898419),(592,563017031416119356),(593,544971292731129894),(594,824220858578337824),(596,35969601890166022993207310),(597,1121528813803233487),(599,36574175502955779451183151),(600,35667370426252419142180911),(604,4538444013425616412704),(605,508942495779127313),(607,1121528813870399694),(609,563013732813996092),(611,460559638407537835381170323511),(618,9150449853955188408377),(619,102264246067216),(620,1085494518957547689),(621,927828394320977935),(622,74962293200719307437891726),(626,3357699264821437128733),(627,136905372819687),(628,66528171901019),(629,86871620378763),(630,85221747982367),(635,1058470170803470504),(636,1053947878404218944),(637,112162401140759),(641,105561103163456),(642,409860003831472150),(646,9187564032779678744752),(647,1067469673812541582),(660,131952066560054),(661,864778000343892001),(662,119854485848119),(663,1116998268691046464),(665,1017933926604423282),(667,9150643533480191475826),(668,1058473471284658290),(669,72544183117882244614504478),(671,544999332425162777),(672,4169256924873861881881),(673,8855301948774091194429),(674,37783322706010695080042525),(675,124259109585010),(677,4280162600086766542898),(680,562985691509096480),(681,74960263545351978336100366),(683,986399381619105906),(684,129207314784371),(685,63229301415995),(688,15168348274),(689,990912325082046578),(690,292764215570333721),(691,8375353294700285845542),(704,292766414593564689),(706,1058472919851171954),(707,64878568759355),(709,711654513233231905),(710,508963937866612783),(717,63229301317719),(719,15705260155),(720,8671014676764458287218),(722,1058472916629209118),(723,1080930438875078768),(724,8338874179505261527154),(725,64878367170607),(726,282270278373146871828672757766),(727,63229100089403),(728,1121520564311597170),(729,1017933374499733618),(730,1121531011081502834),(733,4243142982560129671193),(735,67078330392679),(736,616566986015761318276620468338),(737,120410416455795),(738,1058472919582457970),(739,990912327095312498),(740,63229099958319),(741,927828392308236318),(742,569514683359254693258908262431),(743,9150449851752139046976),(744,414381199000559647),(745,1035941727305842822),(746,14315123789751604543522),(747,932341340871794833),(748,14942159955973048975366),(749,15089733908562725388294),(751,74960116142554318387806238),(752,563017031550378087),(753,213862662881379),(754,14832853145),(755,1080992565912526906),(757,1080988716816547951),(759,14698094737),(760,16643973235),(761,15436013683),(762,136354877857907),(763,711649014735487006),(764,16174973137),(766,8043712749231832006801),(767,8670987639219748421766),(768,1035908187906162790),(769,1080944184179867760),(772,12483256435),(773,1017933924591100018),(774,1116972981198831736),(775,1116972981198831730),(779,391843406298734618),(785,986402128183541899),(790,837756400364838942),(793,67078129066031),(795,16644677784),(796,4169446081556575019022),(801,581898014790542441863391010931),(806,136351656632435),(810,414381198463688735),(811,1117005965138223182),(816,981883686357368946),(824,292764215570325529),(825,1058432781837066270),(836,68727396458543),(839,1085496168560591049),(840,67077927714903),(841,1080990366084055158),(843,837749804301860922),(844,14630740083),(845,15704481907),(846,517964540790104090),(847,83571139043352),(848,1053968770467840118),(849,136351925067834),(850,1121520566325100658),(851,391845605254864921),(853,1058432781971808286),(854,119854485848151),(856,136350046019614),(857,1053962172055339118),(858,1080993118353596618),(859,9187537018878160076914),(861,16711819471),(862,4169428061659701960721),(863,1058472916428152946),(864,136905372786861),(865,4868238873582969729425642809983007),(866,71032915284523648158122098),(867,1053968770467315830),(868,1053955574717079606),(869,78617161973782),(876,1080990368231538806),(886,864778000343957537),(892,1080992567254794358),(899,8486430120990936580160),(903,1053955574985515066),(914,1116992771334234222),(916,1085494518957334697),(917,1053955570690605103),(919,11677851755),(922,136354072551514),(923,8188182583),(924,1080992568060010586),(925,1080992565644091446),(927,508950193299922958),(928,517974437200093243),(933,126456320450662),(936,549502384041549871),(938,1080992565107310710),(942,1067421839351775292),(945,8855121769602073616408),(948,106110456291358),(949,10670751777),(951,74962256289203564012945438),(952,14698143901),(953,131956832059503),(954,1035906536960811024),(956,113813011112078),(958,131956831797359),(959,1080977170937888886),(960,95665699864689),(961,102265051373596),(962,1121528813198770333),(963,55011880442358691805782038),(964,113813144690803),(965,75264524655623515695136942),(966,4612231017210057252889),(967,129207314817231),(968,1080990367291924544),(969,563016481794580536),(970,1080963973576777782),(971,37783396492986990186684471),(972,1058466873409683663),(973,837769594168786998),(974,120410483523744),(975,9150422813657874776121),(976,4612217505311126724667),(977,4464621008333423632416),(978,67078129066091),(979,8560329705972183711912),(981,128657491705979),(982,16644882551),(983,131957100691567),(984,409860003831472142),(985,74962034874232586770841752),(986,68727396483179),(987,16644489335),(988,136354878374007),(989,67078330409070),(990,579412159856348615777823473678),(992,113812742217870),(993,1035914783901990942),(995,113811735363694),(996,932345736099323951),(997,563014832191553595),(998,247715573772001294),(1000,1117025214175879373),(1001,120960977207450),(1002,63227757641750),(1003,12952387614),(1007,1058470172011749515),(1008,14631256187),(1009,80273610948732),(1010,864771402066083904),(1011,463901001544753174),(1012,121510733422799),(1014,132505916407953),(1015,954878032853188672),(1017,3357573164031870754841),(1018,14765596832),(1019,72846488431801645016768544),(1020,16644014199),(1021,105565331054656),(1022,100066162303006),(1024,12214829175),(1027,12215066743),(1028,1116992773750186014),(1029,1080977170870689822),(1030,990912328437547147),(1034,1116998272918937664),(1037,35738154827808),(1039,114907287519310),(1041,136904634491087),(1045,1080993112984207494),(1047,7822356349788219818144),(1049,1058466323184050376),(1050,128655075270710),(1051,1080992564033478686),(1053,1035941174596984862),(1054,1053955573106466846),(1059,9150296712868308394014),(1060,1053928081825734717),(1061,927847083804196911),(1062,927847088032440384),(1063,1053955575388168256),(1064,105561304514670),(1065,544983389170819097),(1067,614084151772451754113384202270),(1071,8486340030308973068315),(1072,4169428079254035619857),(1073,131957100232815),(1075,279807698286494396312000520223),(1076,1040445877024571527),(1077,562985691307573277),(1078,1085496718383489169),(1081,569508638951760779115179466784),(1083,517946946456313882),(1084,8043618185727237677083),(1085,211686776753045521),(1087,8855148809891133005857),(1088,4353949547791886106646),(1089,1035941176878686272),(1091,1116979576859156510),(1092,9150639008432972570679),(1093,14765203601),(1094,549504033309073455),(1096,120410483171473),(1099,644075223075119142),(1100,770182610516664346),(1101,8043708259925788049435),(1102,1035947774887977050),(1103,119859653337152),(1104,1117019164310954048),(1105,9150666030035837517881),(1106,1116976274834137143),(1107,544759810032956857159256596522),(1108,9150639005139001606187),(1109,409875396927135769),(1110,4353895502947090292758),(1113,132505379938511),(1115,1058466322848465038),(1117,1035930181091385402),(1118,47758325821928834941206558),(1120,8855364983772758269967),(1123,4464643520833666670617),(1124,4353949547791953354774),(1127,131952066560058),(1128,1085497268072161425),(1129,1117019165250486383),(1132,132505916833952),(1133,1058466323049865370),(1134,1035941176207663182),(1137,1080943079768596527),(1139,14832853192),(1140,8855491084563197640734),(1141,1085496717980852429),(1142,1080990366620901488),(1143,4280162589091381600311),(1145,131956831387759),(1149,1810641),(1150,936862535503962271),(1152,114362632364189),(1155,7600923336367873310753),(1156,102266796204086),(1158,131956026073200),(1161,6419876808651683659807),(1162,37783433413509929845137437),(1163,391843406298734606),(1166,13826056343),(1171,6715398548333900587023),(1172,391830761847865369),(1174,124807925784691),(1175,355820106770759697),(1177,102264782938136),(1178,127007620407462),(1180,113262180917326),(1181,864776898683871263),(1182,544971293066715168),(1184,1121528813870252208),(1185,120407261946010),(1186,98968060395688),(1187,1085496168627806416),(1189,1117013668095328408),(1191,265729972281516054),(1192,1035933475599663168),(1198,71032730754029767500349595),(1200,126458467934310),(1203,1085494518957400233),(1204,9150512907648506642489),(1207,127558852821198),(1211,517963990765592601),(1212,12281847919),(1216,562999985160208413),(1217,52594213716480966937100422),(1220,37783433278374451018612767),(1223,132505044336775),(1224,14295892128),(1226,1035942277397692616),(1228,120960171901073),(1229,932356186829086859),(1230,132506856513737),(1231,9150404801458388541468),(1232,136901411725335),(1236,1058472370229600461),(1239,1121523315976364201),(1244,1121528813870244013),(1251,562982392370028573),(1253,1085496168560697501),(1254,1058466323251216591),(1255,8255332438),(1256,8486213898726973644817),(1258,7600878300365559554063),(1259,1121528814205984976),(1262,136349106495504),(1264,8634058125577939419334),(1266,562985691509030944),(1269,986403230916870298),(1272,68727597850680),(1273,10537345169),(1275,13758603409),(1278,2914833287466285522969),(1279,7637771781922016583734),(1281,927841586246377526),(1283,72543149586752627638919200),(1284,704545),(1286,4169256924873861890073),(1287,4612230989720387518496),(1288,4612230989720387321881),(1289,391830761847857166),(1290,1117021364273741935),(1291,3837386685927263756335),(1293,698105774689484831),(1295,563016481593065532),(1298,127008761258150),(1303,126457797533898),(1307,8670987639222433071242),(1310,129207784546474),(1313,1040445877025063113),(1315,47834259185695),(1316,128656685891695),(1318,1058460275534078091),(1321,1085496168627699915),(1325,3357699267022003896351),(1326,1040445326933483655),(1327,1040455772629557383),(1328,1044962121035997319),(1330,414381198463688730),(1333,1121530463137489065),(1335,63228026216470),(1336,120960977551507),(1342,409845160357371918),(1343,1040448076048335047),(1344,563014832191529019),(1349,69823804902845401987997718),(1352,62266764043590907841478678),(1355,292759816382890001),(1356,4390716941745265041422),(1358,309520676490623888115099762719),(1359,8523413684433464967302),(1361,65893320006336896987029526),(1362,7489927593560938135594),(1363,4612194960922563051549),(1364,265729972281516046),(1366,986402131404865678),(1367,1058470171944542378),(1368,8855274904080005603375),(1372,127008760782983),(1373,4169459592354651783182),(1375,16174522521),(1377,1121528813870399654),(1380,4501523517975896342554),(1381,113810192179353),(1383,7600896314770914394139),(1384,8855274911783164182555),(1386,119858982215770),(1388,72846488431799445993488416),(1394,1085496168627437740),(1395,8523328107792261324935),(1398,1035941176878358592),(1401,132506722140336),(1404,1085495067773624465),(1405,1085496717980590253),(1406,1058466873409249419),(1415,1058466322848276625),(1418,1058466322848104590),(1422,515045623493308057539496787994),(1423,9150666051479267508390),(1424,869283249371987984),(1425,1117019159747502185),(1426,8707921672960638042284),(1431,4612231017210325721117),(1436,136903896195275),(1437,126457730384033),(1438,4612194984015260246045),(1440,711652309847171095),(1448,1040418382992457758),(1449,1040418383730794526),(1450,70728875539728028401917966),(1451,132505916399761),(1454,1053941280395296874),(1456,8486430115490425069607),(1457,128658296397871),(1458,981871590654828571),(1464,83566574952471),(1465,517946396499173398),(1466,8633913996085943459883),(1467,539798078008911648115460005920),(1469,837756402310529047),(1472,1117024664419237999),(1475,16711393425),(1480,355810761995763743),(1484,1080969473349263407),(1485,128656685785135),(1486,132505916383377),(1487,8486213926217247629345),(1488,463918595744325646),(1491,644064778452729887),(1494,6715173337014974275610),(1496,1040445877024596103),(1498,1058466873409659027),(1499,1058466322915647623),(1502,797205857883873312),(1503,1085496717511090311),(1504,1121530463808970936),(1505,16645005492),(1506,725148263845945392),(1509,616566985978863333128657305807),(1513,55011733134119581199417375),(1517,120960172171409),(1519,4612230989720387510304),(1520,120409476538522),(1522,126458535731405),(1524,544971292731113504),(1526,355820107844632593),(1527,136905372696736),(1530,4612194960923368480800),(1531,132506722099376),(1532,806192165813674015),(1536,132505111232672),(1542,8670987648569691291822),(1544,129206173704365),(1546,131957099815024),(1549,9187527987483609186358),(1550,1121528812259319953),(1551,126457662529583),(1554,15436529783),(1556,8486430117692468551751),(1557,1085496717980688557),(1559,463901001410535438),(1561,510089331340244634863277563936),(1563,131955220668463),(1567,8855419025868774957083),(1571,510079054068505587746496315423),(1572,539799891397330277704535564320),(1573,3209999211442194341917),(1575,1058445978594369566),(1577,539804123892523433959388209184),(1578,981884780364947479),(1579,386280816944244037240253308944),(1580,644064776640782365),(1583,131953878589552),(1586,3947895998188370518033),(1587,1085494517749383337),(1588,508942496047685664),(1591,1117019162029252638),(1592,981886983012835344),(1595,864793391291850816),(1600,126456051982451),(1601,15704998011),(1603,1117012566570098778),(1605,1053944577990287390),(1607,128655343722619),(1609,981886981669904411),(1610,1053944579600900150),(1611,8855491099955487432747),(1612,128653464657950),(1613,7600896314764337471503),(1617,1116994974384054330),(1618,119856432111632),(1620,136353267245134),(1621,981886983549706264),(1622,1117024661198004336),(1623,981886985562972214),(1624,9150269673130078494743),(1625,3210089279036695240729),(1627,1117007070220255384),(1629,136355548946544),(1630,3209945155602215018513),(1634,1117019163908300858),(1637,1117024656970113136),(1639,981897980947685454),(1640,1085496168560468137),(1642,1040455771018895529),(1643,86869405491230),(1645,126454307151900),(1648,8043618171438351753274),(1649,8043492068451037167649),(1650,1080990366889271354),(1658,128658296504431),(1659,126457662636143),(1661,1058472370162229387),(1662,1053968769125048378),(1663,1053968771272532058),(1666,131949650665584),(1669,128658297176175),(1671,1116994970424639603),(1672,4464621008332886638617),(1675,981890284366291008),(1676,1080983769819603056),(1678,1053968769527701568),(1679,8634112134683976319087),(1681,1035941176476033082),(1682,1053968767246000158),(1686,7600896314768699547663),(1687,995407124186488863),(1694,116562125734023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de02c83310129 0xf8c02c8a6f0e91 0x1cf405b80a9065e 0x1643a485a30e6e) (w 0x2a6467832f0dbe 0x120c02c890d0051 0x3402a8096816f 0x2c242405587e2)) (q (w 0x2c06f40b98ee6 0xa9c5ed40c18692 0x58c386862b07e2 0x1d2432587f302ca) (w 0x2dc06086f70172 0x30602c80a90d0e 0x3040e788fb054d 0x30602c80b70172))) (q (q (w 0x2b2c3258b710681 0x30402d80770c56 0x16405b80b9012a 0x1cf205bc0a90d0e) (w 0xc8438681651252 0x2dc36f832703e6 0x192c02c80a90d0e 0x17c565872c8183)) (q (w 0x27cc37b862b0f62 0x1a1c02c8749064e 0x30405b86df0152 0x27cc223802e80bf) (w 0xa0c00280f1057e 0x11ea017c0d50176 0x2a403983e9016a 0xa0c190805f0176)))) (q (q (q (w 0x17e06080b70dbe 0xbc02f82d31785 0xb6406080b70dbe 0x2dc36f80c1005e) (w 0x1bdc1838204805f 0x2d643d836880bf 0x7cc31580a90d0e 0x56c02c80a90d0e)) (q (w 0x2de193802f0306 0x18ac0c283fd0e19 0x2dc36f8b710306 0x2a4343802f0302) (w 0x2ec3f986f68177 0x60432580b70dbe 0x1643a4802f02b6 0x832017c0a90d0e))) (q (q (w 0xec401740b7865a 0x30654e83688177 0x1d2405486870176 0xc8438686f700b2) (w 0x1ca05dc767064e 0x34e0b2864b13e6 0x1c3405486870176 0x291c34340bb8642)) (q (w 0x102405d86df0152 0x1cf402c8749005e 0x1d24537873c805f 0x34439e40bb80b2) (w 0x2ee05486870176 0x11b454e85450ba1 0x1a1c3a483690dee 0x1c343b3887f0cd2))))) (q (q (q (q (w 0xc9c02c80a90642 0x35601780bb0dbe 0x1a1c0178c3f0169 0x1b7a05ac0590152) (w 0x18ac0af80b509ca 0x19a43a4873d1116 0x1640548687005e 0x2e462c82a6816b)) (q (w 0x23ec65d890d0052 0x2b433487490892 0xbc054868700b2 0x25205ac0d5016a) (w 0x18ac01480b90bae 0x15f4486861702be 0x2d419081890dbe 0xbc61f86690e7a))) (q (q (w 0x35402c80a90d0e 0x1d24455873c816b 0x192c02c86870cd2 0xbe05a80a9005e) (w 0x1762000c1ed0001 0x7b42ed40a983da 0x32e0f680ca816b 0x1a4a06fc1ed0b59)) (q (w 0xb9c04940e391da 0x41619481cc81e3 0x53a038c13d00e1 0x15f4159410d8ade) (w 0x4563c28bee8227 0x3c209ac57705b9 0x145425740f18262 0x53e2b780288263)))) (q (q (q (w 0x56603786910e79 0x6a40f0828b057d 0x7145308bb7053a 0x11c196877d10c6) (w 0x1d24193802d02b2 0x1df467d87ae82b3 0x150c1de814682e7 0x1a1c079810f10fe)) (q (w 0xcb41978455006e 0xe6c19383210e1a 0x1d2401681590c06 0x10c1cd82fe82b3) (w 0x2aa432e41af881e 0xfd433241cd8dce 0x15e401441cf99b6 0x73c55486f30a46))) (q (q (w 0xfe43e141cf8126 0x73e01b80ad039e 0x73c0f0c3610915 0x239c311805b00f6) (w 0x119c207847301b6 0x1bc190839b08d2 0xdba0f6c32f064e 0x43c02181af08f2)) (q (w 0x24193832f03da 0x15d404941af8736 0x1f603e852a83db 0x7f6318887b0d19) (w 0x2422a80430131 0x562106c1af0736 0x1a1c0148863003a 0x1bc22781ed111a)))))) (q (q (q (q (q (w 0xdc08c820d035e 0xbf43e5401d865a 0x1c3437387130a06 0xc8410681af003a) (w 0xfc40068096803b 0x740ad852b0dda 0xc84021803d0232 0x11241ca868a803b)) (q (w 0xe84376868d0d0a 0x1c41908b15065e 0x1ac03c852a807b 0x8340d78321007a) (w 0x1a1c66b888c807b 0x7b444640978cf2 0xc840e681af00de 0x19a42c0862a82b3))) (q (q (w 0x25c0ac870d0dee 0x1e403d80371732 0x6bc037805b00d6 0xc8400e803d041a) (w 0x25e3488092807b 0x7600e803d0c45 0x6bc1cd800908a9 0x26193801d021e)) (q (w 0x1bb200ec5f50051 0xf60ad852b0bae 0x15d401486170e75 0x118420785750a76) (w 0x26447380db1906 0x2405183d70ef2 0x47c079839b00f6 0x43c08c8323007a)))) (q (q (q (w 0x14d4608851082b3 0x171449683b50492 0x266c0ac820909fa 0xe6c03d85d307ae) (w 0x2202001c0030092 0x34439d415981a2 0x144c33341af906e 0x1ec0018aac839b)) (q (w 0x2f7c3af40038736 0x1d8436e870b0dea 0xc74213894a80f7 0x11cc10784630266) (w 0xec035839b01b2 0xee0ad862300f2 0x3662c585e5009d 0x1e4035803b0a56))) (q (q (w 0x1fa40f0403b8c46 0x5d2099c00311ce 0x111c22283970292 0x16c00180370146) (w 0x203409988e70076 0xee31180790012 0xea03cc6890d09 0x322c01441338382)) (q (w 0x10c1cd809882eb 0x18241a141c18076 0xe8428c811f03c3 0xdc08781190382) (w 0x2401d80510006 0x2b41f880d88383 0x10c1eb8119021e 0x3660e0839b0076))))) (q (q (q (q (w 0x143c2a684051399 0x1a1410484fd092a 0xdc316813504ea 0x1ff433a80490006) (w 0x19dc021839b0012 0x43e01d811f0232 0x43c2e283f902e9 0x12400180090ffa)) (q (w 0xec0998119023e 0x36450d40498736 0xec00480a30092 0xfc44938146821f) (w 0xf5c06c8049021e 0xc01d80f30086 0x2d8a001c39b0012 0x17fa004c037181a))) (q (q (w 0xc0ce8003176a 0xa64118403b94e2 0x1632021c3e50a0e 0x207c11d40498952) (w 0x5e415d40d98782 0x47e3d68028821f 0xa2099c0530df9 0xcec01b413586d6)) (q (w 0x5e641d802882eb 0x2b3a0e0cd230051 0x21fa104c85f0a42 0x34e386868701a6) (w 0x7cc106c6170125 0x1cc4164864083e7 0x8c62928142842f 0x2edc124c3990075)))) (q (q (q (w 0x147c320864904ef 0x149416f42838a4a 0xa2e1fd85a8850b 0xa4639385170e91) (w 0xa4e3b385170e65 0xa5e38089690679 0x1b9a14cc275118d 0xa214ec7050206)) (q (w 0xb9c0f042c98502 0xb4e296805083c3 0x1e9a16cc3b30051 0x24433442f587f6) (w 0x14641ba40918cde 0xc06662802885ff 0xc5e37685ef0a55 0x19da18ec93b0d19))) (q (q (w 0x1db2194c65b02c2 0x2ec301425784ae 0x2d440b386288177 0xcee28b84e88663) (w 0xda19fc5170749 0x6443884341820a 0x16c61780368323 0x98e13180368693)) (q (w 0xd2e1c4816707d9 0x600085fb0715 0xaca1a6c31f0f55 0xd340144015802a) (w 0xd3e1548050869b 0xa21a9c46b0119 0x2fe40f843558be2 0xdce42389f086df))))))) (q (q (q (q (q (q (w 0x21321bcc40f0d49 0x6c62de80370362 0xdf6161841d0291 0x16d21c4c2c30aa1) (w 0x42c014438b871e 0x6e405485e88217 0x6e626583ba8153 0x180a1cdca030db5)) (q (w 0x339401443a380b2 0x1d5c28d875e874b 0xed628d86dc8763 0x1d3c3728a5b0df9) (w 0x21dc08486588777 0x1b6a1dec307165e 0xa21e7c6df0a2a 0x73433443d58bce))) (q (q (w 0x1d9c2898760839b 0xf8e3c8802887bf 0xa21f3c5210db5 0xaa404943e98b3e) (w 0x104618385de87fb 0xb6e36e82db0dbd 0x6fe06881bf0da5 0x1a3220cc35d1515)) (q (w 0x2f7c52444118822 0x6b405a8606883b 0xe1e1c38726816b 0xda220fc2a91411) (w 0x13a437d44278556 0x1b8c181876c885f 0x2afc5b843038e22 0x111e34c83548873)))) (q (q (q (w 0x1a8c489832d0f6d 0x111c00587ab0052 0x10044e5849288a7 0x114c0ad807d015a) (w 0x114e09e84470016 0x191222ac6990f75 0x4f41e68165157e 0x114c39a445b8e0a)) (q (w 0x115400587ab0052 0xc6c229c4530e9a 0x18f429f80928637 0x338448a4455957e) (w 0x1bf42af84550cb6 0x16e437386fb0d9a 0xc0a22ac31b08a6 0xef437243038206))) (q (q (w 0xce2231c103058a 0x10e415744698082 0x118c234810904ea 0x197221cc3030b7a) (w 0x2cbc231c63f157e 0x1b3c389829908d3 0xc6c22a83030872 0x84a18dc4530b7a)) (q (w 0x10e60ad807d0802 0x149401b813d0636 0x344049431b88a6 0x11d6081820c88ab) (w 0x14741b4800b00f5 0x10e418d84530a4a 0x114c2928037027a 0x1b5c5ef874e8637))))) (q (q (q (q (w 0x1d34377832d0873 0xdc18d870508b6 0x1cca18dc4530a4a 0x1bac39886d317be) (w 0x2e6c1b444538e02 0x11ee10686d288f3 0xc1c19688770da5 0x1bac44d87330362)) (q (w 0x29ba241c13d0e02 0x38432d829b16f6 0x1bf409e80930812 0x38618d84470906) (w 0x122e38880c10ed9 0x194407281fd06d1 0x40c2de813d0182 0x7f4234871283fb))) (q (q (w 0x7f608180931252 0x11a638580c10ec1 0x16f407081fd0915 0x7f618d84470906) (w 0x9b408183bd1759 0x7f407083030126 0x7260e489e081c3 0x3020fec0e51961)) (q (w 0x114c38087331952 0xda181c31b0dd6 0x1bd4351832d0d12 0x384181845d0dfa) (w 0x1d7c2b78468877b 0x18c44ee80c088d3 0x122e3fc82dc8907 0x122c06081fd0a09)))) (q (q (q (w 0x161a060cc650906 0x30438881fd8ade 0xcb401b84690e5e 0x11743f083bd0126) (w 0x2b62060c0e10606 0xfbc0aa89e1075e 0x2afc086863c877b 0x2c1de835d024e)) (q (w 0x1bec36684d501a2 0x24c18180e10dce 0x11d437243bd8182 0xefc12383d888d3) (w 0x198412e8c66848f 0xd6c20985470632 0x23ac57d824706c2 0xfec0e181f90c1e))) (q (q (w 0xc643948660848f 0x183c12388b30826 0xfec57d81f90386 0xa4271849a8387) (w 0x42432c846d068a 0xeec52d83070dba 0x1edc049826d0fc2 0xc0c0e183bd0182)) (q (w 0x2a7423440e181c2 0x24c3db83bd04da 0x30606080e1006e 0xcb439a84170e8d) (w 0x70e2af875c81c3 0x157c183875d0fed 0x1bc3a683ef03f3 0x382123c74f0dde)))))) (q (q (q (q (q (w 0x1c9c037824708ba 0x10e406087050636 0x30437787050e9a 0x10d455f82328183) (w 0x2afc31e40e1827a 0xc1c0e188d08467 0x2afc0c88651196e 0xfcc0ad81650466)) (q (w 0x384038813d00fa 0x70e34c80c10636 0xa74249846b0d39 0x116c504815b0386) (w 0x38409e807d07e6 0x1eca0e1c0c10636 0xfcc0ad845d157e 0x70c09e807d00e2))) (q (q (w 0x70e18d80c101c2 0x18f2119c2dd0e15 0x594072849306a6 0xfcc22d8a0902b6) (w 0xc6c070813d00fa 0x1b2c1eb42478182 0x91c14e8ac90702 0x3841f9845b0d32)) (q (w 0x34409e807d0636 0x30450481c300a2 0x2c07287b28387 0x1f407081c307e6) (w 0x4f418d80c102b6 0x1bec19d86f68183 0xcb43c041c38dd6 0x1bac18a86f6848f)))) (q (q (q (w 0x9b618a876484bb 0x145c0ea43038c9a 0xc6e14880288633 0x1a643b2851706a9) (w 0xeee091836886c3 0xd8634c83610ad6 0x1cb4398897909d1 0x1b7a1b0c0c106c2)) (q (w 0x3041b081f383e6 0x1a641b083030676 0x70c081847b0182 0x1d320e1c0c106c2) (w 0x3040e182910f76 0x25e421741c38d32 0xc0e06086ef0dee 0x111a05bc103016d))) (q (q (w 0x2934301433b92f2 0xfc41968bb110c6 0x332c0178029016e 0x70c18186990676) (w 0x91c3a440b78182 0x1a6406085f1016e 0x2dc06081f2816f 0x1b8c23a86fa848f)) (q (w 0xa7c5b882ae8607 0x24c204823e86c3 0xfc403b83d906ba 0x1e8c01b84bb0c3a) (w 0xc0c32686cd09aa 0x70e0e180b7048e 0x40c0498617078d 0x2dca0e1c0b70386))))) (q (q (q (q (w 0x1d3436b82c518aa 0x2de05b81c30dde 0x2dc060813d01a5 0x8fe18a86ea8387) (w 0x23ba123c33b0385 0x8fc01485170cae 0x1bba11fca090be2 0x14411f829103c2)) (q (w 0x1a6406081c3048e 0x1ac30141c3816e 0xbc325805515ce 0x2ea11fc15b00e6) (w 0x192c02a802b00d6 0x1ae0ad807310fe 0x2ee02a80770f01 0x2dca181c61d0c7a))) (q (q (w 0x2c7219dc0510696 0xdc19d83f100ee 0x3bc18181030ea2 0x91c02880d100d6) (w 0x1a64060813d0812 0x5840b38a0902b6 0xf0405b85f102ca 0x2ec32240ef8386)) (q (w 0x3bc3a483cd017a 0x56c0b285f10386 0x1a64060813d016e 0x2ee18a8700816f) (w 0x1b3a05ec2fd0051 0x1a6405e80ef88ea 0x2142081c6e70e0a 0x304386869905fa)))) (q (q (q (w 0x1c4a0e1c0b70a5e 0x28240e180510f2e 0x1c44297870d0206 0x30405b87050dce) (w 0x1d2421386f6816f 0x30439680c1195a 0xeec23a86de8207 0x346437b872d0206)) (q (w 0xda2081c0c10e92 0x109c35141c38402 0x129418387328403 0xa408182010dd6) (w 0x2c3d580c10172 0x219c01b4201816e 0x1c9c3778747065a 0x30405c81030402))) (q (q (w 0x193a100c0b70016 0x91e37187f3100e 0x42432c8b3d0dc9 0x321c65182470ae2) (w 0x1eac1008029022e 0x304081800b0172 0xc1c3b640b9816e 0x15bc0494103894a)) (q (w 0x32ec3518103022f 0x252100c0c10207 0x1bc123c029065a 0x80405c80b70182) (w 0x2a100c7b70173 0x3041ea4303816e 0xcee18187ab0402 0x296c1a5c73b0051)))))))) (q (q (q (q (q (q (q (w 0xc0c3d5833b0126 0x2e610080b90182 0x2c3d5873903a9 0x2dc06082010172) (w 0xbf40fe80928173 0x1c3438886e70e0a 0x1c120fec0c10172 0x7f436786e708ea)) (q (w 0x2c35940b98172 0x1bdc351851703fb 0x80605b80c10dd6 0x15bc4ee89f30321) (w 0x59c09e80ad1412 0x168c00584850052 0x2e405b80c10402 0xa4439a81fc8403))) (q (q (w 0x7f605b80c10402 0xcb402d8639006d 0x1a8c0c8875f00aa 0x28240ad856f13ba) (w 0x2b411f830302ce 0x2e40fe8165016e 0x1bc123813d0182 0x8060fe80b70182)) (q (w 0x6402a80770129 0x2b40ad80730c96 0x15211fc165027a 0x1eac00c407780ee) (w 0x1922123c2010606 0x144c04a833100ee 0xc0c3d5823f048e 0x3040b281fd0402)))) (q (q (q (w 0x4f405c80ad02b6 0x43431f4077816e 0x4363d2870a816f 0x1c44386856f0606) (w 0x2e450480771a2e 0x48c39840778182 0x30630487248173 0x19342ce83190ec9)) (q (w 0x8062ce826c83fb 0x8fe49e82eb0c2d 0x1b92123c6330ded 0x48c380426d927a) (w 0x1bf2148c52f18ee 0x11ac2398041143e 0x17c468780b885fb 0x1bac30481228173))) (q (q (w 0xc0e19680370be2 0x197c55f8a130c81 0x100431082510b02 0x1cca18cc13d06fe) (w 0x1674091831903f2 0xcb401b80b90606 0x1bea05cc5f10126 0x18f2100c7310402)) (q (w 0x11942028853080e 0xbf418a81ab01e6 0x8042ac86eb0dee 0x1dc04985f10172) (w 0x16742f883ba8357 0x4e439642018356 0x2e40d5859d0402 0x2afc33640b98be2))))) (q (q (q (q (w 0x5fc4a781398c9e 0x24c37d86e301a2 0x806020893c8357 0x1bf41008abf098d) (w 0x2e40d580930d9a 0x19644cf83ea8357 0x3d443b83c685fb 0xfaa181c04105fa)) (q (w 0xc0c55f83c7053e 0x6ae05c80930356 0x7f639881fd0df5 0xc0e01487950da5) (w 0x1934375833f0ded 0xf1c06883f68633 0x6ac0fe80930632 0x1dc10880b98172))) (q (q (w 0x1ad405885368357 0x2c92058c3fb08de 0x289458f8027034e 0x20ac1c981c5077e) (w 0xcb41fd860b146e 0x6ac05887df004f 0x2e41fd80770c16 0x103c35f828a8357)) (q (w 0x1b320e2c3fb0a66 0x1e843b641fd948e 0x24f43cd428b8eca 0xc6428b86c28633) (w 0xc66145813d0082 0x71a11fc23f03a9 0xc64084823f0a2e 0x14dc20281fd0516)))) (q (q (q (w 0x1edc04981c50422 0x114c03b80b90356 0x1fa452140b98356 0x170c1bb41ab91ce) (w 0x3cc0a083da838f 0x6ac01d846706ce 0x2e603b80b90732 0x253c32e41418522)) (q (w 0x14bc14f88c883fb 0x7f211fc6cf01a2 0x1c320fec6e7157e 0x34411f81fd062a) (w 0x50411786cf0126 0x1c043738c770a5e 0x7d437341418172 0x15bc117852503eb))) (q (q (w 0x2e438087110126 0x8fe0f5871283fb 0x7f440a82110e1a 0x1b9c03b87010282) (w 0x31dc01441418172 0x1c3401b840f0a32 0x2efc52e856f01b6 0x11843f2809304ee)) (q (w 0xe6400181ab14e2 0x1dc05c87110282 0x4f43f6807c8173 0x7ac30e414182b6) (w 0x59c48380730c62 0x241c19f807283d7 0xcfc32541fd8be2 0xa46239888a8517)))))) (q (q (q (q (q (w 0x7f4148828b0869 0xc5c239814102ca 0x1dc05c85f1027a 0x7aa0fec077038e) (w 0x2bf40a080270f6e 0x4f405c831708e6 0x71424b81fd00ee 0x50457e815b004e)) (q (w 0x4f405c831708e6 0x36a013c1fd00ee 0x9c3cc8277081e 0x4f418b847303fa) (w 0x1c32013c0b900ee 0x11cc0a080bb8176 0x4f430480770236 0x282401387110ade))) (q (q (w 0x7ae03b81c70172 0x15bc373823f0e01 0x5043868a090e22 0x2e4013811b08e6) (w 0x1f942438077027a 0x2bf40f580210ac6 0x2e4013811b08e6 0x2aea013c077027a)) (q (w 0x218a05cc8a900ce 0x1e4c37e41eb865a 0x1d7c289876483fb 0x4b6552812c847f) (w 0xc3058a5f0c19 0x53e0a780928517 0xd52148c6330ec9 0x9c23c80270d36)))) (q (q (q (w 0x2afc2a9866c8633 0x32a4226856f00ce 0xdc4ce81cb0126 0x1dc18c8027065a) (w 0x32ec2b780b88397 0xcb401b80931952 0x9c01181cb004e 0x1c4427c814e8173)) (q (w 0x2e601384790172 0x53e0a0899d11cd 0x32ec3af832d02e9 0x5d62b78ca90d46) (w 0x5d40e5cc830df1 0x2b423981411412 0x2e403b8319027a 0x15bc18a4175804e))) (q (q (w 0x5d438887010e1a 0x2b423981411906 0x4f405c8a090632 0x199a05cc02700ee) (w 0x260c04c41759122 0xc1ac838d089a 0xc662f887c6862b 0x28443b043318172)) (q (w 0x147c14186f50ebe 0xdc18a84070662 0x124c2128a5f065a 0x9c4ce88e707de) (w 0xc5605c813d00ee 0xc5438585c9045d 0x1d52117c0270126 0x1bc11785f1065a))))) (q (q (q (q (w 0xc62117c0b9004e 0x8bc0a7832d10c6 0x8be05c8077004e 0x22a41838495114d) (w 0x1fe4351875f0516 0x239c19680930ade 0x9c0378029133a 0xa2e05c8077045e)) (q (w 0xe3407a840700d1 0xc09e81210cce 0x284a034c51f0dea 0x2afc44882830136) (w 0x2674473828b00d2 0x2e41f78093004e 0x1a603b832d006e 0x13bc473838114e1))) (q (q (w 0x147c3058495025a 0x1b9c385801103ce 0x9c196803700d2 0x8bc05c806f0006) (w 0x40c3e3406980ee 0x9c0f580b900d2 0x15bc540410380d2 0x1c44385870d0e26)) (q (w 0x9c03481030dce 0xfc45d840698126 0x1f1c2b789dd0c1a 0xc23985630126) (w 0x158c008816703d6 0x1a403884730282 0x1dc05c8003045e 0x1edc0114011804e)))) (q (q (q (w 0x1b22034c0270022 0x1a450a870f083a 0x173a034c011004e 0x9c03484f9109e) (w 0xe3420340698022 0x1c60018121031a 0x2e637d84d503f9 0xbf2081c0110c9a)) (q (w 0xf1c08180931896 0x2afc1b0412d8022 0xf1c0818275025a 0xd2a096c0110c9a) (w 0x4432680271906 0xe5437e41e7825a 0x7ae37d86f50dee 0x7f645182c504ad))) (q (q (w 0x79c068810316e6 0x44326812d0126 0x2044344103804e 0x158c2268561033a) (w 0x41424980710302 0xfbc4ce833311ce 0x1cec00c40718006 0x1a408180711906)) (q (w 0x4f403b80270022 0x179c07a81cc820b 0x4b66418029028a 0x75411f8bdf07bd) (w 0x1c408287b707aa 0x1dc09e8c830206 0x40e0348011004e 0x2afc14f84190fa9))))))) (q (q (q (q (q (q (w 0x173a082c0d1084a 0x1974082870d0a26 0x1b9c04980d1129e 0x9c38584f90e22) (w 0x41600881030d9e 0x1c4c0388a810e19 0x1b9c3858815020a 0x1dc09e80690206)) (q (w 0x7aa034c011004e 0x3443db81fd16e6 0x53c00880511412 0x32403b802700d2) (w 0x1a40138077029e 0x11cc0a081ca80e3 0x1edc038813d015a 0x9c008807700d2))) (q (q (w 0xa6c4cc820e8023 0x11cc00880c982b6 0x1a4038813d015a 0x1a600e801180ee) (w 0xe92038c3b50db5 0x3cc58a40778bea 0x199455f86468207 0x53e5b88b72820b)) (q (w 0x1bf40a7832d0dc9 0x2afc32882cf157e 0x21dc1b486e4829f 0x53c020866f01ea) (w 0x1d640148523006e 0x1db400885f50dfa 0x60619683ce829f 0x440a788f300d1)))) (q (q (q (w 0x1644034414f8c12 0x11cc1244069829e 0x5fc19686e28397 0x148c37d80370c9e) (w 0x5fe03480110eae 0x160412580570a79 0x2afc072866d0c5e 0x1bec46983ef02fe)) (q (w 0x2fda0bfc0690022 0x1e7c19e824b091a 0xcb426a41cd8abe 0x73455f80410672) (w 0x1bcc6918523006e 0x5fc03480110bea 0x16440fc41cd829e 0x64c0ca854883cf))) (q (q (w 0x130c1d4820704f2 0x16442fa89e50942 0xc1c2af84e10a4e 0xb2c008814f039a) (w 0x734507817f059a 0x1d7a0bfc14f02fe 0x442fa8757086e 0x11420c9c17f029e)) (q (w 0x79a0e6c5910bea 0x7340348d0b07de 0x53c008817f0326 0x1d5c2f0876482ff) (w 0x1da0c9c5910bea 0xb140c040778b22 0x1a4507877d0326 0x53c0bf819300ee))))) (q (q (q (q (w 0x31dc00e40698022 0x197200ec0690022 0xa7407a8bbf0396 0x102404940778dce) (w 0x16c04c838108b2 0x347403b8c77028e 0x7400887911106 0x10444c414f80d2)) (q (w 0x2efc1cc81cb09fe 0x347403b814f0e0a 0x31dc00e87911106 0x4424f80690dce) (w 0x1a60088300803b 0x47a03bc1b30945 0x53e3f0811f8022 0x2e7401b8bed0c61))) (q (q (w 0x19bc49c8473065a 0x5fe03782ef01ea 0x5fc3b381c31271 0x1bf40a7811f00de) (w 0x1db425c890882ff 0x47c37e82eb02fe 0xcb4092803682ff 0x1b32092c06f027a)) (q (w 0x1a40928181841a 0x76c667412582fe 0x31540a2419380de 0x49408f85a30326) (w 0x34b41b4412582fe 0x1bc09e8193828e 0x5120d9c11f02fe 0x2f941bb41c3837e)))) (q (q (q (w 0x4404981c3039b 0x49609281b302fe 0x1b920e1c20d1929 0x4940e141db841a) (w 0x4960bf811f0366 0xaba0bfc3ef09b9 0x17520d9c2c7051e 0x33406580df00ee)) (q (w 0x1de08080fd0366 0x2ae03780ab0dd5 0xf2c1d380390001 0x27409f80cf1742) (w 0x113c0498c290156 0x1bac2c986f30d2a 0x1a4037819300de 0x4f40a781250022))) (q (q (w 0x42cb811e8003 0x30a421e4001824a 0x119423384050732 0x323c10080d108e6) (w 0x49407980930052 0x4437d87b9029e 0x1b3410680010d9a 0x43dc82150002)) (q (w 0x1da000c011024a 0x1bbc19c830f0622 0x1b3434a86f10b7a 0x1bcc2918037065a) (w 0x20434b40398df6 0xc46d8b15082a 0x33f469180f30072 0x6043798523006e)))))) (q (q (q (q (q (w 0x148c01b832d09aa 0x7400086fd0de6 0xf9c4b440398022 0x324c0ed4069858a) (w 0x1d642918037065a 0x9b203bc0110002 0x2efc0e5832d0082 0x14542918767006e)) (q (w 0x1dc3ac8cf719ea 0x1de00080110eda 0x154204ec5210cbd 0x6c4034c32d00d2) (w 0x1dc000801111a6 0x148c12640ab8072 0x24f403840cb8b7a 0x33e1c08994819b))) (q (q (w 0x10c2a88407053d 0x1dc0658037065a 0x4f400880010072 0x2e9c0bf40df8156) (w 0xe405580df19fe 0xf3a055c0110002 0x2e0406fc32d17be 0x4f406580370156)) (q (w 0x1dc01c80010022 0x307c03480368157 0x1dc000801111a6 0x2ef45fb40698072) (w 0xe645df815506da 0x1dc01c801100d2 0x182c06640698156 0x2400180811a3e)))) (q (q (q (w 0x12741d88d0b02fe 0x400e801100d2 0x2ac01c8077060e 0x1dc06f803880d3) (w 0x440348b810efa 0x228402640018002 0xe600880010dce 0x148c01b832d01dd)) (q (w 0x4438486e70072 0x174a01cc0010e0a 0x1360108399049e 0x1a600888a103e9) (w 0x1343f740778002 0x13601083c103ee 0x4f4026888300ed 0xe4000801d0022))) (q (q (w 0x7468e8202803b 0x600880011142 0x41200ec609023d 0x5843b980e10a42) (w 0x1dd43a9403982ca 0x4143328b9f00aa 0x59c0ad813d0546 0x13601c816502c2)) (q (w 0x83c32583f10425 0x39403e407782b6 0xac3014081827a 0x5cc06a80730057) (w 0x148c01b80770102 0x7401c804d0a2a 0x5940ad8011027a 0x2afc328401d8002))))) (q (q (q (q (w 0x31c44f98caa8157 0x1cc017802a819b 0xdc03b8abf02e6 0xe402685150a46) (w 0x7405680cd023e 0x59c0ad8011027a 0x1db200ec00102ca 0x24ca015c6fb0b2e)) (q (w 0x182405684d713e6 0x59c0b2811f027a 0x2c3c039402f8002 0x50428a877d0f5e) (w 0xc5c2398039009a 0x4409e801d005e 0xbe034801d8002 0x220c291834100f9))) (q (q (w 0x74384802f0f22 0x609e80110002 0xfec008c3c3018d 0x10b4215401d810e) (w 0x94c0248246805f 0xe637b813d1936 0xa2024c4430c81 0x1ad4233404d9176)) (q (w 0x13dc1c980c680d3 0x1ce1fd89af0b62 0x1de2d486bf08c9 0x62066c00b0699) (w 0xaac0a140d58642 0x63c05440df8d9a 0x53437d40a983a2 0xa4244893881df)))) (q (q (q (w 0xc8c01b809301a2 0x48a07ec3210f6e 0x3f436987b71212 0x3f61908323006e) (w 0x196409e89d51551 0x24c15481070d9a 0x6ec1908323006e 0x141436b40fd81fa)) (q (w 0x3ec05482b28203 0x2a62bb827516e6 0x3f41a181c70d35 0x3ee19083c70a5a) (w 0x3254083c3230d89 0x3ec06a8321195e 0x2aa432c40d581fa 0x35419089a0823f))) (q (q (w 0x2f6c12c861a824b 0x111422488e70c76 0xc8407e8323006e 0x1b34080812501aa) (w 0x39a06ac1250642 0x2c5464182410f82 0x185c02d805d01e6 0x24c06a80fd122e)) (q (w 0xc8c01b83210f6e 0x3f407d80cc81fb 0x352066c3210f6e 0x33606681bb07fa) (w 0x28206ac3230e5d 0x24c48b80a18642 0xfbc0ba40fb819a 0xc8c431872f0136))))))))) (q (q (q (q (q (q (q (q (w 0x33405080d1129e 0x2c5207dc0fb0126 0x3ec48b805b1436 0x3ee04980cd0142) (w 0x71c06680d50de9 0x35408386f481fb 0x3ee06680fb01fa 0x2a207ec4ed13d5)) (q (w 0x62415d40a981fe 0xc8411886d281ff 0x3fc14c86408203 0x16f42928c370e62) (w 0x9d400a80a8820f 0x245c30b85bd01a2 0x560498101020e 0x54054c2310dd5))) (q (q (w 0x5607d80cd094e 0x41e26684d905e9 0xfec0e283c506b6 0xc8c01b8b9b024b) (w 0x3ec00a832103de 0x2bc1164015819a 0xd4c027407f80fe 0x1d9414c864b0126)) (q (w 0xc8436f87490dee 0xdc28c80150b7a 0xa9c4cc40af819a 0x16c02e81850c4a) (w 0x253c1f781490cc6 0x28401b80d114b6 0x24c0668015015e 0x2afc0728b7681f7)))) (q (q (q (w 0x24c37e878d0c7a 0x2bc05080fb0df6 0xdc00a80cd027a 0x2be00586dc8143) (w 0xfbc55f81850f65 0x1d1c23a86f481f7 0x33439780a1015e 0x2840058321002a)) (q (w 0x332050c323002a 0x50a080c0a10202 0x28400a80d1008a 0x3f200ac0930202) (w 0x190c5db801f126a 0xe64606802d033a 0xc01b88630a32 0x3340f780cd0646))) (q (q (w 0xdc28c81f2803f 0xc84066801f0646 0xb615a8376803f 0xc8421283230f15) (w 0x110c1cb8aa28143 0xab409e8321056a 0x284191802d006e 0xb600a801f0996)) (q (w 0x253c32f818505a1 0x5400f809301a2 0x149437583210da6 0xc8c01680cd006e) (w 0x1b4c22a8044803f 0x7c0a183210a4a 0x218a00fc0cd005a 0x25419185eb181a))))) (q (q (q (q (w 0x7bc19180cd003e 0x1b045ae402d819a 0xc8439785c119a2 0x33419184cb054a) (w 0x11600a802d003e 0xc8c01b801d1735 0x5400f802d008a 0x107c0284015819a)) (q (w 0x1d5200ec321002a 0xc84028857d0d36 0xdd200fc0151412 0x71c00f402d8afa) (w 0xc841698014803f 0x336190834e808b 0x13c31581630c95 0x1d24046846b17b6))) (q (q (w 0x7c02285190dee 0x7e01b80151412 0x1163a480b30cd1 0x2824190802d00a1) (w 0x2360af8090805b 0x57c31e829b0cb5 0x7a048c61d02c6 0x30dc00e401f8646)) (q (w 0xa5200ec609003e 0x1fd4201401f8612 0x740a140b38926 0xfbc347879c803b) (w 0x115a07ec15b038e 0x3fc3988657042e 0x56c07e857d05a2 0x3f619080511412)))) (q (q (q (w 0x271c080c29b0cc5 0x9bc537874f19c6 0x3440ad813d0432 0xc8402882751412) (w 0x56411382f6827f 0x50c13a859d0afa 0x8c407e813f1136 0xc84028813d005a)) (q (w 0xb600e80151412 0x187432d84011121 0x3fc31e816302ba 0x3f434c80cc81fb) (w 0x54504802d003a 0x2441378218819b 0x334054809182b6 0x7600a801d005a))) (q (q (w 0x41a016c05d01cd 0xf141ad40a987f6 0x1d52066c3fb038a 0x5450480510afa) (w 0x39e19183211906 0x1f4c05983ab12b9 0x14dc20a80b10926 0x7141fd85ef0892)) (q (w 0x2c19083230d8a 0x1dc22f8a368167 0xfec239894315fa 0x18dc2c240778016) (w 0x2cc03b858b003e 0x39c191800b0d8a 0x540ad813d0642 0x904417401f803a)))))) (q (q (q (q (q (w 0x56c1f789910d1e 0xdc395832100a2 0x5450480510afa 0xc8c1908c83003e) (w 0xc8c092800a802b 0x74190801f002a 0x760ca80b4802b 0x52a00fc3210519)) (q (w 0x13203bc13d1a5a 0x50a026c321002a 0x115436640b38a46 0xae437740b58642) (w 0x12540d68c0d0c0a 0xc8c01b81b7095a 0x22ec34a84e10c12 0x1bec26483210d9a))) (q (q (w 0x13405a86f30376 0x39e00a8ce50dee 0x2ac431e85ef0fc1 0xdc0db8b9113fa) (w 0x13407386eb0646 0xc8437986cd19ca 0x296c045404d802a 0xc845f284fa8117)) (q (w 0x7a073c13d002a 0x41e00a83230efa 0x7a092c1bf0125 0x39c092401f802a) (w 0xc8462a80e78642 0x4fe50d8be0824b 0x51409f80f50f05 0x168c0928093027f)))) (q (q (q (w 0x1e1a0a0c107009a 0x49419081410212 0x1f84083804d0b46 0x11c41bb404d820e) (w 0xe5a092c3ef04ee 0x50607f813d0642 0x540798be10411 0x50400f8145027a)) (q (w 0xa9a00fc04d024a 0x124c191824b0692 0x5061f781851802 0x1bcc36680b5024e) (w 0x28ba05ac0150642 0x50424987451a5e 0x4a20a7c3ef030a 0xfbc2498b3b02ae))) (q (q (w 0xe0c06786548253 0x1d14332812908d6 0x53c19180370a46 0x5405a819f0052) (w 0x33e026801f07de 0x1b5c61280b30b0d 0xc8405a80cf0db6 0x2ce00f804d002a)) (q (w 0x70205aca5b1139 0x307c0a140cf833e 0x2cc00a87370253 0x7c06f86d68287) (w 0xc840a180b30da6 0x13409287e0803f 0xc4375404d803e 0x24c2db80150de6))))) (q (q (q (q (w 0x39c4848093027e 0x1f84026801f0642 0x4a4014401f803e 0xe0432a8ce28063) (w 0x28bc203826f08d6 0x10c10c80910926 0x4f40e6810707de 0xc400f815b002a)) (q (w 0xc61908015184a 0x3445f080f300ed 0xc419080511412 0x13600a801f039a) (w 0x1343c1815d1265 0x187203bc031003e 0x24637986eb10c2 0x52c17687e710bd))) (q (q (w 0x136c02683a10122 0xc8c01b80770bde 0x34400a813d039a 0xc8400f80511412) (w 0x13601887e10062 0x3f42cb80131265 0x134018801f01fe 0x251a00fc0310fc2)) (q (w 0xb442498cb706f6 0xa2018c3ef01fe 0x127461283230012 0xc8400f8c83002a) (w 0xc8461280228013 0x5400f80091a16 0x309400f80228013 0x7c00a87af0642)))) (q (q (q (w 0x1de6418736809b 0x45407d4091803e 0x4240cf86c7030a 0xc8400f8c83002a) (w 0x28ba059c04d0012 0x124c0e482a707a2 0x342c14640df87de 0x7c641801501be)) (q (w 0x26004804d0642 0x2d8c048812f0d99 0x7c00a8323006e 0x240c580b30642) (w 0x243b486868013 0x7e29187d6802b 0x1a32026c8fd006d 0x1a1c34182810bc2))) (q (q (w 0x27604e86648123 0x482059c1bb0e6d 0x242073c3990006 0x246192819f0012) (w 0x48207dc2650d01 0x11f207ec0031672 0x264424989a90282 0x148c01a40ff87de)) (q (w 0x2d94236830d029a 0x3fc0c28b210ca6 0x2441e081250d02 0x1a34341867709c2) (w 0x5e400482810d16 0xd60cf80090502 0xd2083c5230e6d 0xc406f4035864a))))))) (q (q (q (q (q (q (w 0x1a3421b86848063 0x37e0cf80090d06 0xc60be80310d41 0x2440cf803501be) (w 0x49400f80fa806b 0x243468683033e 0x6ec0cf800902f2 0xc406f801f864a)) (q (w 0xd400fc19f003e 0x6ac07340318122 0x87c04240358732 0x24610f8270810b) (w 0x1df206fc21f0665 0x20c01b40e7843e 0x3ee10f88628107 0x28da090c21f0f4d))) (q (q (w 0x87c54f4129843e 0x4f610d8036825f 0x2a4209fc21f1649 0x8e401b4141843e) (w 0x52e10f87bc8287 0x1e2a0a6c21f1819 0x2be401b414f843e 0x5661ff803682af)) (q (w 0x26a0aec261006d 0x87c1fc409b843e 0x25610f809482bf 0xda071c21f01c5) (w 0x87c0e7403d807a 0x5ce0dc803682c7 0xba0bac21f05e9 0x87c362402f843e)))) (q (q (q (w 0x2a610f80a882f3 0x53201bca5d006d 0x178c15e417d8ace 0x1e3c13b417f8bba) (w 0xb220c0c3990356 0x1dc19280090ce6 0x1b0415281e88313 0x540c4418b8996)) (q (w 0x71c07f4015864a 0xc441d868302b6 0x63e00a81890012 0x14fc00d83650c69) (w 0xc841f780a30926 0x19f200dc0150012 0x62400d81938462 0x6040c9401b8012))) (q (q (w 0x6143298b2f0d02 0x1a34443818f0036 0x2434586770312 0x2406a86848037) (w 0x56c07f40d58312 0x172c0188683024a 0x2406a801b0b4a 0x6e19280150312)) (q (w 0x139c66880a10315 0xbc400a801b003e 0x1542004c3210012 0x67c122401587da) (w 0x19dc5ef868c8037 0x7e00480010cf2 0xb92018c5bf0d05 0xf410c8abf04c6))))) (q (q (q (q (w 0xc434380291076 0x7c140815b0cf2 0x7e0048001033e 0xfd2018c2a10821) (w 0x67c341801f0502 0xb7c00fc0090002 0x2de57680b68143 0x3561f780830475)) (q (w 0x26443e8837708f9 0x1d6207fc3ef0926 0x148c379870917be 0x49600487370142) (w 0x802036c00900d9 0x4943f0806d0ee2 0xf8a092c01f0012 0x2820c0c19f0012))) (q (q (w 0x24383401b8036 0x5f43f04185833e 0x5f4614813082fb 0x1d2c62f81b70992) (w 0x28240cf80e70036 0x1c2200dc0a1024a 0x5f60508009020e 0x189a083c1070141)) (q (w 0x4ac03a810502de 0x307c1f780ff0476 0x67c0be81070052 0x284092815b003e) (w 0x5ac3c140a18036 0x1b408787711266 0x49400d80a10fc2 0x2e0439b401b803e)))) (q (q (q (w 0x7e00d802b0036 0xe043a683450cd9 0x35402681f702ee 0xa446983ef0106) (w 0x1a2c37d819f0eda 0x7c00d80090002 0x6c3ab819f07ea 0x60200dc01b0056)) (q (w 0x6a00fc01b0376 0x1454343402b8166 0xb0c2dd406d8d06 0x734045806c8107) (w 0xa84051877319ca 0x1bb2045c02b05be 0x286205820f13ee 0x178437e40b38892))) (q (q (w 0x67c379801b0376 0x1ad401d40d58dee 0x1a3206bc39901ae 0x2fa07fc68717ea) (w 0x35c014806d08aa 0x6c24f81bb033e 0x6ec0cf86d901aa 0x3aa05fc2df0036)) (q (w 0x35633b832902ce 0x352064c1b50191 0x32401e40eb83c2 0x2fc00d8009020f) (w 0x5ae2ac840a824b 0x354092877303c1 0xb7c05f801f0036 0x5dc35d830a803f)))))) (q (q (q (q (q (w 0x67c122801e817f 0xa2200fc01b0376 0x1d2206ac0a3068e 0x22a092cbf5153a) (w 0x6c0dd819f048a 0xb7c06480ac8117 0x22c015877301ce 0x7e00d8009003e)) (q (w 0xf941c781430a79 0x324c30b408b8a0e 0x22c20541438d1a 0x148c06587088117) (w 0x10e021840a8197 0x33a0b7c01b003e 0x33e00d816f0376 0x5bc00d81bb0309))) (q (q (w 0x197c55f864082fb 0x20ea0c0c1050a42 0x3740c0810f1896 0x22744c0818081bb) (w 0x33dc051808301ba 0x5f40158d2304ea 0x43e0b7801f0542 0xc1c06e82c30671)) (q (w 0x172c05180b519ee 0x2416f802b1106 0x7c08782a102de 0x6ec0cf83c9019e) (w 0x27205ac16f0036 0x227413a8981022a 0x67c0148d2319ee 0x56c168816f0376)))) (q (q (q (w 0x27600d801f016a 0x2b416f8c1f0055 0x2d40ad809d022a 0x2400d801f02de) (w 0x7e16f86768037 0x72a015c2df0cf1 0x22201bc399006e 0x1a0420480a30536)) (q (w 0xa84051819f006e 0x2d941828652806f 0xa44058037006a 0x67c33b86790c5a) (w 0xde004801b004e 0xda044c1ab0075 0x56465b403785be 0x2760ad82e50802))) (q (q (w 0xc404e8abf03bd 0x6c01386770cf2 0xc616f80370012 0xde05589770e9d) (w 0x2ae337816d0c61 0x1bec37387a30ded 0x1c3205ac0090062 0x24018819f05fe)) (q (w 0x88c1a140cf816a 0xc4162859d067a 0x67c14880cf016a 0x2d605a859d0062) (w 0xc437b851901dd 0x1d2424a814c819f 0x30dc2d3854b0a92 0x33c13a83750a32))))) (q (q (q (q (w 0x2824018819f0c12 0xbfc3b240b5816a 0xc40cf80b50df6 0x2463b8342816b) (w 0x2cbc29f8462819f 0x1c4c2af81c70e0a 0x33c42580a301bb 0x2415086e70e22)) (q (w 0x302067c0b50062 0x2422940c18542 0x18f2077c5250542 0x1bf43c68ad900ae) (w 0xa8437583ef0146 0x2d401880c10a4a 0x21da02bc0cf058a 0x2401b80410862))) (q (q (w 0xfbc0e380a303ce 0xc4150805701de 0x15e06080cf016a 0x1db404189810271) (w 0x9d40e380a30e9a 0x149402b86fb0e62 0xc415080cf0182 0xa8405c4057816a)) (q (w 0x215a05cc009033e 0x9d4346867d038e 0x37606e884a819f 0xb140e389f10e65) (w 0xdc03a80aa81df 0x56c293873301b2 0xb1407787931412 0x28240cf80cf01ba)))) (q (q (q (w 0x11ac23f40378a4a 0x71c249874d00eb 0x149401b873107de 0x56c50480b90182) (w 0x6c01380b500ae 0x90a018c0310012 0x105409081a9050e 0x7140668537099a)) (q (w 0x9c2d282df07f6 0xe4c2c240378012 0x2c4206812900af 0x71401b8537082a) (w 0x169416f800b02f2 0x6c1fd8009004e 0x99c013c0310542 0x134c4b740318aee))) (q (q (w 0x2ae0dd8246806f 0xc6a058c16b004d 0x2a7434340b58aee 0x146438687670e92) (w 0x14642cd40318062 0x6ec00480ba8173 0x102a05dc577004e 0x96c33840c18b86)) (q (w 0x2e1c14d861d0c7a 0x2437380d1024e 0xa8401380a30182 0x3122066c6f7003e) (w 0x9c06080a30012 0x50c05140cf8542 0x36615080270182 0x296c62581010c89)))))))) (q (q (q (q (q (q (w 0x18d414d88bc81bb 0x36404180dd0d02 0x9c06080a3019e 0xb7c06682750542) (w 0x33644686f68107 0x9c04185770155 0x15dc00480308157 0x2ac04180270182)) (q (w 0x1c3405c87048063 0x2e444680448173 0x2ac13a8031017e 0x15dc0dd80090106) (w 0xa8401380c10146 0x24064811a8063 0x3ac28c8106808b 0x11600480d3008a))) (q (q (w 0x18aa041c0b905bd 0x14642fe866902da 0x20c16f8343017e 0x24018815b008a) (w 0x9c06080a30376 0x9c00d84e70542 0x972022c0bb0063 0xc42bb80270376)) (q (w 0xa4c4c4880a8107 0x20c13a80b50052 0xc401385770376 0x1dfa022c0b1008a) (w 0xc401385770376 0x9c00d84e7008a 0x8dc1c586b68063 0x4943198766808b)))) (q (q (q (w 0xdc02b86b68107 0x9c1fd800b01ae 0x4fa02bc0310036 0x46403440ab8a22) (w 0x69c0554069873e 0xe4c1ad84d102ea 0xfec0e280690252 0x15c043801080d3)) (q (w 0x6c013803107f6 0x6e086870c8023 0xc740b38b870c61 0x41c00040278d1a) (w 0xc60048485106e 0x7a02bc0fb0051 0x1da00fc0090002 0x37a043c0110bce))) (q (q (w 0x401540ab8012 0xe24324402b8012 0x17e02f864a8163 0x2400884f90035) (w 0x6e00482a10ff6 0x8a05ac8e90d19 0xa6c09640b98022 0x81432440bb890a)) (q (w 0x17c1ef83070a26 0x28c0d780bb07be 0x6c05a80b90542 0x30c16f8011010e) (w 0x24629401b8542 0x8e07d802280bf 0x6e0cf80110036 0x21e314816d0ccd))))) (q (q (q (q (w 0x44641841f0035 0xb7c008801b0062 0x6c504857d0046 0x4403b401b8022) (w 0xc616f8d248047 0x2f2a03bc1770229 0x401840b59166 0x440118b630012)) (q (w 0x2e622486488063 0x81405c851b01d9 0x347467e8cf5060e 0xc400480110046) (w 0x445b182de8063 0x8c0188d250046 0xb7c34640318022 0x5205cc0090002))) (q (q (w 0x2e400480010542 0x5616f802b003e 0xa8400a851f00f5 0x5600480230022) (w 0x27441e8abf0079 0xc400d82df0cf2 0x4401180090002 0x34043401f802a)) (q (w 0xfbc10c8901196e 0x147c5cd870b0d0a 0x267400a815b003e 0xc400880090002) (w 0xf5a006c0230036 0x132c4a08a53047a 0x6740cb8ac2802b 0x1345a0843a803f)))) (q (q (q (w 0x112405180230b7a 0x132c529815506ba 0xc400d82a107de 0x1bd2015c011001a) (w 0x147c030870b0162 0x112456184250056 0x75c249801502b6 0x44150800907de)) (q (w 0x6c018800d0046 0x75c5e28492802b 0x10fc57285f90496 0x2924427870f0d82) (w 0x8c00684cb002a 0x24008801b0062 0x19dc036855a801b 0x4600480010d06))) (q (q (w 0x400683690ce9 0x6e16f80158012 0xa32011c36900a1 0xf3c00480010376) (w 0xda40068441001a 0xd41e3800a8057 0xb7c006802b0212 0xd600683c68063)) (q (w 0x186c36b8b390279 0x1b9416d809f0866 0x19d400080f50126 0x2436781090cb2) (w 0xc436e873b0d9a 0x8c1b482df001a 0x22c0004031801a 0x3401880090cea)))))) (q (q (q (q (q (w 0x16bc366403d85be 0x13600686db0dba 0x3cc43c85330169 0x186c02686e5013e) (w 0x1b3c01880010682 0x127436e86cd0012 0x110401e800d00e2 0x11240ae404d801a)) (q (w 0x2fdc0eb8a5311b2 0x5cc1f78109087e 0x2433a80011836 0xf400680310a4e) (w 0xda416f804d094e 0xf61f7823a8063 0x8e00680230061 0x1b7c018cbf50dc9))) (q (q (w 0x31bc3e48682809b 0x4011800d0cea 0x148c01940618012 0xce011800d0db6) (w 0xcbc019800d1211 0xfd4341403380c2 0xfbc0fc868c80c3 0x1694355888d0d0e)) (q (w 0x19dc33c867500de 0x3401180330d16 0xa2036c0090002 0x19d403780718d62) (w 0x8c03686850a3e 0x1b60048001001a 0x19d403786330045 0x2400086b1001a)))) (q (q (q (w 0x124c03a868080f7 0x1ec34383ef038e 0x2400080330b4a 0x1b60368a0902b6) (w 0x8c03682dd0d09 0x3433a806f0d62 0x1c32036c0090002 0x2ba037c009017a)) (q (w 0x34270803502f2 0x1b72019c0330046 0x3436680330b56 0xce036832f0046) (w 0xca01ac32f0dc5 0x1b40068035022e 0xd605580228067 0x39c036c2670065))) (q (q (w 0x223401140758046 0x197203dc0330376 0xea043c61f05e6 0xd402383990612) (w 0x174043403b8066 0x1c140788264810f 0x39c00486e70e26 0x1bda045c03b0046)) (q (w 0x22c01d836b00f6 0x1ec078807480f7 0x6ec037403b8076 0xcc0498575006a) (w 0x11c1cc808880df 0x8a03ac033006a 0x24c2ba81bb019a 0x20c07f407b8066))))) (q (q (q (w 0x8c2ba806f00f6 0x1d401980930376 0xec03a800b0076 0x1be06483368077) (w 0xee01980090076 0x1d601180fb00d9 0x182c1d1888d0fc9 0x11c0dd80090006)) (q (w 0x1ee24e80230066 0x20e30582f90c01 0x2260ce819b07a5 0x3ec01981bb012d) (w 0x1ea045c0230076 0xd402380030106 0xec24e808b0066 0xec1b5807480f7))) (q (q (w 0x6ec09a407b80f6 0xcc2b180fc8107 0x1fc15b82be812f 0x674044819b032e) (w 0x11c00188e7012e 0x1fe0198445006a 0x2403a81330ddd 0x1ec03f80930076)) (q (w 0x10cc04340898116 0x1c4c03a87050f62 0x24c01d80230012 0x22c03d807f0066) (w 0x758112 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,14698537099),(3,119854687215726),(4,1581242),(5,129208120197234),(6,1523767),(7,657604719695413264),(8,9150666050926827257971),(9,68177975582745),(10,136351925387310),(11,55011732994509641951207453),(12,136351656657006),(13,16644522030),(14,4206335084793312657414),(15,9187564043220945027206),(16,8670956108524597166144),(17,13893058606),(18,1053929182143037470),(19,9187343326705552465953),(20,8188248174),(21,131956831895598),(22,70727473659253063950786575),(23,40712211953318274462212936599759372335),(24,55010294049392700804161568),(25,16644694202),(26,113811937214622),(27,1121523315976552617),(28,326705303637822663406623656812758509674527),(29,1080993117078241438),(30,132505043992718),(31,7489927596308710514775),(32,105565599793213),(33,1121528814138679482),(34,616565172294882412766738841714),(35,136903090692231),(36,1121509570603761688),(37,3800421123141765816351),(38,72542264084486995755524128),(39,120960172171417),(40,12214255649),(41,475416732267682800230327599136),(42,7637672708778065272974),(43,1080992561617616943),(44,131956093378672),(47,65894058065312054761611296),(48,8486213909725646807070),(52,41377089729012024955755890010665926703),(53,39881038807752163981608348152372666392),(54,113811936690286),(55,1121510119554924577),(56,1116979577194659870),(57,9187537021628080119922),(58,72543186966680662641475615),(59,136905372197021),(60,8633787863964590661662),(61,8855473097106817007648),(62,8892195421527541555231),(63,8523382164184144003186),(64,8892262994214253764639),(65,75264118755171556471455776),(66,5829819724262903169071),(68,8855369502768635527200),(69,1080977722505937011),(70,74962255955887155419799569),(72,7084346956007787855919),(73,1523798),(74,1080983764987666479),(76,132505044336782),(77,8633724805868461219855),(80,1121501870935965729),(81,1491030),(83,9187564043223428407410),(84,72846451641938078321229871),(85,102266796490799),(86,864778000343646241),(89,136902083854369),(91,569514684835219417830215122999),(99,129208120082546),(101,4665494008731281698948196694614048),(106,581898014790524362036556849174),(107,1080993118353580239),(109,14228791503),(112,8892258490609593229343),(113,8855473083358626316335),(114,132505043935377),(115,131956831281199),(120,8486484145494565543968),(123,409845160357371926),(125,131957099716655),(127,72541378640771457227161630),(129,1058466322848006171),(130,1085493960878817304),(132,12215099446),(133,1040451368609792110),(136,120409073909917),(137,391843407506751510),(138,136905372205213),(143,55011880442358691805782030),(145,67078128787503),(151,8523413684433464639535),(152,4464621029225151258671),(155,8670960626971792859293),(157,8855148803294063091727),(160,62266763971481635616194582),(162,17594266632214),(163,17594266632206),(164,17594266599438),(165,579412159265836598552076468238),(166,8670987648569691291695),(167,75264524655623515695136815),(169,86871687438366),(170,132505044336838),(171,1085495067773378606),(175,711631420736790558),(177,4665429634035850269369597631520782),(180,211686776753012753),(186,71032952232041246001872943),(189,120960507437201),(191,715563801151569950781293125670),(200,9150449838560012861473),(204,94018043199622),(206,124804368777350),(207,974903),(208,8855148791199837839390),(209,8855364963981750362159),(210,981871588105109534),(221,16711630971),(227,129207314800755),(234,67078129041473),(238,127006882013353),(241,292766964282286097),(244,9187564043223227007144),(246,12483223667),(248,15704932475),(251,1058466322915647630),(253,1058470170803527819),(255,136355146326136),(261,819738697212878862),(263,864778000075456545),(264,1085496718316494962),(270,864778000342982686),(281,8633940984702653956143),(282,9187559539075588767862),(290,1080990362594361391),(298,981884782244642870),(303,1121528812326428718),(306,68727396483163),(307,136901680873582),(308,128653062004760),(309,128656685883470),(317,41210936098284319352232472753111040031),(318,102816485367922),(319,1053968765031506022),(322,10671218767),(326,126456052007022),(331,74961001739456566415196192),(333,13892821145),(335,1116998272919207993),(346,1121528814138679501),(352,72544183234994530919088192),(356,837756400029253662),(360,136905372688544),(362,9187518993483393589420),(364,981868289570226200),(367,1302574),(368,819685370898931726),(369,711647911263723535),(372,842216563175317526),(377,136903090479249),(381,1531950),(385,8855364996967569473590),(389,136903157612701),(395,986393882114883617),(398,864778000343728161),(411,1121501870935998497),(412,35738154893344),(417,67077927714871),(424,864759855851618395),(433,4464575984431777832985),(434,1646745),(436,1499182),(439,8633630217082751082527),(441,614066017663796609091663044638),(443,129207314800844),(444,1121520566727778418),(446,274842335795276693636498268182),(447,1085482419764977679),(451,119860592861262),(456,136905372819688),(459,100066162573335),(461,1035941176207597622),(470,1121496920247615591),(473,119856968982552),(475,1053968764830138415),(479,1058472919313989746),(482,1085496717980950733),(483,12214755382),(484,1035941172181123119),(500,128657491148910),(502,9150449851754554531870),(506,67078128984111),(509,129208120270962),(515,1671321),(517,2040012),(519,120410819158130),(525,9329139827),(529,842271545871089778),(530,15705333875),(532,132506722214088),(534,134705409581170),(537,475416732267682800230327386141),(542,531472590289027094),(545,16711778457),(549,66499000698512643587309599),(557,8892312533805926981663),(558,1085496718316396658),(576,995405479415799838),(580,355810211233259542),(583,69520835334965726346870798),(584,4353724365611158724633),(588,579403693870284048920748474382),(591,15436898419),(597,1121528813803233487),(600,35667370426252419142180911),(607,1121528813870399694),(621,927828394320977935),(626,3357699264821437128733),(627,136905372819687),(629,86871620378763),(646,9187564032779678744752),(647,1067469673812541582),(660,131952066560054),(668,1058473471284658290),(671,544999332425162777),(672,4169256924873861881881),(675,124259109585010),(683,986399381619105906),(690,292764215570333721),(719,15705260155),(720,8671014676764458287218),(722,1058472916629209118),(729,1017933374499733618),(737,120410416455795),(739,990912327095312498),(742,569514683359254693258908262431),(759,14698094737),(761,15436013683),(763,711649014735487006),(764,16174973137),(775,1116972981198831730),(779,391843406298734618),(790,837756400364838942),(795,16644677784),(824,292764215570325529),(836,68727396458543),(844,14630740083),(845,15704481907),(847,83571139043352),(851,391845605254864921),(854,119854485848151),(856,136350046019614),(859,9187537018878160076914),(862,4169428061659701960721),(864,136905372786861),(886,864778000343957537),(917,1053955570690605103),(927,508950193299922958),(928,517974437200093243),(945,8855121769602073616408),(949,10670751777),(951,74962256289203564012945438),(953,131956832059503),(964,113813144690803),(973,837769594168786998),(977,4464621008333423632416),(986,68727396483179),(987,16644489335),(988,136354878374007),(992,113812742217870),(993,1035914783901990942),(998,247715573772001294),(1009,80273610948732),(1010,864771402066083904),(1022,100066162303006),(1024,12214829175),(1028,1116992773750186014),(1029,1080977170870689822),(1034,1116998272918937664),(1037,35738154827808),(1041,136904634491087),(1049,1058466323184050376),(1050,128655075270710),(1053,1035941174596984862),(1060,1053928081825734717),(1061,927847083804196911),(1072,4169428079254035619857),(1077,562985691307573277),(1078,1085496718383489169),(1081,569508638951760779115179466784),(1091,1116979576859156510),(1092,9150639008432972570679),(1099,644075223075119142),(1103,119859653337152),(1106,1116976274834137143),(1110,4353895502947090292758),(1115,1058466322848465038),(1120,8855364983772758269967),(1134,1035941176207663182),(1137,1080943079768596527),(1139,14832853192),(1141,1085496717980852429),(1155,7600923336367873310753),(1158,131956026073200),(1163,391843406298734606),(1166,13826056343),(1175,355820106770759697),(1184,1121528813870252208),(1186,98968060395688),(1187,1085496168627806416),(1192,1035933475599663168),(1200,126458467934310),(1203,1085494518957400233),(1207,127558852821198),(1223,132505044336775),(1230,132506856513737),(1236,1058472370229600461),(1244,1121528813870244013),(1254,1058466323251216591),(1255,8255332438),(1256,8486213898726973644817),(1258,7600878300365559554063),(1259,1121528814205984976),(1266,562985691509030944),(1278,2914833287466285522969),(1279,7637771781922016583734),(1283,72543149586752627638919200),(1284,704545),(1286,4169256924873861890073),(1291,3837386685927263756335),(1310,129207784546474),(1321,1085496168627699915),(1330,414381198463688730),(1333,1121530463137489065),(1342,409845160357371918),(1343,1040448076048335047),(1355,292759816382890001),(1356,4390716941745265041422),(1363,4612194960922563051549),(1367,1058470171944542378),(1372,127008760782983),(1375,16174522521),(1384,8855274911783164182555),(1386,119858982215770),(1401,132506722140336),(1418,1058466322848104590),(1425,1117019159747502185),(1448,1040418382992457758),(1449,1040418383730794526),(1450,70728875539728028401917966),(1451,132505916399761),(1456,8486430115490425069607),(1457,128658296397871),(1466,8633913996085943459883),(1475,16711393425),(1484,1080969473349263407),(1485,128656685785135),(1487,8486213926217247629345),(1488,463918595744325646),(1494,6715173337014974275610),(1499,1058466322915647623),(1504,1121530463808970936),(1513,55011733134119581199417375),(1524,544971292731113504),(1526,355820107844632593),(1527,136905372696736),(1546,131957099815024),(1550,1121528812259319953),(1551,126457662529583),(1554,15436529783),(1557,1085496717980688557),(1561,510089331340244634863277563936),(1563,131955220668463),(1567,8855419025868774957083),(1571,510079054068505587746496315423),(1575,1058445978594369566),(1579,386280816944244037240253308944),(1586,3947895998188370518033),(1588,508942496047685664),(1591,1117019162029252638),(1600,126456051982451),(1605,1053944577990287390),(1611,8855491099955487432747),(1612,128653464657950),(1618,119856432111632),(1625,3210089279036695240729),(1627,1117007070220255384),(1630,3209945155602215018513),(1642,1040455771018895529),(1666,131949650665584),(1672,4464621008332886638617),(1694,116562125734023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x319402082f30c61 0x8c00487611036 0x22401d89e50066 0x21e011807504a6) (w 0x10cc47182f30cd1 0xa43a4876713ca 0x1fc0448075010e 0x24045807b0126)) (q (w 0xec07d80330376 0x3fc33c403b8046 0x2401d80758cee 0xcc004806f0046) (w 0x1d6429187408077 0x127c011814d0e9e 0x1b65b1806c80f7 0x24203fca5307ad))) (q (q (w 0x335404c8087811e 0x139c4a08a53084a 0xb4425584cb1372 0x148c1d6408987de) (w 0x8c01980350de6 0x1ec06582668117 0xcc01a803b0112 0x17cc00480230116)) (q (w 0x1b62f9802300da 0x335404c808717dd 0x25045298947084a 0x1b426589b909ce) (w 0xcc01180350012 0xca036c03b07de 0x20a021c03b0086 0x8c0218b630956)))) (q (q (q (w 0xba021c03b0066 0x6f4535808509d6 0x2fbc047896705ae 0x102c1d7850f03d2) (w 0x10fc05384490852 0x26e422289d71282 0x2403680430996 0xcc0118035008e)) (q (w 0x24037803b07de 0x134366402f8066 0x1b6c291828c806b 0xcc0dd8023001a) (w 0x1b3a01dc02f065e 0xd60068009006a 0x8e017832f0046 0x10e006832f078d))) (q (q (w 0x10a45f7815100fd 0x8c1f784cb09ce 0xbc019803b088a 0x8e006802f0ed6) (w 0xd4015402f846a 0x17cc01780108067 0x2400080748023 0x8c3b982670056)) (q (w 0x240008c6e805f 0x11e2bc80928077 0xe2026c0090e12 0x1bac379861d07c2) (w 0x8c3b986f70cee 0x27943ac40398056 0x2e6401c80930af2 0xec2db8009170e))))) (q (q (q (q (w 0xe6015802f009a 0x24a023c0470de5 0x136c0b1404d90e6 0x16dc004804d0bde) (w 0x8c0158011005e 0x8c02f40118072 0x3c4023802e8057 0xcc1978011005e)) (q (w 0x8c00683028023 0xbe00d81bb06d2 0x16946454033806a 0x401480358c5a) (w 0xbc61b832f0012 0x99c00880330046 0xbe011802f186e 0xce00480010d62))) (q (q (w 0x2436780310d99 0x6c019832f001a 0x6e00680330a52 0x19642f780170125) (w 0x3430d86cd0212 0x24c21986e4802f 0x3d449780170dae 0x42436986750cb2)) (q (w 0x3400486cf0d9a 0x5e1b4802f0046 0x42433a89d5023d 0xc6011800d0d9a) (w 0x2a019c1ed005d 0x1a9c32e403980e6 0x2437386790c7e 0x24020404798d2)))) (q (q (q (w 0x2e1c2f780470083 0x11e00d80170126 0x8c3208cbd0c41 0x32cc39f8610809b) (w 0x8c26d804d1532 0x136c224814b009b 0x8c00480471732 0xe4049802f0b7a)) (q (w 0x6c00b80310066 0x10463440478022 0x6c023802b170e 0x126433e405f802e) (w 0x13401184db0cee 0xac129805f0892 0xcc0498039008e 0xbc00880170062))) (q (q (w 0x2e1c568402b8036 0x325c5f681470c56 0x6c00880330072 0x24386800d0dbe) (w 0x5c46086870e5a 0x5ea00bc0230056 0xae21f844511ce 0x2c0208c690581)) (q (w 0x245c382df0056 0xcc00b801b0022 0xc65ba8bec805f 0x1b3c369861b00d2) (w 0xbc011800d0012 0xcc00b801105be 0x6e00b832f0036 0x1b3c36980310c35)))))) (q (q (q (q (q (w 0xc6011800d0012 0x6c00582df065e 0x5c0088033005e 0x4600b800d0a52) (w 0x8c40586b10591 0x14419780090002 0xcda00bc00d0022 0x1124107401b970e)) (q (w 0x6c00880170012 0x5e00880170012 0x4400b800d0ed5 0x20ec01d82c88023) (w 0x5e00480010046 0xd400a852500e1 0x24000867d002e 0x341cd40018046))) (q (q (w 0x200ac3690046 0x99c00040178892 0x309200ac0150037 0x1c2200ac01506d2) (w 0x307c00d85790b9a 0x24c00b80150046 0x20ec3e140158012 0x40dd8023002a)) (q (w 0x12fc1c88424802b 0x5400084cb0046 0x29c08440178022 0x55c12f818d03d2) (w 0x1b04265800d0012 0x275c1dc8bef0892 0x4421f85f90816 0x247415f40098002)))) (q (q (q (w 0x2f040e981dd085a 0x2ac05382d503d2 0x1b04579896f0012 0x132c0118017087e) (w 0x600880150002 0x10c000400985be 0x1b4c1428000802b 0x1e6a00bc00d0046)) (q (w 0xcbc00680170f6e 0x844146401b8002 0x6ec01582df0062 0x6c0008017002a) (w 0x3094132402b8022 0x5c00a800b0dca 0x56006802b0dae 0xc45ab846b14c9))) (q (q (w 0x5436e83850012 0x196401586d701f2 0x3436686d300ee 0x6c00080110046) (w 0xb9c000c001065e 0x3618f80008013 0x2008c27d0001 0x47400040158846)) (q (w 0x6e1938000802f 0x2011c2fb0001 0x155c000402b8656 0xc62e38000805f) (w 0x14a019c1fb0001 0x30ac00040098012 0xe60888000806b 0x201dc1370001))))) (q (q (q (q (w 0xb14389400185d2 0x16543b640418b26 0x164c38940438e9a 0x1060208888808f) (w 0x2b52026c0b70e21 0x2605188010012 0x28a029c2450045 0x3204029405f9866)) (q (w 0x2c8c50b873280a7 0x164468286e50eb2 0x1a6434d80d7139e 0x9c3894069893e) (w 0x1b63e68646804f 0x412038c3f50db5 0x1d140a48a7d018a 0x127c60f88eb06ee))) (q (q (w 0x8a039c0230a46 0x594082407587ea 0x273a03bc70902c2 0x2c54399407b922e) (w 0x8c03d805b00ce 0x20e2c8869b0d32 0x4c18e8abf0d3d 0x39431340858b22)) (q (w 0x19c4323822b00ba 0x8a417040878046 0x1a0c0118c1f010e 0x14c64080290e12) (w 0x110c0364087801a 0x127c60f822511d6 0x320404380290046 0x522036c68300a6)))) (q (q (q (w 0x191c06286710442 0x1b40f28a3d0886 0x1c24341849f0046 0x2fa43ab406d801a) (w 0x1b6006870900da 0x1b4014822500e5 0x1a0c0298c810046 0x1c4640802307ea)) (q (w 0x8c1db8c810046 0x1a3404180539902 0x1b61e380530b22 0x18401183f500ed) (w 0x1b40068c810046 0x186036800d010a 0xa42c8802700d1 0x39c0368c81001a))) (q (q (w 0x1a32013c02300c2 0x14c2c889cf175a 0x1962013c02701e6 0x8a4158405394fa) (w 0x1862bb88a50686 0x1a34034cb530051 0x19f42928577004e 0x68a036c02305c2)) (q (w 0x16441a140718b22 0x8c03680670e66 0x894338804880e7 0x1c4265886d00e6) (w 0x136c013800d0e02 0x1b401180670e66 0x89400682968093 0x1b4033804900e6))))))) (q (q (q (q (q (q (w 0x2d4c09140498046 0x8c024868d0cfa 0x8a024c577004e 0x12434d85770e56) (w 0x5c1b387e28093 0x1ec02d8b15116e 0x164434c869b0836 0x9c024834300db)) (q (w 0x22dc1b3819c80e3 0x16600180d700b2 0x1640a28b87187d 0x4ec13d80a301a2) (w 0x8c03885190e1a 0xb8402d806d0aee 0x8c02b80270092 0x9c024806d0aee))) (q (q (w 0x71c34c4057801a 0x1b60e3804880b3 0x187c27281830cb9 0x315c31240718e0a) (w 0x1c403081870536 0x344273806d007a 0xb8402d805d0146 0x12402b80590046)) (q (w 0x5c0074059804e 0x7dc58a836707e6 0x162007c003116e 0x10842254017801a) (w 0x26742e188e706b6 0x61c01640598146 0x16401e807100c2 0x15dc0a4805b00ba)))) (q (q (q (w 0x34402b814f0d36 0x12400b84250146 0x5e0068023004e 0x8c343851900d1) (w 0xf60d08022805b 0x9c2bb802d0d19 0xfb4435402d802e 0x120402740578cf2)) (q (w 0x2afc329805706ca 0x221c345853f0c6a 0x124016867f09ce 0x1e400b80270d1a) (w 0x8c2bb80170d1a 0xca00bc01b078e 0x2cc00b4027873a 0x234318402d801a))) (q (q (w 0x4c32885ef0072 0xb400b815b0b22 0x19442f786308027 0x15d40098028805b) (w 0x8c61b80171412 0x5c5048575000e 0xa2003c023186e 0x8c4258013810a)) (q (w 0x3400b8a090aea 0x15d40094033800e 0xcd407085251412 0x8c00380170066) (w 0x4e3568a08800f 0x56c01c8317002d 0x1aa019c00d002e 0x4c28c870d02ca))))) (q (q (q (q (w 0x1c019802300a2 0x4e006801b002e 0xdc422d803f02a9 0x32dc3c4846b08e6) (w 0x1bc24986ed0c6e 0x56c03e83f30102 0x1c00980171412 0x16443464007801a)) (q (w 0x15d401e4013800e 0x1c00980171412 0x1a341b9868a8027 0x4c10e8115157e) (w 0x1c00b815b0cf2 0x21843864007801a 0x4e38087090c3e 0x1c02003c02b000d))) (q (q (w 0x18fc33c86cf13fa 0x190416186d2802f 0xf60a080228067 0x5d435b84d11065) (w 0x8c1bc8037806e 0xfe003800b07f6 0x8c01e8001140d 0x31a01ec0070b4a)) (q (w 0x2c05684730076 0x444a24049800e 0x16841ad84cf0a8e 0xf401a83c50152) (w 0x2c01f829f0092 0x1c01183fb072e 0x18d41618674807b 0x5e00b8022807f)))) (q (q (q (w 0x13e01180670415 0x1b4c5b088dd17a5 0x15e01e8023009e 0x1a0c0db83970561) (w 0x15c33a8c4f00b3 0x202bc03d0046 0x5c02b8033072e 0x600b8057007e)) (q (w 0xa7c02688ad173d 0x83c1cb8c25170e 0x450480ad00a2 0x6c0038023007a) (w 0x15f44ea81488003 0x9a41398490802f 0x9ac0ea403383e2 0xf60118b9b0912))) (q (q (w 0xa201fc2690051 0x1a24346404d906a 0xf4027870080af 0xe5c00b83970002) (w 0x1c4a00bc0230146 0x8c5cd870b0f6a 0x59401f403d8afa 0x2824028857d007a)) (q (w 0x8c0008b9b002e 0x8c5cd8024802f 0x6c00080170ffa 0xf2401140018056) (w 0x1c241b18710802f 0x1b8a01ec63f0d9e 0x8c31d86df1a22 0x13e1fd80d6807f)))))) (q (q (q (q (q (w 0x3ec5068c1503a9 0x187a030c57d0046 0x52402d805d0f82 0x19e33c87e506ce) (w 0x15f403082690ec5 0x2a9c32c40618046 0x18436f81090dca 0xc403380230036)) (q (w 0xc027844511ce 0x6c1cb80a30046 0x2432030c0070002 0x19e01181d5141a) (w 0x8c03383b30ec5 0x1c030800a80cf 0x1ac07d83e880d7 0x6c01180610012))) (q (q (w 0xc44c7801e80c3 0x132c1f788e714a6 0xc003845d133a 0x1fa00fc00100c2) (w 0x19e40a4805b06fe 0x19241be86dc8063 0x1174014806b8a3e 0x167c003801b0046)) (q (w 0xa2036c00708ba 0xc4036807182be 0xe5c00f80090b3e 0x8c030845d0996) (w 0x2600380010036 0x254200fc0011046 0x2542018c70b008e 0x18600f8009113e)))) (q (q (q (w 0x954011854105b1 0x1ce48680e280db 0x1b431a85650ce9 0x39c612807304a6) (w 0x39c030806d8046 0x7c004801b0046 0x1c24291806080e7 0x112030c0090046)) (q (w 0x14f41eb835709e2 0xfcc125805b0a1a 0x32943388917183a 0x8c0ea8a970766) (w 0x167c15a80070036 0x6c61280a303aa 0x148c1be8646808b 0x692022c023008a))) (q (q (w 0xe5c011804502be 0x116003801b184a 0x1b5c372852304c9 0x18461280450db6) (w 0x8c004801f00e6 0x40a004c0010036 0x1c1438586170042 0x6c36785950b26)) (q (w 0x1174386401f800e 0xa428f85190e16 0x205401180a3003e 0x400d87130012) (w 0x2c5200fc679000e 0x165407987050042 0x148c4a88031028a 0x1c4c062801f0e12))))) (q (q (q (q (w 0x8c33c863f0d9e 0x7e00380010036 0x3c0178ab90c1d 0x1c1fd804f0732) (w 0xcc0ea400f8006 0xe5c54b800f009a 0x400d80090046 0x19c01f4031803e)) (q (w 0x151c53f40338036 0x6c0118015025e 0x7644a24015800e 0x16cc29c83bf0022) (w 0x23ac00a800506ce 0x9c0198005806a 0xfa4003800107f6 0x4600f80090062))) (q (q (w 0x56004801b0f6d 0xfec00780270009 0x9ec1cb8a9700d6 0x5400885b90a32) (w 0x400d80090046 0x15a002c007003e 0x8c0028b511012 0x16003801b0012)) (q (w 0x3e000801b01a9 0x34444ff80990dbd 0x3c31d86e30c36 0x6c54b8399005e) (w 0x3e01180070002 0x10f425880a50039 0x19403183d906ba 0x245c0a283f300b6)))) (q (q (q (w 0x1ee40ea8961194a 0x8c54b80070036 0x1384007806d04aa 0xe5c05180050f72) (w 0x7c000801b0012 0x1ee41b781d48003 0x28c000804d0036 0x143dc801f053e)) (q (w 0xdf2000c01b0012 0x148c36d8647018a 0x1400f80230002 0x1c401140018036) (w 0x16433a400f800e 0xa7c00287b90002 0x600d80230012 0x8c02486890e15))) (q (q (w 0x284389801b0f6e 0x2824011803d0002 0x1600080a10036 0x9a4324851f0031) (w 0x6c05080230092 0x26000800502ca 0x8c004804b173d 0x28414f80511412)) (q (w 0x26002801b0002 0x1a340348363173d 0x14004815f0c6a 0x14405081910f6e) (w 0x6c01180011412 0x6006802b000e 0x1600b8489070d 0xda004c27f0eb1)))))))) (q (q (q (q (q (w 0x8c1bc8211009e 0x4600383fb0036 0x1d200ac4770075 0x5e38987050b2a) (w 0x1605180d10009 0x2a00cc3510dc9 0x2008c0070022 0x17c011401d8892)) (q (w 0x9e20789cc803f 0x8400f81f701b6 0x17bc623401f800e 0x186a010c0230002) (w 0x196418985ef03c6 0x8c01086e50212 0x67455740218002 0x9c06d8bb70332))) (q (q (w 0x841cc8003005e 0x7e003801f0146 0x2c3dc80170e11 0x5e00e8007003e) (w 0x2c3dc80050045 0x1600e8007003e 0x1b5c08489d500a5 0x1600f8023000a)) (q (w 0x5a431280f70c25 0xc63d1862e8043 0x41f889a9080d 0x4ea019c0070016) (w 0xcc0a4805d0062 0x7c00b80050046 0x5e05180d1003a 0x5c55f80e50041)))) (q (q (q (w 0x401180a301a2 0x62002c005003e 0x1436b86db0a46 0x7400f800b0f72) (w 0x194a002c0070046 0x206c3438313157e 0x944000867d10c2 0x17da00bc0230c2a)) (q (w 0xc013802f1a7a 0x5a001c0070732 0xc34680a302a6 0x169434186790002) (w 0x313c0d28005000e 0x1c011800502be 0x2e844e840058036 0xb8c00983dd091e))) (q (q (w 0x445c3830b120e 0x28240ad802300de 0x140568001157e 0x542034011800e) (w 0x1c00280ad0002 0x13240bf81708027 0x1c2438886bd036e 0x3a400380230e1a)) (q (w 0xa200aca090002 0x282400bc57d12c2 0x4c0058023012a 0x6c0288001157e) (w 0x660028007015a 0xa402181311219 0x7e504857d06be 0x6400f83870051))))) (q (q (q (q (w 0x8c04a8a090afa 0x455f80110026 0x1c056801b00a2 0x5c0284019800a) (w 0x2540058a090036 0x40118007157e 0x1541298896802f 0x2afc04a8ca5121a)) (q (w 0x8c0db8001000e 0x59c00c80170052 0x4c0058095002a 0x15f409584e10046) (w 0x6c55f8a0900a2 0x1c00280ad02b6 0x692005c0110002 0x1a0c0db876f0006))) (q (q (w 0x44005815f0b4a 0x6c028857d157e 0x8c0028a09015a 0x3052001c001000e) (w 0x7fa002c1ff0f46 0x3264007400b8082 0x3e0018675033e 0x2122008c0470e15)) (q (w 0x2a5c55f802d0b26 0x28c0688339000a 0x3a4011801d0016 0x4441a859f0002) (w 0x160018c990006 0xc01188150465 0x2d52005c01d000a 0x46014851f0136)))) (q (q (q (w 0x1edc005800503a9 0x39407d400b803a 0x4011800b1736 0x28c3db80110006) (w 0x140018023003a 0x56c01c4005801e 0x42c0038005015a 0x2b455f80fb0afa)) (q (w 0xc0118001000e 0x2e0028a0900a2 0x2413981b70225 0x344001802303e2) (w 0x2c0028a0900a2 0x3ec028857d0052 0x400380ad157e 0x8c0028a090006))) (q (w 0x15f455f80fb004a 0x1450480ad00a2 0xc00080070046 0x6802b0036) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h95 h97 h107 h108 h112 h114 h126 h136
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1074,(R u112 Z2057 112),Z3756⟩,⟨Z345,Z1274,(R u63 Z2396 63),Z3971⟩,⟨Z633,(R Z1498 u125 125),Z2753,Z4067⟩,⟨(R u112 Z816 112),Z1852,(R (R Z3092 u44 44) u188 188),(R u112 Z816 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1132,(R u108 (R u98 Z2145 98) 108),Z3906⟩,⟨(R u1 Z421 1),Z1341,(R (R Z2539 u97 97) u114 114),(R Z3995 u107 107)⟩,⟨Z665,(R u127 (R u95 Z1586 95) 127),(R u63 Z2823 63),Z4099⟩,⟨(R u82 Z901 82),(R Z1900 u97 97),(R u63 Z3139 63),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u95 Z1166 95),(R u112 (R u108 Z2262 108) 112),Z3928⟩,⟨Z512,Z1394,(R Z2644 u123 123),Z4028⟩,⟨Z739,(R u95 Z1635 95),(R Z2911 u128 128),(R Z4122 u107 107)⟩,⟨Z961,Z1958,(R u63 Z3244 63),Z961⟩⟩,⟨⟨Z310,Z1217,(R (R Z2323 u111 111) u125 125),(R Z3950 u107 107)⟩,⟨(R Z561 u107 107),Z1439,Z2700,Z4047⟩,⟨Z780,Z1778,Z2994,(R Z4161 u126 126)⟩,⟨(R u82 Z1011 82),Z2021,Z3489,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1103 82),Z2076,Z3813⟩,⟨Z350,Z1283,(R u63 Z2402 63),Z3978⟩,⟨Z647,Z1507,Z2783,Z4073⟩,⟨(R u112 Z822 112),Z1875,(R u108 Z3111 108),(R u112 Z822 112)⟩⟩,⟨⟨Z139,Z1148,(R u108 (R u98 Z2154 98) 108),Z3913⟩,⟨(R u65 Z440 65),Z1355,Z2603,Z4008⟩,⟨Z670,(R u127 (R u95 Z1594 95) 127),(R Z2880 u184 184),Z4108⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R Z3200 u190 190),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1178 u119 119),(R u112 (R u108 Z2268 108) 112),Z3935⟩,⟨Z522,Z1404,Z2652,Z4032⟩,⟨(R (R Z749 u31 31) u143 143),(R Z1658 u128 128),(R Z2934 u185 185),Z4129⟩,⟨Z965,(R Z1983 u167 167),(R u63 Z3268 63),Z965⟩⟩,⟨⟨Z328,Z1225,(R (R Z2328 u111 111) u125 125),Z3957⟩,⟨Z565,Z1456,(R Z2721 u181 181),Z4051⟩,⟨Z788,(R (R Z1793 u97 97) u107 107),(R (R Z3017 u114 114) u126 126),Z4165⟩,⟨Z1043,(R u112 Z2042 112),Z3505,Z1043⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1113 82),Z2097,Z3895⟩,⟨Z393,(R u82 Z1316 82),(R u112 (R u108 Z2479 108) 112),Z3983⟩,⟨Z654,Z1515,(R (R Z2805 u114 114) u126 126),Z4077⟩,⟨(R u18 (R u1 Z836 1) 18),Z1882,(R u63 Z3125 63),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1154 u31 31) u151 151),Z2183,(R Z3917 u126 126)⟩,⟨(R u65 Z447 65),(R (R Z1366 u31 31) u155 155),(R Z2620 u179 179),(R Z4016 u126 126)⟩,⟨Z718,(R u127 (R u95 Z1599 95) 127),Z2897,Z4112⟩,⟨Z922,(R u98 Z1938 98),(R u63 Z3233 63),Z922⟩⟩,⟨⟨Z275,Z1190,Z2295,(R Z3939 u126 126)⟩,⟨Z531,Z1418,Z2681,Z4036⟩,⟨(R u95 Z758 95),(R u34 (R u1 Z1669 1) 34),Z2948,Z4153⟩,⟨(R u18 Z972 18),Z1997,Z3317,(R u18 Z972 18)⟩⟩,⟨⟨Z333,Z1229,(R u112 Z2357 112),Z3962⟩,⟨Z612,(R (R Z1469 u31 31) u157 157),Z2732,Z4057⟩,⟨(R Z803 u48 48),(R u108 (R u98 Z1827 98) 108),(R u63 Z3025 63),(R Z803 u48 48)⟩,⟨Z1057,(R u112 Z2046 112),Z3559,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1120 82),(R (R Z2112 u97 97) u107 107),Z3900⟩,⟨Z404,(R u82 Z1329 82),Z2513,Z3987⟩,⟨Z659,Z1538,(R u63 Z2815 63),Z4083⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,(R u63 Z3135 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1158,(R (R Z2193 u44 44) u171 171),Z3922⟩,⟨Z455,(R u95 Z1378 95),Z2636,Z4020⟩,⟨Z722,(R (R Z1629 u31 31) u160 160),(R (R Z2906 u119 119) u128 128),(R Z4118 u107 107)⟩,⟨Z940,(R u98 Z1948 98),(R u63 Z3238 63),Z940⟩⟩,⟨⟨(R Z296 u66 66),Z1199,(R Z2302 u173 173),Z3944⟩,⟨Z546,Z1430,Z2692,Z4042⟩,⟨(R Z772 u111 111),(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),(R Z4157 u126 126)⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z3325,(R u82 Z1000 82)⟩⟩,⟨⟨Z341,Z1260,(R u112 Z2368 112),Z3966⟩,⟨Z628,(R u95 Z1484 95),(R (R Z2748 u119 119) u125 125),Z4062⟩,⟨(R u112 Z810 112),(R u98 Z1837 98),(R u63 Z3035 63),(R u112 Z810 112)⟩,⟨Z1065,Z2053,Z3632,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1077 18),Z2060,Z3765⟩,⟨Z346,Z1277,(R u63 Z2398 63),Z3975⟩,⟨Z634,Z1500,Z2755,(R Z4068 u107 107)⟩,⟨(R u112 Z818 112),Z1854,(R Z3093 u188 188),(R u112 Z818 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1136,(R u98 Z2148 98),(R Z3907 u107 107)⟩,⟨(R u1 Z423 1),Z1349,(R u34 (R u18 Z2551 18) 34),(R Z3996 u107 107)⟩,⟨Z667,(R u127 (R u95 Z1588 95) 127),(R u63 Z2824 63),(R Z4101 u126 126)⟩,⟨(R u82 Z902 82),(R Z1901 u97 97),(R u63 Z3140 63),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1167,(R u108 Z2265 108),(R Z3929 u107 107)⟩,⟨Z517,Z1400,(R (R Z2645 u119 119) u123 123),Z4029⟩,⟨(R Z746 u143 143),(R u95 Z1637 95),Z2912,(R (R Z4123 u107 107) u126 126)⟩,⟨Z962,Z1977,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z962⟩⟩,⟨⟨Z314,Z1218,(R Z2324 u111 111),Z3951⟩,⟨(R Z562 u107 107),Z1441,Z2703,Z4048⟩,⟨Z782,Z1779,Z2995,Z4162⟩,⟨(R u82 Z1012 82),(R u112 Z2039 112),Z3491,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1107 82),Z2077,Z3854⟩,⟨Z351,Z1286,(R u112 (R u108 Z2472 108) 112),Z3979⟩,⟨Z648,Z1509,Z2789,Z4074⟩,⟨(R u112 Z823 112),Z1877,Z3112,(R u112 Z823 112)⟩⟩,⟨⟨Z172,(R (R Z1150 u31 31) u151 151),(R u108 (R u98 Z2157 98) 108),Z3914⟩,⟨(R u65 Z441 65),Z1356,(R Z2615 u179 179),Z4010⟩,⟨Z671,(R u127 (R u95 Z1595 95) 127),(R Z2881 u184 184),Z4109⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R Z3201 u190 190),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R u108 Z2269 108),Z3936⟩,⟨Z524,Z1407,Z2678,(R Z4033 u126 126)⟩,⟨(R (R Z750 u31 31) u143 143),(R u34 (R u1 Z1663 1) 34),(R Z2935 u185 185),Z4130⟩,⟨Z966,(R Z1984 u167 167),(R u63 Z3269 63),Z966⟩⟩,⟨⟨Z330,Z1226,Z2329,Z3958⟩,⟨(R u108 Z595 108),Z1457,(R Z2722 u181 181),Z4053⟩,⟨Z789,(R (R Z1794 u97 97) u107 107),(R u63 Z3019 63),(R Z4166 u126 126)⟩,⟨Z1046,Z2043,Z3524,Z1046⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1114 82),Z2100,Z3896⟩,⟨Z401,(R u82 Z1319 82),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3984⟩,⟨Z656,Z1516,(R u63 Z2808 63),(R Z4078 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,(R u63 Z3126 63),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1155 u31 31) u151 151),Z2186,Z3918⟩,⟨(R u65 Z449 65),(R (R Z1367 u31 31) u155 155),Z2623,Z4017⟩,⟨Z719,(R u95 Z1600 95),Z2898,(R Z4113 u126 126)⟩,⟨Z926,(R u98 Z1942 98),(R u63 Z3234 63),Z926⟩⟩,⟨⟨Z282,Z1191,(R Z2297 u173 173),Z3940⟩,⟨Z539,Z1423,Z2682,Z4038⟩,⟨Z761,(R u34 (R Z1729 u2 2) 34),Z2958,Z4154⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z3318,(R u82 Z997 82)⟩⟩,⟨⟨Z334,Z1235,(R u112 Z2359 112),Z3963⟩,⟨Z618,(R (R Z1470 u31 31) u157 157),Z2736,Z4059⟩,⟨Z804,(R u98 Z1828 98),(R u63 Z3029 63),Z804⟩,⟨Z1058,Z2047,Z3560,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1121 82),(R (R Z2114 u97 97) u107 107),Z3901⟩,⟨Z405,(R u82 Z1331 82),Z2525,Z3988⟩,⟨Z660,Z1540,(R u63 Z2817 63),Z4091⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,(R u63 Z3136 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u95 Z1160 95),(R (R Z2195 u44 44) u171 171),Z3923⟩,⟨Z486,(R u95 Z1379 95),(R (R Z2641 u119 119) u123 123),Z4022⟩,⟨Z723,(R (R Z1630 u31 31) u160 160),(R (R Z2907 u119 119) u128 128),(R Z4119 u107 107)⟩,⟨Z950,(R u98 Z1949 98),(R u63 Z3239 63),Z950⟩⟩,⟨⟨Z300,Z1202,Z2307,Z3945⟩,⟨Z550,Z1433,(R Z2696 u114 114),Z4044⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2964 u123 123) u125 125),Z4158⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z3327,(R u82 Z1007 82)⟩⟩,⟨⟨Z342,Z1265,(R u112 Z2370 112),Z3967⟩,⟨Z630,(R u95 Z1485 95),(R Z2749 u119 119),Z4063⟩,⟨(R u112 Z812 112),(R u108 (R u98 Z1839 98) 108),(R u63 Z3036 63),(R u112 Z812 112)⟩,⟨Z1069,(R u112 Z2054 112),Z3665,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1082 18),Z2064,Z3773⟩,⟨Z347,Z1280,(R u63 Z2399 63),Z3976⟩,⟨Z645,Z1503,Z2776,Z4069⟩,⟨(R u112 Z819 112),Z1866,(R (R Z3094 u44 44) u188 188),(R u112 Z819 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1139,(R u98 Z2151 98),Z3908⟩,⟨(R u1 Z424 1),Z1350,(R u34 (R u18 Z2560 18) 34),Z3998⟩,⟨Z668,(R u127 (R u95 Z1589 95) 127),(R u63 Z2826 63),(R Z4103 u107 107)⟩,⟨(R u82 Z903 82),(R Z1903 u97 97),(R Z3198 u190 190),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1169 95),(R u112 (R u108 Z2266 108) 112),Z3930⟩,⟨Z518,Z1401,(R (R Z2646 u119 119) u123 123),Z4030⟩,⟨(R (R Z747 u31 31) u143 143),(R u95 Z1638 95),Z2928,Z4127⟩,⟨Z963,(R Z1979 u167 167),(R u63 Z3265 63),Z963⟩⟩,⟨⟨Z317,Z1223,(R (R Z2325 u111 111) u125 125),Z3955⟩,⟨(R Z563 u107 107),Z1444,Z2710,(R Z4049 u126 126)⟩,⟨Z783,Z1782,Z3001,Z4163⟩,⟨Z1023,Z2040,Z3493,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1108 82),Z2089,Z3866⟩,⟨Z352,(R u18 Z1290 18),(R u112 (R u108 Z2474 108) 112),(R Z3980 u126 126)⟩,⟨Z651,Z1510,Z2795,Z4075⟩,⟨Z824,Z1880,(R u108 Z3117 108),Z824⟩⟩,⟨⟨Z185,(R (R Z1151 u31 31) u151 151),(R u108 (R u98 Z2158 98) 108),Z3915⟩,⟨(R u65 Z443 65),(R (R Z1363 u31 31) u155 155),(R Z2616 u179 179),Z4014⟩,⟨(R Z695 u142 142),(R u127 (R u95 Z1597 95) 127),(R Z2883 u184 184),Z4110⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1936 98),(R Z3202 u190 190),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z239 65),Z1184,(R u108 (R Z2273 u107 107) 108),Z3937⟩,⟨Z529,Z1412,Z2679,Z4034⟩,⟨Z752,(R u34 (R u1 Z1666 1) 34),(R Z2938 u185 185),Z4131⟩,⟨Z967,Z1985,(R u63 Z3271 63),Z967⟩⟩,⟨⟨Z331,Z1227,Z2339,Z3959⟩,⟨(R u108 Z598 108),Z1466,(R Z2724 u181 181),(R Z4054 u107 107)⟩,⟨Z791,(R (R Z1796 u97 97) u107 107),(R u63 Z3023 63),(R Z4167 u126 126)⟩,⟨Z1048,Z2044,Z3525,Z1048⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),Z2109,Z3897⟩,⟨Z402,(R u82 Z1322 82),Z2488,Z3985⟩,⟨Z657,Z1532,(R u63 Z2811 63),Z4079⟩,⟨(R u18 (R u1 Z840 1) 18),Z1887,(R u63 Z3127 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1156,Z2190,Z3919⟩,⟨(R u65 Z450 65),(R u95 Z1368 95),Z2624,Z4018⟩,⟨Z720,Z1606,Z2901,(R Z4114 u107 107)⟩,⟨Z934,(R u98 Z1943 98),(R u63 Z3235 63),Z934⟩⟩,⟨⟨Z288,Z1192,(R Z2299 u173 173),Z3942⟩,⟨Z541,Z1424,Z2690,(R Z4039 u107 107)⟩,⟨(R u95 Z762 95),(R u98 Z1735 98),(R (R Z2959 u123 123) u125 125),Z4155⟩,⟨(R u82 Z998 82),(R Z2006 u111 111),Z3321,(R u82 Z998 82)⟩⟩,⟨⟨Z335,Z1248,Z2362,Z3964⟩,⟨Z621,(R (R Z1471 u31 31) u157 157),Z2745,Z4060⟩,⟨Z805,(R u98 Z1829 98),(R u63 Z3030 63),Z805⟩,⟨Z1059,(R u112 Z2051 112),Z3582,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1126,(R (R Z2116 u97 97) u107 107),Z3902⟩,⟨(R u1 Z417 1),(R u82 Z1332 82),(R (R Z2537 u97 97) u114 114),Z3991⟩,⟨Z663,(R Z1548 u126 126),(R u63 Z2820 63),Z4093⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,(R u63 Z3137 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1161,(R Z2196 u171 171),Z3924⟩,⟨Z498,(R u95 Z1384 95),(R (R Z2642 u119 119) u123 123),(R Z4023 u107 107)⟩,⟨Z724,(R (R Z1631 u31 31) u160 160),(R (R Z2909 u119 119) u128 128),(R Z4120 u107 107)⟩,⟨Z952,(R u98 Z1950 98),(R u63 Z3241 63),Z952⟩⟩,⟨⟨Z308,Z1212,Z2309,Z3946⟩,⟨Z555,Z1436,(R Z2697 u114 114),Z4045⟩,⟨Z778,Z1746,Z2965,Z4159⟩,⟨(R u82 Z1009 82),Z2011,Z3469,(R u82 Z1009 82)⟩⟩,⟨⟨Z343,Z1268,(R Z2380 u126 126),Z3969⟩,⟨Z631,(R u95 Z1487 95),(R (R Z2750 u119 119) u125 125),(R Z4064 u126 126)⟩,⟨(R u112 Z813 112),(R u108 (R u98 Z1840 98) 108),(R u63 Z3037 63),(R u112 Z813 112)⟩,⟨Z1070,(R u112 Z2055 112),Z3670,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1089 18),Z2065,Z3774⟩,⟨Z349,Z1282,(R u63 Z2401 63),Z3977⟩,⟨Z646,Z1504,Z2782,Z4071⟩,⟨(R u112 Z821 112),Z1867,(R (R Z3096 u44 44) u188 188),(R u112 Z821 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1142,(R u98 Z2152 98),Z3912⟩,⟨(R u65 Z434 65),Z1351,Z2594,Z4006⟩,⟨Z669,(R u127 (R u95 Z1592 95) 127),Z2859,Z4104⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R Z3199 u190 190),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1172 95),(R u112 (R u108 Z2267 108) 112),Z3934⟩,⟨Z519,Z1403,Z2647,Z4031⟩,⟨(R (R Z748 u31 31) u143 143),(R u95 Z1640 95),(R Z2933 u185 185),Z4128⟩,⟨Z964,(R Z1982 u167 167),(R u63 Z3266 63),Z964⟩⟩,⟨⟨Z320,Z1224,(R (R Z2326 u111 111) u125 125),Z3956⟩,⟨(R Z564 u107 107),Z1447,Z2716,Z4050⟩,⟨Z785,Z1791,(R (R Z3016 u114 114) u126 126),(R Z4164 u126 126)⟩,⟨Z1038,Z2041,Z3495,Z1038⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1109 82),Z2096,Z3868⟩,⟨Z387,(R u18 Z1293 18),(R u112 Z2476 112),Z3982⟩,⟨Z653,Z1513,(R (R Z2804 u114 114) u126 126),Z4076⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R (R Z3119 u123 123) u128 128),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1153 u31 31) u151 151),(R u98 Z2160 98),Z3916⟩,⟨(R u65 Z446 65),(R (R Z1364 u31 31) u155 155),(R Z2619 u179 179),(R Z4015 u126 126)⟩,⟨Z699,(R u127 (R u95 Z1598 95) 127),(R Z2884 u184 184),Z4111⟩,⟨Z917,(R u98 Z1937 98),(R u63 Z3232 63),Z917⟩⟩,⟨⟨Z262,Z1187,Z2276,Z3938⟩,⟨Z530,Z1413,Z2680,Z4035⟩,⟨(R u95 Z753 95),(R u34 (R u1 Z1668 1) 34),Z2947,(R Z4132 u126 126)⟩,⟨Z969,Z1988,(R u63 Z3273 63),Z969⟩⟩,⟨⟨Z332,Z1228,(R u112 Z2356 112),(R Z3960 u126 126)⟩,⟨(R u108 Z606 108),Z1467,(R Z2726 u181 181),Z4055⟩,⟨Z794,(R u98 Z1826 98),(R u63 Z3024 63),Z794⟩,⟨Z1053,(R u112 Z2045 112),Z3553,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1119 82),(R (R Z2111 u97 97) u107 107),Z3899⟩,⟨Z403,(R u82 Z1323 82),Z2499,Z3986⟩,⟨Z658,Z1534,(R u63 Z2814 63),(R Z4081 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1888,(R u63 Z3128 63),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1157 95),(R (R Z2191 u44 44) u171 171),Z3921⟩,⟨(R u65 Z452 65),(R u95 Z1372 95),Z2630,Z4019⟩,⟨Z721,(R (R Z1628 u31 31) u160 160),Z2904,(R Z4116 u107 107)⟩,⟨Z935,(R u98 Z1944 98),(R u63 Z3237 63),Z935⟩⟩,⟨⟨(R Z294 u66 66),Z1196,(R Z2300 u173 173),Z3943⟩,⟨Z543,Z1429,Z2691,Z4040⟩,⟨(R u95 Z767 95),(R u98 Z1736 98),(R (R Z2960 u123 123) u125 125),Z4156⟩,⟨(R u82 Z999 82),(R (R Z2008 u111 111) u119 119),Z3324,(R u82 Z999 82)⟩⟩,⟨⟨Z336,Z1259,Z2364,Z3965⟩,⟨Z622,(R (R Z1473 u31 31) u157 157),(R (R Z2747 u119 119) u125 125),Z4061⟩,⟨(R u112 Z807 112),(R u108 (R u98 Z1836 98) 108),(R u63 Z3031 63),(R u112 Z807 112)⟩,⟨Z1064,(R u112 Z2052 112),Z3613,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1129,Z2117,Z3903⟩,⟨(R u1 Z420 1),(R u82 Z1334 82),(R (R Z2538 u97 97) u114 114),Z3994⟩,⟨Z664,(R u127 (R u95 Z1583 95) 127),(R u63 Z2821 63),Z4095⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,(R u63 Z3138 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u95 Z1163 95),(R u112 (R u108 Z2261 108) 112),Z3925⟩,⟨(R Z509 u66 66),(R Z1391 u123 123),(R Z2643 u119 119),Z4024⟩,⟨Z735,(R u95 Z1634 95),(R (R Z2910 u119 119) u128 128),(R Z4121 u107 107)⟩,⟨Z953,Z1955,(R u63 Z3242 63),Z953⟩⟩,⟨⟨Z309,Z1215,Z2320,Z3949⟩,⟨(R Z560 u107 107),Z1438,(R Z2699 u114 114),Z4046⟩,⟨Z779,Z1763,Z2966,Z4160⟩,⟨(R u82 Z1010 82),Z2018,Z3488,(R u82 Z1010 82)⟩⟩,⟨⟨Z344,Z1271,(R u63 Z2394 63),(R Z3970 u107 107)⟩,⟨Z632,Z1490,(R (R Z2752 u119 119) u125 125),Z4065⟩,⟨Z814,(R u98 Z1841 98),Z3071,Z814⟩,⟨Z1072,Z2056,Z3706,Z1072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
