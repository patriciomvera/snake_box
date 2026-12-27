import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2569788 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 53328528777233) (lf 133057014022256) (lf 53328528777233) (lf 53328528777233)) (lf 68723839311917) (lf 1585320401323098192)) (node (node (lf 112710479093899) (lf 133050571571216) (lf 112710479093899) (lf 112710479093899)) (lf 8486322024707295297670) (lf 6912925767) (lf 130307900137643)) (node (node (lf 86321931657363) (lf 14362001443) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 5436416017) (lf 1693419987324829752)) (node (node (lf 50029725442067) (lf 15369502784) (lf 50029725442067) (lf 50029725442067)) (lf 1396146674501828630) (lf 66526963769431) (lf 3359007))) (node (node (node (lf 1543626759) (lf 3506535) (lf 1543626759) (lf 1543626759)) (lf 123705863938193) (lf 139100905971869) (lf 1089999767986790562)) (node (node (lf 3154239495) (lf 128653061865496) (lf 3154239495) (lf 3154239495)) (lf 15637881001) (lf 7047159881) (lf 139104127393965)) (node (node (lf 30238650327047) (lf 16912769148) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849705) (lf 1080978823225868432) (lf 942171)) (node (node (lf 837756402579759242) (lf 16912449603) (lf 837756402579759242) (lf 837756402579759242)) (lf 35737953558569) (lf 119311441666201) (lf 3244331))) (node (node (node (lf 84122371432583) (lf 3539313) (lf 84122371432583) (lf 84122371432583)) (lf 434221) (lf 35738222010417) (lf 127558852821158)) (node (node (lf 97317584773263) (lf 128653330300956) (lf 97317584773263) (lf 97317584773263)) (lf 8633859947400709554314) (lf 99740291233316286277107722) (lf 1085497268139327664)) (node (node (lf 6715326495144419672198) (lf 102266795671606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 63225610002451) (lf 5704933397) (lf 139104664395965)) (node (node (lf 6936696433977169445004) (lf 16107044954) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614297241) (lf 6241869851) (lf 3522871))) (node (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (lf 30239724199943) (lf 680003) (lf 136904835915945)) (node (node (lf 5570453523) (lf 15369224222) (lf 5570453523) (lf 5570453523)) (lf 15906250925) (lf 15906513101) (lf 139104933028083)) (node (node (lf 101715094446217) (lf 117660227125306) (lf 101715094446217) (lf 101715094446217)) (lf 3825639445) (lf 1761367) (lf 3482023)) (node (node (lf 720663361889681550) (lf 16107044965) (lf 720663361889681550) (lf 720663361889681550)) (lf 3959775259) (lf 68725987057693) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 53330676293657) (lf 138554706460786) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187741) (lf 123709890961569)) (node (node (lf 918828892453707914) (lf 86871619387416) (lf 918828892453707914) (lf 918828892453707914)) (lf 3825606697) (lf 118210990497927) (lf 1062978719843958954)) (node (node (lf 954862087250813074) (lf 15033172003) (lf 954862087250813074) (lf 954862087250813074)) (lf 62125695688745) (lf 62128917192781) (lf 136905641107641)) (node (node (lf 32437673615379) (lf 133053792796736) (lf 32437673615379) (lf 32437673615379)) (lf 101717107957927) (lf 66526963769429) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (lf 123708011454617) (lf 1581243) (lf 958565)) (node (node (lf 87420906365063) (lf 138548666662936) (lf 87420906365063) (lf 87420906365063)) (lf 32438747488267) (lf 13490512009) (lf 1657386792527921232)) (node (node (lf 87421443301523) (lf 11677491246) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833297) (lf 50033618231379) (lf 745531)) (node (node (lf 85837127537679366701088780) (lf 15369683030) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 66524279136297) (lf 136903762026649) (lf 3457327))) (node (node (node (lf 110511187435657) (lf 3342709) (lf 110511187435657) (lf 110511187435657)) (lf 1482915) (lf 1441187618913386528) (lf 1908841)) (node (node (lf 7674566190327676371080) (lf 138548935098396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315234859) (lf 5436448843) (lf 7718330419)) (node (node (lf 48930482233367) (lf 12214550582) (lf 48930482233367) (lf 48930482233367)) (lf 133603213615283) (lf 7852499029) (lf 139104597278908)) (node (node (lf 8117414155484147122316) (lf 15033213024) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288604825) (lf 12765561280206010400794) (lf 3375425))) (node (node (node (lf 10403045515) (lf 10939924496) (lf 10403045515) (lf 10403045515)) (lf 88858040197222780681601030) (lf 11953940565911115726914) (lf 132506789159081)) (node (node (lf 14161191059) (lf 133051511095326) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486540) (lf 15906480269) (lf 139104664576181)) (node (node (lf 6789122479188201341064) (lf 15369453626) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058227) (lf 1540278906820018198) (lf 3293453)) (node (node (lf 35736342749213) (lf 16643981413) (lf 35736342749213) (lf 35736342749213)) (lf 103916399648939) (lf 123709890863261) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (lf 88521357598865) (lf 103916399599773) (lf 123709823844512)) (node (node (lf 25840603766799) (lf 102264782405656) (lf 25840603766799) (lf 25840603766799)) (lf 11879653543) (lf 126457260597382) (lf 139104396091627)) (node (node (lf 17044108140551) (lf 15704809578) (lf 17044108140551) (lf 17044108140551)) (lf 62126769446957) (lf 123709085556881) (lf 136905573990584)) (node (node (lf 50031738740763) (lf 737347) (lf 50031738740763) (lf 50031738740763)) (lf 12282388631) (lf 66526963769369) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (lf 319523) (lf 1532087) (lf 2007269)) (node (node (lf 783713206178758790) (lf 100066027552796) (lf 783713206178758790) (lf 783713206178758790)) (lf 129204361732267) (lf 15638143177) (lf 132507057856721)) (node (node (lf 100615985504407) (lf 11677769774) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607889) (lf 133605092925651) (lf 8389566557)) (node (node (lf 86322065875085) (lf 133055269191766) (lf 86322065875085) (lf 86322065875085)) (lf 35737953443865) (lf 136903761928345) (lf 3162419))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (lf 1482925) (lf 12953526449) (lf 66528037642281)) (node (node (lf 7674638256168252833928) (lf 100066161770526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094009357) (lf 7315529805) (lf 133605898215603)) (node (node (lf 88520954929301) (lf 126456051843126) (lf 88520954929301) (lf 88520954929301)) (lf 133603213598867) (lf 14832804051) (lf 3187075)) (node (node (lf 18144022421519) (lf 131956428636256) (lf 18144022421519) (lf 18144022421519)) (lf 7084382990303170461848) (lf 68725987057755) (lf 3506497))) (node (node (node (lf 13624369291) (lf 105562780467216) (lf 13624369291) (lf 13624369291)) (lf 127005875314855) (lf 1745101) (lf 9150666052578913616040)) (node (node (lf 12013756563) (lf 11678277678) (lf 12013756563) (lf 12013756563)) (lf 1360113478899417102) (lf 183623811153934) (lf 9298276040563618513076)) (node (node (lf 7969822190145161576584) (lf 133053390143546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443187381) (lf 118761685926086) (lf 3293461)) (node (node (lf 53328528793625) (lf 128658296356966) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 1135030266232471756) (lf 3490127)))) (node (node (node (node (lf 89070240874630) (lf 3342691) (lf 89070240874630) (lf 89070240874630)) (lf 88521223381137) (lf 139101174472885) (lf 106994141370980030466244642)) (node (node (lf 2080497675) (lf 10201284632) (lf 2080497675) (lf 2080497675)) (lf 12416589993) (lf 7047028807) (lf 139104127639725)) (node (node (lf 47832447000599) (lf 16241680498) (lf 47832447000599) (lf 47832447000599)) (lf 91882494582086001678942224) (lf 132505178546321) (lf 1024107)) (node (node (lf 102814874558611) (lf 15704342595) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 123709622509769) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (lf 1368227) (lf 1499295) (lf 1612345848116068390)) (node (node (lf 79724190736521) (lf 10469720092) (lf 79724190736521) (lf 79724190736521)) (lf 129205167055019) (lf 1663051) (lf 132506990739664)) (node (node (lf 118208171532435) (lf 131953073193006) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497320592) (lf 133055135768722) (lf 68727329366077)) (node (node (lf 121508719763613) (lf 827482) (lf 121508719763613) (lf 121508719763613)) (lf 136901614297269) (lf 9150593986187708924056) (lf 3359031))) (node (node (node (lf 2885804043) (lf 3187075) (lf 2885804043) (lf 2885804043)) (lf 1368103) (lf 106115288670369) (lf 136905372803303)) (node (node (lf 1812127763) (lf 117658348077086) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 14832738507) (lf 133605831098546)) (node (node (lf 101715631349911) (lf 136351656640566) (lf 101715631349911) (lf 101715631349911)) (lf 3825639475) (lf 16443449557) (lf 3293443)) (node (node (lf 1288047087694594062) (lf 15435874405) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 4094124075) (lf 68725987057749) (lf 3227973))) (node (node (node (lf 42333143965709) (lf 123154966773776) (lf 42333143965709) (lf 42333143965709)) (lf 127005875298439) (lf 1630279) (lf 7315742763)) (node (node (lf 15944596496403) (lf 12483584058) (lf 15944596496403) (lf 15944596496403)) (lf 11879702699) (lf 6510223437) (lf 66527500640313)) (node (node (lf 17044376608779) (lf 117660629778496) (lf 17044376608779) (lf 17044376608779)) (lf 9002857885867424759956) (lf 118211594469526) (lf 3522841)) (node (node (lf 18143888220177) (lf 131957099724906) (lf 18143888220177) (lf 18143888220177)) (lf 68723570860061) (lf 1135028616360984732) (lf 3424599))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 53330676293661) (lf 136355548954736) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311901) (lf 1585320401323098144)) (node (node (lf 95118293082253) (lf 136349106503696) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 6912794631) (lf 129758144512202)) (node (node (lf 117108257235091) (lf 14362632278) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622125) (lf 7584096337) (lf 13872496542763149099064)) (node (node (lf 32437539397643) (lf 126456722931776) (lf 32437539397643) (lf 32437539397643)) (lf 1396146674501730326) (lf 53332287348761) (lf 3408159))) (node (node (node (lf 2617368583) (lf 3539303) (lf 2617368583) (lf 2617368583)) (lf 123708011454621) (lf 139100905906333) (lf 827491)) (node (node (lf 3154370575) (lf 131951596797976) (lf 3154370575) (lf 3154370575)) (lf 15637749897) (lf 14027399367) (lf 8855504637150434525356)) (node (node (lf 47830836371463) (lf 100067235512366) (lf 47830836371463) (lf 47830836371463)) (lf 132503030849681) (lf 1080987069898653840) (lf 942139)) (node (node (lf 837755303000948874) (lf 14362034262) (lf 837755303000948874) (lf 837755303000948874)) (lf 35737953558553) (lf 136903762043033) (lf 3309867))) (node (node (node (lf 92919001325703) (lf 3178869) (lf 92919001325703) (lf 92919001325703)) (lf 10773348927599370633250) (lf 35737953509409) (lf 1044962122311188646)) (node (node (lf 97316510998665) (lf 131951865233436) (lf 97316510998665) (lf 97316510998665)) (lf 1417261) (lf 129206375243915) (lf 1990771)) (node (node (lf 7896026205551422750854) (lf 105565330604086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 92487031319405306755432466) (lf 6241853525) (lf 139104127525053)) (node (node (lf 8117288054694580748428) (lf 16241279066) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288703129) (lf 6107586635) (lf 3244349))) (node (node (node (lf 10403029131) (lf 83572547584016) (lf 10403029131) (lf 10403029131)) (lf 56628540203047) (lf 811075) (lf 128108608430249)) (node (node (lf 10134659219) (lf 126454441230366) (lf 10134659219) (lf 10134659219)) (lf 12684992653) (lf 14027432077) (lf 136905641320661)) (node (node (lf 119307280490633) (lf 12482986042) (lf 119307280490633) (lf 119307280490633)) (lf 7852204085) (lf 1540279456911474758) (lf 3514795)) (node (node (lf 1318945) (lf 16108003440) (lf 1318945) (lf 1318945)) (lf 12685107379) (lf 139103322218709) (lf 3342663)))) (node (node (node (node (lf 9518817198302440800262) (lf 3473761) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 53330676293649) (lf 138555109113976) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472891) (lf 123709890896033)) (node (node (lf 1171471) (lf 10939990040) (lf 1171471) (lf 1171471)) (lf 7046832169) (lf 127007083520135) (lf 129207784521898)) (node (node (lf 954862087519248530) (lf 15033720928) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416622097) (lf 62128917192777) (lf 136904835801273)) (node (node (lf 50029859659795) (lf 136352327729216) (lf 50029859659795) (lf 50029859659795)) (lf 101717107957911) (lf 53332287332377) (lf 3522847))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (lf 123708011454609) (lf 1581239) (lf 1876195)) (node (node (lf 96216999387271) (lf 86871887822876) (lf 96216999387271) (lf 96216999387271)) (lf 58827831894059) (lf 14564335817) (lf 1657386792527921200)) (node (node (lf 100615582834835) (lf 117659421818926) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 47834460741651) (lf 13946297028757492023354)) (node (node (lf 85837127663781805736280084) (lf 126458199326806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279136281) (lf 136904298930377) (lf 3506479))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (lf 1417385) (lf 1441187618644951072) (lf 66528037642343)) (node (node (lf 7674638247921714299016) (lf 10603487262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 6241755211) (lf 134706483716307)) (node (node (lf 84626873552489231146975240) (lf 123157516910646) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 133602810945683) (lf 6241820693) (lf 139104060407996)) (node (node (lf 8117414157133615890572) (lf 15369764960) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136902151184553) (lf 1810525) (lf 3408193))) (node (node (node (lf 11476787339) (lf 95667175669776) (lf 11476787339) (lf 11476787339)) (lf 88859811084653856798556166) (lf 1679561) (lf 136904835670185)) (node (node (lf 10403111059) (lf 136350046027806) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 5436432455) (lf 134706483601589)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443154611) (lf 119311441748167) (lf 3457297)) (node (node (lf 53328528793629) (lf 16644874360) (lf 53328528793629) (lf 53328528793629)) (lf 103916399648923) (lf 139103322218653) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (lf 123705863954585) (lf 139100906021037) (lf 123709823778976)) (node (node (lf 2080514063) (lf 105563317338136) (lf 2080514063) (lf 2080514063)) (lf 12416524455) (lf 1646665) (lf 132507057873101)) (node (node (lf 30238650343447) (lf 16107044899) (lf 30238650343447) (lf 30238650343447)) (lf 35737416572945) (lf 132505178579089) (lf 136904768684216)) (node (node (lf 85232590957988797898440714) (lf 15033172035) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 100617327796375) (lf 123709622509781) (lf 3260709))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (lf 352291) (lf 1532079) (lf 1892455)) (node (node (lf 44532435656719) (lf 102265050841116) (lf 44532435656719) (lf 44532435656719)) (lf 102815948431499) (lf 14564270217) (lf 132507057856689)) (node (node (lf 118208171548823) (lf 15369355310) (lf 118208171548823) (lf 118208171548823)) (lf 7084346957107568115856) (lf 133604958691475) (lf 8389566525)) (node (node (lf 121506572230805) (lf 136353804124246) (lf 121506572230805) (lf 121506572230805)) (lf 66524816023593) (lf 9150593986187843240136) (lf 3277107))) (node (node (node (lf 1812045835) (lf 3473785) (lf 1812045835) (lf 1812045835)) (lf 1876141) (lf 12953460897) (lf 108807456308923179341512744)) (node (node (lf 1204243) (lf 102265185058846) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 5436448781) (lf 134156727894226)) (node (node (lf 84122774184073) (lf 128655075131446) (lf 84122774184073) (lf 84122774184073)) (lf 6863008549520194945170) (lf 16443416787) (lf 3227907)) (node (node (lf 17044242358287) (lf 133055940280416) (lf 17044242358287) (lf 17044242358287)) (lf 9150449853405433594024) (lf 53332555816989) (lf 3522881))) (node (node (node (lf 13624500363) (lf 9664225296) (lf 13624500363) (lf 13624500363)) (lf 127004935774343) (lf 1876173) (lf 1925227)) (node (node (lf 14161240211) (lf 12214255651) (lf 14161240211) (lf 14161240211)) (lf 1360113478899384334) (lf 183623811121166) (lf 9150688575524852891828)) (node (node (lf 7969822190145161560200) (lf 136351925076026) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685058197) (lf 972895731106496662) (lf 3375385)) (node (node (lf 35736342749201) (lf 131956831289446) (lf 35736342749201) (lf 35736342749201)) (lf 35738222026805) (lf 1008927826794610844) (lf 3539279)))) (node (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (lf 106113677893785) (lf 106115557073053) (lf 133606435250403)) (node (node (lf 3154239499) (lf 123155503644696) (lf 3154239499) (lf 3154239499)) (lf 11879653513) (lf 5973352521) (lf 139104396091597)) (node (node (lf 30238650327059) (lf 16643981347) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849709) (lf 132506252353681) (lf 1024091)) (node (node (lf 102814874558603) (lf 16107044931) (lf 102814874558603) (lf 102814874558603)) (lf 35737953558581) (lf 136904298930391) (lf 3326247))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400995) (lf 1433759) (lf 1612345298024710182)) (node (node (lf 97316511015053) (lf 123155772080156) (lf 97316511015053) (lf 97316511015053)) (lf 129204361715851) (lf 6107537483) (lf 132506990739632)) (node (node (lf 118208171532423) (lf 133052584837166) (lf 118208171532423) (lf 118208171532423)) (lf 8855301943827497287824) (lf 1744981) (lf 68727329235005)) (node (node (lf 121506572181645) (lf 1876058) (lf 121506572181645) (lf 121506572181645)) (lf 136902151184567) (lf 6241869907) (lf 3424567))) (node (node (node (lf 5033287691) (lf 3219847) (lf 5033287691) (lf 5033287691)) (lf 30239724216359) (lf 869298094524989600) (lf 132506789404873)) (node (node (lf 3422740499) (lf 10603937822) (lf 3422740499) (lf 3422740499)) (lf 15906218155) (lf 15906480331) (lf 2007157)) (node (node (lf 119307817394327) (lf 138550679928886) (lf 119307817394327) (lf 119307817394327)) (lf 4094074931) (lf 16443482325) (lf 3326211)) (node (node (lf 1288047087694561294) (lf 15436914790) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 4094124059) (lf 53332555767837) (lf 3293509))) (node (node (node (lf 9887797121271134789642) (lf 126453501706256) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 6715398561535624495238) (lf 5839069255) (lf 7181262891)) (node (node (lf 29139004497941) (lf 12885426211) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 7583965261) (lf 1693419988130267224)) (node (node (lf 32437673631771) (lf 12885639232) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 1777753) (lf 3244315)) (node (node (lf 35736342732825) (lf 133056611369066) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977629) (lf 1843297) (lf 3473751))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 35736342700049) (lf 138554572243056) (lf 35736342700049) (lf 35736342700049)) (lf 95509714830349899919687724) (lf 1585320401323032608)) (node (node (lf 112710479126669) (lf 138548129792016) (lf 112710479126669) (lf 112710479126669)) (lf 3288670247) (lf 98531217821732469624815622) (lf 129758144512170)) (node (node (lf 99516339658901) (lf 737315) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688749) (lf 6510223377) (lf 136905641238745)) (node (node (lf 50029725442059) (lf 128655746220096) (lf 50029725442059) (lf 50029725442059)) (lf 1396146124410372118) (lf 66526426882121) (lf 3440927))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (lf 106113677861009) (lf 7084401006900703232156) (lf 860261)) (node (node (lf 87420906365067) (lf 133051108442136) (lf 87420906365067) (lf 87420906365067)) (lf 8560118009301034123400) (lf 14564270279) (lf 9298240007367613317292)) (node (node (lf 47832447049751) (lf 102266258800686) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 1080987069898621072) (lf 876635)) (node (node (lf 837756402512576650) (lf 123159664394326) (lf 837756402512576650) (lf 837756402512576650)) (lf 66524816023607) (lf 136904298930389) (lf 3359023))) (node (node (node (lf 110511187370119) (lf 3277173) (lf 110511187370119) (lf 110511187370119)) (lf 1384611) (lf 1441187618913452080) (lf 127558852591782)) (node (node (lf 114910844559497) (lf 133051376877596) (lf 114910844559497) (lf 114910844559497)) (lf 3288703019) (lf 13691871370) (lf 7852679267)) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (lf 133602945179827) (lf 7852466261) (lf 139104597410012)) (node (node (lf 8117414157133615939732) (lf 16643981402) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184565) (lf 6107586587) (lf 3277117))) (node (node (node (lf 11476770955) (lf 85771570872336) (lf 11476770955) (lf 11476770955)) (lf 56628003266567) (lf 696393) (lf 136905372803273)) (node (node (lf 10403094675) (lf 128653464518686) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 15906611405) (lf 136905641320629)) (node (node (lf 119309428007061) (lf 123157785346106) (lf 119309428007061) (lf 119309428007061)) (lf 7852236853) (lf 1540279456911474710) (lf 3547567)) (node (node (lf 18144022470681) (lf 16241279077) (lf 18144022470681) (lf 18144022470681)) (lf 12685107371) (lf 123709890928797) (lf 3162443)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (lf 88521357631633) (lf 103916399665309) (lf 123709823844560)) (node (node (lf 25839664226315) (lf 95667712540696) (lf 25839664226315) (lf 25839664226315)) (lf 3825541129) (lf 127008023044231) (lf 1941613)) (node (node (lf 1237015) (lf 1876131) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 62128917192721) (lf 136905574121688)) (node (node (lf 32437673615371) (lf 138551351017536) (lf 32437673615371) (lf 32437673615371)) (lf 12416639143) (lf 66526963769417) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (lf 7084274890716363292816) (lf 1581231) (lf 1908965)) (node (node (lf 783713206245908618) (lf 10940022812) (lf 783713206245908618) (lf 783713206245908618)) (lf 90068884532266470469812234) (lf 15638077641) (lf 1657386792527724592)) (node (node (lf 118207768879251) (lf 11677679662) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 50033618214931) (lf 2072701)) (node (node (lf 85837127663781805736280076) (lf 128657222615126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35737953542169) (lf 123709622395033) (lf 3522863))) (node (node (node (lf 900812294115631238) (lf 3375481) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482921) (lf 12953559217) (lf 62129454243913)) (node (node (lf 7674638256168252850316) (lf 10940039198) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702989) (lf 7315497035) (lf 134706483716275)) (node (node (lf 84628054252200188107210772) (lf 12214640694) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133603213631667) (lf 7852433429) (lf 1139544861982818492)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 53332555817045) (lf 3440961))) (node (node (node (lf 13624270987) (lf 100065222246416) (lf 13624270987) (lf 13624270987)) (lf 96218610196615) (lf 1745097) (lf 8855486620552901755048)) (node (node (lf 12013723795) (lf 138549069316126) (lf 12013723795) (lf 12013723795)) (lf 26941189316623) (lf 5436399631) (lf 139104933028053)) (node (node (lf 7969822190145161576596) (lf 128655343566906) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685090997) (lf 119311441748119) (lf 3490065)) (node (node (lf 18144022437905) (lf 16912449637) (lf 18144022437905) (lf 18144022437905)) (lf 12550824107) (lf 139103053717661) (lf 3440975)))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (lf 123705863954577) (lf 139100906021021) (lf 123709555343520)) (node (node (lf 3154255887) (lf 10201096216) (lf 3154255887) (lf 3154255887)) (lf 11342766217) (lf 5436416071) (lf 132507057873069)) (node (node (lf 47830836387863) (lf 16107462768) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 132506252353737) (lf 1121530463204868280)) (node (node (lf 87421711769739) (lf 827459) (lf 87421711769739) (lf 87421711769739)) (lf 12282290327) (lf 136903762043093) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (lf 417827) (lf 1532063) (lf 1612345848116297798)) (node (node (lf 82209907429036952849072140) (lf 105563585773596) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 129205167038635) (lf 15638012041) (lf 132507057660081)) (node (node (lf 118207768879239) (lf 126455514972206) (lf 118207768879239) (lf 118207768879239)) (lf 8855301943827497320616) (lf 133605092909203) (lf 8389500989)) (node (node (lf 121506572230797) (lf 138552827412566) (lf 121506572230797) (lf 121506572230797)) (lf 66524816023577) (lf 8265118743802991411352) (lf 3309875))) (node (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (lf 1876149) (lf 106115557171377) (lf 108807751456828358694338600)) (node (node (lf 1812111379) (lf 105563719991326) (lf 1812111379) (lf 1812111379)) (lf 7315234829) (lf 7315628109) (lf 134156727894194)) (node (node (lf 101715094462613) (lf 131953610063926) (lf 101715094462613) (lf 101715094462613)) (lf 8929043885775664726162) (lf 14295916693) (lf 3260675)) (node (node (lf 10551681742394114621454) (lf 136354475212896) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 1531963) (lf 51133398229021) (lf 3547567))) (node (node (node (lf 7453250302387237781643) (lf 117657408552976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005875364007) (lf 1876181) (lf 7315742819)) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (lf 1360112928808026126) (lf 183623408467982) (lf 9298276040562678857908)) (node (node (lf 1269787) (lf 138550948364346) (lf 1269787) (lf 1269787)) (lf 16443220149) (lf 118761685926038) (lf 3424537)) (node (node (lf 53328528793617) (lf 136354877866086) (lf 53328528793617) (lf 53328528793617)) (lf 35738222026797) (lf 1135030266232471708) (lf 3342675)))) (node (node (node (node (lf 1006706695) (lf 3424615) (lf 1006706695) (lf 1006706695)) (lf 123705863938201) (lf 139101174472877) (lf 1053968771944571042)) (node (node (lf 25840603750407) (lf 15369175064) (lf 25840603750407) (lf 25840603750407)) (lf 15637815465) (lf 7047094345) (lf 139104396091565)) (node (node (lf 47830836371475) (lf 16644333688) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783081) (lf 1080987069898653896) (lf 1024059)) (node (node (lf 711654513434574986) (lf 16241279043) (lf 711654513434574986) (lf 711654513434574986)) (lf 31339772813337) (lf 123709622509721) (lf 3162411))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 1466531) (lf 864793395251757214) (lf 128108608643271)) (node (node (lf 114908697059469) (lf 15369207836) (lf 114908697059469) (lf 114908697059469)) (lf 129205167022219) (lf 7181393995) (lf 132506990543024)) (node (node (lf 118209782210711) (lf 136351119769646) (lf 118209782210711) (lf 118209782210711)) (lf 1466419) (lf 5973385299) (lf 139104664527069)) (node (node (lf 121508719730837) (lf 15435874394) (lf 121508719730837) (lf 121508719730837)) (lf 101717107875993) (lf 6241869899) (lf 3473719))) (node (node (node (lf 2885902347) (lf 3342715) (lf 2885902347) (lf 2885902347)) (lf 56628003282983) (lf 581699) (lf 132506789404841)) (node (node (lf 5570224147) (lf 123155906297886) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 13758980237) (lf 66528306159701)) (node (node (lf 101715094462601) (lf 105565599039546) (lf 101715094462601) (lf 101715094462601)) (lf 7852171315) (lf 14832803989) (lf 3350935)) (node (node (lf 1288046537603203086) (lf 15704342629) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 3959840811) (lf 68725987057741) (lf 3342661))) (node (node (node (lf 86321394720907) (lf 128652524994576) (lf 86321394720907) (lf 86321394720907)) (lf 8486322024707362447522) (lf 6912811079) (lf 130307900334283)) (node (node (lf 10182981059645284720658) (lf 12886237248) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11745452199) (lf 6510223433) (lf 1693419988130267192)) (node (node (lf 50029859676187) (lf 123158187999296) (lf 50029859676187) (lf 50029859676187)) (lf 31339772698647) (lf 66526426882133) (lf 3391773)) (node (node (lf 53328528777241) (lf 136355146301546) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311925) (lf 53332555800609) (lf 3490135))))) (node (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 53328528744465) (lf 136355683172466) (lf 53328528744465) (lf 53328528744465)) (lf 95509714816837451367415836) (lf 1585320401054597152)) (node (node (lf 918828891648401546) (lf 85772107743256) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825541159) (lf 127008023060679) (lf 129758144315562)) (node (node (lf 117108525703317) (lf 1335386) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 7583965201) (lf 136905641238713)) (node (node (lf 50031738724379) (lf 131954281152576) (lf 50031738724379) (lf 50031738724379)) (lf 12416639155) (lf 66526426882073) (lf 3473695))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (lf 123705863905425) (lf 9298023808193998979228) (lf 893029)) (node (node (lf 96216999387275) (lf 136349643374616) (lf 96216999387275) (lf 96216999387275)) (lf 1400875) (lf 15638012103) (lf 1974385)) (node (node (lf 47832446984199) (lf 105564793733166) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607917) (lf 1728595) (lf 876603)) (node (node (lf 1286173) (lf 14362124374) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 123709622493337) (lf 3440943))) (node (node (node (lf 92919001391241) (lf 3309941) (lf 92919001391241) (lf 92919001391241)) (lf 1417379) (lf 1441187618913452064) (lf 127008761233574)) (node (node (lf 6493974569610265067656) (lf 136349911810076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094009387) (lf 1679437) (lf 7852679219)) (node (node (lf 48929945346069) (lf 117659958689846) (lf 48929945346069) (lf 48929945346069)) (lf 102816485367955) (lf 5973385237) (lf 139104597409980)) (node (node (lf 8117414157133615939724) (lf 16912449626) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614280857) (lf 6107521051) (lf 3350935))) (node (node (node (lf 13624254603) (lf 86871082516496) (lf 13624254603) (lf 13624254603)) (lf 56628540137479) (lf 696397) (lf 136905372803241)) (node (node (lf 12013707411) (lf 131951999451166) (lf 12013707411) (lf 12013707411)) (lf 15906218125) (lf 14832738445) (lf 139104664576213)) (node (node (lf 119309428007049) (lf 12483076154) (lf 119309428007049) (lf 119309428007049)) (lf 12416622771) (lf 1540279456911376406) (lf 3178761)) (node (node (lf 18144022470673) (lf 16242221170) (lf 18144022470673) (lf 18144022470673)) (lf 12685107355) (lf 139103322218701) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 123705863954589) (lf 139100906021045) (lf 1013430876934635680)) (node (node (lf 25839664226311) (lf 100065759117336) (lf 25839664226311) (lf 25839664226311)) (lf 7046897705) (lf 117661167575174) (lf 110016824868412175078228012)) (node (node (lf 17044108140563) (lf 15704342563) (lf 17044108140563) (lf 17044108140563)) (lf 62125695688721) (lf 132506252353741) (lf 136905574121656)) (node (node (lf 50029859659787) (lf 14362001475) (lf 50029859659787) (lf 50029859659787)) (lf 12282388647) (lf 53332287234073) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (lf 8265006124671624773784) (lf 1581215) (lf 1941733)) (node (node (lf 783713206245908614) (lf 95667980976156) (lf 783713206245908614) (lf 783713206245908614)) (lf 102816082665643) (lf 14027399305) (lf 1657386792259289136)) (node (node (lf 87421443301511) (lf 123156980039726) (lf 87421443301511) (lf 87421443301511)) (lf 132503030800529) (lf 102158438020455122562727954) (lf 8389566573)) (node (node (lf 121506840682651) (lf 131955757547606) (lf 121506840682651) (lf 121506840682651)) (lf 66524816023605) (lf 136904298930329) (lf 3244337))) (node (node (node (lf 900812294652502150) (lf 3424633) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876137) (lf 12953559201) (lf 66527500755017)) (node (node (lf 7674638256168252850312) (lf 95668115193886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315267629) (lf 6241787981) (lf 134706483585203)) (node (node (lf 84628054252200188107210760) (lf 15369420854) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 133602945163411) (lf 14564368595) (lf 3162371)) (node (node (lf 18144022454287) (lf 128657893703776) (lf 18144022454287) (lf 18144022454287)) (lf 136901614182553) (lf 53332555817037) (lf 3473729))) (node (node (node (lf 11476885643) (lf 102264245534736) (lf 11476885643) (lf 11476885643)) (lf 127005338443943) (lf 1876169) (lf 9150634525732254580904)) (node (node (lf 14161207443) (lf 11677319203) (lf 14161207443) (lf 14161207443)) (lf 1360113478899417126) (lf 183623811153990) (lf 139104933028021)) (node (node (lf 7969822186296669536392) (lf 131953878499386) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622741) (lf 118211661586583) (lf 3522833)) (node (node (lf 35736342749209) (lf 16913309820) (lf 35736342749209) (lf 35736342749209)) (lf 846779546229620890) (lf 139103053652125) (lf 3457359)))) (node (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (lf 123708011454623) (lf 106115557138589) (lf 1859683)) (node (node (lf 25840603750411) (lf 117657945423896) (lf 25840603750411) (lf 25840603750411)) (lf 15637749927) (lf 5973286983) (lf 139104127639757)) (node (node (lf 47830433718279) (lf 16241279011) (lf 47830433718279) (lf 47830433718279)) (lf 62126769446929) (lf 123709085524113) (lf 1024115)) (node (node (lf 102815008792731) (lf 15435874371) (lf 102815008792731) (lf 102815008792731)) (lf 828762948696850582) (lf 119311441764505) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (lf 811043) (lf 1499311) (lf 1612345848116297766)) (node (node (lf 82209907429036952849072136) (lf 117658213859356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 129204227498123) (lf 8560262142083443769480) (lf 132506789224625)) (node (node (lf 118209782161559) (lf 128654538260526) (lf 118209782161559) (lf 118209782161559)) (lf 8855234388183685070992) (lf 117661972979858) (lf 8389369917)) (node (node (lf 121506840682637) (lf 15033172058) (lf 121506840682637) (lf 121506840682637)) (lf 101717107974297) (lf 9150562459341049888920) (lf 3326259))) (node (node (node (lf 1812062219) (lf 3539321) (lf 1812062219) (lf 1812062219)) (lf 1026919682631073954) (lf 106115557171361) (lf 108807751488355205353373736)) (node (node (lf 3422724115) (lf 10603749406) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 14027432139) (lf 134156727763122)) (node (node (lf 119307280507029) (lf 133053121708086) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 14832836821) (lf 3285391)) (node (node (lf 1288047087694594070) (lf 138553498501216) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 4094124083) (lf 68725718605853) (lf 3178821))) (node (node (node (lf 15944059559947) (lf 9664413712) (lf 15944059559947) (lf 15944059559947)) (lf 127005338427527) (lf 125358554317000) (lf 7315742795)) (node (node (lf 7748434236364146507923) (lf 12482723875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524510375) (lf 1712209) (lf 2039929)) (node (node (lf 17044376608787) (lf 12885450816) (lf 17044376608787) (lf 17044376608787)) (lf 16443154581) (lf 118761685827734) (lf 3490073)) (node (node (lf 53330676293663) (lf 138553901154406) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 1135030266232406172) (lf 3359063)))) (node (node (node (node (lf 1543577607) (lf 3457383) (lf 1543577607) (lf 1543577607)) (lf 106113677893777) (lf 139101174472861) (lf 1089997568963535010)) (node (node (lf 2080497671) (lf 126454038577176) (lf 2080497671) (lf 2080497671)) (lf 12416524425) (lf 5436416009) (lf 132507057627309)) (node (node (lf 47832446984211) (lf 16912449571) (lf 47832446984211) (lf 47832446984211)) (lf 97318524493969) (lf 1008921229187940496) (lf 942187)) (node (node (lf 837756402579759250) (lf 16643981379) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 136903762043081) (lf 3195179))) (node (node (node (lf 9740205152083120300038) (lf 3506545) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1859747) (lf 1581121) (lf 127558852821190)) (node (node (lf 97316511015049) (lf 126454307012636) (lf 97316511015049) (lf 97316511015049)) (lf 6862972516324592599178) (lf 6107521035) (lf 132506722107568)) (node (node (lf 118209782145159) (lf 138550143057966) (lf 118209782145159) (lf 118209782145159)) (lf 32439284424723) (lf 7852433491) (lf 139104664527037)) (node (node (lf 121508719730829) (lf 15704342618) (lf 121508719730829) (lf 121508719730829)) (lf 136901614297257) (lf 51133398212635) (lf 3506487))) (node (node (node (lf 5033517067) (lf 3416479) (lf 5033517067) (lf 5033517067)) (lf 56628540153895) (lf 614467) (lf 136904835915977)) (node (node (lf 3422773267) (lf 10604027934) (lf 3422773267) (lf 3422773267)) (lf 11879686285) (lf 14832771277) (lf 112434676543674628493180980)) (node (node (lf 119307817394325) (lf 12482797626) (lf 119307817394325) (lf 119307817394325)) (lf 4094107701) (lf 9003002018649834406036) (lf 3449251)) (node (node (lf 10805829783) (lf 15705350250) (lf 10805829783) (lf 10805829783)) (lf 3959840795) (lf 53332555702301) (lf 3162439))) (node (node (node (lf 95118293049483) (lf 131951059927056) (lf 95118293049483) (lf 95118293049483)) (lf 8486285992611741450374) (lf 56630687899719) (lf 130307900334251)) (node (node (lf 10182981059645553156114) (lf 548899) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 792729753094504590) (lf 7583965257) (lf 1693419988130136120)) (node (node (lf 32437539397651) (lf 12885729344) (lf 32437539397651) (lf 32437539397651)) (lf 1396146674501828646) (lf 53332287348809) (lf 3522845)) (node (node (lf 35736342732817) (lf 138554169589866) (lf 35736342732817) (lf 35736342732817)) (lf 35738221912093) (lf 53332287299617) (lf 3539287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x249a506c6270d1d 0x21c2507c30f062e 0x283e507886b061a 0x11da508c50309dd) (w 0x283c3574a138956 0x285e04882f0942b 0x1e0250cc8611035 0x28763e48a1b90c2)) (q (w 0x21443d34a1f83ae 0x2752511c81d1443 0x227a512c9cd0c96 0x1f22513c64b0b22) (w 0x6440eb4a2990c2 0x1f4e3b287d29457 0x21443c24a2d8896 0x1d8c3e84a2f903a))) (q (q (w 0x213a518c7890896 0x28d63e68a3390a2 0x28e62258a378dfa 0x28ee42788511071) (w 0x259251ec3170895 0x12ac2dc4a3f8322 0x290e30d863e9483 0x1e92522c5a108ed)) (q (w 0x286c4264a4790c2 0x21444044a4983b6 0x29363038a4b909e 0x7dc3034a4f8dfe) (w 0x294e32586fa94a3 0x76c52aca1b100d 0x2966430884c94af 0x296e3af884f0dfd)))) (q (q (q (w 0x213252ec861100d 0x294c31a8a5f9432 0x1d8440f4a618c96 0x1e9651487a494c7) (w 0x19c2514ca590f71 0x135c5094a59852e 0x299e430883694cb 0x20ba534c7650f15)) (q (w 0x1a3c3c88a6b9096 0x1a3c53587d894db 0x203c3b64a6b88d2 0x29be13182ee8edb) (w 0x20da538c6cb0d05 0xc342254a73948e 0x27042e988c294eb 0x1ea441e878694ef))) (q (q (w 0x233c15c88d294f3 0x29f609a857694f7 0x29fe392872712c5 0x2852540c19103b1) (w 0x7cc43c4a158c96 0x1be43574a8383ee 0x201c41b844b0c0e 0xd4400c4a858f92)) (q (w 0x21643d84a87847a 0x2a261d2837e8f63 0x1aaa545c3710de9 0x15da184c3090ca2) (w 0x206a328c4a30956 0x128c2484a8d94ce 0x2a4653c81d8951f 0x2a4e0f8811303b5))))) (q (q (q (q (w 0x1d1a54ac36706a5 0xbca54bc2d905b6 0x1a4435c4a998f4e 0x2a762d187129537) (w 0x76a54fc6e10dad 0x25d2550c449143a 0x1852551c98d0812 0x10544ae4aa58b5a)) (q (w 0x1c32551caa3083e 0x10b44674aa78cca 0x240c00c4aa9885e 0x2ab6407880c9557) (w 0x2ac63028aaf8fa2 0x20f43f74ab38892 0x2ad628a86148fdf 0x1eac3f8c80f0fe1))) (q (q (w 0x2ae63af87ba956f 0x75455dca550c09 0x258c38d897483ab 0x241e4838018957b) (w 0x2afe4b181990336 0x62560c9210031 0x242c00c48fd91fa 0x23e647c80189217)) (q (w 0x1e5c234875d0fb9 0x179c2f184769587 0x29162cb8a44958b 0x1ea2563caaf0891) (w 0x1f3c17987a98ec2 0x18c421287469593 0x2b2e12982550c5e 0x67e0d08013033d)))) (q (q (q (w 0x68623b890d0031 0x1bfa3dcc8610f71 0x1ee43e4490d946a 0x1efa567c383159b) (w 0x1e241c18ad18ec6 0x18bc318874495a7 0x1fe642887f895ab 0x2b662b38ad78f0a)) (q (w 0x213456dc8610fed 0x1e06533878095bb 0x1d1256fcab90f09 0x2b8623b86f309c2) (w 0x2b8e35787651081 0x2b963c48ad10709 0x1eb247ac8f50031 0x1fe43f647658eca))) (q (q (w 0x26ca573c4f30ace 0x2ba64bc8947074a 0x252c4a3858112b1 0x2bb656d880695d7) (w 0x2372577c7630f11 0x2752578c8d51566 0x2bce4a5897d074a 0x2bd63b1880d0c09)) (q (w 0x1e2417987630f55 0xd0c3ab87b28ec7 0x240c12b47578f26 0x1f5c23447899352) (w 0x18bc31887469207 0x27bc490825695ef 0x90c3ae87969243 0x11a41b087dd0ebb)))))) (q (q (q (q (q (w 0x1e5e3fb856686c3 0x1b5257cc6e10e21 0x201a57dc62b0c62 0x1a1a57ec2f3148e) (w 0x29b41214aff8572 0x2c0637086d494db 0x1122581c61b0d09 0x21843f54b059592)) (q (w 0x2b12584c807160f 0x217c4004b0b8a2a 0x2c3640e86389003 0x253c4ad8b0b12a9) (w 0x2c3e370870c9617 0x13cc588c7ef0f0d 0x1d7e3af8b0c9627 0x1fea586c69b0d79))) (q (q (w 0x28843dd4b1594c6 0x15740de810a8f77 0x2c4c0ed437386e6 0x76a58bc8cf1443) (w 0x1ca44df4b1995b2 0x24aa58dca7f12da 0x1fb258ec8cf1632 0x2b9c46c4b1f90a2)) (q (w 0x2c86325863895cf 0x2b9a591ca3103b5 0x23c400c4a219442 0x18ac31886d295cf) (w 0xbcc53c81da964b 0x2ca654786be964f 0x1afa13fc23904fd 0x19ba595c291052e)))) (q (q (q (w 0x2cb635e86bb095a 0x2cbe31686310e1d 0x2cc625584b10d7d 0x1882599c7611075) (w 0x24f2310c0710d0e 0x26da59ac92b0b02 0x175e45d89d70bae 0x2cde16c82e50d0d)) (q (w 0x2ce63548a3b0e01 0x1aaa59dc30b0895 0x9441e94b3d94e6 0xa641994b3f8496) (w 0x9f6149827c9683 0x2d0e4a482631379 0xbd25a2c2a1096d 0x21643a747bb8f76))) (q (q (w 0x90c005878d168f 0x2d2e32486fc9693 0x1bfa36ec6dd0dfd 0x1e942244b4d8b22) (w 0x1d3c0054b4f85e2 0x28a4380474f8ea2 0xfc422347518706 0xe8c1d288a69453)) (q (w 0x248c1d2892696a3 0x2d561d586fe96a7 0x18ea5a6c3ab1699 0x18ac30f4b5784c6) (w 0x1d843de461f847e 0x1ac036868a96b3 0x2d6e53982f280d7 0x1c025aec3a50895))))) (q (q (q (q (w 0x1a443424b5f8c96 0x299e53387ea96c3 0x1d123b0c7610f9d 0x1d8441d4b638db6) (w 0x1d225b2c44b0ec3 0x1d125b3c6db07e2 0xe9446a4b698d22 0x2cf659e82f096d7)) (q (w 0x2db62238acd0701 0x1d125b7c68d16c5 0x207a5b8c74b06ea 0x1b6c3a3481f96b2) (w 0x1d2a5b9c68d16b3 0x196c35c4b758d1a 0x2de6131837e96ef 0x1bfa5bdc55b0e95))) (q (q (w 0x21643f24b7d8db6 0x2dfe20587488fcb 0x2e0649c830b10fd 0x2e025c1c2eb061a) (w 0x2b6c41b4b81941e 0x2e1e1d5898a970b 0x15e25c4c8511039 0x11da5c5c0350072)) (q (w 0x12942ba4b8d8aae 0x2e46256860c971f 0x1ae435e829d0cdd 0x2e562ac84769727) (w 0x2e5e2c9859908ed 0x11da5ccc2dd0849 0x297c31b4b9b8b56 0x2e7e2a88476973b)))) (q (q (q (w 0xce25d0c5870dfd 0xe0a19cc33b0496 0x1c4a19dc639103e 0xf425d1c3990c92) (w 0xa843364ba586ce 0x1eb25d3c70d0e22 0x222c00c47ad95c6 0x2b8e41c86ae9117)) (q (w 0x11a40058b470fad 0x1d041ba86f4968f 0x1fc20d81c08e83 0x91612280189753) (w 0x11da5d5c51508ed 0x185c36a4bad895a 0x185426f8610975f 0x2b0e56182429763))) (q (q (w 0x2ece30984ab0c21 0x22325dac5590e89 0x18725dbc9230746 0x12c23b461d8c56) (w 0x2b1c301404b849e 0x17d423885f69773 0x17de28686068beb 0x29f25ddc80f107d)) (q (w 0x156c3694a7d948a 0x2efe2408934977b 0x1c325e0c5830c05 0x1c425e1c66b0b3e) (w 0x15e25e2c70d0542 0x2b342254b8f971e 0x2f1e3a4893e959b 0x1cee2e586db0e76))))))) (q (q (q (q (q (q (w 0x1b1c3abc7570485 0x1ca44e04bc986ba 0x137c27380ca9797 0x75c56b8564979b) (w 0x2f4652a8602979f 0x184a5e9c11503ad 0x2d1a5eac22b0a22 0x1b4a5ebc4bb097e)) (q (w 0x2b7c0ed4bd98c36 0xb9412b4bdb8702 0x1c445e2874506da 0x2f7e201844697bb) (w 0x2f861b586cf0de5 0x14825f1c90d088d 0x11b430686110442 0x1b6c37d4be588e2))) (q (q (w 0x2f9e31f86d30c92 0x181a5f4c6590d7d 0x2d1a5f5c56715da 0x11da5f6c52d0a52) (w 0x2e6a5f7c5ad0b4e 0x143c5d54b9b8b4a 0x295652a86069757 0x24c2828bf183b2)) (q (w 0x2fd60bd81d697e7 0x192c2c88a4d0e01 0x218c0f38886949b 0x334014804e97ef) (w 0x2eec406404f81a2 0x2fe628186ac9777 0x24b25fdc5030c09 0x2c242774bfd8e36)))) (q (q (q (w 0x2b443fe4bff8c0e 0x300656f838095a3 0x1a4449f4c0383ae 0xd9c34a8256980b) (w 0x301e3888bc5174e 0x1592602cc051271 0x1e2c3fb81d70b8a 0x204440387d510c2)) (q (w 0x76a604c1250f17 0x75a605c56515ae 0x140c3544c0d94aa 0x2b6656c81d6981f) (w 0x192c6024c11824a 0x301641086350e36 0x9c4609c65d0c81 0x305e27e8606982b))) (q (q (w 0x18d213fc29104fd 0x249260cc8170c32 0x10544574c1b8e52 0x30762e885d3127e) (w 0x2f1a3cbc8610f2d 0x2f1e2e585d1183a 0x24fa604cc090c05 0x30863738c1f8e36)) (q (w 0x5a23eec7dd08d1 0x9cc6094c238082 0x249a609c2570d4a 0x4dc4464c25876a) (w 0x18d452f8700984f 0x30a649a89390c96 0x3022615caa9124d 0x233c60d81f1178e))))) (q (q (q (q (w 0x3026358870c978f 0x2ce632585031671 0x24e4616c691183d 0x248c1d58b39185f) (w 0x306a618c88d0d1a 0x24f46188c33869a 0x165c2ca892f0dae 0x15c42bd8b970ab2)) (q (w 0x30c649a84711266 0x30d644685a9174d 0x2e9a5e3c933178e 0x24cc5e38c378af6) (w 0x4641048bea978f 0x12044998c351873 0x1b8c49189390a06 0x2aa44938c37126a))) (q (q (w 0x1b8c4998bc7039a 0x30d66198c2d1246 0x30d449785a5180d 0x24cc47886e30dae) (w 0x1aa45468634980f 0x30d63258503151b 0x30143fec80f0ff9 0x30ba602c1250ace)) (q (w 0x1a342408c37986a 0x1b4c30b8c369877 0x30de34684811842 0x24aa61ec2bd150d) (w 0x30a261bc93d186e 0x30145548b53185a 0x248c61086d30c2e 0x24b2554c9350902)))) (q (q (q (w 0x30cc36b4c059842 0x301c49e8aa9180a 0x24b42488c311256 0x301611386149553) (w 0x1aa427b850710d6 0x18d440d8861106e 0x185c617857b0c96 0x161c4468c210da6)) (q (w 0x24f4240868d1552 0x24ac6038c37125e 0x24d449684911862 0x301e24885709553) (w 0x1aa2617cbfd127d 0x24e43258a531476 0x1f543e04c31926a 0x15c401b85748f83))) (q (q (w 0x248c09f8578986f 0x2ce461a83ab08f2 0x1654497888d127a 0x30dc2bd8b970b2e) (w 0x223259cc4711266 0x10bc2d489271872 0x1a444998bc7174e 0x120461d8503127a)) (q (w 0x1a4449c89351246 0x24ac36b8c33125e 0x1b9c36986171672 0x24d455486911272) (w 0xf8c60d4bc78d1a 0x24cc56287491867 0x15ec5d38b349873 0x24cc61c892f178e)))))) (q (q (q (q (q (w 0x1b4c30b8b390dae 0x2aa434889390dce 0x2ff449f89350d1a 0x140c6184aa9925a) (w 0x2eec3004b399272 0x30843694bc78d52 0xe12554caa90c36 0x2aa44964c318f82)) (q (w 0x301e61b8c069553 0x11dc61dc697183d 0x2aa64998aa9187f 0x1832620c59b174d) (w 0x2aa44964c438b36 0x31162a98ba69553 0x24cc61d84770a9e 0x2e142b14c479552))) (q (q (w 0x2e1628184810d52 0x11dc298892b166a 0x311c49e864b1876 0x149c34689331272) (w 0x30b449789351552 0x30ee09281d6985b 0x1832616cc2d1259 0x11dc623c4e509c2)) (q (w 0x11dc5cd8c449893 0x312e34b8c2e988b 0x24cc5548c2d188a 0x1544604860c988b) (w 0x1a4c23b8b9b0aa6 0x30b45548933188a 0x204c42c87d69813 0x154430647d788d2)))) (q (q (q (w 0x312c49984770a9e 0x1f5a616caa9185a 0x158c25d86190b0a 0x1fac24084ef151a) (w 0x20dc41e88610ff6 0x30b427b86a91076 0x14ec298892d1256 0x24e43258c4b08ee)) (q (w 0x24cc49888ef1252 0x149c34686730d86 0x24d4604893d1552 0x2a343488c2e951b) (w 0x1f6c4028846951b 0x18d2604c4690dbe 0xa4c3894c2d8c96 0x1a2a622c6610c82))) (q (q (w 0xe1c36a4c4b857e 0x19841388640989b 0x1b941a286d4989f 0x15445ee874898a3) (w 0x1a5c37084770a9e 0x23c44998aa9185e 0x1f663ec846897bb 0x123a61fc933187d)) (q (w 0x18fc629c6410072 0x315e125867118ab 0x11e441e87fb0ac5 0xa5c35486471076) (w 0x140c62a86490ce2 0x30fc298892b166a 0x2aa4293868d1266 0x2f7449c8a8d0c36))))) (q (q (q (q (w 0x18fc52c86469077 0x20ee41d892c94b3 0x24cc298856b1891 0x30e43524c499552) (w 0x11c42a98c570daa 0x24bc6248aa9187e 0x24cc30d8a591076 0x20ee4968bdd151a)) (q (w 0x312a5eec6590e19 0x9ec3234c39898a 0xd2461c800d091e 0x315432e8257068a) (w 0x14c42a986d50c36 0x20ec34a869308ee 0x186c554893311e2 0x8a4446483b951a))) (q (q (w 0x2a364918b530756 0x1b5a554c6e10e89 0x24fc37087471866 0x30e6496883b0e36) (w 0x32261fc59b180d 0x7ac55d4c498082 0x315e21a89249897 0x1d6432688051831)) (q (w 0x14b4010800b17da 0x13cc2b18567097e 0x20843f587f71422 0x2034403880f10c2) (w 0x193628184810c02 0x223260cc2970cd9 0x180262cc567022a 0x16e2576c56715da)))) (q (q (q (w 0x316e2b88579026e 0x1bd2234c7db08d1 0x1f6e36986d906d6 0x1fb430085bd1421) (w 0x20744308851100e 0x2b8a62ec5031036 0x1a3c4288ae3859e 0x1bec59c882d109e)) (q (w 0x1b4c40986db10b2 0x23bc49486170c32 0x192c33986c31262 0x1a3e49c8503126a) (w 0x24d43258c5d0c69 0x172c5b14b399272 0x201c426860114a6 0x249415e868696c7))) (q (q (w 0x4b400c84c30e52 0x2ce423c8579026a 0x301c2bd85b90d1e 0x131c41d88f1125e) (w 0x30e449e893308ee 0x7ec2234c5f97fa 0x102c4578927076a 0x1f343948925082a)) (q (w 0x1bec446884f10a2 0xfc4603857b0b3a 0x2b143a2874b0db6 0x192c499883b18be) (w 0x24d449c8c39127a 0x2ce2427cbfd127e 0x24d459a84810d1e 0x24ac496893d098e)))))))) (q (q (q (q (q (q (q (w 0x1b641f486848d1f 0x1122530ca610c2e 0x78c5078a150ec2 0x183430884f70a22) (w 0x102c4938a610af6 0x1b6c1f88729124a 0x2b143a2874b0902 0x213c495868f125e)) (q (w 0x20ec5fe893f125a 0x24f44998477126a 0x29aa347c9391872 0x16342c4884f859e) (w 0x20dc5b186a90d5e 0x24fc32589311252 0x29ae52586fa94c3 0x16442ba812d1119))) (q (q (w 0x199c12b4b398af6 0x137c1b48b370d72 0x2aa436b874709b2 0xf9460d4b638dc2) (w 0x135c26f86870e96 0x1c6c49f8b631726 0x24cc23b883b11e2 0x2c24302468f8d1e)) (q (w 0x2f5a5b1c09309e2 0x193c013852d0a52 0x18d431d84ef0ac6 0x218441087eb0fee) (w 0x2bb44068807101e 0x24b23f5c4810c02 0x30cc3a3468f8d1e 0x203632486348fef)))) (q (q (q (w 0x1a3a430c1250701 0x157a347c92d1842 0x1fdc49f455f820e 0x1a3c36b883b0e36) (w 0x164c603468f925a 0x2f5e03984c48fef 0x24e25fec6850d06 0x309a60dc935185a)) (q (w 0x30864938b53076a 0x284440ecb1f1039 0x1d1258fc9391836 0x30ce3738c278bc6) (w 0x172c2e88745127d 0x24c447789290fd6 0x206e52e881a9873 0x297630985570c29))) (q (q (w 0x1d1262fc6490d75 0x12045084c61958a 0xfa416c82be98c7 0x2c0c2388bd698cb) (w 0x1a3c41d861b0d06 0x24b43a58c1e97af 0x24cc5eb847709b2 0x1b64341807318ca)) (q (w 0x20ec3478b030c36 0x196435c468f91e2 0x2f5e56e856291e3 0x13ca633c09303b1) (w 0xe8c2254c6988f2 0x24c58981d898d7 0x31b61dd87109627 0x11dc2a98c61185d))))) (q (q (q (q (w 0x31be347883b1266 0x9ea30ec23f0c39 0x8e4140427b8472 0x1bce31886f28503) (w 0xafa1aac23d06a9 0x8ec16042bf8476 0x1bc631886f08583 0x2a2a1a9c23d06a5)) (q (w 0x18c437a4a8b8c62 0x1a8e31786a28deb 0x19c2336c62d0cd9 0x18bc35246718c5a) (w 0x19be316866e8d4b 0x2e0254ac23d1529 0x8e413e4b81887e 0x2f863188be084fb))) (q (q (w 0x31923a0c55b0e81 0x18943294c65847a 0x1b7e31486de8ca7 0x1302242c45d0909) (w 0x8cc15644c188be 0x19563128654855b 0xd0a32bc6250cad 0x8c41344343846a)) (q (w 0x14be230852e84d3 0x1862135c23104d5 0xfc439d4619846e 0x2f962f28be48e77) (w 0x18825e4c6291791 0x11845f64621847e 0x2b8656a8ae088c3 0x1faa5f6c0111825)))) (q (q (q (w 0x1d6400547eb8b02 0x1d6e3ad800a8eb3 0x2a3a9c7530015 0x1e34121400b8eaa) (w 0x1e363c782428eab 0x90a3c7c7910485 0x1e5412147918f26 0x1cae42e872a8487)) (q (w 0x1dd23bec85f0ef9 0x20f43b5477590a2 0x1dde40787768ed7 0x1de23b7c7d50edd) (w 0x1f543bf47798faa 0x1e4e42c88128eff 0x1e723cac8590fbd 0x216c3cf479d90b2))) (q (q (w 0x1e3642d878c8f3f 0x209a3eac84b1029 0x212c3a947df9096 0x1e3e425878e8ea7) (w 0x2a3ecc84b0fb1 0x20d43c8400b906a 0x1da640287688f23 0x1d623b8c8050ee1)) (q (w 0x20142344759900a 0x1e6e3e3879a88d3 0x1d6a3dbc7c70f6d 0x8e400c475b8f8e) (w 0x92612480188473 0x6211fc23f0031 0x8f400c423b8476 0x91e1238018847b)))))) (q (q (q (q (q (w 0x623e3c8cd0031 0x245400c48059232 0x204e4568018901f 0x6240ac91d0031) (w 0x21a400c48279222 0x4600882568033 0x95a00ac01504ad 0x118c30c4017802e)) (q (w 0x154c5f042578c46 0x188e31887408c33 0x18823a0c2351791 0x7d45f9462180de) (w 0x20f63178bec906b 0x20ec4998c61183d 0x21461f2874a9097 0x1ca438d8925127e))) (q (q (w 0x1b2c341868509b2 0x1a3c637883b1096 0x16142be84689097 0x216e26c860c90b3) (w 0x2852425c84b1259 0x294a42ec4f70a22 0x9e41a9485f97ae 0xafc323825110d3)) (q (w 0x8f41f68537091a 0x123429b48ad81ea 0x24b2466c0f5047a 0x212c488c9370e4a) (w 0x54008823c9097 0x24663928936922b 0x1b5248ec3f7088d 0x1af25e4c53701ea)))) (q (q (q (w 0x1f4c2244bd789ca 0x2fb63ac87b497c3 0x2fce37f8add0ac9 0x2e4a609c17d1875) (w 0x15445de4c1f8d36 0x1b542a986d8977b 0x31c658881d898df 0x31ce3a482e50d45)) (q (w 0x10043ae4c27984e 0x31d623c8a588803 0x1ab263bc6e317b9 0x8843094c799666) (w 0x1c0263dc5e90a22 0x31fe2258c7d946a 0x1af435c83010c92 0x5c0088ae69903))) (q (q (w 0x149c36b4c83802a 0x141c3564c85867a 0x31c663884f0990f 0x31c2644c00f0345) (w 0x2eba645c0930a0e 0x102c3a54baf867a 0x112c2188b52991b 0x32462468ae6991f)) (q (w 0x111a63bc5a518ed 0x1c844964c938fa6 0x325e4258c959276 0x320a5f9c11917e5) (w 0x326649983c50796 0x13ba64dca1d088d 0x233a533c6a914ce 0x10543a44c9d83ae))))) (q (q (q (q (w 0x328616d86a4993f 0x4342bb4ca38d16 0x329e34686a8994b 0x20a25f9c3ab17e5) (w 0x2d9c37f482988d2 0x32a64268b67888e 0x32ae3ff8adb0fa6 0x20963c688250ca5)) (q (w 0x1aba639cc730e89 0x1d2a656c44b0ec2 0xdd43794caf86ea 0x32ce01985789963) (w 0x32c63a28cb10e95 0x13643414cb589c2 0x32e627b86b8996f 0x24d45c984f71871))) (q (q (w 0x24cc30b861b0d96 0x30e6347883b127a 0x2ee2641c9331905 0xb746414cbb8406) (w 0x2e4c26f8b68997b 0x1d2a65fc61b0d96 0x2962660c5cb183a 0x2c0c30d82bd1922)) (q (w 0x1a3c29a883b1266 0x19743748c829923 0xad45c986b916d2 0x1a0c34284d709b2) (w 0x330e41d893317fa 0x1c02662c0250909 0x331e198864916a6 0x11da664c1330ae9)))) (q (q (q (w 0x157a665c5ed0bde 0x29b22afc6e70a62 0x1abc16783630512 0x294c3258bc70e02) (w 0x2ed62ab8bb4999b 0x8244464ccf9962 0x334e104844699a3 0x15dc2b880ef0a71)) (q (w 0x18fa66bc48719ab 0x335a66cc4870cb6 0x4342ba4cd788da 0x3376243863e99b7) (w 0x2ff266fc4870aed 0x186c66c4ce188d6 0x129c25186b899c7 0x1af425686ba99cb))) (q (q (w 0x33a6099857699cf 0x33162788cc509dd 0x1afa675c3010895 0x186c3ed4ced8662) (w 0x33c630d868299df 0x12e42358c751421 0x284630d868317fa 0x31d638083630dbd)) (q (w 0x33ce37385310da5 0x1b5263acc750df5 0x33de1a28cf58dd2 0x13bc02d80210eb5) (w 0x80c6154cf989e6 0x33e43fa4c2b83d6 0x158c2b380dd0a5e 0x14be20b801481bb))))))) (q (q (q (q (q (q (w 0x13cc277805b0981 0x33ee26e80c88feb 0x327608681331939 0x1aa435784d5109d) (w 0x11e42bb44d58c96 0x33f63ae882a909f 0x15c267fc73d0d71 0x2abc3014d01890e)) (q (w 0x324c4084d03888e 0x33bc236868e9927 0x12c42b84d059266 0x341e34784871486) (w 0x1fa2684c2d9057d 0x12e42784cf999f2 0x34363248a429a17 0x2ccc2b186a908f2))) (q (q (w 0x343e403880b15b6 0x28cc23c852717cd 0x49440485670aca 0x233c0fb8a511956) (w 0x248c21a892716a6 0x2f9e30d84310852 0x344632384a70c81 0x339c37486691979)) (q (w 0x1a445b48a9b0e96 0x32f627b85031272 0x1bd265dc3f71975 0x29c45b44d1386ea) (w 0x2645a34d158d22 0x185c3f589349a2f 0x330465e8bfd17ce 0x23bc49489310d22)))) (q (q (q (w 0x31d265ec46b125a 0x16ec29486011496 0x1802294c71b0e42 0x1a34404874d183a) (w 0x217c5c287f90db6 0x1e4c42185290ac6 0x192c62e863504ae 0x140c5f389350902)) (q (w 0x24943478cbd1272 0x24fc390893b0e52 0x24b439289370e36 0x32f461c8cc28a53) (w 0x249459a892b127a 0x24fc390893b0e52 0x24b439289370e36 0x13bc2de860090bf))) (q (q (w 0x1fec3fc87ef1012 0x2f9c4924b858ac6 0x24fc390893b0e52 0x140c39289370e36) (w 0x24b449e885f1272 0x2e145df892b166a 0x149c42f89390a06 0x2cd4495893d0a52)) (q (w 0x33846614529925a 0x217e3488b690d96 0x233c27b81f71901 0x10d44938b530fd6) (w 0x185c30d8429126a 0x24c4348843117fa 0x2efe49688ef1252 0x186c508873d0da5))))) (q (q (q (q (w 0x193425d8c629423 0x201c5838a11126a 0x2efc49c85030c02 0x24c4499868f08d6) (w 0x24ac49e88ef1252 0x24ec3948925166a 0x24dc38d893f0e42 0x14a42e5892d0e4a)) (q (w 0x33c426c8bfc8c9b 0x21346634a118c36 0x2b6c54d86bd10d6 0x2e142b184f70a0a) (w 0x10c450889350902 0x24ec39489250d22 0x24dc38d893f0e42 0x343a5dfc92d0e4a))) (q (q (w 0x120449a8a110d1a 0x24e42818601170a 0x24f43268527177e 0x1c8449d8b351256) (w 0x172c4968725126e 0x4342bc45298a52 0x12342bb464d88f2 0x2efe2448576966b)) (q (w 0x2f9e53e848908ed 0x31d260ecce50ae1 0x20cc4248a0d08ce 0xb3c14483630eba) (w 0x28cc3578a530e02 0x2f1c40588091666 0x75a1b1c64b0c02 0x12c454d48339576)))) (q (q (q (w 0x10a44934c398956 0x1a4461c8c1c98bb 0x32f639e8ce4983b 0x2f1c33b8675163d) (w 0x140c477893106c6 0x2c7e49c89350c96 0x20e44238a3318e9 0x173c2e684d508d2)) (q (w 0x1f5a663c64b06c6 0x30d453382570976 0x111a3ebc5030c96 0x2d4c0f58a67946e) (w 0x105420588af124e 0x1d143a586db07e2 0x233c3eb868d16a7 0x223423c8cc9026e))) (q (q (w 0x16242c885710aea 0x192c2818cc70af6 0x124c60e89351272 0x24a4498868f1a0e) (w 0x24dc49f892d11de 0x33041b14c359276 0x1c9439088ef1262 0x1c6c49f8729124a)) (q (w 0x2d4c4674cc18a06 0x2b8a683c133026e 0x2b8e60d8a0d1712 0x341c2bb84790fae) (w 0x223440b883104ae 0x16342c4859108d2 0x131c3258cc10af6 0x324441d8477126a)))))) (q (q (q (q (q (w 0x14c449489311266 0x30d442f89390a06 0x1c9449b893d0a52 0x1c8449d871b127e) (w 0x33064968729124a 0x341e37483490da9 0x2ff433186991906 0x11ac30d84871486)) (q (w 0x1bf439d86049a1f 0x249c61081f7088e 0x2ab442087d30852 0x1cee41c8a33107e) (w 0x17f62e085fd1939 0x66c03e8415038d 0x30ac0fa88af10d6 0x2ab42fe860503c6))) (q (q (w 0x1aa4420883f14d2 0x24fc39489250d1a 0x2d4c09988cf0e36 0x4cc09b8ae7119e) (w 0x2494499857714fa 0x14d438d893f0e52 0x15ec49687211276 0x2ff22fec591111a)) (q (w 0x1f5c34687450d96 0x331c2c485fd08f2 0x124c68789350c96 0x24e42818cc108d6) (w 0x24a44988c3510be 0x2494294893d11de 0x24fc390893b0e52 0x24b439289370e36)))) (q (q (q (w 0x14c465f84768bfb 0x1a44499868f1986 0x2d4e365874690bf 0x30742f98bfd082a) (w 0x1a4442f846b08da 0x7ac50d8c9c90bf 0x4cc4678a6102fa 0x16444578577111a)) (q (w 0xd8c26385ef0af6 0x20ec298893508ee 0x24c4499868f1922 0x24dc49f893d11de) (w 0x298649c85cb1276 0x1b445fe873b194d 0x2b9c15e819b07de 0x14d40998a7d119e))) (q (q (w 0x16442b88577111a 0x105432583630af6 0x11b468785f3126a 0x24c44998a6108d6) (w 0x172c496893d11de 0x24fc49b885f1272 0x2b8a1b1c5fb1276 0x11a440b883104ae)) (q (w 0x16342c484c70fae 0x24d458f84770c96 0x24cc3478c910a62 0x1c6c49e89291262) (w 0x1c9449b8729124a 0x24e428187211276 0x1d1c3668bfc8e77 0x105415e819b07de))))) (q (q (q (q (w 0x2b9c29a8b3894c3 0x16243eb868d14c2 0x12242f98935163e 0x11ac23684931a1e) (w 0x140c1b184790e76 0x24a4498885f1272 0x1ca449285fb127a 0x1c9449b871b127e)) (q (w 0x14a449687211276 0x112a1b1c5fd0b96 0x2d4c5fe45298f92 0x1cee5d586128bfb) (w 0x1f5e2bd85ad18b1 0x217e26280130a6d 0x24fe39d85930c21 0x29863068515192d))) (q (q (w 0x187a571cc391569 0x1a4454d8bfd0cb6 0x24b4571891895cf 0xd8c4978c951096) (w 0x1f4c6474b1f985e 0x285450781ff1082 0x24d4214886b124e 0x12b428b84a31486)) (q (w 0x2ecc2f588af09ee 0x9a259cc9391096 0x1e6c18a8119022e 0x206422585670c72) (w 0x95c3e98adb1432 0x1c046148857109a 0x24d432581fb076a 0x120462e81179272)))) (q (q (q (w 0x24ac4468a43126a 0x16642d684a50962 0x24dc59c86150af6 0x24f43948725124a) (w 0x24b42f588af0d86 0x24bc64a884b1766 0x9a658f8c2f06c6 0x1b4c36a83510a6d)) (q (w 0x1e6e508861b0e7a 0x320a08bc587022d 0x30e44884b1f8826 0x32544258c2f14c2) (w 0x249a530c363125e 0x85c457888d022e 0x285208bc20f0426 0x2c1c44688370452))) (q (q (w 0x24c58b84f3022a 0x24d42408117119e 0x1b0c49e86731486 0x298449c826903c6) (w 0x21ac25184ad09ee 0x24bc64a884b0a2e 0x3434357411786c6 0x11e42408b33126a)) (q (w 0x141c6338b130f0e 0x283c457886b02fa 0x24bc114821d044e 0x9a40f18c9506c6) (w 0x24dc08b860c962f 0xd8c497892d0e4a 0x2ce63948c56822f 0x2854354840b16e9))))))))) (q (q (q (q (q (q (q (q (w 0x24c0ed87871666 0x24d43258b39119e 0x43449b89251486 0x1944392872910d6) (w 0x13dc25685170946 0x45c495860d125a 0xd8c497884b127a 0x9a40f18c2f192a)) (q (w 0x1ab208bca611272 0x28cc59986ff16de 0xed422587cd0f9e 0x21ac4938a0f0a0e) (w 0x85e0f18215042e 0x21ac380822b1849 0x2c7456d8093109a 0x78c32584810fae))) (q (q (w 0x15ec10b88cf022a 0x30bc1348a611272 0x22342cc892b127a 0x325442581170b5a) (w 0x244210bc363125e 0x12c410b89351486 0x32544258117094a 0x24b208bc363125e)) (q (w 0x2a3422542179672 0x1af421887c90602 0x24e463386911436 0x89c58b892710d6) (w 0x182c0f1893d0452 0x2494392893704d2 0x85c467817d0e52 0x45c49685eb115e)))) (q (q (q (w 0x1f5e6178363125e 0x159c240879b1269 0x4545e987850ff2 0x15843eb888d0b0e) (w 0x3254425846d127a 0x1c9449b826903c6 0x233c0be8729124a 0x24b42f588af042e)) (q (w 0x30bc1b1892f022e 0x1af420983328f37 0x2a6c60e86690bfa 0x28523ebc46b0d22) (w 0x2ccc3eb89390a0e 0x89c4358c670f0e 0x343c49a81e30452 0x103c58f47d79096))) (q (q (w 0x2a6c60e86690bfa 0x2122435c46b0d22 0x151436f82cb0eba 0x111c225825f06b6) (w 0xe0c1c086fd0e02 0x286c55c8a330f92 0xed408981d70f0a 0x44404c8b489223)) (q (w 0xb2c1fd8315021e 0x111c22581d703b2 0x2832087c7d314d2 0x1abc3548831059e) (w 0x306c25d84eb08d2 0x1b5429386170b92 0x1c0436d85450dae 0x208c42088570dfa))))) (q (q (q (q (w 0x248c1a6810f1006 0x24a449883b51222 0x124c361872d11de 0x1f5c44685cb03c6) (w 0x233c2f588af02fa 0x21ac49c864b042e 0x343c49a82690c16 0x1c9449b879b1256)) (q (w 0x24b439489251096 0x32541b1892f022e 0x249462e893d185e 0x3282087c92d0e52) (w 0x446341868b09ca 0x240a08bc13b1669 0x9ea10bc7f50fca 0x1a6c3a242698072))) (q (q (w 0x1904134863e86c7 0x3114389838d04d3 0x144c35c438d8c82 0x199423b479b8d26) (w 0x20c627c8d168faf 0x21ae2cf859508ed 0x3152477c65f19b9 0x11da488c63f094a)) (q (w 0x284a2d4c5b10b52 0x301a498c55709be 0x1a4c35c493d973e 0x29861b68c82942b) (w 0x1d2a546c69708ed 0x1d2258bc6990826 0x9aa58ec6ef081e 0xee43884b398f32)))) (q (q (q (w 0x2dbe211874a96a7 0x199c35d82990e25 0x33444934bd38d22 0x308616b83329837) (w 0x248a612c46d192d 0x19ac6414c298232 0x2a6a615c699192e 0x13dc57a4c359756)) (q (w 0x140c54d893895eb 0x13dc35f4c5789ee 0x28565d58a1498b3 0x1294488856b0d1d) (w 0x2d4a62eca430c36 0x31141344b538dca 0xe3630d838c991f 0x197c41d8a111551))) (q (q (w 0x324617287489077 0x75a64bcbbb0c09 0xd2436b4c9d8226 0x10c45db4ca18dca) (w 0x24942058927088e 0x180c40887d30e52 0x17bc1f888af03fa 0x2aa43a3892d0b96)) (q (w 0x21ac2d18697111a 0x1b842bd892f1266 0x22be64a8c2f021e 0x1fec30b8a630c69) (w 0x120407a85630daa 0x24d4293854f0a6e 0x1924258883b0d1e 0x249e49586e10af6)))))) (q (q (q (q (q (w 0x16c4446834d1851 0x2bb4293868f0dae 0x1ca45c289250b76 0x315c49a84810af6) (w 0x1b84497892718ba 0x24ac64a8c2f021e 0x1a3e48c892d115e 0x2b6c1c08c850ac9)) (q (w 0x223622387c90f72 0x306a347c68f1259 0x22be6418c99078e 0x17ca493c083018d) (w 0x1b845548747082a 0x1aa44578c96926b 0x11b449a868d0d32 0x249441d8ba708d6))) (q (q (w 0x24b43928729126e 0x1c445e2892f1266 0x1a9c370870d0c92 0x3254347892f0a06) (w 0x1d1a41dc10f185e 0xdb458f48af8d3a 0x24943488747125f 0x24b43928729126e)) (q (w 0x1a3c3708711178a 0x24ce0878c2f192a 0x24de23b869b1551 0x20ee41d89331271) (w 0x2aa43a482e514c1 0x2f14388883b0b96 0x32543478c2f0dc2 0x2f24369468f821e)))) (q (q (q (w 0x120431a86171077 0x298630d88ee9267 0x6742bb800d0281 0xfbc21a80f30a6e) (w 0x1b541e386d70cfe 0x1d1c6158b5306ce 0x30943948925125e 0x17ac2538bc50e22)) (q (w 0x1c34256860d125a 0x325442585ab0dc2 0x2464617868f021e 0xa74336410f925a) (w 0x246616d82be8d1f 0x249623686ed174d 0x32c2497c6990e8d 0x158a576c4770d2e))) (q (q (w 0x292c3014b1f95b6 0x2e1623685f29497 0x2ede18883150eb9 0x9ea5e4c12503b5) (w 0x13645c64c1b8062 0x14c437186d2984b 0x30ae29a85749853 0x1d3a1c6c6590719)) (q (w 0x11da617c75501be 0x315e3488c39176a 0x1afa62eca2d1021 0x11c42d94c858532) (w 0xda41a94c9588d6 0x2e7e26c8b9e9933 0x181a653c469108d 0x32fe3548cb19776))))) (q (q (q (q (w 0x181a660c54f0a71 0xf3c3894a6b94d6 0x138423b4cc38cc2 0x33465228ce8998f) (w 0x2b12576cac515d9 0x337630a86130b56 0x1d1a674c11317b5 0x139435c4d0d8dd2)) (q (w 0x1c1435c4d0f88ee 0x18da68bc69b0e8a 0x5940e54d198c2e 0x347628186ae9a37) (w 0x186c52c4d1f9666 0x348657986fc94b3 0x348e01a80ef0471 0x34963aa879d0559))) (q (q (w 0xd82693c72512a5 0xa2416684d30a8e 0x15da166c1ad0356 0xed44ac43618b3a) (w 0x2c1c634857689a7 0x31a630d868a8a8f 0x340a694c71d1281 0xbc2695c591076a)) (q (w 0x6343ad4d2d8f4a 0xc1c3aa4d2f8312 0x63c3ac4d318606 0x179423b4d338316) (w 0x174c65d4d358bd2 0x2c362898b0c9a6f 0x34e618183070485 0x253c00b801511e9)))) (q (q (q (w 0x153c36948f58022 0x34f630d8d3b8ab2 0x2c6269fc54f0a6d 0x9bc3204b19822a) (w 0x350e34986bc9a83 0x351634284db0989 0x31d2584cb0909e1 0x253c47a4ca7994e)) (q (w 0x10540cc81c491eb 0xc343258c7e9a8f 0x1c0452f863898ff 0x71c07281ca94bf) (w 0xa8c25a804e81cb 0xb843a5404f81a2 0x186c6514d4985ba 0x12c423b4ca399e2))) (q (q (w 0xd2437286d49a97 0x353e16e86bc9a9b 0x1b7a6a8c17d03b1 0x1ed442383430e3a) (w 0x133435447b586ba 0x20843f884fb09de 0x226a266ca19106e 0x354e1d18af30b46)) (q (w 0x18da6aac2011155 0xdac1aa4d579712 0x15c4691857686ab 0x192412c87509ab3) (w 0x18ea6adc63f0c8e 0xc6c596481f903e 0x1eb41794d5d8496 0x147e26b851e8f5b))))))) (q (q (q (q (q (q (w 0x15da567cacf0895 0xdac1a94cc19982 0x358636c86d31abf 0x15e42ba84a50921) (w 0x359651986fc9ac7 0x2b3a6b3c2c71691 0xa5c13d4acf8746 0x22626b4c63f0c8e)) (q (w 0x354c4a54d6b8412 0x35b62438d689aa7 0x246634589190d05 0x2d226b7c48708ed) (w 0x17ca12ec26504ba 0x9963a4874709ca 0x27aa6b8c30f10dd 0xc346354d73965e))) (q (q (w 0x1e963d282ee98d7 0x35d625884a70aed 0x35de3e487b906fd 0xf426bcc09505e5) (w 0x1c445e2836d08ae 0x213e2bd884e88af 0x35ee01880330c8d 0x19026bec2631399)) (q (w 0x3e40d54d7f8cb2 0x199435c40f98302 0x1a1434c89148303 0x2a541b3862d07da) (w 0x36063888bc50e1a 0x1a14317886b1075 0x360e37086d507da 0x2a5412a8d4b0e1d)))) (q (q (q (w 0x36046c18d4b86a6 0x1b8436a86d301ea 0x1a241f483529b03 0x1d143a384d906d2) (w 0x104c3a343e98d2e 0xd9c31689150d32 0x1c445e2870d152a 0x360c69d8d809b07)) (q (w 0x1b5436980f507d2 0x1afc35243e98dc2 0x1c3c1e8824b0532 0x16a423b8a650962) (w 0x10a4342868b0c5e 0xfa46a583ed1a9a 0x34ec36a86d301ea 0x1a1426d868a94cb))) (q (q (w 0x234c2838b1289b7 0x15ac2474d4b90de 0x360600682bb1ad2 0x8ec13b88cd0c8d) (w 0xfb41a98251057e 0x1a4c3368d8101ea 0xfb41a9824d08d6 0x19b2466c0f509b6)) (q (w 0xbe417e86bd0c8e 0x135c41d82bf0ad6 0x1c3c46686830986 0xd4c54a824d04a2) (w 0x299423584db07da 0x34ec36a86d301ea 0x29961868b3c919b 0x2cf604a80a310cd))))) (q (q (q (q (w 0x32fa6c0c5070d5d 0x35f44a54cbf8a06 0x360e28388789afb 0x2c262818b090c0d) (w 0x15926c2c30d1645 0x120458c4d87824a 0x362604280d09633 0x25f446a81f510e1)) (q (w 0x36360898b229b17 0x35a26c7c6950d09 0x10cc262800d091e 0x363c5d384771852) (w 0x2a5415a868b09b6 0x2f143888367122a 0x3d4466870d0c5a 0x362a614c6d50da6))) (q (q (w 0x36460f180d11506 0x34726c9c12517b5 0x34764c3897d141e 0x2ccc68e8b811645) (w 0x34766c881db0f0e 0x3656476871b11b5 0x3440878b3d1a3a 0xf4408681590c2a)) (q (w 0x10d421984291aea 0x12b425a86490732 0xb84614846d1076 0x363c1f4868505ce) (w 0xd9c48a8a95056a 0x1c343168bc50e22 0x1b5436980f5119a 0x30a628184f0919b)))) (q (q (q (w 0x318c3afc75f0fd9 0x28c46a4c638902 0x5400888049a3b 0x4447c480593ce) (w 0x201a6cbc969002a 0x5c6cb45478a8e 0x366624088e29b2f 0x238400880150f8d)) (q (w 0x23f26cdc8e1002e 0x26040088015002e 0x1b546378a8a9b3b 0x368652586fe9b3f) (w 0xa4c1b3838907a5 0x3696688848e9b47 0x25e26d3c61b0c8d 0x19026d4c9830902))) (q (q (w 0x286431b4dab8c36 0x36be2a885369b5b 0x5aa379cb7b0de5 0x32443a24045808a) (w 0x2c7e2408b1e96f7 0x1a12648c69d1ab9 0x1bcc3784d5d8d32 0x17442e988c88de3)) (q (w 0x94c34a8b2c8de7 0x36ce28186069b63 0x36d64e285911131 0x1afa337cd750cdd) (w 0x174c4594db79756 0x2c1c2784db992ca 0x36f634886ba9b77 0x17a430984e30395)))))) (q (q (q (q (q (w 0x370629a8d629b7f 0x370e1e283cb0021 0x1bcc45c85e1138d 0x18445d885f88bc3) (w 0x371637087468de7 0x1e5e40384810f2d 0x31c06784e30111 0x12fc25d84609b8f)) (q (w 0x372e27286a29b93 0x3736235846d0bf1 0x1d222ebc5e10bad 0x5022f0c7471b96) (w 0x1f1a61bc575186e 0x23926e5c0ab014e 0x13c415384bd0d0e 0x373e467809505e2))) (q (q (w 0x3746288851708ed 0x138425686b10a39 0x137c56285f29ba7 0x30626eac55b1996) (w 0x306638787110962 0x148e291846b0a49 0x14964708ac51b29 0x375e69d8bbd0c19)) (q (w 0xc346ecc64b0d55 0x18fc2518b2a9bb7 0x366a31fc6690c82 0x187a6eec329065e) (w 0x1c8446d4ddf8d9a 0x31bc23b4de191d2 0x1a446578b689bc7 0x1d1c6ea874a995f)))) (q (q (q (w 0x379634e8d4e9bab 0x1d945838d0b1b9d 0x82c3028811100e 0xc9c46788d5167a) (w 0x237427b83010636 0x339c28c88670a2a 0x236c34e874b0b96 0x373c16e8ce69b9f)) (q (w 0x1ca446d4dcf8d3a 0x37542098de791a6 0x373e34e88e11b9e 0x37a6377840f0e8d) (w 0x37ae46d872511c9 0x1b026f6cde90d22 0xa6435d4def8532 0x199c5e287130e7a))) (q (q (w 0x24c43338c849be3 0x33fc3874c8591c2 0x23846f88931190a 0x2eac3064c858cce) (w 0x2ab462c860699ff 0x222410484470fa2 0xf3c14c83f111aa 0x1c3c3a483990796)) (q (w 0x239262cc57b0cce 0x37c647486910e3e 0x1f445568cb90c0d 0x112418086ba9973) (w 0x105445582031972 0x15ec6f8874b07e2 0x321462c86e10cce 0x316421488d498b3))))) (q (q (q (q (w 0x2e6c2878d1698b3 0x32144708c5911ba 0x1b8438f88e898b3 0x31645e98bc511ca) (w 0x1d1a5e9cded1b36 0x2f4c6f34c598d22 0x321628c847697a7 0x124265cc3011459)) (q (w 0x14e629c8cd5001e 0x233266ac4210e91 0x19c2626c61b189a 0x1c2e38582a10962) (w 0x236c46e8d371155 0x23845548c611996 0x10ac46a843111a6 0x1c744764d378dc2))) (q (q (w 0x234c2bd8d371bdb 0x10dc467830d0862 0x34de473842b11aa 0x37c636a861b174d) (w 0x37b26f9c71d11a5 0x238469b8df10dc2 0x290a69bc43111a6 0x24626f8c4b1094a)) (q (w 0x9c413783530026 0x30f46cd865d0c82 0x33c43458ca305b6 0x1c6c4764c3d8c36) (w 0xac433882689beb 0xfb46f34df78496 0x123c00785369bf3 0x123429a87c69bf7)))) (q (q (q (w 0x37f46708dfa9bfb 0x1cc6fc86d918de 0xbca6fcc61b0d02 0x283c27a8dff956e) (w 0xd4c0658429167a 0x12e4009806b00ce 0x9c413788cf098a 0x1a644738d9b0522)) (q (w 0x1b643ed836b0d22 0x344412c885f0da6 0x11b425184870952 0x136c342847911c2) (w 0x37d242fc61b1bf2 0x1314006848f19e6 0x136c42f847711b6 0x217e30d88e11bf2))) (q (q (w 0x33cc36986eb1879 0x186c2388c6f0a62 0xc341018af0987b 0x175c46a83f90a06) (w 0x311c21588ab11ba 0x1b541ba83770392 0x9343388269068a 0x239c47684e5119e)) (q (w 0x2cf453288d487f3 0xa7415180cb0856 0xd4c13886410c92 0xfe437a8d9b0daa) (w 0x1a5c47387db0ad6 0x30f423b869309c2 0x19424788cf11a6 0x1ac15d806f057a)))))))) (q (q (q (q (q (q (q (w 0x1a34470800d0026 0x1a2c1538cf105b6 0x1f6a1fcc61b10be 0x12346fe8c3d151a) (w 0x217c678861b11c2 0x37ec34b87da8baf 0x37ca532c61b08ee 0xb6c476883d0692)) (q (w 0x31bc238868b19e2 0x13ec6534a8d8c36 0x2ccc42686a909fe 0x161c2b187fb15b6) (w 0x149c2aa816f1112 0x239c33886d30542 0x2a3439686910dce 0xdc532853b1a7a))) (q (q (w 0x31542478649005a 0x23841fc85d711b2 0x186c36188df11ae 0x33c434688eb08f2) (w 0xc0406543f990be 0x13fe17a82ef167a 0x13cc28386bf11cd 0x175e0658867167a)) (q (w 0xd1436a86e91bd9 0x175c1488d9b04d2 0x234c27f87ab0fe2 0xaec15e8065119e) (w 0x33c416d847900d6 0x128c42f868b054e 0x344412c84a9094e 0x2fca27fc61b07f2)))) (q (q (q (w 0x3a40b788890b0e 0xd4436c85271a46 0x9c413788d11232 0xb6c3748d9b0526) (w 0x1b6c30d868b19e2 0x9d4218891884df 0x22242c38bf311a2 0x149c69180e902de)) (q (w 0x1b6c13787db1516 0x236427f87c71076 0x121c24584a91a22 0x217c1fc846d094a) (w 0x3a630d88e111d6 0x5be36a83451199 0x366c34c8a971605 0xfa436a8345189e))) (q (q (w 0x3a46ca861b0dc2 0x9be2198c8e81d3 0xfe6349865b08ed 0xfe4338846b1945) (w 0x31bc372848b8dd2 0x35a46cd83450daa 0x1cc15d82b719e2 0x191c14b88e1001a)) (q (w 0xade0748a430c36 0xafc07a82770f8d 0x1b946a686d30daa 0x1f1c13b82be8577) (w 0x1b4c36a80f50692 0x12a4375848a8953 0xb6c3408d9b0576 0x186c323829711c2))))) (q (q (q (q (w 0x122e15b80e91486 0x13fe13a8431057d 0xd0c3d88d3105dd 0x1f041c1837f01b6) (w 0xe9437e88570eca 0x237c465842911aa 0x1b0c46782bf07aa 0xa9c12c8a430c92)) (q (w 0x234447586db06ae 0x94415d84a909fe 0x186c0748647056e 0xbac38e8a7a8577) (w 0x12a437488ed0576 0x3a430d864704a2 0x34dc6b442bb856e 0x1bd4007865f0cb2))) (q (q (w 0x122c2a986cf0a6e 0xa5c15d8d9b0562 0x186c07486471486 0x154e43487c68953) (w 0x356425440f581ea 0x1b5463786f50e0a 0x1cb415a82b701ea 0x191c14b82bb1b36)) (q (w 0x3d60748a430c36 0x154c007834f1ad1 0x172c3a544a98c8e 0x122c67086708aa7) (w 0x1b5407a88ed0dc2 0xadc15884a90db2 0xa5c15d8d9b056a 0x3a4521861b0c8e)))) (q (q (q (w 0x175c6e786bc8baf 0x12a436c80f511da 0x366c16b82b1056a 0xa5c15b848b0576) (w 0x3a4521861b0c8e 0x1b541a48de681eb 0xa5c34c8d9b0dd2 0x1a140748a430c8e)) (q (w 0x3a66ca861b01ea 0x15da07ac65f08ed 0x161c44842b1872a 0x161c44742b792e6) (w 0x161c44d42bb92b2 0x160c4ea448b8b02 0x225a245c48b114e 0x18e2254c9a50b22))) (q (q (w 0x11c429045d78902 0x12a44d9485f88da 0x129c603448b8916 0x298c31b44a98ae2) (w 0x18c274808690d3 0x233e0e281cb0e96 0x237e2358bef1569 0x357a532c51b1679)) (q (w 0x15d436980ed0722 0x29ee6378d3b0a62 0x3272074c0e911d1 0x5c4134a8b83ca) (w 0xf144ef8dc3002a 0x10e44694a8d8796 0x82c46e4af18862 0x3352541ca8310ce)))))) (q (q (q (q (q (w 0x1ca44a44bf38dd2 0x313e2148c3d9282 0x1d2a62acdbf17dd 0x1c6c4ad4c8f8d2e) (w 0x255266ac949193b 0x325c3574ce18a06 0x347e68f8786992f 0x1852691c0a303b9)) (q (w 0x4140b94d37972e 0x366e05181da9abf 0x2e52584c0a31611 0x24c46ea874909c2) (w 0x80c5594b958956 0x16a41e38d5e9567 0x11ac23885b49b7f 0x313e2158c4e9b87))) (q (q (w 0x2452541ca831b15 0x1b1c3da4915802e 0x32461298c908f6b 0x157a310c62b0c41) (w 0x10fc6a9455f8b2e 0xfe631783f89aa7 0x24923edcb250fb5 0x7346c8492588ea)) (q (w 0x30665978c189b17 0x36fa6c8c24b1b61 0x8c412e4db184aa 0x13fe27f839684bb) (w 0x2b6056800d015d 0x2b9a057c5ed0abd 0x824695455f88d6 0x1a8e16d86a295cf)))) (q (q (q (w 0x34ae4eb81eb1191 0x1b526cbc9691b2d 0x32ca37acc6f0dea 0x186c6294cb3805e) (w 0x346444c539486 0x36fe28288849913 0x2ff26e7c4d70989 0x18ac2398ded8c5e)) (q (w 0x18b431786ba9be7 0x37e640e84f29beb 0x37f63208d110ce1 0x38064fb864b1415) (w 0x1a143418073057d 0x1cc16b82be9c07 0x1d1a702cb0319e2 0x33f432a4e0788aa))) (q (q (w 0x118623f84608cab 0x1a921bac3750e1d 0x1d2223fc68509b6 0x5c40a4cfd884a) (w 0x20564f58011002a 0x1c026d2cda50c8d 0x13a40444a4b9496 0x1a7437888ae9c13)) (q (w 0x382e2f48b968de3 0x8fa706c64b1b01 0x18ac0088015002e 0x384600b82389c1f) (w 0x1f12709c5071101 0xaec4a347c58f22 0x385e32586fc9c2b 0x38660bc81770eb5))))) (q (q (q (q (w 0x15d42bc84a51719 0x1bb42ab87109c37 0x387e5998c0e9c3b 0x388625684ab0e25) (w 0x372711c64b0c6d 0x4643a840dd8902 0x383a712c3ab0b0e 0xefc7074e27878a)) (q (w 0xf443884e298772 0x5400b888a9c57 0x222e44e8011113a 0x5c00a8011104d) (w 0x4411d4e2d93be 0x1cfc35d4e2f802e 0x2e5435f4e318e1e 0xcb43338e338e26))) (q (q (w 0x35cc7194e35849e 0x375435e4e338dee 0x38de37684770d36 0x1d2434d8e1d08ed) (w 0x38cc3328e370e8e 0x1c3a719c6f71ae6 0xbca71bc7470d66 0x288c31b4e399446)) (q (w 0x5ee0bd88b89447 0x38ca540c1d91502 0x1c7c7164e379c6e 0x44402823b16c2) (w 0x1bbc7078017002a 0x38d471b86310dc2 0x320a719ce33064e 0x1c8c6cb4c83885a)))) (q (q (q (w 0x245458088050816 0x1bdc6b980171c1e 0x35ce7198419083a 0x195a71ac6e10e1d) (w 0x6440bd48299052 0xcb43338e3082f7 0x18426b9ce331ae6 0x1ca44834e31958a)) (q (w 0x1c9c2148d969c67 0xf14348869d1c5a 0x2a3271bcd730796 0x2c04402871f16c2) (w 0x383c11e823b1c77 0x38f66b983c50796 0xf5454a82bf1c75 0xf141e58e0f0776))) (q (q (w 0x1d1a71dc2eb1ae6 0x38ec4b48e3f8816 0xf1471e80110c62 0x38ee71b8d730796) (w 0x1c7c5468e071b79 0x38fc54a8b01100a 0x38ec00a86310c5a 0xf2c70783bb1c6e)) (q (w 0x1aea1ddcd73078a 0xeec00b862d08aa 0x35cc1e283cb1c6e 0xeec00b86310e8e) (w 0x35cc1e583c51c6e 0x35cc1e583c51906 0x1aec38388ae8777 0xeec20e83271ae6))))))) (q (q (q (q (q (q (w 0x44c44b43bb9c6e 0x98c19d4455824a 0x5c008890a8677 0x7f44314707802a) (w 0x18c0434a8d8402 0x22aa641c1cb038a 0x251a0c3c1870322 0x35ce22a888f022a)) (q (w 0x381e0f681f110f1 0x2012383c9cb0e0d 0x98c5934805802e 0xbc455b84f09c6f) (w 0x1d8e3b18d50956f 0x38ee4ac826313e9 0x38f65fd80a314ad 0x120471fc0a309e9))) (q (q (w 0x390e09283829c83 0x2d961868b651bb5 0x1b1637e86c50c6d 0x2a2431b86db175d) (w 0x28cc55c8b890dfa 0x357615a8d5c975f 0xbba722c0a311b9 0xc342244e47854e)) (q (w 0xe8c0f784469c93 0x393619f83849c97 0x393e09681350475 0x341e383b90281) (w 0x28c5934e518026 0x39563468b029ca7 0x2c8a6c2c1e91b09 0x212272bc30b0122)))) (q (q (q (w 0x18b438647b78f6e 0x283c4c34e598c62 0xa6419a4b839706 0x227c0f788e29cb7) (w 0x397e07685749cbb 0x13ca730c5590b6d 0x84c5524e638902 0x399604881d8954b)) (q (w 0x334a733c09111b1 0xff42004e698fa6 0x1b7c5db884887fb 0x214e70f88528803) (w 0x17662ee85d90fb9 0x24aa5dbc58d182d 0xe7c3ae4c17861a 0x28c46c4e1f8752))) (q (q (w 0x39b60cc8aaa9cd7 0x1ce637e87390d55 0x383a737cd1108ed 0x2ba422543bd877a) (w 0x191c6bd848e9ce3 0x6343a74e739a22 0x39de32c870e9ceb 0x1e2273cc51b0d79)) (q (w 0x17946e84e7b8106 0x2fbc73ec6150c22 0x21d445b8e7f98f6 0x7dc0f981e9134a) (w 0x7bc44b89a903c6 0x2e4c25386b89d03 0x3a1618b8d809d07 0x3a1e36c8c6f0a6d))))) (q (q (q (q (w 0x1852744cc771755 0x4843a74e8b9ba2 0x3a3e32e8dbc9d1b 0x1ab4302868d0aa5) (w 0x1f3c3e88b33155a 0x2d2e36d8b4a8aa7 0x3a464b087291345 0x184a749cc6710e9)) (q (w 0x1d2274ac611172a 0x36da74bc36906d6 0x16943084e998cca 0x1b6c5b44e9b8e76) (w 0x3a7e2ac87489d3b 0x184430985a71ba1 0x3a8e37087489d43 0x18144088a6918cd))) (q (q (w 0x3a9e2898bfc9d4b 0x18dc31d84990cad 0x2cc427284768933 0x62473a46578d7a) (w 0x3a3608d8e8c9ceb 0x35e2754c58d0c01 0x17a45cd4d7984c6 0x11da755c6130c2a)) (q (w 0x186c1f44ead8d36 0x3ac61a986d49d5f 0x1d62759c30105e5 0x303a75ac09d012e) (w 0x3ade50c868d106e 0x1af275cc6e70e91 0x1b9c7374ebb8d22 0x35cc46c4e6f8c36)))) (q (q (q (w 0x195e2ab86569d7b 0x369275fca7905e1 0xb843434da58c36 0x1a7c3eb4ec185ae) (w 0x321234fc6bd0d7e 0x1a7e34f87d78a26 0x321619783290f11 0x3b0e1b8836d0e8d)) (q (w 0x2be471a84b10d1d 0x3a8c2588cca8d1f 0x33da762caf91c6a 0x1a5c7374ec78c36) (w 0x1c042a286de9cdf 0x1c9c4b04ec98dfa 0x146435f4ecb935a 0xe646494ecd8cb6))) (q (q (w 0x3b3e2e58bfa9927 0x1842768c66908ed 0x89c7504ed39736 0x17945d58eaa9d43) (w 0x3b5e1db8d5e9dab 0x26fa76cc09505e1 0x25ea76dc7190e36 0x22c276ec98d0e36)) (q (w 0x1c5c4e14edf874a 0x2fb65f683429dc3 0x3b8e50585d11389 0x181a5aec30b16b9) (w 0x1dec0c94a5794ae 0x29e417a41938ea6 0x2fb2772c1db0ef7 0x112a5f6c23501be)))))) (q (q (q (q (q (w 0x3b9e1d083138626 0x30060928c011875 0x101a774c57b1771 0x16ec5e744078f8a) (w 0x3b8638d8ee08f8b 0x2332775c48116ad 0x2faa776c6cf0da2 0x11ee23d857f09fa)) (q (w 0x15fe4a8865912a9 0x21fa777c4b50099 0x2822778c5050a06 0x3bce77089c70e42) (w 0x3bd61d1811916d9 0x1c3c2ab84b10b69 0x21423b4ef78e22 0x3bee05188d09df3))) (q (q (w 0x134e5a884d3111d 0x2d465a88b871125 0x15846b981191111 0x3bf615a8d8e970f) (w 0x38ba77fc1151b35 0xf1c3884e2f802a 0x1b8441d4f018dde 0x304c2e98bd09e07)) (q (w 0x1c8439289fa97a3 0x104c20787069e0b 0x25c74689029e0f 0xca419789149e13) (w 0x3c3639289ce9e17 0x2202402c9e71009 0x2545a74f0f812a 0x13dc75d4f118616)))) (q (q (q (w 0x220c1d2886c9e27 0x1124223830b1e2b 0x31e663c87869e2f 0x2fe278cc6690d7d) (w 0x140c4c34f1b861a 0x3c6c5dd8bfa9e3b 0x2fec5dd8c0e9e3f 0x325e2818c969777)) (q (w 0x3c86461817d1381 0x3c8e5fd8aaf14e9 0xd7c1638287080d 0x3c9e16384069e4b) (w 0x176e2ef85db0fb9 0x3ca64c887251331 0x111c3ee83fb0eb9 0x3cb65348d509e57))) (q (q (w 0x398a797ce390c71 0x1d026ffc2631bfe 0x1c744e34f3181c2 0x18a431286fa9e67) (w 0x3cde14886ba9e6b 0x3ce64d181251291 0x3cee3a7828d0ea9 0x3c9a3e2c5c10f89)) (q (w 0x180a793c39b0742 0x270a3c5c78b0f8a 0x1c7e78289bf0e3e 0x3223e2c19b1cd9) (w 0x20c0e34e6d89ee 0x34007819c9e0b 0x3cfe02e81929e7b 0x25027a0c36b1229))))) (q (q (q (q (w 0x108c7824f438322 0x3d1e08281689e8b 0x3d2608284210389 0x1212799c7291e65) (w 0x1a447534f4b892a 0x2bc23b4ea79d76 0x1a642118dc4815f 0x3d3e3e48cea9e9b)) (q (w 0x3d460cd81991215 0xe127a9c03502e1 0x43455047bb8f76 0x80c10588649eab) (w 0x3aa627e8ea89eaf 0xf1c7acc6e50e21 0x2c1c56d80dc9eb7 0x175e13185d681bb))) (q (q (w 0x3b6c4e3872513fd 0xe942c087009db7 0x155c2ae816a9ebb 0x27e439289c09ebf) (w 0x281438d89c09ec3 0x1e4e3c98d309ec7 0x1e227b2c9310385 0x3b7c463440d881a)) (q (w 0x23d41d288149dbf 0x1b6c5b48b1a902b 0x19843874f6797c6 0x10846cb4f69879e) (w 0x5c4074f6b8846 0x2b0a7b6c0150022 0x3dbe4dc89051322 0x244c4f0899b1585)))) (q (q (q (w 0x34663248d189587 0x5c27b8c2e1018d 0x2a8c45a4f73852a 0x3dde20989149eeb) (w 0x159a7bcc6e50e1d 0x31d2230c56508c2 0x7ac45a4c758c9e 0x3df616b8e2e9ef7)) (q (w 0x5f46454f7f853a 0x7ac5404c8b897a 0x258c46d88b90146 0x25bc70b89729f03) (w 0x10647074f8392d6 0x2aec6a84f85883a 0x7d44324abb8ba6 0x1c944e24f8783d6))) (q (q (w 0x1c944de49fd93fa 0x24547434f8993e2 0x3e3638e896c9f17 0x3e3e393871912e9) (w 0x23b2695cd2b11d9 0x219a7c8c8e50e32 0x234a6aacf871aaa 0x35c44b74f878146)) (q (w 0x2af67998abc9ae3 0x24827c9c5031575 0x28227cacd970e3a 0x25c2504c7230e3a) (w 0x282650489750e2e 0x26f27cbc71b10ed 0x3e5c4424f998e36 0x3e6e0f388ba9f2f)))))))))) (q (q (q (q (w 0x1d225e8c1eb17a1 0x8244c34ef79dee 0x1ca44b84f9d9146 0x7c444949718e42) (w 0x1c8c4e14f9f83ee 0x22227d0c97112c6 0x22427d1c1f70412 0x22927d2c8990e52)) (q (w 0x25027d3c8990e42 0x160c3c54fa98e52 0x383c7c5478b822a 0x444834f8b802e) (w 0x221a7d5c017002a 0x22aa7d6c1f103d6 0x3eb67d6888903fa 0x27ca7b6c9e31ed9))) (q (q (w 0x28c7c94faf8902 0x3eae4dd8faa9f27 0x21927d8c59112e5 0x2a365468887040e) (w 0x22427d9c7211311 0x28c6a84fb19f62 0x22227dbc8c91f6b 0x218a7dcc1f5040e)) (q (w 0x3ee67dc886703e2 0xbca7ddc09510ed 0x270443b8fbb061e 0x228c0fe88c29f77) (w 0x87c192845a9f7b 0x3e367c78f8c9f7f 0x3f0620d84171f55 0x16d27e1c9151601)))) (q (q (w 0x38d457c8d3b0cd6 0x3f163488e029a77 0x27fa58cc0a31631 0x72a4ffcf8f1f1a) (w 0x106c03f82e908b2 0x3e3e20d8fbe9f1b 0x7227dfc6670549 0x3e34037841b00fe)) (w 0x16e623885b89f1b 0x2202297c41b0a5d 0xfc40e24fc78a0a 0x295e2818a569f93))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,657604719695413264),(34,65289410570967669760229511),(37,954875282531164297),(39,70427603630808318149271692),(53,129207784038539),(86,95668115996815),(87,626471110534627691516369543321),(110,68623707732133950399835851584589807650),(114,8117414157133615882380),(116,1058472916629209118),(122,9187528014429429596364),(124,703177750965524787600633831443),(135,1425454),(136,9298240006267967611082),(139,1040450275608092807),(183,9187577560622870315189),(189,85765866643483),(192,1121528814205796553),(195,711654509138894875),(201,1825580289944514897476308764278790),(207,102265185861787),(208,7822338331537795268742),(234,240188175866838093827227697166),(267,55497419007053436558229601451265015874),(284,91819019944070),(285,94018043199622),(286,98416089710726),(287,124804368777350),(289,14905419600110310195234),(290,92918531571846),(291,95117554827398),(292,99515601338502),(299,194621209395299),(302,2089335797133173826439968242941962),(306,9335151502765642449052),(308,8560329705972183711912),(309,10847144907794660253702),(311,75264192600716640590979254),(317,819750800968704134),(318,1035929631336022183),(319,1035925232752582790),(320,1035927981531652230),(342,10994736881380184383498),(344,972895730301067431),(347,9150422813659485626426),(349,9150404799260976144438),(351,837765199746654346),(352,1053937981860438154),(358,212523165492200682788326650029407069528578917757329434),(388,13577348635934796931113),(393,11806208971938969419793),(412,1080969475564880016),(413,31435871654542306642878486),(417,11289920815357093109778),(425,837769598330101906),(426,1103514961828012178),(432,1013428126947156118),(433,1139544862318362829),(441,121508719665298),(442,1121523863249158325),(454,75264598474127207284015278),(477,139104932995265),(478,8375655076012594921625),(500,9335174031210683580598),(508,8892398125847945208020),(510,123617277192009961460531234),(512,20605407258874308076646580062158987298),(515,2515266397298923014271456770277404),(518,64684505060910222651138134),(554,963853886832238615),(555,75264635255000071962632344),(560,465523393786755840861655188370248951742470),(564,14942313105852063088706),(573,436896997509955606),(575,9298240006267967209642),(578,12027736550504451858438),(581,1117015867252736089),(588,891425031574052344718489354278),(596,1049465171511795922),(608,12175328519691929477130),(614,1616854395612930118),(617,1116992773347090489),(618,4103505916690493054526937070523963172245274690),(621,129207784546474),(639,571983915489858026226276548746),(655,1008921229120831632),(657,131956429430928),(658,1013431425616298014),(660,1855518784363036704),(663,8412584596254762442891),(668,73148498561854702704287944),(675,13024374211766022438926),(681,794833976715789493584905240608),(687,9335142504913780211913),(703,9187527987483609186358),(724,1121521666105114777),(732,9150593986187239162008),(747,13208337187767973240879),(748,123315045737123898500644930),(749,123314123386407213708361757),(752,9335151511563211866284),(762,138553499295900),(763,12987016787981636993041),(766,76473524271223836979593404),(780,136355885244595),(782,15705358563),(783,16242229475),(784,1090000867430719627),(785,136355885326525),(799,1085494518957547689),(806,118211593429015),(808,118211527385238),(809,13282160193960348811304),(810,2434149150677748454006948261855266),(811,8892357585753643548848),(822,1080992019110232232),(823,9150634525731381903510),(824,1117024664621220008),(839,76473745663680668939780273),(847,75264524628591469214933137),(849,1080994218401956011),(850,1135039063399170220),(866,931039112868091513011654033446),(878,13872496542212319518776),(879,13724936101522781667380),(888,76473708765689468830515373),(889,9298172441827256565916),(890,9298276039463032750258),(899,1008905284121591904),(901,131957033476281),(911,1982698),(917,15053101673180065120314),(924,7627097172625338603273428251639856),(925,8892357587952868163744),(928,4316799350066922192914),(935,14351864145614343323654),(936,36573843362457421347078166),(937,14647012050793696149510),(938,14315123789751604543522),(939,2312442300355490579888528234397714),(940,14942159955973048975366),(941,15089733908562725388294),(942,15089887040847405711394),(943,1508763056686546982),(944,3023169),(945,225319595993939682890541670414),(946,3547439),(948,3318029),(949,3481873),(950,3514641),(951,3547409),(952,3318037),(954,3449113),(955,3514649),(956,3547417),(957,1292558934397468686),(958,3416349),(959,3547421),(960,3023135),(964,963869287847886934),(965,3579078225696647274521),(966,14499591230488700059682),(967,14647165183078376472610),(968,14794739135668052885538),(969,107295856132375647535620130),(970,3187015),(971,1589827299216908310),(973,1085496718383489169),(974,3186987),(975,3219755),(978,1445681871819456550),(980,3481903),(982,34155991687194967395319822),(984,3186995),(986,1819518576525467666),(987,3055923),(988,3383607),(989,16624574905800796888285198),(992,3547447),(994,7896048723000072126550),(995,711649014735487006),(1001,3547457),(1002,3252579),(1003,1085492868750647441),(1004,14647165200672710262850),(1005,9298276039463033012434),(1006,15052993570294320398402),(1007,3252585),(1010,3187019),(1013,164713781428663573040849659881202540625954),(1015,3481935),(1016,3514703),(1018,100957481266341228285886534),(1019,8486515702034347999432),(1020,3449175),(1022,3514711),(1024,3416411),(1026,1089970077414260850),(1030,1612416766616289350),(1031,1080944184179867760),(1033,702641815480746012),(1034,74960116241692341310070841),(1037,2941281),(1038,2941263),(1039,1400676115538296870),(1042,2271889873848535090615370251567138),(1043,1053922586415644778),(1044,2434166482744992868098160277864488),(1048,136129065361747252246513225269901724344326),(1049,29319845686869884500394006),(1050,436897544447148049),(1053,1099011914909532372),(1054,623993417178057513059625566343),(1061,1094498417932353582),(1063,118207567044679),(1064,1139540462862295211),(1065,1697919189174255713),(1068,122408203798455938494070850),(1069,1013428677374484683),(1070,7464483870335431241857682461565031),(1071,131955691233424),(1072,11437373169657520209951),(1076,1914087023150120998),(1077,1121521666105204940),(1093,810742502202212376),(1094,40546382714877364928629657437309501462),(1110,571996610281023758743960379530),(1111,1139544862318100653),(1126,9187577560622870315190),(1127,626464157735231702525732356240),(1135,8892357587951592669337),(1143,1121523315976626377),(1144,1121528814205984976),(1146,819754099772031030),(1148,837749804301860922),(1150,864771402066083904),(1153,14315123807345938333762),(1155,80273610948698),(1157,1008886590141939808),(1158,1445722008624758840),(1160,1044962122311344342),(1162,1026919683100868776),(1164,8670987639222433071242),(1166,11806208973589243494429),(1168,1135006073687965820),(1170,9335174029561080512725),(1171,53199119357155448965939336),(1175,1139544861915447469),(1176,125359158403281),(1177,886438821569410275905742102615),(1178,626472924476854022259514900667),(1179,626472924476876542457211945160),(1182,69521647338553068435898568),(1183,8892357587952868188320),(1208,16241868891),(1278,16644915320),(1279,16913350842),(1284,16913416378),(1286,13429788191944845393964),(1287,864786795631353905),(1288,1094504467595583709),(1289,1026940026280878284),(1290,72846451646456524242059469),(1291,11142049619144025038865),(1292,3383655),(1293,3383583),(1294,2629919),(1295,1445673074652561430),(1296,529886092631004818937351421966),(1297,1364647868610920486),(1298,9150621011627119288416),(1299,69518842983037269615321177),(1300,1441255788969918496),(1301,10551947470165694996502),(1302,1950094376537817120),(1303,2941215),(1304,1292568830941724704),(1305,3449209),(1306,3088705),(1307,1445722008624889912),(1308,36574286156377732283760672),(1309,3088753),(1310,11806425149669892161553),(1311,8264979067335235330075),(1312,9150593986187708997784),(1313,1094503917638443206),(1314,1026940026482163865),(1315,3383599),(1316,1697874653785276430),(1317,36573843403009611417452576),(1318,299615645461932312132019552281),(1319,36574286124865180886564896),(1320,12986944725439260139551),(1321,13872496542763753201752),(1322,1292586425275514912),(1323,34155733468797935313666062),(1324,614091710584585833374241325254),(1325,1896081971361808440),(1326,123709354016928),(1327,36573843430029008950460454),(1328,9187573052624927908041),(1329,3481959),(1330,8892344068353730928655),(1331,36574286156377732552261664),(1332,3547423),(1333,36574286156395326617550880),(1334,2515288693821595256373964144181282),(1335,11142297321521979711530),(1336,9039999100585275711690),(1337,3023151),(1338,11806425149669892284448),(1339,1080949679992873053),(1340,2482463),(1341,1094498968695120058),(1342,8412683683694915035271),(1343,1523819),(1344,10552240204141474078734),(1345,1008911880251637793),(1346,1020099166546597742856454406176),(1347,1094477525801844870),(1348,11437526296992653131814),(1349,10551785325185745502233),(1350,702645114417979425),(1351,126457864577158),(1352,1364608281359892494),(1353,10551974489564368805902),(1354,837771247731761298),(1355,139104596893867),(1356,1891538234929102862),(1357,1139543212648366288),(1358,1121523864993988761),(1359,1139547611231568050),(1360,19647258394216945615552526),(1361,851266649557827642),(1362,1013424278857834649),(1363,1121530463808848073),(1364,1139547611231781084),(1365,963850593868234838),(1366,3514721),(1367,2892097),(1368,1445708812874547232),(1369,29319845686888028388589597),(1370,1085491219751575712),(1371,2951812344557387202574),(1372,3449143),(1373,29319808793381737081315342),(1374,2064570),(1375,707150362641645626),(1376,1134987379708313724),(1377,594245071879327059109264850984),(1378,1139536065151606984),(1379,1589806406616612896),(1380,1445681871819423758),(1381,1139536612692541596),(1382,1400655221998616608),(1383,19647073926779507122053142),(1384,2810167),(1385,1292563883072208918),(1386,16980418780),(1387,2810143),(1388,26599578080260235488083990),(1389,3383639),(1390,3088727),(1391,2547999),(1392,626472622208433566263493066932),(1393,9335137998014946812064),(1394,1292563332980850710),(1395,4464548965583463874585),(1396,9150548936445525671993),(1397,9150593984536427307062),(1398,626472622208501129055070486728),(1399,3514655),(1400,12281397278),(1401,9150593972441799458873),(1402,1932159145617358880),(1403,16980418748),(1404,1139547611231617208),(1405,16309330098),(1406,1589797059895279630),(1407,1062978718233223343),(1408,1139547611231699122),(1409,1094504467595583658),(1410,19647258394225192422604814),(1411,3383631),(1412,34155733468821026131673119),(1413,68010231755555856700014646),(1414,1139543210634641553),(1415,1139547611231748312),(1416,2744607),(1417,2951794321361710825489),(1418,2941271),(1419,1139539913106481325),(1420,31133086873872682381991961),(1421,1917114),(1422,1139547609687875765),(1423,1860043276859138130),(1424,13208413754460270542886),(1425,19647110820264355939139598),(1426,16309330130),(1427,14508844000472858901004302),(1428,8892375605098747134086),(1429,132505111175335),(1430,74962293209726508034556072),(1431,16711983288),(1432,132505715417264),(1433,3481969),(1434,1040450275608019079),(1435,129206173802669),(1436,14462706746241732370438),(1437,11806208971939372072977),(1438,86871082655759),(1439,1116998273120780461),(1440,7084382987553988771984),(1441,1035927975893524519),(1442,65289669010057027776749704),(1443,2028448957264014187361744988487686),(1444,2028404384168011861222355525255174),(1445,1693488165703065656),(1446,13872496542762679066649),(1447,19647258394225192691040270),(1448,1116998270905163831),(1449,1121529912375042229),(1450,13872496542762075086873),(1451,13208332681418425950255),(1452,139104060145781),(1453,1661854653933207566),(1454,96718529974000387191210001),(1455,13872496541113814548536),(1456,1139543212648317098),(1457,29319845686892974311727121),(1458,299615645646426766220542205984),(1459,7626978369070845925781767211909152),(1460,1139544862318485724),(1461,7084261359569871495198),(1462,19647258430258388293386262),(1463,1139540462862180509),(1464,139104060407989),(1465,139100838338669),(1466,139102986403949),(1467,1085497268072218825),(1468,11437445227251558137903),(1469,139104597278893),(1470,1693488158186602552),(1471,1139544860908855483),(1472,1080959577744744497),(1473,8855301942176215605295),(1474,1008927826257715356),(1475,6715326495140123959319),(1476,3449191),(1477,118211594215559),(1478,1026942225639637192),(1479,118211594494102),(1480,1049462423001170121),(1481,74962293209726508034818248),(1482,1139536064614637756),(1483,1026944424662982860),(1484,7084401006900703273116),(1485,1121521666642092236),(1486,1697914241036337190),(1487,1026942225236975816),(1488,13872496542762007986201),(1489,136903694032953),(1490,7084382990303103352984),(1491,75264635363109006095352008),(1492,58337054090517623562469515),(1493,1085492869623087313),(1494,1049464071731683532),(1495,8539496118570289373311757392994342),(1496,123709555318944),(1497,123709823721632),(1498,139104060383445),(1499,1585333595798052896),(1500,29319845722916825407553568),(1501,4169450606599229636640),(1502,133605831188693),(1503,972895730502123655),(1504,12986944727638752886809),(1505,1121530462063894697),(1506,136905573990569),(1507,34156139369260889183813712),(1508,10551929453568162258958),(1509,16107044923),(1510,8154384215269987958920),(1511,26599578134303431016529942),(1512,29319808829440772280672285),(1513,9335174030106943537182),(1514,1013430876196315281),(1515,1085489020191482032),(1516,1099011915513651410),(1517,16926990841650492131688462),(1518,1121530463808970968),(1519,11806479192865420607517),(1520,1950094376806252576),(1521,36574286084320138514333728),(1522,1080987620124303517),(1523,8412683688093364199559),(1524,1121528813870252208),(1525,29319698144468883111936022),(1526,282270278373146871828672757766),(1527,1026944424662892697),(1528,29319698112917294823981070),(1529,1139544311152943261),(1530,10551803340134145040406),(1531,5756068777307792465944),(1532,1657386792527863856),(1533,1585329197751697440),(1534,129758144512204),(1535,3579064711052293357600),(1536,26296202859679909463449626),(1537,16926990841650492131721238),(1538,1013428677374058641),(1539,1035946675981140168),(1540,2515308503280075497729613917339700),(1541,26599578134303431016497166),(1542,29319698112917294823981078),(1543,1657386792527921249),(1544,26599578080272879938953242),(1545,86441553801710807428620317),(1546,1085494518957400233),(1547,7895990152011029422129),(1548,9187577558973266985127),(1549,819750800968704143),(1550,9335137998014275797193),(1551,626472622171585122908373622984),(1552,7084346957107501006992),(1553,55616491349509745386070151),(1554,1026942225639629000),(1555,626471413208890032881827225804),(1556,1504264404458881038),(1557,1094493471136465043),(1558,13208413754460270772294),(1559,16616688715106468934918845048620662790),(1560,1950088878576943126),(1561,1139544312227045589),(1562,76473450479742294387597524),(1563,65289927304997658451706002),(1564,1139543212648243401),(1565,10551929453568162258970),(1566,12483739702),(1567,9187514500331140169928),(1568,616567892894588977933727752392),(1569,1121520017039089872),(1570,1121523315976634537),(1571,130307229155533),(1572,62870046267194771252543623),(1573,10588867998056041406493),(1574,9187577560622870356153),(1575,1581110),(1576,1121529913046130869),(1577,8966176093294126874824),(1578,564568667998220420936436490388),(1579,9335137998015148269772),(1580,1139544862318485692),(1581,614085967264501865862003212471),(1582,1589806406348177440),(1583,132506990280809),(1584,9335151509363786260680),(1585,34155991790804699544371238),(1586,851278747542053002),(1587,1288047087694594065),(1588,1094503917571096746),(1589,96718234826095207838384153),(1590,1121530462130938039),(1591,133605831123122),(1592,2951812335760220307470),(1593,9335151511563212128460),(1594,7627107075843421435915021834682441),(1595,9187573055923462873301),(1596,1292595222710714416),(1597,123708816728209),(1598,1445722007819452472),(1599,299615645461891771489036132384),(1600,596758433233301074223644999712),(1601,544755279439118145865691332752),(1602,8892294512816187121750),(1603,1657386792527462417),(1604,102265051635847),(1605,34156102417190208386867217),(1606,1139540462862344379),(1607,1139539913106628796),(1608,9335169526511208620205),(1609,1589872377649922080),(1610,1117015867454570701),(1611,4169432588352093552672),(1612,851282596369686674),(1613,1292568831210225696),(1614,138550679658550),(1615,1139544860908806301),(1616,1121529911972421813),(1617,76171292834334579537576138),(1618,118761685827607),(1619,511805285337479959051515661745160391819330),(1620,8357145114802306061043868258205728),(1621,849303339624973870246088081440),(1622,34155991687204313848217632),(1623,1139543212648267957),(1624,1661881594719895584),(1625,118211594018951),(1626,76473708765677925569274061),(1627,1062978719844114637),(1628,1950155949793017888),(1629,29319845722916825340444701),(1630,9335156015711722741959),(1631,4169450606599229603872),(1632,8929192521607073153170),(1633,1121523315305160857),(1634,100957333674372041076719688),(1635,1067478470241165512),(1636,972895731106177177),(1637,1139536064882999453),(1638,281390219126316311108330459184358956596295704282497058),(1639,9335169527061367455961),(1640,8412683683694915084441),(1641,11806353092076122865689),(1642,16912924726),(1643,1089998117913944265),(1644,1085494518957662409),(1645,118761685925911),(1646,9335174022963675136160),(1647,1040450275608436886),(1648,1080963972637270070),(1649,8966203116541158547657),(1650,132506990485703),(1651,132506990485680),(1652,16926990841650492131713038),(1653,1441249191900151840),(1654,1085495067505336465),(1655,623996742166823858302160109778),(1656,1094504467595583690),(1657,1139544311555875029),(1658,1139544311555596466),(1659,1139544311555612853),(1660,827043987806001474250431717394),(1661,62871706699349633019265160),(1662,626471412470831097305934168220),(1663,8892357587952868196564),(1664,1040450275608510665),(1665,29319845722916825407619104),(1666,623996742166823858300951838766),(1667,1139544311555645621),(1668,851282595832750218),(1669,183632065593358),(1670,1139544312226742453),(1671,72846340947973834312122568),(1672,127008761258150),(1673,1135043461982617789),(1674,76473524293741835720483018),(1675,76473745654662473696542925),(1676,1612416774937829414),(1677,544759208448090440205664985228),(1678,864777994169081871),(1679,1292595222442418224),(1680,7626800096939443895885715120914528),(1681,1288055334031802390),(1682,2150183023526277184971203076702218),(1683,128655075008566),(1684,102266796220470),(1685,9298167906338033598497),(1686,1445681871819456526),(1687,123615100291544634567647238),(1688,117269494144196338226946082),(1689,122407096840658888262115334),(1690,1026944424931295389),(1691,8412728725739174199456),(1692,122105197422654854925770786),(1693,5132066197314019215469570044534936),(1694,1094503917571219669),(1695,119311374639250),(1696,1044962122311000233),(1697,1085496716772876464),(1698,1058470170870497418),(1699,76472675500278829288685715),(1700,139102986313901),(1701,460561452497207478587918385178),(1702,1121529913046163637),(1703,1085497266528559277),(1704,10551947455322220896270),(1705,67707852753721205614714937),(1706,711654512695975969),(1707,1896072624640639014),(1708,972895730300936330),(1709,571996609764109550677930729494),(1710,1139539913509134509),(1711,65288783476248604570755208),(1712,8966135548799832473746),(1713,1035946125889290374),(1714,1896081971361939512),(1715,16616688737389691836617105506075492358),(1716,8523413684433464967302),(1717,684600475714592801),(1718,69823804979450584575099014),(1719,8523422700980582056135),(1720,8855274904080005603375),(1721,963870386016215063),(1722,128107534688406),(1723,1445686270402904102),(1724,11142297321521979711505),(1725,127008760782983),(1726,8486511180284925698087),(1727,1121528813870399654),(1728,1657386792259026961),(1729,1008885488952279121),(1730,279794095989311702333623812110),(1731,12617969311018801094687),(1732,62871706577752443885592712),(1733,554660008826812758685718421535),(1734,160949132097932079029763121166),(1735,1085496717980573866),(1736,9150670557278186635437),(1737,26296202859679909463449614),(1738,16912728094),(1739,837768498281513018),(1740,1035914781552861214),(1741,1288055334098952214),(1742,864790096045736000),(1743,9298276039463032791218),(1744,36574286124867380446691360),(1745,1116998273120755879),(1746,8966176092743229816966),(1747,1094503917571063974),(1748,1035945574924869696),(1749,1094503917638443174),(1750,1860043827621675046),(1751,121510397894802),(1752,75263159357832243644145800),(1753,1585329197751664672),(1754,1116976276981891161),(1755,8892375604000980631728),(1756,8264979100320718872634),(1757,227054520451086),(1758,1139543212648366256),(1759,1134986279256858705),(1760,8966153565944704819334),(1761,1008925627905581208),(1762,1139547611231781052),(1763,435806883542358030672054009992),(1764,247615514129579596624601300998),(1765,6457072074813548388382),(1766,138553297805468),(1767,14027415690),(1768,1026944424327389329),(1769,130307766091985),(1770,9335115476167445512380),(1771,1094498969366208720),(1772,13577348635934797389872),(1773,111225640025577860217970735),(1774,8892141388778314014750),(1775,134705611301043),(1776,16241639454),(1777,8966144564796388343986),(1778,1139543210836074669),(1779,12483543070),(1780,1139547610761617589),(1781,15704768542),(1782,129207986045132),(1783,8892393620597372297385),(1784,1094503917571219657),(1785,1925349),(1786,16175112368),(1787,5030631863957386563715866889134251),(1788,197367706468366),(1789,963886882651439303),(1790,9150666051479267508390),(1791,31133049948863736691679246),(1792,9298276032309361516649),(1793,8707921672960638042284),(1794,73450951463264431780536494),(1795,1008885483583037465),(1796,1067447680156934282),(1797,8412728729038313152669),(1798,13577348635934461394961),(1799,124806650757288),(1800,68915413320611904489603206),(1801,1089950282312196177),(1802,9150548930945954291766),(1803,13872496542763753201720),(1804,123615100178952994481725446),(1805,8412710711340798935190),(1806,1139547609755197624),(1807,123617129618052973334986786),(1808,136903225057464),(1809,13208413754460270772262),(1810,4464580488031405129753),(1811,9187500971938058436776),(1812,1121521114201645228),(1813,616567892008974100318041473176),(1814,1053941280395296874),(1815,1026919682631098536),(1816,9335079445721628868768),(1817,80273610948667),(1818,1139547611231748280),(1819,255032272593907155633241767950),(1820,1616818657659502606),(1821,9150620988537844391975),(1822,34155733486820580227538966),(1823,1504242962169978911),(1824,12322888959833321889823),(1825,11437373169657520111647),(1826,1008893184392421391),(1827,1360181098931675174),(1828,11806425149670160719904),(1829,11806208974138932191257),(1830,11437247068317056942099),(1831,968367938397724810),(1832,9187311814154826997899),(1833,1771099121151472033814),(1834,1094503917570834541),(1835,19647110815760756311769105),(1836,16711983320),(1837,8855301948225745174700),(1838,8486213926217247629345),(1839,972895731106341011),(1840,9150688561780017922200),(1841,1504258906229702670),(1842,10551749296938616569873),(1843,7895918079570966880271),(1844,15975317252734481530905),(1845,963857187447627791),(1846,5903611203607747166289),(1847,626471715551038917278556782758),(1848,6490985156112635803088851235635232),(1849,1040455773099180175),(1850,117570471193471488694116358),(1851,1121530463808970936),(1852,1085497267669303441),(1853,64684172933940255078326358),(1854,8412728726285708402833),(1855,8412728695499181465745),(1856,963817603619627039),(1857,74962293209726508034818247),(1858,1657386792259166225),(1859,1094498968627724434),(1860,75264598474125008059506897),(1861,8412728726289198088337),(1862,117570471175457090184601610),(1863,9335137998015349260457),(1864,14362820694),(1865,86446091957475161168666650),(1866,9335079445721897205920),(1867,139102986346675),(1868,75264524628598618456662192),(1869,9187564041576979857568),(1870,1139543212648267893),(1871,1139531666568159420),(1872,1026944424863801489),(1873,1139547611231649980),(1874,29319845686869884500394001),(1875,9335137998015013716113),(1876,1585333595798208585),(1877,9187505493131415257245),(1878,9335137999114659856584),(1879,9335174031210683621558),(1880,73753441132027985081565330),(1881,1360184397399375886),(1882,122406174417886809864421391),(1883,1616922565938053217),(1884,1139544311153205436),(1885,1139543212648169648),(1886,7896026205551489368087),(1887,1292559484488859662),(1888,129206173704365),(1889,139104060121269),(1890,76473745663674069051441309),(1891,9335147005214604058805),(1892,931043344219167655751412285492),(1893,128657223270486),(1894,1085494517279621265),(1895,1585388572453380128),(1896,8892380107599735521449),(1897,9187505493132220924064),(1898,75264524628598619060306077),(1899,65288746582760457151651976),(1900,1360113478899417105),(1901,2064618),(1902,16913006656),(1903,9150404801458388541468),(1904,1982589),(1905,1135043453593067613),(1906,14206428078128464511811598),(1907,11806208971389213605905),(1908,65587804796810836253736992),(1909,13208332681419566800943),(1910,9187573052623585460403),(1911,1049431081818857606),(1912,131951059804241),(1913,2064626),(1914,26296534923593984359268377),(1915,626472924513693461712236642456),(1916,8412670170694258139277),(1917,819741997224288271),(1918,1085496717980688557),(1919,10551929449170115747865),(1920,1139547609419391129),(1921,9335174031210079502548),(1922,66497856833787026402918545),(1923,9335061411529963667552),(1924,136126905203972540194504757103782497804303),(1925,8892357563211104788625),(1926,128657893621851),(1927,1089950282311655439),(1928,2398346971401226027025),(1929,1139543212647907409),(1930,9150404794861318774800),(1931,792356585258722879859044245536),(1932,1085481872895901865),(1933,13577312604388260847663),(1934,1080969470195408960),(1935,34156139337732941200875552),(1936,1080949679992332315),(1937,34155733486830477442932768),(1938,2515266397298923036788905084207132),(1939,20605062336577204562979010959798190108),(1940,1916995),(1941,29231147898225489307122973059942490050185186770973),(1942,15975290212992829071374),(1943,31435871654537908059422734),(1944,4316911943906366947368),(1945,2064443),(1946,206716307021912),(1947,1085497268139008167),(1948,963870381855465495),(1949,16616688727486171559200521059907477510),(1950,86871888846983),(1951,1825580289944846965891783660290054),(1952,1103507265045233832),(1953,6863008500583537827867),(1954,76472675437228434505547921),(1955,55617266144289887205113992),(1956,76472675473257231524511897),(1957,12027736550505055838214),(1958,9335174031210683146397),(1959,1855580357618237472),(1960,8264983604474263158880),(1961,65288783413198209518993543),(1962,45639348037424201655902222),(1963,702640713217089569),(1964,1121529912375050421),(1965,1121529912375025817),(1966,113643491624268673533354039),(1967,8154420235271450837128),(1968,16108044400),(1969,16913399920),(1970,564566249851307184059699069068),(1971,42041723972162281333842889124239310880),(1972,1121530463137374361),(1973,9334903783892463099962),(1974,1080962878159519856),(1975,27203930336646697224339496),(1976,71635238106271946609098888),(1977,65288783422209257534333078),(1978,7084400972808057208860),(1979,76472970657206052846985384),(1980,1121529913448792245),(1981,7084252339176946802719),(1982,1026919682966642856),(1983,1049464069583937707),(1984,86445059002895915486494767),(1985,931005871798895159290219675704),(1986,1139535513248047272),(1987,837756396002205711),(1988,15705358438),(1989,8966144558197707735208),(1990,584374196584054767858239045771),(1991,869295894763380881),(1992,138554169868318),(1993,34155733482316980600168477),(1994,1135009372759752872),(1995,16912613392),(1996,15436062822),(1997,8264843959342521901073),(1998,8855301930079440609313),(1999,864774697848676383),(2000,1982650),(2001,711652310518341665),(2002,12483493912),(2003,16241590296),(2004,102266795941942),(2005,98967590600794),(2006,711654513232846881),(2007,1080990361923018823),(2008,9150422813660022513722),(2009,133053792608320),(2010,10551947463568625229853),(2011,708177870553815886262413033503),(2012,711652313672720417),(2013,11142914363602015477798),(2014,8855139800492855271457),(2015,75264524430413293931511944),(2016,869298643206905946),(2017,626472924476817994559859818664),(2018,76473450479738993033724076),(2019,1089950282312065105),(2020,8117288054694580748349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569788,get4 s2569788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f2e204821f08b5 0x36ee40385051b75 0x37527e6c2bd0d15 0x447084fcf8ca2) (w 0x10744974e11802a 0x27147c988c6925f 0x1b8460c4f939406 0x36e66dc89629833)) (q (w 0xcda7e8c50311cd 0x14bc22d4fd385c2 0x5f44b14fd58436 0x143418786ae9faf) (w 0x20dc3574fd98c96 0x3f7605182f09fb7 0x28ae5fa8a2b1171 0x26d2548ca9105e1))) (q (q (w 0x86c22d4fdf8e2e 0x160c4d74fe18812 0x2544414fe39146 0x38261738e089fcb) (w 0x2e1a5c1c2eb1705 0x10547b54b8786f6 0x28562398a149ed7 0x309a596cdf51659)) (q (w 0x189432a4c278bc6 0x1bc612886f08cab 0x39ba74cc46d1d31 0x86473f4e6f8c62) (w 0x395e0f98e569cff 0x1a7a645c1e71915 0x3cd4653469f84a6 0x237e23788de994f)))) (q (q (q (w 0x195a613c6e7184d 0xca434f46579bea 0x2aee0f58aba8d3f 0x33027f3c50509e1) (w 0x38ba660ccb30066 0x11e425b4fe985b6 0x27147ec89c09fd7 0x1b027ecc9bd10ee)) (q (w 0x1c9c44846c18c92 0x1ca443b4fed9142 0x4545fa4fef90de 0x185452e85b6822b) (w 0x21dc0f6889894bb 0x7b44324ff191b6 0x2440f38d509fe7 0x23a444089c3118a))) (q (q (w 0x2fde5fb88889feb 0x3fde47681e51191 0x3fce5fb81e51fe5 0x1cee30885a70e75) (w 0x2b865628ae10c25 0x25927fcc5071cc5 0x23724b0c9610b02 0x35566aa88791f36)) (q (w 0x292e4b98a4b12c9 0x32927cdc1e51175 0x7944624ca588f2 0x340423b4ffb914a) (w 0x3ff6562874a9a03 0x3ffe4b587291379 0x383c31789150da9 0x3832800c92f0e8e))))) (q (q (q (q (w 0x3fbc4e289c1061e 0x2a043c38b330e52 0x1e063c08c669c1b 0x2fdc45581f910cd) (w 0x1c8c4b741f99fe6 0x26bc2c089d097ef 0x25844b94ff39406 0x259439389cea007)) (q (w 0x401e23c8c2ca00b 0x31fa23fc23b08fd 0x3e8c46a5009876a 0x1f4117500b9f3e) (w 0x21c2806c0cf0196 0x8244484207840e 0x10c455e500f92ba 0x1ccc3988bb8a023))) (q (q (w 0x4dc2b38e908e63 0x286c0ed5013821a 0xc3428180a3150a 0xed480bc889202b) (w 0x238a80cc10d18fe 0x1d3280cd019202a 0x2c1c542474d8d1a 0x406e28180a309e6)) (q (w 0x3e923d2c7a50891 0x295a80ecc7f076a 0x224c46a85911a3a 0x164480b4a57821a) (w 0x10e452b9019021a 0x295e086810f0856 0x405e4ae872912f5 0x4c480b90151bcd)))) (q (q (q (w 0x43c215810d14ae 0x32c435741318862 0x192c186850314af 0x11e480d8de69963) (w 0x15ec2c08e910aee 0x405c7ff830d1962 0x4c421c810f0856 0x10e46f341318862)) (q (w 0x224a658d01703ee 0x1c9c4c24207840e 0x10ac6588130a02b 0x38cc47c41318862) (w 0x40410c81689963 0x3dee7bd88d49c67 0x25ba58fcb1f100d 0x406e21890199796))) (q (q (w 0x11c00a41318262 0x1e5e3cb8ffea03f 0x702810c5310dad 0x7dc45550238432) (w 0x238a7bdcf7b0406 0x1f1a812c98303ee 0x405a813c8fd03ee 0x124064502983ee)) (q (w 0x4c621b8130a057 0x2714394843112e5 0x1ca44e241318262 0x1f72817c973205b) (w 0x11c06550318b9e 0xc4e1d98312a067 0x1d3c4218c751205 0x23dc5788123023a)))))) (q (q (q (q (q (w 0x34e263acf3512be 0x307c23b4f35875e 0x2d8416c86f0983f 0x2d8437a46f19f8a) (w 0x8fc11d8249047a 0x40de26c84c4a06b 0x1faa4b8c43112e1 0x205c54d825709ee)) (q (w 0x47437d87590c92 0x20243cb8a330246 0x1d2c36d85cb0c06 0x3ffc39287210e8e) (w 0x1ca447b895f12ce 0x14455e8b1b0d22 0x111c3ac8f348fd7 0x1e5c3e98123023a))) (q (q (w 0x1443018bb91022 0x215c69c8be08f2f 0x48c08e8c750eb2 0x173c7b38bcf075e) (w 0x172c2dd85cd0b82 0x1443f583f10f2e 0x259c7ff87210e36 0x1ca457888f712be)) (q (w 0x48e55e8437021e 0x19241cb827f1b79 0x28cc37f86fb0732 0x1b6c2e586031012) (w 0x1fae34887470e96 0x2f3e14b82a1072d 0x2f863488dbd165a 0xe5c7e28ec30779)))) (q (q (q (w 0x1fac5f0827f05ba 0x48c658834f0256 0x405c748878b1f4a 0x2bc421b86910856) (w 0x1ca40988abd1636 0x2a6c09b8fce8247 0x1bec1da86491f4a 0x180c4048a330dfe)) (q (w 0x1d1c3a586db0b96 0xef655e8b1b0d22 0x92c28980af0849 0x2cb46738fef049a) (w 0x3e94180830b0d7a 0x1a4480b8ae71772 0x2be1f88abd1636 0x9fe1cb827f17c1))) (q (q (w 0x3e946ef878b826e 0x108c1cc83b51f8a 0x172c6dc8b691ece 0x48c1de83f1015e) (w 0x25a421590170bf6 0x2c6c21b810f0e52 0x3a0a091c131157a 0x1fae09b8577151e)) (q (w 0x48c2bd90031f62 0x2af458d89690d22 0x17ec39489710862 0x10c47d041238262) (w 0x25c08e8b4892e3 0x2a440eb83b3013a 0xc043e98a690896 0x332c3018ce71022))))) (q (q (q (q (w 0xfcc3a588b90b96 0xf641ed83f707ea 0x24144dc899107e2 0x172c7b3411d9376) (w 0x2f3a5f0c3b515ce 0x36f4596834f0256 0x2ee43cb83011962 0x379c21b810f0d22)) (q (w 0x3e947488b1b0872 0x4ae0988abd17c2 0x12043c287f92025 0x3a446f3810d1b36) (w 0x2d8416c8fc48f2f 0x377c3cb827e979f 0x1d2c7b38399179e 0x3e9409585cb16d2))) (q (q (w 0x25ec748811d17c2 0x24144dc89910856 0x43c3488963137a 0x2c6c21c8de7086e) (w 0x1e2a08ec131157a 0x3d9c7d28ddf0732 0x2f3c2e58be116d2 0x4741de80af07e2)) (q (w 0x43c4dd842b12f6 0x4c455e8b1b086e 0x36d43f58e90823b 0x1a4408e857b0b02) (w 0x25c42188abd1636 0x47609881231376 0x12e334804b096d 0x2042091c43b021d)))) (q (q (q (w 0x155c603412b9972 0x82c10488628263 0xef67d9897a84ff 0x379a3c5c71b1319) (w 0x35d454d4797a052 0x10c43cb47eb983e 0x47608e842b0872 0x21c24b8cbbd0be1)) (q (w 0x2f867ab88b50402 0x31d647081f71301 0x37625bdcb7b19f9 0x3b0415f4b7596ea) (w 0x3c6604cb98d0e 0x11ac34b8c609983 0x34e6373902099fb 0x20dc42687390889))) (q (q (w 0x36e64118a190fa6 0x1b62620c6e31881 0x5aa6efc34f0a6a 0x18bc35c4e838aaa) (w 0xc345644f358c5a 0x2e1c75e4f5794ea 0xbec015827a970f 0x1afc32284b71656)) (q (w 0x2e7c08842fb8cb6 0x373275ecbbd0fb6 0x3d9e10e815915f2 0x1d3a7d9c2631511) (w 0x21920bfc17f0306 0x27ca0c1c1fb040a 0x30aa7d9c9551f66 0x91c23f4c2b8272))))))) (q (q (q (q (q (q (w 0x8e41228dfc848f 0xaae1558f1088ff 0x15ca7e7c1df1ae9 0x8fc12345738912) (w 0x33c16f8088848f 0xc5c64342df8192 0x24e67d98938990f 0x1c445e28ba50da9)) (q (w 0x93c1e88b2e974b 0x3a144b74b2f84aa 0x3a144aa501390de 0x1964488502190da) (w 0x40e61098610a053 0x11da81dc4a30ae1 0x10d474849e393c6 0x40fe15e823aa07b))) (q (q (w 0x5ac0b8836f0215 0x41063488bfc8217 0x410e44881fb1165 0x250a822cb511285) (w 0x235468e89831c6e 0xcc0178576a08f 0x7cc0f48864a093 0x226c70388dca097)) (q (w 0x7dc4c24e079f72 0x7dc4bd4fb9939e 0x21dc105897aa09b 0x413682688daa09f) (w 0x22e27dccfb911c9 0x2352828c8db03d2 0x414e45a889303ca 0x25ea443c1ef110d)))) (q (q (q (w 0xeac6ad4d6b9ad6 0x34d41078ab4a0ab 0x13945de85f8a0af 0x308282cca110c36) (w 0x2e4c34386bd0cce 0x11cc62384d9142a 0x1bcc2fc860b042a 0x373482c8c070aa2)) (q (w 0x287a610c42f0876 0x37b282dce4b0226 0x11b42f84ded8c56 0xaac43b505d88d6) (w 0x2546dd86048557 0x1b945ee4dbb8a0a 0x226c102887897bb 0x41344db427f84fe))) (q (q (w 0x186c2728970a0bf 0x141475249719422 0xcbc1948faa9d4b 0x2f5e26f8bd6a0c3) (w 0x2e4a831c42d021d 0x2f5a832c4df09ca 0x383a833c4d91d82 0xcb419384591eb2)) (q (w 0x11662728bd70d06 0x17c27acc42b06a5 0x2c946805069a0ca 0x41ae30b8c2c9a03) (w 0xd4a836c5170c29 0x97c1c1506f8a6a 0x3d438650718752 0x3d62f285e91cb2))))) (q (q (q (q (w 0x1b4a5d3ce59174d 0x38f2839c70d0c7a 0x41ba83ac1f10226 0x1c4436986d5078a) (w 0x41cc2b84c6d98da 0x31268248c48a0df 0x221a839c22120d9 0x14d47ac488783d2)) (q (w 0x41de15f86869eb3 0x334283cc5031381 0xbea83dcaa50946 0x196c24386450562) (w 0x301628b8c0485f7 0x9a283ec48914f9 0x18b6315824f0c5a 0x25f445d81e911b9))) (q (q (w 0x3b436c4f7b9ef6 0x2c6a83fc5751ac2 0x2b4c0eb508187aa 0x404096816aa107) (w 0x421e03e8906a10b 0x10ec23b84391ad9 0x45c31784e519e6 0x30d26b6ca110c36)) (q (w 0x339a7e7cae31f9e 0x212476450898d22 0x139467985f2a117 0x3fba846ca110c36) (w 0x13dc2838615042a 0x192c18683b5195a 0x26f44e0810f1132 0x35b47e7843b20f6)))) (q (q (q (w 0x179c4dd8ac507aa 0x420a847cf330bc6 0xac40868949074a 0x121c688857704b2) (w 0x3fba848c9c50c36 0x1f246028a1b18ce 0xe9482d84471f4a 0x28c550509387aa)) (q (w 0x35d40878301021a 0x425661a84372112 0x3fbc0a38c051f49 0x319c51581ab0e02) (w 0x1f3450d877d1466 0xf5422387c90f96 0x2c4a0a3c17b07ee 0x3fbc2bb850708f2))) (q (q (w 0xed47d28c05026e 0x42544e0864b028e 0x42444de90931292 0xfdc84788db02f6) (w 0x2b142f185eb1172 0x26ec4e2897b136e 0x3ccc1ea85cb0e52 0x11ac5c24137a102)) (q (w 0x1fac5fd89c0828f 0x22643e88133155a 0xfdc1d28ae7088e 0x27144bd88b91292) (w 0x11cc2e584390e52 0x301c2a885f309be 0x3ccc840908d028e 0x2f323e5c1370bf6)))))) (q (q (q (q (q (w 0x2a04248808b0082 0xc040868a690aee 0x192c64b88331022 0x307c4e0850317f6) (w 0x3a945738fef1132 0x26f446d83f702f6 0x1ca44e2897b1172 0x17cc23984df0f96)) (q (w 0x42340a38c070aa2 0x420479983d50b96 0x3ac23e5c1370bf6 0x332c12a862b0c62) (w 0x396c0684a2b8872 0x2a060b881bb167e 0x43c6688db5015d 0x10ec60e8ce50bfa))) (q (q (w 0x2be4e2846f0d22 0x2bc4e08f230245 0x1ca461e89c5074a 0x35b45158439202e) (w 0x42041ea85cb1856 0x3ccc3e585ef026e 0x4346188948815f 0x15dc12c82b11022)) (q (w 0x121c6888bfb067a 0x1cf466589c10daa 0x186c394862f0d22 0x2b9e79985cb1422) (w 0x3fba589c7291375 0x4348308aa10126 0xc042bb83f10842 0x30748448ce50bfa)))) (q (q (q (w 0xebc3aa4b858d22 0x20cc1ed8e75088e 0x11e42418577021a 0x1a345fe8617185a) (w 0x2ccc18a83110d52 0x202c64b87d31432 0x2fec3258811100e 0x236c5c289c10a06)) (q (w 0x24144e2897b137a 0x332c39489911372 0x17bc1ea85cb1626 0x1f2c0578ae71e66) (w 0x2efa057d081026e 0x9342124137827e 0x41942a885f2827f 0x21da3e5cac5180e))) (q (q (w 0x185445c8dd103fe 0x25ec4db85e30bd6 0x2bc0f187291376 0x80c45c4ae79e66) (w 0x2bc3948b1392f6 0x9fc1034b8595ce 0xa6414d832f02e6 0x10840de84231c1e)) (q (w 0x11dc60e90890bfa 0x78c3488bfd1bda 0x6f62f685ef0bf6 0x332c63a8c2b1455) (w 0x24540248d5e9457 0x402c52182971b46 0x1a6439e86d51506 0x186c6b684870c8e))))) (q (q (q (q (w 0x11bc2fd81e31422 0x1944540816a977f 0x4cc024843b0872 0x1ca46b5904f209a) (w 0x2b9c5c281bd1456 0x78c8408f3307aa 0x13ac83540af815e 0x1b541c58ba489d7)) (q (w 0x35d430e8cdd1ece 0x2be4562865f095a 0xe2e370870d1cb2 0x2fd2515c6e11899) (w 0x22e446d83f71936 0x78c0ef872912f6 0x12b46ba8cdd021a 0x1b843868e59158a))) (q (q (w 0x1092540caf90732 0x9945cf836d166e 0x1b841ea8a81028e 0x2a062a88af91cb2) (w 0x25f44e88d831959 0x405c6568bca95cf 0x2e161ea8ae71de2 0x81e13f820712f9)) (q (w 0x70403e8b83170a 0x8fc210836f032a 0x43c0ef83e907a2 0x10ec668813d0276) (w 0x26da5c2c5350732 0xf6c2234bcb8e52 0x2fec41988110fa6 0x25ec4e088db0a06)))) (q (q (q (w 0x4341cc8bcb0e52 0xfa47a68e0e97eb 0x2f2c80583c70782 0x129c6ba8b8517ea) (w 0x17ac2f78ccb0cca 0x420451584a91502 0x2f1472c8af90b96 0x2bc370870d0c92)) (q (w 0x1d8460740af9e66 0x3d6436a4a8194ea 0x2b1412a862b164a 0x2e1621780ae964b) (w 0x1f2c57184532111 0x1a4450885e71bda 0x51c6f987ca97eb 0x1f2e3488a1117ea))) (q (q (w 0x179c592863108ed 0xd46b44b258bc6 0x186c2438d110aee 0x21dc0f38e0c97eb) (w 0x30ae05188b907aa 0x26f26b6c22b20d9 0x35b439488db1856 0x43c5928b8517ea)) (q (w 0x42043e583d5085a 0x3eea592cf33015e 0x3e02539cfd914e6 0x140c21788db1896) (w 0x1ca44db88b91382 0x43c2e587cb164a 0x3ccc0579081085a 0x307423b4b2587aa)))))))) (q (q (q (q (q (q (q (w 0x2e163488ded0bfa 0x95412786312001 0x140c6fc8c2c9857 0x270446d89bd0146) (w 0x10bc39489c5136e 0x15c483f84790c2e 0x17ac5c283d5021e 0x107c615847717ea)) (q (w 0x10b459285ef0bda 0x312e8408f33015e 0x1b2c31b8eb70e8d 0x2a546af4da38c2e) (w 0x1cf42fe4db586a6 0x1246d18db50daa 0x192c44c8a730436 0x25244de907504c6))) (q (q (w 0x27144db89c111b6 0x312c29a842f0e52 0x2e14615847717ea 0x17ac2f785ed083e) (w 0x10b408785cb164a 0xf5479980af2102 0x420a2fec0af0856 0x15442b84a738226)) (q (w 0x139432f863d08ee 0x3e144978dc50c3a 0x2f1463683c51c1e 0x1b8457c8e590e1a) (w 0x3ccc1ea80af0bfa 0x17f62cc8ac4815f 0x2c960a3908d20c9 0x2b2c2fe85f31636)))) (q (q (q (w 0x3ccc057855707aa 0x312e39289de9857 0x2c6c636cded18ad 0x3ccc1ea8c2b0bde) (w 0x2b2c2fe4c2b815e 0x36d621b89489597 0x43c3e98447074a 0x32ec301830d1022)) (q (w 0x22e44e0820307ee 0x1ca44e2897b136e 0x3ccc1ea85cb1596 0xfde61580af0af6) (w 0x29344de8df11635 0x140c6b58899076a 0x26dc4e08ccb148a 0x1ca44dd89c512f6))) (q (q (w 0x30ac1fb85eb0bde 0xfde0578f3307aa 0x2c92615c4d30895 0x333265dcc570bde) (w 0x42342f989bd098e 0x19cc48289b90e5a 0x2024519880b1666 0x26dc2e585030c02)) (q (w 0x294c5b98bc6999b 0x332c6f889bd0c96 0x20245198ccd083e 0x32ec4e085030c02) (w 0x27142fe89b72102 0x172c1fb87291376 0x2bc2ab857b1e66 0x18042818f9c87ef))))) (q (q (q (q (w 0x137c32b4b738c06 0x7f45dc83010be6 0x26dc2e5857b1172 0x1b842ab826507e2) (w 0x168c44c859b1e66 0x2f1e4bd80af07ee 0x43c66983a31b69 0x2704408830d0fa6)) (q (w 0x25ec5e38b731772 0x22e40fe83f10af6 0x1ca44db85a31132 0x3ccc370855704ca) (w 0x2bc1fb859b0b96 0x120c0bf81aa978f 0x1f943c787f501f6 0xb3c506882d105e))) (q (q (w 0x2ccc3248c0f192e 0x202c71a877f160e 0xa0c1e58811100e 0x27047d5850317f6) (w 0x2f1c1dd892f0832 0x226445c89bd03fa 0x26444dc8905136e 0x99426383f10e52)) (q (w 0x1cb42e5908d0be6 0x3ccc370859b0aae 0x19cc05783f70b46 0x37b4665417fa102) (w 0x167c840817f0bde 0x2be79980af07ee 0x221c44481fb1155 0x2e5c49e417fa0a6)))) (q (q (q (w 0x1fda1fbcdf320ca 0x141c65644838aa2 0x22a47cb83b50fef 0x221e0f18213042a) (w 0x1a242e484eb0d5d 0xa9c4008b891666 0x2a443c187850f0e 0x14940be80a31f6e)) (q (w 0x27dc700830d110e 0x3d8c4648a0b131a 0x182460385270e36 0x212c1fb85cb03c6) (w 0x139426c8abd15fe 0x3b6c82c84830bf2 0x1bcc275cdcd0bea 0x37342fa90590906))) (q (q (w 0x402445446899db6 0x27dc379857b0b3a 0x1c6c7b18a0b131a 0x2af457f884b07ee) (w 0x120c2fc84e509b2 0x37342fa8edb20b2 0x7a44c644eb89d6 0x167434448019192)) (q (w 0x2af4275843502fe 0x10d446d44eb8bea 0xed444c468983d2 0x1cbc43b86fd044e) (w 0x28cc5998dd91d0a 0x78c72487cd0f9e 0x1bca443c30d0c96 0x376439786fb0af6)))))) (q (q (q (q (q (w 0x1f343e78a331666 0xc3444386891c92 0x139426c8aff1096 0x26f44e085f90c96) (w 0x3b6c82c83f70906 0x271445c897b0806 0x2bc27589c712c6 0x2af2275c5f51b9a)) (q (w 0x13ae27586898852 0x2564397c17d1515 0x221e45388c711d6 0x291c283830f1fb5) (w 0x24f64e08fbb10ee 0x2f1e45183a312a9 0x28c666c17d1521 0x232638d88c911da))) (q (q (w 0x28c669c2631609 0x26f446d89490806 0x23244e388b912f6 0xbe4388884b1c52) (w 0xa9c36583011d82 0x1164343868317ae 0x396461f8b9f1842 0x1bcc0f185f909ca)) (q (w 0x373476d90590906 0x11662fa84eb0b36 0x1bce43d826310d9 0x139422c8a71174d) (w 0x30fc2418b9f0bf2 0x166c72c8edb20b2 0x11666e685f509d6 0x2d8a241c4bd1b75)))) (q (q (q (w 0x397c61b44eb8a0a 0x261424188708beb 0xe640868e568907 0x46c09081928bf3) (w 0x29c60cc823e9193 0x396436588ef1a69 0x17a42cd80f51a02 0x354c57340f58bca)) (q (w 0x9dc32348ef92fa 0x66c5384b63891a 0x3086149864494e3 0x120a61bc30d192d) (w 0x13aa241c605158e 0xf247f044eb83ea 0x4c62a88130958f 0x2bfe27284d915fd))) (q (q (w 0x394a61fc4331579 0x22a418582630226 0x26344fb895b11da 0x874110871b1f2e) (w 0x2fd455a810f03c6 0x382c69a8429086a 0x2af476d8ded0862 0x17a622c85e9187e)) (q (w 0x18b475e8e0b17e9 0x7cc4714d018c36 0x2ebe1d28bae9aa7 0xbcc051843511d9) (w 0xc341318baf0f4e 0x27dc4ad8a0b1c02 0x43c38d8f63131a 0x30fc2f48d01157a))))) (q (q (q (q (w 0x2af421484591db6 0x41a22f4cabd0862 0x17a44b8905d0262 0x7dc64b4d019db6) (w 0x275c476830d1c02 0x10d438d8f63131a 0x3b6c4b88abd0b96 0x30fc08785e91a02)) (q (w 0x17c261fcabd0852 0x17a461f847308ea 0x88434a8b408bd3 0x2ad40c08e990e26) (w 0x2d0672c8bab0cca 0x3e5c2e381f318cd 0x30fe27b8dd109e2 0x78c10e8c6b1151))) (q (q (w 0x1fc43e48c3f1d56 0xbcc3d58a4715de 0x23b418682630146 0x3d8c4c689f712b6) (w 0x43c5a084350e36 0x34d407a85e51db6 0x10cc22c859b1cb2 0x2af421485e9157a)) (q (w 0xc047234c3fa022 0x13642728bd70d0e 0x256c1318a231a03 0x192430b871b13ee) (w 0x139426f86b90d06 0x17c457f810f09b2 0x27cc13189549ad7 0x2e9a6e6c30d1b6b)))) (q (q (q (w 0x3c8a6f9cc070d96 0x4426fcc2090746 0x37e445485a31be6 0x3d8c4c689d712b6) (w 0x17a42e58d6b0e36 0x2af457f810f09b2 0x41744b881310be2 0x4463448edb187e)) (q (w 0x156c6508bc51c55 0x404408845e98aa2 0x21dc0898e568223 0x87411088db1132) (w 0x26ec69a8ab520ae 0x192c839893c8d13 0x26f413186891382 0x34d42198bf5125a))) (q (q (w 0x26ec76d84591c16 0x25ec1d280af12c6 0x3c8a344c1111292 0x10d449689c1209a) (w 0x4c42f88aff20ca 0x2bc4b189bb0b96 0x3b6c4b8905d12f6 0xe943448111136e)) (q (w 0x4444e2894912f6 0x44405789630852 0x19442fc88768d13 0x17e64dd8dd11c42) (w 0x78c10e8c6b1131 0x291c3e485f91d56 0x236c18680a305e6 0x2d0413184351382))))))) (q (q (q (q (q (q (w 0x34d421989bd125a 0x11642f2859b01ea 0x2bc4b189bb1db6 0x4444bd86891292) (w 0x185c3248d5681eb 0x340434186b90f4e 0x116626c84e509be 0x28c78f87351609)) (q (w 0xc3421a88db209a 0x11644e045e592f6 0x2bfc49682630bca 0x17c222cc9630b96) (w 0x26dc4de84590262 0x3b6c07a905d12e2 0x4444a480af138e 0x2bc08889630852))) (q (q (w 0x44405789630862 0x964086908281eb 0x186c2438d110aee 0x2a84049886e8223) (w 0xfc41808323021a 0x2eac5c290890fd6 0x116621d88d312d2 0x28cc12f875d2115)) (q (w 0x1e1484183ff07f6 0xe94545811320b6 0x1e04809425f83d2 0x97c4488c0510de) (w 0x25ac22c896f0c96 0x234c0be81e90222 0x23dc39686c30876 0x25cc1d2896712c6)))) (q (q (q (w 0x11667e7843c8223 0x112c8098c052085 0xc345d787cd1072 0x98c22c896f0c96) (w 0x4440878bf512d6 0x25044b48973074a 0x3d3a088c95d1166 0x2a2c70480cb1436)) (q (w 0x3714728904902fa 0xf440a0822d11a6 0x3d9c44881df08ae 0x12a466e853503c6) (w 0xe646ba84b5095a 0x298457c8bc30e1a 0x258c4ae81110dc2 0x2b142f185e71282))) (q (q (w 0x17ac45989690bfa 0x44605780f51636 0x35c43258b5b1b01 0x2544b987cb12de) (w 0x10b408780af10de 0x24bc713445981ea 0x1b841f48af91786 0x2fd44b5826308b2)) (q (w 0x4442168d6d021e 0x17ac56285fd1636 0x2bc4a0896901ea 0xfc41d18e688223) (w 0x180c13288911022 0x172c2bd85570b46 0x11664b288b30406 0x2bc4b6872512c5))))) (q (q (q (q (w 0x16343e98f2a8bcb 0x204418883150b12 0x192c5fd8c971496 0x172c2638b2512de) (w 0x257c4b388f712d2 0x2594459820312e6 0x2bc07a908d12d6 0x17c409885f28be3)) (q (w 0x44407a8147211a 0x25044ae83a51636 0x2eea2f8c0af12e6 0x2efc521896f0c92) (w 0x37c42438ce30d1a 0x25a466585cb1422 0x2ee22fcc0f5015e 0xfc41808cd11f62))) (q (q (w 0x2e148448ce5037a 0x17bc4ae85cb0d22 0x2bc4b48ccb0bda 0x2ebc41c468981ea) (w 0x1cd6325830d0d5e 0x98c344896f0a06 0x25744b9843b021e 0x1a2605785f912d6)) (q (w 0x422421e83211ed5 0xd942034781970a 0x28cc22387cb9f06 0x202418883150fa6) (w 0x192c5fd8c971022 0x234c0fb878112de 0xe944b388f70e5a 0x69c4b9894112ba)))) (q (q (q (w 0x403c80e478192d6 0x15ec65d8a4512de 0x1e0421d8689021e 0x25744b989410b96) (w 0x17bc4b48ccb0bda 0x17c42fc896b01ea 0x2bc08889651636 0x234c7c38aba8be3)) (q (w 0x2c944b78503085e 0x4c421685f3021e 0x51c4b2896312d2 0x2bc07a908d1166) (w 0x1a262f881111636 0x151a3c0cdf117e9 0x140c71e8bfb021a 0x1a40aa81c08a8f))) (q (q (w 0x116c06880c70ca2 0x23e403e87ad0602 0x7d44378049210a 0x86c2d0907d0a8e) (w 0x234c7c390751122 0x25ac131864b085e 0x43c4b785030f02 0x25042e5842d170a)) (q (w 0x4444b289731636 0x25a466585ed0bde 0x17c4344841f015e 0x2bd475d45f181ea) (w 0x109422382dd0fa2 0x1a446e28ec307e2 0x80c57c8ba70732 0x172c0a388b308b2)))))) (q (q (q (q (q (w 0x11664ae86e112ca 0x1a348078bbb12dd 0x3b0c1e386490cca 0x2f0c7078af90e1a) (w 0x17bc6658f4d10d6 0x25044b485cb08b2 0x3abc1f486e112ca 0x61407d81aa88b3)) (q (w 0x20b4417874f0f1e 0x18dc1678a0d04ce 0x38d43248c97197e 0x286407c82830796) (w 0xfc47c281fd0efe 0x22442638811100e 0x168c435860104ca 0x22cc5d3857b0aae))) (q (q (w 0x25a439685cb028e 0x257c4b3896311ee 0x140c4b586170dc2 0x3e64b283bb12de) (w 0x2f0c76283c52001 0x116407c8ccb083e 0x17c437083e91d5e 0x25040888b1b0ce6)) (q (w 0x3e607a80af12d2 0x2b142fe8bab05f5 0x26ea088c5e30c5a 0x1c944f841859896) (w 0x2d74392887c8357 0x2b245ae41fd8f9a 0x5f453942678616 0x1c9446088e51142)))) (q (q (q (w 0xd82167c1ab04c6 0xcf408686d5197a 0x98c55c8a890706 0xb3c60281ab03fa) (w 0x78c30e8433021e 0x366a0fec3a5156a 0x99c43b42cf95a6 0xb3c0898899180a)) (q (w 0x236c4de80a304c6 0x10cc08783a503fa 0x26120fecab503c6 0xbee4bd82678e4a) (w 0x10d417d81fd13f9 0x4440c285fd158a 0x44607a80f90866 0x4440fecd271291))) (q (q (w 0x23046c289f88223 0x22e46c289c088b3 0xe9405184590e4a 0x43c21a82fb1bd6) (w 0x121c2bb810d0866 0x61456285fd13fa 0x7f407a80f90222 0x145c10a861488b3)) (q (w 0x18b618b87f68be3 0x97c4508c0510fa 0x27e40f4817d0c96 0x277446088e513e2) (w 0x1b0c1d28725121e 0x2c8a344c9fd04ce 0x37623bfc093062e 0x28645998c2d0cea))))) (q (q (q (q (w 0x2c8c3e487cf09da 0x192c1d28c2b195a 0x1d046b2878489db 0x19d60898ce903b6) (w 0x111c0a587750f99 0x1d5401f83fb01f6 0x19d404f874f0ece 0x1dfc2768311062a)) (q (w 0x44c12f817702f2 0xe9448289b91132 0xfe4e2864b03d2 0xfc602862d10ed) (w 0x27041d281e90c96 0x27144bd88db137a 0x10d434488b9137e 0x3e439680af0d86))) (q (q (w 0x124c2fe81111e52 0x3d422c8185158a 0x46c3ad403f83fa 0x75c3ee8099013e) (w 0x5f42c4858d1aa2 0x277447289cf1436 0x112c39287c9121e 0x13945eb8c810602)) (q (w 0x3ee1d284c709be 0x1814090811b1061 0x2ab40eb8d511d52 0x5f43e487d11436) (w 0xc640518aba8223 0x1e3c35f87af09ee 0x22bc71682830cba 0x111c1f883ff07f6)))) (q (q (q (w 0x21f478581110896 0x23944e7817d1d4a 0xd24392890f13ba 0x17cc29d855b1a72) (w 0x3ca421a86a701f6 0x230207dc3a50b96 0x99c4fe80fb0e4a 0x3d421a8f7b030a)) (q (w 0x21da07dc03f01f2 0x18141ab850520c2 0x211c5198aad1d92 0x112c23487cd0fa2) (w 0xc04324858d0b12 0x13945eb86b91902 0x26442e584c709be 0x336c1c041119372))) (q (q (w 0x27141d287c90f72 0x194c764414b867a 0x293c404858d1466 0x212427b86df0c0a) (w 0x19743ae86bf1056 0xfec4578fab0506 0x111c18083f107fe 0x155c1a4814b0896)) (q (w 0x14ec2a8855b1a72 0x26dc1d281110be6 0x241445c89c512f6 0x10d47bd80fb1372) (w 0x1cb436185cb0d4e 0x18cc01f80f901ea 0x44621a80f881f7 0xc4418a83fb0ea9))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c746844b088e 0x20cc55d88110132 0x27e40be850317f6 0x243c4ee88c111ca) (w 0x27f41d28f0d0e4a 0x52e7948f7b04ce 0xe9479184331259 0x27144bd89c1136e)) (q (w 0x3ec088814b1ef6 0x3ee01f80f90b96 0x7f212fc4331245 0x16245a340fb81f6) (w 0x180c050809b01b6 0xbcc54483830c9e 0x291c3dc8baf155a 0x112c3e487cd0fa2))) (q (q (w 0x261222cc3a504c6 0x307a234c8c10406 0x17cc26f8185028e 0x3d407d861d19e6) (w 0x10d40a544ed807e 0x16342c48f6e8297 0x28cc223870107f6 0x202418883150fa6)) (q (w 0xe945fd8c971022 0x26f44e089b70c96 0x52c45c89c512f6 0x14ee21a8f7a8297) (w 0x33cc2f984c70296 0x3ec27680f50c3a 0x7f42e580f9007e 0x10cc3c08476807f)))) (q (q (q (w 0x284467985e70c5e 0x3e407a861b211a 0x30d43348e0e81f7 0x2ff46f6840f0826) (w 0x179c34883f7170a 0x1f320a5c0f50bc6 0x98c325844b175e 0x276c4f5830d102a)) (q (w 0x278c12a824f04a6 0x9562f185e7158a 0xfde4f98d7910fd 0x1214156879f0fc1) (w 0xbc41648261097e 0x1ab417984f109e6 0x13b643d8507012a 0xbca316c64b175d))) (q (q (w 0x13b4131862d1fca 0x291c5838b3307ee 0x112c3e487cd0f9e 0x41ec2f88b511702) (w 0x124c237810f0ac2 0x2e041fb44938b32 0x1e1c45187a9180a 0x28c1678d510226)) (q (w 0x27cc47383a504c6 0xfde0878a031186 0x13b645f8fb511c5 0x286c27682630c59) (w 0xe9453a87c90f9a 0x38ec051876289db 0xc3427688c711d6 0x1664087849307ee))))) (q (q (q (q (w 0x29d431687cc87ef 0x26f44e083a504c6 0x2bc12a83f7138a 0x10cc08785e70ce6) (w 0xfc07d80f90296 0x2543d6425581ea 0x21c45c183f78a0e 0x44c1674493930e)) (q (w 0x2d4444988d509db 0x192c2498c050be2 0x261c56285fd04c6 0x9544c089831316) (w 0x3e40a58433021e 0x95607a803f01f6 0x17c426987f710d9 0x30aa327c94f20f6))) (q (q (w 0x2ccc3e49021180a 0x28c6a887871436 0x192c186864f11a2 0x250c4aa8ac50bfa) (w 0x25644a788b112a2 0x43c2f382551292 0x3ec07c814b0866 0x219a12ac0f5007e)) (q (w 0x10d4327c8ab03fe 0x17f430a8dd12096 0x3d42f185e71bda 0x98c249465383c6) (w 0x192c30a8dd11286 0x260c4c589870bfa 0x9540f186531302 0x3ec0a585e3021e)))) (q (q (q (w 0x3d407c803f0866 0xfec2c48ac28297 0x202422386031d52 0x41245e642558f9a) (w 0xb62bb8491005a 0xb42bd87410dfd 0x3ecc1c1810d01b6 0xc0c12a8a331572)) (q (w 0x11641808b83060e 0x27cc4e883a504c6 0x2784489899b1186 0xb626385cb1406) (w 0x1f3412ac263175d 0x3c8c53a89cd144a 0x3e4c4754459874a 0xb422c89d5086a))) (q (q (w 0xb60a380af0b96 0x2554329c64b186d 0x256433ac94b12a2 0x43c2398b25005a) (w 0x172c09884330be6 0xfc07d80f901ea 0x3e429d814b028e 0x1f54417402d8296)) (q (w 0x18dc6078257141a 0x202c1828a191666 0x192c5fd8c97100e 0x131c5928263130e) (w 0x4c421985f3021e 0x3d439686c30b96 0x260c4c081470ce6 0x250c29d897d1316)))))) (q (q (q (q (q (w 0xfc07d80f9005a 0x3c344db402d8296 0xbcc0518dea807f 0xe9422587c9148e) (w 0x15dc08682ce8297 0xc2c7668b3110ce 0x9641d2814b0602 0x27f4243865b0c8a)) (q (w 0x131e219810f086a 0x27f41d28f231ec1 0x17ac2e584c7007e 0xb420a8af71996) (w 0x3e4219810f01ea 0x35d435f44c783fa 0xb3c180810d0ca2 0x23944f882630296))) (q (q (w 0x14ee1d28433021e 0x14d483e908701a1 0x386c44c82190092 0x43408988770ca2) (w 0x52c16783010616 0x1c944de88db04c6 0x17bc1d284350a76 0x3d420a8af71996)) (q (w 0xb44fe8433021e 0x3d820a5c0f9098e 0x43c4fe85cb08b2 0x3e42f5814b0866) (w 0x7f426380f5005a 0x95c40f8fb28297 0x1d641f78817067a 0x11e402882bd0336)))) (q (q (q (w 0x168483e8577101e 0x46c70d88a30a6a 0xb3c08681130242 0x266c4f988e704c6) (w 0x172c1d284591226 0x2bf222cc6730d86 0x23ac1868bfb0146 0x131e50189d51c76)) (q (w 0x10d426384590ce9 0x2e14219810f0f02 0x17b42f785cb0296 0x105457b8ccb0bd6) (w 0x52e07a802d01f2 0x116601f81f71bd5 0x131e4ea81f711d5 0x14ee4a581f711a1))) (q (q (w 0x52c07c843508b1 0x116607a802d0bd6 0xc34051862d1531 0x27344e888dd04c6) (w 0x239c13187348c5b 0x18b40fb90251fa2 0x2e14219810f0f02 0x10d4263853b08b2)) (q (w 0x17bc57b8ccb0296 0x17ac07c84150bda 0x224a0a5c0f5005a 0x347483a85470b42) (w 0x2e1421a898711aa 0x10542f685ef0b96 0x260466585eb12fa 0x99c219810f01ea))))) (q (q (q (q (w 0x52c4a1897b01f2 0x2fd41334459805a 0x128c6d1857084cf 0xc040638d8b00d6) (w 0x261c281864b0f5a 0x98c3928985037a 0x347403e82671306 0x10cc842810f11fa)) (q (w 0x402c2d0907d0092 0x78c21a8a8311aa 0x250c4be8ccb08b2 0x52c4c0897b1316) (w 0x17ac07c84150bde 0x13b2016c0f5005a 0x1c9444c414b84c6 0x10a401641bd9142))) (q (q (w 0x166c1c5402d81f2 0xe2e14c868e84cf 0x274443c8c8b11b9 0x11664db88bb139e) (w 0x17a22a3c43301f1 0x120c4bd45e98aae 0x2e0c5468ef11772 0x199c6f78e348907)) (q (w 0x23c430e8b01122a 0x34424184588c5b 0x38d42bd8e5b053e 0x43c3708661178a) (w 0x37e44454459845e 0x367478388f51eda 0x2c02241c413081e 0x120c22c861d07c6)))) (q (q (q (w 0x137c27381110c5a 0xfc43a1840f0826 0x2cbc2f482650be6 0x99c37080f90b96) (w 0x151c08780f5005a 0x2c047bb826488b3 0x1b8407c861d0262 0x120e0a380f5005a)) (q (w 0x104c2a3ce0f1f85 0x120c837855104ca 0x396457c8bc5078e 0x3e413384590b46) (w 0x99e07a802d0dc2 0x50433f8f3d07dd 0x3d9c22b81df1b8a 0x35d429a8eed19ba))) (q (q (w 0x2b1438684a9095a 0x3ec37080f90b36 0xb413383e90c56 0x9fc47741df81ea) (w 0x325c4c3445792fa 0x2e0c22b8a8d1772 0x9fc58244578af6 0x252c4be89cd04c6)) (q (w 0x199c35c44599706 0x192402784568907 0x22d479688d488af 0x2dcc5dc881112f6) (w 0x3445c18b3d08b2 0xe2c22b8e35053e 0x4447bd822f0906 0x383c5e2857b0b46))))))) (q (q (q (q (q (q (w 0x103c20984df09ce 0x9942f983f10e86 0x43c0ef81470262 0x1b8407c85cb0866) (w 0xb413383e901f6 0x3ee07c842901ea 0x56411e819b0381 0xd446ba907d02aa)) (q (w 0x18741738b01174a 0x197c3328ec50bc2 0x105457b886b0e1a 0x75447341118dc2) (w 0x411c5738ef11502 0x4345418b83167a 0x6bc0da8d75009e 0x43c1f7843502ea))) (q (q (w 0x10cc1a483c71cb6 0xfa434c867f1c1e 0x2f0c34685cb0222 0x374c3248ec50732) (w 0x1c34332865f0bd6 0x332c37085ef10d6 0x24d4214841515ee 0x3ec2f785ed0bd6)) (q (w 0xb607a80f9005a 0x191a027cb1b0862 0x3e6243861b0562 0x3e1c0f183f11ea9) (w 0x2e141808af11aea 0x422461a8fcf15c6 0x3ee21b810f12d2 0x112c60283b51121)))) (q (q (q (w 0x286c59987c92026 0x7a40be81d90f0e 0x192c21c88d31f0e 0x25ac07d896f061a) (w 0x178c5658ac501f2 0x258c4b480f50bce 0x43c459897312ba 0x2bc016804f086e)) (q (w 0x2c94329896e81f3 0x80c4b581310be6 0x3e44b28147211a 0x3d42e58437021e) (w 0x25cc4b4804f005a 0x3e605788b312ba 0x25bc1da864b1495 0x15ec65d8891201e))) (q (q (w 0x4744b5813720fa 0x17ac66589650bf2 0x3d42e580f90bde 0x25744b4804f005a) (w 0xb421880af12e6 0x2c8a027c02d0856 0x4f418688d31f0e 0x35d4821896f021a)) (q (w 0x1c341cc83c10cca 0x1b845658ac515f2 0x2d3a07cc95d12d2 0x1a1c1808f87054e) (w 0x3ee26c8bd70872 0x25bc5d3830d1dd1 0x17cc1f8874301f6 0x4234101813104ca))))) (q (q (q (q (w 0x22cc07c8965028e 0x2bc4ae86e10b96 0xb42f28437021e 0x365a07cc0f5009e) (w 0x332c4358bc316a6 0x25a437085ef1e9a 0xb405785e501f2 0x10c421580f5009e)) (q (w 0x412c327402d805a 0x301c0988538809f 0x96417f40af805a 0x76c1c183010116) (w 0x1f4c53487c10896 0x3e621b810e81eb 0x10bc47440fb8146 0x4c656a89368223))) (q (q (w 0x234209bcc311045 0x2a5209ecd73170e 0x18ac5d54159870e 0x75613187ba835f) (w 0x4c63708aa70261 0x1c4c37282991f15 0x60433282e10e1a 0x15a20c0ce591d32)) (q (w 0x12042b441df95ae 0x2b145cd818084cf 0x179c41d862b035e 0x2b120c0c6e10bc6) (w 0x166c72c870d0cca 0x25420c0c6e10302 0xb9e4d588e31b26 0x2ff217fcbd708ed)))) (q (q (q (w 0x26aa1c3c50f0d62 0xf0646c89471c6e 0x76a22bce6710e9 0xb4c32a44598126) (w 0x76a241c6af0d5a 0xbc66044a98122 0x17965348d9a8a73 0x13ca157c2af05d1)) (q (w 0x1f40e145e9994a 0x18b6219810e8bf3 0x162e2c5858f0fb9 0x7622c7caaf0c0d) (w 0x17a40ed4647943a 0x194e32b86148c9f 0x2c8a33ac0a309e5 0x135c28e46898146))) (q (q (w 0x1cd65888c288d63 0x76a2a9c5530895 0x1d9e04887639d7e 0x56c27484e50395) (w 0x29520adc5b508ee 0x2d1a274cd9b0a06 0x3cea06ac54b01aa 0x36402982d1003e)) (q (w 0x76c05a80b703b2 0x359a00fc35f0122 0x36402e8027050e 0x76c0ec82f305e2) (w 0x14e1af8a690eca 0x364013805d0eb5 0x366c0ec82f305e2 0x9e0518a1b148e)))))) (q (q (q (q (q (w 0x36647882e117d1 0x1122168c28f0ca9 0x14e3e9844b00a6 0x28c02988110c0d) (w 0x195621a8fa08a97 0x1e060fb877591d2 0x3223cfc6491eb9 0x41c0d887e18fae)) (q (w 0x54c08387e08fd7 0x332c3eb902a8fc3 0x10a47d047f78bda 0x1e063c08989102b) (w 0x205e0b5893101a1 0x207e3088d6d1a69 0x3bca415c18f17d9 0x107c5ca482d8bd6))) (q (q (w 0x274c0f1881f1de6 0x184a40fc9e70f02 0x274c0f1881f105a 0x7b4088481f8f02) (w 0x207e452881f1102 0x207e40f8ffb0221 0x2204088c1e70221 0x34d446286570662)) (q (w 0x237c4f386150c26 0x207c3c089d303c6 0x34d408888c49063 0x2eac44085a70c22) (w 0x279c46f88310a36 0x207c3c089d303c6 0x20c62f58e948223 0x2822423c5ad1ad9)))) (q (q (q (w 0x32d45f7488b8852 0x184c308885f0b5e 0x78c44581111d42 0x207c4f3878113a6) (w 0x211c0f388808223 0x4442f58ac5118a 0x207c21788e91116 0x4463c089d313ce)) (q (w 0x16b40ff8c051101 0x279c2f58ac5118a 0x4444c4878113a6 0xe944ab481f9de6) (w 0x70c0b180d0908f 0x279c7504163810a 0x222e40f878113a6 0x41421a8ae11411))) (q (q (w 0x7cc47484e30386 0x222c44081ff118a 0x169c4f38bef1766 0x207c0f186110b5e) (w 0x4444c4878113a6 0x1e044e981e30c26 0x65c7d0481f903e 0x23a40ff88c5103e)) (q (w 0x2624445888103e6 0xfc43a641978222 0x18442f88d348e9b 0x7ec41688c4903f) (w 0x4444c48197114a 0x3e82416c78113a6 0x15647798749082a 0x207c41686131ba2))))) (q (q (q (q (w 0x7ec4748881118a 0x65c45281ef040a 0x1e044e981111312 0x23a2088c9e703c6) (w 0x140c2c74197886a 0x28cc3e48b668b1f 0x32a240fc7851436 0x10c44ab482d8f92)) (q (w 0x22ae21489889117 0xed42c7c58f14e9 0x291462b88a51402 0x281c455857b13ce) (w 0x279c5cb886b13a6 0x22ae64784331276 0x2c8c5508f270ec5 0x10c44ab81250146))) (q (q (w 0x26c42148989061a 0x323c62b8a011156 0x27944f384331276 0xf543968111122e) (w 0x112c79284489157 0x286c3d487c905e6 0x28c0ec8a910f0e 0x22ac38f48ef861a)) (q (w 0x19544748ef3082a 0x270a455cfa1034e 0x1a1c1538a910b8e 0x12e4088867713f6) (w 0xf8439546778d1a 0xbc40ec867b0b8e 0x20dc3b28a69004e 0x267433b86ad1082)))) (q (q (q (w 0x19de2788111122e 0x2ccc224874d1e35 0x181c408880b0fa6 0x1cae3c08503061a) (w 0x1d3636f87b70685 0x155c2ac857b0e55 0x3bfc10a88e88e57 0x13dc70981110c26)) (q (w 0x1f3c50d8b330d5a 0xfc41da84450f92 0x26c450388a50d1a 0x16942d38ccf0e92) (w 0xc3439589d3172e 0x15642ab847113ce 0x28045b4871e8b4b 0x16962ac85570b4a))) (q (q (w 0x187a2d3c4031c91 0x104c5fe88051d1e 0x42242898dd5081e 0x220450086911d76) (w 0x279c180830b061a 0x1cae7d0871f1de6 0x174c3c0c4151189 0x13dc28c86051baa)) (q (w 0x2ae472147b793ce 0xc3c50b48f18f0a 0x149c56d856491f3 0x24b60ef81dc91fb) (w 0x24d634890891ff9 0x143c50a865d183d 0x30d249bc46b08e2 0x5f47ba493d9da2)))))))) (q (q (q (q (q (w 0xb8c068496d8322 0x2f4c47542e385ba 0x2f1416c8e2e92e3 0x250a4c4c71106da) (w 0x41124e7c8930232 0x88430844d389a6 0x17c471849db8bd6 0x83c30845f1842a)) (q (w 0x2ad4718420f8bd6 0x27c600984c493c7 0x2dba4fcc43b0665 0x247445d49fb8d3a) (w 0x375248ec97d12ca 0x9fc4be4a178d22 0x135c5fe4a4b951a 0xb643a54a738d06))) (q (q (w 0x2a0634e8b6120ce 0x2a2e08981ef159d 0x7a404b8e8d03ad 0x2a660f7905a951b) (w 0x326a553cf9913ed 0x7a471a8d5115d2 0xfc40d38979084e 0xa1c03c8a6c884f)) (q (w 0x2d4356835f07fe 0x169c53a844905e6 0x1f4c3b2876f106e 0x1e60ff87f3160e) (w 0x20bc03d85a71419 0xd7c121878f0ed2 0x236203dc2d50896 0x1c6c4d142d5886a)))) (q (q (q (w 0x268a3b4c9b50b4f 0x2c1c0ec84f10b8e 0x1814408880714d2 0x10d446c80a303ee) (w 0x1dbe27b84331256 0x3a42417cb3b0c59 0x3a4216ace8105aa 0xb544bc8a0d8852)) (q (w 0x237c69a873a85ab 0x2b0e2e886028e77 0x21418085a91ce1 0x26d40e588cf019e) (w 0x180c56184f70b96 0x15ec62a89a5181a 0xf9c4d189a902e6 0x1f1401780430496))) (q (q (w 0x75c50d88070f92 0x5d481e88d9021a 0x3a44214897905aa 0x26ac18b8dd8919f) (w 0x19ac33189af1366 0x10cc19c466b8cd2 0x19ac15284b70d6a 0x19ae346897910ea)) (q (w 0xc0427b86ad135d 0x19ac06380c90fd6 0x1f1402189a90d1a 0xf02335c1b10852) (w 0x24ac57480a31986 0x31c180831f0896 0x23640eb8a1b0f92 0x6c44bc82d502ea))))) (q (q (q (q (w 0x26d42e88ea48d6b 0x19ac35a88750e96 0xd402183e71346 0x2ccc3e28037005e) (w 0x236408681d70f0e 0x6cc21482d502ea 0x1c6c4da466b82ae 0x3f9a3f5c74b0d6b)) (q (w 0x26d434b89ad097a 0x21d40498ea50ba2 0x11dc3f584e10192 0x55c30889a50cd6) (w 0x233c08381b10366 0x10c1f389a31352 0x1e1c3f787c5005e 0x2364748810d03ae))) (q (q (w 0x19ae16a8175207a 0xb2c1ad871b080d 0x25e4223844b0702 0x1f2433583990792) (w 0x75c3c28a1b1572 0xb5448089a7021a 0xf5481e88d9034e 0x3a444a389a302ea)) (q (w 0x2ba451e466b8506 0x1cec2d78875135e 0x15ec56189a51cfe 0x1f244bc82d51352) (w 0x3a7c2d948cf900e 0x236251ec4a51996 0x5aa565c2d51d26 0x39fc0638a3d0362)))) (q (q (q (w 0x764045803b1596 0x5d446c82d51352 0x1f14021903d07ce 0xf3c14982991d22) (w 0x31c4178874947b 0xe644bc804305aa 0x2b3e50d87c90532 0x20be4bc82d5105d)) (q (w 0x1f5c4958a75135d 0x20bc43a80d10156 0x5ac08381b1159e 0x101c1b286ff0af6) (w 0x1f24223844b0596 0x28f43c28a1b1466 0xe6414c83cf1366 0xb544d48901134e))) (w 0x10c14183d5034e 0x26d44bc866b0f8a 0x20be74884290b4e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,657604719695413264),(15,26127374804763130214761429541334613198299161944081),(19,1022662087549966119252370128927),(22,16309264599),(31,15705309280),(34,65289410570967669760229511),(37,4888595568657767060404891605606545),(39,711654512695713825),(41,71946493676246668789299004826024402958),(53,129207784038539),(60,3735528645998027023593271840337698645522653198),(61,1961678858904729135355793793274191221388332295640783626250),(86,95668115996815),(87,1035949424827359432),(106,16617236399593237087901235419493253126),(108,1121528813870252205),(110,68623707732133950399835851584589807650),(114,8117414157133615882380),(116,1058472916629209118),(122,8782716688776668839248514517295126),(124,1499182),(125,12281176079),(133,534854175943384603354314457224),(135,1425454),(136,16241279009),(138,86441406101644783734988825),(139,1040450275608092807),(142,9150620989088540336225),(145,1302574),(149,1589867979603378208),(152,76473745663681218024767700),(155,1616822506151526422),(158,963870386419859479),(159,7084401006900166336668),(163,123160135016604),(165,31131906138136776894832665),(172,102266997989522),(173,322625571382726615346034586043228563366036),(177,36558171682014199202284711022618157201),(183,9187577560622870315189),(189,85765866643483),(191,864778000343957537),(192,9335174031211086225629),(193,702640711069343769),(194,1917157),(195,711654509138894875),(201,1825580289944514897476308764278790),(203,133053457252382),(207,102265185861787),(208,7822338331537795268742),(213,128658296324187),(215,1085492319867273425),(222,15704719384),(234,31131869222130632009891854),(239,1292580927314640918),(252,711654513233231905),(254,15704965174),(259,1008911879848984609),(263,1139534415279677597),(267,55497419007053436558229601451265015874),(284,91819019944070),(285,94018043199622),(286,98416089710726),(287,124804368777350),(289,14905419600110310195234),(290,92918531571846),(291,9298240006262598221958),(292,99515601338502),(298,1042418959786412277015595376687),(299,194621209395299),(302,2089335797133173826439968242941962),(303,102816551452718),(306,9335151502765642449052),(307,1540287703248683030),(308,8560329705972183711912),(309,10847144907794660253702),(311,75264192600716640590979254),(317,819750800968704134),(318,1035929631336022183),(319,1008889889078911009),(320,1035927981531652230),(341,356559073400570910734178181152),(342,10994736881380184383498),(343,71333560175304735186067596),(344,972895730301067431),(347,9150422813659485626426),(349,9150404799260976144438),(351,837765199746654346),(352,1053937981860438154),(358,212523165492200682788326650029407069528578917757329434),(359,16926990828142991851642902),(360,297137347494716231541116469282),(362,14362001441),(367,515044717463179285298995609736),(369,7674696810111240904840),(371,4665484102188652763256395961466894),(381,15705047104),(383,8892357585753307938992),(388,13577348635934796931113),(393,11806461178465904492561),(412,1080969475564880016),(413,31435871654542306642878486),(417,11289920815357093109778),(425,837769598330101906),(426,1103514961828012178),(432,1013428126947156118),(433,1139544862318362829),(441,121508719665298),(442,1121523863249158325),(451,8892389117548709028049),(453,76473745663680668939722921),(454,75264598474127207284015278),(477,139104932995265),(478,16241918016),(480,38219645765129442846264554911344803854),(500,9335174031210683580598),(507,4169432561411038691345),(508,8892398125847945208020),(510,123617277192009961460531234),(512,20605407258874308076646580062158987298),(515,2515266397298923014271456770277404),(518,64684505060910222651138134),(531,181855381870344020070859376911856893710542466174918670),(554,963853886832238615),(555,7895918111459421577231),(556,1288047087694561297),(560,465523393786755840861655188370248951742470),(564,8633941003393546592289),(573,436896997509955606),(575,74962256293718157952106630),(577,500915584819723041118006952914951292125218),(578,12027736550504451858438),(581,1117015867252736089),(585,72542633375177580191539238),(588,891425031574052344718489354278),(596,10551749296938616537105),(608,12175328519691929477130),(611,9150593953745940783137),(614,1616854395612930118),(617,1116998272919207993),(618,4103505916690493054526937070523963172245274690),(621,129207784546474),(628,34155733468806181718056982),(629,436899746356125713),(630,16926990828142991851642905),(639,571983915489858026226276548746),(655,1008921229120831632),(657,131956429430928),(658,1013431425616298014),(660,1855518784363036704),(663,8412584596254762442891),(668,133055336538247),(669,8264961087019841667105),(675,76473745663674068514472104),(677,136129065442874412967615776354241700167711),(681,5131915129334377353029298560565280),(687,9335142504913780211913),(697,7969961829224621981831),(703,9187527987483609186358),(709,123314123386405014953541657),(711,34155733468816078933450784),(722,76473487292155195501846575),(723,14362320982),(724,1121521666105114777),(732,9150593986187239162008),(747,13208337187767973240879),(748,123315045737123898500644930),(749,123314123386407213708361757),(752,9335151511563211866284),(754,1950084479322415126),(756,12323397936960361390094),(760,9335079445721628532881),(762,65289927304997659861041304),(763,12987016787981636993041),(764,66496823744058005491163275),(766,9335079445721964552407),(780,136355885244595),(782,15705358563),(783,16242229475),(784,1090000867430719627),(785,136355885326525),(790,1531950),(799,1085494518957547689),(803,1445673074652561422),(806,118211593429015),(807,827030392408698227363630276622),(808,118211527385238),(809,8892344074954157195424),(810,1982623),(811,1085489020795486384),(821,4340886316438776893116808661491798),(822,1080992019110232232),(823,9150634525731381903510),(824,1117024664621220008),(826,1504246260704862239),(827,55500177474187909695934340127959277582),(836,19647110820272602343530518),(839,76473745663680668939780273),(847,1121528812594897041),(849,1080994218401956011),(850,1135039063399170220),(856,1080987069898645704),(858,138552827142230),(864,1085497266528452713),(866,931039112868091513011654033446),(878,13872496542212319518776),(879,13724936101522781667380),(888,626472622208528154501192302766),(889,8486322008206566809616),(890,9298276039463032750258),(899,1008905284121591904),(901,131957033476281),(911,1982698),(917,1089933786348920879),(919,10551947467966604615705),(920,37783248837967956473675808),(922,1292595221972467726),(924,7627097172625338603273428251639856),(925,8892357587948841181337),(928,4316799350066922192914),(934,307044495029234019142147137554),(935,14351864145614343323654),(936,36573843362457421347078166),(937,14647012050793696149510),(938,14315123789751604543522),(939,2312442300355490579888528234397714),(940,14942159955973048975366),(941,15089733908562725388294),(942,15089887040847405711394),(943,1508763056686546982),(944,3023169),(945,14508844018487257410486286),(946,3547439),(947,14508844018487257410486289),(948,16913186902),(949,3481873),(950,3514641),(951,64685242930631934246305857),(952,3318037),(954,16241279006),(955,3514649),(956,3547417),(957,1292558934397468686),(958,3416349),(959,34154552733062029826506769),(960,9335142476323255894044),(964,963869287847886934),(965,138551350747200),(966,14499591230488700059682),(967,14647165183078376472610),(968,14794739135668052885538),(969,107295856132375647535620130),(970,3187015),(971,864793393640513569),(973,1085496718383489169),(974,3186987),(975,113647623771502378138214455),(978,19647258394225192691089440),(980,3481903),(982,34155991687194967395319822),(984,3186995),(986,1819518576525467666),(987,3925275560910749180214368375510889754302046240),(988,3383607),(989,16624574905800796888285198),(992,3547447),(994,7896048723000072126550),(995,711649014735487006),(997,281379259157627926092768140398049644469248166937772060),(1001,3547457),(1002,3252579),(1003,1085492868750647441),(1004,14647165200672710262850),(1005,9298276039463033012434),(1006,15052993570294320398402),(1007,3252585),(1008,40047618158598491807209221849269518476),(1010,3187019),(1013,8707854112369291255894),(1015,3481935),(1016,3514703),(1018,100957481266341228285886534),(1019,42041723991979901502487436035754147980),(1020,3449175),(1022,3514711),(1024,9298023790048297885727),(1026,1089970077414260850),(1030,1612416766616289350),(1031,1080944184179867760),(1033,702641815480746012),(1034,1982657),(1035,37887480728195765903539943364824760456),(1037,2941281),(1038,2941263),(1039,710654055225011279457386168352),(1042,2271889873848535090615370251567138),(1043,1053922586415644778),(1044,2434166482744992868098160277864488),(1045,2312420019852856447709170228224006),(1046,1020139065046356348182167224352),(1047,4340893748008353574051228173934678),(1048,9335079445719749492893),(1049,29319845686869884500394006),(1050,436897544447148049),(1053,1099011914909532372),(1054,623993417178057513059625566343),(1059,8929043853335708835897),(1061,1094498417932353582),(1063,118207567044679),(1064,1139540462862295211),(1065,1697919189174255713),(1068,122408203798455938494070850),(1069,1013428677374484683),(1070,7464483870335431241857682461565031),(1071,131955691233424),(1072,11437373169657520209951),(1076,1914087023150120998),(1077,1121521666105204940),(1091,708176662587380121594640662619),(1093,133053457252406),(1094,40546382714877364928629657437309501462),(1109,1089992070666625138),(1110,571996610281023758743960379530),(1111,1139544862318100653),(1124,14955153735231813122057846981862285322),(1126,9187577560622870315190),(1127,560821400336003332799265383282814187429974),(1135,1085491218744606873),(1143,168798831366627849915971244886378835836954),(1144,10588822942266880737311),(1146,819754099772031030),(1148,11142342353119804121105),(1150,1860102650487037974),(1153,14315123807345938333762),(1155,80273610948698),(1157,1008886590141939808),(1158,1445722008624758840),(1160,1044962122311344342),(1162,1026919683100868776),(1164,8670987639222433071242),(1166,792349332072929274772731658272),(1168,1135006073687965820),(1170,9335174029561080512725),(1171,53199119357155448965939336),(1174,26297162157915291007500302),(1175,1139544861915488429),(1176,125359158403281),(1177,886438821569410275905742102615),(1178,76473450479740095162712240),(1179,626472622171607640907651326121),(1180,6288141257870824840332470433357874),(1182,626470506330030859574549512361),(1183,8892357587952868188320),(1200,8265105217604838694970),(1206,58035412769258448464633883),(1208,9335137963375833579550),(1220,9187577552375257735339),(1255,7084369463005371957271),(1261,1139534415279661201),(1265,9335137994166656237728),(1272,13691871379),(1276,7084346956007787978896),(1277,1139543211641249949),(1278,16644915320),(1279,16913350842),(1284,16913416378),(1286,14362878038),(1287,864786795631353905),(1288,1094504467595583709),(1289,1026940026280878284),(1290,8892389116998885998797),(1291,76473450479740094089068732),(1292,3383655),(1293,3383583),(1294,2629919),(1295,1445673074652561430),(1296,529886092631004818937351421966),(1297,1364647868610920486),(1298,9150621011627119288416),(1299,69518842983037269615321177),(1300,1441255788969918496),(1301,9335174031210683621561),(1302,1950094376537817120),(1303,2941215),(1304,1292568830941724704),(1305,3449209),(1306,3088705),(1307,1445722008624889912),(1308,36574286156377732283760672),(1309,3088753),(1311,8264979067335235330075),(1312,9150593986187708997784),(1313,1094503917638443206),(1314,1026940026482163865),(1315,3383599),(1316,1697874653785276430),(1317,8265006121922442952737),(1318,299615645461932312132019552281),(1319,36574286124865180886564896),(1320,12986944725439260139551),(1321,13872496542763753201752),(1322,1292586425275514912),(1323,34155991763778153507848224),(1324,614091710584585833374241325254),(1325,1896081971361808440),(1326,74961702814824861019668632),(1327,36573843430029008950460454),(1328,9187573052624927908041),(1329,3481959),(1330,8892344068353730928655),(1331,36574286156377732552261664),(1332,3547423),(1333,36574286156395326617550880),(1334,2515288693821595256373964144181282),(1335,11142297321521979711530),(1336,1022419930287661190),(1337,129758144512209),(1338,11806425149669892284448),(1339,1080949679992873053),(1340,2482463),(1341,1094498968695120058),(1342,8412683683694915035271),(1343,1523819),(1344,9335137998015013953709),(1345,1008911880251637793),(1346,1020099166546597742856454406176),(1347,1094477525801844870),(1348,11437526296992653131814),(1349,2398324453952576544793),(1350,529526884168629542562048714466003387629583),(1351,126457864577158),(1352,14508844018487257410519054),(1353,10551974489564368805902),(1354,837771247731761298),(1355,139104596893867),(1356,2398346975798534291481),(1357,1139543212648366288),(1358,1121523864993988761),(1359,1139547611231568050),(1360,19647258394216945615552526),(1361,851266649557827642),(1362,1013424278857834649),(1363,16913317990),(1364,1139547611231781084),(1365,963850593868234838),(1366,3514721),(1367,2892097),(1368,1445708812874547232),(1369,29319845686888028388589597),(1370,1085491219751575712),(1371,2951812344557387202574),(1372,3449143),(1373,3579078221848289452046),(1374,2064570),(1375,707150362641645626),(1376,1134987379708313724),(1377,12987070831177367224352),(1378,1139536065151606984),(1379,7121285482350571135129),(1380,1445681871819423758),(1381,10552501467353203785754),(1382,1400655221998616608),(1384,2810167),(1386,16980418780),(1387,2810143),(1388,26599578080260235488083990),(1389,3383639),(1390,3088727),(1391,2547999),(1393,9335137998014946812064),(1394,1292563332980850710),(1396,9150548936445525671993),(1397,9150593984536427307062),(1398,626472622208501129055070486728),(1399,3514655),(1401,9150593972441799458873),(1403,16980418748),(1404,1139547611231617208),(1405,16309330098),(1408,1139547611231699122),(1409,1094504467595583658),(1410,19647258394225192422604814),(1411,3383631),(1412,34155733468821026131673119),(1413,68010231755555856700014646),(1414,1139543210634641553),(1415,1139547611231748312),(1416,2744607),(1417,864776896872398881),(1418,2941271),(1419,1139539913106481325),(1420,31133086873872682381991961),(1421,1917114),(1422,1139547609687875765),(1423,1589827299216908370),(1424,13208413754460270542886),(1425,19647110820264355939139598),(1427,14508844000472858901004302),(1428,8892375605098747134086),(1429,132505111175335),(1430,9150670557827942449320),(1432,132505715417264),(1433,3481969),(1434,1040450275608019079),(1435,129206173802669),(1436,14462706746241732370438),(1437,11806208971939372072977),(1438,86871082655759),(1439,1116998273120780461),(1441,1035927975893524519),(1442,65289669010057027776749704),(1444,2028404384168011861222355525255174),(1445,1693488165703065656),(1446,13872496542762679066649),(1447,19647258394225192691040270),(1448,1116998270905163831),(1450,13872496542762075086873),(1451,13208332681418425950255),(1452,139104060145781),(1454,96718529974000387191210001),(1455,13872496541113814548536),(1456,1139543212648317098),(1457,1040455773166362759),(1458,299615645646426766220542205984),(1460,1139544862318485724),(1461,7084261359569871495198),(1462,19647258430258388293386262),(1464,139104060407989),(1466,911200341589544643311241584688),(1467,1085497268072218825),(1468,11437445227251558137903),(1469,76473561092630749182853276),(1470,1693488158186602552),(1471,1139544860908855483),(1473,1080969473349263407),(1476,3449191),(1477,118211594215559),(1478,1026942225639637192),(1479,118211594494102),(1480,1049462423001170121),(1481,74962293209726508034818248),(1482,1139536064614637756),(1483,1026944424662982860),(1484,7084401006900703273116),(1485,1121521666642092236),(1486,1697914241036337190),(1487,1026942225236975816),(1488,13872496542762007986201),(1489,136903694032953),(1491,9187577558973267247304),(1492,58337054090517623562469515),(1493,1085492869623087313),(1494,1049464071731683532),(1495,1042418959786412277015595376678),(1496,123709555318944),(1497,123709823721632),(1498,139104060383445),(1499,1585333595798052896),(1500,29319845722916825407553568),(1502,133605831188693),(1504,12986944727638752886809),(1506,136905573990569),(1507,8855256894083166642233),(1508,10551929453568162258958),(1509,15033172027),(1511,76473450479738993235148974),(1512,29319808829440772280672285),(1513,9335174030106943537182),(1514,1013430876196315281),(1516,1099011915513651410),(1517,16926990841650492131688462),(1518,9187573055923462799541),(1519,11806479192865420607517),(1520,864776900026572833),(1521,36574286084320138514333728),(1522,1080987620124303517),(1523,8412683688093364199559),(1525,29319698144468883111936022),(1526,282270278373146871828672757766),(1527,1026944424662892697),(1528,29319698112917294823981070),(1529,1139544311152943261),(1531,131953878524016),(1532,1657386792527863856),(1533,1585329197751697440),(1534,129758144512204),(1535,3579064711052293357600),(1536,26296202859679909463449626),(1537,16926990841650492131721238),(1538,1013428676904296593),(1539,1035946675981140168),(1540,2515308503280075497729613917339700),(1541,26599578134303431016497166),(1542,29319698112917294823981078),(1543,1657386792527921249),(1544,26599578080272879938953242),(1545,86441553801710807428620317),(1546,1085494518957400233),(1547,7895990152011029422129),(1548,76473745663680668939780263),(1549,819750800968704143),(1550,9335137998014275797193),(1551,626472622171585122908642083016),(1552,1044962120432033961),(1553,55616491349509745386070151),(1554,1026942225639629000),(1555,76473524289237686672859340),(1556,1504264404458881038),(1557,96723215973969593341706272),(1558,13208413754460270772294),(1559,16616688715106468934918845048620662790),(1561,1139544312227045589),(1562,76473450479742294387597524),(1564,1139543212648243401),(1565,10551929453568162258970),(1566,12483739702),(1568,5050921702712394336472547949453512),(1569,1121520017039089872),(1570,1121523315976634537),(1571,130307229155533),(1572,534855084408654759800486330503),(1574,9187577560622870356153),(1575,1581110),(1576,1121529913046130869),(1577,8966176093294126874824),(1579,9335137998015148269772),(1580,1139544862318485692),(1581,614085967264501865862003212471),(1582,1589806406348177440),(1583,132506990280809),(1584,9335151509363786260680),(1585,34155991790804699544371238),(1586,851278747542053002),(1587,1288047087694594065),(1588,1094503917571096746),(1589,96718234826095207838384153),(1590,1139543212648243404),(1591,133605831123122),(1592,2951812335760220307470),(1593,9335151511563212128460),(1594,1031429878388105249),(1595,9187573055923462873301),(1596,1292595222710714416),(1597,123708816728209),(1598,1445722007819452472),(1599,299615645461891771489036132384),(1600,596758433233301074223644999712),(1601,544755279439118145865691332752),(1602,8892294512816187121750),(1603,1657386792527601681),(1604,102265051635847),(1606,1139540462862344379),(1607,1139539913106628796),(1608,9335169526511208620205),(1609,1589872377649922080),(1610,1117015867454570701),(1611,4169432588352093552672),(1612,851282596369686674),(1614,138550679658550),(1615,1139544860908806301),(1616,1121529911972421813),(1617,76171292834334579537576138),(1619,62476231120297846563851675032787419202),(1621,849303339624973870246088081440),(1622,34155991687204313848217632),(1623,1139543212648267957),(1624,102264380407942),(1625,118211594018951),(1627,1062978719844114637),(1628,71335294236807155986841738),(1633,1121523315305160857),(1634,100957333674372041076719688),(1635,1067478470241165512),(1636,972895731106177177),(1637,1139536064882999453),(1638,225319595993957697289051152398),(1641,255035295351214087569393582094),(1642,16912924726),(1643,1089998117913944265),(1644,1085494518957662409),(1646,9335174022963675136160),(1647,1040450275608436886),(1648,1080963972637270070),(1651,132506990485680),(1652,16926990841650492131713038),(1653,1441249191900151840),(1654,1085495067505336465),(1655,623996742166823858302160109778),(1656,1094504467595583690),(1657,1139544311555875029),(1658,1139544311555596466),(1659,1139544311555612853),(1660,827043987806001474250431717394),(1661,62871706699349633019265160),(1662,9335151508814030446797),(1663,8892357587952868196564),(1665,29319845722916825407619104),(1666,623996742166823858300951838766),(1667,1139544311555645621),(1668,851282595832750218),(1669,183632065593358),(1670,1139544312226742453),(1671,72846340947973834312122568),(1672,127008761258150),(1673,1135043461982617789),(1674,76473524293741835720483018),(1675,76473745654662473696542925),(1676,1612416774937829414),(1677,544759208448090440205664985228),(1678,864777994169081871),(1679,1292595222442418224),(1680,7626800096939443895885715120914528),(1681,1288055334031802390),(1682,2150183023526277184971203076702218),(1684,102266796220470),(1685,9298167906338033598497),(1686,1445681871819456526),(1687,123615100291544634567647238),(1688,117269494144196338226946082),(1689,122407096840658888262115334),(1690,1026944424931295389),(1691,8412728725739174199456),(1692,1139544310817661106),(1693,5132066197314019215469570044534936),(1694,1094503917571219669),(1695,119311374639250),(1696,1044962122311000233),(1697,1085496716772876464),(1698,1058470170870497418),(1699,76472675500278829288685715),(1700,139102986313901),(1701,460561452497207478587918385178),(1702,1121529913046163637),(1703,1085497266528559277),(1704,10551947455322220896270),(1705,8486213898726973644817),(1706,1008893188419747873),(1708,972895730300936330),(1709,571996609764109550677930729494),(1710,1139539913509134509),(1711,65288783476248604570755208),(1712,8966135548799832473746),(1713,1035946125889290374),(1716,8523413684433464967302),(1718,1013428676904624273),(1719,8523422700980582056135),(1720,8855274904080005603375),(1723,1445686270402904102),(1725,127008760782983),(1726,8486511180284925698087),(1727,1121528813870399654),(1729,1008885488952279121),(1731,12617969311018801094687),(1732,62871706577752443885592712),(1733,554660008826812758685718421535),(1734,160949132097932079029763121166),(1735,1085496717980573866),(1736,9150670557278186635437),(1737,26296202859679909463449614),(1738,16912728094),(1739,837768498281513018),(1740,1035914781552861214),(1741,1288055334098952214),(1742,864790096045736000),(1743,9298276039463032791218),(1744,36574286124867380446691360),(1746,8966176092743229816966),(1747,1094503917571063974),(1748,1035945574924869696),(1749,1094503917638443174),(1750,1860043827621675046),(1751,121510397894802),(1752,75263159357832243644145800),(1753,1585329197751664672),(1754,8855473083357954695207),(1755,8892375604000980631728),(1756,888878731603387024313852297264),(1757,3579082722150455705617),(1758,1139543212648366256),(1759,1134986279256858705),(1760,8966153565944704819334),(1761,1008925627905581208),(1762,1139547611231781052),(1763,435806883542358030672054009992),(1764,247615514129579596624601300998),(1765,6457072074813548388382),(1766,72544035498842526474166311),(1767,14027415690),(1768,1026944424327389329),(1770,9335115476167445512380),(1771,1094498969366208720),(1772,13577348635934797389872),(1773,111225640025577860217970735),(1774,8892141388778314014750),(1775,1094498968694874259),(1776,16241639454),(1777,8966144564796388343986),(1778,1139543210836074669),(1779,12483543070),(1780,1139547610761617589),(1781,15704768542),(1784,1094503917571219657),(1786,16175112368),(1787,5030631863957386563715866889134251),(1789,963886882651439303),(1790,9150666051479267508390),(1791,31133049948863736691679246),(1792,9298276032309361516649),(1793,8707921672960638042284),(1794,73450951463264431780536494),(1795,1008893188151312417),(1799,124806650757288),(1800,1026919682631073959),(1801,1089950282312196177),(1802,9150548930945954291766),(1803,13872496542763753201720),(1804,123615100178952994481725446),(1806,1139547609755197624),(1807,123617129618052973334986786),(1809,13208413754460270772262),(1810,4464580488031405129753),(1812,1121521114201645228),(1815,1026919682631098536),(1817,55616380669045303061651592),(1818,1139547611231748280),(1820,1616818657659502606),(1821,9150620988537844391975),(1822,34155733486820580227538966),(1823,1504242962169978911),(1824,12322888959833321889823),(1825,11437373169657520111647),(1826,1008893184392421391),(1828,11806425149670160719904),(1829,11806208974138932191257),(1830,11437247068317056942099),(1831,968367938397724810),(1833,1771099121151472033814),(1834,1094503917570834541),(1835,2398328957001978265617),(1836,16711983320),(1837,8855301948225745174700),(1838,8486213926217247629345),(1840,9150688561780017922200),(1841,1504258906229702670),(1842,10551749296938616569873),(1845,963857187447627791),(1846,5903611203607747166289),(1847,76473598089726430331855014),(1849,1040455773099180175),(1851,1121530463808970936),(1852,1085497267669303441),(1853,64684172933940255078326358),(1854,8412728726285708402833),(1855,1026944420635943057),(1857,65289853522512868277403784),(1858,1657386792259166225),(1859,1094498968627724434),(1860,75264598474125008059506897),(1861,8412728726289198088337),(1862,117570471175457090184601610),(1863,9335137998015349260457),(1864,14362820694),(1867,139102986346675),(1869,9187564041576979857568),(1870,1139543212648267893),(1872,1026944424863801489),(1873,1139547611231649980),(1875,9335137998015013716113),(1877,9187505493131415257245),(1878,9335137999114659856584),(1879,9335174031210683621558),(1881,1360184397399375886),(1882,122406174417886809864421391),(1884,1139544311153205436),(1885,1139543212648169648),(1888,129206173704365),(1889,139104060121269),(1890,76473745663674069051441309),(1891,9335147005214604058805),(1893,128657223270486),(1895,1585388572453380128),(1897,9187505493132220924064),(1898,75264524628598619060306077),(1899,65288746582760457151651976),(1900,1360113478899417105),(1901,2064618),(1902,16913006656),(1903,9150404801458388541468),(1904,1982589),(1905,1135043453593067613),(1906,14206428078128464511811598),(1907,11806208971389213605905),(1909,13208332681419566800943),(1910,9187573052623585460403),(1911,1049431081818857606),(1912,131951059804241),(1913,2064626),(1914,26296534923593984359268377),(1915,626472924513693461712236642456),(1916,8412670170694258139277),(1917,819741997224288271),(1918,1085496717980688557),(1919,10551929449170115747865),(1920,1139547609419391129),(1921,9335174031210079502548),(1922,66497856833787026402918545),(1924,136126905203972540194504757103782497804303),(1927,1089950282311655439),(1928,2398346971401226027025),(1929,1139543212647907409),(1930,9150404794861318774800),(1931,792356585258722879859044245536),(1932,1085481872895901865),(1933,13577312604388260847663),(1934,1080969470195408960),(1935,34156139337732941200875552),(1936,1080949679992332315),(1937,34155733486830477442932768),(1943,31435871654537908059422734),(1944,4316911943906366947368),(1946,16175112400),(1947,1085497268139008167),(1948,963870381855465495),(1951,1825580289944846965891783660290054),(1952,1103507265045233832),(1953,6863008500583537827867),(1954,76472675437228434505547921),(1955,55617266144289887205113992),(1956,76472675473257231524511897),(1957,12027736550505055838214),(1958,9335174031210683146397),(1960,8264983604474263158880),(1961,65288783413198209518993543),(1963,34154552733070276633559054),(1965,1121529912375025817),(1966,113643491624268673533354039),(1967,8154420235271450837128),(1968,16108044400),(1969,16913399920),(1970,564566249851307184059699069068),(1972,1121530463137374361),(1976,71635238106271946609098888),(1977,65288783422209257534333078),(1980,1121529913448792245),(1981,1008911880251736097),(1982,1026919682966642856),(1983,1049464069583937707),(1985,931005871798895159290219675704),(1986,1139535513248047272),(1987,837756396002205711),(1988,15705358438),(1989,8966144558197707735208),(1990,584374196584054767858239045771),(1991,869295894763380881),(1992,138554169868318),(1994,1135009372759752872),(1995,16912613392),(1997,8264843959342521901081),(1999,864774697848676383),(2000,1982650),(2001,711652310518341665),(2002,12483493912),(2003,16241590296),(2004,102266795941942),(2005,98967590600794),(2006,711654513232846881),(2007,1080990361923018823),(2008,9150422813660022513722),(2012,8634085138376321482785),(2014,8855139800492855271457),(2015,75264524430413293931511944),(2016,869298643206905946),(2018,76473450479738993033724076),(2019,1089950282312065105),(2020,8117288054694580748349),(2021,7121285486749087408273),(2022,1058470170803527819),(2025,8855504605810728960144),(2026,564558995374124356240726499467),(2027,837701418608730139),(2030,1360113478899417119),(2031,138552827338838),(2032,7121285486749087408281),(2033,8855401009271242760281),(2035,1504255606821888014),(2036,1067478468093370536),(2037,8560262142083443261511),(2038,128655343943704),(2039,12483428368),(2040,711652313672663073),(2041,9150666047630171045977),(2042,86447125038232174110588975),(2043,9297870667660967288857),(2044,12322934004626560786446),(2047,15436562534),(2049,9150593984536695742522),(2050,128657894359136),(2051,13208765039629923311714),(2053,864778000075071521),(2054,37222603098597377640259602120770150536),(2055,7084387477404552478753),(2058,128655745876027),(2059,12886425664),(2060,16107651184),(2061,16107626608),(2063,68915413320603656676008073),(2064,111230030661435568656228406),(2065,56825306493165181198278796),(2066,8486367051903113371681),(2067,58034269170230913495998497),(2068,9187564043226314383574),(2070,16643981371),(2071,16644522104),(2072,1010189298781447905145468289090),(2073,62870636635067122243977356),(2074,74962367019223544285446278),(2075,14832722058),(2076,1013430876934234265),(2077,972895731106586825),(2078,14362599510),(2079,1058448728246075526),(2080,1139543212648317132),(2083,4665429632826924035383116312084502),(2084,118761685377159),(2086,864777996384026657),(2088,711654509071835169),(2090,571996609764109550677863374870),(2095,1008911880251195425),(2096,1085466478122246234),(2097,1581102),(2098,74962293182703810289180872),(2099,1085496717645291693),(2104,11437526317883373985814),(2107,71335294236807155785498762),(2108,131947905630289),(2110,8412683683695116361863),(2112,1916987),(2113,16926990787607296603275286),(2116,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28f64d78c8501a1 0x24ac5288f1b09ee 0x26a473f80ab134a 0x26ba567d03d11b2) (w 0x16a44d2869b0bee 0x15ec16a89a90b5e 0x26cc57486fe8bef 0x2b3c43a85f78bee)) (q (w 0x286c5198b33100e 0x22c0ec87850f0e 0x9340ba88d905aa 0x5c42bd81b112f2) (w 0x1d2c34687490db6 0x19ac41781690366 0x169c4da87c50086 0x3a4481e83e70852))) (q (q (w 0x201c42685f6959f 0x286c56545f78af6 0x5c40ba88750bee 0x6cc3a486db0e96) (w 0x10c335882f02d2 0x26d481e83e70f8a 0x17de74884290b4e 0x17dc06484ab198d)) (q (w 0x6c40d9874b159e 0x20bc0b48171020e 0x10c33585a7136a 0x3a441f387c51352) (w 0x6c47b887888087 0xdc41e945f7820a 0x284c068466b8e12 0x6c43c482e10d42)))) (q (q (q (w 0x296a170c9a9020a 0x16c43c289b315d2 0x5a4086815b03ae 0x1b6c2ac866b05c2) (w 0x15ec0ba82d51352 0xc045748a2c82b7 0x180c06885a91022 0x172c49881b50bde)) (q (w 0xb544d4815b0e92 0x25e44d287c50082 0x268c46c86b50af6 0x3a44021903d07ce) (w 0x5aa0adc9a91cfe 0x75c045810d0bee 0xb860ba82d503b2 0x6c42acc02f02d5))) (q (q (w 0x1a8602080d1019e 0x2ac384cc17135d 0x26a408385f70fae 0xdc473d482f8082) (w 0x1d2441781730396 0x1a8427b86050b96 0x25e402082d50602 0x5cc01785f6905f)) (q (w 0x20bc225839902e2 0x1f24403871b136a 0xb540ad82e11436 0x40f41f389a311b2) (w 0x3a443e280410086 0x25e44d48e7f134a 0xbc736883282b7 0x22c73642e1821a))))) (q (q (q (q (w 0x286c55681d90c0a 0xe6422587c90fa2 0x26d42e882e102e2 0xb540d881b30e96) (w 0x1f1402089a302ea 0x43450f844a85c3 0xb840b9816b0732 0x1f14020817505aa)) (q (w 0x26d45568ac285c3 0x19ac22587470fa2 0x15ec4bc82d50732 0x26d40da874a8bef) (w 0x286c27b88cf0192 0x43401781d7181a 0x268c0ba88d905aa 0x1f14020903d07ce))) (q (q (w 0x26a473f89a51d22 0x1faa417c57b02b6 0x17dc41781690366 0xf9c4d188d905c2) (w 0x1f140208043207a 0x26a473f89a51d22 0x1c22170c15b12f2 0x1e2406882af0fae)) (q (w 0x26a408381050362 0xabe18087c50082 0x5a433587470d69 0x1f1402089a3105e) (w 0x25e40ad82e1055e 0x17de74883e70086 0x6d42e8874b1369 0xbc27b80c71066)))) (q (q (q (w 0x17dc0b586a1021a 0x56c1708301055e 0x5d446c82d512f2 0x10c81e83e71346) (w 0x269474887c50082 0x3a4421489a91cfe 0x56e3e48a748087 0x39fa0dac4110819)) (q (w 0x86402142af9352 0x2f605e8f6485c3 0x1d543d887170685 0x111c1ad82cb080e) (w 0x50c50d80d30f92 0xbc0ed8bdb1646 0x5cc0b58399021a 0x251c16a8901134e))) (q (q (w 0x25e414181a707aa 0x22c46c8e910852 0x7642e089a287cf 0xc347918a851436) (w 0x26cc27b87d7135e 0xf3c14c80d11256 0x5c403e80a70732 0xb544d48143048a)) (q (w 0x2364748842912f2 0xf9c08081070116 0x86415789a5008e 0x34425b8ef8881b) (w 0x46c2e08f3e8823 0xbc450d8d9b03b2 0xc345428a471e46 0x104427b87d7135e)))))) (q (q (q (q (q (w 0xf3c14c82a11366 0xcc49581710732 0x103400d80ab005e 0x263c48083e7020e) (w 0xf544a382d51352 0xabc4d28219034e 0x3a442148979008e 0x1f721f3c08b11b2)) (q (w 0x1bfc3e48549004e 0x16a44d98ae90896 0x172c4d78c8502c6 0x13dc27e850309f2) (w 0x204442b86070c06 0x263c48089a700a6 0x269410c82d51352 0x10a44bc824d055e))) (q (q (w 0x58e2bd82e11d22 0x12c40b481070b65 0x2f435f440d8542 0x86420682a502ca) (w 0xf3c7df4411808e 0xc0418689af0822 0xbc018892b02c6 0x11c15789a90156)) (q (w 0xb84748842912f2 0x144c06844118116 0x41c3eb4513810a 0x29222a4c219017a) (w 0x19242068701021a 0x26cc57485490d7e 0xb544d485130b52 0x10a402382af0432)))) (q (q (q (w 0x15ec04582e11d22 0x351a206c8d907ce 0x20444da86030b96 0x24ac18680530e62) (w 0x24044d386ff0866 0x7122a4c2d5131e 0x111c30183f10b96 0x215c42a87d3155a)) (q (w 0x4044d98ae90a92 0x18404282450b52 0x269410c82d51352 0x3a442148979055e) (w 0x10442bd808b05c2 0x10344d788d907ce 0x29c724892a8a93 0x20441f882450fa6))) (q (q (w 0x2f452881c70202 0x152406884f71262 0xb544d4840d135e 0x11c15789a50432) (w 0xb84748842912f2 0x23641f384110af6 0xc7c0b1892a814f 0x22c1f380a70602)) (q (w 0xb546d940a791b2 0x14a05ec2af134a 0x2f440881638146 0xb544c78901134e) (w 0x2364748842912f2 0x2f618f892b0602 0xb5453a871315d1 0xe6432483e792f2))))) (q (q (q (q (w 0xb541868a750d5e 0x554152440d92f2 0x12b4251826d0076 0x41c0808477048a) (w 0xd943638bec84db 0xe041c180570046 0x26cc60681db149e 0xe641e7810d088e)) (q (w 0x43c136817302d6 0xb544d4898f081a 0x29a43e983d5128e 0x202c59988110f82) (w 0x10a44bc84f714a2 0x3f24223426d9d22 0x16a423b8ae9020e 0x1f4c13689310956))) (q (q (w 0x1f40428a511022 0x2f406780c709ee 0x269410c82d51352 0x10a44bc8047055e) (w 0x29c46c82e11d22 0x7145748a28817b 0xb544d489310b52 0x366c316426d92f2)) (q (w 0x9b40b5810d081b 0x41c40887d314d2 0x33c27b87d714a2 0x2f44d78c850a26) (w 0x269410c82d51352 0x25e4023824d055e 0x23641708e910852 0xd6c61740bd814e)))) (q (q (q (w 0xe041c1802300ae 0x204453487c103b6 0x7142e586051066 0x112c22383f10596) (w 0x64c3ad903084db 0x1814011805701be 0x76c0eb83810706 0x1f4450d87b9155a)) (q (w 0x162427b826d0f92 0x4344d980cf0b1a 0x5ac1cc83cf0532 0x263c48089a702e6) (w 0x69c1ea894705aa 0xa0c15789a50432 0x3a442148979008e 0x15ec05388d905c2))) (q (q (w 0x128c01d4411817a 0x1f4042824508ee 0x55414c8293018e 0x40408380470432) (w 0xa940428bac8077 0x286c6cd42a5818e 0xa7449583e70f92 0x50c01a82a5063e)) (q (w 0x26bc01d8171021a 0x86416a89a90fae 0x23640238e910852 0x41c05e857b014e) (w 0x12da01dc4110202 0x91423b8037806e 0xa7403e808502e2 0xec06780c90532))))))) (q (q (q (q (q (q (w 0x15ec20881070202 0x8644d480a7017a 0x3a4201dd03d008e 0xe6479140478866) (w 0x24c44d78171014f 0x11dc02480c90fae 0x10a403a897909b2 0x172c55581430566)) (q (w 0x7040e381070202 0x269416a89a90106 0x3a4401d81b5207a 0xabc02380431256) (w 0x4ac06740bd8432 0x172c2bd89310c06 0x75c39081928257 0x1f2404b809d1436))) (q (q (w 0x33a122c44b1646 0x26c412283010ede 0x43407783710dae 0x2ba4095816b1abe) (w 0x26a44c789011b62 0x26940d383d505aa 0x172c495903d11b2 0x25e406981c509ce)) (q (w 0x1f455583470852 0x10c3c481050382 0xec0da8219055e 0x3be02380bd1d22) (w 0x15441bc815d01ed 0x3bc02484770ab6 0x139c03e8aab068e 0x1e2408281c50382)))) (q (q (q (w 0xec0da89a9017a 0x2f610c80431d22 0x1f4c225830704d9 0x1a22077c6051022) (w 0x3bc27b80cf0602 0x269c1cc83c312f2 0x251c16a898f1202 0x434495903d11b2)) (q (w 0x10404187890b96 0x10c0e081c5017a 0xec0da8219008e 0x3be15789a51d22) (w 0x10a44bc8ae90255 0x1e246d880ef1abe 0x7140e084e70106 0x6d44d282d51352))) (q (q (w 0xabc0218e910076 0x3be05e80410432 0x1f842e58e3d135d 0x4143c48083038e) (w 0xb544d4810d01de 0x6d481e88d9134a 0x10c4958e910076 0x3be10c82af008e)) (q (w 0x5c44d780a712f1 0x172c49887d7064a 0x20c0e380c9018e 0x26a408381050f12) (w 0x25e2053c21905aa 0xe643c483c30256 0x7040b4816b0106 0x10407780a7038a))))) (q (q (q (q (w 0x269416a89a9017a 0x24ac748803b036a 0x86415780470086 0x1cb47ef83428087) (w 0xa143aa84070f62 0x111c1c083830596 0x36c44bc8ae90896 0x2e43c4842906ae)) (q (w 0x7140e084e70106 0x34c0808ab90f92 0x1f140a187851436 0x269c086802f03b6) (w 0xf544a382d51202 0x40f446c8219034e 0x22c748803b036a 0x1ccc20340478086))) (q (q (w 0x111c38082cb0516 0x20243e98a330896 0x25e43018da11022 0xf0c2bd83991366) (w 0x5ac0b483571b62 0x139c04180b90f12 0x269c0e281c10b96 0x69c1ea82d51202)) (q (w 0x6d415789a50432 0x11c0218e910076 0x13dc2818a3c808f 0x7642e384f0814f) (w 0x201c05cca69160e 0x2f616a86051022 0xc3406887d7135d 0x181440880530602)))) (q (q (q (w 0x104055892b014e 0x26a44c78901134e 0x762069c08b05aa 0x204453481db1192) (w 0x263c4808605017a 0x3a441ea894705aa 0x2fc02482fe817b 0x2f428180a7135e)) (q (w 0x25e40698aab00a2 0x20c0e385cb0852 0x41c08081050f12 0x10c04582e1008e) (w 0xec0da903d11b2 0x69c10c82af134a 0xdd201dce911352 0x18f4386404386da))) (q (q (w 0x9341288334808f 0x2f61e28f78814f 0xc3453a80a31a59 0x13d47a584f0817f) (w 0x366c33d87e30242 0xc3405180bf004e 0x2a2a069cb071436 0x40f473540ef861a)) (q (w 0x5e4746412b9256 0x240446c83c103b2 0x10d44a382d5131e 0xec45b83ff0eaa) (w 0xe6c3d5889715de 0xbcc58283a30742 0x3a444bc830d1eae 0x18cc16a8901134e)))))) (q (q (q (q (q (w 0x10a4495894704c6 0x7a0dac12b1d22 0x25e47ab8b050a0e 0x269c74888d90852) (w 0x1db416a898f1202 0xc3c17987ab15de 0x251c13181b510ea 0x3a4421a812b1256)) (q (w 0xec6a888b6803f 0x2c8c3e4813d1436 0x26b47578ae914ea 0x26ac16a89a30e4a) (w 0xc3481e88d9003e 0x26d44958a0d12f2 0x236449580a30b4e 0x1c844d1403ba07a))) (q (q (w 0xee01d812b9362 0x1aaa0dac50d0c09 0x23e432482a71caa 0x1f2412c8a470c82) (w 0x26cc5748b5d1eae 0x1c944d6861b1d5e 0x251c2d389b51346 0x210443a801f1356)) (q (w 0x269c01d845700a6 0x24044c7903d11b2 0x24ac16a8979061a 0x301200fc12b141a) (w 0x3a84562803b8b5a 0x9b61ad8756848b 0x1782152c7251345 0x7a157c2510dde)))) (q (q (q (w 0x36da00fce910866 0xace56285e30cb6 0x1c52170c28b1049 0x87439d42ff8b52) (w 0xc043248a38863f 0x38621a3c6bd0d72 0xd5e0ec81db0242 0x21d44d28ab116b9)) (q (w 0x172c27b87d71756 0x26a416a874b068e 0x2ba43338e3486eb 0x4ac00f89af0732) (w 0x2ba41ba4379941a 0x371436d86e71366 0x251c209869d115e 0x25e4095801f135e))) (q (q (w 0x3a44219892b141a 0xa9615289ac8783 0x2ba41ba83c58d22 0x1b6c37086e71366) (w 0x4ac00f89af128e 0x10cc4958a0d12f2 0x3cc29b43759d22 0xf143a343e78aa2)) (q (w 0xdd600f89af06ea 0x153c35d8b311d59 0x38d458786d70532 0xa921e2c6e10cce) (w 0x104614c82a59b7a 0x321422b84271345 0x7c4d78411054a 0x24ac21a88d90256))))) (q (q (q (q (w 0x1e2420a88b70866 0xdd41e08e91081e 0x9544d542a5941a 0x26cc15286490cba) (w 0xde422387cd078a 0xfc420783e30f12 0x10cc49583c106ea 0x251c16a8a0d12f2)) (q (w 0x4ac00f89af1352 0x36b200fc7691d22 0x378a095c7c90c2e 0x956521861b0946) (w 0x1d2a152d0211285 0x2d7c4a843758d22 0x33e43fa437992b2 0x3742b184670a56))) (q (q (w 0x1ca43938b0715b6 0x3762408607100e 0xf06269813d1645 0x10460cc819b101d) (w 0x25ea213ca1f088d 0xe944ae4457a0a2 0x6444b7446792e6 0x3e7c4be450d9382)) (q (w 0x92c34e8b2c8a57 0x169e18682ee8a93 0x1a0c0398a810989 0x16b63488b611f8a) (w 0x1a1a2d9c7611e35 0x1f241538b071a16 0xfc472485d19e22 0xb6434245e18e96)))) (q (q (q (w 0x88c41845f78e96 0xf6c5a7463d883e 0x191c224466b9522 0x19ac1ec83e10c8f) (w 0x18404443d98146 0xf6618683d88cf7 0x24ea350c4d719f5 0x16cc72446b58866)) (q (w 0xd561aa83ee8b67 0x2a6a28ecbe50a39 0x2eca363cebb053a 0x11ac83e4709843a) (w 0x20143908faa8e1b 0x236c79c87668e2b 0x16f4278473190ee 0x3f1c39dc6050e67))) (q (q (w 0x14c40847618e42 0x1d9e051830d17f6 0x1b6c2188847068d 0x103c6f48747140e) (w 0x1b1c75d8329100a 0x1fcc40887610f6e 0x245c7d0872b00a6 0x28c39089e5133a)) (q (w 0x1d86779871f0d22 0x1d843b4c4290779 0x171c61447619f42 0x201c5348b0703b2) (w 0x1d845008bfb1022 0x222a3b0c0a30e42 0x6a42a080fd18d6 0x1402f80550b92)))))))) (q (q (q (q (q (q (q (w 0x90c3ce8771055a 0xfec16382870eaa 0x1df43e484490896 0xbcc3c18a1b1006) (w 0x3e841ea8d5100a6 0x267448b871f0ce6 0x7a40be872b13ca 0x354453c8721118a)) (q (w 0x7a42e58a010146 0x1c8477985eb118a 0x3f6051819680ab 0x2a420d4c3a31b19) (w 0x384c02a84f10b8e 0x22945f7803b0c1a 0x378402987f30352 0x157c50080fd0caa))) (q (q (w 0x245c38f8fa108d6 0x3bcc4f389e5133a 0x15639081110e56 0x195450d872f1bc1) (w 0x28047d38c6b0f92 0x11dc5768d170b5e 0x183445585a5118a 0x279c38f8055158a)) (q (w 0x255c39081111de6 0x1ad44e18fa10862 0x333446240559f42 0x17ac1148de11706) (w 0x183430a8aa50abe 0x279c5f781111386 0x43c78782a708d6 0xec7d0871f0572)))) (q (q (q (w 0xa3403d40fd9de6 0x2d405b844b0d5a 0x12fc3b687c9106e 0x3c443d58a470976) (w 0x283c1de82f1156e 0x13dc28a8a010856 0x245c3398f0f01fa 0x220408889c313ca)) (q (w 0xae408782a70076 0x2a4207ecfa10e3e 0x12fc03d42878122 0x2adc05a86ad0976) (w 0x3c444f289171c26 0x1f243d5876d1102 0x3c3c1788a47106e 0x3c3c03c84f080f7))) (q (q (w 0x384c44089e5122e 0x3e8434384b90d6a 0x3e8205ac71f0ce6 0x10d47fa428d8866) (w 0x2104534828d021e 0xef405a868d0d5a 0x384c2f588c51f42 0xee779803b1402)) (q (w 0x12fe2f5821d0c25 0x1ec52383b10a51 0x1541de43b185e2 0xed43898a068a53) (w 0x21043e98a750732 0xa9c05a868d0d5a 0x270c38f86730762 0x2d6787872b0222))))) (q (q (q (q (w 0x255c52387c91dcd 0xa9c07e82f100f6 0x3c3c05a88a50076 0x23146e884ad1102) (w 0x17ac2f18ac51262 0x270c4f3871f0ce6 0xef439581111de6 0xee29484f71402)) (q (w 0x1c2453482131fe9 0x2fbc23b88410c22 0x178434686970d5a 0x914440885f1e1e) (w 0x44477989e70e3e 0x1ee27b8a010e56 0x10c46f081a912ad 0x3c3c05a88c5041e))) (q (q (w 0x3e8425584ad0a2e 0x13dc39581111de6 0x148434b85e0816b 0x1c7c77988811e1e) (w 0x19da07ec4f71402 0x245c05180530fe6 0x83e08889e5133a 0x83c2d285f111d1)) (q (w 0x3e9c05a80fd1ba2 0x3bcc4f38ee100f6 0x13dc500872b0222 0xee1de85290076) (w 0x3c3c1f885d10891 0x145428d8a171102 0x1a4439589e709ee 0xec02a8ef30e3e)))) (q (q (q (w 0x3e842148111077a 0x2a2201dcfa10d6a 0x2aca02ac3a5159a 0x1b1c46284f70ba6) (w 0x1d2c40283f1082a 0x3bcc7d08691162e 0xec4e989c30e3e 0x1ee146810f0e56)) (q (w 0x280401d850313a5 0x1a443568a00816b 0x3f638f8ef30d1a 0x1c7c7798caf00f5) (w 0x1e043a5407b816a 0x210430280fd0ba6 0x270c7798fa11022 0x7dc146810f0e56))) (q (q (w 0x1ec01d89d30eea 0x1cac3ba81f702c6 0x267448b828d021e 0x1da401d89d313ca) (w 0x1d844e1407b9f42 0x43c2e5803b13a6 0x10cc7d0819700f6 0x1c5201dc1111f42)) (q (w 0x3bcc7d0840f0826 0x2d60f78ce880f7 0x2c1207ecdbd1381 0x2d2088caa106fa) (w 0x12cc5c640b58746 0x26da0b6c16902da 0x3e9c0cbc877048a 0x3bcc0f781f3209a)))))) (q (q (q (q (q (w 0x13ec260420f9376 0x1b60368dce8427 0x1a3434886ad1381 0x3bcc27884b90d0e) (w 0xdf601d87210e3e 0xec6281830d0aa5 0xcea1dac5031499 0xe941a345158c96)) (q (w 0x15066f489c50a53 0x115c82685eb136d 0xa347ee810e8b4b 0x174615386551bc2) (w 0x16a430185cb191d 0x91438989b70af6 0x31ac1d28fa7138a 0x26ec38f8ef30896))) (q (q (w 0xa34087803b0e42 0x1eac5568815077a 0x26da2e9ca470f92 0x78c22b904d1062) (w 0x21041be46779376 0x28c28180530fe6 0x1c8448289911372 0x3784146810f0076)) (q (w 0x174440a83bd0caa 0x3bcc32a86770ba6 0x1c844e083391cb6 0xa3419a829d0076) (w 0x6a219ac301102a 0x9142e8cfa70146 0x43c4dd8335136e 0x19dc18083bd1bc2)))) (q (q (q (w 0xec3908ef30caa 0xcd614688150672 0x40dc009862106a9 0x352476087470d0a) (w 0x3e8419a82b50d32 0x1c844a4871f1de6 0x1f5c2a043358076 0x11da19cc9bb20c2)) (q (w 0x1b1c2af833320ce 0x2eac30289b686ab 0x14c408835509ee 0x26ec38f8ef30146) (w 0x1c8448289911372 0x3784146810f0076 0xc0440a83bd0caa 0x156c36d83390b96))) (q (q (w 0xcd4348874b18b2 0x1c7c7798fa10cee 0x252440a83bd0caa 0x13c219ac03b0e42) (w 0x21dc27b84b90122 0x1a4483086c70d0e 0xec390871f1de6 0x19546f0828d021e)) (q (w 0x1fa402f84c08673 0x9c71f84fb017e 0x27041098e3e86ab 0xdf4322833908f2) (w 0x98c153805d137a 0x2c145a781d90fd2 0x1c7c33980a3004e 0xa3408789051322))))) (q (q (q (q (w 0xa7420789491bc2 0x2c1c50d807b0522 0x11243e78b330f92 0x3e84779841520a2) (w 0xc0432a803b0e42 0x20541de833507e2 0x84e0488b26804f 0xba43438067206d)) (q (w 0xba615a8699162e 0x37a4377869705fd 0xba438a42ff878e 0x3bc7d382ff00f6) (w 0x37840138dbd1382 0xa3408782630caa 0x26ec4a48815077a 0x3bcc38f803b0e42))) (q (q (w 0x38e477542e99f42 0xe1436482630146 0xf3c54e89a31e72 0xc340778fa705d2) (w 0x378438f8dbd1382 0x9c40a83bd0caa 0x2524146810f04c6 0x3be779803b0e42)) (q (w 0xba608983a30705 0x29a4179844303b5 0x1b2431b88230eca 0xbfe13183850706) (w 0x3ce419ac5a30aed 0x3e9c05182ff021a 0x3784077864905d2 0x98c40a83bd0caa)))) (q (q (q (w 0x1c844a4828d021e 0xcd47d340ef8076 0x37840868f390226 0xec39089490caa) (w 0x26dc8268d9a85d3 0xa34087803b0e42 0x2bbc40a86551bc2 0xbfe17480ef0f7e)) (q (w 0xbfa19ac1f30951 0x21dc77989bb048a 0x1efc57782e9066a 0x378440a83bd01de) (w 0x1c84146810f0caa 0x7bc6cd42ff8076 0x2bbc17482ff1f4e 0x19546f080ef0f7e))) (q (q (w 0xa340878815077a 0xa346cd810e81df 0x2702174c6551bc2 0x1d2c49a868d1bb6) (w 0x41342d28415136e 0x2ccc57782e908ae 0x3e841c187bd0f7e 0x19544dd871f1de6)) (q (w 0xa340878263004e 0x252440a83bd074a 0x65a174c03b0e42 0xbfe4dd81f3209a) (w 0xc2c0488ac91675 0x192432580fc866b 0x16242688f0881fb 0x2d947ab8cad0b1a))))))) (q (q (q (q (q (q (w 0x3a9c4e0830d18fe 0x26444dc8361136e 0xcd443b810d120a 0xbfc07e8263074a) (w 0xba479c81131f4e 0x18cc30f80ef138a 0xa34087871f1de6 0x20541de86551bc2)) (q (w 0x9c01d87211292 0x240c70c8a8c81df 0x176c1ab85df013a 0x10542508a1b1172) (w 0x29d42a98cad0f92 0xc3448289911372 0x2c7438a42e98a86 0xe947d389c51986))) (q (q (w 0x172c58b82e90746 0x43c38f8ef31f42 0x41341de8de1051a 0xec39088150caa) (w 0x128424142e98af6 0x1abc1cd83a50742 0x1f4c599844b1c92 0xba430288111016)) (q (w 0xef418689bd120a 0x1954826828d021e 0x152c01d8721102a 0x26444dc904d0a06) (w 0xc3432a8de1120a 0xa340878815077a 0xec390894901de 0x1cc42d08cd685d3)))) (q (q (q (w 0xdf42f082a7158a 0x1fcc42086ad0d1a 0x91443b809100a6 0x26444dc89bb1de6) (w 0x1c7c32a8de1120a 0x43c40a83bd061a 0x26dc07789bd051a 0x174401d872105d2)) (q (w 0xc344a486551bc2 0xa340878815077a 0x3e9a17fc03b0e42 0x141c0d48877048a) (w 0x26ec77982ff0146 0xef418686551bc2 0x2524146810f102a 0xec39082e9136e))) (q (q (w 0x3e9c750887685ff 0x3bcc0f781f30b4a 0xef432a8de11376 0x1c8417489b7102a) (w 0x28c08742e98076 0xba617482fe8673 0x4224747807b1ba9 0xba44e086911d76)) (q (w 0x1c7c77980ef137a 0x9c01d87211376 0x3a3c30f8a7281df 0x3aec8448dd500f6) (w 0x26ec38f8ef30d22 0x9e013803b0e42 0x1f2458383550ce9 0x1c7c339830d0896))))) (q (q (q (q (w 0x19546f089051322 0x9c4e080ef08f2 0x20541de803b0e42 0x378203dc28d021e) (w 0x20541de8655041e 0x21da107c03b0e42 0x141c0cb42e9848a 0x14c3f986750a06)) (q (w 0x26e44dd8ef30146 0x19546f089051322 0x270418680ef08f2 0x3e9c146810f004e) (w 0xef4107807b0746 0xec3908949102a 0x1b12013cfa10862 0x34201dc82310ae))) (q (q (w 0x77c5e4407b844a 0x24c432b40ef824a 0x23740f7852a832f 0x22920efd00b1136) (w 0xa36454820f8e2e 0x34d463d82211da5 0xd567f189d085ff 0x366c1becb111c7d)) (q (w 0x2a0c0cd85f8877b 0x238a221c1e31ef6 0x31d44e544838146 0x3bc46c189d08953) (w 0x14ae25686b089f7 0x3622a0ce591d15 0xce22a5c2531d12 0x154e0ec83398866)))) (q (q (q (w 0xb422afc50709e5 0x24c43645d1893a 0x176e08c85668ba7 0x28dc53a45e18b06) (w 0x18862c08a528bf3 0x3d5a32acd7714e9 0x19e453746578146 0x180a33cc30d1bb6)) (q (w 0x1ac62e586858b02 0x366a35ac5810c0d 0x24466946c58226 0x91443e46c98616) (w 0x32c020822e8ddf 0x31e463340cd819a 0x115c2134709862e 0x3fa2213c8db12f6))) (q (q (w 0x24c44147158c5e 0x1c8680a895c8e2f 0x2c6a395cbc11239 0xf2422d472f8862) (w 0x79c43847318656 0x13e02788b511aa 0x11a6589872508d1 0x41343b0c7251f71)) (q (w 0x1da658d85fb086a 0x7bc0f986ef1141 0x277c58d843511ca 0x1bbe3b4803f130a) (w 0x7ec0ff82e90379 0x1db64bd89bb1172 0x1db420a84350ced 0x1da401f86ef0e4a)))))) (q (q (q (q (q (w 0x19de58d84291636 0x2852377c4291635 0x1b84369476d88e2 0x89611287308edf) (w 0x452398c471184d 0x11cc67e411583ca 0x6a60f781a88eeb 0x65a19ac1f30669)) (q (w 0x3cd45c941979bea 0x1e2657b8dd48f03 0x41923dbc46d1881 0x93c49e47c588d6) (w 0x1fa623989368fc3 0x1b22170c62505c1 0x11b402546c983e6 0x1fae34d874a8097))) (q (q (w 0x1c2228ec46d0a39 0x8643fb47098a0e 0x1d9e0fb87668fef 0x472402c3d911dd) (w 0x11bc386411d8dee 0x1ede23a87b68e1b 0x1dfa239c4730f89 0x39644c4477f83e6)) (q (w 0x12e28c804a8f8b 0x1c2228cc4710a39 0x93c1e2451d83e6 0xf1633b8eda849f) (w 0x191e048830b0c8d 0x19de2b28f310dfd 0x1c261e483c30021 0x50a40ac4d70c19)))) (q (q (q (w 0x35c3a640e381c6 0x5341c0835d0a9a 0x161c08c83ab16aa 0x21343ff87c10ef2) (w 0x32ac2b2474d95b6 0x20be21a8b1a904b 0x383a419c5811b41 0xfba423c413081e)) (q (w 0x37141f384e50d46 0x187432c88470e92 0x2c043708b0f178a 0x2c6c2b08edb0e3e) (w 0x21d62bd89fd10bf 0x361c3ff8a690819 0x1cbc4758959024a 0x149c58d882f078a))) (q (q (w 0x20bc6f5488190ea 0x1d242728dc49117 0x198432f884708ee 0x3413d48a18dc2) (w 0x1294160824f0c8a 0x11dc2198a970d46 0x37141f384e507de 0x1b842b0872f0e92)) (q (w 0x187442f854f1142 0x3b6c58d8b0115f6 0x111c17d46a38e3e 0x4f42b287ff0fa6) (w 0x1a8c1f88847079e 0x153c4508e350732 0x2c0442f8afb0c3a 0x1c7c29388751102))))) (q (q (q (q (w 0x158476d83c50e5e 0x1a8e58d86ef105e 0x3b6c3518a9f13f9 0x1cd40ed46a38e3e) (w 0x217e5b588d08e6b 0x111c250835b05c1 0x28cc3e486fd0dfe 0x286c1188303061a)) (q (w 0xb3c5918d930f0a 0x21d609280a31b36 0x2fb2133c12504cd 0x21841fd80570046) (w 0x111c5e48c3b1c86 0x22063e98a690f82 0xd6c1658285080d 0x1f2422382cb8896))) (q (q (w 0x30048418c3b1436 0x1d0443a48a5824a 0x364c131825b0606 0x43c05182cf1646) (w 0xf14452818b0866 0x2c6c1ea8edb0e5a 0x1a8c37782fb074a 0x7f44178deb024a)) (q (w 0x1c944ee890f0e5e 0x12ec29685c89157 0x1ecc42c83430baa 0xa143c882430cee) (w 0x111c22583fb07fe 0x1ffc40188570f92 0x220460090831436 0x2664455817d1826)))) (q (q (q (w 0x1b0c392890f13ba 0x2c6c1ea83c50e3e 0x1a8c37782fb074a 0x7f44178deb024a) (w 0x21d413544bb8e5e 0xc07085690902 0x1e642be86df0686 0x1e3433b88490f66)) (q (w 0x112c142875d0f22 0xfec1ff8a1b0f92 0x109c60090831876 0x69c4dc8905024a) (w 0x264444088570ffe 0x116417440e1874a 0xfec22387c91436 0x160444c803f0eae))) (q (q (w 0x4943a086771742 0x1ffc4dc89051376 0xe944c8888110ae 0xba638f86c307aa) (w 0x2db404f83fb1691 0x4941d282e917b6 0xba64dc8991120a 0x109e58d83070c59)) (q (w 0x2f222e4c6ef05f6 0x1f245f68a1b013e 0x9041ff844716da 0x2c8a2eac179024a) (w 0x19de1d281250672 0x175433b85c905d1 0x1b0c070817702f2 0x3b6c39683c50e3e))))))))) (q (q (q (q (q (q (q (q (w 0x7f41d28b1b07aa 0x1a8c37782fb0e5e 0x12ec4c8882f1bd6 0xc0c06f874081c3) (w 0x96c5918d9310ea 0x43c05182cf04c6 0xf1407088a50866 0x2c6c1ea8edb0e5a)) (q (w 0x1a8c37782fb074a 0x7f44178deb024a 0x12ec4dc89050e5e 0xb8453a862c81c3) (w 0x1b7c58d863308ca 0x1d7436a88490c3a 0x1c0437f828b0db6 0x3b6c39686c3109a))) (q (q (w 0x5de1e2844b0e3e 0x43c0bcc4331635 0x1b0c3ab837f05da 0x76408d84270e3e) (w 0x5dc50d87b903ae 0x111c22583fb07fe 0xce458d4177878a 0x5dc3e48a1b03b2)) (q (w 0x1c944dc4177878a 0x42040fe817713ba 0xc13541778e5e 0xb843ab879914ea) (w 0xa2c1fd83ff0f1a 0x111c22586250942 0x2ae43e486fd0702 0x420c3c28a1b1466)))) (q (q (q (w 0xf142a9400383ae 0x2ce41bf426b9636 0xb843ab878d14ea 0x48431284a10516) (w 0x112c00186fd0236 0xe22383ff07f6 0x420c544811b0685 0x21143d88791050a)) (q (w 0x18a42a286df1086 0x112c1fd83ff0006 0x28cc55c87c9088e 0x18cc13587851436) (w 0x1cb41e2871f0d86 0xf5439781fd1db6 0x18b2001c1771636 0x24c18c417784c6))) (q (q (w 0x1efc57781d90146 0x1d5c3d781771512 0x1894145864b0f1e 0x112c37e83fb07fe) (w 0x1b0c3e4884d088e 0x2c6c1ea81fd078a 0x187436a86db1f12 0x9ae38f872f0006)) (q (w 0x46c1358a1b0aa5 0x1cbc0fe8b1b078a 0x9ac0bb908284d7 0x2c6c0fe80031f12) (w 0x2412001c72f078a 0xe001890f0e4a 0x5de39783a503f9 0xe0bb80031115))))) (q (q (q (q (w 0x9ae46087251171 0x4240a8815f0ae9 0x19401681c70392 0xb43a54151847e) (w 0x54400982c105b6 0x1b643748a7107de 0x38400f8d390dae 0x3b6c20a84330e5e)) (q (w 0x1d220a8cb1b0e3e 0xa16365815f805a 0x21f4143c30b050d 0x71c0e481090432) (w 0x1941428cf5005a 0x209c0cd83ef054e 0x10cc08781510a6a 0x38400f8d39078a))) (q (q (w 0x2c6c20a871f0e5e 0x12c43e41099db6 0x4423b8b3b0912 0x27ec34d87c90af6) (w 0x7647b08a1b103e 0x243c39680a3100a 0x1d24374874b13ba 0x1c7c58d826b082a)) (q (w 0x34e41e28433021e 0x1c7c070801f15f6 0x3b6c58d872f02ee 0x37ac13587250212) (w 0x7c0168003105e 0x12e397871f01c2 0x2ae43e482cb0701 0x75c84187851436)))) (q (q (q (w 0x2f9a084c1131532 0x2cec7b08877161a 0xc040bc810f100a 0x154c50d87c90896) (w 0x38400f8afb1a72 0x26e408481bd0e3e 0x2c6c1ea804b120a 0x1cbc0fe882f1bd6)) (q (w 0x3b6c39681770006 0xa1c43b4179878a 0x19401681c70432 0xfbc29a82a7120e) (w 0x10cc55f8151021e 0x26e408481bd02f2 0x9ac20a804b120a 0x2c6c0fe8deb07aa))) (q (q (w 0xf140bb8003105e 0x38400f8edb0e5a 0x2dfa001c71f0e5e 0x1bbc17d404b8db6) (w 0x211a001c00300cb 0x42630e8b1b1842 0x42475185ef04c9 0x38d42b5886b0b36)) (q (w 0x2a7c30e88a1161e 0x2c6c4fe8b010dc2 0x2bec76d8d390006 0x1c7c39780e1003e) (w 0x3b6c0168ea28007 0x1c7c39780e1003e 0x7c0af8eda8213 0x54638f872f01c2)))))) (q (q (q (q (q (w 0x1cbc070802d003d 0x33ac594415f8e3e 0x43452385770f92 0x3e2413182cf05ea) (w 0x1cbc070801f078a 0x1b2c2b841798146 0x7c0bc863f090e 0x19a438f872f01c2)) (q (w 0xc040d481bc82f3 0x11dc0bc8b31148a 0x28c05f8f610d36 0xb6c38a82c1001a) (w 0x544374815f0e96 0x37ac08489fd02ee 0x10d4153810f05f6 0xf141f784330852))) (q (q (w 0x7c57d8edb1a72 0xc0ba871f01c2 0x2fe39781fd1636 0x1cfc43b87d7068d) (w 0x3e2436a86c90db6 0x2bec69c83c50c3a 0x7f438f80e1003e 0x9ac0be83f10e5e)) (q (w 0xbec0bb8003082a 0x3b6c58d80bf0816 0xfc5db84848213 0x54627b8bab0cea) (w 0x1ae4322869b1add 0x18cc32e81511656 0xd5c09087e30212 0x286c5838aad1b36)))) (q (q (q (w 0x5dc22387c90fa2 0x34e41e2824f13fa 0x1c7c070801f15f6 0xbec1f8872f03fa) (w 0x5f44c889050816 0x3b6c05f841504d6 0x10d46f580a30006 0x44406941099636)) (q (w 0x39243e4830d0146 0x241439781fd01c2 0x37ac0be89bf1322 0xc20a826b086a) (w 0x3b6c58d840b05f6 0xf1405f83f1021e 0x187458089fc81a7 0x2ccc06986330cf2))) (q (q (w 0x39243e487cf148e 0x1cbc0fe83c50e3e 0x43c20582fb07e2 0x10d46f5817d137e) (w 0x2c6c05f841504d6 0x3d82069c0031db6 0x5f47d580d30212 0x104c00184351bd6)) (q (w 0x2fc20a826b081e 0x10cc0878edb1636 0xb43a240039636 0x2fe318862f13ce) (w 0x239c4718d991641 0x3f5a069c8d911d6 0x1d7c73140e182f6 0x12041de41098902))))) (q (q (q (q (w 0x26fc155897a8223 0x57e807896482a3 0x5de7d68f9b1135 0x1ae20bcc6a517f9) (w 0x1a4c53986bd1efe 0x44c4a441c989b6 0x18c0e5424f9132 0x19020cfc1a5033e)) (q (w 0xbea142c65d1e6e 0xd4436c404b8096 0x1a40d242878a6a 0xaae1ac8bec8517) (w 0xb060f181c71ef5 0x27444ea8a251a41 0xb86263898a8597 0x2502174c85f11d5))) (q (q (w 0xe9450142ed88ce 0x23aa18cc955130e 0x410219cc8e31c2e 0xed44c343578392) (w 0x25f44c1898b1126 0x3a8c1728aa8876b 0xf160968e3285cb 0x239a213c0851489)) (q (w 0x1c6c4eb44658146 0x4b407b4467936e 0x98c64e8b4281ef 0x67c0e244bb954e) (w 0x33fc1b18b96833f 0x190c7c441c595aa 0x1c0412c86490c96 0x1f343dc8a3306fe)))) (q (q (q (w 0x27f40f18447105a 0x15ac2ce861309a6 0x13841f8857b0b36 0x1d143a482fb188e) (w 0xc19e8b7f18e6 0x131e76d8f6103fa 0x2134416804b16a9 0xd340fe83ab1db6)) (q (w 0x12e58d80270006 0xd3436781c5098d 0x9c58d80031db6 0xe04089888a838b) (w 0xcf40f1804b0f72 0x16740de83ab0af6 0x9c001834d03fa 0x17f42cd89fd1636))) (q (q (w 0x60c5f1404b9db6 0x1b6c17d83f1082a 0x13843a28c8d0e96 0x2e5c02586131ba2) (w 0x164c2bd8edb0bfa 0x7f42ce81bd0756 0x2c6c0138003069a 0x9a025c59b13fa)) (q (w 0x4345b64183805a 0x27f41f88575074a 0x2aa43a586cf05f6 0x7f419e8745191a) (w 0x60c30881e3069a 0x3b6c0138b1b0006 0x1d22263c1850096 0x154e23b86e707c6))))))) (q (q (q (q (q (q (w 0x172630685710946 0x172429886d10389 0x60c30684c709c2 0x2c6c0018edb0096) (w 0x2d0a025c185004e 0xdfc0d5c2630356 0xe9422387c90f72 0x10cc098810f13fa)) (q (w 0x336417d83f108d2 0x2dfc3a48c9f18e6 0x14c436786d108ee 0xd340fe8edb067a) (w 0x61458d80270006 0x37aa098c04b007e 0x2d340de8cc9081a 0x1efc3dc8aef109a))) (q (q (w 0x1b4c36d834d03fa 0x2c3c4fe84870c3a 0x15d40868571094e 0x9c58d80031db6) (w 0xbea0e2c04b007e 0x131e1d284698852 0x9c001834d03fa 0x19d431645d59636)) (q (w 0x1bfc21a85ff1bd6 0x1ee40e287ef109a 0x1b6c2ea83810f7a 0x187458786d313fa) (w 0x7f419e8487094e 0x434025803f069a 0x4c42b884790aea 0x9c58d80031db6)))) (q (q (q (w 0x2c6c0018edb0aa6 0xa098c185004e 0x11a20e2cb1b07c6 0x2c6c3de8b331e36) (w 0x11a676d874b0d1a 0x43c23484c70701 0x15d47b0810d0866 0x1d2c4fe86cf0d36)) (q (w 0x4c40e28ea30e92 0xd340fe8edb067a 0xfc58d80270006 0x4c6013802d0096) (w 0xec4522869b1ec1 0x27f405a83a5037a 0x3a8c3a5810f0146 0x10d41f184331bd6))) (q (q (w 0xd340fe833d1db6 0x61458d80270006 0xb4098804b007e 0x9c21482fb0ed2) (w 0x4c6025803f1636 0xc1a681ab03f9 0x1a2a0c2cb1b004e 0x18320d5c6830e2a)) (q (w 0x2c820e2c7810b32 0x15a21a6c4f3103a 0x238a1d8c38515a2 0x1a1a234c951024a) (w 0x1fbc71f44c79a12 0xc040cb45538f7a 0x2f0440887d30896 0x40147f68ecb0412))))) (q (q (q (q (w 0x315c2d8859f0e42 0xeec0c08b0f0732 0x11ac2e580271c6a 0x256a2eac66508de) (w 0x175455e45fd9a52 0x155c4988d0e8bab 0x4c0ac8a9e8c53 0x1f143439037173e)) (q (w 0x31643488e5915f2 0x4c69f41598dc2 0xda417c86d7057e 0x332c6128b990d0e) (w 0x65c78182dd0c56 0x1a4462c81590aae 0x1b841dd85d51636 0x5660c18027157a))) (q (q (w 0xbe64dd872912d1 0x78c10080d11fdd 0x18dc4108aad0c06 0x11dc32482a309ce) (w 0x155c4988e350403 0x98c1c583cb0af6 0x383c5d38fff0c2e 0x3abc1f48c3d021e)) (q (w 0x172c215842d0832 0x2b144db8b1b02b2 0x1b8417c8ccb1172 0x3b1c7574369804e) (w 0x139e12680430cda 0xbe466583690849 0x9c0ac8b1b09ce 0x2e9c6128b3686d3)))) (q (q (q (w 0x1ca41b48a971606 0x1b8417c8b1b02b2 0x180a1b4c743004e 0x80c2bd8e351926) (w 0x2c0c80b8ba70cda 0x1b841258a97125e 0x8022eacb1b004e 0x24c47ff861704c6)) (q (w 0x38d43478e1d0af6 0x3abc1f48c3d021e 0x10ac21683cb178a 0x25942ea84251b2e) (w 0x1d0c27383691166 0x2c6c0ac85cb07e2 0x1b8417c8ac51996 0x2f644924201804e))) (q (q (w 0x80413285570aa2 0x2c6c17c8ccb158a 0x80601386e102b2 0x1dbc54f83671c1d) (w 0x18d458a856885f3 0xb474884810232 0xfa461e8fa50c2e 0x3ffc32483b9078e)) (q (w 0xbe429382010cbe 0x151c0138b1b0d32 0x2c3c57c82f9978a 0x2c6c0a386991736) (w 0x11bc23580270dc2 0xda60138dc50402 0x16c478083cf0a8d 0xbe458743b988de)))))) (q (q (q (q (q (w 0x1b84100846f1d8a 0x37141b48b1b0d32 0x3d480b42f9804e 0x10ec2168de703be) (w 0x1fec5318eeb021e 0x46424085670ffe 0x185c33f8e29187a 0x15ec2cf8e911076)) (q (w 0x3ffc1dc8fa505f2 0x2c6c1cc8a2b0d32 0x37141b485eb1d8a 0x11bc23680270dc2) (w 0x9fc44640f58402 0x30f480b80d10232 0x10940dc81bf1f4a 0x151c1df83cb0532))) (q (q (w 0xe641f880270dc2 0x23720dcc7431d86 0x259445d81150872 0x1f4450d8aad0c06) (w 0x3a442d5857b0f92 0x3742b341158b3e 0x2b6c4c18da90a06 0x257447d88071456)) (q (w 0x1cac4c389770e42 0x1b0c08a8447123a 0x16ac2bd8399004e 0x292a08ac59f1d22) (w 0x226a0dfc1e305c6 0x6fc08a88931a06 0x92c211841d07a2 0x167c2598e910372)))) (q (q (q (w 0x15ec2d884ab0b56 0x80423781590b96 0x1d0c761839907e2 0x7fc43c411581ea) (w 0x5665f088bb12fa 0x9c01689331d21 0x78c22387c91432 0x51c80b8fff19ba)) (q (w 0x12b42a38423083a 0x2c3c5e286490cbe 0x1b841cc8ec3022a 0x804237846d004e) (w 0x3d607a874307e2 0x38d408ac4b115f1 0x3d6013820101ea 0x2af20a3cb9b0e25))) (q (q (w 0x140c4b740f581ea 0x5be372816e8373 0x5aa0dfc1f11631 0x6aa100c0410422) (w 0x4dc31b421182de 0x30f408c8263026f 0x9fe19e8fa51ffe 0xb8e07980f1153d)) (q (w 0x3e941048bcb02bd 0x23f454f415fa02e 0x3bd4223833d0f92 0x30f480b811902be) (w 0xe641e583bf1f4a 0x16a42bd8ea307e2 0x2f144358e911736 0x1b845548b1b0d2e))))) (q (q (q (q (w 0x2af407a8ad5004e 0x57c1d18b6c85f3 0x43c08c842d202e 0x3a8c1f8827f187a) (w 0x185c33086491d22 0x153c7d28a9f067a 0x34ec71a84b108ee 0x16a44358b9b05f2)) (q (w 0x2aa458d8697178a 0x3d456a80270dc2 0x2c646f3427f957a 0x10dc21c815f021e) (w 0x3e947ff827f0856 0x3a4417c8e350cc2 0x15ec2d4886b1736 0x1a5c3708ad5178a))) (q (q (w 0x9c55e8aa91636 0x454273427f81ea 0x9fc2a3836d0086 0x3a8c56a8b1b0d22) (w 0x3d455e82e51552 0x12042344043804e 0x36ca07ac5650ac6 0x10c8174115963e)) (q (w 0x181c27e85d884ff 0x126c16642f98c06 0x332c3f58476859b 0x102c20a817e86d3) (w 0x3aac28b82fe8773 0x374428d851885ff 0xefe63d8d37172e 0x236c394842911a5)))) (q (q (q (w 0x1204092833a8797 0x21b46ff887a8817 0x2541878dfe88d3 0x11be6e88862812b) (w 0x3faa24dc4bd09e1 0x2dc2af8649007a 0x2ccc3b587ef1d0a 0x5aa01ec3170a0e)) (q (w 0x22ca05bc17106de 0x5ec4b1817d030e 0x61e33d80ce82f7 0x2f121b7c65f1589) (w 0xcf400144b18dc2 0x262c72588a6897b 0x1a4461987e089cf 0x250c0f9886c89fb))) (q (q (w 0x158e7a189488a33 0x36a22b2c4b10a8d 0x230a2cfc47914b2 0x7722d5c8e703d2) (w 0x29a43fc85690b8a 0x1ab22d8c7f30fda 0x161c44445d5861a 0xb3430145d991d6)) (q (w 0x220c12289d4859b 0x7ec0ff8203114e 0x3c6e041ff93d6 0x18fe08f8e4c8c5f) (w 0x151a2fbc6990bed 0x2be42588e5906da 0x165c2ba46439d46 0x356468846658a62)))))))) (q (q (q (w 0x19b630d84871be2 0x257233bc5ed1d71 0x2a6c4c346798866 0x1a3e24f80d48cf7) (w 0x3aea351c435202d 0xec2036cd1500da 0x25b41f7833d1b52 0x49438d81750b8a)) (q (w 0xec64bc84311286 0x1d5c3ce80050559 0xd6414482c50eaa 0x1ea41c2838305e6) (w 0x7743c287871572 0x1b0c04582a70762 0x1ca447d897f0ce6 0x25e435188d5024a))) (q (q (w 0x260c218894304c6 0xa2601880331b4e 0xe0c0ee83591055 0x1e9c3d58ab915de) (w 0xec613182f503aa 0x20c416281e3164d 0x25b445a87a3055a 0x26040be818f1a66)) (w 0x1b3e4c688fb12ee 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,657604719695413264),(15,14362787926),(19,242),(22,16309264599),(27,70125667467947568205463687),(29,130568453148416927244681254),(30,8620558934520489934477180711084046),(31,15705309280),(33,2039994),(34,65289410570967669760229511),(35,9187577554025263595719),(37,15705317591),(39,864778000343892001),(41,71946493676246668789299004826024402958),(42,36572404367797585294180384),(50,1916992),(53,129207784038539),(54,626471111014333118222196670607),(60,3735528645998027023593271840337698645522653198),(61,62871263855890825760309384),(74,34155954825249610090799121),(83,1080969475833340078),(86,95668115996815),(87,1035949424827359432),(90,2398324455051618361358),(91,7969808679346279465096),(92,130881457393760040955142158),(94,1121529913448865973),(95,139103590604914),(102,37222603098597377640277616519279640711),(105,886440030384621484789832400926),(106,16617236399593237087901235419493253126),(108,1121528813870252205),(110,155185875094005305429377068496044394020887),(112,837755294678491163),(113,7896026205551422775430),(114,8117414157133615882380),(116,1058472916629209118),(119,26297162157928485549760526),(122,103371643899066700337438802),(123,64987511238522682488291475),(124,1499182),(125,12281176079),(126,76473228853040000707387482),(132,3837386685927330725902),(133,534854175943384603354314457224),(135,1425454),(136,31133049921837739807072278),(138,34155954870290006558785568),(139,1040450275608092807),(142,1035928528602734689),(145,1302574),(149,1445780281935847462),(152,1917143),(155,31435871780642546117820438),(158,963870386419859479),(159,7084401006900166336668),(163,9187523509180333392056),(165,31131906138136776894832665),(168,579413972137967121037298884640),(172,1008911880117420065),(173,15200626059232449781792),(175,1008911882130751521),(177,8782530966338704686193726175051807),(182,564567458592767445992035500180),(183,1121529913650462901),(187,8264852999535111446559),(188,9298240006267967471788),(189,837756402578743323),(191,864778000343957537),(192,9335174031211086225629),(193,1810647),(194,128658295873575),(195,4219246330294658346999938901188744),(201,1825580289944514897476308764278790),(203,132505983983792),(207,544750443661998666759114227858),(208,7822338331537795268742),(212,2398324453952106733582),(213,1058470170803470504),(215,1085492319867273425),(218,12987016787981905428497),(220,1080966171660525626),(222,15704719384),(223,31133418919791600020480025),(226,614091105974079552172769075408),(228,8892389114799929794740),(234,31131869222130632009891854),(239,1008911880251703329),(252,711654513233231905),(254,15704965174),(255,9335169459979681013789),(256,65287861012938631364616327),(259,1008911879848984609),(263,133051108532248),(264,9187573052624592257192),(265,14508844000472858901004305),(267,55497419007053436558229601451265015874),(274,869298093518168209),(284,91819019944070),(285,94018043199622),(286,98416089710726),(287,124804368777350),(289,14905419600110310195234),(290,1139536065151049873),(291,9298240006262598221958),(292,99515601338502),(295,819738701105192983),(298,601709892044926880138495885490),(299,194621209395299),(302,2089335797133173826439968242941962),(303,102816551452718),(306,9335151502765642449052),(307,12618036865013211652127),(308,8560329705972183711912),(309,15704752156),(310,2312442301262406305528384630046738),(311,75264192600716640590979254),(317,819750800968704134),(318,1035929631336022183),(319,1523832),(320,1035927981531652230),(322,1085497268072366249),(323,1094498968694907027),(324,330793511060439449069268168331324094275627),(325,837756402512576655),(326,138554706690072),(338,111230030706492458335535158),(341,282270278373169389826809610246),(342,10994736881380184383498),(343,9335174029561348718773),(344,972895730301067431),(345,76473450461725696653500592),(347,9150422813659485626426),(349,9150404799260976144438),(351,837765199746654346),(352,554663635604325655665584472097),(357,7626800101776549316084055187292256),(358,263423613855556575829800482028499307750227404151562266),(359,16926990828142991851642902),(360,297137347494716231541116469282),(362,14362001441),(367,515044717463179285298995609736),(368,9150593972440189042721),(369,1139547611231117459),(370,1139547611231649965),(371,4665484102188652763256395961466894),(372,9150449851754554531870),(374,9150449853955188408377),(380,1010265462141132823407404531744),(381,15705047104),(383,9187505493128194007185),(388,13577348635934796931113),(393,11806461178465904492561),(396,9150666030035837517881),(399,1085492869622636697),(410,2398328957002448101393),(412,931005871429635980159749652510),(413,31435871654542306642878486),(417,11289920815357093109778),(419,596758433233301089616807788576),(422,36574175471417937675730958),(425,837769598330101906),(426,8855446079355061403737),(427,9335137998015148343476),(432,1013428126947156118),(433,1139544862318362829),(436,76473450448206100000374941),(439,76473745618639724729868509),(441,121508719665298),(442,1139543212648267964),(444,931005871429744064899861381174),(446,1292573779683565599),(451,8892389117548709028049),(453,76473745663680668939722921),(454,75264598474127207284015278),(472,1271282687772724180419410937714928520022573062),(474,5030631862445970881631764957560864),(476,9334903784441547784225),(477,139104932995265),(478,2730433400723600564246),(479,8412728725735952588945),(480,337595668729131504088866364965738403586062),(482,64986551913254707258335368),(485,12953305118),(492,4169256927072885145631),(499,121510397894811),(500,9335174031210683580598),(507,4169432561411038691345),(508,8892398125847945208020),(510,123617277192009961460531234),(512,20605407258874308076646580062158987298),(515,2515266397298923014271456770277404),(517,31435871731103500308176927),(518,1288132299912896534),(520,8855279414832968810608),(531,68916778573322094719934605),(545,554663635604321152065554440225),(554,963853886832238615),(555,864778000343449633),(556,1288047087694561297),(560,465523393786755840861655188370248951742470),(562,1080950779504091151),(563,16913268832),(564,4665404862538723675837768451358734),(567,68917073707745062424870928),(569,1117025214175879373),(573,436896997509955606),(575,74962256293718157952106630),(577,1035914782559297551),(578,12027736550504451858438),(581,1117015867252736089),(585,72542633375177580191539238),(588,891425031574052344718489354278),(589,1504261105521393678),(596,1031447472856350753),(600,1139547611231617193),(605,1135033562148757543),(606,1916979),(607,1139534414742790297),(608,12175328519691929477130),(611,71335294236808805858263178),(614,1616854395612930118),(617,1116998272919207993),(618,4103505916690493054526937070523963172245274690),(621,129207784546474),(627,792356585627693820366824071199),(628,34155733468806181718056982),(629,436899746356125713),(630,16926990828142991851642905),(637,131956428898385),(638,76473524293741836055969961),(639,571983915489858026226276548746),(646,1080966172666748955),(649,72845344589573134576918664),(650,299615645461810701747874029590),(652,7084369458605110599711),(654,4169450585154323169297),(655,1008921229120831632),(657,131956429430928),(658,1013431425616298014),(660,596758433233301089616807780384),(661,1080992018707652811),(663,8412584596254762442891),(668,133055336538247),(669,8264961087019841667105),(672,9187491977384999256209),(675,76473745663674068514472104),(676,9335169526511208628397),(677,9187573055923462873261),(681,1400660170740457503),(684,65287897906425678936473735),(687,1504264402646474766),(689,837769589873172507),(690,76473745663674070930456748),(697,7969961829224621981831),(703,9187527987483609186358),(709,123314123386405014953541657),(711,34155733468816078933450784),(719,41210997089148331077495107362207883328),(722,9335047902378402201633),(723,11142342363015744405542),(724,1121521666105114777),(725,8855148809891133005857),(726,9335137998015013798062),(728,101250895091998261088796686),(729,34156139337718097458356256),(732,9150593986187239162008),(740,344406135249308220993723874277912777023667),(744,297137347494756763937762803746),(745,819734300642762767),(746,13577312604387119996975),(747,13208337187767973240879),(748,9150296712869919252510),(749,12617969311017995788313),(752,12618009843414642122777),(754,1950084479322415126),(756,12323397936960361390094),(760,9335079445721628532881),(762,65289927304997659861041304),(763,1139539913509404845),(764,299616552525263421529146122272),(766,138550948839478),(780,136355885244595),(782,15705358563),(783,16242229475),(784,113643491678320666228826199),(785,136355885326525),(788,8892375604000712237256),(790,1531950),(791,1094501167717859475),(798,1139536065151377565),(799,11437373171306787553299),(801,9335174031209676865708),(803,19647258389713345988214801),(806,118211593429015),(807,827030392408698227363630276622),(808,118211527385238),(809,8892344074954157195424),(810,279794095989347741577211330592),(811,34154552733070276633559071),(818,1094492921246458006),(821,160950038534037874867708354574),(822,8966176092743297212554),(823,9150634525731381903510),(824,1117024664621220008),(826,1504246260704862239),(827,1139544310683238557),(828,105564860842042),(829,76473229105289414434488384),(834,12987052816778924843040),(836,19647110820272602343530518),(839,136128400686889749762659555718424179056646),(847,1121528812594897041),(848,7564079388915934544008),(849,12886204480),(850,1135039063399170220),(856,12987503189936136970272),(858,12987052816778589241376),(864,1085497266528452713),(866,10551785333982039891993),(867,1139543212648169641),(868,31132238202052500856758289),(871,1379389669564075902286419718258148853858424161977090818054),(878,13872496542212319518776),(887,1917121),(888,626472622208528154501192302766),(889,8486322008206566809616),(890,9298276039463032750258),(899,1008905284121591904),(900,8412584594056007590023),(901,131957033476281),(902,118210990121095),(907,1116971880478400527),(911,1982698),(920,9335147007963584798933),(921,1504253408939999246),(922,34155733405747540530479118),(924,7627097172625338603273428251639856),(925,106397794988027802357596174),(934,6957173539756478022558477596229657),(935,14351864145614343323654),(936,36573843362457421347078166),(937,14647012050793696149510),(938,14315123789751604543522),(939,2312442300355490579888528234397714),(940,14942159955973048975366),(941,15089733908562725388294),(942,15089887040847405711394),(944,8634085138376321359905),(945,14508844018487257410486286),(946,3547439),(947,2292159902540341457798651953037343),(950,1085496718383653069),(951,1139547611231699154),(952,3318037),(954,1139544861915750605),(955,3514649),(956,3547417),(957,1292558934397468686),(958,3416349),(959,4169256925422543880209),(960,9150670557827942711496),(964,1139540462124204220),(965,138551350747200),(967,14647165183078376472610),(969,107295856132375647535620130),(970,3187015),(971,864793393640513569),(973,1085496718383489169),(974,3186987),(975,113647623771502378138214455),(978,19647258394225192691089440),(980,3481903),(982,34155991687194967395319822),(984,3186995),(986,1819518576525467666),(987,75264598469620858474914005),(988,3383607),(989,16624574905800796888285198),(992,3547447),(995,711649014735487006),(997,281379259157627926092768140398049644469248166937772060),(1001,3547457),(1002,3252579),(1003,1085492868750647441),(1004,14647165200672710262850),(1005,9298276039463033012434),(1006,15052993570294320398402),(1007,3252585),(1010,3187019),(1012,76473708761182573151494313),(1015,3481935),(1016,3514703),(1018,100957481266341228285886534),(1019,5132046385739734056614862401945740),(1020,3449175),(1022,3514711),(1024,9298023790048297885727),(1030,1612416766616289350),(1031,1080944184179867760),(1033,702641815480746012),(1034,1013430876934611147),(1035,37887480728195765903539943364824760456),(1037,2941281),(1042,42041297796418856933272514776873041942),(1044,2434166482744992868098160277864488),(1046,1020139065046356348182167224352),(1048,9335079445719749492893),(1049,36574286124867380379582496),(1050,436897544447148049),(1053,1099011914909532372),(1054,623993417178057513059625566343),(1059,1139535512979595432),(1061,1094498417932353582),(1063,118207567044679),(1064,1139540462862295211),(1065,1697919189174255713),(1069,1013428677374484683),(1070,7464483870335431241857682461565031),(1072,11437373169657520209951),(1076,1914087023150120998),(1077,1121521666105204940),(1091,708176662587380121594640662619),(1110,571996610281023758743960379530),(1111,1139544862318100653),(1126,9187577560622870315190),(1135,1085491218744606873),(1144,10588822942266880737311),(1146,819754099772031030),(1153,14315123807345938333762),(1157,1008886590141939808),(1158,1445722008624758840),(1160,1044962122311344342),(1162,1026919683100868776),(1164,8670987639222433071242),(1168,1135006073687965820),(1171,53199119357155448965939336),(1174,26297162157915291007500302),(1176,125359158403281),(1180,6288141257870824840332470433357874),(1183,8892357587952868188320),(1200,8265105217604838694970),(1208,9335137963375833579550),(1255,7084369463005371957271),(1261,1139534415279661201),(1265,9335137994166656237728),(1272,13691871379),(1276,7084346956007787978896),(1277,1139543211641249949),(1278,16644915320),(1279,16913350842),(1284,16913416378),(1288,1094504467595583709),(1291,76473450479740094089068732),(1292,3383655),(1293,3383583),(1294,2629919),(1296,529886092631004818937351421966),(1297,1364647868610920486),(1298,9150621011627119288416),(1299,69518842983037269615321177),(1303,2941215),(1304,1292568830941724704),(1305,3449209),(1306,3088705),(1309,3088753),(1311,8264979067335235330075),(1312,9150593986187708997784),(1313,1094503917638443206),(1314,1026940026482163865),(1315,3383599),(1322,1292586425275514912),(1323,34155991763778153507848224),(1324,614091710584585833374241325254),(1326,74961702814824861019668632),(1327,36573843430029008950460454),(1328,9187573052624927908041),(1329,3481959),(1330,8892344068353730928655),(1331,36574286156377732552261664),(1332,3547423),(1333,36574286156395326617550880),(1334,2515288693821595256373964144181282),(1335,11142297321521979711530),(1336,1022419930287661190),(1337,129758144512209),(1338,11806425149669892284448),(1339,1080949679992873053),(1340,2482463),(1341,1094498968695120058),(1342,8412683683694915035271),(1343,1523819),(1344,9335137998015013953709),(1345,1008911880251637793),(1347,1094477525801844870),(1348,11437526296992653131814),(1351,126457864577158),(1353,10551974489564368805902),(1354,837771247731761298),(1355,139104596893867),(1356,2398346975798534291481),(1357,1139543212648366288),(1358,1121523864993988761),(1359,1139547611231568050),(1360,19647258394216945615552526),(1361,851266649557827642),(1362,1013424278857834649),(1363,16913317990),(1364,1139547611231781084),(1366,3514721),(1367,2892097),(1370,1085491219751575712),(1372,3449143),(1373,3579078221848289452046),(1374,2064570),(1376,1134987379708313724),(1377,12987070831177367224352),(1378,1139536065151606984),(1379,7121285482350571135129),(1384,2810167),(1387,2810143),(1388,26599578080260235488083990),(1389,3383639),(1390,3088727),(1391,2547999),(1393,9335137998014946812064),(1394,1292563332980850710),(1397,9150593984536427307062),(1398,626472622208501129055070486728),(1399,3514655),(1401,9150593972441799458873),(1403,16980418748),(1404,1139547611231617208),(1409,1094504467595583658),(1410,19647258394225192422604814),(1411,3383631),(1412,34155733468821026131673119),(1413,68010231755555856700014646),(1414,1139543210634641553),(1415,1139547611231748312),(1416,2744607),(1418,2941271),(1421,1917114),(1423,1589827299216908370),(1424,13208413754460270542886),(1425,19647110820264355939139598),(1427,14508844000472858901004302),(1430,9150670557827942449320),(1433,3481969),(1434,1040450275608019079),(1437,11806208971939372072977),(1438,86871082655759),(1439,1116998273120780461),(1441,1035927975893524519),(1442,65289669010057027776749704),(1445,1693488165703065656),(1446,13872496542762679066649),(1448,1116998270905163831),(1451,13208332681418425950255),(1452,139104060145781),(1456,1139543212648317098),(1457,1040455773166362759),(1460,1139544862318485724),(1462,19647258430258388293386262),(1464,139104060407989),(1466,911200341589544643311241584688),(1467,1085497268072218825),(1468,11437445227251558137903),(1469,76473561092630749182853276),(1470,1693488158186602552),(1473,1080969473349263407),(1476,3449191),(1477,118211594215559),(1479,118211594494102),(1480,1049462423001170121),(1482,1139536064614637756),(1483,1026944424662982860),(1485,1121521666642092236),(1486,1697914241036337190),(1487,1026942225236975816),(1489,136903694032953),(1491,9187577558973267247304),(1492,58337054090517623562469515),(1493,1085492869623087313),(1495,1042418959786412277015595376678),(1496,123709555318944),(1497,123709823721632),(1498,139104060383445),(1499,1585333595798052896),(1500,29319845722916825407553568),(1502,133605831188693),(1507,8855256894083166642233),(1508,10551929453568162258958),(1509,15033172027),(1511,76473450479738993235148974),(1512,29319808829440772280672285),(1513,9335174030106943537182),(1514,1013430876196315281),(1516,1099011915513651410),(1517,16926990841650492131688462),(1518,9187573055923462799541),(1519,11806479192865420607517),(1521,36574286084320138514333728),(1522,1080987620124303517),(1525,29319698144468883111936022),(1526,282270278373146871828672757766),(1527,1026944424662892697),(1528,29319698112917294823981070),(1529,1139544311152943261),(1531,131953878524016),(1532,1657386792527863856),(1533,1585329197751697440),(1534,129758144512204),(1535,3579064711052293357600),(1536,26296202859679909463449626),(1537,16926990841650492131721238),(1539,1035946675981140168),(1540,2515308503280075497729613917339700),(1541,26599578134303431016497166),(1542,29319698112917294823981078),(1543,1657386792527921249),(1544,26599578080272879938953242),(1546,1085494518957400233),(1548,76473745663680668939780263),(1549,819750800968704143),(1550,9335137998014275797193),(1551,626472622171585122908642083016),(1553,55616491349509745386070151),(1557,96723215973969593341706272),(1558,13208413754460270772294),(1561,1139544312227045589),(1562,76473450479742294387597524),(1564,1139543212648243401),(1565,10551929453568162258970),(1566,12483739702),(1569,1121520017039089872),(1570,1121523315976634537),(1571,130307229155533),(1572,534855084408654759800486330503),(1574,9187577560622870356153),(1575,1581110),(1576,1121529913046130869),(1577,8966176093294126874824),(1580,1139544862318485692),(1581,614085967264501865862003212471),(1582,1589806406348177440),(1583,132506990280809),(1584,9335151509363786260680),(1585,34155991790804699544371238),(1586,851278747542053002),(1587,1288047087694594065),(1588,1094503917571096746),(1590,1139543212648243404),(1591,133605831123122),(1592,2951812335760220307470),(1594,1031429878388105249),(1595,9187573055923462873301),(1598,1445722007819452472),(1599,299615645461891771489036132384),(1600,596758433233301074223644999712),(1601,544755279439118145865691332752),(1603,1657386792527601681),(1604,102265051635847),(1607,1139539913106628796),(1608,9335169526511208620205),(1610,1117015867454570701),(1611,4169432588352093552672),(1612,851282596369686674),(1614,138550679658550),(1615,1139544860908806301),(1616,1121529911972421813),(1617,76171292834334579537576138),(1619,62476231120297846563851675032787419202),(1622,34155991687204313848217632),(1623,1139543212648267957),(1624,102264380407942),(1625,118211594018951),(1627,1062978719844114637),(1628,71335294236807155986841738),(1633,1121523315305160857),(1634,100957333674372041076719688),(1636,972895731106177177),(1637,1139536064882999453),(1642,16912924726),(1647,1040450275608436886),(1648,1080963972637270070),(1651,132506990485680),(1652,16926990841650492131713038),(1654,1085495067505336465),(1655,623996742166823858302160109778),(1656,1094504467595583690),(1657,1139544311555875029),(1659,1139544311555612853),(1663,8892357587952868196564),(1666,623996742166823858300951838766),(1667,1139544311555645621),(1670,1139544312226742453),(1672,127008761258150),(1673,1135043461982617789),(1676,1612416774937829414),(1677,544759208448090440205664985228),(1678,864777994169081871),(1679,1292595222442418224),(1681,1288055334031802390),(1682,2150183023526277184971203076702218),(1685,9298167906338033598497),(1687,123615100291544634567647238),(1688,117269494144196338226946082),(1690,1026944424931295389),(1692,1139544310817661106),(1694,1094503917571219669),(1695,119311374639250),(1696,1044962122311000233),(1697,1085496716772876464),(1698,1058470170870497418),(1701,460561452497207478587918385178),(1702,1121529913046163637),(1703,1085497266528559277),(1704,10551947455322220896270),(1705,8486213898726973644817),(1706,1008893188419747873),(1709,571996609764109550677930729494),(1710,1139539913509134509),(1711,65288783476248604570755208),(1712,8966135548799832473746),(1713,1035946125889290374),(1716,8523413684433464967302),(1718,1013428676904624273),(1719,8523422700980582056135),(1720,8855274904080005603375),(1725,127008760782983),(1726,8486511180284925698087),(1727,1121528813870399654),(1731,12617969311018801094687),(1732,62871706577752443885592712),(1733,554660008826812758685718421535),(1735,1085496717980573866),(1736,9150670557278186635437),(1738,16912728094),(1739,837768498281513018),(1740,1035914781552861214),(1741,1288055334098952214),(1742,864790096045736000),(1743,9298276039463032791218),(1746,8966176092743229816966),(1747,1094503917571063974),(1748,1035945574924869696),(1749,1094503917638443174),(1751,121510397894802),(1753,1585329197751664672),(1754,8855473083357954695207),(1755,8892375604000980631728),(1756,888878731603387024313852297264),(1757,3579082722150455705617),(1758,1139543212648366256),(1759,1134986279256858705),(1761,1008925627905581208),(1762,1139547611231781052),(1763,435806883542358030672054009992),(1764,247615514129579596624601300998),(1765,6457072074813548388382),(1766,72544035498842526474166311),(1767,14027415690),(1768,1026944424327389329),(1771,1094498969366208720),(1772,13577348635934797389872),(1774,8892141388778314014750),(1775,1094498968694874259),(1778,1139543210836074669),(1779,12483543070),(1781,15704768542),(1784,1094503917571219657),(1786,16175112368),(1787,5030631863957386563715866889134251),(1789,963886882651439303),(1790,9150666051479267508390),(1791,31133049948863736691679246),(1792,9298276032309361516649),(1793,8707921672960638042284),(1794,73450951463264431780536494),(1795,1008893188151312417),(1799,124806650757288),(1800,1026919682631073959),(1802,9150548930945954291766),(1803,13872496542763753201720),(1807,123617129618052973334986786),(1809,13208413754460270772262),(1810,4464580488031405129753),(1815,1026919682631098536),(1818,1139547611231748280),(1821,9150620988537844391975),(1822,34155733486820580227538966),(1823,1504242962169978911),(1824,12322888959833321889823),(1825,11437373169657520111647),(1826,1008893184392421391),(1828,11806425149670160719904),(1829,11806208974138932191257),(1831,968367938397724810),(1833,1771099121151472033814),(1835,2398328957001978265617),(1837,8855301948225745174700),(1838,8486213926217247629345),(1840,9150688561780017922200),(1841,1504258906229702670),(1842,10551749296938616569873),(1847,76473598089726430331855014),(1849,1040455773099180175),(1851,1121530463808970936),(1852,1085497267669303441),(1854,8412728726285708402833),(1855,1026944420635943057),(1857,65289853522512868277403784),(1858,1657386792259166225),(1859,1094498968627724434),(1862,117570471175457090184601610),(1864,14362820694),(1867,139102986346675),(1869,9187564041576979857568),(1870,1139543212648267893),(1873,1139547611231649980),(1877,9187505493131415257245),(1879,9335174031210683621558),(1881,1360184397399375886),(1882,122406174417886809864421391),(1885,1139543212648169648),(1888,129206173704365),(1889,139104060121269),(1891,9335147005214604058805),(1895,1585388572453380128),(1898,75264524628598619060306077),(1899,65288746582760457151651976),(1900,1360113478899417105),(1901,2064618),(1902,16913006656),(1903,9150404801458388541468),(1905,1135043453593067613),(1906,14206428078128464511811598),(1909,13208332681419566800943),(1910,9187573052623585460403),(1911,1049431081818857606),(1915,626472924513693461712236642456),(1917,819741997224288271),(1918,1085496717980688557),(1919,10551929449170115747865),(1922,66497856833787026402918545),(1928,2398346971401226027025),(1929,1139543212647907409),(1930,9150404794861318774800),(1931,792356585258722879859044245536),(1932,1085481872895901865),(1933,13577312604388260847663),(1934,1080969470195408960),(1935,34156139337732941200875552),(1936,1080949679992332315),(1943,31435871654537908059422734),(1948,963870381855465495),(1952,1103507265045233832),(1954,76472675437228434505547921),(1955,55617266144289887205113992),(1956,76472675473257231524511897),(1958,9335174031210683146397),(1960,8264983604474263158880),(1961,65288783413198209518993543),(1963,34154552733070276633559054),(1965,1121529912375025817),(1966,113643491624268673533354039),(1967,8154420235271450837128),(1968,16108044400),(1969,16913399920),(1972,1121530463137374361),(1977,65288783422209257534333078),(1981,1008911880251736097),(1982,1026919682966642856),(1985,931005871798895159290219675704),(1986,1139535513248047272),(1987,837756396002205711),(1988,15705358438),(1989,8966144558197707735208),(1990,584374196584054767858239045771),(1991,869295894763380881),(1992,138554169868318),(1994,1135009372759752872),(1995,16912613392),(2001,711652310518341665),(2002,12483493912),(2004,102266795941942),(2005,98967590600794),(2006,711654513232846881),(2007,1080990361923018823),(2008,9150422813660022513722),(2012,8634085138376321482785),(2014,8855139800492855271457),(2016,869298643206905946),(2018,76473450479738993033724076),(2021,7121285486749087408273),(2022,1058470170803527819),(2025,8855504605810728960144),(2026,564558995374124356240726499467),(2032,7121285486749087408281),(2035,1504255606821888014),(2039,12483428368),(2040,711652313672663073),(2041,9150666047630171045977),(2043,9297870667660967288857),(2044,12322934004626560786446),(2047,15436562534),(2049,9150593984536695742522),(2050,128657894359136),(2051,13208765039629923311714),(2054,37222603098597377640259602120770150536),(2059,12886425664),(2060,16107651184),(2061,16107626608),(2063,68915413320603656676008073),(2065,56825306493165181198278796),(2066,8486367051903113371681),(2067,58034269170230913495998497),(2068,9187564043226314383574),(2070,16643981371),(2073,62870636635067122243977356),(2074,74962367019223544285446278),(2075,14832722058),(2076,1013430876934234265),(2077,972895731106586825),(2079,1058448728246075526),(2080,1139543212648317132),(2083,4665429632826924035383116312084502),(2084,118761685377159),(2090,571996609764109550677863374870),(2095,1008911880251195425),(2097,1581102),(2099,1085496717645291693),(2104,11437526317883373985814),(2107,71335294236807155785498762),(2108,131947905630289),(2113,16926990787607296603275286),(2116,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c09282890761 0x22c80b87290862 0x235400d89770d86 0x260c4bc897b0d46) (w 0x43c01880331b4e 0x1b7e2e3892c8513 0x398c27a85011b92 0x10dc4a181250b62)) (q (w 0xa2405588711b52 0x23ec4bf808b12f2 0xcc6d389830036 0x25ec35188d50062) (w 0x140621990168513 0x2bbc1d886cf03b9 0xe0c3df87290e36 0x25dc1318b510226))) (q (q (w 0x405a1d8c89312f6 0x43c1d889430862 0x19cc361808b0a02 0x1a8c46a89830036) (w 0xbc2bb859b06c2 0xc40198da70512 0x20d40c886788037 0x1a8c46a80ab10e2)) (q (w 0xbc2bb857b12f6 0xcc00d897d0512 0x22d420a8edc8323 0xb021d8c97b02fa) (w 0xb064c081df084e 0x1b453e84d30769 0x32cc4c080bb010a 0xb40c886a3015a)))) (q (q (q (w 0x369c00d82891dba 0xed205dc0310066 0x86406084d300da 0x3b7475180bb038e) (w 0x5f445a83b10582 0x32cc4bd88d502ea 0x2b400d802f0aee 0xa2401681910d46)) (q (w 0xc40198da70862 0x1ea4759806c815b 0x7645f887871e3a 0x1a8c46a808b1dba) (w 0xbc2bb857b1966 0xa24016801b12fa 0x260c218894304c6 0x43c01880331b4e))) (q (q (w 0x323a036c0ad0322 0x29143c580ad882a 0x26040368f7b03be 0x6c017857712f6) (w 0xa2401686a30066 0x192c33d401ba02e 0xb94321406d8c92 0x1a4465b90408177)) (q (w 0x6461518eee8183 0x261c43f81f311cd 0xb0628c88d08513 0xec669e8df108ed) (w 0x109e185809100a5 0x22fa280c54f02d5 0x23aa201c9f70806 0x3d1a28cc8a703de))))) (q (q (q (q (w 0x155428043b7876e 0x15561868a568a03 0x22a2321cbcb12c9 0x22f233cc8990e36) (w 0x7a64c088e103d2 0x190632082a11bf9 0x19ee25a82a30ce1 0x1b5a351c7291171)) (q (w 0x782367cc990c46 0x25ca052c195014a 0x15bc6b041958e52 0x310c27d47159ad2) (w 0x383c6bf472189ee 0x14c4603472b9c22 0x301a2cac46d0b2a 0x834052472fa076))) (q (q (w 0x11e0238570814b 0x252c44d8e2513a9 0x1cfe2408e90841b 0x13b21dfc221077d) (w 0x79c73244ed8756 0x104c34e874a83cf 0x194e32986128e83 0x1d7e24085810acd)) (q (w 0xa3c25086f91051 0x1be62688a6c8943 0x176a1d5c3ab0705 0x422450b45db8b0e) (w 0x331400084c08ed3 0x85c3ca87e5090a 0x16242ef84d51206 0x2ab43038605176e)))) (q (q (q (w 0x1f3c3e88b071666 0x3aea000c5030f92 0x2ad469a42178ed2 0x11ac34d8780890b) (w 0x1a6e0f684588bbf 0x19e224dcb110935 0x10cc7d247698d2e 0x20e442e86128ed7)) (q (w 0x98c63f8baf03c6 0x229c325888f09a6 0x1b6c3ba478b9126 0x1e3642b86fb0cf2) (w 0x1e461f8874b0cf1 0x374444481f310c5 0x11240f186130872 0x1e2c3c687d30f22))) (q (q (w 0x1da43b5810f061a 0x164c44e8b970af6 0xb42cd88a70c96 0xc3c1fb47699126) (w 0x223c425886304c6 0x1da4215842d17aa 0x22745cb8599005a 0x227c2cd88a70c96)) (q (w 0x2274576828c861f 0x166c2c98599061e 0x11cc34981c4851b 0x166c14688a31756) (w 0x7162c9889d172e 0xb5c7178b710cf1 0x1974349889d1606 0x1a4c35e80270eda)))))) (q (q (q (q (q (w 0x22742c98bab172e 0x2b1433c428d838a 0xa3644e8599051a 0x1394187ca11004d) (w 0x29642b58cee87ef 0x166c44e872d041e 0xa340e285930b32 0x224c2698be2841f)) (q (w 0x184c21b842d03c6 0x17dc26183e5057e 0x1a0c58183f114e6 0x1a5c3a5861b0db6) (w 0x83c4548aed0eea 0x7141fb85930af6 0x22745cb859b114e 0x1cba0e2c1310b32))) (q (q (w 0x83e3068cff0a62 0x1724076839106a5 0x34e42988e970aea 0xb43068cff0a1e) (w 0x9c0e2889d0cf2 0xe4621a8fa4851b 0xdbe05d836f161d 0x5fc1fbc5eb0c21)) (q (w 0x1dfc237447383c6 0x15d42fa810d1a72 0x224c14688a3113a 0x134c30683911112) (w 0x11be0e281830176 0x192c34b8255113d 0x1d2c30c80030c92 0xc5c20a8c9f195a)))) (q (q (q (w 0x14c46e88863045a 0x224c44e84d308de 0x18441c884731f4a 0xa34451860d09ee) (w 0x7140c180bb114e 0x19e40138fa50862 0x24c2f48458838b 0xa3621481c484ab)) (q (w 0x2ed42db43919f4a 0x9a237c6911872 0x173c48144739b4e 0x10d40af45938b9a) (w 0x10fe21f889b1f46 0x8321f4c3e9004d 0x35f44e689d10c96 0x1fe4230420d93aa))) (q (q (w 0x44c14645b78f4e 0x117c71f428d827a 0x18c47a045c988ba 0x17d608983908bd3) (w 0x420a30cc0a303a9 0x1b64013468382fa 0x1af467387888db3 0x1dae5d586bc8ed3)) (q (w 0x1db629386170db1 0x20c23bfca7903cd 0x1f0c2024789883e 0x10a470144058f1e) (w 0x1e3654f80268f17 0x1152016c02d1551 0x141c04a44558bea 0xc543871e812b))))) (q (q (q (q (w 0x9a2fac013001e 0x2f74395462f8c5e 0x1c6c22b40d981b2 0x5fc0f482451002) (w 0x365222bcf7b009e 0x13c0bf81e9048a 0x5ca0f4c4571ef6 0xa8633d86710542)) (q (w 0x126a21fc43f1125 0x218a22bc69b0126 0x222224dc86703de 0x126e24d820503e6) (w 0x1a6e30d838718a5 0x8cc11a82310f75 0x33bc3758bd8846b 0x1c7e58180268dd7))) (q (q (w 0x31620b7c61b02dd 0xd14013472b8db6 0xd261a48026868b 0x9a1a5c34b004d) (w 0x1ba401346e58dca 0x1b5636a80268dd3 0x9a369c6d3004d 0x186c01346d78dae)) (q (w 0x1e4654380268c37 0x9a366c6cd004d 0x1b2c01346d18da2 0x1b8637080268d97) (w 0x9a373c6e7004d 0x14cc01345318a62 0x14d629a80268a67 0x9a371c6e3004d)))) (q (q (q (w 0xd3c013435186a2 0x187e361861e869f 0x9a3cac7db004d 0x30cc01347999552) (w 0x1cc639880268f5f 0x9a3ddccef004d 0x33cc01347c398ee 0x1f6e52180268f8b)) (q (w 0x9a3f0cd05004d 0x31bc01347e3977a 0x1fae53080268fcb 0x9a1c6c38d004d) (w 0x20ec013480199e2 0x201652c80269007 0x9a40ecd3d004d 0x328c013481f919a))) (q (q (w 0x20a66a68026904f 0x9a415cc4d004d 0x367c013482f9bae 0x1bd637a80269063) (w 0x9a41acc53004d 0x29ec013483b9b8a 0x211671a80269087 0x9a424cca1004d)) (q (w 0x341c013484b9ac2 0x2166751802690af 0x9a42ecaf9004d 0x3b1c013485f9c0a) (w 0x21d667b802690c7 0x9a43ccc51004d 0x3abc013487d9d0e 0x222e63480269103))))))) (q (q (q (q (q (q (w 0x9a446ce6f004d 0x1b0c504489d97b2 0x229660c80269143 0x9a3dbc7b7004d) (w 0x34e401348a79bbe 0x1bc636186f09157 0x9a29cc6c30a71 0x3d3401348b7a06a)) (q (w 0x22fe5d780269177 0x9a460ceed004d 0x3e2c013438b8716 0x1dbe3b78026918b) (w 0x9a464cb0f004d 0x36ac01341818302 0x2f605e8026919b 0x9a2a5c54b004d))) (q (q (w 0xb9401346c38d86 0xb8e171802685cb 0x9a2a3c547004d 0x13f401345658aca) (w 0x233e5f9802689fb 0x9a258c4b1004d 0x167c0134287850e 0x84610880268b3f)) (q (w 0x9a33bc677004d 0xec4013466d8cda 0x1b3e36780268763 0x9a00dc01b004d) (w 0x2ec01347158e2a 0x199633280268177 0x9a2cac595004d 0x83c01348d99b4a)))) (q (q (q (w 0xdbe1b78026841f 0x9a472cd0d004d 0x364013402d805a 0x23a67ad802681b3) (w 0x9a34dc69b004d 0x5bc01346eb8dd6 0x5be78a8870804f 0x23be61e83a504fd)) (q (w 0x2712395c3f10e55 0x71a47cc9b70b02 0x77247ec0e5034a 0x8a422a490195ca) (w 0x1ab42e886aa8453 0x241e2818bfe8ba3 0x243e468842f1285 0x16e248bc4291285))) (q (q (w 0x398c4a845b988d6 0x245e0fb8916923b 0x2e2492c4351879 0x181440888071df6) (w 0x13dc4a48c3d122e 0x247205cc5cb11a2 0x128c43680790fb6 0xc346e888b1095a)) (q (w 0x2c2c2f185eb158a 0x10a44a180b91296 0x253477d8183003e 0x30f427b894f11e6) (w 0x1c6c4ad872503fa 0x160c52a40799292 0x79448740b99dfe 0x250a256c8b103f6))))) (q (q (q (q (w 0x253c122853b189e 0x12b4447453b924a 0x1e244a144ad8a76 0x23440f881ef1296) (w 0x14ec44784ad124a 0xb02256c1e3129e 0xb0649284ad189e 0x12b6238855d02d9)) (q (w 0x31c06487d71cb5 0x3c607886d68a77 0x18421b6c36d07a5 0xb0466a4485890a) (w 0x1e261108e7c8bc7 0x39844988c9f19a9 0x88417f8e7f0956 0x12ae4a78789077e))) (q (q (w 0x134c2238a3506f1 0xfc420f881d1286 0x12ac2fe86770e62 0x178c28d8dd112aa) (w 0x88417f8e7f1c2a 0x12ae4a78789077e 0x25242fec5eb1939 0x12ae11084ab0c26)) (q (w 0x1cc639484331281 0x327a40ec4291f51 0x256c51985eb16fa 0x2cec38d8c3d0f9a) (w 0x1cc44a184d31246 0x25642f18949103a 0x1cc6255886d0af6 0x95650d8b0704a9)))) (q (q (q (w 0x39dc4a183991645 0x16bc37280bd027a 0xc0414880d911ea 0x152c3228bab1b6e) (w 0x12044a8857f0f86 0x23442f1894f08f2 0x83a05ec01f0d4e 0x166c0c18cff0f86)) (q (w 0x12fc270874a81b3 0x2fbc64e854b882a 0x184461e894f1292 0x18422bfc9490bfa) (w 0x15fc4a487310bfa 0x1f0e21982688c8b 0x1f6c30d86610421 0x13c423c89510972))) (q (q (w 0x1fbc4a9855f1ff2 0x24c283878708ae 0x166c00f813d08b2 0x255432285fd0c22) (w 0x21b449288d10bc6 0x15fc44789490956 0x3b544a78e9a88af 0x12122afc457129e)) (q (w 0x15fc22b855f0e62 0x395c12f4457929e 0x30f40c1825f827a 0x88c269894310da) (w 0x23442558457043a 0x97c4684485924a 0x157e12a87c884bf 0x183449184f71676)))))) (q (q (q (q (q (w 0x121412f85e30866 0x2494468873109a6 0x250c255886d187a 0x97e22b821d0446) (w 0x13d42b485c31291 0x1e143fc87870fde 0x4f443685e308b2 0x2f400f8457043a)) (q (w 0x174c12f894f01b2 0x2f649288d10956 0x1cc4615855f0781 0x30f42f18c9f0dc2) (w 0x88c4a18317043a 0x249446885d308ae 0x21b405e89550a0e 0x157c61540d98956))) (q (q (w 0x249446885e30e62 0x88c4a18317043a 0x2f44aa850708ae 0xa9212fc4ab10da) (w 0x1f2441b844b1746 0x178c12f859b04aa 0x250c18b892511a2 0x255428384570446)) (q (w 0x956255886d017a 0x3664a480d91939 0x34d4304860b0079 0x4f422c80d90f0e) (w 0x2f44aa85d304aa 0x115c111821d1286 0x178c4a784ab10da 0x2c6a01ec92511a2)))) (q (q (q (w 0x1d2c3a082d916c2 0x196c562803e817b 0x18c43b4831b04d2 0x3043708623050a) (w 0xbec29489fc81b3 0x1adc66581590447 0xc6c06082690cb6 0x17ec3b48329064e)) (q (w 0x2f431186db01b2 0x18c43748285122a 0x5ba05ec6d90dc2 0x16044198a6b0a0a) (w 0x25f4579834681b3 0x36635c864901b2 0x152212ac6c10c71 0x7fc463425f85ba))) (q (q (w 0x82c7f741ff9316 0xc9c142d0170c86 0x1a743b442a5886a 0x1da2152c2a505b3) (w 0x115e34e83c1864e 0xa9622b82a51505 0xa96152832905b1 0x6f216cc5e708ed)) (q (w 0x237c13582fb03f6 0xa942f582d915c6 0x1d2c3a386e708ae 0x7ee0f1869d04a6) (w 0x1a7412987af0ed5 0x3b4256815e854b 0x1d142a886cf0dae 0x5646a787d70dce))))) (q (q (q (q (w 0x107416e83d3054a 0xdec0fd84130846 0x1a74129824b04a2 0x80c4b240ed83c6) (w 0x10a0acc95d1166 0x20ec07681fb8826 0x20ea152c0ed0d3a 0x20ca16cc4230d3a)) (q (w 0xfc17d801f074a 0x172c152837b0262 0x1d1c36d874b0bd6 0xb644fe869d0846) (w 0x1c41f7864287a7 0x13dc6e78aad0c0a 0xe9422583470fa2 0x25f46dd887088b3))) (q (q (w 0x220a22cc4b908b2 0x1b3422c89d51b76 0x3df425c810f16c2 0x3b0418083290636) (w 0x92c12883d3042e 0x172c16c82a504a6 0x1d1c36d874b0bd6 0x108c1e0869d0846)) (q (w 0x107422b42d98d3a 0x25845e888d28783 0x7c459896312ca 0xe9453343d386f6) (w 0x405c6de8649083b 0xf04152827f1636 0x3640ca445787aa 0xa9408783d502a2)))) (q (q (q (w 0x172c1e0831b0652 0x137c0c1801f20ce 0x1d1c2ad85f31076 0x1a7422b82dd0e96) (w 0x107206cc37b05b2 0x1d2c4b982dd18be 0x546152869d0e82 0x156c2f984df0445)) (q (w 0x1a7458d84130e8e 0x5441e082d9054a 0x227412f419581b2 0x17cc373855118b2) (w 0xb640a8819520ce 0x419c17d415181b2 0x1d2c3a3855b0be6 0x1a740a8895d0826))) (q (q (w 0x36606c83c105b2 0x1a7406c81fb1075 0x152438f8b1a81b3 0x1a7416e8413152e) (w 0x54606c86db115e 0x1b6c0a881fb115d 0x60417240d981b2 0x94c159854882a3)) (q (w 0xd1a0c0c0d902a2 0xdec13f901711de 0x1b6c1ea83c1054a 0x1a740c082dd0e8e) (w 0x1a743d782531756 0xb743b5418181b2 0x1ebc12981810e96 0x2f8a0c0c0d90d3a)))))))) (q (q (q (q (q (q (q (w 0x257436d8cff0af6 0x1d043a2897305da 0x54434e87af04a6 0x37945ac8346832b) (w 0x1a744b982ed12ba 0x185c5ce86fc83f7 0x98c17d8d5d00da 0x1b6c294806d9306)) (q (w 0x43c0fd84130e8e 0x6545628b771922 0x1ebc5d582a50302 0x3640a882530d3a) (w 0xab212fc3c106f6 0x6b417a872500ee 0x1e0c3c3877d0f52 0x1e740be809103ce))) (q (q (w 0x2a943aa887105d2 0x2d441d4839f048a 0x22d44c1826304be 0x14a44bf88fb12f6) (w 0x43c2e582d90586 0x104c3a386db1922 0x6545628b7703f6 0x60412987af1756)) (q (w 0xa941e080d902a2 0xba203bc69d06f6 0x914552816f0d92 0x2a6a0d6c37b16a2) (w 0x27f450c8d5d1a32 0x38ec0d684470f92 0x7ec03b898b13ea 0x2eac5bb8c91021e)))) (q (q (q (w 0x1a743d78253158a 0x3640c0819502a2 0x1de1bd82a50782 0x1b6c4c5806d202d) (w 0x2b145bb8c91021e 0x1d2c3a3855b1756 0x1dc1f8883b04a6 0x2d82036c3c10d3a)) (q (w 0x27d471d844b0256 0xd1c1808f7d0c92 0x92c1288d911536 0x95206cc69d04a6) (w 0x12043de830114c6 0xcf400f8a8900aa 0x6144fe80030262 0xa9403680d91f12))) (q (q (w 0x2ddc648810f0db6 0x1d1c2ad8bab158a 0xfc441d82530e96 0x1b61bd869d00ee) (w 0x38ec179817d0efd 0xe942208edf138a 0x101206cc09106f6 0x25ec4c587290752)) (q (w 0xba406c897f11f6 0x2d441228aa502de 0x3244087806d06be 0x1cb45628bab16ee) (w 0xb64161825306f6 0x1d1c2ad883b0782 0x1a7403b83f10e96 0xf04152822280db))))) (q (q (q (q (w 0x17cc26f90670db6 0x1d2c03687470ab6 0x1dc1f8883b05b2 0x1424300406d8d3a) (w 0x36621088e480ef 0x169406c86910ec1 0xca404180d081b3 0x5c1978f188257)) (q (w 0x1f5c02480d90256 0x2a0c25481df1996 0x33a06cc5ed03c6 0x1f5c67684b50162) (w 0xcc42168df506d2 0x54620f8013001e 0x5b41e183c9002d 0x7040758af70303))) (q (q (w 0x54470380870202 0xeec20f82c101da 0x17b42f780d90856 0x22f206cc01303c6) (w 0x3ae4e588e103d6 0x1f5c23b804900f5 0x1ca4459407b8662 0x2c320a8c8b90852)) (q (w 0x1ca41e941958662 0x6040d6c12d0852 0x7ac08189b713aa 0x3ac0bb815100f6) (w 0x78c6aa81950112 0xb041dd80ed0026 0x54606c8f7b0856 0x40c0c081ad11b5)))) (q (q (q (w 0x25c446e8fad00f6 0x3ac0ca808902a2 0x10ac1dd82c101da 0x4c06c8f7b1aaa) (w 0x1040b940d983c6 0xf2400a41038e12 0x106480f41518786 0x1f1c0a8845b02e6)) (q (w 0x40e2ab855d0206 0x11dc03d8049030d 0x23747d681030fae 0x65419880eb01b2) (w 0xeec07681e31aaa 0x40e7bd842b0582 0x1aec00a82a302e5 0x1d0c1b98419032e))) (q (q (w 0x204a0c0c15108b6 0x371a0c3c90b03d6 0x10403d8f5f005e 0x5dc0c08089030e) (w 0x65416080ed0206 0x3ac21583bb0662 0x3640f18f7b1aaa 0xcc410b8b1a80f7)) (q (w 0x242c0fa80188113 0x44196845a8033 0x70408280190e12 0x78c0d28089010e) (w 0x10a420f85ef01b2 0xb041dd80ed00f6 0x60c0a140198856 0xcb400a810502da)))))) (q (q (q (q (q (w 0x6400681510302 0x1ec2f780d903c6 0x10ac16083bb01da 0x381c21480888033) (w 0x6600c807b083e 0x21e0fb908905f5 0x2260fb8c3905f5 0xdc41b38c590005)) (q (w 0x414044817301d7 0x21c1978d9d0842 0x77c024812b03ee 0x21e0f1807b1506) (w 0x1f40b581351215 0x3d4414540898376 0x41405b81c1026a 0x1fdc19787070842))) (q (q (w 0x12409580891b16 0x1f5c04381e303be 0x17bc06c84771506 0x22600c807b0bda) (w 0x3b0c0a186b3006d 0x1c1c76b80b71abe 0x12409580d9065e 0x242a01bc1e300f6)) (q (w 0x6ec03e816b005e 0x22401b8d8b019e 0x21c0ef804903c6 0x36423b8a830fae) (w 0x6403d85ed0bde 0xbc61c803e805f 0x2a0c23b87d7010e 0x1ec2f785ed0032)))) (q (q (q (w 0x11dc61c8dea8033 0x6403d85ed0bde 0x372c2ac80b0805f 0x34406781bb00fa) (w 0x10840758d5e806f 0x12401780371bba 0x78c54181df0fae 0x17bc00c847701b2)) (q (w 0x641e5807b0bda 0x31d420f8af68033 0x6603d80191396 0xbe0068d6f1ad1) (w 0x365a01bcfad11b9 0x21e7d5807b8e52 0x22645c81eb136d 0x1aaa00dc01b05f5))) (q (q (w 0x392418687cf1666 0xa3c1af840681b3 0x29d4724855505a6 0x20443e985031e36) (w 0x3ae6d9880b1666 0x111a076cee313a9 0xe0c4ac4103874a 0x5b65198ab90dfa)) (q (w 0x1aa20c0c2c90559 0x18ac401418789ee 0x27ba0cac4750c62 0x26ec361871b017e) (w 0x192c52f40bf832a 0x1e2a0cac2630902 0x2fc1224197885a 0x79e813890a835b))))) (q (q (q (q (w 0x1eb20fdc1f7130d 0x70a111c2630c96 0x7c444841c38436 0x7c444c424591a6) (w 0x15a400f425391b6 0x149c08684790ade 0x27fc74b835284ab 0x1ff412a425f8006)) (q (w 0x326468986d6851f 0x10ac0c1819f083e 0x165c2d1821b0336 0xace20f8abc854b) (w 0x86c0e082c18812 0xa9405f8a450102 0x5040a1856d02ae 0x116a152c42b001a))) (q (q (w 0xa6c7f082c38566 0x340a0815d0436 0x2fc29742d98856 0x1f4216833685f7) (w 0x3f5417d81c100fe 0x50410d815d05b2 0x70605f842b001a 0x7040b98ba902a1)) (q (w 0x10ac00681410436 0x71a0e0c0bf054a 0x86c03f82d98306 0x9fc131834c80ff) (w 0x121c61e8fff2032 0x10a423b84b708f2 0x1844040852309f6 0x43c59e8183038e)))) (q (q (q (w 0x54112829d063a 0x86c0a1845b00fe 0x4140a98155054a 0x340a081c1020e) (w 0x1fe16080bf0856 0x40620a9c19b0565 0x70613f8fff0446 0x30f40e0888b0261)) (q (w 0x43c59e84fb0856 0x18440e0c45b0602 0xa6c18e81730366 0x86c1e4822508b6) (w 0x5540c18f8c8367 0xa6e0c186108447 0xcdc7e982230382 0x66c03781b30436))) (q (q (w 0x60c0cf41c180e2 0x10b40e0422382aa 0x54c10d822308b6 0x504152807f0336) (w 0x706215800d0286 0x52160c0bf077d 0x116c7c780c51abe 0x31a062c0bf0436)) (q (w 0x2af20aec15d08a2 0x414024819f1996 0x3e3c06280150192 0x1a410d81c102ba) (w 0x1bc0a981b300c6 0xa9403f80710336 0x10ac00681430282 0x199c54e4049817e))))))) (q (q (q (q (q (q (w 0xcb421482c280c7 0x72a034c21b0792 0x2914040806f8306 0x41400681911abe) (w 0x2040e5407f817e 0x1346af8a450c52 0x13605f8105001a 0x13423581831905)) (q (w 0xc9c00a810500fe 0xbec10d8fd50662 0x10a4111404d817e 0x12403482fb009a) (w 0x340a181410436 0xcc428940498856 0x2fc0e4404d843e 0x1fe05f847680d3))) (q (q (w 0x2912040c0bf1589 0x2fc53e40c5817e 0x54e05f8b968287 0x2e6a0aec0bf1755) (w 0x2fc3dd4191817e 0x5e05f80168367 0x4200ac0bf0029 0x2fc6304011817e)) (q (w 0x72605f886a8383 0x30d210dc0bf127d 0x2fc498421f817e 0xa9605f85a88447) (w 0x332a161c0bf1009 0x2fc48a42fb817e 0xc7605f8dd08637 0x2e7a193c0bf19fd)))) (q (q (q (w 0x2fc6db432d817e 0xcde05f8b948663 0x39fa1a3c0bf1d55 0x2fc7174367817e) (w 0xdc605f8c1e86d3 0x1f5a1b9c0bf1a69 0x2fc40b43bb817e 0xf0605f88c4877f)) (q (w 0x278a1e4c0bf0be1 0x2fc18f43d3817e 0x101605f8f7c863f 0x1c22203c0bf1c21) (w 0x2fc2a34419817e 0x115e05f856488a3 0xbfa0a3c0bf028d 0x2fc2cf42ff817e))) (q (q (w 0xd5e05f835688b3 0xdba1d8c0bf0761 0x2fc107436f817e 0x11d605f86ea841f) (w 0x14ea10bc0bf042d 0x2fc3c44477817e 0x12a605f863c890b 0xba0a8c0bf02a1)) (q (w 0x4641d5402f817e 0x534347814e817f 0xff42234119899e 0xff621889448757) (w 0x38fc255c43511ad 0x12d63928990895b 0x12de4af87291321 0x1c6c4c844cf8866))))) (q (q (q (q (w 0xfc410b44fb9342 0x112c08185078602 0x3a7420e4513874a 0x422432483f105f6) (w 0x107634886bb042e 0x1c744d0806d1f89 0x133c25a89990c36 0x215c1ab452387aa)) (q (w 0x186c4c8871b1342 0x12d44cc852312be 0x117c22e84ac8a47 0x18ec25b88210fe2) (w 0x24a4131845d08c6 0x117e2918997099e 0x12b6231845d16ad 0xbcc1c181d10955))) (q (q (w 0xe9422f899b061a 0x21cc17f899283a3 0x235c0f481f303ee 0x1722291c1e312ee) (w 0x12ae3e484ab160e 0x26641bd888109f5 0xb1c69244fb896a 0x112c224839b0742)) (q (w 0x1f4c3b28a6f0a46 0x13ec4cb84ad1046 0x1c47f8995086a 0x266c4bb830d07aa) (w 0xe8649484b508be 0x1d943e081d114e9 0x98c61688230fa6 0x117c4cd846308ba)))) (q (q (q (w 0x28ec37e445d874a 0x1d5432483650d56 0x265412c825b119a 0x96e22f899b11fe) (w 0x9a41488295019d 0x2cc3248873119a 0x2ccc35686ab09ee 0x74417987bd0116)) (q (w 0x117c4cd830d06f6 0x1c7c34681e30c36 0x746494845d132e 0x20dc1bf830904d9) (w 0x7443d38a471572 0xab4346879d04b6 0x265415382c70e3e 0xf54004800711fe))) (q (q (w 0xe9422f899b061a 0x24a44cc845d132e 0x22541498f72800f 0x15ec0a488cd04d2) (w 0x1b6c37e86ff0c92 0xdfc086833d0daa 0x78c30d837b0706 0x264a004cab91466)) (q (w 0x26842ff86db0382 0x1abc37e87010d1a 0x344432486ab0e72 0x20dc0048259119a) (w 0x266c3d38a471466 0x22520e0c61b08be 0xcf40b883810292 0x15ec44e86d504aa)))))) (q (q (q (q (q (w 0x1fe437e87010db6 0x186c1bd8a331572 0x33c439414983c6 0x20e435784f70166) (w 0x192433d829d0292 0x11cc4668dfd0c82 0xbbc17882590116 0x266c18680070382)) (q (w 0x265c30d83a508be 0x2664494899f08ba 0x19ec0a4400783c6 0x11cc46686410c92) (w 0x11143e6800904b2 0x117c4cd830d000e 0x11744cb861b074a 0x1e4cc8929133e))) (q (q (w 0xe9400384ab0895 0x25dc18683a1133e 0x24a425a845f1336 0x133c25b84290d86) (w 0x101475d400787fa 0x186c60a886316c2 0xd1441884fe8013 0xd8c0e440b384a2)) (q (w 0x5260c186e10176 0x7062cd8183041d 0x1482003c007096d 0x6b42a58613063e) (w 0x6aa0e8c5eb1766 0x212c1b583ed1a8a 0x1f6c14b86d30db2 0x9e430d800f001a)))) (q (q (q (w 0xe1c161425188e6 0x11b43f2882f1182 0x93a12ac7db0c36 0x5b457786ff110e) (w 0xbbc3d387ab1466 0x10d411086db01d2 0x217c19986d509a6 0x22b416b830108a6)) (q (w 0x86c1fc86bd054e 0xb0c2bd84db0a1e 0x60c3368b3500fe 0x94412a853706c2) (w 0x1f6c14b864904b2 0x3400780350c36 0x11cc13c8277021e 0x1fc26b885a82db))) (q (q (w 0x197c10886e30e0a 0xa5c30d816d103e 0x5b623982790fb6 0x2e42128ccaf080d) (w 0x136c1d8807f0306 0x11cc21982fd1086 0x5b430d8d690fb6 0x212c12a853684b7)) (q (w 0x222c26d84c50026 0x35a4239843305fa 0x95612d816d0c36 0x11cc30d838f0db1) (w 0x186c1c787e484b7 0x14da136c25508e6 0xec412d826d0562 0x954239861b09b6))))) (q (q (q (q (w 0x11ac413425b8026 0x21d43f283f90ce2 0x20040d5834510f2 0xa5c30d825b00e6) (w 0x96e12a84730fb6 0x11ac21884c51231 0x1f6c14b861b0ce2 0x96c239825504ea)) (q (w 0x1c14196881484db 0xe3c36a86d900fe 0xa5c30d865f0422 0x2405986f484eb) (w 0x9b41c38395071e 0x1f6c239861b04ea 0x8e2004c25b04aa 0x222a059c7e5069e))) (q (q (w 0x96c05980091a8a 0x186c239816d04aa 0x51c34c81b28013 0x1c7c13883890bd2) (w 0x186c26d807f1a22 0x51e39e860c8167 0x212c0a3826f0365 0x4c43e85370166)) (q (w 0x129c24384c51006 0x222c38f807f0946 0x2430d84db0762 0x1b8c41587108167) (w 0x186c05984db0762 0x92c338883482db 0x3424742398d4a 0x136c4458531098a)))) (q (q (q (w 0x186c059846d0012 0x29941be81da84ab 0x183408681e301d2 0x1f842ba821b086a) (w 0x19746a0848f1096 0x363c2f4883d182a 0x222c25c871f08f2 0x11b400484db0762)) (q (w 0x1b4c05987e50fc6 0x5b412a84750c36 0xe4c3e1884a8437 0x92c2ba8dfd0ce2) (w 0x1c7c10d86a50472 0x1f9423684db0762 0x9540b6861b0166 0x186c26d888b13e2))) (q (q (w 0xf8c5f2842482db 0x1d2474b8611089e 0x5b45b086990dce 0xec405987e50fc6) (w 0x2ce30d871f09b6 0x276c11586e716f5 0x3a5c251852100fe 0x200a0b6c60d0c22)) (q (w 0x5b43f1873d0306 0x1a44059861b07da 0x5b600486970762 0x1f940a384a300fd) (w 0x1a5c1d8816d0daa 0x37ea0a3c0090c36 0x11ac306816d8ad6 0x1ebc5398bfd061e))))))))) (q (q (q (q (q (q (q (q (w 0x86e30d8009028e 0x76c38b8be3202d 0x1f2438184e68457 0x8ac3c28a1b1466) (w 0x134c32480e908aa 0x10ec61e84bf0442 0x78c21284371a82 0xf942278c650af6)) (q (w 0x1b6436d85e907e2 0x18342fb8b710c26 0x86c3ba874b0f32 0x1cc5398bfd061e) (w 0x2cc30d81471002 0x310c3828834828f 0x186c0b686d30366 0x5b630681470012))) (q (q (w 0x29cc5fe830f08d6 0x11c45fe41b38c36 0x20ba0d9c61b0366 0xfb4421421b8c36) (w 0x1f94413821b0d36 0x51c30d846d08e2 0x86e05981b30d02 0x1fc27284e102d9)) (q (w 0xafa0b6c21b0366 0x9a443e84310026 0x200c14882f70bd2 0x129c24388270662) (w 0x2430d846b1a22 0x6cc16d8681028e 0x260b6821b0166 0x2ce04c818f03b1)))) (q (q (q (w 0x1af20a3c31d1885 0x28c40ec416d8776 0x7bc1d182ce8367 0x1b1450e8e4a8437) (w 0x8bc16f422b83de 0x1fa11cc1431482 0x95634b867f0f8a 0x15d412dc5350475)) (q (w 0x11ac0628e4f0e1a 0x86c214898684db 0x44c47388a304df 0x255413688a311ce) (w 0x19b415c810f1b6a 0x9b62188435057a 0x3d8c12a818310a1 0x15c155425584da))) (q (q (w 0x30ec5e483851c86 0x9b60038a690f82 0x2352138c9111889 0x126c449887103da) (w 0x9de03e80b084eb 0x6d61058c5d0369 0x1c2e785cd1811 0x13d42e186de8417)) (q (w 0x54a13cc0a30b62 0xb04442429197aa 0x3fdc0f881ed13ae 0x2d2c36a41ed91da) (w 0x964001861b119a 0x28cc1c08383067a 0xec466f42ab9572 0x2cd412d42b180fe))))) (q (q (q (q (w 0x1c2c0b4425b8aea 0xc6c0f18d410546 0x40646fb89071c06 0xd2c0738479017a) (w 0x15e444e8643187a 0x14d414388a70db2 0x16e42bd84b908d6 0xb426d807304b6)) (q (w 0xac400486971002 0x2f6098861b0f8a 0x11cc32e8a8104a1 0x8ec24687db0586) (w 0x1cc26c802d017a 0x11ac34b84db1002 0x4c430d87c50562 0x1bec0768602805b))) (q (q (w 0x1e9c3d58a33155a 0x32c1858f9680e7 0x3b7403982ef0602 0x29cc0f184dd08ce) (w 0x1b6c1bb81691002 0x1b5441886930852 0x20a41a485b90586 0x43c55e82b506d2)) (q (w 0x343368b63005a 0x1f6c3248d7b0af6 0x11cc139802b04b2 0x2cd41d884db054e) (w 0x1ce24680090c36 0xec415885310ae9 0x2af4143903e817b 0x1cc05e84db005a)))) (q (q (q (w 0x304657402d8c36 0x11d4374889c817b 0x2f605e83568183 0x8e434586cb193d) (w 0x10a421a84c502a6 0x32e0c1854f001a 0x1a5c26d86cb0e89 0xc6419a887f0196)) (q (w 0x3d8c12a8183114a 0x15dc361807304fa 0xac5c580390062 0x239c12c901b006a) (w 0x261c219810f086a 0x15bc36c402b8852 0x1b0c016861b0fb6 0xac140827b052e))) (q (q (w 0x111a015d01b0866 0x1f244038449059a 0x2aec3c18a1b0efa 0x274453b84651aa2) (w 0x191c451887f035a 0x7a44618f211532 0xfbc08783f1082a 0x27044f089130866)) (q (w 0x10a44c3843511ce 0xfec0814039800e 0x1f7c3c782570932 0xc0c15687a10faa) (w 0x1f2417982f5060e 0x1e1c50d8b890f52 0x36d42328d510f0a 0x222c08789f30197)))))) (q (q (q (q (q (w 0x1c446181e90866 0x239c4c380390822 0x95402884350852 0x14d44078f631382) (w 0x406c4aa89e11226 0x43a038c3d50ce6 0x230c0f484330196 0x10a401c89870822)) (q (w 0xaf44738f631382 0x27844898051086a 0xf54339901b12aa 0x36d4137403993e6) (w 0x239c21988a3021e 0x18bc0868139025a 0x1b6430d8039101e 0x406c4aa86c300e2))) (q (q (w 0x2c1418080cc8073 0x6b43438dcf09ba 0x27cc6da86c910fe 0x8ac4518465001a) (w 0x1a5c4738955130e 0x1b2c659802d1ec6 0x136c20a874503d2 0x1fc7b181830d2e)) (q (w 0x228c09a870d0cca 0xfc447389870456 0x9541f784350852 0x406c4aa8433021e) (w 0x123423940718072 0x228c089821a8197 0x323c08781431b6a 0x239c0ce84150866)))) (q (q (q (w 0x3c006901b12aa 0x3d8c21489870072 0xac01c80cb086a 0x672015c18300e2) (w 0x122403f8435015a 0x3d8c0c188ab0056 0x1c401c800f001a 0x10d471f88e68057)) (q (w 0x185c7e684b90073 0x10cc0878db50c76 0xe043de87ef14c6 0x406c4aa8d63021a) (w 0xac1a8823d067a 0x1c64f98f610d86 0x24e43de87ef0071 0x3f3421984b9021e))) (q (q (w 0x261c18c80710da2 0x8f419e901b0852 0x11e47b0802b06a2 0x124425280bb1406) (w 0xe636181831ec6 0x186c34b87c5005d 0x40ca017c4330e3e 0x21fc18088a309ee)) (q (w 0xcd417980b509e2 0x1fbc21a88e708ca 0x19c49c87bd0f52 0x5450183190972) (w 0x35741f4806b1f9a 0x43c6da898712aa 0x110a033d01b005e 0x5045ed859d02ae))))) (q (q (q (q (w 0x43421a88e708ca 0x211418c406b92aa 0x18dc324806b0732 0x4341c287bd14c6) (w 0x185c3688d630ae2 0x25540878db500ce 0xbc4f98349067a 0x406c0158351047a)) (q (w 0xe40c184330852 0xac1a8823d005e 0x3d8c7b086c304aa 0x323c03f402fa036) (w 0x228c09a870d0cca 0x25540878465016a 0x239c015833d2036 0x60c7b18429130e))) (q (q (w 0x3d84361802f0866 0x1b0c01583e3086a 0xd4065402b9ec2 0x4e4016402f80e6) (w 0x29dc7de8602806b 0x2fa01cc9d106aa 0xd74105406784c6 0x201c37f86031586)) (q (w 0x1e1450d84951466 0x30ec6088c0d1802 0xc640fb806b824a 0x280c4aa89e1130e) (w 0xae015901880e3 0x1d4a039c53501ed 0x1c00540ad800e 0x2fe00387588017)))) (q (q (q (w 0x1352065c0070eb5 0x1c3ec40cd800e 0x3b6003890281cf 0x1d3a07bc0070fb9) (w 0x1c6974139800e 0x55e0038ca68287 0x3ad20b4c00704b9 0x1c746419d800e)) (q (w 0x64e00381928417 0x14a10dc00717d9 0x1c2c54053800e 0x35600380d48457) (w 0x37211cc0070ecd 0x1c0b140dd800e 0x8ee00382f882c7 0x109a128c0070941))) (q (q (w 0x1c0004255800e 0x96e00385928003 0xa6a003c0070231 0x7340bb41198b3a) (w 0x3860d380e082ef 0x1220bdc1cd02f5 0x5dc01b40498026 0x5de3128250806f)) (q (w 0xa320d3c1831b5d 0x7c405c4251839a 0x6fe2c181be8173 0xd04076c13901d9) (w 0x3d1a12ec3810dba 0xcac19289210832 0x26340208085018e 0x34ac0fa81f7110a))))))) (q (q (q (q (q (q (w 0x9be47681e313ae 0x1fc137859d1761 0x19940f18ac10e1a 0x3c2137c1ed1152) (w 0x4040e581c31a26 0x22144c680850306 0x275c69581f503ee 0x15d403f859d0b46)) (q (w 0x9bc078c535171e 0x22a433288ed03c6 0x78c07841c383da 0x7b4454866511da) (w 0x2a8c68d8fca81e3 0x1eb41808729157a 0xbc4fb8e0104c6 0x256c50285031db6))) (q (q (w 0x10ac026810f0306 0x22144c680ab010a 0x275c69581f503ee 0xa4062859d0b46) (w 0x22c0788ac12092 0x7b445489c70386 0xa636188ed03c6 0x228a026c30b1db1)) (q (w 0x7dc0f789d106ce 0x261c47385ab0512 0x742e780d481e3 0x5343018607093e) (w 0x1efc3bb8aad029e 0x33a41c08c0300ae 0x1a06ac11303e2 0x180c303801d031e)))) (q (q (q (w 0x2ab40a781d71526 0x44c0f8877715de 0x3fc3b887b4800f 0x7c40a680d70a9a) (w 0x97410d401d86ba 0x63c01185cf093a 0x75c54986030c0e 0x1dcc3bc8a1b1022)) (q (w 0x1c041c1835d003a 0x1c42a87bf169a 0x16440f8811301aa 0x7630d884a800f) (w 0x234a011c1fb11cd 0x263206ac95d03ee 0x72a06bc8ed03ee 0x1aba07fc0830846))) (q (q (w 0x4e412d414d9082 0x13bc2788025092e 0x96059818b0b7e 0x2ce09a8041016d) (w 0xf2a09cc10700fd 0x3e920a7c42f03e2 0x226a0a7c14f0852 0x10a44b2418f8722)) (q (w 0xb040a781c39796 0x7ee30d826883e3 0x16640a9852517a9 0x18446b6852484b7) (w 0x16646b6425b84b6 0x9be148861084bb 0x2040f6871b1171 0x78c12d81e504de))))) (q (q (q (q (w 0x63c0f8803704ba 0x3fc201bc42f029e 0x381c25481ed0e36 0x63c217803703f2) (w 0x78c08c8037829e 0x89456382b28103 0x6820a7c0370656 0x54420c80850ca2)) (q (w 0x55449380c7019e 0x116c0cf810702c2 0x40407f801682a3 0xa2c13b81c681ff) (w 0x67c0a881652092 0x10b422d83c301fe 0x59c2ba40ff883e 0x23f481183bf01e6))) (q (q (w 0x4b408080170106 0x69c2ba40178026 0x88c6c440f3833e 0x67c07980c502ce) (w 0xa2c7828e0e81e7 0x69c07f81510dea 0xf3407981650aea 0x116c1e18017152a)) (q (w 0x12465840f38856 0xf0c00b80f3026a 0x53c0f1803708b6 0x106c03d8fc0802f) (w 0x10a40a78017082e 0x12609a8c22802f 0xf14061818301c9 0x92403e806e80f7)))) (q (q (q (w 0xf0c082804900f6 0x78c01b8429010e 0xde00b8325029e 0x102420f84171f29) (w 0x53c00b8325006e 0x42c7418574802f 0x10a40f58642806f 0x1ca4044406f8102)) (q (w 0x5c04084291166 0x65a00bc3cb00de 0x70a037c6970c36 0x4d4022407b8102) (w 0x121c03f40458b42 0x7d42148fee8103 0x10bc00b807b0796 0xd8403dc285002f))) (q (q (w 0x4ec0548033086a 0x1ee21a807a8067 0x167481c8117015d 0x10c59f40af8e1a) (w 0xdc28081b108ee 0x5c664820102e2 0x1ec02081e1001e 0x10e421a843b015e)) (q (w 0x30e0f1813b0066 0x31e06784e3018d 0x138426f8cb904bd 0x3222072c00f001a) (w 0x31c07280c9010a 0x10ec06180c50d42 0x1040f084350872 0x4ec01980af00f6)))))) (q (q (q (q (q (w 0xb4098403383c6 0x3416081a280f7 0x10d40f0815f001e 0x4ec00b81e30152) (w 0x81480b40a98066 0xe4421a80af9fde 0x2a400b8033040e 0xa6416e80108067)) (q (w 0x2d12054c0d1038e 0x20c03f80110912 0x78c6244083810a 0x30c30a8a828187) (w 0x30e019801703c6 0x30c072c61503bd 0x30e019801703c6 0xcc00b81e301c9))) (q (q (w 0xdcc0dd804481cb 0x41c04140458c1e 0x104059817102d6 0x39409a80451506) (w 0xcc00b81e30186 0x11430a8f7a808b 0x116019801703c6 0x72a041d0251399)) (q (w 0x4141db804906da 0x4d4095832f0022 0x78c02080d10b46 0x2a0c7bd80c5010a) (w 0x5c01980450b3a 0x401439380d48093 0xafc36884db1f72 0x23f405482dd072e)))) (q (q (q (w 0x3c0068431034a 0x2ac06880a70062 0x3dec04281e30192 0x22fc3d340319506) (w 0x192c131801b05e6 0x1ec041401b8116 0x3c401885e30036 0x32cc29c81830092)) (q (w 0xc042d182e1026a 0x324055810f01a2 0x31404281e30082 0x167400b8a831ef6) (w 0x9d200dc033008a 0x5fc0ef80318582 0x6e01980170036 0x13c2ce83730c21))) (q (q (w 0x5c0f182751506 0x11600d84af0066 0x1040ef82c102fd 0x1060198017008a) (w 0x5c018c03102fd 0x69c2b940458066 0x4d4007861106e6 0xdc0f180450b3a)) (q (w 0x78c02281350b3a 0x3ee201bc041001e 0x1d2c01487190d0e 0x101427086a1001a) (w 0x5c414c801105ba 0x1c3403f80c70166 0x4d40b581072092 0x6c7bd81df0082))))) (q (q (q (q (w 0xdc0f180171506 0x190a020c1830066 0xcc01b80458f2e 0x1c6c82f4049802e) (w 0x12420a80298052 0x77c09a8f7b001a 0x12600b8033006e 0x4d4006874b0051)) (q (w 0x314111804909c2 0xdc0ef80410036 0x275a00dc0170066 0x8c4e8402981ae) (w 0xce37186d68047 0x18ba01bc5191315 0x14440a94041825a 0x2bc0c186130c22))) (q (q (w 0x57c00b81e30722 0x1a8c0ac4049802e 0xa140208cb1014a 0x1ec80b86430406) (w 0x124099801b002e 0x60c81c404f8d86 0x13e024804f0b3a 0x78c0f483f71579)) (q (w 0x1242ce804f002e 0x12600b804f008a 0x78c0cd807d05b1 0x404039404f8092) (w 0x6c0f387910332 0x5c7bd81df0092 0x105438d80288037 0x3dec00d804f20be)))) (q (q (q (w 0x6e00b8a830092 0x5c00d81450061 0xa408c81c48053 0x10d400b81e30036) (w 0xa7406340178092 0xa634b87988037 0x2032018c0cd17f5 0x161c81640498c2e)) (q (w 0xe1419e876c809f 0x3202039c2631dd6 0x186c05e407b89ee 0x216274810e80fb) (w 0xbd2052ca3f136d 0x3162053c2330462 0x5b2054c6e90842 0x23c45e440ab8646))) (q (q (w 0x95c0658818815f 0x2c6c03e8abc8167 0x31e0048b1a8187 0x434092802d1d21) (w 0x27ec4678e0e8193 0x27ec4678d96819b 0x35e105875481ab 0x31c2061c0c32031)) (q (w 0x3e1c11c85c10b7a 0x25942818437021e 0x1ca40e6896711ee 0x3c61ec80f881cb) (w 0x36ca072c0e512c6 0x1fb40eb8bfb004a 0x32415587851012 0xbb44b285031636)))))))) (q (q (q (q (q (q (w 0x259c47b89731282 0x30c07287290d86 0x40c1ed81d6804b 0x32415587cd0f0a) (w 0x27144a483a51636 0x1b0c072802512c6 0x405c36180c70186 0x7340048044804b)) (q (w 0x9658d80250d86 0x233468881390541 0x224a061c3b10c36 0x177430240c98bb6) (w 0x8ac11d40e589f2 0x3941d6875d01e7 0x3e611c80f881ff 0x1f440008aad0d69))) (q (q (w 0x189c60740018a06 0x162411d41018c4a 0x3de0728bb701ee 0x244a082c12103b5) (w 0x6d2085c2310b4e 0x15ec2424117862e 0x1abc16986f88257 0xebc1d984411bb2)) (q (w 0x8741fb412d8c96 0x18343468186826b 0x1c0436d857b0e8a 0x1f3c5198b331c2e) (w 0x4e632584470f9a 0x297209dc7e909f9 0xb04110831d1766 0xeea0a2c5eb035a)))) (q (q (q (w 0x2da47f786c70dce 0x60c27580cd029f 0x54655e8b1b017a 0x1b420e8321010d) (w 0x2c7c3424155887a 0x17ec0a88e912006 0x5460128fff04fe 0x25942f5813b01a9)) (q (w 0x35655e8b1b02a2 0x3e647b896701f1 0x1f4c51987cb0205 0x325c40888090622) (w 0xa0c47b896717f6 0x60c7a48f45010e 0x45c4488fef0432 0x3e44a082ed000e))) (q (q (w 0x259c0708abd02ea 0x354286864b11ee 0x258c2e085c50b8e 0x947ff827f02f6) (w 0x3a448018114800f 0x947ff85fb000e 0x17142e380d50a1a 0x1e0bd89630b82)) (q (w 0x43c74282551081 0x38647b8967086e 0x1f3c1f88b3316e9 0x384176844b0272) (w 0x192c160886f062e 0x17ac0128fff04fe 0x58c3f940e1957a 0x10dc087830d1c82))))) (q (q (q (q (w 0xada07cc8f712ce 0x494412857b026a 0x3a4407c894105da 0x1c4b285eb01c2) (w 0x17142e380d50a1a 0x5ec55e89630b82 0x1e0128fff04fe 0x43c0668f11029d)) (q (w 0x2c6c21b80bd0306 0x5542b140cd957a 0x2c6c0e680a9019a 0x2a613f817b157a) (w 0x2a4066c0f11381 0x35639483db07c2 0x15ec12b90070aed 0x28cc0a187011032))) (q (q (w 0x1f3408681211432 0x23bc0818b6d0f92 0x270432580d50ac6 0x9fc53f86c30152) (w 0xf6c1ef80251ffe 0x2a6394890507c2 0x23e427b80dd1441 0xc0473c8ebb014a)) (q (w 0x3c44051866b1fde 0x73421b810f0902 0x1ca448283e107b6 0x2af458d86911d22) (w 0x3ce44778b6c814b 0x29406640d58ac6 0xf7c1ed80a901aa 0x947ff80070e52)))) (q (q (q (w 0x201c34240078d86 0x2a612a87f2814b 0x2da43a586cb179d 0x31f422340cd8d22) (w 0x1314194907681ab 0x14142ef86bd1fde 0x47439d800d09ee 0x1cfa06ecb1b0d22)) (q (w 0x192419386350306 0x6bc1b8821f1872 0x201c06e89650f5e 0x1e1c50d8b890fde) (w 0x43c7c381d90f0a 0x1a4405e84370c2e 0x258c4b58973039a 0x4b422440dd9636))) (q (q (w 0x6cc50d88410f92 0x3e1c18681d900a6 0x3744b78437021e 0x25cc47b8967039a) (w 0x37653f896b12ea 0x10f40558c6710dd 0x44c74888910cca 0x286c0eb8c3b021a)) (q (w 0x73434885130f92 0x214c7c140ab9282 0x1d243a586db0d1a 0x25ac4b9896f0c96) (w 0x2ccc556803081c3 0x1f3c3e885890b1a 0x140c325810301aa 0x3560c180e08063)))))) (q (q (q (q (w 0x354748900300d5 0x259c2fd803107e2 0x250453f896312ea 0x25ac4b9896f01ba) (w 0x3fbc28b860c80d7 0x1b9c28e815300fe 0x1d2c3a4868d0d2e 0x2c6c0c1813907e2)) (q (w 0x352c0d682b681ab 0x3a44092848115b2 0x734035896501aa 0x25044b5897512e6) (w 0x2c6c055896f01ba 0x1c06e82ed12e6 0x1ae01289750d86 0x316c263800d151d))) (q (q (w 0x1e0403f81af09ae 0x2da43a58c1d0dce 0x10dc34880bd019a 0x6b443d400d8306) (w 0x406a055c9cd113e 0x2af458d800d01e2 0x2f40248a9a801b 0x12407890188093)) (q (w 0x2e243f78e6309ee 0x2c6c0ec87850f0e 0x3ec7ff8481157a 0x4062006c00d1d22) (w 0x1bf42a283f30802 0x3f438081030a26 0x286c1808a330f92 0x2c6c0ec81b30f0a)))) (q (q (w 0x26e4482827f157a 0x107409f40498e52 0x1a441918217165a 0x35c60140dd80da) (w 0xf5c1f983f5062a 0x241483c8031195a 0xc632587291372 0x3a4402784811821)) (q (w 0x190c0d680d51f4a 0x3fbc06e90190062 0x28c0498099021e 0x9fc53f8abd1636) (w 0x3461e88ef0092 0x1c03580251ffe 0x78d86 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53337788649276247780024124474197803037),(1,1917106),(3,74960485203569018073776159),(4,129208120254578),(5,1805962143481282566),(8,98967590600839),(10,98967590600843),(11,1761313),(12,9335137991967364071457),(13,70427492918818678030581896),(14,8671010161618616500370),(15,14362787926),(17,8855446067260836151329),(18,1117019714067316767),(19,136904970133685),(20,1139547610694779085),(21,16107888752),(22,1058472920454709362),(23,1058472920454586482),(25,136903493566642),(26,8671010164365583343730),(27,9150449838560012861473),(28,106394327572166722704310384),(29,130568453148416927244681254),(30,123707273224246),(31,15705309280),(32,126458266853523),(33,2039994),(34,1008911882130800673),(35,75264635322574959376261330),(37,15705317591),(38,1360122824748253201),(41,8782530966035846037480816169443342),(42,36572404367797585294180384),(49,9187564034427402395801),(50,1916992),(51,93696215596118192817561625),(52,1085496717980836020),(54,139104395567159),(55,9335110974216817090732),(56,2765619107595204950145381918234197714673066010),(57,886458763679773548573985464342),(59,12987016787981905887309),(60,8154402232967904018479),(61,596758430023418982762189094944),(62,139104396075239),(63,14228750536),(64,1040449725651321031),(65,8486511185786645037089),(66,52592442554294571972681750),(67,102266662387880),(68,1008892084478025759),(74,4169428079252425007121),(82,15200662105624071036960),(83,166029410197518),(84,829450051864983567370354417681),(85,9335088385292863995920),(86,1787947744971800582),(87,26296202859673312393682958),(89,34458297014635613919461382),(90,2398324455051618361358),(91,7969808679346279465096),(92,3579060207450853728281),(93,139104932823256),(94,139104396075234),(95,1823976541990764550),(96,1117021915708014773),(97,5030631863957386464617981912785049),(98,119311441690777),(99,127008694026354),(100,846809020918896792027456340023),(101,1841990940500246534),(102,76473450479735696176660654),(105,886440030384621484789832400926),(108,34156139369243294849949728),(113,7896026205551422775430),(114,1585335794821341216),(115,1787984033285242952),(116,1058472916629209118),(117,168798831366707087146093347214982329401372),(118,247613398103517339262421909510),(119,26297162157928485549760526),(121,1010265462141132823406598946841),(122,103371643899066700337438802),(123,123323420671536547930841120),(126,76473228853040000707387482),(127,479138343840596636246881671159805177495577),(128,202317723639905),(129,11806461178467179749408),(130,10551785325735635435527),(132,3837386685927330725902),(133,11142914320168420458531),(135,1425454),(136,31133049921837739807072278),(140,123709487841433),(145,1302574),(149,123705595404377),(150,500916249596007452945182747851300016693282),(152,1917143),(155,31435871780642546117820438),(157,9335169526511544574121),(158,963870386419859479),(162,9335169517713907490961),(163,9187491979584224264337),(164,139104932995287),(165,31131906138136776894832665),(166,1945617168411000880),(169,123709622509772),(171,7626493056676983223126425174900808),(173,15200626059232449781792),(174,132506252378321),(177,1072086299564922611997169942559),(180,255045873156951779398740230154),(182,1085497266796888209),(183,9150449851753615007760),(187,4132543599405718667321),(188,9298240006267967471788),(189,102265050619931),(192,10994750418568285085706),(193,1810647),(194,128658295873575),(200,136904298930380),(201,222846737750257574251306500102),(202,299615645461891783583664103471),(206,14942074387581001416719),(212,2398324453952106733582),(213,1058470170803470504),(214,139103321661585),(215,1085492319867273425),(217,19647110820264355939172366),(220,1080966171660525626),(222,15704719384),(223,3800466176179932749849),(224,1121528813803282647),(226,1013428126544494616),(228,136903762043084),(232,9335065914028267380889),(234,31131869222130632009891854),(239,1008911880251703329),(244,105563720744993),(253,8671014676762847461544),(254,15704965174),(255,9335169499568207233057),(262,5030631862445970836595770831593519),(263,8892366595152122937559),(264,1121525514999775400),(265,14508844000472858901004305),(269,34456525915544701768908806),(273,14832836817),(274,869298093518168209),(276,8301904116411758010391),(282,247723820377620494),(284,279804675603069025059223126047),(286,98416089710726),(287,124804368777350),(289,14905419600110310195234),(290,6862900447730471485473),(291,9298240006262598221958),(295,819738701105192983),(296,68008977255345157205909527),(297,711652310518546465),(298,1072086299564918101250582765585),(299,194621209395299),(306,9335151502765642449052),(307,12618036865013211652127),(308,8560329705972183711912),(309,15704752156),(310,71946777681972486200700469567958466566),(312,9187523510829668024489),(314,864778000075456545),(316,3357699273068780970006),(319,1523832),(323,124259243876499),(327,1932160251974828183),(338,136903761952921),(341,15533198908101577072662),(342,10994736881380184383498),(343,9335174029561348718773),(349,9150404799260976144438),(357,7626800101776549316084055187292256),(359,16926990828142991851642902),(360,297137347494716231541116469282),(362,14362001441),(368,9150593972440189042721),(369,139104932290707),(370,139104932823213),(371,4665484102188652763256395961466894),(372,9150449851754554531870),(374,9150449853955188408377),(381,139103053611165),(383,1121520013012082833),(393,11806461178465904492561),(396,9150666030035837517881),(398,123709286916241),(399,132506251927705),(403,1085491220020134100),(410,2398328957002448101393),(411,139102785249468),(412,931005871429635980159749652510),(413,31435871654542306642878486),(417,11289920815357093109778),(419,1121520016233332893),(420,12550840499),(422,36574175471417937675730958),(425,837769598330101906),(435,123705595469969),(436,98967590625448),(439,1139547610426384600),(440,76473708761179823500034248),(442,1139543212648267964),(444,931005871429744064899861381174),(453,9335174029561080193193),(454,9187564045425673175214),(456,123709487775768),(469,8296297847301297351307029624668192),(472,129208120189132),(474,5030631862445970881631764957560864),(476,9334903784441547784225),(477,132505379938449),(478,2730433400723600564246),(480,117659825176744),(484,1139534415279677585),(489,1139543211977146528),(499,121510397894811),(500,1139547610694828214),(513,9298194926832661831741),(515,98967590600871),(517,31435871731103500308176927),(518,1288132299912896534),(543,1008911879848075288),(552,1139547607003398312),(554,1013393482733314071),(555,1139547609419382956),(556,614090803705659089028242792512),(560,465523393786755840861655188370248951742470),(562,1080950779504091151),(563,16913268832),(564,4665404862538723675837768451358734),(567,76473708761182572614697112),(569,129208120033446),(573,436896997509955606),(575,74962256293718157952106630),(577,1035914782559297551),(581,1117015867252736089),(585,72542633375177580191539238),(596,139103321989277),(600,139104932790441),(605,1135033562148757543),(606,1916979),(608,12175328519691929477130),(614,1616854395612930118),(617,1116998272919207993),(621,129207784546474),(628,34155733468806181718056982),(630,36572035396880715940618265),(643,1139543212646965297),(649,792358098593123057195991621664),(650,299615645461810701747874029590),(655,1008921229120831632),(661,1080992018707652811),(664,14430150867),(665,14295916691),(672,9187491977384999256209),(681,1400660170740457503),(711,34155733468816078933450784),(714,136904634458325),(726,9335137998015013798062),(729,34156139337718097458356256),(731,412439344547089440561368749610893110755334),(744,61146921975065661993044060364001869858),(746,13577312604387119996975),(747,13208337187767973240879),(748,9150296712869919252510),(752,12618009843414642122777),(753,12214255649),(754,1950084479322415126),(762,15705006227),(763,1139539913509404845),(764,299616552525263421529146122272),(780,31131869222130632009965590),(781,15772475619),(782,15705358563),(783,15436898419),(784,113643491678320666228826199),(790,1531950),(799,11437373171306787553299),(800,9150666051479267647654),(801,15033909344),(806,118211593429015),(807,827030392408698227363630276622),(808,118211527385238),(809,1085491219214500000),(810,279794095989347741577211330592),(811,34154552733070276633559071),(818,118211795427478),(823,9150634525731381903510),(826,1504246260704862239),(827,139102516641949),(828,16912678936),(829,136355549880457),(833,225322014140726817328243908630),(834,12987052816778924843040),(836,19647110820272602343530518),(847,1121528812594897041),(856,12987503189936136970272),(858,12987052816778589241376),(865,115),(866,10551785333982039891993),(867,1139543212648169641),(869,16443531475),(874,16376414386),(876,15168323762),(880,16980582645),(881,16712114389),(882,16712114357),(883,16980549845),(884,16980549813),(887,1917121),(888,626472622171607639805522198643),(889,8486322008206566809616),(899,1008905284121591904),(902,118210990121095),(906,4685796232327918672648607372558470),(911,129758144553130),(912,9187559533578634264657),(917,1139543212647424061),(919,1035946675981140177),(921,1504253408939999246),(922,34155733405747540530479118),(925,106397794988027802357596174),(928,1139543211641364653),(934,6957173539756478022558477596229657),(936,36573843362457421347078166),(938,14315123789751604543522),(939,2312442300355490579888528234397714),(942,15089887040847405711394),(943,12618117938603604238358),(945,14508844018487257410486286),(946,3547439),(951,139104932872402),(954,1139544861915750605),(957,1292558934397468686),(960,9150670557827942711496),(966,139104932741298),(967,14647165183078376472610),(968,102816350814342),(969,107295856132375647535620130),(970,1135043460707549394),(972,139104932954332),(973,1085496718383489169),(974,3186987),(975,113647623771502378138214455),(978,19647258394225192691089440),(980,3481903),(982,34155991687194967395319822),(983,139104060448981),(984,3186995),(987,9187559539076864073941),(988,3383607),(992,3547447),(994,139103389278421),(1001,3547457),(1005,129208187412678),(1009,15168413909),(1013,1121525515335426249),(1015,3481935),(1016,3514703),(1018,100957481266341228285886534),(1020,3449175),(1022,3514711),(1025,134155586945236),(1037,2941281),(1039,1121530463406276790),(1044,136904365793461),(1046,1020139065046356348182167224352),(1050,1058473471284789448),(1053,139104932954300),(1059,1139535512979595432),(1060,136903292051637),(1063,118207567044679),(1067,139103389049013),(1068,139104932823228),(1070,139104932790456),(1072,11437373169657520209951),(1076,1914087023150120998),(1088,1139547610694869174),(1091,708176662587380121594640662619),(1094,9335156013513639256230),(1104,16912957555),(1115,9150670557272549179526),(1117,1139547610694394013),(1119,127243907094936548807204902),(1124,139104932921560),(1126,129208187412646),(1132,1058472920387731590),(1138,139104060145845),(1140,136903694655641),(1148,1117015858930720855),(1152,16624574865262352122691598),(1158,1445722008624758840),(1168,1135006073687965820),(1255,7084369463005371957271),(1276,7084346956007787978896),(1278,16644915320),(1292,3383655),(1293,3383583),(1297,1364647868610920486),(1298,9150621011627119288416),(1299,69518842983037269615321177),(1303,2941215),(1305,3449209),(1315,3383599),(1327,36573843430029008950460454),(1332,3547423),(1335,11142297321521979711530),(1336,1022419930287661190),(1337,129758144512209),(1338,11806425149669892284448),(1345,1008911880251637793),(1353,10551974489564368805902),(1358,1121523864993988761),(1360,19647258394216945615552526),(1363,16913317990),(1366,3514721),(1367,2892097),(1372,3449143),(1373,3579078221848289452046),(1374,2064570),(1384,2810167),(1387,2810143),(1389,3383639),(1390,3088727),(1391,2547999),(1393,9335137998014946812064),(1397,9150593984536427307062),(1410,19647258394225192422604814),(1411,3383631),(1412,34155733468821026131673119),(1418,2941271),(1421,1917114),(1424,13208413754460270542886),(1425,19647110820264355939139598),(1427,14508844000472858901004302),(1430,9150670557827942449320),(1433,3481969),(1437,11806208971939372072977),(1438,86871082655759),(1439,1116998273120780461),(1441,1035927975893524519),(1451,13208332681418425950255),(1460,1139544862318485724),(1468,11437445227251558137903),(1473,1080969473349263407),(1476,3449191),(1491,9187577558973267247304),(1500,29319845722916825407553568),(1507,8855256894083166642233),(1508,10551929453568162258958),(1513,9335174030106943537182),(1517,16926990841650492131688462),(1519,11806479192865420607517),(1525,29319698144468883111936022),(1528,29319698112917294823981070),(1531,131953878524016),(1532,1657386792527863856),(1533,1585329197751697440),(1534,129758144512204),(1536,26296202859679909463449626),(1541,26599578134303431016497166),(1549,819750800968704143),(1550,9335137998014275797193),(1565,10551929453568162258970),(1566,12483739702),(1570,1121523315976634537),(1571,130307229155533),(1585,34155991790804699544371238),(1590,1139543212648243404),(1599,299615645461891771489036132384),(1603,1657386792527601681),(1610,1117015867454570701),(1615,1139544860908806301),(1623,1139543212648267957),(1633,1121523315305160857),(1642,16912924726),(1648,1080963972637270070),(1678,864777994169081871),(1679,1292595222442418224),(1681,1288055334031802390),(1688,117269494144196338226946082),(1695,119311374639250),(1697,1085496716772876464),(1704,10551947455322220896270),(1705,8486213898726973644817),(1709,571996609764109550677930729494),(1710,1139539913509134509),(1716,8523413684433464967302),(1720,8855274904080005603375),(1726,8486511180284925698087),(1731,12617969311018801094687),(1738,16912728094),(1740,1035914781552861214),(1741,1288055334098952214),(1742,864790096045736000),(1748,1035945574924869696),(1751,121510397894802),(1754,8855473083357954695207),(1756,888878731603387024313852297264),(1758,1139543212648366256),(1759,1134986279256858705),(1761,1008925627905581208),(1763,435806883542358030672054009992),(1766,72544035498842526474166311),(1772,13577348635934797389872),(1779,12483543070),(1781,15704768542),(1790,9150666051479267508390),(1791,31133049948863736691679246),(1793,8707921672960638042284),(1799,124806650757288),(1807,123617129618052973334986786),(1809,13208413754460270772262),(1810,4464580488031405129753),(1821,9150620988537844391975),(1822,34155733486820580227538966),(1824,12322888959833321889823),(1826,1008893184392421391),(1828,11806425149670160719904),(1833,1771099121151472033814),(1835,2398328957001978265617),(1838,8486213926217247629345),(1841,1504258906229702670),(1849,1040455773099180175),(1864,14362820694),(1885,1139543212648169648),(1895,1585388572453380128),(1901,2064618),(1902,16913006656),(1906,14206428078128464511811598),(1909,13208332681419566800943),(1915,626472924513693461712236642456),(1917,819741997224288271),(1918,1085496717980688557),(1929,1139543212647907409),(1931,792356585258722879859044245536),(1934,1080969470195408960),(1935,34156139337732941200875552),(1936,1080949679992332315),(1943,31435871654537908059422734),(1948,963870381855465495),(1961,65288783413198209518993543),(1963,34154552733070276633559054),(1966,113643491624268673533354039),(1969,16913399920),(1972,1121530463137374361),(1986,1139535513248047272),(1987,837756396002205711),(1992,138554169868318),(1995,16912613392),(2002,12483493912),(2005,98967590600794),(2007,1080990361923018823),(2008,9150422813660022513722),(2012,8634085138376321482785),(2022,1058470170803527819),(2035,1504255606821888014),(2039,12483428368),(2041,9150666047630171045977),(2047,15436562534),(2049,9150593984536695742522),(2054,37222603098597377640259602120770150536),(2059,12886425664),(2060,16107651184),(2068,9187564043226314383574),(2075,14832722058),(2083,4665429632826924035383116312084502),(2090,571996609764109550677863374870),(2095,1008911880251195425),(2097,1581102),(2104,11437526317883373985814),(2108,131947905630289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x405c003872d1579 0x1c0e68044800f 0x3fbc1b38fa4801b 0x7cc0e681e9001a) (w 0x1e80b800703de 0x2ff46228695080d 0x186c46680690762 0x1c3a006c659004e)) (q (w 0x1fa013c6e5078e 0x27c08240318dda 0x2044534864e808b 0x2ea024c807160e) (w 0x39a027c0290392 0x1fbc3f384f308fa 0x76c39a87870982 0x1ae32f807e80d3))) (q (q (w 0x24e36180090ddd 0x35a42fb806f0101 0xbc30d842d0f8a 0x60c21586ef157a) (w 0x10b404289c080df 0x1c744e386ef00fa 0x20639489b711f2 0x1f4216808512dd)) (q (w 0x400c4b286ef157a 0x1bc74881250102 0x10ac61e80930086 0x32541d8406f8d86) (w 0x7741ee877a8103 0x24e05180859202 0xc9433d8c1b019d 0xf040fd8dfd0a56)))) (q (q (q (w 0x3fbc37482250356 0x19dc0fa82531006 0x2af43218089083e 0x1bbc30d80430e52) (w 0x5c0f181cd0856 0x2af2044c42d00de 0x1bbc30d80998b5a 0x3d4a044c42d0112)) (q (w 0x356c6b4867b0732 0x20423c84730fb6 0x10c13f82792006 0x178c09281e312c6) (w 0x91400b82d50856 0x1bc0448965039a 0x26458d861b021e 0x1be2168b1b0c36))) (q (q (w 0x1be03786c3018d 0xbd2044c2370165 0x9fc5a1864b1446 0x74c0448fff2032) (w 0x22443440998242 0x192c1c2809d0f7a 0x406413f8b4303aa 0xf8404c809f9ffe)) (q (w 0x19cc0c6818907be 0x2fc204cc7290e46 0x41e4051834d109e 0xbd415480888167) (w 0x1e1c5c487a90c6e 0x2ca063c1d90f0a 0x4064321827f1686 0x4340928e911ffe))))) (q (q (q (q (w 0x10b408780990e52 0x2ce215806f0dde 0x27404b833f0111 0x192c04283850c6e) (w 0x3ffc80c827f1686 0x75c3c28ab91712 0x19cc21580990166 0x1bc216810f0dde)) (q (w 0x10ac61e87290e46 0x10b404f810e810b 0x494377867300de 0x10ac2f1801705aa) (w 0x63404287290e46 0x2661f083df0312 0x24a04fc06f1379 0xb54092809f04c6))) (q (q (w 0x26421585e3002e 0x214394842d021e 0x60c20f8374810b 0x3ce404ccabd02f6) (w 0x186461e40b38856 0x43c037842b1ffe 0x1ca41ef83e10166 0x31c22680fc8167)) (q (w 0x46c34880a30e96 0x9fc0c18b430242 0x10ac7ff8c3d157a 0x1c8c393872900de) (w 0x31e394842b1e72 0x1ca461e8b430125 0x31c037842b0127 0x1bbc21680b3021e)))) (q (q (q (w 0x75404f4085810a 0x1ca40e783df07c2 0x178c00b82d5024a 0x10b4087842b010a) (w 0x4940378092813f 0x2142f1801705aa 0x27c216810f0856 0xe0c1ac821a810b)) (q (w 0x15c131809d070a 0x2fc42e3896280af 0x11e42bb857b1612 0x3a440dc8f87069a) (w 0x25940e6810d024a 0x98c4b7804312e6 0x10ac4a0842d021e 0x27e037808512d6))) (q (q (w 0x1f040eb805703b5 0x16f403440b394d2 0x1cd42a184cb00be 0x3e1c71e84e91dca) (w 0x734339809f0372 0x98c4b7896512ce 0x10ac4a0842d021e 0x1bbc037808512d6)) (q (w 0x1fbc33a906280bf 0x6e43af84810ff6 0x10c4b9806f12d6 0x250400b82d5024a) (w 0x2144b2805f0856 0x228421686f080bf 0x1cea034c0430c3e 0xc044b18abd1e26)))))) (q (q (q (q (q (w 0x1ea43f7880705e6 0x3e1c0ec87871436 0x264216810f04c6 0x25ac0e681251d22) (w 0x2594215894100de 0xd0a04cc08500be 0x1ec41c282ad000a 0x1e143aa8ab90f3a)) (q (w 0x3b94162839f0752 0x3e1c72982cf1b36 0x1a4216810f04c6 0x23dc4b381cd0132) (w 0x10ac4a0806f12d6 0x17c042804312e6 0xd643ab405f8ce6 0xe141c182c501be))) (q (q (w 0xbd41798d2320e2 0x1ffc3b28a690f82 0x43c1318f870ebe 0xb5421681250d86) (w 0x259c0e6805f002e 0x2504037896b11ee 0x10c4b989650856 0x3a4202fc6ef010a)) (q (w 0x49422a82290232 0x1a6215894100be 0x35c444881ad1579 0x43c1318e5309da) (w 0x10c4b98069085a 0x1bc215896b1282 0x8a408c406980be 0x10ac61e8f39049e)))) (q (q (q (w 0x5ec049408580be 0x10ac216810f0952 0x2af4042805f00de 0x21a034c0690e52) (w 0x2f409d8f8511ca 0x30f455e869100da 0x10c034805f0856 0x25ac04a886e80d3)) (q (w 0x38947d281ad0126 0x5ec216810f04c6 0x2af413f84a90c96 0x17c0378fff2032) (w 0x178c00b82d5024a 0x29ca042c42b00d2 0x2b8c3d78781035e 0x21455e80878d22))) (q (q (w 0x1a40f1805f00de 0x19a02fcb1b0086 0x1fa033c7ff0f82 0x17c6f340698cd2) (w 0x1be1a986d480bf 0xcca042c23f08fd 0xbac058409385d6 0x27e175838c8133)) (q (w 0x35a2058c2eb04d1 0xbac70140c785d6 0x35617585ac819f 0x7ea06bc2eb0e29) (w 0xbac06640dd85d6 0x37e00b82d4819b 0x1c4202fc42f00bd 0x379a018c65f0062))))) (q (q (q (q (w 0x1f32003c05f000e 0x257453a80e1917e 0x192c02f837b05da 0x1a073c26312e6) (w 0x17c80b40f18246 0x29bc1ee865481f3 0x291c186826301ce 0x3c47ff8a750f92)) (q (w 0x39e07c83a52032 0x1fd431f80ad0fcd 0x208426687c10fe2 0x1ca402d80a11046) (w 0x98c63181091642 0x261c78e8da90c96 0x257447d898312fa 0x120452f405b80be))) (q (q (w 0x16041d281948143 0x37c02d8fff2032 0x19cc07880e7002e 0x15f42c280ec81f7) (w 0x47c093809b099a 0xcec79785d714be 0x35f4512830d0902 0x24244e489cd13a2)) (q (w 0x37c02d83a501f6 0x19cc1bd80e7002e 0x1ad202dc27f01e2 0xe0a03dc58100f6) (w 0x98c5ab80cd0c9a 0x35430b8fff0306 0x273204dc0f100b6 0x26c00f807b1dd6)))) (q (q (q (w 0x1f443dc8a19155a 0xdec28983a50f92 0x3c406a86170d22 0x26e13f80f900b6) (w 0x2134222872b0dfd 0x3bac4118a190fa6 0x3361d280df0602 0x3346de86490141)) (q (w 0xe942c08fff04c6 0x190c06a861701be 0x3e404d805b01e2 0x32202dcabd04fe) (w 0x224711409b9b52 0x8402c80db12de 0x154179838307ba 0x1ee4523826314de))) (q (q (w 0xe9422587c91432 0x29d43e9803a8043 0x406201dcbf70c96 0x98c01d8021061a) (w 0x3ffc07c83a50ce6 0x8544fc402181e2 0x2cb40ae837115c6 0x1b4348813b0f5e)) (q (w 0x1c02d805f0042 0x15ec1e44021957a 0x120404a8a5f1fde 0x3e41d282630c96) (w 0x3c406f8fff2032 0x21c02d80070042 0x2af401081e300b6 0x194c28d887a8043))))))) (q (q (q (q (q (q (w 0x9fa01dc3010616 0x23a422b40218042 0x60c02740599176 0xa942f78028809f) (w 0x10c010405980b2 0x144c557807a8043 0x22442b7905480b7 0x434099801d1f62)) (q (w 0x3a41bd802d006a 0x1b0c30d805f004a 0x3a203dc9730042 0x8402f80250246) (w 0x400c2c740878d86 0xbb44b7896500f6 0x3541bd805f12ba 0x1ee010861b010e))) (q (q (w 0xbc016803501ad 0x11e406340358c36 0x286086812f0ace 0x19541eb83dd0f49) (w 0x1e7c46640c9861a 0x3243e682591466 0xe9480c864314ea 0x7c30d80d501f2)) (q (w 0x940748087006a 0xdec01086c300be 0x84004827f00f6 0x2c201acabd0d86) (w 0x186c33d88cd052a 0x2cfc149840680f7 0xe0a058c171016e 0x2c408680a115a2)))) (q (q (q (w 0x28205bc37b04b2 0x19240b88f5d15ba 0x10fc05b88cd0c82 0x78c30d82090b02) (w 0xe941bd807b01be 0x31c14787be8143 0x4a40978383003a 0x3a412c80b1021a)) (q (w 0xd40f1805f004a 0x21c30d80d500f6 0x2de1bd80210d86 0x33c094888d00dd) (w 0x1904126824b02e2 0x9407480b71bfa 0x1ec01a81e300be 0x1b0c043861b01aa))) (q (q (w 0x190a037c37b0042 0x17c01280e90142 0x204043861b01aa 0x1b0c0108035002e) (w 0x14dc00e40a181f2 0x5c40b98129020e 0x82421f806f0732 0x3e405089d503fe)) (q (w 0x17c01280e90102 0x1ec01a801703c6 0x1b0c043861b01aa 0x84004837b0042) (w 0x1c4a00ecabd0d86 0x9c2010c2a50062 0x10c00e40258cc2 0xc634685d0803b))))) (q (q (q (q (w 0x1e6200ec01d1635 0x1f443468aad1d9e 0x3c7a01ace490b66 0x216441d85cb0d1a) (w 0x239c01ac03507e2 0xca02fc8d511ba 0x36bc05d40338a66 0x8f436a406f9a7e)) (q (w 0x7461e4087847e 0x1edc0c18146803b 0x10e402180068143 0x3940794007803a) (w 0x10e037876e803b 0x1a05bc3d5000d 0xd2400340c98852 0x33e2078006819b))) (q (q (w 0x1a06ac2b5000d 0x1e4400340d7857a 0x39e1f5800681cb 0x1a076c3ef000d) (w 0x2dc15640f1882a 0x3e605b834281e7 0x1a07dc431000d 0x10d400340fd8c5a)) (q (w 0x41e1f18006820b 0x1a084c3e5000d 0x20a4003410f8826 0x45e4248006822b) (w 0x64a08cc857000d 0x29c4003411d816e 0x48e7e68006823f 0x1a093c847000d)))) (q (q (q (w 0x2dc3ab41299aba 0x4ce77e8006825f 0x1a09ac0b70e99 0xa1c00341398772) (w 0x50e64f8006827f 0x1a0a3c741000d 0x17d4003414f84a2 0x3ae05b80ea82a3)) (q (w 0x1a0aac0b70301 0x2dc136415983a2 0x1e206800682bb 0x2ca02bc0b700ad) (w 0x99c4fa40b3816e 0x3d4575858111d6 0x300400f40b7803e 0x37ac098833d074a))) (q (q (w 0x27f4001806503fa 0x4c40a8804281eb 0x271438d8a0a8087 0x57e0218eda82a3) (w 0x116092804502b9 0x2e9a0aec64b1b71 0x26c4c541618dc6 0x5961d280ae8137)) (q (w 0x27da0b3c8871389 0x120a0b5c95b16f2 0x5c618682f114de 0x1e8c0558155190d) (w 0x2ccc4ec80bf0002 0x98408d805d023a 0x2c8c0d987cf04c6 0x1cb41d28a751eae)))))) (q (q (q (q (q (w 0x3f418681a90466 0x1761e780628003 0x23ea031c0730ad1 0x111a039c2330216) (w 0x3ca055cb230a0e 0x19fc07640bf8f46 0xebc1fd84468217 0x55606782ae823b)) (q (w 0xc0c18380ff0755 0x1f2440380ff803a 0x5fe07982f482f7 0x1d7a0c0c90d0895) (w 0x5fa0c3cd9b15ae 0xc0c69881690f3a 0x5a63b280a700a6 0x273c78e858317d5))) (q (q (w 0x15844be8da91126 0x626240806282ff 0x260c4388095130d 0x12cc6e340959286) (w 0x49c22b838b0b6a 0x1b8413280cf021e 0x3c40858746819f 0x39404c8033019e)) (q (w 0x220402780fd010e 0x342019c6e107d2 0xa7c19b900d00c2 0x3bdc1e8838b0962) (w 0x1bc08b878d020e 0x220402780330026 0xd44aa40138dc2 0x1d40458bdb1296)))) (q (q (q (w 0x19fc076833d01ca 0x1d1c0db83990cfa 0x8bc07881431dee 0xfa407e805f0dc2) (w 0x77c00f817f027a 0x4e0098881009e 0x2a841cc83f11ded 0x1b8459e8b831646)) (q (w 0xce07e81df00be 0x29d407383991ded 0x201c03780390f1a 0x47c0eb8a1b0f92) (w 0x1b84009817505c6 0xcc1f480fd00be 0x4f40ef801f02fe 0x223a009c881009e))) (q (q (w 0x2f6c173894b037e 0x1b8477b83990146 0x7c09e80fd00be 0x41c3c6833d03be) (w 0x1bc440804f0f1a 0x3e0278013001e 0x45c33f83e701d9 0x49c1e88747019a)) (q (w 0x1b8442e84b10176 0x370c636401387d2 0x3ec0278013001e 0x3c3ba8190801f) (w 0x1b8407d804f0026 0x186c24380c6801f 0x2fe4165401381fa 0x1f3c5198b330067))))) (q (q (q (q (w 0xed41868a750f9a 0x1a3434b807f0026 0x1d243a586db0dce 0xd601584d301fa) (w 0x186c016813f0281 0x3645fc8a248073 0x289c0c0404f861a 0x1d1436d82cb0bf2)) (q (w 0x3c40b3804f0d1a 0x60c01a804f87e2 0x28cc3e48a1b061a 0x29d43e78b330f9a) (w 0x1b0c0158039076a 0x3f40ef800f09a6 0x1b6c3468032806b 0xc3402787490e96))) (q (q (w 0x1f3451987c91436 0xed453a87cf1666 0x60c07e81df09a6 0xac0078035005e) (w 0x3bec0ed40338d86 0x159c3ff8a69008a 0x2364063825908f2 0x1b0c07e861b01d2)) (q (w 0x36d40574035803e 0x163c473846512aa 0x77c26983b5041a 0x159c2f287fe808b) (w 0x44139847308f2 0x3a401a81190252 0x4f424580450c36 0x1b0c07e8033003e)))) (q (q (q (w 0x147a019c1df001e 0x1b1c60e86870776 0x383c37386cb0212 0x32bc0a38b690e96) (w 0x11634880bd0306 0x260a01cc02f0071 0x23544be8893037e 0x286c3e480aa809f)) (q (w 0x1782030cd9b0146 0x23446cc88eb026a 0x184396888911ba 0x7c09e807d009e) (w 0x3f40ef8033008a 0xce00784d30d86 0x260a027c6c30011 0x1be46a89430296))) (q (q (w 0x1dd436d86c50671 0x13c2bd815306f2 0x1f3451987c91436 0x1d607e801714ea) (w 0xc743a580f10459 0x1cbc2ea85310d1a 0x1d4306861109ee 0x60c53a87cf1666)) (q (w 0x13c00b81c500de 0x3f400784d30066 0x2f4093874a80eb 0x1d401586910276) (w 0x1d6019800f0306 0x2c8a037c06f1125 0xaec05182cf1b9a 0xc3434440878bb2)))))))) (q (q (q (q (q (q (q (w 0x25546da81648117 0x26604584651406 0x239c4718c7f11d5 0x134c03780870132) (w 0x4e433b8144810f 0x8b204cc1e904ea 0x23942f58e0f0652 0x49c59683d3064e)) (q (w 0x4ec05e846f0f5e 0x4f404c80870d22 0xcc0278075003e 0x3e07d800f01fa) (w 0x25f44498f1d0171 0x1d609e808a8067 0x2f245918a1b02f5 0x27844898a0512aa))) (q (q (w 0x1d423289d11146 0x1c7a03ac13d003e 0xb1c1af8b330062 0x2a843c38231054e) (w 0x28c6cd8e530ec6 0xc607e830d0c66 0x3f40198075178e 0x4f400f80e9001e)) (q (w 0x21e0ef86c30072 0x1bdc0439029013d 0x1b0c01c861b01fa 0x7c03a8032810f) (w 0xaac3c2403383be 0x3a44a1898b000e 0x197441a40758d86 0x1e54060846d0022)))) (q (q (q (w 0x302a008c61b0266 0xcc00885270146 0x21c269848b006a 0x3a400780fd03be) (w 0x1b0c01c813d003e 0x280c15589548067 0x366c5918785061a 0x3a403a80fd0146)) (q (w 0x2401940398d86 0xe8c46840338d86 0x1d7400e40759112 0x411c7728807058a) (w 0xe7408982631436 0x260c0378a93074e 0x250c449898d1a3a 0x235447d897f12fa))) (q (q (w 0x3fc4fb401d83be 0x35f4131889f13b2 0x1f240518b23059e 0x21e6cd8a1b100e) (w 0x252c44780ff12b5 0x201c0538087129a 0x1e1c50d87a90f92 0x21e0518b231b36)) (q (w 0x93a04cc1130cf1 0x21c04c895b0e36 0x19e2043cd9501fa 0x77c0438cd50746) (w 0x3f40078033003a 0xe8c0c4889e803b 0x2e243fc8ab901fa 0x4bc00280f2810f))))) (q (q (q (q (w 0x2ae43c783850f42 0x411c3c28ee5058a 0x53c1ce86c504c6 0x34744c1806f074e) (w 0x23ec4bf89431126 0x1607e86c311aa 0x256c01e8bdf1161 0x100c110803a80df)) (q (w 0xb3c6da82630de6 0x286c3e4844700de 0x366c0458e571646 0x53c66a403b8146) (w 0x3c07e803b00df 0x19cc019801d000a 0x225a01dc00f1b2a 0x33541d180870722))) (q (q (w 0x1bc07e8d9b0f0a 0xcc002803b001e 0xec03a801d0ce6 0x740198673000a) (w 0x260c033809a800b 0x4ac2b3400f9126 0x12041c187bf0ffa 0xdc0078e5d04c6)) (q (w 0x9d409e82ff09a6 0x5c06f81e90bc6 0xcc00e800503c6 0x2d2002c0fb01fa) (w 0x192007c0a3097a 0x3c0de401d800a 0x1400e81fd01fa 0x41407d80051bd6)))) (q (q (q (w 0x11ac3308834800b 0x45406a817906d2 0x289445f400f8c36 0x252c6be89cd13aa) (w 0x16c475401d81fa 0xce34888d111ba 0xde58485c717e1 0x3f2002c0c90009)) (q (w 0x1a6441d403b8312 0x23a42588457024e 0x11b40b0405b800a 0x27441868b2680cf) (w 0x23744be8d7d1c8a 0x2f245178b5680df 0x239c2328faf13e6 0x95c1cd879280eb))) (q (q (w 0x1a043c0af164e 0x49404340079a3e 0x244c6da89e100ea 0x1b0c473898708ca) (w 0x2ae4031407581fa 0x2cc3c287ff1046 0x34744c18da91792 0x18e09286c301fa)) (q (w 0x1a241d28e3b1ca5 0x5b44364087861a 0x22e07e83010616 0x1d8c6ff82c705a1) (w 0x11ec00382351542 0xc3409280a30a06 0x15c61d40078736 0x1b0c07e8a1b0f72)))))) (q (q (q (q (q (w 0x1c3444057824a 0x1d4031806f061a 0x1bdc07e8673024a 0x149c0084007803e) (w 0x1b0c07480351816 0x130c1084011803e 0x4fc661807f048e 0x142d187eb005e)) (q (w 0x37201ac6c30c36 0x3c01284db00d6 0x207c371803501fa 0x1ba007c8810c36) (w 0x18c092830d1772 0x9600f80fd00ea 0x250c4a5823912a9 0xfc401288f3129a))) (q (q (w 0x1a5c02f85cb1076 0x15ec2d182a50052 0x1407e83e900b6 0x1cea012c00f0ce6) (w 0x140c0b180490fe6 0x27b448f89c70146 0x1cdc5824029861a 0x140c02484bb17f6)) (q (w 0x3f4014830d0146 0xac76e80050b46 0x3352014cd9508ce 0x3c6ca8029000e) (w 0x4fc1234007804a 0x3e361861b005e 0x9671e85bd0e69 0x1b0c07e802d021a)))) (q (q (q (w 0x4942c084e88053 0x3f468e8029003e 0x25ec4a186c301d2 0x1c4be89871316) (w 0x1fc06b84da8053 0x4fc3e28013010a 0x4e361861b005e 0x49401c83a50061)) (q (w 0x4c00f86c301d2 0x338455d80ea8063 0x252c4a48efb15d6 0x3f401888f3129a) (w 0x1cb401486c301d2 0xe2018c0070026 0xc44aa8319024a 0x3a40038013003e))) (q (q (w 0x12e41de40138d86 0x434063812308f2 0x3f4016802f001e 0x542007c6c30c36) (w 0x7c0928039074a 0x3a40148013001e 0x4c66a80070d86 0x15dc2bd8036801f)) (q (w 0xd3423c8025021a 0x260c1318d1d1e3a 0x16ec342401381fa 0x2cc3ff88111b0e) (w 0x4c00f81250b02 0x25f44c5898312f6 0x3c07e86c31286 0x21c07e4013800e))))) (q (q (q (q (w 0x8e43f98732804b 0x2714051850302c6 0xc344f4891b13aa 0x3f405180008053) (w 0x6cc2e082388003 0x1f3c5998101061a 0x67405f403194ea 0xb240008031012e)) (q (w 0x2ccc039817117f2 0x1f343e78a47003a 0xa41d28a750f92 0x9408d80fd061a) (w 0x4c00780070ce6 0x33840b1814c8003 0x192c4a688f3061a 0x44a5895112b2))) (q (q (w 0x1c00780fd0026 0x4e32580e08003 0x238c4758a7504c6 0x446a88d105d2) (w 0x607e800f000e 0x2bc2e080570149 0x27cc6da801f00e2 0x3fcc4e089d10632)) (q (w 0x239c01589551406 0x2a9a00ec0fd0d86 0xe9453a84bb0026 0x335476e80fd02a2) (w 0x1c007801d0002 0x88c363400181f6 0x20ec3cc805b024e 0x9e2003c69107d2)))) (q (q (q (w 0x11400f8da9024a 0x403e897b1286 0x120413c400f81fa 0x25644fa89c5024a) (w 0x1c022801f01fa 0xe94030401380fa 0x1e45b4401d824a 0xc040458ebb0dce)) (q (w 0x2da012c69101fa 0x1fcc3ff8e410b86 0x11400f802500a6 0x252c4a688f3000e) (w 0x252407e8efb12a2 0x11400f8013003a 0x4007807d01fa 0xcc022801e801f))) (q (q (w 0x1c00788d505d2 0x1fcc7f340078002 0x1a1c7cb84b904aa 0x3eac06a86950d3e) (w 0x3f405189051372 0x12e405484f0801f 0x1a7c3438dbf1f2e 0x247c49080d50d2a)) (q (w 0x28c007871b13da 0x165402e80fd08ce 0x142d188e9001a 0x3e00380011dba) (w 0x18e4264853d02ed 0x208c73180ef0ace 0xb3c08887f30ffe 0x2a9c05980a30902))))))) (q (q (q (q (q (q (w 0x3c00f81250976 0x3f400386a70d86 0x1c66a8001001a 0xe12006c0071b2a) (w 0x197446682590aa6 0x1b6425c8015067a 0x11e42b781230182 0x4fc08680c7116e)) (q (w 0x4cc07e802d005e 0x42007c6c30c36 0x119c0a885810146 0x34003800101fa) (w 0x3c00f8125003e 0x1c66a800d0002 0x1afc6a18068801f 0x18ec40d80f68023))) (q (q (w 0x22dc02880890196 0x1fc2bb870d08f2 0x143328673018a 0xd6c0b540138d86) (w 0x1f4c3e081690206 0x144044863b1046 0x15dc3868479116e 0x19cc07e80c500fe)) (q (w 0x1b0c0028665074a 0xcbc008401593da 0xb3c08686650776 0xe9419a8f97000a) (w 0x4a008c0fd0976 0x5438d89051372 0x484008866f0f36 0xb3c7cb810d0236)))) (q (q (q (w 0x12ec55383350146 0xe94002804108ce 0x2a9a008c0fd02a2 0x4942338151030e) (w 0x3b7466a8011003e 0x3c003800101fa 0x3ec0038d95001a 0x1e02d83e88003)) (q (w 0x1eb41cc86491539 0x60c05187211eae 0x3d8c18680050142 0x1502006c04f01fa) (w 0x4941098f97044e 0x3d8c186800d003e 0x16bc00384bb00ce 0x3602780fd000a))) (q (q (w 0xea007c04f0381 0x208c3ff8d9b15be 0x1b0c07e81250166 0x2a9c006800f003e) (w 0x142d78007009e 0x16bc0038edd19aa 0x2cb2006c001000a 0x3f4348813b0126)) (q (w 0x3e0278005035a 0x49407e808700e9 0x261c32584928023 0x3e036800e8027) (w 0x1476e81ad0026 0x260c131800d1316 0x250c00086c30012 0x1b2c539401381fa))))) (q (q (q (q (w 0x19442908c470eea 0xac3978087021a 0x16740c1820f0c1a 0x6b4361800901fa) (w 0x3c0084015800a 0x243398015003e 0x4c00680010d86 0x5441d28656801f)) (q (w 0x60c107802b0976 0x4600280fd0b3a 0x12ec0a880a302c9 0x3f40078011003e) (w 0x3400086c30012 0x14481b400f8026 0x1a44079874b0d0e 0x4b43aa89550f3a))) (q (q (w 0x13459d8313054e 0x47443683f107fe 0x1ea43e481ad1e2e 0x1e1c50d895b1666) (w 0x3bec4588d510e36 0x25244ac803d12a2 0x3f400788f3129a 0x1b0c0048673000a)) (q (w 0x36009800d0002 0x1bcc0b7868310c9 0xc340ae400f90ee 0x16bc003401181a6) (w 0x9040794007800a 0x2b43d987a101f2 0x23c04680db0016 0x1ee41798a6f0706)))) (q (q (q (w 0x2cec02a87c9148e 0xc2c00382e911d6 0x19cc00281ad10ce 0x98c46a88cb0002) (w 0x234436180e911c6 0x346ca80fd001a 0x164002400181f6 0x116433187da800f)) (q (w 0x367482f827908f2 0x186c03e81290232 0x7a4003801701fa 0x2e00080df024a) (w 0x4bc534818b03b9 0x95c31b81371046 0xe7c1d48e1f1032 0x55c29f8d86801b))) (q (q (w 0x1e9c51987f90c42 0x1eb4179850b0a12 0x1d44361800d060a 0x160407e82630c96) (w 0x2c546c3400d824a 0x67412b852d0c6e 0x1b0c70f82431032 0x98c3a8839f0752)) (q (w 0x1da009c12501fa 0x2ab46c384610b76 0x49441b883f15b6 0x13442db8a6e802b) (w 0x546ec86af0592 0x27404b8013060a 0x1604092864b001a 0x643a5400d81fa)))))) (q (q (q (q (q (w 0x3482f40138d22 0x25fc4be800b0106 0x1cb406f867311f6 0x4c011800705c2) (w 0x2e00081e901e2 0x2334739801b0185 0x5ca006c61b000a 0x9cc14980b101c6)) (q (w 0x4a408c8707001a 0x3f430d808100f6 0x2a0c00b81e3000a 0x7a40788013000e) (w 0x2894205400d8002 0x7dc1d2800d0106 0xb8406f85e30016 0x3c40098023000e))) (q (q (w 0x2e07e800103d2 0x238c17485810329 0x8c00580e911ba 0x3c400382e10026) (w 0x178c36181e901fa 0x3b74003c00101be 0x7dc00384668017 0x1c6ca80010016)) (q (w 0x11a46ff8d52800f 0x2cf45c1809509ee 0x3f402782ff068e 0xc7c2f180df03c6) (w 0x7a400280fb000e 0x24553400b8002 0x1c00281e302b2 0x436181e901f6)))) (q (q (q (w 0x3d8c1d285148013 0x37c092848102a2 0x2c07e8edd0012 0x1418f81e302b2) (w 0x7a407d85e3000e 0x98c00840098002 0x23b417488e711d6 0x2446a80e911c6)) (q (w 0x1c18f81590016 0x5c0f480fb0bc6 0x1b0c07e800103c6 0x56c0324001800a) (w 0x218460087b91e42 0x11c3c6801f067a 0xbec03f87e30aa2 0x8446483990cbe))) (q (q (w 0x43c41d84e5054a 0x1b847b4845105ca 0x3b6c07e800502aa 0x3da41e040078002) (w 0x9c370814900da 0x1c76d80050cb2 0x18740af40078002 0x40fe8001000e)) (q (w 0x3e4402f80fc800f 0x1b45e940098002 0x1c46880091f22 0x403240078002) (w 0x2ab4358882c8013 0x21842c087bf0f72 0xfc1d2801f067a 0x244fe81310006))))) (q (q (q (w 0x40fe80070002 0x46f580011db6 0x1c9482f400381f6 0xe00180011f72) (w 0x1e00285af06dd 0x4940be8e5710ed 0x7f4135801f074a 0x2402589fd01ea)) (q (w 0x140d6800101fa 0x562003c003000e 0x592005c005043a 0x4944fe800f0122) (w 0x6140fe8043003e 0x1c30e80090096 0x1407e81ad0016 0x476d80030002))) (q (w 0x3b6a003c0011bd6 0x78c0f481590002 0x3ec00380050006 0xc9020a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h39 h55 h59 h61 h95 h97 h109
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569788 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z792,Z4162,Z792,Z792⟩,Z1515,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z282,Z3915,Z282,Z282⟩,Z969,(R u39 Z1763 39),Z2736⟩,⟨⟨Z486,Z3995,Z486,Z486⟩,Z1182,(R u39 Z2018 39),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z625,Z4072,Z625,Z625⟩,(R (R Z1364 u31 31) u59 59),Z2229,Z3460⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3791,(R u1 Z99 1),(R u1 Z99 1)⟩,Z818,Z1545,(R Z2539 u97 97)⟩,⟨⟨(R u39 Z319 39),Z3935,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u82 Z1011 82),(R u34 Z1813 34),Z2799⟩,⟨⟨Z529,Z4016,Z529,Z529⟩,Z1215,(R Z2060 u103 103),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R Z668 u109 109),Z4101,(R Z668 u109 109),(R Z668 u109 109)⟩,Z1399,Z2258,Z3521⟩⟩,⟨⟨⟨Z172,Z3832,Z172,Z172⟩,(R u18 Z894 18),Z1617,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z387,Z3956,Z387,Z387⟩,Z1072,Z1877,(R Z2911 u128 128)⟩,⟨⟨Z559,Z4034,Z559,Z559⟩,Z1251,(R u34 Z2126 34),Z3222⟩,⟨⟨Z718,(R Z4129 u109 109),Z718,Z718⟩,Z1430,(R u61 Z2286 61),Z3579⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,Z934,(R u34 (R u1 Z1668 1) 34),Z2682⟩,⟨⟨(R u1 Z426 1),Z3974,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1115 82),(R u98 Z1943 98),Z2992⟩,⟨⟨Z605,Z4054,Z605,Z605⟩,(R u18 Z1302 18),Z2170,Z3335⟩,⟨⟨(R Z772 u111 111),Z4145,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u61 Z1467 61),Z2345,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z796,Z4166,Z796,Z796⟩,Z1529,Z2474⟩,⟨⟨(R Z298 u66 66),Z3919,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z981 18),Z1781,(R Z2751 u125 125)⟩,⟨⟨(R Z509 u66 66),Z3999,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1189,Z2025,Z3113⟩,⟨⟨Z630,Z4076,Z630,Z630⟩,Z1369,Z2235,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,Z822,(R u127 (R u95 Z1583 95) 127),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z331,Z3939,Z331,Z331⟩,Z1037,(R u98 Z1829 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z539,Z4020,Z539,Z539⟩,Z1224,Z2065,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z693,Z4117,Z693,Z693⟩,Z1403,Z2265,Z3540⟩⟩,⟨⟨⟨Z185,Z3849,Z185,Z185⟩,(R u82 Z903 82),(R (R Z1630 u31 31) u64 64),Z2647⟩,⟨⟨Z401,Z3960,Z401,Z401⟩,(R u18 Z1083 18),(R u34 Z1906 34),(R u61 Z2930 61)⟩,⟨⟨Z572,(R Z4040 u109 109),Z572,Z572⟩,Z1268,(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z722,Z4133,Z722,Z722⟩,Z1437,(R Z2298 u47 47),Z3614⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3899,(R u65 Z231 65),(R u65 Z231 65)⟩,Z938,(R u34 (R Z1729 u2 2) 34),Z2692⟩,⟨⟨(R u65 Z441 65),Z3978,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1126,(R u98 Z1950 98),Z2998⟩,⟨⟨Z612,Z4058,Z612,Z612⟩,(R u82 Z1319 82),(R (R Z2196 u47 47) u59 59),Z3378⟩,⟨⟨Z780,Z4149,Z780,Z780⟩,Z1478,Z2370,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,Z808,Z1534,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z308,Z3924,Z308,Z308⟩,(R u82 Z997 82),(R (R Z1795 u97 97) u103 103),Z2781⟩,⟨⟨Z517,Z4008,Z517,Z517⟩,Z1197,Z2052,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z634,(R Z4083 u109 109),Z634,Z634⟩,(R u95 Z1379 95),Z2242,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z833 1) 18),(R u127 (R u95 Z1592 95) 127),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R Z352 u103 103),Z3944,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1053,(R u98 Z1839 98),Z2897⟩,⟨⟨Z544,Z4026,Z544,Z544⟩,Z1228,Z2093,(R u61 Z3183 61)⟩,⟨⟨Z702,Z4121,Z702,Z702⟩,Z1411,Z2269,Z3553⟩⟩,⟨⟨⟨Z194,Z3861,Z194,Z194⟩,(R u82 Z910 82),(R u95 Z1637 95),Z2665⟩,⟨⟨Z405,Z3964,Z405,Z405⟩,(R u18 Z1093 18),(R u34 Z1917 34),Z2958⟩,⟨⟨Z592,Z4044,Z592,Z592⟩,Z1280,(R u98 Z2148 98),Z3318⟩,⟨⟨Z729,Z4137,Z729,Z729⟩,Z1441,Z2332,Z3618⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3903,(R u65 Z238 65),(R u65 Z238 65)⟩,Z952,(R u98 Z1739 98),Z2699⟩,⟨⟨(R u65 Z449 65),Z3982,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3013⟩,⟨⟨Z616,Z4062,Z616,Z616⟩,(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3418⟩,⟨⟨Z784,Z4153,Z784,Z784⟩,Z1500,(R Z2376 u109 109),Z3686⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3774,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z814,Z1539,Z2513⟩,⟨⟨(R u39 Z315 39),(R Z3930 u109 109),(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z1007 82),(R u34 Z1802 34),Z2788⟩,⟨⟨Z522,Z4012,Z522,Z522⟩,Z1205,Z2056,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z650,Z4093,Z650,Z650⟩,Z1394,Z2254,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z859 65) 82),(R u127 (R u95 Z1598 95) 127),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z380,(R Z3951 u109 109),Z380,Z380⟩,Z1064,Z1852,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z551,Z4030,Z551,Z551⟩,Z1232,(R (R Z2115 u97 97) u109 109),Z3195⟩,⟨⟨Z713,(R Z4125 u109 109),Z713,Z713⟩,Z1424,Z2275,Z3572⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3866,(R u1 Z206 1),(R u1 Z206 1)⟩,Z917,Z1649,Z2678⟩,⟨⟨(R u1 Z417 1),Z3970,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1107 82),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z597,Z4048,Z597,Z597⟩,(R u18 Z1290 18),(R u98 Z2157 98),Z3325⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4141,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u61 Z1456 61),Z2341,Z3635⟩⟩,⟨⟨⟨Z262,Z3909,Z262,Z262⟩,Z963,Z1746,(R u61 Z2709 61)⟩,⟨⟨Z460,Z3986,Z460,Z460⟩,(R u95 Z1157 95),(R u39 Z2013 39),Z3091⟩,⟨⟨Z620,Z4068,Z620,Z620⟩,Z1337,(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨⟨Z788,Z4158,Z788,Z788⟩,Z1510,(R Z2380 u109 109),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z793,Z4163,Z793,Z793⟩,Z1516,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z287,Z3916,Z287,Z287⟩,Z970,(R u39 Z1765 39),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z489,Z3996,Z489,Z489⟩,Z1184,(R u39 Z2019 39),(R Z3097 u64 64)⟩,⟨⟨Z626,Z4073,Z626,Z626⟩,(R (R Z1366 u31 31) u59 59),Z2230,Z3462⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3792,(R u1 Z100 1),(R u1 Z100 1)⟩,Z819,Z1546,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨(R u39 Z320 39),Z3936,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1012 82),(R u98 Z1826 98),Z2802⟩,⟨⟨Z530,Z4017,Z530,Z530⟩,Z1218,(R Z2061 u103 103),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R Z669 u109 109),(R Z4114 u109 109),(R Z669 u109 109),(R Z669 u109 109)⟩,Z1400,Z2259,Z3524⟩⟩,⟨⟨⟨Z175,Z3842,Z175,Z175⟩,(R u18 (R Z900 u2 2) 18),Z1623,(R Z2644 u123 123)⟩,⟨⟨Z391,Z3957,Z391,Z391⟩,Z1076,Z1888,Z2912⟩,⟨⟨Z564,Z4035,Z564,Z564⟩,Z1260,(R u34 Z2128 34),Z3223⟩,⟨⟨Z719,(R Z4130 u109 109),Z719,Z719⟩,Z1432,(R u61 Z2293 61),Z3601⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3895,(R u65 Z225 65),(R u65 Z225 65)⟩,Z935,(R u34 (R u1 Z1669 1) 34),Z2683⟩,⟨⟨(R u65 Z434 65),Z3975,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1119 82),(R u98 Z1944 98),Z2994⟩,⟨⟨Z606,(R Z4055 u109 109),Z606,Z606⟩,(R u18 Z1303 18),(R (R Z2191 u47 47) u59 59),Z3337⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,(R u95 Z1474 95),Z2367,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3761,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z797,Z4167,Z797,Z797⟩,Z1530,Z2476⟩,⟨⟨Z300,Z3921,Z300,Z300⟩,(R u18 Z983 18),Z1782,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z510 u66 66),Z4000,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1190,Z2028,Z3117⟩,⟨⟨Z631,Z4077,Z631,Z631⟩,Z1370,Z2236,Z3467⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,Z823,(R u127 (R u95 Z1586 95) 127),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z332,Z3940,Z332,Z332⟩,Z1038,(R u98 Z1836 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z541,Z4023,Z541,Z541⟩,Z1225,Z2068,(R u61 Z3149 61)⟩,⟨⟨Z694,Z4118,Z694,Z694⟩,Z1404,Z2266,Z3542⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,(R u82 Z906 82),(R (R Z1631 u31 31) u64 64),Z2652⟩,⟨⟨Z402,Z3961,Z402,Z402⟩,(R u18 Z1087 18),(R u34 Z1910 34),Z2946⟩,⟨⟨Z586,Z4041,Z586,Z586⟩,Z1271,(R u34 Z2135 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z723,Z4134,Z723,Z723⟩,Z1438,Z2329,Z3615⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3900,(R u65 Z232 65),(R u65 Z232 65)⟩,Z940,(R u98 Z1735 98),Z2693⟩,⟨⟨(R u65 Z443 65),Z3979,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1129,(R u39 Z1959 39),Z3001⟩,⟨⟨Z613,Z4059,Z613,Z613⟩,(R u82 Z1323 82),Z2198,Z3395⟩,⟨⟨Z781,Z4150,Z781,Z781⟩,Z1479,Z2371,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,Z810,Z1535,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u39 Z309 39),Z3925,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z998 82),Z1799,Z2782⟩,⟨⟨Z518,Z4009,Z518,Z518⟩,Z1199,Z2053,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z643,Z4085,Z643,Z643⟩,Z1381,Z2250,Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z836 1) 18),(R u127 (R u95 Z1594 95) 127),Z2594⟩,⟨⟨Z362,Z3945,Z362,Z362⟩,Z1057,(R u98 Z1840 98),Z2898⟩,⟨⟨Z545,Z4027,Z545,Z545⟩,Z1229,Z2100,(R u61 Z3184 61)⟩,⟨⟨Z704,Z4122,Z704,Z704⟩,Z1412,Z2270,Z3559⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3862,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z912 82),(R u95 Z1640 95),Z2670⟩,⟨⟨Z406,Z3965,Z406,Z406⟩,(R u18 Z1094 18),(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z593,Z4045,Z593,Z593⟩,Z1282,(R u98 Z2151 98),Z3321⟩,⟨⟨Z735,Z4138,Z735,Z735⟩,Z1442,Z2333,Z3619⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3904,(R u65 Z239 65),(R u65 Z239 65)⟩,Z953,(R u98 Z1740 98),Z2700⟩,⟨⟨(R u65 Z450 65),Z3983,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3015⟩,⟨⟨Z617,Z4063,Z617,Z617⟩,(R u82 Z1331 82),(R Z2218 u111 111),Z3432⟩,⟨⟨Z785,Z4154,Z785,Z785⟩,Z1501,(R Z2377 u109 109),Z3688⟩⟩⟩,⟨⟨⟨⟨Z88,Z3784,Z88,Z88⟩,Z815,Z1540,Z2525⟩,⟨⟨(R u39 Z316 39),Z3931,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u82 Z1008 82),(R u34 Z1810 34),Z2793⟩,⟨⟨Z524,Z4013,Z524,Z524⟩,Z1212,Z2057,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z652,Z4095,Z652,Z652⟩,Z1395,Z2255,Z3506⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,(R u82 (R u65 Z862 65) 82),(R u127 (R u95 Z1599 95) 127),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z382,Z3952,Z382,Z382⟩,Z1065,(R u39 Z1854 39),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z556,Z4031,Z556,Z556⟩,Z1233,Z2117,Z3196⟩,⟨⟨Z715,(R Z4126 u109 109),Z715,Z715⟩,Z1427,(R u61 Z2282 61),Z3575⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3868,(R u1 Z207 1),(R u1 Z207 1)⟩,Z922,(R Z1658 u128 128),Z2679⟩,⟨⟨(R u1 Z420 1),(R Z3971 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1109 82),(R u98 Z1937 98),Z2965⟩,⟨⟨Z598,Z4049,Z598,Z598⟩,(R u18 Z1293 18),(R u98 Z2160 98),Z3327⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4142,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u61 Z1457 61),Z2342,Z3639⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3912,(R Z272 u2 2),(R Z272 u2 2)⟩,Z964,(R u39 Z1751 39),(R u61 Z2720 61)⟩,⟨⟨Z471,Z3987,Z471,Z471⟩,(R u95 Z1160 95),(R u39 Z2014 39),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z621,(R Z4069 u109 109),Z621,Z621⟩,Z1341,Z2223,Z3445⟩,⟨⟨Z789,Z4159,Z789,Z789⟩,Z1512,Z2435,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,Z4164,Z794,Z794⟩,Z1522,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z288,Z3917,Z288,Z288⟩,(R u18 Z971 18),Z1770,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z497,(R Z3997 u109 109),Z497,Z497⟩,Z1186,(R u39 Z2020 39),Z3111⟩,⟨⟨Z627,Z4074,Z627,Z627⟩,(R (R Z1367 u31 31) u59 59),Z2231,Z3463⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,Z820,Z1547,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z328,Z3937,Z328,Z328⟩,Z1021,(R u98 Z1827 98),Z2805⟩,⟨⟨Z531,Z4018,Z531,Z531⟩,Z1222,(R Z2062 u103 103),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R Z670 u109 109),Z4115,(R Z670 u109 109),(R Z670 u109 109)⟩,Z1401,Z2261,Z3536⟩⟩,⟨⟨⟨Z176,Z3847,Z176,Z176⟩,(R u82 Z901 82),(R (R Z1628 u31 31) u64 64),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z398,Z3958,Z398,Z398⟩,(R u18 Z1077 18),(R (R (R Z1900 u97 97) u103 103) u109 109),(R u61 Z2917 61)⟩,⟨⟨Z565,Z4036,Z565,Z565⟩,Z1265,(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z720,(R Z4131 u109 109),Z720,Z720⟩,Z1433,(R u61 Z2295 61),Z3602⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3896,(R u65 Z226 65),(R u65 Z226 65)⟩,Z936,(R u34 Z1720 34),Z2690⟩,⟨⟨(R u65 Z437 65),Z3976,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1120 82),(R u98 Z1948 98),Z2995⟩,⟨⟨Z607,Z4056,Z607,Z607⟩,(R u18 Z1306 18),(R (R Z2193 u47 47) u59 59),Z3339⟩,⟨⟨Z778,Z4147,Z778,Z778⟩,(R u95 Z1475 95),Z2368,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,Z805,Z1532,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z303,Z3922,Z303,Z303⟩,(R u18 Z984 18),Z1792,Z2753⟩,⟨⟨Z512,Z4004,Z512,Z512⟩,Z1191,Z2031,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z632,Z4078,Z632,Z632⟩,(R u95 Z1372 95),Z2240,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,Z824,(R u127 (R u95 Z1588 95) 127),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R Z350 u103 103),Z3942,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1048,(R u98 Z1837 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z542,(R Z4024 u109 109),Z542,Z542⟩,Z1226,Z2077,Z3177⟩,⟨⟨Z695,Z4119,Z695,Z695⟩,Z1406,Z2267,Z3543⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3858,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z907 82),(R u95 Z1634 95),Z2653⟩,⟨⟨Z403,Z3962,Z403,Z403⟩,(R u18 Z1088 18),(R u34 Z1911 34),Z2947⟩,⟨⟨Z588,Z4042,Z588,Z588⟩,Z1274,(R u34 Z2137 34),(R Z3228 u125 125)⟩,⟨⟨Z724,Z4135,Z724,Z724⟩,Z1439,Z2330,Z3616⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3901,(R u65 Z233 65),(R u65 Z233 65)⟩,Z949,(R u98 Z1736 98),Z2696⟩,⟨⟨(R u65 Z446 65),Z3980,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1135,(R u39 Z1965 39),Z3003⟩,⟨⟨Z614,Z4060,Z614,Z614⟩,(R u82 Z1325 82),Z2200,Z3397⟩,⟨⟨Z782,Z4151,Z782,Z782⟩,(R u95 Z1484 95),Z2374,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,Z812,Z1536,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u39 Z310 39),Z3926,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z999 82),(R u34 Z1800 34),Z2783⟩,⟨⟨Z519,Z4010,Z519,Z519⟩,Z1200,Z2054,(R Z3123 u128 128)⟩,⟨⟨Z646,Z4087,Z646,Z646⟩,(R u95 Z1384 95),Z2252,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z838 1) 18),(R u127 (R u95 Z1595 95) 127),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z377,Z3946,Z377,Z377⟩,Z1058,(R u98 Z1841 98),Z2901⟩,⟨⟨Z547,Z4028,Z547,Z547⟩,Z1230,Z2106,(R u61 Z3186 61)⟩,⟨⟨Z706,Z4123,Z706,Z706⟩,Z1413,Z2271,Z3560⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z914 82),Z1643,Z2671⟩,⟨⟨(R u1 Z411 1),Z3966,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1095 18),(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z594,Z4046,Z594,Z594⟩,Z1285,(R u98 Z2152 98),Z3323⟩,⟨⟨(R Z746 u47 47),Z4139,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1447,Z2338,Z3620⟩⟩,⟨⟨⟨Z244,Z3907,Z244,Z244⟩,Z961,(R u98 Z1742 98),(R u61 Z2705 61)⟩,⟨⟨(R u65 Z452 65),Z3984,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3017⟩,⟨⟨Z618,Z4064,Z618,Z618⟩,(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3434⟩,⟨⟨Z786,Z4156,Z786,Z786⟩,Z1502,(R Z2378 u109 109),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3787,(R u1 Z89 1),(R u1 Z89 1)⟩,Z816,Z1541,(R Z2537 u97 97)⟩,⟨⟨Z317,Z3933,Z317,Z317⟩,(R u82 Z1009 82),(R u34 Z1811 34),Z2794⟩,⟨⟨Z525,Z4014,Z525,Z525⟩,Z1213,(R Z2058 u103 103),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R Z666 u109 109),Z4097,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1397,Z2256,Z3517⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,(R u82 (R u65 Z864 65) 82),(R u95 Z1600 95),Z2623⟩,⟨⟨Z383,Z3954,Z383,Z383⟩,Z1069,(R u39 Z1866 39),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z557,Z4032,Z557,Z557⟩,Z1235,(R u34 Z2119 34),Z3220⟩,⟨⟨Z716,(R Z4127 u109 109),Z716,Z716⟩,Z1428,(R u61 Z2284 61),Z3577⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3872,(R u1 Z211 1),(R u1 Z211 1)⟩,Z924,(R u34 (R u1 Z1663 1) 34),Z2680⟩,⟨⟨(R u1 Z421 1),Z3972,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1113 82),(R u98 Z1938 98),Z2968⟩,⟨⟨Z599,Z4050,Z599,Z599⟩,(R u18 Z1297 18),(R u98 Z2161 98),Z3328⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4143,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u61 Z1465 61),Z2343,Z3641⟩⟩,⟨⟨⟨Z275,Z3913,Z275,Z275⟩,Z965,(R u39 Z1752 39),Z2732⟩,⟨⟨(R Z483 u2 2),Z3988,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u95 Z1166 95),(R u39 Z2016 39),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z622,Z4070,Z622,Z622⟩,Z1349,Z2226,Z3452⟩,⟨⟨Z790,Z4160,Z790,Z790⟩,Z1513,Z2448,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z795,Z4165,Z795,Z795⟩,Z1525,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨(R Z296 u66 66),Z3918,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z972 18),Z1780,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z498,(R Z3998 u109 109),Z498,Z498⟩,Z1187,(R u39 Z2021 39),Z3112⟩,⟨⟨Z628,Z4075,Z628,Z628⟩,(R u95 Z1368 95),Z2233,Z3464⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,Z821,Z1552,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z329,Z3938,Z329,Z329⟩,Z1023,(R u98 Z1828 98),Z2859⟩,⟨⟨Z532,Z4019,Z532,Z532⟩,Z1223,Z2064,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,Z1402,Z2262,Z3539⟩⟩,⟨⟨⟨Z184,Z3848,Z184,Z184⟩,(R u82 Z902 82),(R (R Z1629 u31 31) u64 64),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z400,Z3959,Z400,Z400⟩,(R u18 Z1081 18),Z1905,(R u61 Z2919 61)⟩,⟨⟨Z569,Z4039,Z569,Z569⟩,Z1267,(R u34 Z2132 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z721,(R Z4132 u109 109),Z721,Z721⟩,Z1436,(R u61 Z2296 61),Z3613⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3897,(R u65 Z227 65),(R u65 Z227 65)⟩,Z937,(R u34 Z1723 34),Z2691⟩,⟨⟨(R u65 Z440 65),Z3977,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1121 82),(R u98 Z1949 98),Z2997⟩,⟨⟨Z611,Z4057,Z611,Z611⟩,(R u82 Z1316 82),(R (R Z2195 u47 47) u59 59),Z3351⟩,⟨⟨Z779,Z4148,Z779,Z779⟩,(R u95 Z1476 95),Z2369,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,Z807,Z1533,(R Z2483 u111 111)⟩,⟨⟨Z306,Z3923,Z306,Z306⟩,(R u18 Z985 18),(R (R Z1794 u97 97) u103 103),Z2778⟩,⟨⟨Z513,Z4007,Z513,Z513⟩,Z1192,Z2051,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z633,Z4081,Z633,Z633⟩,(R u95 Z1378 95),Z2241,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,Z826,(R u127 (R u95 Z1589 95) 127),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R Z351 u103 103),Z3943,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1051,(R u98 Z1838 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z543,Z4025,Z543,Z543⟩,Z1227,Z2089,(R u61 Z3182 61)⟩,⟨⟨Z701,Z4120,Z701,Z701⟩,Z1407,Z2268,Z3547⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3860,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z909 82),(R u95 Z1635 95),Z2655⟩,⟨⟨Z404,Z3963,Z404,Z404⟩,(R u18 Z1089 18),(R u34 Z1916 34),Z2948⟩,⟨⟨Z590,Z4043,Z590,Z590⟩,Z1277,(R u98 Z2145 98),Z3317⟩,⟨⟨Z726,Z4136,Z726,Z726⟩,Z1440,Z2331,Z3617⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3902,(R u65 Z237 65),(R u65 Z237 65)⟩,Z950,(R u98 Z1737 98),Z2697⟩,⟨⟨(R u65 Z447 65),Z3981,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3004⟩,⟨⟨Z615,Z4061,Z615,Z615⟩,(R u82 Z1328 82),Z2211,Z3399⟩,⟨⟨Z783,Z4152,Z783,Z783⟩,(R Z1498 u125 125),Z2375,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,Z813,Z1538,Z2488⟩,⟨⟨Z314,Z3929,Z314,Z314⟩,(R u82 Z1000 82),(R u34 Z1801 34),Z2787⟩,⟨⟨Z521,Z4011,Z521,Z521⟩,Z1202,Z2055,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z647,Z4091,Z647,Z647⟩,(R Z1391 u123 123),Z2253,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z840 1) 18),(R u127 (R u95 Z1597 95) 127),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z378,Z3950,Z378,Z378⟩,Z1059,Z1850,Z2904⟩,⟨⟨Z548,Z4029,Z548,Z548⟩,Z1231,(R (R Z2112 u97 97) u109 109),(R u61 Z3187 61)⟩,⟨⟨Z712,(R Z4124 u109 109),Z712,Z712⟩,Z1423,Z2273,Z3561⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3864,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R Z916 u66 66) 82),Z1644,Z2673⟩,⟨⟨(R u1 Z414 1),Z3967,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1103 82),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z595,Z4047,Z595,Z595⟩,Z1288,(R u98 Z2154 98),Z3324⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4140,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u61 Z1454 61),Z2339,Z3632⟩⟩,⟨⟨⟨Z249,(R Z3908 u109 109),Z249,Z249⟩,Z962,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2708 61)⟩,⟨⟨Z455,Z3985,Z455,Z455⟩,Z1156,Z2011,Z3071⟩,⟨⟨Z619,Z4065,Z619,Z619⟩,(R u82 Z1334 82),(R (R Z2221 u111 111) u123 123),Z3437⟩,⟨⟨Z787,Z4157,Z787,Z787⟩,Z1503,(R Z2379 u109 109),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3789,(R u1 Z90 1),(R u1 Z90 1)⟩,Z817,Z1542,(R Z2538 u97 97)⟩,⟨⟨(R u39 Z318 39),Z3934,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1010 82),(R u34 Z1812 34),Z2795⟩,⟨⟨Z528,Z4015,Z528,Z528⟩,Z1214,(R Z2059 u103 103),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R Z667 u109 109),Z4099,(R Z667 u109 109),(R Z667 u109 109)⟩,Z1398,Z2257,Z3519⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3831,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 (R u65 Z866 65) 82),Z1606,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z385,Z3955,Z385,Z385⟩,Z1070,(R u39 Z1867 39),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z558,Z4033,Z558,Z558⟩,Z1247,(R u34 Z2125 34),Z3221⟩,⟨⟨Z717,(R Z4128 u109 109),Z717,Z717⟩,Z1429,Z2285,Z3578⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3875,(R u1 Z213 1),(R u1 Z213 1)⟩,Z926,(R u34 (R u1 Z1666 1) 34),Z2681⟩,⟨⟨(R u1 Z423 1),Z3973,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1114 82),(R u98 Z1942 98),Z2990⟩,⟨⟨Z604,Z4051,Z604,Z604⟩,(R u18 Z1299 18),Z2166,Z3333⟩,⟨⟨(R u95 Z756 95),Z4144,(R u95 Z756 95),(R u95 Z756 95)⟩,(R u61 Z1466 61),Z2344,Z3642⟩⟩,⟨⟨⟨Z281,Z3914,Z281,Z281⟩,Z966,Z1754,Z2733⟩,⟨⟨(R Z484 u2 2),Z3989,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1178 u119 119),(R u39 Z2017 39),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z624,Z4071,Z624,Z624⟩,(R (R Z1363 u31 31) u59 59),Z2228,Z3458⟩,⟨⟨Z791,Z4161,Z791,Z791⟩,Z1514,Z2453,Z3724⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
