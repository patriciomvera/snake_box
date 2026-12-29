import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 128653330300956) (lf 548875) (lf 548875)) (lf 8486285992611741450374) (lf 14564270279) (lf 1657386792527921232)) (node (node (lf 114908697043081) (lf 133052584837166) (lf 114908697043081) (lf 114908697043081)) (lf 1450033) (lf 132506252353743) (lf 14020088509751603462204)) (node (node (lf 84122774184073) (lf 13825253454) (lf 84122774184073) (lf 84122774184073)) (lf 101717107957911) (lf 66526963769429) (lf 3195205)) (node (lf 35736342700049) (lf 851282596235411612) (lf 958565) (lf 3539321))) (node (node (node (lf 4764917767) (lf 10604027934) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 15772278987) (lf 134706483716307)) (node (node (lf 12013707411) (lf 12214829110) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 14430150867) (lf 3514795)) (node (node (lf 10671595659) (lf 14362312790) (lf 10671595659) (lf 10671595659)) (lf 66524279136281) (lf 136904298930377) (lf 3490127)) (node (lf 106113677893777) (lf 581699) (lf 127558852591782) (lf 102264245534736))) (node (node (node (lf 352267) (lf 548899) (lf 352267) (lf 352267)) (lf 6862972516324592599178) (lf 14832771277) (lf 1117027413064843444)) (node (node (lf 17044108140563) (lf 13087801408) (lf 17044108140563) (lf 17044108140563)) (lf 133603213615283) (lf 7852499029) (lf 3227941)) (node (node (lf 51131384569877) (lf 16644874360) (lf 51131384569877) (lf 51131384569877)) (lf 136901614280857) (lf 53332555702301) (lf 3514795)) (node (lf 1859747) (lf 1876169) (lf 136904835915945) (lf 10939990040))) (node (node (node (lf 918828891648401546) (lf 16644333688) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 53331750412365) (lf 1024115)) (node (node (lf 118207768879239) (lf 15033983072) (lf 118207768879239) (lf 118207768879239)) (lf 12148170901) (lf 119311441748167) (lf 3277107)) (node (node (lf 1318945) (lf 16644014200) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 1585320401054597152) (lf 3244397)) (node (lf 56628003282983) (lf 127007083520135) (lf 1941613) (lf 10201563160)))) (node (node (node (node (lf 1335431) (lf 10469998620) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 15638077641) (lf 13577312604388730732592)) (node (node (lf 936836693155217544) (lf 105565330604086) (lf 936836693155217544) (lf 936836693155217544)) (lf 62125695688745) (lf 132505178579089) (lf 1974497)) (node (node (lf 101715094446217) (lf 131955220676686) (lf 101715094446217) (lf 101715094446217)) (lf 101167352135846) (lf 66526963769369) (lf 3342661)) (node (lf 88521357631633) (lf 1441187618913452080) (lf 2007269) (lf 3342715))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 8634004080183119200394) (lf 134156727894194)) (node (node (lf 14161207443) (lf 113262180548666) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 16309215443) (lf 3490073)) (node (node (lf 1286291) (lf 128657893703776) (lf 1286291) (lf 1286291)) (lf 66524816023593) (lf 9150593986187843240136) (lf 3342675)) (node (lf 123705863905425) (lf 1630403) (lf 62129454243913) (lf 113259361976336))) (node (node (node (lf 13624254603) (lf 13825761358) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 14832738445) (lf 66528305946681)) (node (node (lf 30238247673863) (lf 15369502784) (lf 30238247673863) (lf 30238247673863)) (lf 133602945163411) (lf 14295916693) (lf 3211559)) (node (node (lf 10537312397) (lf 131956831289446) (lf 10537312397) (lf 10537312397)) (lf 9150449853405433594024) (lf 15101304989) (lf 3260771)) (node (lf 1384611) (lf 1026937276964864194) (lf 9150634525732254580904) (lf 105563317338136))) (node (node (node (lf 5301985297) (lf 102266258800686) (lf 5301985297) (lf 5301985297)) (lf 15906218125) (lf 62128917192783) (lf 942139)) (node (node (lf 118209782145171) (lf 15436636262) (lf 118209782145171) (lf 118209782145171)) (lf 16443187381) (lf 118761685926038) (lf 3473719)) (node (lf 53328528793629) (lf 35738221977629) (lf 15101272273) (lf 3441009)) (node (lf 88859811084653856798556166) (lf 127008023044231) (lf 68727060930605) (lf 95667980976156)))) (node (node (node (node (lf 1597579) (lf 100066161770526) (lf 1597579) (lf 1597579)) (lf 7046832169) (lf 15638012041) (lf 16175145169)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 8855446076609906966728) (lf 3162371)) (node (node (lf 119309428007049) (lf 123159664394326) (lf 119309428007049) (lf 119309428007049)) (lf 100617260679318) (lf 123709622509769) (lf 3293511)) (node (lf 106113677910169) (lf 12953559225) (lf 57731273252903) (lf 3506557))) (node (node (node (lf 84122371432583) (lf 11677319203) (lf 84122371432583) (lf 84122371432583)) (lf 129204361732267) (lf 6241787981) (lf 68727597867123)) (node (node (lf 29139004497941) (lf 15369453626) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320616) (lf 8929188018558074372242) (lf 3359007)) (node (node (lf 12550660243) (lf 15033401440) (lf 12550660243) (lf 12550660243)) (lf 136901614297269) (lf 1810643) (lf 3490135)) (node (lf 8265006124671490523280) (lf 696393) (lf 66528037642281) (lf 126453501706256))) (node (node (node (lf 86321394720907) (lf 1876131) (lf 86321394720907) (lf 86321394720907)) (lf 3288702989) (lf 5436465223) (lf 1693419987324829752)) (node (node (lf 47832447049751) (lf 133053792796736) (lf 47832447049751) (lf 47832447049751)) (lf 8929061901273685835922) (lf 16443482325) (lf 3244331)) (node (node (lf 103914386137229) (lf 133056611369066) (lf 103914386137229) (lf 103914386137229)) (lf 1531963) (lf 123709890863261) (lf 3424615)) (node (lf 1482921) (lf 98530627489893313900199942) (lf 58830516477995) (lf 117657945423896))) (node (node (node (lf 5301854215) (lf 113261375242286) (lf 5301854215) (lf 5301854215)) (lf 1360113478899417126) (lf 62128917192777) (lf 8389566557)) (node (node (lf 118209782145159) (lf 16107724912) (lf 118209782145159) (lf 118209782145159)) (lf 9002857885867424759956) (lf 1777753) (lf 3375425)) (node (lf 35736342749201) (lf 68723839311901) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 100616656707719) (lf 8486466154191170060422) (lf 132507057873069) (lf 10469531676)))) (node (node (node (node (lf 1105927) (lf 13087522846) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 13893214411) (lf 1990771)) (node (node (lf 3422740499) (lf 128655075131446) (lf 3422740499) (lf 3422740499)) (lf 97318524526737) (lf 8855446076609772716176) (lf 3326211)) (node (node (lf 7969822186296669536392) (lf 128657222615126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558569) (lf 119311441666201) (lf 3342667)) (node (lf 123708011454623) (lf 12953526433) (lf 1612345298024710182) (lf 86871082516496))) (node (node (node (lf 110511187435657) (lf 12482723875) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649227) (lf 14027432139) (lf 136905641320661)) (node (node (lf 117108525703317) (lf 133053390143546) (lf 117108525703317) (lf 117108525703317)) (lf 63225878470707) (lf 5704933397) (lf 3490079)) (node (node (lf 1532063) (lf 16107044965) (lf 1532063) (lf 1532063)) (lf 101717107875993) (lf 1810525) (lf 3408225)) (node (lf 811043) (lf 1679555) (lf 136905372803303) (lf 136349106503696))) (node (node (node (lf 112710479126669) (lf 16107044899) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 13960339658) (lf 16712016089)) (node (node (lf 87421443301511) (lf 13826023502) (lf 87421443301511) (lf 87421443301511)) (lf 4094074901) (lf 1540279456911474758) (lf 3457327)) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (lf 12550824107) (lf 53332555800609) (lf 3178857)) (node (lf 1876149) (lf 127007486189767) (lf 129758144512202) (lf 128653061865496))) (node (node (node (lf 1187857) (lf 15369355310) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 114912858316945) (lf 8389369917)) (node (node (lf 1253401) (lf 1015875) (lf 1253401) (lf 1253401)) (lf 1396146674501828630) (lf 66526963769431) (lf 3506497)) (node (lf 53328528777241) (lf 103916399665309) (lf 8929278099347788546210) (lf 3424633)) (node (lf 127005875364007) (lf 5973352521) (lf 1974385) (lf 123155772080156))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951865233436) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 15638012103) (lf 1657386792527921200)) (node (node (lf 114910844559501) (lf 136351119769646) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622125) (lf 123709085573265) (lf 2040049)) (node (node (lf 101715094462613) (lf 15369617486) (lf 101715094462613) (lf 101715094462613)) (lf 101717107859607) (lf 53332287332377) (lf 3227973)) (node (lf 53328528744465) (lf 864795044384964764) (lf 1876195) (lf 3187075))) (node (node (node (lf 10134560903) (lf 15369224222) (lf 10134560903) (lf 10134560903)) (lf 15637881001) (lf 13893197963) (lf 134706483716275)) (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 133605092925651) (lf 3547567)) (node (node (lf 12550660253) (lf 15033213024) (lf 12550660253) (lf 12550660253)) (lf 35737953542169) (lf 123709622395033) (lf 3539279)) (node (lf 123705863938193) (lf 614467) (lf 127008761233574) (lf 105562780467216))) (node (node (node (lf 614411) (lf 1335363) (lf 614411) (lf 614411)) (lf 8633859947400709554314) (lf 15906513101) (lf 2039929)) (node (node (lf 30238247673875) (lf 113262583201856) (lf 30238247673875) (lf 30238247673875)) (lf 133602810945683) (lf 14564368595) (lf 3260709)) (node (node (lf 10478164998020239958036) (lf 1015909) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 106115288604825) (lf 68725987057693) (lf 3539297)) (node (lf 434217) (lf 1745101) (lf 9150666052579048063176) (lf 95667712540696))) (node (node (node (lf 918828892453707914) (lf 1015843) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 62127843434573) (lf 1024107)) (node (node (lf 118209782161559) (lf 827459) (lf 118209782161559) (lf 118209782161559)) (lf 16443154611) (lf 118211661586583) (lf 3326259)) (node (lf 18144022470681) (lf 35738222026781) (lf 15101305049) (lf 3309933)) (node (lf 56628540153895) (lf 127008023109831) (lf 68727060930667) (lf 86871887822876)))) (node (node (node (node (lf 1597575) (lf 10603487262) (lf 1597575) (lf 1597575)) (lf 3825541159) (lf 14027399305) (lf 16175177961)) (node (node (lf 936845489248239752) (lf 12214362166) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416622097) (lf 123709085524113) (lf 1974465)) (node (node (lf 119307280490633) (lf 133054732320846) (lf 119307280490633) (lf 119307280490633)) (lf 101167352135830) (lf 123709622509781) (lf 3162439)) (node (lf 106113677910173) (lf 1441187618913452064) (lf 1892455) (lf 3375485))) (node (node (node (lf 13355901063) (lf 133051511095326) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 1679437) (lf 134156727763122)) (node (node (lf 1466515) (lf 117660227125306) (lf 1466515) (lf 1466515)) (lf 132503030833297) (lf 14430134419) (lf 3522841)) (node (node (lf 12550643851) (lf 131956428636256) (lf 12550643851) (lf 12550643851)) (lf 66524816023577) (lf 8265118743802991411352) (lf 3359063)) (node (lf 123708011454609) (lf 1663171) (lf 62129454243881) (lf 117657408552976))) (node (node (node (lf 1400971) (lf 14362001443) (lf 1400971) (lf 1400971)) (lf 4094009387) (lf 15906480269) (lf 1693419988130267224)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 133603213598867) (lf 14832836821) (lf 3309863)) (node (node (lf 12684861589) (lf 133056342933606) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433594008) (lf 14832803997) (lf 3309923)) (node (lf 1417379) (lf 1630279) (lf 9150666052578913616040) (lf 10201096216))) (node (node (node (lf 3154370571) (lf 105564793733166) (lf 3154370571) (lf 3154370571)) (lf 8707709976289488486540) (lf 53331750412305) (lf 876603)) (node (node (lf 100615985488007) (lf 15704342595) (lf 100615985488007) (lf 100615985488007)) (lf 12685058197) (lf 972895731106496662) (lf 3506487)) (node (lf 18144022437905) (lf 68723839311925) (lf 1013430876934635680) (lf 3457393)) (node (lf 100617059377319) (lf 8486466157489772093634) (lf 110016382146554406048989228) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 102265185058846) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 8560262142083443769480) (lf 16175145137)) (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 8265082710607389065360) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 14362124374) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 136904298930391) (lf 3162443)) (node (lf 123705863954585) (lf 12953559217) (lf 1612345848116297798) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 11678277678) (lf 92919001325703) (lf 92919001325703)) (lf 102815948431499) (lf 7315529805) (lf 68727597867093)) (node (node (lf 46731190542357) (lf 126456320278586) (lf 46731190542357) (lf 46731190542357)) (lf 8855234388183685070992) (lf 1744981) (lf 3408159)) (node (node (lf 1302675) (lf 15436914790) (lf 1302675) (lf 1302675)) (lf 106115288719529) (lf 1810635) (lf 3539287)) (node (lf 319523) (lf 696397) (lf 108807456308923179341512744) (lf 128652524994576))) (node (node (node (lf 95117487743115) (lf 15435874339) (lf 95117487743115) (lf 95117487743115)) (lf 7315267629) (lf 1504246261309063238) (lf 16712114409)) (node (node (lf 87421443301523) (lf 136352327729216) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 14832803989) (lf 3326251)) (node (node (lf 121506572181645) (lf 136355146301546) (lf 121506572181645) (lf 121506572181645)) (lf 4094124083) (lf 1008927826794610844) (lf 3457383)) (node (lf 1876137) (lf 98531217785703672605851654) (lf 130307900334283) (lf 123155503644696))) (node (node (node (lf 5301985287) (lf 117659421818926) (lf 5301985287) (lf 5301985287)) (lf 97318524510375) (lf 62128917192721) (lf 8389566525)) (node (node (lf 6715326495144419672198) (lf 16241942642) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 53332287348821) (lf 3408193)) (node (lf 53328528793617) (lf 106115557187765) (lf 133606435250403) (lf 3277173)) (node (lf 127005875314855) (lf 1646665) (lf 130307900154029) (lf 13087506460)))) (node (node (node (node (lf 73735) (lf 113260301500446) (lf 73735) (lf 73735)) (lf 15637749927) (lf 129206509478091) (lf 7852679219)) (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 1728595) (lf 3350935)) (node (node (lf 7969822190145161576584) (lf 131955757547606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558553) (lf 136903762043033) (lf 3359055)) (node (lf 88521223381137) (lf 12953460897) (lf 127008828350631) (lf 10939924496))) (node (node (node (lf 110512261177481) (lf 12483584058) (lf 110512261177481) (lf 110512261177481)) (lf 129205167055019) (lf 14832738507) (lf 136905641320629)) (node (node (lf 954862087250813074) (lf 136351925076026) (lf 954862087250813074) (lf 954862087250813074)) (lf 92487031319405306755432466) (lf 6241853525) (lf 3522847)) (node (node (lf 1532051) (lf 16108003440) (lf 1532051) (lf 1532051)) (lf 136901614297257) (lf 68725987057749) (lf 3440993)) (node (lf 1368227) (lf 1745091) (lf 132506789404873) (lf 9664692240))) (node (node (node (lf 112711552868493) (lf 16107462768) (lf 112711552868493) (lf 112711552868493)) (lf 11611234445) (lf 13960339654) (lf 16712016057)) (node (node (lf 100615985504407) (lf 14362001475) (lf 100615985504407) (lf 100615985504407)) (lf 7852236853) (lf 1540279456911474710) (lf 3506479)) (node (node (lf 157232310509590) (lf 16107143280) (lf 157232310509590) (lf 157232310509590)) (lf 103366643826858) (lf 1585320401323098192) (lf 3211625)) (node (lf 1026919682631073954) (lf 113812943986823) (lf 129758144512170) (lf 131951596797976))) (node (node (node (lf 3288604689) (lf 126455514972206) (lf 3288604689) (lf 3288604689)) (lf 11812593834) (lf 123709085573321) (lf 68727329366077)) (node (node (lf 48930482233367) (lf 1597564) (lf 48930482233367) (lf 48930482233367)) (lf 1396146674501730326) (lf 53332287348761) (lf 3522881)) (node (lf 35736342732817) (lf 103916399599773) (lf 827491) (lf 3449251)) (node (lf 127005338427527) (lf 7047159881) (lf 62129722695729) (lf 10469810204))))) (node (node (node (node (node (lf 1138823) (lf 133051376877596) (lf 1138823) (lf 1138823)) (lf 8486322024707295297670) (lf 13490512009) (lf 1657386792527724592)) (node (node (lf 114910844690577) (lf 11677958190) (lf 114910844690577) (lf 114910844690577)) (lf 62125695688749) (lf 132505178595473) (lf 2040033)) (node (node (lf 101715094462601) (lf 126457662455886) (lf 101715094462601) (lf 101715094462601)) (lf 100617327796375) (lf 66526963769417) (lf 3260741)) (node (lf 53330676293657) (lf 1581121) (lf 1908965) (lf 3219847))) (node (node (node (lf 11208302727) (lf 126454441230366) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 129206509461643) (lf 133605898215603)) (node (node (lf 1237139) (lf 12482797626) (lf 1237139) (lf 1237139)) (lf 132504104607919) (lf 118211795902611) (lf 3293455)) (node (node (lf 1302685) (lf 15369764960) (lf 1302685) (lf 1302685)) (lf 66524816023605) (lf 136904298930329) (lf 3162451)) (node (lf 123708011454621) (lf 680003) (lf 1908841) (lf 9664225296))) (node (node (node (lf 1155211) (lf 1597603) (lf 1155211) (lf 1155211)) (lf 8633913990596238000266) (lf 14027432077) (lf 66528306077785)) (node (node (lf 30238650343447) (lf 117660629778496) (lf 30238650343447) (lf 30238650343447)) (lf 102816619585683) (lf 14832804051) (lf 3309861)) (node (node (lf 10478164998020239958028) (lf 1876092) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 136902151184537) (lf 15101305045) (lf 3162467)) (node (lf 434221) (lf 1876173) (lf 9150666052579048063144) (lf 100065759117336))) (node (node (node (lf 3154370577) (lf 1335420) (lf 3154370577) (lf 3154370577)) (lf 12684992653) (lf 53331750412361) (lf 1024059)) (node (node (lf 100615985488019) (lf 1876163) (lf 100615985488019) (lf 100615985488019)) (lf 12685090997) (lf 118761685926086) (lf 3359031)) (node (lf 18144022470673) (lf 68723839311931) (lf 15101305041) (lf 3285391)) (node (lf 56628540203047) (lf 118211393151111) (lf 62129722712109) (lf 10469269532)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 15638143177) (lf 16175177937)) (node (node (lf 936845490254913676) (lf 13087719478) (lf 936845490254913676) (lf 936845490254913676)) (lf 62126769446959) (lf 132505178546321) (lf 1843393)) (node (node (lf 119309428007061) (lf 136353267253326) (lf 119309428007061) (lf 119309428007061)) (lf 828762948696850582) (lf 136903762043093) (lf 3211591)) (node (lf 123705863954589) (lf 1441187618913386528) (lf 57731273482311) (lf 3391869))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 6241755211) (lf 133605831098546)) (node (node (lf 1728659) (lf 123157785346106) (lf 1728659) (lf 1728659)) (lf 106114751733905) (lf 133605092909203) (lf 3391773)) (node (node (lf 1286283) (lf 133055940280416) (lf 1286283) (lf 1286283)) (lf 106115288719541) (lf 9150593986187708924056) (lf 3424599)) (node (lf 8265006124671624773784) (lf 1728707) (lf 66527500755017) (lf 123154966773776))) (node (node (node (lf 1663115) (lf 14362632278) (lf 1663115) (lf 1663115)) (lf 7315234859) (lf 8707854109071898132620) (lf 1693419988130267192)) (node (node (lf 30238650327059) (lf 128655746220096) (lf 30238650327059) (lf 30238650327059)) (lf 6863008549520194945170) (lf 16443449557) (lf 3326247)) (node (node (lf 14832345237) (lf 15436054630) (lf 14832345237) (lf 14832345237)) (lf 9150449853405433495704) (lf 14832738461) (lf 3342691)) (node (lf 1482915) (lf 56630151028807) (lf 1925227) (lf 13087473688))) (node (node (node (lf 5301854219) (lf 11677491246) (lf 5301854219) (lf 5301854219)) (lf 1433647) (lf 62127843434513) (lf 1702428836518248506)) (node (node (lf 118208171532423) (lf 15705071722) (lf 118208171532423) (lf 118208171532423)) (lf 16443220149) (lf 118761685827734) (lf 3522871)) (node (lf 35736342749209) (lf 35738221912093) (lf 1859683) (lf 3482023)) (node (lf 96218610196615) (lf 7896134315035445444742) (lf 110016824868412175078228012) (lf 102265050841116)))) (node (node (node (node (lf 1597587) (lf 105563719991326) (lf 1597587) (lf 1597587)) (lf 11879653543) (lf 1663051) (lf 16174948529)) (node (node (lf 1543675923) (lf 15369420854) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 8855446076609906966672) (lf 3285391)) (node (node (lf 7969714099905612644488) (lf 15369683030) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558581) (lf 123709622509721) (lf 3244363)) (node (lf 106113677910161) (lf 12953559201) (lf 1612345848116297766) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 12214255651) (lf 110511187370119) (lf 110511187370119)) (lf 129205167038635) (lf 5436448781) (lf 68727597867061)) (node (node (lf 86321931657363) (lf 128655343566906) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827363070096) (lf 6241820755) (lf 3440927)) (node (node (lf 12550660235) (lf 15704342629) (lf 12550660235) (lf 12550660235)) (lf 106115288719513) (lf 1728715) (lf 3318163)) (node (lf 352291) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 131951059927056))) (node (node (node (lf 112711552835723) (lf 15436374118) (lf 112711552835723) (lf 112711552835723)) (lf 7315365933) (lf 114363102478534) (lf 16712114393)) (node (node (lf 100615582834835) (lf 12885917760) (lf 100615582834835) (lf 100615582834835)) (lf 3825639445) (lf 9003002018649834406036) (lf 3359023)) (node (node (lf 121508719730837) (lf 15704490090) (lf 121508719730837) (lf 121508719730837)) (lf 12685107379) (lf 1843297) (lf 3506535)) (node (lf 1482925) (lf 98531217821732469624815622) (lf 130307900137643) (lf 15369175064))) (node (node (node (lf 5301985311) (lf 123156980039726) (lf 5301985311) (lf 5301985311)) (lf 96768768688294) (lf 123709085573325) (lf 8389501021)) (node (node (lf 7895918115861830975622) (lf 16643981379) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772698647) (lf 66526426882133) (lf 3440961)) (node (lf 53330676293663) (lf 106115557187757) (lf 8634112179769926238370) (lf 3252619)) (node (lf 127004935774343) (lf 5436416071) (lf 132507057627309) (lf 113260167282716)))) (node (node (node (node (lf 188423) (lf 117658348077086) (lf 188423) (lf 188423)) (lf 12416589993) (lf 15772262603) (lf 64329148424243)) (node (node (lf 5570453523) (lf 133053121708086) (lf 5570453523) (lf 5570453523)) (lf 106114751783081) (lf 47834460741651) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 133055269191766) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023607) (lf 123709622493337) (lf 3440975)) (node (lf 106113677893785) (lf 869298094524989600) (lf 127558852821190) (lf 95667175669776))) (node (node (node (lf 900812294115631238) (lf 12885426211) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 15906480331) (lf 134706483601589)) (node (node (lf 954862087519248530) (lf 12483264570) (lf 954862087519248530) (lf 954862087519248530)) (lf 102816619602099) (lf 7852466261) (lf 3178789)) (node (node (lf 1532043) (lf 16241279077) (lf 1532043) (lf 1532043)) (lf 136901614297241) (lf 53332555767837) (lf 3473761)) (node (lf 1400995) (lf 1679561) (lf 132506789404841) (lf 85772107743256))) (node (node (node (lf 112711552966797) (lf 16241279011) (lf 112711552966797) (lf 112711552966797)) (lf 15906218155) (lf 13893189830) (lf 16711884985)) (node (node (lf 118208171548823) (lf 14362894422) (lf 118208171548823) (lf 118208171548823)) (lf 12416622771) (lf 1540279456911376406) (lf 3522863)) (node (node (lf 10805829783) (lf 136355683172466) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 1585320401323098144) (lf 3309929)) (node (lf 1368103) (lf 127008023060679) (lf 129758144315562) (lf 133051108442136))) (node (node (node (lf 5436088337) (lf 128654538260526) (lf 5436088337) (lf 5436088337)) (lf 11812593830) (lf 132505178595529) (lf 68727329235005)) (node (node (lf 84628054252200188107210772) (lf 117661569302606) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146124410372118) (lf 66526426882121) (lf 3547567)) (node (lf 53328528777233) (lf 106115557138589) (lf 860261) (lf 3473785)) (node (lf 127005875298439) (lf 7047028745) (lf 62129722499121) (lf 15369207836))))) (node (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 14564335817) (lf 1657386792259289136)) (node (node (lf 792721505079361672) (lf 102266795671606) (lf 792721505079361672) (lf 792721505079361672)) (lf 35737416622121) (lf 123709085556881) (lf 2040001)) (node (node (lf 119309428007063) (lf 128656685744206) (lf 119309428007063) (lf 119309428007063)) (lf 828762948696850582) (lf 53332287234073) (lf 3293509)) (node (lf 53330676293649) (lf 35738222010417) (lf 1941733) (lf 3277179))) (node (node (node (lf 13355786375) (lf 128653464518686) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123400) (lf 15772246155) (lf 134156727894226)) (node (node (lf 12013723795) (lf 13087752250) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 16309199059) (lf 3424537)) (node (node (lf 12550643859) (lf 126458870415456) (lf 12550643859) (lf 12550643859)) (lf 35737953443865) (lf 136903761928345) (lf 3277139)) (node (lf 106113677861009) (lf 811075) (lf 66528037642343) (lf 13087408144))) (node (node (node (lf 11476770955) (lf 13825064995) (lf 11476770955) (lf 11476770955)) (lf 8633913991695749628042) (lf 15906611405) (lf 66528306077753)) (node (node (lf 47830836387863) (lf 123158187999296) (lf 47830836387863) (lf 47830836387863)) (lf 133603213631667) (lf 16443416787) (lf 3326245)) (node (node (lf 10805813397) (lf 128658296356966) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 15101305037) (lf 3228003)) (node (lf 10773348927599370633250) (lf 1876181) (lf 8855486620552901755048) (lf 102264782405656))) (node (node (node (lf 5301854225) (lf 100067235512366) (lf 5301854225) (lf 5301854225)) (lf 15906349229) (lf 62127843434569) (lf 942187)) (node (node (lf 118208171532435) (lf 15435874371) (lf 118208171532435) (lf 118208171532435)) (lf 12416622741) (lf 972895731106496662) (lf 3424567)) (node (lf 35736342749213) (lf 68723570860061) (lf 15101304993) (lf 3375473)) (node (lf 88858040197222780681601030) (lf 127007486173319) (lf 68727060930637) (lf 10940022812)))) (node (node (node (node (lf 1335435) (lf 95668115193886) (lf 1335435) (lf 1335435)) (lf 3288670217) (lf 14564270217) (lf 16175177905)) (node (node (lf 936845490254913672) (lf 113261912113206) (lf 936845490254913672) (lf 936845490254913672)) (lf 62125695688721) (lf 132506252353681) (lf 136355549806784)) (node (node (lf 119309428072601) (lf 13825441870) (lf 119309428072601) (lf 119309428072601)) (lf 101167352037526) (lf 119311441764505) (lf 3227975)) (node (lf 88521357598865) (lf 1441187618644951072) (lf 57731273482279) (lf 3416479))) (node (node (node (lf 891803995751907463) (lf 10604216350) (lf 891803995751907463) (lf 891803995751907463)) (lf 96218878664843) (lf 7315497035) (lf 2007157)) (node (node (lf 14161436819) (lf 12483076154) (lf 14161436819) (lf 14161436819)) (lf 132503030800529) (lf 16309182611) (lf 3522845)) (node (node (lf 1532061) (lf 136354475212896) (lf 1532061) (lf 1532061)) (lf 101717107974297) (lf 14832787659) (lf 3473751)) (node (lf 8265006124671624773776) (lf 1859779) (lf 66528037642313) (lf 15369109520))) (node (node (node (lf 13624500363) (lf 15033720928) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 1695823) (lf 1693419988130136120)) (node (node (lf 30238650327047) (lf 131954281152576) (lf 30238650327047) (lf 30238650327047)) (lf 8929043885775664726162) (lf 14564368533) (lf 3162411)) (node (node (lf 12684861581) (lf 131957099724906) (lf 12684861581) (lf 12684861581)) (lf 9150449853405299277976) (lf 123709890928797) (lf 3359079)) (node (lf 1417385) (lf 56630687948871) (lf 59930565173323) (lf 113259898847256))) (node (node (node (lf 5301985291) (lf 13087653934) (lf 5301985291) (lf 5301985291)) (lf 3288719399) (lf 62128917192781) (lf 8389566573)) (node (node (lf 118209782210711) (lf 16107044931) (lf 118209782210711) (lf 118209782210711)) (lf 16443154581) (lf 118211594469526) (lf 3350935)) (node (lf 53328528793625) (lf 68723839311917) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 127005338443943) (lf 8486430125394151096454) (lf 132507057873101) (lf 105563585773596)))) (node (node (node (node (lf 873787397950750854) (lf 10603749406) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416524455) (lf 12175328511995280900106) (lf 1085497268139327664)) (node (node (lf 3422724115) (lf 126456051843126) (lf 3422724115) (lf 3422724115)) (lf 106114751783085) (lf 8855446076609906933904) (lf 3293443)) (node (node (lf 7969822190145161576596) (lf 126458199326806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136309) (lf 136903762043081) (lf 3293515)) (node (lf 123705863954577) (lf 12953526449) (lf 1612345848116068390) (lf 85771570872336))) (node (node (node (lf 92919001391241) (lf 12215148598) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498123) (lf 7315628109) (lf 112434676543674628493180980)) (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 7852433491) (lf 3473695)) (node (node (lf 1302667) (lf 15705350250) (lf 1302667) (lf 1302667)) (lf 136902151184567) (lf 14765670602) (lf 3375457)) (node (lf 417827) (lf 1646787) (lf 108807751488355205353373736) (lf 133050571571216))) (node (node (node (lf 95118293082253) (lf 15704809578) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 114363102478534) (lf 16712114361)) (node (node (lf 118207768879251) (lf 13825065027) (lf 118207768879251) (lf 118207768879251)) (lf 7852204085) (lf 1761367) (lf 3440943)) (node (node (lf 8117414157133615890572) (lf 133057014022256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107371) (lf 53332555800657) (lf 3539303)) (node (lf 1876141) (lf 118211393167559) (lf 129207851638955) (lf 126454038577176))) (node (node (node (lf 9961448981879765155846) (lf 11677769774) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 96768768688294) (lf 132505178595533) (lf 8389500989)) (node (node (lf 7896026205551422750854) (lf 16644595832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146674501828646) (lf 53332287348809) (lf 3473729)) (node (lf 35736342732825) (lf 106115557187741) (lf 8929260084949279064226) (lf 3375481)) (node (lf 100617059360903) (lf 7047028807) (lf 1080994217999302828) (lf 117658213859356)))) (node (node (node (node (lf 319495) (lf 123155906297886) (lf 319495) (lf 319495)) (lf 11879653513) (lf 13758980235) (lf 7718199347)) (node (node (lf 1220755) (lf 136351656640566) (lf 1220755) (lf 1220755)) (lf 97318524493969) (lf 12470512450370236071954) (lf 3482023)) (node (node (lf 10671595667) (lf 136353804124246) (lf 10671595667) (lf 10671595667)) (lf 66524279136297) (lf 136903762026649) (lf 3457359)) (node (lf 123705863938201) (lf 1597507) (lf 127558852821158) (lf 100065222246416))) (node (node (node (lf 900812294652502150) (lf 12886237248) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167022219) (lf 13758980237) (lf 1117027414004498644)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (lf 133602945179827) (lf 5973385237) (lf 3195173)) (node (node (lf 837756402579685514) (lf 16242221170) (lf 837756402579685514) (lf 837756402579685514)) (lf 106115288703129) (lf 68725987057741) (lf 3490145)) (node (lf 1466531) (lf 1745097) (lf 136904835915977) (lf 86871619387416))) (node (node (node (lf 774704907479523466) (lf 16241680498) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685025453) (lf 1712209) (lf 1121530463204868280)) (node (node (lf 100615582834823) (lf 15033172035) (lf 100615582834823) (lf 100615582834823)) (lf 12685058227) (lf 1540278906820018198) (lf 3162419)) (node (node (lf 10738720918) (lf 16241361010) (lf 10738720918) (lf 10738720918)) (lf 35738222026805) (lf 1585320401323032608) (lf 3342697)) (node (lf 30239724216359) (lf 118210990497927) (lf 129207784521898) (lf 136349643374616))) (node (node (node (lf 97316510998665) (lf 131953073193006) (lf 97316510998665) (lf 97316510998665)) (lf 11745444006) (lf 114912858284177) (lf 68726792364093)) (node (node (lf 84628054252200188107210760) (lf 123159127523406) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107957927) (lf 66526426882073) (lf 3178821)) (node (lf 53330676293661) (lf 106115557073053) (lf 893029) (lf 3506553)) (node (lf 6715398561535624495238) (lf 14027399367) (lf 62129454063665) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d24b1c4a909c9 0x17b24b2c7ad051e 0x21aa2f6c4330afe 0x1e8a4b3c28f052a) (w 0x25a64b3879d051a 0xf224b5c46908a5 0x117c22c496d880e 0x11741ff845892df)) (q (w 0x25ce4b4860692e3 0x1bc44bac7930e9d 0x1ac63c986b092ef 0x25ee0ad89798de2) (w 0x25f63a8877b0dad 0x25fe0f2859904e2 0x1f6a4c0c7930de1 0x260e4ac892b0a12))) (q (q (w 0x1bea4c2c47908b1 0x261e1c786fb8d46 0x1bd44c4c77b0ef1 0x1de43bd87689317) (w 0x263e203852c931b 0xf224c8c5730b39 0x1e4c36a49938a32 0x1de43bd873a932b)) (q (w 0x193c4ccc561132f 0x26760ba85609337 0x1cda4cfc5a70c95 0x1e4c3bb49a18d62) (w 0x26964c4899e9347 0x1dda4d3c7930e6d 0x267c2c989a992ea 0x1cd436249ab8b4e)))) (q (q (q (w 0xed44d6c1c70e0e 0x26c634f8752935f 0x1b9236ac9810da9 0xbdc32689819346) (w 0x26d621085369367 0x172a4dbc3cb08b9 0xf9422e49b98436 0x26f625485369377)) (q (w 0x116c4dfc43912d9 0x270e3c987669383 0x271623c847f0791 0x271e06a82c90615) (w 0xb24316859b0621 0x272e35186ba9393 0x7dc4e6c23b04fd 0x27460f28270939f))) (q (q (w 0x116a4e9c2c70615 0xb1c1ad49d588be 0x2766146838e93af 0x204a4edc0a502bd) (w 0x57a4eec80f0476 0x38427649df81b2 0x27064e0845c93c3 0xc224f1c42308b9)) (q (w 0x27960f985a10446 0x1eb24b9c5a712e5 0x16824f3c17502e2 0xb2c00b49e983f6) (w 0x120c22d49eb837e 0x27be0cb815e93db 0xbda36fc7830dbd 0x133431349f1863a))))) (q (q (q (q (w 0xe224f9c4a309d2 0xba432049f586ca 0xffc20384ec93ef 0x27ee4e1874e93f3) (w 0x263430149fd8c02 0x9ea500c65113ff 0xb741664a038536 0x1fd42108800940b)) (q (w 0x28260fc859e940f 0x282e46a83771179 0x5a506c0dd02bd 0x1cfa507c8dd109a) (w 0x284e37c8a118e82 0x1db438f4a158abe 0x28663a08720942f 0x157a34ec69d0dcd))) (q (q (w 0x1e3c37946e79342 0x4b400b4a1b8f1a 0x4bc453883b0252 0x287e50a838c943b) (w 0x288643288fb002d 0x20fe460883f002d 0x213e42788e1002d 0x20ee453883b002d)) (q (w 0x1b1c1da869b0e11 0x289623d83c89447 0x2892513c3e308a9 0x143c4c94a258a8e) (w 0x1b6634f86d89327 0x4fa23ac4750791 0x5a514c011002a 0x28ae1e4885190a2)))) (q (q (q (w 0x28b60998137002d 0x28be1d583ad0a6d 0x193a518c7930dc9 0x28c43784a339316) (w 0x1baa51bc2fb146b 0x1ae417d8a398d42 0x28f63bd872c9477 0x290626e8a3f8d6a)) (q (w 0x1ad2521c7930e55 0x29407b4a458d3a 0x223441b8016948f 0x1a8e35186dc906f) (w 0x9ea36eca3d0e39 0xc7448f422f845e 0xc42524c8c51122 0x13e444f4a4b83f2))) (q (q (w 0x1cda526c8931122 0x1e3c3c64a4f9486 0x1a8635086b88f1b 0x224c463831d125d) (w 0x221414b81da8d73 0x1b82528c94510ca 0x1a5636182bb0d2a 0x2946528829d1109)) (q (w 0x213648a884d03b5 0x76a529c6ff0769 0x1b1a432c94510ca 0x26b234dc1c70d36) (w 0x18a2363c3b505aa 0xd6a4d6c5830b12 0x284c1c64a558096 0x6ec0df831094af)))))) (q (q (q (q (q (w 0x296e11d827694b3 0x29761d483ad09dd 0x5a52fc23b0bb9 0x3bc0af4a618156) (w 0x29962b985da94c7 0x1c6a533c1f904f9 0x29ae39b8a698f26 0x116a536c5730c59)) (q (w 0x26c43974a6f87ae 0x134c0aa80bc94e3 0xea41f8415585d6 0x29ce3bd871c87e3) (w 0x9fa53ac4230a6d 0xb1c4094a7783f2 0x20bc33086651056 0xd941b1880894f3))) (q (q (w 0x234c2d388ce94f7 0x221253ec6850d12 0x168a53fc7e906e2 0x165a540c3a9075e) (w 0x21bc00b4a838b4e 0x296400b4a859066 0x53405e4a5994ba 0x5a543c09f09a6)) (q (w 0x2f2424c8d91092 0x16243134a8985c2 0x8e413d4a8b8b06 0x11dc2fa8616951b) (w 0x143c25284e88beb 0x8060dd8200894b 0x2a3e1b982bd06b5 0x2a4606a82c50615)))) (q (q (q (w 0x220a549c69f0ed5 0x177254ac87309f2 0x17da54bc25904ce 0x116a54cc5870886) (w 0x7441a54a9b87ce 0xa2c1c7434b869a 0x2a76140827c869b 0x116a54fc047010d)) (q (w 0x12842734aa187ca 0x73c0ea834889cf 0x2a961f2802e9547 0x8a4553c2b706b5) (w 0x2aae3bb86509553 0x2ab607680e7002d 0x1a42557c22d04f5 0x71c00186bd0f06))) (q (q (w 0x2ace284864e9563 0x2f255ac9810c9d 0x103c01e4ab7899e 0x254c18e88cc9573) (w 0x1a4c34880029577 0x1a4e1ff83f08d23 0x213a55ec02b08b5 0x26043284abf8266)) (q (w 0x1a4c22c498185f6 0x95c122469388ba 0xc6c18e87de848b 0x219c18e886a9583) (w 0x2b1620c845c9587 0x193a563c47d0791 0xc845594ac98642 0x2b2e21089ba9567))))) (q (q (q (q (w 0x15da566c1e50b31 0x1ba22bbc1c10b06 0x109422e4acf8d3e 0x2b4e02685de95a3) (w 0x108422e4ad58096 0x1c6a56cc8ff15af 0x1a7c37b49c39386 0x2b6e016827c8d3f)) (q (w 0x2a9256ec23b04f5 0x1daa552c215043e 0xc7440a469f8d3e 0x2b7e51a82f88ed7) (w 0x1943d64ae18716 0x9ea572c81f15c7 0x9ea12cc25904be 0x2b3c3a94ae7842a))) (q (q (w 0x2ba62538536959f 0x22a575c2ad010d 0x79417b4aed853e 0x1c963c1872495df) (w 0x18bc3274af18dfe 0x1c4e3c1871295e7 0x1942512c5451449 0xc844694af58b4a)) (q (w 0x2be61ec859c95ef 0x117257dc77b0ea1 0x151c1e44afd87c6 0x2c062a3853695ff) (w 0x9ea1b3c3670fdd 0xb42774b038096 0x132c1e44b058052 0x11044fc84e9160f)))) (q (q (q (w 0x2c261eb845493f3 0xad24d1c9a30e35 0x142c2764b0b83aa 0x2c3e03488c2961b) (w 0x2c46266840f0791 0x2c4e28585110791 0x13a258ac3e509dd 0x73c1a74b178a6a)) (q (w 0x2c6e2a28afe9633 0x116258ec2b504f9 0x2b3c17d4b1f809a 0x18bc3264b218b2e) (w 0x11d623d84749647 0x80223dc3a908b9 0xc441858b25842e 0x1f343e08016964f))) (q (q (w 0x11ee1d5847a8f83 0x18a20e4c1c9002d 0xb1c1884b298ada 0x15d62c185749657) (w 0xee0e9803b0791 0x158252bca570ab9 0x1d043b74b2d88e6 0x2cc625484e8965f)) (q (w 0x189a599c99313c1 0x108422a4b3589a2 0xf3c4388475166f 0x21e4437857310f6) (w 0x1ad40ad4b398796 0x2cf627d855c9677 0x2cfe277840109d1 0xbe45a0ca35071d))))))) (q (q (q (q (q (q (w 0x1a5634a81c69687 0x2d160ad8a3f09b5 0x18ac27484cd0c81 0x56c4d0855c968f) (w 0x12a429b8b498a72 0x2d36063815a9697 0x16825a7c2c70c59 0x10a25a8c40907fe)) (q (w 0xe2a5a9c537009a 0x28cc1c54b5586e2 0x9c202803e9467 0x2d66527856096af) (w 0x16ac0f34b5b89ba 0xf220f3c5990b26 0xd6a28ec5230a3a 0x15825aec2e305da))) (q (q (w 0x26643284b5f9342 0x29024ccc5a70a12 0x2d865a680c709f6 0x9fa5b1c3e309dd) (w 0x63c0af4ae795ce 0x2cbe597873e96cb 0x18025b3c2c70c51 0xe3a5b4c5a908e2)) (q (w 0x21ac14986030426 0x288a5b5c7670de2 0x2dac2ae81c7097a 0x1cdc43b883110da) (w 0x21a2511c47108de 0x199453f8b6b825e 0x21ac4428a230d02 0xb5c1c54a238f16)))) (q (q (q (w 0x1e2c378836b0d02 0x21ac442855f1446 0x3745b242d78e6e 0x198425488808f17) (w 0x76c2f885ca9447 0x114a5b6c63d0c72 0x1cc25b7c56114d6 0x291417c4a399472)) (q (w 0x2d7e5af815a96e3 0x56a5b9c4690c01 0x2dd60688a419482 0x5e440781210fd1) (w 0x16f42cf4b7782de 0x2dee232856096f3 0x1f0a5bec1690fd1 0xce41874b7f82de))) (q (q (w 0x1c241da4b8183e2 0x2e0e33288848e13 0x56a5c2c0310225 0x2de25bec12f16fa) (w 0x2de60ed85f703ea 0x16745c3c02d0b3d 0x18f45bc81cf16da 0x2db61e185730c4e)) (q (w 0x74432f86830b8d 0x1b925c4c2cd140a 0x5d417c855d134e 0x2e2e433886b1586) (w 0x11625c6c96f0c01 0x27f42c944818902 0x32c0c28b5a93fb 0x2e463428874971f))))) (q (q (q (q (w 0x2e4e2d3846913f9 0x27aa5cac7410e61 0x19c4074b97847e 0x19944344b998f3a) (w 0x2ac00b813d1737 0x2214315883310de 0x5a5cec53709a2 0x13a41f780a7084a)) (q (w 0x109c5304b9f89ca 0x174c43788330c5a 0x26343004b9d973a 0x21fc2d3899f131b) (w 0x1bec5aa4ba190f6 0x1bf43764ba38e86 0x139401584e88ddb 0x2e9e343886a974b))) (q (q (w 0x27f25d4cb8f0f85 0x116422f845d0796 0x2e8c2ae4bab8b4e 0x197c0bf83131747) (w 0x73c34385c710d6 0x22143f488790bee 0xf3c5c94bad8d06 0x21d443f8bab10e2)) (q (w 0x1a04323838a9727 0x1be43aa87910b26 0x15741e7873f0e82 0x116453f817f10e2) (w 0x2e4c345860d10d6 0x21d444287e90bc2 0x21d443d8bad1106 0x4e4068880e8c8f)))) (q (q (q (w 0x219c5c4879185f2 0x1e4c189833d0dca 0x5fc2e382d70cbe 0x17dc43581cf0492) (w 0x20cc341868710fe 0x1fa400385e110f2 0x2a5427d87c3056e 0x18ac439856d0c8e)) (q (w 0x134443a8ba50c4e 0x14e42a585450996 0xb5e5ce83c30a6e 0x191e43f84691741) (w 0x203c53f81751465 0x2b0c1668139025e 0x21a2372c86b1066 0x1b941638b899706))) (q (q (w 0x220c54a86470d16 0x1c317863d0c72 0x59c59d46478bc2 0x203c3f4877b01a2) (w 0x193409c812f0ef2 0x20cc4338ac3059a 0xb1c5cd477990d6 0x1a3443f85a70ef2)) (q (w 0x21cc32388750d12 0x18e45d28883110a 0x21c4317863d099a 0x174c21086270c5a) (w 0x2e74003887b05ae 0x1804597855a85af 0x191e0ca815e8ba7 0x2df23bcc3590481)))))) (q (q (q (q (q (w 0x1374396877b0d6a 0x4e4407472d81a2 0x1cb6433872d1677 0x134429b804d14c1) (w 0x15cc5b686270c5a 0x21bc43c883305ae 0x2e941f784e485af 0xa04046879c94c3)) (q (w 0x1ee302807b02c2 0x2db6016802b061d 0x8025c9c4690c09 0xc241858b9d8052) (w 0xc2c0e88b9c9743 0x12c3bc4b9d8612 0x111c21e85368ef3 0x21bc16b83c91757))) (q (q (w 0x110c22c42d790f2 0x2ebe22d8870975b 0x1cdc3b3807b0ac1 0x11a426c872b0f26) (w 0x2ec6068815a80f7 0x1bf43aa86bb03ce 0x157c39f87430e82 0x1fa400c854302d2)) (q (w 0x4e40978017101e 0x15c43328869027a 0x1c1c39a874b0d96 0x1ec27b84f3076a) (w 0x11644388469079e 0x21dc419883110da 0x126c2f085cd0c32 0x12a4439887b095e)))) (q (q (q (w 0x21fc22584430856 0xf24442843d0bde 0x21e443782d7094e 0x79e342807b90ea) (w 0x1bfa35dc1a90f85 0x1b2e1da87450f06 0x164c23386330ae2 0x1ddc3aa8601133e)) (q (w 0x1cc43c987410ece 0xf3c2d384d90e56 0x1d2c2b889fc88cf 0x1c1c3ce873508da) (w 0x15ac1da87c30352 0x13c427e84f509fe 0x116443883cf08ce 0x110c4428a2310e6))) (q (q (w 0x21b4215843d088e 0x173430c88771062 0x1ec16b849b0bc2 0x79c441887f0b4e) (w 0x129c1e441e790f6 0x79c43c886f08cf 0x1ee03d868905ae 0x1e720f3c5a70b25)) (q (w 0x87418746ff8352 0x288e19983088e63 0x76a5d9c0a90615 0x131c31d83c90be6) (w 0x2ede0f9859e976b 0x1de42ef4bb98b82 0x129c1e4843d0be6 0x1c0c1da47798ae6))))) (q (q (q (q (w 0x167c0fa80168e07 0x2ed42ef85c10096 0x1de41e48629087a 0x21e441984a7095e) (w 0x1ec2b982d710de 0x167c01683ec976b 0xf9c2d14bbb8b3a 0x16744dc85a2977b)) (q (w 0x5c2e58b869373 0x177c320804b03a2 0xf243bc843d0c52 0x2ed44dc84a7095e) (w 0xb5c43788791066 0x116203dc07b0ae6 0x17bc2334779884a 0xb5c437887900f6))) (q (q (w 0xb5e5bf880e80f7 0x20cc00b8aad01ae 0x61c5d34aad90de 0x203c05f8b4a96ff) (w 0x20cc1f78a2d09de 0x28b64378a6109e2 0x2fc0628b2b10cd 0x21a409c880f1696)) (q (w 0x13c45168665160a 0x1f0c0bc886f14c2 0x11644378a610a36 0x153422087e9110a) (w 0x21bc1e4841d0a6e 0x106c22c4a2d90f2 0x29845dfc475176b 0xf2451688750a26)))) (q (q (q (w 0x57a516c87910de 0xc40444bc18322 0x2df40b486e69787 0x21a409c880f01a2) (w 0x116443884690cca 0x14e42a684410fd2 0x21bc1e4841d0a6e 0x219c439887f10f2)) (q (w 0x2efe5df83c896fb 0x2df65168b7d1721 0x2212580c41d1601 0x86c2e34b7d96fa) (w 0xcf406f830a978b 0x203c0b48b610f86 0x4ec1638139002e 0x20cc3328869027a))) (q (q (w 0x21c41e7886f10e6 0x153422087e908b2 0x21bc1e4841d0a6e 0x21ec516887310f2) (w 0xafc3154a2d96fa 0x28b45c84b7d8c76 0x293c2ad4a2d910a 0x38c2964b9189ba)) (q (w 0x19025e3c4e509de 0x2ac120862b03aa 0x177402580170276 0x1ec419841b1376) (w 0x2f2643c886f0792 0xf34383c7070769 0x15b436285930e6a 0x18d41068627038e)))))))) (q (q (q (q (q (q (q (w 0x1944303862f0c66 0x1dfc3aa876f133e 0x156c2f4873f0e82 0xf3623485a70ba6) (w 0x14e45e5c41d0a6d 0x21c453084f1079a 0x20c443688751792 0xf24215887b10ee)) (q (w 0x220c43f887910de 0xb8c3204bc9945a 0x2f225e6c6270c5a 0x21e443783c91602) (w 0x21c454a83cc9793 0x11042a3845910ea 0x2f2420e85370a72 0x21ec43b883110da))) (q (q (w 0x21e443783c90856 0xf36516888310fe 0x28b619581770715 0x192a1e6c3cd1109) (w 0x2b0c1c54bc9932e 0x15725e7c6f91656 0x11dc22c4bd182d2 0x29ae535855e97a7)) (q (w 0x1cfc4348741179d 0x14b42ae80e10cca 0x220c5d28b0509e2 0x22141b885390d06) (w 0x21d42a687e902fe 0x1a2c43585370a8e 0x21e443783c9083a 0x7545a34bcf879a)))) (q (q (q (w 0x4ec05580a50482 0x2f3c00b4b478096 0x12c4198683168e 0x10741e6807b0bba) (w 0x2d1e43c886f0792 0x12e424f8af10769 0x136426e85ad012a 0x1abc39585930286)) (q (w 0x1d0437e87930eaa 0xf3c39f87430e6e 0x116454a88710aba 0xdc40bf8b4710e6) (w 0x1a2c3f4887510d6 0x15342208547110a 0x21dc43685370a72 0x17642b6842b0c32))) (q (q (w 0xf343418883083a 0x1ec43c886f0792 0x12c2ee43cd90f6 0x2e940538b9f002e) (w 0x2e6a25cc50d09d2 0x1cfe2ee872b86b2 0x2bc6278851f1751 0x2bc432f83130f21)) (q (w 0x169443482c710ce 0x1ba43aa85930cca 0x1c7c390876d0e82 0x21c41e7846912d6) (w 0x15b439f84150842 0x18ac44282b70c4e 0x21ac25c88730c72 0x1a0c343887510fe))))) (q (q (q (q (w 0x1ec43788330d0a 0xf3431c862b10f6 0x1c7e06882f88973 0x199443482c710ce) (w 0x268c4cf4791856e 0x2e426a49a392d6 0x2bc606d815e89ab 0x21fa5a3c1dd0611)) (q (w 0xe2a5cfc87b03ce 0x203a5d4c6511316 0x4e43748ac30f22 0x1d4c434876d058e) (w 0x21c41e78b9f0cca 0x1a342a28885136a 0x15b4315887b0d12 0x108439f47538c4e))) (q (q (w 0x1cb23c8c8710edb 0xf3c3328869058e 0x2a5444287910e5b 0x1ec315875310ea) (w 0x21ec25c8883079a 0x1bfc2b5479190e6 0x2e6a37fc45f08da 0x2e7c561856d169e)) (q (w 0x1d043bb87550c9a 0x114c38d87210f26 0x1c6e43d887f0b4e 0x13fc1958a7f1465) (w 0x1e743e181610346 0x117c23686ff0ad6 0x1a3443f886b0e36 0x21ec1e788850d12)))) (q (q (q (w 0x185c22f8b6e8dff 0x73c12f81750b92 0x4e40978383101e 0x19942eb886906b6) (w 0x1ec43c872d0c5a 0xf3c20a88850972 0x21fc345886b10f6 0x1bfc43a8a951346)) (q (w 0x26d420a8871079e 0x18bc31e84d10a6e 0x12e444183cd0f22 0x1d4237fc87310f6) (w 0x21fc5cf896b14e6 0x21c439688848e37 0x18ac3a989b510ea 0x1bfc27884cd0996))) (q (q (w 0x220c1e6887b10e6 0x26d453046ff8972 0x1cb628585450e43 0x3b4407816f16bd) (w 0x5c1e584ef017e 0x105421380ab0e36 0x132c4c985370f86 0x21c4530846909e2)) (q (w 0x220c1e188791066 0x1bfc39688750972 0x15b4315886f079a 0x221238dc87f0c4e) (w 0x1ec38d84210e7e 0x19c45c5471b8c56 0x219c372880f018a 0x21a416082c70272)))))) (q (q (q (q (q (w 0x264c3e180ab0cca 0x21bc43c8a6109e2 0x1db444282b70786 0x18ac38d868b110a) (w 0x21d425c888300f6 0x21bc1e686ff0e5a 0x133426887208973 0xf3443786ff0972)) (q (w 0x12e64d3874e879b 0x25aa372c5451369 0x1cac31646ff879e 0xf8c272471b910a) (w 0x15cc38d8a648e43 0xf221e6c3cd00f6 0xc6c1c7471b883a 0x15de1d785768e57))) (q (q (w 0x15d2396c0a11511 0x6ec0ff45758382 0x8160dd820483ff 0x15e231fc5890c7d) (w 0xea41f545798382 0xfb61d483ec87d7 0x902167c1bf059d 0x6f41214241837a)) (q (w 0x12c61d684b08487 0xb42101c1bb0405 0xea41f742d1837e 0xb360df82cc87df) (w 0x190239fc58913ed 0x6f412346418b12 0x10a61d58428848f 0x17123a7c3ab137d)))) (q (q (q (w 0x16142e145c58b0a 0x171e2c285c68b87 0x17da2e5c5850b95 0x16142e445f78b0e) (w 0x1d460df8a048b93 0x2c423a9c68d14f9 0x6f4122476d8b12 0x16ce2be85b2848b)) (q (w 0xf522c0c5810c6d 0xe8c20b43d58742 0x8ae0da822a882f 0x16da2dac57d0b69) (w 0x6dc15d45b78afa 0xaee2bf85ea836f 0x7a224fc3a5093d 0xe841e941e98366))) (q (q (w 0xf461d083d087a7 0x15c22b7c1b90add 0x35c25245718372 0x17ae06f8b80894b) (w 0x2e3a31bca5d13f1 0x245bc479189f6 0x1a5e34b80028f27 0x71a001c6990005)) (q (w 0x1afc0e346998d7a 0x1afe36081c68d7b 0x71a360c6c3038d 0x1c041da41c78d8a) (w 0xed638283b48d87 0x19b2362c7870cd9 0x1e3c356466d8f12 0x1a9e3bd86a68d5b))))) (q (q (q (q (w 0x1aaa354c7410d51 0x1bf435746ab8dfa 0x1bf63c187448d5f 0x1b3a380c7830e15) (w 0x1e1435e46cf8f06 0x1b0e3c286c28d7b 0x1c3a382c7750e8d 0x1dd435f470b8eea)) (q (w 0x1c0e3ba87028d7f 0x1b02387c7650e91 0x1d941da46c18eca 0x1a9639a86a4876b) (w 0x1c5a388c7350e21 0x1cd434b47178e6a 0x1c1e39a87068d2f 0x1b4a366c6ef0d99))) (q (q (w 0x1bbc37146d38dde 0xe37780028dc7 0x5a0ddc1bb002d 0x70400b41cd839a) (w 0x6f60de80168383 0x5a0dfc1bf002d 0x210c00b41cb8396 0x1cd640680168ddf)) (q (w 0x5a3a0c855002d 0x216c00b474590be 0x1d263f380168e8f 0x5a3b2c861002d) (w 0x1e6c00b477590ae 0x2600481da802f 0x76a007c00f03b5 0x21140ed40138026)))) (q (q (q (w 0x15be1d3856e83b7 0x15ba2b8c3a70ae1 0x15ec2b8456f8af6 0x15ee47288508ae3) (w 0x15e23bdc3af0ae9 0xebc0e045798b06 0x1bbe1cf86ee8383 0x1cd20edc8e503b5)) (q (w 0x23a43a047359032 0x1d1647987448e83 0x1d223a3c8f10e8d 0x23dc3b247498fe6) (w 0x1dd647687748ecb 0x2d8200bc7a7002d 0x161c3c9478382de 0x1e1e53885928f0b))) (q (q (w 0x21e443784670799 0x13f427a87068f13 0x117c24389728f1f 0x1e6e3a585708f27) (w 0x15ac3e181a900bd 0x1e4c27884ff089a 0x1da4097823509b2 0x1d5457d8869172a)) (q (w 0x21fc4418b9f0cca 0x21ec34686890d0a 0x15b42ee85470096 0x2ce4442841d0bb2) (w 0x12a420e88730bb2 0xf0c1e6849b00f6 0x7f4166405f8f12 0x21bc20e84668f27))))))) (q (q (q (q (q (q (w 0x1764233c3cd10f2 0x17c03d87a78ae6 0x1f9e180875080bf 0x6fa406c6631109) (w 0xe2a419c00f0012 0xcac1c7484386c6 0x21460258242908b 0x215600380a9164d)) (q (w 0x215e1c6869f0c09 0x21f20d5c1ab1731 0x17e02f880d901a 0x18b242dc4c51669) (w 0x1a6a42fc629098e 0x29fc1c6486186de 0x3940e048e992d2 0x7f418749a381d6))) (q (q (w 0x26fe52a8242934f 0x19424fbc0ed02bd 0x2ca24fcc38f1316 0x3941854a05856e) (w 0x3c45424a718592 0xd945b54a7381d2 0x29f65aa838b0fd2 0x13ba544c0c71689)) (q (w 0x9742fb4b1187d2 0x1764594c5df164f 0x286e50d8680966b 0x6aa3aec7070eb9) (w 0x1c1c3b141998332 0x1d6c2d941ab8576 0x3ac0af42bb8d7a 0x2e940528a848ec7)))) (q (q (q (w 0x26dc26c4b3989d2 0x2940268a84936f 0x2d862748ba50a6e 0x22125b5c53508b1) (w 0x2e064408b798cc2 0x64c5064b8b80be 0x17a42f389ae971f 0x126c20a8536935f)) (q (w 0x2cd62108b349733 0x2f3e1c7869f0c0d 0x1f0a42ac0af10a9 0x67c4358969108a) (w 0x67e0d18161034a 0x2ee0ab809f0175 0x13a20d2ca4f09b1 0x6141c5484581ba))) (q (q (w 0xf742dd859c92d3 0xcbc1854bd58ae6 0x27861f489e097af 0x17625ecc5731799) (w 0xf742764bdb8ae6 0x10c00e800297bb 0x26c24f4bdf88a6 0x1ca25f0c4d909ba)) (q (w 0x137404d849f17be 0x16ec4c8409b89b2 0x494407472980f6 0xf341f983b497c7) (w 0x13645f0849b0e4e 0x2f96440886d10ee 0x12bc5f3c3e11509 0x4a45424be99322))))) (q (q (q (q (w 0x17bc20e85d897d7 0x114c021841697db 0x2fc621f808897df 0x2ab407680e105ad) (w 0x2ab60788b1085af 0x1fa2588c4a916c1 0x21ac0bf817517c6 0x1ca42dd87a696c3)) (q (w 0x112404447299322 0x2f8e09685528f4f 0x2fce1c58a130ab9 0x21e45ec83bf0799) (w 0xef41df8be297eb 0x1c625f1c4a9079a 0x8fc5f34bdf97be 0x15cc5ed85df00f6))) (q (q (w 0x109c5f3878897ef 0x12bc4348bf7083a 0x1ca44428bf50cca 0x9741de85f68e53) (w 0x15cc5ed85df00f6 0x1ca45fa853517cf 0xf842d147299702 0x100c2cf4bf583fa)) (q (w 0x1ca44064bf78b46 0xf341df86408e53 0x18ac2ba85d716ba 0x2fe643782c7169e) (w 0x5a45fc8b7510cd 0x4bc09c87e9101e 0x2e2443d83cf0a6e 0x21cc54a8b810e52)))) (q (q (q (w 0xefc097855296eb 0x2fe61e683bd1713 0x198c332887d10d2 0x2e045ba8555110a) (w 0x2fee176864096eb 0x1fa4407854317a1 0x23a5e8c12f0272 0x2f444344bfd8502)) (q (w 0x28f439d88850cca 0xf3c5ba849b09b2 0x2a54439872910f6 0x2dd605f84ee8e53) (w 0xfa42764bff8796 0x300e1ef84ec9803 0x2214358873717a1 0x100427780bf02b6))) (q (q (w 0x5a458884f1079a 0x4e4407812f0fd2 0x2e0c434880d0952 0x56a406c7291702) (w 0x2fe443e46e78dce 0x12a42aa88850cc6 0x219c19082f897a3 0x3016190899897f3)) (q (w 0x2e0c4348bd11701 0x12c2394c729101a 0xf0c58084b1815a 0x2e0e055830a901b) (w 0x2f46394868910e9 0x28b2474c8e910d5 0x23a2516c7e914fe 0x1e743f4886b02f6)))))) (q (q (q (q (q (w 0x23a451686ba91d3 0x264443d46bb90d6 0x302611a85f6980f 0x2f620cfc19f0d75) (w 0x1aee43c8be70a5e 0x1f0c3c086fb1459 0x302e27885230ca2 0x122c474869f12e5)) (q (w 0x10242b5497388be 0x2fa45ec4c0d881a 0x302a5f4c3bf10f2 0x148c3e1832b025e) (w 0x15ac09789729817 0x2fa443d85a71816 0x21a4441813d181a 0x21ac43f805f0cca))) (q (q (w 0x2204331887d17a2 0x1ca443a88850cc2 0x55452a8a8492e7 0x46c08e82c701be) (w 0x5561898ac31522 0xe40aa8bfd0711 0x17c51688e90f86 0x152453f85650ac6)) (q (w 0x30242ec415590d6 0x2f3429788e98bbe 0x1bc44ba8b9f0ada 0x1aec43d83cf02aa) (w 0x21cc441887912e6 0x1994434866310fa 0x220402f83bf077a 0x1ca443a88850cc2)))) (q (q (q (w 0x21d43468bd110fe 0x14d45ec46bb8e52 0x25ce1df887917ce 0x118c516c5e70c01) (w 0x126c26c878f17d3 0x15b42b88bcd0e96 0x21ec1e785a7173e 0x21b443b887912e6)) (q (w 0xefc331887d10e6 0x2214330888100be 0x2a4c37889751486 0x21fc35d819f0dee) (w 0x220c394887517a2 0x1ca443a86bb0332 0x17c2888b108333 0x1ca443a81991702))) (q (q (w 0x21a437d8154833f 0x15b45cf86650eae 0x258c5e683cb07ba 0x221444188790952) (w 0x1444344887f077e 0x6645c0819f00be 0x29520ccc72910ea 0x159c0cc46bb858e)) (q (w 0x1a343948875033e 0xc220ccc72910ea 0x152c1e4419f858e 0x111c59347298a9a) (w 0x30024b9c5d90bbe 0x1c4c5294b2781da 0x10b45e8cbef0e27 0x1bfc27b83cf17fb))))) (q (q (q (q (w 0x16d225dc4bb08d2 0x270c302475d8eba 0x3026341887e9387 0x167c2ce802d03fd) (w 0x3036261874e9817 0xf22607c5ef0bb1 0x902608c5170a1a 0x177c2f98c138096)) (q (w 0x13cc2ad4c158bb2 0x10045dd4c178a76 0x147c1e44c198b3a 0x11044b64c1b8a4e) (w 0x12c429b496d8996 0x30761b2838a8963 0x18141fd82110eb9 0xd941c6475d8c02))) (q (q (w 0xd6c05582ce983f 0x5bc0638b5a9843 0x309600187189847 0xf325c5c3bf1715) (w 0x15cc2008c1909c2 0x1392613c86f1322 0xd6a614c3cd0806 0x30a2615c2c7046a)) (q (w 0x119c5f34c298952 0x12bc31644678b7e 0x30be062815a985b 0x21f24d3c0df134d) (w 0x145c1e68c318cc6 0x30ce5c081990952 0x176261ac46917dd 0x1cbc4d885930ada)))) (q (q (q (w 0x2f6c43d83cf09b2 0x1ec3c4849b083a 0x16942068c31079a 0x30cc4398b8109e2) (w 0x1f0c6118b3a80f7 0x2cee27883cd0a4e 0x19d45f78b690e25 0x1bfc2ad8c17085a)) (q (w 0x28f450b8a930e76 0x2cec24d84d90e5e 0x21dc234866510d2 0x1734278887510da) (w 0x1ec613887b079e 0x21cc2278b810332 0xb04315407b9866 0x1ec60447138c76))) (q (q (w 0x305c04d407b8332 0x221403d8c309677 0x2d863438b6080f7 0x301e1e583cf180d) (w 0x2f9438a84f70e05 0x21dc2e68c0717de 0x2f9260bc61910da 0x18646038c170aae)) (q (w 0x136424e8bde8aaf 0x29a45218be517de 0x2e442e987370bce 0x21f4418886d0ab6) (w 0x5d403b4c1788d2 0x157c352801f030e 0x25d4508874b0b2e 0x27f43b3876f0ae2))))))))) (q (q (q (q (q (q (q (q (w 0x10c5e885e717d2 0x11a443688770dfe 0xf3c60b84f309ee 0x1de3658570803f) (w 0x2bec3b3859317d2 0x2e9a352c71d14d2 0x13dc27986a5003e 0x119c43d83cf182e)) (q (w 0x186443688770bf2 0x30a443985a5110a 0x12ec59d401f90fa 0x1dbc5348a431422) (w 0x19d41e786010ece 0x119c234801f10f6 0x30a4439868310fe 0x20c443688770b4a))) (q (q (w 0x2214331887d0c32 0x12a45f18b38803f 0x309420b44679622 0x10c00e83b3093a) (w 0x290c4b5809b09b2 0x156c5c8873714d2 0x29f4435401d88d2 0x197c5b086870626)) (q (w 0x15c0434043910a 0x21ac1c38a7c882f 0x18bc340868716c2 0x2a4c3c686050086) (w 0x1d0c39e87390df6 0x48c4074387910a 0x12ee0bf81750fd2 0x179c25d83870abd)))) (q (q (q (w 0x13dc234887717a2 0x74343886b09e6 0x21b44188619180e 0x1994434846710e6) (w 0x7c442866310fa 0x6645c0807b10ea 0x1cf425d855e870f 0x1a1c4358387142e)) (q (w 0x2214332886908d2 0x664604819910ea 0x2da45f3887a870f 0x2a4c4b58bd1082a) (w 0x21f44368877142e 0x219a233c4690bf2 0x1a6c1898315033e 0x1664148838b03ba))) (q (q (w 0x1d742b8886b0b56 0x1d2c34386010c0a 0x1c243838afb0ece 0x13dc2ac871d14d2) (w 0x1bdc3978be50aae 0x21b443b846908ce 0x21a430c86431062 0x14ec33a86790cca)) (q (w 0x2c444398c070a7e 0x198c43e83870a72 0x21d403d801f110a 0x6646048b810332) (w 0x1ee1638ba0803f 0xe1e2b886fd0d31 0x7e0cc8685003d 0x12c20ccc3e31381))))) (q (q (q (q (w 0x119e59a89730786 0x1672258c42108b1 0xb5c0af455787c6 0x5840b7880f16ee) (w 0x156626189b485af 0x26d2352c25d0481 0x119a263c4d1098e 0x9c08c44678842)) (q (w 0x1562365c3f10056 0xf6422a45598996 0x26d424d89b68ebb 0x21ee20d8c0e8edf) (w 0x1dba4dbcb6b1369 0x7c5d7476f8842 0x184420489b894fb 0x265e4cb855c9623))) (q (q (w 0x25ba361c6c30e19 0x187417c470d8842 0x2ce609e8a848c3b 0x199443489bb0276) (w 0x11045c487889677 0x21c4210876f08b2 0x108459d8873003e 0x1cdc521866510d2)) (q (w 0x2e0400f8871110a 0x2cee1eb83cc8edf 0x21c43b7870d0ab5 0x22146188875003e) (w 0x2d8621d8b068edf 0x108c40782d71695 0x38c53980ef0f86 0xb5e05f801f10e2)))) (q (q (q (w 0x29ce618842117cd 0x2d2e442801f10e2 0xefc5f18beb0aa5 0xf344da89bb077a) (w 0x193a5b4c4a90842 0x22125b5c62f1586 0x17ac59c4a7394e6 0x2ce619e807b1522)) (q (w 0x1c1c18a8319038d 0x19dc2f485e70716 0x1a040978a7e96ef 0x2e325c4c8850c5e) (w 0x2ddc5c480430b4a 0x21ac25d8b3910ce 0x13cc27d87c30d0e 0x2da4210887309ee))) (q (q (w 0x198c332887d10d2 0x1ce437d8a930f1a 0x21b443b87430e7a 0x21fc00f88711062) (w 0x2d2c442888309e2 0x10e43a8b810ede 0x189a25dc7791509 0x2cec27247398c72)) (q (w 0x21c45b488729063 0x12ea43bcb81003e 0x12ee23f845b07b6 0x12ec22c84790f11) (w 0x2dfc2af44798842 0x4ec23c879d08e6 0x220c43f866510d2 0x21d45c088850086)))))) (q (q (q (q (q (w 0x2214618801f10e2 0x10c27c88768087 0x221461888750ede 0x11e620d89848087) (w 0x106c1e684e108a9 0x1dbe26183cc8977 0xf223cec477158d 0x128c43c886f17a6)) (q (w 0x11f458448319062 0x2b1e25684e890ef 0x2c2602186831105 0x6624c3c9870e85) (w 0x6661e1887910de 0x15d45e684e108b5 0xef41e184bb0332 0x21c45c0887910de))) (q (q (w 0x6665848643003e 0x21bc1e484a30799 0x10044e043cd90f2 0x21bc43c83cd077e) (w 0x21c45c081991862 0x2fe20ccc885003e 0xadc5b180bf05ae 0x1bb4313862b0aea)) (q (w 0x1d0c3e184a3099a 0x156c4c983c9079a 0x66422f847708fa 0x2e0443a887910de) (w 0x2c2400f88710086 0xf0c294419989e2 0x108443842d7877a 0x21c422c8c31003e)))) (q (q (q (w 0x14a225dc885003e 0x12ec23e8c310ede 0x21c40218b810332 0x22145848643003e) (w 0x20c420d83cc8333 0xf3423e8a6e879b 0x221400f88711862 0x12c423b8788879b)) (q (w 0x2daa25dc01f10e2 0x2d92294c62b0622 0x12ec618457581b2 0x16ec57c44bb910a) (w 0x1cfc185476f8ae6 0x27aa3c4c2c70c56 0xe2c2948a7f0256 0x21bc3c48ac3040a))) (q (q (w 0x126c5cd886b0c86 0xf6c26e84d9017e 0x22143b78a7d0796 0x7c438847d077e) (w 0x26243458c311486 0x1d0c39b873b0df6 0x2a5443988850aba 0xf361e684bb0c86)) (q (w 0xf6c4ed8b1f1509 0x21ac0ba845b101e 0x11f41e681610d16 0x2e0443a81990976) (w 0x2c2400f88710086 0x666242845a8087 0xf363008b2f0ac1 0x275223ec4f90ac1))))) (q (q (q (q (w 0xf9c22e44bb8796 0x1fa40978b9a8a53 0x10c43a88850a86 0x1dbe1f18ad08087) (w 0x1e2605680a516c5 0x20c62ce840d1371 0xf22435cbc90ac1 0x117c5af4a6f8886)) (q (w 0x29fe1ed845a94fb 0x2cb454acb2f0c0d 0xf642bb4ac388e6 0xf5e1eb896295a3) (w 0x5541e58977173d 0x2cd42b384550ada 0x21f443489b70842 0x220c331866514e6))) (q (q (w 0x1a34344868510fe 0x2de4440805f077a 0x21c40218b8b08ea 0x22144378879003e) (w 0x103411085ca803f 0x18d431989ae8087 0x55621f806080bf 0x17da434c5731371)) (q (w 0x6ea437c64103aa 0x224a438c0290152 0x108429448798d0a 0x21fe33188a090fb) (w 0x9ea441c6611141 0x1772442c5dd0c1e 0x261c2b049b7847a 0x10d425f86c6930f)))) (q (q (q (w 0x5140a1820d04a2 0x83608f8836828b 0x9463328139110d 0x2e8a21ac51509d9) (w 0x150c52b44bf8a86 0xcac44f46c786e2 0x29ce02581bc94af 0x177a128c2511141)) (q (w 0xa8c13e4af98ae6 0x16bc2d889ae9613 0x2ce61ac862a965b 0x221a106c1210419) (w 0xdc41c64b3b8cca 0x2da603a888e9697 0x2dae284832b17e5 0xe2a5bbc07510cd))) (q (q (w 0x1a625bcc32506d6 0xf225bfc283050e 0x20da5c0c5510a9e 0x2444a8013001e) (w 0x133426186269713 0x2e36033888e9717 0x177a5cdc2a704f5 0x15cc5c54b9f8aee)) (q (w 0x2b9c101827e9747 0x20425d7c23d174f 0x2f4e0b98bc984a2 0x2bfa5f1c02d04fd) (w 0x91413f4aff8996 0x2b429b424584fa 0x2f9e153827c97cb 0x2aaa5f5c5390ab9))))))) (q (q (q (q (q (q (w 0xb041ad4aab9486 0x25de4bb859497e7 0x2d5a5c4c8951711 0x2d5e044808d043e) (w 0x2fe61bf837d1711 0x27e614685a713f1 0x26a632889a90b2d 0x2692603c09f02ad)) (q (w 0x156c2e9873b0cde 0x15cc59445d38b4e 0x10341e44b2997b6 0x30262b98ba31832) (w 0x223441b89eb1859 0xb0431d8628981f 0xcfc1a18b88982f 0x30961ec83c89833))) (q (q (w 0x118c229842f0c01 0x25d43b387551432 0x22b4163892c885f 0x1f4a231c6650cc2) (w 0x309e18d86b90a36 0x1f8a614c1dd04fd 0x7443204c3182fa 0x30de22187789867)) (q (w 0x13b24fdc9fb0b29 0x260261cc4e510e2 0x16742d185a503ba 0x30f621c84929877) (w 0x6fa51bca37071d 0xb8c1664c3f814e 0xc2a620c62d0c4e 0x30342764c43867a)))) (q (q (q (w 0x2c5422e8c0d88b6 0x10041f74c4587ca 0x12ac623c4ef09d2 0x312e254862c9893) (w 0x12a431382e30c59 0xb8c166862c85c7 0xa0413d4c4d8952 0xc3a628c38f189f)) (q (w 0x6ec13f4c5383f2 0x19543204c55837a 0xc6c51b4c57899a 0x168c10d81fe946f) (w 0x5ec1c64c598b3a 0x309c4494c5b86c6 0x2c5426184ec984f 0x12143d64c5d87ca))) (q (q (w 0x317e146828b1256 0x176255fc137157d 0x1f02352c5df0d4a 0x168a630c7d101ce) (w 0xf741e44c6387c6 0x31961f18c5887bb 0x1dd4633c4210bbd 0x31ae30685dc98d3)) (q (w 0xf42636c6cf0d31 0x28da361c3a10d86 0x155c4994c6f851a 0x1caa638c5830b0a) (w 0x30345b1472b851a 0x9c2606c3e315fa 0x28c417b46d58daa 0x171c32f4c738de2))))) (q (q (q (q (w 0x31de27884ec98eb 0x31e607580e5141d 0x2cd263dc02b0b45 0x3ac61f4c7d982a) (w 0x249a63fc30f0612 0x31ac22c4c8183ca 0x320e054862a98d7 0x1162642c5b90b3d)) (q (w 0xd641884c878906 0x177a645c27f1913 0x1ed221ec5db087a 0x1e62646c90900d2) (w 0x1ea2647c06900ea 0x3246647881b00ca 0x11b43034c938116 0xf3623483cc992b))) (q (q (w 0x224a64bc075103d 0x34426d4c819902 0x20540b987a29933 0x2bbc00f4c9b918e) (w 0x32762a1855c95df 0x7a64fc5f10bb5 0x3640174ca19922 0x329614688c29947)) (q (w 0x329e1ac85350bbd 0x32a646180751029 0x329e3148ca70c4d 0x10542f089c312d5) (w 0x270e23485df0bb6 0x32ae3db82a311a1 0x24fc00780090e89 0xa7414b8008995b)))) (q (q (q (w 0xa7414b8832995f 0x3c004883a9963 0x6ec13b4cb39162 0x76c0078009037a) (w 0x32de1ab827a996b 0x32d2659c0131965 0x208c5578cb58026 0x13e4274881c9973)) (q (w 0x3c39a4cbb89e2 0x208c00988230012 0x3c009883e997b 0x1cfa65fc8c90012) (w 0x231a660c62910be 0x2ac1884cc38d12 0x2114087815e998b 0x21164cb864e821f))) (q (q (w 0x265e0988135107d 0x85c16e82ff0691 0x33265fb83ec998f 0x2312665c5730b45) (w 0x167a666c8cb079e 0xb941ad4ccf8ae6 0x87410b827699a3 0x335601a811499a7)) (q (w 0x335e13f82310489 0x2422668c2dd19a1 0x213a66cc46b08e6 0x57a66dc1350262) (w 0x36c0874cdd8326 0x337e0fb827c821f 0x338640385090f79 0x22a2671c2dd0621)))))) (q (q (q (q (q (w 0x12b46234ce580d2 0x33a60fb831099cf 0x21c047844500c5 0x46c55b811299d7) (w 0x9f255bc0d90066 0x7ec13f4ced83da 0x33c611d85de99df 0x2e42679c0291399)) (q (w 0x2e940794cf589f6 0x7ec13e4cf789d2 0x31ce639838899f3 0x121e243848b0791) (w 0x32f267dc02904f9 0x75465c4cfd84ba 0x176267fc263039e 0x125a680c5db009e))) (q (q (w 0x157a24ac495077a 0x4f439a449788d2 0x180a682c13b1a07 0x34261468d078b4e) (w 0x114a685c0390229 0xf2236ec4d90dba 0x10044c8448d891a 0x2eb45ed4d0d881a)) (q (w 0x343524d0f8836 0x34460f981ef059a 0x18b431d8b97197a 0x344e2b988190c4e) (w 0x206431c8d0f0791 0x30dc5ed4d0f9046 0x1cd42128b29084a 0x343c3148683015e)))) (q (q (q (w 0x30de1ec83e70ae6 0x32f4687c5c10b3d 0x106c5ed85f31a26 0x18e431d83c9087a) (w 0x208c40c8c370c4e 0x30de1ec83e70ae6 0x2f3425787790e69 0xf0c20d8bdb0886)) (q (w 0x167a68ac5731046 0x2e5c65e85bd1a22 0x2f6c2ef8b2904ba 0x26d2688c5731032) (w 0x34541e4885b094e 0x20641f383d9186e 0xb321ecc5731046 0x129c313863d14f2))) (q (q (w 0x1cd41f0841d0792 0x15cc41188190156 0x1cd261bc359009e 0x1cd268ac3e9095a) (w 0x217c38d83e1095e 0x20640278c370c5a 0x1cd261bc5731046 0x323a68bc4af084e)) (q (w 0xa344e14c8f8116 0x2f3268cc81f102a 0x208c1df83e11a2e 0x327c2e54d1b8ae6) (w 0xfa43c28bbb039e 0x189c31e80ab0e6a 0x176c1ec8427094e 0x10f468d83c910be))))) (q (q (q (q (w 0x15cc40c8823186e 0x189c31e8d10986f 0x15cc1e1885f0946 0x208c1f48d15179a) (w 0x1e12688cc370ae6 0xf0c25386270c7a 0x13d427e87028f0b 0x290c5f784d90e2a)) (q (w 0x11b4300876714d2 0x88424d808b0f32 0x110c41485cb179a 0xf242158bed0896) (w 0xfb42d280270f0a 0x208c40c881d1776 0xf2c2e68821102e 0x178441683d91036))) (q (q (w 0x30dc2ef8bdb04ba 0x12c68844f58ae6 0x15cc61b85df09ea 0x204c332882e89eb) (w 0x30dc2ef823f0f0b 0x12bc5e64c378ae6 0xefc1f08c370e6a 0x13d62b9882309ea)) (q (w 0xf8468b86831651 0x33f261bc4f5077a 0x2eec21e8bdb0b82 0x345461b83c90e36) (w 0xf642b988231032 0x1c6e27a863b0c72 0x17042cf802d1a25 0x15cc5ed825d197a)))) (q (q (q (w 0xf2421e841d09ea 0x18ec31c88231032 0x17da61bc57309ea 0x19944094cfd8d06) (w 0x30dc1f089eb1a23 0x15cc40c871b0c5a 0x305c688471b905e 0x196c1874c378ae6)) (q (w 0x189c31480af059a 0x30dc65385731776 0x1cd41f0802d0056 0x189c3148d15015e) (w 0x15cc40c882f0e36 0x346238dc4f507b2 0x9ec40786850d0e 0x176c131881b0796))) (q (q (w 0x1c6c11b8c9f1052 0x30de1ec857309ea 0x17dc21e8b971a21 0x206461b86831a02) (w 0x1c6c002882f0ae6 0x8646474c3789ea 0x32f454c880f042a 0x206c12e823d008e)) (q (w 0x1468b85de991f 0x15cc61b862d0e36 0x2f6c1ec8c8e994f 0x32f42e0859f009e) (w 0x18ec38d8ca7046e 0x15cc27a8c370c52 0xf221ecc4f50d06 0x2ca227ac5ef0b76)))))))) (q (q (q (q (q (q (q (w 0x16ee27a85cb077a 0xafc314885f0c76 0x8dc5ed8c59197a 0x2064002804f047a) (w 0x15cc2d1821b1046 0x1cd211bc3d91322 0x18a412080af03f6 0x170631d8c170c4e)) (q (w 0xb0439a81fb0481 0x1c6e3138629015e 0x170438d863d0b75 0x206412e85d5197a) (w 0x15cc2d1821b1046 0x16ee11b83d91322 0x16ee2dd853517b5 0x1c6c411863d179a))) (q (q (w 0x168c11b81d50b82 0x1cd22e0c57307b2 0xb2462c45d58f26 0x17562d185d5000e) (w 0x8d42ea85bb0c59 0x8dc2e08cbd0462 0x26442b985a30436 0x33fc166423787b2)) (q (w 0x324a2ddc1d503f2 0x177c1ec85d5084a 0x17064078573046e 0x8ac18b831f18d9) (w 0x1bb413882f70082 0xa3c30187710d46 0xb1c408808b0f32 0x16ec40785c106a2)))) (q (q (q (w 0x10443208629056e 0x20b42e583bf0812 0x16942e688211016 0x26442d1821b03ba) (w 0x75441485e107b2 0x17dc13482630492 0x15cc11b85db087a 0x18e425386268b77)) (q (w 0xf644c885bf0792 0x208c2b98237087a 0x264430585bb1032 0x15cc11b85db07b2) (w 0x32f4161885e8b77 0x208c40c8c9f09ea 0xf644c885a30436 0x16ec2b982370bb6))) (q (q (w 0xefc31c886889eb 0x2f342df83c88b83 0x206405786270b82 0x10f41ec89911046) (w 0x13d42dd8573046e 0xf242df886e8b77 0x13d42dd862910be 0x264411b85db087a)) (q (w 0x208c40c857307b2 0xf6614b827a846f 0x13d644f84ff0f89 0x1f4a2ddc4090b95) (w 0x24ba2e0c4f909fe 0x17062e087df09f6 0x175648885090fa1 0x6ea38dc0e51989))))) (q (q (q (q (w 0x247a3c9c133026e 0x23f22eac5c10baa 0x283a407c7cf09f6 0x117c4fe486f94b2) (w 0x31b605684e8986f 0x207a647c77b0c59 0x1a1c346882d0a12 0x2bc2649c8150f7e)) (q (w 0x8c413d4ca78322 0x35c2558cba998b 0x46a65dc4f9103a 0x9ea67fc03301c2) (w 0x8dc4154d13847a 0x88410d827c9a2b 0x4d4098886e9a2f 0x58c6174d1981de))) (q (q (w 0x346e1e78b5a985f 0x279c3cc8187103d 0x347611d8b5c93cf 0x347e44d8469111d) (w 0x348615482ad1711 0x1e7a691c0b70239 0x5fc50f4b8d971a 0xd046914a1f86c6)) (q (w 0x144457f4d239836 0x34c06c883695ff 0x15e61d785789a4b 0x552438c3ad10e1) (w 0x16145e241558092 0x31e60778c78978b 0x326a60cc3351831 0xeac5b049e793ce)))) (q (q (q (w 0x326e06d8d2496c3 0x33a2419c0131065 0xe146134ce981e2 0x2cce0058b32984f) (w 0x2f325a9ca2f16a5 0x13ec6114bcd9516 0x1b1e0bf86c69847 0x348a55bc1d1156d)) (q (w 0x15fc4d74d2383b2 0x2cb62be8b2c935f 0x20ca02fc57f00bd 0x1c55b483383b6) (w 0x2dae0c28b6a956f 0x349649881691011 0x18a2659c8b11965 0x4fa693c85f0c82))) (q (q (w 0x321a694c005000e 0x2e1c1f64d2b8842 0x1eea5c3c9910ae6 0x1fd2696c90f08d6) (w 0x32d2697c79708d6 0x165a698c333065a 0xf3c36e4d33879e 0x243c1e7894c9a6b)) (q (w 0x34e60bc87ee9a6f 0x34ee2cf8bf70b95 0x258269ec68d103d 0x2e0a69fc94d0b4e) (w 0x13c1204b8381ca 0x6ea6a0c5db0bb2 0x23fa6a1cc7f03ee 0x30fa6a2c7ad08da)))))) (q (q (q (q (q (w 0x10844b84d478056 0x176c21e85f69a93 0x251c2d389529a97 0x3c0098c549a9b) (w 0xa740ed8caf1a9f 0x4c3b24caf852e 0x35464a08009001e 0x1a4a664ccc90b45)) (q (w 0x24826a9c005084a 0x346a6aac91d0c62 0x1a344954d5788d6 0x280e1168a029ab3) (w 0x2a3a6adc44b00c5 0x26fe1b981d5137e 0x3302547c0e30615 0x7cc3bd4d5d858e))) (q (q (w 0xb1c0cf8d5f9a4e 0x358e2a88b129ac3 0x702698c5831a61 0x160c004800f0026) (w 0x359e15e88329acb 0x22426b4c0130375 0x169c32644f589ea 0x35b6658827a9ad7)) (q (w 0xebc1d583b911d1 0x23a625486268773 0x2a726b7c4a91749 0x2a643bc4a9d83f6) (w 0x67c014830a9ae3 0x359c1854d73858e 0x2c1a6bac02903e2 0x13a42778a5d0802)))) (q (q (q (w 0x352c13185da9aef 0x35ee1108d3a9af3 0xc2a6bec1eb04f9 0x7e41844d7f81d2) (w 0x13e02784589b03 0xc2c18781f31acd 0x33260f98cc89b07 0x206a6c2c6611055)) (q (w 0xf3c04d4d87879e 0x174c38688268137 0x20a44178d898cc6 0x34126c5c4f9104a) (w 0x36242788c9319fe 0x32f41c28d8b103a 0x2094414837506e6 0x1a1c41683950722))) (q (q (w 0x20bc1bb87e30a86 0x207467f8d029a0b 0x13c464984f91976 0x341440d84690ba6) (w 0xe443438395105a 0xdcc65e8385104a 0x20bc40f854306ea 0x1a2c41483770fc6)) (q (w 0x20ac11b8826872b 0xe54649c6610cc6 0x13f43254395905e 0x2602596c9af165a) (w 0x260619084ff0196 0x359265dc2b905f1 0x359267fccd119a6 0xc22681c3310676))))) (q (q (q (q (w 0x2a041118d831a8e 0x34160f9859f0b46 0x318626b80ed18c1 0x1f5400780130f81) (w 0x1dd26a3c7d50012 0x24dc009800f0012 0x4c00481bc9b13 0x36366b28d269b17)) (q (w 0x21226c7c3370666 0x240c009800f0012 0x24140f2888e9b23 0x25f64be85949b27) (w 0x22d2672cce50f41 0x1f426cac6690cce 0x2c826cbc0d1018a 0x244274b2183ca))) (q (q (w 0x1e526ccc00f0026 0x1826cdc17d02f2 0x22aa030c157008a 0x36763e38813018e) (w 0x365c3e280c71121 0x367e00780169b2f 0x1d026ccc9251b31 0x24cc00780130012)) (q (w 0x24ce0098cac8e83 0x32b6201840d12c5 0x36861ff840712c5 0xbea6d1c28b0719) (w 0x30fc2744da581a2 0x36a633289309b4f 0x36ae49486631261 0x36b66d4813d1159)))) (q (q (q (w 0xe226d7c23b15cd 0x18bc502497792ee 0x2bec32689f10b2a 0x2d9a502c9890d3a) (w 0x23fa6d8cd5d0cae 0x273456b887500ea 0x3ac014802b103e 0x198c494813b109e)) (q (w 0x36a445689311b5a 0xcb46158d8e9b67 0x4e464b4db58722 0x2b5c47f81f710ea) (w 0x213c6d98311005a 0x24a42318dad0276 0x36a445689310cc6 0x25e64bc8bb088c7))) (q (q (w 0x1fe440f816716aa 0x24446d9c12f0272 0x1a1c32e88c71ade 0x24b46d488ad1b6f) (w 0x118c44989310cc2 0x133439f4db98626 0x12a46b78dbb8c56 0x369456785949b7b)) (q (w 0x169c11d887503ca 0x1a2c1c8892b06b6 0x36f44888db3118e 0x33042b68139103e) (w 0x36a44568db9125e 0x198c4948661125a 0xc4c23188931262 0xf2c1e78ad8959f))))))) (q (q (q (q (q (q (w 0x9ec2d388751642 0x34434583971256 0x4e46d9881f118e 0x24a46d488ad06b2) (w 0x118c44989310cc6 0x2b664978acf0626 0x38408883cb005d 0x1a2c2b6834b0b32)) (q (w 0x169c317892b0c4e 0x26c43bb86510c9e 0x2bbc0f286e91462 0x2c1427889cd10ea) (w 0x2b6448884a91ade 0x24b46d488ad125e 0x24c433189290cc2 0xadc18984631126))) (q (q (w 0x8a4138434b959e 0xc4c6db834a959f 0x19844968da9115a 0xd2e23188931262) (w 0xdc40b389790719 0x9ec3fc881f0502 0x273256cc12f0272 0x2444577c4a9160a)) (q (w 0x23fa56cc23b15b2 0x56c03a80bf162a 0x59c1c586f10d62 0x4e43fc881f06e2) (w 0x325c47f4db7825e 0x35bc6138db6992f 0x231c56c88750952 0xe32613c9311126)))) (q (q (q (w 0x24ac3788db7851a 0x3440ad86830d62 0x207c35c837102ce 0x4bc09c8db30ff2) (w 0x309c48888c71126 0x22b44638ad910ea 0x24a4330892d1b52 0x118c44989310cc6)) (q (w 0x36a409c88ac95b3 0xd646258910984f 0x1d2c2ed864b0f1e 0x15c421985e10cde) (w 0x165430386030ada 0x26544c48afb0ece 0x22b449188df0dae 0x24a4330892d1b52))) (q (q (w 0x24ac2d389310cc6 0x248e343892f0d16 0xf2c2b685e1186d 0x2b5c2ef85dd08b2) (w 0x8a403a88ff0842 0x198c494892304e2 0x1a2c49585a71262 0x207c56c8687125e)) (q (w 0x118c44981e5184e 0x30de20e85dc9247 0xdd404380630896 0x69c018839d06ae) (w 0x28ec6174db3825e 0x36cc3e980c50642 0x2594497812f0ff2 0x9b40f289230502))))) (q (q (q (q (w 0x24a46d68da9115a 0x118c44989310cc6 0x1a1c345892b0696 0xd2e613881f15b2) (w 0x8ec1ad839304f5 0x118c1608d6c88c7 0x2b641a588750476 0x22b44708925000e)) (q (w 0x24a4330892d1b52 0x213a1a5c9310cc6 0x22b46d6834b0276 0x121430b434b9b52) (w 0xc6c0b6838a88c7 0x176c3078d7890eb 0x25966ba830e9247 0x2b661648c830615))) (q (q (w 0x17da613cc3f1905 0x133431f4c838896 0x35b610e82b08c7f 0x234044821f0561) (w 0x1f5c0b688249b53 0xd6c17f82769b5b 0xeb41dd8bcc9b67 0x8cc4eb4db9875e)) (q (w 0xb1c315423386ea 0xc6c56f872a9b7b 0x2c660ea8b1895bf 0x1a3448d8d091189) (w 0x116447e4dbf8d12 0x33045ce8d269b83 0x370e33288aa973b 0x176448c4dc5858e)))) (q (q (q (w 0x10542b685e10b9e 0x117c2348dc08b9f 0x9c44ca87670c0a 0x18a432b830903ba) (w 0x1a14488856d1b8a 0x1a0c48d828d1242 0x173c20a8687118a 0x17442ef89189b83)) (q (w 0x174620a856d0452 0x371647e8bb51669 0x198c22f84691232 0x9c44ca87670c0a) (w 0x17446e0889103ca 0x1a14488856d0b9e 0x1a0c48d828d1242 0x37122e8c687118a))) (q (q (w 0x370648d845f08d2 0x17646e2c42111f9 0x18142c685e112d6 0x198c48c8dc10c0e) (w 0x1b6c4ca8a190ece 0x2314490828d04e2 0x1a0c34389111236 0x22440f2856d0d0a)) (q (w 0xc7c2f486989b8f 0x8417d8921062e 0x212c489844f07a2 0x8422888fc8043) (w 0x165c301860707ea 0x265434e8afb0ece 0x22440f282710dae 0x26ca010c91f0b4e)))))) (q (q (q (q (q (w 0x24846938635056e 0xa1434d82d3062e 0x244c2d380210512 0x247c44881e51096) (w 0x1e0437689f08043 0x349c32683d1856e 0x1d3434d82d30c6a 0xfd62b686190ae2)) (q (w 0xfd44d9c6611239 0x248448f884b1226 0x22aa1fac68b118a 0x372649086650272) (w 0x1a6c1b58a1b16f1 0x286e33085710e9a 0x23f422f8a6b08a5 0x17842e784630c2e))) (q (q (w 0x372440e81751436 0x1a24488884b1226 0x118e34588c51242 0x294c37e86610ae1) (w 0x118c28085ad0a7e 0x247c48988db0c8a 0x169449086891222 0xf4432744638b1a)) (q (w 0x1a6c16986351a4e 0x198448e85710e9a 0x29240f283f508c6 0x15b442589131122) (w 0x1a2c4628921123e 0x22ac1638b9c87a3 0x24843308665123a 0xa2c3d583d107eb)))) (q (q (q (w 0x15b413682870506 0xa0434588c50b16 0x18c431a838687a3 0x118e56e88aa870f) (w 0x1a2c462892106ca 0x248433284628b1b 0xf442e7c87308c7 0xf4648d89190502)) (q (w 0x25a2322c53b0e0d 0x118c48c49698656 0x248c11d8dc29437 0x286e48c856d1436) (w 0x26417d4a6b9242 0x31cc37881b71462 0x4bc3fb4b9d8712 0x2e746e5c3711b93))) (q (q (w 0x22ac448874d0dc6 0x198433283f50ae2 0x15b40e181e10652 0x2314490891f0b16) (w 0x21cc1e8891b0d16 0xb4c69341c394d6 0x7866398b9d056e 0x784430c36b10c1)) (q (w 0x29243a681e50dc6 0xfd448e85711122 0x212c48986610cca 0x2314490858b0ada) (w 0x21cc1e8891b0d16 0x1da0e1c1c314d6 0x18c431983f90bce 0x2a4c32686070c06))))) (q (q (w 0xe2437a86f71312 0x19444c5838887a3 0x8ec491827a8c67 0x31ce33288ab1317) (w 0x277c4ed8121141d 0x5d40bf881d0fee 0x37360c287d102c2 0x18ca6e7c0df141d)) (q (w 0x27fc32643d187a2 0x27fe33986770c67 0x3746140828d0b9d 0x1da516c46f1459) (w 0x193428085050c62 0x778ca2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,155187536811564007439242885925398718726178),(15,1425454),(16,37363962392609138249429387483314762674297477914666),(29,7822338328240803946633),(33,1117024664621359281),(39,114363102224523),(47,2535600817311215543840439949131810),(48,544755279439118145865691332752),(59,511805451490959625125371258183387267481656),(61,73450729886136926427529384),(77,465561775529117575319551556915063255744546),(93,544757697290793403921059741836),(135,7933045809333962793113),(162,25942769225122153660684405521167855167062856171549),(170,111611974123661),(204,132505044304017),(207,1094477526137757862),(210,1589819052812550214),(213,2271899778577775247328590166507564),(219,11289920815357093109778),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(225,74961296527031995814666326),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(240,3412351615863055390417941695800691973926813734),(243,13208413754460270772294),(244,10847144907794660253702),(255,819750800968704134),(256,1035923583082487942),(257,1035927981128999046),(258,1035927981531652230),(262,819742553893027894),(277,10994736881380184383498),(279,96768768712843),(281,8965986917367544127627),(283,1094503917570736158),(288,837765199746654346),(289,1053937981860438154),(290,1053944579131490442),(291,1053944579064422538),(296,12215115830),(300,12685009069),(349,2271889873848535090615370251567138),(358,837769598330101906),(359,1089971177462849682),(360,1089973376620322962),(363,1117015867454570701),(369,133605831139509),(421,15033229408),(422,11806208971939372072977),(435,7084252354570109820987),(451,2535600817310957248905853299654690),(458,8265010643666361106462),(474,14794739153262386675778),(476,131957167513787),(486,34156139369260888915304480),(488,1393961290351249313963977416783795521472364592),(489,12027736546106405347334),(490,12027736550504451858438),(491,1094493471136932041),(492,106114617548970),(494,69823878766432928203858114),(501,1035945575865450695),(502,963883583378350214),(503,1035941177416278150),(504,1035945575462789254),(506,74961887336312091037778006),(523,6494033124652764766344),(532,1053955576194228362),(535,13245271208861257801798),(538,1013428126947156118),(542,129207784546474),(561,1058463571988832342),(563,8929305124793776521423),(570,8412728724089973891266),(572,129206509478033),(573,1695939),(574,12987052816778589241376),(576,132506252337354),(579,8412728724089973784721),(582,72846193301957052991029393),(586,1080987069898670224),(587,12987016787981905813536),(591,1522279351851835410),(594,118211795427475),(600,15772287183),(604,2941281),(605,13892198471),(607,37782510927659966457446429),(611,134705946730703),(618,73752592536779443454320793),(627,972895731307823254),(634,9150548930945954291766),(654,8412728726838417309849),(660,127007486197895),(683,1044962122311327951),(684,129207180632271),(695,194620672491619),(696,194621209395299),(698,87421443252359),(699,16242229475),(700,16242262243),(701,125903880405126),(704,13724936101522781667380),(710,72846451565363140290592829),(729,13282160193960348811304),(730,13282196222757367775272),(731,13282196226605859799080),(733,1117024664621293736),(736,1117015863091470423),(737,1117024664621465800),(738,1117024664621465768),(739,1080992019110232232),(740,1117020816129196200),(741,1117024664621220008),(743,1058463571988103214),(744,616567589703331354363032068143),(745,309521583996816496009782427728),(746,1117015867252736089),(757,100616656593031),(758,13429788191944845434924),(762,8892375592454766067885),(763,131957301805228),(782,93696068076206599713513494),(793,36574286196933771651383344),(795,8412710711340798976150),(799,136355885498585),(800,136355885252788),(802,1002769214442806694868157005890),(803,106113543618705),(822,1837536825339363386),(840,14351864145614343323654),(841,1035945575932575878),(842,2312442300355490579888528234397714),(843,14942159955973048975366),(844,14315123789751604543522),(845,15089887040847405711394),(846,3449143),(847,3023169),(848,3514655),(849,3547439),(850,8670987639222433071242),(851,3449113),(852,3514649),(853,3547417),(854,3416349),(855,3547421),(856,3383583),(860,9150593972441799458873),(861,1094478076094898315),(862,14499591230488700059682),(863,14647165183078376472610),(864,14794739135668052885538),(865,247614002861602096447494873094),(866,1801508028320399418),(867,4612122915974116933661),(869,569517707961641409315949715604),(870,3350823),(871,3186987),(873,3350827),(874,1445681871819456550),(876,3481903),(878,26599578134329822517215302),(879,3186995),(881,3350835),(882,1058469621786099919),(883,3579082725447983947798),(886,3547447),(887,80273610948675),(893,3547457),(894,3187043),(895,100949475365906288218857546),(896,3187015),(897,14647165200672710262850),(898,3252579),(899,14942313105852063088706),(900,15052993570294320398402),(901,3252551),(902,15772278865),(903,3285347),(904,3318087),(905,1121529911972421813),(907,3318091),(909,100616455315603),(911,11437373169657520209951),(912,1040450275608510671),(914,3187027),(916,1026942224498704541),(917,96718234826095207838384153),(918,116560246309013),(920,824256049930616982),(922,711649014735487006),(924,1121529913046376658),(927,136355885252793),(928,1035926881885814886),(930,1089951383434608754),(931,1080944184179867760),(932,702641815480746012),(935,1026940026280878283),(936,837771247731761298),(937,123702105399360),(942,1040445877025063113),(945,100616052662407),(946,1116972981198831736),(949,7084261359569871495198),(950,1103501219409182857),(951,1058472920455176331),(954,1053922586415644778),(956,129206576603275),(957,15705358563),(961,436896997308620825),(962,12483543070),(963,1544791853705740358),(964,127008023109779),(965,118208171548817),(966,3416445),(967,122408203798455938494070850),(968,29319661219450040407744537),(969,106663836377222),(973,222109000089699),(974,8892357580805304344770),(979,8154397742012795330696),(992,684627416971264024),(1011,837771247530205330),(1030,1090000317541171405),(1031,7896134288640320413774),(1048,74962256293719262833090758),(1049,1026919683100868776),(1051,819735405792378934),(1053,837749804301860922),(1055,864771402066083904),(1057,11806208973589243494429),(1058,36574286124867380446691360),(1060,927821796849270862),(1062,963869287847886934),(1063,1008886590141939808),(1064,128654538801323),(1066,1035943925054292115),(1067,34156139261156903793066016),(1069,133605831188693),(1071,133605831123122),(1072,123617277192009961460531234),(1074,98967590600828),(1076,614091710584585833374241325254),(1077,36574286156395326617550880),(1079,6752183951195412414550),(1080,116009685147786),(1082,11806208974138932191257),(1083,1085485721589465289),(1084,136901412257846),(1085,1085496717980852429),(1086,129208120107143),(1087,12214689846),(1089,12214755382),(1090,1085496716369977514),(1140,134156727894231),(1169,129207784317098),(1177,8929251051358054056050),(1201,133605160050886),(1202,68915671629080378624622727),(1203,864786793550454801),(1204,11806461196059701379097),(1205,12322934001327489499206),(1206,1026942225639678146),(1207,13893189713),(1208,13893189833),(1209,1080993118353596618),(1210,3383655),(1211,257522661627068779292225044518),(1212,1445703312832987167),(1213,176473763995670),(1214,1364647868610920486),(1215,31133455732197362028109866),(1216,4464580488031405129753),(1217,9150666047626010296409),(1218,113813212446865),(1219,29319698112935438443741216),(1220,3449209),(1221,129207784399023),(1222,1697919189174255696),(1223,9150593986187708997784),(1224,1094503917638443206),(1225,8412692696941886718105),(1226,3383599),(1227,864793943463739456),(1228,299615645461932312132019552281),(1229,36574286124865180886564896),(1230,12986944725439260139551),(1231,13872496542763753201752),(1232,2892063),(1233,1022417731398590602),(1234,15532703509397612847192),(1235,1040432681274515591),(1236,36573843430029008950460454),(1237,36574286196931022469922886),(1238,16309330098),(1239,2535581007851665260734022372622370),(1240,3481959),(1241,133055269281878),(1242,129207381934287),(1243,1062978718233125003),(1244,74962256293719262832951494),(1245,118211393175687),(1246,133605428486346),(1247,70729281732942006387622062),(1248,8412692695292820635842),(1249,581900129045338900901715820592),(1250,8412670175645416308881),(1251,1094475876802961555),(1252,73450766883216111613165715),(1253,3547423),(1254,129205167055014),(1255,1058448729051619463),(1256,11142297321521979711530),(1257,1094477526137757846),(1258,13893156945),(1259,1094478076094898346),(1260,11806425149669892284448),(1261,10738720915),(1262,8670739917045080899614),(1263,87971601784967),(1264,1040450275608043655),(1265,13893157003),(1266,1040440377856114857),(1267,1008911880251637793),(1268,1044962120431952007),(1269,8965991420966902775942),(1270,123708951281809),(1271,123705729663121),(1272,11437526296992653131814),(1273,1094498968695120022),(1274,11806479192865622130736),(1275,118208238706823),(1276,299615645461891771489036132384),(1277,1661885444017373222),(1278,34156139369264188121284678),(1279,37783396483986936012668976),(1280,36574175493949131160223792),(1281,132503701938349),(1282,8539496118570289373311757392994342),(1283,914316493377355804),(1284,1044962122311065775),(1285,851266649557827642),(1286,118208238706841),(1287,963850593868234838),(1288,3514721),(1289,2892097),(1290,1445708812874547232),(1291,3481935),(1292,3514703),(1293,7895994662209069015126),(1294,10537189434),(1295,29319845686888028321480733),(1296,80273610948732),(1297,869295345343209638),(1298,8412728729037776216258),(1299,1040449725382910154),(1300,107214867251356),(1301,64080595611984007657504902),(1302,13577366650333038387277),(1303,1802435),(1304,3383607),(1305,36574286084320138514333728),(1306,2629943),(1307,19647073926779507122053142),(1308,2810167),(1309,1292563883072208918),(1310,3449175),(1311,2810143),(1312,3247018808625517027350),(1313,3383639),(1314,2547999),(1315,963870386419851398),(1316,9150548936445525671993),(1317,1040432131183337622),(1318,9150593984536427307062),(1319,2892119),(1320,869293696008290350),(1321,14315123807345938333762),(1322,103366643826827),(1323,9150404751430072582169),(1324,7932924192900087103622),(1325,1058448728581857446),(1326,14430003350),(1327,1062978718233223343),(1328,69521204589670402503540930),(1329,118209782218911),(1330,1094504467595583658),(1331,127005875372207),(1332,3383631),(1333,963866534639067222),(1334,1094503917571162290),(1335,8744783628215627874498),(1336,1094475876803010707),(1337,106664104706182),(1338,120960373612683),(1339,127005875364010),(1340,100617327722526),(1341,85766269542459),(1342,7711175920355106873366),(1343,114363102470279),(1344,15503745190),(1345,13208413754460270542886),(1346,783706608773414958),(1347,14832533653),(1348,3247018815222586794009),(1349,16309330130),(1350,102816149790859),(1351,968375087236792473),(1352,842274297670213779),(1353,3481969),(1354,1589832797848731696),(1355,129206173802669),(1356,131957301846188),(1357,127007553347719),(1358,127005338165297),(1359,6494024117452704669832),(1360,118211460325511),(1361,1116998273120780461),(1362,7933032294136094572679),(1363,103366643761203),(1364,103366642786347),(1365,1544801199621603384),(1366,1040449725516931207),(1367,102816149790893),(1368,2028404384168011861222355525255174),(1369,13872496542762679066649),(1370,1400686012351053880),(1371,55616823422433217888854151),(1372,977373487780929670),(1373,9150639008432972570679),(1374,114363102060679),(1375,123155973718112),(1376,1116976274834137143),(1377,34155991763778151360233489),(1378,13893214406),(1379,1094493471136465043),(1380,13872496542762075086873),(1381,129207046365319),(1382,13208332681418425950255),(1383,1360181098931675174),(1384,1089995918286594247),(1385,129207784259723),(1386,15772434571),(1387,15772278982),(1388,1099011912090706067),(1389,109413219557511),(1390,129205167063215),(1391,279794095952431733781381193750),(1392,19647258430258388293386262),(1393,1008885487811026975),(1394,1008893187614048303),(1395,11745444009),(1396,133605428469962),(1397,7121204408759574691976),(1398,7674633757516427788424),(1399,8966176083945324929159),(1400,100616052662425),(1401,1693488158186602552),(1402,1693481561116835896),(1403,9150449786876590481433),(1404,1094503917571096746),(1405,3449191),(1406,127008023109834),(1407,8412728729038313152706),(1408,129207717478605),(1409,11812593803),(1410,118211594215559),(1411,8412710712439907877058),(1412,106114617491601),(1413,8855301946026721869968),(1414,1013428127954157718),(1415,927847080649941009),(1416,74961998039302230899302598),(1417,8412728726839155589314),(1418,968389382498336903),(1419,118761685868694),(1420,1116998273120706712),(1421,1026944424931295426),(1422,72542633514826559015665808),(1423,13960339595),(1424,31435871654542306642878486),(1425,1693488158186733624),(1426,1035929630799093894),(1427,1040450275608092807),(1428,8966198612941531087050),(1429,1094477526070509718),(1430,4192710258614144095408718211193115768867061794),(1431,3023201),(1432,133605160050838),(1433,8412683683694915035271),(1434,1080993118353481932),(1435,129206576603334),(1436,1099011913835569323),(1437,102266796220470),(1438,12986944727638752886809),(1439,118211594494102),(1440,1400655221998616608),(1441,19647110851799450076315670),(1442,3247018815222586794006),(1443,101167352135719),(1444,8153897778124136112150),(1445,11806479192864883736605),(1446,1288077324331507737),(1447,1094498968359362743),(1448,127007620407462),(1449,1053963273178300620),(1450,11806479192865420607517),(1451,7674741838960152158348),(1452,1544788004408262688),(1453,29319698144468883111936022),(1454,134702725243050),(1455,3579064711049474465814),(1456,1026942225639629000),(1457,1040449725517127830),(1458,87421443293329),(1459,1099011914909311159),(1460,927841582420713503),(1461,4464548965583463874585),(1462,109413756493959),(1463,29319698112943136233275424),(1464,1292563883072307222),(1465,13577312604388730871887),(1466,118211594469399),(1467,819750794995089439),(1468,11806479223652350337056),(1469,12986944725439193096224),(1470,1121529911972389045),(1471,117269494144196338226946082),(1472,8412728729037172129949),(1473,101167351980179),(1474,55616491349509745386070151),(1475,73450914556265487358607560),(1476,819754099772031030),(1477,133605831155925),(1478,927841588460568607),(1479,123709487833241),(1480,29319845722928921377816598),(1481,13577312604388260962352),(1482,3514711),(1483,73450914385104509913620614),(1484,14764630091),(1485,132502896590993),(1486,50845283194418189563467149586377080870),(1487,1090000317876617386),(1488,8486331036855090659496),(1489,1094503917571219669),(1490,118761685926023),(1491,1035927981598785670),(1492,36573843362462369485094944),(1493,15906521293),(1494,130306021105866),(1495,8671005642625087791238),(1496,1288077325875019807),(1497,950360688727310483),(1498,129206576603341),(1499,1044962122311065769),(1500,1121523315976364201),(1501,70126220951341723301773506),(1502,1040455772629418119),(1503,71032804631083553853604034),(1504,106113543643286),(1505,7674566194725924208775),(1506,1080992019110232231),(1507,614085967264501865862003212471),(1508,12214255646),(1509,129207381934285),(1510,1117026313418997970),(1511,34155991687204313848217632),(1512,55497419007051623021921723318199173186),(1513,819708462119526417),(1514,8966203116541158547657),(1515,824258249557745814),(1516,74962366992199753001500882),(1517,1094504467595583690),(1518,1040450275608436886),(1519,6775144348107096136484854834585618),(1520,103375628089503363965288518),(1521,109413152407687),(1522,14765605011),(1523,132502896558225),(1524,13577366650333038239821),(1525,1585388571379564576),(1526,132506923581645),(1527,100957481266335730660638790),(1528,7674768884197953249416),(1529,1094478076094881962),(1530,1040455772226904199),(1531,127008761258150),(1532,7121294492848293650486),(1533,136355885252797),(1534,454634856505789179925252620882860688588866),(1535,118211593429015),(1536,1040450275608019079),(1537,972895730502123655),(1538,299615645461932312131952443417),(1539,8117414157133615882380),(1540,4929207435329698817189611755372738),(1541,8560329705972183711912),(1542,1040456872678252694),(1543,73450582312183234219262006),(1544,9187505488733838868674),(1545,102266259734699),(1546,8670987640872774353070),(1547,1121529913046163637),(1548,869296444452053046),(1549,9187505488733100589209),(1550,11806479192865622130720),(1551,11806479192865622065184),(1552,8929070911221921120426),(1553,3579060207452397232153),(1554,69823878752919380542677186),(1555,73753440987893553203069062),(1556,11745443879),(1557,8966176069101918019757),(1558,133605830836371),(1559,1288059732078338073),(1560,5829873742162616893457),(1561,136355885252777),(1562,827043686792193826090004348998),(1563,129758144340138),(1564,7969961822627082592394),(1565,571996609764109550677930729494),(1566,8265082710607321956496),(1567,873796744135131270),(1568,8966135548799832473746),(1569,1121496924475826326),(1570,1026938926433222791),(1571,8486470663288824971398),(1572,8486470661086043594886),(1573,133605831139506),(1574,8966135551548611543186),(1575,11745443889),(1576,11806704430571753766944),(1577,1040432681274695830),(1578,873794544776331398),(1579,16443449524),(1580,8523413684433464967302),(1581,11806208973588706598929),(1582,968391031765778567),(1583,67707557569739948162424879),(1584,7932816107608877383704),(1585,1040455773166624934),(1586,69823804979453883109982342),(1587,129207784562858),(1588,68311946525965274389201002),(1589,1085496716705743018),(1590,118761685434515),(1591,279794095952418218034696757270),(1592,125908511481958),(1593,8670987645818764238934),(1594,616567892894588971334980010152),(1595,118210788769881),(1596,824246153117778006),(1597,1040455769877831815),(1598,72544220164519722768351406),(1599,7158165463547197513866),(1600,8486511180284925698087),(1601,131957301543053),(1602,1121528813870399654),(1603,123708951314577),(1604,842273747109200022),(1605,842273747377635478),(1606,1080977169931173935),(1607,1094503367748239538),(1608,113260302041135),(1609,127004197232670),(1610,13577312602188029493265),(1611,1008919576832639023),(1612,12617969311018801094687),(1613,716156463526002742),(1614,12987070831177165439005),(1615,1085496717980573866),(1616,113261375897744),(1617,7305658338148569120903),(1618,7600923311624432263215),(1619,106115154305177),(1620,927847086958313519),(1621,8929021365024385925136),(1622,133606300901577),(1623,1026926829993599151),(1624,564559297937638673671957897362),(1625,837768498281513018),(1626,8412526042313250930856),(1627,103916399624367),(1628,56523923687580202316316702),(1629,11437499272096421175318),(1630,810742502202261534),(1631,864790096045736000),(1632,1117026313418776754),(1633,132504036835392),(1634,129204428857517),(1635,1116998273120755879),(1636,69823804974949733793865862),(1637,1094503917571063974),(1638,8486466149785069477952),(1639,1094503917638443174),(1640,102816753819818),(1641,101716571013289),(1642,65289410570967669760229511),(1643,837765749569536138),(1644,1080977166776803345),(1645,1008909131539595360),(1646,123705729687702),(1647,100617126535303),(1648,9150287705671201398812),(1649,833266548525547670),(1650,927843787483856943),(1651,73450730012249808406995078),(1652,968374537145409671),(1653,53199082463666751790989448),(1654,96768768680071),(1655,127005338452103),(1656,1058470170803527855),(1657,1058448728514551943),(1658,29319845718421472788291606),(1659,65289927304997658451706002),(1660,127005405601927),(1661,96768768532615),(1662,136905104130220),(1663,8375664084311025746090),(1664,129758144512139),(1665,1121521114201645228),(1666,571997215260334315930247307402),(1667,13577348635934797389872),(1668,111225640025577860217970735),(1669,65289410570967669760229521),(1670,1094503917571219657),(1671,1121523315976249510),(1672,102265185607710),(1673,129204428857483),(1674,1058472916629209118),(1675,15637799081),(1676,7932942225441410826326),(1677,255044967790932805512935505942),(1678,1103511113872875695),(1679,8855364996965891448886),(1680,7121262966551994310710),(1681,616555801939071663091001532552),(1682,1008892086759727135),(1683,1117026313418735794),(1684,102265185861767),(1685,129207717453969),(1686,927820696397815889),(1687,7600761199081552486428),(1688,68613661539609205741576364),(1689,13208337187767973437478),(1690,31133086873891927057096778),(1691,1035941172315086919),(1692,7084252339176946802713),(1693,9150666051479267508390),(1694,106113476067358),(1695,1117019159747502185),(1696,8707921672960638042284),(1697,58639691477383589835980938),(1698,8265069165717538734161),(1699,810742502202212376),(1700,15772278985),(1701,1080993118353195178),(1702,9150639029324163661929),(1703,68915929865478614002499718),(1704,1116991675178483832),(1705,1058472370632253579),(1706,1089988765688963158),(1707,255044967790932804960025493521),(1708,131954348261472),(1709,1067447680156934282),(1710,9150679559526753444023),(1711,614091710362990689268201234599),(1712,614091710363008705866069606569),(1713,68917073748281861346967709),(1714,124806650757288),(1715,8412557571359201657000),(1716,564559297457987292910505246854),(1717,13872496542763753201720),(1718,8855301948225745174700),(1719,133605160050823),(1720,8855504637698780790923),(1721,1094477526137757831),(1722,68915671629080378624761991),(1723,8412710711340798935190),(1724,1080993118353236138),(1725,74962256302728111354945702),(1726,100617126535337),(1727,968375087236792467),(1728,1040432681274720431),(1729,69823878640316744065187990),(1730,133051511185438),(1731,7600770183740147687454),(1732,1053941280395296874),(1733,68915929865476964667949194),(1734,9150679534237381918888),(1735,73449364818067722708861100),(1736,927840490828922958),(1737,8486430115490425069607),(1738,15704998003),(1739,963870386016215063),(1740,1008905284121591904),(1741,684626314707345437),(1742,7896044219949998620695),(1743,564555065922452710034360025104),(1744,133605092892873),(1745,11806208974138395328529),(1746,11437373169657520111647),(1747,65289927305004256930644102),(1748,594274090083935937877033230476),(1749,15705309280),(1750,8486213926217247629345),(1751,129205167055017),(1752,1094498966815842487),(1753,56826413437437686773571754),(1754,73450914380600910689001650),(1755,11806425149670160719904),(1756,16644989123),(1757,9150679554580494622898),(1758,1099011913835569335),(1759,911191878887144663699973390383),(1760,72544220164523564011798609),(1761,117660227444822),(1762,1058463573800042574),(1763,5050849884656005345968981088264234),(1764,117660294234140),(1765,7896048705403255005245),(1766,963823652343128097),(1767,64684283546847404457279574),(1768,8670933547091925409841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8aa6e9cc731241 0x352c12480418082 0x21cc1fa80210452 0x1bf438886d31ba6) (w 0x24742b8874b0e9a 0x15b449086610cca 0x70c2fc89190b16 0x18bc5b38d548043)) (q (w 0x267c65385d48387 0x2482388c68d123e 0x860108dd58cc6 0x5fc40e81230fed) (w 0x37661c78dd782ea 0x22aa6edc2cb1859 0x24826ecc9f51bb2 0x1041384ddd8cca))) (q (q (w 0x18142c785e90083 0x1d343698dc10c0e 0x21cc4d986190ae2 0x2a4c6ee88ab1316) (w 0x15b437886f7132a 0x246c49086851222 0x163e48c80210d06 0x307e4908dcd183d)) (q (w 0x21c26efc9b31241 0x37860cf89d3027a 0x9246a54de3969e 0xc5418c82290d36) (w 0x1d346f188911b8e 0x377c30c85d10ae2 0x3764189884b1226 0x22ac4c588731242)))) (q (q (q (w 0x1a1c462858f183e 0x8434186851222 0x21ca2c7c56d1232 0x246c2c7828d18e6) (w 0x24643418687118a 0x375401089210ada 0x14fc29d87088043 0x17461148d4a8b1f)) (q (w 0x29243264c1f8492 0x167c69d85a51a0a 0x8a411a827103ba 0x15b448a85db1a02) (w 0x1a1448f8021122e 0x262437889950d12 0x16941e84c738dea 0x7741c3859f06de))) (q (q (w 0x292415b82f703be 0x35540e186291122 0x212c48988db0c5e 0x247c1c28021122e) (w 0x370c4c588730d0a 0x1a2448d856d1232 0x283c1148ad287a3 0x26440ee802d04e2)) (q (w 0x24742d28ddb0b3e 0x31cc2f086610c06 0x26545188a9307a2 0x8448b86f10dee) (w 0x370c4c58873070a 0x1a2448d856d1232 0x360c11f8dce98e7 0x1a6c54882491a96))))) (q (q (q (q (w 0x292419583250fa2 0x245448983130652 0xe1448b856d1096 0x842b7874d1232) (w 0x3416342891f0d12 0x262434e83d10c99 0x34ec0ee80410dae 0xdbc34d82070b62)) (q (w 0x31cc682838906d6 0x370c1a8898b10e6 0x245c2b6884b1226 0x15bc3a686d31232) (w 0x247c344891b0042 0x8fc5ae43d18d0a 0x274c0cf8d2710e2 0x35745b382c7169e))) (q (q (w 0x2dee2828b7a98e7 0x3402322c53f0c89 0x81c2da4d058bc2 0x18142d284711816) (w 0x18bc3378b670c06 0x774687884c9aab 0x17a42ed8041046a 0x246448b856d0bc2)) (q (w 0x842b7874d0da6 0x371e341891b06a2 0x1a0430284710c89 0x305c48d8d551b8e) (w 0x244c46d86430d06 0x1d643a589170ada 0x2654010856f0dfa 0x2a4c379878d0de2)))) (q (q (q (w 0x198448e88730dee 0xf240ee8bf688e3 0x224452484a7173a 0x18bc31a81c30c4e) (w 0x245c2b688dd122a 0x24741a883850042 0x77c2d941c3923e 0x193c32681e10a0a)) (q (w 0x70c63988911492 0x247c34785f917da 0x21cc330891d08e2 0x24641c2856d1436) (w 0x1bf43ac874d0dc6 0xf4448880210ade 0x1bd44c48dc306a2 0x283a0e1cdc31b96))) (q (q (w 0x22443e88a91134e 0x1a6c0958319064e 0xdac1b8836f0fee 0x244c6ec8313071a) (w 0x370c0e18dd71096 0x1d3448b83d11222 0x21ca0e1c0210ade 0x78648d898b051a)) (q (w 0x16ca1e8c5cf1231 0xc94519864d0a0a 0xa1c1418b7f070e 0x1d64425891307a2) (w 0xa04010856f0dfa 0x247c2fc86f51312 0x1a244888dd70d06 0x15b448c81c303c2)))))) (q (q (q (q (q (w 0x21ca1e8c6651156 0xf442c6836b16fe 0x244c33288ab03c2 0x1bf448c856d1096) (w 0x70c14080210ade 0xe2c0fc8a4887a3 0x21cc11d858d04ee 0x247c6eb8b7916fe)) (q (w 0x78434486831222 0x244c1e886651156 0xe1448b856d1096 0x842b786fd1232) (w 0x2ef20e1c1c30502 0x7e46bd41e183f6 0x70a1e8ca671412 0x7744e641c38cc6))) (q (q (w 0x70e0e1892088e3 0x163603b846f0c11 0x16ce2cf8d171a75 0x16362c685e700ed) (w 0x173e18f83170d35 0x169461f8d050c05 0x167c18783090056 0xd646a546098b46)) (q (w 0x34ec0e881cf1a4e 0x1a1c01089170eb3 0x70c462868b0ada 0x282604c81b68fa3) (w 0x10417b82fb038a 0x31cc44887d103ba 0x26545188661123a 0x1b8c36989210d0e)))) (q (q (q (w 0x21cc010856f0e9a 0x377445589191316 0x7160e188c50ada 0x2484371cc731365) (w 0xadc693891c9437 0x1b5c34e82f70cc2 0x73c6a5822904e2 0x286c4488c0b03a2)) (q (w 0x16342d2859f03ba 0x21cc0e287670eee 0x244c46d89191316 0x244401089170ada) (w 0x1a2c48d89210d1a 0x70c4628687123e 0x9c20e2cddd1156 0x22440ee85cf183e))) (q (q (w 0x198448e8c730fa2 0x24844258913132a 0x1d340e28687123e 0x262c43980210ade) (w 0x37744558dd51232 0x70c462868b0ada 0x180c2f485ce8b1b 0x167c30485a51122)) (q (w 0x15b446e884b1226 0x246c4908021122e 0xc4c343891f0d16 0x9c460f80408c13) (w 0x283c016859c8083 0x352c301823f0b4a 0x22442e782490bd2 0x198448e8c731bb6))))) (q (q (q (q (w 0x1d342c687670c12 0x375448c856f038a 0x212c4898ddd1156 0x248401089170ada) (w 0x1a1c48f868b1236 0x23f20e2c1c3118a 0x2a4c1f38a2d186a 0x19346a5877d172e)) (q (w 0x34ec1e585a5039e 0xbdc0ee85a30b3e 0xe1c1698d27056e 0x224414482850d36) (w 0x1d3463988730e2e 0x15bc48e898b0e96 0x198c33088ab1232 0x237442589131bba))) (q (q (w 0x244401089170ada 0x1a2c48d89210d1a 0x70c4628687123e 0xe1e5348a31038a) (w 0x21cc44882850b9d 0x24744c58c730e9a 0x198445589190ade 0x244c6ee83870cc6)) (q (w 0x2484010856d1096 0x1a1c48f868b1236 0xe1e0e281c3118a 0x283a03bca2d00ed) (w 0x22ac5948ddb084e 0x10ac3308665123a 0x156c01685010e0e 0x17fc2cf859d0c8a)))) (q (q (q (w 0x1d2c03b85a50b5e 0x244c46d89190ade 0x244401089170ada 0x1a2c48d89210d1a) (w 0x70c4628687123e 0x1ddc3b38737038a 0x1de4908663070e 0x224433286e31155)) (q (w 0x29ac43982850b9e 0x244c48c856f0e9a 0x2484010856d1096 0x1a1c48f868b1236) (w 0x71403b81c3118a 0x22aa010c9210cc6 0x198c48c40779bba 0x7164908dd30387))) (q (q (w 0x24745a78db11bc1 0xe1e33288ab0cc2 0x19d42ec84971b89 0x3704302456f8bc2) (w 0x1be45498a110ade 0x22ac6eb838d0dee 0x15be48885f90cca 0x73c0ee8acf1a95)) (q (w 0x15ba2c6cc0b0b3e 0x4bc455456f8d0a 0x16be1b887f706ca 0x17a2b7c9190ade) (w 0x1934328860707f2 0x77c48b858d0b4a 0x176c114827103ca 0x17e442588db0bc2))))))) (q (q (q (q (q (q (w 0x1bd44c4889110e6 0x16322f4c6f71526 0x36fc30189170b4a 0x17e437b8a930bd2) (w 0x163448b45e990e6 0xe244ff85a50b4e 0x21cc2fc89950bd2 0x193433d86028bd3)) (q (w 0x27c43308a088c13 0x1b5c0ee869d05f6 0x1a642c6859f0dbe 0x16942d385b1122e) (w 0x27d41b5836f0c12 0x1bc43b387770712 0x247c524868f0bd2 0x24641c388910ade))) (q (q (w 0x23142fc884b1226 0xe1e33181c510e6 0x302c10a8219011d 0x16c605f8b2a8adf) (w 0x35ca1c3c3871241 0x4f40e0825f1a06 0x8ec4eb813b04f6 0x1984332891d1156)) (q (w 0x19ee0fc89cc8bd3 0x245c2d384710b29 0x247c4ba80210cf6 0x377445589210bd2) (w 0x37222f4c8731232 0x19d42af46df8a86 0x284437b8a930c0a 0x12c447e46e38df2)))) (q (q (q (w 0xe3238bc45f08d2 0x373438b86e31b96 0x19bc30147d19222 0x1bdc4c48a930c9a) (w 0x169c4ff83890dea 0x198448e8573122e 0x1f44342891f1492 0x23144908ddd1156)) (q (w 0x24641c385e9070e 0x373438b86e28bd3 0x1934189819e8fa3 0x36fc2ca866f03ba) (w 0x2444342891f0b4e 0x1bdc4c48a930fa2 0x199445580210dea 0x198448e8573122e))) (q (q (w 0x262e09e81c08fa3 0x1f441c483131ae6 0x2474455813b1b96 0x24844ba86610cca) (w 0x1d409c881c8fa3 0xf2c56b89ff91fa 0x15cc48b81e50b32 0x1984332891d1156)) (q (w 0x8449087d11122 0x17a44ba8387118a 0x1b7c2af45e99232 0x282605281c08fa3) (w 0xc4c52a89d31ae6 0xb1c1c6838f06ba 0x248433185e89437 0xe1c2b989b28bd3))))) (q (q (q (q (w 0x157a535c9191242 0xe3438b86050cfe 0x19fe34289111bae 0x23141c78a1b1491) (w 0x2b3e09d898a9437 0xe241898a491ae6 0x247c2d386030cee 0x29ac48b85770cfe)) (q (w 0x23144908ddd1156 0x1d9c39b86f1070e 0xe1e6ea89190bd2 0xe1a231c28108c5) (w 0x375448c88c51ba2 0x17a63308920870f 0x19fe0e285731bbd 0x70a535c42117c9))) (q (q (w 0x213233fc9210cfe 0xa7414b835b0582 0x16540ee82770726 0x1c5c303876712ea) (w 0x169c33288ab0476 0x19fc48b877b0aee 0x1a344888021038a 0xe1c343891f1242)) (q (w 0x71649081c308c6 0x23a13bc501135d 0x26e40ca8b110822 0x1d41e5881d0b3a) (w 0x1a1c2fc891512d6 0x1762231c68d1222 0x19fe2108b35175a 0x15cc34385f90eb1)))) (q (q (q (w 0x1eaa4d7c3870eb3 0x1d4034881d0c8e 0x21cc6808a0f0052 0xf52323c387038a) (w 0x1b441f989c30e16 0x86c2e5822900e6 0x1a8c2c682710082 0x191c2f086050ee2)) (q (w 0x21cc2fc89af03ba 0x31cc2c585cd038a 0x11a42b986871156 0xe1c346891111fa) (w 0x24743ac88aa8083 0xe1c49086650cc2 0xfcc13b864a80e7 0x21344dc898905a6))) (q (q (w 0x118c0fa802d0e3a 0x340420a8235141e 0x17ec33785d90bb6 0x212c48a88db0bc2) (w 0x1a1c48f868d1222 0x15cc6ed867f11fa 0x19944558661123a 0x1eac14485f91242)) (q (w 0x17dc6804277851e 0xb41de81cf141e 0x15cc2ce8b871816 0x29a420a84628513) (w 0x2dcc1de87671652 0xa242d2821b0b96 0xa3c3d5807304ee 0x31cc33f88fd0082)))))) (q (q (q (q (q (w 0x247445585731bb6 0x1a1c2fc86610cca 0xe1c490868d1222 0x1b0a039c1c510e6) (w 0x1c2213bc5010a0a 0x193428085050b9e 0xa1433a866f0ba6 0x1ddc51686070c02)) (q (w 0x7942ca89750ece 0x236c1fa88911b82 0x17e4010884b1226 0x21cc490868d1222) (w 0x247c48b85a7038a 0x164a144c3870d0e 0x643b3827712ea 0x1c5c50786070ba6))) (q (q (w 0x244c227813b027a 0x22ac48b85a70042 0x9de33a85e70cca 0x794189819f1121) (w 0x26242ca864d03ba 0x181c3b3876912ea 0x19bc13b88fd08d2 0x15dc48b85a70042)) (q (w 0x67a13bc6651156 0x79444882c71b6a 0x9dc30142d383ba 0x207213bc9170b4e) (w 0x1fdc44881690e22 0xe7438483770b9e 0x58428085050626 0x19bc2af85d30c9a)))) (q (q (q (w 0x244c46d85fd0cea 0x169c34689111096 0x19944558687123e 0x1c5c30043d59242) (w 0x28b413b828507aa 0x25d450887670eee 0x22ac16985950eaa 0x169c14485770cca)) (q (w 0x24440108073122e 0x1a1c48f89210d1a 0x1ce0e28873070e 0x15cc6ed867f0081) (w 0x246403982810bf2 0x22ac330891d1baa 0x9da020c9210cca 0xa242d382d313f6))) (q (q (w 0x24744558041122e 0x1cc14086610cca 0x24440108dd51232 0x1a1c48f89210d1a) (w 0x1060e28873070e 0x31aa039c5cb1775 0x14d431541c58842 0x21342ee82c11a3a)) (q (w 0x8ec150860f0536 0x8ec020891b04f6 0x24844d98ddd1156 0xa164b7855e84ef) (w 0x248436f82898842 0x1a0c50d86f91422 0x1a2448888c51bae 0xb4e020891b0d16))))) (q (q (q (q (w 0x7942cc84510fa1 0x21cc49080211122 0x1a2c4628dd704ee 0x10448d86891222) (w 0x22ac16989fe8043 0xb4e13b88731bba 0x9c447e82290389 0x21cc48b81e50042)) (q (w 0x25d44ca889104ee 0x376437c8a110de2 0x37744558c731492 0x1a2c462868305a6) (w 0x246c49086891222 0x2e5c42f40218082 0x2fdc2d183c907ce 0x2a6c0e881fe838b))) (q (q (w 0x77417b82b71a4e 0x349a0e2cc73038a 0x302c0e881f513d6 0x7142ed860b0b3e) (w 0x1b7c2af845f0ef2 0x9dc46e891510f6 0x1bc451888911bae 0x29246ec86f91422)) (q (w 0xb4c6ee88ab18e6 0x244434588c50d06 0x10448d89210d12 0x377445589ff0042) (w 0x24844d9827710e6 0x2b72010c9210386 0x9dc0e141c58502 0x121425841c39242)))) (q (q (q (w 0x70c439828b0f56 0x246c34588c50042 0x4ec50741f58082 0x1a6c31a868084ef) (w 0x118428087090356 0x1bcc3c6855f0aba 0x1b7c37c8a1116f6 0xa1c14181f511fa)) (q (w 0x375c01081c310e6 0x1a2c4628683123e 0x244c42586891222 0x10448d892111b6) (w 0x2922010c0771232 0x841c583131ae6 0x1dc6eb868304ee 0x1a2c46286891222))) (q (q (w 0x1dc09e80411236 0x1de21188708043 0x16bc49086630041 0x246c490868b118a) (w 0x8649089b30082 0x343a020c4210901 0x70e2b981ab83de 0x17720fac04b027d)) (q (w 0x30da13bc5ef0836 0xa5464a42d38bde 0xf560ee89f0870f 0x2662067c0cf0d21) (w 0x1d447e43f588d2 0x16641fb85b688a3 0x33406744638b2a 0x33e2b88462819b)))))))) (q (q (q (q (q (q (q (w 0x1602231c023010d 0x69c04745018ee6 0x16360d3839c8a0b 0x2bc22d7cd971039) (w 0x12c2ef45b782c2 0x95c13185dc8bcf 0x1236244848c8bf7 0x16022fec223176d)) (q (w 0x12f63268651097a 0x160616f82e50611 0x1faa305c2c91859 0x19f43274647863a) (w 0x1bc4340c7770716 0x1b4603288148d87 0x157c27c846b1219 0xa6455746df8aba))) (q (q (w 0x1c2e03a890e8de7 0x137a388c6611009 0x7a38bc3a1074a 0x774137875984fa) (w 0x2dc45d8426f8502 0x17cc2ee477181a2 0x1eae14c827a8f1b 0x1f46331866112a1)) (q (w 0x241a425c3710fe9 0xf3c566487380ea 0x22462d187fe90f7 0x1ee2488c0750fc5) (w 0x1b7e36f855d09f2 0x244e4038d2f08f9 0x150c4b08d2d08f9 0x1ed236fc6df1226)))) (q (q (q (w 0x1ea666c87a908d2 0x242a489c0671215 0x1d4486491580ea 0x247e5b48810922f) (w 0x25465608a570f89 0x26be5608af70f91 0x135c6cb80cb0f7d 0x270e33089149367)) (q (w 0x1f3a4fdcb0f0f45 0x1d441749ff80ea 0x28b614f8d7c9437 0x29260ed800f1b15) (w 0x20ca52bc0650f6d 0x24fa155c2ab055e 0x24fc49942af9516 0x1ee418e879e9267))) (q (q (w 0x2c3e03a882895ef 0xc22588c28d1725 0x1d44244b798376 0x125a5bfc73516f7) (w 0x125a5c9cb11165e 0x256a54ac469152a 0x27625cbc80306e2 0x1c225cec4971426)) (q (w 0x204a5d6c5410a7a 0x2ef64548bb780ea 0x167260bc0751151 0x369260fc3af0752) (w 0x1640444c35946a 0x5d461a838e986f 0x19e43388a3298d7 0x340e22f86e6992b))))) (q (q (q (q (w 0x34161c589d9172d 0x343e09e813b1091 0x367a68ec0d11141 0x20126aac0090026) (w 0x199445b4d7b8a86 0xe40444d7d92b6 0x367e05b81129b17 0x21a5bcc1bf16f1)) (q (w 0xafc5474dbf80a2 0x28445f54dc1865e 0x5fc0c3879697d7 0x35606a87349b87) (w 0x26a554caa913e1 0x193a6e2ca691486 0x7946994dc78ce2 0x256c331894e9a67))) (q (q (w 0xc7427c86509b93 0x132c26981149b97 0x373e1e785989b9b 0x374648780690f75) (w 0x2432323c647100d 0x35426e9c88f063a 0x4726eacb89063a 0x1a43cb4dd78172)) (q (w 0x2400987489bb3 0x12d426c4ddb801e 0x181c3b38a431b8a 0x13e423485a7003a) (w 0xeac352401d879e 0x9aa6eec3af0022 0x86408d4ddf8886 0x378e0b487ee9bc3)))) (q (q (q (w 0x29226f2c12b107d 0x5a43f64de784ae 0x32cc3358d889bd3 0x37b603a88249bd7) (w 0x1ec26f7c66712a9 0x1943d947b180d2 0x22a433589069be3 0x22dc6b588ba9be7)) (q (w 0x19ac4a94df59166 0x19ac4094df79176 0x5cc3cb4df9904e 0x2c3c4844dfb82d2) (w 0x37f60148114961f 0x22f26ffc6651169 0x380e3358e018cc6 0x2262702cd25105d))) (q (q (w 0x20ba703c8870cd6 0x1e62704c8270cc6 0x20aa618cdfb1862 0x161c5244dfb8cd2) (w 0x5a40ad4e0b9a96 0x383e2c38d409c1b 0x3846659866510c9 0x384e334866512bd)) (q (w 0x384c45e86611171 0x10e401c84909c2b 0x20ba248c08d010e 0x38663dd8e1780ce) (w 0x72270dc1650ff1 0x46270ec3ab084e 0x6144674e1f81ee 0x5bc3e44e218fb6)))))) (q (q (q (q (q (w 0x6143df4e2382ea 0x1943ca4e2582ea 0x1e541548d469c4f 0x1ef2714c17302de) (w 0x1f8a715c16f02d2 0x38b671587bf02f2 0x2432717c3cf1291 0x22ea718c7cf0a12)) (q (w 0x1ebc6aa4e338a12 0x1ef40c187968f5f 0x9745ed4d559b36 0x14244b04d9b95f2) (w 0x38cc3e34e358fc2 0x286c3328bb69c67 0x38de2a18806976f 0x38e64ad85431005))) (q (q (w 0x260a71bce3712c1 0x15742af8e3108d2 0x60c3df49838aaa 0x5bc3ca4e3182e6) (w 0x34ea718ce310f32 0x19844994e3b85fe 0x38fe03a88c29c7b 0xc2418581fd01e9)) (q (w 0x19944544e419742 0xaa41ce4bb7976e 0x37fa722c1a11c87 0x117c2588dff9c06) (w 0x19943f64bb7976e 0x1d0c4e58b4c9c8f 0x20a2725c5611c93 0x392c6884e4d8d16)))) (q (q (q (w 0x5bc6884bb7976e 0x12c44aa4bb7976e 0x5bc725845f1c06 0x2ede5db882f0e16) (w 0x3446163813b1c81 0x22da5dbc4fb176d 0x31ca720c94f0cd6 0xdd46154e4b8ae6)) (q (w 0x1d41968d911c9f 0x21cc1368e4b00f6 0x3442728c70b0cc6 0x2a6a688c2c71b6a) (w 0x2d7c0e08db588be 0x3594119813b1ca7 0x34444df8d270ef6 0x31c27d816f1ca2))) (q (q (w 0x135c5db8687058e 0x1c2a688c26d01f2 0x37bc4af49c39386 0x4f472947d18fa2) (w 0x1f4423385770276 0x135c0b789c30d16 0x34445db80c709f6 0x1c2c3328c16976f)) (q (w 0x37be05280f49a23 0x2d7c1e5845f166d 0x31c27d816f0f06 0x380c6ff89549ca3) (w 0x39466888e511ca7 0x274c6b9813b01e9 0x2edc19984d701f2 0x21f407a4e559ca2))))) (q (q (q (q (w 0x7cc6c18309014e 0x74c0e784670aee 0x135c07c868b0fa2 0x2edc72a89c30666) (w 0xc1462540f59ca2 0x15cc69d8bd913e6 0x311a5dbc4a91516 0x394618784ef005a)) (q (w 0x14e40ad89a11305 0x109c61f49838a6e 0x394405f80f11306 0x12a46dc8bb71742) (w 0x3d434580210d0e 0x395613680f902de 0x32440d084cb0aa5 0x32444c780890aaa))) (q (q (w 0x1242668b530eda 0x6ec4c18963083e 0x18b431580bf0b36 0x15541858d7f0612) (w 0x1262548aad1b72 0x2ab40df804d1305 0x2f323b6c2c90952 0x13bc2cd8e579716)) (q (w 0x1db405f830f1662 0x1a1c6dc84a90092 0xefc2668a608093 0x1dec4748bcd0edb) (w 0x12a4024cdb90092 0x1a2c72a80210d0e 0x395607c816f01ea 0x32423b6c76d0e7d)))) (q (q (q (w 0x1ca4267815700ae 0x311c69483df0a5a 0x35941808b3109de 0x15543b686270c56) (w 0x133e2548a8b1b72 0x1cfc1e184d116a5 0x9ac2238d768edb 0x12c02680450a6e)) (q (w 0x35941648301037e 0x2edc3b686270c56 0x12a454584cf155a 0x841cc83970722) (w 0x395419683371b72 0x9ae07a80f90d16 0x352a228c0f508a1 0x288c1878c3f0096))) (q (q (w 0x73c0f98aad0ae6 0x260a267c4a90666 0x2fc07880e91c3a 0x1a1c6dc84cf1ca2) (w 0x122267c4a90666 0x114425484cf0d0e 0x3e413583330d16 0x340c58f404982de)) (q (w 0x2e841878c3f017e 0x131c39f426b8402 0x72c31b8b1e88a3 0x114431582c90602) (w 0x36e4135832d1aca 0x1a1c5db853912e6 0x1a2c21089b51376 0x20c2135c4a91516))))))) (q (q (q (q (q (q (w 0x1c8407489e30382 0x133e5568b6307c6 0x35bc53a8c3f1895 0x2f345c589f310b6) (w 0x36e4267876d8ef6 0x2a2c345826b0d0e 0x131c32049838952 0x27ce54c85dc93c7)) (q (w 0x2b640e0804b163e 0x26d44dd897313c6 0x1db45dbc4a90842 0xccc3438db9099e) (w 0x2a2c4c181d1039e 0x12434580210952 0x12607a816f04da 0x133e19688331b1d))) (q (q (w 0x13ba3b6c37f1c89 0x20c427649838b36 0x340e207852c9517 0x288a70ec3c30a59) (w 0x363a511c1d11abe 0x35fc4c54d5f865a 0x35cc010868718e6 0x31ce1638e4f1abe)) (q (w 0x363e07480f10381 0x7f427784ad10dd 0x8cc6c78b2b0b36 0x1a1c693877b1aca) (w 0xb1c63989bf0042 0xccc3438d609c8b 0xb1c63989bf1c8a 0x12607a826d0092)))) (q (q (q (w 0x358641d86651441 0x1eda71ece3d10c9 0x2582722c90b08d6 0x395645d8e4f8cca) (w 0x2a2e1f18c711515 0x22a472cc665121d 0x1c8403b8a269cb7 0x31c42ab88310b76)) (q (w 0x1de69d858b07c6 0x2a2a638c42118f9 0x12470a4a8b8b16 0x397615e89be98fb) (w 0x219272fc5850b39 0x1244e14e618cc2 0x15e43b78d8e9cc7 0x2cda3b7c02100ee))) (q (q (w 0x13b42bc84c3131e 0x841f18a8b16c6 0x15543438e630ede 0x1a2c02480f501f2) (w 0x8d456981ca8edf 0xaf471e498f8772 0x3c44c787d09b1f 0xc3c6228200931f)) (q (w 0xb146c781d7131e 0x319a4c7c5771742 0xcb471e87d1046a 0x15dc7318021131e) (w 0x3d4136868b0ede 0xe723b7cc7d0092 0x289a0d0c3770342 0x15e4212823f13e6))))) (q (q (q (q (w 0x3a40e489c318c6 0x7cc6c18a8101e2 0x263e19981d3039e 0xee46a5823f0391) (w 0x73c07880e90fa2 0x4f443749f38aee 0x27cc1858965058a 0xccc3458021131e)) (q (w 0x3d43b781cf03a6 0x13b2024cc7d0092 0x19844ae40f587c6 0x76c0048d688edf) (w 0x10042964965801e 0x2702296c4e909de 0xf8c57e898f8756 0x27ce71d8cc09383))) (q (q (w 0x29ca633c0490f09 0xe541ad830b014a 0x29ce40c82c71ae6 0x20bc2aa8c671b0a) (w 0x19844174c7d8092 0x29ce539882b1ad3 0x1246c1cc93105d 0x30ac3bd8d5c9b1f)) (q (w 0x363c330882b1c77 0xcdc1998cbd06ea 0x1244178c7d065a 0x19943f0404998ce) (w 0x31f60248c678f8e 0x1de41de8dc100e5 0x36e454c85f7001e 0x1632039c5870ae6)))) (q (q (q (w 0x366c2128c910552 0x6ec680807304ce 0x36e434585731a76 0x31f472989a7138e) (w 0x35c466440738d0e 0x16360e785731a02 0x394a3bcc3810739 0x7cc18780e30b1a)) (q (w 0x271c4d38b7900e6 0x1a1c3458db918fa 0x16364c7845c80e7 0xdfc6b28e0b1a81) (w 0x1cc70a498f86fa 0x33260248e2680e7 0x169c239828f0c0d 0xc3c1f282009a03))) (q (q (w 0x35c60718e5109de 0x2584487801d1299 0x199443188f912b6 0x22a400e88b29b1f) (w 0x20e445288b71176 0x35c401084211b1e 0x95c49185fb0c4a 0x263c1ce82810566)) (q (w 0x186413685cd1742 0x4b40e4401d833a 0x36e400e85eb04af 0x19943d0401d938e) (w 0x1a2c00e498f8f76 0x7603986871992 0x30c41358d53027d 0x9b400e8c91138e)))))) (q (q (q (q (q (w 0x1a4a00ec0731992 0x17ac0e48425176e 0x271c00e81d1039e 0x1cc3458cc91922) (w 0x7670a86871b72 0x20ca135c4210d49 0x2e8415f8d651c1e 0xab46df8b78976f)) (q (w 0x271c5db85eb006e 0x36e4136876d034e 0x73c15687789993 0x1084248477983a2) (w 0xaa41ce8265152e 0x1a2c6648779176e 0x1a1c039855504da 0x385400e8c7d034e))) (q (q (w 0x319a00ec7851ca6 0x76024801d066a 0x20b2039c28f1585 0x1a1c3ef42659a02) (w 0x4f40dd428f8092 0xcd4548819f1ae6 0x25843b7868711ee 0xa3e00e828f0d0e)) (q (w 0x35cc52a81270f81 0x19843ee4491858e 0x741bb84910edf 0x198c3ec44918092) (w 0x190c00e8e4b0ef3 0x1dbc02487e1051e 0x157247bc0490fc2 0x15b42e085950972)))) (q (q (q (w 0x7445118d2718e6 0xb1c0cf807b03ba 0x1ef42a1876f0aaa 0x1a2c3ed85a70922) (w 0x7413688f70fae 0x1243f0828f0c86 0x170671d876e8973 0xccc6a3837511ee)) (q (w 0x190c00e84b9065a 0x12e602487e1051e 0x15c0fe84631655 0x49c7148d470f82) (w 0x392c72e8a230256 0x5cc3ca8161058e 0x1f84321876f1c56 0xccc2e08d4688c7))) (q (q (w 0xddc2318491065a 0x9b43f084b91c56 0xa3c321801d0092 0x349c1198d6488c7) (w 0x36e451189bf0376 0x8ce1638e4b033e 0xee4248c13d16f1 0x1a2c19a89a71522)) (q (w 0x8cc3e8801d08c6 0x269c13686431522 0x741478463066a 0x12e60de85de8467) (w 0x295a2e0c7fd1bb5 0x124247bcdd10cc2 0x190c248cd731b72 0xe724dfc3351522))))) (q (q (q (q (w 0x2de20cec377033a 0xee61dc8d4b047e 0x8d421e8b3511ed 0xcd45d082bd1c7a) (w 0x26fc3e885770d16 0x7414784630466 0x17ac1dc48f784da 0x390a1dcca91039e)) (q (w 0x69c71e8a2386ea 0xee45d088f7057a 0x1a2c4df85770fa2 0xa3c00e826d0466) (w 0x29ca119c463066a 0x7402487bf066a 0x200a00ec2330aaa 0x22aa024c79708e6))) (q (q (w 0x256a119c7c709f6 0x2de2039c7bb00e6 0x62c0af80eb0242 0x1a1c6dc801d14e2) (w 0x37443328ce48317 0x1a2c2b9826d18e2 0x11cc2a185d2851f 0x1fb445b88bb1166)) (q (w 0x1ca1dcc6650f42 0x1ce1dc895b1a7e 0xa3c0c58d550d0e 0x3bc598418b8d16) (w 0x15540c584f10baa 0x38547298687003a 0x2de40fe8c7e8317 0x36e409b8b78851f)))) (q (q (q (w 0x6543b18a710d0e 0x62e70a801d0316 0x118e3a286611441 0x62e00e8ca70315) (w 0x27ca47bc1250039 0x13434949bf8ae6 0x15542ea807293e7 0xe640c540739aaa)) (q (w 0xcdc4df8e528733 0x26fe345818b0666 0x26fc3458a6300e5 0xcd400e88f70732) (w 0x133a039c18b066e 0xccc19b8db90396 0x1d8c09983998af6 0x62c00e8073032a))) (q (q (w 0x234205803e899f 0x1146af82a9010e 0xcd4267815f0602 0x6543b1818b0666) (w 0x1ce70a801d00e6 0x62e3dc80691219 0x320a180c2691ab5 0x374630426984d2)) (q (w 0x8be14c822e81bb 0x346219ac2f31365 0x1c61344cf89ae 0x1ee62b986268af7) (w 0x38522bdc0150af5 0x5fc25f48f7827a 0x3ac07281bc897f 0x7409c807281cb))))))))) (q (q (q (q (q (q (q (q (w 0x1ce12e8a48803b 0x1f1a4d9c5a71585 0x24b24dfc7a10306 0x29ce00e89310cc2) (w 0x29ca548c6651159 0xd2c4934a738d1a 0x24a44568e4b176f 0x29cc49886630cca)) (q (w 0x361c412401d803a 0x22cc1e788a894e7 0x76346801c984f 0x72630c3cb15ad) (w 0x58c404401d8d0e 0x1c5c46d4c71905e 0x31ce1ba8d5e8e2f 0x1f62133c2671a95))) (q (q (w 0x22b263ec91909fe 0x352a455c8ab09f2 0x2692641c3750476 0x386c40f49a589f2) (w 0x2482653cc310f5a 0x256a664c93109f2 0x19844b04d198cc2 0x35560b187f89a8f)) (q (w 0x2f1e1d483bb178d 0x29426adc1eb04e9 0x1fe2528ccb30cca 0x2c4c5304d7199c2) (w 0x24126c3c4a91602 0x86c03b4d8f9bda 0x1de2ab8c631516 0x24c22abc0671055)))) (q (q (q (w 0x26cc4594a8b9522 0x36624d9c8bb116e 0x2a464268d5109f2 0x204a6a8ca2d1965) (w 0x19a445d4dbf9bf6 0x376e45588ba9ba3 0x24a26f6c0670f41 0x27f26fdc8ad0cd6)) (q (w 0x7400f4e0b8bc2 0x383e156839c803b 0xe6c70dcadd0fa1 0x8ec6bc839c9c4f) (w 0x15dc71387d11906 0x2922641c68b003a 0xe5c70d4d79845a 0x2de2641c01d1906))) (q (q (w 0x363270dca55014a 0x7ac70d837306ea 0xb1c4e9819f1ae6 0x38ec6af49d39b72) (w 0x274e16389d30722 0x2f1e1db83ad178d 0x274e00e89d31905 0x299c16282bd1961)) (q (w 0x36ca641c1f90612 0xe5c1c88d31045a 0x2a041e885831906 0x7434589d303f2) (w 0x394a4e9ce150723 0x26fc4d94c838722 0x29424d9c7a11c66 0xa7414b826d057e))))) (q (q (q (q (w 0x136c52786de937f 0x2eac096849b194e 0x354c21385dd0bee 0x1e4c6f789c70376) (w 0x2fc6dc82a30d1a 0xc2413981f70616 0x320c1c889d3137e 0x13e400e82970d16)) (q (w 0x9ce1c88e550042 0x1eec71a8d3f1585 0x38c44d9866512b6 0x9cc53189bf151e) (w 0xa041cd82a313a6 0x9ce1c8801d0d16 0xe441cdcd131ca5 0x36e466f82c9037e))) (q (q (w 0x1e4e00e827313a6 0xee645e8a1d0771 0x18bc56c8d1316f1 0x1eec69f847310d6) (w 0x7466f83b90cca 0x394c27c89d31b72 0x9cc1ce802102c2 0x1a2c6be83910d16)) (q (w 0xee61c88e550722 0xe6e6bf839b16f1 0x337c1c887930772 0x274c6dc8273003a) (w 0x6fc1178e108773 0x37ba117c2c9057e 0x7ac117830b034e 0x36e41dc819504fa)))) (q (q (q (w 0x9cc66f839d13a6 0x8bc1cd801d0722 0x36e41dc827d03d6 0x741398cdf13a6) (w 0xb246bf422f8722 0xb24052830a84e7 0x337c7298d1316f2 0xe4c1c889d31b72)) (q (w 0x1a34545801d045e 0xafc70a422f8722 0x299c05385831962 0x314c540830907a2) (w 0x74345822f03f2 0x344c3bd422f8722 0xe6413e82ff1982 0x33143bd42ff872e))) (q (q (w 0xbfc1648cc11abe 0x8bc1cb801d13a6 0xe460de8d4a85ff 0xe5c00e8cdf05fd) (w 0xe5c00e8a67045e 0xcac4fc401d845e 0x388c7128814845f 0x228c0c287c685ff)) (q (w 0xc340e882008727 0x1c6a100c45113c6 0x21ba186cb83164a 0x35745bc439981c6) (w 0x1a3a1cdcdb90382 0x31521dcc555003a 0x49c6f2471b88f6 0x265c40a81690fde)))))) (q (q (q (q (q (w 0x4d409587e28f27 0x35606d80d490df 0x265e09881230e91 0x233236ac6d50719) (w 0x66c08949b38cd6 0x13a401049bf816a 0x1f224e9c4f109f2 0x57c3f780db02f2)) (q (w 0x20524f1c1610242 0x31e452c4a519bc6 0xa045464a598266 0x2b0e11e8ad29503) (w 0xd3a1ccc3990f81 0x2de40e481cd01f2 0x3e626b8bc70732 0x126c0dd85b11689))) (q (q (w 0xe660e08b4f075a 0x29440bf81750fc5 0x5fc0c287bc8b63 0x16de2db89e30242) (w 0x278e08b8ab90225 0x49c528c1750e69 0x20fa55cc5b10f26 0x198c4b04a5194a2)) (q (w 0x6fc6934ad392a6 0x356a56cc1c1039a 0x2bc5d94b258542 0x100420281189707) (w 0x2f1e66688c29767 0x309a22ac79d08a9 0x1fba613cd370cca 0x118a63cc8d50a86)))) (q (q (q (w 0x1f442bb8ad50276 0x28bc25c44639c2a 0x3e607c8a0e9907 0x283e26b813714b1) (w 0xe6252cc0ab1859 0x4f407c873509f2 0x118c2aa801d0272 0x118c3bd8a591ca6)) (q (w 0x744668807a81f3 0x4ac52a8a970706 0xb1c1cd804d0096 0x29560c48a628733) (w 0x2216026804b1109 0x1e145de80751cb1 0x12c254bcd5314c7 0xefc2658a610c1a))) (q (q (w 0x2a5c25485370aa6 0x4dc09685dd0bde 0x377456c804d0096 0x155400e8399003e) (w 0xe6623180f90772 0x18ac00f820114c5 0x294056813b0266 0x118c07c83990156)) (q (w 0x266c22f86168403 0x35942e4829b0be2 0xba439f81eb077e 0xc444e9862f0626) (w 0x2b452c862b0616 0x36e456c80ab014a 0x118c07c8201110a 0x5fc4cb40f98772))))) (q (q (q (q (w 0x2ae2100c793026a 0x1d221ccc5b10256 0x20fc09283b982fe 0x2352231c1330b6e) (w 0x1cfe45185b78cca 0x1e4e096812914a1 0x370c3f7817d0f45 0x118c3c985b082fb)) (q (w 0x66207cc01d01f2 0x121458f41998796 0x1e4e1f3857688c7 0x1f3a442cd5d1ae5) (w 0x8746bc499782da 0x30524cdc27d04fe 0x18241c44a97883a 0x25d437d87670eee))) (q (q (w 0x107c29b4ab98eae 0x30b62648114883f 0x33161d683a909c9 0x2de418880db069d) (w 0x7340e481bb037e 0x31260748c4881b7 0x2d4a418ce5f1061 0xa34301441f883e)) (q (w 0x2d4c21385369a63 0xeac20c8b129ab7 0x35e667d8c5c9abf 0x1e5219ac3350b5d) (w 0x129c5a945af82f6 0x6043cb4d7f8786 0x16bc3de4d8d82ee 0xe460e583908b5f)))) (q (q (q (w 0x36ce0dd81c91a75 0x18a1c8c1c10721 0x224047826184c2 0x258c66283dc9bbb) (w 0x378e11c8ba687bb 0x35fa1ffc3ff09c9 0x546204de59636 0xe426f7c3af075a)) (q (w 0x177270dc13313ee 0x161c2ec4e2784d2 0xb9c05e4e298b06 0xe42715c1150236) (w 0x36342d74e3193be 0x36364d788888b5f 0x38ce0b881670f2d 0x23326f6c1a31bd9))) (q (q (w 0x209c71ac92902ea 0x1f240b188149c7b 0x5b43de4e438fde 0x39761908c3a9c97) (w 0x25ea72fc16d1181 0x1f9a731c875018a 0x59c72540a7814e 0x392e345895a8fcf)) (q (w 0x207a732c3df1665 0x16c446387f902ce 0x28ee51d815a9ccf 0x39a640d84691051) (w 0xe22601c0f11805 0x79c4124e6b851a 0x39be4a8838e9cdb 0x1f02710c4691c41))))))) (q (q (q (q (q (q (w 0x1d22738c177026a 0x27dc0ac8e7110de 0x5dc3f1486f8262 0x1f9e72187e70f7e) (w 0x2352425c84b121d 0x2caa721c80902ce 0x6f2738c1fd01e2 0x39ce4eb804b024e)) (q (w 0x27a26a7c0091a9d 0xd0c0ce49e987d2 0x39de11c81bc9ceb 0x10ee223843b14bd) (w 0x225a223c31d1409 0x15b44be4a059a02 0x1f8c0bd879892fb 0x224c0ba88109a03))) (q (q (w 0x39ee10b899a9cf3 0x6f2680ce331a01 0x38ce1888ce901d2 0x220273ec27b003d) (w 0xcd44084e7f80ea 0x1e1c26c43359b2e 0x365e03a801e8f0f 0x137a563c0d7158d)) (q (w 0x1d440c4a3f947e 0x1a0c4ab4e8191b2 0x3a1608480869d07 0x140e28185070e11) (w 0x141e02982a9010d 0x1812743ca130ac1 0x1cdc3b3855f086e 0x12c4485446f88de)))) (q (q (q (w 0x3a2e50885609d13 0x311a746c68312b9 0x56a42ac00710aa 0x47c3a24e8f8182) (w 0x61c3db81210aea 0x6143ee817f100a 0x1d12748c1751056 0x24ca06cc0d901a6)) (q (w 0xdfc1be814f15d6 0x1f7409b80d895d7 0x3a4e092880502f2 0x21c3b682ad1265) (w 0x4060808103016e 0x47474ac33f1265 0x55c4b682a9055a 0x24fc0808089010e))) (q (q (w 0x18fc178410191e6 0x348c08e812f05a2 0x23cc1568933067e 0x52402c805715d6) (w 0xd0c74a42d1900a 0x15c168839d05e3 0x37c0118aeb0202 0x2344052812d0e8a)) (q (w 0x5a440287b70fba 0x3a4c415816f02e6 0x24ca080ce9102c2 0x1fc08942d19c1e) (w 0x18fe0a78149073a 0x24cc1be872902ad 0x24fc08980370072 0xb42575c2f111e6))))) (q (q (q (q (w 0x18fc575814b016e 0x25b404842d185e2 0xe439442f1822a 0x1db4742815705e2) (w 0xb44154805706fe 0x1edc40288f3127e 0x23440b0817302d2 0x20aa168c1011d22)) (q (w 0x584168863f82be 0x5bc31f42d18202 0x58408082d10fba 0xb4604181568203) (w 0x406080868d1259 0x177231fca571101 0x3640af4aeb8886 0x1f42691c13701b3))) (q (q (w 0x203628a851d101a 0x257c332813d1171 0x20140978e149c1f 0x36441581671d0b) (w 0x40446881611c1e 0x20ac0918e1481b3 0x5dc402816d1c1f 0x40446880d90fba)) (q (w 0x4062348e8681b3 0x2d9201fc40f007d 0xdc46db4e8781ba 0x3a4e29789729d23) (w 0x2cda74ac5090ab9 0x266a74bc4070802 0x330a4cdcdbd05d2 0x234a661c64301f2)))) (q (q (q (w 0x330e5338cc30d06 0x79a74cc0f911a5 0x8ec5d34e9b9362 0x3a7e0fc85a29d3b) (w 0x3a8607680e7107d 0x1372751c069003d 0x8ec6cb4ea59472 0xd1c1a08a489d4f)) (q (w 0x3aae6688c209d53 0x4524a8c9511b19 0x331446e4d8d817a 0x2eee60f8bba91bb) (w 0x307e062816d146d 0x3142731c16d1cc5 0x8842e24c518476 0x374e6e988c28b8b))) (q (q (w 0x2d323d5c2310f55 0x59c3fa4ead82da 0x3ac6628801e9d5f 0x1582759c16113bd) (w 0x1cdc328838f0bfe 0x1ad435889890de2 0xefc2038d8c8bff 0x36366868b86880f)) (q (w 0x3ad60e881d50561 0xf6275bc3e70379 0x98c56e43d9845a 0x3ae61468c1e84c7) (w 0x30925cfc619173d 0x271422c845b0832 0x3aee239855e984b 0x3aea75ec4690ac1)))))) (q (q (q (q (q (w 0x84415d4ebb9422 0xaee15b83d48423 0x1b821eac85106b5 0x2640db85710e1e) (w 0x79417b82fb0b2a 0x199409c88a28133 0x21460f388ca8e1f 0x1c22387c70f11a9)) (q (w 0xb3a384c4f309ee 0x1582167c4ab0952 0x2f7c5f744ab89f6 0x371426c83b3093a) (w 0x1cdc3358a691486 0x2ac21d9c3cf0ac2 0x83c00d824f05b2 0x3fc1c78e8f01fa))) (q (q (w 0x116c2008b608037 0xcdc00e420f88b2 0x76343801c85b3 0x2a2200dc01b0715) (w 0x25ec1c543378936 0x21c43bd8b4e893b 0x8e411d819f03f2 0x2ac628e856a8473)) (q (w 0x2d8645d831d1145 0x152458d82611b15 0x1064211851d0ad6 0x201a130cc870906) (w 0x231a5efc8d302ce 0xa341384c879c46 0x32ec51a8c1c9b17 0x2c4634f8b10946b)))) (q (q (q (w 0x56a606cc0d1239 0x117424d83cb147e 0x3446064cbb8a6e 0x332606c93f017e) (w 0x10842f34e2380da 0x2fc621c8bf08bcf 0x462588cb111b6d 0x66c6854e8f806a)) (q (w 0xc745a089f09a17 0x3afe508855e9683 0x44c08b840f160d 0x26864d0815a881f) (w 0xb42583c5a71641 0xc6c17d4085810a 0xa343ac42d1818a 0xa6c4194ec18502))) (q (q (w 0x2a1422e8b7a9d87 0x1cd40df83ab0752 0x198c5104a85858a 0x2a144e68b7b8eea) (w 0xb1609c82c5060a 0x1f4c40f816d190d 0x1dbc3f042ff85fe 0x1f4456b89c2950b)) (q (w 0x3ac01582c714f2 0x27343e842c5858a 0xc1416382c5003e 0xc1621c8aea858b) (w 0x270e4678b970719 0x1ac454986f10c06 0xa3446a4aeb8d6e 0x32944844c8792b6))))) (q (q (q (q (w 0x1ea46a2892a994b 0xb1609e82c48f53 0x25326a2c23b0bb5 0x2332762c8b30cca) (w 0x1804643828d0bc6 0x32c26e45e38c0e 0x2efa763c4fb0c03 0x6f253fc47514fe)) (q (w 0x144f94bbf8156 0x12c53b89f29d93 0xb16162830e93e7 0x38ea53bc8851a1d) (w 0x35940fe87f506f6 0xc4c1978311097e 0x343c2f58d7301be 0x7446182c714ee))) (q (q (w 0x23fc47e84f9121e 0x29de341890d0d12 0x35943fa837b1ce5 0x230c1898339097e) (w 0x4bc3fa4e73803a 0x1f3c765c32b097e 0x23fc47e84f914ee 0x243c00e88c30d12)) (q (w 0x2c1253bc683121a 0xb1c07883110952 0x14247654ecd94ee 0x31da765c01d1186) (w 0x349c1888e730b36 0x1f3c6e08a8f01c6 0x29dc76680f91d96 0xb1c47f890f121a)))) (q (q (q (w 0x29de3418db90d12 0x13ba1cdc13b0735 0x2a3e1f184ad01d2 0xe6e341813d0735) (w 0x233263bc6fb1b45 0x2b46de4da38cc6 0x39ce0158ad69b83 0xf9c2d086111535)) (q (w 0xac595461183fa 0x2b5c3bd4ecb805a 0x1a0c3088ecb110a 0x172a1cdca770736) (w 0x27942d08b510cb6 0x29de3bd8db08c23 0x184456b8b519ae6 0x35cc163802908b6))) (q (q (w 0x3b2c56b46119d96 0x184418881fd16a2 0x126c5a24611858e 0xd3c27f82e91b7a) (w 0x27942d0865b121a 0x2fc1638db10ef6 0x230c0b688fd1656 0x3ab232dc7cf003a)) (q (w 0x7c4ec86f10d62 0x206c0b6865b139a 0x3c407587cf11fa 0xc4c7658b2b01be) (w 0x7446189091ae6 0x2d9c4be8d8a8cb7 0x25f666882e90452 0x36c41ae856d12ed)))))))) (q (q (q (q (q (q (q (w 0x169c4be8d911c76 0xa344828313121a 0x1fd24bbc01d1186 0x203c25f8c2b06f6) (w 0x23fc6c88c39121e 0x1a14198865d067a 0x3b2c005800512ee 0x230c4848d730626)) (q (w 0x7dc00f81f103ba 0x74308865b03fa 0x196c0fe8a770736 0xdee1cd8d730c22) (w 0xe6e4838663121d 0x206a308cc4f003d 0x368c46a465b932e 0x203e09d81c08cbb))) (q (q (w 0xb1c1858acf1b61 0x7041d68b4e92ef 0x25f64eb80a5037a 0x2d3c6d88871033d) (w 0xdec09e89771412 0xcf460d8e8e86f7 0x265e09e874492ef 0x31724cfc4f9133d)) (q (w 0x4ec4cb49e581e2 0x29de27c855c932f 0xcec162c2c50611 0x8e418541f183e2) (w 0x209c0b68a888473 0x292c0108c7d01d6 0x1dec0e0849b1ce2 0x1f645b38dbd1b82)))) (q (q (q (w 0xcbc17488cd12a6 0xf5411c832d0662 0x7543e886bb13ae 0x35cc257898a865b) (w 0xbb41728b671b7a 0xdea196c7d1065a 0x209c3e883d580ea 0x1dd24c5c01f0272)) (q (w 0x35cc18580a5027a 0x97c6c44a898fa2 0x1dd40fb8cd304ea 0xd5c544813d0276) (w 0x266a13ac98b065a 0x31f4413816d066e 0x254c3ec80e51232 0xce44668b2b1c66))) (q (q (w 0x362419981eb0676 0x23b449b822d0472 0x9d44eb86bb065a 0xf5400f41eb8fa2) (w 0x209a0f5c7d103d6 0x25f20f5c1eb0272 0x28245a742398d76 0x8e213ac7d110e2)) (q (w 0x4f413a432d86ae 0x1f446b9819f0616 0xcce09e8a2084eb 0x1bc41c58c7311a9) (w 0x1f840b18b4d0d62 0x1f4470488091242 0x9d418981eb0cc6 0x37c075812f06ba))))) (q (q (q (q (w 0x275c052833301e2 0x58e0f586630fa2 0x141218ced10c9 0x22c24781ac8667) (w 0x19468287bb010e 0xccc12d822d003e 0xc4c46a838f0502 0x8b63f08c711c12)) (q (w 0x754140827d0485 0xb6446a822d071e 0x31c45a686b10de2 0x382449087e1025e) (w 0xc0c18981eb0cc6 0x3c4002816304ea 0x8b6075802301be 0xcb2039c58700e5))) (q (q (w 0x58e3e88163045a 0x7dc00f8a1b06f5 0x4f409d81390376 0x2cac0f5866311f6) (w 0x228a0b1c7d102c6 0x260c3bd41eb9366 0x1eca116cc4b0952 0x194121c7a10cd6)) (q (w 0x58c7294275938a 0x1fb4335880082c7 0xab41a1839c85b3 0x20540b287a28607) (w 0x36220b2cd010fde 0x5a4494432d8cc6 0x382470286631002 0x1a347298139025e)))) (q (q (q (w 0xcde09c882e8667 0x4bc404433982ce 0xccc72988d50672 0xd5e0978e528673) (w 0x4cc2ba81370ee9 0x5ec70487d90f66 0xd5c400816702ee 0xccc19c8663119a)) (q (w 0x23540ba89308667 0x15ea19cce350cc6 0x37c06a43d5801a 0x15ee11a8c9e81ab) (w 0x3122181c1a70605 0x331461c46bb800e 0x107e53a841e92fb 0x39924c1ca751ab5))) (q (q (w 0x6a4130498b877a 0x98e1318d4484c3 0xc324cdccc514c1 0x584437430d800e) (w 0x76e0ed8d4e90df 0x101a108c57d0421 0xedc4bb44078816 0x25de0058a7e8817)) (q (w 0x262a07cc64301f1 0x144f9498b8782 0x215607488549367 0x35ba205c0df0815) (w 0xfa43bd49f38a2a 0x2fc2548c4b09de 0x1f445d8815b0042 0x146c6b74a098666)))))) (q (q (q (q (q (w 0xa3467c801e94c3 0x29fe14086831b92 0x137c1e78cbb120d 0x18b424d85350a62) (w 0x34453f877b128e 0xc744a98a610042 0x28f4378838d0716 0x1f6450486b50d62)) (q (w 0x200444c83711cc6 0x58c3e888cd12aa 0x4ec5bd812f0666 0x34da53fce53027a) (w 0x14d429884df1976 0x1f443bd862d0936 0x282435a8a3d0666 0x394c09e813b16f6))) (q (q (w 0x198c544c8a101a2 0x321a567c16314fe 0x2b3c54e801f0d06 0x394c09e813b16f6) (w 0x243a54eca7f0cc6 0x181c22f80751536 0x2b3e35b8a930cc6 0xec41fb83fb17c1)) (q (w 0x1a1449843b18b6a 0x6dc04e8c990e12 0x2b3c21981e905fa 0x37241d8860715d6) (w 0x1f4430c858b0d06 0x4ec5bd801906a2 0x28f434e88f9027a 0x190c35b8a930d6a)))) (q (q (q (w 0x1c9c370869b01a2 0x1af43ad86c90d82 0x20241c6836d06d2 0x218c4a18e53025e) (w 0x1ac4378838f0632 0x2a221d8c66311aa 0x8454e83b102c6 0x2284504833314c2)) (q (w 0x2dec0b18a7f0cc6 0x1f44729813d0276 0x13c404b80fc8763 0x843708d6f036e) (w 0xda41048a9d0d82 0x31417c838f049e 0x1f8418d887505a2 0xccc3e886190762))) (q (q (w 0x4bc40488d506a2 0x1a74353894310c6 0x282435886f10d6a 0x58c53f86631142) (w 0x394c09e813b16f6 0x18ac2788af2812f 0x7a2168c4a91ade 0x13f42c88211051a)) (q (w 0x12f404e8c9909be 0x1b843b986c9036e 0x1dc410486c10d7a 0xb4401080d11b4a) (w 0xe3c1c5824f06d2 0x1bc404b8961063a 0x1ac44c4869d147a 0x218c4a18a090d6a))))) (q (q (q (q (w 0x198c46a88091142 0x1f4430c816314fe 0x6409783510666 0x394c09e813b16f6) (w 0x135c3468cc8812f 0x1d41e941b792c2 0x27417e859103d2 0x1b343938701093e)) (q (w 0x12d45d683b514a6 0x2761fb855d0a82 0x2740f4c68d1261 0x18bc325864f0426) (w 0x136c520849b0c56 0x1f4430c8961036e 0x262404b80190666 0x1c5c35887370d3a))) (q (q (w 0x2dec50486b5147a 0x135c068813d0276 0x250c729812f1012 0x25a00cc0970d0e) (w 0x1a34494409d8d0e 0x22104c4f9036f 0x254a127c343067e 0x32740db42098412)) (q (w 0x198c400809d0412 0x282435887370032 0x4ec5bd812f0666 0x667298097027a) (w 0x25aa04ec87f1131 0x1a1c46a41b7882a 0xb463588bb08413 0x660b180190139)))) (q (q (q (w 0x35bc4f4804304f9 0x4f409d8b7b03f6 0x312c3bd868b0d0e 0x21ca021ce530fa2) (w 0x2dec6b784cd1382 0x18ac4d6813d0276 0x1f44625877b0952 0x84021801f1ca6)) (q (w 0x1c2a0b1c0970032 0x2dec6b784cd1382 0x10c00f813d0276 0x1dec0b18663012e) (w 0x12a462589ad0c56 0x394c3e880190042 0x6409c8e088033 0x19ac45240199ca6))) (q (q (w 0x211204bc8eb0087 0x51c05e416389f2 0xcce3b58810828f 0x36921d8ca1314ed) (w 0x27044be43d384de 0x319463183e3000a 0x25c4537845887f7 0x20945398a828867)) (q (w 0x127e40e882d1052 0x12f64ba8c270b25 0x22b22dac4fb16dd 0x35543e943938726) (w 0x3a5441646439c5a 0xcac45d464b903e 0x1bcc00f46bd8f8e 0x12b4165862c8d83))))))) (q (q (q (w 0x85610a87308597 0x1b02364ca951185 0xccc41646cd80ea 0x1c065b088868dc3) (w 0x226c467831d12b1 0x20946b5882c8e4f 0x1d6e06b89be8e63 0x215c37c86751d75)) (q (w 0xfd23b5c295071a 0xdc445e43f58642 0x3b0a3b9ca7b0fda 0xf3c26c48758542) (w 0x25c667689ea90ff 0x108423a8a2515d1 0x1cc2ef497d966e 0x4cc41f40738bb2))) (q (w 0xb40de49bf826e 0x270613d827d1606 0x2092504ce2f1211 0x2272509c89701a2) (w 0x33d2537c8870cd2 0xa7b8196 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,1917106),(13,239478555724302879372056982676053456799775627191435274),(14,1581239),(15,1425454),(16,1753174),(29,7822338328240803946633),(31,977373488317800582),(32,132506923573455),(33,12483125315),(36,8855139796093801996316),(39,114363102224523),(47,2535600817311215543840439949131810),(48,544755279439118145865691332752),(57,1058470170803470504),(59,9150666051479267893455),(61,73450729886136926427529384),(66,66498631664601462463430801),(75,15704997955),(76,487335859328077714710117989813254317572143),(77,465561775529117575319551556915063255744546),(78,15704965174),(83,102266997989527),(93,544757697290793403921059741836),(102,117570471175457090184601610),(103,59822521789457141373682874577469112358),(106,824242854582894622),(108,16241279009),(109,614076899472173896322188918918),(110,968361341193633816),(114,7158160953350030549130),(122,1040450275608486038),(124,1035928528602734689),(128,11843318655411645177888),(135,7933045809333962793113),(162,25942769225122153660684405521167855167062856171549),(163,954862087854792850),(170,111611974123661),(177,36574286124867380379582496),(178,864778000343892001),(190,864776900026572833),(197,1117005966950203439),(204,132505043869767),(206,7121285486749087408281),(207,1094477526137757862),(208,7121285486749087408273),(210,1589819052812550214),(213,1121523315976298665),(219,12323339334091253866566),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(225,9187573052624927580329),(226,129205167054897),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,1026919682832433320),(240,1040455772629491847),(243,13208413754460270772294),(244,12953026656),(245,128655746875456),(248,1121499123834757255),(250,837763549539565714),(255,819750800968704134),(256,7084391984854953893921),(257,1035927981128999046),(258,1035927981531652230),(260,16711123008),(262,819742553893027894),(263,1026942225639669967),(264,277330306866150144393750085666),(266,100617193595030),(277,10994736881380184383498),(278,8966171580345093513366),(279,299615645461891771488432029721),(281,7896044216647773003834),(283,1094503917570736158),(284,8965964399369407094918),(288,837765199746654346),(289,128655343878160),(290,1053944579131490442),(291,1053944579064422538),(295,8412584594056007590023),(296,12215115830),(299,873791246979711110),(300,12685009069),(304,68917073685218819629588625),(305,1058470169796796589),(306,7464540800160039567491540285898769),(307,8855504637700055998634),(308,16108069005),(309,8670987641971212140682),(311,401447),(313,1094492919300546707),(314,4746648411993185123558955629797407),(315,1085496716705767594),(322,12987440184071574749216),(324,12987566287609920192544),(327,69822624248208381566926986),(341,8892357563211104788625),(343,15369650290),(349,11437787561850562945079),(354,102816686727334),(357,1094498968694907027),(358,837769598330101906),(359,968389930576674995),(360,1860034478551072799),(361,132506923409578),(363,1117015867454570701),(364,128655343976476),(369,133605831139509),(376,310374242490502703344517289643383903584392),(383,1008911880251703329),(384,130302598029450),(385,869298093518168209),(386,129206643695786),(390,1035928531287400595),(406,1053941280395296893),(409,7084369466306188484638),(410,963870386419859479),(411,12550373406),(412,1053965470992179231),(421,15033229408),(422,11806208971939372072977),(427,1917085),(435,7084252354570109820987),(445,133603213631566),(451,13577312602188029632529),(456,8855495607955443761286),(457,8265006138415116664865),(458,8265010643666361106462),(460,7084391984305198080033),(461,15705161806),(472,11843354684208932642848),(473,1271282688770091462077457424766480533688680471),(474,14794739153262386675778),(476,47153494035810483368894497),(486,34156139369260888915304480),(488,9150666051479267631279),(489,11437373169657520201759),(490,134156727279763),(491,1094493471136932041),(492,106115422871725),(494,73450766964290252902662348),(501,1035945575865450695),(502,963883583378350214),(503,1035941177416278150),(504,1035945575462789254),(506,299615645461932311582196629529),(509,571997215260460432665081200814),(511,972895731106586825),(515,517519691585273118271856623762),(517,616563055863014316976903454855),(519,4624936620792319960538468557439124),(523,6494033124652764766344),(527,128657626120331),(532,1053955576194228362),(535,13245271208861257801798),(537,8744783628215493673154),(538,1013428126947156118),(541,1058467422225785007),(542,129207784546474),(547,1042418959786412277015595376678),(552,1117027413534564537),(554,72846193301955953345216706),(561,132505043869835),(563,8929305124793776521423),(567,15200626076826045120544),(568,129205167054887),(570,8412728724089973891266),(572,129206509478033),(573,1695939),(574,12987052816778589241376),(576,132506252337354),(579,8412728724089973784721),(582,8892357580805304238225),(584,9150679538086075359378),(586,1080987069898670224),(587,12987016787981905813536),(590,2398346976348357255190),(591,7261716728910819203424703360581662),(594,118211795427475),(597,12986944724889504055321),(600,15772287183),(604,71032730740514567887077510),(605,13892198471),(606,1022607993285248233324766052439),(607,4612122915974116999197),(611,134705946730703),(615,968376736504078470),(618,73752592536779443454320793),(627,972895731307823254),(634,9150548930945954291766),(640,14757953769650516557876),(641,123314123386405014953541657),(642,7674714826158548066440),(643,7121222423158084165768),(654,8412728726838417309849),(660,127007486197895),(662,74961665925842512922214550),(683,1089957978893312017),(684,129207180632271),(695,4706091024657320857554778139656337),(696,194621209395299),(698,87421443252359),(699,16242229475),(700,16242262243),(701,1085496717980688557),(704,103916131229862),(710,1026940026280861894),(711,123315045737123898500644930),(727,702645114417717281),(728,864778000343506977),(729,9150666051479267565734),(730,240186664709775268365698596889),(731,12885426235),(733,1117024664621293736),(736,810742502202245148),(737,1117024664621465800),(738,1117024664621465777),(739,1080992019110232232),(740,1117020816129196200),(741,1117024664621220008),(743,123617129618052973334986786),(744,1080993118353195051),(745,309521583996816496009782427728),(746,1117015867252736089),(753,911196413097157739830150037551),(755,129207784562827),(756,14362239062),(757,100616656593031),(758,13429788191944845434924),(762,8892375592454766067885),(763,131957301805228),(765,129206173704365),(766,1040455771153162409),(767,710614156725252678529719926816),(768,12617969311017995788313),(772,7627097172625338603273428251639856),(773,133605830877331),(776,11408908334),(782,93696068076206599713513494),(793,36574286196933771651383344),(795,8412710711340798976150),(799,1089966776999886879),(800,136355885252788),(801,8264852999535111446559),(802,122408351372412926619615298),(803,9150404801458388541468),(805,871584749322576784880501506073),(813,7600770210677578539041),(814,15705047104),(822,1837536825339363386),(829,1058472918575931567),(831,131957167767759),(832,8357145076113027251948350610014240),(840,14351864145614343323654),(841,1035945575932575878),(842,2312442300355490579888528234397714),(843,14942159955973048975366),(844,14315123789751604543522),(845,15089887040847405711394),(846,3449143),(847,3023169),(848,3514655),(849,3547439),(850,8670987639222433071242),(851,3449113),(852,3514649),(853,3547417),(854,3416349),(855,3547421),(856,3383583),(860,9150593972441799458873),(861,1035946125621125267),(862,9150422813657874776121),(863,14647165183078376472610),(864,102815948218414),(865,1020100375767547252664519032864),(866,1801508028320399418),(867,4612122915974116933661),(868,4178651781483321457139046485983264),(869,569517707961641409315949715604),(870,842268247805517855),(871,3186987),(872,864777994169081873),(873,3350827),(874,19647258394225192691089440),(876,3481903),(878,26599578134329822517215302),(879,871584748658485019619367772192),(880,9150449851754554531870),(881,97020909219052508233990176),(882,1058469621786099919),(883,3579082725447983947798),(886,3547447),(887,80273610948675),(889,102816082665617),(893,3547457),(894,3187043),(895,100949475365906288218857546),(896,9150449853955188408377),(897,14647165200672710262850),(898,3252579),(899,14942313105852063088706),(900,123314123386405015691821122),(901,113258019545119),(902,15772278865),(903,12886204480),(904,133051376967708),(905,1121529911972421813),(907,188030850195478),(909,932341339932147846),(911,11437373169657520209951),(912,1040450275608510671),(914,3187027),(915,9150666030035837517881),(916,1026942224498704541),(917,96718234826095207838384153),(918,116560246309013),(920,931005871429635980159749652510),(922,711649014735487006),(924,1121529913046376658),(927,12886425664),(928,1035926881885814886),(930,1089951383434608754),(931,1080944184179867760),(932,702641815480746012),(935,1026940026280878283),(936,837771247731761298),(937,123702105399360),(940,11812519982),(941,64986551913254707258335368),(942,1040445877025063113),(945,100616052662407),(946,1116972981198831736),(949,309519165554777856006963855377),(950,869295894763380881),(951,133051108532248),(952,3209985700644520198175),(953,102265050898493),(954,1053922586415644778),(956,128653062021144),(957,15705358563),(961,436896997308620825),(962,12483543070),(963,31435871780660690543067206),(964,127008023109779),(965,118208171548817),(966,1058458625931321514),(967,122408203798455938494070850),(968,29319661219450040407744537),(969,1089995918286577799),(973,222109000089699),(974,8892357580805304344770),(979,8154397742012795330696),(980,1080987069696835665),(981,129204361732241),(983,810742502202146832),(984,1035907085978165295),(988,1099011915513651410),(992,684627416971264024),(1000,1982698),(1011,864778000343957537),(1030,8929251076100085792921),(1031,124807120240774),(1048,9150666051479267909830),(1049,1026919683100868776),(1051,819735405792378934),(1053,837749804301860922),(1055,864771402066083904),(1057,11806208973589243494429),(1058,36574286124867380446691360),(1060,927821796849270862),(1061,927827290380312637),(1062,963869287847886934),(1063,1008886590141939808),(1064,886434588447054839993682411584),(1066,8486470661088258408595),(1067,34156139261156903793066016),(1069,133605831188693),(1071,133605831123122),(1072,123617277192009961460531234),(1074,98967590600828),(1076,614091710584585833374241325254),(1077,36574286156395326617550880),(1079,64986662602727998372716577),(1080,116009685147786),(1081,1053955569616281631),(1082,8892357563211104788655),(1083,1085485721589465289),(1084,136901412257846),(1085,108202661326189092844003375),(1086,129208120107143),(1087,12618036865563303231567),(1089,12214755382),(1090,9150679559526753427591),(1096,8338820125312871612444),(1109,8265105217604838694970),(1134,14497112150),(1140,134156727894231),(1147,1982603),(1160,711654508333490204),(1161,1089984367171985425),(1162,1089984367172116511),(1163,1117005965338992671),(1167,927841589400092719),(1169,129207784317098),(1177,1089970077414260850),(1192,1116998272919207993),(1201,133605160050886),(1202,1026919682631073959),(1203,864786793550454801),(1204,11806461196059701379097),(1205,12322934001327489499206),(1206,1026942225639678146),(1207,13893189713),(1208,601697498894834647785387925642),(1209,1080993118353596618),(1210,3383655),(1211,8670996659067816632455),(1212,1445703312832987167),(1213,176473763995670),(1214,73450914538247789844414658),(1215,31133455732197362028109866),(1216,4464580488031405129753),(1217,120960373588107),(1218,113813212446865),(1219,29319698112935438443741216),(1220,3449209),(1221,118210990121095),(1222,1697919189174255696),(1223,12483428368),(1224,1094503917638443206),(1225,8412692696941886718105),(1226,3383599),(1227,133053457416306),(1228,299615645461932312132019552281),(1229,8486475169637500305608),(1230,12986944725439260139551),(1231,113643491678320666228826199),(1232,194065950040086),(1233,1022417731398590602),(1234,127243907148985244444270679),(1235,1040432681274515591),(1236,36573843430029008950460454),(1237,36574286196931022469922886),(1238,16309330098),(1239,1116998270905163831),(1240,3481959),(1241,963884131993116811),(1242,129207381934287),(1243,1062978718233125003),(1244,74962256293719262832951494),(1245,118211393175687),(1246,133605428486346),(1247,105563787673664),(1248,896322990287216786),(1249,96722920871102612439957536),(1250,8412670175645416308881),(1251,1094475876802961555),(1252,73450766883216111613165715),(1253,3547423),(1254,129205167055014),(1255,1058448729051619463),(1256,11142297321521979711530),(1257,945838393240854617),(1258,13893156945),(1259,1094478076094898346),(1260,11806425149669892284448),(1261,10738720915),(1262,8670739917045080899614),(1263,87971601784967),(1264,1040450275608043655),(1265,455612715245090992391564951686),(1266,968391031766048903),(1267,1008911880251637793),(1268,1044962121572802695),(1269,8965991420966902775942),(1270,123708951281809),(1271,123705729663121),(1272,11437526296992653131814),(1273,1094498418938814599),(1274,11806479192865622130736),(1275,118208238706823),(1276,299615645461891771489036132384),(1277,927847086018789423),(1278,34156139369264188121284678),(1279,927825089276403736),(1280,36574175493949131160223792),(1281,132503701938349),(1282,7464496241572475404430595062095889),(1283,914316493377355804),(1284,8855473096552094556231),(1285,851266649557827642),(1286,118208238706841),(1287,118209782210694),(1288,3514721),(1289,8486322015906839584791),(1290,1445708812874547232),(1291,3481935),(1292,3514703),(1293,86869740740655),(1294,10537189434),(1295,29319845686888028321480733),(1296,80273610948732),(1297,7121285486748886106257),(1298,8412728729037776216258),(1299,1040449725382910154),(1300,107214867251356),(1301,64080595611984007657504902),(1302,100617059377297),(1303,1802435),(1304,3383607),(1305,36574286084320138514333728),(1306,309519768837001462063827255318),(1307,19647073926779507122053142),(1308,2810167),(1309,2066283055127843823638),(1310,3449175),(1311,1292580927314640918),(1312,3247018808625517027350),(1313,3383639),(1314,2547999),(1315,963870386419851398),(1316,1026919682631098536),(1317,1040432131183337622),(1318,9150593984536427307062),(1319,2892119),(1320,58034269170230913495998497),(1321,14315123807345938333762),(1322,968374535870193809),(1323,1089950282311655455),(1324,16309305491),(1325,1058448728581857446),(1326,14430003350),(1327,1062978718233223343),(1328,1121529912307687559),(1329,113262181204015),(1330,1094504467595583658),(1331,127005875372207),(1332,3383631),(1333,129207381909651),(1334,1094503917571162290),(1335,133053390700598),(1336,1094475876803010707),(1337,8486430102296889712670),(1338,120960373612683),(1339,12987052816778924843040),(1340,100617327722526),(1341,29319845718421472788537369),(1342,7711175920355106873366),(1344,102816082386993),(1345,13208413754460270542886),(1346,16241590296),(1347,14832533653),(1349,15033909344),(1350,102816149790859),(1351,8966158069548157690003),(1352,74961665921321318558793817),(1353,3481969),(1354,34155991763780352463994912),(1355,1058470171004846254),(1356,131957301846188),(1357,127007553347719),(1359,6494024117452704669832),(1360,118211460325511),(1361,1116998273120780461),(1362,7933032294136094572679),(1363,103366643761203),(1364,767579650770084912868771586086),(1365,1544801199621603384),(1366,1040449725516931207),(1367,102816149790893),(1368,564568668108990981562980106393),(1369,13872496542762679066649),(1370,1400686012351053880),(1371,55616823422433217888854151),(1372,888878731603387024313852297264),(1373,9150639008432972570679),(1374,114363102060679),(1375,123155973718112),(1376,1116976274834137143),(1377,129207784300683),(1378,13893214406),(1379,1094493471136489619),(1380,13872496542762075086873),(1381,129207046365319),(1382,13208332681418425950255),(1384,1089995918286594247),(1385,16644915320),(1386,15772434571),(1387,15772278982),(1388,9150679541931815551110),(1389,109413219557511),(1390,129205167063215),(1391,279794095952431733781381193750),(1392,19647258430258388293386262),(1393,1008885487811026975),(1394,1008893187614048303),(1395,11745444009),(1398,7674633757516427788424),(1399,8966176083945324929159),(1400,100616052662425),(1402,1693481561116835896),(1403,9150404794861318774800),(1404,1094503917571096746),(1405,3449191),(1406,127008023109834),(1407,8412728729038313152706),(1408,129207717478605),(1409,11812593803),(1410,118211594215559),(1411,299615645461810701747874029590),(1412,106114617491601),(1413,8855301946026721869968),(1414,1013428127954157718),(1415,1080977170870698031),(1416,279807093454649707523289243680),(1417,8412728726839155589314),(1418,968389382498336903),(1419,118761685868694),(1420,1116998273120706712),(1421,1026944424931295426),(1422,72542633514826559015665808),(1423,13960339595),(1424,31435871654542306642878486),(1425,1693488158186733624),(1426,1085468127255675049),(1427,1040450275608092807),(1428,8966198612941531087050),(1429,1094477526070509718),(1430,4192710258614144095408718211193115768867061794),(1431,3023201),(1432,133605160050838),(1433,8412683683694915035271),(1434,1080993118353481932),(1435,129206576603334),(1436,1099011913835569323),(1437,102266796220470),(1438,12986944727638752886809),(1439,118211594494102),(1440,36572404367797585294180384),(1441,19647110851799450076315670),(1442,3247018815222586794006),(1443,101167352135719),(1444,8153897778124136112150),(1445,11806479192864883736605),(1446,1288077324331507737),(1447,1094498968359362743),(1449,1053963273178300620),(1450,11806479192865420607517),(1451,7674741838960152158348),(1452,1544788004408262688),(1453,29319698144468883111936022),(1454,134702725243050),(1455,3579064711049474465814),(1457,1040449725517127830),(1458,87421443293329),(1459,1099011914909311159),(1460,927841582420713503),(1461,4464548965583463874585),(1462,109413756493959),(1463,29319698112943136233275424),(1464,1292563883072307222),(1465,13577312604388730871887),(1466,118211594469399),(1467,819750794995089439),(1468,7158165463545855164550),(1469,128652659474566),(1470,1121529911972389045),(1471,7600770207383070752815),(1472,8412728729037172129949),(1473,116010826260627),(1474,55616491349509745386070151),(1475,73450914556265487358607560),(1476,819754099772031030),(1477,133605831155925),(1478,927841588460568607),(1479,123709487833241),(1480,29319845722928921377816598),(1481,279807093454708262015361998880),(1482,3514711),(1483,1080949679992610877),(1484,14764630091),(1485,132502896590993),(1486,279803768724178326555694850080),(1487,1058472369826644083),(1488,8486331036855090659496),(1489,1094503917571219669),(1490,118761685926023),(1491,1035927981598785670),(1492,36573843362462369485094944),(1493,15906521293),(1494,123314123386407213708361757),(1495,8671005642625087791238),(1496,1288077325875019807),(1497,7416487435122425118868),(1498,129206576603341),(1499,15436873824),(1500,1121523315976364201),(1501,8560329705974331457736),(1502,927843788423381039),(1503,873796745477308550),(1504,106113543643286),(1505,7674566194725924208775),(1506,1080992019110232231),(1507,8486466157489234174016),(1508,12214255646),(1509,129207381934285),(1510,1117026313418997970),(1511,34155991687204313848217632),(1512,55497419007051623021921723318199173186),(1513,819708462119526417),(1514,8966203116541158547657),(1515,824258249557745814),(1516,74962366992199753001500882),(1517,1094504467595583690),(1518,1040450275608436886),(1519,9150449837458353037343),(1520,103375628089503363965288518),(1521,109413152407687),(1522,14765605011),(1523,132502896558225),(1524,13577366650333038239821),(1525,1932165742687092768),(1526,132506923581645),(1527,100957481266335730660638790),(1528,923349534779777160),(1529,1094478076094881962),(1530,1040455772226904199),(1531,127008761258150),(1532,7121294492848293650486),(1533,136355885252797),(1534,454634856505789179925252620882860688588866),(1535,118211593429015),(1536,1040450275608019079),(1537,972895730502393991),(1538,299615645461932312131952443417),(1539,8117414157133615882380),(1540,4929207435329698817189611755372738),(1541,8560329705972183711912),(1542,73148535414754917602287639),(1543,73450582312183234219262006),(1544,9187505488733838868674),(1545,102266259734699),(1546,8670987640872774353070),(1547,927843781712404511),(1548,869296444452053046),(1549,9187505488733100589209),(1550,11806479192865622130720),(1551,2398324453952576544793),(1552,8929070911221921120426),(1553,3579060207452397232153),(1554,8523422699330978988177),(1555,1035941176475836487),(1556,11745443879),(1557,8966176069101918019757),(1558,65289853522512868277403784),(1559,1288059732078338073),(1560,711654512695975969),(1561,136355885252777),(1562,11843201539279130247199),(1563,7674768860558251925640),(1565,571996609764109550677930729494),(1566,8265082710607321956496),(1567,873796744135131270),(1568,8966135548799832473746),(1569,1121496924475826326),(1570,1026938926433222791),(1571,8486470663288824971398),(1573,133605831139506),(1574,8966135551548611543186),(1576,96722736381154319414001696),(1577,1040432681274695830),(1578,873794544776331398),(1579,16443449524),(1580,8523413684433464967302),(1581,11806208973588706598929),(1583,67707557569739948162424879),(1584,15772278855),(1585,1040455773166624934),(1586,69823804979453883109982342),(1587,12483493912),(1588,68311946525965274389201002),(1589,240186664156269352916145717279),(1590,118761685434515),(1591,279794095952418218034696757270),(1594,616567892894588971334980010152),(1595,15975173134796753993745),(1596,864776896872423488),(1597,1040455769877831815),(1599,7158165463547197513866),(1600,8486511180284925698087),(1601,71032730821583759226257542),(1602,1121528813870399654),(1603,1080969472007086127),(1604,842273747109200022),(1605,842273747377635478),(1606,1080977169931173935),(1607,1094503367748239538),(1608,113260302041135),(1609,127004197232670),(1610,37783396393906147640672288),(1611,1008919576832639023),(1612,12617969311018801094687),(1613,716156463526002742),(1614,12987070831177165439005),(1615,1085496717980573866),(1616,113261375897744),(1617,7305658338148569120903),(1618,8855365002462174257199),(1619,1008893188419747873),(1620,927847086958313519),(1621,8929021365024385925136),(1622,133606300901577),(1623,1026926829993599151),(1624,564559297937638673671957897362),(1625,837768498281513018),(1626,8412526042313250930856),(1627,103916399624367),(1628,56523923687580202316316702),(1630,810742502202261534),(1631,864790096045736000),(1632,1117026313418776754),(1633,72844865005761212821061696),(1634,14497276099),(1635,1116998273120755879),(1636,1008923972597653593),(1637,1094503917571063974),(1638,8486466149785069477952),(1639,1094503917638443174),(1640,102816753819818),(1642,65289410570967669760229511),(1643,837765749569536138),(1644,1080977166776803345),(1645,1008909131539595360),(1646,123705729687702),(1647,100617126535303),(1648,9150287705671201398812),(1649,833266548525547670),(1650,927843787483856943),(1651,73450730012249808406995078),(1652,968374537145409671),(1653,53199082463666751790989448),(1655,127005338452103),(1656,1058470170803527855),(1657,1058448728514551943),(1659,65289927304997658451706002),(1660,127005405601927),(1661,96768768532615),(1662,136905104130220),(1663,8375664084311025746090),(1665,9150593986187708530825),(1666,96722920708922994317451296),(1667,13577348635934797389872),(1668,111225640025577860217970735),(1669,65289410557456870878118033),(1670,1094503917571219657),(1671,113262248116302),(1672,113262180294687),(1673,129204428857483),(1674,1058472916629209118),(1675,15637799081),(1676,16107069552),(1677,255044967790932805512935505942),(1678,819723307741077527),(1679,8855364996965891448886),(1680,7121262966551994310710),(1681,1089959081425444978),(1682,1008892086759727135),(1683,1117026313418735794),(1684,102265185861767),(1685,129207717453969),(1686,927820696397815889),(1687,7600761199081552486428),(1688,13577312604388730609711),(1689,108202698242195238399959087),(1690,31133086873891927057096778),(1691,1035941172315086919),(1692,7084252339176946802713),(1693,9150666051479267508390),(1694,106113476067358),(1695,1117019159747502185),(1696,8707921672960638042284),(1697,58639691477383589835980938),(1698,1062978719843836079),(1699,16643981427),(1700,15772278985),(1701,1080993118353195178),(1702,9150639029324163661929),(1704,56221802931155386057760826),(1705,1058472370632253579),(1707,255044967790932804960025493521),(1708,131954348261472),(1710,9150679559526753444023),(1711,8412728726839155613899),(1712,102264380407942),(1713,68917073748281861346967709),(1714,124806650757288),(1715,8412557571359201657000),(1716,10604142622),(1717,13872496542763753201720),(1718,8855301948225745174700),(1719,133605160050823),(1720,9150593952648576835612),(1721,1094477526137757831),(1722,68915671629080378624761991),(1723,8412710711340798935190),(1724,7933059332227003179143),(1725,8928926761944420720733),(1726,16107651184),(1727,1094503367077175502),(1728,1040432681274720431),(1729,15503441950),(1730,133051511185438),(1731,4929207435027467398315301236441282),(1733,11142342363015744405542),(1734,73450914556265487559999694),(1735,1035941174596911151),(1737,8486430115490425069607),(1738,15704998003),(1739,11677589535),(1740,1008905284121591904),(1741,1094503917571096749),(1742,7896044219949998620695),(1743,55617266144289887205113992),(1744,133605092892873),(1746,11437373169657520111647),(1747,65289927305004256930644102),(1748,594274090083935937877033230476),(1749,15705309280),(1750,8486213926217247629345),(1751,129205167055017),(1752,1094498966815842487),(1753,614090803558139176332473483398),(1754,127007485648977),(1755,11806425149670160719904),(1756,16644989123),(1757,9150679554580494622898),(1758,1099011913835569335),(1759,133053390503966),(1761,702640713217089569),(1762,68623707732133345900019043124610875426),(1763,13872514559909699452984),(1764,16108044400),(1765,113643491624268673533354039),(1766,8154420235271450837128),(1767,13208332681419566997542),(1768,136351925076083),(1769,9150512907648506642489),(1770,74960116241692341310070841),(1771,65289853400915678606860424),(1772,702640712008982556),(1773,9150593984536695742522),(1774,62871669612204502599942280),(1775,63173938086708093874684044),(1776,65288783422209257534333078),(1777,8486344547104015343750),(1778,601709589665870994047223005378),(1779,1026919682966642856),(1780,6862891410292029530143),(1781,1053944579467083944),(1782,68008940267284168001929247),(1783,133603750527158),(1784,1053921484755820575),(1785,128656686399566),(1786,931005871798895159290219675704),(1787,136355146842232),(1788,128655343992862),(1789,128657894359136),(1790,65288156192370657376403591),(1791,15704998013),(1792,12483125306),(1793,1523819),(1794,1008893188419584033),(1795,128655344189494),(1796,15704768542),(1797,71633024244758429632692294),(1798,1288082821822521366),(1799,133051443986462),(1800,102266662387880),(1801,1982523),(1802,1982650),(1803,86869740740625),(1804,86871083286607),(1805,72544220114972977222901898),(1806,9150593986187239162008),(1807,35893496777464856437546181538536816774),(1808,72542633411202530060918817),(1809,117570950840354147607502871),(1810,711652310518341665),(1811,1080993116742566029),(1812,15772459210),(1813,534854175943384603354314457224),(1814,711654513232846881),(1816,594282250406942255376722182282),(1819,1116978477548707933),(1820,1080949679992873053),(1822,8634085138376321482785),(1823,927847080649941023),(1824,131957100331120),(1825,864776898683871263),(1826,8929151952371149709393),(1827,102265051389980),(1828,1589818499365330969),(1829,12953026672),(1830,106113476198430),(1831,16643981371),(1832,69521167673662056447795350),(1833,1917114),(1834,16644522104),(1835,1117026313419038930),(1836,13825065019),(1837,13825949774),(1838,571996609764109550677863374870),(1839,878307482668359705),(1840,98967590600819),(1841,292766964819157017),(1843,1008911880251736097),(1844,8855364983771751915550),(1845,11806425149670160793647),(1846,886434587192676242981432901662),(1847,96723215973969593341706272),(1849,129206509035655),(1850,7121285482350571135129),(1851,7158178969948368552070),(1852,8264961087019841667105),(1853,8412557572458780418217),(1854,11812552750),(1855,1089966774986334239),(1856,113262785183791),(1857,136905438937200),(1858,16241279004),(1859,7932816108158230544408),(1860,1090000316399501390),(1861,1932097572362125344),(1862,133057081180274),(1863,65289410679054060817121415),(1864,96718677764131256539545629),(1865,1080993118353596627),(1867,129207180583113),(1868,74961887183172657987985472),(1869,15680277460337350688838),(1870,8671005645374336917638),(1871,1040455772025577647),(1872,7932964730244871307328),(1873,11677589521),(1874,1400667868462891030),(1875,1058448728245526559),(1876,9187505471138766872729),(1877,8929070911222122463402),(1878,1288077326546100249),(1879,7600761162795520892959),(1880,96722736381093845670412320),(1881,87421443170337),(1882,1080969475833340078),(1883,69823103931114340545085578),(1884,34154552728566677006180377),(1886,12987016787981637378080),(1887,1932097572630560800),(1888,91267048939569),(1890,15436562534),(1891,12618009843414642122777),(1892,126458200187019),(1893,1094484123408851079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec53fcb3b1141 0x3b1461387869513 0x1574710855a8f0f 0x231c0bd87ac953b) (w 0x189a0bec17d0ff2 0x19941194acf9d26 0x15743d4819b0fc2 0x840b0855f167a)) (q (w 0x5360a6811c8337 0x61427d8a9d1185 0x66c0a68c67167a 0x2b3c2b684bd0e6e) (w 0x1a1c342834b0aa6 0xefc1de86830a72 0x3b14208840d0b4a 0x100c7298409166e))) (q (q (w 0x16fc70a8cad0042 0x66e09b8c7e829b 0xd2e4a18665115d 0x3b120a6c6530299) (w 0x394c2b685730b26 0xe4c0c285b68807 0x145c4b1440d98ce 0xf2c4c88c270042)) (q (w 0x7a25ece531c2a 0x1e12567ca63174e 0x2bae0ba8ae9824a 0x9bc1c686770c09) (w 0x10544b9856d0b32 0x29a44ba8a9312d6 0x1d0c39b873d0df6 0x228c2348aeb092e)))) (q (q (q (w 0x394c29c88bd116e 0x1e1417a815a95e7 0x16641378125071e 0x25ac20a89730ada) (w 0x1bec4e58a6912ea 0x2bac24b87430e6e 0x2bcc332895b11aa 0x2cf217ace530a72)) (q (w 0x319c2068ec7149e 0x18b461f80a11766 0x84213852f0722 0xf742b98b2907c2) (w 0x154c17a8ec51322 0x385434386851516 0xedc72986830a72 0x12f41e083bf077a))) (q (q (w 0x35f2050ce5b029a 0x2a2c0108a7b08d2 0x149c290851718ce 0x12f434185390142) (w 0x2ba2050ce5b029a 0x1cdc52184dd018e 0x145c54e8c670042 0x31e00e84f10a4e)) (q (w 0x15b43118b470b31 0x25d44b5841512e6 0x2bac2af873714d2 0x19944ad88d508d2) (w 0x1a0c29c8e1515e6 0x2de217ac01d1ca6 0x2ca45fa860b084e 0x197c17a8ec50ae6))))) (q (q (q (q (w 0x38545458553018e 0xedc72986830a72 0x53425e83bf077a 0x35240508a7f1cb6) (w 0x1772050ce530d0a 0xb342fb819b03ea 0x2f1405581d1039e 0x134432f862b0b8e)) (q (w 0x1ca42b983c9094e 0x10844b983af0b06 0x5362208bb4818f 0x25b410740c7818e) (w 0xebc2c180c70337 0x1a0c70a842112e6 0x156a063c0a11ca6 0x321c50f41a5834a))) (q (q (w 0xb5434c41f591aa 0x1c40a180950d22 0xd2c3c2815b00da 0x1994404886311f2) (w 0x4cc2ba8390812b 0x29fc5388d428287 0x50e0a18c670636 0x1abc689838b012a)) (q (w 0x1d0c3dd86fb1396 0xa0414a82930522 0x1dcc50f801f092e 0x1a1c46a81f502fe) (w 0x23ec4a287291012 0x394c29c8e150cca 0x1a0c6be84690142 0x2560638e5b1516)))) (q (q (q (w 0x7c3d08d130285 0xe34748876b0502 0x394c70a86871146 0x11a445e88a71afa) (w 0x125c3a186fb0fda 0x1a1c45141439afa 0x22f40a18b5503eb 0x125c3a186fb0fda)) (q (w 0x1dcc0fa41439afa 0x388c37341438286 0x2d6a16ac3150d32 0x841198d9d184e) (w 0x299c1c88273138e 0x344c16a8a7f19be 0xa041498291003e 0x1dcc1c680750716))) (q (q (w 0x50c3c286871146 0x385424b87430df6 0x35f4234834b1ca6 0x20e44538e5b1516) (w 0x5fc0fa4143914a 0x22c439487ed0286 0x2a2c0638095114e 0x25605086830a72)) (q (w 0x31e47d8665114d 0x125c2af870d121d 0x1dcc1c586f91422 0x14e434388d502fe) (w 0x20243418d7d1ca6 0x2541898a8b0e52 0x50e4a280c71636 0x50a0fac34518cd)))))) (q (q (q (q (q (w 0x2bac46a41438cca 0x319a119ca8b0d0e 0x1a5c53f80c1067a 0x1b9c0368071019a) (w 0xa4c0e3869915d2 0xe2c1c7835f06c2 0x199443188f90696 0x1d0c37d84690626)) (q (w 0x35f41198209092e 0x14e42a98a8b0cca 0x2841df83bd0d06 0x82036ce5b0286) (w 0x1c61e58c2712c6 0x50c6a4868500d9 0x2d54451406d9ca6 0x2863a186870df6))) (q (q (w 0x14e4258845f0abe 0x2a2c03688bd1ca6 0x125a060c0950626 0x1fb40608e5b0142) (w 0x1a0c6be8539024a 0xc4c545806d117a 0x7d445140c1812a 0x50e0bf8179019b)) (q (w 0x3040a181250fd9 0x30604a8a8b00da 0x3360ba816f0199 0x396c05f84690dcd) (w 0x145c25483d71aee 0x1a0c6be85391c2a 0x2540608785019a 0x31c394854d1516)))) (q (q (q (w 0x2cf20a1c06d1162 0x319c0a180211c92 0x3045458785019a 0x7d60368539012a) (w 0x125c2af870d1151 0x8ce4e5815a8413 0x8406889a10411 0x1e140668e530286)) (q (w 0x1a0c6be80c11516 0xcf453f806d0a72 0x8220a1c09503ea 0x3340a187ed0142) (w 0x25418980c10f0a 0x35f472985391516 0x1a1403688bd0d06 0x2562fd827a80db))) (q (q (w 0x3842050c469116d 0x3060ec81d303ae 0x2d1406681750b6d 0xd1419e8a7f01a2) (w 0x38143b687ba819b 0x1db43d0414391aa 0x50c33288a30fda 0x2a2c0b4817502e6)) (q (w 0x2b5c613414382b2 0x1cdc52184d90796 0x4fa0face530ac2 0x117c226805d00aa) (w 0x564066814303ea 0x17cc70a8d9b1516 0x1b429b849b17ca 0x1ea202ace53083a))))) (q (q (q (q (w 0x113402d825b05a6 0x17cc20e845f176a 0xf2c22e8c26819b 0x1cdc75985608287) (w 0x3340a184d91486 0x1543c281370396 0x1b429b8be50936 0x2a2c28d802109e2)) (q (w 0x107470a8d9b0a4a 0x394c06080c71836 0x16c423481f480ab 0x396c16986871afa) (w 0x4b46a9823d026e 0x1b429b849b0042 0x394c70a81c3083a 0xa7c4f340cd9c22))) (q (q (w 0x1e1c2d28227195e 0x58438289df0ae2 0x1cdc5f785610e2a 0x21fc3978a43142e) (w 0x3047018e5b184e 0xcc0f68ec51516 0x277c65789e68287 0x15842d28161044e)) (q (w 0x290c4d887370806 0x17641e584d90e5e 0x12c44c2844308ba 0x2a2c06086190286) (w 0x14dc24d83470856 0x38540e1806d083a 0x50e01981ed1ca6 0x11a40e1c6831af9)))) (q (q (q (w 0x7d622f84b11cb6 0x31c06681c90286 0x2f947088a8b0042 0x3360368e53083a) (w 0x298c0b08125156d 0x11a452187370ac2 0x3b145da8e5b10fe 0x84002824115f2)) (q (w 0x50e00f8e53083a 0x72409b84b114c5 0x38543418d7d0286 0x126c5f28347018e) (w 0x1b4729841d0a6e 0x17747294143803e 0x50c22182099826 0x13c402a8e11019a))) (q (q (w 0x10742928a8b0a36 0x394c06080c71836 0x14ec4ce88d480ab 0x16a42ba87030f0a) (w 0x2fbc6be84950e2a 0x1a1c50b87370d06 0x6943978a430746 0x309c3c3887f0dba)) (q (w 0x2a2c1a58e031cb6 0x2c72066cec508be 0x261422e802d0d0e 0x126c0e080cd0f3a) (w 0x31c036853717ca 0x2f6c0e8842b0182 0x8f42ec856d1c2a 0x75422182090bba))))))) (q (q (q (q (q (q (w 0x2022066ce53083a 0x14f429d88d515d6 0x15c43c385a917a2 0x2fbc1d187150e0a) (w 0x11a437f8ebd034a 0x1cdc34386831afa 0x21fc3978a43142e 0x380c30c8ec5184e)) (q (w 0x126c70a842b0696 0x1b4729841d0a6e 0x19645c341439cb6 0x149454585270286) (w 0x13c428d80211c2a 0x394c06080c71836 0x107402a80cd08b2 0x147c2928c1b0042))) (q (q (w 0x3040638e530a36 0x2e6443f405589e2 0x363476240cd8dfe 0x1cdc5348a43019a) (w 0x1b470a8e5b1d7a 0x196426b84f11ca6 0x2a2c20686831afa 0x50e02a86850d0e)) (q (w 0x50c74b85590a55 0x135c02a8e530d0a 0x26f420e8c1080ab 0x1b470a80550042) (w 0x15606080c71ca6 0x30fc05281c10c59 0x12a45d2842709d2 0x2a2400f4143937a)))) (q (q (q (w 0x2bec32b827f0612 0x104c22f84530e3a 0x15b420a81430042 0xac02a80710bae) (w 0x109c0e080290046 0x30420e80c70792 0x15cc762862b0c72 0x108472d806d1c2a)) (q (w 0x385431586531ca6 0xd40a3811a834b 0x3b1c6338e8f028f 0x29fc37f871d147a) (w 0x1a1432b830b1516 0x396c20a81430042 0x3b1421381c100da 0x154210857300e2))) (q (q (w 0x18ac31c83c90c76 0x394c20e80c71c2a 0x6960e181a50182 0x70e633840d0b69) (w 0x35f4545833d08d2 0x1a0c34386850ea2 0x1540a180210cbe 0x105470a806d018e)) (q (w 0x82672984211cb6 0x1a146be896b1515 0x108472d84150d06 0x100c3aa8a191ca6) (w 0x69431182090b4a 0x15470a857300e2 0x70a0d2ce530842 0x394c2108e5b082a))))) (q (q (q (q (w 0xcf40a341c39516 0x12f20a3c40b01be 0x50c0108c270b7e 0x1b472980c700aa) (w 0x11a40e142099c2a 0x1a0c3428d7d1516 0x6fc00e81470412 0x18b462083c90c76)) (q (w 0x3040d287390c4e 0x31c02a81430042 0x396c213841d1c2a 0x51e0368e530842) (w 0x319c3c186851515 0x1e1406381430042 0x29642b980710266 0x394c210806d028e))) (q (q (w 0x271a0d2ce1500aa 0x38540a381a5067a 0x394c2108ace834b 0x29642b985d7034a) (w 0x38540a380070266 0x263a0a3c5351ca6 0x199440441a580ce 0x2d62104c7ed0387)) (q (w 0x126c10484d902f2 0x308c3c28537024a 0x8454581f509f6 0x394c06380550286) (w 0x319c0a38e1500da 0x7ec0de41f58d0a 0x2ca456a8c150b46 0x15cc4c885b915f2)))) (q (q (q (w 0x9cc22e807084e7 0xf2c0a3807197ca 0x394c063805503ea 0x1c20face1500da) (w 0x394c06380550796 0x1c60a38e1500da 0xa4600f896712fd 0xad4149cd170cbd)) (q (w 0xa444e08cd71d52 0x8a4343831114fe 0x17742b686210c4a 0x2714219898f0bb2) (w 0xe4422c802d0056 0x1c40fa80c11afa 0x50c764845d1d8a 0x129c72980c700aa))) (q (q (w 0x51c0368be50a6e 0x73470842919c2a 0xa443ce84b085ab 0x14dc25380c70182) (w 0x394c70a806d028e 0x9cc2f38eb68523 0x3854148857315f2 0x51c5f280c71ca6)) (q (w 0xb84314429180da 0xac08c8e110c76 0x6f475481ab004e 0x2be41398ad50d4a) (w 0x394c70a85731b36 0x7d402a80c1018e 0x6ae036814717ca 0x1764139c25d19f9)))))) (q (q (q (q (q (w 0x1540a183eb077a 0x1b40a38e53018e 0xbd60d582911c2a 0x38442e3863b0cbd) (w 0x263a1afc0551c2a 0x328c3c2806715da 0x112c1af81ed0066 0x3aa41de844317da)) (q (w 0x1764352825d04e6 0x7d472980c105ea 0x6ac1488e5b028e 0xd1c149824083db) (w 0x9760fa8055039e 0x28645e883a312d5 0xfcc3aa842f09e6 0x35f423484030f0e))) (q (q (w 0x1a0c54585a50b8e 0xd2c70186850cbe 0x31c02a81430042 0x396c24d80711ca6) (w 0x18842b681ab0522 0x385403681470a6e 0xc40c7808684e7 0x7c5318069131e)) (q (w 0x3aa46f3823104b6 0x188412e82730682 0x385472980c103da 0x1b40a3853703ea) (w 0x4520f6c2911cb6 0x2f420c7c031031e 0x8c6229842d0746 0x13dc279846b0abe)))) (q (q (q (w 0x263c3428a8b02fa 0x1e1409280bd031e 0x136426f80bf01a2 0x380c50c8b951422) (w 0x1540a180210696 0x2f940388e53018e 0x51c29b84a70936 0xa4472d8e1500da)) (q (w 0xcf453f83450682 0x25400f418f83ea 0x29fc0c7875510f6 0x9cc1a0833d1c22) (w 0x31c02a81430042 0xa4472d81f51ca6 0x51c2b681ab1d8a 0x382a04ace1500da))) (q (q (w 0x2a2c2d285dd08d2 0xd1c6be86850cbe 0x15b431080950d06 0x7d402a8e531c2a) (w 0x1b40a3853700e2 0x6ac76282911cb6 0x51c72981ed0bbe 0x7240e582d480e3)) (q (w 0x51c5f280c700e2 0x9cc2ef407180da 0x12c0fa8e530682 0x394a04ac14700e2) (w 0x51c038804b0bbe 0x7c2fd8278831f 0x9cc19e820314c6 0x30404a800f031e))))) (q (q (q (q (w 0x6ac14881f51ca6 0x1c40258137000a 0xc2470f4095828e 0x189432f821b044a) (w 0x2f42ef83470c42 0x4dc025809503a2 0x129c0388005025a 0x1540a1853717ca)) (q (w 0x38540368e53018e 0x21fa02ac1f5028e 0x163a036cebd149e 0x1c62ae856108ca) (w 0x2563df832b1059 0x820a2c3f90289 0x51e27884f91ade 0x63e14c829f1979))) (q (q (w 0x6ae34683950605 0x4bc3f38e2d1a79 0xe7419f8cb883db 0xdcc1ba8cbc83eb) (w 0x6ae15181ab03ea 0x20a20facadd1c11 0xb046c2421b8d12 0x20bc70489dd06b6)) (q (w 0x9760c7835104da 0x1cd424382691785 0x2b4253813d14be 0x1984415862b0a6a) (w 0x382441788191046 0x63c12e82df05da 0x6ac73381f5054e 0x4bc0c7c16103da)))) (q (q (q (w 0x7b601884168357 0xb242568a8f191d 0xf3c0688b2083eb 0x46c173811484bb) (w 0xab401d808e84e7 0x9e615b80188077 0xa463f981671181 0xa4e44481710f3d)) (q (w 0xb561e58869178d 0x20a44168a731cd9 0x20a40b3880285eb 0x191c0b386e086bf) (w 0x20b427f87be86c3 0x1fac00e87ee87af 0x230a1f0c3210656 0x1b8c1c743f38cb6))) (q (q (w 0x267427b8bac87f3 0x1c67344038abe 0xf861f087bc8817 0x10363e882c10031) (w 0x82e109820b0b29 0x34ea109c57314b1 0x143c274442b8bfa 0x2e2c6d3442d8946)) (q (w 0xeee25183bb10be 0x1ef43e9817f0f91 0x110e0bb87f8885f 0x11362ac8e970791) (w 0x204224ac37317e5 0x34341e442938526 0x110429b44bd9746 0x36842548493187a)))))))) (q (q (q (q (q (q (q (w 0x131c59c85dc8927 0x233428bc4a70842 0x183433286631146 0x2304464879d11aa) (w 0x145c46845219186 0x145e33286611146 0x9f40fb81f91d31 0x1d0c4e58bb11112)) (q (w 0x149646984f90ac2 0x185422f881513ce 0x149e3418689118e 0x20fa295c02d0d25) (w 0x2c0c3e4811f13be 0x231c0b0817d0306 0x1c3c293453b8f46 0x1cfc11d83388a4f))) (q (q (w 0x1a243878b9b102a 0x1c3c40a85250a4e 0x1a24463861508be 0x128458245258d06) (w 0x4ec451452784fa 0x149c46a883f0cca 0x149446286151606 0x149e46088c9091a)) (q (w 0x23422c7cadb1665 0x1a2429386610926 0x124e29288c511aa 0x26245598cc31111) (w 0x234c28485610e76 0x149e34488c70d06 0x149c318852111a1 0x117c41f84a50f92)))) (q (q (q (w 0x1a0c22788d511a6 0x2304464879d1af2 0x185429288c50926 0x279a249c6151606) (w 0x3a840af45218a76 0x4b441f45279606 0x399c17f84a50b1e 0x148424684890a4e)) (q (w 0x1494462849302c2 0x185434488c11192 0x124e0188dfc8913 0x183433185171199) (w 0x2304464879d11aa 0x145e244801f13f6 0x145c242870f1951 0x2592244c489003e))) (q (q (w 0x643e8840d12e2 0x2a3456e86f304fa 0x199c21088cc8a2f 0x148622e801d11a2) (w 0x2332292c4b10fa1 0x234424286670962 0x15dc2334527803a 0x14843e883e70a4e)) (q (w 0x228a233c01d107e 0x74227837b0cd6 0x149e00e870e8a43 0x34a425387291369) (w 0x148446685270a77 0x2304464847f138a 0x113c00e883f06f6 0xdec0f584670962))))) (q (q (q (q (w 0x119e00e8467089e 0x1cfa290c3bf0a75 0x4e43684527803a 0x1e8c41f89cf003e) (w 0x119e00e84670a4e 0x1f4229dc44f06f5 0x113c293846706f6 0xac64485de88cf)) (q (w 0x21f456b8577005a 0x1f44227837b0842 0x2db2293c44f06f6 0x13e426c458f8626) (w 0x5843b189e68b63 0x5b441645b5803a 0x9a42ec45b98fbe 0x149c02a426982aa))) (q (q (w 0x15e656b85788b7f 0x113c3e8837b1ca5 0x2b5c2c7838a8b8f 0x157c3b987430df6) (w 0x129c4da85390a96 0x149c2338a8b1c2a 0x16d4714879d13ca 0x108422c845f090a)) (q (w 0x2c00380050082 0x2b9c00f40418b8e 0x641638e5288cf 0x3c458a458f8fa2) (w 0x16fc4bb868e8b6b 0x17ce2c78041003a 0x17cc25386e50d1d 0x16fc00e85271c2a)))) (q (q (q (w 0x38a2020c58f0082 0x163c02085f38842 0x17f623d81bc8083 0x17f230ac80f0bbd) (w 0x108409e86150276 0x14ee020853b0fa2 0x114418545fd9c2a 0x114602a84af0c56)) (q (w 0x17f416480190a76 0x12bc6dc81bc895f 0x14ec02a80410bfa 0x20ec3358c68895f) (w 0x114400c46158382 0x14ec25786150592 0x114629d8e150082 0x2c7a257caf91aa5))) (q (q (w 0x7c2578df904ea 0x14dc4d984a70096 0x4429d8137137a 0x14c431b42758846) (w 0x179c2b984591aa6 0x114421182750b8e 0x17646f544af8bfa 0x160c0e981d70b0e)) (q (w 0x14ec21184af03b2 0x10944db445188a2 0x109402785dc895f 0x14ec0208d60809f) (w 0x354a020c451014a 0x2a2a298c5e70ae6 0x117c51285fd8dce 0x4b43c287e7163e)))))) (q (q (q (q (q (w 0x14e429880ef01c6 0x2fc29d801d04ea 0x442108e2908a2 0x171c29d8e150082) (w 0x9d60028de28083 0x232441181670ff9 0x14c60b3874888a3 0x2c0188261011d)) (q (w 0x14c441f42618906 0xd844e384908a63 0x399c34287e70626 0x7c1408aae86c3) (w 0xe2c682838f0ee6 0x202416387108923 0x4f405287488a77 0xb1429d830b0052))) (q (q (w 0x116c3fa453b8412 0x15d44ed87488b8f 0x399c0c2817d085e 0x4ec3f6462182c2) (w 0x1c42316c1c30c47 0x1fd2318c8090952 0x200c22f84691542 0x7441778c748c77)) (q (w 0x33ba32bc4c9017a 0x27343f6465b8476 0x2a6c3fa466783f6 0x1a46401845f08d2) (w 0x117434bc663140d 0x1b463fa88090d5f 0x198c40086671d45 0x15d448846e38f2e)))) (q (q (q (w 0x1fe41fc831b0f7a 0x1d243f588090d0a 0x200c146853b0c5a 0x1c0e34387ef0d06) (w 0x399c0c28575085d 0x1c3e33188008e0b 0x1c14381801f0cce 0x1fe434886d10dc6)) (q (w 0x1fbc40486830d0a 0x70c31687490d0e 0x157c3318bfc8ccf 0x290c50b873708a6) (w 0x13cc06884df0e5e 0x15d403687e309ee 0x20243f887fb0e0a 0x1ef424d862d0e92))) (q (q (w 0x200c23483cf0f22 0x1fac34387ef0d06 0x1fdc34287f90a76 0x4e43f1406d8c62) (w 0x1b43cb80670da3 0x1fd2036c1c30fda 0x1ffc03686af8d5e 0x1162036c8090cce)) (q (w 0x117c23487f5140e 0x1a0c40186850ff2 0xf9c1ed86568ccf 0x1c0c3de87f50232) (w 0x273400f86670f22 0x1fe438286631002 0x1fb43f588090d0a 0x18c43fb853b0386))))) (q (q (q (q (w 0xb4013802b0796 0x1fbc316874900da 0x6ba1edc6830d0e 0x1e443de811b0272) (w 0xac01383db0092 0x1fe4341806d0796 0x1fac34387ef0d0a 0x1d240e187ed0a76)) (q (w 0x1b631887f70c5a 0x1fd21edc70502f9 0x3af4400845f0962 0x290c39b86630ac2) (w 0x1a0c40183cb09b2 0x1fbc3a483db1012 0x126c34286870ff2 0x18c403684f10fee))) (q (q (w 0x16343fa46578c5a 0x1a143fc87fd08d2 0x1b42333c6831006 0x158439b8a431932) (w 0x13c426186570cce 0x126c31887f700da 0x14ec0e187ed0fd6 0x1fbc316874907b6)) (q (w 0x1b634286870ff2 0xe3c17d81dd1d81 0x1ef43fb831b0196 0x1a0c401851f0a1a) (w 0x1d241ed853b0fd6 0x1a1c3fc87ef0c5a 0x10ec2a944c38d0a 0x33643d80cd003e)))) (q (q (q (w 0x2fc3de8adf003d 0x84277851b15de 0x15b415b87ff019a 0x2004313862b0f72) (w 0x1fd43308663100a 0x290c4ba84c30b1a 0x1cdc37d86ed14d2 0x13c432a85610e86)) (q (w 0x202434188030ffa 0x14ec0e187ed0fd6 0x1fbc316874907b6 0x1b434286870ff2) (w 0x10ec6cb87e2819b 0x105429b81390aa6 0x200c34287f90dfe 0x202433188010d06))) (q (q (w 0x264432987b88877 0x2014400843b0ffe 0x10ee40486610cc6 0x130e09c8bb10fc5) (w 0xf3c54a867513f9 0x16945e287ff1d82 0x1ce432f87b90ada 0x1fbc1ed83bf0c72)) (q (w 0x201434286870ff2 0x200c33188010cc2 0x1d245d287f70d06 0x1436404806d0c5a) (w 0x1c8c261c9cb0985 0x14ec3f5850d0876 0x1fbc1ed81c30fda 0x1fdc34286870ff2))))))) (q (q (q (q (q (q (w 0x18b43a480cd174a 0x33640486af00da 0x143405e87130e21 0x9c015806d0232) (w 0x3b041fc831b0f7a 0x1d241ed80cd005a 0x1fb431686831006 0x202434287f90386)) (q (w 0x1a1c3f7853b0fd6 0x198466788048877 0x1964200851b07d6 0xc6c3de844f0876) (w 0x3b04331880107f2 0x1d241ed80cd005a 0x1fe431686831006 0x14ec3f588090d0a))) (q (q (w 0x4621f5c6870fde 0x14dc2588a8712da 0x19844028a070e26 0xc6c3de83eb0fea) (w 0x3b04331880107f2 0x334016802b004e 0x1a0c40187f30ffa 0x70c3f687eb1012)) (q (w 0x18b43a483db0a76 0x1a1434387f90fde 0x1a5c22c406d80da 0x1b422f84690fea) (w 0x1a0c40186850ff2 0x4f4104406d9012 0x7c54087ec819b 0xa041468e7c8387)))) (q (q (q (w 0x1b6066806c87d7 0x41404385fb0e1d 0xd1c0af800f008a 0x6140be842f0682) (w 0x1fe43fe81611cce 0x1a1c3f788090d0a 0x30740e1434180da 0x2024341838f1a0a)) (q (w 0x1b418986870fde 0x157c4b787f48387 0xd1e37c8a11092e 0x1a143fc83410386) (w 0x12420e1c6831006 0x200c34287f9068e 0xc4c34387ef0d06 0x1bcc0be434180da))) (q (q (w 0xd0634386850682 0x6221dce7b0b81 0x1b466882dd0476 0x12441a0843a8923) (w 0xa121a0c06d0ffa 0x27643fa86f91422 0xc4c34287f9173a 0x7c34387ef00da)) (q (w 0xa1634188030682 0x1a1414281311ccd 0x25bc1fc42858d0e 0x1d241ed8b9d0fea) (w 0x202434287f9050a 0x1fbc146806d0626 0x70c1a0801f0d0e 0xe2a142c6831006))))) (q (q (q (q (w 0x200c34287f9068e 0x1dcc03683130d06 0x188414286870fde 0x1fbc34287f90386) (w 0x4dc3a441c38d0e 0x1fbc73383db050b 0x1a143fc8be50d0e 0x8221a0c1c30a72)) (q (w 0x1b343fa43478272 0xcc419d85bf0012 0x1f8c3a4806d0ffa 0x14e45f28347027e) (w 0xb443fb450d8386 0x20141c589bd0de2 0x14343f586610cf2 0x1fbc40483470fc6))) (q (q (w 0x14e403683130d0e 0xfe20e1c3410386 0x70c3cb8049052a 0x1a143fc8341019a) (w 0x1fbc40486831006 0x12603683130d0e 0x12602486971011 0x7c24886f30875)) (q (w 0x124033879700ea 0x4e43f1806d0ffa 0x74458540498412 0x70e5d2802080db) (w 0x7ec13e86130b3d 0x193c26187808683 0xf6c44287eb0c8e 0x33452c87490fde)))) (q (q (q (w 0x1a243fc84f90d16 0x20247238049100e 0x16441e588908877 0x27c426c8dcb03ba) (w 0x1bd45188a431312 0x13e434587ef0de2 0x12440386890ff2 0x16441fb82108923)) (q (w 0x26244f884d91b96 0x1cdc39d86ed1486 0xdbc33e855d0e86 0x191c248838b071e) (w 0x126c10488850fd6 0x18d43148627056e 0x1f9427c843b0c5e 0x20242fc8049100e))) (q (q (w 0x1d243f787f907b6 0x1a2434580cd14b2 0xfde72b8ba48423 0x29643a4843b8952) (w 0x8440108049019a 0x34242f686068423 0x16544ba87670cca 0x1afc37e87610ae2)) (q (w 0xa3433582490d32 0x169c15f801f0b82 0x1ffc18581dd03ee 0x37c2f5830f0fda) (w 0xca43238d73134e 0x1fec18983e1064a 0x186402488070fca 0x200c0668a590e92)))))) (q (q (q (q (q (w 0x51c32842498422 0x200c02488070b4e 0xe2c37a89890422 0x29643a487f907b6) (w 0xc961248385019a 0x35c427c89e10041 0x1ffc348856109e2 0xe2c37c8a11064a)) (q (w 0x12440387f907b6 0x8440668a590e92 0x168a192c249070a 0xfdc60083e910e2) (w 0x12460148c7a8653 0x81c326805f0c05 0x167c69d8ec10b4a 0x12440387f10fca))) (q (q (w 0x2a4c37a89891006 0x36943f5405f8dee 0x1f8c02f81dd03fa 0x13fc27e87bd19ba) (w 0x201c27883290fee 0x124440482110092 0x28c40668a590e92 0x2bd42ce405f8de2)) (q (w 0x81e0248807005a 0x17c1038af50b3d 0x12440386f51312 0x17e0668a590e92) (w 0x3b0414681fb0fd1 0x29643a4805f0712 0x9241088803019a 0x96c6754207864a)))) (q (q (q (w 0xa541f58797010e 0xe2c1c481610502 0x22143f5425b819a 0x96c37a84470412) (w 0x29643a481dd004a 0x200c2d38249019a 0x201c10387ff0422 0xa0452d43258092)) (q (w 0x26468387e90653 0x221431a866f0fd6 0x198c1048d6b1002 0x25d44c48a930cca) (w 0x1bc437a86f71462 0x33452c87490c32 0x84440185a71012 0xe2204cc049100e))) (q (q (w 0x1ffc19280991d82 0x9241088803040e 0x81e14a8bce8133 0x1d2402488850ee5) (w 0x92604c80cd14b2 0x1c3a0fdc1fb0b65 0x7146834325939a 0x1da433186771002)) (q (w 0x20244018049100e 0x111c0ee832487d7 0x7ec3ff85a707d6 0x9243f588090ee6) (w 0x29643a48049100e 0x2641088803019a 0x1da433b8d068493 0x22143f581e5088e))))) (q (q (q (q (w 0x29643a488090ee6 0x7c1468099019a 0x84440185a70492 0xc3a04cc049100e) (w 0x34ea1f5c1fd0856 0x3302111c59f0446 0x18a2215c223198e 0x46405e872d05de)) (q (w 0x16943fb89810f7a 0x20c42ce83bf1802 0x774012802d1372 0x10ac3f588070ffa) (w 0x2643ff849107d6 0x29643a48211070a 0x1e5a05ec049019a 0x27641c3816119d6))) (q (q (w 0x1e043be86fb1526 0x46c0b089d8888f 0x13fc3fc87bd00be 0x111c3288dcb09e2) (w 0x73c11087f50fee 0x9c1f383e90b4a 0x2f42d1859f1a76 0xfac3f586470856)) (q (w 0x7c04c87ff0922 0x12440383850492 0x200c0668a590e92 0xd64166405f8422) (w 0x7440e78d271a96 0x1fbc00e802d1a76 0x33452c874900be 0x2f3204cc2110092)))) (q (q (q (w 0xef41df8b290a6a 0x198c40080991372 0x12410888090ffa 0x7944e687e88133) (w 0x198c2cb88010412 0x2f6404872f1362 0x3443de8bc10fc5 0x201c27c84dd1d8e)) (q (w 0x1fe4024801d0fd6 0x10ec01042498d1a 0x1fac05e824907d7 0x169c02f87ef003a) (w 0x84440180990ffe 0xb41e58049100e 0x33452c87490056 0x1ef471689988493))) (q (q (w 0x201c31d80e107c2 0x171a215c8030092 0x137221dc45f08d2 0x2b5c3fa83cf017a) (w 0x2024331880109f2 0x2f602488070b4e 0x2f401080ed0855 0xbe401802f017e)) (q (w 0x19c433a898d133d 0x200c3ff85a70ba6 0x2f6024880709f2 0x1a343fc842b9012) (w 0x264124843b07d6 0x33452c87490092 0x1a343fc82111006 0x13ba02fc05f0fde))))))))) (q (q (q (q (q (q (q (q (w 0x340a04cc0230952 0x139406b83d5099a 0x2643a484ad0816 0x15540668049089e) (w 0x199431142118d5e 0x92606680270e92 0x8942e542118422 0x84440442258822)) (q (w 0x86407c82028423 0x9c04c4203804a 0xfae2b9870e8133 0x84602f88090422) (w 0xfa124c2491011 0x145428583d51866 0x12b412484e509de 0x1fe406680490e92))) (q (q (w 0xad201fc0990422 0x335c13e89ed043e 0xf3c3f487f5064a 0x2ae42ca81e703ca) (w 0x3343f586471d82 0x169c404868d0fde 0x9411285a10ffe 0x201c3448803004e)) (q (w 0x2cac10440998092 0x17c2b680990423 0x8c012803f0fee 0x8942d0842a8133) (w 0x9401385f90876 0x191a124c0490fee 0xc960248313061e 0xf5601280230421)))) (q (q (q (w 0x29da208c9cd0411 0x25d450887771b8e 0x2b5c3fa887b0eaa 0xf543f584110fd2) (w 0x13e4013858b0ef6 0x202402488070fee 0x1a2c3f7832507b6 0x2643fc82491006)) (q (w 0x8c02f856d007e 0xfac3ff403f804a 0xfe02f8809007e 0x1bec37683d3071d) (w 0xfc31687488133 0x4ec3a4403f819a 0x2f44dd80208493 0x4ec3a4845908be))) (q (q (w 0x20042b982090d2e 0x17c06687f50cc6 0x13c42e943258bf2 0x26f43a485391ade) (w 0x33402488070276 0xf2c4d443d38412 0x264c01781e507c2 0x35bc58287e909e2)) (q (w 0x201c3f987fd15de 0x1a3c00e87eb007e 0x15cc3ff80490aaa 0x107412484a900be) (w 0x169c066820907a6 0x8402488070ffe 0x11a402f8573017a 0xbe38785f9064a))))) (q (q (q (q (w 0x12a44b18b011625 0x25f43fa83cf0042 0x1ffc3f987fd0796 0x96a05ec05f0ae6) (w 0x1244038d6b0ce6 0xc4c6b986468493 0x1ddc09d87490492 0x79c3ab89750df6)) (q (w 0x20042b987ff017a 0x1a343f782090cc6 0x124403802f0ff2 0xfc02f856d019a) (w 0x33845638020805f 0x12440384f109f2 0xbe0178808817b 0x92625689c909dd))) (q (q (w 0x8241bd81391221 0x84610881f70fd2 0x20044e680750fd1 0x2024104866306f6) (w 0x84401480eb0fc6 0xb242b980188423 0x201c108874901f2 0x1a243fc805f0092)) (q (w 0x846066802f1006 0x2b40898dbb0229 0x1d243de80ab013e 0x1240b083db030a) (w 0x1a243fc803f019a 0xbc401868b0fde 0x28cc09d8772813f 0x2f4056862b0c5e)))) (q (q (q (w 0x191c34487f9100e 0x1a2c3f780490422 0x28ca12dc02f1006 0x1fe440388450cf2) (w 0x84432388090d12 0x200c34587ef0092 0xb26315862f005e 0x70e27884f90385)) (q (w 0x1a243fc88070592 0xc9601788030092 0x2641e9c7331931 0x4e425487e30fee) (w 0x12410886470fd6 0xbc401868b0fde 0x12a401043d58936 0xc9410483d509f2))) (q (q (w 0x1fe4403825b0e92 0x33401788030d12 0xe2a12dc09f0092 0xc963a186fb0ce6) (w 0x1f8a1f0c55d108a 0x191c3f58771068e 0x27c34587ef0422 0xbc401825b056e)) (q (w 0xaac04743478092 0x4e422f8d2f035a 0x8245b789930582 0xfa43fa877b083a) (w 0x2ac20a8749162a 0x1fcc3fe85390a6e 0x27c34580cd007e 0x200c34487f913a6)))))) (q (q (q (q (q (w 0x13a40248807005e 0xd1c01084ef0796 0xf8402f825b0c4a 0x27c12d862513a6) (w 0x1a243fc805f100e 0x12410886471012 0xbc401868b0fde 0x28c436183e0807f)) (q (w 0xadc61f82f907b6 0x1a243fc88070fe6 0x191c3f580cd1012 0x1a2c3f780490422) (w 0xfc05f802f1006 0x290c37d868080bf 0xf54164409f8e66 0x200c34587ef0ee6))) (q (q (w 0x1fda12dc05f005e 0x202404f84a909b6 0x18ac24d803f017e 0x201c12d8a330c5e) (w 0x1fbc02482110c8e 0x17c01788030d16 0xe2c37c8a110aba 0x191c34487f904b6)) (q (w 0x1a2c3f780490422 0x1ef202fc02f1006 0xf6c0c2874901a6 0x1a243fc80cd1cce) (w 0xbc401868b0fde 0x3843a440d3807e 0x13e467080bd0042 0x1fe401f80d300be)))) (q (q (q (w 0x201c01788030d12 0x2022017c0cd0092 0xbe01788050cc2 0x276201fc1f71915) (w 0x99c2ed40498202 0x2f61318d4a80bf 0x3363d982951199 0x34e4b28d651909)) (q (w 0x318c63280291889 0x8461ff899a8203 0x4a12dc245003d 0x276a009c37d06fe) (w 0x1a1c4a94263832a 0x1f4c4c0892e84cf 0x8ec05e42c99126 0x15dc32d8996817b))) (q (q (w 0x3960728310868f 0x2dc21eac4f91939 0xf6e0628c2f0642 0x11e456b87931669) (w 0x1943db89970fa2 0x4e441580751216 0x9aa1f0c68b1102 0x4dc3a2426b8bce)) (q (w 0xf8c2bc43eb8266 0x257427c891d00ee 0xf861f08e1487ff 0x257a208cc9512bd) (w 0x10444228b6b0ce6 0x1f740c2832b0a12 0x19b2208c3e111a2 0x19dc12a842b8d36))))) (q (q (q (q (w 0x2274020890b1726 0x1cac6db83270646 0x220449e885d13b2 0x17341f088d1030a) (w 0xd4437d8e830fa2 0x125c744443b80aa 0x157c22f868312ae 0x6143e8843b0e86)) (q (w 0x25741f088d10fba 0x1044746443b8822 0x130e33c895e888f 0x2c4433a824d0855) (w 0xb140ee84c30daa 0x217418983270646 0x1f442e68185127a 0x2344146805506a2))) (q (q (w 0x104485888107c2 0xa341fc895e864f 0x11a444083e111a2 0xf844688185064e) (w 0xc9e74180411216 0x4bc4158c2f1009 0x1cac37886b10272 0xc9c44e844712ae)) (q (w 0x10444ae843b00aa 0x23443ee81851102 0x1a24496432787c2 0x20ac09c8e1487f3) (w 0x1edc44080650823 0x104673f84108857 0x24b42088d2b1215 0xc9e3e8842b064e)))) (q (q (q (w 0x6a42b584831229 0xc9c40688810c7e 0x20aa208c93f11e6 0x104670a84110272) (w 0x10442b38d23064d 0x2cdc5688b348857 0x10ac41580751216 0x10442b28b1b0a8e)) (q (w 0x23cc49f87d10d12 0x1bec74844119102 0x117c2af874312be 0x104406c892d1102) (w 0x10ae29c83e111a2 0xffc2ff8c0d1c19 0x9ac4ae8577063a 0x104406c892d00aa))) (q (q (w 0x1f442fc83e111a2 0x39fc4858041113a 0x7941898c6a87ff 0x13244a586cb123a) (w 0x265c4da83e707ca 0x116422683c90856 0x24fc6a4847915ae 0xc9c208892d11e6)) (q (w 0x22041f088d1051a 0x10444e87d10842 0x3a141ff8e7f1216 0x10ae0a9811c87ff) (w 0x10ee1e784f909b9 0x111e44085251229 0x220422384851229 0x220452b83ff12ae))))))) (q (q (q (q (q (q (w 0xc9c2ba83ea87ff 0x2012193c3ff1056 0xd941b888b90246 0xffc41583e111a2) (w 0xffe1ff8e0e87d7 0xc9c3a18c770f6d 0xffc40285430abe 0x104406c892d1102)) (q (w 0x257c22f83e111a2 0x3a221f0c95f07d6 0xc9c3db87d100d2 0x265a193c3e11102) (w 0xe3446843e1800a 0xffe153895687d7 0x1f4467980a50e89 0x22e21f0c32707c2))) (q (q (w 0xc8417d44119c26 0x1d0c37d8842888f 0xa0415283ea8987 0x132627f860087d7) (w 0x24ca1f5c3eb064d 0xa7c49944e59b5e 0x292a27ec3270532 0x7e407c450d85ba)) (q (w 0x2b74193452583ee 0xffa29dc7d11c2a 0x113c1938e4508d2 0x1be433a8ebe87ff) (w 0x255c1c6885712be 0xc9c03c82a71956 0xd7429d828101b2 0x7441b982b48af3)))) (q (q (q (w 0xc9c2fc84e504be 0xffc2bc825f0fa2 0x35ec2af42b58a76 0x24cc508837912be) (w 0x255c1f582a10df2 0x36419383ff056a 0xa8629d825f06ba 0x33c42bb8cef132d)) (q (w 0x8ec150890b0842 0x244a150c3270fa2 0x13f461087b70a4e 0x4e441589970a76) (w 0xc9c3e8823b0542 0x1a7423882fc856b 0x22740688bb10d6a 0xadc06c82b5057a))) (q (q (w 0x8ec09c882b06b6 0xad619387d10542 0x4621bcc1390aad 0x2d043ee895d0a36) (w 0x27340ee8025183e 0x1f4406c83271956 0xb8444e83e10502 0x1edc27e82bd19a2)) (q (w 0x2474565890b06f2 0x265c15b882b056a 0x8ec150835b0272 0x385429d87d1064e) (w 0x137425d856081b3 0x1ad43588a3d0e6e 0x36606c83f88233 0xc9c3e883470179))))) (q (q (q (q (w 0x21d206cc0d90822 0xa866c08a67057e 0x1f543e68bb51625 0x1de43f042b58f9e) (w 0x1f3c23a82b5057b 0xad628587d50f9a 0x1f342888d871509 0xad615a844f0faa)) (q (w 0x1dbc43484e117b1 0x142c28885130faa 0xaf43f08689056a 0x1344262862a856b) (w 0x3bc01f84ce85c3 0x2f43bc403f8f8a 0x13b41e581e70ada 0x26bc3e48ab9056a))) (q (q (w 0x1a143ef85a7007e 0xfe34487db0fc2 0x1f02193c13501b9 0x1f5c59383478262) (w 0x27bc3ca8295007e 0x1f6c15a8327026a 0x1f3a01fc7c90d12 0xad427683e500d2)) (q (w 0x4c43e0803f0f86 0x27dc1a3403f81ba 0x4d401f8795032e 0x71400f403f98ce) (w 0x198c6db838d0fb2 0x1f9c0ad86b10de2 0xad45988549017e 0x1efc3e486890fb6)))) (q (q (q (w 0x3763f08c67007e 0x2a120e2c6610fc1 0x33cc00f40dd81ba 0xdc42a487bc852b) (w 0x3763e487e101ba 0x198c54281430fb1 0xad406e87e10f9a 0xad666580d881bb)) (q (w 0x3892193c16113ed 0xe1421787d3024a 0xde662580d8868f 0x319a1f0c4bd0285) (w 0x4cc3e043eb825e 0xfac716813713ee 0x33c21f5c7d302c2 0xb221fcc3af0756))) (q (q (w 0x3204493892b0b4e 0x27ac3e842c9925e 0xffe00680070032 0x2142205c40b01b1) (w 0x217c16a8a6d0ada 0x120c2458de5094e 0x234c46788c1090e 0x10be3428e668823)) (q (w 0x3332238ceaf1185 0x14c41bd8b2b03fa 0x136c09e8889017e 0x15ac2788c9909b2) (w 0x129c25484870042 0x12ee09d81610936 0x122c22982d51afd 0x1812229c45f090e)))))) (q (q (q (q (q (w 0xc7c1378649165a 0x1c7c26e82fd062e 0xadc163888901a2 0x28f457d87670822) (w 0x1c7453486ed1312 0x14dc20a84530e46 0x122c25984a705aa 0x36e42b5845f090e)) (q (w 0x34ac46788bf107a 0x2240228ddc862f 0x15942a38b1b0072 0x232c2b68e9a808b) (w 0x12ec5ed85d90e5e 0x224580841d0602 0x148c2b4851d05aa 0xc44f98021062e))) (q (q (w 0x11409e813b0a62 0x198c4668d2b08e2 0x390c2db88cf1146 0x11440b08bdf02ce) (w 0x36e401787e702ca 0x3422022c42f1cce 0x262454987310cde 0xa341c486f50dee)) (q (w 0x1e140c78361003e 0x5947048237104a 0xdc4217882d1052 0xbc022882f102a) (w 0xe6a022ce670d12 0x198c4a3416580ea 0xe6c1e78d37031f 0xb561a387c8846f)))) (q (q (q (w 0x205441789f51025 0x1e640b68794862f 0x6040b887be863f 0x35344a7431f863e) (w 0x22dc0f388b2868f 0x2f6431e87b886c3 0x104653280d886e3 0x362217c4a901b1)) (q (w 0xb0406c42bf857e 0xb0e16180d88583 0x362228c63d01b1 0x189c06c44538c52) (w 0x122e31580d888e3 0x362254c57301b1 0x189406c44b393d6 0x128e25180d88977))) (q (q (w 0x362253c4a701b1 0xb1c06c44ad895a 0x131631c80d8858f 0x362267c6190aed) (w 0x2f3406c44e1969e 0x13f659580d889cb 0x362291cb7d01b1 0x2f5406c452797b2)) (q (w 0x14ee42d80d88a63 0x3622abc85f01b1 0x1ec06c457392c6 0x15de5c580d880f7) (w 0x3622bccc4d01b1 0x303c06c42e385c6 0x164660480d88b17 0x3622d0ccc101b1))))) (q (q (q (q (w 0x349c06c45a39aba 0x16de5c380d88b67 0x3622dfcd6f01b1 0x35cc06c45c791d2) (w 0x17b65b380d88bb7 0x3622ffc9d701b1 0x36e406c419f833e 0x184e6de80d88c03)) (q (w 0x362310cc4101b1 0x30ac06c462395de 0x189e59880d88c4b 0x362314cda101b1) (w 0x2be406c462b9b62 0x18c63dc80d88c5b 0x36231ac6191c29 0x186447b46399b0e))) (q (q (w 0x182e30580d88c77 0x36fa31ecad901b1 0x221406c463f8c32 0x192652c80d88c8f) (w 0x362329c9bd01b1 0x37bc06c43dd87ba 0x196630c8eaa8caf 0x36232dca6d01b1)) (q (w 0xdec06c4667999e 0x8e611c80d886f7 0x1f42116c22d01b1 0x298406c466d8c32) (w 0x19f64d680d88ceb 0x362340cecb01b1 0x186453741438286 0x51e0a380d88c33)))) (q (q (q (w 0x3620fac1f501b1 0x125406c42cb8596 0x84e10980d8892b 0x362124c24901b1) (w 0x27cc06c44bd897a 0xeee1dd80d88d23 0x362216c42d01b1 0x148406c43f787ee)) (q (w 0xa8615080d88a43 0x362170c2e101b1 0x11406c43e187c2 0x3661b880d8808b) (w 0xd6a1b8caf70f45 0x145d746978976 0xfe5c7803e8d5f 0x209a35fc46916dd))) (q (q (w 0x2222361c80102d2 0xef470e46cb8d1a 0x1b4648f801e8d9b 0x21a371c16f1791) (w 0x2f4c449415182a2 0x1bf60908c9a8de7 0x204237fc5750419 0x1a34128889302d2)) (q (w 0x134c20747038fd6 0x59c5e4440f8786 0x134e3f587031112 0x10ae28e842b0ad5) (w 0x219c5238abd123d 0x326c73c88890546 0x225408e81131326 0x10ac0a48161111a)))))))) (q (q (q (q (q (w 0x224047805900a2 0x134c0b0888d112a 0x1c0e0a484d28857 0x39e4444814f0739) (w 0x58438181131936 0x1c0e04184d300a2 0x1c0c28e8dd7090d 0x5844468895088a)) (q (w 0x15a46eb470389a6 0xdf46904705890e 0x1bf637e8e788e1f 0x25b4042870f1112) (w 0x223444a811d0226 0x39e2387c4d302c2 0x2dc69088890dfe 0x1c0c04387050e1e))) (q (q (w 0x58444688950856 0xbc40ab442b89a6 0xcfc1a18d2117f2 0x134c0b0888d112a) (w 0x39e2178c10d020e 0xb945c446ff96ca 0x2a8c0488157043a 0x225434284870aa2)) (q (w 0xf0c2698161111a 0x10ac08681070dfe 0x57c73c45519112 0x22542a8851d0e07) (w 0x10ac0838161111a 0x147437f45519112 0x2254444855100b2 0x10ac08384d3111a)))) (q (q (q (w 0x306402b82f0820f 0x41e21584d3020e 0x58464d81490229 0x5262698051020e) (w 0x54c178c4870ad5 0x15242b541538172 0x223426984870aa3 0x134a37fc161112a)) (q (w 0x33ec36847058252 0x20c2418705106e 0x45437f854f0ad6 0x22240a48e7902a6) (w 0x225402880571832 0x10ac2698161111a 0x8740434051820e 0x2a8c0ab82e51712))) (q (q (w 0x134c0b086850a9e 0x14426983850dfa 0x21a081c42b0206 0x58419f81499a42) (w 0x22424386fc82a7 0x22540a988890206 0x10ac2698161111a 0x121c381410380a2)) (q (w 0x14444688950112 0x58408181150172 0x22220a9c4d3020e 0x40c13981530292) (w 0x1460b0810700a2 0x1b42081c2e50691 0x45c05288371606 0x58404685690906))))) (q (q (q (w 0x4b441b410784a2 0xbb416f848b015a 0x41c12f8b891106 0xdc018814b0206) (w 0x134c34680510d0a 0x2e408582f08207 0x2ac2083c0391702 0xe45c080590102)) (q (w 0x20408181568103 0x223444a8b81020e 0x14401c84d302c2 0x22241068e788103) (w 0xdc01884d317f2 0x134a081c08100a2 0x41e0288031041a 0xe444a872909a5))) (q (w 0xe72085c88d00a2 0x58405b81091a42 0x30641ce410989a6 0x42c0ab805700fe) (w 0x41c73c88890212 0x58402880810206 0x5189a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,8412584596254762442899),(11,657604719695413264),(12,1917106),(13,239478555724302879372056982676053456799775627191435274),(14,1581239),(15,1425454),(16,1753174),(23,1277980),(29,524949448326766583789735116945),(31,1013428126544551960),(32,1695927),(33,12483125315),(34,864778000343646241),(36,279803768576604373966018437152),(39,1062978718636040331),(40,819739254552182817),(42,2039994),(47,1080993118353334442),(48,544755279439118145865691332752),(54,1080969475833340048),(56,8276094665860160089353458796740640),(57,1058470170803470504),(59,9150666051479267893455),(61,69520134538887693346340978),(66,66498631664601462463430801),(74,9150296712868308394014),(75,15704997955),(76,130869429999517199419834399),(77,465561775529117575319551556915063255744546),(78,15704965174),(79,849264650346164774728439889952),(80,8855274878243026100282),(83,102266997989527),(93,544757697290793403921059741836),(94,1080993118353318063),(96,1876154),(99,1597626),(102,8633940996796946661425),(103,59822521789457141373682874577469112358),(105,75264524642111064458494120),(106,824242854582894622),(108,74962071826278524663537778),(109,614076899472173896322188918918),(110,1013428126544494616),(114,58639654561375245726638218),(122,1040450275608486038),(124,1035928528602734689),(128,69823878815974173573562542),(135,7933045809333962793113),(140,86748064946293707244830742),(161,8670960625323196563570),(162,3166841946426044148030950735741819418986151965),(163,608052477799702617),(166,129207449018573),(168,57128238951367436309504136),(170,111611974123661),(177,36574286124867380379582496),(178,128656685260831),(190,1008911880117420065),(197,1117005966950203439),(199,128658296512614),(204,132505043869767),(205,1026942225639661762),(206,7121285486749087408281),(207,842274297670320242),(208,7121285486749087408273),(210,102264245706783),(213,6899870500373311791134),(219,12323339334091253866566),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(225,945830146903646297),(226,10201489432),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,1026919682832433320),(240,1040455772629491847),(243,13208413754460270772294),(244,12953026656),(245,128655746875456),(246,53199119357155449502834823),(248,1121499123834757255),(250,8634044614227690414194),(253,9150666051479267565703),(255,819750800968704134),(256,7084391984854953893921),(257,1035919732711039073),(258,1035927981531652230),(259,34155991687204313848086545),(260,12483526684),(261,1612345298024603689),(263,1026942225639669967),(264,8486475169637500330190),(265,129208119615602),(266,100617193595030),(269,123705662242846),(273,9150666051479267647654),(274,136355549880457),(277,10994736881380184383498),(278,8634044598283698094194),(279,299615645461891771488432029721),(280,6774587281134563385326454354542662),(281,238046415151126),(283,1053968770467029063),(284,6936818045460558168178),(288,837765199746654346),(289,128655343878160),(290,1053944579131490442),(291,1053944579064422538),(292,8523364136589078978674),(295,8412584594056007590023),(296,12215115830),(299,873791246979711110),(300,12685009069),(301,1053944578527281198),(302,257522661221303457866307723295),(304,68917073685200126321238151),(305,106113543594129),(306,7464540800160039567491540285898769),(307,128655813443690),(308,8855495625549374685325),(309,1058470171139063982),(311,401447),(313,7969808679346279465096),(314,1035930730847658123),(315,1085496716705767594),(316,1916979),(322,716158112457867292),(324,12987566287609920192544),(327,69822624248208381566926986),(328,878307490922766367),(329,7084369466307731963937),(330,1058448726903808046),(336,72846304054465343981478002),(341,8892357563211104788625),(343,15369650290),(346,1058472919313989746),(349,11437787561850562945079),(350,15704719384),(351,100617462112370),(352,102816485367922),(353,99517816004722),(354,102816686727334),(355,102816619585650),(356,5030631862445970836595770831593519),(357,1017931725836279922),(358,837769598330101906),(359,968389930576674995),(360,1860034478551072799),(361,132506923409578),(362,1008911879848075288),(363,1117015867454570701),(364,128655343976476),(368,121510330515570),(369,124259243827314),(378,7261716728910819167369514036420638),(383,1008911880251703329),(384,130302598029450),(385,869298093518168209),(386,129206643695786),(390,1035928531287400595),(395,96721149956651034312310814),(399,711652313672458273),(402,13023964330318157512736),(403,118208171401249),(404,1058448728514674737),(406,1053941280395296893),(409,7084369466306188484638),(410,963870386419859479),(411,12550373406),(412,1053965470992179231),(416,1085494518957334663),(419,9150666053128802877545),(421,1523813),(422,11806208971939372072977),(427,1917085),(431,8855148809891133005857),(432,886437612163849164542370693178),(435,7084252354570109820987),(440,9150449851753615007760),(444,124259243802738),(445,102816619053134),(451,13577312602188029632529),(456,8855495607955443761286),(457,8265006138415116664865),(458,8265010643666361106462),(460,7084391984305198080033),(461,15705161806),(472,11843354684208932642848),(473,1271282688770091462077457424766480533688680471),(474,14794739153262386675778),(476,47153494035810483368894497),(477,8338896712343852466290),(486,34156139369260888915304480),(488,9150666051479267631279),(489,15938383244286520385567),(490,106390084357094681826557981),(491,9150296712869919252510),(492,106115422871725),(493,4464359791307088175129),(494,69823878770938177635582066),(496,581901642342917681778196496498),(501,1008924524231794712),(502,963883583378350214),(503,1035941177416278150),(504,1035945575462789254),(505,7600923336368410181665),(506,299615645461932311582196629529),(507,9150602992287317287026),(508,129205704024239),(509,571997215260460432665081200814),(511,128655881101459),(513,555399310875267255700511885950643375169565),(515,517519691585273118271856623762),(517,8486470661086043594866),(518,15705006261),(519,564567458924853888509690454166),(520,1062978720179241074),(523,6494033124652764766344),(527,128657626120331),(532,1053955576194228362),(534,968391028141899890),(535,14430134386),(537,8744783628215493673154),(538,1013428126947156118),(541,103367622153040725921095702),(542,129207784546474),(545,8264843959344669401113),(547,11437526291493953937430),(550,8670996654669434552514),(552,134704470073458),(553,134155586650226),(554,72846193301955953345216706),(561,132505043869835),(563,11409891374),(567,15200626076826045120544),(568,134155586912370),(570,8412728724089973891266),(572,129206509478033),(573,1695939),(574,12987052816778589241376),(576,132506252337354),(579,8412728724089973784721),(580,132505178472512),(581,134154512908402),(582,8892357580805304238225),(584,127008760848519),(585,65288156192370657376477319),(586,869297544567799922),(587,12987016787981905813536),(590,2398346976348357255190),(591,7261716728910819203424703360581662),(593,118211795902578),(594,118211795427475),(595,14295916658),(596,129208120270962),(597,12986944724889504055321),(598,118211661160562),(599,1062978718568669323),(600,15772287183),(601,7158178972145177116786),(604,71032730740514567887077510),(605,124808731189362),(606,71032915325061543570718834),(607,4612122915974116999197),(609,13023694082454073901085),(610,136905641074802),(611,134705946730703),(612,12618117929805699014681),(615,15436898419),(618,73752592536779443454320793),(624,1017928977057505394),(626,1117016966630621298),(627,972895731307823254),(634,9150548930945954291766),(638,842273746773524594),(640,14757953769650516557876),(641,123314123386405014953541657),(642,7674714826158548066440),(643,7121222423158084165768),(646,8523229028602338467990),(651,8412589098755415203985),(654,8412728726838417309849),(656,4766930821898994403359070255898738),(657,1121511768218574962),(658,824254950284402785),(659,74962071826278524797993074),(660,127007486197895),(661,8486466158039662125223),(662,74961665925842512922214550),(664,8892389116448459006066),(669,124259646742642),(680,1013428677374115997),(683,124259109585010),(684,129207180632271),(695,4706091024657320857554778139656337),(696,194621209395299),(697,118761685827698),(698,87421443252359),(699,124259378307186),(700,8338896697503398379634),(701,1085496717980688557),(704,103916131229862),(709,68311208710241123220471862),(710,1026940026280861894),(711,1917111),(712,4766938254073070964160043998003314),(720,1117016964818419826),(721,9150602976892477169778),(727,702645114417717281),(728,12618117935304398225478),(729,1117016964482875506),(730,968389382498607239),(731,71032952232058840738758770),(732,9150296712871999447073),(733,1117024664621293736),(735,118761685311602),(736,810742502202245148),(737,1117024664621465800),(738,1117024664621465777),(739,134155586953330),(740,1117020816129196200),(741,1117024664621220008),(743,123617129618052973334986786),(744,1080993118353195051),(745,309521583996816496009782427728),(746,1117015867252736089),(749,842274297670066290),(753,911196413097157739830150037551),(755,129207784562827),(756,14362239062),(757,100616656593031),(758,1099002566443196530),(761,15772459215),(762,8892375592454766067885),(763,131957301805228),(765,129206173704365),(766,67706708501589802067681302),(767,846779546565165170),(768,16644595826),(772,7627097172625338603273428251639856),(773,124257096065138),(776,11408908334),(777,1098993770350174322),(778,7637789809514732667014),(780,102266796138550),(782,93696068076206599713513494),(784,8338874179505261527154),(785,8670938091379456270450),(786,8670816494190054449266),(787,118761685434482),(788,118211527385202),(789,1017916332539568242),(790,1058472919582457970),(792,1099007517198532722),(793,36574286196933771651383344),(794,1523827),(795,8412710711340798976150),(796,4766935778193287545808272911515762),(797,1138803),(798,9150458839161258426482),(799,102265185525790),(800,136355885252788),(801,8264852999535111446559),(802,122408351372412926619615298),(803,9150602976892342558834),(804,15167807602),(805,871584749322576784880501506073),(809,120960709116018),(811,107214867447922),(812,6936818046562150465651),(813,1058472920119394418),(814,15705047104),(819,1058473471284396146),(822,1917043),(826,1121514514984001650),(829,1058472918575931567),(830,15369388146),(831,131957167767759),(832,896319142465953906),(840,1013428123927109746),(841,1035945575932575878),(842,2312442300355490579888528234397714),(843,8375772172352155369586),(844,14315123789751604543522),(845,15089887040847405711394),(846,3449143),(847,3023169),(848,3514655),(849,3547439),(850,8670987639222433071242),(851,3449113),(852,3514649),(853,3547417),(854,3416349),(855,1058472368484507787),(856,3383583),(860,9150593972441799458873),(861,1035946125621125267),(862,9150422813657874776121),(863,34155733468823776722993184),(864,102815948218414),(865,8633787881006215995425),(866,1801508028320399418),(867,4612122915974116933661),(868,4178651781483321457139046485983264),(869,123707272462390),(870,1117015867454496920),(871,3186987),(872,927841590474686518),(873,3350827),(874,19647258394225192691089440),(876,3481903),(878,26599578134329822517215302),(879,871584748658485019619367772192),(880,9150449851754554531870),(881,819708462119526425),(882,1058469621786099919),(883,3579082725447983947798),(886,3547447),(887,80273610948675),(889,1008906375713267729),(893,3547457),(896,9150449853955188408377),(899,14942313105852063088706),(900,123314123386405015691821122),(901,113258019545119),(902,15772278865),(907,188030850195478),(909,932341339932147846),(911,11437373169657520209951),(912,1040450275608510671),(914,3187027),(915,9150666030035837517881),(916,1026942224498704541),(920,931005871429635980159749652510),(922,711649014735487006),(927,12886425664),(928,1035926881885814886),(931,1080944184179867760),(932,702641815480746012),(935,1026940026280878283),(936,837771247731761298),(937,123702105399360),(940,11812519982),(941,64986551913254707258335368),(942,1040445877025063113),(945,100616052662407),(946,1116972981198831736),(952,3209985700644520198175),(953,102265050898493),(954,1053922586415644778),(957,15705358563),(962,12483543070),(963,569514684613642303519270297682),(964,127008023109779),(965,118208171548817),(966,1058458625931321514),(967,122408203798455938494070850),(973,222109000089699),(974,8892357580805304344770),(979,8154397742012795330696),(981,129204361732241),(983,810742502202146832),(984,1035907085978165295),(1011,864778000343957537),(1049,1026919683100868776),(1051,819735405792378934),(1053,837749804301860922),(1055,864771402066083904),(1057,11806208973589243494429),(1058,36574286124867380446691360),(1060,927821796849270862),(1061,927827290380312637),(1062,963869287847886934),(1063,1008886590141939808),(1066,8486470661088258408595),(1067,34156139261156903793066016),(1072,123617277192009961460531234),(1074,98967590600828),(1077,36574286156395326617550880),(1079,64986662602727998372716577),(1081,1053955569616281631),(1082,8892357563211104788655),(1083,1085485721589465289),(1084,136901412257846),(1085,108202661326189092844003375),(1087,12618036865563303231567),(1109,8265105217604838694970),(1134,14497112150),(1163,1117005965338992671),(1167,927841589400092719),(1169,129207784317098),(1192,1116998272919207993),(1204,11806461196059701379097),(1205,12322934001327489499206),(1206,1026942225639678146),(1209,1080993118353596618),(1210,3383655),(1212,1445703312832987167),(1213,176473763995670),(1216,4464580488031405129753),(1217,120960373588107),(1219,29319698112935438443741216),(1220,3449209),(1221,118210990121095),(1223,12483428368),(1225,8412692696941886718105),(1226,3383599),(1228,299615645461932312132019552281),(1229,8486475169637500305608),(1230,12986944725439260139551),(1231,113643491678320666228826199),(1232,194065950040086),(1233,1022417731398590602),(1234,127243907148985244444270679),(1236,36573843430029008950460454),(1237,36574286196931022469922886),(1240,3481959),(1242,129207381934287),(1244,74962256293719262832951494),(1245,118211393175687),(1247,105563787673664),(1249,96722920871102612439957536),(1250,8412670175645416308881),(1253,3547423),(1254,129205167055014),(1256,11142297321521979711530),(1257,945838393240854617),(1258,13893156945),(1260,11806425149669892284448),(1262,8670739917045080899614),(1263,87971601784967),(1265,455612715245090992391564951686),(1267,1008911880251637793),(1268,1044962121572802695),(1271,123705729663121),(1272,11437526296992653131814),(1275,118208238706823),(1276,299615645461891771489036132384),(1277,927847086018789423),(1279,927825089276403736),(1280,36574175493949131160223792),(1281,132503701938349),(1282,7464496241572475404430595062095889),(1284,8855473096552094556231),(1285,851266649557827642),(1286,118208238706841),(1287,118209782210694),(1288,3514721),(1289,8486322015906839584791),(1290,1445708812874547232),(1291,3481935),(1292,3514703),(1293,86869740740655),(1294,10537189434),(1296,80273610948732),(1297,7121285486748886106257),(1298,8412728729037776216258),(1299,1040449725382910154),(1300,107214867251356),(1301,64080595611984007657504902),(1302,100617059377297),(1303,1802435),(1304,3383607),(1305,36574286084320138514333728),(1306,309519768837001462063827255318),(1307,19647073926779507122053142),(1308,2810167),(1309,2066283055127843823638),(1310,3449175),(1311,1292580927314640918),(1312,3247018808625517027350),(1313,3383639),(1314,2547999),(1315,963870386419851398),(1316,1026919682631098536),(1318,9150593984536427307062),(1319,2892119),(1320,58034269170230913495998497),(1321,14315123807345938333762),(1322,968374535870193809),(1326,14430003350),(1327,1062978718233223343),(1329,113262181204015),(1332,3383631),(1333,129207381909651),(1337,8486430102296889712670),(1338,120960373612683),(1339,12987052816778924843040),(1340,100617327722526),(1342,7711175920355106873366),(1343,12483739702),(1345,13208413754460270542886),(1349,15033909344),(1352,74961665921321318558793817),(1353,3481969),(1355,1058470171004846254),(1356,131957301846188),(1357,127007553347719),(1359,6494024117452704669832),(1360,118211460325511),(1362,7933032294136094572679),(1363,103366643761203),(1364,767579650770084912868771586086),(1365,1544801199621603384),(1366,1040449725516931207),(1369,13872496542762679066649),(1370,1400686012351053880),(1372,888878731603387024313852297264),(1373,9150639008432972570679),(1374,114363102060679),(1375,123155973718112),(1376,1116976274834137143),(1377,129207784300683),(1378,13893214406),(1380,13872496542762075086873),(1381,129207046365319),(1382,13208332681418425950255),(1385,16644915320),(1386,15772434571),(1387,15772278982),(1390,129205167063215),(1391,279794095952431733781381193750),(1392,19647258430258388293386262),(1393,1008885487811026975),(1394,1008893187614048303),(1400,100616052662425),(1405,3449191),(1406,127008023109834),(1407,8412728729038313152706),(1408,129207717478605),(1409,11812593803),(1410,118211594215559),(1411,299615645461810701747874029590),(1412,106114617491601),(1414,1013428127954157718),(1415,1080977170870698031),(1417,8412728726839155589314),(1418,968389382498336903),(1419,118761685868694),(1420,1116998273120706712),(1421,1026944424931295426),(1423,13960339595),(1424,31435871654542306642878486),(1425,1693488158186733624),(1426,1085468127255675049),(1427,1040450275608092807),(1431,3023201),(1434,1080993118353481932),(1435,129206576603334),(1438,12986944727638752886809),(1439,118211594494102),(1441,19647110851799450076315670),(1444,8153897778124136112150),(1445,11806479192864883736605),(1446,1288077324331507737),(1449,1053963273178300620),(1451,7674741838960152158348),(1453,29319698144468883111936022),(1454,134702725243050),(1455,3579064711049474465814),(1457,1040449725517127830),(1460,927841582420713503),(1461,4464548965583463874585),(1462,109413756493959),(1463,29319698112943136233275424),(1465,13577312604388730871887),(1466,118211594469399),(1467,819750794995089439),(1469,128652659474566),(1471,7600770207383070752815),(1472,8412728729037172129949),(1473,116010826260627),(1474,55616491349509745386070151),(1478,927841588460568607),(1480,29319845722928921377816598),(1481,279807093454708262015361998880),(1483,1080949679992610877),(1485,132502896590993),(1487,1058472369826644083),(1488,8486331036855090659496),(1490,118761685926023),(1491,1035927981598785670),(1492,36573843362462369485094944),(1493,15906521293),(1494,123314123386407213708361757),(1496,1288077325875019807),(1499,15436873824),(1500,1121523315976364201),(1501,8560329705974331457736),(1502,927843788423381039),(1503,873796745477308550),(1507,8486466157489234174016),(1508,12214255646),(1509,129207381934285),(1515,824258249557745814),(1518,1040450275608436886),(1520,103375628089503363965288518),(1521,109413152407687),(1522,14765605011),(1523,132502896558225),(1524,13577366650333038239821),(1525,1932165742687092768),(1526,132506923581645),(1527,100957481266335730660638790),(1528,923349534779777160),(1531,127008761258150),(1533,136355885252797),(1535,118211593429015),(1536,1040450275608019079),(1537,972895730502393991),(1538,299615645461932312131952443417),(1539,8117414157133615882380),(1541,8560329705972183711912),(1544,9187505488733838868674),(1547,927843781712404511),(1549,9187505488733100589209),(1551,2398324453952576544793),(1554,8523422699330978988177),(1555,1035941176475836487),(1556,11745443879),(1558,65289853522512868277403784),(1559,1288059732078338073),(1560,711654512695975969),(1562,11843201539279130247199),(1563,7674768860558251925640),(1565,571996609764109550677930729494),(1567,873796744135131270),(1569,1121496924475826326),(1570,1026938926433222791),(1571,8486470663288824971398),(1576,96722736381154319414001696),(1577,1040432681274695830),(1578,873794544776331398),(1579,16443449524),(1580,8523413684433464967302),(1581,11806208973588706598929),(1583,67707557569739948162424879),(1584,15772278855),(1585,1040455773166624934),(1587,12483493912),(1589,240186664156269352916145717279),(1590,118761685434515),(1591,279794095952418218034696757270),(1596,864776896872423488),(1601,71032730821583759226257542),(1606,1080977169931173935),(1608,113260302041135),(1609,127004197232670),(1610,37783396393906147640672288),(1611,1008919576832639023),(1614,12987070831177165439005),(1615,1085496717980573866),(1616,113261375897744),(1618,8855365002462174257199),(1619,1008893188419747873),(1620,927847086958313519),(1623,1026926829993599151),(1624,564559297937638673671957897362),(1625,837768498281513018),(1626,8412526042313250930856),(1627,103916399624367),(1628,56523923687580202316316702),(1630,810742502202261534),(1631,864790096045736000),(1634,14497276099),(1636,1008923972597653593),(1640,102816753819818),(1642,65289410570967669760229511),(1643,837765749569536138),(1644,1080977166776803345),(1645,1008909131539595360),(1646,123705729687702),(1649,833266548525547670),(1650,927843787483856943),(1652,968374537145409671),(1653,53199082463666751790989448),(1655,127005338452103),(1656,1058470170803527855),(1657,1058448728514551943),(1659,65289927304997658451706002),(1660,127005405601927),(1663,8375664084311025746090),(1666,96722920708922994317451296),(1669,65289410557456870878118033),(1671,113262248116302),(1672,113262180294687),(1673,129204428857483),(1674,1058472916629209118),(1676,16107069552),(1677,255044967790932805512935505942),(1678,819723307741077527),(1679,8855364996965891448886),(1680,7121262966551994310710),(1682,1008892086759727135),(1685,129207717453969),(1686,927820696397815889),(1688,13577312604388730609711),(1689,108202698242195238399959087),(1690,31133086873891927057096778),(1691,1035941172315086919),(1692,7084252339176946802713),(1693,9150666051479267508390),(1695,1117019159747502185),(1696,8707921672960638042284),(1698,1062978719843836079),(1699,16643981427),(1700,15772278985),(1702,9150639029324163661929),(1704,56221802931155386057760826),(1705,1058472370632253579),(1707,255044967790932804960025493521),(1708,131954348261472),(1711,8412728726839155613899),(1712,102264380407942),(1713,68917073748281861346967709),(1714,124806650757288),(1715,8412557571359201657000),(1716,10604142622),(1718,8855301948225745174700),(1722,68915671629080378624761991),(1723,8412710711340798935190),(1726,16107651184),(1729,15503441950),(1733,11142342363015744405542),(1735,1035941174596911151),(1737,8486430115490425069607),(1738,15704998003),(1739,11677589535),(1740,1008905284121591904),(1742,7896044219949998620695),(1743,55617266144289887205113992),(1748,594274090083935937877033230476),(1749,15705309280),(1750,8486213926217247629345),(1753,614090803558139176332473483398),(1754,127007485648977),(1755,11806425149670160719904),(1761,702640713217089569),(1762,68623707732133345900019043124610875426),(1764,16108044400),(1765,113643491624268673533354039),(1766,8154420235271450837128),(1767,13208332681419566997542),(1768,136351925076083),(1769,9150512907648506642489),(1770,74960116241692341310070841),(1772,702640712008982556),(1773,9150593984536695742522),(1775,63173938086708093874684044),(1776,65288783422209257534333078),(1779,1026919682966642856),(1780,6862891410292029530143),(1782,68008940267284168001929247),(1784,1053921484755820575),(1785,128656686399566),(1786,931005871798895159290219675704),(1787,136355146842232),(1788,128655343992862),(1789,128657894359136),(1791,15704998013),(1792,12483125306),(1793,1523819),(1794,1008893188419584033),(1795,128655344189494),(1796,15704768542),(1798,1288082821822521366),(1800,102266662387880),(1803,86869740740625),(1804,86871083286607),(1805,72544220114972977222901898),(1811,1080993116742566029),(1813,534854175943384603354314457224),(1814,711654513232846881),(1816,594282250406942255376722182282),(1819,1116978477548707933),(1820,1080949679992873053),(1822,8634085138376321482785),(1823,927847080649941023),(1824,131957100331120),(1825,864776898683871263),(1829,12953026672),(1830,106113476198430),(1831,16643981371),(1832,69521167673662056447795350),(1833,1917114),(1834,16644522104),(1836,13825065019),(1837,13825949774),(1838,571996609764109550677863374870),(1839,878307482668359705),(1840,98967590600819),(1841,292766964819157017),(1843,1008911880251736097),(1844,8855364983771751915550),(1845,11806425149670160793647),(1847,96723215973969593341706272),(1849,129206509035655),(1850,7121285482350571135129),(1851,7158178969948368552070),(1854,11812552750),(1856,113262785183791),(1859,7932816108158230544408),(1861,1932097572362125344),(1864,96718677764131256539545629),(1870,8671005645374336917638),(1871,1040455772025577647),(1874,1400667868462891030),(1875,1058448728245526559),(1878,1288077326546100249),(1880,96722736381093845670412320),(1882,1080969475833340078),(1884,34154552728566677006180377),(1886,12987016787981637378080),(1890,15436562534),(1891,12618009843414642122777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1443cf868d0de5 0x15c128829280af 0x5b4365405180a2 0x1443e282511022) (w 0x15c371889280af 0x2f2028c0510f8a 0x4bc53f40578952 0x213c0b4874880ff)) (q (w 0x213c0b980168103 0x41e070884e8207 0x231a084c1850885 0x42616a81091a72) (w 0x2afa085ce2d103d 0x20440c414993ee 0x52e0058011002a 0x171a0a9c5a71301))) (q (q (w 0x21fa106c56d0c5e 0x290c2348dc5096e 0xb7e32485788527 0x226c3cf82ab0115) (w 0xb9644a846908d6 0x15dc217851309c9 0x22844d08c9c85e3 0x4bc09c87eb1022)) (q (w 0x10bc27780bf00a2 0x15cc178889309e2 0x34840d6434985be 0x9c5c680890116) (w 0x56c05f84ef162a 0x4e4358881100a2 0x19d4278855d0e6e 0x162c22084490b7e)))) (q (q (q (w 0x1394097813d0aa6 0xb7c171842f00a2 0x224c29d85390aaa 0x4f42c585bf05e2) (w 0xb945b7408985be 0xf244478893087e 0x13c42bb82f10e9e 0x16fc1ef83e5004e)) (q (w 0x105409e83cb0b16 0xb7c04486530692 0x2234028837905c6 0x107404e4089912a) (w 0x29f454d41ad8ca6 0xd262548b5305cb 0x10846798b77111d 0x14405f83490ef6))) (q (q (w 0x204427886530112 0x2c4c449842f0272 0x16fc4468895035a 0x2d4c4e686d08693) (w 0x4e40d68349162a 0x6b653f842f160a 0x8b448f824510cd 0x13341e48419083a)) (q (w 0x13bc313848b0802 0x4ec09980a50156 0x194c02681ad106e 0x1362178895111a) (w 0xfa443389cd0ef5 0x2c143738b75123e 0x4f409c81c11022 0x2242178a7f0276))))) (q (q (q (q (w 0x2bfc44984690a72 0x223c4468895009a 0x219a0d6c89b00a2 0x2c143cf891f17ce) (w 0x4ec09e81c100ce 0x6b453f82511022 0x226044842f111e 0x13444688950335)) (q (w 0x4f453f404d8112 0x189c2df80a5106e 0x12d443f404d809a 0xf042c28bba8113) (w 0x6b61dc883e8337 0x66a019c0330225 0xc741c5419b8b06 0x7432c839c845b))) (q (q (w 0x4cc09b883a8693 0x1dcc1b388d48773 0xec61d8822c86cf 0xa2c30b848f0f5d) (w 0x75c0e981d90502 0xa3449d85870b0a 0x936126822a8517 0x74c0ec86851ba9)) (q (w 0x48c437440183ae 0x169c55c8d328857 0x2cd448185b70e82 0x7c14586891276) (w 0x10043428d451282 0x17b449b884d112a 0x398406086630b8e 0x16241e0858310ca)))) (q (q (q (w 0x32fc2c38585078a 0xa2e0eb81d903a6 0x7c03a81391045 0x30459a8d451206) (w 0x10062c383c50b06 0x100449b86631289 0x24dc5618c0a8803 0x219406086630bda)) (q (w 0x19f415780af1456 0x16240e983c103b2 0x23941e383c503ae 0x16142cf859d005a) (w 0x74c0ec8e610b06 0x76473040af83ae 0x13621e0c1d703a6 0x250454889f11472))) (q (q (w 0x240c34181e5079e 0x35142f9884d003e 0x17b449b88950b8e 0x126c43280c10cc6) (w 0xf0433e82af056e 0x160c20080af0e82 0x74c65f85870b12 0x2be14581d703b2)) (q (w 0x10542348d350e81 0x213454889030336 0x126c16785f30bb2 0x198c33e82af126e) (w 0x161c2c186871cc2 0x21942aa80af003a 0x24ec0ec81d703a6 0x2492060c0af0d16)))))) (q (q (q (q (q (w 0x2be05780c10d1a 0x3065148549145d 0x2520cdca51109d 0x137c01041d38d0a) (w 0x19433187ba83af 0x25820ecce091be2 0x1dcc451428b9992 0x14d422e42af86ce)) (q (w 0x2a407b802b059f 0x40c39a40f78082 0x204c0b787c686cf 0x3dc2718ad68783) (w 0x3dc336842e878b 0x1a241c840f7878a 0xf1e0f28c6e878b 0x2fc1e584e303ad))) (q (q (w 0x6f430a41d78936 0x4e409b82cf0056 0x2a607b80a9075a 0x394a023c0471c4d) (w 0x2bc1e440f7881a 0xeb60578992859f 0x11d21e4c0af0c6d 0x2bc5894401815e)) (q (w 0x112605789b88887 0x147223ac0af0b19 0x2bc2934483815e 0x3e057800e891f) (w 0x3042004c0af0011 0x2bc4b644b5815e 0x13360578728896f 0x3112269c0af1835)))) (q (q (q (w 0x2bc41944e3815e 0x149e0578cb08a3b 0x121a2a7c0af0b21 0x2bc5124487815e) (w 0x15e6057879c8aa7 0x32ba2c1c0af1969 0x2bc6b34585815e 0x16260578d748b0f)) (q (w 0x29222c5c0af1aed 0x2bc31c458d815e 0x115605784548b23 0xaaa2cec0af1abd) (w 0x2bc1ee42ab815e 0x167e0578b1a87bb 0x2e022ecc0af1ac5 0x2bc24645f3815e))) (q (q (w 0x76e05781da891b 0x379a107c0af041d 0x2bc4e24615815e 0xfee05783fa8c6f) (w 0x93a219c0af0865 0x2bc43a424f815e 0x19660578c248c73 0x40225ec0af0979)) (q (w 0x2bc0694101815e 0x4e057801281a7 0x1482130c0af04c1 0x2bc2264521815e) (w 0x145e0578516889b 0x3621f0c0af07c1 0x2bc15040d9815e 0x103e057840e8543))))) (q (q (q (q (w 0x1682057c0af15fd 0x32c223467d85ba 0x11c63178470888f 0x209c4ee86610929) (w 0x204c136882f0cc6 0x1b2e14e8297197a 0x75419885890589 0x236c0688716858b)) (q (w 0x1c8405480f48da3 0x3d633188f88153 0xf822acc55908a9 0x2fb42e382cf09a2) (w 0x15621f0c4a90a62 0x14c621080a907c6 0x114a2acc66111f1 0x169431786670576))) (q (q (w 0x1bb43bb8dcb0c9e 0x13e426c87331486 0x22fc47a88df063a 0xe8434586830d12) (w 0x3d447584a9074a 0x23ac1cf83e111b6 0x229215dc55901ea 0x1bbc09e86e38cca)) (q (w 0x1f2c31385bf01ae 0x1a0c47a84f10a12 0x1bce47c868911be 0x12fc3f8812f0dc5) (w 0x1a2c45f86f311f2 0x260a371c68911be 0xfdc25983c30a76 0x10bc1bc82df09ca)))) (q (q (q (w 0xca443646f38ef6 0x7740f288a50712 0xe842cc86650ce6 0x193c33188eb074e) (w 0x290c37d89b10eee 0x13e426c87330e5e 0xc7433086e311b6 0x22fc47a88df11f2)) (q (w 0xe8434586830d12 0xaee15d88e7074a 0xca6452866511f1 0x26c42cc81dd139a) (w 0x1bf61d383a10e5e 0xf261e480bf0dcd 0x2c8a37fc05511e9 0x30a42cc47038b4a))) (q (q (w 0xe9c1d08acc8e0b 0x1c4655389f08e1f 0x205c0ba868511bd 0x2a446b4713917e) (w 0x239c52180750da2 0x13c437889750e1e 0x4bc3f886c71d22 0x23bc146868511be)) (q (w 0x22fc38988f90576 0x1c5609c886d102e 0x39ac4e8835d1551 0x1d5c37d86a30dda) (w 0xe9c1d081e503ce 0xc7415d88ef051a 0x169416d86328d47 0x7740ef86670d32))))))) (q (q (q (q (q (q (w 0xaec477884111c6 0x1e942b7866683bf 0x180c22f807d0b4a 0x1c443748a930c0a) (w 0xaec477828d05e6 0x10442f081610952 0x77c43686a311ce 0x104411585e10d9e)) (q (w 0xd4400082290496 0xc7415d88ef051a 0x21b447586a311ce 0x85c6f0400186ba) (w 0x3ec3338c0b0f96 0x193432785a509e2 0x2fc15b84530c5e 0x12a417982fb05ee))) (q (q (w 0x77e34e898902c2 0x199c2d2860911f1 0x26243b381df03ba 0xaec47786d7132a) (w 0xbe407d87ca8457 0x114c0eb82b70236 0x194431784f10c62 0x262434e8a3d0c9a)) (q (w 0x1e9207dc1610952 0x181c22f807d011e 0x89411080fb0ed2 0x199c69d82230b4a) (w 0x8ac13881dd056a 0xaec477828d0002 0x1a8c47384a9063a 0x584475886d11ea)))) (q (q (q (w 0x169411280fa8003 0x77415a86670446 0x41c486f503be 0xc7415d88ef051a) (w 0x23d435188e70952 0x23e2000c8eb10da 0x23bc32686030cde 0x362a03ec8f50576)) (q (w 0x302c0ee81cf0ba2 0x2a4c03e85a50cce 0x1bd437b89951312 0x12a4000838f0de2) (w 0x23d418e86a311ce 0x22fc14682f30e2a 0x3d447582bb11de 0x1bba000c55910da))) (q (q (w 0x108409d813d1376 0x1f647c866311d6 0x19fa07dc68711e9 0x23ac47381d78952) (w 0x1cbc4d886630e1e 0xe941d084f909b2 0x237a0efc8f90576 0x23d40ef82218d1a)) (q (w 0x198403e88db0d0e 0x1f6000886d11f2 0x11a436e84f901f5 0x8841d283a30742) (w 0x23bc03e88d711b6 0xeea07dc0010576 0x12a409e848f07ee 0x198c38788eb11ce))))) (q (q (q (q (w 0x237c4b5871d15f6 0x23e4330842f0d1a 0x23bc1d183a10d0e 0x1f446b80fb0576) (w 0x6194886d0002 0x9aa03ec6691149 0xe842d840fb8952 0x2b1425a41df874a)) (q (w 0xfea110c0a907c6 0x88e25480a90aee 0x31b2115ccf309c5 0x9d411586ef014a) (w 0x92e00082f30652 0x9d416585bf0ddd 0x25c3bd800105e6 0xf9423a424b8496))) (q (q (w 0x9d416585770dde 0x4179877b012e 0x2d7462b42718496 0x1bbc25980ad0916) (w 0xe7c13a823b0456 0x1bfa115c00105e6 0x2ac245862f1356 0x23bc47383a70742)) (q (w 0x9c411584f10576 0x1bba115c4ad0496 0x10bc5d584af1596 0x92c138844d0456) (w 0x23aa115c001073e 0x4e419440f581ea 0x9c633188ea8497 0x205c34387131761)))) (q (q (q (w 0x272c4d881e711ea 0x205c36887330e5e 0xe8411588db0496 0xaec47788e7074e) (w 0x19b42108cf08457 0x8ac267807d0002 0x1bec0228c5080fb 0xc740f38757025e)) (q (w 0x1a3434288bf11ea 0xaec47783a70742 0x239c07a80010272 0x133c05e866c8457) (w 0x8ae00082bb0456 0x3d40ee89cd0001 0x25ac38e8afb0b32 0xe8c1d0822b11be))) (q (q (w 0xaec47788e7074e 0x1f6194807d11ae 0x415d80570651 0x603e855901ea) (w 0x15e254805705bd 0x222c25484e10651 0x1074352407d8002 0xad45fb8681059e)) (q (w 0x182c1cf86ef03fa 0x2b54000888b0952 0x1f6254807d094e 0x3d2115c68511e9) (w 0x1a24477407d80fa 0x9d616380188497 0x23ac000888b0086 0xf4425482708087)))))) (q (q (q (q (q (w 0x1f4344868511f2 0xe3203ec0011116 0x4e41ae8281008a 0x8ec2ff827b025e) (w 0x1d5c37d8665114a 0x1a1447a88f903ce 0xe8434488ef01ea 0x222c00e88bf074e)) (q (w 0x9c603e88e70002 0x1d8c09b830d0ddd 0x1d43d28817032e 0x10430388d708da) (w 0x79c2d389750ece 0xa3447383a70742 0x4445801d117e 0x1f4138822b10da))) (q (q (w 0x2fc621407d8496 0x13e438b87cb11ea 0x1c7436e8a3d09f6 0xe8c1d0896b08d2) (w 0x236c000888b074a 0x444582c706f6 0x1bfa115c07d11be 0xe8423486dd09f2)) (q (w 0x235a125c3a50746 0x222c115824b0082 0x236c03e88df0002 0x109c039422b91de) (w 0x12a43058bb90dde 0x222c2178523155a 0x38343f840738002 0x2fc077812d102e)))) (q (q (q (w 0x1f446f8c470dde 0x444586bb085e 0x1f2c0c286be8497 0xe842df867509e2) (w 0x222c00e88bf0746 0x8ac03e88df0002 0x92c115418591de 0x25ac39189cb089e)) (q (w 0x23bc1d1807d11be 0x3d20c2c1850742 0x1ce115818500e6 0x12c0c2c4270c59) (w 0x12a430586ef0497 0x79c4738aad01ea 0x1c7457d807311ea 0xe9c1d183a112d6))) (q (q (w 0x1f446f80011116 0x1ce115842f11de 0x3d629c845f0791 0x283c40b81750962) (w 0x22fc21089b51376 0x237c000888b003a 0x235c115842f00fa 0x3d458f427180e6)) (q (w 0x283c09688171cce 0x7d42da86ef083e 0x10bc03988d704e2 0x4445801d0456) (w 0x205a039c07d11be 0x370c5078b1f01ea 0x22fc2318a75025a 0x237c000888b003a))))) (q (q (q (q (w 0x14217807300fa 0x1d45cd886c8457 0x205c03980670f4a 0x4dc11588d70096) (w 0x1f2c19586e28457 0x107425a83ad11ea 0x22fc039839f0286 0x194c000888b003a)) (q (w 0x1e94155808a84e3 0x19c0138439087e 0x235c214837905c6 0x3c42da877b09de) (w 0x8ac000888b155a 0x10bc3298073102e 0x92435d42ab84e2 0x1bbc074c1f501d2))) (q (q (w 0x444582710556 0x3a444541f58456 0x153409f40e98002 0x2c1407884fd0b16) (w 0x10bc000888b0dde 0x1aea0fac1f50456 0x182c07484a90082 0x3a6000888b03ea)) (q (w 0x1fc418984bf11f1 0x283c09284f116da 0x3a4077862709de 0x222c00e88bf085e) (w 0x3a603e88df0002 0x4946e183d50fe1 0xd944b487cb0aea 0x4dc06d8139114a)))) (q (q (q (w 0x1ccc52186fb0e6e 0x4cc47a88f903be 0x7445f839f0d06 0x4445807d11be) (w 0x7d603980e911b6 0x8ae0ef8a4f14ed 0x23e2124c68300e5 0x222c00e88bf013e)) (q (w 0x77c11584f90002 0x8ae25888d6813f 0x25a138c6fd11cd 0xc4c150827104ea) (w 0x77c0ba8073013e 0x7d440b80e911b6 0x7445f807d11be 0x8aa039c0011116))) (q (q (w 0x1cc436804300ea 0x290c39b899d08be 0x3a446d84f903be 0x7445f81f5102e) (w 0x1f446f80011116 0x412488f48003 0x10e67f85a28003 0x2039c4a907a1)) (q (w 0x12dc51340018ab2 0x4ec0dd407d8152 0x25e0fb8ac307f2 0xb40dd84250b6d) (w 0x17dc0e78d3b0b96 0xac204fc3a90952 0x36a2074c08d04be 0x16413680e9039e)))))))) (q (q (q (q (q (q (q (w 0x232074c6890346 0x1a2407480bb1d6a 0x1641e1826d0346 0x3a60f880088177) (w 0x77e3e78ead11f9 0x18d433680971399 0x19ec31a4097899e 0x365a04bc66d012e)) (q (w 0x2c9c600882f19e6 0x243c33686351442 0x4f433084f10152 0x7c631a813b0c6a) (w 0x4e4417867f0e15 0x18d433680bd003e 0x7d633081f1099e 0xac00f8ad70e15))) (q (q (w 0x4e4417866d19e6 0x33c2115c6610c6a 0x128422a4249962e 0x243c1f2842109d6) (w 0x8ac124801f00ea 0x23ec31a8139105e 0x133c336866109e2 0x11842af41f183e2)) (q (w 0x19840f88a208457 0x4f431a813b03ea 0x25c6cb41f18c6a 0x243c31a8139105e) (w 0x6f204bc6610082 0x7d611f82350b12 0x365a124c4870ad5 0x243c31a8b05139a)))) (q (q (q (w 0x1984417866d0842 0x4ec09c85351442 0x198433684270c6a 0x186c4c48ac884e3) (w 0x286c00f42ab8d6a 0x13b44878cf301da 0x128416783df1a92 0x23ec31d8a21174a)) (q (w 0x18d409d866d0cc2 0x30bc15583da8563 0x4bc09c8809105e 0x351c155c6350cc2) (w 0xac41d684b5038a 0x25c45081f111f6 0x184430241c58cc2 0x11a439e8a9300ea))) (q (q (w 0x20bc4988e051d7a 0x3846008b9e8563 0x351c15587e10a2a 0x12c448782b10d0a) (w 0x4f409781391442 0x7c416983051a32 0x178433080971142 0x9c409d866d0bba)) (q (w 0xb3a04bc1c50c6a 0x3a9c31a41c58942 0x20bc09c863483e3 0x25c11d801f00ea) (w 0x9c6330866d0c6a 0x6f413889bb121d 0x8fc33088fb0276 0x9c63368635012e))))) (q (q (q (q (w 0x25a155c68d11a9 0x9c4210890f03e2 0x288204bc6610cda 0xcda073c0ed01ce) (w 0x25e3308635012e 0x365a09fcbe5027d 0x7c6424873518aa 0x9c6424847b0971)) (q (w 0x14b2158c4851541 0x71215dc4e90996 0x2ec20e2c58b14ba 0x5ac40a42db9396) (w 0x5ae18f87c90f46 0xc1640c8e5f0f99 0x5b4155c2ab1261 0x20ba186c82f02de))) (q (q (w 0x5dc0b68809024a 0x20bc0b781e8863f 0xca618f88d5024a 0xca4404817903d1) (w 0x110a0f4c31f11aa 0xc7e21781431602 0x114a194c3ff1ca5 0x6425486670e06)) (q (w 0xbe417d82b703ba 0x394a1c4c69d1312 0x2ac1f481bf027a 0x297400c842f09de) (w 0xb3c25e8bdc873f 0x10bc27743a194ba 0xeec24743a387d2 0xe96254800d095a)))) (q (q (q (w 0x12f41d084a309d1 0x2efc1bc43a194ba 0xe8421e8a5d0096 0x277a1d0c4a90746) (w 0xb1407443a78322 0x6e46e7885281d3 0x29140ad41b98366 0xfa415a42c585f2)) (q (w 0x6121d1c3a30052 0x4f43a34185847e 0x26d21ddc13b047f 0x102c3bd844d029a) (w 0x29400a83790c4e 0x35f2055c0ad0156 0x356446740ad8276 0x200c414835f02d2))) (q (q (w 0xd7e0f28446829b 0xa1e4c0010f1d 0x41da40038002 0xf460008706876b) (w 0x19121eac00114a5 0x404d43db8002 0xfee0008bac8137 0x6a208c0010a05)) (q (w 0x4384401b8002 0xece00083b2884b 0x1c20a2c0010289 0x420140718002) (w 0x600082928807 0x1e9a149cd9706f5 0x2fc432984298882 0xeb403387b5034e)))))) (q (q (q (q (q (w 0x2c5448485bf11e2 0x10e621784ef004e 0x13c421ecc9d12b5 0xbc221fc3bb0b7e) (w 0x10fc49585910ef6 0x1f6c61786b10e6e 0x2cfc27783e90872 0x7444d88f1162a)) (q (w 0x10e61dd85bf085e 0x1cdc346843d1255 0x10e405f815b0d62 0x200c2df814d09e2) (w 0x10e609781590776 0x10e421ec1391051 0x3f40a0855c8873 0x1ad435886a70e6e))) (q (q (w 0xc6c0628e63185e 0x3c4188414182ea 0x12fc4ad443f858e 0x5043ed86750e4e) (w 0x10e4467812f1006 0x226c2df84f11256 0x10f42178b05087e 0xe243bd41418776)) (q (w 0x226c18f89591582 0x1ad417880af0a26 0x56c2df869101e2 0x233c47881670776) (w 0x50409788030872 0x3b411f4439817e 0x2b605684391052 0x2bc1f4831f0ef5)))) (q (q (q (w 0xeec31384ef05e2 0x23c42178141015a 0x3b63458488815b 0x42e08581590c85) (w 0x36a0a0c2010731 0x17e42f140db803a 0x8fe2e485f48403 0x2bf4002804b174d)) (q (w 0x1a3a178c0410846 0x179c729439980aa 0x1a4c22e827f0b36 0x1409e804b0846) (w 0x28fc5d842f185e2 0x291417e43bb81a2 0x1e64132882487d3 0x5cc54542659052))) (q (q (w 0x2b8a21cc98f0f0a 0x118c653878501ea 0xb8416681d51532 0x10cc329842f0dca) (w 0x17742588d53099e 0x108c00680110bce 0x12c178801f0082 0xb3609b813d025a)) (q (w 0x143498d9505bd 0x1dec09e80410846 0x1d4424542cd859a 0x129c20f84d1081e) (w 0x44653810b0cb2 0x291c09e812d001a 0x1409b804115fa 0x12c211862d02c2))))) (q (q (q (q (w 0x4b4022868d059a 0x18fa170c63b026e 0x37e2178c13d026e 0x4f402582f10c5a) (w 0xbc621182cd026e 0x4f4025862d1ca5 0x3652207c423059a 0x17f221ec40f027a)) (q (w 0x126c4da86e50a72 0xf2c09e80d10776 0xb8422c845f08ba 0x10cc57e802105e2) (w 0x108c21e804b0bba 0x103c30c8011059a 0x320a025c041027a 0x12c0e0804b14d6))) (q (q (w 0xecc6ab42cd97ca 0xbc616582de85c3 0x367a207c03117e1 0xab41548865049e) (w 0x23540188059010e 0x38140b981750f76 0x108e41781611262 0x5c42f982490f75)) (q (w 0x145434688d51c86 0x58447d830d0fc2 0x9261e183bd105e 0x288401b8013180d) (w 0x23540b08423010e 0x1640b787e102ea 0x20bc49881730f76 0x58404684411c0a)))) (q (q (q (w 0x24c40b987bb00b2 0x924009ce05105e 0x2341518d96811b 0x23540b987bb121e) (w 0x20bc124893102ea 0x45c1078156811b 0x21941be833f016e 0x23540b082ad0552)) (q (w 0xf0c47d86370026 0x1f84702817500b2 0x24c40b987bb02de 0x4e046882f0492) (w 0x28c16783df1441 0x288202cc8fb0172 0x4541678027094a 0x16627480591a16))) (q (q (w 0xeb40b08e0509da 0x23634688fb0026 0x5d449880590869 0x58404688d51c86) (w 0xc343f083ad105e 0xaaa009c8fb0026 0x4c3dd817102e6 0x17ec11f4013905e)) (q (w 0x13c1208683039e 0x11dc2f78277144e 0xdea027c41b077a 0x11202cc8bd00ea) (w 0x740ac808d825e 0x8ec02c801e8147 0xa4a08bc8bd19a2 0x189412f820f95ba))))))) (q (q (q (q (q (q (w 0x13f410b811710ca 0x45e45e8337117a 0x10a10bc2751179 0x7c11d835b04b2) (w 0x85c45e82c700b2 0x4d44d181168087 0x168c10b8043105e 0x83c4174043917a)) (q (w 0x166312825f0272 0xb1c2ed82390615 0xa0456e8018822f 0x56c35886f1071a) (w 0xc2c08b80bf06ba 0xa4c00e88d5058e 0x219402c8018841f 0x83c02183310676))) (q (q (w 0x10e19b82c706a2 0x3ac3f08cdd1261 0x2024510817702fe 0x20bc09181350262) (w 0x7446a80430146 0x155402a828a8087 0x4e445e866905c2 0x385c490846b10c6)) (q (w 0xc7430e864e80b3 0x34b40c389868147 0x8740ed407980f2 0x335c671827d061e) (w 0x273418781f7000a 0x273431a418783ee 0x69453c420f83ee 0x76c2d98a2d1cb6)))) (q (q (q (w 0x1a140fb800519ae 0xafc2d08308834b 0x69634281f7034a 0x319c3c38ead0ea5) (w 0x1bec4e583171d8a 0x15ac27884db0e66 0x122c2a4849b010a 0xc2418982e905ce)) (q (w 0x7403682bf0346 0x152429b40858502 0x9f410e83090976 0x160404241a383ee) (w 0x15b42eb81a303b6 0x9f413f8ad7034a 0x3ac05f800519ae 0x1a244e6802101be))) (q (q (w 0x7dc015820f056a 0x167a042c18701e2 0x4fc2b285630826 0x2c00281a50bae) (w 0x1714011827f139a 0xad4342827d0d12 0x3ac04281f70056 0x216020820f030e)) (q (w 0x8f4561856d0e09 0x61e0148390827f 0x68e1db83a90891 0x204a0d2c4a90c41) (w 0x2352107c8a302ea 0x91a10bc82f02ea 0x3a0400f423d8d4a 0xeac11e8139089e))))) (q (q (q (q (w 0x236211ec1c1037a 0x6f411e823f88f6 0x8fe11f81bc847b 0x8f40de83f916f5) (w 0x13220dec1bd018e 0xb1211ec7db1412 0x314a120c321018a 0x19c1b842478a1a)) (q (w 0x9663d5801e8493 0x9d614c829713cd 0x9ca083c0d7020d 0x204a13bc0e10062) (w 0x4bc3c242939bd2 0xa120b7c16f1c5a 0x584099812513ee 0x7a0b7c16f02f2))) (q (q (w 0x5bc1f541799612 0xb74245416f8aaa 0x27dc66d428585d2 0xa8c6898daa852f) (w 0x5bc0b081488533 0xe945db41498d1a 0x5bc0978a8a8557 0x12a4605416f8d1a)) (q (w 0x5bc346810a85bb 0x324c2c841498292 0x18020b7c0971c12 0x135c46e851b012e) (w 0x95e070825685c3 0x1d6c12b81510225 0xab418180370686 0x5460b0814905c2)))) (q (q (q (w 0x3594659866905bd 0x7b40e54257803a 0xdf41bf8e1083db 0x54412b42e782a2) (w 0x584173839d067e 0x4b40f642e78292 0x5840a482e105ce 0x1a1c2d942e78252)) (q (w 0x14741a485a085d3 0x7b2184cd650b1a 0xcfc18481270256 0xb9c0ce868706ee) (w 0x5440b0814905c2 0x185428e835a83db 0x3845c242e78552 0xc2409581cc8613))) (q (q (w 0xb84173833f016e 0x5240f6815102c2 0x4b40e642e7824e 0xcfc05b83090252) (w 0x14746b282e8861b 0xb9c1868cb30cd2 0x5440b0814905c2 0x95a170c1ed0552)) (q (w 0xaa4170837706fa 0x36620a8c15103da 0x7b62e08cbd02d2 0x95e7158c2d09d1) (w 0x95c1d6805b010d 0x58404081070062 0x2a7c6ef809080b7 0x14e02983ad0222)))))) (q (q (q (q (q (w 0x58428381050c4d 0x16c02980970292 0x5841548149073a 0xaac194405382d2) (w 0x52c0298007012e 0xaa41ce834502d2 0x5840a8830303da 0xba029c68d0292)) (q (w 0x1e12029c05302a2 0x834398405b9972 0x28c44d887770b2a 0xd6c15b82f70dd2) (w 0x169c3328813046a 0x20b468a882503ca 0x16c00f80971c12 0xc4c34588291c0a))) (q (q (w 0xe741a2801d00a2 0x7b40b080530552 0x1a340a881490606 0x14c1ba878480a7) (w 0x16c1ca838080b7 0x16e02981510d1a 0xba040c6c31251 0x1a34545409182d2)) (q (w 0x8140028cea820b 0x412083c5c3044e 0x24602d81510122 0xef41df84090075) (w 0x6141028107044e 0x7467580050532 0xbc0b48037055a 0x58434381490686)))) (q (q (q (w 0x7b401781691b56 0x5440a5809106ea 0x25c02d80530d1a 0xbbc18440378d16) (w 0x2a2c0b487848077 0x14e34681510412 0x4ec0de803b0915 0xb0424a813d085e)) (q (w 0x14c0b0833f012e 0xaca01bc149006e 0xe740ea81d10d16 0xdc653833f06fa) (w 0xee0b081490d1a 0x4400a81031031 0x35c0e640538016 0x133202dc1d113c6))) (q (q (w 0x4b402d40919316 0x1eca02dc0b7067e 0x1b2c3318dab02e6 0x4c1ce835114be) (w 0x112c0aa80e1000a 0x16c048806102ae 0x2dc029833f0076 0xdf40b081d50292)) (q (w 0x1863468037194e 0x91432984cf04d1 0x944f4815500c2 0x24408985cb02ae) (w 0x16c00280e11316 0xdf401d868b0d0e 0x7440ea833f016e 0x14c653814902c2))))) (q (q (q (q (w 0x2201dc68d006e 0xce070824f0066 0x35c02dc12d06cd 0x1a3401b8ca70292) (w 0x24601384ec80c3 0x329c096812906cd 0x5841bf8033016f 0x1a3401b8ca70292)) (q (w 0x139c16741038076 0xeb408a8035004e 0x2dc070803300ba 0x5240b0810302ae) (w 0x1a3401b8053194e 0x38466a40338076 0x101427640358a32 0x146401a8061022a))) (q (q (w 0x329c0a48161099a 0xcc346803700a6 0x2400783668067 0x5240708060801f) (w 0x87c73a8438806b 0x46c2768405007a 0x329c0a48161006a 0x46c048868d006e)) (q (w 0xf601a814902c2 0x14e01b83e51921 0x11d4648405d803e 0x7c01e80b900ba) (w 0xdfc0b0839d04ea 0xec01980b5001e 0x5243468037194e 0x329c0958438801f)))) (q (q (q (w 0xcc05a800f06ce 0x1a3401b8149194e 0x1a3401b8438801f 0x2a9409583668077) (w 0xec0ce8ca71922 0xd46538033016a 0x3c34680370292 0xa740ce803a807b)) (q (w 0x524007803d003e 0x3e3468037194e 0x3c086805309d9 0x16c01a81490066) (w 0xcc05a827d003e 0xdc3468ca70292 0x7fa01dc00f072e 0xec01683671606))) (q (q (w 0xd400e839709da 0x2d40078343021a 0xdc65381490066 0xeb4313400f8d1a) (w 0x10bc5d583ac8067 0x6fc2d940358c4e 0x283400740378382 0x21a007c1610292)) (q (w 0xe7a01dc08f088a 0x2ec12d403d8742 0x1454221831f02d6 0x2c142df800b000a) (w 0xc9c0078045025e 0x103c1d64053885e 0x194c02982ff13ce 0xc9c005800f02c2))))))))) (q (q (q (q (q (q (q (q (w 0x146417f40538b7e 0x16fc02985d9099a 0xc9c005800f008a 0x83c4564053812e) (w 0x5ac21a89e680b7 0x8c0138327001e 0xbfc586848680bb 0x9c011805d0062)) (q (w 0x14c193800b001e 0x142c2508ba48047 0x2c007816b090e 0x185202ec053064e) (w 0x18613e827f043a 0x46c21a802d1942 0x2e4243840104e6 0x58428a80e1022a))) (q (q (w 0x17400580530046 0x38428a8257064e 0x8c003816100ba 0x38f43318012800f) (w 0x8746b686150f1a 0x2fc4016803b00c2 0x12344c584ed059e 0x9dc08d81150172)) (q (w 0x14c005800502c2 0x3844f38e670046 0x3c193800705fe 0x123428d868e8047) (w 0xbfc01189e70a1e 0x2c0078327000e 0x35c009400780a6 0x3600782ff001a)))) (q (q (q (w 0x372009c2171261 0x5ec0bb80171d0e 0x4dc09289bf0e92 0x8e0998007001e) (w 0xee09281ad157d 0x20fc00b8181007d 0x14e721882e807f 0x234a02ecbe7003d)) (q (w 0x35c20540918b72 0x2de153801e816b 0x18d47298549063d 0x3c17f83050fce) (w 0x19940f440bb8046 0x3c05d82d50726 0x4cc09b803a8177 0x8e0118007001e))) (q (q (w 0x237472985490285 0x8c00784d7008a 0x66a01dc0bb0a2a 0x16c332800d025a) (w 0x8c31a80450076 0x399a006c007001e 0x8e006800f025e 0x1c0938cc50399)) (q (w 0xee0118515001a 0x31b205dc2911031 0x2ec0e680dd81ae 0x1454003800f0076) (w 0x145406e403b8046 0x28841e2832c8177 0x135c46e80bb0396 0xec0118515000e))))) (q (q (q (q (w 0x237405d81c88077 0x145400384d70076 0x4bc00640238046 0x8e011800f0fce) (w 0x8e011812b0019 0x3c01180970089 0xee00681350047 0x340118131007d)) (q (w 0x8a01fc007001e 0x4c441f842b0f16 0x8c0068007001e 0xa5a01dc03b007e) (w 0x1c00781610282 0x1e01d800d0046 0x4840e0863505bd 0x29540c489f7023e))) (q (q (w 0x4bc040400d8246 0x394c09c8e530aaa 0x8e27c8266801f 0xee09881350ee9) (w 0xea01fc3511ca5 0xee01f88b5074e 0x12c25980e11629 0x64439803f885e)) (q (w 0xec413808191da 0xe428240bb8cda 0x19c4cd82110f66 0x241c234886b09e2) (w 0x10bc2e3803f0c5e 0x7c00c840d0a4e 0x3c47682cb0176 0x19b44a9803b104e)))) (q (q (q (w 0x1a2c1a3894f0ef6 0x743bd82df0d0e 0x149c13d40398cda 0xffc070801f1cee) (w 0x6401e840d0102 0x394c01d882711da 0x200201cc66d0072 0x25542a1803f86ae)) (q (w 0x157416d87428103 0x226401c8919001e 0x20401d8827003a 0x8e01c89190046) (w 0x90201cc0bf0079 0x4e4310403b856e 0xf4217877b0c92 0x31448c88270cda))) (q (q (w 0x7444c80bf0196 0x140201ec0230fb2 0x2c41fe8431076a 0x327456486510166) (w 0x3f407f85610aba 0x28c43548a110eee 0x19b415b82f90dd6 0xf428483210032)) (q (w 0x1f643438953007e 0x3c00e88990046 0xa6c00f400f926a 0xf61ec801e8047) (w 0x7a01fc3b316b5 0x19cc0b1408183f6 0x2c61958c9516d6 0x3142059c3890e75)))))) (q (q (q (q (q (w 0x136a05dc01f12f2 0x262434e8a3d0146 0x2f8439283d48147 0x3fe678801e81fb) (w 0x7e4629824700c1 0x41639d8a768207 0x41e06883e91761 0x374a086c0d114fd)) (q (w 0x29c2d041118492 0xfb2053c4a90742 0x3a7c5fb80a70682 0x29e25481f90542) (w 0x2fc06883a10041 0x49e0dd8c628247 0x4ae27880a91bb5 0x7a081c103003d))) (q (q (w 0x1cc00f4141977a 0x15fc301414980ea 0x13243e4414b8afa 0x118429f855e82a3) (w 0x1c6208807082ab 0x5ae0aa83230d36 0x5060ac80a70281 0x43464a83890209)) (q (w 0x22f40a088870e02 0x18d41f080211bb6 0x41645688bb114e 0x8409180b308f9) (w 0x1cc02b88870e02 0x22dc2348c17003e 0x18d445d88ad020a 0x18d40538d9680af)))) (q (q (q (w 0x41635a8bb0814f 0x5de18e81418712 0x29c0868e4f14fe 0x18d430083e10042) (w 0x18d40a440a780ae 0x268475e417b814e 0x43472784f91afa 0x29c0bd82df0042)) (q (w 0x15e02b86350952 0x48c1c481050041 0x52444986b905be 0x12a402b892f014e) (w 0x2b5461f40578c6a 0x12a41d083a306f2 0x15e02b8e5a814f 0x28c08241238082))) (q (q (w 0x221c298802101a2 0x9c2082c8a70256 0x14c456583af002a 0x5260258421089e) (w 0x228415c831d0ee1 0xec4450417b86ca 0xb3429c817b0cc2 0x10840a480210a52)) (q (w 0x374402b8123020a 0x24c40688a34820b 0x1ae429881498042 0x41445688e11126) (w 0x1f2082c12300ae 0x28a03bc077075e 0x29dc39d861901a2 0x14e403b802109f2))))) (q (q (q (q (w 0x14a4166407d8842 0x1f6210807d0147 0x14a416680770291 0x1f445688930d72) (w 0x108409181051ba2 0x84c11f407780ae 0x12a4316826b03c2 0x113c210804b00ee)) (q (w 0x1a2402bc73f00ae 0x25cc297848e80ef 0x350203ec4a90a8a 0x2fdc69d809f039e) (w 0xe4420e81fd056a 0x12a430580a70d4a 0x1dc56a807380e6 0x12a40ac80570182))) (q (q (w 0x84c0d240778c6a 0xe2437a409f894e 0xf4a091c22d020b 0x37b42b5809909e2) (w 0x1e842438123055e 0x22ec443870100ce 0xc7409141499152 0x48e72782af14fe)) (q (w 0x393c091817700fd 0x123c24d807d0292 0x84086809f0d12 0x18d403b84a905be) (w 0x1de02b81590182 0x28c2cf85530eb9 0x15c06080770842 0x4a02bc73f02b2)))) (q (q (q (w 0x15c0ac805b0cca 0x16e06080728027 0x1de02b8171131d 0x15ac2a781fb152d) (w 0x27c1c88077090e 0x4b4003816100b6 0xbc2a481290d12 0x15c0b380130182)) (q (w 0x16e31a84a902b2 0x26d425884a70801 0xbc2a4863500b6 0x5640b380130182) (w 0x2dca009c73f00ae 0x2af202bc57d0afe 0x7041bc405b88be 0x362c42c4077837e))) (q (q (w 0x16c0e0407d8366 0x2a4278878916be 0x2bc1ee405b817e 0x394a051c5450a8e) (w 0x1674329410d8026 0x8aa051c0a90146 0x71c34d83d107f6 0x1494187412386d2)) (q (w 0xc3c15f80608293 0x3c407c416799d2 0x3c40fb816682ef 0x149403040f1803e) (w 0xafc18841498292 0x2f5a0a4c5250292 0xd4c1624167857e 0x16d441d417b893a))))))) (q (q (q (q (q (q (w 0x2ae025842f0156 0x1a245f38525176d 0x56470c8a63003e 0x15ca0c0c0411cb6) (w 0x38c213804716ae 0xf1405785670aca 0x10bc35d831f188e 0x182c5104047810a)) (q (w 0x2be0f3813f0ada 0x2d3405f81670fc1 0x2bc3ab89cb02b6 0x11c7088021079e) (w 0x21470c87ab145a 0x256c03a801f0d1e 0x25847298e5b0302 0x5640208601129a))) (q (q (w 0x50a023c635021a 0x3af424b84f10a72 0x4fe386847c815f 0xadc18e87710041) (w 0x37dc00c8e0705be 0x130c10441438ef6 0x194c29c854d0aba 0x14541d68931083a)) (q (w 0x843f0862709e2 0x5ec05f80d1018a 0x258447d88a1063a 0x4340238143117a) (w 0x2ef407840478c6a 0x2cfc27780ab07de 0x52400f40ab885e 0x2fa41e4879a81e3)))) (q (q (q (w 0x2bec54984dd06c2 0x22bc35a86b7147a 0x2aa0a1c8b30b4e 0x2ae45d815902ee) (w 0x38c15786bd0939 0x2c042c58549017e 0x10bc0558a8b063e 0x18d40238dff0c02)) (q (w 0x298c07840ab821a 0x2a2c6ed8a41017e 0x8461388bb02b2 0x50c6be40e38082) (w 0x22a4331815b0d12 0x35420a1c041184e 0x263c00f81670f56 0x2fc6ce806714c6))) (q (q (w 0x2ac01080e30286 0x22ec6ff80411152 0x56431a8047021a 0xec2033c0470cca) (w 0x2ae64a88450ce6 0x8445d88ad1bb6 0x13c42df863c81c7 0x4b434a864f0126)) (q (w 0xdbc33981e31312 0xb1435a82af06d6 0x11c0ad849d1476 0x22ec41c88af114e) (w 0x18d438088871166 0x1fb2049c10d00ce 0x107425f86530a9a 0x13c428a83ad115a))))) (q (q (q (q (w 0x2fc06286270f8e 0x43416f877b0126 0x221c45380470c6a 0x37d2049c0670e02) (w 0x1ad433989890d12 0x38c0688bb1093a 0x221c38080930042 0x19940868067008e)) (q (w 0x1642023c73f008e 0x2eda033c42f167e 0x24e086804702ea 0xc42a88c370905) (w 0x1fc12e801e81c7 0x114406f831300c2 0x13542498115023a 0x15a424384a70172))) (q (q (w 0xc472a85a701c6 0x35f472d812d078a 0x5844c78e5318ce 0x4a434480070042) (w 0x3b1431a80450a92 0x5b40ac80930182 0x186086804702e2 0x319c4c782610789)) (q (w 0x4a4030804b1ca6 0x18d402280930182 0x5b40b8816102b2 0x44d24047808e) (w 0x18627c87670ed2 0x22a2023c0470e7d 0x15402340938142 0x7ec324884e8143)))) (q (q (q (w 0x1a2c6d584a91586 0x38e32483908183 0x12a4086cac303f6 0x37ea08ac68b1ca6) (w 0x4546cb411d801e 0x1a1c72d86350c02 0x4b62a186e68253 0x3ea093c1c1024d)) (q (w 0x744468e07022a 0x50e34386350252 0x4720a4c66b001d 0x18d4094866b01f6) (w 0x180408a411d8aaa 0x34408c41678c6a 0x59c08e812b02b6 0x8406881290aaa))) (q (q (w 0x3ec6fd411d8286 0x30631a81290182 0x37ea08ec68d023a 0x12c02d412b8292) (w 0x30402dc42f16c6 0x180408e82df0146 0x1a1c31a8129003a 0x4764d0813e8183)) (q (w 0x35e06b80e1024d 0x68a093c2d70979 0x93c1ce4129875e 0xc40438417029e) (w 0x45407d8e52810f 0x18d400e86570d0e 0xe741768452822b 0x7bc2c1867d0586)))))) (q (q (q (q (q (w 0x12a4151827d0f56 0x344400f41438d0e 0x1a1c0864115822a 0x45409584a90cae) (w 0x4363458635003a 0x2e43318a0b02ad 0x117431b80830a66 0x28741f38a9b010e)) (q (w 0x2ef445a88a7070a 0x5641e0829302c2 0x43445681730f42 0x2ef2041c0c1003e) (w 0x18d4041815901f6 0x20ea041c01f021a 0x33e47298d130286 0x5cc3d080830546))) (q (q (w 0x3040b0810d115a 0x24a2041c68d0c6a 0x1d46c9400f801e 0x11745f18ba6810f) (w 0x2f2c5f587548173 0x319c1e583ad0b26 0x31431384ef13a6 0x15472a842f017e)) (q (w 0x2cdc07a89b48183 0x79c05783cb1cb6 0x1ad43588afb0e6e 0x34fc72a80c102b6) (w 0xebc2b68ec51afa 0x20c00e82df085e 0x47472d40f580aa 0x1547628e550876)))) (q (q (q (w 0x1ad451e80830042 0x3d401080d11762 0x199453f8083176e 0x3d6095801d0cd2) (w 0x108456b852b04f9 0x43602a8e5481f7 0x2fbc32885cf0e31 0x10dc50b877704a6)) (q (w 0x1cbc52186071722 0x1374030846916e6 0x3b1427c8c271cb6 0x218c69f80fb0696) (w 0x10e4151810d1afa 0x8406885cd02b2 0x15400e8051000e 0x1860418bb70106))) (q (q (w 0x3ee07a81590871 0x2b5c167852107e1 0x43623c847b1a92 0x20c0ac80fb14c6) (w 0x1994030801f000e 0x1a2c09580f50cd2 0xb7c2b680c081eb 0x34401086350183)) (q (w 0x221c04188b3114e 0x3ee07a88ad003a 0x20ec05289d31691 0x84565842f0ca6) (w 0x18d4210804b023a 0x15445d88ad01f6 0x25c01040a581ea 0x7407a888701a2))))) (q (q (q (q (w 0x229c06880210182 0x169c456801d110e 0x22ec04188b3116e 0x181a060c0f500aa) (w 0x25d4549859504de 0xb7c39b873d0ada 0x22b400e88a7015e 0x22cc2d380a51152)) (q (w 0x3d402a88bb0106 0x846ed8d1a81f7 0x24c060863501f6 0x169c45680a51152) (w 0x22ec04188b3116e 0x24e72980f500aa 0x1e8400380830219 0x564456863502e6))) (q (q (w 0x7a052c09301ea 0x1d44cf866f00c2 0x290c549877716e6 0x294454843b0e5e) (w 0x20c45988b70b4e 0x8406880551176 0x18d400e8887000e 0x394c07a88ad0126)) (q (w 0xce169803280c3 0x186346868b00c1 0x12aa041c6831059 0x39cc0af409393aa) (w 0x12c34581330722 0x29603087851ca6 0x125c1e780570461 0x15e27b84f308d2)))) (q (q (q (w 0xee2060c1371c35 0x1843c240f593ee 0x4360c3815e81f7 0x45639986ed06bd) (w 0x1cdc33788630001 0x13e423e83cd10d6 0xfd46338a0d0042 0x35f476284690b4e)) (q (w 0x18d40528e5b1caa 0x63438bb701f6 0x36ca052c49102bd 0x1a1c56a80a50426) (w 0x3ec31a80010952 0x745e48e530d16 0xebc2ef400180c2 0x2c00881bd0756))) (q (q (w 0x560008011802a 0x400a812b114d 0x561e7803e8003 0x3b1472a8c0518cd) (w 0xfc239898e807f 0x3ec0c881951afa 0x32c059403f8002 0xc8466c80210ac2)) (q (w 0x263c33f82df0a12 0x6440ca8e5518ce 0x7401f8d150952 0x1a1c03086350002) (w 0x63458e531516 0xfe09981371c61 0x1861af85a70fb5 0x7a059c1c11b65)))))))) (q (q (q (q (q (q (w 0x7dc00f40cb8476 0x50e152801e8257 0x7a0a4c27f003d 0xa7c00f414f853a) (w 0x5661368c0a82af 0x7a03dc26d00f5 0x9b4352416794be 0x5c662a801e82db)) (q (w 0x7a0b9c26d18b1 0x161400f4175939a 0x606311801e82f7 0x7a0c2c26d1741) (w 0x2b0c00f4187964a 0x65613688548323 0x7a0cdc1db003d 0x33bc00f419d9a8a))) (q (q (w 0x69665b801e8347 0x7a0d5c1ab003d 0x9b408041ad8c72 0x2f605e801e8203) (w 0x7a0d9c341003d 0xfe400f41bd8a2e 0x71e292801e837f 0x7a0e4ca03003d)) (q (w 0x1c6c00f41cb8d5e 0x76e136822283ab 0x13a0f0ce9d003d 0x9b416e404f84da) (w 0x216042801e83c7 0x8200fc0b9003d 0x318456640b9800e 0x5e4008810c83cf)))) (q (q (q (w 0x15d46b0410d84c6 0x319a0bcc1370266 0x54e72a8d7d02a6 0x2a2c6338183131d) (w 0x60e0b08011007e 0x5e408681e502a5 0x405c8161026e 0x3ec000818301f6)) (q (w 0x436343868b1d8a 0x4360868e03001d 0x12a4052813701c5 0x40b0800f0c6a) (w 0x434343868b0252 0x29fa000ce0301f6 0x63468001003a 0x156c05c80890135))) (q (q (w 0x29a45218a111d7a 0x169c32887770efe 0x402387848113 0x18451c823c8137) (w 0x284409f40619292 0x38e000868e814b 0x1be207dc0010e7d 0xc744048843014a)) (q (w 0x1be40a38e8a814b 0x117c099822d03aa 0x108409284590ee6 0x26ec1dc410d8096) (w 0x22ac05541478842 0x22f40a380ab8042 0x7143294147863a 0x1084073804f10ee))))) (q (q (q (q (w 0x494052404f8096 0x51c332804f0042 0x38c04d8635021a 0x12fc104404f81f6) (w 0x10bc0ae812513a6 0x29645e863501ea 0x2b32055c31d0155 0x28c44ba82fb17fe)) (q (w 0x29405540f583ca 0x3ec18e809b117a 0xa0403c898e814b 0x311c016875900ba) (w 0x39c21784ef13a6 0xc0430b40798c6a 0x23c04585a50312 0x1740ee82031352))) (q (q (w 0x544c7845f016e 0x8414580591a6e 0x396c31a81cb00f2 0x16633288631d8a) (w 0xd34157800d131d 0x15b407a86f1045a 0xbcc00082df085e 0x3f2006c635063a)) (q (w 0x1bc4260805d9486 0xc7411683b11466 0x1e409282ae80f3 0x34dc00a846108ca) (w 0x16400680210516 0x3b14052866510c6 0x13c31a834b1cb6 0x38c04d82f30002)))) (q (q (q (w 0x3654580fb063a 0x3ec0bf81250411 0x36545800d0136 0x395200ac1450abd) (w 0x64c01f400d801a 0x1665e38150809f 0x1e626484ff1555 0x12c44c7845f040d)) (q (w 0x1e2052c0fb1a56 0x159c18f4079879e 0x396c03c80210182 0x13c2d38c67014a) (w 0xc7406386351afa 0x34762868901f6 0x34ac2d7404f8136 0x1e472d40a5824a))) (q (q (w 0xc742d38c67014a 0x3b1407d8d7d007e 0x2e40b0800d018e 0x34344809b009e) (w 0x232a006c0551caa 0x84c31e403f83ce 0x2ca027c4a90366 0x64402780810c92)) (q (w 0x14d40b6404f8952 0x13c04f848f026e 0x12a400080131a2a 0x18d4179800d0cae) (w 0x7742d28666801b 0x199c10c81588027 0x32027c4a9044a 0x146c06e400d80aa)))))) (q (q (q (q (w 0x360068e5280f3 0x1352040c51b0151 0x13142a5851f094e 0x104128409f8cb2) (w 0x340208810814b 0x340528001008e 0x2ae0068250814b 0x36a052c0550149)) (q (w 0x41cc40b38ec6 0x39e50880ae8183 0x283a050c0a10f09 0x3c207ec42f155a) (w 0x405040f181d6 0x27bc07589be8143 0x4dc099863c821b 0x23040f58145810a))) (q (q (w 0x440a241478002 0x3ac09b80da8023 0x22d20a2c9ef01d7 0x18d405580111c02) (w 0x316a0a8c0c10142 0x353406683870d3e 0x19ac1218df305b2 0x51c0a880a50002)) (q (w 0x1dec3058125028a 0x28431a80ab0022 0x33631a86010182 0x33444d80111c81) (w 0x28431a80c1001a 0x282008c0c10d0a 0x48405940ab8156 0x27ea066c18d023e)))) (q (q (w 0x4360528001021a 0x65c09981370165 0x440528ce48167 0x47c0528e58823f) (w 0x30405580a10166 0x169c1c387ba8243 0x29437b8a930316 0x36dc1b18dd8828b)) (q (w 0x1ec40088665028a 0x494086811f0242 0x4405080ab0166 0x3040598c8d0182) (w 0x2ac0508011014a 0x4606380c10d0a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,1841990940500246534),(3,1761313),(4,98967590600839),(6,1523767),(7,128657894416490),(8,131956831895584),(9,1058472913676345383),(10,3925317732327529427855651474731282295419043869),(11,657604719695413264),(12,1917106),(13,29233222134314316329594321042099601097795785900042),(14,1581239),(15,8486434630092149047342),(16,1753174),(17,132503030833198),(23,1277980),(25,596758131260429395456966180978),(26,8744725071521108902002),(27,74960558963535814675447922),(28,127008022347799),(29,6604479344181648810009),(30,106115422855214),(31,7261684539446634585135020669067311),(32,1695927),(33,102816619135090),(34,864778000343646241),(35,136352328269855),(36,279803768576604373966018437152),(37,1695883),(38,118209714733110),(39,614090803705735640322612805679),(40,12214255649),(41,864778000343728161),(42,2039994),(43,500954136914040568625366293155679532867616),(44,56829162303914597028922508728223662135),(45,571996912623141076705705459743),(46,8376917446863489460974946200649798),(47,1080993118353334442),(48,39881505337833555902650275569460502575),(51,581901340000759790732034883698),(54,1080969475833340048),(56,8276094665860160089348510792810521),(57,5030631863957386419592982298706034),(59,7932973730296428019826),(60,136903627317395),(61,69520134538887692943245359),(62,11142914320168420458531),(63,12215099446),(64,1121523315238363289),(65,132501755330590),(66,1058469619772219438),(67,8486430115488344629279),(68,20106885910747251165514141654466363426),(70,864793943396466721),(72,9150449838560012861473),(73,106393109969899941500551193),(74,9150296712868308394014),(75,1761395),(76,130869429999517199419834399),(77,16644522142),(78,15704965174),(79,616563962668027952899999015026),(80,1523870),(81,8523409190181364318322),(82,1695930),(83,1058472920455069810),(84,127008090284239),(85,1523894),(86,1080982120619196528),(87,7139990077290772772418038924959776),(88,309521583406453126157295681561),(89,9150598477141006082193),(90,8486470661086244921458),(91,132503030603822),(92,704545),(93,4766829272729370187430001906024479),(94,1080993118353317934),(96,16107962554),(99,1597626),(101,129205167022126),(102,9150598477141006082205),(103,59822521789457141373682874577469112358),(105,9187564043223227007144),(106,824242854582894622),(107,69823399115048315708956810),(108,9150643533480057020530),(109,74960558977053760920043654),(110,118761685459091),(113,136355549806778),(114,58639654561375245726638218),(115,8701735616771951395061977273983008),(116,1121499123834781831),(117,9150458859503632965778),(118,16174948416),(120,55314222920037202179924014),(122,1022603459960624828984276213807),(123,1917109),(124,1035928528602734689),(125,1523776),(126,1040449723704795250),(127,1058470170803527726),(128,8523413693780991590447),(129,127005875159086),(130,97024819964834275916177430),(131,3209981194295308451871),(132,1008911880117485601),(133,1008893188419813409),(135,7933045809333962793113),(136,74961001739456570844454943),(138,103669853607938883508887577),(139,846779546632380530),(140,86748064946293707244830742),(142,581894384839842749094849404950),(145,32154151190583307593406650247561024454675923206173),(147,614089292400855663495697940594),(148,136355549864131),(149,100616522227758),(150,37782510891613025818877974),(159,106394143028113660692848672),(160,4685536234390638774675915426488342),(161,132504104607790),(164,11409866798),(165,202317723639856),(166,1080950782457413665),(167,106114751733806),(170,12987070831176561827872),(171,97318121644078),(177,36574286124867380379582496),(178,128656685260831),(179,1062978718233223214),(181,3925101312742167678799194081404364583195639833),(182,8670987639222432776239),(183,557138005042184794979787841566),(184,873778601320824878),(185,8523413684433464639535),(186,129205166981166),(187,8486470648441726771297),(189,106114953125934),(190,1008911880117420065),(192,8670938091376771743790),(194,8486331036855090610223),(195,1085468126920122414),(199,128658296512614),(202,8486470661088258187311),(204,132505043869767),(205,98967590600750),(206,1062978719843835950),(207,842274297670320242),(208,7121285486749087408273),(209,127005002620974),(210,103916399624238),(213,6899793932026177134622),(214,1085466478256726062),(219,12323339334091253866566),(220,1612415116274950179),(221,873790146729820294),(222,873801143859421230),(223,129205704024110),(224,124804368777350),(225,945830146903646297),(227,824250549150687278),(228,132503701921838),(230,873797843311214726),(233,8301746485477669019678),(235,1080993118689026162),(236,128653464829999),(237,71032915266509249379713071),(239,86446092236734625036640287),(240,8671005645374336581678),(241,71032952232041246001872943),(248,7600932343567262761094),(250,581890458266291085233161035922),(256,111229809345525637985206319),(260,12483526684),(261,1612345298024603689),(266,100617193595030),(269,123705662242846),(272,1121523315238363330),(279,299615645461891771488432029721),(281,238046415151126),(283,1053968770467029063),(284,6936818045460558168178),(293,129208119550066),(294,10994750418568285085706),(295,869296444452053127),(300,129204227285038),(306,7464540824947335655428507786666014),(316,1916979),(322,115461137539186),(324,12987566287609920192544),(327,69822624248208381566926986),(330,1058448726903808046),(343,105565599793213),(344,1085485721588998279),(349,74961665952865759953879190),(350,15704719384),(352,102816485367922),(355,102816619585650),(356,5030631862445970836595770831593519),(357,1017931725836279922),(359,116561924391106),(360,1860034478551072799),(365,1950106471098482719),(369,124259243827314),(370,571990865042068541509279670294),(376,1017931725500735602),(378,7261716728910819167369514036420638),(383,1008911880251703329),(402,13023964330318157512736),(404,15705063571),(409,7084369466306188484638),(410,963870386419859479),(412,1053965470992179231),(421,1523813),(444,124259243802738),(445,102816619053134),(452,127247965455200005283831830),(456,8855495607955443761286),(461,15705161806),(464,1058472920454709362),(465,1058472920454586482),(470,977399330331181209),(474,1805998431794724936),(477,3210102802481504583711),(483,279805581116675472230868787222),(491,9150296712869919252510),(493,14942425704640249831496),(505,7600923336368410181665),(506,299615645461932311582196629529),(507,9150602992287317287026),(512,1013426478418354370),(513,67797767440828522424378891775988981789),(515,517519691585273118271856623762),(527,128657626120331),(530,15052993577442018517068),(532,995408228329332872),(534,968391028141899890),(535,14430134386),(545,1013429227600052418),(547,11437526309087280939033),(563,11409891374),(567,15200626076826045120544),(568,124258907758706),(573,1695939),(574,12987052816778589241376),(576,132506252337354),(581,134154512908402),(584,127008760848519),(586,869297544567799922),(590,2398346976348357255190),(591,7261716728910819203424703360581662),(595,14295916658),(596,129208120270962),(600,15772287183),(601,7158178972145177116786),(602,1121515618656944322),(603,121510599205058),(607,4612122915974116999197),(610,136905641074802),(611,134705946730703),(615,15436898419),(617,1121515617918664857),(626,1117016966630621298),(634,9150548930945954291766),(638,842273746773524594),(654,98968060395688),(669,124259646742642),(683,124259109585010),(696,194621209395299),(698,87421443252359),(700,1085484072456282306),(701,1085496717980688557),(707,842273747646120104),(711,1917111),(727,702645114417717281),(731,71032952232058840738758770),(733,1117024664621293736),(735,118761685311602),(739,134155586953330),(740,1117020816129196200),(745,309521583996816496009782427728),(746,1117015867252736089),(749,842274297670066290),(756,14362239062),(757,100616656593031),(758,1099002566443196530),(763,131957301805228),(765,129206173704365),(767,846779546565165170),(777,1098993770350174322),(786,8670816494190054449266),(787,118761685434482),(788,118211527385202),(789,1017916332539568242),(794,1523827),(795,954878033860771985),(797,1138803),(798,9150458839161258426482),(799,102265185525790),(800,136355885252788),(803,9150602976892342558834),(804,15167807602),(805,871584749322576784880501506073),(809,120960709116018),(813,1058472920119394418),(814,15705047104),(822,1917043),(826,1121514514984001650),(831,131957167767759),(832,896319142465953906),(840,1013428123927109746),(843,8375772172352155369586),(845,15089887040847405711394),(846,3449143),(848,3514655),(853,3547417),(854,3416349),(856,3383583),(860,9150593972441799458873),(863,34155733468823776722993184),(864,102815948218414),(866,1801508028320399418),(867,4612122915974116933661),(868,4178651781483321457139046485983264),(870,1117015867454496920),(873,3350827),(874,19647258394225192691089440),(876,3481903),(879,871584748658485019619367772192),(880,9150449851754554531870),(882,1058469621786099919),(883,3579082725447983947798),(886,3547447),(889,74962034928279629717749874),(893,3547457),(901,113258019545119),(911,11437373169657520209951),(915,9150666030035837517881),(922,711649014735487006),(946,1116972981198831736),(952,3209985700644520198175),(957,15705358563),(1061,927827290380312637),(1067,34156139261156903793066016),(1072,123617277192009961460531234),(1084,136901412257846),(1085,108202661326189092844003375),(1163,1117005965338992671),(1167,927841589400092719),(1169,129207784317098),(1192,1116998272919207993),(1204,11806461196059701379097),(1205,12322934001327489499206),(1210,3383655),(1212,1445703312832987167),(1213,176473763995670),(1216,4464580488031405129753),(1221,118210990121095),(1223,12483428368),(1228,299615645461932312132019552281),(1242,129207381934287),(1245,118211393175687),(1249,96722920871102612439957536),(1253,3547423),(1256,11142297321521979711530),(1258,13893156945),(1260,11806425149669892284448),(1267,1008911880251637793),(1276,299615645461891771489036132384),(1279,927825089276403736),(1280,36574175493949131160223792),(1282,7464496241572475404430595062095889),(1288,3514721),(1289,8486322015906839584791),(1290,1445708812874547232),(1291,3481935),(1292,3514703),(1296,80273610948732),(1297,7121285486748886106257),(1304,3383607),(1305,36574286084320138514333728),(1307,19647073926779507122053142),(1309,2066283055127843823638),(1310,3449175),(1312,3247018808625517027350),(1313,3383639),(1318,9150593984536427307062),(1332,3383631),(1337,8486430102296889712670),(1339,12987052816778924843040),(1345,13208413754460270542886),(1349,15033909344),(1353,3481969),(1357,127007553347719),(1369,13872496542762679066649),(1370,1400686012351053880),(1372,888878731603387024313852297264),(1373,9150639008432972570679),(1378,13893214406),(1385,16644915320),(1386,15772434571),(1387,15772278982),(1391,279794095952431733781381193750),(1392,19647258430258388293386262),(1394,1008893187614048303),(1400,100616052662425),(1405,3449191),(1411,299615645461810701747874029590),(1415,1080977170870698031),(1418,968389382498336903),(1420,1116998273120706712),(1424,31435871654542306642878486),(1431,3023201),(1438,12986944727638752886809),(1441,19647110851799450076315670),(1445,11806479192864883736605),(1455,3579064711049474465814),(1457,1040449725517127830),(1460,927841582420713503),(1461,4464548965583463874585),(1463,29319698112943136233275424),(1469,128652659474566),(1471,7600770207383070752815),(1473,116010826260627),(1478,927841588460568607),(1481,279807093454708262015361998880),(1483,1080949679992610877),(1490,118761685926023),(1492,36573843362462369485094944),(1493,15906521293),(1496,1288077325875019807),(1499,15436873824),(1509,129207381934285),(1533,136355885252797),(1537,972895730502393991),(1551,2398324453952576544793),(1555,1035941176475836487),(1560,711654512695975969),(1562,11843201539279130247199),(1565,571996609764109550677930729494),(1569,1121496924475826326),(1571,8486470663288824971398),(1583,67707557569739948162424879),(1587,12483493912),(1589,240186664156269352916145717279),(1596,864776896872423488),(1608,113260302041135),(1610,37783396393906147640672288),(1611,1008919576832639023),(1614,12987070831177165439005),(1615,1085496717980573866),(1618,8855365002462174257199),(1619,1008893188419747873),(1620,927847086958313519),(1640,102816753819818),(1653,53199082463666751790989448),(1659,65289927304997658451706002),(1666,96722920708922994317451296),(1671,113262248116302),(1674,1058472916629209118),(1678,819723307741077527),(1679,8855364996965891448886),(1682,1008892086759727135),(1688,13577312604388730609711),(1689,108202698242195238399959087),(1691,1035941172315086919),(1695,1117019159747502185),(1714,124806650757288),(1716,10604142622),(1729,15503441950),(1735,1035941174596911151),(1737,8486430115490425069607),(1749,15705309280),(1750,8486213926217247629345),(1754,127007485648977),(1755,11806425149670160719904),(1764,16108044400),(1766,8154420235271450837128),(1769,9150512907648506642489),(1788,128655343992862),(1794,1008893188419584033),(1796,15704768542),(1819,1116978477548707933),(1820,1080949679992873053),(1823,927847080649941023),(1829,12953026672),(1830,106113476198430),(1832,69521167673662056447795350),(1833,1917114),(1834,16644522104),(1837,13825949774),(1838,571996609764109550677863374870),(1843,1008911880251736097),(1844,8855364983771751915550),(1845,11806425149670160793647),(1847,96723215973969593341706272),(1854,11812552750),(1856,113262785183791),(1864,96718677764131256539545629),(1874,1400667868462891030),(1880,96722736381093845670412320),(1884,34154552728566677006180377),(1886,12987016787981637378080),(1890,15436562534),(1891,12618009843414642122777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577099 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x11c31f8d151bf1 0x4dc03940478002 0x11c31a8e530022 0x30434280110156) (w 0x30434280110252 0x26c05980e28023 0x11e006801100a2 0x33407d8af10b5d)) (q (w 0x26c006805102c2 0x15402380e30022 0x5540384011818e 0x4cc07c8764808f) (w 0x36a02ac575026e 0x282038c1370266 0x2dbc5454073824a 0x1054045845f1cb6))) (q (q (w 0x2c6410a865300c6 0xd3c0d882bb0d9a 0xf2c013815f021e 0x394462384ef050a) (w 0x189c217813709e2 0x284055800101de 0x9e0398635014a 0x172031c57500e1)) (q (w 0x1bc42a0853d0b5a 0xcac4b48b6b1752 0x1a44c7805518ce 0x3b1407c84f901e2) (w 0xd2c72a82091516 0xabc07d8e5b184e 0x2ac00080270042 0x1cc05280a10c6a)))) (q (q (q (w 0x40a013c0110d12 0x156050813301d6 0xc4c519853508e1 0x13e456a828f02da) (w 0x2a2c7298e550952 0x1cc157805501f6 0x407e80210266 0x28405580270c6a)) (q (w 0x422013c0110d12 0x4039817d00c6 0x3401380510142 0x4434180110d12) (w 0x361a88001818e 0x4600084cf0179 0x12546b2814f1cf9 0x405e80cb007a))) (q (q (w 0x31e456b86c8804f 0x4bc01682811cce 0x169c0a48e7d03c2 0x233c46988c71196) (w 0x40658011004e 0x231c0e3817480ab 0x402a801d11a6 0x32c210801e80ab)) (q (w 0x2ec48d401f8002 0x226c05688290e4e 0x1a3a02ec001070a 0x7a02ac055070a) (w 0x108407f84cf06f6 0x1b9a00fc001089e 0x399c63c802101a2 0x784234812f0302))))) (q (q (q (q (w 0x22244678815118e 0x18e000801f1186 0x6041c689790041 0x4bc68782811096) (w 0x32c447881b1cfa 0x7c02a868700c6 0x48a034c0010022 0x6e4302814b04aa)) (q (w 0x1d9c758838d0416 0x13dc37d8afb0e6e 0x1c8c38e8a6909e6 0xf3c234896b0d7e) (w 0xd7434b40718002 0x17842fb88571756 0x2f406581670bf6 0x4b2039c0010502))) (q (q (w 0x1c4412894d1426 0x15b42348073082a 0x1c60008281017a 0x226c41489791385) (w 0x6040108bb700e2 0x4ec140802f0722 0x32c0348e7d025e 0x1543438063027a)) (q (w 0x1a1c04680010022 0x18e00080550022 0x69412f80e90721 0x2f426785ff0276) (w 0x32c02a8063027a 0x5a40d540558002 0x4bc00040639862 0x18e031800080d3)))) (q (q (q (w 0x2038c2c10001 0x8d4000407386e6 0x23606580008117 0x204dc4b30001) (w 0x4ec00040a1827a 0x2ae09c8000814b 0x2059c1350001 0xd5400040c186b2)) (q (w 0x32e0988000818f 0x2066c35b0001 0xdd400040db858e 0x3a627e800081c7) (w 0x2075c00d0d89 0x5d4000407b80f6 0x3c6668800081df 0x207dc5870001))) (q (q (w 0x67c00040fd8bda 0x40e309800081ff 0x2084c1810001 0x18ac000410d8c4a) (w 0x47e6878000821f 0x2090c6c10001 0x288c00041238342 0x4a63238000824b)) (q (w 0x2096c19d0001 0xdec000403d807a 0x4c60d28000825f 0x2099c2390001) (w 0x1a0400041358af6 0x4e61658000826f 0x209dc4950001 0x6f400040bd817a)))))) (q (q (q (q (q (w 0x51614a8000827b 0x20a3c1bf0001 0x34126414b8bb6 0x53e0e48000801b) (w 0x20a8c1f50001 0x2b400040438086 0x45e08b8000815b 0x66a000c0bb0001)) (q (w 0x15433640bb88ce 0x198c18e88d482a7 0x566060801882ab 0xfdc01b415d80aa) (w 0xde21782f105c6 0x34415e84fb0231 0x6bc01084071762 0xf424c80690c52))) (q (q (w 0x2ec562845b0242 0x2dec0a4802d0052 0x3dc04e8dab1c12 0x54c02a804b0652) (w 0x14ec20f402982ba 0x171c21780370c82 0x19542df402d85c6 0x171c01680a10136)) (q (w 0x54c02a877b06f2 0x285c0db8536807b 0x1b9c35b849b0a72 0x11a40688bb10776) (w 0x36ac1cd8e09046e 0xf4010809d1b92 0xba014c0550052 0xa46d5806900c6)))) (q (q (q (w 0x198c702402980aa 0x1542c78028807b 0x15604680188053 0x152031c08d0cd9) (w 0x183c73e40558182 0x15401484cf025a 0x22245d888148177 0x46637d89cb071a)) (q (w 0x207c35c8001118d 0x4643a186df1126 0xe0c0e681090042 0x4c41408143016e) (w 0x2841ae8069014a 0x6b473e4001819a 0x2ec000811980e2 0x154014814f003e))) (q (q (w 0x6205dc66d0003 0x15400080bb0232 0x2dc09e40018052 0xa4000868b13ce) (w 0x434180288003 0x51409583068003 0x3341c180f1039a 0x29473e802301f6)) (q (w 0x2340c380690142 0x4014858f003a 0x8e02e88ce8003 0x44a014c0c70031) (w 0x176046814501e2 0x202bc0571d79 0x2de34680018156 0x1fc3f58b4b1141))))) (q (q (q (q (w 0x248c73e407f9112 0x18e031866d099e 0x4008c6890021 0x31e00f81588177) (w 0x77470481070139 0xa406682b70292 0x1dec031802d0042 0x222200fc01f018e)) (q (w 0xcd44a8849d1476 0x31c0d4805c818f 0xbac07781dd004a 0xd7412f838300da) (w 0x9640ab851c804b 0x1b65d88b8c80bb 0x1bc403f81110ee1 0x1c402e806d0d62))) (q (q (w 0x23401280cd056e 0x9608480210502 0x20bc02ec5a71571 0x20b417a8333102a) (w 0x8c0108025104a 0xe44013856d0212 0x29473e8281017a 0x18c00080690142)) (q (w 0x4344801f011a 0x2aea011c159003f 0x2743b8802582aa 0xa406682b715a6) (w 0xb401180b70042 0x3824031801f0ef6 0x4ec0bd401f803e 0x2ec0348e7d008a)))) (q (q (q (w 0x14a011c08d003e 0x8c336402780d2 0xa603480448047 0x1a1400f8023016e) (w 0x234a00fc0ab0002 0x44097402380b2 0x4600f8001089e 0x21405280a103e1)) (q (w 0x6008801f0002 0x6000858f003d 0x392008c12b0375 0x2cc06580110182) (w 0x440a4801f0002 0x400f80b30196 0x4661a838a8003 0x29405081a302e1))) (q (q (w 0x1c2a000c00100aa 0x32a4000401f8cc2 0x14e03a8dd2808b 0x137c1e58ad71a6d) (w 0x1a7451e82fd0c3e 0x3440f28bb10d6a 0x17a44a6882f1142 0x1560008661012e)) (q (w 0x2864508876700ad 0x6d403e883c80af 0x15602a866c80b3 0x111c27f83211569) (w 0x7e00f800080c7 0x2882036c0551b06 0x18ec56b80a507ce 0x15403686610cda))))))) (q (q (q (q (q (q (w 0x47471b828880ab 0x1214052801680db 0x12c56b84b107ce 0x1c603487ea802f) (w 0x35a203ec0750001 0x21841c5401f803e 0x11c141828702d6 0x24e203fc6f10e6e)) (q (w 0x2162be857f1a62 0x7e02a8041003d 0x9a020c70b0001 0x3492013c01f0cc2) (w 0x1a34034801f0cc2 0x1ef200fcd69004e 0xc6c3f087db1d22 0x2ac00f40279a0a))) (q (q (w 0xe8409c80f2803f 0xb6c48f40558952 0x5cc1e584dd0e66 0x7c00084a91a2a) (w 0xe8c02a408d8042 0x1d46c98eb880ab 0x7c03e812e812f 0x1d435881de8167)) (q (w 0x2de58789d90de2 0x1f43e7831b111d 0x471f80b70177 0xbfc00f80551a2a) (w 0x2dc71f40bd8d06 0x16f42db40b785fe 0x139406c83bf0012 0x1f3a063c4a9026a)))) (q (q (q (w 0x1aac48088470036 0x1ac03a86fb1396 0x31c24d84db0e66 0x175404680b7008a) (w 0x417f80bd12a2 0x15419a80211a2a 0x4144ec401b803e 0x1f4484888f121a)) (q (w 0x7c68a8001008a 0x23600f802880d7 0x2544046868900d5 0x15419a801b0d0a) (w 0x25c447401b803e 0x207a04bc0750f9e 0x284404b881b015e 0x6c65489d90df2))) (q (q (w 0x7c05682ff0002 0x1efc18d8810812f 0x25c02280af8176 0x1d7c55980ce812f) (w 0xe2c43086730e9a 0xa1c3ab87810de2 0xbec60f82331462 0x364c482890f018a)) (q (w 0x211c47f87cf111e 0x173400f807d1202 0x1fa05bc5f90002 0x2ee51b82fb1462) (w 0xadc07a856d06f1 0x1fc51882f7085e 0x20bc410880b003e 0xa03fc00103ca))))) (q (q (q (q (w 0x1be4508804700de 0x30c064807f071e 0x209441781e50176 0x1efc40d881f1022) (w 0x405b880b1042 0x32a417f8097015e 0x2cf2001c0010036 0x8cc00887430cf2)) (q (w 0x1f3c4478d93121e 0x46000807511fe 0x209441781e50175 0x1efc40d881f1022) (w 0x4008880b1042 0xc0108335015e 0x6c00082ff1952 0x307c3448ca48007))) (q (q (w 0x1f43e7888f1b26 0x6c00180450002 0x28dc146821a8023 0x19c19a40478002) (w 0x20940f28047017e 0x7c00887bf1022 0x6c00180450002 0x232c08a80228023)) (q (w 0x1a2403040238f92 0x36b41e78b21160e 0x1a144a880910046 0x2e402883f3066a) (w 0x6c0018011000e 0x327c06940038002 0x7cc1768bfb00be 0x2e0c07f811702a2)))) (q (q (q (w 0x196c07e810f0aae 0x4600f80db0952 0x1be200dc13709dd 0x7c00089d901ce) (w 0x3e40bb801a8047 0x20a4341882d085e 0x4400f812f0046 0x20c414401b903e)) (q (w 0x4bc27d80490162 0x2072011c001003e 0x7c02180230036 0xe0a00dc81f0f7e) (w 0x8e0e881cf00d2 0x6c189807b022e 0x7c17f80450166 0x6e00180110002))) (q (q (w 0x12600180b31029 0x5bc39a85111805 0x7c0218001032a 0x20b41eb89f880a3) (w 0x284028881d0d0a 0x20a400888250002 0x12405981d30d12 0x39aa028c0030036)) (q (w 0x28043c086770df6 0xf5c14685a70ca2 0x36b40598829012a 0x2e434280910092) (w 0x4400d868900a2 0x7c00080030086 0x6e13c8ade8007 0xc024c07d0735)))))) (q (q (q (q (q (w 0x1440018e0880a3 0x4c32840038156 0x290c376877705f6 0x39741e58ec70e66) (w 0x6a009c4fb0952 0x7c3e988930072 0xbe2003c001000e 0x16c46340399d4a)) (q (w 0x27542b04051902a 0x276400386f91422 0x408080ad00a2 0x254405484f107c6) (w 0x7c001844f025e 0x4bc0288100800f 0x400f8003089e 0xac404d801880a3))) (q (q (w 0x404032805b0f5a 0x12c000844f025e 0x884001405f803e 0x400d8dc880c3) (w 0x7c0eb801b857a 0x75c227812f013a 0x18419a865d003e 0xc0eb844f025e)) (q (w 0x1d5a030c683003e 0x2054444803f0466 0x7c227812f0002 0x1a44bd8026807f) (w 0x13ec5af40278002 0x9c3e2887908be 0xcd401f80210962 0x12c05283911376)))) (q (q (q (w 0x7c227812f0842 0xc030867f0ada 0x20a41e3882480cf 0xfc03387bf1022) (w 0x15b41c889bb066a 0x4bc210867f014a 0xc025801f089e 0x194a033c0610002)) (q (w 0xf9420c8457096e 0xde467b809b096a 0x113c097842f0272 0x27203dc04b003e) (w 0x1ec19a865d0036 0x113c09780670ef6 0x1a0c030801f0006 0x144562844280c3))) (q (q (w 0x14600180a907c6 0x113c09781411111 0x25440288021003e 0x2224062806111a6) (w 0x7c001844f025e 0x28ea028c8150f92 0x31402888cb03ca 0x440a87c91112)) (q (w 0x113c097806112a2 0x1a028c01f0006 0x40ed80a300be 0xc227812f00c2) (w 0x5c0eb4007803e 0x11f462f4017803e 0x39bc54d868908be 0xe2404d86f50e76))))) (q (q (q (q (w 0x400d8ad30032 0x27400f844f025e 0x8419a8065002e 0x2544000804b000e) (w 0xc227812f00c2 0x3822003c051003e 0x1e00f80071a2a 0x108405289bb0c79)) (q (w 0x184001801f0096 0x4bc03080070de6 0x5e00f8003089e 0x12041e585d51481) (w 0x17e210802115ae 0x226a013c003004e 0x47411788930902 0x1f1444b889f09ea))) (q (q (w 0x4bc0108421004e 0x400f8003089e 0x18400b8335000e 0x7c001844f025e) (w 0x2844049402780a2 0x1a2437583cb1b56 0x13fc15b871f0072 0x6c56982bd0032)) (q (w 0x8419a8027013a 0x1840288951002e 0x7c001844f025e 0x284464a864a802f) (w 0xbec40f86eb0a12 0x6e417882d008e 0x10bc0528b150e69 0x6c05f83350096)))) (q (q (q (w 0x1efc408882503ca 0x25440288007002e 0x113c097800100c2 0x2ac046801f0006) (w 0x1e6c780008007 0x41908013192d 0x245c4ff8b69003e 0x1543468021066a)) (q (w 0x7c00086871a2a 0xa009c003003a 0x1f448640178d0e 0x1d5c2ca85a70037) (w 0x40f280c50466 0x1c01b856d13fe 0x4009801d0142 0x7c001868b015a))) (q (q (w 0xfd440f4007802e 0x1efc40d8825105a 0x1a2c0568013000e 0x13400b801f0006) (w 0x1e001801d003e 0x8cc338874314ed 0x243447f890f00c6 0x27fc00080751b26)) (q (w 0x9e001801d0002 0x20b440f81151d8d 0x9c3df8a73104a 0xcd400b891f0002) (w 0x7400080070042 0xc34680130006 0x4e0c7894c800f 0x1c70480070091)))))))) (q (q (q (q (q (q (q (w 0x7c34581d6800f 0x6401d82bc804f 0xc343802715a6 0x1c0138e09000e) (w 0x74013809d0006 0xe4201dc0070006 0x12c21080a51376 0xc003868b008f)) (q (w 0xc00e801f0de6 0x1b2028c0170076 0x15603486b10e6e 0x17c164406182b6) (w 0xec003800100c2 0xc00e83350042 0x392a02fc051002e 0x79433189811a7e))) (q (q (w 0x2b4c15e8013001e 0x4028802100be 0x1a3400b803b0006 0x266472640518006) (w 0x1a3440f84b108be 0x20944168e090642 0x1c00180510f7e 0x224a01dc0170076)) (q (w 0x1a340108335023a 0x1c00f809d009a 0xec00b889f1022 0x1e0558003003a) (w 0x1a3400380690215 0x29a001c0ab0006 0x14c0354007803e 0x21c63540178002)))) (q (q (q (w 0x136363890e8077 0x1463aa897500ad 0x1da029cb0f0001 0xc33a80790142) (w 0x16fc5bf4057803e 0x17e00f80a10002 0x32542ae832502c5 0x34402a8bb080c3)) (q (w 0x2e5c00a8c9c80ab 0x564ad89c31c72 0x21400a8e910081 0x560008e3f1a0a) (w 0x231c4958e911261 0x1bc439b8059002a 0x1ac43568a930db2 0x45d886b30d6e))) (q (q (w 0x3454034891f005e 0x15c0108001003e 0x2184212855c802b 0x1bc42378db70cf2) (w 0x243c119874305a2 0xc6403a8901108e 0x11464b828d0076 0x8400080d100a6)) (q (w 0x5402b8001123e 0x2e4c00686d48077 0x1bc1ed86d310c2 0x16a42d5874b0e9a) (w 0x21ec1468d330ae2 0x206c41781e500a2 0x204440f88251052 0xec4058821102a))))) (q (q (q (q (w 0x7c02b8021002a 0x3634780010b9a 0x150c04283b501d5 0x2a4c27b84f30a82) (w 0x1adc5af86e7005e 0x7c0008bb100d2 0xfc5db80d10b9a 0x2854748401581a2)) (q (w 0x2284038803b8a86 0x5444488931136 0x11c0eb80010042 0x116422f867f0ada) (w 0x560068421003e 0xec01fc0690fc5 0x205440f8829105e 0x422c845f002a))) (q (q (w 0x182006c00d0842 0x1ccc26e401589f2 0x13e461d80990796 0x1a0c00d80d1063a) (w 0x11464b801f0952 0x8400f8d150002 0x448f800d000e 0x325c03a804c8037)) (q (w 0x172430b82811952 0x122c25b864103a2 0x1a40608bcb005e 0xd401984f1075a) (w 0x3845d2898b085a 0x7c21780b50c7a 0x405086830006 0x374c00a890c806b)))) (q (q (q (w 0x2edc71f807d121e 0x6c01a80210002 0xfa01ac00d0d06 0x2d431e81c3097e) (w 0x20bc00a8021085e 0x2054370881f105a 0x7c00d80a1006a 0x6e00686830006)) (q (w 0x131c2ee80c10915 0x11642bc860d094e 0x7c006801b0842 0x310c06f8390801b) (w 0x1a3c00f80db0006 0x54059882c8037 0x172430b80ed176e 0x14d40818bfb077e))) (q (q (w 0xcc2ee825f0042 0x359404585f1021a 0x17ac0948313065e 0x10c008814b01be) (w 0x28400d86830c7a 0xc00f800d014a 0x1b6c3508bb0801b 0x5e06880168037)) (q (w 0x1d45188d9305f5 0x245c18e89d90de2 0x4cc01181848067 0x4621833d01be) (w 0x4400f80db0006 0xd6342800c8047 0x344000803300a5 0x247c01a80168067)))))) (q (q (q (q (q (w 0x1c010868903ae 0x5e006801f0002 0x12c420084a70dc9 0x3400f8045007f) (w 0x374050863c8083 0xc00f86910a2a 0x247c3448032808b 0x114010803f0002)) (q (w 0x3400f80170082 0x7c01f4017806a 0x127c146805c8067 0x20b4022868900a6) (w 0xcc41786850dc2 0x20940f28815001a 0x5c408801f1a2a 0x2ae454140178002))) (q (q (w 0xc2c53981dd0626 0x11406a881d01d2 0x113c06d80030142 0x41468043025e) (w 0x1a24414882d0b4e 0x20540088825003e 0x3400b80230166 0x1974006c01f0052)) (q (w 0xc04080488023 0x20046da803a802f 0x1a6c201402392aa 0xc6418a85e51422) (w 0xe3457088570df2 0x2cbc100403381a2 0x197c34d85a50806 0xdb45a183130632)))) (q (q (q (w 0xb3c262803306d2 0x1eec22f847f09a6 0x20240328a9b158a 0x8c331894310c6) (w 0x594025809b07ce 0x646e482b7051a 0x344000801f0006 0x1a0c6d580170042)) (q (w 0x19404f87ba802f 0x8e0008003003e 0x198c032809f0f65 0x7c03a839b0046) (w 0x5e00b80010006 0x19d4011c0a116f5 0xce194801f0006 0x79401981070041))) (q (q (w 0x400c8013056e 0x460068011002e 0x3824008800d0139 0xa345a14011801a) (w 0x646e4831d056e 0x16c0b2401795a6 0xce00f8001005a 0x11f2012c02515a5)) (q (w 0x1cec1e5839b13aa 0x941c4803900ea 0xcc01080d109f2 0x2b4c00c8dab056e) (w 0x44006801f0002 0x1eea019c00d013a 0x19401c890f0332 0x13e415b8075002a))))) (q (q (q (q (w 0x646d58025002e 0x432e80d115a6 0x7c0168021013a 0x44019800d0ef6) (w 0x440068e088023 0xce2008c00d0b1e 0x347048011001a 0x7c34880228023)) (q (w 0x5a00ac3290006 0x5401080d10d12 0x27400880010d0a 0x34704800d0cba) (w 0x342c7801f0052 0x16ec047400d8156 0x46c1a1839703c6 0x1a2c0278003034e))) (q (q (w 0x3400e8001003e 0x7c25484911922 0x192431e81270002 0x12a412580070d0e) (w 0x32003c01f001a 0x12470440118d0e 0x2f2a003c007002b 0x17c01883ad0852)) (q (w 0x10bc05a80a10c7a 0x340d38007003e 0x33aa00bc0110006 0x93c00482ad0246) (w 0x340d380050062 0x347c04440058006 0x226c44f8897149a 0xadc3b88835111e)))) (q (q (q (w 0x22c0668bb70626 0x69c00f80e3024a 0x3400e80210006 0x241400d89d08013) (w 0x8a41408075123e 0x14039813b073a 0x69c000801f049e 0x66006801d0006)) (q (w 0x2400c8075023d 0x4400b80210002 0x1442cb4009800e 0x20a453981e50b4e) (w 0x207c40d8825105a 0x7400380011022 0x442e68009001a 0x3434580170042))) (q (q (w 0x20b427c85d28013 0x5a47348543104a 0x38140a6802f176e 0x84003801100d2) (w 0x343458009002e 0x2ac0008c91002a 0x1dec06b8b62800f 0x10bc0238011006e)) (q (w 0x3400e8003003e 0x5600380098096 0x2dec06884f905c9 0x3824194809d15a6) (w 0x340038027003a 0x4400a80210096 0x1c0138dab000e 0x37344da4017801a))))))) (q (q (q (q (w 0x18dc56b84a70056 0x2940e084b10062 0x340d3801f0cfe 0x66003804b0006) (w 0x1e0432883130249 0x169c11984f9000a 0x2b4c07b8b7b01a2 0x4c6e48329013a)) (q (w 0x340d3801d1c12 0x84003804b0006 0x5c00c80150022 0xf2001c0191b56) (w 0xc006800f00d2 0x76400040038032 0x1f8c16d87ea800b 0x12007c00d003a))) (q (q (w 0x3401380058006 0x34741324013800e 0x290c549854309b6 0x1d0c39b873d001e) (w 0x26d427c813f0936 0x2b9400885391c6e 0x2401080010026 0xc006801d000e)) (q (w 0x226c502889e801f 0x2a4c13280550f3e 0x117c007855f0e7a 0x4c57280110962) (w 0x1c00480210002 0x14001800d003a 0x1a4653400180d2 0x3434580030002)))) (q (q (w 0x6006868d0156 0x3a0400040038016 0x140a38b7a800b 0x29400180a10002) (w 0x11ec00040038156 0x6 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h7 h59 h61 h77 h95 h109 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3956,(R u1 Z14 1),(R u1 Z14 1)⟩,Z966,(R u98 Z1827 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z392,Z4031,Z392,Z392⟩,Z1182,Z2045,(R Z3203 u64 64)⟩,⟨⟨Z593,Z4106,Z593,Z593⟩,Z1370,Z2235,Z3633⟩,⟨Z794,(R Z1551 u126 126),(R u34 (R u18 Z2561 18) 34),Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3973,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),(R u109 Z1892 109),Z2946⟩,⟨⟨(R u65 Z440 65),(R Z4049 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,(R u109 Z2091 109),Z3337⟩,⟨⟨(R u77 Z646 77),(R Z4123 u126 126),(R u77 Z646 77),(R u77 Z646 77)⟩,Z1404,Z2266,Z3686⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3989,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1070,(R u98 Z1942 98),(R Z3017 u126 126)⟩,⟨⟨Z513,Z4066,Z513,Z513⟩,Z1268,(R u34 Z2134 34),Z3491⟩,⟨⟨Z690,Z4150,Z690,Z690⟩,Z1436,Z2344,Z3763⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2682,Z3921⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4014,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),Z2013,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z547,Z4086,Z547,Z547⟩,(R u82 Z1322 82),Z2198,Z3559⟩,⟨⟨Z777,(R Z4167 u126 126),Z777,Z777⟩,Z1502,(R (R Z2460 u47 47) u64 64),Z3813⟩,⟨Z924,Z1782,Z2753,(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3960 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),(R u98 Z1837 98),(R Z2885 u64 64)⟩,⟨⟨(R Z401 u71 71),Z4035,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1189,Z2053,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z605,Z4110,Z605,Z605⟩,(R (R Z1389 u95 95) u123 123),Z2242,Z3641⟩,⟨Z805,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3872⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z1901,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4053,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,(R u109 Z2102 109),Z3437⟩,⟨⟨(R u109 (R u77 Z651 77) 109),Z4136,(R u109 (R u77 Z651 77) 109),(R u109 (R u77 Z651 77) 109)⟩,Z1412,Z2270,Z3706⟩,⟨Z821,(R u98 (R u65 Z1689 65) 98),Z2653,Z3906⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3994,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,(R u98 Z1949 98),Z3087⟩,⟨⟨Z520,Z4072,Z520,Z520⟩,Z1277,(R u98 Z2152 98),Z3500⟩,⟨⟨(R u77 Z702 77),Z4154,(R u77 Z702 77),(R u77 Z702 77)⟩,Z1442,(R u109 Z2359 109),Z3771⟩,⟨(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),Z2697,Z3925⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4018,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1121 82),Z2019,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z554,Z4092,Z554,Z554⟩,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3577⟩,⟨Z781,Z1512,(R u128 Z2478 128),Z3828⟩,⟨Z940,Z1792,Z2768,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3964,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z983 18),(R u98 Z1841 98),(R u128 Z2902 128)⟩,⟨⟨Z405,Z4039,Z405,Z405⟩,Z1197,Z2058,Z3317⟩,⟨⟨Z611,Z4115,Z611,Z611⟩,(R (R Z1393 u95 95) u123 123),Z2254,Z3649⟩,⟨Z809,(R u128 Z1645 128),Z2604,Z3878⟩⟩,⟨⟨⟨Z172,Z3981,Z172,Z172⟩,Z1053,(R u34 Z1916 34),Z2966⟩,⟨⟨Z471,Z4058,Z471,Z471⟩,Z1230,Z2114,Z3460⟩,⟨⟨(R u77 Z656 77),(R Z4140 u126 126),(R u77 Z656 77),(R u77 Z656 77)⟩,Z1424,(R u109 (R u77 Z2309 77) 109),Z3722⟩,⟨Z829,(R u34 Z1720 34),Z2665,Z3912⟩⟩,⟨⟨⟨Z275,Z4004,Z275,Z275⟩,(R u18 Z1088 18),(R u7 Z1965 7),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z531,Z4076,Z531,Z531⟩,Z1287,(R u98 Z2160 98),Z3521⟩,⟨⟨Z714,Z4159,Z714,Z714⟩,Z1447,Z2370,Z3787⟩,⟨(R u82 Z907 82),Z1768,Z2719,Z3929⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4022,(R u7 Z318 7),(R u7 Z318 7)⟩,(R (R Z1151 u31 31) u55 55),Z2028,(R u61 Z3183 61)⟩,⟨⟨Z558,Z4096,Z558,Z558⟩,Z1337,Z2223,Z3614⟩,⟨Z785,Z1516,Z2513,Z3832⟩,⟨Z951,Z1796,Z2783,Z3947⟩⟩⟩,⟨⟨⟨⟨Z88,Z3968,Z88,Z88⟩,(R u82 Z999 82),(R u109 Z1880 109),Z2912⟩,⟨⟨(R u1 Z420 1),Z4045,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1211,Z2063,Z3327⟩,⟨⟨Z615,Z4119,Z615,Z615⟩,Z1399,Z2258,Z3670⟩,⟨Z813,(R u128 Z1651 128),(R (R Z2620 u55 55) u59 59),Z3897⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,Z1063,(R u98 Z1932 98),Z2994⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,Z1248,(R u34 Z2126 34),Z3465⟩,⟨⟨(R u109 (R u77 Z660 77) 109),Z4145,(R u109 (R u77 Z660 77) 109),(R u109 (R u77 Z660 77) 109)⟩,Z1428,Z2329,Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1731 98),Z2678,Z3916⟩⟩,⟨⟨⟨Z288,Z4009,Z288,Z288⟩,(R u82 Z1107 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u128 Z3114 128)⟩,⟨⟨Z543,Z4080,Z543,Z543⟩,(R u18 Z1305 18),(R (R Z2191 u47 47) u59 59),Z3540⟩,⟨⟨Z724,Z4163,Z724,Z724⟩,(R u77 Z1490 77),Z2448,Z3793⟩,⟨(R u82 Z914 82),Z1778,(R (R Z2747 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨Z353,Z4027,Z353,Z353⟩,(R (R Z1178 u71 71) u119 119),Z2041,(R u61 Z3187 61)⟩,⟨⟨Z565,(R Z4101 u126 126),Z565,Z565⟩,(R (R Z1364 u31 31) u59 59),Z2229,Z3618⟩,⟨Z790,Z1532,Z2539,Z3860⟩,⟨Z961,(R u34 Z1810 34),Z2859,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3957,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,(R u98 Z1828 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z395,Z4032,Z395,Z395⟩,Z1184,Z2046,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z594,Z4107,Z594,Z594⟩,Z1375,Z2236,Z3635⟩,⟨Z795,(R Z1552 u126 126),(R u98 (R u82 Z2577 82) 98),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3974,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1011 82),(R u109 Z1893 109),Z2947⟩,⟨⟨(R u65 Z441 65),Z4050,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,Z2093,Z3339⟩,⟨⟨(R u77 Z647 77),Z4133,(R u77 Z647 77),(R u77 Z647 77)⟩,Z1406,Z2267,Z3688⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3991,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1072,(R u98 Z1943 98),Z3071⟩,⟨⟨Z515,Z4067,Z515,Z515⟩,Z1271,(R u98 Z2145 98),Z3493⟩,⟨⟨(R Z694 u13 13),(R Z4151 u126 126),(R Z694 u13 13),(R Z694 u13 13)⟩,Z1437,Z2345,Z3764⟩,⟨(R u18 Z891 18),(R u98 Z1739 98),Z2694,Z3922⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4015 u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),Z2014,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z548,Z4087,Z548,Z548⟩,(R u82 Z1323 82),Z2211,Z3561⟩,⟨Z778,Z1503,(R u128 Z2473 128),Z3816⟩,⟨Z926,Z1789,Z2755,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3961,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z972 18),(R u98 Z1838 98),(R u128 Z2896 128)⟩,⟨⟨(R Z402 u71 71),Z4036,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1190,Z2055,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z606,Z4111,Z606,Z606⟩,(R (R Z1390 u95 95) u123 123),Z2250,Z3642⟩,⟨Z806,(R (R Z1629 u31 31) u64 64),Z2594,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,Z1905,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4054,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,Z1224,(R u109 Z2103 109),Z3439⟩,⟨⟨(R u77 Z652 77),Z4137,(R u77 Z652 77),(R u77 Z652 77)⟩,Z1413,Z2271,Z3716⟩,⟨Z823,(R u98 (R u65 Z1692 65) 98),Z2654,Z3907⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3995,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R u18 Z1081 18),(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z522,Z4073,Z522,Z522⟩,Z1280,(R u98 Z2154 98),Z3505⟩,⟨⟨(R u77 Z703 77),Z4155,(R u77 Z703 77),(R u77 Z703 77)⟩,Z1443,(R u109 Z2362 109),Z3773⟩,⟨(R u82 Z902 82),Z1746,Z2699,Z3926⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4019,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1126,Z2020,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z555,Z4093,Z555,Z555⟩,(R u82 Z1331 82),(R Z2220 u123 123),Z3578⟩,⟨Z782,Z1513,(R Z2483 u111 111),Z3829⟩,⟨Z948,Z1793,Z2776,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3965,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),Z1850,(R u128 Z2903 128)⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,Z1200,Z2059,Z3318⟩,⟨⟨Z612,Z4116,Z612,Z612⟩,Z1394,Z2255,Z3661⟩,⟨Z810,(R u128 Z1647 128),(R (R Z2615 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨Z175,Z3982,Z175,Z175⟩,Z1057,(R u34 Z1917 34),Z2977⟩,⟨⟨Z472,Z4059,Z472,Z472⟩,Z1231,Z2117,Z3462⟩,⟨⟨(R u109 (R u77 Z657 77) 109),Z4142,(R u109 (R u77 Z657 77) 109),(R u109 (R u77 Z657 77) 109)⟩,Z1425,(R u109 (R u77 Z2311 77) 109),Z3724⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1723 34),Z2670,Z3913⟩⟩,⟨⟨⟨Z276,Z4005,Z276,Z276⟩,(R u18 Z1089 18),(R (R Z1979 u47 47) u55 55),(R u128 Z3108 128)⟩,⟨⟨Z539,Z4077,Z539,Z539⟩,Z1288,(R u98 Z2161 98),Z3525⟩,⟨⟨Z715,Z4160,Z715,Z715⟩,(R u61 Z1454 61),(R Z2381 u126 126),Z3789⟩,⟨(R u82 Z909 82),Z1769,Z2732,Z3931⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4023,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1156,Z2031,(R u61 Z3184 61)⟩,⟨⟨Z559,Z4098,Z559,Z559⟩,Z1341,Z2224,Z3615⟩,⟨Z786,Z1527,Z2525,Z3847⟩,⟨Z952,Z1799,Z2789,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1000 82),Z1881,(R u61 Z2919 61)⟩,⟨⟨(R u1 Z421 1),Z4046,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1212,Z2064,Z3328⟩,⟨⟨Z616,Z4120,Z616,Z616⟩,Z1400,Z2259,Z3680⟩,⟨Z814,(R u128 Z1652 128),Z2636,Z3899⟩⟩,⟨⟨⟨Z186,Z3986,Z186,Z186⟩,Z1064,(R u98 Z1936 98),Z2995⟩,⟨⟨(R Z509 u66 66),Z4063,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1260,(R u34 Z2128 34),Z3467⟩,⟨⟨(R u109 (R u77 Z663 77) 109),Z4146,(R u109 (R u77 Z663 77) 109),(R u109 (R u77 Z663 77) 109)⟩,Z1429,Z2341,Z3760⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1732 98),Z2679,(R Z3917 u126 126)⟩⟩,⟨⟨⟨Z289,Z4010,Z289,Z289⟩,(R u82 Z1108 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u128 Z3115 128)⟩,⟨⟨Z544,Z4081,Z544,Z544⟩,(R u18 Z1306 18),(R (R Z2193 u47 47) u59 59),Z3542⟩,⟨⟨(R (R (R Z747 u13 13) u31 31) u47 47),(R Z4164 u126 126),(R (R (R Z747 u13 13) u31 31) u47 47),(R (R (R Z747 u13 13) u31 31) u47 47)⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨(R u82 (R Z916 u66 66) 82),Z1779,(R (R Z2748 u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4028,(R u7 Z361 7),(R u7 Z361 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2042,Z3195⟩,⟨⟨Z572,(R Z4102 u126 126),Z572,Z572⟩,(R (R Z1366 u31 31) u59 59),Z2230,Z3619⟩,⟨Z791,Z1534,(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z962,(R u34 Z1813 34),Z2872,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R u65 Z24 65),(R u65 Z24 65)⟩,Z969,(R u98 Z1829 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z399,(R Z4033 u126 126),Z399,Z399⟩,Z1186,Z2047,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z599,Z4108,Z599,Z599⟩,Z1381,Z2240,Z3637⟩,⟨Z796,Z1606,(R u98 (R u82 Z2583 82) 98),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3975,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),Z1894,Z2958⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4051,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,Z1217,Z2094,Z3388⟩,⟨⟨(R u109 (R u77 Z648 77) 109),Z4134,(R u109 (R u77 Z648 77) 109),(R u109 (R u77 Z648 77) 109)⟩,Z1407,Z2268,Z3697⟩,⟨Z819,(R u34 (R u1 Z1668 1) 34),Z2647,Z3904⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3992,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1074,(R u98 Z1944 98),Z3085⟩,⟨⟨Z518,Z4068,Z518,Z518⟩,Z1273,(R u98 Z2148 98),Z3495⟩,⟨⟨(R Z695 u13 13),(R Z4152 u126 126),(R Z695 u13 13),(R Z695 u13 13)⟩,Z1439,(R u109 Z2356 109),Z3765⟩,⟨(R u18 Z894 18),(R u98 Z1740 98),Z2695,Z3923⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4016 u126 126),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1119 82),Z2016,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z550,Z4090,Z550,Z550⟩,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3572⟩,⟨Z779,Z1504,(R u128 Z2475 128),Z3823⟩,⟨Z935,Z1790,Z2757,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3962,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),(R u98 Z1839 98),(R u128 Z2899 128)⟩,⟨⟨(R Z403 u71 71),Z4037,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1191,Z2056,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z607,Z4112,Z607,Z607⟩,(R Z1391 u123 123),Z2252,Z3644⟩,⟨Z807,(R (R Z1630 u31 31) u64 64),Z2597,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4056,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,Z1225,Z2106,Z3452⟩,⟨⟨(R u109 (R u77 Z653 77) 109),Z4138,(R u109 (R u77 Z653 77) 109),(R u109 (R u77 Z653 77) 109)⟩,Z1421,Z2275,Z3719⟩,⟨Z826,(R u98 (R u65 Z1694 65) 98),Z2655,Z3909⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3996,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u18 Z1083 18),Z1955,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z524,Z4074,Z524,Z524⟩,Z1282,(R u98 Z2157 98),Z3506⟩,⟨⟨(R u77 Z704 77),(R Z4157 u126 126),(R u77 Z704 77),(R u77 Z704 77)⟩,Z1445,(R u109 Z2364 109),Z3774⟩,⟨(R u82 Z903 82),Z1752,Z2700,Z3927⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4020,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1129,Z2021,(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨Z556,Z4094,Z556,Z556⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3579⟩,⟨Z783,Z1514,Z2488,Z3830⟩,⟨Z949,Z1794,Z2778,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3966,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z997 82),Z1852,(R u128 Z2905 128)⟩,⟨⟨(R u1 Z408 1),Z4043,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,Z2061,Z3324⟩,⟨⟨Z613,Z4117,Z613,Z613⟩,Z1395,Z2256,Z3665⟩,⟨Z811,(R u128 Z1648 128),(R (R Z2616 u55 55) u59 59),Z3895⟩⟩,⟨⟨⟨Z176,Z3983,Z176,Z176⟩,Z1058,(R u34 Z1918 34),Z2978⟩,⟨⟨Z486,Z4060,Z486,Z486⟩,Z1234,(R u34 Z2122 34),Z3463⟩,⟨⟨(R u77 Z658 77),Z4143,(R u77 Z658 77),(R u77 Z658 77)⟩,Z1426,(R u109 (R u77 Z2320 77) 109),Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),Z2671,Z3914⟩⟩,⟨⟨⟨Z283,Z4006,Z283,Z283⟩,(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),(R u128 Z3109 128)⟩,⟨⟨Z541,(R Z4078 u126 126),Z541,Z541⟩,(R u18 Z1302 18),Z2166,Z3536⟩,⟨⟨Z716,(R Z4161 u126 126),Z716,Z716⟩,(R u77 Z1479 77),Z2435,Z3791⟩,⟨(R u82 Z910 82),Z1770,Z2736,Z3933⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4025,(R u7 Z320 7),(R u7 Z320 7)⟩,(R (R Z1176 u71 71) u95 95),Z2039,(R u61 Z3185 61)⟩,⟨⟨Z560,Z4099,Z560,Z560⟩,Z1349,Z2226,Z3616⟩,⟨Z787,Z1528,Z2537,Z3854⟩,⟨Z953,(R u34 Z1800 34),Z2795,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3970,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1007 82),(R u109 Z1886 109),Z2922⟩,⟨⟨(R u1 Z426 1),Z4047,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1213,Z2068,Z3333⟩,⟨⟨Z617,Z4121,Z617,Z617⟩,Z1401,Z2262,Z3683⟩,⟨Z815,(R Z1653 u95 95),(R (R Z2641 u119 119) u123 123),Z3900⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3987,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,(R u98 Z1937 98),Z3001⟩,⟨⟨(R Z510 u66 66),(R Z4064 u126 126),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1262,(R u34 Z2131 34),Z3488⟩,⟨⟨(R u109 (R u77 Z664 77) 109),Z4147,(R u109 (R u77 Z664 77) 109),(R u109 (R u77 Z664 77) 109)⟩,Z1430,Z2342,Z3761⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),Z2680,Z3918⟩⟩,⟨⟨⟨Z293,Z4011,Z293,Z293⟩,(R u82 Z1109 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u128 Z3116 128)⟩,⟨⟨Z545,Z4082,Z545,Z545⟩,(R u82 Z1316 82),(R (R Z2195 u47 47) u59 59),Z3543⟩,⟨⟨(R u77 Z751 77),Z4165,(R u77 Z751 77),(R u77 Z751 77)⟩,Z1500,(R (R Z2458 u47 47) u64 64),Z3799⟩,⟨Z917,Z1780,(R (R Z2750 u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4029,(R u7 Z362 7),(R u7 Z362 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2043,Z3196⟩,⟨⟨Z588,Z4103,Z588,Z588⟩,(R (R Z1367 u31 31) u59 59),Z2231,Z3620⟩,⟨Z792,Z1538,(R u34 (R u18 Z2557 18) 34),Z3862⟩,⟨Z963,(R u34 Z1815 34),Z2875,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u98 Z1836 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z400 u71 71),Z4034,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1187,Z2052,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z601,Z4109,Z601,Z601⟩,(R Z1388 u95 95),Z2241,Z3639⟩,⟨Z797,Z1617,(R u98 (R u82 Z2586 82) 98),Z3870⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3976,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,(R u109 Z1898 109),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,(R u109 Z2096 109),Z3434⟩,⟨⟨(R u77 Z650 77),Z4135,(R u77 Z650 77),(R u77 Z650 77)⟩,Z1411,Z2269,Z3703⟩,⟨Z820,(R u34 (R u1 Z1669 1) 34),Z2652,Z3905⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3993,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1075,(R u98 Z1948 98),Z3086⟩,⟨⟨Z519,Z4070,Z519,Z519⟩,Z1274,(R u98 Z2151 98),Z3496⟩,⟨⟨(R u77 Z698 77),Z4153,(R u77 Z698 77),(R u77 Z698 77)⟩,Z1440,(R u109 Z2357 109),Z3769⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),Z2696,Z3924⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4017,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1120 82),Z2017,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z551,Z4091,Z551,Z551⟩,(R u82 Z1328 82),(R Z2218 u111 111),Z3575⟩,⟨Z780,Z1510,(R u128 Z2477 128),Z3826⟩,⟨Z938,Z1791,Z2767,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3963,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z982 18),(R u98 Z1840 98),(R u128 Z2900 128)⟩,⟨⟨(R Z404 u71 71),Z4038,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1192,Z2057,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z610,(R Z4113 u126 126),Z610,Z610⟩,(R (R Z1392 u95 95) u123 123),Z2253,Z3645⟩,⟨Z808,(R (R Z1631 u31 31) u64 64),Z2598,Z3875⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3980 u126 126),(R Z139 u71 71),(R Z139 u71 71)⟩,Z1052,(R u34 Z1911 34),Z2965⟩,⟨⟨(R u65 Z452 65),Z4057,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1227,(R u109 Z2109 109),Z3458⟩,⟨⟨(R u109 (R u77 Z654 77) 109),Z4139,(R u109 (R u77 Z654 77) 109),(R u109 (R u77 Z654 77) 109)⟩,Z1423,(R u109 Z2307 109),Z3721⟩,⟨Z827,(R u98 (R u65 Z1695 65) 98),Z2664,Z3911⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4000,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),Z1958,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z529,Z4075,Z529,Z529⟩,Z1285,(R u98 Z2158 98),Z3517⟩,⟨⟨(R u77 Z705 77),Z4158,(R u77 Z705 77),(R u77 Z705 77)⟩,Z1446,Z2368,Z3784⟩,⟨(R u82 Z906 82),Z1763,Z2706,Z3928⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4021,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1135 7),Z2025,(R u61 Z3182 61)⟩,⟨⟨Z557,Z4095,Z557,Z557⟩,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z784,Z1515,Z2511,Z3831⟩,⟨Z950,Z1795,Z2782,Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3967,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z998 82),(R Z1877 u45 45),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z414 1),Z4044,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1210,Z2062,Z3325⟩,⟨⟨Z614,Z4118,Z614,Z614⟩,Z1398,Z2257,Z3668⟩,⟨Z812,(R u128 Z1650 128),(R (R Z2619 u55 55) u59 59),Z3896⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,Z1059,(R u34 Z1922 34),Z2990⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,Z1235,(R u34 Z2125 34),Z3464⟩,⟨⟨(R u109 (R u77 Z659 77) 109),Z4144,(R u109 (R u77 Z659 77) 109),(R u109 (R u77 Z659 77) 109)⟩,Z1427,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1730 98),Z2673,Z3915⟩⟩,⟨⟨⟨Z287,Z4008,Z287,Z287⟩,(R u82 Z1103 82),(R (R Z2006 u71 71) u111 111),(R u128 Z3110 128)⟩,⟨⟨Z542,Z4079,Z542,Z542⟩,(R u18 Z1303 18),Z2170,Z3539⟩,⟨⟨Z723,Z4162,Z723,Z723⟩,(R u77 Z1481 77),Z2446,Z3792⟩,⟨(R u82 Z912 82),Z1777,Z2745,Z3934⟩⟩,⟨⟨⟨(R u7 Z321 7),Z4026,(R u7 Z321 7),(R u7 Z321 7)⟩,(R (R Z1177 u95 95) u119 119),Z2040,(R u61 Z3186 61)⟩,⟨⟨Z564,Z4100,Z564,Z564⟩,(R (R Z1363 u31 31) u59 59),Z2228,Z3617⟩,⟨Z789,Z1529,Z2538,Z3858⟩,⟨Z960,(R u34 Z1802 34),(R Z2805 u126 126),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1008 82),(R u109 Z1887 109),(R u61 Z2931 61)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4048,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,Z1214,(R Z2089 u45 45),Z3335⟩,⟨⟨(R u77 Z645 77),Z4122,(R u77 Z645 77),(R u77 Z645 77)⟩,Z1403,Z2265,Z3684⟩,⟨Z816,Z1659,(R (R Z2642 u119 119) u123 123),Z3901⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3988,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1069,(R u98 Z1938 98),(R Z3012 u126 126)⟩,⟨⟨Z512,Z4065,Z512,Z512⟩,Z1265,(R u34 Z2132 34),Z3489⟩,⟨⟨(R u77 Z665 77),Z4148,(R u77 Z665 77),(R u77 Z665 77)⟩,Z1432,Z2343,Z3762⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z2681,Z3919⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4012,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1113 82),Z2011,(R Z3121 u123 123)⟩,⟨⟨Z546,Z4085,Z546,Z546⟩,(R u82 Z1319 82),(R (R Z2196 u47 47) u59 59),Z3553⟩,⟨⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R Z4166 u126 126),(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,Z1501,(R (R Z2459 u47 47) u64 64),Z3800⟩,⟨Z922,Z1781,(R (R Z2752 u119 119) u125 125),Z3938⟩⟩,⟨⟨⟨Z391,Z4030,Z391,Z391⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2044,Z3197⟩,⟨⟨Z590,Z4105,Z590,Z590⟩,Z1369,Z2233,Z3632⟩,⟨Z793,Z1540,(R u34 (R u18 Z2560 18) 34),Z3863⟩,⟨Z964,(R u98 Z1826 98),Z2878,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
