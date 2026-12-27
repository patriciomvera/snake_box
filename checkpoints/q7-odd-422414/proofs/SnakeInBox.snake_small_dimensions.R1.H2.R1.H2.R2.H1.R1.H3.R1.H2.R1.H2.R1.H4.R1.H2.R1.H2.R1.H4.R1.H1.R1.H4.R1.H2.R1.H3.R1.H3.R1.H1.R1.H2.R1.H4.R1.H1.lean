import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2563851 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9663963152) (lf 548875) (lf 548875)) (lf 417827) (lf 125358554317000) (lf 7315742795)) (node (node (lf 43432789811215) (lf 119857371365406) (lf 43432789811215) (lf 43432789811215)) (lf 3020251149) (lf 131955087179920) (lf 66528306159669)) (node (node (lf 47830836371463) (lf 133053121708086) (lf 47830836371463) (lf 47830836371463)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3277077)) (node (node (lf 8043618172539944263826) (lf 128657491050586) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1531963) (lf 123709890863261) (lf 3277139))) (node (node (node (lf 9597689991) (lf 136349106503696) (lf 9597689991) (lf 9597689991)) (lf 1482925) (lf 1646791) (lf 1941613)) (node (node (lf 10035244966473436872716) (lf 639011) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 8707709976289488486540) (lf 133605092909203) (lf 9298262528114529304756)) (node (node (lf 118209782145159) (lf 138550948364346) (lf 118209782145159) (lf 118209782145159)) (lf 7852204085) (lf 123709622395033) (lf 3260709)) (node (node (lf 8117414157133615939724) (lf 15705350250) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 102816351084699) (lf 1585320401323098144) (lf 3318163))) (node (node (node (lf 900812294115631238) (lf 128653061865496) (lf 900812294115631238) (lf 900812294115631238)) (lf 1384489) (lf 120410282221707) (lf 876647)) (node (node (lf 3422740499) (lf 16643981347) (lf 3422740499) (lf 3422740499)) (lf 11745452175) (lf 16443416787) (lf 1711436585663037532)) (node (node (lf 7969714099905612644488) (lf 15033172035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674501828646) (lf 120960977617098) (lf 3359031)) (node (node (lf 18144022470681) (lf 138554169589866) (lf 18144022470681) (lf 18144022470681)) (lf 139100905971869) (lf 1908965) (lf 3309933))) (node (node (node (lf 13624369291) (lf 15369207836) (lf 13624369291) (lf 13624369291)) (lf 15637881001) (lf 1679501) (lf 64329148424243)) (node (node (lf 10182981059645553156114) (lf 131953073193006) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 97318524493969) (lf 118761685926086) (lf 3195139)) (node (node (lf 50031738740763) (lf 16643981390) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 68725987057693) (lf 3506497)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 66527500755017) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 102264245534736) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 56630687948871) (lf 7181459499)) (node (node (lf 25840603750407) (lf 128653464518686) (lf 25840603750407) (lf 25840603750407)) (lf 7315267629) (lf 63227757748243) (lf 139104933028083)) (node (node (lf 87421443301523) (lf 12482797626) (lf 87421443301523) (lf 87421443301523)) (lf 133602810945683) (lf 136903762043093) (lf 3522841)) (node (node (lf 85837127663781805736280084) (lf 138553095848026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272303001626) (lf 9298167940976811344076) (lf 3408215))) (node (node (node (lf 11208351879) (lf 10939990040) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 1777865) (lf 132507057873069)) (node (node (lf 9731956873) (lf 14630469667) (lf 9731956873) (lf 9731956873)) (lf 3288719403) (lf 1089988771796639890) (lf 1693419988130267224)) (node (node (lf 31338296188951) (lf 14630469696) (lf 31338296188951) (lf 31338296188951)) (lf 12148170901) (lf 8265118743802991411352) (lf 3227943)) (node (node (lf 18144022454287) (lf 16643981413) (lf 18144022454287) (lf 18144022454287)) (lf 35738222026797) (lf 123709823844512) (lf 3490145))) (node (node (node (lf 1812062219) (lf 138548666662936) (lf 1812062219) (lf 1812062219)) (lf 3825606697) (lf 128656552321162) (lf 843823)) (node (node (lf 5570453523) (lf 100067235512366) (lf 5570453523) (lf 5570453523)) (lf 35737416622121) (lf 14564368533) (lf 139104664527069)) (node (node (lf 7969822190145161560200) (lf 16107044931) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639155) (lf 990912328639266970) (lf 3522871)) (node (node (lf 18144022437905) (lf 136355683172466) (lf 18144022437905) (lf 18144022437905)) (lf 1532087) (lf 7047274535) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 133051376877596) (lf 24740957921293) (lf 24740957921293)) (lf 58827831894059) (lf 5302214671) (lf 1666395090623021106)) (node (node (lf 117108525703317) (lf 102266795671606) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 118761685827734) (lf 3326211)) (node (node (lf 120407194837147) (lf 14362124374) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023605) (lf 123709890978005) (lf 3195205)) (node (lf 88521357631641) (lf 680003) (lf 136905372803303) (lf 3187075)))) (node (node (node (node (lf 89070240874630) (lf 117657408552976) (lf 89070240874630) (lf 89070240874630)) (lf 434221) (lf 127008023044231) (lf 130307900137643)) (node (node (lf 87420906365067) (lf 138549069316126) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 120410953392339) (lf 139104664576181)) (node (node (lf 100615985504407) (lf 123157785346106) (lf 100615985504407) (lf 100615985504407)) (lf 6863008549520194945170) (lf 123709622509721) (lf 3408159)) (node (node (lf 103914386186389) (lf 128657893703776) (lf 103914386186389) (lf 103914386186389)) (lf 12685107379) (lf 9298154428528259072156) (lf 3539287))) (node (node (node (lf 13356032135) (lf 10201071640) (lf 13356032135) (lf 13356032135)) (lf 88859811084653856798556166) (lf 14564270217) (lf 139104396091597)) (node (node (lf 11879456909) (lf 15435874339) (lf 11879456909) (lf 11879456909)) (lf 3154468879) (lf 6241820755) (lf 136905641238745)) (node (node (lf 84122774184073) (lf 15704342592) (lf 84122774184073) (lf 84122774184073)) (lf 16443187381) (lf 1558296054712647754) (lf 3309867)) (node (node (lf 1288047087694594062) (lf 128658296356966) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 68723839311925) (lf 1053968771944571042) (lf 3260771))) (node (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (lf 89464347826477860678582280) (lf 7315628109) (lf 7584194665)) (node (node (lf 10403111059) (lf 11677581358) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 9003002018649834406036) (lf 139104597410012)) (node (node (lf 50029859676187) (lf 14630469710) (lf 50029859676187) (lf 50029859676187)) (lf 12416639127) (lf 53332555817037) (lf 3473723)) (node (lf 53328528793617) (lf 1499295) (lf 128108608643239) (lf 3506547))) (node (node (node (lf 112710479126669) (lf 10940039198) (lf 112710479126669) (lf 112710479126669)) (lf 129204227498123) (lf 15101173905) (lf 133605898215603)) (node (node (lf 17044108140563) (lf 117659958689846) (lf 17044108140563) (lf 17044108140563)) (lf 32439284441139) (lf 66526426882133) (lf 3547567)) (node (node (lf 120407060603019) (lf 131955757547606) (lf 120407060603019) (lf 120407060603019)) (lf 136901614297269) (lf 139103053766869) (lf 3342661)) (node (lf 123705863954585) (lf 696397) (lf 136904835915945) (lf 3416479)))) (node (node (node (node (lf 1543626759) (lf 126453501706256) (lf 1543626759) (lf 1543626759)) (lf 1482915) (lf 4899528713) (lf 1062978719843958954)) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 120410819158163) (lf 136905641074869)) (node (node (lf 118208171532435) (lf 128655343566906) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 136904298930389) (lf 3522847)) (node (node (lf 121508719730837) (lf 138553498501216) (lf 121508719730837) (lf 121508719730837)) (lf 103916399648923) (lf 193520556802136) (lf 3440987))) (node (node (node (lf 40133852274697) (lf 119856968712216) (lf 40133852274697) (lf 40133852274697)) (lf 127005875364007) (lf 58829979639883) (lf 925803)) (node (node (lf 1204243) (lf 16107044899) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 5973385237) (lf 136905573990584)) (node (node (lf 119307280507017) (lf 16912449600) (lf 119307280507017) (lf 119307280507017)) (lf 9002857885867424759956) (lf 121510733439179) (lf 3244337)) (node (node (lf 10805829783) (lf 138553901154406) (lf 10805829783) (lf 10805829783)) (lf 139100906021045) (lf 860261) (lf 3211625))) (node (node (node (lf 10403045515) (lf 10469621788) (lf 10403045515) (lf 10403045515)) (lf 12416589993) (lf 15906480331) (lf 132507057856689)) (node (node (lf 14161240211) (lf 11677769774) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 1540279456911376406) (lf 1139544861982818492)) (node (node (lf 32437673615379) (lf 15435874382) (lf 32437673615379) (lf 32437673615379)) (lf 12282290327) (lf 68725718605853) (lf 3375425)) (node (lf 53328528777241) (lf 35738222010401) (lf 127558852591782) (lf 3342709))) (node (node (node (lf 43431850270731) (lf 10603724830) (lf 43431850270731) (lf 43431850270731)) (lf 6862972516324592599178) (lf 16174882961) (lf 1099011914909499570)) (node (node (lf 47832447000599) (lf 15369420854) (lf 47832447000599) (lf 47832447000599)) (lf 63225878470707) (lf 66526426882121) (lf 3244303)) (node (node (lf 120409073901723) (lf 123159932829786) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 139103053766813) (lf 3440975)) (node (lf 123705863905425) (lf 1876169) (lf 8855486620552901755048) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10939924496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 811043) (lf 1630279) (lf 7315742763)) (node (node (lf 43433863553039) (lf 123155906297886) (lf 43433863553039) (lf 43433863553039)) (lf 7315234859) (lf 1728595) (lf 68727329415253)) (node (node (lf 47832447049751) (lf 136351656640566) (lf 47832447049751) (lf 47832447049751)) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3211543)) (node (node (lf 8043618172539944263818) (lf 131956025983066) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 33539064487963) (lf 139103322218653) (lf 3293523))) (node (node (node (lf 10134560903) (lf 138548129792016) (lf 10134560903) (lf 10134560903)) (lf 1876141) (lf 14564270279) (lf 110016382146554406048989228)) (node (node (lf 10035244966473436872712) (lf 1335374) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 1433647) (lf 133605361344659) (lf 9298276040562678857908)) (node (node (lf 6715326495144419672198) (lf 548928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074901) (lf 136904298930329) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 16107044965) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 846779546229620890) (lf 15101305049) (lf 3375457))) (node (node (node (lf 1138699) (lf 131951596797976) (lf 1138699) (lf 1138699)) (lf 3288670247) (lf 129206375243915) (lf 876623)) (node (node (lf 5570224147) (lf 16644333688) (lf 5570224147) (lf 5570224147)) (lf 792729753094504590) (lf 14295916693) (lf 1711436585663037500)) (node (node (lf 7969822190145161576596) (lf 827459) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396146674501828630) (lf 990912328639266970) (lf 3408183)) (node (node (lf 18144022470673) (lf 133057014022256) (lf 18144022470673) (lf 18144022470673)) (lf 139100905906333) (lf 1941733) (lf 3342701))) (node (node (node (lf 13624500363) (lf 126454307012636) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 15906611405) (lf 1666395641519816786)) (node (node (lf 86321931657363) (lf 133052584837166) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 972895731106496662) (lf 3227907)) (node (node (lf 50031738707979) (lf 16912449614) (lf 50031738707979) (lf 50031738707979)) (lf 35737953558553) (lf 68725718491165) (lf 3522881)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 66527500754985) (lf 3473785)))) (node (node (node (node (lf 1204363) (lf 9664200720) (lf 1204363) (lf 1204363)) (lf 1859747) (lf 127008023060679) (lf 7181262891)) (node (node (lf 43432789794823) (lf 131951999451166) (lf 43432789794823) (lf 43432789794823)) (lf 7315365933) (lf 63228026183699) (lf 136905641320661)) (node (node (lf 100615582834835) (lf 12482887738) (lf 100615582834835) (lf 100615582834835)) (lf 133603213631667) (lf 119311441764505) (lf 3391773)) (node (node (lf 85837127663781805736280076) (lf 15033213024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3424599))) (node (node (node (lf 13355835527) (lf 95667712540696) (lf 13355835527) (lf 13355835527)) (lf 56628540203047) (lf 1908937) (lf 139104127639757)) (node (node (lf 11879456911) (lf 14631067738) (lf 11879456911) (lf 11879456911)) (lf 3288719399) (lf 1089990970819895442) (lf 1693419988130267192)) (node (node (lf 48932092911641) (lf 15033172032) (lf 48932092911641) (lf 48932092911641)) (lf 16443154611) (lf 9150562459341049888920) (lf 3309863)) (node (node (lf 18144022421519) (lf 16644874360) (lf 18144022421519) (lf 18144022421519)) (lf 35738222026781) (lf 1859683) (lf 3514795))) (node (node (node (lf 2885804043) (lf 86871887822876) (lf 2885804043) (lf 2885804043)) (lf 3288670217) (lf 1679437) (lf 647215)) (node (node (lf 10403094675) (lf 102266258800686) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 16443482325) (lf 139104664527037)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 101717107957927) (lf 120410617757850) (lf 3359035)) (node (node (lf 35736342749209) (lf 138554706460786) (lf 35736342749209) (lf 35736342749209)) (lf 1532079) (lf 6913024039) (lf 3359091))) (node (node (node (lf 9887797121271134789642) (lf 136349911810076) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 90068884478223274941366282) (lf 5302181903) (lf 134706483716307)) (node (node (lf 954862087250813074) (lf 12214337590) (lf 954862087250813074) (lf 954862087250813074)) (lf 797232803100295312) (lf 118211594469526) (lf 3350935)) (node (node (lf 102814874558611) (lf 15369683030) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023593) (lf 123709890977997) (lf 3227973)) (node (lf 88521357631633) (lf 811075) (lf 132506789404873) (lf 3219847)))) (node (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (lf 10773348927599370633250) (lf 117661167575174) (lf 129207851638955)) (node (node (lf 96216999387275) (lf 11677319203) (lf 96216999387275) (lf 96216999387275)) (lf 15906218155) (lf 133605092925651) (lf 134706483601589)) (node (node (lf 118208171548823) (lf 12483076154) (lf 118208171548823) (lf 118208171548823)) (lf 8929061901273753084066) (lf 136903762043081) (lf 3440927)) (node (node (lf 103914386186381) (lf 131956428636256) (lf 103914386186381) (lf 103914386186381)) (lf 12685107371) (lf 9298167940976408625308) (lf 3293529))) (node (node (node (lf 7305658333200028598407) (lf 10201096216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338443943) (lf 15638012041) (lf 139104396091565)) (node (node (lf 11879456905) (lf 15436374118) (lf 11879456905) (lf 11879456905)) (lf 3154436111) (lf 7852433491) (lf 136905641107641)) (node (node (lf 101715094462613) (lf 16107044928) (lf 101715094462613) (lf 101715094462613)) (lf 12685058197) (lf 1558296054712647706) (lf 3326251)) (node (node (lf 1288047087694561294) (lf 131956831289446) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 68723839311917) (lf 1089997568963535010) (lf 3309923))) (node (node (node (lf 9597722763) (lf 102265050841116) (lf 9597722763) (lf 9597722763)) (lf 11879653543) (lf 6241755149) (lf 7584194609)) (node (node (lf 12013723795) (lf 117659421818926) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 1761367) (lf 139104597409980)) (node (node (lf 32437539397651) (lf 15033172046) (lf 32437539397651) (lf 32437539397651)) (lf 12282388647) (lf 68725987057755) (lf 3506491)) (node (lf 53330676293663) (lf 1433759) (lf 127008828350631) (lf 3539315))) (node (node (node (lf 918828891648401546) (lf 95668115193886) (lf 918828891648401546) (lf 918828891648401546)) (lf 129205167055019) (lf 16174915729) (lf 134156727894226)) (node (node (lf 17044108140551) (lf 119858981978166) (lf 17044108140551) (lf 17044108140551)) (lf 63225610018867) (lf 53332287348809) (lf 3383707)) (node (node (lf 120409073885339) (lf 133055269191766) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 121510733455517) (lf 3457353)) (node (lf 88521223381137) (lf 11953940565911115726914) (lf 136905372803273) (lf 3441021)))) (node (node (node (node (lf 2617368583) (lf 128652524994576) (lf 2617368583) (lf 2617368583)) (lf 1417385) (lf 7047159881) (lf 129758144315562)) (node (node (lf 711647915559436422) (lf 12482723875) (lf 711647915559436422) (lf 711647915559436422)) (lf 12684992653) (lf 133604958691475) (lf 139104664330421)) (node (node (lf 118209782145171) (lf 131953878499386) (lf 118209782145171) (lf 118209782145171)) (lf 3825639475) (lf 123709622493337) (lf 3178789)) (node (node (lf 6936696433977169445004) (lf 15435874405) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399583387) (lf 1585320401323098144) (lf 3490139))) (node (node (node (lf 84122371432583) (lf 123155503644696) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 50033081278475) (lf 925799)) (node (node (lf 1812111379) (lf 16107462768) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 7852433429) (lf 136904768684216)) (node (node (lf 119309428007061) (lf 639043) (lf 119309428007061) (lf 119309428007061)) (lf 1499191) (lf 121510733439131) (lf 3162419)) (node (node (lf 10671579287) (lf 131957099724906) (lf 10671579287) (lf 10671579287)) (lf 103916399599773) (lf 893029) (lf 3309929))) (node (node (node (lf 11476787339) (lf 117658213859356) (lf 11476787339) (lf 11476787339)) (lf 11879653513) (lf 13758980237) (lf 16175177905)) (node (node (lf 14161436819) (lf 15369355310) (lf 14161436819) (lf 14161436819)) (lf 91882494582086001678942224) (lf 1540278906820018198) (lf 1139544861982818492)) (node (node (lf 50029859659795) (lf 15704342606) (lf 50029859659795) (lf 50029859659795)) (lf 828762948696850582) (lf 68725987057749) (lf 3408193)) (node (lf 35736342732817) (lf 11806208974138999439392) (lf 127008761233574) (lf 3252619))) (node (node (node (lf 17043571204103) (lf 10603749406) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 16175079569) (lf 133605831098546)) (node (node (lf 30238650327059) (lf 126456051843126) (lf 30238650327059) (lf 30238650327059)) (lf 63225610002451) (lf 66526426882073) (lf 3457297)) (node (node (lf 120409073868947) (lf 14630559834) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 139103322218709) (lf 3457359)) (node (lf 725166411895472272) (lf 1745101) (lf 9150634525732254580904) (lf 83572547584016))))) (node (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (lf 1368227) (lf 47834058006599) (lf 59930564976683)) (node (node (lf 25840603750411) (lf 15369224222) (lf 25840603750411) (lf 25840603750411)) (lf 4094042157) (lf 63228026200147) (lf 112434528969722038816768052)) (node (node (lf 47832446984199) (lf 138550679928886) (lf 47832446984199) (lf 47832446984199)) (lf 133602945179827) (lf 103972048106303450790821912) (lf 3375385)) (node (node (lf 8043618172539877081226) (lf 133055537627226) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 32439015923739) (lf 139103053717661) (lf 3342675))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (lf 1876149) (lf 15638012103) (lf 139104396091627)) (node (node (lf 79724190736521) (lf 14362001443) (lf 79724190736521) (lf 79724190736521)) (lf 26941189349415) (lf 1089990970954121427) (lf 2039929)) (node (node (lf 7896026205551422750854) (lf 639040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416622771) (lf 136903761928345) (lf 3326245)) (node (node (lf 8117414157133615890572) (lf 16108003440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 15101304993) (lf 3408225))) (node (node (node (lf 1006739467) (lf 133051108442136) (lf 1006739467) (lf 1006739467)) (lf 3825541159) (lf 129207314768011) (lf 876591)) (node (node (lf 3422773267) (lf 16912449571) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 14832836821) (lf 1711436585662906428)) (node (node (lf 7969822186296669536392) (lf 15435874371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674501730326) (lf 120960977617050) (lf 3424567)) (node (node (lf 35736342749213) (lf 136355548954736) (lf 35736342749213) (lf 35736342749213)) (lf 851282596235411612) (lf 2007269) (lf 3285391))) (node (node (node (lf 7453250302387237781643) (lf 128653330300956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8560118009301034123400) (lf 15906480269) (lf 1666395641519816754)) (node (node (lf 117108525670547) (lf 136351119769646) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849681) (lf 118761685926038) (lf 3260675)) (node (node (lf 87421711769747) (lf 119861129461846) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023607) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 53330676293657) (lf 581699) (lf 108807751488355205487820872) (lf 3506553)))) (node (node (node (node (lf 1335435) (lf 9664225296) (lf 1335435) (lf 1335435)) (lf 368675) (lf 118210990497927) (lf 130307900334283)) (node (node (lf 43433863667727) (lf 133051511095326) (lf 43433863667727) (lf 43433863667727)) (lf 7315234829) (lf 102157552558725185994768402) (lf 136905641320629)) (node (node (lf 118207768879251) (lf 117660227125306) (lf 118207768879251) (lf 118207768879251)) (lf 133602945163411) (lf 123709622509769) (lf 3490077)) (node (node (lf 103914654638235) (lf 15369764960) (lf 103914654638235) (lf 103914654638235)) (lf 11584825526706189451290) (lf 9298167940976811344028) (lf 3473751))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 56628540137479) (lf 1646729) (lf 139104127639725)) (node (node (lf 9731940489) (lf 15033172003) (lf 9731940489) (lf 9731940489)) (lf 3288719375) (lf 1744981) (lf 1693419988130136120)) (node (node (lf 84628054252200188107210772) (lf 1876032) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685090997) (lf 9150593986187708924056) (lf 3424553)) (node (node (lf 17044242358287) (lf 16912449637) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3539297))) (node (node (node (lf 5033287691) (lf 10940022812) (lf 5033287691) (lf 5033287691)) (lf 7046832169) (lf 6241755211) (lf 13503521123394619293742)) (node (node (lf 12013707411) (lf 11677466670) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 14832803989) (lf 139104664395965)) (node (node (lf 17044376608779) (lf 16912449603) (lf 17044376608779) (lf 17044376608779)) (lf 101717107957911) (lf 1810525) (lf 3391803)) (node (node (lf 53328528793625) (lf 138555109113976) (lf 53328528793625) (lf 53328528793625)) (lf 1532063) (lf 6912794663) (lf 3391859))) (node (node (node (lf 86321394720907) (lf 138548935098396) (lf 86321394720907) (lf 86321394720907)) (lf 129204361732267) (lf 1504245711217672206) (lf 134706483716275)) (node (node (lf 954862087519248530) (lf 12214362166) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080961229026328744) (lf 1777753) (lf 3449251)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 139103322218715) (lf 3260741)) (node (lf 123705863954589) (lf 630857) (lf 132506789404841) (lf 3375485)))) (node (node (node (node (lf 1006706695) (lf 9664503824) (lf 1006706695) (lf 1006706695)) (lf 1384611) (lf 126457260597382) (lf 129758144512202)) (node (node (lf 87420906365063) (lf 11678277678) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 118211795902611) (lf 139104933028053)) (node (node (lf 118207768879239) (lf 15369453626) (lf 118207768879239) (lf 118207768879239)) (lf 8929061900174174208146) (lf 119311441666201) (lf 3473695)) (node (node (lf 103914654638229) (lf 133055940280416) (lf 103914654638229) (lf 103914654638229)) (lf 12685107355) (lf 1843297) (lf 3359067))) (node (node (node (lf 1122313) (lf 10201186328) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 1663051) (lf 9298226494919463764140)) (node (node (lf 11879587985) (lf 15704342563) (lf 11879587985) (lf 11879587985)) (lf 11142049619144025096206) (lf 6241853525) (lf 136905574121688)) (node (node (lf 101715631349911) (lf 16241279040) (lf 101715631349911) (lf 101715631349911)) (lf 16443220149) (lf 1558296054712582170) (lf 3359023)) (node (node (lf 1288046537603203086) (lf 133056342933606) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 68723839311901) (lf 1089999767986790562) (lf 3342691))) (node (node (node (lf 10403029131) (lf 10469507100) (lf 10403029131) (lf 10403029131)) (lf 12416524455) (lf 1679563) (lf 7584161841)) (node (node (lf 14161207443) (lf 119858445107246) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 1540279456911474758) (lf 139104597278908)) (node (node (lf 32437539397643) (lf 827470) (lf 32437539397643) (lf 32437539397643)) (lf 12282388631) (lf 53332555816989) (lf 3522875)) (node (lf 18143888220177) (lf 102266796621982) (lf 127558852821190) (lf 3277173))) (node (node (node (lf 1171471) (lf 100066161770526) (lf 1171471) (lf 1171471)) (lf 129204361715851) (lf 16175079625) (lf 134156727894194)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (lf 63225878454323) (lf 66526963769431) (lf 3178765)) (node (node (lf 120407194820755) (lf 136353804124246) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297257) (lf 139103053766861) (lf 3342667)) (node (lf 123705863938201) (lf 1679561) (lf 136905372803241) (lf 3506557)))) (node (node (node (node (lf 4764852231) (lf 131951059927056) (lf 4764852231) (lf 4764852231)) (lf 1482921) (lf 7047028745) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 12483584058) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 133605361377491) (lf 9298276040563618513076)) (node (node (lf 118208171532423) (lf 133053390143546) (lf 118208171532423) (lf 118208171532423)) (lf 7852171315) (lf 136903762026649) (lf 3195173)) (node (node (lf 8117288054694580748428) (lf 15436914790) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12550824107) (lf 193520556802080) (lf 3539291))) (node (node (node (lf 92919001391241) (lf 15369175064) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298439) (lf 99740291179273090748661770) (lf 925775)) (node (node (lf 3422724115) (lf 16241279011) (lf 3422724115) (lf 3422724115)) (lf 11879702671) (lf 14564368595) (lf 1121530463204868280)) (node (node (lf 119309428072601) (lf 14362001475) (lf 119309428072601) (lf 119309428072601)) (lf 31339772796951) (lf 121510733373595) (lf 3277107)) (node (node (lf 720663361889681550) (lf 133056611369066) (lf 720663361889681550) (lf 720663361889681550)) (lf 139100906021037) (lf 958565) (lf 3342697))) (node (node (node (lf 13624270987) (lf 119857237147676) (lf 13624270987) (lf 13624270987)) (lf 15637815465) (lf 1810637) (lf 132506990739632)) (node (node (lf 7748434236364146507923) (lf 126455514972206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524526737) (lf 119311441748167) (lf 3162371)) (node (node (lf 32437673615371) (lf 16107044942) (lf 32437673615371) (lf 32437673615371)) (lf 1515577) (lf 68725987057741) (lf 3440961)) (node (lf 53328528777233) (lf 1441187618913452080) (lf 1908841) (lf 3375481))) (node (node (node (lf 43431850270727) (lf 10603839518) (lf 43431850270727) (lf 43431850270727)) (lf 3288703019) (lf 131956429390024) (lf 2007157)) (node (node (lf 47830836371475) (lf 128655075131446) (lf 47830836371475) (lf 47830836371475)) (lf 63225878437907) (lf 66526963769429) (lf 3522833)) (node (node (lf 120409073868939) (lf 15369715802) (lf 120409073868939) (lf 120409073868939)) (lf 833265998702641304) (lf 123709890928797) (lf 3490127)) (node (lf 319523) (lf 1876173) (lf 9150666052578913616040) (lf 85771570872336))))) (node (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 1400995) (lf 43435608825863) (lf 7181459531)) (node (node (lf 43432789794827) (lf 126454441230366) (lf 43432789794827) (lf 43432789794827)) (lf 3288702989) (lf 63228026216531) (lf 112434676557187076642734132)) (node (node (lf 84023517546404981246148614) (lf 12482773050) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133603213615283) (lf 123709622509781) (lf 3490073)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (lf 1414163272303001642) (lf 139103053652125) (lf 3359063))) (node (node (node (lf 10134610055) (lf 86871619387416) (lf 10134610055) (lf 10134610055)) (lf 1026919682631073954) (lf 13490512009) (lf 132507057873101)) (node (node (lf 9731956877) (lf 14362632278) (lf 9731956877) (lf 9731956877)) (lf 26941189349391) (lf 981902380739747986) (lf 66528305946681)) (node (node (lf 1253401) (lf 14362001472) (lf 1253401) (lf 1253401)) (lf 12685058227) (lf 9150593986187843240136) (lf 3162407)) (node (node (lf 1302559) (lf 16242221170) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 15101272225) (lf 3440993))) (node (node (node (lf 1812045835) (lf 136349643374616) (lf 1812045835) (lf 1812045835)) (lf 7046766631) (lf 119860459298954) (lf 843855)) (node (node (lf 5570256915) (lf 16912769148) (lf 5570256915) (lf 5570256915)) (lf 35737416622125) (lf 16443449557) (lf 1711436585126035516)) (node (node (lf 7969822190145161576584) (lf 15704342595) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396146124410372118) (lf 120960977551514) (lf 3506487)) (node (node (lf 53328528793629) (lf 138554572243056) (lf 53328528793629) (lf 53328528793629)) (lf 1135011022429913260) (lf 1892455) (lf 3309935))) (node (node (node (lf 1155085) (lf 131951865233436) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 5302214727) (lf 1666395641519685682)) (node (node (lf 99516339658901) (lf 138550143057966) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 972895731106496662) (lf 3293443)) (node (node (lf 87421711769739) (lf 123159664394326) (lf 87421711769739) (lf 87421711769739)) (lf 66524279136281) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 53330676293649) (lf 614467) (lf 108807456308923179341512744) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 9664315408) (lf 1335443) (lf 1335443)) (lf 368681) (lf 127007083520135) (lf 130307900334251)) (node (node (lf 81605370723237347941498886) (lf 136350046027806) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11879686315) (lf 102158438020455122562727954) (lf 139104664576213)) (node (node (lf 87421443301511) (lf 119859250413626) (lf 87421443301511) (lf 87421443301511)) (lf 133603213598867) (lf 136904298930391) (lf 3359007)) (node (node (lf 86322065875085) (lf 126458870415456) (lf 86322065875085) (lf 86322065875085)) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3490135))) (node (node (node (lf 13355901063) (lf 102264782405656) (lf 13355901063) (lf 13355901063)) (lf 88859811120685952419553314) (lf 15638143177) (lf 130307900154029)) (node (node (lf 10805715085) (lf 15033720928) (lf 10805715085) (lf 10805715085)) (lf 3154468903) (lf 5973385299) (lf 1693419987324829752)) (node (node (lf 84628054252200188107210760) (lf 15435874368) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 1794139) (lf 3244331)) (node (node (lf 1288047087694594070) (lf 16913309820) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723570860061) (lf 133606435250403) (lf 3162467))) (node (node (node (lf 2885902347) (lf 95667980976156) (lf 2885902347) (lf 2885902347)) (lf 7046897705) (lf 7315497035) (lf 1974385)) (node (node (lf 14161191059) (lf 11677491246) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 16443416725) (lf 139104127525053)) (node (node (lf 32437673631771) (lf 14362001486) (lf 32437673631771) (lf 32437673631771)) (lf 12416639143) (lf 53332555817045) (lf 3440955)) (node (lf 35736342749201) (lf 1499311) (lf 128108608643271) (lf 3424627))) (node (node (node (lf 95118293082253) (lf 10603487262) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 16175079629) (lf 134706483585203)) (node (node (lf 1237015) (lf 12214452278) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 53332287348821) (lf 3514795)) (node (node (lf 102814874558603) (lf 128657222615126) (lf 102814874558603) (lf 102814874558603)) (lf 101717107974297) (lf 123709890977949) (lf 3293509)) (node (lf 88521357598865) (lf 696393) (lf 136904835915977) (lf 3391869)))) (node (node (node (node (lf 2617319431) (lf 15369109520) (lf 2617319431) (lf 2617319431)) (lf 1417379) (lf 1646665) (lf 129758144512170)) (node (node (lf 96216999387271) (lf 12214255651) (lf 96216999387271) (lf 96216999387271)) (lf 11879686285) (lf 133605361361107) (lf 139104933028021)) (node (node (lf 118209782161559) (lf 126456320278586) (lf 118209782161559) (lf 118209782161559)) (lf 8929061901273685835922) (lf 136903762043033) (lf 3490079)) (node (node (lf 121508719763613) (lf 136354475212896) (lf 121508719763613) (lf 121508719763613)) (lf 103916399648939) (lf 53332555800609) (lf 3391835))) (node (node (node (lf 13745036271623) (lf 117657945423896) (lf 13745036271623) (lf 13745036271623)) (lf 127004935774343) (lf 50033081294923) (lf 9298240007367613317292)) (node (node (lf 6493974569610265067656) (lf 15704809578) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524510375) (lf 7852466261) (lf 136905574121656)) (node (node (lf 101715094462601) (lf 16643981376) (lf 101715094462601) (lf 101715094462601)) (lf 16443154581) (lf 1558295504352788506) (lf 3211569)) (node (node (lf 10805829787) (lf 136354877866086) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 827491) (lf 3178857))) (node (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (lf 15637749927) (lf 14832738507) (lf 16175177961)) (node (node (lf 12013756563) (lf 123156980039726) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 1540279456911474710) (lf 139104060407996)) (node (node (lf 50031738724379) (lf 1876046) (lf 50031738724379) (lf 50031738724379)) (lf 100617327796375) (lf 68725718605901) (lf 3350935)) (node (lf 35736342732825) (lf 35738222010417) (lf 127558852821158) (lf 3309941))) (node (node (node (lf 17043571204107) (lf 102265185058846) (lf 17043571204107) (lf 17043571204107)) (lf 129205167022219) (lf 15101141137) (lf 134156727763122)) (node (node (lf 47830836387863) (lf 12214640694) (lf 47830836387863) (lf 47830836387863)) (lf 32439284424723) (lf 53332287348761) (lf 3211535)) (node (node (lf 120407194820747) (lf 138552827412566) (lf 120407194820747) (lf 120407194820747)) (lf 136901614297241) (lf 121510733389981) (lf 3359055)) (node (lf 123705863938193) (lf 1745097) (lf 132506789159081) (lf 3539325)))) (node (node (node (node (lf 2617434119) (lf 133050571571216) (lf 2617434119) (lf 2617434119)) (lf 1876137) (lf 12101532535098123534344) (lf 129207784521898)) (node (node (lf 9346855575561) (lf 1335360) (lf 9346855575561) (lf 9346855575561)) (lf 15906218125) (lf 120410953375891) (lf 9150688575524852891828)) (node (node (lf 118209782210711) (lf 136351925076026) (lf 118209782210711) (lf 118209782210711)) (lf 4094107701) (lf 136904298930377) (lf 3227941)) (node (node (lf 8117414157133615939732) (lf 15704342629) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12550824091) (lf 193520556769312) (lf 3244381))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 129207314784459) (lf 925743)) (node (node (lf 1812127763) (lf 16241680498) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 14832804051) (lf 2072701)) (node (node (lf 6789122479188201341064) (lf 14630469699) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30239992635415) (lf 120410684874907) (lf 3309875)) (node (node (lf 1318945) (lf 136355146301546) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 1876195) (lf 3244397))) (node (node (node (lf 11476885643) (lf 123155772080156) (lf 11476885643) (lf 11476885643)) (lf 12416524425) (lf 1941709) (lf 1990771)) (node (node (lf 10182981059645284720658) (lf 128654538260526) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132503030849709) (lf 118211661586583) (lf 3187075)) (node (node (lf 50029859659787) (lf 16241279054) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558581) (lf 53332555702301) (lf 3473729)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 66528037642343) (lf 3424633))) (node (node (node (lf 25840603766799) (lf 117658348077086) (lf 25840603766799) (lf 25840603766799)) (lf 4094009387) (lf 123158994157712) (lf 68727597867123)) (node (node (lf 30238650327047) (lf 131953610063926) (lf 30238650327047) (lf 30238650327047)) (lf 92484965266054652776169490) (lf 66526963769417) (lf 3178773)) (node (node (lf 6862900449933387776138) (lf 126458467762266) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1116994424628740264) (lf 139103322218701) (lf 3162451)) (node (lf 352291) (lf 1876181) (lf 1925227) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23324e7c49d09c1 0x202a167c2cf05b2 0xb3e1678805059a 0x27464e2863d12c1) (w 0x274e31d863d12b1 0x23724eac4290801 0x23824ebc9b30c7e 0x275e4eb863b0c92)) (q (w 0x1d64387c7f90e1d 0x1d624edc1af13b3 0x27641f049dd8ff2 0x264c280884293bf) (w 0x5840d749e1938a 0x1d8e378876293c7 0x1bbc3b049e587c6 0x1f7a4f3c71707c6))) (q (q (w 0x27ae3ae89e98fc2 0x10a429649ed8d56 0x27c62d785d493df 0x1cd24f9c5150801) (w 0x1f843d347358ff2 0x27de2cf89f58fbe 0x74c2cf49f98d5a 0x27f631d888693f7)) (q (w 0x1f724ffc70f0f45 0xdb43564a018ff2 0x28163fc874a9407 0x84c3b787a10e45) (w 0x79c2cf4a0787e6 0x282e31d896c9413 0x282a500ca010e81 0x95c2fe4a0d8b5e)))) (q (q (q (w 0x284622a89d4941f 0x284e4e2863b136d 0xf8a38cc6f10e31 0x155443342cd859a) (w 0x40c4f14a159306 0x219a50cc1d3142f 0x9cc43b4a1b8756 0x18ec48d4a1d90e6)) (q (w 0x4542744a1f922e 0x18e432089b29443 0x28960b081b09447 0x73c4094a2783a6) (w 0xc3c0084a2983a6 0x1fa439d4a2b8412 0x84c180871b0e77 0x28be1b28340945b))) (q (q (w 0x1a8a518c3ad07b9 0x10a42744a338662 0x3d40d94a358842 0xc941884a37839a) (w 0xa4414986d29473 0x28f650287589477 0x74c1d683df070e 0x24ac2b68938947f)) (q (w 0x189430d4a419252 0x291625e8a109487 0x291e2a385450b52 0xfcc3cf87db0ed5) (w 0x8e42eb4a498aca 0x293628b86ba9497 0x6ca527c6890ced 0x1ad2528c3e113b2))))) (q (q (q (q (w 0x7d44414a538be6 0x295e37987ec94ab 0x1d8452cc7ab0f51 0x1dea52ec59d14b7) (w 0x1eac3be477b8f92 0x1bb637687448efb 0x1d6a3a2c9ff0b39 0xf8452fc7ef0fe2)) (q (w 0x5b40b8801094c3 0x29963fc879494c7 0x1bbc3a94a678f46 0x1d363f8874c94d3) (w 0x29a43cd4a6b8e22 0x2274531890e94d3 0x22ae455801094c7 0x298c0b9816b02de))) (q (q (w 0x29b653287ec94c7 0x42537ca5d07c1 0x227c0084a71918e 0x22be4578010913f) (w 0x100244ec89d0021 0x27ca539c57f0af6 0x296c1f049f38a16 0x17141e286d294eb)) (q (w 0x29de11182250b86 0x6060c1800b0301 0xd120c1c7f90e81 0x27ac3564a799402) (w 0x29f63b183e094f7 0xd1453fc1830eb1 0x2a0e17783889503 0xd14542c6ef0e8d)))) (q (q (q (w 0x17143684a878e2e 0x1f843c54a898b86 0x1e1a545c7130f17 0x2a3e3ee8a8d8ff2) (w 0x492548c6ed0e25 0x22640084a9381a2 0x23c41b289749133 0x15d42004a95924e)) (q (w 0x23c427a8902952f 0x2a343d14a9991ea 0x2a763f887ee9537 0x1ae238bc6ef0e2d) (w 0xd944cb4a9f8a2e 0x1672550c8f51256 0x89a377c6ef0f52 0xfca453c96b114e))) (q (q (w 0x17143694aa38ece 0x231c1134aa58b86 0x18f443e48c7935e 0x18f449249af9116) (w 0x1c92554c933154f 0x1512375c2130dd6 0x1a2435c472581aa 0x2ab624f84e49557)) (q (w 0x42139c2730c35 0x1d343a14aaf81ae 0x2ace34486749563 0x1dda55ac5af0c2d) (w 0x11d453947778ff2 0x2ae63f88796956f 0x1ad255dc4870a65 0x17a44b64abd8d12)))))) (q (q (q (q (q (w 0x17b42ec4abf92e2 0x17a44704ac18466 0x190c46f4ac391ba 0x2222563c8d1158b) (w 0x21f2564c88b0c72 0x2222565c8870c8e 0x21b2566c87d0c86 0x239a567c3ad0756)) (q (w 0x2492568c84f076a 0x2b564668ad38c96 0x26ba56bc9e70365 0x4256ccacb0bd2) (w 0x191c4974adb912a 0x191c4b64add924a 0x228c0084adf929e 0x16fc2e286729147))) (q (q (w 0x142c24a84e495c3 0x197421585fa95c7 0x221c0a788628bf7 0x19144704ae5922e) (w 0x18e446f4ae79376 0x16d2573cae70c7e 0x2392574c0610c36 0x2642575c8d309ea)) (q (w 0x25e2576c8d70c8a 0x2bbe42f89990ab2 0x2bc6148829d0c35 0x2bce2e1845f0c6d) (w 0x1f3a57ac2cb07c5 0x2bde3a787cf8fc2 0x1d6457cc7f90f95 0x197257ec66515f7)))) (q (q (q (w 0x8841bf4aff8c42 0x9641754b018436 0x2c1652f83de9607 0x297c3624b078d8a) (w 0x2c26248840094bf 0x2c2e3e687f10e85 0x168252bca570f95 0x170c31a45a193ea)) (q (w 0x2c360c187ec8c6b 0xe22587c75907bd 0x1fa436e4b11947a 0x84c001871b1627) (w 0x2c5e2ee86aa962b 0x223a58cc5010d59 0x1fc43e64b1b8cfe 0x1bcc3e586648f9b))) (q (q (w 0x2c760ba889e8f97 0x2c7e4df83651261 0xa58dcb1b1121 0xd0a36ec6df0dba) (w 0x199a36fc6f30e82 0x5d445747418cfe 0xd1450086ae9643 0x2c8e1d283de9403)) (q (w 0x2c961b18365108d 0xf7c593ca3d0715 0x23241b288cc9653 0x2cb61b188e89657) (w 0x1b12378c6f10ea9 0xd9c58c47558cfe 0x82c2df85b29633 0x2cbe50287ec8b67))))) (q (q (q (q (w 0x18430f4b318712 0x2cc43624b3380be 0x1974215847e9663 0x2cde1b283e2966b) (w 0x185a59cc3ab1249 0xe9436a4b3b8c4a 0x2ac41a04b3d8cfa 0x2cfe31286d09563)) (q (w 0x19a25a0c36510f1 0x15c454b4b4385f2 0x1a7a5a2c541152f 0x29fc1a14b47898e) (w 0x138a5a5c3df1693 0x1b525a6c9f3021a 0xcd43684b4f8cfa 0xbe41c44b518dae))) (q (q (w 0x2d560b483c496a7 0x1dfa5abc4cb0dad 0x19fc4b1477f8fd2 0x2d6e2ee86ae96b3) (w 0xb3c47082cb1039 0x2d761b38936859f 0x13945afc4230829 0x12742a54b6189d6)) (q (w 0x2d962b5840096c7 0x1aaa5b3c3af10a9 0xc42754a7994f2 0x13142004b69805a) (w 0x2db651a84e516d7 0x19f433f86b5126d 0x2dc6263840096df 0x2dce283850d0801)))) (q (q (q (w 0x10025bac2950789 0x2dde27484550842 0x100228fc51f0801 0x12fc2004b798846) (w 0x1aec19886a096f7 0x15a45b24b7d8d6a 0x2e0627d86ac96ff 0x6e42d44b838cfe)) (q (w 0x1ae413085f8970b 0x20a400845f98d6a 0x1bcc3f686c69053 0xc58987668de7) (w 0xcd4351476787e6 0x12fc2d44b138d9a 0x8540084b8789ca 0x2e2623a8400842b))) (q (q (w 0x2e2e35a85c516f9 0x14ac5c6c45d0b51 0x16a2295c3f507f6 0x131c3684b8f8852) (w 0x23241b1882a9723 0x16c62df85b09727 0x166a5cac4230825 0xfec2c74b9794ea)) (q (w 0x1274272458d8b1a 0x2e664f98a208b1f 0x15145cdc4cb0ce5 0x15b436a4b9d892e) (w 0x1ad413086b8973f 0x13ac21184e49743 0x2e961c986d29747 0x15125d3ca8b09ad))))))) (q (q (q (q (q (q (w 0x6ba5d4c54b08ae 0xc2c33d4bab81ee 0x2ebe3f88710975b 0x73c1c48a6b0361) (w 0x10ec3b34bb1875a 0x10842ec443b886e 0x16bc3394bb38856 0x2ede535838a976b)) (q (w 0x1b425dcc50f09c9 0x1842244bbb853a 0x6ca5dec5450a82 0xf7a5dfc3431522) (w 0x29ec1ef4bc1876a 0x16a40fb84809787 0x1e525e2c3fb07ee 0x167a379c5310de6))) (q (q (w 0x1e5a5e3c4d91536 0x146c2004797975e 0x146428f4baf8a42 0x2e262378b888a3f) (w 0x6c45e4c9ff0b3d 0x6ba5e6c0811797 0x27dc3574bcf829e 0x111a5e8c5df0a02)) (q (w 0x14d25e9c4010922 0x299c2cd4bd58aa6 0x1d5c3ba4bd78a66 0x2f66001843d0dd2) (w 0x17f25edc62b0c29 0x1a4c34582270c52 0x2f7e31e88e097bb 0x23325f0c1bf07bd)))) (q (q (q (w 0x2a143c74be383a6 0x2f9632388dc950b 0x6bc5f3ca910685 0x237432388d097d3) (w 0x2fb60ef88cc97d7 0x2fbe26b8a8b0365 0x6ba059c0b3027d 0x17b42eb4bc99792)) (q (w 0x213a5f9c23517e3 0x1b0c2ac83a50346 0xefc4274bf58d82 0x2fe60f288cc97ef) (w 0xfca5fdcbe310e5 0x50c41547718ee2 0x18dc11b8bf097fb 0xc42eb4bf1844e))) (q (q (w 0x2fc410d8bdd0baa 0x16bc33986930d1e 0x45c4154bff87f6 0x300e3d1859c9803) (w 0x232a602c6570d69 0x21cc1e688cd075a 0x30261d688cc980f 0x28aa3c7c7ab0f1d)) (q (w 0x2c13c4c0b84ee 0x2cbc3634c0d8622 0x10542704c0f8712 0x1eb43b18bc09823) (w 0x1d263b287489827 0x3056270802f09c9 0x1ea43d587f50d8d 0x305e1d783888f53))))) (q (q (q (q (w 0x18dc1138bf30621 0x30662d782931816 0x8fa60dc3471191 0x16bc5ee85d706ae) (w 0xd541148c1a983b 0x86c31b85ed0bae 0x1fbc3f88743183a 0x187c02b806117ea)) (q (w 0x3bc06980111832 0x2ffc1fd862109ca 0x1a4c33e889511b6 0xbbc26584cf098e) (w 0x19cc34788e70cf6 0x17523f7cbeb0b5e 0x86c5ee8c198826 0x1d241a34bdd8b5e))) (q (q (w 0x89c2f68c189837 0x23543f78bdd0c6e 0x225446d8bff07f6 0x16bc339868f0d26) (w 0x18455747ef97d6 0x132c3f78b9d0a82 0x16bc5ff86730cf6 0x1fbe46d889517d6)) (q (w 0x6c2557cc151821 0x166a4ffc59d13fe 0x189c4eb4bdd89da 0x2ffe46d87ef0802) (w 0xc411a8c0b1819 0x1a8c2f885d50bae 0x19ec30f832b044e 0x18bc5ff85af0ce6)))) (q (q (q (w 0x1fbc20084590c56 0x16723f7c8db112a 0x2ffe2998a6794ce 0x1bca606c103035d) (w 0x1e2c26b46f3886a 0x95435d4c118f4e 0x187a60cc5f10bae 0xd2433a4c1d84f2)) (q (w 0x17c411a85d68693 0x1a341828674983f 0x111c00284129843 0x309631e88d09847) (w 0x309e3fc87a30b31 0x1dac1f94c298f2a 0x175c01884128ed7 0x17f4616c5d51857))) (q (q (w 0x309c3c34c2f8436 0x1774616478789aa 0x309661288e0984f 0x283e2ea8a0f0bb5) (w 0x3072618c5e90d69 0x8fc2ed4c1d888e 0xc1c60e80050826 0x30b42f68227060a)) (q (w 0x124c26086750b5e 0x18a43138401092e 0x1fbc46d8895184a 0x301a3f7cbeb0b5e) (w 0x30241c34c1d82c2 0x30d634486d09867 0x201261bcaf10789 0xf344654c3983ce)))))) (q (q (q (q (q (w 0x10fc2b585409877 0x30fe33e86c4987b 0xfca620c1610a69 0x10fc2a0476f8ede) (w 0x19ec19586a29887 0x27d43544c458ce6 0x1b4c2a6867d0b32 0x143c5574c478dae)) (q (w 0x1394086882a9893 0x232a625c4ed0a02 0x2fde0b0815117ee 0x2322626c509155d) (w 0x2332627c8cb0792 0x30cc4654c5187c2 0x30ce1778267073a 0x1e6a629c51d0d71))) (q (q (w 0x5f42a54c558f56 0x232c1e6887298af 0x1e564ee879498b3 0x31624eec1030685) (w 0x134262cc15102ae 0x15c43684c5b81d2 0x304e609859a98bb 0x185c30a8063088d)) (q (w 0x2cac1b68c0098bf 0x27ac1ef4c01919a 0x1a3c2bd86d093d7 0x318e36888e698c3) (w 0x1972632c54d0aa6 0x31a61628c678bba 0x30ba635ca730da1 0xe840088279182a)))) (q (q (q (w 0x18c223854501ae 0xfec26384cb0d16 0x9e2617c67b0ce6 0x2332636c3970522) (w 0x201443980811762 0xe8423d81b71196 0x111c2a285a90296 0x239c177806311a2)) (q (w 0x131c34784cb185e 0x19ec46d889507f6 0x11542004c2f8ce6 0x185446d8c2f18df) (w 0x1fbc5f58ab50b5e 0x2bac2ee86a8985f 0xe32638c8e5185a 0x1f7c3f0874f1812))) (q (q (w 0x444658c1518e2 0x2e740a580d70742 0xbbc33e8267112a 0x239c34584c70cf6) (w 0x18c22386730d1e 0x2f521c6c8d707f6 0x1fb43cd86c5183a 0x1d2c3a987f90f56)) (q (w 0x154c1ce8c331196 0x18541c68ab48743 0x30bc5f587ef0b5e 0x1b5c1d088e6871b) (w 0x100421f845711aa 0x236c61788d7071a 0x31b421a86730cfa 0x16bc33d861500c6))))) (q (q (q (q (w 0x22543f78beb156a 0xe8604081b0871b 0xc522d8c20b0b61 0x81411f43158412) (w 0x1a7e2e2869e847f 0x16d2350c5c50d41 0x81c13c45b58416 0xc5e104831684f3)) (q (w 0xc4a34ec5c50d39 0x82418843138412 0x1d2e2e28a328623 0x17f2351c5c50d45) (w 0x170c31b45fd8b82 0x1e6e1048a388c6f 0x2c4a3efc5c5168d 0x7fc13547f98996))) (q (q (w 0x17962dc85e484d7 0x10f22f3c5b90bcd 0x16f4343443d87ce 0x1a162de86848d0f) (w 0xc02181c2010605 0x80417f43018402 0x188e2dd862285ff 0x1232247c3e9091d)) (q (w 0x7f4118448d87d2 0x8be0fe822e8463 0x2b8a2d6c2030b59 0x8045164895821a) (w 0x28ce2be8bc4945b 0x2ba251cc3e717b1 0xf9c21d4ae38416 0x2ba60048bf08877)))) (q (q (q (w 0xa373c6e70005 0x1b8400146e98dd2 0x1b8e37180028dc3 0x84a001c6e50005) (w 0x1c7410946e58e36 0x1c7638f82128e37 0x84a38fc7210425 0x1cb412842138e46)) (q (w 0x1c863b483f284a3 0x107a1f9c76d07e5 0x1f1c326441f8ee6 0x1c2e3f8870a8c9b) (w 0x1bea128c7e104a1 0x1f2420f46fb8f92 0x1c1e3d58706883f 0x1bf2386c7ab0e19))) (q (q (w 0x1d9438446fd8eca 0x1c8e3f487ae8e13 0x1b82393c7e90e4d 0x1fac38d46e18fd6) (w 0x1c863f587208e37 0x1b8a394c7db0e51 0x1f6c38e46e38fb6 0x1cb63ed876a8e3b)) (q (w 0xa3b2c7c50f61 0x1f1438f40038f8a 0xfce3e283f28e3f 0x1e4a3b4c7a10f05) (w 0x1e84373476b8f42 0x1db63d0876e8dcf 0x1ba2399c7570e65 0x81400846e98eae)))))))) (q (q (q (q (q (q (q (w 0x86610c8010840b 0x42105c20b0021 0x8240084207840e 0x85e10b80108413) (w 0x423abc8710021 0x22fc008476f9166 0x1e0e45d80108ee7 0x423c9c84d0021)) (q (w 0x22dc00847a19186 0x4640180108f57 0x89a004c009044d 0x3c113400d801a) (w 0x16dc1f585ac801f 0x16b62df85b4844f 0x2b8a2dac5c50ff1 0x7445e647af80be))) (q (q (w 0x1f162e18ae88f63 0x13c627c84f10ed9 0x18c2008497088d 0x1f2611e83108f8f) (w 0xe3455a84550f8d 0x1fbc2d7861511b6 0x190446f47c797d6 0x1f863a683888fb7)) (q (w 0x1e6a3f4c157182d 0x24104434d869a 0xeac1ef47eb801a 0x17842f18a068fe3) (w 0x178e373873e8bc3 0x1cfe3568a8f09ad 0x2e6a3f0c7e10e21 0x130433d47f9897e)))) (q (q (q (w 0x1f1c56248038cea 0x1e5c29b47c791a2 0x40407e86e8909b 0xecc37548718366) (w 0x1b1c53685349167 0x22de1d7855902ae 0xf7a45dc68b1861 0x309a45fc3ad06da)) (q (w 0x36c25348c38b56 0x2ba637487b495c7 0x2b6a589c2c507c1 0x2d1e006800f0012) (w 0xbbc5cdc4830ced 0xeb40b988ca978b 0x2f365e083df109e 0x72c427816910e5))) (q (q (w 0x2f661b68bcd03ae 0x13aa5f5c67d0ce5 0x146445d4bf18822 0x305e245843a9813) (w 0x14ca60ec76307bd 0x297c5e04c2794da 0x16ac3108c5e985f 0x1f3c3f686630d82)) (q (w 0x30ce299879914ca 0x300456881db185d 0x121c46984e5119a 0x316432188df1866) (w 0x239c33f88d5109e 0x3e439f4c2f91a2 0x11ec61788048e7f 0x13144728c250a9a))))) (q (q (q (q (w 0x15a42be857b097e 0x1f1c47188db0802 0x301462f87da985f 0x30c42d988dd0ad2) (w 0x100426284cb0f8e 0x1f6e6178c2511b6 0x1b12617c7970a65 0x309e1d78157184e)) (q (w 0x232a619c9d907bd 0xf444644c598792 0x100c26d4c6d90e6 0x31d617c8be898e7) (w 0x15641da8a610d89 0xefc36a4a618cfe 0x31e6149863698ef 0xdb45fe4c7b8c3e))) (q (q (w 0x2ff6466835d1802 0x135c07b80f918d9 0x1cfe1b3873e98db 0x31f662f86571859) (w 0x16a263fc76d0f75 0x230c3544c818fb6 0x2cfc47348c38cc6 0x23241d68c589907)) (q (w 0xdb433f873f1786 0x32163128ac498b3 0x32264738c878da2 0x20140f08c8b98b2) (w 0x121c466847b11a2 0x146c26388d31056 0x100464084ed0a0e 0x238c47287db11b6)))) (q (q (q (w 0x317a646cc250f8e 0x3f421d4c8f8c4a 0x14dc23384db0202 0x1c443898ab90f16) (w 0x213c04081510362 0x7c40fa880510e6 0x13ec27c882b03f2 0x32460df889311b2)) (q (w 0x14dc649c46709a9 0x1c443898ab90f16 0x213c04081510362 0x7c40fa880510e6) (w 0x325664881bf03f2 0x1ab264bc0f709ad 0x1d8c3ee83df167a 0x239c6368791151a))) (q (q (w 0x3254415836d18b2 0x6fc24388cd1922 0x290c4734b3d91a2 0xf545e08277086a) (w 0x45c6008adb08da 0x139460a88950806 0x1d6432188df09c2 0x6c438a870f0ef6)) (q (w 0x21cc427808102a2 0x6fc0f881f5119a 0x188c3b687c09487 0x179c21b8c7e98b3) (w 0x27a43bd86ab08da 0x6cc16a87130e2a 0x2e14439808115ae 0x2abc20180ef0b8e)))))) (q (q (q (q (q (w 0x233c46c84e109ca 0x193c46d8401095a 0x1f6c23d880511a2 0x19fc466836d18db) (w 0x120c521882b037e 0x2cf4469847b100a 0x238c3ed88d1095a 0x31fe46d84010f8e)) (q (w 0x1b545c2819503f5 0x1394636867d09a2 0x20ac466836d037e 0x234c23d88051486) (w 0x1f6c46884ad167a 0x236c20087c711c6 0x120c63f88e7032b 0x31fe04081b298db))) (q (q (w 0x1c145c2870f10e6 0x234427280ef025e 0x140c382c47b100a 0x20ac1b68c6d0072) (w 0x23340df84831486 0x2cf4469847b100a 0x234446d8401095a 0x31b63e388e30fb6)) (q (w 0x190c2ac8c8311bd 0x6c43888ab90a66 0x213c260808102a2 0x7c40fa8a4310e6) (w 0x11ec40288d1037e 0x1c6c3dc85e69487 0xb4416a83b11907 0x1f741f183df0d56)))) (q (q (q (w 0x2ba41134c918eb2 0x198c07980f102be 0x1c3c57c81b30362 0x20432386431922) (w 0x297a079c67f06da 0x213c5688bc10ab2 0x19fc079887303da 0x224c46788d90d7e)) (q (w 0x321a079c36d037e 0x3cc47381950982 0x31b4521882b0c9e 0x234c23d8805119a) (w 0x236c20084ad167a 0x1f1c47187db11a2 0xf2407a88c881e7 0x20446587190366))) (q (q (w 0x1ab460383ad0fce 0x32241b6867f1786 0xe428187050982 0x290c415836d01e6) (w 0x11ec40288cd18da 0x12b44688b3d11a6 0x238c3ed88db0802 0x32342d381bf0f8e)) (q (w 0x2b6a079c8e5184a 0x6562728c1501a2 0x1c162a0854500c2 0x8d40204a438922) (w 0x32c06b835b028a 0x7d40bf80070216 0xd74595882b0792 0x6dc0df8bcd17b2))))) (q (q (q (q (w 0x86c02081448197 0xf141ae80070216 0xf7c0fd83d502fe 0xcd40c68395099e) (w 0x189436b86d1074a 0x191c46e80cb11ce 0x2040d8870f0eb2 0x236c20081b710e6)) (q (w 0x20142d481bf11a2 0x23340a587db08f6 0x15042a28bbd00c2 0x13ec64540cb8fb6) (w 0x13c43d9410b9056 0x1b1446182270ac6 0x1f3454e89e90cc6 0x19fc26987110e26))) (q (q (w 0x53c0818c4e86b7 0x23641ad83a10366 0x23744688081119e 0x6fc1da86470c86) (w 0x213c3e388e3119a 0x23440f8887303ea 0x2344644847b100a 0x120c26088cd0216)) (q (w 0x238c46d84010196 0x16a40df88d10f8e 0x290c46940cb8fb6 0x236c2008c250196) (w 0x3cc46a88e50fb6 0x42e0e48baa8197 0x23341b68a7b17b1 0x2ef459f88e70cfe)))) (q (q (q (w 0x131c4158c250a8a 0x32c27684bd0a36 0x236c20080f311aa 0x1f1c47188e50fb6) (w 0x2d3408a8ada8197 0xd6e2ac8c2681e7 0xe560bb817515b5 0x3202461ca9d0d85)) (q (w 0x236c20080cb0a32 0x3dc0fa882a94bf 0x1c645e081b3109e 0x198c46687d30ec6) (w 0x19f435d85ab06ba 0x237461885e918fa 0x6fc46984870c8e 0x2043e388e314be))) (q (q (w 0x309423d880511a2 0x236c200851911aa 0x18845fa4a7b8196 0x86c039865d153a) (w 0x2c0b582c50e22 0x6cc1ea837d03f6 0x4d409188cd15ae 0x30541ae80ef06a2)) (q (w 0x133c34c86bb09ca 0x30c42f4867d0982 0x20453d864711ba 0x234452f81bf10e6) (w 0x2354612847b100a 0x236c20085190fb6 0x28143f4416b8196 0x2e4c1ef82f90eb2))))))) (q (q (q (q (q (q (w 0x213c46688cb1192 0x7c41e683d1180e 0x5ac0df81a703da 0x235452f87c711c6) (w 0x18b41968b4682d7 0x2e8435c86d10daa 0x239a1a8c8db0d2a 0x14643ed835102d6)) (q (w 0x2b1446d84010196 0x27641d0416b91a2 0x6dc4668873179a 0x1aec2a2835d0296) (w 0x237461885e90982 0x309423d88050c8e 0x297c0df835111ce 0x1f6c0b580cb0a32))) (q (q (w 0x2b1446888db0802 0x1a5436840cb91a2 0xd462f48c2c82d7 0x1ae23edc48309c9) (w 0x139252fc35d0cfa 0x15642994a7b8922 0x19fc6314ad182a2 0xcd436b4ae98cfa)) (q (w 0x1b5c19a869e967b 0x115c30a4b4d8da2 0x11cc61c83e0979b 0x2f925ecc65d058a) (w 0x115430a4bf58b5e 0x2fd461ccc5f184f 0x2b1e4688ac70fde 0x29645044c4f91c6)))) (q (q (q (w 0x2f642398761100a 0x2d1e46d8b469413 0x23345a385ed1411 0x1b5c34883a50786) (w 0x213c2a6863118ca 0x77c5cb4a098aaa 0x1974174847e97b3 0x191c46e8c638bda)) (q (w 0x1a6c1fd83c3168e 0x31945a686d7109e 0x321432f854d0aaa 0x1e1a636c8d711a2) (w 0x1e1e614853108ce 0x234c2438c2518da 0x2d1a636c8d111ae 0x1a6c1fd83c318c6))) (q (q (w 0x2cfc5a686d718c7 0x190c46e88df0c4a 0x213c31e88e10c8e 0x234446b854d0aaa) (w 0x93c2f34c7d8cbe 0x232c17c88c89903 0x21cc5d28c8787a2 0x19a433e86d317ee)) (q (w 0x16ac3d18af90cc6 0x10d430a861b0b32 0x190c46f85310a66 0x2d342678bfc9913) (w 0x322e31288e5167e 0x117420084cd17f9 0x239446d86ad1916 0x232460083429917))))) (q (q (q (q (w 0x21cc27283d101de 0x19f433086d317ee 0x1e9c3a489e91916 0x1894472865f0f5a) (w 0x44c4154c018906 0x21cc46681e509ca 0x232a646c59b17c6 0x186c133838f174a)) (q (w 0x322c21a867d0cc2 0x300437889e90a6a 0x120c64687ad0f4e 0x237c3128c291912) (w 0x31f431e88e10c86 0x239c46888d718da 0x121c3c34ba58cbe 0x23545d28c4e9803))) (q (q (w 0x2ff41ef88cc974b 0x2d3436b84cf074a 0x30a62a688e518ca 0x27a412085e70d55) (w 0xf0c3ae8b4717fa 0x1b5c61484cf0d36 0x189459f8b4d15d2 0x18f432188e111be)) (q (w 0x1c8442787b90c8e 0x15342a885970aaa 0x13fc57588cf11b2 0x165e472865f09fa) (w 0x10025fec11309c9 0x1b5c614c5850b0e 0x173c055865c98cb 0x10d40a58615037a)))) (q (q (q (w 0x317a055c5310a66 0x199c2d58ae90b0e 0x2ac3cc87cf0cd2 0x79c17c884f100a) (w 0x232446688cb03be 0x13a424183d1079a 0x2f8c439811317fa 0x213a055c62511aa)) (q (w 0x236c0a88bf718ca 0x14d423481b095d3 0x190c46f862515d2 0x1eb438c863d11c2) (w 0x19a2574c7a314ca 0xbe430a8bf78b56 0x14c446488cb086a 0x2ff424183d1079a))) (q (q (w 0x299457c8ae910e6 0x190c46f86250f46 0x1674636c63d11c2 0x237447088df0156) (w 0x165c323863d0c86 0x20ac57588d511a2 0x316a055c8e50a02 0x313a2cbc68f0926)) (q (w 0x239c46b8ba50156 0x2e9664288e68157 0x2d325c8c4c51721 0x2e442008c5b88ba) (w 0x239c46d865f174a 0x31f61738b46974b 0x2e946274c8585d2 0x2ae0558c2511a2)))))) (q (q (q (q (q (w 0xf7a5d2cb911699 0x3542554c2583ca 0x102c627c4e909c2 0x1b145f18c069917) (w 0x1b141458622991b 0x1efc3114c918d82 0x32662f585d4992b 0xfdc6454c9b8816)) (q (w 0x14bc2ca80ab1917 0x1a7a64ecaeb09da 0x65c36982eb0442 0x17642c580b504a6) (w 0x102c2f58b4d0cba 0x167463683f507ee 0x14bc2ca8c9d037e 0x237457584ed0cbe))) (q (q (w 0x2394280882b0c8e 0x190c46f88e70c4a 0x2fea0cbc63d11c2 0x2fee331848317fa) (w 0x21cc20181a908d9 0x14c42418bfd09c2 0x1ecc3b6843717aa 0x233c46c8bfb044e)) (q (w 0x1fb457c8c550efa 0x6a633f8c8d0cfe 0x19fc0d487f51919 0x10de24185328353) (w 0x2cac3558c6907c5 0x23341d688cb0792 0x1b14310877d8cfe 0x1d8c54e89e90d82)))) (q (q (q (w 0x16743d687a50f4e 0x19fc32386430352 0x13b431e88e1032e 0x20ac57584fd09fe) (w 0x8fa0cbc8e50a02 0x94c01681a9822e 0x31b42058bb309ce 0x237c312865d17c6)) (q (w 0x23745fe88730c86 0x2f8c63644e78c8e 0x2ff443984e70bd6 0x316a273c64711ba) (w 0x236c27389f30a16 0x299464484830cbe 0x18f447086250f46 0x239c32188df032e))) (q (q (w 0x191c64588dc89cf 0x21cc0dc84e49657 0x14bc59580ab15d2 0x2e444f740ab91ce) (w 0x139c4158bf90156 0x1e8c5328c890906 0x18940cb865f0b2a 0x237c31e88e111ce)) (q (w 0x300446985990c86 0xfb464840ab832e 0x1bac3de87c30bce 0x1ab4145824f063e) (w 0x27a436086c50d52 0x16643d287a7153a 0x236405583ed8cfe 0x191c31e88e51126))))) (q (q (q (q (w 0x318a055c1970c86 0x2d3436886d707ee 0x190c46e88df0c4a 0x1554473884f0c8e) (w 0x2384055854d0aa6 0x2ae2ca865f0c7a 0x326a0cbc40b0ba9 0x27be5f284e78b5e)) (q (w 0x190c46f88e30fde 0x2b1c27388dc95d3 0x237c5ef852f0c8e 0x2ac4718aeb0c86) (w 0x2cae215865c958f 0x2fee16283e31199 0x309a510c4111441 0x100432388dd0b5e))) (q (q (w 0x2ba446d838d0926 0x18f447080ab11c6 0x18f447088e313de 0x31124f7cac50156) (w 0xfdc5f28ae98b5e 0x238c46d86250fde 0x120c31e88e10156 0x2b1c4f788d30f0e)) (q (w 0x2fd462f4c5b958a 0x238c297838d07ea 0x316c56287870906 0x2b1c05589ef11a6) (w 0x27be2d786148f0f 0x17625fac4930ce5 0x1a3c5fa4c5b846a 0x237c2d78c8e97eb)))) (q (q (q (w 0x14bc46e8a090c86 0x2b1c31e88e111c6 0x1e1c2a988e70156 0x45c27440ab8c8e) (w 0x282620585d88f0f 0x11fa563c6910ce9 0xfdc1fd865d190a 0xcd435485dd169a)) (q (w 0x239436b86d10cfa 0x21cc0b481bc98c7 0x17ac4f84c698356 0xf644664c6d8fde) (w 0x6fc03a8c6887b3 0x10844f84c6981de 0x2d1c20085ed190b 0xa4419a868f087e))) (q (q (w 0x1b5c3688ab513de 0x151a644c8db0c4a 0x32760b88c8d888a 0x103c62284a315b6) (w 0x236c3f78c6d07ee 0x190c46f8c890b5e 0x100424b838c993f 0x103c56d4ca191b6)) (q (w 0x17ac62289f10946 0x18c21f8ca107ee 0x213c64f8ab513de 0x16bc64488e70ac2) (w 0x190c46f854d11b6 0x159c5f6859e993f 0x233c46c872d0f3e 0x177414a865c8acf))))))))) (q (q (q (q (q (q (q (q (w 0xd412f841f168e 0x136407781410286 0x6fc5fc882b080a 0x5a42a240358b3e) (w 0x167c20fcbe310e6 0x159c2af884f17db 0x1f945468a59006a 0x133c26087dd0fc6)) (q (w 0x2d346318335098e 0x239c31286d70da2 0x2bac469854d0b2a 0x3204356403591aa) (w 0x120c20f45678d52 0x2be452c86630b3e 0x89c2b387dd0fca 0x1c843b687b90f66))) (q (q (w 0x153420fc8cf11b2 0x213c33f855d0c9e 0x15223f1c6430ac2 0x232c63881730c1a) (w 0x27a436188cd075a 0x18843d287a7153a 0x13542418aeb17da 0x1ab25f6caeb11a6)) (q (w 0x1f74361859f07b2 0x1e2c5468a9d0f4e 0x105c2028bed0f12 0x234c2a686210fc6) (w 0x2394471867f15d6 0x327c01a8561109e 0x237432188df11aa 0x11b21ecc0ab0c8e)))) (q (q (q (w 0x107a3f1c4d918d2 0x213c33f86430c9e 0x31443be88e4883f 0x1aa42ee865d058a) (w 0x1eb43d3876313d2 0x239433f8aeb0b3e 0x11fc07480b28efb 0xd74094865d1056)) (q (w 0x27a435486ad0bba 0x10fc3f184010ef2 0x1df40df8541086a 0x135426c848301de) (w 0x236c20f8417080a 0x2bac469854d0b2a 0x2394471867f0aba 0x327c01a8561109e))) (q (q (w 0x237432188df11aa 0x2ce1ec80ab0c8e 0x4a639087b90acd 0x185c14783cd04f1) (w 0x120c22286630b56 0x21cc0b485450a8e 0x177432e859f17c6 0x1f343d387dd0d52)) (q (w 0x2cc3c4878b151a 0x158433f884f07b2 0x239464f88e3006a 0x191c46e8aeb0a9a) (w 0x2ac46a864311be 0x18946448b4c806b 0xd4256855b11ce 0x191c46e864311be))))) (q (q (q (q (w 0xd62a680ab11aa 0x2ce33185ab0ba9 0x123201ac03517bd 0x32633286630192) (w 0x19fc09487dd15f2 0xe32094caa30efe 0x89a1ecc49d09ce 0x4a63b681290f66)) (q (w 0x111421f89f30329 0x65646d85410a8a 0x107e313843f0c29 0x124433184010b56) (w 0x2fe441581950906 0x1f9457c8a590b3e 0x1762256c8db0fba 0x5b456d841116d2))) (q (q (w 0x1c862a08545088a 0x21cc3d884731009 0x10fc2a3814b02d2 0x177439084910802) (w 0x4a420b84ad0d52 0x15842ae867f109e 0x153446788d911b6 0x237c1ec88e309a6)) (q (w 0x237431e88e10c86 0x290a094c8d50c8e 0x189459f8b4d098e 0x239c2ad8128895b) (w 0x238446f83d9095a 0x191c31e864311ba 0x153405588d511ca 0x5c456d4129806a)))) (q (q (q (w 0x1de62a08547093e 0x100456d840b1731 0x1df646d843f088a 0x127c3be8a210ef1) (w 0x237446f81951486 0x158442786470c86 0x20ac276854d11aa 0x12b446f47798a02)) (q (w 0x1df631e864311c2 0x153432f877911ce 0x4a405588d5006a 0x1274382477991ca) (w 0x1c143bc88e28e0b 0x153401a812909da 0xfb201ac0ab11aa 0x1662094c6430c8e))) (q (q (w 0x189463187e514b2 0x190c46f812911ce 0x1654472889311b2 0xd431e865f11c2) (w 0xe945cb88cc87db 0x1e43744779858a 0x1a424480a100fa 0x93c3de86eb0166)) (q (w 0x1a7c35685670632 0x1de462386d30cfa 0x77437e8af913d2 0x20143d687a30f4e) (w 0x213c16284790b32 0x105c2f584211656 0x18942b88a970af2 0x4a446e88df11ce)))))) (q (q (q (q (q (w 0x236446d86470c86 0x23544728893119e 0x18f447088d30156 0x1a61f6865f006a) (w 0xc7c12784171905 0x1aa43568c710516 0x224c46c86c10d8a 0x328203cc8dd11ca)) (q (w 0x31b42f589ef087e 0x120c5f5407d93e2 0x2a744f484d500f2 0x1e8c3d287a7151a) (w 0x234c64488e70b32 0x237c03e84030b5e 0x238c32388dd0c86 0xd431e88e100d2))) (q (q (w 0x1fba03cc0ab11aa 0x2ce29c89ef0842 0x1e405984210719 0x190c46e88df00fa) (w 0x238c31e88e10c8e 0x1a605588d500d2 0x89c64883f10191 0x1c743b487230f7e)) (q (w 0x93c18f82130dca 0x1b0435486ad0516 0x2be454e89e90d8a 0x16643d187a50f4e) (w 0x134c44988d90cfe 0x190c46f83d911c6 0x2354470864711ba 0xd64016823e80f3)))) (q (q (q (w 0x17ac2ec8253146a 0x189454b8b2b0816 0xf6403c88e70efa 0x191c32188dd11be) (w 0x238446a88e511b6 0x2d8c0b8859280f3 0x2ce20584e080fb 0x1a401a863d00f1)) (q (w 0x296c2cd40698156 0x30743d6407987be 0x2ba41fb838c8253 0xbe4598424f91b6) (w 0x5f442788cb075e 0x23242a5814b02e2 0x305456d8117088a 0x20ac2768c4b09ca))) (q (q (w 0x3221ecc67f0a02 0x1dfc1138c9114ae 0x1db455187b30f82 0x11e40e8880487db) (w 0x2964089859d10e6 0x16ac27486630fa2 0x112c2008c9b0816 0xf64241849107da)) (q (w 0x233c46c88db0bfe 0x13f427a84ff09da 0x193c280882b11aa 0x238c56285c70cfe) (w 0xfdc03e43d997ca 0x12741c6844507ea 0x312c60a8adb158a 0x1afc1ec849d0e0a))))) (q (q (q (q (w 0x2bac27680350b2a 0x239403480ab11aa 0x176412981a8806b 0x17ac5958b9909d2) (w 0x12b454b85750816 0x9e203ec62511b6 0x151436b839b0522 0x108407984e28353)) (q (w 0x3ce46d81a9152e 0x3cc24885391699 0x185430b843f088a 0x2b14312807d0b66) (w 0x14044158aeb09da 0x2ac46a88e500d2 0x2f9203ec03511ce 0x1c142708a970816))) (q (q (w 0xd4473807d093a 0x235457584ed11b6 0x2d8a01ac0690156 0xd45ef406982e2) (w 0x1f601e8264806b 0x43c0b480950379 0x79c415884f100a 0x21cc0df8bf903be)) (q (w 0x10942eb40ab919a 0x30442cd40f38bb6 0xe6e1d58bd88353 0x16bc4f7845718bd) (w 0xfb620884e887b3 0x6ba1f8c42109c1 0x10a41f844898e8a 0x317c33586d2895b)))) (q (q (q (w 0x151c06c84a889c7 0x15ac21f8c3d0e0b 0x2e24470476987f6 0x11bc06547798c7a) (w 0x2f7c01a88d70efb 0x1efc1fb87788f7f 0xd601a88d711b6 0x151433b814b1505)) (q (w 0x1f8e07b84d88f7f 0x1fbe223800b094d 0x23965c485070b51 0x313a3bec4750ef9) (w 0x2f7a56dc3f70842 0x3bc3ed477d8efa 0x2bae24186668fb7 0x151a598c6311699))) (q (q (w 0x12a400580d90892 0x13046184449977a 0x151c21f84010a3a 0x15843774b698a8a) (w 0xe244278bd98ea6 0xbe45b4814b02d2 0x301c46d83d11192 0xd4439864711ba)) (q (w 0x167c5c9812897d7 0x13dc4668c0707a2 0x2fae4398beb1056 0xfdc2f9842916f9) (w 0x238c47388db17d6 0x235c4398c3b006a 0xfdc5be4beb97be 0x20ac1ca8b690a4a))))))) (q (q (q (q (q (q (w 0x23742f48bf90156 0x21cc01a88db0c8e 0x2da646b8beb17be 0xf8436382c515fd) (w 0x1eb43d28763153a 0x23346038aff8b3a 0x2fae01a8be50bd2 0x14945be4bed97be)) (q (w 0x213c2bb85730802 0x23345fc81df1056 0x1002608c8db0bd2 0x2f9260ec5770ae6) (w 0x2fb4608c0351822 0x31e261dc8e70a9a 0x311e30a861f08c6 0x235c5b48c3b17bd))) (q (q (w 0x30ee289840096d3 0x12442a38b7d087e 0x17a446d872102d2 0x213c2b08afe8e43) (w 0x1c8647385e90e42 0x312e38e872f04d5 0x2334603872117c9 0x1c8601a88e710e6)) (q (w 0x2f7a603c11d07d9 0x10945be47218e42 0x13a421f844517a6 0x44c0ca85471486) (w 0x2ac41583950a2e 0x1c8443988db17f2 0x17a457f40ab806a 0x15345f688e6832b)))) (q (q (q (w 0x235c5b488d30156 0xe546088bde872b 0x235c5b488d30156 0x151c50886ba8157) (w 0xf145a3816904b2 0x197434a8697052a 0x189459f85e90dae 0x21cc5ef83cd11b6)) (q (w 0xe5646a8be5006a 0x189459582c514dd 0x77c46583ab17be 0x213c43988cd079a) (w 0xe542a68a970af2 0x235446b88db0156 0xe563d4859c8157 0x1b42390c031047d))) (q (q (w 0xf3464347a98c62 0x175c39085d49487 0x29be276859e8e43 0x2bfe205851309d1) (w 0x2df2055c0ab1589 0x2da62f48c310982 0x236c2a28547148a 0x1aec1a78720948b)) (q (w 0x10021a7c5d71832 0x13742848541087e 0xc41a78b950846 0x11fa5f6c5d50bae) (w 0x304632e825918fa 0xfec34c85410c1a 0x2df435d8b6907ee 0x236c2f48bed1862))))) (q (q (q (q (w 0x31461ae86b696d3 0x284446684c707c6 0x236c306865d058a 0x13b45f1859f14b6) (w 0x12f461d84a898c7 0x11cc631854101b2 0x2da427687b1100a 0x17a4522814b17da)) (q (w 0x191c31e88dd11c2 0x12a646b803511b6 0x291628985090801 0x12a646a84a90155) (w 0x187c317805f04f1 0x17bc0cb4b698c2a 0x2fb609083ec832f 0x30ee2ea84231859))) (q (q (w 0x318e292851d0801 0x30c4634c4cb16f9 0x11744ea4c6d8bd2 0x31e66368c71898a) (w 0x2df263ec03511b6 0x2aba640c3f70be6 0x31f45f24c8796f6 0x1b1452f83de98fb)) (q (w 0x31f45ef4a5f875a 0x9645a344a98952 0x197434b86bb052a 0x189459f85e90dae) (w 0x1c16382854098fb 0x32263168af10dad 0x324601a8c7d17bd 0x233264fc62b0801)))) (q (q (q (w 0xb142cf87ad14fa 0x1b5c32e8be3074a 0x29f627686250bd2 0x2f9401a8c9117be) (w 0x2f8e25480ab11ae 0x2fee1ae8bfb1655 0x1ad435d86c917be 0xd446d8a970bde)) (q (w 0x328646d8c709923 0x1d8c6508c9117c9 0x213c0e3859d0f5a 0x12a45f1854d0af2) (w 0x2ae05588d711aa 0x1512254c3ad07bd 0xeb41f0484f82da 0x22c17e8b1491ab))) (q (q (w 0xf7c0d883890636 0xbf63b187190de2 0x2f8e34b83710d6d 0x2f6a055c0ab1589) (w 0xee436a4bdb887e 0x3dc5e34c918d2e 0x10ac5be4ca1839a 0x1df40554ca387ee)) (q (w 0xdec3148b468157 0x2df435d86991822 0x23842f48c311902 0x236c323863d11ba) (w 0xfec2f48b7c968f 0x18f45a388dd11c2 0xd45a3c8db0c8e 0x154c60084f71056)))))) (q (q (q (q (q (w 0x235c47180ab11ce 0x1b0437787f4994b 0x1a641fd8c110c42 0x2fe45be86bb0cfa) (w 0x20ac64585e91862 0x18f45a388dd11c2 0x239c46b88db0c8e 0x239c2a98ca511a6)) (q (w 0xd4055852f11ae 0x2df619a86a0968f 0x18b4652c3c30dad 0x167452d8bfa994f) (w 0x11e440288cd03ce 0x1aec34b845d1822 0x31f42f48c310a9a 0x2f7c01a88d70c4a))) (q (q (w 0xdd435d4b47968e 0x197412c86ba97bf 0x2f925fdc6250bea 0xa3c1754b47968e) (w 0xfdc1fd80ca9823 0x191c31e8ac28197 0x31f62e786149587 0x1de2654cac30069)) (q (w 0x2b1446d8b470196 0x23840408bea8197 0x145c41581e30c7a 0x154c2768c0111a6) (w 0x32c01a88e30156 0x106402387668ef3 0x28c23680a1006e 0x14c4242848b0ef2)))) (q (q (q (w 0x224c46788d917aa 0x78c46d8a450896 0x300446985171056 0x1eb437e803511c6) (w 0x16643d18a650eee 0x32c27680ab0aa6 0x10662428c16808f 0x1de646d8a110c29)) (q (w 0x19a434180c50875 0x1de2341c4190cc6 0x106429986830b56 0x11a405180370072) (w 0x1bf45328af9008e 0x20143d687a303c6 0x197423982c50b32 0x236432188df0c4e))) (q (q (w 0x18f447085e91126 0x20ac28488db148a 0x13b460088d30a2e 0xd447180ab0aa6) (w 0xeb45cb40378196 0x23846388a7c8073 0x32c01a88db0c7a 0x2382023c03711ce)) (q (w 0xf8c31e82c50cba 0x2fe42cf87ad0ec6 0x145c315882b1726 0x32c27688db148a) (w 0x58c3b340a3806a 0x14dc05f8105080a 0x1e3c62a84d709aa 0x15442a786690fa2))))) (q (q (q (q (w 0x30ec2438c010b56 0x232446580a311a6 0xf4452183cd119a 0x233c46c804710e6) (w 0x13b447180ab1126 0x32a401b88e70196 0x1e3c6494105958a 0x121c2d586690fa2)) (q (w 0x233405188d31876 0x11c43983d11486 0x2ac082843911be 0x239c06584ed11c6) (w 0x2f9446b8ca9006e 0x13741c640378efa 0x27c42d784231876 0x28e60c8720808f))) (q (q (w 0x30d2055c4a30cf5 0xeb40ca40cb952e 0x58e52d859e820b 0x15021c6c0f5035d) (w 0x30d220cc46308b2 0x106452246838aea 0x117420046fd893a 0x1df62a686c68ef3)) (q (w 0x2b14561804717c9 0x19da023c037006a 0x1a0a402c68d060e 0xd3a341ca450dfa) (w 0x237446f834f8b5e 0x11c32386431586 0x2da01ac035006e 0x18cc369403780de)))) (q (q (q (w 0x10043188c34808f 0x19cc57186748dfb 0x232e2d781969127 0x9e246bc6270801) (w 0x1c6c39b48d98526 0xcb41e2473785b6 0x19a418e868691b7 0x1a5420048dd8cc6)) (q (w 0x238621586b491bf 0x5ae54b816b0801 0x2d32473cc1d0a8d 0x2cfa521c4010c56) (w 0x19541f14a5b952e 0xfdc2c54a7d8d5e 0xb4c16b86ea9587 0x2b8e3308342958b))) (q (q (w 0x28b25a3c1030365 0xa411f4a2d8636 0x1db43eb86849727 0x124c34586728d0b) (w 0x2f9625084e48faf 0x10021a7c5e9069d 0x2fae31284291722 0x149a4f2c9e50f59)) (q (w 0xc9c1884bf9885e 0x2dee22b8b7a982f 0x1b5433c83990a89 0x167a33cc68f092e) (w 0x27dc3544c9389ea 0x32a652c859e93ef 0x2d2e1d682f91695 0x12aa655c4a3109d)))))))) (q (q (q (q (q (q (q (w 0x94c2ec4cad897a 0x32c63c787d0995f 0x1aea598c3fb1661 0x135a659c5f106f6) (w 0x5940de4cb5890e 0x32e624384d4996f 0x32e265dc67f1785 0x121c5f74cbd8806)) (q (w 0x29a41c54cbf81ee 0x143c2b587049983 0x29cc5214cc38a3e 0xd601a88d0998b) (w 0x1ad2663c6970d71 0x32fa664c6d118e2 0x3d45df4ccb8102 0x333e0bf8544999b))) (q (q (w 0x1adc668c4c70d41 0x335622d807299a7 0x283a66bc1570a65 0x3541024a0f8b5e) (w 0x18f447f4cd9805a 0x337631d88fa99b7 0x337e47e864311dd 0xe2670c64b11dd)) (q (w 0x27942cf40398aa6 0x338e0b2889893cb 0x2322672c51109d1 0x304a673c8ef0c96) (w 0x15845cb4c138ac2 0xdb44814ce9876a 0x1404089882c99d7 0x33b62ca89031532)))) (q (q (q (w 0x23fa677c5af0c3d 0xebc3634cf18c7e 0x33d632388fa99e7 0x59c6714cf791de) (w 0x33e60f088ea99c7 0x33ee42881db11d5 0x1ba267ec64311f9 0xf7a67fc15902ba)) (q (w 0x1b12680c3690762 0xc861d883df0642 0x340e16382c90dc9 0x34161d68b2711a9) (w 0x56e0ad815f0dcd 0x341e2c0857d0801 0x84a1cdc5550735 0x23ea684c2c70592))) (q (q (w 0x2262685c8fd0c82 0x343647c800f001a 0x3432687c2bb0bb1 0x7944754d0d8012) (w 0x23a40e788d49a23 0x344e1e983cb10ea 0x345626384bd0ce5 0x345e2d7841f0802)) (q (w 0x1ec468cc3d310e9 0x232427685470296 0x5843d84d1b8c96 0x13b468d88f31a32) (w 0x11cc40388f918e2 0x18f447f846f11ea 0x117c22a827311d2 0x240268dc64b1192))))) (q (q (q (q (w 0x17a447889f11802 0x191c47d84ed0a12 0x346c200863d11fe 0x1d5268ec8f90852) (w 0x23a44808d1f875a 0x240c1e58bb511d6 0x16643d28a9d1a3a 0x191c47d84ed0aa6)) (q (w 0x241425e864b1192 0x131c31e88ff167e 0x31c42148d1b0802 0xdb4475459991f2) (w 0x73c6654d1d8d5a 0x2ed447588751202 0x232432388fb07a6 0x23c441688070c96))) (q (q (w 0x332e5b98baf08f6 0x23c4600c5531801 0x23e45d789f311ea 0x9f417e4d2189da) (w 0x6c41c58249010e 0x1c6437888d507be 0x27ec1d687ad0ec6 0x23ac43a88e903a6)) (q (w 0x15140a583d30796 0x232447b889711da 0x12f427688f50c96 0x191c47d8d171202) (w 0x18f447f8b3f120a 0x10a468d8401098e 0x347217ec8f918e2 0x21d4085871313d2)))) (q (q (q (w 0x201c0a5867f07a6 0x151448188f1105a 0x14645b98baf08f6 0x2cfc480890505fa) (w 0x23ec63884ed1a2e 0x232431e88ff0c8e 0x100425e84c70c96 0x42e47c84291a36)) (q (w 0x18f447f84ed1995 0x10a420084bd098e 0x166447a42fd91f2 0x346c08588f305fa) (w 0xbf62d78d148217 0x16662438ba713c5 0x42e66f810b11dd 0x27ea5d3c45f0c35))) (q (q (w 0xc9c36a4ccb8f46 0x346e0f388ea9a2f 0x240c41688bf11d5 0x2a6e54d89fa917f) (w 0x2ebc47887e31059 0x100c27688f916e6 0x180c36147e38216 0x2d962628b649a3b)) (q (w 0x1502691c32d027d 0x2412692c54701b2 0xf0436a4d278dae 0x34ae28c8b889a53) (w 0xf8446a83a51a4d 0x79c2cf87ad0ec6 0x9cc40388eb11d2 0x31c422a8473058a)))))) (q (q (q (q (q (w 0x232427686270cba 0x17a469588f50c96 0x18f447f864711f6 0x23e4477864311fa) (w 0x23d46508d189a4f 0x318c522882d11e2 0x13b447c8d2b1a4e 0x18f447f810b0806)) (q (w 0x3286477864b1192 0x167c3d687631a25 0xb94475880703ce 0xf2c6674d13858a) (w 0xbc012813f03e6 0x104c4798005000e 0xdb441689f31a42 0x240433f86ad06ba))) (q (q (w 0x23f408584ed05fa 0x240c32388fb0c86 0x12f426484c51942 0x232447c84290802) (w 0x27ec4fa88ef0c96 0x131c59f890509da 0x23fc47c8401098a 0x23bc32188fd0c7a)) (q (w 0x69c2ca842908fe 0x8cc2eb4ccf91d6 0xf4c66788749a33 0x333e477864b1192) (w 0x290a690c3ad1975 0x23e4689890513de 0x290c63e865c9487 0x42c47c8c7108aa)))) (q (q (q (w 0x328466783fb0c4e 0x18f447f864b1192 0x190c47e864711f6 0x290e276842911de) (w 0x186c2e782b90cb9 0x1dec2364c7d8c2a 0x201c3c68081199f 0x21d422a847b0fc6)) (q (w 0x2324085840307a6 0x23fc52188f50c96 0x31f421a88ef0c7a 0x18f447f864b1192) (w 0x190c47e864711f6 0x3482085c10b11de 0x23ac47481cb06da 0x24041e983cb10ea))) (q (q (w 0x2ebc48282fd105a 0x42c31386250802 0x32844818a4311ea 0x23f447d88ff1192) (w 0x190c323863d0c96 0x13b447c842911de 0x1e3647c8d0c8217 0x1f8e4f785af18f5)) (q (w 0x30ec521c42f0801 0x2aa63dc5af05fa 0x19d263ec8991456 0x6c2650c3070d1a) (w 0x2a5c2a24d0d82a2 0x31a663486b49a27 0xd12693c2f90cc9 0x19f41ae86631616))))) (q (q (q (q (w 0x13a2696c6b50d76 0x17ea697c4e119b2 0x11fa698c21b05be 0x13142a24d3388aa) (w 0x2c9c1f04d358802 0x2a0654083e29a6f 0x1de269cc0d30411 0x34ee2a58547097e)) (q (w 0x19cc69ec32b0621 0x127433d4d3f8cf6 0x19cc195867a9a83 0xc4433d4d43893a) (w 0x34d26a1c49d1a86 0xd8c5404d359752 0x176c12b823e9503 0x76c1f04d458baa))) (q (q (w 0x5dc5904d478756 0x35262058d449643 0x1852558cab10711 0x176246cc61f11b2) (w 0x2e8c69a4d4b885e 0x102c2004d4d89ca 0x1b4c231858a9a9f 0x2bdc3334d518daa)) (q (w 0x355617c86669aa7 0x2c526abc2f90681 0x13a26acc3eb0b6e 0x2df26adc42f084a) (w 0xac5af46cd8d9a 0x176a5afc4eb09ca 0x34d2014c0290056 0x2df627584e50816)))) (q (q (q (w 0x235269ac40b09d1 0x13ec5014d5d8596 0x357e115898e9407 0x24a26b0c5e90bad) (w 0x10a446b4d6386c6 0x185c31687ea91af 0x1e6c19285c1073a 0x359635c8ba10d6a)) (q (w 0x170c29c8a451125 0xe4430b861f0daa 0x1a243398675073a 0x89452186b69acf) (w 0x359c521c3110f36 0x19d433980db1aca 0xe5c1884d658d12 0x1b4c22b83270c3a))) (q (q (w 0x1b4a1cbc62b0da2 0x17043f5862d077a 0x2e8435a879b064a 0x34546b2461d8d72) (w 0x19cc06d83970c3a 0x28421cbc6890cea 0xe7430b861f0b86 0x19d433980db1486)) (q (w 0x116430f461d9a2a 0x18f448544598c2e 0x187422f8c269487 0x20c04687fe8c3b) (w 0x21f403f880e8107 0x357c47a40838106 0x357e08184d6984f 0x24ac43c81d11015))))))) (q (q (q (q (q (w 0x10fc2b585469acb 0x21f40a788589acf 0x53c4334d699216 0x254a6b5c91b1116) (w 0x23ba6b6c9930c7a 0x18a430b4d6f99b6 0x142098d449ae3 0x125c1e58d73888e)) (q (w 0x35c42fc84010fae 0x1e6c137861f08b2 0x2e8435c83250fd6 0x36c30e86b50b82) (w 0x2efa3ebc6750ce6 0xf2c4eb4d758206 0x19d433980db0f36 0x9bc6b887d70bde))) (q (q (w 0x1ae419287eb0f36 0x187435a85c11742 0x187633a867301b6 0x269c00680090ee5) (w 0x34004889c8ee7 0x12aa3ebc00f122a 0x1d5a44ec53b097e 0x3c4428009001a)) (q (w 0x3c44f4d77910a 0x35e64968009001a 0x35ee33a88030e95 0x18d632e845f0c69) (w 0xdfa2d0c5a10d59 0xd2e12a83250696 0x176a6bec0f30825 0x16bc2eb4d7f8b5e)))) (q (q (q (w 0x360e25f84a69b03 0x185a5abcb570d3d 0x361e1368d858c5a 0x21b234ecb570d39) (w 0x214a5abc5530aaa 0x19726c4c9110aaa 0x12845b04d8b8c4a 0x21742b089889b1b)) (q (w 0x2d644af4b5796ae 0x16a45c6859096b3 0x364634486d29b1f 0x16425cdc67d1735) (w 0x2bba6c9c3f507ee 0x364c5c74aef96ae 0x153427685a896af 0x30540914d958d5a))) (q (q (w 0x11dc2004d9789ca 0x195c23e4d9988e2 0x35da6cdc45f0856 0x2a5c2c54d9d8526) (w 0x132c614845d14e6 0x36861368d709b3f 0x11fa6d1c1710a8d 0x96432e4da587f6)) (q (w 0xcc419286749b4f 0x36ae21085d49b53 0xba46bb45f78bee 0xfdc5c44dad85ce) (w 0x189459e8b3e9b5f 0x1b4c6cf86d6967b 0x36c62f4865c9b3f 0xb7c6d9c64b10e5))))) (q (q (q (q (w 0x36d63198b2b10fa 0x344a6dbc64b10f9 0x26c223800702fe 0x2bc42e882c300ba) (w 0xf0c1de82911ae2 0x11bc6cf82950cba 0x2e2434a8d310982 0x21cc6da8a730da2)) (q (w 0x2b3444286331b6e 0x11746448acc9b73 0x36d46dc847f1a66 0x36ee27a89f69b73) (w 0x2b3429a843515e1 0x55c2ce87a314ca 0x5fa6dec1df0aaa 0x15046898dbf80c2))) (q (q (w 0x140443f8827112a 0x19742ee89f709ea 0x130433e888f110a 0x22040b585710da2) (w 0x220c20081df1b7a 0x21e46dc847b08e6 0xf0c14a88771096 0x22146da8d9f077a)) (q (w 0xee43694db58c66 0x19044434db98d2e 0x22244428c711862 0x1a5c6488db90c4a) (w 0x1aec3648da69923 0x221463885f51742 0x36f632088889b73 0x209c0f2816307bd)))) (q (q (w 0xd741bd83a510f2 0x13b42fa86b70daa 0xf84162865c9b83 0xefc42581df02c6) (w 0x27526e1c6d7074a 0x13b46e18631110a 0x17d46dc8dc10d2a 0x34ac44149d590f2)) (q (w 0x2b2a4eac88513aa 0x1a2412a85ad0bae 0x36e65fd8ba10d76 0x32446bb85f513aa) (w 0x32462fa8db893ab 0x6dcc6970d69 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(20,127008760782983),(26,1425454),(27,53199119357155448965939336),(28,309514329630174497402702397472),(35,1139544862318100653),(52,8966104026352293486731),(60,29319845722916825407619104),(62,70124486732194071539032209),(65,86871082655759),(81,75264192600716640590938286),(85,1094498968963268755),(89,1040450275608510665),(100,916177787583101432530488442964),(101,76473745663678469782593736),(121,127008761258150),(130,5050916748228279694518374927654944),(133,14564114486),(148,1589806406616678432),(173,122407096840658888262115334),(177,176478126538784),(181,76473745632148873740386504),(192,981886983952629915),(193,3383607),(202,5050916748228279694518374927663136),(203,1121523315976626377),(212,29319845722928921511723030),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(265,14905419600110310195234),(266,92918531571846),(267,95117554827398),(268,99515601338502),(275,194620672491619),(279,10847144912193109426215),(280,10847144907794660253702),(287,819750800968704134),(295,623996742166823858300951838766),(296,127243279689435022388150280),(309,10994736874783114616842),(313,1062978718233223343),(316,837765199746654346),(358,11806425149669892284448),(359,1080959577744744497),(382,1094503917571219669),(383,11289668611578937106450),(384,11289920813158069854226),(385,11289920815357093109778),(392,837769598330101906),(393,1089973376620331187),(394,1089973376486105234),(395,1089973376620322962),(400,114859759342597481028821024),(420,1099011914909294775),(421,136351858450599),(422,837771247530205330),(423,75264598474127207284015278),(424,9187564043226314358984),(429,4612208486017445355549),(454,10551785325735635533849),(458,4612172460519632371744),(459,9335174031210683580598),(461,29319808829428677921341469),(464,10551893412126692425745),(492,8966180598543021744346),(502,1040450275608019079),(504,118761685926089),(505,14794739153262386675778),(524,130306826453197),(527,1085496717980950733),(539,1558361475721682970),(541,2028466290842674116885172300431366),(542,12175328513094859710474),(548,73148646153823890047664332),(556,129207784546474),(580,3579082699059637731350),(582,12470404365078758055954),(583,12470512453668838203410),(596,11806479192865622130720),(598,14430126281),(625,626471110829865676385589756092),(627,8966203116541158547657),(632,122408203798455938494070850),(655,1121521666642092236),(661,9150598488137598763160),(691,931039717331005828323848421448),(710,1135030266232520860),(711,1094495120471548054),(715,626471110239484295984830455961),(716,284753715345052498618726211606),(720,36574286124867380446691360),(726,16242262243),(728,15705358563),(729,16242229475),(730,136355885326525),(752,20106703344301110340738612848971055138),(753,11326598117525976858630),(754,13282196226605860044872),(755,13282160193960348811304),(763,1085494518957547689),(764,75264635363109006095352008),(765,74962293209726508034556072),(766,1117024664621220008),(782,9187577560622870315190),(785,13429734148749316948012),(794,9298244509318241452204),(795,1135039063399170220),(806,14905473672996545216558),(828,76473524226179594905624763),(833,76473745663674071132086487),(834,2434178864865468816033824912195636),(835,13724936103172250435636),(846,9150688575525389566132),(847,1117027414004367540),(848,1135041812513849524),(849,1135043461982617780),(870,1103514964445528253),(878,14351864145614343323654),(879,1860017436120989718),(880,14499438098204019736582),(881,14647012050793696149510),(882,14315123789751604543522),(883,14942159955973048975366),(884,15089733908562725388294),(885,15089887040847405711394),(886,3449143),(887,235851754471456),(888,3547451),(889,61357597517900201402712124),(893,3481873),(894,626472924476876542457211945160),(898,8929215044004330766538),(899,3514649),(900,3547417),(901,3416349),(902,3514653),(903,3383583),(907,3514655),(908,3547423),(909,14499591230488700059682),(910,14647165183078376472610),(911,14794739135668052885538),(912,8560329705972183711912),(913,3187043),(914,990912324880752787),(915,3186983),(916,3252519),(918,14647165200672710262850),(921,3350827),(922,3383599),(923,2271877479334687806636249575604240),(925,3186995),(927,36574286084332234618626073),(928,13651153631026661179442),(930,157786428899360),(932,3547447),(933,1135043461982617785),(934,3416379),(938,14020088512500852293692),(939,711649014735487006),(945,3547457),(946,3285347),(947,2028448957264014187361744988487686),(948,8929282601297611768013),(949,3318105),(950,14942313105852063088706),(951,1035908187906162790),(952,15052993570294320398402),(953,8929034874177625145458),(955,3383631),(956,125359158362312),(957,3481935),(958,1711489362825150524),(959,3187027),(961,1080944184179867760),(963,972895730301067417),(965,3449175),(966,819754099772031030),(967,3514711),(969,702641815480746012),(970,2842945),(971,2842911),(973,837771247731761298),(976,1116972981198831736),(980,1139544862318362829),(981,1053922586415644778),(983,8929287106547042967691),(984,3579064710499651502097),(991,777500098112323837167787278395),(994,623993417178057513059625566343),(995,133604085973038),(996,69822329082286605218234503),(997,1860050425496748082),(998,3416435),(999,3449203),(1003,8412553066109837049914),(1005,118761684885527),(1007,1117027414004408500),(1008,1292566082363998234),(1009,76171292834334579537576138),(1012,11585118278274758623261),(1013,8412526043962317013138),(1015,8043744303020015976651),(1016,11806208973589243494429),(1020,133605831188693),(1025,133605831123122),(1026,1121529911972421813),(1044,684627416971264024),(1062,1292583126337929242),(1063,990912328638898323),(1080,8296213655892576140887563882840074),(1097,9003105606939157643476),(1098,118211795427475),(1100,819735405792378934),(1102,1089992620019769490),(1103,80273610948672),(1105,80273610948686),(1107,963869287847886934),(1109,981864992377716826),(1111,1008886590141939808),(1113,1012672734756945604285477224482),(1115,4612172457219889520669),(1117,9187573055923462799573),(1119,792356585258758941641344991264),(1121,1878069771875745852),(1123,1135006073687965820),(1125,9187573052624927908041),(1130,11806479192865622065184),(1131,8892398125847609549012),(1132,8670987639222433071242),(1133,851282596570955932),(1134,921139219441970303187357958226),(1135,9335174032309725266120),(1136,136905573990601),(1138,8892357587952868188320),(1139,8412701696994047139994),(1239,16107421726),(1255,1094495120471548102),(1256,16644964472),(1257,1884273),(1258,76473745654644328734375966),(1259,16108011694),(1260,2629919),(1261,1445673074652561430),(1262,11437373169657520209951),(1263,1292568831210160160),(1264,9150666047626010296409),(1265,10551947470165694996502),(1266,3579064702804748009504),(1267,1292568830941724704),(1268,3449209),(1269,1697892797673570336),(1270,1445722008624889912),(1271,1094504467595583690),(1272,1094503917638443206),(1273,1026940026482163865),(1274,3088737),(1275,4464634540575601393696),(1276,4464634536726706454560),(1277,1585320401054474271),(1278,126454441320478),(1279,3579082699059637731342),(1280,36573843362457421347078166),(1281,13872496542762008059929),(1282,3383611),(1283,2028448957264014187371642338213922),(1284,1044962121573015718),(1285,126458199416918),(1286,8966176090544206127190),(1287,614091710584585833374241325254),(1288,125358889926859),(1289,136355549855864),(1290,8855419025868775497821),(1291,86441553801713007995387935),(1292,708131022280062442320593084447),(1293,8855139778499468304443),(1294,8670739917045080899614),(1295,131956831895610),(1296,1040450275608043655),(1297,16108011627),(1298,10551947470165694996494),(1299,86441775180659589822799886),(1300,1008885485730537503),(1301,1094477525801844870),(1302,282280554205729115229634494482),(1303,11437526296992653131814),(1304,11806479192865622130736),(1305,1080987620124303517),(1306,14430052502),(1307,10551974489564368805902),(1308,262466865186225991416331452422),(1309,139104596893867),(1310,2629947),(1311,309514328670813196232205615135),(1312,995363693812990016),(1313,12483174458),(1314,1121521666105204940),(1315,8412728728488691105946),(1316,2028478672963555933725056765018140),(1317,1044962122311065775),(1318,1121523864993988761),(1319,1139547611231568050),(1320,19647258394216945615552526),(1321,1121530463808848073),(1322,5940563246797531381790),(1323,3121523),(1324,3514721),(1325,76473561187229983676522696),(1326,176478126571552),(1327,7708108006276379231926934898696224),(1328,309521584070549411513952895005),(1329,707150362641645626),(1330,3383643),(1331,190771777732640),(1332,2842939),(1333,2580767),(1334,3121499),(1335,193528609906720),(1336,1134987379708313724),(1337,1139536065151606984),(1338,1589806406616612896),(1339,139103590367388),(1340,36574286156372784414244886),(1341,986407080080089238),(1342,931027628072796158036596424736),(1343,2629943),(1344,19647073926779507122053142),(1345,1414228693312036890),(1346,2810167),(1347,1292563883072208918),(1348,16980418780),(1349,2810143),(1350,3383639),(1351,3088727),(1352,2547999),(1353,7896026205551691227270),(1354,1117010367546572857),(1355,1139536064883155144),(1356,9150593984536427307062),(1357,1544788004408139807),(1358,3416445),(1359,1121530462063755417),(1360,1117015865104793657),(1361,14315123807345938333762),(1362,16980418748),(1363,925760),(1364,1966144),(1365,1139547611231617208),(1366,986407080079573139),(1367,1035946675981140168),(1368,18136064262251954405949466),(1369,1139547611231699122),(1370,1094504467595583658),(1371,1139543212178546909),(1372,3416411),(1373,12765664863547799822362),(1374,1139547611231748312),(1375,9187528005075795230806),(1376,1085494517078286505),(1377,8265136760399987286172),(1378,123616834470152191827386402),(1379,1139544311555596466),(1380,131957100101662),(1381,15436333086),(1382,15704768542),(1383,1134992872366907451),(1384,12765709898993713274909),(1385,524335),(1386,1425472),(1387,19647110820264355939139598),(1388,136904835317790),(1389,1089990971088363721),(1390,1884224),(1391,15436791894),(1392,16309330130),(1393,93696068076206599713513494),(1394,8486340030308973068315),(1395,16108044462),(1396,623996742166823858302160109778),(1397,1666447868389384242),(1398,128657894260832),(1399,1135030266030686301),(1400,129206173802669),(1401,138554573168812),(1402,11806208971939372072977),(1403,3039547),(1404,3383667),(1405,3039553),(1406,1445719259778662450),(1407,1121523315238314134),(1408,136351858475181),(1409,833263249520951440),(1410,1715907196183052320),(1411,37783211921949166198521888),(1412,8412701704141611303112),(1413,3039543),(1414,3121463),(1415,1855518784631537696),(1416,1445688469694595098),(1417,1441249191900184608),(1418,2028404384168011861222355525255174),(1419,1693481561117065272),(1420,13872496542762679066649),(1421,9298275992726473170974),(1422,8080390061846948790336),(1423,1117021357562339383),(1424,8265127720761850642528),(1425,1441255788969918496),(1426,1116976274834137143),(1427,1445688469694529562),(1428,19647258443769736394440730),(1429,132506990485680),(1430,6863008486290155315225),(1431,3121467),(1432,9335169527061703000269),(1433,129207784136843),(1434,8892393616199057277072),(1435,11806461178466844147744),(1436,42885047607325),(1437,1139543212648317098),(1438,1139543212648267957),(1439,1139544862318485724),(1440,711635265403674654),(1441,13651108582383788974135),(1442,9335079442422691348680),(1443,10551929453568162258958),(1444,1445686270402904086),(1445,309519768837001462063827255318),(1446,9335169527061367455956),(1447,139102986403957),(1448,139104060407989),(1449,11585073225236054728730),(1450,66195662330929307807113371),(1451,9298172442926029996188),(1452,1135040155125456974),(1453,1693481561116835896),(1454,1116927895785627673),(1455,1035946125889290383),(1456,1035946125889290374),(1457,1094495120404332698),(1458,8412728729038447386824),(1459,702630265642000443),(1460,71032730754029767500349595),(1461,1026942225639637192),(1462,8412710711340798935190),(1463,8560262096448073392192),(1464,1103507267595632840),(1465,1026944424662982860),(1466,851282596235452572),(1467,8412688193342796292246),(1468,1026940026280837319),(1469,1026942225236975816),(1470,69823878784448976383066262),(1471,1026944424931451080),(1472,13872496542762007986201),(1473,113643639274792352479641625),(1474,1013430876934234263),(1475,8302007728900605739158),(1476,132506453811412),(1477,9298280542513307254996),(1478,123709555318944),(1479,123709823721632),(1480,139104060383445),(1481,819750800968704143),(1482,119311374540934),(1483,29319845722916825407553568),(1484,8412683683694915035271),(1485,133602609111123),(1486,1094498968963555482),(1487,1139544861244612796),(1488,136905573990569),(1489,118211594494102),(1490,9335169527061367455961),(1491,129206375235754),(1492,120410617782426),(1493,10551929440923711389721),(1494,1094498968359362743),(1495,1026944424662892697),(1496,309504657042854804172140847118),(1497,15503794342),(1498,1099011915513651410),(1499,1292566082363932698),(1500,1121520016703504534),(1501,1139544860908822701),(1502,1053963273782313164),(1503,16926990841650492131688462),(1504,11806479192865420607517),(1505,36574286084320138514333728),(1506,134156726722611),(1507,3579064714900315308054),(1508,3579064684661128249366),(1509,3579064684661128249358),(1510,1062978719844114637),(1511,10551803340134145040406),(1512,36574175471427282584993817),(1513,68916704768357243251392650),(1514,12765709902292852490266),(1515,29319845736440270149648410),(1516,1418702608608264221),(1517,1139539913509396685),(1518,1585386372356341792),(1519,1121523865061089449),(1520,1441240395807162424),(1521,1139547610493149365),(1522,1094493471136465043),(1523,1292563883072307222),(1524,16926990841650492131721238),(1525,9335137998015148269772),(1526,1040450275608289415),(1527,26599578134303431016497166),(1528,1040449725516660871),(1529,1085494518957400233),(1530,1139544311555875029),(1531,1666456664415027250),(1532,9150634522432981614804),(1533,9335174030111171870889),(1534,972895731106177177),(1535,3579082731498653351962),(1536,37783175050993312446734415),(1537,226505905635360),(1538,1121530463809020120),(1539,1040450275608092807),(1540,9187573055923462873301),(1541,8966176068551625236614),(1542,10551929453568162258970),(1543,37782916774041237999468570),(1544,797232803033186448),(1545,37782510927659966457446429),(1546,118761685926023),(1547,851282596369686674),(1548,1121523315976634537),(1549,1950088878576943126),(1550,1026942225773822109),(1551,1121523315976364201),(1552,1121529913046130869),(1553,8043744298621432561863),(1554,11806353092076122865689),(1555,8486511180284925698087),(1556,1139536064882999453),(1557,8560329705974331408583),(1558,1044962122311319752),(1559,1292583676697788442),(1560,1121530463808970968),(1561,1292568831210225696),(1562,1139547611231781084),(1563,8670879545684550647964),(1564,129758144512218),(1565,1044962122311344342),(1566,1058469622188753101),(1567,1711502556964552764),(1568,12765561280205473407007),(1569,1058466873409683661),(1570,76171477315282266889027794),(1571,9298240006267967611082),(1572,9187514500331140169928),(1573,2150183021712667094620374800023562),(1574,9187514494833447813320),(1575,8929206035155875692742),(1576,136905574121529),(1577,1121530461929537689),(1578,3514715),(1579,986403780672577675),(1580,2271899778577775247328590166507564),(1581,1044962120432017577),(1582,1139544861982810325),(1583,1062978719844090060),(1584,1139544312227045589),(1585,1121521666105114777),(1586,9335115476166841434269),(1587,132506990280809),(1588,76171514204269013838307544),(1589,9335151509363786260680),(1590,623997044361412295409798979800),(1591,125358554308808),(1592,15302631641),(1593,1540340479806816278),(1594,284744042757759830836367278102),(1595,1139544860908806301),(1596,76171514204273961842016477),(1597,73450914551760238665187532),(1598,601707171482019217629267410998),(1599,10551893412126692392977),(1600,76171514204273961640591561),(1601,2271889873848535090615370251567138),(1602,1094503917638443209),(1603,69521647338553068435898568),(1604,1139539913106604205),(1605,8929264583050610270409),(1606,1058466873409224843),(1607,9335137998015014060236),(1608,76473745654660271451652126),(1609,1585333595798167584),(1610,14610325769466728251436),(1611,12617969311018800898073),(1612,1085494518957547718),(1613,1085494518957662409),(1614,1058466873409249419),(1615,9335119983616638746824),(1616,1121529913046163637),(1617,9298280542513038819529),(1618,1139540462862180509),(1619,1139539913106366621),(1620,235851754438688),(1621,1094495670428213395),(1622,1089990971155439762),(1623,1044962120431968425),(1624,3039575),(1625,1121523315305160857),(1626,12618090910408166268950),(1627,5903674262249538740366),(1628,12618090910408166268998),(1629,309521584070535900715876286496),(1630,12618469225971206258775),(1631,284753715345052483775252078606),(1632,1562782060006162458),(1633,616567287988934789903635087562),(1634,626472622208501129055070486728),(1635,1139547609419415733),(1636,9335174031760506552548),(1637,1855536378696704031),(1638,16926990841650492131713038),(1639,1914073277308387342),(1640,1135041812513890484),(1641,76171514204269013099806900),(1642,914325292021031050),(1643,12765561280206010277917),(1644,116009685147786),(1645,131953609793590),(1646,126456051933238),(1647,15704965174),(1648,12214255663),(1649,6715331001493094449206),(1650,1013428126947156118),(1651,12215238710),(1652,37782510927659965920575517),(1653,9150404751430072582169),(1654,74960116147105199498666038),(1655,1094503917571096746),(1656,131953609588783),(1657,14020088505352482938909),(1658,126456051654710),(1659,15436529718),(1660,819684821210177553),(1661,819740897712545809),(1662,128655074910262),(1663,123615100291544634567647238),(1664,11806479223652350337056),(1665,117269494144196338226946082),(1666,37781330205425513064038426),(1667,1026944424931295389),(1668,122105197422654854925770786),(1669,128658296979510),(1670,10551947455322220896270),(1671,1044962120431968431),(1672,819708462119526425),(1673,9335079442422691332250),(1674,133605831155925),(1675,1139544860908757171),(1676,1044962122311000233),(1677,819708462119526417),(1678,14020088509751536091179),(1679,114852565094406981989965883),(1680,309521584070535900715809177632),(1681,57128423418805974448898184),(1682,120960977551507),(1683,13651113095330338922551),(1684,1139544860908757149),(1685,1121528813669064921),(1686,5050894460773731803735194545209366),(1687,972895730300936330),(1688,74962293209726508034547885),(1689,123158927048848),(1690,1040450275608436886),(1691,19647258443765338347929626),(1692,98416425255046),(1693,1026941125121343642),(1694,1103484175502434450),(1695,8966135548799832473746),(1696,1094498968963571890),(1697,73450582456316567458594962),(1698,8523413684433464967302),(1699,11806208973588706598929),(1700,69823804979450584575099014),(1701,1040450824424702118),(1702,8412701704141543784598),(1703,8523422700980582056135),(1704,76473561110659443088392348),(1705,1418697662014308402),(1706,13651113095329265180727),(1707,11437499272096421175334),(1708,245127845437653925773738852358),(1709,128107534688406),(1710,96718677547955175890878481),(1711,12617969311018801094687),(1712,1121528813870399654),(1713,981834200615673881),(1714,1008893187613786145),(1715,1058469622188712090),(1716,837756402579128347),(1717,8855274911783164182555),(1718,16107962464),(1719,16107618358),(1720,1085496717980573866),(1721,4685796233235646154122844997861550),(1722,26296202859679909463449614),(1723,810742502202261534),(1724,98967590600768),(1725,9298276039463032791218),(1726,8523413693230698774662),(1727,1094503917571063974),(1728,1094503917638443174),(1729,995415378779332754),(1730,1139539913509019818),(1731,1139539913509036205),(1732,8264979100320718872634),(1733,1139543212648366256),(1734,8966153565944704819334),(1735,76170628652458287555674268),(1736,1139547611231781052),(1737,1135028616763613340),(1738,113647328799250780338757688),(1739,65289927304997658451706002),(1740,125359426797713),(1741,15906709728),(1742,8744567432890773913630),(1743,1139540463399272636),(1744,1085496717980590253),(1745,990912328102027403),(1746,123159598137488),(1747,1085497268139139241),(1748,133605830893749),(1749,127558852821193),(1750,8892141388778314014750),(1751,132506453811401),(1752,1121528814205984944),(1753,95668115464222),(1754,1139543208487010334),(1755,10603585566),(1756,1139547610493419701),(1757,4464634540575601385504),(1758,128653464494110),(1759,7490215850328657715346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563851,get4 s2563851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36f26e0ca730da9 0x29741ef4dc3967e 0x30a442583ab1b8b 0x220c0f28dc30a9a) (w 0xde443c88271b82 0x221c442835d065a 0x37062f986971862 0x1ae26e3c6250da5)) (q (w 0x35dc34b8db91b82 0x27564ea88771922 0x17a444386b11b85 0x32464ea888518e2) (w 0x36e64ea888518e1 0x220c0f38a750b3d 0x367c5c883a51712 0x21e421484ed110a))) (q (q (w 0xb146d6865b0ffe 0x1d8c62883de8cb7 0x21e40f2859f0f5a 0x220c34a86d5074a) (w 0x318c28f8401104e 0x221432d865d0c62 0x32444ea842909da 0x1a5c368465b9b72)) (q (w 0x1b5419686b693ab 0x32446dc865b0d2e 0x314630585348cb7 0x1002648c4390a69) (w 0x2a743c44dad88f2 0x37060b985449b73 0x12ac62780070829 0x16bc1a4861c9b87)))) (q (q (q (w 0x37262ba86d08693 0x22026e5c63f10e5 0x108c4f84dcd8aa6 0x2c46c442f885e) (w 0x373e11a82330622 0x19ec3468c0b1aee 0x175a6e8c5af0ce6 0x18fc4454dd38be2)) (q (w 0x17b46e785d69bab 0x1f8c1498c0b1aee 0x373e2d789ef0c3e 0xa7c14e81a31095) (w 0x22443108637116e 0x175c2f689ae9baf 0x16bc6bb82790466 0xfec6224dd980c6))) (q (q (w 0x2df41ec84470dae 0x9b439084250826 0x34c6ec821b0522 0x36c184830d01ae) (w 0x18442d78885000e 0xf3c13c4dd980c6 0x11542234ddb8436 0x36ca6efc0631bbb)) (q (w 0xc446ed8d7704da 0x100424b86730d26 0x1d5c2078ddf087e 0x21f42d788851bb2) (w 0x192c50e4dd980c6 0x376643e8dd90702 0x376e2098007094d 0x377e20884a10ead))))) (q (q (q (q (w 0x3786200843f1bb5 0x103c62f84a30ead 0x200c6ef8de107ea 0x18440318dd90cf6) (w 0x1d5a6ecc5af110a 0x1fbc6f1c4a3088a 0x379631289ae8fdf 0x102c20787ef188a)) (q (w 0x116430b888507ee 0x104a6f3c5af1bb2 0x1c06b80d316fa 0x86c6b885fc9bd3) (w 0x1d5c20887c5185a 0x19cc349868f1bd2 0x200c30b8445092e 0x376422c8de70802))) (q (q (w 0x1c826f4c5af110a 0x375c43b83cb0616 0x185c6bb8d710bfa 0x116420088030ff2) (w 0x36ca185c5af110a 0x18dc2f685d70466 0x1a4c267830b0436 0x104c2498bf50ce6)) (q (w 0x2204223800500c2 0x11646f384011bd2 0x221421a8dd90c2e 0x373a185c87d0b5e) (w 0x124c5fa86730d26 0x373e2d783fb1006 0x187c43e82751b65 0x31126d9c5af0616)))) (q (q (q (w 0x10446ef8dcf193e 0xc2c4f785af110a 0x376c3158c44993f 0x1f8a6e7c5af0802) (w 0x37941fd89ef0cae 0x36cc64f8c2d1b9e 0xc2c4f785af110a 0x1a4c34787c49b9f)) (q (w 0x375e1fd84970ce6 0x375c200841f135d 0x27bc14988850826 0x373c2d7830b0c3e) (w 0x2d8c02f8c9e9baf 0xc2c30f8dcf1bae 0x1b242a44c9f8b5e 0x19cc33d8c4501ae))) (q (q (w 0x13ec39f4dcf8946 0x33c0a288271baf 0xc3c33d848319b2 0x8d4119887511b2) (w 0xa4c3488d7704aa 0x19f42d7861f13de 0x8e41e488d89bb3 0x209c27d873f10ea)) (q (w 0x120c66c80cf028a 0x19f46ec8c450e96 0x36cc3ab8dcf1126 0x103c21380f310fe) (w 0x327c1fb84230816 0x2214447830b13de 0x30646bb40cf8b5e 0x27bc30f82930617)))))) (q (q (q (q (q (w 0xfd4211840f0fde 0x33c346868b0b5e 0x27bc2f88d9c884f 0x10046f08c2d08b2) (w 0x16bc4428ddf084e 0x109e067868d0d16 0x17c42eb80311ba1 0x16bc4f782931aee)) (q (w 0xc343ab473f819e 0x1d2e2eb87210062 0x100422c84550e7d 0x33c346868b110a) (w 0x36844d7473f8b5e 0xc2c2d7821b0e96 0x19ec39f84230bde 0x33c2d7868d084e))) (q (q (w 0x103c56c8c2c8617 0x19d46ef80db0eae 0x33c2d7830b0ce6 0x9c46b889ae8617) (w 0xc2c1828c1f1aee 0x28a213c5af019e 0x100421185ef0796 0x1a341888c0b08b2)) (q (w 0x142d788850d16 0x109c067830b0016 0x33c2d784270c3a 0x100420587ee8147) (w 0x14442861f08b2 0x28c401867b0616 0x10a460c44278b5e 0x35dc4d786270802)))) (q (q (q (w 0x109c031827113de 0x28c33a88030d1a 0x16bc44280cf0616 0x189c2f584008147) (w 0x17f41fa87e2819f 0x1a34185c691019e 0x35dc18286751006 0x9d413889ef1a8a)) (q (w 0x95c442800500c6 0x28c4f885af0bb6 0x36c11d875684e3 0x3284339867504f2) (w 0x8ec13c44278d1a 0x19d406d83070eae 0x1a4c185473f8ce6 0x18446bb84270e7e))) (q (q (w 0x176c12b88850526 0x9c405189f10b5e 0x8e41e482788617 0x1fbe6db88728e97) (w 0x154c4258a55033d 0x14dc29881570a9a 0x27a45a086aa94ab 0x375c4138a550f32)) (q (w 0x128406c888110fe 0x8ec50e87571bc6 0x1d2c43a87ef0546 0x1a4462288910906) (w 0x19f43498335066e 0x884213873f111e 0x17742d785db110a 0x10d413880a313e2))))) (q (q (q (q (w 0x1d5a185c30b13de 0x1cfe06d84278f92 0x200c35185e91ba9 0x21cc138873f0cea) (w 0x35dc35f826f04da 0x16bc2ed82570616 0x351239fc0a313e2 0x176c2138007061a)) (q (w 0x1d2e2a686d6884f 0x1cfc4488db51ba9 0x9bc43984270cf6 0x9c41858d7704da) (w 0x27c42d785db04ae 0x379430b42718146 0xc42185c5af04e2 0x372c11082390796))) (q (q (w 0xfdc3518675084f 0x27c42ed82570bfa 0x18dc110888b0146 0x9c430b830b08b2) (w 0x109c401473f8b5e 0x18dc39f85ef0802 0x176c4f888851116 0x9c422c86170146)) (q (w 0x68a213c30b0b5e 0x8ec3ab805700c2 0x220445b884b1ae6 0x19cc43b8493092e) (w 0xc1418383270652 0x35dc3fc88030d26 0x109c2f58d71019e 0x95c442830b1122)))) (q (q (q (w 0x116405189f10bb6 0x185c310861f086a 0x200a185c5af04e2 0x35c40678d770612) (w 0x27c42ed8257110a 0x16bc13886170146 0x1a2c50744278616 0x17bc200473f87ee)) (q (w 0x35dc316873f188a 0x221406d83090ce6 0x28c4f885db04ae 0x16bc13884590c2e) (w 0x1a8a185c4270616 0x18da39fcd770c5a 0x17bc39f82210d22 0xc2c33a88030802))) (q (q (w 0x9c430b8459084e 0x28c4f885db04ae 0x13a2051c8850b5e 0xf0c36d427186b2) (w 0x13ec417430b9852 0x10ac2fe4359923e 0x13d427d883a884f 0x211c27b89968e7f)) (q (w 0x140441b473f8e7e 0x140441347c992ce 0x19bc06d83148fdf 0xfec24043158656) (w 0x1f244ba487387ee 0x13dc4a7473f8e7e 0x295c36147c9906a 0x15ac2208542916f))))))) (q (q (q (q (q (q (w 0x13842128aae943b 0x1ce2328072884b 0x34f2232c47b0105 0x139433980d306aa) (w 0x29564018d150926 0x235a56cc0a31119 0x1aec31a86b7098e 0x32d4658866891af)) (q (w 0x7041c64c0b890e 0x1dd63998774871b 0x28a43ff81e71105 0x327e31586d69453) (w 0x2e9a650c56f148d 0x16a45d78ba788aa 0x35ce07381489a7b 0x10026cec08d11dd))) (q (q (w 0x132c2d4469b8d36 0x2dc26d9c5190d72 0x31c46cf86d508be 0x6ec0cd4b718852) (w 0x39c6b98141065a 0x2d962868b649b97 0x373e084810f1131 0x37461fa83fb0a51)) (q (w 0x2272366c4cb0d99 0x15c66a489d81b2 0x28a65148d6499ab 0x3172088c1111b9d) (w 0x3c3f54c5d8d1e 0x1ebe2df87ae8fd7 0x2b6a2cbc50b0b2d 0xfe46404adb8852)))) (q (q (q (w 0x35661018d589903 0x3112067c5c3019d 0x16f43424c4595c2 0x33a60ef8ce88d0b) (w 0x372a185c2230615 0x15c433c41e983d2 0x17862dc85e08cf3 0x165a661c5191985)) (q (w 0x88c69845978b0a 0x1b8c37c808e9a63 0x1f5e48a87d68df3 0x1a8e40186a30ce9) (w 0x3596002800702fd 0x15126e5c3b5160d 0x16bc6154dcf8a9a 0x170c62f4c2b93e2))) (q (q (w 0x37662df83fd1bab 0x376e2e085c30cb9 0x17f20ecc1d910a9 0x1d526efc5d701e6) (w 0x18c13c4de194da 0x9e26f1c6170c2a 0x2ad44f78063051e 0x379e19a86b69bcb)) (q (w 0x18da6f4c3af0ea9 0x1e826f5c61708b2 0x26ac004800d001e 0x35f66be85da8f43) (w 0x37b64bc8cb512cd 0x37be4b9867f12ed 0x48a6f8c4c109c9 0x29b43624df381a2))))) (q (q (q (q (w 0x12642a44a6d95a2 0x37de307865c9beb 0x37e6319869d008d 0x82a6fdc58116e5) (w 0x16fc004800d001e 0x37fe00782049bfb 0x270a700c4c10d41 0x261a701c9c70cfe)) (q (w 0xce2702c86b0ab2 0x240a703c4c30982 0x12743394e098cfe 0x383624e8c149c17) (w 0x21e2707c1730a8d 0x111462b4e11876a 0x384e34e86d298af 0x1aea70ac4110bb1))) (q (q (w 0x209a70bc42b0852 0x1f343324e19822e 0x373e2418dce9c37 0x1b1252bca570ea9) (w 0x22225cdc5331736 0x387e4468e1d8146 0x2802668ccd10d75 0x28061b384fb01f2)) (q (w 0x1992710c2f90685 0xdd46fe48b7916e 0x18c5b1437586e2 0xed4418405f80be) (w 0x34007882896c7 0x388e41e8009107a 0xe3a5ddcbbb0da9 0x15040a584831aa6)))) (q (q (q (w 0x243d54d538a8e 0x38964d0800f001a 0x389e0078009040d 0x3c00680091145) (w 0x19144d84e2992ae 0x53c42e4e2b8c92 0x38be0d88a251c5b 0x2192718c5e90e41)) (q (w 0xe1c1c48269029e 0x38ce71787110e9a 0x38b271ac6890d6d 0x3d441b4e2d82c2) (w 0x244574e378206 0x212a71cc00d001e 0x23c271dc15702c2 0x38f671b882d01ee))) (q (q (w 0x38e271fc00d0021 0x243b74e39931a 0x1dbe4ce800d001e 0x35323b9c00f0ee5) (w 0x10a44e74e41893a 0x40c1a24e438842 0x391e0a7838c9c8b 0x2b1a724cd3909c9)) (q (w 0x9bc6c24e4b860e 0xd8c0e583de9b0b 0xe24027826a9c9b 0x192c4a94e4f870e) (w 0x394e20d85e69ca3 0x3956165807f15ad 0x8ba6aac4871aa9 0xf74122871d06be)))))) (q (q (q (q (q (w 0x1ca43e186230ca6 0x1144135872f0e66 0x1b14157804f0506 0x1bc43f68389070e) (w 0x1f4c57c85bb0ec6 0x7f41d68665116e 0x10b40548040845f 0x17142e086b48e53)) (q (w 0x192c322895a8e67 0xbb612c82ec8f87 0x29b272bc00b0621 0x38a2536c3b50ab2) (w 0x14d272cc37906f6 0x38f463a4e5b9982 0x18e44b84e5d91e2 0x329c3198e5f92de))) (q (q (w 0x58403f81b09cc3 0x188e3e086229cc7 0x1db23e0c7631849 0xdb46124e658ab6) (w 0x22ce1d888b2984b 0x399e2ae855b0ee1 0x167a734c4450c3d 0x15747324e6b89fe)) (q (w 0x39b612182309ccb 0x7c727820f0461 0x60c71082f91aae 0x7c1184e6f940a) (w 0x27b633e89ec9ce3 0x198a739c06d0335 0x3bc0d74e758906 0x25cc6f78d269cef)))) (q (q (q (w 0x39ee2d7896c9cf3 0x7c37287270461 0x39fe1368ab49cfb 0x253a740c2210d45) (w 0x94c3904e838c96 0x3a1e320896e9d0b 0x1d4a744c643129d 0x57436e4e8b8dde)) (q (w 0x3a3e2f486b69d1b 0x1ae44fdc4ed13f5 0x1d4c52c8a3f152a 0x3a4649383ad070e) (w 0x2a546f78d950ea9 0x36564b986bf12ea 0x3654749c5230d71 0x27a4748896703ea))) (q (q (w 0x393441b87ed0e9e 0xbe41c38a050eb2 0x23c449383ad12e6 0x19d42d78ade9d2b) (w 0x6c0d94e9792de 0xe2c67f80ff068a 0x399c3878183140a 0xf7c58384ff0eb2)) (q (w 0x24f44ba8a951786 0xeb447888a512d2 0x374a74cc92703a6 0x3a6e2d78dd38466) (w 0x3a6434688a715be 0x9b41338e970cfa 0x1c7464a4e9992de 0xa24329855d192b))))) (q (q (q (q (w 0xf8433e86c30d8a 0xd7c3ac87ed1d22 0x28fc502835d06c2 0x3a644b982f9070e) (w 0x23c4452896903a6 0x3a661338927075a 0x16bc15f8b891bbd 0x1a4c4b7896b15be)) (q (w 0x1a8a74ec21d0d1a 0x229c56f85af1d36 0x3a5c13686bf1d3a 0x25bc43f8e9912ce) (w 0x2a545f08d949d2f 0xde47494be1924e 0x1fb43a789e917c2 0x28143ac8e4d106e))) (q (q (w 0xeb44b982f9070e 0x2e826cac8f1124e 0x1d3c4f48be10a46 0x1d6472688370fda) (w 0x25cc17c8387140a 0x3a764788927075a 0x365674e8d95114d 0x16a432981bf07c1)) (q (w 0x2f842eb8523157e 0x1b142d5854d057e 0x365433e86650d86 0x393441b8adf0b8e) (w 0x27a43e787590fda 0xbe41c3874f140a 0x3a644b38e9712e6 0x21fc49383ad11e2)))) (q (q (q (w 0x3a244b7826d04ce 0x5845ea4be1921a 0x10040678c8497ab 0x2ad42d786271006) (w 0x37aa6cac96b15be 0x36544b88a0d1d02 0x18f44b84a0d8d7e 0x18a4740c94f1b2b)) (q (w 0x3a6c30e868d114e 0x283456f8ab50b5e 0x33fc3da4a0d92de 0xe2473c801f044e) (w 0x281457c8a2f1c42 0x1afc452893d0306 0x39e64b982f9075a 0x106c228865318b1))) (q (q (w 0x1d543618289096a 0x1fb451886ad0d56 0x37bc73c87590fba 0x25a449e8975152a) (w 0x25cc49383ad0d7e 0x12343344def91e2 0x33fc2d58785091b 0x8a400f80fb0bae)) (q (w 0x2be41a08e210712 0x154c3ac8183140a 0x74c0ca83df0ab6 0x39e62f482f9075a) (w 0x8bc3e987491aad 0x19f461685ab0cca 0x259c6958c311902 0x25ac49e85e91cf2)))))))) (q (q (q (q (q (q (q (w 0x25cc17c86bf114a 0x1cc4737422f8b8e 0x39be02786e70e56 0x39e61c4801f01f6) (w 0x60c50283411c42 0x74c51f83df0eb2 0xe1a74bc2f9075a 0x28141a08e211cf2)) (q (w 0x34f273cc2f90306 0x20dc0df86530efa 0x1fb472683df1462 0x3a5c4b38e790eb2) (w 0x25ac49e822f12e2 0x171c4b983ad114a 0x186a117c96f15be 0x25943bec627087e))) (q (q (w 0x65435d855318c6 0x253a69ec96b0bd2 0x34f47404e798c7a 0x2afa69ec3ad03a6) (w 0x259c29186bb1cf2 0xd741b188371a7a 0x2b7c2e38def045e 0x8be478896f124e)) (q (w 0x28361518a0d10fe 0x34f62d4857d1b31 0x216c6f7c471175e 0x3a245064e799022) (w 0x259a506c90d17c2 0x74c0e781c51cf2 0x72c41b896b037e 0x2fc00f8e6e97c3)))) (q (q (q (w 0x38846ab8389070e 0xf7c3ac8183140a 0x200c25340bf85f2 0x181429a4e6f8cf6) (w 0x191c05f46058d8e 0xf4c50640bf8c86 0x39e66048b88941b 0x2e6e54e8ab91735)) (q (w 0xe2274bc5610b39 0x154c745c1611d16 0x10042f58c849d33 0x16bc0a5841f173a) (w 0x2044b789711762 0x253c56f86430c7a 0x259c4088e9912ca 0xbbc4b581f503e6))) (q (q (w 0x3a764868927075a 0x1aec16c85c7157d 0x7e4291881115be 0xd7454a8e9712ce) (w 0x29643ac83df07c2 0x53c1c48753140a 0xeb41778e9d10b6 0x393274bc90d124e)) (q (w 0x20dc71e83631692 0x2f844934b4991e2 0x35cc01181249d3b 0xc2419483250286) (w 0x1c1198d7c8047 0x31ec0118311114e 0x25c42d7841f1b42 0x2b7c321863d12de))))) (q (q (q (q (w 0x2d2474b896b129e 0x249c1d68e9912ca 0x2834177887f1d3a 0x2f641c44023921a) (w 0x8c42d8329829e 0x21fc74e8927075a 0x8e4868a0d05de 0xd841af82d11629)) (q (w 0x6bc1ef83e101f6 0x1ec03b87170eb2 0xe245d88753140a 0x32844b24bd9875a) (w 0x20445ec814b02c2 0x25ac4b4893d1bde 0x36cc6cc4e99914a 0x1d641ef835d152a))) (q (q (w 0xe245ec8a051022 0x259c74c885b029e 0x24f474e8e970046 0x23c4452896b12d2) (w 0x249c1d6887f1692 0x8e4868a0d05de 0x259c0fc85230285 0x2f6454a88111d22)) (q (w 0x1d640a781c507be 0xe1c74a8a0510b6 0xcac192822f04ce 0xc4c74480d3019a) (w 0x24f45a48023062e 0xa8c47888a512d2 0x249c1d68a0d05de 0x1b72011c87f121a)))) (q (q (q (w 0x99c161422f81fe 0x8e1e98022941b 0x253a194c3af0651 0x154c2444bd98102) (w 0x25bc6c0896c9b67 0x94c4b886390c76 0x229a748c2e304ba 0x362a74ac3c10786)) (q (w 0x29741f14e978bda 0x1b5c5958c289d33 0x18b473f4e9d8c66 0x18e431d896f12da) (w 0x39fe4b58e9d12e2 0x25d454a867d162d 0x2c5e61a86d10cba 0x1d6453284370ced))) (q (q (w 0xd744b283e302c2 0x1b5419c854d0af2 0xb7c453869101ce 0xce67488e95058a) (w 0x3ca21bc0e30249 0x3a7e4b682330b5e 0x2741728d95011d 0x2cac54b408f8546)) (q (w 0x318c22e8b3e9d43 0x2acc2f486b90b62 0xd7454a8e350d12 0x3a4474a4ea392d6) (w 0x25d2753c9771d4b 0x1b5433e86891632 0x278c4b285791d4e 0x1d643ae870f13d2)))))) (q (q (q (q (q (w 0xd8c4bb896707c6 0x3a444534ea7858a 0x1b5c36a82990d22 0x25dc75385831d4a) (w 0xe32753c8f11d4b 0x53c1ed87590e1e 0xb14753885b0756 0xf6e478836310fe)) (q (w 0xe3438787591c99 0x377a1c6c3ab029e 0x25bc4b685af1566 0xce44b886390c76) (w 0x25dc48682bb1d22 0xce643f89270046 0x1834744ce8912dd 0x25b2748c6d10cea))) (q (q (w 0x25c42ee85df1a32 0x19ac4ba8b170d56 0x3a4433e86890d96 0x5844b285470a8a) (w 0x362c74346cb8296 0x95c4b6863b12e2 0x1d45064b178466 0x1c3c0d8838b141b)) (q (w 0x15e44b24e87940a 0x27a474381610d96 0x249c1ef87590eba 0x282a365ce95162e) (w 0x3a8c71a89710be2 0x3a54365835d152a 0x19ac2eb8ade8d97 0x52c0b089650a8a)))) (q (q (q (w 0x1aac58b85dd1d0e 0x1a243488975114e 0x1672505c6d50cfa 0x29645058e918a9a) (w 0x1d643ae876113d2 0x30a2505ce7f07be 0x1a2435c86d50a4a 0x1b2c505835d152a)) (q (w 0x25b2365c92712d6 0x10044b786411766 0x282e4b586310c4a 0x25bc74f8c9f0801) (w 0x282c4b886390c76 0x1a3c34888a7162e 0x3a9e4b586d50dae 0x18e431d8e9f12dd))) (q (q (w 0x1b244538b2b12e2 0x120c5ff4e9f8d22 0x25940b08e9f0cee 0x3a9c2a685791852) (w 0x25ac36583a51cfe 0x146c5c48d948d97 0x160c0fa85a9129e 0xce44b586cb12ce)) (q (w 0x8c4bb887f121a 0x23c4752887e8673 0x8c42e38ade8d97 0x57400d86e70e56) (w 0x60c7438a37068a 0x2c5c3ac82f70e1e 0x3a547268b490482 0x2434452893d074a))))) (q (q (q (q (w 0x38f401189770546 0x2ffe478883706c6 0x20426cace7f1d4d 0x259452381f717b2) (w 0x3a1c4f181b30296 0x2c5c4b387590e1e 0xe9474a8bff1c9a 0x23c4486896b1b2a)) (q (w 0x38f441b802312ee 0x20dc43f8e3d0d96 0x1cfa365c90d0046 0x14cc2cd8483149e) (w 0x1c443878ab90f46 0x25944b3816113c6 0x1b2c2a685790b06 0x249c48683391c7a))) (q (q (w 0xce6011897710fe 0x25ba365cb3f1d11 0x2f6631c863b1cf6 0x19d45ec86cb12e1) (w 0x37c2af81888d97 0x12c36e86ff1546 0xe2c07d80ff05e2 0x1c2c5e781b10712)) (q (w 0x1d643ad870f140a 0x2f0c1ef84ff09fa 0x19f43448975152a 0x22944b4893d0d96) (w 0x53c49383ab11e2 0x2e24740455f824e 0x157c4b386cb0d1e 0x8c4bb885b12d6)))) (q (q (q (w 0x157e43f8339121a 0x2f0c04f85e504a1 0x12ec31c86411022 0x9ac04783ef0972) (w 0x1b9439886f701be 0x1b9c37086ff0f6e 0xbc419e82810dba 0x3ec07f833f0096)) (q (w 0xe241c5818b0312 0x28143858bcf0362 0x1d643ad875d0e1e 0x22944b4893d07c2) (w 0xb140a783ab0546 0x153443f892711e2 0x37c25c859a811f 0x1b742b686ff12ce))) (q (q (w 0x3fc02282f112ca 0x335c0c5818901f6 0x29645e781b10712 0x1c3c5028a650e16) (w 0xf7c3ac875b0ec2 0x120c5ec89711d46 0x229449e86770cea 0x53c49383ab11e2)) (q (w 0xa8204fc54d024e 0x2c5c0c588a700ce 0x1d6c743870b057e 0x1b2454a83df0eb2) (w 0x27c34486910b6a 0x15340a789270756 0x25dc093855f011e 0xce442d887f0046))))))) (q (q (q (q (q (q (w 0xe3441b4067921a 0x19c493887f10b6 0x19e478890d0672 0x25da047c4b30d0d) (w 0x1b9204fc3a50daa 0x91c73e40df8e4e 0x1aac5178e210b92 0x22944b48975152a)) (q (w 0xea4478897305f2 0x25ba0c4c927074e 0x2afc4538639194e 0x172c4b685d704ba) (w 0x6c2123c5ab0452 0x35640ae838f0096 0xd84128c0fb01fe 0x1a5c1238d57068e))) (q (q (w 0x27c33e86650312 0x60c5028af913d2 0x25dc3ac875d0e1e 0xea4478897305f2) (w 0xd1a04fc927074e 0x2be4332824704a2 0xbe43878183140a 0x29bc35d424792e6)) (q (w 0x397a128c96704ba 0x229a178c2df194e 0x91c3d182f104a2 0xd8436a867d0d2e) (w 0x27c1f1835d152a 0xb144bb82a311e2 0x249c1d383a9074a 0xb8c59e88a6813f)))) (q (q (q (w 0x18f4321897112de 0x91e4bb894f05e2 0x25c44b786251b61 0x2fc31e8643152a) (w 0x229449e894f15be 0x249c01189770546 0x2fe486897311e2 0x1ed43ee82270f95)) (q (w 0xf8c32a8ac50d56 0x22944b48975152a 0x94631d8639124e 0x25c431c863b044d) (w 0x2c5c3728a0b0e46 0x1a5c34a88a70482 0x2be44f486650312 0x25a43ac875d0306))) (q (q (w 0x25cc17c82a3114a 0x249c1d383a911e2 0x189474441898cfa 0x25cc17c825112e2) (w 0x1b5c49383a711e2 0x9461d286d50cfa 0x25b464f8c631965 0x25c431c863b12de)) (q (w 0x1a544538b171416 0x39840c482510d2e 0x2fc1d286d50dae 0x8c4bb890d12d6) (w 0x17d463186ba8313 0x622128c37b0c62 0x6260338023048e 0x3a4c35c89fb12cd))))) (q (q (q (q (w 0x25bc31c82da85e3 0x356430b873900ee 0xf1413d82910e3a 0x16ac45289690dae) (w 0x94431988a685b7 0x1ed4113425192d6 0x25c431c863b158a 0x1a5c33282db04a2)) (q (w 0x3ec07f82f10cfa 0xd7454a836106be 0xf7c1f08bcf0362 0x25dc15188a512d2) (w 0x1d3c3e78a590046 0x1d4c38b8a050eb2 0x23c44b982f90712 0x249c42d83ab029e))) (q (q (w 0x21fc0c482db921a 0x91c42d418980ce 0x1d645028389029e 0x21fc49382c507c2) (w 0x32ac1e08310848f 0xe240b089651b2a 0x2a541ef8759140a 0x249c0118977121a)) (q (w 0x2f64339433985de 0xc4412880db12e2 0x1a2461a86d50782 0x8c4bb80bf0672) (w 0x2a5434482f0817f 0x29643ac83df06ba 0x53c1c48753140a 0x91c05f885b05b6)))) (q (q (q (w 0x249c0118977121a 0x2fe0c482ef10fe 0x68c36d81f300e5 0x334110832b033e) (w 0xc5c189800b01ae 0x7cc14f8072848f 0x35c066819f0346 0x19b418a8d3f0016)) (q (w 0x216c12386d50dae 0x62405f83a50756 0x249c0118977121a 0xbe4033897280e7) (w 0x19e478890d05de 0x391a05fcb4910fd 0x2baa066c14f0fc2 0x25945cf85450cfa))) (q (q (w 0x1d0c0a581610f9a 0x25cc04f8e211cba 0x21fc71e897707b6 0xe94478883706c6) (w 0x249c05f83ab10b6 0xe946ca8976813f 0x249c05f83ab10b6 0x8c0338073013e)) (q (w 0x52c2a2409f921a 0x278c4b28e5d0313 0x199c24187470e2e 0x38843a187cd0cfa) (w 0x1b5448688f11c7a 0x2fc1d2809f12e6 0x23c4039883706c6 0x21fc493802312ee)))))) (q (q (q (q (q (w 0x3a2c4b3407380ce 0x21fc2bc858312ca 0x53c588409f8a9a 0x3fc02286dc817f) (w 0x53c5e781b101f6 0x1c5c0c582870dca 0xd7c1c487530e1a 0x24f41f083df06c2)) (q (w 0x249c47888a512d2 0x216c05f814f0a9a 0x3102022c87f013e 0x12c026838f14d2) (w 0x6c407d80ff0dba 0x141204fc161035e 0x1e8c299859b090a 0x27c388870f1572))) (q (q (w 0x84c3b58aab12e6 0xd941b085250dca 0x25a449e835d152a 0x105c09388f1114a) (w 0x25c205fc92702c2 0xb5416b881108f2 0x25a449e809f0dca 0x2fc1f18745114a)) (q (w 0x160c4b2896714ba 0xe9c42d85791852 0x25ac02283a90756 0x153443f892711e2) (w 0x259c0b08488808b 0x15342bc858312ca 0x216c1d580cc813f 0x11441b8e3d013e)))) (q (q (q (w 0x23c4486806700e6 0x21fc493802312ee 0x8e493887f17c2 0x1165c485190b51) (w 0x2cfa011c3d30045 0x13240d240678cfa 0x16a428d8d9880e7 0x2fe59e83c4813f)) (q (w 0x2d4a066c6890da9 0x9463ac8247940a 0xa1e3d686f116a5 0xa7e33e84ed1861) (w 0x8c16dce8311a5 0xbc633e8d268047 0x3a3218ac6590e41 0x3ec117433982b2))) (q (q (w 0xe363108db0845f 0x89c332808f0cd1 0x1bac391808f8fb2 0x16bc1cb43db8dca) (w 0x89c340866487df 0x1b9a20bc7b30426 0x1b52242c089010a 0x1ed404744b38d1e)) (q (w 0x12e671e887e811f 0x2e6a282ca730b51 0x8a28cc55302c2 0x35f2292c2db079e) (w 0x2a0c28c455f8b5e 0x18141c5451982c2 0xa3c14c861a8bcb 0x18162398dac8533))))) (q (q (q (q (w 0x18ee198832d0da5 0x2b1a32cc41f02d5 0x39c0cf466d860a 0x1b2e23c8c648d0f) (w 0x16a237bc08d1449 0x7e404f470d8a3e 0x1c761b78d72813f 0x258239cc8d70cb9)) (q (w 0xf7a3b5c9bf0c86 0x190c4af47b786ca 0x18f449947cb937a 0x249432189308fb3) (w 0x20461b288508fc3 0x258a41bc4870e81 0x192c4b0485b8c96 0x178e2f18302914b))) (q (q (w 0x229e4e68553130d 0x1e32469c081168d 0x199a1dbc3b70776 0x192c01a43bb890e) (w 0x23c6325880e91af 0x1c424a7ca911c89 0x19044df49679736 0x25ae4ec81b092d3)) (q (w 0x25be1f283e909b5 0x178e10080c50bc5 0xd844bac2d507c5 0x222c05189fc937b) (w 0x191401a49fb9592 0x40c5f38c0c93fb 0x1d6408186de9417 0x2a0e03f8a508dbf)))) (q (q (q (w 0x2162317c62f0c35 0x28c5654a91876a 0x19c430e4a95959a 0xa546d8466f8cde) (w 0x13cc5e34671853a 0xb2c5414405880a 0x190c31c895c9507 0x10ce2198040957f)) (q (w 0x2562563c48715a1 0x2672564c64b0c92 0x17c42ec4adf8c8e 0x2c46564803495d7) (w 0x21d258bc7c30069 0x33ac4164b499b3a 0x2d744184bd9964a 0x190c4204b25964a))) (q (q (w 0x3e44134b5d906a 0x35c25f3c4d31c7a 0xf3c01a4bff84de 0x319604681b29883) (w 0x1ae2675c00d1c4d 0x1faa693c69706f2 0x264a6acc2e705d2 0x269c3b94d958c4a)) (q (w 0x18fc312895c8ee7 0x25726cec64b0f86 0x201a6d6c64b0c7e 0xd2713c82106ca) (w 0x111430d4e479b5a 0x397e32588a29cbb 0x2564730c2e91d2d 0x1f0c3248dad1c52))))))))) (q (q (q (q (q (q (q (q (w 0x37344484e7b8c96 0x219c0a889829b9b 0x39fe239858a9cfb 0x1d641c582a907c1) (w 0x3a06388870f0e9a 0x3552741c64b1215 0x1e257bcb5315ee 0x6c203cc4f506ca)) (q (w 0x387c4434e879d02 0x25440ab88589d13 0x2814158838a9d17 0xf847408759144e) (w 0xab41588d04944f 0xeb40b08e81144a 0xab41588d369a0b 0xf84153838a9d1b))) (q (q (w 0x2f72153c7610ea6 0x17a435d4bdd8aa6 0x259408188f29d27 0x29fe53f8e449d2b) (w 0xf8a74fcc1b0f21 0x1bc0d04a7f94fe 0x3a964598e669d47 0x38fe004800f1c7d)) (q (w 0x2b9a753c32b0fd5 0xa82754c9d70b5e 0x1c40ce4eab874a 0x3a8e1e18ea29d5b) (w 0x3abe2b980e90339 0x67a758c0e7027d 0x228a759c0e70782 0x2cf275ac17102da)))) (q (q (q (w 0x1c0c0834eb78a9a 0x77c0f387fc820f 0xd9427a86ae8e07 0x131426681409d73) (w 0x3aee638819c899b 0x2582408c81110d5 0x1e4a75ec8ef06ca 0x3afe0068009001e)) (q (w 0x34004800f0f05 0x3b0e0ef88589d83 0x3b1617c84870cd1 0x22e44d18949140d) (w 0xa8603782a0940f 0x3b1e4e085531301 0x3b261e3829b0339 0x19cc33a80db0f35))) (q (q (w 0x1e6e3fb86c481b7 0x1522765c37b1bf9 0x1c640da45498906 0x71c42a4ecd8fa6) (w 0x32f62768cbc9d9f 0x203a768c28f19d5 0x39ba731c87d1cc6 0x12f42934e6f8fd6)) (q (w 0x3b4e0e38bce8a4f 0x3b560e981cd1061 0x3b5e0e981e5104d 0x39be0078dfd1cdd) (w 0x3c00680091155 0x3b064d28ec09157 0x3b6641a850112c1 0x331a455c97d1155))))) (q (q (q (q (w 0x205c71f4edb86e2 0x212428089cc9c7f 0x21642b089629dbb 0x3b8627b883e9dbf) (w 0x378a559c7eb1565 0x5844c44ee38c4a 0x11742c44ee59242 0x242c73189509dcf)) (q (w 0x340048dfe9cc7 0x3ba66c4890e9bff 0x37c63ef8df10d3d 0x3afa775c151121d) (w 0x311c3824ebf90c2 0x25c2776c3fb087e 0x2432777c84309ee 0x1eaa778c82f09ee))) (q (q (w 0x8439447ab8c8a 0x1ca619d8be68043 0x2e225f3c3f91b5d 0x376c2fd4daf87fa) (w 0x328e1fc8ca28bf7 0x31626fcc2211bf1 0x16ec64a4c598b76 0x37be0f98dee992b)) (q (w 0x3952541c1cf1505 0x71c1944e55839e 0x3bce11186048653 0x1ce274ec2231d39) (w 0x10a465147399bb6 0x304e0ef8c129947 0x3bb274ec3c31d39 0xfdc6d24eed883e)))) (q (q (q (w 0xa4e1498cea9b4b 0x21b277ac283070d 0x15644294ef782ae 0x146c5c44ef9921e) (w 0x25fa77ec5a91df7 0x244277fc86302ae 0x2572486c90d09ea 0x274e4e989b30c8e)) (q (w 0x3c064e086411371 0x3c0e4c7864712a5 0x2062782c64712c5 0x25da783c0810c8e) (w 0x245a4bbc99909ea 0x25fa784c9190c82 0x2f1466b4f0b8aa6 0x3c365028a650712))) (q (q (w 0xe22787c49d0a81 0x3c4e1d78f11829e 0x11c46cc8b73170d 0x3c5669a8400970f) (w 0x353a059c0b30801 0x2aba5c6c4e9171a 0x15646f44f178906 0x3c6632189589bd3)) (q (w 0x264a782cf051371 0x3c6e4e2897109ea 0x2202486c90d123d 0x167a78ece3b1c5a) (w 0x81c6f54f1f83a2 0x2ab608d8aac9e43 0x3c8e76a8ed710f1 0x20ba0f1c1e31015)))))) (q (q (q (q (q (w 0x39ca792c90703ca 0x15340d44e7383e6 0x6a62a585470906 0x21e20f1c1e31061) (w 0x1394292454b9d9e 0x39a2767c4ed09ea 0x124c33b4e6984ea 0x3ca60f9819a9e4f)) (q (w 0x1e9c3b189e914f9 0x212a53ec59f0f5a 0x152e2a581df03a6 0x3cae49281d310f9) (w 0x221a796c5790a89 0x1d5a797c92f03a6 0x21aa798c89f03a6 0xc340554f338af2))) (q (q (w 0x3cd671580348157 0x3cd24bac36b12e9 0x191c4854f35879e 0x191c41a4f37922e) (w 0x2cec1488df89e73 0x2cec3514f3b9dc6 0x82c10382190412 0x3cfe4268a249e7b)) (q (w 0x31027a0c6291a61 0xa447714f438c92 0x1b3c7504f459676 0x345e1958d168d9f) (w 0x256a4d8cf191361 0x26c64d886410c8e 0x19ea6decdbd110d 0x1fea06bc0d701b2)))) (q (q (q (w 0x35e2750c1e703ca 0x77c3c94f1983a6 0x3d263fc85889e8f 0x1c0c42a81dd1015) (w 0x22140e9892c83bb 0x258432389b68e07 0x1d341d685189e97 0x3d3e0e588349e9b)) (q (w 0x31ae1fa862b18d5 0x19ea793c68f1e4d 0x15027a8c30d0942 0x130c0a04f538882) (w 0x3d5e65184809eab 0x17627a9cf531779 0x17ac7acc40b04e2 0x2ef422285409eb7))) (q (q (w 0x2dcc22f8ba49ebb 0x2c143614ba58a1e 0x2bee57d8662960b 0x12e25f8c0ef17e1) (w 0x76c3fd44b98e52 0x2dcc24e8c3c8e53 0x3d7e2838a89198a 0x3d861fd84971779)) (q (w 0x3d8e0eb81e10ff9 0x20925f2c11917c9 0x85c79047298e52 0x3d9633f8b069e43) (w 0x82c7904f67876a 0x32360bb8c8c9e43 0x246a6a7cd4f139d 0x3dae4858f698c7a))))) (q (q (q (q (w 0x31227b6c1f10b51 0x3dbe28788bb0926 0x17a434c837d0d75 0x3d827b8cc311832) (w 0x16bc69f4f7396fe 0xc443514f75955e 0x51c19780ec9eef 0xf3c72340ed8282)) (q (w 0x3dee1d68e5a9ef3 0x2462394cf630e51 0x23aa7bec90b0c86 0x3bdc4c44f7f964a) (w 0x2afc31e89ba9def 0x1f1e3e187c69f03 0x3e0e015802709d1 0x3e164e0864312c5))) (q (q (w 0x258c7c3c63d138d 0x73c0e287fc9f13 0x216432188648ffb 0x255c32189a09f17) (w 0x14ca7c6cb891343 0x2044114f8f82c2 0x278c3cb8f8e9f23 0x3e4e2be8f8c8f2f)) (q (w 0x26027cacda51dcd 0x3cac4a94f978c86 0x26440e989309e57 0x3e6e0e989289f33) (w 0x256a7cec6431f31 0x79c4074abf957e 0x206a7cfc953124a 0x3e0455f4fa183ce)))) (q (q (q (w 0x3e067cd8880957f 0x26427cdcf991111 0x38ec72d4fa38c86 0x71442e44398872) (w 0x70443c4e5b9102 0x20920e0c8551062 0xf4c58b4fa58396 0x3dbe7b78b889f4f)) (q (w 0x16427d4c4751a0d 0xf642d784630ff2 0x12fc2d28d8e8b23 0x364c6c7c591155e) (w 0x16fc3998f769f57 0xf447d58fa9044a 0x3dde1c08be51f4e 0x2c1c3ac867d1e19))) (q (q (w 0x31027d5c3af0952 0x71475e8fad9a0a 0x17a478b8a6c9f5f 0x3ebc35c86bb0cfa) (w 0x24940e28fab06ba 0x254443e88591d16 0xd947d54a6d92c6 0x21944df88fd038a)) (q (w 0x38ec1e786431112 0x10e613484389e2f 0x38cc37b82ef12cd 0x2224432808d038a) (w 0x10e61d68e3b0872 0xd478b87331edd 0x15346c98a6d0872 0x29b47cb87e11eee))))))) (q (q (q (q (q (q (w 0x10e62a68f771b26 0x7141d0847b1045 0x1e7438c886d1122 0x24e42a689c11922) (w 0x29b421c89891dee 0x363c6c98f770a9a 0x3d44ed44399b26 0x16fc6ea46f79c9a)) (q (w 0x259e323897e9113 0x29b62c088891f51 0x3e4a4dcc6471371 0x162221cc43914da) (w 0x2642536c3f507ee 0x7844094d8f9f42 0x3dd26eacea11076 0xf645644e3397ca))) (q (q (w 0x38cc25f858908c6 0xe041e9803507a2 0x29b67d3843914da 0x235a719c3d315a9) (w 0x3bde4b18ea187a6 0x254278bc4391f29 0x12a27b7c9810c86 0x3af47a68f758eb6)) (q (w 0xa9c5124f7792a6 0x3e3c3ce8c550e32 0x12fc2c442a782c2 0xbbc33e867708ba) (w 0x1bc43f683890d8a 0x584648879d14ca 0x18d2648c54d1f32 0x18d62f488bb1de6)))) (q (q (q (w 0x3dd27c9cf8112f1 0x23f44df8f4d06ca 0xf3c7bb86431322 0x3caa7bac7c3006a) (w 0xeb454a8f751922 0xb9431a8f6f0fc2 0x3c5c3e189b1006a 0x3d2231aca6d0872)) (q (w 0x32461ec85af08c6 0x167278bc7450741 0x74c2a68f4d0f4a 0x3d364b389509e93) (w 0x2b2c7818add1e92 0x10e453686351922 0x5846608f8e8c6b 0x33067ce8f2a94db))) (q (q (w 0x26e27a4c5f517bd 0x258c21c8f851922 0x2b8405944398c6a 0x18d621c8abe8167) (w 0x311462384830de5 0xf642d786210ff2 0xeb4379c54d13a6 0xeb449949b9924a)) (q (w 0x10e44dc86f30c7a 0x18f44a846f38c6a 0x10e437989b99306 0x32442e18d068de7) (w 0x18d41ec88cb0b22 0x18d621c89d30de6 0x14622fcc7330bf1 0x173c33945198e9a))))) (q (q (q (q (w 0x232e27086f38d6a 0x18d44b184391f0d 0x3e9231ac5a30873 0xf4c01a4ae1838a) (w 0x3dde13c861a9eeb 0xd27cac63d1389 0x18d47734f978572 0x2ca221cc439098a)) (q (w 0xeac0eb836d04d2 0x3a2c42c883512b6 0x23ba134c92512c2 0xeac01a86f7079e) (w 0x216441a887d04d2 0x3e32134c9251d16 0x203a31ac4390af6 0x2ca6492887d039e))) (q (q (w 0x2e6231ac635157d 0x120c153440d881a 0xf3c08b803509ca 0x2994628838a854f) (w 0x3af41ef8759140a 0x3cac1d58269054e 0x249442c895b10fa 0x132c78642699c76)) (q (w 0xf7c23987590b16 0x3c5c47e881b06ca 0x26fc7cc83cf0756 0x190c01a899110ca) (w 0x9a43f087c3152a 0x18d47b7854d1c76 0x71444142699f4e 0xa9e2a5892b10be)))) (q (q (q (w 0x19ea134c269157d 0x206e2728d3f01a6 0x3bc4c68a351851 0x33042a681af0b3a) (w 0x1e7453287190f46 0x2cc0b084831f1e 0x18d42a689b1152a 0x9a42c285871f4e)) (q (w 0x254a134cf6f0872 0x2a1c0d746359f46 0x38c0868140950f 0x10041e88d4898a3) (w 0x170c2318bf507a6 0x33061ec85af180e 0x33046a4c3d31621 0x1e5a745c43904d2))) (q (q (w 0x102c24184e901de 0x274a059c0a30166 0x29dc20080b31712 0xe042a6857f0af6) (w 0x36541ec4f178872 0x3c5c4a98f030c7a 0x365674582690872 0x118c5fa80b30801)) (q (w 0x15341ec85af0b86 0x189459540b38872 0x9a46608f029e2f 0x3c0a7c6c4390b06) (w 0x36542c18f8d0166 0x162a6cac2690872 0xf642d7846317ea 0x3e8631e89929f1b)))))) (q (q (q (q (q (w 0x30a4781895309ce 0x330423a89d29f47 0x3e9621c897d14e6 0x3bc4798365150d) (w 0x3cc274822904e2 0x259c4c385af0816 0x160c7d288811c5a 0x2544494897914e6)) (q (w 0x9a421c8d9512fa 0x25f61fa8ac292cf 0x12fc561c45d0b15 0x25f47d2caaf1b2b) (w 0x165413484391f1a 0xc4433a4fab92ce 0x30a411285bf0b8a 0x306c4794faf87a2))) (q (q (w 0x8a413887ad01de 0x3cc2ce82ef09d2 0x1b2461486750816 0xf642d780b30b86) (w 0x255a059c4390a9a 0xf046fe4adf95be 0x3d0417184e318be 0xd431284ad1e2e)) (q (w 0x1b9260dcac913a6 0x306c6144f4186d2 0x10e42c38adf1837 0x259c7d58e8b0166) (w 0x29cc7d240b384d2 0x2b7e23a897c92cf 0x189453b83d912ce 0x29cc2158c8492cf)))) (q (q (q (w 0x274c1ec8f8d0b86 0x9a421c838112ce 0x160c4c68fa292cf 0x3216134843912ce) (w 0xba40a48dd503c5 0xf0c6fe825904b6 0x3c5c27183c10332 0x317c4448401095a)) (q (w 0x161c2ca81bf0c4a 0x2f947d741998b0a 0x35ca12dcc290e06 0x95c1a587eb007e) (w 0x19d45148f2313e2 0x102c2ed862d0d92 0x6fc1ec85af1982 0x3cc21a5c3f90b2a))) (q (q (w 0xd2c4e944ad8126 0x259c0cc838104b6 0x10e413480b3190a 0x1ccc2158a728167) (w 0x232a0ccc6890d6a 0x2cc0cc86891b2a 0x2fd4561425b8872 0x2cc0cc825b0b62)) (q (w 0x12841a6425b8872 0x356c2d884250cea 0xe0412d8c290bde 0x1a2435a87331556) (w 0xd2212dc4390166 0x30cc5e742698d12 0xcb461b434b8756 0x6644be8d5116f6))))) (q (q (q (q (w 0x2aac39986890702 0x78c4954199897e 0x17cc4e941e39baa 0x9a421281991852) (w 0x1ad43998aab04b6 0x2ce21c80b30d12 0x3cc274802d1a89 0xe220ccc5af0816)) (q (w 0x1434539425b9c76 0xd36761892484d3 0xe0453b82691585 0x138e21c80b3098a) (w 0x232e05989a118e1 0x161c465888917d5 0x259e059843909c6 0x274a4d0ca1b1265))) (q (q (w 0x2692296c52d085e 0x27cc50dc9570c7a 0x2cc26288cb0a5a 0x138c2c3858312ce) (w 0x2f641f1452d8872 0x96c5e2853292cf 0x29943d686f11c76 0x55c786425b8f46)) (q (w 0x161c4448c2894ef 0x14b428988cb09c6 0x1f1a059c4390166 0x364c0598f7d0796) (w 0x209c0eb884a8873 0x258a0e0c1c115c2 0x2dcc64344e39522 0x10e42c88dd908ba)))) (q (q (q (w 0x24e221ccd930b1a 0x3df2296c86d038a 0x163658b80b30796 0x1f5a2c8c0b31ef9) (w 0x2baa3e3c2e705d2 0x8ec2ed48cb8466 0x24547d44a918822 0x2b846488f3695c3)) (q (w 0x3da4059858d0872 0xf2c570c0b31216 0x341c0cc8b1095d7 0x163444483c91bf6) (w 0x10e42c08aeb15c2 0x12fc2628aae8873 0x32445758b108b03 0xe8221cc58d0872))) (q (q (w 0x8ac47f458d839e 0x24545c4422b9366 0x2cc21c857b1ed6 0xe941b187c09113) (w 0x166c6a8882f0f5a 0x153427684c50a2e 0x1f06488885303be 0x3e3422e85810b15)) (q (w 0x1644444843912fa 0x242c2738f689367 0x10e405989151852 0x161c48a8c1a95c3) (w 0x16444d98ae10872 0x10bc0cc49b38166 0x36441d28dc48333 0x2aac2fc835d0c4a)))))))) (q (q (q (q (q (q (q (w 0x25f442987c103be 0x241c34489110a9a 0x1ad42f98f688bf3 0x17e42c38c29148a) (w 0xfbc34488e9122a 0x242c44485911366 0x2c5a2c8c4390166 0x10022fcc5910796)) (q (w 0x15fc2e183cb0332 0x16bc7c683d917ea 0x1ffa1ecc5910872 0x2c423e0c84b03b6) (w 0x17e41ec85910796 0xd361a6895287b3 0xf2c01a81991591 0xefc5528c290bf2))) (q (q (w 0x66621c83d90b22 0xf664cb81d3111d 0x10e647a81d310e9 0x2a942c8c6251b3d) (w 0x22266fe8ab28bf3 0x24564928ad710f9 0x6644d9c3cf11ad 0x6641e480b31216)) (q (w 0x6663fe87c08167 0x16046e147c188f6 0x25823fec0b3155e 0x2cbc3f44ab396b2) (w 0x37ec6454ae19bd2 0x2cbc3aa4aeb9a0e 0x11a44ff4b2f8712 0x27fc533853493ff)))) (q (q (q (w 0x1d411482c293ff 0xf8c0d98345058a 0x299e3b187190e92 0x3a3c2f4863319a1) (w 0x2dfc3fe4b599b62 0x1bf654486fc8ffb 0x12e671e84b910e9 0x136a5bdc5bf1711)) (q (w 0x2dec4494a8b9516 0x2f16344857b0ada 0x1ccc35a85f314e5 0x2f163448bc50a1e) (w 0x2f96237865718bd 0x2e32534ca6919ad 0xcc47004b8d897e 0x67260dcc311d26))) (q (q (w 0x1f6c29b4c3380da 0x2bae2b78aea8fb7 0x12a261bc33106f9 0x351a642ca2513b2) (w 0x13924b5c14f12d6 0x45c28885a9171a 0x1dca5c6c1f9022f 0x11f23b9c4010d32)) (q (w 0x53c0d84c8788aa 0x3306172881e9923 0x31e25880c70ecd 0x8d42f6837300f9) (w 0x8d634a8c3080fb 0xb9c1b9c6291b61 0x4b405d81ae8963 0x192c4af40bb81e2))))) (q (q (q (q (w 0x1d9e074860481e3 0x238a668c63f1385 0x335e1e980f181e2 0x18126a8c1d3111a) (w 0x18fc4714d938b0a 0x35466a889349b2b 0x257a058c0b10349 0x37664e18dc38c7a)) (q (w 0x76c4348d0708ea 0x24d46a88995134e 0xf4c6ca4dfb903e 0x37bc43481c5111a) (w 0x24d46a88995134e 0x11ec4e14d959bf6 0x37ec6a889951b2a 0x2ebc2378dd89b2b))) (q (q (w 0x36540df85a9134e 0x33426cacd51132a 0x207c6a8899508f6 0x24d46ca884503c2) (w 0x21140e5888d1eea 0x672668c9351b2a 0x24a26a8c06d02ce 0x7244184d95996a)) (q (w 0x47408c889e9bb3 0x38f654581b49bf7 0x3a2e17c814f1415 0x14da761c78f1971) (w 0xcb436a4f0d890e 0x136a7c6c6970d72 0x196c4474cb19962 0x3e8e17180348cb7)))) (q (q (q (w 0x30ea7d2cd2b1861 0x115c2234fab8bd2 0x3ec617c891a9f5f 0x3ece17c81611415) (w 0x3ed641880f911d5 0xa2e14582830715 0x14c25eccbd91efd 0x15fc5984f7f8a9a)) (q (w 0x386e70d87889f6f 0x16a2558c2f91561 0x16a27dcc58303ee 0x1ad27ddc58303da) (w 0x3ef66188425884a 0x111a282c4750a09 0x17145c44fbf8016 0x196631286589f83))) (q (q (w 0x10da652c6331949 0x9940a48147005a 0xba41bd803d149a 0x16b2132c5f51e92) (w 0x17d455e8c1917f6 0xc2c34a8ef2886f 0x58479f4f498c66 0x30c411a8fc09e7f)) (q (w 0x29643a5859c9f83 0xb7c4688af50ec2 0x36c440789531f3e 0x18cc77986711f82) (w 0x10dc11a89251c52 0x3a4c1ae8c310d2e 0x2bd654b86d48e97 0xccc10c849909a1)))))) (q (q (q (q (q (w 0x263c32089909f87 0x24443f8885e9f8b 0x369c35e4fc79256 0x17cc54b4da78bea) (w 0x23427e4c6b50da2 0x3f2e4d88ac91b42 0xf4c485825b0b39 0x25444a983bd069a)) (q (w 0x15345e28dfd0616 0x18ec2f98fc9074a 0x2af43448d91186a 0x255c2d98bfb1556) (w 0x2b2446889b10c4a 0x17cc35e425b8e96 0x3ebc71486590c76 0x18544ab8b3f1b4e))) (q (q (w 0xb8c6c5463b8c4a 0x18ec34b8e290bea 0x96c7e58b3b04ea 0x1d2c4d88ac911a2) (w 0x3d40e58a8084b7 0x1af60e586f68c77 0x249237bcdab1859 0x13ec64b474b9d7a)) (q (w 0x10f43ba826a91a3 0x14dc13f8051089a 0x31541c783891f1e 0x19a43e987d10de2) (w 0x16bc4e9405182c2 0x15645cd443d957e 0x1dd60e58baa889b 0xd2540c1c510b1)))) (q (q (q (w 0xf3443f4b9b8796 0x2f864938be10a4a 0x2fee23a8d071df9 0xb6a616c5530b35) (w 0x279c0d842db8796 0x325e0538eba93cf 0xd126d3c0e30339 0xb6c0114dab8566)) (q (w 0xb6e1968de68047 0x1aea6f3c5cf0d69 0x29ca61bc6b5186e 0x320a75dc09f08ee) (w 0x7d45fd4c83849a 0x384c638843697f7 0x16cc10e86250dae 0x3642534f8f8b5a))) (q (q (w 0x1cf229dc4bf0a76 0x180429a47658eca 0x1a9c6aa46018d8e 0x1d240818d5f1c42) (w 0x1e643e7878b0f3a 0x13cc3b846a7890e 0x337447f4fc989de 0xd6e33f835a99bb)) (q (w 0x2c52320c64111f9 0x92c00a82850646 0x4bc1f180bb025a 0x11d45bf40158366) (w 0xb4416a8f408177 0x3d7a125c3e107be 0x36fc2a242858a1a 0x74c49943238a82))))) (q (q (q (q (w 0x1fc258ac9930a1b 0x541ef4dbf838a 0x276e4ed83de802b 0x1e0a669ccd30d75) (w 0x24a208dc11b0242 0x3a5444041219cb6 0x241a65cccb909b2 0x2d1a72dc91f06ca)) (q (w 0x3d06480888d19a2 0x3d7e4c181611235 0x325276aced51255 0x34741c34fcb88a2) (w 0x17ea68ec74d153a 0x3c4a2fdc21b0c66 0x2a147104fcd94d6 0x3f4607c8fcf89b2))) (q (q (w 0x2fac12d4fd389f6 0x278c0b087da9fab 0x136c257848e8fb7 0x10fc473448f89b2) (w 0x5843e58869130a 0xd8c35e8c130296 0x144c5228995108a 0x13b44d3850f0a2e)) (q (w 0xf3c4808ea1111a 0x192c4718935075a 0x304e23584d8895f 0x40c3878a8d1e82) (w 0x26527ebc88d1202 0x393442285230b3e 0x25cc7eb87590f46 0x24d448083ad095e)))) (q (q (q (w 0x223432588e3079e 0x12be2768cd11d42 0x238e36b82910c2d 0x3a4a7ebc3a70425) (w 0xd9442289c918c6 0x3f664d3835d06c6 0x17d46d084590ee5 0x3a4c35d86b90b66)) (q (w 0xd944e484af1902 0xf3c48089a706ba 0x124478a47739396 0x26d46a6884513e6) (w 0x52c07780f512e6 0x6c40d98f410c8e 0x1d644c2870f0efa 0x272c3b984a9190a))) (q (q (w 0x335c4468cd1134e 0xb0403a83cf1202 0x27244f68b3e9e2b 0x36c4223857107be) (w 0x17420083a51fb2 0x177422a85910b66 0x3c5c6c58b3b0c36 0xaf41608f150c4a)) (q (w 0x24044af8cd1134e 0xe8466042bd879e 0x344c2ee814b1b16 0x2cfc33e84c10d56) (w 0x223466889a7152e 0x27a43ac870f19ae 0x1f6c4b942c18eba 0x27241608985142e))))))) (q (q (q (q (q (w 0xfec5c88fd9046a 0x240466b888d19a2 0x10d459d85b3079e 0x299438786250c36) (w 0x186c4d38c6f0eb2 0x17ac68742c18c4a 0xf8a2b8c4211e2e 0x362c16284551fb2)) (q (w 0xb1459b47db99a2 0x17442f482c31392 0x16cc2b882c10fb6 0x24046688b3b0c36) (w 0x30e2160c625079e 0x269c6d885b30cb2 0x26122b8cf170c4a 0x1aac0b0867d14b6))) (q (q (w 0x1d7450289e90716 0x27241b283df0eb2 0x17742c883a50ae2 0x99c15c8f171b16) (w 0x223466889a70582 0xf3c480895f19ae 0x40c26d42c1857a 0x176c4b984030ae3)) (q (w 0x184c21f848317a6 0x21a460e88e70a8a 0x5840a789b5130a 0x2a341c586470296) (w 0x335c44689a7140a 0x3f2a32cc26712be 0x19f436186c50512 0xd944e484af0d72)))) (q (q (q (w 0x12a41ae824906be 0x22f43ac87ed11aa 0x1962257c3ad19a2 0xf3c4808275057e) (w 0x35343be8b088cb3 0x3bc0a5898512e6 0x31fc1d08a251e82 0x223466889a70102)) (q (w 0x2f544ca47db99ae 0x187c04f8985086a 0x13942e984bf0922 0x3d442289f309d2) (w 0x39141a2897301de 0x181416183fb0452 0x1dcc3ed881f05ca 0x335c44689a70cb2))) (q (q (w 0xeb415e83cf1202 0x60c38782c11396 0x257c32389b514ca 0x3bc51a8972857b) (w 0x207c0408c7f1e82 0x12bc38782bd08f2 0xf3c48082c11396 0x270c66b888d19a2)) (q (w 0x257c46b85ff12be 0x24d448e8dc30f96 0xb060688724857b 0x2b5a257ca3308f9) (w 0x333232cc36301ea 0x2daa3b9c3630396 0x10c609f81430862 0x33123e5c05d1bb9))))) (q (q (w 0x2c228dc51b0a42 0x2de435d40b1816a 0x51205ac6b70d2a 0x2a2c5a3452181d2) (w 0x1f3c33247db8206 0x21160e58ed4903f 0x21a6791883b1106 0x341c23881f70e19)) (q (w 0x22f66ca89268e1b 0x220a480c4c10955 0x1c0c4c6491d9b9a 0x249e2158c868e07) (w 0x24d60df80b71451 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,239478555724302879372056982676053456799775627191435274),(16,11275460745),(17,14362787926),(20,127008760782983),(26,1425454),(27,53199119357155448965939336),(28,309514329630174497402702397472),(34,9187564041576979857568),(35,1139544862318100653),(40,19109802617489906538005272892369387551),(47,1094495120404078731),(51,1139543212648267893),(52,8966104026352293486731),(57,66498926925102680015872140),(60,299610809352780439751368302624),(62,72846303851798961763590289),(65,86871082655759),(71,8276139231400080858977336694308914),(79,1026944424863801489),(81,1094503917570736158),(85,1094498968963309715),(88,8117414166479464726673),(89,133605495619799),(90,76473745614134474224230584),(93,1085492869623161051),(95,626470506329994810984576155804),(99,16617236416925606785221221818539524102),(100,916177787583101432530488442964),(101,76473745663678469782593736),(102,1139547611231649980),(103,8892398125847945208020),(107,133605830647955),(109,9003105606937009922230),(111,10884029392041627942946),(118,534854175943384603354314457224),(120,16241770610),(121,127008761258150),(130,5050916748228279694518374927654944),(131,118477903405421912725274630),(133,14564114486),(136,716156463526002742),(139,69823878811470572335399065),(141,8855405529915917942896),(144,981871590655082529),(148,1589806406616678432),(173,122407096840658888262115334),(177,176478126538784),(181,76473745632148873740386504),(192,981886983952629915),(193,3383607),(196,120960977616923),(202,5050916748228279694518374927663136),(203,1121523315976626377),(204,711654512695713825),(212,542278793642921171429886263318),(224,86871888822305),(236,702614872478982169),(238,85771571437601),(241,123155504037921),(244,65288672696703320975310984),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(265,14905419600110310195234),(266,92918531571846),(267,95117554827398),(268,99515601338502),(275,194620672491619),(277,8855473083357954695207),(279,117570471175457090184601610),(280,10847144907794660253702),(282,9335174030110903435477),(287,819750800968704134),(291,15237528551830545948698),(293,7870367244415686452791706793541649),(295,623996742166823858300951838766),(296,11843327642267988451354),(301,1139547611097399374),(306,5050916743696431468205068545892497),(308,9335079445721964552407),(309,10994736874783114616842),(312,972895730301067431),(313,1062978718233223343),(316,837765199746654346),(322,626472621950201671628413935831),(323,13023919262985399754778),(325,1414190210337841178),(329,1067478468093370536),(332,129206173704365),(335,1121528813869506649),(336,71333560125763489681875089),(339,123155906789409),(350,16241868914),(352,120960977133715),(358,11806425149669892284448),(359,1080959577744744497),(365,136904768463029),(374,1080965627274182828),(376,13651694059682269716535),(382,1094503917571219669),(383,11289668611578937106450),(384,11289920813158069854226),(385,11289920815357093109778),(389,9335151509361906786461),(392,837769598330101906),(393,1089973376620331187),(394,596758736313779134917015617704),(395,1089973376620322962),(400,114859759342597481028821024),(401,66499000698567076326113426),(404,4612122900030191558685),(412,117570471193471488694116358),(420,9187577560622870356153),(421,19647221536757595215470614),(422,123155771932705),(423,75264598474127207284015278),(424,9187564043226314358984),(428,9150422813659485626426),(429,37783396492986989851140125),(441,9187564045425672847533),(442,1121521114201645228),(454,1121528813869989997),(458,4612172460519632371744),(459,9335174031210683580598),(461,29319808829428677921341469),(464,10551893412126692425745),(475,6973711533059362496566),(477,13651113095329869389874),(492,9150593953745940783137),(493,4125806661722910743014263376384913609589063714),(502,1040450275608019079),(503,9335174031210683621558),(504,118761685926089),(505,14794739153262386675778),(514,3579060206902842753046),(518,8412683683695116361863),(523,549957784193497929607120731413282958934050),(524,130306826453197),(527,1085496717980950733),(530,9187577553474769576146),(531,136355549880488),(535,1094503917571219657),(536,564567458592767445992035500180),(537,1049431081818857606),(539,9335174030110903435433),(540,8264961087019841667105),(541,2028466290842674116885172300431366),(542,16309420259),(548,73148646153823890047664332),(550,1032515441575152628214060523546),(556,129207784546474),(562,1085491215857999887),(578,122406174417886809864421391),(580,3579082699059637731350),(582,7505328435577908255056601729613842),(583,846853145309220564801958363154),(596,11806479192865622130720),(598,433326771706860244160326934561),(599,8855410050011777007773),(600,9187564045425672822929),(601,1139544311153205436),(604,963870386419859479),(614,8154420235271450837128),(625,1134992873239355453),(627,8966203116541158547657),(632,122408203798455938494070850),(642,9335137994166656237728),(646,1080925489729904671),(652,1032515439619671655611281924127),(653,626472622208501129055070527641),(655,1121521666642092236),(656,65289853400914029070958728),(658,14362820694),(659,9150593986187843231944),(661,9150598488137598763160),(662,1134992876326101023),(669,121510397894811),(676,990912328102002771),(677,86871888371745),(687,8966176092743229816966),(691,931039717331005828323848421448),(696,12617964804669589348383),(704,1035949424760234184),(710,10551893430268634284049),(711,1094495120471548054),(712,9335137998015148130492),(715,9335146994218279608473),(716,284753715345052498618726211606),(720,36574286124867380446691360),(726,16242262243),(728,15705358563),(729,16242229475),(730,136355885326525),(752,2454431560583041301546289728946210),(753,282270278373146871828672757766),(754,63145348290970494991996903881989120026),(755,13282160193960348811304),(763,1085494518957547689),(764,1139543212648104124),(765,9335169526511208628397),(766,1117024664621220008),(768,940939006552453628518105317402),(770,132506453704849),(782,9187577560622870315190),(785,14905473674646081077292),(791,1058458625931321514),(794,15705309280),(795,1135039063399170220),(797,2398324453952576544793),(800,128655075106870),(806,14905473672996545216558),(812,19647073926776208520060942),(813,9335137963375833579550),(822,1139544311555612853),(823,9187573052623585460403),(824,1121528813870096557),(828,9335147000265996673211),(833,76473745663674071132086487),(834,297140974714950986839901093940),(835,66497856869815823421882521),(845,9335156008563756302517),(846,9150688575525389566132),(847,1117027414004367540),(848,1135041812513849524),(849,9298276039463032750258),(851,859166961513258265664530341919),(862,2398346975798534291481),(869,76473450484243692306800785),(870,134706416558269),(871,76473450448211049077776560),(878,14351864145614343323654),(879,11843201539279130345503),(880,14499438098204019736582),(881,14647012050793696149510),(882,14315123789751604543522),(883,14942159955973048975366),(884,15089733908562725388294),(885,15089887040847405711394),(886,3449143),(887,235851754471456),(888,3547451),(889,75264635376620353927921863),(891,127558852821206),(892,1582191371073917348503010435743750),(893,3481873),(894,76473745663681218024734920),(897,125909115060257),(898,8929215044004330766538),(899,3514649),(900,3547417),(901,3416349),(902,9187505493130878361745),(903,3383583),(907,3514655),(908,3547423),(909,14499591230488700059682),(910,65288746582760457151651976),(911,14794739135668052885538),(912,8560329705972183711912),(913,3187043),(914,990912324880752787),(915,3186983),(916,702645114417717281),(918,14647165200672710262850),(921,16711983320),(922,3383599),(923,2271877479334687806636249575604240),(924,76171514199765411257778348),(925,3186995),(927,1117015867252736089),(928,13651153631026661179442),(930,157786428899360),(932,3547447),(933,136351656296505),(934,3416379),(938,14020088512500852293692),(939,711649014735487006),(945,3547457),(946,2908467),(947,8892357550564976009361),(948,8929282601297611768013),(949,16644915320),(950,14942313105852063088706),(951,1035926881885814886),(952,15052993570294320398402),(953,2398324455051618361358),(954,10551929459065653248025),(955,3383631),(956,125359158362312),(957,3481935),(958,1085496717511073962),(959,3187027),(961,1080944184179867760),(963,972895730301067417),(965,3449175),(966,819754099772031030),(967,3514711),(969,702641815480746012),(970,2842945),(971,27808651527885493341773846),(973,1945623766286172220),(976,1116991675178483832),(980,1139544862318362829),(981,1053922586415644719),(983,1090000867430719627),(984,3579064710499651502097),(987,11806461178467179749408),(991,777500098112323837167787278395),(992,8892344040316050350113),(993,1916975),(994,623993417178057513059625566343),(995,8892168412026620747834),(996,963853889651286094),(997,14631395471),(998,3416435),(999,3449203),(1003,837768498281513018),(1004,16106774592),(1005,26297162157928485549760526),(1007,1117027414004408500),(1008,1916992),(1009,76171292834334579537576138),(1012,11585118278274758623261),(1013,1026919683100868776),(1015,5829855740962542395422),(1016,11806208973589243494429),(1020,133605831188693),(1022,69521647356570215791648968),(1025,133605831123122),(1026,1121529911972421813),(1032,9150404801458388541468),(1037,73450582442805770187129014),(1039,1896079222515712050),(1044,684627416971264024),(1051,111830250545370408986271794),(1058,1008889881629548569),(1062,1292583126337929242),(1063,990912328638898323),(1069,16912449583),(1076,123155906756641),(1080,8296213655892576140887563882840074),(1081,16107872400),(1092,76473745663674068514472104),(1097,9003105606939157643476),(1098,118211795427475),(1100,819735405792378934),(1102,133055739748507),(1103,80273610948672),(1105,80273610948686),(1106,16643981359),(1107,9298276025712023183453),(1109,981883686357368922),(1111,1008886590141939808),(1113,123617277192009961460531234),(1115,37783212025555599678210098),(1117,9187573055923462799573),(1118,103371201321300479883870230),(1119,792356585258758941641344991264),(1121,1878069771875745852),(1123,1135006073687965820),(1125,1121523314097250473),(1128,12618117929806504124441),(1129,86441406191729420733243409),(1130,11806479192865622065184),(1131,1425487),(1132,8670987639222433071242),(1133,851282596570955932),(1134,921139219441970303187357958226),(1135,9335174032309725266120),(1136,136905573990601),(1137,9335115480016877224109),(1138,8892357587952868188320),(1139,8412701696994047139994),(1144,9664061456),(1152,1103514964244193426),(1158,9150593984536695742522),(1162,47755447819081320650424334),(1166,9298167939323516395550),(1171,131957033533643),(1178,67706339863979995392180257),(1191,10588822942266880737311),(1203,96723215973969593341706272),(1204,136355146301543),(1205,160950038533970314825782403086),(1207,188022327369750),(1210,11806461178465904492561),(1211,9298167937122211668057),(1214,1008927827197239452),(1232,1080949679992578107),(1239,16107421726),(1240,1917158),(1241,1499215),(1244,16107913306),(1246,11806208971389213605905),(1255,1094495120471548102),(1256,16644964472),(1257,1966310),(1258,1139547610761887925),(1259,16108011694),(1260,2629919),(1261,19647258430245742634549270),(1262,11437373169657520209951),(1263,1292568831210160160),(1264,9150666047626010296409),(1265,10551947470165694996502),(1266,3579064702804748009504),(1267,19647110820264355939172366),(1268,3449209),(1269,1697892797673570336),(1271,1094504467595583690),(1272,1094503917638443206),(1273,1026940026482163865),(1274,3088737),(1275,4464634540575601393696),(1276,4464634536726706454560),(1277,133606770196510),(1278,1425515),(1279,29319845736435318991872026),(1280,4464580488031405129753),(1281,13872496542762008059929),(1282,3383611),(1283,594245071879327059109264850984),(1284,1044962121573015718),(1285,26296202859679909463449626),(1286,792729752825061391),(1287,614091710584585833374241325254),(1288,125358889926859),(1289,136355549855864),(1290,8855419025868775497821),(1291,86441553801713007995387935),(1292,708131022280062442320593084447),(1293,1966309),(1294,8302021236950171861131),(1295,131956831895610),(1296,1040450275608043655),(1297,16108011627),(1298,10551947470165694996494),(1299,16118735309116378432292894300784812058),(1300,123155906691105),(1301,1094477525801844870),(1302,282280554205729115229634494482),(1303,11437526296992653131814),(1304,11806479192865622130736),(1305,1080987620124303517),(1306,14430052502),(1307,10551974489564368805902),(1308,262466865186225991416331452422),(1309,139104596893867),(1310,2629947),(1311,309514328670813196232205615135),(1312,995363693812990016),(1313,12483174458),(1314,1121521666105204940),(1315,8412728728488691105946),(1316,2028478672963555933725056765018140),(1317,1044962122311065775),(1318,1121523864993988761),(1319,1139547611231568050),(1320,19647258394216945615552526),(1321,1121530463808848073),(1322,1094498968695120058),(1323,13688047119174080364604),(1324,3514721),(1326,176478126571552),(1327,7708108006276379231926934898696224),(1328,309521584070549411513952895005),(1329,707150362641645626),(1330,3383643),(1331,8782716688776668839248514517295126),(1332,11621863147636018077725),(1333,2580767),(1334,27808651527886044909617183),(1335,193528609906720),(1336,1134987379708313724),(1337,1139536065151606984),(1338,1589806406616612896),(1339,1022612225890252600466699935773),(1340,36574286156372784414244886),(1341,986407080080089238),(1342,36574175444400737622622240),(1343,215421213946507966182341214239),(1344,702604427185627167),(1345,2398346971400487747601),(1346,2810167),(1347,16926990787607296603275286),(1348,16980418780),(1350,3383639),(1351,3088727),(1352,1040455773166362759),(1353,7896026205551691227270),(1354,16308748318),(1355,1139536064883155144),(1356,9150593984536427307062),(1357,1544788004408139807),(1358,3416445),(1359,1121530462063755417),(1360,1117015865104793657),(1361,14315123807345938333762),(1362,16980418748),(1363,925760),(1364,1966144),(1365,1139547611231617208),(1366,986407080079843475),(1367,1035946675981140168),(1368,34758831188952601950732314),(1369,1135043461780512846),(1370,1094504467595583658),(1371,1139543212178546909),(1372,3416411),(1373,12765664863547799822362),(1374,1139547611231748312),(1375,1966314),(1376,1085494517078286505),(1377,1008927827197329564),(1378,123616834470152191827386402),(1379,104576695600647841765384221),(1380,1884207),(1381,15436333086),(1382,15704768542),(1383,1134992872366907451),(1384,12765709898993713274909),(1385,524335),(1386,1425472),(1387,19647110820264355939139598),(1388,1058472916629209118),(1389,133055538454729),(1390,1884224),(1391,1085489020862537884),(1392,37783396492986988307562525),(1393,93696068076206599713513494),(1394,8486340030308973068315),(1395,16108044462),(1396,623996742166823858302160109778),(1397,73148535509391543813988509),(1398,128657894260832),(1399,1135030266030686301),(1400,129206173802669),(1401,138554573168812),(1402,9335151504965135564988),(1403,287236849089221411937397956634),(1404,3383667),(1405,1445719259778662482),(1406,1445719259778662450),(1407,1121523315238314134),(1408,136351858475181),(1409,833263249520951440),(1410,37783211994006760236449824),(1411,37783211921949166198521888),(1413,3039543),(1414,3121463),(1415,1855518784631537696),(1416,1884334),(1417,1441249191900184608),(1418,1080987063387693087),(1419,1917102),(1420,13872496542762679066649),(1421,9298275992726473170974),(1422,8080390061846948790336),(1423,1117021357562339383),(1424,8265127720761850642528),(1425,1441255788969918496),(1426,136349642858551),(1427,1445688469694529562),(1428,86871082909729),(1429,132506990485680),(1430,6863008486290155315225),(1431,309521584070553912365539541018),(1432,9335169527061703000269),(1433,129207784136843),(1434,8892393616199057277072),(1436,42885047607325),(1437,1139543212648317098),(1438,1139543212648267957),(1439,1139544862318485724),(1440,711635265403674654),(1441,13651108582383788974135),(1442,9335079442422691348680),(1443,10551929453568162258958),(1444,819741997224288271),(1445,309519768837001462063827255318),(1446,9335169527061367455956),(1447,139102986403957),(1448,139104060407989),(1449,11585073225236054728730),(1450,66195662330929307807113371),(1451,9298172442926029996188),(1452,616567288468577138173910843565),(1453,1693481561116835896),(1454,15704719384),(1455,1035946125889290383),(1456,1035946125889290374),(1457,684615866930929688),(1458,8412728729038447386839),(1459,702630265642000443),(1460,71032730754029767500349595),(1462,8412710711340798935190),(1463,8560262096448073392192),(1464,139103523512508),(1465,1026944424662982860),(1466,851282596235452572),(1467,8412688193342796292246),(1469,132506386702548),(1470,69823878784448976383066262),(1471,1026944424931451080),(1472,13872496542762007986201),(1473,113643639274792352479641625),(1474,1013430876934234263),(1475,8412728725735952531601),(1476,132506453811412),(1477,9298280542513307254996),(1478,69823878811470572335341713),(1479,123709823721632),(1481,819750800968704143),(1482,119311374540934),(1483,29319845722916825407553568),(1484,8412683683694915035271),(1485,1531950),(1486,1094498968963555482),(1487,1139544861244612796),(1488,136905573990569),(1489,118211594494102),(1490,76473487341701395587473623),(1491,15772262570),(1492,120410617782426),(1493,10551929440923711389721),(1494,1094498968359362743),(1495,1026944424662892697),(1496,309504657042854804172140847118),(1497,15503794342),(1498,1099011915513651410),(1499,1292566082363932698),(1500,1121520016703504534),(1501,139104597278893),(1502,1053963273782313164),(1503,16926990841650492131688462),(1504,11806479192865420607517),(1505,36574286084320138514333728),(1506,9335174031211086225629),(1507,3579064714900315308054),(1508,3579064684661128249366),(1509,3579064684661128249358),(1510,1062978719844114637),(1511,10551803340134145040406),(1512,36574175471427282584993817),(1513,68916704768357243251392650),(1515,29319845736440270149648410),(1516,136351656902713),(1517,1139539913509396685),(1518,12987485177736650776608),(1519,1121523865061089449),(1520,14362001441),(1521,1139547610493149365),(1522,8892389117548709028058),(1523,16175079625),(1524,16926990841650492131721238),(1525,9335137998015148269772),(1526,1040450275608289415),(1527,26599578134303431016497166),(1528,1040449725516537879),(1529,1085494518957400233),(1530,1139544311555875029),(1531,1666456664415027250),(1532,9150634522432981614804),(1533,1085492869622636697),(1534,972895731106177177),(1535,1085496717980688557),(1536,37783175050993312446734415),(1537,226505905635360),(1538,1121530463809020120),(1539,1040450275608092807),(1540,9187573055923462873301),(1541,34760233285634986286137366),(1542,10551929453568162258970),(1543,37782916774041237999468570),(1544,797232803033186448),(1545,12617969311018599497743),(1546,118761685926023),(1547,851282596369686674),(1548,1121523315976634537),(1549,76171514204273961841918163),(1550,1026942225773822109),(1551,1121523315976364201),(1552,1121529913046130869),(1553,8043744298621432561863),(1554,11806461196059701379097),(1555,8486511180284925698087),(1556,1139536064882999453),(1557,8966176093294126874824),(1558,12987070831177367224352),(1559,1292583676697788442),(1560,1121530463808970968),(1561,66496823744058005491163275),(1562,1139547611231781084),(1563,9187523502580377649304),(1564,129758144512218),(1565,1044962122311344342),(1566,1058469622188753101),(1567,1711502556964552764),(1568,1499182),(1569,1058466873409683661),(1570,9298276039463033012434),(1571,9298240006267967611082),(1572,9187514500331140169928),(1573,2150183021712667094620374800023562),(1574,9187514494833447813320),(1575,8929206035155875692742),(1576,65289927079803932852248712),(1577,1121530461929537689),(1578,3514715),(1579,1058466323049701515),(1580,277331515939597768003812868140),(1581,1044962120432017577),(1582,1139544312226996437),(1583,1062978719844090060),(1584,1139544312227045589),(1585,1121521666105114777),(1586,10551893420373096783894),(1587,132506990280809),(1588,76171514204269013838307544),(1589,9335151508814030446797),(1590,623997044361412295409798979800),(1592,15302631641),(1593,1540340479806816278),(1594,284744042757759830836367278102),(1595,1139544860908806301),(1596,76171514204273961842016477),(1597,73450914551760238665187532),(1598,601707171482019217629267410998),(1599,10551893412126692392977),(1600,9298280542513911234761),(1601,2271889873848535090615370587144226),(1602,309512515282083774287235506190),(1604,1139539913106604205),(1605,8929264583050610270409),(1606,1058466873409265803),(1607,9335137998015014060236),(1608,10551803340134145040398),(1609,1585333595798167584),(1610,277331515939561726010775109666),(1611,564566248043512752387610779791),(1612,1085494518957547718),(1613,1085494518957662409),(1614,1058466873409249419),(1615,1139539913106628796),(1616,8412728727934975844506),(1617,138555177189577),(1618,1139543211641249949),(1619,1139539913106366621),(1620,235851754438688),(1621,1094495670428213395),(1622,1089990971155439762),(1623,1044962120431968425),(1624,1670883296013762582),(1625,1121523315305160857),(1626,12618090910408166268950),(1627,5903674262249538740366),(1628,6937123890990246386647276030976070),(1629,309521584070535900715876286496),(1630,12618550336945597931607),(1631,284753715345052483775252078606),(1633,75264561522086766345658570),(1634,626472622208501129055070486728),(1635,1139547609419415733),(1636,9335174031760506552548),(1637,1855536378696704031),(1638,16926990841650492131713038),(1639,1914073277308387342),(1641,9298280542513306992820),(1642,111611974123661),(1644,116009685147786),(1645,131953609793590),(1646,131956831862838),(1647,15704965174),(1648,12214255663),(1649,6715331001493094449206),(1650,1013428126947156118),(1651,12215238710),(1652,4612122915974116933661),(1653,1026919682631098536),(1654,74960116147105199498666038),(1655,1094503917571096746),(1656,131953609588783),(1657,14020088505352482938909),(1658,126456051654710),(1659,15436529718),(1660,819684821210177553),(1661,819740897712545809),(1662,128655074910262),(1663,123615100291544634567647238),(1664,11806479223652350337056),(1665,117269494144196338226946082),(1666,37782289463144991374442527),(1667,1026944424931295389),(1668,122105197422654854925770786),(1669,128658296979510),(1670,10551947455322220896270),(1672,819708462119526425),(1673,9335079442422691332250),(1674,133605831155925),(1675,139102986346675),(1676,1044962122311000233),(1677,819708462119526417),(1678,126035128903319903525101618),(1679,114852565094406981989965883),(1680,309521584070535900715809177632),(1681,57128423418805974448898184),(1682,120960977551507),(1683,1139547609419391129),(1684,1139544860908757149),(1685,1121528813669064921),(1686,5050894460773731803735194545209366),(1687,972895730300936330),(1688,9150670557827942441133),(1689,123158927048848),(1690,1040450275608436886),(1691,19647258443765338347929626),(1692,98416425255046),(1693,1026941125121343642),(1694,8412728726285708402833),(1695,8966135548799832473746),(1696,1094498968963571890),(1697,73450582456316567458594962),(1698,8523413684433464967302),(1699,11806208973588706598929),(1700,1884319),(1701,1040450824424702118),(1702,8412701704141543784598),(1703,601708682971479263127449272524),(1704,66496823753066854013345931),(1705,544759813427198308464242081834),(1706,111829918476942290041921591),(1707,11437499272096421175334),(1708,8892357563211104788625),(1709,128107534688406),(1710,96718677547955175890878481),(1711,12617969311018801094687),(1712,1121528813870399654),(1713,981834200615673881),(1714,837756402579759239),(1715,1058469622188712090),(1716,837756402579128347),(1717,8855274911783164182555),(1718,16107962464),(1719,16107618358),(1720,1085496717980573866),(1721,65288783476248604570755208),(1722,26296202859679909463449614),(1723,810742502202261534),(1724,98967590600768),(1725,9298276039463032791218),(1726,1040455773099180166),(1727,1094503917571063974),(1728,1094503917638443174),(1729,995415378779332754),(1730,1139539913509134509),(1731,1139539913509036205),(1732,8264979100320718872634),(1733,1139543212648366256),(1734,8966153565944704819334),(1735,8634085111984552419361),(1736,1139547611231781052),(1737,9335137994166387318929),(1739,65289927304997658451706002),(1740,125359426797713),(1741,15906709728),(1742,16980484143),(1743,1139540463399272636),(1744,1085496717980590253),(1745,990912328102027403),(1746,15034130576),(1747,66496823744058005826723980),(1748,133605830893749),(1749,11437233557518778810383),(1750,1966127),(1751,132506252378317),(1752,1121528814205984944),(1753,37782510941152621719928854),(1754,1139543208487010334),(1755,10603585566),(1756,3121495),(1757,4464634540575601385504),(1758,128658296782878),(1759,11806208973589243486237),(1760,990912328639144093),(1762,3579082717203525992480),(1763,1139544862318485692),(1764,1139544861982810317),(1765,37783211921949165929889821),(1766,9298140884736309698590),(1767,120406858768467),(1768,1008925627905581208),(1769,1121523315976298665),(1770,1008889889078911009),(1771,4464634531228745654297),(1772,684582329947250705),(1773,16175112368),(1774,14631395466),(1775,9150666051479267508390),(1776,12802603403636021887036),(1777,8707921672960638042284),(1778,73450951463264431780536494),(1779,9187577554025263595719),(1780,114852565094406981922807837),(1781,9298240006267967209642),(1782,846818694760842776950768074774),(1783,1026944420635943057),(1784,9150688575523980214422),(1785,6715326496793754263686),(1786,8117553797862142460051),(1787,8892389116999019921579),(1788,9335169527061702738093),(1789,968361341193633856),(1790,124806650757288),(1791,1026919682631073959),(1792,1135041812513841332),(1793,9298249016208954138736),(1794,9150566931049000927325),(1795,7859263338288086687922),(1796,9150404784419448447030),(1797,1099011914909573335),(1798,1094495120471548039),(1799,990912328102273181),(1800,711637464695160861),(1801,9335169527061367193780),(1802,1044962121572728967),(1803,16711753912),(1804,7932924197298468274200),(1805,1544798451580813362),(1806,1094501713648107550),(1807,1040418382992457758),(1808,11437499272096421175318),(1809,810742502202212376),(1810,1053941280395296874),(1811,9150404794861318774800),(1812,98967590600782),(1813,15705358383),(1814,981870484633411611),(1815,86446239585456102966550542),(1816,75264524642109965081100456),(1817,1302592),(1818,1139547611231748280),(1819,963853886832238615),(1820,1008905284121591904),(1821,711654509138894875),(1822,26297162157915291007500302),(1823,810742502202146832),(1824,8966144560948835467414),(1825,133605361377481),(1826,11437373169657520111647),(1827,1966254),(1828,7969961829223145488518),(1829,1139544311555645621),(1830,11806208974138932191257),(1831,777516413555760094553181634604),(1832,15033172015),(1833,13282160193960348950568),(1834,2398328957001978265617),(1835,837769598330101899),(1836,1121498023584800846),(1837,1116994966062047287),(1838,1062978719373934731),(1839,80273610948655),(1840,9335137998015349203089),(1841,708167595791306957863470358560),(1842,122408351372412926619615298),(1843,123315045737123898500644930),(1844,1058470171944280203),(1845,1585333595798052896),(1846,10847144909444330348550),(1847,73450656238788712510881960),(1848,10847144907794660253719),(1849,56825306493165181198278795),(1850,1666447868389384290),(1851,1288112508703596570),(1852,9187573055923462897889),(1853,1139509673315147823),(1854,8855419025868774957083),(1855,72846045768541808299835537),(1856,86742825904327641916506138),(1857,12482723887),(1858,70126220951324129169359015),(1859,160950341171321142648986877966),(1860,711631420401696798),(1861,284752505349182113926925770781),(1862,19647258443764787920977935),(1863,1121530463808970936),(1864,193528878342176),(1865,1121528813870317752),(1866,8043744286519219970071),(1867,9335137998015349260457),(1868,3579082717203257491488),(1869,9187573052624927580329),(1870,1139543208688459933),(1871,1544764912113598486),(1872,1302607),(1873,76472675437228434505547921),(1874,20771215915288153484462613428554760226),(1875,1103507265045233832),(1876,133606770761902),(1877,8707655931444491026493),(1878,66498483964537087903039633),(1879,66196547657538609962229900),(1880,55617266144289887205113992),(1881,76472675473257231524511897),(1882,986374640459890766),(1883,1139543212647948381),(1884,113643491624268673533354039),(1885,1139536065151049873),(1886,1116992768381034553),(1887,810742502202245148),(1888,1080962878159519856),(1889,15827824379233628250182),(1890,111829881506892948957519927),(1891,9298212975316300472413),(1892,5111711970866114490478215791067284),(1893,9187500967539676381337),(1894,1670852505929695246),(1895,7748470262960195641433),(1896,1026919682966642856),(1897,10551974491763392094230),(1899,711652310518341665),(1900,1116976276981882958),(1901,1139547609419407541),(1902,9298275989428407902297),(1903,1134992874514653262),(1904,8486186877131357364311),(1905,76473450479738993033724076),(1906,9298140900131283918875),(1907,1135030266232520916),(1908,8265123232005697019962),(1909,8043618117555973234715),(1910,76171255918323485374070989),(1911,8855401009271242760281),(1912,7896044216647773003834),(1913,132505379643537),(1914,11585046203638290464813),(1915,16912736380),(1916,8043618171438351753274),(1917,1085492869623128217),(1918,8892357587952867737753),(1919,8486484144393913065499),(1920,138554170458236),(1921,15436873824),(1922,16913318012),(1923,1035907084434268175),(1924,128658297012282),(1925,8486484127351483146333),(1926,12765664862997775466522),(1927,1094495670428688586),(1928,11584825526706189361181),(1929,11585118260681968443421),(1931,1139543212648112304),(1932,6641602578036832870431),(1933,9150666047630171045977),(1934,981871590654828571),(1935,1585320401054195729),(1936,9298240006262598221958),(1937,86871619936289),(1938,837753100084658209),(1939,1139544310817661106),(1940,56825306493165181198278796),(1941,123155906150433),(1942,1139531116342124698),(1943,1035914782559707169),(1944,5829828728713110102049),(1945,9335169515515353694236),(1946,15705358519),(1947,15436562490),(1948,10201391128),(1949,626472622208528154501192302766),(1950,74962367019223544285446278),(1951,27506087995559712257204238),(1953,1499239),(1954,76473450479738993235148974),(1955,47153494035810483368894497),(1956,76473745654651475627057297),(1957,16644882552),(1958,15436824666),(1959,684590028676145183),(1960,1094498968694874259),(1961,1053963273782313099),(1962,65289853522512868277403784),(1963,9298280542513844027536),(1964,8560329700476840386743),(1965,8892371093803612315831),(1966,990912328639283339),(1967,8855419042361449373723),(1968,1094503367077224661),(1969,702640711069343769),(1970,309521584070553915114385768480),(1971,309521584070553915114117136413),(1972,131953878229050),(1973,16107651130),(1974,1013430876934234265),(1975,15705260122),(1976,616566985868164852638689968280),(1977,73450877644759643230740680),(1978,1302574),(1979,71335294236807155785498762),(1980,1966263),(1981,309512818472836928721450778650),(1982,15704997946),(1983,1558366973212639306),(1984,981871586695659553),(1985,118761685377159),(1986,16913350780),(1987,138554572243023),(1988,16913399932),(1989,15704752156),(1990,1139547609688113333),(1991,76473487400249840480256169),(1992,9297807599670978142223),(1993,1008926173902356513),(1994,136355548954703),(1995,11879669806),(1996,1053965465220816927),(1997,1053965468711075873),(1998,1053965463408877599),(1999,123154966626337),(2000,131956428505167),(2001,132503030800430),(2002,9187577559523090268385),(2003,1917087),(2004,1085492869623160989),(2005,9187564043226314383574),(2006,55312968343251016309014559),(2007,121510666264714),(2008,8855274888140710928435),(2009,284753715308032908034016804895),(2010,819738700904136727),(2011,9335169527061703041229),(2012,1139534415279661201),(2013,1139534415279677597),(2014,9187577559522083528914),(2015,119860459298963),(2016,9335174030110903509208),(2017,4949452703104951727475511396483206),(2018,128658297323616),(2019,96722330548270654896406560),(2020,123314123386405015691821122),(2021,277331515939638287204440408098),(2022,10588994080701652656157),(2023,284752808613717738307371589654),(2024,284752808613717738307371589657),(2025,299616249334424700353090347033),(2026,76473745654670720771915854),(2027,1000285777286429109445917474850)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39e24afc7331b31 0x1a3474749738446 0x148c35d437186e2 0x2e24294498586ee) (w 0x3a3c74984c70852 0x3e426c44c79bb6 0x2a3426d452989ee 0x269e62a8532932b)) (q (w 0x21f24dacfcd179d 0x2e0441849c39e9e 0x27a43ac83df126e 0x2bd24e4c7130e1e) (w 0x166a4f6c3f70d2a 0x12446894a5b89ea 0x170c1494a8b87ee 0x7c42b685a88527))) (q (q (w 0x2cde79682a69613 0x215443c81c31015 0x74c4cc4b6b8332 0xfec6d74b799272) (w 0x211609388449703 0x1f25c8c5751661 0x7ac6a8407d85d2 0x27b61ff89ec97ab)) (q (w 0x1032635c3fd18d5 0x72c32c440d87ea 0x31be6ed8c708cb3 0x31a2545c3ff1515) (w 0x2a946cf4c698e66 0x321e5ed8eec954b 0x312a2c0c3f70b01 0x7144b54c4b83fe)))) (q (q (q (w 0x320e2dc8c8292d7 0x146a660c3671fa5 0x7cc132451b8a46 0xcd619a8fc284cb) (w 0x34f2063c3e9018d 0x134c65c4cd183d6 0x12be1fb84ae9973 0x103266bc5bf1f1d)) (q (w 0x8845ac440d87f2 0xa16287828496b3 0x2e92257c3fb095d 0x277c0d845a38b46) (w 0x383203fc07f0596 0x148c58449df8a2e 0x2e9627a85a09613 0x343e1de83b91bf9))) (q (q (w 0x13825a0cb4110e9 0x55c42f4d3d8cd6 0x12f45f58bbc9aa3 0x2a265448b8908de) (w 0x20de4408837111d 0x22426cace2d1dd5 0x298c4294d9f9f22 0x14bc2a685610a8e)) (q (w 0x298e79289108ac3 0x27fa379c68b0de5 0x3cbc4c74daf82a2 0x5841e589189b87) (w 0xd43218f6f13fe 0x3a744324e798c96 0x3e6473c8ec70aaa 0x2afc325803505be))))) (q (q (q (q (w 0x39e631a86431ede 0x30e276ac5551b5d 0x1540d24eeb8c4e 0x67a02ac1850302) (w 0x58448541819d92 0x9e2764c87d12a2 0xc3c33d4e579cae 0x1640c24eed8942)) (q (w 0x1c005809a80b3 0x61618d85e28137 0x24da18dcb151115 0x2d0444743d987b2) (w 0x396e72d88e88bc7 0x23fc49983651389 0x3c967758c8e9e2b 0x24dc4188bd11265))) (q (q (w 0x11fa5e8c92b125e 0x197431886050842 0x33414e8c349e83 0x3d3e1b284a8853b) (w 0x258a7c7c9f318a1 0x2344ae4f918aa6 0x43406e4f999116 0x214c1da89209f87)) (q (w 0x1a446944acf959e 0x14c02c81a29f9b 0x15602a819e80a7 0x1b5202ccf9112a1) (w 0x1084200868f0722 0xa4c30f4f9189c2 0x5dc58e42938c2a 0xeb417c89ca8c3f)))) (q (q (q (w 0x221a4e5c38b071e 0x204a443c8fb0206 0x77442f892b03b6 0x1a6222806883bb) (w 0x139258ec51f0d75 0x2b3c4834fd38a2e 0x18b45788d909fb3 0x1a34610861c9fb7)) (q (w 0x344105867a8d1b 0x111427285451a72 0x34e6787849d182a 0x7be01d81ef0281) (w 0x1b927eec68d0525 0x92436383210512 0x312a190c3e107be 0xe241c3804f04fa))) (q (q (w 0x47e08f8e189fbf 0x30a420086310dad 0xb741708d769c33 0x29262288a489fc3) (w 0xda386c4770e19 0x12ba7f1c0970076 0x2dcc7f2cd9908f6 0xebc2f24fe788e2)) (q (w 0x212c0e08bc08bcb 0x2f7c6bb4fe990f2 0xdc42f4897318e2 0x31024b9c88513f6) (w 0x31e444589fb8c7e 0x25ce4428a7312e6 0x21e4413836d1fd1 0xd41658a6097bf)))))) (q (q (q (q (q (w 0x2e341e781bf0ffe 0x45e43c8885022e 0x181c113876505fd 0x14cc2988663018a) (w 0x2204243883706b6 0x45c43f40c5911e 0x171c4408369018a 0x1fb457c8a650676)) (q (w 0x21e41da888f0eaa 0x66423d888a818b 0x1aac1ee83df0caa 0x27a45ef80c5022f) (w 0x1d543fb87f30ec6 0x212c43c83b51636 0x27f2062c88f1122 0x3144468e1d079e))) (q (q (w 0x2dfc5398d0712e6 0x2b32062c54d110a 0xbe457040a38146 0x2c6c08b88788333) (w 0x27a43fb87631a0e 0x153444687550fe6 0x26bc0518c79111e 0x45e4428a731122)) (q (w 0x45a17fc4871bad 0x26bc63c85e31c22 0x29cc44880c50146 0x2b2c4428d071096) (w 0x3161e58f088147 0x15ec4d88b7b191d 0x14d208bc56d0afe 0x45c4e943b58f2a)))) (q (q (q (w 0x10ac46f8426822f 0x5021eec2230436 0x38a2197c147065e 0x214a299ce250c86) (w 0x29ca32ac1511c76 0x21845394765925a 0x28c3b281c50b06 0x38b432a890e8f2b)) (q (w 0x20de61781ae8cab 0x216243fc6891741 0x358c41c48859672 0x23ac0e78806911b) (w 0x25ce1718e9691bf 0x24a44c38a031071 0x2d1c428496592ca 0x7144334a039a1a))) (q (q (w 0x2e045b94a619116 0x270e4e1892495c3 0x265a59cc70f1995 0x77c42388211d76) (w 0x26ae4d581d703b6 0x32025bdc0071b19 0x18b44714b8d8cbe 0x2f7e22f8db091c7)) (q (w 0x220c495896b1221 0xcb44444c2f90be 0x334555887f0e66 0x22262d780d68e67) (w 0x2c9e1d58b271b7d 0x3206249850b09c9 0x102c2178d2f01e5 0x34547244ccb8b5e))))) (q (q (q (q (w 0x12ca697c4931006 0x107c77544b38b0a 0x36e06d86b89ac7 0x220a6c6c1d710bd) (w 0x2faa708c8f51416 0xf2c4834e1d9722 0x39263d6859e9c5b 0x3d43a48e211c59)) (q (w 0x23ac49b85011c92 0x20c42ca884517b2 0x2114280859e9c5b 0x36ac51b48458b2a) (w 0x21143d687190e92 0x20c407a8e2d006a 0x21165ec88eb126e 0x227a51bc3d31451))) (q (q (w 0x2dfa6d5c10d022a 0xa743994e2d88ee 0x18945e68c8e8e67 0x36c41298e30979b) (w 0x98c21942539ac2 0x20740e7888a84c7 0x237c43a44339266 0x202c5fd8dd891bf)) (q (w 0x205c5fd4dd9925a 0x37640e581cf0ff6 0x376633f8d54902f 0xbf617e842f0801) (w 0x11fc699845d0a81 0x6f27f4ce43093a 0x6827f5c095021e 0x2c03680eb0666)))) (q (q (q (w 0x121c0b0853681d7 0x3fb625e81408667 0x2b5a7f7c2a313ad 0x27644f14ff181ee) (w 0xb147554ff38952 0x3ac2755c3e307be 0x130c7f6436f86de 0x3dde5788f769d63)) (q (w 0x3fb636a8bbb0789 0x21627fac63d10b1 0x58c1664ff78c8e 0xe563298394859b) (w 0x16d660b85b50ced 0x194e0b380910379 0x3fe66a284df1a7d 0x10042108d3d1935))) (q (q (w 0x2f7c52288bb1862 0x37f46b04d3d9bb6 0x124c5574ffb9bfe 0x143c5c484751ffb) (w 0xfdc2848ffc9fff 0xfc61f88aae9ffb 0x24ca329c1eb0ca5 0x2abe1ae87630952)) (q (w 0x13826f3cde709c1 0x1bce52284010de6 0x400627085cf1035 0x19dc2e780d309d5) (w 0x173c77650038ce6 0x400c35884e12002 0x3b86770898ea003 0x23d441d8a01132d))))))) (q (q (q (q (q (q (w 0x6bc03d83389403 0x2cf445350038366 0x2ec47250058a9a 0xaf61e582bca00f) (w 0x3bf623a8b7f1df9 0x1b5a804c0bb0089 0x3c2805c3bd0c66 0x29ac64840f1857a)) (q (w 0x1b3c59f42bd9e26 0x3ade75b859ca01b 0x1bda807cf170b21 0xe9480750118bd2) (w 0x40560b188d4a027 0x32ba80bc0811909 0x15bc2d4425d84ba 0x23361e788cc995f))) (q (q (w 0x233280cc1c918fd 0x19c41e3501b95a6 0x407e0ab8854a03b 0x20d4810c63d1085) (w 0x409641e8b892047 0x4092813c3cb105d 0x12743df50258a0e 0x1b5a3dfc0f10cfa)) (q (w 0x3ce441f43998732 0x3d0e7a1883e9e73 0x6fc3b18bc11061 0x132c25f8676a053) (w 0x40b61e78bd8a057 0x6fc33f88311b96 0x212442380f10ab2 0x372c325882a9b97)))) (q (q (q (w 0x40b480b4dcb906a 0x192c01a83cb105e 0x20940f68831104e 0x1fec41a81bf1b96) (w 0x2f3a6e5c84908f6 0x1c64466811f03b6 0x37a40cc87f7105a 0x192c01a902701de)) (q (w 0x15f425f882509ca 0x20d44238dcb11ca 0x1fec41e8b89204a 0x47e42480f108f6) (w 0x15648148b630f35 0x39545cd882e8f37 0x7b44188827202e 0x1fec41a879b104a))) (q (q (w 0x16a40df884908f6 0x19f45dc80ef204a 0x30c46368c1b06ba 0x3ce441e811f1d26) (w 0xb04414411fa04a 0x12442728c151eba 0x409408f883916fe 0x11bc23a883d1712)) (q (w 0x2e147768d96823f 0x16bc52a8bad0ff2 0x47c24984e516ba 0x409441e8f391712) (w 0x1e6e2b680b2823f 0x3e4406983550621 0x3c9c2498d1709ca 0xd563cd8b8908de))))) (q (q (q (q (w 0x1e6e812883d023e 0x2cf459f81b91be1 0x388a0dcc6431082 0x210459e8ca712e6) (w 0x7ec3258643006a 0x29cc5c482350372 0x47c282852f1916 0x3ce441a879b107a)) (q (w 0x20a20dcc09d204a 0x3d742728c1501a2 0x2e2423784911516 0x47c812883d0ada) (w 0x1fec0dc8838823f 0x20d208fc11f08f6 0x390c5bf41b98c7a 0x20962c185a88f37))) (q (q (w 0xe2a08fc11f2045 0x1e6c05948299896 0x16bc20f8c7a8f37 0x14145f58b5c96c7) (w 0x20d2295c83d0a56 0x20ae1e9882b0c96 0x100c5c2cd7f01e1 0x35fe2a98f7a975b)) (q (w 0x365e2a785511545 0x20ae41d882b1dad 0x3c2075c0eb17a9 0xa941c34397872e) (w 0x3c2152c2f91aae 0xbf469c4d419a82 0x3b5e41588309b97 0x23ba28cc51901e1)))) (q (q (q (w 0x2582793c8070102 0x254a7bdc8210102 0x405e43e8f919796 0x263c4c985df1401) (w 0x23922efc997184e 0x1412134c50504d2 0x14124c7c56d1512 0x3d408f4a019df6)) (q (w 0x17162e28ea69513 0x3c2613c56d0a89 0x2cac552467b8cf6 0x3a9e7b980f0954b) (w 0x8a742ce850bad 0x3b347624efb8206 0x3c2766c10302c2 0x2a2471b4a4f949e))) (q (q (w 0x25a64b489b69513 0x24ca5bdcb7b01e1 0xa9c5b58aa708f6 0x7147fa8a60954f) (w 0x5227b9c9af1552 0x2a04492426184c2 0x11d4051809e9503 0xa9c23d8f72a04b)) (q (w 0x304c5a3502796d6 0x1eb43d18719151a 0x2a743004c138206 0x341448546019572) (w 0x3416325896312a2 0x3ed607c882b1f69 0xb741708f191fc1 0x20640e7892e9e33)))))) (q (q (q (q (q (w 0x1ffc0e587fa9fc3 0x7840e788268ff7 0x119c71e41e18ff6 0x16bc5f28c2a8ff7) (w 0x38f67fa88668fff 0xe2254aca9501e1 0x2ed2814c161075a 0x3f7a349cae90d26)) (q (w 0x3f7e12482f906be 0x2ce40d9846b178d 0x2f1e07b84f71673 0x3c2816c74518fd) (w 0x16bc3464ab5956a 0x2acc02c85a08d1b 0x1fbe3f7888ea05f 0x3c224ec49d01e1))) (q (q (w 0xc1c0784305860a 0xc2618480f0860f 0x3c2348c69101e1 0x19cc07846758cea) (w 0x19de33b80f08ce7 0x1a7a2d7c5af01e1 0x197c350469f8cbe 0x28ae51580f08d43)) (q (w 0x3c22d6c65f0b59 0x197c255466b8cd6 0x1a2634480f08957 0x3c2347c68f01e1) (w 0x125c07844938926 0x126e24d80f0892f 0x3c2252c65f0949 0x128407844a38946)))) (q (q (q (w 0xc5e32f83168943 0x3c2189c65f0625 0xc3c078468b8d16 0xc3618680f0861f) (w 0x16ca3d7c65f0f5d 0x197c3ef45b38cbe 0x2e2e32f8b8a8fbf 0x3c25cecb9d01e1)) (q (w 0x30d40784c45988a 0x318663080f0986b 0x2d32574cae901e1 0x197c6274b4d8cbe) (w 0x22ee45d80f0989f 0x3c2604cc0901e1 0x139c0784bf597ea 0x27c64f880f089cf))) (q (q (w 0x3c22cbc59701e1 0x1fe4078424f849e 0x200e40180f08ff3 0x31b262ecc5d01e1) (w 0xd3c0784c6d8cbe 0x27be4f780f0869f 0x3c2645c65f1915 0x197c22449cf939e)) (q (w 0x1a0e34180f08893 0x328a382c65f0e09 0x197c56d4ca38cbe 0x224e44980f095b7) (w 0x33123b4c65f0ed1 0x197c5984cc58cbe 0x283e50780f09663 0x330a68acd1501e1))))) (q (q (q (q (w 0x19e40784cc38cbe 0x32ae65580f08cf3 0x3c26a1cd4301e1 0x1f8c078461d8c3a) (w 0x31f663e80f08fc7 0x1b32634c65f18d1 0x31ec07846cd8cbe 0x1a7632f869c98f7)) (q (w 0x3c244ec65f1139 0x36a407843498692 0x10be21780f09b53 0x3c26bdcd7b01e1) (w 0x30ac07846a38d46 0x383670680f09857 0x37e2705ce0b01e1 0x197c7014df98cbe))) (q (q (w 0x36466c880f09c07 0x384a52aca5501e1 0x38d40784e138cbe 0x201640280f09c6b) (w 0x3c269fcd3f01e1 0x32c078405f80be 0x390e72180f08197 0x3c2720ce4101e1)) (q (w 0x3340784e4b9c96 0x2aae55580f0819b 0x3c26f2cde501e1 0x3084078466d8cda) (w 0xfbe1f780f09843 0x3c2677ccef01e1 0x3aa40784e9b9d36 0x37c632f8df09d53)))) (q (q (q (w 0x321a5dacbb501e1 0x3d440784c878cbe 0x2ae05580f09ea3 0x3cea7abc65f1ead) (w 0x197c5c84f3b8cbe 0x3cf679e80f09723 0x3c22d1c65f0b45 0x2cc07840d781ae)) (q (w 0x206e40d80f08167 0x3c27b0cf6101e1 0x29dc0784f0f9e1e 0x353e6a780f094ef) (w 0x2aca337c66f01e1 0x197c60d4ab38cbe 0x2d6632f8b589837 0x3c27dbc65f1f6d))) (q (q (w 0x2af40784e6f9cde 0x2f165e280f0957b 0x380237ec6fd01e1 0x36040784e018cbe) (w 0x335e32f8cd69b03 0x334a1b8c37101e1 0x11340784cd38cbe 0x32b632f8cac889b)) (q (w 0x3c228dc65f0a35 0x197c48049df93be 0xa7614e80f09203 0x3c27edcfdb01e1) (w 0x3f340784d399a72 0x272e32f89ca9f9b 0x3c243fc87f01e1 0x3bb4078406980d2)))))))) (q (q (q (q (q (q (q (w 0x3f767ee80f09ddb 0x3c2259c4b301e1 0x197c63c4ccb9996 0x222644480f098f3) (w 0x3c217ec2fd01e1 0x1bcc07845b58b6a 0x3fe67fc80f08de7 0x3c27ffcfff01e1)) (q (w 0x34bc07847338e66 0x163e2c780f09a5f 0x3c2640cc8101e1 0x34f40784fe99fd2) (w 0x36e06d80f09a7b 0x38727fecffd01e1 0x40040784e1d8cbe 0x2bae32f8aeaa003))) (q (q (w 0x3c22afc55f01e1 0xd54078502ba056 0x1e6e3cd80f086ab 0x3c25b1cb6301e1) (w 0x10f40784dcb9b96 0x1ffe3ff80f0887b 0x3c2349c69301e1 0x197c81740f18d1a)) (q (w 0x1a36713880a8cbf 0x246a713ce2d013d 0x381c6ff4e2d9342 0x3d9a1ffc4ab07fe) (w 0x17a44d84e0786ca 0x15642f24f67957e 0xb7400645e582ae 0x29a43f442dd85c2)))) (q (q (q (w 0x1d640c18e2085c3 0x1a6a534cf7d0fd3 0x89436b86d50c62 0x20ae0f2882a8d37) (w 0x1c12817c1d711d5 0x40c61fd843f0aea 0x1c12819cebb100d 0x1b0a81ac541097a)) (q (w 0x292633f87551492 0x1bae36182890dd5 0x160c817d02f10a1 0x40de4168d1111ea) (w 0x77c0ed903311e9 0x40dc819c8eb11f2 0x160c68d88f4a06f 0x33c268dd03710a2))) (q (q (w 0x23e41e988c91b26 0x40e621c88ea99e3 0x160c68d880719e2 0x40e2678d03710a2) (w 0x226268dc8f91d76 0x24404a8ce31b4e 0x181466d40a7814e 0x23e481bc0e911de)) (q (w 0x1e3412c813ea077 0x2f541e083c30222 0x29c05b903b034a 0x64c5b881eea07b) (w 0x4440de8ce3031e 0x23e4053903d00da 0x3a8c759878c814f 0x29c01d803d19c6))))) (q (q (q (q (w 0x29e67881bf1a36 0x29e053903310a1 0x2dc6053902f1059 0x79447a810b1f71) (w 0x2dc4053882d11d6 0x2dc60e588ea814f 0x3eea46fc0a711bd 0x23ac0f388f50216)) (q (w 0x33ec053880711be 0x336a053c0a7100e 0x76c40388ef08f6 0x214447581df11ea) (w 0x10e45ea811091bf 0x52409f8c7111d6 0x40dc46f81bf11f2 0x33c646f88f91bde))) (q (q (w 0xbb2013c0271131 0x2262176c0b70c0a 0x504071818f1fd6 0x1b408581bf0222) (w 0x3a46cc4cfb91be 0x33ec6f784389a37 0x33ee46f88f911d6 0x9640b78027016d)) (q (w 0x344196878d078e 0x15f4580819d034a 0x29c0df88f90e1a 0xa541e3402791be) (w 0xf340f48f2902df 0x4440488167016e 0x29c0df80270872 0x4cc67d810b11be)))) (q (q (q (w 0x366421c402799e2 0x23ac01388f90222 0x7a40498ce683d3 0x3ca414a82ec83d3) (w 0x10e40878ce307a6 0x9c0f480b71b32 0x6fc47c813311d6 0x9e67d8cf111be)) (q (w 0x6fc013903b0281 0x2a4013c8df0216 0x4ce196837e8153 0x7a647c8def11bd) (w 0x19dc2da868b0ef1 0x32d2176cc1711f2 0x240c67687551b72 0x360c17686cd0d72))) (q (q (w 0x2f542a68c1d11e6 0x44c08881090046 0x3bc09c81370262 0x23ac21c8ce3037a) (w 0x6fc47c83a5076e 0xfc46f80a7120a 0x2a4013803d0076 0x442053c1e911ea)) (q (w 0x338c0de81311ce6 0x9c01d88df037e 0x7a481c80a70152 0x23d45fd8d6e814f) (w 0x237c47c88eb03ce 0x502053c0a7100e 0x2a60388baf1a36 0x20b2088ccf9100d)))))) (q (q (q (q (q (w 0x44209cc0a716e2 0x23e409c887519a2 0x42c053882d11be 0x44468888f48223) (w 0x3f92053c0a7105a 0x22fa088c8f90216 0x39545cd4139814e 0x15f45c48d6e83d3)) (q (w 0x42c0f688f90b52 0xd74254890485db 0xede0538e93046a 0xb141ef90131209) (w 0xedc4b38bd90272 0x4e647580a711f2 0x28940778a7b11e5 0x4e43ac870f18fe))) (q (q (w 0x29c1e58b8911d2 0x190c47e8cf70216 0x3c9c403864b1192 0x2fec17688750222) (w 0x23e4477863d11fe 0x4e41e588e8876f 0x23f467b810b1712 0x2fec32588c90c86)) (q (w 0x1d6447c863d11fe 0xedc25c8c7f0e1e 0x201c05388f917f6 0x23bc31e88ff0222) (w 0x16a2088c2ed10ea 0x1b5a09cc1f50a22 0x1c82176c3bf08be 0x10fc70743b78796)))) (q (q (q (w 0x3dbc2aa8f8a8873 0x364414a86ce8afb 0xd9456a45b5853a 0x229472881dd174a) (w 0x1b4c33e8e430046 0xb9c16f8295006a 0x1534319833b1656 0x88c54b856d0af2)) (q (w 0x1de614a85fa8d9f 0x20b631986cf0dae 0x8c31a8dbb0ed5 0x34cc2ee81dd1e1e) (w 0x2cac32e86051712 0xa4433e882d156a 0x1b5c6528bbb052a 0x3174111833b0d9e))) (q (q (w 0x18cc11185b50c66 0xd4325825a8b6b 0x2a5c59582df18e2 0x1522367c6330446) (w 0x2cec4d845498296 0x1b5c33882910b66 0x1b3e2da86330d9e 0x16d436787791bf1)) (q (w 0x263c1e982a6905b 0x13045de48bf837e 0x88c54b8bbb169a 0xa543198b2b1722) (w 0x23262da86cf1bf2 0x2d1c0a28bd91391 0x846b28a930046 0x344c2708db500ea))))) (q (q (q (q (w 0xdfc45f83d30586 0xe9410d833b0442 0x173c70e83c3077a 0x197414886170ba2) (w 0x100426084cf0cfa 0x18cc8068b2b1722 0xa5411188c9105a 0x862da86cf1bf2)) (q (w 0x1b3c6fc83bd07a9 0x1d62da833b0042 0x2f0c3ac8247123d 0x50c39f8ad51d56) (w 0x52c0db81bb131e 0x8841bf80751a26 0xef41d2821b0676 0x19f41488e1d0536))) (q (q (w 0x2e4420084c1099e 0x2324319900d1656 0x1b3c6fc82950446 0x1d2a03ac0210b6a) (w 0xcec0dbc0350c96 0x91e325834c8377 0x6ec03a81bf131e 0x1304010803509c2)) (q (w 0x38742e7900d0802 0x2cac32e88c90c2e 0xf0c14a8291105a 0x16d43678b911bf2) (w 0x3882010c6330446 0x3dbc7be8d551616 0xdfc011814301de 0x1d610d833b0442)))) (q (q (q (w 0x1e3c3ee8cb512c9 0x3ed471087470306 0x6fc03a8a630e7e 0x2c5a03ac33b0046) (w 0xf0c4be41bb85be 0x14140108074869b 0x2d3203ac1bf0446 0xfdc3198df9069a)) (q (w 0x7721bfc021069b 0x1a7c200830b08e6 0x16d631982230442 0x1b3e49b89ab10d5) (w 0xc2c416cfa7054d 0xdfc2da84cf0617 0x88c282863300ea 0x18cc1854075837e))) (q (q (w 0x19f40df82230a0a 0x88c282834d00ea 0x37e203ac1bf0042 0x88c638430b8786) (w 0xdfe5c48bf8869b 0x2ebc3f08f630a55 0xdfc1fd882d08f6 0xd3436d82950cba)) (q (w 0x88403a87df0616 0x1d60df86330446 0xd3611083bd1c25 0x14141bfc2470069) (w 0x1f2c2e88beb0586 0x362c2fd8617174e 0xf0c14a829115e2 0x8411180751bf2))))))) (q (q (q (q (q (q (w 0x1d6319834d037e 0xa9c1bfc3d306fd 0x16d616f88d68a57 0x1b6e3198aa51f3e) (w 0x88c36d86cb1cfd 0x1b4c34786d70042 0x100236dc0750c66 0x2e2436d47cb8afe)) (q (w 0x18cc11186d30d1e 0x31845c446db80ea 0x91c416c6330446 0xf0c81383d3006a) (w 0x14aa03ac0750db6 0x6fc11182690786 0x37e405986d68a57 0x8403a852b0c66))) (q (q (w 0x1d41e981b680eb 0x403c3f041b78676 0x28a42f182e703a6 0xcec03a8aa10446) (w 0x88c5928a01036e 0x38ca0dbc075037e 0x280436782a706ca 0x2c941e181bf0446)) (q (w 0xdfa03ac1b700ea 0x2adc02241b78786 0x6dc153452b837e 0x1d411183c30a56) (w 0x403c6d889b0836f 0x88c0ee82e70bc7 0x1b3e3198075036e 0x3dd236dc4791e91)))) (q (q (q (w 0x329c6c786458c8a 0x178a45fc6db1452 0x161c631825b0b6a 0x79476b85b5917e) (w 0x1b3c0db86330446 0xb7c56a48bf80ea 0x6dc45f82230bc6 0x37522f1c0750c66)) (q (w 0x1b6c2f1892b0b6a 0x18cc0db82230d9e 0x88c03a852b00ea 0x36c416f8e3080eb) (w 0x16b44d881b78436 0x18cc6c8833b194e 0x2f344d8452b8786 0xf0c3198d910b66))) (q (q (w 0x8fc0028ddc8b6b 0xb7c2d68bb30532 0x16d46d881b71852 0x84111821b0676) (w 0x14ac1e186331b22 0x14ae2108c988533 0xd214cc2990615 0x6ec74e430b85be)) (q (w 0xd455a8ac88377 0x6ec80782df1da2 0xa64111821b0442 0x5120ddc6330786) (w 0x355c43b414584c6 0xeac12842639c8a 0x24c448c81570fe2 0x27f214cc98110ca))))) (q (q (q (q (w 0x38ac5cd45b585be 0x3122f1c9171b0a 0x178c32480351b42 0x36844d840c58b66) (w 0x3d9a2f1c649006a 0xf6c4db865d0bfe 0xd7c1b08365058a 0x1f3c3ac87f107c2)) (q (w 0xeac5a9874f140a 0x218c49788b11336 0x9ec35f85e31dfe 0x840dd80750c66) (w 0x31606282f90b66 0x1b5a2f1d01f1251 0x19c42d6859115be 0x16463198223036e))) (q (q (w 0x153455b859d1221 0x2964355867d0da2 0xf7c3ae876113d2 0x177448f8e5b120e) (w 0x35444bc46cf8cba 0x29645a9859d0db7 0x22fe3ac8761140a 0x21542ce8157050d)) (q (w 0x22fc1ef8fc71252 0xd940ab8986850f 0x1bc45a985e31022 0xa1c550859d0f5a) (w 0x1b3c2a68ab70676 0xd346fc83a5052a 0x31401081bb0b22 0xcec111863300ea)))) (q (q (q (w 0xa1e4f586aa82af 0x22fe3a58961124a 0xe847bd868d0d55 0x1d3c38b89e91c5e) (w 0x36d478e8b530ea6 0x22fc325803507a6 0x1b3c32e85dd08f6 0xd346fc83a5052a)) (q (w 0x31401081bb0b22 0xcec111863300ea 0x1a360ab8bbb0cfa 0x323c3a785ab103d) (w 0x36d478e8e7916a6 0xbe4325803507a6 0x37e41d282950d9e 0x18cc1118075069a))) (q (q (w 0x6ec06285911662 0x2eec33e833b0042 0x19f445f868d02ae 0x19742ee81571776) (w 0x16446fc83a5052a 0x84319833b018a 0xa1a062c1bb00ea 0x191c12d415786ca)) (q (w 0x1f82143c29d18de 0x177403a876b02ae 0x2a941488ab50cba 0xd3606286330bf6) (w 0x40ac7ed8fbf0621 0x117406d858b0b62 0x36c414e868918e2 0x88c110833b069a)))))) (q (q (q (q (q (w 0x3140dd80210c66 0x132c56140db8702 0x6ec010829d8da6 0x18cc06d82950dae) (w 0xa54633815681b7 0x18cc80586d7123e 0x16d4633434d80ea 0x164648f891902ae)) (q (w 0x18cc2c883bd0539 0xd340dd80750042 0x2ed43bc459181b6 0x162c34784bf1b8e) (w 0x841a6859108ba 0xd3606d80c50376 0x241c1de829d0dad 0x6ec0108633069a))) (q (q (w 0xa1c48b429d81b6 0xd3633883bd052a 0x18cc06d829d1b22 0x396c6e240db818a) (w 0xef44838911069a 0xe2475c85e2853b 0x1e9c3b586f113d2 0x153414e859d0f5a)) (q (w 0x12fc33b82ef00ea 0x28ec55a865d0bba 0x162c2fd80b30046 0x11c14a81bb08ba) (w 0x19f401086330da2 0xd3619d80c501b6 0x1b6c70886451321 0x2cc011834d1542)))) (q (q (q (w 0x19dc17785fb156a 0x28ec22e858b097e 0x6ec010829d052a 0x11c31986d10a9a) (w 0x1d406280db0cfa 0xd74555434d8676 0x29dc3ac8c711f8e 0xa74111897910be)) (q (w 0xef431986d10a9a 0x29dc60143bd808e 0xef4143886312fe 0xa5414e834d0ce2) (w 0x19f436880470a9a 0x84319833b01b6 0x11e06281bb00ea 0x11a03ac2231711))) (q (q (w 0x1d2023c0c5105a 0xe9436b86d30996 0x132c5618633008e 0x11c1d286d70da6) (w 0x11e31980210376 0x1d61a18e710681 0x3cac062cf9d1599 0x28a4381860481b7)) (q (w 0xa1e15385850377 0x175a14ec4231a95 0x16ac2e5892f0bde 0x8a44968c0b0802) (w 0xd8c4468bd90256 0xbe419d8e21068e 0x22f40f28dec8257 0x14c42338952869b))))) (q (q (q (q (w 0x13dc4bc848709b6 0x1d1c3c78c55069a 0x2f8419d8fb50256 0x4ac1e880a68257) (w 0x15e42c38ed714c6 0x160c434854d0b0a 0x4ac1e688688257 0x38cc434412b8b06)) (q (w 0x2b6c200434d8b06 0x3b5c1a681e5131a 0x16142bc85870256 0x7946c6412b8b06) (w 0xd340ec892a869b 0x11dc40541d99dae 0x2154418876503aa 0x21821a6c12b03b2))) (q (q (w 0x7646cc883d03ae 0x7642bd834d0e52 0x76c75f412b8256 0x391a1a6cd791c7e) (w 0x1f2c23a83bd87a6 0x15ec1a6821f08cf 0x894233434d83ba 0xd360ee834d0af6)) (q (w 0x15ec1a6822308cd 0x1e521a6cb6b03ba 0xd36153834d08ee 0x2a5a233cc27166d) (w 0x390227bc8f91c86 0x350c6a080d701a6 0x10641cc8ba881af 0x143c5b98c450ad6)))) (q (q (q (w 0xe6668a8d41093a 0x353c44c8c571a15 0x12745d48a451c1a 0x23e406b8d41061e) (w 0x5cc22e8592861f 0x35c24e8c45061e 0x10663fc859511f2 0x1eb45b687191ced)) (q (w 0x23d420c859b0aea 0x21d470684ed0732 0x29c0be817918fa 0x153447c80d7093a) (w 0xc3c27b8c4482f3 0x5e2187c49d0ff2 0x38320bcc30f0296 0x15140be8c7d0216))) (q (q (w 0x127447c80d702f2 0x5e42d78cf482f3 0x5e64778cfd11de 0x10020bec0a70b3d) (w 0x107c3128c5d0a56 0xfdc615430f8b5e 0xc3c3548c450bba 0x13542418bb50cfa)) (q (w 0x1e8c3d38a8d13d2 0x40444818a9902fa 0x5e401188f90b5e 0xd74254417d8b2a) (w 0x23fc0be8cf48733 0x10a4529417d8c7a 0x32e31280cb0d12 0xc3c06585fb017d))))))))) (q (q (q (q (q (q (q (q (w 0x2fe312856d0dae 0x2fc4828a2d1e25 0xb543a687591b7e 0x1c4438782c505a2) (w 0x3c9c47583a112d6 0x29c47b8e27100e 0x3f40d384b911f2 0x21440a781790046)) (q (w 0x23d466d88e90222 0x36846a240bf82fa 0x2ed469f85c5000e 0x17ac20084971006) (w 0x27c412b8cdb083e 0x102447d85af170a 0x8c47c80bf0806 0xd7409440bf82f2))) (q (q (w 0x153463786b90b3a 0x38243dd85668253 0x240c47688f71cca 0x10261728bde82fb) (w 0x129220cc6b30fbd 0xc9c18944d5897a 0x242c7498f688627 0xbe41ae8e5b1e6e)) (q (w 0x1f2227bc347068a 0x19fc6eb452b8c7a 0x273466089208a63 0x37622b3c9051092) (w 0x3d1c44f456b94ae 0x161637787d08af7 0x42c65a82f91d3d 0x13d43b5458b89da)))) (q (q (q (w 0x1f244a945918c6a 0x30c41988ffa8b6b 0x172e17182df1d26 0x265a2f1c437186d) (w 0xb8c29945fb914e 0x3eac5c64533957e 0x2d9c49c435186a2 0x18fc4d24645959e)) (q (w 0x1aa632389568d1b 0xbaa359c64b12ad 0x88c10f8ddb08f6 0x267210fc0350d1a) (w 0x17042df86a90bae 0x1a362888bfc8b83 0x376c15b86170a65 0x8942e0821f1436))) (q (q (w 0x87e2e182230b7e 0x11fa111c6b30069 0xff41fc8ddb05ca 0x29f210fc223043e) (w 0x286a111c36509ea 0x89675d821f843e 0x22ba15bc1f7195d 0x2a3c35743f99e62)) (q (w 0x58442643fd89ae 0x1840ce45bf93c6 0x7cc619405780ae 0x170621a85be80c3) (w 0x2732167c2cf07c1 0x19147ec45c392ee 0x191654d84d68c2f 0xa9a354c84510f1))))) (q (q (q (q (w 0x360a02bc1bf00ae 0xf4c6a246b38a72 0x1abc33f85c28d9f 0x10fc38245c38d56) (w 0x87c20046db87f6 0x1c0e10f8a108803 0x27ca3b2c21f14e5 0x87c5234779843e)) (q (w 0x1f2e10f8a968f2b 0x2dca3efc21f1731 0x87c5bb481f843e 0x20f610f8bd2905b) (w 0x147a422c21f1711 0x87c5d7451f843e 0x218610f8ae8909b 0x32007c21f001d))) (q (q (w 0x87c004400d843e 0x229e10f8c6c8013 0x29120b5c21f02d5 0x87c5f548bd843e) (w 0x237e10f88e49193 0x31c2341c21f0d05 0x87c60e48e5843e 0x245e10f8cc491f3)) (q (w 0x318a496c21f1991 0x87c695492f843e 0x259610f8a0e92af 0x35324b3c21f1985) (w 0x87c614497d843e 0x260610f8d3a92ff 0x2d123f5c21f0fd5 0x87c689498d843e)))) (q (q (q (w 0x269610f8b7c933b 0x36624d5c21f18f5 0x87c5b649b7843e 0x27ae10f8e409393) (w 0x27a365c21f0d95 0x87c6f7409f843e 0x280610f8cea93e7 0x239a507c21f170d)) (q (w 0x87c2d148e7843e 0x284610f8d588b47 0x2dfa50dc21f1a9d 0x87c6834a2d843e) (w 0x291610f8fa49477 0x2bd2302c21f0c09 0x87c7374a47843e 0x1d9e10f876694a7))) (q (q (w 0x1ff252bc21f1b25 0x87c28247fd843e 0x298e10f8bfa8a0b 0x10c2539c21f1da1) (w 0x87c05d4431843e 0x29de10f8c968177 0x37fa53dc21f1fa9 0x87c05a4a8f843e)) (q (w 0x2a4e10f8ca0816b 0x386228dc21f0a35 0x87c7a04a97843e 0x2a9610f8b1c9537) (w 0x1c3255bc21f15c1 0x87c7f3470d843e 0x2b3e10f8c789587 0x403a17ec21f05f9)))))) (q (q (q (q (q (w 0x87c3794adf843e 0x2b8610f8ffa8de7 0x3bf2574c21f1ffd 0x87c8064af5843e) (w 0x2c9610f9008963b 0x401a598c21f1c39 0x87c0224b37843e 0x9a610f8268808b)) (q (w 0x3a9a5a2c21f1c4d 0x87c1aa4b67843e 0x2db610f8dca86ab 0x4092575c21f15d5) (w 0x87c4c74b71843e 0x1e6e10f879a931f 0x3ea2349c21f0d25 0x87c5b14b73843e))) (q (q (w 0xb7610f82dc96c7 0x3f92054c21f0151 0x87c7c74b77843e 0x35e10f80d696fb) (w 0xc3a5b2c21f16c9 0x87c065430f843e 0x87e10f85ca8197 0xd2a2e5c3251af5)) (q (w 0x3a221a5c1c50206 0x192601a89fd0c92 0x27725bfc6431275 0xd8c72687750706) (w 0x1dd60e989228707 0x2e1e47c816d033d 0x1c645e783cb1211 0x2e26081896f0f22)))) (q (q (q (w 0x1c525ccced5127d 0x20340409019199e 0x298c4198a8908f6 0x20a21f3c3e707ca) (w 0x36fc1d582d106be 0x1d644918d47137a 0x3244388870f0e9a 0x70c1e58909029e)) (q (w 0xa8c00089430102 0x1c5624885448003 0x215c000847b1019 0x12221f3cb7f07ce) (w 0x139419180ef0a9a 0x18142858491112a 0x248c1d586bd1066 0x24240a781c7034e))) (q (q (w 0x71c5cc88570796 0x440683e71282 0x2e2449e8b7f10ae 0xf9c4a08857038e) (w 0x154c1338a6c8003 0x100449f83ad08b2 0x139c52a80d71246 0xf2c48483e90b5e)) (q (w 0x12a47ef88d49053 0x1d8c3788923075a 0x20a417c86690fa6 0xcec1f4894307d6) (w 0x25041e589090546 0x20a65bf894707ce 0x87c5d3829d08fd 0x36c417282b90576))))) (q (q (q (q (w 0xe9456f48338c4a 0xd941f187b7058a 0x25fc033815690af 0x2b7c78b85dd074a) (w 0x2ad2033c6250cba 0x2be403382b91686 0x20cc4a588570eb2 0x20a44a686251246)) (q (w 0xfa41f583cb1212 0x41f38b7f128e 0xfa41f58b428003 0x2e7430243eb9212) (w 0x285c49f83eb0b5e 0x30340a583cb1212 0x20438c87cd101a 0x25bc3ed87910f12))) (q (q (w 0x1dd4000893d0206 0xfa41f283e71282 0x649d8b7f128e 0x2db21f2c64b1275) (w 0x107c70584010996 0x233a1f3c5af09ce 0x600083e987ca 0xfa21f5c5f70825)) (q (w 0x6000887b07a6 0x44a286471275 0x252431e893a8003 0xf2c06b40018002) (w 0x2d8c1a743e98b5e 0x1dd61e788ce89cf 0x1a2439987a91179 0x20365ee8a5e8fb7)))) (q (q (q (w 0x1512414c3ab1e21 0x1dd2419c43f107a 0x600088ed07ca 0x8941768a630901) (w 0x111a176c583171e 0xcac1ce829308b2 0x95c339867b1a7e 0x16bc003800513e2)) (q (w 0x2592195cb85047a 0xfdc401866f17ca 0x25921f2c9f10b5e 0x129c665840108de) (w 0x14003832b07ca 0x1002195cb85047a 0x3f74345866f88aa 0x16bc195861d0bde))) (q (q (w 0x2e1411e89f104ae 0x116421584008657 0x2e141e582bf14aa 0xcac2d78d4513e2) (w 0x34fc1f284a68eeb 0x33bc22c84470016 0x35145c283cb057e 0xf963ba832b0b5e)) (q (w 0x2e142d783530cf5 0x16bc1a988028eeb 0x129a1a9c3e5170a 0xbf43ba835304e2) (w 0xf945c285af08b2 0xfd43f142718016 0x19b440180cf0bfa 0x27bc14983051842))))))) (q (q (q (q (q (q (w 0x95c2d7827100c6 0x9c61f28b8513e2 0xfd41e4844711b1 0x27c412b85af0bfa) (w 0x9c45c283e50472 0x17bc3378fdc8473 0x8e212bc2570b5e 0x2e142d7825717ca)) (q (w 0xc34102423993e2 0xf9413882391006 0x8e62d78b850656 0x116412bc4210801) (w 0x1ae2138c2390b5e 0x116417e868b0692 0x30aa182c5af04e2 0xc3631b821b0bfa))) (q (q (w 0x116467784931845 0x16bc13883f70472 0x1d2c5df88ee8657 0x6fc56c84650c96) (w 0x139446f83cd01de 0x34642098d3f049e 0x17143e28bf30bda 0x116417e8ab51ae2)) (q (w 0xbbc3fc83f70472 0x16bc33982711006 0x93e182832b0d26 0x17f41ab83b71a7d) (w 0xc3410d84e51bbe 0xbf455a824f0c6e 0x9c440183f708b2 0x3efc19583050b5e)))) (q (q (q (w 0x93e2d7845919de 0x345c1c88a330789 0x2cec316868f0daa 0x9c440187f9049e) (w 0x16bc55a845905fa 0x3ee43478fec849f 0x345c21084810802 0x1b24059889284e3)) (q (w 0x16bc1ce82710ff2 0x18ac17e8625049e 0x200c12b42718472 0x8e42d7862b04e2) (w 0x30e211cc5af1872 0xe7452a42718b5e 0xfec40187e30ffe 0x184411c85af07ee))) (q (q (w 0x1002182c24f04e2 0xc36182827108be 0x8e41fa88450fc5 0xc1412782710c22) (w 0x17bc61b4239861a 0x21c0af81b0849f 0xc1605987da84e3 0xc364ac858d1031)) (q (w 0x1abc35686811905 0xd2634c84008657 0x336441e85eb0bb1 0xd4e60a841107da) (w 0x25f21abc1d31271 0x12442004391893e 0xede0e58938873b 0xf962a38d2502fd))))) (q (q (q (q (w 0x7822c6c40d0801 0x171643481c11586 0x16262c484bf1391 0x6ba2fec39d1391) (w 0x3a6c01a4611976e 0x391402481848cdb 0x1d246068b47068e 0x21e2024c0010e32)) (q (w 0x784418880b0392 0x19be0b08610830b 0xe41f18b2d105d 0xe661687ad0ec6) (w 0x1a8a340c1e71d31 0xedc448468f8b5e 0x34e461e881e876f 0xbf469a46c9893a))) (q (q (w 0x3bac4b247758802 0x1ac430e47c58b5e 0x13ac11e849d0f8a 0x332c17e89f1170a) (w 0x16bc00283ed0822 0x18ac22a89ee8f8b 0x1f6e2d78bf50eea 0x2c2508d2f10c1)) (q (w 0x3d3c48d47e38b5e 0x271c49988ff138a 0x1dd424984e48fff 0x189c6d6477585fa) (w 0x117c4f74627806a 0x1f143f1820700c6 0x20f62d7877508b2 0x110c13a86270c29)))) (q (q (q (w 0x110e2d7877508b2 0xafc11f821b1cad 0x400433d8d810612 0x81c2508eed1ea2) (w 0x11643e2883d0886 0x8fe3ed85af0eea 0x2ed20f5c1eb196d 0x19d2184c6930d22)) (q (w 0xa82221c2ef0cfa 0x3b844b642a18786 0x189e6d28b8a8787 0x19d62cf8c13135d) (w 0x2822167c2cf1265 0x10445c246919ab6 0x24ca016c7c5005a 0x97c0a146938396))) (q (q (w 0x38c28881f518a2 0xa34373862284bf 0x30c00c844f009a 0x2b4429a818b0d8e) (w 0x29943858a9d035e 0x15643ac875b0e1e 0x38b435e40c38002 0x3c520c5c88b1266)) (q (w 0x30346df89711fa6 0x1d4c50287170eb2 0x210c4998a611052 0x364068814b0316) (w 0x5b443381751116 0x23fc0bd891b05f2 0x3a047468c90851b 0x219c48d888b0296)))))) (q (q (q (q (q (w 0x24cc530817b1c5a 0x5ee01a816d02ea 0x113e4e98889157d 0x113c0bd83cf0519) (w 0xa36530893282f7 0x264c1b381cd0b41 0x13b42898b65138a 0x286c4e9444f8a9a)) (q (w 0x19f42658401089e 0x34c44588430cee 0x2ea44f58119021a 0x188e251817b0a8a) (w 0x1c643b183831265 0x222a1c1c7ad0e92 0x3bbc2cd8383077a 0x5ec2a2854d1086))) (q (q (w 0x188c4b8891b0946 0x15343a2438391fe 0x128c0bd85451326 0xfc55781488e17) (w 0x38c0f987ad138e 0x35ac2ce8f2d11f2 0x246c2a6870b181a 0x25c44c9888b125e)) (q (w 0x5ec5d485450c46 0xeb4190470b8946 0x3cb480189c71266 0x35ac3b18719153a) (w 0x167424487ad0f4a 0x246c2a689a31172 0x1c2c40e80011116 0xe0c1de888b0206)))) (q (q (q (w 0x128c0bd85451326 0xc8647f862312e2 0xbbc54e8c3f0ced 0x40c5e789b50e22) (w 0xf4c1674383875e 0x19f436287f70ec6 0xe0c445847711c2 0x28b443389c7075e)) (q (w 0xc842b78c270a3e 0x5ec2a2854d1752 0x188c4b8891b0946 0x15bc58a42cf91fe) (w 0xb3c1de888b051a 0xb3e251817b0a8a 0x219c1468383138d 0x246c2a6856f184e))) (q (q (w 0x3cb44e343219116 0x74c03c8e2d075a 0x222c19089931266 0x128c0bd85450a9a) (w 0x271431189711236 0x1e647f82cf077a 0x1e405583cf1d51 0x19ec1e58ea880f3)) (q (w 0x128c03c80071456 0x1ef42f340798016 0xc8678a86ac859f 0x74c4b88bc71085) (w 0xa344da43839326 0x391a1d7c88b10ce 0x192c5cd44778796 0x1c2e286888a8c47))))) (q (q (q (q (w 0x2d2a3a2ce031389 0x1dd61b180f50396 0x27220c5cd6b0315 0x188c4ae47a5821a) (w 0x1f164d9895c8f7b 0x151a054c0ad0151 0x67414d80a919aa 0x38c0fa856f033e)) (q (w 0x1d3441489328153 0x219c1468bcf0e22 0x1c9405440ad9116 0x246c0bd80ad0ade) (w 0x2043b940a988ee 0x2a4c0fb8933103a 0x62c47f82f912ba 0xbe408180a91086))) (q (q (w 0x246c0bd87c511fe 0x25c4445807908ee 0x25741c189328153 0x126420040ad9116) (w 0xa6e47c85450db6 0xcc42bc8ca71d81 0x17bc35d8b8b0d6a 0x1e40bd829b07ee)) (q (w 0x20a21c1c9d3157e 0xe0a24cced314d6 0x126443389d31966 0x264c2768f1b1266) (w 0x1e423b891b05f2 0x19d21c1c9710206 0x25741c1893303a6 0x2b44c989711116)))) (q (q (q (w 0x3de447f40a98152 0x113a054c0a90707 0x102c27085130e8a 0x23fc0c58f2d11f2) (w 0x26943d2811b1086 0x127c4e985451752 0x1e40bd800b0152 0x1fc203cc88b08ee)) (q (w 0xef403c40a98fd2 0x2b9c11c89d680f3 0x5ee08c823e8237 0x62e3db89d9168d) (w 0x113e4e98239157d 0x181c51c467580f2 0x3c3403d808100ee 0x246c7af8ec5036a))) (q (q (w 0x1ee08189831172 0x1ec1768e030641 0x1c6455c87cd0fba 0x357c3c88789151a) (w 0x25c44e2844b090e 0x13b42888523109a 0x222c03c89830172 0x19d47bc88ff077a)) (q (w 0x1ee4f9881d03ea 0x27cc2a684330f2d 0x40c4c18675090e 0x1ef448d8f7911fe) (w 0x16a403c83bd1116 0x10205cc07b03ea 0x434628825f085a 0x27cc03d80b912e2)))))))) (q (q (q (q (q (q (q (w 0x246a020c00703ea 0xd44dd82f904e6 0x2043258643199a 0xd9c381845f12ba) (w 0x143c40f8507138a 0x2bac4e9407b8392 0x19d403d85a90173 0x210c40e8f7911fe)) (q (w 0x1ee1de888b0082 0x15343cb87bd1235 0x7247bc88ff1512 0x222c0208843103a) (w 0x1ec4b88487077a 0x97e03c89830cea 0x13b465f808112b9 0x1ec4b8825f0b52))) (q (q (w 0x1e44c1881d0392 0x222c02088430cea 0x11dc7af407b877a 0x1c64349888b1756) (w 0x2a242768cb50f22 0x3de447f83bd1116 0x260c33a80411086 0x72603d8b7700f2)) (q (w 0x1ec0e48ac312e1 0x246c7af8c7480f7 0x7dc0f4881c8393 0x210c49983630392) (w 0x104544807b037e 0x222c33a8f7911fe 0x2d4a020c079077a 0x39f41e5891b1342)))) (q (q (q (w 0x1e41de888b0082 0x6bc03dc7110e9a 0x222c03c80411cfa 0x1041468e47077a) (w 0x7e450741e9877a 0x40c4b88a8901de 0x7a61de888b03d2 0x192c1d0807b0069)) (q (w 0x25740f4881d0386 0x1e40208e7d10ce 0x19d41c183bd1116 0x3c5408189da8083) (w 0x293a03dc93311fe 0xe246af82ef0906 0x31dc1d284ed1236 0x271c34480cd0e66))) (q (q (w 0x260c2a68a150aa6 0x1c4c3c587110e9a 0x40c4c98c0d0912 0x264c03c850d12e2) (w 0x222c3e288ff0082 0x40c5e441c3877a 0x3c6c47f893303a6 0xef444589710386)) (q (w 0x70e3e280411326 0x1ab433e843d0ce5 0x12842cf87a713d2 0x70c0208993138a) (w 0x222c28687c51e2a 0x7a60208993077a 0x27840fcc10d09c9 0x128402081e909da))))) (q (q (q (q (w 0x7346d941e98386 0x4345278843138e 0x13b427280ef01a6 0x264c1de888b1306) (w 0x1e40e184a10082 0x1af449940d383d2 0x15344e380cd074a 0x1c3c3d1859b185a)) (q (w 0x3360e680f5035e 0x334421851703f1 0x70c25081e901a6 0x1e44c187c511fe) (w 0x1044c983bd1116 0x33600084f08083 0xa069c0010dc5 0x437340038002))) (q (q (w 0x7a600086e88387 0x1cb212fc00110e1 0x41f942738002 0xbb6000876c851b) (w 0x1dc2190c0011545 0x436e43838002 0xfce00086e08743 0x56a225c0010d09)) (q (w 0x467f415b8002 0x122600085e088ef 0x3992250c00118b1 0x473344f18002) (w 0x121600084848a1b 0xce2117c001045d 0x400a43398002 0x17860008fc8802b)))) (q (q (q (w 0x400a303c0010df1 0x475246738002 0x1a160008d968ceb 0x1062000c0011491) (w 0x61c6ca44198662 0x19560d386548d27 0x40b236ec5951055 0x2d9414241d183a2)) (q (w 0x71e0e38dae850b 0x2f1a370cb730089 0x2c02946e3839a 0x1b9e1bb8e9280a7) (w 0x1ba6514881716d5 0x1be62a090351835 0x3d3c4df4725959e 0x270447e89311232))) (q (q (w 0xf7c1a188ea8e5b 0x136c3c887630e92 0xbee17d83468e8b 0x22423b6c08703d1) (w 0x1dc64cc835786ae 0x208a3cbc49d0a89 0x224449c81cf136e 0x1e964488b7907f6)) (q (w 0x14b40e98b771331 0x21243bc88911272 0x24e21dbc7a5076e 0x22441db8823039e) (w 0x14b60b888e6876f 0x1e961b28ae30d59 0x2bd23dec1e713c9 0x17a431341f183e2)))))) (q (q (q (q (q (w 0x2b943238d688c4f 0x2b7479b8d370f8b 0xe1c02783888fb7 0x264c4f98842809f) (w 0x298421981d30396 0x1e0a3f4c9331116 0x50c0a380e30076 0x9441f0482b83e6)) (q (w 0x38b46b58a6104a3 0x72241ec91b1266 0x35b2426c36301ea 0x23c2418d7f1772) (w 0x9c423481e90a6e 0x6c400c82f90c8e 0x25740d780fb01de 0x31544c188b904fa))) (q (q (w 0x14943db874f0f9e 0xd7c19d8f15181a 0x1c5c502875907be 0x246c1288b530ea6) (w 0x1dc117408f9ebe 0xd7c04786e50e6e 0x6bc1ef82ad06c2 0x281438b87590362)) (q (w 0x268c5a982510ea6 0x23e7af891b1172 0x10c03b882b1039 0x1494077822f0a2e) (w 0x22e40d88c0d035e 0xf6c2e389d29057 0x1b9441587110f9a 0xd741b08f1506ca)))) (q (q (q (w 0xbe419d88b91346 0xe9c42688431ebe 0x23c1d68e2d0752 0x166a415c91b0bfe) (w 0x2a3452c84d71b9e 0x1d1a2cdc7590ec2 0x7341a188679952 0x734654487181ea)) (q (w 0x15443308bd690f7 0xe84146830302be 0x38437f87010e76 0x107400b80bd0976) (w 0xc740e6812f025a 0x5c3848e48802f 0x1d1c58c86af068a 0x3d4438887b0fca))) (q (q (w 0x21a200bc501039a 0x2f6093859507a6 0x2f605e81e515a9 0x386451863d0f05) (w 0x49e2d783151bc9 0x4b6499863f1ee9 0x16bc76284871961 0x23c401a412f8b56)) (q (w 0x28a20e6c595146e 0x16540e681e71c66 0x1b3c1f58b92839b 0x7962d7817b0abe) (w 0x3720f3c8950c09 0xa6c2528f290626 0x38c1fa83fb00e2 0x4cc53d901c8607))))) (q (q (q (q (w 0x3ca40ce8431065a 0xa6c26a80dc8267 0x11e409f8141064a 0x4cc03780a5001e) (w 0x3e07181e70606 0x3c01e8a770281 0x38c1e881eb03ca 0x192c1e6885902ca)) (q (w 0x3e08483d3006a 0x1d52052cea11145 0x1d2c4b08e21161a 0x3a3c3388e588213) (w 0x15341d286cd0212 0x16bc3fc86048213 0x295c48589630212 0x66c0ce83cd01de))) (q (q (w 0x59c03686530ece 0xd4053864b10b2 0x2940df83d307a2 0x3e76b81bf001e) (w 0x164084c3ad165d 0x39646e3896112c6 0xcbc09f8419065a 0x49c00482f901ce)) (q (w 0x242c01d82e905ce 0x258417c8108824f 0x1474677896300b2 0x377413c85f903de) (w 0xdc0c9818f0802 0x49c05b847908e6 0x192c485885902d2 0x9c01a83cd0296)))) (q (q (q (w 0xec1e883d31fd6 0x3c0028095021e 0x2f476b8e3303be 0x160df81cd0b2a) (w 0xef2007c5af1a7d 0x25c2564005800a 0x4bc2358ecc804f 0x25e2d785ab0206)) (q (w 0x4dc1ff83a5116d 0x142c27484e116de 0x24e417c80970046 0x2f476b81d3120e) (w 0x181411980a7016e 0xf2c2d783170b56 0x18a43108d8b079e 0x1974306852d1f02))) (q (q (w 0x11e413a82c30ba2 0x152c01381bf00da 0xd431e870b05ca 0x7342ca8f2b0c96) (w 0xeb46074109800a 0x21dc4488dcd05f2 0x1940a5810910f2 0x362c310860d0a5a)) (q (w 0xf2c2d785d10cba 0x9d41e780a70586 0x9c2a5806d08f2 0x734325803505ca) (w 0x1654795863d0e16 0x366c2ea4065800a 0xd40328e691872 0x142ca8f2b0c96))))))) (q (q (q (q (q (w 0x1b1c58684f680cb 0x16241d280ef06ae 0x1840cd86210a9a 0x39a45998c39191e) (w 0x104c2e9850b14aa 0x11e430280e900ca 0xb0c053822908e6 0x3cc413a806d079e)) (q (w 0x152c05e8ed7037e 0x1c2c17280270796 0x192c01a81cd0c7a 0x19600285951e56) (w 0xcfc0d5838f10ed 0x2a34131846d09b2 0x1f743a486f10eee 0x1abc21a814b0fce))) (q (q (w 0x18541ae8da90a8a 0x3ac427a80091872 0x17b432b813f099a 0x100c01783d90bba) (w 0x176c6b085d717c2 0x3f8c01d83cb1522 0x3b5c0df860501d2 0xb0c133854b017a)) (q (w 0xf3c05380270476 0x18f438582e500ca 0x3cac3258035039a 0xff2017c0050b2a) (w 0x15046b9848306ba 0x396a084c8f9206a 0x121c60583fd05f2 0x3bc27a81091f02)))) (q (q (q (w 0x243ef803317c2 0x17742f685cf07b2 0x184c307865d1b62 0x29c01785ab0b5e) (w 0x11cc23c82c3079e 0x19401d823b1fc6 0x1c2c17280270796 0x3cac325863d006a)) (q (w 0x2f476b81cd037e 0xbe002854b0b2a 0xce48381d310ed 0x522032c2e51b15) (w 0x3cc2084c37b125e 0x1a64570410f80da 0xa4a093cc3104ca 0x225401741339bfa))) (q (q (w 0x37dc37b41379e46 0x17b411982e30586 0x5b447c8df4827f 0xbc7958c011f02) (w 0x2f841ab8d8109ea 0x4dc1198e970bda 0x3a408483d907ee 0xb8c2a5803d08e6)) (q (w 0x16540df8f231452 0x16543238f2a8213 0x42608481379e5e 0x63e46482611b15) (w 0x8745c383cb078d 0x4220c9c3f70436 0x24c0138193088e 0xf423980e9031e))))) (q (q (q (q (w 0x3c8c51482e30a96 0x4da084c595037e 0x2da084c109027e 0x5040138115021e) (w 0x3a4084850b16fa 0x152c791803d08e6 0x6fc2ca8a2905c6 0xf62ca81ba804f)) (q (w 0x165451480270c09 0x42613a8e5c804f 0x30c2087cfb111fd 0x1ce209bcbdf117a) (w 0x249209fc5e916b2 0x63e1d6816113fe 0x64e5ef88bd1d25 0x3c2a0cdc0f517d1))) (q (q (w 0x67602c8f050c8e 0x64e0c98331026d 0x26e42a98f8700b1 0xbe41b3819a8357) (w 0x2d4c51e87b68377 0x77e1178684839b 0x1c5c52c82711cd6 0x7962a988c5135a)) (q (w 0x1f941f18c830d55 0x24820f3c6ef0ec2 0x7be2a68553167a 0x8ce1e0897f0d35) (w 0x9864948161120d 0x278c04583f3020d 0xcba083c271144a 0x20ea132c1150076)))) (q (q (q (w 0x137c5c24271823e 0x1c82181c23f04f3 0xa0c64a43158b5e 0x3b47aa84e48507) (w 0x4343e5832281db 0x12744e7858f0816 0xc7628b8d26862f 0x1a8a192c40b0801)) (q (w 0x3e7a196c20b0412 0xac672833f8c96 0xf4c01a811d012a 0x13a465684ea86af) (w 0x3db460387fc86cf 0x2da1e3c40d0a22 0x8fc3e143cb88c2 0x35241f5c3d3006a))) (q (w 0x5a412343f3823a 0x352420883f306ce 0xd41ab81bd078e 0x47400381bf07a6) (w 0xd5e46f8dac848f 0x22740b4803503b2 0xf1e0df81bd07a6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,517249969361716922252418954640481151582236),(1,1805962143481282566),(2,1058472916696178721),(4,98967590600839),(6,98967590600843),(7,71032915243979706371031154),(8,657604719695413264),(10,29233222134314316329594321042099601097795785900042),(11,164713282907300581937537245383196120678425),(16,1139543211574140983),(17,14362787926),(19,72846451389718905391685665),(20,127008760782983),(22,1058472920454586482),(23,1058472915823763489),(25,837756398619541537),(26,1425454),(27,53199119357155448965939336),(28,30908242676918713102727459530913218592),(30,1085484069032828961),(32,1080944732324888602),(34,1121528813467697312),(35,139104395567159),(36,71946777681972486200700469567958466566),(39,1414163272303001611),(40,19109802617489906538005272892369387551),(41,4462669911486872341406305186078859),(42,4462669911486872350414054800654482),(43,67707963380129261694312481),(44,1135026959375114318),(47,986406527370879090),(48,66496713050082214595928203),(50,9335137998015416361105),(51,5132046387853694033956232042569760),(52,8670956121169920614514),(57,66498926925102680015872140),(58,767611684168065468537604784168),(60,131956093378672),(61,5030631847934728502655163365056538),(62,8892371075658583056529),(63,19647258389713345988214801),(65,86871082655759),(71,326707297479799010224456539914513796038687),(75,4766938253766190357722830500978719),(77,86871284777103),(79,123709823328401),(81,1013431425616298014),(82,87420973432966),(83,12214255649),(84,284745856257174233466464870422),(85,1017933924591100018),(86,8855446079355464384624),(88,8117414166479464726673),(89,121510666362994),(90,9335174025161289031864),(92,8855450586807207698547),(93,132506252452059),(94,6509830169),(95,4766908530817115286564888622915607),(97,3579439764158967585178246059538173872339894287),(98,1053965468710854689),(99,2028471242300489109506482273075206),(100,916177787583101432530488442964),(101,9335174030111171895410),(102,14942407690241203429452),(103,8892398125847945208020),(105,1787947744971800582),(107,8338914727845095194738),(109,128657894129697),(111,10884029392041627942946),(112,131951194357894),(117,4462655047742924050855373231497355),(118,534855082637749314326195486856),(120,1121525515335147634),(121,127008761258150),(130,5050916748228279694518374927654944),(131,389298149470488493894053819065873750753298),(132,1062978719373975691),(133,14564114486),(135,8855274924974552252467),(136,123707273224246),(139,139103657795805),(141,1080987620258201714),(143,123709487775768),(144,981871590655082529),(147,41377110001513574599895724425747832977),(148,5050924178894372086485868834422816),(149,1139532211961094177),(150,16107429952),(151,4766938253766190357717882698653718),(153,1058456975187476648),(155,9187577559523090161840),(156,1013430876867109017),(159,76171514199764861501964403),(162,576945347090337350419834077318),(171,36574286156377732552253472),(173,14942272545964605792262),(177,176478126538784),(181,9335174027361318961352),(183,1135011022429913265),(188,986406528108871734),(189,8671010164365583343730),(190,4192877687674215211631825992392432482469347382),(192,623988277582909994478114914452),(193,3383607),(194,86871620321313),(196,120960977616923),(197,299607786041985620508739362830),(199,309514329667081494149980225567),(201,9187564043225575891120),(202,5050916748228279694518374927663136),(203,1121523315976626377),(204,37783396492986988307603485),(205,16926990841650492131721241),(206,1135033564565086301),(212,542278793642921171429886263318),(213,1135039062123225181),(219,75264524664630714949877933),(220,10201473048),(221,299616248301339463385859964953),(224,86871888822305),(225,1823976541990764550),(227,3579082731498452017181),(228,39881261899389527615064919489227513878),(230,299616248522722925113529073690),(232,3579082724898160951313),(236,123155772538913),(238,123155772473377),(239,16617317571327355649384538369299767306),(240,711652313672458273),(241,123155504037921),(242,583966414772609378673503750622413647503383),(243,11053899727999918100205799212551674727107658006560),(244,1841990940500246534),(245,5866771763054372855950),(247,596758130190459652250454941754),(248,1085491219952558233),(252,972895731106128019),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(265,14905419600110310195234),(266,92918531571846),(267,95117554827398),(268,99515601338502),(271,9187564043225642967215),(273,36574175444400187866800160),(274,139103321661585),(275,194620672491619),(277,8855473083357954695207),(279,14351814606019314769930),(280,10847144907794660253702),(281,1139543210299138205),(282,9335174030110903435477),(284,1058472921126355058),(287,1058472920454709362),(291,968361341327826977),(293,7870367244415686452791706793541649),(295,75264155639660752584114328),(296,284745856294081232413839851546),(297,75264524664630714949877934),(299,14228750535),(301,1139547611097399374),(302,127006882013353),(303,1012721393541430119660534218762),(304,981886977643372571),(305,767579045237236939775961128998),(306,65289927174381174294454407),(308,1139543211977138336),(309,10994736874783114616842),(312,118207701319704),(313,1787984033285242952),(316,71032915266511447329529970),(321,277331515939561726010708000802),(322,9335110970919221928151),(323,9335137991967364071457),(325,1414190210337841178),(326,1805998431794724936),(329,1058470170803470504),(332,4746623645332425819207001845456928),(333,581898015048859899945064489075),(334,127008157278374),(335,1121528813869506649),(336,76473265746556739791331473),(338,6369444173129812637842476311650351),(339,123155906789409),(347,1013430327178403985),(350,37781108803955435071840270),(352,120960977133715),(358,34155733468816078933450784),(359,15053047625036465766440),(365,136904768463029),(366,810745251450986635),(368,37782326473739374294351901),(374,1824012830304206920),(376,13651694059682269716535),(381,11437499269896189689875),(382,1058472920589369458),(383,36574286205931623916429337),(384,11289920813158069854226),(385,8671010164369073160306),(386,9335174030110031011954),(387,102816485367922),(388,9150643533480057020530),(389,132503030833198),(390,86446682253294318181933082),(391,9335137998015349612658),(392,837769598330101906),(393,851282596369686643),(394,71032952232041246404968562),(395,42041521145599435150644288575350448242),(397,1080987066475348001),(398,1139547609352282265),(400,1747451636638908488),(401,66499000698567076326113426),(402,1040449725651321031),(404,4612122900030191558685),(405,511804786755282129721090455014657052999714),(406,76171477031510404481728626),(407,7969808679346279465096),(409,104576326557677776622018591),(410,544759813944144032382082695302),(412,14351832620417824284678),(415,123154966372385),(420,1121531011081502901),(421,26296534919090934823247901),(422,1139532212364083233),(423,75264524660127114651353202),(424,76171514199764864320847987),(425,596756922371597863262438375559),(426,9335137992516784808050),(427,1013430876867133487),(428,9150422813659485626426),(429,37783396492986989851140125),(435,8043748798918967836787),(439,55315034689386229911437448),(440,9187564043223428407410),(441,9187564045425672847533),(442,1121521114201645228),(447,123155973898273),(449,1837523629186318408),(454,1121528813869989997),(456,986406526230118547),(458,37783101264017565484982304),(459,9335174026812032729202),(460,11806749441829015871520),(461,29319808829428677921341469),(462,986406530055766216),(464,1751918947952836614),(471,594258977182804472331392925718),(474,1445706064028319770),(475,1135025314201567265),(477,13651113095329869389874),(478,1966239),(481,8486511197880870289497),(483,4442380081193312270279399521017889),(485,7563957791725995540616),(492,1117015863494377505),(493,4125806661722910743014263376384913609589063714),(494,9335156015162772258989),(498,66499000662538279307149450),(499,8892389116448727556210),(500,71032915284528045936205938),(501,1040449722094108786),(502,1040450275608019079),(503,9335174026812368273522),(504,126458334470354),(508,8264852994036614610977),(512,14228750536),(514,3579060206902842753046),(516,9187564043224904753297),(518,118210990121095),(523,549957784193497929607120731413282958934050),(527,1085496717980950733),(530,9187577553474769576146),(531,136355549880488),(535,1058472920589344882),(537,1080950781652107297),(539,9335174030110903435433),(540,8670960626971792859293),(541,2028466290842674116885172300431366),(542,16107987058),(545,124252666609715),(548,70730278001254219290083443),(549,36272091640008665385730100),(550,1032495794575179479080858001434),(551,131956496613490),(556,129207784546474),(562,1085491215857999887),(563,9335038905074752634913),(571,15089702383366206349318),(578,14942074387581001416719),(580,299613227610234533879222730786),(582,7505328435577908255056601729613842),(583,846853145309220564801958363154),(585,118211795902578),(587,120410819158130),(588,29318849468124207614500886),(589,117112149532786),(590,120410953375858),(592,33853944816845430664527916),(593,120410684416114),(596,11806479192865622130720),(597,981901281160478835),(599,131955892592797),(600,9187564045425672822929),(601,1139527816330846322),(604,963870386419859479),(611,75264524642103368145567896),(625,1134992873239355453),(627,616566986015761324875837718642),(632,14942425704640249831496),(635,767588113214203474190635679766),(642,1139543211977146528),(646,15053106169082507141192),(652,1032479775902164654429017956383),(653,9335110970919087186035),(655,136904298930380),(656,65289853400914029070958728),(658,14362820694),(659,9150593986187843231944),(660,12618009843414642122777),(661,963853890725093465),(664,37783396492984790827851801),(665,1053941280730898604),(669,121510397894811),(676,990912328101421083),(687,8671010163816297185394),(688,542278794823679445675146977338),(691,5111781294601472406989464989786182),(693,2535600816705977789725482202652727),(696,12617964804669589348383),(701,5756041752418271895585),(702,1053962170041901149),(704,126458670014677),(706,203965917265952),(709,537320987417808517285672173590),(710,968390481808662663),(711,986407080079573106),(712,1117021365481447511),(715,9335020892325443477618),(716,284753715345052498618726211606),(717,794823699591872109683300106262),(720,36574286124867380446691360),(721,1139534415347245171),(726,15705333875),(727,129208120270962),(728,15705358563),(729,15436898419),(730,1008923974476439630),(735,27506087995559712257204246),(736,61356343022191452939870230),(737,7626810007714493832351594782195768),(738,968360791504330785),(741,9298276030114432458866),(751,5030631862445970836595770831593519),(752,15052993577442018517068),(753,626472924403049035414726164632),(754,940939013525403961419945697309),(755,13282160193960348811304),(763,1085494518957547689),(764,1139543212648104124),(765,9298276029017134923869),(766,8154447287109207785622),(768,126035128862779262621941786),(770,16174973073),(771,193132550029904561722414415878),(776,18136064199188913963876374),(779,138550948626493),(782,9187577556224219463794),(783,986375739971518528),(785,1531983),(787,623997044324473767417009537139),(791,1058458625931321514),(794,15705309280),(795,1135039063399170220),(797,2398324453952576544793),(800,128655075106870),(802,29319698144469982288011286),(804,95668115750942),(806,14905473672996545216558),(809,716158662482206859),(810,981886983817388059),(812,2398324453952106733582),(813,9335137963375833579550),(815,41875712444584986988392238206501191712),(821,134705409843314),(822,9187537021624724111406),(823,27505276271257128777539606),(824,1121528813870096557),(825,963203790936997240536834424849),(826,2535548817784198423395765091368994),(827,134154512908402),(828,9335070435223637811314),(829,124258908258418),(832,3579082717203257491473),(833,9335174018015335997554),(834,14315123814493904920648),(835,66497856869815823421882521),(836,139104933027954),(837,136905641074802),(838,1013428127752511641),(839,76171477279255116050219122),(840,1040449724912812182),(841,981886975428763675),(846,9150688572223633391731),(847,1117027411990839411),(848,1135041810500321395),(851,859166961513258265664530341919),(852,74960116142602150835134528),(857,995413179554685074),(862,2398346975798534291481),(868,8670983145520625279090),(869,9335137998562219237521),(877,8670960626972396986483),(878,83569393803297),(879,11843201539279130345503),(880,1121528813467205789),(881,3579060206902305873945),(882,14315123789751604543522),(883,9187564043225643016345),(884,1085454381278830623),(885,67964488909673283996701188193312374818),(886,3449143),(887,235851754471456),(888,3547451),(889,75264155635162102235725938),(891,127558852821206),(892,5111783787106089084667397584535667),(893,3481873),(894,76473745654662473360932978),(897,14564360395),(898,8117553798412569755763),(899,3514649),(900,3547417),(901,1080950779504500769),(902,136904298438801),(903,3383583),(906,990912328974901402),(907,3514655),(908,3547423),(909,14499591230488700059682),(910,65288746582760457151651976),(911,14794739135668052885538),(912,8560329705972183711912),(913,3187043),(914,623997044324473764668096725107),(915,3186983),(916,702645114417717281),(918,792357796619918102712984354848),(921,1139547609688113266),(922,3383599),(923,2271877479334687806636249575604240),(927,1117015867252736089),(928,13651153631026661179442),(930,3691613974217001789843216923885590),(932,3547447),(933,136351656296505),(934,3416379),(938,14020088512500852293692),(939,711649014735487006),(945,3547457),(946,139103322218696),(947,1085453832127946897),(948,8670983144970533838963),(949,16644915320),(950,123615579794298910191771654),(951,1035926881885814886),(952,1135030262003892257),(953,2398324455051618361358),(954,37783174906860529969782809),(955,3383631),(956,119311441690777),(957,3481935),(958,1085496717511073962),(959,3187027),(961,1080944184179867760),(963,972895730301067417),(965,3449175),(966,819754099772031030),(967,3514711),(969,702641815480746012),(970,1013430877135569050),(971,990912328974418034),(973,123709890945138),(976,1116991675178483832),(978,7626953570371634206016490975977494),(980,1139544862318362829),(981,1053922586415644719),(983,1062974317032202355),(984,3579064710499651502097),(987,11806461178467179749408),(990,3579064702804748009489),(991,777492843671939859775008243771),(992,8892344040316050350113),(993,1916975),(994,1035930179481075739),(995,8892168412026620747834),(996,963853889651286094),(997,139103053766856),(998,3416435),(999,3449203),(1003,837768498281513018),(1004,16106774592),(1005,569508638951760728532879491104),(1007,968386083359498375),(1008,1916992),(1009,623996741871657929922768322674),(1012,131951999451169),(1013,98968060395688),(1015,9150296712870456139806),(1016,11806208973589243494429),(1021,215426352729881618392866275342),(1023,792357796619945124310748626976),(1025,124259109585010),(1026,1121511768487010418),(1030,517287690242628605853346771535619414253600),(1032,9150404801458388541468),(1035,8892344039765488967711),(1037,68312278770055771986509938),(1039,123709622509772),(1042,1139534415279685789),(1044,11584848044704326213661),(1045,326710122738502948880034163708071736770591),(1046,972895731240755350),(1049,581898317464849823625718743178),(1051,27808651527870649867649046),(1054,594267439737468364271726813232),(1058,16175079636),(1062,39881261899389527615105451885873848345),(1063,990912328638898323),(1067,792358098593123057195991621664),(1069,16912449583),(1072,76171477279255118197964914),(1075,170980568399904),(1076,123155906756641),(1081,16107872400),(1087,1139547609419292786),(1090,85767141957691),(1091,8486322015906839584791),(1092,1058472916428152946),(1094,981868287690743863),(1097,9003029041347177382002),(1098,118211795427475),(1100,819735405792378934),(1102,121510196109427),(1103,80273610948672),(1105,80273610948686),(1106,16643981359),(1107,76171514199764863985320051),(1109,981883686357368922),(1111,1008886590141939808),(1113,123617277192009961460531234),(1115,37783212025555599678210098),(1117,9187564043225643262066),(1118,136903762043084),(1119,74960115953424575723175968),(1121,1878069771875745852),(1123,1135006073687965820),(1124,1139543212648243404),(1125,1121523314097250473),(1126,12281446446),(1128,12618117929806504124441),(1129,86441406191729420733243409),(1130,11806479192865622065184),(1131,1425487),(1132,8670987639222433071242),(1133,851282596570955932),(1134,921139219441970303187357958226),(1135,1085491220020125856),(1137,1139539913509404845),(1138,1810649),(1139,986399382491603098),(1144,9664061456),(1148,121510733349021),(1152,1103501769634365555),(1158,9150593984536695742522),(1162,47755447819081320650424334),(1163,76473708734155476956676211),(1166,9298167939323516395550),(1171,131957033533643),(1174,1139547611298889960),(1175,136903761952921),(1178,67706339863979995392180257),(1191,10588822942266880737311),(1195,136905372737753),(1199,1121520016770629777),(1203,9187491979034602586227),(1204,136355147202680),(1205,19647221500728248306376718),(1209,9335137998015349252265),(1210,11806461178465904492561),(1211,9298167937122211668057),(1214,986406529988247702),(1215,139103053611165),(1216,120410080870554),(1218,1121523865665069209),(1222,1139531116342493384),(1223,1139543211977171104),(1226,1860034480363323414),(1230,1139531116342476954),(1232,1080949679992578107),(1234,8523382168583801094294),(1235,1932094823784398874),(1237,8671010165468786425970),(1239,16107421726),(1240,1917158),(1241,1499215),(1242,37781108803955435071840278),(1243,15101231249),(1244,16107913306),(1249,86871619780641),(1252,995413729243398294),(1253,777502511240898437642916806682),(1256,16644964472),(1257,1966310),(1258,1139547610761887925),(1259,16108011694),(1261,19647258430245742634549270),(1262,11437373169657520209951),(1263,9187464955233519591538),(1265,10551947470165694996502),(1267,19647110820264355939172366),(1268,3449209),(1269,986406526230118514),(1270,1139547609620979900),(1271,1062978720179503218),(1272,1058473471284658290),(1274,3088737),(1275,4464634540575601393696),(1276,4464634536726706454560),(1277,1499249),(1278,1425515),(1279,29319845736435318991872026),(1280,98967590625448),(1281,708156714351824009264122552334),(1282,3383611),(1283,594245071879327059109264850984),(1285,26296202859679909463449626),(1286,792729752825061391),(1288,1085466478256726161),(1289,136355549855864),(1291,86441553801713007995387935),(1292,708131022280062442320593084447),(1293,69823546729544850863652978),(1294,8302021236950171861131),(1295,131956831895610),(1296,1040450275608043655),(1297,16108011627),(1298,10551947470165694996494),(1299,16118735309116378432292894300784812058),(1300,123155906691105),(1302,123709890977992),(1303,11437526296992653131814),(1304,11806479192865622130736),(1305,1080987620124303517),(1306,14430052502),(1309,123709890822301),(1311,309514328670813196232205615135),(1312,995363693812990016),(1313,12483174458),(1314,1121530463808970977),(1315,1139544860841803964),(1317,1044962122311065775),(1318,1121523864993988761),(1319,1139547609016713330),(1320,19647258394216945615552526),(1321,8043744285425212391538),(1324,3514721),(1325,12987052816778924843040),(1326,176478126571552),(1327,7708108006276379231926934898696224),(1328,8855148809891133005857),(1329,132506251927705),(1330,3383643),(1331,8782716688776668839248514517295126),(1332,97024930938033243708383254),(1333,2580767),(1335,193528609906720),(1336,1134987379708313724),(1337,98967926169768),(1338,1589806406616612896),(1340,36574286156372784414244886),(1341,9335174030111171772494),(1342,36574175444400737622622240),(1343,215421213946507966182341214239),(1344,85767141728287),(1345,2398346971400487747601),(1346,2810167),(1347,16926990787607296603275286),(1348,1013393482733314071),(1349,1139531116678127770),(1350,3383639),(1351,98967590600871),(1352,1040455773166362759),(1353,1013430323420307610),(1354,10604134430),(1355,9335137985368885264541),(1356,9150593984536427307062),(1357,76473450466227096385020080),(1358,3416445),(1359,1121530462063755417),(1360,1117015865104793657),(1362,1121523865665241272),(1363,86871888101409),(1364,1966144),(1365,1139547609419415666),(1366,986407080079843475),(1368,34758831188952601950732314),(1369,1135043453391888462),(1370,1062978720179241074),(1371,132506252419287),(1372,3416411),(1373,12765664863547799822362),(1374,1139547610493419634),(1375,1966314),(1376,1085494517078286505),(1377,123709487816849),(1378,123616834470152191827386402),(1379,104576695600647841765384221),(1380,1884207),(1381,15436333086),(1382,15704768542),(1383,9298280541963484373107),(1385,524335),(1386,1425472),(1387,19647110820264355939139598),(1388,1058472916629209118),(1389,119861197480051),(1390,1884224),(1391,1139543212648005808),(1392,9187564043223227007144),(1396,9187564042676491444338),(1398,128657894260832),(1399,1135030266030686301),(1400,129206173802669),(1401,138554573168812),(1403,287236849089221411937397956634),(1404,3383667),(1405,1445719259778662482),(1406,1445719259778662450),(1407,1121523315238314134),(1408,136351858475181),(1409,833263249520951440),(1410,37783211994006760236449824),(1411,37783211921949166198521888),(1412,9335174021314004639897),(1413,3039543),(1415,1855518784631537696),(1416,1884334),(1417,1441249191900184608),(1419,1917102),(1421,9298275992726473170974),(1422,76473561187229983072297136),(1423,1117021357562339383),(1424,8265127720761850642528),(1425,1441255788969918496),(1426,1121528813467689120),(1427,19647221536763092773609498),(1428,86871082909729),(1429,132506990485680),(1432,76473708761182572748939379),(1433,129207784136843),(1434,8892393616199057277072),(1435,1085491219953016992),(1436,240186967199484584104573526038),(1437,1139543212648317098),(1438,1139543212648267957),(1439,1139544862318485724),(1440,819742001720664094),(1442,123709756219537),(1443,10551929453568162258958),(1444,819741997224288271),(1445,309519768837001462063827255318),(1446,9335169523761758765171),(1447,139102986403957),(1448,139104060407989),(1449,11585073225236054728730),(1450,66195662330929307807113371),(1451,9298172442926029996188),(1453,1693481561116835896),(1454,15704719384),(1455,1035946125889290383),(1456,1035946125889290374),(1457,72846451641947976275509362),(1458,1013431426891849943),(1459,8634089656823047585906),(1460,71032730754029767500349595),(1461,86871888756769),(1464,8892344040315849678878),(1466,851282596235452572),(1469,1035946121862733938),(1470,64987289796530653948436616),(1472,16175079629),(1473,113643639274792352479641625),(1474,1058472919313989746),(1477,9298280537014675341427),(1478,9298280541962477576307),(1479,123709823721632),(1480,9335169526510470668403),(1482,119311374540934),(1483,29319845722916825407553568),(1485,1531950),(1486,1017933926604423282),(1487,1139544861244612796),(1488,136905573990569),(1489,118211594494102),(1490,36574286124867380379582496),(1491,15772262570),(1493,10551929440923711389721),(1494,1058472917166080071),(1496,309504657042854804172140847118),(1497,15503794342),(1498,1099007517198532722),(1500,1121520016703504534),(1501,139104597278893),(1502,1053963273782313164),(1503,16926990841650492131688462),(1504,11806479192865420607517),(1505,36574286084320138514333728),(1506,9335174030110500823154),(1508,3579064684661128249366),(1509,3579064684661128249358),(1512,614090803521236657890551857184),(1516,136351656902713),(1517,1139539913509396685),(1519,1121528813870227632),(1520,14362001441),(1521,1139547610493149365),(1523,16175079625),(1524,16926990841650492131721238),(1526,1040450275608289415),(1527,26599578134303431016497166),(1528,1040449725516537879),(1531,1666456664415027250),(1534,972895731106177177),(1535,1085496717980688557),(1538,1121530463809020120),(1539,1040450275608092807),(1540,9187564043226247241842),(1541,34760233285634986286137366),(1542,10551929453568162258970),(1544,797232803033186448),(1545,106690950599804599530684447),(1546,118761685926023),(1548,1121523315976634537),(1549,76171514199764863649734771),(1551,1121523315976364201),(1554,11806461196059701379097),(1557,8671014676764995158130),(1559,554653358480336185025299095566),(1560,1121530463808970968),(1562,1139547610761887858),(1563,9187523502580377649304),(1564,129758144512218),(1565,1044962122311344342),(1567,1711502556964552764),(1568,1499182),(1569,1058466873409683661),(1570,9298276030116244635762),(1571,9298240006267967611082),(1572,9187514500331140169928),(1573,262473513392659557448776220682),(1574,9187514494833447813320),(1575,8043753311868605218931),(1577,1121530461929537689),(1578,3514715),(1581,1044962120432017577),(1582,1139540462795399282),(1583,1062978719844090060),(1584,1139540463198052466),(1586,10551893420373096783894),(1588,9298280537015010918515),(1589,1139544861915750605),(1593,1540340479806816278),(1599,10551893412126692392977),(1600,968391028141899890),(1601,277330306866150144393750085666),(1602,309512515282083774287235506190),(1603,8670987648570161209459),(1604,1139539913106604205),(1605,8523377665534265466995),(1606,1058466873409265803),(1608,10551803340134145040398),(1609,1585333595798167584),(1610,277331515939561726010775109666),(1613,1085494518957662409),(1614,1058466873409249419),(1615,1139539913106628796),(1617,138555176853619),(1618,1139543211641249949),(1619,1139539913106366621),(1621,990912325082046578),(1625,1121523315305160857),(1626,12618090910408166268950),(1628,846816880043695580120248672326),(1629,309521584070535900715876286496),(1630,12618550336945597931607),(1635,1139547609419415733),(1641,9298280537012527595635),(1643,9335137993614417010803),(1644,116009685147786),(1645,131953609793590),(1646,131956831862838),(1647,15704965174),(1648,12214255663),(1650,1013428126947156118),(1652,4612122915974116933661),(1657,14020088505352482938909),(1658,126456051654710),(1659,15436529718),(1664,11806479223652350337056),(1665,117269494144196338226946082),(1666,76170370253843043344187423),(1668,122105197422654854925770786),(1669,128658296979510),(1670,10551947455322220896270),(1671,1139535512979595432),(1676,1044962122311000233),(1678,126035128903319903525101618),(1679,114852565094406981989965883),(1680,309521584070535900715809177632),(1681,57128423418805974448898184),(1682,120960977551507),(1683,1139547609419391129),(1684,1139544860908757149),(1686,5050894460773731803735194545209366),(1688,9150670557827942441133),(1689,123158927048848),(1691,19647258443765338347929626),(1694,9187564043225575850098),(1696,1017933926738837618),(1698,8523413684433464967302),(1700,1884319),(1705,544759813427198308464242081834),(1707,11437499272096421175334),(1710,96718677547955175890878481),(1712,1121528813870399654),(1713,132506923581645),(1714,837756402579759239),(1715,1058469622188712090),(1716,837756402579128347),(1717,8855274911783164182555),(1718,16107962464),(1719,16107618358),(1722,26296202859679909463449614),(1723,810742502202261534),(1724,98967590600768),(1726,1040455773099180166),(1728,1058473471284396146),(1730,1139539913509134509),(1731,1139539913509036205),(1732,8264979100320718872634),(1733,1139543212648366256),(1736,1139547610761625714),(1742,16980484143),(1743,9297870661063897899023),(1744,1085496717980590253),(1745,990912328102027403),(1746,15034130576),(1747,66496823744058005826723980),(1749,968358042658750528),(1750,1966127),(1752,1121528814205984944),(1755,10603585566),(1758,128658296782878),(1759,11806208973589243486237),(1760,990912328639144093),(1761,1035951070201561121),(1763,1139544862318485692),(1764,1139544861982810317),(1768,1008925627905581208),(1769,1121523315976298665),(1776,12802603403636021887036),(1777,8707921672960638042284),(1779,75264635322574959376261330),(1780,114852565094406981922807837),(1781,9298240006267967209642),(1784,9150688560678224183411),(1785,6715326496793754263686),(1788,9335169526508390031475),(1789,968361341193633856),(1790,124806650757288),(1792,1135041810433212531),(1794,9150566931049000927325),(1795,309521584070553915114050027549),(1802,1044962121572728967),(1803,16711753912),(1805,1544798451580813362),(1807,1040418382992457758),(1808,11437499272096421175318),(1809,810742502202212376),(1810,1053941280395296874),(1812,98967590600782),(1816,75264524642109965081100456),(1817,1302592),(1818,1139547610493157490),(1819,963853886832238615),(1820,1008905284121591904),(1821,711654509138894875),(1822,16107405340),(1823,810742502202146832),(1826,11437373169657520111647),(1829,1139534963089514610),(1830,11806208974138932191257),(1831,777516413555760094553181634604),(1832,15033172015),(1833,13282160193960348950568),(1834,2398328957001978265617),(1837,1116994974383554617),(1839,80273610948655),(1840,9335137998015349203089),(1841,708167595791306957863470358560),(1844,1058470171944280203),(1845,1585333595798052896),(1846,10847144909444330348550),(1850,1666447868389384290),(1852,8634085152670979055647),(1853,1139509673315147823),(1856,86742825904327641916506138),(1857,12482723887),(1858,8560329705972183736494),(1859,160950341171321142648986877966),(1861,284752505349182113926925770781),(1863,1121530463808970936),(1864,193528878342176),(1865,1121528813870317752),(1866,8043744286519219970071),(1867,9335137998015349260457),(1872,1302607),(1877,792352958149339777467081490464),(1878,66498483964537087903039633),(1879,66196547657538609962229900),(1882,986374640459890766),(1883,106394807264085379367313440),(1884,113643491624268673533354039),(1886,1116992768381034553),(1887,810742502202245148),(1888,1080962878159519856),(1889,15827824379233628250182),(1890,111829881506892948957519927),(1891,9298212975316300472413),(1892,981886983951990811),(1893,9187500967539676381337),(1895,7748470262960195641433),(1899,123155503128600),(1900,1116976276981882958),(1901,1139547609419407541),(1902,9298275989428407902297),(1903,1134992874514653262),(1905,76473450479738993033724076),(1906,9298140900131283918875),(1907,1135030266232520916),(1908,8265123232005697019962),(1910,1017931725836279922),(1912,7896044216647773003834),(1913,132505379643537),(1914,11585046203638290464813),(1915,16912736380),(1916,8043618171438351753274),(1917,963870379506655255),(1920,138554170458236),(1921,15436873824),(1922,16913318012),(1923,1035907084434268175),(1924,128658297012282),(1927,990912328974811250),(1930,1117024661197946937),(1931,1139543212648112304),(1932,54408192818277211983061025),(1933,9150666047630171045977),(1934,981871590654828571),(1935,1585320401054195729),(1936,9298240006262598221958),(1938,1139543212648317146),(1939,819734300642762767),(1940,56825306493165181198278796),(1941,123155906150433),(1942,1139531116342124698),(1945,9335169515515353694236),(1946,15705358519),(1947,15436562490),(1948,15436283928),(1949,626472622171607639805522198643),(1950,74962293205176722878677106),(1951,27506087995559712257204238),(1953,126456119361560),(1954,76473450479738993235148974),(1957,16644882552),(1958,15436824666),(1959,96718677800160054364004384),(1961,1053963273782313099),(1963,9298280541411915989107),(1964,8560329700476840386743),(1965,8892371093803612315831),(1966,990912328639283339),(1967,8855419042361449373723),(1968,1053963273782337650),(1970,309521584070553915114385768480),(1972,131953878229050),(1973,16107651130),(1974,1013430876934234265),(1975,15705260122),(1976,616566985868164852638689968280),(1977,131951999811617),(1978,1302574),(1979,71335294236808805858263178),(1980,1966263),(1981,1116971880478400527),(1982,15704997946),(1983,1558366973212639306),(1985,118761685377159),(1986,16913350780),(1987,138554572243023),(1988,16913399932),(1990,1139547609688113333),(1992,67703092876674571866161166),(1993,1008926173902356513),(1994,136355548954703),(1995,11879669806),(1996,1080950779504091151),(1997,1053965468711075873),(1999,123154966626337),(2000,131956428505167),(2001,132503030800430),(2003,1917087),(2005,9187564043226314383574),(2006,55312968343251016309014559),(2007,121510666264714),(2009,284753715308032908034016804895),(2011,9335169526510873321587),(2013,1139534415279677597),(2014,9187577559522083528914),(2016,9335174030110903509208),(2017,64987511238522682488291475),(2018,128658297323616),(2021,277331515939638287204440408098),(2022,1139531664151781490),(2023,284752808613717738307371589654),(2024,284752808613717738307371589657),(2027,1000285777286429109445917474850),(2030,9187537018878160076914),(2031,427413762655321143917864083924467887513646),(2032,1035907085977788447),(2036,1008926727483818098),(2039,16108011567),(2040,215421213946476432188386779150),(2041,309512515282083774287235506198),(2042,10469908508),(2043,10469826588),(2044,38386042735230309766337391595998986354),(2046,1121522765482598514),(2050,614091105937131996633853861981),(2056,1121528813870399702),(2058,37782510927659966658904096),(2059,67705675465906176311640078),(2061,1499200),(2062,76171514199764861837590708),(2064,131951596527640),(2065,16107372568),(2067,10604478497),(2068,94905288935630121780789279),(2072,9335110967620351402099),(2074,8117553800061971415155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563851 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c01a8b6506ad 0x6fc1e380950132 0xd9c2758c07048e 0xfac003811d0822) (w 0x215204acd49023a 0x266394880b03aa 0x612019c0331221 0x28ec2d4411d9586)) (q (w 0x6145148b6b0a22 0x91e2168095037e 0xec4348ac30381 0x702123c095048e) (w 0x274a08ec095023a 0x298c288811507da 0x45428880ed023a 0x91c00381bf023a))) (q (q (w 0x18e430d8f9a800f 0x964539845f08aa 0x10041e58265028e 0x18143f48f83081a) (w 0x91c08a814101d2 0x6fc51482a710d2 0x1fa2076c095000e 0x181479581158c7a)) (q (w 0x21a451480ed0a16 0x150a003c095000e 0xfe204ac49f02da 0xa9c00380951b46) (w 0x18f4302899281db 0x1c2a08ecf2b1452 0x3cac08e863d007a 0xf615380ed0ae6)))) (q (q (q (w 0x127c0b68467076d 0xb7446b40ed854e 0x3cac200803f016e 0x17422080e701d2) (w 0xfe42bc806d00ae 0x1c0df80ed0ee2 0xf451482a710d2 0x684073816e80af)) (q (w 0x1382076c06d00c2 0x2dc21080ed0a72 0x3abc3bc8401007e 0x6fc036805d0882) (w 0x1afc51482a710d2 0x23e401f8b7c816f 0xc9c0c0411d8aee 0x127c7e1811d033e))) (q (q (w 0x6fc05b83f901c6 0x28a41538869000e 0x5b41fc40b78d7e 0xf402b80b702e2) (w 0xada01ec007054e 0x72c008811f0a22 0x1c44f8757039e 0x6fc46f8abe8023)) (q (w 0xf4008856f193a 0x7045a28b6a8023 0x4601e801100af 0x127c02b856f109d) (w 0xe42008c03d0022 0x151201ec11902ea 0x1ca409640b78ade 0x16a42b48b37136e))))) (q (q (q (q (w 0x1ca444f4119837e 0x141c40f89b7143a 0x2dc01e80070232 0x47a05bc97d0226) (w 0x187c3c981d70d1a 0x1c05b817702d2 0x237c07040b7807a 0xf40038177113a)) (q (w 0x46605b849d037e 0x75c7118b451c7d 0x86410b821503b6 0x47601e80070f26) (w 0x17427484211301 0x4b60898511037a 0x47409689b70e51 0x26dc405411d837e))) (q (q (w 0x227c096811f03aa 0xf4003811d10aa 0x124408c8a93037e 0x29205bc1bf016e) (w 0x296008803d000e 0xd40898653067d 0x2f4728411987a6 0x4641e980351dae)) (q (w 0x29600880b7014a 0x6f4048857b115d 0x2940ec81dd0226 0x2dc0df803d000e) (w 0x15ec59040918022 0x2dc048817702d2 0x460038011007a 0xf61e98e510069)))) (q (q (q (w 0x24608986dd1bf5 0xd45fe84951cbd 0x29600383d30a16 0x27240bd8313033d) (w 0x125407280dd16be 0x1b7444f81eb02ca 0x6fc0488fa7014a 0xfec1bf83d1000e)) (q (w 0x2f476b40a5807a 0x2943298113016f 0x3aa052c03d06fe 0x4ac77340bd82ce) (w 0x44c04880bd0166 0x5946d34091837e 0x194c0df80711cbe 0x2f61e98035000e))) (q (q (w 0x82c10386190f55 0x3ca47bb87c281bb 0x118c06e816501c6 0xf4c01a80bd1f5e) (w 0x2443298007016e 0xdfc0388011014a 0x24451a8400816f 0x2dc1bf8011014a)) (q (w 0x3a847cf403d807a 0x36b201ec03d0123 0xf4c01a803d1702 0x2cc56d8a3a814b) (w 0x100205bc81f0b52 0x1a3451a80bd897e 0x26408f40dd8226 0x207c2d480b701ba)))))) (q (q (q (q (q (w 0xf400880a5037e 0x26423d83bc8133 0x71443b403d807a 0x18f4540409990a6) (w 0x2de53080a5935e 0x2b0c23d803d1ee5 0x39631e843281bb 0x2ca40c28b6b14c6)) (q (w 0x12aa06ec03d01ba 0xfec22e84611b4e 0x44e4d98f2a81d7 0x11f208cc03d01ba) (w 0x12ac48083fb167e 0x142c3028114823b 0x4b67958a2910d2 0x1fb4814891d0ea9))) (q (q (w 0x199c3e98af90de2 0x8fc24182f90cfe 0x40a20a0c3ad09ca 0xbc3a188830e9a) (w 0x3c1b282f91c42 0x504077810d09be 0x447c9803310d2 0x50601e8771014e)) (q (w 0x100423e8629024d 0x3a4030414788be 0x24d2074c605159e 0x184076805b0262) (w 0x3a423e845d174e 0x21a40df8c390f5e 0x3c51482a700da 0x51c08684df07f2)))) (q (q (q (w 0x464096814107b2 0x108400384150022 0x37443482a71452 0x364255405b807a) (w 0x11f41fd806d81d6 0x16c272823f1836 0x21a40df814107b2 0x10840038415054e)) (q (w 0x3740088119025a 0x37479580c5007a 0x37f461c405b807a 0x349c0a38ca71966) (w 0x19425740c592fe 0x16bc2e78b4d07aa 0x190c7cd80c51872 0x1c20a8f2b12fe))) (q (q (w 0x21a41538a290842 0x196008803d01ba 0x19422f862508f9 0x3cac08c86431f36) (w 0x374210805b007a 0x181431e831a80b7 0x28a4434805b0a16 0x16e01e80dd1e56)) (q (w 0x19601e80dd0259 0x8a455083a51561 0xb0c08e8c1b00aa 0xb940538493097e) (w 0x1d9c0b0860508f2 0x13844418993079e 0xd401782750126 0x190c3258dc31f36))))) (q (q (q (q (w 0x21a40df863d0c8e 0x3cac0088f930066 0x1c1fc806500b6 0xf406e8a29054e) (w 0x461618034800f 0x194003810d09d1 0xf406e886900b6 0x28a430287d8800f)) (q (w 0xf400380dd1e56 0x19601787e080b7 0x21a44958add112a 0x374003805b007a) (w 0xf63238dc2800f 0x4345bd405b9e56 0x100406c8eac8127 0x434071889509ca))) (q (q (w 0x36678c8034818b 0xd206ec63d1e55 0x188c79540e985ca 0x45449240eb800e) (w 0x2ca2076c0eb08f6 0x21e440b80e581ca 0x3b60768b6b01d6 0x3ac07687c1016d)) (q (w 0x2dc53180b8816f 0x171428885a90f36 0xf3407680eb037e 0x8641964007800e) (w 0x2e63158c34816f 0x1654075cfa71f35 0x15742f0859e81db 0x2d1c00d8346822b)))) (q (q (q (w 0x6e081870f0306 0x1d8c36a83a50f6d 0x167c4fc87ad0cfa 0x47649880ed0233) (w 0x4744e0867f13f1 0xf0a08ec0ed0a9a 0x17bc3e5412d8c8e 0x50646580348263)) (q (w 0x2efa0a3c6a91255 0x5967e882f908d6 0x15f20b3c5af1e49 0x2f220b4c54d1f9a) (w 0x8a45d6416f82c2 0x5d6609859e82e3 0x1bb43c587a509ad 0x341456a417793d2))) (q (q (w 0x10a42fc41a1806a 0x2eac0af8014837b 0x1d8c38c870906c6 0x23a4483889b1226) (w 0x3dc65a85990f22 0x1c5c3ac801482bf 0x1d1c0c1815d0e0e 0xd8c17c8e2117d2)) (q (w 0x25ec49488f3121e 0x57e07b815f1152 0x1ca0e0c48317dd 0x3bcc33888bb098a) (w 0x18f4760407380de 0x1caa0eace2915c2 0x243a0ebc2310386 0x199433182f9090e))))))) (q (q (q (q (q (q (w 0x7ae1eb8fde83b7 0xea412542199c42 0x4040e183a10426 0x1d8c38c89750366) (w 0x167c0ac815d0f5a 0x23dc79388070f62 0x242a118c8ef112e 0x324a123c90d02ea)) (q (w 0x5d44b081770f4e 0x324a132c0230206 0x152432242759826 0x6c23b42b79792) (w 0x2b1446a82510eb2 0x20da00dc3ad05f2 0x86446a415182a2 0x8663b187490de2))) (q (q (w 0x206216ecb3d1aed 0x1662189c8fb11a6 0x40c320431b8206 0x2142193cdbd110e) (w 0xcb608888f3158e 0x21ac702810302a1 0x11ac2b841519206 0x1e3c62a8a03065a)) (q (w 0x198c3e987d10e32 0xcb624381510cfe 0x3be4066831b10a1 0x2aea19fc5570ab2) (w 0x89c3d9833f1bc2 0xcb432a86170b6e 0x21420a8c48702a2 0xeb41ad81cd0222)))) (q (q (q (w 0xcfe1d68af6865b 0x20da1abc4ed1971 0x35f21adc6551b12 0x1d6458943678012) (w 0xeb428c871086ff 0x58e0b18f4e8723 0x23a454c82311205 0x2082118c52511d6)) (q (w 0xede48f888f1762 0x1dac66f81631ef9 0x23ba1e1c5910fc2 0x58a05fc103017e) (w 0x13d459c416389ea 0x37e06f8074878f 0xbaa1e5c94f168d 0x371c365869d043a))) (q (q (w 0xf4e3128df915be 0xf5e6528b511bf9 0x240c4e683ad16a5 0x298c54443eb926e) (w 0xff62d3835487e7 0x2a24292851106a9 0x298c41c4355942e 0x24a40d381210396)) (q (w 0x265c2fd89fe8243 0x18d476389fe87ff 0x1d840f786ee881b 0x11c4b988570fae) (w 0x190c48c864b006a 0xecc27f81e683df 0x154c58385a10762 0x396c0f789210cfe))))) (q (q (q (q (w 0x226c483891f11d2 0x79e32785c71222 0x25cc02390050f41 0x265c3b5890313fe) (w 0x21420f7c64b006a 0x2cf41eb8ebf008e 0x18944ff854d0aaa 0x8cc28a8c8a87af)) (q (w 0x20ec6fe852510be 0x6ec02380970756 0x25cc1eb88f5039a 0x58432580351e4a) (w 0x120c0438f3e812f 0x10ec34284e5045e 0x3fc29284ed09fe 0x282c08e80ef01f6))) (q (q (w 0xbe41b2854f17d2 0x22d44cf8cdf13fe 0x58432180970c6a 0x35e42a68b50812f) (w 0x11c4ff862512e6 0x25c475892b0fc2 0x584325803503de 0x37a04bc9b303ce)) (q (w 0x1d1c1f18d570486 0xea41d381e50ec2 0xbe41b281cd17d2 0x154c46289ad120a) (w 0x37e0b0864b13fe 0x23d408ec3ad0399 0x37e0b080df1332 0x24e40f2c55313fd)))) (q (q (q (w 0xffc06f83d79256 0x26cc0f38161012e 0x11a43fd40978b8e 0x29c08186a70a6e) (w 0xf642438161079e 0x25c0038be10066 0x25e3258035034e 0x1d64404870f18fd)) (q (w 0x2cf42d2850483cf 0x11c7db8dfd1192 0x394a209cf2512e6 0x1c6c35586ad0f72) (w 0xbcc16882d513d2 0x31fc3b98ad70e26 0x149456188090102 0x298c4178a8905fe))) (q (q (w 0xbce44d89130c9e 0xbcc4298ef91c0d 0x396c20989210cfe 0x241c48f891911d2) (w 0x192c01a86430b8e 0x240a179c9b3012e 0xb0a17fc76b0826 0x362c223805d0ba2)) (q (w 0x1e345ba829115e2 0x4442d28b3d0dae 0x3edc46484130a0a 0x1763128f2512e6) (w 0x6ec14c8a631081 0xbfc02e8cdf163e 0x17632580350c86 0x289470284690a69)))))) (q (q (q (q (q (w 0x211c38b8c5514c6 0x27341f587750ea6 0xa460b089371206 0x122c3fb8719020d) (w 0x21440a8832d1bd2 0xd940888897120a 0x41e0b0864306da 0x241442880c31909)) (q (w 0x185c0e683df112e 0xfcc5f4415182c2 0x41c0a8811105f2 0xa440b086430c9e) (w 0x20c45318854820f 0x23ac49c81bb0332 0x58402e8291020e 0x25c2e389b305e6))) (q (q (w 0x41e23d86e880bb 0x1760d3809700ba 0x25e48882470a49 0x3cf4404876700c1) (w 0xb4077810d03a2 0x20bc04b80b3047e 0x71c0a58655002e 0x59c490855313fe)) (q (w 0x247c48c88e91cb6 0x190c48889131136 0x5e325805d1882 0x149442080ef1901) (w 0xe942c8850113b6 0x2b0454d84b30232 0x5a471285330bda 0x27fc58f854d0afa)))) (q (q (q (w 0x39e431a87e119be 0xd4321816703de 0x584325805d1882 0x7944824061802e) (w 0x9e440d410d91ea 0x13b44bb8229047e 0x26642d78bc9150e 0x40c11f852482a3)) (q (w 0x3fcc0a8416981de 0x5461b2816102d2 0xf5a0ccc6430819 0xffc086819902a2) (w 0x310400b816100c2 0xd5200bc64b00ba 0x36fc4ed87590e1e 0x2112030c1610756))) (q (q (w 0x210435e83a50966 0x584030886514c6 0x298c43240619efa 0x3fcc6428a890186) (w 0x1847c2872d075a 0x22d466f8b1f02c2 0x5c11c87e11efa 0x192c321864f1882)) (q (w 0x11ec4c8401780ba 0xcba030c16701da 0x129c68c8a8f01aa 0x17ac079803f10c2) (w 0x16bc6d083f7085e 0xec06a8124821b 0x172c29381490286 0x17b4529830901ce))))) (q (q (q (q (w 0x16bc6d0810d1856 0x1c0df88691f36 0xf3c030847b204e 0x69c02e80170dd2) (w 0x5e32580350c86 0x8a442e86910465 0x355c41480ef1d2a 0x1d640c18a051c42)) (q (w 0x11c4b988571bfa 0x23cc1b282f91e4a 0x11dc286800080bb 0x106c25a8a9d0d26) (w 0x2c1c3ad80ff039a 0x2d2c1d681571786 0x1744c4867f1e9e 0x22a41e788f306ca))) (q (q (w 0x1764c3890f12f6 0x1860d381211f25 0x1f8c1148279001d 0x14941a2823f005a) (w 0x5a43ac81630306 0xeb447987b706ca 0x59c4bc8989079e 0x261c030805d0472)) (q (w 0x5c48789291ede 0x23ba00bc64b006a 0x176492896110ae 0x25844778f4f12c5) (w 0x289a030c9251216 0x362c2fc82c5074a 0x3b643c38c8b0b9e 0xf3c01a8f2509da)))) (q (q (q (w 0x21641d283d2821b 0xab4158839b1a6e 0xd44a989251f22 0x13d408685248243) (w 0x242c49283cf0242 0x254c4b081a71d92 0x1f0c620410d802e 0x398a086c10d0243)) (q (w 0x1b5c23d83a51d02 0x3edc46485050b4a 0xf3c01a87c31b3a 0x24944858ec9021a) (w 0x25fa086c017034e 0xf4c36b82bb1766 0x37c2092c62500ce 0x326c4bf86d50466))) (q (q (w 0x149407781250b5a 0x282c5f483a5110a 0x23bc3a582f9039a 0x24944858ec912c2) (w 0x3f5a0a4c017034e 0x70c12589750752 0x4340a441518742 0xf3c0e688ee821b)) (q (w 0x25844b181a1075a 0x69c492890b1d92 0x37f2086c017021a 0xed20a4cca51f9a) (w 0x21645938dbf0c16 0x3b620b1c95b0afa 0x2b0454d81190b2e 0x3f342998e290bda)))))))) (q (q (q (q (q (q (q (w 0x27f44b0895302c6 0x2cc023816712b6 0x58c1fe826882c7 0x12cc5d98a9682c7) (w 0x276c42c8229074a 0x1494081834b150e 0x3104477874b02c6 0x242c76481670f86)) (q (w 0x43400b81a7124a 0x24947d6896282c7 0x16453189528333 0x256c2f2860110b2) (w 0x5a45028a65153a 0x3fcc3ac875b106a 0x23bc3a580610d7a 0x3b244b183ad0332))) (q (q (w 0x5c0d389251216 0x5c4a88163021a 0x3cac5318a80821b 0x5c0b1c1a71386) (w 0x4367bc8017821a 0x279c27f82d5140d 0x1520ccc0810f62 0x322c06284ab0986)) (q (w 0x1a7a02ac1f309ca 0x1c436c81a5066e 0x1543bc850b0c56 0x15440cc881d03e6) (w 0x14944ff854d0a9e 0x26841d483a701de 0x7245058843074a 0x43c42681cd157e)))) (q (q (q (w 0x5840d388ff1e2a 0x37c31e80171f2a 0x31600b85c71f2a 0x279c340807703bd) (w 0x25fc02a880f05b2 0x13b427f80ef1916 0xe94442852512c6 0x47453e8be9106a)) (q (w 0xbe40dd81cd0446 0x22844b088ef0e96 0x69c062895d12aa 0x5c0868f6b02c2) (w 0x5c4dc80171ada 0x3164fd895c80ab 0x1394240887300d9 0x146c0fa82251916))) (q (q (w 0x26844e380ef0a4a 0x2afc0e48a0b1086 0x43c42681cd023a 0x3dac0b088ff1e2a) (w 0x18f400b8055021a 0x4e2036c0171f2a 0x20d44b185250b06 0x6ec08e8a0b110a)) (q (w 0x23bc3a582f9039a 0x3dac0b0806d12c2 0x26e402a8017021a 0x69c3f44055802e) (w 0x372036c055002e 0x3760368055034e 0x258a06fc9fb00d9 0x2ca41128ab3067e))))) (q (q (q (q (w 0x290c0b0863d1386 0x26e40038be1034e 0x1b406e80df014e 0x5c5548055002e) (w 0x3c6c114830280ab 0x5a4007816f150e 0x26cc47f8f15157e 0x260c48d895d1326)) (q (w 0x15400b8f5f0082 0x10602a8017089e 0x8a45c2406d8c7a 0x8fc40d8a8709be) (w 0x13b455f843d02d2 0x1d2c1118a7d0a4a 0x3b244b0895311de 0x1044fd81a700da))) (q (q (w 0x5c227801700aa 0x88c292404180aa 0x5c0208aa880db 0x8e47d08f2a8083) (w 0x5c55f81d3034e 0x2aa2020c04100aa 0x167200bc041002e 0x3abc30240418aba)) (q (w 0x2d3202ac1f300de 0x10fc3bc40dd9516 0x39c01f814311ce 0x2c74260899c81bf) (w 0x2e4456f8f170802 0x4e64d9890a821b 0x6bc73584770a19 0x29642ce8801102a)))) (q (q (q (w 0x1d8404580810e1e 0xeb446a8a510eb2 0x15e46d28b4c8287 0x7c0e1416f8c4a) (w 0xe1411382b50f66 0x151424186670cc6 0x2a743aa854d0333 0x5740ac873515f2)) (q (w 0x2a0c3ac875b0296 0x258c1d68d5d00fe 0x25ac42c816f1566 0x22844b0880f0596) (w 0xf3c01a864b0106 0x5c2ff85c7034e 0x3b3c4fb407f8272 0x362c19185dd0582))) (q (q (w 0x130473d8295194a 0x2cfc59e86d70cfa 0x189423c87cb0802 0x5be32589611722) (w 0x52c0ae81590331 0x1c3c2ff81b114a2 0xf843ac8af90e6a 0x71e11380c88333)) (q (w 0x11dc3da8785022a 0x66404482b10716 0x2964362854d0ab6 0x1d845028af9153a) (w 0x14bc1f087590eb6 0x3f2a044c3ad0bfe 0x1d6436186c51a02 0x666388870f153a)))))) (q (q (q (q (q (w 0x15471480df06dd 0x1f40f981010a4a 0x34241ae88350386 0xd468084a9184a) (w 0x3bc1d688a112aa 0x1b1417a8fca81bf 0x281454e83870d86 0x35a406f87590eb6)) (q (w 0x6cc0a5815d02b2 0xab415481990362 0xeb404482c9058e 0x254c0b78ab312c6) (w 0x192c4aa88a112c2 0x4e403f83cf006a 0x5c2ff85c7034e 0x296475b407f8c9e))) (q (q (w 0x25cc01087610fae 0x10d42b040df90ae 0x2964201859d08da 0x1d841f684e90eee) (w 0x2b5c1f180ef0eb2 0x16744fa86aa82df 0x13fc1d886751906 0x13c43dd41df93f2)) (q (w 0x55c58381ef8bce 0x5bc16882d503be 0x27e404b84ed09fe 0x5c2e389210cfe) (w 0x23a448f889b1226 0x244448580811cb6 0x5bc06f88d682df 0x247c47489111012)))) (q (q (q (w 0x1fc32780171216 0x25ac7998b3c81bf 0x5be4108f7b0f42 0x15e44288a5d10ad) (w 0xe941d586d70a9a 0x37429241df8c4a 0x52c2ce8c930a9a 0x6b41a140dd8362)) (q (w 0x3c9c17c8365039a 0x8ce07f81c2844b 0x60c52c822501b9 0xf843ac87610e1e) (w 0x3760b7862503be 0x20461785791679 0x3744a988131c72 0x1fc0d3897305be))) (q (q (w 0x189459a82c501be 0x69c1ea80171722 0xa0403540dd80fe 0xe1c05080410dea) (w 0x281437d8a59045e 0x1d643af876102ba 0xeb446a83b714a2 0x3dec4e682f912d6)) (q (w 0x69c46089031042 0x284229859c80d7 0x11dc37d8a590706 0x1d7c3b084ff09fa) (w 0x2b5c1f187bd01fe 0x26b4411836513ce 0x71a050c905118a 0x8343c0825f0f66))))) (q (q (q (q (w 0x1284146838305da 0x39ac0ae855b0b76 0x6c43aa86c30082 0x1c3c57c8a9d14b2) (w 0x23543ac875b0ec2 0x28605083ad0cfe 0x367c08e81ad0285 0x69c03580a11e4e)) (q (w 0x2860ac823280d7 0xeb43268a05009e 0x1d6417c811d1696 0x184477874b12c6) (w 0x171c03588a112c2 0x19ca027c0170a5e 0x1d4c3728717045e 0xb5416881eb06be))) (q (q (w 0x9ac0e1873080d7 0x28fc106c0ff0287 0x5740ac806b1696 0x273417c82d1076e) (w 0x230448188211ef6 0x1d2035c1a71352 0x89639584171616 0xfb4272849f14e1)) (q (w 0x10c0ae87b109da 0x3ec07f82250386 0x35d45df852501de 0xbe41b282d105aa) (w 0x241446289ad1046 0x327444c40438b8e 0x1394205849f11f2 0x32ea117c4e907da)))) (q (q (q (w 0x8bc1188a9906d2 0x31fc64880ef10a2 0x201c16882d50332 0x17fc00b88970216) (w 0x37c1d6807f0c9e 0x13c411242318cfe 0x93420d81ff04fa 0x28fc65d8b070b72)) (q (w 0x8c417c836502ae 0x171c02183ad0cfe 0x193c027806b002e 0x17fc03f80df01ba) (w 0x4740d68b4a8087 0x10c7938d9f06ca 0x193c027806b034e 0x17fc03f80df01ba))) (q (q (w 0x19340ae80a08087 0x1d2c4b1811d1696 0x1ac02188a111de 0x193c2ff85c7009e) (w 0x10e06e80df00fe 0x12d420d8a9d0001 0x2c1c0ab804f8eb6 0xbe47a782bd1976)) (q (w 0x2a8404083ad0cfe 0x254c409899911ea 0x222035c98b132e 0x203c55989630596) (w 0x10c32589551142 0x171c06f80dd00d6 0x10e03f80170a5e 0x2cf43e38e970fad))))))) (q (q (q (q (q (q (w 0x1ae01084790f96 0xc843d9877f038d 0x10473584fd05da 0x2be44f48a590d5a) (w 0x1d643ae876109a6 0x14bc2e383e3012e 0x19fc4888913002e 0x12443024089923e)) (q (w 0x7ba050c14b134a 0x2c1c0ab84ff049a 0x167206ec67f1976 0x21c0f480df8a1a) (w 0x3fc73580a10362 0x1c4c3d380ef01f6 0x90c35589e914f2 0x2743278737049a))) (q (q (w 0xecc1d8889b1226 0x25c06e864b1242 0x1ac490867f0112 0x247c4748e5b1222) (w 0x17fc2e389131216 0x10c03f864f002e 0x2864b987a08113 0x240c3258021006a)) (q (w 0x2a644fb41ad92c2 0x361c2e784e111ea 0x25cc6c5878d0bba 0x23bc325803505ca) (w 0x15140a581ad039a 0x1b5c33e84c1074a 0x1f2c2008b3f167a 0x2e443128b3108f2)))) (q (q (q (w 0x22c203846c835b 0x89c3d981c309e2 0x151c24184350cd2 0x7be2ff854d0a8a) (w 0x1ddc57c8a590b3a 0x1d840a5815d02b2 0xbe446a82510eb2 0x7bc3634231875a)) (q (w 0x1dec3e787ed0512 0x1d443a78a050e6e 0x17fc12481eb06be 0x5740a583ad05f2) (w 0x9f410641eb82b2 0x5640f58a3f1696 0x8c417c85ff02ba 0x156c113848c83d7))) (q (q (w 0x7a42ce87b50f0a 0x3034043808b01f6 0x29643e781b1035e 0xfac3a9874f0e2e) (w 0x26a42ff852f03d6 0x240c17c89cd1182 0x71a0f5c9610c96 0xa3427a87b30f02)) (q (w 0x39ac2ad817d09e2 0x27a452c87550082 0x1d743b08af9153a 0x19fc47b87590eb6) (w 0x22c23b80de838f 0x2a640be8a5a81bf 0x6cc077822f0a4a 0x39ac0a7885101be))))) (q (q (q (q (w 0x1bc452c89e90716 0x1fdc3fa87f30e32 0x1cdc144827d0d86 0x340446a84a90492) (w 0x24141d6867f038e 0x171c47b88970216 0x239a0bec5ff0a5e 0x272a0e3cc9d1066)) (q (w 0x71c0a589e7141a 0x1494436869111f2 0x2774414822901de 0x60c5028a2f1c42) (w 0xd9417c83e30eb2 0x231c2a6868683df 0x3b740f980550b3a 0x29643ee8e6b0656))) (q (q (w 0x90c6ab87470306 0xea41d387370482 0x27432785c7074a 0x52c4d688c506ca) (w 0x89202ac14f10da 0x7c121827d0386 0x28145178e21070e 0x1543db87590306)) (q (w 0x17fc2e3815d02b2 0x26b4462836505f2 0x272c043814280ab 0x1d0c38b874d0362) (w 0x1cdc1218d570e8e 0xea41d380fb01fe 0x7bc02a81cd17d2 0x193c2ff88c5135a)))) (q (q (q (w 0xbe401a82e5013a 0x7a4286405586ca 0x3fc27f85b9010f 0x2c1c0ae815903fe) (w 0x28fc5a58cbb02ae 0x50e1d6867f023a 0x5f417c836500aa 0x2240d681eb0c96)) (q (w 0x193c03f8043013a 0x31a02ac5c7002e 0x3fc3a084ff0aba 0x2be465d8b0702ba) (w 0xbe41d6811d1696 0x1d2c55989630eb2 0x2554450806111de 0x193c2e381eb00aa))) (q (q (w 0x10c04481ad013a 0x13a02ac01700fe 0x32ec0ab8b07029e 0xeb433f811d1e9e) (w 0x265c4cc88f51542 0x2240d680551316 0x5c297807f0086 0x1762027cf6b0087)) (q (w 0xfb420884ed16b6 0x38844ee80ef0a4a 0xd40c189e90476 0x36b43ac875d0f06) (w 0x20f41f18579193a 0x39b202ac079034e 0x1f4c3a48a2f1b5a 0x1ed439582270cd2)))))) (q (q (q (q (q (w 0x1e0c00984770386 0x3cb42bc8c9d0906 0x52c0ae81591ad6 0x1e445c85ff034e) (w 0x104464f87de8027 0x14942bc8c9d0f06 0x282c1d289a11086 0x15400981cd0376)) (q (w 0x1e408788ff1e2a 0x18f42e38f95002e 0x1e602780431366 0x1a442bc8eb5038d) (w 0x8a4077885907da 0x28146ab8e211052 0x32203fc2f90306 0x1d43a187cd169e))) (q (q (w 0x1c8c393877f044e 0xe9c44286e50af2 0x1edc16982d7074a 0x13f403f875907c6) (w 0x88c53e852509da 0xf3c477874b05f2 0x22844b08dad006a 0x171c03c895d12aa)) (q (w 0x10c00b85ff0a5e 0xeb406e4079809e 0x23fc78a89c70462 0x18f47ca88b91346) (w 0x10c00b85c71ef2 0x230a03fc079009e 0x18445f875b0ca2 0x36b41d68035079e)))) (q (q (q (w 0x1fc4ae8ab312c6 0x35b4027804300f2 0x25c47440438086 0x10c00b83e71366) (w 0x704430404f9ed2 0x52c19c8b9d0202 0x37c60640798b5e 0x1d643b0870f14b2)) (q (w 0xeb420288d514a2 0x178422586ea80ff 0xf7c020824906be 0x1c3c54e87590f46) (w 0x123a044c4ef0e22 0x1e8c04bc785151a 0x11ac0ac80df08ee 0x2240d98c0d0116))) (q (q (w 0x27341d6807f1672 0x10144d488c11206 0x14944d980bf078e 0x5c297830f07ce) (w 0x3de403fc04f0086 0x2fc1e38f948113 0x1fc04480d70a4a 0x1fe02185af002e)) (q (w 0x11ac0ac8477012d 0x62c4ed87590116 0x23d455080bf1e9e 0xeb43258035079e) (w 0xc3c1f389990a4a 0x13c02180170a5e 0x3e8403f8997115a 0x52c69b404f80fe))))) (q (q (q (q (w 0x29441f082b10b36 0x340c03c861080ff 0x1fe03f82ad0552 0x3cc01285210801) (w 0x3274451823d170a 0x33a45cb88590a9a 0x962d780ab05fa 0xab468180791d0d)) (q (w 0x20d403f80ef004a 0xeb41ae836d06d2 0x22844b0896309ea 0x2964649402592aa) (w 0x1fe25480798ec2 0x1fc3a580251881 0xc3c1f389630a4a 0x242c2d78017083e))) (q (q (w 0x254c062802592c2 0x1b203fc043009e 0x257403f88ef01ae 0x13c4b08953004a) (w 0x9600b80430b5e 0x5da021c1031695 0xae4595404f8206 0x1b631287cb0c36)) (q (w 0x8a43e9874909ed 0x13a42ec866501de 0x145464d840b0b56 0xca442a88f90bd6) (w 0xbe403689390cfe 0x2d32036c90711d6 0x163444f407f8c4a 0x21541338c9d0efa)))) (q (q (q (w 0x24e433f83291aa6 0x34942a0849100fe 0xbe449b801700da 0x2f22036c90711d6) (w 0x13d408181a90296 0x23ac0a3806d0a4a 0x69c5698035119a 0x944958937002e)) (q (w 0x139424f889e80db 0x2263bc8dab06a6 0x22429284f504e9 0x2b4c46688eb028e) (w 0x69c036843f088a 0x24944958937002e 0x9d4475406d804a 0x149427a8ad3119a))) (q (q (w 0x24dc00b806d07ce 0x1f6401289251256 0x1502012c025124a 0x3d6c51688450922) (w 0x2fb472f406d956e 0x10fc222881f155a 0x3de41e7806d006a 0x3fc2036c017004a)) (q (w 0x2164531883506da 0x11ec40782cb12d6 0x4e432581a708ca 0x14941e78035114a) (w 0x1b67bc802500da 0xb046f98a6302fd 0x151460a84e51eba 0x21141fd85070922))))))))) (q (q (q (q (q (q (q (q (w 0x3dec15e40898176 0x15b423c886b139a 0x28204bca2d0ade 0x21aa010c021167a) (w 0x1dd44da884714c6 0xd404b8021139a 0x240c452810305f2 0x2652010c525123e)) (q (w 0x1d6427c8563018e 0x2c1c0a6808b08d6 0x62c3db89db1976 0x226c489861710a6) (w 0x25e490867f0206 0x1c4c24181891819 0xd64417804f0a62 0x13e490809714c6))) (q (q (w 0x13c42b806b03cd 0x242c4748e5b0206 0x22401080bb0a4a 0x5c01281a700da) (w 0x2c040688144809f 0xf141918d650cba 0x15140c68b7503f6 0x1b5c26084cf08f6)) (q (w 0x2cc403f8b3f167a 0x21b2035c98f0c4a 0x25e42888110086 0x25ac16882d50331) (w 0x11ec79388070362 0x73444b89050cfe 0x193c30b8097029e 0x258c2358566812f)))) (q (q (q (w 0x38dc17c8b4b1aea 0x25c531811117b2 0x8405d804f00d6 0x942ff80890a4a) (w 0x8603681a7002e 0x245c2228cd91765 0x2a2c2a38545105a 0x847b5404f850a)) (q (w 0x53c0e68d6e812f 0x15bc2b68e3d0c2e 0x18f44d0409d802e 0x47a050ccdb039a) (w 0x2ae08881f50376 0x28447788850399 0x13c2d4814b0156 0x73466d404f850a))) (q (q (w 0x28671e8617029e 0x3c82055cb4b1f0d 0x144420884e5093e 0x2ac0778a8919ca) (w 0x2840888c9d06ca 0x1b0a062c017004a 0xeb454e81570ca2 0x18455989630eb6)) (q (w 0x13c062895d11de 0x5c0128097013a 0x13e036802113a2 0x282c31e801300a9) (w 0x3dac66d836505f2 0x171c4e8804f0a4a 0x4e00b806d0042 0xf8c0fb82d9101d))))) (q (q (q (q (w 0x60c0a587591526 0x3a2c7108a0b10b2 0x23bc3a5810305f2 0x14947b5801312ba) (w 0x940368021009e 0xd940554013802e 0x15605081110206 0x23bc3a5804312c5)) (q (w 0x14947b5801300aa 0x1b401089d1009e 0x1acc4304013804a 0x862d78569188e) (w 0x2e7424b8889001d 0x10e422800f8b5e 0x2f6c200842b0ded 0x35ac03d404f8b5e))) (q (q (w 0x1560d386170c7a 0x1d645c28a8d18e5 0x18f401a87ff0476 0x15464e8f211b5a) (w 0x218424184a30042 0x2fc0078043009e 0x1b42d780d70a4a 0x15601280170026)) (q (w 0x2a34722817109b5 0x1d2c03087590306 0x2184241805511de 0x149405f800f009e) (w 0x4c2d7806d01ae 0x1565698013802e 0x5c01280890fb1 0x2152036c013034e)))) (q (q (q (w 0x15bc520807b936a 0x592044c5950a5e 0x24dc4188bd909f6 0x24e204bc8eb0206) (w 0x69c0358a6300f6 0x241c47582f90112 0x149408180970fb2 0x15446688eb00da)) (q (w 0x24944838025002e 0x4c80d40558026 0x1ac02187d880d7 0x5c012892500aa) (w 0x347c3b840138026 0x44a012c54d050e 0x38e2021c013034e 0x15659e8ca512e6))) (q (q (w 0x9f411284510199 0x1d541c386c30d5a 0xeb433f8a31049a 0x9402a87710b86) (w 0x1d3454e87590fba 0x1d0c0c18993006a 0xbe44ee863d0c96 0x3cac02180a71542)) (q (w 0xcc5f085ff0b8e 0x22b400382a707b2 0x4c0d381d31316 0xd473483f8804b) (w 0x33c4f8864b081e 0x128c29c89ef188e 0x23e42b9857910c2 0xda021c5af054e)))))) (q (q (q (q (q (w 0x1c743478e391422 0x16bc014803b00fa 0xa400786048053 0x22bc7d0830f16c6) (w 0x3cac0218c9d1956 0xa9c43481bf002e 0x1c0e981a71452 0x41a012c0250026)) (q (w 0x15bc04f4029834e 0xdc81089c2806f 0x15c01481cb01ca 0x9400b8013034e) (w 0x18f423c870a804b 0x24ac0d38a2911f2 0x39846bc4037924a 0x348a01dcb3d194a))) (q (q (w 0x6040cf80d5007e 0x5b407185450536 0x1c0df803b00ca 0xdc4958a2910d2) (w 0x4c01281a7154e 0x9449287d9002e 0x21842518064806f 0x19201dc5730af2)) (q (w 0x2a9c00b803b1956 0x94009892b034e 0xa45544037806e 0x4e01b8013004a) (w 0x164413240258242 0xde2928cdf0c6a 0x1dac7c283651ec9 0x326c3e5861719be)))) (q (q (q (w 0x153400985ad006e 0x4c55f8025002e 0x17ac5258b168077 0x16b464d80370b5a) (w 0xec47c8abf0026 0x69c06d8013002e 0xe745de40378026 0xee2d68c9b1722)) (q (w 0xfe29284f504c9 0x10e4cf88b5010d 0xfc01d81431f09 0x48466f82f906ca) (w 0x2afc3b586351efa 0x36c01b8013002e 0x167a01bc013034e 0x104735838309fa))) (q (q (w 0x4c01b87e0807f 0x106009876a806f 0x15e41ea8ac10291 0x15e0098f7c80ab) (w 0x3d4c104820b1a81 0x19624e85791956 0x210452c8a6f062d 0xeac3f886bd0ec2)) (q (w 0xd940d38865029e 0x104402a406b8c86 0x263202ac0d700ca 0xc5c5d1877908aa) (w 0x1af44ed883501de 0x12740d38d69110a 0x69c02a806b06ca 0x3fc0d9405582f2))))) (q (q (q (q (w 0x1ae06f847700cb 0x6c407f80fb0ed9 0x22d401f806b13b6 0xd943218e6b133e) (w 0x29643ac870f075a 0x2c9a01fcf4f0ec2 0x35a476f8cf30c06 0x1e5a035c1a710b2)) (q (w 0x2fc44ed406d9d22 0x1ac036814b1d6a 0x2a7452c803f12b6 0xeb47a7875b0ec2) (w 0x12741b280551f0a 0x15e408c403f82f2 0x40c1a58b3910b2 0x149427a8cdf06ca))) (q (q (w 0xdc0128057007e 0x15602080170026 0x149402a83c31f09 0x4c00b8057007e) (w 0x18d40128041006e 0x36c0098abf0026 0x1f8201bc013034e 0x5a01bc0370026)) (q (w 0x1d1201fc0370176 0x62c0818d6908d6 0x337c17c8365039a 0x2e7c1d2876b1efa) (w 0x112429284830982 0x69c5c8803b177a 0xdc0128013002e 0x34744324041807e)))) (q (q (q (w 0x73433f875b029e 0x337c7c282f90f6e 0x10430b876b1efa 0xf7a020c0250026) (w 0x1304224405594d2 0x2e4401d8b9f177a 0x3df45a58f848077 0x2a2402a83a50076)) (q (w 0x1040888a6317b2 0x940098037002e 0x960098abf007e 0x4c5f38b671089) (w 0x2afc00b8025006e 0x5e00987e10026 0xdc00b8029157d 0xf3c79d40178026))) (q (q (w 0x5c67b80170b66 0xf12012c0171362 0x181429e8d65066a 0x18940868adf166a) (w 0x5c79b40299662 0x3c0c0ef87da806f 0xb1417182e502de 0x2f6c19d81a70052)) (q (w 0x3cec0848025008e 0x99c31286151e4a 0xdc00b85b31676 0xb8c0338f4a8053) (w 0xa42bc8b3d1402 0x16cc79d8b3b1e4a 0x26c40128047002e 0x3ba429a4025802e))))))) (q (q (q (q (q (q (w 0x274a014c90f0caa 0x96012803b802e 0x1d8c1e78cf500c1 0x1d5458387f706ca) (w 0x3d2c33f8ac9006a 0xfe79b8f05075a 0x372020cac91881 0x22c447d823106ca)) (q (w 0x1561d686471336 0xbe42e48183145d 0x256447788bf0eb2 0x674020805500c2) (w 0x3c0c33f83ad007e 0x5c79b8f051e96 0xee01d864f004a 0x9600b80251e02))) (q (q (w 0xfe00b803b12d1 0x106c07f8d1d0085 0x2c1c3ad815d02b2 0x4740ab8d211696) (w 0x342c17c83651e9e 0xeb401f867f1e6a 0x5c01d8f09004a 0x9600b803b1f8a)) (q (w 0x20fa01dc0171e95 0x17e201fc86314c6 0x634796404388ea 0x1fc1e284c11872) (w 0x10c08b8b3f167a 0x3edc6d088c90a0a 0x5c2d986251e76 0x10e00b8f05004a)))) (q (q (q (w 0x274c02180171361 0x18845824043802e 0xdb47a18bd880ab 0xa2c0b0800080af) (w 0x106c0fd84a1030e 0x2a744f486ab08f6 0x16ec22885a9140a 0x1d6c3ae854d096a)) (q (w 0x2c1c58284ed0eb2 0x69c02b8d210952 0x19fc2ff864f0b2a 0x7fc1414001875a) (w 0x1b0c36284510fb6 0x193c46a875b153a 0xdac1b483ad0cfe 0x9f44aa8c4a80af))) (q (q (w 0x6c41c58f070096 0x1bc40d38ac90f8a 0x80c332406b8e32 0x11441448c950402) (w 0x1f4c3fb86c30d8a 0x69c02b847b00d6 0xeb433f85ff0c9e 0x5c0128043006e)) (q (w 0x15e01d836b06d2 0x80417a84890619 0xe24355847b0516 0x1c3c50289e90f8a) (w 0x12d43ac875d08a2 0x34842548b07160a 0xeb40008a6300ae 0x69c01d867f006e))))) (q (q (q (q (w 0x26c40218025002e 0xf3c66e4001802e 0xee4eb8a1306ca 0x1e7c0b0814f0ac9) (w 0x106c25082730516 0x28144f486ab0ca2 0x1d643ae85bb08a2 0x12a45838b05096a)) (q (w 0xeb4511803b1a42 0x4509867f143e 0x5c01285950086 0x542000c01715ba) (w 0x15b4364402580ee 0x16f42dd86c28077 0x15e63088448087 0xb8c033810b07e1))) (q (q (w 0x1b5c6fe866b078a 0x18940598b3d167e 0x26c47928ac9006a 0xd9467a874a80cf) (w 0x1d8c5918dc680d7 0x324c4fc87ad0cfa 0x19c29284f500d6 0x3c0c31280351a62)) (q (w 0x402089b11592 0x944034067802e 0x3f40808763112e 0x2f2c3d685bd0206) (w 0x13d464989f91792 0x15e3128056804b 0x400b80671362 0x3c1400b8f4b13a6)))) (q (q (q (w 0x52c2cd4067802e 0x2fc27a802500db 0x77c1ef8fe90a4a 0x15c62e8f030c0a) (w 0x26c4020806b0c4a 0x19c00b80371e96 0x3c1400b89d30002 0x1d6c0304025802e)) (q (w 0x6841d683cf0a32 0x3d340b089ff0002 0x1afc00b819d006e 0x298c7fb4041804a) (w 0xc0435e8a89007e 0x1cbc39e826b0422 0x12c06180d30006 0x40a41c582010182))) (q (q (w 0x3fcc3ac8019140a 0xf3c03584a9190a 0x3d340b080411e06 0x3d2c56481a10bfe) (w 0x1afc00080171362 0x193c01b8025075a 0x164a001c01713a6 0x1a4191877d0b02)) (q (w 0x2e24e800b00be 0x1e5c33b854d187d 0x276c1a1814b05de 0x1efc5e14019893a) (w 0x2d846b284ed11f2 0x3bc4f5858f1746 0x69c24e81790032 0x1d645028183075a)))))) (q (q (q (q (q (w 0x66254875b153a 0x13d4020c06d13b5 0x12a400c8525017e 0xeb478183cf00d6) (w 0xdc01280031e96 0x5c58880170002 0x15e0a589da8097 0x149427a83270081)) (q (w 0x342c06b8f4f06ca 0x12c2d88fc51e6a 0xeb400b81a71e96 0x40018037004a) (w 0x120c46888348083 0x15bc0fb85451e0e 0x52c3e28a9314c6 0x2a3405f89db0366))) (q (q (w 0x643ac85250e1e 0xd41e7806b0952 0xeb400b8f4b1592 0x40018037004a) (w 0x5c4d88041034e 0x2b72000c01713a6 0x3c0a000c001002e 0xe00081d3002e)) (q (w 0x274c0b18647007d 0x5c00181cb038a 0x600b8add0002 0x258c4118ee50f61) (w 0x1a5430240039332 0x8d200bc625125a 0x17a430286f70a12 0x30643148a8e8033)))) (q (q (q (w 0x36046b182fd18be 0x962f480f10b5e 0xf8a01bc6950801 0x192020c36105ae) (w 0x22f4399404b8116 0x189461a405f8172 0x19e21f88bc80cb 0x2b3c2a285471836)) (q (w 0x1ae11e8e1480d3 0x4dc45e8e0109c9 0x1ac75a407797be 0x322203dc5e900d2) (w 0x18ac6e4407f888a 0x37f2043c8bd0d62 0x2ab476d820b00fe 0x17c43e5808717da))) (q (q (w 0x311c2a3407f8bde 0x238c76d8e288113 0x17c403f80870f96 0x2d462d407f8bde) (w 0x1ebc71483750c56 0x2f8c22285471912 0x2ab40338d24810f 0x21c60f829280cf)) (q (w 0x2f8c03388a3088a 0x3d62033c07f00d6 0x1fc03387cb0a26 0xfdc2898a1a80cf) (w 0xa3c56f406b87ea 0x1fe7a28b3b1dc6 0x2e32043c4911899 0x1a0c7de408b8a26))))) (q (q (q (q (w 0x109204bc49d0d12 0x27624e86890d06 0x17a400b85ad0031 0x36c4319878c8033) (w 0x3a4c10f8c3706f2 0x2862f4810b086e 0xd7433e80551b61 0x3a4c618821f075a)) (q (w 0x34b202ac10b120a 0x138407782290906 0x17bc2058aff0bb2 0x1ae40c888da8157) (w 0x2a2c24884d10c5a 0x10040b5869513da 0x2f6c0cb80b98f96 0x82a05fcbdb117a))) (q (q (w 0x305426582c11eba 0x3062488de709ca 0x3045c585ef0801 0x3c3c2048d328183) (w 0x1274379845d07aa 0x277c105406b80d6 0x9140fe81d68187 0x13a42488324818b)) (q (w 0x3141a340c789ca 0x31617c8e2102b2 0x3c7a064c68b18a5 0x314303874714b2) (w 0xc52062c15902ba 0x31a066c5eb0bee 0x113c6b640cf8ef2 0x941f384e681a3)))) (q (q (q (w 0xb82069c0350f86 0x15e41a640d58ab2 0x9fc3048c4a81b7 0xccc0268245063e) (w 0x6d47108b53071e 0x1c643a486f11572 0x302c3c887890b6e 0x40c276858b196a)) (q (w 0x29c17c800717c2 0x2e3c240404d82c2 0x27f40768aec81bb 0x3362d780cc81c7) (w 0x16bc007841f0801 0x3b624f81f881cb 0x151c2418bf71665 0x3b43ab84450a82))) (q (q (w 0x127c16084e481fb 0x258402c8a5a8203 0x3f651080fc820f 0x28a086c12d0b69) (w 0x1b840228b2516ae 0x43e13680348147 0xbaa089c23b0069 0xa8c1ea41178546)) (q (w 0x47615f80348233 0xd3a090c2a31605 0xa8c390412d8546 0x4e61518b68826f) (w 0x35120a1c2a311b1 0x368401a41458546 0x5261518e30828f 0x1fa0a6c2a31bc5)))))))) (q (q (q (q (w 0x39a401a407f8546 0x5465338034829f 0xd20abcdd30069 0xa8c608415d9522) (w 0x5be6c3803482cb 0x94a0b8cd190069 0xa8c7fc41778546 0x5f61518e8482f3)) (q (w 0xd20bfc21f0069 0xa8c32441818812 0x6261f48034830f 0x68208dc2a30235) (w 0x42401a418b8546 0x9e01380348213 0x38a0c6c9730069 0xa8c06940e38546))) (q (q (w 0x33615180cc81a7 0xd2050c0a10069 0x1c5f0403580aa 0x6462f9840080ab) (w 0xde2f780370d71 0x16ba0cbcdfd06cd 0x2b2a0ccc5ab1d8a 0x15ac02a41a18002)) (q (w 0xeb4440891d160e 0x3dd40d041a79122 0x6a63028fe88343 0x409a0d0cac90341) (w 0x20d20d6c1bf104a 0x2ca0dac85914c6 0x61202fc05f013a 0x6b4291851f08e2)))) (q (q (q (w 0x2ce1ca8250813b 0x2640e7870d1011 0x26dc5b5409990ee 0x147c2d4856f0ad2) (w 0x61600381bf0ed2 0x66a04cc099120d 0x281477a419b86c6 0x29ac81441ad8942)) (q (w 0x1fb440641bb942e 0x1d4c5028a590eb2 0x3240c886ba8383 0x3bc5dc40c9925e) (w 0x1a5c6e341918046 0x3e8c53981c5874a 0x5ac1338f17070e 0x71e20f86251676))) (q (w 0x22f45c680870801 0x5ac7cb8f168397 0x73e20f86251676 0x10042fa86991c51) (w 0x24bc35c8b8d0d76 0x1d7906a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,623989487689348242624156991519),(2,1058472916696178721),(3,1761313),(4,98967590600839),(5,343044673616614768745893196732674589417586),(6,98967590600843),(7,71032915284526946693070962),(8,792727004046802990),(9,1117021915707818015),(10,29233222134314316329594321042099601097795785900042),(11,9335174030111172001937),(12,9335174030110902853747),(13,37361029557394780168056576227783341733437218488351),(16,343045836792535510081774765780566616981618),(17,14362787926),(18,9187564045425673191538),(19,72846451362691256219451425),(20,856722215074999740898906423327),(22,1058472920454586482),(23,1058472915823763489),(25,1008908581716049953),(26,41875732783973080378949131845891375136),(27,76473745618639723924390072),(28,30908242676918713102727459530913218592),(29,9335110970919221911666),(30,1035951070201372705),(31,8892366595144202551320),(32,11806425149669825126432),(33,208915598712892),(34,1121528813467697312),(35,139104395567159),(36,71946777681972486200700469567958466566),(37,10551893424771143294983),(38,537320987417808501891636928543),(39,76473229100791863598284914),(40,19109802617489906538005272892369387551),(41,4462669911486872341406305186078859),(42,704545),(43,46848273857043228877119510),(44,1135026959375114318),(45,126458870874145),(46,792358098851404558505704276000),(47,9335174026812301434994),(48,96723363845178457974226976),(50,9335174030111171903602),(51,5132066194896352021163600342048846),(52,5111783787106236708159583228739699),(53,41377110001515992673089552747429347442),(54,794823697488902752330318045206),(57,616566985867926131068355354738),(58,767611684168065468537604784168),(59,5111783787106089062127956420378739),(60,1445722007349682208),(61,343046002966317392799689161210119089709134),(62,8892371075658583056529),(63,9335137998015013797935),(65,86871082655759),(67,9187514497032605311176),(68,76171182131347190535766170),(69,9298280541962410467443),(71,326707297479799010224456539914513796038687),(72,123155973799969),(73,1035946122064060530),(74,8117553798961654112403),(75,9335174030110098120818),(76,9187491960888700125217),(77,86871284777103),(78,1139547610023182369),(79,123709823328401),(80,76473745654668518660423726),(81,76171514199761561356320798),(82,1080950782457421857),(83,12214255649),(84,284745856257174233466464870422),(85,616563963000163946005651013687),(86,8855446079355464384624),(88,8117414166479464726673),(89,170160293405061113285312615736215647551514),(90,9335174025161289031864),(91,9298275986130812846194),(92,5132066194895909285795033840681146),(93,132506252452059),(94,121510196510920),(95,626472924181683600182006702266),(96,5111783784083626957172986143670387),(97,616562754185024769432535253106),(98,86062534560687482812997661401618186789606775704379398),(99,8523382169133892862102),(100,9187564028380088311922),(101,9335174030111171895410),(102,72846451641938078321229871),(103,8523382168583398432918),(104,131956025999456),(105,1121528813869482031),(106,4612095891077415190557),(107,8338914727845095194738),(108,54408192741708868270538785),(109,1139532216457740321),(110,8855450586256713711760),(111,3925101312742167678801309775330626084567998479),(112,131951194357894),(113,128657893220385),(114,596758131850837812301245366386),(116,132503030603822),(117,128657893703713),(118,986407080079597715),(120,1121525515335147634),(121,127008761258150),(126,4125957765538992014025039784228984939442749470),(128,990912329042026643),(130,5050916748228279694518374927654944),(131,871585959134110333777847369760),(132,1062978719373680686),(133,14564114486),(134,1035951073960067161),(135,129204227498030),(136,123707273224246),(137,127004801294382),(138,1010265462141132823407740248096),(139,797231703320035375),(140,102266796490799),(141,1080987620257710127),(142,11476983854),(143,123709487775768),(144,833263249386504239),(146,2821381867769869709622596299067617840168624160),(147,41377110001513574599895724425747832977),(148,5050924178894372086485868834422816),(149,1139532211961094177),(150,75264524660127114650861615),(151,4766938253766190357717882698653718),(152,9335174025712856965339),(153,1058456975187476648),(155,8560329705972183662639),(156,71032730754029767500193839),(159,76171514199764861501964403),(160,1121523314097201198),(161,8670987639222432776239),(162,8523413684433464639535),(163,1085496717980573742),(164,75264524642109965081051183),(166,8707921672960638025775),(167,1058470171943985198),(168,8782704277641641174659875488391190),(171,1121523315976249390),(173,14942272545964605792262),(174,1040455773166034990),(175,4422025862301046253849942012715033),(177,132496385908767),(178,797231153564221487),(179,9335137998015349604466),(180,71032915135853724371771415),(181,9335174027361318961352),(183,1139539913509019694),(184,1044962122310950958),(186,29319698144468332349489183),(187,75264524664630714949877807),(188,38386042735230309766233806054984925231),(189,8671010164365583343730),(190,8560329705972183736367),(191,9187564043225642967086),(192,9187564043224904507438),(193,3383607),(194,75264303254155632900464673),(195,86869069389854),(196,71032915284528045935706158),(197,9298140900126116544543),(198,9335137998015349202990),(199,309514329667081494149980225567),(200,9187491974084450500631),(201,9187564043225575891120),(202,5050916748228279694518374927663136),(203,8523359631341660733606),(204,916146661986501892092209881143),(205,19647073935783407774810137),(206,1135033564565086301),(208,16644882618),(211,2810198824240287482169650785432432612395638814),(212,8892339570255488254066),(213,1135039062123225181),(214,68623667182174859123574526721586061362),(218,1085491210489135128),(219,75264524664630714949877933),(220,10201473048),(221,2535526531840143661293822783258655),(222,1139543212648243388),(224,6389575557072351248608943141249056),(225,1823976541990764550),(226,9335174030111171584061),(227,52177330900754657899830492637876863022),(228,39881261899389527615064919489227513878),(229,623997044324469261068536479859),(230,299616248522722925113529073690),(231,76473745654670720637820974),(232,3579082724898160951313),(234,1121523312889266344),(235,5111783787105092798331985515364376),(236,123155772538913),(237,916141522391061676920597569591),(238,123155772473377),(240,711652313672458273),(241,123155504037921),(242,37782510941178460310331418),(248,1085491219952558233),(258,91819019944070),(259,94018043199622),(261,124804368777350),(265,14905419600110310195234),(266,92918531571846),(267,95117554827398),(268,589389831027239135962893374267281216110614),(275,194620672491619),(277,8855473083357954695207),(280,1440709695088790139687676128870689772489472016629585149983),(284,1058472921126355058),(287,1058472920454709362),(295,75264155639660752584114328),(296,284745856294081232413839851546),(299,14228750535),(301,1139547611097399374),(302,127006882013353),(304,981886977643372571),(305,767579045237236939775961128998),(312,118207701319704),(323,9335137991967364071457),(329,1058470170803470504),(333,581898015048859899945064489075),(334,127008157278374),(335,1121528813869506649),(336,76473265746556739791331473),(338,6369444173129812637842476311650351),(339,123155906789409),(347,36558212231945481790115630299211882518),(358,34155733468816078933450784),(359,15053047625036465766440),(365,136904768463029),(366,626470506329994801637519245342),(376,13651694059682269716535),(381,11437499269896189689875),(386,9335174030110031011954),(387,102816485367922),(388,9150643533480057020530),(389,132503030833198),(391,9335137998015349612658),(392,837769598330101906),(393,5801338654073886930349219314401311),(397,284753715345052498620269723679),(398,1139547609352282265),(401,66499000698567076326113426),(404,4612122900030191558685),(420,1121531011081502901),(421,26296534919090934823247901),(424,76171514199764864320847987),(427,846816881335075775312286113862),(429,37222805907832086584262199461485469718),(440,9187564043223428407410),(441,9187564045425672847533),(447,1855580357618270240),(454,1121528813869989997),(456,710615365687965782955581202463),(459,9335174026812032729202),(460,11806749441829015871520),(471,594258977182804472331392925718),(477,13651113095329869389874),(478,1966239),(485,26296202859673312393682958),(493,4125806661722910743014263376384913609589063714),(494,9335156015162772258989),(498,66499000662538279307149450),(502,1040450275608019079),(503,9335174026812368273522),(512,14228750536),(514,3579060206902842753046),(527,1085496717980950733),(531,136355549880488),(539,9335174030110903435433),(540,8670960626971792859293),(545,124252666609715),(550,1032495794575179479080858001434),(556,129207784546474),(571,15089702383366206349318),(578,14942074387581001416719),(583,846853145309220564801958363154),(587,120410819158130),(588,29318849468124207614500886),(589,117112149532786),(593,120410684416114),(596,11806479192865622130720),(600,9187564045425672822929),(604,963870386419859479),(611,75264524642103368145567896),(625,1134992873239355453),(632,14942425704640249831496),(642,1139543211977146528),(652,1032479775902164654429017956383),(655,136904298930380),(658,14362820694),(660,12618009843414642122777),(661,963853890725093465),(669,121510397894811),(687,8671010163816297185394),(706,203965917265952),(717,794823699591872109683300106262),(721,1139534415347245171),(726,15705333875),(727,129208120270962),(729,15436898419),(735,27506087995559712257204246),(736,61356343022191452939870230),(751,5030631862445970836595770831593519),(753,626472924403049035414726164632),(764,1139543212648104124),(766,8154447287109207785622),(776,18136064199188913963876374),(779,138550948626493),(782,9187577556224219463794),(787,623997044324473767417009537139),(791,1058458625931321514),(794,15705309280),(795,1135039063399170220),(797,2398324453952576544793),(802,29319698144469982288011286),(810,981886983817388059),(812,2398324453952106733582),(813,9335137963375833579550),(815,41875712444584986988392238206501191712),(821,134705409843314),(822,9187537021624724111406),(823,27505276271257128777539606),(824,1121528813870096557),(828,9335070435223637811314),(829,124258908258418),(836,139104933027954),(837,136905641074802),(839,76171477279255116050219122),(840,1040449724912812182),(848,1135041810500321395),(862,2398346975798534291481),(877,8670960626972396986483),(879,11843201539279130345503),(880,1121528813467205789),(881,3579060206902305873945),(883,9187564043225643016345),(884,1085454381278830623),(886,3449143),(888,3547451),(891,127558852821206),(892,5111783787106089084667397584535667),(894,76473745654662473360932978),(897,14564360395),(898,8117553798412569755763),(900,3547417),(902,136904298438801),(903,3383583),(906,990912328974901402),(908,3547423),(911,14794739135668052885538),(914,623997044324473764668096725107),(921,1139547609688113266),(923,2271877479334687806636249575604240),(927,1117015867252736089),(932,3547447),(933,136351656296505),(945,3547457),(946,139103322218696),(948,8670983144970533838963),(951,1035926881885814886),(953,2398324455051618361358),(954,37783174906860529969782809),(958,1085496717511073962),(965,3449175),(967,3514711),(970,1013430877135569050),(980,1139544862318362829),(987,11806461178467179749408),(993,1916975),(996,963853889651286094),(998,3416435),(999,3449203),(1003,837768498281513018),(1008,1916992),(1012,131951999451169),(1013,98968060395688),(1015,9150296712870456139806),(1016,11806208973589243494429),(1025,124259109585010),(1026,1121511768487010418),(1045,326710122738502948880034163708071736770591),(1058,16175079636),(1067,792358098593123057195991621664),(1069,16912449583),(1072,76171477279255118197964914),(1075,170980568399904),(1076,123155906756641),(1081,16107872400),(1087,1139547609419292786),(1094,981868287690743863),(1097,9003029041347177382002),(1106,16643981359),(1107,76171514199764863985320051),(1109,981883686357368922),(1113,123617277192009961460531234),(1115,37783212025555599678210098),(1118,136903762043084),(1124,1139543212648243404),(1126,12281446446),(1134,921139219441970303187357958226),(1137,1139539913509404845),(1138,1810649),(1139,986399382491603098),(1144,9664061456),(1162,47755447819081320650424334),(1171,131957033533643),(1174,1139547611298889960),(1175,136903761952921),(1195,136905372737753),(1199,1121520016770629777),(1203,9187491979034602586227),(1215,139103053611165),(1216,120410080870554),(1218,1121523865665069209),(1235,1932094823784398874),(1237,8671010165468786425970),(1239,16107421726),(1240,1917158),(1242,37781108803955435071840278),(1243,15101231249),(1244,16107913306),(1257,1966310),(1258,1139547610761887925),(1261,19647258430245742634549270),(1262,11437373169657520209951),(1265,10551947470165694996502),(1268,3449209),(1272,1058473471284658290),(1279,29319845736435318991872026),(1280,98967590625448),(1282,3383611),(1285,26296202859679909463449626),(1291,86441553801713007995387935),(1292,708131022280062442320593084447),(1296,1040450275608043655),(1300,123155906691105),(1303,11437526296992653131814),(1304,11806479192865622130736),(1305,1080987620124303517),(1314,1121530463808970977),(1315,1139544860841803964),(1318,1121523864993988761),(1319,1139547609016713330),(1324,3514721),(1327,7708108006276379231926934898696224),(1329,132506251927705),(1337,98967926169768),(1338,1589806406616612896),(1341,9335174030111171772494),(1343,215421213946507966182341214239),(1346,2810167),(1348,1013393482733314071),(1350,3383639),(1351,98967590600871),(1354,10604134430),(1358,3416445),(1359,1121530462063755417),(1362,1121523865665241272),(1364,1966144),(1365,1139547609419415666),(1369,1135043453391888462),(1370,1062978720179241074),(1374,1139547610493419634),(1375,1966314),(1380,1884207),(1381,15436333086),(1382,15704768542),(1383,9298280541963484373107),(1385,524335),(1388,1058472916629209118),(1390,1884224),(1392,9187564043223227007144),(1396,9187564042676491444338),(1399,1135030266030686301),(1401,138554573168812),(1403,287236849089221411937397956634),(1404,3383667),(1405,1445719259778662482),(1406,1445719259778662450),(1410,37783211994006760236449824),(1411,37783211921949166198521888),(1412,9335174021314004639897),(1415,1855518784631537696),(1421,9298275992726473170974),(1426,1121528813467689120),(1428,86871082909729),(1432,76473708761182572748939379),(1433,129207784136843),(1436,240186967199484584104573526038),(1437,1139543212648317098),(1440,819742001720664094),(1443,10551929453568162258958),(1444,819741997224288271),(1445,309519768837001462063827255318),(1448,139104060407989),(1450,66195662330929307807113371),(1454,15704719384),(1461,86871888756769),(1464,8892344040315849678878),(1472,16175079629),(1473,113643639274792352479641625),(1474,1058472919313989746),(1477,9298280537014675341427),(1478,9298280541962477576307),(1480,9335169526510470668403),(1482,119311374540934),(1483,29319845722916825407553568),(1485,1531950),(1486,1017933926604423282),(1488,136905573990569),(1490,36574286124867380379582496),(1491,15772262570),(1497,15503794342),(1498,1099007517198532722),(1500,1121520016703504534),(1501,139104597278893),(1502,1053963273782313164),(1503,16926990841650492131688462),(1504,11806479192865420607517),(1506,9335174030110500823154),(1512,614090803521236657890551857184),(1516,136351656902713),(1517,1139539913509396685),(1519,1121528813870227632),(1527,26599578134303431016497166),(1535,1085496717980688557),(1538,1121530463809020120),(1540,9187564043226247241842),(1548,1121523315976634537),(1549,76171514199764863649734771),(1557,8671014676764995158130),(1560,1121530463808970968),(1562,1139547610761887858),(1563,9187523502580377649304),(1564,129758144512218),(1565,1044962122311344342),(1568,1499182),(1569,1058466873409683661),(1570,9298276030116244635762),(1571,9298240006267967611082),(1572,9187514500331140169928),(1575,8043753311868605218931),(1586,10551893420373096783894),(1588,9298280537015010918515),(1589,1139544861915750605),(1603,8670987648570161209459),(1604,1139539913106604205),(1605,8523377665534265466995),(1606,1058466873409265803),(1608,10551803340134145040398),(1614,1058466873409249419),(1615,1139539913106628796),(1617,138555176853619),(1619,1139539913106366621),(1625,1121523315305160857),(1626,12618090910408166268950),(1628,846816880043695580120248672326),(1630,12618550336945597931607),(1635,1139547609419415733),(1641,9298280537012527595635),(1643,9335137993614417010803),(1647,15704965174),(1648,12214255663),(1659,15436529718),(1668,122105197422654854925770786),(1670,10551947455322220896270),(1671,1139535512979595432),(1680,309521584070535900715809177632),(1682,120960977551507),(1683,1139547609419391129),(1684,1139544860908757149),(1694,9187564043225575850098),(1700,1884319),(1707,11437499272096421175334),(1712,1121528813870399654),(1713,132506923581645),(1715,1058469622188712090),(1718,16107962464),(1719,16107618358),(1722,26296202859679909463449614),(1723,810742502202261534),(1724,98967590600768),(1728,1058473471284396146),(1730,1139539913509134509),(1733,1139543212648366256),(1736,1139547610761625714),(1746,15034130576),(1750,1966127),(1752,1121528814205984944),(1755,10603585566),(1760,990912328639144093),(1763,1139544862318485692),(1768,1008925627905581208),(1779,75264635322574959376261330),(1781,9298240006267967209642),(1790,124806650757288),(1803,16711753912),(1805,1544798451580813362),(1807,1040418382992457758),(1808,11437499272096421175318),(1812,98967590600782),(1817,1302592),(1818,1139547610493157490),(1820,1008905284121591904),(1821,711654509138894875),(1826,11437373169657520111647),(1829,1139534963089514610),(1830,11806208974138932191257),(1831,777516413555760094553181634604),(1832,15033172015),(1834,2398328957001978265617),(1840,9335137998015349203089),(1850,1666447868389384290),(1857,12482723887),(1863,1121530463808970936),(1865,1121528813870317752),(1877,792352958149339777467081490464),(1884,113643491624268673533354039),(1886,1116992768381034553),(1889,15827824379233628250182),(1892,981886983951990811),(1893,9187500967539676381337),(1903,1134992874514653262),(1906,9298140900131283918875),(1910,1017931725836279922),(1912,7896044216647773003834),(1915,16912736380),(1917,963870379506655255),(1921,15436873824),(1922,16913318012),(1931,1139543212648112304),(1934,981871590654828571),(1936,9298240006262598221958),(1938,1139543212648317146),(1941,123155906150433),(1947,15436562490),(1948,15436283928),(1950,74962293205176722878677106),(1958,15436824666),(1959,96718677800160054364004384),(1963,9298280541411915989107),(1968,1053963273782337650),(1973,16107651130),(1974,1013430876934234265),(1975,15705260122),(1976,616566985868164852638689968280),(1978,1302574),(1982,15704997946),(1983,1558366973212639306),(1986,16913350780),(1988,16913399932),(1990,1139547609688113333),(1993,1008926173902356513),(1995,11879669806),(1996,1080950779504091151),(2001,132503030800430),(2005,9187564043226314383574),(2007,121510666264714),(2009,284753715308032908034016804895),(2011,9335169526510873321587),(2013,1139534415279677597),(2016,9335174030110903509208),(2023,284752808613717738307371589654),(2024,284752808613717738307371589657),(2030,9187537018878160076914),(2032,1035907085977788447),(2039,16108011567),(2042,10469908508),(2046,1121522765482598514),(2056,1121528813870399702),(2058,37782510927659966658904096),(2059,67705675465906176311640078),(2062,76171514199764861837590708),(2065,16107372568),(2067,10604478497),(2068,94905288935630121780789279),(2072,9335110967620351402099),(2074,8117553800061971415155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563851 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10042fa86990edd 0x13b435c8b8d0d76 0xd740eb864702ea 0x8c3ba81031696) (w 0x2b2c0e781cb1e0a 0x68479b8f0315ba 0x16cc20f833b028e 0x40a20a3c05b13a6)) (q (w 0x3d340ce8f050382 0xbe456e8f031596 0x51c79281a11e6e 0x51e02d89d30b66) (w 0xf820e5c3a51b8d 0xb147d18a73038a 0x5ac5028f170eb2 0x107c3128b3b038e))) (q (q (w 0xd8c07c8b4a838b 0x51e7ba8146838f 0x35c00580930185 0x1b7c1ef400b8196) (w 0x123c23b87848127 0x2a3472285cd045a 0xf7c4ed87590306 0x52c4c040c38206)) (q (w 0x1df421f82670c22 0x37c4ac40d787ea 0x30c5a3804309e6 0x1c3c54e8a590b36) (w 0x1d840a581590402 0x276c04987590eb6 0x35c064835d07be 0x3c0c00580230206)))) (q (q (q (w 0xeb42978f751596 0xcec4e980cb1e0a 0x3cdc56e81a1028e 0x10e7fe81a88017) (w 0x20d4726806d0d79 0x8c08684b91672 0x3c141d6800b0086 0x2b74781833b0196)) (q (w 0x51c7ba8acb1e6e 0x4a2005c1a113a6 0x28641d2870f06fe 0x1a240118c351b22) (w 0x10e19d83050c4a 0x1c44254833d035d 0x70428c83890eb6 0x10c782819d075a))) (q (q (w 0x2b2c0058f4d02c2 0x3dd47818add1e6e 0x16c0d089d3028e 0x3c92005cac91eea) (w 0x301461c4043838a 0x312442280870982 0xbe4021850f0116 0x191c0da405b8b66)) (q (w 0x40c4da403f807e 0xfc0f88acb00db 0x35401f40879e72 0x71c0438f4d090e) (w 0x10c782805b0046 0xcec56e8f3705f2 0x16cc00589d30342 0x2f1403240439592))))) (q (q (q (q (w 0x21c1b1809280b7 0x7dc1894065875a 0x1d644ac88630e1e 0xcec1ef80c30696) (w 0xd8c0648f38810f 0x80417b808706ba 0x14bc59280d700ca 0x40c02d8f05075a)) (q (w 0xfa032cf75152a 0xbbc38886bd089a 0x3d340dd8a1702c2 0xeb4574802300ca) (w 0x3dd456e8a951e0a 0x2c021805b0676 0x2b2479b81a113a6 0x1b846a49026807f))) (q (q (w 0x274c005803f037e 0x4c4d7400b8342 0x69a01fcf750016 0x35da021c88f1636) (w 0x11c0c681250782 0x3f202dc879111e 0x13b43f78af90a9a 0xeb46908759160e)) (q (w 0x224458d80431e9e 0xcec4478b4100b6 0x16e44182f910f2 0x3484448807910ad) (w 0x1c54200406589ea 0x99c348877d0bfa 0x281451783870452 0x3bc0a58f1d0306)))) (q (q (q (w 0x1fc405481cd0eb2 0x8c02d884b0756 0xcec4478b4100ca 0x16e44182f910f2) (w 0x196023828705b9 0x10c0b684790535 0xa9c013802f00ca 0x220c02d80071452)) (q (w 0x21e419d888f1682 0x160c0c682dc804f 0x11440d6402f808e 0x2c1c3ac84b50a06) (w 0x3d3c1d68d21160a 0x209c01788911636 0x223c32785ff14c6 0x83c727402f85f2))) (q (q (w 0x70c395873100ea 0x60c5028a2f003e 0x7343ac815502a6 0x212c1d587f10152) (w 0x223c2e385ff005e 0x78200fc2f910de 0x2dc45b5402f88f6 0x9c00f802f14c6)) (q (w 0x223c5a0887710f2 0xfc00580130676 0x9e6d6801f9eea 0x28c2017c5a31f75) (w 0x1d8c3a486f1054a 0x2b4c00f403f875a 0x19f40e583868087 0x2be45178665055e)))))) (q (q (q (q (q (w 0x215c3ac8183140a 0x1fc2d5896105f2 0x9c325890b0086 0xabc517405b803e) (w 0xeb40c18a05070e 0xcec03089630eb2 0x258400f82f90c96 0x192c021890b00b6)) (q (w 0x3a0c00f4043803e 0x1862a68b0680b7 0x192c795800512a5 0x2c021801f00cb) (w 0x3edc464850480eb 0x2e0c01f87e680f3 0xd940f8883512c6 0x1f4c1dd8950810f))) (q (q (w 0x21c4b1867f007e 0x15443e8ad306ca 0x6fc03c864b05f2 0x1d402d864b12c2) (w 0x2c00980270086 0x3dd456c401f803e 0x9e00f800b0026 0xb411f817b02f1)) (q (w 0x1fc6d6403f8b5e 0x2c00f80270b5e 0x7c1de8ad8804f 0x1a3a021c00b0026) (w 0x128c09b821d0622 0x3c07288610bd6 0x4c56c8f750b5e 0x4c7198ad880b7)))) (q (q (q (w 0x87424d831080eb 0x177433e8137176a 0x13d41b28eb90d5a 0x4c56c803f0046) (w 0x2c2d788030676 0xaac1a04079803e 0x1f9c3b1874907c6 0x16bc40182ef00f2)) (q (w 0x7c0098ad91eea 0x2e9203cc3650016 0x1e4449867d00b2 0x16c01f80230b5e) (w 0xcec0138f750c96 0x2c00f801315b2 0x192c03a895306ca 0x10c0098ad91eea))) (q (q (w 0x3dd4452800b003e 0x2c00f801315b2 0x8dc21389f08087 0x10fc20080f3081e) (w 0x846468143016e 0x3c02d88610946 0x3dd401f80430472 0x16bc0098ad9004e)) (q (w 0xfe00f833b0016 0x27a41a084430d59 0x10e3d687a70e92 0x394203aca850689) (w 0x4c56c8f75000a 0x1e6005801f007e 0x32340a1853f0f29 0x16c43084a30042))))) (q (q (q (q (w 0x3dd403c8239001e 0xfc0df8007004e 0x4c00f8ad90b5e 0x313a009c00b0676) (w 0x2a7c52686950b9e 0x24bc693401f8a2e 0x3e340988c368043 0x1dcc00e80c4804f)) (q (w 0x20d417c8fcf0336 0x13b459c8f6b1142 0x7540108027003b 0x55c55485c70206) (w 0x8c5ed811902de 0xcec009800b017e 0x66c811403f935e 0x3dac18e816105f2))) (q (q (w 0x2c00981d51372 0x1f5c7d988aa80b7 0x26e418d8f6a80f3 0x1fe0098d2709da) (w 0x8c778815f105d 0x22a402083da810f 0x5843e6875912f6 0x282c3a181830752)) (q (w 0x21c17c8e210126 0x72403c831900fe 0xcec02d80230206 0x1afc35285c70bfe) (w 0x5bc005801302ae 0x464554803f135e 0x2ce441a403f8676 0x754663802109da)))) (q (q (q (w 0x10600580130206 0x1046bb8021104d 0x55c05f8bdb0046 0x4c005811902de) (w 0x121c2e040798676 0x2a63eb88ab0266 0x13b4446831b010d 0x40c0548cc700fe)) (q (w 0x55c19d805b0046 0xd740b7800b0026 0xd741b18079135e 0x2aa419d8119007e) (w 0x22f405580b8807f 0x50202dc00b0026 0x32241058dfd0822 0x4245a883e5012a))) (q (q (w 0x16c3158575087e 0xcec009800b0232 0xbc47b540798b56 0x5442f787d30d6a) (w 0x754316810f02d6 0x2c0098021125e 0x2c2e3801c80ff 0x7619d80230206)) (q (w 0x7542f7862d02d5 0x1fc00e8027186e 0x8c08190310b56 0x464554803f00f2) (w 0x7619d80130016 0x3dac056852b1f9d 0x50420180b506f6 0x40c818801d0be2))))))) (q (q (q (q (q (q (w 0x46401f80790046 0x7619d80130016 0x13b449781751069 0x18b40b585ef0d76) (w 0x17c405a8140804f 0xd741b180270082 0x4c0058119003a 0x40c419d80231552)) (q (w 0x764d7803f00f2 0x322c7c680bd1bcd 0x6e2013c697117a 0xe9432a808f0d7a) (w 0x18ac5a886d312fe 0x1a5c18e802707ea 0x9e00580130bfe 0x1a545dd84bf1bcd))) (q (q (w 0x10645e8c8b0802 0x3aac17c867d15f9 0x115c22d8f6b1776 0x18b4087861b0082) (w 0x1fe2d5800b0026 0x66c81185171965 0x26e47b5816105f2 0x408a04ac0130016)) (q (w 0x1fc1ae8363003e 0x4c01380951bfa 0x3b24505401f8016 0xd6c2c38d28804f) (w 0x243c04384870042 0x9a03fc6970046 0x9e08181c90c7a 0xc6c42e897f1a51)))) (q (q (q (w 0x331c35b84ed0bde 0xbe424c802706ba 0x8c081869700fe 0x2aa401f801d003e) (w 0xcec009800b0232 0x121c7bf8ca680ff 0x9a014c90f0052 0x5443ce802905f2)) (q (w 0x186c21a80230206 0xfc00f810f0c5a 0xcec08c8aa9003a 0x32d425b8662804f) (w 0x1f543c587cf11ba 0xa438f84870f32 0x1afc44d8913121e 0xdc35d402984f6))) (q (q (w 0x329c42c4037925e 0x121c2df409588ae 0x126404a8037111a 0x20ac31e802905f2) (w 0x9c1ae836106be 0x18b4087861b086a 0x8c08185ab0d4a 0x2aa401f801d003e)) (q (w 0xcec009800b0232 0x32cc2768644804f 0x4c4878087090e 0xcec01181030016) (w 0xe9c3e683da8053 0x1d0c4bd88a90752 0xbe4710812f0126 0x1a942e385ff0052))))) (q (q (q (q (w 0x7c01181030d7e 0x50420182410676 0x386a043c00b0026 0x13b40148cb905f2) (w 0xd7435b86bb0cfa 0x17c40a08403010e 0x8c03f80271bfa 0x4c0058119003e)) (q (w 0xfc2d58aa90676 0x18ac369401d803a 0x7e34b83c10042 0x9e0a08cbd1965) (w 0x766b6801d135d 0x63457086971259 0x742f480470c4a 0x2c009833b0232))) (q (q (w 0x2fc2d5805a803b 0x3062014c00b0026 0x7201fc5f11876 0x95405a405b877a) (w 0x1fe2f885d70baa 0x39442cf8a7515a5 0x3a4c27681bd074a 0x362c00b82c50242)) (q (w 0x3dd402d85e9008e 0x760058013003a 0x35da02dc0050231 0xa9c00f8d7903a6) (w 0x3dd40ab816f10d2 0x2c19d805a810f 0x740058013010e 0xdc6538eca810f)))) (q (q (q (w 0x7c003903101b6 0x18b408782a0812b 0x1f443c780271bfa 0x36404a8f930332) (w 0x28a443482a7003e 0x2c0098f750066 0x34a200fc01d00aa 0x1a5c01081d90256)) (q (w 0x241c0cc8928804f 0x16c00f40a98016 0x74005833b010e 0x4dc2f7816a803f) (w 0x9c71c816f0c5a 0x16e0038c8700fe 0x18545a880631f5d 0x9e013862b08b2))) (q (q (w 0xfc71c863f02dd 0x4c19d805b004e 0x264c00e80070016 0x2541534027803e) (w 0x2c00983bd10d2 0x220a01fc027003a 0x18fc31e8f7500a2 0x16ac01f8979090e)) (q (w 0x24444c982f9004e 0x7402a85ff003e 0x5c0488a28803f 0x4c00e801f0bd2) (w 0x2a3c0cb40178016 0x238c28f807f1f1a 0x762b68bdb017e 0x7e00684470525)))))) (q (q (q (q (q (w 0x1ad4013c5ef0ec9 0x1fc00f86971f1a 0x55c500401f8a3e 0x15fc22c814d16a2) (w 0x7600e801f0c56 0x5bc4718027026d 0x147a00ec01d0436 0x7e7c68b510c56)) (q (w 0x95434a8bb30801 0x17c428f8aa51742 0x327c5aa8078804f 0x37f401387691ace) (w 0x15b400f833b003a 0xfe009800b002e 0x1f3433282f91ed5 0xd7411482630e86))) (q (q (w 0x1aec0118bb31612 0x147c01485ef186e 0x19f434a843f0802 0x86c0238bbb1912) (w 0x742d5856d007e 0xcec0058013002e 0x147c010824e8053 0x37f400f857f0eca)) (q (w 0x4c0138016803f 0x2a2433740218016 0x99c4dc8f6b135e 0x11540178cb30c36) (w 0x18ac5c080290a1e 0x15fc64f83c5074a 0x7400f8021043a 0xcec0058013002e)))) (q (q (q (w 0x26e40978f6a804f 0x4c0058cb30972 0x100c1ab833b0046 0x1e3c5c081190282) (w 0x19f401181db0fa2 0x842bf862b0da2 0x5c00e85ab0052 0xef4009833b0016)) (q (w 0x7400f80211702 0x5c19d800b0026 0x7c0038026803f 0x3db471d8af6803f) (w 0xf7461b89b91ed6 0x2eec36b867d074a 0x18b4023821b194e 0x7c02080230a3e))) (q (q (w 0x4c00b801d0052 0x269a010c33b0016 0x1f447ba84871c76 0x76c6d689b91ed6) (w 0x1d942f786b50cfa 0x8c010854d0b06 0x742d5851f0082 0xcec0058013002e)) (q (w 0x7600f80470052 0x742bf84551911 0x175a00bc017003e 0x53430a811d124e) (w 0x2c00b8deb0c6e 0x4045998204803b 0xc456788bd00d2 0x17a46b085d506a2))))) (q (q (q (q (w 0x2c00b8013003a 0x4e40ae8206803b 0x2246238d251666 0x107c21f8459190e) (w 0x7600b800b003a 0x7e0768a210415 0xd22010c8bd0181 0x1aec35c8dfd0bde)) (q (w 0x408c1ae892f1966 0xeb40e987750126 0x3dac55489af05f2 0x8c7ba8d6d1f12) (w 0x4c00b801d0042 0x9e6d6833b0016 0x36c465180e908fd 0x30c41988dfc8053))) (q (q (w 0x20bc2768cb31d26 0x21dc01986e302ea 0x2c48389111216 0x229c2a0402f8026) (w 0x183439240319836 0xa601080290067 0x2b4c32582511215 0x2c40a5861703b2)) (q (w 0x24bc25e84c90a8a 0x37f416d86991862 0xb141748acf0802 0x17a46d88ca308fe) (w 0x5c00e80270052 0x84019800b0026 0x2c00b8013004e 0x145c00f4027803a)))) (q (q (q (w 0x2aa44d787752046 0x4c7ba8f891ed6 0xeba00fc0170016 0xa6081806d1fea) (w 0x3e247b589af05f2 0x1b6c2bb8f75054e 0xcec084801f0046 0x2bcc013801d002e)) (q (w 0x97200ecdad002e 0x594621870509ba 0x11cc56780311f2e 0x10fc00e877d17be) (w 0x2c009802707f6 0x584059401d802e 0x26bc0d5818f011e 0x26e46b68f891552))) (q (q (w 0x3dd400b8f6b0bfe 0x74c00289ae803f 0x7c002cd6d1552 0x9e6d6801d0016) (w 0x133c0d180af033d 0x22f42008c310c4e 0xe2018c08b159e 0x2e2c16284ed0a2e)) (q (w 0x17a401883fb17be 0x154c0ca8617074a 0x8c01783508063 0x21dc4ff814b0062) (w 0x9c009800b0676 0x24442a9890b120e 0x7448780171242 0x9840f2402f9eea)))))))) (q (q (q (q (q (q (q (w 0x24ac49c8929124a 0x49c5c5403190f2 0xa019c5e90c4e 0xcc276892f0302) (w 0x27fc0cd8aef1092 0x26644b189891dca 0xbe400580271122 0x5c00e8031005e)) (q (w 0x5d401140038026 0x20e401984ed0a2e 0x2544194877510ba 0xbe419d888112f2) (w 0xfe2a981048073 0x8c3ac83991499 0x1dd40dd8a051076 0xe401f88832052))) (q (q (w 0x5c19d80310006 0x2c01385e9003a 0x3dd401782f90026 0x60449780328007) (w 0x3dd45148869054e 0x2c01380170006 0xde457040038026 0xbe4978e931966)) (q (w 0x216a018cc1b09c9 0x2e2a019c003002e 0x17a4017851707f6 0x254c02c81048073) (w 0xcc5698e830c96 0x7400b80130016 0xc0328003004e 0x154c2c240038016)))) (q (q (q (w 0x24ac49c89290152 0x11143178020803b 0x3b45108217029e 0x26bc3ba90230a2e) (w 0x36b4554810f1eea 0x5c0018f6b1f12 0x1672010c00b0026 0x86400d87ad022a)) (q (w 0x40c31e89551142 0xbe41d6809306be 0x1cdc27881d08037 0x25741188213080a) (w 0xd8400d88b91346 0x17fc081809306be 0x26ba00dc3ad05f2 0x8c13d801b1eea))) (q (q (w 0x35b47c4833b0042 0xc2e38f6b1552 0x6e6d6800b002e 0x6e00d8dad003d) (w 0x185c5778b971ca1 0x4ec01181a5003a 0x3a3c1be8517027a 0x1df45c586a109da)) (q (w 0xa3c567847f1b4a 0xb1418582e7052e 0xdcc3388ca3036e 0xcec00d85e90c52) (w 0x88400b800b0026 0x2a00dc0030436 0x3a3a002c01b000a 0x6943508b8b0276))))) (q (q (q (q (w 0x2b3c0f181dd1b4a 0xdcc33882e7052e 0x6c0df80050bd2 0x2c00980030442) (w 0x1c0c4b34003802e 0x15bc38685a910e6 0x3bc5a58f88800b 0x47c790836307da)) (q (w 0x15bc64e850f0202 0x3d5a00dc00503ea 0x140fb801b0ed2 0x42422f80c0800b) (w 0x3b451080e1029e 0x6e2ca850f04e2 0x1dd400d80290045 0xbe40028f89135e))) (q (q (w 0x4c005833b1ed6 0x165548003002e 0x297c407854d013d 0x148c3ac87ed05b2) (w 0x18f48118a0504a2 0x23c3ba902902c2 0x26e47c489af075a 0x5c2ff8f6b05f2)) (q (w 0x1455480130006 0x2efa002c3bd1b5a 0xcec0408d750322 0x16ac1c688b68037) (w 0x30dc7b8861704b2 0x6c43c8f6d03da 0x24e4492880b05f2 0x291433e833b120e)))) (q (q (q (w 0xd740228b8b1836 0x5c634847b1d26 0x4c00585e912ae 0x85200dc003000a) (w 0x4401580530136 0x7ec307860d0a82 0xbc0ab82550282 0x5fc1b98db103aa)) (q (w 0x2e2c267847b203a 0x1145228e930662 0x2e0400b8c691836 0x142f4800312ae) (w 0xcec08c800b0026 0x18845828ef68023 0x30dc30b82591b62 0x6c0088f6d03da))) (q (q (w 0x19f4749804506ba 0x17a4522895718d2 0x5c005833b000a 0x257a002c0130006) (w 0x36b402640119466 0x29431e8b290022 0x6143f489b9135e 0x4c001833b0132)) (q (w 0x466d68f75000a 0x17a44ab8c690089 0x140df80110037 0x2c00980170006) (w 0x1aec1ae8b048007 0x100455a85ef0c42 0x19f421f810f1356 0x3c430e8fdd03aa)))))) (q (q (q (q (q (w 0x3e241d6866d0b5e 0x3dac554800f0312 0x2c001801307de 0xe444f140058676) (w 0x1406889b91f12 0xcec00983ef1552 0x17fc70f8f6b02d2 0x3dd46d6800b0006)) (q (w 0x74c6b640059b5a 0xc2ff8e1f1552 0x3e7ba80050016 0x10fc2b7870d01b9) (w 0x8e47ba8fdd204e 0x6fc2d7866d001e 0x2c0098003000a 0x1a2c12b40059b5a))) (q (q (w 0x17a430e89f11ac6 0x4c00185af000a 0x3b2001c33b0016 0xc55f40058a2e) (w 0xc0008acc8017 0xc3e1400f9eea 0x22f4263400f801e 0x18c421b8255006e)) (q (w 0x175c0bb814902fa 0x25c18240118bd2 0x355c1ae8e8e8027 0x175c57082290d2e) (w 0x17a402385ad02ae 0x7600189b0802f 0x20bc07c80750a51 0x3b0c41c401f9222)))) (q (q (q (w 0x7c00b8fd10e8e 0x275431888bd0046 0xd741bc8a4711ca 0x30c474784ed0846) (w 0x100c570869705b6 0x442ea81710452 0xc19d85ad0bae 0x2c00785e9008e)) (q (w 0x12f447286fc802f 0xbbc1148a4f053a 0xd7455e89dd1c8a 0x4c01185e91c6a) (w 0x3dd432d88670676 0x2af427686a5008e 0x17a400b80030c6a 0x1f0c007800b003a))) (q (q (w 0xbc2f140138006 0x742f4846f0a3e 0x2c023833b0026 0x44c5ca4013801e) (w 0x175c00885d50a0a 0xc19d85ad002e 0x17a40098007037e 0x1e005800f003a)) (q (w 0x21a200bc8e50f51 0xbc28f80e31eea 0x1c3448abd002e 0x3c009801d0bd2) (w 0x1e0058003008e 0x1da009c8b3059d 0x143c0c98f71026a 0x5e808813f108a))))) (q (q (q (q (w 0x1bc26781f30349 0x30c43138b8b0ce2 0x7e2f485170072 0x1400f8c1b0645) (w 0x1dd41a88b5d0a2e 0x2c00e800f0b5a 0x1f8456680071f0a 0x2ef2002c0031efa)) (q (w 0x30c40bf866b17be 0x13b438182b6803f 0x8c0819011003e 0x1534002806b1ec2) (w 0x3df401f81051ede 0x3e1456687e10c6a 0x1c00580030676 0x167ba800f003a))) (q (q (w 0x3ac3218f751e55 0x1512002c003000a 0x1f0c002401f892e 0x5fc00b40058006) (w 0x2b3c1a880450a1e 0x302442240178b5a 0x143e180170043 0x2c003801d001e)) (q (w 0x21d2001c33b0006 0x1600080031882 0x36b40018c411add 0x2e0018cf6800f) (w 0x443e864b0009 0x16620800a8003 0x12005c00319c1 0x310447440059592)))) (q (q (q (w 0x2334475400f8006 0x310405040178006 0xd200ec0070006 0x3c00b801d1882) (w 0x2b4c007c0070006 0x405a00bc001000a 0x19c276801d9d92 0x1f0c32588ef04b6)) (q (w 0x1c00c80830006 0x40c400e4027801e 0x192c12d8a7b09da 0x1c00c80830f86) (w 0x9c0008005001e 0x1f2200ec001000a 0x23bc00384ed0dce 0xb1480a40278006))) (q (q (w 0x9c37c860d1b62 0x3b7c2a6807b06a2 0x23bc4a98963020a 0x743e1818b0c96) (w 0xc0078e83002e 0x7600380050002 0xc0bf8c410215 0x310466f4027800e)) (q (w 0x9c69e86f70b5e 0x34c00385e90006 0x140008007003a 0x1c3c1ae8b0e803b) (w 0x42c1d58c911d26 0x23a40888b4910a2 0x3c003800311d6 0x11bc28f8fc0804f))))))) (q (q (q (q (q (q (w 0x3bc72a88f08053 0x306c23d835d1772 0xa4007850f1d26 0x1c0008005003a) (w 0xd7402b402b802e 0x306c1d680f70a8a 0x242c41a80bb1d26 0x216c325818b12ae)) (q (w 0xa400b802b0a4a 0x17a40078027130a 0x7400380050002 0x40108006802f) (w 0x5e002801d002e 0x4002864b001d 0xf2002c01710fa 0x140b186e908f6))) (q (q (w 0x28a007cacb000e 0x1c40d24017813a 0x2b3c49782db01ce 0xa9c1bb8e9319a6) (w 0x1405381bf10d2 0x3c00c85e90006 0x6400d8001000e 0x3c0008005037e)) (q (w 0x1ba400b400f800e 0x5e0df80071452 0xdc4039807d15c1 0x1b847958869007a) (w 0x29c00b800f204e 0xc0008005037e 0x2c7ba8001800e 0xe04000c00107a2)))) (q (q (q (w 0x1618380008007 0x2003c3b90001 0x9dc000400b84de 0x5e0b98000801f) (w 0x200dc3a30001 0xf24000401d877e 0x9e5cd80008043 0x2014c3cd0001)) (q (w 0xe4c000402b873e 0xd633c80008067 0x201bcdc10001 0x392c000403d900a) (w 0x1066878000807f 0x2022cd850001 0x3bb4000404d97fe 0x621c800080a3))) (q (q (w 0x7a001c0030091 0x12c3a5401f8ad2 0x40c3a48e450006 0x12656480268007) (w 0x1aac356841b0025 0xd943ac87dd0f6e 0x12e07d82fa8027 0xd8c32c82ab0689)) (q (w 0x9341f1405381ea 0x4e33f801280ab 0x9a02bc7c3004d 0x1d6402e405b9b6e) (w 0x18e0d9864b0e1e 0x1965c88b31018d 0x343442c801d0249 0x1744a887590e1e))))) (q (q (q (q (w 0x8c032864b12c2 0x9c03180ef0206 0x16c024802715a6 0x3984714401d80ae) (w 0x20c23c85f9000e 0x124013801d011a 0x1e02b804700b6 0x385c2008033174d)) (q (w 0x45c090869519ae 0x36c42f48019125a 0x11c31280070022 0x36b40248057004e) (w 0x36b40134007804e 0x6667080268023 0x145c0184007800e 0xdcc14b8eaa803b))) (q (q (w 0xe41ae800b0c52 0x1d640298835149a 0x17a4389870f0dda 0x7441a400b8c96) (w 0x2c0d980ef01ea 0x2162005c0270c96 0x3a4c01b835d1782 0x764b188a71836)) (q (w 0x24bc472843f2069 0xa7c331401d803a 0x744a88487196a 0x1d643258053106a) (w 0x1c3c3e686ed0f16 0x2d1c2d587110e26 0x2c01183510206 0x9a005c02715a6)))) (q (q (q (w 0xb24009401d95a6 0x25540d989150e1e 0x15435540319142 0x1c3c4f487590026) (w 0x138c03040138e26 0xfd421f88e70a8e 0xf8a019c963019e 0x1394684848315f6)) (q (w 0x197c58384ed0762 0x298c11389530aa6 0x34340ad88590f66 0x171c013803312a2) (w 0x258c45089550bfe 0x6c40a589611566 0x3fc41a80131df6 0x258401880ef01ea))) (q (q (w 0x22844b18ebd1566 0x2c00e864b12aa 0x1c02485c7004e 0x9c6db80110c9e) (w 0x20d4258802e8017 0x11cc15982ad0c76 0x20c02489251b5a 0x4e0058027011a)) (q (w 0x1ecc27282271ce9 0x1ab424280ef09da 0x2be44f4804b068a 0xf8c3ac875d0306) (w 0x17fc2e389250e96 0xbe04689611142 0x8c492874b14fd 0x2acc15982ad005e)))))) (q (q (q (q (q (w 0x1c024808d0026 0x9c6db80270016 0x1e010801900ae 0x9c008864b02c5) (w 0x1e014805b000e 0xf4307853b0035 0x1041be86d3000a 0x1a24555887f0e66)) (q (w 0x3744464400b872e 0xfbc02f800b0022 0x147a009c0070042 0x17c005801318d6) (w 0x1c344802107de 0x8fc02881228017 0x9c7f780138b5e 0xb47f74019800e))) (q (q (w 0x6600380270032 0x1c640018b490365 0x8a420184d90f22 0x16bc56c855f028a) (w 0xe0118007004e 0x3e6447f822b0795 0x2f442ef82cd1116 0x258200dc86917b2)) (q (w 0x1c643ee8c650d5e 0x100c26c8791151a 0x8dc6c08b850bba 0xc01f80450012) (w 0x1cfc00d85af15b2 0x9c00c80230972 0x21a40058bd9000e 0x4e01680128017)))) (q (q (q (w 0x2b24003830f02cd 0x13a005c0270016 0x16bc11c80350076 0x9c0058ac9000e) (w 0x3eac096400b8042 0x4c2d780270022 0x17b46154019800e 0x311418483f70012)) (q (w 0x20d2004c5af009a 0x1c244aa88a1002a 0x21404687630e32 0x120c26b8bef0f22) (w 0xc6d6801d0012 0x21a400c8bd90e7e 0x8c56c800b004e 0x2e00380130972))) (q (q (w 0x17b440180050fd5 0x107c0668c2b0802 0x2c11c8011009a 0x1c01385af0026) (w 0x1f0c01080271592 0x200a002c029004e 0x1002005cb9d0056 0x2c013841f019a)) (q (w 0x2e00880070b5e 0x15dc00040138042 0x4e00980488003 0xc5f784830011) (w 0xe011800715b2 0x4c024800702cd 0x1c01240098022 0x9c00980111592))))) (q (q (q (w 0x258c02c86c0802b 0x1d0c54e864b12a6 0x17b46c08229068e 0x19f400682ef0c42) (w 0x2ed4184867b156a 0x51479e84df001e 0x8fc016805101de 0x1c2d7804d004e)) (q (w 0xc1598042801b 0x1d2c4b084f5020e 0x8c081864b12a6 0x440098027001a) (w 0x1c2d780150012 0x16c024802719c2 0x2c02440038042 0x2411c80488013))) (q (q (w 0xe0108003000e 0x740e98e51004d 0x1c01381870006 0x2ca43238fe08013) (w 0x10ac21089b713e2 0x5c000801f0802 0x1c00190270012 0x2453180270236)) (q (w 0x140038003204e 0x15c0038027030e 0x52 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h55 h59 h61 h95 h96 h97 h103 h104
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563851 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3898,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2703 55)⟩,⟨⟨Z309,Z3971,Z309,Z309⟩,(R u18 Z1082 18),(R u104 (R Z2060 u103 103) 104),Z2969⟩,⟨⟨Z530,Z4047,Z530,Z530⟩,Z1259,Z2242,Z3417⟩,⟨⟨Z667,Z4128,Z667,Z667⟩,Z1447,Z2370,Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z910 82),(R u104 (R u98 Z1826 98) 104),Z2753⟩,⟨⟨(R Z377 u40 40),(R Z3993 u103 103),(R Z377 u40 40),(R Z377 u40 40)⟩,Z1126,Z2106,Z3016⟩,⟨⟨Z558,Z4064,Z558,Z558⟩,(R u18 Z1303 18),Z2267,Z3493⟩,⟨⟨Z721,Z4144,Z721,Z721⟩,Z1490,(R (R Z2461 u40 40) u64 64),Z3756⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3935,(R Z190 u66 66),(R Z190 u66 66)⟩,Z970,Z1887,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u1 Z420 1),Z4013,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1169 95),(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z613,Z4085,Z613,Z613⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨⟨Z778,Z4161,Z778,Z778⟩,Z1545,(R u98 (R u82 Z2583 82) 98),Z3816⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3954,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1011 82),(R u104 (R u98 Z1944 98) 104),Z2922⟩,⟨⟨(R Z484 u2 2),Z4030,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1214,(R (R Z2217 u111 111) u123 123),Z3319⟩,⟨⟨Z634,(R Z4112 u103 103),Z634,Z634⟩,Z1399,Z2345,Z3618⟩,⟨Z794,(R (R Z1630 u31 31) u64 64),Z2655,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z864 65) 82),Z1763,(R u55 Z2713 55)⟩,⟨⟨Z317,Z3976,Z317,Z317⟩,(R u18 Z1089 18),Z2080,Z2992⟩,⟨⟨Z539,Z4051,Z539,Z539⟩,Z1271,Z2252,Z3439⟩,⟨⟨Z694,Z4132,Z694,Z694⟩,(R (R Z1470 u31 31) u61 61),Z2376,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3921,(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,(R u104 (R u98 Z1836 98) 104),Z2783⟩,⟨⟨(R u104 Z386 104),Z3997,(R u104 Z386 104),(R u104 Z386 104)⟩,(R u55 Z1133 55),(R Z2114 u97 97),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z571,(R Z4069 u96 96),Z571,Z571⟩,(R u82 Z1322 82),Z2271,Z3501⟩,⟨⟨Z726,Z4149,Z726,Z726⟩,Z1502,(R (R Z2484 u111 111) u128 128),Z3762⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3939,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z981 18),(R (R Z1901 u97 97) u103 103),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u1 Z426 1),Z4017,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1187,(R u98 Z2158 98),Z3220⟩,⟨⟨Z617,Z4095,Z617,Z617⟩,(R u95 Z1368 95),(R Z2327 u125 125),Z3579⟩,⟨⟨Z782,Z4165,Z782,Z782⟩,(R u127 (R u95 Z1592 95) 127),(R u55 Z2601 55),Z3830⟩⟩,⟨⟨⟨Z261,Z3958,Z261,Z261⟩,Z1038,(R u55 Z1974 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z498,Z4034,Z498,Z498⟩,Z1227,(R (R Z2221 u111 111) u123 123),Z3327⟩,⟨⟨Z648,Z4116,Z648,Z648⟩,Z1407,Z2356,Z3633⟩,⟨Z804,(R u34 (R u1 Z1668 1) 34),Z2678,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3907,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z894 18),Z1792,Z2736⟩,⟨⟨Z328,Z3980,Z328,Z328⟩,(R u82 Z1107 82),Z2091,Z2998⟩,⟨⟨Z544,Z4056,Z544,Z544⟩,Z1282,Z2256,Z3462⟩,⟨⟨Z703,Z4136,Z703,Z703⟩,(R u95 Z1474 95),Z2380,Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3925 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z940,(R u98 Z1840 98),Z2793⟩,⟨⟨(R u104 Z395 104),Z4005,(R u104 Z395 104),(R u104 Z395 104)⟩,(R u55 Z1145 55),(R u34 Z2122 34),Z3111⟩,⟨⟨Z593,(R Z4074 u96 96),Z593,Z593⟩,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3524⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4153,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1513,(R Z2537 u97 97),Z3771⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3944,(R u1 Z213 1),(R u1 Z213 1)⟩,Z995,(R u34 Z1922 34),(R u55 Z2860 55)⟩,⟨⟨(R u65 Z443 65),(R Z4022 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,Z2166,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z622,(R Z4104 u103 103),Z622,Z622⟩,(R u95 Z1373 95),Z2331,Z3594⟩,⟨Z786,(R u127 (R u95 Z1598 95) 127),Z2624,Z3840⟩⟩,⟨⟨⟨Z288,Z3962,Z288,Z288⟩,Z1059,(R u104 Z2052 104),Z2958⟩,⟨⟨Z513,Z4039,Z513,Z513⟩,Z1236,Z2226,Z3339⟩,⟨⟨Z653,Z4120,Z653,Z653⟩,Z1424,Z2361,Z3641⟩,⟨Z810,(R u34 Z1723 34),Z2682,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3912,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z903 82),(R u34 Z1803 34),(R Z2749 u119 119)⟩,⟨⟨Z343,Z3984,Z343,Z343⟩,(R u82 Z1115 82),Z2097,Z3007⟩,⟨⟨Z551,Z4060,Z551,Z551⟩,Z1288,Z2261,Z3467⟩,⟨⟨Z716,Z4140,Z716,Z716⟩,Z1479,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3737⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,Z961,Z1866,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z406,Z4009,Z406,Z406⟩,(R u95 Z1157 95),(R u34 Z2132 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z600,(R Z4078 u96 96),Z600,Z600⟩,Z1337,Z2307,Z3547⟩,⟨⟨(R u95 Z756 95),Z4157,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1533,(R u34 (R u18 Z2557 18) 34),Z3794⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3949 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1007 82),(R u98 Z1937 98),Z2898⟩,⟨⟨(R u65 Z450 65),Z4026,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,(R (R Z2195 u47 47) u59 59),(R Z3228 u125 125)⟩,⟨⟨Z630,(R Z4108 u103 103),Z630,Z630⟩,(R u95 Z1384 95),Z2339,Z3614⟩,⟨Z790,Z1618,(R (R Z2645 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨Z304,(R Z3966 u96 96),Z304,Z304⟩,Z1070,(R u104 Z2056 104),(R Z2963 u125 125)⟩,⟨⟨Z522,Z4043,Z522,Z522⟩,Z1248,Z2231,Z3385⟩,⟨⟨Z660,Z4124,Z660,Z660⟩,Z1436,Z2365,Z3683⟩,⟨Z821,(R u98 Z1737 98),Z2696,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3899,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z840 1) 18),Z1746,(R u55 Z2704 55)⟩,⟨⟨Z310,Z3972,Z310,Z310⟩,(R u18 Z1083 18),Z2064,Z2971⟩,⟨⟨Z531,Z4048,Z531,Z531⟩,Z1260,Z2243,Z3424⟩,⟨⟨Z668,Z4129,Z668,Z668⟩,Z1453,Z2371,Z3704⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3917,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z912 82),(R u98 Z1827 98),Z2776⟩,⟨⟨(R Z378 u40 40),(R Z3994 u103 103),(R Z378 u40 40),(R Z378 u40 40)⟩,Z1129,Z2109,Z3017⟩,⟨⟨Z559,(R Z4065 u96 96),Z559,Z559⟩,(R u18 Z1305 18),Z2268,Z3495⟩,⟨⟨Z722,Z4145,Z722,Z722⟩,(R Z1498 u125 125),(R u104 Z2472 104),Z3758⟩⟩,⟨⟨⟨Z194,Z3936,Z194,Z194⟩,(R u18 Z971 18),Z1888,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u1 Z421 1),Z4014,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1178 u119 119),(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z614,Z4087,Z614,Z614⟩,(R (R Z1364 u31 31) u59 59),(R Z2324 u111 111),Z3574⟩,⟨⟨Z779,Z4162,Z779,Z779⟩,Z1546,(R u98 (R u82 Z2586 82) 98),Z3817⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3955,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z486,Z4031,Z486,Z486⟩,Z1215,(R Z2218 u111 111),Z3321⟩,⟨⟨Z638,(R Z4113 u103 103),Z638,Z638⟩,Z1400,Z2349,Z3619⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),Z2656,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3903 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z866 65) 82),Z1780,(R u55 Z2716 55)⟩,⟨⟨Z318,Z3977,Z318,Z318⟩,(R u18 Z1094 18),Z2083,Z2994⟩,⟨⟨Z541,(R Z4053 u103 103),Z541,Z541⟩,Z1274,Z2253,Z3452⟩,⟨⟨Z695,Z4133,Z695,Z695⟩,(R (R Z1471 u31 31) u61 61),Z2377,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3922,(R u65 Z127 65),(R u65 Z127 65)⟩,Z935,(R u104 (R u98 Z1837 98) 104),Z2787⟩,⟨⟨(R u104 Z389 104),Z3998,(R u104 Z389 104),(R u104 Z389 104)⟩,(R u55 Z1136 55),(R Z2115 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z584,(R Z4070 u96 96),Z584,Z584⟩,(R u82 Z1323 82),Z2273,Z3505⟩,⟨⟨Z729,Z4150,Z729,Z729⟩,Z1503,Z2488,Z3763⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3940,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z982 18),Z1905,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R u65 Z437 65),Z4018,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,(R u98 Z2160 98),Z3221⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,Z1369,(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨⟨Z783,Z4166,Z783,Z783⟩,(R u127 (R u95 Z1594 95) 127),(R u55 Z2607 55),Z3833⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3959,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1046,(R u55 Z1977 55),Z2946⟩,⟨⟨(R Z509 u66 66),(R Z4035 u96 96),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1229 u96 96),(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨⟨Z650,Z4117,Z650,Z650⟩,Z1412,Z2357,Z3635⟩,⟨Z805,(R u34 (R u1 Z1669 1) 34),Z2679,Z3868⟩⟩⟩,⟨⟨⟨⟨Z88,Z3909,Z88,Z88⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1794 u97 97) u103 103),Z2745⟩,⟨⟨Z329,Z3981,Z329,Z329⟩,(R u82 Z1109 82),Z2093,Z3001⟩,⟨⟨Z545,Z4057,Z545,Z545⟩,Z1283,Z2257,Z3463⟩,⟨⟨Z705,Z4137,Z705,Z705⟩,(R u95 Z1475 95),Z2381,Z3730⟩⟩,⟨⟨⟨Z139,Z3926,Z139,Z139⟩,Z950,(R u98 Z1841 98),Z2794⟩,⟨⟨(R u104 Z398 104),Z4006,(R u104 Z398 104),(R u104 Z398 104)⟩,(R u55 Z1148 55),(R u34 Z2125 34),Z3113⟩,⟨⟨Z594,(R Z4075 u96 96),Z594,Z594⟩,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3525⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4154,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1515,(R Z2538 u97 97),Z3773⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3945,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z997 82),(R u34 Z1923 34),(R u55 Z2863 55)⟩,⟨⟨(R u65 Z446 65),Z4023,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z624,(R Z4105 u103 103),Z624,Z624⟩,(R u95 Z1378 95),Z2332,Z3595⟩,⟨Z787,(R u127 (R u95 Z1599 95) 127),Z2636,Z3841⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3963,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1064,(R u104 Z2053 104),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z517,Z4040,Z517,Z517⟩,Z1239,Z2228,Z3341⟩,⟨⟨Z654,Z4121,Z654,Z654⟩,Z1428,Z2362,Z3656⟩,⟨Z814,(R u34 (R Z1729 u2 2) 34),Z2690,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3913,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z906 82),(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z348 u103 103),Z3985,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z1119 82),Z2100,Z3010⟩,⟨⟨Z554,Z4061,Z554,Z554⟩,(R u18 Z1290 18),Z2262,Z3488⟩,⟨⟨Z718,Z4141,Z718,Z718⟩,Z1481,(R (R Z2458 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨Z172,Z3931,Z172,Z172⟩,Z962,Z1867,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u1 Z411 1),Z4010,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u95 Z1160 95),(R u34 Z2137 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z607,(R Z4079 u103 103),Z607,Z607⟩,Z1341,Z2309,Z3553⟩,⟨⟨(R u95 Z762 95),Z4158,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1534,(R u34 (R u18 Z2560 18) 34),Z3799⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3950,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1008 82),(R u98 Z1938 98),(R u104 Z2901 104)⟩,⟨⟨(R u65 Z452 65),Z4027,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1205,(R (R Z2196 u47 47) u59 59),(R Z3229 u128 128)⟩,⟨⟨Z631,(R Z4109 u103 103),Z631,Z631⟩,(R Z1391 u123 123),Z2341,Z3615⟩,⟨Z791,(R Z1627 u31 31),(R (R Z2646 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨Z305,Z3967,Z305,Z305⟩,Z1076,(R u104 Z2057 104),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z524,Z4044,Z524,Z524⟩,Z1251,Z2233,Z3395⟩,⟨⟨Z663,Z4125,Z663,Z663⟩,Z1440,Z2367,Z3684⟩,⟨(R Z824 u96 96),(R u98 Z1739 98),Z2697,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3900,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z859 65) 82),Z1751,Z2710⟩,⟨⟨Z314,Z3974,Z314,Z314⟩,(R u18 Z1087 18),Z2070,Z2989⟩,⟨⟨Z532,Z4049,Z532,Z532⟩,Z1265,Z2247,Z3432⟩,⟨⟨Z670,Z4130,Z670,Z670⟩,Z1464,Z2374,Z3706⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3918,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z914 82),(R u98 Z1828 98),Z2781⟩,⟨⟨Z380,Z3995,Z380,Z380⟩,Z1130,(R Z2111 u97 97),Z3071⟩,⟨⟨Z564,(R (R Z4067 u96 96) u103 103),Z564,Z564⟩,(R u82 Z1316 82),Z2269,Z3496⟩,⟨⟨Z723,Z4146,Z723,Z723⟩,Z1500,(R u104 Z2476 104),Z3759⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3937,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z972 18),Z1898,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u1 Z423 1),Z4015,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1182,(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z615,Z4091,Z615,Z615⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨⟨Z780,Z4163,Z780,Z780⟩,(R Z1547 u96 96),(R u98 (R u82 Z2587 82) 98),Z3823⟩⟩,⟨⟨⟨Z244,Z3956,Z244,Z244⟩,Z1021,(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z492,Z4032,Z492,Z492⟩,Z1218,(R (R Z2219 u111 111) u123 123),Z3323⟩,⟨⟨Z645,Z4114,Z645,Z645⟩,Z1401,Z2351,Z3620⟩,⟨Z796,(R u34 (R u1 Z1663 1) 34),Z2668,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3904,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z886 18),Z1781,Z2732⟩,⟨⟨Z320,Z3978,Z320,Z320⟩,(R u18 Z1095 18),Z2086,Z2995⟩,⟨⟨Z542,Z4054,Z542,Z542⟩,Z1277,Z2254,Z3456⟩,⟨⟨Z700,Z4134,Z700,Z700⟩,(R Z1472 u61 61),Z2378,Z3721⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,Z937,(R u104 (R u98 Z1838 98) 104),Z2788⟩,⟨⟨(R u104 Z392 104),Z3999,(R u104 Z392 104),(R u104 Z392 104)⟩,(R u55 Z1139 55),Z2117,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z588,(R Z4072 u96 96),Z588,Z588⟩,(R u82 Z1325 82),Z2275,Z3510⟩,⟨⟨Z735,Z4151,Z735,Z735⟩,Z1504,Z2511,Z3764⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3942,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z983 18),(R u34 Z1910 34),(R u55 Z2829 55)⟩,⟨⟨(R u65 Z440 65),(R Z4019 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1191,(R u98 Z2161 98),Z3222⟩,⟨⟨Z620,Z4101,Z620,Z620⟩,Z1370,Z2329,Z3591⟩,⟨⟨Z784,Z4167,Z784,Z784⟩,(R u127 (R u95 Z1595 95) 127),(R u55 Z2613 55),Z3835⟩⟩,⟨⟨⟨Z275,Z3960,Z275,Z275⟩,Z1053,(R (R Z1980 u40 40) u47 47),Z2947⟩,⟨⟨(R Z510 u66 66),Z4036,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1230 u96 96),Z2223,Z3333⟩,⟨⟨Z651,Z4118,Z651,Z651⟩,Z1413,Z2358,Z3637⟩,⟨Z807,(R u34 Z1719 34),Z2680,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3910,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z901 82),(R (R Z1795 u97 97) u103 103),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z331,Z3982,Z331,Z331⟩,(R u82 Z1113 82),Z2094,Z3003⟩,⟨⟨Z547,Z4058,Z547,Z547⟩,Z1286,Z2258,Z3464⟩,⟨⟨Z709,Z4138,Z709,Z709⟩,(R u95 Z1476 95),Z2435,Z3733⟩⟩,⟨⟨⟨Z141,(R Z3928 u103 103),Z141,Z141⟩,Z952,Z1852,Z2804⟩,⟨⟨(R u104 Z399 104),Z4007,(R u104 Z399 104),(R u104 Z399 104)⟩,(R Z1150 u31 31),(R u34 Z2128 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z597,(R Z4076 u96 96),Z597,Z597⟩,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3536⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4155,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1516,(R Z2539 u97 97),Z3774⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3946 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z998 82),(R u104 (R u98 Z1932 98) 104),(R u55 Z2866 55)⟩,⟨⟨(R u65 Z447 65),Z4024,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,(R (R Z2191 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z626,(R Z4106 u103 103),Z626,Z626⟩,(R u95 Z1379 95),Z2333,Z3596⟩,⟨Z788,(R (R u95 Z1600 95) u96 96),(R (R Z2641 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨Z300,Z3964,Z300,Z300⟩,Z1065,(R u104 Z2054 104),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z518,Z4041,Z518,Z518⟩,Z1242,Z2229,Z3372⟩,⟨⟨Z657,Z4122,Z657,Z657⟩,Z1429,Z2363,Z3670⟩,⟨Z816,(R u98 Z1735 98),Z2691,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3914,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z907 82),(R u34 Z1815 34),(R Z2751 u125 125)⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,(R u82 Z1120 82),Z2102,Z3013⟩,⟨⟨Z556,Z4062,Z556,Z556⟩,(R u18 Z1297 18),Z2265,Z3489⟩,⟨⟨Z719,Z4142,Z719,Z719⟩,(R u95 Z1484 95),(R (R (R Z2459 u40 40) u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨Z184,Z3933,Z184,Z184⟩,Z963,Z1875,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u1 Z414 1),Z4011,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u95 Z1163 95),(R u98 Z2145 98),(R Z3123 u128 128)⟩,⟨⟨Z610,Z4081,Z610,Z610⟩,Z1344,Z2311,Z3559⟩,⟨⟨(R Z772 u111 111),Z4159,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1535,(R u34 (R u18 Z2561 18) 34),Z3800⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3951,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1009 82),(R u104 (R u98 Z1942 98) 104),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,Z1211,Z2198,Z3317⟩,⟨⟨Z632,(R Z4110 u103 103),Z632,Z632⟩,Z1394,Z2343,Z3616⟩,⟨Z792,(R (R Z1628 u31 31) u64 64),Z2647,Z3858⟩⟩,⟨⟨⟨Z307,(R Z3969 u103 103),Z307,Z307⟩,(R u18 Z1077 18),(R u104 (R Z2058 u103 103) 104),Z2965⟩,⟨⟨Z525,Z4045,Z525,Z525⟩,Z1254,Z2235,Z3399⟩,⟨⟨Z664,Z4126,Z664,Z664⟩,(R Z1441 u96 96),Z2368,Z3686⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2699,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z862 65) 82),Z1753,(R u55 Z2712 55)⟩,⟨⟨Z315,Z3975,Z315,Z315⟩,(R u18 Z1088 18),Z2076,Z2991⟩,⟨⟨Z536,(R Z4050 u96 96),Z536,Z536⟩,Z1268,Z2250,Z3437⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,(R (R Z1469 u31 31) u61 61),Z2375,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3919,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),Z2782⟩,⟨⟨(R u104 Z383 104),Z3996,(R u104 Z383 104),(R u104 Z383 104)⟩,Z1132,(R Z2112 u97 97),Z3087⟩,⟨⟨Z565,(R Z4068 u96 96),Z565,Z565⟩,(R u82 Z1319 82),Z2270,Z3498⟩,⟨⟨Z724,Z4148,Z724,Z724⟩,Z1501,(R u104 Z2479 104),Z3760⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3938,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z974 18),(R (R Z1900 u97 97) u103 103),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u1 Z424 1),Z4016,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1184,(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z616,Z4093,Z616,Z616⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨⟨Z781,Z4164,Z781,Z781⟩,(R Z1548 u96 96),Z2594,Z3824⟩⟩,⟨⟨⟨Z247,Z3957,Z247,Z247⟩,Z1023,(R u55 Z1970 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z497,Z4033,Z497,Z497⟩,Z1224,(R Z2220 u123 123),Z3325⟩,⟨⟨Z646,Z4115,Z646,Z646⟩,Z1404,Z2354,Z3632⟩,⟨Z797,(R u34 (R u1 Z1666 1) 34),Z2670,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3906 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z890 18),Z1782,Z2733⟩,⟨⟨Z323,Z3979,Z323,Z323⟩,(R u82 Z1103 82),Z2089,Z2997⟩,⟨⟨Z543,Z4055,Z543,Z543⟩,Z1280,Z2255,Z3460⟩,⟨⟨Z702,Z4135,Z702,Z702⟩,(R (R Z1473 u31 31) u61 61),Z2379,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3924,(R u65 Z129 65),(R u65 Z129 65)⟩,Z939,(R u98 Z1839 98),Z2789⟩,⟨⟨(R u104 Z394 104),Z4000,(R u104 Z394 104),(R u104 Z394 104)⟩,(R u55 Z1142 55),(R u34 Z2119 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z590,(R Z4073 u96 96),Z590,Z590⟩,(R u82 Z1328 82),Z2276,Z3521⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4152,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1510,Z2525,Z3765⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3943,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z985 18),(R u34 Z1911 34),Z2859⟩,⟨⟨(R u65 Z441 65),Z4020,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,(R u98 Z2163 98),Z3223⟩,⟨⟨Z621,(R Z4103 u103 103),Z621,Z621⟩,(R u95 Z1372 95),Z2330,Z3593⟩,⟨Z785,(R u127 (R u95 Z1597 95) 127),Z2623,Z3837⟩⟩,⟨⟨⟨Z287,Z3961,Z287,Z287⟩,Z1058,(R u104 Z2051 104),Z2948⟩,⟨⟨Z512,(R Z4038 u103 103),Z512,Z512⟩,Z1235,Z2224,Z3337⟩,⟨⟨Z652,Z4119,Z652,Z652⟩,Z1423,Z2359,Z3639⟩,⟨Z808,(R u34 Z1720 34),Z2681,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3911,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z902 82),Z1799,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z332,Z3983,Z332,Z332⟩,(R u82 Z1114 82),Z2096,Z3004⟩,⟨⟨Z548,Z4059,Z548,Z548⟩,Z1287,Z2259,Z3465⟩,⟨⟨Z713,Z4139,Z713,Z713⟩,Z1478,Z2448,Z3735⟩⟩,⟨⟨⟨Z146,Z3929,Z146,Z146⟩,Z953,Z1854,Z2805⟩,⟨⟨Z400,Z4008,Z400,Z400⟩,Z1156,(R u34 Z2131 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z599,(R Z4077 u96 96),Z599,Z599⟩,(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3546⟩,⟨⟨(R u95 Z753 95),Z4156,(R u95 Z753 95),(R u95 Z753 95)⟩,Z1532,(R u34 (R u18 Z2551 18) 34),Z3793⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3947,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1000 82),(R u98 Z1936 98),(R u104 Z2897 104)⟩,⟨⟨(R u65 Z449 65),Z4025,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1200,(R (R Z2193 u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z628,(R Z4107 u103 103),Z628,Z628⟩,Z1381,Z2337,Z3613⟩,⟨Z789,Z1617,(R (R Z2642 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨Z302,Z3965,Z302,Z302⟩,Z1069,(R u104 Z2055 104),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z519,Z4042,Z519,Z519⟩,Z1247,Z2230,Z3384⟩,⟨⟨Z659,Z4123,Z659,Z659⟩,Z1430,Z2364,Z3680⟩,⟨Z818,(R u98 Z1736 98),Z2692,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3915,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z909 82),(R Z1824 u40 40),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z354,(R Z3988 u96 96),Z354,Z354⟩,(R u82 Z1121 82),Z2103,Z3015⟩,⟨⟨Z557,Z4063,Z557,Z557⟩,(R u18 Z1299 18),Z2266,Z3491⟩,⟨⟨Z720,Z4143,Z720,Z720⟩,(R u95 Z1485 95),(R (R (R Z2460 u40 40) u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨Z185,Z3934,Z185,Z185⟩,Z964,Z1886,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u1 Z417 1),Z4012,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u95 Z1166 95),(R u98 Z2148 98),Z3177⟩,⟨⟨Z612,Z4083,Z612,Z612⟩,Z1355,Z2320,Z3560⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,Z1536,(R u98 (R u82 Z2577 82) 98),Z3813⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3952,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1010 82),(R u104 (R u98 Z1943 98) 104),Z2912⟩,⟨⟨(R Z483 u2 2),Z4029,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1212,Z2211,Z3318⟩,⟨⟨Z633,(R Z4111 u103 103),Z633,Z633⟩,Z1395,Z2344,Z3617⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),Z2652,Z3860⟩⟩,⟨⟨⟨Z308,Z3970,Z308,Z308⟩,(R u18 Z1081 18),(R u104 (R Z2059 u103 103) 104),Z2966⟩,⟨⟨Z529,Z4046,Z529,Z529⟩,Z1256,Z2240,Z3412⟩,⟨⟨Z665,Z4127,Z665,Z665⟩,(R Z1442 u96 96),Z2369,Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),Z2700,Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
