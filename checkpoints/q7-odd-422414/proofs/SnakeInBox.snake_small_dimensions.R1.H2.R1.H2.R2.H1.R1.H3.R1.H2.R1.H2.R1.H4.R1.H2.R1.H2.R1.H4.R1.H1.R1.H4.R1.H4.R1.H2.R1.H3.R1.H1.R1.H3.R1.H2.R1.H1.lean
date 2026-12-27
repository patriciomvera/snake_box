import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 90119) (lf 129205167038635) (lf 12322848423588720590862) (lf 3260675)) (node (lf 113809185431691) (lf 132504104607889) (lf 16443416787) (lf 3195205)) (node (lf 10330573028832560971784) (lf 103916399648939) (lf 139103053766813) (lf 3473779)) (node (lf 12953313425) (lf 13893181639) (lf 1135039063399416012) (lf 102266258800686))) (node (node (lf 11208351879) (lf 12684992683) (lf 62128917192783) (lf 3522841)) (node (lf 7600842263877932630150) (lf 1482805) (lf 1777753) (lf 3539279)) (node (lf 32437673615371) (lf 68723839311901) (lf 70925010313297) (lf 3408255)) (node (lf 1008911880251736208) (lf 14564335817) (lf 132506990739664) (lf 119859653066816))) (node (node (lf 1812062219) (lf 96218744414351) (lf 132506252353743) (lf 3162411)) (node (lf 10403111059) (lf 3825623079) (lf 121510733439179) (lf 3490145)) (node (lf 120409073868947) (lf 9298010295745849426076) (lf 7584161865) (lf 1179664)) (node (lf 96218610196615) (lf 120410416455883) (lf 16913440948) (lf 138553095848026))) (node (node (lf 1171471) (lf 62125695672337) (lf 14698586323) (lf 3522871)) (node (lf 2080579607) (lf 106115288604825) (lf 68725718605853) (lf 3506539)) (node (lf 10551960965571011592206) (lf 11806492703664705601584) (lf 1941613) (lf 119857237147676)) (node (lf 15637815465) (lf 5436448781) (lf 1139544861982818492) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 129205167022219) (lf 114912858267791) (lf 3350935)) (node (lf 96217938927759) (lf 1466419) (lf 16443482325) (lf 3342661)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 139103053717661) (lf 3277173)) (node (lf 12953297049) (lf 113263121064070) (lf 1974385) (lf 123156980039726))) (node (node (lf 13356032135) (lf 15906349229) (lf 53331750395921) (lf 3359007)) (node (lf 11879456911) (lf 7852204085) (lf 15101272277) (lf 3342675)) (node (lf 85232590957988797898440714) (lf 106115557187765) (lf 15101305049) (lf 3539327)) (node (lf 1417385) (lf 14564270217) (lf 1085497268139327664) (lf 1572928))) (node (node (lf 5033385995) (lf 96768768655502) (lf 132505178579089) (lf 3359023)) (node (lf 14161436819) (lf 1396149973103820838) (lf 120960977617098) (lf 3408231)) (node (lf 8043618171440365453450) (lf 4362592303) (lf 15638003880) (lf 105563317338136)) (node (lf 3288670247) (lf 120410416439435) (lf 68727329366077) (lf 138553498501216))) (node (node (lf 43431850270727) (lf 91882494582086001678942224) (lf 119860996235410) (lf 3473723)) (node (lf 10256524826167014998022) (lf 105565532782744) (lf 53332555702301) (lf 3309933)) (node (lf 86441664369572064459407374) (lf 12953559217) (lf 68726792478765) (lf 1277980)) (node (lf 1400875) (lf 15906480331) (lf 210015311609918) (lf 1400875)))) (node (node (node (lf 2617368583) (lf 3288703019) (lf 114363102478478) (lf 3514795)) (node (lf 113810124955787) (lf 3557187603) (lf 1777875) (lf 3342663)) (node (lf 32437673631771) (lf 1548349) (lf 9298167940976408625308) (lf 3187075)) (node (lf 15101075613) (lf 7047028807) (lf 62129454063665) (lf 113262180548666))) (node (node (lf 40133852274697) (lf 26941189316623) (lf 62128917192721) (lf 3490079)) (node (lf 1204243) (lf 12148170901) (lf 14564270233) (lf 3440987)) (node (lf 102814874558603) (lf 103916399665309) (lf 876643) (lf 95667175669776)) (node (lf 1368103) (lf 58829979623499) (lf 203417436569650) (lf 128656685744206))) (node (node (lf 10403045515) (lf 26941189365777) (lf 8265082710607389065360) (lf 3506479)) (node (lf 46731190542357) (lf 1515577) (lf 990912328639266970) (lf 3539303)) (node (lf 10478164998020038606860) (lf 4228341791) (lf 1630362445917470762) (lf 128653061865496)) (node (lf 7046897705) (lf 1053955576194228362) (lf 14020102025498824769596) (lf 1966192))) (node (node (lf 25840603750411) (lf 97318524493969) (lf 7852433491) (lf 3350935)) (node (lf 10268893319) (lf 33539064422427) (lf 123709890978005) (lf 3408241)) (node (lf 87421510402190) (lf 1679561) (lf 139104396091627) (lf 105563719991326)) (node (lf 58827831894059) (lf 15906611405) (lf 8657969249) (lf 58827831894059)))) (node (node (node (lf 4765048839) (lf 3288702989) (lf 53331750412365) (lf 3244303)) (node (lf 113811198697607) (lf 3959840787) (lf 1728711) (lf 3359055)) (node (lf 50029725442059) (lf 68723839311931) (lf 6376087631) (lf 3416479)) (node (lf 15101075601) (lf 14027399367) (lf 13577380161132188794928) (lf 131953878499386))) (node (node (lf 900812294652559497) (lf 11142112670088899641358) (lf 114912858316945) (lf 3227941)) (node (lf 3422773267) (lf 12685058197) (lf 12765570287955625001034) (lf 3318163)) (node (lf 120407194820755) (lf 139101174472885) (lf 196819561496614) (lf 119856431841296)) (node (lf 3154436103) (lf 58829174300683) (lf 8389566549) (lf 123159932829786))) (node (node (lf 13624369291) (lf 62126769446959) (lf 6107603027) (lf 3408183)) (node (lf 1237015) (lf 4362543129) (lf 53332555817037) (lf 3359083)) (node (lf 8117414155484147122316) (lf 1581121) (lf 15839617226) (lf 86871887822876)) (node (lf 11342766217) (lf 6241755211) (lf 139104597410012) (lf 11342766217))) (node (node (lf 43433863667727) (lf 132503030849681) (lf 7852499029) (lf 3473729)) (node (lf 1253401) (lf 11584834534455804051482) (lf 139103053766869) (lf 3539313)) (node (lf 15100797085) (lf 1630279) (lf 139104127639725) (lf 128653464518686)) (node (lf 10994736874783114616842) (lf 43435743043599) (lf 3187075) (lf 10994736874783114616842))))) (node (node (node (node (lf 141838208024582) (lf 102816082649227) (lf 12322848423038629232654) (lf 3285391)) (node (lf 87420906365063) (lf 7084346957107568115856) (lf 14295916693) (lf 3227973)) (node (lf 12416393367) (lf 103916399583387) (lf 139103322218709) (lf 3506547)) (node (lf 15100797073) (lf 113812943986823) (lf 1080994218401956012) (lf 105564793733166))) (node (node (lf 13355835527) (lf 15906218155) (lf 53331750412305) (lf 3244315)) (node (lf 7600842271574514024582) (lf 3825639475) (lf 53332287332377) (lf 3244369)) (node (lf 50029859659787) (lf 68723570810909) (lf 12987084341976450695256) (lf 3441023)) (node (lf 1008911880117485712) (lf 15638077641) (lf 132506990739632) (lf 123158187999296))) (node (node (lf 2885804043) (lf 792729753094504590) (lf 123709085573265) (lf 3244331)) (node (lf 12013723795) (lf 3825623063) (lf 121510733439131) (lf 3514795)) (node (lf 120409073868939) (lf 9298023808193998979228) (lf 7584161833) (lf 138548129792016)) (node (lf 11678318759) (lf 129206509478091) (lf 16443408564) (lf 128657893703776))) (node (node (lf 17043571204107) (lf 35737416572945) (lf 14295916691) (lf 3359035)) (node (lf 1677910023) (lf 105565532881064) (lf 68725987057749) (lf 3539307)) (node (lf 10551960982613777399830) (lf 11806492703664705568816) (lf 68727060930667) (lf 123155772080156)) (node (lf 12416524425) (lf 7315628109) (lf 1056863) (lf 12416524425)))) (node (node (node (lf 9799024774) (lf 837765199746654346) (lf 113813078204559) (lf 3416479)) (node (lf 113810124972175) (lf 3959857203) (lf 16443416725) (lf 3162439)) (node (lf 1269787) (lf 103366643826842) (lf 139103053652125) (lf 3342709)) (node (lf 15100780697) (lf 1646665) (lf 62129722695761) (lf 131953073193006))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 62127843418129) (lf 3408159)) (node (lf 14026940559) (lf 7852236853) (lf 14564368537) (lf 3211609)) (node (lf 102815008792731) (lf 106115557187757) (lf 15101305041) (lf 83572547584016)) (node (lf 1482921) (lf 15638012041) (lf 7852548147) (lf 138551351017536))) (node (node (lf 5033517067) (lf 96218677297294) (lf 132506252353737) (lf 3408175)) (node (lf 7748434236364146507923) (lf 1396149973103820822) (lf 990912328639266970) (lf 3424615)) (node (lf 8043618172539877081226) (lf 4362592287) (lf 1925227) (lf 113259898847256)) (node (lf 3825541159) (lf 129206509461643) (lf 68727329235005) (lf 131957099724906))) (node (node (lf 25840603766799) (lf 106114751783085) (lf 1744981) (lf 3506491)) (node (lf 87421443301523) (lf 1531963) (lf 68725987057693) (lf 3342701)) (node (lf 10671579287) (lf 12953526449) (lf 13429734148749316948012) (lf 138548935098396)) (node (lf 32438747504683) (lf 13758980237) (lf 8658067569) (lf 32438747504683)))) (node (node (node (lf 4764852231) (lf 4094009387) (lf 114363102445710) (lf 3547567)) (node (lf 113811198697611) (lf 3959840787) (lf 1777863) (lf 3162443)) (node (lf 50029859676187) (lf 35738222026805) (lf 6510338139) (lf 3219847)) (node (lf 12953264273) (lf 5973352521) (lf 13577380161132188991568) (lf 119859250413626))) (node (node (lf 92918464454791) (lf 25841409253391) (lf 101553901283135817486237712) (lf 3522847)) (node (lf 1543675923) (lf 16443154611) (lf 1794139) (lf 3473755)) (node (lf 120407060603019) (lf 139100906021045) (lf 7047241767) (lf 102264245534736)) (node (lf 3154452519) (lf 58829040082955) (lf 203417436438578) (lf 131955220676686))) (node (node (lf 11476787339) (lf 35737416622121) (lf 8855378520966094717072) (lf 3522863)) (node (lf 86321931657363) (lf 4362543157) (lf 120410617757850) (lf 3178857)) (node (lf 12684861595) (lf 516143) (lf 1630362445917274154) (lf 131951596797976)) (node (lf 7046766601) (lf 1053962173263995018) (lf 14020102025498287898684) (lf 138554572243056))) (node (node (lf 43432789794827) (lf 132503030849705) (lf 5704933397) (lf 3375425)) (node (lf 10671546515) (lf 32439015923739) (lf 123709890977997) (lf 3457393)) (node (lf 10671595673) (lf 1745097) (lf 132507057873101) (lf 113260301500446)) (node (lf 58827026554891) (lf 15906480269) (lf 8657969217) (lf 58827026554891)))) (node (node (node (lf 11208302727) (lf 7315267629) (lf 62127843434573) (lf 3277079)) (node (lf 113811198828687) (lf 102816485367955) (lf 1728663) (lf 3408207)) (node (lf 50031738724379) (lf 68723570860061) (lf 6376087583) (lf 3539325)) (node (lf 864778000343957648) (lf 14564270279) (lf 13577380161131920359472) (lf 1523770))) (node (node (lf 1138699) (lf 11142112669538808283150) (lf 123709085573321) (lf 3260709)) (node (lf 5570256915) (lf 16443220149) (lf 12765570287955625000986) (lf 3375457)) (node (lf 102815008776331) (lf 139101174472877) (lf 196819561267238) (lf 123154966773776)) (node (lf 385063) (lf 58829979607051) (lf 8389566517) (lf 128657491050586))) (node (node (lf 13624500363) (lf 62125695688721) (lf 5704933395) (lf 3424567)) (node (lf 17044108140563) (lf 3825541145) (lf 68725987057755) (lf 3391851)) (node (lf 1302559) (lf 35738222010417) (lf 15839617194) (lf 102265050841116)) (node (lf 15637749927) (lf 7315497035) (lf 139104597409980) (lf 15637749927))) (node (node (lf 81605370651179753903570950) (lf 132504104607917) (lf 7852433429) (lf 3522881)) (node (lf 48932092846103) (lf 11584834534455803985946) (lf 121510733455517) (lf 3359091)) (node (lf 10671562897) (lf 5302198343) (lf 139104396091597) (lf 131951999451166)) (node (lf 10994736881380184383498) (lf 12322848423588720623686) (lf 3195139) (lf 10994736881380184383498))))) (node (node (node (node (lf 1138823) (lf 129205167055019) (lf 114912858300615) (lf 3293443)) (node (lf 96216999387271) (lf 8855234388183685070992) (lf 14832836821) (lf 3260741)) (node (lf 12416393353) (lf 102816351084699) (lf 139103322218701) (lf 3539315)) (node (lf 15101075615) (lf 13490512007) (lf 1135037413930401964) (lf 113261375242286))) (node (node (lf 11208417415) (lf 12685025453) (lf 62127843434513) (lf 3391773)) (node (lf 1187857) (lf 4094107701) (lf 53332287234073) (lf 3162451)) (node (lf 50031738740763) (lf 68723570745373) (lf 12987084341976450695248) (lf 3473791)) (node (lf 368681) (lf 14027399305) (lf 132506990543024) (lf 128655746220096))) (node (node (lf 5033287691) (lf 96768768688294) (lf 132505178595473) (lf 3309867)) (node (lf 12013756563) (lf 3825524759) (lf 121510733373595) (lf 3539297)) (node (lf 6862900449933387776138) (lf 4362592315) (lf 1621357445551554600) (lf 85772107743256)) (node (lf 11275657350) (lf 129207314784459) (lf 2072701) (lf 131956428636256))) (node (node (lf 43431850270731) (lf 62126769446953) (lf 120410819158163) (lf 3391803)) (node (lf 2080563219) (lf 105565532881048) (lf 53332555767837) (lf 3178861)) (node (lf 10551960982613777399822) (lf 11806492703664571351088) (lf 62129722712109) (lf 128653330300956)) (node (lf 15637881001) (lf 14027432139) (lf 1056831) (lf 15637881001)))) (node (node (node (lf 1105927) (lf 1053937981860438154) (lf 114363102478534) (lf 3449251)) (node (lf 113811198713999) (lf 434227) (lf 9003002018649834406036) (lf 3211591)) (node (lf 17044376608787) (lf 103366643761306) (lf 8265136760400524181660) (lf 3252619)) (node (lf 12953297041) (lf 5436416071) (lf 62129722695729) (lf 1425454))) (node (node (lf 13745036271623) (lf 1433647) (lf 62128917192777) (lf 3440927)) (node (lf 14027202705) (lf 12416622771) (lf 15101272265) (lf 3359067)) (node (lf 120407194837147) (lf 106115557187741) (lf 15101272273) (lf 85771570872336)) (node (lf 1482925) (lf 1663051) (lf 7852417075) (lf 119860592590926))) (node (node (lf 11476770955) (lf 1450033) (lf 132505178546321) (lf 3440943)) (node (lf 15944596496403) (lf 1396149973103722518) (lf 120960977617050) (lf 3457383)) (node (lf 10478164980977407000588) (lf 516155) (lf 59930564976683) (lf 119856968712216)) (node (lf 3825606697) (lf 129207314768011) (lf 14020102025498824900700) (lf 1917034))) (node (node (lf 43432789811215) (lf 132503030849709) (lf 5973385299) (lf 3522875)) (node (lf 10268893331) (lf 33539064487979) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 10671579279) (lf 106115490054320) (lf 13429788191944845393964) (lf 95668115193886)) (node (lf 58827026571307) (lf 14832771277) (lf 8658067553) (lf 58827026571307)))) (node (node (node (lf 2617434119) (lf 3020251149) (lf 113813011087502) (lf 3383707)) (node (lf 96217938911367) (lf 483379) (lf 14564253847) (lf 3244363)) (node (lf 50029725442067) (lf 35738222026797) (lf 6510338127) (lf 3375485)) (node (lf 15100747921) (lf 7047094345) (lf 13577380161132188991536) (lf 123157785346106))) (node (node (lf 92919001391241) (lf 11142112670088899674150) (lf 123709085573325) (lf 3178789)) (node (lf 1812127763) (lf 12685090997) (lf 52232909905995) (lf 3490139)) (node (lf 120409073885339) (lf 139100906021037) (lf 6644359207) (lf 105562780467216)) (node (lf 3154452519) (lf 58829979639883) (lf 203416228479026) (lf 1687630))) (node (node (lf 13624270987) (lf 26941189333009) (lf 8855446076609772716176) (lf 3211569)) (node (lf 117108257235091) (lf 3825639449) (lf 1810525) (lf 3309929)) (node (lf 14832345243) (lf 516127) (lf 1630361895557480490) (lf 1245208)) (node (lf 11879653543) (lf 1679437) (lf 14020088509751603462204) (lf 2064508))) (node (node (lf 25840603750407) (lf 106114751783057) (lf 6241853525) (lf 3408193)) (node (lf 10671546503) (lf 94902964506261946789871642) (lf 139103322218715) (lf 3482023)) (node (lf 10671595665) (lf 1745101) (lf 132507057873069) (lf 119857371365406)) (node (lf 58827831861259) (lf 1695823) (lf 8657838145) (lf 58827831861259)))) (node (node (node (lf 13355786375) (lf 7315365933) (lf 53331750412361) (lf 3375385)) (node (lf 6420178585566483398790) (lf 12483723443) (lf 1630359) (lf 3457359)) (node (lf 32437673615379) (lf 68723839311925) (lf 6375989279) (lf 3359103)) (node (lf 1008893188419813520) (lf 15638012103) (lf 132507057856689) (lf 138550948364346))) (node (node (lf 1006739467) (lf 97318524510375) (lf 132505178595529) (lf 3309861)) (node (lf 10403094675) (lf 16443154581) (lf 12765570287955624935450) (lf 3408225)) (node (lf 120407194820747) (lf 139101174472861) (lf 196819158614054) (lf 128652524994576)) (node (lf 3154436103) (lf 12175328513094859710474) (lf 1675407238955171892) (lf 131956025983066))) (node (node (lf 42333143965709) (lf 35737416605713) (lf 6107586579) (lf 3473719)) (node (lf 1677910035) (lf 35737953542169) (lf 53332555816989) (lf 3441003)) (node (lf 17044242358287) (lf 96718788228421268288241712) (lf 129758144315562) (lf 105563585773596)) (node (lf 12416589993) (lf 6241787981) (lf 139104597278908) (lf 12416589993))) (node (node (lf 81605370723237347941498886) (lf 106114751733905) (lf 14564368595) (lf 3547567)) (node (lf 10330573028832560988180) (lf 11584825526706189451290) (lf 139103053766861) (lf 3391859)) (node (lf 12953313433) (lf 5302181895) (lf 139104396091565) (lf 1294366)) (node (lf 102816082665643) (lf 12322785372643846045710) (lf 3219847) (lf 102816082665643))))) (node (node (node (node (lf 1204359) (lf 129204361715851) (lf 114912858300559) (lf 3326211)) (node (lf 113809185431687) (lf 8855301943827363070096) (lf 16443449557) (lf 3293509)) (node (lf 14564139161) (lf 846779546229620890) (lf 139103322218653) (lf 3178869)) (node (lf 10537345169) (lf 13893165191) (lf 1135039063399170220) (lf 119858445107246))) (node (node (lf 13355901063) (lf 15906250925) (lf 62128917192781) (lf 3490077)) (node (lf 44533509398543) (lf 3825639445) (lf 1549287205720621080) (lf 3277139)) (node (lf 85231410240267290920763402) (lf 95509714830349899516968988) (lf 12987084341976450662480) (lf 3506559)) (node (lf 160532187676712) (lf 15638143177) (lf 132506722107568) (lf 131954281152576))) (node (node (lf 2885902347) (lf 96768768688270) (lf 132506252353741) (lf 3326251)) (node (lf 14161240211) (lf 3422871575) (lf 120410684874907) (lf 3359079)) (node (lf 8043492070650799079562) (lf 532543) (lf 132506789159081) (lf 102264782405656)) (node (lf 1384489) (lf 129207314800843) (lf 68727329366109) (lf 1835104))) (node (node (lf 17043571204103) (lf 62126769446929) (lf 14698569875) (lf 3440955)) (node (lf 2080563207) (lf 101716906541208) (lf 68725987057741) (lf 3244397)) (node (lf 10551960982613777367054) (lf 12953559225) (lf 68726792478797) (lf 131951865233436)) (node (lf 15637749897) (lf 14832738507) (lf 778303) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 1053944578930204810) (lf 936862535504150670) (lf 3482023)) (node (lf 96217938911371) (lf 3959857203) (lf 14564352199) (lf 3260743)) (node (lf 17044376608779) (lf 102816283967642) (lf 9298154428528259072156) (lf 3449251)) (node (lf 15100780689) (lf 5973286983) (lf 62129722499121) (lf 105565599039546))) (node (node (lf 22541666230281) (lf 26941189349391) (lf 62127843385361) (lf 3473695)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 15101272217) (lf 3391835)) (node (lf 102814874558611) (lf 139101174472891) (lf 123709823844560) (lf 86871082516496)) (node (lf 12081004712) (lf 50033081294923) (lf 203417436569682) (lf 123159127523406))) (node (node (lf 13624254603) (lf 35737416622125) (lf 132506252353681) (lf 3457327)) (node (lf 29139004497941) (lf 1396149972701069334) (lf 120960977551514) (lf 3506535)) (node (lf 10478164998020038606868) (lf 4228341807) (lf 1630362445917470794) (lf 123155503644696)) (node (lf 7046832169) (lf 981897982156300426) (lf 14020102025498824900668) (lf 138554169589866))) (node (node (lf 43433863553039) (lf 106114751783081) (lf 6241820755) (lf 3178813)) (node (lf 10671562903) (lf 33539064487963) (lf 105181121517887267174711324) (lf 3375473)) (node (lf 10671546511) (lf 178126521466952) (lf 13429788193594314162220) (lf 102265185058846)) (node (lf 58827831877675) (lf 15906513101) (lf 8658067521) (lf 58827831877675)))) (node (node (node (lf 4764917767) (lf 7315234859) (lf 1712209) (lf 3162383)) (node (lf 113810124955783) (lf 417811) (lf 1777815) (lf 3342667)) (node (lf 32437539397643) (lf 35738222026781) (lf 6510338079) (lf 3391869)) (node (lf 15101075609) (lf 7047159881) (lf 13577312604388730732592) (lf 128655343566906))) (node (node (lf 900812294115631238) (lf 11142112670088899674126) (lf 132505178595533) (lf 3195173)) (node (lf 5570224147) (lf 16443187381) (lf 50033349713947) (lf 3342685)) (node (lf 102815008776339) (lf 139100906021021) (lf 196819561496646) (lf 113259361976336)) (node (lf 335911) (lf 50033081278475) (lf 2007157) (lf 138552290541646))) (node (node (lf 11476885643) (lf 35737416622097) (lf 1728595) (lf 3359031)) (node (lf 954862087250813074) (lf 4362543145) (lf 53332555817045) (lf 3342697)) (node (lf 14832607389) (lf 4228243487) (lf 130307900137643) (lf 138548666662936)) (node (lf 12416524455) (lf 5436448843) (lf 139104127525053) (lf 12416524455))) (node (node (lf 43432789794823) (lf 132504104607919) (lf 5973385237) (lf 3440961)) (node (lf 711652314142883974) (lf 11584834534455804051498) (lf 123709890977949) (lf 3506545)) (node (lf 12953313437) (lf 14228750536) (lf 139104127639757) (lf 123155906297886)) (node (lf 10994520702001000833034) (lf 44535523139599) (lf 3162371) (lf 10994520702001000833034)))) (node (node (node (lf 10134610055) (lf 11879686315) (lf 62127843434569) (lf 3424537)) (node (lf 7600770206283894702214) (lf 12081062034) (lf 118761350283414) (lf 3490127)) (node (lf 50029859659795) (lf 68723839311917) (lf 53332555800657) (lf 3383707)) (node (lf 1008911880251736216) (lf 13490512009) (lf 132507057660081) (lf 113262583201856))) (node (node (lf 2885787659) (lf 97318524510351) (lf 114912858284177) (lf 3326245)) (node (lf 12013707411) (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3473761)) (node (lf 120409073901723) (lf 7084401006900703232156) (lf 1908841) (lf 131951059927056)) (node (lf 319495) (lf 12175328519691929477130) (lf 139104664330421) (lf 1785946))) (node (node (lf 918828892453707914) (lf 62126769446957) (lf 1522266157712302098) (lf 3506487)) (node (lf 17044108140551) (lf 106115288703129) (lf 51133398229021) (lf 3457387)) (node (lf 10551816850382935736334) (lf 11806492703664705601592) (lf 15772237994) (lf 113260167282716)) (node (lf 11879653513) (lf 7315529805) (lf 139104060407996) (lf 11879653513))) (node (node (lf 96216999387275) (lf 132504104607913) (lf 14832804051) (lf 3178821)) (node (lf 10330573028832560988168) (lf 11584834533905444192282) (lf 121510733389981) (lf 3424627)) (node (lf 15100797081) (lf 1468216364308684806) (lf 139104127393965) (lf 138549069316126)) (node (lf 129204361732267) (lf 12322848423588720623630) (lf 3227907) (lf 129204361732267))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5e39d825b0f11 0x1e0e12d82670f05 0x1e0c39882590e69 0x108428a83fa8f07) (w 0x1f6e1d083768fb3 0x1f7620a83990821 0x18a2363c71f0d8d 0x1f7e33986298e3e)) (q (w 0x19ca3f0c70f0c99 0x1f7c1b047e38e3e 0xd2c09281628fbf 0x1efc3be879b0a26) (w 0x1f9e029809c8fcb 0xc2a33dc6130cf5 0x99c1b147e98216 0x1fb609287948fd7))) (q (q (w 0x1922258c4b106ed 0x1c742f447ef8e3e 0x1c7c38e47f18c2a 0x149c3f9c5e90d76) (w 0x198e38f86628feb 0x1fde3bd84310e5d 0x69c34386b90c79 0x1b323fdc36f0ff3)) (q (w 0x1ffe29e87fd8c1e 0x1322400c7e30c91 0xf943ed4803878e 0x201e38f86ee900b) (w 0x10fc1bb48098e3a 0x184c31944398872 0x1a0c38686e6887f 0x92a2b6c36f0ada)))) (q (q (q (w 0x6ec11a480b840a 0x203e12c8362901b 0x1ca2393c7270bd1 0x18ce31985e90c26) (w 0x204632786f50c5d 0x592409c3550ee1 0x145c3ba4815824a 0x146c3bb48178a26)) (q (w 0x152240bc8170f72 0xc641ae4819873a 0x96411a88011037 0x10dc1bb434f869e) (w 0x20761cc83891003 0x176a3f4c3110fd1 0x19ca40fc2210446 0x15c42d048218cc6))) (q (q (w 0x1d7c1e387649047 0x15c42ac48258ec2 0x1eac196879c904f 0x20ae16f81ae9053) (w 0x20a419e83370f1d 0x1c5c38c86bc9053 0x17f435584a6905b 0x1aae1a28360894f)) (q (w 0x1a72417c6c30d81 0x1b0c34f469d8dea 0x20c6306865a8d3f 0x20ce38b87190ce9) (w 0x1ab241ac34d0edd 0x20de35d86ad8e3e 0x199241cc6110cd5 0x20f6315883b8e32))))) (q (q (q (q (w 0xdda41cc8390d69 0x119c005483f8876 0x20fe279883e9083 0xdda391c7230bd1) (w 0x20aa421c5050a06 0xf04267482b85c2 0x12ac258484589fa 0x1e1c04d87ac8957)) (q (w 0x2c04887ac8963 0x2126307864e908f 0x1eba425c6790472 0x127a426c00b0122) (w 0x26c3c4484f8816 0x210426948518f5e 0x214e24e84149083 0x2a42ac43506ed))) (q (q (w 0x1f0242bc139027a 0x195a42cc7c90a26 0x216e33986578e3e 0x184432f485d859a) (w 0x18b242fc631059a 0x1bd439248619062 0x8e4327c5e90c9e 0x194e309865290c7)) (q (w 0x1c5a432c4fd06ed 0x184431847178e32 0x1844360852490cf 0x21ae04d824690d3) (w 0x18c411c86110ca1 0x18c633f836e8c23 0x18260d386090c7d 0xa9e1b782a70ff1)))) (q (q (q (w 0xc2231fc3c9099d 0x1946195836d043e 0x5c23fcc32f0615 0x244005486d827e) (w 0x244047878490df 0x4ec09b800a90e3 0x21d6102824490e7 0x21de09d808f02e1)) (q (w 0xdb243cc09b02e1 0x20ec32c487b84ee 0x21fe16782f910fb 0x1a62440c84b06c1) (w 0x221635d88838e3e 0x1ea2443c7190d5d 0xe0420948898bde 0x22362f987a89117))) (q (q (w 0x1f1a447c69d0c5d 0x17c43e348918bda 0x1ea42fa87c69127 0x1846308815e912b) (w 0x1a023f0c7e10cb5 0x272253c36f094e 0x225e209840d00aa 0x1daa44cc3c90991)) (q (w 0x1c7244dc319062e 0x1c762f483610fc6 0xc843e747e38642 0x146c3df489d8eca) (w 0x14743da489f8efa 0x14c43bc48a18efa 0x229629887c29147 0x229e0498203048d)))))) (q (q (q (q (q (w 0xd5c11c881102cd 0x207640e85a69153 0x16942d183a30a91 0x18ce31981669157) (w 0x169a449c8930fa1 0x1152456c3a1074e 0x104c20a83a107ca 0x1bce30786f2915f)) (q (w 0x1d8c3e484e10f71 0x884114855c9163 0x22d61f785869167 0x22de1b9837508a9) (w 0xb9245cc71f0db1 0xb9a172c2e90356 0xd8a174c1a9035a 0x212c1b148bb84ae))) (q (q (w 0x212e2f385e304ae 0x22f61bc8457093d 0xc2418680c5053d 0x230638786fe917f) (w 0x1bea36cc8070db1 0x4d440b46fb8e3e 0xb8c0d483430256 0x1c7e184830f056a)) (q (w 0xd0a461c5610b45 0x4fc18582b502e6 0x2316172877d0f7e 0x169c2d183ef0b09) (w 0x169a464c1e5118f 0xdc41f788cb8a92 0x2324466c8ab0b0a 0x23461c38412919f)))) (q (q (q (w 0x1f1c28b85131189 0x6a40d682e2918b 0x134c1f383d091a7 0x235e04d88d5899a) (w 0x1df446cc22d0962 0x7740eb820d0492 0x32418282e30012 0x144c46282ad053e)) (q (w 0x234c3e385170a2a 0x134c24c841485c7 0x145440b8773118b 0x3bc0b848db8a2e) (w 0x15c02d805311b6 0xb9446982e3041e 0x40c17242e38f8e 0x10543da410382e2))) (q (q (w 0xa40a4849f098e 0x92c0eb81c5000e 0x23760ee828291b7 0x1ecc0dd81f1069d) (w 0x1e143c887b70f62 0x70a1a7c5e30f3e 0xe1c01548df83ae 0x2c09c87be91c3)) (q (w 0x233c1a788df11c2 0x144c16888db11ba 0x234c17187c70a2a 0x41c0b9817b020a) (w 0xa7a082c2e501de 0x1c7e38f8137055a 0x1c7c082813d0f7d 0x41617187c70a26))))) (q (q (q (q (w 0x22c0dd884b0e71 0x144c3d687a10962 0x2a46dc0610a2a 0x233c1a748df812e) (w 0x2c04a808311ba 0x1f1c28a82d111be 0xb8c38f810500a2 0x4e446d42e391a6)) (q (w 0x4143e382d105c6 0x134c083884e820b 0x237c17280f308ce 0x41e08281030122) (w 0xb8e2e8883306bd 0x212a1a7c5150f69 0x1ce43d0871f8376 0x26c04581070f0e))) (q (q (w 0x4140818061069e 0x40e3e3851305a2 0x102c082c4ab093d 0x119c07684d30782) (w 0x145c081877c820f 0x22e438a41038f8e 0xe1c20a47878a9e 0x1df2427c00b1067)) (q (w 0x234e3e388cf8a2e 0x102c2888485093d 0x119c26984cd0782 0x154a46dc0f30272) (w 0x2a36cc5990db2 0x237e07a88dd81e6 0x238e26981710792 0x169c2d184370b09)))) (q (q (q (w 0x22ac1b8858491cb 0x239646488e50a92 0x239e15682b50615 0x25c005817711b5) (w 0x126c47148db8122 0x131c24f48e382e2 0xe1c20a88e9915e 0x4e409e816b0016)) (q (w 0x6041b588e511c6 0x1efc46d817d05d2 0x145408188d30f6a 0xbe2081c7c70a26) (w 0xb22472c35f1042 0x8ea475c23b0fc2 0x7c447547e18fc2 0x832475c5e7052a))) (q (q (w 0xc2c18788ed8442 0x24404b887311df 0xc3c02988ec91e3 0x14643dc48ed8616) (w 0x1c442fb48f38f5e 0x69c001863511eb 0x23e60f681f311ef 0x23ee0d385650a89)) (q (w 0x16e42d784730201 0x6940e985430ade 0xecc1b784a311f6 0x3a40f985510aaa) (w 0x1b942fd861b0006 0x180c31a867f0da6 0x1a3434785f90bfa 0xe4400b837f0d16))))))) (q (q (q (q (q (q (w 0x1b2c16685390a7a 0x187436d86fd0cb6 0x193430a860b0c1a 0x14542f386490c96) (w 0x1cca074c5310a2e 0x4063c8876f0116 0x4fc43980830e71 0x504043800a8107)) (q (w 0x20c40b87730e5e 0x144c080830f00a2 0x23e2041c5170a2a 0x5b4116809d001a) (w 0x7a4144830f00a2 0x1dbc46d878e834b 0x145428987910f26 0x9540d281d38a2e))) (q (q (w 0x7a404180a51096 0xa34074823b0472 0x1842f388eb052e 0x1e5a041c7c70512) (w 0xa543d8877911e2 0x20c3e185150a2e 0x1f52041c289045a 0x17e431a81a70b76)) (q (w 0x11c40e7845f0d4a 0x14c42da85b10a72 0xc34157829f0162 0x1ed404b8873061e) (w 0x1b3432c860b0dfa 0x8440f4865d0c1e 0x1f1c28a85130472 0x196c306864d0476)))) (q (q (q (w 0x1842f380830592 0x1cf442587a4814b 0x1ec43dd808b11b6 0x3a628a851300c2) (w 0x294080884b03a5 0x193411d80e903e2 0x20c164865b0c1a 0x145c28a80610bce)) (q (w 0x1f1c28b877d0f8e 0x29638c86fc8107 0x4e4074c46711a9 0x23c04a87b90016) (w 0x21443c483f50a32 0x4e423388d88203 0x12c43c280950016 0x26c3c641a590e2))) (q (q (w 0x144c28a81a503a7 0x20c1d9c8d30202 0x20c0dd83b28107 0xece0f8823a8107) (w 0x1ed20d2c1a50ee5 0x144c3df877d11b6 0x11ce3e385170a2a 0x2440058139020d)) (q (w 0x1df43da8755012e 0x11cc3d482d90f7e 0x145c28a85130106 0xeb42a740838f8e) (w 0x17e42fb800288e7 0x17e641d86c88bef 0x83a2fec7170de1 0x1c643254603843e))))) (q (q (q (q (w 0x92c30182488c1b 0x186e16c87548c2b 0xc6417e882106bd 0x178c3ea879b052a) (w 0x208417d42fd8bce 0x1ea430d82fc8c3b 0x180c110836d05fb 0x192608181e9041e)) (q (w 0x2b40d18277115d 0x131c24f8649048e 0x2c1c384150826 0x4f409f8139025a) (w 0x20c471816b0216 0x23841d280388c93 0xd041b641c38386 0xd060d481ab04fe))) (q (q (w 0xd0407a84450385 0x4e400583870826 0x1924081813d027e 0x238a081c08302ee) (w 0x60447443a58106 0x2c07a8387082a 0xe9409e81390206 0x7c43c641038106)) (q (w 0xbf41d2c7cd0f36 0x40c324810b027e 0x412081c08311c6 0xe1c20a83c1098e) (w 0x5c409e81390016 0x20e041810301de 0x1f22081c34f0f8d 0x1332082c7b70a2a)))) (q (q (q (w 0x16c26942fd827e 0x20e0418102869f 0x23cc28985150f59 0x193628987be8c93) (w 0x20e041865b8f8e 0x234a345c3c10829 0x10f41bb40838106 0xfc420685870d1f)) (q (w 0x134c267849908c2 0x179c14a82fe8d4b 0x1b360dd823a8d93 0x40a309c6130cd9) (w 0x233c09c800b1066 0x40a336c5130f7e 0x19b432686d3878e 0x1ed2336c08300ae))) (q (q (w 0x1efc467851511c6 0x12c2336c5130cda 0x12c603085e70d9a 0x2102378c3c70f69) (w 0x1ed43c4c3c7012e 0x12c40298083102f 0x1994305864b0cda 0x233c289851503d2)) (q (w 0x25404b87849043 0x14c41081390016 0x182c325866d0962 0x144c28a81e90cca) (w 0x7a42f386cd119e 0x184332860b0c96 0x5dc3cf44b18cda 0x41418d83190ebe)))))) (q (q (q (q (q (w 0x145404180530f12 0xd3c0054105919e 0x3cc336c49b069f 0x233c082817101ea) (w 0x1d840bb87a0820b 0x41442c831b0632 0xbdc08588cf0a26 0x179c14a84b10d92)) (q (w 0x205c0b8410583d2 0x1454041800901e6 0x14c40b44b1919e 0x233c28a808302e2) (w 0x1e1407a866c8f0b 0x20ca258c8cf0962 0x1e4400583c7012e 0x12c409f80570272))) (q (q (w 0x41446785150106 0x12c606c8170820b 0x41628981050f7d 0x157a336c1bb0a79) (w 0x41428a80830de2 0x157a041c5130f7e 0x156a082c05700b2 0x1f1a378c1e90ac2)) (q (w 0xf1c20a40838106 0x156411186a48f0b 0x1142352c3c70abe 0x205e2d185a50746) (w 0x208602980550abd 0x134a420c49b02e1 0x15c42ad484b8936 0x1a66403869890a3)))) (q (q (q (w 0x2392369c6d30cb5 0x201e2f385e3062e 0xe242cc205048d 0x124c01583a903be) (w 0xea643e82c883bf 0x201a438c5710bb1 0x2443c44807852a 0x5b4427478991c6)) (q (w 0x1ed43c481050272 0x234c36987c70a2a 0x1e261c3800a8da7 0x1152369c6d30cb5) (w 0x21f620a84110702 0x1324432c4f910c9 0x10441cc8499119f 0x134a46dc41511b3))) (q (q (w 0x215e24c838510ae 0x134a420c4c31081 0x23960a088e188ce 0x207a366c5e70d99) (w 0x170a474c1ad0b86 0x216c16548eb890e 0x3b424f485b86be 0x183437e48f18956)) (q (w 0xc34199829e8dfb 0x50426648f391da 0x23f6078800a91f7 0x12641c088651131) (w 0x1b7a47fc3c9082a 0x155433486f58dea 0x1762480c1f10d92 0x91a481c5df0576))))) (q (q (q (q (w 0x91a482c223044e 0x91a483c221044a 0x940e2490983aa 0x756123824b03aa) (w 0x196a485c2b30b85 0xdda46cc08311b2 0x132427c84fd10ae 0x234c04188d90c92)) (q (w 0xaec2e144f98932 0xfa442bc5df0bb2 0xf44262837511b3 0x16436980830c92) (w 0xdd41f388d8921b 0x243e369808307a6 0x243c09c87891219 0x12740b884f900b2))) (q (q (w 0xa5417c44f991a6 0x183c3c086691223 0x83c2cf86df048e 0x158411485830a9e) (w 0x121c2ee85d90622 0x179c07a849f100a 0x234c09f810b0da6 0x243420983c10106)) (q (w 0x16448784c5098e 0x4e400584f9075a 0x183e4698059121e 0x42c30789010f35) (w 0x16448788d3027e 0x14c436987cd075a 0x40a307c6d30f9a 0x234c307864d11c6)))) (q (q (q (w 0x1c6436d460f8f8e 0x5c236fc6590c9b 0x105408147819096 0x104a27cc4f90c1e) (w 0x167c2c1460f887a 0x1bfc38786dc900b 0x212e2d7854f0dff 0x1b6a471c61305ed)) (q (w 0x14543ca460d8c1a 0x14404888f30f22 0x234c36980830016 0x144c423490189f2) (w 0x19241fa8097109a 0x145404b87908c93 0x13e446987951202 0x211c09f88f2908f))) (q (q (w 0x234c36980830c92 0x41c0d1464989f2 0x13341f383d10116 0x2427c86d309a6) (w 0xcbc19b865b11a6 0x20c476830d0192 0x8b432484f90da6 0x144c3ca48478f36)) (q (w 0x211c09c81370f26 0x234c0f88649108f 0x1b4c3e681e9045a 0x213636987cc8c93) (w 0x1b6c476c5310aa9 0x184366864b0c16 0x134c27c83ad0c92 0x196e32d884d08ce)))))))) (q (q (q (q (q (q (q (w 0x192c30586650d91 0x18432d810b0d9a 0x234c423864909f2 0x192624485de8c17) (w 0x88440f822311d2 0x20c004860b041a 0x40a041c22d0da6 0x234c27c800b012e)) (q (w 0x234c04881028c17 0x20e041860b09f2 0x144c28a81d30349 0x56c36980830202) (w 0x1a4a041c4f911a6 0x13c441f41018e22 0x696220852e8207 0x13e62f385e30fd5))) (q (q (w 0x1662305c32f0bb9 0x95c39f465b849a 0x8b412c86658f16 0x19963c186648d27) (w 0xc3a366c5630ba5 0x940b846d383d2 0x158c2cc46db812e 0x1b2e38786ca8fd7)) (q (w 0xdda41fc0510821 0xc6c3ae484789e6 0x234e014849e909b 0x1322474c09b0821) (w 0xe0420648f389e6 0x243609c81709203 0x1522487c1ad050d 0x244e2d085a503c2)))) (q (q (q (w 0x245625484ad06ed 0x169248bc225067d 0x245429749198882 0x247623f83769237) (w 0x1e3a48fc4f1108d 0x2486188831b0616 0x1e92491c40902e1 0xf3426949258a62)) (q (w 0x178c3c385d2924f 0x24a637a85528f0f 0x105242ac43b10a9 0x1bbc2cc492b8136) (w 0xc47a867e925b 0xc4016867f86de 0x3f407f80d1019a 0xa2c14988f6805b))) (q (q (w 0x1ed428c87be8063 0xa2e2258376819b 0x1762149c3110bbd 0x1b0c37b4487890e) (w 0x23d61e3840c8def 0x1332497c4f50bb9 0x18aa498c4d307ce 0x1fcc29149338e32)) (q (w 0x24d644387208fe7 0x19fa49bc5e90972 0xf421d7c3af076e 0x24e626684c900b2) (w 0x2186165886102cd 0x24ee2f7832106bd 0x16d249ec3f10b09 0x168a49fc55505e6))))) (q (q (q (q (w 0x158c2a7494184fe 0x4941a881629287 0x1abe49986ae928b 0x24ce09284bd128a) (w 0x12f2145c4470515 0x24f24a3c3b50226 0x25262d385a1044e 0x252e15982bb0611)) (q (w 0x25361a8811102c5 0x92a4a7c4db0979 0x16441f49099212 0x16bc3618702907f) (w 0x15dc2ac49518d6a 0x2556045841292a7 0x164a360c6f70d81 0x164a37bc541085a))) (q (q (w 0x1c842f449578842 0x1a26344836e8e43 0x5c22e7c7150b9d 0x184c39449598122) (w 0x25762f482ff12b7 0x1ca4330c67d0cc1 0x10324afc5e90596 0xbe24b0c4110046)) (q (w 0x11044b049638636 0x259e41b852492cb 0x25a61f883ef0a5d 0xdba404c8090bd1) (w 0xf1447946838d06 0x25ae09284bc91e7 0x1492343c68706dd 0x1b44b6c3ff110a)))) (q (q (q (w 0x1ad636186b492df 0xf3a4adc95b0bd1 0x25c62ad855900b6 0x1db24adc95b05f1) (w 0xc441b6476d86aa 0x17a449a84ba92e7 0x25d62788802926b 0x5924bbc32d0615)) (q (w 0xd64332497980da 0x251628d89448ccb 0x206a4a7c513129d 0xc84490481b868a) (w 0x21fe1a6887e9243 0x21820efc49703bd 0x17bc3f1449786aa 0x181630280028fc7))) (q (q (w 0xa303c6070005 0x17fc00145fb8bf6 0xe30080028bff 0x69a300c635034d) (w 0x18e40d346358c6e 0x18e631d81a68c6f 0xdba0d3c63d034d 0x1a141b7463b8d02)) (q (w 0x18f639485e886df 0x18922f4c7250bd1 0x1c3c30f46258e32 0x189e36186268c3f) (w 0x185a310c67d0c41 0x1c4432046178e22 0x17ee38985fa8c83 0x18ea31ac7130c69)))))) (q (q (q (q (q (w 0x1c342ff463b8e26 0x18de38686368bff 0xa33ec70d0d05 0x1bb431c40038dda) (w 0xdbe376836e8c73 0x1a1a302c6b90c09 0x19c432346818d72 0x181e33886068c8f)) (q (w 0x242a338c1db1031 0xfbc40246838902 0x1a1e2f7881a8d0b 0x232a35cc51b1265) (w 0x1b0e2c282270352 0x46c4b146ed9226 0x1c3e18b835e8e1b 0x832388c3f10b49))) (q (q (w 0x15c0a3471380ae 0x31c47747198616 0x1fc433947258012 0x201640485988e53) (w 0xf4a40cc57b1225 0x206e209840d00aa 0x16842d382270b09 0x1774114858290c3)) (q (w 0x242e18f86089197 0x522499c0530419 0x7bc3fd4963800e 0x25f6326854e92f7) (w 0x25ca4bfc32f0bbd 0x158c402497385a2 0x42c22b84cc900b 0x260e1f284c89303)))) (q (q (q (w 0x2616393886702c5 0x261e034837d0801 0xd7a1d7c45d075d 0x25f434d49898cf6) (w 0x25f6394835e8d37 0xd924c5c5610b49 0xfea1b2c71b0cf6 0x174238dc5930d32)) (q (w 0x158432d498d8b5a 0x263e11185868cb7 0xdb24c8c5590abe 0x84005499385a2) (w 0x1b5634086d4932b 0x8742b586810dd1 0x20fc4b0800a843b 0x15a43fd456b898e))) (q (q (w 0x20242c945678ace 0x1fee46585d88dd3 0x20261d6810b099d 0x177a41fc3c71321) (w 0x254425c48cb8576 0x26461f3855892a3 0x153a49bc3b5126d 0x142c1bb49978a62)) (q (w 0x182437545098a12 0x121e24284868a17 0xe642d0499990ae 0xe8c2d1499b873a) (w 0xa042d3499d8b4a 0x26861f483d0933f 0x268e2b983c50ab1 0x10041fd8045077d))))) (q (q (q (q (w 0xf8c1ec854e877f 0x269630486d687b3 0x133a434c8690e4d 0xcbc18649a7879a) (w 0x26ae157829e9353 0x26be18789ad861a 0xe861d083a71045 0x1aaa1d3c67306c5)) (q (w 0x1c924d8c3190e52 0x8042c347258192 0x215a4d9c55f0ab2 0x15c44b849b58af6) (w 0x26e644783fe936f 0x13ee27f84fb06ed 0x15642af83f1131d 0x18dc32181f889ff))) (q (q (w 0xefc0808630931f 0xefe41685d28203 0x20b6275831b0a4a 0x1f6a4ddc5730ab1) (w 0x177a3edc48507da 0xd7a459c5791166 0xc6435549bd8632 0x26fe19e85de8d57)) (q (w 0x177a1e2c3c512a5 0x7da4a9c579066a 0x16ba4e0c6010c82 0x14ea4e1c7231182) (w 0x87c14149c58a7e 0x27261458822938f 0x58a1d7c459075d 0xfa426449cb81c2)))) (q (q (q (w 0x15f42ed49cd87e2 0x2746195836c939f 0x19524e9c2230415 0x200a134c2690c6a) (w 0x133a31ac4890902 0xa342d8465589f6 0x14c20849d58b76 0x26ee1e189ba93af)) (q (w 0x200c26780c70ad5 0x18ec346456b878e 0x200e1b9850c8c77 0x276612f82650c11) (w 0x10424edc32f0611 0xde429b49dd875a 0x27861e5841093bf 0x1a3a4f1c3e90b41))) (q (q (w 0x10f4480468f886e 0xe84243837693cb 0xe0440d44878ae2 0x1b0e1f486c293cf) (w 0x244a4f1c9e310c1 0xf9c48e46c38d86 0x27a623284cc923b 0x26d24f5c1f50aa9)) (q (w 0xdd42c149b586ea 0x20e641c82fa93db 0x1b8224bc0e1092d 0x184c17d49ef8d3e) (w 0x27ce11385da93e3 0x148a4fac24d06d9 0x12ea1dfc4eb077e 0x5f43b649f78236))))))) (q (q (q (q (q (q (w 0xf8423b82a68edb 0x5440a781cd0432 0xa9e102830e8433 0xc3a23bc31b0ba5) (w 0x3cc0b849f98412 0x474090860693f7 0xd7c15485d093fb 0x94c30049ff863a)) (q (w 0x18743554a01849e 0xb741af461d8632 0x94c0d346ab8626 0xabc1874a03849e) (w 0x140c2ef4a05861a 0x282609a830c940f 0xc32505c0850491 0x8142af4a0d840a))) (q (q (w 0x24240e2824a941f 0x284e15785dc9423 0x1322423c485108d 0x133250ac4cf018e) (w 0x104a50bc48508fa 0xf941e94a198136 0x287650c84151437 0x157c2ad83e9079d)) (q (w 0xd2c2fa8726943f 0x89411385de9443 0x28960ed81c49447 0x289e18680c50611) (w 0x592514c2250b49 0x170a515c1130a36 0x21942664a2d8902 0x28c62b08550945f)))) (q (q (q (w 0x22aa519c2b3053d 0x200251ac1a904da 0x1f22400c40d13ca 0x3cc4864a379286) (w 0x178c16c885a921b 0xabc1a1485b8bce 0x216e18b885a9473 0x2a42ec85d06c5)) (q (w 0x6a41074a3b8186 0x15c30a8a11038a 0x286c2094a3d9422 0x28fe10988f69437) (w 0x68a520c203135d 0x16c50841a384ee 0xb6442e4a438822 0xea61d482f8948b))) (q (q (w 0xc341878329053d 0x29261f88586948f 0x1562525c1bb0471 0x14f24e9c55f13a6) (w 0x6d447b4a4d86f2 0xfc428641b5837a 0x16ba0dec5dd0bb6 0x19043004a4f8a62)) (q (w 0x18ee31d837e94a3 0x10441c083ed08a9 0x2942d94a53882a 0x295e329823494ab) (w 0x274252cc2950591 0x8a42c34a5b84f6 0x277620b89dc94bb 0x104a1c1c3830c1d))))) (q (q (q (q (w 0x183e21e8861073a 0x16c242dc29510b5 0xfa42af48618a62 0x1e43974a5f8ab6) (w 0x1ac39b4a6180de 0x18ca530ca610ee6 0xc843b14a6380f2 0x1dcc088875e94cb)) (q (w 0x4443b34a678f22 0x156a534c7990ef6 0x17ac2c94a6b8aea 0x29be21083fe94db) (w 0xc324abc5f112ad 0x297652f855b14ba 0xc64471c8e30c79 0x1e7c03c877094e3))) (q (q (w 0x13744b384bc94e7 0x19124b3c5e70bca 0x7de0fb8a758c0a 0x29de2b084d512fd) (w 0x29e6137826b035d 0x91c12280210389 0x265253ec1fd14f7 0x2656123824500a2)) (q (w 0xb8416f8a7d035d 0x29fc1a9876c94ff 0xd540be88348edb 0x26523b6c36b0eda) (w 0x204a41ac30d144e 0x11fc2344813868e 0x1a641ff447f8986 0x130e21283b50fd6)))) (q (q (q (w 0xc8427083650d99 0x1a660fe81ae86cb 0x130e2f385e50985 0x2a53fc0950015) (w 0x4dc0b84a81944e 0x23c53f40eb81d6 0x2a0e09d800a94ff 0x25b2542c0c909a5)) (q (w 0x179c2f28423076a 0x1db63b687a892db 0x912543c2b50611 0x1a62544c1dd03ae) (w 0x1a66125824903ba 0x170a545c335117d 0x207c11186498c92 0x25b626e896c951b))) (q (q (w 0x156a51ac57d1469 0x2a460ff8a8f8af2 0x2a4e0fe89070619 0x238254ac205143d) (w 0xd1c3b648e1875a 0x2a1e1568a868edb 0x1eca324c6490b81 0x1daa54bc4230862)) (q (w 0x22aa54cc4db09ba 0xa2c2d34a9b8aea 0x2a7e2b885a2953b 0x1e6a016c0e30059) (w 0xed41fd4aa1869a 0x2a963b682e49547 0x2a94553c1810e81 0x3d404a81709553)))))) (q (q (q (q (q (w 0x119c46b890c9557 0x80c09f8aab0016 0x27bc1ff48d7840a 0x108c3df83b50aaa) (w 0x27be03087b50bce 0x105c21285a70f89 0x1554370869f07fe 0x27bc3d787b9076a)) (q (w 0x1f3403085e70a62 0xb94173818503ca 0x8140f48aa90eda 0x8fc04d8aa111ae) (w 0x2c079817111ce 0x27be55082031556 0x22c425084230a4d 0x135422b85dd093e))) (q (q (w 0x1ad441784bd097e 0x23b2556c5e70bca 0x1efc1da8aad0dc2 0x287415b87cd0f6a) (w 0x9240eb802905ce 0x80c0f48aa90eda 0x2c55088d7040a 0xc0c552836b030a)) (q (w 0x42c0b6816b026e 0x27be550820313de 0x1db44f7817705c9 0x91c0b6830c8edb) (w 0x1db4552836b06ce 0x38c2fb43679542 0x4fc186476d8c02 0x8e011817093df)))) (q (q (q (w 0x8a552c29f0615 0x239c552402381ea 0x2aa61a9878c954b 0x13ac3e0436786ce) (w 0x160a54cca990ec2 0xccc1844aad87e2 0xca414d8306955f 0x8fc135826f035e)) (q (w 0xed421286d89563 0xdcc28746d98bca 0x2a64458450f86e2 0x176c55685dc9163) (w 0x231a559c2b7155b 0x282a55ac245040a 0x1fc0054a0b8382 0x214121407f810a))) (q (q (w 0x922121c2710382 0x143255bc01f004a 0x14241f6884310ca 0xdd422845098912) (w 0x2ae621085248a1b 0x2aee1248053041d 0x7740eb81a91512 0x282619b8a0883bb)) (q (w 0x21c255ec32f06d9 0x177a465c5711196 0xffa284c5db0a12 0x14641da87270d3e) (w 0x2b060308246957f 0x14ba561c3370335 0x15c42ed4ac58516 0x2b261da84bc958f))))) (q (q (q (q (w 0x1332226c44d06ed 0x158c3744acb826a 0x7c42a846e98bd6 0x2b3e1e38410959b) (w 0x17a2448c8910fa9 0x22aa3ffc5310ffe 0xdd42294ad18452 0xcec1b64ad386e6)) (q (w 0x14c1224ad584d6 0x290e0498a4295af 0x6ba56bcad70491 0x298256cc27f04f6) (w 0x92256dc441089e 0x183a56ec1e103b6 0xf4c3ee460f86e2 0x80c51d4adf86e2))) (q (q (w 0x1a5a570c30b061a 0x13c02f46478c8e 0x2b8e2df83768d2f 0x11fa342c2270d09) (w 0x146c4b5447f818e 0x1fae2f587ea92d7 0x251a366c5eb0d99 0x14744bc49478a32)) (q (w 0x146e28d881492f3 0x2882355c3450d55 0x17c455c48158a2e 0x2ae62fa835e9443) (w 0x290a30ec3450c39 0x6a454d4a43800a 0xb8e2f782e29537 0x26c24ffc5ef13fd)))) (q (q (q (w 0xd1c52249b1868a 0xd161a28a70948b 0x1bda1b2c5f306c9 0xd4428d46f78be2) (w 0x146e28a8a6e86a3 0x187228ac5151441 0x24520461d8bde 0x24de28c89369443)) (q (w 0x26da416c5ed1059 0x26c50e4a4186e2 0x26c62f789b0943b 0xd921a2c5ef0689) (w 0xc5c38e436584ce 0x29c6111858294df 0x1f62ff861900f9 0x274230cc2b706d9))) (q (q (w 0x13141e949d185d2 0x1c0a24ae580b2 0x14c429c4ae7800a 0x258e002896295d3) (w 0xdb2575c3c71189 0x17941df4aed85d2 0x108c3a143bf8bce 0x108c3af4aef8f6e)) (q (w 0x88c1074af18e5a 0x2bd62ab805b15e7 0x2bce1228ad715e5 0x2bde03081b10491) (w 0x82a57cc0571329 0x2bee2ad855900b6 0x2bf639d84250f5d 0x161e2ad8a5f0b0d))))))))) (q (q (q (q (q (q (q (q (w 0xe2257fc3b50aa9 0x124c2064b0186e6 0x32c23e81089607 0x81441a40d581aa) (w 0x5841da89b888fb 0x17e1f9805e82c3 0xfce12486710825 0x6ba4dcc3550ef9)) (q (w 0x1562582c32b0652 0xc2a583c5a5080e 0x13d44bf4b098182 0x15f432489ce9617) (w 0x1da427087be939f 0x270610989c0961b 0xafe2418481057d 0xdb2587c3c11229))) (q (q (w 0x1640a34b1184de 0x154202cca27061a 0x2a141854b138a62 0x8142ad4a858282) (w 0x2a58bc561162b 0x4343034b198052 0x17f43f5410d821e 0x1bcc3f545fd8d9a)) (q (w 0x2c764ec86889637 0x176a559c1ad1565 0x11fc2ee4b1f8c92 0x27b42e146838d06) (w 0x1624f6caad163e 0x89c2ad4b21898a 0xeb42694b238b0e 0x246613f8918964b)))) (q (q (q (w 0x2652593c4611589 0xa541654b298282 0x2cb6199830a9657 0x21762f385e310b9) (w 0x18ea597c52b0105 0x2cc61c883db08e2 0xd44599c1110ec1 0x1bfc2d84b3582ca)) (q (w 0x1bfe14a8531159a 0x1bf62d886fd0469 0x2cde3d783b50f71 0xb22599c1251665) (w 0x14c40dd8acd0dbe 0x1b5236fc29506a6 0x73c2a283db08e2 0x15542da85b10722))) (q (q (w 0x1b7c11a85390a7a 0x1ff4424853103e2 0x1964052865d0dea 0xd4c0dd82950592) (w 0x6c40f482448cb3 0x29661a68a588dab 0x14010820f048d 0x46c09287589673)) (q (w 0x2cf6089875a9677 0x18f259fcb390389 0x11142d34a5794ae 0xd342f585e89683) (w 0x8d40218a3e9687 0x4444e54b458472 0x256e1a6895a968f 0xd82547c201151d))))) (q (q (q (q (w 0xaa40d34b4984b2 0x3b447e4b4b8396 0x2d3e03c87ae969b 0x1e0e34987830f4d) (w 0x12f25a8c5f30fa1 0x70412448399072 0xc7618e890a96a7 0x7ea485c2291069)) (q (w 0x138c3444b558086 0xf342af44e389ce 0x8d45aa823889cf 0x15b61f1856c96ab) (w 0x28525abc093048d 0xf1c4b04b59878e 0x2041e4841096b7 0x2d7e09085f696bb))) (q (q (w 0x10424b2c3c712c9 0x113c2d24b618aae 0x27c64f8863c96c7 0x230a4bec51712f9) (w 0x117c2da48c38a7e 0x174c2a684bc96cb 0xbec41e81688a9b 0x39c2fb4169869a)) (q (w 0x3c1c9867e96cf 0xf8401e847b0166 0x58c29185250ba2 0x1c540a8814f02ca) (w 0x198c3138867105e 0x44427582f90cd6 0x17b428b834d0636 0xabc156887a807b)))) (q (q (q (w 0x53e35789468167 0x28921f0c99d10c9 0xd343f8447b8042 0x289642a852e8a2f) (w 0x16f25b4c4dd13ed 0xd344884b6b88e2 0x2db6110833e9223 0x2dbe0f28a9f03b9)) (q (w 0x2dc61a684dd10d1 0x15125b9c3791389 0x2dd629c853d0722 0x169445683f106ed) (w 0x2dde1408b4087e3 0x2de611d815d059d 0x18045afc11d16bd 0x2d9e0728b6696f7))) (q (q (w 0x238e1a681f111c5 0x16d21d4c34d0751 0x18125b5c5b116d6 0x8d25bec07500e2) (w 0x15c42d24b7f83d6 0xfc624283f09703 0x8da5c1c4410b4d 0x15c4624b859022)) (q (w 0x1132410c55f1042 0x9cc5b7444d8892 0x142e285856e96df 0x2dd25c3c3db0add) (w 0x9644d84b898dae 0x2e365be8a029717 0x19e25c7c54706ed 0x136c3df4b1b9636)))))) (q (q (q (q (q (w 0x7f44634b918faa 0xc3c11083429727 0x262c3e84b958616 0x17fc3118128972f) (w 0x59c408823a8253 0x2e6620b80ae9023 0x1e325cdc0990491 0x6c41188b9d8492)) (q (w 0xd8a118c24d00c2 0x2422131c2d704c6 0x136c2e84b9f8126 0x2e8e16986009743) (w 0x1cb25d2c0990495 0x108439f4ba780d6 0x18ca54bca970e6e 0x108c3d64ba980da))) (q (q (w 0x2eb630d87a89757 0x1c725d7c07902cd 0x6ec4314bb184b2 0x241068a2690c7) (w 0x2ed612b87409767 0x155c4d04bb786c2 0xf342ae49a180b6 0x1e7c0378734879b)) (q (w 0x145436089569773 0x2eee12c8a728d83 0x2ef63a184db0e71 0x26125dfc5f70dc9) (w 0x219c5154bc1824a 0x17441ef821c9787 0xf5c25e421d8b9a 0x13643908869110e)))) (q (q (q (w 0x1400381468b9b 0x2f1615981ae8ba3 0x1cb25e3c4d51195 0x1f841674bc9862e) (w 0x2ec62f98bb08fc3 0x49a5e5c29512b5 0x2ec093c5ff0c46 0x12f41d784ba8c47)) (q (w 0x1ec42b187b2875f 0x22061a48880979b 0x231a537c5f514dd 0xc9a5e7c5a30452) (w 0x20a43ae4327929e 0x2f46063830a9053 0x2f4e1848289059d 0x251a5eac4dd0eb9))) (q (q (w 0x87c0d74bd789ba 0x6ec5744bd983c2 0x2f7619d89ce97b7 0x2f7e19d8339035d) (w 0x2f860d683391559 0x2f8e3cc81f10f95 0xa160d581ad0509 0x2f9639981110e59)) (q (w 0x14943da84230e81 0x2fa6035873297cf 0x1eda5f5c4eb0ed1 0x1d9a5f6c75f09d6) (w 0x1f525f7c7d309d6 0x1f525f8cbe709b6 0x10843e84beb97d6 0x1ce25f9c5250f6a))))) (q (q (q (q (w 0x1eda5fac7ad00de 0x299c4c24bcd979a 0x2f725fbc35314c6 0x15c457d4bdd835a) (w 0x2fee21087f497f3 0x2fba5f8cbf10f7d 0x27cc5564bfd8842 0x15fc240893893e7)) (q (w 0x15fe2ee85df0b86 0x1d825ffc4310fd5 0x1ed23b0c94d128a 0x2b92600c74100de) (w 0x8ac02f4ae587ce 0x8ae116878280bf 0xbea17cc34d05f1 0xd3417f42fb869a))) (q (q (w 0xbd61a682f485ff 0x1c3217bc34d05ed 0xad4559470d869a 0x2a8e28c8aa28f07) (w 0x2c22289c51316d1 0xd544e540c38186 0x2ace1aa8b469397 0x22ea407c5f3101d)) (q (w 0xd1c13148bb8692 0x273e0d689ce84c7 0x20e2584c34d1669 0xd4c4314839869a) (w 0x25761a6895c90c7 0x298a4bec5f512f9 0xd344f8451d8a3a 0x1f861a987e093e3)))) (q (q (q (w 0x2de2531cb210619 0xd345954b2186ae 0x203e1a4880e9657 0x2b2259ac5ed1741) (w 0x17ac4024ac98a32 0x25f61a5897c900b 0xeba28ec3570a39 0x108c1ff43af8a32)) (q (w 0x14361b9850c8a33 0x2b8a5a3c223035d 0x2b8e43285dd136a 0x14ba5b4c5630f85) (w 0x15845854b7989ea 0x1dac0358a2a9617 0xd4c3bf87430f82 0x2e8611485868ed7))) (q (q (w 0x2332217c42f0d01 0x9dc43d834115a2 0x1f5e3eb87c495a3 0x6629c80190c75) (w 0xdfa0b0c11302c1 0x10ac217463b8d22 0x10be08882f88857 0x2aec12246918636)) (q (w 0x300e26e87be9577 0x137428a88371591 0x6c430a48378236 0x8d45dd823a980b) (w 0x104411388b49777 0xf2c04982470aba 0x13fc50a4c07840e 0x21141bb4c09878e))))))) (q (q (q (q (q (q (w 0x2f043d64c0b8702 0xf1c4e94c0d8f22 0x139e10384e693a7 0x13325eacbd50f41) (w 0xa8c58e4c0f8a02 0x17344ad842d08da 0x2dc4289835f0fe6 0xc5c26e8a6f0236)) (q (w 0x1c9c35a87f10ce6 0x14043b44513869a 0xd2439488ba94df 0x275e02d89d68e53) (w 0x273a40cc81906ed 0x2c765fc88510442 0x10341b883e91225 0x175c1f04bf99036))) (q (q (w 0x30462b088aa87c3 0x422509c2b31425 0x1d721cdc39b073e 0x29321cfc7ab09d6) (w 0x2eac39c4a4d8d8e 0x304e20383ce9757 0x1e7c60ac53115fd 0x30663d087a5182f)) (q (w 0x274a5aec44516b9 0x54c4974c1b800a 0x20c421852e983b 0x13e45e48732983f) (w 0x8a42bf4bc986be 0x118442b8583035a 0x15fe04184f51272 0x27a2610c1b115ad)))) (q (q (q (w 0x4f431f49e98272 0x179c2f18bc89847 0x12a425688189793 0x81414144a98882) (w 0x11042548c1e8507 0xe741c448198106 0x278604889e0984b 0x2662613c46711f5)) (q (w 0x24e2614c91507de 0x25a42bf49839306 0x15fe145808310ae 0x23ce48a849111e5) (w 0x30ae2ad83030bbd 0x1032616cb0f0105 0x228461684c9091e 0x20a616c0830a5e))) (q (q (w 0x9345ce4c2f922a 0x57c3f5806b1863 0x1b8c45c843f0dde 0x1f3429887411286) (w 0x943e8877d0faa 0x36406088fd01ee 0xeb42038405093e 0x226426684c90216)) (q (w 0x10d461784430bce 0x20c6168441082e 0x118442a40f79142 0x22840418c2d01ee) (w 0x10d4220883e81ef 0x20c4508c2d01ee 0x1a14576858281ef 0x57e0cd832f12fe))))) (q (q (q (q (w 0x6ec12d806b0c21 0x2b2c0af46118bce 0x94308878d0c2a 0x1df43a0800b01e2) (w 0x127c06c80c10fa2 0x13240858407080a 0x11844ba8899099a 0x110407b8c2910aa)) (q (w 0x228461684350886 0x2452060c89f0106 0x3de58180f18786 0x2b420afc5290105) (w 0x66404e887b160a 0xc840dd88808787 0x178c3ea87690f1a 0x25242a383c28c23))) (q (q (w 0x3021e1c4f709ea 0xdac466415f82be 0x20c27a83c305d2 0x262c3c343c38182) (w 0xf0c0cd89210152 0x1f34005853101da 0x7c51d87d50ed2 0xf244f1849f0a8e)) (q (w 0x104c1d684c1098a 0xddc1c089e511ea 0x13c427984f509aa 0x20c060815f09ee) (w 0xc2c3cd43c39142 0x158c3c383110636 0x1da43e887cd0a62 0x127c00f8a3b0faa)))) (q (q (q (w 0xeb426084c50792 0xddc1c0840d0826 0x22840af83c3107e 0x13c427984f509aa) (w 0x14ac060808309ee 0x7e44f80c10106 0x2eb43b488070f35 0x1ea40bc810b027e)) (q (w 0x306041801f030a 0x5e43b388070f31 0x20c00f81850f52 0x6000802c82bf) (w 0x133404184af0181 0x20c29480cd0922 0x7c0c28082805b 0xf0e46b830e8183))) (q (q (w 0x247c016852f0105 0x2de4041402d8106 0xb601680cc89e7 0x179c0bf861b1275) (w 0x2fe227bc01f0106 0x158448947878926 0x19d43e887170ba6 0x2eb419084f706ca)) (q (w 0x1da458687410f52 0x5e40bf8183030a 0x1efc00f80830bc6 0x103a440c7cd0faa) (w 0x22ec0308673149a 0x23a43c581bb0e3e 0x266244cc01f0bc6 0x1cfc298889907d2)))))) (q (q (q (q (q (w 0x6143d481830f96 0x28f244cc083003e 0x12540058879026e 0x26c50c8a43070e) (w 0x150c47c4495803e 0xb2429c80dd051a 0x42988a45046a 0x1d543b487410376)) (q (w 0x195c363861f0f9a 0x19cc33b878d0fde 0x226424a866506c6 0xf543d488190c36) (w 0x24540bc8183030a 0x210c60f84a1095e 0x7c04185e70bc6 0x127a000c881005a))) (q (q (w 0xf5600f838701ea 0x42c09b861d0f35 0x3cc24f840b02e2 0x24740f483d50016) (w 0x1f4413384ff0ab6 0x1c5c2e985611226 0x1da427b83210cea 0x178c60f87d50e82)) (q (w 0x135406087a913c2 0x7c0c181790a5e 0x1256000802d0106 0x3de04180f70059) (w 0x125230ec1850f51 0x14ba000c00101ee 0x3de0008083123e 0x133c247816d081d)))) (q (q (q (w 0x2c3c423801f0992 0x3dc000802d0106 0x2cb419a81ae8003 0x208c58e85470616) (w 0x3de38f878a805b 0x123e2f38a4b0e61 0x1fbc247871f0f19 0xb433283630ce6)) (q (w 0x143c24f84690192 0x1840b7816d0c36 0x104c3d481790306 0x3042978a191036) (w 0x179c2f184ad0702 0x5fc066837306e2 0x123e0008083003e 0x12563c681bb10b9))) (q (q (w 0x159a287ca7f003d 0x1c5c29c85d3036e 0x19d42dc85bb0d8e 0xc8427b82e30ce6) (w 0x1f543e687690a62 0xe2c2f385e30a7e 0x7c0bf861b02f2 0x752171c4d50106)) (q (w 0x126c0b5816f069e 0x75600f80f301ea 0x127c09e83850015 0x7c486884102e2) (w 0x143a1a7c083095a 0xd3c0b6808f01d2 0x18420eac01f03aa 0x754332878d1802))))) (q (q (q (q (w 0x5e427982e31292 0x3043d4801f0306 0x123c04184ad0a5e 0x249c00541d58002) (w 0x3cc07a849b02d6 0x10943e842e3803e 0xde44cd806107fa 0x1304262849f02e2)) (q (w 0x174c2b08559075a 0x19cc33a88830e2e 0x1d043b4832109ee 0x75417187b50faa) (w 0x13cc2f1852f09aa 0x12b406087a9091e 0x7c0c181790002 0x4f44d341d58106))) (q (q (w 0x127c260852e85c7 0x7c206841302de 0xe0404184ad091e 0x3f2000c00103aa) (w 0x87c14140cf819e 0x16942ad85a103c2 0x756597800081fb 0x105c1338b1b09f1)) (q (w 0x5fc041421f8002 0x1bec5b24283803e 0xd7c30386730d52 0x374071811b022e) (w 0xa5442d8807062e 0x127a06ec5e70bc6 0x11043e840e388c6 0x45e0008083019a)))) (q (q (q (w 0x1d043ea821f0f99 0x334221861b022e 0x45e07c80010106 0x1cac3a98bad06c9) (w 0x1d143ab874d0ea2 0x110400f817902fe 0x404180cd0886 0x14c406e421f8f52)) (q (w 0x5e43e687690f36 0x87a06ec083003e 0x155208bc359022e 0x218425a82890da6) (w 0x14c445c86fb149e 0xc445708878843f 0x19cc45d835f0f1a 0x3741ea8873043e))) (q (q (w 0x178c42a846b0902 0x16dc30d852d0bce 0x10d429581170ff6 0x1ef4221873f0f96) (w 0x110400f817f0ea6 0xd3e0008083019a 0x21cc27c821f0ce5 0x3743e687bf0e82)) (q (w 0x7c0bf861b0886 0xf54235834f0b6e 0x45c3fd88550902 0x14b421a84410a56) (w 0x1d5406680830002 0x1874041801f02fe 0x1d1206ec083003e 0x13e41b082d90642)))))))) (q (q (q (q (q (q (q (w 0x178c3f586f90cf6 0x99c00084170bce 0x87e1018a10822f 0x260c230828b0fa1) (w 0x37400080830a56 0x1f3408b8740869f 0x7c0c1817f02f2 0x26ac18741178106)) (q (w 0x45c1a7436593de 0x1f5400f80830c3a 0x1184614857e822f 0x20c08b84f51306) (w 0x20a08bc0dd0002 0x2a1a7c0010206 0x11841ea8c2313d2 0x10d400f8377122a))) (q (q (w 0xd3c00080830876 0xbda06ec0dd022e 0x99c14a85990de2 0x420b87410fa2) (w 0x20c00f818301ba 0x19e437986730cc6 0x179c2f1831906be 0x42c48841178c36)) (q (w 0x45c1458461099a 0xc641af86730cc6 0x75406685e70bc6 0x1e6c04180010c36) (w 0x7c041861d0faa 0xc3c104800a822f 0x18421a7c0dd1356 0x21b410280610cca)))) (q (q (q (w 0x4145849b14ba 0x374041801f027e 0x60c0c287a908c2 0x1334041801f02f2) (w 0x3340ea801f027e 0x16640af4117822e 0x15841b186790de6 0xf2c508855d0cca)) (q (w 0x42c0a4816d00ae 0x37420b85e70bc6 0x5e400084430882 0x20c00f81850f52) (w 0x199406c849487ab 0x3740488c0702e2 0x408b84430882 0x7c0c287a90c36))) (q (q (w 0x45c1ea800b0106 0x7c0c287a90c36 0x6b445a43d58106 0x123420285c10ab2) (w 0x5ac05e80c7093e 0x14ac22080dd0292 0x4296801f02f2 0x25c0b840bd8106)) (q (w 0x248c24f43fd81ea 0xff41ea80f308c6 0x42968117003e 0x41405e43d58106) (w 0xddc06e811707aa 0x20c08b843b086a 0x10d406e883f0002 0x404181170882))))) (q (q (q (q (w 0x7c07980e2817b 0x814591885881c7 0xf540dd878c87ab 0x2f421a89b3080e) (w 0x408b844101ba 0x70c005443b8106 0x161c09b816b0352 0x10ec11a81e914ba)) (q (w 0x19941b186730fde 0x101c1e583d50f1a 0x179c2f189b30c36 0x1ea42208443086a) (w 0x45c0008083030a 0xa0c00f80bd01ba 0x45e1f78558817b 0x7c0b5849b0999))) (q (q (w 0x10d605e808309ea 0x2c743248a35067d 0x2f443888cb0ae2 0x1b24399443b81ba) (w 0x157c2cc81e904ce 0x19e426386630de6 0x42c0af8bc90ce6 0x37400084170bc6)) (q (w 0x61421d87a90306 0x20c27a801f02f2 0x3dc39f448f817a 0xd8c33c86f30b32) (w 0x5c40308a7f0cca 0x158424f848f08ce 0x2b4c22988570732 0x105c2f385e30876)))) (q (q (q (w 0x60c0bc80011852 0x6143d4861b078a 0x37427a8435003e 0x3de0668083017a) (w 0x119c42b855706c9 0x4fc26784cd08c2 0x13d406e801f01ee 0x33605e8083019a)) (q (w 0x3de0418179003d 0x1e6a066c2830199 0x2f2433986630d92 0x334221844102be) (w 0x20c00f81790002 0x38c202855f03d2 0x215408581050292 0x1ea430d801f02f2))) (q (q (w 0x3740008c290182 0x2f40ea8283019a 0x16fc5b641498106 0x2f42ec85df0ab6) (w 0x38c005415f81ba 0x33442a84050796 0x2f400080dd1852 0x214a1b2c1d50106)) (q (w 0x5be066801f02de 0x5c443c80910415 0x15e41b2855f02de 0x21540a483fd02be) (w 0x75400081790182 0x7c06680bd01ba 0x30ac05e41498106 0x16643e8415f81ba)))))) (q (q (q (q (q (w 0x1bcc0d789090cca 0xc44199835f0cf2 0x101424f84810bba 0x105c2f385e30abe) (w 0x186c42a84430882 0xa0c61480c10f52 0x40b5816d12a6 0x2f40af8561003e)) (q (w 0x5be06e8083019a 0x57c0b78557109d 0x7c082816d026e 0x38a0afc0cd01ba) (w 0xc342af834f080a 0x3341fe80dd0002 0x248c071416f803e 0x5bc104800b01e6))) (q (q (w 0x21540a4815f07fa 0x334000801f1852 0x20c05e80dd03aa 0xa1c1248c1a81c7) (w 0x1e140d5800b0052 0x304497816d067e 0x308c09f88550c6a 0x3dc50a84cf1166)) (q (w 0x110c07183c709ea 0x37405e80cd0882 0x6041801f0002 0x2b243e0401f8fe2) (w 0x1692041c7cf0f6e 0x17ac3e840bd95e6 0x18cc03687388183 0x460680011782)))) (q (q (q (w 0x409284ba819b 0x38e036874281bb 0x2b2207bc34d1379 0x193c11d41498d5e) (w 0x1c420afc0010376 0x2da43e2416f87da 0x1eb421087bc83ab 0xa0e1da89428417)) (q (w 0xd3e4468b510f4d 0x58a1b2c2790491 0x26721ccc00110be 0xdc440143ed8ae2) (w 0x17c42fa87a6886b 0x114e41e82fe8877 0x1fca247c4250e81 0x186c1b144958002))) (q (q (w 0x12d644487d4895b 0x1f5225dc3491691 0x44c4e544c18182 0x43aa87690efa) (w 0x13de211896e89e7 0x2b2402080690c45 0x220c35683ff0972 0xed421185250d76)) (q (w 0x427b44f98002 0x4c4097800a89ef 0x40a481648263 0x143e1398b528293) (w 0x2aaa2b3c1d50f91 0x80c00545798256 0x93418888348aff 0x217c5d745c186be))))) (q (q (q (q (w 0x17041b145e38002 0x2ab44f989d08b83 0x1c644ed45e7865e 0x449a4611865e) (w 0x15c428489128c3b 0x58e00081628c3f 0x149a0b3c00102cd 0x429145278002)) (q (w 0x59600081648a47 0x12e225ec0010979 0x429244b98002 0x12fe00084be8a4b) (w 0x10021ffc00107fd 0x41fd44018002 0x100e000840287f7 0x22a2311c0010c65))) (q (q (w 0x43f146338002 0x193e000894c8c93 0x1c6a32bc00112bd 0x431e46638002) (w 0x199600087228c7b 0x1c9a33ac0010e41 0x42f446778002 0x19e600089508bd3)) (q (w 0x2612357c00112b9 0x44c346c78002 0x1b4e000882c8d93 0x145a080c0010201) (w 0x44d845178002 0x1be600087f48de3 0x27da1a2c0010689 0x437446fb8002)))) (q (q (q (w 0x1c4600087fe8dd3 0x21a238cc0011385 0x44e5471b8002 0x1c860008b088e3f) (w 0x20e2391c00112b5 0x455947278002 0x1e2e0008b428e63 0x238a2a6c0010a99)) (q (w 0x440247ad8002 0x1fbe0008b8a8fc7 0x5a238ec0010e39 0x45b841698002) (w 0x1fce0008a568fe3 0x17323fac00110c5 0x44f845cd8002 0x200e0008ba88fff))) (q (q (w 0x2fca402c00117cd 0x424b48078002 0x20660008bb0892f 0x582416c0011795) (w 0x440841618002 0x146600085189023 0x2fc23b0c0010ec1 0x45fb48398002)) (q (w 0x1ca600087289083 0x2f02423c00117f5 0x4289484f8002 0x144e5e186768003) (w 0x1e3242dc6b50ced 0x2176030806f048e 0x1c9a3f0c1bb0fc1 0x27c124485f8236))))))) (q (q (q (q (q (q (w 0x91423d824690c7 0x58c4a28b3c88f7 0x21b6036816690d3 0x220625184a50d11) (w 0x1bbc29283e30b31 0x1492213c4270d76 0x1002444c41909b2 0x4440b2488d911e)) (q (w 0x227e06d86069133 0x1ac450cb8502cd 0x540e58a3e9153 0x8e411b80b5008e) (w 0x10fc329816702ca 0x15f45144015854a 0x221644285249167 0x19ec1b1801506c1))) (q (q (w 0x22d621f863c802b 0x19d245dc13b13f1 0x2457c48d78e2e 0x23f600f892c91c7) (w 0x2422183c1e9060d 0xd2440c490d840a 0x24760f886ae9033 0x304a490c389093d)) (q (w 0x286c20a492387ca 0x24b623f849e924f 0x24d62ad857514b9 0x20a24a6cb8f1391) (w 0x1772414c1250226 0x14c43e642b5856a 0x254e5df856e92a3 0xf3a4adc23f138d)))) (q (q (q (w 0x10fc0b2495d87ce 0x6d40fb46a18d42 0x1b4446886c92bf 0x13c02f488d8bca) (w 0x1e8a027c411015e 0x10ee21d87c50be6 0x25341f6895b0ab5 0xe042098bf90ae2)) (q (w 0x13d428185051086 0xd3c22084a9034a 0x1f324a6c4b5112a 0x2a1c45f495b932e) (w 0x1df40bc876892df 0xd3a4bac11b024a 0x225429784b50952 0x1114221843a8953))) (q (q (w 0x2a4209443b929a 0x279a221c5a51336 0x253442184430ae2 0x12a444a850509ea) (w 0x10ee1a784b50876 0x2b22221c39d1035 0x7bc4a944a98d6a 0xa5437e494d83ea)) (q (w 0xb2a37ec5e50376 0x254e2f287a90c36 0x26d24c1c9151129 0x12d44c189858a0a) (w 0x19fa4c1c34f112a 0x19433f498789be 0x1b241fd83ff06f6 0x135426f852f082e))))) (q (q (q (q (w 0xed434f86b51592 0xec4af82cc89bf 0x2c5d68295051a 0x3cc07a80ef12a6) (w 0xde41be849f01b2 0x1b2622b89830bca 0x112c0d788431205 0x168c2d08a3504e6)) (q (w 0x14dc0dd853f0f1a 0x158410b86c90a7a 0x197c36785550a9e 0x1da43a084df0dc2) (w 0x26dc3e683b50a62 0x22544c281790306 0xd3c4c1843b096a 0x137e22e84590966))) (q (q (w 0x15644db83e501f9 0x3f621d84b50ae2 0x1bd42aa81e9135d 0x1e340dd82cd0cba) (w 0x3cc07a800b1442 0x1a6a364c5e501b2 0x1844cd84030ac2 0x5c41bc80230712)) (q (w 0x1f3429886c9093e 0x1e6c0bf8bad01fa 0x10ec44a818312ea 0x42c259834f1306) (w 0x115c26f84b70047 0x6a451188aa81fb 0x15c44658a07067e 0x2b1429783e51272)))) (q (q (q (w 0x5e427a84c905fa 0x10ec25a88950f7e 0x115c07e82fd9306 0xed433c40fd869e) (w 0x19e614a879a89bf 0x22cc2a381af0666 0x16d42b085db0b42 0x12d41a785310a9e)) (q (w 0x1ac446086b30dea 0x1f3407e83b50972 0x1354421852b1482 0x225425a834f0876) (w 0x261c093469b8f7e 0xdf41bd804112ea 0xffc25f84b90172 0x1a7c35a85b507f6))) (q (q (w 0x153c36e86e11182 0x1f342b083b50a62 0x21c42ec841708d6 0x56c34d852f158a) (w 0x260c1a7889501fa 0x12fa020c7bf096a 0x215c35a84810046 0x16bc2b084d50e06)) (q (w 0xed4298884b09be 0x3f421d89b70f9a 0x12d41a78895130a 0x8e02085b70f7e) (w 0x12cc27a8b2705f9 0x12d44c1834f0046 0xed43df4023912a 0x1584326893912b6)))))) (q (q (q (q (q (w 0x17742ef862b0902 0x66c3a0833710da 0x17942978ac5089e 0x260c011877d0876) (w 0x12d41a78895130a 0x53c27940418f9a 0x13d428387bf0ed2 0x12d43e6804109aa)) (q (w 0x2eb444a8b2b0f36 0x8c3be875501c2 0x13d452088428083 0x177c2278ac281fb) (w 0x1042b880fd0a5e 0x225421d8b2b0f36 0x1d5407084b51306 0xd3c5d680230efa))) (q (q (w 0x13cc27a87be8083 0x1d04227818f0a5e 0x260c1a7889510da 0x1df43aa80e1096a) (w 0x197c43385e50046 0x26dc3e640418082 0x18bc34e83ff076a 0x10ec2f287bf1456)) (q (w 0x8c3be806d096a 0x260c2978447082e 0x25e20a7c895069e 0xeb408583ff111e) (w 0x53c23084c9145e 0x14bc56284170896 0x1b40c587690bca 0x260c1a781950e82)))) (q (q (q (w 0x8c3be8895096a 0x44c0a487cc829f 0x13d442187bf1482 0x1da4036814f09aa) (w 0x17940c581950e82 0x2254011877d0876 0x8e02084b5069e 0xffa020c1530bbd)) (q (w 0x105c1ff414f8d42 0x19640ee878c8337 0x1ed20eec2d105d6 0xe9a011c43b0046) (w 0x1ac0b242fd803e 0xe9e2e88aa4869f 0x12321fdc83d05f5 0x10ee15c800b08ca))) (q (q (w 0x111e3b088690f25 0x25c2225c5710a11 0x1492227c55907ca 0x8142e0446589aa) (w 0x12d61338360891b 0x27a26fc6f30bd1 0x191c0fc469b8042 0x295433a4647877a)) (q (w 0x1ac6089871e8d43 0x18f2359c4450b49 0x24a42f446c99312 0x1c0e26d85228dc3) (w 0xc3227bc3b509ed 0x9ac41a4761865a 0x17a2195c1fd0656 0x7c2e7483d8dea))))) (q (q (q (q (w 0xa7a2e7c5630bd6 0x10c429245eb8192 0x21a6546896e9097 0x12f2293c4210a4d) (w 0x29dc2cc488f89ba 0x27b244ac4311096 0x22ce0fe8aad0566 0x176a494c26717fd)) (q (w 0x21424a9c3331296 0x242c463495b840a 0xb045ba490b8b46 0x257e34f86768583) (w 0x432370c3b50dc1 0x4360b2816701ce 0x1c4e18587130611 0x242a4bac3ad07fd))) (q (q (w 0x4dc04f490b9726 0x238e12388e3132a 0xb24c1c2df10f5 0x266c0c288970ba2) (w 0x235e46b85d2805b 0x19fa221c3710885 0x25ac05b846d008a 0x3c35a85cd0df6)) (q (w 0x1b1c33b886702ca 0x1c6c24a83930222 0x3c0f788f68df7 0x1b1c0b282fb0086) (w 0x19d441d867710ce 0x23641e84987869a 0x13d446a84cf08c2 0x107c20d868891b3)))) (q (q (q (w 0x107e48a81a48837 0x21e24c4c8b502c9 0x13ac38d498b81ea 0xe1c50e49978bda) (w 0x18540d481c49333 0x3cc43c49a7841e 0x223e08d888e9363 0x235a4d9c57110ad)) (q (w 0x61401148d78632 0x344237814c937b 0xc8c192860081a3 0xc961a3870e829b) (w 0x19d2387c78313d9 0x1c9a409c0231026 0x20f42aa47278632 0x1ef40928798907b))) (q (q (w 0x22ec10489ac9387 0x8a42eb893c9177 0x27260f48344935b 0x272e0d4857d1155) (w 0x8d24e8c2950d5d 0x25d42ae49e184b2 0xc545bd816492eb 0x10fc07382d305ae)) (q (w 0x18f431182fd0e3a 0x18024f3c3590046 0x5745b382f90626 0x195c5af8ba293d3) (w 0x184c01889e90d8e 0xc61ac80230c7a 0xc5416b807300ee 0x19cc1b0836313ce)))))))))) (q (q (q (q (q (w 0x195e1ac8023003e 0x1a3c432863510e1 0xf1c4104865887a 0x279e0d68a8a9043) (w 0x240a0872511a9 0x2e040f0882293d3 0x7844e38b8083c3 0x4ac18641e190a2)) (q (w 0xfb422549c7866e 0x154491444b9702 0x248e061817080ab 0x25c2319c06b0c65) (w 0x15c45c084490d66 0xfc63ed83f08893 0x1faa3edc26d035d 0xfac34b497184b2))) (q (q (w 0x20a641487a08d2f 0x22ba4f8c3490f51 0x19da296c4130a5a 0x1c6a457c02313e2) (w 0x120423449f789ba 0x286e53287a293f3 0x287654b8afd0f89 0xd42514c3210e59)) (q (w 0xe442c94351916a 0x9c10f4593871a 0x26e404d802711ba 0x21dc09b8788916b) (w 0x24ac04d88b502e2 0x2b823c4caa11372 0x2a45ac16b01ea 0x22d2453c8a7156e)))) (q (q (q (w 0x1ea407988a706d2 0x284c59148a7868e 0x9dc102830914f2 0x9dc1b48455086a) (w 0x249c1f2820510d6 0x4dc00583871432 0x229c0b88877027e 0x1ea40c08177030a)) (q (w 0x258a21ac09b068e 0x2c36d845582ee 0x7121e5c3c70796 0x1e4c4b3810b0db6) (w 0x1e54218875b075a 0x21de1a687330f32 0xa4263852d093d 0xf2400586db004a))) (q (q (w 0x26c0bb818510ee 0x1ea413a827704de 0x258c4c54877868e 0x2c30183c702ee) (w 0x26c43b824b00b6 0x1e4a301c3470f52 0xd34085813912ce 0x1d6c21888779362)) (q (w 0x180c0c281770f2a 0x1ccc13b8799075a 0xd341a387a904ea 0x1aec45c88ec8c07) (w 0x177c3ce84eb0a4a 0x5dc3ca84170eb6 0x88457281851432 0x83c36d80290446))))) (q (q (w 0xd341e5800b0f2e 0xeb41a387a90bca 0x91c02d81e90492 0x169a110c09b0c06) (w 0x10c420987990ce2 0x1ccc3ad8877082e 0x6143ca818102ee 0x10d430182490442)) (w 0xd3404d8789075a 0x8861a387a91372 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,38689795628727987945824285),(1,220453289410566),(10,1072094762045722965346804293646),(12,886396503815582440888140890183),(15,27717009470),(17,1572993),(22,189339092593515973378116636140380214466282681722437776),(24,1318510146635509297665954124218374),(30,4612122900030191558685),(32,1139540462862049435),(39,586846450401634976841080094856),(42,119860794843279),(44,65893947393870761792094364),(47,130302598029450),(62,23575750664013640577925126),(63,96217066512527),(65,856730678146176996341057290266),(82,3416435),(89,1085473625216540847),(94,72846414644858892733243558),(96,16107184253),(97,103366643605651),(102,4422075381112613579962085317795862),(103,84628054252211733247762454),(104,85836869512945915763302412),(106,527418073891008798754985894024),(110,12765561280206010277919),(113,9297807599670978142223),(116,8634062628074497925258),(117,842260551761551502),(120,1058469622054510795),(123,11806492736650255753272),(126,9335137998014946975950),(128,6774587278111916776881606179225670),(129,1013431426891784399),(130,15771852939),(131,8080606234080313499791),(134,15090724715874782257166),(139,129206643695818),(147,17530531315172179787726854),(148,27202970889757340920266758),(152,102814874558598),(164,264946977058585755172072538126),(166,1747465378990456861),(167,24181431311156688969744398),(175,576494840318345230),(176,264946674421302464850604245006),(177,1288063580369010710),(178,1288063580369010702),(179,1288063580368977934),(180,18136064199188363872485390),(183,132505983885488),(205,1504317179809054734),(209,72846045570359781437407376),(210,1085491220020134095),(211,222104838832168),(218,1918673077040152985610),(222,76473561110659443088392348),(225,4239536166933935209913535662506119),(233,113810124955694),(234,8855491120847081283680),(238,8633909485343383314491),(239,65590756609176836601135239),(240,76473450479729097831727248),(251,17531121683048928624328710),(261,8855419053355559501905),(268,47189460052425859839010432891090083866),(270,63140926257732844179407098236942032968),(271,842269347116310662),(272,13892968511),(277,1080969473349263407),(280,3288653839),(289,788223404620783751),(305,1441222253865148433),(308,33851841631294956146851856),(321,109412398870107956041179215),(322,1080963428250927248),(325,132506252378321),(329,139104060407869),(339,1058448728716075162),(346,1139544860908789941),(351,7859263338288086687922),(352,108816532138530439923392552),(369,1058466873409265803),(370,12886417560),(372,12416557208),(378,11584825526706189451290),(379,1414163272303001642),(380,1414163272303001626),(381,1414163272302936090),(382,576496490592534576),(383,1414162721943142426),(387,846779546229489707),(398,1842040971433844776),(402,11806492703664504242205),(403,471003302292031396619141248257605373231130),(405,106115422871725),(416,76171218835662161023672476),(418,562985691509047338),(423,10551816859179364335633),(424,4722776344524556066830),(434,1085463728604979342),(435,12416442431),(439,220457719136328),(449,1085481323139809415),(460,2287648487611918663702),(461,7416487435122425118868),(463,9298023790046486437952),(464,1139543212648243401),(466,128655344123947),(467,539798683541863223797553971335),(468,2213875032012842385434),(471,104575478007445987801645062),(473,91277847263391892178780174),(479,37782916796574629567627293),(481,8080516175283382116506),(482,139103993290957),(486,1062978719373934731),(490,9298240006265349988494),(492,1630361895557636173),(496,9335137990317962666160),(502,1139543212648112304),(504,132505983983792),(505,8597119600882410184846),(509,1292566082363932698),(510,113810125045895),(511,1504246261309063182),(512,1504246261309030414),(513,1504245711217672206),(525,1837530776011939919),(527,1085491220020060364),(531,15200693639617891115056),(533,1824019977129828369),(535,11584825526706189361181),(540,116562259992721),(541,4949452703104951727475511396483206),(543,3547423),(545,8634125685069975249097),(547,86446239720617420114878486),(548,9335137998014476845201),(549,1139543212648005808),(550,132505379938449),(551,1062978719307145422),(553,1292565532004139034),(554,8043649713130699972743),(562,1585388573460013136),(569,1630414672786972770),(571,114852675792881974466011165),(573,128104917229738),(574,1058449279075877039),(575,14832787611),(579,1139543212648243404),(582,792352656434416219274722394168),(583,79172421165135),(586,576514084792107070),(587,252229069004021774),(595,400866551425204248),(596,15827788350986566361114),(597,14564294809),(598,11806600824690580111408),(600,87421510336535),(602,96718788444595699803717649),(604,1558296054712647754),(605,11806492730053185994799),(606,1558296054712582170),(607,1558295504352788506),(608,16913399937),(609,2535581007247460636867287574519822),(623,24764219454),(625,1837537373954220104),(627,129207314538635),(633,1288116365316784219),(635,316944992401814773203051208721),(636,21269818390574420968074422795372822545),(637,121510733349021),(639,1135039063265091786),(644,1139540462124204220),(645,37480832969660159670714408),(646,1008923428546789520),(647,1085463728806281351),(649,4722776344522677002254),(650,1585329197751697487),(651,27717009467),(652,12322861933837510909966),(653,12322934001327489499150),(654,576504186167091222),(657,1585337444088905816),(658,1585337444088905808),(659,12987084350772745011279),(662,8855414550312466382990),(678,63145347830456800377835441619514777626),(691,9298240005718076661856),(693,1058466873409667279),(694,37480722275694266527842348),(700,842269348257308807),(703,842269349062525062),(707,1135039063264690346),(713,13577380161132188737607),(736,792338148881836467957459828792),(742,4722803382066447106074),(743,4612208498113751007292),(744,981871590655615111),(753,23878572585881486391238678),(755,76473561182725831944265880),(756,28455206974),(757,14161445043),(763,213856219643910),(764,2941243),(765,216055242899462),(766,37783101309053563100954672),(767,218254266155014),(768,213308745809960),(770,222652312666118),(771,224851335921670),(772,224853617901608),(773,1139544860908855483),(774,2973999),(775,9298244509316563935374),(776,626463553456856899838322901138),(777,3547451),(778,8633913992245169733770),(779,3186959),(780,1103488024195801264),(781,10201079865),(782,4722780864068645797914),(783,1139543212648104124),(784,3547417),(785,576494839244439566),(786,3416349),(787,3514653),(788,3383583),(792,213310893555784),(793,1771099121151404851217),(794,1103511116020621519),(795,218256548134952),(796,220455571390504),(797,1837511533753065478),(798,28992077886),(799,990912328437547147),(800,3186987),(803,262466865186225998015146319882),(804,562985691710357533),(806,3416427),(807,1288061931101593622),(808,869297544769192109),(809,3547439),(810,986399382491603098),(811,2914878331710708514847),(812,504461986097463343),(813,13577871088677286715472),(816,3547447),(817,316946806196426601916638249030),(818,28186771518),(822,196819158614063),(824,15637995687),(826,27918336062),(827,28723642430),(828,1523763),(829,3547457),(830,218258695880776),(831,3099395317538511470598),(832,222656742391880),(833,1139526716819398811),(834,130307833077937),(835,11806479192865622130736),(836,224306009833544),(837,986402131606552718),(839,132505379938511),(840,11585118260681968443421),(841,1080943079768596527),(843,111611974221965),(844,6899915548466227757198),(845,7600810746377189580938),(846,3481935),(847,3514703),(848,576524529481269298),(850,1135036313412165786),(853,11806492703664504217625),(854,3383643),(855,576493191252230170),(856,1288079523287638041),(857,1085497266461343889),(858,3514715),(860,3394610777814538117142),(864,4169450606599229636687),(865,9298244509316631060680),(867,576494839244472342),(868,576496490592567352),(869,3449191),(870,14020088508102268911676),(873,4612172460518827057181),(874,96768767647783),(876,2292179712603247737977171568050193),(879,486447587587981359),(880,38689611206323248063561770),(884,4612194984016132833342),(886,9298244509316631068872),(888,68723839295536),(889,3481969),(890,3481963),(891,1657386792527863881),(892,576514084523606078),(893,316941969902793776349130776605),(894,38992137768582093797187626),(895,522476937584009263),(897,12987084357369814802520),(902,11585118278274758623261),(903,9335133493863080468652),(904,576519580873637926),(905,8633923006042299809964),(907,3416445),(908,576524530555174974),(909,576514084792041534),(910,576496490592567344),(911,157232243359769),(912,10552519480646496935950),(913,576493741612089370),(914,1053958323832209555),(915,309512818472836928721450778650),(916,576496490189807633),(920,1288061931101593625),(944,869297543829495962),(949,708177872841365309530366246959),(950,15717659148626396245540874),(960,986399379740115086),(961,1139542662825058485),(962,1058466322848465038),(963,8892384605702140330191),(965,233104854622267),(982,4722848401019082522671),(1003,8855446057364291846193),(1004,12322934001327489499206),(1005,1085466478122492072),(1006,113813011112078),(1007,10589007594799875194928),(1008,225205822710530062),(1009,4612194984014522073136),(1010,86446239720618521975595030),(1011,6420237140058287759494),(1012,102816283074587),(1013,13577366650333239574576),(1014,8264979067335235330075),(1015,563012080190840879),(1016,4722803382066648408093),(1017,4722645732437975711782),(1018,70371965788174),(1019,8855148803293056737310),(1020,1139516821147631770),(1021,9335151511563212128460),(1022,3481959),(1023,576493741612023834),(1024,1085484072322023622),(1025,4722722301327148498961),(1026,12987435648588190589020),(1027,12987588805060381646940),(1028,120960976511003),(1029,1058448728514674830),(1030,1360121175547961386),(1031,1441214007528063023),(1032,18740084387141758056841230),(1033,27918860446),(1034,235301998436383),(1035,72846488503903778604712080),(1036,62126769537071),(1037,8634058125577939419334),(1038,8892375595203142484102),(1039,139104596893867),(1040,129207314800779),(1041,1139543212648366288),(1042,7490080713748104462364),(1043,139104396075210),(1044,65893541569970098078474267),(1045,106115288629401),(1046,70372771192858),(1047,3514721),(1048,3449143),(1049,113813010628743),(1050,846779546095444138),(1051,34156102444244244965580829),(1052,106394770266998495117312097),(1053,3416379),(1054,4722848421910810181674),(1055,9298240006267497734348),(1056,510087517066062512721049673750),(1057,139103322218696),(1058,1139531116141191322),(1059,4722875442959758254142),(1060,3481903),(1061,12987084350772745043985),(1062,7084252354570109820987),(1063,4722776344524556066838),(1064,139104396075178),(1065,113813010702478),(1066,123709286916303),(1067,139104060408020),(1068,1058448728581857422),(1069,23287824446),(1070,792726998207307791),(1071,27808651491857247890653213),(1072,203417436643378),(1073,510084495378747827149696221318),(1074,9335137998014544224463),(1075,3514655),(1076,9334899280843732582573),(1077,932341891634380959),(1078,10551893428619366809617),(1079,932332543839166598),(1080,1139544862318485724),(1081,102815008776326),(1082,1058448728581857446),(1084,932341340804694166),(1085,1085473625686343855),(1086,72543814250580058970390670),(1087,2213875028713502097430),(1088,1837521980254421017),(1089,3383631),(1090,1508776250423607376),(1091,3416411),(1092,12987084341976249262157),(1093,114363102470286),(1094,38990809517446439962329105),(1095,12765583798203610259485),(1096,16913268865),(1097,16107962497),(1098,61151627840742612990421985610577608721),(1099,62871780463815627174445190),(1100,10551816865776434126862),(1101,1134992872366907451),(1102,9298212941231439749181),(1103,15089576277628300640262),(1104,18740121303150102636052494),(1105,128653464461342),(1106,128657893646432),(1108,18740121303150102636052497),(1109,132506990280872),(1110,132505715417264),(1111,28724166703),(1112,1135030266030686301),(1113,626470204061502302891806154923),(1115,1080987070167130256),(1116,3383659),(1117,8670811975195317911691),(1118,118757322809415),(1119,103366643843242),(1120,3449203),(1121,132502963200105),(1122,986402131404865678),(1123,9298244509318241452204),(1124,76171219020309195453202601),(1125,1139543212648267957),(1126,9298244509314483323048),(1127,1139531116342493384),(1128,114363101986951),(1129,972892979441352839),(1130,8634062630277010899082),(1131,38690238400125902631977019),(1132,76473192180282117877612682),(1133,1139531116141166734),(1135,10671546506),(1136,120406859210827),(1137,510087819961685794521800114310),(1138,120410080764051),(1139,102816753819802),(1140,936862535503962271),(1141,16443449524),(1143,8633918497494601515146),(1144,945868085222645907),(1145,129207717552345),(1146,1058466322915647686),(1147,1918659564040838266886),(1148,32340684347767820887670790),(1149,990912328639144083),(1150,4722875449006535196720),(1151,1139531116140675211),(1152,114363102478537),(1153,139104060407989),(1154,130303873360014),(1155,103915594293390),(1156,96218677321870),(1157,76171219020335034714685615),(1158,1058448728514699406),(1159,8855301946026721869968),(1160,172627352576026),(1161,132506990543048),(1162,15101272268),(1163,7084401006900703273116),(1164,8892393616749014556841),(1165,123709823779020),(1166,4722848400468722704410),(1167,123709890977992),(1168,7969939309027394764934),(1169,6936818032266620067982),(1170,128655746162752),(1171,8634058125027579117706),(1172,111225787599529899735916561),(1173,932356186829086879),(1174,995414278193504406),(1175,1139544861244612796),(1176,120410617782426),(1177,1053937981860438159),(1178,9298217461877994504346),(1179,38689574245281106435366974),(1180,8634067138824709456076),(1181,11806479192865823457309),(1182,1135037413930541228),(1183,916185040805901156987932467227),(1184,1085497268139204777),(1185,13356005721448725102666),(1186,1288079525166702614),(1187,104576031414278396255133725),(1188,9298244509318241820880),(1189,134702725243050),(1190,2515296122368783587787465577086982),(1191,12765709902292852490266),(1192,1917027),(1193,1139540460647653546),(1194,936862535235395729),(1195,13577312604388730871887),(1196,932332544376094859),(1197,1139543212647997615),(1198,995415378242396298),(1199,22482518078),(1200,114363102478471),(1201,981886983818403975),(1202,8892389113150192607367),(1203,29319808793404828972982298),(1204,130307229155533),(1205,12765561280205473407007),(1206,264948488215860274008162443278),(1207,103366643884202),(1208,111225787599529898595065903),(1209,106114683740217),(1210,100954013859463703286112270),(1211,869297544366366874),(1212,10551893428619366842385),(1213,264944558653512676857186967592),(1214,436884902009831455),(1215,1139540462862344379),(1216,120960976576539),(1217,8892199941622327533721),(1218,139104395993293),(1219,2596413366571885129873384861286418),(1220,576494839244472334),(1222,114852675792873177769017395),(1223,32038452888361113923944458),(1224,129758144471245),(1225,106115489988665),(1226,792729753094414482),(1227,563003285104476189),(1228,70730204160213284889378951),(1229,132506990485703),(1230,132506990485680),(1231,1085495067505336465),(1232,130305953980587),(1233,132506923524301),(1234,198465338834984),(1235,70729023424475179238113414),(1236,1139516821147566234),(1237,12685041810),(1238,130307833176253),(1239,102815746965650),(1241,1139543212648267988),(1242,139104395952333),(1243,9335137998014477091020),(1244,1294399),(1245,132506923425997),(1246,15100797057),(1247,1139540462862344349),(1248,18438258805648117498970122),(1249,8855419042361449373723),(1250,196828218310694),(1251,1139513521471742109),(1252,770184260119650354),(1253,139104395591853),(1254,130306826453197),(1255,139104395690157),(1256,70372703944730),(1257,8670956116773820547210),(1258,203418040549429),(1259,114363102224523),(1260,1842034374364004401),(1261,1139516821147631786),(1262,113808983597131),(1263,196825936887906),(1264,91278068637833224842985510),(1265,9298244509318241714379),(1266,132505044336841),(1267,139100771688618),(1268,8634062628076712738963),(1269,13355924648406880313355),(1270,9335133493863080427692),(1271,986391685037899935),(1272,12885418031),(1273,9335151511563211866289),(1274,106115490054193),(1275,4722803382066648432669),(1276,134704805863570),(1277,87421510377614),(1278,1842004685268148230),(1279,114859759342597481028894773),(1280,1747432393037717551),(1281,1819489987075645487),(1282,102816485294234),(1283,1139540463198052540),(1284,1139531114798727325),(1285,792729753027223687),(1286,1058449279075868826),(1287,129206173786287),(1288,96218677100678),(1289,139102986346675),(1290,120960977551507),(1291,120411087610010),(1292,936862535235526815),(1293,8265006121920630620221),(1294,1080987069696835665),(1295,1058465773025312906),(1296,102816082509963),(1297,139102986313901),(1298,1013430876934668495),(1299,103366643761299),(1300,5756032738067560767504),(1301,10551947471814895312910),(1302,16443400372),(1303,1139531116342476954),(1304,1630433364417462314),(1305,16443138194),(1306,139104395583661),(1307,896344759033901351275193958474),(1308,9298023808193931870364),(1309,98416425255046),(1310,8633913992244431536262),(1312,9335137998014477091017),(1313,114363102257291),(1315,869297543829471378),(1316,1135039063399309484),(1317,1360121175547961358),(1319,203417436643410),(1320,164380478373928),(1321,72543814313632103021019278),(1324,170428262187046),(1325,1085473625619234989),(1326,9298240006265349947546),(1327,15772262570),(1328,927828394320977935),(1329,66800641758581733673123996),(1331,7600896314770914394139),(1332,8855274911783164182555),(1333,132506923147434),(1334,13577366650333306880080),(1335,139103053766684),(1336,1080994218401956011),(1337,7600923336362504347663),(1338,164378196393990),(1340,106114953126063),(1341,96768768688296),(1342,842269899086995624),(1344,846779545692487814),(1345,842260551895761030),(1346,986399381686542483),(1347,102816753819818),(1348,101716571013289),(1351,139103993028781),(1352,139103992930477),(1353,842269349196808334),(1354,8670951612624504479882),(1356,1135026963334570077),(1357,132506923172013),(1358,1085495068646342832),(1359,1139543212648366256),(1360,1523775),(1361,12322906976431257542726),(1362,846779546699251858),(1363,12953313296),(1364,1425471),(1365,96217939001479),(1366,9335151511563211866284),(1367,1139513522210095274),(1368,58337570675922776699854991),(1370,623994626140594960057253593254),(1371,96768768532615),(1372,11806353092076257116216),(1373,8633913992795529773222),(1374,1139516821147680944),(1375,38689574240771459292577806),(1376,96768768688143),(1378,1085491220020134100),(1379,1139544862318485692),(1380,12765628834750780792858),(1382,13355929156955920621615),(1383,1058466322915647630),(1386,1139516820946280621),(1387,96768768655499),(1388,132504104632497),(1389,8892344068353730928655),(1390,128104850071694),(1391,8634058125027780444298),(1393,9335137989217175961781),(1394,128657693171867),(1395,837756402579759239),(1396,196819762872358),(1397,1058466322848104590),(1398,869298093988094104),(1399,9298086833846011830353),(1400,7600761199081552486428),(1401,8744810635517526139046),(1402,130305752514731),(1403,96768767614991),(1405,1062978717159375020),(1406,8265069165717538734161),(1407,13355924648408021327914),(1408,117111814414470),(1410,106115557187752),(1411,8892393622246572556431),(1413,9335065931622668263533),(1416,869298094524981417),(1417,199018853261354),(1418,129758144192687),(1419,129205167054957),(1420,109412615340170),(1422,1139543212647989422),(1423,139104060145844),(1424,767614100101202774585883484187),(1425,1135039063264731306),(1426,120410617364555),(1428,8080516174183870578843),(1429,170428262187030),(1430,1139513522210095258),(1432,289710916295553580105470631942),(1433,981870484633411611),(1434,14020088509750865256508),(1435,8265123242997524987979),(1436,70729023428980979902242951),(1437,711654509138894875),(1439,70729023428980979902251175),(1440,1085495067438088337),(1442,50179614501320403205255507223513284614),(1443,130304208887976),(1445,1819518574713471015),(1446,10268893322),(1447,8265069139324829949967),(1449,792729753027199111),(1450,6126025544605040431963892701560870),(1451,932341891634380939),(1452,1058466873409659027),(1453,1058466322915647623),(1454,1085487920612253835),(1455,1751932692720738310),(1456,8744815151213861757070),(1457,1085497267669303441),(1459,213857092165642),(1461,13726043990878331502642),(1463,9335137971074227364009),(1465,196828219367462),(1466,13283268083316703952934),(1467,1085495067438227601),(1469,17833574498879822037737478),(1470,1823983689688825871),(1471,91276187042908412123127846),(1472,1139543212648169648),(1473,1085495068646301872),(1475,13429788193594314154028),(1476,15054155514392820908070),(1478,19646963250823612227272719),(1479,1085495617529675945),(1480,138553095626845),(1482,76169411027718040785748122),(1483,114361021366381),(1484,6493907013966452818001),(1485,932341891634348167),(1486,96768164479022),(1487,932341341543014539),(1488,9298240007368082956458),(1490,932341341542989959),(1491,5756032695184325312527),(1493,8043708236831950323793),(1494,12886147129),(1497,8633923006042031358099),(1498,79169199677487),(1499,96719378807960052919926831),(1500,7600923328665922953231),(1501,6125797789633259066275666839552038),(1502,9298140877039728304144),(1506,134702188298408),(1507,1139543212647948381),(1510,9298240005716868702286),(1511,9298244509318241558704),(1512,950362888019001491),(1513,93698687838172068798840854),(1514,8043645193034236928064),(1515,104576031436796394391986205),(1516,128105185681579),(1517,196819762872367),(1518,139104395731117),(1519,139101174472872),(1520,9335151511563211907253),(1521,8855491099955487432747),(1522,6862891436128740794384),(1524,6862837345655286128655),(1525,138548934877277),(1526,9298086840441269624910),(1527,9298239962829606887517),(1530,8043708236831480209423),(1532,8892384605701536342214),(1534,76171181775491893016797263),(1536,113259361722383),(1537,119853277749277),(1538,8633913992243559088167),(1540,9298240006267497734291),(1541,9335038906177552965786),(1543,1139531116342124698),(1544,132502963683437),(1546,1630361895087759402),(1547,109415387598432267080826922),(1548,109416420733248417730920490),(1550,9335151503315867771035),(1552,96768768434215),(1554,128106930692230),(1555,120960977428627),(1560,91268994965550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed21e5c36710f5 0xa1a110caa90442 0x55453144358b3e 0xcbc4ed89a91426) (w 0x104434285088c07 0xfa453846db8fba 0xc2c36d8ae512fe 0x2ab41248a790566)) (q (w 0x1e26197832b040a 0x21de20a83e50825 0x2ca2453c08d0825 0x4fc1e148b58606) (w 0x2376509829e8787 0x26d2476cb8f1539 0x245456244fd89fa 0x279c2c1498b89ea))) (q (q (w 0xe1c34549b194e2 0x1184517468b8132 0x9645f14a3f86e6 0x29361008a6a948b) (w 0x12ea07bc5ef01ed 0xd4c40644bb8be6 0x20362f8884a8be7 0x110a2f6c5ed0e05)) (q (w 0xd3444c43a38746 0x149e2f885268887 0x109a381c96d0441 0xd244f044278be2) (w 0x1b6636c82209097 0x2042261c4c30441 0xd34427481186ae 0xe661aa8398909f)))) (q (q (q (w 0x228244cc3571151 0xd3446b435786ae 0x16064d885809143 0x178a454c9f11775) (w 0xaec21d45e386aa 0x4361aa810c8577 0x22ea1a4c349176d 0xcd4434443b8012)) (q (w 0x561a5801490d3 0x1bea1a5c2051165 0x8c1b046fb869a 0xd4c0af48b386b2) (w 0xd4e2f788a082bf 0x24d22f7c5f1108d 0x6b443445f1840a 0x62fa8000908f))) (q (q (w 0x59227bc4f709f1 0x2645a944f98fbe 0x194617486508beb 0x5223efc4611315) (w 0x6040c6877d1676 0x14641ff87410a42 0x1f420a4c3b50bca 0x4443cd448f891e)) (q (w 0x38c3bf45218ed2 0x1b4e2b186d281c7 0x91a434ca13035d 0x2f642d048a19646) (w 0x297c2b9844f0b4a 0x1686070874c889f 0xfee59983fb0e41 0xe620ffc1ff14f5))))) (q (q (q (q (w 0x2404f472181c2 0x38436348bb800e 0x108c38d48d78e9e 0x177c32d836c926b) (w 0x1bee26e86fa8cb7 0x1f424b6c44f136d 0x20ac588498b8bde 0x20bc33b49b18352)) (q (w 0x146c57e4807900e 0x3842f149e187fe 0x284e5a787768bc7 0x1eca52ac8831545) (w 0x177252bc77b00f2 0x32a531c7d517be 0xc843ce40ed81da 0x1f6a44dc89b0eb6))) (q (q (w 0xde429d47db84e6 0x6ec0308591081e 0x299620b815f0be6 0x2c62535c3c91189) (w 0x1e7a538c80b026e 0x1e6253bc7a70842 0x86c3004a7f8842 0xd7c0e685d313fe)) (q (w 0x8444c7436186c2 0x27fe17c82f7008e 0x249a10cc3930431 0xbf43d04a8b800a) (w 0x170c2ed4a8d8046 0x89411381ad152f 0x2b22511ca230a06 0xed41ff485b90b6)))) (q (q (q (w 0x29b62b18a6c9567 0x1e4c0898b3b0eb5 0x7c43ff47939666 0x2cac4b989109587) (w 0x18b4418862b1076 0x1d3416c87a092e7 0x2b2e12c85988e9b 0x14da568c1851371)) (q (w 0xadc15a40198032 0x1ed44c587c6856b 0x2bc426e8baa9317 0x1802569c4950df2) (w 0xb4c16b8a0116fe 0x2be6479852e95c3 0xf5e1eb83df0a9d 0x2bf60e881cb0a71))) (q (q (w 0x2ae63d48bad1571 0x1e5a227c9a3089d 0xa45454b038a62 0x2a2e04d824b1422) (w 0x121a584c1f10be5 0x19140fd4b0d89fa 0x15c44c889b6961f 0x11c1be867e9323)) (q (w 0xe3422e845915fe 0x14c4564840307ae 0x1a741da8ab3126e 0x19dc35a85e90dea) (w 0xf5e21186f8871b 0x277a22cc70b0b79 0x137c2cd467f8a7e 0x95c035801489bf)))))) (q (q (q (q (q (w 0x1f0c4528a3684af 0x95c31e49b78f8a 0x14049821e84af 0x1c6c2c78352843f) (w 0x1ad425e458f8de2 0x28de12c82fc93bf 0x156a487c1ab121d 0x2f443084b119742)) (q (w 0x99c3d24611865e 0x3844a24b198e7a 0x2c6e1a387a8928b 0x115607a845502e1) (w 0x81442c82771141 0x22840478a949143 0x17144dc84b31542 0x2aa458d822107ea))) (q (q (w 0x12e405d84bc964f 0x1a403286ad03ee 0x130c36c82130dde 0x1cec1da85fd0fd6) (w 0x8b41a687c303aa 0x5dc4588b271552 0x6042c48a1d0966 0x26e40c2822107ea)) (q (w 0x2702032cb1b0b8a 0x2ec09381cf0646 0x16642e980130086 0x2acc56484b90aa6) (w 0x22e437987171546 0x1afc35e88830d5a 0x56c2f2834d0d76 0x5dc4588aa9045a)))) (q (q (q (w 0x6042c48a1d0966 0x17144dc818507ea 0x158c11083b51636 0x10c05d81f680d3) (w 0x2b2425c85530026 0x1ab445c82611566 0x1bbc39d80651106 0x158c53686630d82)) (q (w 0x8b42f2834d076a 0x12cc0bb88b11552 0xfd40c08589143a 0x17144dc81850442) (w 0x19659387cd1636 0x1f3403485150f8d 0x22c4593822100ca 0x17144dc818502ee))) (q (q (w 0x259a032c4b31636 0x1a611083b70232 0x33a05dcb050795 0x15a430084b105aa) (w 0x4542fb814d077e 0x2b2403080130216 0x1a43e68aa31566 0x5dc4588b270442)) (q (w 0x12cc2e289b9030a 0x1ab444186c50c42 0x1a658d85ed0d76 0x33e58d8aa71371) (w 0x884067842300d1 0x45651088de80d3 0xde40858457093e 0xed45518ac90972))))) (q (q (q (q (w 0x220c11084a10f9a 0x179429286bb0d5a 0x33c21180690233 0x6140bb88b10442) (w 0x2aa45938aa10966 0x1a62e289b91636 0x49e39684f70ec9 0x42c25882db01fd)) (q (w 0x8845598ac900c2 0x1b14310802f0f9a 0x149435d86ad1106 0x5dc45882210846) (w 0x179425989b9030a 0x33c03484230232 0x8842f2834d024e 0x22c40c08b271552))) (q (q (w 0x26e4550818502ee 0x1f1c2598b1b0b8a 0xbe58d89b9030a 0x7f44638add0175) (w 0x1c0c13b8061048e 0x1d4439587530e8a 0x2c9c554802f0e9e 0x5f40c08177030a)) (q (w 0x2c6c2e289b91542 0x6a453e402f80ca 0x1f0c42d87ae80cb 0x15442d5834480d3) (w 0x173c3c586f50ac6 0x3da05dc34d0632 0x18f433d80cf85a6 0x49427640ff869a)))) (q (q (q (w 0xa54488842d0d22 0x184c4ec86b70d12 0xf7418c834d0c7a 0x25ea07fc0ff06a6) (w 0xb5c1ee80bb072a 0x1bcc34387e30b2a 0x11e431e867b0f16 0xd4c1a683190b9e)) (q (w 0x150434441198ac6 0xd3418c85cf08f2 0x49e3cd856306a6 0x1bd4093853107b1) (w 0x158c4ec83530f16 0x21ac3da41278f36 0x1ba407f841b0efa 0x27643c681e9024e))) (q (q (w 0x46412682590176 0x173c23c85890182 0x158c1a9834d0632 0x19ec067879b0f9a) (w 0xd342c480c10c7a 0x5fc3e340bb8f36 0x181400b84010846 0x30630d82d3034e)) (q (w 0x1f1c3aa80fb07ad 0x3043d4818502fa 0xb2416781cd016a 0x1ed4122885d0362) (w 0x18f4330824d10d6 0x1e6c1a685e90d3a 0x146447087be8183 0x18f40c287c70292))))))) (q (q (q (q (q (q (w 0xd3432e86610d3a 0x1ed408587cd0f36 0xb5416d876c819f 0xb24167817d0eaa) (w 0x1f340f781f5019e 0x21ac3da885d05e6 0x2c40d8879b069a 0x91c010808f0016)) (q (w 0x33e1d281e9048a 0x1f5437984d50cb5 0x10c436985e90e36 0xdac1b487d11126) (w 0x1f1c3b480cf04ee 0x1e6c1a6818502ee 0x1df455383a50f9a 0x7a40448246819f))) (q (q (w 0xd3438e40fb8efa 0x1d0407d824d01ff 0x8c1d2879b05e2 0x3fa07dc0cf0f52) (w 0x8c3d480fb0182 0x7d40f4877d019e 0xbcc3e681ef074a 0x2d7a060c79b05e2)) (q (w 0xd340b3816300ce 0x3ee3558b7a819f 0x8145888b2308f9 0x46641089d281ff) (w 0x49e19a857d0bbd 0x1be426b841d0d11 0x20bc4448881092a 0x2dc25f41498cee)))) (q (q (q (w 0x19dc35a811f0d8e 0x135444283fe823f 0x53626984cd075a 0xeb435d84650991) (w 0x42c0b2814f0c52 0x189c10c414d829a 0x81c0028a10829f 0x180c45f41d5811e)) (q (w 0x68a10cc205141e 0x191a0d1c24906ca 0x12f410a803f00ba 0x20ec443815105f6) (w 0x10844cb405d8c4a 0x8561f0887082a3 0x9860a981550bbd 0x2674178c5090b49))) (q (q (w 0x6a40ed8aba85e7 0xcd60d88aba8647 0xd4e20a805b124d 0x1b221b2c89f1101) (w 0x276418e85cf0552 0x6ac1948286863b 0x7a42af4287844a 0xe561f985a686d7)) (q (w 0xede0c2832f0431 0x11ea153c289054d 0x116c2da43bf8b3a 0x1b9c2fb867d0522) (w 0x16342b7850b0dca 0x114009821b039e 0x2ba411d87f30722 0x17a43fe863d0ca6))))) (q (q (q (q (w 0x20f41ed8675014a 0x2bb446342918a62 0x157a1e5c277179e 0x2a8a1ebc1e9075a) (w 0x2eb436443dd92be 0xa0a200c7490046 0x1b5417b42838a62 0xa54330861314b2)) (q (w 0x10b626d87268837 0x116e26b84d90c61 0xa544e889810d41 0x1bbc35d889488cb) (w 0x12c637a8b1288fb 0x12e63a0806d0f69 0x6f445b8a710825 0x864262895d02da))) (q (q (w 0x55408283b7141e 0x866305832f141a 0x18b40f4883117a5 0x130e0dd81671022) (w 0x28ca26cc1650ef9 0x4445f444ed818a 0x188c5d386c70c46 0x142e11683a489ef)) (q (w 0x154e14b828d11f1 0xb3416581b30372 0x3843aa41b38bca 0x276c27689a88373) (w 0x224c0cb84c10bce 0x7c43cd81e90046 0x6cc3e6456f8f9a 0x1ac0b3862d1062)))) (q (q (q (w 0x14c45ba41b38bca 0x18b436585890376 0x15bc2f2806b02ce 0x7b416a86090dae) (w 0x6ce0d982db0f9a 0x224416dc1970ea9 0xcbc26145958046 0x179403581b30b2a)) (q (w 0x1d020d9c0230a16 0xb4455e84c38502 0x58c31688310596 0x276c4d482890216) (w 0x6cc44880230bca 0x16760f4856f0a16 0x16742f6c1990e81 0xda0d9c0230366))) (q (q (w 0x127c084839b003a 0x15ec0ce84ab003b 0x1a0c4a982b102aa 0x9fc14081af10d2) (w 0x26a44ed8a5b157a 0xcbc4b78023065e 0x3640ad82db1122 0x7a42b781b301c2)) (q (w 0x1df201bc50b0046 0xe6e01181b3830a 0x2b245fa459d806e 0x1b3c32986b50472) (w 0x127c1bc853d0da2 0x12143da81bb0a62 0x2b9434181bd0db6 0x6bc43482b309aa)))))) (q (q (q (q (q (w 0x1794126827f04f6 0x6044e387cd0ade 0x42c19789ef13b6 0x22444d4816b02da) (w 0x1df4011850b03d2 0x2af201bc59d006e 0x2244197803712de 0x8c2ce850b03d2)) (q (w 0x176c2b08b12806f 0x179411a864b0c9a 0x22440dd816b849a 0x6bc15980370f9a) (w 0x6f6011827f04f6 0x65c12681b906ad 0x104c53042358046 0x1ac3a0435780c2))) (q (q (w 0x8c14082350a17 0x6f60de80370736 0x6640dc88990e81 0x934011877d032e) (w 0x224c0118185006e 0x15ec17841bd837a 0x2ecc14f423586e2 0x8b4156829d108e)) (q (w 0xbc60de802306da 0x1d042ca806b092d 0x8c0cc81850efa 0x8c1b682d11122) (w 0x6f617881bd0512 0xbc63be83fb0f35 0x8c14ec32f0539 0x6ec4084371855e)))) (q (q (q (w 0x1d0424bc0e100d6 0x6cc01181990b2a 0x13322b7c0370046 0xa742b7457b89ea) (w 0xa760de82af0046 0xa7444883710379 0x184c59082fe837b 0x1df214ec6530cc2)) (q (w 0x16540c28741092e 0x66401142af8046 0x125e2b7889086e3 0x58a2b7c4410821) (w 0x17e417b459592e6 0x28c22cec29515d2 0x14fc33485a30dea 0xdb4188859d05ee))) (q (q (w 0x1624298829503ba 0x7763e6802304fe 0x1e6c2fcc32f0e25 0x8b40d481bb03ba) (w 0x8c24b81bd006e 0x49e093871283bb 0x177c2db85610dfd 0x8c5ef85c514c6)) (q (w 0x2f7c093879b0f9a 0x125c11681bd03ba 0x5f401141278046 0x180e5ef80228bfb) (w 0x93437e85b702d5 0x14c432c82d106da 0x1f342c480370376 0x5ae01184970c06))))) (q (q (q (q (w 0x1e6c310c6510e25 0x6f411685fd02d6 0x5ae24b80230c06 0x1d045ed853f16ed) (w 0x1f8414e806b0da2 0x17f601182950376 0x15542d88b310b69 0x1c145ed853d0aa2)) (q (w 0xa7407386d10dc6 0xa540dd85310bfa 0x2f74389429d8f6a 0x8b414e879b0bfb) (w 0x180c3e681bd006e 0x8c24b816b0efa 0xc442ce879a82d7 0x7942848abd0376))) (q (q (w 0x25042d2899d0a7e 0x1e6a14ec02304fe 0xdb438982d10dbe 0x1f3414e8561135a) (w 0x5ac011827f0352 0xdc0de8497024e 0x2a9c3be4127845a 0x5ae011807900de)) (q (w 0x14c411d860d0aa1 0x1f3401b85e50376 0x1c4c37e879a853b 0x8b429885db0b6e) (w 0xdc12687cd037a 0x5ac14e856104f6 0x8c0ee8603024e 0x18640d7459d892e)))) (q (q (q (w 0x8c3018bdd0bb6 0x5ac14e85610b3a 0x49e093849703ba 0x8c1b6819705cd) (w 0xa54229844282d7 0x7763b4879b0a42 0x19ac433834f0bd9 0x8c2f2852105fe)) (q (w 0x1e6c14a8893006e 0x224c0d98037824e 0x8b40de81a90bf2 0x8c0c881270046) (w 0xda14ec1271126 0x6440c2877d0c42 0x224c14e8603032e 0x49c0de822d0046))) (q (q (w 0x18ca01bc1270982 0xa043a0812781c2 0x6f62608023049a 0xffc025829503f5) (w 0x152c20b84410f6a 0x59c317869d0982 0x179401181850efa 0x8c194836c8097)) (q (w 0xb3c16682d10cf2 0x6f40b3862d1062 0x1d043be806b01c2 0x17943aa8199030a) (w 0xdb401141bd8046 0x3840928398853b 0xb4415b892f0f7e 0xa760118339053a)))))))) (q (q (q (q (q (q (q (w 0x239c168810b0e41 0x8c14e879b157a 0x290214ec39b0eaa 0x210c5e2828b005a) (w 0xa0450384f50a0e 0x8b42b888cb158e 0x8c19c8037035a 0xa12016c1bd053a)) (q (w 0xa74116802d0332 0x2d8a016c023037a 0xb20dec0230502 0x288c1b6402d8376) (w 0xb41738603035e 0x9ec54d42858046 0xb414284c1035e 0x25d2016c0370046))) (q (q (w 0x204431781e90d3a 0x1d0420b81bb10da 0x6f42d287b514c2 0x9fc01b85e51232) (w 0x38401680230982 0x2be20dec7550efa 0x157c2ea83cf09aa 0x2dd418785ab020a)) (q (w 0x190c36b83410096 0xa2431b86090322 0xb543ea825103d2 0x49c40882cf05a2) (w 0x16240e381bb0bc6 0x15cc2b0802d0046 0x1c5c01b84c1037a 0x18b436588310c56)))) (q (q (q (w 0x1df407085e502ce 0xc443a083f50eaa 0x225c47a85d08097 0x14ec1448379061e) (w 0x6ec1a081e9059e 0x14fc0f28191055e 0x20c436584411706 0x59c025862d0f6a)) (q (w 0x17943be80e100d6 0xdc43a08755045a 0x1304016802304fe 0x12e0118185006e) (w 0x8c0dd89930599 0x3840b3862d1062 0x26f43be85e500d6 0x9fc1b887410096))) (q (q (w 0xb401184c10eaa 0x49c12d87d08097 0x6640c287410efa 0x2c72093c0230376) (w 0x9fc22581bd865e 0x944093875484a3 0x8b4011802d0096 0x65c011402d806e)) (q (w 0x12f43df402d805a 0x1fe4443810b098a 0x17cc5e28afb0c96 0x1354126827b04fe) (w 0x8b42ef844b158e 0x21440f485710046 0x22444498827075a 0x8c0de8037005a))))) (q (q (q (q (w 0x22444498037045a 0x9dc179402d805a 0x8c016878d1126 0x1e3459f8af2806f) (w 0x2adc469404b805a 0x1e340118277038a 0x5b426c4127805a 0x10fc09381a300c2)) (q (w 0xfc429885510dc6 0x182c085847f02aa 0x29ec0f4804b0ff2 0x6bc0598983056e) (w 0x9dc22587cd10f6 0x1794016878d0046 0x224c01b857d0ac2 0x5540b6819c8167))) (q (q (w 0x2074204850c82db 0x1c06185eb093e 0xfc40b68aa50ff2 0x9dc2d380ab10f6) (w 0x30e011802d0f1a 0x2e6c3fc81310339 0x16c428682890136 0x30c2ee85b70b86)) (q (w 0x14c42a886dd1182 0x169c0f486990156 0x26c40f28a8903ae 0x158405981ab16de) (w 0x21ec22587cd006e 0xb43c6889304ee 0x22ec1d340378046 0x16042208939013e)))) (q (q (q (w 0x21d451683750a5e 0x1a6456b85c311d6 0x25fc0c88199137a 0x182c15b816b03ae) (w 0xb43c6836d006e 0x1840ee40b38046 0x2a243be824903d2 0xdb44de816b03ae)) (q (w 0x8c016878d0322 0x1772059c0b3006e 0x8c1b680b3056e 0x17441d188628167) (w 0x2a1c2a4812700ae 0x1e340f2861111ce 0x12c1568023005a 0x169c2d281e5035e))) (q (q (w 0x6440cc89bd0896 0x14a41b6819705d2 0x2cc27a80230a56 0x19e4165404b806e) (w 0x1efc358862d1062 0x6443b480b309ea 0x1d54070836d05a2 0x1df401185e5032e)) (q (w 0x2a5a02bc037137a 0x276c10287830b06 0x20c4165828900ae 0x1efc07086b10c5a) (w 0x12c3aa877d0ed2 0x2cc281850509ea 0xb440cb819105d2 0xb43c6836d137a)))))) (q (q (q (q (q (w 0x12e01b80230bca 0x19343df8b0b0aa1 0x123c036862b02c2 0x1e2408587b50e3e) (w 0x7a411f823d0ff2 0x1f344a58bc50a62 0x9d43a083b713e6 0x1df407081910ed2)) (q (w 0x6bc0cb8755030a 0x9dc01b826b04de 0x8c016878d0096 0x18ac052886080af) (w 0x6143be80e10c9e 0x1f343b485b7052a 0x65c3aa819113e6 0x12c13b80570f36))) (q (q (w 0xdc011802d0f1a 0x165c068842a8167 0x263c2b08533007e 0x84c0e581a70ab6) (w 0x16cc16782cb03d2 0x1bcc17f89110b62 0x189441d80a51062 0x18ac316862f0fa2)) (q (w 0x1df407085210c9e 0x6440c282950ed2 0x9d43a0824d0b6e 0x6bc0cb87550542) (w 0x1e6c01b826b04de 0x1e34025827700ae 0x152c01185e5005a 0xdac17f403f8166)))) (q (q (q (w 0x18ac1d6883b052a 0x1354070864f0d72 0x46c0cb87550166 0x1e6c2ee85070ed2) (w 0xfc49787bf00ae 0xdc0d98023006e 0x5bc44940378046 0x26c3be403f8a0a)) (q (w 0x1e6c44983fb102e 0xcf4188802d0f1a 0x1840118037065e 0x12c0c282f08097) (w 0x184197833d0622 0xdc2eb8023007e 0xf8427a8892807f 0xfe01b803f0097))) (q (q (w 0xfa025c04b006d 0x2b7454f403f83d2 0xce419d81af1126 0xb43c68023006e) (w 0x1b402e862a80af 0x1d543be811b128a 0x1da43cd87410f7e 0x15c0cb818505e2)) (q (w 0xc440f4803f0096 0x152c011832f067a 0xfe016803709aa 0x17601b85d70ab5) (w 0x1e6c3be806107f5 0xcf4188804b00ae 0x6040cc81e9065e 0xdc011805d007e))))) (q (q (q (q (w 0x26d45838450807f 0x2ac1f685711702 0xfc02b88931702 0x1cc40888972807f) (w 0x1da40c2877d01c2 0x1d54197879b067a 0x8c01b803f032e 0x12e1378602807f)) (q (w 0xdc016878d007e 0x12c3c6403f8046 0x12e0118037005a 0x165202bc0d9093d) (w 0x1da43be81b90222 0x65c01b833d030a 0x17602580230bca 0x7bc05b82a911ed))) (q (q (w 0x16d42d8801703ea 0x1bd4460853d0aa2 0x21fc33486670ffa 0x71c18889110752) (w 0x14c414a81b10ac2 0xc8c2d18af30f9a 0xfc011832f1126 0x180c016878d0096)) (q (w 0x1da2052c05d006e 0x154406080b38222 0xdc197833d0dea 0x30e298803f0046) (w 0x11c4154860908b1 0xbdc2da85b103de 0x171406186690e02 0x30e29880370622)))) (q (q (q (w 0x12dc22b84d10f7d 0x1c142a785b5075a 0x42c061841b0dc6 0xc4414a8531014a) (w 0x26b42b081c70f9a 0xcbc44983230b46 0x1e34025803f0046 0x17401b8603005a)) (q (w 0x8c01b832f0f36 0xd041688b2a806f 0x65c0dc879b0322 0xdc01184c11122) (w 0x22440d9862d1062 0x224201fc023006e 0x12e01b8023030a 0x8447182a7059d))) (q (q (w 0x2e0c42c82050362 0x20c40d483cb156a 0x12c3be81b90c5a 0x1e342608277032e) (w 0xfc0cc85e5005a 0x8601b88910046 0x14fc31686cb15d1 0x9dc23d82050f9a)) (q (w 0xfc016878d0046 0x17601b84c10042 0xeb43df891f099d 0xdc448855515fe) (w 0x1efc49e84ce814b 0x105c1d683b50b4a 0x29429a888d0806 0x18ac32681a900ba))))))) (q (q (q (q (q (q (w 0x1df40dc862f0d3a 0x6643a081970096 0x2b7403085471122 0x79443d830303d2) (w 0x9dc23d82050f9a 0x1e3401080230982 0x12e01b803f005a 0x285402ec78712d1)) (q (w 0x2c36186ed127a 0x1ed42fa84411232 0x11ec56b82050096 0xfc010854703b6) (w 0x130401182771122 0x6a4016878d006e 0x1840dc81668043 0x2e0c0c283f30efa))) (q (q (w 0x9dc44881970882 0xb43c680370982 0xfe01080230bca 0x1d043be81b910d9) (w 0x22440cb8199030a 0x1ed401080230bca 0xe52010c037007e 0x18403687b50882)) (q (w 0xdc26082771122 0xfe011802d0f1a 0x22440d7822902d5 0x1e3401b84c104ee) (w 0x12e0108023005a 0xfc0c880b302d1 0x6e401181990e82 0x29ea052c0371122)))) (q (q (q (w 0xca43cd80a503d2 0x1e3426082770622 0xdc0118021005a 0xb44595879a814b) (w 0x20c402580a510f6 0x1d0401f81670c5a 0x130444881b90332 0x1794016878d006e)) (q (w 0x81446640b38046 0xb340d882450166 0x6b4052887b05a2 0x1e3426082770096) (w 0x18b44188021005a 0x6643a0803f02ce 0xdc44881b90046 0x8c13b88ab0bca))) (q (q (w 0xb43c680370982 0x8c44881970042 0x8c44881b3006e 0x14c441e4021806e) (w 0x8840f482050f9a 0x26420a83ad07ea 0x249a011c021070e 0x127c34184c71142)) (q (w 0x9d458283090a5a 0x265420a800504ee 0x2e9401280991212 0x12b2016c007070e) (w 0x7c24f86730956 0xfd41108927098e 0xe1c20a8877000a 0xde01087a90132))))) (q (q (q (q (w 0x15842cf88fd0fa1 0x9340168037162a 0x8c5d28995004a 0x105c00383f50442) (w 0x841c380990826 0x156c11384348047 0x21ac4848455015a 0x1c00287850296)) (q (w 0x961c380990826 0x17242db85e10fa9 0x1bd42a785b10ac2 0xc4433285e91182) (w 0xa54298882d0042 0xfd411087cd15ca 0x26420a83ad0216 0xb6010879b070e))) (q (q (w 0x177c3e3842d0fa9 0x54c0bc81550f52 0x52c0f48af508aa 0x1e1401287bf12c6) (w 0x14085879b005a 0x26420a83ad000e 0x1f42011c023070e 0x18c413b85370a82)) (q (w 0x92423887a906f2 0x16c42da8363124e 0xb1c16280610462 0x14c43df86c70a26) (w 0x19cc33288c10d96 0xfd411087cd003e 0xde438881b10042 0x144c5b38061124e)))) (q (q (q (w 0x20f41d883bb0d8e 0x7a410287cd0a62 0x1df41fa82210216 0x1efc097876910e6) (w 0x8410f800b0282 0x5940308a10804b 0x884085867710ce 0x4dc3be800707ea)) (q (w 0x8c005402d8042 0x59c3be4037843e 0xfd411080610136 0x289c188871c807f) (w 0x1ea412683f50442 0x2c01682451562 0x844848b9f0132 0x2e4419b87688097))) (q (q (w 0x1f1c3df84950a26 0x128425584af1262 0x88407087550212 0x8405f80c907ea) (w 0x197c433803e814b 0xa2451d80a5059e 0xfd41108a27061e 0x26c3be80611512)) (q (w 0x2c01681d90362 0x12c5cf89090132 0x6bc1128a7a807f 0xfc0168a27140a) (w 0x2d5c04c800a805b 0xc340d78225120e 0xfe016803f140a 0xb601f802d006d)))))) (q (q (q (q (q (w 0x843e68abf0f7d 0xc3400389aa806f 0x2b02025ca81007f 0x171c3e8838d0fb6) (w 0x199446085b10506 0x14c41da854f0512 0x29601085e90dea 0x1df403080eb1759)) (q (w 0x13544a3838d0d92 0xcdc2ec87a90ed2 0x158405287d51352 0xa6c3da83b50a9e) (w 0x12c188803f0016 0x17a437a86770d6a 0x230429885b10b6e 0x84144802d0cca))) (q (q (w 0x29446a87be814b 0xfc00580c90f9a 0x174c3ea40a5805a 0x158461384d50bae) (w 0x1c540528a95162a 0xfc005802d003e 0x296010804b0622 0x2352059c5d7184d)) (q (w 0x1efc38b85d3162e 0x1f54402802f0d7a 0xcb419787c717d6 0x26e43d48181030a) (w 0x12c18880a5068e 0xfc016800b0192 0xfe1878a210042 0x844c4404b840a)))) (q (q (q (w 0x1df41aa804b0216 0x184062800b012a 0x1ea2052c04b00a2 0xa1c53c80bf89f2) (w 0x1df445d8995049a 0x12c085802d00c2 0x81405283090622 0x25443940c38042)) (q (w 0x2c0a08a9481a3 0xb402880c3010a 0x21602580d1040a 0x14413c8b291529) (w 0x2140258205005a 0x93413b80be8187 0x21406188bb132a 0xc44085802d00c2))) (q (q (w 0x1df410280a50612 0x26e4010804b01a2 0x1efa042c04b01a2 0x1f1c3b4870301d2) (w 0x1f340308ad102ee 0x2c6c4dc822107ea 0x224068800b0e82 0x2144dc8095011e)) (q (w 0x105c2128b96814b 0x1f343df80370dc2 0x32446a80bf8042 0x30e0f487b50616) (w 0x30c18083c3017d 0x29403081e9047e 0x21404d87b501a2 0x1d0404780950016))))) (q (q (q (q (w 0x23e068803f0112 0x214004814101d1 0x30e07082da817f 0x2fc03f87411006) (w 0x294047877d0f6a 0x20244bc40d18042 0x135434e88670a32 0x108c38d85e90cee)) (q (w 0x18406887c7024f 0x1d043da877d014a 0x8404780bf00fe 0x49e010812681a3) (w 0x17dc26a832106c1 0xee43ea84cf0252 0x20f446c800d075a 0x14c40f482030016))) (q (q (w 0x25e408580b5007e 0x19cc38a88670f8e 0x7c33b8803024e 0x2943e6806105d6) (w 0x12cc04287b50efa 0x23c05f807f0e82 0x3601080d10f52 0x28ac3b4818b0371)) (q (w 0x200c21188670f8e 0x843df80370cee 0x23c3be80a500c2 0x2d600680850f6a) (w 0x18c449b846d0929 0x5c09185f708b6 0x1a74433840302ca 0x19dc311841d0832)))) (q (q (q (w 0x29403080370bd2 0x1efc1da808f0efa 0x1ed404287cd001a 0x2d43a0807f0162) (w 0x63c3b440178042 0x19dc4338a2b006f 0x843e387410f7e 0x18400680b5002e)) (q (w 0x36047877d014a 0x34c344810d0ed1 0x11c43e880cb0a82 0x16d42d885a908ae) (w 0x14f429b82c70a7e 0x2c03083790812 0x1d5406c80930132 0xc4425a401781c2))) (q (q (w 0x1f543fc830b0f52 0x23c203fc0210ac6 0x1f44400843708c6 0x8fc00b840d00fe) (w 0x1d54012808d0e82 0x199446086cb01c2 0x19dc433801f0ce6 0x15441ed8561075a)) (q (w 0x14c441e85e90dea 0x24c04c800b014a 0x2143e6808f0efa 0x84006802d03d2) (w 0x1efc25b8164802f 0xa2406485b509a6 0x230443383ad002e 0x14c43328677107a))))))))) (q (q (q (q (q (q (q (q (w 0x2943e68061004a 0xb40f4808f0efa 0x3404980990016 0x1df43118021010a) (w 0x8403080a5011e 0x187438a898c801b 0x5e010801f0e46 0x9601080791311)) (q (w 0x27fa03fc02109bd 0x2160e6829505a6 0x6043da80790ef9 0x841b140a59802) (w 0x2d6010835c8163 0x166205fc0210a45 0x842e940d18042 0x436010852481a7))) (q (q (w 0x166a093c02106bd 0x8431141298042 0x4c60108494825f 0x18f200fc021003d) (w 0x84332414b8042 0x556010867482a7 0x17a20b0c0210ced 0x8435741698042)) (q (w 0x5b601086c682d7 0x1aaa0d9c0210a2d 0x8437c41bd8042 0x75e01087108397) (w 0x1c6a0ecc0210e31 0x8439141dd8042 0x8a6010854c844f 0x1c72128c0210f59)))) (q (q (q (w 0x843f8427b8042 0xa1e01087f2850b 0x87214ec0210fe9 0x8428e421d8042) (w 0xabe01085cc854f 0x98a163c0210ffd 0x8440242638042 0xb6e010882c8597)) (q (w 0x11da174c0211071 0x8442042f18042 0xcee01087288647 0x57a1a3c021109d) (w 0x84256415f8042 0xd7601085c086ab 0x52066c0210199 0x8417e40158042))) (q (q (w 0xc96010832485fb 0x261a1afc02113a1 0x841a443618042 0xd8e010883c8693) (w 0x1bea1b5c0210919 0x842c943718042 0xe6601086a0871b 0x201a1cdc02115a5)) (q (w 0x8453243a38042 0xea601086c8874f 0xd421d8c0211239 0x8446b43518042) (w 0xf0e010865a876f 0x2b0a12bc02104ad 0x8403443db8042 0xfce0108a3680d3))))) (q (q (q (q (w 0x24d21fdc0210b1d 0x840a443ff8042 0x100e0108aca8293 0x53207dc02101f5) (w 0x8408f414d8042 0x102601089f6823f 0xa4218ec0210639 0x841ee42918042)) (q (w 0x106e010846487bb 0x13da211c02108f9 0x85c2f940218042 0xf8c1cb8681034e) (w 0x1bcc42484030252 0x844459412984b2 0xb0c300831505ea 0x184c33d82d705a6))) (q (q (w 0x1efc0ee806885eb 0x1ee401787c887c7 0x109660187c68807 0x8c3e68ac90f69) (w 0x42c0b086b50f7e 0x10ae00289988047 0x1092216cc170f41 0x8c1aa876902fe)) (q (w 0x19cc37a87cd085a 0x934215801f02d2 0x92c124880b03d2 0x4fc58d80950af2) (w 0x30543da40239556 0x5a437a824b8f7e 0x127c15f8468885b 0x6bc3e58235122a)))) (q (q (q (w 0xc0c2168b19113a 0xea40f481fd047a 0x7c339835d05fa 0x2eb416487a90512) (w 0x1c0bf818305ca 0xa40d880f50af2 0x54c41880230382 0x2aac09f842b1636)) (q (w 0xafe5ea8ac8846b 0xd7454687a30f3e 0x424241846885cb 0x5ec1cd84a1093e) (w 0xd761688bad0f8e 0xb96123824d05c9 0x42c17281e90495 0x58435a801f0ce6))) (q (q (w 0x8d41ae81690dea 0x254014801b0856 0x4fc00380f50af2 0x1f340118b1b1556) (w 0x24140568434846b 0x216454a8b151432 0x8c01481c1046a 0x254555813f000a)) (q (w 0x11fc1f8849e8047 0x6bc55e82b70c16 0x7045558277119a 0x8c07a80290656) (w 0x1c3c45883e2815b 0x4fc085836d06ce 0xcac2bc89950606 0x6040568a1d000e)))))) (q (q (q (q (q (w 0x614555813f0856 0xbc3df41c18046 0xba435d86ad0106 0x179c45883e30806) (w 0xda411e830909da 0x42c0568a1d0382 0x2aac09f842b0302 0x15e4011818502fa)) (q (w 0xe41b98468815b 0xe6003802b093e 0x1aec3df8a550f99 0xf8c11087c7021a) (w 0x10943b441c1943a 0x77c01c83790382 0x2b412481a304de 0x4fc08585790856))) (q (q (w 0x6040be81851556 0xe604a80f50046 0xc241ea84ed0431 0x81442c836904ee) (w 0x25401181810072 0x6a446440239556 0x25604d84508073 0x5c2056cb37136d)) (q (w 0x582047c08f022a 0xbe01784e10952 0x23c09b80231505 0x23e16c83a88047) (w 0x138418d822905f5 0xffc3cf41158236 0x70630d82fc8347 0x1ec40efc4b102d1)))) (q (q (q (w 0x75c3cb42198442 0x8a65ed87968443 0x6211ac70916d5 0x2f6c3d240198b16) (w 0x9be14a83b08497 0xade0c2817f1759 0x103a172c4db03b9 0x1acc338858507d2)) (q (w 0x23412484451682 0x30606082f685f7 0x8964e782251395 0x2daa18dc06b0539) (w 0x182438486d70582 0xb0616982d70c72 0x1efa195c31705b5 0x2d21aec7690236))) (q (q (w 0x23e418882d704a6 0xa2414682970612 0x117447c40b583d2 0xb242da82d305ae) (w 0x7c41be879b016a 0x14c40dd8aff0a7a 0x1b2c0a586610cf6 0x5a437a81531182)) (q (w 0x1bcc26a83c2816b 0x112a1b3c16903ba 0x2b740d7436984ee 0xec626a82ca86fb) (w 0x1eaa1e1cb910f8d 0x5521eac89b109a 0x1e321f1c6cd0e2e 0x158c0ef44038046))))) (q (q (q (q (w 0x10c413380d08857 0xc6e12d831a885b 0x10d63cc83f30f1d 0xf561ea889b0f1d) (w 0x10de39d8bbd0219 0x114623088550825 0x1e543e2825b1611 0x77432987c30e76)) (q (w 0x26ec22744538296 0x11560dd8286889f 0x1ebc39d806d13c1 0x1d8c08883b688b3) (w 0x1de21dbc18d0326 0x26e43bf87e301fe 0x108a22ec76f0ef6 0x1fdc397845d003e))) (q (q (w 0x93413b82750ef6 0x108e3bb876f1372 0x2b1222ec2c505f9 0xe861b984f50742) (w 0x592217c317085d 0xbf2091c0730246 0x22f42da446584ce 0x45c5ad44698a6e)) (q (w 0x236a08bc83f078e 0x28540a24477878e 0x11844674145899e 0x28140d7447d86ee) (w 0x11fe102890d1526 0x7fa1a6c34d0b29 0x12ec3e841ff8352 0x120e4f8801f0ce6)))) (q (q (q (w 0x9640b488491495 0x123e0ca8bac891b 0x11d4094449586b2 0x1f1c4c584210a2a) (w 0x1bc3a082d7092a 0x5a41f982a5091a 0x1ed42418161105e 0x11c5b3412986b2)) (q (w 0x4a43e843f3804a 0x26e40118aa08253 0x264446540239552 0x12561048850891b) (w 0x116a24bc9a110ad 0x219c20e812316ce 0x8c0b081cb0262 0x116c1c783dc8953))) (q (q (w 0x25b21c7c0230a3e 0x9cc2d3448d891a 0xecc5c682868957 0xece01181691092) (w 0x1f2a047c023011d 0x8c00f44ad8a62 0x4c60118130803f 0xc92258c1e906bd)) (q (w 0xc1c11d44b585b2 0x52c1d486530622 0x6540dc43078046 0x48c0318432896f) (w 0x116c33e8b670d46 0x8e2219c02309ae 0x8c11b42398046 0x8ee011823a846f))))))) (q (q (q (q (q (q (w 0x22ca058c0230161 0x8c0b1445b8046 0x59e011816682c7 0xb320b2c02302c9) (w 0x8c09342cd8046 0xb2601182c8824f 0x4ba167c023059d 0x8c324412f8046)) (q (w 0x131e011893a8983 0x54a0a5c0230295 0x8c0aa41538046 0x586011816082ab) (w 0x5b20b4c02302d1 0x8c4bc416d8046 0x72e01181ca89a3 0x7620ebc02303ad))) (q (q (w 0x8c0ee41d98046 0x135e0118b5483bb 0x9ea26cc0231689 0x8c143427b8046) (w 0xabe01182ae850f 0xd5226dc0230bdd 0x8c06643558046 0x111e0118446819b)) (q (w 0xbf226fc02310d9 0x8c01842fd8046 0x138601186568063 0xd8a276c0230b9d) (w 0x8c1b543638046 0x13de011899686d7 0xe6a1ccc0230731 0x8c4c5439b8046)))) (q (q (q (w 0xe8e01183a289f3 0xd421d4c0230751 0x8c57043518046 0x95e01182568a07) (w 0xfea034c02300d1 0x8c1ff43fb8046 0xd3e011834e87ff 0x2ae20a4c0230291)) (q (w 0x8c03f45058046 0x536011814c80ff 0x54208fc023023d 0x8c20441518046) (w 0x5e01180168813 0xa42010c0230041 0x8c01242918046 0xbd601182f4804b))) (q (q (w 0x100218ec0230639 0x8c20d44018046 0xf7601183dc8837 0x11520e0c0230381) (w 0x8c05a44558046 0x68e01181a2816b 0x114a215c0230855 0x8c1b344538046)) (q (w 0xb9601182e486cf 0x77a1f1c02307c5 0x8c11041df8046 0x10d601184348443) (w 0x11721dbc023076d 0x8c091445d8046 0x119601184648247 0x4a21f9c02307e5))))) (q (q (q (q (w 0x198416640238046 0xea2094c1bb0296 0x56c3c9450d8fd2 0x145e59c8aba8a27) (w 0x17f228cca910be1 0xcbc1a5451d865e 0xc8e0ad83228697 0xb1a066c2eb0199)) (q (w 0x208451e42c78222 0xf24002821f118a 0x40c48040058126 0x24e1e4863f123e) (w 0x103420b89af08a5 0x14c04080091002 0x133c26a882108c2 0x1e3453580930792))) (q (q (w 0xf242698499000a 0xe601c83408103 0x1ddc3ac84f70efd 0x1cf40dd81d68127) (w 0x5844338093069e 0x105c3478461119e 0x15bc3ee841106f2 0x42c1e48b5d082a)) (q (w 0x20409e80510266 0xd06002878d1042 0x181c2a0863b03ad 0x9bc3cc82290376) (w 0x1a4447f87ce8793 0xf243cb8765052a 0x1b2c0b2800f01ca 0x54c0b688670c26)))) (q (q (q (w 0xec1fa81610296 0x1e3402881330216 0x50c4108341000a 0x9bc3b7403b8102) (w 0xa5c16740518ef2 0x208401d80508267 0x50c08580050f1a 0x2a002c081027a)) (q (w 0x7da01dc00516b2 0xed457f854f042e 0x2ba43fe816880a3 0x4f627a88ca8103) (w 0x5b20fbc3b913d5 0xb0210bc2270586 0x14c418a87fd1182 0x9ec0b4815305fa))) (q (q (w 0x532161c7cb0de2 0xa440ef414d8842 0x81e10383cc8523 0xb221a0c397094d) (w 0xdb412282d10362 0x244417f831103d2 0xe5e14a865f0cd6 0x7744be814f04f5)) (q (w 0x5920a7c8150262 0x117411882c50a1a 0xeba118c16110ce 0x49a162c16500ee) (w 0xebe2de82dd0556 0x5b40b284330589 0x219c20c841d0842 0x1a32162c1610d6a)))))) (q (q (q (q (q (w 0x6c416743b98bf6 0xf3630a878c8793 0x104220cc3d505b5 0x1694115441d8872) (w 0x118c4904433849a 0x2ec3ea445381e6 0x1176046878c8177 0x1e32286c10b06bd)) (q (w 0x14c41b1451f84f2 0x148e16c82cc8a43 0x5612c80150295 0x27f2292c4570731) (w 0x3014167452980ee 0x52c097866100c2 0x4400981d68a57 0x7f60fe878c8027))) (q (q (w 0x1e32296c5010ec5 0x9ac0ff447f88fe 0x9ae507878c83ff 0x212299c7ed0f71) (w 0x50c01f408586b6 0x19229dc00b0406 0x21407b406584da 0x20ec00f86730de2)) (q (w 0x99c3a0426d82aa 0xa24164445b88b6 0x8ec52282388a7b 0x7741fb84bc8a9b) (w 0x12a45b3838e87ef 0x58443381230f9a 0x219c0b2816d07ee 0x12dc25c438f82c2)))) (q (q (q (w 0x1f5418c891087ef 0x253c3e344a98f52 0x9945b38600896f 0xd1c18a83130086) (w 0x89c0b584e106a2 0x89e09287d1052a 0xddc10a8481145d 0x85627e844b07da)) (q (w 0x1d040d78bc707fd 0x33a1ffc7b50f8e 0x29d40fc448196ce 0x1cc03b80308aab) (w 0x1384097825f04ca 0x51431a8c1c8ae7 0xf1c27a8a25099e 0xa542174145800a))) (q (q (w 0xc922bcc79b0ed2 0x19cc0888317042e 0x39c0b34217803e 0x4bc294816c82cf) (w 0x39c07286068a53 0x1e400a45298a52 0x15f63da87d1002b 0x1f422c5c2170ed1)) (q (w 0x1a43dc40bb8176 0xb1e18b82c680d3 0x131457382bb067d 0x8542258817089a) (w 0xaee58685711702 0xaec139827907fd 0x81c11283c502b6 0x15c42ac848d163a))))) (q (q (q (q (w 0x21c42db841a840f 0x7a43cd82070a02 0x15e2103c851091a 0xe3a13cc14b0c26) (w 0x1efc0b086b5024a 0xaee3cd87b50f8e 0x115c1c7c9510b69 0xf160a988c11272)) (q (w 0xa541e2850104f1 0x81c15d84fd0f36 0x137418b885e840f 0xdcc202891284f3) (w 0x135422b89b3093e 0x58c4b584bf01b2 0xbfc33588670d6a 0xeb442881e9024a))) (q (q (w 0x209c4dd8571090e 0xf1c3cd87bf052a 0x11f20b1c207104e 0x253215dc3ad13ca) (w 0x3c1b1854f023e 0xd021e2c34706a2 0x72c235853706ca 0x105420b868f06f2)) (q (w 0xf141d683bb0822 0x18400786cb0c9a 0x14c40a98813055e 0x1f340928351068e) (w 0x17142c4815b0f7e 0x1f1c3cd8163040e 0x44453784ce855f 0xa4c1d443418216)))) (q (q (q (w 0x15842bc82c10a02 0xaec1b1854f03de 0x1b2c46086130c9a 0x14c40a9814b1026) (w 0x16242e2815b0f9a 0x58c3cd82af09fa 0x89c3da4163840e 0x203c0fc42078f7e)) (q (w 0x18142fb864505ea 0xb6c0728043062a 0x4941a8800f06be 0x56c3df87d10fca) (w 0x219c00f86730296 0x152c0b187c702c2 0x1cc0b241f98f36 0xc4c3008b6716be))) (q (q (w 0x97c13280e70752 0x15f42708573010a 0x219c3e8879b0f6a 0x89e0a5861302c2) (w 0xf1c2af83410961 0x58c2a5879b044e 0x81c3cd41f983f2 0x98c018420782c6)) (q (w 0xd7c0f781f500fa 0xd4407380e504de 0x1efc3e687e5024a 0x219c00f867302b6) (w 0x81c1fa879b02c2 0x1ada018c7c703f2 0x7dc1ec84ef0a52 0x14c428a8475042e)))))))) (q (q (q (q (q (q (w 0x1f343e887b509f2 0x17143cd801f0d76 0x7e40ad88130c9a 0x1f601884b302c6) (w 0x115c26483c10ff5 0x14042d885b50b6e 0x1f342bc8531052a 0x52c30981531182)) (q (w 0x58c0fc807d0f36 0x2802018c7c70062 0xb4c1a282a707e6 0x3dc378829504da) (w 0x1ed400f86730faa 0x1f62a580310f36 0x1efc5c88125002d 0x8b413640178faa))) (q (q (w 0x1f5418c80170232 0xc43e3854b0f36 0xc43ea401780fa 0x7bc2b4855080fb) (w 0xa3c0da83b282c7 0xf6c1288121023a 0x6d63e6878d074a 0x484300848104d1)) (q (w 0x6d411684a905a6 0x184c32681cd02c6 0x204c37883a910ce 0x1f340b085310296) (w 0x1e6c03e83190b12 0x1f60ad8031002e 0xc742b186f709c5 0x1bbc3e687d10d9a)))) (q (q (q (w 0x3dc0e6801f0e2a 0x19cc3ea83190de2 0xc43cd807d003e 0x1ed200bc7c7002e) (w 0x69429784b90336 0x1a7c3b48507031e 0x121c1d68161058e 0x21444c2855903d2)) (q (w 0x2e1c1b140318ae2 0x1c2c5b582ed0aa2 0xc4c18a86090dd6 0x1efa03ec1531182) (w 0xd8408581250af6 0x16c422b8299051e 0x58e0a988c103b2 0x66e0f7821b0aa1))) (q (q (w 0x1b5c51a833516e9 0xaa40cd8609036a 0x1f413d824d02c6 0x1f34298858915fa) (w 0x1f5401881530d96 0x72404041d98f36 0xea417e807d039e 0x19340ec807d8a62)) (q (w 0x162401887cd1026 0x1f543cd801702b6 0x34420b891a8063 0x141c2ef85610aee) (w 0xc4418b835b0ed2 0x206404240818f36 0x1bbc3cd808104f6 0x152c0a58613003e))))) (q (q (q (q (w 0xc9401b87408103 0x19cc3cd808108ca 0x1143024037803e 0x5b40b28363001e) (w 0x2dac14c82ef05da 0xc5430481a70e16 0x23040b088670626 0xd043df404582a6)) (q (w 0xd8449f80dd075a 0xebc14c85ad08f2 0x654385875516d6 0x99c154874113b2) (w 0x2bf4022827b02c6 0x1ad400f86730faa 0x54c46086cb02c2 0x99402240818a62))) (q (q (w 0x14c404083a905fa 0x204c32680370f9a 0x1e6c3ea80310fa2 0x592018c01702b6) (w 0x36c07d860500c6 0x180413480cf01be 0x1f7c49c4037834e 0x1552022c4fd09ea)) (q (w 0x844021800f0532 0x193c221842f045e 0x184c0b08867058e 0x272c19f40638296) (w 0xe8409e861f122e 0x95c12e80368103 0x1d540de818f0e82 0x73403187690316)))) (q (q (q (w 0x16243cd86f101ee 0x584433801f0ce6 0x18e2a580170062 0xde0e682dd006d) (w 0xdc3aa818b0b15 0x19340cd81b5045a 0x204c1d488670ce6 0x1bc40b081b30a62)) (q (w 0x56c3cd87cd0632 0x18c2c48031002e 0xde2a5826c802f 0x18e3e8879b0fde) (w 0x1a242a0838d0a6d 0x13b418e83d90b72 0x1f342b1853107c6 0x1ff437a81cd00c6))) (q (q (w 0x1e2c37883a90de6 0x5c3cd87d10632 0x87200bc7a90062 0xc608680bf0726) (w 0x1d8a031c68f0825 0x14b2067c57b181e 0x222c1bb40db89ea 0xe7448940dd8872)) (q (w 0x289206fc5711046 0x37c47a40f79086 0x5343e340df90ca 0x105c2b540fb8fa2) (w 0x53618f827a827b 0x110430786c30add 0x270c16287b282c7 0x99405841b58416)))))) (q (q (q (q (w 0x72653f87908163 0x59a058c2d70161 0x1354265407780ee 0x76627f84ce82cf) (w 0x14c403e819b0581 0x7e613687ce8337 0x17620cdc19b0585 0x16dc22b87fb139a)) (q (w 0xc8a103c5b10b6a 0xf43a2421b8322 0x624289403d8eae 0x89e2db8398843b) (w 0xa5413781bb1641 0x54c418825d83e2 0x26fa131c14b0ca6 0x9743e642658a02))) (q (q (w 0x52c32981531062 0x115c0b3425d8f1a 0xaac2a188f682cf 0x16d42d88469016e) (w 0x54c46086cb05f2 0x9a606c814b0c26 0x16d42d8847108bd 0x1aa4147c53104db)) (q (w 0x2304149c0e713fa 0xa5408e812502a6 0x15940f781de8533 0x181429885b11696) (w 0x4bc59582cf0022 0x54c46088310532 0x1f4414a811d0242 0x1a9c14740118f9a)))) (q (q (q (w 0xa541af81f50006 0xe0a988c10966 0x9a425083c30261 0xd7c298821303ea) (w 0x5b407382db052a 0x6d20f7c7c70f9a 0xb941d684170822 0x7bc3e987bd129e)) (q (w 0x39407380610006 0x1f34008816d02ca 0x58435a88670f8e 0x14541ef80188007) (w 0xeb426a854f03ba 0x28bc26984cd0716 0x16d42d8845708e2 0x7c35d82950a62))) (q (q (w 0x19340a988c10d96 0xb9a008c10b02aa 0x6b40d48ad50312 0x99426783e90b06) (w 0x56c0088a690a02 0x4609287bf0216 0x2d9c155870716d5 0xd7c29881f50b62)) (w 0x54c46082db052a 0xc2e2801102da 0xe12e87c70f9a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4169401059854355226653),(1,72544183262016678438330399),(2,14698537099),(6,12550791311),(9,7180771335),(10,508950192964624415),(11,12886425631),(14,534853572365972554773314044048),(15,413),(16,6862891436129814568982),(17,131955220291631),(18,43433863667738),(22,113812004266154),(23,4612167953620597448730),(24,7708187196958503680857185689763924),(27,1058414636271362094),(28,623994626214408963447481245852),(29,1058466873409659014),(30,623968933515043709097479495704),(31,102816082641050),(32,1139540462862049435),(34,9335137997465191145678),(37,129205167055002),(39,586846450401634976841080094856),(40,60149737269758787654810196241998233606),(42,119860794843279),(43,118761350283287),(44,65893947393870761792094364),(46,596758736424455115552935502029),(47,130302598029450),(49,1085484072321990798),(50,132503701938349),(52,70730425570698803507068954),(59,157235464626183),(62,109412361972116206779850808),(63,62129386946608),(64,626470506330017345475790192796),(65,856730678146176996341057290266),(66,94904587842258431837085742),(71,4362567705),(73,9298167906338033238046),(74,554660311501097625746096128143),(82,113262650056719),(86,7342856270845887787157877800394848),(88,175929444278313),(89,9335119974817928274067),(90,481935193209839663),(93,1135039063197696065),(94,72846414644858892733243558),(95,193520556802136),(96,777497073694125312279914463259),(97,123708010389527),(102,8043708236829399703574),(103,9335038905074483724316),(104,1657386792527724592),(105,1711436585126035516),(106,527418073891008798754985894024),(109,1139532216457232412),(110,954876934147416206),(111,1139543212648259791),(113,9297870661063897899023),(116,8634062628074497925258),(117,842260551761551502),(118,7748434236364347834515),(120,1058469622054510795),(123,9335065929974676054216),(125,72543814304626544778403854),(126,9335137998014946975950),(127,1135039063264813231),(128,6774587278111916776881606179225670),(129,1013431426891784399),(130,15771852939),(131,8080606234080313499791),(134,193520556802128),(138,940939013525403961419945697309),(139,9298240006267497734279),(140,1058466322848366766),(143,50032745373715),(145,1288079526508879883),(147,175926223011896),(148,3758481430),(151,2080555022),(152,6510313560),(153,170426852622355),(158,1058466873409658961),(162,626468692572326018811812069534),(164,1837521980388663321),(165,432),(166,68723839205421),(167,29319845619331283252650010),(168,563012082338488349),(169,420),(170,416),(175,3154460686),(176,428),(177,9298244509317771944078),(178,157232243359758),(179,986399379404070995),(180,424),(181,32438948806682),(182,2080587798),(183,132505983885488),(205,61484137923766493337638434450883223611),(209,7600923302829278887953),(210,1085491220020134095),(211,222104838832168),(217,3383355),(220,10200801303),(222,1441187618846318617),(224,10201079856),(225,4239536166933935209913535662506119),(228,8855364999164914704442),(229,6510280784),(233,113810124955694),(234,129204361617547),(235,7181221926),(236,9298240006267497693338),(238,6510313552),(239,7248633898),(240,76473450479729097831727248),(251,13355924648407215857675),(252,9298212913740897542190),(254,102815948431406),(255,129205569708205),(259,916152102484763147375018262578),(261,8855419053355559501905),(266,9335137998014543954074),(267,35738087579677),(268,1053955569750753322),(269,68009678281178245230747670),(270,8043649713130296303643),(271,113812004266123),(272,1053944572084174886),(274,16980517037),(275,16442343474),(276,13208922701350404833327),(277,1080969473349263407),(280,6899883960037789655063),(282,14759061659006066393138),(283,1360113478899417102),(284,1360113478899384334),(285,1360112928808026126),(289,788223404620783751),(293,13208922704648939765807),(296,481918149437308975),(299,35737282273297),(304,139104059891867),(305,58827831894047),(309,129206173786158),(310,13652112885101229391890),(311,58827831894042),(316,29319808766378283138105373),(317,4362567728),(321,13356005721448725045327),(322,436899197003194397),(323,26391433527334),(325,132506252378321),(328,4575274454475914690598),(329,7504756499722533010566191157272594),(334,3221610510),(346,139102986379445),(347,15100796985),(351,57493532858407334707833202927762669594),(352,916183832507333900055154729004),(356,170428060811302),(357,1585380328196546652),(358,170428060712982),(359,170427658059798),(365,4027015194),(369,1058466873409265803),(370,68725987041360),(372,12987642854858214735969),(376,14020088505352482938909),(377,1139543212715114672),(379,1414163272303001642),(381,623994626214472008344639209617),(382,4362534960),(383,1414162721943142426),(387,463043377573595013278347870222),(397,62125561339921),(403,471003302292031396619141248257605373231130),(405,35738087563290),(413,35737886384145),(420,1441231049958326319),(421,76473413397078220318564523),(422,7121235878423977738262),(423,1288055334031802385),(425,8634058125027579355278),(426,175932061524016),(427,7674737334260475486223),(430,119857236893723),(431,3959767066),(433,58830449360938),(435,76471679380615639786594384),(436,9335137998012799221935),(437,11806974655902626881592),(439,220457719136328),(440,436899195593678877),(446,1049437680969285774),(449,1085481323139809415),(455,203425355284530),(458,8892267506061763010702),(459,15791282218592226467866),(460,7785300018),(461,8043708243432174264408),(463,9298023790046486437952),(465,131955220553820),(467,886456349665575017098789642282),(468,4362567736),(472,1585388578694889569),(475,8265010619470997577759),(476,179771359182854),(479,1085497817961980074),(484,170435509895190),(485,76171219020335035117330584),(486,8633913987295756763182),(490,1135012671697158205),(491,15771197483),(492,1630361895557636173),(494,481935193277063238),(496,9335137990317962666160),(502,1139543212648112304),(504,132505983983792),(507,1013423167936585743),(509,4612194978517769265211),(510,113810125045895),(512,105563317305368),(513,12550660142),(516,53332421509149),(524,9298023806543119999002),(525,990912322329862186),(526,954876934013198478),(527,1085491220020060364),(529,67706967138865037586153502),(530,123159932805149),(531,1855545175393804336),(533,68727060914218),(534,13577312604388260847633),(537,8707800057076181770287),(538,8855301948767514066991),(539,106394770294026689950908432),(540,116562259992721),(541,1058448727440834699),(543,3547423),(547,10552519497145680912406),(548,9335137998014476845201),(549,1139543212648005808),(551,132506923409588),(552,8302021237500062253198),(553,65289853500016860775735430),(554,3221610538),(556,827011653689239581709925171231),(557,1441231053179592764),(558,113809185431598),(562,62126769504273),(569,1630414672786972770),(571,1139539913039536270),(573,128104917229738),(575,1058448727105191982),(577,1080969468047753263),(582,1139543212648251598),(583,123707944214585),(586,1139543212647997579),(587,9335043409777113260203),(595,400866551425204248),(597,1085495067505189033),(598,131957099724899),(602,1441187618846122009),(603,12766155774049124958234),(604,113259361591311),(605,1441214007528095791),(606,1558296054712582170),(608,68723839205405),(609,132504104607760),(611,1441220604597829661),(616,1288072926217846801),(619,747805852612901954708832616486),(620,6125438744705404038538038238920710),(621,62128917250127),(623,1288072926217814033),(624,355820108649988127),(627,129207314538635),(633,1288116365316784219),(635,68725986951197),(636,131956429406296),(637,121510733349021),(638,139104395944141),(639,1135039063265091786),(641,117276946628805965713367078),(642,1441257444076167228),(644,1139540462124204220),(645,79167991570447),(646,10402357290),(647,1085463728806281351),(649,981886983817388059),(650,1585329197751697487),(651,8633913992795529773191),(652,1058448728514732186),(653,12322934001327489499150),(654,76473450475217251531636910),(655,132503030603822),(656,7181254698),(657,1396151621163098134),(658,14160920626),(659,1585329197751664719),(661,70729023424457031121362966),(665,8265123232001669980187),(669,986391134476583046),(670,170436315250726),(678,747788327911460495553596801038),(681,3947832941196249202694),(682,32038231518424478720802822),(691,9298240005718076661856),(693,1058466873409667279),(694,37480722275694266527842348),(697,4169319980767008514070),(701,1139534415481421978),(703,842269349062525062),(704,1080994218401956027),(707,1135039063264690346),(720,981868287690530839),(744,981871590655615111),(757,14161445043),(761,166029477404714),(762,932341891634372743),(763,213856219643910),(764,76473192036149335736828076),(767,218254266155014),(768,213308745809960),(770,222652312666118),(771,224851335921670),(772,224853617901608),(775,9298244509316563935374),(777,3547451),(778,8633913992245169733770),(779,3186959),(781,10201079865),(796,220455571390504),(800,3186987),(806,3416427),(809,3547439),(810,986399382491603098),(816,3547447),(822,196819158614063),(829,3547457),(831,196828219367522),(833,1139526716819398811),(834,130307833077937),(837,986402131606364295),(839,132505379938511),(841,1080943079768596527),(843,111611974221965),(845,7600810746377189580938),(846,3481935),(847,3514703),(850,1135036313412165786),(856,1288079523287638041),(857,1085497266461343889),(858,3514715),(865,9298244509316631060680),(869,3449191),(870,14020088508102268911676),(886,9298244509316631068872),(890,3481963),(902,11585118278274758623261),(903,9335133493863080468652),(905,8633923006042299809964),(914,1053958323832209555),(934,981890282084319289),(944,869297543829495962),(949,708177872841365309530366246959),(960,986399379740115086),(963,8892384605702140330191),(964,5132043903511762050329466895646862),(1003,8855446057364291846193),(1004,12322934001327489499206),(1005,132503232192687),(1011,6420237140058287759494),(1020,1139516821147631770),(1021,9335151511563212128460),(1022,3481959),(1030,1585329197751697425),(1031,1441214007528063023),(1035,72846488503903778604712080),(1036,62126769537071),(1037,8634058125577939419334),(1039,139104596893867),(1042,7490080713748104462364),(1043,139104396075210),(1044,65893541569970098078474267),(1045,106115288629401),(1047,3514721),(1048,3449143),(1049,113813010628743),(1050,846779546095444138),(1051,34156102444244244965580829),(1055,9298240006267497734348),(1057,139103322218696),(1058,1139531116141191322),(1060,3481903),(1061,11142342363015744405542),(1064,139104396075178),(1065,113813010702478),(1067,139104060408020),(1075,3514655),(1077,932341891634380959),(1079,932332543839166598),(1081,102815008776326),(1083,113813212414094),(1084,932341340804694166),(1085,1085473625686343855),(1086,72543814250580058970390670),(1088,1837521980254421017),(1095,12765583798203610259485),(1105,128653464461342),(1106,128657893646432),(1107,936862535235526801),(1108,747778050492341194612722188326),(1110,132505715417264),(1111,28724166703),(1112,1135030266030686301),(1114,8080525187430506422427),(1115,1080987070167130256),(1117,927828394523099279),(1119,103366643843242),(1120,3449203),(1121,132502963200105),(1122,986402131404865678),(1123,9298244509318241452204),(1126,9298244509314483323048),(1128,114363101986951),(1130,8634062630277010899082),(1134,139102986330258),(1135,10671546506),(1138,120410080764051),(1139,102816753819802),(1140,936862535503962271),(1142,8892344070006086434985),(1143,8633918497494601515146),(1144,945868085222645907),(1145,129207717552345),(1146,1058466322915647686),(1147,1918659564040838266886),(1148,32340684347767820887670790),(1149,990912328639144083),(1153,139104060407989),(1156,96218677321870),(1157,76171219020335034714685615),(1159,1080969475833340048),(1162,15101272268),(1167,123709890977992),(1169,6936818032266620067982),(1170,128655746162752),(1171,8634058125027579117706),(1172,111225787599529899735916561),(1173,932356186829086879),(1174,995414278193504406),(1176,120410617782426),(1177,1053937981860438159),(1182,1135037413930541228),(1185,13356005721448725102666),(1188,9298244509318241820880),(1191,12765709902292852490266),(1192,1917027),(1193,1139540460647653546),(1194,936862535235395729),(1195,13577312604388730871887),(1196,932332544376094859),(1197,1139543212647997615),(1198,995415378242396298),(1200,114363102478471),(1202,8892389113150192607367),(1204,130307229155533),(1207,103366643884202),(1208,111225787599529898595065903),(1211,869297544366366874),(1218,139104395993293),(1225,106115489988665),(1229,132506990485703),(1230,132506990485680),(1231,1085495067505336465),(1233,132506923524301),(1234,198465338834984),(1235,70729023424475179238113414),(1236,1139516821147566234),(1237,12685041810),(1239,102815746965650),(1249,8855419042361449373723),(1250,196828218310694),(1252,770184260119650354),(1253,139104395591853),(1254,130306826453197),(1255,139104395690157),(1258,203418040549429),(1259,114363102224523),(1261,1139516821147631786),(1262,113808983597131),(1263,1932094823784333338),(1265,9298244509318241714379),(1267,139100771688618),(1268,8634062628076712738963),(1270,9335133493863080427692),(1274,106115490054193),(1276,134704805863570),(1277,87421510377614),(1278,1842004685268148230),(1281,1819489987075645487),(1282,102816485294234),(1284,1139531114798727325),(1285,792729753027223687),(1286,1058449279075868826),(1289,8265069173412978876431),(1291,120411087610010),(1293,8265006121920630620221),(1294,1080987069696835665),(1295,1058465773025312906),(1296,102816082509963),(1298,1013430876934668495),(1299,103366643761299),(1300,5756032738067560767504),(1305,16443138194),(1308,9298023808193931870364),(1309,98416425255046),(1311,139102919499930),(1313,114363102257291),(1315,869297543829471378),(1316,1135039063399309484),(1318,132506923262125),(1319,203417436643410),(1320,164380478373928),(1321,72543814313632103021019278),(1323,8855364983772758269967),(1324,170428262187046),(1326,9298240006265349947546),(1327,15772262570),(1328,927828394320977935),(1331,7600896314770914394139),(1337,7600923336362504347663),(1339,8855365002463449587776),(1340,106114953126063),(1346,986399381686542483),(1347,102816753819818),(1349,8634058125026035843231),(1351,139103993028781),(1354,8670951612624504479882),(1356,1135026963334570077),(1358,1085495068646342832),(1359,1139543212648366256),(1366,9335151511563211866284),(1367,1139513522210095274),(1371,96768768532615),(1373,8633913992795529773222),(1374,1139516821147680944),(1378,1085491220020134100),(1380,12765628834750780792858),(1382,13355929156955920621615),(1383,1058466322915647630),(1388,132504104632497),(1389,8892344068353730928655),(1390,128104850071694),(1391,8634058125027780444298),(1393,9335137989217175961781),(1394,128657693171867),(1397,1058466322848104590),(1399,9298086833846011830353),(1400,7600761199081552486428),(1402,130305752514731),(1403,96768767614991),(1406,196819158507561),(1408,117111814414470),(1409,128655343509562),(1410,106115557187752),(1412,1360145915297792047),(1415,14905446625006609326090),(1416,1135039063264829610),(1418,129758144192687),(1420,8633940996796946661425),(1422,1139543212647989422),(1423,139104060145844),(1426,120410617364555),(1428,8080516174183870578843),(1429,170428262187030),(1430,1139513522210095258),(1434,14020088509750865256508),(1440,1085495067438088337),(1443,130304208887976),(1446,10268893322),(1449,792729753027199111),(1456,8744815151213861757070),(1463,9335137971074227364009),(1465,196828219367462),(1467,1085495067438227601),(1470,1823983689688825871),(1472,1139543212648169648),(1473,1085495068646301872),(1476,15054155514392820908070),(1482,76169411027718040785748122),(1484,6493907013966452818001),(1485,932341891634348167),(1486,96768164479022),(1494,12886147129),(1498,79169199677487),(1500,7600923328665922953231),(1502,9298140877039728304144),(1510,9298240005716868702286),(1515,104576031436796394391986205),(1517,196819762872367),(1518,139104395731117),(1520,9335151511563211907253),(1522,6862891436128740794384),(1525,138548934877277),(1526,9298086840441269624910),(1527,9298239962829606887517),(1532,8892384605701536342214),(1534,76171181775491893016797263),(1537,119853277749277),(1540,9298240006267497734291),(1541,9335038906177552965786),(1544,132502963683437),(1546,1630361895087759402),(1548,109416420733248417730920490),(1552,96768768434215),(1554,128106930692230),(1555,120960977428627),(1560,91268994965550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x462ee8457044d 0x135420d85cb0fa9 0xa540f482f70746 0x7fc2c3814b0c26) (w 0xc08581d9078e 0x1d5200cc1250f7e 0x44407087690312 0x287419c83668313)) (q (w 0x2bac124827514f2 0xb3c03082d10362 0x20c40c4812f1656 0x1f4414a810b02a6) (w 0x16820c4c0030032 0xad459581af05c2 0x20341b384d505a2 0xcf40c687390862))) (q (q (w 0x7fc0c489c30a26 0x20c400f86bb024a 0x66001801902a6 0xeb41e3818d08b1) (w 0x1d8c3e2810b03b2 0xcf400841898222 0xa540c480db019e 0x1a7c08887630216)) (q (w 0xc00c853302c2 0x10c10985548023 0x3c16d835f01ca 0x5b400cc86702ca) (w 0xc116854b02c2 0x6ec16740118022 0x1ed429280fa819f 0x7ac0e688f70552)))) (q (q (q (w 0x6ec0af829d14b2 0x39c090811d02ba 0xa540018119019e 0x443c681531062) (w 0x36c01287b481b7 0x443c680030232 0x1ce40c985a081b7 0x270c0dd831b059e)) (q (w 0x54c418878d024a 0xef419340fb852a 0x1f443df842706e2 0x29643378695054a) (w 0x8cc11785f70bfe 0x394073807103d6 0x5b40b282db06be 0xd6406d80fb004a))) (q (q (w 0x7c3c680030a96 0x20c40b086b510ce 0x1cea001c01102a6 0x1e343e2831b076e) (w 0xa4a001c0110006 0x4608e8125052a 0x442958c21059d 0x9dc0a988311182)) (q (w 0x4600187cd052a 0x18412381e902d5 0x441cb886702ca 0x460018277052a) (w 0xe5206dc21d0b41 0x1e32046c445011a 0x463e6801104c6 0x91457a83b1099d))))) (q (q (q (q (w 0x3ee1688a590362 0x7a4123869b0489 0x3ec43d831105ee 0x139c10a86a5102e) (w 0x36c14a82771346 0x42c008800302b6 0x20c400f86bb024a 0x36e0a5861302a6)) (q (w 0x20c40978af7059d 0x64c01e40fb82a6 0x123201ec295031a 0x36c046803d042a) (w 0x4414a80fb01c2 0xf6085800304ee 0x152c1a68019072d 0xc13b822d0022))) (q (q (w 0x11bc0984011807a 0xaa41cc845f08da 0x29640f581cd034e 0x1aa40dd815f053a) (w 0x39c0ae89fd0c0a 0x4740908125052a 0x1e3200cc1531062 0x54c4188019019e)) (q (w 0xdb200cc2950f1a 0x8cc52c82d10986 0x20c4188834f02ca 0x54c1af82db10ce) (w 0x64001878d02c2 0xe3cd87c70022 0x39c07283b906fd 0xb3c03a85528023)))) (q (q (q (w 0x660a98831025e 0x11c1088605161d 0x39c0ae815f053a 0x12428d403d81ca) (w 0xa023c07302ca 0x64422340498186 0x4bc085806115d6 0x219c001804902da)) (q (w 0x664399407382c2 0x1e4402484df011b 0x5844338073019f 0x25a441f40db8006) (w 0x23cc1e38559028a 0x144a08ec00302b6 0x1240b680030322 0x1cb208ec11d0243))) (q (q (w 0x9d40c8875f09be 0x584433829501f6 0x1e3407dc16d0222 0x144a088c0030436) (w 0x3360b680cd031e 0x36c08e80490221 0x27413b8b82823b 0x15ac48f8199073a)) (q (w 0x144b28acf11ea 0x1b4046409d8882 0x65c3c881b9025e 0x4740ad8003013a) (w 0x1b4061811080db 0x56c001811d013a 0x23643d878c80db 0x1b400180c30199)))))) (q (q (q (q (q (w 0xa036c0db00e6 0x159423940738322 0x2bf41bc81a7082a 0x19c3028b030442) (w 0xb3415181990e66 0x43c03086150362 0x14ac0b6812f0172 0x52c33080050092)) (q (w 0x55432681530d96 0x33c03687970006 0x219c3cc80730eb6 0x14aa033c00302c2) (w 0x140368049052a 0x12407d409d80ce 0x19e04e80670006 0x1cc0cc80490041))) (q (q (w 0x19c010c78d0006 0xe54120847a8093 0x1b413b80bd1706 0x12401080030882) (w 0x299c26f8be48043 0x584433815b02da 0xc01081990186 0x772001c12100e6)) (q (w 0xc3be402189aa 0x19e0f4850c8093 0x1d9a036c24d08a9 0x72410587d3022a) (w 0x1ad454c81dd0a2a 0x52c3098161105e 0x11da039c01f0e2a 0x12404ec1190136)))) (q (q (q (w 0x1a94033855e8173 0xfbc4744067878e 0xf1c08c8559107e 0xd7a05cc0490172) (w 0x1efc08d888f07ae 0x1e6c0b086b50ed2 0x1c343df40bd82ee 0x2e405e40c38faa)) (q (w 0xbc205cc7c70092 0x207c10740bd89d6 0x33e53c886a819b 0x2b345ed858d1611) (w 0x2f8406680cf0f1a 0x194c29885b10b6e 0x54c46086cb0296 0xa5400281550c9a))) (q (q (w 0x2e43cd87cd0fa2 0x23a43c640cd8092 0x223c20b826f075a 0x1efc3b482850236) (w 0x33e0b086b50f36 0x5dc05c87cd019a 0x158c05e40cd8092 0x1da43cd87d10faa)) (q (w 0x1f34066801f0e2a 0x1f1c02481770172 0x14d416a8a588173 0x115c1cc85b50b7a) (w 0xdbc1bc8709093e 0x1d5446f84a50202 0xa1427487bf05c6 0x1ed43cd8769052a))))) (q (q (q (q (w 0x58434f85c50a96 0x54c460814b0cc2 0x12840ee847509aa 0x8e205eca1d0396) (w 0x1cb4037825b0376 0x2f2066c75f0ece 0x1240c0817702fa 0x5443ea40bd8172)) (q (w 0x36e5f68bef0ed2 0x28740bb80bd03ba 0x1f1c05c80490302 0x3ee2988206817b) (w 0x1f4414a88370f7e 0x5dc3cd87690f6a 0x13540a988c10f9a 0x60450e80bd03ba))) (q (q (w 0x77406d80b90092 0x1240c08a1d02ee 0x1f5205cc7c70172 0x113c04a40bd89ee) (w 0x2e041f68a9f06fa 0x2c741b482770672 0x1240c080b9044a 0x1da403380c2812b)) (q (w 0x19e0a58613052a 0x72c26a813d1161 0x2fe0b0882f017e 0x19c061cbeb0595) (w 0x6043cd8161105e 0x19e04a804902ee 0xd8a04ac27710d5 0x23042da8457164a)))) (q (q (q (w 0x42c29880db82a6 0x2543c681f104de 0xa541128005041e 0x5dc3e6879b019e) (w 0x25603380b90092 0xf2c01c860f0a91 0x230a04dc2770136 0x2c245ed81df049a)) (q (w 0x304417840cf83e2 0x1f543b4803909d6 0x52c3298b09049a 0x1e343cd801f0e2a) (w 0x5f405c87cd0136 0x19c04a804902ee 0x25606082da8073 0x7145b7887b0622))) (q (q (w 0xc13b8abb0a2e 0xa540a58613044a 0xe03380b90f36 0x1f3400180cf0f19) (w 0x54c365814b0ca6 0xe03380b90f36 0x19e0b0882f0185 0x1240c081770006)) (q (w 0x122001c7c70072 0x1e32001c003030a 0x8143c6403984ea 0x26604c878c8093) (w 0x1f9a04dc22d0141 0x9cc3c640a1845a 0x30613b878c8173 0x1e32067c22d0419))))))) (q (q (q (q (q (q (w 0x2243c641018406 0x28e11680a28113 0x1e32087c23f0f19 0x8f43c6411184e2) (w 0x46611681c2822b 0x1e3208dc92b0f19 0x8b4392411d9212 0x496521878c8243)) (q (w 0x1e32098ca210f19 0x90c3c6413d906a 0x57654a878c828b 0x1e320b5c8790f19) (w 0x2b743c64189956e 0x6465a9878c831f 0x24ca0d3cb290f19 0x8b458e41a9845a))) (q (q (w 0x70e273878c836b 0x1e320e2c22d11dd 0x28343c641c988f6 0x76628c878c839b) (w 0x1e320f5c22d0e25 0x256c3c641ef962a 0x7d6485878c83e3 0x1e320ffc22d13d1)) (q (w 0xd2c3c6420386d6 0x82e287878c840b 0x1e32106c8b50f19 0x1a2c3c6420f8f12) (w 0x8762fa878c8437 0x1e32110c7db0f19 0x8b40f042279416 0x8ce545878c83c3)))) (q (q (q (w 0x1e3210fc21f0f19 0x2e6c3c640ff81fe 0x8fe116851c847b 0x1e32120c3bf0f19) (w 0xfc3c6404b8096 0x36006878c807f 0x1e32016c02d0f19 0x8b42fc4243872a)) (q (w 0x91e2bf878c848b 0x1e32032c0650f19 0x7543c6424985f6 0x976211878c83ab) (w 0x1f5a131c4ab0f19 0x269c3c6422d845a 0x9a629d878c84cb 0x1df2137c8a70f19))) (q (q (w 0x30c2138c003002e 0x198452c82fd0362 0x5cc30d42738296 0x10b213ac1d304e6) (w 0x185c2ad807b0ac2 0x140c007804303d2 0x6ec14e85f3059e 0xfd413a8259101e)) (q (w 0x6cc3778673052a 0x1da40a586610ca6 0x1f1c3df87d10002 0x5c04e879b0f52) (w 0x1d02000c2710006 0xbf413982670112 0xc542a0856c8087 0x21413d807f01a2))))) (q (q (q (q (w 0x13e40ee84750086 0x1ed4210854b0046 0x6cc37787d10f8e 0x1e6c3d4814b0c26) (w 0x171413880030002 0x1d7426a80408003 0x19ac35a888f097a 0xa540b5810b05fe)) (q (w 0x1e3c3d188df0f42 0x10606f85710006 0x5ac13c82610ed1 0x1e6c3e388df0f7e) (w 0x7542b880df0082 0x21440f48827075a 0x1061388001036a 0x42c10a810f02e1))) (q (q (w 0x12343cd88df06be 0x21440ea81e90082 0x61388001036a 0x1f52020c31104f5) (w 0x1ea4000879b006e 0x5ec1a440378006 0x141400f86730632 0xc6401b801f0ce6)) (q (w 0x1e6c3d487c70faa 0x600182710002 0x43e882b70085 0x5c3be87a90f36) (w 0x5fc1aa40378006 0x1ea4000803704b2 0x1f4400180170efa 0xcaa01bc01f0ce6)))) (q (q (q (w 0x5e43b4808106ba 0xdc3d4879b0002 0xde00180170efa 0xc64047817f0801) (w 0x401b87d50f52 0xc00b877d0f36 0x45c27f803a8003 0xb943d04037878e)) (q (w 0x1cd201dc7ab14ee 0x1822021c39f0346 0x6f452c8315036e 0x19cc0a482d9011e) (w 0x1ee0a58661003e 0x5e43ab83d5011d 0x255203fc00302fe 0x60c0f04081888a))) (q (q (w 0x5c3b740858882 0x4e40b540898006 0xee01d87a2811f 0xc5c26280fb1049) (w 0x4b401482db0236 0x23c0b5800b0216 0xf340d882cf01b2 0xc25987a9000a)) (q (w 0x54c460814b0cc2 0x74c1fa82950002 0x42c24e816a811f 0x8cc0f4835306be) (w 0x23e00081d3011e 0x54c4608295040d 0x13541d187c6813b 0x23c3e68531013a)))))) (q (q (q (q (q (w 0x27600082710f36 0x2dc12f831311ed 0x2cac17e83a9037e 0x2c40a5866114b2) (w 0xf7205bc01f0ce6 0xb643df84a706f6 0x149c21081f7016e 0x11c400f86bb0f6a)) (q (w 0x54c46085b10b6a 0x55432683d9052a 0x1f1c1d187d10a62 0x5d450e40b78f9a) (w 0x1934365819a81bf 0x3ee0a988c102aa 0x23c04e80b70f51 0x1e6c13880010006))) (q (q (w 0x42c0968418813b 0x3641e440b78006 0x74c002816b079a 0xeb40b341178002) (w 0x24944a185150b6a 0x1eac3d3879f0f4a 0x230400f86bb0f46 0x46e0aa864d02a6)) (q (w 0x46c05dc0010175 0x2dc0a58661022e 0x274001829504e2 0x35a05bc79b0002) (w 0x22dc5298159121e 0x49402d804d173a 0xb3c13281b101e6 0x5cc0ba80d9004e)))) (q (q (q (w 0x42c18883d502d6 0x7a41a9835f05ee 0x198400181d30466 0x9c4000814b0c26) (w 0x2dc04e879b052a 0x1ec0b98756804f 0x7e43db87c100e6 0x5d4458404d8002)) (q (w 0x13449483fb177a 0x7e4138801f0dde 0xc05b80270076 0x1363cd8001013a) (w 0x1ef403980df05c9 0x9c402687d30f66 0x2dc013803b03f2 0x1e6c000809d0006))) (q (q (w 0x9c01d81f9015a 0xc3cd809d016e 0x9e00081550c9a 0x1d1c39982d908c9) (w 0x9c044817f0306 0xee3cc80030f1e 0x400180170ef1 0x6e2026c531011e)) (q (w 0x15cc3b28b19030e 0x1de43d8821709c2 0x400189250a62 0x1d4425a876480e7) (w 0x1cc0bf81790a62 0x81c492804d095a 0x7c339800309ea 0x9c00081531182))))) (q (q (q (q (w 0x1ea2026c03b052a 0x2ec3d440738006 0x9c2026c04d0006 0x1fa03dc03b011e) (w 0x1ea413882331392 0x9c000800300f6 0x9e01d8295009a 0x8d203dc0010f99)) (q (w 0x7c33980b10c72 0xa540a988c10a62 0x25203fc3150626 0xa54000814b0c26) (w 0x171403d807f0113 0x56c001803b0f52 0x3ec3e5407f84e2 0xc2e287a900fe))) (q (q (w 0x1e9201dc03b0002 0x1e9c3cf87a10506 0x13401380bb0f56 0xec00181550c9a) (w 0xa5c11a40278002 0x4c01dc8f90c72 0xb4c2a6884b0426 0x10d40dd85430976)) (q (w 0x8a43cb878f0f32 0x7c33980031606 0x2304365814b0ca6 0x136013800102a6) (w 0x92c584858d1599 0x1fe3d387a5124a 0x6ec584835b14b1 0x1ee03d829504a2)))) (q (q (q (w 0x194c001804d00fe 0x54c365814b0cc2 0x9c00081550c9a 0x1fc3c7404d8b8a) (w 0x1b2c0a586530006 0x40aa864d02a6 0x103c3c8407f804e 0xeb41fc841700c2)) (q (w 0x250c4b8854d06f2 0x1e643ce81bb0cda 0x7c3778b030f2e 0x54c365814b0ca6) (w 0x9c00081550c9a 0x1fc03d804d00fe 0x52c3298661004e 0x14c4160807c804f))) (q (q (w 0x162404483150f9a 0x1cc00180170b8a 0x23040aa864d0d96 0x9c000879b02a6) (w 0x9e4d285448003 0x1ea404483190fa9 0x400180170f36 0xde44e289e28003)) (q (w 0xe34780630822 0x5e45881dd0f8d 0x2026c9e30821 0x2cc513406385d6) (w 0x1240e181ef0016 0x23744ed40738002 0x1c4d784c50f52 0x1242af80ff00e6)))))))) (q (q (q (q (q (q (q (w 0xe4425340738002 0x145407c84e909ca 0x1da44ab87d909b6 0x1f443da8bad0f8e) (w 0x1aec377869d0406 0xd6400f81690ce6 0x28241d683c70002 0x7bc07f855f0ac2)) (q (w 0x1ce00080730092 0x1ee00083c704d5 0xd9c3d984d10e7d 0x454107825d143a) (w 0x2af4085810f0072 0x7f4102870f0ff2 0x4031832f0f8e 0x1f65198aac8073))) (q (q (w 0xe44f389db144e 0x1cf201cc001065e 0x103413783ad0a42 0x13540ee880d082e) (w 0x28fc2c08c0b10ae 0x400f86bb108a 0x1604262885680ff 0xe1c04c821b082a)) (q (w 0x2ab44f6800b0b7e 0x4040fe83030282 0x1fc3e340898002 0x1cc0f480890fa2) (w 0x135428a87b480ff 0x1aec0ef856110ae 0xe8a047ca3f003e 0x77c2b0885709aa)))) (q (q (q (w 0x2ab44f685bf03d2 0x7a43e8808f0606 0x1fc3e687c70002 0x1fe00081fd00e6) (w 0x6ba047c02d0001 0x13540a288dd155e 0x134428a82690e82 0x1ed43be810b0282)) (q (w 0x1aec00089e7007e 0x1f440a5843f003e 0x1fe03f808f0f8e 0x7a404ac42b0fa9) (w 0x1f4204ec7cd0fa2 0x77a04ac7cd012a 0x27401640ad8ace 0xb6000807f00e6))) (q (q (w 0x1f5409a81510ed1 0x27401f87b50f8e 0x1fc01687d10002 0x17ac46a402d80e6) (w 0x4502830f0262 0x1fe215877e80e7 0x2059c0ad0f85 0xca400040b78536)) (q (w 0x35e19980008177 0x206fc3310001 0x82400040fb8402 0x1260248000822f) (w 0x208dc1430001 0x4d400041258282 0x4d609f8000825b 0x209cc13b0001))))) (q (q (q (q (w 0x4ac000413b860a 0x4de09b80008257 0x209fc32d0001 0xc3400041418612) (w 0x51618580008287 0x20a4c3370001 0x18c0fd4151861e 0x56e0fe800082b3)) (q (w 0x2080c1010001 0xc040004167865e 0x5ce181800082d7 0x20c3c8730001) (w 0x484000419b91ce 0x68e47d80008243 0x20d8ca270001 0x291c00041b394ba))) (q (q (w 0x4c60988000836b 0x20dbc9a90001 0x4f400041bd957a 0x3ae0758000827b) (w 0x20aec15d0001 0x16400041bf950e 0x70e582800080b3 0x135a0e9ca850001)) (q (w 0x2cb400041d580c6 0x7de4ed800083c3 0x20d3c1a70001 0x71400041f9972a) (w 0x7ee4b78000838b 0x20fec8bf0001 0x76400041cd839a 0x8064a9800083b3)))) (q (q (q (w 0x2101c7610001 0x7ac000420792ee 0x7be0f7800083d7 0x20f8c1f10001) (w 0x7fc00041f583ea 0x816102800083ff 0x2104c43b0001 0x309c000420f8b02)) (q (w 0x8a65478000842f 0x2106c20d0001 0x26bc00042339246 0x9465268000846b) (w 0x212ec9e70001 0x87c000425f8ff2 0x3fe07f8000843f 0x211fc23f0001))) (q (q (w 0xfc000404b8096 0x9865028000807f 0x2006c00d0001 0x91c0004245848a) (w 0x1960328000848f 0x2132c4030001 0x11fc000426791ca 0x9ae24a800084d3)) (q (w 0x142137c3070001 0x8c4000405180c6 0xf6031803c8003 0x89a031c11d035d) (w 0x41c0c7411d8222 0x70c12488c7033a 0x1940608167040e 0x2e41f04107828a)))))) (q (q (q (q (q (w 0x19406b81af042e 0x10f42a38262831f 0x37c0d7821709f6 0x1ea20cec24700ca) (w 0x119c0768bad0752 0xc440ce81f90572 0x41c0a28247031e 0x3b6024802d048e)) (q (w 0x104c26684170041 0x872010c38708c2 0x841bb41078172 0x2641c188c50782) (w 0x3b601680ed0043 0xf4405c83e1099d 0x12406b84fd035e 0xf94361418f8202))) (q (q (w 0x7d42a3865506ee 0x118406f81af0172 0x63c080804911aa 0x10a06fc065028a) (w 0x10e126851f04f6 0xc440d780bb119a 0x474061419d8092 0x2c0c780df033a)) (q (w 0x235400f86bb08ce 0x1940a287c701da 0x37e0248101005a 0x24c250805702d9) (w 0x104c23084170396 0x26410d838706ee 0x1f1c01680990706 0x41c1c181af15c6)))) (q (q (q (w 0x15e01680650132 0x624456892d0569 0x24e1c280c1011a 0xad415e8109033d) (w 0x2e74496801b0bba 0x24c1c28189115a 0x494005817315c6 0x6e016812d0202)) (q (w 0x1de2076c51f0341 0x115c0b285b7149e 0x24b424f80610bba 0x3b40c488ad0036) (w 0x10fc57183850126 0x2c0a988c10296 0x5cc0968101024a 0x6e01680490216))) (q (q (w 0x1840b281df0ef1 0x6bc58f820b0ac2 0x7a401680650036 0x494005814b087e) (w 0x12408581730202 0x1840b2877c8037 0x10fc05c81910127 0x12e40b240ed8296)) (q (w 0x2334083c51f0efa 0xb4032801b01da 0x2c02b814b087e 0x5cc0968101024a) (w 0x6e06f80490216 0x127c20584050485 0x68c46a822107e2 0x28ec06480b703a6))))) (q (q (q (q (w 0x4ec080802d048e 0x84024801b02d6 0x86016801b0276 0x36e3e188a501b5) (w 0x115c0a988c1071d 0x7a406d802111aa 0x4ec14481010092 0x10c3d1401b8036)) (q (w 0x83412680c104f6 0x5040a88311025a 0xd0a010c1f100f6 0x68c055899f02ae) (w 0x8d413088bb0192 0x1cea06dc269039a 0x10fc3bb87af09a2 0x69c28f814b00ce))) (q (q (w 0x8406d810b025a 0x1940f781f10482 0x8603d801b005a 0x134c0e4840704c5) (w 0x32411081af00c6 0x8d4039826102a2 0x6c047406380ca 0x10c06b81ae80cf)) (q (w 0x19418887c700ce 0x69c05c80c1025a 0xb400d802100c6 0x58443381068087) (w 0x69c021800b00ae 0x42c096811b024a 0x8400d802d00c6 0x10e41f580ae8037)))) (q (q (q (w 0xd406a841d01ba 0xb445d6845d169a 0x1f440d7812708b6 0x4c40a281e10622) (w 0x860ad814b0cf6 0x5ac016c0b713d9 0x1ea40ad8021006b 0x12c0a5843f0072)) (q (w 0xa44934043848e 0x4c40218099047a 0x91a014c01b0096 0xe1c016c15b005a) (w 0x1ea413d8311028a 0x9340a5843f0072 0x12c014810f124e 0xa604781310036))) (q (q (w 0x1da43da8bd70f7d 0x1ad40a487c70efa 0x512021c7cd02c2 0x4c40ae8043005a) (w 0x1f2016c01b0052 0x5140ad802d000e 0xa4098815d0086 0x272014c03f0036)) (q (w 0xa6014802d81fe 0xfa021c3110285 0x44c0a740298052 0x15e1c389268097) (w 0x5243b484dd0095 0xde40eb404b8622 0x1f340b689270002 0xe43d4877d001a))))))) (q (q (q (q (q (q (w 0x10fc10f810b0036 0x124014813b0296 0x23c02481e9012a 0xe6082815c8003) (w 0x18e0d8807d0281 0x39c02380e500a1 0x1ed44a887bf02da 0x42c3e687d10efa)) (q (w 0x58434f814b087e 0x401c81690dea 0x63e3801b0052 0xa601c813102b9) (w 0x86201cc11f00a1 0x1240474047979a 0x77a028c01b0052 0xbcc09e856103d2))) (q (q (w 0x14406081670f9a 0x142420840018002 0xd8c0ef83ad0ac2 0x25443e68adf0096) (w 0x87c0f4800d0f52 0x6c3be808f0f7e 0x63e380510002 0x7a417289dd06c5)) (q (w 0x23c3ea89510f9a 0x14400087bf001a 0x1f32000c7c70036 0xe2025c56103be) (w 0xed4091807712a2 0x52c21f87b50f9a 0x6c3df81690dea 0x63be80510002)))) (q (q (q (w 0x14c4026867f0825 0x613280008037 0x247c1c0800d0825 0x91c00082170206) (w 0x1360dc812e8073 0x133201cc039007d 0xe1c20984510206 0xe600080390132)) (q (w 0x14602480e9048d 0x13c4524811111d9 0x85c0d7809f0af6 0x297c0f781d908ce) (w 0x1cc11a826104d2 0xe4000813100a2 0x13d424b84ce80a3 0x136030804c80cb))) (q (q (w 0x423080650139 0x4c411a804911aa 0x19e02880070072 0xeac08781150055) (w 0x247c49e8949133a 0x1264033828b158a 0x1940ad849b0922 0x4c402488d508c2)) (q (w 0xe40288007046a 0x3c4297402b8002 0x7245c140398bae 0x15401c80ff0442) (w 0x7342af81ef04c2 0xa6024802904d2 0x110404681e504c5 0x97c05b8205035e))))) (q (q (q (q (w 0x32a01cc15b02ce 0x1fec2ef848b02d6 0x124c5128375041e 0xd4c4218499093a) (w 0x20a2028c10115be 0x43c2e281450042 0x18401c877d02ca 0xa40b0886700a2)) (q (w 0xa401a802b0002 0x86000815b0056 0x107c40d83811085 0xd4a01cc441130a) (w 0x841238099070e 0x401580290072 0x116c24781268043 0x51412f83111832))) (q (q (w 0x5a437a801f0ce6 0x7a43e8803500a3 0x2eb41c488f0806b 0x23b4093837308c6) (w 0xc440d78c190172 0x7a40a281e104be 0x5a437a801f0ce6 0x56c1238035130a)) (q (w 0x23b202ac0010052 0x6bc110849f1602 0x15405b80c91476 0x91c01a8985122a) (w 0x4040ad80010052 0x14602887d0806b 0x14602889ab00f9 0x7840d7800d0415)))) (q (q (q (w 0x12c2ed405582b6 0x14402a89ab1466 0xa40108035000e 0x56c0f480010056) (w 0x1df435887be8043 0x12e03f8778806b 0x1da40cb80350ea9 0x146014809c806b)) (q (w 0x1563e0842b0f75 0xac000802100a1 0x169402e858480a3 0x1442208163021e) (w 0x56c000802b0052 0x30543e640518042 0x7a402387d100aa 0x23340ed8b9c80ab))) (q (q (w 0x36006805d918e 0x26ac14f82ad06d9 0x5a437a805480cb 0x30543ba40558052) (w 0x172033c7790ee6 0x1360608197009a 0x1da42608c150f81 0xd543e6818b0f6a)) (q (w 0x1bd460c801f0ce6 0x934006407382d2 0x154033804d00e6 0x8402881690dea) (w 0xac01481e902b6 0x222006c03f0002 0x114424f40218092 0x3640dc84af070e)))))) (q (q (q (q (q (w 0x12c3bd402982da 0x26401080290057 0x42c0008125048e 0x8602481e9001a) (w 0x249c56f849301ed 0x16fc04981010092 0x42c0008aad13da 0x219c006817302b6)) (q (w 0xb4010804902c2 0xa604c88d08043 0x694087816f0dd9 0x2fe43c381630702) (w 0xa412381250072 0x12400080210882 0x25442d74021801a 0x16dc10789cd08ae))) (q (q (w 0x230427a8aad0bbe 0x10ac39e402982a6 0xb60ca80e30e7e 0x5940b684d10372) (w 0x11c015816110ce 0x41c02e40298052 0x584433816500c2 0xa4022877d0057)) (q (w 0x56c0f4810b0002 0x124010800d02e6 0xe606389f88053 0xaf401c81ab0039) (w 0x2ab438789ed032a 0x13440164039895e 0x219c0b28039008e 0x5b40dc80d902c2)))) (q (q (q (w 0x5a437a80670216 0xdcc0838a9c805b 0x31c4788c250712 0xac2e88147130a) (w 0x5b40dc802d0316 0x219c37a802900ce 0x5cc010816102d2 0x7a4024815b0202)) (q (w 0x86006810b0002 0xa60b283f702d9 0x2010c021011d 0x584433810b0052) (w 0x63be800d0042 0x1e843ae802f0f55 0x2006c7a50f3e 0x3c0b6400184ca))) (q (q (w 0x3e0b0886702ca 0x860ee8c030ed1 0x184014c1bb0475 0x8420b84110057) (w 0x5a4424818d0f8e 0x28443e402d8002 0xb60f48001005a 0x105c068825b0e81)) (q (w 0x1f440cc80a10822 0x7c3778007005a 0xb6000816703a6 0x6f401081e31731) (w 0x63413e87c700be 0x21245308028805f 0x664017403982d2 0x74c01680a30072))))) (q (q (q (q (w 0x88c06785570aee 0x458f8561168e 0x24003816703d2 0x2ba016c25f053e) (w 0xbe019808704fa 0x1dac3df8113129d 0x25841d68697005e 0x1f1c45881dd082e)) (q (w 0x1ad443387690efa 0x13cc3df402f82c2 0x219c01a802e8067 0x81c00581af02c2) (w 0x408b80fb006e 0x5a017c29f005a 0x275c0028417006a 0x584433813f038a))) (q (q (w 0x414f802f028a 0x634019402f805a 0x30240c9816110ce 0x16e41ef84a6806f) (w 0x2cd4069839301f2 0x5c05f80330f7e 0x4fc3b587c71162 0x7c38a816110ce)) (q (w 0x219c09f80350622 0x9344c9401782c2 0x20c40dd82870592 0x5c0a2828902a6) (w 0x2540f48c09006e 0xb40f48001005e 0x2f45fe8bec802f 0x284c0af402f8746)))) (q (q (q (w 0x40cc8769005e 0x7a40c68038805f 0x7a401780388067 0x401680170066) (w 0x5c0db81b2802f 0x1f3436687d4805b 0x1354017c01f0e2a 0x1f4418881210346)) (q (w 0x22c401740338002 0x7f401983110332 0xb40db87d10406 0x1d0200bc017046a) (w 0x1f4400b877d0636 0x6ec42540178002 0x27b2016c1691092 0x1ea2017cb1f0446))) (q (q (w 0xb600087d1005a 0x592019c1e9002e 0x120a01ac12f007a 0x5c00087a90086) (w 0x29440ea40178066 0x56201bc2130067 0x1aa413640398c82 0x23e43038283051a)) (q (w 0x6407280e70022 0x75c2a0854303e6 0x92c49281bb0856 0x5a43fe87ab0f4a) (w 0xa3416982c8807b 0x112c00480ce807f 0x59c5ee8ad9053e 0x1122021c1b704be))))))))) (q (q (q (q (q (q (q (w 0x19cc1268349042a 0x1ea4000801f04f6 0x10c2b88b1f0622 0x2022c001002e) (w 0xa440eb40478376 0x23e2025c7cd0093 0xd407280e704a6 0x584433812f053a)) (q (w 0x1360a98831007e 0x9ec10989510581 0x12c026822f05fa 0x23040b487fd0b12) (w 0x1714023804b82a6 0x111420940478002 0x1ea4023877c80a3 0x400b8043008a))) (q (q (w 0x6bc0f3804e8087 0x6345a084450d66 0x11e03c87b4808b 0x6bc13f80450e81) (w 0x1840358045808e 0x9442a58001006a 0x1df400b816110ce 0x5844338034808f)) (q (w 0x23dc501814c806b 0x10441d6811f16fa 0x71c57584450f7e 0x6bc3da8741007e) (w 0x1e4038806b0f52 0x1f5401a806100ea 0x152c02180010376 0x20c4023801704a2)))) (q (q (q (w 0x2e22021c77d02a6 0x39c0e781f30c0e 0x4bc14e815f01ca 0x5a43fe81bb0a72) (w 0x1ed45bb8740808f 0x14fc023807900d6 0x6ec4a887cd0a72 0x40b487fd0b12)) (q (w 0x1e402887b4809f 0x11c3a0837900c2 0x25443e682570cda 0x5a43fe85890f52) (w 0x1df4000804f008f 0x5e00b8043009f 0x105c56d8445086d 0x1840008aeb0826))) (q (q (w 0x73c0f680268087 0x17ca013c29d02be 0x1460b4884913ea 0x9840cd81e90176) (w 0xb202ac001002e 0x15400b826103d2 0xe601c8600805b 0x203c16b80371095)) (q (w 0x2f8201bc2591032 0x1760d682450566 0x6202fc3910021 0xf42a180150022) (w 0x7cc0a988c10dea 0x5a43fe8bdb0722 0xe200ac1bb03ae 0x134109801500e2))))) (q (q (q (q (w 0x206440782d71096 0x212400f8673007a 0x54c46081690dea 0x212411b40158376) (w 0x2dcc021401982d2 0x453987351682 0xce18f80328073 0x1ea417e827b05ae)) (q (w 0x1f540b488490376 0xe2021c0010a96 0x1ff40b0882f0376 0x10c126806b02d2) (w 0x5c150802d00aa 0xe6000854b006a 0x93c47b80e50265 0x1c4021803904a6))) (q (q (w 0x5c150803500ea 0x20c40dd80550a96 0x2d8201cc00102a6 0x1df2021c6b3088a) (w 0x7a403640398072 0x35c428844b009b 0xb400b80010072 0xe632281d4802f)) (q (w 0x5e00b804f0059 0xa042cf838706ad 0x6c4005836d014a 0xa740f4855b037e) (w 0x2ec00b810508aa 0x10c395402d8002 0x9403580e10e96 0x7a40af877d00c2)))) (q (q (q (w 0xb440fd82df059a 0x20c4016824d06da 0x42c00081bb02a6 0x112016c0bb002e) (w 0x1841a7802d04a2 0x40b0886702ca 0xb63be80170216 0x142021c2df0ea9)) (q (w 0x2ec0d6858703d2 0xb40b680e10086 0x1df400080170216 0xdb417087548087) (w 0x3ec0d78455049a 0x2c42022c1fd03d2 0x10c070804502e6 0x5c085802d02da))) (q (q (w 0x2c440fe402d8002 0xb6016877c8087 0x1d543df8195096d 0x11145678411075a) (w 0xd403087d50a16 0x38445786b50a96 0x943da800102da 0xb400b810b0002)) (q (w 0x96401c40358efa 0x120c3e88b7d063e 0x21242a587d50f52 0x5940b680e502d2) (w 0x6ec08588af10ce 0x2c426c40398002 0xe400b404584b2 0xca01cc035005a)))))) (q (q (q (q (q (w 0xfc25d82590162 0x1dfc3b8877b0376 0x19cc016854b0072 0x20c40b48849003e) (w 0xb6000803502a6 0x104c00cc0610031 0x9341bb868f1336 0x13141f3895d0912)) (q (w 0x5cc2ef85db0896 0x15c4135882703d2 0x162019c00110a2 0xd60b3855f031a) (w 0x9340de882b0ea9 0x1d0401a81e908aa 0x8a40b2806108ee 0x3840b08867069e))) (q (q (w 0xb400b810b02da 0xfc02240358002 0x6ec3d487d10906 0x7c339800f006a) (w 0x54c41881691092 0xb4019816d01ca 0x3e00b810b0002 0x22a425d821302b1)) (q (w 0x2df4322819314e6 0x6ec52b87370e96 0xd3c0b28071001e 0x19cc42480e101ca) (w 0x7c0b4816d10ce 0x4012803302c2 0xb42a580170216 0x7a403281f6801f)))) (q (q (q (w 0xb611c823b049a 0x57c01681e90361 0x1df201ac1670376 0x11143a0400f801e) (w 0xc1ba860f0dda 0x40dd81690ffa 0x75c2a080108007 0x6ec39e801197b6)) (q (w 0x19b402f85388073 0x6ec0b487fd095a 0xe40c98754808b 0x5a43fe8003008a) (w 0x5b4070834f004a 0x219c0b2807100c2 0x5c007810b02c2 0x17c0eb40038002))) (q (q (w 0xc3d8804f97b6 0x940b487fd0376 0x219c0b2807102da 0x5c085800f02c2) (w 0x3c02380038002 0xfc00a40478002 0x6ec0238045007a 0x5b40b280710006)) (q (w 0x219c00b810b004a 0x20c40b486f502c2 0x400781531182 0x23044ea80268007) (w 0x6ec0eb839102a6 0x16240b487fd17b6 0xe001877c802b 0x2b9434284110149))))) (q (q (q (q (w 0xa7c46e80650402 0x18411f80c50276 0x7a40248750807b 0x17401c81fd0326) (w 0x1ff40b3803d008a 0x1c407085c502d2 0x12c3d240398376 0x1ff402781bb0b8a)) (q (w 0x42023c1bb02d2 0xfc01b40118376 0x11c02280110f4a 0x59403881bb0072) (w 0x42c0b6834f004a 0x10fc329801f0ce6 0x54c365814b0cc2 0x74401d40118002))) (q (q (w 0x2304009822f05fa 0x7b40a986cb17b6 0x19840dd803f0092 0x96401340138296) (w 0x194c01f80130472 0x2f6c1c8814b0cc2 0x6ec0eb81530d96 0x59c12e80628027)) (q (w 0x4c3b88035007a 0x228c0dd804903d2 0xc2e280110ef2 0x40a58653002e) (w 0xbc0fe4003801e 0x62007c16700ba 0x460a1823303d2 0x8d414f81ad019d)))) (q (q (q (w 0x27ec0054017838a 0xc10480010136 0x5ec04d80ea8033 0x8c3d440258012) (w 0x2eb409440238002 0x256406c80ef004f 0x1f4412c8010805f 0x120c188802f0016)) (q (w 0x1ea401180030002 0x8e001802307fa 0x1f1c3b484250219 0x1d02017c161105e) (w 0x7043e3817b0862 0x1ea401787d104b2 0x401181350256 0x148c3a540238006))) (q (q (w 0x30543a8402f8376 0x6ec166874d05b2 0x19340a58661005e 0xc84578402f82aa) (w 0x34c2b08432806f 0x105c57883210982 0x7c38a88b103ba 0x16c02987808073)) (q (w 0xee00182350016 0xfe00182090015 0x1f543b484c70f51 0x20bc5d682e902ea) (w 0x1160a5867b02c2 0x5c406c80ef005d 0x2c0f480531832 0xfc0018001046a))))))) (q (q (q (q (q (q (w 0xbe01d81550c9a 0x14441b9848508a5 0x2e0402282171346 0x33c18881b08077) (w 0x1143d489cb0752 0x2a45d6803b03fe 0x2404d81750156 0x286c1d4403b804a)) (q (w 0x1ee2023c7a30f92 0x2e040ff87c3016a 0xec3d787a3008e 0x26c0ba80ab0152) (w 0x2eb400480f302e2 0xc000802f004a 0x1840af40258046 0x7a400080f502e2))) (q (q (w 0x1e0018007046a 0x2ed413d4025804a 0xa240dd82c8805f 0x440a2835b0077) (w 0x198433d83490622 0x5c404587a90296 0x9401f800101e6 0x10400840478006)) (q (w 0xc1fe80468083 0x12740b84047804a 0x214a024c08b0102 0x6a44ac804b80b6) (w 0xc444e78143019e 0x13e3d480490692 0x1d02024c0490005 0x3bc5d687a90676)))) (q (q (q (w 0x8c00080030092 0x14f41374051804a 0x52c330835b0376 0x1ea41a483110022) (w 0x25640b88061002e 0x52c33d804900a2 0x8c01280030002 0x28ec0e24011808e)) (q (w 0x2bba012c001000a 0x1140bd802f006e 0x22c43e387a9021a 0x40b0882f0066) (w 0x8c00881350256 0xafc3d2402f8006 0xde3d1879f0f42 0x7aa009c5310025))) (q (q (w 0x2eb41d483110076 0x7201dc14b0cc2 0x7ec34181ab0562 0xc4425081eb03fa) (w 0xec0bd83490736 0x4d40a5867b0256 0x7609c80cf01ea 0x89400e80130f85)) (q (w 0x1ad401b81870b8a 0x42c09a812b02c2 0xe40bd80448027 0x4c458808300d2) (w 0x4ac0b086b5006e 0x4017810b026a 0x4e00180110046 0x7600181870021))))) (q (q (q (q (w 0xcc458810d0f8d 0x5841e98417105e 0xe1c43b84150826 0x4ac09c801d012e) (w 0x4c0018011026a 0x14c11a40118046 0xc0c080188027 0xa7c12f401d8022)) (q (w 0x604001402380ba 0x30c059402f8022 0xc0da817703d2 0x440118161105e) (w 0x8e00e802f0002 0x8fc0db804d00c9 0x30c3e3402f8002 0x584417800302ee))) (q (q (w 0x8c01781810022 0x760088003003a 0x3cc0b881810135 0xc000801d0012) (w 0x8ea00ec0070022 0x10243df402380de 0x6ec037802c805f 0x33401787af0e76)) (q (w 0x4dc095848d143a 0x4d4000814b0ca6 0xc0088181003a 0x1cec0dd8022805f) (w 0x287c0f482cb0f5e 0x4ac09c802f1162 0x52c3298161105e 0x60400e81350002)))) (q (q (q (w 0xb2011c0030022 0x194c007803d0376 0xb2c034400f8296 0x604011800f1162) (w 0x440008161105e 0x4d409b812b0216 0xd2007c003003a 0x5c4030814b0ca6)) (q (w 0x8e1e38266803b 0xb60d981e902bd 0x220401885bb0c11 0x10a4251821104aa) (w 0x1d043aa815f053a 0x152c05f80210faa 0x1c540b0882f1162 0xb42c487c7003e))) (q (q (w 0x604030801d0046 0xfc0bb80f302e2 0xff4008817d0002 0x12a00ec003001e) (w 0x6dc00589590122 0x7c0158232803f 0xc0b381b703d2 0x40a58653001e)) (q (w 0x285c24f401f8022 0x99c49885110816 0x2c0b88121042e 0x4002802502ee) (w 0xe9c39f400587fa 0x8ec14381dd014e 0x16c0f481bb015a 0x5dc00582351162)))))) (q (q (q (q (q (w 0x54c365814b0ca6 0xc0c080010f9a 0x7c0028011001e 0x4400783fd003a) (w 0x21bc00d400b8006 0x54c36581dd082e 0x5dc458800b0f8e 0xff400f80050f9a)) (q (w 0xc008800f003a 0x7742c88bda8017 0x1f440dd8239045a 0x54c365814b0ca6) (w 0xde4336401b9162 0x77420b8bf90a62 0x863e681530d96 0x843e488a50029))) (q (q (w 0x22c40b880610036 0x604005817701e6 0x743e6801f000a 0x44001800107fa) (w 0x61c0014005801e 0x7dc2ab8b1e8017 0x277c3df401582ce 0xa7c00a88b102c2)) (q (w 0x104c1d681190356 0xe1c0c0817d1066 0x4005809701ea 0x4ac085800f0022) (w 0xc0028135026e 0x61c04b80568017 0x1409c81350016 0x5a002c00f0006)))) (q (q (q (w 0x60c00c400b8026 0x5c2007c0050006 0x1a4c02040118136 0x60c00087a9010a) (w 0x28e2009c003000a 0x7f42ad80430aea 0xa200ac26102a2 0x194c009801503d2)) (q (w 0x5c403080010296 0xfc007800301e6 0x3e001800502f2 0x2c0b880d9004d) (w 0x2e000800f0006 0x4e00281830005 0xcec1d48a290e85 0x5e5d687a9002b))) (q (q (w 0x2407981830021 0x400280030016 0x460e087a88013 0x13c11580410f51) (w 0x5c0a5867b0306 0x60c007800102f2 0x2c00180050012 0x14001817f000e)) (q (w 0x140c28002800f 0xc0c38007800e 0xbf45dc829c8013 0x1572005cbad0456) (w 0xf3c4818b1f02e6 0x2c4c2857101fa 0x1c09a81390002 0x3e00280130006))))) (q (q (q (w 0x4c007812b002d 0x3e00180070002 0x8940f584d511b9 0x1cdc39c83111592) (w 0x1ea419d83a90e7a 0x2eb445786b50016 0x3c09a81370216 0xc00380130002)) (q (w 0x2eb400a800c8017 0x400780130016 0x1c09581350216 0x14001817f0006) (w 0x1e0018005030a 0x4009822b0021 0x2404b88d08003 0x1400084410006))) (w 0xc0028185000e 0x1800502fe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h60 h61 h80 h95 h107 h123
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u27 := (R (R (R Z4048 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u51 := (R (R (R Z4156 u60 60) u115 115) u124 124)
  have u57 := (R (R (R Z4165 u60 60) u121 121) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1058,(R Z1983 u55 55),Z3323⟩,⟨Z330,Z1228,(R u98 Z2151 98),Z3633⟩,⟨(R Z591 u16 16),Z1478,Z2365,Z3839⟩,⟨(R u80 Z811 80),(R u107 Z1777 107),(R Z2800 u114 114),Z4018⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1107 82),Z2019,Z3439⟩,⟨Z349,Z1288,Z2223,Z3688⟩,⟨Z632,Z1516,Z2449,Z3882⟩,⟨(R u80 Z827 80),(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),Z4069⟩⟩,⟨⟨(R u1 Z205 1),Z1167,Z2045,Z3517⟩,⟨(R u65 Z443 65),(R u27 Z1343 27),Z2307,Z3762⟩,⟨Z663,Z1551,(R u51 Z2653 51),(R (R Z3916 u60 60) u124 124)⟩,⟨Z949,Z1880,(R (R (R Z3013 u114 114) u121 121) u124 124),Z4132⟩⟩,⟨⟨Z300,Z1198,(R u107 Z2091 107),Z3579⟩,⟨(R u27 Z518 27),Z1437,Z2339,Z3808⟩,⟨(R Z746 u16 16),(R Z1630 u16 16),Z2753,Z3951⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),(R Z3228 u125 125),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1069,Z1991,Z3328⟩,⟨Z334,Z1235,(R u98 Z2160 98),Z3641⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),Z2374,Z3847⟩,⟨(R u80 Z815 80),(R (R Z1795 u97 97) u115 115),Z2859,Z4025⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1120 82),Z2026,Z3460⟩,⟨(R u80 Z387 80),(R u18 Z1303 18),(R u107 Z2250 107),Z3706⟩,⟨Z643,Z1527,(R u80 Z2474 80),Z3886⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R Z2911 u128 128),(R (R Z4077 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1180 u95 95) u119 119),Z2053,Z3536⟩,⟨(R u65 Z452 65),(R (R u27 Z1363 27) u59 59),(R (R Z2323 u111 111) u125 125),Z3786⟩,⟨Z669,(R u63 Z1562 63),(R (R (R Z2697 u114 114) u115 115) u124 124),Z3925⟩,⟨(R u18 Z971 18),Z1893,Z3195,Z4140⟩⟩,⟨⟨Z307,Z1205,(R (R Z2115 u97 97) u121 121),Z3594⟩,⟨(R Z534 u43 43),(R (R Z1445 u91 91) u124 124),Z2344,Z3816⟩,⟨Z750,(R u80 Z1646 80),Z2762,(R (R Z3959 u60 60) u124 124)⟩,⟨Z1023,(R u98 Z1937 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),Z3337⟩,⟨Z341,(R u57 Z1245 57),(R u123 (R u107 Z2199 107) 123),Z3651⟩,⟨Z621,Z1500,Z2381,Z3866⟩,⟨(R u80 Z819 80),(R u34 Z1802 34),Z2878,Z4053⟩⟩,⟨⟨Z159,Z1135,Z2031,Z3465⟩,⟨Z406,(R u82 Z1322 82),(R u107 Z2258 107),Z3737⟩,⟨Z652,Z1532,(R u57 (R u51 Z2499 51) 57),Z3900⟩,⟨Z917,Z1860,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4109⟩⟩,⟨⟨(R u65 Z231 65),Z1185,Z2059,Z3542⟩,⟨Z472,Z1394,(R Z2327 u125 125),Z3792⟩,⟨(R Z695 u16 16),(R u63 Z1569 63),(R (R Z2722 u55 55) u61 61),Z3935⟩,⟨(R u18 Z985 18),(R Z1901 u97 97),(R Z3200 u61 61),(R (R Z4163 u60 60) u124 124)⟩⟩,⟨⟨Z314,Z1214,(R u34 Z2125 34),Z3613⟩,⟨(R u107 Z547 107),Z1455,Z2356,Z3827⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),Z2781,Z3966⟩,⟨Z1038,(R u98 Z1948 98),(R u63 Z3272 63),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1088 18),Z2013,Z3385⟩,⟨Z345,(R u57 Z1254 57),(R u123 (R u107 Z2210 107) 123),Z3680⟩,⟨Z627,Z1504,(R u63 Z2396 63),Z3875⟩,⟨(R u80 Z823 80),(R u98 Z1826 98),(R Z2883 u55 55),Z4061⟩⟩,⟨⟨(R Z193 u66 66),(R Z1154 u55 55),Z2041,Z3491⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),(R Z2297 u61 61),Z3756⟩,⟨Z657,Z1539,(R (R (R u51 Z2616 51) u55 55) u59 59),Z3908⟩,⟨(R u27 Z934 27),Z1868,(R u57 Z2971 57),Z4124⟩⟩,⟨⟨(R u65 Z238 65),Z1191,(R u57 Z2070 57),Z3574⟩,⟨Z512,(R u27 Z1400 27),Z2331,Z3801⟩,⟨Z722,Z1606,(R (R (R Z2747 u113 113) u119 119) u125 125),Z3940⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),(R (R Z3224 u125 125) u128 128),(R u82 Z999 82)⟩⟩,⟨⟨Z320,Z1218,(R u34 Z2134 34),Z3617⟩,⟨Z565,(R Z1470 u61 61),Z2361,Z3832⟩,⟨(R u80 Z807 80),Z1746,Z2788,Z3976⟩,⟨(R Z1046 u17 17),Z1971,Z3318,(R Z1046 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1063,(R Z1984 u55 55),Z3324⟩,⟨Z331,Z1229,(R u98 Z2152 98),Z3635⟩,⟨(R u80 Z597 80),Z1481,Z2367,Z3840⟩,⟨(R u80 Z812 80),Z1779,(R Z2802 u114 114),Z4019⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1109 82),Z2020,Z3445⟩,⟨Z352,(R u18 Z1290 18),Z2236,Z3691⟩,⟨Z633,Z1519,(R Z2458 u16 16),Z3883⟩,⟨(R u80 Z829 80),(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),Z4070⟩⟩,⟨⟨(R u1 Z206 1),(R Z1176 u95 95),Z2046,Z3521⟩,⟨(R u65 Z446 65),(R u27 Z1344 27),Z2309,Z3763⟩,⟨Z664,Z1552,(R u51 Z2654 51),Z3917⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z1881,(R (R (R Z3015 u114 114) u121 121) u124 124),Z4136⟩⟩,⟨⟨Z302,Z1199,(R u107 Z2094 107),Z3589⟩,⟨(R u27 Z520 27),(R (R Z1442 u91 91) u124 124),Z2341,Z3809⟩,⟨(R Z747 u16 16),(R Z1631 u16 16),Z2755,Z3952⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),(R u63 Z3235 63),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1070 u81 81),Z1997,Z3331⟩,⟨Z335,(R u27 Z1236 27),(R u98 Z2163 98),Z3642⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),Z2375,Z3849⟩,⟨(R u80 Z816 80),Z1799,Z2871,Z4030⟩⟩,⟨⟨Z139,(R u82 Z1121 82),Z2027,Z3462⟩,⟨(R u80 Z388 80),(R u18 Z1306 18),(R u107 Z2253 107),Z3726⟩,⟨Z647,Z1528,(R u80 Z2476 80),Z3895⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R u57 Z2921 57),Z4078⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1181 u95 95) u119 119),Z2054,Z3538⟩,⟨Z455,(R (R u27 Z1364 27) u59 59),(R Z2324 u111 111),Z3787⟩,⟨Z670,(R u63 Z1563 63),Z2700,Z3928⟩,⟨(R u18 Z972 18),Z1894,Z3196,Z4158⟩⟩,⟨⟨Z308,Z1210,Z2117,Z3595⟩,⟨Z539,Z1447,Z2345,Z3817⟩,⟨(R u80 Z751 80),(R u80 Z1649 80),(R Z2776 u50 50),Z3960⟩,⟨Z1025,(R u98 Z1938 98),(R u63 Z3266 63),Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),Z3339⟩,⟨Z342,(R u27 Z1247 27),(R u123 (R u107 Z2204 107) 123),Z3661⟩,⟨Z622,Z1501,(R u63 Z2385 63),Z3868⟩,⟨(R u80 Z820 80),(R u34 Z1810 34),(R Z2880 u55 55),Z4055⟩⟩,⟨⟨Z173,Z1141,Z2034,Z3467⟩,⟨(R u1 Z408 1),(R u82 Z1323 82),Z2276,Z3738⟩,⟨Z653,Z1533,(R u51 Z2598 51),Z3902⟩,⟨(R u27 Z922 27),Z1862,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4110⟩⟩,⟨⟨(R u65 Z232 65),Z1187,Z2060,Z3543⟩,⟨Z486,(R u27 Z1395 27),(R (R Z2328 u111 111) u125 125),Z3793⟩,⟨(R u80 Z700 80),(R u63 (R u27 Z1571 27) 63),(R (R Z2724 u55 55) u61 61),Z3936⟩,⟨(R u18 Z986 18),(R Z1903 u97 97),(R Z3201 u61 61),Z4164⟩⟩,⟨⟨Z315,Z1215,(R u34 Z2126 34),Z3614⟩,⟨(R u107 Z551 107),Z1464,Z2357,Z3829⟩,⟨(R u80 Z804 80),(R u98 Z1736 98),Z2782,Z3969⟩,⟨Z1039,(R u98 Z1950 98),(R u63 Z3273 63),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1089 18),Z2014,Z3427⟩,⟨Z346,Z1267,(R u123 (R u107 Z2212 107) 123),Z3682⟩,⟨Z628,Z1510,(R u63 Z2398 63),Z3879⟩,⟨(R u80 Z824 80),(R u98 Z1827 98),(R Z2884 u55 55),(R (R Z4063 u60 60) u124 124)⟩⟩,⟨⟨Z194,(R Z1155 u55 55),Z2042,Z3493⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),(R Z2299 u61 61),Z3758⟩,⟨Z658,Z1541,(R (R (R u51 Z2619 51) u55 55) u59 59),Z3909⟩,⟨(R u51 (R u27 Z935 27) 51),Z1872,(R u57 Z2972 57),Z4128⟩⟩,⟨⟨(R u65 Z239 65),Z1192,(R u57 Z2074 57),Z3575⟩,⟨Z513,(R u27 Z1402 27),Z2332,Z3803⟩,⟨Z724,Z1617,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3945⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),(R (R Z3225 u125 125) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨Z322,Z1223,(R u34 Z2137 34),Z3619⟩,⟨Z575,(R Z1471 u61 61),Z2362,Z3833⟩,⟨(R u80 Z808 80),(R u51 Z1752 51),Z2793,Z3977⟩,⟨(R Z1048 u17 17),(R Z1979 u55 55),Z3319,(R Z1048 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1064,Z1985,Z3325⟩,⟨Z332,Z1231,(R u98 Z2154 98),Z3637⟩,⟨(R u80 Z608 80),Z1490,Z2369,Z3841⟩,⟨(R u80 Z813 80),(R u107 Z1781 107),(R Z2804 u114 114),Z4022⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1113 82),Z2021,Z3452⟩,⟨Z353,(R u18 Z1299 18),Z2241,Z3697⟩,⟨Z634,Z1520,(R Z2459 u16 16),Z3884⟩,⟨(R u18 Z890 18),(R u98 Z1838 98),(R (R Z2909 u119 119) u128 128),Z4074⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1177 u95 95) u119 119),Z2047,Z3524⟩,⟨(R u65 Z449 65),(R u27 Z1349 27),Z2311,Z3764⟩,⟨Z665,(R u63 Z1557 63),(R (R Z2673 u50 50) u60 60),Z3918⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z1886,Z3177,Z4137⟩⟩,⟨⟨Z304,Z1200,Z2097,Z3591⟩,⟨(R u27 Z524 27),(R (R Z1443 u91 91) u124 124),Z2342,Z3810⟩,⟨(R Z748 u16 16),(R Z1632 u16 16),Z2757,Z3956⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R u63 Z3236 63),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1072 u81 81),(R (R Z2005 u111 111) u119 119),Z3333⟩,⟨Z336,(R u57 (R u27 Z1239 27) 57),Z2166,Z3644⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),Z2377,Z3854⟩,⟨(R u80 Z817 80),(R u34 Z1800 34),Z2872,(R (R Z4032 u60 60) u124 124)⟩⟩,⟨⟨Z146,Z1129,Z2028,Z3463⟩,⟨(R u80 Z399 80),(R u82 Z1316 82),(R u107 Z2254 107),Z3733⟩,⟨Z648,Z1529,(R u80 Z2479 80),Z3896⟩,⟨(R u82 Z910 82),Z1852,(R u57 Z2922 57),Z4104⟩⟩,⟨⟨(R u65 Z226 65),Z1182,Z2056,Z3539⟩,⟨Z460,(R (R u27 Z1366 27) u59 59),(R (R Z2325 u111 111) u125 125),Z3789⟩,⟨(R Z693 u16 16),(R u63 (R u27 Z1566 27) 63),Z2710,Z3930⟩,⟨(R u18 Z981 18),Z1898,(R Z3198 u61 61),(R (R Z4160 u60 60) u124 124)⟩⟩,⟨⟨Z309,Z1212,(R u34 Z2119 34),Z3596⟩,⟨(R u107 Z542 107),Z1452,Z2351,Z3823⟩,⟨(R u80 Z752 80),(R (R Z1654 u95 95) u128 128),(R Z2778 u50 50),Z3963⟩,⟨Z1027,(R u98 Z1942 98),(R u63 Z3267 63),Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1082 18),(R (R Z2010 u111 111) u119 119),Z3341⟩,⟨Z343,(R u57 (R u27 Z1248 27) 57),(R u107 Z2205 107),Z3665⟩,⟨Z625,Z1502,(R u63 Z2390 63),Z3873⟩,⟨(R u80 Z821 80),(R u34 Z1811 34),(R Z2881 u55 55),Z4056⟩⟩,⟨⟨Z184,(R Z1151 u55 55),Z2039,Z3488⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),Z2287,Z3739⟩,⟨Z654,Z1535,(R u51 Z2610 51),Z3903⟩,⟨(R u51 Z924 51),Z1866,(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z1188,Z2063,Z3546⟩,⟨Z489,(R u27 Z1397 27),Z2329,Z3799⟩,⟨(R u80 Z701 80),(R u63 (R u27 Z1572 27) 63),(R (R Z2726 u55 55) u61 61),(R (R Z3938 u60 60) u124 124)⟩,⟨(R u82 Z997 82),Z1905,(R Z3202 u61 61),(R (R Z4167 u60 60) u124 124)⟩⟩,⟨⟨Z317,Z1216,(R u34 Z2128 34),Z3615⟩,⟨(R u107 Z556 107),Z1468,Z2358,Z3830⟩,⟨(R u80 Z805 80),(R u98 Z1739 98),Z2783,Z3971⟩,⟨Z1043,Z1958,(R u63 Z3274 63),Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1094 18),Z2016,Z3432⟩,⟨Z347,(R (R (R Z1283 u81 81) u91 91) u121 121),(R u123 (R u107 Z2216 107) 123),Z3684⟩,⟨Z630,Z1513,(R u63 Z2402 63),Z3880⟩,⟨(R u80 Z825 80),(R u98 Z1828 98),Z2898,Z4064⟩⟩,⟨⟨(R u1 Z195 1),Z1156,Z2043,Z3495⟩,⟨(R u65 Z437 65),(R u82 Z1334 82),(R Z2300 u61 61),Z3759⟩,⟨Z659,Z1542,(R (R (R u51 Z2620 51) u55 55) u59 59),Z3913⟩,⟨(R u51 Z936 51),(R Z1875 u33 33),(R (R Z2991 u50 50) u60 60),Z4129⟩⟩,⟨⟨Z262,Z1196,(R u57 Z2083 57),Z3577⟩,⟨(R u27 Z515 27),Z1406,Z2333,Z3805⟩,⟨Z735,Z1628,(R (R Z2750 u119 119) u125 125),Z3946⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),(R (R Z3226 u125 125) u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨Z323,Z1225,(R u98 Z2145 98),Z3620⟩,⟨(R Z588 u16 16),(R Z1472 u61 61),Z2363,Z3835⟩,⟨(R u80 Z809 80),(R u51 Z1765 51),Z2794,(R (R Z3979 u60 60) u124 124)⟩,⟨Z1051,(R Z1981 u55 55),Z3320,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1065,Z1988,Z3327⟩,⟨Z333,Z1234,(R u98 Z2157 98),Z3639⟩,⟨(R u80 Z610 80),(R Z1494 u95 95),Z2371,Z3842⟩,⟨(R u80 Z814 80),(R u107 Z1790 107),(R Z2805 u114 114),Z4024⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),Z2025,Z3456⟩,⟨Z363,(R u18 Z1302 18),(R (R Z2247 u43 43) u60 60),Z3703⟩,⟨Z639,Z1526,(R Z2460 u16 16),Z3885⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),Z4075⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1179 u95 95) u119 119),Z2051,Z3525⟩,⟨(R u65 Z450 65),(R u27 Z1355 27),Z2320,Z3784⟩,⟨Z666,(R u63 (R u27 Z1560 27) 63),Z2692,Z3924⟩,⟨Z970,Z1892,Z3194,(R (R Z4139 u60 60) u124 124)⟩⟩,⟨⟨Z305,Z1202,(R u107 Z2103 107),Z3593⟩,⟨(R u27 Z529 27),(R (R Z1444 u91 91) u124 124),Z2343,Z3813⟩,⟨(R Z749 u16 16),(R u80 Z1644 80),Z2761,Z3957⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),(R u63 Z3246 63),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1074 u81 81),(R Z2006 u111 111),Z3335⟩,⟨Z340,(R u57 Z1242 57),(R u107 Z2198 107),Z3647⟩,⟨Z620,(R (R Z1499 u95 95) u125 125),Z2380,Z3861⟩,⟨(R u80 Z818 80),(R u34 Z1801 34),Z2875,Z4050⟩⟩,⟨⟨Z158,Z1132,Z2030,Z3464⟩,⟨Z402,(R u82 Z1319 82),(R u107 Z2256 107),Z3735⟩,⟨Z650,Z1530,(R (R Z2482 u111 111) u128 128),Z3897⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1854,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4105⟩⟩,⟨⟨(R u65 Z227 65),Z1184,Z2057,Z3540⟩,⟨Z471,(R (R u27 Z1367 27) u59 59),(R (R Z2326 u111 111) u125 125),Z3791⟩,⟨(R Z694 u16 16),(R u63 Z1568 63),(R (R Z2721 u55 55) u61 61),Z3931⟩,⟨(R u18 Z983 18),(R Z1900 u97 97),(R Z3199 u61 61),Z4161⟩⟩,⟨⟨Z310,Z1213,(R u34 Z2122 34),Z3598⟩,⟨(R u107 Z545 107),Z1453,Z2354,Z3826⟩,⟨(R u80 Z755 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2779 u50 50),Z3965⟩,⟨Z1032,(R u98 Z1943 98),(R u63 Z3268 63),Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1083 18),Z2011,Z3382⟩,⟨Z344,(R u57 (R u27 Z1251 27) 57),(R u123 (R u107 Z2206 107) 123),Z3670⟩,⟨Z626,Z1503,(R u63 Z2392 63),Z3874⟩,⟨(R u80 Z822 80),(R u34 Z1813 34),(R Z2882 u55 55),Z4060⟩⟩,⟨⟨(R Z190 u66 66),(R Z1153 u55 55),Z2040,Z3489⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),Z2294,Z3749⟩,⟨Z656,Z1536,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3906⟩,⟨(R u51 (R u27 Z926 27) 51),Z1867,Z2965,Z4113⟩⟩,⟨⟨(R u65 Z237 65),Z1190,Z2064,Z3572⟩,⟨(R Z509 u66 66),(R u27 Z1399 27),Z2330,Z3800⟩,⟨(R u80 Z713 80),(R u63 Z1573 63),Z2736,Z3939⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),Z3223,(R u82 Z998 82)⟩⟩,⟨⟨Z318,Z1217,(R u34 Z2132 34),Z3616⟩,⟨(R Z559 u91 91),(R Z1469 u61 61),Z2359,Z3831⟩,⟨(R u80 Z806 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787,Z3972⟩,⟨(R Z1044 u17 17),Z1962,Z3317,(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1103 82),Z2017,Z3434⟩,⟨Z348,(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R u107 Z2218 107) u111 111),Z3686⟩,⟨Z631,Z1515,Z2446,Z3881⟩,⟨(R u80 Z826 80),(R u98 Z1829 98),Z2901,Z4067⟩⟩,⟨⟨(R u1 Z200 1),Z1158,Z2044,Z3496⟩,⟨(R u65 Z440 65),Z1337,(R Z2302 u61 61),Z3761⟩,⟨Z660,Z1547,Z2647,Z3914⟩,⟨(R u51 (R u27 Z937 27) 51),(R Z1877 u33 33),Z3010,(R (R Z4131 u60 60) u124 124)⟩⟩,⟨⟨(R Z298 u66 66),Z1197,(R (R Z2086 u33 33) u43 43),Z3578⟩,⟨Z517,Z1432,Z2338,Z3806⟩,⟨(R Z745 u16 16),(R Z1629 u16 16),(R (R (R Z2752 u113 113) u119 119) u125 125),Z3949⟩,⟨(R u82 Z1008 82),(R u34 Z1917 34),(R (R Z3227 u125 125) u128 128),(R u82 Z1008 82)⟩⟩,⟨⟨Z329,Z1226,(R u98 Z2148 98),Z3632⟩,⟨(R Z590 u16 16),(R Z1473 u61 61),Z2364,Z3837⟩,⟨(R u80 Z810 80),(R (R Z1768 u33 33) u43 43),Z2799,Z3980⟩,⟨Z1053,(R Z1982 u55 55),Z3321,Z1053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
