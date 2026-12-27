import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 96218677297294) (lf 53332287348821) (lf 3309933)) (node (lf 5570224147) (lf 12416639157) (lf 1859683) (lf 117658348077086)) (node (lf 103914654638221) (lf 98530627489893313900199942) (lf 7584211051) (lf 15435874371)) (node (lf 126455515512999) (lf 936862535504150670) (lf 545000433077911608) (lf 1015920))) (node (node (lf 1400987) (lf 63225878470707) (lf 1794139) (lf 15369109520)) (node (lf 118209782210711) (lf 846779546229620890) (lf 2007269) (lf 15704342563)) (node (lf 87971601793174) (lf 13490512009) (lf 62129722695729) (lf 13825441870)) (node (lf 15637749897) (lf 114912858316945) (lf 563017031416119356) (lf 15637749897))) (node (node (lf 43433863553039) (lf 12416622771) (lf 53332555817037) (lf 10201333784)) (node (lf 119307280490633) (lf 12685058205) (lf 66528037642281) (lf 11677925422)) (node (lf 88521357631633) (lf 14698520779) (lf 134156727894226) (lf 133055537627226)) (node (lf 15772115115) (lf 133055269994707) (lf 3350935) (lf 15772115115))) (node (node (lf 79724190736521) (lf 101717107957927) (lf 6510338127) (lf 119857237147676)) (node (lf 10671595675) (lf 1450145) (lf 129758144512170) (lf 12482797626)) (node (lf 1482921) (lf 14832771277) (lf 8121147479) (lf 16241279077)) (node (lf 15906218125) (lf 14832803989) (lf 3195205) (lf 15906218125)))) (node (node (node (lf 110511187435657) (lf 62125695688721) (lf 66526426882073) (lf 3187075)) (node (lf 116560313385109) (lf 101717107875993) (lf 106994141370980030466244642) (lf 15369224222)) (node (lf 121508719730829) (lf 127008023109831) (lf 7449960551) (lf 983107)) (node (lf 3825541159) (lf 1712209) (lf 8389615707) (lf 3825541159))) (node (node (lf 1207006483456327693) (lf 133603213615283) (lf 4501428942933745811482) (lf 133050571571216)) (node (lf 117659959279767) (lf 846779546229620890) (lf 4353927054535982366758) (lf 102266258800686)) (node (lf 1318945) (lf 15638143177) (lf 508967238280806448) (lf 15369683030)) (node (lf 58827831894059) (lf 114912791167120) (lf 1007727) (lf 58827831894059))) (node (node (lf 13892722831) (lf 12685090997) (lf 68725987057749) (lf 10201464856)) (node (lf 7969714099905612644488) (lf 4228341807) (lf 128108407095464) (lf 113261912113206)) (node (lf 10805829777) (lf 15772278987) (lf 2007157) (lf 1876064)) (node (lf 7315234859) (lf 6241853525) (lf 3260709) (lf 7315234859))) (node (node (lf 114910844559503) (lf 101167352135846) (lf 6376087583) (lf 126454307012636)) (node (lf 14698127515) (lf 680003) (lf 129207784521898) (lf 12483035194)) (node (lf 1876149) (lf 15906480269) (lf 7986896951) (lf 1876092)) (node (lf 61026049810471) (lf 4353854988144777773126) (lf 3342661) (lf 61026049810471)))) (node (node (node (lf 109962438312073) (lf 11879702697) (lf 66526963769417) (lf 86871082516496)) (node (lf 47830836387863) (lf 1531963) (lf 133056612303075) (lf 133051511095326)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 7449927727) (lf 13825212494)) (node (lf 12416524455) (lf 53331750412305) (lf 8255332411) (lf 12416524455))) (node (node (lf 11611119757) (lf 133053390684339) (lf 121510733373595) (lf 86871619387416)) (node (lf 84122774184073) (lf 68723570860077) (lf 127558852821158) (lf 119858445107246)) (node (lf 18144022437905) (lf 1663051) (lf 65428794531891) (lf 133055269191766)) (node (lf 11745468587) (lf 63227757764691) (lf 974943) (lf 11745468587))) (node (node (lf 11745353871) (lf 16443220149) (lf 121510733389981) (lf 86871887822876)) (node (lf 7969822190145161560200) (lf 4228243487) (lf 4501501009324950700106) (lf 12214640694)) (node (lf 10805780625) (lf 5167996941) (lf 68727597867061) (lf 16241279072)) (node (lf 3984766962290204688396) (lf 14564368595) (lf 3326247) (lf 3984766962290204688396))) (node (node (lf 114910844690577) (lf 1515577) (lf 53332555800657) (lf 10469965852)) (node (lf 120409073901723) (lf 1745097) (lf 68727060930605) (lf 12483166266)) (node (lf 56628540203047) (lf 61028331806791) (lf 66528440393785) (lf 15436021862)) (node (lf 4058562945234340462606) (lf 119311441748119) (lf 3162451) (lf 4058562945234340462606)))) (node (node (node (lf 1663117) (lf 11879653521) (lf 119311441764505) (lf 113259361976336)) (node (lf 47832447049751) (lf 4501284810151336165402) (lf 958565) (lf 14362001443)) (node (lf 17044242358287) (lf 7047159881) (lf 62129856946225) (lf 128656685744206)) (node (lf 11879653513) (lf 62128917192777) (lf 68727732084845) (lf 11879653513))) (node (node (lf 112711552966797) (lf 4094107701) (lf 120960977551514) (lf 10201096216)) (node (lf 119307280507017) (lf 12685107381) (lf 66528037642343) (lf 126455514972206)) (node (lf 53328528777241) (lf 120410416455883) (lf 4501537042520552914994) (lf 15369715802)) (node (lf 15772000427) (lf 133605092925651) (lf 778303) (lf 15772000427))) (node (node (lf 927837191354318991) (lf 4353710855362368127014) (lf 121510666272924) (lf 102265050841116)) (node (lf 50031738724379) (lf 1548449) (lf 130307900334283) (lf 12214730806)) (node (lf 417827) (lf 14027432139) (lf 134706416615636) (lf 15704342629)) (node (lf 15906218155) (lf 14832836821) (lf 3277113) (lf 15906218155))) (node (node (lf 7674638256168252850316) (lf 66524279119897) (lf 436900847076180000) (lf 100066161770526)) (node (lf 3394471143134332141588) (lf 125358554317000) (lf 130307900154029) (lf 13825065027)) (node (lf 127005338443943) (lf 4058707078566841466894) (lf 66528305946681) (lf 15704457322)) (node (lf 792729753094504590) (lf 118761685926038) (lf 3342691) (lf 792729753094504590))))) (node (node (node (node (lf 2617368583) (lf 1450033) (lf 53332287348809) (lf 3285391)) (node (lf 1220629) (lf 101717107974297) (lf 63229100089443) (lf 119857371365406)) (node (lf 103914386137229) (lf 118211393167559) (lf 7584211047) (lf 15704342595)) (node (lf 126456052383911) (lf 114363102478478) (lf 544999333566283832) (lf 16241328242))) (node (node (lf 1663131) (lf 92487031319405306755432466) (lf 67626206978131) (lf 126453501706256)) (node (lf 100066162573463) (lf 103366643826858) (lf 1892455) (lf 917539)) (node (lf 87971601793166) (lf 14564335817) (lf 62129454063665) (lf 119861129461846)) (node (lf 8560118009301034123400) (lf 114912858284177) (lf 563017031415988284) (lf 8560118009301034123400))) (node (node (lf 43433863667727) (lf 12685058227) (lf 68725987057755) (lf 15369175064)) (node (lf 119309428007061) (lf 12684992669) (lf 108807751456828358694338600) (lf 11677958190)) (node (lf 10805829789) (lf 15772262603) (lf 134156727894194) (lf 14630715482)) (node (lf 1053944579064430763) (lf 133055538430163) (lf 3293453) (lf 1053944579064430763))) (node (node (lf 97316511015053) (lf 101717107957911) (lf 6510338079) (lf 10469769244)) (node (lf 102815008792731) (lf 103366442483872) (lf 1062978719843958954) (lf 113262180548666)) (node (lf 1876137) (lf 15906513101) (lf 8121147447) (lf 16242221170)) (node (lf 8707709976289488486540) (lf 16443416725) (lf 3227973) (lf 8707709976289488486540)))) (node (node (node (lf 110512261177481) (lf 62125695672337) (lf 66526963769429) (lf 3219847)) (node (lf 116560313417877) (lf 12416622745) (lf 133606435250403) (lf 126454441230366)) (node (lf 6936696433977169445004) (lf 117661570236615) (lf 7449960527) (lf 1015875)) (node (lf 3825606697) (lf 53331750412365) (lf 8389615675) (lf 3825606697))) (node (node (lf 10537279629) (lf 133603213631667) (lf 4501428942383386017818) (lf 9664659472)) (node (lf 1253401) (lf 102816283967642) (lf 4353927053985891008550) (lf 11677491246)) (node (lf 18144022470681) (lf 14564270217) (lf 508967238012370992) (lf 126458199326806)) (node (lf 10994520702001000833058) (lf 114912656949392) (lf 1007711) (lf 10994520702001000833058))) (node (node (lf 96217938927759) (lf 12416622741) (lf 68725987057741) (lf 133051108442136)) (node (lf 7969822190145161576596) (lf 4228341791) (lf 1925227) (lf 117659958689846)) (node (lf 88521223381137) (lf 15772377291) (lf 68727597867123) (lf 15435874400)) (node (lf 4094042157) (lf 7852466261) (lf 3309861) (lf 4094042157))) (node (node (lf 97316510998665) (lf 101167352135830) (lf 6376054863) (lf 128653330300956)) (node (lf 120409073885339) (lf 811075) (lf 1941613) (lf 15369453626)) (node (lf 125356406571176) (lf 8707854109071898132620) (lf 7986798679) (lf 128658296356966)) (node (lf 4058562945784431853606) (lf 4353854988144777773078) (lf 3211591) (lf 4058562945784431853606)))) (node (node (node (lf 1171597) (lf 97318524493969) (lf 53332287234073) (lf 95667175669776)) (node (lf 47832447000599) (lf 67623924949035) (lf 827491) (lf 10604183582)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 7449731119) (lf 13825253454)) (node (lf 11342766217) (lf 62127843434513) (lf 8255266907) (lf 11342766217))) (node (node (lf 13758603405) (lf 133053390700723) (lf 120960977617098) (lf 95667712540696)) (node (lf 101715094462613) (lf 68723570860061) (lf 127558852591782) (lf 11677728814)) (node (lf 53328528793625) (lf 58829979639883) (lf 67627817787443) (lf 14362280022)) (node (lf 129204361732267) (lf 63228026216531) (lf 974911) (lf 129204361732267))) (node (node (lf 13892837519) (lf 9002857885867424759956) (lf 121510666338508) (lf 10469269532)) (node (lf 1269787) (lf 1548473) (lf 4501501009324950700074) (lf 15369420854)) (node (lf 725166411895472272) (lf 6241787981) (lf 112434528969722038816768052) (lf 983136)) (node (lf 11879686315) (lf 14832804051) (lf 3326251) (lf 11879686315))) (node (node (lf 6493974569610265067656) (lf 66524279136309) (lf 53332555735073) (lf 10469998620)) (node (lf 14698373275) (lf 1876169) (lf 68726792233005) (lf 133053390143546)) (node (lf 88859811084653856798556166) (lf 61028197556295) (lf 66528440295513) (lf 15436054630)) (node (lf 97318524510375) (lf 119311441649815) (lf 3318163) (lf 97318524510375)))) (node (node (node (lf 1269903) (lf 797232803100295312) (lf 119311441666201) (lf 117657408552976)) (node (lf 100615985504407) (lf 4501284809600976371738) (lf 1876195) (lf 786467)) (node (lf 88521357615255) (lf 14027399367) (lf 62129856913489) (lf 13825343566)) (node (lf 15637815465) (lf 62127843385361) (lf 68727732084829) (lf 15637815465))) (node (node (lf 1171471) (lf 7852204085) (lf 120410617757850) (lf 113259898847256)) (node (lf 119309428007063) (lf 12685107373) (lf 62129454243913) (lf 128654538260526)) (node (lf 53328528777233) (lf 129206509478091) (lf 4501537041969656250418) (lf 126458467762266)) (node (lf 12550791339) (lf 133605361361107) (lf 549504033107984446) (lf 12550791339))) (node (node (lf 1187857) (lf 4353710855362368126998) (lf 121510263619740) (lf 10469531676)) (node (lf 32437673615379) (lf 12416589985) (lf 130307900334251) (lf 133053121708086)) (node (lf 811043) (lf 14832738507) (lf 134705476960436) (lf 15705350250)) (node (lf 12685025453) (lf 16443449557) (lf 3309885) (lf 12685025453))) (node (node (lf 7674638256168252850312) (lf 66524279021593) (lf 436900847076114464) (lf 102265185058846)) (node (lf 86322065875085) (lf 1630279) (lf 130307833233612) (lf 14362001475)) (node (lf 127005875314855) (lf 4058707078016750108686) (lf 545000433883349080) (lf 15704490090)) (node (lf 96768768688294) (lf 118761685827734) (lf 3309929) (lf 96768768688294))))) (node (node (node (node (lf 4765048839) (lf 62125695688749) (lf 66526963769431) (lf 3309941)) (node (lf 99516339658901) (lf 12416639145) (lf 106993846205060452603936802) (lf 10603986974)) (node (lf 121506572181645) (lf 127007486189767) (lf 7584211023) (lf 917571)) (node (lf 126456052433063) (lf 114363102445710) (lf 8389615731) (lf 16241361010))) (node (node (lf 1663147) (lf 102816619602099) (lf 4501428942933745877066) (lf 128652524994576)) (node (lf 117658348617879) (lf 103366643826842) (lf 4353927054535982596166) (lf 983075)) (node (lf 87971601760398) (lf 15638077641) (lf 508967238281003088) (lf 14362083414)) (node (lf 1400875) (lf 114912791199944) (lf 563017030879117372) (lf 1400875))) (node (node (lf 10671497359) (lf 12148170901) (lf 53332555816989) (lf 126454038577176)) (node (lf 119309428007049) (lf 851282596235411612) (lf 128108608430249) (lf 102266795671606)) (node (lf 88521357598865) (lf 129207314800843) (lf 134156727763122) (lf 14630748250)) (node (lf 1417261) (lf 1744981) (lf 3178789) (lf 1417261))) (node (node (lf 97316511015049) (lf 101717107859607) (lf 6376087639) (lf 10469810204)) (node (lf 120407194837147) (lf 581699) (lf 129758144315562) (lf 117660227125306)) (node (lf 1482925) (lf 15906611405) (lf 7986896999) (lf 983141)) (node (lf 1433647) (lf 1761367) (lf 3260741) (lf 1433647)))) (node (node (node (lf 110512261243017) (lf 11879702701) (lf 53332287332377) (lf 83572547584016)) (node (lf 1237015) (lf 12416524441) (lf 128658297356515) (lf 128653464518686)) (node (lf 8117288054694580748428) (lf 126457663258823) (lf 7449960495) (lf 117661569302606)) (node (lf 7046832169) (lf 53331750412361) (lf 8255332459) (lf 7046832169))) (node (node (lf 11611021453) (lf 102266796671155) (lf 121510733439179) (lf 9664692240)) (node (lf 3246879176145877778452) (lf 1548349) (lf 127008828350631) (lf 113261375242286)) (node (lf 18144022470673) (lf 15638012041) (lf 508966138500743216) (lf 128657222615126)) (node (lf 10994736881380184383522) (lf 1728595) (lf 1007679) (lf 10994736881380184383522))) (node (node (lf 113810124972175) (lf 16443187381) (lf 68725987057693) (lf 10201530392)) (node (lf 7969822186296669536392) (lf 4228309039) (lf 67627280850987) (lf 119858981978166)) (node (lf 10805813401) (lf 1679437) (lf 66528306159669) (lf 15704342624)) (node (lf 7315267629) (lf 5973385237) (lf 3326245) (lf 7315267629))) (node (node (lf 114910844559501) (lf 101167352037526) (lf 6376054815) (lf 10469900316)) (node (lf 12550660251) (lf 11953940565911115726914) (lf 68727060930667) (lf 126456320278586)) (node (lf 1368103) (lf 1695823) (lf 7986798647) (lf 15435956326)) (node (lf 4058562945784431853582) (lf 4353854988144777674774) (lf 3162443) (lf 4058562945784431853582)))) (node (node (node (lf 1269901) (lf 11879702673) (lf 66526963769369) (lf 100065222246416)) (node (lf 30238650327059) (lf 4501284810151336230954) (lf 860261) (lf 10604216350)) (node (lf 8117414157133615890572) (lf 5973352521) (lf 62129856946281) (lf 15369617486)) (node (lf 15637749927) (lf 62128917192781) (lf 8255266875) (lf 15637749927))) (node (node (lf 95118293082253) (lf 1482805) (lf 990912328639266970) (lf 100065759117336)) (node (lf 119307280507029) (lf 68723570745373) (lf 127008761233574) (lf 11677769774)) (node (lf 53328528793617) (lf 12175256455500821782594) (lf 4501537042520553046098) (lf 14362312790)) (node (lf 12550774955) (lf 102158438020455122562727954) (lf 909407) (lf 12550774955))) (node (node (lf 13892968591) (lf 1499191) (lf 995415378645057692) (lf 95667980976156)) (node (lf 32437673631771) (lf 12685025441) (lf 4501501009324950503466) (lf 126456051843126)) (node (lf 319523) (lf 7315529805) (lf 112434676543674628493180980) (lf 1015904)) (node (lf 12684992683) (lf 16443416787) (lf 3309875) (lf 12684992683))) (node (node (lf 7674566190327676371080) (lf 66524279136297) (lf 53332287299617) (lf 10603487262)) (node (lf 981886983952629915) (lf 1745101) (lf 110016382146554406048989228) (lf 12483231802)) (node (lf 88859811120682653817520134) (lf 4058707078566841499718) (lf 66528306077785) (lf 15704391786)) (node (lf 97318524510351) (lf 118211661586583) (lf 3162467) (lf 97318524510351)))) (node (node (node (lf 1400975) (lf 1466419) (lf 119311374647496) (lf 119856431841296)) (node (lf 118208171548823) (lf 103916399648923) (lf 1908965) (lf 1876003)) (node (lf 88521357615247) (lf 14564270279) (lf 62129856913457) (lf 133054732320846)) (node (lf 12416524425) (lf 62128917192721) (lf 68727329366109) (lf 12416524425))) (node (node (lf 25840603766799) (lf 7852236853) (lf 1810525) (lf 117657945423896)) (node (lf 119307817394325) (lf 12685107357) (lf 66527500755017) (lf 11677859886)) (node (lf 53328528744465) (lf 13893214411) (lf 134706483716275) (lf 128657491050586)) (node (lf 129205167055019) (lf 133605361377491) (lf 3293443) (lf 129205167055019))) (node (node (lf 44532435656719) (lf 4353710855362368028694) (lf 6510338139) (lf 113260167282716)) (node (lf 50029859659795) (lf 1515697) (lf 129207851638955) (lf 12214796342)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 8121147507) (lf 917605)) (node (lf 15906250925) (lf 14564368533) (lf 3350935) (lf 15906250925))) (node (node (lf 7674638256168252833928) (lf 11511025036863824265240) (lf 436900846807679008) (lf 10603749406)) (node (lf 103914386186389) (lf 47834058006599) (lf 130307833233580) (lf 786499)) (node (lf 127005875364007) (lf 113813078204559) (lf 545000433883349048) (lf 16241279088)) (node (lf 96768768688270) (lf 118211594469526) (lf 3342697) (lf 96768768688270))))) (node (node (node (node (lf 92919001391241) (lf 62125695688745) (lf 53332287348761) (lf 3252619)) (node (lf 117108525703317) (lf 12416639129) (lf 106994141352965631956762658) (lf 10604027934)) (node (lf 121508719730837) (lf 127008023060679) (lf 7584210991) (lf 16241279043)) (node (lf 1384489) (lf 113813011087502) (lf 8389615723) (lf 1015928))) (node (node (lf 909820593553129612) (lf 133602945179827) (lf 4501428942933745877018) (lf 9664593936)) (node (lf 117659959230615) (lf 103366643761306) (lf 4353927054535982596134) (lf 100067235512366)) (node (lf 87421510402190) (lf 14027399305) (lf 508967238281003056) (lf 14362124374)) (node (lf 58827026571307) (lf 114912791199888) (lf 1007735) (lf 58827026571307))) (node (node (lf 11745239183) (lf 16443154611) (lf 68725718605853) (lf 128653061865496)) (node (lf 6789122479188201341064) (lf 4228341815) (lf 128108541542600) (lf 12214362166)) (node (lf 10805829785) (lf 14698537163) (lf 133605831098546) (lf 827488)) (node (lf 4094009387) (lf 6241820755) (lf 3195173) (lf 4094009387))) (node (node (lf 114908697059465) (lf 100617327796375) (lf 6376087631) (lf 15369207836)) (node (lf 12550643867) (lf 614467) (lf 1062978719843958954) (lf 119859250413626)) (node (lf 1876141) (lf 14832738445) (lf 7986896983) (lf 1876088)) (node (lf 26941189349415) (lf 65426915254355) (lf 3293509) (lf 26941189349415)))) (node (node (node (lf 109962438246537) (lf 97318524526737) (lf 66526426865689) (lf 85771570872336)) (node (lf 30238650343447) (lf 833265998702641304) (lf 133056343867619) (lf 10604118046)) (node (lf 8117414157133615939732) (lf 126458200129735) (lf 7449927759) (lf 119860592590926)) (node (lf 11879653543) (lf 62128917192783) (lf 8255332443) (lf 11879653543))) (node (node (lf 13758505101) (lf 133053122248883) (lf 121510733439131) (lf 85772107743256)) (node (lf 88520954929301) (lf 68723570860085) (lf 127558852821190) (lf 117659421818926)) (node (lf 53328528793629) (lf 8560262142083443769480) (lf 1990771) (lf 14362214486)) (node (lf 102816082665643) (lf 50033618231379) (lf 974959) (lf 102816082665643))) (node (node (lf 113811198713999) (lf 12685058197) (lf 121510733455517) (lf 10201563160)) (node (lf 7969822190145161576584) (lf 4228309023) (lf 61030076801099) (lf 12214599734)) (node (lf 10805813393) (lf 6241755211) (lf 68727597867093) (lf 917600)) (node (lf 7315365933) (lf 7852499029) (lf 3309863) (lf 7315365933))) (node (node (lf 114910844559497) (lf 100617260679318) (lf 6375989279) (lf 133051376877596)) (node (lf 14698143899) (lf 1679561) (lf 68727060930637) (lf 128655343566906)) (node (lf 30239724199943) (lf 61028331806795) (lf 7986667575) (lf 133056342933606)) (node (lf 4058562945784431820814) (lf 4353854987594686316566) (lf 3244369) (lf 4058562945784431820814)))) (node (node (node (lf 1400973) (lf 11879686289) (lf 66526426767385) (lf 102264245534736)) (node (lf 30238650327047) (lf 4501284810151336230938) (lf 893029) (lf 13825064995)) (node (lf 1302559) (lf 7047094345) (lf 62129856946257) (lf 126457662455886)) (node (lf 12416589993) (lf 62127843418129) (lf 8255135803) (lf 12416589993))) (node (node (lf 112710479126669) (lf 7852171315) (lf 120960977617050) (lf 102264782405656)) (node (lf 101715094462601) (lf 11658617006051033448476) (lf 1908841) (lf 15369355310)) (node (lf 18143888220177) (lf 12175328519691929477186) (lf 4501537042520553046066) (lf 14630518874)) (node (lf 129205167038635) (lf 120410953392339) (lf 909375) (lf 129205167038635))) (node (node (lf 113811198828687) (lf 65424633258023) (lf 121510666338460) (lf 100066027552796)) (node (lf 50029859676187) (lf 1548465) (lf 4501501008774590709802) (lf 128655075131446)) (node (lf 352291) (lf 7315628109) (lf 134706483601589) (lf 15436914790)) (node (lf 11611234445) (lf 14295916693) (lf 3211577) (lf 11611234445))) (node (node (lf 7674638247921714299016) (lf 66524279136281) (lf 436900847076180048) (lf 95668115193886)) (node (lf 1286173) (lf 1876173) (lf 110016824868412175078228012) (lf 12483264570)) (node (lf 100617059377319) (lf 4058707078566841499662) (lf 66528306077753) (lf 133056611369066)) (node (lf 97318524477583) (lf 118761685926086) (lf 3309923) (lf 97318524477583)))) (node (node (node (lf 1663119) (lf 63225878454323) (lf 119311240331416) (lf 9664462864)) (node (lf 118209782161559) (lf 102816351084699) (lf 1941733) (lf 15435874339)) (node (lf 720663361889681550) (lf 15638012103) (lf 62129722695761) (lf 13825409102)) (node (lf 15637881001) (lf 101553901283135817486237712) (lf 563017031416119388) (lf 15637881001))) (node (node (lf 43432789811215) (lf 7852171285) (lf 53332555817045) (lf 119856968712216)) (node (lf 101715094446217) (lf 103916399599773) (lf 66528037642313) (lf 133052584837166)) (node (lf 88521357631641) (lf 129207314784459) (lf 133605898215603) (lf 14630649946)) (node (lf 15772016811) (lf 119861130461395) (lf 3326211) (lf 15772016811))) (node (node (lf 44533509529617) (lf 4353710854812276670486) (lf 6510338135) (lf 117658213859356)) (node (lf 50031738740763) (lf 1515681) (lf 129758144512202) (lf 12214829110)) (node (lf 1417385) (lf 13758980237) (lf 8121147495) (lf 1876080)) (node (lf 15906349229) (lf 16443482325) (lf 3178821) (lf 15906349229))) (node (node (lf 3422724115) (lf 11511308765289616048152) (lf 436899747296051232) (lf 113260301500446)) (node (lf 103914386186381) (lf 56630687948871) (lf 130307430383788) (lf 1876035)) (node (lf 100067236446375) (lf 114363102478534) (lf 545000433883217976) (lf 983152)) (node (lf 96768768655502) (lf 1777753) (lf 3244397) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aca3c4c3bd07ed 0xdd23c5c61f0412 0x1e361c7850508c2 0x1e3e28185050e2d) (w 0x141c35c804f0c45 0xbac25247918a06 0x56c253479385ca 0xc8c17c479582aa)) (q (w 0xe1c18d83828f2f 0x1e6e2af84a48f33 0x1e763b685070d71 0x1e7428185110d79) (w 0x1e7e0b884aa8f3b 0x1e863a584b90ea5 0x12e43d1c4150c89 0x1d3c20a86488f4b))) (q (q (w 0xe841c147a78efe 0x1e8c3a547a9809e 0xc8c20f47a38ee2 0x1eb624584ae8f57) (w 0x15ea3d7c41b05f1 0x11f23d8c4b90abe 0x165c2dd47b388c6 0x1db41ce86228f6b)) (q (w 0x1a3c1ce86108f6f 0x1eee28185ba8f73 0x9a43dec16d094d 0x1f061a284328f7f) (w 0x1e5a3e1c1950991 0x1f1e1c287c586b2 0x1f261d083a305f1 0xc3a3e5c2fb07d1)))) (q (q (q (w 0x17fa3e6c3870f32 0xbb427b85e30c0e 0x17fe0de820089ef 0x19b23e7c38908f9) (w 0x19ea3e8c73f088a 0x15fa3e9c677037a 0x4f423e47d584e2 0x158439547d7873a)) (q (w 0x14243b647d98abe 0x117c39147db8a02 0x15ac39947dd88ba 0x1cda3efc7d90ee2) (w 0x1f763ee872508ca 0x1f8636085610d5d 0x1f8e2b0856f0db9 0x1f8c39985630d95))) (q (q (w 0x1f1e3e383868fc7 0x1f962af85630da9 0x1f9436e856d0ee1 0xe1c00d84388fcb) (w 0x1a0a3f4c3470fcf 0x1a123f5c45d08c6 0x1fae3f5873708d2 0x11f23f6c1a903d9)) (q (w 0xc2439d47ef880a 0x122c39d47f18e46 0x1fce2ae855f0e82 0x15023fac0a1024d) (w 0x1fde1dc83f907b6 0x16823fcc24d0ab5 0x149a3fdc551055e 0xfea3fec2070982))))) (q (q (q (q (w 0x12a23ffc31b0646 0x12e42c048018972 0x1392402c55f1007 0x20260fe8807803e) (w 0x492405c2410459 0xd14335480d85be 0x12c2407c6610cba 0xa2c0b5481182fa)) (q (w 0x205604e81249027 0x48404d809d0d95 0x206602b8122902f 0x11ea40dc0510d4d) (w 0xb1c33d481d88c6 0x1b9c2c486f6903f 0x39c07486e69043 0xbb42e085e89047))) (q (q (w 0xc241bf48258b9a 0x204e1468812904f 0x1c3a3d7c4190f5d 0x14c388482980a6) (w 0x117c029870c9057 0x11ac392482d9056 0x20b6416882f88c2 0x20c6357845f0d65)) (q (w 0x20ce3aa845d0e89 0x1e1a41ac21d052d 0x20e639a88378ac2 0x1b2241dc22104bd) (w 0x1a0241ec71f0ac6 0x7f241fc6790ade 0x101436e48418362 0x171a421c6cf0d96)))) (q (q (q (w 0x171e0ae85d70c16 0x175e39285610ea5 0x3b4422c0530245 0x2126106816a908f) (w 0x7f2425c7690d86 0x16142d1484d80ae 0x212c10886c2909f 0x2146394816a9097)) (q (w 0x5aa429c5df05d9 0x158437a48558ed2 0x158434948578dca 0x158c34948598d02) (w 0x141433f485b8cf2 0x17042e6485d8d1e 0x15410045c182ba 0x217e1a384388b9b))) (q (q (w 0x1a12430c0510245 0x150a431c46d08be 0xa8a432c49b0942 0x1b92433c2a50042) (w 0x1aca434c6e908be 0x144093486b8376 0x1392437c0ed10db 0x15c0934871837a)) (q (w 0x1b3c2b1875290e7 0x21de24584e090eb 0x109a43cc45f08f5 0x1541c2487b8766) (w 0xf84083808a90fb 0x7c1bf487f849e 0xb2c3544881870a 0xb2433d48838cee)))))) (q (q (q (q (q (w 0x1ca2441c88305a2 0x10ca442c7670ac2 0x14043464887868e 0x5f425948898d1e) (w 0x22360be82009117 0x223e345850f0cfd 0x224633f850b0d19 0x802449c5850b75)) (q (w 0x200434748958376 0x1a2c34785030d16 0x1c942318680912f 0x118c345486390c6) (w 0x120c34648998e96 0x120c3a6489b8d22 0x227644d84630ea2 0x1d2244fc2450115))) (q (q (w 0x432450c68908c6 0x157c44b48a388a2 0x35c39b48978d26 0x12842a048a58cc6) (w 0x6ec0fe48a78936 0x7ba455c0551153 0x140c3ba48ad85a2 0x89415148af8a12)) (q (w 0xd641d548b18572 0x22ce1c283870646 0x22d63ba850d0d79 0x22d428385010d75) (w 0x8c2728490916b 0x1abc20286c0916f 0x1acc286874c9173 0x1d5422387369177)))) (q (q (q (w 0x77c27248bd8cc6 0xd8c27f48bf83aa 0xbd41d548c1893e 0x152c2bf48c385e2) (w 0x231e049825c918b 0x232615981a90531 0x232e0af8165051d 0x15fa466c3ad0875)) (q (w 0x88414b48cf8812 0x5c00e807291a3 0x235627684d291a7 0x48246bc4b90a49) (w 0x1cea46cc09d027e 0x14d246dc6cd02e2 0x10542bf48dd875a 0x2386276859e91bf))) (q (q (w 0x14a2471c2210a6d 0xe12472c39d0412 0x92415248e78712 0xacc2d248e98482) (w 0x1c44233873691d7 0x23be2a5869291db 0x22a478c5ab0a6d 0xcac00748f387ba)) (q (w 0x23de0a3863a91eb 0x213a477c8ef0d29 0x105423f48f98566 0x23f610e825e91f7) (w 0x237a47fc39d0a51 0x13b42d248df84ee 0x240e2a585389203 0x972482c3d308b5))))) (q (q (q (q (w 0x6a4360490782da 0x118438e49098dea 0x1184364490b8ea2 0x118438f490d8d9e) (w 0x11843aa490f8ea6 0x3c421b49118e42 0x1174230870e9227 0x9dc2bf48ed91da)) (q (w 0x245e0b881f0922b 0x137a48cc4eb0b49 0x126c247491b868a 0x88415586e8891f) (w 0x8c274491d843a 0x198a490c021123f 0x51c320492391f2 0xe1a492c75304ee))) (q (q (w 0x24642724927868a 0x7400f84e89233 0x1c4422f870c9253 0x20bc3ee83451257) (w 0x24be1ce852c925b 0x24c623084630cfd 0x24c4388846f0d09 0x24ce3f583451263)) (q (w 0x14aa49ac1bd03f9 0x118c33c4937873a 0x88429d49398d9e 0x24f627585289277) (w 0x24fe010801d0245 0x10ea4a0c20903d9 0x20bc495494381de 0x25160b881ee9257)))) (q (q (q (w 0x9dc4a3c08f04b5 0x1acc23186769293 0x1d34231868c9297 0x7540ed81fc929b) (w 0x253e0c781fc83ab 0x11fa4a8c3ad0a75 0x16ac26b447f873a 0x87412c49538b6a)) (q (w 0x16e42da81ec92ab 0x2566029890c92af 0x256e37184610dd1 0xdb4415845d1051) (w 0x1174374482991da 0x117439d495d8dce 0x117439e495f8e96 0x118438b49618e9a))) (q (q (w 0x118447b49638e96 0x23de487892504ee 0x17b22f8c6090be1 0x152c39045ed8c12) (w 0x259e1a2843a92cb 0x25a6190831f0345 0x15f24b5c5b11005 0x6a40f5496d8a92)) (q (w 0x254e0d4895292df 0x14a24b8c3bd0875 0x644135497389da 0xc241c349758302) (w 0x25e600d838292ef 0x48a4bdc4b90af9 0xbe24bec1fd0042 0x15c1c1497f87b2))))))) (q (q (q (q (q (q (w 0x260e01281fc9303 0x10da4c2c54b0a69 0xf4c17c498786b6 0x262e2a5857c9313) (w 0x14e24c6c171094d 0x8c21b498f8442 0x264e1de89918866 0x149a4cac0230865)) (q (w 0x16d429549978972 0x266e0df82009333 0x1fb24cec4ed0a49 0xe1a4cfc5b90b6a) (w 0x25d413749a180ae 0x864008807492eb 0x156a4d1c04500f2 0xb0c08549a584a2))) (q (q (w 0x11409149a78062 0x26ae25c852a9353 0xaaa4d6c20903dd 0xaec15349af8456) (w 0x2096412815c9363 0x1aba4d9c5490b45 0x197a4dac6ad08d6 0x97a4dbc72301b2)) (q (w 0x26e60b885b10b72 0x26ee35784650d61 0xbe2246c49b0919 0x1d32005c1630016) (w 0x1aca4dec71908c2 0xc2a4dfc6ad08c2 0xbd422c49c1863a 0xe7423e445788ae)))) (q (q (q (w 0x270e011838688b3 0x15024e2c3bd07f1 0xeec21b89c787be 0x272e1a2837e9393) (w 0x27362d585a707d5 0x11e24e7c21503f9 0x261c21d49d1887a 0x237e2b188de930f)) (q (w 0x123a4e9c22b0a8d 0x15742dd49d5895a 0xc9418d84b293af 0x14141c7837693b3) (w 0x140427684d093b7 0xc8400844d18b0e 0x10a24efc19d13bb 0x35c21449e181be))) (q (q (w 0x138a4f1c5930666 0xc8c3e282f906c6 0x91c12882a289c7 0x279e1c8847c93cb) (w 0x12e44f4c4150b01 0x24420383ec93d7 0x27be008807c93db 0x10a24f8c30907f9)) (q (w 0x8024f9c5890886 0x8c4bc494f929e 0x27d628985ba92f3 0x1ae44fbc55f0b75) (w 0x51409249f98f3a 0x150a4fec04d13f7 0xe6429249ff8456 0x38c09144bb8976))))) (q (q (q (q (w 0x280e07281229403 0x14924fec09d13f9 0x24c1f64a05871e 0x282604683ec940f) (w 0x282e01f839106ed 0x2812506c09907d9 0x111423c4a0f8972 0x284e50686769423)) (q (w 0x26ba50ac5890d85 0xe3423e4a178382 0x286e20a84789433 0x1b0c50ec44308f1) (w 0x28861c88612943f 0x111c15681130ca9 0x167a511c59f0b42 0x113423c4a258886))) (q (q (w 0x1b0a514c12f144f 0x17a41764a2b8886 0x28b62c585ba8bd3 0x1a9a517c2cf0d4d) (w 0x4cc50f4a31941a 0x1af250fc67708d2 0x287c3194a338f62 0x28d61fc8419143f)) (q (w 0x287e51a809f143d 0x4941c181490755 0xbd450f80530142 0x28d625c879a943f) (w 0x18ca51bc6bd0f3a 0xffc20a83f9013e 0x287e36086b3143e 0x16242a484eb1449)))) (q (q (q (w 0x1ae2512c6b30d86 0xb3c4a34a37946e 0x28e60298126928f 0xff451dc2fb146d) (w 0x28fe0298386947b 0x106451e83f30146 0x28f651285410902 0x11ea51dca3b07ed)) (q (w 0x28f451d4a418712 0x1b0451285410902 0x16ea50fc6b1143e 0x110c23b4a258b12) (w 0x235a521c6c3147b 0x235e35c86bd0f3a 0xdfc45c83891485 0x287c4dd86b3061e))) (q (q (w 0x143c50749bb8d62 0x1b0427586bd141f 0x12e42524a1f8d66 0x26ec50f86ac9487) (w 0xacc14b49bb8d72 0x1aa4441858b143f 0x34c077821d01e6 0x1b0c2a280e90caa)) (q (w 0x26ec21d843307be 0xfdc1a4830c9377 0x8c2c48a22948b 0x13ac3588a238032) (w 0x1b0c1ef83e30a92 0x26ec1a584d90a82 0x26ee51986b889b3 0xa5a523c01f0245)))))) (q (q (q (q (q (w 0x1492524c2b301b2 0x5441d54a4b8712 0x293e1c48476949b 0x1b02528ca0f0d81) (w 0xbec3cd4a53946a 0x295651686a88f37 0x13fa52bc4091229 0x288c2744a5983b2)) (q (w 0x1adc17a84eb14b2 0x1b0c1ef83e30a92 0x288e26c848b0a82 0x13a425783490615) (w 0x288e51186b094b3 0xf7c51189951391 0x136626c848b0a82 0x167a4cac30d07ed))) (q (q (w 0x1b0c2a089c98a92 0xdfc17d8a529447 0x294e35c879d0d7a 0x1af45298a510d59) (w 0xc3c1bf4a518d72 0xe7409a847a94a7 0x14c02486770c26 0x294252dc45d0706)) (q (w 0xd742758a230902 0x1b0c221858906c6 0x288e35b84d905f2 0x11e2528c3ff08ed) (w 0x6041344a5d87fe 0x288e51186b294bf 0x1a9a530c09107d9 0x298e44182cf0456)))) (q (q (q (w 0x299613481610301 0xd7451184330d61 0x1adc26c82f906ca 0x299e0e0822c9447) (w 0x156a534c4b102f6 0x29ae2a08547048e 0x13645118a6d8916 0x37c21344d98d6e)) (q (w 0x296c50286ac9447 0x13ac1b186c30886 0x1acc36084b90f3a 0x294a52dc6b90d7a) (w 0xee450286ad1496 0x1b0425c8a5b05f2 0x13ac35b86bd0f3a 0x292e35986b909b2))) (q (q (w 0x1b0c2c484430849 0xeb422e8a4b0662 0xfa2525c6b309b2 0x294c3564a5b88be) (w 0x1e7436084b9140a 0xbe41ae83630d7a 0x292c35883bd0776 0x136427586b70d66)) (q (w 0xc341fd4a4b8d72 0x18242ef4a6f8142 0x9a22efc2ed0bea 0xe3c23b4a71850a) (w 0x10e253ac6ad14e7 0xbb253bc4e90042 0x209c53a45e38bc6 0x110c22e8421077e))))) (q (q (q (q (w 0x15cc2924a758d86 0x12c4113817e94f3 0x29a253dc4c902d6 0x299a534c1610916) (w 0x65425a83f504da 0x29ec0b0881314d2 0x105431989c90a86 0x16242218a751172)) (q (w 0xd8c27c84e90d86 0x13ac35b82f906ba 0x1af4525848b09b2 0x132452c49c98d82) (w 0x12d252cc15f03b2 0x29ec53481950f96 0x122c274845d0d6e 0x299e18584ae8f97))) (q (q (w 0x14141c78525096e 0xd243e54a698d5a 0x1af41d684eb14d2 0x150c45c87e10d5e) (w 0x27241dc8a5907aa 0x1adc525848b09b2 0x12bc3e184b48f97 0x1f8445c8a5a8f87)) (q (w 0x1f2c35883bd0d5e 0x1f0c17d84d9075a 0x1acc35b8a4b0916 0x13a400e838289b3) (w 0xd0c27347cb8692 0x272621e847689cf 0x11e2525c44308f5 0x15b42dd4a598272)))) (q (q (q (w 0x29a606f829a94b7 0x29d61c7845f08ed 0x1aa253dc79d0b75 0x157c2dd82c70382) (w 0xbe419d84e50d82 0x107a53ec4d90d6e 0x1e6c1fb83fd013e 0x11742c48a7d0d4e)) (q (w 0x120435986c10972 0x1adc17c833b09be 0x844c3479b89b2 0xcec272879b0d62) (w 0x1e6e35b82f909b2 0x10ca2f3c5e705d9 0x10f422186b1067e 0x26fc4ca83ff14e6))) (q (q (w 0x1ae4359879b0d5a 0x1e7435e86b705f2 0x162423485ba8f37 0x294a53fc2cf14fb) (w 0x29cc356833b149e 0x1abc23288b90886 0x1adc35e82f90d66 0x22e45394a818f36)) (q (w 0x294c35986ad136a 0xcfc219843d06c2 0xbe43cd8a810d62 0x1e6e36186bd0d6e) (w 0x10ea27bc1cd09ed 0x8421d49b581e6 0x10ec14f8a549503 0x165c4f04a5589ca)))))))) (q (q (q (q (q (q (q (w 0x165c06c842893c3 0x291652284de9507 0x149253ac44314e9 0x16244fc4a8589de) (w 0x1abc45c8a7493f3 0x298e531867694eb 0x1af2543c2c70d51 0xeaa53ac6b314ea)) (q (w 0x2a265298387009a 0x298c51b82fb0692 0x1ab43cd82f513f2 0x15142a0848114ea) (w 0x69414a4a758d82 0x29d653a86c29517 0x1384546c02509bd 0x2a460768120951f))) (q (q (w 0x22e45194a938136 0x1b0453a85490d66 0x14f45224a338d72 0x120451d86c08a7b) (w 0xd2451f4a3b8a82 0x2872522ca3705f6 0x1ab452286770266 0x110c36086bd14e6)) (q (w 0xffc3d786330d66 0x1adc2a084811476 0x28ee519879b05ea 0x28da517ca2f0ced) (w 0xfdc2a382fb0902 0x136451d83db0a7a 0x1b0c51986c10f36 0x283c2ce87b08a7b)))) (q (q (q (w 0xbec5444a0f94e6 0xd1452a8a63146e 0xbd426c8a0f0d5a 0x12042a286b90abe) (w 0x1ac435988b90a82 0x1af43cd86c10a7a 0x1af2507c6c30f3a 0x1ab417f86b30f1a)) (q (w 0xf7c21987c10662 0x1ac435c879b141e 0x2652507c6af0a7a 0xd2c2194a338f82) (w 0x1ac4507899507b2 0x295251bc79b0a7a 0x1b0c14f80ef1106 0x28dc1a284e50876))) (q (q (w 0x1b042af84d90f3a 0x151429e86b10d72 0xf6c1ef8a32853f 0x14f43588a0f053e) (w 0xd144a1429f8f36 0x1acc4a5845d0d62 0xa9214fc29f137e 0x1e6e071853d857a)) (q (w 0x2a32507c30907ed 0xa7c519c8770916 0x6c092429f89b2 0xde251dc121146f) (w 0x12842ac4a4585f6 0x1fe625087f88ab3 0x1e3a2adc4a10ab5 0x127426347918f22))))) (q (q (q (q (w 0x132624e84c8898f 0x13ea27fc49f09fd 0x127c27e44fb893e 0x20a641487ea89fb) (w 0x15524d2c3df1349 0x162c3fd45558932 0xcde17383368ff7 0x6b219ac2e70669)) (q (w 0x125426141ad82ae 0x154e24c85528987 0x13d20acc1590445 0xba41da4223892e) (w 0x55e0ab81aa876b 0x5ca0bac15502e9 0xb94180415582aa 0x6ae0ad848682e7))) (q (q (w 0x1222180c15b0909 0x20b4431448582b6 0x12264ac8938890f 0x27ca27ac0511335) (w 0x23dc498482d88ba 0x23c62b488f091ef 0x97a464c58b1191 0xb3c4a44959858e)) (q (w 0x27ce167825a9293 0x109252ac45f07d9 0x118423e4a638b12 0x2a2622e8a1c94eb) (w 0x14924f6c46313d9 0x11742134a8d8a06 0x28362b78a0c952b 0x281a44bc8970d15)))) (q (q (q (w 0x15bc2dd4a07880e 0x29e62d78a78952f 0x22dec5bd0001 0x17140ae40018b7e) (w 0x17162e4815c8b7f 0xbb20aec5cb02b9 0x179417645c98bc2 0x172e30485f485db)) (q (w 0x178a2e4c60b0b91 0x180c2e245e18c0e 0xbb630182ec8b8b 0x16f22e1c5f30b85) (w 0x17cc2f345bd8be6 0x17462ee85d08bc7 0x22e9c5dd0ba5 0xbac0d540018bba))) (q (q (w 0xc0617583008357 0x6aa242c2eb0909 0x124c18041ab8926 0x121624984848603) (w 0x2692248c49b0921 0x141c3fe45dd8942 0x179e16488c88bcb 0x27822f9c46113b5)) (q (w 0x8445b45f588d2 0x181e2368a0c8c07 0x281a304c55f13d5 0x14c1c1460b8ade) (w 0x22de2c985ba8ffb 0x294a464c3151049 0xf4c4e349a58672 0x150c1ea8546938f)))))) (q (q (q (q (q (w 0x278604c89f293b7 0x22da4f5c33309a1 0x22d42dd4a078a16 0x2a6628585ba941b) (w 0x2a6e35d84d10d79 0x48a54ec5870b75 0x111c4f14a9f81da 0x2a8e2ad85449543)) (q (w 0x219a4f5c48113d5 0x22d445b4aa58456 0x158c2dd48b78d76 0x2aa61d68544954f) (w 0xfaa555c33106ed 0x161c5064aad875a 0x298e1998a62955f 0x1492558c0d9084d))) (q (q (w 0x13ac2924ab38a0a 0x2ade0ec84fe956b 0x2aee26f8ab989d2 0x16ea55ec58f13ad) (w 0x178c3004abf8a0a 0x10e20e7c1cf0446 0xd1421c4223948e 0x291e2a587b08c03)) (q (w 0x1af2560c3ad07d1 0x8c41344ac3957e 0x2b1e28085ba958b 0x25e421c83451419) (w 0x2b2e07781229593 0x2b36285833306e9 0x209247cc44711f1 0x16ea412c4f109de)))) (q (q (q (w 0xd1455d4acf8b1e 0x35c22384269577 0x15742c78abe95a3 0x2b5635b816a95a7) (w 0x1b0256bca730d79 0xeb42124ad395a6 0x2b662a5859e884b 0x1304295818b0af9)) (q (w 0x2b762c48ac295b7 0x1af256fc3c307ed 0x28cc35d4ad395a6 0x29e435c84eb09da) (w 0xe3c3618add0abe 0x1b0456986bf0d7a 0x137a539c6bd14e6 0x8ec2aa4a798916))) (q (q (w 0xfea569c57b0b02 0x28ac5394add813e 0xfb404083b49457 0x7c21c408187d2) (w 0x29ce3f08ac2876b 0x5aa570c0e90871 0xd2c5704ae38582 0x16ec28586bb15cb)) (q (w 0x10f4358844d0caa 0x13da573ca2b0d86 0x12e4292852b06ae 0x1afc2ae8ae689ef) (w 0x1b0421e8a731326 0x17f2539ca2b0d62 0x3a422d45fd8b82 0xbc414f4ae792e2))))) (q (q (q (q (w 0x2b5a574c6b714da 0xbc45734a7394e6 0xef414f834b05de 0x2b9e2a588e095af) (w 0x2712575c0e912e1 0x157435386bf013e 0x10543198ac30ac6 0x1ac453983ff1172)) (q (w 0x1b0a515c6c11456 0xd2c21c4a738b0a 0x29cc35f4ac381e6 0x227c0664a739456) (w 0xe3c09987b295db 0x5562e7815495df 0x122c2e7c1c109d1 0x1b0c2c586a90696))) (q (q (w 0x76417784fe95e3 0x122c53c84e909b2 0x28ac5788a7295e7 0x12d418f84b095e3) (w 0x2bd60af817e863f 0x1b0a57bc38f08f9 0x28ac57886bb0b0e 0x1aa42c586c295e3)) (q (w 0xa7c178855a95f3 0x151424684dd13ca 0x19dc518822b13a6 0x169c21b843301e2) (w 0x2bc457c86b905fe 0x28ac35788b914e6 0x156c3fc8a6489bb 0x177407582a49463)))) (q (q (q (w 0xbbc178854508b6 0x1aec354829f0456 0x2be636185870b16 0x28262d38a090241) (w 0x4a40a08a2114e9 0x1a9c17f8a131412 0x22e457886b915f2 0x116c07585a70d5e)) (q (w 0x1aec14f82ef05e2 0x1aa426e8a730b0e 0xa7e51586c30b16 0xa7a128c2510ab5) (w 0x2bc435c82ff1582 0x22e43578a2b0b4e 0x137650a86b0853f 0x8ba14fca2b053e))) (q (q (w 0x284e1538a098486 0x2b0c35d4a158556 0x1afc2c8858d0d52 0x288614f89931456) (w 0x1aea560c3310f19 0x2bc6361858715ae 0x29ca57cc2770c11 0xa7c5158a2115e2)) (q (w 0xa9a14fca2b09ba 0x28860e084dd81ce 0x2bcc57483310849 0xaec0db82a6884b) (w 0x29ce2c289d69457 0x2ba6178830715bd 0x14e2578ca250d61 0xa7c3594afb875a))))))) (q (q (q (q (q (q (w 0x2bf61158268853f 0xdda57fc08b01a1 0x15842dd4b018666 0x2c16226847a9607) (w 0x2c1e228844f05f1 0x2ada584c0e51351 0x2ade26f84e906ca 0x11ea585c5650b75)) (q (w 0x5041114b0d871e 0xec091422381ca 0x2c460bf84b0961f 0x11da3e2c3d10f89) (w 0x1e5a589c4490802 0x10ca3cbc3d906c2 0x8bc1514b158782 0x2c6600380ce962f))) (q (q (w 0x2aca416c0df1059 0x10ca559c38f09da 0x6aa58dc36506ba 0xd8417c4b1d8bbe) (w 0x2c8654e86ba963f 0x1ca2efc5df0909 0x8ac52f4b23806a 0x12142e585be964b)) (q (w 0x1340a081228b7f 0x2adc17a8b14964f 0xc242574b159576 0x2cae02681229653) (w 0x18ca596c3b307d1 0xf443e04b2f827a 0x2cce02483869663 0x2cd61ef83d50f81)))) (q (q (q (w 0x11ea59bc0490705 0x2cee1ce8b398276 0x2cf6413801f0709 0x3840914b3f8612) (w 0x2c561a28b149683 0x2d0e1ce8b370c25 0x167a5a2cb070871 0x15742a5857b0a2a)) (q (w 0x2d263ce8abc968f 0xffc4dd8a4f104d 0x1afc2a5829f0d5a 0xf6459849bb8d82) (w 0x2b662c28ad89663 0x2d2e14f8b3f0d59 0xc2456f80491185 0xe2414f86ad14a2))) (q (q (w 0x25da528c6b31696 0x1ab45288b4b8692 0x1ac43608b49053e 0x2bd427f4a518d7e) (w 0xd841d584e513b2 0x1fa4024801d013e 0x11dc1fd84150c66 0xc2436086b31376)) (q (w 0xd14413838912ee 0x1b0c14f86ad14a2 0xe2427588d68fd3 0x1fa424784df0f96) (w 0x1ab43608a51068a 0x2d1c36147e9853e 0x15742c78acf0d7a 0x1ab45a1847691af))))) (q (q (q (q (w 0x25e421c49bb853e 0x1af2567c34514a3 0x235c35883451376 0x293c14f86ad0d7e) (w 0x1b0435987e91172 0x235e1a388268fd3 0x1f0a427c54b109d 0x2b9c36149bb864a)) (q (w 0x1b0435d858d0d7a 0x17aa3f4c6bf0fd2 0x145c2cf45c98b92 0x9b22f5c54b08ee) (w 0xcc41c14af58302 0x2d2617d84a4968f 0x154e2f186050aa5 0x22025a6c35b12fd))) (q (q (w 0x1ab418484770712 0x10925a7c6b3053e 0x1f8445b86c30b12 0x2bce1a28af2884b) (w 0x17b40d583351535 0xe642a788530b96 0x13b423b859f072a 0x1ac457986bb0b0e)) (q (w 0x1ad42518b4f084a 0x14bc14f86ad0d56 0x1fa436086c30d7a 0x2b5c3e044258d66) (w 0xe245a146b5877a 0xa7c356834508ee 0x1aea54dc6b10d7a 0x157c4fc8a9b155e)))) (q (q (q (w 0x1acc36184250d72 0xc943e544258d82 0x1adc24587ad0f86 0xf2c2a949f98612) (w 0xd241c1423d847a 0x167a54dc0490797 0x2bc211ec5a5047a 0xa7c35686af0d6a)) (q (w 0x2b7235ac6c30fd2 0x158c35c86a70612 0x27e445b4aaf8abe 0x2abc18487890d62) (w 0xffc45c84150c66 0x1ad245bc29f0d5a 0x10543198aaf080a 0xa7c35683ff1172))) (q (q (w 0x109436088b70f3a 0x1b0c59086b30fd2 0x22e420a8633155e 0x1e7414f86ad07fe) (w 0x1acc3f48425116e 0xcec1bf44258d82 0x1fa601181228d6b 0x90c11648b7870e)) (q (w 0x2abe4bc812293f3 0x239a4c4c35b1311 0x152c2bd48e785f6 0x10f4074885e95af) (w 0x110c358844d0caa 0x1ab435984250d86 0xf441e1429f853e 0x12bc19487c2884b)))))) (q (q (q (q (q (w 0x2b7600d838690bf 0x2b4a578c36305f1 0x184a569c5e30c0a 0xecc1f54af388b2) (w 0x2d0e3ef85ba9643 0x42a48ac54b1229 0xc0c3c44b4f8582 0x2d4e18183f696a3)) (q (w 0x25625aac4450851 0xe745824b578442 0x2d6e513865496b3 0x14a25aec44d0b45) (w 0x53c5794b5f8b6e 0x1162579cb5b0252 0x129a597c09b165e 0x16cc4624b5b8902))) (q (q (w 0x2d8e026812496c3 0x20925b2c1a509a5 0x11ea5b3c5510a9e 0x12dc2954b69873a) (w 0x2db624587c296d7 0x2dbe2ad816509fd 0x1b7a5b8c45f08f1 0x2dd63668b739512)) (q (w 0x13925bbc9d10871 0x6ec1534b79837e 0x2df60228b4096f7 0x13ac27684e50dad) (w 0x14a41bb833116ff 0x82436c4b818a0a 0x2e1611c815c9707 0x1b625c3c09d0c69)))) (q (q (q (w 0x2e0c1c886df1702 0x14c00e86150d92 0x1224367803b008a 0x2e06222847a8913) (w 0x206a5c1c1bd0555 0x2dfc2d244898912 0x206e36c86df0566 0x1b744218415170d)) (q (w 0x8c222881a970f 0x1b342cb80e10cae 0x3b401086c501de 0x2e2624584e89037) (w 0x116240dc81b0d9d 0x101c5b84b8b882a 0x12fc260882496e3 0x25ce2808972971b))) (q (q (w 0x52430a847f0db1 0x1b7c0a18657089a 0x48c0948127170e 0x122636784891036) (w 0x206e203845f08f9 0x1b125c7c1c10555 0x161c4804b918b16 0x2e4e02a83829203)) (q (w 0x168a06dc0db0001 0x3742de423b8476 0xcee19d87a881bb 0xa9c2dec2430555) (w 0x2e56369816a8f53 0x1b625cbc0eb054d 0x4d422c4b998a0a 0x142c44086c89737))))) (q (q (q (q (w 0xf442a04b9d8dae 0xd241bf4b9f87b6 0x1b225cecb9d1743 0x2e765ce8ba39732) (w 0x28f25d2c1bf004d 0xffc51e4ba78b6a 0x6f41534a3d8b6a 0x2e7e2458b9e9753)) (q (w 0xe243678a3d0dbd 0x6c3e34a3d973a 0x1e5c59883450872 0x2e6436486d3173a) (w 0x2e6451e86cc9733 0x1b5c28086d8947b 0xe1a51eca3d1733 0x122c2714b9d80aa))) (q (q (w 0x6fc59887c10782 0x140436a86d70612 0xe0c3cb86d90a06 0x138e02a8a3d0da6) (w 0xffc2458b2d0db5 0x1b2c17d85b50b5e 0x6fc2748a3d0612 0x140c28086d50dae)) (q (w 0x138e27186cd0db2 0x28f64a781830401 0x138e27183491731 0x138c35385070db1) (w 0x2cb629789d489c7 0x2e8a5ccc4890cf1 0x15c1c244e389c6 0x2eb611482a29757)))) (q (q (q (w 0x1d403c819913b9 0xb0c1608b94975f 0x68419689ee9763 0x16ac23b49ef80fa) (w 0x29e42458ab89767 0x2ed62ba859e9573 0x2c825dbc17903f5 0x3642f34b218ace)) (q (w 0x1b641c986149773 0x2ef619984289777 0x2efe145828d1729 0x15525e0c30505f1) (w 0x175430281590b16 0x6c21d4159846e 0xdf443187eb07ea 0xb4c15342379262))) (q (q (w 0x9b413782410462 0x25c44a581711272 0x1fac00e801b00aa 0xc2444c837d02da) (w 0x8de11b88631262 0x24c4431830915b9 0x155609d865086fb 0xacc48c89011299)) (q (w 0x194407980210cf6 0x10ec21e8b070d2a 0xedc34785ab0866 0x228443187eb05f2) (w 0xe8c3f58931068e 0x134a2eac9310742 0x2cdc49846058352 0x10ec3f545d58baa))))))))) (q (q (q (q (q (q (q (q (w 0x24e60b681ee9233 0x175256ec48109ad 0x17563f58931068e 0xe1c3cb801b0869) (w 0x228459bc34706fe 0x218c1fb87eb1262 0x2f161b083aa9787 0xc0c2ea891912f2)) (q (w 0x221c43189311786 0x1fac1a387eb1262 0x23bc29a49199262 0x12aa29ac5ab0b62) (w 0x227429a4237846e 0x218c3f583bd0d22 0x1f2a29ac919075a 0xc0c17c891986c6))) (q (q (w 0x24c426f88631142 0x23044e54bc79266 0x137c27481d9178e 0x218c1de83b7091e) (w 0x2f2649987eb1262 0x1f044e5879707ed 0x19ec27588ea9797 0x16ac01080f309ca)) (q (w 0x1944499843b087a 0x218c5e58303160e 0x22843f589310f82 0x128c34a85351792) (w 0x8040b688968a6b 0x2f3e4d6868e979b 0x2f4649883470fd5 0xedc1b28b0708b5)))) (q (q (q (w 0x12445e584e50872 0x209c45089d9096a 0x743f5837d12e2 0x218c1848bd1070e) (w 0xdf649885350d16 0xc241c3803b179d 0x175430885b50b72 0x2f441c380551296)) (q (w 0x14d434588630612 0xdf61be816d1262 0x12d229acb37141d 0xc2429a45d5920e) (w 0x24c443188a10a6b 0xd844bc49078fd6 0x2cde19c89870866 0x1ba25e5c7eb1262))) (q (q (w 0x198c10e80f3143e 0x1d54227854501a6 0x24cc3e08b3512e2 0xbe43f585ab0b72) (w 0x24c45e183031796 0xdf423188a110c6 0x2cd64e38886943f 0x2f2c17c8a1f091a)) (q (w 0xc0c48387eb1142 0x287e43189311786 0x23c226bc1a909ad 0x113c49148f18a96) (w 0xdf423187eb087a 0xcd44a9444f8a96 0x214c10085ed1296 0x129425584bd02da))))) (q (q (q (q (w 0x24c41b685b10b6a 0x1d1c37e87eb0842 0x16841ab837d08c6 0x3a433182b30b46) (w 0x113c21a801b0042 0x26d437487530a96 0x253444e83470eaa 0x241c44c87eb0b56)) (q (w 0x1d444988bc305f6 0xf141be8463143e 0x24cc54084e8866b 0x287c24787eb066a) (w 0x2cdc17c4335920e 0x22845e18303066a 0xcd643187eb1262 0xf163f589330871))) (q (q (w 0x113e2da85b903dd 0x2534255c9730ea9 0x6c02a83c50f16 0x1d3c1d08389070e) (w 0xf161be84631262 0x118c27687a11519 0x25343aa889906fa 0xf14184848f178e)) (q (w 0xef449883890e9e 0x218c19a83b705f2 0xdf423188a10fd6 0xf163f5893114a2) (w 0x24c41e283030fcd 0x24c41a387eb10c6 0xbec11b43c58fd6 0x2f2444e837f0706)))) (q (q (q (w 0x16c42da88271132 0x10b443183bd1262 0x8de3f58335078a 0x1d3c3c583890955) (w 0xd8417c89310746 0x8dc45083b7078a 0x2f244a688630fd6 0x12ae1be8463066a)) (q (w 0x16e4255893913b1 0xf43a7878b0b6a 0xbe41d1861f1296 0xcd41db83c506c2) (w 0x8dc45087eb10c6 0x2e741be84631262 0x8dc1b082f90606 0xcd41db83c5085a))) (q (q (w 0x228443189310fd6 0x23b219ac051046f 0xb840ff437d8682 0x8dc07788ec878b) (w 0x198c1598910885b 0x10e44768749160e 0x2a2c10044ab91da 0x16c42dc825f02da)) (q (w 0x243404683350b56 0x12ac49582370142 0x23b44b8890b0442 0x10b409380a1121a) (w 0x8dc495833506fa 0x10e41b380268957 0x10b425586e910d6 0xcd447681e506fa)))))) (q (q (q (q (q (w 0x12ae17081fc86fb 0xbe41db843b004a 0x23b4091874906fa 0x3bc11b892b066a) (w 0x10e21bec23711da 0xb840fe845b004a 0x48c1be82f105de 0x8dc19a842d11da)) (q (w 0xcd421681230286 0x3b4093437d846e 0x109621283fa897b 0x1f9e3748a9f046d) (w 0x1ba41be82e11155 0x2c7a3f3c3350fce 0x1fae21d843907a6 0x26844c088638636))) (q (q (w 0x1d2411b834701de 0x91c116486b86fa 0x28f244cc5470a82 0x84255489d8042) (w 0x8dc09388a1824a 0x1f141fd4907866a 0x50c09147c5870a 0xcd411b892381c2)) (q (w 0xa640d284aa9263 0x3642d583350b72 0x1f9c39b89310cc6 0xacc3aa44ab90d6) (w 0x1f9c49886630956 0x1f9e1848a3c8957 0x48c01180211342 0x241c05084ab1263)))) (q (q (q (w 0xcd41be886b0fba 0x2b2c11b4335846e 0x144255c8ed06fb 0xc74186486b846e) (w 0x151a499c3fd07f2 0x91c2a34939877a 0x151a123c3bd0a82 0x91e1de8247045a)) (q (w 0x21aa4a5c1bb1429 0xf1611b8051078a 0x16c42dc88f704b9 0x2341e2816d10d6) (w 0x10b411b8051024e 0x21ae256848c878b 0xa9a23fc41508fd 0x254e0dd894d85b2))) (q (q (w 0x10b450fc0510fe9 0x1c3411b83c5121a 0xf1619a845f08c2 0x1faa528c17d04d9) (w 0xfd421d4a818e52 0x268402b81271517 0x260418d8a81068e 0xcd422f83471342)) (q (w 0x237a540c237078a 0x5b412f4b1f8a96 0x8dc0778a80966f 0xc240128a3c9503) (w 0x25aa5e1c3850706 0x25ae3a18277082a 0x8b42a3883b0e81 0xfd40c1848d02c2))))) (q (q (q (q (w 0x6fc01289a10612 0x7fc0fe86e702da 0x16c42dc82e11156 0x284366808d00ae) (w 0x2a0422f8723120e 0x8dc1e2833508ba 0x1c8c48380a11262 0x11741e280571502)) (q (w 0xcd611b833508be 0x8dc1e2c053116d 0x20ee3ee88ed0612 0x12bc25a819502fd) (w 0x2844148124916f 0x113a414c7dd046e 0x1ac40b8873f0412 0x8dc01d804d0c3a))) (q (q (w 0x20ec4af833511da 0x1ca227c8290d9a 0x25ac39f490785ba 0x49404e89318c7e) (w 0x257c41486cd089e 0x1f7411b87371076 0x25ae18483c4889f 0xf14540c2fb0951)) (q (w 0x1b3c0b8874f0f42 0x16d441d895f1052 0x1acc47682370b62 0x113e19a844f08ba) (w 0x20a62d885b904b9 0x20ee272836508b5 0x26f25e3c36509fd 0x1e2c3a74bc98fda)))) (q (q (q (w 0x12ac02283351797 0x16e45e44bcf846e 0x2f3c19a86b30b6a 0x744b88a150dd2) (w 0x24ac09080a1003e 0x113c11b84ab0076 0x2444478890e9793 0x24745e484e90902)) (q (w 0x7c4b8890d1216 0x48405084ab003a 0x10b422782371256 0x12ac02982368957) (w 0x12ae11b844f1596 0x23c62168121046d 0x242c4888b1f121d 0x122431d801f12e2))) (q (q (w 0x10b447880a1013a 0x117c22782370e1a 0x12d2255c4ab08c2 0x14c25548f18612) (w 0x5c441444ab846e 0xe1c43183829053 0x12ac1be844e90c7 0x113e18382f886fb)) (q (w 0x20ca255c309116d 0x1ac4069873d0bce 0x1d0a419c33508ba 0x13ac39f8a8d0972) (w 0x1fc4419838909ca 0x841f28979070e 0x1b9c07086610046 0x117411b80ef01da))))))) (q (q (q (q (q (q (w 0x8dc0a4878a8fe3 0x2662419c33506fa 0xe2425188330f42 0x257c3f8874f12f2) (w 0x8dc077802312ee 0x247610486168fe3 0x1b3a4ccc7a11315 0x1acc3f887f51052)) (q (w 0x249411b808d066a 0x1fc43fa86cf06fa 0x8dc3f88127046e 0x20a422e89309053) (w 0x8dc3f88127013a 0xb942e481729053 0xe0c1818bc482e7 0xd1c21c8149070e))) (q (q (w 0x172611b87f106fa 0x1fc43fa84891052 0x11743584829846e 0x2ca43ab49258d66) (w 0x2572498c49b093a 0x16ac2da894d09ae 0x1204012837d0662 0x1fd445b834912c2)) (q (w 0xcd418482370fe2 0x20a42e4895f12ee 0x135c19a892489af 0x1f144f844d78b92) (w 0x12ca2e4c30912ee 0x10b409347c58612 0x91a216c4d7046e 0x2842d585b515ba)))) (q (q (q (w 0x26fc0d482910662 0x10ec1a589bd066a 0x8dc216837d0236 0x96a3f8c4d711da) (w 0x242c110882991ee 0x2342d885b90fe2 0x10b41be80a1121a 0x256a3f8c4d7046e)) (q (w 0x10ec01287f1129a 0x10b41be811b11da 0x258a3f8c4d7046e 0x70424889b9116e) (w 0x8741178243054e 0x46c0468335137e 0x8dc050890d06fa 0x1fc41de842d07ea))) (q (q (w 0x244247bc4d711da 0x10f4156890f109e 0xaac15280250872 0x8dc1be811b11ee) (w 0x1fc41de890b085a 0xa5247bc4d711da 0x16e4414490f8352 0x884046837d0b62)) (q (w 0xef448588f712b6 0x8dc21680a1121a 0x10b626b88ed0fe2 0x135e3a784610e35) (w 0x13fa3f8c4ed09a9 0x118430c482983be 0x267c4ad48f78c3e 0x20ec16c89bd054e))))) (q (q (q (q (w 0x82400e803b0286 0xcd44df804511ee 0x7c476811d0872 0xfea41dc23706fa) (w 0x20ec26b48f7860e 0x7c08e843b076e 0x8dc1be842d11da 0xe741c9882a89af)) (q (w 0x10b402984d69077 0xcd4418442d846e 0x23ec3994335885a 0x51c32f863d089a) (w 0xdf409482370286 0x1cd41ce845f085a 0x1cb226bc45f085a 0x52430d483192e6))) (q (q (w 0x10b41be823709ae 0xd1c43144d788be 0xf041e9843891db 0xb6415248fb936a) (w 0x24360b681ea9217 0x218a488c389168d 0x10f421c492581de 0x256e19884d4929b)) (q (w 0x121a4aecab714ed 0x230c5784487885a 0x10b449583830f32 0x139424384d70e92) (w 0x6940d4874d125a 0x8dc0a48335085a 0xcd21bec4d706fa 0xdf426b883312ae)))) (q (q (q (w 0x1f74492892a866b 0x8dc26b8749085a 0x1d5219ac3350076 0xdf42d585b50fe2) (w 0xcd41a2874d0662 0x135c216892b0fba 0xdf61e983c0866b 0x10b4417882b046d)) (q (w 0x3c4476448789ae 0x121c26b87491256 0x1f7411b833510d2 0x117c3a74237885a) (w 0x8de11b842d0e5e 0x5aa19ac1710e95 0x90c118442d83c6 0x135e18e830e890f))) (q (q (w 0x16ae270835d09d1 0x1f7602080430c21 0x1f7433f803d0c31 0x1fc61c9852a8fbb) (w 0x20ae16882cd0cf1 0xfaa19ac3350d9d 0x1f2417c0990ade 0x14145024833806e)) (q (w 0x1b342b7872290d3 0x138441482a691db 0x16b45aa48298b56 0x854314492b8b72) (w 0x255e3b1816a925b 0x5aa424c2111091 0x3c4155495f8dd6 0x1b9c16386cc92c3)))))) (q (q (q (q (q (w 0x207e40f867892c7 0x23e24cfc2cd150d 0x16e423d48f98a96 0x26f600d81fc9373) (w 0x1b124dfc3b31529 0x28ba502c2cf0596 0x3b45bd482b9056 0x29de07682a6945f)) (q (w 0x28be5178ad5036a 0x257c43081b11379 0xb341638a2f133e 0x281440f4a2f8912) (w 0x2a364de82a6950f 0x1a240b58add835e 0xb3c56e8bbe968f 0x28bc4158a87168e))) (q (q (w 0xa3416e82d305be 0x14e2517c2870516 0xf4c1e145398766 0x1a240b54add885e) (w 0x2f261c9897296ab 0x25ea5e7c4471201 0x276c3fc497b8b66 0x110c4804bd18a86)) (q (w 0x2f560c181fa97a7 0x11ea5ebc4b91315 0x29044bc4bd98722 0x2f7618f830a97b7) (w 0x12d25efc447109d 0x122c2584be18916 0x92612482a297c7 0x2f960cb819103f5)))) (q (q (q (w 0x26fa5f3c33306f5 0xf4c1df49bf8b5a 0x25ee2a5897a97d3 0x7560d781d5054d) (w 0x1c6a124c2410491 0x19ca5f5c391073a 0x1ba25f6c443088a 0x4e43194bef81da)) (q (w 0x10543174bf18caa 0x105431f4bf38ce2 0x26044994bf58e86 0x20325fbc0a102fa) (w 0x279a406c0a10036 0x1f5c37849e78b72 0x203416f812097f3 0xb1c5ca480d8142))) (q (q (w 0x111432c4bfb92be 0x10543eb4bfd8dd2 0xb1c406848897ff 0x2fe620a8bf89803) (w 0x1bd451786370b72 0x17e40d54c039802 0x300c3744c058b82 0x12c4be4c039802)) (q (w 0x300c30b8149042a 0x203460086c5133e 0x30062dc8a10901b 0xa9a601c0ed0fe9) (w 0x8bc1524c0781e2 0xb3436648e991d2 0xb343674c098d62 0x113450d4c0b8d66))))) (q (q (q (q (w 0x19842268744981b 0x259438e4c0f97da 0x18b42a5862892cb 0x304e2a587409823) (w 0xa9a5b0c41516c1 0x3b460ac123003a 0x306611782aa982f 0x203416f82d3182d)) (q (w 0x10242d98914901b 0x1b6416686bc9837 0x1b2c16686ae983b 0x30861668488983f) (w 0x2852611c5b908f1 0x22e46114c25803a 0x184c21e86b30276 0x195400f80450872))) (q (q (w 0xf944158123057a 0x309e00f89709847 0x30964158123184a 0x309460f8c211845) (w 0x2ce2610c82b182e 0x2fb432a86131076 0x307460582cd008a 0x16e415e84890246)) (q (w 0x305c6108c091056 0xb3430a483b9056 0x3b441d4bed8c26 0x2da430a483b9056) (w 0x113459d4b69842a 0x1a3c30886950d0a 0x24043464c21842a 0xe3c59c86109847)))) (q (q (q (w 0x22ac0fe867f008e 0x1a1422685b90376 0x194441d868f0d2a 0x20ec2dc86511842) (w 0x2da62dc8b689673 0x7f42d2801f16fd 0x1b7c36c85ad037a 0x2dfe17182ad1076)) (q (w 0xab45bf89010dad 0x4bc2268b6905c6 0x28bc36c86df0d9e 0x2ce416786570c6a) (w 0x14441d4b399076 0x2ce25bfca9f16d3 0x2a7c59c4b6996d2 0x38c4304a9f96d2))) (q (q (w 0x20ec31a82cf0c62 0xb3c5ca4b39953e 0x7d426e4b6996aa 0x2a7c41d82bd05c6) (w 0x292a0facb39145e 0x39c54f4c21873a 0x2da4114894b184b 0xaf4171820d0422)) (q (w 0x2a7c59c883b145e 0x2ce461282a49673 0x7d45008a9f057a 0x29c09041f5953e) (w 0x2a7e2a48aa89403 0x1b3a45ecc0f1179 0x1a3a554c685059e 0x184259cc6d9059e)))))))) (q (q (q (q (q (q (q (w 0x12042694c258fae 0x13b42d685a09853 0x1a4c5ff8aa89857 0x18540998b8a985b) (w 0x85459c86dd1552 0x7d441d85b905c6 0xb74617c2cf16fe 0x16b46144c318572)) (q (w 0x1b6a614c1a50b6e 0x13b46148543118a 0x2aa40de84150dae 0xa944de8b390dbe) (w 0x90412686dd1862 0x16cc15c8c2f04e2 0xb3c5bf81f51076 0xa3c0dd8be4918b))) (q (q (w 0x16e46064c298156 0x7d4614883a985f 0x4cc6064c29918a 0xaf436e8aa90cae) (w 0x7d42dc8c2905c6 0xb3c36f82cf16fe 0x8341088b689853 0x2dfc41d88c51852)) (q (w 0x30a605183f8918b 0x8543088c2d1671 0x23140fa883b0b72 0x11c0fe4c2d96fe) (w 0x10546128c318376 0x16e459c86931552 0x2dfc46281f51076 0xc941d241f5985a)))) (q (q (q (w 0x5945a3483b86c6 0x2dfe0ef81dd02be 0xa8c15581db1379 0x8e41a988c8984b) (w 0x167c29281cb0316 0x14aa464c5270b42 0xbbc1d44c2d8a0e 0x740ff43a7874e)) (q (w 0xea60cb819117ca 0x2ac2619c0090191 0xecc29d4ab18b2e 0x30de0758436986b) (w 0x1a0a61cc3290991 0xc743d64c3b8886 0x5ec11643298652 0x29e42458918987b))) (q (q (w 0xd2427449198692 0x19441568112987f 0x310e28385ba9883 0x2464622c3491571) (w 0x311e0cf826c9233 0xc1c535834b077d 0x3126245868905e2 0x167c2d084471881)) (q (w 0x1a542a483e30b12 0x8c18583b90a82 0x271c1a586830032 0x16ac2758c4905f2) (w 0x122c344802509c2 0xbd455c4c419232 0x312e5e8826a9893 0x5842648b11044e))))) (q (q (q (q (w 0x5ec62384b0989b 0x156c5aa8543045a 0x312453583f5189a 0x1a240df81c10616) (w 0x13a453c81d91232 0x1da623c48b1882 0x7c40f587dd0406 0x5c33b88830a26)) (q (w 0x19fc49481bf0382 0xc6c62084e9034a 0xc7c0b689190642 0x2ae248cc48b188e) (w 0x65401284c905de 0x24643d6848b096a 0x311e0f288b69883 0x5940be8b7f0459))) (q (q (w 0x18443ee89ac96ff 0x220c494834900ee 0x13a448c84b502da 0x19dc283848b1882) (w 0x26b411588b6935b 0xcb42ad854316fe 0x65426482f1064a 0x1a3c48c87ad096a)) (q (w 0x13fc0f081dd02ca 0x122c62084e10b56 0x26b61a283829233 0x2dfe33d858b0d29) (w 0x13c0fe801700ed 0x1aca620c193030a 0xc9426448b99172 0xa442448a869893)))) (q (q (q (w 0x10243204c4d858e 0x101c3a94409880a 0x18f2627c4090c9a 0x18c2628c725082a) (w 0x31443994c53882a 0x11145584c55989e 0x16e433887531563 0x3166199877a98af)) (q (w 0x225a62dc01d03f5 0x1a1244bc16d02fa 0x31763188693082a 0x28450f80511141) (w 0x31341658c5d18aa 0x1acc20a86c09143 0x228616488a10c66 0x51c50fc09b1475))) (q (q (w 0x492630c6a718bf 0x122404d814700a2 0xb2416388a118c2 0x3186193800e858f) (w 0x5343088b590ca1 0x1a2a5acc12902a2 0xbec0b6817d1002 0x1a0404f83fb04da)) (q (w 0x1a14349868f080a 0x28bc163881f1106 0x16cc2db82cb1142 0x2d52163c29107fe) (w 0x2f0a40fc2c30582 0x6fc40448a180aa 0x2f0e62d81fe9013 0x1a2c62dc9190d21)))))) (q (q (q (q (q (w 0x31962af855d18c7 0x319e0cd819503fd 0x2952454c0511151 0x5e40b54c6985fe) (w 0xcda635c49b091a 0x11dc42984430bda 0x125427782e71626 0xde417e8c2d0a52)) (q (w 0xbf61c7846106ee 0xfec0678321001d 0x2d9c13a8580866f 0x168c2d283990a3e) (w 0x28422f6c56308ee 0xe3c3644a11825e 0xd7c0884b138db2 0x85c10c8b9486bf))) (q (q (w 0x31be1b184e498db 0xa5a638c0d50bcd 0x342639c2b301aa 0x14342dd4c75810a) (w 0x8742a4825298ef 0x3e414b85a30106 0x1fb263cc58b0566 0x231450247ed8a1a)) (q (w 0x28161438bbe918b 0x562204c40918a1 0x11b441741598a66 0x20be2328b208a67) (w 0x180a5dfc051150d 0x119c4f146038936 0x12ee28184ba93c7 0x2922234c46915a1)))) (q (q (q (w 0x119c5504a498b12 0x1fc628287f09543 0x29aa302c5950c09 0x117c3054a6b914e) (w 0x182e2c68ae688bf 0x11fa2a9c4990aa5 0x15bc52b447f827a 0x269617789a494af)) (q (w 0x10aa412c4971049 0x117423d446588ca 0x2b9e24a8b8c95a3 0x29825b3c49716cd) (w 0x14044ce446d88da 0x298623583e8933b 0x17522dac5b50bd5 0x141c17e45d58ac6))) (q (q (w 0x13de28184f685fb 0x11a22f5c45d08f1 0x118458644698b12 0x18162868604961b) (w 0x268a5c6c46115ed 0x118455f49a38292 0x281e2338a0698a3 0x19ca5acc14716b1)) (q (w 0x150a63dc755025e 0x28d263ec9db0ab6 0x10f421b4a358a06 0x320618587ac98ff) (w 0x2eea641c34510c5 0x16e45134bbb842a 0x1c841c8862c990b 0x183c1c8865c990f))))) (q (q (q (q (w 0x322e1638c849913 0xa14646c28102d5 0x3246159884e991f 0x144649c1bf03f9) (w 0x325e2dc8476992b 0x32662dc85b307d9 0x2a3a64dc47d0e49 0x2b5264ec49b093e)) (q (w 0x298264fc2850502 0xbfc3b94a6185fe 0x16b45ae4ca18e42 0x328e0468a5496bb) (w 0x26f2652c2c70b66 0xc7c2644ca78042 0x16cc4014ca98962 0x279c3154cab858e))) (q (q (w 0xb1c4f34cad8e3e 0x16cc6344caf8252 0x32ce1c786849963 0x1a2c3478cab0d25) (w 0xb2c6268bc302fa 0x32d601283829957 0x19fc308804f139e 0x1a141c4838f073a)) (q (w 0x1a54328844d08ee 0x9c4171881f0d0a 0xb2c2dc868f1956 0x31345e18177058e) (w 0x1dcc25c87869957 0x32e60288b40996f 0x32ac65dc05112f9 0x2a065408baa9957)))) (q (q (q (w 0x1d2c30f83930e22 0x5b42db85b30f42 0x5246268bc302fa 0x2a0265ec3891956) (w 0xe7431586190972 0x16cc65e87b7071e 0x2f0c0be816d0b6e 0xe246558149189a)) (q (w 0x15c4c189809503 0x2a043a7862717d6 0x2a0665581490712 0x32f61638445192d) (w 0x4a4163847d0e9d 0x32fe54085b91956 0xe1c3cc87f5061d 0x15c0fe80250042))) (q (q (w 0xc3e6268bc302fa 0xbfc2db85b31001 0x16e423e874b0e22 0x2a04094816d058e) (w 0xc3c0be8cab197e 0x1d4a65fcc4d1786 0x4a41638cbf195a 0xc3e1878cab0292)) (q (w 0x1446268ca70fe9 0x2a0416385b91936 0xc3e1878cab0252 0x7f2540c53f091d) (w 0x4a46454c9b803e 0x32fe3eb8630995b 0x19440a7814d0c22 0x16e43428695195a))))))) (q (q (q (q (q (q (w 0xc3c3478cab058e 0x1341e5430f8596 0xe3c1ce86ad0c26 0xb1c2dc84770712) (w 0xc3c35e82911106 0x88c3584cab8592 0x10f422684430caa 0x3941da8a028447)) (q (w 0x110c32a86b10286 0x32ac1dac43d089a 0xc3c14888830d66 0x13403c4cab8592) (w 0xe241c780350d5a 0x18cc3eb84770c26 0xab41718a2f193e 0x313416385b91202))) (q (q (w 0x220c0a182c90d7a 0x220c1da8291061e 0x32b6164830f0522 0x322c0948a1f17e1) (w 0x32ac35d8cad0caa 0xb2414888830d66 0xc3c3618c4d061e 0x524557430f8592)) (q (w 0xe743568613009a 0x287e3598389071e 0x17f42614aaf88ee 0x2fc61638c968bfb) (w 0x9b2111c2230d85 0x327c10d818f165e 0xa4444182c70b72 0xb243098c4d061e)))) (q (q (q (w 0x5941da884a965f 0x287c5f88223165e 0xb241488883061e 0x220e10189728447) (w 0x1af416482230d65 0x1fa44c042238592 0xb84308861900ae 0x88c18782cb042a)) (q (w 0xb261c4839d071e 0x1fd40468c990e49 0x2eac4bc82fb10e6 0x85430f83930e22) (w 0xc3c62682c700a2 0x21ce16483890446 0x287e30f83930e21 0x1a12232c3b308c9))) (q (q (w 0xb2616582c910e6 0xb2c18480251799 0x1a02439c2fb0446 0xe0c17d887307da) (w 0xb2c2dc85b3070a 0x88c02a808d058e 0xa0444b826c90e7 0x88c108820d16aa)) (q (w 0x225e62682cb061e 0x154439838505f6 0x110c34a48738446 0xb2c16385b908ee) (w 0xbfc445868a965f 0xbfc44b4bab85f6 0x2d541408a510d16 0xc3c1118211041a))))) (q (q (q (q (w 0x2eaa44bcc4d0596 0x16dc44b8ca516d6 0xc3c11182c90406 0x32fa44bcc4d0596) (w 0x184416385b9013e 0xb2c1878223042a 0x12e43494bab989a 0x16dc528868b0a56)) (q (w 0x2d5414082c90406 0xc3c1118211041a 0x1a045d58c4d0596 0x19fc34282cb112e) (w 0x1a2a439c2cb10e6 0x9a40be88979356 0xb2410185b7044e 0x8441068b550502))) (q (q (w 0x1a4c626830f0446 0xf044434bab8596 0x10f43188683013e 0x16e423b87d7165e) (w 0x313430882c9058e 0x230c1d382cb0d0a 0x88c187821510e6 0xf0452888968783)) (q (w 0xa0416482030b6e 0x3134108820d16aa 0x88c18782cb0d26 0x16ac27f43c19756) (w 0x12e43c1487389c2 0x12e43bc48878ede 0x1d9c0b548978ed6 0x65c1068281165f)))) (q (q (q (w 0x2eae5ee84b4832f 0x88c18781971899 0x2f361a487cc832f 0x2f76248853f0875) (w 0x3bc5f8c2e10245 0xc3c1e0822300a2 0x1cdc41787249917 0x1f5c3a94c978ea2)) (q (w 0x85431582c70b72 0x26c3268223061e 0x1eaa64cc3c1189a 0xcc45fb83f91186) (w 0xecc06c892b0e66 0x51c62b8671075a 0x1d0c10a826d0286 0x1e0c1e087531916))) (q (q (w 0x8343b3816b044e 0x9ac18782230422 0x4940cb8c4d1932 0x32641e0822300a2) (w 0x9b40fb8124832f 0xc3c62682dd05c2 0x1692495c3c10446 0x1cea5b3c5a316ce)) (q (w 0x1dac1d784e50696 0x1c04275897315ce 0x8d465b84b90d3e 0x12e43ab884907d6) (w 0x16dc2d9852b0a52 0xb2410182c70b72 0x7cc0be808d032e 0x24ac6268223061e)))))) (q (q (q (q (q (w 0xebc4d5872a875f 0xb2410185b702fa 0x313449580a1032e 0x65e18782230782) (w 0xb26398854b0e69 0x144100802117e1 0x65c1e08223061e 0x89c2488ca8832f)) (q (w 0x13d40b5828104d2 0x834108875f02fa 0x65c111830f189a 0x2841708124875f) (w 0x15c1d780230f9a 0xf06626830f0446 0x19b41a38c010e7d 0x4a40a187cd0e9e))) (q (q (w 0x15c1e087f50246 0xebc0cb8c4d058e 0x32bc3a742c78446 0x1c6c10a86270246) (w 0x65c1878223058e 0xf061c88cbc875f 0xebe1118051075d 0x85431383c10e9d)) (q (w 0x3bc39f82c70e36 0x88c1d780e10cda 0x65c3478197061e 0xcb400841978596) (w 0xaec15c816a8447 0xb2e15c8866858f 0x2f42187c09f04d5 0x5ec24643af8456)))) (q (q (q (w 0x8ac57e83c198fa 0x2c940c78afc8d3f 0x26ae24d8c8e9257 0x1d9c3b1854b0ed1) (w 0x5aa5fbc16b17e3 0x8940b54c018936 0x1e042a5877c989b 0x1944167865698af)) (q (w 0x16dc47f86109917 0x7d4554814f1672 0x23fc30a4c99950e 0x53c5548c99059e) (w 0x72c27882b51916 0x2ce454381f50b6e 0xadc11a822e856b 0x30dc2ed82a5077a))) (q (q (w 0x1b2c36685e301d6 0x103421e84430896 0x1f5c23d84070826 0x7d409481970b72) (w 0xe7436886c7055a 0xad459c86150c6a 0x322c554814d029e 0x26e215aca8703ea)) (q (w 0xb3c308839d0252 0x322c554814f056a 0xade59c8a8703ea 0x110c34180eb16f5) (w 0x2aa415a82cf056e 0xab4543882b1916 0x1a0c16786cc856b 0x10360d2895a856f))))) (q (q (q (q (w 0xad4209c44d1551 0x1b4647786908bb7 0x19fa4adcbbb0d91 0x20ac4ad82cf1966) (w 0x8c153495b9672 0x1b24167867e9373 0x32660de8a8c9777 0x2a1c0fa81291619)) (q (w 0x327e55485db1672 0x2eec41588ab150d 0x2d640a94bbb993e 0x20ac2dc8bbb042a) (w 0x3dc59c8a8703ea 0x1b7215acaa9056a 0x54431a8bbb882a 0x11e423d839d0c2a))) (q (q (w 0x4a42dc82b5059e 0x176c59c8a8703ea 0xb3c36b42b59552 0xb5440445db8d1a) (w 0x327e4158a8703ea 0x327c652c2e11519 0x13ac27685db037a 0x2ce454381f51056)) (q (w 0x80c4ad8b5e993f 0x7d24adcc9f1672 0x2a1c4158a8d05b2 0x12b41c0495b92b6) (w 0x123c1008b5f9182 0x8a41a480550c06 0x21cc5b482a3054e 0x7d4106821105aa)))) (q (q (q (w 0x256c4558a871056 0x2402455ca871056 0x2ce445585db056a 0x3ac5e982b692b7) (w 0x2a1c15e82a71552 0x22ac2ed82b51672 0xad44808b38856f 0xef42a048ab8bb6)) (q (w 0x322c209895a993f 0x113458642b7856e 0xadc0de88aa92b7 0x11f2455c82b150e) (w 0x185431a839d1776 0x1134645814f029a 0x7d409485b91156 0x22ae5548a871672))) (q (q (w 0x2aa25ddc0eb0871 0x2a1c0fa85b916b2 0x32ae45582cf1672 0x18445548c5d08b1) (w 0x7d409485b9029e 0x22ac1678a871672 0x104c4804aa98156 0xad459c8aa91916)) (q (w 0x2a1c15b81bd0bb6 0x32ac31842b59056 0xad645582cf056a 0x85c5aa8c4d0595) (w 0x2cea15bc6890432 0x27c06744138b72 0x2d5420280070d02 0xb8c15d82b90d26)))))))))) (w 0x4a42edc2b707fe 0x19ec2dc847b08ee 0x455ca2f032e 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098310),(5,954875282531164297),(64,6855746634341390205314186816946246),(109,123615100291544634567647238),(110,122407096840658888262115334),(170,14905428604010761609222),(171,1342104577880981547),(172,14905523218638552064018),(174,14905419600110310195234),(185,247614002861602096447494873094),(186,10847144912192706764806),(203,516155),(213,194621209362531),(214,1342130966965354539),(231,2271899778577775247328590166507581),(234,842269349196808334),(250,102816552321087),(273,128104380170377),(283,95),(285,4612235508163488981045),(286,170161456621576387110593497139729249402946),(291,8966135553749580988598),(292,102816753819818),(296,16443408573),(335,95663820357678),(346,100066162352191),(347,6899906539616564551710),(355,125357010673832),(356,1089988765688963158),(357,12550840498),(374,14794739153262386675778),(382,20771479608897131179524977966769889294),(384,194620672491619),(391,968375087236792473),(399,127008761258150),(404,1094503917571219657),(410,1035927976296177703),(411,534855083523247076908274466960),(413,1058459725644292241),(431,66498484158208914712928410),(446,133055739773139),(467,14027440272),(468,12416573609),(471,1094498966815842487),(474,6420183078717662928942),(480,73450877442072918235619495),(482,113812742340767),(485,129206576603278),(516,117657945710681),(518,7490148276539950465131),(521,4169401060403976577041),(530,8929206034605851328662),(534,584376614251204040031496110220),(551,8523422700980582056135),(555,14832844956),(556,4169401061505165950993),(559,436896997308817433),(562,4501523517975896342554),(564,562999986703556637),(566,4353827965996116467737),(575,4464621025928092524561),(578,194621209395299),(579,133053592060083),(580,12215115830),(582,15705358563),(583,16242229475),(584,16242262243),(597,8523413693780991590574),(605,508966138433773641),(606,102815008735374),(609,13282196222757367775272),(611,15638249672),(612,15638003880),(616,563012083009732682),(619,126458401571015),(620,8966185102140568354862),(622,103366643761309),(625,119309226336310),(627,1062978719843983530),(634,129204361674911),(635,168800160858396484364908356664655144878146),(637,15906717900),(638,15906717868),(639,15906472108),(665,396364601467789343),(666,8523422703179806687439),(668,36876591452328370083913778),(670,102816283861146),(681,297140974714950986839901093940),(682,5829873742162616893457),(684,16443654356),(685,16443408564),(725,129207784546474),(730,2535603294400293739227754827317336),(734,851283146058317978),(735,282282369181081190045405478946),(736,15089887040847405711394),(737,3318029),(738,14794739135668052885538),(739,11548112178695171801122),(740,8523422700980246069390),(741,3187043),(742,113811198918822),(743,129207784521915),(744,3350823),(745,3350827),(746,571996609764109536384279568406),(747,14362271840),(749,31074436817973897677578519864666693662),(750,16443482301),(751,282282369181081207639739269186),(752,14647165200672710262850),(753,14942313105852063088706),(754,544997684566941737),(755,4612167936026263920666),(756,15052993570294320398402),(757,436899747497443360),(758,11419342051820232380133748833328433287274953105442),(760,3187027),(761,508960089509019662),(762,414381198463688735),(766,2434149150677748454006948261855266),(767,1058448728514674830),(768,1058466873409659034),(769,133056746512539),(770,486447590205251631),(771,396364600662482975),(772,4464621029226963206169),(773,4612231017211802509404),(847,73450877460089516103991465),(858,1058460275534569670),(872,133051511119902),(964,1094495120471548102),(965,783705507583754289),(966,508960089509019718),(967,126457662546031),(968,1035906536960811024),(969,531485236149411907),(970,531485236149411875),(971,125359158403281),(972,113813011112078),(973,102816283877533),(974,15436464239),(975,35667370426252419142180911),(976,126451421356128),(977,126454038577241),(978,69518842983037269615321177),(979,10201464921),(980,102816485294234),(981,119311240405144),(982,1094503917638443206),(983,1026940026482163865),(984,544999334170386520),(985,436897547735531551),(986,4353927049037618855995),(987,1035907085978312785),(988,711647912471961630),(989,4501537040870480265278),(990,6161744005855139651682),(991,455617249380839685924370309218),(992,1058466873409683663),(993,1040456873416392902),(994,1044962121573064870),(995,8412692695292820635790),(996,1026937277300465809),(997,129207784571087),(998,1035945575932575886),(999,941305654743334944),(1000,981870488190722141),(1001,8670739917045080899614),(1002,833232459436818520),(1003,4169401061505165893649),(1004,126458199482487),(1005,15435948139),(1006,927828394320977935),(1007,15436791927),(1008,117659422089262),(1009,14362787959),(1010,15436529783),(1011,64987400652649227045126286),(1012,111611168940174),(1013,8412701700842472407194),(1014,3947882487389555646478),(1015,4464548966684452061216),(1016,508963937799503889),(1017,8670992151613790937178),(1018,968374535870169230),(1019,1094498968695120022),(1020,16443408569),(1021,563016481123033141),(1022,114363102478495),(1023,118211527385238),(1024,36574359983911165934223398),(1025,4464643552723061112888),(1026,544997684231733304),(1027,129758144053391),(1028,129758144102575),(1029,102266998014131),(1030,118209916428351),(1031,7490080713748104462364),(1032,1044962122311065775),(1033,125356742115481),(1034,968361891486441614),(1035,5903674260600472125494),(1036,932341340871843994),(1037,436896997979717657),(1038,436899746758787103),(1039,851272699154243614),(1040,119859250683962),(1041,86322065391674),(1042,2535581007851665260734022372622370),(1043,1040449725382910154),(1044,1058470169796755610),(1045,100067236364351),(1046,4612122917623988445215),(1047,517963990832963606),(1048,70730056216931436008702000),(1049,62871706577752443885592712),(1050,6604483851631446155290),(1051,8322474071),(1052,14362312823),(1053,130307765969102),(1054,113261912449102),(1055,963870386419589150),(1056,96768768712846),(1057,117659958714422),(1058,113810192195738),(1059,113812004143263),(1060,125356406612143),(1061,98967925784622),(1062,932341891634380959),(1063,563016481593065532),(1064,963869287847886934),(1065,14315123807345938333762),(1066,98967590600828),(1067,117660227395642),(1068,117658348347422),(1069,100066162303006),(1070,113260301770782),(1071,1040456873416532166),(1072,96218006151322),(1073,8412701699742960402574),(1074,16309330098),(1075,12617998514),(1076,508966138500882511),(1077,128658095792295),(1078,96217939001494),(1079,102816082550934),(1080,1062978718233223343),(1081,129207784276138),(1082,12214788192),(1083,1094504467595583658),(1084,436899747228942368),(1085,36876480672772091640733722),(1086,114363102445743),(1087,14832607381),(1088,13960339654),(1089,797205861105492048),(1090,15369683063),(1091,1089997561312190569),(1092,128653464559646),(1093,1044962120432017583),(1094,1040432130981970062),(1095,1035941174596984862),(1096,1053955573106466846),(1097,4612217506412718964798),(1098,102816082608270),(1099,1053968764226060393),(1100,1094498968359354550),(1101,8929278060856559296542),(1102,1035927981598662798),(1103,116560246309013),(1104,968388282986971311),(1105,66196252509633430609363084),(1106,981870487116439579),(1107,16309330130),(1108,102816149790879),(1109,3712072192767432460689903570116638),(1110,4058499894839288782862),(1111,15704383591),(1112,102816619602090),(1113,977394931881607310),(1114,15704899695),(1115,1040455772025569454),(1116,117659421843502),(1117,128654538301536),(1118,14631010397),(1119,129206173802669),(1120,15906513068),(1121,14295900304),(1122,100066296061983),(1123,35666521691354353029660697),(1124,11419342045014585244566313304051625199407806750754),(1125,101717040799896),(1126,120410080493651),(1127,4464643554371254550553),(1128,36876480528639309231087642),(1129,792727553399988360),(1130,37783433377478385054007338),(1131,1040451924875935951),(1132,968361341596418201),(1133,8486484158686758821927),(1134,7785075503138941591650),(1135,544999333096251417),(1136,4612235521361185693788),(1137,36876591452328370553446455),(1138,4169459615997507264529),(1139,113808983597127),(1140,8929070911222122463386),(1141,4612235516961729503261),(1142,981902378725728346),(1143,86869271273502),(1144,1040455773166624934),(1145,119309092487317),(1146,119308287082633),(1147,1040450275608436886),(1148,4612231017210325721117),(1149,8929210537655118815386),(1150,6604465837232600956950),(1151,4169459615997507272721),(1152,563012083009683516),(1153,37783433413511580656222258),(1154,121510196510876),(1155,6826015962937036996744),(1156,837765196256469035),(1157,102816283893914),(1158,6161707950666083065898),(1159,36876185380734129878220847),(1160,113808983597131),(1161,990912328639144095),(1162,37783396506510983275405337),(1163,33249260347934903093248014),(1164,1094503917570736158),(1165,1062978719844098255),(1166,6862837375892594237487),(1167,129207784259739),(1168,15772434587),(1169,10671595662),(1170,8412701699742960443534),(1171,1058466322848465038),(1172,15772434575),(1173,73450729886136926427553966),(1174,1089968428347703312),(1175,4169450606599229276177),(1176,125908511481958),(1177,1035946125889749142),(1178,1058448728581857422),(1179,4169459613798484017169),(1180,1094498968963571890),(1181,36876591447815424003498039),(1182,1067415241476407344),(1183,11476926623),(1184,34156212967058508525740046),(1185,120410617757855),(1186,33249260347934903160397838),(1187,4353683833214512390169),(1188,4464643520833666670617),(1189,1089973926376104090),(1190,120410080493661),(1191,96218677321870),(1192,7785075503138874343474),(1193,102816082567322),(1194,6604465837232668205094),(1195,1089970077414260850),(1196,4353697344013394558998),(1197,4612194978516896579613),(1198,129207784661194),(1199,837768498281513018),(1200,986391134678106271),(1201,981886985562701887),(1202,1089984367642452046),(1203,1058466323049865370),(1204,7416487435123968778406),(1205,1040449725315416223),(1206,1103448437078949944),(1207,33249407921889691860066342),(1208,1094495120404332698),(1209,563012083009585200),(1210,1035928531555958934),(1211,1040449725315760270),(1212,13960339611),(1213,37783396492999085888364600),(1214,792729752423358606),(1215,1026942225639637192),(1216,936862535503962271),(1217,111612242813070),(1218,37783433413511580656353362),(1219,120410617782426),(1220,1026942225236975816),(1221,4612231018861204144184),(1222,35667370430758769427669039),(1223,36876591452328369479704631),(1224,14765744338),(1225,133605428519127),(1226,8486475169637500305608),(1227,4464621033075992485936),(1228,569490201467781437438550605880),(1229,129204361674894),(1230,563012083009781840),(1231,102266258841655),(1232,932356186829086879),(1233,7674746342010023714956),(1234,8486488679886492393677),(1235,779210707002671252),(1236,87971601793169),(1237,124806986391724),(1238,1058466322915647630),(1239,1094477526070542490),(1240,102815948423322),(1241,1103450636370542652),(1242,120410617757883),(1243,8043744272225300602907),(1244,111613048217770),(1245,8597223195222067519686),(1246,96768768688283),(1247,34760196396652087761952794),(1248,119311374598343),(1249,113812742299790),(1250,1094495120471548054),(1251,133605831188693),(1252,995348850271780944),(1253,1058466322915647686),(1254,553991138517336086),(1255,96218677125262),(1256,995348850271780896),(1257,1094498968359362743),(1258,133056142303399),(1259,4501550552769343766590),(1260,127007620407462),(1261,133605831123122),(1262,109412682498185),(1263,109413823348873),(1264,4353823445353052389407),(1265,3948017612972643049501),(1266,134702725243050),(1267,3579064710501799034897),(1268,4464643547774855872537),(1269,8375384821547146109007),(1270,4353868498392762802201),(1271,70427603630808318149271692),(1272,1040449725517127830),(1273,4353683833214512390166),(1274,4501537030423508926511),(1275,4501550550020094935102),(1276,103916332564659),(1277,716156463458951310),(1278,968387730009694353),(1279,1099011914909311159),(1280,7896026206651471315096),(1281,986376289995956366),(1282,101716369547318),(1283,531483586009358398),(1284,133053592027315),(1285,33249039131134402605867025),(1286,8633859919909361532990),(1287,1040450275608510671),(1288,3579091738698310737949),(1289,8929066404873313271962),(1290,1089973926376063130),(1291,1094503914618151066),(1292,3579091737048439660576),(1293,4464548966684787212313),(1294,4612122919274396975136),(1295,927820695659610193),(1296,129205234262173),(1297,36875705900513246224801823),(1298,4612217503662866128958),(1299,4612122919274195189789),(1300,4612122919274195181597),(1301,129205167038618),(1302,4612217503662865891387),(1303,12416393279),(1304,9039940540592490430638),(1305,133606502392039),(1306,544997684231815238),(1307,87971601801366),(1308,113810125045910),(1309,10738720918),(1310,1035927981598785678),(1311,113813011087519),(1312,941305654743367712),(1313,36574359983911165934452806),(1314,7342299588977828159502),(1315,4612231017211802476632),(1316,4612095880082298912797),(1317,4612122919274396909600),(1318,941364485729558681),(1319,941305654743367768),(1320,1040432681274695830),(1321,8486466158589753508040),(1322,4353868498943659786262),(1323,544999332425162777),(1324,3579091739248066535449),(1325,4501501006575298920503),(1326,977334451762331680),(1327,8486331036855090659496),(1328,4353895520541424107599),(1329,37782879889577884168896591),(1330,8486331036855292018862),(1331,8560329705974331457736),(1332,36875595084923220812709919),(1333,133605831114962),(1334,8966176092744169717970),(1335,69521204589668203077492895),(1336,100617260703910),(1337,4612231017211601076286),(1338,436897547735916576),(1339,103366643761311),(1340,1094504467595583690),(1341,8486285967319685120062),(1342,4612217503662664564767),(1343,4612217503662664507423),(1344,126459072635059),(1345,3468402267055859392541),(1346,4612194985665400275021),(1347,102266796490815),(1348,563003285842886688),(1349,8080642289268698595479),(1350,846779546095444138),(1351,15839617250),(1352,102815075917974),(1353,842273746370945177),(1354,4501442453732627988506),(1355,4501501001627026833463),(1356,4501537037571341279294),(1357,129206576603281),(1358,4612217503663738568766),(1359,133602609111123),(1360,4612167953620597465117),(1361,1094491271777910962),(1362,133603280773303),(1363,4501550550019490693175),(1365,7489873541567504572430),(1366,7785057475544413298710),(1367,430851192642043078680024645678),(1368,3579091738697908314141),(1369,4612194984016132972623),(1370,1067415241476603984),(1371,129207784677578),(1372,1094503917571113162),(1373,1058470171944542412),(1374,4464630040274307604542),(1375,4501537040869876162622),(1376,914292853273387078),(1377,129207382007995),(1378,8929061902373466046630),(1379,4501537040870748700734),(1380,4462672393412354845529447229800510),(1381,120407261962382),(1382,3948026620171965292614),(1383,1058466873409667279),(1384,436899747497377824),(1385,168800160959828339726026707254448675684418),(1386,810743601982406702),(1387,4612231018861204144216),(1388,563016481593196636),(1389,36574359997423614553620521),(1390,133055739748507),(1391,8929206035155875692742),(1392,120960977551517),(1393,1026924630433398941),(1394,129207382007965),(1395,2535600816102142132265419658395682),(1396,8929264583050610270409),(1397,1094495120404332701),(1398,534854176828931903333271257224),(1399,4169401058206027079705),(1400,1067478470241165512),(1401,3529537925511141810234006117400608),(1402,8486331036854822174870),(1403,4169401061505166336032),(1404,4464621029226963197977),(1405,7785075503138941591602),(1406,1094477526137757862),(1407,534854176828936409132123234440),(1408,33249408066022474269712398),(1409,4501550550019490897982),(1410,4612122919273658318877),(1411,1026942225773822109),(1412,986376289995956369),(1413,4501523528422330712126),(1414,508960090381475872),(1415,87971601793039),(1416,8560329705972183711912),(1417,927841585306673206),(1418,8929282601847367581903),(1419,8929070911221921120426),(1420,65288783422205408773849233),(1421,130306826453197),(1422,282281160255261593010564563010),(1423,4612231017210728341529),(1424,4243174525351855054870),(1425,53199119357155448965939336),(1426,73450729886136926427529384),(1427,932332544577454225),(1428,1044962122311327951),(1429,932333094467485841),(1430,124807925784691),(1431,98967590600824),(1432,1058466323519676623),(1433,113813011087505),(1434,8966135553749446967503),(1435,6161743979463571816470),(1438,1040449725382910150),(1439,127008023118031),(1440,87971601817742),(1441,8486466111304243068990),(1442,8412701696994047139994),(1443,465521978694990563564387024926),(1444,7342335626572550955106),(1445,1058472920455176334),(1446,1026942225639629000),(1447,6678442016945235722380),(1448,8966104026902922125513),(1449,972895731106570441),(1450,810742502202261534),(1451,4353949547791886106646),(1452,48664909506187461743329310),(1453,8375353294700285845542),(1454,4612208489314705178653),(1455,586853402463107160786244788366),(1456,37783396492990287110930457),(1457,932333094467453073),(1458,6309335972843594014818),(1459,20771662187726601073905051704949538850),(1460,6715425585332479049791),(1461,1049400842966925360),(1462,8966176092744169619654),(1463,134706080940236),(1464,436899747228549145),(1465,6715051742027816812576),(1466,8043600124601765904416),(1467,66196141802114401211973664),(1468,129758144315567),(1469,103366643802266),(1470,87971601817745),(1471,102265185591326),(1472,3579091738697773875229),(1473,1058448728716075162),(1474,122105197404643204859756578),(1475,6715330998190666883126),(1476,1094503917571096746),(1477,36574175444404033942659089),(1478,508960090113040416),(1479,129205167079578),(1480,837769594638655542),(1481,114363102478511),(1482,819754099772031030),(1483,986391685037899933),(1484,12214255646),(1485,4169401061505165942801),(1486,113813011087535),(1487,1094503917571219669),(1488,129206576603334),(1489,113261912383542),(1490,8670879537985821458572),(1491,4612185971318447603792),(1492,1058449279075868826),(1493,1040455773099507878),(1494,1094478076094881962),(1495,62871485144761566481203340),(1496,851280396406726710),(1497,553996086655254608),(1498,37783433413506082427076697),(1499,1040428282691272873),(1500,4612167953619255418909),(1501,990912328102273181),(1502,36876185524866912287842330),(1503,837769597994262591),(1504,8523422699330979070151),(1505,11812593830),(1506,121510062260368),(1507,15906611372),(1508,4612194984014454849553),(1509,95667176079409),(1510,1058472370632253582),(1511,4612194984015260254237),(1512,133605830893746),(1513,4612194984015663161404),(1514,8486322025807343861928),(1515,37783396506510984953520184),(1516,3579091739247462580241),(1517,7637650157790619729952),(1518,8634098664021563957402),(1519,4612231017210325729309),(1520,1094503917571063974),(1521,1094503917638443174),(1522,101716571013289),(1523,33249408066022474202529806),(1524,121510666354899),(1525,113256207884305),(1526,819750799357239312),(1527,87421577068602),(1528,16242221173),(1529,702645111263797276),(1530,981868288160776281),(1531,1089970077414260853),(1532,56219515161046939129290769),(1533,6863008549519725232191),(1534,837755298839748666),(1535,4464621025928226742289),(1536,124806650757288),(1537,968376736504078478),(1538,282281160255261575416230772770),(1539,986391685037899935),(1540,981884786002575423),(1541,100067235856447),(1542,37783396411923842470223897),(1543,119857237205085),(1544,1089950282781990928),(1545,8929205985121787617370),(1546,846779545021571226),(1547,103366643679391),(1548,8929066404873380380826),(1549,37783396492984789552783385),(1550,100067235987519),(1551,963870387493060671),(1552,37783101264018667076845585),(1553,70727990181595180941410334),(1554,842270998598623402),(1555,1094495120403939471),(1556,7969961829223346978968),(1557,4612208498113751015484),(1558,508963937866612783),(1559,37783396411906800039993369),(1560,102816149790865),(1561,65289410570967669760229521),(1562,36876591447815424607707186),(1563,990912328639144093),(1564,15638143144),(1565,8043492053604476100638),(1566,8523233530552564129959),(1567,129207784562858),(1568,569515289851666685586983674001),(1569,4501537040869876023343),(1570,1094503917571137740),(1571,1040455772025569327),(1572,15638077608),(1573,1094498966547349654),(1574,8412557571359201657000),(1575,10201276503),(1576,4501537040870077489214),(1577,5829855740962542395422),(1578,14362542169),(1579,133049028092016),(1580,1053910488633172043),(1581,1058472916629209118),(1582,86871619870750),(1583,12282224793),(1584,114910240571529),(1585,1058432781501906974),(1586,1058432781971808286),(1587,128104850071694),(1588,35667112144808293027143702),(1589,8634098642579275219111),(1590,819754100107386934),(1591,1058460825156141226),(1592,4612167936026263937053),(1593,37783433147766762685849629),(1594,65288783476248604570755208),(1595,4501537037571341140015),(1596,31240590312484671468248254063212470298),(1597,85770228736031),(1598,133605830852786),(1599,120410617364573),(1600,73450914556265487358607560),(1601,8670996655768945770638),(1602,4612122915973982584861),(1603,927820696397815889),(1604,7600761199081552486428),(1606,1026922432148373672),(1607,125356742205612),(1608,4612231017210392829981),(1609,129204428857486),(1610,129204428857503),(1611,8929206034048377094166),(1612,1058449279075877039),(1613,111612242813098),(1614,1925349),(1615,1099011914909573335),(1616,1035941172315086919),(1617,5571448188348534546502),(1618,846779546028294305),(1619,11812593819),(1620,127008760987814),(1624,31133418919791602168225814),(1626,114363102224526),(1627,126452159619177),(1628,96218006151325),(1629,96768768606367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae403d800716a9 0xadc17180490576 0x2d642ed4aa98252 0x65c33d82b50b72) (w 0x19fc5548479145e 0x18444558389071e 0x19ec15a85b90826 0x1a143188a2f032e)) (q (w 0x22ae1a589b48bb7 0x1a422edc5db0d1d 0x1a4c115868d0c16 0xaf434788671442) (w 0x19440cb867b056a 0x86462645db8bb6 0x317423c4aa9842e 0x321259cc0ab0b72))) (q (q (w 0x1944055813918ba 0xa8a59dc5db0d0a 0xaf426e4b598456 0x65c33d8b3b1917) (w 0xa140da8b549677 0x65c33d82b50502 0x32ac15b82e29957 0x4e43088651057a)) (q (w 0x19ec15a8129027a 0x176c59d8b39032e 0x315423c42b78d0a 0x2ce600d82a68bb7) (w 0xcc43418bbb0ca1 0x135421e8443089a 0x1a1434a84ed056e 0x65c33d85b70b5a)))) (q (q (q (w 0xc744bf4b3b8d1e 0x1a525ddc3f907fa 0x322c3284cab856a 0x19ec34282b7089a) (w 0x4e464242b7832e 0x322e5ad8c7c990b 0x30aa656c84903f5 0x7742704c2b8a96)) (q (w 0x8243084caf90e6 0xade15b86949967 0x31fa65ec19b1951 0x7465a4c7f875a) (w 0x9b40bd8c4c996b 0x69459d4cbf84d6 0x65c33d81c10d1a 0x5ec5d542b7856e))) (q (q (w 0x1a0c46e89b49677 0x1a4444d88ef17be 0x94346869f0b0e 0x1a4c2af86950382) (w 0x1944156817b0d16 0xae45aa8285057a 0x2a7c2d1489b8576 0x8dc51248dd884e)) (q (w 0x157c34a82b7153f 0x1a2c0bb86770a22 0x2d54079868302f6 0x226c15582bb0572) (w 0x2d5414282690d26 0x1a4a44dc2bb0572 0x1a142268bdf909e 0xab444d822b0d22))))) (q (q (q (q (w 0x226e34a82bd0ca2 0x1a2a660c211176d 0xbfc33f4cc38a06 0x294e1a28a52998b) (w 0x25a2663c5890b45 0x294c4e586111882 0x1a343418389073a 0x1a542c385891766)) (q (w 0x17b420283e50d1e 0x1a1c33a867d080a 0x19e43478695055a 0xd141de89b492d3) (w 0x161c2c4868d0d06 0x19d433e85ed14a7 0x17b642786910d0e 0x17b42088a5316cd))) (q (q (w 0x19d433e89690d02 0xaec15c8b55030e 0xb5c16986790d1e 0x1134349884f0d22) (w 0xab434a82bd0ca2 0x1a041de88aa8bdb 0x16245d98683080a 0xe3c4ce868d18a2)) (q (w 0x12e434885ed0cfe 0x1a2c2b68693109e 0x226c33c82ad056e 0x1a54342844d046e) (w 0x17b634782bd0ca2 0x226e34889190d19 0x308a4b4c5850b0e 0x1a42529c44d1232)))) (q (q (q (w 0x1a3c2f68a5317be 0x19441568685089a 0x33022f6c695057a 0x152c2d04a53837a) (w 0x9dc4634b6789da 0x2ece2c28536918f 0x2f961248be51801 0x308e010802512e1)) (q (w 0x31060cb81f50c6d 0x10ea4bec05712f9 0x190c0b54cc9803e 0x33363ad816a9997) (w 0xa14667cc0118f9 0x334e38a816a99a3 0x335638b81710d91 0x1daa66bc1970531))) (q (q (w 0x1aa266cc5110a1a 0x181266dc29f032e 0xf44564cdd8906 0x6a428684d499bf) (w 0xccc39b4ce18b2a 0x165414c4ce38e22 0x65c16686c48533 0x23462c888d099cb)) (q (w 0x17d2673c2ff13d9 0x16343774ce98666 0x15b43b74ceb8b22 0x264047863c99db) (w 0x8842b4825a99df 0x4ec09c860c99e3 0x18d404886ca99e7 0x4cc30f4cef99de)))))) (q (q (q (q (q (w 0x65c0f641318262 0x33de3a4816a99eb 0x22b267cc75702d5 0xf40f74cfb82e2) (w 0x33d601e8cf499fb 0x16ea67fc90d04d1 0x6a467a4d01846e 0x2eec21b4cf58a1a)) (q (w 0xdea681c3bd130e 0x65c14b4d0588de 0x34262c587549a0f 0x7042748a810555) (w 0x1d52540c9b501e6 0x2a04685c74d0b0e 0x342668486e90946 0x343639b85890ea9))) (q (q (w 0xd2c3a64d099a12 0x1d542c485870e6e 0x6dc5ac4d099a12 0xb4c1408cd11a1f) (w 0x344e0b888c69a23 0x2e0c15182d71379 0xda427f4d15837a 0x144c02188ac86d3)) (q (w 0x34661ed85589a2f 0x43c085803708a5 0x347628885ba9a37 0x263a68fc2371125) (w 0xb4415b498f8766 0x74009842c9a43 0x1b5c0b8876a885b 0x1c623f6c1ef0fda)))) (q (q (q (w 0x1812691c5130a1a 0x9840fd4d2589da 0x6d45ac4d278546 0x7d43714d298576) (w 0x143c1bc4d2b832e 0x165c2144d2d85fe 0x7840ee80789a5f 0xb2c34f8b249a63)) (q (w 0x307c37283af0456 0x31f2699c1e5032e 0x3402532cbd114ca 0x161c26587d91a66) (w 0x128c26784810e6a 0x2aea267c4830e62 0xe241c7870d134a 0x14440f549a58e5e))) (q (q (w 0x1b2c0b881e5183e 0x9cc4aa8c7c9a67 0x81c10285c1046a 0x307c34c87271a66) (w 0x1b2c2b6817103ca 0x3b44d449558e66 0x34d602281249a67 0x1cc4372822b14c9)) (q (w 0x299639a85850b16 0x7342a585510b7d 0x13a20e6c5a30b4a 0x1b940de85bf8696) (w 0x1cd42c4858b0e46 0x34e622485e29a6f 0x34ee0de8caf1519 0x2d0a69ec04b1681))))) (q (q (q (q (w 0x1cbc28182370946 0x2a161ca8a849a7f 0x102c208854b0bbd 0x13822efc5810afa) (w 0x29944aa81a5156a 0x17e44d28d370d5e 0x162439884850e46 0x1c9439a8d3f0b0a)) (q (w 0x140c39684a30902 0x2556399872f0972 0x21cc65781df1519 0x2a3a4d2c1bd09c2) (w 0xb2255ac52709d6 0x305a69fc54913fe 0x51c1358121053a 0x1ec41388c550136))) (q (q (w 0x12e425187df0afa 0x2c2432f4d418e66 0x2c26221844d0e46 0x307c6908d3f1a81) (w 0x1b9439989a50d5e 0x1cb43978955032e 0x10341c149558902 0xe12206c04f03fa)) (q (w 0x12a417d8d418092 0x1abc26784d503ce 0x186c2938203081a 0xe241c7839d0e1a) (w 0x161c2768725133a 0x142425187df0e6a 0x1cbc39984b912aa 0xad40a381f483cf)))) (q (q (q (w 0x15f42c08d3f18aa 0x1cd40cb86e50e66 0x1c34206861a8953 0x112c22485e8899f) (w 0x7140d2887292ab 0x35160e088729a87 0x27920d6c1ad03d5 0x27fc1158c7d0382)) (q (w 0x28662088a1893cb 0x214269cc44b1a71 0x5f45e14d47844e 0x352e0f3872b1a93) (w 0xd4c1e7854b1639 0x24042d08527062e 0x161c28084ed12e6 0x152c2a88c04862f))) (q (q (w 0x353e18c847c9a9b 0x3524408817d1979 0x7b400181749023 0xe6458e400383d6) (w 0xe646a7852482eb 0x178a2d8c5b10b5e 0x11ec205841106ae 0x14b21abc51708fa)) (q (w 0x1a0258ec5df072a 0x13c02b861b026a 0x12c46338ca8997b 0x2c7427785de9a9f) (w 0x2c765da847689df 0x12fc28d85151a72 0x140418085f709de 0x145615885c089df))))))) (q (q (q (q (q (q (w 0x1cbc39984ef0b75 0x1bec39381e70e4a 0x13be11b87350b16 0x186c206c2150819) (w 0x24ba5dac39d0e1a 0x13c65e861b06ae 0x1bec2588d4f096e 0x79c39584810e4e)) (q (w 0x1abc3998725046e 0x1cbc282870d0a0e 0x15dc1cc852c86af 0x13c42d285a11a72) (w 0x1702296c58b0562 0x1aba139c27504e6 0x1cac283835702fa 0x353a1abc72f03ce))) (q (q (w 0x2ad2497c17d1252 0x170265ec4b1096e 0x138427587fb0bca 0x32f40b681eb034a) (w 0x1b2c1ab892f0d5e 0x17dc2fc852d04e6 0x1c9c37d872d0602 0x79c39584810d32)) (q (w 0x1ccc39787350e4a 0x34e42cf435789de 0x13042bb815d0a5b 0x1fec29383990562) (w 0x14042768973062e 0x1bec2c584ef06ae 0x1c940f386990e4e 0xc5e399872f0e6a)))) (q (q (q (w 0x2b1a1abc0430d01 0x149e11b84ef8b0e 0x2b1e397892f8e6a 0x79c39584811979) (w 0x350c0d64d518e5e 0x141c6a8816d03d6 0x26942fc86af0ba6 0x1b94563872d0602)) (q (w 0x1cbc0f38481062e 0x69400186ae835b 0x61c0cd88731a96 0x12042588ca902be) (w 0x158c3f185af0e56 0x15740d585f90ba2 0xc5e0f38733035a 0x8c386812706ad))) (q (q (w 0x59463e82670692 0x69401d84e910e6 0x5f435781eb03de 0x1cac240831702da) (w 0x1cc43f185af03ce 0xc5e39981ad0aba 0x1b9435781a90005 0x66c0cf869f1a96)) (q (w 0x12c46548161030e 0x1f8c2d7872b0902 0x17e42e887310ac6 0x1ccc0d6855d0356) (w 0x156a001c72d03ce 0x27fc4e988b107aa 0x7ac0d281a90dca 0xc0b6817d0d5e))))) (q (q (q (q (w 0x16bc0f3872b0902 0x6b42ae87310fc6 0xe18b872d0e66 0x177c164834d1889) (w 0x1cac39386fb0afa 0x1ccc39a872503ce 0x2aec39141878e5a 0x73430d84430676)) (q (w 0x62c2e081cb0416 0x269437287fb030e 0xc04357870d0bf2 0x147428385050e5a) (w 0x16a42d785010a32 0x79c24086990e4e 0x1ccc39787350e4a 0x2a142ef41878006))) (q (q (w 0x1c8c1a58ab8835b 0xd342c285890e62 0x102c2ba85e30b3e 0x14842918d3908ee) (w 0xc042fb81ad097e 0x1cac39386fb0e5a 0x1cd4392823703ce 0x61c00187330e5e)) (q (w 0x61c39a8237153a 0x160c2088d38835b 0x1fec15785210b46 0x8d463e822b0dca) (w 0x81c1028d4d0b82 0x352c2fb85f90d5e 0x1f8c2ae87310356 0x1c9c37d81ad0b4e)))) (q (q (q (w 0x1c940f384810d32 0x80c399872f0e6a 0x34dc2dd41ad8006 0x1cb40c382370902) (w 0x34e4208857a83d7 0x162c3fd81cd0a42 0x13ac2c285a0839b 0x1b944f28a8f0e62)) (q (w 0x17043658239039a 0x1abc10282731a9a 0xc042fb85f903d6 0x1a6439386fb0e5a) (w 0x1cd439281e70902 0x6b40c587330e5e 0xe245da41cd8006 0x13b4392899d1566))) (q (q (w 0x7ae39a85870e5e 0x168469c81cb1709 0x62c25f85770b3e 0x167c238857a8397) (w 0x7ac35782051a9a 0x161c27681cb133a 0x1a6439386fb039a 0x1cbc39a872503ce)) (q (w 0x6b40c581870e66 0x2a3c39641878006 0x8e42d084eb09da 0x17e435782050b82) (w 0x15742b881ab1a96 0x62c0c385a70fc6 0x1ccc0018203035a 0x1a6439387350e5e)))))) (q (q (q (q (q (w 0x2a3a001c1e70902 0x120425441878902 0x14b20c5c0030b66 0x13ac0c581ad897e) (w 0x1c943998d3f030e 0x1c9c37d89a5183e 0x65c37285ad0902 0xc042fb872d0006)) (q (w 0xa74135418b83ce 0x2c242cf41cb982e 0x1cd20e6c61b0292 0x16dc55a418b8316) (w 0x6b424080030e5a 0x1cd42d687270df6 0x13ac0f383010bee 0x1ccc69f8725030e))) (q (q (w 0x1b9439689a5183e 0x61e2408003032e 0xb8c04d82bb197d 0x186c13c81490c7a) (w 0x81c10282090b82 0x62c13881870406 0x1abc60f8d210e66 0x1cb418089a50bf2)) (q (w 0x120434c87290e4e 0x65c37281e70e56 0x2ffc30d41878006 0x51c0a4818b8c7a) (w 0x1b942dc82b503ea 0x72c40b41ad832e 0x1b9451781470136 0x7320e5c255032e)))) (q (q (q (w 0x34840e5863d17fe 0x6b44088d3f0d5e 0x16b40f3872b0902 0xc0cb86e50b72) (w 0x1cd40c384ed0e66 0x3092001c72f0e4a 0x310c35741878376 0x736015810a835b)) (q (w 0x1ea0f3c0eb0c01 0x17fa105c07d0026 0x6fc2e6429d80aa 0x1c8c0f3865e862f) (w 0x79e21e8443089a 0xe741c2804f0c35 0xb24471434d8712 0xd5e39a858b0e62))) (q (q (w 0x1c3430d80491359 0xf561c4838f073a 0x1f7c2ae848b0e61 0x5f418b44a98e66) (w 0x141439586af0e1a 0xa7228cc5030a0e 0x2d945ac429d82fa 0x14861ab86ca8a3b)) (q (w 0xc2a291c9291925 0x7fc18f84b5009e 0x11c0158ba4863f 0x1c8c32f80e90696) (w 0x2102296c443089a 0xc1ab4571808e 0x2c9c34045758e66 0x34bc06989b701be))))) (q (q (q (q (w 0x2ae455d83310e46 0x1cd429682370676 0x3144386452d8e4a 0x1c9439a858b0a5a) (w 0x14b640886cb0aea 0xe241c7840d0e19 0x1cb428084ed12e6 0x1cd4392858b0a5a)) (q (w 0x161c2768b64881b 0xb1c3968a8d0a02 0x5e420686e5134a 0x1cd40018729063e) (w 0xbec1a6870c863f 0xc2958a43071e 0x1cb21a6c4b90a06 0x103639a85871a6e))) (q (q (w 0x14b6399834d0e49 0xe744b985230e59 0x1cd4392831f0c36 0x20c218fc52d0e56) (w 0x186c0f9839d195e 0xc7c10882151952 0x1cd4392852d0e56 0x294c1638a8c863f)) (q (w 0x1540fe452d837a 0x14822bbc1bf0aeb 0x1ccc0018bc302fa 0x1ca429686e50916) (w 0xe742674583863e 0x13b44b98389071e 0x160c39685010b0e 0x1482267c7350e4a)))) (q (q (q (w 0x122c39980030a32 0x32c60b80a88a33 0x16d412283ff18aa 0x6f414e81e70546) (w 0x141438685190dca 0xb7416b87330e4a 0x844106885105c2 0x1cd424587310b0a)) (q (w 0x122c39885850b76 0x133c18f8735046e 0x85430d839d1062 0x79e39a8725099e) (w 0x1c940f3834d0e55 0x2d940fd41e78e66 0x9a214ec4ed0006 0xb74108820d1a8e))) (q (q (w 0x1cc4254872d053a 0x1f7c2ae817d1022 0x79c2d785a70fc6 0x148a0f3c7330e6a) (w 0x323a14ec1e70406 0x5f413481fb0366 0xd5c29b86cb043a 0xa7424587310592)) (q (w 0x1ca429686e50b16 0x80c39987350006 0x13bc396429d83ce 0xa7639a8237053a) (w 0x12a40d288d50e59 0x1f8c0be881103f6 0xc14e85af0b4e 0xa760f382030e6a)))))))) (q (q (q (q (q (q (q (w 0x1cac28187df1a01 0xd36206831f853a 0x26f4155853f1155 0x162c39186e5037a) (w 0xd34247831f0b12 0xa740f382030e6a 0x79c0f5872c83cf 0xa7439585030972)) (q (w 0x8dc0d681e78e66 0x26ec196807a835b 0x1a0425787c30292 0x1e3401d804305f6) (w 0x7ae39287290be6 0xa761a28ab71585 0x1abc283893d151d 0x1c341c7848b03ce))) (q (q (w 0xcc40f5431f8e4a 0xa7438684eb09be 0x1b942c287310916 0x1cd42c487230b16) (w 0x2a3a0f5c2090c36 0x2c44177815f09fe 0x21a21a6c48b1902 0xc7c0f5834d096e)) (q (w 0x122c4f2829d0e1a 0x162c39887230dca 0x1c940d685850b12 0x7ae0f386af0e6a) (w 0x6b4532898d0d95 0x79c35785070006 0xd36399872b0972 0x1cac25c83d51859)))) (q (q (q (w 0x2bf21abc5890e46 0x5c4365822b1a22 0x162c37284a702da 0x12e41a6848f035a) (w 0x1cd400181eb0e56 0x79c35785070e66 0x2404226865e83d7 0xf5611b8a9c869b)) (q (w 0x80c245829d063d 0x1cc4497872d03d6 0x1b942c487230b0a 0xd5c39a81ad0b16) (w 0x1cb40f58203035a 0x1ccc39a8725125e 0x1c320d6c1e70d5e 0x14a41c4838f0f96))) (q (q (w 0x1abc2838a8f09d6 0xa7646087ca83d7 0xc7e14e84f91889 0x12a40f381eb0e49) (w 0xc7c54741eb835a 0x29d4094807c863f 0xc6c19084ff03c2 0x15cc3d68c8105de)) (q (w 0x1324533431b896e 0x13ac18d886886af 0xc7c386838f151e 0x7ac10182090c36) (w 0x79c35787250952 0x6b42ae87310fbe 0xb4c43341eb8e66 0x147218dc22b15fa))))) (q (q (q (q (w 0xc6c0bd88510576 0x3494372822b0596 0x1cc40f5872d09da 0x169c3f187df0aba) (w 0x79c3578507035a 0x6b600187350e66 0x1cba0f3c34b1501 0xb6465241ad835a)) (q (w 0xc6e1158d1483d7 0x14b4529820d1801 0x7d4458831b091e 0xc6e0de89a503d6) (w 0x305a18fc0ed142d 0x197c206c2bd0286 0xc7c1648b5d0953 0xc6c3578c1f1a42))) (q (q (w 0x6b40cb86e50e52 0xd3218dc7330e4a 0x1b9415a81f50286 0x7ea18fc725032e) (w 0x31f416b82bb18d6 0x2d9411588b116b2 0x1b942db85ad0006 0x1cb418f84ed032e)) (q (w 0xd360d6872f0636 0x16b41a682c90b41 0x1ccc18d872d09da 0x12a21a6c1ad0e5e) (w 0x72c31e8409190a 0xc7c1a686af1a42 0x1cbc399831b0e5a 0x6b40cb86e50e4a)))) (q (q (q (w 0x1cbc0c587328397 0x7d40a481470e4a 0x65c37285b9056a 0x1b920c5c735035a) (w 0xab40d6819710ce 0x14da0e5c7350396 0x87411587310592 0x16b400187330396)) (q (w 0x6b40cb86e50b66 0x65c51640038316 0x72e06a865e8317 0xb262c5850111a9) (w 0xefa18dc1970b75 0x57218fc54713b6 0x2344ac434d9a72 0xacc68344a982da))) (q (q (w 0x13be1598bce899f 0x14662c5819718e5 0x1caa231c4631495 0x65c3da451d8a06) (w 0x14b60cb88d08a43 0x15ce3cc8bc50705 0x33822c1c4810c09 0xa522e8c4ed0666)) (q (w 0x46412f4295832e 0x354296411983e2 0x335a302c2b30bbf 0x65c63b46998b16) (w 0x1c9e2e583008d5f 0x14da394c04303e1 0x17dc0ae83010a9a 0x15360a882e28a6f)))))) (q (q (q (q (q (w 0x2502340ccef0d01 0x37c46e47b5807a 0x218a40bc58b0886 0x20c627489290042) (w 0x65c06f8835102d 0x77427248178b16 0x120c164483583a6 0x22c62ae87309083)) (q (w 0x1eea468c4b91859 0x238e2c588d5832e 0x1d2497c1771589 0x7c41a493d8172) (w 0x19bc2a586729283 0x1f6c457876a92b3 0x1ddc285871c8fb7 0x161c2c4873c936f))) (q (q (w 0x1c7c1c888789377 0x1d0243cc479080a 0x159c3c149d38b0a 0x110c3a149db8ac2) (w 0x2a243a14a438f0e 0x13760dd84dc9497 0x2372532c8bd08f1 0xeb429948dd8b12)) (q (w 0x8ac427875094eb 0xb9417483ee953b 0x1a3c48c8cc2956b 0xf9c2134ab99112) (w 0x108c4e643e788f2 0xe743c0442388f2 0x2b1e02a894e939b 0x1392584c443198d)))) (q (q (q (w 0x16244e94b2789f2 0x161c2c2877693a7 0x224448c888e96bb 0x22462b789e0911f) (w 0x1cfa4f0c8bd08f5 0x2c343134b858a02 0x11e4202862a974b 0x140438d487990f2)) (q (w 0x32243f74bb58a16 0x321c3f74bc58ce2 0x21e45e2844d0f0e 0xcb6196800e8fdf) (w 0x2fac30c838f0c4d 0x32ac16786de90f3 0x163c3c24bc5856a 0x1c5a4e9c9d30e8a))) (q (q (w 0x307e2898bcf8a22 0x1b7a612c44d0825 0x116439f4c458b0e 0x15bc2b586d498e7) (w 0x16ec4fa8bce98ef 0x320610781fc979f 0xf9467780930c61 0x323e2c289f4990b)) (q (w 0x20ba520ca4100ed 0x33642dd4ca58132 0x251628889449957 0xf9e2dd85a707cd) (w 0x1a3a661c8a70ec5 0x21e423e4cc795ee 0x144c283871a99af 0x341e503868c99c3))))) (q (q (q (q (w 0x1872568c44315a1 0x1a5268ac62d0886 0x11144f14c3b9876 0x37c2cb83e693c7) (w 0x34be2c589f487cf 0x34de2d785a90a71 0x1d1269fc89b0d15 0x5ec5624d438b16)) (q (w 0x352e51386589a8f 0x354624c84950af5 0x354e32b85630ce1 0x73a6aac17b15f9) (w 0x73e2cf85a306aa 0x4421aac1b5054d 0x1c0394d57806a 0x11f41c4807c9ab3))) (q (q (w 0x1e7424588b49ab7 0x357e4e985ba9abb 0x35863c0858b0de1 0x9b26b1c0df0d89) (w 0x165c6a14d658326 0x17842f7839e9a87 0x11e41e383110882 0x354455a83eb07da)) (q (w 0xf9a1cfc4050f66 0xf1e3a187870886 0x8f21f3c9090ef1 0x157438e423d88e2) (w 0x17861448b1888e3 0x17be1418227061d 0x5ac14180850195 0x1d2484c7670bc2)))) (q (q (q (w 0x27dc3a54ab58056 0x359e00380c69633 0x22c64ed88b10e65 0x318e2b6856918c5) (w 0x35a63c085870ee9 0x26ec3a285930ef5 0x35ae11482a49377 0x35b63c085890e7d)) (q (w 0x35be38c84ed0e35 0x31dc395856d0d95 0x23bc10e8bb28d97 0x157c345472b8902) (w 0x6a414c4bb38d26 0x1dec221873c8533 0x35c61b181e298ef 0x33a6b9c38900f1))) (q (q (w 0x171c13f4d659aca 0x23f647e82a28b8f 0x34726bac2ef16d9 0x6a45344d1d8abe) (w 0x35de0e9816a94d3 0x35e62b485650da9 0x33b66bc8ced0db5 0x1dda6bdc12f0cb1)) (q (w 0x35f667586f30b2a 0x1c822c6c58d0ef5 0x101452a4d7f94e6 0x158c3664d8185fe) (w 0x63c2584d838e86 0x165433d4d858336 0x4d43074d878d1a 0x164c3a14d89825e))))))) (q (q (q (q (q (q (w 0x5fc6544d8b8ef2 0x32ce659868e9b1b 0x1e1c3388bb90e85 0x1bba6c7c6f50ef2) (w 0x289c6444d918b16 0x1bda644c47d190e 0x1a526c9c5950b0e 0x6a43ba4c7b98f6)) (q (w 0x158c3c34d958de2 0x161c34a4d978dbe 0x287c4b94d998d1a 0x367645885ba9b37) (w 0x2bb604f8aed061d 0x367e0b081650435 0x15566c485550c21 0x19ea6d0c38f12e5))) (q (q (w 0x1a3a6d1c6e30086 0x1bc26d2c69512e6 0x339466d491d923a 0x369e415814703ea) (w 0x20826d4c5910d21 0x127c0b548219a86 0x36ae1c78b809a87 0x1a0a631cc630cf1)) (q (w 0x21526d6c67b0b2e 0x1e126d7c95f0b16 0x1bca6d8c5910b16 0x36c437b8db38b0a) (w 0x1b24553871e9b6b 0x36de67085ba954f 0x36e633f81350c31 0x36ee36285630de9)))) (q (q (q (w 0x18826dec5890c39 0x162439d4dbf826a 0x36f66de862c9b83 0x7ba096c12d0cc5) (w 0x158438f4dc38086 0x1c8428c865c9b8b 0x7bc28986e30cfe 0x72c3724dc78fba)) (q (w 0x37264fb86928397 0x372e3078b810c39 0x37363368b810e7d 0x28726e7c5071459) (w 0x165c3794dd1826a 0x16443a04dd38b1e 0x18da6eacdd30dce 0x1dfa6ebc63f0b2e))) (q (q (w 0x19126ecc6d90ac6 0x1b126edc6350ada 0x108a6eec6cd0b2e 0x108e04885bb080e) (w 0x377e099812f0c5d 0x377c31881390ca1 0x378e3af816a9bc3 0x379631d84150e3d)) (q (w 0x1dfa5dec5931779 0x5aa6f3cc5515ee 0x105437a4de98e72 0x18ac20a860c9bd7) (w 0x11e423d8de50722 0xa6606a82989bdb 0x183a6f7c62102d5 0x33ce679862f027a))))) (q (q (q (q (w 0x37c65c481d914f1 0x16bc2b083c710ad 0x10543c343c787ca 0x37ac31b4df38c9e) (w 0x37d622686709bd7 0x37de1f285611072 0x37e632e844d0e41 0x11f423c8443190d)) (q (w 0x1e04226866c990f 0x37b42218df29bf7 0x193c20387349bdb 0x37fe10b8de29bfb) (w 0x321a6facdf50f0d 0x35543ef4c879bda 0xe3c3d34ded9162 0x380623c847b1bca))) (q (q (w 0x18c22edc8bd0bb5 0x1832701c135027a 0x381670186110266 0x1c8a6e2cdc50e19) (w 0x197a703c7430ac2 0x1cb2704c6710ac2 0x363c2b0865f1772 0x2ee6703883910ae)) (q (w 0x1972703c2611951 0x193a705c63b0272 0x345409e863f0886 0x383662a887908ee) (w 0x2ee2707ca7312ad 0x19b243bc7df10ee 0x31e25dcc6490272 0xf840444c7981aa)))) (q (q (q (w 0x379a708c10b0222 0x384e1f28dc50ac2 0x36da70ac0a504d5 0x34843718db78b16) (w 0x348469786f09c2f 0x2ac7098e17071e 0x85c1714d2f88fa 0x18ac70bc14f1c27)) (q (w 0x2cbc161877f073a 0x255a70cce15044e 0x38644584e1b8582 0x37dc2b080ab07ca) (w 0x36466c98d909c33 0x38766f18daf1885 0x1e7445a83451be1 0xd1441184389c3f))) (q (q (w 0x3886210858b1b22 0x79470e8e1f0b75 0x38541138e211c3b 0x10f405583e51a42) (w 0x19b270fcd2f1c32 0x348470f86591b9e 0x16ea6e7c44d1c32 0x36c46d94e1f9a42)) (q (w 0x373c564cac91b67 0x34840f283891c32 0x373e23e8d2f087a 0x18ac01a89790221) (w 0x1dfc23e8389073a 0x22140b582c305be 0x10f41f285611bee 0x388432c48858502)))))) (q (q (q (q (q (w 0xe245648e1d0b16 0x113421e81e508fa 0x34bc6e788850502 0x21642dd4ac99a42) (w 0x1a3a697c58b07ca 0x19ec6978dcf8a0e 0x2b266908ac90266 0x25bc3464d2f88f2)) (q (w 0x297c134891902da 0x25be69081e5044e 0x147e2cf851f0af5 0x13b448085e50a29) (w 0x20417d89cb0d1a 0x15442f488530be2 0xe6428f88ef0a9e 0x19fc23b8389072a))) (q (q (w 0x2164349868f18a2 0x19d4343867b0b16 0x2b2469781330cfa 0x20621083e51a42) (w 0x4cc3908af70f01 0x364c567877a8a2b 0x4cc23e83890b76 0x14543c0850713a2)) (q (w 0x20434a8133106e 0xb046f440819a42 0x34841e345f18586 0x1c3a1e3c1330102) (w 0x310c39f4837943a 0x348441083c70886 0x29413648ef8102 0x2ac3ef8a1d82f6)))) (q (q (q (w 0x101c1e3828507ca 0x110c6398d14878f 0x1c7457b877c9593 0x3712567c4070266) (w 0xf9409980ab1bce 0x8ac70a4c738ac2 0x34bc44284789a5f 0x22c420381330156)) (q (w 0x221663983c707ca 0xf1c44282851bd9 0x27d441b43c787ca 0x348404085151042) (w 0x22161e384070266 0x31ce3718af70de1 0x108c23c88ef0e89 0xe7e6e8839e8847))) (q (q (w 0xf1c0998d210845 0x1cfa211c4070102 0x141c3c0877f073e 0x204442836d0846) (w 0xf1c04884070266 0xe7e17f846c8103 0xe641a983cf15a5 0x122c4f244238f62)) (q (w 0x23be15d8d0e910b 0xb2c63e8d291801 0x37160408ad38456 0x14545678ce11125) (w 0x16343c24acf880e 0x2d762dd858d96ba 0x379e24d8c4d1c29 0x379c6fbc0f31455))))) (q (q (q (q (w 0xa046fb8c009bcf 0x2d726f3cb151bce 0x2b3c6f38df7916a 0xf940558d2103ca) (w 0x2066e28081078e 0x2c8639f8b210ef9 0x2046f3c9d31886 0x2442038d211b8a)) (q (w 0x2aa452f4081878e 0x16ec2c58c729b8b 0x101c099851519c2 0x10ec29f8ab68a2b) (w 0xe244e54c738872 0x4cc4f687b305f6 0x36443bd49ed880e 0x16ec70ccd931b23))) (q (q (w 0x14544f688b51c3b 0x14561e38d2103ca 0x7941f28a1d14f5 0x208404082850156) (w 0x145669083c70a2a 0xa141f280ab1a5d 0x32fa4f6c5150102 0x57c58a848f014a)) (q (w 0xf940558df702c6 0x27b45678de7050a 0x2442038d2103ca 0x20628a8081078e) (w 0x10cc1e3c43d1c01 0x264228ac3bd0696 0x26524f6c3bd078e 0x6b2567c2f107b6)))) (q (q (q (w 0x4cc0408d2113da 0x2b3c3fc4d2f8156 0x15141318932959f 0xe744b94acf959e) (w 0x388610489729bcf 0x10f45ed4e23873a 0xef41a287c112e2 0x123459a8a6a97b7)) (q (w 0xef44538bdb0a6a 0x389646084e4966b 0xd144b88c2312f2 0x34bc59a80029c4f) (w 0x1cba697c0810266 0x1cd43868443161a 0x110c586470d8e46 0x2154416895e8e47))) (q (q (w 0x22f4700482d9bd2 0x78c16d81149c53 0x2fd216dc2c30062 0x38ae43c847d190e) (w 0x139a716c115029e 0x6e4716845306ca 0x38b2273c2c30062 0x118c5fa43c7878e)) (q (w 0xccc4164e2f9be6 0x38c66f48cd3199a 0x286e45e8a1b1b1d 0x286a54ac0df1529) (w 0x110c54a4a1b8266 0x20846f4885512be 0xf1e01883c6952b 0x150c1fa8d7516dd))))))))) (q (q (q (q (q (q (q (q (w 0x127c24583b904d6 0x5ac04484e696df 0x2a3c24f8b6f044e 0x20da273c3b90916) (w 0x38c241bc7211bca 0x80c17182c30582 0x38ac0a788371a2e 0xf1a68bc26902da)) (q (w 0x89c54a80890586 0x1c341dc84e71a2e 0x34bc1d68e290102 0x27ba1e3c0ab0266) (w 0x38ac25980351892 0x114a137c26f07ea 0xc420f8e2d05de 0x9bc13284ad07f6))) (q (q (w 0xee4140808917a2 0x9bc29f8e0684df 0xb7c16e82d3152a 0xeb471483c70502) (w 0x204697870d0156 0x345c714426f8266 0x32a21e3c5470916 0x29b424587f704ce)) (q (w 0x35d61618e1689cf 0x363e13684ad07f9 0x385e7148d751c55 0xf1c1138e2d82d6) (w 0x1ec71543c7914e 0x38c627d83a5085a 0x1fe417882f50022 0x229c5e885450916)))) (q (q (q (w 0x107c17a8e308ff3 0xff41fc830713ba 0xb4c3fc826309ce 0xf1c14082df05ba) (w 0x1c34055826f114e 0x9be09980811a5e 0x4cc0558e171529 0xeb44538e2c878f)) (q (w 0x79452f8227078e 0x9bc0998d2f0156 0x4cc0558e2a878f 0xd8469881e289cf) (w 0x454010801b08a6 0x22427380351a36 0xeb41dc8e29152a 0x204697870d0156))) (q (q (w 0xb7416f82810266 0xf1c56783c705a6 0x204697870d04de 0xfd425a426f8266) (w 0xe244f743c78a7e 0xffc1f9847d0966 0x1cfc40b86f0896b 0xbec1bc838f0f02)) (q (w 0xab41e384b507ee 0xac021814f05c6 0x38ac41b8e290432 0x5ec1368a7119c2) (w 0x230440344b5850a 0x139e015807d00e6 0x7c40d28e29029e 0x31f40b68193091a))))) (q (q (q (q (w 0x8640af816114e2 0x20dc02185131c56 0x110c41147f99a42 0xa5e06982970dee) (w 0xbc41dc83dd1329 0xab414b810d0112 0x10f40a7802b05c6 0x1fe410e8e011c52)) (q (w 0x20846908e2b0432 0xa5e25a828502c2 0x4cc055870d04de 0x2732137cd2f0102) (w 0x11f423c8d151592 0x1de4711862a896b 0x12d46f984150f4e 0x1dea25ac1330156))) (q (q (w 0x3452386c73d08c6 0x6a40f8847b007a 0x1bc471086168ff3 0x357438687f90dee) (w 0xe246248b290f5a 0x9a4184816d1102 0x1c3669081e514be 0xc242598c491101)) (q (w 0x1eac29f83f68f5b 0x22041c388c31252 0x157c3bf47ab8692 0x1fe623e84590f6e) (w 0x2fd43d38c210c55 0x201e0558df3082a 0x201c23c87f91a29 0x27363ce88378b76)))) (q (q (q (w 0x79438682670f5a 0x9bc00188210266 0x1c3669080811a5e 0xee42a283db141d) (w 0xe141ac83a305f2 0x24c4184804912ee 0x30e45074acf8946 0x2b3c13383c70966)) (q (w 0xb6403943c78612 0x13ec008821703c6 0x9400c83a3105a 0xe14198834906b2) (w 0x2902416c049070e 0x85c6ba802d117a 0xfd44ee88a702d6 0x297c1138049105a))) (q (q (w 0x2ac0f2870d078e 0x34bc13780030266 0x217c1fd470d8102 0xc24498853f1483) (w 0x6044f8c4a313e2 0xc386826b04da 0x1c36137808103ca 0x2b3e1c48e2f0f65)) (q (w 0x44a70bc36108a5 0xb6c01082c30062 0x1bb42af86f485b7 0x38b669784b49c53) (w 0x5ac54a83ad114d 0x277c19583fa952b 0x201c53249df8022 0x15141f183df0226)))))) (q (q (q (q (q (w 0x25e418183f505f2 0x27821f1c1331102 0x230c0448453022a 0x13940f083e30712) (w 0x12341a481b9164e 0x126c09980ab0f5a 0xb44ee807287c7 0x33441f1882d0092)) (q (w 0x2ac131826517a2 0xb4c16e82df0502 0x312c245897484cb 0xffc08a8a6487c7) (w 0xbe41fc8bbb07ba 0x1394181853f03c2 0x6e43d58b2709d2 0x2a540b383e30692))) (q (q (w 0xa0471681330156 0x6b413282d305be 0x34bc137870d0102 0x1ca0dcc1e51a42) (w 0x2a544ef8049005a 0xb7413281b90156 0x1c3414081ad05be 0x9bc69780811a42)) (q (w 0x230c1fa8aa28373 0x9961a483cb070e 0x31f40bd8d5d106d 0xc0e0b0813314e2) (w 0xc0c3d583091399 0x208409980ab03ca 0x6b40dc826f1a5e 0x11f2181c0811a42)))) (q (q (q (w 0x1241e583891c5e 0x34bc09980ab0606 0xf04538430384de 0x2b3c03c43c182c2) (w 0x12450d814f0056 0x4cc05584b50432 0x6e4181826f1a5e 0x9be1408cd08373)) (q (w 0x11ec039826510f1 0x3cc00a801b117a 0x5840c982d9057a 0x297c4958867142e) (w 0x2bf413581ad110a 0x99611588ef04de 0xb2c56982850d3d 0x6e411582650607))) (q (q (w 0x2040998d2103ca 0x9960d487288373 0x2cba1f1c04912ed 0x1dba25ac8551c1e) (w 0x2b8a386c55d0abe 0x15744fa47298586 0x1edc2af862a8f57 0x1eb62dd847d0ff2)) (q (w 0x2c2a2b2c5650f05 0x1fe63d187830a22 0x19c221ac0e90869 0x20b637a87870a32) (w 0x1eb60f2879d0f59 0x25d63c08a730ef9 0x11e423e838f1bf1 0x277e6bf871c939b))))) (q (q (q (q (w 0x278618489311481 0x18ac3bc8e230efd 0x1c342dd4a1b8f0e 0xc243e788809483) (w 0x2b846fa47cf99ae 0x201c23d834b087a 0x10543d3862b073a 0x1f3e09980ab0f9e)) (q (w 0x110c6fa8ae50e85 0xf8a403c787087a 0x201c586871f0692 0x36cc3d543e38efe) (w 0x1eae3c0877d0e36 0x1b8c390855d1b6d 0x1eae3d5838f0e3a 0xe243d583091a81))) (q (q (w 0x1f3c1f1841508fa 0x2cca1f1c1331a42 0x31241c247cf8692 0x10c38f83091652) (w 0x22d41f381f10076 0x1eac23e4a7183ca 0x235c57447ab9a42 0x2ca442f87c31892)) (q (w 0x1f0e25183091262 0x29c43e184150f55 0xf8c2488ca902da 0x2c2a1f1c1331a42) (w 0x235e3c187711b62 0x29c60f2879d0dea 0x1f2a4aec34512b9 0x10543d5847d0712)))) (q (q (q (w 0x123c0998d2114e2 0xf9c420877e94e3 0x1e1c3c187710ef2 0x35f45208a958dea) (w 0x7941f1879d14e2 0x20469081ad0372 0x1dfc577871e87c7 0x27823d5c1330f56)) (q (w 0x257452549e18946 0x292e2478787152a 0x3372538c1611a8d 0x18a4316861709da) (w 0x292a54ac6250c4e 0x4cc69087ab1482 0xa14538879d1b6a 0x1eae0f281b907c6))) (q (q (w 0x29c43d584150ff1 0x34846da83e3050a 0x1dc21f1c1b90156 0xb2a2b2c70d0aca) (w 0x277c38f42cb844a 0x28ac60088288e1b 0x27542128d8e8f57 0x1eac079802309d2)) (q (w 0x9ac13682250382 0x1fe624e84ae884b 0x2bdc4bac9750efd 0x6e46908ce10e1a) (w 0x6c3d5470d8266 0xb2c1a481c112ee 0x277e0d687c30922 0x6e40408d210e1a))))))) (q (q (q (q (q (q (w 0x6dc48f4a4187c6 0x1ec43ab491f9456 0x378c5978c4d17ee 0x30443d84a4b844a) (w 0x2a8e31587b70c4e 0x2d72567c5650b75 0x297c525891f923e 0x2b862b2879d091e)) (q (w 0x2b84140891f0969 0x2904247879d0aca 0xf8c0dc8d2103ca 0x1df42ae877e923f) (w 0x11c6238871e9483 0x1c6a570c9cd1481 0x27343c0877d191e 0xaf40a782e295df))) (q (q (w 0x2bdc5708aee95ef 0x2b866908cd70432 0xd240e08e25104d 0x2b84577c8f10922) (w 0x2b86142815f02f6 0x2c2e2b281e514f5 0x274c2c683471501 0x6b4570870d1616)) (q (w 0x2040998d21123e 0x10e2386c3e30372 0x37d45fa88231556 0xa44586843d0886) (w 0x247e1c780431be6 0x2ac670877f1bca 0x1c3420a83e30266 0x2aae18483fa9503)))) (q (q (q (w 0x6e469089df1501 0x224a040c08107c6 0x37cc4efc7830aca 0x7940408a818f3a) (w 0x10540dc80ab1a42 0x2bbc38f40818e1a 0x31543bf8507123e 0x204540815f02f6)) (q (w 0x6e41f1870d082a 0x4cc0558d2103ca 0x6e60b682648103 0x1c7a1f1cccd19a6) (w 0x1c3637a877904ca 0x1bb43b582650e2d 0x1b8c2cb870e84cb 0x1d0c6d58670923f))) (q (q (w 0x107a540c71f0efe 0x2b861fc83fd063a 0x1b9a577c2031859 0x8646e24b0b97fa) (w 0x2ff6156890e9667 0x19fa608ca730d21 0x3142647c081198e 0x80c4b74cc78b16)) (q (w 0x25be40f8b5505c6 0xf04171821d17f9 0x1a344b78bfd8432 0x1a542c58d211232) (w 0x31424b7cd750a26 0x25bc3454cd18abe 0x162c347869319a2 0x20469086950cf6))))) (q (q (q (q (w 0x33767038bd092df 0x13b44b782850b06 0x334434589190d1a 0x19ec2c5868f0d26) (w 0x30440408d210d2a 0x378470186110d26 0x2ac6908c8f0252 0x20433f85130d2a)) (q (w 0x160c20a86928b07 0xef429a45838102 0x11f40ba82c88a6b 0x6a423c844b0892) (w 0x19f429789190d1a 0x128c34786950d0e 0x1a4c539869482eb 0x34e4102815c92df))) (q (q (w 0x16741cc827b132e 0x11f423c85810aa2 0x1a2c2af84b90f62 0x34844b7869102ea) (w 0x1a5434386750cfa 0x1a3c2838693082a 0xf1c4f8826a82eb 0x27840bd83c68cfb)) (q (w 0x2164692848111e2 0x2464346868f0d2a 0x1a542c58d210b76 0x30441e3c68f0a0e) (w 0x141c34986951a42 0x5d470186110d1e 0x2ac040867b0b06 0x5d44fb868a82eb)))) (q (q (q (w 0x162c349868f0a0e 0x20433d8d210d2a 0x11f4211847882eb 0x219a211c4b90abe) (w 0x29ca2c1c22b0bda 0x1a3c34986878a0e 0x5d42c186911a42 0xeba040c0810d2a)) (q (w 0x18b20bacd0f091a 0xfcc4e043af88b2 0x332c1608de092df 0x30462b086ae9383) (w 0x9ac2a38b6f0149 0x122c6658a8f044e 0x323e10e851896df 0x5946ba8c7d0c5e))) (q (q (w 0x122c22c860d16de 0x343e324864f0c6e 0x89c70a8b3513d9 0x110c6ba863f1996) (w 0x31c423c860d0c5e 0x18dc68786471c46 0x2cd604086490c9e 0x28744788515052d)) (q (w 0x27b214bc17b0916 0x1abc2b0863d0a6a 0x191c23c84430c7e 0x19343218b35052e) (w 0x20431b864f0b16 0x9a40d4890c852f 0xb8c11386470406 0x34844e08ccb16de)))))) (q (q (q (q (q (w 0x20432485070c6e 0x14d66f08d750252 0x2a3c00b883b13dd 0x287443988f10962) (w 0x191a31ec17b0916 0x874156863d121e 0x5ec10c826905c6 0x37843068d750a6a)) (q (w 0x162c14b8129026a 0x20469086370c9e 0x20ee0ee821a852f 0x24360a6872905c5) (w 0x1f2c17785ef06ad 0x122c46084ff02d6 0x8246e64357893e 0x243443c8dc71b96))) (q (q (w 0x127c69081e51076 0x243c10b854c921f 0x31f41a4834b043a 0xd5c0b281df1be2) (w 0x122c654816d151e 0x5ac71186208a9b 0x243e6f18855199a 0x17bc4f7cb030005)) (q (w 0x27ba59acd21143b 0x340c0d649ef813e 0x16ec39f856101d2 0x27bc22c87811ba2) (w 0x343e70c81e5116a 0x10f456480e90221 0xc4687862d08f2 0x343e0b3814d0586)))) (q (q (q (w 0x1bc4697c5190cd9 0x87422c8d478f02 0x185a4f7c9ef04d6 0x1894307862d18e2) (w 0x2cd44878d0f13de 0x79445a8d211436 0x243e14b854d1c32 0xb0401589d10229)) (q (w 0xc2a4e8c151010a 0x3a464f8439068e 0x11e421e84430e72 0xbcc250849d095e) (w 0x2744600885502d6 0x1de463886708943 0x158442b883913a3 0x22d42f780031c3e))) (q (q (w 0x199a59ace1903ca 0x2154666816b18e2 0x15342508b3512be 0x2c0a250c90f052e) (w 0x27346974b359a42 0x6b4187867d043a 0x22d469089d1166a 0x35d42a68e1903ca)) (q (w 0x352c14b890f0942 0x273648784a11aea 0x1bdc3bd82990ce5 0x85c17182ad139a) (w 0x243c0a884a11aea 0xa6614b8d210a9a 0xd5c0ef81dd05c5 0x25ca1abc48b151e))))) (q (q (q (q (w 0x27c18789f110f2 0x80c2dd8561035a 0x18b43138621121a 0x34846c48a1b0c4a) (w 0x38640f288b5026a 0x33fa250c12906ae 0x2cbc48682270406 0x79445a876707ce)) (q (w 0x28746f143e79aea 0x2832487c1e5116a 0x9b24e6c35703ca 0x27c2f7867d07c6) (w 0x22d44e685610006 0x38646ba83e703ca 0x152428f43e386ae 0x4541298973087a))) (q (q (w 0x214160820310ae 0x257c48685ef044e 0x243c1f186eb0dde 0x35d41ab8e1907ce) (w 0x20e42dd43e38056 0x35d41f188550bde 0xd5c70c81e5116a 0x9b40dc865c87c7)) (q (w 0x15840d6809f0cfa 0x19ac33886590d5e 0x22d470c84a107c6 0xa64094812f06ae) (w 0x6e614b8d2103ca 0x122c547829d1675 0x2c0c50d429982be 0x38640f288b51a42)))) (q (q (q (w 0x5340158d5a853b 0x128616282e287c7 0x1c10c83e302a2 0xc0af8161053a) (w 0x304430b429d813e 0xf8e70c8a1b0c4a 0x20e43bf8d250ef1 0x120470e856110ae)) (q (w 0x22d403980491676 0xac162451f83ca 0x1c10c82e30a3e 0xa74094813507c6) (w 0x9b404f80030532 0x6e40b0815f02f6 0x275a0dccd21052e 0x213c33742978a0e))) (q (q (w 0x31e4338429d8ce2 0x1e1c37a8b2f1bea 0x1bcc647866e87c7 0x147e458855d061e) (w 0x387a41ccdf508f1 0x215e121830f1162 0x192432586870c99 0x1164315490f8c9e)) (q (w 0x116431449cd8efe 0x16ec4e6855d1482 0xd9427249cd9b6a 0x42c08a83430042) (w 0x242406387af00d6 0x2143b388b1013e 0x11e2506ca71165e 0x2b746c74807900e)))))))) (q (q (q (q (q (q (w 0xd0c0858115156e 0x32c06387af00d6 0xc3c3b18957048a 0x2876458855d013e) (w 0x27346ba88070b76 0x5345388db505c6 0x30046a18a8e900f 0x290616082c3139b)) (q (w 0x20d46e883450e7d 0x2c0e0f2821b0c4e 0x1cfc031806d1359 0x11e421e8443022a) (w 0x1e045818dff010a 0xb8c403850719c2 0x243c0a68a711482 0x201e69080810372))) (q (q (w 0x348431489d70c55 0x28342dd4b039b6a 0x29c452082e31b6a 0x16ea506cd75029a) (w 0x283450e8b359b6a 0x201c09a8b031aea 0x243c0a68a4105c6 0x6e45388d210102)) (q (w 0x255c4eb8b2e941b 0x25e40108e24943b 0x214015810b0046 0x33843138dff1aea) (w 0x201c09a8a0d0a0e 0x29c40a68a4105c6 0x348404081b9121e 0x27bc4eb8628900f)))) (q (q (q (w 0x34842aa88391b6a 0x157428f87849073 0x147c6908b348a3f 0xb8c10b8a7107c6) (w 0x243c403883902a2 0xf8e0dc8d210102 0x4bc33889d70cdd 0x6e44038db507c6)) (q (w 0x87441643e39a42 0x147e458851f061e 0x22fc23c834b1179 0x20e66da8857058a) (w 0x2b9c69c821f0a6d 0x2b6c2d084bf09e2 0x157423984490af6 0x199432d8959109e))) (q (q (w 0x19c433786590ca6 0x20e40978c7b0cda 0x243c6da83e3055a 0x348404084a30372) (w 0x19b210fc8070996 0x87c28387811452 0x370c238421f900e 0x16ec458809f13c2)) (q (w 0x22d46da82e30406 0x1244654816d03ca 0x28721f1c14d14e2 0x36d41f182c10586) (w 0x2040dc890f14e2 0x79410f88b51a42 0x36d428f85ba87c7 0x79410f88b507c6))))) (q (q (q (q (w 0x348404081b9121e 0x87e04f83368373 0x1cd40e585e70dc9 0x72e202872d0cbe) (w 0x192428388e50c19 0x122c0408a8f09d6 0x2dbc10c863c87c7 0x2041f18d75029e)) (q (w 0x11261a4882687c7 0xf8c32582970c99 0x18dc327858b1a42 0x154a1f1c0810c92) (w 0x10241e6823f0a62 0xe6422480f90b46 0x11ec31d8389072a 0xacc28c8b0d0b76))) (q (q (w 0x377c317844d01aa 0x19242c5850707c6 0x348431c86370c9e 0x9b206ac1b90102) (w 0x8fe0bd8299013e 0x141c67e429986ae 0xc202877f0c56 0x367c562816d043e)) (q (w 0x79452082e30406 0x36721abc14d07fe 0x1dfc4848507013e 0x53414c8d751b6a) (w 0x32c0428230879b 0xf321f1c09f061e 0xd5c1f18003080a 0xffc0a6829914e2)))) (q (q (q (w 0x4a411f854c86af 0x1dfa11fc0d50532 0x91406643cd9886 0xfec1838231001e) (w 0x6b4118c09f061e 0xffc28f83cd080a 0x34840dc80d506ae 0x112611f8a711b6a)) (q (w 0xfe406583d7113d 0xf321ebc09f061e 0xf5c4588003080a 0x8fc6da844902a2) (w 0xffc69080d506ae 0x388c39a40d58372 0x191c711860c847f 0x1cba1abc64f0c92))) (q (q (w 0x8fe396861b047e 0xc1c0a6800f15d9 0xfec1dc817b043e 0x8fc04f83f904da) (w 0xffc50d840506ae 0x27b41138d168893 0x315433e8ccb0a6a 0x18dc6388bf31aea)) (q (w 0x6e4224864f0c8e 0x53c5fe808101aa 0x193c3238c7117e6 0x3542248e190c6e) (w 0x11ce69080810372 0xbec6f4804317cd 0xfec4e28ccd19a6 0xc04f85ef0cfa)))))) (q (q (q (q (q (w 0x22d41ff83e7080a 0x34921f3cd7503ca 0x1bd43bf87790902 0x1242028b3b0f0e) (w 0x86404f80730006 0xac1f385e1000e 0x1bd21f3c15107fe 0x72c28fc78713a2)) (q (w 0x5441f381cb87ae 0x204690844908e6 0xf9e06a81b907fe 0xd5c2028231047d) (w 0x8c653883ff1436 0x348432689d70c95 0x8fe0f288b51c32 0x22d41ff83e31b39))) (q (q (w 0x5440e5815103ca 0x38641f38231047e 0x34840dc83ff01aa 0x82461640d58102) (w 0x34720dcc4b9073a 0x193c32686450b16 0x72e0408d210c6e 0x2dda118c09f15e9)) (q (w 0x1eb4410834b01d2 0x185c2af8a2c847f 0x4d4311862b0c5a 0x7943ce8d21047e) (w 0x28b437a423f81aa 0x1f7c00184050f0e 0x7943ce823106af 0x359404f835687c7)))) (q (q (q (w 0x53411f83ff07c6 0x3543ce81cb1a42 0x155466b423f83ca 0x18b4226860e86af) (w 0x2f321f1c9ef08f2 0xd145ed8c730036 0x87441683e31042 0xd5c690855514be)) (q (w 0x72c0f2879d047e 0x2f1c21c43e381aa 0x1f3400e801b09ca 0x1eb41a488211c4e) (w 0x34841ab83e302be 0xd5e11f855501aa 0x10140d6c2310359 0xf8e52f821d105a))) (q (q (w 0x9b41dc819315d9 0xf321f3c09f07f2 0x10143c386f50b16 0xf8c1f387df0006) (w 0x79411f835707fe 0x8fe06a81cb1a42 0xb8c10d81d3195d 0x36d456743579482)) (q (w 0x7943ce823f07cf 0x12ea11fc0d51a42 0x17642e282ed09e2 0x16042a7855104fa) (w 0x157c25c8a850f62 0x72e06a81ca84fb 0x112652f82271399 0x1c10c88d309cd))))) (q (q (q (q (w 0x7946ba81510892 0x1e741188b4288e7 0x72c0f280d51a42 0x57c10c84a08463) (w 0xd2c45f44a182c2 0x12ec41082308977 0x1284224821705c6 0x54406a81e508e6)) (q (w 0x29ea118c23f0396 0x8c46da823f8aca 0x8c606a8d2103ca 0x257c3ab855f0d5d) (w 0x1dac711862288e7 0x265a25dc76d0ee6 0x18b4312862709da 0x286c4fb84ba89cf))) (q (q (w 0x3332298ccd91c32 0x89c597816b08e6 0x11ce70c81e514be 0x5b4132855f0e19) (w 0x33643ef809f04da 0x99470c8caa84cb 0x86401580730092 0x14c46ba8473000e)) (q (w 0x8c406a8d21029a 0x146433342658396 0x8740b5895f10aa 0x12ec4fb851e88e7) (w 0x8c466c8e191a42 0x19a225dc26501aa 0x1bb43b9876b18e2 0x9f42ce85e48a63)))) (q (q (w 0x35443ca87930846 0xf8c25c87b108f2 0x14bc04082551a8e 0x157c0f28a5f043a) (w 0x544250851f0a62 0x348413281cb0976 0x72e06a823119b2 0x4bc33586af0cb1)) (q (w 0x147c298855f0396 0x8c470c80d504ca 0x38646908ace8397 0x72c06a823119b2) (w 0x1ab 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098310),(1,1753174),(5,954875282531164297),(64,6752219953051442995225),(106,460569311954083688255953690655),(109,123615100291544634567647238),(110,122407096840658888262115334),(140,19608344156405100255370743221156306971),(150,702614320642777105),(152,79167052046361),(170,14905428604010761609222),(171,1342104577880981547),(172,14905523218638552064018),(174,14905419600110310195234),(185,247614002861602096447494873094),(186,73450729890642175456633005),(195,102816284008621),(197,563014831990095931),(203,516155),(213,194621209362531),(214,569508035411269249077737078846),(220,4464621029226963132433),(230,6936696433977169445009),(231,170161456540441796331366764112777616883778),(234,842269349196808334),(243,129208053096635),(245,102816082641057),(250,102816552321087),(261,936845490254913672),(271,534855083523314635301201322128),(273,128104380170377),(283,95),(285,4612235508163488981045),(286,1393962652643953763209982113036105497252003906),(287,8929260055255417864254),(291,8966135553749580988598),(292,102816753819818),(296,16443408573),(311,1094476426558980268),(313,123617129618052973334986786),(330,549472143847866410),(331,36876702128288113403346991),(332,73450914551736047127232665),(334,8928926761942944022556),(335,95663820357678),(346,100066162352191),(347,10603716638),(355,125357010673832),(356,4612194984015730008106),(357,12550856885),(365,8707854096425366560916),(374,14794739153262386675778),(382,20771479608897131179524977966769889294),(384,194620672491619),(385,1094503364862337202),(391,968375087236792473),(395,129206509232294),(397,549504033107984443),(399,1094498968896454834),(404,1094503917571219657),(406,128104380104841),(410,1035927976296177703),(411,534855083523247076908274466960),(413,1058459725644292241),(422,20771215915288153484462606280588328994),(426,103366643785882),(427,581900129562122493580952182928),(431,66498484158208914712928410),(436,15906209933),(446,133055739773139),(463,35667112104275346087731225),(467,14027440272),(468,12416573609),(471,43525904807617020773990432),(474,6420183078717662928942),(480,1094503364593860777),(482,113812742340767),(483,40379986121147753625540075283236118558),(485,129206576603278),(486,4501546050817909833775),(490,563014831990202430),(491,65289927187904618030137497),(499,8929260061851682324542),(516,117657945710681),(518,12550660253),(521,4169401060403976577041),(530,4908925025725567396295265016414358),(534,71335035919336430667890831),(538,990912328639266973),(548,601709891970928209919810568360),(551,8523422700980582056135),(555,14832844956),(556,4169401061505165950993),(559,436896997308817433),(561,4612122917624390877215),(562,4501523517975896342554),(564,562999986703556637),(566,4353827965996116467737),(568,133054732361806),(569,56221692246185694637293599),(575,4464621025928092524561),(578,194621209395299),(579,133053592060083),(580,12215115830),(582,15705358563),(583,16242229475),(584,16242262243),(592,6863017550670860615825),(596,6161892629037869097010),(597,8523413693780991590574),(602,73146653689263102775509054),(606,102815008735374),(609,13282196222757367775272),(611,15638249672),(612,15638003880),(615,4612235490020875804698),(616,563012083009732682),(619,126458401571015),(620,8966185102140568354862),(622,103366643802269),(625,119309226336310),(627,70727473654745070035140624),(631,4612194984015260246045),(634,129204361674911),(635,168800160858396484364908356664655144878146),(637,15906717900),(638,15906717868),(639,15906472108),(650,4929207431702441693426119705608224),(652,562982392370028573),(654,1035945569623597142),(656,531485235478224955),(657,129207784308911),(659,563014832191529022),(662,517946946456313882),(665,396364601467789343),(668,36876591452328370083913778),(670,102816283861146),(682,711654512695975969),(684,16443654356),(685,16443408564),(690,16242229367),(696,96768768712849),(697,995409330659524750),(698,113811266068650),(699,129206509240495),(705,1094477526070444062),(710,16242262139),(725,129207784546474),(728,4390834055680904208416),(730,2535603294400293739227754827317336),(734,851283146058317978),(735,129207784661162),(736,15089887040847405711394),(737,3318029),(739,297135834677144667480610062360),(740,8523422700980246069390),(741,3187043),(742,113811198918822),(743,129207784521915),(744,37783101309053013278023727),(745,3350827),(746,571996609764109536384279568406),(747,14362271840),(749,65894353078105948973416480),(750,16443482301),(751,4243021385370123362333),(753,14942313105852063088706),(754,544997684566941737),(755,4612167936026263920666),(756,15052993570294320398402),(757,436899747497443360),(758,103916399476766),(759,1094492919233421465),(760,981888633891168346),(761,508960089509019662),(762,414381198463688735),(766,2434149150677748454006948261855266),(767,1058448728514674830),(768,1058466873409659034),(769,133056746512539),(770,4612203964823819771933),(771,396364600662482975),(772,4464621029226963206169),(773,4612231017211802509404),(832,7896026205551489368087),(835,37783396492999085284376623),(844,562982942729912346),(847,73450877460089516103991465),(855,4501537037571341115439),(858,1058460275534569670),(869,126458199982199),(872,133051511119902),(913,4612194978517702271008),(915,213862125977699),(916,125357010518173),(917,68613144909146062205116446),(964,1094495120471548102),(965,783705507583754289),(966,508960089509019718),(967,126457662546031),(968,1035906536960811024),(971,125359158403281),(972,113813011112078),(973,102816283877533),(974,15436464239),(975,35667370426252419142180911),(976,126451421356128),(977,126454038577241),(978,69518842983037269615321177),(979,10201464921),(980,102816485294234),(981,8670811986741263925402),(983,1026940026482163865),(984,544999334170386520),(985,436897547735531551),(986,34156212967058508525854737),(987,1035907085978312785),(988,711647912471961630),(989,4501537040870480265278),(990,6161744005855139651682),(991,455617249380839685924370309218),(992,1058466873409683663),(993,8929264587448589607080),(994,1044962121573064870),(995,8412692695292820635790),(996,1026937277300465809),(997,129207784571087),(998,1035945575932575886),(999,129206509420689),(1000,981870488190722141),(1001,8670739917045080899614),(1002,833232459436818520),(1003,4169401061505165893649),(1004,126458199482487),(1005,15705358447),(1006,927828394320977935),(1007,15436791927),(1008,117659422089262),(1009,14362787959),(1010,15436529783),(1011,64987400652649227045126286),(1012,111611168940174),(1013,8412701700842472407194),(1014,4746653354682745509547569660157966),(1015,62265435742876078841716768),(1016,508963937799503889),(1017,8670992151613790937178),(1018,968374535870169230),(1019,1094498968695120022),(1020,127008962789574),(1021,563016481123033141),(1022,114363102478495),(1023,118211527385238),(1024,36574359983911165934223398),(1025,4464643552723061112888),(1026,544997684231733304),(1028,129758144102575),(1029,102266998014131),(1030,118209916428351),(1031,7490080713748104462364),(1032,127008761110703),(1033,125356742115481),(1034,968361891486441614),(1035,601676641603649509459115859999),(1036,932341340871843994),(1037,436896997979717657),(1038,436899746758787103),(1039,851272699154243614),(1040,14631256187),(1041,86322065391674),(1042,2535581007851665260734022372622370),(1043,1040449725382910154),(1044,1058470169796755610),(1045,100067236364351),(1046,837755300651352095),(1047,517963990832963606),(1048,8670996659618042208458),(1049,62871706577752443885592712),(1050,129206173704365),(1051,38219726800673535020545235905780383769),(1053,1067450430144184464),(1054,113261912449102),(1055,963870386419589150),(1056,37783175123059703584088106),(1057,117659958714422),(1058,113810192195738),(1059,113812004143263),(1060,125356406612143),(1061,98967925784622),(1062,932341891634380959),(1063,563016481593065532),(1064,963869287847886934),(1065,14315123807345938333762),(1066,98967590600828),(1068,117658348347422),(1069,100066162303006),(1070,113260301770782),(1071,1040456873416532166),(1072,96218006151322),(1073,8412701699742960402574),(1074,16309330098),(1075,12617998514),(1076,508966138500882511),(1077,128658095792295),(1078,96217939001494),(1079,102816082550934),(1080,1062978718233223343),(1081,129207784276138),(1082,12214788192),(1083,4929209907280251825732771807944751),(1084,113259362132049),(1085,36876480672772091640733722),(1086,114363102445743),(1087,14832607381),(1088,13960339654),(1089,797205861105492048),(1090,1094503917570973879),(1091,1089997561312190569),(1092,128653464559646),(1093,1044962120432017583),(1094,1040432130981970062),(1095,1094487969752801310),(1096,391843957598208031),(1097,4612217506412718964798),(1098,102816082608270),(1099,1053968764226060393),(1100,1094498968359354550),(1101,1040418382992457758),(1102,1035927981598662798),(1103,116560246309013),(1104,968388282986971311),(1105,66196252509633430609363084),(1106,981870487116439579),(1107,16309330130),(1108,102816149790879),(1109,129207314825403),(1110,4058499894839288782862),(1111,15704383591),(1112,16242098295),(1113,977394931881607310),(1114,15704899695),(1115,1040455772025569454),(1116,117659421843502),(1117,128654538301536),(1118,14631010397),(1119,129206173802669),(1120,15906513068),(1121,14295900304),(1122,100066296061983),(1123,36574359866791184122036249),(1124,11419342045014585244566313304051625199407806750754),(1125,101717040799896),(1126,120410080493651),(1127,4464643554371254550553),(1128,4464621029225822289967),(1129,792727553399988360),(1130,4501537040870480265275),(1131,73148498129451406196195387),(1132,968361341596418201),(1133,8486484158686758821927),(1134,601692660903777071975251804186),(1135,544999333096251417),(1136,4612235521361185693788),(1137,4612217505312737574971),(1139,113808983597127),(1140,8929070911222122463386),(1141,4612235516961729503261),(1142,981902378725728346),(1143,1094503914618151085),(1144,1040455773166624934),(1145,119309092487317),(1146,119308287082633),(1147,1040450275608436886),(1148,4612231017210325721117),(1149,8929210537655118815386),(1150,465521978325794411181817249814),(1151,4169459615997507272721),(1152,563012083009683516),(1153,37783433413511580656222258),(1154,121510196510876),(1155,6826015962937036996744),(1157,102816283893914),(1158,8412544056711290527897),(1159,8928908730499990937624),(1160,113808983597131),(1161,990912328639144095),(1162,37783396506510983275405337),(1163,33249260347934903093248014),(1164,1094503917570736158),(1165,1062978719844098255),(1166,837748699420827695),(1167,981897980947685454),(1168,15772434587),(1169,10671595662),(1170,8412701699742960443534),(1171,1058466322848465038),(1172,15772434575),(1173,73450729886136926427553966),(1174,1089968428347703312),(1175,73146875104243433854066857),(1176,125908511481958),(1177,1035946125889749142),(1178,1058448728581857422),(1179,4169459613798484017169),(1180,1094498968963571890),(1181,36876591447815424003498039),(1182,537328847096122237376208683148),(1183,11476926623),(1184,129204495949967),(1185,120410617757855),(1186,3800308532600855977998),(1187,4353683833214512390169),(1188,4464643520833666670617),(1189,1089973926376104090),(1190,120410080493661),(1191,96218677321870),(1192,7785075503138874343474),(1193,102816082567322),(1194,123315045737123898500644930),(1195,1089970077414260850),(1196,1089956879851757596),(1197,4612194978516896579613),(1198,129207784661199),(1199,837768498281513018),(1200,986391134678106271),(1201,981886985562701887),(1202,1089984367642452046),(1203,1058466323049865370),(1204,1040418383730794526),(1205,1040449725315416223),(1206,1103448437078949944),(1207,119310837670039),(1208,1094495120404332698),(1209,563012083009585200),(1210,1089932689857560638),(1211,1040449725315760270),(1212,13960339611),(1213,37783396492999085888364600),(1214,932341891634299039),(1215,1026942225639637192),(1216,936862535503962271),(1217,111612242813070),(1218,37783433413511580656353362),(1219,120410617782426),(1220,1026942225236975816),(1221,4612231018861204144184),(1222,35667370430758769427669039),(1223,302093037177474007727421743159),(1224,14765744338),(1225,133605428519127),(1226,8486475169637500305608),(1227,4464621033075992485936),(1228,569490201467781437438550605880),(1229,129204361674894),(1230,563012083009781840),(1231,102266258841655),(1232,932356186829086879),(1233,7674746342010023714956),(1234,129207784399023),(1235,779210707002671252),(1236,87971601793169),(1237,124806986391724),(1238,1058466322915647630),(1239,1094477526070542490),(1240,102815948423322),(1241,1103450636370542652),(1242,120410617757883),(1243,1089999766509469807),(1244,111613048217770),(1245,15705260155),(1246,96768768688283),(1247,34760196396652087761952794),(1248,467993324858934834043308744728),(1249,113812742299790),(1250,1094495120471548054),(1251,133605831188693),(1252,995348850271780944),(1253,1058466322915647686),(1255,96218677125262),(1257,16242131067),(1258,133056142303399),(1259,4501550552769343766590),(1260,127007620407462),(1261,16241320023),(1262,109412682498185),(1263,73148498151974902965190718),(1264,1040455773166624918),(1265,3948040130970779901981),(1266,1094503917235429559),(1267,3579064710501799034897),(1268,4464643547774855872537),(1269,8375384821547146109007),(1272,8966158069548157657238),(1273,4353683833214512390166),(1274,4501537030423508926511),(1275,4501550550020094935102),(1276,103916332564659),(1277,716156463458951310),(1278,968387730009694353),(1279,1099011914909311159),(1280,7896026206651471315096),(1281,986376289995956366),(1282,101716369547318),(1283,531483586009358398),(1284,133053592027315),(1285,33249039131134402605867025),(1287,1040450275608510671),(1288,3579091738698310737949),(1289,8929066404873313271962),(1290,1089973926376063130),(1291,1094503914618151066),(1292,4464548966683915132960),(1295,927820695659610193),(1296,129205234262173),(1297,36875705900513246224801823),(1298,4612217503662866128958),(1299,4612122919274195189789),(1300,4612122919274195181597),(1301,129205167038618),(1302,4612217503662865891387),(1303,12416393279),(1304,9039940540592490430638),(1305,133606502392039),(1306,544997684231815238),(1307,87971601801366),(1308,113810125045910),(1309,10738720918),(1310,1035927981598785678),(1311,113813011087519),(1312,129205301215389),(1313,119854821285981),(1314,7342299588977828159502),(1315,4612231017211802476632),(1316,4612095880082298912797),(1317,599232499148658434945737621592),(1318,941364485729558681),(1319,941305654743367768),(1320,1040432681274695830),(1321,1058472918575866025),(1322,4353868498943659786262),(1323,544999332425162777),(1324,3579091739248066535449),(1325,4501501006575298920503),(1326,977334451762331680),(1327,8486331036855090659496),(1328,4353895520541424107599),(1329,37782879889577884168896591),(1330,8043483031011857203232),(1331,8560329705974331457736),(1332,302089711708894155436793913375),(1333,133605831114962),(1334,8966176092744169717970),(1335,69521204589668203077492895),(1336,8929264565456276480169),(1337,4612231017211601076286),(1338,950307905725718559),(1339,103366643761311),(1340,1094504467595583690),(1342,4612217503662664564767),(1343,4612217503662664507423),(1344,65894057930183177434546208),(1345,3468402267055859392541),(1346,4612194985665400414285),(1347,102266796490815),(1348,563003285842886688),(1349,8080642289268698595479),(1350,846779546095444138),(1351,15839617250),(1352,102815075917974),(1353,842273746370945177),(1354,73148646000660263580590096),(1355,4501501001627026833463),(1356,4501537037571341279294),(1357,129206576603281),(1358,463044889653476986965352742972),(1359,563014831990071358),(1360,4612167953620597465117),(1361,73148498237530650025009168),(1362,133603280773303),(1363,62266394874495866761756734),(1364,8412557571359201697937),(1365,1040450275608486038),(1366,7785057475544413298710),(1367,430851192642043078680024645678),(1368,3579091738697908314141),(1369,4612194984016132972623),(1370,7674566196924947480712),(1371,129207784677578),(1372,133601266884638),(1373,1058470171944542412),(1374,4464630040274307604542),(1375,4501537040869876162622),(1376,914292853273387078),(1377,129207382007995),(1379,113811198918825),(1380,539785383070054845780838776864),(1381,120407261962382),(1382,3948026620171965292614),(1383,8929260026667310235710),(1384,563003285842821152),(1385,133603213631656),(1386,810743601982406702),(1387,4612231018861204144216),(1388,563016481593196636),(1390,133055739748507),(1391,8929206035155875692742),(1392,968390482211307670),(1393,1026924630433398941),(1394,129207382007965),(1396,8929264583050610270409),(1397,1094495120404332701),(1398,534855084556336815274632355976),(1399,797199263431524399),(1400,1067478470241165512),(1401,3529537925511141810234006117400608),(1403,842274297200484497),(1404,4464621029226963197977),(1405,7785075503138941591602),(1406,1094477526137757862),(1407,534854176828936409132123234440),(1408,33249408066022474269712398),(1410,4612122919273658318877),(1411,1026942225773822109),(1412,563013731606028348),(1413,981886983817895994),(1414,508960090381475872),(1415,87971601793039),(1416,8560329705972183711912),(1417,927841585306673206),(1418,8929282601847367581903),(1419,8929070911221921120426),(1420,69517736178391197170778174),(1421,130306826453197),(1422,2535603294400035448774229091909712),(1423,4612231017210728341529),(1424,73148055371556043652522006),(1425,53199119357155448965939336),(1426,73450729886136926427529384),(1427,1058458625931321514),(1428,1044962122311327951),(1429,932333094467485841),(1430,124807925784691),(1431,98967590600824),(1432,1058466323519676623),(1433,569521333742904006832557506705),(1434,8929061866084682678334),(1435,6161743979463571816470),(1436,103366643761295),(1438,1040449725382910150),(1439,127008023118031),(1440,87971601817742),(1442,8412701696994047139994),(1443,465521978694990563564387024926),(1444,7342335626572550955106),(1445,1058472920455176334),(1446,1026942225639629000),(1447,6678442016945235722380),(1448,8966104026902922125513),(1449,972895731106570441),(1450,810742502202261534),(1451,4353949547791886106646),(1452,1094478076094898346),(1453,8375353294700285845542),(1454,8929278038866796462142),(1455,586853402463107160786244788366),(1456,37783396492990287110930457),(1457,932333094467453073),(1458,6309335972843594014818),(1459,37783433413509931254767676),(1460,6715425585332479049791),(1461,1049400842966925360),(1462,8966176092744169619654),(1464,436899747228549145),(1465,6715051742027816812576),(1466,8043600124601765904416),(1467,66196141802114401211973664),(1468,129758144315567),(1469,103366643802266),(1470,87971601817745),(1471,102265185591326),(1472,3579091738697773875229),(1473,1058448728716075162),(1474,119854217388122),(1475,6715330998190666883126),(1476,1094503917571096746),(1477,36574175444404033942659089),(1478,508960090113040416),(1479,129205167079578),(1480,837769594638655542),(1481,114363102478511),(1482,819754099772031030),(1483,986391685037899933),(1484,12214255646),(1485,4169401061505165942801),(1486,113813011087535),(1487,1094503917571219669),(1488,129206576603334),(1489,113261912383542),(1490,5313099192975042543632),(1491,4612185971318447603792),(1492,1058449279075868826),(1493,1040455773099507878),(1494,1094478076094881962),(1495,62871485144761566481203340),(1496,851280396406726710),(1497,126454441369630),(1498,13825335403),(1499,1040428282691272873),(1500,702645112270495777),(1501,8412710711340798935190),(1502,3948026620722459303962),(1503,837769597994262591),(1504,8523422699330979070151),(1505,11812593830),(1506,12215107647),(1508,4612194984014454849553),(1509,95667176079409),(1510,1058472370632253582),(1511,69520835235903577914851375),(1512,133605830893746),(1513,4612194984015663161404),(1514,8486322025807343861928),(1515,37783396506510984953520184),(1516,3579091739247462580241),(1518,8634098664021563957402),(1519,5829734140473732726814),(1520,1094503917571063974),(1521,1094503917638443174),(1522,8375664084311025746090),(1524,121510666354899),(1525,113256207884305),(1526,819750799357239312),(1527,87421577068602),(1528,16242221173),(1529,702645111263797276),(1530,981868288160776281),(1531,1089970077414260853),(1532,56219515161046939129290769),(1533,6863008549519725232191),(1535,4464621025928226742289),(1536,124806650757288),(1537,968376736504078478),(1538,282281160255261575416230772770),(1539,986391685037899935),(1540,981884786002575423),(1541,100067235856447),(1542,37783396411923842470223897),(1543,119857237205085),(1545,8929205985121787617370),(1546,846779545021571226),(1547,103366643679391),(1548,8929066404873380380826),(1549,37783396492984789552783385),(1550,100067235987519),(1551,126457662529583),(1552,37783101264018667076845585),(1553,133605361377451),(1554,4612194978515822813201),(1555,1094495120403939471),(1556,7969961829223346978968),(1557,37783396492999086156800060),(1558,508963937866612783),(1559,37783396411906800039993369),(1560,102816149790865),(1561,65289410570967669760229521),(1562,36876591447815424607707186),(1563,990912328639144093),(1564,15638143144),(1565,981871586695684126),(1566,8523233530552564129959),(1567,129207784562858),(1568,819743103312715800),(1569,4501537040869876023343),(1570,100063813394486),(1571,1040455772025569327),(1572,15638077608),(1573,1094498966547349654),(1574,8412557571359201657000),(1575,10201276503),(1576,4501537040870077489214),(1577,5829855740962542395422),(1578,14362542169),(1579,133049028092016),(1580,1053910488633172043),(1581,1058472916629209118),(1582,86871619870750),(1583,12282224793),(1584,114910240571529),(1585,1058445978594369566),(1586,1058432781971808286),(1587,128104850071694),(1588,35667112144808293027143702),(1589,8634098642579275219111),(1590,819754100107386934),(1591,1058460825156141226),(1592,4612167936026263937053),(1593,8966176086145354850458),(1594,65288783476248604570755208),(1595,1053962166686457949),(1597,86871888592929),(1598,133605830852786),(1599,120406858768467),(1600,788225053955334286),(1601,8670996655768945770638),(1602,6715326495140123959319),(1603,62265288168923489165336608),(1604,62265435742876078841724960),(1605,601693267322149847390585937958),(1606,1026922432148373672),(1608,4612231017210392829981),(1609,129204428857486),(1610,129204428857503),(1611,8929206034048377094166),(1612,1058449279075877039),(1613,111612242813098),(1614,1925349),(1615,1099011914909573335),(1616,1035941172315086919),(1617,5571448188348534546502),(1618,4243161012903638130719),(1619,11812593819),(1620,127008760987814),(1622,1026919682832416934),(1623,129207784317098),(1624,31133418919791602168225814),(1625,711647909250457630),(1626,13960339627),(1627,126452159619177),(1628,96218006151325),(1629,96768768606367),(1630,71032915316026300661874736),(1631,69823878640316744065187990),(1632,127005338452137),(1633,15369650290),(1634,7600770183740147687454),(1635,37783285803518646672670779),(1636,120410617364623),(1637,810742502202212376),(1638,1053941280395296874),(1639,1094473677444317352),(1640,36876702119275416791932990),(1642,8486430115490425069607),(1643,7600707130047299518496),(1644,128658296397871),(1645,102266259095598),(1646,8966158075593995247784),(1647,4058499894839288782865),(1648,13825335343),(1649,981897975645864011),(1650,102266795712559),(1651,35667112144807742734065689),(1652,3948017612972643278879),(1653,128655343706227),(1654,133056343490679),(1655,963870386016215063),(1656,4243030392569445408790),(1657,702645114417979425),(1658,3947868970543292342289),(1659,98967590600800),(1660,1035926881885814886),(1661,33249260316405857410867214),(1664,67078129041470),(1665,8966144560948835467414),(1666,4058639521273291726862),(1667,70727990150057888049512478),(1668,8255234144),(1669,15704481888),(1670,14630740064),(1672,8966176068552027988146),(1673,299617156619161784526542594073),(1674,981863890114289680),(1676,16443654361),(1677,539805937133561809179447034001),(1679,563014832325771326),(1680,10603716655),(1681,128656685785135),(1682,4612194984015730008111),(1683,56826413437437686773571754),(1684,133603213631661),(1685,927841589534507071),(1686,3800452665383265624078),(1688,8744693534779314937998),(1689,102815075917969),(1690,87971601760401),(1691,4280162600086766542898),(1692,122408351372412926619615298),(1693,1058470169864003759),(1694,788217906391654545),(1695,711631420401696798),(1696,114363102445713),(1698,129207784399020),(1700,127005875372207),(1702,2535600817310809674953263623241762),(1703,1040455770481934478),(1704,66528373153880),(1705,100066028085276),(1706,8966158054153451397289),(1707,66497856833787026402918545),(1708,53198971783200660266270860),(1710,133605897912431),(1711,8929205981272758534206),(1712,12483256432),(1713,6863008500583537827867),(1714,65288783485260751829147798),(1715,55616823422429918951276689),(1716,15704481904),(1717,1094478076094881946),(1718,14630740080),(1719,1053955570891857998),(1720,63173938086708093874684044),(1721,6493974569610265067601),(1722,101166680875153),(1723,1026919682966642856),(1724,126456051982451),(1725,6862891410292029530143),(1726,133056611958907),(1728,36574359938868021761269782),(1729,119858982215770),(1730,127008761061545),(1731,1053944577990287390),(1732,702640713216827423),(1733,128657491189880),(1734,1040455770951762088),(1736,128655343706218),(1737,12483256427),(1738,1053944574902657067),(1739,12214829175),(1740,128653464657950),(1741,62264992935458713857949744),(1742,8929187969073272307774),(1743,99517682008208),(1744,4612194984015663063088),(1745,7600896314764337471503),(1746,711627570365726750),(1747,819750799961473087),(1748,1089957979497127966),(1750,981886983952359454),(1751,837768498281513083),(1752,16241352763),(1754,16241868923),(1756,7600770206280807202849),(1757,102266796171322),(1758,119856432111632),(1759,1031403486014873631),(1760,1035947769452257382),(1764,47757071375784427699814430),(1767,86868868063262),(1769,133053390217307),(1770,133055538217083),(1771,981886983549706264),(1772,12214788208),(1773,1035927980054863896),(1774,981886985562972214),(1775,702645111263338527),(1776,711654513232846881),(1777,98967590600816),(1778,927825092632322126),(1779,4612194984015662809105),(1780,981883686357368922),(1781,837753100084912186),(1782,7896048737845358436471),(1783,810742502202146832),(1784,1094503917571096749),(1785,83571206004825),(1787,8929278069653658910782),(1789,85769423954013),(1790,963853891463290969),(1791,810745250981224560),(1792,7600743158844318515232),(1794,711652313672720417),(1796,117658214129692),(1797,7600761203479598972961),(1798,539806542260518367199908053025),(1800,56826155070416369027842188),(1801,846777896626552977),(1803,121510666338513),(1804,15704998011),(1805,8929075406574271570034),(1806,8633913960905329852478),(1807,5829720631325326295087),(1808,4612194984014521950225),(1810,1058460824954568874),(1812,126456320417850),(1813,65894057912181973064597536),(1815,65892065416093795216523295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32cc308839d1b49 0x5aa118c68f0397 0x27c2f7826d02f6 0x331c1e3867e84cb) (w 0x8c46ba826510b2 0x18c43448d210d1e 0x246434686950102 0x1a3a118c0d50cf6)) (q (w 0x194422682b31202 0x1a5448c868d0462 0x1a4a118c0d50cf6 0x162c3478691052e) (w 0x3484118867b0d2a 0x34846e4423181aa 0x144433d86950b16 0x35606a82310d16))) (q (q (w 0x191a118c9f70c89 0x3374240848b1a4a 0x192431b864f050a 0x8c404080d5050e) (w 0x193469086490a0e 0xa1c31b864f0b16 0x1922118c08101aa 0x3484118864b0d0e)) (q (w 0x354143864f0c9a 0x278454040d58102 0x996040864c8463 0x1d9c1658d2902d5) (w 0x8c213ecafd02f6 0x26c424880f301ce 0x32fc0af81b5084a 0xa1c3b3827d013e)))) (q (q (q (w 0x16146ce80d504ca 0x1e1c3bf87830a0e 0xa1c06a8d2104fa 0x28943a1423184ca) (w 0xf046f68a1701e6 0xa1c1158b25061e 0x1e1c4ef87870f3a 0x79413282310f3a)) (q (w 0x219a118c0d51a42 0xaf457b82659552 0xa1c3b386710c56 0xa5e5998af684fb) (w 0x4bc09a827d0c99 0x8c606a80810462 0x2b4a13ec8930c95 0xf1e2ae864b1aaa))) (q (q (w 0x8ac181c8850605 0x9f4211c0d507c7 0x34843248507078e 0x204327823101aa) (w 0x6e414b860c84fb 0x191432180d503ca 0x322a14bc0810c92 0x2bf4592816d02c2)) (q (w 0x246c70043c78456 0x238431f84eb0c8e 0x16142a58abd0b3e 0x11341e3864b091e) (w 0x192425c82970c5e 0x9f432285110abe 0x8c406a8d2103ca 0x192a13ec0810c9e))))) (q (q (q (q (w 0x3484211829794e6 0x1924283864f0462 0x262c32543c78102 0x19142af84b902ea) (w 0x332c15d8649078e 0x9f41388281050a 0x204327823101aa 0x377c15e8aa484fb)) (q (w 0xaf413282e2878f 0x193c1e3829684cb 0x348413e86490a0e 0x9f611880d50102) (w 0x26c214bc58d1c3d 0x32fc1e3c1b501ce 0x15744588763013e 0x28846fb4423850e))) (q (q (w 0x108e0f282bd0846 0x27843a089e308e1 0x26c4248877701e6 0x32fc0bd81b5084a) (w 0x1d8c337809f04da 0xa1c1f1855d1162 0x1eac0798d5e88e3 0x108c23882cb0382)) (q (w 0x354118827d07c6 0x108c2388b5d1a42 0x354118827d07c6 0x1e6452644bb9a42) (w 0x13e400d897905c6 0x1eac6f181df03ba 0xd240e082cb09ca 0x12ec28388b519c2)))) (q (q (q (w 0x9f414380d503ca 0x2b0c1be88aa8977 0x147e4e9858d09f3 0x141c45a84f91641) (w 0xc202851f0b76 0x58c65f808d013e 0x108c23884bb02be 0x35469081e507c6)) (q (w 0x11c613e82870462 0x255c25dc58510a9 0x147e333816a89f3 0x11f4551839d1bf5) (w 0x1594680453188f2 0x1cc5f58dbc8a6b 0xb642dd87b3179a 0x101400a801b01e6))) (q (q (w 0x1f640018a1710ce 0x24ac18783c10326 0xa1c1158b2515fa 0x6dc10d45378f3a) (w 0x534171454d995e 0x14dc11f4553857a 0x354118827d08e2 0x6b211fc1e51a42)) (q (w 0x6dc2d58abb0fde 0x1534112855309f2 0x274c247828714be 0x11c429b823f0b1a) (w 0x348406a823104fa 0x57c6a241ad83ca 0x167e15d8e128b3b 0x6b4112815109f2)))))) (q (q (q (q (q (w 0x8fc2c6859d14be 0x7942388537091e 0xa1c11880d51a42 0x6c03941ad84fa) (w 0x285c6c48015047f 0x24ac24681930aa6 0xb2c1f18c7d164a 0x4a4143822b15fa)) (q (w 0x139c2ce854c87c7 0x141c211848f0c46 0x15542a982030c4e 0xf8c09a82871a42) (w 0x354118827d035a 0x2bbc57b442383ca 0x1d5c33384750972 0x8946268a4b1bc6))) (q (q (w 0x354094859f14be 0x16745ae447583ca 0x123c2b2879d08ea 0x4bc1f1842308e2) (w 0x8c413e8287035a 0x6b606a8d2103ca 0x8c631588ff0efd 0x2a3c0e08603054d)) (q (w 0x25cc346852909d6 0x1a3c6598507073a 0x160c34a86110bda 0x2d5213ec1ad01aa) (w 0x17b417182190596 0x9f414381510b3e 0x20406a81ad0c62 0x3561a387fc8103)))) (q (q (q (w 0x18dc30b8bf90de9 0x1cba13ec197035b 0x19b21f1c649080e 0x2112211c60f073a) (w 0x289c211447181c2 0x11643c0442388fa 0x139e21184758c5a 0x13e631784070cbd)) (q (w 0x33cc29bcc5509cd 0x1e1c4fb87728a9b 0x160e70c81e50f3a 0x18322cecab117e9) (w 0x1e8c3d384150372 0x21ca1e6c531079a 0x50c1ab815f127e 0x14c6070812086af))) (q (q (w 0x11f470689c90871 0x48c029801f10f2 0x14c40508c5501c2 0x22f22cfc0810286) (w 0x1716644847912ba 0x1fd40b580231be1 0x5ec5478929093e 0x284135826d044e)) (q (w 0x122c2e245e18916 0x33cc04085e118aa 0x14c1e545c58b3e 0x2844998ae11186) (w 0x186e67984e68c1b 0xeb42ce46398b3e 0x3154050860d138a 0x18e41ff8bf31bd6))))) (q (q (q (q (w 0x16762cf80810b8a 0x11f41c480d510f1 0x171667980810bb6 0x28413589f119ad) (w 0x167c67980810b8a 0x27144f88e2a8b8b 0xffc62a80a104d6 0x167c67980810b8a)) (q (w 0x2fcc5248bf48b8b 0xef42c181ad0846 0x1fdc1358a6b043a 0x17142a6848d0142) (w 0x2042cf8cf30b3a 0x2504091454d84fa 0x290417180e10436 0x35456445838286))) (q (q (w 0x11f423c838910f2 0x28429840d58102 0x35606a84748b3b 0x6a40708b0f03e1) (w 0x3522cfc6170c4a 0x167c62a890f027a 0x22d4654816d0b3a 0x7940a185830922)) (q (w 0x160e2a68a710102 0xfec18488791609 0x37cc5f98c550142 0x33cc04084e707fe) (w 0x4f448744e78b06 0x160c54a86228b07 0xd5c2ce8c5501aa 0x139c24780810286)))) (q (q (q (w 0xf3206ac54d03ca 0x139c2b280d519e6 0x35613e854d1b6a 0x314213ec14916f9) (w 0x293c4bc435790ee 0xd5c705804d0246 0x315470c85db1772 0x3bc18f404d917a)) (q (w 0x114092812304ce 0xf3624585e11952 0x34c2273c0451595 0x13ee27e84fb06c6) (w 0x65c31b8a590cb1 0x8462a84fb009a 0x49409188bd0142 0x12841e6804509ce))) (q (q (w 0x354040814904fa 0xf3602287e8809b 0x112410b88bf05c5 0x2ee41ab8e0a8893) (w 0x315445e882108f2 0x1bb465886e286af 0x112427d8357032e 0x840018c550f9a)) (q (w 0x9b4091808d0142 0x60402284e7079a 0x79413e84a1009a 0x13604080d50292) (w 0x606040827d01a9 0x11e409c829d0ce5 0xa7645e8c55121e 0x230427f82ef1345))))))) (q (q (q (q (q (q (w 0x19c4305866a86af 0x2ee409c86730cde 0x85c1ab84e50bb6 0x243c14e82ad05c6) (w 0x1b9a14ec8bd0292 0xa740cb86f3137e 0x22f40698021002a 0x11427383cd0246)) (q (w 0x49214ec1490006 0x382a1abc0450142 0x112623c8bb918a2 0x60402683570539) (w 0x317c06a80810292 0xb0c137404d8102 0x48c13180131c22 0xa1c14080e10242))) (q (q (w 0x122c66e40d58286 0x13406a80808303 0x1341438c550c36 0xa7602985c881ab) (w 0xef407788a71a05 0x19c4304866886af 0x132250c62f0cda 0x28451d44fb85be)) (q (w 0x13ec04080d50a9b 0x1e4193801081ab 0x9bc10b801180e6 0x4940918263002a) (w 0x1341428287008a 0x35604080d50292 0x1bd2131c19714e5 0x18dc37b86f316c2)))) (q (q (q (w 0x65c25a4583832e 0x384467082c312be 0x384091801300a6 0x2042a68c550c36) (w 0x13414282870502 0x12d227dc4fb01aa 0x4410b8dff0a0e 0x5240228123002a)) (q (w 0xa0414284fb0b06 0x9c414380d50102 0x684111404d809a 0x7860f0836881ab) (w 0x3212111c20f0ae1 0x8646ff436984aa 0xa6e0cb829a896b 0x212227dc1971491))) (q (q (w 0x11ac69645718eae 0x16762338acc88d7 0x28622cfc561119d 0x1174610446188c2) (w 0x176e2c588ea8b8b 0x231a2fec4950bf9 0x56c6a6460d8ac6 0x186e2c7898e82b7)) (q (w 0x1aba31cc22b1a21 0x1174508463d8b2a 0x1a1e16689448cfb 0x7b22c9c59314d1) (w 0x65c3f646898a26 0x1e4e23789f48e1b 0x1a7a3cac45d1701 0x11bc55f469f82c2))))) (q (q (q (q (w 0x466168811888df 0x150222ec45d102d 0x51c40a47ab8916 0x1f660a18a028f5b) (w 0x33c22dcc5b91b4d 0x140c4cb47e9832e 0x119e2338bbc8fdb 0x186a0adc49902b5)) (q (w 0x65c2c944998ade 0x16d62d485b48b27 0x1e4a30dccd90e19 0x4bc3ca470d85a2) (w 0x1e562c38b668f27 0x242a3f7c01f11f5 0xb7c115826b0236 0x1ff61ce8aa28fef))) (q (q (w 0x51c0a481290a6d 0x14da403c0810286 0x20407681210136 0x305229bc807009a) (w 0x48a40bc0e3057a 0x33ca3f7c0f10fde 0x20440b85371526 0x2046998807009a)) (q (w 0x38aa29bc807009a 0x14c00f8e01129a 0x51c0a481290fea 0x201e08e8c028feb) (w 0x13404087f58fea 0x2840268a910a6e 0x183a026c0810a6e 0x5aa040c61d088a)))) (q (q (q (w 0x6e439f41d983b2 0x6e639d861d0e86 0x325a29bc7a10af5 0xb64153802511f6) (w 0x2343928147189e 0x1d4a41cc04d0236 0x22f430545378a6e 0x32fc5f783548c17)) (q (w 0x20e416f82d90a6e 0x98c374854b0e92 0x313c3aa85070ea2 0x1d4c0a385d70e4a) (w 0x98e026874f009a 0x1fdc37485070315 0x1d542eb874f04c6 0x72414a4263809a))) (q (q (w 0x1d3c2c28c428393 0x348445887550ea2 0x11b214ac04d04c6 0xd5634a864f1942) (w 0x1d3a29bc0eb0a79 0x34243a547258a0e 0x1d3437488850fef 0x16ec3aa85870b16)) (q (w 0x1c9413185d71a42 0x1a2a131c04d052a 0xbfc3714295998a 0x161c31248398dda) (w 0x8245e448458c5a 0x21662838e1e90af 0x1ba243bc04108d5 0x824456418b8316)))))) (q (q (q (q (q (w 0x8243124893807a 0x1fb2453c1a91b2a 0x182c3aa48c789da 0x1343a7874d102e) (w 0xab454e82aa8c17 0x233e0768c170382 0x182c46788171179 0x1343a9875504c6)) (q (w 0x13413187510fde 0x16144588d0084c7 0x1d3c28387510eaa 0x13413186e9032e) (w 0x182e68f875484c7 0x32da3f7c50703dd 0x213a40bc58114e6 0x1d4c3a88755117a))) (q (q (w 0x182e3058750919f 0x239615d82b9165d 0x23ae15d82b912ad 0x182a47dc2bd172d) (w 0x98c69088b1009a 0x33da131c04d0e4a 0xb04171460b8582 0x62e0c5875491ff)) (q (w 0x17943fd84931809 0x11aa484c4ed1a4a 0x1c940c5490b8726 0x1d32487c04d0bae) (w 0x2a9448749099212 0x1a6c484490f84c6 0x1e842c049098ea6 0x33da204c7df0812)))) (q (q (q (w 0xb4c15d82b90d3e 0x1a7c35786e88d3f 0x1343aa874d0b0e 0x1d2c3d08b5a8d3f) (w 0x2bf444289e502da 0x1a7c0c5804d0e4a 0x243c169874f0e4a 0x62e02685d704c6)) (q (w 0x1d2a131c1df10e5 0x1d543a8874f148e 0x1a7e0be8ca88baf 0x1bc430b84590dd1) (w 0x1cfa487c1970d5f 0x11d423e84430ffa 0x11d662a812908f2 0x1b9637284050dd1))) (q (q (w 0x1cba48cc197121e 0x14d453284050a3a 0x23e4331451d9b6a 0x1d543a887370dd2) (w 0x143c38d451d8a3a 0x16ec29ac78f0eda 0x23543b8478f962a 0x11d246ac6f50efe)) (q (w 0x36d424788b10f1e 0x1e3e202882e88eb 0x221a416c82d0d25 0x1bb22c0c581102e) (w 0x1bbc37b86f1118e 0x221e18d86f4902f 0x1dfc495c7bb0ee1 0x185c6128658927f))))) (q (q (q (q (w 0x65c37b86f10dd2 0xaec0de88729283 0xae415d8ad4928b 0x160c374498b99b6) (w 0x111c4ac498f832e 0x168460985a50b42 0xd561aa873492b3 0x155430f812d0d09)) (q (w 0x265e2818cf8825b 0x378a2c0c58112e9 0x238c37a4975932e 0x238e3c3877f0ee2) (w 0x1cd63aa84050e69 0x1d324cbc39d0c49 0x1d2c3a98755118e 0x2f2a4d1c04d0e9e))) (q (q (w 0x159414b49bf8292 0x26664cc8754852f 0x5ce253800502e5 0x1d4a095c12b0cc5) (w 0x15943a8874f1332 0x12341658c7c9333 0x157c51249c98456 0x1d2c3a987550e6e)) (q (w 0x24044a68958939b 0x231c6f1494d89da 0x8441018571199a 0x12e467c48c7841a) (w 0x15946f18bf70afa 0x794463884a92b3 0x205e0cb88169097 0x1bba463c7db1c39)))) (q (q (q (w 0x65c37986f11856 0x38643ed82ad0b76 0x121c3df49d18aca 0x1dec3b98cb70906) (w 0x15943ed87850f02 0x1bc44bd86ec8f7f 0x25ee0cb86f70de6 0x327a4efc39d1a29)) (q (w 0x111c2d0873b0a92 0x1d2a4f0c2b30bb6 0x53c322862317fe 0x157c4f08669029a) (w 0x278e2af831a93c3 0x18ac1ce88830f0d 0x65c1f349ed8efe 0x1ba45c5861687cf))) (q (q (w 0x58449749ef8c6e 0x103c41288c8925f 0x9e613d8279082e 0x1f0a13dc4430b69) (w 0x65659488f1032a 0x366a207c55d08dd 0x1d3c3a4874d053a 0x2840a489bf0eaa)) (q (w 0x105e1de8432853b 0x1ba43428c710e99 0x2f223e1c7550cc6 0x1c443a7861f0f16) (w 0x33d43a648c98e9a 0x27d61088d4893e3 0xadc632885d0b75 0x1c440cb840e93ef)))))))) (q (q (q (q (q (q (q (w 0x103e71586e90ea2 0x1d3c3d388790f65 0x1d52207c9f7081e 0x1d424fbc6c3009a) (w 0x271c53549d793ae 0x1c5a506c3bd1322 0xa144974a118a16 0x1a4c3d8868a925f)) (q (w 0x165c39d4a198d1e 0x246437a4a1b8dda 0x140c3a54919832e 0x101467b4a1d8e9e) (w 0x19ea520c851165e 0x16443a84a479b52 0x1f5c3114a498dd2 0x1cbc202874e9497))) (q (q (w 0x1f7c495472f8efe 0x1ba463486e29257 0x1b9637286f4949b 0x293e37485950e99) (w 0xc3c1fc821d12a1 0x18dc241809f050e 0x35f437986ed0dde 0xbec0b688008907)) (q (w 0x27c14383fb04da 0x275e4eb875292a3 0x1af435f84b915ad 0x62c45c86c10d72) (w 0x351252cc56513ee 0x268c4038a5f9456 0x123c3fa86b3137e 0x1e7414b480794b2)))) (q (q (q (w 0x268e6178632852f 0x184c0a781510caa 0x12e42768525073a 0x1ae435e86b30d76) (w 0x27dc14b86c1053e 0x190214bc79d0252 0x342442c427984f2 0x1594026874f0e96)) (q (w 0x13ac0e084e0937f 0x1ab252cc6bd0a4a 0x29641c4838f0f96 0x1ae435e86b30972) (w 0x201c14b89bf0d82 0x1aca14bc79d091e 0x62c45c86bd15e6 0x23223e5c12913ee))) (q (q (w 0x5ec2128c0300a6 0x27dc050814904da 0x157442c804d05be 0x1d3c3a887530b0a) (w 0x1f2c14b89f7009a 0x12dc52284ae900f 0x13b43568525007e 0x16dc24886bb032a)) (q (w 0x12be35e839d053e 0x5ee136817b0849 0x5ec04f8a2102a5 0xb7c16c8613095e) (w 0x18ca0bdc6770d66 0x53c0a88655181a 0x1b0435987f502f6 0x27dc14b87cb100e))))) (q (q (q (q (w 0x5ee16c8aa50252 0x1af44fb83b5155d 0x1f5413242978d66 0x152c35b8b9b0c26) (w 0x1af435f8a290caa 0x1acc14b86770d82 0x27dc0c588b11172 0x254413c429782f6)) (q (w 0x152c4cc85d707fe 0x3594554833684f3 0xa1c1eb830f0aa6 0xffc20a8633013e) (w 0x161442c874e876b 0x1343a987510aba 0xa5c0bd854d13ee 0x9945cd861287af))) (q (q (w 0x19dc35986bd0d6e 0x28a432a87d50a9a 0x1afc2a585b30d66 0xa7c2a6867713ee) (w 0x1b0435b86b3076a 0x9960bd829707ae 0x2bf414bc4810f79 0x1ae431c89e50972)) (q (w 0x16dc35e86c11392 0x2d642408b64876b 0x1aec4c58c7d09da 0xed444283c10596) (w 0xa7c35e85ad0b6e 0x8ac4fb818b0fc2 0x34844e642cb84ca 0x13fc17784d9009a)))) (q (q (q (w 0x79c50b802309ca 0x2724477854d0382 0xb2c132817b0f3a 0x5ee132822b0606) (w 0x65c3a7850713ad 0x336c02686e90b16 0x1d4a132c9f702f6 0x1d3c28381971632)) (q (w 0x336c02686e90b16 0xb8a165c9f702f6 0x178414e43038432 0x13ac2ed429d85be) (w 0x122c50688bd151e 0x27dc37487c30cc6 0x994165829d076b 0x5ec66d804d0316))) (q (q (w 0x187c4f886e88783 0x22b40b68cbc87af 0xf5c24584258a0e 0x53c30f878b007a) (w 0x62c14e86850782 0x5ec66d804d0e9e 0xed214ec2cb04ca 0xb2c132829d0a9a)) (q (w 0x5ec66d804d0316 0x1d3c3c583d6876b 0xd442e180288783 0xac410281d10bee) (w 0x349426a89090356 0x6a4276858b0a0e 0x336c1e0805b0e9a 0x3dc251852f0dd2)))))) (q (q (q (q (q (w 0xf421240298e9e 0x2db202dc61f0f16 0x13fc46082ef175e 0x2a3c0f0805b1aea) (w 0x122c3a4874f1252 0xed40148299009a 0xa742a6868513ee 0x1340c582cb04ca)) (q (w 0x3842014c17b19b6 0xa1c14080110036 0x1f0c1e08035050a 0xa14646818105a6) (w 0x1534342802905ba 0x1d2413282cb053a 0x5ec66d804d0316 0x16e0dd81ea8053))) (q (q (w 0x25140de8caf05c5 0x9a40f982a282f7 0x6bc4ac8b2e8303 0xb7414282d31a4e) (w 0x333a0c5c2710502 0x5dc43382b90576 0x9ba0e8c22b15fa 0x8ac0e882d302ea)) (q (w 0x1d7c6f3875a82eb 0x5ec62686210ed2 0x83410a82110302 0x5d4247820305c2) (w 0x253442a41d185c6 0x7c4728de3199a 0x2f0c0fe89bd02ee 0xaf415c82bb0376)))) (q (q (q (w 0x16340e882ad05ae 0x5d4247805b02f6 0x5d40c5417b8052 0x844626818082eb) (w 0x16c1714181841a 0x5dc5e1405b8302 0x1d2402d82d7058e 0x16e014817502f6)) (q (w 0x9a46a482251091 0x6bc693417582fa 0x5d416e82d31356 0xa402d88110936) (w 0x65c40b86f480b7 0x1de4276823082eb 0x5d42dd417b8f0e 0x16c6da82030fb6))) (q (q (w 0x6fc65741758aca 0x5d6247802902ea 0x28620bdc17b0efd 0x2cba0c0cc5d0da2) (w 0x62e108820d1096 0xeb40bd840507d5 0x89c6258547011a 0x80c00187df0316)) (q (w 0x12340ba8029042a 0x2ffc322417b8fb6 0x231c2af876d0c46 0x27b43bc41d1842a) (w 0x17bc0d6819703a2 0x85402d817b0316 0x18820bdc1750052 0x5ac25c8503126e))))) (q (q (q (q (w 0x89c2b88b2f1bc6 0x84410a820d0406 0x4d404d82b68317 0x65c48c8617035a) (w 0x13fc5568b1a83a3 0x16ec410834b09ca 0x9ac046821503a2 0x1f7c0c5826903e6)) (q (w 0x8340bd805b02ea 0x74600184050052 0x7dc0e88bcd0a69 0x5ec0ba818b04d2) (w 0x16c3ef88e30052 0xe241e5887883a3 0x1e9c3d284a683d7 0x1162112c47d0f46))) (q (q (w 0x8c63c0862d1be6 0x6b60d68197145a 0x9961a48e250795 0x118c28a87f30e85) (w 0x14d411881ad1766 0x21cc0f58e0504ca 0xc3c13481f703e6 0x5ec0e8854d0316)) (q (w 0xb84106821502ea 0x25020bac05b0052 0x1bd437889ef029a 0x14720bdc129032e) (w 0x5ec0948475029a 0x1dfc28187708317 0x14d458a818b035b 0x36d40bd8acf0fb6)))) (q (q (q (w 0x148c241417b891e 0xe74055847d07fe 0x1bd4378861713de 0x11f20c5c565091e) (w 0x16c1f341d18ffa 0xb8c094817b0316 0x5ee02d802902ea 0x5d40bd85230fb5)) (q (w 0x19620bdc48f0052 0x37ac0cb86f71452 0x148c3ed8b35032e 0x53c0a481510302) (w 0x16c247856502f6 0x5ee0ba82e30052 0x6fc1a589bd18e5 0x1aba0c0ce191042))) (q (q (w 0x14d20f5c1290636 0x7aa0f9c7db0aee 0xc3ef8887080a 0xc8457641eb83e6) (w 0x53402a830d0772 0x37ac0fe83fb07f2 0x257c35781b107fe 0x6040f582670252)) (q (w 0x5ec1138bc302ee 0xa402d817505c6 0x1544c183828463 0x16ea14cc38910f2) (w 0x14fc4f0429d83e6 0x10b402a84eb1266 0x1db467c81b103fa 0xa742af87730eae))))))) (q (q (q (q (q (q (w 0x7ac1338231032e 0x89c5e181770302 0x5d40bd805b05c6 0x17143a142318052) (w 0x2cbc0d889bd1a06 0x1d9c3c3877f0c56 0x99c0c081eb0462 0x16c1138bc302ee)) (q (w 0x5d417181290052 0x15dc526418182f6 0x1f7c001808d0dda 0x7ac2c583ae83d7) (w 0x16ec70c84050052 0xc3ef81291232 0x5d4171818104d6 0x24642dd8d6100b6))) (q (q (w 0x5d4171812900b6 0x5d401481f30fbe 0x7ae02d87df11c6 0x317424089391c5d) (w 0x1eca118c47d044a 0x8c42af8bb30f46 0xd2c4b8423183e6 0x1d0c49c80e9091a)) (q (w 0x8c43c3869308c6 0xc3c05081530532 0x9ac134816d03d6 0xb8c09480290302) (w 0x2d52050c17b02ea 0x54e113822308e6 0x54c13581510149 0x53c0a48bc302ee)))) (q (q (q (w 0x5d4171817b0142 0x3802052c02900b6 0x303c2a383f5070e 0x6fc6118025091a) (w 0x9ac052804703fa 0x5445e1817702a6 0x5ec050814f0292 0xa40ba82e30252)) (q (w 0xa6423e40a180b6 0x28416b8003080a 0x1f7c02d88e30052 0x207c6df816a814b) (w 0xb045e1815382ee 0x32ec052812d0586 0xa405082d705b2 0x87c3dd8644814b))) (q (q (w 0xb640e883ff082a 0x65c2b2892f1b6a 0x28416b80a50316 0x27420bac02900b6) (w 0xb5c0ba87810a46 0x123c014805b0142 0x15940c58197127e 0xb5c02d80291b6a)) (q (w 0xcda0bac0a50142 0xffc6f5809f1aca 0xb6402d8197121e 0x309a0bdc0a50142) (w 0x60661181fd137a 0x19140c5c55f14f9 0x87c31f86310c9e 0x5ec23e83ff082a))))) (q (q (q (q (w 0xa640f982d90a9a 0x5d40c08bc302ee 0xa405082d7014a 0x1dfc2e2862a82f7) (w 0x6040bd87430f0e 0x29401482d702ea 0x54c13641758142 0x381416182c1013e)) (q (w 0x2942a68175025a 0x29605082d90052 0x7f423e80171ae5 0x101416b82d9008e) (w 0x11c64941538006 0x2920bdce1902eb 0x235401480a102a6 0xb5c02d87df02f6))) (q (q (w 0x54e05280290142 0x5d402d89d10f7d 0xa405082d7014a 0x1de40d2884083a3) (w 0x1bd4023817503fa 0x1e1c3bf87710f06 0xb5c052805b03a2 0x62a0e8c0290142)) (q (w 0x21545aa8de9032e 0x17bc597895f19f2 0x6040fe80170022 0x744111804703e6) (w 0x54c2a68bc302ee 0x28416b82d900b6 0x19620a9c0a50052 0xe9417b890d0636)))) (q (q (q (w 0x5c00487cd00f2 0x27040fe88d3004a 0xb5c111804703e6 0x62e097813305b2) (w 0x9466887cd0cfd 0x7f415b868b0d1e 0x1a4c16b80470316 0x32ec5e181770316)) (q (w 0xb6402d87df02f6 0x29401480a105ae 0x121c187415382a6 0x11c0fe80170022) (w 0xb5c5e1817705b2 0x33e44f1895e8317 0x5c00885ef165e 0x88c02381f303fa))) (q (q (w 0x2f0c0bb818b02f6 0xb5c16c80a502a6 0x28602d80290142 0x1543e683490e99) (w 0x14ac3f68a1f09da 0x1f32052c74b0a06 0xbfc38880551306 0x80c5e1816d1002)) (q (w 0x1d2c281855f014a 0x1f3417f8710814b 0x7f40b680251002 0x29402382151786) (w 0x1d2c281855f0eaa 0x1e8401480030e9e 0x29605087530e9e 0x1bf43a382790ea1)))))) (q (q (q (q (q (w 0x1d3c28187a10d36 0x162c3a9874b0abe 0x54e3aa805b0dd2 0x13b402a83cb0e99) (w 0x14ac3f68389143e 0x21f450f41778a06 0x148c3a6899d0712 0x200425382fb0902)) (q (w 0x5dc1018bc302da 0x338a0bbc5030abe 0x941c484d51726 0x7f4276899d034a) (w 0x5d402381810e9a 0x140c3aa8177042a 0x2940a981778e9e 0x1d4c3a587a10b16))) (q (q (w 0x2843aa874f0dd2 0x103a050c05b0052 0xc2c04f882d1b6a 0xd9426484391116) (w 0x139409684ff05de 0x4c00d801f0216 0x266c27a81bf062e 0xb8410e89f500b6)) (q (w 0x91416b8215041a 0x126c42482270922 0x20441348d4914a2 0x27e050802902fa) (w 0xa40f9897b0b01 0x1f7c16e827100b6 0x28604f828718aa 0x784708842306a9)))) (q (q (q (w 0x20242bb8e05137a 0x9bc24682230362 0x2f0c65d826117a2 0xb4c16f82dd0502) (w 0x2841438c550fbe 0x192a050c09f0052 0x1e8c6f987a717ae 0x2962b28581082a)) (q (w 0x15944018a4b0c89 0x54c62b857e82a7 0x140c3d341538aca 0x6cc4ba417b8f46) (w 0x5ec0a9804f03fa 0x263c05287db0a6a 0xa04138805b0052 0x27c142828705ba))) (q (q (w 0x1fcc3c984a0814b 0x7841128e111766 0x202414c8e05137a 0x120424682230362) (w 0x5b41308bd104de 0x7cc5e181811976 0xb7414082710052 0x27c169828705be)) (q (w 0x235a050c0a50142 0x2963b88503032e 0x460fe81d70021 0x16c37a80a50efd) (w 0x4f441b40a58142 0x1dc4281864d0c56 0x1e1c2c5892b0302 0xb74143877f032e))))) (q (q (q (q (w 0x1bd459780a50446 0xa0402d80290142 0x3522050c09f050a 0x27c01480a105ba) (w 0x26640bb84088143 0x9c4014874b0f42 0x1d4c3a7809f050e 0x28437487550b16)) (q (w 0xb243a640a580b6 0x7ec24081a50366 0x33dc052817d0d3e 0x2843aa874f0dd2) (w 0x27c14082dd050a 0x1da02dc02900b6 0x230204fc07b0202 0x7f4272838303ba))) (q (q (w 0x2860df834900aa 0x27ea052c2391049 0x3a45a241018096 0x5de0a581cc82a7) (w 0x5ee3ed8c3f0a69 0x42a0c5c1bf0b7d 0x23d406341cd8296 0x165c39f41d18196)) (q (w 0x2403a41e18de2 0x7ce4d7856483d7 0x1e1a10fc5890f0d 0x1d0a111c6f50b16) (w 0xd143e6421f843e 0x1de42c38786844b 0x6fc65785228463 0x99e1a3871884c3)))) (q (q (q (w 0x20e2134ca110ed5 0x1c62135cca10b16 0x9a613485090a1e 0x9b6011801b0f99) (w 0x10c137c58b0e41 0x114a13ccb7f1b46 0x208418d4281938e 0xa663fc885e850b)) (q (w 0x5762f181a702b9 0x2ada0d3c3690d01 0xa764e38a6b1312 0x28f2164c44f0f11) (w 0x227409142cb8376 0xd2c20b42df80ae 0xc3e4948122861b 0x1b5a19bc1c109c9))) (q (q (w 0x179c32b43518ac6 0x1dd21aac6df0dae 0x1a221b4cbb50a0a 0x1a1c37641a98352) (w 0x341c33f43af8d8a 0x8dc51143b58d06 0xf2e2b18a068783 0x1a121ebc5f50d09)) (q (w 0x4c670286410262 0x119a1f3c23708f5 0x8dc541440981a6 0xc6e11b831a881f) (w 0x14c2211cce90d29 0x8dc52e4425813a 0x11ce11b8478885b 0x17521a8c3510ef1))))))))) (q (q (q (q (q (q (q (q (w 0x65c512447584ee 0x15b46804479846e 0xbbc17884528907 0x109609f8424890f) (w 0xa02250c23717b1 0xa06519848b06ca 0x129e38884670e99 0x251a257c7e50635)) (q (w 0xa4414244d9843a 0x14262b686cc850b 0x1c6228ac23714c5 0xa141b4cbb506d2) (w 0x24041a8451d846e 0x33a41a845239bb2 0x16c41e453190b6 0x1a942fe454d846e))) (q (q (w 0x25cc18c818d163a 0x128c27684770a4a 0xd4415782b1071e 0x148c43a87e51bb2) (w 0x14742a6823700b6 0xda41488821087a 0x147610486868633 0xc6414085350509)) (q (w 0x16c3f24285846e 0x8dc18c8281050a 0x1dac2b686d6850b 0x148e0998b0c8633) (w 0x15363b6856d0db1 0x1a522b8c56d0c29 0x296c36f45818782 0x4f432745ad94de)))) (q (q (q (w 0x108c13e862d084a 0x1d54140877b161a 0x1e043a2843d08ae 0x16b2211c2850e42) (w 0x160411b8773032e 0x108c2438995075a 0x1d141488821087a 0xa1439087810a0a)) (q (w 0x2742048120850b 0x1d343888143083e 0x8dc02d88748813 0x10f420483d68847) (w 0x1c443a6833307b2 0xf5e24384570e6e 0xa44410805b154d 0xc6a204c237032e))) (q (q (w 0x109402d84090a62 0x115c24383d9083e 0x10f41488821050a 0x314439f4409846e) (w 0x16c204870f1b06 0xa141eb8821032e 0xa1611b829106d2 0xf5e387838f0e7d)) (q (w 0x208402d8535095d 0xa1414082370522 0x1026284873a850b 0x109a257c56d0dbd) (w 0x12745884509846e 0x21d2298c49b02c6 0x38022c0cdd9161a 0x8dc29045ad846e))))) (q (q (q (q (w 0x19fc1c7868e8a43 0xf062cb83c08b7f 0x31422e1c56d0d9d 0x202c63a45d59b06) (w 0x281c3ad45d7845a 0x8ac51845e18e2a 0x8dc505422b93fe 0x1d3443a8a068bdf)) (q (w 0x38e07188d88bfb 0x34022e1c5c30e95 0xe3c3ba45818b02 0x188600380d08c27) (w 0x1c8438c8d6f09a5 0xccc30944d386d2 0xdee11b837b06f2 0x33941e5461385f6))) (q (q (w 0x1bbc37a8cdb0d8a 0x55a1e5c2370dc6 0x6ac0e385f90ba6 0x13b448084d109aa) (w 0x1bbc37b86f10666 0xda4297843d0dc6 0x13720abc1e50946 0x55e0ab84dd857a)) (q (w 0x1ba466d804d0795 0x1f741bd43cb846e 0xa3417d85530432 0xa7c1b48c2907ee) (w 0x184a1bdc2371056 0x2d410c83fd0fba 0x534146810b0aa6 0x17f41bd83d9083e)))) (q (q (q (w 0xda4240853f09a6 0xaf415381a5054a 0xdee11b882b053e 0x109c08c816f01b9) (w 0x1b2426981ab0bee 0x1be434b883d0cfe 0x160206ec23706d2 0x36142a941ab8252)) (q (w 0xa9c00b8e11051a 0xaf407382a50452 0x29ac1d680dd0356 0x14bc21e837b138e) (w 0x5c0d284a306d2 0x39c152821d054e 0x2a94206882b053e 0x178206ec237057a))) (q (q (w 0x5ac5978b950ac6 0x2a94206882b01ba 0xa9411482a7036a 0x55c1e582bd01ce) (w 0x115c14289bb090e 0x13460485d481bb 0x1cfc39b84dd0d62 0xa1406e870f0dce)) (q (w 0x13611b89bb08ae 0x1b8c37785150ded 0xa342a940dd887a 0x335408c86c882af) (w 0x1dac48b86d68233 0x87408c8a070086 0x34c15382a5034a 0x2f141da829f084e)))))) (q (q (q (q (q (w 0x103426e822b0fca 0xa1421e80dd057a 0xeb41b489bb08ae 0x13424689c714d6) (w 0x2acc39b40dd846e 0x1cfc3a1873b0972 0x37438787450e7a 0x8dc02d404d809a)) (q (w 0x11fc212863681bb 0x1ba4378827d0c2e 0x19ec15a8a7c8233 0x1bc428286f70232) (w 0x10f41408e2900b6 0x1bd4371804d08ae 0x21c202dc237050a 0x265208cc36506b6))) (q (q (w 0x2f3a0d5c3d307b2 0xd6c19b422b846e 0x16c0d5845306ca 0x16e0268281090e) (w 0xad63b681710db1 0x114c08c898d0d61 0x1cec0d584b90902 0xa0429a873f053a)) (q (w 0x1343a18d83090e 0x1b3414286e70e72 0x208c50b411980b6 0xa1408c84570dce) (w 0x42a026c05b009a 0x362c2dd405b8166 0x2744994119846e 0xa1604e89fa8503)))) (q (q (q (w 0x1c7a14ec1710cad 0x15a43c1433792ca 0x157436e437b8ac6 0x11ea1dac37b0db6) (w 0x8dc214823706de 0xf2e11b83e886df 0x1f5a1ecc23708f9 0x8dc23b43e9846e)) (q (w 0xfb611b83ec883f 0xfaa1f7c23707dd 0x8dc21543eb846e 0xdde11b8376884b) (w 0xdd21bcc23706f1 0x8dc22c4375846e 0x10a611b8a72884f 0x2af2215c237152d))) (q (q (w 0x8dc5824457846e 0xa7e11b829e88b3 0x18f223bc23719b5 0x8dc46e447b846e) (w 0x11fe11b8b1c88fb 0x321a269c2371531 0x8dc43d44dd846e 0x16ee11b8b008b03)) (q (w 0x11222e9c237144d 0x8dc0144449846e 0x8de11b8b768053 0x69e67781a70cf1) (w 0x17561998447081d 0x20722f0c33106ed 0xbec1bc45f98712 0x184e22c866e8bfb))))) (q (q (q (q (w 0x43231cc43d07cd 0x2f0c14f463d8056 0xdec06e86da8cef 0x1a061c483e686f7) (w 0x1c72344c38f06f1 0xffc1ec469b8702 0x1a961c4841e8d3f 0x3402356c5071a01)) (q (w 0x10346da46af86f6 0x144c04d85b90d5e 0x4f435f871d0c96 0x2d04314805100a6) (w 0x1afa04dc12904fa 0x7f4358cd010a0e 0x65c35646b986f6 0x85435846bb86f6))) (q (q (w 0x1bcc0cb877d0d72 0x1d0407680211ba6 0x18a402284e70246 0xdec04d866f0276) (w 0x273c314409b8252 0x35d410c89568d7b 0x2c4059808500e6 0x1afc35d877c8da3)) (q (w 0x843798dd50d7a 0x1aee00d80e701d2 0x1c7235ec28b12ad 0xa3435e474798a2) (w 0x1aee35d866e8d7b 0x35623abc02b0cdd 0xb0c16089570432 0x19bc3ab86d10216)))) (q (q (q (w 0x4343cb80d08da3 0x1ddc2e887408eaf 0x1afc38e84e50872 0x7400f877d1182) (w 0x1d5c43f80470092 0x4c3c2876300fa 0x1bcc1608957000e 0x174635e8af705c6)) (q (w 0x8644ab8085169d 0x35d2031c5d100c6 0x18c01a82c300b6 0x18a433786bb0da2) (w 0x4cc09a812f0c96 0x16e094809b0d22 0x1c742828db51a01 0xa9417c877d0746))) (q (q (w 0x2fc03e822f06c2 0x42c517828707c2 0xd41618d750222 0xdec3b18165042e) (w 0x1df41d0874680c7 0x65c1918db505f2 0x1c37980cf00fa 0x2144ab821902ae)) (q (w 0x1af41bd8763010e 0x1c70d409b80c6 0x1af404d80c70216 0xc0c4ab409b80c6) (w 0x1af40428103050f 0x1ac47f89568607 0x26c18180c7000e 0x18a433780630d7a))))))) (q (q (q (q (q (q (w 0x4843488135025e 0x31a031c05b0252 0x3fc07d82e300d6 0x1c744628c508137) (w 0x2d341c1802913a6 0x854032806f160e 0x255c16082e3022a 0x31c06580070012)) (q (w 0x1af43be837b0ec6 0x3f404282868053 0xa635e809b0052 0x1f204dc0bf047d) (w 0x1dda07dc0c90f2e 0x141c280829f0366 0xdec0338d010d72 0x13c3584067842e))) (q (q (w 0x314438e806700f2 0x3ec0048b0713a6 0x28bc3be809b022a 0x85c01a82c31aea) (w 0x19bc1bd87630052 0x4a409a812f0c52 0x1a42014c06300b6 0x4a40318029146e)) (q (w 0x34d4314402980b6 0x192c099813d0d22 0xa6094805b0052 0x340202dc06d0229) (w 0xa43a840638a26 0x19e2828d008053 0x1f2036c0ed171d 0x255a04dc10d0182)))) (q (q (q (w 0x58426440c18506 0x91405e8088847f 0x5c089811107ba 0x22607382a7054a) (w 0x341205ec1711001 0x51c09041138086 0xc8c18e89ca8243 0x348428387b48507)) (q (w 0x3c421c4287822e 0xc761c985ba8607 0x5aa1d1c5490b3d 0x7560dd894f03aa) (w 0x34021eec0710755 0x884448458f8b1e 0x111e22385808b3f 0x1a12236c2fb08d9))) (q (q (w 0x160630f874d19ea 0x1192124c249162d 0x9460c44658662 0x109606f84248ba3) (w 0x34021d7c61b075d 0x37043b9461b99b2 0xda424585348d63 0x1aee0d98c808d73)) (q (w 0x17be199850b0bdd 0x1b46396856f0dad 0xf9a3a3c2bd054d 0x8345464769873a) (w 0xa1a0d7c1af0576 0x14046808529099a 0x17f425944cd8412 0x1e4e28388ac8bfb))))) (q (q (q (q (w 0xe0c1c283391781 0x140468043398f92 0x1e962818d008f43 0xefa3dac50d1a01) (w 0x1b121dfc3d3085e 0x2472217c19703ea 0x1eee0f781f1114e 0x27646ae816d0556)) (q (w 0x20ac3f58bdd053e 0x12400d88b71712 0xdfc298801d00a6 0x17a2298c3870076) (w 0x8ba3dec4010806 0x128436747bf877a 0x1f2e01283868f87 0x3402207c445081d))) (q (q (w 0x1f6c68047d58a1e 0x5ee0bd8d008faf 0x34023efc5030635 0xef467645618ac2) (w 0x1fb643a8d008fc3 0x1b603681c11425 0x11ca28ec03d0a39 0x6fc27447f3880a)) (q (w 0x2641f747f58692 0x1ff64db8d008ff3 0x20c2401c2cf056d 0x52c6194807868a) (w 0x7f40c785fe9023 0x13141974817837a 0x32c195897e898b 0x70453b432b818e)))) (q (q (q (w 0x16e038805a9047 0x1c82038c15100f9 0x10ea2f9c7550be6 0x3402416c439120a) (w 0x4cc32248318f3a 0xfaa41bc68b0e96 0x192a41cc47318fe 0x3402420c64f0b0a)) (q (w 0x276c680484b93a6 0x217e1ac8c6e90b3 0x1d3a438c0531129 0x5c15343e387c6) (w 0x21ee1a184e490e7 0x1a121d2c85f0749 0x287c3a7485f9876 0x6f4270487d90f2))) (q (q (w 0x9a468048858eb6 0x162c3b942699c32 0x200c68048878dda 0x1bac492488b822e) (w 0xd844164895832e 0x260444a830301e2 0x2952181c0570fb2 0x25dc00186e90dca)) (q (w 0x4940468021147a 0x15c12a85b31032 0x22560cb89a105f6 0x50c58583e70dd1) (w 0xe240cb88950252 0xc0e15b83031302 0x15c0dd87e7014d 0xadc12a81f5028e)))))) (q (q (q (q (q (w 0xc0c15b89a110de 0xb8401188188607 0xadc18180571306 0x47408d84bc8607) (w 0x21e46f283d8823b 0x51c38881490252 0xadc18182551a56 0x4a42dc89a28607)) (q (w 0x7d435981430caa 0x1b0c12a81970d52 0xc0c16686c1059a 0xadc06e8489056e) (w 0x52410a897c8607 0x84446826c897b 0x1b0645e84728d53 0x45c3f3c0dd1789))) (q (q (w 0x21be68083038606 0x21e61c383590709 0x16063a7878b0b01 0x1d3c3c587930d09) (w 0x22560a48b628f27 0x8da458c04f0709 0x10141ec48b9804a 0xe7a463c003118b)) (q (w 0x10f43f9439f8b4e 0x235647980ce9193 0x150a0ecc49f03b1 0xa3417143a38746) (w 0x4bc3a648d78432 0x366463d85870cd6 0x4a41528c1701d6 0x189246cce191376)))) (q (q (q (w 0x4bc09d8d9909ce 0x26ec094866b0e9a 0x4ec273862c91bb 0x161c339875518f6) (w 0x4a446c82bd11ba 0x235a46cc9bb1c32 0x279c18148d782a2 0x2006281880091bb)) (q (w 0x229a471c55d1205 0x15bc3fc48a78522 0x23ce5e4830291df 0x7c20f6c2d103d9) (w 0x144448b42d185a2 0xb3e167825c91eb 0x6a20d5c2f10355 0x159c2c741a9832e))) (q (q (w 0x174601185d08b1f 0x1aa22b5c56b0fa9 0x3b40ea46a98036 0x460af801083ab) (w 0x238a3eac55f1001 0xb3447a48018b0a 0x75602881d491c7 0x3862008c20f0021)) (q (w 0x23fe4dd88f581e6 0x240e3bc84050e99 0x10da482cc450dad 0x1514484c2a50bba) (w 0x243e4dd8e190b1a 0xeb41f287350a65 0x241447f8787121e 0x37f45c6453381ba))))) (q (q (q (q (w 0x240c46683ea921f 0x169c15580250132 0x241447f89bb1c32 0x14ce299858701ba) (w 0x1de2466c2ff11dd 0x240e2e988ff880a 0xef42a280f31211 0x242670c858d1376)) (q (w 0x1512299c5330006 0x236445c49178bba 0x14cc6cc80f10556 0x8c42028e191376) (w 0x14ce68589090006 0x1fe03f85e302b1 0x1b3a0acc8cd0e3d 0x35da45cc6d9171a))) (q (q (w 0x2bc41c148cd810a 0x36433148d98f32 0x1de455087429213 0x340248cc7870ce2) (w 0x104485491d9042 0x1ba423c87369217 0x162c37449258eaa 0x7c3f5492b8eaa)) (q (w 0x110c31f492f8036 0xf641f384071bfa 0x4ac320493787ca 0x35c1b7412b9bc2) (w 0x24a440b40d78b52 0x24fe65781fc9273 0x4524a0c5890dbd 0x3d607a8945802a)))) (q (q (q (w 0x3340658151001d 0x25362b18d00819b 0x19fc38780df0dc5 0x6ce0d98bd492a3) (w 0x19e22b8c5710c45 0x25665e2868b0906 0x1e042f98c590e89 0x12bc3b945f38e42)) (q (w 0x1d4c5c6877e895f 0xf6c2ad49658e3e 0x129e253873687b7 0x1bb24bac0dd150d) (w 0x1a2a2b6c6c50ada 0x16244ac497b8d0e 0x1c424acc6830d2a 0x110c390497d87b2))) (q (q (w 0x5c44a088da92ff 0x162434a48db8d62 0x3d408749418d06 0x25fe4bf870e81eb) (w 0x143e38f850f0ee1 0xdf621c837d0875 0x76626f81d909d1 0x102c20880a51611)) (q (w 0x54e1a38152814b 0x1e403b814b13b9 0x2626286831a9303 0x262e3c085030ee5) (w 0x263636285910db5 0x18da4c7cb910dbd 0x2baa4cac64f0b16 0x9bc37149998696)))))))) (q (q (q (q (q (q (q (w 0x268e1c786f084df 0x26ae30b858b0c59 0x26de32c858b0ce5 0x25524dfc48b1241) (w 0xe3623983d9071a 0x84e107821316a9 0x37824e0c5ed11ad 0x34024e4c685057a)) (q (w 0x91408549cd856e 0x39c0dd802b0542 0x27240948c310426 0xa866f086848427) (w 0xa2c5a342138426 0xaec5aa49c985c6 0x8544e089c90572 0x2732109c1290426))) (q (q (w 0x157468049c19b32 0xa2c171455d8b1a 0x1bc428086ee9393 0x33c12580c8939b) (w 0x864005820a8497 0x82e3f18d008017 0x12924e7cd630d99 0x37432b417382e6)) (q (w 0x25c402644a584ee 0x1296252862e93a3 0x4a430f844d1749 0x134e2c384d293af) (w 0x7d426985630c55 0x134e06e861513ae 0x134e26985d50c2d 0x17562c682290a65)))) (q (q (q (w 0x275e1dc841907f1 0xbe24edc43d0ed1 0x1e7a4f0cb310506 0x122c494479f8a22) (w 0x27960b887ee93c7 0x2eb24f3c2b91ad5 0x68419649ed8572 0x27be1a48b9c865b)) (q (w 0x88469b49f18612 0xca417c49f58a96 0x16242b04329973e 0x21be1b6886e93ef) (w 0x20c21e5c4050795 0xf434749fb83ca 0xd9408849ff8c4e 0x193a01cc03903c6))) (q (q (w 0x2de20f1c63f0b12 0x1541654a078692 0xbc65a80268597 0xbe0248979067a) (w 0x19aa505c99d0cd5 0x161c4074a0d8f42 0x2e240f3480f8b12 0x26dc33786610382)) (q (w 0x19ac33985850b12 0x1982508c6730b0e 0x12843074a138696 0x120e2818482942f) (w 0x752509ca130cd5 0x28660dd80ed0f52 0x16242c38a131421 0x3746a980669427))))) (q (q (q (q (w 0x196450c8654943f 0x199c0cb87e7059a 0x287a50cc0dd0cae 0x284e3398a191426) (w 0x284c339880f1421 0x1704102829e901f 0x11fc3fd857512aa 0x2674101818d097e)) (q (w 0xe2432c866312e6 0x218c1c1802101e6 0x196c32986650cce 0x284c32e83030ce2) (w 0x63633984ed101e 0x153c2f2815d050d 0x23841cd83970aa2 0x194421e820912e6))) (q (q (w 0x14c21c829f0c1e 0x63400d80550092 0x194c332867309da 0x197418186710cb6) (w 0x34020aec80f1426 0xbe43378b511c12 0xd942838ad913c2 0xa7c21e83d309d6)) (q (w 0x1544b3843909ca 0x19c4333801b003a 0x203c509865d0606 0x636339815d0cd6) (w 0x1fec25f834d08fd 0x141c33185e50a4a 0x7140ee8575053e 0x1394132865909d6)))) (q (q (q (w 0xe0c01080f30712 0x199c339818d10c6 0x19c432d86530cca 0x203c509865d0606) (w 0x1fd20aec15d0cd6 0x19ac3348317095a 0x141c28085030caa 0x29f20c6ca130cba)) (q (w 0x141c32880dd1aa6 0xc0c02a8053053e 0x5743308a130cba 0x37414e41c58ce6) (w 0x197a0eec6710faa 0x19a44bb820593ee 0xe1c17d867103ba 0x634102867083bb))) (q (q (w 0x198433981c5070e 0x284c181865d02ba 0x28425c8a0a840b 0x195410283090cd2) (w 0xe1c1c4818d03ba 0x198433981c50706 0x1974181867102ba 0xd2450640a19426)) (q (w 0xc0c32e880f0142 0x3746a940a19426 0x23ba050c66d0142 0x3740c1415d85f6) (w 0x98c270418d8326 0x327c2ee82a6838b 0x7761de84371132 0x21d2102c9f9122d)))))) (q (q (q (q (q (w 0x10dc21e809d0b5a 0x7c0918129068e 0xd5c1de80ef0876 0x15bc001856906f6) (w 0xfd444c426384aa 0x278c1bd429d916e 0xc5e12a87e50ad2 0xd362458921024d)) (q (w 0xc5c1a682610539 0x15a41bd87e50916 0xa7612a856f0006 0xdec24580ed14bd) (w 0xa7412a87e50ad2 0x1de4199840e853b 0x98c6c18563053a 0x354c18bc87504aa))) (q (q (w 0x49c07686f501c2 0x15bc00185c90e3e 0x9542b187670fca 0x50426e8874869b) (w 0x2741318d830ce2 0xc1b685630252 0x95418b82550ade 0x5062b186f5069a)) (q (w 0x12ac4508c671891 0x6ec2de43179652 0x18aa1abcb7b03aa 0xdd41c4839300ee) (w 0x1de16c82a7002e 0x16bc06a84c90336 0xa743bc8333013a 0xc1c17d82631b06)))) (q (q (q (w 0x1d9c08d8357116e 0xd3418b871f0282 0x9542b780030fca 0x1da1bac5630efe) (w 0x2c44258818f0326 0xccc2d7877f06ea 0x98c6c1829d0ef2 0x46c1ab88b705f6)) (q (w 0xc5c38f81410ece 0x15bc00187e5069a 0x365a03bc56304aa 0x360c3bc877f09de) (w 0x158c37a82551aa6 0x1dc5a0812301da 0x360a03bc29d04c6 0x18aa08dc2550b8a))) (q (q (w 0x21d46cb811b0292 0x1dfc13182550252 0x13446cb411b8ac6 0x25dc38f833304aa) (w 0x1dfc08d81230046 0x15bc00180770902 0x9541318d830fca 0x1de2b1829d0ef2)) (q (w 0x48208dc31d0c55 0x11403b4121813a 0x14c38f877f0236 0xa743bc80770076) (w 0x16bc34982631b06 0xbe203bc2550ac6 0x9543f2411b90f2 0x95608b80768283))))) (q (q (q (q (w 0x46a131c48b04c1 0x283c1dc83091262 0xa7624487e68237 0xc760fa899f085d) (w 0x2fb21a6cce508ed 0x52460588bd0942 0x108418e81290286 0xdd606e83030fce)) (q (w 0xdd21cbc13916e1 0x4ec239439b84c6 0x20bc04681010c2e 0x110c1cb863706ea) (w 0x1bcc37287e7032e 0xa9a080c3e5032e 0x294c64e82c7023a 0xe6c08081f5037a))) (q (q (w 0x4061ba80dd0fce 0x7d40a383970c89 0x1f9c0cb81010dda 0x1372080c44301ba) (w 0x7d40948149028e 0x1f9c06e830306da 0x51c46f8636823b 0x160a1cbc0dd0d8a)) (q (w 0x1bd43628c4104ee 0x2efc3d6439b832e 0x152c1cb839b08ef 0x1bcc3f380dd0dea) (w 0x7dc2fe439b832e 0xe6c1ba41f78076 0xc08e86ed04c6 0x4061ba81970202)))) (q (q (q (w 0x47432c81431971 0xdd43f381970202 0x4760df8a3c8203 0x128c1ba80dd177e) (w 0x8540ba42638202 0x24fc4f6848e8737 0x1440de89351092 0x4042518263193a)) (q (w 0x208a080c3750fce 0x7d4028893505aa 0x40437480dd0fce 0x1ba2080c375032e) (w 0x40437783031566 0x56c1cb4263832e 0x2f4c15681c705c6 0x12e426084d109aa))) (q (q (w 0x16dc2c482630dd2 0x1bd418183330fce 0x65c08086ef09da 0x854479861682b7) (w 0x1bbc1ba815b0406 0x65c37881970202 0x1bbc4f583a282b7 0xa3c1208c1b0de6)) (q (w 0x9c418186f10752 0x203400186c50c6e 0x4040cb86f50fce 0x56c06e8a2f06ea) (w 0x4044b9874c82b7 0xc0c1b6814910fa 0x1f9c06e815b03ea 0x22f40948203161a))))))) (q (q (q (w 0x7d418184210286 0x71e3f380dd02b6 0x135401d81a503f9 0xdd42db85890b76) (w 0x71c1b6814910fa 0x1f9c18184ed0666 0x71e06e815b03ea 0x19ac3a684130c49)) (q (w 0x50c45e8101038e 0x56c0fa81490842 0x18920e3c7e701ba 0x524080830309a6) (w 0x1f9c06e815b03ea 0x22f409483030942 0x3740ad81f50286 0xc0c50b84210fce))) (w 0x50c45e81490252 0x1f9c06e815b03ea 0x4060e3874f0842 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1842008533760098310),(1,1753174),(5,7822356348136871690385),(8,6457139636505010118798),(20,16241279009),(23,114363102503057),(28,507612242114560930430376452250),(38,1094496220117393614),(45,66498631664601462463430801),(49,549504031027347503),(51,549504033309188158),(54,8929282580404407361690),(56,7674638252319962136712),(59,7986405406),(63,2495026089444593126813109403934741),(64,8043483056850581823504),(68,990911227651121309),(77,36558171682005433899783182154179158156),(79,62871116281940435107168392),(80,1277980),(82,1393961290849851801629039834260460738577760290),(94,299617156988200271333158215727),(96,73146838206245638688153714),(102,65289373785574159936569492),(106,15637610633),(107,274852008567090856346597449757),(109,123615100291544634567647238),(110,183),(113,968376734893449369),(122,544759510679549847462653173908),(125,37887480728195765903539943364824760456),(128,8389353535),(137,4058639521273291857951),(140,8634058077193454338110),(141,601708682528739386011101020262),(142,1058472368484507790),(144,118208171557017),(149,711654513232322591),(150,86871888756769),(152,86871620321313),(160,15436013623),(169,1026941125456887965),(170,14905428604010761609222),(171,842269898684211353),(172,62264107392649688668102687),(173,102262970736703),(174,896264160105914399),(185,160631556181250642002593194041945920995400),(186,129204428857489),(187,6936682921528952782993),(189,8486520180888856084542),(192,1094495120404119727),(195,102816284008621),(197,129207784661167),(198,15436406921),(202,1089998118585032911),(203,516155),(211,963870386419859479),(212,3947959048583220944910),(213,1035949424760234190),(214,15436021871),(215,12550791341),(217,71032878224385271357874344),(220,8486484137796508008495),(226,129207784415402),(228,4501496479333822644269),(229,47757883046036669026656286),(230,56825306493165181198278796),(231,170161456540441796331366764112777616883778),(232,55616786528941771532173456),(234,1026923531458699423),(236,1058470170803470504),(238,73450582456316567190061210),(240,119859250684016),(241,119856968982552),(243,129208053096635),(245,62871558931738411075223692),(246,4058499894839557218318),(249,8486344547653435736183),(250,102816552321087),(251,574474000225434803038468046927),(258,8966113030801896980662),(261,963870384003596350),(265,6899870500373311791134),(271,14630740088),(273,12483256440),(274,8671005662968670707854),(277,8486430082507760713775),(280,15704481912),(283,8080583716078418067488),(285,4612235508163488981045),(286,1393962652643953763209982113036105497252003906),(287,15638003893),(291,8966135553749580988598),(292,8929070911222122463402),(293,7969808679346279465096),(296,16443408573),(298,10671284279),(304,15772434607),(306,1058459723429658766),(307,1053962722951905358),(308,8634112167672546246718),(309,8486430117692468551751),(310,126458200187035),(311,113262180917326),(313,123617129618052973334986786),(316,7600896314768699547663),(317,309521584070648515997811302488),(318,10671595665),(320,8486470663288825045145),(321,1058466323519627465),(322,968361341327909006),(323,508932599234945041),(330,8486430102296889712670),(331,8375573975480476172391),(332,127008761389254),(333,549471593488007194),(334,12214329398),(335,11677450286),(336,711654513232322590),(346,1035927977369919527),(347,10603716638),(355,125357010673832),(356,601708682971479263127449272524),(357,1035941726299537583),(359,4353683833213707083798),(360,4058495388490882342926),(365,8707854096425366560916),(367,8486434619096562925727),(374,14794739153262386675778),(382,20771479608897131179524977966769889294),(384,194620672491619),(385,639039),(390,1094503916833038551),(391,1058470167984726170),(395,8523413693780991590542),(396,1053968768856678506),(397,67078129041467),(398,100067236380735),(399,1094498968896454834),(404,8966176092744169758924),(405,564567458592767445992035500180),(406,15637545097),(410,1035927976296177703),(411,133054732345422),(412,69823878784447326914224270),(413,1058459725644292241),(422,102266796621887),(424,128655075237994),(426,70728875764892618084179994),(427,1026923531123024026),(431,66498484158208914712928410),(436,15705161839),(439,302090920856209824533436432410),(443,495439944778072078),(444,495439944778039310),(445,16241320050),(446,1089991520709853338),(454,1010196854678518973768973959200),(461,15772016785),(463,37178269378793632556113945),(466,1058460825223233706),(467,14027440272),(471,70730646787499302584705038),(474,16241836151),(479,121510397894811),(480,414381199000559647),(482,113812742340767),(483,12550774941),(485,4464643543925894299718),(486,111611168940177),(490,563014831990202430),(491,981897974974726225),(492,53332220182560),(493,16443449524),(494,941364485729689761),(497,117657945636953),(499,53332488618016),(500,508960090112598033),(501,531473140380483606),(502,531473140380385302),(503,531472590289027094),(516,1035947773277429850),(518,12550660253),(519,436899196600541213),(523,1094495670428688586),(527,53332488683600),(529,974944),(530,4501415426636164587551),(531,508960090112655377),(532,563016481593212990),(533,549499633517707319),(534,119303521927200),(535,100066296062006),(538,990912328639266973),(547,37783433386475137605541914),(548,4178562661588183828366884579508286),(551,8523422700980582056135),(555,544998784213147710),(556,563003285104230429),(558,73446855664506345412321311),(559,436896997308817433),(560,544988886527975456),(561,4612122917624390877215),(562,7489927596308643373082),(563,481935743771074586),(564,562999986703556637),(565,463918595744325646),(566,7342335614476781608985),(567,4501537040868869390367),(568,113810192195741),(569,53332488683552),(570,571996609764109536384212213782),(571,64986625812833088214081599),(572,563014831990071355),(573,64878367170607),(574,73448811145479500027363354),(577,549501283858890807),(578,194621209395299),(579,14832845001),(580,12215115830),(582,15705358563),(583,16242229475),(584,16242262243),(588,4280162589091381600311),(594,702645112874147868),(595,8634058124470977789978),(596,6161892629037869097010),(597,8523413693780991590574),(599,126456052023415),(602,98967925956720),(605,810742502201974899),(606,113811198828689),(609,13282196222757367775272),(610,69823436013043914066174088),(611,15638249672),(614,292188005373717411982427283473),(615,4612235490020875804698),(616,563012083009732682),(619,126458401571015),(620,6604465833934066016281),(625,119309226336310),(627,120407261962385),(634,129204361674911),(635,168800160858396484364908356664655144878146),(636,7895909108658951888924),(637,562999985160208413),(638,15906717868),(639,15906472108),(644,549489738181656602),(647,126457662603375),(650,4612167954171159003215),(652,562982392370028573),(654,4169428061659701960721),(655,810742502202245148),(656,64878568759355),(657,4169401060405050335257),(659,563014832191529022),(662,517946946456313882),(664,601708682639383818907426406574),(665,15704932475),(666,15436726383),(667,120409074057373),(668,36876591452328370083913778),(670,102816283861146),(678,126456051982448),(681,842274297200484505),(682,711654512695975969),(684,16443654356),(685,16443408564),(686,8929278040516399579198),(688,549505682375368766),(690,16242229367),(693,549495785227149374),(694,1035930181091385402),(696,1035927979517992976),(697,995409330659524750),(698,113811266068650),(699,129206509240495),(704,70728580626041370048946223),(710,16242262139),(711,517974436394754110),(713,3948013091778883608607),(718,481935193277063238),(719,4243142982560129671199),(725,129207784546474),(728,4390834055680904208416),(730,309521584070648515997811310680),(732,100067236323391),(735,927828391167139870),(736,15089887040847405711394),(737,126456051982432),(738,4612194978517701885969),(739,297135834677144667480610062360),(740,8523422700980246069390),(741,3187043),(742,113811198918822),(743,129207784521915),(744,1089982722804727988),(745,563003285641101341),(746,128655411290235),(747,534846318737317434148089176200),(749,563009333223710749),(750,16443482301),(751,4243021385370123362333),(752,914291202865094670),(753,14942313105852063088706),(755,4612167936026263920666),(756,15052993570294320398402),(757,436899747497443360),(758,103916399476766),(759,3948040130970779901969),(760,981888633891168346),(761,1053962173397565454),(762,414381198463688735),(764,941305654608658463),(767,1058448728514674830),(768,1058466873409659034),(769,133056746512539),(770,4612203964823819771933),(771,396364600662482975),(772,4464621029226963206169),(773,851274898848587872),(774,4464503913093844484121),(777,73145768033848694544138272),(781,8634112121488494018607),(784,65288783422205408773832849),(796,121502545084448),(798,8117288054694580748433),(827,96768163823662),(830,436899197539835933),(832,114905475416096),(835,463901001410535438),(836,4169459609948985540622),(844,562982942729912346),(845,73147686842055714153578574),(847,119303521828896),(850,114905475416152),(852,963884131993116827),(854,549504033309048879),(855,1089938187684266046),(856,126458467934310),(858,1058460275534569670),(860,133605898174575),(861,1058442131310518414),(862,1089972826193207410),(864,981870487184015392),(869,126458199982199),(872,1053959972763656298),(882,117660227149882),(902,549504031027224607),(913,4612194978517702271008),(914,7449870383),(915,213862125977699),(916,125357010518173),(917,68613144909146062205116446),(919,14362214489),(922,117656066662489),(931,102815746990234),(939,37887237359087562859652910133361606792),(948,508960090381090833),(964,1094495120471548102),(965,783705507583754289),(966,508960089509019718),(967,4464630033127280664598),(968,1035906536960811024),(969,52594102972934787371941902),(970,4612231017211802509372),(971,125359158403281),(972,113813011112078),(973,102816283877533),(974,15436464239),(975,4353895526037841174575),(976,549504033309417534),(977,126454038577241),(978,549504033309384766),(979,10201464921),(980,102816485294234),(981,1099011915513651410),(983,1026940026482163865),(984,544999334170386520),(985,436897547735531551),(986,549504032906395695),(987,1035907085978312785),(988,711647912471961630),(989,579412158749327772184790482958),(990,123314123386405015691821122),(991,8080642294215360282803),(992,1058466873409683663),(993,6715029217430328311825),(994,1044962121573064870),(995,8412692695292820635790),(996,1026937277300465809),(997,113812742430862),(998,1035945575932575886),(999,129206509420689),(1000,981870488190722141),(1001,8670739917045080899614),(1002,544997684231585830),(1003,1053968764830138430),(1004,120407194837134),(1005,15705358447),(1006,927828394320977935),(1007,549504033309384763),(1008,8486488680436449329271),(1009,14362787959),(1010,15436529783),(1011,1294399),(1012,517946396499173398),(1013,8412701700842472407194),(1014,819722209773486142),(1015,4169243410226689130510),(1016,508963937799503889),(1017,544988887400505376),(1018,129207784562863),(1019,15436046432),(1020,4353823459647710224415),(1022,73148646090720162507276350),(1023,118211527385238),(1024,563016481592983602),(1025,10603716663),(1026,544997684231733304),(1027,1058471271926030543),(1028,129758144102575),(1029,102266998014131),(1032,65289410557456870878118033),(1033,125356742115481),(1034,968361891486441614),(1035,1058448728514699406),(1036,932341340871843994),(1037,436896997979717657),(1038,436899746758787103),(1039,851272699154243614),(1040,14631256187),(1042,2535581007851665260734022372622370),(1043,1040449725382910154),(1044,1058470169796755610),(1045,100067236364351),(1046,986400482137440410),(1047,517963990832963606),(1048,1035923579995078718),(1049,62871706577752443885592712),(1050,129206173704365),(1051,1035914785915191329),(1052,542264285204920222572702072854),(1053,1067450430144184464),(1054,113261912449102),(1055,963870386419589150),(1056,133051108515864),(1057,117659958714422),(1058,128652525133840),(1059,113812004143263),(1060,125356406612143),(1061,1089990964510834750),(1062,932341891634380959),(1063,563016481593065532),(1064,963869287847886934),(1065,14315123807345938333762),(1066,98967590600828),(1067,4612194984014454841361),(1068,1089938187415642174),(1069,100066162303006),(1070,113260301770782),(1071,119857371389982),(1072,96218006151322),(1073,8412701699742960402574),(1074,16309330098),(1075,12617998514),(1076,508966138500882511),(1077,128658095792295),(1078,96217939001494),(1079,113807641722990),(1080,932347938948300959),(1081,103366643630221),(1082,12214788192),(1083,3800421136337515962385),(1085,129758144340138),(1086,13825605713),(1087,14832607381),(1088,13960339654),(1089,797205861105492048),(1090,8707894651362940936298),(1091,126456320450662),(1092,128653464559646),(1093,549504033107664927),(1094,1040432130981970062),(1095,1094487969752801310),(1096,391843957598208031),(1097,4169459582458443063313),(1098,113810125013137),(1099,1053968764226060393),(1100,1094498968359354550),(1101,1040418382992457758),(1102,1035927981598662798),(1103,116560246309013),(1104,968388282986971311),(1105,66196252509633430609363084),(1106,981870487116439579),(1107,8633724777281293246507),(1108,102816149790879),(1109,129207314825403),(1110,4058499894839288782862),(1111,15704383591),(1112,936862535235526801),(1113,977394931881607310),(1114,15704899695),(1115,1040455772025569454),(1116,819703515995095072),(1117,128654538301536),(1118,14631010397),(1119,129206173802669),(1120,15906513068),(1121,14295900304),(1122,544988887064903712),(1123,963836847220981792),(1124,995362044612632608),(1125,101717040799896),(1126,68915302635643861933957269),(1127,1089990967060856892),(1128,4464621029225822289967),(1129,792727553399988360),(1130,455616342022563348727372882056),(1131,103365435662481),(1132,8744783628215493673102),(1133,8486484158688973414439),(1134,436897546594680849),(1135,544999333096251417),(1136,4612235521361185693788),(1137,463901001343385614),(1138,103916399558776),(1139,113808983597127),(1140,8929070911222122463386),(1141,1089975026223218802),(1142,981902378725728346),(1143,391858252256043039),(1144,1040455773166624934),(1146,128657558560891),(1147,1040450275608436886),(1148,4612231017210325721117),(1149,120409073991837),(1150,465521978325794411181817249814),(1151,1053900593431257175),(1152,563012083009683516),(1153,70726772610909126762168349),(1154,128655075270710),(1155,6826015962937036996744),(1156,702614324535320603),(1157,4169428079254035619857),(1158,8412544056711290527897),(1159,64683139718089551261589536),(1160,113808983597131),(1161,990912328639144095),(1162,37783396506510983275405337),(1164,8634058096984797601823),(1165,1062978719844098255),(1166,981886981267898430),(1167,981897980947685454),(1168,15772434587),(1169,10671595662),(1170,981886981267898464),(1171,1058466322848465038),(1172,15772434575),(1173,12483256416),(1174,1089968428347703312),(1175,1026941125591105679),(1176,125908511481958),(1177,1035946125889749142),(1179,8043465016612877893664),(1180,1058470169796796585),(1181,36876591447815424003498039),(1182,537328847096122237376208683148),(1184,119857371635742),(1185,120410617757855),(1186,8117414157133615947924),(1187,4353683833214512390169),(1188,4464643520833666670617),(1189,1089973926376104090),(1190,549505682375163959),(1191,96218677321870),(1192,8043708259925788049435),(1193,102816082567322),(1194,123315045737123898500644930),(1195,1089970077414260850),(1196,8486484158691322740766),(1197,4612194978516896579613),(1198,129207784661199),(1199,837768498281513018),(1200,986391134678106271),(1201,981886985562701887),(1202,113257751445536),(1203,1058466323049865370),(1204,1040418383730794526),(1205,1040449725315416223),(1206,1103448437078949944),(1207,119310837670039),(1208,1094495120404332698),(1209,563012083009585200),(1210,12483543103),(1211,1040449725315760270),(1212,13960339611),(1213,69519064046692840702722062),(1214,927789907119292448),(1215,981897974974750798),(1216,515043206896254627164032450700),(1217,111612242813070),(1218,37783433413511580656353362),(1219,120410617782426),(1220,549504032906371119),(1221,15436054639),(1222,1089973376619864118),(1223,102266796204086),(1224,14765744338),(1225,133605428519127),(1226,102264782938136),(1227,8633724806971932811345),(1228,1094503916765896861),(1229,129204361674894),(1232,932356186829086879),(1233,837722862441324602),(1234,129207784399023),(1235,779210707002671252),(1236,87971601793169),(1237,102264246067216),(1238,1058466322915647630),(1239,1094477526070542490),(1240,102815948423322),(1241,1103450636370542652),(1242,120410617757883),(1243,102265051373596),(1244,111613048217770),(1245,15705260155),(1246,96768768688283),(1247,133606435250331),(1248,1053929182143037470),(1249,113812742299790),(1250,1094495120471548054),(1251,133605831188693),(1252,846776247560437913),(1253,1058466322915647686),(1254,128655343607866),(1255,8043618185727237677083),(1256,8966113033551817031834),(1257,16242131067),(1258,133056142303399),(1259,1094492921246458006),(1260,127007620407462),(1261,995357646565670929),(1262,109412682498185),(1263,8043428996612623147089),(1266,34155954712645875041427470),(1267,133603213615258),(1268,4464643547774855872537),(1270,133603213615274),(1271,129206509420719),(1272,1058472920455176367),(1273,4353683833214512390166),(1274,309521584070639497802768932919),(1275,4612231014461546881086),(1276,103916332564659),(1277,1035894992423862319),(1278,968387730009694353),(1279,711647913478316047),(1280,7896026206651471315096),(1281,986376289995956366),(1282,101716369547318),(1283,129758144356527),(1284,133053592027315),(1287,1040450275608510671),(1290,1089973926376063130),(1293,1035947773545898086),(1294,15435948128),(1296,129205234262173),(1301,129205167038618),(1306,544997684231815238),(1308,113810125045910),(1309,10738720918),(1310,1035927981598785678),(1311,113813011087519),(1312,963869287847886937),(1313,119854821285981),(1315,1089973375009251358),(1316,133053390217312),(1319,128655343706208),(1320,1040432681274695830),(1321,1058472918575866025),(1323,544999332425162777),(1328,4353895520541424107599),(1331,8560329705974331457736),(1333,133605831114962),(1334,8966176092744169717970),(1338,950307905725718559),(1340,1094504467595583690),(1343,4612217503662664507423),(1346,4612194985665400414285),(1347,102266796490815),(1348,563003285842886688),(1349,8080642289268698595479),(1357,129206576603281),(1359,563014831990071358),(1360,4612167953620597465117),(1365,1040450275608486038),(1369,4612194984016132972623),(1370,7674566196924947480712),(1371,129207784677578),(1372,133601266884638),(1373,1058470171944542412),(1376,914292853273387078),(1377,129207382007995),(1379,113811198918825),(1384,563003285842821152),(1388,563016481593196636),(1390,133055739748507),(1391,8929206035155875692742),(1393,1026924630433398941),(1394,129207382007965),(1396,8929264583050610270409),(1400,1067478470241165512),(1403,842274297200484497),(1404,4464621029226963197977),(1405,7785075503138941591602),(1407,534854176828936409132123234440),(1411,1026942225773822109),(1414,508960090381475872),(1416,8560329705972183711912),(1417,927841585306673206),(1423,4612231017210728341529),(1425,53199119357155448965939336),(1427,1058458625931321514),(1428,1044962122311327951),(1429,932333094467485841),(1430,124807925784691),(1431,98967590600824),(1435,6161743979463571816470),(1436,103366643761295),(1438,1040449725382910150),(1439,127008023118031),(1442,8412701696994047139994),(1443,465521978694990563564387024926),(1444,7342335626572550955106),(1445,1058472920455176334),(1446,1026942225639629000),(1449,972895731106570441),(1450,810742502202261534),(1451,4353949547791886106646),(1453,8375353294700285845542),(1455,586853402463107160786244788366),(1460,6715425585332479049791),(1461,1049400842966925360),(1465,6715051742027816812576),(1466,8043600124601765904416),(1471,102265185591326),(1473,1058448728716075162),(1474,119854217388122),(1475,6715330998190666883126),(1476,1094503917571096746),(1478,508960090113040416),(1482,819754099772031030),(1484,12214255646),(1486,113813011087535),(1488,129206576603334),(1489,113261912383542),(1491,4612185971318447603792),(1492,1058449279075868826),(1493,1040455773099507878),(1495,62871485144761566481203340),(1496,851280396406726710),(1499,1040428282691272873),(1500,702645112270495777),(1501,8412710711340798935190),(1505,11812593830),(1510,1058472370632253582),(1512,133605830893746),(1519,5829734140473732726814),(1520,1094503917571063974),(1521,1094503917638443174),(1522,8375664084311025746090),(1524,121510666354899),(1525,113256207884305),(1526,819750799357239312),(1527,87421577068602),(1528,16242221173),(1533,6863008549519725232191),(1536,124806650757288),(1539,986391685037899935),(1541,100067235856447),(1543,119857237205085),(1550,100067235987519),(1551,126457662529583),(1553,133605361377451),(1554,4612194978515822813201),(1556,7969961829223346978968),(1558,508963937866612783),(1562,36876591447815424607707186),(1563,990912328639144093),(1564,15638143144),(1565,981871586695684126),(1566,8523233530552564129959),(1568,819743103312715800),(1571,1040455772025569327),(1575,10201276503),(1576,4501537040870077489214),(1577,5829855740962542395422),(1578,14362542169),(1579,133049028092016),(1581,1058472916629209118),(1584,114910240571529),(1585,1058445978594369566),(1588,35667112144808293027143702),(1589,8634098642579275219111),(1590,819754100107386934),(1594,65288783476248604570755208),(1595,1053962166686457949),(1597,86871888592929),(1598,133605830852786),(1601,8670996655768945770638),(1608,4612231017210392829981),(1609,129204428857486),(1610,129204428857503),(1612,1058449279075877039),(1613,111612242813098),(1615,1099011914909573335),(1616,1035941172315086919),(1617,5571448188348534546502),(1618,4243161012903638130719),(1619,11812593819),(1622,1026919682832416934),(1626,13960339627),(1628,96218006151325),(1629,96768768606367),(1632,127005338452137),(1633,15369650290),(1636,120410617364623),(1637,810742502202212376),(1638,1053941280395296874),(1642,8486430115490425069607),(1644,128658296397871),(1647,4058499894839288782865),(1648,13825335343),(1651,35667112144807742734065689),(1653,128655343706227),(1657,702645114417979425),(1659,98967590600800),(1660,1035926881885814886),(1661,33249260316405857410867214),(1664,67078129041470),(1665,8966144560948835467414),(1669,15704481888),(1670,14630740064),(1673,299617156619161784526542594073),(1676,16443654361),(1677,539805937133561809179447034001),(1681,128656685785135),(1692,122408351372412926619615298),(1693,1058470169864003759),(1694,788217906391654545),(1695,711631420401696798),(1696,114363102445713),(1703,1040455770481934478),(1704,66528373153880),(1707,66497856833787026402918545),(1708,53198971783200660266270860),(1710,133605897912431),(1712,12483256432),(1715,55616823422429918951276689),(1716,15704481904),(1718,14630740080),(1720,63173938086708093874684044),(1722,101166680875153),(1724,126456051982451),(1725,6862891410292029530143),(1728,36574359938868021761269782),(1729,119858982215770),(1731,1053944577990287390),(1734,1040455770951762088),(1736,128655343706218),(1737,12483256427),(1739,12214829175),(1740,128653464657950),(1743,99517682008208),(1744,4612194984015663063088),(1750,981886983952359454),(1751,837768498281513083),(1752,16241352763),(1754,16241868923),(1756,7600770206280807202849),(1757,102266796171322),(1758,119856432111632),(1767,86868868063262),(1771,981886983549706264),(1772,12214788208),(1773,1035927980054863896),(1774,981886985562972214),(1776,711654513232846881),(1778,927825092632322126),(1780,981883686357368922),(1781,837753100084912186),(1783,810742502202146832),(1803,121510666338513),(1804,15704998011),(1808,4612194984014521950225),(1810,1058460824954568874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3c320860d0ea5 0x98e13b84d8838f 0x274a16ac0670ef9 0x6f4153833381e6) (w 0x2754237869a86eb 0x266c34887e71182 0x3b400d80230c06 0x294c47582a706ea)) (q (w 0x6f43be837b035e 0x1afa1bac9a5091e 0x37436d82cd1296 0x1e121cbc1970de6) (w 0x200c07887410202 0x1bcc1cb80dd0db6 0xe8e3578397832e 0x16344e980f100d9))) (q (q (w 0x141c1d143a981ba 0xea4209c6bf0efa 0x251c13b87828753 0x1c72210c6db06f6) (w 0x7b401d80431906 0x16344e98a15034a 0x7b606e87630b52 0xea4348821d0841)) (q (w 0xa1c3be442181ba 0x5443148a15034a 0x3402237c69101ba 0x80c3be850703da) (w 0x1084325846f05c6 0x1a4435f839706f6 0x8bc1208a090752 0xccc20941ed81ba)))) (q (q (q (w 0xccc68041ed83da 0xe5c1bd877d0a0e 0x3ac283884a8667 0xe5c1bd82a50efa) (w 0x104e0f686bf057a 0xffc31480830c41 0xb64169828701f2 0x11342e982ad11d6)) (q (w 0x1df43c282a5034a 0xccc01482ab0ea2 0x7b435f84130cde 0x18a400388d28107) (w 0xb6416b81a5050e 0xa94155877d11d6 0x7b435f808301a6 0x20c1d486908107))) (q (q (w 0xe641ca807e8107 0x11cc1ec80ad079e 0x1d4413b841511be 0x34043c18277128e) (w 0xdec3b08707011e 0x192c06e86db072e 0x174c3c2407f8a0e 0x1d4420a879b0cde)) (q (w 0x1a4432581ed0f06 0x1df435f808300fe 0x36d4356407f8052 0xe5c1bd807f0efa) (w 0x52c04d407f8d7e 0x26e2f0843a8107 0xddc19886390865 0x10144f88730815b))))) (q (q (q (q (w 0x3cc5d440f980fe 0x1fc09f8cb883db 0x3b43b18356827f 0x37450a428780fe) (w 0xcce03f82d98376 0x11145ce80d70e39 0x17fc3378d0113aa 0x6c07389d30e82)) (q (w 0xccc490802301e6 0xa403f839706f6 0x1df206bc2870d22 0x2daa199c7770a02) (w 0x2284594877d0712 0x80c24880a90596 0x1fc0dd85750666 0x1ff406e80d7050e))) (q (q (w 0x35c2c6839706f6 0x1e843be40d78ea2 0x1ddc2c6839706f6 0xdec6d88d0086af) (w 0x35c1bbc6f3072e 0x28f206bc71d0a0a 0x1440df80d71696 0x35e03f80a3014e)) (q (w 0x1c741d4c5050ef9 0x3646418740879f 0x49206cc76301a6 0xdec16a40d781ae) (w 0xb562c5871d072e 0x10f42218ae50e81 0x1ddc30983e70827 0x24b43be839d12e6)))) (q (q (q (w 0x10863a8807f0406 0x75c0ce86bd13b9 0x1ec17181fd070a 0x18a40a7804f00f2) (w 0xf9c03f8389073a 0x1a6415682b30cde 0x53e16a84210ea2 0x3a429386010eed)) (q (w 0x1134221866f0e82 0xe5c1bd814f087a 0x1e143be82d50ea2 0x294414480c0829f) (w 0x24404c864b0db6 0x18a2048c07f011a 0xe3c1ce871d1162 0x1fa060c38900fe))) (q (q (w 0x5f40f3419d86ea 0x7ec5c18243045e 0xddc64c81bd137a 0x1fc1d1858d13a6) (w 0xae4108895683af 0x7b40eb81db00fe 0xe8c4e9858d00fe 0x13a20ebc3a31b6a)) (q (w 0x1d020f6c9a113aa 0x7b41988345081e 0xf3c03f80570402 0x90e0eb833303ae) (w 0x3740a180d70ef9 0x4fc1ab807f00ae 0x53c0d282430cde 0x35e0eb83cf0052)))))) (q (q (q (q (q (w 0x19ba09fc3a903ad 0x4fc38e80d90286 0x34c1ab80510246 0x1fc14386f301ae) (w 0x3660d2814e81af 0x7f209fcca700fd 0x366014807f01b2 0x13c31485c50f09)) (q (w 0xa403f80df01b2 0x3663be80d70d22 0x13c21c89db0c51 0x1fc3b18c83068a) (w 0x674379414f8052 0x1df40a7874101b2 0x4fc0eb83cf06ae 0x4fe01483d881b3))) (q (q (w 0x1cc4107809107d9 0xe7417d83090c52 0x1fc1bd813f0182 0x1c7406c80d70d22) (w 0x1df4281876f0a0a 0xe6411e407f83ae 0x1d843838517072a 0x1fc07c87850b52)) (q (w 0x140c3b785050e3a 0x19ba03fc1d70efa 0xa440e844d0826 0x1fc3c280d70d22) (w 0xf62014c1d70666 0x1d4203fc3ed11ce 0x12dc0fb40298052 0x3402048c3930fe2)))) (q (q (q (w 0x18fc327810103c6 0x35e2ae80288183 0x3661ef83d30a89 0x340207cc59d0c8d) (w 0x2654680413f8ad2 0x6765f08028829f 0x75e21f844110a5 0x2eea0fbcc411a01)) (q (w 0x37432183bd0146 0xa0c628863a841f 0x90e57d8c28847b 0x8f401486370442) (w 0x19342b18643160e 0x90a141c6410c6a 0xa0c07582a5043a 0x152c4708647047a))) (q (q (w 0x310410780291082 0x1924320864f04fa 0x37431a864d0ac6 0x11443218b07087a) (w 0x193c6208428841f 0x8f601480dd0252 0x18ec027834512ed 0x141431986470c8a)) (q (w 0x90e28385010a06 0x8f41de8c37029d 0x18d43268563041e 0x192412180dd1882) (w 0x90c680414f8252 0x265432685630c92 0x310431a814f057a 0x4fa0a7c12901ba))))) (q (q (q (q (w 0x25c428980291082 0x218400f863b0c66 0x4c43ec80e500a6 0x3746208635029e) (w 0x139c679414f8252 0x4a40a78de1041f 0x30b4324414f8c82 0xe2410182150c66)) (q (w 0x12dc06a807500e6 0xe241d280f881ab 0x12cc17d8307175e 0x31044bb8b370c76) (w 0x18d401482210ad2 0x119c32340f981ba 0x3e4247817a847b 0x23401083cd1882))) (q (q (w 0x3540768637024a 0x37431a80290ad2 0x3560228123002a 0x3e606e8ddb03ed) (w 0x3e42888a3d0c65 0x48c01080dd0c8a 0x2e2411e863a81f3 0x111406a80f912ee)) (q (w 0x34c1e686410c7e 0x48c0768dd70042 0x4a43178de1008a 0x18fa06ac14f0c82) (w 0x19342b1814f0a42 0xa207cc0dd0c6a 0xfc38f417b88ba 0x1f0c364403f8c56)))) (q (q (q (w 0x4d43a941f78c2a 0x1c4211ec6930c56 0x1acc3a5861f10ee 0x69447e424390fa) (w 0xa0e0b8851105a2 0x11ca0e3c335038d 0x1e4a040c4270102 0xa1e19a861f007a)) (q (w 0x1e043b9820919f5 0x151c0144289807a 0xb56077886085a3 0xa8c10e8b370b99) (w 0x37436e8a5311ca 0x1de4293877e8667 0x15bc3c3833306af 0x2e72199c0dd0dba))) (q (q (w 0xd5a1bac3090046 0x1f8c1998787037a 0x200c06e83750006 0x1d4a199c0dd0dba) (w 0xcca1abc671025e 0x1aa439986dd0132 0xcce07683750d26 0xcce19980dd0595)) (q (w 0xa9c59781db0ae9 0xcce1998ac70f52 0xdd64d7888d0ac9 0x22341da8b891231) (w 0x3cc00d83330e3e 0x3b4349802301ce 0xddc06e87e486ef 0x80c048877e86ef))))))) (q (q (q (q (q (q (w 0x5f40fd80470c56 0x16bc199871f06ea 0xb5c0fd409186ee 0x604404891886eb) (w 0x2cbc0ed82bf03be 0x76c0bc837483b7 0x1f8c03b87a9054e 0x1c7c04886dd076a)) (q (w 0x1f92048c3770666 0x2461bb809103e6 0x76e3b387a91959 0x24cc29f89390231) (w 0xccc2878091011a 0x97c04c873312e2 0x1a4c155821d0122 0x1d9c3d481d51006))) (q (q (w 0x7f400f816d0dba 0x76c4d78183031e 0x161c327409185b2 0x161c38c41198c8e) (w 0x161c3b541d58e42 0x76e0ea82ff1942 0x65c4b1815b0ded 0x77e23586b082b7)) (q (w 0x1e0439f84690cd9 0x318463a41f38d1e 0x225c3ba42bf82c2 0x29b42ab87aa85b3) (w 0xd1c583843485ff 0xdd62c487208667 0xa21bbcc530d25 0x89c014437b877a)))) (q (q (q (w 0x8a61148028844f 0xa21c9c5430051 0x151401443958a82 0xe8e2458028872f) (w 0x12421d2c52f0ab1 0x14fc01443a98a5e 0x8be297822e877b 0xa21e1c52f0785)) (q (w 0xeec01443b98772 0x8ce29782328777 0x123a1e6c9710051 0x29ac01443cf8a5e) (w 0x104e2978ade881f 0xa2210c9c70051 0x14bc574443594f2 0x11063c48028887f))) (q (q (w 0x2852123c2470051 0x14bc4a5445d8a5e 0x11a62978adc88cf 0xa2235c52f11d1) (w 0x31f4014446f97a2 0x122e64f802888ff 0x315a247c52f17e1 0x226401444918a5e)) (q (w 0x12c661180288943 0xa2259c9c50051 0xc7c01444bf9a06 0x11f623e8028863f) (w 0xa2260cb890051 0x2ae401444c9911e 0x13566ae802889a7 0x233a0cac52f0329))))) (q (q (q (q (w 0x14bc6da44d98a5e 0x13862978a4889bb 0xa2274c52f148d 0x14bc1da41818302) (w 0x1360268028876b 0xa220bc4170051 0x14bc19b42c98592 0x9262978248866f)) (q (w 0xa2277c52f0ba1 0x14c4014450f97c6 0x1b6297806c8a2f 0x3462298c52f10b1) (w 0x14bc4e9453f8a5e 0x150e297858c8a83 0xdf22a2c8650051 0xc34014437d8a5e))) (q (q (w 0x151e4e88028861b 0xa22a8c52f1319 0x264c01445579332 0x15764f380288ab3) (w 0xa22b2c9ed0051 0x26fc01443298652 0x81610280288b07 0xa208dc11b0051)) (q (w 0x14bc425458d93ae 0x7760ee80288b3b 0x35a0f6c52f03d9 0x36401440d78a5e) (w 0x14be35c802881b3 0x2492014c2ff0051 0x340217fc74f0a0a 0x4043aa45ad8fca)))) (q (q (q (w 0x14d468041018e6e 0x254c43045bb8fca 0x17161b48d008b7b 0x34022dec0ed0b79) (w 0xe8c13045d19af2 0x476028811c8bc3 0x21322f2c52d0b05 0x17f602b8977004a)) (q (w 0x180639b84050e85 0xa7a301c3b51a01 0x1cf22dbc5b70a1a 0x4bc3464613970a) (w 0x22d468046218cd6 0x18e621486de8c53 0x1b3a321c1390ba5 0x138c31c464b88e6))) (q (q (w 0xc6a14ec6dd053a 0x15463628551076a 0x1b7a31cc44d1921 0x138c30146538b0a) (w 0x2e62329c653085e 0x4d45cc46558266 0x3774680465b8d9e 0x1b3c09786788cbf)) (q (w 0xcaa332c6570912 0x2ad2333c2f507c2 0x1992337c6650252 0xb0463646918056) (w 0x1b4c068879700b6 0x31b202dc6650252 0x1a44039805b010a 0x16e33281290cde)))))) (q (q (q (q (q (w 0x2a7c36b84c10fc9 0x1b342218901109e 0x1b7400e801f0872 0xb8c156810701fa) (w 0x1f2436486d90a0a 0x1a436f842f010e 0x4a433286cf00b6 0x6c3ab40698da6)) (q (w 0x4a4369869100d2 0x151a034c05b0cca 0x6c054810d0ca6 0x1140158049003e) (w 0x199409480d1018e 0x31b403e405b80b6 0x21403481290056 0x45202dc66500b6))) (q (q (w 0xa346368bb101f6 0x199409486d30516 0x3402034c0c30176 0xd403440fb931e) (w 0x1a602d8665140a 0x2ec4039801b0215 0x4a4145828d18da 0x1a4402d80b30cca)) (q (w 0x1ffc2b080028cdf 0xa9c01c898f05f2 0x1b64282801d0036 0x1f403987c90d92) (w 0x281463686dd1762 0x3241258087051a 0x16c03486910cde 0x1994094842f0da6)))) (q (q (q (w 0xbe400e803880b7 0x4a4369810b010e 0xe63328bb10cca 0x2e5404282c10399) (w 0x2400d86650072 0x16c0308065000e 0x1c5d886648073 0x2c40bb406180b6)) (q (w 0x199409480e1023e 0x1a6030803900b6 0x2a428384570099 0x42c35386d912f2) (w 0xb8c037806b042a 0x1b7421780b70162 0x1b34030812900d2 0x243698665160e))) (q (q (w 0x210c20f406980b6 0x85c03c83f90712 0x194c23480cb140a 0x1a421e86cf0072) (w 0x4a403086650216 0xe5c073880a823f 0x1e41b082f907be 0x4a43698a05042e)) (q (w 0x199c20e41778cca 0x1b4c1df8177019a 0x33609486650216 0xbe43e4835b0705) (w 0x47c066804d0b1a 0x2c1c0308039000e 0x16c00486d30cca 0x2814195400980d2))))) (q (q (q (q (w 0x1b4c0048037006a 0x2603486650252 0x21405f8c6d05c5 0xb8a01cc6650252) (w 0x45401a806b140a 0x16c03080390012 0x1852004c6650252 0x1b3a004c0090cb6)) (q (w 0x2600486350caa 0x13201cc33f082d 0x269202dc7e3076a 0x166468040618746) (w 0x1ae069852c80d3 0x1cda066c1b10ae9 0x13cc2d2411f9212 0xcae22788b682ef))) (q (q (w 0x185a19fc5071115 0x4ec30b43bf8636 0x4ec312442f8cb2 0x3384680444f8cd6) (w 0x58464a817e88d3 0x1636234829e89e7 0x1666330812f0e6d 0x1ab219fc569067d)) (q (w 0x91a32ac5910ad2 0x12c40ee465981e6 0x2432541dd8cb2 0x192e2ac843d07fe) (w 0x3bc1c4881d0cf1 0x1234367896712f2 0x7741bd8009141e 0x19663258559087a)))) (q (q (q (w 0x139427585db0dbd 0x155c25886c50cae 0x156421e84311156 0xd2c1e6443186f6) (w 0x10f42d144318862 0x2c1c32b82b3120a 0x77424683070dbe 0x1564369864b0882)) (q (w 0x19e45c384728aaf 0x15241cb821d0a32 0xdec00486c50aae 0x2c1c32b84b3087a) (w 0x123418386df0d9e 0x1b4c325844103ba 0x1a9a2abc4310ab2 0xcc400f81130402))) (q (q (w 0x122433c89b50962 0x123428584ad0aae 0x7741bd84310dae 0x1b24325844105f6) (w 0x65c07d41138cb2 0x12ac6bc40fb8d8a 0x10c62de87e683bb 0xa940878245045d)) (q (w 0x142e28286f0854b 0x299a17fc2ff0e21 0x295a179c2f3093a 0x19c37845578a96) (w 0x22e436445db8dc6 0x1b3a32cc0090c97 0x210c32c465b96e6 0x19965c686488cb3)))))))) (q (q (q (q (q (q (q (w 0xbca337c0ed08cd 0x290c3a946918936 0x353c02b8baa8d33 0x19bc0be88708d37) (w 0x19be0a3886082fb 0x294c0bc83a90d35 0x5ac60082f28d37 0x5f615c817d0d36)) (q (w 0x92606e824905c5 0x14b2179cb8d0605 0x126c48d469b81be 0x298467c46a7893e) (w 0x5a411685448d53 0x2c442888cf88d5f 0x58c24d8169053e 0x127606e849d02ce))) (q (q (w 0x126c24e85011109 0x12763af8d01093e 0x290438a86910d51 0xeb43df86a710a2) (w 0x151466187390eb6 0x127425d85890b0e 0x59c0b1885501ba 0x16f435b449d82d2)) (q (w 0x3743698b69059a 0x127e0b4816702c6 0x37436985630ecd 0x12ec24f849c8977) (w 0x12ec2938854893b 0x5a40b38bfb0ebe 0x127e06e849d02c6 0x2b642be82750149)))) (q (q (q (w 0x1a7449884b90f62 0x1d7c25d86d30dfe 0x1274357848f0ece 0x2aec39c844301ba) (w 0x126c17b849f0eb6 0x5a40b3816310aa 0x29429c8850814b 0xbdc24d8abb0e72)) (q (w 0x5a40b38daf0976 0x1bac369822102c6 0x1abc247849f0eb6 0x1c52052c0dd093a) (w 0x2fec6d780a500ce 0x5a43af84bb093a 0x1d2406e816702c6 0x2943e48d40814b))) (q (q (w 0x1243e4838082c7 0x5a61a48cd882cf 0x43217bc61b053d 0x59a247c0190046) (w 0x52c31e4167814a 0x161c144862c8297 0x1cd43c34289920a 0x12766858d008937)) (q (w 0x340224fca4f1a01 0x5c444944bb9ad2 0x1dd436b86250ed6 0x1cfc281873a8a73) (w 0x186e06e80a88a8b 0xaa645f82a91239 0xad645685290569 0x2794347463d8076))))) (q (q (q (q (w 0xc0c31e86790d16 0x68a31ec03b06da 0x5ac31e82031026 0xd8c17c83250552) (w 0xa7c0c2838909d6 0xdfc27283bd09aa 0x24a402a801b003a 0xdb418187e50692)) (q (w 0x22da154c0a50772 0x13921b1c9f10746 0x741a4832715e2 0xee415480a51102) (w 0x37430d83f506c6 0x74712837e8553 0xfd415481650692 0xd241c342a98c36))) (q (q (w 0x28c30d83f50552 0x53408642a981ba 0xf9c1e086e8821b 0x104c4618ba086c7) (w 0x186c1f883f50552 0x19ec09986368553 0x1a0c099863e89d7 0xfd43e782a88c7b)) (q (w 0x57c46042a98c36 0xf3c27289d902fe 0x201c4f7801d125e 0x2944e58927068a) (w 0xfd406e82a906f6 0x77468042a98c36 0xdb41818b9d116a 0xea42a183f501ba)))) (q (q (q (w 0x776154861b06f6 0xd161b683030fad 0x34020eec34703b9 0x22241b6830300ee) (w 0x37433c81dd1376 0x12ac0c246918552 0x1a7410a85748d3b 0x230c0248387004a)) (q (w 0xaa41d480dd1102 0x186c1f883f50826 0x1f2c100469d83ba 0xdb418182f700aa) (w 0x35e40ee83f51376 0xea430d869d11e2 0x1d1a17bc0dd0552 0x22d434ec0550f96))) (q (q (w 0x39c34e46a781ce 0x12ac1de853c8d3b 0xfd417b80e70d3a 0xad234ec0dd0c36) (w 0x337c2768335073a 0xa7c104803d095e 0x15c4165854d0632 0x52c353886f0d3a)) (q (w 0x26ec1b6830301ce 0xfd434882a903ba 0x52e06e80a30c36 0x22b445e87690669) (w 0x15c42a6803d0412 0xc0c165829f1a02 0xaaa15ac7db06da 0xc945948319877a)))))) (q (q (q (q (q (w 0x128c1c3811b004a 0xc64255411b967a 0x46e08d8055003a 0xad408d801b1385) (w 0x26ec1f8814b02c6 0xee434882a903ba 0x37430d83f505ee 0x22c12788668237)) (q (w 0x442045c3b9113e 0x39c15e814b90e6 0xbdc08d80af0116 0x22e06e80a30c36) (w 0x39c1c080250e8d 0x1d1a057c3b91c2e 0x2be07380af003a 0x115419e836106fd))) (q (q (w 0xee40ee808b015e 0x22e30d83f505ee 0x2be2b683c10811 0xe241b183e70e6d) (w 0x2be1d680af167a 0x46e06e81dd1b05 0x82414d82570c29 0x58e2d7852b114e)) (q (w 0x1b643ba82570b25 0x5b43e284b702c6 0xc0c4bb803b0f76 0x12bc06f85af06da) (w 0x2e7414f85810886 0xdb418184250662 0x1ba422186f682c7 0x58c1988166849f)))) (q (q (q (w 0xeb408d824f084a 0x22c05783b91376 0xaa40ee869105ee 0x46e06e861b07ea) (w 0x5043678443095d 0x46c1c48b3f0812 0x774348808b015e 0x2be06e861b07ea)) (q (w 0xdb41818b3f0fad 0x184c21289cc8237 0xc0c5ce83311a02 0x18a44dd83ad06da) (w 0xdb4181808b015e 0x1a4415481dd1376 0x1892045c61b07ea 0x21442440af8f6a))) (q (q (w 0x2e743e5848f0aea 0x4b431480a500aa 0x26ec1b683030f92 0xbdc1dc82a903ba) (w 0x4a4051861b07ea 0x58e05280dd0116 0xcf400c81eb05f1 0x46a0b3c04902ce)) (q (w 0xaa40ee89bb02c6 0xcf4229411b8c36 0x58c5ce862882c7 0x26ec1b683030236) (w 0xbdc1dc82a903ba 0x59a08dc61b07ea 0x8f20b1c0a50f92 0x240b1811b0ac6))))) (q (q (q (q (w 0x374051808b0252 0x186c17b83b907ea 0x1bb424186f08117 0x29c1fa83c48237) (w 0xa7c0b48d0082cf 0x7ae06e80a683bb 0xc942fe83dd10c1 0x3402127cb290956)) (q (w 0x93c170884d09aa 0x940918345167e 0xc0c0298023067a 0x104c4dd80dd06da) (w 0x7ac1a383f107ea 0x1dc244424f8116 0x22c06e8117049e 0x14c06e8316849f))) (q (q (w 0x28f40ee42578116 0x14c01283b504ae 0x26ec12783b90752 0x3741b68303068e) (w 0x7761a481eb0116 0x8c02981470245 0x1b2a0eec08b03ba 0x77443141eb8fc2)) (q (w 0x93e0458053014a 0xbec1fa83ef0005 0x93a12bc3ad011a 0xe0a127c08b01de) (w 0x1b7c22180530d02 0x95c476856f0d9e 0x37404583f50006 0x77451f824f03ba)))) (q (q (q (w 0x3740b341dd8116 0x59e04581dd0252 0x15bc12b81290789 0x22c0b3809d0006) (w 0x22e06e81dd0012 0x11ac11782bf1969 0x28c0a68867054e 0x248a04ec2bd01ce)) (q (w 0x15041a2416780a6 0x7760458a0f1af2 0x2f0c03981931219 0x204c00b814d042a) (w 0x12820d8c0a50362 0x28f40df848d03ba 0x22c06e8a0f0596 0x10643e341dd80aa))) (q (q (w 0x772127c0a507e6 0x28f401287990666 0x37402a824f141e 0x10ea0eec0a50116) (w 0x2d4a12bc34701d2 0x22c1fb42a98116 0x434102810a856b 0x174215fc14d01ba)) (q (w 0xcfc3b642f78a82 0xc5e2a0868b0daa 0x88437887d50de9 0x1b1218cc17104be) (w 0xc5c18c86cd0a42 0x73218bc0dd1af2 0xb8c01582a7119a 0x27407388d708d6))))))) (q (q (q (q (q (q (w 0x5340468317057a 0xbec1b68303053e 0x95c50781dd0f3a 0x37405480a30116) (w 0xf7c088409d814a 0x123400b8395081e 0xaf40738a21054e 0x156c2eb8396862f)) (q (w 0x42c1f080b1010a 0x4c13243198222 0x2c8a009c031002e 0x2c9c48683ab016e) (w 0x84132815f106a 0x2940a6801b12f2 0x2c40d1816a84cb 0xb0445f82d305ae))) (q (q (w 0x4c1328319057e 0x131c18b84a1091a 0x7745078185029a 0x29404580dd0552) (w 0x156c04382be8027 0x3744fc83970582 0x1b3423186de84cb 0xaa633c80090d9e)) (q (w 0x28c15a809d0025 0x1282009c0dd0152 0x8c12b874705ee 0x77414f8169004a) (w 0x12341b683030146 0x22c50780130692 0x812009c0dd0152 0xaf4413879d05ee)))) (q (q (q (w 0x374085810d0eae 0x95c1b68303029a 0x2760528033067a 0x1ebc04e801b049d) (w 0x4c05a80bb0172 0x28c054808b03ba 0xe5a009c0a501ba 0x13407a89f904a2)) (q (w 0x2b8c07a409d81ba 0x1d403983610432 0x3a400d80331aea 0x13f20b4c0a501ce) (w 0x81607a836b0586 0x15044ba80dd0b75 0x21ec1d4829884a3 0x19ea12bc02106ca))) (q (q (w 0xad6670852d1116 0xad414f81791335 0xb0416181c51802 0x95c07a8205055a) (w 0x194c2a08251076a 0x34c01980dd013a 0x8407480230036 0x5a41d380e712ea)) (q (w 0x2943d78419029a 0x5a64ba858c813b 0x5a410888090b89 0x4341b280dd00b6) (w 0xaf4451882112ea 0x42c16082c302d6 0x2943d78033029a 0x2d405d80b9013a))))) (q (q (q (q (w 0x28c054896f07e2 0x11a202dc01301ba 0x2d62b4809d92ea 0xaa405cc9750cee) (w 0x1c0c9819910fa 0x2084409816b01a2 0xb0415e82c3009a 0xcc451810b021a)) (q (w 0x2ee052814d01ba 0x5a641089751a01 0x108c6c1823d08c5 0x5a442d85631b2e) (w 0x2e41dc84a10a5e 0x2a405d82f90552 0x374051805b0026 0x264205cc0a51042))) (q (q (w 0x21f405c83b7160e 0x64c0cc82f90aa6 0x16c05d800d000e 0x28c05b80a90026) (w 0x1ca205cc0a501ba 0xe9412940bb814a 0x1320b4c4410466 0x11740b441c58786)) (q (w 0x642a3848701ba 0x42c00782f10642 0x5ac015814d021e 0x2ec0858031002e) (w 0x53405480b70172 0x16c00980dd0146 0x269c40940b9814a 0x28c0a680b901a2)))) (q (q (q (w 0x2e6052805b01ba 0x374026843f05ed 0xcac1d7416999c2 0x816052829f0752) (w 0x81412382c90919 0xbe40b4834b0e8e 0x4443ee802706b6 0x35d418e829f00b2)) (q (w 0x374106803103a6 0x2940a682e30406 0x1d1c00c831882d3 0x3741bd83cd0962) (w 0xd2c10241d3829a 0x3740a6831d0682 0x9460828438840b 0x2c1c1d38a8b065d))) (q (q (w 0x14dc10282510222 0x21c05881d3045e 0x8440cd88d70406 0x2cc171808502d6) (w 0x74e05280dd029a 0x3404102c0dd0769 0xde448f422f8a82 0xbec18387e51a02)) (q (w 0x21f415382f9065e 0x44400b8033074e 0x1f740e9822f009a 0x84418e829f19c2) (w 0x5a40b588d70336 0x4c0a680a905c6 0x21405880b300b6 0x37405180b9010e)))))) (q (q (q (q (q (w 0x2b944104033814a 0x3742d641698a66 0xaf44ba829f19c2 0x74c18384c483a7) (w 0x9a0e9c3a70176 0x70e57283410386 0x20f46c185ef0c55 0x216c2b1835110ea)) (q (w 0xa7c6708d01045f 0x2d423f425192ea 0xd0c013836b09b6 0x1644ba829f04a2) (w 0x37443e82a9074e 0x5a40e982f90386 0x29415e82c300b2 0x14d43f2891c804f))) (q (q (w 0x9c1088bc302f2 0x2c404280870206 0x2ec054801300b6 0x27e405c81070146) (w 0xcc15e897501ba 0x10e400f898280b3 0x2a4013821100b2 0x214058805b0026)) (q (w 0xaf44fc80a3010e 0x40c08380bb01ba 0x1452013c0b90066 0x20f46c18d971486) (w 0x2742b1835110ea 0xaf41548265075a 0x374272860301ba 0x23041c482bd12ea)))) (q (q (q (w 0x3384161821900e2 0x7c0238439053e 0x864469807302d2 0x41c0818975004e) (w 0xcc15e89f90176 0x28c0a680b90162 0x1712013c01301ba 0x2084117803392ea)) (q (w 0x1a5202cc87d0552 0x25d44458683153e 0x502038cce11042 0x16403885690a1e) (w 0x21f415481f9053e 0x1c0d081930332 0x2ec07e881301a2 0x6c0a680dd0586))) (q (q (w 0x39c4ba802101d2 0x6a41a84071814a 0x1f9441e8dbb0982 0xca04ec0dd040a) (w 0x25d432f40339376 0x2e6445897a816b 0x2e450d89e503c1 0x167426040b992ea)) (q (w 0x37405a80b90066 0xa7c67087dd013a 0xce171820312ea 0xa3446b82e30422) (w 0x1674026409d829a 0x3a405982db016b 0x20ec01980e712ea 0x8404e814d0436))))) (q (q (q (q (w 0xce01180e901ce 0x25d405980b501e9 0x3c24380f48167 0x8340b58c75010a) (w 0x53405982e30066 0x39c0108071013a 0x16c013802301d2 0x37405480a30026)) (q (w 0x10fc0074033814a 0x7f4424828b18ea 0x14d467084c1053e 0xcc052814d06d2) (w 0x39c4ba8071013a 0x6c01180e90042 0x28c009805b004e 0xe92019c0dd0152))) (q (q (w 0x134119825307be 0xb74058816b01ea 0x53403c8075042e 0x1c404e80150036) (w 0x8c07480e70042 0x28c009805b004e 0x1d605280dd0152 0x35d40378c7502d5)) (q (w 0x1be052814d05c6 0x1d403780b7120d 0x27400a801b029a 0x3a4073802100e2) (w 0x4c02d80270046 0xcc00ac0dd0146 0xed426080588067 0x8401980150fca)))) (q (q (q (w 0x9c01180e901ce 0x3402009c01301ba 0x11440e2401589ba 0x31dc2f5402785ea) (w 0x175470c40338e7a 0x16e05282f880b3 0x5aa037c0a50f5d 0x2943cb4071814a)) (q (w 0x2760528b0680eb 0x1faa058c0a50b91 0x29443140b3814a 0x2e60528848816b) (w 0xb1a083c0a51699 0x29425f4169814a 0x6860528b4482d7 0x1f220d4c0a50591))) (q (q (w 0x29446c41c3814a 0x54e052815283a7 0xca20f0c0a50671 0x29401441f9814a) (w 0x81605286668053 0x3402052c0a51025 0x1ba40cb8a4f04aa 0x140406e86cf0437)) (q (w 0x127a117c74d0e9e 0x1ba40cb874d0a02 0x1ba2128c0ed0e9e 0x94443042558636) (w 0x108c293875484a3 0x1d343a7836d0606 0x22a4441875484af 0x52443e874f0e9a))))))))) (q (q (q (q (q (q (q (q (w 0x8bc12b842304a2 0x9462ef86e8845f 0x8bc40188750939 0x1d3c28080dd0d9e) (w 0x144469f42578e9a 0x99615b829f0b6e 0xad61718bb7103d 0x2140e881dd0151)) (q (w 0x84410a820d16aa 0x77606e814d056a 0x26942b2872b0545 0x1a544b9868d0fa6) (w 0x1a3c06e885b03ca 0x1ee45aa867b0572 0x80c1088215041a 0xbac4c242b58d0a))) (q (q (w 0x22c55542b785d2 0x161c38542bf941e 0xade2c282b6858f 0xba417585911275) (w 0x103c21089908593 0xb941e542db86f6 0x12dc4b642f785d2 0xbac172879e85f3)) (q (w 0xc662de8802862f 0xe8a194c5850e15 0xc2414c8709056e 0x13443808703057e) (w 0x1c1417582e7062e 0x158c38442b78e16 0xbda15bc2b7062f 0x1bec38486fd0ade)))) (q (q (q (w 0x1e3215bc6ab056e 0x1be437e82e705ca 0x1c2a15bc705056e 0xe8c25542e78b16) (w 0xb9451a870885ef 0xb96382870105d6 0x1b8218cc319056d 0xb9e15b806105ce)) (q (w 0xca417382c70e05 0xc6437042c785ca 0xe8c3fa42e7832e 0x141437c82b70633) (w 0x1c14280870305ca 0xb9c1638d010592 0xd245af85fe8593 0x1540c38a070fea))) (q (q (w 0x1b84030853b043a 0x141438186f90592 0xba41758d010a02 0xadc17282e70e0a) (w 0x17e2030c317058e 0x3743634187887a 0x10f44c8406180c2 0xafc03a8826856f)) (q (w 0x5841138b10858f 0x30f40ec42278746 0x7661d1850f044e 0x137406e80f308b9) (w 0x150c26e81c10a82 0x57e0af81b2844f 0x2a2423989df0f01 0x181c00141b387b2))))) (q (q (q (q (w 0x1d52164c2fb0612 0x2082172c6730272 0x4cc3aa42e7881a 0xb9617282e70d2a) (w 0xe8c28782f90725 0x97410e816d0a66 0x5aa173c56304b6 0x23da174c9bb11ea)) (q (w 0xbfa175c05b03f2 0x8fc0ec42f990ea 0x5846c641d9845a 0xd740df81d908fe) (w 0xee417582ef0b56 0xfe20ecc3a30942 0x8fe0fc82eb0772 0xe8c1ae85cf03b1))) (q (q (w 0x9421a80dd047e 0x7661d1823f0b56 0x16e431982cd0c69 0xb3461286c2847f) (w 0x2fb460580a10912 0x307418e81490286 0x10c4166c0dd1056 0x37423b8a8685d7)) (q (w 0x1bd46f5891485ff 0x1bdc17f86370dd2 0x65c16682eb0d8a 0x1bd2166c0dd0b66) (w 0xc31b86f70aae 0x3740cb86c5059a 0x65c077866e832f 0x1f9c06e834d02b6)))) (q (q (q (w 0xbcc4ad84f8832f 0xf8c46e42f38606 0xbcc48742ff8c4e 0x4a4181822f05fe) (w 0x7d40a181470292 0xb343f380dd032e 0x28ac0be83ce845f 0x3c411789a51752)) (q (w 0x5f60cb82cd0fce 0x2fb4605840707d1 0xc0be8c1d047e 0x3740cb81f50292) (w 0x4020bec2cd0fce 0x51c43e817d126e 0x65c0fa81290292 0xdb416687e70006))) (q (q (w 0x29a080c0dd0606 0x218443682e10302 0xd34077866f01ba 0x3741758a870202) (w 0x40617580dd02b6 0x404680415b8ad6 0x65e080842a82fb 0x1eca0fac101153d)) (q (w 0x4041ea422f880a 0x96e080825a847f 0x4ec34780e30cd9 0xc2414c42cd826a) (w 0xffc0d9873e8533 0xb36313874f059a 0x3ac04e835f0341 0x106c15e814d059a)))))) (q (q (q (q (q (w 0x6a40e242cd80de 0x15cc013876d1002 0x27fc47183ad07a6 0x9414f83f90222) (w 0x6ec00e8013002e 0x14f43a3821d034a 0x1b6415e814d01c6 0x1e0416680dd0efe)) (q (w 0x21ea00bc0e70202 0x960e08ac306ca 0x13041d180231051 0x4bc3a740278382) (w 0xe5a071c66d0d1e 0xacc28c821d1366 0x6a60808530834b 0x1dfa166c10108d1))) (q (q (w 0x5744e542eb8922 0xbce3ed817c82bb 0x2641ec837107d9 0xc0e3d3847285ff) (w 0xc5e3e88bb908e5 0x5f218ec1011a25 0x40441843299ada 0xcbe670888a8657)) (q (w 0x7c20f7c10103dd 0x40412e41f18202 0x966080825884bb 0x10a212fc10104bd) (w 0x40462843318202 0x603080008667 0xbb219cc06109ed 0x1842f142ed80c2)))) (q (q (q (w 0xcfe0308852867b 0x115a1a2c0610bd1 0x184412434d8202 0xa7e080829e86b7) (w 0x183206dc06101b5 0x18469c435d8202 0xd86030895486bf 0x11220e7c061039d)) (q (w 0x40423a43638202 0xdae08087ee86cb 0x15821b6c1010b1d 0x40426643718202) (w 0xe5603087bc86f3 0x9a21d2c1010f49 0x4044a642698202 0xeae08087ec874f))) (q (q (w 0x27da1c6c0610719 0x40429343af8202 0xf56080859c8797 0x1ed2033c10100cd) (w 0x40403143dd8202 0x18603081d680c7 0xa0a0e3c101038d 0x40406b41d78202)) (q (w 0xa0e08086ac81af 0x12ea115c1010455 0x4042ed43e18202 0x56080801487c7) (w 0x46a105c1010415 0x40432a411b8202 0x1a6080806887d3 0x4fa057c101015d))))) (q (q (q (q (w 0x40448e413f8202 0xb9e08082e687df 0x137a080c10113f5 0xcaa1f9c8b509aa) (w 0xda40be44078a9a 0x104e6b483090813 0x104a210c3411369 0x104e06e8dd9004e)) (q (w 0x9c2de88b507c1 0x19f4210873e87c3 0xffc03783f10e9e 0xdec20983f687e3) (w 0xfc415f83690652 0x9c00980a30cda 0x3746ec868f01ba 0x1e7416585348653))) (q (q (w 0xca42a683f182fa 0xfde6b680dd022e 0xf82203c0dd080d 0x101a1f0c0dd1bb2) (w 0x116a203c5bd1ada 0x10dc4c383470356 0x101c1bd81ab936a 0xf8620680ed07c2)) (q (w 0x4c1bd80f30355 0xf84347832907ee 0x5ae079816a8357 0x6ac0b58d6d07e1) (w 0x712194c0dd0a9a 0xff405880890772 0x1d1c209801d07f6 0x6ac0b58329057a)))) (q (q (q (w 0xff41d681f28113 0x5ac19481170826 0xd8a044c0890356 0x14c3e88dd90f4e) (w 0x103409081270e9e 0x35b406e80890d1e 0x5f2044c1ab02d6 0x2c41b480dd1bb2)) (q (w 0x224194801b004e 0x2260d5816b1ada 0x4aa0b5c21d04b5 0x2fa2095c2a1022e) (w 0x37422e41ab838a 0x7ce2af8d80838b 0xc7212dc1331035 0x368417e42a18abe))) (q (q (w 0xc761a380b485fb 0x5f2194ccd902f9 0x313c1ec4363916a 0xd1c4bb889c8773) (w 0xd1c05a80dd00aa 0x92c1dc43e180aa 0xb8405c8257083a 0x70c096800f0006)) (q (w 0x3a41c183890f32 0x253c06e80ef0152 0x804256895d194e 0xf843e68b9d0042) (w 0x230a100c34700aa 0x329c1c18201042a 0x2d5a100c34700aa 0x1404335424b8132))))))) (q (q (q (q (q (q (w 0x15410080b485c3 0x1da430a40b5868e 0x5f2100c6d90d9e 0x35e40be43b98a86) (w 0x135c03a838087c3 0xa7c14386848703 0x1a3c0e5868c850f 0x14743a541cb826a)) (q (w 0x181433543f18d0a 0x1dec36b86ef0d1a 0x187a1fbc17d0b6e 0x24aa1f8c74f07e2) (w 0x101e4d58b7f026a 0x15bc00e87470656 0x4b406e80090006 0x2d418e80530092))) (q (q (w 0xc9e19388808657 0x33c146817f13b1 0xc141bf83270646 0xcac098812d02a6) (w 0x2d406e83470152 0x4a418e80530092 0x12ac57283a882a7 0x2d406e8347058e)) (q (w 0xf3c4ae8328860b 0x4b40e284dd060a 0x7402480b5053e 0xf342b4831d00a6) (w 0x374004834702a6 0x14e4144817c82a7 0x35e466c83b8838b 0x10e416383cf12ba)))) (q (q (q (w 0x2d414f8347079a 0x1da4308428981ba 0x33640e243058d1e 0x10ec0f5831d0092) (w 0x2d414f80dd068e 0x1b3c4218472838b 0x71428b82fb11de 0x3740018153016a)) (q (w 0x10f41d6828906fa 0x7161a3843b0872 0x71441f82651381 0x37418e8053016a) (w 0x7161a3828906fa 0x5720f5c3050d09 0x7ac00182010d02 0xeb421c843d038a))) (q (q (w 0x14c0a982890876 0xd1c06e831d0092 0xdf40e284c1050e 0x12400e80530512) (w 0x2d406e8347063a 0x8b40b288c080a7 0xf3c0e9841701b2 0x257427289ad179a)) (q (w 0x6c01080dd068e 0x5f206cc05301e6 0x91c136415399d6 0x14c07980dd02a6) (w 0xa7c06c8cd9091a 0x91c3654153816a 0x36424681531af2 0x36606e805301e6))))) (q (q (q (q (w 0x54e33d8d870635 0x15bc07984dd1115 0x3a407780e30a0e 0xc00480b5053e) (w 0x6c1a380d912ee 0xe5a0aec0dd00a6 0x26441ef82051016 0x4b409581e10776)) (q (w 0x25dc05480f301d2 0x4a407780dd0036 0x59606c8053068e 0x13a411084cf0d29) (w 0x5940ae86510cf6 0x3cc07480d30012 0x57606e805301de 0xe2434a84590d09))) (q (q (w 0x6c1a3815d0706 0x14c07780e90ca2 0x74c1f9817c82cb 0x14c00d8347016a) (w 0x1dec0d2866a838b 0x11cc37441a59312 0x264421e81a50dca 0x2d414f81c50776)) (q (w 0x6c4bb80f301d2 0xd1c260816502ba 0x69606c80530042 0xa7c2b783550d89) (w 0x3cc07480d3016a 0x37400d89770006 0x14c01083470982 0x38640d241c581b2)))) (q (q (q (w 0x3cc01084c1038a 0x696029834701b2 0x3a405a8ceb07ed 0x6942b380ef01e6) (w 0xd1c06c89770006 0x2d606e80530036 0x198c37486050ea9 0xeb43e0843d103a)) (q (w 0xbec07980e90ff2 0x5741c18389070e 0xc0d2856702ca 0x6c1a380b512ee) (w 0x1b6205ac0d900a6 0x116436f40d98506 0x57405a86570d9e 0x3a400d83830712))) (q (q (w 0x14e1a380dd00a6 0x10da05acb8d0f01 0xbec3ea415d86f6 0x126c1ec41658882) (w 0xa0c3c041a58722 0x74e2828780838b 0x324c02881750261 0x7ae1d1846e83c3)) (q (w 0x1a4a100c39b0c59 0x7ac1008b1f09e6 0x90406e81610306 0x18620f5c507053e) (w 0x1862025c04b00ae 0x1414313420188e2 0x2ac0948cf30402 0x4a469e4201827a)))))) (q (q (q (q (q (w 0x80609c80a10402 0x8540ff804f10b9 0x22240f5868e840b 0x44038881f05c6) (w 0x217402780ab02f2 0x140c3474011842a 0x241028011106e 0x804098812b01ba)) (q (w 0x4cc09e80ab0252 0x7ae6e7829e8023 0x141c28984710e35 0x2ac0948bb9053e) (w 0x440f5829f0a0e 0x4a423840118266 0x806282864883d7 0x248c0288ce1053d))) (q (q (w 0x141430c41eb83d6 0x7ac42e81350c4e 0x189c09a868e840b 0x9b600981d084cb) (w 0x4c409480850516 0x81410680cc850f 0x7ac1328507053e 0xa1e1438dee819b)) (q (w 0x33414382110aed 0x140410281350c4a 0x7ac1328507053e 0x7760df81dc819b) (w 0x1a2c0ee82dd0aed 0x140c14f80cd1112 0x4c410282650a0e 0x7b426040cd83d6)))) (q (q (q (w 0x206401180211336 0x188c31286190096 0x140c2808505053e 0x155409486270a0e) (w 0x4ec0504021819a 0x1282010c0cd0042 0xe3c056404b8746 0x1e3a0eec043019b)) (q (w 0x1b2c0be41eb8132 0xcdc28282ea83db 0xa1e42e817c840b 0xa2638785050e7d) (w 0xa2422181d312fd 0xb76110894883a7 0x19ea175c3b502f9 0x4cc34943059af6))) (q (q (w 0x1a6c31b431d8c9a 0x5f2193c2ad057a 0x2403b83298022 0x28846cc432b8266) (w 0x4cc6f0832b16fe 0x2dfc1d3433781ba 0x378418e8337057a 0x37400481330022)) (q (w 0xcae06e832a863b 0xdec0728cc90fb1 0x1982072c129041e 0xb944108589081a) (w 0xc7409c80e50656 0x9f41d3862a81cb 0x4406e8009044e 0x4f6072831d027a))))) (q (q (q (q (w 0x4f467984e707a9 0x44094831d01ca 0x374004813300ee 0x562b480148023) (w 0xfa400440e58522 0x5ec327413d81ba 0x35d20bdc2ad0c6e 0x1912107c0dd1196)) (q (w 0x16dc288864705ee 0x5ec17142e5853e 0x5ee31f821915ee 0xb8c10a8283053d) (w 0x5ec66582c10c92 0x374004864d0ac6 0x83c094814f0c62 0x78c0088de10262))) (q (q (w 0x78a0bdc011029e 0x18ea17bc011029e 0x5f406e820105ca 0x374004864d0ac6) (w 0x1f2a172c01105ee 0x9040f0839310d6 0x7fc0c8828f049a 0xb9410a804f03fa)) (q (w 0x5ee0bd813101ba 0x5ec31d820102f9 0x374004864d0ac6 0xd320bdc01105ee) (w 0x3e2100c64d0402 0x1f1432486450a06 0x80431d424d8022 0x53c31f817b049a)))) (q (q (q (w 0x83c6658191033e 0x80600881311bc2 0x6f414f85070661 0x110c2a588e10c8e) (w 0x13ac12486490c9e 0xc9c2a081290402 0x18fc318864d02f6 0x86406e8009029e)) (q (w 0x446f0820f1996 0x332c10c82e30262 0xc9c098820f0252 0x18fc6f0863102f6) (w 0x3740048011029e 0x141c198864e837b 0x4a41718215053e 0x18c419386490262))) (q (q (w 0x80606e80091bc2 0x3e428081e10c8d 0x4c409e829f042a 0x44324801102f6) (w 0x18c4193886681f3 0x80412080dd0012 0x53c31f864d02f6 0x378407c84eb037a)) (q (w 0x35467940f98022 0x5ee010817c81ab 0x9f401080770181 0x53c07c811701aa) (w 0x4606e80090022 0x3563a688570e9d 0x37407cc5c302f9 0x53c07284c0829f)))))))) (q (q (q (q (q (q (w 0x24374892b01aa 0x1d5413e861f01ba 0x144c091801f003a 0x1c440708cb9053e) (w 0x1d1c008812902ce 0x4a40708123003a 0xa445f789a881ab 0x160c2e181f4829f)) (q (w 0xacc29685e70e9a 0x1ba408f87370cc6 0x37400487550a0e 0x5d412b411f8e9e) (w 0x139c08f41bd842a 0x4a40228123029e 0x4dc30f81bd053e 0x4432080d50cc6))) (q (q (w 0x1bd419886f681ab 0x4de2c8817c823f 0x2820a7c07702f9 0x6f409841e191f2) (w 0x5f2100c0d50022 0x29fc39b42499256 0x35434282490a6e 0x80414f874f0a0e)) (q (w 0x37400487550846 0x441078cf70482 0x83c67b82c105c6 0x182a107c0110252) (w 0xeaa120c2e31aea 0x93645d80dd1a16 0x932147c0dd0755 0xa3a126c2010022)))) (q (q (q (w 0x2bdc49587250022 0xb96100829f0022 0x144438887c50e95 0xcd412e42f78a26) (w 0x161428787f684bb 0xbdc3aa817d063b 0xb940cf81910846 0xa7c008820f049a)) (q (w 0x91443341918402 0x39c160802b0216 0x85c10c8cf7033f 0xa7c06e825c841f) (w 0x293c1ee424d8846 0x9dc3a9425d8e9a 0x4432080dd0012 0x7641fa819c85cb))) (q (q (w 0x108c126825d0052 0x1ba40bf82e501ca 0x33dc0478507041e 0x86410b86850e9e) (w 0x37400481290322 0xa7c06a80110c82 0x26ec0be40118402 0x354008812a8053)) (q (w 0xcba008c0d50262 0xb3414f40d58ad2 0x1cc03e83a1008e 0x1374003806f006e) (w 0x290c20f40478ad2 0xe4c29783a70ea6 0x2cc02383db1042 0x1bc1c483a106b2))))) (q (q (q (q (w 0x40c04183ff0836 0x31c07e80cf10fe 0xa340ab822d0026 0x58410c88d7000e) (w 0x4a406e80090022 0x2fc59180a4808f 0x2152041c2e301ea 0xb8c088828b006a)) (q (w 0xb0416188548167 0x4c600d808281cb 0x4402380e50166 0x4c408840b38252) (w 0xa2c6f48131806a 0x4c20c8c5f105c6 0x9041458cf70586 0x4405981910886))) (q (q (w 0x2ce21e80470252 0xac088413181d2 0x10f409481310323 0x8844008b2e8263) (w 0x1ac21b419d875a 0x30044af8247033a 0xab416082c301ca 0x2421e80b30262)) (q (w 0x2cba035c04701ba 0x3946008247109e 0x37415682c10586 0xb8a059c06b008e) (w 0x4409480b3014a 0x2fc3ff807c8263 0x3a4088810b013a 0x4409880350026)))) (q (q (q (w 0x2ce09480b305c6 0xdc68d801b1301 0xf4c0d5805b0386 0x3d41fc83fb1022) (w 0x31403a88328263 0x3d607a813100de 0x4140d581c300f9 0x6c6ab8c00820b)) (q (w 0xf0c082808308fe 0x21c06180bf07f2 0xb8c145880b01ea 0x4a4008801301ba) (w 0x11f2041c0b3008e 0x3d64af80df0d36 0x392082c3c112bd 0x207c2f889f901ea))) (q (q (w 0x20c15682c10586 0x374004806b0166 0xf1c038406b808e 0x4403585530516) (w 0x67c038406b808e 0x1ac10b80470252 0x1d44bc804c8107 0x8cc29f82528167)) (q (w 0x42c08a80e90166 0x214009802b0196 0x91a015c0dd0516 0x257c06e800907d2) (w 0xac03840b39802 0x11c09480110106 0xb42015c06b042e 0x4f40828083875a)))))) (q (q (q (q (q (w 0x33dc0598de90886 0x3944af84b51802 0xaf4160881f13f2 0x85410b829f0056) (w 0xae06e804700d6 0x147c5aa812f19ed 0x234c6b8807c808f 0x1ae016806f018a)) (q (w 0x7c4d883cd05f1 0x234c039801b0092 0xb6016821701ba 0x2dc25981f50b31) (w 0x442118129005a 0x126113817c805b 0xa7c283806b005a 0x441718423037a))) (q (q (w 0x4bc094874f042e 0x1ae02786ba805b 0x235c023802d18f5 0x282016c0110056) (w 0xa7a016c02d0056 0x2174444850700d6 0x226c0af406b8d1e 0xacc31c89010d1a)) (q (w 0x19442268b47060a 0x1a0c1ff81648167 0x96205bc479100a 0x19ec0db82a3043a) (w 0x316c3458171016e 0xcc44e0869300ee 0x1a3c63d80b3053e 0x2403b868504e2)))) (q (q (q (w 0x85c171869301ba 0x11c094802d00d6 0xb6015801111ae 0x226c3458171016d) (w 0x113419882b31202 0x2ce4fc847e80d7 0xdec2a489f9072d 0xab423c86830b46)) (q (w 0x2f7c2698077016f 0x31ec5bf8305089a 0xab406e80090576 0xac3288685005a) (w 0xac2f682c4818b 0x1392062c0c5005a 0xbd427f81c109de 0x9426c40e595fe))) (q (q (w 0x1e543a680e500de 0x28409787530e9e 0xab406e8c7b058a 0x441468129000e) (w 0xac01680c5008e 0x396310874c804b 0x28207ac2510cc5 0x3140158105825e)) (q (w 0x2401282bb01ea 0xb4156802b01ba 0x108c18d4025818a 0xa7c28386e91256) (w 0x6140d140f5837a 0x3d43a74131898e 0x3d6062802b020a 0x240421e85591179))))) (q (q (q (w 0xc940054105855a 0x4c40d182ef05e2 0x3740de8027030a 0x28409780070432) (w 0x2e0948011051a 0x11c005810501c9 0x3d415d808918f6 0x94062802d0056)) (q (w 0x9d41cc835a8017 0x1a2c2a7806b11a2 0x18e444d85a50b46 0x141c03b86931202) (w 0x9622682b30cea 0xa7a016c6390d25 0xb8c1018215004a 0x113401684d3016e))) (q (q (w 0x4a4342867b00ee 0xa2c11a80dd0012 0x28407180110016 0x38a012c02b18f6) (w 0x6f414f402d8506 0x940978423005a 0x2dfa012c02b0142 0x944db892b025e)) (w 0x258056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224852409729030),(1,1753174),(4,12214255649),(5,968372886535544865),(8,14429650977),(9,10604486807),(10,102262299803703),(11,7932942211147357094000),(16,79172287078433),(18,968376185070428193),(19,129208119943282),(20,128657491148910),(21,968360791840530465),(23,114363102503057),(25,8634058069495463477280),(28,8670960626972464095346),(31,927820696128839695),(36,7919788142),(37,8671010161618616500338),(38,995415378846400626),(41,1794255),(44,15704957051),(45,14228750536),(48,14315123814493904920648),(49,67078128787503),(51,67078129066063),(52,563014832459989101),(54,8670811987840037240947),(55,119311441690777),(56,12081004712),(58,14832836817),(59,7986405406),(63,512550097484612252087598972950),(64,65892213201728762660192288),(65,124256760250451),(68,118210050277488),(69,14161666199),(72,8486344543255389225080),(77,66196436950026726450782222),(78,121510733349021),(79,62871116281940435107168392),(80,1277980),(82,12416549017),(86,542281209871246917803211751438),(87,8633724811920540033040),(88,1040449725315334286),(89,8338779603913087025266),(90,558499686014115872),(92,12081045679),(93,12684951709),(94,299617156988200271333158215727),(96,981868289570226200),(102,542281209981985938386473713678),(106,7600608060748484435999),(107,128650981564526),(108,819722210310012975),(109,15089702383366206349318),(110,183),(113,86871888494625),(114,1053929184693141537),(124,1035927978041524320),(125,837769594168786998),(128,126452025442351),(131,121510599155912),(134,8117274542246364086412),(137,986406528108871734),(140,128653062004760),(141,1035930177064353847),(142,1058472368484507807),(143,102262299803706),(144,118208171557017),(149,86871888822305),(150,86871888756769),(155,64878904459323),(158,517976083514384417),(159,67077927714871),(160,15436013623),(165,8117414171977224265882),(167,67077591719966),(169,8633913982896099409950),(170,14905428604010761609222),(171,842269898684211353),(172,62264107392649688668102687),(173,67077122220111),(174,990912328974418034),(175,8671005642625155195053),(177,7822351841238105399441),(179,13892837533),(180,12685107368),(181,806209208243904534),(185,160631556181250642002593194041945920995400),(186,129204428857489),(187,4612235508164629856301),(189,648585424470286369),(190,8188248174),(192,986406527706718322),(195,995410423123804191),(197,129207784661167),(198,15436406921),(200,8117414157133615939729),(202,1040455773166624883),(203,67077591982135),(208,986399382491603098),(210,7895764963233097842705),(211,963870386419859479),(212,67077927714903),(214,15436021871),(215,12550791341),(216,6457130627656555045006),(217,8043428987816127430688),(220,8486484137796508008495),(225,116562259992721),(226,68177909170223),(227,8486322012607902048303),(228,4501496479333822644269),(229,70727990267154774748307473),(230,56825306493165181198278796),(231,20771662175346898966231294447360548936),(232,55616786528941771532173456),(233,981897975914307677),(234,128656685883470),(235,3813556030728318727559460444880910),(236,1058472920454709362),(237,8634112167668318134343),(238,4442367672172428807261993669230623),(239,69521277962247903201845262),(240,5755947167478973161531),(241,119856968982552),(243,129208053096635),(245,36574249231378683204657183),(246,1035945574254198894),(247,495422350444249102),(248,495421800352890894),(249,4464575989931483717654),(250,68727396483163),(251,7600878292671528353824),(252,1058472920589369458),(258,113257550340207),(261,117659958984814),(265,6899870500373311791134),(269,8633913983445318238263),(271,14630740088),(273,12483256440),(274,8671005662968670707854),(275,1007731),(276,102816485367922),(277,1035941172181123119),(279,4464548962835691208735),(280,15704481912),(283,8080583716078418067488),(285,4612235508163488981045),(286,86871083253793),(287,68727396483179),(289,8486430111096808144983),(291,8338914727845095194738),(292,102262501130336),(293,35667554821614120716255263),(295,8006855315719552426126),(298,837736608819953760),(299,15704907872),(301,436896997979709465),(303,531454995955236886),(304,15772434607),(305,6604479378817808588825),(306,711647913478725665),(307,1053962722951905358),(308,1053968770467840118),(309,8486430117692468551751),(310,455612715245113514238328078480),(311,113262180917326),(313,123617129618052973334986786),(316,7600896314768699547663),(317,309521584070648515997811302488),(318,10671595665),(320,8486470663288825045145),(321,67078129066031),(322,968361341327909006),(323,927828392845164574),(324,119860592762970),(327,8188182624),(330,8486430102296889712670),(331,8375573975480476172391),(332,1040455773300908239),(333,549471593488007194),(334,119309226369078),(335,1425454),(336,4464575984431777832985),(338,544750443698991235197847158899),(340,981884784928751670),(346,797233351915683870),(347,14698561629),(351,127008090284239),(355,1040453024387555530),(356,8523328116583991533599),(357,1035941726299537583),(358,113257885909039),(359,4353683833213707083798),(362,120408268603551),(364,128658296356969),(365,124259512541298),(366,36574359992890324420911129),(367,8486434619096562925727),(368,1053928082295873564),(371,69820004526785198222139414),(372,1053960520372019314),(373,100063746351214),(374,1805998431794724936),(377,128658296488054),(379,8560257615388031582255),(380,981897980948168800),(382,2535581004225035443403865492676622),(383,2393599185239316608915135606816799),(384,194620672491619),(385,684608722521784352),(390,1058466873409724530),(391,1058470167984726170),(395,8043483061249635000408),(396,1058472919918043250),(397,67078129041467),(398,8671014641024893935712),(399,1017933376915914866),(404,549504032235069465),(406,15637545097),(408,68727597850734),(409,549504033309335631),(412,20605488386034727095325727131915911240),(413,1058459725644292241),(414,1824012830304206920),(415,1747451636638908488),(418,1837523629186318408),(424,128655075237994),(427,85769960300575),(430,544983387358937113),(431,14942425704640249831496),(432,15053106169082507141192),(433,128654538391670),(434,69823804902845401920643094),(436,15705161839),(437,508933149326360590),(438,63229301317719),(439,302090920856209824533436432410),(440,67078330368087),(442,113257952796750),(443,711652310518538270),(444,35667481124721362760622097),(445,120410953375858),(446,986405979695562867),(448,69521389066120537944178830),(454,123315045737123898165157920),(458,15052993577442018517068),(459,134154512908402),(461,15772016785),(463,37178269378793632556113945),(465,129208120270962),(466,67078129066087),(467,67078330368055),(468,15705333875),(471,563016481257513047),(474,12214788211),(476,128650780237934),(477,120410819158130),(478,124808731189362),(479,6862837380844423594000),(480,414381199000559647),(481,119860996235379),(482,113812742340767),(483,12550774941),(485,68727396507755),(487,15436898419),(490,119854687215726),(491,981897974974726225),(492,53332220182560),(493,16443449524),(496,1035927978041565294),(497,927843786007953466),(499,53332488618016),(501,531473140380483606),(502,531473140380385302),(503,119859250643054),(504,8486213921818798383151),(515,837756401774190625),(516,128656685875318),(518,12550660253),(519,124259042738290),(527,53332488683600),(529,974944),(530,4501415426636164587551),(531,508960090112655377),(534,119303521927200),(535,6862891436133170233377),(547,37783433386475137605541914),(551,8633778867209891487777),(556,563003285104230429),(559,436896997308817433),(560,544988886527975456),(561,4612122917624390877215),(562,7489927596308643373082),(563,842273197621723251),(566,7342335614476781608985),(568,113810192195741),(569,53332488683552),(572,563014831990071355),(573,64878367170607),(578,194621209395299),(579,14832845001),(580,12215115830),(581,1099002568590942322),(582,15705358563),(584,66528306159728),(588,4280162589091381600311),(589,14362312793),(594,702645112874147868),(595,8634058124470977789978),(596,6161892629037869097010),(597,8523413693780991590574),(600,120410953048178),(601,986407080079573106),(606,113811198828689),(608,1058472919582457970),(609,13282196222757367775272),(612,927828392308236318),(617,86869069914142),(618,124806247628911),(622,12483256435),(624,102262836715616),(625,119309226336310),(627,120407261962385),(628,837756400364838942),(634,129204361674911),(637,562999985160208413),(639,15906472108),(644,549489738181656602),(645,102262031114298),(652,562982392370028573),(657,4169401060405050335257),(662,517946946456313882),(663,124808395112559),(665,15704932475),(666,15436726383),(667,120409074057373),(672,14630740083),(673,15704481907),(674,126458467835994),(680,837769593967460406),(681,842274297200484505),(682,711654512695975969),(686,102816485163122),(690,102816485294194),(694,1035930181091385402),(699,129206509240495),(705,129208119681138),(716,981870486713802783),(719,4243142982560129671199),(728,4390834055680904208416),(730,309521584070648515997811310680),(731,11677851755),(734,12550791327),(735,927828391167139870),(736,15089887040847405711394),(739,297135834677144667480610062360),(741,3187043),(742,113811198918822),(743,129207784521915),(745,563003285641101341),(746,128655411290235),(750,16443482301),(752,129208119844978),(754,71032914996212449377968154),(760,981888633891168346),(761,1053962173397565454),(762,414381198463688735),(764,941305654608658463),(768,119852807954519),(771,396364600662482975),(772,4464621029226963206169),(777,128657491091546),(784,8633787881006215995425),(796,4612231017210728374301),(798,8043492068447883051041),(801,563003285641076761),(805,927841584702472224),(812,117661570089014),(813,819705165866516512),(818,5608247095955372113944),(835,463901001410535438),(836,4169459609948985540622),(844,14630715485),(847,119303521828896),(850,114905475416152),(856,126458467934310),(858,1058460275534569670),(861,1058442131310518414),(864,981870487184015392),(869,126458199982199),(872,1053959972763656298),(882,117660227149882),(902,549504031027224607),(913,4612194978517702271008),(914,7449870383),(915,213862125977699),(919,14362214489),(948,508960090381090833),(965,783705507583754289),(968,1035906536960811024),(974,15436464239),(977,126454038577241),(979,10201464921),(980,102816485294234),(987,1035907085978312785),(991,8080642294215360282803),(992,1058466873409683663),(1005,15705358447),(1006,927828394320977935),(1007,549504033309384763),(1009,14362787959),(1010,15436529783),(1012,517946396499173398),(1017,544988887400505376),(1018,129207784562863),(1019,15436046432),(1020,4353823459647710224415),(1026,544997684231733304),(1029,102266998014131),(1034,968361891486441614),(1035,1058448728514699406),(1038,436899746758787103),(1040,14631256187),(1043,1040449725382910154),(1046,986400482137440410),(1047,517963990832963606),(1050,129206173704365),(1052,542264285204920222572702072854),(1054,113261912449102),(1057,117659958714422),(1058,128652525133840),(1059,113812004143263),(1069,100066162303006),(1071,119857371389982),(1075,12617998514),(1076,508966138500882511),(1086,13825605713),(1091,126456320450662),(1093,549504033107664927),(1096,391843957598208031),(1098,113810125013137),(1101,1040418382992457758),(1106,981870487116439579),(1109,129207314825403),(1111,15704383591),(1113,977394931881607310),(1114,15704899695),(1117,128654538301536),(1118,14631010397),(1122,544988887064903712),(1123,963836847220981792),(1124,995362044612632608),(1130,455616342022563348727372882056),(1131,103365435662481),(1133,8486484158688973414439),(1135,544999333096251417),(1148,4612231017210325721117),(1149,120409073991837),(1151,1053900593431257175),(1153,70726772610909126762168349),(1154,128655075270710),(1157,4169428079254035619857),(1160,113808983597131),(1161,990912328639144095),(1168,15772434587),(1172,15772434575),(1182,537328847096122237376208683148),(1184,119857371635742),(1185,120410617757855),(1186,8117414157133615947924),(1192,8043708259925788049435),(1196,8486484158691322740766),(1198,129207784661199),(1200,986391134678106271),(1202,113257751445536),(1204,1040418383730794526),(1205,1040449725315416223),(1209,563012083009585200),(1212,13960339611),(1214,927789907119292448),(1215,981897974974750798),(1221,15436054639),(1226,102264782938136),(1227,8633724806971932811345),(1233,837722862441324602),(1237,102264246067216),(1240,102815948423322),(1242,120410617757883),(1244,111613048217770),(1245,15705260155),(1246,96768768688283),(1248,1053929182143037470),(1252,846776247560437913),(1253,1058466322915647686),(1254,128655343607866),(1255,8043618185727237677083),(1263,8043428996612623147089),(1268,4464643547774855872537),(1271,129206509420719),(1272,1058472920455176367),(1273,4353683833214512390166),(1274,309521584070639497802768932919),(1276,103916332564659),(1278,968387730009694353),(1280,7896026206651471315096),(1281,986376289995956366),(1294,15435948128),(1296,129205234262173),(1306,544997684231815238),(1308,113810125045910),(1309,10738720918),(1313,119854821285981),(1338,950307905725718559),(1346,4612194985665400414285),(1348,563003285842886688),(1357,129206576603281),(1360,4612167953620597465117),(1369,4612194984016132972623),(1371,129207784677578),(1376,914292853273387078),(1384,563003285842821152),(1404,4464621029226963197977),(1414,508960090381475872),(1417,927841585306673206),(1429,932333094467485841),(1430,124807925784691),(1436,103366643761295),(1444,7342335626572550955106),(1453,8375353294700285845542),(1466,8043600124601765904416),(1471,102265185591326),(1478,508960090113040416),(1484,12214255646),(1489,113261912383542),(1491,4612185971318447603792),(1493,1040455773099507878),(1505,11812593830),(1522,8375664084311025746090),(1525,113256207884305),(1536,124806650757288),(1539,986391685037899935),(1543,119857237205085),(1551,126457662529583),(1562,36876591447815424607707186),(1564,15638143144),(1565,981871586695684126),(1571,1040455772025569327),(1578,14362542169),(1581,1058472916629209118),(1585,1058445978594369566),(1588,35667112144808293027143702),(1589,8634098642579275219111),(1595,1053962166686457949),(1597,86871888592929),(1612,1058449279075877039),(1613,111612242813098),(1617,5571448188348534546502),(1618,4243161012903638130719),(1619,11812593819),(1629,96768768606367),(1632,127005338452137),(1638,1053941280395296874),(1642,8486430115490425069607),(1648,13825335343),(1651,35667112144807742734065689),(1659,98967590600800),(1669,15704481888),(1670,14630740064),(1681,128656685785135),(1693,1058470169864003759),(1704,66528373153880),(1708,53198971783200660266270860),(1712,12483256432),(1715,55616823422429918951276689),(1716,15704481904),(1718,14630740080),(1722,101166680875153),(1724,126456051982451),(1729,119858982215770),(1736,128655343706218),(1737,12483256427),(1739,12214829175),(1740,128653464657950),(1743,99517682008208),(1750,981886983952359454),(1756,7600770206280807202849),(1758,119856432111632),(1772,12214788208),(1778,927825092632322126),(1781,837753100084912186),(1804,15704998011),(1808,4612194984014521950225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17544a0896903cd 0x374004807702fa 0x85414f850718f6 0x38c09482b905c6) (w 0x44005828b004a 0x141c024402d8056 0x8a44334047853e 0xb40978423008e)) (q (w 0xb8c07182150142 0x2c14580250572 0x2e00881290056 0x96058824f057d) (w 0x214145816104d9 0x2c09680110252 0xb6074810e8057 0x31c10881931785))) (q (q (w 0x4b2023c12903a2 0xefa035c00b0026 0x1d2a05bc021026a 0x2dc3a786e90fbe) (w 0x2c0238010816f 0x2514087404780d6 0x4a402382d3018b 0x31207ac00b025a)) (q (w 0x316005812d0252 0x4160be802105ed 0x64c098c23d0ac6 0x374004832d0176) (w 0xaf441080f5053e 0x2ee005812d018a 0x1ac05d82d3018d 0x2ee0088129018a)))) (q (q (q (w 0x682062c0e90259 0x34062810d0032 0x1ac16981d1018e 0x2c09680110252) (w 0x4a405d802d0176 0xfea006c00b025a 0x106c03580c90642 0x4b40088129013a)) (q (w 0x4c2016c00d0016 0x11c2a9829f1042 0x3c14681930332 0x374004832d090e) (w 0x34005812d0022 0x1d44bc4047805a 0x32403783670216 0x31c169812d001a))) (q (q (w 0x44005806b008e 0x5fc08240bb8252 0x1342a08ca7053e 0x158c146802d0176) (w 0x42c06e8009047a 0x34064806f06ce 0x11c06382d3025a 0x44005812900d6)) (q (w 0x324063828d1872 0x440358129008e 0x1d2c413804c8177 0x1ba4402829f027a) (w 0x33dc073874f041a 0x1d41ff8271005a 0x42c11e841b020e 0x34064806f06ce))))) (q (q (q (q (w 0xa3405d82d3025a 0x4a40358047018e 0x2ee005802b0022 0xb1c40287b7083d) (w 0xccc39040c5887a 0x31402685410662 0x158c05d802104ca 0xffc20d8107047a)) (q (w 0x11c06380c904e2 0x374004812900d6 0xb4006800b0022 0xb62b1817a801b) (w 0x16a023c0dd0012 0x101c0be40bb860e 0x18b409a8694818b 0xd040d040c98eaa))) (q (q (w 0x11e203804681eb 0x135429785770e99 0x11c3a782550a02 0x3f407a83c30166) (w 0x6640ab82e3080e 0xfec190805b001e 0x158c043802b07f2 0x33c06e8009047a)) (q (w 0x44006812900d6 0x1d3a007c00b025a 0x5ec023c5630506 0x33e06e80090ac6) (w 0x11a07ec3431069 0x101c07e80af0396 0x242b1812d078e 0xb8c106829f01ba)))) (q (q (q (w 0xac09480710586 0x3c037823d025a 0x33a023c00b0022 0x101c01640af880e) (w 0x2c057823c805b 0x241d3823c815f 0x4400b850701ba 0xe2067c00b025a)) (q (w 0x36644a08039813a 0xe4312409d844e 0x161c04e81351b7a 0x2bc20d80cf044e) (w 0x4b4008800f00de 0xc74685400f8016 0x66c0c7800f0506 0x4b40578553002e))) (q (q (w 0x374004823d0ac6 0x3e023800b0022 0x1a145e18179016d 0x374004823d0ac6) (w 0xa7c1088553080e 0x4b40088047001e 0xb411e40178016 0x5c06e80090016)) (q (w 0x3c14f82110aa6 0x2c0968011008e 0x158c1e380c4801f 0x1c406e8009047a) (w 0xac0968011051a 0x5e007800b0042 0x5f411381d90fed 0x374004823d0ac6)))))) (q (q (q (q (q (w 0xb6005801700d6 0x95c3a6878b12e5 0x5c3a7800b005a 0xa7c1068bc2805b) (w 0xafc3a581830d0e 0x2443e805d00be 0x1c400b861f01ba 0x30c005802b051a)) (q (w 0xae008800d001e 0x14143a582bf0e21 0x1d3c015802d0a06 0x4400780c3002e) (w 0x2e00580c9001a 0x36090801b1029 0x2e008800b0252 0xba2007c14102f9))) (q (q (w 0x5c40f7401183b2 0xae3f2817c802f 0x113a016c01b00f1 0xe6094840d09ce) (w 0xf1c31288d700e1 0x1a340728135057a 0x1644dd8e190072 0x1a34206866a8073)) (q (w 0xe432381330272 0x11405440399c32 0x1c641998774808f 0x31c043805d8386) (w 0xe4039807d008e 0x1c00580dd0da2 0xb04666828d0432 0x1cf202fc1290586)))) (q (q (q (w 0xf4421b8397105e 0x11c04f832300b6 0x374005800313f2 0xb046668219057a) (w 0xf6c04683ff0586 0x3fc01b80d1018e 0x1c02f81090206 0xb041618ccd051a)) (q (w 0x8541b140378252 0xd4666828b05c6 0x37436880390252 0xd601b88d70016) (w 0xe12023c0471279 0x19434683810592 0x1b5c02380c7112a 0x2a2011c02301ba))) (q (q (w 0x11e06e80cb01c2 0x1d401183330e31 0x73408a804707fe 0xb8c66680850eea) (w 0x1b4401c81291aea 0xdc46b800b01ba 0x1a940164023806a 0x4a40e68115087a)) (q (w 0xc3bc8405006a 0xa2c66682170016 0xb601b88d70046 0x21c05f805d00f9) (w 0xa2c6668217005a 0x1b4401c81290046 0xdc46b800b01ba 0xca43234023806a))))) (q (q (q (q (w 0x37436880390046 0x1b4401c817b0016 0xd8a011c00b01ba 0x1dd41998719097a) (w 0x2c06e86d10072 0x19ac310813b0c4a 0x27f438c40238046 0x1dd420280670e5a)) (q (w 0x51c27389bb0ef2 0x111423980dd06a2 0x139c39e827d0cd6 0x31da016c1470046) (w 0x11cc1c8871900a6 0xb4312802307b2 0x15c0458124805b 0x1014006872c806b))) (q (q (w 0x15f2006c1470ef2 0x1a41b084f104e6 0xb6420883390a4a 0x1dac3ac86a10ef2) (w 0xb201bc3c90eea 0x3741a8400d801a 0xe606b8778805b 0xafc1b440478fb6)) (q (w 0x1c6201cc039008e 0x8c3ba8195171a 0xe601c83ff0752 0xe43b588af01ad) (w 0x3ac0ae40398ef2 0x10f463b866b048e 0x1dec01184730ba6 0x14c0ee8718808f)))) (q (q (q (w 0x15e01189bb06f6 0x5cc1c780371619 0x102c19f85cb090a 0x1dec0238a850822) (w 0xf9436b80230eb2 0xb643ba848d0ef2 0xb406e876b115e 0xb40be40378072)) (q (w 0x91c029852e808f 0x265c568405b81ba 0xda4012804f0ef6 0xdc0118775116a) (w 0xe4023805b0e7a 0x2e464d40479c32 0x15c14f81bb136a 0x3434685a90baa))) (q (q (w 0xe41bd80470eea 0x14c03387188073 0xe601c8775005a 0x102415f83ff0065) (w 0x8c01b80391376 0x2a243bd4033805a 0x23fc01bc73d0046 0xbb201cc0330e5a)) (q (w 0x171c2ec82b102ee 0x8e411d404784fe 0x6242008403008e 0x1fa412f87f308e6) (w 0x8c3ac86a10442 0x150c377877b0156 0x1a3406e86d70132 0xb4019872d001a))))))) (q (q (q (q (q (q (w 0x1b5c2cf86ee808f 0x1cb4006868d01ba 0xc441ec40578066 0x112c1b0839507da) (w 0x1447f83ec80b7 0xcc3968099005a 0x3434680dd0dae 0xac415785c080bb)) (q (w 0x16c02e80db0a5a 0x11c02b825f0312 0x1a8437782210ef6 0x26401680230eb2) (w 0x37436b80330e5a 0xa92023c00d0d1a 0xaf407587791192 0x1cb406e8023029a))) (q (q (w 0x11e01c80470066 0x8c02389030cd5 0x11e019877b0e5a 0x52a02bc02308e5) (w 0x16e0a682bd01d6 0x176146821105c5 0x53402e80311999 0x1c3413384388063)) (q (w 0x214018805d853e 0x1a34016810f0222 0x16c70c814d001a 0xe421e844d0cd6) (w 0x17621e805c8063 0x8445e18c6b0165 0xb0c1608ccd00ba 0x3434680dd0062)))) (q (q (q (w 0x19ac02d8e19005a 0xe4023843d089a 0xe4226866b01d2 0x38640be400d8ef6) (w 0x23fc0068056805b 0x1de2006c0330e5a 0x360068647082a 0x340118b8d0ee9)) (q (w 0x5ac29940318e32 0xdc02980308067 0x9dc019400d801a 0xce0ea817c8063) (w 0x4fa01bc1af053d 0x7d43aa40398a82 0x15e0cb8008808f 0x1fe202dc817053d))) (q (q (w 0x1c7c1d9842506e6 0x17da02ec5410e86 0x9dc173405f867a 0x1a614a845e80cb) (w 0x1a12023c0470e6d 0x8340af406980d2 0x14043bc406b81ba 0x1422039c72f080a)) (q (w 0xecc06f876500c2 0xc30084050806 0x1d6274817c80c3 0x1762d7805d0de9) (w 0x1dea03cc2e10cd9 0x1c7a03ec7810a02 0x181a042cb0d0fe6 0xe444624087880a))))) (q (q (q (q (w 0x27e1ba870e813b 0xdba055cd510ec9 0x16a436786df0886 0x2640ec8002815f) (w 0x2a406540b3811a 0xffc15f86e4816f 0x30e15f8002817f 0x329429d872700c1)) (q (w 0xed42a080030766 0x18636e82210ea6 0xafa062c5070351 0xe2435a40c78d3e) (w 0x1262037c0c700de 0xc65288910af2 0x32e14c82be818f 0x13c05880250145))) (q (q (w 0x141c3fa829e804b 0x33e005820a8163 0xf9a017c3a1005d 0x12a068c38b0896) (w 0x2143bf40d78776 0x125c43440858fe6 0x102c1c640e1892a 0x3460688461068a)) (q (w 0x3963bc85010efd 0x18ac01f83910159 0xadc239403f8e3e 0x3f61b88002815b) (w 0x3fe3f185630225 0x5f2081ce190811 0x1f6c1dc410589c2 0x4260d2862c820f)))) (q (q (q (w 0x73a085c0530a69 0x4361f38473062a 0x1d4a087c11b0d89 0xc32088c77f019a) (w 0x17d208acb0d087a 0x46e22184631222 0xd12098c9a30dc5 0x2adc21c40db81b6)) (q (w 0x3a607480f4827b 0x3d61ec8a8907ad 0x108c1c786991039 0x3742b1883d1bb2) (w 0x95c14f414187de 0x5762218d968297 0x3743678b130551 0x2ea0a0c141022e))) (q (q (w 0x2ee1fc83fb076e 0x12cc1ff80ad04ad 0x3762056c08d06f6 0x10c03184230d12) (w 0x2cc06e80ad053e 0xdec1fe82fb0022 0x26400180150282 0x20f418d40ad811a)) (q (w 0xc00880ad0dc6 0x5406e808d0132 0x57e1d1818a815b 0x8540c0416184ae) (w 0x3fc3f1837b007e 0x5040b080dd02fa 0x1f8c1bd8110807f 0xa7c386804301fe)))))) (q (q (q (q (q (w 0x50400a80dd007e 0x3fe0af8e18807f 0x4460f8829304bd 0x5b45d5415f8b4e) (w 0x36441d1824702be 0x57e14f80dd0b2a 0x37412383a31c31 0xc09888c482c3)) (q (w 0x57c37a86e902c2 0xfc07f829f0086 0xfe0568141002a 0xfc41e826f02f9) (w 0x3742a8803f81ba 0x44c3f180fa815b 0x3740a0803f015a 0x3740ae8472807f))) (q (q (w 0xfa056c2bf07fe 0x3fe1f780fb80a6 0x360a098c0dd0fc6 0x3fc21180dd015a) (w 0xfe01f80fb0262 0x141a9833d02a9 0xf6423983b10622 0x161f580ab07da)) (q (w 0x22ea055c0dd0d9d 0x36c14d40ad84ae 0x7a40b7831106a6 0x92c1f683d90fe6) (w 0x16bc2d483eb0762 0x1c7c20282210132 0x144c38986970d92 0x37432c40db81ba)))) (q (q (q (w 0x92c0c4800481f7 0x16110809913e6 0x14c06d85af0946 0x14143bf40db807e) (w 0x3ec06d84050e3e 0x36e0018053007e 0x1b8c36286e505fd 0xfc2d780dd01b6)) (q (w 0x1d3a06dc00300a6 0x36c07dc7110a0a 0xa7a06dc053007e 0xda4670852f0316) (w 0x25f428d857a81ff 0x3fc102871b0b5e 0x4c601f805312ca 0x1d743c0800101a1))) (q (q (w 0x25c09885050d46 0x259406e8ba3012a 0x1682000c03f00a6 0x27cc13982b10392) (w 0x1a8c3ae878101a2 0x259400081310a0a 0x88410285af0b52 0x14c07f80dd1746)) (q (w 0xbbc0744001807e 0x146405080130176 0x88408b8721012b 0x25e1ff80dd1746) (w 0x25c28280950f01 0x36c110800107fe 0x14c5d1811701fe 0x1b8a000c0dd007e))))) (q (q (q (q (w 0xfc00080958a16 0xfc02980fb00a6 0x3744218b748003 0x1cfc0f5877e812f) (w 0x180420280608177 0x2ec2808507000a 0x16bc06e8003012e 0xb740378648800b)) (q (w 0xea418482bf0efe 0x27bc14f4061832a 0x138c1d480610a0e 0x1415f8309032a) (w 0xfc2d784a301ba 0x9ec37b40058002 0x1b9c05f86f100c3 0x401f80050dea))) (q (q (w 0x1be0008096800b 0x141c397892900fd 0x16bc14f88b509aa 0x2a2203fc0030132) (w 0xc64309807d00e6 0x4001806f00fe 0x22ca037c005007e 0x32c26a802500aa)) (q (w 0x37403782bf0612 0x16002803f022e 0x97a012c3a30161 0x16bc2d4829b03d2) (w 0x45c28989510dc6 0x1b344e780ae80df 0x1fe01f80dd0d92 0xdbc38d85b50e41)))) (q (q (q (w 0x37c2d4896503a6 0x401f80050512 0x176202805c812f 0xeb41fc801303c1) (w 0xdbc38f87210a12 0xffc02e800303a6 0x16a408b80df012e 0xfc002828900fe)) (q (w 0x1401f80950002 0x87404185088027 0xe8c059806f12fe 0x348c364870f12a2) (w 0x1762d481170a26 0x982037c0850005 0x17414f83690a5e 0xfc06e80050026))) (q (q (w 0x141c3a780058002 0xa7a009c03f053e 0x884063405d8e4a 0xea44e680e5032a) (w 0xf2402f407f8c26 0xc4c2498301069e 0x1fe429d84250782 0x88439b83b3194a)) (q (w 0x17c4f8800280bf 0x4c2d785a90946 0x14055807f0996 0x14374803f0002) (w 0x4c18c80ac8003 0x601f80050002 0xfc000800501f5 0x162b781368003)))))))) (q (q (q (q (q (q (q (w 0x37400080390011 0x1cfc397882e8027 0x26402980130a0e 0x2c00180dd0012) (w 0x15a01fc29f0002 0x15e005800301ba 0xc06e80050011 0x1cc41740058016)) (q (w 0xc04c861304ae 0x17e06e80090016 0x5e403885f11391 0x85402786bb03fe) (w 0x4a439b80210c7a 0x13fc23284de80e7 0xc027833b0d76 0x27d4064407f8016))) (q (q (w 0x37c08b807f047a 0x2c001854100be 0x45c03980dd0012 0x78463d407f80be) (w 0x45c03f859906ae 0x1bc403086e880ff 0x18637a86e7017e 0x30d408b80730b31)) (q (w 0x88402f807f0902 0xc2b7801300c2 0x37400080090016 0x4e0298541007e) (w 0x37400484dd01a9 0x47a01fc0130002 0x82002c001000a 0x1407d83690736)))) (q (q (q (w 0xfc14f80130002 0x16dc01188ba800b 0x8e011874c8027 0xfba01fc5951b21) (w 0xc06e80090ade 0x14c02fc0010016 0x202c12280b680c3 0xbc0fc831f045a)) (q (w 0x141c09980210c92 0xa7c26a88b500ba 0x2c094811701ba 0x7f2017c0050002) (w 0x13c10a86490362 0x4cc010850100f2 0x178412b8023025e 0x40298061005e))) (q (q (w 0xfc02b402f800a 0x29d4207405d8002 0xc06e80090936 0x162c00280010016) (w 0xe8c00080d7019e 0x17c06e800500ba 0x841cd829e80bb 0x17407d836919c2)) (q (w 0x222a017c001005e 0x374004856f1c32 0x4009800b0006 0xe8c1a5813c80bb) (w 0x1402e83a31242 0x1bc4283805e800b 0x160178005053e 0xc2b789cd0059))))) (q (q (q (q (w 0x2c01780dd0012 0x1410a81750002 0xbc37481350c2e 0x343a640018002) (w 0x363ed802a800b 0xb606e803f0002 0xaa017c00b03d9 0x176000803f81ba)) (q (w 0x1e4202fc0010215 0x110c08d881d073a 0x46a030c5030ee6 0x14d4030878100aa) (w 0x17450e805f0a8a 0x2d241fe40558002 0xdec2d385a9011a 0x272c0c387c080bb))) (q (q (w 0x28d408a82fb04de 0x12044438d610446 0x406e824706f6 0x7cc029826e80bf) (w 0x400188870446 0x208402f80030132 0x8ba02fc0010fee 0x1b7400180531626)) (q (w 0x17c36786cd0226 0x15402fc5910b2e 0xfa02ac02d01ba 0x17c00080550f3a) (w 0xba02ac02d01ba 0x1b2c445402f81ba 0x15406e80090016 0x13c112405f8002)))) (q (q (q (w 0x17c010853500c3 0x154005802d0002 0x1e74000802e80e7 0xbe000805500e6) (w 0x40178a1d01f1 0x2c07e402f81ba 0xe245d3898a80e7 0x6b4202818d00f6)) (q (w 0x151410a804f03fe 0x17c01085350f3a 0x2c00180010252 0x222a017c02f00aa) (w 0x4365802f143a 0x37402a80090016 0x101413583ec805f 0x101c111874500c2))) (q (q (w 0xc04c86cb022e 0x406e80090016 0x221a02fc0010fee 0x89441040618002) (w 0x44401d827900f3 0x1b2c08b806102e2 0x2c00180990002 0xa7c2d480dd0012)) (q (w 0xbc2cb858b00be 0x43c016c02d00aa 0x172017c00101ba 0xee41082470902) (w 0xbc02ac0531041 0x17e26e802e80bb 0x1b1404c80030076 0x1bb437884b901ba)))))) (q (q (q (q (q (w 0xb401786f50002 0x1ba408a88208077 0xb4017805d0dc6 0xc3728c6880c3) (w 0x1b8c01d805f00c2 0x1ba406e856d00ba 0xb400086ed0de2 0x257201dc02f1c32)) (q (w 0x1e202ec82116b6 0x185c0058001009e 0xbc01686e9026a 0xa7c0b8805c809f) (w 0x12e42d4856d009e 0x1bd400086ed0de2 0xb401d80dd0d8a 0x7cc371404f805e))) (q (q (w 0x1bd400086ed009e 0x1b1400580030132 0xb4374803b01ba 0x1dc000c02f1c32) (w 0x1014061868a805b 0x217c2da850307fe 0x134c349868f0d2a 0xb40be80010d0a)) (q (w 0x282017c05300aa 0x1bc43bf88f908e2 0x1e7201dc73f0f02 0x27ba027c0dd023a) (w 0x12c13084f5165a 0x367c1714035806a 0x202c11689f9112a 0xe8c025831f0116)))) (q (q (q (w 0xa7c283803b12d6 0x5f406e804f006a 0xbc0298055005a 0xc3978ca28077) (w 0xf144b5812505f6 0x22d43ed850100a2 0xbc01d80ad000a 0xbe02a802d02fa)) (q (w 0xee06e80011731 0x2e62027c1f50dbd 0xbe00080dd005e 0x1462b4800100e9) (w 0xc3a02ac0ef061d 0x13a4143405d9242 0xa7a02fc5690002 0x54670806185aa))) (q (q (w 0xdf203ac02f00be 0xe203cc0ef0696 0x12a427a407b80ea 0x3384110829f1476) (w 0x1504143807b012a 0x4017856900ea 0x101407a80b480eb 0xc042897f0d32)) (q (w 0x1fe07d817c80f7 0x1022041c40b0219 0x1d42a18569005e 0x36b408a88c680eb) (w 0x37463184c902fa 0x42df868f0cfe 0x1d401786850d26 0xdec14040958002))))) (q (q (q (q (w 0xe3c57c8995118e 0x20841118d61110e 0x25403a802f04de 0x3e00787f7001e) (w 0x3c04bc3a300b9 0x172007c09500ea 0x3c04a802f0a5e 0x40a7400f80ea)) (q (w 0xa1a03ac36900bb 0xbc03a409580ee 0x1b32007c00f1c32 0x3c5cc402f8e46) (w 0xdda007c00101ba 0x1a4c0f085b5029a 0x1a0c02886951876 0x19ec342868f00a6))) (q (q (w 0x16d2028c00f0002 0x1bc437b86f5089a 0x2ae040831680eb 0x1d2057cc550101) (w 0xafc3d140759bd6 0x140c04080b187fe 0x1cfa040c039015e 0x2043bf878111f2)) (q (w 0x14c01c80a100ea 0x1440a18149028e 0x13ec3aa4039801e 0x198c11080530e6e) (w 0x1440a180390dd2 0x37ac2134039801e 0x17a028c6f10c2e 0x82400b405f8072)))) (q (q (q (w 0x19b430786690082 0x19c3d340178cba 0x9dc32740759bca 0x1d44b2857f0c72) (w 0x542b482050142 0x51c2b484dd07c6 0xe4007805f0286 0x5407d8104802b)) (q (w 0x182200ac0390ad2 0x18bc3348671094a 0x1a2c5bf83a48073 0x17e00080770d1e) (w 0x221c1118af91329 0x1e9c321407582fa 0x1d4324866d0f02 0x3c02f81470286))) (q (q (w 0xf6203ac00100ee 0x26ac4ae841517d6 0x5f44108223132a 0x316c1d181470292) (w 0x1dc00a800f00ea 0x11643b940758002 0x174a01cc5030072 0x20633687810f4e)) (q (w 0x20428187b70071 0x206130829e8073 0x1e02057c3a30a0e 0x2be05080af08b2) (w 0x32c4ae8c550155 0xe41d180af10fa 0x134c0a381490286 0x54007800100ea))))))) (q (q (q (q (q (q (w 0x287401280fa8073 0xe43a7802d0492 0x1dc0a98025802a 0x1654028402d8002) (w 0xb40a3814902fa 0x1dc0128005001e 0x303c181402d8002 0x134c02981470286)) (q (w 0x4016850106d2 0x940028015001e 0x1a14056821a801f 0x3e0008025001e) (w 0x315200ac0930061 0x85414f40258162 0xe60df829e805b 0xa7a028c1fb053d))) (q (q (w 0x7943ce40758376 0x2ae108829e8127 0xa7a056c1e51169 0x79425540af88ce) (w 0x2ce05c829e8163 0xa7a05ac9bd053d 0x2f9414f40b79976 0x2ee69d829e8173)) (q (w 0xa7a05fcc99053d 0x173414f40c38426 0x32e165829e818f 0x90a068c5bd053d) (w 0x24414f40d583ca 0x35e08e829e8123 0xa7a06dc2b5053d 0x1ac14f40df9982)))) (q (q (q (w 0x4e0f2801280d7 0xa7a072c2df053d 0x2c0014035806a 0x17c06e80d681d3) (w 0x24c02983ee81af 0x3c074856f01ae 0x3be29a819681af 0x139a07ac3330e2d)) (q (w 0x3f602f800f0252 0x26aa030c12900c1 0x3bc6b0826f1216 0x3d43b6406180c2) (w 0x1c7a077c74b110e 0x3f403040f580e6 0x35c02f800f01d2 0x3c074856f01de))) (q (q (w 0x3a42b783ef01ae 0x18606b8535001e 0x394074856f04d1 0x4a402f806101ba) (w 0x364c0be405f801e 0x59c21740d78a1a 0x1406b805e81cb 0x3c074856f00c2)) (q (w 0x1861b8862a80bf 0x35e00581291401 0x1a3c2b783330cfd 0x16d409f40ef81d2) (w 0x14041d740fd9136 0x14c341885f01fa 0x1a545bf840501de 0x4342868f0d26))))) (q (q (q (q (w 0x602f800f01d2 0x137402ac3a300a9 0x14c371833301df 0xf2c00240fd8de2) (w 0x3a42b7812901fa 0x1ba4007800100be 0xdc207ec6f70de2 0x22c417804b139a)) (q (w 0x1b8c0728895011a 0x3f441086e70666 0x1b9437486f50de2 0x3a42b7800b01ba) (w 0x396000805f001e 0xd2c03c801d0981 0x3f600581291406 0x3fa030c4e700c1))) (q (q (w 0x28409d806100f2 0x3a4005812901fa 0x3ec09f805480c3 0x3bc002812900c2) (w 0x17c0078129000a 0x40a02ac0530002 0x15bc02980550996 0x2caa02ac00f01d2)) (q (w 0x4ec1b6862d0b06 0x4a43a281670142 0x3c074800100be 0x59c000406180aa) (w 0x3be23c861c80f3 0x3bc59580d30bc9 0x1e4050813b0566 0x3a42b7812900c2)))) (q (q (q (w 0x394000805f001e 0x20bc025406180aa 0x1cfc397808d0116 0x1840108507112a) (w 0xd402a80e90016 0x17c000800f0252 0x4fc04b404b81ba 0xd4025874f0a0e)) (q (w 0x3c09480dd000a 0x154410800100be 0x154410805c806b 0x8401680b68097) (w 0x4a4025850d0043 0x17601a8001001e 0x132c02e847b0295 0x3c074856f006a))) (q (q (w 0x3384010403581ca 0x400781290096 0x15406e82f9006a 0x29a000c03b006a) (w 0x141c1b6400f828a 0xd6056817c8043 0x33201dc50d07c1 0x210c5c6404b86f6)) (q (w 0x144c17540558d92 0x13e02786cc80bb 0x202fc2910001 0x79c00040618196) (w 0x22e6bc810700f3 0x25e2aa812f0185 0x205bc8fb0001 0x2bc0004097812e)))))) (q (q (q (q (q (w 0x30e1148000815f 0x2065c2b90001 0x3cc00040cd836e 0x3ae075800081cb) (w 0x2077c0f10001 0x39c00040ed81da 0x3c615e800081cf 0x2079c2a70001)) (q (w 0x1d400040fb8556 0x3f60da800080eb 0x207fca210001 0x301c0004103936a) (w 0x41e4d88000820b 0x2085c8ab0001 0x5a4000410d9372 0x2e605c8000821f))) (q (q (w 0x2088c1570001 0x173c0004115881a 0x2ee05d80008237 0x208ec9130001) (w 0x16c00040bf817e 0xde01b800080b7 0x2036c06d0001 0x1574000411f9672)) (q (w 0x4c62b28000824b 0x2068c0d10001 0x24400041358a6e 0x4de3d480008123) (w 0x209ec9610001 0x211c000413f83ae 0x17e02f80da8283 0x2013c0270001)))) (q (q (q (w 0xf1c00040898112 0x23140ac87708003 0x76c04340db90fa 0x24146858d990462) (w 0x50e36582f2810f 0xb6a02ac0550db1 0x22e0458079091a 0x10ca0a1c0790286)) (q (w 0x20741d6843d1582 0x36640ed838f0ff2 0x24146b48d0b03aa 0x22c00186cb0286) (w 0x25a045c07900a6 0x161c03940f781ee 0x2dc07b8c7b0ce2 0x1d401187db0296))) (q (q (w 0x8e06e808b00f2 0x1e63aa81090e41 0x8c3ed87e507a9 0x32045c3cf0102) (w 0x3601180391376 0x1c4a015c5350055 0xa5c02840e181c2 0x35b435880810972)) (q (w 0x8c059802b1376 0x24403085350fca 0x4b2006c00d026e 0x2ac05a402b81ce) (w 0xe4098806b1802 0xa4045800d1242 0x18429a87e50046 0x8e29a8958801b))))) (q (q (q (q (w 0x3606880dd0019 0x1cfa01cc07501f5 0x231423981b313be 0x1d40834051880a) (w 0x18406f807080c3 0x1d405780390186 0x37c0874039801a 0x1f4223861280c3)) (q (w 0x360a035c0a102fa 0x1f66cb883d1542 0x22e05080970295 0x4340638b2d070d) (w 0x3403080bb023e 0xe2048c07500c3 0x6c02d409781ca 0xdc0658c008037))) (q (q (w 0xe400d892100b7 0x17c40e807e8037 0x2fc016887d117a 0x15041da80e70036) (w 0x6e01c8091012e 0x65400180e700d5 0xed401c80d3001a 0x25c00d85430752)) (q (w 0xed400d85430812 0x184073808a8037 0x17e01c801b00ea 0x16c171802d0055) (w 0x37c01b80810172 0x1d401c8129001a 0x17c204401b8036 0x6e00d83b50a86)))) (q (q (q (w 0x37c098803700e1 0x37400d8075001a 0x1b3c58686c8801b 0x2294253401b8db2) (w 0x36068800c8057 0xb614681511acd 0xde0068d790201 0xe622180831511)) (q (w 0xda02dc1010019 0xd40064037844e 0x1862b4804880bf 0x5f2035c00d19c2) (w 0x3203ac69512d2 0x1fe1138569038a 0x14c39f80390e9d 0x141c3ae877f0922))) (q (q (w 0x89c00684cb00c2 0x15a4006803500fe 0x17201ac06b044e 0x3436486df0b0a) (w 0x3640064039806a 0xc2b386df0b0a 0xa7401b8039057e 0x46a01ac0dd006a)) (q (w 0x159c02440378692 0x338401cc03501d2 0x1760298049801a 0x3a42cc802101c5) (w 0xe407f80128043 0xd4006802101e2 0x1614062402180ba 0x8434780e90d2a))))))))) (q (q (q (q (q (q (q (w 0x1b4010c00d006a 0x49c0078122806b 0x3b4010400f808a 0xd606e80348073) (w 0x150c00280b10075 0x37400680350752 0x29a01cc0390092 0x37451c8141028e)) (q (w 0xd42a1805e8077 0x3b401c80030ace 0x28c0ec40218042 0xe61bd810a806b) (w 0x412013c021004d 0x177408e40498962 0x26ec3df848b0092 0x1d2a024c53300b2))) (q (q (w 0x16632087530542 0x8ac006405d801a 0x8c400a811880c3 0x1ae07780d6802b) (w 0xda036c0ad0051 0x216c4e040378746 0xde010803680ff 0x1ac40f182a1043d)) (q (w 0x78c46d835c8103 0x19943204083843e 0x11b41b2408b8c76 0x192c01083a318b6) (w 0x69c62a89650116 0x8401a87e30006 0x8401c403581ba 0x87c13b82ce8123)))) (q (q (q (w 0x34047806111b6 0x307c04880c10fca 0x37401a87e5001a 0x1a4c57c8684812f) (w 0xd404b86310d16 0x13a04bc0210112 0x843f280970226 0x3401a8c1f01ba)) (q (w 0x1b5467386ce812f 0x237a051c6c90c6a 0x1d2c3b887f30b36 0x1c7a053c39f0ee6) (w 0x5f40538cd506ba 0x1902053c00d183e 0x18ec326864503e6 0x18c2053c0dd014e))) (q (q (w 0x19e2034c0a700d2 0x1b2c62a80690146 0x37404b8003034e 0x12c6854035806a) (w 0x81c26140699376 0x16c41af85290bf6 0x148c070838f1566 0x12c31f409789da)) (q (w 0x3402180210e46 0xc089802e8097 0xbe010838f04b6 0x25a051c1d500c1) (w 0x1c342118d970ac6 0x12c320409781ba 0x22403480970c9e 0x1401084a31a46))))) (q (q (q (q (w 0x2592025c00d0086 0x3154386808b00ca 0x3402581a70fc6 0x12e010803501ba) (w 0x374025883d0065 0xce00680351a46 0x1b7c36c802f0d9d 0x37401986c90c6a)) (q (w 0xd469180dd00fe 0x98c08c402f801a 0x1f9403082310a66 0x2414386403381ba) (w 0x1f9400680350066 0xd405180dd005e 0x270406e802f0fca 0xd4691802f0fca))) (q (q (w 0xb9a017c0dd001a 0x8c408c8277011e 0xce010802700be 0xd60298a891b05) (w 0x37401984231b2e 0xce01784a3004a 0x374019885b00e9 0xce0068027015a)) (q (w 0x3ac00181a71071 0x190c36686570226 0x1b3c36f86350cb6 0xcc36f86cf006a) (w 0x37401084a3004a 0x2be40f14025805e 0x1fdc02986b1043e 0x840178089004a)))) (q (q (q (w 0x20c029802e8067 0x3740018025001a 0x1f9402d40338066 0xce01980dd004a) (w 0xbc2c480530d99 0x5f406e80330dbe 0x1f9401986d50a22 0x9606e800d004a)) (q (w 0x343425c827713d1 0x35b4358821f03c6 0x9c2d380210072 0x3bc1a58236805f) (w 0x1740178c55004a 0x2040178003004e 0x34013802f0006 0x4640188230805f))) (q (q (w 0x169c0108011011a 0x540014011805e 0x4424640158b4e 0x37401780150092) (w 0x222008c021004a 0x44010800d0506 0x56012811700ee 0x4400680370599)) (q (w 0xbe012811700ee 0x94077803b00c1 0x315401780590d82 0x3403b80150006) (w 0x440128115022e 0xbe07e8106802b 0x9408b807700bd 0x1872008c0150022)))))) (q (q (q (q (q (w 0x122200ac7451c42 0x4606e80250022 0x4ac012c0f101fd 0x4cc08c40318022) (w 0x4c0be8d991a16 0x3a42b7800d0062 0xc606e80110012 0x4e432681e300e5)) (q (w 0x340508093038e 0xc4035811501d2 0xce01380dd0022 0xc400880dd00d5) (w 0xc44dd81968063 0x3a4019800d0026 0x4606e80110012 0x27a009c5f91535))) (q (q (w 0x343410f86b103e6 0xc6001809900c2 0x3a019c42d057d 0x343407c400f81da) (w 0x440228284806b 0x1dfc485871e806f 0xb5c6ac40398ee2 0x41c00f801900e2)) (q (w 0x12c4081812501e6 0x544010837b01ca 0x49403840198022 0x11601080e50077) (w 0x1c01680f111a9 0xbc02280a511ae 0x8405480e5024a 0x1e008815101ba)))) (q (q (q (w 0xde442240198032 0x342d38d991ad2 0x5f404d883c805b 0x3741bd80e5005a) (w 0x1f74013800519c2 0x8400c887d001a 0x8c404e8844805b 0x33840be81d51a16)) (q (w 0x3743f18003001a 0xbc11f80c8805f 0x1400c802d0fc6 0x3740068ce1004e) (w 0x1e04880068033 0x1a4c34782950179 0x3460f86790d16 0xb606e80190fca))) (q (q (w 0x307c0be80dd010d 0xb6c00187e5001a 0x1160108019091a 0x5a003c0dd000e) (w 0x1c5a00bcc1f08b2 0x3ac1d6813f0136 0x5c04c80db01e2 0x21f43f287dd183e)) (q (w 0x374006800701aa 0x1e401680550032 0x1c048800301aa 0x5e00c80dd001a) (w 0x33403882030221 0x4d405b82fd0186 0x4b41328db9080a 0x35400b80c9047a))))) (q (q (q (q (w 0x4401080910006 0x6400680070fba 0x27a003c0dd008a 0x11c60f817d161a) (w 0x27c0be4017983e 0x1f9400b800c8033 0x9400388bd01ba 0xc401380210112)) (q (w 0x3460f8023009e 0x37401380070fca 0xe3c0ef817c802f 0x3d2011c0dd0fca) (w 0x35b40ad4025813e 0x8c01a402d8eda 0x3a40068043005a 0x2504039402381ba))) (q (q (w 0x94011802d8d26 0x1c0068c1f002e 0x1da46b64017804e 0x22f40be8d0d1b7a) (w 0xdaa011c00d19c2 0x346de88db0412 0x18c388403181ba 0x26ec0338018806b)) (q (w 0x3469180dd00fa 0x2240038017000a 0x25433c40198042 0x28400c806e8087) (w 0x26ec02188bd0056 0x6606e8007002e 0x3c400881510321 0x1ec010804d01ce)))) (q (q (q (w 0xd200cc019000e 0x26ec00680190846 0x3740678007002e 0x5c4dd800d1a46) (w 0x7d400a4019800e 0x5643e8d230be6 0x365c41e87231b05 0xbc04480150846)) (q (w 0x1400380dd0042 0x6400687dd002e 0x26ec0068d2300ae 0x32003c007002e) (w 0x1e200ac0dd188e 0x6c002856f047e 0x10e41de843d1252 0x7400f813d1286))) (q (q (w 0x484091800309ce 0x51c01080dd01de 0x3467080070022 0x5f40428d0c800b) (w 0x37401b80030fc6 0x1445e800d19c2 0x48200bc007022a 0x66003801101da)) (q (w 0x26ec0be856f03ed 0x1445e800d19c2 0xc00b8007022a 0x8a00dc0dd0032) (w 0x6400d80270d96 0x45406e8005002e 0x21140394005800e 0x354050813b0c56))))))) (q (q (q (q (w 0xbbc494830b002a 0x4f44168943077a 0x48c273801d003e 0x51c010811501de) (w 0x346708011000e 0x5600280e90016 0x3e00580dd001d 0x3467080270051)) (q (w 0x3a406e80090ade 0x77a00bc005002a 0x660068dbd0082 0x641b880390c55) (w 0x3c43e8017004a 0x338400280e9002a 0x14c002c007001a 0xc2420c8162800f))) (q (q (w 0x82c0088151057e 0x26ec00680ad01ba 0x3e0038005004e 0x22f400280131281) (w 0x34049817d000e 0x11c06e800f0fca 0x3c3f2800d0126 0x24c014800701ba)) (q (w 0x1c00787e5001a 0x401d400f81ba 0x3c446b802101ce 0x3e008800f0003) (w 0x1f8c023812f0059 0x3428380dd0016 0x1c00780e30142 0x1a7a000c0110002)))) (q (q (q (w 0x8404482bf13be 0x144001400f800a 0x12001ca43001e 0x37410580030066) (w 0x9c4dd800d015a 0x9c05689bb051e 0xe0038001001a 0x36f46b6803d0061)) (q (w 0x1c000800d1282 0x24c01f400f8006 0xe001800f001a 0x1f8c006802700d9) (w 0x1c00180dd0016 0x3a41d781b88017 0x1c00583f10126 0xc00480c9047a))) (q (w 0x606e800d0002 0x1400081470281 0x22 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h67 h69 h95 h96 h126 h128 h143
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z1181 u95 95) u119 119),Z2224,Z3816⟩,⟨(R u1 Z421 1),(R u96 Z1421 96),Z2488,Z3970⟩,⟨Z711,Z1768,(R u63 Z2808 63),Z4091⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2006 u111 111),(R (R Z3096 u64 64) u188 188),(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1248,Z2276,Z3911⟩,⟨Z557,(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z4007⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1829 98),Z2872,(R Z4113 u126 126)⟩,⟨(R u82 Z1012 82),Z2041,(R (R Z3199 u64 64) u190 190),(R u82 Z1012 82)⟩⟩,⟨⟨Z310,(R u82 Z1316 82),Z2331,(R Z3931 u112 112)⟩,⟨Z606,(R u96 Z1538 96),Z2665,(R Z4032 u124 124)⟩,⟨Z805,(R u69 Z1887 69),(R (R Z2959 u123 123) u125 125),Z4130⟩,⟨(R u69 Z1069 69),(R (R Z2114 u73 73) u97 97),Z3328,(R u69 Z1069 69)⟩⟩,⟨⟨Z380,Z1369,(R u63 Z2390 63),Z3951⟩,⟨(R u69 Z646 69),(R u128 (R u96 Z1652 96) 128),(R (R Z2748 u119 119) u125 125),Z4051⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R u63 Z3024 63),Z4147⟩,⟨(R u82 Z1121 82),(R u98 Z2161 98),Z3633,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨Z185,Z1192,Z2233,Z3866⟩,⟨(R (R Z509 u66 66) u73 73),Z1428,Z2513,Z3974⟩,⟨Z717,Z1789,(R u63 Z2817 63),(R Z4099 u124 124)⟩,⟨(R u18 Z972 18),Z2011,(R u63 Z3127 63),(R u18 Z972 18)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1268,(R Z2300 u173 173),Z3915⟩,⟨(R (R Z564 u67 67) u73 73),(R Z1498 u125 125),(R Z2619 u179 179),Z4018⟩,⟨Z777,(R u98 Z1839 98),(R (R Z2883 u64 64) u184 184),Z4117⟩,⟨Z1038,(R (R Z2062 u112 112) u120 120),(R u63 Z3238 63),Z1038⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1325 82),Z2341,(R Z3936 u120 120)⟩,⟨Z613,(R u63 Z1568 63),(R (R Z2699 u120 120) u124 124),Z4038⟩,⟨(R u96 Z811 96),(R u69 Z1894 69),Z2965,(R Z4134 u112 112)⟩,⟨(R u18 Z1083 18),(R u34 Z2128 34),Z3493,(R u18 Z1083 18)⟩⟩,⟨⟨Z389,(R (R Z1389 u95 95) u123 123),(R u63 Z2398 63),Z3955⟩,⟨(R u69 Z653 69),(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),(R Z4056 u112 112)⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),(R u63 Z3031 63),(R Z4152 u126 126)⟩,⟨Z1142,(R Z2191 u171 171),Z3641,Z1142⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u96 Z1213 96),Z2240,Z3897⟩,⟨Z519,Z1447,(R (R Z2539 u81 81) u97 97),Z3978⟩,⟨Z721,(R u34 Z1800 34),(R u63 Z2824 63),(R Z4105 u112 112)⟩,⟨(R u82 Z998 82),Z2020,(R u63 Z3137 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u69 Z281 69),(R (R Z1286 u73 73) u81 81),Z2311,Z3919⟩,⟨Z593,Z1509,(R (R Z2642 u119 119) u123 123),Z4024⟩,⟨Z782,Z1852,Z2916,Z4121⟩,⟨(R u69 Z1052 69),Z2067,(R u63 Z3242 63),(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z340 69),(R u82 Z1332 82),Z2364,Z3940⟩,⟨Z617,(R u63 Z1573 63),(R Z2721 u181 181),Z4042⟩,⟨(R u96 Z820 96),(R u34 Z1912 34),Z2978,(R Z4138 u112 112)⟩,⟨(R Z1100 u150 150),(R u98 Z2145 98),Z3506,(R Z1100 u150 150)⟩⟩,⟨⟨Z399,Z1394,Z2446,(R Z3959 u124 124)⟩,⟨Z660,(R u98 Z1736 98),Z2768,(R Z4061 u120 120)⟩,⟨Z935,Z1964,Z3075,(R Z4156 u124 124)⟩,⟨(R Z1155 u151 151),Z2200,Z3697,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u96 Z1225 96),Z2253,Z3906⟩,⟨Z531,(R Z1471 u157 157),(R u34 (R u18 Z2561 18) 34),Z3995⟩,⟨Z735,(R u34 Z1813 34),Z2863,Z4109⟩,⟨(R u82 Z1008 82),Z2028,Z3182,(R u82 Z1008 82)⟩⟩,⟨⟨Z293,(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3926⟩,⟨Z600,(R u96 Z1527 96),Z2652,Z4028⟩,⟨Z790,Z1880,(R Z2935 u185 185),Z4126⟩,⟨(R u69 Z1059 69),Z2093,(R u63 Z3246 63),(R u69 Z1059 69)⟩⟩,⟨⟨(R Z351 u67 67),(R Z1363 u155 155),(R (R Z2379 u112 112) u126 126),Z3945⟩,⟨Z628,(R u128 (R u96 Z1648 96) 128),Z2732,(R Z4046 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),(R (R Z3012 u124 124) u126 126),Z4143⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3585,(R u82 Z1109 82)⟩⟩,⟨⟨Z403,Z1410,(R (R Z2458 u64 64) u176 176),Z3964⟩,⟨(R Z694 u142 142),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,Z4079⟩,⟨Z950,(R Z1983 u167 167),Z3087,(R Z4160 u124 124)⟩,⟨(R Z1176 u95 95),(R (R Z2219 u111 111) u123 123),Z3774,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1182,Z2228,Z3823⟩,⟨Z459,Z1423,Z2499,Z3971⟩,⟨Z714,Z1777,(R u63 Z2811 63),Z4093⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),(R (R Z3097 u64 64) u188 188),(R Z4165 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1260,Z2282,Z3912⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1495 u95 95) u125 125),Z2594,(R Z4009 u120 120)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1836 98),Z2878,Z4114⟩,⟨Z1021,Z2044,(R (R Z3200 u64 64) u190 190),Z1021⟩⟩,⟨⟨Z320,(R u82 Z1319 82),Z2332,Z3933⟩,⟨Z607,(R u96 Z1540 96),Z2671,(R Z4033 u126 126)⟩,⟨(R u96 Z806 96),(R u69 Z1888 69),(R (R Z2960 u123 123) u125 125),(R Z4131 u124 124)⟩,⟨(R Z1071 u81 81),(R (R Z2115 u73 73) u97 97),Z3378,(R Z1071 u81 81)⟩⟩,⟨⟨Z382,Z1370,(R u63 Z2392 63),(R Z3952 u112 112)⟩,⟨Z647,(R u96 (R Z1653 u95 95) 96),(R Z2749 u119 119),Z4053⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),(R u63 Z3025 63),Z4148⟩,⟨Z1126,(R u98 Z2163 98),Z3635,Z1126⟩⟩⟩,⟨⟨⟨Z186,Z1198,Z2235,Z3868⟩,⟨(R (R Z510 u66 66) u73 73),(R u96 Z1432 96),Z2525,Z3975⟩,⟨Z718,(R (R Z1794 u67 67) u97 97),(R u63 Z2820 63),(R Z4101 u126 126)⟩,⟨(R u18 Z981 18),Z2013,(R u63 Z3128 63),(R u18 Z981 18)⟩⟩,⟨⟨(R u69 Z275 69),Z1274,(R Z2302 u173 173),(R Z3916 u124 124)⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),(R Z2620 u179 179),Z4020⟩,⟨Z778,(R u98 Z1840 98),(R (R Z2884 u64 64) u184 184),Z4118⟩,⟨(R Z1044 u5 5),(R (R Z2063 u112 112) u120 120),(R u63 Z3239 63),(R Z1044 u5 5)⟩⟩,⟨⟨Z334,(R u82 Z1328 82),Z2343,Z3937⟩,⟨Z614,(R u63 Z1569 63),Z2700,Z4039⟩,⟨Z814,(R u69 Z1898 69),Z2966,(R Z4135 u112 112)⟩,⟨(R u18 Z1087 18),(R u34 Z2131 34),Z3495,(R u18 Z1087 18)⟩⟩,⟨⟨Z391,(R (R Z1390 u95 95) u123 123),(R u63 Z2399 63),Z3956⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),Z2753,Z4058⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1955,(R u63 Z3035 63),Z4153⟩,⟨(R Z1151 u151 151),(R Z2193 u171 171),Z3644,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1214,Z2241,Z3900⟩,⟨Z522,Z1465,(R u34 (R u18 Z2551 18) 34),(R Z3979 u124 124)⟩,⟨Z722,(R u34 Z1801 34),(R u63 Z2826 63),Z4106⟩,⟨(R u82 Z999 82),Z2021,(R u63 Z3138 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1287 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3922⟩,⟨Z594,Z1510,(R (R Z2645 u119 119) u123 123),(R Z4025 u112 112)⟩,⟨Z784,Z1866,Z2919,(R Z4122 u124 124)⟩,⟨Z1053,Z2076,(R u63 Z3243 63),Z1053⟩⟩,⟨⟨(R u69 Z341 69),Z1337,(R (R Z2376 u112 112) u126 126),Z3941⟩,⟨Z618,(R u128 (R u96 Z1645 96) 128),(R Z2722 u181 181),Z4043⟩,⟨(R Z825 u112 112),(R u34 Z1916 34),Z2989,(R (R Z4139 u112 112) u124 124)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3525,(R u82 Z1103 82)⟩⟩,⟨⟨Z400,Z1398,Z2450,(R Z3960 u126 126)⟩,⟨(R u69 Z664 69),(R u98 Z1737 98),Z2773,Z4062⟩,⟨Z940,Z1970,Z3079,(R Z4157 u126 126)⟩,⟨Z1156,Z2205,Z3756,Z1156⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z1231 u120 120),Z2258,Z3907⟩,⟨Z544,(R Z1473 u157 157),(R u98 (R u82 Z2577 82) 98),(R Z3999 u112 112)⟩,⟨Z751,(R u98 Z1826 98),Z2865,(R Z4110 u120 120)⟩,⟨(R u82 Z1009 82),Z2030,Z3183,(R u82 Z1009 82)⟩⟩,⟨⟨Z300,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3928⟩,⟨Z601,(R u96 Z1528 96),Z2653,Z4029⟩,⟨Z792,Z1881,(R Z2938 u185 185),Z4127⟩,⟨(R u69 Z1063 69),Z2096,(R (R (R u63 Z3247 63) u64 64) u191 191),(R u69 Z1063 69)⟩⟩,⟨⟨Z353,(R Z1364 u155 155),(R (R Z2381 u112 112) u126 126),Z3947⟩,⟨Z630,(R u96 Z1649 96),Z2733,Z4047⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),(R (R Z3017 u124 124) u126 126),Z4144⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3603,(R u82 Z1113 82)⟩⟩,⟨⟨Z404,Z1414,(R (R Z2459 u64 64) u176 176),Z3965⟩,⟨Z702,Z1746,(R (R Z2800 u120 120) u126 126),Z4081⟩,⟨Z952,(R Z1984 u167 167),(R (R Z3092 u64 64) u188 188),(R Z4161 u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3799,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z1186,Z2229,Z3848⟩,⟨Z497,(R u96 Z1425 96),Z2511,(R Z3972 u112 112)⟩,⟨Z715,Z1778,(R u63 Z2814 63),(R Z4095 u120 120)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),(R u63 Z3125 63),(R Z4166 u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1262,(R Z2297 u173 173),Z3913⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1496 u95 95) u125 125),(R Z2615 u179 179),(R Z4013 u124 124)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1837 98),(R (R Z2880 u64 64) u184 184),(R Z4115 u112 112)⟩,⟨Z1023,(R (R Z2058 u112 112) u120 120),(R (R Z3201 u64 64) u190 190),Z1023⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1322 82),Z2333,Z3934⟩,⟨Z611,(R Z1551 u126 126),Z2683,Z4034⟩,⟨Z808,Z1892,(R (R Z2961 u123 123) u125 125),(R Z4132 u126 126)⟩,⟨Z1076,Z2117,Z3488,Z1076⟩⟩,⟨⟨Z385,Z1375,(R u63 Z2394 63),Z3953⟩,⟨Z648,(R u34 (R u1 Z1663 1) 34),(R (R Z2750 u119 119) u125 125),Z4054⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R u63 Z3029 63),(R Z4149 u124 124)⟩,⟨Z1129,Z2170,Z3637,Z1129⟩⟩⟩,⟨⟨⟨Z187,(R u96 Z1210 96),Z2236,Z3895⟩,⟨Z512,(R u96 Z1437 96),(R (R Z2537 u81 81) u97 97),Z3976⟩,⟨Z719,(R (R Z1795 u67 67) u97 97),(R u63 Z2821 63),Z4103⟩,⟨(R u18 Z983 18),Z2016,(R u63 Z3135 63),(R u18 Z983 18)⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1282 u73 73) u81 81),Z2307,(R Z3917 u126 126)⟩,⟨(R Z588 u140 140),Z1500,Z2636,Z4022⟩,⟨Z779,(R u98 Z1841 98),(R (R Z2885 u64 64) u184 184),Z4119⟩,⟨(R Z1048 u5 5),Z2064,(R u63 Z3240 63),(R Z1048 u5 5)⟩⟩,⟨⟨Z335,(R u82 Z1329 82),Z2345,(R Z3938 u124 124)⟩,⟨Z615,(R u63 Z1571 63),Z2709,Z4040⟩,⟨(R u96 Z815 96),Z1905,Z2969,(R Z4136 u112 112)⟩,⟨(R u18 Z1089 18),(R u34 Z2132 34),Z3496,(R u18 Z1089 18)⟩⟩,⟨⟨Z395,(R (R Z1392 u95 95) u123 123),(R u63 Z2401 63),(R Z3957 u120 120)⟩,⟨(R u69 Z658 69),(R u34 (R Z1729 u2 2) 34),Z2755,Z4059⟩,⟨Z917,Z1958,(R u63 Z3036 63),(R Z4154 u120 120)⟩,⟨(R Z1153 u151 151),(R Z2195 u171 171),Z3661,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u96 Z1216 96),Z2242,Z3901⟩,⟨Z524,(R Z1469 u157 157),(R u34 (R u18 Z2557 18) 34),(R Z3980 u126 126)⟩,⟨Z723,(R u34 Z1810 34),Z2860,Z4107⟩,⟨(R u82 Z1000 82),Z2025,(R u63 Z3139 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z287,Z1288,(R Z2324 u111 111),Z3923⟩,⟨Z595,Z1520,(R (R Z2646 u119 119) u123 123),Z4026⟩,⟨Z786,(R Z1874 u5 5),(R Z2933 u185 185),(R Z4123 u126 126)⟩,⟨(R u69 Z1057 69),Z2089,(R u63 Z3244 63),(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z342 69),Z1341,(R Z2377 u112 112),Z3943⟩,⟨Z621,(R u96 Z1646 96),(R Z2724 u181 181),Z4044⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),Z2990,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3560,(R u82 Z1107 82)⟩⟩,⟨⟨Z401,Z1403,Z2453,Z3961⟩,⟨(R Z667 u73 73),(R u98 Z1739 98),Z2776,(R Z4063 u124 124)⟩,⟨Z941,(R Z1979 u167 167),Z3085,(R Z4158 u120 120)⟩,⟨Z1158,Z2211,Z3765,Z1158⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1235,(R (R Z2270 u112 112) u124 124),Z3908⟩,⟨Z545,Z1479,(R u98 (R u82 Z2583 82) 98),Z4002⟩,⟨Z752,(R u98 Z1827 98),Z2866,Z4111⟩,⟨(R u82 Z1010 82),Z2031,Z3194,(R u82 Z1010 82)⟩⟩,⟨⟨Z308,(R u18 Z1306 18),Z2329,Z3929⟩,⟨Z604,(R u96 Z1529 96),Z2655,(R Z4030 u120 120)⟩,⟨Z795,(R u69 Z1882 69),Z2947,Z4128⟩,⟨Z1064,Z2102,Z3325,Z1064⟩⟩,⟨⟨Z362,(R Z1366 u155 155),(R u63 Z2385 63),Z3949⟩,⟨Z631,(R u128 (R u96 Z1650 96) 128),Z2745,(R Z4048 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R u63 Z3019 63),(R Z4145 u120 120)⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3613,(R u82 Z1115 82)⟩⟩,⟨⟨Z405,(R Z1415 u32 32),(R (R Z2460 u64 64) u176 176),Z3967⟩,⟨Z703,Z1751,(R (R Z2801 u120 120) u126 126),(R Z4085 u112 112)⟩,⟨Z961,Z1997,(R (R Z3093 u64 64) u188 188),(R Z4162 u120 120)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3800,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z1189,Z2230,Z3854⟩,⟨Z498,(R u96 Z1426 96),Z2512,Z3973⟩,⟨Z716,Z1780,(R u63 Z2815 63),Z4097⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),(R u63 Z3126 63),(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨(R u69 Z244 69),Z1265,(R Z2299 u173 173),(R Z3914 u120 120)⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1497 u95 95) u125 125),(R Z2616 u179 179),Z4017⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1838 98),(R (R Z2881 u64 64) u184 184),Z4116⟩,⟨Z1027,(R (R Z2061 u112 112) u120 120),(R u63 Z3237 63),Z1027⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1323 82),Z2339,Z3935⟩,⟨Z612,(R u63 Z1566 63),(R (R Z2694 u120 120) u124 124),Z4036⟩,⟨(R u96 Z809 96),(R u69 Z1893 69),(R (R Z2964 u123 123) u125 125),(R Z4133 u112 112)⟩,⟨(R u18 Z1081 18),(R u34 Z2122 34),Z3489,(R u18 Z1081 18)⟩⟩,⟨⟨Z386,Z1381,(R u63 Z2396 63),Z3954⟩,⟨(R u69 Z652 69),(R u34 (R u1 Z1666 1) 34),(R Z2751 u125 125),Z4055⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),(R u63 Z3030 63),(R Z4150 u124 124)⟩,⟨Z1130,Z2173,Z3639,Z1130⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1211,Z2239,Z3896⟩,⟨Z518,(R Z1444 u124 124),(R (R Z2538 u81 81) u97 97),(R Z3977 u120 120)⟩,⟨Z720,(R (R Z1796 u67 67) u97 97),(R u63 Z2823 63),Z4104⟩,⟨(R u82 Z997 82),Z2019,(R u63 Z3136 63),(R u82 Z997 82)⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1285 u73 73) u81 81),Z2309,Z3918⟩,⟨Z592,Z1507,(R (R Z2641 u119 119) u123 123),Z4023⟩,⟨Z781,Z1850,Z2912,(R Z4120 u120 120)⟩,⟨Z1051,Z2065,(R u63 Z3241 63),Z1051⟩⟩,⟨⟨Z336,(R u82 Z1331 82),Z2362,(R Z3939 u126 126)⟩,⟨Z616,(R u63 Z1572 63),Z2712,(R Z4041 u112 112)⟩,⟨(R u96 Z817 96),(R u34 Z1910 34),Z2977,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3505,(R u18 Z1094 18)⟩⟩,⟨⟨Z398,(R (R Z1393 u95 95) u123 123),(R u63 Z2402 63),Z3958⟩,⟨(R u69 Z659 69),(R u98 Z1735 98),Z2767,Z4060⟩,⟨Z934,Z1961,(R u63 Z3037 63),Z4155⟩,⟨(R Z1154 u151 151),(R Z2196 u171 171),Z3691,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u96 Z1222 96),Z2243,Z3902⟩,⟨Z529,(R Z1470 u157 157),(R u34 (R u18 Z2560 18) 34),Z3993⟩,⟨Z724,(R u34 Z1811 34),Z2862,Z4108⟩,⟨(R u82 Z1007 82),Z2027,(R u63 Z3140 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z288,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3924⟩,⟨Z599,(R Z1521 u32 32),Z2647,Z4027⟩,⟨Z788,(R Z1877 u5 5),(R Z2934 u185 185),(R Z4124 u112 112)⟩,⟨Z1058,Z2091,(R u63 Z3245 63),Z1058⟩⟩,⟨⟨Z346,Z1356,(R (R Z2378 u112 112) u126 126),Z3944⟩,⟨Z622,(R u128 (R u96 Z1647 96) 128),(R Z2726 u181 181),Z4045⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1922 34),Z3001,Z4142⟩,⟨(R u82 Z1108 82),(R u98 Z2152 98),Z3582,(R u82 Z1108 82)⟩⟩,⟨⟨Z402,Z1404,(R (R Z2456 u64 64) u176 176),Z3963⟩,⟨Z671,(R u98 Z1740 98),Z2778,(R Z4064 u126 126)⟩,⟨Z948,(R Z1982 u167 167),Z3086,Z4159⟩,⟨Z1161,(R (R Z2217 u111 111) u123 123),Z3773,Z1161⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1242,(R (R Z2275 u112 112) u124 124),(R Z3909 u112 112)⟩,⟨Z548,Z1490,(R u98 (R u82 Z2586 82) 98),Z4005⟩,⟨(R Z772 u111 111),(R u98 Z1828 98),Z2871,(R Z4112 u124 124)⟩,⟨(R u82 Z1011 82),Z2034,(R (R Z3198 u64 64) u190 190),(R u82 Z1011 82)⟩⟩,⟨⟨Z309,(R u18 Z1308 18),Z2330,Z3930⟩,⟨Z605,Z1534,Z2664,Z4031⟩,⟨Z804,Z1886,Z2958,(R Z4129 u120 120)⟩,⟨(R u69 Z1065 69),(R (R Z2112 u73 73) u97 97),Z3327,(R u69 Z1065 69)⟩⟩,⟨⟨Z373,(R Z1367 u155 155),(R u63 Z2388 63),Z3950⟩,⟨Z634,(R u128 (R u96 Z1651 96) 128),(R (R Z2747 u119 119) u125 125),(R Z4049 u126 126)⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),(R u63 Z3023 63),(R Z4146 u120 120)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3632,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1420 u32 32),(R (R Z2461 u64 64) u176 176),Z3969⟩,⟨Z705,Z1763,(R (R Z2805 u120 120) u126 126),Z4088⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),(R (R Z3094 u64 64) u188 188),(R (R Z4163 u120 120) u124 124)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2223,Z3813,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
