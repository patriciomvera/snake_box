import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094074931) (lf 576514084926324816) (lf 10201071640)) (node (lf 113259362508934) (lf 614467) (lf 1135039063399416012) (lf 16107044899)) (node (lf 85772310036618) (lf 936862535504150670) (lf 66528440393785) (lf 133054732320846)) (node (lf 3825606697) (lf 4353854988144777674774) (lf 3227941) (lf 3825606697))) (node (node (lf 11208302727) (lf 12416508055) (lf 958565) (lf 10469531676)) (node (lf 12013723795) (lf 117661570228358) (lf 132507057856721) (lf 15435874350)) (node (lf 35736342749213) (lf 132506252353743) (lf 8255332459) (lf 131956025983066)) (node (lf 90068884478223274941366282) (lf 53332287332377) (lf 3162443) (lf 90068884478223274941366282))) (node (node (lf 2885804043) (lf 136901614182553) (lf 136905372803241) (lf 548894)) (node (lf 10256524826167014998022) (lf 113813212455051) (lf 134156727894226) (lf 16241279034)) (node (lf 123705863938201) (lf 133605092925651) (lf 1056887) (lf 16912449637)) (node (lf 15906250925) (lf 15101288653) (lf 3211631) (lf 15906250925))) (node (node (lf 95118293082253) (lf 68723839311925) (lf 1941613) (lf 524323)) (node (lf 828750302635278484) (lf 15906480331) (lf 134706483601589) (lf 14362001475)) (node (lf 1417379) (lf 1745107) (lf 8658034753) (lf 1417379)) (node (lf 62125695688721) (lf 1008926177527169180) (lf 9664225296) (lf 62125695688721)))) (node (node (node (lf 1335431) (lf 12416622771) (lf 15101206689) (lf 123155503644696)) (node (lf 7674566190327676371080) (lf 11953940565911115726914) (lf 7584211047) (lf 16643981347)) (node (lf 1286173) (lf 1712209) (lf 4722911483303528562744) (lf 123159664394326)) (node (lf 12416589993) (lf 14430126230) (lf 3211559) (lf 12416589993))) (node (node (lf 13355835527) (lf 1515577) (lf 128108608643239) (lf 123155772080156)) (node (lf 14161436819) (lf 5973352521) (lf 132506990739632) (lf 16643981358)) (node (lf 53328528793625) (lf 123709085556881) (lf 8255266875) (lf 15033213024)) (node (lf 1053936882281627786) (lf 103972048106303450790821912) (lf 3342667) (lf 1053936882281627786))) (node (node (lf 5033517067) (lf 549472143847866410) (lf 1925227) (lf 15033171998)) (node (lf 10268893319) (lf 120410416439435) (lf 2007157) (lf 13825065024)) (node (lf 123156108116120) (lf 133605361377491) (lf 1007727) (lf 136354877866086)) (node (lf 26941189349391) (lf 14698586269) (lf 3162487) (lf 26941189349391))) (node (node (lf 25840603766799) (lf 139100905906333) (lf 68727060930605) (lf 13825761358)) (node (lf 17044376608787) (lf 1679501) (lf 1117027414004367540) (lf 15704342595)) (node (lf 1482925) (lf 1745045) (lf 3162371) (lf 1482925)) (node (lf 132503030800529) (lf 1135030265628426396) (lf 123154966773776) (lf 132503030800529)))) (node (node (node (lf 89070240874630) (lf 12416622741) (lf 106993846205060452603936802) (lf 133051108442136)) (node (lf 7674638256168252833928) (lf 56630151028807) (lf 7449960527) (lf 475182)) (node (lf 17044242358287) (lf 53331750412305) (lf 136905574121656) (lf 131955757547606)) (node (lf 15637881001) (lf 53332287348821) (lf 3350935) (lf 15637881001))) (node (node (lf 7305658333200028598407) (lf 66524816023593) (lf 127558852821158) (lf 133051376877596)) (node (lf 117108525703317) (lf 58829979639883) (lf 1085497268139327664) (lf 13825065018)) (node (lf 18143888220177) (lf 1080978823360118928) (lf 576529479968391276) (lf 133055940280416)) (node (lf 4094009387) (lf 549490837693218842) (lf 3211609) (lf 4094009387))) (node (node (lf 13624270987) (lf 1548349) (lf 4501501008774590709802) (lf 16107044894)) (node (lf 14429642887) (lf 981897982156300426) (lf 68727597867061) (lf 827456)) (node (lf 417827) (lf 981902380739747986) (lf 909407) (lf 136355146301546)) (node (lf 495422350444249102) (lf 16980386005) (lf 3342715) (lf 495422350444249102))) (node (node (lf 43433863536651) (lf 138551150084252) (lf 132507057873101) (lf 14631067738)) (node (lf 32437539397651) (lf 4058707078566841499718) (lf 8121147495) (lf 16912449603)) (node (lf 56628003266567) (lf 48934106587159) (lf 3293443) (lf 56628003266567)) (node (lf 1466419) (lf 6510338079) (lf 133050571571216) (lf 1466419)))) (node (node (node (lf 4764852231) (lf 1515699) (lf 133056343859362) (lf 10940022812)) (node (lf 5570224147) (lf 127008023109831) (lf 7449731119) (lf 14362001454)) (node (lf 423355409148067854) (lf 62128917192721) (lf 8389615731) (lf 123159932829786)) (node (lf 58827831877675) (lf 53332287348761) (lf 3260741) (lf 58827831877675))) (node (node (lf 92368641532038) (lf 12416524441) (lf 66528037642343) (lf 1335326)) (node (lf 17044108140551) (lf 99740291179273090748661770) (lf 4501537041969656250418) (lf 827450)) (node (lf 35736342700049) (lf 63228026183699) (lf 16980549869) (lf 15704342629)) (node (lf 12684992683) (lf 14698504347) (lf 3309923) (lf 12684992683))) (node (node (lf 7453250302387237781643) (lf 68723839311931) (lf 129758144512170) (lf 376867)) (node (lf 3246771085906328846344) (lf 5436448843) (lf 136905641320661) (lf 16241279040)) (node (lf 1466531) (lf 1744981) (lf 8658067553) (lf 138554572243056)) (node (lf 35737416622121) (lf 16980385949) (lf 10939924496) (lf 35737416622121))) (node (node (lf 113809185431691) (lf 576496490458316832) (lf 139104396091597) (lf 15435874339)) (node (lf 32437673615371) (lf 114912858300615) (lf 7986798679) (lf 13825253454)) (node (lf 15503515783) (lf 47834326425623) (lf 3162391) (lf 15503515783)) (node (lf 16308920467) (lf 6376054863) (lf 10200793112) (lf 16308920467))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852171315) (lf 576514084926324768) (lf 113259898847256)) (node (lf 113259295359110) (lf 680003) (lf 1135037413930401964) (lf 16107462768)) (node (lf 119857237680274) (lf 114363102478478) (lf 66528440164409) (lf 136353267253326)) (node (lf 11879653543) (lf 4353854987594686316566) (lf 3309861) (lf 11879653543))) (node (node (lf 13355786375) (lf 1466519) (lf 1892455) (lf 113260167282716)) (node (lf 14161207443) (lf 126457663250566) (lf 132507057856689) (lf 15704342574)) (node (lf 53328528793629) (lf 123709085573265) (lf 8255332443) (lf 133055537627226)) (node (lf 129204227498123) (lf 66526963769417) (lf 3195211) (lf 129204227498123))) (node (node (lf 5033287691) (lf 33539064422427) (lf 131957033582760) (lf 13825064990)) (node (lf 10256777027746147745798) (lf 129207314784459) (lf 134156727894194) (lf 16643981370)) (node (lf 123705863938193) (lf 118211795902611) (lf 1056879) (lf 128658296356966)) (node (lf 15906349229) (lf 16980386011) (lf 3285391) (lf 15906349229))) (node (node (lf 112710479126669) (lf 68723839311917) (lf 68727060930667) (lf 1335360)) (node (lf 828746454143238280) (lf 1712333) (lf 139104933028053) (lf 14630469699)) (node (lf 1482915) (lf 16443416787) (lf 8657969249) (lf 1482915)) (node (lf 62126769446953) (lf 1135030266031145116) (lf 113259361976336) (lf 62126769446953)))) (node (node (node (lf 1204363) (lf 12685058227) (lf 15101198496) (lf 126454038577176)) (node (lf 7674638247921714299016) (lf 1745101) (lf 7584211023) (lf 16644333688)) (node (lf 33537319477275) (lf 53331750412365) (lf 4722911483302723125304) (lf 14362124374)) (node (lf 11879653513) (lf 118211594469526) (lf 3244331) (lf 11879653513))) (node (node (lf 11208417415) (lf 35737953542169) (lf 128108608413863) (lf 126454307012636)) (node (lf 7748434236364146507923) (lf 7047159881) (lf 1085497268139327664) (lf 16912449582)) (node (lf 35736342749201) (lf 132505178579089) (lf 8255135803) (lf 126458870415456)) (node (lf 128654337392778) (lf 1794139) (lf 3277139) (lf 128654337392778))) (node (node (lf 13624254603) (lf 549472143847866394) (lf 4501501009324950700106) (lf 827422)) (node (lf 118207768879239) (lf 129206509461643) (lf 68727597867123) (lf 14362001472)) (node (lf 1335331) (lf 120410953375891) (lf 1007711) (lf 138553901154406)) (node (lf 61026184060943) (lf 16980336845) (lf 3252619) (lf 61026184060943))) (node (node (lf 43432789811215) (lf 103915929829532) (lf 110016382146554406048989228) (lf 14362001443)) (node (lf 17044376608779) (lf 15906480269) (lf 1135041812513849524) (lf 16107044931)) (node (lf 98967590600866) (lf 16443416725) (lf 3187075) (lf 98967590600866)) (node (lf 97318323159184) (lf 6510338139) (lf 126453501706256) (lf 97318323159184)))) (node (node (node (lf 1105927) (lf 16443187381) (lf 106994141352965631956762658) (lf 136349643374616)) (node (lf 1812111379) (lf 56630687948871) (lf 7449960495) (lf 524334)) (node (lf 423355959239458838) (lf 62127843434513) (lf 16712106168) (lf 133055269191766)) (node (lf 15637749897) (lf 66526426882133) (lf 3178821) (lf 15637749897))) (node (node (lf 9740205152083120300038) (lf 66524816023577) (lf 127558852591782) (lf 136349911810076)) (node (lf 954862087519248530) (lf 50033081278475) (lf 1990771) (lf 14362001466)) (node (lf 35736342732825) (lf 1080987069898653840) (lf 4722929499901061333052) (lf 136354475212896)) (node (lf 4094042157) (lf 4501428942383386017818) (lf 3277145) (lf 4094042157))) (node (node (lf 11476885643) (lf 35738222026805) (lf 130307900334283) (lf 16241279006)) (node (lf 963853893275631750) (lf 1053955576194228362) (lf 112434528969722038816768052) (lf 15435874368)) (node (lf 811043) (lf 1089988771796639890) (lf 576527830432464990) (lf 138554169589866)) (node (lf 495421800352890894) (lf 15101239453) (lf 83572547584016) (lf 495421800352890894))) (node (node (lf 25840603750407) (lf 35738222010417) (lf 132507057873069) (lf 15033172003)) (node (lf 50031738724379) (lf 4058707078566841499662) (lf 8121147479) (lf 117661569302606)) (node (lf 10847144904496058220550) (lf 65426915254343) (lf 3326211) (lf 10847144904496058220550)) (node (lf 63225878454323) (lf 6376087639) (lf 136349106503696) (lf 63225878454323)))) (node (node (node (lf 2617434119) (lf 12416606359) (lf 133056612294818) (lf 10469359644)) (node (lf 3422773267) (lf 118211393151111) (lf 110620845065368920025317422) (lf 14630469678)) (node (lf 1318945) (lf 123709085573325) (lf 8389615723) (lf 14630559834)) (node (lf 32438747488267) (lf 66526426882121) (lf 3293509) (lf 32438747488267))) (node (node (lf 92369178402950) (lf 16711622825) (lf 136905372803303) (lf 376862)) (node (lf 47830836387863) (lf 99740291233316286277107722) (lf 134706483716307) (lf 15435874362)) (node (lf 53330676293657) (lf 102158438002440724053245970) (lf 16980484285) (lf 16107044965)) (node (lf 15906218155) (lf 120410684874907) (lf 3178861) (lf 15906218155))) (node (node (lf 86321394720907) (lf 68723570860085) (lf 129758144315562) (lf 1335342)) (node (lf 101715631349911) (lf 7315497035) (lf 136905641320629) (lf 16643981376)) (node (lf 1859747) (lf 5973385299) (lf 8658067521) (lf 136355683172466)) (node (lf 62125695688745) (lf 16980287645) (lf 9664053264) (lf 62125695688745))) (node (node (lf 113809185431687) (lf 576496490458251296) (lf 139104396091565) (lf 15436374118)) (node (lf 50031738740763) (lf 114912858267791) (lf 13798705064518622167126) (lf 126457662455886)) (node (lf 1035920284480454790) (lf 65426781003799) (lf 3277079) (lf 1035920284480454790)) (node (lf 1089970077883973778) (lf 6376054815) (lf 10939990040) (lf 1089970077883973778))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 576514084926259232) (lf 117657945423896)) (node (lf 1187857) (lf 811075) (lf 1135039063399170220) (lf 16241279011)) (node (lf 119857237680266) (lf 114363102445710) (lf 66528305946681) (lf 138552290541646)) (node (lf 11342766217) (lf 118211661586583) (lf 3326245) (lf 11342766217))) (node (node (lf 10134610055) (lf 12013854871) (lf 4353927054535982596166) (lf 117658213859356)) (node (lf 12013756563) (lf 126458200121478) (lf 132506789224625) (lf 16107044910)) (node (lf 18144022437905) (lf 132505178595473) (lf 8255332411) (lf 136354072559706)) (node (lf 94569476931722) (lf 53332287234073) (lf 3244363) (lf 94569476931722))) (node (node (lf 2885902347) (lf 67624059232299) (lf 136355080093864) (lf 14362001438)) (node (lf 10268893331) (lf 129206375243915) (lf 134156727763122) (lf 16912449594)) (node (lf 123705863905425) (lf 133605361361107) (lf 1056863) (lf 131956831289446)) (node (lf 15906218125) (lf 15101288605) (lf 3277173) (lf 15906218125))) (node (node (lf 918820095555379338) (lf 68723839311901) (lf 68726792478797) (lf 1335363)) (node (lf 828750302635278472) (lf 15906513101) (lf 139104933028021) (lf 15033172035)) (node (lf 1417385) (lf 14295916693) (lf 8657969217) (lf 1417385)) (node (lf 62126769446929) (lf 1135030266031079580) (lf 117657408552976) (lf 62126769446929)))) (node (node (node (lf 1335435) (lf 16443154611) (lf 1859683) (lf 128653061865496)) (node (lf 7674638256168252850316) (lf 1736908) (lf 7584210991) (lf 16912449571)) (node (lf 6936696433977169445004) (lf 62127843434569) (lf 136905641238713) (lf 126458199326806)) (node (lf 15637815465) (lf 14430027926) (lf 3162419) (lf 15637815465))) (node (node (lf 13355901063) (lf 66524816023605) (lf 127008828350631) (lf 128653330300956)) (node (lf 86321931657363) (lf 1663051) (lf 132506990543024) (lf 524346)) (node (lf 53328528793617) (lf 132506252353681) (lf 114248065300118170422165562) (lf 128657893703776)) (node (lf 1417261) (lf 549490837693284426) (lf 3342675) (lf 1417261))) (node (node (lf 10403045515) (lf 549472143847800858) (lf 4501501009324950700074) (lf 15435874334)) (node (lf 14429659287) (lf 129207314768011) (lf 68727329415253) (lf 14630469696)) (node (lf 319523) (lf 133605092909203) (lf 974959) (lf 131957099724906)) (node (lf 495422350444281894) (lf 14698520733) (lf 3187075) (lf 495422350444281894))) (node (node (lf 43433863553039) (lf 138551150149804) (lf 110016824881924623227781164) (lf 14362632278)) (node (lf 32437673631771) (lf 1695823) (lf 1135043461982617780) (lf 16241279043)) (node (lf 1368103) (lf 1761367) (lf 3227907) (lf 1368103)) (node (lf 131953275011216) (lf 6510338135) (lf 128652524994576) (lf 131953275011216)))) (node (node (node (lf 1543626759) (lf 16443220149) (lf 133606435250403) (lf 138548666662936)) (node (lf 1812127763) (lf 98531217785703672605851654) (lf 7449927759) (lf 548910)) (node (lf 423355959239458830) (lf 62128917192781) (lf 136905574121656) (lf 136353804124246)) (node (lf 8560118009301034123400) (lf 53332287348809) (lf 3195205) (lf 8560118009301034123400))) (node (node (lf 84122371432583) (lf 12416622745) (lf 127008761233574) (lf 138548935098396)) (node (lf 1237015) (lf 58829979607051) (lf 65428794531891) (lf 14630469690)) (node (lf 35736342732817) (lf 1728595) (lf 576529479968391228) (lf 138553498501216)) (node (lf 7315365933) (lf 14698569931) (lf 3318163) (lf 7315365933))) (node (node (lf 13624369291) (lf 35738222026797) (lf 130307900137643) (lf 16643981342)) (node (lf 1253401) (lf 1053962173263995018) (lf 112434676557187076642734132) (lf 15704342592)) (node (lf 1368227) (lf 1089990970819895442) (lf 8658067577) (lf 133057014022256)) (node (lf 1450033) (lf 16980385997) (lf 85771570872336) (lf 1450033))) (node (node (lf 43432789794823) (lf 35738221944865) (lf 139104127639757) (lf 15033720928)) (node (lf 32437673615379) (lf 4058707078566841466894) (lf 7986896999) (lf 119860592590926)) (node (lf 15503532199) (lf 48934106488855) (lf 3350935) (lf 15503532199)) (node (lf 11289920812058490978322) (lf 6376087631) (lf 138548129792016) (lf 11289920812058490978322)))) (node (node (node (lf 4764917767) (lf 1515687) (lf 827491) (lf 10469457948)) (node (lf 5570256915) (lf 127007486173319) (lf 1974385) (lf 15033172014)) (node (lf 18144022470681) (lf 132505178595533) (lf 8389615707) (lf 126458467762266)) (node (lf 58827831894059) (lf 66526426882073) (lf 3342661) (lf 58827831894059))) (node (node (lf 1138699) (lf 16711622809) (lf 132506789404841) (lf 475166)) (node (lf 47830836371475) (lf 120410416455883) (lf 134706483716275) (lf 15704342586)) (node (lf 53330676293649) (lf 102158438020455122562727954) (lf 139104597409980) (lf 16241279077)) (node (lf 12685025453) (lf 120410617757850) (lf 3244397) (lf 12685025453))) (node (node (lf 95117487743115) (lf 68723570860077) (lf 1062978719843958954) (lf 475171)) (node (lf 6789122479188201341064) (lf 14027432139) (lf 139104664576213) (lf 16912449600)) (node (lf 10773348927599370633250) (lf 7852433491) (lf 8658034801) (lf 138554706460786)) (node (lf 35737416622097) (lf 16980222109) (lf 9664151568) (lf 35737416622097))) (node (node (lf 79174434898054) (lf 576496490189815840) (lf 132507057627309) (lf 15704342563)) (node (lf 120407060603027) (lf 113813078204559) (lf 2039929) (lf 128656685744206)) (node (lf 3288670247) (lf 4353854988144777773126) (lf 3178789) (lf 3288670247)) (node (lf 1482805) (lf 6375989279) (lf 10200924184) (lf 1482805))))) (node (node (node (node (lf 1204359) (lf 7852236853) (lf 4722803383716452892704) (lf 119856968712216)) (node (lf 97317584773263) (lf 630857) (lf 7584211051) (lf 16241680498)) (node (lf 119857170497674) (lf 113813011087502) (lf 4722911483303528562776) (lf 119861129461846)) (node (lf 15637749927) (lf 14430126278) (lf 3162407) (lf 15637749927))) (node (node (lf 11208351879) (lf 101167016493206) (lf 128108608643271) (lf 119857237147676)) (node (lf 14161240211) (lf 5973286983) (lf 132506990739664) (lf 16241279022)) (node (lf 35736342749209) (lf 132506252353741) (lf 8255266907) (lf 138553095848026)) (node (lf 128654404575394) (lf 66526963769369) (lf 3293515) (lf 128654404575394))) (node (node (lf 5033385995) (lf 67623924883483) (lf 136355549880488) (lf 14630469662)) (node (lf 118207768879251) (lf 129207314800843) (lf 133605831098546) (lf 548928)) (node (lf 88521156264080) (lf 133604958691475) (lf 1007735) (lf 133056342933606)) (node (lf 8707709976289488486540) (lf 16980336853) (lf 3309941) (lf 8707709976289488486540))) (node (node (lf 1171471) (lf 139100905971869) (lf 68727060930637) (lf 13825064995)) (node (lf 1269787) (lf 1941709) (lf 136905641074869) (lf 15435874371)) (node (lf 1482921) (lf 2007253) (lf 8657838145) (lf 1482921)) (node (lf 132503030833297) (lf 1135026967093543068) (lf 119856431841296) (lf 132503030833297)))) (node (node (node (lf 1335443) (lf 12685090997) (lf 63229100089443) (lf 131951596797976)) (node (lf 7674638256168252850312) (lf 1630279) (lf 7449960551) (lf 16912769148)) (node (lf 18144022421519) (lf 62128917192783) (lf 16712106216) (lf 128657222615126)) (node (lf 12416524425) (lf 118211594469526) (lf 3309875) (lf 12416524425))) (node (node (lf 13356032135) (lf 35737953443865) (lf 127558852821190) (lf 131951865233436)) (node (lf 99516339658901) (lf 50033081294923) (lf 132506722107568) (lf 548922)) (node (lf 53330676293663) (lf 1008921229322190992) (lf 2072701) (lf 131956428636256)) (node (lf 3288703019) (lf 549490837693284378) (lf 3178841) (lf 3288703019))) (node (node (lf 11476787339) (lf 549471593488007194) (lf 4501501009324950503466) (lf 15704342558)) (node (lf 14429642899) (lf 1053962173398221003) (lf 68727597867093) (lf 15033172032)) (node (lf 352291) (lf 133605361344659) (lf 974943) (lf 133056611369066)) (node (lf 495422350444281870) (lf 16980336797) (lf 3219847) (lf 495422350444281870))) (node (node (lf 25840603750411) (lf 138551150149788) (lf 139104396091627) (lf 14630469667)) (node (lf 50029859676187) (lf 44535523139599) (lf 8121147507) (lf 16643981379)) (node (lf 56628003282983) (lf 65426915254355) (lf 3260675) (lf 56628003282983)) (node (lf 131953274978448) (lf 6510338127) (lf 131951059927056) (lf 131953274978448)))) (node (node (node (lf 2617368583) (lf 16443154581) (lf 128658297348258) (lf 10469228572)) (node (lf 3422740499) (lf 98531217821732469624815622) (lf 7449927727) (lf 13825065006)) (node (lf 423355959239426062) (lf 62128917192777) (lf 16712007864) (lf 138552827412566)) (node (lf 1400875) (lf 66526963769431) (lf 3227973) (lf 1400875))) (node (node (lf 92919001391241) (lf 16711622837) (lf 1908841) (lf 286750)) (node (lf 17044108140563) (lf 99739700883462732043010058) (lf 4501537042520553046098) (lf 15033172026)) (node (lf 53330676293661) (lf 63228026216531) (lf 576529479968325692) (lf 15435874405)) (node (lf 11879686315) (lf 14698569883) (lf 3228003) (lf 11879686315))) (node (node (lf 13624500363) (lf 35738222026781) (lf 129758144512202) (lf 16912449566)) (node (lf 48932092846103) (lf 1679437) (lf 139104933028083) (lf 16107044928)) (node (lf 1400995) (lf 1089990970954113170) (lf 8658067569) (lf 136355548954736)) (node (lf 35737416622125) (lf 15101173917) (lf 9663922192) (lf 35737416622125))) (node (node (lf 43433863667727) (lf 576496490458316848) (lf 139104127639725) (lf 1335397)) (node (lf 50029859659795) (lf 4058707078016750108686) (lf 7986896983) (lf 123159127523406)) (node (lf 127004935774343) (lf 65426915254295) (lf 3293449) (lf 127004935774343)) (node (lf 16308936883) (lf 6376087583) (lf 85772107743256) (lf 16308936883)))) (node (node (node (lf 9597689991) (lf 1515671) (lf 893029) (lf 10469507100)) (node (lf 10403111059) (lf 127008023044231) (lf 62129722499121) (lf 827438)) (node (lf 18144022470673) (lf 114912858316945) (lf 8389615675) (lf 128657491050586)) (node (lf 58827831861259) (lf 66526963769429) (lf 3342663) (lf 58827831861259))) (node (node (lf 1812062219) (lf 136901614280857) (lf 136904835915945) (lf 524318)) (node (lf 47830836371463) (lf 129206509478091) (lf 134706483585203) (lf 16107044922)) (node (lf 88521223381137) (lf 120410953392339) (lf 1056891) (lf 16643981413)) (node (lf 11879686285) (lf 15101288661) (lf 3342701) (lf 11879686285))) (node (node (lf 112709673787531) (lf 68723570860061) (lf 129207784521898) (lf 1335354)) (node (lf 720660063086346376) (lf 1679563) (lf 139104664576181) (lf 13825065027)) (node (lf 1384611) (lf 7852466261) (lf 8658034785) (lf 138555109113976)) (node (lf 62126769446959) (lf 1135030266031145164) (lf 9664200720) (lf 62126769446959))) (node (node (lf 113259362508938) (lf 581699) (lf 139104127393965) (lf 15704809578)) (node (lf 120407060603019) (lf 114363102478534) (lf 66528440393817) (lf 131955220676686)) (node (lf 3825541159) (lf 4353854988144777773078) (lf 3195173) (lf 3825541159)) (node (lf 3825639475) (lf 1843297) (lf 10201022488) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a4a3b0c349070d 0x177a3b1c1e103ca 0x1d8e3b185db03be 0xbc23b2c48b05e1) (w 0x1d9e187848b07de 0x1da6244848b0df5 0xe1a3b5c3090605 0x13c4212476d851e)) (q (w 0x1d1424686a08edf 0x122424b86a48ee3 0x1a40e747718ee2 0x1dd60ee827c8ee7) (w 0x44a3bbc3a70c15 0xfac097877981f6 0x1c9432a86c30ef7 0x1cbc1d3860e8efb))) (q (q (w 0x13c03e477f8eae 0x1e0e18f83028f03 0x1dde3a487770e55 0x10ba3c2c0fb0d6d) (w 0x3ec35d4787882a 0x14ac2a947898e3a 0x1d1418c85ea8f17 0x194418c85d68f1b)) (q (w 0x1e4624485528f1f 0xc123c9c187088d 0xc7c1464795804a 0x1e66160828c8f2f) (w 0x9f23cdc4bb08ad 0x95c317479d83be 0x149c29486b48f3f 0x13c4279870c8f43)))) (q (q (q (w 0x121c24787448f47 0x1d2427c87148f4b 0x3ec08a47a78f46 0x191a3d5c12f0f53) (w 0x19223d6c3eb07e2 0x1eb63d6871907ee 0x18f43d7c19d039d 0x4bc09585e88f63)) (q (w 0x15f42e6858c8f67 0x9da2c6c15d03ea 0x84c27647b584b2 0x1ee618e828c8f6f) (w 0x6ec29e47bb8546 0x11bc25347bd8372 0x1f06237845a8f7f 0x102a3e1c4d70989))) (q (q (w 0x19b400847c58642 0x19242b3863e8f8f 0x1f2e1f986468f93 0x1f3607e80ff0021) (w 0x1f3e35a851d0d89 0x1f4635685670d6d 0x1b323e9c55b0e69 0x423eac7190ace)) (q (w 0x1a3c00846718ce2 0x198e33180108faf 0x423ecc6750021 0x15d42ce465f8cbe) (w 0xa323edc5850512 0xbfa1eac3d507a2 0xf0414647dd8532 0x41400581028fbf))))) (q (q (q (q (w 0x41618d828c8207 0xfec38b47e18d92 0xfec37947e38cae 0xfe432247e58c86) (w 0x92a3f2c7e507fa 0x13cc3af47e783e2 0xf2c14647e98e2e 0x1fb624681d08fd7)) (q (w 0x1fbe38484f30e65 0x5aa3f8c5190a69 0x164c144466d8cda 0x1a3e347816a8fe7) (w 0x1fd635984f30d85 0x1fde32284f30ca9 0x1fe6328848b0c85 0x15d60ae85750b09))) (q (q (w 0x19222c2c4d70a25 0xe223fdc3fb07da 0x11e425347fd8696 0x1b6c27786d88fff) (w 0x1b2c27b86d89003 0x201626b84c29007 0x1012403c41508b1 0x155432b480987da)) (q (w 0x156c2aa86da9017 0x203e14c8304901b 0x143a408c337075d 0x159436d481389ae) (w 0x10ec38648158aba 0x11e425648178e22 0x1b3c2af86da9033 0x159c2b087329037)))) (q (q (q (w 0x10ec352481b9036 0xfec34c481d8d42 0x14403e481f8c76 0x1c7a410c30505fe) (w 0x1e863d086bd0a56 0x208e34b83fd0c75 0x1c1a3e5c7cb0c89 0x1f2e3e583fb07ee)) (q (w 0x209632884870c9d 0x209e32684950c85 0x20a632184910c9d 0x20ae32b851f0c79) (w 0x20b612c82570c69 0x18aa417c5190aa5 0x1b02418c6bb04ae 0x1aaa419c63104ae))) (q (q (w 0x1b2241ac61b04ca 0x20e634988378932 0x20ee32a83f70e49 0x4241ec65b0021) (w 0xfc432246698cd2 0x19323fdc7fb0e12 0x193a41fc72b07e2 0x1cb2420c653081e)) (q (w 0x21041f88731081e 0x19d41f886389087 0x21161a183888ceb 0x12a20bdc15502f5) (w 0x12243a64847888a 0x13d43894849891e 0x3b4315484b89f2 0x1a92426c6bb0c9a)))))) (q (q (q (q (q (w 0x1a8a427c74d0926 0x213e427848d090e 0x214634c83970d51 0x214e34e84930e59) (w 0x70e0dc81c308b5 0xcca42ac2e50909 0xa7418248578516 0x216e132827890b3)) (q (w 0x97c42ec19d0499 0x12a4172848290bf 0x6240f54861895e 0x2196231853090c7) (w 0x14da433c1d5039d 0x6740e9486984be 0x21b62e6856890d7 0x21be0ae80030afa))) (q (q (w 0x21c632b84cb0ca9 0x73a439c26504f5 0x21de2a8887583ba 0xa43cc25f0fe1) (w 0x14da2b4c56b0ad2 0xb4182456b88c6 0x21f6152830690f7 0x9ea43fc36107d1)) (q (w 0x94413c488183aa 0x22160ea827c9107 0x1aa2443c40f08a1 0x42444c6c3033a) (w 0x14d2445c025013e 0x22362a5854504be 0x117a20cc15b0831 0x18a2447c05300aa)))) (q (q (q (w 0xb1c183489190f2 0x225623085369127 0x225e027805108bd 0x190a44cc46f08b1) (w 0x192244dc3ef07e2 0x226e44d86f707fa 0x9e244ec7ad058e 0xfc4304489f84ae)) (q (w 0x19c0e748a18bf2 0x22961e387ea9147 0x18ea33ac6750021 0x193a453c69d07e2) (w 0x9ea454c72d07e2 0x118425348ab84a2 0x16862e685a0915b 0xef23efc3bf0fbd))) (q (q (w 0x7742f748af858e 0x22ce0ef88b18d4a 0xa32458c7631161 0x22de1c488b586c2) (w 0xc1a45cc3490779 0x13418148bb8532 0x22fe0678388917b 0xe22460c25f0c3d)) (q (w 0xefc14648c3813e 0x12b40c68444918b 0xa6c1c748c7894e 0x1b341fb863e9193) (w 0x1b3c1f8863e9197 0x233e2308530919b 0x13aa468c19d0d59 0x234e28785170426))))) (q (q (q (q (w 0x7b60f7816503d9 0x23320f7c06d039d 0x64422148cd8fbe 0x232a46ac50f0a26) (w 0xc8417f48cb919a 0x17ee2fd8010919b 0xa24001886d0b25 0x21b61b083888b27)) (q (w 0x102a0afc15f0021 0x1f6c0ae48d785c6 0x236626485348fb7 0x236e34b83f90d31) (w 0x237638380f30c49 0x237e34c83f30d35 0x238634b83ef0d39 0x238e2ac85670db9))) (q (q (w 0xf8e1f1828b07c9 0xe221f2c319080d 0xd9c26048e58692 0x9ea474c34511cf) (w 0xb1c17f48eb84ae 0x23be1cc840291db 0x23c628781910a25 0xef2479c0e70225)) (q (w 0x2ec08948f585be 0x10b420c48f787f6 0xfac2ac855291f3 0x23f6295881091f7) (w 0xabe15782b30b25 0x23da159c4150981 0x156c42d459381da 0x23fe2b0827890b7)))) (q (q (q (w 0x154a480c2e70905 0x118c22549038aca 0xea482c51b090e 0x24260c789078046) (w 0xec2485c43b095d 0xc9c146490d81f6 0xac407783b0921f 0x70448049118a4e)) (q (w 0x452480c4af094e 0x3b4089491380d6 0x174c08f85f6922b 0x23400f803a922f) (w 0xa641c749198122 0x247628e83b09237 0x154a45ec0551179 0x16442d4491f8932))) (q (q (w 0x16a600182b90ae6 0x154a490c2330a15 0x1dc4350892389e2 0x249e23a8456924b) (w 0x1ac08b4929857e 0x24b623786aa9257 0x2354104847302d5 0x1a92497c51311e2)) (q (w 0x24b62ae8555125a 0x10c2498c12911ed 0x24d60ba8933887a 0x5ea49bc4370849) (w 0x4a42fe41838306 0x24ee24a85529273 0x1de4348493d8d42 0x1674144493f8c76))))))) (q (q (q (q (q (q (w 0x250607085fc8b3b 0x24ca4a1c51f0aa5 0x5de0b5848502ee 0x1314499c2230711) (w 0x24fa4a3c4d9128b 0x10e43b7493f8252 0x252e06685fc9293 0x10124a2c3671289)) (q (w 0x1284287494d8612 0xbfc26c88d50943 0x964348494f854a 0x214420049518d26) (w 0xa9417f830912a7 0x14742a9494f929e 0x255e3c5869092ab 0x1a7446689598ee2))) (q (q (w 0x237c15284f9129e 0x1a6c35089450d32 0xfd427c8956929f 0xe1c34c86a1092a) (w 0x1a6c4a786970546 0x256e2068424929f 0x92a4aec4f90aa5 0x1a4428f895f84be)) (q (w 0x1f3430d80e703e2 0xd9c35584c50cb6 0x1f364a783bd078e 0x239a4a7c7710aa5) (w 0x1f363e6896188a6 0x92a4b1c29305e1 0x259e12f896581e6 0x25a61c3802d0711)))) (q (q (q (w 0x14524b5c13b0805 0x257434c496d847a 0x147446f86a112bb 0x25be3e689690d36) (w 0x25c6181802905fd 0x25c44b9c3090801 0x25de11e851292eb 0x232414d8025060d)) (q (w 0x214426c84a092f3 0xc8434e89790802 0x125434b89710612 0x1a844b785510ee2) (w 0xa3c3b7496f8f9a 0x1a6427c895892f7 0x1a843e6846f12d2 0x25bc355896911be))) (q (q (w 0x25664b0869b0f9a 0x1a424b0c2090a25 0x13e4355896f9286 0x25fe34e83ed12fb) (w 0x25fc24a89750d2d 0x25d634e83ed0d42 0x25f61f6897d0d41 0x125425089710d2d)) (q (w 0x25d4428897d0ee2 0xd9c34e89690d32 0x1f3435083bf078e 0x236c4b7497592b2) (w 0x12544b487a70d56 0x130434b84d909ba 0x25644ba8453058e 0x25c23e6c7cd0d42))))) (q (q (q (q (w 0x105447349598642 0x105449747cd8f9a 0x1aa426c84c1098a 0x1f3632d87cd125a) (w 0x24b64b482a3070d 0x154a497c4c90a61 0x25c415249758aae 0x13c0d2497d85fe)) (q (w 0x260649186a892ff 0x1f344c1c2e70519 0x261618784008f9b 0x10fc4c3c1750861) (w 0x262e07d83ae9313 0x26361f586910c76 0xdf24c7c23d0bf9 0x4b431d49918526))) (q (q (w 0x265628e83ac9327 0x260a4cbc51f0d21 0xe741be49998682 0x267615683ac9337) (w 0x25aa4cfc52b0d21 0x26862fe86930732 0x144a4d1c8510805 0x86426149a58432)) (q (w 0x136c0fb84c2934f 0x26ae1cc898e9353 0x14c22cbc5970511 0xbc15049ad89fe) (w 0x10d24d7c42f0862 0x9323c9c42f0f26 0xd844c149b181f6 0x10ec28747cd8f9a)))) (q (q (q (w 0x26d609d84069367 0x17f24dbc77112a9 0xfac066863b127e 0x24e431d493f816a) (w 0x196c00880c71273 0x1aac26b88d49373 0x24fe49f83889377 0xc0c45e888b0711)) (q (w 0x216c349488b8cb6 0xb8c445892c937b 0x24fc34d88f50586 0xfdc08b488b851a) (w 0xf0408d863b0d36 0xafc181840b00ce 0xe2449680b5020a 0x222e146888b0d3a))) (q (q (w 0x1a72127c0fb049d 0x155c2b186ab07aa 0x26de27c89b6927f 0x25f24dfc0350111) (w 0xa3408289c1857e 0x27161e0869a9387 0x13e43b883ed12dd 0x1a9449f888b0d32)) (q (w 0x7dc26243ed8d42 0x236c4db49c789b6 0x1a641f6869d1386 0x1a84352893f1116) (w 0xa341f6869d138a 0x14744c043ed9376 0x1aa42ae83eb1117 0x5a4276493f8d3a)))))) (q (q (q (q (q (w 0x4405281a5098a 0x24fc34d88f500a6 0x196c15f897908b6 0x24fe297828d0f9a) (w 0x10022cdc59b0511 0x24b24c0c30f0aba 0x1dc435286a1127e 0x10344bd493f87da)) (q (w 0xafc18d845705fe 0x1a8435284390ee2 0x131c10684ec92f7 0x25ec49649b78982) (w 0x1aa414687cd127e 0x25cc4be493f87da 0x21444c08697057e 0x1a641f986a90aba))) (q (q (w 0x1a5c149876e92f7 0xa344bd869d1386 0x1a9435484390ee2 0x14bc4db840d0d42) (w 0x25ee49f869907da 0x1a5c46d88511301 0xb8c1e0897d0d3a 0x24fc4bd869b0586)) (q (w 0xfb435486a5051a 0x10343b6876e927f 0xa343e682bf08ae 0x10e43b8892d0d52) (w 0x1a8435283ed0d52 0x13c42ae85068edb 0x15742a9476f8872 0x237c4cf86a909e2)))) (q (q (q (w 0x1aac452869b0eda 0xfb43b886a1127e 0x6dc4bf43ed8d4a 0xc7422d8303095a) (w 0x4ec349476d857e 0x1564496895c927f 0xfd435084950a3a 0xa341f6876d0d2e)) (q (w 0x6924aec65b0f9a 0x115c22c82c5036e 0x1a6427c829312b6 0x129c2568437125a) (w 0x12544ae869d064e 0x1f3432d876d0d2e 0x1db61f6828d0d42 0xe9c1c480c70bf9))) (q (q (w 0x129c220816a92bb 0xb7c171820b0386 0x82e26b84c50a7a 0x238424a855f12ad) (w 0xc7448786970d3a 0x82c35488c709e2 0x1f3432d876d0d56 0x82e1f6828d0d42)) (q (w 0x1a423b6c9610989 0x6dc25648e181f6 0x14c17181a512c3 0xb0c22d865b11ea) (w 0xa341f6820b0d36 0x136446a420b8f9a 0x196e097869287db 0x264c202497b8c76))))) (q (q (q (q (w 0xc24192897f8bb6 0x1a4429589649303 0x14f41ed82510c36 0x26ee4d284c492cb) (w 0x272e10589c989b2 0xe244e6c21f0a25 0x2436295890c939f 0x274629580f30761)) (q (w 0x25ba4e9c973118d 0xd9c10549d5892a 0x2766278894e93af 0x1f344e9851d1249) (w 0xc8446349258d52 0x222a4e9c9550ee2 0x1a42445c6a1092a 0x13c44e949db81e6))) (q (q (w 0x222c34b86a10d52 0x2492445c7cd1396 0x272c445869d10a2 0x222c4b286aa9117) (w 0x13140f8820b0f9a 0x275c262893313ae 0x1aa427889d49117 0x29408049258d42)) (q (w 0xf2422d83bd00a6 0xf1c3554965858e 0x1a6c4b28697124a 0x272c10587cd1116) (w 0x236a445c9d7098a 0xfdc31d4925925a 0x25944eac69b13a7 0x275c262888b124a)))) (q (q (q (w 0xb42445c20b0f9a 0x249622c845700ae 0x259634982331295 0x157c35583d10d39) (w 0x272c354888b0aaa 0x48c089420b8416 0x272e16f828c9117 0x82c20a845711ce)) (q (w 0xa641c3420b8f9a 0x277621d84a693af 0x23fa4c8c4f91321 0x276c30d49df8466) (w 0x22d410549e1875e 0x105e0ad841693c7 0x106a0fdc15903f5 0x55c0d2441b82b6))) (q (q (w 0x69e0ab81a6834b 0x6aa0d4c1570351 0x53c0d041ab82ae 0xa5e13f82968343) (w 0xae215dc2810575 0xa0415b42b98502 0x135621084d4856f 0x7d2269c42109a5)) (q (w 0x107c23641f582a2 0x11ae20f846a88db 0xcea19ec2830679 0x5340b9433b8506) (w 0xa5613f829482e7 0x1042209c1530825 0x31c422415382a6 0x27961fb87788823)))))))) (q (q (q (q (q (q (q (w 0xf9248ec3eb1239 0xfc43d543e58ac6 0x16360a8858c8f57 0x23ea42fc51f10bd) (w 0xa042d448fb8a3a 0xabe14082ae8b53 0x244a4f3c5670805 0xfac201491387fa)) (q (w 0x27ae1f8811293d3 0x10924f6c5630801 0xfac1d749ef8912 0x20be2ad882e93e3) (w 0xa0bbc00902ed 0x15cc00145718ae2 0x15b62b680028ae7 0x572001c56f0005))) (q (q (w 0x15fc0ae456f8afa 0x15fe2c0815c8afb 0xa220aec58302b9 0x166414445818b2a) (w 0x126e2e0849a8513 0x14b227dc5c909f5 0x17342bc452d8ba2 0x160e2e685868af3)) (q (w 0x168a27dc5cd09f5 0x173c2be45878b9e 0x16062e785808afb 0x15b22cac5cb0b6d) (w 0x172c2bf456d8b96 0x165e2e585968aff 0xa22001c5c30005 0x16d42bb42898b86)))) (q (q (q (w 0x16662da85a68aef 0x166a2b8c5b50ae1 0x16442b9459b8b6a 0x5560aa80108ae7) (w 0x420b1c1630021 0x52c008415b82b6 0x55e0ab80108297 0x420acc1590021)) (q (w 0x1994008416182c2 0x168e33b80108b23 0x422d3c6390021 0x1a1c00845b58cf6) (w 0x170634180108b6f 0x422e1c6190021 0x19fc00845c98d16 0x462ec80108b97))) (q (q (w 0x5aa004c00902d5 0x3c0b5400d801a 0x5ae1428412801f 0x5aa0a9c28502a5) (w 0x10740a9416b883a 0x104e2ad87b482a7 0x164a2e6c3f71219 0x15644f44593823a)) (q (w 0x17461f988fc8b9f 0x26422ecc55d1359 0x156c349461987f2 0x199616f84568c73) (w 0x278233bc9db075d 0xf54355851d07ae 0x19ee10589e3066a 0x19fe181804f1079))))) (q (q (q (q (w 0x1a5c15f845b12e2 0x1a843b88495064e 0x1a0e14782fe864f 0x19ee34d89d30cf5) (w 0x18e435084f912dd 0xc9c46d83d50d56 0xd241a786991386 0xa2c10587cd0cf6)) (q (w 0x5e421a432793c6 0xb440ab867b853a 0x15c1468345068e 0x115c105880705be) (w 0xb4619387cd082a 0xc9e24782b112c5 0x1a5a343c48f0aa5 0xc9e1848321064e))) (q (q (w 0x7040b28445095d 0x5ea222c8c70906 0x240ac468b8042 0x3ec47b47b5801a) (w 0x23f6293855291b7 0x130a486c2b10759 0x12b24b1c3510152 0x11e4463496f85ce)) (q (w 0x26b6121844e9323 0x18ea4e9c25904f5 0xaf44be49e19222 0x27ce28d855293c7) (w 0x131a473c36111cd 0x23f24fac4c306c6 0x213c2a949f78922 0x27ee248855293f3)))) (q (q (q (w 0x1a424fec1150c75 0x14416a49ff92ce 0x1aaa500c30505fe 0x1a8c34d852713fe) (w 0x1a5a4ffc4c503e2 0x237e1fa88df13ae 0xd841b389ff0c35 0x27fe1df83d107a6)) (q (w 0x120a501c28f05e1 0x281625384af0382 0x1a8a503c23304f1 0x27fa504c84f11fa) (w 0x15ca4ffc28d05a2 0x282e08b80bf017a 0x26ca131c2630ae9 0xd044eb4a0d89b2))) (q (q (w 0xf5c4f0861a941f 0xb4435189ff13c3 0x19c4ed89fc85a3 0xb7c1eb83030c36) (w 0x1a5c18d88d70236 0x131a168c9ff05a2 0x22142564a11881a 0x284e2b985ac910b)) (q (w 0x3400780091079 0x285e19a84c4942b 0x28460f883351421 0x23da50cc0ef11ed) (w 0x10ec4804a1b824e 0x10ec44084ae943b 0x33c068883c9103 0x113402482b6943f)))))) (q (q (q (q (q (w 0xade06683888093 0xb464ff82d11389 0x27fc16883c113a9 0x2716291855285a3) (w 0x27fe34988350a69 0xebc1d88339055d 0xc9a157c3f50a46 0xc9e190869707ea)) (q (w 0x1a6c29183d313fd 0x1a9c35484cb077e 0xa341e886ab05a2 0x2046291881093ff) (w 0x1a6a510c48b0aa5 0xd9c46a48df91be 0x186c19b86769447 0x87c1c446778a46))) (q (q (w 0x144c33b8699144b 0x1a6c1e9836706c2 0xb44353828d077e 0x237c46a467793fe) (w 0xd9c1b083bf0cee 0x1a8a33bc9ff051a 0x24b44928699064e 0x1a6c1b083210942)) (q (w 0x26cc20c86a1077e 0xc9e146836705a2 0xc9c205811b1379 0xf4435585130452) (w 0xd9c33b83d30c36 0x12b2193c9ff051a 0x1a4233bc53708c2 0x3cc1d748df90f2)))) (q (q (q (w 0x141528304937b 0x25f416a89ff80a2 0x148c1328534944f 0x1aa4515c4cb1453) (w 0x132c5148692945b 0x28be0dd84849453 0x8cc4a04a3188be 0x2506349822912ca)) (q (w 0x24924b2c0b50719 0x3bc08a4a3388de 0x28de028883c946b 0x154a51cc4cb0edd) (w 0x8a413e4a3b8a42 0x1aa42778a20947b 0x29062928552947f 0x290e24882b105e1))) (q (q (w 0x119e23484670fb5 0x277a3edc25911fd 0x288435248ff84ca 0x29161078a149443) (w 0xa52523c0bb022d 0x154a524c5730b3e 0xcd41c44a4b89ea 0x293e4fd86a2949b)) (q (w 0x1aaa528c0ef075d 0xf5c1ea861b1452 0xb44353869b064e 0x148c1d64a538d52) (w 0xe3e014838e94ab 0x279a52bc99d08ad 0x186c3498a59826e 0x1d9c00c829694b7))))) (q (q (q (q (w 0xa5e187848b05e6 0x100a52ec52313f5 0x298634e8a5f92f6 0xfc00c85730b3d) (w 0x1d9c17982970672 0xc3c29183ad0762 0xf6c1ee828c852f 0x250410b853c94c7)) (q (w 0x1a4c13d827d04a2 0x7540f481e7142a 0xc2418884ad0bb6 0x238431d4217880a) (w 0xcd41d648e18762 0x334147838b1283 0x1f3435182b10eca 0xe2e18783a70bfa))) (q (q (w 0x295a532c97b0809 0x299e1058415066a 0x299c35182b111c1 0x29a61878a6491c3) (w 0x132430d82670a79 0x28543498507026e 0x129c0f481e7086e 0xc2418885db095a)) (q (w 0x13bc35584030802 0x29b653388c694d7 0xe1a537c1e71429 0x1d9c1d6828f066a) (w 0xe1c051835494e3 0x11bc10b4a73871a 0x1fc40da846a842f 0x1aac26581b58a62)))) (q (q (q (w 0xc2c2cb85bd042e 0x1a5434f897b080a 0xe7c1d188510d4a 0xaba10bc6a30d52) (w 0x3bc0898115002a 0x176c09f861b0c76 0x1a7c08d84050622 0x27ec10b42af8cb2)) (q (w 0xe7c1d385fd055e 0x1aa451f84ef0746 0x1aac2378a6a842f 0x14c421b88ac855f) (w 0x13bc15784cb0a0e 0x85c52784010612 0x28fc35286a909de 0x165c2de81b4842f))) (q (q (w 0xabe066838c836b 0x1a8410b88e10d4d 0xe2c51084f108d7 0x1aa410b86a710a2) (w 0x27419d438b8d4a 0x1a8c3e686a68677 0xc24536450793f6 0x1a8c353897b080a)) (q (w 0x85c1c5850713f6 0x16f61a083888a0f 0x1aac0668479051a 0x11ac35384610a62) (w 0xe2c28384f109fe 0x214435483a70bfa 0xcec1d64217842e 0x119414485ab123a))))))) (q (q (q (q (q (q (w 0xac434a869f0a62 0x85e10b8a5e8677 0x115a1c5c415136d 0xd042604465882a) (w 0x137c261446b89ba 0x542b9450783ee 0x16ae17a82f10086 0x16b2456c1370d25)) (q (w 0xe0404c833d0b56 0xd1410545ab86fa 0xb0c22b45ad851a 0x10c15d48e188e2) (w 0x24e2178c2f505e2 0x16b24dcc9b90196 0x96429a49fb8586 0x9e251fc6930d22))) (q (q (w 0x237c30d4a6b825e 0x20f416683bd01fe 0x237e265895d12d2 0x6d4536c2d70519) (w 0x1a7c22488df067e 0x1a6c1cf83a30d2a 0x1a9c52784cb093a 0xe7e1a4820a836b)) (q (w 0x1a6c42881b5149e 0x6d63548a5f042e 0x1a6a1d1c1b90349 0x6d43558217114a) (w 0x21962658864836b 0x22e20dac1b51441 0x33447248df81fe 0x6d427786a714eb)))) (q (q (q (w 0x297c42883a70bfa 0x6d635482170d36 0x85e35385250d21 0x1dba0cac0370329) (w 0x265c3554a778992 0x29ee3e6846494f3 0x296a53ec30f080d 0x6d44288a79079e)) (q (w 0x29fe4cf869a94b7 0x249252dc1b514b6 0x249620a846505be 0x222a540c29f0719) (w 0x2d431d888b81da 0xd241e7861b0712 0x149428f86a70d56 0x29fc52d81b50d22))) (q (q (w 0x31c41e41b5836a 0x2b40554a5b8196 0x78c11884128157 0x141628285348827) (w 0x119c11881e304ed 0x14dc29a84d1099e 0xf1441a87f083c7 0x132c34981b50d3a)) (q (w 0x119e35486ab0d4e 0x119c0da8a530d39 0xf540da869d05a2 0xbca0dac1b50d3a) (w 0x8a413c44678562 0xf341e4828c899f 0x4dc529c61b106b 0xb9c5174a838d26))))) (q (q (q (q (w 0x2202517c45708be 0x162c0d04881929a 0xc3c20241a18afe 0x24ea2c5c6a50aff) (w 0x145a49dc6a109ea 0xd8c4694a858312 0x145a543c43b1366 0xcba10ec431043a)) (q (w 0x12a4253818914de 0x2a26238845694df 0x1002545c0d11501 0x2ec4f54a8d8722) (w 0x2a461b388d2951f 0x6d4549c43b1366 0x11c4253493d927a 0x13d454986a0952b))) (q (q (w 0x24f635381b5127a 0xc3c202812314a5 0x93249ec93d0d4a 0x24f434e4a5381da) (w 0xa3249ec69b0c76 0x229449e4a9788ea 0x1244525493d8d36 0x2a6621d821c9497)) (q (w 0x2a6e27282370a21 0x24f2493c2c3124d 0xf041934217842e 0x85e10b869b0783) (w 0x29ba49ec9c50d4d 0x1324273828b119e 0x10ec4d988d30a2e 0x125424586a10d4a)))) (q (q (q (w 0x148c2a986ab05da 0x2a760da82170d4e 0x1a4c12c88810b15 0x13d4350865b0d22) (w 0x1a9c0da863b153a 0x144a32dc69d0d56 0xab452a4a9d846e 0x13941718a6e94ab)) (q (w 0x10ec4d984a70a2e 0x29be0da82ed08de 0x10fc54fc23b0a2d 0x29bc53486a49543) (w 0x12a2534c65b0d3a 0x29be2378441150a 0x24ea542c03701c9 0x1a9c10b852314d2))) (q (q (w 0x10ec20c8a569277 0xc9c145847111a6 0xcdc0da893b0a46 0xc9a52bc2170d4e) (w 0x295c5104a698516 0x85c35384f70a46 0x1254245881c9443 0xb7c20c8456903b)) (q (w 0x295e193843b08e2 0xb7c551c42708ad 0xeac539832705ce 0x1a6453488d3042e) (w 0x288649d81b51442 0x2354221816709d5 0x234c52b8a21154b 0x288649d8a69036a)))))) (q (q (q (q (q (w 0x288252bc4e51539 0x85a49dc93b07aa 0x24ec35186a714ba 0x99c1348a149443) (w 0x27b4153829694bb 0xc3c15884910ece 0x13d4350843b0d4a 0x196434a8a2109ee)) (q (w 0x85c49d86a30d4e 0x280a14bc1b50d3a 0x11fc253842f0612 0xa342728aa1142a) (w 0x4ec2c5850f09c6 0x145c11e85fd0d26 0x1a8c15884910836 0x196c34e82171276))) (q (q (w 0x1a8214bc297036a 0x1a9c29182971496 0xa5e10b893b0d46 0x24ec35189e1064d) (w 0x2a5210bc297042e 0x1f345334297921e 0x263419a820a854f 0x136c54e447f8a8e)) (q (w 0x12b40f385da8b17 0xeb232dc3090622 0x11fc10b493b8a8e 0x143c2648a3e88ff) (w 0x27ec53d49e18a8e 0xe7c34c84f90d42 0x27ee1a784c693db 0x1a6a501c4150439)))) (q (q (q (w 0x85c34e847f13da 0x27b64a084c088ff 0x12c24b5c96b0d25 0x2202258c47d03ce) (w 0xcd449d488184b2 0x28861588a709277 0x24b251fc0fb1239 0x1a9421d893b05da)) (q (w 0xac42a381b51442 0x151c510493b8d46 0x292e23e8a149443 0x17f450284a70482) (w 0x6d4200896b0612 0xe941d0833a92d7 0x176a19dc2170966 0xc241888a050962))) (q (q (w 0x25ac19d898e8963 0x145c26d836d0a8e 0x143c2648a210d4a 0x85c35186ab1276) (w 0xdcc3b2433b836a 0x10ec352830f130a 0xdce27c86a10562 0x6d428b823d1341)) (q (w 0x6d419d869906e6 0x4ec202433b8d46 0xdce11e85fd0d26 0x1d9652e88ad0c35) (w 0x135c289830f06e5 0x27b21b9c1b5042e 0xdcc352843b082e 0x143c35182b10a8e))))) (q (q (q (q (w 0x6d410b833b09ae 0x131219dc47f0d3a 0x2d44f543738432 0x24ee1568904915b) (w 0x1a942608463125d 0xbb4496843b084e 0x25ae1c386ab0d46 0x1aac231892f0a1d)) (q (w 0x2616171828c925f 0x86c263498f943a 0x145c26c898f082e 0x25ac49786a50a1e) (w 0x1a8c2a383490712 0x1a4c1cc89b4925f 0x14ca4b5c23d0bfa 0x25ac28984c912a2))) (q (q (w 0x10ec352830f08c6 0x6d24a8c6a1036a 0xc3c28b896b92d6 0x24bc34c84f912a2) (w 0x1a8c35581b5042e 0x12c450a498f8a8e 0x145c550858b12d6 0x1a844a8898f0d4a)) (q (w 0x1aac497869909f2 0x1a8c2a381b5042e 0x11fc19d869b114a 0x27cc351433b8d3a) (w 0x12c619d855288ff 0x24be50a823f1271 0x20743508a030d45 0x6d425884950922)))) (q (q (q (w 0x1012258ca79042e 0xf3c30d8939826e 0xc3c2a98a7f0d26 0x143c40e833b0d3a) (w 0x6d4258821709ae 0x254623d853c903b 0x293a3b2c92f0eca 0x196c522433b8676)) (q (w 0xcea32dc46f0a7a 0x1a8c452869b0a4e 0x1a943b284050cb6 0x144c478869d103a) (w 0x6d410b84b109ae 0xcee4b184c0836b 0x6d2258c23d028d 0x1a0a0dac21705a2))) (q (q (w 0x2a243b84217855a 0x196e15f87dd0832 0x85e1be82170759 0xbfc21d8427145d) (w 0x1a82341c2c712fa 0x1a8c247884f0876 0x258e14c842e903b 0xa324b5c06713f9)) (q (w 0xa1c14a498f857e 0x2542b985a90b3e 0xc1c03c8856852b 0x10d420d82cb05fe) (w 0x287c28989b30442 0xa64539838d06c6 0x13d434c86a113ae 0x1fc2110c6a709ee))))))))) (q (q (q (q (q (q (q (q (w 0x1ea431d459f8992 0x6924d0c30300ce 0x103c21249b58376 0xbfc3ee828f0d42) (w 0x6d44d0869693db 0xe324d0c97b0d22 0x1a423cac29b0f2a 0x2684156863b0b9a)) (q (w 0x27ce27188d49343 0xf6c14649fd851a 0x123c4b186a0943f 0x2886351841b103a) (w 0x24f2522c3630519 0x6d434b83ab0442 0x1ec03c883c949f 0x29744ce830694bb))) (q (q (w 0xd8c1a189b310ae 0x275c14c833514e6 0x299e35385230756 0x1dc40da89810d2d) (w 0x6d434b89a114ce 0xae24d0ca4f0d3a 0x176a527c7f30b42 0x1a4c086813d00c2)) (q (w 0x23c430d892f0162 0x1324128810b0a26 0x1aac2988537051a 0x1352085c11b01ce) (w 0x80e25b84b90406 0xc5c2cb84cd096d 0x161c2ca849b02a6 0xb6402382b90b4a)))) (q (q (q (w 0x1a5434f83ad075e 0xcdc0da8a650a46 0x287a15cc4230892 0x293c30d849b85ae) (w 0xe541c8804713b6 0x1a7c10b83ad075e 0x12e622486970d2a 0x17142dc81530405)) (q (w 0x1aaa0a9c2890b36 0x148c0da82b90972 0x7414a4203866e 0x76023837d06fe) (w 0x293c16b82db0215 0xeb41d785fd008e 0x101420083950732 0x1a7434a869f151a))) (q (q (w 0xc2435383370a46 0x186c24d81528217 0x744ed83950722 0x1a5434f83ad075e) (w 0xcdc29184fd0cb2 0x42c29784230892 0x1a6449e86a70406 0x1a5c1d582211342)) (q (w 0x76224869d036a 0x6d434b899d12f9 0x1a6435383370a46 0x24f400e87711302) (w 0x1a5c1d582211342 0xdf200ec69d036a 0xa3c11e85fd0732 0x123c28b86a1085e))))) (q (q (q (q (w 0x74351841b103a 0x268434c8337127a 0x6d434b83ab0442 0x253200ec6a70d3a) (w 0xb242fe82ff127e 0xd2c1c6883d019a 0x1a844eb82991516 0x1a5c27b84f50d32)) (q (w 0x29744bf410b836a 0xb1c17f83070612 0x28ea0a9c1b50d2e 0x54c101c6a31442) (w 0x1a644eb82990696 0x6d434b86a70216 0xa56548850e8443 0x101215cc8a50d06))) (q (q (w 0x1a5c15c83091506 0x1a6c110836d036a 0x145a110c69d003a 0x42c2a942b9847a) (w 0x872217c6a30a42 0x88420d842f103a 0x7434d86a70d3a 0xc0c02781a4843b)) (q (w 0x10be1b3828c8443 0x229417288550942 0x117c0dd82210937 0x1a6410182c708ae) (w 0x1a6c08581b50d2e 0xb1c4be42038d4e 0x117c0dd849b0443 0x126e20c82c708ae)))) (q (q (q (w 0x1a8c250c5210d0d 0x1064101836d0936 0x1a6c085821d0d42 0x1a740da8697003a) (w 0x28dc182401d8d4e 0x42e14c87dd0f2a 0x2712101c2c7145d 0x8c071421d8ee2)) (q (w 0x85a24dc2a5005a 0x28c1c644b9866e 0x42e4eb82990216 0x42c34c88510971) (w 0x7435484ef0d3a 0x1a9c29181b50d2e 0x297452a8306899b 0xcd453988570686))) (q (q (w 0x1a6c35389d70532 0x1a5c266830912a6 0x1a6c00e869d036a 0x7435484ef043a) (w 0x29ca266c69b0d4e 0x1a5c14c89d706c2 0x13c18144d5836a 0x1656165845f0b0f)) (q (w 0xe244ae89b90805 0xa342ca883d0686 0x1aa43ca88c708e2 0x260420c81b50d2e) (w 0x13560da869709aa 0x214419b8973042d 0x148c26684d50d32 0x1aa4277869d0d36)))))) (q (q (q (q (q (w 0x6d434b86a7003a 0x275c1a58152842f 0x54e0da86970532 0x54c20c88cf08ad) (w 0x1aa435385190996 0x54e0da8697058e 0x54e0a988a50d55 0x74266c85114bd)) (q (w 0x7434e81530d3a 0x296c2fe4153842e 0x2a2210bc3a7071a 0x148c25c44d5857e) (w 0x6d408586968973 0xc24200869c8b8b 0x252c1c644018b8a 0x1a7414c8401074e))) (q (q (w 0x6d434b801d0d52 0x171626587f08803 0x7434e84010999 0x133634386a08803) (w 0x54c35185210802 0x1a9c00e86a909de 0x54e0ff858c803b 0x20f410583470519)) (q (w 0x171c2694401853a 0x283c14644d38b36 0x264c08585db063e 0x19661638a7a8b8f) (w 0x1a0e14c84150f25 0x147435186590d35 0x10123f8c6ab0a36 0x171e08583090b8e)))) (q (q (q (w 0xa341a381791079 0xb2c20084350416 0x100620a8a7b057e 0x16840b580491209) (w 0xc542cd87f30b72 0xdbc4c6897b080a 0x108c25986950d3e 0x171c34c8391072a)) (q (w 0x1aac23181b50d2e 0x1a9420086a313f2 0x1260da86970fe2 0x213c32c82a70d35) (w 0x6d434b87f10092 0xa9e52683ae8093 0x81e103835f09a5 0x20f41afc2cb0605))) (q (q (w 0xd3445f436f94ba 0x1e541b785da8803 0x25ec20283090632 0x166e26c84c086df) (w 0x1e6418145a18682 0x1e542ed883d14ba 0x25ec20283090632 0x14dc10385308cb3)) (q (w 0x105c2d08658840f 0x13e434c840106de 0xdbe35086a90d4a 0x1a641cf88fb0d35) (w 0xe7e355801d0d3a 0x6d434b836f129d 0x29843558049132e 0xcea024c69d003a))))) (q (q (q (q (w 0x1a6a1b7c2b306c2 0x171c34b465992ae 0x235400e869d036a 0x144c34e89ab0d32) (w 0x298400e804909ae 0xa6415740498d52 0x1a7e27886a10b8f 0x1d8434d86831411)) (q (w 0xe9c2fe869f0532 0x6d434b84fd10a2 0x1a7c1cb839e8d07 0x13f442883a70bfa) (w 0x1a0c3b881b50d2e 0x1a7400e8a610092 0x17f434f86ab08fe 0x1a5c27e8851074e))) (q (q (w 0x29843418771036a 0xe7e024869d003a 0x196223fc2bf0f05 0x154a32cc20b0692) (w 0x1dc40da86970d3e 0x13f442883a70bfa 0x229434d85270d06 0x1dc41cf86590d46)) (q (w 0x21442fe869f0d06 0x298402484fd074e 0x7434e81b50d2e 0xe7e17084a68093) (w 0x258a32cc2bf05fd 0x10ec4d989d70976 0x18ec09687a88d07 0x1a6c03380790bb6)))) (q (q (q (w 0x22f416088b90606 0xc743ca867e8bb7 0xd043e6828d08b6 0xe2233fc20b069a) (w 0x146c343469f869a 0x10ec4f046878d46 0x1a9635584f90d42 0x292a3c1c43b1405)) (q (w 0x12bc50284db0312 0x10ec4d98517094e 0x21461a284c08fe3 0x1a8c28d87f10999) (w 0x20f4165867e899b 0x1ee4105834d0f2a 0xa3233fc20b0682 0x168441e86910bb6))) (q (q (w 0x19fc34184170802 0x6d434b87950d52 0xc742d0828c8bb7 0x1a0c33f84170bb6) (w 0x168635481b50d2e 0x1a6c2edc2ad1329 0x82c2d6897d066a 0x6d434b87831382)) (q (w 0x1a6435286ab099a 0x1a744c086a90b42 0x1240da8697003a 0x16860c484ae899b) (w 0x239a105c3610415 0xa3410585ad882e 0x82e26b89b3063a 0x144c47887650805))))))) (q (q (q (q (q (q (w 0x6f429e468389ae 0x11e450a8691895a 0x11ac261828d0412 0x23c4289867f082e) (w 0x1a9610584d71366 0x8fc50a847b0d21 0x1a9434c83990bfa 0x144c478820b0d06)) (q (w 0x1a7435484cd09ae 0x6d434b8049003a 0x42c1a087b88417 0x19fc343410b93ae) (w 0x1a5c08586a109e2 0x2812085c6ab036a 0x13f44d1439f873e 0x7434e897b0216))) (q (q (w 0x100a085c20b0092 0xc1417f8051042e 0xa3210bc1b50d2e 0x1f3423c841708d6) (w 0x1a5c10b8299118e 0x268c4a684fd036a 0x82c085897b09fa 0x7600e869d0092)) (q (w 0x258a024c2df1169 0x10dc502410b8876 0xc0c14782bd084a 0xa74219420b860a) (w 0x28c4eb421782f2 0xa32219c299071a 0xb8417f44cd85ca 0x19fe05880de8bfb)))) (q (q (q (w 0x154a341c33706fd 0xd341c346878f4e 0x741eb83268d4b 0x13d410e869a864f) (w 0xf9c16f87dd0d42 0x745348105064e 0x271210ec1b50d2e 0x1a8427a84b30cb6)) (q (w 0x7453481050fba 0x27b232dc1b50d2e 0x10dc32d86a3103a 0x13d410e84a7118e) (w 0xb9c34d87dd0d42 0x41419383e705be 0x740da869714d2 0x1aa455188d2843b))) (q (q (w 0xb9c25989f91452 0xf9c16f897d05fe 0x6d434b8a69020a 0x1aac34d851909ee) (w 0x7410e86990c36 0x2a4c516465b864e 0x8744be86930cb6 0x41434d83e705be)) (q (w 0x6d434b801d14d2 0x1aac25983270c36 0x1a9a10ec01d0782 0x87600e821d05a2) (w 0xc0a168c417136d 0x276c1d882ad12d6 0xf6430d840b0236 0x6d434b8a69020a))))) (q (q (q (q (w 0x267c34d821d003a 0x7410e83c30d36 0x1a742b38692803b 0x1aac31c801c836b) (w 0xc9e07985d0843b 0x6d21e0c0ef1225 0x7610e801d07aa 0x6d601580a302a9)) (q (w 0x73a10ec29b0719 0xd3c1de45d1832e 0x105422f461b858e 0x15ae28d856a8c73) (w 0x45232dc077039d 0x77c13d469d80ee 0x3d407c85728d43 0x8b413082788d47))) (q (q (w 0x75c0ec856e8d57 0xf5c1e9828c8ecb 0x1f36195881887af 0x1fc60eb81d902b9) (w 0x145a40cc4f51481 0x207648389090326 0x16a241ec1dd13a5 0x12cc47c40438086)) (q (w 0x2340c589068b53 0x64c48c48558112 0x105451848578122 0x6f425648bf88ca) (w 0x1a0e27b8682919f 0x45247cc2b10761 0x230a483c0ef07ee 0x24be3fd87ad0696)))) (q (q (q (w 0x19d249ec07d0605 0x674226493f813e 0x252e1de87ac889b 0x253e14d807b0609) (w 0x82e2a785510415 0x1eb24a9c3870ff5 0x23a44db4957914a 0xe9c51c86530692)) (q (w 0x22324aec6570caa 0x27c1de488d90e2 0xa6c3d686750712 0x258e3fd889b12a6) (w 0x109421b82951119 0xa3c32b854f0aa2 0x194c3d688350c2e 0x18f414688e71086))) (q (q (w 0x105c4a588bd05c6 0x258c44d89530846 0x194446a895c911b 0xd9c421820b0846) (w 0xbe4211841711ce 0xa3420888a105fa 0x22341648675057a 0x1fec4a9829b0f5a)) (q (w 0x234a105c6491136 0x21c425b42f9954a 0x240217ec54b0a9e 0xa3c14d87bb126e) (w 0xcfc211854f0aa2 0x1eb410583491086 0xa3225bc89b0ff6 0x1eb417f888d857a)))))) (q (q (q (q (q (w 0x226c25b87b91136 0x1fec3d6820b067e 0xd2419f82f8896f 0xbf421187fb0f5a) (w 0xd243298843096e 0x82c19a87fb0f5a 0xa3417285948417 0x115c3fd829b0cea)) (q (w 0x23b217ec89d1136 0x106422b82fd099a 0x1fec1a58349067e 0xbf644e87ad1136) (w 0x116c31e846110d1 0xe2404f867500a6 0xef44bc854b0a8a 0x1fec41a8617113a))) (q (q (w 0x82c17e87ad1136 0x1faa105c4230cae 0x229410544b7867e 0x6d41c6420b8f5a) (w 0x106c21a88a1870e 0x1fec105864d0532 0x226c3d682c9113a 0x193414c87ad0ec2)) (q (w 0x252e3fd889b0416 0x1fec4a589850fb9 0x252e44d820b0c9a 0x19344a5833f13ad) (w 0x1eb444d87fb0416 0x226c4eb87fa8417 0x131412f88d89297 0x18a433a80a50d6e)))) (q (q (q (w 0x1cd41718835117a 0x152c2a288f5114a 0x254c14d820b07e2 0x25763d687fb1136) (w 0x18a40f8895f0d6d 0x1cd41e484c501ce 0x22744ab83671172 0x257414687ad0a96)) (q (w 0x16b410583f10ff6 0x16b64a5895d051a 0x22424abc19d08a1 0x16b414a48918792) (w 0x154449b87ad114a 0x16b4421828f0a9e 0x20fe4a9894b107e 0xfc43d685451121))) (q (q (w 0x20fc39984cb0416 0x1eb445287350d6e 0x82c1f885ad0e62 0xe24029893e907f) (w 0x20fc44e845f077a 0x1fec4a9829b0f5a 0x252c2d684191136 0x22f449786748b5b)) (q (w 0xaf41de829b05c6 0x226c4a985ad051a 0x19d22d6c7fb0f5a 0x174422d467580f2) (w 0x226c03d8674907f 0x1fec3d685ad0696 0x232c0ce88768ceb 0x19d42f483f10d6e))))) (q (q (q (q (w 0x1f7417e88a900ce 0x1eb42d683b51136 0x229c10583f10ff6 0x16b41da889b0606) (w 0xcfc4c2420b8f5a 0x82c3d687fb0b5a 0xbf605081588417 0xed61de83611309)) (q (w 0x21ba2d6c349098d 0xa641c641b18362 0x1eb609a88ea8ceb 0x11423fdc0ad01c1) (w 0x26d422b4843855a 0xa6421a487788be 0x226e1da83029123 0x21ba44ec2c708bd))) (q (q (w 0xf820b7c17102de 0xcca0b8c53d05ce 0x96432f433385c6 0x229e0ce824890df) (w 0x22a60dd81c500b1 0x10d20d5c04f0355 0x1892497c0270052 0xd841a948eb91d6)) (q (w 0x252e21d8430927f 0x254e20583d30209 0x9ea4aec3230815 0xb7c16a495f83ba) (w 0x1164170845e92c7 0x25ce2ab894292d7 0x1b603680770bad 0x1b432180690bc5)))) (q (q (q (w 0x208e411801c80db 0x45a4bcc56314f9 0x4b42ef497b80ee 0x188a4bfc6cf0c7e) (w 0x2606358864301da 0x1afc32880ed0c5d 0x26362398458930b 0x18fa4c9c5650eb1)) (q (w 0x16da4cac6c900ee 0x197a4cbc00d0012 0x2676007800d0012 0x169a4cfc36106a9) (w 0x26860078009001a 0x24006800f0cc5 0x26ae19a86189347 0xc24dcc3110809))) (q (q (w 0x105421a4031853a 0x1b4c14986ca938b 0x278620a843093b7 0x13a24f6c36106a1) (w 0xc6437f44e986ce 0xe9c2fb49f98622 0xe9c3034a038c66 0x11bc2544a058e4a)) (q (w 0xef447a82d29413 0xd0e1a1828c85a7 0x14f250ac8d707cd 0x132450b4a1f89ae) (w 0xca6194828c942f 0xf82510c1bb1341 0x298c17183d5114a 0xa2c1974a2986ce)))))))) (q (q (q (q (q (q (q (w 0x28c611e87f6945b 0x28de03c807b0b4d 0x195c28e87df0c8d 0x7a44d04a3987aa) (w 0x12f420c4a4183ce 0x193c294863c9497 0x28a6514853c949b 0x1012527c43b0951)) (q (w 0xb8c1974a558ace 0xfd42334a5b87aa 0x29761e387b888cf 0xc841058a550c91) (w 0xc242eb813514b6 0x28a431f82690c2e 0x159c49c4a5588f6 0x2954196820b0c92))) (q (q (w 0x28a413486170c7e 0x26f249cc47b0612 0x159c2a949bd8a56 0x296e2208a9e94ab) (w 0x185a52fc4e311e1 0x159c09d8a63113e 0x18fc2fc83d50c92 0x14f2530c229047e)) (q (w 0x29842894a6588de 0x18f452d89a109ca 0x210e0ce884294c3 0xa8a533c06d039d) (w 0x29a61aa8a73000e 0x29e61ff820b13cd 0x114c4d2c9a50985 0x269e20a89a688a7)))) (q (q (q (w 0x29ee261841511a9 0x195c12c851f0a69 0x18f453d84c909ae 0x29ee328863f0aca) (w 0x130426d81751341 0x10fc2184a7d882a 0x119253eca7d1342 0x239a53fc2bf05ce)) (q (w 0x24d44d04a83882a 0x119422f88bf0376 0x2a0c14648bf882a 0x11544924a7f94fe) (w 0x247c31d445594fe 0x137432b882b0aaa 0xb0c14683450982 0xa7c3f287f708aa))) (q (q (w 0x190c20a81f90b4e 0x115602b865514fe 0x18ee150800706a1 0x247e14f834d0b4d) (w 0x2a0e14682c30c75 0x115426389f5123e 0x115653f841500ae 0x2a264b588e70519)) (q (w 0x22fa22ac455082a 0xd0423584c109c2 0x260c45fc4150516 0x119453f80050542) (w 0x2a5c4db4a8d88aa 0x119420a891f117e 0x11d44db48bf88aa 0x18ee20a828d0c76))))) (q (q (q (q (w 0x11940dd81f702ed 0x10544fa828b08be 0x38c4cd85f89523 0x13040c8833506ca) (w 0x2a4423784dd088e 0xa84011802d0c76 0x22fc32287f7135e 0x105432383f5151a)) (q (w 0x195453f8643051e 0x5da31dc45508ca 0xd1426084e109ba 0xe6c2cb41778516) (w 0xbc41be85a50726 0xcd404585d70626 0x1fe422389b7031a 0xbac17284750ca2))) (q (q (w 0x5dc14682d711c2 0x26bc150892f0046 0x190432287e50fee 0x190c14784490c96) (w 0x11940dd865514fe 0xeac20a845508be 0x14c45f41778c76 0x117c31d81771172)) (q (w 0x28820bbc41508aa 0x26bc4b58465087e 0x105448f828d1506 0x5dc26d84d914fe) (w 0x11940dd8a7c8543 0x25ac16f8177082a 0x5dc26d84d9051a 0x2692150c2a1082a)))) (q (q (q (w 0xa860bb82a1082a 0x68c22c845308bd 0xbae20a81770542 0xbac1c9c4d90519) (w 0x26244d081a312d6 0x5dc15081f705d7 0x136c175439b882a 0x5dc150839b0986)) (q (w 0x11c41464177882a 0x130c4fa84db088e 0x68c23289a103ee 0x105421a818700ae) (w 0x26d40d1c1770f0e 0xbae0b481a48543 0x10ec53d439b8346 0xe6c1b184bf09da))) (q (q (w 0x169a229c1770f0e 0x1386054845582f2 0x68c27084530985 0x5dc20a84350a5e) (w 0x10d40fc845488a7 0x111c49c84ac88ab 0x131c229865709ae 0x26840db84550986)) (q (w 0x61c0d182a10736 0x5dc3c38415086a 0xc0a0bbc4151512 0x5a413841a3858e) (w 0x1f4c367426f84de 0xe74304427191c6 0xe6439942a1872e 0x1812150c2a10c26)))))) (q (q (q (q (q (w 0x7ea1cdc709074e 0x2a610684bf0152 0x1c52229c335098d 0x1cc2150c2a10736) (w 0x19121cdc6110732 0xd044994455819a 0x5dc32944bf93ea 0x13c4277864d09c3)) (q (w 0x18ee22088608b2f 0x1ecc2eb813d0c91 0x1ece273828c8f0f 0x92a3e9c2e508b5) (w 0x218628f825f01da 0x22fe2ce806f0ae5 0x9ea3d7c4930f5d 0x25fa471c257026e))) (q (q (w 0x156c4e947878f0e 0x1ed600787b4923f 0x15aa2e2c5550b89 0xfcc341456b8aae) (w 0x24461fa89108d07 0x259a497c3f714a1 0xfdc3d449678a3a 0x25fe08e8a188f53)) (q (w 0x25e2355c5550d55 0x158c2bf497987de 0x1136294844c8aff 0x2192408c3f31021) (w 0x108426948658a42 0x134e0b2863a8843 0x28aa31dc5570a61 0x156c29a499b8aaa)))) (q (q (q (w 0x26d62ab89d2934b 0xeca503c55f140d 0xfac2024a1987e6 0x5be0a6816e9443) (w 0x25d2515c3fb148d 0xfe41be4975890e 0x29462af8406948f 0x2212505c3fb1415)) (q (w 0x1404048858ac2 0x1474497407f80fe 0xfbe1f7857e8103 0x2192226c4930899) (w 0xfac52c457f8aba 0x20f62ad883c90cb 0x1012497c3f513ed 0x159c4e949f78ab2))) (q (q (w 0x281e09d8a0693a7 0x12824bac51b12e9 0x15943ce44a189ea 0xfce1f984b88f3b) (w 0x28ea25cc5671101 0x13b4261488189ee 0x941c74a3b93ea 0x140038100871f)) (q (w 0x29f613289a494f7 0x226a4a4c4891291 0xa4c5234a7f858e 0x1c14149874a948f) (w 0xc0c1568a189507 0x2a3618782f49513 0x116422b80570349 0x85610a85109523))))) (q (q (q (q (w 0xc4e2f483130ded 0x121250cc3371431 0x172254ac45912d6 0x2a8e004800d001e) (w 0x2a9600282cb10f9 0x254222ac4550bf1 0x1940e344e989d2 0x3c0ad40658902)) (q (w 0x5520e3c009001a 0xd8c2754481801e 0x2aa61b382f8954f 0x25a2555c3490981) (w 0x3a42b94aad8692 0xcd415b40e981d6 0xade132856a81d7 0x15aa557c8d90a25))) (q (q (w 0x1342d34ab184a2 0x2ad61ce86829567 0x2aca55bc4e30a25 0x3342fc4ab3804a) (w 0x2aee0f085d69573 0x285e1d78a170a69 0x16aa55ec4890c99 0xe5c20145ab8526)) (q (w 0x2b060bb864e957f 0x8ec0e34ac38ca6 0x15c45c4ac5846e 0x1f7c1054ac780a6) (w 0x181c1fb85f89593 0x242e54acb9592 0x55a566c00f001a 0x19a2567c00f0012)))) (q (q (q (w 0x2b46007800d0012 0xa32569c4410a2d 0x124c3a14ad5956e 0x3b43134ad7892e) (w 0x2b6e08a87a915b3 0x14a40ce8493089d 0x1bdc1588718889f 0x2b7e294824c95bb)) (q (w 0x2b62570c8f70c15 0x143429e4ad981f6 0x2b9615885cc95c7 0x2b9e29285210d79) (w 0x1f62574c55f0809 0x2bae006800f0012 0x2bb607980fb0c2d 0x2bbe1fa83f70c85))) (q (q (w 0x1aca578c0ef0c39 0x2bce2ff863d0176 0x3400780090b69 0x265e007899695eb) (w 0x1ea257bc0690f5d 0x12ba57cc069025a 0xb244964afb864a 0x131421380a102b2)) (q (w 0xd9c4738aad0ec2 0x23d447288b9051a 0xff417b40a18692 0xa4c03b82f68ec3) (w 0xbf41c448f5892e 0x12ae19284aa95fb 0x2bfe13884e51035 0xf7a580c0770ded))))))) (q (q (q (q (q (q (w 0x45a581c10d00c6 0x10ec28b4b0580d2 0x2c261058552960f 0x22ce45987630dad) (w 0x2c2e24c84930df9 0x2c362b285610ead 0xbd2587c4630899 0xec2588c293092a)) (q (w 0x8b413b4b138a56 0x1b2a13bc54104a6 0x19c3d44b158ab6 0x2c660348644962f) (w 0x5ca131c26104c5 0x5e0e681cf002e 0x68a58dc2ad0b99 0x160c00b4b1d80ce))) (q (q (w 0x247c35940178ade 0x2c7e114879c8adf 0x25c2590c07b10b1 0x140413c4b23858e) (w 0x14042a385348a03 0x1e416483028a03 0x96428f89b0964b 0x2c9e07c85689363)) (q (w 0x2562594c1d5123d 0x10ec2884b2b858e 0x9642ad8278965b 0x2cc619684ac965f) (w 0x402599c9e30519 0x28fc3834b3580a6 0x25f251fc2ad058e 0xafc22d4b378642)))) (q (q (q (w 0x116a59dc4711673 0xca259ec4710586 0x102a59fc40b07a6 0x2cfc3124b418236) (w 0x205c28b4b438bca 0x4845a18708902f 0x2d0e08d812f0256 0x2d1626389f506a1)) (q (w 0x15aa5a3ca0d121d 0xca42054b4984be 0xfc61f887789697 0x23c25a6c56504f9) (w 0x159c4714b4f89ae 0x82c1e187ca91c7 0xcce199830296a3 0x247a5a9c4970aa5))) (q (q (w 0x156c2674b5583be 0x10342264b5784b2 0x118c158844e96b3 0x2d6e196840a889f) (w 0x2c9a51fca3f0c71 0x159c5354b2781ea 0x2d7e23c828c96bb 0x2d8628784e30f71)) (q (w 0x15c21ddc3bb08bd 0x12b25b1c07300de 0x13741464b6588de 0x147c07d8a1696cf) (w 0x2da65aa8710942f 0x2c2638485671611 0x154a589c2b11625 0x65c51f4b6b8a02))))) (q (q (q (q (w 0x125c38684930e1e 0x226a51fc4990de6 0x2db622f889700a6 0x1c1c5b7c2c710ee) (w 0x1bcc20a8a3f1362 0x125c24c870f0e1a 0x28fe34c86b30926 0x4bc105851f16d6)) (q (w 0x159c12c87150c8a 0x2dae38b87090d66 0x1acc5b8c2590b89 0x1c5c5b587130e2a) (w 0x3ec3f38a1696d7 0x28fc3224a178a3e 0x19b251fc7170e12 0x271a11dc2370476))) (q (q (w 0x1104146866d068a 0x12b4257847308e2 0x2dce26c8512938f 0x16062c085b10751) (w 0x7542f283250ced 0x147c2b3891f107a 0x16c6384812f04b2 0x1aca428c4d910a1)) (q (w 0x1a6432287170b62 0x6dc0e0845a8b63 0x159c12c86a096eb 0x1c5c2d88b6896ef) (w 0x1c24322812f0d66 0x4bc48f45b18d32 0x1acc38487170c8a 0x13641a289ba96f3)))) (q (q (q (w 0xcac5bdc28d1377 0x7540ee89c70bca 0x1dc3d4870716f2 0x4bc34c85b10de6) (w 0x1acc3848b6b0c8a 0x19141148a6a938f 0x1c242b3871704b2 0x11f41464a6b8d66)) (q (w 0xcac146447d895a 0x2dcc5bec47d16f3 0x108c20b89a90cda 0x2dac2698a6b102e) (w 0x17940e781d5093a 0x271c387819d10ea 0x1bcc03b86b3147e 0x134e34c86450b62))) (q (q (w 0x1a6426986a10e21 0x1c5c12c8645025e 0x134e35987090ace 0x9643848567099d) (w 0x54a2d8c6b30e2e 0x26e12682490136 0x2320a9c0b513c9 0x125c40c49c780c2)) (q (w 0x82c2d88817147f 0x2dac35987090ace 0x1b2c34c84d30e26 0x96438485670d42) (w 0x1b2c34c86b30e2e 0x16c6097864489a7 0x134e38486cb09a6 0x84e109820f0a79)))))) (q (q (q (q (q (w 0x205e38984ef1611 0x1c4a535c84b0aa5 0x3143e34b0989de 0x2dce40c871296d7) (w 0x2ba24c3c191130d 0x298c1354ae98612 0x2e0620a850696ff 0x754475ca6311d5)) (q (w 0x2ba45b24b838d96 0x159c10586b31706 0x1c5426986cb0e12 0x2d9e23a8b6695d3) (w 0x2e0e12b8a630c49 0x77c2b388eb0d65 0x1b2c3848ae90e22 0x1a1a574c69909a6))) (q (q (w 0x14a438485670416 0x1a1e38784930d66 0x113422882db08d9 0x1c242b388ea970b) (w 0x3c42c648eb8d66 0x99c3128249049a 0x674294870b03fa 0x2d62078c4b30d66)) (q (w 0x5d4254843108c2 0x11e445a41fd887a 0x137c07884c50a7a 0x1acc0fe866d03ee) (w 0x1c1c46e8b1281e3 0x9a4379828d078e 0x12b451483250656 0x1acc5c180f108f6)))) (q (q (q (w 0x7640eb85e5102e 0x82c47581d503ba 0x1c3c24985290e2a 0x5a078c6870d66) (w 0x9f2124c19d0926 0x9540ef82490462 0x159c21186a104a6 0x19ac35987150e22)) (q (w 0x1c3c34380f10e16 0x134c38486cb15d2 0x22ac50f40f18d32 0x1acc5b9846f0ace) (w 0x2d92124c70d0ace 0x159c12481d5129a 0x8ea124c70d092e 0x8ee26b858512a2))) (q (q (w 0x125c13d825114d6 0x1612133c6b30a52 0x16fc236432b899e 0x1134228857505b6) (w 0x1c4c20788a703e6 0x14bc335870b0656 0x6742948497093a 0x99c0eb81d90d66)) (q (w 0x1c4c2078b8483e7 0x94c2ba823b0b7e 0x7640eb81f304a2 0x1c3c294819d04ce) (w 0x1c2c38684970492 0x14bc2b386b30cd6 0x25343df41f3893a 0x8ee0f9843b0ace))))) (q (q (q (q (w 0x293c23d81fd0cd9 0x2a6c359827b03aa 0x8ec5c1870f0876 0x159c10586b303e6) (w 0x77c47541f38e12 0x134c07881f30e22 0x1c242d886990d96 0x15bc36540f18d96)) (q (w 0x7f60a2840a83e7 0x1794119832d0c0a 0x9642ad883d04f2 0x1c5c0788b550e22) (w 0x1a6438a86cb0d66 0x92603b87a88477 0x133c28b42678de6 0x50c20542db8876))) (q (q (w 0x1734383432b8646 0x99c59b82ad058e 0x7ce0f9871684cf 0xcb425684711189) (w 0x7cc0ea81dd0bca 0x1b2c35982670e0e 0xb6c322869901e2 0x1acc38b82590ab6)) (q (w 0x1c5c5b4823b0d96 0x7ce34c86cb0d66 0x1a640ce89b10c89 0x1c5c36586b30e0e) (w 0x189211dc1f30e1e 0x67456f80ed078a 0x1acc38b825901e2 0x19140f9870f0d96)))) (q (q (q (w 0x27ea0f9c23b0d32 0x2c6c181423b83f2 0x1a437985e50646 0x1ea434c806700ee) (w 0x3c438386b30c8a 0x3c60f980f10786 0x1b2c0788b430c89 0x1e94424874281e3)) (q (w 0x146c28e871e83e7 0x13cc27b875a84cf 0x108618a842085b7 0x2af2218c4931101) (w 0x12a6412865102ee 0x134e28d85190e9d 0x5de4148177104d 0x18fc00e8995022d))) (q (q (w 0x124424386fe8adf 0x178c18785ee8b63 0x125c37d45bf93f2 0x25ec38146058932) (w 0x11040f484ae8cd7 0x19c5154687864a 0x1c2e4bc86c88d33 0x144a3d2c00d159d)) (q (w 0x135c19d4817847e 0x20a623a8b38904b 0x90601b824101c5 0x1d3a1b8c371075d) (w 0x22fa424c5230a4e 0xce41ad82d900e6 0xaa41d783b1120e 0x148c07784050806)))))))))) (q (q (q (w 0x100c1b881128553 0x7be0ee81ee8673 0xdc624c848d0dfd 0x1b2a2ddc5690b75) (w 0x1712455c7090ace 0x1ea436248b584ca 0x3ec2958338917f 0x23ae28f872691bb)) (q (w 0x1ea24d8c0690f51 0x96448f824d0392 0x1c620e4c52b01f6 0x27e635b86f70492) (w 0x18fc4ca87a90d99 0x5fc0e649fb8d5a 0x271e0f389c694d7 0x2af620282d90761))) (w 0x212438f85210e45 0x1ec0bc80309093 0x18c0350192 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,18278953995425891386640759308260016162),(14,770094),(24,1040445323644903559),(33,262466865186225991416331493382),(36,1728715),(50,343044507442768502263795587876567878074506),(54,113259361722383),(63,13825605775),(64,562999986703556637),(77,2474736252199820223822533220450344),(80,1094502817254269082),(84,16443400371),(85,63475173277808086433841299),(116,123615100178952994481725446),(117,14429659219),(120,1753174),(129,14631010459),(130,123709286916303),(133,9187564043226314367183),(165,80273610948643),(169,680093575471693855),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(181,194621209362531),(183,2089335797133173826439968242941962),(184,76473561110659443088392348),(185,1324114368224616454),(187,133604488110110),(189,126455112851590),(193,126455716831366),(202,70124486732194071539032209),(208,2150183021712667094620374800023562),(209,1058466322915647630),(210,11544125578),(211,15704883371),(212,128654404575370),(213,15704875151),(216,16616688737389691836617105506075492358),(218,116009685147786),(225,129206173802669),(227,124806650757288),(228,37782289463144991374442527),(241,174245343525708219894616851961949962338338),(246,16107577488),(247,4058639516323945988113),(249,131957100691567),(250,1378164161628233746),(253,133052988022930),(254,123709018022033),(257,9298240006267967594703),(259,174245343525705744317065010123671498981442),(261,1835103),(265,139104060121269),(266,1121523863249158325),(267,127558852665479),(270,118211392749703),(272,8671005662968670716111),(285,133605831172243),(288,9187239741167089385617),(292,3357663238224448061471),(295,4501415413990170116127),(305,123617277192009961460531234),(307,128657491206267),(311,16912982172),(312,16913268865),(315,4464648029931456340016),(324,14794739153262386675778),(330,138555177189608),(331,8892389116998885998797),(336,1117015867252736089),(339,7932775558715731042330),(340,1427404239212061086554714628327254987391623197),(343,14430027929),(345,1099011915513651410),(347,563012083009462301),(348,16712007833),(349,12175328519691929477130),(360,76171477315285565692346578),(361,8634062630277010899082),(365,136355683164247),(373,12148105354),(376,6693467548053696636604553487810630),(380,9298280542513844240596),(382,98416425255046),(393,8265069165717538734161),(403,517963990765625373),(404,123709286916241),(405,123708950945937),(409,8855446075510126411918),(412,2596450515956918970468335427510298),(413,9003105606939157643476),(414,12470512453668838203410),(417,118211661627539),(431,1058460275534053515),(439,73753441172585123692626134),(440,131955220668463),(441,134156727763129),(453,76171477315286115515269330),(455,118211594018951),(457,136905641320652),(461,8929233021562488823895),(463,9298244509318241714379),(465,12684976266),(474,120410550648986),(477,8670987648569959596187),(480,3357663223379967320081),(490,2072801),(491,1843357),(497,138553499271324),(498,4169401061505165950993),(502,1121529913986040021),(503,62128917176352),(504,3579078210303484485654),(505,62871780103495216895033431),(512,16309215379),(520,118211795427475),(521,4612231016109069262889),(523,15705358563),(524,16242229475),(525,16242262243),(528,19940793260981850029514220887196844084),(535,2007244),(536,4722884455656973852719),(537,127008023109779),(546,76171477306278366437572812),(550,486447590205251631),(551,37783101309053013278023727),(553,133605830836307),(554,83018899505176),(562,1094504467595583690),(563,4058765631409378418702),(565,1139544311555875029),(566,13429788193594314162220),(574,1085484072388919469),(575,1058459725644046478),(576,6641602578041531351174),(589,8486466153640407277716),(592,576523981403512926),(596,133606769811486),(597,8892393620597305114769),(600,1121498022846627984),(603,139102919516371),(604,5050916748228279694519474439282720),(607,133605831139541),(614,15906537681),(615,833236304170287136),(617,133056611459195),(618,1085496717980852429),(624,129208119345182),(628,76473708765689468830515373),(637,14352107386729908715606),(640,38690238458687541194752032),(642,38690238463192241944363065),(643,139104530219189),(662,123315008947227889232461882),(692,14351864145614343323654),(693,68727060914236),(694,14647012050793696149510),(695,927793204580057110),(696,14942159955973048975366),(697,15089733908562725388294),(698,15089887040847405711394),(699,3318025),(700,3186967),(702,14499591230488700059682),(703,563016481593237611),(704,2434136767347830231678982132613144),(705,3186983),(706,139104933011640),(707,936862535503929483),(709,16712097973),(710,34458075442046894512341010),(712,80273610948675),(713,391845605254864921),(714,1058470171206344843),(715,129200737411102),(716,3318091),(717,1121529913046376658),(718,15052993570294320398402),(719,1103452285839499324),(720,1085495067505270953),(721,80273610948709),(723,80273610948638),(724,124807925784691),(725,10779845867533082429699256442879123649992701001762),(726,1094498968963571890),(728,131955220668523),(730,1035908187906162790),(731,1089951383434608754),(733,13466420430076284846086),(734,133605092925590),(735,1080977169931051089),(736,1080944184179867760),(737,702641815480746012),(738,68727597850684),(739,127008023109785),(740,1116972981198831736),(741,1053922586415644778),(742,50032745603103),(743,563003285842886688),(744,770176012641493006),(748,37783433413512130278031449),(749,914299450141925458),(765,684627416971264024),(766,1067467474789310662),(770,126457662529583),(780,463919145969926223),(781,8966176086145690189971),(796,1094503917571096746),(797,563017031416160364),(812,1058460275534569670),(813,4058639506978097152031),(815,80273610948666),(817,80273610948672),(818,129758144512205),(820,927821796849270862),(821,614080523592900711648399187990),(822,963869287847886934),(824,981864992377716826),(826,127008023109782),(827,72845455270019982500511804),(829,127008761307271),(831,7859033637662579933320),(833,517963990832963606),(835,1121528812259319953),(837,126455112851593),(839,1135006073687965820),(840,9335151512113102061741),(844,644062577617526809),(846,3468343696068628963354),(847,133605092409491),(848,4722875425365692899360),(849,123615100291544634567647238),(850,133605092802707),(853,563016478237302816),(901,7600567518458448183328),(944,4058639521273291726862),(945,9664602161),(946,117269494144196338226946082),(947,508960089509019718),(948,126457662546031),(949,113813010628689),(950,1121530463943016629),(951,544999334170386520),(952,16108011631),(953,4058499894839557218321),(954,4722659247634904252433),(955,9150621011629736509529),(956,3468397745861227175958),(957,3579078213603831308310),(958,9150566911255912128534),(959,9150666047626010296409),(960,94017909022854),(961,1121529914053189863),(962,1008859099196284955),(963,15033565217),(964,1035947767907999771),(965,4722897968105123438651),(966,8855473062466563088465),(967,1080943081916342302),(968,4722915986902954598494),(969,1117024664487215302),(970,118211460325511),(971,116562259992721),(972,116562125742219),(973,9039999100585275711690),(974,508942495779250208),(975,8855139778499468304443),(976,15705260155),(977,126458199482487),(978,98967590625448),(979,136354878636151),(980,409860003831472142),(981,3579078213603831308302),(982,4722659249284238778385),(983,481917598943272974),(984,4058765607767663427598),(985,136905641001141),(986,98968060395688),(987,1135043461982617785),(988,132505379938511),(989,8892366588004559020166),(990,139104596893867),(991,1139543212648366288),(992,1139543212648120490),(993,1139547611231568050),(994,132506252337312),(995,963850593868234838),(996,15033442334),(997,14631485535),(998,1139543210634641553),(999,138553095839802),(1000,15033442362),(1001,1058460825156141226),(1002,123159933100122),(1003,1134987379708313724),(1004,1008886590141939808),(1005,4612230989720387518496),(1006,1040449725382910154),(1007,1843419),(1008,1013426478417297472),(1009,138552827412575),(1010,14362984543),(1011,806211407535628314),(1012,1135043459901522039),(1013,16980336852),(1014,508933149326360590),(1015,1117015867252465760),(1016,122105197422654854925770786),(1017,14315123807345938333762),(1018,136353804116026),(1019,136353804115998),(1020,131955220668446),(1021,6789122481387425939603),(1022,120410952876179),(1023,1139543212446843085),(1024,136355683164224),(1025,133055269232704),(1026,1139547611231699122),(1027,1094504467595583658),(1028,576514084456497184),(1029,138547123134494),(1030,16644055165),(1031,1040449725382910094),(1032,63228026216474),(1033,139104933011688),(1034,16644055153),(1035,136905573703833),(1036,4722884457306845331515),(1037,16644833409),(1038,136902553567369),(1039,14362075182),(1040,936862535235272838),(1041,1687598),(1042,76473745663672971553325268),(1043,126457662529566),(1044,1139539912234213546),(1045,16912441374),(1046,1134992872366907451),(1047,4612217506412718964801),(1048,1035913683047817277),(1049,1089956879381569597),(1050,1794205),(1051,113257147269167),(1052,13825335360),(1053,136354072559711),(1054,4611978784841914384401),(1055,71335294236765365886902286),(1056,1089999759597133854),(1057,61357486846451205206925359),(1058,118211795402899),(1059,9150670557827942449320),(1060,133056612221051),(1061,133055269232743),(1062,126454307012635),(1063,16108044399),(1064,1121529913046425813),(1065,128657893744736),(1066,62871485144761566481203340),(1067,70427603630808318149271692),(1068,1040445877024571527),(1069,562985691307573277),(1070,4501487472134567878682),(1071,4612167936026263920666),(1072,562982392370028573),(1073,101716705247376),(1074,436899197540114461),(1075,797197610338566158),(1076,4722929499900524060701),(1077,4058765613814977445902),(1078,14430150806),(1079,5387070839947434401853),(1080,1135043453391888414),(1081,4722929468560415916061),(1082,4058576456033222402062),(1083,129207784521866),(1084,4722929496602458939421),(1085,936862532081139847),(1086,8486466158039661658246),(1087,1135030265561317532),(1088,4722884457307113766999),(1089,851250702679736352),(1090,72846488431799445993488416),(1091,36876480744837932821069866),(1092,136347495784491),(1093,3579091721102299471894),(1094,120410752016587),(1095,129207784136843),(1096,1040455773166624934),(1097,1058466322848465038),(1098,1067423488820592700),(1099,129207784038539),(1100,1139543212648317098),(1101,986402131404865678),(1102,1058470171944542378),(1103,4722659249284775673885),(1104,118210788909194),(1105,644075223075119146),(1106,2072795),(1107,4501487472134567903279),(1108,8744666513181148037259),(1109,123159664664662),(1110,680096872194629658),(1111,1058466323049865370),(1112,131951059542065),(1113,131951059410991),(1114,563016481592844317),(1115,14430077078),(1116,1094495120404332698),(1117,1040449725315760270),(1118,114363102093451),(1119,9297717509533334757390),(1120,702630265642000443),(1121,118211594117267),(1122,15101288652),(1123,1117025214578606288),(1124,968389382498336903),(1125,778304),(1126,1085491219147604166),(1127,1085497266528559277),(1128,58828167438379),(1129,1135044011537268948),(1130,136905574187238),(1131,15101173920),(1132,1103452285839556668),(1133,3357699267020460384281),(1134,316941969976580766387864338463),(1135,8966104026352293486731),(1136,1085496717980950733),(1137,436884901942657053),(1138,133605361377430),(1139,16309305557),(1140,133605831172309),(1141,1135026961119920187),(1142,1058466322915647686),(1143,4722803383716385390617),(1144,16712106153),(1145,698109621436669974),(1146,31133308234819161901359135),(1147,391830761847865369),(1148,4501487490828413296666),(1149,563014831990120539),(1150,4722897968105995878491),(1151,4612230989718575357977),(1152,1135039612953886928),(1153,4501537040870950027329),(1154,563012083009732682),(1155,409845160357371918),(1156,109413823348873),(1157,1121528813870252208),(1158,4501487490828413321295),(1159,132506252378321),(1160,481935193209561117),(1161,355801964828901393),(1162,3468253615829677219862),(1163,5756068777307792465944),(1164,62870636630567371377090700),(1165,1040449725517127830),(1166,563003285842771994),(1167,562985691509030944),(1168,38690090871215907842564121),(1169,4722915988552020713566),(1170,8966180598543021719758),(1171,1139539913509396685),(1172,1139539913509298381),(1173,3468343687822224572433),(1174,126458267320526),(1175,576525630670856271),(1176,436896994691334169),(1177,14430126259),(1178,132506655146153),(1179,8596714223584733315142),(1180,1139543210903052318),(1181,914299451417124962),(1182,7674777890846378377350),(1183,133055269986450),(1184,950326597893447754),(1185,4722929497701635309627),(1186,133605092925650),(1187,1121529912308179154),(1188,544997684231815238),(1189,1121528813870399654),(1190,941322697374941216),(1191,968388282986668167),(1192,1139544862318100653),(1193,123708950970525),(1194,4722929497701635309659),(1195,36876296263881447094837295),(1196,1085491219147604103),(1197,8375353294700285845574),(1198,123708950970513),(1199,4722659249833927507985),(1200,1085497266528428203),(1201,128657491845258),(1202,14430027799),(1203,562999985160208413),(1204,14430126215),(1205,129207784546474),(1206,136905574121625),(1207,132505111470256),(1208,114363102478471),(1209,4612217505313207337019),(1210,563014832191529054),(1211,16712106137),(1212,508960090113040416),(1213,3468343696068628963350),(1214,1035945575999725770),(1215,409875396927135769),(1216,113260167282715),(1217,1941716),(1218,131951865233435),(1219,127008761127081),(1220,136904701657257),(1221,4501428942383385894943),(1222,1085496717980573866),(1223,129206845038795),(1224,9335169526511208890573),(1225,1135039056150757441),(1226,113253993013263),(1227,1089970077414260850),(1228,133606569337043),(1229,4612231017210325770269),(1230,98967590600762),(1231,133055538421906),(1232,98967590600734),(1233,98967590600768),(1234,563017031415767100),(1235,1099011915513651385),(1236,136905506963637),(1237,950316152130297935),(1238,302090619030650835145106874395),(1239,1044962122311319758),(1240,3357573159633824243729),(1241,136905574195431),(1242,4612194960923368488992),(1243,9298276039463033012434),(1244,4722803383715848519697),(1245,136905506906325),(1246,423388398255300637),(1247,62870046267194771252543623),(1248,8671005660219488985293),(1249,8671005666267205632207),(1250,1094503917571063974),(1251,72845455256526777952116878),(1252,136905506857170),(1253,1736907),(1254,16712106135),(1255,136905573982418),(1256,423388397718429725),(1257,4612122903329330561056),(1258,14630510638),(1259,127008023134415),(1260,72544035255679487509848158),(1261,1035945567341568064),(1262,1121528814205984976),(1263,544971293066526745),(1264,1094503917638443174),(1265,8486488679886492393677),(1266,409860003831472150),(1267,436900846807556128),(1268,576514084724998176),(1269,436866758121570326),(1270,119861130453138),(1271,4353940565334864707654),(1272,549492486960726042),(1273,1139547611030405333),(1274,133605831123122),(1275,563003286044147744),(1276,67707889606629674098884639),(1277,981897972759781408),(1278,1139547611030405324),(1279,8486466158589753516171),(1280,8634058125577939419334),(1281,9150287705671201398812),(1282,9150566928848098377817),(1283,544988885588344857),(1284,1139543212648366256),(1285,1012661248707141040763291418634),(1286,1121529914053157077),(1287,1094501717474189519),(1288,133597307232307),(1289,12507189738243388162054),(1290,9298172442926768193692),(1291,601677549331031888558731780127),(1292,4501523517975896342554),(1293,391848903789723673),(1294,9298280541963685781712),(1295,1139547611231781052),(1296,576514084724932640),(1297,136905305669845),(1298,14430126265),(1299,70730646931632093585334476),(1300,139104060317884),(1301,391830761847857166),(1302,1008923428546789520),(1303,1135039063265132746),(1304,963872035351486494),(1305,76473450479738995181469900),(1306,3468397731017753075726),(1307,932325396946477086),(1308,15100502046),(1309,9298276039463032750258),(1310,833236304170188832),(1311,4722884453457950367791),(1312,1085466478122246174),(1313,3948026620171965292614),(1314,16443400396),(1315,4353895520541424107599),(1316,2068998919981883390543564107759622),(1317,134705611301043),(1318,15704481822),(1319,1121528814205984944),(1320,4464548966684519170080),(1321,4501275802401184669725),(1322,4501537039220810170433),(1323,16980582581),(1324,436900846807556125),(1325,16712081577),(1326,1139543211574436047),(1327,139104932765865),(1328,1139547611097038878),(1329,2072733),(1330,1139544862318485692),(1331,7600707137191037755434),(1332,73148498570861901959028942),(1333,4058540427786295001129),(1334,1736781),(1335,1139547611097555113),(1336,532351093299612825901819617354),(1337,1089990971021230278),(1338,133605361377433),(1339,1103448436743397464),(1340,53332220059680),(1341,10470252679),(1342,563017031415767069),(1343,1058466322848104590),(1344,127008022642823),(1345,9298194954321929101383),(1346,6789163015433339715729),(1347,9298280542513911357651),(1348,515045623493308057539496787994),(1349,15503908999),(1350,34156213124710336490422286),(1351,3579060181061500878873),(1352,129758144512172),(1353,1135044011537342695),(1354,9298240006267967209642),(1355,139104127639764),(1356,136905372786914),(1357,139104932921525),(1358,16712106165),(1359,16712007849),(1360,16711999657),(1361,1116991675178483832),(1362,8671005660219421343883),(1363,1135041812513841332),(1364,9298280544163245981926),(1365,1099011914909573335),(1366,133605361377415),(1367,9187307281415926661180),(1368,103912238358635),(1369,698140965169389598),(1370,4464630029828476837910),(1371,139104932765880),(1372,118207633670168),(1373,648580472037040158),(1374,316949525873647335261576888346),(1375,4722911471757179936800),(1376,133606165790750),(1377,127001244287006),(1378,136904432885932),(1379,1094495120404078731),(1380,1794143),(1381,10201325592),(1382,1053941280395296874),(1384,927840490828922958),(1385,136905372401833),(1386,139104932692152),(1387,128658296397871),(1388,981870484633411611),(1389,65892212976519090115174414),(1390,8265123242997524987979),(1391,481918149437243418),(1392,69518842897454578144632858),(1393,9335174027362258354361),(1394,481935193209790495),(1395,15704481907),(1397,1008905284121591904),(1398,85768014356507),(1399,13825204315),(1400,702611573541429275),(1401,117657945194519),(1402,1035926881885814886),(1403,3947868970543292342289),(1404,3579078210304491118609),(1405,1085495067438088337),(1406,968389380619190406),(1407,134705208270977),(1408,8265069139324829949967),(1409,41875225666782005104206695762565955729),(1410,3468199572634148716561),(1411,136905372786872),(1412,1089988765688979542),(1413,128656685785135),(1414,136355549028417),(1415,4612194984015730008111),(1416,3800452665383265624078),(1418,117656402239574),(1419,644064778452729887),(1420,963817602411536399),(1422,1058466322915647503),(1423,833228057832972320),(1424,1040445877024596103),(1425,1058466322915647623),(1426,986402681496150155),(1427,117570471193471488694116358),(1428,797205857883873312),(1429,8892389113150192607367),(1430,1121530463808970936),(1431,562985691509096480),(1432,1085497267669303441),(1433,8486488679886760837327),(1434,94018714427538),(1437,1085496716705767594),(1438,1085496717511073962),(1439,123705796829329),(1440,15101198369),(1442,8966135553199758000274),(1443,9187573055923462873297),(1444,563012083009413149),(1445,123709286514833),(1446,508942495779258400),(1447,139104933011625),(1448,16980295775),(1449,4722915986902283436079),(1450,4612194960923368480800),(1451,833234654902837280),(1453,132506251952273),(1454,436884902009831455),(1455,139104396091604),(1456,9335174030110970486991),(1457,122406174417886809864421391),(1458,1139543212648169648),(1459,1139545412208533739),(1461,7895895597313065795670),(1462,8670987648569691422859),(1463,129207784661199),(1464,563016481592844347),(1466,129206173704365),(1467,37783101264002722010882080),(1468,132505379938449),(1469,136905506906316),(1470,1085484070241411217),(1471,139100905963692),(1472,1139544312159985845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x271a567c3970b9d 0x147c35f4ae9864a 0x1ecc2894b138eb2 0x2c6e4a186be8f67) (w 0x2bda06ec0af01b9 0x14ac4754b3783ba 0x2226444875091d7 0x1c0259cc43d095d)) (q (w 0x8e45424b4389de 0x11dc1348a1e950b 0x2be05780e084d3 0x1a825acc05b0111) (w 0x248c3954b698aca 0x23f624988fc96e7 0x2e0e09b813d0ba9 0x2c2616d8b090e29))) (q (q (w 0x18ea5c2c0c50b4d 0x136c289463b88c6 0x149c3a94b87847e 0x1bfa133c2670e4e) (w 0x1d1a5c4c6fd08c6 0x212e425870d09ee 0x2e2e32a84f10c99 0x1a2a5c6c0b101c1)) (q (w 0x125c4914185830a 0x2e3e091861e8d17 0x1ab2127c19d049d 0x6dc3d24b918a4a) (w 0x1b04294874e9727 0x14843a94b9595ce 0x1ac429486fc972f 0x1b0c29487509733)))) (q (q (q (w 0x2aee55d86509737 0x1af25cec7b51689 0x146c3624b9f8a3e 0x6743a64ba18a52) (w 0x1ea432b4ba38d7e 0x18f25d3c6c5174b 0x18f25d4c6b100ee 0x13d43a14bab8f5e)) (q (w 0x2ebe2928652975b 0x154c3e7c8eb0f9d 0x18f4295864691d7 0x267428f868e9763) (w 0x149428f875c8d1f 0x1b1428c86c09767 0x13cc3814bb59766 0x1a408f8906976f))) (q (q (w 0x148c29586c09773 0x4bc09486009777 0x1ad42928722977b 0x4ec2fc4bbf9776) (w 0x14ac2ff4bc1825e 0x71c5ce4bc38c0e 0x243384b9d801e 0x44a5e2c00f001a)) (q (w 0x1dc5154bc79302 0x180c1d387029457 0x23e629388f89793 0x11925e5c3a70d85) (w 0x1d7a5e6c6390376 0x17fa5e7c615074e 0x260447b4bcb9796 0x7140454bd18c06))))) (q (q (q (q (w 0x2f4e279866c838b 0x3625eac3ef0e41 0xc3c3bf40338066 0xffc20184051792) (w 0x1bce5db86f281b3 0x2ede38384f90e39 0x1c1a5ebc3990c15 0x1892383c72509e6)) (q (w 0x1d5a5ecc63309e6 0x14da5edc71109e6 0x2e7a5c4c7051712 0xb1c43b4b9f9742) (w 0x2f7e3da880497bb 0x2a425e3c97b178d 0x2e5c3ae4a9188de 0x2e7c3a944d389a6))) (q (q (w 0x23cc1de4b979742 0x1a40f087ae91e7 0x1ede1b387b69743 0x2812276c36709d9) (w 0x1c9a5f0cbcb07e2 0x3ec3934ba7974e 0x222c5014be38d8a 0xb84256488b9796)) (q (w 0x2f9617183de9407 0x2f9e35d84f10d85 0x177202ec05d0115 0x44c03485e701f6) (w 0x3440ad4be9822e 0x13c43a34beb819e 0x13d43ad4bed89de 0x2fc627785f297df)))) (q (q (q (w 0x21843194bf38be2 0x1e4a430c6c30ebe 0x1dc54647938532 0x2fb45f78748951b) (w 0x1d5a5fac55317df 0x2d0c3814bf789de 0x2fe627a87449687 0x2fee37d84f50e01)) (q (w 0xa644eb836314e5 0x34004848094e7 0x2ff656b85528903 0x14ac37a4bff97de) (w 0x8340fd4c018d62 0x300e491864c841b 0x2182602cbb50aa5 0xbc0bd4c0783e2))) (q (q (w 0x302e2b586509813 0x303648a89e50c4d 0x1912607c15708bd 0x15ac3904c1189ee) (w 0x1d1427c87109827 0x18ac27c8624982b 0x17fc1cc86b28c4b 0x306619a89bc982f)) (q (w 0x2e7a60dc1930075 0xfe45884b9f8a5e 0x290e1fa8a429623 0x21a247ac3f911e9) (w 0x5a427448698a3e 0x229e29488a689d3 0x2cfa60ec13f12b9 0x12640f74c1f827e)))))) (q (q (q (q (q (w 0x3086095895e83df 0x93a582c12b1609 0xff44bd424f8a4e 0xfce27b83f292f7) (w 0x221a280c5410a01 0xfac50b4887891e 0xfe61fc85aa942f 0xaa20f1c56503c5)) (q (w 0x27c55942a987d6 0xfd61fa88f887d7 0x221a2d5c1e716f9 0x156450b48878a42) (w 0x23f61fb88fc91f3 0xaa21fcc4f907f1 0x236446a42a98246 0x6ee0dd87a491b3))) (q (q (w 0x285e2f284f30be5 0x174a559cbd31545 0x1ac25bec5f3073a 0x17fa5e9c6bb0526) (w 0x17fa611c6110a4a 0x179a612c60d0a52 0x194a613c5dd0a56 0x1712614c64509ee)) (q (w 0x3cc31a4c2b84be 0x30b609285d481e7 0x17d43938bb90c69 0x245c2fc4bb98cae) (w 0x245c08e8c2c922f 0x30be05184c6985b 0x30c6362856b0d79 0x1ace35983970d6d)))) (q (q (q (w 0x1da43a284950dfd 0x1952619c5530ed3 0x123c3a5486190c2 0x125437b4c358ea6) (w 0x12542f54c378e56 0xe5c3b74c3980d6 0x1cd41cb87168edf 0x1af424786ba9877)) (q (w 0x30fe03485ec987b 0x25ca620c28f12c9 0x2aec5d54c4389e2 0x7843b94abb8c9e) (w 0x2eae436832883c3 0x25ea622c8d70519 0x24b2623c389016a 0x2ff400e4c49866a))) (q (q (w 0x1c744d886ba9897 0x313624b85eb0c9a 0x97c0ce8aed0499 0x185c32b864f0c8e) (w 0x5ca627cb970c7a 0x15f42c685890002 0x107c226400182a2 0x8040be8001083a)) (q (w 0x93c56f81d30366 0x1bea000c19d0f5e 0x14ac38e417d8922 0x4c42eb41b38d76) (w 0x4c661689170c2e 0x19b4551839715d5 0x10765e886428403 0x265a20fcbaf0c79))))) (q (q (q (q (w 0x1afa2bec99d0a4a 0xe5c39745898a4a 0x1b0a2c6c7570e22 0x1b0a336c75b0a4a) (w 0x14a439646b38d66 0x2b6432349178d6e 0x27c0ab4baf95da 0xd2416688f297a3)) (q (w 0x2a560ab8a9491e7 0x30b63bb84890efd 0x1e72628c0cf0ff9 0x2f0431f4c538466) (w 0x16c0a44bbd977a 0x301202dc08f0116 0x59c0bd4bc18ee2 0x1ede3db84ed044e))) (q (q (w 0x13125e0cbef1781 0x2ef42014c0586ce 0x1dfc6168c4298ab 0x31545e58777179e) (w 0x964360477f87fe 0x1b7462186ac979f 0x2ddc3a54c2d8da6 0x30b42a98be709e2)) (q (w 0x2ddc0978c0296ef 0x2a925bbc01d185a 0x279c6164c4380f2 0x4bc4154c558ee2) (w 0x1dc46168b7718aa 0x315649186d296ef 0x1d1427887711635 0x269258dcb770eb2)))) (q (q (q (w 0x154c5f384ff04b2 0x13c43a544ff8f9e 0x1dc4616855309fe 0x3341c483490f9e) (w 0x2f0458d839701e2 0x1dc447d44ff8efe 0x1d64390874509e2 0x3341c4834909fe)) (q (w 0x2f0458d839701e2 0x3345b544ff8efe 0x269629589228eff 0x248a58dc7710da6) (w 0x2dae3ce82331786 0x18fc3bc88a50d99 0x1c725bbc0b50d5a 0x2dac35d864d0ef2))) (q (q (w 0x1dc427f8b77114a 0x3c25b5c0b5003a 0x2dac0668b77957e 0x1ab44d286cc96d7) (w 0xd7a4d2c7710da6 0xc3c6008bc180f2 0x309c3d084070612 0x30b627883e51206)) (q (w 0x25242068a9708ad 0x2a5e3d0828f0596 0xd0454b8a8d1801 0xa3c4918bbf1762) (w 0xe5c0788389071a 0x298c3154a8d985a 0x140c3ce4a9790ca 0x14ac54b8c578aa6))))))) (q (q (q (q (q (q (w 0x269454686bb0e3a 0x13fc5b5801d0ee2 0x3c425b8388952f 0x188a25bc403072e) (w 0x12dc54b4c5994b2 0x300a25bc4ff16d6 0x1dc44d2812f1762 0x2a5e1e7861e934b)) (q (w 0x2dae4d2863f0246 0x4dc09783cf0c2d 0x13fc25b89a516d6 0x180406687fc896f) (w 0x1ff61cb83a701e2 0x149436a861b0db1 0x1ff438589230a52 0x13c4356878b0d9a))) (q (q (w 0x298c30f461b8cc6 0x1b4c30d863f0246 0x186e25b877109fe 0x1c2e32f852b0ce1) (w 0x15f23fecbbf0802 0x5840b1877f11ca 0x1ff462885fb02be 0x100c1cb83a701e2)) (q (w 0x10045f6457d9246 0x3c23fec9030f46 0x1d1c4f383970802 0x1aec2da87fd0a4a) (w 0x186c25b87710afa 0x300c1e78bb0896f 0x12dc09b812f0c2e 0x12de3b884ff0c36)))) (q (q (q (w 0xc241878bc10d91 0xf961f285df080e 0xe9c0788a750c01 0x1b5436c83e5072e) (w 0x14ac29485250d9a 0x3c21f2c6ad18aa 0x186e1cb857d8712 0x149436c8a770989)) (q (w 0x27c053861b1246 0x1ab41f28663014a 0x3ac1d743e58da6 0x3fc58d86cc81d7) (w 0x1ab431f81230c3e 0x18fa3fec77107ca 0x269607e8903971e 0x198c4d2878b0d99))) (q (q (w 0x1ab427883e50ffa 0x279c1f2c7710da6 0x743b88c57096e 0x2a323c5c4b707ca) (w 0xe9c0788bc3019a 0x1ff60d98c2d072e 0xc24187830318b1 0x1ff407f8055080e)) (q (w 0x741f2804d0f16 0x269625b84ff0ee2 0x17e461188f31849 0x2e52479c0b5019a) (w 0xe241a4841908be 0xe5c1d380f111e6 0x14c3c587fd134a 0xf9400e877100aa))))) (q (q (q (q (w 0x100a3fec4ff096e 0x1c2c04f80a70c36 0x27c3bf85fa91e7 0x197c29285b6934b) (w 0x269430d80a70692 0x279c1cb83a701e2 0xf943fe878b11e6 0x1dc4601478b896e)) (q (w 0x12dc1f2878b025e 0x2ec407f86168ffb 0x169c07e861691e7 0x4bc3fe88f31762) (w 0x12dc1f2878b026e 0x12de4ec874487cb 0x1afc29588a50e41 0xf961f284ff096e))) (q (q (w 0x2d4066888b0bf1 0x3345f085f8896f 0x44c22a44ff816a 0xd042624455816a) (w 0x1b5429086d88f17 0x1ab429586cc8ffb 0x105c11d8b949117 0x4dc097861691e7)) (q (w 0x190a481c90313b3 0x193253ac6c9025e 0x169a53bc6d3025e 0x222a546c663025e) (w 0x14ac3904b1b825e 0x2d543af4b6b8d7e 0x2f86444824c971f 0x1b0c35481df11c5)))) (q (q (q (w 0x2fb4531863297db 0x1aa436d86c3171e 0x1b0a5f6c3e50eae 0x1c52601c7250a56) (w 0x4bc32a43398672 0xf9436d8bed1847 0x1b4c24786d487cb 0x161e02b858697db)) (q (w 0x30b62da848f0b95 0x18fa62acbef1895 0x1d2a62cc6ad0ef2 0x115c326846f0392) (w 0x1b4c35d86fb0596 0x31545fa84970932 0x316e1f28419003a 0xa3262ec7a71895))) (q (q (w 0x96428049919322 0x31863dc899098bf 0x318e5c582490df6 0x1b4c62f874b08d6) (w 0x31746258be709e2 0x105c62d83e5003a 0xa9e07d82a698cb 0x13c43698c5f0e95)) (q (w 0x2d4c35d4c6797ce 0x1932634c01d17ce 0x23ec24b86d30392 0x1d2a635cc69003a) (w 0x31ae635801d16a6 0xb2c22d87bb0b0d 0x186c1c683410546 0xe5c1d380f109fe)))))) (q (q (q (q (q (w 0xf94635846f0806 0x264227fcc5b18ca 0x186c1c683410f76 0x1d2c2018777019a) (w 0x1e8c27886d318be 0x316c1ff8c6909fe 0xd344db44ff87ca 0x12fc62f8c630fae)) (q (w 0x1e8c5f384f10da6 0xf9420b8c551896 0x13a262ac01d09fe 0x316e54888990372) (w 0x1aec3a38b710e95 0x742a984970da6 0x315420c8bef18b6 0x226451d474787ca))) (q (q (w 0x56c0ab816302b2 0x28ec2008b769477 0x13fc1f28c550e8e 0xa2c18e899089ff) (w 0x74345871c8e8f 0x89a27fc4ff18ab 0x282442381870322 0x89c0c1884788de)) (q (w 0xd043dd88c698cb 0x1eee066861b071a 0x11bc20186b31796 0x14ac5dd87cf0f42) (w 0x2eee27f83e507fe 0x31a644c81b91521 0x3c24f3c9e70d99 0x279c1cb8a050f76)))) (q (q (q (w 0x2efc3e787a108de 0x13fe1f284ff1776 0x1b62345c68b0b69 0x17ea3ddc6ad147e) (w 0x186c1de80cd059a 0xe5c0788c51074e 0x126444d86fa93cf 0xb3444b8553092e)) (q (w 0x3c46288bff0d16 0x7420c8403072e 0x1772345c4ff17de 0x12543584a058622) (w 0xf3c25b4a3f8d76 0xe5c07883a70c36 0x276e4ed86c89777 0x12dc20b83c9136d))) (q (q (w 0x3c41a4838913ce 0x1a2c2018397074e 0x5f43a144b789fe 0x3c41a48bba82fb) (w 0x1a2c25b8403072e 0x1a2e5da84b789fe 0x12dc1f28c5b1729 0x2932345c68b0832)) (q (w 0x3c447280b5178e 0xf3c0ac82c9157e 0x7420b83bd098e 0xd245bb474391e6) (w 0x12dc5cb874311e7 0x100a25bc68b09fe 0x12de27f84b713ce 0x2f4a3a1c7b905fd))))) (q (q (q (q (w 0x12da4f3ca830a3e 0x12de34584ff11e6 0x2fbc00e84d317f9 0x106444784b689a7) (w 0x29c083468b89a6 0xe5c1d389a50c36 0x41e25b868b0806 0xeea345c2c7181d)) (q (w 0x2694628861b02ae 0x100c1cb83a701e2 0x12dc2698107111e 0x125437e41078832) (w 0x720bec17d091e 0x2e545fa43bb95ae 0x154026887c89a7 0x316c1dd84d28c37))) (q (q (w 0x41e1f28419020e 0x1e9c1ddc7a11895 0x23ce63383ba89a7 0xeec5f384f118c5) (w 0x105c1f288f308d6 0x1e8462a801d09a6 0x1a7452643bb820e 0x14a432f44d381ce)) (q (w 0x134c5cc469d8b96 0x7462e869d0c36 0x29c26344d3896e 0x13c452a461b814a) (w 0xe9c3bb8c250c02 0x2b5c1c480cd0806 0xffc2698349003a 0x41c20b83bb0c36)))) (q (q (q (w 0x147c38243bb896e 0x20ac5d4807709a7 0xd244a283e88d3b 0x116c237847116ee) (w 0x28ec02a805301fe 0xeec1f284b707fe 0x2dd202ac4ff020e 0x211c0c481c70772)) (q (w 0x13143db84df18ca 0x29404f80a70c36 0xeec25b83e500aa 0x2ec202ac4ff020e) (w 0x13c42a981079636 0x2f021dcca77092e 0xee402a43bb864a 0xb2417f43b9803a))) (q (q (w 0xa3c4ed84b7864a 0x743dd8a7689bf 0x12dc32144ff80aa 0x18f225bc28f0526) (w 0x13fc09786531032 0x15400e8a77092e 0xf3c16682d089ff 0x137c1be42d1877a)) (q (w 0x12dc1be44df81e2 0x3c41cb84df025e 0xf2416883350692 0x13c448183ff0f0e) (w 0x31405542d194ee 0xb44546834f03f2 0x240c5de83e509fe 0x2a32168c0550772)))))))) (q (q (q (q (q (q (q (w 0x240c16880ff01fa 0xf7a02ac0550772 0xc9418242d191ce 0x12de1928b248773) (w 0x1d2426fcb530d51 0x154336805517de 0xecc0f8845289ff 0x105c3a882ad049e)) (q (w 0x1c0c19283bb0606 0x26c412480670be6 0xf9436180fb0f56 0x1aa436d8655025e) (w 0x1724601872509fe 0x96447c445380aa 0xb2405a866a8cdb 0x1aa43d388b911ca))) (q (q (w 0x147c452875e8cd7 0x114c361866b09be 0x1954097874909fe 0x114e02a85c90db6) (w 0xce226fc1d50955 0x100439280fb025e 0x1b6c22984ff0d86 0x1b0c29580550caa)) (q (w 0x1c5219cc0550e4a 0x2392335c74911ea 0x1c0c3358715819e 0xef420b82ad058e) (w 0x7e419c834f098e 0x15432a86a909fe 0x9bc032433988a6 0x9be1db838880cb)))) (q (q (q (w 0x114e32783fb0e1d 0x13fe16383b511d9 0x1bd2335cac90f95 0x1aa6577864707fa) (w 0x19ac068838d0536 0x8cc3ba470f9592 0x21dc14e84188eef 0x1eee00282c71126)) (q (w 0x1932423c0d10439 0x195a479c71d07ee 0x131a47ac72707ee 0xff433449a58446) (w 0xfdc33843fd8b4e 0xfdc32846698b4e 0x2e842f34a838e42 0xfdc38f869b0d6a))) (q (q (w 0x2afe62988ca8d37 0x1e2a577c10505fd 0x144182478b89ba 0xd041c28aee9637) (w 0xe1458d8aef8416 0x82c35488e7020a 0x1f2c38780cf0cd2 0x51a4d2c9a51592)) (q (w 0x4145e0840b07ae 0x2bbc11184c506ce 0x82c4d284170596 0x1c3c06786690d52) (w 0x269656487cb019a 0x2754541869b1575 0x2aee1ea820a8d37 0x1a6a577c3f70d69))))) (q (q (q (q (w 0xb04181806700f2 0x10043348341051a 0xe2456487cb0e1e 0x269420086690b2a) (w 0x1a6e3878ac90f96 0xe22592c5bd0209 0xb2c2c3845b1332 0x1004334869b082e)) (q (w 0x1f2c4d28b250e1e 0x131a34dc20b1592 0x1aa24ccc1f9069a 0x193234dcac90d36) (w 0x1942386c70d07f6 0x1f8a4d2c71107f6 0x210440f8b0f16a2 0x1a6c07883fb0c7a))) (q (q (w 0xfee22989a50e1a 0x10641fd8b510405 0xfee3f287cb0d36 0x232a1a1c3430711) (w 0x1514265853310de 0x17043eb84630a96 0xbe2229c70f0b96 0x16dc22985c9077e)) (q (w 0x2aec34d870f0416 0x2752229c3fb18a2 0x193a386c11b157e 0x2b2a3f1c71f07ee) (w 0xc0c03e870d028a 0xb7c18d8a8311ae 0x1c3c33480cf0686 0x82c1fd84530d52)))) (q (q (q (w 0x1c3417c883a8e1b 0x19a406783430516 0x1a6c3878abb08a6 0x1a2c1fe445387f6) (w 0x1a6c20c870f18a2 0x21da1fec45307f6 0x33c1a1868b857e 0x114c1fe86a90cd2)) (q (w 0xfec34d84190e1e 0x114e1b280de87fb 0xfde39183f70ca5 0x20ec55d857f11e9) (w 0x1f8c34d83f71506 0x87c28b457f9592 0xe1c14789ef086e 0x2aec17c83630712))) (q (q (w 0x1f8c207857f11aa 0xfec54188f30a9e 0xbe634d8ac907ee 0xc6c45483d50909) (w 0x165444b888f08ae 0x2b2435482f90596 0x1a6c20c820b07fa 0xfde0ce8ade85f3)) (q (w 0x82c19089e31189 0x18f21fdc2f90f96 0xb9c22243fd95de 0xd9c4e7454f918e) (w 0x19c433457f86c2 0xb7c1738303095a 0x6742a7857f051a 0x275419085510fc6)))))) (q (q (q (q (q (w 0xfec5648abb07fa 0x231a2a7c20b05f2 0xc842a58545112a 0x2aec47a83fd04b2) (w 0x82c17c88cb1592 0x12b4043878087fb 0xb7c1738b3b0606 0xff42bf828d0a8b)) (q (w 0xc8438787c50a9e 0xbe61fd82f90416 0x1e400681e700b9 0xfee56486a880bb) (w 0x56c44842f985f2 0x14414c84331142 0x1f7414c83fd860a 0xfec33582f90e1e))) (q (q (w 0x275c3ef899e8a97 0x10ce10582f90866 0x10cc2a7c7df0f95 0x412219c3fb0416) (w 0x152c1fd82f9141e 0x82c2a784330416 0xbe655488d48417 0xd841b389d711a9)) (q (w 0x10ce03387ae87f7 0x152e0ad81611529 0x1af435f82b70d89 0xd04496454f8c3a) (w 0x15aa2bfca0d0aa3 0x844059466984b2 0x154a059c0df01ca 0xfd439342118416)))) (q (q (q (w 0x1c9a335c7530e0a 0xb7c16740f381e6 0x16c4245874c859f 0x1aa6609871e8d37) (w 0x1c3601480250719 0x1b72335c0f30cd5 0x1b5c30f86d51692 0x1f2e1058c0c8e1f)) (q (w 0x193c30b8b490ca1 0x1f9657683f48fc7 0x207e32386430c9e 0x20ee2aa85570ead) (w 0x210609581210ba9 0x1bea433c20b1315 0x219a437c70309e2 0x2d41c488a1866a))) (q (q (w 0x23165168be49153 0x1cb456e85cd0c91 0x235e4e9863e9197 0x1b52479ca750ded) (w 0x1b3247ac72d025e 0x9645c4499f825e 0x273e13889a58d92 0x1bdc364813d0bc5)) (q (w 0x232e465871893a7 0x18fa4eacae50ca1 0x267c32349e38b9a 0x27be47a864e933f) (w 0x189a387c3d70e1d 0x18fa507c6470242 0x47630f8601023a 0x274253ac1270bed))))) (q (q (q (q (w 0x3cc1fa49d18416 0x82c4b940f38e4e 0x2a0e105840292e7 0x1aa636682590d51) (w 0x302a4e7c9cf0e09 0xac44f18259025e 0xffc3548a8313de 0x27564ea872093c7)) (q (w 0x26b615889ad07e9 0x255254ac12f07dd 0x239c1f349558416 0x2aa6492841505ce) (w 0xe2455dc3350101 0x1c0c1198603019a 0x10ec6248080957f 0x2cbc1148abf0a2e))) (q (q (w 0x190c31186c90242 0x2b6a55fc7050dea 0x193c31680770242 0x1f9600e820b0fca) (w 0x1b52564c20b157e 0x2bb456483f587ea 0x2b6442f4ac9957e 0x191c38f8627003a)) (q (w 0x1d4a564c20b1592 0x3ce55f8ac901e6 0x6dc2898237038d 0x116c25684410976) (w 0xb7c14b88c708ae 0x28541f3840905ce 0x3cc554892d06c2 0x28441d640f387ae)))) (q (q (q (w 0xac40ce88a708a2 0x82c4dc43ad8416 0x284626d89b29373 0x12b255fcc5f0aa5) (w 0xb8c1738ac99652 0x124436a4acb87be 0x124437a4add8d92 0x19b437b4aef8e3e)) (q (w 0x1244336872c9693 0x2d260bb8add1692 0x1f3c48f81d50ced 0x105c4738aca8cef) (w 0x82c55f86549597 0x2d4600e81c9157f 0x2d425a9c20b143a 0x2d4c17183df141a))) (q (q (w 0x2b2c10580f30f9e 0x2d72565c0f304e2 0x141610584030a0a 0x754411819d0cb5) (w 0xb8c17384ad0cb7 0x12e420b88e707be 0x1c7c37a85050e4a 0x96456587190c8e)) (q (w 0x82c07982710f9e 0x18fc57286d49597 0x2b2c36686c916a3 0x193c1d688229597) (w 0x3cc56588f30f9e 0x2b9447a43ad84b2 0x3cc56588f3075a 0x39401182a2875b))))))) (q (q (q (q (q (q (w 0xeb45a84823871a 0xeb60798acb11e6 0xeb447ac99f0e31 0x2bba1d6c0f31596) (w 0xeb607983ad1692 0x249420a82e705a1 0x2b2e3f384c485a3 0x19da44ac7cf1129)) (q (w 0x2afa33bc259118a 0x11cc4d048c584e2 0x12be25784ad0882 0x23142c58a41129a) (w 0x9c433b87cf0c92 0xd9c56546778416 0x12b417183df06c2 0x96407987cf1652))) (q (q (w 0x9c433b889501f6 0x19de12c80f3075a 0x290244acb8b12a9 0xb8c25748c58b16) (w 0x24b41b0858b07be 0xb441388895118a 0x3cc33b8787075a 0x8f40668822895f)) (q (w 0x1cac30484f10e66 0x12bc097812712aa 0xb4413886770236 0x1732257c0f3075a) (w 0x312443342ef85de 0x3cc16886778f9e 0x12be1d684af0c7e 0x208e5ae8229155d)))) (q (q (q (w 0x1c9244ac2e312dd 0x267c12c85051046 0x12bc38c86470d9a 0x12be07982710f9e) (w 0x208e36484950da5 0x19b437a84950e39 0x12bc4138c371046 0xeb607983ad05a2)) (q (w 0xe22257cae50e59 0x28345f248c59282 0xb9c4634941943a 0xd84496494d85c6) (w 0xb7c5ba889492df 0x29062208bc4933f 0x1c9c20282ef174d 0x1b74097820b0cae))) (q (q (w 0x1c14079873504e2 0x2552079c3ad0cae 0xf5c3f142ef9076 0x20ec4d243ad81e6) (w 0xf5c10587e48fc7 0xeb407d87e307ea 0x1b4a1d6c0f30f9e 0x1aa21fac6db09e2)) (q (w 0x1bf21d6c0f3075a 0xbbc2d8c5b10d36 0x1a6e3e789ce85df 0x194432a84630bb1) (w 0x232c4f1866d0c9e 0xbbc41d87cf0d36 0x118c2ec89e28d37 0x1b3c36b86db0daa))))) (q (q (q (q (w 0x1f3c177869b0d92 0x3cc1d686a91076 0xeb623189ac85df 0x26dc51783350bb5) (w 0x82c3b4841511ce 0x3cc41d88ea8bb3 0x306431545db8416 0x176c2788aa9125a)) (q (w 0x82c07982ef0bb2 0x3ec56545d987ae 0x14d412c84c91142 0x176436d865504b2) (w 0x1766079883b0f9e 0x319a2edc20b1865 0x176c278872b14ee 0x19522edc83b0f9e))) (q (q (w 0x176c39986db0cda 0xbbc07985d905a2 0x176e3b489548bb3 0x1c742cc829105e1) (w 0x11a4268892502ba 0x14d4143830d08c2 0x112420981e30a6e 0x122c337871b0dc6)) (q (w 0x1f3c10582590dea 0x1b3439287211076 0x78e07982ef0bb2 0xa1e07985b112a9) (w 0xa1c55483d705a1 0x2692143c0f30bb6 0x2aa438787e50f9e 0xa461eb820b01e6)))) (q (q (q (w 0x1b2436b83ad0da9 0x15ac4ea42ef84b2 0x1b5454a864e85e3 0x232c4e782f10e9a) (w 0x1f3c14882d105de 0xa1e143854d01e6 0x162148c7cf11b1 0xf5c30f407f80fe)) (q (w 0x78c079829085df 0x19dc31f42f1850e 0xa1e14382f104b2 0xbc62ab855b0dad) (w 0x215a143c0f3050e 0x1302186c2e305d2 0xe1c1d6c50f084e 0xf5c55486a88827))) (q (q (w 0x1aa2234c28701e6 0xa1c079846905a2 0x1c842ab829088d3 0x11a4366825901e6) (w 0x26fa0f1c1e3050e 0x2aa433542878e1a 0x29c2148c3d703c6 0x1d4c234c2b10416)) (q (w 0x1f3c148873505a2 0x78c3ac87270e0a 0x262c32b40f381e6 0x1c9c3e7892d066a) (w 0x3ce10580f303c6 0x29d20f1c20b0809 0x12bc32442918242 0x1bd41878720880b)))))) (q (q (q (q (q (w 0x13460cb8772895f 0x15ae38c82490c91 0x16661058aed075d 0x176640a8b0d0dad) (w 0x176e10582490039 0x129a335c3d501e5 0x109c29c866d85c6 0x1e2c26384c507c2)) (q (w 0x19de1c483870446 0x1e8433b83350b31 0xf843f3878a8b33 0x244c2f3865b0f9a) (w 0x4dc12b849115b2 0x189c38c871f0c8e 0x1e842cc86f50d9a 0x196e12b885c8b33))) (q (q (w 0x11ac1f082e31321 0x19ac0798599082e 0x180c06682a68b33 0x188c3218257140e) (w 0x82c37b86c90e06 0x3ac10580d8854f 0x2bb43d084050416 0x48432440d99036)) (q (w 0x3ae48186cf0c52 0x3ac3d080d9054d 0x1bd45ea871881b3 0x19ac2cc80eb01b2) (w 0x3ca06cc0f314c6 0x124439642a794c6 0x82c08944058dee 0x2b406380de8b33)))) (q (q (q (w 0x19de1058a548cd7 0x11520a9c1530719 0x195412b82790466 0x2d462c87790c2e) (w 0xdb41d783350712 0xebe1058aed0a56 0xebc22ac3d51035 0x30dc5b9469b81e6)) (q (w 0x3ec45481128d53 0x3cc34d83d90c92 0xf82089c20b0a56 0x249420a82e708d6) (w 0x14e445082b28d37 0x1c3e29580f3124a 0x1c623bcc0b50b31 0x44e079811307aa))) (q (q (w 0xebc37a899117a9 0x24b41b083e105c6 0x206c06c80f30d36 0x72089c11307fe) (w 0x44a1d7c20b0c0a 0x14ac4334113854e 0x25341b083e0854f 0x11bc49283d5125a)) (q (w 0x1a6e1ea869a8fc7 0xf5410589bd0c51 0x3cc34d892d066a 0x1c3c324469b81b2) (w 0x1a6c1ec87330d52 0x82c29580d901e6 0x17641ec87e28d37 0x4d42f345d99036))))) (q (q (q (q (w 0xf6420586270652 0x1a6c366871907a2 0x364089811b0bb2 0x240c08940d981e6) (w 0x3660798a6301b2 0x2a2c186807f02c1 0x1ef411e82e90292 0x5c4107826b037a)) (q (w 0x104c1a6836107c2 0x135c2878585059e 0x3cc06c83d50206 0x1b456d881e80ff) (w 0x52400e81bd1232 0xb8c174823d04d6 0x130c1f081710412 0x161403f841708d6))) (q (q (w 0x3641ea84d711e2 0xf54075820b01e6 0x1fe0798a6301e6 0x9aa081c4d7134d) (w 0x5c4024820f0386 0xd842c284d707aa 0x158c2b386d68227 0x24b453181128413)) (q (w 0x3642c2807f0206 0x1e7c36b407f81e6 0x1d7c2b086dc81b3 0x23fc2ff40f3901a) (w 0x1b1430e86c30d5a 0xf8c50a811b00fe 0x18f41e085dc8207 0x40c0a286b10c3a)))) (q (q (q (w 0xf8c03f8a150236 0x40c1b089448207 0x44e2a786ac8207 0xa442fc81330c2d) (w 0x244432b411d823a 0xadc328426b8ea6 0x18d409086dc8523 0x40c03f86b4859f)) (q (w 0x1c1413586348207 0xba6105879084d7 0x1ad4358890d0d79 0x1b32186c20b04ce) (w 0xc32194c7270ab6 0x2874496833500fe 0x40c1f1857f121e 0xc3403f8112861b))) (q (q (w 0x2dd456285128227 0x12422b88950976 0x25bc1f382e7125a 0xc3608181131552) (w 0xb9c186879b11a9 0x24b44b7804907ce 0x40e08181131552 0x1ac42ee89b90d6d)) (q (w 0x9c408d807f0227 0x100a186c10307ae 0xf0610586b71796 0xf021f1c3611809) (w 0x46c03f830d027e 0x40c1eb894104e2 0x156c1eb8112861b 0x452201c6c50d5a))))))))) (q (q (q (q (q (q (q (q (w 0x1fc20141158416 0x7a44ce44038206 0x8d4057441383ce 0x104c44a88b68a9f) (w 0xc341e080cd0a9e 0x1ab4362855b0806 0x250403f810307ae 0x2312186c10307ae)) (q (w 0x4bc31e43c18416 0xc34201c6ad0d6e 0xc3603f810307ae 0x1ac435e8be7125d) (w 0x176603f830d01e6 0x17741e080b51609 0x243c20581430c7a 0x104c44a43c18416))) (q (q (w 0x18f409781131352 0x156c1e083df0d6e 0x1b14356801d0562 0x40c03f86b10d7a) (w 0xc3420b88e704ce 0x17a2089c20b0bb2 0x44c35a430d8eea 0x11a435b411380fe)) (q (w 0xf5c35886bd0d7e 0x44c133810300fe 0x452089c07f0d6a 0x264c36e426781ce) (w 0x2f9c2a942f185e2 0x40e1eb81028783 0x126436285550781 0x82c36186b1003a)))) (q (q (q (w 0x1fc3e7811305a2 0x4ac48943c18206 0x24b425d88d488d3 0x176651183de8aa7) (w 0x2dd4220858b1339 0xb9c16f8895094e 0x1fc4b783df05c6 0x44c08182d10782)) (q (w 0x11745d485d08d37 0x740ef8a3f0aa6 0xb7c356820b0d7e 0x1fc34d85d905ce) (w 0x40c08982d10782 0x44e1f786be8207 0x24aa168c0770229 0x4d42eb43c18416))) (q (q (w 0x308c39941358c2e 0x154e0e38bde88bb 0x18f45d481211469 0x7430e86ad0d6a) (w 0x40c531820b00fe 0x4d6420813480ff 0x174608d840b065a 0x1fc496896f14d1)) (q (w 0x1c0c24887508bb3 0x1c1424887528d37 0x45e10581168d53 0x101a1bec20b06f9) (w 0x82c08c44078416 0xec610583b08233 0xe0a1c0c20b0701 0x82c1bf43838416))))) (q (q (q (q (w 0xece10583b286ff 0xbd2179c20b05e5 0x82c17b42f58416 0x1c3e105882e85ef) (w 0x12e23c8c20b1229 0x82c4fb44b98416 0x1e7e10588188f37 0x26f200ec20b0039)) (q (w 0x82c4ba47e38416 0x128610584a08fcb 0x22023f3c20b14a1 0x82c52c480d8416) (w 0x20661058ada902b 0x10c240fc20b1285 0x82c46e44318416 0x15be105856e905f))) (q (q (w 0x2c1241dc20b1579 0x82c47748418416 0x219e105892290af 0x152440c20b17d1) (w 0x82c1f240558416 0x22861058c5687cb 0xec2105c20b0671 0x1b6219cc53f055a)) (q (w 0xec61ea875d0ab6 0x452454c7df0bb1 0x232e08f88c581da 0x1b4a38bcb150e2d) (w 0xbda46cc74b0ab6 0x156c36448dd8526 0xcd41c148eb8e0a 0x11cc5ba84ac91df)))) (q (q (q (w 0x195c2ad863e91ff 0x24361a283729207 0x187a092c1250bbd 0x9ac2ad86d51222) (w 0x9ae194890311d6 0x143c25384d91305 0x15044ad88e69227 0x162c0e345438a86)) (q (w 0xb7c135899f08ae 0xa4c2a1828d05ce 0xec41eb871711d6 0x27241f3426b91b2) (w 0x9ac4be82df0092 0x10ec220843707ae 0x71a135c3b11226 0x13641b088ff0eda))) (q (q (w 0x3bc1f3833911ce 0x102c3ca89030a8a 0x40c08489130882 0x15161d8832904d6) (w 0x225418180871771 0x105c473828d05be 0x244c21d840b0a8a 0xec413581030212)) (q (w 0x1241c341098ab6 0x3bc19c4545919a 0x42400e43399206 0x4261eb855b0c6a) (w 0x187c08d89071205 0xce4205830300ce 0x40c1eb81090c3e 0x40e19483b104d6)))))) (q (q (q (q (q (w 0x143c21b854311b1 0x1c5c46c829309b2 0x243c2bf88eb141a 0x40e1d881030642) (w 0x40a084c0b5022d 0x9ae1ea81038fbe 0xe0219cc2ad05e5 0x279457843b18526)) (q (w 0x22541f345438b32 0x1db603481168aff 0xbd22f2cb190bc9 0xd8462248d99882) (w 0xe841d2859c91d7 0x244e2a084069207 0x277248ac3d70c61 0x138c4cb890f08f6))) (q (q (w 0x2a4c54d89b314b6 0x25bc48749198876 0x248e48c884b0642 0x3bc55d87790711) (w 0x46c31887230ca6 0x248c20583d70fbe 0x246442583d50eba 0x246607385988ef3)) (q (w 0x72491c067022d 0x48448a46a18d42 0xf5c4398630922b 0x77c2a083d50eba) (w 0x194c48a87790eaa 0x18423bcc6d9003a 0x4ac3ad88738eee 0x1b645f986a70ca6)))) (q (q (q (w 0x18c248ac5410ef2 0x77448a81410f5a 0x1b645f986c10d4e 0xe2248ac5410ef2) (w 0x21cc475c0cd11d6 0x2fcc095875b0d4e 0x15043bc8b090db2 0xc12439c9150ca6)) (q (w 0x236408b491580f2 0x514475492b8a9a 0x194c093827c828b 0x21cc0a286110466) (w 0x1d6c2a08b090db2 0x20cc13c48eb8ef2 0xcb420581431067 0x8cc47581df0eaa))) (q (q (w 0x1a9c0a28611024e 0x1d6c36c865310e6 0x5162a087791612 0x1de636c85411065) (w 0x19c03b880f0e01 0x1ea441a8722901f 0x1ecc4cb47798ef2 0x6743a7898d08e2)) (q (w 0x8a4139809b032e 0x76436085470e7a 0x1a9c0ef875503ae 0x194c36087790db2) (w 0x24240e2899684e7 0xd8c2898237047a 0x21120e2c389071a 0x77c36c4779819e))))) (q (q (q (q (w 0x22c03081488f67 0x216416485b68117 0x4b408b48338606 0x4b4034801c825b) (w 0x21160a287310be2 0x1c04439c0770039 0xa341b3851291d7 0x212c419831f125f)) (q (w 0x1b643bd86c09067 0x1c8c0a283770e62 0xddc422823d1066 0xdb40a282db0736) (w 0x4bc36c477b8ca6 0x20ce08b81450e62 0x20cc033877b11d5 0x1fea3bdc3770ca6))) (q (q (w 0x1b043c88631027e 0x8f406286d9025e 0x4b23c8c1450e62 0x1a9c3c885f100d2) (w 0xb6c1cd83770ef6 0x4b632981450e62 0x45400d80950185 0x110a061c11703a2)) (q (w 0xd8c1b285150482 0x30c03485f1051a 0x13ec144842305ae 0xe242d785b30af2) (w 0x35411e80cd0752 0x1c4c2a686ed0e7a 0x194c36c812f025a 0x13f424e81450e62)))) (q (q (q (w 0x90605b85988187 0xb5c3f98569164e 0x1b0446a8363051a 0x1bb439e83890cea) (w 0x1cc436c812f0d0a 0x1bc0398611028a 0xb6e32980770e02 0x1c8c4da88a50eb9)) (q (w 0x1b6409780b513ca 0xb6c36081450e62 0xb6e3898653093a 0xb6c08b80d704f9) (w 0x4bc09680c30c22 0x1cc432985410db2 0x22843ad40c3828a 0x4bc2a3854d0186))) (q (q (w 0x1cc432985410db2 0x140c13e40c3828a 0x150436c812f0eb6 0x51439880d78ca6) (w 0xd8c536828885b7 0xea428983890b66 0x13f406a823d019a 0x28f452285128513)) (q (w 0x150436c812f05ae 0xb5e1c481450e62 0x265a1cdc07705e9 0x15d43ae84e5035a) (w 0x8ac11782630a26 0x1cf413e827b0452 0x89a0d6c5410d0a 0x1672131c5130152))))))) (q (q (q (q (q (q (w 0x1b6409782d7035a 0x184452d87310ca6 0x30c3aa82db0512 0x1bb40a2812d0e26) (w 0x139c4cb41ad8e7a 0x16c16081e7051a 0x1dc38083250606 0x45c02dc65300ce)) (q (w 0x1cc432986d9025e 0xb5e2898a5b028a 0x306c16b88410be1 0x33c2db821f0a2e) (w 0x1b640d680b501a2 0x1d5416d82890ca6 0x1bb409687130186 0x33c2db40c38e7a))) (q (q (w 0x24c01941ad81a2 0x24e05b85728067 0x30a05bcb290eb9 0x1ecc1ac8407074a) (w 0xa2618f8755051a 0xb5e002800b01a5 0x1cc416dc12f0ca5 0x2c1a1d4c6d9028a)) (q (w 0x150454144fb846e 0x1cc41d4812d0a07 0xa222bcc713028a 0x1cc42a08309064a) (w 0x33430883a9028a 0x1a9c03b87010af2 0xe8406142898ca6 0x1a9c0a28731074a)))) (q (q (q (w 0x15dc0198b628187 0x954360403380e6 0x814117803302ba 0x1cf413e827b0b32) (w 0x1b642a086850dda 0x2141d480b50d4e 0x15e406686110186 0x30c48983170ca6)) (q (w 0xea40a287310f66 0x1a9c2bc80cd0c22 0xec02d89cc8067 0x2fbc01987550d0e) (w 0x33406881ad028a 0x194c35380770e02 0x1a9c144880f0af2 0x2d408b85790ca6))) (q (q (w 0x17c2019c6530752 0xea432980330eda 0x6c2019c6a7016a 0x254022801b02fe) (w 0x45c08a81d1039e 0x10ec57d401b840a 0xa3202dc6751612 0xc0c25682e1038a)) (q (w 0x16c4258bef0d0e 0x17c419281d50066 0x16e36c86a703ba 0x1cc2042c34b1235) (w 0x98a0bfc1450a06 0x9cc25641ad9812 0x9f400d827a8363 0x71623d88ce8037))))) (q (q (q (q (w 0x2a6c20d8989132d 0x277421d846f08f6 0x19c17d81b083a3 0x184406181d500b6) (w 0x296c0bd8263047a 0xe2414c841917de 0x1c4c0198847071a 0x23a02dc17f025a)) (q (w 0x1c34151408b8116 0x8f44cb881d0116 0xe246048263046e 0x296c0198145071a) (w 0x7742f881d517de 0x4b438986d90d4e 0xe22047c17f00b6 0x8f40bdc38d035a))) (q (q (w 0x296c04780c30c22 0x4b4389803317de 0x744543408f82fe 0x514398838901ae) (w 0x30e09687130066 0x35e36c8bcf0a01 0x5d421e82390329 0xcfc1248722832b)) (q (w 0x12b423c828d0d82 0x1c0432980d70eba 0x1c4c019838900b6 0x1a9c485875b025a) (w 0x23c0bf80c303aa 0x4b44958712811f 0x30e32986a700ee 0x5fc02d87010612)))) (q (q (q (w 0x138c4d9405b811e 0x27740e0890a811f 0x6b6450840681af 0x30a00bca6b002d) (w 0x1d540a28731061e 0x1c4a061c17f00b6 0x30c3808675025a 0x110a061c03302fe)) (q (w 0xe2428b8263030e 0xcc35386d9163e 0x212c5f7805b0eaa 0x1dc00d405b8186) (w 0x1b6416d805a8187 0x84202dc1450e62 0x1264108412d891a 0x5fe07d8118828b))) (q (q (w 0x194a0c3c2db0db1 0x6c62f886d90256 0x194a0e0c07916b1 0x1cc460f86310242) (w 0x61e0d886d9030e 0x4b20d8c32d1681 0x49c32941d18aca 0x61e36c81870c22)) (q (w 0x842102c0770ec1 0x12340f042399092 0x92602a86da83c3 0x35a139c2ad05ed) (w 0xc243f342898642 0xb6e29182108547 0x144a170c0fb0d59 0xb4400e42fb8426)))))) (q (q (q (q (q (w 0xe962dd846c8743 0x1b121d4c4b30529 0x187a21ec6ad0ab6 0xbc408183370fc6) (w 0x18d2236c27101e6 0xcdc236855b0fc6 0x3cc17881030652 0x1f7c38b843d04e2)) (q (w 0xca613883d704e2 0xc844878a9312dd 0x9c408184b30652 0x1f5a21ec2f101e6) (w 0x22a43ca86630ab6 0xbc408184b31526 0x10f419480f304e2 0x11043bc823700ba))) (q (q (w 0x22a42a28909052a 0xe2406d81471526 0xd9c289840b06c2 0x12cc194843d07ae) (w 0x9c417880f30206 0x13ac0b481ea80bb 0x21c25880870a26 0x15fc14682df0606)) (q (w 0x102c1eb87df00ba 0xa542208a931152 0x40c2598329087a 0x17617880f304e2) (w 0x36e4d1856715d5 0x17a43968af70c91 0x1b5457b863e81e7 0x1f4407985670bbe)))) (q (q (q (w 0x6dc44c801d03aa 0x110420c8aff01b6 0x161428b8b070a26 0x172079c05d07aa) (w 0x2bfc06d410388aa 0x36a0b4c47b0a1e 0x62414684790426 0x40c079805d07aa)) (q (w 0x11e4253850d0d22 0x3cc3dc805d051a 0x2d7c25640f38206 0x3ce02e87b901e6) (w 0x82439785650d9d 0x3cc104c3d50313 0xd8451240f380ba 0x17408184e30a26))) (q (q (w 0xf5402e40f381e6 0x6dc2c381a88427 0x1742528b608353 0x6a608181a903da) (w 0x83c47881b90f49 0x82402e42378a26 0x1cc4193862884e3 0xc9c36c42f18ace)) (q (w 0x287c3e882f10c3e 0x69c02e847b0372 0x1f5407988ab14c6 0x40c138805d0642) (w 0x11e416a897c834f 0x6e648584ad0b0e 0xc9e289820f0f49 0x6a40d381b90411))))) (q (q (q (q (w 0x69e08180f300ba 0x1ef429e88f1064d 0xa344ee89c08353 0x138c0d441b98f72) (w 0x11bc07981030372 0x69e0d3805d04e2 0x180431f897f0c3d 0x2adc473823d05e2)) (q (w 0x1f5407988ab14c6 0x23c02e87d1082e 0x40c02e831d051a 0xdcc55b41a98642) (w 0x6a444c841906c2 0xc7414684e3011e 0x6a60d3810300ba 0x289a0dcc4410b41))) (q (q (w 0x2d94256890b08f2 0x71410780da84e3 0x128c57142f180ba 0x5a4253432784e2) (w 0x17407982f1064e 0xf5408181a90372 0x128c28b416980ba 0x27fc44c896285e3)) (q (w 0xbc44ee897d0832 0x6a413881690b0a 0x69c08180f300ba 0x144a079c05d0412) (w 0xab450c41038962 0x69e0dc851682d3 0x3cc0d4c8a500b9 0xc94191818881e7)))) (q (q (q (w 0x2bfc17d420981e6 0x17425681e701b6 0x3cc0c486870412 0x2a7406d42099036) (w 0x174104847b0a72 0x206c07981890d0e 0x1bda06dc05d07aa 0x36e06d86c90ace)) (q (w 0x3ce0cf81990749 0x24b20c4c1271455 0x243c4ee41999366 0xf5443987c8833f) (w 0xf1c146420980ba 0x2ef409386ce84e3 0x2624537841a85e3 0x17217dc4411026))) (q (q (w 0x17610980eb14c6 0x17410487a90fa1 0x84c0d487d50f92 0x67e047819e80bb) (w 0x17602e821301b5 0x178c4e987750d2d 0x2b4423d85ab033e 0xbec047805d0d92)) (q (w 0x2c1c11489b309ca 0x1ee45af89dc81b7 0x84206dc08f01b6 0x82627a81a980ba) (w 0x2bd461682138a42 0x340048acd132e 0x11ec0dc84e5001e 0x1efc25385170a1e)))))))) (q (q (q (q (q (q (q (w 0x13d410841b99026 0x20144cb852105f7 0x1ed45668af5185a 0x71c007800d0012) (w 0x110402e847b08de 0x84c4cb43278372 0x172c0e387b5100a 0x1e9457a8899185a)) (q (w 0x71c007800d0012 0x8e2109c1b90882 0x20c413d42398796 0x89c11c803309ea) (w 0x298c1ea878703f6 0x174271850d051a 0x452019cad7143e 0x4c413e423980d2))) (q (q (w 0x144c5318229047a 0x79c0ea805d0066 0x106444c801d0306 0x71425681b7143e) (w 0xce0dc83270426 0x1b4c36c87fd05f5 0x17400e8ad70066 0x71450f84191132)) (q (w 0xc9c2568213036e 0xa3416f893c8067 0xcc005853d09c6 0x12b410981c503ce) (w 0x22944b14033864e 0x106444c800512e2 0x12b40db81c5143e 0x295c19382130066)))) (q (q (q (w 0x78c367403381b6 0x17413c878700ba 0xc8418482510f0e 0x2baa098c033064a) (w 0x2adc3dc418383c6 0x4c601981310452 0x1740c1847b1451 0xc9419087870612)) (q (w 0x1ee2098c0330262 0xce019813114be 0x4c63e585430d69 0x28a2019ca570065) (w 0x220c4a8418388de 0x298c30186230266 0x2b442898229047a 0x1a5a099ca5b14ae))) (q (q (w 0x149410841b98c0a 0x1c040dc86b10427 0x1b2409984d717f6 0x36e019805d01b6) (w 0x188a099c4f90421 0xdec2cc41b98242 0x4641bc82f685f7 0xc9e19284ac8233)) (q (w 0x452194c4cf0a25 0x83c10a437980ce 0xdee2ab8210842b 0xc0a0fec32303f9) (w 0x8421d2c797111a 0x10f628d83cb8926 0x195222ac4970421 0xb7c17f446d9016))))) (q (q (q (q (w 0xe441ca859c88f3 0x129602e84068947 0x14da253c4950421 0x1942258c2590a3e) (w 0x3442e044cf822a 0x283c36644e5819e 0x140624981a889d7 0x140e36d81210c65)) (q (w 0x143639080fb0d7d 0x1152290c2c91135 0x16c0d4452380ba 0x150e1cb8a828a7b) (w 0x15165da83c3177d 0x17402d812d0039 0x316c21388c68aaf 0x1d3c23787bf01b6))) (q (q (w 0xc9417683050a02 0x1d5400e81c90eba 0x61c32986c10aae 0x194c0c38b1700b6) (w 0x1efc05b40db8d82 0x23b420c842715f6 0xc94360818717ba 0x14043a740b7896e)) (q (w 0x7406d8723016e 0x2de2ab875500b6 0x18c206dc5010039 0x20f43d6875d14c6) (w 0x1b040c3801d03ba 0x2de05b85f100ba 0x1c0400e84990a79 0x73a05bc6d9016e)))) (q (q (q (w 0x91413d41878a92 0x91629f8077030e 0x2eca29ec2470229 0x2dc5df86c1114a) (w 0x9160ef8244816f 0x1efa2abc2c716d9 0x1ac20c6cb65031a 0x15e600e857785a2)) (q (w 0x30e2a4853f0185 0x1dfa2cec0690035 0x228c18145a18192 0x16ce0c18b648b5f) (w 0xef22dbc397080d 0x1dc410845bb90fe 0x182417886488be3 0x13dc02d42f1977a))) (q (q (w 0x18c616e87d280b7 0x1a163ac81df0db9 0xc4e2df83130e5d 0x1cb2174c4f105d1) (w 0x147c3a5446788ce 0x14ac38c45bf8d76 0x3bc17d80808d23 0x1a84583865085f7)) (q (w 0x216c132822905f6 0x1a5c17d86548d2f 0xbec326469789e6 0x18fa34bc4f90d2e) (w 0xbee02e869705f6 0xdbe1c9841506dd 0x20bc1c9c3d70d9d 0x187c31f86ad00ba)))))) (q (q (q (q (q (w 0x2d1c06b469785f6 0x89c25e85108d4f 0x162c5508b9c8a23 0xc143cb85dc8d83) (w 0x45c0338ba900d2 0x145c289842709b2 0x16c11380b5003a 0x1b0c31e84f90d76)) (q (w 0x24ec18346ed89e6 0x77c00d80671752 0x88c288801d084e 0x1bb425e8b2d0d7e) (w 0x1b0c32e863d0a9a 0x103435c86af09e6 0x1aec02d84150d7a 0x305c541422389f2))) (q (q (w 0x14441eb86b68a23 0x13cc3618223047a 0xdb434b82fb0c3a 0x202435b422380ba) (w 0x144606b86a70612 0x8a4288879d0d7d 0x1b0c360869700ba 0xdb402d83ab09e6)) (q (w 0x144627c86bb003a 0x144427985170d85 0x13e435d82230852 0x10a621d89ae8447) (w 0x267406b8a0d0f71 0x10a649a84291422 0x1adc4f482b9182d 0x13cc361836d07ae)))) (q (q (q (w 0x18f45d4801a8573 0x77c35c86af0cba 0xe441ca84208a23 0x1adc4f481e30a62) (w 0x1a413085dd0656 0x151c2a6801b0d42 0x1abc279865d09ee 0x98635f81df0d72)) (q (w 0x1af45e682bf06dd 0x98400e436f88c6 0x10a435f863d06de 0xae421f899d06da) (w 0x1b0c4d484f90d76 0x98602d83ab09e6 0x1afc13085110039 0x187436182230852))) (q (q (w 0xdb42a6805d0d76 0xbec27984f900b6 0x61407242238d2e 0x8f44f280b5044e) (w 0xdb43d388db0c16 0x151c12581f109f2 0x13e4369825901f6 0x3940a08ae081cb)) (q (w 0x20bc39582fb0c4a 0x19341b6854101f6 0x13e45db874b09f2 0xc1c16e830481cb) (w 0x1a45be85e4830b 0x1ee458d874284c3 0xae614c89d70682 0x177a16ec2990d49))))) (q (q (q (q (w 0x1db42ef42fb8646 0x1ab429486d486df 0x10864528b968723 0x245441044298f42) (w 0x14c61e780ea8a23 0x150630e85290c59 0x187c31f811f0bbd 0xa2c14b411f826a)) (q (w 0x17960648b84852f 0xe6a312c4d70981 0x7a40ca439b8932 0x81624c8204832b) (w 0x101a02ac55f00a9 0x13dc16d45638ac6 0x92602e824885b7 0xec20d0c14f0341))) (q (q (w 0x1428843b189f2 0x4a609488568a23 0x1a8234bc55d10cd 0x53c07945658aca) (w 0xfe624a83f881e7 0x842282c5670a09 0x17413d45618ac2 0x15627e80548acf)) (q (w 0x12c2174c55d05d1 0x123434b44b18ab6 0x157602e88fc8ab7 0x2154c55f0551) (w 0x14a4357400181f6 0xb9c50f455f8dd2 0x1a8649183048d2f 0xc0a352c0e706f1)))) (q (q (q (w 0x231436144cd899a 0x1cd428f86b68d83 0x193427c86448ddb 0x13e407286ba8e03) (w 0x10944f382108e1b 0x3134108471789f2 0xeb626c83ac8e47 0x1cc631e88d70cad)) (q (w 0x190c37a80fb0d61 0x1d3e45f87268e7b 0x1bda22ec45d0db5 0x1cd2233c71908ce) (w 0x7942eb4755923e 0x796398863f0ca2 0x1bfa398cb010c91 0x1b123adc65100ee))) (q (q (w 0x1d76416861d04ca 0x1d86323851d0cad 0x179a3b6c2590a09 0x24fc1de477b83ba) (w 0x18fc3c381168eff 0xbfc03381050f2e 0x2d41c38341060e 0x117a3c8c6c9071a)) (q (w 0x161a22fc4570376 0x121c0d447a58642 0xa5c21789b28f67 0x122436942978876) (w 0xf3c5df47b58dae 0xe8c22d47c9976a 0x2ed44528bbe8747 0x1f464528bb48f97))))))) (q (q (q (q (q (w 0x1f4e35685250db1 0x13641f482e70cd9 0x1f2c28787df106a 0x267c347466d8f9e) (w 0x1f2c26c84db051a 0x1a3e3368441172e 0x12dc563871701e1 0x2cf420681a503d6)) (q (w 0x14fc44a899f11c2 0x16fc22084370a92 0x1f2c5cb866d0876 0x243414645498f9e) (w 0x1a3c3e785130a92 0x8643e145498f96 0x161411b845b0092 0x1e8426b8a6508de))) (q (q (w 0x152445287cb0a92 0x8545c08442846f 0x22943d08b7f02ce 0x235210ac7cb046e) (w 0x8dc10a87bd100e 0x1f2c26b88a50f42 0xacc4f942158a76 0xf5410a817106c2)) (q (w 0x8dc45287a114c6 0x17fa0b8c7cb09ae 0x1b2210ac6150a3e 0x237a29dc6d7061e) (w 0x134c3584549859a 0x121459a845a89a7 0x131422180a502ca 0x16ec1a283670a2a)))) (q (q (q (w 0x28bc41a8415051a 0x2f441c44165858e 0x25c42c383491172 0xb9c17189c108b6) (w 0xb1c517841502ca 0x2e5c3e782370f96 0x1a14471416582e2 0x147c31a86ed0dba)) (q (w 0x8dc3e78835003a 0xfbc589448582e2 0x1ab228ac4d30dda 0x20d430e8515026e) (w 0x8dc3768165090a 0x23520b2c1710f9e 0xfa41a283670566 0x20d411b8b970f96))) (q (q (w 0xace0b887cf0fbe 0x2b1c45c88c30a95 0x8844b8845b0692 0x4dc36e422188ca) (w 0xb8c11084d307de 0x1bb415982c305ce 0x1f2c41a87df0c6a 0x8dc5898b970f9e)) (q (w 0x1ab209bc1710a3e 0xc240d14221825e 0x19c1f781e30d62 0x239411e8af28567) (w 0x1f3c3e58117016a 0x1bb40b2882b0442 0x8841598171026e 0x1f3c29f86ed1056))))) (q (q (q (q (w 0x4dc11b8b13172e 0x1f7c3e7413782e2 0x287a09bc171026e 0x1afa0b2c4770386) (w 0x262422f4171861e 0x147c2fa41c3882a 0x4dc60142218bba 0x24007870a846f)) (q (w 0x8cc32a42b3801a 0x2ab407844858bf2 0xadc30b4515872e 0x14fe264863a856f) (w 0x16ee2cb823d0ca9 0x742eb819d10e9 0x16fe31f8067146e 0xd3416e8417098d))) (q (q (w 0x124c2df44c783f2 0xf5c09a45bf803a 0x19b602e895e8c77 0x18ee2eb863b003a) (w 0x1f7c1ea83d7189d 0x10042d34685803a 0xc8c3428bc1129e 0xf5c3ae863a8d0b)) (q (w 0x100451b863f07aa 0x4144e583028c77 0x9ae135846c8d1f 0x193c26385bf0c79) (w 0xfee1fd868e88db 0x2e2c45d804913ad 0x18fa1fdc63b07f6 0x18ee26485bf94fa)))) (q (q (q (w 0xfec38bc7df00fd 0x185c08e885a87f7 0xadc32b47d58c7e 0x2b0431f83d507ae) (w 0xade32883fb0e02 0x185c1ea82910cad 0x2682148c63f07ae 0x284421d86a7153e)) (q (w 0x1592148cac10522 0x123400e43fb823a 0x98a3f1c6510d4f 0x8f41c683890856) (w 0x30a41fd8263819a 0x194414a87e30352 0x99451c82911526 0x195c1eb86170c7e))) (q (w 0x22d431f429187aa 0xa5632a86570c2e 0xfee3fb85c700fd 0x8cc2fc801d087a) (w 0x195432b863f00ba 0xa4414a86531582 0x10ae3ef83d507ae 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312467073967462432332836463960078),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,18278953995427402691493735433433858082),(13,174242850776866923983668606799832529756174),(14,46),(24,1040445323644903559),(25,1139547611097325646),(33,262466865186225991416331493382),(36,1728715),(42,126452830773345),(45,16241320023),(46,129),(50,41875550224947326493763114630095437962),(54,113259361722383),(63,133605294268622),(64,562999986703556637),(66,8523382168583599734931),(69,554660008236503444125805297800),(71,1139547611097522389),(73,1012654900665982928595003195398),(77,2474736252199820223822533220450344),(80,1094502817254269082),(84,16443400371),(85,63475173277808086433841299),(87,6789217058629136621718),(89,64078972100324597892792456),(91,1982578),(97,20438908871767922594345081297543888927),(107,1121528813870252205),(108,1080949679992578107),(109,8188248171),(110,55617266144289887205113992),(114,623991301078203751611106811936),(116,123615100178952994481725446),(117,15033663521),(120,1753174),(121,20605305834445075151186452002658992134),(129,1121530458439647376),(130,123709286916303),(131,119855022612513),(132,83015275634702),(133,9187564043226314367183),(137,1080917242184941600),(138,17594266632206),(139,17594266599438),(140,272373105841875619952715841550),(142,10470228001),(143,10470162465),(146,648553532928286745),(148,576514084456095769),(150,576527830432489519),(152,981870482821472278),(153,576527829895536727),(154,85771571175457),(155,2039931),(162,576527830432210991),(165,80273610948643),(169,7932991714453065302047),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(178,9335174031210683383981),(180,7489927596308643373082),(181,194621209362531),(183,2089335797133173826439968242941962),(184,1080917242319331386),(185,1324114368224616454),(187,133604488110110),(189,9187514494831501312150),(190,128658297176175),(191,409860003764289550),(193,1139543212648177852),(194,113813212414094),(195,553969145600098318),(196,3210089288933306523673),(198,1139543212648169641),(202,1085494515131949201),(204,9187577559522016379086),(207,9335174030111239102689),(208,262473513392659557448776220682),(209,1058466322915647630),(210,11544125578),(211,1121528813937361065),(212,8188248174),(213,15704875151),(214,21270122686145945190439363693699784736),(216,132506251829281),(217,126458467934310),(218,116009685147786),(220,7600761162795520892959),(221,130304208887976),(224,62871780292669494613074056),(225,9187573052624927801524),(226,1139543210836074669),(227,124806650757288),(228,37782289463144991374442527),(232,549504033309073455),(240,508932599234945041),(241,70375254392864),(242,9298239956231529955358),(246,16107577488),(247,355820107844632593),(249,131957100691567),(250,1378164161628233746),(253,133052988022930),(254,123708950913169),(256,74961665921321318558793817),(257,9298240006267967594703),(258,355825057190502431),(259,174245343525705744317065010123671498981442),(260,67077927714919),(261,9150620973145621790817),(262,134706416214162),(264,70376932425838),(265,576525631207882811),(266,138548666654744),(267,127558852665479),(270,118211392749703),(272,138548129783824),(273,4612221996816663003168),(283,14630740088),(284,211686776753045521),(285,133605831172243),(288,144132232251121683),(290,304567404733485990960005644319),(292,1117019160418459712),(295,3948013091778883608607),(304,614082942625356764696279244815),(305,1121524415823798425),(307,85214298890254),(308,9335174031210683146397),(309,9298244504363526406174),(311,120410952917142),(312,16980336844),(313,914291202797912078),(315,4464648029931456340016),(323,64987437370481044064665735),(324,9187564043226247192749),(328,136904701648926),(330,1135043456009134110),(331,1121528814138876129),(336,1117015867252736089),(337,941318849084194848),(339,50033282474015),(340,20106906160968600185575230289299628061),(343,14430027929),(345,981883686357368955),(347,1094506665946832926),(348,8966203114341061484683),(349,12175328519691929477130),(359,1134992876326101023),(360,355810211233259546),(361,8634062630277010899082),(363,117657945956491),(365,576523981604741207),(366,1094501717474140307),(368,50032074285083),(372,67078330392679),(373,12148105354),(375,15100018716),(376,15033630753),(377,495439944778072078),(378,495439944778039310),(379,495439394686681102),(380,1135044011537334502),(381,1013424829015523344),(382,98416425255046),(390,554640663652155353976856240160),(393,1080987069696835665),(403,1085497266461343889),(404,9187577497389541851168),(405,123708950945937),(409,8855446075510126411918),(412,914291202865094670),(413,9003105606939157643476),(414,12470512453668838203410),(417,118211191423123),(431,1058460275534053515),(439,5312950549445173567510),(440,131955220668463),(441,134156727763129),(444,78617229123610),(445,563017031550378094),(446,531473140380483654),(447,531473140380483606),(448,531473140380385302),(449,531472590289027094),(453,76171477315286115515269330),(455,118211594018951),(456,15704481856),(457,10536878144),(461,360331405596942367),(463,9298244509318241714379),(464,43432857034778),(465,1062978718233239690),(466,986404880519405710),(468,138555177107571),(470,9187573050424696651975),(471,15436726383),(472,463919145969901590),(473,549489187821797402),(474,120410550648986),(476,1085481322938507406),(477,1085496716705276043),(480,355801964828868625),(485,576527830432440367),(490,2072801),(491,1843357),(497,16309199026),(498,9150666050923337351265),(501,85222285762590),(502,1121529913986040021),(503,62128917176352),(504,3579078210303484485654),(505,7674777843014065389655),(506,136354877857856),(507,481918149437284378),(508,18943588250980033960444703679491620898),(509,74962366974178202632511518),(510,69823399119559065517736070),(512,16309215379),(513,15032860705),(514,1053965471932342368),(515,576514084523606048),(520,118211795427475),(521,1085466478122246202),(523,15705358563),(524,16242229475),(525,16242262243),(526,7600761203478927884320),(527,16241352734),(528,15705268347),(532,1917051),(533,127008692969502),(535,2007244),(536,576523981403381807),(537,644073574545883183),(542,576529479699882031),(546,76171477306278366437572812),(550,486447590205251631),(551,37783101309053013278023727),(553,7859263322892843270280),(554,576527830432407599),(558,136354475212833),(559,1058470170803470504),(562,1094504467595583690),(563,579423646275164606026759143438),(564,355820106770759697),(565,1139544311555875029),(566,8966171580347039473694),(572,114363102503110),(574,1085484072388919469),(575,1058459725644046478),(576,98967590600871),(578,1116976274834137118),(589,8486466153640407277716),(592,70376462573671),(593,123314123386405015691821122),(594,53332220182560),(595,576527830432407631),(596,133606769811486),(597,8892393620597305114769),(599,8855419053355559501905),(600,68726725025851),(603,1085487920612253835),(604,616566985867709923645450575904),(607,133605831139541),(611,1094503366741581971),(614,1067469673812541582),(615,1080925485367771150),(616,6309281895559110844433),(617,138552290533454),(618,1085496717980852429),(623,8892393620597304860721),(624,129208119345182),(626,1080982118203474032),(628,9335169527061702738093),(629,119857237147681),(630,138555110105268),(637,136905372786869),(639,1058466322848465050),(640,67078129016879),(641,1116978477548183583),(642,309521886523392265654330720287),(643,139104530219189),(646,1080983764852793371),(648,114363102445707),(650,8966103982366392066137),(656,986402128183541899),(657,67078128984111),(662,123315008947227889232461882),(664,139103255093281),(669,1080977166776803392),(670,4538164778152212291598),(671,1103450636370714731),(672,128653330440220),(673,576527279267176480),(674,16242188411),(676,8966176086146227085451),(677,9298240006262598221958),(679,815239504021627030),(680,1094501167718375630),(681,9335174031206992150696),(683,1058470171944542347),(685,549505682576826415),(686,531483586009096223),(687,15704481859),(688,549505682912428097),(689,508960090113048608),(690,62126769537056),(691,35738154827808),(692,14351864145614343323654),(693,67707889111224370044723232),(694,14647012050793696149510),(695,113253992890390),(696,14942159955973048975366),(697,15089733908562725388294),(698,15089887040847405711394),(699,7600319792987393744922),(700,927773411223265306),(702,14094090326),(703,9298244500520806252700),(704,2434136767347830231678982132613144),(705,3186983),(706,139104933011640),(707,114363102224523),(708,131949650665584),(709,16712097973),(710,9150666047630171045977),(712,80273610948675),(713,391845605254864921),(714,1058470171206344843),(715,129200737411102),(716,17594266632214),(717,1121529913046376658),(718,174242850776866923983668606799832529756177),(719,1103452285839499324),(720,84122774093910),(721,80273610948709),(723,80273610948638),(724,124807925784691),(725,132505379643537),(726,1094498968963571890),(727,62871780481794833929068586),(728,131957100494959),(729,1139543212648005808),(730,1035908187906162790),(731,4722911471756710117408),(733,1058447627526266910),(734,133605092925590),(735,563017031415480349),(736,1080944184179867760),(737,702641815480746012),(738,68727597850684),(740,1116972981198831736),(741,1053922586415644778),(742,50032745603103),(743,563003285842886688),(744,1085491215723929633),(748,126458468688078),(749,409871000759697439),(754,84122774093854),(760,1080990362997047414),(765,684627416971264024),(766,1067467474789310662),(770,126457662529583),(780,463919145969926223),(781,133605830647955),(786,1139547611231699154),(792,129206643695786),(796,1094503917571096746),(797,1103450636370034717),(812,1058460275534569670),(813,36876185394244378199040026),(815,80273610948666),(817,80273610948672),(818,129758144512205),(820,563012083009462331),(821,7932820613957418115208),(822,292766964282294289),(824,981864992377716826),(826,127008023109782),(827,549504033108009025),(829,127008761307271),(831,7859033637662579933320),(833,517963990832963606),(834,8966131047950393155614),(835,1121528812259319953),(837,1058470171139219594),(839,123709286899854),(840,1008926171553595451),(843,1139547611231527100),(844,644062577617526809),(845,1117021364273741935),(846,1135020364049801231),(847,133605092409491),(848,7674777888639838052374),(849,123615100291544634567647238),(850,85221747982367),(851,925807),(852,1135035762783256687),(853,563016478237302816),(857,1117015867252219962),(864,9150125510109488717838),(886,138553498493024),(889,1117010369157455950),(896,126458199466014),(899,1117012568717582426),(901,981864992377716859),(902,76170813119897918897840160),(903,563014832325771329),(906,133605361377427),(907,133605764030670),(913,569518309841682744802401443872),(920,1008919572671488015),(926,119860592492571),(929,1085484072322023622),(931,9335169526511208882381),(935,9298140866040249442318),(938,76170591209447962200899616),(941,1080977167783157775),(942,138548934615101),(944,138553095839774),(945,9664602161),(946,117269494144196338226946082),(947,508960089509019718),(948,131956832059503),(949,113813010628689),(950,309521886523392265654263611423),(951,4464634545523806445655),(952,16108011631),(953,4058499894839557218321),(954,4722659247634904252433),(955,38690090632493787752112145),(956,14430150803),(957,8043428983966091583535),(958,9150566911255912128534),(959,8929210537655118545042),(960,94017909022854),(961,1121529914053189863),(962,1008859099196284955),(963,15033565217),(964,1035947767907999771),(965,1139544310817661106),(966,8855473062466563088465),(967,1080943081916342302),(968,8966086004806689341504),(969,9150666051479267893455),(970,118211460325511),(971,116562259992721),(972,116562125742219),(973,68725986951200),(974,508942495779250208),(975,576523981604839483),(976,15705260155),(977,126458199482487),(978,1085491219147350155),(979,136354878636151),(980,409860003831472142),(981,3579078213603831308302),(982,4722659249284238778385),(983,481917598943272974),(984,4058765607767663427598),(985,67078129066091),(986,131956831281216),(987,76171477324290562433663110),(988,132505379938511),(989,8929282597998270988423),(990,139104596893867),(991,1139543212648366288),(992,1139543212648120490),(993,1139547611231568050),(994,132506252337312),(995,963850593868234838),(996,16241631355),(997,1982587),(998,1139543210634641553),(999,16913219707),(1000,16242139259),(1001,16241352768),(1002,702645113142575134),(1003,1134987379708313724),(1004,1008886590141939808),(1005,4612230989720387518496),(1006,1040449725382910154),(1007,1843419),(1008,1013426478417297472),(1010,68727396507755),(1011,544988887132012576),(1012,1135043459901522039),(1013,16980336852),(1014,508933149326360590),(1015,1117015867252465760),(1016,122105197422654854925770786),(1018,136353804116026),(1019,136353804115998),(1020,131955220668446),(1023,1139543212446843085),(1024,136355683164224),(1025,133055269232704),(1026,1139547611231699122),(1027,1094504467595583658),(1030,576523981604872279),(1032,63228026216474),(1033,139104933011688),(1034,53332220059677),(1035,136905573703833),(1036,8043483010116975058958),(1039,576529479699906619),(1040,936862535235272838),(1041,126457662529600),(1042,76473745663672971553325268),(1043,126457662529566),(1044,1139539912234213546),(1045,16912441374),(1047,38689205305893832049819679),(1050,1794205),(1051,113257147269167),(1052,13825335360),(1053,38690127670121315522838554),(1054,4611978784841914384401),(1055,71335294236765365886902286),(1056,292759816382890001),(1057,61357486846451205206925359),(1059,14430101639),(1061,133056343752823),(1062,126454307012635),(1063,16108044399),(1064,1121529913046425813),(1065,128657893744736),(1066,62871485144761566481203340),(1068,1040445877024571527),(1069,562985691307573277),(1070,4501487472134567878682),(1071,4612167936026263920666),(1072,1135043456009175090),(1073,101716705247376),(1074,436899197540114461),(1075,576527830633791591),(1076,576529479028400157),(1077,4058765613814977445902),(1078,14430150806),(1079,1117019165250478158),(1080,1135043453391888414),(1081,5301854223),(1083,129207784521866),(1084,4722929496602458939421),(1085,936862532081139847),(1086,8486466158039661658246),(1088,8043428960324376846358),(1090,72846488431799445993488416),(1091,517972787932512298),(1092,136355146301483),(1093,14630740032),(1095,129207784136843),(1096,1040455773166624934),(1097,1058466322848465038),(1098,16174915760),(1099,129207784038539),(1100,1139543212648317098),(1101,986402131404865678),(1102,1058470171944542378),(1103,4722659249284775673885),(1105,644075223075119146),(1106,2072795),(1107,481918149437308975),(1108,126458938450126),(1110,680096872194629658),(1111,1058466323049865370),(1112,131951059542065),(1113,131951059410991),(1115,14430077078),(1116,1094495120404332698),(1117,1040449725315760270),(1118,114363102093451),(1120,702630265642000443),(1121,118211594117267),(1122,265729972281516046),(1123,1117025214578606288),(1124,968389382498336903),(1125,265729422391386126),(1126,1085491219147604166),(1128,58828167438379),(1129,1135044011537268948),(1130,136905574187238),(1132,7932595391639884849166),(1133,3357699267020460384281),(1134,4058747614811778531342),(1136,1085496717980950733),(1138,133605361377430),(1139,16309305557),(1140,133605831172309),(1142,1058466322915647686),(1143,950324398400258070),(1145,123159127375905),(1146,123159932780577),(1147,391830761847865369),(1148,73446855664506345412321311),(1149,563014831990120539),(1151,1085496716772851885),(1152,1135039612953886928),(1153,123314123386405014953541657),(1154,563012083009732682),(1155,409845160357371918),(1157,1121528813870252208),(1159,132506252378321),(1160,481935193209561117),(1162,936862535235281035),(1163,128657893843040),(1164,85214298890262),(1165,1040449725517127830),(1166,563003285842771994),(1167,562985691509030944),(1168,38690090871215907842564121),(1169,78617229123606),(1170,8966180598543021719758),(1171,1139539913509396685),(1172,1139539913509298381),(1174,126458267320526),(1175,16711778488),(1176,436896994691334169),(1177,14430126259),(1178,132506655146153),(1179,8596714223584733315142),(1180,1139543210903052318),(1187,1121529912308179154),(1188,544997684231815238),(1189,1121528813870399654),(1191,968388282986668167),(1193,123708950970525),(1194,576529479699906651),(1195,36876296263881447094837295),(1196,1085491219147604103),(1198,123708950970513),(1200,1085497266528428203),(1202,14430027799),(1203,562999985160208413),(1204,14430126215),(1205,129207784546474),(1206,136905574121625),(1208,114363102478471),(1209,563014832191553595),(1211,16712106137),(1212,508960090113040416),(1213,355810211233259542),(1216,113260167282715),(1217,1941716),(1218,131951865233435),(1219,127008761127081),(1220,136904701657257),(1223,129206845038795),(1226,113253993013263),(1228,133605831139475),(1229,4612231017210325770269),(1230,98967590600762),(1231,132506923409581),(1232,98967590600734),(1233,98967590600768),(1236,136905506963637),(1237,950316152130297935),(1239,1044962122311319758),(1240,3357573159633824243729),(1241,136905574195431),(1242,4612194960923368488992),(1243,9298276039463033012434),(1245,136905506906325),(1249,8671005666267205632207),(1250,1094503917571063974),(1251,72845455256526777952116878),(1256,50032745603101),(1259,127008023134415),(1260,85768417058849),(1261,1035945575864393792),(1262,1121528814205984976),(1263,544971293066526745),(1264,1094503917638443174),(1266,409860003831472150),(1267,9298194954321861992519),(1268,576514084724998176),(1269,436866758121570326),(1270,119861130453138),(1271,128657893703713),(1272,549492486960726042),(1273,1139547611030405333),(1274,133605831123122),(1276,67707889606629674098884639),(1277,981897972759781408),(1278,1139547611030405324),(1280,8634058125577939419334),(1281,1085481873164558512),(1282,648571678091763770),(1283,544988885588344857),(1284,1139543212648366256),(1285,1012661248707141040763291418634),(1286,1121529914053157077),(1288,1121529914053157045),(1289,12507189738243388162054),(1290,9298172442926768193692),(1291,1117010364996706320),(1292,4501523517975896342554),(1293,391848903789723673),(1294,9298280541963685781712),(1296,576514084724932640),(1297,136905305669845),(1301,3210089279036695240729),(1302,1008923428546789520),(1304,963872035351486494),(1305,76473450479738995181469900),(1307,932325396946477086),(1308,15100502046),(1309,74962367019223544285446278),(1312,75264524651112766155096154),(1313,481935193277063238),(1315,4353895520541424107599),(1316,2068998919981883390543564107759622),(1317,134705611301043),(1318,15704481822),(1319,1121528814205984944),(1321,4501275802401184669725),(1323,16980582581),(1325,16712081577),(1326,1139543211574436047),(1328,1139547611097038878),(1329,2072733),(1330,1139544862318485692),(1331,7600707137191037755434),(1337,9039994594235728453839),(1339,126450683093025),(1340,53332220059680),(1341,10470252679),(1343,1058466322848104590),(1344,127008022642823),(1345,70375254458400),(1346,761196308224721041),(1348,515045623493308057539496787994),(1349,15503908999),(1350,657601420891791393),(1351,3579060181061500878873),(1352,1139543212648317100),(1353,1135044011537342695),(1355,139102918279196),(1356,136905372786914),(1357,139104932921525),(1360,16711999657),(1361,1116991675178483832),(1362,8671005660219421343883),(1363,1135041812513841332),(1365,1099011914909573335),(1368,103912238358635),(1369,9150548929847785488503),(1370,4464630029828476837910),(1371,139104932765880),(1372,118207633670168),(1376,133606165790750),(1377,127001244287006),(1378,136904432885932),(1380,72846488431801645016768544),(1383,4612231007314721300512),(1384,927840490828922958),(1385,136905372401833),(1386,139104932692152),(1387,128658296397871),(1388,981870484633411611),(1390,128656685785152),(1391,481918149437243418),(1395,15704481907),(1396,72845418363038630533013646),(1397,1008905284121591904),(1398,85768014356507),(1401,117657945194519),(1403,3947868970543292342289),(1404,3579078210304491118609),(1405,1085495067438088337),(1406,968389380619190406),(1409,41875225666782005104206695762565955729),(1411,136905372786872),(1412,136355683942519),(1413,128656685785135),(1415,4612194984015730008111),(1416,463918595744325646),(1417,138554572234864),(1419,644064778452729887),(1422,1058466322915647503),(1423,833228057832972320),(1424,1040445877024596103),(1425,1058466322915647623),(1426,8966131047950527881366),(1427,117570471193471488694116358),(1429,8892389113150192607367),(1431,562985691509096480),(1432,1085497267669303441),(1433,8486488679886760837327),(1435,3947895998188370518033),(1436,1085494517749383337),(1437,1085496716705767594),(1439,123705796829329),(1440,15101198369),(1441,1117025762320244814),(1442,8966135553199758000274),(1445,123709286514833),(1446,508942495779258400),(1447,139104933011625),(1450,4612194960923368480800),(1451,833234654902837280),(1453,132506251952273),(1457,122406174417886809864421391),(1458,1139543212648169648),(1459,1139545412208533739),(1460,508942496047685664),(1461,131956026073200),(1463,129207784661199),(1464,563016481592844347),(1468,132505379938449),(1469,136905506906316),(1472,1139544312159985845),(1473,702640713217089569),(1475,136905506594969),(1477,136354877857822),(1478,7859141725703172726934),(1479,623996737628375285744263356448),(1480,8255332416),(1481,98967926169768),(1483,16913350779),(1484,128656685883470),(1485,136355146326136),(1486,8966099522201434030248),(1487,15704498299),(1489,1080992560945946667),(1490,9297717509535146704910),(1491,1135026961186553870),(1492,113253590360079),(1493,1013428127685329041),(1494,1053968764628787306),(1495,119857236893723),(1496,14630739998),(1498,16913416315),(1499,1035947775424913498),(1503,16242131067),(1504,1058460275534078091),(1505,119856968982552),(1506,981883686357368922),(1508,9150512885652569923662),(1509,1116976276981882938),(1510,1094503917571096749),(1515,8486186877131357364311),(1516,1117010365802012700),(1517,1117024663345487984),(1520,74962034441838634165821466),(1521,1135026961186545691),(1523,136354877857850),(1525,124808999395466),(1526,128658296397888),(1527,136355684073591),(1528,1116971880411979792),(1531,1117024656970113136),(1532,1080990362393010288),(1533,1089997567486255182),(1536,119860592861262),(1539,9298276004273962549279),(1544,117655731068958),(1546,1080990368768385136),(1547,963853889651286074),(1549,128103306305670),(1550,1013423726149181585),(1551,123705595469969),(1552,4722659249833927499793),(1555,119856432111632),(1557,563016481592795165),(1559,1094498966211584147),(1560,1135035756541607994),(1562,1135035764393869423),(1564,8486150853280932290575),(1565,9298167937122211668057),(1566,128658296397882),(1567,8633724803119682150415),(1569,8671005660219421368459),(1571,7933045751050718674975),(1576,14698602643),(1581,9335169527061703123170),(1584,9335169526511208923343),(1588,1139543212648317117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36a2e3c4930039 0xa543298ac107f6 0xf541eb8a390522 0x195c21587d50fbe) (w 0xdea148c3d707aa 0xa5632884a9056e 0x185a1bdc1d10039 0x195c51c83d70b7e)) (q (w 0xfee32983d510e2 0x99402e859f0ca5 0x195c1eb86170c7e 0x474194442b87aa) (w 0x1741fd842b12ee 0xf5c30b863f04ca 0x22a2132c3d50cae 0x209c10843298f8a))) (q (q (w 0x72215c7c507f7 0x167e32684a9892e 0x16ec03f8685028d 0x28e43ef81a90e02) (w 0x16ee132829107ae 0x1104146899f1341 0x144c28b84d909b6 0x994148859f0b76)) (q (w 0x1fc236868e89b7 0x105c473863b0676 0x195c51c87df09b6 0xa441eb861707aa) (w 0x28e4215433b84ca 0x99425983d504d6 0xa4419d83290e02 0x9ac51c83fa8653)))) (q (q (q (w 0x2e2c13284b307aa 0xcee3e282910652 0x185c32b88690c79 0x994259826b07ae) (w 0xa4419488c708c2 0xa5419d840907aa 0xf5451c865704ca 0x9ae56b801c84cb)) (q (w 0x6a2148c05d05b5 0x2bb430e42958916 0x3be56c86b501de 0xca631182570d91) (w 0x179a19dc28f0735 0x154a1fdc6cd0256 0x28ac3004409969e 0x484317442b8d92))) (q (q (w 0x4641d9446d8ca2 0x46603b85270562 0x6fe0df808903d9 0x136e32a839d0bf1) (w 0xff63ca83fd0fb9 0x242a293c8b900fd 0x1ee22cfca4f05ca 0x1a446245bb9376)) (q (w 0x1b3c3d686b68b7f 0x105430d463b8c52 0x1a3e09582388d0b 0x1e561a08afd13e9) (w 0x1f5606380cb0cc5 0x187c36689070c7d 0x102c1eb83bf0236 0x19c22d8471051a))))) (q (q (q (q (w 0x25823eec3210606 0x33c1a181a508e2 0x25643ee87a502ae 0x6340f543438642) (w 0xe5c1bf418d96ca 0x17409986d283d7 0x13e429141338d96 0x222c00e86d30d96)) (q (w 0x1e960138029138a 0x18fa3eec4a90da5 0xfd410847e386f2 0x941c687a48fe7) (w 0xc240f147a58052 0x1743ef86cf11da 0xe3a3fdc7a50052 0x128c523438f8692))) (q (q (w 0xc2c58847fd89f2 0x1b4435686a30ffa 0xef2351c6610d8e 0x39c351833504e6) (w 0x18fc00980670fc6 0x1b2436986cb0fba 0x27143d2838f13b6 0x9ce3fd80270052)) (q (w 0xf14351c8c50c3d 0x19c13986cf0d5a 0x472139c7a50c7e 0x46c1df83c50166) (w 0x1ab428f8132877f 0xefc07583cf0dba 0x1f743d2838f04e6 0x9c00f8029138a)))) (q (q (q (w 0x84200fc007004a 0x7424b8249026e 0x7c02e83c50d9e 0x3aa014c4f90846) (w 0x18fc46281338fbe 0xa403386ad0c3e 0x225c11d86628053 0x7c01486d3082a)) (q (w 0xbc41e2811c8053 0x2d402887d5022e 0x18fc03388e51172 0x2392139c0290d96) (w 0x9cc0268663013e 0xa601486cb003e 0x46c1788b3f0239 0x18fc0bf86ac84e7))) (q (q (w 0xa43668067016a 0xe3e02e87f282ff 0x198c1a6817f0711 0x1f04459417f803e) (w 0xefe028804f00f2 0x252436d8a231305 0xd0c36b8791051e 0x8e21a1c2ed0da6)) (q (w 0x7401486cd05c2 0x10341a187870bbe 0x1e04028889708b6 0xd0e31f801f00fa) (w 0x5fe1a1807902fd 0xd0e23786651465 0xffc02e878703c5 0x17bc09586508ccb)))))) (q (q (q (q (q (w 0xf5c08f47818dae 0x60c3df47918f0e 0x1742db86da8f4b 0xa8e1cb82a28b6f) (w 0x1ab400e876315ed 0x5e44e286d50bbe 0x85c21d86d7053a 0x13cc36d84f90da6)) (q (w 0x1ab4421801c8ec7 0x5e421a840d060e 0x1d8c3e0c07b053a 0xa744e286d50c7e) (w 0x200c27c86d302f2 0x198c365854d0a8e 0x1f561c882108ec7 0x1f7636a83910795))) (q (q (w 0xaf436a855d0d99 0x1e5c4b8828d057e 0x1f722aec01d0c7e 0x1fce00e87e380ba) (w 0x29fc3fdc83514f5 0x18fc49886008ffb 0xd409f867e9013 0xcac36788090192)) (q (w 0x18fc35686cd01f6 0xc1c24d86009013 0x8644e882ad0b26 0xd841b38415098a) (w 0x18fc36588e706d2 0x47446d449b8d5a 0x126c30f45938c02 0x1fcc3fe86cd1012)))) (q (q (q (w 0x126e03d86cb0aba 0xb6a2aec5930c7d 0x157401886d3092e 0x1b4a16dc05d0d9a) (w 0x124c3e0819d110e 0x29fc3bf86d5055a 0x1ec3658a7b05b6 0x1f4c36c801d0d5a)) (q (w 0xf2c36a42db8936 0x1b2c02e88090f76 0x126c3e9801d00f6 0x67444342db85b6) (w 0x1b4c15682bf0daa 0x1e5c42c8971051a 0x7424d86d905b6 0x1d8c331807b0d5a))) (q (q (w 0xf2e07d83b285b7 0xb1c36682ad066e 0x1743e982108937 0x1f522aec01d092e) (w 0xf4c4e1459380ba 0x1b343d48787023e 0x177c03486ad058e 0x7424b85930c7e)) (q (w 0xfb436d47c18846 0x1ff436b888b0ab6 0x7c21189c312b2 0x1ea43fe86cc8ab7) (w 0x7c3e0855b0f0e 0x1ab424b855d0b26 0x18fc2ef801d00d2 0x1b34073877e803f))))) (q (q (q (q (w 0x1a43c887a9022a 0x156e31f85df003a 0x1ab22aec3970fcd 0x5e421a84150ab6) (w 0xb6c00f86d3053a 0x1f4c24d86630ec6 0x1ab436584150db2 0xa740bc84350c7e)) (q (w 0x1d8c16d801f0da6 0x17400e87dd0cc6 0x140436a401f8ec6 0x126e0ee859c85b7) (w 0x194c3898a1b0c21 0x16761cb837c8ab7 0x191a308c49711f5 0x1a432843fb87f6))) (q (q (w 0x49c32a46538bde 0x1742f846cb8c26 0x1b6602e812c8be3 0x1b64328812f0e5d) (w 0x1d8e16f89708e27 0x1d8a3e0c4f90351 0x8f4497876385c6 0x144c1b5828c8fa7)) (q (w 0x1d2a1b5c18501c6 0x1f7635d87d596aa 0x1f9e0788c1509f2 0x1adc3978b550e69) (w 0xe0405d863c8fe7 0x7443974381851e 0x202e09b81a89013 0x85a2f8c1370be1)))) (q (q (q (w 0xe04182480f8876 0xe0602e84070612 0x158e2b1830910b1 0x13e435d880f0d7e) (w 0x18f408b80670702 0x17fc35b8c1715e6 0x1f9a1c0c7d301e2 0x7c24e85630b0a)) (q (w 0x7402d8005000e 0x183a2b1c0f10732 0x1f9e328872f151e 0x2dea40dcb550be9) (w 0x1fec27f481d8ec6 0x19ec40e841b053a 0x145f58a808ff7 0x78c39a481d8cf6))) (q (q (w 0x1740ef8381123e 0x740028007003e 0xe0640e87d305e2 0x1f9e328850d0fcd) (w 0x3c42c282f10702 0x203c3fd881d0fa6 0xe041148b4c8703 0x7c0ef87d305e2)) (q (w 0x207400e8005000e 0x9425e82268703 0x19ec0bc88590a26 0x7c1c08309163e) (w 0xbc400e8005000e 0x19421c0c81d0fa6 0xe04397860f0252 0x2074078805d0fa6))))))) (q (q (q (q (q (q (w 0x1d8c5004381901e 0x7b41e98064897b 0xf4416a83070356 0x12f419181050636) (w 0x27141c0858b0012 0x85c21f829d02f2 0x19640787fb000a 0x19442f7850d0471)) (q (w 0x6ae09b801d025a 0x740d5812d0f01 0x16c09b805d0646 0x1fec40e80f100ca) (w 0x1f9c07841ab901e 0x1f4c178801d025a 0x4dc02e81ab025b 0x2074078806500b6))) (q (q (w 0x4b20d5c80f0ff6 0x4dc03280f100b6 0x17440787fb103a 0xf5c1b38102825b) (w 0x1964590828d0816 0x19420d81ab025a 0xdaa032c29d0cf6 0x89c013802f0042)) (q (w 0xf9a010c23d0192 0x25c4205814105be 0x834312859b020a 0x144c0108a4b0152) (w 0x860328007047a 0x1c3400e805d0e45 0x46c16f83e70656 0x41407881370816)))) (q (q (q (w 0x135c082897100ca 0x1241b9402789b2 0x19446a851312b2 0xab44b84027804e) (w 0x8e42e983231432 0x3ec2ad88f7003a 0x14003801f026e 0xf5c077402f81e2)) (q (w 0x202a054c5990093 0x40e01380651096 0x194326802f0e39 0x40a013c021004e) (w 0x9e00e8027092e 0x9c57980a90c79 0x254c08e40278042 0x211c01080270236))) (q (q (w 0x1a42fa40218fbe 0xbe0328b32804f 0x16a054c02510f5 0x3c4017880b10a2) (w 0x25c41638ad7082e 0x1852017c01d00ca 0x16e393865711b6 0x3c2081c1c90e39)) (q (w 0x40c326412d8e1a 0xce17680328207 0x17fc35b81290c79 0x40a094c02100ba) (w 0x4b4094805b08aa 0x74178802f0066 0x7c07887d3026e 0x19402e8007000a))))) (q (q (q (q (w 0x174a017c8470042 0xc3420383990eea 0xbc192830900ba 0x3c40028007003e) (w 0x211c3e982f1003a 0x1154305405b8042 0x1caa094c0f10732 0x1364425812908aa)) (q (w 0x4a609b805d0a26 0x4dc39584f908a9 0x16c1148129080e 0x1f4c00e82f10f72) (w 0xbc184884701e2 0xbe010806500ba 0x211c07887d317ad 0x1e3402e840700ca))) (q (q (w 0x3c202dc065005e 0x17c402d84f9108e 0x305202dc065005e 0x19401785f10f3a) (w 0x182a094c8470452 0x305407884f90ac6 0x19442387d30be2 0x16c094807b005e)) (q (w 0x1c2427c85f080b7 0x8402d872b108e 0xbe032802f003a 0x140178847003d) (w 0x1f4c178402f800e 0x372010c021005e 0x19fc3cb402f846a 0x2202dc0610112)))) (q (q (q (w 0x3ac017805b150a 0x46c3c3807b006a 0x91c11c40098192 0x61a032c18700b7) (w 0x37632486b70a7a 0x4a6541853d0d65 0x174094878f0cc9 0x7403388b101ba)) (q (w 0x1b0c02d865481bb 0xe5c53c405b8be6 0x1ada02dc18700b6 0x19632485e900ca) (w 0x4a615f82bd0f41 0x1e1c52e81e30dd9 0xb1c4b88309064a 0xe8a0d5c05d1656))) (q (q (w 0x25c43e7818308de 0x3ba0f6c1ab000a 0x1e1c613823907b6 0x231c1468321064a) (w 0x11bc00e8bb10042 0x6ac0f681290f9e 0x140d2820d900e 0x6ac3e7846f177e)) (q (w 0x13743de820c853b 0x1f3c2378bbf051a 0xa740d581ed0252 0x4ac02d80648357) (w 0x6ae0d5842880cb 0x1ada0f6c0d11191 0x85c0d9420d8d22 0x6ac5b584370872)))))) (q (q (q (q (q (w 0x2417841b3846e 0x8dc2ae820c8013 0x229414ec00901e2 0xc361ea8309108e) (w 0x2c8c1ea88470539 0x38a14ec429061a 0x743ce822906d2 0xc6c4908bc28637)) (q (w 0x3c40118397051a 0x309c03d894f060a 0xf54004820d0632 0x2a44b88129053a) (w 0x6ac5b5854700ba 0x2c8c0d9888b046e 0x192011c429061a 0x22c4415801d0fbe))) (q (q (w 0x1f3c033807b0442 0x211c00f80f10ffa 0x1c00280230f9e 0x8e21481ab0042) (w 0x131445282eb09d9 0x1f2c0fc8137069e 0x2f34094828c80cb 0xf5410641298852)) (q (w 0x137409481ab80aa 0x8dc3e781a50f7a 0x55c3e5802300ca 0x22742e540658046) (w 0x1c2c0ad865f0a52 0x116c29c87b68253 0x8ec16384c5082a 0x7e42148137069e)))) (q (q (q (w 0x6ce01180650252 0x1f3c11b80230355 0x10a4175c415053b 0x14e422c430d8366) (w 0x6cc3e7830d0986 0x19409481f90852 0x61a032c7cb0046 0xefc237813501ba)) (q (w 0x19c09b83cf0786 0x13c22d801d00f2 0x1d7413d40dd8592 0x4ac02d86ed078a) (w 0x374415822103ba 0xa400e88e501e2 0x4dc02e806700f2 0x29fc1378aa480b7))) (q (q (w 0x10842ab841500b6 0x2f0a02dc7d100ca 0xdf40c9839d01c6 0xd940ba898713c2) (w 0x13040788aa5066a 0x133414784dd08d6 0x225c22b845f060e 0x1f3c11b85470a0e)) (q (w 0x16c3d082cb177e 0x1e845df82eb00ca 0x23bc260405b80b6 0x22441478b6701e2) (w 0x2e041598175138a 0x16c05a8547082a 0x1f3c3d08477177e 0x1f3c11b80230356))))) (q (q (q (q (w 0xb2c2c3845a80cb 0x1c2c17e8c2e81bb 0xa7420a84650596 0x8c5df87a100ca) (w 0x27c457406580b6 0x56c43b40e38146 0x19407182c70046 0x2104415402380b6)) (q (w 0x2a9400e82210052 0x4a62ab84151886 0x39c3ef89eb0dd9 0x22e42a4882b023a) (w 0x2d44528129019a 0x8c03282c700b6 0xa6402684fe8047 0x1f4202dc2c71176))) (q (q (w 0x8e21480650046 0x47c08d8bab0815 0x474066806581d6 0xc8c5a080ea8253) (w 0x64e0758175823e 0x1620d5c1210b85 0x22f4160805f0b0e 0x6ac331405980f2)) (q (w 0x6ae4aa84ea80bf 0xdb402e8bd90421 0x3ac1ea82cf0a3a 0x25dc317848b0c2e) (w 0x257450a862306ce 0x4d408e83d50236 0x4d607585d109d6 0x247c0f1849f0961)))) (q (q (q (w 0x167c506828c8367 0x12040e3894a8443 0x9ee14c83fc84df 0xd044a3429d80fe) (w 0x692175c28d0567 0xc7459d82bf11fe 0x69e22081a6834b 0x1f5c2e08b550cc5)) (q (w 0x7de0fb8b44861b 0x2c1a18dc5591441 0xd9648580d710c6 0x9f209dc13b0eed) (w 0x2641d9427d80ba 0xef21b5c0f70b32 0x8e2133c2670672 0x13a219cc3b501ce))) (q (q (w 0x2b7a0c6c18d038a 0xdd417a41c584b2 0x240a17ac979061e 0x33c33140938126) (w 0x1234349437381a2 0xe0612c885c86fb 0x51a1ccc4a70c05 0xf5c17384450776)) (q (w 0x1f1420085fb118e 0x2da1cec321108e 0x964309839d0b8a 0xe642ff86150c02) (w 0x182c30984f10aaa 0x180210ac615042a 0x144c114811b10b6 0x51a1ccc7c506ce)))))))) (q (q (q (q (q (q (q (w 0x15fc16f8303010e 0xf5c2fb8399051a 0x22a43e283210fbe 0x9ea0a3c615042a) (w 0x266c30042158642 0xa7405b8a930c26 0xf5c3ef85f70c0e 0x17fa13dc1470c2a)) (q (w 0xf4c2fb85c504be 0x2dc13d890f0c26 0x97e0a38a930c2a 0x18343ef8a430c0d) (w 0x105425f429d8c06 0xd041c3828f053a 0x9ec184890f04be 0x51e1ea8147042a))) (q (q (w 0x159212fc3d70239 0x95c2b2427b84b2 0x97c1eb85f7053b 0x17fc30081470c1e) (w 0x1ac46c83c0828f 0xcc6171833080d7 0x2da1c3c9c5016d 0x18c42a43998d2e)) (q (w 0x2da18fc31f030a 0x23e405b439d8b5a 0xed608a86428767 0xc0a1dfc0691195) (w 0x249405b43c18642 0xf4e3e180b687a3 0x47a1edc69f016d 0x4a440143e792ba)))) (q (q (q (w 0x13645a543fd8966 0x3c4279850312ee 0x47c31f811b0252 0x1c5a203c0eb023a) (w 0x101c05b442192ba 0x5d436443fd87fa 0x1b720bac0eb0916 0x17407583d5103e)) (q (w 0x5d45ad86d6880f 0x3ac08f811b080e 0x4d407843fd87fa 0x3ac08f81210842) (w 0x3ac15b87df0236 0x35c508826e826b 0x47c0d880ea880f 0xff61fe86ac8843))) (q (q (w 0xb3a09ac421026a 0x1f7c0ba81ab8356 0x3ac09a86d707aa 0x122c0d5417580ba) (w 0x11b431183d50fbe 0x257409a81750242 0x17408d80eb023e 0x1f7c3b0821082eb)) (q (w 0x257409a87f907aa 0x17408d80eb023e 0x6e4364413582ea 0x6ae02e895482eb) (w 0x3ac08f81b10269 0x1bd40e486b0826b 0x6e616881b18e0a 0x8462eb81270ba5))))) (q (q (q (q (w 0x84409c812b0bf1 0x84624c801c8273 0x17d2210c7970605 0x17410944298fca) (w 0x10e620a89a88427 0x2da0a2c05d0289 0x12cc0fd43498692 0x111626180b683f7)) (q (w 0x2da22ac4c5016d 0x12cc20d4415882a 0x116625d80b68837 0x2a0a1aac4b306a9) (w 0x135c05b448180ba 0x129e02e850a893f 0x2da258c05d0a11 0xd1405b43418682))) (q (q (w 0xd1e1a380b6868b 0xd5a1a9c4b306a5 0xd3c05b43578966 0xd361a680b6869f) (w 0x14ca25dc05d0a6d 0x1740f144bd80ba 0x130602e853483c7 0x2da261c4d9016d)) (q (w 0x17413c41f983f2 0x1316259880284f3 0x2da26bc4b31001 0x12cc20c44d99172) (w 0x137625988d28833 0x2da274c8e9016d 0xe2c05b44ed936e 0x13fe50680b68717)))) (q (q (q (w 0x21e2235c46b016d 0x239c05b450380ba 0x142e4fa80b68a13 0x2da28ec4b31525) (w 0x119405b45338f06 0x81e02e820688cb 0x2da200c401016d 0x1743cf45358b16)) (q (w 0x14e602e89e88a6f 0x128229ec05d0f59 0x201405b44a180ba 0x155602e880c8a93) (w 0x2da2accaab016d 0x28405b44bf897e 0x156e47280b68143 0x2da2b1c585016d))) (q (q (w 0x141c05b457f9702 0x16164d480b68a0f 0x2da2c5cb45016d 0x17421845ad8c72) (w 0x5de0bb80b68863 0x20ea2e1c05d105d 0x17461045d180ba 0x17c62598b088ba7)) (q (w 0x2da305c4b31095 0x1744334625979a 0x19962598bee8c73 0x2d0a33fc4b317f5) (w 0x12cc5da46918966 0x1a7e2598a728d2f 0xf921f6c3ed016d 0x266405b43e580ba)))))) (q (q (q (q (q (w 0x8ee11d80b68e13 0x316a385c78b016d 0x28ec05b470d8966 0x1d8659280b68e47) (w 0x1eea20fc4b3083d 0x17410547638966 0x1c5638a80b68417 0x2da30dc61b016d)) (q (w 0x9a405b407f80fe 0xbe625982f884d3 0x2da00dc05d0035 0x209405b4775973a) (w 0x1e0e40980b68eef 0x15123c5c4b3154d 0x17444f45458966 0x1e7e4f080b68f1b))) (q (q (w 0x150a21ec05d0879 0x284405b454380ba 0xae615c80b68f5b 0x2da3dbc4b3177d) (w 0xeb405b42dd85ba 0x166e2cd80b6875b 0x2da3bfc4b30efd 0x59405b42b7856e)) (q (w 0x154e2a980b682cb 0x2da204c409016d 0x70c05b45278a4e 0x1eee25987c88387) (w 0x2da31dc05d0c75 0x16ec05b45158a2a 0x131e26380b68b77 0x2da24dc05d0935)))) (q (q (q (w 0x1a1405b41f783ee 0x4ee02e813a8d0b 0x6ca014c029016d 0x12cc0c641b380ba) (w 0x17602e81ac831b 0x2da0d6c2b3016d 0x16f405b42b38f2a 0x88611080b68967)) (q (w 0x2da2a8c551016d 0xf8c05b417f82fe 0xbae17580b687c7 0x2da2dec717016d) (w 0x2e1c05b4407880e 0x4d609a80b68e2f 0x1afa05bc439016d 0x1fcc36740d981b2))) (q (q (w 0x1ab412786d48873 0x145a3cac6cd0c7e 0x13bc0d447bd84c6 0x1f260be81a88f87) (w 0x13023e5cae70351 0x118425d47d18992 0x1f9e18481e28fa7 0x1fce35884910d79)) (q (w 0x1c923fdc7b70351 0x1612400c719072e 0x6a2401c7ad082e 0x213c0d4480589ee) (w 0x12f623084bc900f 0x11521b4c36901c1 0x6f413640a5814a 0x9b60a08952837b))))) (q (q (q (q (w 0x9f2406cbcb0901 0x184048480f83aa 0x298c075406183ce 0x204e36c86508123) (w 0x7240ecbb10351 0xf0c298481f828a 0xfe41ae8a468a63 0x2384138435d861e)) (q (w 0xc242524271882a 0x1d7446086dc87f3 0x20b624481a8904b 0x6a2417c6d90039) (w 0x2a343ec48318e02 0x20ee3c380791067 0x78a421c4970411 0x210c1a087430f1e))) (q (q (w 0x169c0288023070a 0x18fc2eb813d003a 0x20c401280a30c9a 0x74011864d092e) (w 0x30443d88ac28e87 0x18fc2eb81dd0352 0x2b0c3bf83568f1f 0xfac033878f0b8e)) (q (w 0x9405185a700a2 0x1a7c2894051803a 0x4ec32a805b043e 0x18fc2d385d71572) (w 0x8c0128051003a 0x194202dc0a30e86 0x2244085816d0fda 0x5b402d841a82db)))) (q (q (q (w 0x14455c813b0caa 0x18fc0ee87430046 0x16e033801d0bae 0xae40f2821f0ac5) (w 0x2ae409d865500b6 0x8c09e874300a2 0x742d385d70c7e 0x20c2028c0a3004a)) (q (w 0x1934011801d092e 0x179401084da80b7 0x148c00e413b8b4e 0x5b63268023027b) (w 0x4ec01087f706fd 0xcd405a82d701a6 0x7aa09dc0a30c8a 0x25dc32286550fee))) (q (q (w 0xcd405a835106c6 0x204a0f2c6490146 0x8c00e85110642 0x4ec2f28383051e) (w 0x7ae05a83350c8a 0xa3c1838a3700a1 0x19240f282c90706 0x28c19a80b503d6)) (q (w 0x7ae09d85e50c8a 0x276400e866d0bad 0x20d430b82570c92 0x4ec31e863f03ca) (w 0x87c03c83a4843f 0x4ec2f281e5068a 0xada0f2c1eb1822 0x1fdc51881e5160e))))))) (q (q (q (q (q (q (w 0x16c09d81eb1822 0x169c1b0879880b7 0x4ee02d80a3108e 0x9943248051060d) (w 0x14602d83850276 0x14403c87970601 0xe142d383610276 0x146051805b108e)) (q (w 0x2d408282f1022d 0x14417f8067019a 0x2dbc0ce8bac80b7 0x4ee20c84f50d76) (w 0x16e183836100b5 0x210400882c91101 0x4940a341e586de 0x16c0f287870272))) (q (q (w 0x28c0288847019a 0x1b6202dc01d016a 0x49635f86bb09ea 0x1e418283610f2d) (w 0x1e5c350413980b6 0x197c4f28671067e 0x4e433185fb024e 0x2d442380cd00b6)) (q (w 0xa8202dc0510146 0x45c1bf82610646 0x2a43d380f1003a 0xcd405a80d30042) (w 0x2a602d80510146 0x8041b1844312d9 0xdfc1918797064a 0x126c0338011060a)))) (q (q (q (w 0x7c19a8497022e 0x16440a585a302be 0x16d427c816302c2 0x2a406485a1003a) (w 0x16c02880a3016a 0x106c1a2828c8153 0x9421a8893030a 0x2a421a815b13da)) (q (w 0x960da805b0146 0x42054c25f05e1 0x32402f87d9183a 0x94097812b0152) (w 0x16c02880a3003e 0xf1441d83068023 0x27b400282c90326 0x28c02d89ec804b))) (q (q (w 0x2d4491830680bf 0x16c0518051004a 0x46008805f0592 0xedc16489231135) (w 0x9441a8192804b 0x742e38c3e804b 0x14405a802480b7 0x32609786d680bf)) (q (w 0x27b209cc8b10acd 0x441c280a300be 0x57c1ab877480bf 0x17c0b18161070a) (w 0x52e0518011005a 0x1f1c0af8ab30705 0xd4a0f2c16302c2 0x57c1868553156e))))) (q (q (q (q (w 0xa920afc16302c2 0x197c00e815f1296 0x1f6409781e5047a 0x56c00f828f066a) (w 0x17c0da814b0fbe 0x441c2802d01a6 0x4605a80a300a2 0x1b3a016cc3b0ebd)) (q (w 0x1d7435640518b6e 0x1df436d405f904a 0x34e3e781a88147 0xc0a0a5c49f11a9) (w 0xd5403f415f8fce 0x58e3dd81a882c3 0x12c425384cb0059 0xa2c1e68160805b))) (q (q (w 0x274509833c82c3 0xa4c1d8838306b6 0x45c2cc803f00ea 0x2763d786ae80eb) (w 0xa0400e85c712ad 0x1abc224855f050a 0x275c0088674836b 0x159a0f5c6e103cb)) (q (w 0x81434a420183aa 0xa0c14083ca843f 0x2384217855884c3 0x9fc10242a1882a) (w 0xade36f82058502 0xa0e141827f0b39 0xe22130c52b04c1 0x98432042b9915a)))) (q (q (q (w 0x402180c6af05af 0x20d445788bd1186 0xa0448241018692 0x1baa142c6eb050a) (w 0x9fc3b3433d8db2 0x1d9c372433f8502 0xd4e20a8b6e86a3 0x7421aac1b50dd1)) (q (w 0x91436f4357826e 0x1904097882d0046 0x1f7c37286c70d2a 0xd4c374435b8d5e) (w 0xcfc36f4361836a 0x1b9c3ef86e506c2 0x155c0ab433f86b6 0x105416385ad0476))) (q (q (w 0x17841e383a486b7 0x77c04e806700d2 0xa1437886410d2a 0x1b7c010835b0dd2) (w 0x1b9c27986ef0d8e 0x1b84375833f09f2 0xa043ef8350813b 0x1bac04e828584fe)) (q (w 0xa1614286ea813b 0x39c320812f0571 0x1f7c37286c7115e 0xa1436f809d0692) (w 0x190407582b8867f 0xb2426c80e701fe 0xcfc26381ed0b22 0x2741a482850dbe)))))) (q (q (q (q (q (w 0x190204ec7df0dca 0x13645c180e70572 0x1b1c25b82c9106a 0xd2404e87df0dca) (w 0x2d44bd8694850b 0x1b1c320812f0ab6 0xa1436f87df0dca 0x1644068855a850b)) (q (w 0xa0a142c401050a 0x1b9414286e109e6 0x14d40e342838fbe 0xb1c5b788ff14b6) (w 0x1ba436f82858b76 0x27432081b5040a 0x27614186ef0d2a 0x15fc44c8b9316c9))) (q (q (w 0x1b8a141c415126a 0x1b8a04ec09d0602 0x98437486df16de 0x1a5435781b5040a) (w 0x6d6320809d0832 0x68c2f083250679 0x816320806700d2 0x81446288350c41)) (q (w 0x1b943638641025e 0x7aa102c2d70dc6 0x6d404e820509ee 0x4448c88ae813b) (w 0x2743574011816a 0x1a541aa8641056e 0x8c10f86de813b 0xa0413f8641013a)))) (q (q (q (w 0x4a61eb8128813b 0x1b8a04ec7df0139 0x276357809d05ae 0xf420dac3470b35) (w 0x10542848465131e 0x81620a850883d7 0x7ae102898303d5 0x7401185250aed)) (q (w 0x87e1a68156840b 0xf7a130c325129d 0x33c042427f90da 0xe24540821e810b) (w 0x11d4232896b00ae 0x33e20a846b051a 0x2c1a682b30715 0x12cc146421f882a))) (q (q (w 0xb942ca85268503 0x55c029805708ca 0xa044b58a81043e 0x16140e14057882a) (w 0x15c20a8281058a 0x1c240ab4057819e 0xa044b58a8100ae 0x27c43664057882a)) (q (w 0x6452440cf8d9e 0xe0c1ca803f01ee 0x13dc34181170b32 0x1f0200cc09d066e) (w 0x103449b403f892a 0x55e426811481ef 0x5620e1ca2d09b9 0x13d4078839d0e12))))) (q (q (q (q (w 0xa7c1c3421f89f2 0x382015ca810056 0x2b40a0866b031e 0x1d345d18ade8283) (w 0x36435f80e70d0a 0x1c420c7c01d01fa 0x29c04f84f70712 0xace0e58566853f)) (q (w 0x81414f81a9118a 0x18bc35f865101ce 0x3f436b846d01b2 0x30520c7c01d031e) (w 0x1cba04fc09f0ab6 0x2c4c09b83e50786 0x1dc4003809f0352 0x8162c481a8813f))) (q (q (w 0xf1c22b83790999 0x7cc3b48203058e 0x27c27a8419040a 0x194407386d708da) (w 0x1cba04fc74501fa 0x18bc32881230fbe 0x27e0c7809e8247 0x1c441a584e50711)) (q (w 0x151c260418f89ee 0x127c3ac82590992 0x2f6c1a781f908aa 0x80e35f86d70e2a) (w 0x159c13c81810135 0x2c0c782028137 0x63e1e2872e8303 0x1b5c22a82590fa1)))) (q (q (q (w 0x2c4c3ac834f03f2 0x163424042038d7e 0x80c1e983c30e5e 0x80e1a781f90e2a) (w 0x194409a812f031d 0x720c7c6d70406 0x6044034203887a 0x133a14fc18f0b12)) (q (w 0x20d409182b7930a 0x27c14f8a7f00ce 0x48e4bd801c813f 0x60410283710039) (w 0x1dc20c0c18f013e 0xf6a0c7c84f03d6 0x7ac2d84205818e 0x8e400e429f8ed2))) (q (q (w 0x7215cc5ef0ca2 0x50401c42c58392 0x72435f40398cd6 0x11b43288721003a) (w 0xf5c0c086d70eb2 0x127c4bb414187aa 0xb9609785c285af 0x1afc17284010e21)) (q (w 0x1cbc32881810e42 0x15b2180c6d70282 0x274001433d813a 0xcfe04e85708007) (w 0x282a1a5c09d0ae5 0x2742b44351813a 0x81e04e820686ab 0x3a20b7c09d02dd))))))))) (q (q (q (q (q (q (q (q (w 0x2745b140e9813a 0xd8604e8b2686b7 0x6a154c09d0551 0x274481401b813a) (w 0x3ce04e80f286c7 0x128a1b7c09d0b01 0x2740614379813a 0xdfe04e849a8187)) (q (w 0xd72049c09d0125 0x27403a435d813a 0x276247820880eb 0xb2072c0e501e1) (w 0x1014233402d8be2 0x46624881188707 0x1c4217ac48b05e9 0x89a1c2c023100a))) (q (q (w 0x111c0b3819103f6 0x843b88179042e 0x59e390809f070a 0x11b406c82b30229) (w 0x7432880e701fe 0x170416486d70efe 0x27e390809f02ce 0x1fdc50b85bf0fe9)) (q (w 0x77429e40d997b2 0x171c35e862d0bda 0x36600e80d90352 0x18fc35683bf0c3d) (w 0x20d409a80d90bbe 0x8c2d687eb143a 0x1ee42c384b709b2 0xb2400e83bd068a)))) (q (q (q (w 0x59e35186ac81b3 0x4542b38243039d 0x1ee406c8b328323 0xb241de834509b2) (w 0x5405e834a81b3 0xc541bc8351004a 0xef401e81e30902 0x198416484d901e2)) (q (w 0x36436b863f0da2 0x20d409a40258d9e 0x963ef802503f7 0x17c44d80790271) (w 0x7ec06c88a5106a 0x1afa012c2c9004a 0x22f206cc24b1862 0x2a9209cc02505c6))) (q (q (w 0x14241f184171266 0xedc0268139051a 0x8c06c4139804a 0x16b4452805f01ce) (w 0xd9c22a81f100a6 0x4e418182e3051a 0xedc07f82c9009a 0x8e42f640d9804a)) (q (w 0x13cc28081fb8c9e 0x36425b89b310c2 0xa341b3845503e2 0xc0c00e80f105c6) (w 0x229409c85ad1176 0x3fc02683b7026a 0xb2401280e700a6 0x42c36140258046))))) (q (q (q (q (w 0x14e27b84ef01e2 0x1ab401285c70e1d 0x106c36286bd00a6 0x8c06d4053804a) (w 0x9642e9864e81b3 0x7406c87530daa 0x10f42f6405380a6 0x7425b80530bea)) (q (w 0x14c27b80f080a7 0x6a2029c02503ca 0x366029802304d6 0x213406dc68f0039) (w 0x1b4c2f588350c9a 0x12dc01280d909ea 0x8e4324405380a6 0x8e432b40d98bd2))) (q (q (w 0x3643cd810b8bea 0x47c1e08309003a 0x39c07f804d117a 0x155c20c81e50efe) (w 0xb2400584b700a6 0x1f745fc4053804a 0x13dc27a80f11176 0x27a06cc04d0592)) (q (w 0x1d1442788bb0022 0x74432881a90a46 0x8c16483ab01b2 0x740268053004a) (w 0x27e1be89728023 0x13d426288bb0da5 0x1b5c35686dd013e 0x14c01282c90022)))) (q (q (q (w 0x1932008c193009a 0x74427a8c1103ca 0x3c2026c63f0ca2 0x13dc09d809f83ca) (w 0x9401181d1039e 0x17ba06cc167091a 0x1b5c35f862f0a7a 0x74459804d01b2)) (q (w 0x94011806700f2 0x44290813300a6 0x6a2008c8a5106a 0xd141d640258cca) (w 0x14e02f85c4809b 0x2b5a06cca4d0351 0x1b7207fc01d16de 0x47e32b8735025e))) (q (q (w 0xb3c09783d70e69 0x822099c6570dba 0x3740d241398f6e 0x6a209dc31d08e2) (w 0x2e943934167986a 0x2f8c06d86dc834b 0x49c3a740db8cae 0x1b7432b81fd0c2a)) (q (w 0x1c9c2e68656842f 0x85c03383c1055a 0xf5c16742178d8a 0x195c3628077034a) (w 0x36c2fa82170e0a 0x6963d381a881b7 0x6a206dc0db0039 0x6242ff4217825a)))))) (q (q (q (q (q (w 0x26020c4c6b10c7a 0x183a121c84d092a 0x4bc093872f183e 0x1b5c328846d0f02) (w 0xb2646886d48567 0x2a32167c3ff0f0d 0xd461dd83251642 0xd4435380c90ca1)) (q (w 0x84447940c9859e 0x117a064c3ff0192 0x8c0d441c7838e 0xd4624a88dc859f) (w 0xe1637a848b0e41 0x1bea1cac67f0351 0xc2c0f143ad8272 0x7a60f48b388617))) (q (q (w 0x1dc1dbc1df0035 0xb8436643bf803a 0xf1e2e2845c85c3 0xe220a3c1470c11) (w 0xc9a059c0b308a6 0x123410943cb88e6 0x2961a680a4879b 0x13b21a6c6d90e5d)) (q (w 0x18c14643df882e 0xa1e08d828687c7 0x46c143840b0f0d 0xfae20582f0850f) (w 0xfaa143c11b050e 0x2c41f143eb8236 0xf5c3c3803501be 0x46c14383eb0196)))) (q (q (q (w 0xa1c20580ea850f 0x29dc39542878236 0x1e4401a827287c7 0x32c1eb80b284e7) (w 0x9cc003811b04be 0x25a40b0828c8167 0x37c0588797000e 0xbc4139811b0196)) (q (w 0xa1c059878701d6 0x2ce083820c8163 0x3aa065c2110425 0x14c409940df906a) (w 0x4ce3ef80de820f 0x224046818b0075 0x1874090863c8077 0x2b0c09585ec8113))) (q (q (w 0x334171827e82c3 0x4a4099852f05e2 0x62c531811e8317 0x2b720c5c12901d6) (w 0x130c22a40c98192 0x4f212fc341041b 0x4a41f1845d09e2 0x9fe36586da84e7)) (q (w 0x47c46a853f0565 0xdc0068a6315d2 0x1e45e081c113de 0x1e1c07582f10236) (w 0x341028832801b 0xbc4058807f0e2e 0x3a01bc11b0816 0x104407085ab047e))))) (q (q (q (q (w 0x205a03cc0c7015a 0x3402c828d09ce 0xbe434380791066 0x1e1c07580b114c6) (w 0xdc08d840b05e2 0x9cc0c581330bb2 0x6f4041808c801b 0x384053810d041e)) (q (w 0x62c058811b0712 0x79405680c70016 0x1044531828d00c6 0xe43c34037801a) (w 0x31c058811b006e 0xea201bc0c700ca 0x9641e3803984c6 0x1fc531811f0806))) (q (q (w 0x3ac006813303ca 0x135c0d440638252 0x18c36780c90072 0x3ac01b807f14c6) (w 0x340f281290266 0xde11e87bc801b 0x1f3a006c00d0151 0x3409a83d9078a)) (q (w 0x14940448b908073 0x147c08340638f76 0x18c01c84030166 0x9b41f3400d801a) (w 0xe0a01cc11b0152 0x12341db40658e62 0xcf42d282ba80f3 0x2365ab8b068113)))) (q (q (q (w 0x1c72053c2910d99 0x2a63378bb700ea 0x6a2058c4f30351 0xf3c31440c79116) (w 0x41e3f781a88193 0xd0a086c7a10351 0x5dc0d44129882a 0x5de1a2859a8267)) (q (w 0x7441c84990361 0x6c613d872e8317 0x1c620dec4ff0b55 0x10c08a41c18f0a) (w 0x1702021c5d11432 0x6cc32b42058302 0x1cb4250872a8367 0x2f405f834a841f))) (q (q (w 0x120400c85d106f2 0x98e2e1871e847f 0x9ce3a4848f0ea1 0x1acc40085c30ca9) (w 0x1fc2143c0f1072e 0x5340e942bb867e 0xa44078414d829e 0xcf6280871e829f)) (q (w 0x6a21a2c229101d 0x19a408f434b8f6a 0x10140d443798c7e 0x3f40554383922e) (w 0x2ae1a781f9018a 0x12921d4c7c107c5 0x75c04d437786ee 0x247c1f3c19d078f))))))) (q (q (q (q (q (q (w 0x721ffc25907d7 0x176c361433d867a 0x6a4277872508ba 0x1fc3fa44058f6e) (w 0x45420282ed01f6 0x434208c01d00ee 0x10be17684050252 0x34e217841101a5)) (q (w 0x34058c0b101e1 0x34c059845d0823 0x10be176807e81a7 0x67421ac3c7039d) (w 0x10be2178706887b 0x10bc17681290219 0x1c9a086c40501a6 0x1c9408687cf0eda))) (q (q (w 0x1c6447a86b50d9a 0x1f0c36140d381a6 0x10162ed87b7021b 0x10be08d8b5b0f21) (w 0x1772202c0d3080a 0xf5c30e444386fe 0x10140f586bd1222 0x34c21785db01a6)) (q (w 0x10be1eb84ea880b 0x7403b83d71031 0x1014069842f0d6a 0xbbe61582ee81a7) (w 0x34a202c42f11e9 0x298c31140d38422 0x199c37c82a9085f 0xf5437b44478e06)))) (q (q (q (w 0x298c30e4447888e 0x1ae432e86c30552 0x53a154c01d0d6e 0x114e4f280b50cea) (w 0x7422383d50552 0x94410042a981a6 0x1cf40dc801c8403 0x17c20dcc0d30d92)) (q (w 0x6e43db81a903ca 0x1acc2e741b98552 0x282410087a48553 0xd0c5e482af084e) (w 0x1b24432842e8403 0x804078442f8dee 0x1c0c364842f072e 0x72100c0d30dee))) (q (q (w 0xf540dc82011616 0x1adc35985388403 0xd9c23f83e0885f 0x95c5318a650baa) (w 0x72c034856704a2 0x111e00e87a900ce 0x1b3c36d83970a71 0x794078842f088e)) (q (w 0x1af2217c2010372 0xee402d44478b8e 0x16e14c87a900ce 0x3c419b89f110a5) (w 0x10bc22380fb00b6 0xf5410081b90f6e 0x80615486b680b7 0x9b42ff8af31569))))) (q (q (q (q (w 0xcdc040861d0402 0x1b1436181e501e2 0x2060dc805b0316 0x80636d82c50ebd) (w 0x9e19280270229 0x9c1828067174d 0xa6407d801d0392 0xeec1b9891a8553)) (q (w 0x2be406785df066a 0x1edc15486930d9e 0x72067c21501f6 0x2b3c0338a89004e) (w 0x9e19b80fb0f52 0x18540fe810b0039 0x42e07d82c50e6a 0x42c36782ef0db9))) (q (q (w 0x33c07888f7004e 0x1d4a013c0fb0f6e 0x171c067c6d5058a 0x62c0408201004e) (w 0x1c2a013c1b900b6 0xa3202dc3411266 0x2060a984270ffe 0x2b4414681e70f99)) (q (w 0x2de40408507126a 0x7459b85e300b6 0x4a437e86b10d92 0x163a040c0d3004e) (w 0x1bcc280410b86b6 0x1bf4600801d0102 0x20606980270252 0x1fd40d4412983ca)))) (q (q (q (w 0x31a40c141538046 0x1af40c1c283082a 0x4a400e81530926 0x2802094c081004e) (w 0x196c314415388f2 0x3ec29585c30e5a 0x3c400e83d514c6 0x2040c1812903ca)) (q (w 0x13cc280418b804e 0x62c36d86d50373 0x740f280f10306 0x4a42958081004e) (w 0x1b2416287048103 0x4a604080d30d62 0xb2c0fb8625038d 0xa320c5c4150016))) (q (q (w 0x62c39181f90a16 0x24d433d84d503ca 0x245432f41c7882a 0x171c221832504c2) (w 0x1ae414c82dd003a 0x71c35e86ad0cba 0x80a0fbc0270252 0x1b1435e81f70fea)) (q (w 0x9c0408129038e 0x8060f2812883ef 0x80e16287e90a01 0x27940fe80bb0c01) (w 0x1a42ef85c30d9e 0x7406787a90406 0x1f3c0fb820101e2 0x9c0408129038e)))))) (q (q (q (q (q (w 0x21c0628368804f 0x19641828607051a 0x2c8433882290466 0x6345e08885084e) (w 0x1c9436687bf16ca 0x1c9438c82a308de 0x21e38683d50103 0x7404384310e3d)) (q (w 0x9c37a81e501e2 0x1c1c19e408781a6 0x8c04381e50306 0x21e06980270dea) (w 0x8c56484cb0979 0x12f4564412984b2 0x1c920c1c4cb04b2 0x1c6415186b50252))) (q (q (w 0x4a60f280f10e4a 0x1c9409483210305 0x4a639386b50046 0x71c38f83eb0039) (w 0x21c39382590252 0x34c37a871b0046 0x9e01386cd0d6a 0x21e47983d702e9)) (q (w 0x9c048c3d50121 0x5d61eb84028253 0x79c25584370059 0x8a411a800f08e6) (w 0x20cc05680c501c2 0xc94590811b0776 0x11741788195001a 0xb442e89ee805b)))) (q (q (q (w 0x102c00e811f04b2 0x46c094817501f6 0x64c3c88325080a 0x1edc01380d3010e) (w 0xb41708810805b 0x9c202800d01e2 0x47c1c089ee805b 0x2440e3840b003a)) (q (w 0x101408d817501f6 0xb43c88193064a 0x34c01380870046 0xab448e839281c3) (w 0x124c00080670606 0x2440e386dd0daa 0xb407082e10d5a 0x10142118193003a))) (q (q (w 0x9c0438791064a 0x17400e400181a6 0x1adc35f848b061e 0x9e3db86b10d86) (w 0x20ba016c37100b9 0x2462ed86ff0d22 0xc3c016c02d0039 0x1c94390871901a7)) (q (w 0x9c04887b70dea 0x1afa013c7b70002 0xe140d44091852a 0x1b0c277809081c3) (w 0x2463db80010d62 0x4a62b283d70651 0x404885db0dfe 0x1f0c3924027804e))))) (q (q (q (q (w 0x1edc0008027070a 0x19d411f80f0804f 0x24600e80b500de 0x435f86a70219) (w 0xb2c5f5410d8f6e 0x106c58b86751176 0x13bc2f887250f26 0x5d608680270002)) (q (w 0x108c3d4809113c9 0xae2048c0fb05da 0x1cec048418d81f6 0x71e3db872f0d02) (w 0x114a0fbc397013d 0x9c00081c70d4e 0x5d43fd41c7821a 0x40e387210d4e))) (q (q (w 0x213c5e085c082eb 0x6a40c683231642 0x4320a0cbf70282 0x504353802708a6) (w 0x9c0ba810d0f6e 0xf6431340278002 0x159412c82570e4e 0x4340ba80270e42)) (q (w 0x157407840278002 0xc0c0b480f0821b 0x3ec3d4806703ca 0x9c00082b28283) (w 0x23d4245829082d3 0x9c00680f111e6 0x340a7417582d2 0x5a43538027029f)))) (q (q (q (w 0xfec60f860682d3 0x49c0b484eb031b 0x53a0bac175004e 0x23d4097872f0d4e) (w 0x183a0a7c0270002 0xa420e3c78103fa 0x307c2ff4201891a 0x7f430342038bba)) (q (w 0x5d40a7816907f6 0x1b22013c027024e 0x1b3a0a7c7b7052a 0x1b4433087b70122) (w 0x5a60a786ad0d9a 0x1ea40a0806905f5 0x5a40a0c6ad0d26 0x53e36687b7029e))) (q (q (w 0x34078837d0521 0x436b86cd029e 0x1afa013c02709ae 0x4390814f8bb6) (w 0x1bfa0b4c0010dfe 0x1ada0bac50d0742 0x151c35886c301a6 0x8562ed870281a7)) (q (w 0x163a119c5db01a5 0x9dc04b81f5067e 0x740ef806f049e 0x5405a80570dfa) (w 0x8cc33387a913ca 0x34c10a84f301e2 0x1c64257802c80df 0xb62a3806f0e4a)))))))) (q (q (q (q (q (q (q (w 0x1be2ed83ef0d6d 0xb40378c01105d 0x34e122801c80df 0x1bc37a86b501c2) (w 0x5a40138001005a 0x1be5d483b6805b 0x5a435c865d003a 0x176c0138001053e)) (q (w 0xca41ec870481c3 0x4a4358421584b2 0xb6016816901c2 0x19bc38d83bf0de9) (w 0x414f8169005a 0x25944f5402d804e 0x14345ed872f0532 0x177403d865e81c3))) (q (q (w 0xc2418c83050a22 0xa6416e801d00ba 0x8c36186b70fea 0x13cc04f41298a9a) (w 0x8ce2e180f082d3 0x1ccc05180b50cea 0x9c01680e10252 0x28e01681690002)) (q (w 0x1fd2070c1e517b5 0xf64319412983ca 0x159412c82570ebe 0x28c070812902d2) (w 0x1c1a051c02d0002 0x28e01680a303ca 0x6a2070c023105d 0x9c0008023031e)))) (q (q (q (w 0xe82016c0a3005a 0x28e01686c905c2 0x1b72094c5c30d9d 0xf5436a8169961e) (w 0x16e40b5812903d6 0x1ea44f280bd06b6 0x108c34981e501e2 0x1ab43668661004e)) (q (w 0x28c000802d0dae 0x4d41018402805b 0xb4093812b004e 0x27bc08c801c8147) (w 0x3ec00680f111e6 0x58460f860c8253 0x21720b0c127026a 0x740b08119042a))) (q (q (w 0x14ac07d81eb0252 0x9c00680f10146 0x63447a40a3805a 0x49c01381350146) (w 0x9c0f540a3805a 0x1fbc3d989ee8233 0x4bc00680010e5e 0x4640518023005a)) (q (w 0x285c0fe827e8253 0x4ac00680f109e6 0x58601680a30252 0x10a20b5c26d0bfd) (w 0x4ae09585ed07aa 0xb520c6c1fd0c19 0xc7c181803b0096 0x6343d7806703fa))))) (q (q (q (q (w 0xc8c00e8b2103be 0x71c0b0816b0256 0x46c00081190252 0xb40938027026a) (w 0x121c20840278146 0x1b6c36b81190daa 0x401680271116 0x1ccc18881e28003)) (q (w 0x6a4277869117e2 0xb343e9845a804f 0x1202016c083009e 0xc2c115857506c6) (w 0x271c1e48b788077 0x1fc42b3404b827e 0x2e419f8b2f0456 0x153c551404f84b2))) (q (q (w 0x65409f802d0096 0x1d7c12c804f0c26 0x2a2c08b80b5079e 0x3b407c80f50c66) (w 0x17c400e86890e7e 0x7403b811509de 0x427786910d86 0x14c3624027804e)) (q (w 0x9e01381a8809f 0x14e00088a50d2d 0x14c01382110d61 0xf3c41e87048107) (w 0x178c0ee853d0c46 0x9c000801d0932 0x2b42051c08300a6 0x4c016804b015e)))) (q (q (q (w 0x180c19f8195027e 0x2cbc50387f10452 0x199c37c801d0d56 0x3d44c080b504b2) (w 0x72c08a811701f2 0x1bdc4528705123e 0x28c00e84990e06 0x402980270106)) (q (w 0xb62928144804f 0x9c35881130d6d 0x14e1e786328097 0x20e3ab856504ae) (w 0xe84051c3cf1309 0x13bc14a80270002 0x149401380010106 0xf3400e40838096))) (q (q (w 0x20c057c6ff0d22 0x1d5a041c04b004e 0x13bc0164113971e 0x12c013801d0226) (w 0x12c01380af0106 0x5cc02281d2804f 0x2fc05e858306aa 0x25ec08a81d90eca)) (q (w 0x12640a280c30d56 0x1ae4211801d1752 0x1fd436286c30cba 0x4150827101e2) (w 0x1ae40374045804e 0x1afc00e848b0cba 0x13a41464045808a 0x512025c41511c2)))))) (q (q (q (q (q (w 0x2fc08b406f89e6 0x20e3b2811506c2 0x12e013804b0001 0x1cfc34483b70ead) (w 0x11ac14640af80ee 0x91405181148187 0x249c06180f100de 0x7403b8001082a)) (q (w 0xd2425f838a8147 0x91458940c3882a 0x28c06180f100de 0x400e8371015e) (w 0x1160258045004e 0x74025c07700f1 0x20e0e580828147 0x1c0c057c76d0e09))) (q (q (w 0x1ac4000827109a6 0x1e7c44780a08187 0xac1ce822505fa 0x1bfa015c41500ae) (w 0xae01586f3105e 0x1bfc2b283cf0651 0x1bdc061802b09a6 0x9c02280010d62)) (q (w 0x20d46038226804f 0xbfc2e485a901c6 0x229416383250062 0x1f2015c01116de) (w 0x39c53f877f000e 0x4416385f30472 0x1a643094007803a 0x1c192802b0346)))) (q (q (q (w 0x1d7c5ab81e501e2 0x3c2003c6c3114a 0xc60f2802b8a86 0xc439a8b710d6d) (w 0x9c0008007114a 0x742468676800f 0x1ccc3ab81e50be2 0x11600380270046)) (q (w 0x123402e80670ed5 0x1ae432e86bf00f2 0x1dfc352876280af 0x441638181040a) (w 0x6441848b1c80fb 0x1f424681df00ba 0x8c16381e500ae 0x9c003801d008a))) (q (q (w 0x13bc00e88090002 0x9c0118007008a 0x1e000802706a6 0x135c364802d0d59) (w 0x1b22013c007003a 0x13cc349851f028a 0x9c415086dd01e2 0x1b6c3568001004e)) (q (w 0xcec1574027800e 0xe9c07886010d26 0x14ec36d897900a2 0x1b2401386d70d9e) (w 0xc436d4027800e 0x1f7c00380270d9e 0x1f7c00040078002 0x1ac405186be804f))))) (q (q (q (q (w 0x2016c6b90cba 0x1f7c00380eb106a 0x229402740078002 0x3b45f040318d86) (w 0x11657384ef0c66 0x1f2c34d85c50d51 0xc4452805f008a 0x441a80070002)) (q (w 0x116188806a8063 0x3aa027c29d0d85 0x14600685f102c6 0x21402bc55501e1) (w 0x4420d867b0b92 0x17600387510002 0x44448808502a9 0x1f0c02e406b8cf6))) (q (q (w 0x1760038ae70062 0x18b203ec5c70ea1 0x20c2b38257079e 0x1d4c041891e810b) (w 0x8b400e85c7010a 0x21620d806b01e2 0x9e413e82530105 0x3c42238085003a)) (q (w 0x1f603e841b00d6 0x19f2041c5c70e71 0x174041807d0b8e 0x1760008031000e) (w 0x1c4f785c700a1 0x124c02b405d80ba 0x1b5420d869300d6 0x17400380010062)))) (q (q (q (w 0x222403b84348063 0x15e3af8259003a 0x7403b86c100a5 0x1b0c39f80570e06) (w 0x117434d87031736 0x15e00080070062 0xd240358beb1235 0x137c0c8405d8022)) (q (w 0xbfc0338461084e 0xab41928303089a 0x171c1bf84510be6 0x1cfc206801d1112) (w 0x1d445cd86c30d12 0x19ec2e4406b800e 0x1d7a03ec0110476 0x18cc00e8b55079e))) (q (q (w 0x1f40358757009e 0x1174018800100ae 0x17c282404f8d86 0x44528b970d8a) (w 0x15e00386b7009e 0x1ae2ad80cd1019 0x207a03ec1d50035 0x1ac3fa83cf172e)) (q (w 0x1ac4000803100ae 0x7202bc0070d6e 0xd24133806b9752 0x1662041c7f30d62) (w 0x156a042c1231302 0xc40008085016a 0xca442e801c810b 0x30e1a48c468143))))))) (q (q (q (q (w 0x7406183cf015d 0x15c0278547010a 0x282042c0310002 0x2865cc86fd1302) (w 0x2c2c0618b990351 0x40038085003a 0x217c00e40858062 0xe22089c62901da)) (q (w 0x21400e87310212 0x21601880010692 0x1bc03b88c50a81 0x1c0508007003a) (w 0x15c04280f1079e 0x2ba050c001009e 0x740508b9700de 0x2140788057000e))) (q (q (w 0x3c42798383009e 0x15e0278007010a 0x1244294800d020d 0x100c4f788f3025e) (w 0x158202bc00700ae 0x17407884f30046 0x402e802a80df 0x26e0ce809a810b)) (q (w 0x13c02b806f0001 0x1c04288530062 0x13e02b804f0062 0x24037c0ab1065) (w 0xc402782f101d6 0x2600080570022 0x1b2400080310185 0x1b6c05880090d26)))) (q (q (q (w 0x1c36a84930722 0x3c2027c0090d26 0x1b6c027800d0372 0x2436a86930722) (w 0x3ac2a1404f800e 0x114415683bd01fa 0x3c41a7823b081a 0x13c008805d003e)) (q (w 0xc43498493033a 0xe4436d86ad0002 0x2436780070daa 0x1c0c02587568003) (w 0x2003c73f0d12 0xf1409a4001804e 0x247c12c83c68013 0x1cec3ac8ba3003f))) (w 0x106438640278d7e 0x19943e440318002 0x12e000803115ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644890655),(1,1805962143481282566),(3,614090802635324520161349992479),(4,123709755899937),(6,1761313),(7,98967590600851),(8,14698537099),(11,18278953995427402691493735433433858082),(12,19109721485375612037220243545558081558),(13,2231312664056356490545854004060174),(14,46),(15,2535603292284119936378569713074208),(16,16711803015),(17,1695867),(18,1117019159613300846),(19,5111761502065739895848385288462368),(20,1058466318552809536),(21,117655865139232),(22,8855364932641843576863),(23,6678442016945168629896),(24,9335169526511543672863),(25,139104932995279),(27,136904701567129),(28,15101190177),(29,16617317536657175978114537074037358617),(31,67077122220111),(33,11145232421792892571975234841137797478884422336518),(34,64983821524875130953785361),(36,123709688111131),(37,9335169526509597515807),(38,9187519000632098349170),(40,1117015860608614433),(41,1139547059864403996),(42,126452830773345),(44,936862535705043083),(45,139102651064434),(47,16912711741),(48,72845455256526777952116872),(49,8255332385),(50,70730425570698803506970671),(53,13824901135),(54,113259361722383),(55,554663332081441029865205547041),(58,19608425387565177549578421801301827606),(60,279804674422274725315143262222),(62,3590258876880532227482329226141710),(63,119861197521010),(64,23112760260770772661324888458112746262097688191008),(65,4746626129979061252063090970984479),(67,113254932422687),(68,262470491963684835303855570950),(69,554660008236503444125805297800),(70,75264524642054431891218464),(71,1139547611097522389),(72,314455303284076803019633521035463023132703),(73,16617317561419300461217300369379508230),(77,20273039395364177303120110212333535264),(78,67077927690343),(79,15503843414),(81,34155844108748123067908127),(82,1098996516981465202),(83,981847948068053056),(84,38219726973982721930944437940302110742),(89,123159933050913),(91,1121525515335147634),(97,66196621237306433806270495),(99,119854687174720),(100,1139533865724674076),(101,64878904205371),(103,76170960189379726316666911),(105,37178638273130614130737183),(107,1121528813870252205),(108,128650780196894),(109,1135039612349792380),(110,1062978718636040331),(111,15034179617),(112,13892501617),(113,1058466322848080019),(114,76170813119897918897610784),(116,15089589791726120427526),(117,15033663521),(119,119857236664347),(120,1753174),(121,2515296122368783587787465577086982),(123,8597205120342633013318),(127,1035952173807689839),(128,8670956121173343723634),(129,569518309140589345071086034976),(130,123709286916303),(133,11326512549133929299983),(134,963836847220981792),(137,67705601845579014899982367),(138,17594266632206),(139,17594266599438),(142,10470228001),(143,138553498501153),(145,43432857034774),(146,8855473050372807278639),(150,9298194960925038927904),(152,981870482821472278),(153,927808601367396382),(154,10469916705),(155,2039931),(156,119854485848167),(157,132506923425997),(158,8188248167),(160,4685793754027626977630553796509727),(162,67078128787503),(163,118207701319704),(165,1139547611030405234),(166,60476293931022),(167,8854941608571931197471),(169,1053962173532463302),(170,91819019944070),(171,8486204891525504294926),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,932356183070351392),(178,9335174026810422042738),(179,9298212981914578403446),(180,76166496081821336859009071),(182,126457729695774),(183,255045873156951779398740230154),(184,1080917242319331386),(186,8855419053356565659679),(187,1121520566727778418),(189,9187514494831501312150),(190,128658297176175),(191,71032878373021099343364160),(193,4888575735319828703875573628756000),(194,113813212414094),(195,553969145600098318),(196,7600743153344813940783),(197,581901641973955774305778360434),(200,272366455864284397522408169486),(201,13892812833),(202,1085494515131949201),(204,9187577559522016379086),(207,9335174030111239102689),(208,262473513392659557448776220682),(209,1058466322915647630),(210,1117019165787373678),(211,136905372598441),(212,8188248174),(213,68727396483163),(214,136903627808882),(216,72543813881225506703499296),(217,76166496036767198307680286),(218,1121520566324584562),(221,130304208887976),(222,9187564043222757023858),(223,72543223819644666194804872),(224,1008926169741123611),(225,623997043992400840645837717619),(226,4612167939325604216858),(228,37782289463144991374442527),(232,549504033309073455),(240,508932599234945041),(241,6510215200),(242,15503909071),(244,1085494517749325969),(245,129208120197234),(246,118211594543239),(247,355820107844632593),(249,131957100691567),(250,1378164161628233746),(251,1040445321497026649),(252,12013690994),(253,8633724803119682158618),(254,123708950913169),(256,517976085662195759),(258,1080984316354281584),(259,2535603294098025368311904126730312),(260,67077927714919),(261,1117019161760940129),(262,1121513419297931378),(263,1053968771675218016),(265,64878904459323),(267,76170813119897919099355168),(270,118211392749703),(271,8338914685510407348327),(272,1121528813869990002),(273,4612221996816663003168),(281,7895643362743281778719),(283,14630740088),(285,124259511984242),(288,144132232251121683),(289,1035941174462767131),(292,1117019160418459712),(303,1121514519010885746),(305,579421828753873606565806997535),(306,1843230),(307,542281209871170356056636514318),(308,9335174026808475754610),(309,15705358447),(311,9187564043223227007144),(313,1117021365884354671),(316,35738154893344),(317,563012080190840864),(320,118211191423090),(322,9187564045424867795058),(323,74961665939354403732135968),(324,9187564043226247192749),(328,63229301317719),(331,1121528814138876129),(339,50033282474015),(345,16107044897),(347,1080949679992340494),(349,2028401908288117789427740214116358),(356,128647155802155),(359,13892501614),(360,355810211233259546),(361,8634062630277010899082),(363,139104932274290),(365,1053909390933360687),(368,119851062648859),(370,3579078225698862096415),(372,67078330392679),(373,136903627735154),(376,15033630753),(377,495439944778072078),(378,34155733464320174276665358),(379,495439394686681102),(380,1135044011403034739),(384,131951261270128),(389,53331616178208),(390,623994320736079376242646048800),(393,1080987069696835665),(397,563003285842821152),(403,1085497266461343889),(405,123708950945937),(408,131955422773392),(409,8855446075510126411918),(412,66196400272676723307569169),(416,118211795902578),(417,9335137998015014060238),(418,101716704370720),(419,117112149532786),(420,120410953375858),(421,1080990362594361408),(422,8855446028775244693551),(423,120410684416114),(424,463918595677175822),(425,1058472920723611762),(427,1121461185985126447),(429,14942074387581001416719),(430,160632719458595809547941885957516760309794),(431,1058460275534053515),(434,1121528813870252176),(437,4501415422235299274771),(439,297135835857889432578000748568),(440,131955220668463),(441,118207634554944),(443,4390761986540853002263),(444,76170591286032245610258462),(445,67078129066049),(446,7584211008),(447,272377034186562443665748516881),(448,37783433350432045056516122),(451,1058472919313989746),(455,1117019159613259840),(456,15704481856),(458,8486430082507559780430),(460,1139547608681250930),(461,360331405596942367),(462,1017933926738837618),(463,9298244509318241714379),(464,43432857034778),(465,1062978718233239690),(466,986404880519405710),(468,8486511147300516716577),(470,8486484171882576592974),(471,15436726383),(472,463919145969901590),(473,37783138157505163148353567),(474,927784406339502094),(475,2292184662246825320349705143836686),(477,1085496716705276043),(480,1085491219147604110),(485,8892389103251701997713),(488,8707921675711564857458),(489,1139547609016713330),(490,2072801),(491,1843357),(493,118207567519858),(495,76171477274750968814780530),(497,126458870415393),(498,1117024664419352673),(499,20273039395364177303120110212467777568),(502,1121528264047370354),(503,62128917176352),(504,3579078210303484485654),(505,7674777843014065389655),(506,136354877857856),(507,481918149437284378),(508,114905475383328),(510,10469507105),(511,2535603292284378348424887944994848),(512,14429610098),(513,15032860705),(515,9187564043225106022514),(516,1139547607003398258),(521,1085466478122246202),(522,129208120270962),(523,15705358563),(524,15436898419),(525,15705333875),(526,7600761203478927884320),(527,8255332382),(528,954876934013198478),(533,62265287912200165308760095),(536,63229099958319),(537,644073574545883183),(540,9298240000211928080416),(542,166076738787687911016950343034065935138830),(546,134155586650226),(551,37783101309053013278023727),(554,134154512908402),(556,134705409843314),(559,1058470170803470504),(564,355820106770759697),(565,1139534964968824946),(574,1085484072388919469),(575,1058459725644046478),(576,6510280736),(578,1116976274834137118),(591,139104933027954),(594,53332220182560),(596,909415),(599,8855419053355559501905),(601,118211795402866),(604,616566985867709923645450575904),(605,68727664902204),(609,136905641074802),(610,117655731068992),(611,1053960524197421170),(614,1067469673812541582),(616,6309281895559110844433),(618,1085496717980852429),(620,986406529451376754),(624,129208119345182),(637,136905372786869),(639,1121528813870293106),(640,67078129016879),(641,563013732813725725),(646,1080983764852793371),(650,8080281956762583310425),(654,1135044011470151795),(662,123315008947227889232461882),(665,1121528814138876018),(666,16711590002),(667,63229301415995),(668,53332421574688),(669,1080977166776803392),(673,66526963752992),(674,15100502131),(676,1139547610090455154),(677,9298240006262598221958),(680,1035946126091075698),(685,120410952876146),(689,139104932528242),(691,35738154827808),(693,67707889111224370044723232),(695,113253992890390),(700,927773411223265306),(702,14094090326),(706,136904365744242),(707,114363102224523),(709,8338910223695174844530),(713,128650780196928),(715,129200737411102),(716,17594266632214),(719,1121528813870227632),(723,80273610948638),(725,132505379643537),(727,62871780481794833929068586),(729,1139543212648005808),(730,1035908187906162790),(734,123709488218226),(736,1080944184179867760),(737,3579078225698459222047),(740,1116972981198831736),(741,1053922586415644778),(744,4501442453181932240922),(749,409871000759697439),(766,1067467474789310662),(770,126457662529583),(773,126458199466099),(776,4612217499814776758319),(780,463919145969926223),(781,124255217016946),(792,129206643695786),(796,67078330368103),(797,1008892084880801809),(809,1080943082922696719),(812,1058460275534569670),(815,80273610948666),(817,80273610948672),(818,136354877857907),(824,981864992377716826),(835,1121528812259319953),(837,1058470171139219594),(839,292759816382922769),(843,16912441459),(846,1135020364049801231),(849,5755672413811272572942),(876,67078129066031),(886,138553498493024),(896,126458199466014),(903,563014832325771329),(905,72543813867726802449195041),(906,120410952851570),(913,74962293205176722878677106),(920,1008919572671488015),(926,119860592492571),(931,9335169526511208882381),(938,76170591209447962200899616),(941,1080977167783157775),(944,8302003222002040750194),(948,131956832059503),(951,4464634545523806445655),(952,16108011631),(953,4058499894839557218321),(954,8043744285425212391538),(955,76473745587107379573063794),(956,14430150803),(957,8043428983966091583535),(961,139104932921458),(963,15033565217),(964,1035947767907999771),(965,1135041810433212531),(966,292766415130460189),(968,1179681),(970,1053962163867500591),(971,116562259992721),(974,508942495779250208),(976,15705260155),(977,126458199482487),(979,136354878636151),(980,409860003831472142),(981,3579078213603831308302),(982,1121528813870030962),(987,14630740083),(988,132505379938511),(991,1139543212648366288),(992,67077592113239),(994,132506252337312),(997,128650780237934),(999,16913219707),(1000,134698564010044),(1002,623991297203883063285142380576),(1003,1134987379708313724),(1005,4612230989720387518496),(1007,1843419),(1008,1013426478417297472),(1009,128650779820079),(1010,68727396507755),(1019,136353804115998),(1020,131955220668446),(1022,1058466322848006279),(1024,9150593986729276547159),(1025,1121528814071357554),(1026,67077927714903),(1029,16711073902),(1034,53332220059677),(1037,623965305298594712272333176848),(1038,119854687174686),(1040,936862535235272838),(1041,126457662529600),(1043,126457662529566),(1044,1139539912234213546),(1045,16912441374),(1048,1035945570227568670),(1049,1008886590141939745),(1050,1794205),(1051,113257147269167),(1055,71335294236765365886902286),(1059,14430101639),(1062,126454307012635),(1063,16108044399),(1077,4058765613814977445902),(1079,1117019165250478158),(1081,5301854223),(1086,8486466158039661658246),(1098,16174915760),(1100,1139543212648317098),(1105,644075223075119146),(1106,2072795),(1107,481918149437308975),(1108,126458938450126),(1110,680096872194629658),(1111,1058466323049865370),(1115,14430077078),(1118,114363102093451),(1122,265729972281516046),(1123,1117025214578606288),(1126,1085491219147604166),(1145,123159127375905),(1146,123159932780577),(1149,563014831990120539),(1152,1135039612953886928),(1157,1121528813870252208),(1159,132506252378321),(1167,562985691509030944),(1172,1139539913509298381),(1174,126458267320526),(1180,1139543210903052318),(1189,1121528813870399654),(1193,123708950970525),(1203,562999985160208413),(1205,129207784546474),(1211,16712106137),(1213,355810211233259542),(1218,131951865233435),(1220,136904701657257),(1226,113253993013263),(1230,98967590600762),(1233,98967590600768),(1237,950316152130297935),(1239,1044962122311319758),(1240,3357573159633824243729),(1241,136905574195431),(1242,4612194960923368488992),(1262,1121528814205984976),(1263,544971293066526745),(1266,409860003831472150),(1267,9298194954321861992519),(1270,119861130453138),(1271,128657893703713),(1273,1139547611030405333),(1276,67707889606629674098884639),(1277,981897972759781408),(1278,1139547611030405324),(1280,8634058125577939419334),(1281,1085481873164558512),(1282,648571678091763770),(1284,1139543212648366256),(1301,3210089279036695240729),(1312,75264524651112766155096154),(1318,15704481822),(1321,4501275802401184669725),(1323,16980582581),(1325,16712081577),(1328,1139547611097038878),(1329,2072733),(1331,7600707137191037755434),(1340,53332220059680),(1343,1058466322848104590),(1346,761196308224721041),(1349,15503908999),(1352,1139543212648317100),(1355,139102918279196),(1356,136905372786914),(1357,139104932921525),(1360,16711999657),(1368,103912238358635),(1372,118207633670168),(1377,127001244287006),(1378,136904432885932),(1383,4612231007314721300512),(1384,927840490828922958),(1385,136905372401833),(1386,139104932692152),(1387,128658296397871),(1395,15704481907),(1397,1008905284121591904),(1401,117657945194519),(1404,3579078210304491118609),(1405,1085495067438088337),(1409,41875225666782005104206695762565955729),(1411,136905372786872),(1413,128656685785135),(1416,463918595744325646),(1423,833228057832972320),(1425,1058466322915647623),(1429,8892389113150192607367),(1431,562985691509096480),(1432,1085497267669303441),(1433,8486488679886760837327),(1435,3947895998188370518033),(1439,123705796829329),(1445,123709286514833),(1450,4612194960923368480800),(1458,1139543212648169648),(1460,508942496047685664),(1463,129207784661199),(1464,563016481592844347),(1468,132505379938449),(1477,136354877857822),(1478,7859141725703172726934),(1480,8255332416),(1487,15704498299),(1489,1080992560945946667),(1492,113253590360079),(1494,1053968764628787306),(1495,119857236893723),(1496,14630739998),(1499,1035947775424913498),(1506,981883686357368922),(1521,1135026961186545691),(1523,136354877857850),(1525,124808999395466),(1526,128658296397888),(1532,1080990362393010288),(1536,119860592861262),(1544,117655731068958),(1549,128103306305670),(1555,119856432111632),(1564,8486150853280932290575),(1566,128658296397882),(1569,8671005660219421368459),(1576,14698602643),(1584,9335169526511208923343),(1588,1139543212648317117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b9c027cc3d0351 0x15e00086650062 0x1144225836b01e5 0x1764f287a9002a) (w 0x24c155836d06dd 0x12941ac8425050e 0xc1c18487b9051e 0x17415682b50606)) (q (w 0x103c2e88067002a 0x9cc07d87a913ca 0x1a2439287490ea2 0x127400086650e7e) (w 0xa6c086401595ce 0xb5418183070612 0x64202ec0050e8e 0x19c03d87a90ef6))) (q (q (w 0x15400e8ad700ba 0x12c2978001002a 0x410780570062 0x401240158062) (w 0x106407f8ae7004b 0x12c01880150002 0x10e05e8042802b 0x43b887b70049)) (q (w 0x54016404b802a 0x4025841916de 0x12e00086650426 0x12a02bc0ed0191) (w 0x12e00a80010ee2 0x5402581f30f95 0x9200ac0010cca 0xebc025c0150d2e)))) (q (q (q (w 0x12a43a4405d8002 0x1aea042c00100f7 0x1d2a050c0010952 0x12c00080ab8952) (w 0x12a438e4015802a 0x15442380f1159e 0x12c0428001002a 0x420c80ff00ba)) (q (w 0x1caa00ac04b00ba 0x402580150952 0x12e332804e802b 0x1d2a027c3d70c55) (w 0x43328031027a 0x59c1ea80148063 0xc600086650062 0x401887710049))) (q (q (w 0x92018c0150a8a 0x214012c0310a32 0x216050802480bb 0x682057c5190305) (w 0x30e402081af0df2 0x18141218115049a 0x247c0578321065a 0x21412c84490a32)) (q (w 0x400a8031004a 0x1f6c02e8231045a 0x5402e808507ae 0x146402540418062) (w 0x5f419080ae8097 0x10402e804b004a 0x5601880150002 0x400a87710049))))) (q (q (q (q (w 0x545c881a8802b 0x1b4c25480010cca 0x6a200ac001002a 0x1c72012c00117ce) (w 0x9407d87250c72 0x14c3af40318002 0xf3c426404181da 0x322025c4f10e96)) (q (w 0x12c0d440538786 0x401880250082 0x106011807e8063 0x12e11b80150056) (w 0x1f3c02583d90d6d 0x102025c03101de 0x20041fc4041802a 0x7545988b650382))) (q (q (w 0x7bc03b8187184e 0x91c011873d003a 0x1e8423780f10a56 0x34c390405d8f9e) (w 0x104011805d0e7a 0x106018804b0a56 0x1adc025c0d100a9 0x176362855b0786)) (q (w 0x14b422489ab05a5 0xeac073861d01d2 0x8c35886bb0cba 0x1402e80f1072e) (w 0x1b141e780550026 0x141e186b6800b 0xc402086c30d8a 0x156a002c001002a)))) (q (q (q (w 0xae01580318096 0x18d401583c50e69 0x407688a50ebe 0x160028041002a) (w 0x9400280230af1 0x7416887028057 0x1c8c3dc88bc8083 0x1004423805b0416)) (q (w 0x105c2358c6080b7 0x2161ea873280bb 0x106020805d00b6 0x3c41ea85c30e65) (w 0x72020c7250082 0x211c1f24007800e 0x6940208007010a 0x1400a80010ebe))) (q (q (w 0xf5439540078056 0x106439886e8057 0x1400081150352 0x154025821c80b7) (w 0x6a4278802b0f46 0xae02d80070002 0x1c01586390e95 0x3dc3df40078002)) (q (w 0xe84600402b8686 0x1e00280070046 0xd240f681590739 0x452025c23b0022) (w 0x2fac1ed40418082 0x440f6804b02b6 0x6a43d383490082 0x1c00280150002)))))) (q (q (q (q (q (w 0x29e428a80548083 0x1dc38183c30e62 0x104011801d022a 0x400a8005000e) (w 0x45434e801c800f 0x14003802300b7 0x1f3c01240058082 0x72003c0050a5e)) (q (w 0x70402a80130576 0x247c13c822d0092 0x3d4392866f0e36 0x10612c80fb01f2) (w 0x7d408a810b0039 0x92c0a8809703fe 0x96402082790b32 0x14bc3e78001000e))) (q (q (w 0x197a003c015000a 0x136462880d1059a 0x48c35840418ab6 0x11c04440498046) (w 0x17658882f705b2 0x12404a8111017e 0x39c02080f113ce 0x1aec32e83ab0a5e)) (q (w 0x8c358851b173e 0x4012802300b6 0x1c00a80050a5e 0xf2416683de804b) (w 0x51a020c6330b92 0x344020803113be 0x1c542ad84d9019a 0x3b40d280e70692)))) (q (q (q (w 0x1c00a852f0002 0x1401282590a3e 0x7c43e884548063 0x9641a4851f0496) (w 0x9428f8031034a 0x1c00280150002 0x231a003c0a1000b 0x1c744d885eb064a)) (q (w 0x7456b849708de 0x140038771075e 0x400280ab0002 0x41d78004804b) (w 0x2ac45280248063 0xeca012c0050002 0x125c081404184b2 0x1c012801d0093))) (q (q (w 0x17aa003c001000a 0x15f2012c3250672 0x56c2a1834f01c6 0x3fc39580251646) (w 0x181424b8011058e 0x14003807b003a 0x41358001002a 0x4041524025800a)) (q (w 0xb1c1908b2b119a 0x5400380010062 0x3fc0be4025804a 0x140008025082e) (w 0x140008771000e 0x141fa80c6800b 0x436984a90002 0xafc45b4007800a))))) (q (q (q (q (w 0xe3a012c7610606 0x2a5a018c0050002 0x1b741d086ad01da 0x1ab436480310a3e) (w 0x198a018c005000e 0x1ff41b3887d014a 0xa453f82c70022 0x1ee43cb833280b7)) (q (w 0xa416381a300b6 0x1ec411803080f7 0x1c0008005002a 0x3b41e2861e8063) (w 0x1c36483a10d5a 0x1f8203dc0050062 0xa417681a300b6 0x54000803100f6))) (q (q (w 0x164a003c007000a 0x141fa800717da 0x12a402880058002 0x1e002800107c6) (w 0x400ac00d0349 0x14600280630063 0x4840438495009d 0x400380510072)) (q (w 0x2cc0184007800a 0x41f184a9000a 0x540024031800a 0xf5c01840158002) (w 0x1e0028007026a 0x4bc09080530dd9 0xf140028015000e 0x1400a8063026a)))) (q (q (q (w 0x12a41f14031800e 0x400380310fbe 0x1e9c0634007800a 0x1400680070002) (w 0xbc54289a28063 0xc2429d803500c2 0x2d40878b110492 0xbc4369811b0762)) (q (w 0x1b6c36783970f0e 0xbe00686c901e2 0xd61cb835d0edd 0x1c000802f07f9) (w 0x1e5c0d1402f800a 0x18c1c8802900b6 0x1e1c018802f002a 0x5600380050002))) (q (q (w 0x1c1fe83c50061 0x1b4c2548015000a 0x72000c001000e 0x754318819714ce) (w 0x163df8a09065e 0x10ec00281c306c9 0x138c5bc40058002 0x1474003c7bf0a1e)) (q (w 0x1600280010876 0x35c0f48a9b04dd 0x23c5bc40158876 0x106c54c4015802a) (w 0x160008005005f 0x4018c1a7080d 0x14e1a28b0680a3 0x144029859f065d))))))) (q (q (q (q (q (q (w 0x9ba028c001000a 0x1406b81e90f5a 0x2de2029c0510002 0x14028805309fe) (w 0x201407840058002 0x6e0a6801a80a3 0x1bdc0e084690bd1 0x1418981e280a7)) (q (w 0x298c0a4405380a6 0x454033808b037e 0xc24187873d15a2 0x5d40008005087e) (w 0x2a2c60d8053000a 0xde0008a57006e 0x1bdc35b856b0039 0x4dc028803700a7))) (q (q (w 0x1e740ba40378002 0x145c1148005003a 0x20fa01bc001006e 0xbcc0ef8477055a) (w 0x1bdc3978aeb00ca 0x295c00e81e30e62 0x400280371542 0x16e187814e806f)) (q (w 0x1ac4030c27b0e09 0x12bc02d80658dfe 0x1adc0d8873480b7 0x1ad418d86c480f7) (w 0x21e2ed8720810b 0x176c044c27b0e4d 0x16c0328085010e 0xde002803700f6)))) (q (q (q (w 0x8ca02dc1710d61 0x12bc02d806580fe 0x1ee0ef801a80b7 0x21635c86bf1752) (w 0x1bd40d4837712f5 0x21403f80f10b86 0x4dc00e89f900b6 0x160008005006e)) (q (w 0xe5201bc1390d75 0xdc2ed8001026e 0xac401586bc806f 0xa4c0f183510612) (w 0x1aec3588ba909f2 0x7403f80f10b86 0x296c29a899c8057 0xc442ee85ab00b7))) (q (q (w 0xac09685510d62 0x21609b81a903c6 0x10401585db0e09 0x40028037010a) (w 0xde09c871c8057 0x181a020c02b000a 0x3c405480bb05ae 0xbaa042c6f500fe)) (q (w 0x179a043c4ad08e2 0x7540ee808716f2 0x2143938551123e 0xb42043c01d0d6a) (w 0xa4c05e80bf00ba 0x1dc04380f10152 0x19bc38e8449003a 0x1dc21e40878dea))))) (q (q (q (q (w 0x1bd438d8137003a 0x1ad4042872704b2 0x1402080870e3e 0xb2015c02b0002) (w 0xac00283ad0bb6 0xb2002c005006e 0x16002802b00ca 0x1c6c37a80a30e41)) (q (w 0x14c01580050cde 0x1ae403e8a08800b 0xae00e843b0cba 0x4015851d0001) (w 0x400e8ba90a66 0x26cc3c583888057 0xac0178000805b 0x20c2098a04806f))) (q (q (w 0x1063d686b10442 0x26bc13384591365 0xc2413340538612 0x1964d9803108b2) (w 0x1f632e86b900f9 0x10403e80531215 0xac01b801d1752 0xae35880010876)) (q (w 0x197435c83b70039 0x14015806b0d7e 0x14452851c8057 0x12e438240378002) (w 0x14e45280048083 0x77c4da87410035 0x1f600e806b80ee 0x7403b8835056d)))) (q (q (q (w 0x14c01b802b00fa 0x22940304053800a 0xdc02980618dfe 0xa3201bc02b000a) (w 0x152c0bc8387009a 0xb0c16688a50a66 0x262411d858508be 0x19454c404d882a)) (q (w 0x72029c01d00ee 0x4dc00e806b004e 0x402988a5009a 0xde002802b006e) (w 0xdc03088a50081 0xae00280010056 0x226454881b70b65 0x20d40ab403798d2))) (q (q (w 0x7403b84f500c3 0xac00081370352 0xbd408b4065800a 0x1bec29b86b080d7) (w 0x3c2032c02b00ca 0x127c0cc407d8f82 0x13e403040838692 0x6a406180f100ee)) (q (w 0xac000801d026e 0x24b2042c00500ca 0x21437d807d0692 0x1409b802b00ca) (w 0xf3c31d402b8002 0x282400381d50bd2 0x1e000802f0876 0x45c27d80b50059)))))) (q (q (q (q (q (w 0x14003801d0e62 0x1ea003c02b0002 0x74398801d0e52 0x14401580070e5e) (w 0x1caa003c001026e 0xac35b80070a6e 0x1cd441a8112800f 0x1adc026872d114a)) (q (w 0x1adc02b82d0805b 0x30c37b402f8dee 0xac0028007003a 0x75c04d805c80af) (w 0x247c16880bd017e 0x3c427c829300ea 0xbc39a825900ae 0xeac09b801d0e62))) (q (q (w 0x1bdc39486730d6e 0x14003802d0e56 0x259a002c02b0002 0x144a003c503096a) (w 0x14cc585402b8986 0x17f4500402d803a 0x27a017c325064e 0x34078405789ee)) (q (w 0x18f2032c43100bb 0x122432840758a6e 0x2d5432b407b8c9a 0x46c4a9407d8ca2) (w 0x2d540e48720810b 0x145c2738a40810f 0xac146408b8a26 0x1b1430886b4811f)))) (q (q (q (w 0x1b4a04ac6b70d76 0x18f2024c4970092 0x126420186ad000a 0x74435f40978d62) (w 0x21c36c87588137 0x6d4345828c8143 0xfbc32140a38016 0x1fa052c6490ca2)) (q (w 0x1ee459940838106 0x5544a540a982ee 0x1ec29b40ab82b6 0x1ee000864d0c7a) (w 0x18fc31e81b30c91 0x7cc40540af8ca2 0x1ad411187e48163 0x2ce35e86bf0d8a))) (q (q (w 0x6a205dc1370411 0x1de414640bd80ae 0x30e46285f6817f 0x5b2063c3470419) (w 0x202064c0011716 0x3c401b88a50a72 0x194432481f703ca 0x8c270859703a2)) (q (w 0x32432a863f003a 0x2dc432b40378002 0x18f431f84e1006e 0xde00080c90caa) (w 0xc841ea81830cad 0x13842cb81d10ca2 0x195431e863f0046 0xdc000801d0192))))) (q (q (q (q (w 0x2060f287f6806f 0xdc3278493059d 0x3240408001003a 0x1fdc07040378002) (w 0x2060008037001a 0x20d40fb83f30c8d 0x3ac3c38649064a 0x138401b805d0caa)) (q (w 0x404086510192 0x404086510f8a 0x193a040c0370236 0x1fdc00e80810a02) (w 0x40118037001a 0x8c09b81248047 0x13d41a54037803a 0x20601181370da6))) (q (q (w 0x1064011892913f9 0x8c09b80a08193 0x28600e841916de 0x2845fc84f50fa9) (w 0x20406480af003a 0x4dc1bd40a1806e 0x9a420440af8046 0x161c1d140c987c2)) (q (w 0xafc17184750732 0x3260d680c91052 0x6a068c771059d 0x77c35c80d380ce) (w 0x57c00e86ad0d7e 0x100432f40e18596 0x34427c80f101c2 0x8435d863d0d6e)))) (q (q (q (w 0x38605087710046 0xb1c0b28ac50ac5 0x8a071c02316de 0x170c39540c98192) (w 0x3c43808bb709f2 0x295c06880e30192 0x32607080a10046 0xb8c1818b690051)) (q (w 0x22bc07e805f07d2 0x152c0fc834f018e 0x7400882c7040a 0xa02014c0230042) (w 0x2d44d885df08fe 0x1b34072817f07e2 0x7431f86cf0352 0xa02063c023026e))) (q (q (w 0x224071c0fb115a 0x9ec39a40898052 0x31c06880e50112 0x32407080290ee2) (w 0x38c39040898142 0x34407280890e5e 0x32407080a10052 0x194413d86568113)) (q (w 0xa43b880c70112 0x22606480e10142 0x13342fa84d108b5 0x34c15f828b08fe) (w 0x247c0ef86570e82 0x743b880c703be 0x28407080c90052 0x11fc32940e38112)))))))) (q (q (q (q (q (q (q (w 0x1cbc39087ab00ce 0x31c04480e30ca2 0x28407080c90052 0x1b32014c01d0ee2) (w 0x1b4431f86cf0122 0x8c09b86ad0cc2 0x1cc08880428113 0x1adc35a80790032)) (q (w 0x197435c86bf0c7a 0x8c09b801d05da 0x3c427b83568033 0x10e00e802303ca) (w 0x1c82039c23d15a9 0x1cec328872f0122 0x22400c80430d02 0x4dc45281e501e2))) (q (q (w 0xa421184490046 0x79424680508087 0x4dc00e8011040a 0x14601480230042) (w 0xa203cc1e50989 0x27a044c0510112 0xa421184490032 0x1c9a00cc08900a2)) (q (w 0x10e434687410122 0x8c09b801d010e 0x22402880430052 0x22400c807d0032) (w 0x162a00cc01d0086 0x117c16581e502b2 0xd4c4c485850146 0x840148019082a)))) (q (q (q (w 0xa61ea80198046 0x10e01482f90045 0x10c028c14b0045 0x2463ef80188113) (w 0x94082835f06e5 0x6ac07283ed02fe 0x8c35686dd0d9a 0x22402187710032)) (q (w 0x2bc35f40258122 0xbac17380dc8143 0x1004082865f015f 0x84050812d07da) (w 0x22402180230032 0x152a012c0250122 0xfb42008105015e 0x24401280d101ca))) (q (q (w 0x6401080430112 0x50436640258046 0x1f7c01181370c7e 0x72021c0250032) (w 0x3c427b81370136 0x1c9a044c02303ca 0x1f404387590402 0x7401480430112)) (q (w 0x943ef81e501e2 0x943ef81eb0032 0x196414640198032 0x3145c682a50f2e) (w 0x46c0108c431066 0x8f43c380eb001a 0xf74039402585e2 0xdf405340298046))))) (q (q (q (q (w 0x4bc1a640438dae 0x10c27b8137003a 0x10e011805d01be 0x123447d40738032) (w 0x47c03986510c92 0x17400e84f70052 0x37c47a80eb05e2 0x62c41940298032)) (q (w 0xa420a89890146 0x8c010802501be 0x6401c8019001a 0xa642782ce8033) (w 0x5c3ce40738032 0x1cdc2b3825304aa 0x13d40ef819d0cf2 0x213c0398bf9175a))) (q (q (w 0x20401b801d0032 0x4dc16d801c802f 0x2c401140378046 0x8ec10f85b480e7) (w 0x105c01180210022 0x1e52040c0170032 0x105c00e854903e2 0x21e0118019002e)) (q (w 0x7341ad81db02b9 0xa9a044c16f10d6 0x166436686ad0132 0x97412d808905c2) (w 0x21c36e84630976 0x3c42638663007a 0x1b4c36a82c909f2 0x1ab433086d10dae)))) (q (q (q (w 0x213c0118021026e 0x5c0398081003a 0x81c24040878032 0x118c0f18317062a) (w 0x1afc35b80510d8a 0x4dc27e86b90d7a 0x5c02840918046 0x26e48f875280a3)) (q (w 0x12cc14082c10841 0x90430a40a1819a 0x1a3401e80890142 0x6740e780670e82) (w 0x95459b85f503be 0x77c5f1856704a6 0x841868b55003a 0x131c00e884f0046))) (q (q (w 0x144096809b0faa 0x21c048801d03be 0x6400b80730102 0x52c0e28758807b) (w 0xf45d1874d0a1a 0x1cc04080870122 0x5c00c8023003a 0x2d540a58656807b)) (q (w 0xf431e863f0ca2 0xf600e8023002e 0x14600e80190fc5 0xd3c20683d302d1) (w 0x4433181f90476 0x79411940738042 0x14403c80730d9a 0x1ab436b86d50d9e)))))) (q (q (q (q (q (w 0xf400e80190046 0xf402b802880a3 0xe942ee40298032 0x130c00d837f00ce) (w 0x197c0fc834f08aa 0x77c01180210022 0x6e35c865d003a 0xa340c284270f05)) (q (w 0x2bcc08b40578a92 0x15c2b18067047a 0x197c0fc83d3068e 0xa40f280230042) (w 0x8642b14057807a 0x15c00589ed07a6 0xa401e802303ca 0x2c059809e8017))) (q (q (w 0xf400c884f0036 0xf4a005c0510052 0x111200dc1f9069e 0x4400d815b02b2) (w 0x158a00dc49f0042 0x8c00e8057963e 0x206a039c02900a2 0x73c0338069074a)) (q (w 0x1154261809b033a 0x4418681f9069e 0x77c42780230042 0x1641464069803a) (w 0x8cc39340798f2e 0x77c3aa891f03ca 0x2c0398069003a 0x6401e80510052)))) (q (q (q (w 0x1a6131872c8017 0x1c840f282e501e1 0x1702039c6bf0022 0x2c39780730602) (w 0x8c01080510052 0x794608400b807a 0x2d5432b81d100ae 0x2c31e863f0ca2)) (q (w 0x740118137007a 0x17c529861e8017 0xb240f085df0656 0x8c09b801d0d5a) (w 0x4dc05e80168053 0x5e00c884f0046 0x2c1ea80290dad 0x17c5b440298032))) (q (q (w 0x2c1ea801d07ae 0x4dc01480270052 0x2c00b83d5003a 0x1f200bc0230032) (w 0x5c31e863f07aa 0x10c005c01d0016 0x6c4f98776802f 0x17442783a88037)) (q (w 0xbc4008806e804f 0x186c21681528053 0x2e341138b030f2e 0x20cc0fc80c5015a) (w 0x8f43c3811b0032 0x2c01482f105ae 0x1e201ec0230042 0x8f43c3803d0056))))) (q (q (q (q (w 0xf6011800b05e2 0x3ec01e825107ed 0x5c013802911ea 0x4dc00e840313de) (w 0x64c00c80230042 0x2c0c980850016 0x193c032800a802f 0x9e00b801d0032)) (q (w 0x3420b801b06f1 0x47a00dc64f0ca2 0x6c16b803d1562 0x8c17880eb004e) (w 0x6432786510016 0x2c01c80170c7a 0x106426a80be8017 0x1aec27a8094802f))) (q (q (w 0x2c019801d16de 0x1f5a00cc0230832 0xeec23f80f1017e 0x1ea42fa80670522) (w 0x1c9c3a5849706fe 0x8436e868d0e82 0x2c019801d16de 0x1b4a00dc0230832)) (q (w 0x22c14640278412 0x179c193847108e6 0x9e40ea81dd0452 0x2c00e891f0392) (w 0x12401382590046 0x745b780190036 0x6620c8023026e 0x64014cad71015)))) (q (q (q (w 0x2a01ec023003a 0xb3a021c0230066 0x19c030405195ae 0x2fc18e82bd0606) (w 0xf427a860b0b6a 0x2c01180210022 0x1d2c3c4838080af 0xf427a8bad0d76)) (q (w 0x2b5c0218057004e 0x8c09b801d0032 0x75406983028033 0x17741928afb073e) (w 0x1af4356849306fe 0x9e00e865d0d72 0x2c00c80330a39 0x33c38f40198046))) (q (q (w 0xa14011403d8926 0x104c1e540578016 0xdfc2ee853500b6 0x1974011800b003a) (w 0x1aec24b86ad0d72 0x8a02dc019003a 0x4b4167406185d6 0x4ec02b804300c2)) (q (w 0x1d2a032c0190016 0x16c03284970092 0x64021801d00ae 0x105c02580a880b7) (w 0xd0410d83888097 0x130c152851304be 0x267420985ab005e 0x9c1bf84410bba))))))) (q (q (q (q (q (q (w 0x19744018ad70042 0x10c02586ad0d72 0x64011800b003a 0x16c014402f80b6) (w 0x17d2032c023003a 0x1f5c3a98b3700b2 0x2be42ef406f8dba 0x1b3c366866300b2)) (q (w 0x39426382eb063a 0x16c025802f00ca 0x8400580190086 0x1dca039c01d0046) (w 0x16423e85e703aa 0x1c7c3388bc5033a 0x7ea03cc31d0516 0xc0a03ec5cb00b2))) (q (q (w 0x247c03381d51406 0x1e2033c31d022a 0x1cc03380fb14b6 0x131c175831d00de) (w 0x200c017806501ca 0x10c02d8ad70096 0x2c00e80230042 0xb9c4ee402f8032)) (q (w 0x1154261828d0f72 0x4405581f9069e 0xf416740118042 0x14cc0088033004e) (w 0xbc21d801d0032 0xa3201ec00b0046 0x2c011801909fe 0xe7c2d7404b805e)))) (q (q (q (w 0x10ec2cf831d03aa 0x1a40ce804b00b7 0xcc013803d0a9a 0x79407885330022) (w 0x7400c802f0876 0x8a008c0230016 0x4432684970176 0x18410b4019803a)) (q (w 0x64021813b00ae 0x125c011800b026e 0x9e00e80110c9a 0xbe32684970a6d) (w 0x175c18181dd1145 0x1ee42d380590582 0x1c0412f84c705d6 0x96445381a903e2))) (q (q (w 0x67400c80430cae 0x193424b80270c9e 0x2c00e8021026e 0x4431f863d0046) (w 0xcc25c86568033 0x18f431f86490032 0x4600580230022 0x1f1457981430261)) (q (w 0x7f41dd865f002e 0x1aec24b837f0bba 0x8432e86b90d5a 0x8c00580110fbe) (w 0x1244054017803a 0x8c00887df0036 0x13a00cc01d002e 0x13d438e8007800e))))) (q (q (q (q (w 0x1f7c00b801b0032 0x13d438740178022 0xcc35686bb0d8a 0x5c56b80230016) (w 0x5c0284019803a 0x1c3a54017803a 0x6400b84f50e3a 0x2c00887df0066)) (q (w 0xcc48040078046 0x8c003843b052e 0x1e00580110642 0x12b415281e71041) (w 0x296c29a877508e6 0x8409d805700c2 0x5e00583210046 0x1c00880230052))) (q (q (w 0x1a3c2ee4019803a 0xf5c32f80ef00b2 0x6409684c705d6 0x1f7c19080210d5a) (w 0x10c0088023002e 0x66005801d000e 0x247c38f871b07cd 0x7401b81c904b2)) (q (w 0x1f200dc023026e 0x3bc1e081d50866 0xbac1eb82df112a 0x6400d80e5098e) (w 0x10c00b87df01b6 0xc84011801d0042 0xc4003800b0022 0x441908023000e)))) (q (q (q (w 0xffc32740078016 0xbc02180170cae 0x192c31e8137003a 0x8c00880070c7e) (w 0x124c0ce805a802f 0x2774530864f0906 0x18f400b8289052e 0x8c0088321000e)) (q (w 0x20ca003c00b003a 0x200c02c85ab001e 0x27bc04e808f0056 0x8f401083e3004a) (w 0x1e1c343832505e2 0x4dc178823d160e 0xe400380230016 0xe340784007800e))) (q (q (w 0xe6c03580b5051e 0x2654364863f0ade 0x1b5c367853b000e 0x292005c007003a) (w 0x741b8800b000a 0xba432a400b800e 0x18fc4ca86a2801f 0x2e2a008c0070d5a)) (q (w 0x1c4fd40178002 0x107c2708a4c8033 0x461eb80108037 0xf5c5b483d500bd) (w 0x46005801d0022 0x30a010c3310815 0x2612011ca2b00ee 0x1944005811507ae)))))) (q (q (q (q (q (w 0x1c008801d0eb6 0x18c29580348017 0x174324801d0e26 0x18f4005800d0fee) (w 0x1c321863f0c6e 0x4600086550c9a 0x2c0048bb1001d 0x1ec00880010c9a)) (q (w 0x1fe410984e08013 0x1fdc06c80070c7a 0x43fc800b001a 0x172004c009000e) (w 0x4328400f900a 0xea402e40098012 0x1da400481370016 0xd9c5a54011800e))) (q (q (w 0x9659f811d12ee 0x2c004811b0022 0x1c01087868023 0x3a010c00b0236) (w 0x23cc245800f826e 0x2400582b3000e 0x26240dd83d0804f 0x13420a80b712d6)) (q (w 0x20d447a4029800e 0x3ac00388f3089e 0x2c4f7811f0806 0xb5c015828d0052) (w 0xbc411e801d004e 0x2c00482b30022 0x46c01080250042 0x20aa004c00b0012)))) (q (q (q (w 0x32a005cbb1114a 0x190c31e865509de 0x195a008c001000e 0x18fc325863d003e) (w 0x1c099401f8002 0x1fdc1e7807e8043 0x740ce801f0042 0x4600380111586)) (q (w 0x6a45d883cf1055 0x40038827002e 0x7c00d8010803f 0x1e32008c0010c7a) (w 0x514321401f890a 0x2052010c0070002 0xf0c32480550a2a 0x195420f8bb11056))) (q (q (w 0x431f80110c2e 0x5e00e80170042 0x674126855b175d 0x13bc3fb8ac3019a) (w 0x185c12b86550042 0x400d863d0c7e 0x185c00e8017003e 0x431f863d0022)) (q (w 0x9d4023824c8023 0x66c03881cf06a2 0x264060857b0006 0x126402e83b10c32) (w 0x1541cb80130016 0x18dc31e86550c92 0x17400386430c7e 0x4326801d0022))))) (q (q (q (q (w 0xe000826501aa 0xbc408e83c51039 0x4400687f70006 0x4321801d0932) (w 0x6c0d44003800e 0x190c24c800d0fee 0x740088001000e 0x1c00240018006)) (q (w 0x16569817a8007 0x1814405400b847a 0x334002400d800e 0x8f400684f901e2) (w 0x181400480030da6 0x3340bd4005800e 0x4006801c8023 0x4611e8010801b))) (q (q (w 0x3400887df0259 0x740028a5b07aa 0x22a2002c0090002 0x24c240400d800e) (w 0xb4418580b901f2 0x1b4433086ad0ade 0x180400386cf0d92 0x743028003000a)) (q (w 0x360068011800e 0x8a009c0070855 0xf5c20e401787ae 0x1c0098189002e) (w 0x3c4002801d0022 0x209c4054005801a 0x360028001000e 0x2e2fc8ab90015)))) (q (q (q (w 0x8bc01d81d7123d 0x195c3258637165e 0x192400684f50106 0x1c321863f0c7a) (w 0x1400e800b0c9a 0x1d2005c0090002 0x16f43268007104e 0x20c400280070016)) (q (w 0x4dc0038005104e 0xdd407840058002 0x15bc02284a50736 0x1c3648311106e) (w 0x1b3c00480150bbe 0x2e0008005003a 0x14005851d0011 0x1cf41da400b8002))) (q (q (w 0x1b40018499114a 0x1c00e8009002a 0x360058001000a 0xc24c80410ded) (w 0x7404b800b001a 0x240028001000e 0x1b2402980188017 0x2c00e802d0006)) (q (w 0x140008009000e 0x67c23d826e8007 0x147421d8a9b14b6 0x400280090006) (w 0x13fc48780308017 0x1400080030016 0x24e406b40038012 0x195a005c00914c2))))))))) (q (q (w 0x14004800b011a 0xc31f863d0002 0xc00780008007 0x16003801d0c0a) (w 0x1400080150a39 0xfc1f140058012 0x6f40ca826e8017 0x23cc178800b0f5a)) (w 0x1e44002813507ae 0x409b800300ba 0x9000e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h91 h95 h97 h100 h108 h110 h114 h184
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1293 18),(R (R Z2456 u46 46) u176 176),(R Z3925 u96 96)⟩,⟨(R (R Z351 u79 79) u87 87),(R u34 (R u1 Z1666 1) 34),(R Z2800 u114 114),Z4009⟩,⟨(R (R Z665 u79 79) u93 93),(R Z2006 u111 111),Z3075,Z4111⟩,⟨(R u18 Z981 18),(R Z2195 u171 171),Z3491,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1375 91),(R u34 (R u18 Z2561 18) 34),Z3947⟩,⟨(R u65 Z446 65),(R (R Z1794 u97 97) u100 100),Z2897,(R Z4028 u87 87)⟩,⟨Z780,Z2045,(R u63 Z3135 63),Z4129⟩,⟨Z1046,Z2236,Z3661,Z1046⟩⟩,⟨⟨(R u1 Z206 1),Z1440,Z2691,(R Z3967 u79 79)⟩,⟨(R Z533 u27 27),Z1882,(R (R Z2959 u123 123) u125 125),(R Z4062 u93 93)⟩,⟨Z816,Z2093,(R u63 Z3233 63),Z4151⟩,⟨(R u82 Z1115 82),(R u110 Z2357 110),Z3820,(R u82 Z1115 82)⟩⟩,⟨⟨Z287,Z1513,Z2753,(R Z3987 u96 96)⟩,⟨(R Z614 u108 108),(R u98 Z1937 98),Z3001,Z4081⟩,⟨(R u82 Z902 82),(R u110 (R u98 Z2148 98) 110),(R u63 Z3271 63),(R u82 Z902 82)⟩,⟨Z1192,(R u110 Z2377 110),Z3904,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1316 82),(R u110 Z2476 110),Z3931⟩,⟨Z401,(R u34 (R Z1729 u2 2) 34),(R u63 Z2811 63),Z4013⟩,⟨Z671,Z2011,(R Z3093 u188 188),Z4115⟩,⟨(R u82 Z1007 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3500,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1394,Z2624,Z3952⟩,⟨(R u65 Z452 65),(R u34 Z1810 34),(R (R Z2907 u119 119) u128 128),(R Z4032 u87 87)⟩,⟨Z784,Z2052,(R u63 Z3139 63),Z4133⟩,⟨(R Z1074 u93 93),Z2247,Z3670,(R Z1074 u93 93)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1469 u31 31) u157 157),Z2700,(R Z3972 u79 79)⟩,⟨(R u91 Z546 91),Z1893,Z2965,(R Z4067 u96 96)⟩,⟨(R (R Z826 u79 79) u96 96),Z2102,(R u63 Z3238 63),Z4156⟩,⟨Z1132,(R u110 Z2362 110),Z3850,Z1132⟩⟩,⟨⟨Z308,Z1546,Z2768,Z3994⟩,⟨Z619,(R u110 (R u98 Z1949 98) 110),(R Z3015 u114 114),Z4093⟩,⟨(R u82 Z910 82),(R u110 (R u98 Z2161 98) 110),Z3317,(R u82 Z910 82)⟩,⟨Z1227,(R u110 Z2381 110),Z3909,Z1227⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1328 82),Z2511,Z3937⟩,⟨Z405,Z1752,(R u63 Z2820 63),(R (R Z4018 u87 87) u93 93)⟩,⟨Z735,Z2020,(R (R Z3119 u123 123) u128 128),Z4120⟩,⟨(R u82 Z1011 82),Z2224,Z3613,(R u82 Z1011 82)⟩⟩,⟨⟨Z139,Z1412,(R (R Z2642 u119 119) u123 123),Z3958⟩,⟨Z498,Z1866,(R Z2911 u128 128),(R Z4053 u93 93)⟩,⟨Z788,(R Z2060 u100 100),(R (R Z3198 u46 46) u190 190),Z4138⟩,⟨(R u18 Z1081 18),(R (R Z2300 u46 46) u173 173),Z3726,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1500,(R Z2726 u181 181),(R Z3977 u79 79)⟩,⟨(R u91 Z558 91),(R Z1900 u97 97),Z2978,(R Z4071 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2112 u97 97),(R u63 Z3244 63),Z4160⟩,⟨(R (R Z1154 u31 31) u151 151),(R u110 Z2367 110),Z3872,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z316,(R (R Z1550 u93 93) u96 96),Z2782,Z3998⟩,⟨Z624,(R Z1979 u167 167),(R u63 Z3023 63),Z4101⟩,⟨Z936,Z2174,Z3325,Z936⟩,⟨Z1235,(R u63 Z2392 63),Z3915,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u95 (R u91 Z1368 91) 95),(R (R Z2538 u97 97) u114 114),Z3942⟩,⟨(R u1 Z421 1),Z1789,(R u63 Z2826 63),(R Z4023 u87 87)⟩,⟨(R (R Z750 u31 31) u143 143),Z2031,(R u63 Z3125 63),Z4124⟩,⟨Z1032,Z2230,Z3637,Z1032⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u91 Z1428 91),Z2652,(R Z3962 u79 79)⟩,⟨Z517,Z1875,(R Z2938 u185 185),(R Z4057 u93 93)⟩,⟨Z794,Z2083,(R u110 Z3220 110),Z4143⟩,⟨(R u82 Z1107 82),(R u110 Z2311 110),Z3773,(R u82 Z1107 82)⟩⟩,⟨⟨Z244,Z1504,(R (R Z2748 u119 119) u125 125),(R Z3981 u87 87)⟩,⟨(R Z587 u140 140),(R u34 Z1906 34),Z2994,(R Z4076 u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2117,(R u63 Z3267 63),Z4164⟩,⟨Z1187,(R u110 Z2371 110),Z3899,Z1187⟩⟩,⟨⟨Z330,(R (R Z1629 u31 31) u160 160),Z2793,Z4005⟩,⟨Z632,Z1985,(R u63 Z3035 63),Z4106⟩,⟨(R u91 Z963 91),Z2185,Z3422,(R u91 Z963 91)⟩,⟨(R u91 Z1277 91),(R u63 Z2399 63),(R Z3919 u79 79),(R u91 Z1277 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1297 18),(R (R Z2458 u46 46) u176 176),Z3928⟩,⟨(R (R Z352 u79 79) u87 87),(R u34 (R u1 Z1668 1) 34),(R Z2804 u114 114),Z4010⟩,⟨(R (R Z667 u79 79) u93 93),(R (R Z2008 u111 111) u119 119),Z3081,Z4112⟩,⟨(R u82 Z997 82),(R Z2196 u171 171),Z3495,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z118 65),(R u95 (R u91 Z1379 91) 95),Z2594,Z3949⟩,⟨(R u65 Z447 65),(R (R Z1795 u97 97) u100 100),Z2898,(R Z4029 u87 87)⟩,⟨Z781,Z2046,(R u63 Z3136 63),Z4130⟩,⟨Z1059,Z2240,Z3663,Z1059⟩⟩,⟨⟨(R u1 Z207 1),Z1455,(R (R Z2696 u100 100) u114 114),(R Z3969 u79 79)⟩,⟨(R Z536 u27 27),Z1886,(R (R Z2960 u123 123) u125 125),(R Z4063 u93 93)⟩,⟨Z818,Z2094,(R u63 Z3234 63),Z4153⟩,⟨(R u82 Z1120 82),(R u110 Z2358 110),Z3823,(R u82 Z1120 82)⟩⟩,⟨⟨Z288,Z1515,Z2755,(R Z3988 u96 96)⟩,⟨(R Z615 u108 108),(R u110 (R u98 Z1942 98) 110),Z3003,Z4083⟩,⟨(R u82 Z903 82),(R u98 Z2151 98),(R u63 Z3272 63),(R u82 Z903 82)⟩,⟨Z1200,(R u110 Z2378 110),Z3906,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1319 82),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3934⟩,⟨Z402,(R u98 Z1739 98),(R u63 Z2814 63),Z4014⟩,⟨Z674,Z2013,(R Z3096 u188 188),Z4116⟩,⟨(R u82 Z1008 82),(R (R Z2220 u108 108) u123 123),Z3521,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1406,Z2630,Z3955⟩,⟨Z455,(R u34 Z1813 34),(R Z2908 u119 119),(R Z4033 u87 87)⟩,⟨Z785,Z2053,(R u63 Z3140 63),Z4135⟩,⟨(R (R Z1075 u87 87) u93 93),Z2276,Z3703,(R (R Z1075 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1470 u31 31) u157 157),(R Z2721 u181 181),(R Z3973 u79 79)⟩,⟨Z547,Z1894,Z2966,(R Z4068 u96 96)⟩,⟨Z830,Z2103,(R u63 Z3239 63),Z4157⟩,⟨Z1139,(R u110 Z2363 110),Z3854,Z1139⟩⟩,⟨⟨Z309,(R (R Z1547 u93 93) u96 96),Z2776,Z3995⟩,⟨Z620,(R u98 Z1950 98),(R Z3016 u114 114),Z4095⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z2163 98),Z3318,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1229 u87 87) u96 96),(R u63 Z2385 63),Z3912,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1329 82),Z2512,Z3938⟩,⟨(R u1 Z411 1),Z1763,(R u63 Z2821 63),(R (R Z4019 u87 87) u96 96)⟩,⟨(R (R Z747 u31 31) u143 143),Z2021,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4121⟩,⟨(R u82 Z1012 82),Z2226,Z3632,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z164 u2 2),Z1413,(R (R Z2645 u119 119) u123 123),Z3959⟩,⟨(R Z510 u66 66),Z1867,Z2912,(R Z4054 u93 93)⟩,⟨Z789,(R Z2063 u100 100),(R Z3199 u190 190),Z4139⟩,⟨(R u18 Z1087 18),(R Z2302 u173 173),Z3729,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1501,Z2732,(R Z3978 u79 79)⟩,⟨(R Z560 u79 79),(R Z1901 u97 97),Z2989,(R Z4073 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2114 u97 97),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z4161⟩,⟨(R (R Z1155 u31 31) u151 151),(R u110 Z2368 110),Z3895,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z317,Z1617,Z2783,Z3999⟩,⟨Z628,(R Z1982 u167 167),(R u63 Z3024 63),Z4103⟩,⟨(R Z941 u27 27),Z2178,Z3327,(R Z941 u27 27)⟩,⟨Z1242,(R u63 Z2394 63),Z3916,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u91 Z1370 91),(R (R Z2539 u97 97) u114 114),(R Z3943 u87 87)⟩,⟨(R u1 Z423 1),Z1790,Z2829,(R Z4024 u87 87)⟩,⟨Z777,Z2039,(R u63 Z3126 63),Z4125⟩,⟨Z1037,Z2231,Z3639,Z1037⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),(R u91 Z1429 91),Z2678,(R (R Z3963 u79 79) u87 87)⟩,⟨Z519,Z1877,Z2946,(R Z4059 u93 93)⟩,⟨Z796,Z2088,(R u110 Z3223 110),Z4145⟩,⟨(R u82 Z1109 82),Z2320,Z3810,(R u82 Z1109 82)⟩⟩,⟨⟨Z275,Z1507,(R (R Z2750 u119 119) u125 125),(R Z3982 u87 87)⟩,⟨Z597,(R u34 Z1911 34),Z2995,(R Z4077 u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2119 34),(R u63 Z3268 63),Z4165⟩,⟨Z1189,(R u110 Z2374 110),(R Z3900 u87 87),Z1189⟩⟩,⟨⟨Z333,(R (R Z1630 u31 31) u160 160),Z2794,Z4006⟩,⟨Z634,Z1991,(R Z3042 u27 27),Z4108⟩,⟨(R Z966 u87 87),Z2186,Z3427,(R Z966 u87 87)⟩,⟨(R Z1286 u93 93),(R u63 Z2401 63),Z3921,(R Z1286 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),(R (R Z2459 u46 46) u176 176),Z3929⟩,⟨Z353,(R u34 (R u1 Z1669 1) 34),(R Z2805 u114 114),Z4011⟩,⟨(R (R Z668 u79 79) u93 93),(R (R Z2009 u111 111) u119 119),Z3087,Z4113⟩,⟨(R u82 Z999 82),Z2211,Z3496,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1381 91),(R Z2615 u179 179),Z3950⟩,⟨(R u65 Z449 65),(R (R Z1796 u97 97) u100 100),Z2904,(R Z4030 u87 87)⟩,⟨Z782,Z2047,(R u63 Z3137 63),Z4131⟩,⟨(R (R Z1070 u87 87) u93 93),Z2241,Z3665,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u1 Z211 1),Z1456,(R (R Z2697 u100 100) u114 114),(R Z3970 u79 79)⟩,⟨(R u91 Z541 91),Z1888,(R (R Z2961 u123 123) u125 125),(R Z4064 u93 93)⟩,⟨Z821,Z2096,(R u63 Z3235 63),Z4154⟩,⟨(R u82 Z1121 82),(R u110 Z2359 110),Z3847,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1516,Z2761,Z3991⟩,⟨(R Z616 u108 108),(R u98 Z1943 98),Z3004,Z4085⟩,⟨(R u82 Z906 82),(R u98 Z2152 98),(R u63 Z3273 63),(R u82 Z906 82)⟩,⟨Z1202,(R u110 Z2379 110),Z3907,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1323 82),Z2488,Z3935⟩,⟨Z403,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R u63 Z2815 63),Z4015⟩,⟨Z718,Z2017,Z3112,Z4118⟩,⟨(R u82 Z1009 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3553,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1407,Z2636,Z3956⟩,⟨Z486,Z1852,(R (R Z2909 u119 119) u128 128),(R (R Z4050 u93 93) u96 96)⟩,⟨Z786,Z2057,Z3149,Z4136⟩,⟨Z1076,(R (R Z2297 u46 46) u173 173),Z3706,Z1076⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1471 u31 31) u157 157),(R Z2722 u181 181),(R Z3975 u79 79)⟩,⟨(R u91 Z548 91),Z1898,Z2971,(R Z4069 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2106,(R u63 Z3241 63),Z4158⟩,⟨(R (R Z1151 u31 31) u151 151),(R u110 Z2364 110),Z3866,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z310,(R (R Z1548 u93 93) u96 96),Z2779,Z3996⟩,⟨Z621,Z1958,(R Z3017 u114 114),Z4097⟩,⟨Z917,Z2170,Z3321,Z917⟩,⟨(R (R Z1232 u87 87) u96 96),(R u63 Z2388 63),Z3913,(R (R Z1232 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1332 82),Z2525,Z3939⟩,⟨(R u1 Z417 1),Z1769,(R u63 Z2823 63),(R Z4020 u87 87)⟩,⟨(R (R Z748 u31 31) u143 143),Z2025,(R (R Z3121 u108 108) u123 123),Z4122⟩,⟨Z1021,Z2228,Z3633,Z1021⟩⟩,⟨⟨Z172,(R u91 Z1423 91),(R (R Z2646 u119 119) u123 123),Z3960⟩,⟨Z512,Z1872,Z2916,(R Z4055 u93 93)⟩,⟨Z791,Z2064,(R (R Z3200 u46 46) u190 190),Z4140⟩,⟨(R u18 Z1094 18),(R u110 Z2307 110),Z3756,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1502,Z2736,(R Z3979 u79 79)⟩,⟨Z565,(R Z1903 u97 97),Z2991,(R Z4074 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2115 u97 97),(R u63 Z3265 63),Z4162⟩,⟨Z1182,(R u110 Z2369 110),Z3896,Z1182⟩⟩,⟨⟨Z318,Z1620,Z2787,Z4000⟩,⟨Z630,(R Z1983 u167 167),(R u63 Z3029 63),Z4104⟩,⟨(R u91 Z952 91),Z2179,Z3328,(R u91 Z952 91)⟩,⟨(R Z1259 u27 27),(R u63 Z2396 63),Z3917,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u95 (R u91 Z1372 91) 95),(R u34 (R u18 Z2551 18) 34),(R Z3945 u93 93)⟩,⟨(R u1 Z424 1),Z1791,Z2859,(R Z4025 u87 87)⟩,⟨Z778,Z2040,(R u63 Z3127 63),Z4127⟩,⟨Z1038,Z2233,Z3641,Z1038⟩⟩,⟨⟨Z194,(R u91 Z1430 91),Z2680,(R (R Z3965 u79 79) u93 93)⟩,⟨Z525,Z1880,Z2947,(R Z4060 u93 93)⟩,⟨Z797,Z2089,(R (R Z3225 u125 125) u128 128),Z4147⟩,⟨(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3813,(R u82 Z1113 82)⟩⟩,⟨⟨Z276,Z1509,(R Z2751 u125 125),(R Z3985 u93 93)⟩,⟨Z612,(R u98 Z1932 98),Z2997,(R Z4078 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2125 34),(R u63 Z3269 63),Z4166⟩,⟨Z1190,(R u110 Z2375 110),(R Z3902 u93 93),Z1190⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z1631 u31 31) u160 160),Z2795,Z4007⟩,⟨Z651,Z1997,Z3071,Z4109⟩,⟨(R u18 Z971 18),(R Z2191 u171 171),Z3488,(R u18 Z971 18)⟩,⟨Z1288,(R u63 Z2402 63),(R Z3922 u87 87),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1306 18),(R Z2460 u176 176),Z3930⟩,⟨Z387,(R u34 Z1719 34),(R u63 Z2808 63),Z4012⟩,⟨(R (R Z670 u79 79) u93 93),(R (R Z2010 u111 111) u119 119),(R Z3092 u188 188),Z4114⟩,⟨(R u82 Z1000 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3498,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 Z1391 91) u123 123),Z2623,Z3951⟩,⟨(R u65 Z450 65),(R u34 Z1801 34),(R (R Z2906 u119 119) u128 128),(R Z4031 u87 87)⟩,⟨Z783,Z2051,(R u63 Z3138 63),Z4132⟩,⟨(R (R Z1071 u87 87) u93 93),Z2242,Z3668,(R (R Z1071 u87 87) u93 93)⟩⟩,⟨⟨(R u1 Z212 1),Z1467,(R (R Z2699 u100 100) u114 114),(R Z3971 u79 79)⟩,⟨Z542,Z1892,(R (R Z2964 u123 123) u125 125),(R Z4065 u96 96)⟩,⟨(R (R Z824 u79 79) u96 96),Z2100,(R u63 Z3237 63),Z4155⟩,⟨Z1126,(R u110 Z2361 110),Z3848,Z1126⟩⟩,⟨⟨Z300,Z1545,Z2767,Z3993⟩,⟨Z618,(R u110 (R u98 Z1948 98) 110),Z3007,Z4091⟩,⟨(R u82 Z907 82),(R u110 (R u98 Z2160 98) 110),(R u63 Z3274 63),(R u82 Z907 82)⟩,⟨Z1224,(R u110 Z2380 110),Z3908,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1325 82),Z2499,Z3936⟩,⟨Z404,Z1746,(R u63 Z2817 63),Z4016⟩,⟨Z729,Z2019,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4119⟩,⟨(R u82 Z1010 82),(R (R Z2222 u111 111) u123 123),Z3560,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1411,(R (R Z2641 u119 119) u123 123),Z3957⟩,⟨Z497,Z1854,(R (R Z2910 u119 119) u128 128),(R Z4051 u93 93)⟩,⟨Z787,(R Z2059 u100 100),Z3177,Z4137⟩,⟨(R u18 Z1077 18),(R (R Z2299 u46 46) u173 173),Z3725,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1473 u31 31) u157 157),(R Z2724 u181 181),(R Z3976 u79 79)⟩,⟨(R u91 Z554 91),(R Z1899 u97 97),Z2977,(R Z4070 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2109,(R u63 Z3242 63),Z4159⟩,⟨(R (R Z1153 u31 31) u151 151),(R u110 Z2365 110),Z3868,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z314,(R (R Z1549 u93 93) u96 96),Z2781,Z3997⟩,⟨Z622,Z1962,(R u63 Z3019 63),Z4099⟩,⟨Z924,Z2173,Z3323,Z924⟩,⟨(R (R Z1233 u87 87) u96 96),(R u63 Z2390 63),Z3914,(R (R Z1233 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1334 82),(R (R Z2537 u97 97) u114 114),(R Z3940 u79 79)⟩,⟨(R u1 Z420 1),Z1770,(R u63 Z2824 63),(R Z4022 u87 87)⟩,⟨(R (R Z749 u31 31) u143 143),Z2028,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4123⟩,⟨Z1023,Z2229,Z3635,Z1023⟩⟩,⟨⟨Z184,(R u91 Z1424 91),Z2647,(R Z3961 u79 79)⟩,⟨Z513,Z1874,(R Z2933 u185 185),(R Z4056 u93 93)⟩,⟨Z793,Z2076,(R (R Z3201 u46 46) u190 190),Z4141⟩,⟨(R u82 Z1103 82),(R u110 Z2309 110),Z3769,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1503,(R (R Z2747 u119 119) u125 125),(R Z3980 u79 79)⟩,⟨Z575,Z1905,Z2992,(R Z4075 u96 96)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2116 u97 97),(R u63 Z3266 63),Z4163⟩,⟨Z1184,(R u110 Z2370 110),(R Z3897 u79 79),Z1184⟩⟩,⟨⟨Z320,(R (R Z1628 u31 31) u160 160),Z2788,Z4003⟩,⟨Z631,(R Z1984 u167 167),(R u63 Z3030 63),Z4105⟩,⟨Z953,Z2180,Z3357,Z953⟩,⟨(R u91 Z1265 91),(R u63 Z2398 63),Z3918,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u95 (R u91 Z1373 91) 95),(R u34 (R u18 Z2560 18) 34),(R Z3946 u96 96)⟩,⟨(R u65 Z443 65),Z1792,Z2875,(R Z4026 u87 87)⟩,⟨Z779,Z2041,(R u63 Z3128 63),Z4128⟩,⟨Z1043,Z2235,Z3651,Z1043⟩⟩,⟨⟨(R u1 Z205 1),Z1436,Z2682,(R (R Z3966 u79 79) u96 96)⟩,⟨Z530,Z1881,Z2948,(R Z4061 u93 93)⟩,⟨Z814,Z2091,(R u63 Z3232 63),Z4149⟩,⟨(R u82 Z1114 82),(R u110 Z2356 110),Z3817,(R u82 Z1114 82)⟩⟩,⟨⟨Z277,Z1510,(R (R Z2752 u119 119) u125 125),(R Z3986 u93 93)⟩,⟨(R Z613 u108 108),(R u110 (R u98 Z1936 98) 110),Z2998,Z4079⟩,⟨(R u82 Z901 82),(R u34 Z2131 34),(R u63 Z3270 63),Z4167⟩,⟨Z1191,(R u110 Z2376 110),(R Z3903 u96 96),Z1191⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R u34 (R u1 Z1663 1) 34),Z2799,Z4008⟩,⟨Z653,(R (R Z2005 u111 111) u119 119),Z3074,Z4110⟩,⟨(R u18 Z972 18),(R Z2193 u171 171),Z3489,(R u18 Z972 18)⟩,⟨(R u18 Z1290 18),Z2435,(R Z3924 u93 93),(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
