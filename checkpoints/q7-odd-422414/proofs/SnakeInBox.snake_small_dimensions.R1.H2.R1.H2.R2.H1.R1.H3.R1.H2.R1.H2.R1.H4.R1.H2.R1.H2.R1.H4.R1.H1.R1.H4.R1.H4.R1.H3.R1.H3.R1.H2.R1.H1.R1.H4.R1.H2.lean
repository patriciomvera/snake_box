import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685058197) (lf 136905372803273) (lf 16644333688)) (node (lf 114910844690577) (lf 1630279) (lf 133605898215603) (lf 16241279077)) (node (lf 103914386137229) (lf 1008921229187940496) (lf 1056863) (lf 103914386137229)) (node (lf 11879653543) (lf 68725987057693) (lf 133050571571216) (lf 11879653543))) (node (node (lf 11208351879) (lf 66524279136297) (lf 129758144315562) (lf 475190)) (node (lf 14161240211) (lf 1712329) (lf 139104933028053) (lf 14161240211)) (node (lf 18144022470673) (lf 1745107) (lf 3227907) (lf 18144022470673)) (node (lf 3288703019) (lf 139103053652125) (lf 136349643374616) (lf 3288703019))) (node (node (lf 9597722763) (lf 549472143847866410) (lf 1135037413930401964) (lf 15704342586)) (node (lf 47830836371475) (lf 15906480331) (lf 7986798647) (lf 47830836371475)) (node (lf 123705863905425) (lf 118211594469526) (lf 3293509) (lf 123705863905425)) (node (lf 495421800352890894) (lf 123709823778976) (lf 286750) (lf 495421800352890894))) (node (node (lf 774704907479523466) (lf 1548473) (lf 132506789224625) (lf 123159664394326)) (node (lf 6789122479188201341064) (lf 1712209) (lf 8255266875) (lf 6789122479188201341064)) (node (lf 1482925) (lf 16711753881) (lf 3219847) (lf 1482925)) (node (lf 32439284424723) (lf 4353927053985891008550) (lf 1335342) (lf 32439284424723)))) (node (node (node (lf 1204363) (lf 31339772796967) (lf 1117024664621465800) (lf 475182)) (node (lf 7674638256168252850312) (lf 127008023060679) (lf 1099011914909499570) (lf 136354877866086)) (node (lf 8117288054694580748428) (lf 12470512450370236071954) (lf 974959) (lf 8117288054694580748428)) (node (lf 15637815465) (lf 15101304989) (lf 10200793112) (lf 15637815465))) (node (node (lf 13356032135) (lf 136901614280857) (lf 62129722712109) (lf 15033172022)) (node (lf 86321931657363) (lf 15638012041) (lf 1135043461982863540) (lf 86321931657363)) (node (lf 53328528793617) (lf 2007253) (lf 3178773) (lf 53328528793617)) (node (lf 11611234445) (lf 6376054863) (lf 10469359644) (lf 11611234445))) (node (node (lf 10403045515) (lf 1548349) (lf 7584211023) (lf 16912449594)) (node (lf 118207768879251) (lf 14027432077) (lf 4722911483303528562744) (lf 118207768879251)) (node (lf 352291) (lf 15101255881) (lf 3342667) (lf 352291)) (node (lf 62125695688745) (lf 106994141352965631956762658) (lf 475166) (lf 62125695688745))) (node (node (lf 43432789811215) (lf 1515681) (lf 132506990543024) (lf 131955757547606)) (node (lf 32437673615371) (lf 53331750412305) (lf 4722929499901061201980) (lf 32437673615371)) (node (lf 56628540153895) (lf 1117015867118911640) (lf 9663963152) (lf 56628540153895)) (node (lf 98968060313746) (lf 127558852591782) (lf 1335354) (lf 98968060313746)))) (node (node (node (lf 1006706695) (lf 30239992635415) (lf 1925227) (lf 15033172014)) (node (lf 5570224147) (lf 126457260597382) (lf 68727597867093) (lf 136355146301546)) (node (lf 18144022454287) (lf 16309215443) (lf 8658067569) (lf 18144022454287)) (node (lf 1400875) (lf 14832738461) (lf 10201022488) (lf 1400875))) (node (node (lf 110511187435657) (lf 136901614182553) (lf 139104127639757) (lf 16107044918)) (node (lf 954862087519248530) (lf 13758980235) (lf 8121147507) (lf 954862087519248530)) (node (lf 53328528744465) (lf 1761367) (lf 3260711) (lf 53328528744465)) (node (lf 15906250925) (lf 576514084926357584) (lf 117658213859356) (lf 15906250925))) (node (node (lf 13624369291) (lf 12685058205) (lf 7449960495) (lf 14362001486)) (node (lf 252219172996694036) (lf 8707854109071898132620) (lf 136905641238713) (lf 252219172996694036)) (node (lf 1400995) (lf 14430052505) (lf 3318163) (lf 1400995)) (node (lf 132503030833297) (lf 133056343859362) (lf 15033171998) (lf 132503030833297))) (node (node (lf 43433863536647) (lf 614467) (lf 67627817787443) (lf 15033213024)) (node (lf 1286173) (lf 132506252353741) (lf 139104127525053) (lf 1286173)) (node (lf 88859811084653856798556166) (lf 14765670554) (lf 9664151568) (lf 88859811084653856798556166)) (node (lf 3825639475) (lf 66527500755017) (lf 15033172003) (lf 3825639475)))) (node (node (node (lf 4764917767) (lf 531455546046595094) (lf 130307900334283) (lf 16107044910)) (node (lf 10403111059) (lf 14027399367) (lf 136905641320629) (lf 138554572243056)) (node (lf 423355959239426062) (lf 1089988771796639890) (lf 8657969249) (lf 423355959239426062)) (node (lf 90068884532266470469812234) (lf 139103322218701) (lf 126454038577176) (lf 90068884532266470469812234))) (node (node (lf 1812062219) (lf 32439015923739) (lf 139104396091565) (lf 639034)) (node (lf 30238650343447) (lf 6241755211) (lf 7986896999) (lf 30238650343447)) (node (lf 10805813393) (lf 531476438915268630) (lf 3350935) (lf 10805813393)) (node (lf 61026049777679) (lf 576514084926259232) (lf 131951865233436) (lf 61026049777679))) (node (node (lf 95118293082253) (lf 16980091037) (lf 1974385) (lf 16107044942)) (node (lf 101715094446217) (lf 4058707078566841499718) (lf 8389615723) (lf 101715094446217)) (node (lf 1384611) (lf 16711852185) (lf 3309929) (lf 1384611)) (node (lf 16174686353) (lf 1892455) (lf 16107044894) (lf 16174686353))) (node (node (lf 114910844559503) (lf 1679561) (lf 4501537041969656250418) (lf 133055940280416)) (node (lf 86322065875085) (lf 123709085524113) (lf 139104060407996) (lf 86322065875085)) (node (lf 1384489) (lf 68725987057749) (lf 9664503824) (lf 1384489)) (node (lf 12148170901) (lf 132506789404873) (lf 15704809578) (lf 12148170901))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 136905372803241) (lf 16912449571)) (node (lf 6493974569610265067656) (lf 47834058006599) (lf 134156727894226) (lf 128658296356966)) (node (lf 121508719730837) (lf 1080978823225868432) (lf 1007735) (lf 121508719730837)) (node (lf 12416524455) (lf 15101305045) (lf 136349106503696) (lf 12416524455))) (node (node (lf 13355835527) (lf 66524279136281) (lf 129207784521898) (lf 548918)) (node (lf 14161436819) (lf 15638077641) (lf 139104933028021) (lf 14161436819)) (node (lf 53328528793629) (lf 14832804051) (lf 3293443) (lf 53328528793629)) (node (lf 4094042157) (lf 6510338135) (lf 138548666662936) (lf 4094042157))) (node (node (lf 10403029131) (lf 549472143847866394) (lf 1135039063399170220) (lf 16107044922)) (node (lf 30238650327047) (lf 13758980237) (lf 7986667575) (lf 30238650327047)) (node (lf 15100813465) (lf 15101255893) (lf 3342661) (lf 15100813465)) (node (lf 1450033) (lf 1859683) (lf 1335326) (lf 1450033))) (node (node (lf 918828891648401546) (lf 1548465) (lf 132506990739664) (lf 14362124374)) (node (lf 1269787) (lf 53331750412365) (lf 2072701) (lf 1269787)) (node (lf 98967590600866) (lf 1117015867253227720) (lf 83572547584016) (lf 98967590600866)) (node (lf 63225878470707) (lf 128108608643271) (lf 442403) (lf 63225878470707)))) (node (node (node (lf 1335435) (lf 31339772796951) (lf 1080992019110232232) (lf 548910)) (node (lf 7674638256168252833928) (lf 127007083520135) (lf 133605831098546) (lf 138553901154406)) (node (lf 8117414157133615939732) (lf 14430150867) (lf 974943) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 16980353237) (lf 10939990040) (lf 15637881001))) (node (node (lf 84122371432583) (lf 12416524441) (lf 139104396091627) (lf 827446)) (node (lf 99516339658901) (lf 1663051) (lf 1117027414004367540) (lf 99516339658901)) (node (lf 18143888220177) (lf 1745045) (lf 3178789) (lf 18143888220177)) (node (lf 15906218155) (lf 6376054815) (lf 10469425180) (lf 15906218155))) (node (node (lf 11476787339) (lf 68723570860085) (lf 7584210991) (lf 639043)) (node (lf 118207768879239) (lf 15906611405) (lf 576527280676700216) (lf 118207768879239)) (node (lf 417827) (lf 16711950551) (lf 3162451) (lf 417827)) (node (lf 62125695688721) (lf 106994141370980030466244642) (lf 548894) (lf 62125695688721))) (node (node (lf 43433863553039) (lf 1450145) (lf 132506722107568) (lf 133055269191766)) (node (lf 10537361555) (lf 62127843434513) (lf 4722929499900524331068) (lf 10537361555)) (node (lf 30239724199943) (lf 14832787659) (lf 10939924496) (lf 30239724199943)) (node (lf 133052988022946) (lf 127008761233574) (lf 1335374) (lf 133052988022946)))) (node (node (node (lf 1543626759) (lf 65424633258023) (lf 4501501009324950700106) (lf 827438)) (node (lf 3422773267) (lf 1646665) (lf 68727597867061) (lf 138554169589866)) (node (lf 17044242358287) (lf 14430134419) (lf 8658067553) (lf 17044242358287)) (node (lf 32438747504683) (lf 16980353181) (lf 10201186328) (lf 32438747504683))) (node (node (lf 110512261177481) (lf 1116994424494424216) (lf 139104127639725) (lf 16241279030)) (node (lf 1237015) (lf 15772246155) (lf 8121147495) (lf 1237015)) (node (lf 88521223381137) (lf 65426780905495) (lf 3309863) (lf 88521223381137)) (node (lf 15906349229) (lf 436900847076114464) (lf 123155772080156) (lf 15906349229))) (node (node (lf 13624500363) (lf 16980091061) (lf 7449927759) (lf 15033172046)) (node (lf 84122774184073) (lf 61028331806791) (lf 16712114361) (lf 84122774184073)) (node (lf 1466531) (lf 16711868569) (lf 3309923) (lf 1466531)) (node (lf 11879653521) (lf 133056612294818) (lf 827422) (lf 11879653521))) (node (node (lf 43433863667727) (lf 680003) (lf 63228563054643) (lf 126458870415456)) (node (lf 3394471143134332141588) (lf 123709085556881) (lf 139104597410012) (lf 3394471143134332141588)) (node (lf 127004935774343) (lf 14765605018) (lf 9664315408) (lf 127004935774343)) (node (lf 4279914871868140961812) (lf 66527500754985) (lf 15033720928) (lf 4279914871868140961812)))) (node (node (node (lf 10134560903) (lf 531454995955236886) (lf 130307900137643) (lf 16241279022)) (node (lf 12013723795) (lf 1646791) (lf 139104664576213) (lf 136355683172466)) (node (lf 423355409148067854) (lf 1744981) (lf 3162371) (lf 423355409148067854)) (node (lf 129204227498123) (lf 123709890863261) (lf 128653061865496) (lf 129204227498123))) (node (node (lf 5033287691) (lf 67623924949035) (lf 132507057627309) (lf 14362001466)) (node (lf 47830836387863) (lf 6241787981) (lf 7986896983) (lf 47830836387863)) (node (lf 123705863938193) (lf 4353854987594686316566) (lf 3178821) (lf 123705863938193)) (node (lf 495422350444281894) (lf 15101305041) (lf 133051376877596) (lf 495422350444281894))) (node (node (lf 112710479126669) (lf 139100905971869) (lf 132507057856721) (lf 16241279054)) (node (lf 10268876937) (lf 4058707078566841499662) (lf 8389615675) (lf 10268876937)) (node (lf 1482915) (lf 16711950537) (lf 3285391) (lf 1482915)) (node (lf 1080961228892078224) (lf 4353927054535982596166) (lf 16241279006) (lf 1080961228892078224))) (node (node (lf 97316510998665) (lf 1745097) (lf 134706483716307) (lf 136354475212896)) (node (lf 103914386186389) (lf 132505178546321) (lf 1056891) (lf 103914386186389)) (node (lf 3825541159) (lf 53332555767837) (lf 126453501706256) (lf 3825541159)) (node (lf 16443154611) (lf 132506789404841) (lf 16107462768) (lf 16443154611))))) (node (node (node (node (lf 1204359) (lf 16443154581) (lf 132506789159081) (lf 16912769148)) (node (lf 7674566190327676371080) (lf 56630687948871) (lf 134156727894194) (lf 131956831289446)) (node (lf 121508719730829) (lf 1728595) (lf 1007727) (lf 121508719730829)) (node (lf 11342766217) (lf 15101305037) (lf 138548129792016) (lf 11342766217))) (node (node (lf 11208417415) (lf 12416622745) (lf 1941613) (lf 639030)) (node (lf 1220629) (lf 1908937) (lf 139104664330421) (lf 1220629)) (node (lf 18144022437905) (lf 16443416787) (lf 3326211) (lf 18144022437905)) (node (lf 11879686315) (lf 6510338127) (lf 10469228572) (lf 11879686315))) (node (node (lf 11476770955) (lf 549472143847800858) (lf 7584211051) (lf 16241279034)) (node (lf 47830836371463) (lf 14832771277) (lf 2039929) (lf 47830836371463)) (node (lf 15100813457) (lf 16711868629) (lf 3211591) (lf 15100813457)) (node (lf 26941189365777) (lf 63229100089443) (lf 376862) (lf 26941189365777))) (node (node (lf 918828892453707914) (lf 1548449) (lf 132506990739632) (lf 126458199326806)) (node (lf 32437673631771) (lf 53331750412361) (lf 4722929499901061333084) (lf 32437673631771)) (node (lf 1368103) (lf 1008923978503880856) (lf 85771570872336) (lf 1368103)) (node (lf 92487031319405306755432466) (lf 127558852821190) (lf 1335350) (lf 92487031319405306755432466)))) (node (node (node (lf 1335443) (lf 31339772698647) (lf 1117020816129196200) (lf 639022)) (node (lf 1204243) (lf 127008023044231) (lf 2007157) (lf 131957099724906)) (node (lf 8117414157133615939724) (lf 133605092925651) (lf 576527830432464990) (lf 8117414157133615939724)) (node (lf 15637749897) (lf 14832803997) (lf 10200924184) (lf 15637749897))) (node (node (lf 92919001325703) (lf 16711622825) (lf 132507057873101) (lf 15435874358)) (node (lf 117108525703317) (lf 12175328511995280900106) (lf 1135041812513849524) (lf 117108525703317)) (node (lf 53328528777241) (lf 16443482325) (lf 3309861) (lf 53328528777241)) (node (lf 12685025453) (lf 6375989279) (lf 10469457948) (lf 12685025453))) (node (node (lf 13624270987) (lf 68723570860077) (lf 7449960551) (lf 14362001475)) (node (lf 83573018345606) (lf 14832738445) (lf 576527280676601912) (lf 83573018345606)) (node (lf 811043) (lf 15101255833) (lf 3277139) (lf 811043)) (node (lf 11879686289) (lf 133606435250403) (lf 639006) (lf 11879686289))) (node (node (lf 25840603750411) (lf 103366442483872) (lf 1085497268139327664) (lf 136353804124246)) (node (lf 10537361547) (lf 62128917192777) (lf 139104664527069) (lf 10537361547)) (node (lf 56628540203047) (lf 14161633435) (lf 9664053264) (lf 56628540203047)) (node (lf 133052920774802) (lf 1908841) (lf 14362001443) (lf 133052920774802)))) (node (node (node (lf 2617368583) (lf 531455546046693414) (lf 4501501009324950700074) (lf 15435874350)) (node (lf 10403094675) (lf 7047094345) (lf 139104933028083) (lf 133057014022256)) (node (lf 423355959239458838) (lf 133605092909203) (lf 8658034801) (lf 423355959239458838)) (node (lf 32438747488267) (lf 139103322218709) (lf 117657945423896) (lf 32438747488267))) (node (node (lf 110512261243017) (lf 33539064487979) (lf 130307900154029) (lf 16643981366)) (node (lf 17044108140563) (lf 128656552321162) (lf 8121147479) (lf 17044108140563)) (node (lf 10805813401) (lf 531476438915366982) (lf 3309867) (lf 10805813401)) (node (lf 15906218125) (lf 576514084926357536) (lf 126454307012636) (lf 15906218125))) (node (node (lf 86321394720907) (lf 12684992669) (lf 7449927727) (lf 15435874382)) (node (lf 101715094462613) (lf 44535523106831) (lf 136905574121656) (lf 101715094462613)) (node (lf 1859747) (lf 16711950549) (lf 3342691) (lf 1859747)) (node (lf 16174686377) (lf 827491) (lf 15435874334) (lf 16174686377))) (node (node (lf 1187857) (lf 811075) (lf 4501537042520553046066) (lf 128657893703776)) (node (lf 88521223397517) (lf 132505178579089) (lf 139104597409980) (lf 88521223397517)) (node (lf 92370185240710) (lf 14094516378) (lf 117657408552976) (lf 92370185240710)) (node (lf 12416622771) (lf 108807456308923179341512744) (lf 15436374118) (lf 12416622771)))) (node (node (node (lf 13355786375) (lf 1515577) (lf 129758144512202) (lf 16643981358)) (node (lf 14161207443) (lf 15638012103) (lf 139104664576181) (lf 138554706460786)) (node (lf 1318945) (lf 6241820755) (lf 3187075) (lf 1318945)) (node (lf 94569476931722) (lf 139103322218653) (lf 131951596797976) (lf 94569476931722))) (node (node (lf 2885902347) (lf 67623924949019) (lf 139104127393965) (lf 15033172026)) (node (lf 47832447000599) (lf 14027432139) (lf 7986896951) (lf 47832447000599)) (node (lf 15100813469) (lf 14430134471) (lf 3195205) (lf 15100813469)) (node (lf 495422350444281870) (lf 15101304993) (lf 136349911810076) (lf 495422350444281870))) (node (node (lf 112711552868493) (lf 139100905906333) (lf 132507057856689) (lf 16643981390)) (node (lf 12416393365) (lf 4058707078566841466894) (lf 8255332459) (lf 12416393365)) (node (lf 1417385) (lf 15101141145) (lf 3252619) (lf 1417385)) (node (lf 1466419) (lf 4353927054535982596134) (lf 16643981342) (lf 1466419))) (node (node (lf 97317584773261) (lf 1745101) (lf 134706483716275) (lf 138553498501216)) (node (lf 103914386186381) (lf 132506252353681) (lf 1056887) (lf 103914386186381)) (node (lf 2751782921) (lf 68725987057741) (lf 128652524994576) (lf 2751782921)) (node (lf 12685090997) (lf 136904835915977) (lf 16241279011) (lf 12685090997))))) (node (node (node (node (lf 1335431) (lf 9002857885867424759956) (lf 136904835670185) (lf 442414)) (node (lf 7674638247921714299016) (lf 98531217821732469624815622) (lf 134156727763122) (lf 133056342933606)) (node (lf 6936696433977169445004) (lf 63227757764691) (lf 1007711) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 16980386013) (lf 85772107743256) (lf 15637749927))) (node (node (lf 13355901063) (lf 16711622837) (lf 68727060930667) (lf 14362001462)) (node (lf 10182981059645553156114) (lf 1646729) (lf 1135043461982863572) (lf 10182981059645553156114)) (node (lf 53328528793625) (lf 1810645) (lf 3350935) (lf 53328528793625)) (node (lf 12684992683) (lf 6510338079) (lf 10940022812) (lf 12684992683))) (node (node (lf 13624254603) (lf 549471593488007194) (lf 7584211047) (lf 16643981370)) (node (lf 47832447049751) (lf 15906513101) (lf 576527280676700264) (lf 47832447049751)) (node (lf 319523) (lf 14430150809) (lf 3244363) (lf 319523)) (node (lf 62125695688749) (lf 106993846205060452603936802) (lf 442398) (lf 62125695688749))) (node (node (lf 25840603766799) (lf 1515697) (lf 1085497268139327664) (lf 128657222615126)) (node (lf 32437673615379) (lf 62128917192783) (lf 4722929499901061333052) (lf 32437673615379)) (node (lf 30239724216359) (lf 1117010369560772760) (lf 9663922192) (lf 30239724216359)) (node (lf 133602810945683) (lf 127558852821158) (lf 475171) (lf 133602810945683)))) (node (node (node (lf 89070240874630) (lf 65424767508519) (lf 1117024664621220008) (lf 14362001454)) (node (lf 1812127763) (lf 117661167575174) (lf 68727597867123) (lf 133056611369066)) (node (lf 8117414157133615890572) (lf 16309199059) (lf 8658067577) (lf 8117414157133615890572)) (node (lf 8560118009301034123400) (lf 16980353229) (lf 10200989720) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 16711622809) (lf 132507057873069) (lf 15704342582)) (node (lf 954862087250813074) (lf 15772262603) (lf 1135043461982617780) (lf 954862087250813074)) (node (lf 53328528777233) (lf 14832803989) (lf 3326245) (lf 53328528777233)) (node (lf 11879686285) (lf 1843297) (lf 10469621788) (lf 11879686285))) (node (node (lf 11476885643) (lf 68723570860061) (lf 7449960527) (lf 16241279043)) (node (lf 117657878806662) (lf 15906480269) (lf 16712114409) (lf 117657878806662)) (node (lf 1368227) (lf 16711868617) (lf 3342675) (lf 1368227)) (node (lf 16174686381) (lf 128658297348258) (lf 14362001438) (lf 16174686381))) (node (node (lf 25840603750407) (lf 581699) (lf 1990771) (lf 138552827412566)) (node (lf 85772310036618) (lf 62128917192721) (lf 139104664527037) (lf 85772310036618)) (node (lf 88858040197222780681601030) (lf 14765670602) (lf 9664118800) (lf 88858040197222780681601030)) (node (lf 1482805) (lf 66528037642343) (lf 14362632278) (lf 1482805)))) (node (node (node (lf 4764852231) (lf 531455546046693398) (lf 4501501009324950503466) (lf 15704342574)) (node (lf 14161191059) (lf 468418346611163144) (lf 136905641320661) (lf 136355548954736)) (node (lf 423355959239458830) (lf 16309182611) (lf 8658034785) (lf 423355959239458830)) (node (lf 58827831894059) (lf 123709890928797) (lf 123155503644696) (lf 58827831894059))) (node (node (lf 900812294115631238) (lf 67624059232307) (lf 139104396091597) (lf 16912449590)) (node (lf 17044108140551) (lf 1679437) (lf 8121147447) (lf 17044108140551)) (node (lf 123705863938201) (lf 531476438915366934) (lf 3309875) (lf 123705863938201)) (node (lf 61026049810471) (lf 4722803383716721328160) (lf 128653330300956) (lf 61026049810471))) (node (node (lf 112710479093899) (lf 16980091053) (lf 7449731119) (lf 15704342606)) (node (lf 10268893333) (lf 61028331806735) (lf 8389615731) (lf 10268893333)) (node (lf 10773348927599370633250) (lf 15101239449) (lf 3211625) (lf 10773348927599370633250)) (node (lf 132503030800529) (lf 860261) (lf 15704342558) (lf 132503030800529))) (node (node (lf 97316511015053) (lf 11953940565911115726914) (lf 4501537042520552914994) (lf 131956428636256)) (node (lf 103914654638235) (lf 132506252353737) (lf 139104597278908) (lf 103914654638235)) (node (lf 126455045701766) (lf 1810525) (lf 123154966773776) (lf 126455045701766)) (node (lf 12685058227) (lf 136905372803303) (lf 15704342563) (lf 12685058227)))) (node (node (node (lf 10134610055) (lf 66524279136309) (lf 129758144512170) (lf 16912449582)) (node (lf 12013756563) (lf 13490512009) (lf 134706483601589) (lf 138555109113976)) (node (lf 18144022470681) (lf 7852433491) (lf 3195139) (lf 18144022470681)) (node (lf 1053936882281627786) (lf 139103053717661) (lf 133051108442136) (lf 1053936882281627786))) (node (node (lf 5033385995) (lf 67623924883483) (lf 1080994218401956012) (lf 15435874362)) (node (lf 30238650327059) (lf 14832738507) (lf 7986798679) (lf 30238650327059)) (node (lf 10805780625) (lf 118211661586583) (lf 3260741) (lf 10805780625)) (node (lf 495422350444249102) (lf 15101206689) (lf 138548935098396) (lf 495422350444249102))) (node (node (lf 112711552966797) (lf 1135011022027194524) (lf 132507057660081) (lf 16912449614)) (node (lf 12416393353) (lf 4058707078016750108686) (lf 8255332411) (lf 12416393353)) (node (lf 1482921) (lf 16711950489) (lf 3187075) (lf 1482921)) (node (lf 32439284441139) (lf 4353927054535982366758) (lf 16912449566) (lf 32439284441139))) (node (node (lf 114910844559501) (lf 14228750536) (lf 134706483585203) (lf 15704342629)) (node (lf 103914654638221) (lf 1080987069898653896) (lf 1056879) (lf 103914654638221)) (node (lf 7046897705) (lf 53332555702301) (lf 131951059927056) (lf 7046897705)) (node (lf 16443187381) (lf 136904835915945) (lf 16241680498) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a862bb81cb0c21 0xb9c22483a505b1 0x1a9622486548d47 0x1a12353c2a104fd) (w 0x115430c46a58d4a 0x6f2352c6a5088e 0x5b41f046a980ce 0x1ab61e683e48d57)) (q (w 0x103a357c35104fd 0xaf435346b1830e 0x1ad614083348d67 0x107235bc16d0375) (w 0x4c41dc46b988f6 0x113434246bb85de 0x12d430746bd888a 0x130c31a46bf8c3a))) (q (q (w 0x12dc31346c1896a 0x18b2361c6c10cda 0x1a22362c4b3096e 0x1b1636286350982) (w 0x12ba363c1970379 0xfbc1ef46c983fe 0x1b361f784cc8d97 0x49c367c0b90231)) (q (w 0x1b4e0fa81e88da3 0x43236ac42b08c5 0xc8435946d784b2 0xdcc1b883c10db3) (w 0x1b7624a84868db7 0x177a36fc2590c91 0x3b400746e184b2 0x3a371c5e901d6)))) (q (q (q (w 0x17a400745f38be6 0xe641ca827e8bd3 0x1abe1a386ae8dcb 0x1942373c3870db5) (w 0x173a374c5cd0756 0x1ba637483ad0752 0xe1c1e086b306dd 0x197425b86248dd7)) (q (w 0x171c26185ce8ddb 0x17962f2800e8ddf 0x13a2378c38f04fd 0x17bc0b146f389ae) (w 0x1bd629d82768bdf 0x1772302c60502c5 0x1b0a37bc5cf096a 0x177237cc34d06be))) (q (q (w 0x11242e646fb896e 0x11541fa46fd8bb2 0x149c29746ff8896 0x12dc33d452782ae) (w 0x1254242452f8c52 0x1c0e1e6841e8e03 0x19ea382c50f0bbd 0x1772383c5130a1e)) (q (w 0x19ea384c5d10a2e 0x11a2385c5150a32 0x145c31a470d886e 0xfdc30c470f8c52) (w 0x14442ce47118c2a 0x40c05847138b46 0x1712058c201065e 0xeac30742018232))))) (q (q (q (q (w 0xeb42e2432f8b8a 0x114c2e647158c1a 0x113c2eb47178baa 0xeb432e47198b9a) (w 0x1784007471b8bba 0x17ae2f5800e8e3b 0x1a2238fc3910211 0x118a390c6730a2e)) (q (w 0x61c23547238876 0x111c34647258302 0x3942da4727889a 0x1a5a394c63f0baa) (w 0x1c2e38586770a2e 0x1cae15082a508d5 0x1cb634684510c31 0x1cb422584450c2d))) (q (q (w 0x14421083d28e5b 0x184422886748e5f 0x69c0d984208e63 0x1cd616384428e67) (w 0x91239bc48f0995 0x1cee1278739832e 0x1cf60ae81610465 0x1cfe0b680670381)) (q (w 0x11023a0c1e30485 0x1d0e2358465058e 0x11d23a2c30b04fd 0x70c0de474783c6) (w 0x1b3628086cc8e93 0x146a3a5c1e30435 0x55c000852b0abe 0x13261f684c88e9b)))) (q (q (q (w 0xda3a7c48f0bb9 0x1d3c2ef4037854e 0x1d4612786f28e9f 0x146e28e851b0001) (w 0x13aa28ec2230995 0x123c23b44eb884e 0x1d560f182408ea7 0x18723abc1dd042d)) (q (w 0x7023acc647032e 0x5541e8475b82da 0x13c028842287a3 0x12c02684228ebb) (w 0x1d7e0b681be8097 0x11d23b0c42b083d 0xe9c2e64763891a 0xeb42e84765874a))) (q (q (w 0x8523b2c7650ca6 0x10ac279476783c6 0x1dae0e581ba8ed3 0xdbc378c38b0de1) (w 0x1dbe19484aa8edb 0x88c3b8c0b9042d 0x13e410184f28ee7 0x1dde0e980828eeb)) (q (w 0x13e222fc45f087d 0xfe42314779884a 0x1df619684f88ef7 0x14ec2a5c55f0a95) (w 0x157e247865e8a77 0x9fa366c50b0d99 0xc8413f477f8536 0x1e0e18883748f03)))))) (q (q (q (q (q (w 0x9fa3c2c38506e5 0xe141b74787870a 0x9401483408f13 0x1e36193827e8f17) (w 0x9fa3c7c2c50542 0xa6c14847918692 0x11a40c4840c8523 0xca413f479388c6)) (q (w 0x1e5e02882b48f2b 0xdc23c8c3430f21 0x9fa3ccc27f064e 0xafc1b8479b86b6) (w 0x1e7e1c287908f3b 0xdba3c3c3830f0d 0x1ac0de47a18642 0x1e960b683dc8f47))) (q (q (w 0x132a2c5c58b001d 0x7843a647a7891a 0x56400747a983be 0x1eae17b827e82b3) (w 0x1eb613c827d06cd 0x13ca3d7c2a10781 0x5b410d47b18652 0xce019827e8f67)) (q (w 0x1ed630683a50c21 0xee23dbc29b051d 0xabc1b947b985de 0xcb424147bb871e) (w 0x1efe18783710f7b 0x141e28384fb0769 0xd023e0c38709ed 0x19c2b747c38536)))) (q (q (q (w 0x1e741ba47c58c0e 0x1f1e25b851c8f3b 0x4523e4c09f01dd 0xf023e5c3ab0176) (w 0x14323e6c14505e6 0xa641f447cf8962 0xf3424147d18546 0x1f5607287ca8fa7)) (q (w 0xdba3ebc1b309e5 0x12aa3cbc3710f2e 0x11023ecc1fb08fe 0x75423247db8596) (w 0x112417382da8fbb 0x111421384128fbf 0xfdc235441389b2 0x1f8e3e281188fc3))) (q (q (w 0x1f961ae835704fd 0x1eaa3f3c3550f35 0x6c43ed47ab85e2 0x45a3f4c46b08c6) (w 0x39408a47eb80d2 0x158c09085868fdb 0x1fc622b850c8fdf 0xce23f9c4310839)) (q (w 0x1a408c47f5817a 0x1fe606381148fef 0xee23fdc3fb07cd 0xddc1da47fd85ca) (w 0x2006093858c8fff 0x1432401c3810769 0x9da402c61508a6 0x136c28645438a86))))) (q (q (q (q (w 0x202601580e0900f 0x58c22181730ff5 0x1fee08e811482e7 0x1064405c3290905) (w 0x203e17083b0901b 0xdba408c8070c11 0x202a406c80d064e 0x1f9c308480b879a)) (q (w 0x2056288850c9027 0x205e2c680bb0671 0x206616582c106dd 0xec2406c80d04fe) (w 0xa1419a481b85ce 0xcd240fc60d103b 0x12fc30682850746 0x1844188860f0c2a))) (q (q (w 0x2072410c80d060a 0x12fc182860d065e 0x2034410834b0c1e 0x12cc19a48218c2a) (w 0x183c306832f050a 0x187440683050622 0x672410c6151042 0x10d42118373009e)) (q (w 0xc3c13f82c10596 0x20841e6880d0bc2 0xf9c014828e901b 0x1ac41f5482187ca) (w 0x125427946b187ca 0x200640085c49047 0x20962f0800f0192 0xe842d4812d0769)))) (q (q (q (w 0x206a413c82306ee 0xdbc1bb860d0f6a 0x186413f83af055e 0x20a41a586109053) (w 0x20ae1bb83b09053 0x208a416c0b90229 0x146430f86110dca 0x136c304482f8a22)) (q (w 0x1a941d188109063 0x20ce30a860f097e 0x18443c4c2af0f11 0x20bc414827f1066) (w 0x208a414c80d0c32 0x20a430f88338de2 0x150413b4829901a 0xb9c28a83b08a83))) (q (q (w 0x20de157836e906b 0x18343da883506ee 0x187430c827f0c22 0x7ec25748299052) (w 0x20a241ac4830916 0x1db2414c27f0f12 0x14542634839855e 0x171241dc3ef0966)) (q (w 0xbc43c9483d824e 0x210603482da907f 0xb140ce81a508d1 0x17843ce836f009e) (w 0x9da2f0c2af0842 0x1784414453b8a76 0x15b22f0c80d04fe 0x85a414c12903b2))))))) (q (q (q (q (q (q (w 0x12fc4084843818e 0x211e1c58822908b 0xcbc42285131025 0xd14307860d08a6) (w 0x211c30f827d0c2a 0x1782409c5e1101a 0x114c40848478652 0xc9c279861f0c1a)) (q (w 0x187425985e1101a 0x204642386151026 0xcba423c38b09e5 0x20443da88498686) (w 0xe5427947b58bc2 0x1844425c49b1023 0x213628785170c3e 0xeda427c0c70c0d))) (q (q (w 0x21343da485186ee 0x20342f088130c3a 0x1ed619383c08bc3 0x13ca409c1230229) (w 0x133c410484d8dca 0x202c2f048538696 0x2156157827e9017 0x17841e6841d1016)) (q (w 0xfdc23145e1901a 0x20bc28a861c9017 0xf3e0aa83ce905f 0x5da0bac14f02e9) (w 0x5541e94177829e 0x6760a8819c87a7 0x7b20cfc151033d 0x54c0f541ed82a6)))) (q (q (q (w 0x7a60a981e883d7 0xfd2369c1530da5 0x9bc14343f587ae 0xab613882ac850f) (w 0x7920a4c1490331 0x51c0b741998296 0x796139830882df 0xf220b8c14702e1)) (q (w 0x5341e34273829a 0x5360a683ca8613 0x1bfa1e3c3a70da1 0x145c3e343c987ae) (w 0xf5e28c86ba8797 0x1cea35dc5190f71 0x55439746d189b6 0xe8e1d183388dff))) (q (q (w 0x1faa397c3a50771 0xe9c08a473b875a 0x1f1e28c83b08f73 0x8023f5c4c30a19) (w 0x1c0b94201865e 0x148e291800082e7 0x2292c5250001 0x1484000451f8a3e)) (q (w 0x148629581568003 0x9da0abc52d02ad 0x14fc13b452b8a7a 0x147e2b0851e84ef) (w 0x2295c5610a55 0x156c29840018aba 0x9de2ad82768a5b 0x1502291c5510a45))))) (q (q (q (q (w 0x14e429245318aa2 0x53e0a7800e8a4b 0x3a0adc15b001d 0x544007415582aa) (w 0x54e0a9800e82a3 0x3a29cc5c3001d 0x17fc007453d8bea 0x15062fd800e8a7f)) (q (w 0x3a2a8c5a7001d 0x17e4007455b8c02 0x3e2b5800e8abb 0x58a003c00702c5) (w 0x340b1400b8016 0x58e13a8272801b 0x532139c2750611 0xf540b1414d84ea))) (q (q (w 0x9ce1ea827282c7 0x1f620a6c3d50299 0xb1c22f4275864a 0xf561d587f88613) (w 0x1bfa22fc3a50fbd 0x12dc3b94561809e 0x169e08f87d48ad7 0x1fd22e1c1290e75)) (q (w 0x1e042f045f58986 0x17ee18283348bf3 0x17fe30a84530c19 0x672300c8450c29) (w 0xbc423486ff839e 0x187c300882f0c32 0xcbc027847b109a 0x17fc1b9841d0842)))) (q (q (q (w 0xc441c282af0c1e 0x17fe2fc85e1101a 0x10742f082af0f01 0x17fc4068601879a) (w 0x574206846a8bff 0x120a3c0c4410362 0x9fc19485ff079e 0x1f6613284f68fab)) (q (w 0x1f5613f83210fa9 0x1f7e005800702a5 0x1e4a3fac2cb08d1 0x2ec2e247f9886e) (w 0x14de2918536908b 0x20d427c80f701dd 0x171207bc48b013e 0xd7c307858d0f96))) (q (q (w 0xf0408e80f70696 0x38c15882c1057a 0x9f41e7879d06de 0xac41b940f7870a) (w 0x2166063833690af 0x183c19784bf103d 0x185407b83050622 0x186207bc7d50bfe)) (q (w 0xcbe16382f1105e 0x14323eac0690c19 0xc8c3de481f89b2 0x1214192848a8f7b) (w 0x2176227850c90b7 0x1e5a42fc6bf0a19 0x21862ff827f064e 0x118c23581b10881)))))) (q (q (q (q (q (w 0x13dc0d9843e8883 0xc8443048119022 0xbac420486184fe 0x218e09d83c09083) (w 0x1ad2432c39b05e6 0x9ac23446b5860a 0x34003871c90cf 0x12dc28648698016)) (q (w 0x1fa61fb87e890d7 0x1432436c0c70231 0x213c2e2486f89c2 0x185c4378608909f) (w 0x1cb418886bf0bfe 0x17fc15e82f106de 0x1862437c861070a 0x1834227884110ce))) (q (q (w 0xc441b782ab0582 0x50c2b685c506ce 0x9f42ff86170f9a 0x21bc43083850782) (w 0x21c6261860690df 0x1364178872d0a1a 0x1f5408c48738c2e 0x50c2e2858d0176)) (q (w 0x15b443983c1023a 0x1f5630f83850f9a 0x1f2a439c2bd06dd 0xd7c2c685c5023a) (w 0xb1c1b983c101c6 0x183c3ea88230582 0x17fc1c2886f0696 0x187238ac71510c2)))) (q (q (q (w 0x187c30c850f0fd2 0x17fc16586e5105e 0x1c54430832f01ee 0x186421b88668bff) (w 0x1f2e28785150c3e 0x144430f84950fb1 0x17fc1e087cb0c3a 0x1f5638a8861065e)) (q (w 0x18641fb826b08d5 0xf043e5861d0faa 0x1c54430832f01ee 0x112428640f78bfe) (w 0x89c1168868865f 0x1c5605d83368bff 0xc9427b47cb8b8a 0x1f660d584428fab))) (q (q (w 0x1f2c2c647e98846 0x207640e86148f97 0x4523e5c1430f95 0x1432417c0bb023e) (w 0x12c4430c60909be 0x21be30686190892 0x123c258851d0c0d 0x21d63cb87690c3e)) (q (w 0xd5c194858d10de 0x18743c6827f0642 0x9fc42480f70c36 0x21be258885c9093) (w 0x46243bc32f0c31 0x38c1b848798176 0x185c26e885c90f7 0x21fe25084f290fb))))) (q (q (q (q (w 0x2206424835504fd 0x13e2441c85d0c2d 0x80c25548858406 0x43404a80ae910f) (w 0x8c1a04095821e 0x13cc44384f89113 0xa1a445c2c7110f 0xba41d942878a8a)) (q (w 0x223640d86188a8b 0x9fa0bfc17f07e9 0x1ec21d0c39f0742 0x74443443f5864e) (w 0xfd444347b183ae 0x21be4378616911f 0xf92272c48f09c9 0x11d2448c28907f2))) (q (q (w 0xf3444848938786 0xa7414c8462912b 0x11a41518464912f 0x226e0ec846a9133) (w 0x107244ec3cd1069 0x1274242489f879a 0x44106816e9143 0xb741ef84cd02fa)) (q (w 0x9dc17283f1052e 0x114c30586130a5a 0x15343e781e48023 0xae416c40118022) (w 0x1ec4180416f8576 0x9ec13e846308ca 0x80c26383ed110e 0x187427c84f3091a)))) (q (q (q (w 0xec009852482fb 0x4213bc2dd05b2 0xce418e809102de 0x18742298285066a) (w 0x792008c6bf0c1e 0x5be19a83390122 0x153a14bc1230b89 0xce404881e504ee)) (q (w 0xfe43564091866a 0x225c35641e5901a 0xabc434827f07f6 0x227c0d382030936) (w 0x10ac27c84f30e06 0xfc62fd883485b3 0x20340f2827b0502 0xb641e686bf0c1e))) (q (q (w 0x5ba296c44f0c2e 0x14ee16982e50a76 0x1ab418b828b0e39 0x17e413d83f9106a) (w 0x1c0c44f8053055e 0xddc1e682d90a5a 0x5f2296c44f0c2e 0xebc0bec61f0856)) (q (w 0x132a2a6c6bf06ee 0x155c0bfc4c702fe 0x182c309852b8a56 0x153e247837d08b2) (w 0x183c19c884f0c1d 0x183c2a782830d7e 0x153430e861b0d7e 0x217c22786170a5a)))))))) (q (q (q (q (q (q (q (w 0x221a141c0110c2a 0xde430f842b05b2 0x113c30b82830636 0xddc008861510be) (w 0x14aa008c6bf10ee 0x22542f04283891e 0xabc20e452d8622 0xfa22a7c42d0a9b)) (q (w 0x3ac38e828d0f16 0x155e1b783710566 0x6942b682f508cd 0x38c2e2819d0b86) (w 0xabc2108373009e 0x155c185827f085a 0xa0c14984c707da 0xe041be848f0b52))) (q (q (w 0x186c1bb860b0c26 0x186422786170a5a 0x119e22986150892 0x10ac3b48329110d) (w 0x187c1bc84668aaf 0x186430b852d0aae 0x114c224844f0c2a 0x4600883770c3a)) (q (w 0x1432233c2c30109 0x32c40040118022 0x12dc303478b904a 0x4630e80110f63) (w 0x113c30c85570c2d 0xc1c19a45578892 0xb4c17282e30506 0x5f4141c3b108a6)))) (q (q (q (w 0x182c309844f0c2e 0x11bc30c83af0c3a 0xc1e0ec826c82fb 0x183c30e817d0f9d) (w 0x5f600886bf065e 0x1bc41fc880f0da9 0xa0c30a86170c3e 0x182c3098453089e)) (q (w 0xcbc30c860f0c3a 0x1f3c0be80110d7e 0x114c295417d8c3a 0x2272141c2e305ca) (w 0xb4c141831b0bf6 0xa0c248853a8507 0x1874305861305c6 0x185c16c861f0c1e))) (q (q (w 0x1afc1978619089e 0x114c30a817d0c36 0x7941fc86008507 0xa0c1d842d98d5a) (w 0x10ac44b42838022 0x1ef435a889d0bc2 0x185c1e682d90506 0x183c229844f0c2a)) (q (w 0x186c35f832f0c32 0x5f635f850d02fa 0x15b426383ed1135 0x123c30c82e105d2) (w 0x185c296861b0762 0x18642298615089e 0xfe415086d48507 0xa0c30f85570de2))))) (q (q (q (q (w 0x113c30a86170a5a 0x143430c861d08a6 0x460be8011065e 0x5f644e827b0bc1) (w 0x4630e87b10021 0x1bc2141c1a70339 0xa5c2d4452b8512 0x14b61598372852f)) (q (w 0x186c29dc4df0c11 0x20c430f45578022 0x6ac13c84428c03 0xf3444f8423101a) (w 0x1ec60fd81e88c27 0x122c1b88483013e 0x21642e24801879a 0x140c40083050c0e))) (q (q (w 0x20062ab860f0022 0x1ad444f81e50c25 0x5f6307817d06d6 0x7961f5829d07cd) (w 0x674002815d02e9 0x227c38182b303d2 0x122c24181fb09da 0x184e1e686f103ca)) (q (w 0x18643e3c2e70f8d 0x184c35a82d9101f 0x140c400837702fa 0x5f62ab860f0022) (w 0x182216cc2e70771 0x5f430b861389c2 0x1a8c30c417d8022 0x13e413188988d6b)))) (q (q (q (w 0xaac2f086b50856 0x138430f861706de 0x1854142860909b6 0x44307855702fa) (w 0x180630080108d6b 0x21a424e825309e9 0x10ac44c81cf03aa 0x1824400c4e10c2e)) (q (w 0x206c30c86010de2 0x442ab86b506ee 0x5f430a82850bf6 0x5f630780110a06) (w 0x171214bc2970771 0xd04059878b0f72 0x138430b85e10536 0xdbc028860901c6))) (q (q (w 0x442ab831106e2 0x200430f417d82fa 0x155e26f861b09b6 0x2232300c0e51025) (w 0x136c30f86f10aae 0xa9436a455786ee 0xb9c41546b58542 0x1822400c6190f17)) (q (w 0x46008817d0aae 0x5f61b980a10631 0x9f41c282af0f12 0xd7443a858c8aaf) (w 0x212430e86bf10ee 0x16a2409c0110c22 0x123c1bb83890ea2 0x16a600886110c3a)))))) (q (q (q (q (q (w 0x1afc30787cb0db5 0xc6405080110c22 0x129c2d48813060a 0x18442ab884904f6) (w 0x16a630f861b0022 0x16323a8c7ab0781 0x220a409c35d0e2a 0x16a630486bf0b52)) (q (w 0xfe4304c29b0d59 0x184435f880501ee 0x205a2d4c5a90022 0x16a4441481786ba) (w 0x20c435f88770d7e 0xd0c3a845a98c3e 0x1f40d280609037 0x11a420e856101ea))) (q (q (w 0x10b41b982d10842 0x206c3c882f1055e 0x1f61a480f680c3 0x3d613c83f90881) (w 0x186c26b806110dd 0x18442d4861d0c3e 0x184444083850022 0x18442d483490022)) (q (w 0x12c426b88770022 0x1f430f861d0c36 0x18600886110b52 0x1f6163827d110d) (w 0x185c39684dd0f9d 0x1844438431086e 0xb4613e861d0c36 0x2202220c437110d)))) (q (q (q (w 0xb46008861105a2 0x2405082b506e5 0x21822b0c7970632 0x158421586190892) (w 0x186c2588061110e 0xb4413d82790c3a 0x4430882d10692 0x15861fc83d085a3)) (q (w 0x1844030838705a1 0xe1c3d742d18022 0x4430882d101ee 0xfe436a45a980c2) (w 0x114c22786150c2e 0x205e1428816904b 0x18417b88250a19 0xb4407b83490d7e))) (q (q (w 0x185c30980110c22 0xb4407b80610d6a 0x217a030c0110c22 0x4430880f70692) (w 0x18430c844905a2 0x140c40b85c480c3 0x3dc1a4860f00c2 0x184e008861105a2)) (q (w 0x9e43cb83051025 0x1ab407b83490c1e 0xa942e286130c2a 0x3dc03085030536) (w 0xef4008861105a2 0x4600886110b52 0x9fa030c35904fd 0x1f62168c391071a))))) (q (q (q (q (w 0xe3620e84230596 0xeda2d4c34f04fd 0x100436a461385ce 0x1afe17082e70c32) (w 0xf9c1f2802902e9 0x204e1b984190fb3 0x204c40bc0e3022d 0x11ac2b6882903ae)) (q (w 0xb8416b82e908c6 0x44224861907ee 0x1eda16bc4530c2a 0xf9c014871d0626) (w 0x1b64231431387ca 0xdcc15983130832 0xdba189c3f706e2 0xa6c19e834510aa))) (q (q (w 0xf941f380290f6e 0x10b417a84628053 0x119441483b88db3 0x16a418c471d8832) (w 0x1c741b780a10642 0xa42e1856d0db2 0xfdc16b831301c6 0x114c22486150c32)) (q (w 0x9fa014c6110022 0xd1413f42d78802 0xa42864313869e 0x13c0ce40298b8a) (w 0xc6620e8423086a 0xa421ac4bd0c0d 0xa6c41040298c36 0xd8403045a987ca)))) (q (q (q (w 0xc1443d83d480c3 0x11ac41483b48db3 0x441fb837705c2 0x1c7640283770762) (w 0x1e3c3dbc42d08c5 0x183c30a83f70626 0x4438e84bb0972 0x394122471d8c36)) (q (w 0x184438e8800900b 0xdba014c5c50052 0x10c413f417d82fa 0xdc2400c4f90e3b) (w 0x10d4441481381d6 0x13e2014c0290c36 0xabc3f9443584b2 0x16342fa86068fe7))) (q (q (w 0xe8a118c8690462 0x14ec01445f58176 0x155c43e40298c36 0x1f9c1a5860f0976) (w 0xa630d80110052 0x14ee219825d09f1 0x1c4622984490e21 0x21a2412c7ab0da9)) (q (w 0x1eda414c25b04ba 0x227c30a47b78f56 0xc44157860f097e 0x1784406832104fe) (w 0xcf42f0482b854a 0x1ab41e6829b0b52 0xd3c18885e09063 0x20c430a84bf0c1e))))))) (q (q (q (q (q (q (w 0x20ae00880291056 0x20ca424c3170915 0x7442364833901a 0xfdc1e748598876) (w 0x133c3e384830c32 0x7d404f81e890bf 0x21a2430c4d5090e 0x11b42b681d710b2)) (q (w 0xec4236c2e105d2 0x1f1c30c88610932 0xc4c40c879d10be 0x1f1e01483110022) (w 0x203a42cc38f1045 0x21c4307480f87ee 0x20ac30887c710bf 0xd0405987b88f8f))) (q (q (w 0x133c24183cf07c6 0xf8e1a9858d024e 0x1864430849908d9 0x49c1f1872f05ce) (w 0x20642c680e30b8a 0xc44189835306e2 0x1844008802910be 0xf8e3e383771056)) (q (w 0x11b618888190625 0x186441482e7052d 0x9fa14bc3f707fe 0x136442e47c7858a) (w 0xd3c2f088298c2e 0xa41f180110622 0xabc44f881c9057 0x178440685f9060a)))) (q (q (q (w 0xa142fd84828bf3 0x185a2fdc615079e 0xa9438885f9103e 0x183c01483e30022) (w 0x21142c645f99056 0xce418285e106c2 0x20c430a8285066a 0x183c01483e30022)) (q (w 0x187c41485f91056 0x209c2c645e187c6 0x184418983530862 0x17e601485e10022) (w 0x13dc21981fd0461 0xa141d883771046 0x1afc26a88310c2a 0x17e43078833054a))) (q (q (w 0x178400884950c22 0x11b442c42318052 0x8a4434446d8626 0x11ac2c6843903ae) (w 0x18642b6883d08c6 0xed417082e705d2 0x184440784d50762 0x4401485e1092a)) (q (w 0xa5c2ff84d48453 0xddc41184f70366 0x178424a86110452 0x183c2fd80110052) (w 0x178424a823108da 0x8a61f180110052 0x208a118c43909e9 0x3da14bc27f086e))))) (q (q (q (q (w 0x44014822906b6 0xa6216827e8023 0x13d2114c1ab0339 0x21fc13f43e38866) (w 0xb441b9446d8de2 0x9fc21888868bc3 0x139626b84e48bf3 0x21a22fdc48f0de5)) (q (w 0xf722ffc25704a6 0x13da0b4c3f302d2 0xafc3c643f38bfe 0x185e15286b08c2b) (w 0x120a35fc09f06e1 0xfd413f46f3861e 0xd8a1fac42b0d6a 0xd8a388c27904fa))) (q (q (w 0xb043c0480d854a 0x203e0fb81e88f03 0x1f723c0c7810f25 0x10ac44c481d87f6) (w 0x204e18b8812903f 0x110230bc61707c9 0xb1c13f444184fa 0x20a61c483c0904f)) (q (w 0x41a100c0bb0401 0x1b942fc482b84a2 0x46008860c8bf3 0xfca418c3770765) (w 0x13da1f9c403099e 0x75443485ff0946 0xfcc231846b0872 0x17fc16584f49067)))) (q (q (q (w 0xa9420184cf04fe 0xcb413f4845864e 0xfcc2ff82c509ea 0xfce151845b0806) (w 0x21a442cc4a309e9 0x11943ee81cf0bfe 0x21761aa87aa8bff 0xf0442fc35b0dc9)) (q (w 0x21be0f1877090c3 0x13d2438c49d09ed 0xb2c2314875893a 0x15142b6487784fe) (w 0xd842c6883d1136 0x146430c85170c3a 0x20cc1bb86f1108a 0x146430c85170c3a))) (q (q (w 0x1e5a2a2c5130c3e 0x10ac41ec27f0642 0xfcc2ff8845886e 0x187c2a282a10f1e) (w 0x1464289861d0c32 0xfce30680110a2e 0x4742e280690401 0x183c2c687510ada)) (q (w 0xd7c1aa83850f9a 0x186430e87e70696 0x1862100c5110a1e 0x20cc2e2856d1082) (w 0xaac00884ff028a 0xd2c1aa80f702fa 0x187c1c383c106b6 0x1844008860d0402)))))) (q (q (q (q (q (w 0x2114447454587e6 0x1f2a2b6c38701ee 0x1ad43cb860f060a 0x18642b682790692) (w 0xf042a2861d0a2a 0x80430f838709fa 0x4430683f30c22 0xd5415e817c8a8b)) (q (w 0x18622ffc7e70696 0x17fc30e856d0a2a 0xe1c2a282a101ee 0xfcc30882010c3e) (w 0x13d2008c0110c1a 0xca425640f78362 0xf34242420189aa 0x12b606e810e87e7))) (q (q (w 0x15161528189081d 0x1ac22b6c2c300c5 0x1ffc1b945ff879a 0x187635d86308c1b) (w 0x188230fc3cd0845 0x136427547cb89b6 0x1894039811689d7 0x39c07485248fff)) (q (w 0xe6c1cb827e9067 0x1c3617a870c872f 0x2106006800b0bc9 0x2102422c39509f1) (w 0xca43794841800e 0x91243ec3cd10f7 0x7dc27b487f8492 0xdcc050836e9103)))) (q (q (q (w 0x223612d84f69107 0x22561aa87b70fcd 0x225e31284570c0d 0x2102451c8650fc9) (w 0x13e2452c25504a2 0x1fa20d6c1ad0362 0x9fa3f4c89f079a 0x21f42d488a7854a)) (q (w 0x8ac42048a9879a 0xa8441348ab844a 0x4be09785a4904f 0xdc2456c1970829) (w 0x5940df48af8de2 0x22ce1f683dc9163 0x54a180c2bd0601 0xc8c3e348b58136))) (q (q (w 0x120a191c37506e6 0xd023d8c48b0f62 0xc4424542918522 0x120c0fd848a8f8f) (w 0x7a424548b78622 0x1e6245cc311116e 0x61c0ba47998f3a 0x19d245dc3e507d6)) (q (w 0x1e6245ec63d032e 0xd4416848bf8f86 0x108c114841c9183 0x230e1a985928453) (w 0x902462c1cb0ae1 0x8c1f548c7832e 0xa243cc40238042 0x1cac13f47998682))))) (q (q (q (q (w 0x232e0b686729193 0x233613f830f115d 0x9ec1c587d5115d 0x1f561fb83e68717) (w 0xa2457c39b0781 0xf1423a40298e56 0x1b4c45384d4919f 0x234624284830146)) (q (w 0x203c27a48d3892a 0x21ec46948d58862 0x121424180a311aa 0x21ec46848d3892a) (w 0x107c160842291a3 0x235e288880691ab 0xc45d833d051d 0x9e4216840b033a))) (q (q (w 0x23540f4816102be 0x1b4c26a854d0146 0x121424180a311a2 0x1ac03985668a9b) (w 0x1734033857291a3 0xd2c37448d991a2 0x146416c48db8eca 0x2376039811885b3)) (q (w 0xcda465c8cb0c51 0x1e1246fc0c70986 0x3942d74785855e 0x16e2470c6390b9a) (w 0x238e32185d901ca 0xdca472c42f083d 0x1c29f48e7871a 0x1c2f448e98016)))) (q (q (q (w 0x14e2475c00d0016 0x23b600680070016 0xa3a1dbc2e9076d 0xf341f548ef83ca) (w 0x23ce1e683e691e3 0x12a6254877d0955 0x1df617482ef0cb1 0x103202ec05d0115)) (q (w 0x1eac23548f5854a 0x23e6215846491ef 0x43a47dc55502c5 0x23f61cd83c10592) (w 0xad247fc3150521 0x196a15ac3750f3a 0x9d427b455f8abe 0x240624a84f484eb))) (q (q (w 0x20c04482c900c9 0x2416165843e9207 0x1052483c0bd0745 0x109c2eb49098786) (w 0x13d448284f69217 0xbcc17c827e920b 0x243e42287aa921b 0x244615980ed06e5)) (q (w 0xf9c1f282990e49 0x1eac07a4725880a 0x60413640f584f6 0x22143b449138306) (w 0x1bc427c48858856 0x245e1fb8464922b 0x246621c81cf1131 0x245248dc05101dd))))))))) (q (q (q (q (q (q (q (q (w 0x246621c891904ae 0x6f248ec42b09e9 0x8b426a491f91b2 0x248e17d827e9243) (w 0x1822492c2a5081d 0x241144609854a 0xa3a493c3cd03d2 0x14c0ce47998f32)) (q (w 0x1f6414e87989253 0x27c04d892902ba 0xa761e680050146 0xc3c241849f03d1) (w 0x14e414582af04fe 0xa7602983cd053a 0x24ae14683150a71 0x215414583170a71))) (q (q (w 0x14c14e848b10b6 0xacc29c429d879a 0x234416f4855862e 0xaac0258047010e) (w 0x24b435f8538925b 0x1bf447681810b8a 0x7ec215843309da 0x2154241848b106a)) (q (w 0xa2c14f81e50dd2 0xa0413d82990512 0xf3414e841f0b9a 0x27c04d87988513) (w 0x2394207428b800a 0xa340b9882102ba 0x127c24d828b0a72 0x107c159830f0906)))) (q (q (q (w 0x2354144827f10b6 0x249a144c3cd053a 0x216c1868483093e 0x1c7441a428b879a) (w 0x227c1e6892b0516 0x126c0b9428b8512 0x9f41878483093e 0x9fc21883f082e7)) (q (w 0x1ba437b828f02e6 0x227c0d582810b9e 0x5ce1e682890846 0x5cc3c1804f0515) (w 0x5ce1e682890846 0xb74175846b0bb1 0x115c043856711a2 0x5ce14d81728513))) (q (q (w 0xa2e0ae84cf0fb1 0x125c13f88d5033a 0xa6614d83cd02e6 0x7a214ec3cd0a99) (w 0xa6414e429f8146 0xf34469429982e6 0x2424c81e8853b 0xf342a681730532)) (q (w 0x614144430d82e6 0x23b439a85c50302 0x1162e681ab008a 0xa6400188550845) (w 0x6161e6830d0916 0x11413c88530ec9 0x227c02582810fd2 0x23b41ff83e700a6))))) (q (q (q (q (w 0xa7414c81850336 0x5cc18684850932 0xf9c0c08029079a 0x66c44f88ed07fe) (w 0x216c24c818500a6 0x5cc14c830d090a 0xfe413f4045879a 0xc45d404b885a)) (q (w 0x6720b9c045079a 0x12ba0c2c17302c2 0xa7c242885b099e 0x1ab41e6818509c6) (w 0x1445d419b808a 0x212414cc1e90513 0xc3602283cd030a 0x8c043876b0acd))) (q (q (w 0x112c15182a90a72 0x24642ec840f061a 0x122c0cd85df092a 0x6a42e28299090a) (w 0x5cc0c288ed034a 0xfac0c381650322 0x5ce02286ad079a 0x11414e842b0c2d)) (q (w 0x6161e68173083e 0x12141e680450531 0x61c207827b095e 0x58402286ad07d6) (w 0x107c0c288d50886 0x1bca0c2c3cd02e6 0x6141fe827f092e 0x5cc46a80450d5a)))) (q (q (q (w 0x21f40254185879a 0x107c02286ad030a 0x177a022c3cd02e6 0x1a7a0b9c5c909b6) (w 0x616383867d0a2e 0xc0a0c3c2a3081d 0x23b20cdc27b04fa 0x18a0d4c25504a2)) (q (w 0x43c27c8043059e 0x9e43f242998216 0x7540e788ec8553 0xc3617e88d8859f) (w 0xfc6116822711d9 0x17541fec0450bb5 0x135419480288887 0x100c3a140298e86))) (q (q (w 0x1afe08f882c8c2f 0x1aba1d1c2850745 0x112c40346f780b6 0xe4c24e888c8e0f) (w 0x18dc28684df0c66 0x1c3c310844b0e0e 0x1f9403086c10eca 0x18c430388410c4e)) (q (w 0x1640ec81d30dee 0xb4408746c180b6 0x74c02d88410156 0x1c1e131826b039a) (w 0x4a441888170215 0x1c7417486248e3b 0x1c761af86290eca 0x1dae0ea81cf1081)))))) (q (q (q (q (q (w 0x4a438e80ab0c3a 0x9ac38387c50ade 0x1841b085c704c6 0x18761af86290eca) (w 0x181c38ec0730c49 0x205e21884f88f33 0x20b609180e5022d 0x18a430e85ab0e3a)) (q (w 0x171c303835f0eca 0x1e642e3461d8c42 0x39408f81169063 0x20c42c786210b8e) (w 0xb9c31248498c3a 0xb0c08648538c62 0xb4408b80e306e6 0x16ac4578629024e))) (q (q (w 0x9ac13c88311092 0x18742c785c704c6 0xc4c43c86268587 0xb0c3f38629024e) (w 0x1c742e3861d0b1e 0x189a161c5c70c0e 0x18763b283ab0696 0x15bc05d81250fc5)) (q (w 0xd7c3f387cd0b1e 0x1f8e3c785c70c3a 0x38c2b78129022d 0x20b42d5810d0e0e) (w 0x9ac13e82c906ca 0x1e3c31085c704c6 0x462383c6290542 0x1842c780bb024e)))) (q (q (q (w 0x189c3f186290e0e 0x1c742e3861d0586 0xee2383c5c70c0e 0x49c27c86370a26) (w 0xd2c2c782c70c52 0x1e3c38383530626 0x98c30e82c305c2 0x4342d542c38b8e)) (q (w 0x45c30ec0e301ca 0x15bc0ed8129035e 0xbbc42841af8f8a 0x16ac168810a85df) (w 0x1c1e08b80e301ca 0x7342b782ef035d 0x6be3b586311082 0x6bc0e986bb0add))) (q (q (w 0x21020d7c76b0c62 0x6ba177c1cd03a6 0x6be3b586310a2a 0x16ac35dc3890db5) (w 0x18a408b80e301ca 0x1884131826b035e 0x171c3e282c30c6a 0xb1c21041af85de)) (q (w 0x20b61cd87e48fc7 0xa1431688b107d1 0x189c31282dd0502 0xf042a2834d05c2) (w 0x18a42c785ab105a 0x6bc09481250242 0x181c225826b0386 0x1f14161876b0c62))))) (q (q (q (q (w 0x6be177856f0b8e 0x1b42416c3ad0c49 0x20bc2c7484981ca 0x1e443f280e50c4e) (w 0x18841c483850b56 0x76a417c5c7105a 0x90a428c7ab121a 0x215626d824f01ca)) (q (w 0x774446c48d040d 0x3cc12184e9014a 0xed2079c4db049e 0x18a41bb85c7105a) (w 0x13a6161882f0e1e 0x764318878b0c49 0x1c3c27481290ade 0x20b4161882f0c52))) (q (q (w 0x170c31244e98b8e 0xf0431485c70ade 0xf3431745c381c6 0x20be03685248f17) (w 0x2d405b81170a86 0xee408a82bb05da 0x2d618d8127076a 0x2de19580ab06d1)) (q (w 0x163c1b480b50c61 0x38c2e186c103b2 0x188c05b810b021e 0x181c131862b0bc6) (w 0x18a42e3882d035e 0x9ac27483c10e1e 0xe0407940b58586 0x99c10284f70c6e)))) (q (q (q (w 0x1c3c41681af04c6 0x48c31080e50586 0x13a41e086290b8e 0x20c438340b784d6) (w 0x2d42d58123016e 0x171c416862104c6 0x9ac27483c10c52 0x3ce3ff8606816b)) (q (w 0xf04314812301ca 0x13a413585c7105a 0x49c3ff42ed8c42 0x10c03186c10b1e) (w 0x16ac085810f01c6 0x584303826305da 0x18a42e3882d035e 0x9e413584e90782))) (q (q (w 0x49c07942ed816a 0x2dc2d580ab0b1e 0x18a4176882d035e 0x171c13584e90782) (w 0x18c416c862481e7 0xdcc023806303b2 0x49c07980e3021a 0x2dc2d580ab0b1e)) (q (w 0x18a405a827905da 0x6bc0b082630782 0x13a413585c7105a 0x2de252827e816b) (w 0x58439a82c709ee 0x18cc3c587d881e7 0x143425886c50d8e 0x3cc27c863709b6))))))) (q (q (q (q (q (q (w 0x18c40c385150542 0x188413181c303b2 0x6bc0af82c30c6a 0x115c05a84e9105a) (w 0x3ce2e3860700e6 0x18a42c7835710a1 0x5840af8129024a 0x2d42e3882d035e)) (q (w 0xb242968062830f 0x15bc39d80e30c3a 0xb0c363862e8587 0x1cc079856f030e) (w 0x181c13181c308ae 0x20b40d781610c42 0x2d4274826b0b8e 0x3ce22886c6816b))) (q (q (w 0x1e5205ac0b50c49 0x1e3c48a84f7058e 0x6c418441878542 0x11e023856c835f) (w 0x1f7a161c49b108d 0x143c2fd42ed801a 0xda628884ea8613 0x5a2274c3ab11bd)) (q (w 0xeac4364169896e 0xb661d282d889d7 0x22b2296c5190c25 0x130c28e456d89c2) (w 0x170e0ae86168a3b 0xcba2fdc50f0f9d 0xeac38a432f8a32 0xeae1d588788c27)))) (q (q (q (w 0xcd2222c4451029 0x145c1dc46178752 0x14b61d2852c8c3b 0x17ea2b6c4510ad9) (w 0xe9419745fb89ae 0x184e25a8612865f 0x16fa222c4d90889 0x2222360c67d0246)) (q (w 0x1407746c7803e 0xddc1b840ef8006 0x14c0d5819e8e0f 0x93c184419f8836) (w 0x1c562aa814c8837 0x1a2a30bc2850c2d 0x1cba39ac65f050a 0x794207478b85ce))) (q (q (w 0x5142b3440f87ce 0x1bc442b47958ba2 0x24a420e47cf919a 0x6940ce441f883e) (w 0x1f7e381889f00a6 0x194a3ffc20309a9 0x156a40ac57705d6 0x156e003800b001a)) (q (w 0xdc21f5c8ef07d5 0x12a411848478f1e 0xe6c3c844a98872 0x2c006815490a3) (w 0x340a74155800e 0x215e2478634829f 0x1c1a436c1cb0acd 0xc242ee4707860a))))) (q (q (q (q (w 0x222614285cc90f3 0x175a048c2850121 0x802456c5db008a 0x552457c22d07fe) (w 0x22c626a8921044e 0x14e02780530f05 0x13da45dc3490dc9 0x38c12347d78fae)) (q (w 0x1c2ae48cd86e6 0x5422aec00d0016 0x17aa468c00d000e 0x3400588df800e) (w 0x19540b6862491cb 0x1354277846491df 0x249e0c3846a9243 0x2452494c1d50806))) (q (q (w 0x1284495c27f086e 0xf1426087a4925b 0x10dc3c647a588a2 0x100449684f509ee) (w 0x117426a492d924e 0x15b2497c92d09ea 0xfdc3ec4931878a 0x24cc467853c9267)) (q (w 0x55405a84bd03c6 0x15742f481cf09ba 0x1c47481510ec2 0x128c0aa800d0016) (w 0x24a4497848d092a 0x231a467c92d039e 0x157443481e309be 0x54447582490ec2)))) (q (q (q (w 0x554176870111d2 0x95c006800b000e 0x95c42088cf04a6 0x6fa494c8cf04a6) (w 0x125426a492d80ce 0x24d62708244925f 0x9fa3a0c4df0e81 0x100c490493785ea)) (q (w 0x233e467892903aa 0x233a490c26708c9 0x134427b492984c2 0x10043788929119e) (w 0x89c21c88689253 0x23aa49cc8cf045a 0x24e43ec853d1262 0x1574380853f1252))) (q (q (w 0x2c176800d000e 0x1094215843902aa 0x24a6467822d044e 0x23ac260816d0ecd) (w 0x54c29e870111d2 0x8b40aa8841043a 0x89c00388cf044e 0x8b400588cf045a)) (q (w 0x89c00688cf044e 0x55449988cf045a 0x21a44678227045a 0x1d9e467822d044e) (w 0x233c23284d10461 0x24a43b38257039e 0x1346035865a8463 0x137626f84dd0c81)))))) (q (q (q (q (q (w 0x16523b3c4c10d0d 0x85a434c0c70172 0x18ba467c1e3097a 0x17ca494c621032e) (w 0x24e6005800d000e 0x43c085804300c5 0x172405d863a8087 0x2ec31340638b22)) (q (w 0x15da05dc8690b1e 0x3a434c125024e 0x1c29e493b8016 0x143249ec00b001a) (w 0x34474493f8a2e 0x250603380f291d3 0xb7a4a1c311117d 0x39435f4945875a))) (q (q (w 0x251e0a683dc8d7f 0x78410d49498aaa 0x1cc329408f811e 0x25361c984f69297) (w 0x253e25e84c30cd5 0x195a4a8c7650a19 0x15b24a9c45708a2 0xca41b34955884e)) (q (w 0xa1422982dc92af 0x14a405380d092b3 0xdf41bc8530814f 0xdf60c981ba81a3) (w 0x14a6110821f0a4d 0x13044a783cd0cc9 0x8e01183ea92b7 0x146a4aec1810fb1)))) (q (q (q (w 0xfdc26a495f81d2 0x258e17e846892c3 0x259621682af0841 0x1b6a4a8c4db12a1) (w 0x16c44b3c389027a 0x90a4b4c0e301ca 0x153c454496b89b6 0x38c35d496d879a)) (q (w 0x25c6061851a92df 0x13224b9c6c30a19 0x9c06744c9891a 0xfbc1f9866492eb) (w 0x199c21887e487e7 0xb1c3f2497789c2 0x25ee0c383c092f3 0x23da4bec94f0a19))) (q (q (w 0xd543a8497f8802 0x260e19484f69303 0x26161e083571219 0x19aa4c3c49509ed) (w 0x95c2f7498989be 0x19ac21989009317 0x263627084df0cce 0x19424c7c2130481)) (q (w 0x264e307899188ae 0x23e0f0808f0485 0x9fa4cac4250ad9 0x1cae234872b0596) (w 0xbf44cbc7b50ea2 0x266e05d82189333 0x85210bc0bb042d 0x25ca4cec22102ce))))) (q (q (q (q (w 0x19bc330851309b6 0x86a4b9c63b0eca 0x25ca4cfc1c10226 0x201c31d49739326) (w 0x7024d0c66f0a26 0x263e33784db131e 0x263c4d1c0730ca1 0x189c4d0863b0c1e)) (q (w 0x257e073895e931f 0x84c0b38521048e 0x198c32681c102d6 0x189c26d860f0bda) (w 0x263c4d1824b049a 0x18ec337860f1342 0x198428989508427 0x9fa126c63b0cde))) (q (q (w 0x125c46a86098c12 0x13044ad86650a9a 0x6440cb8667049a 0x183c313863b0426) (w 0x201a109c6610eca 0x264c4b98213129e 0x189c3b286610a26 0x84e2e7863b0cde)) (q (w 0x201a126c0e50e81 0x19b428786c31326 0x125e374863b0cde 0x1f9a4a8c0bf12e1) (w 0xe143f3495b90ca 0x5ac0b387a8870b 0x2ea4b8c193032a 0x173c4b4811b06be)))) (q (q (q (w 0x1ba431d8213092e 0x84e2e7860f1346 0x90e2e789690485 0x1ea4292871502d1) (w 0xe6c3f3416983c2 0x774463439b8782 0x234c38084978cce 0x13541f683dd0786)) (q (w 0x130422a816d092a 0x23e433445258c4e 0x9fc24d86f28e2b 0xf9a379c16503ca) (w 0x13261e684850992 0x25ce3b289930a19 0xfc20b83930ef1 0x105e08985ce807f))) (q (q (w 0x1de62d880e50b9d 0x4d43bc498f84b2 0x88c2ca898f04da 0x70c20b8219043a) (w 0x9144c7c1bb0382 0x1c524d0c16d08aa 0xf7c0e183ed07de 0x11540098019037e)) (q (w 0x6fc0e188f88027 0xfb41f780170cd2 0x15540a683dd07c2 0x5a400982190a52) (w 0x199c4d081950326 0x11542f686630c9a 0x263c49a401782da 0x4c3a64019832e)))))))) (q (q (q (q (q (q (q (w 0x86c0ca8193043e 0x1934120899d042a 0x4e0b685ed0cc6 0x199c00981e3002d) (w 0x11540b6808f0032 0x5e129898a8027 0x19a41d087d10ef5 0x15b4212842909f2)) (q (w 0x148c3d4855302c6 0x199c3bc8259007e 0x8244b884c9048a 0x198c32681dd03c2) (w 0x594332846f0bda 0x25ca00cc16702d6 0x198433685170d86 0x22641618936807f))) (q (q (w 0x19a42ba842b08d2 0x23e0e181c7038a 0x23e20a6c06d0b9d 0xfb41f7866903aa) (w 0x17bc215887482c7 0xfbc0b18669002e 0x5a628b84cc82c7 0x58c33481cf11f1)) (q (w 0x19b20b1c3ed07de 0x1bc2e7416982d2 0x6ec0a6808f0f52 0x17b4331864d0382) (w 0x5a40b6866d0442 0x199c33581630476 0x1b0c28284e109be 0x18ec30782130cc2)))) (q (q (q (w 0x8520a6c6270cda 0x183c313816d0d86 0x25220a6c03f029a 0x6ec04781698a52) (w 0x19ac33385ed0cc6 0x64c0b4408f82da 0x5b40b1814d011e 0x183c31385ed0cc6)) (q (w 0x1414361866d0426 0x137c33584e10cce 0x183a047c63b007e 0x117c328414d9346) (w 0x1d84155866902d3 0x19840e081910c3e 0x138433383cd0a0a 0x183c0e2c4df0cd6))) (q (q (w 0x19942e7814d0426 0x1bcc01f863b011e 0x23c33283cd0fe6 0x138426f86670cd6) (w 0x23e109863b007e 0x24043808433079d 0x85400b85ef03ba 0x149410e8227045a)) (q (w 0x189c260816d07b2 0x108c1558168838f 0x86c20b86670322 0x78c3a088c70482) (w 0x5b40e3866b07a2 0x19a431383d90982 0xffc45841698462 0x8ee12b8017038f))))) (q (q (q (q (w 0xf0c11d89951201 0x125433287010477 0x125411d42418cce 0x84c14e84968477) (w 0xa74120860f0c76 0x84c33081690cca 0x25f4047863b0c1e 0x183c22587650c4e)) (q (w 0x23c11886690a32 0x148a0b4c6610426 0x17ba036c06f00da 0x89c1168017131a) (w 0x904459892e8483 0xa741e1866502da 0x137c333866b11a6 0x112c0b4850309c2))) (q (q (w 0x18ec04782310cd2 0x23e109860f0c4e 0x251a0b4c1a306f9 0x58e237841102c6) (w 0xa7a0d1c93f0cd9 0x10fc380848302c2 0xdf628c850c853f 0x11540d182310cd2)) (q (w 0x84c30786270982 0x13da0d1c6610eca 0x1bc413f83dd8936 0xb2c11d829e87bf) (w 0x125448089870cce 0x924307863b053a 0xfc1098231011e 0xdf20d1c1a30cca)))) (q (q (q (w 0x19a430789910eca 0x1984109803f0462 0xfc0d1894e807f 0x15540b1403f8c4e) (w 0x5b40b482150a52 0x199c31385ed0cc6 0x7941ef41638cd6 0x173c0a681c502ca)) (q (w 0x58c33283cd0fe6 0x141412482130c1e 0x199c04782370a06 0xfc26f866b09c2) (w 0xa94378414d8c76 0x9044c3892f02c7 0x137c335814d0cda 0x18ec0478249007e))) (q (q (w 0x10ac234403f8426 0x53605d85ce811f 0x68e12284170431 0x10ac047884b0f55) (w 0x68e0d181c0838b 0x5940b684c90cc9 0x50c0a642158cd6 0x10cc27785ef1226)) (q (w 0x132438188a1090a 0x4c3328219079a 0x4e31382150cd6 0x75400b88750bdd) (w 0x71621581c5039e 0x8540d181910025 0x189c0f181dd0cce 0x68e0cb81a28027)))))) (q (q (q (q (q (w 0x5b40f180190cd5 0x4e31380130346 0x91200cc3270e55 0x65c0d1c5cf12d2) (w 0x145433481c50cce 0x189c0f1866b0026 0x173c03681568027 0x5a40e081bb0392)) (q (w 0x1b62f686630c9a 0x4c12487a70f81 0x13dc24d875082af 0x5a60a182a90dca) (w 0x1b0c2e7899b0c4d 0x11aa0e4c24902d2 0x9fc2f783f903aa 0x10dc24d849d0f56))) (q (q (w 0x85627c84f70872 0xfe411bc29b07d1 0x5b433282150dca 0x145433481c902ca) (w 0x19b4009824902ae 0x189c0f1866b0d86 0x173c374811a8027 0x8e43d4807102af)) (q (w 0x19340d181950326 0x82c11085ed0cc6 0x1b433440718ca2 0x1c4124823502d2) (w 0x4c11182090b2a 0x77c0f0866b1326 0x183c313863b03c6 0x4e336803f0426)))) (q (q (q (w 0x189a036c6e90a19 0x19a40b485cf042e 0x90c124806d0a2a 0x55c10681be80db) (w 0x9b44b480730386 0x16540a185cf0ca2 0x924036821d0446 0x189c31d89930486)) (q (w 0x19b401f82130c1e 0x1652036c0130d86 0x25a43a040718ad6 0x55e313866b0b9e) (w 0x1d8427a83c30ec5 0x6440cb86670856 0x19a40ab8249048e 0x25a4374850d0a2a))) (q (q (w 0x1b0c33685cf1322 0x25e444741578cd6 0x183a0b4c3870782 0x1ba43f8415782ae) (w 0x1b40ab41a38ca2 0xfc109863b0026 0x1b61ce86da8027 0x17bc480843d0fcd)) (q (w 0x55e113822d002e 0x726241831703d1 0x5c1ff83cf0e02 0x21344c3843104a6) (w 0x24bc3f3835b0732 0xfc109849502ae 0x1d0431340178026 0x21820abc5cf12d2))))) (q (q (q (q (w 0xd7c05d87fb030e 0x68c28081570492 0x19ac4a785cf12d2 0x189c31d8013002e) (w 0x4e01f82130c1e 0x5e41184310fcd 0x132c266848d07e5 0x13ec0ee81578cd6)) (q (w 0x19ac0e286690a06 0x4c270866709be 0x18ec109803f0cda 0x1c60a180708347) (w 0x27c3e0825303d1 0x13ec2658157091a 0x19ac0e286690a06 0x4c270866709be))) (q (q (w 0x1b6c109803f0c76 0xe1c31381a300e2 0x1c6109803f0cda 0x213435986b90dd5) (w 0x25dc3d783c11096 0x19ac27086670286 0x173a0abc38709be 0x189c336822300e2)) (q (w 0xfc00981570b2a 0xe1c00b863b0426 0x138426f86670cd6 0x18ec109803f0026) (w 0x6940d884208027 0x11ac21d82d6802f 0xbd4491403f88d2 0x13d20abc03f00e3)))) (q (q (q (w 0x11b20d1c1ff03fa 0xbec23541a58a9e 0x128c48241c587f2 0x8261c4886283c3) (w 0x1b92105c40504fd 0x5044c2421385f2 0x85602c810e8283 0x1a0a014c02908c9)) (q (w 0x66210bc6bd0e4e 0x24e0a580930a6e 0x1c5a0ccc2850d55 0x1532022c719008a) (w 0x210a110c47f0902 0x115c32942358986 0x15cc173857e8477 0x115432a42418efa))) (q (q (w 0x144433b424388ae 0x130c25f862c848b 0xc9c1528364853f 0x75c23542d789aa) (w 0xbe616c863083af 0x162218bc71d0b8d 0xdf619880bb017a 0x1d7a1efc00b11a1)) (q (w 0x112c32c43e188aa 0x101423543ef88ae 0xdec2a143f384fe 0x12dc2de440586fe) (w 0x16408644178b56 0x10a601780828847 0x10f6003800d1275 0x190a236c1fb05d9))))))) (q (q (q (q (q (q (w 0x196a23fc69909b6 0x974211448189be 0x2ac12d810a84bb 0x3b407585ea84b7) (w 0x125e3ac86908847 0x382264c3fb08d5 0x12f42214525805e 0x130c0cc44438982)) (q (w 0x14a63c781088333 0xa7c33284c10c4d 0x1c00685508a6f 0x342a045438016) (w 0x1352006c00b000e 0xf0c3a345518932 0x13f427d84788adb 0x176c25e85c688f3))) (q (q (w 0x12f425c862c8aeb 0x12e43b386328973 0x173e09185ac8b2b 0x17ae47584e10ab9) (w 0x137432284e10d1d 0x17be12b84a88bdb 0x1a4c34682310d21 0x18e427086568c1f)) (q (w 0x19360e781548c4f 0x194612b825302a9 0x8ac45584b70ab5 0x13843484661844a) (w 0x13842e446638c8e 0x4a42b246658bae 0x94c482466d8246 0x21b42ec46ab82c2)))) (q (q (q (w 0x16f442485dc8d73 0x190235ec6470d3e 0x39439d46f389b6 0x138426c86488e2b) (w 0x1464289869889b3 0x1b0636085de8e3b 0x1c9e31084e10c5d 0x1cae32181970d19)) (q (w 0x76a3a3c06b01e5 0x159a3a6c15f02c2 0x1722097c66d025e 0x1722336c63900e6) (w 0x2314321475981e6 0x1d8e26f85da8ebf 0x18123b3c4430b8d 0x1a723bcc8eb09b6))) (q (q (w 0x19123bec4df09b6 0x1ea63be864909ae 0x160a3e8c1210b65 0x13042cc47f19282) (w 0x48c2c347fb8b1e 0x4b42d24843824e 0x2072421c8430b12 0x238408a48498856)) (q (w 0x21b603983aa90c7 0x6ae30f81ab113d 0x22862d783810cbd 0x23160e681d90019) (w 0x234609481310b11 0x23442b381270ac5 0x4e40e6826c91a3 0x23e612888e891a7))))) (q (q (q (q (w 0xeaa379c4d90de5 0xbb4380492380ce 0x21ec2038364926b 0x23744314365925e) (w 0x17be0b085ee90c7 0x1ee249bc42b083d 0x1bcc349493b81c6 0x72c07944d989b2)) (q (w 0x251e1a7840a927f 0x1a42469c25511a5 0x65c34946bd8d7a 0x1aa42c149498c92) (w 0x2c003814e92d3 0x3de07b8904829f 0x1e5a1f1c25707c5 0x4e40854325864a))) (q (q (w 0x7541fd8742920b 0xb642e6497382ba 0x25e60d881da92ef 0x197231dc9890c75) (w 0x16024bec58300d6 0x138c37944d189a2 0x198611786608de7 0x2562462c1d31189)) (q (w 0xe9c30049598752 0x17be11885ee874f 0x1ff2300c15f115d 0x114c0cc43a5874a) (w 0x1ff61ca88108333 0x231a254c1610951 0x9ec4bf481189c2 0x52e0a58970915f)))) (q (q (q (w 0x2372463c5170995 0x137c46648dd875a 0x2461d48090919b 0x1ff21d2c5170749) (w 0x7440ab43a98936 0x24625f809082af 0x1bc427b8441016d 0x7462138674816f)) (q (w 0x1752213c06b12b1 0xa1431c47fd9112 0x137c2c848898c7e 0x16424bfc59f12e3) (w 0x15924c2c59b09c2 0x1fbc2c44989824a 0x177c08f85be8fdf 0x176408f85b89317))) (q (q (w 0xf04359817c931b 0x26461288938931f 0x9b24c9c11f0fd9 0x47c4c4499584a2) (w 0xd5c3a849898fde 0x26761f2863e9337 0x268603582eb12b1 0x268e2b8863f0c72)) (q (w 0x168a4d2c3870781 0x1f442e8448f891e 0x16723e8c12f0aee 0x1a8433b49a7931a) (w 0x26ae08f85b29353 0x1e424d6c1250b05 0xdba4d7c3110f12 0x1ae43ac49b18622)))))) (q (q (q (q (q (w 0x1aa235cc8d90bae 0x47c2dd47598396 0x250433a49b38b3e 0x26d622786549283) (w 0x159a4dbc6e509f1 0x26243f785a50256 0x1d8e3b185c88fdf 0x262647584df11d1)) (q (w 0x26e631e84df0cf1 0x26ee34d84df0c8d 0x26f631e84e10ce9 0x18f24dfc1d304d9) (w 0x3fc04349419282 0x111c29e40878112 0x120431c40ff8a82 0x2a409980e08903))) (q (q (w 0x150609981068a7b 0xdc24e0c4df0c71 0xdc07049c38726 0x1fe63fc827e806f) (w 0x24dc3b081a70951 0x1d840d389368953 0x22060fd8880938b 0x1a0a196c32d0d91)) (q (w 0x136c44446c9936a 0x114c32b47358e6a 0x175a364c6c9089a 0x122a226c5d5089a) (w 0x197a050c09f0142 0x19b4039888989b6 0x1e443b249b582e6 0x17541d68654938f)))) (q (q (q (w 0x17641d686589393 0x16241d685929397 0xc443c489c6939b 0xeb432f49c78eca) (w 0xeb432d49cf8bbe 0x175c1d6865693a3 0x27464e885da875b 0x5f24e9c79f0ec9)) (q (w 0x1ac24eac27d0582 0x1ac6188833d07a6 0x275e3cb82b306dd 0x1f61a5807d0f21) (w 0x273a416c82d0b8d 0x140422087378e6e 0x88c3c889d10a16 0xd2c38d834d139a))) (q (q (w 0x276641686e90eca 0x88c28585010e6d 0x1ba43b2834d139a 0x20624edc82d0e36) (w 0x27644ed88870d62 0x1e441a4834313a2 0x1ac637487650696 0x140435885f90e6d)) (q (w 0xd241a189d10a16 0x1c6c1a689cd0446 0x20b437487650696 0x276436689ca8d63) (w 0x1c6c1a689cd0446 0x20b437487650696 0x1e5a358c6b11392 0x50c4e646cd90e6))))) (q (q (q (q (w 0x1cde41687650446 0x206a416c0b9119d 0x104c4e5886790ce 0xc441b782ab0eca) (w 0x206441a83c30d62 0xeb44e7879704fa 0xc4436686b10622 0x1e9a1d6c6e90d62)) (q (w 0x20641e084f30e6e 0x140438d87970d9a 0xc443b283ad0a16 0xdf40a643ad8d62) (w 0x236c1d686e8829b 0xdf44e386b086fb 0xdf637489d30dd2 0x24fa1d6c1cf07bd))) (q (q (w 0x26bc2fc43df80d6 0xc3c3cb44138686 0x6042e1450184fa 0x60649983f707ce) (w 0x233a285c7870781 0x1e1c28046b1817a 0x25e04b80ae8d9b 0x18ba057c2f10fc9)) (q (w 0xdf428646e9896e 0x145428786988a1b 0x143c28886968e37 0x18a4435867a8e6f) (w 0x165c43485d08ecb 0xdf446b47a791a2 0xed61be83b490d3 0xeda374c6e90d21)))) (q (q (q (w 0xb143fa43b786fa 0x4215fc2bf002e 0x1a32162c37d12a6 0x72c1f047f5865e) (w 0x1954260862490d7 0x221e48585d890e7 0x18c2468c13d0735 0x15ba46bc6850982)) (q (w 0x1c6c34f48db8982 0x7460e886768d3f 0x1aa238dc4b310d1 0xdf408a490b8322) (w 0x24fe2608628822b 0x271e32e85150cb1 0x272634885150d19 0x272e32985170cb9))) (q (q (w 0x273649c85170ab5 0x17624e7c1d5039e 0x19d24e8c5dd0a2a 0x440cb84970a2e) (w 0x145434249d386fa 0x1ad413f49d98d12 0x1454175858293b7 0x277605c811485d7)) (q (w 0x1a7a0e3c1c7079d 0x5b42b7469f8e6e 0xdf43b247378af6 0x45e1be81168ecb) (w 0x277e32f83b70b09 0x197a49fc93f0ce5 0x19f24f0c6530a26 0x38c08b41d183a2)))))))))) (q (w 0x27960e1891e93c7 0x91638e82450cf9 0x45a38ec0d5020d 0xdf43fb49e780e6) (w 0x1b3e1be86ce8fef 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,1080962878159519856),(7,657604719695413264),(8,770094),(9,1753174),(11,129206173704365),(12,132505983910064),(17,1040455773099180175),(20,76171514199765411257778348),(25,954875282531164297),(27,455612715245090992391564951686),(31,9187564032779745624237),(33,544755279439118145865691332752),(34,16308363294),(35,111611974123661),(37,8892398125847945208020),(41,133605092581515),(46,62871706577759590912499848),(48,16711778457),(49,117657945194519),(54,1139534411521564826),(56,132505379938449),(62,9335142496116680614097),(67,62871116281940435107168392),(71,1139543212648169648),(72,2312467072757983178882345630973986),(73,282270278373146871828672757766),(74,544757697290793403921059741836),(75,954879131560116373),(80,133605830647955),(83,7869782917070328148496773707644946),(87,132506252353689),(88,121508719665298),(90,1450038),(91,76473708765689469635887285),(93,117657944973335),(104,122408351372412926619615298),(119,10470252679),(121,481917598943272974),(122,9298244509318174744777),(123,9335151511563211866289),(127,8855473063568490938479),(138,17594266632214),(139,17594266632206),(151,85771571437601),(160,123709823328401),(164,10994736881380184383498),(165,247607957310063223079140941863),(166,117657945169943),(167,98967590600871),(168,94018043199622),(169,98416089710726),(170,124806650757288),(171,1121528812594897041),(172,92918531571846),(173,99515601338502),(177,16980451549),(180,9335169527060628766873),(183,102158585702499601122754630),(184,10847144907794660253702),(185,16912441374),(186,11275657350),(187,15436406918),(190,1089992070465749194),(191,891355518376345020433892687944),(192,9298280541963685781730),(194,138555109933185),(195,16980254908),(204,3800470679781707800623),(205,131955691233424),(206,11544125578),(207,15906463915),(209,139104060121269),(210,76473745654671270997672136),(212,103915124400158),(213,1094503917571096749),(214,139102986313901),(215,130307833077937),(226,1085494517279621265),(227,9187577555674530676905),(228,1099011914909253811),(232,9298240005718076661856),(235,1085495067505139857),(240,76473745650166568704188588),(242,127008761258150),(244,12081062034),(245,16241819827),(246,16241811602),(256,9298280542513306992820),(260,123709018054801),(261,1085495617529675945),(265,1139534415615631505),(266,66497856833787026402869393),(267,131957100691567),(272,1121529913650340019),(276,129207784521866),(280,16980582641),(282,391843957598208031),(283,127558852616358),(285,123152752181295),(288,131951059804241),(289,15435948079),(290,138554573062273),(294,4243021385370123362333),(301,76472675473257231524511897),(302,76472675437228434505547921),(313,194620672491619),(314,9335169514965061566643),(315,67959012582317134502898406325194252306),(321,12684976266),(323,14462706768234112671750),(324,127008761233555),(325,1121531012893655213),(328,1035946125889290374),(331,76473745663681218024734920),(332,626464157735231702525732356240),(334,1139547611231772903),(335,15436013655),(340,15101141145),(342,1486246156249423882),(346,128656954572938),(351,1085496717645291693),(353,139104530301141),(354,1917039),(359,132503232192542),(360,14832697501),(363,75264635291046463315312792),(364,62128917176352),(373,9150233649832362909775),(374,98968060395688),(375,98967925956662),(380,1080917242184908832),(384,1008921229120831632),(387,1085470876638642321),(388,563016481593065532),(390,1085491219280551951),(393,16711868620),(395,3624263695),(396,1058470171004977307),(401,114912522731674),(402,1103510566331916492),(406,1135043461982691513),(407,549504033309335631),(434,5132066197314019215469570044534936),(436,563012083009683516),(446,95),(450,16711950557),(453,139102516641946),(454,9298240006267967611082),(459,123709890822301),(461,1121520016233332893),(464,139103053611165),(465,4353895525489226407958),(466,544988886527975456),(467,436881601528569878),(468,76473524289237686672859340),(469,391830761847857166),(470,1085466478122459304),(474,70375254491168),(475,4722803382616336891921),(483,436879402505281550),(484,13282155690358707970088),(485,544999333096251417),(487,15705358563),(488,16242229475),(489,16242262243),(490,391843406298734618),(491,508960090515251217),(494,1139544311153205436),(495,4169446089253156413457),(496,463901001410535438),(497,139104597401773),(501,1040455773099180166),(503,16107036719),(504,136901614207006),(505,8892285521011907362985),(506,139104396075212),(510,129208119345182),(514,123314123386407213708361757),(519,9150666051479267508390),(521,9335169523212338520264),(523,136349911801884),(525,4612231017210392829981),(527,129758144512172),(529,86322065752142),(531,3800421136337515962385),(532,53198971783200660266270860),(538,139104060407965),(542,810742502202146832),(544,9335169527061703000269),(545,129200602669086),(546,563014832191529054),(550,128658296397854),(559,508960089509019662),(563,62871706699349633019265160),(566,134702188298408),(572,581027580426731570),(575,138554572234864),(576,16241352782),(583,9297843626821280489496),(587,136355146301483),(596,9335169527061703123170),(598,66497856887830221931356300),(604,15436013683),(612,1085494517749383337),(616,1089950282311655439),(620,16913350779),(622,15704481907),(626,4722929499351238410332),(628,47834259185695),(629,391843406298734606),(640,133606368051413),(643,67626475421728),(645,123709018407072),(646,70376932425838),(653,14351864145614343323654),(654,4722911482202070376473),(655,14499438098204019736582),(656,14315123789751604543522),(657,14942159955973048975366),(658,55616823422429918951276689),(659,15089887040847405711394),(660,7711459685072970612876),(661,1139537714150564039),(662,508960090381475872),(663,136354475204704),(664,14942313105852063088706),(667,15436791927),(668,80273610948638),(669,1139539913106366621),(670,55616380669045303061651592),(671,1089951383434608754),(672,56825306493165181198278796),(673,810742502202245148),(674,136355549880497),(677,3187027),(678,1121530463943221474),(679,132506923581645),(680,1121529913448792245),(683,1090000317541171405),(685,1116991675178483832),(686,1053941280395296874),(687,1135040155125456974),(688,1090003616613032137),(693,544965794837291033),(694,68611041800172726217302071),(698,16241319966),(709,684627416971264024),(714,16242229367),(723,391845605254864921),(724,127558852821206),(737,9298280541963685331113),(743,702614872076328991),(752,111064097464474),(754,80273610948662),(756,80273610948666),(757,1053941280395296891),(758,16242262139),(759,139104463233197),(761,1008886590141939808),(762,4353868498392762802201),(764,76473708765686172778922184),(765,563016481593213022),(767,74962367014719950362837190),(768,1135044011537260713),(770,1135006073687965820),(772,1094503917571178700),(774,7453178230496528416800),(775,1053910490579599466),(777,544983389170819097),(778,14832722120),(779,531481386717691983),(782,544988887534665760),(783,1094503917571096746),(787,15704481870),(797,133055269265494),(806,1085492316847087784),(808,139103456174248),(816,101716369547383),(817,136355146326136),(818,15704481822),(822,3892699151),(847,138555110064257),(848,1008885488952279089),(849,508960089509019718),(850,16108011631),(851,14228791500),(852,4058499894839557218321),(853,1139544862251368629),(854,1094503917638443206),(855,14430077081),(856,4243142982560129671193),(857,14228791499),(858,139104396075209),(859,4058747597217511890986),(860,1080992563093430302),(861,123705796829338),(862,9298276034510532313135),(863,3468253628474060939289),(864,1135030261869674529),(865,16644751479),(866,16644882551),(867,118211594018951),(868,15705358447),(869,36574359983911165934223398),(870,1094503367412719816),(871,247715573772001294),(872,4612167936026263920666),(873,12416606354),(874,1139543212648366288),(875,9335043381186522202252),(876,8116959251233207746591),(877,123709823385754),(878,1139547611231568050),(879,103914385932346),(880,103914385932318),(881,86322065752122),(882,139103322218696),(883,139103321718938),(884,136355146293354),(885,1139534415011659936),(886,16643973198),(887,14362271774),(888,16980353224),(889,15704498299),(890,14315123807345938333762),(891,968360241816281229),(892,15100747895),(893,136347428249630),(894,16107036702),(895,132503030816906),(896,1139547611231699122),(897,1094504467595583658),(898,138547123134494),(899,10335526995),(900,136354475286558),(901,136355549806721),(902,1139543210634641553),(903,136354475286582),(904,136354475983053),(905,1135039057694302232),(906,2914851293618390671377),(907,15435948062),(908,15704383518),(909,4612231016112089522235),(910,465521373494125413362618785932),(911,7563885732483294199948),(912,1117019166458519654),(913,1085495067505434797),(914,1085494518957547689),(915,15704481846),(916,126454307012635),(917,1080992560945946667),(918,16108044399),(919,576514083986726944),(920,128657893744736),(921,129206173802669),(922,1135033558189662279),(923,1035907082286850064),(924,4501487472134567878682),(925,355801964828901393),(926,136351858401432),(927,33249260316405307319509009),(928,517946946456313882),(929,9298244509318241452204),(930,118211661627592),(931,3947959048583220944913),(932,797197610338566158),(933,4353949547791886106646),(934,131953543487632),(935,1135043453391888414),(936,1085491220020101280),(937,37783433413511580656222258),(938,4501523500931586908202),(939,806209208243904534),(940,4169459582458711498769),(941,4058747597217444741134),(942,129207784136843),(943,1080943079298834479),(944,1139543212648317098),(945,16241352734),(946,9150593937253400952928),(947,15771557918),(948,1139544862318485724),(949,132503232192566),(950,139102315430088),(951,136355885498548),(952,4353683833214512390169),(953,4464643520833666670617),(954,139104060407989),(955,6235720152578331345032),(956,1135006073687965819),(957,1085497268072218825),(958,138554706452539),(959,14228750535),(960,623996742093032377856596467912),(961,133605092835482),(962,129207717437594),(963,15101305032),(964,129207717478605),(965,576522881220599840),(966,14832730312),(967,1810641),(968,15101255884),(969,9150670557827942711496),(970,88517128732688),(971,128657626120396),(972,3624132623),(973,136904298889420),(974,14094540954),(975,15101305047),(976,14765695178),(977,4058639506978097152017),(978,4243233079294842822703),(979,123155504037921),(980,16913416315),(981,132506252378321),(982,136353804820632),(983,123709823721632),(984,133605831098514),(985,4353895502396998934550),(986,123709354016928),(987,8892389116998885998797),(988,436866758121570326),(989,139103993176218),(990,133605831188693),(991,133605831123098),(992,139104597319868),(993,118211594494102),(994,79168461332495),(995,133605831139506),(996,98416760938634),(997,8389615670),(998,123709823754385),(999,1139544309810544779),(1000,123155772473377),(1001,1099011915513651410),(1002,1121528813870399654),(1003,139104597278893),(1004,127558852821160),(1005,1135037413930541228),(1006,132506990739625),(1007,1094504467595583665),(1008,1121528813870252208),(1009,1058460825156141226),(1010,15101165721),(1011,16711950540),(1012,76171292834334579537576138),(1013,4722915982503632887863),(1014,3468253615829677219862),(1015,85772108693537),(1016,614061785242755238289490698271),(1017,139103993348301),(1018,72544182802608279392100431),(1019,355801964828868625),(1020,76473708761179823500034248),(1021,126454038716440),(1022,126449676247070),(1023,1121523863249158325),(1024,9335110968169972957372),(1025,4722929486155688968221),(1026,4501275802401184669725),(1027,4722929497701635309627),(1028,55616491349509745386070151),(1029,1121528814205984976),(1030,1117020815726657748),(1031,12685041810),(1032,481918149437308975),(1033,133605428011155),(1034,1008885488952279121),(1035,1139539913106628796),(1036,15906521293),(1037,1085491220020125856),(1038,132506990731433),(1039,1139543212648112304),(1040,1044962122311319752),(1041,1139547611231781084),(1042,9335137998015416770772),(1043,15906537681),(1044,123709018079389),(1045,6678442016945235722380),(1046,4243016880121228550169),(1047,1012654901145611788608533028870),(1048,442383),(1049,123615100291544634567647238),(1050,9298276039463033012434),(1051,129207381934285),(1052,1139539912435540168),(1053,66528239034471),(1054,128657626071240),(1055,74962293209726507833467080),(1056,98967590600758),(1057,85772108308513),(1058,1139540463198052540),(1059,14094573722),(1060,1139543212648358057),(1061,1139544312227045589),(1062,1139544861982859464),(1063,5838848023),(1064,123709890945181),(1065,131947905556534),(1066,562982392370028573),(1067,1116961434917298230),(1068,1139547610761625781),(1069,133605831123122),(1070,136905372737745),(1071,139104932864221),(1072,1139547610023592096),(1073,5755807515203023921174),(1074,123708816728209),(1075,8892393616749887152336),(1076,563014832191553595),(1077,4169428061659701846030),(1078,3210089279036695240729),(1079,35667554695511681882382361),(1080,1139544311153000629),(1081,15436013646),(1082,1139544312226742453),(1083,8892375600151817486536),(1084,9150148073741452017694),(1085,16309305557),(1086,133606435250389),(1087,851247403742085146),(1088,139102986346675),(1089,14765605011),(1090,1139543212648267957),(1091,1080992561818869790),(1092,138546720129083),(1093,76473708765677925569274061),(1094,6936804533563976482933),(1095,1139547061408858332),(1096,1085494518957662409),(1097,8375371313497647243314),(1098,1121528814138884321),(1099,909366),(1100,132506990485680),(1101,132506722107537),(1102,76171477315286115515269330),(1103,1094504467595583690),(1104,1134992874514653262),(1105,123705595469969),(1106,103915124400182),(1107,15638102220),(1108,1094503917571195084),(1109,101716369547318),(1110,127001244287006),(1111,1121528813467541680),(1112,1121530463204958380),(1113,8596714223584733315110),(1114,98416425255046),(1115,133605831139509),(1116,133605831139474),(1117,139103322218711),(1118,1053965464549842987),(1119,118211594109078),(1120,121510464561305),(1121,136903626702872),(1122,98967925956720),(1123,545000433883291704),(1124,132505379897520),(1125,1035951066040360999),(1126,8117477182782809980970),(1127,517946396499173398),(1128,136904298856605),(1129,101166680875153),(1130,129207784546474),(1131,131956831346800),(1132,9664061455),(1133,79172823998480),(1134,355810211233259542),(1135,6641602578040122064974),(1136,10469621787),(1137,131951865233435),(1138,98967590600782),(1139,9298240006267967455386),(1140,1089970077414260850),(1141,98967590600762),(1142,98967590600734),(1143,126449072070695),(1144,1094503917571063974),(1145,1094503917638443174),(1146,136355080093864),(1147,1085495068646342832),(1148,8929075406574271570034),(1149,224308023312483),(1150,8301958174457740894356),(1151,8966153565944704819334),(1152,1139547611231781052),(1153,435806883542358030672054009992),(1154,8117414155484147122321),(1155,4353868498392762998809),(1156,8375371309099063795754),(1157,6309281895559110844433),(1158,123709286916241),(1159,9335137998564702691516),(1160,129207381500043),(1161,103365435777184),(1162,139104060244156),(1163,1121528814205984944),(1164,16980517037),(1165,111610900471954),(1166,1139544862318485692),(1167,648578822702489642),(1168,132506990739641),(1169,3209945155602215018513),(1170,136355549880488),(1171,1139543212446679216),(1172,128646484713515),(1173,1139543211104600252),(1174,4058499894839288782865),(1175,1139547611231748280),(1176,4243237584543737667631),(1177,1121528813870399656),(1178,76473745663672969002844328),(1179,1139543212648317100),(1180,1008905284121591904),(1181,698111270704111638),(1182,1035926881885814886),(1183,126458870554720),(1184,70730425021172784260440081),(1185,133605092442262),(1186,4058639521273291726862),(1187,9187559540726467059880),(1188,1135035757279698987),(1189,1008859096243494927),(1190,139104597016733),(1191,133055269232695),(1192,117570471175457090184601610),(1193,15704383535),(1194,4612194984015730008111),(1195,1117027412125221016),(1196,463918595744325646),(1197,136904298438801),(1198,1044962122311016615),(1199,117570471193471488694116358),(1200,1121530463808970936),(1201,1085497267669303441),(1202,132506923409578),(1203,15100780698),(1204,614061785242768743040991707167),(1205,562982942729977882),(1206,1094507216374653142),(1207,123705796829211),(1208,83571139043352),(1209,1135039612953878697),(1210,117661100073106),(1211,62128916791326),(1212,1080994214576455824),(1213,1139534415548350624),(1214,1116971880478531599),(1215,133051108515864),(1216,1121528813467697312),(1217,139102986608828),(1218,128653062004760),(1219,1139547611231649980),(1220,1089970077414260859),(1221,1134992876326101017),(1222,1080949679992348697),(1223,8929237562552223432864),(1224,8264992619920727711840),(1225,3468253615279787155478),(1226,828761849050955933),(1227,1085491219214500000),(1228,1085491217066885265),(1229,1085491220019675289),(1230,1044959371652284474),(1231,2393596696664114799487050347438107),(1232,4169428079254035619857),(1233,8486150854380981010479),(1234,139103322112160),(1235,1080949682677350433),(1236,1080987065535692849),(1237,8264843959342521901081),(1238,9150233644879191466009),(1239,133606435201239),(1240,133605428486346),(1241,8928926776787827171359),(1242,138546719875087),(1243,1139540463197946044),(1244,133055940354144),(1245,136355683197048),(1246,128657893843040),(1247,846777896358117521),(1248,8255332430),(1249,139102315061402),(1250,1139543212648317117),(1251,136355549028430),(1252,1117024664687747178),(1253,136354475286606),(1254,9150593965844059193473),(1255,9150670551227517247617),(1256,136355549028382),(1257,9150639026026702135339),(1258,1090001416717254861),(1259,120960373588107),(1260,1117024664419311718),(1261,1139543212648202444),(1262,247715573772009497),(1263,76167639874543794892013600),(1264,138553498542158),(1265,85214298890254),(1266,797216306264137770),(1267,355810211233259546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276e1ca839913b5 0xeb24f4c0b911b9 0x10ac48a43ad83aa 0x24d60aa893493d7) (w 0x1a6a2afc55f0cb9 0x18d24f6c4b7097a 0x27be4f686330962 0xcd208cc37d0231)) (q (w 0xdf41dc433586fa 0x46e1be811a8773 0xeca1ebc37d07ad 0xdf41d843b386fa) (w 0xce61be83388763 0xcda19dc37d0675 0xdf416d433786fa 0xb761be82dc85b7))) (q (q (w 0x17ea16fc37d05bd 0xdf43f645fb86fa 0x1fae1be87ea8fdb 0x5ba13bc37d04ed) (w 0xdf4008416f86fa 0x11161be84448023 0x1afa30ec37d0c39 0xdf440346bf86fa)) (q (w 0x264e1be8992900f 0x218a401c37d1005 0xdf4306486386fa 0x1a54118869c86fb) (w 0x167a306c5190a26 0x160403481430756 0x27c62ed865b028a 0x27c24f9c34b0cd5)))) (q (q (q (w 0x176a4f8c9f3023a 0x76430d84d10756 0xf041af80190b3e 0x176a268c9f113e6) (w 0x3c41af89b39366 0x23442dd40f189a2 0x45a078c85d01e2 0x234609084d181ca)) (q (w 0x57c201822d0401 0xfdc45842018462 0x100e21d842d079e 0x100c4058789079d) (w 0x100e24187ab0fce 0x53605d814d0b8d 0xd7c27e8013066e 0x100e1a58403060a))) (q (q (w 0xce221dc3050669 0xc1419b49f1817a 0x1d0c135875093e7 0x100c267835b052e) (w 0x133c3d587e70e46 0x100c26788950806 0xfe0e7803e8807 0xe1407883550805)) (q (w 0x100e3c3898e81e3 0x99445783550696 0x275413f472384c6 0x9b41df83bd08d2) (w 0xef41358402877b 0x1c8c1aa834b06b6 0x26021dec0f108de 0x99c1dfc8af0f0e))))) (q (q (q (q (w 0xb6a134c3bd04d2 0xa1419c43bd8556 0x1a0a391c4fd0807 0x4623a1c63f01e6) (w 0x1d6c2ea489580ce 0x27d627f81bc915f 0x253a4fbc28105b9 0x4624fcc9ed06a6)) (q (w 0x196c034c069024a 0x27ee4fc859f0172 0x160444d82f50625 0x253c4f683f713f6) (w 0x49c3c545958b2a 0x27b427e834b0cf2 0x27e42cf865b129e 0x15d62ba85950d2a))) (q (q (w 0x9fa2cac0e30229 0x22fc2f0830b0582 0x45c08c80e30166 0x22fe26885ba8f17) (w 0x1f824a7c2bd05fd 0x245a0d8c80b0362 0x15d431949ed885e 0x27ee225850c93f3)) (q (w 0x14324fec9f90a19 0x145c1d849ff88ae 0x3f43bb88e89403 0x14323bbc25504a2) (w 0x74c4744a038a26 0x354055808311a6 0x89447440d381a6 0x2143c7810e81ab)))) (q (q (q (w 0xcbc32d408581a6 0xfa441d8686940b 0x15140f68207091a 0x23a411280610d36) (w 0x1ddc0ec81d30d2a 0x16ec07c805b00b2 0x35611580d48a8b 0x21402c854504da)) (q (w 0x9400d80270eee 0x264076853f003e 0x2162dd85810b3e 0xd8c2a2c32106e1) (w 0x32c04480610542 0xdc23bbc3af0036 0x14fe29f8a07813a 0x15413681050eee))) (q (q (w 0x1dde02c80d500b6 0x129c103809b03d9 0x18448283270726 0x74c47480ab04a2) (w 0x16402d80d50eee 0x74c21442078b76 0x41c12a825111d2 0x34e2dd820701a6)) (q (w 0x1a5430d83ef10d1 0x22c29480ad00e2 0x14fa103c69d13f2 0xbc1038041020a) (w 0x1914128825911d2 0x81e06a801f04da 0x74c47480ab1055 0x234a103c20700ee)))))) (q (q (q (q (q (w 0x81c02c82550e3a 0x16042dd808501a6 0x49c09481230b3e 0x2802069c11d0bb6) (w 0x36434d808b05c2 0x434083822f06ee 0x73402c825511a6 0x1ea45028694821b)) (q (w 0x9b4045825900e2 0x2ac47481d3005e 0x43406a89f9015a 0x41c01788f8840f) (w 0x43406a820701c2 0x4044df88e8840f 0x23a2214c0d50156 0x384017807b132a))) (q (q (w 0x43406a82070852 0x4a409185810b76 0x436069811d0bb6 0x3e4136807b01c1) (w 0x1e3c04540f981fa 0x10a608780df040f 0x16412a88d301ba 0x149447444a7839a)) (q (w 0x149606a825101f6 0x384087803105a1 0x9b40e988e90156 0x129c06a80f90a4a) (w 0x4a409185810b76 0x176c08680d3023a 0x167c09385da81a7 0x1fc08740d381a6)))) (q (q (q (w 0x436039811a81ab 0x27f2253c1d91331 0x1ea434d86950a2a 0x149412c81868a4b) (w 0x21943f3865b0892 0x20a434a80d30cf2 0x34c33c811d094e 0x160409285da8a4b)) (q (w 0x14964d9859f0a4a 0x7642c081210bb5 0xf041cb85bb0032 0x34c33c811d0552) (w 0x34c33c80af0a4a 0xe744bd40af8a4a 0x27e4434869c8a7f 0x1a5430d844b0c8a))) (q (q (w 0x222c3f2471d815e 0x5041e0819b06be 0x19e408e871d015e 0x1b92057c52501a6) (w 0x1c74057877786ba 0x2be06986790a4a 0x22a069c4490a19 0x16ea06dc10901b6)) (q (w 0x1cc4a245258712 0xddc05783b48e3b 0x1d6622587589057 0x183628b860d0d35) (w 0x222e215881f136d 0xbc43db83fb0ff1 0x20923dbc27904fa 0xfd43cb47f98416))))) (q (q (q (q (w 0x27cc40c48258642 0x20861fb882091f3 0x45a0d2c42b0349 0x137c286497b80ce) (w 0xafc0d384f8932b 0x197a15fc4390ec2 0x1b0c28649998a22 0xaa41cb899a9367)) (q (w 0x16c17a808a936f 0x199c261862e937f 0x7f60fe87fe93e7 0x6ea3ffc321090d) (w 0x89c2a8420f841e 0x27f601081768aa3 0x9fa500c7770281 0x5143e685010f5e))) (q (q (w 0x7860b081e0940b 0x1b941ca83f911ed 0x26de09b89b69413 0x1432505c223118d) (w 0x115435b4a0d88a2 0x1c1638285dc8d6f 0x1c562b787150b55 0x4740a2813d0b8e)) (q (w 0x200e2898802941f 0xbdc3c34a118c6e 0x1964039861885ef 0xe6c34f46198bb2) (w 0x1a7a509c3c1073a 0xeaa50ac34b1176 0x285e1af859d134e 0x284c30c898d0755)))) (q (q (q (w 0x1ddc34f498d85c2 0xb844c6859d0782 0x263430c8a16931b 0xe6e170898d0736) (w 0x176230cca150781 0xb8430c86690736 0x238c4ee439b8cee 0x104a30cc5d90c62)) (q (w 0x18642ce44138692 0xe6c09e811d0286 0x246c1b8439b8cee 0xd743c3461986de) (w 0x13c43ed46698282 0x12f4286491b8366 0x21ae033886a931b 0xafe1fa82bf126d))) (q (q (w 0x692509c3d10951 0x207c215891707a2 0xb443c584f8834b 0x201c2dd82490d3a) (w 0x84407281e51022 0x19ac0e0811702ca 0x23743ad80c70d0e 0x1cc22b80af13f2)) (q (w 0x10441e981970bb6 0x1e2e09e853e8d0f 0x2bc45f8a1584b2 0x183433c85db00e6) (w 0x22fe31980110d0e 0x143c34a80f10d35 0x22fc34e4a178a22 0x1a1c3068679142e))))))) (q (q (q (q (q (q (w 0x1aba306c0110c66 0x19ac08b80e30f76 0x237405c80c70b3e 0x176c0398633015e) (w 0x1836306868f0022 0x4422b89f91405 0x1b6a306c60d0d3a 0x50c07180e50a4a)) (q (w 0x237405c859f022e 0x2bc039860d0cf2 0x149600886330bb6 0x2fc061882f022d) (w 0xe9e1d380e5080a 0x101632285250cb5 0x12a44748561016d 0x62411885ef04c6))) (q (q (w 0x17b43d4808f0daa 0x19143be8187080a 0x61a05bc263080a 0xe9c1da452584c6) (w 0xe9e340864f0bfa 0x42c2cf808501f1 0xe9c2dd83cb021e 0x1294102827f0526)) (q (w 0x1a6c03a80af091a 0x25e447484a31056 0x13dc27c8817035a 0x9ac319861b1056) (w 0x45a03ac26704c6 0x16040338759047e 0x269433c807503a6 0x9ac05b86950a4a)))) (q (q (q (w 0x186c3b184fb015e 0x10142f686450efa 0x22c020806480eb 0x2bc4f340418112) (w 0x1cc28282da80cb 0xb9c202861b0ec6 0x38c03240858d2a 0x1d8c04282ab06e6)) (q (w 0x101427d861b1056 0x19430d40858cb6 0x28542dd80e50cb6 0x1df43b180850cf2) (w 0x1942032c4050c8a 0x12a448a83d1103a 0x1940d2842b103e 0x17b4322877d00ea))) (q (q (w 0xaf42334065880a 0x216039845e80eb 0x2be04781890da9 0x17b44c183931001) (w 0x137c27186df0726 0x138c36f40b780ca 0xe4c27c806509be 0xa941f4863e834b)) (q (w 0x3e401380251076 0x42c14c810f0dc6 0x190c1c9853b026a 0x19426f85ed0856) (w 0x26ec0d284ef091a 0x9ec255820503fe 0x282c3104027816e 0x123403284df0a06))))) (q (q (q (q (w 0x9e013897f1376 0x9c4dc813d0f5d 0x1f9a013c393016e 0xa144ce40f984f2) (w 0x18ec0be85f50832 0x101c281834f0536 0x262407c89b90c72 0xe4c13d853b0946)) (q (w 0x17b40d280b7004e 0x1d8c4bf806509be 0x2dc13c802700c2 0x9e43574027929a) (w 0x138c36f8026816f 0x27aa013c06509be 0xa9c3c641a5903e 0xd742fc41ad81c2))) (q (q (w 0x11c428e420586ae 0x20406a423f89f6 0x1354250877e8103 0xa4e09f808a81ab) (w 0x174200cc78f0031 0x1662153c5d90a32 0xd5e2ea8673024e 0xe9e1da8707066d)) (q (w 0x19da202c2bd0fc5 0x253a120c241102a 0x22542bd42a38546 0x13442ef44078baa) (w 0x1c6a22fc6490b7e 0x136c3454467888e 0x145c31e44718c7e 0x2782255c49713a6)))) (q (q (q (w 0x177a277c9cb0462 0x21740d845058a26 0x54604f81508363 0x16c228ec49501ed) (w 0x16942b285871246 0x3428a855a8a4b 0x16064cc86588ac3 0x167e2ad850f0c09)) (q (w 0x46403184d10a49 0x15dc28b858280c7 0x16c6287865c8a4b 0xad2105c20b11ed) (w 0x1f44c745bb8146 0xcda2edc9a50652 0x126c3ff43378a06 0x15c4270857c8beb))) (q (q (w 0x183603986268bfb 0x186e28184fb0995 0x13a618284e90025 0x17b435986eb1362) (w 0x189e26c83870e4e 0x191626c85f50bd9 0x189e32286270cc9 0xb1c0d788c9087d)) (q (w 0x125441185f50fae 0x199221fc4d90bda 0xd8a2fec5fd0252 0x1a9c13c82bd1362) (w 0x189c21f86450bda 0x13842db4363823a 0x48c332443f8b5a 0x10fc1c983628c8b)))))) (q (q (q (q (q (w 0x189c4de84d90c8a 0x8ac1364363823a 0x364087462783a6 0x7340da88d30526) (w 0x13dc24e86270bd6 0xe4c2f6825909f2 0x191421f811d09b2 0x49c33241b58bfa)) (q (w 0x26f20dac1b5130a 0x13641b181b5134a 0x12f42ba41b5823a 0x15d609f862686c7) (w 0x11021d4c27d0751 0x115c38e4441871e 0x17f622386ca8bd7 0x1d4a313c2cb13a9))) (q (q (w 0x11543ad44b18962 0x196626087b28c9f 0x812201c4bf0805 0x114c048420586be) (w 0x3fe07f850c8123 0x12c225fc4b30bf9 0x143c27244b189ae 0x104e1a5841289cb)) (q (w 0x1a03ec3bb00f9 0xcda2fec22b044a 0x1cc32b4337818e 0x19ae44a857c8cb7) (w 0xddc1c383b51379 0x19e626c81b509f6 0x1c9c0da86d9066d 0x240219bc6790cca)))) (q (q (q (w 0x18a233cc4f70596 0x1a1e318868185b2 0x44332860d022d 0x1b7433141b5836a) (w 0xcdc00984d90622 0x123430d860d8bda 0xcdc0098311090e 0x88c4c2461b8bda)) (q (w 0x1e74357861b0e4e 0x6d407183110c1a 0x6d62f683370026 0x134219bc06b0381) (w 0xbac1cd460d80e6 0x16f4072864685d7 0x15fa1cdc8e30a2a 0x209230dc5830a2a))) (q (q (w 0x198e4d2875105e2 0x1a3e2c2850f0b05 0x192234ac25310e1 0x16e234dc6470a1e) (w 0x191a34ec5bd0a2a 0x16e2365c6430a2a 0x18f236ac5bf0a22 0x165a36cc67d09b6)) (q (w 0xbb2371c8431356 0x12dc28646eb9102 0x15ee46d857a8e0f 0x1962282c5050ba1) (w 0x2e43dc471b8172 0x1884260863e8e3b 0x261c0d988228ea7 0x1dfe064853c8efb))))) (q (q (q (q (w 0x1e4a3dcc94b0ba1 0x4c41dc47e38692 0x188426f86328263 0x1ffe46e87628c67) (w 0xc4a013c0270f51 0x13c0be84210862 0xacc1b783730642 0x13e414184208567)) (q (w 0x1ffa141c2af0862 0x18ec4bf80bd025a 0x44319831300c2 0x19426f80270b5a) (w 0xe3c15982828c77 0x1f9c31d89b88567 0x12043d485ed0566 0x1eec02782828903))) (q (q (w 0x1ea42188421071e 0x21b2141c5ed055e 0x140c48345ed824e 0x1eee3e586368c77) (w 0x1de23e5c4fb13bd 0x9ec0ab82fb03ae 0xedc31c41d78802 0x13ec3e584db0ae2)) (q (w 0x1b640eb80610f4e 0x8c413c837701f2 0x75e39a843a81f3 0x1204200855101f1) (w 0xbee30a801681f3 0xede193878f10ed 0x140c19ac7350669 0x13c3ce83050026)))) (q (q (q (w 0x5c4b2819d00a6 0xc9c00c861504fe 0x120426c83b707ee 0x5e07c86f101f2) (w 0x57c0fe829d0815 0xc9e2a8848081f3 0xc9c200c22d1269 0xd841a782a505ae)) (q (w 0x1bc424084950866 0xddc28342d7870e 0xe1c4de843f0c8a 0xb5e240890105ae) (w 0xb5a193c2a5125d 0x100424042d78726 0xb5c12b84f10346 0x6d41e781c88347))) (q (q (w 0x68c19341c98902 0x16420d1c4810de2 0x4a16bc5a309b6 0xa043568735069e) (w 0x18e2193c4d90902 0x18ec00944019112 0xd6c1a782d70db2 0x68c152832706c2)) (q (w 0x117a193c1a30f76 0x4426d89b50d82 0x10ee0d1832705a2 0x100436c852d08fd) (w 0x11fe091817288bf 0x10ec16885ad08be 0x68c00b83770db2 0x5e1938787064e)))))))) (q (q (q (q (q (q (q (w 0x5c28181d706dd 0x12040d583530026 0x68e26c8061055e 0x6740d5c61f0669) (w 0xabc00985030006 0x13c0d541d789b2 0x120428181d702b2 0xc141b988830026)) (q (w 0x5c26c82af06de 0x1841a981a30ef2 0x140c30b8470809f 0xabc1b781a3860a) (w 0x6ae200801709b2 0x6ac1e682210909 0x13c1b784810932 0x18415783530026))) (q (q (w 0x1532027c01709b2 0x68c3c441ab8932 0x68e26c84010fce 0xabc0d183cd0631) (w 0x136424087e70f0a 0x442f681728347 0x100416b81a30db2 0x136c2c2404f809e)) (q (w 0xabc18941a38ae2 0x120402780131362 0x16fa027c4d9002e 0x7220ebc5ad09b6) (w 0x2204176892f07fe 0x125400b877d036a 0xbb41168481009e 0x12043be81b51102)))) (q (q (q (w 0x9fa0e4c04f002e 0xd9415284190f42 0xc4c3f3822d125e 0x208c0e4843100c2) (w 0x88600b8481009e 0x24d40fe82a501f1 0x261c0e4842b0442 0x5c027877d1046)) (q (w 0x50c0b440178902 0x3e61ae850a809f 0xeda0e4c8650f21 0xcc020422187ee) (w 0x1fbc031403383a6 0x10ac42587f88083 0x464033801080c7 0x2e40a28565023a))) (q (q (w 0x23fa193c5ab0b4a 0xb1c3f04335800a 0x19c2684365922e 0x10ee1e680a08803) (w 0x13e21cfc39f07b9 0x19321c7c437071e 0x14d40a443dd92e6 0x117e18886c68293)) (q (w 0x4c2240c87d0c11 0x19c2ec413185d2 0x125433c44f18afe 0x145c289860e8a0f) (w 0xf9c0c5840e8a6b 0x50c19385868acb 0x5f2193c3870cc6 0x218416386b31046))))) (q (q (q (q (w 0x1f9c1cc834b06aa 0xc4a163c3270d3a 0x5543ea432786ca 0x15441ee45ed829e) (w 0xfdc1db8297079a 0x27e4193834f068a 0xa5e2618013097a 0xfdc14b895d07cd)) (q (w 0xa5e2618013064e 0x70c2ee81d90fe1 0xf3414b80110d22 0xc9e25b84bd13f2) (w 0xfa2304c1d912d1 0x9fa295c45d0a56 0x64424b88d510f6 0x4c28486091122))) (q (q (w 0x177425e89f90986 0xc9c0e184b7052e 0x2841b842978022 0x130c00983111172) (w 0x11a2193c4bd13f2 0x14043cb86b31032 0x130c009831106de 0xc9c25e89f9079a)) (q (w 0xa5c00c4327852e 0xd4c3fd4297864e 0x1b142618013025a 0x18261a782d0864f) (w 0x1304193834b0ce5 0xc9e36284c30026 0xc9c1a583b50ce5 0x130427e86090b6a)))) (q (q (q (w 0x4c1bb82970d8a 0x26c19a43278986 0xf3a19ac7b10916 0x12f44fc8335106e) (w 0xc9c26180130626 0x27e418882970d8a 0xa5e2618013097a 0xec2193c3530025)) (q (w 0xc4c15789b106ee 0x130432a82e709fa 0xcd41e7829711ae 0x12f44fc86c50622) (w 0x130433984c30026 0x1b1426180130696 0xf94267854c866b 0x1f4a1d8c7b1067a))) (q (q (w 0xc5446a819d0516 0x6761d883130012 0x25ea145c0b91129 0x1f343f343b18242) (w 0xaa43c3899a8983 0x18ee1c289808c3f 0xdd206dc13301b5 0x2492099c9e3077a)) (q (w 0x123c41d43758696 0x26bc2d080650bf2 0xd2c2cc83430692 0x1eac21687e2891f) (w 0x1e441a5848f0b3a 0x10b4433448f8686 0x1e1c1a187ab0f22 0x17ec03245f98692)))))) (q (q (q (q (q (w 0x1674224834b0b42 0x2272322c5930bf2 0x138c32285ff067a 0x123c1a183490696) (w 0x104c2d1433d8bf2 0x2614286433d867a 0x164c19e859b089e 0xcf425b858e867b)) (q (w 0x11a219ec34b0b42 0x1eac21b84f904c6 0x143c28a85a30b3a 0x1e441a48787067a) (w 0xcf61a585a10686 0x164a227c2d70a19 0x23c4032448f88ae 0x19161c986d68bf3))) (q (q (w 0x201a326c451100d 0x168c289859308ae 0x3344a183630c8a 0xc004805501da) (w 0x19162c8858d0b1e 0x144c1b188070b21 0x113a32ac58f0b46 0x1682227c5a30a26)) (q (w 0x1fec25b83cd033a 0x123c2c78655089e 0x6c03a419d8b1a 0x117c14683130682) (w 0x18241b788130b16 0x12dc2d083630622 0x67200dc7fb0b1e 0x22e41e78419086a)))) (q (q (q (w 0x28342cd40759026 0x168c16b819d0a26 0x6c2c680750726 0x19342cd40758c8a) (w 0x16342d1819d0a26 0x676322801b0b22 0x1d842c980850b39 0x10940cf89310b36)) (q (w 0x6741c9825909f2 0xaac03a806507a2 0x16342cc85890b22 0xf1423c8a0c80eb) (w 0xf440f182290b36 0x26c4182806512fe 0x16642c8858d06de 0xd8e3e38064833f))) (q (q (w 0x1d40cf83930339 0x1d6322801b0b1e 0x14642d082310b39 0x1384506419f8a2e) (w 0xaac0428592878b 0x163423a83c30452 0x120403281e312fe 0x166c40b842b0b3a)) (q (w 0x13dc246819f078a 0x6741c9825909f2 0x1e9c322801b00ea 0x16342c885890dc6) (w 0x6e08e858f0b2e 0x1d6289819f0b45 0x18a2042c74100c9 0x165a0cec6310a32))))) (q (q (q (q (w 0x4a433d407580ea 0x17420cfc5dd0b06 0x194a1e2c577112a 0x18443398577084e) (w 0x146445e44278482 0x4425582310e56 0x27c0518370889f 0x6d41c3888103d2)) (q (w 0x47403685b688bf 0x46c08c80e301ca 0x11e628c853480db 0x175c4db88550b6d) (w 0x4a247c4790cea 0x5b41a5821b017a 0x123c0c0859b0d06 0x183c23781e307a6))) (q (q (w 0x13f4262823101e2 0x1a3423c86750c5e 0x12ae45d881a891f 0x175a262c3870cc5) (w 0x18bc09e85b70d7e 0x19d426284790cea 0x1b944cd453588f2 0x166c0a182a98552)) (q (w 0x125c28789490a6a 0x11e433a8641091e 0x2e4036448f8d1a 0x1a4c320862f0cb6) (w 0x11e433a848f0a22 0x27241af859b0bae 0x11e433a848f08b2 0xd7c15486ca80db)))) (q (q (q (w 0xaa41af869a8553 0x2522154c06d032e 0x65c227863d0a26 0x18ec321444f80da) (w 0x113c4a4869b0a22 0x15c222cc06d032e 0xe1c260848f80d2 0xaa42c880b90c72)) (q (w 0x1b40cb85c9089e 0x123a24bc4591252 0x18e41c383c105fa 0x2e422c84970d96) (w 0x172422782a90b22 0xaa603681971252 0x15fa22cc5b10cbd 0x18c2247c5850a22))) (q (q (w 0x181224bc6370a22 0x176229ac9390a26 0xcf22c5c5df0a22 0x18d22c6c14d0172) (w 0x17222ccc6310a2a 0x5142c885710516 0x65c494844f0286 0x1b6154811d00da)) (q (w 0xaa633985130d15 0x113e2d1850f0b41 0x15da2d8c1850286 0x1e92307c5850a26) (w 0x11e433a461187da 0x18a4289863688f3 0x258415486b70c8b 0x61429a822703f6))))))) (q (q (q (q (q (q (w 0x19560e781d50386 0x10dc05c81ad00e9 0x9ac37584f50e12 0x8c438781cf03aa) (w 0x19540fc81fb0166 0x8c44e681f500da 0x7540e7806d0caa 0x198e27e821a8cb7)) (q (w 0x160c384819f1129 0x79c4ba45838462 0xfa43d383d3035a 0x117421b83c507ce) (w 0x7d413586eb09ea 0x1c840b281f903f6 0x1c3c0ee866302da 0x273432d85830a2e))) (q (q (w 0x19540ea81cf0462 0x13d20d6c1d900da 0x1c840d686eb0a56 0x196c331816502da) (w 0x8c438789cd03f6 0x7540ee806d0caa 0xfa420341ad839e 0x1b943f2829b0fde)) (q (w 0xe64331816502da 0x1f940a641e7873a 0x13d422e81e70956 0x1bac176839903f6) (w 0x7540ee826b016a 0x79e0d681cf03b2 0x24f2176c1c313e9 0x5542cf81810d6e)))) (q (q (q (w 0x70c03681f50ed6 0x18d21e2c1cf03aa 0x2e4203c6370a1e 0x16c4382868f112a) (w 0x1a3a255c11d04d2 0x1b427f87050d52 0xd6c230850a8a2f 0xf14255851709aa)) (q (w 0x73c0d6846d03ce 0x6b60e181d503b2 0x70c27f86a9091d 0x14442d141e78b16) (w 0x1b542c5811f134e 0x142e0398580878b 0xd7c0a683c50232 0x162c0f3895b0696))) (q (q (w 0x6b4036869f048a 0x514354861a83cf 0xe6c12343c589fe 0x2744295c53f0a2f) (w 0x7ac28e870b0d96 0x79c13580f703f6 0x77403684fb035a 0x1b2c27d852a81ef)) (q (w 0x15ac34b41ad93a2 0xf1430d81cb0b3a 0x16640d68143028a 0x82c23641ad93a2) (w 0x1eac2348439086e 0x6b60ee849b035a 0x109450484151391 0x13d427b83c3079e))))) (q (q (q (q (w 0x7a405181ad0906 0x1b427f84fb03d6 0x7ec3e041ad81ee 0x141c3f341ad835a) (w 0x8c40f081eb03cf 0x242424141ad835a 0x240405181fb884a 0x7840f581e9092a)) (q (w 0x11e427f84fb0e16 0xf16212890884d7 0x13fc27d81fb09e9 0x1c820fdc1e90146) (w 0x11b406387250cb2 0x22643e184390026 0x7ec23e849b04fe 0x1c3c23c80f703ba))) (q (q (w 0x1b413582310e12 0x7a4051809b035a 0x7ec00c888083f7 0x1b413580f7071e) (w 0x184439041fb835a 0xa840f2846b08db 0x140ba86f10e1e 0x7ac0f6815f1102)) (q (w 0x8c40fd806507a6 0x1b40d6847904d6 0x283c310400581ee 0x16c43b88406835b) (w 0x1dc20fdc4fd0e0a 0x8bc03a864509fa 0x14140c281dd043a 0x11f41e9426b800a)))) (q (q (q (w 0x1d223ec18112c2 0x196405c80c7064e 0x774135847d0552 0x14143228185048a) (w 0x1cc22c426b800a 0x162a193c2690e0a 0x265a193c3270a16 0x26c40f6447d828a)) (q (w 0x206416083670146 0xf040a1883d04fa 0xb0623480f50f0e 0x1e040af888303d1) (w 0x20d2206c2a5081a 0x9ec0f581e90146 0x10343ed878702c2 0x11a423582c1079e))) (q (q (w 0x1cf4195804284f7 0x10e09e89b704da 0x1e5c28080a303d9 0x9ec17887ab05ee) (w 0x163408c40a384d2 0x162c24b811d0286 0xd2c11a801284f7 0x162c13d826d043a)) (q (w 0xc9c051869f092e 0x77407b800504d6 0xf041cc8032800b 0x27c2dd4033921a) (w 0x16002880f0012 0x760c7801d051d 0x19c09080bb0231 0x3de03984ee8147)))))) (q (q (q (q (q (w 0x8d631e85130c91 0x1d52135c75500c9 0x15441e9427b89f6 0x91a147c3f70302) (w 0x13fc27e84fb133e 0x1b4032823503c6 0x91e322816d0a0a 0x27844ac87c70025)) (q (w 0xfc30782e100ce 0x170c24c853502ae 0x614002848510b6 0x91c1ec83cf0a0a) (w 0x16fc28985b2807f 0x91e0e186b682af 0xfe322806d007e 0xa3c1ee83c508c9))) (q (q (w 0x13fc27d83f70302 0xb0401f82a88583 0xfe0368479030a 0x101c347873f0e09) (w 0x1d6a160c06d09fe 0xefc16042f789fe 0x1a22160c03f0956 0x18b2195c68b0a1e)) (q (w 0xf4c0c0863f0eaa 0x1b427d80f108de 0xe6601f82c10492 0xefe2cf82510d79) (w 0xbc43d583831079 0x25cc1df81b308d2 0xb04195803f01ea 0x23421dfc3990a1e)))) (q (q (q (w 0x16fc38283dd80ce 0x9542cf440d8d36 0x25cc1df840d04a2 0xb041cc868f0656) (w 0xf0448d89628583 0xfc16082fd028a 0xe660a284aa8583 0xfa1dfc8fb0829)) (q (w 0x23442df440d8732 0xfc19386bd0a1e 0x105634787050d36 0xb0420a83970085) (w 0x10344cb87ab05e2 0xbf401f832b01ea 0xbdc01f840d132e 0xfc193806d080e))) (q (q (w 0x1d0a021c03f04d2 0x10c0e185d500ce 0x3c423783d30302 0xf4c0c08737007e) (w 0x76401f80f108de 0x5b405a403f8086 0x13fc0dd8043007e 0xfe03680430386)) (q (w 0x192078c9590025 0x13fc3d141bb8916 0x764347806d0386 0xfc22c803f0086) (w 0x1732021c387007f 0x5142c988d90d9e 0x18941e0811d0286 0x50c14585928583))))) (q (q (q (q (w 0x13142e68625023a 0x10c16082fd0ae6 0x129427b4043807e 0x10dc4e6827f04a6) (w 0x1c82160c2310872 0x1dd44e642f18eb6 0x1b427f82f0864f 0x207419342f18e1e)) (q (w 0x2732193c2c10462 0x11b2206c25704a6 0x8c438787dd103a 0x10e02184ee882b) (w 0x1492236c8991229 0x5b427f8071066e 0x19442d83378e1e 0xf3c3908469082a))) (q (q (w 0x8c4002806d103a 0x75423c8043007e 0x216c19b83f2882b 0x8c4021800500da) (w 0xfc20a843703aa 0x1c2219bc3d9079e 0x17d435343f380e6 0x132420a8437000a)) (q (w 0xfc11883370e42 0x13fc4fb433783aa 0xfec26483e505c2 0xf4c1f982f70e42) (w 0x10c03681d5066e 0xcde01f82310e1e 0x103448a86f10581 0xfc19b82a10462)))) (q (q (q (w 0xfc11882f08583 0xfe43a4846a85e3 0xbc4160806d09fe 0x1bc42f783268583) (w 0xb0419b803f08de 0x216c49542f185e2 0x1944848231081a 0x13fc27d82c105e2)) (q (w 0xcdc23c800500da 0x1b417642c1807e 0xfc118804307e6 0xfcc160842508da) (w 0xfc1188337081a 0x1aa447642c18086 0x70c0ec81cf087a 0xbb627f887508da))) (q (q (w 0x157421e874711d5 0xc9e24e87c085e3 0x10e40e181d905e2 0x1b402182c105da) (w 0xc9c16042f1807e 0x229c47b4327807e 0xbc4193815510b6 0x1b41768439086e)) (q (w 0xbb601f82c1000a 0xbdc49e879107d5 0x1c0a788ed00e6 0xb04021806d1082) (w 0x10dc21c82ed07a6 0x129446442ed807e 0xe1c01f843709ee 0xbb617682c1007e))))))))) (q (q (q (q (q (q (q (q (w 0x70c03684ff123d 0x258a176c2ed03b2 0x243c01f42f183b2 0x11a217bc2c105da) (w 0xbdc17884ff13ca 0xbb6160806d05da 0x23ac27d880511d9 0x96412b82530a86)) (q (w 0xfc03682ed0492 0xc343ca83c085db 0xbde1d7807300d6 0xb0401f82650989) (w 0x27a419e8040861b 0x6b40c389968083 0x75401f82c10086 0x27a20d6c30d05da))) (q (q (w 0x62c4934327824a 0x10219bc1d504da 0x51409e8143023a 0x1cc176830d066e) (w 0x6b401f80430582 0x10dc19284f68083 0xfec40e8a0911ee 0x1b3403241ad83aa)) (q (w 0xfc0d688ae864b 0xbb418680410b8e 0x10603684ff0582 0x104105839505ed) (w 0xb040ea8043071e 0xfe01f82ed061a 0x2744020c3dd0c35 0x190c28c863c8087)))) (q (q (q (w 0x16e428c85b2835b 0x1a4c288868c8417 0xf0c23981ba8583 0x146449c42ed860a) (w 0x741f4400d801a 0x7040de81650386 0x514021401d89fe 0x1b9a021c03f0e16)) (q (w 0x162a17bc70b01c6 0x782186c48f00ce 0x146427841e184a6 0xcde15380670aee) (w 0xe3e0e681d30019 0xe5633985190d09 0xa9c09c83370231 0x82a1eec11d007e))) (q (q (w 0xa9c05c83dd0d7e 0x13421eec03f035a 0x4fc105c20b066e 0x4741ee8075026a) (w 0xf7601f81ad054e 0x70c1c783370379 0xfc0f0806d09fe 0x8bc416807483c3)) (q (w 0xf740f0826d043a 0xfc15381ad00ca 0x1c041e2890083c3 0x1b427f84fb03c2) (w 0x23e43f341e1800a 0x4c42f84f909fa 0x7841af834b029a 0x9fc1a5862683c3))))) (q (q (q (q (w 0x13e427b835b0942 0x217c0f0847903ce 0x13020f0c1e108f2 0x84e0a288610426) (w 0x15bc318806d0eb1 0x78401f819d0426 0x18920f0c1e10b8e 0x84c2b781cb0e8e)) (q (w 0x67431786310c42 0xfc35c41cb807e 0x12540e38934866f 0x1b413d41c78e02) (w 0x71c03281cb0492 0x140f0825704a6 0x15c43af86a884f7 0x9ec01f806d09fe))) (q (q (w 0x71c135427b866e 0x1403684fb035a 0x94c12b8249007e 0x9ea002c1cb03c2) (w 0x1a72002c0050426 0x14fc020c0330082 0x1c2c4e886cb0752 0x1a720e3c005007e)) (q (w 0x71c021c13d0086 0xfc03286cb0e16 0x99402041c7800a 0xea44e881c704b2) (w 0xfc03286cb0e16 0x12743554041800a 0x9b45008232838f 0x186a0e5c257039a)))) (q (q (q (w 0x71c2b081cb0762 0xfc00282f70e16 0x72e002803f13a2 0x1c2c0e5853f0d39) (w 0x71c002856104ae 0x1b2c3858043007e 0x10e01f8065000a 0x106021815d0081)) (q (w 0x78c03684fb0a2d 0x142cc80410d96 0xfc00289d1007e 0x6bc0ff826c8087) (w 0x96427b84f90ede 0x1b6385839d0782 0x6be12b82530ac1 0x104237806d0085))) (q (q (w 0x10a020c03f000a 0x143858041027a 0x1b443214005807e 0x1922020c69911c6) (w 0x10428885a30d7e 0x10e092828a8083 0x162c1608041092d 0x91434f895b0daa)) (q (w 0x1a7c1af8005007e 0x10601f8005048a 0x123c1af80430e25 0x125c122858b0082) (w 0x1601f80050d3e 0x49405c830d0231 0xfe24b858b091e 0x10632185110c91)))))) (q (q (q (q (q (w 0xfc4ad86bf0da9 0x1c4c24b858b0082 0xb1c2d38012807f 0x96429f40418696) (w 0x1884021857080db 0xfc03682130082 0x133c0c8801c8083 0x13cc21088ed07a2)) (q (w 0x94c130841d1046 0x61c359843104ae 0xeec3d7827f0696 0x84c430819b11b2) (w 0x161a00ec005007e 0x10419e85630146 0xfc109806d003a 0x13f43d9401d84d2))) (q (q (w 0x10617e889a807f 0x158c2c4814d1129 0x740a2811d067a 0xa742ab879a8147) (w 0x72e1a58355000a 0x78618686cf0b15 0x9a40a2811d0396 0x1e6a0e5c0a3003a)) (q (w 0xd540f383d10fe6 0x140e581e104ca 0x741348145023a 0x134431040a38146) (w 0x28c2d585c70f8a 0x7409e8145023a 0x28e021868e803b 0x70c0ec892d0d1d)))) (q (q (q (w 0x28a0e5c69f09fe 0x1c140e5899705fa 0x7434f844f080e 0x1a3c14587048147) (w 0x113c051811d028a 0x2772051c01d080e 0x4f40d285990736 0x72e002826d023a)) (q (w 0x94c0e581ff0f81 0x78644589d08397 0x222c0f3c5150b39 0x140f081cb0b42) (w 0x1dea0e5c253003a 0x211437283d10f56 0x24dc215888510ea 0x742d085150b3a))) (q (q (w 0x84e129800502c2 0x99600289db1109 0xe1c05142698146 0x13dc3c8895684d7) (w 0x7413587cd0f5e 0x9a43a6814504a6 0x1c12051c0a30396 0x101c27e869b10de)) (q (w 0xc9c32f41cb80ca 0x113c203850f0e0a 0x9a600e82f10d1e 0x4a135c3cd083d) (w 0x101c111881b0d62 0x1ac253868e84f7 0xb061cc801d08b2 0x21f4032827b0d35))))) (q (q (q (q (w 0x84408c427b8ea2 0x9ec08e81fb0e0a 0x101c111816d0656 0xb04002801d089e) (w 0xf343de804a8423 0x11744cb427b91e6 0x8dc1db42c188b6 0x84413d81ca846f)) (q (w 0x140b2822304d2 0x101c0b6832b089e 0x72e132801d0146 0x106411b87a10ea1) (w 0x5b419581650fb2 0x7413280a3080e 0x1b3c3824211800a 0x101c2278211023a))) (q (q (w 0x25f2108c01d04ca 0x72c00e82110082 0x1c1435f869a8083 0x104160813d0b7a) (w 0x9940e5844f080e 0x8343f64041803a 0x4f40fd85bd0e0a 0xf020fdc407023a)) (q (w 0x9441cb826d08c2 0x1afc3b885bd043a 0x1c140f1801d09fa 0x7ec00e844f080e) (w 0x1941fc869b03c6 0x101c0b6832b04d6 0x7ee00e800502c2 0x13fc16e828107d1)))) (q (q (q (w 0x101c0b6832b02ca 0x118c4be845905c2 0xbc4051826503f6 0x1060e5801d0082) (w 0x2e43c589930d39 0x6bc10986cb13a2 0x74020869f0b32 0x10cc1c384f88083)) (q (w 0x6bc00280410ac2 0x55449b40a3803a 0x95c0d241af800a 0x1405181af039e) (w 0x27a438240a38082 0x113c203826d023a 0x167c0e784590466 0x74051869f0082))) (q (q (w 0x1c143f789e8835f 0x6bc12a844f080e 0x167c21782f108b2 0x1402080a30d3e) (w 0xbf423e4041803a 0x101c02187048147 0x754051868f089e 0x28e00e869f0082)) (q (w 0x74051804303c1 0x79c2d04043800a 0xcc0c387b4835f 0x10c30d814500da) (w 0x21242cc81af02ba 0x7400280410146 0x27443f7828a8087 0x166430d81af0f16))))))) (q (q (q (q (q (q (w 0x212400e804303a6 0x10e00280410146 0x186c095828b13a1 0x96434e8599035e) (w 0x28c424801d0086 0x212095c0050082 0x51401982f710fa 0x10c12482590256)) (q (w 0x7442486cb0b32 0x28c020815d000a 0x274435f86ca8067 0x285434e40438b32) (w 0x10e00e80a30086 0x18e3db80631425 0xcc0318043035d 0x1400e80410146))) (q (q (w 0x1ac1a680f0803b 0x28044e382eb0c36 0x27641d7801d0d3e 0x1acc218889e8067) (w 0x1ebc0cd827f040a 0x280401987770782 0x1400e81430d3e 0x1060a1861e8067)) (q (w 0x741af8033003a 0x9043e883b2803b 0x1e3c1668293084e 0x13d4279825906ee) (w 0x133c0c483ff031a 0x18421883530026 0xce00e8245000a 0x34019892f0565)))) (q (q (q (w 0x9140028061045e 0xbec1364033803a 0x2162021c25709f2 0x10c4021803304a6) (w 0x1400e824500c2 0x5f2019c361045e 0x14216826d0fbe 0x1012021c3f703fa)) (q (w 0x1acc48b8043075a 0xaa41fb880b076e 0x31c21689e10e46 0x8c4282864500c2) (w 0xd4c1ac80130066 0x8bc002801d06c2 0x6b410582a68067 0x4d409f811d003a))) (q (q (w 0x10040ab40438066 0x8c428282350c1e 0x47409f81350086 0x3da019c01d0066) (w 0x1c6c1534043803a 0x18e00e8075033a 0x18c1ca88930fb1 0x133c24a806503c6)) (q (w 0x13ec00683e3091a 0x6b4122800509fa 0x3600e8033033a 0x13dc15284310f19) (w 0x94c25184d509ea 0x58c26a4063844e 0x1942b6841e810b 0x214246849509da))))) (q (q (q (q (w 0x6740d684fd09f6 0x18c006822d02ba 0x216002801d048a 0x13f427d8893083d) (w 0x6740d681e3000a 0x10640be40a3803a 0x1ecc1ca40f1800a 0xc4c06a80f107ca)) (q (w 0x1940f180a30862 0x123419484cf092a 0xa9c05c81ad09fa 0x5740198075033a) (w 0x914031800d045a 0x28e0428005003a 0x7740f186dd00c9 0x9fc0b683210436))) (q (q (w 0xa941ff8431072a 0x21405184d509e6 0x2e4031800d045a 0x67412281ad054e) (w 0xcc03a800509fa 0x1ecc154400d803a 0x78c29a822712c2 0x8d427e80650402)) (q (w 0x8c432285050172 0x10bc00e803300ea 0x2782031c005001a 0x18c24082a90e46) (w 0x1421683130026 0x8c432285050172 0x740198075001a 0x47418387a680c7)))) (q (q (q (w 0x13fc27e88b2810b 0xf34154816d0786 0x8c432280050a9a 0x1352051c01d001a) (w 0x78c01f40d59242 0xfdc05182a900ca 0x2e411a806301aa 0x3411886450a0a)) (q (w 0xfe00e803300ea 0x98c02180850231 0x191428280b908ca 0xaa2021c01d00ea) (w 0x6fc0b2816d07d2 0x70c0ec829b11b2 0x10bc216802904fe 0x134c19484cf0086))) (q (q (w 0x341188645007e 0x7400284ff0066 0x10844858708801b 0x70c27f86b50c2a) (w 0x6940ec852509f2 0x1c2c424840d0856 0x740068185000a 0x1c3c12381a48053)) (q (w 0x1d840c880290e42 0x7400681850e16 0x1c2c00289c5000a 0xce00e800d030a) (w 0x13f432888b30fb9 0x140c2842b09fe 0x1c3c390816d0e16 0xcc1e1801d001a)))))) (q (q (q (q (q (w 0x21d44e7403f8052 0xcc1e8803f034a 0x1c2c0c2842b0052 0x44002801d001a) (w 0x1432006c9b3000b 0x14403401d800a 0x18e435f85ae8053 0xce2e685930c4a)) (q (w 0x1f4a01fc00501a5 0x2632021c89d093e 0x1c0c0324063800a 0x28e002899480eb) (w 0x164a069c1cd11b1 0x13c42b9865307ae 0x7540e9834b06a6 0x43c0fc848681ab))) (q (q (w 0xc4409c805b04a2 0x200c1da85af06ee 0x49c2e640f1800a 0xf340d540f78b26) (w 0x71c078865e8257 0x76c32980f70256 0xd4c4b083750626 0x239411384990aa2)) (q (w 0x1bb4261801301aa 0x356069862510e6 0xf0c33689550bad 0x1bbc2ef812b116e) (w 0xa940af840b00e6 0x35403985d90aa2 0x7641fb857a81e3 0x3c409581c681ef)))) (q (q (q (w 0x154415280f70816 0x3c60af80d500d6 0x1cc07886fb0169 0x74c47640f181aa) (w 0x35403980f111b2 0x12f405a40d381a6 0x27fa069c0d300ca 0x123448e40d5800a)) (q (w 0x3de002870681e3 0x19209fc31100c9 0x12140324145893a 0x576243806482af) (w 0x1920b1c48900c9 0x11bc1e94185879a 0x66e23d8064831b 0xed20cec0050771))) (q (q (w 0x1426541a5800a 0x6b600284cc8357 0x1920d7c005098d 0xc5403241c7861e) (w 0x78600284e68397 0x7aa0f3c46f03d9 0x1e0c03241eb88de 0x7e623783d083db)) (q (w 0x1cba0fdc7bf00c9 0x143f541fd800a 0x82e44e8064840b 0x5fa106c6ad00c9) (w 0xb0c032417f800a 0x5f6237817c8423 0x192109c46f111d 0x204c03242338bfe))))) (q (q (q (q (w 0x8de45c8064846b 0x192120c7e900c9 0x1f3c03242459152 0x9962378600848f) (w 0x192134c7b100c9 0x250c032405380a6 0x5a6237816884d7 0x19213dc29d00c9)) (q (w 0x1f4c0324045808a 0x3fe00280fe8517 0x19214dc46f0f51 0x11bc4dc429d935e) (w 0xa9e23784a8854b 0x1102154c00506f9 0x11bc3b142c188de 0x1f6237807c8587))) (q (q (w 0x27ba050c0a100c9 0x140403242c788de 0xbae4d88064859b 0x802178c46f0abd) (w 0x2814032420188de 0xbee479806485ef 0xe9a183c55100c9 0x11bc2ed430d800a)) (q (w 0xa0e2378282861f 0x192027c46f009d 0x11bc31943118d2a 0xc9e0028a0c862b) (w 0x9a194c0050ec9 0x11bc159402788de 0xcae1cf80648567 0x19219bc43b00c9)))) (q (q (q (w 0x144fd43558902 0x4c6002813086b3 0x19321adc96d00c9 0x21d40324005800a) (w 0x10e021806486c3 0x72032c12b00c9 0x1a9400e412b87de 0xad609f82b486eb)) (q (w 0x721bec2c70039 0x1144008438f92a6 0xe5e16c8624872b 0xe662db81230bad) (w 0x22aa1cdc72d0039 0xdf210ac259042a 0x694314439f912e 0xea644b85fa874f))) (q (q (w 0xd2c1d6c2c70145 0xe7a1d8c621112e 0x225c051439f862a 0x4b41cb43b38c42) (w 0xed62d583b10c52 0x18c21dbc2310301 0xe7c0c683b7076a 0xc4a1dac3b30972)) (q (w 0x28441da839f0566 0xec431485ab025a 0xace1c0841a825b 0x4b42c783530759) (w 0x18b2096c8970c42 0x48c2e343ad92b2 0xed6500856e8763 0x12ec1dbc8970039)))))))) (q (q (q (q (q (q (q (w 0x4b618a812d0026 0x9b21dcc1150b8d 0x1a431243bb816a 0x2ec2c7895b0ade) (w 0xea431a834b06be 0x462034c5c7025a 0x4b44ad85c70f8a 0x256c05d856f024a)) (q (w 0x163c09685c70696 0xc3c12c87c08753 0xdc40718115023a 0x4c05d8613060a) (w 0x18d42c7839d0b8e 0x4b403486370752 0x1f409e83c08177 0x1a431b80bb073a))) (q (q (w 0x4dc0b4407d825a 0x1a431b807d06be 0xddc1d38069825a 0x163c11783ba80fb) (w 0xbc14940bb824e 0x41412888a505de 0x4a405d858f0ade 0x18a4096807d024e)) (q (w 0xdf43c785c700d2 0xeb203ec315112e 0xdba096c01304ca 0xffc26a85a90336) (w 0x1894096801d053e 0xb843c782bd0f32 0xd4c02d80130526 0x5c2e3889700c2)))) (q (q (q (w 0x9b4452802f04b2 0x171c09185ab045e 0xfd417f412d823a 0xaf43cb827f0686) (w 0x5a617582a1027e 0xcf417981250add 0x13e214fc791069a 0x163c12c8347104e)) (q (w 0x18a409181270b56 0x171a14fc5c7053e 0xe1c31442f3824e 0x18a217fc58f05e6) (w 0x171c0918121076a 0x16aa17fc2ff061f 0x3217fc2ff0726 0x1c9c4a98293053e))) (q (q (w 0xbbc06c853b00b2 0x181c11282151156 0x171c12c80bb0776 0x280431482ff023a) (w 0x2ec18785aa8177 0x16ac08f85c68177 0x18a210ac0bb0b1e 0x8542e3812700da)) (q (w 0x1b608e80bb0b1e 0xeec3f280dd11f9 0x4a412c858f0c52 0x15bc08e85c7024a) (w 0x4842e340bb80da 0x1b42b780bb0b56 0x2ee1d8862880db 0x163c31481410add))))) (q (q (q (q (w 0x171c08f81230242 0x2ec2d541418b56 0x5043c780f88177 0x16ac2e3811f0b1e) (w 0xbba05dc11d0176 0x2d404440f98156 0x4041364141823a 0x211a10ac0bb023a)) (q (w 0x9fc190826d01fa 0x2ec164811d0542 0x944177407f80fe 0x2ec3c780810527) (w 0x50403f808301f2 0xbaa040c0bb023a 0x63c151880d073e 0x9b405d88a50042))) (q (q (w 0x1341b94021823a 0x40c07d80210bca 0x2a4038826d025a 0x18a40408079015a) (w 0x8608e80bb1146 0x12404c801f0bc9 0x1fc010852901c2 0x8604080bb023a)) (q (w 0x47404582930a81 0x4141b840798176 0x26403c807704da 0x8405d85e5013a) (w 0x20408e80e1003e 0x42403e81ec80ef 0x1540268049019e 0x38400f80770012)))) (q (q (q (w 0x12604080bb023a 0x8408e82150115 0x3e405d40218092 0x43a010c0490042) (w 0x8ac17788a5040e 0x37405d811d044a 0x1363dd801c8093 0x2ec45580590091)) (q (w 0x229405d40218042 0x2ea024c021005e 0x1de010803105a2 0x2ac06c82ef04d9) (w 0x9b203cc0bb023a 0x43c02c807b1156 0x84024807900ee 0x1892010c0bb023a))) (q (q (w 0x26dc31886f9007e 0x1eec2e381290c52 0x842b780bb00da 0x7244ad800c8043) (w 0x1b43dd88970176 0x15bc09285c6801b 0x36010858f001a 0x163c00682f30c51)) (q (w 0x14dc00e400d8042 0xfe43486368043 0x1263108631112e 0x243402482590655) (w 0x7244ad86c305fa 0x12609d882900d2 0x4c00683ab0b8d 0x1ae035860680ef)))))) (q (q (q (q (q (w 0x1dc3c882af05d5 0x278c3ce407980d2 0x1a40068791027e 0x9e4182879680f7) (w 0x1ec00983670c26 0x18d42c78079059a 0x1ac2e380690712 0x1ae31280490ade)) (q (w 0xd7c1a5814d0fed 0x171c024856f001a 0xd3403540798c4a 0x25bc39d406b80f2) (w 0x1242b78625001a 0x1dc2c740798b8e 0x1f141988079026e 0x4a024c5c70092))) (q (q (w 0x72035c04900d6 0x38c3a04077802e 0x1ee1c7801080f3 0x663e881d90031) (w 0x3e2f98129001d 0x5d200cc3930031 0x112c031407d9226 0xa9433b801100ff)) (q (w 0x27642185d08103 0x20603681230101 0x4405dc4df00fd 0x1b404085ad0b72) (w 0x24418f861680db 0x26c135408185ce 0x26e11b83630142 0xb9c31883f50099)))) (q (q (q (w 0x18a418981fd0d8a 0x18941e7829d055e 0x4fc0068341051a 0x13644b82eb0136) (w 0x3402680b30771 0x13609f837101c6 0x225c31288311289 0x2642e383410502)) (q (w 0xaac028804d0bca 0x13609f82eb06e2 0xddc006879f074d 0x19a438a404d809a) (w 0x14b2050c00d00d6 0xec2a482ad0572 0x178c35182dd04ee 0x1124208800d0c46))) (q (q (w 0x152c0b7403b85ce 0x1341ad40f98dea 0xe9417180f88207 0x188c31586350c3a) (w 0x3e60268013001a 0xb8417a87c505b9 0xf0c1ed83ed08c6 0x4b6229854f085a)) (q (w 0x3e40d2831d0c2d 0x1840268013001a 0x18b429b814d025a 0x30401d86310206) (w 0x18a201dc04d0026 0x534310803b0142 0xfc310403b809a 0xd74340403f8892))))) (q (q (q (q (w 0x18c401f827b0466 0x18b4199814d001a 0xa040268013050a 0xa24134403f8076) (w 0x153c1fc827f038e 0x18b40c2820d007e 0x4c01d8281050a 0x15640bf403b809a)) (q (w 0xde40d782950a62 0x215c0d2819d0576 0xf640c08635058e 0x18a400686230c56) (w 0x63431884e300d2 0x186170819c807f 0x12ec16383130025 0xbe2050c897003a))) (q (q (w 0x135c31b862507ea 0x18a400680a109ba 0x12e41db40a180d2 0xb9c31884371016) (w 0x28418a80690c52 0x18dc1cf862505c2 0x1a4314800d033a 0x10b4030880a8183)) (q (w 0x18a40068631007e 0xe7c06080a100d2 0x341cb83b30972 0x189201fc0690c52) (w 0x382030c00d0d0e 0x19ac2eb402d805a 0x30609a81088143 0x1642007c00f0a71)))) (q (q (q (w 0x1d4a07cc5c9024e 0x1d5c0da4103866a 0x136444081e88213 0x12fc323412d836a) (w 0x15c09a871e826f 0x33c06b80ed0d5e 0x4202bc003019a 0x3b408340cd87de)) (q (w 0x41e013801c81af 0x4d609c81d9137d 0x4e613e82af02f9 0x192a09dc2970039) (w 0x3ac08541418bd6 0x9bc0a0416f85a2 0xd520a0c60b04e2 0x172a0bec1850a9e))) (q (q (w 0x1c423441418282 0x6be336811682ff 0xb8418d80910d15 0xf0432f827f048a) (w 0x1f3414d84d90f5e 0x49433e85850712 0x47430185df024e 0x2464c581410cde)) (q (w 0x49433e81c90b09 0x2442ef898b024e 0x1443b684d88123 0xd0404f828d02a6) (w 0x6d409f826b0f86 0x6143f9835480a3 0xa3409f8340813f 0x9ac0a8836282a7))))))) (q (w 0x54c1aa88d500a6 0x5141454053830a 0xb9414340438086 0x30c16d82df0a3e) (w 0x6ea0a2c1410232 0x14c0c2820d067e 0x9414685f882a3 0x2582a6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(2,563014831788482607),(3,98967590600839),(5,98967590600843),(6,442401),(7,8264798949741574537249),(8,46),(9,1753174),(11,2039931),(12,1139543211910078497),(13,1008924524231794712),(14,8188248174),(16,126458199490670),(17,1040455773099180175),(18,1058472920454586482),(19,10537099379),(20,68727396483131),(22,55616823422429918951276679),(25,10470228046),(27,455612715245090992391564951686),(29,8670483168435342925847),(31,942134),(32,16175079577),(33,9150643533480057020530),(34,7651319838),(35,111611974123661),(36,123705594929206),(37,8892398125847945208020),(38,14429339702),(39,1139547060267327603),(40,8634116676217560064114),(41,1058472920454709362),(43,86321797415051),(46,62871706577759590912499848),(48,16107962422),(49,67077927714871),(50,1121525515335147634),(52,15100436534),(53,15100780598),(54,76473413536672762040688671),(56,132505379938449),(58,1062978720179241074),(59,16711073902),(60,698121168188039223),(61,15704473718),(62,103365301502086),(63,549502384041549871),(64,19608486262035621282707748100801839138),(66,8892339553210977157153),(67,62871116281940435107168392),(71,1139543212648169648),(72,1134975284072947737),(73,282270278373146871828672757766),(74,544757697290793403921059741836),(75,954879131560116373),(77,15168364658),(78,1008892088638775326),(79,139103993389170),(80,8633724803119682158614),(81,64878904459323),(83,7869782917070328148496773707644946),(87,1139543212648169641),(88,121508719665298),(90,1450038),(91,14430052505),(93,517976083514449967),(96,8117274542246364086412),(102,1966191),(104,122408351372412926619615298),(105,97314765398031),(106,67078128787503),(107,6936696433976766726283),(109,544756487922148345432622899340),(119,10470252679),(120,1139543212648005749),(121,481917598943272974),(122,9298244509318174744777),(123,67078330368055),(124,83569393745953),(127,72544035336753077768110198),(129,15436013623),(131,86319582568558),(132,8633630234125181313046),(134,355810211166109718),(138,17594266632214),(139,17594266632206),(140,17594266599438),(141,17044175241230),(149,131949583581231),(150,128657625596027),(151,85771571437601),(152,53331615752209),(153,63472664173795650820104206),(154,1085480220675416200),(155,9150094023947377393702),(156,1058466873074098291),(157,1085434587788042295),(159,14430134386),(160,67),(162,10048961226698931793202953654260156638908458844170),(164,14905446625006609326090),(165,247607957310063223079140941863),(166,14362542103),(167,98967590600871),(168,8671014676765062086770),(170,124806650757288),(171,134155586650226),(172,92918531571846),(173,99515601338502),(174,134154512908402),(177,1099002567986659442),(180,1139531666433908850),(183,7379544394185233825939),(184,10847144907794660253702),(185,16912441374),(186,11275657350),(187,15436406918),(190,132506923622514),(191,1085497266796888209),(192,9298280541963685781730),(194,129208120270962),(195,16980254908),(198,15705333875),(204,3800470679781707800623),(205,134705409843314),(206,6510215200),(207,1117015862554853409),(209,138548129783824),(210,6510313504),(212,103915124400158),(213,66528373276728),(214,66528373178424),(215,261234619058479130),(216,1121528813870391469),(218,15704932475),(226,1085494517279621265),(227,14295916658),(228,123709487816849),(229,118211661160562),(232,9298240005718076661856),(235,138548935090204),(240,563017031416119356),(242,127008761258150),(243,12013682803),(244,12081062034),(245,12081062003),(246,118211057238130),(252,15436898419),(253,124259109388402),(256,136905372278899),(258,67077591982135),(260,123709018054801),(261,76171477279255118197964914),(263,35969601673966852600356906),(264,139104060350578),(265,1139547061006073971),(267,131957100691567),(272,1121528813870358728),(276,129207784521866),(280,16980582641),(282,120956816351346),(285,123152752181295),(287,37178933583177474428526617),(288,76171182131349938308202610),(289,15435948079),(290,1058472920388042866),(291,1139520667223416946),(294,4243021385370123362333),(301,76472675473257231524511897),(302,76472675437228434505547921),(306,1135044010798555251),(308,124258907996274),(309,118207835979890),(313,194620672491619),(314,9335169514965061566643),(317,1139547610694869106),(321,13758324851),(327,9298280541963685781685),(328,1035946125889290374),(331,132499137585207),(332,626464157735231702525732356240),(333,16912441459),(334,129207717519474),(337,1080992018707652811),(339,9335169526511544582259),(340,111061009965088),(342,1486246156249423882),(345,4612231017210728374301),(346,1053960520640577650),(351,139104396075234),(352,1139547061341495411),(353,8255332382),(354,1917039),(355,16643973235),(358,128657626144882),(359,132503232192542),(360,14832697501),(363,138548666654744),(364,62128917176352),(373,120960709116018),(374,97863179329587),(376,1135043453391888462),(379,1053966022627958898),(381,1058473471284396146),(384,1008921229120831632),(387,136904768397426),(388,563016481593065532),(390,5682128652790724296726),(392,139102986346610),(393,16711868620),(395,3624263695),(396,1058470171004977307),(401,114912522731674),(402,1053966022158647410),(403,67078129016879),(404,1117015861078376544),(406,1135043461982691513),(407,549504033309335631),(411,1058472916428152946),(412,64877025083414),(413,531472590289027094),(414,123709487775768),(426,129208120082546),(427,1035951069798907937),(428,67078129066031),(432,1139540460714762354),(434,1121528813870227632),(436,563012083009683516),(442,131956831371382),(450,16711950557),(453,139102516641946),(454,9298240006267967611082),(458,909419),(460,1053928081825996833),(461,131957099806838),(464,139103053611165),(465,4353895525489226407958),(466,544988886527975456),(478,914291202865094670),(479,1010195948500721654653111812138),(483,436879402505281550),(484,13282155690358707970088),(485,544999333096251417),(487,15705358563),(490,391843406298734618),(495,4169446089253156413457),(496,463901001410535438),(501,1040455773099180166),(503,16107036719),(504,136901614207006),(506,139104396075212),(510,129208119345182),(513,56630687948822),(519,9150666051479267508390),(521,139103993340119),(523,136349911801884),(527,129758144512172),(529,86322065752142),(532,3813551096499689358700330731315340),(538,139104060407965),(542,810742502202146832),(543,128653330440220),(545,129200602669086),(546,68727396507755),(550,128658296397854),(559,139103926231163),(563,563016481458937915),(568,138553901146214),(575,1134974732572303389),(595,132506251952273),(598,66497856887830221931356300),(600,563016481592983602),(604,15436013683),(608,136904298954897),(610,139104395993248),(616,265729972281516046),(620,16913350779),(622,15704481907),(626,563016481593196636),(628,117661904592927),(629,391843406298734606),(653,14351864145614343323654),(656,14315123789751604543522),(657,14942159955973048975366),(659,15089887040847405711394),(660,7711459685072970612876),(663,136354475204704),(664,14942313105852063088706),(667,15436791927),(669,1139539913106366621),(670,55616380669045303061651592),(673,810742502202245148),(674,14765695130),(679,132506923581645),(685,1116991675178483832),(686,1053941280395296874),(690,9150666051479267647654),(698,103365435662481),(710,1013393482733314071),(714,85214298890262),(737,9298280541963685331113),(743,702614872076328991),(752,111064097464474),(756,80273610948666),(758,9187564043223227007144),(764,1058472919313989746),(765,68727597850734),(766,101716369547399),(770,1135006073687965820),(772,136904030478493),(774,2914851301864795004957),(780,120960373194898),(782,66526963695648),(797,136905372737696),(807,463901001343385614),(808,139103456174248),(812,463901001544753174),(816,101716369547383),(818,15704481822),(820,15100747921),(822,3892699151),(848,1008885488952279089),(850,16108011631),(855,14430077081),(858,139104396075209),(861,123705796829338),(864,1135030261869674529),(865,16644751479),(868,15705358447),(872,4612167936026263920666),(873,12416606354),(876,138553498493024),(877,123709823385754),(879,103914385932346),(880,103914385932318),(881,1008892088638775327),(884,136355146293354),(886,16643973198),(888,16980353224),(889,15704498299),(891,968360241816281229),(893,136347428249630),(894,16107036702),(895,132503030816906),(902,1139543210634641553),(904,136354475983053),(907,15435948062),(908,15704383518),(910,3578916065873425023001),(915,15704481846),(916,126454307012635),(920,128657893744736),(921,129206173802669),(923,1035907082286850064),(924,4501487472134567878682),(926,136351858401432),(928,517946946456313882),(930,118211661627592),(933,4353949547791886106646),(935,1135043453391888414),(937,15436013626),(942,129207784136843),(947,15771557918),(948,1139544862318485724),(953,4464643520833666670617),(954,139104060407989),(959,64986551913254707258335368),(963,15101305032),(964,129207717478605),(968,15101255884),(969,9150670557827942711496),(971,128657626120396),(974,14094540954),(975,15101305047),(979,123155504037921),(981,132506252378321),(982,136353804820632),(983,123709823721632),(988,123151745146895),(989,16912441398),(993,118211594494102),(996,98416760938634),(998,123709823754385),(1000,123155772473377),(1003,139104597278893),(1004,127558852821160),(1008,1121528813870252208),(1014,265729972281516054),(1015,85772108693537),(1018,72544182802608279392100431),(1022,126449676247070),(1028,55616491349509745386070151),(1029,1121528814205984976),(1032,481918149437308975),(1035,1139539913106628796),(1036,15906521293),(1037,1085491220020125856),(1039,1139543212648112304),(1040,9187564043226314358984),(1049,123615100291544634567647238),(1051,129207381934285),(1052,1139539912435540168),(1053,66528239034471),(1055,74962293209726507833467080),(1057,85772108308513),(1060,1139543212648358057),(1062,1139544861982859464),(1063,5838848023),(1064,123709890945181),(1065,131947905556534),(1066,562982392370028573),(1073,702587382540787734),(1076,563014832191553595),(1077,4169428061659701960721),(1084,9150148073741452017694),(1087,851247403742085146),(1091,1080992561818869790),(1094,6936804533563976482933),(1096,1085494518957662409),(1099,909366),(1101,132506722107537),(1104,1134992874514653262),(1110,127001244287006),(1112,1121530463204958380),(1114,98416425255046),(1120,121510464561305),(1121,136903626702872),(1122,98967925956720),(1123,545000433883291704),(1125,1035951066040360999),(1126,8117477182782809980970),(1127,517946396499173398),(1129,101166680875153),(1132,9664061455),(1134,355810211233259542),(1135,6641602578040122064974),(1136,10469621787),(1138,98967590600782),(1139,9298240006267967455386),(1141,98967590600762),(1142,98967590600734),(1143,126449072070695),(1146,136355080093864),(1153,435806883542358030672054009992),(1154,8117414155484147122321),(1160,129207381500043),(1163,1121528814205984944),(1164,16980517037),(1172,128646484713515),(1177,1121528813870399656),(1179,1139543212648317100),(1180,1008905284121591904),(1181,698111270704111638),(1182,1035926881885814886),(1183,126458870554720),(1184,70730425021172784260440081),(1187,9187559540726467059880),(1192,117570471175457090184601610),(1193,15704383535),(1195,1117027412125221016),(1199,117570471193471488694116358),(1200,1121530463808970936),(1202,132506923409578),(1203,15100780698),(1205,562982942729977882),(1208,83571139043352),(1209,1135039612953878697),(1211,62128916791326),(1224,8264992619920727711840),(1232,4169428079254035619857),(1233,8486150854380981010479),(1235,1080949682677350433),(1236,1080987065535692849),(1238,9150233644879191466009),(1242,138546719875087),(1246,128657893843040),(1248,8255332430),(1249,139102315061402),(1250,1139543212648317117),(1259,120960373588107),(1267,355810211233259546),(1270,9187564045425672847533),(1272,531472589483597849),(1273,128657222721642),(1278,15436406927),(1280,139103321661585),(1281,563017031550353505),(1283,120956615057555),(1290,16980385949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x48433b86690afd 0x16e42ec89a70246 0x67416983388243 0xd4c37d4153818e) (w 0x60a080008377 0x14c20fec1410a45 0x50428d42078282 0x8560a08832841b)) (q (w 0x2542068c14101a1 0x5044af42338282 0x52e0a0814a846f 0x202049c1410125) (w 0x2402b40818282 0x15e371809c8013 0xe8a04ec4b513e1 0x8c414741418966))) (q (q (w 0x9c625e832684df 0x1b6213bc0c70e95 0x9f60d181730252 0xa1625c809b0a6d) (w 0xce2143c6650039 0xdc2144c11905aa 0x1bf400e428b827e 0xa4e38b801c851f)) (q (w 0xa7e32e82230b25 0x1732152c4570021 0xae600882ab88ae 0x4a42b942bb824e) (w 0xb2600884570572 0x1bf2169c18504d1 0x1dca16ac7190856 0x173c2e442db83c6)))) (q (q (q (w 0xb7e15d801c85bb 0x26a171c843004e 0xb7c33282eb0832 0xb8c421839309f2) (w 0xb7e00681270df6 0xb7c171c1730039 0x3409386fb0576 0xb7c12c82e285bf)) (q (w 0x49c37d82bb1086 0x12f408342df801a 0x22b406980f2820f 0xc1c13c840b06b2) (w 0x17640e188ed0626 0x9b404285d900fe 0x3e400b800d0352 0x4741d788430b8a))) (q (q (w 0x1fe16f812707e2 0xffc26a848d03c1 0x40c14b8887010b 0x924370801d0ece) (w 0xfc403f81d304da 0x3e400b82bb001a 0xb7c1d787a71086 0x25203fc127023a)) (q (w 0x28a04ac3450c12 0x16404a40d3897a 0x1fc0b08255012b 0x47416f87a71086) (w 0x2ec006407f875e 0x78639e88d28353 0xb7e0ff81f502b9 0x6a172c1a90021))))) (q (q (q (q (w 0x165a00dc07f075e 0x17ec324407f867a 0xbce37d801c85df 0xb7a17ac8cb0431) (w 0xb7e3988107027e 0x41c0ab818505e9 0xbe611d801082af 0x7fc0fa82df02ae)) (q (w 0x88c49c825104da 0x44297867b03c2 0x55e03f85d10172 0x89c13080951271) (w 0x9b44698990812b 0x6c08e8157012a 0x26f41944095801a 0x24fa0abc22d0e62))) (q (q (w 0x170c0e88327010a 0x19d408e826d0492 0x26f412c83290cfa 0x474398815704da) (w 0x21604a80110036 0x24fc0a8c3ff02a1 0x55e0ee81e3003a 0x74649f88cb0435)) (q (w 0x14c0a880091169 0x55c0e88265004a 0x174405c80110652 0x964006801b00fe) (w 0x1b6417c811d04da 0x474136863d04b2 0x54604280950036 0x8ec08382fb05e9)))) (q (q (q (w 0x62c0c1822d0a5e 0x2540428151043a 0x1fc00685d10172 0x2160e480110036) (w 0x25629782f50021 0x54633a89bd064d 0x41c2978095004a 0x55e00886770896)) (q (w 0x943dc80f30ce9 0x55c183834f0816 0x19dc22581c3020e 0x74c49c801103b2) (w 0xc9a0abc63d039a 0x112c33a8197041e 0x944a341838cee 0x5c0c181a9060e))) (q (q (w 0x70c0ab82230cf6 0x24e42e880b90cee 0x74c0e681c90c7a 0x1fc008808503b2) (w 0x251a012c00d0036 0x6a4032c30700ca 0x88c33d80170306 0x4433b807f001a)) (q (w 0x6f20abc01b0c7a 0x19433a81970f72 0x18f400886770896 0x14c19f85f880cb) (w 0x14bc04a81510086 0x5d40ab810700ca 0x24e405c844b004a 0x7340e485d10cee)))))) (q (q (q (q (q (w 0x2140e181d903a6 0x4400d807f001a 0x1e443c387cc804b 0x9601280570692) (w 0x943d388510fdd 0x15e4d685dc8087 0xbaa032c4b70255 0x15c0328a150536)) (q (w 0x206c1a58791057a 0x1fbc3d380430782 0x6c03f8011004a 0xd3400dc00d023a) (w 0x32c0048158804b 0x15e119811a8087 0xd4435782bd0645 0x3ec058810101b6))) (q (q (w 0x8ac3bf804301c2 0x6c0e98575005e 0x9543024043823a 0x164256406584a2) (w 0x1c42b280fe810b 0x43c05680d90116 0x53c04d80270dee 0x2140aa85fd0cc2)) (q (w 0x3ac1368225045e 0x4741bb804301da 0x37448240958036 0x47400d826d012a) (w 0x12c42ad409586ee 0x2c6182835303c6 0x26c058807906e1 0x954032815511d6)))) (q (q (q (w 0x254124825904a2 0x10c00d800d06ee 0xd4c184855a80f3 0x95403281550136) (w 0x6c124825904a2 0x2392032c0790086 0x26c013801101aa 0x89402181550cc2)) (q (w 0x6c08e806504da 0x2dc168808480f3 0x194136801b00f2 0x32c4044065823a) (w 0x1dfc018816e80f3 0x15406b40318156 0x2ac03c803102b6 0x2ec04d4031844a))) (q (q (w 0x23140aa88eb001a 0x47400d803100ab 0x19400881cd0086 0xc412880548063) (w 0x10c03281cd0022 0x23b409189388063 0x72c0ae40438a86 0x12bc4b581dd03c6)) (q (w 0x15607284e3049e 0x1abc06f818700b9 0xd1c02a867d00bb 0x734136822f001a) (w 0x48c31e801b023a 0x9b402e801a80ab 0x572032c11d039a 0x78c09f8619065a))))) (q (q (q (q (w 0x194360824f12d6 0x18f407280550da6 0x9b4117800d0246 0xc42ba8043039a) (w 0x15600d811d004a 0x9b411784170051 0x10c08e85ad039a 0xc4012801b0aea)) (q (w 0x1742df402980aa 0x4740e6826d0052 0x9400d85750086 0x16ba014c0550062) (w 0x154008802908ae 0xa6c50140298062 0x22b423385d480ab 0xe0402a824f06d2))) (q (q (w 0x174360405589c6 0x3437d85a500aa 0xae4136822f0bba 0x10c08e82dd039a) (w 0x1744018801b0aea 0xb8a02ac0250052 0xae402a85d91232 0x9b411780290df6)) (q (w 0x4742ba8043039a 0xc4012801b001a 0x1561a988788053 0x15402281bb0039) (w 0x95c36081730702 0xa4124801b001a 0xc42d280250ba2 0x199409f883880ab)))) (q (q (q (w 0x1bec1a886af003a 0x97c006804506a6 0x6c02a80290062 0x176422580a280bb) (w 0x942e285d105ba 0x3402e84bd0062 0x24dc42481f880cb 0x20442eb806500f3)) (q (w 0xb742e2805d03c6 0x174402a88ed04be 0x9240188025001a 0x1b412f40558052) (w 0x94018802900aa 0x1961cc867480bb 0x7ac03c81b504e2 0x10c02e801104be))) (q (q (w 0xa40128031001a 0xb74002801080bb 0x18f2002c00d097a 0x14042c5b3049a) (w 0x1cca002c00d00ca 0xa943a08111077a 0x21409182dd0b5e 0x924002846905c2)) (q (w 0x6cc0e6800d00aa 0x95c01880250d82 0x16e202ec02900ba 0xc409182dd05ca) (w 0x34042805d00aa 0xa41248031004a 0xc481405d80aa 0x10240c789fd02ee))))))) (q (q (q (q (q (q (w 0x10c40c2841e8007 0x26f439c8064810b 0xd443578003010a 0x10c12f802f06a6) (w 0x16cc31e80e50492 0xc402e801100aa 0x98c130811d0036 0x19204ac029004a)) (q (w 0x2c636085b30da2 0x2c403a893f10d1 0x95c0d381b30d82 0x394008844b012a) (w 0xc42d986770c7a 0x17402a8029004a 0x40c3528868812b 0x48c2dc800d00ea))) (q (q (w 0x11141a9841680eb 0x6cc360807500ca 0x9400d8257034e 0x1d609185b905ba) (w 0x1ce407182470569 0xc042843f00ca 0xd4c00883510d5e 0x97c0e9802f0456)) (q (w 0x48c16e80750086 0xc400d811d012a 0x1540148249004a 0xd1c038400380ba) (w 0x76401481b308d2 0x1aba02ac01b0006 0x76402a825f0e1a 0xc400d80290006)))) (q (q (q (w 0xa609f815c8007 0x16942ee838109c9 0x23d402580050ba2 0x1c4234846b084a) (w 0x7dc36083530052 0xc40af82490406 0x7641368253004a 0xc08e801b044a)) (q (w 0x16e2002c01b068e 0xa633b85d90246 0x48c1a984170039 0x14014844b0036) (w 0x12e00880250062 0x112c00d83530651 0x14014804b0022 0xbca025c0250062))) (q (q (w 0x6c00683530896 0x1401480110096 0x1b62014c0250062 0x1aba025c1d708fe) (w 0x1b418883610596 0x6c0018253000a 0x9401880290096 0xc441a886f0800b)) (q (w 0xa402580050586 0x6c00180250062 0x148411b80568007 0x6540c9816702d6) (w 0x8ec002c1bd037e 0x174431e857700ce 0x7bc00685f10ce2 0x94413680110386))))) (q (q (q (q (w 0xc3e8811d044a 0x15c2014c01b004a 0x4a42bc8569000a 0x11d40f3888c8063) (w 0x15541068273011a 0x5ac0a585270a42 0x6540c988ad02ce 0xa5c0de80f3037e)) (q (w 0x174c2e085c90baa 0x7bc00683e10062 0x12e46c80108063 0x1560d1812902e5) (w 0xc402a80190531 0x76c01482c90096 0x2ac0b0815f0022 0x1f44128826d0386))) (q (q (w 0x6c11280250006 0xb40034029823a 0x3a016c0cb0bfa 0x1f4400d80c90012) (w 0x1aba004c0250006 0x3ac007403180be 0x1782025c7d101da 0xd402580c1008e)) (q (w 0x24130803701c2 0x6c08e8255005a 0xa401280030fa2 0x12c018802c806b) (w 0x47401a810b021e 0x9400187d10036 0x230400d402d8052 0xb401280030fa2)))) (q (q (q (w 0x10f40948938805b 0xc60ea81cf059e 0x2e003800b001d 0x12dc007c2c90039) (w 0x3201bc00d006b 0x94008823b01ee 0x138c13e8003006e 0x2a01bc0250006)) (q (w 0x96448c826d0456 0x2e01887d1023a 0x19f42c281290bbd 0xdc1a9819e808f) (w 0x2a4014800b008e 0xc3e8801b005a 0xd4c00d400b804a 0x6c0658008806f))) (q (q (w 0x12e15885e08013 0x77c249824b03e5 0x18f42258005043e 0x17c433885d10cee) (w 0x3c2e8857700ce 0x138c13e800d096e 0x138c13e8034800b 0xc01b819f001a)) (q (w 0x67c00289a9004a 0x29400580370022 0x160128003005a 0x3402980bb0c79) (w 0x4400586770012 0x1a844a04009804a 0x15da01ac5770022 0xd4004867310d6)))))) (q (q (q (q (q (w 0x19dc001800d0ba2 0x2600880250016 0x740da88170d5d 0x4fc40c86ae8017) (w 0x67c25b800a806b 0xb2405481e9006e 0x240068029005a 0x1402387d104b2)) (q (w 0x2600d80250006 0x11c00480b70741 0x9400187d1000a 0x40c00e40038036) (w 0x260298050800b 0xe4c005c2350259 0x13741d7806509b2 0x14f404c85288037))) (q (q (w 0x7c06740258152 0xa63fa8656803f 0x384056802d80e2 0x20c0458025003e) (w 0xbc00189f30036 0x9442ae822b03a6 0x9fa012c11d04aa 0x21c15080378a8a)) (q (w 0x15740e98003003e 0x384503825504a2 0x41408080fd00b6 0x1574115802f004a) (w 0x7e08e825104aa 0x27cc00d832f0cad 0x9b40ec868d0006 0x1642ae811d044a)))) (q (q (q (w 0xa2012c01f0aea 0x6c08e826d03b2 0xa600f800313e6 0x734012811d0851) (w 0x15d401482250aba 0xb4045402f803e 0x73401780ad01b2 0x47401482250aba)) (q (w 0x15d400189f30036 0x7200fc025003e 0xc00d82bb13e6 0x6c007801f0b36) (w 0x3e1cc800313e6 0x6e4f983530dd1 0x7e36484dd003a 0x30c00085470559))) (q (q (w 0x237407380e9028a 0x195c4a989e700e6 0x18bc00785f70022 0x1abc15b83310bae) (w 0x7c000c64107b2 0x4ca00fc3cf0136 0x400f402580e6 0x199c00783d48003)) (q (w 0x7e31785d70002 0xc3200ac0150435 0x3c00f802981c6 0x175c31780c70036) (w 0x1f82000c0010cce 0x1a34170826f118a 0xb640ce86830afa 0x199c05e84030262))))) (q (q (q (q (w 0x42cd862f001e 0x5c03d401b8cae 0xb9c01285d6803f 0x12f414b813f0d1a) (w 0x3c00d8641003e 0x444a986570c5e 0x6c1e586908037 0x7e000859b0c5e)) (q (w 0x17dc0378237014d 0x1a441118011001e 0x166c31780b90036 0x124c24880e70002) (w 0x1c7408c8693003e 0x175c05c801b0d22 0x3c000859b0c5e 0xe2c04b8904803f))) (q (q (w 0x7c12c89c30726 0x3c38e80e30142 0x175c05c85b70022 0x1904000859b0c5e) (w 0x6e41e385d6803f 0x1ba4008801d0432 0x166c00d86910446 0xc42012c62f0002)) (q (w 0xb626e84d90726 0x94017c0b90bad 0x18bc2db801f005a 0x18ba00fc0010b36) (w 0x96000859b005e 0x72016c2230211 0xbe10385590792 0x6b401782950339)))) (q (q (q (w 0x12343eb855d02f2 0x9401682230022 0x166c00d86910dd2 0x19fc007862f0002) (w 0xddc188837f06f6 0x231c00f83810d26 0x6c34886e90446 0x69431780010b36)) (q (w 0x233c320401f801e 0x1a441118025003e 0x18bc000859b0036 0x86c0ee82ec8003) (w 0x67200dc16d0332 0x7f4299401f8512 0xb0c00e402582e2 0xdd2017c717005b))) (q (q (w 0xec31240478a6e 0x8140094051818e 0x31c029801280ab 0x24ec15440538166) (w 0x16611f877280af 0xe0c1c6836b0415 0xcdc169405b830a 0x1760c281fb038e)) (q (w 0x224416087450f2d 0x13a43cb405f831a 0xa2a02fc2c100be 0x69408a837701c6) (w 0x19e39c801080cb 0x452036c26b0025 0x72446c40298052 0x271203ac11910c6)))))))) (q (q (q (q (q (q (q (w 0x10ac3b484f90336 0x2cc063806c80f7 0x20e0d7801080db 0x21621586b50f25) (w 0x1eac180807b06dd 0x207c047817f0de2 0x5a203dc42b0422 0x4fc3e180850de2)) (q (w 0x21e0288012810b 0x1c2042c0b3010a 0x1c621580af0422 0x72040c0811075) (w 0xd3c110408b8ea6 0x12e076804a811b 0xa2047c2850039 0xcdc1b840958986))) (q (q (w 0x51c012409784d2 0x1d4008402582f6 0x191a03ac34d0b1a 0x1642c8409981ee) (w 0x191c04c829b009e 0xb1c03a80130146 0x117c26c405980d2 0x38c46c811680d3)) (q (w 0x1e7c1b8818505ee 0x164008813f0136 0x1d6071896680b3 0x31c04cc11510c6) (w 0x4402c80130143 0x1ac30685aa80b3 0x4402c86250c42 0x16ac18b84d080b3)))) (q (q (q (w 0x4c05080490c42 0x12602c80110696 0x4202cc8dd0021 0x226c2b7406b93ce) (w 0xb8442982e907ee 0xa0c35740a18c4a 0x34c2c88063014b 0x16406380b90026)) (q (w 0x29c4e08062814f 0x9ac071806a80c7 0x2cc063801300c6 0x13e4124806680d7) (w 0x69401a83771142 0x18e432b85930846 0x38c146806b0ca6 0x4fc004826b0682))) (q (q (w 0x14c06380b90026 0x2603180490166 0x44de403580b2 0xa4032801280a7) (w 0x2401a86530dda 0x86a004c04900c6 0x78c46780e7004a 0x230c0094025897a)) (q (w 0x1e72014c0c70172 0x19609f83130b2a 0xa403280950025 0x2403180350ca6) (w 0xa601f80098092 0x24a42128215077d 0x213c05a846913ce 0x18bc030861d05c2))))) (q (q (q (q (w 0xf6401d80c50e4e 0x188431280490c52 0x13431a80130bc6 0x1b0c00f80090052) (w 0x4c31280490c52 0x7e0048029009a 0x18a400f80a10339 0x86a004c0490012)) (q (w 0x78c275801f8372 0x142422b8625018e 0x9607480248053 0x4c00480290021) (w 0x18e40a986208053 0x4c00485090052 0x10416d85928053 0x115c1f7865d0ca6))) (q (q (w 0x5401240358a12 0xf5428480c703c6 0x4c44b803509d6 0x961528638802b) (w 0x241ec8029002a 0x440be8952802b 0x2201ac0cd0053 0x9e4025403b819a)) (q (w 0xabc0c888cc807f 0x16bc1c882c512ca 0x1abc160865f0566 0x78c32e80b90b26) (w 0x7c08c40498c4a 0x12431281e30a12 0x4401a80150076 0x2415286390012)))) (q (q (q (w 0x214409e881a803f 0x10416d807e8093 0x1424312865d0ca6 0xd400a801f019a) (w 0x9400482a50012 0x1c441aa40158012 0x960c68180803f 0x245c15081d90601)) (q (w 0x15c01ac4191016 0x15e31280c70ca6 0x16bc02b813d0c75 0x1f6400980c70fda) (w 0xec4a9820107ee 0x115c31c8625002a 0x259202bc0090022 0x244413f83650dfe))) (q (q (w 0x21541b785af0616 0x18940f1865f006a 0x8c41a7808d0c72 0x1040248032806b) (w 0x115c4a98057006a 0xfdc00480110fb2 0x5600a803b0402 0x2400a80290075)) (q (w 0x3400180548013 0x130c05140158012 0xa600680030026 0xa8c04440338012) (w 0x103c2f0802b0312 0x7941f5802307ce 0xce1f780328047 0x9c01ac4c3065d)))))) (q (q (q (q (q (w 0x18e4321863d05ba 0xc009800d0066 0x5201dc0110012 0x47c4b8401587de) (w 0x9c14d85ad009e 0xec0048015004f 0xe1426040158066 0xfbc03b80148067)) (q (w 0xc009800d0986 0x1ebc18140158012 0x54008403b8782 0xe540078730802b) (w 0x6dc43f826c8093 0x38c4678277043a 0xb4409c827f0a8a 0x48c0ec85af038a))) (q (q (w 0x130c08e86530592 0x137c0018013018e 0x1240088457001a 0x13e00480150052) (w 0x2084323805f05dd 0x7640e282d1031a 0x3400181290ae2 0x54027863d05ba)) (q (w 0x4e401b40578012 0x18e408680e300ae 0x71400880c705a2 0x54094857103b2) (w 0x4c027863d05ba 0xde004800d0006 0x4401b84570c71 0xa7c0d54037809e)))) (q (q (q (w 0x18ec020865d05e2 0x4c08e84c50986 0xa4152800d0006 0xa601b80150012) (w 0x15c42d682fd0411 0x1042c88125023e 0xa400a8037009f 0x3c33a40158012)) (q (w 0xa62708052801f 0x4c00784c3064d 0x3401480110006 0x8e40e0400f8012) (w 0x9fc0f281650436 0x38c08888e7055e 0xc00984c3018e 0x14e1578244806f))) (q (q (w 0x14c120803f0451 0x4343dc81230b5e 0x4406380370236 0xde0018013030a) (w 0x3401b827b003d 0x86a00fc05d0006 0x4c06384c3047a 0x7c00440378006)) (q (w 0x7e0668015001e 0x61402e854f04fd 0x7c00a817c807f 0xd4009400f801e) (w 0x3c31e800d0006 0x9d44e1401f8012 0x13640da86df0726 0x38c00f80170de6))))) (q (q (q (q (w 0x24007863d05ba 0x31c31c866d0236 0x3c0018013001a 0x3c32180090022) (w 0x4d401585e8806b 0xb3411a827f0096 0xd40ec81c505a2 0x15c407c82dd002a)) (q (w 0x3c004863d0252 0x61402988e68057 0x15d4003807c806b 0xe4c12c83110a76) (w 0x1e0c28023006a 0xcdc114836d05a5 0x7c00b80070eba 0x15c4001811d0c72))) (q (q (w 0x18f416e80f90252 0x5401581850012 0xfa003c00f0c86 0xac00381d9038a) (w 0x18f40948571002a 0xe6a003c00f0012 0x4c261800700d2 0x3e004800d0006)) (q (w 0x1b6c01d82bd0631 0x19a41af805b0782 0x8a200fc09f030a 0x1aec488809706da) (w 0x912011c1850712 0x8c3f780330f5a 0xc08e800f003e 0x3e00380150012)))) (q (q (q (w 0x3d43d6832504fd 0x474262863b0082 0x3c00a80090006 0x54007817d000e) (w 0x26034801c800f 0x10d2000c0010ce9 0x12e4051400f8726 0xa41e7808e802b)) (q (w 0x8200fc007042e 0x23bc10d40238006 0x1c35280048057 0x1c3528014806b) (w 0x8602680208077 0x1a9401a803b000e 0x38c0364035800e 0x26d41c985ae8077))) (q (q (w 0xfe145811900e6 0x4c27580730055 0x3940718503007e 0xae26f803b047a) (w 0x1064357800f0b45 0x4fc16882eb106e 0xec07782908077 0x26c09f803b8f86)) (q (w 0x2cc05c800700da 0x136c26f80c70026 0xac08a801f006a 0xae01a80070022) (w 0x4c312805111b9 0xd426f802b009a 0x8c015c01f0022 0x8e00386a5000e))))))) (q (q (q (q (q (q (w 0x96c01ac5751279 0x11c41c9825904ba 0x196439b83570e52 0x1c0948011006e) (w 0xc00980c7023a 0x8f401580e3001a 0x1964008403f8046 0x1c11e803f0ce6)) (q (w 0x340018013018e 0x46a01fc0230056 0xc00980c711b2 0xac008803f001a) (w 0xc4429d80348097 0x11c42da839304b2 0x237a01ac00706ae 0x2444188853b0aea))) (q (q (w 0x16bc1c98259046a 0x46c03989b50b26 0x31c09181270096 0xfc00680030026) (w 0xac01184df0022 0x1ee408d401f803e 0x31c01f8011003e 0xac0018013001a)) (q (w 0x90c0038004803f 0x52002c011000e 0x8e008862d08aa 0x4431684550041) (w 0x1600380050046 0x21c010c0e304d5 0x3c23840238166 0x7b432c84190e52)))) (q (q (q (w 0x44003804d0136 0x19643dd402b81c6 0x664470403f88e2 0x3c1e187290b56) (w 0x4c01f842b057e 0x8c00880070056 0x8e26f80e5047a 0x26c09f80b90075)) (q (w 0x2cc003826b009a 0x137c04384df09b6 0xee4da811a8057 0xa4011802b0229) (w 0x46a011c01f000a 0x39400887b9010a 0x1b64215800f0b66 0xa400b84df000e))) (q (q (w 0x1cda015c01f000a 0x8f401b8659006a 0x1401484df000e 0x4c06381230252) (w 0xac011800d0006 0x764018402b8022 0x10ac00c807b0eea 0x4c06384df0076)) (q (w 0x44011800d0006 0xac00f80050052 0x8640f88092800b 0xa041a98136803f) (w 0x7c10d40238682 0x7e01c816d00de 0xf40d081fd0291 0x30c089864f07c2))))) (q (q (q (q (w 0x1c045402b817e 0xac4f34031800a 0x1154008402b8022 0x14003863f0062) (w 0x31c00980a50063 0x1431080b90b22 0x190c09f8022806b 0x1c31f801102da)) (q (w 0x164406380130166 0x1401a86210172 0x45400f81188047 0x8c46e8638803f) (w 0x18e2011c0050022 0x1c31f80358282 0x4c06380170c8e 0x18f401186210006))) (q (q (w 0xa6a011c031000a 0xde00b81f9054e 0x4c01b80210105 0x188400380b3018e) (w 0x16400280230062 0xd2010c0050c72 0x840018013018e 0x18f431080070c7e)) (q (w 0x1401880170c8e 0x18fc00f80108043 0x26c00980c70ea6 0x841e7803109ba) (w 0x7e0028621000e 0x7c16e80190015 0x8c01084d909ba 0x16002863d0062)))) (q (q (q (w 0x18fc2f384110055 0x18e402c8621000e 0x2e00386a5002a 0x56028829d0025) (w 0x42005c0050016 0x2c00fc0050132 0x5600a80048017 0xdbc3e4841902c5)) (q (w 0xd9c42681c713ae 0x1eb436d87af12ae 0x1e440a64021870e 0x7e42a7801f0082) (w 0x2e002800b000e 0x2e0058015003d 0x2c0038003008d 0x1fbc03a811a802b))) (q (q (w 0x10400884a711b2 0x31c08e8005002a 0x2c00680030026 0x1426f8026802b) (w 0x7e00a80170016 0x259c50a80e30075 0x540068013018e 0x8e002800b0006)) (q (w 0x840eb811f05ad 0xc08e80050046 0x7c00a80170016 0x8f432c8728803f) (w 0x8c09089a30236 0x4400f866911b2 0x4c0638007000a 0x54005800d0006)))))) (q (q (q (q (q (w 0x136c04882d6803f 0x14020804f098a 0x7c00a800b023a 0xf3c14280088017) (w 0x1c00586c9000a 0x1e25e802f000b 0x1416184bd051d 0x194407884748017)) (q (w 0x12f442482bf0786 0x154c06881a4802b 0xe943a7847504e6 0x7e2ef85d30bba) (w 0x2584458826713d9 0x24cc1e18475091a 0x5400f826507ee 0xb0c2e681e30016))) (q (q (w 0x1c1ec85c90ba2 0x1e25e80050822 0x171425e84dd064d 0x600280070002) (w 0x1722003c00505e5 0x1762005c0450276 0x142e8800512ee 0xb3c1318360803f)) (q (w 0x8e002842b00f6 0x1402287670039 0x7c002802302e6 0x14332800a8047) (w 0x171c0008023003e 0x113400e4001800a 0x172408180a28017 0x762ec85d5088e)))) (q (q (q (w 0x26842e2401f800a 0x28042b3834d0026 0x82011c0050baa 0x7c50a8023053a) (w 0x7e00285d90b9a 0xa7400987fd0139 0x7c0a18589003a 0x111c00480050bba)) (q (w 0x40c00285d90baa 0x1ad441f83f48013 0x5cc149401d8856 0x171200fc103000a) (w 0x5343fe833b0036 0x50c2e6834b0026 0x40c00285d50c76 0x84c16a82048037))) (q (q (w 0xb0c1c384130026 0x8600283fd000a 0xc143c4879100a9 0x78c16186fd08ee) (w 0x1d3c00285c907fa 0x141fe86fb0042 0xe00180128043 0x111c00184c30059)) (q (w 0x4e00285d50bb2 0x170426180810b99 0x17542ee85d90006 0x400285d10026) (w 0x8e26182e28027 0x4bc021807900e1 0x10ac00c800f0eea 0x142e880011232))))) (q (q (q (w 0xc00280130046 0x3e00287170002 0xc26180050525 0x3e00780170002) (w 0x400184c30015 0x142e4800f0052 0x2c01683fc8017 0x400184c3000a)) (q (w 0x2e00280110556 0x140058049050d 0xe00080030986 0x6001800d0001) (w 0xe000801d0011 0x78c00a80210001 0x172400183fd0586 0x17ec1fe4003800a))) (q (q (w 0x177400185df003e 0x110c03b4003800a 0x1a001c0050006 0x1e000800300d2) (w 0xcc2b383df0021 0x17242e685d90bae 0x1c0008003000a 0x6c418385ec8013)) (w 0x8c44b9802507ee 0x400180090036 0x171c00282b9000e 0xa)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h95 h96 h97 h103 h108 h109 h114 h184
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1331 82),Z2690,Z4014⟩,⟨Z399,Z1746,Z2958,Z4147⟩,⟨Z714,(R Z2059 u103 103),(R u63 Z3235 63),Z714⟩,⟨(R u82 Z997 82),Z2345,Z3915,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1403,(R (R Z2750 u119 119) u125 125),(R (R Z4034 u91 91) u93 93)⟩,⟨(R u65 Z450 65),(R u108 (R u98 Z1836 98) 108),Z3003,(R u65 Z450 65)⟩,⟨Z779,(R u108 (R u98 Z2145 98) 108),Z3321,Z779⟩,⟨(R u18 Z1077 18),Z2375,Z3938,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1469 u31 31) u157 157),(R Z2804 u114 114),(R Z4060 u93 93)⟩,⟨Z525,(R u98 Z1937 98),(R u63 Z3036 63),Z525⟩,⟨Z821,(R (R Z2222 u111 111) u123 123),Z3639,Z821⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2485 u111 111) u128 128),(R Z3961 u79 79),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R Z294 u66 66),(R u96 (R u95 Z1633 95) 96),Z2904,Z4115⟩,⟨Z612,Z2011,(R u63 Z3139 63),Z612⟩,⟨(R u82 Z910 82),(R u108 Z2269 108),Z3868,(R u82 Z910 82)⟩,⟨Z1247,(R Z2620 u179 179),(R Z3982 u87 87),Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1343,(R Z2694 u114 114),(R (R Z4018 u87 87) u93 93)⟩,⟨Z404,Z1780,(R Z2963 u125 125),Z4156⟩,⟨Z719,(R Z2089 u45 45),(R u63 Z3241 63),Z719⟩,⟨(R u82 Z1009 82),(R u109 Z2359 109),(R Z3919 u79 79),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1436,Z2757,(R Z4041 u91 91)⟩,⟨Z486,(R u98 Z1841 98),(R Z3013 u114 114),Z486⟩,⟨Z786,(R u108 (R u98 Z2157 98) 108),Z3412,Z786⟩,⟨(R u82 Z1108 82),(R u63 Z2399 63),(R Z3943 u87 87),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1500,(R u63 Z2814 63),(R Z4064 u93 93)⟩,⟨Z542,(R u98 Z1944 98),(R Z3093 u188 188),Z542⟩,⟨(R u18 (R u1 Z836 1) 18),(R u108 Z2254 108),Z3670,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1189,Z2512,(R (R Z3965 u79 79) u93 93),Z1189⟩⟩,⟨⟨Z309,(R u96 (R u95 Z1638 95) 96),(R (R Z2909 u119 119) u128 128),Z4120⟩,⟨Z632,Z2020,(R Z3200 u190 190),Z632⟩,⟨Z926,(R u108 Z2275 108),Z3898,Z926⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z2645 u119 119) u123 123),(R Z3986 u93 93),(R (R Z1282 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1355,Z2700,(R Z4025 u87 87)⟩,⟨(R u1 Z421 1),(R (R Z1795 u97 97) u103 103),Z2977,Z4160⟩,⟨Z726,(R u109 Z2102 109),(R u63 Z3266 63),Z726⟩,⟨Z1023,(R u109 Z2364 109),(R Z3924 u93 93),Z1023⟩⟩,⟨⟨Z185,Z1440,Z2787,(R Z4046 u91 91)⟩,⟨(R Z510 u66 66),(R u109 Z1887 109),(R u63 Z3019 63),(R Z510 u66 66)⟩,⟨Z795,Z2170,Z3503,Z795⟩,⟨(R u82 Z1115 82),(R (R Z2456 u44 44) u176 176),Z3950,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1538 96),(R u63 Z2821 63),(R Z4103 u103 103)⟩,⟨(R (R Z588 u44 44) u140 140),Z1955,Z3112,(R (R Z588 u44 44) u140 140)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 Z2258 108),Z3756,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1224,(R (R Z2538 u97 97) u114 114),(R Z3972 u79 79),Z1224⟩⟩,⟨⟨Z319,(R u34 (R u1 Z1666 1) 34),Z2919,Z4133⟩,⟨Z671,Z2051,Z3223,Z671⟩,⟨Z940,(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z3902 u93 93),Z940⟩,⟨(R u18 Z1290 18),Z2655,Z3999,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1366 u31 31) u155 155),Z2732,(R Z4030 u87 87)⟩,⟨(R u65 Z443 65),(R u98 Z1826 98),Z2995,Z4164⟩,⟨(R (R Z749 u31 31) u143 143),(R Z2114 u97 97),(R u63 Z3272 63),(R (R Z749 u31 31) u143 143)⟩,⟨Z1048,Z2369,Z3934,Z1048⟩⟩,⟨⟨(R u1 Z205 1),Z1464,Z2794,(R (R Z4053 u93 93) u103 103)⟩,⟨Z518,(R u34 Z1910 34),(R u63 Z3029 63),Z518⟩,⟨(R u96 Z817 96),(R (R Z2195 u44 44) u171 171),Z3613,(R u96 Z817 96)⟩,⟨Z1148,(R (R Z2460 u44 44) u176 176),Z3957,Z1148⟩⟩,⟨⟨Z287,(R u96 Z1542 96),Z2859,(R Z4110 u103 103)⟩,⟨Z605,(R Z1979 u167 167),(R u63 Z3126 63),Z605⟩,⟨(R u82 Z901 82),(R u108 Z2265 108),Z3799,(R u82 Z901 82)⟩,⟨(R u96 Z1228 96),Z2594,(R Z3977 u79 79),(R u96 Z1228 96)⟩⟩,⟨⟨Z389,(R u98 Z1735 98),(R Z2938 u185 185),Z4138⟩,⟨Z702,Z2055,(R (R Z3227 u125 125) u128 128),Z702⟩,⟨Z970,Z2341,Z3910,Z970⟩,⟨(R u82 Z1322 82),Z2679,Z4008,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),Z2691,Z4015⟩,⟨Z400,Z1751,(R (R Z2959 u123 123) u125 125),Z4153⟩,⟨Z716,(R Z2060 u103 103),(R u63 Z3237 63),Z716⟩,⟨(R u82 Z998 82),(R u109 Z2356 109),Z3916,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1404,(R (R Z2752 u119 119) u125 125),(R Z4036 u91 91)⟩,⟨(R u65 Z452 65),(R u98 Z1837 98),Z3004,(R u65 Z452 65)⟩,⟨Z781,(R u98 Z2148 98),Z3325,Z781⟩,⟨(R u18 Z1087 18),(R u63 Z2388 63),Z3939,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1470 u31 31) u157 157),(R Z2805 u114 114),(R Z4061 u93 93)⟩,⟨Z529,(R u98 Z1938 98),(R u63 Z3037 63),Z529⟩,⟨(R u96 Z822 96),(R u108 Z2250 108),Z3641,(R u96 Z822 96)⟩,⟨Z1182,Z2488,(R Z3962 u79 79),Z1182⟩⟩,⟨⟨(R Z296 u66 66),(R u96 (R u95 Z1634 95) 96),(R (R Z2906 u119 119) u128 128),Z4116⟩,⟨Z618,Z2013,Z3177,Z618⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 Z2270 108),Z3895,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1248,Z2623,(R Z3983 u91 91),Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1344,(R Z2696 u114 114),(R Z4020 u87 87)⟩,⟨Z405,Z1782,(R (R Z2964 u123 123) u125 125),Z4157⟩,⟨Z720,(R u109 Z2091 109),(R u63 Z3242 63),Z720⟩,⟨(R u82 Z1011 82),(R u109 Z2361 109),Z3921,(R u82 Z1011 82)⟩⟩,⟨⟨Z172,(R u96 Z1437 96),Z2781,(R Z4042 u91 91)⟩,⟨Z497,Z1852,(R Z3015 u114 114),Z497⟩,⟨Z788,(R u108 (R u98 Z2158 98) 108),Z3488,Z788⟩,⟨(R u82 Z1109 82),(R u63 Z2401 63),(R Z3944 u91 91),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1507,(R u63 Z2815 63),(R Z4079 u103 103)⟩,⟨Z547,(R u98 Z1948 98),(R (R Z3094 u44 44) u188 188),Z547⟩,⟨(R u18 (R u1 Z838 1) 18),(R u108 Z2255 108),Z3697,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1192,Z2513,(R Z3967 u79 79),Z1192⟩⟩,⟨⟨Z310,(R u96 (R u95 Z1640 95) 96),(R (R Z2910 u119 119) u128 128),Z4121⟩,⟨(R u109 Z651 109),Z2021,(R Z3201 u190 190),(R u109 Z651 109)⟩,⟨Z934,(R u109 Z2307 109),Z3899,Z934⟩,⟨(R (R Z1283 u91 91) u93 93),(R (R Z2646 u119 119) u123 123),(R Z3994 u103 103),(R (R Z1283 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1356,(R Z2721 u181 181),(R Z4026 u87 87)⟩,⟨(R u1 Z423 1),Z1799,Z2978,Z4161⟩,⟨Z735,(R u109 Z2103 109),(R u63 Z3267 63),Z735⟩,⟨Z1025,(R u109 Z2365 109),(R Z3928 u103 103),Z1025⟩⟩,⟨⟨Z186,(R Z1444 u91 91),Z2788,(R Z4047 u91 91)⟩,⟨Z512,(R u109 Z1898 109),(R u63 Z3023 63),Z512⟩,⟨Z814,Z2190,Z3505,Z814⟩,⟨(R u82 Z1120 82),(R (R Z2457 u44 44) u176 176),Z3952,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1539 96),(R u63 Z2823 63),(R Z4105 u103 103)⟩,⟨Z593,Z1964,(R u108 Z3113 108),Z593⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 Z2259 108),Z3773,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1225 96),(R (R Z2539 u97 97) u114 114),(R Z3973 u79 79),(R u96 Z1225 96)⟩⟩,⟨⟨Z320,(R u34 (R u1 Z1668 1) 34),Z2932,Z4135⟩,⟨(R Z694 u142 142),Z2052,(R (R Z3224 u125 125) u128 128),(R Z694 u142 142)⟩,⟨Z953,(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z3906 u103 103),Z953⟩,⟨(R Z1311 u154 154),Z2656,Z4000,(R Z1311 u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1367 u31 31) u155 155),Z2736,(R Z4031 u87 87)⟩,⟨(R u65 Z446 65),(R u108 (R u98 Z1827 98) 108),Z2997,Z4165⟩,⟨(R (R Z750 u31 31) u143 143),Z2117,Z3317,(R (R Z750 u31 31) u143 143)⟩,⟨Z1059,Z2370,Z3935,Z1059⟩⟩,⟨⟨(R u1 Z207 1),Z1465,Z2795,(R Z4054 u93 93)⟩,⟨Z519,(R u34 Z1916 34),(R u63 Z3030 63),Z519⟩,⟨Z818,(R Z2196 u171 171),Z3632,Z818⟩,⟨(R (R Z1151 u31 31) u151 151),(R u108 Z2472 108),Z3958,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z288,Z1545,Z2897,(R Z4111 u103 103)⟩,⟨(R u108 Z606 108),(R Z1982 u167 167),(R u63 Z3128 63),(R u108 Z606 108)⟩,⟨(R u82 Z903 82),(R u108 Z2266 108),Z3823,(R u82 Z903 82)⟩,⟨(R Z1231 u87 87),(R Z2615 u179 179),(R Z3978 u79 79),(R Z1231 u87 87)⟩⟩,⟨⟨Z391,(R u98 Z1736 98),Z2946,Z4139⟩,⟨Z703,Z2056,(R u63 Z3232 63),Z703⟩,⟨(R u18 Z972 18),Z2342,Z3912,(R u18 Z972 18)⟩,⟨(R u82 Z1323 82),Z2680,Z4010,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1334 82),Z2692,Z4016⟩,⟨Z401,Z1763,(R (R Z2960 u123 123) u125 125),Z4154⟩,⟨Z717,Z2064,(R u63 Z3238 63),Z717⟩,⟨(R u82 Z999 82),(R u109 Z2357 109),Z3917,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1432 96),Z2753,(R (R Z4038 u91 91) u103 103)⟩,⟨Z459,(R u108 (R u98 Z1839 98) 108),Z3010,Z459⟩,⟨Z782,(R u98 Z2151 98),Z3327,Z782⟩,⟨(R u82 Z1103 82),(R u63 Z2390 63),(R Z3940 u79 79),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1471 u31 31) u157 157),(R u63 Z2808 63),(R Z4062 u93 93)⟩,⟨Z530,(R u98 Z1942 98),Z3071,Z530⟩,⟨(R u96 Z823 96),(R u108 Z2252 108),Z3644,(R u96 Z823 96)⟩,⟨Z1185,Z2499,(R (R Z3963 u79 79) u87 87),Z1185⟩⟩,⟨⟨(R Z298 u66 66),(R u96 (R u95 Z1635 95) 96),(R (R Z2907 u119 119) u128 128),Z4118⟩,⟨Z621,Z2016,(R Z3198 u190 190),Z621⟩,⟨Z917,(R u108 Z2271 108),Z3896,Z917⟩,⟨Z1260,(R (R Z2641 u119 119) u123 123),(R Z3984 u91 91),Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1349,(R Z2697 u114 114),(R (R Z4022 u87 87) u103 103)⟩,⟨Z406,Z1792,Z2965,Z4158⟩,⟨Z721,Z2093,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z721⟩,⟨(R u82 Z1012 82),(R u109 Z2362 109),(R Z3922 u87 87),(R u82 Z1012 82)⟩⟩,⟨⟨Z175,(R u96 Z1438 96),Z2782,(R Z4044 u91 91)⟩,⟨Z498,(R Z1877 u45 45),(R Z3016 u114 114),Z498⟩,⟨Z790,(R u98 Z2160 98),Z3495,Z790⟩,⟨(R u82 Z1113 82),(R u63 Z2402 63),(R Z3945 u93 93),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1509,(R u63 Z2817 63),Z4081⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z1949 98),(R (R Z3096 u44 44) u188 188),(R (R Z559 u79 79) u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 Z2256 108),Z3703,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1222 96),Z2525,(R (R Z3969 u79 79) u103 103),(R u96 Z1222 96)⟩⟩,⟨⟨Z314,(R (R u96 Z1658 96) u128 128),(R Z2911 u128 128),Z4122⟩,⟨(R u109 Z653 109),Z2028,Z3220,(R u109 Z653 109)⟩,⟨Z935,(R u109 Z2320 109),(R Z3900 u87 87),Z935⟩,⟨(R (R Z1287 u91 91) u93 93),Z2647,Z3995,(R (R Z1287 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1363 u31 31) u155 155),(R Z2722 u181 181),(R Z4028 u87 87)⟩,⟨(R u65 Z437 65),(R u34 Z1811 34),Z2992,Z4162⟩,⟨(R (R Z747 u31 31) u143 143),Z2106,(R u63 Z3269 63),(R (R Z747 u31 31) u143 143)⟩,⟨Z1037,Z2367,Z3929,Z1037⟩⟩,⟨⟨Z187,Z1452,Z2789,(R Z4048 u91 91)⟩,⟨Z513,(R (R Z1901 u97 97) u103 103),(R u63 Z3024 63),Z513⟩,⟨(R u96 Z815 96),(R (R Z2191 u44 44) u171 171),Z3524,(R u96 Z815 96)⟩,⟨(R u82 Z1121 82),(R (R Z2458 u44 44) u176 176),Z3955,(R u82 Z1121 82)⟩⟩,⟨⟨Z275,(R u96 Z1540 96),(R u63 Z2824 63),(R Z4108 u103 103)⟩,⟨Z594,Z1965,(R (R Z3119 u123 123) u128 128),Z594⟩,⟨(R u82 (R u65 Z866 65) 82),(R u108 Z2261 108),Z3774,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1226 96),(R u34 (R u18 Z2551 18) 34),(R Z3975 u79 79),(R u96 Z1226 96)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1669 1) 34),(R Z2934 u185 185),Z4136⟩,⟨Z699,Z2053,(R (R Z3225 u125 125) u128 128),Z699⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3907,(R (R Z964 u87 87) u91 91)⟩,⟨(R u82 Z1316 82),Z2670,Z4006,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1394,(R (R Z2747 u119 119) u125 125),(R Z4032 u87 87)⟩,⟨(R u65 Z447 65),(R u98 Z1828 98),Z2998,Z4166⟩,⟨Z777,(R u34 Z2122 34),Z3318,Z777⟩,⟨(R (R Z1070 u87 87) u93 93),Z2371,Z3936,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u1 Z211 1),Z1466,Z2799,(R Z4056 u93 93)⟩,⟨Z522,(R u98 Z1932 98),(R u63 Z3031 63),Z522⟩,⟨(R u96 Z819 96),(R u108 Z2198 108),Z3633,(R u96 Z819 96)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u108 Z2474 108),Z3959,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z289,Z1546,Z2898,(R Z4112 u103 103)⟩,⟨(R u108 Z607 108),(R Z1983 u167 167),(R u63 Z3135 63),(R u108 Z607 108)⟩,⟨(R u82 Z906 82),(R u108 Z2267 108),Z3854,(R u82 Z906 82)⟩,⟨Z1235,(R Z2616 u179 179),(R Z3979 u79 79),Z1235⟩⟩,⟨⟨Z393,(R u98 Z1739 98),Z2947,Z4140⟩,⟨Z705,Z2057,(R u63 Z3233 63),Z705⟩,⟨(R u18 Z973 18),Z2343,Z3913,(R u18 Z973 18)⟩,⟨(R u82 Z1325 82),Z2681,Z4011,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1337,Z2693,(R (R Z4017 u87 87) u91 91)⟩,⟨Z402,Z1770,(R (R Z2961 u123 123) u125 125),Z4155⟩,⟨Z718,Z2067,(R u63 Z3239 63),Z718⟩,⟨(R u82 Z1000 82),(R u109 Z2358 109),Z3918,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1433 96),Z2755,(R Z4039 u91 91)⟩,⟨(R Z484 u2 2),(R u108 (R u98 Z1840 98) 108),(R Z3012 u114 114),(R Z484 u2 2)⟩,⟨Z784,(R u108 (R u98 Z2154 98) 108),Z3328,Z784⟩,⟨(R u82 Z1107 82),(R u63 Z2392 63),Z3942,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1473 u31 31) u157 157),(R u63 Z2811 63),(R Z4063 u93 93)⟩,⟨Z531,(R u98 Z1943 98),(R (R Z3092 u44 44) u188 188),Z531⟩,⟨(R u18 (R u1 Z833 1) 18),(R u108 Z2253 108),Z3665,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1186,Z2511,(R (R Z3964 u79 79) u91 91),Z1186⟩⟩,⟨⟨Z308,(R u96 (R u95 Z1637 95) 96),(R Z2908 u119 119),Z4119⟩,⟨Z630,Z2019,(R Z3199 u190 190),Z630⟩,⟨Z922,(R u108 Z2273 108),(R Z3897 u79 79),Z922⟩,⟨Z1271,(R (R Z2642 u119 119) u123 123),(R Z3985 u93 93),Z1271⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1350,(R Z2699 u114 114),(R Z4023 u87 87)⟩,⟨(R u1 Z417 1),(R (R Z1794 u97 97) u103 103),Z2966,Z4159⟩,⟨Z723,(R u109 Z2096 109),(R u63 Z3265 63),Z723⟩,⟨Z1021,(R u109 Z2363 109),(R Z3923 u91 91),Z1021⟩⟩,⟨⟨Z184,(R u96 Z1439 96),Z2783,(R Z4045 u91 91)⟩,⟨(R Z509 u66 66),(R u109 Z1886 109),(R Z3017 u114 114),(R Z509 u66 66)⟩,⟨Z792,(R u98 Z2161 98),Z3496,Z792⟩,⟨(R u82 Z1114 82),Z2435,(R Z3949 u103 103),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1510,(R u63 Z2820 63),Z4097⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z1950 98),(R u108 Z3111 108),(R (R Z564 u79 79) u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u108 Z2257 108),Z3706,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1223 96),(R (R Z2537 u97 97) u114 114),(R Z3970 u79 79),(R u96 Z1223 96)⟩⟩,⟨⟨Z317,(R u34 (R u1 Z1663 1) 34),Z2912,Z4123⟩,⟨(R (R Z665 u79 79) u93 93),Z2031,Z3221,(R (R Z665 u79 79) u93 93)⟩,⟨Z938,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3901 u91 91),Z938⟩,⟨Z1288,Z2652,Z3996,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1364 u31 31) u155 155),(R Z2724 u181 181),(R Z4029 u87 87)⟩,⟨(R u65 Z441 65),(R (R Z1824 u44 44) u164 164),Z2994,Z4163⟩,⟨(R (R Z748 u31 31) u143 143),(R u109 Z2109 109),(R u63 Z3270 63),(R (R Z748 u31 31) u143 143)⟩,⟨Z1038,Z2368,Z3931,Z1038⟩⟩,⟨⟨(R Z190 u66 66),Z1454,Z2793,(R Z4049 u91 91)⟩,⟨Z517,Z1905,(R u63 Z3025 63),Z517⟩,⟨Z816,(R (R Z2193 u44 44) u171 171),Z3560,Z816⟩,⟨Z1142,(R Z2459 u176 176),Z3956,Z1142⟩⟩,⟨⟨Z282,(R u96 Z1541 96),(R u63 Z2826 63),(R Z4109 u103 103)⟩,⟨(R u108 Z595 108),Z1968,(R u63 Z3125 63),(R u108 Z595 108)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u108 Z2262 108),Z3794,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1227,(R u34 (R u18 Z2557 18) 34),(R Z3976 u79 79),Z1227⟩⟩,⟨⟨Z382,(R u34 (R Z1729 u2 2) 34),(R Z2935 u185 185),Z4137⟩,⟨Z700,Z2054,(R (R Z3226 u125 125) u128 128),Z700⟩,⟨(R (R Z969 u87 87) u91 91),Z2329,Z3909,(R (R Z969 u87 87) u91 91)⟩,⟨(R u82 Z1319 82),Z2678,Z4007,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1398,(R (R Z2748 u119 119) u125 125),(R Z4033 u87 87)⟩,⟨(R u65 Z449 65),(R u98 Z1829 98),Z3001,Z4167⟩,⟨Z778,(R u34 Z2125 34),Z3319,Z778⟩,⟨(R Z1074 u93 93),Z2374,Z3937,(R Z1074 u93 93)⟩⟩,⟨⟨(R u1 Z212 1),Z1467,(R Z2802 u114 114),(R Z4059 u93 93)⟩,⟨Z524,(R u98 Z1936 98),(R u63 Z3035 63),Z524⟩,⟨(R u96 Z820 96),Z2211,Z3637,(R u96 Z820 96)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u108 Z2479 108),Z3960,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z293,(R Z1551 u93 93),Z2901,(R Z4113 u103 103)⟩,⟨(R u108 Z611 108),(R Z1984 u167 167),(R u63 Z3137 63),(R u108 Z611 108)⟩,⟨(R u82 Z907 82),(R u108 Z2268 108),Z3866,(R u82 Z907 82)⟩,⟨Z1236,(R Z2619 u179 179),(R Z3980 u79 79),Z1236⟩⟩,⟨⟨Z395,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2948,Z4143⟩,⟨Z711,(R Z2058 u103 103),(R u63 Z3234 63),Z711⟩,⟨(R u18 Z985 18),Z2344,Z3914,(R u18 Z985 18)⟩,⟨(R u82 Z1329 82),Z2682,Z4012,(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
