import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2578002 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (lf 11142049619144025096206) (lf 118211795902611) (lf 16980549869)) (node (node (lf 26939175854093) (lf 13825065027) (lf 26939175854093) (lf 26939175854093)) (lf 31339772698647) (lf 12765570287955624935450) (lf 3326251)) (node (node (lf 10330573011789929414664) (lf 16912449642) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1859779) (lf 62129454243881) (lf 3228003)) (node (lf 88859811084653856798556166) (lf 981897982156300482) (lf 1666395641519816786) (lf 13825064976))) (node (node (node (lf 4764852231) (lf 16241279011) (lf 4764852231) (lf 4764852231)) (lf 26941189333009) (lf 16443416787) (lf 3162371)) (node (node (lf 5570224147) (lf 16644595832) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 12839492372788973043788) (lf 3277117)) (node (lf 102264984453258) (lf 47833655336967) (lf 132506789159081) (lf 3506539)) (node (lf 3288670247) (lf 8707854109071898132620) (lf 68727597867093) (lf 1523736))) (node (node (node (lf 5033287691) (lf 11677810734) (lf 5033287691) (lf 5033287691)) (lf 11289650596080848748562) (lf 12617996332616565440534) (lf 3375377)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 1116994424628740264) (lf 1777873) (lf 3457357)) (node (lf 10551960982613777399822) (lf 7896134315035445444742) (lf 68726792478765) (lf 3375481)) (node (lf 58827026571307) (lf 114363102478478) (lf 66528306077785) (lf 11677319196))) (node (node (node (lf 1171471) (lf 133053121708086) (lf 1171471) (lf 1171471)) (lf 4094107701) (lf 12691900403601495457864) (lf 3440927)) (node (node (lf 118209782145159) (lf 16107044965) (lf 118209782145159) (lf 118209782145159)) (lf 16980091053) (lf 57731273482311) (lf 3408215)) (node (lf 1482921) (lf 15638077641) (lf 13577380161132188991568) (lf 3383707)) (node (lf 4094042157) (lf 16174948553) (lf 2072819) (lf 12214255646)))) (node (node (node (node (lf 1335431) (lf 1523875) (lf 1335431) (lf 1335431)) (lf 97318524510375) (lf 8929206034056162730178) (lf 16980484285)) (node (node (lf 44531361882121) (lf 14630469699) (lf 44531361882121) (lf 44531361882121)) (lf 11437260579666835947542) (lf 14832853195) (lf 3440943)) (node (node (lf 1269787) (lf 136355683172466) (lf 1269787) (lf 1269787)) (lf 1679555) (lf 66528037642281) (lf 3457383)) (node (lf 127005338443943) (lf 1679437) (lf 16443662547) (lf 15435874320))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 62125695639569) (lf 16443482325) (lf 3260675)) (node (node (lf 82814444134824463330082835) (lf 119860592590926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 66524279136297) (lf 16980353237) (lf 3195205)) (node (lf 33537051025421) (lf 56630687883271) (lf 9150666052578913616040) (lf 3375473)) (node (lf 3825606697) (lf 52232104534087) (lf 136905641320629) (lf 14362001432))) (node (node (node (lf 10403029131) (lf 138550143057966) (lf 10403029131) (lf 10403029131)) (lf 133602945179827) (lf 118211661586583) (lf 3424531)) (node (node (lf 47830433718291) (lf 136353804124246) (lf 47830433718291) (lf 47830433718291)) (lf 12685107355) (lf 106994141370980030466244642) (lf 3457359)) (node (lf 352291) (lf 5436416071) (lf 139104396091597) (lf 3473785)) (node (lf 102816082665643) (lf 44535523155985) (lf 13872496542763149099064) (lf 13825064988))) (node (node (node (lf 43432789811215) (lf 1597626) (lf 43432789811215) (lf 43432789811215)) (lf 12685058227) (lf 16711885015) (lf 3178789)) (node (node (lf 117659959222406) (lf 16643981413) (lf 117659959222406) (lf 117659959222406)) (lf 4228243487) (lf 1612345848116068390) (lf 3539287)) (node (lf 1876149) (lf 58829174317131) (lf 132507057856721) (lf 3506559)) (node (lf 12684992683) (lf 63227757764691) (lf 1990843) (lf 13825064990)))) (node (node (node (node (lf 1597579) (lf 14362001443) (lf 1597579) (lf 1597579)) (lf 792729753094504590) (lf 1744981) (lf 1056863)) (node (node (lf 10035389073414974177288) (lf 15436636262) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 101717107957911) (lf 1810525) (lf 3277107)) (node (lf 50029725442067) (lf 1876169) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 127005875364007) (lf 7315628109) (lf 16309313715) (lf 16643981328))) (node (node (node (lf 13355901063) (lf 11677491246) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 48934106587207) (lf 3449251)) (node (node (lf 12013723795) (lf 13825294414) (lf 12013723795) (lf 12013723795)) (lf 11511308765289750364200) (lf 6376087631) (lf 3342661)) (node (lf 10478164980977407000588) (lf 127007486189767) (lf 1630362445917470762) (lf 3482023)) (node (lf 11879653543) (lf 12322848423588720623630) (lf 136905641074869) (lf 15435874328))) (node (node (node (lf 11476885643) (lf 113261912113206) (lf 11476885643) (lf 11476885643)) (lf 133603213631667) (lf 118761685827734) (lf 3522841)) (node (node (lf 30238247673863) (lf 14630600794) (lf 30238247673863) (lf 30238247673863)) (lf 1548349) (lf 860261) (lf 3211601)) (node (lf 1400995) (lf 7047094345) (lf 1135039063399366860) (lf 3375485)) (node (lf 783720904639398026) (lf 62127843385361) (lf 136905641107641) (lf 868380))) (node (node (node (lf 25840603750407) (lf 1523813) (lf 25840603750407) (lf 25840603750407)) (lf 16443187381) (lf 1117012018962530504) (lf 3309861)) (node (node (lf 31337759301641) (lf 15435907174) (lf 31337759301641) (lf 31337759301641)) (lf 12617973936) (lf 127558852821158) (lf 3440987)) (node (lf 56628003282983) (lf 58829174300683) (lf 132506990739664) (lf 196624)) (node (lf 15906349229) (lf 50033618214931) (lf 70926889361469) (lf 1875998)))) (node (node (node (node (lf 1105927) (lf 15436374118) (lf 1105927) (lf 1105927)) (lf 96768768655502) (lf 7852466261) (lf 8658067577)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 101167352135846) (lf 51133398229021) (lf 3473719)) (node (lf 10404098780955983101962) (lf 1026937276964864194) (lf 136904835915977) (lf 3359083)) (node (lf 8486322024707362447522) (lf 15906480331) (lf 66528306159701) (lf 286744))) (node (node (node (lf 40133852274697) (lf 119858445107246) (lf 40133852274697) (lf 40133852274697)) (lf 1080961229026328744) (lf 12617996333166656897094) (lf 3383707)) (node (node (lf 14161436819) (lf 138552290541646) (lf 14161436819) (lf 14161436819)) (lf 16711622839) (lf 6375989279) (lf 3162443)) (node (lf 17044242358287) (lf 127008023109831) (lf 68727060930667) (lf 3391859)) (node (lf 15637815465) (lf 114912858267791) (lf 9150688575524852891828) (lf 16643981336))) (node (node (node (lf 24740957921293) (lf 15369420854) (lf 24740957921293) (lf 24740957921293)) (lf 8929061900174174208146) (lf 48934106505241) (lf 3490077)) (node (node (lf 30238650327047) (lf 138553095848026) (lf 30238650327047) (lf 30238650327047)) (lf 12685107381) (lf 1908965) (lf 3227987)) (node (lf 1384611) (lf 14564270279) (lf 1974385) (lf 3473789)) (node (lf 3288703019) (lf 14027448521) (lf 136905573990584) (lf 16912449564))) (node (node (node (lf 113811198697611) (lf 16107651184) (lf 113811198697611) (lf 113811198697611)) (lf 1499191) (lf 51133398212635) (lf 3424553)) (node (node (lf 48929945329673) (lf 138553901154406) (lf 48929945329673) (lf 48929945329673)) (lf 811075) (lf 127008761233574) (lf 3293533)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 1085497268139327664) (lf 11677319184)) (node (lf 26941189349391) (lf 102158438002440724053245970) (lf 14020102025498824900668) (lf 16241279006))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255651) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11142112670088899674126) (lf 133605361377491) (lf 16980549853)) (node (node (lf 44531361898509) (lf 13826023502) (lf 44531361898509) (lf 44531361898509)) (lf 34638307680279) (lf 12765570287405265141786) (lf 3522861)) (node (node (lf 10330573028832560988180) (lf 133057014022256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 696393) (lf 66527500755017) (lf 3359079)) (node (lf 88859811120682653817520134) (lf 927853687049044106) (lf 1666395641519816754) (lf 14362001424))) (node (node (node (lf 4764917767) (lf 16241680498) (lf 4764917767) (lf 4764917767)) (lf 62125695688745) (lf 14832836821) (lf 3187075)) (node (node (lf 3422773267) (lf 16912449603) (lf 3422773267) (lf 3422773267)) (lf 31339772813337) (lf 14832853205) (lf 3350935)) (node (lf 119857170497674) (lf 56630687948871) (lf 136904835670185) (lf 3539307)) (node (lf 3825541159) (lf 1695823) (lf 68727597867061) (lf 548888))) (node (node (node (lf 2885902347) (lf 131953073193006) (lf 2885902347) (lf 2885902347)) (lf 11289920812058490978322) (lf 119311441748167) (lf 3457297)) (node (node (lf 14228299922) (lf 14362165334) (lf 14228299922) (lf 14228299922)) (lf 103916399648939) (lf 14765719760) (lf 3359055)) (node (lf 10551960982613777367054) (lf 8486430125394151096454) (lf 68727060930637) (lf 3408249)) (node (lf 58827026554891) (lf 114363102445710) (lf 13872528070710125199448) (lf 12214255644))) (node (node (node (lf 17043571204103) (lf 136351656640566) (lf 17043571204103) (lf 17043571204103)) (lf 7852171285) (lf 14564384981) (lf 3473695)) (node (node (lf 100065692762246) (lf 16108003440) (lf 100065692762246) (lf 100065692762246)) (lf 1135011022429913260) (lf 57731273252903) (lf 3424599)) (node (lf 1876137) (lf 15638143177) (lf 13577380161132188991536) (lf 3408255)) (node (lf 7315267629) (lf 1080978823360118984) (lf 2072795) (lf 1523742)))) (node (node (node (node (lf 1597575) (lf 1597603) (lf 1597575) (lf 1597575)) (lf 97318524510351) (lf 8043744303020015894674) (lf 139104664527069)) (node (node (lf 44533509398541) (lf 14631329882) (lf 44533509398541) (lf 44533509398541)) (lf 11437260579666835849238) (lf 14698569931) (lf 3457327)) (node (node (lf 17044376608787) (lf 138554706460786) (lf 17044376608787) (lf 17044376608787)) (lf 1745091) (lf 62129453998121) (lf 3506535)) (node (lf 100616656707719) (lf 5436448843) (lf 16443662515) (lf 868368))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (lf 11879702701) (lf 9003002018649834406036) (lf 3293443)) (node (node (lf 10134659219) (lf 13825253454) (lf 10134659219) (lf 10134659219)) (lf 66524279136281) (lf 16980353229) (lf 3227973)) (node (lf 51129237069837) (lf 98530627489893313900199942) (lf 59930565173323) (lf 3408241)) (node (lf 7046832169) (lf 43435743043599) (lf 134706483601589) (lf 14630469656))) (node (node (node (lf 10403045515) (lf 12483739702) (lf 10403045515) (lf 10403045515)) (lf 102816485367955) (lf 118761685926086) (lf 3375385)) (node (node (lf 17044108140551) (lf 138552827412566) (lf 17044108140551) (lf 17044108140551)) (lf 12550824107) (lf 1035953273856082082) (lf 3490127)) (node (lf 417827) (lf 5973286983) (lf 139104396091565) (lf 3539321)) (node (lf 102815948431499) (lf 44535523123217) (lf 13872528070709319761976) (lf 14362001436))) (node (node (node (lf 43433863553039) (lf 13825949774) (lf 43433863553039) (lf 43433863553039)) (lf 16443154611) (lf 136903762043081) (lf 3195173)) (node (node (lf 963870385950048390) (lf 16644874360) (lf 963870385950048390) (lf 963870385950048390)) (lf 1548473) (lf 1612345298024710182) (lf 3277145)) (node (lf 1026919682631073954) (lf 58829979623499) (lf 132507057856689) (lf 3539327)) (node (lf 15906218155) (lf 47834460741651) (lf 1794235) (lf 14362001438)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 96768768688294) (lf 5973385299) (lf 1056831)) (node (node (lf 10035389090457605750796) (lf 868419) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 101717107859607) (lf 68725718605909) (lf 3309875)) (node (lf 50029725442059) (lf 1745101) (lf 136905372803303) (lf 3228009)) (node (lf 127005338427527) (lf 100344827939109294114947084) (lf 1099011914909499570) (lf 16912449552))) (node (node (node (lf 13356032135) (lf 13087653934) (lf 13356032135) (lf 13356032135)) (lf 16174686383) (lf 48934106587159) (lf 3482023)) (node (node (lf 14161207443) (lf 131955220676686) (lf 14161207443) (lf 14161207443)) (lf 12416639157) (lf 6376087583) (lf 3211591)) (node (lf 10478164998020038606868) (lf 113812943986823) (lf 1630362445917274154) (lf 3506545)) (node (lf 12416524455) (lf 12322848423588720590862) (lf 139104664330421) (lf 868376))) (node (node (node (lf 13624369291) (lf 117659958689846) (lf 13624369291) (lf 13624369291)) (lf 133602945163411) (lf 118211594469526) (lf 3244315)) (node (node (lf 47830433718279) (lf 131956025983066) (lf 47830433718279) (lf 47830433718279)) (lf 68723570810909) (lf 893029) (lf 3244369)) (node (lf 1466531) (lf 5436416009) (lf 1135039063399366828) (lf 3391869)) (node (lf 837764100167843978) (lf 12396716465226540220488) (lf 136904835801273) (lf 16107044892))) (node (node (node (lf 43432789794823) (lf 1876154) (lf 43432789794823) (lf 43432789794823)) (lf 12685058197) (lf 1794139) (lf 3326245)) (node (node (lf 48929945346057) (lf 131956831289446) (lf 48929945346057) (lf 48929945346057)) (lf 581699) (lf 1044962122311188646) (lf 3473755)) (node (lf 30239321546759) (lf 58829979607051) (lf 132506990739632) (lf 229392)) (node (lf 8707709976289488486540) (lf 63227757748243) (lf 68727329366109) (lf 15435874334)))) (node (node (node (node (lf 4764803079) (lf 1335402) (lf 4764803079) (lf 4764803079)) (lf 96218677297294) (lf 102762974726248130400632852) (lf 8658067569)) (node (node (lf 5570207763) (lf 16241279043) (lf 5570207763) (lf 5570207763)) (lf 101167352135830) (lf 68725718605853) (lf 3506487)) (node (lf 10404368998033136959498) (lf 1630279) (lf 136904835915945) (lf 3391851)) (node (lf 8486285992611741450374) (lf 14832771277) (lf 66528306159669) (lf 1335320))) (node (node (node (lf 1138699) (lf 11677769774) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 12617996333166656897046) (lf 3408135)) (node (node (lf 7748434236364146507923) (lf 119861129461846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297257) (lf 14832836817) (lf 3244363)) (node (lf 10551816850382935736334) (lf 118211393151111) (lf 62129722712141) (lf 3424627)) (node (lf 15637881001) (lf 113813078204559) (lf 9298262528114529304756) (lf 16912449560))) (node (node (node (lf 42333143965709) (lf 126456051843126) (lf 42333143965709) (lf 42333143965709)) (lf 1482805) (lf 66526426882073) (lf 3522845)) (node (node (lf 47832447049751) (lf 15435874405) (lf 47832447049751) (lf 47832447049751)) (lf 12685107373) (lf 1941733) (lf 3342675)) (node (lf 1417379) (lf 15638012103) (lf 62129722695761) (lf 3506557)) (node (lf 4094009387) (lf 132505178595529) (lf 1121530463204868280) (lf 286750))) (node (node (node (lf 113811198697607) (lf 16241868914) (lf 113811198697607) (lf 113811198697607)) (lf 31339772796967) (lf 50033349713947) (lf 3162411)) (node (node (lf 48932092846101) (lf 16107044970) (lf 48932092846101) (lf 48932092846101)) (lf 1630403) (lf 1908841) (lf 3318163)) (node (lf 56628003266567) (lf 120410416455883) (lf 1990771) (lf 12214255632)) (node (lf 34637770743847) (lf 102158438020455122562727954) (lf 14020102025498824769596) (lf 16643981342))))) (node (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (lf 11142112670088899641358) (lf 120410953375891) (lf 16980549821)) (node (node (lf 44533509398543) (lf 14362001475) (lf 44533509398543) (lf 44533509398543)) (lf 30239992635415) (lf 121510733439179) (lf 3359023)) (node (node (lf 10330573028832560988168) (lf 136355548954736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 11953940565911115726914) (lf 66527500754985) (lf 3408231)) (node (lf 100617059377319) (lf 981896882577490058) (lf 1666395641519685682) (lf 14630469648))) (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 16443449557) (lf 3195139)) (node (node (lf 5570256915) (lf 16913031292) (lf 5570256915) (lf 5570256915)) (lf 66524279136309) (lf 14832853197) (lf 3547567)) (node (lf 15944730714125) (lf 47834057990151) (lf 8855486620552901755048) (lf 3244397)) (node (lf 2751782921) (lf 44535523139655) (lf 139104933028083) (lf 1597464))) (node (node (node (lf 5033385995) (lf 133052584837166) (lf 5033385995) (lf 5033385995)) (lf 102816619602099) (lf 119311441748119) (lf 3490065)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 12685107379) (lf 1859683) (lf 3408207)) (node (lf 86441664369572064459407374) (lf 8486466154191170060422) (lf 68727060930605) (lf 3424633)) (node (lf 10994466657705893576714) (lf 113813011087502) (lf 13872528070710125199416) (lf 1523740))) (node (node (node (lf 43431850270727) (lf 138550679928886) (lf 43431850270727) (lf 43431850270727)) (lf 93091568025198314593337364) (lf 136903762043093) (lf 3490079)) (node (node (lf 117657878806662) (lf 16241279077) (lf 117657878806662) (lf 117657878806662)) (lf 4228309039) (lf 1612345848116297798) (lf 3473751)) (node (lf 1482925) (lf 1663051) (lf 13577380161132188794928) (lf 3441023)) (node (lf 90673421238059478307651596) (lf 1728595) (lf 2072763) (lf 548894)))) (node (node (node (node (lf 1204363) (lf 13825064995) (lf 1204363) (lf 1204363)) (lf 97318524477583) (lf 8929188018558074372242) (lf 139104664395965)) (node (node (lf 44533509398537) (lf 1876163) (lf 44533509398537) (lf 44533509398537)) (lf 11437260579116744491030) (lf 14698504347) (lf 3506479)) (node (node (lf 17044376608779) (lf 138555109113976) (lf 17044376608779) (lf 17044376608779)) (lf 1679561) (lf 108807456308923179341512744) (lf 3539303)) (node (lf 127005875314855) (lf 6241787981) (lf 134706483585203) (lf 16107044880))) (node (node (node (lf 13355835527) (lf 100067235512366) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 1761367) (lf 3326211)) (node (node (lf 14161191059) (lf 15369617486) (lf 14161191059) (lf 14161191059)) (lf 66524279119897) (lf 1135028616763703500) (lf 3260741)) (node (lf 51131384569883) (lf 98531217785703672605851654) (lf 59930565173291) (lf 3441009)) (node (lf 7046897705) (lf 12322848423588720623686) (lf 139104933028053) (lf 827416))) (node (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (lf 133602810945683) (lf 972895731106496662) (lf 3424537)) (node (node (lf 30238650343447) (lf 15369715802) (lf 30238650343447) (lf 30238650343447)) (lf 12550758555) (lf 1089996469384528034) (lf 3539279)) (node (lf 811043) (lf 7047028807) (lf 132507057627309) (lf 3187075)) (node (lf 102816082649227) (lf 62127843434513) (lf 136905641238745) (lf 1875996))) (node (node (node (lf 25840603750411) (lf 14362820694) (lf 25840603750411) (lf 25840603750411)) (lf 12685090997) (lf 16711885013) (lf 3227941)) (node (node (lf 13745439023113) (lf 16912449637) (lf 13745439023113) (lf 13745439023113)) (lf 1548465) (lf 128108608413863) (lf 3359067)) (node (lf 1368103) (lf 58829979639883) (lf 132507057660081) (lf 3277185)) (node (lf 12685025453) (lf 63228026200147) (lf 138554707230906) (lf 14630469662)))) (node (node (node (node (lf 1597587) (lf 14631067738) (lf 1597587) (lf 1597587)) (lf 792729753094504590) (lf 6241820755) (lf 778303)) (node (node (lf 10035389090457605750792) (lf 1597546) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 100617327796375) (lf 51133398294557) (lf 3522869)) (node (lf 50029859659795) (lf 1876173) (lf 132506789404873) (lf 3309929)) (node (lf 127005875298439) (lf 14027432139) (lf 2007157) (lf 229400))) (node (node (node (lf 13745036271623) (lf 113261375242286) (lf 13745036271623) (lf 13745036271623)) (lf 16174686381) (lf 52232775721031) (lf 3514795)) (node (node (lf 12013756563) (lf 133054732320846) (lf 12013756563) (lf 12013756563)) (lf 136901614297269) (lf 6376054863) (lf 3293511)) (node (lf 10478164998020038606860) (lf 127008023060679) (lf 1630361895557480490) (lf 3539313)) (node (lf 15637749927) (lf 12322848423038629232654) (lf 9298276040563618513108) (lf 16107044888))) (node (node (node (lf 13624500363) (lf 119858981978166) (lf 13624500363) (lf 13624500363)) (lf 6863008549520194945170) (lf 1777753) (lf 3277083)) (node (node (lf 47832447000599) (lf 133055537627226) (lf 47832447000599) (lf 47832447000599)) (lf 68723570745373) (lf 958565) (lf 3293521)) (node (lf 1859747) (lf 7047159881) (lf 1080994217999302828) (lf 3416479)) (node (lf 837765199679471754) (lf 14027448525) (lf 136905574121688) (lf 16241279004))) (node (node (node (lf 43433863667727) (lf 15436562534) (lf 43433863667727) (lf 43433863667727)) (lf 16443220149) (lf 51133398278219) (lf 3211559)) (node (node (lf 48932092846103) (lf 133056342933606) (lf 48932092846103) (lf 48932092846103)) (lf 614467) (lf 1044962122311188646) (lf 3490139)) (node (lf 56628540153895) (lf 99739700883462732043010058) (lf 132506990543024) (lf 245776)) (node (lf 1433647) (lf 63228026183699) (lf 68727329235005) (lf 868382)))) (node (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 14564368595) (lf 8658034801)) (node (node (lf 1812127763) (lf 16241942642) (lf 1812127763) (lf 1812127763)) (lf 101167352037526) (lf 68725718556701) (lf 3522871)) (node (lf 120409073868947) (lf 47834058006599) (lf 136905372803273) (lf 3441003)) (node (lf 8486322021408760414342) (lf 15906513101) (lf 68727329415253) (lf 11677319192))) (node (node (node (lf 1812062219) (lf 15369355310) (lf 1812062219) (lf 1812062219)) (lf 63225610018867) (lf 12617969311018801217558) (lf 3424519)) (node (node (lf 15944596496403) (lf 14362124374) (lf 15944596496403) (lf 15944596496403)) (lf 16711622837) (lf 1810649) (lf 3293515)) (node (lf 10551960965571011592206) (lf 127007486173319) (lf 62129722712109) (lf 3506547)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 9298276040562678857908) (lf 245788))) (node (node (node (lf 11543879818) (lf 12214681654) (lf 11543879818) (lf 11543879818)) (lf 3825639475) (lf 66526426865689) (lf 3359007)) (node (node (lf 47832446984199) (lf 15436914790) (lf 47832446984199) (lf 47832446984199)) (lf 16980091067) (lf 2007269) (lf 3375445)) (node (lf 1482915) (lf 13490512009) (lf 70926084153425) (lf 3539325)) (node (lf 3020251149) (lf 16174948559) (lf 136904768684216) (lf 1335326))) (node (node (node (lf 95667109314694) (lf 16644522104) (lf 95667109314694) (lf 95667109314694)) (lf 34638441930791) (lf 12765570287955625001034) (lf 3244331)) (node (node (lf 48932092846089) (lf 16241279082) (lf 48932092846089) (lf 48932092846089)) (lf 1663171) (lf 66528037642343) (lf 3514795)) (node (lf 56628540137479) (lf 113813212455051) (lf 64329148555347) (lf 1523728)) (node (lf 25841409253391) (lf 120410953392339) (lf 14020102025498287898684) (lf 16912449566))))) (node (node (node (node (node (lf 1204359) (lf 1523747) (lf 1204359) (lf 1204359)) (lf 11142112669538808283150) (lf 133605092909203) (lf 16980484317)) (node (node (lf 26939175837705) (lf 14362894422) (lf 26939175837705) (lf 26939175837705)) (lf 11437260579666835947558) (lf 14832853203) (lf 3408175)) (node (node (lf 10330573028832560971784) (lf 138554572243056) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1646787) (lf 66528037642313) (lf 3424615)) (node (lf 96218610196615) (lf 981897982089117834) (lf 1666395090623021106) (lf 1875984))) (node (node (node (lf 79187223900077411688054791) (lf 16644333688) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62125695672337) (lf 14564368533) (lf 3227907)) (node (node (lf 5570453523) (lf 117661569302606) (lf 5570453523) (lf 5570453523)) (lf 31339772715033) (lf 16980353243) (lf 3178821)) (node (lf 33537051025429) (lf 56630151012359) (lf 9150634525732254580904) (lf 3285391)) (node (lf 7046766631) (lf 44535523106831) (lf 136905641320661) (lf 13825064984))) (node (node (node (lf 5033517067) (lf 136351119769646) (lf 5033517067) (lf 5033517067)) (lf 100617462112403) (lf 119311441649815) (lf 3522833)) (node (node (lf 17044108140563) (lf 133055269191766) (lf 17044108140563) (lf 17044108140563)) (lf 12685107371) (lf 63229100089443) (lf 3440975)) (node (lf 319523) (lf 1646665) (lf 110016824881924623227781164) (lf 3449251)) (node (lf 10994736873683535806474) (lf 1712209) (lf 13872528070710125068344) (lf 1597468))) (node (node (node (lf 25840603766799) (lf 1523779) (lf 25840603766799) (lf 25840603766799)) (lf 12416622771) (lf 14564384969) (lf 3522847)) (node (node (lf 117659959222418) (lf 16242221170) (lf 117659959222418) (lf 117659959222418)) (lf 4228309023) (lf 1612345848116297766) (lf 3490135)) (node (lf 1876141) (lf 50033081294923) (lf 13577380161131920359472) (lf 3473791)) (node (lf 11879686315) (lf 50033618231379) (lf 1990875) (lf 1597470)))) (node (node (node (node (lf 1335435) (lf 13825761358) (lf 1335435) (lf 1335435)) (lf 96218744414351) (lf 8929206032956583854226) (lf 1139544861982818492)) (node (node (lf 10035244958226898321416) (lf 15435874371) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 101717107957927) (lf 990912328639266970) (lf 3522863)) (node (lf 50029859676187) (lf 1745097) (lf 108807751456828358694338600) (lf 3178857)) (node (lf 100617059360903) (lf 7315529805) (lf 16309313747) (lf 16241278992))) (node (node (node (lf 11208417415) (lf 12483674158) (lf 11208417415) (lf 11208417415)) (lf 11879702697) (lf 52232775721043) (lf 3350935)) (node (node (lf 10403111059) (lf 126457662455886) (lf 10403111059) (lf 10403111059)) (lf 66524279021593) (lf 6376087639) (lf 3293509)) (node (lf 10478020865789331144716) (lf 118211393167559) (lf 1630362445917470794) (lf 3457393)) (node (lf 89464347826477860678582280) (lf 100948774286038799349235726) (lf 139104933028021) (lf 1875992))) (node (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (lf 102816619585683) (lf 118761685926038) (lf 3490073)) (node (node (lf 47830836387863) (lf 126458467762266) (lf 47830836387863) (lf 47830836387863)) (lf 846779546229620890) (lf 827491) (lf 3178833)) (node (lf 1368227) (lf 5973352521) (lf 139104127393965) (lf 3219847)) (node (lf 837765199746654370) (lf 62127843418129) (lf 136905641238713) (lf 15435874332))) (node (node (node (lf 43432789794827) (lf 14631256154) (lf 43432789794827) (lf 43432789794827)) (lf 12416622741) (lf 16711885001) (lf 3260709)) (node (node (lf 48929945346069) (lf 16913309820) (lf 48929945346069) (lf 48929945346069)) (lf 1515697) (lf 127558852821190) (lf 3391835)) (node (lf 30239724216359) (lf 50033081278475) (lf 132506789224625) (lf 3309953)) (node (lf 15906250925) (lf 63228026216531) (lf 2072701) (lf 827422)))) (node (node (node (node (lf 873787397950750854) (lf 15435874339) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768688270) (lf 5704933397) (lf 210015311609918)) (node (node (lf 10035389090457605734408) (lf 16107044931) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 828762948696850582) (lf 68725718605901) (lf 3424567)) (node (lf 50029859659787) (lf 1876181) (lf 132506789404841) (lf 3342697)) (node (lf 6715398561535624495238) (lf 14832738507) (lf 68727597867123) (lf 245784))) (node (node (node (lf 22541666230281) (lf 117659421818926) (lf 22541666230281) (lf 22541666230281)) (lf 16174686377) (lf 52232641470535) (lf 3547567)) (node (node (lf 14161240211) (lf 136353267253326) (lf 14161240211) (lf 14161240211)) (lf 12416639145) (lf 6376054815) (lf 3342663)) (node (lf 10478164998020038557708) (lf 118210990497927) (lf 1941613) (lf 3359091)) (node (lf 12416589993) (lf 114912858300615) (lf 9298276040563618513076) (lf 16241279000))) (node (node (node (lf 15944059559947) (lf 12214640694) (lf 15944059559947) (lf 15944059559947)) (lf 8929043885775664726162) (lf 48934106603545) (lf 3391773)) (node (node (lf 30238650327059) (lf 136354072559706) (lf 30238650327059) (lf 30238650327059)) (lf 1423205656064065580) (lf 1876195) (lf 3162451)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 1135037413527748780) (lf 3441021)) (node (lf 1417261) (lf 132505178595533) (lf 136905574121656) (lf 16643981340))) (node (node (node (lf 81605370723245044522893318) (lf 1523818) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 9002857885867424759956) (lf 51133398278171) (lf 3309863)) (node (node (lf 31337759285257) (lf 136354877866086) (lf 31337759285257) (lf 31337759285257)) (lf 680003) (lf 127558852591782) (lf 3539291)) (node (lf 30239724199943) (lf 99740291179273090748661770) (lf 132506722107568) (lf 1335312)) (node (lf 26941189349415) (lf 102157552558725185994768402) (lf 14020102025498824900700) (lf 16107044894)))) (node (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (lf 26941189365777) (lf 14832804051) (lf 1729453183732744304)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 100617260679318) (lf 68725718491165) (lf 3211577)) (node (lf 120409073868939) (lf 56630151028807) (lf 136905372803241) (lf 3457387)) (node (lf 1384489) (lf 15906611405) (lf 68727329415221) (lf 12214255640))) (node (node (node (lf 2885804043) (lf 126455514972206) (lf 2885804043) (lf 2885804043)) (lf 63225610002451) (lf 12617996333166656798742) (lf 3211535)) (node (node (lf 29139004497941) (lf 15369683030) (lf 29139004497941) (lf 29139004497941)) (lf 16711622825) (lf 1810641) (lf 3342667)) (node (lf 10551960982613777399830) (lf 127008023044231) (lf 68726792478797) (lf 3252619)) (node (lf 1400875) (lf 936862535504150670) (lf 2039929) (lf 1335324))) (node (node (node (lf 13691363466) (lf 131953610063926) (lf 13691363466) (lf 13691363466)) (lf 4094074931) (lf 66526426767385) (lf 3408159)) (node (node (lf 118209782145171) (lf 1876074) (lf 118209782145171) (lf 118209782145171)) (lf 16980091061) (lf 1892455) (lf 3359063)) (node (lf 1417385) (lf 14564335817) (lf 70926084153393) (lf 3359103)) (node (lf 7315234859) (lf 16174948557) (lf 1121530463204868280) (lf 11677319198))) (node (node (node (lf 113259295359110) (lf 16912957564) (lf 113259295359110) (lf 113259295359110)) (lf 34638441930775) (lf 12765570287955625000986) (lf 3309867)) (node (node (lf 10330428896601853558792) (lf 16643981418) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1728707) (lf 62129454243913) (lf 3162467)) (node (lf 88858040197222780681601030) (lf 120410416439435) (lf 64329148424243) (lf 1597456)) (node (lf 11142112670088899674150) (lf 133605092925651) (lf 14020088509751603462204) (lf 11677319203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1392487c4030895 0x139a488c2f305f2 0xc62489c147029a 0xf1c1e0491586be) (w 0xf141ab83c0922f 0x246e18d84e49233 0x1c0a48ec0670405 0x1d8432e491f8ec2)) (q (w 0x248e026807c9243 0x1c242e286330e91 0x1c1c3a38660924b 0x24a63a38744924f) (w 0x24ae3a287470e59 0x199c2e386370e95 0x1a163b08684925b 0x185a497c4fd0b85))) (q (q (w 0x1d7a498c6390ebe 0x247c3a049338ec2 0x13f449784e5126b 0x1abc37d8670926f) (w 0x1c2249cc30502ae 0x24f6275893b8c66 0x24cc3a0493f8e92 0x250649786171267)) (q (w 0x139a4a1c7410b89 0xa8414d4925924a 0x251e0da8528928b 0x24524a4c0290785) (w 0x25361e1894b872a 0x1d7c4a7c7610e51 0x254631b86668ebf 0x185a322c6fd0c89)))) (q (q (q (w 0x18dc3b549538ed2 0x198a333c6670c2e 0xf124aac68b0e62 0xc6c1e149578636) (w 0x25364a683c492b3 0x256e479818d10bd 0x257645d8339119d 0x257e1ad84ed0a4d)) (q (w 0x16f24b0c37d0779 0xe742b945bd84e2 0x14242b149638aee 0xd7c22842238446) (w 0x253c381496586ae 0x13a44b3c5610e07 0x25a630c853909fa 0x13f42e5892b0ac5))) (q (q (w 0x25b630c896b8a72 0x15ca4b7c26704a9 0x64427849718a26 0x221c409801692e7) (w 0x25de31c875092eb 0x1b2a4bcc7310d91 0x18c434b497b8dfa 0x1a5e4bb865c8c63)) (q (w 0x1bb24bec4af0fd9 0x205400b46ed8ec2 0x1bb43a848159116 0x20ac452801692ff) (w 0x21a440480169303 0x260e19c83bc9013 0xc623b2c7650c2d 0x84a4c2c4ab0952))))) (q (q (q (q (w 0x18cc34549878322 0x262e1ea83189313 0x26363f484b7114d 0x263425c84b50fd5) (w 0x24b6496813a931b 0xa2c4c7c6350d35 0x1d1c37149918cca 0x10fc4c9c6610dc7)) (q (w 0x1b7e3b086de932b 0x171c21f89978e82 0x19764a7865c9333 0x1cd24cdc6310cc1) (w 0x5a4cec5670c6e 0x1d9a402c84f100a 0x185c345899f8e62 0x1a3a4d1c2051343))) (q (q (w 0x1b8c36346378c6e 0x269e0c8829e934b 0x19924d4c7550ea5 0x8ac0b549ab8c6a) (w 0x23bc4158849135b 0x26c64ca813c935f 0x199410286350d19 0x26bc11788488ccb)) (q (w 0x22fc409816a935f 0x26ce35383049027 0x20ae477882b02d5 0x18be0ab862f0ce5) (w 0x26b2339c5a50bb1 0x101422749ad845e 0x53c0a9829e936b 0xbec17f8452936f)))) (q (q (q (w 0x26ee2f287ba9373 0x1b0a4dec23305e1 0x1d8436149bf92ee 0x270e3aa86ee9383) (w 0x18643fe49c58dc2 0x272619c83c2938f 0x26124e5c9510275 0xf741f08883115a)) (q (w 0x21241198906939b 0x27461d987e8939f 0xecc4e9c9790cc5 0x231428988c093ab) (w 0x1fe41f787ec93af 0x13a449d86e493b3 0x50c4e849db887e 0x18cc31a86630d96))) (q (q (w 0x1f231ac68b0d1a 0x1a2e1e183bd009e 0x22fa365c2fb0689 0x50a4e8c7f1096e) (w 0xba43f149dd932a 0x12e43ef49df905e 0x25f43f549e1906a 0x12dc25988ba92fb)) (q (w 0x12dc443497d92fa 0x64410d49e38fce 0x23d41f788ce93cb 0x17ac2f489d893cf) (w 0xbec18084f893b3 0x15d40f5821293d3 0x235a4f5c3dd045a 0x13a24f6c7fb0966)))))) (q (q (q (q (q (w 0x12e445b49ef89fa 0x12dc46449f18ff6 0x1c0c2b349f38ff6 0x2004419801693eb) (w 0x26e44db80169003 0x220c4078016936f 0x27de26387f4901f 0x73410b49f98ff2)) (q (w 0x25540a149fb80f2 0x258a4fec2e9040a 0x53c0cd49ff845a 0x15cc1b085268337) (w 0x162c12c4a018aea 0x8bc10c4a0384d6 0x1bf43b44a05830a 0x281e33381428ed3))) (q (q (w 0x282626c84dd0bad 0x282e1af83630aed 0x1c62397c6330e5d 0x283e3a08a0d8ec2) (w 0x28462b0892b0b95 0x284e0af81650581 0x1c6239dc7470e75 0x1d8439b4719929e)) (q (w 0x6660d981988ec3 0x285642a8179119d 0x1cda50bc7610e51 0x1d042e5497792ee) (w 0x159438c85329433 0x286e26d85568e33 0x17dc50ec9a90e85 0x1882510c5c5143f)))) (q (q (q (w 0xc3348a238e9a 0x7040e18a2582ae 0x28a62cb87fa944f 0x1d02515c7550e71) (w 0x15d2516c5830ec2 0x1d543824a2f843a 0xb442fc47398e72 0x28a651487fc9463)) (q (w 0xa519c3650a5d 0x1b2a310c6230c42 0x26a4395462386ae 0x28de01883c2946b) (w 0xf0251cc5970b09 0x74a311c3c50c46 0xb8c1784a3b83ce 0x58451fc237147b))) (q (q (w 0xf6c18c4a4182be 0x29160bc84ea9487 0x172a319c6330d31 0x253c361469989fa) (w 0x253e21285b88d87 0x85a38fc7310e3d 0x85a523c1e903da 0x18cc3844a498362)) (q (w 0x1c6e3aa871a8c67 0xf0a525c2b705e1 0x15b42aa4a4d87b6 0x293e0b684f28adb) (w 0x1b5a528c5370ae1 0x1d3435c46d78e9a 0x294e2cb88b88d73 0x13ca52ac3dd0985))))) (q (q (q (q (w 0xd6c0de4a5789f6 0x184434c41bd86ba 0x1a6629c85fc86bb 0x113c19784630631) (w 0xcbc2284a5988a6 0xedc2284a5b88ce 0xc6420e841f0986 0x159252eca5b14b2)) (q (w 0x1d1c3834a5f8a72 0x66c0d9829a8e0f 0x298e19c83c494c3 0xc62532c04b0781) (w 0x108c18c4a67894a 0x29ae26384ea94d3 0xf0a536c32f0779 0x6e42934a6f87b2))) (q (q (w 0xc62538c5710aea 0x114a539c46308ce 0xf742ba4a758676 0x29e6237831894ef) (w 0x160253dc23b053d 0x18e626386390e6e 0x1cde1ae893509cd 0x16ea53ec41f0631)) (q (w 0x29fe2ea85dd04e2 0x171a540c4a314cd 0x18cc1454a8388b6 0x6ec2924a8589d2) (w 0x13a2543c5d50bb2 0x2a2630885670e06 0x262a545c71f0a65 0xf741de498b87b2)))) (q (q (q (w 0x1a3e4ce868e951b 0x5a4ceca61053d 0x23323cdc7a50f36 0x1a9a530c8ad0962) (w 0x1a9e18280031446 0x2f401c8a23806a 0x2a3e08181050182 0xc620acc159002d)) (q (w 0x137453f4a9187c2 0x12d441b4a938baa 0x12bc41c4a95906a 0x6f41a24a97906e) (w 0x132e26b84ca837b 0xf1254cc3590681 0x6ec2ec4a9b80a6 0x19c3bd4a9d8baa))) (q (q (w 0x4fa550c82d153f 0x26b2551c4b7019e 0x91c14d4aa58566 0x197a4d6c9ad154a) (w 0x24cc2e34aa58eaa 0x2a9e2cb89338c2e 0x11f4554c9c30ec5 0xabc0824aab8c2e)) (q (w 0xdbc3534aad806e 0x11a42274aaf86ce 0x266e4cd81429563 0xe7c2ab4ab38512) (w 0x2ad61f788528aaf 0x14ba55bc2370ae5 0x144c2bb4ab98a72 0x1bbe55286ee9577))))))) (q (q (q (q (q (q (w 0xf9e1f883e70d4d 0x2a4253cc46d14f1 0x43c2404a9187be 0x155a55ec36d154b) (w 0x2afe2bb857103de 0x86a560c33908a5 0xac3454a499492 0x14c5324ac38786)) (q (w 0x263e4c786e694cb 0x2b1621d89930285 0x66a4cac995027d 0x1da43734ac78362) (w 0x1d8c30b47698c2e 0x1d4c3aa87629593 0x1d8e2fb87538c2e 0x1c22358c6b10609))) (q (q (w 0x1392384c617133e 0x15a42ea496792ce 0x1b9e37e86e6933f 0x1582565c3c70759) (w 0x1a72566c92f1256 0xa243b5869d8d4a 0xb9c3ef4acf8c2e 0xf1c2b04ad1905a)) (q (w 0x112c018844e95a7 0xf0401683bc95ab 0xcec01483c495af 0xf7456b4ad994ea) (w 0x1d143a386f095b7 0x2b7634e828c8e8b 0x2b7e56a83430895 0xd12570c4550895)))) (q (q (q (w 0x2a1a1a2c3bd15ae 0x11a42614ae388d2 0xa6c017819a95cb 0x9444164ae78532) (w 0x4fa574c9df05ce 0xe742614aeb81b6 0x267c2614aed873e 0x1d7e3af861695df)) (q (w 0x10ea578c4fd09c9 0x6cc2ee4af38dc6 0xc1257ac51b09e2 0x28d42fb46ab8d56) (w 0xd0257cc56115ef 0x2bee27784f10066 0x13e219ec33d09f1 0x15824a3c4ef128e))) (q (q (w 0x144c2ea4afd89f6 0x2c0615c829c95ff 0xc12581c1b50a49 0x69c28846af8d5e) (w 0x2b7a0d3c4e509d6 0x1bf437a4b0588d2 0x20fc4a088428deb 0x2ba657487de960f)) (q (w 0x2b7a584c45b0f39 0x20cc54a8b0b88c6 0x20fc5788842952b 0x2c3e16882f0961b) (w 0x2aa630b8aa908fd 0x112a588c3230759 0x144c2b84b138672 0x2c5e0b684e6962b))))) (q (q (q (q (w 0x43c58cc0690281 0x1b2418d83b29637 0x1d9c062873108a2 0x1b260348617140e) (w 0x275603489d50281 0x176258ec0690ef1 0x5542654b1f8572 0x9660a982588997)) (q (w 0x16d20cbc14f032d 0xbfc20545b589ba 0x16e626e85b88817 0x13322ddc4dd0b75) (w 0xbec1a044cd82aa 0x95e0a982568683 0x73a207c2ff081d 0x5440e941cf82a2))) (q (q (w 0x7460a881d083a7 0x1032204c2ff0811 0x53c0ce440d85fe 0x257e26c895e833b) (w 0x16da1a1c2fb0685 0x54c12a45b789ba 0x16f626e85bc84ab 0xe120eac15103a9)) (q (w 0x136c2aa438585fa 0xe0e17e83828aab 0xe1a1c0c2fd0701 0xbf44a5438785fa) (w 0x149626c85249297 0x1542294c4d90a51 0x136c2a9455189b6 0x149e26c85268aa7)))) (q (q (q (w 0x280a4b7c15312dd 0x53c0cc4a0382a6 0x253e26e894e8333 0x2a6251dc1511475) (w 0x18744974a9985f6 0x1436268850c925f 0xdda1bcc2f506f1 0xbd41ba437785ea)) (q (w 0x71e0a481c686eb 0x1442287c4d10a1d 0x52c121451189a2 0x9060a582408487) (w 0x151a0bfc14702fd 0xbdc1fd454789a6 0xfde17b83f687f7 0x7121fcc2f707f1))) (q (q (w 0x51c0c141c58292 0x6060a381808307 0xcaa196c2f30659 0x534264432b85e6) (w 0x15b626d856c8993 0x24da111c61d0445 0xb9c57549378c3a 0x6f617d81bc95d7)) (q (w 0x29624d6c0131359 0x5245134a599372 0x2ace1738ab2944f 0xf9a557c2f5155d) (w 0x12e44ea43e785ee 0x29764dc8a5c93ab 0xa315c62b0005 0x1894001462d8c5a)))))) (q (q (q (q (q (w 0x189e31380028c4b 0x9a001c6290005 0x18ec01346298c7a 0x2a632480a8804f) (w 0x55a31dc66902ad 0x19b40ab463d8cd6 0x19a633781568c93 0x6ba0abc67102ad)) (q (w 0x1a0c0f241af8cf2 0x99634a826483cb 0xc12335c6a90609 0x1b041c943058d5a) (w 0x106e36e841a8727 0x185a336c76b0c2d 0x1db430f46178ece 0x187e3b7861e8cdf))) (q (q (w 0x193232bc7550cad 0x1d1c314464d8e8e 0x2a63a380a88c53 0x190a0d7c747035d) (w 0x1cc41c946438e62 0x193e37e864e8727 0x191a32cc6fd0cb1 0x1a9432846478d4a)) (q (w 0x196e352865a8ca3 0x9920f2c6a503c9 0x1d3437f42658d4a 0x19e63a6867a8ce3) (w 0x18f2312c74f0c49 0x1d3c335463d8e9e 0x19ee39f87008cd7 0x1c4a341c73f0db1)))) (q (q (q (w 0x1cfc31346958e7e 0x192639f86488c4f 0xa352c73f0d55 0x1c9c33440038e4e) (w 0xc1639383048cd3 0x1af2354c6fb0d69 0x1bec36a46ab8df6 0x1ad637d86f88d5b)) (q (w 0x1aba315c6fb0c55 0x1a8c34046af8df6 0x18b6351862c8d03 0x5a0a7c14f002d) (w 0x55400b415d82ba 0x5460a8801682ab 0x5a0a9c153002d 0x1f7400b415b82b6))) (q (q (w 0x1af640c80168d47 0x5a360c823002d 0x1efc00b46d5903e 0x1b7641380168db3) (w 0x5a37cc81b002d 0x240b540178eee 0x3e007816a8013 0x5aa009c01302d5)) (q (w 0xbe4264416b9016 0xc0426544c9899e 0x133626b84cc8997 0x55237dc1b512bd) (w 0x22340b541558602 0x15b61ce856c82d7 0x1af2351c7e70d45 0x227436046bd9122))))) (q (q (q (q (w 0x1b5644c86d48d83 0x1b7236cc7c70db1 0x225437c46dd9142 0x5e3bf80168df3) (w 0x4a37ec4b715d5 0x270c56446ff84ee 0x1c4e18d83bc8e03 0x120c22081390769)) (q (w 0x185c4e186e312f2 0x2c42393cac90eca 0x270c362473186da 0xf7439888348e7f) (w 0x149c2bb4731878e 0x1d1e50d81ef02be 0xa444b7474d94e2 0x1d562f4882e8e9f))) (q (q (w 0x54a3b3c49b0f81 0x2aaa3b5c00f0012 0xe7c2ba476d86da 0x1dde1a789388edf) (w 0x1dfe28185051271 0x1efe00380b31339 0x5023e3c75f0ac9 0x18ac34947dd8dde)) (q (w 0x171c4cb843a9017 0x206e1bd83449033 0x29c240fc10f0df9 0x274c0a048238a92) (w 0x43c446c3b5104f 0x22463bc87c100d2 0xef44afc04f0709 0x2c4c41a49978786)))) (q (q (q (w 0x15dc0f78a1a9557 0x1c7c30b4aeb8ae2 0x2c4642088431572 0x2c863a887670bed) (w 0x251a591c97f0901 0x169c57f4b258636 0x2ca61ff8b12964f 0x1582595c3cd0ef1)) (q (w 0x2c741d8475f8ebe 0x126c55e4b1d878e 0x2cbe059840a965b 0x1594598ca350bf1) (w 0xdb44c188349667 0x244004b3586ca 0x4fa59bc00f0026 0x209c1d84b398cce))) (q (q (w 0x2a8a413c069079a 0x1e743e08b3b821e 0x2cfe2898abe967b 0x2bce330845b15e5) (w 0xa623e3c5390f8d 0x101c2294b418362 0x2d1619f84529687 0x2d1e22082830b09)) (q (w 0x14e42c089770bed 0xeca5a4c597098e 0x2aba5a5c065064e 0x11fc2408aaf87ea) (w 0x1cfc23e4b4d8962 0xdb425883ef0e62 0xeb2398c3dd106a 0x26a43824b4f8636)))))))) (q (q (q (q (q (q (q (w 0x14e458685f716a3 0x33459c4b53898e 0x2d5e4bf847e96ab 0x2d6623f89c50875) (w 0x2d6e1f7845b019e 0xdb42fb89bf0759 0x12c455549bf8a72 0x206254bc839152e)) (q (w 0x1bd4385481981aa 0xdb419184e508fa 0xaf415f8b369557 0x1bbc23f4b5d907a) (w 0x1f7c3ce810f1546 0x133459289be96bf 0x165c41e88331082 0x26fe4218845108e))) (q (q (w 0x2d4a592cb491081 0x2d2641f88430b2e 0x20dc225831b1082 0x210c41f8b2507de) (w 0x1b7c5848438964b 0x251c2fb831b0ea2 0xfbc42084cd0a72 0x211c2cb883d1066)) (q (w 0x2d4e4218755108a 0x210c3aa8b2b137d 0x17dc29c8840937f 0x2c4c4df883496c3) (w 0x211c5928b53106e 0x26fe2488755108a 0x26fc592c4b30fbd 0x128c41c841f0846)))) (q (q (q (w 0x20f418c84a91092 0x1d5c2fb49bf9066 0x1604538873b0a6e 0xfbc42084c70e62) (w 0x21144238597107a 0x149a398c83f0eaa 0x29c4575855702be 0x20dc56f8b5387ba)) (q (w 0x107c21184910e62 0x12a442484a31072 0x26fc419883d0632 0x160429585f68e63) (w 0x1d845b1c9a908fa 0x165c3a087430dda 0x2d9458485c296cb 0x210425f8aeb09f6))) (q (q (w 0x20e4248883707de 0x211442385970946 0xc6425488490eaa 0x2c264df8833107a) (w 0x1a45b2c9790769 0x1f7c59687790de6 0x20d418d884106da 0x1cc45848b130896)) (q (w 0x20e43e0841f0846 0xc6425488490946 0x2a52398c833107a 0x26fc3988a9716a6) (w 0x128c20f84a90846 0x1cc6419883d0632 0x2d7c4dfc2b915a1 0x20dc1f787c10922))))) (q (q (q (q (w 0x1d5442284a31072 0x108c21487310bb2 0x2a56419883d0632 0x2a5e2b086c30759) (w 0x210429c836d1656 0x210c5438b13106a 0xc6c2ea84fb107a 0x26fc3b24b098896)) (q (w 0x210426384e50e0e 0xc6c5848aff107e 0x212420f8a950896 0x211425188390952) (w 0x175427d85d90eaa 0xc6421184290e62 0x17b2398c833107a 0x2c9439849bf859e))) (q (q (w 0x20f418c84a31072 0x43c5ad47319066 0x2c264c9813c952b 0x31459c4b2b8876) (w 0x142449c4b53889e 0x2da615082f096cf 0x11425b5cb3d0fbd 0x2bec41f4b6d818a)) (q (w 0x2cf40678af296df 0x2bce3ce87df07de 0x206259ec02b029d 0x126c54a48198556) (w 0x2a563ce87c10fbe 0x33c034810f1655 0x2cae3e087df0ef2 0x10e4297871f0dc9)))) (q (q (q (w 0xfbc1b68323098e 0x24bc5078ab896e3 0x26c2507c597098e 0x25624d8c32300d2) (w 0x20fa4acc43f00c2 0x25ec58e4b73898e 0x116c5954b7592a6 0x17944174b2b8f3a)) (q (w 0x2caa5bcc84916ef 0xdb44204b2b87de 0x198c4bc83af16f7 0x1f7c034810f027a) (w 0xc6c06287790f82 0x2cac41b844b089e 0x179442443af906a 0x2bcc54ac9df152a))) (q (q (w 0x212424d8b4895e7 0x2d4c4ef85e51082 0x2c4c3e087df021e 0x2bcc41b844b0636) (w 0x130c1e383af14aa 0x2cb439f8b1c875f 0x1794420884906da 0x1f7c3648b1d93be)) (q (w 0x130c1e387790f82 0x1cc44238af3106e 0x1b2641a8755108a 0x165c24d8b5716c1) (w 0xce45b98b0c9693 0x1c1c06284510636 0x21044ef87651672 0x43c5a488490bca)))))) (q (q (q (q (q (w 0x295442187c10fbe 0xf9457988370d92 0x1d544228847075e 0x17ac41743af8e62) (w 0xebc586c8390d93 0x15142a18938875f 0x2d262f588388a8b 0x118c41b8af31619)) (q (w 0x20cc41e8319075e 0xebe3aa8845108e 0x20e2579c4cd128d 0x1b241d78b25964a) (w 0x2cb4377813c875f 0x1f0424d8b5e96a7 0x2dce1f184c296af 0x2c763e08b1d0fbd))) (q (q (w 0x113a5bec51315f5 0x2c7441a4b7f87ca 0xdb45ba87de963b 0x130c58e88351082) (w 0x20cc41e831908da 0x2be258ec3af0e62 0x176424d84fb0b2a 0x2dd615c87c10bba)) (q (w 0x179442088490a72 0x2e061e389df15a2 0x1f7c416810f16a9 0x14e45ba879d0f82) (w 0x210c5c083c71082 0x2c7452a8b7908da 0xc6423687310986 0x2c341d78833107a)))) (q (q (q (w 0x1cc615c85dc875f 0xebe1d786c91649 0x2c76087849b08fd 0x103c3dfc0b90f7d) (w 0x2c6c3bc4b5595be 0x2c6e33689510fbe 0xc6c59089c10759 0x210c4a383cd0a72)) (q (w 0x21142cb836d107a 0x170a590c8470eaa 0x24a409e85c501ea 0x43c37b86f112a2) (w 0x13ec3ef8069165a 0xf7c2618abf0f82 0x21245aa85971642 0x1de441b8841099a))) (q (q (w 0x2b4454a85e50f3a 0xc4c41e883313be 0x21144238835075e 0x1f0207ac8390eaa) (w 0x20e441a80f51636 0x2a5618d845281eb 0x15c258dc02d08a5 0x20f459b4b2189f6)) (q (w 0x2d5629c85f6966f 0x11f418d83e50895 0x112c059840e96eb 0x13ec5284b7988a2) (w 0x15c2528c5c30bee 0x18b25c0c35b06ae 0xecc1d68041003a 0x2e1618d84ee9707))))) (q (q (q (q (w 0x2841fd8b830db5 0x2d121fdc439087e 0x1a543924b4581c2 0x1c9631787168d2b) (w 0x10ea5c1c59716a9 0xd6c2784b87818a 0x2c842724b8989f2 0x2e2e19f84509643)) (q (w 0xc625c6c26904ad 0xd8c5754b8f866e 0x1b2459588389723 0x2cae4228837108e) (w 0x281a5c9c3230871 0x1d545954b95819e 0xf841ef83ae9657 0xd5c5bc4b978986))) (q (q (w 0xcd45bc4b99861e 0x14545754b9b861e 0x3145bf4b9d861a 0x3d42528b96973f) (w 0xf942c240f5875e 0x26a44948a509743 0x43c58c865f0cc2 0x1f7c36488390936)) (q (w 0x21142cb87790f82 0xebc1ef88471092 0x3d61d180f508aa 0x12b2528c23b1741) (w 0xc3c2338b970d92 0x3d659580f5061a 0x20e43e0849b16c1 0x2b244d485970d92)))) (q (q (q (w 0x211442380f51086 0x3d65bb87551092 0xec2595c2510531 0xae41784b6193a6) (w 0x13bc0198196972f 0x99c12c4ba189e2 0x252a5d1c29f053a 0x147418c4ba5883a)) (q (w 0x11ac2328318974f 0x2eae28c84ee9753 0x2bea5d6c0e11715 0x16ea5d7c4ef06b2) (w 0x10a453f4bb184d6 0x2ed62898aff1767 0x2456211839b1229 0x2ede187851d14fd))) (q (q (w 0x50a5dcc5bb0bb1 0x65a5ddc09501e6 0x13d401781b30526 0xad42eb4bbd88a2) (w 0x18ac33b4bbf8b5e 0xc3c1b08a7e9783 0x18ec33c81c49787 0x2f1627d8a7e8cf3)) (q (w 0x2f1e3b2873b0b01 0x13a25e4c24f053d 0xad42ec4bcb89f6 0x2f3e13a85ba979b) (w 0x17725e8c1091671 0xc4c1d74bd38576 0xe5c5724bd5861e 0x5842dd4bd7872a))))))) (q (q (q (q (q (q (w 0xf1c5a74bd98a4a 0x1db42be85f697b7 0x24c458887510ece 0x14e4586836d108a) (w 0x29fc28988411086 0x21245ea80f5107a 0xc8c5bc88368afb 0x14dc59087678636)) (q (w 0x1c1c38d8a910a5e 0x131c3b28ac91622 0x20cc424857d107e 0xdb44228473107a) (w 0x15f65ea8b0d1082 0x2c32588c3c70985 0x2f6c5bc4b2196d6 0x25ec590883715ca))) (q (q (w 0x11cc07a89531356 0x2f54586884106da 0x20cc41e857d130a 0xeb2590c0f50a32) (w 0x1db42488b11170a 0x21144a9897b07de 0x2104586836d1642 0x2b92588c833099a)) (q (w 0x2ef44c2831b1596 0x25ec58888371736 0x1334239883d12a6 0x2c34420836d1066) (w 0x3d459085dd0afa 0x69c34a85469597 0xd441c7855b03be 0xeb4272852f0a6a)))) (q (q (q (w 0x2b244bd87070e36 0x131c3b389530eca 0x15f42f78acb107e 0x20ec420836d17aa) (w 0x2c3423980f50b7e 0xfb4557438f908a 0x156e1f78b928a8f 0x33c3ef457d8ed2)) (q (w 0xfbc4a986e70876 0x115423488370f3a 0x3d44228b0d071e 0xe3e1e3857481eb) (w 0x2e8234ac5a91799 0x33409f476995ea 0x3d63aa80f4955f 0x2b9a565c2db05e1))) (q (q (w 0xbbc2bc4af584a2 0x2c361b287128af3 0x11f2588c3650779 0x1b7c3768439161a) (w 0x2e160dc85249643 0xd125c9c33909dd 0x13925dec3bd06b2 0xc6c41f8bcd898e)) (q (w 0x17625edc3bd1306 0x2d7459b8bdd8b62 0x25242284bdf846a 0x16b454349498676) (w 0x2e4c41f4be1861e 0x2f96210831897c7 0x2f9e28f85130335 0x255e220806112ad))))) (q (q (q (q (w 0x2fa62cf823d0b05 0x2fae187832f16f1 0x17ea5f6c0df1581 0xf942294bef8b2e) (w 0x2fce33586b297e3 0x5d6282817509cd 0x50a282c27b0b89 0xfbc5904bf581b6)) (q (w 0x2fde1b283c09643 0x29a25fcc02b032d 0xf1c59a4a69872e 0x2fee1ad83bc966b) (w 0x2ff620380df089d 0xef25ffc3990ae1 0xf5c5214c018886 0x300e14885929487))) (q (q (w 0xc641ed851d15d5 0x29b61ed8a6c980b 0xf0a603c1b70aed 0x257e19c898312be) (w 0x1d1a604c32f132d 0x2ffc57547478732 0x1d1e3a38a7097ff 0x29f2605c3650789)) (q (w 0xc6c21f4a7d872e 0x303e3488240981b 0x123a608c4fb15d5 0x1392609c4530776) (w 0x10742074c1586a2 0x11440598b12982f 0x2bc5604c198672 0xd8c4a34c1b816e)))) (q (q (q (w 0x1b9c39e4c1d89de 0x2eae1988baa8e7b 0x10ea60fc1b1032d 0xfbc21c4c2187de) (w 0x308e2cb8b068873 0x309619784070895 0x2b123a2c7450b89 0x2112562c0cf07de)) (q (w 0xfbc40c4c278eaa 0x271422048198b2e 0x17a442249c588fa 0x2bce1868af29853) (w 0xce44238a711845 0x20d45ea898b08d2 0x1154419883d01ea 0x2c1c19c8af29847))) (q (q (w 0x20cc41e80f5106a 0x2b0c27c4af3908e 0x2c1e1de8747099a 0x2c1c61185370ec5) (w 0x29cc423859715e6 0x2f544c5846908ce 0x20cc41e80f5106a 0x212441c849b0af6)) (q (w 0x2d7a579c4550f82 0x2bcc583c83707de 0x1f0442488390936 0x2f6c5e2884695e7) (w 0x1c1c4d488411706 0x126c42187651592 0x15ec3e088491072 0x2bcc26184ad072e)))))) (q (q (q (q (q (w 0x20cc41e8bd51316 0x2f6a5afc0f5106a 0x15c427d88410e12 0x12b41cb8aed16be) (w 0x2f544c58af30986 0x3d441a8833107a 0x1f0441c849b160e 0x2ddc61386c91092)) (q (w 0x1c2611d829881eb 0x2bce1868359132d 0x2daa5afc5af0bb1 0x20dc2ad86e912a2) (w 0x211441f845508d2 0x186442385130eaa 0x156e07a861b1086 0x1d9c3ef8b7b1121))) (q (q (w 0x20e42ba855b17be 0x1d5441f851f106a 0x210c30c88470a26 0x2c1a3b3c0f50c36) (w 0xc643e0841f160a 0x156c2618aed0922 0x14743aa88450ece 0x20e441e88330a26)) (q (w 0x211c30d8843106a 0x2dba2adc0f50c32 0x211442084cd16e2 0x11bc23485a9106e) (w 0x2cdc2ee85d708aa 0x14dc11a823716ba 0x20cc2ad85710aee 0x186c42188351072)))) (q (q (q (w 0x212407a8619108e 0xc7c4e18b4c8ab7 0x2c644ea865f064e 0x1f7c3e0849b021e) (w 0x20fc18fc7ff1076 0xf1c41a88390a26 0x20f44198a910822 0x21143bc8619108e)) (q (w 0x186c421855b0eaa 0x1da23b3c0f51092 0xae418f883f099a 0x11b420888330bba) (w 0x211407a8619108e 0x2a443aa87790ece 0x186c421855b078e 0x20e441e88331092))) (q (q (w 0x2aca18fc0f5106a 0x182c2ea455b819a 0xc7e5bb831e8ecf 0xa2a3b4c7dd1659) (w 0xfbc5ab47dd8d3a 0x1d544228469106e 0x20e407a8619108e 0x1f453289be9123)) (q (w 0x9ac56b83c11246 0x12b459b85d9072e 0xbb45ef823505de 0x249c09f49bf8aea) (w 0x131c18d80cd09ca 0xae44208997105a 0x2bb425684290bb2 0x20fc3aa8845137e))))) (q (q (q (q (w 0x211c27d85130a3e 0x43c3ce8a550c32 0x22443e088390fbe 0xc7c30d884307ba) (w 0x1772416c0f51092 0x211c416857705de 0x210c1ee88910c32 0x3d418f88490c36)) (q (w 0x144c27740f596ee 0x20b61ea8a78863f 0x3d2448c5e714fd 0xafc2ee40f58d92) (w 0x26fe2538a548d93 0x16ea4eac21d05e1 0x2d362eb8b07884a 0x2cca5abc5bb0bad))) (q (q (w 0xb5449c4b338c26 0x142415785ca96bb 0xb4c2fd4b6b8c26 0x2dde162829896df) (w 0x2dee01780b3029d 0xcec228841d1299 0x45c3154bc594ea 0x3c4024bdb822a)) (q (w 0x16025efc8590026 0x83460f4c238b2e 0x245ef4c1f8056 0x309e116821697bf) (w 0x102a615c0790789 0x67410d4c2d883a 0x108c5334c2f9492 0x86451d821a94cf)))) (q (q (q (w 0x30c62f2884a9477 0x74a619c1d30425 0x33c4ee4c358bca 0x30de0c484f093bb) (w 0x2862597c41d165d 0xe541c24c398dbe 0x2f7e42c8bde9877 0x24d62e5893509d1)) (q (w 0x84a61ec1b50339 0xb645ef4c3f8312 0xec44284c4185b6 0x310e30a806100f6) (w 0x502622c51309ed 0xf02623c10f0966 0x5b41024c4980fa 0x313638384e69897))) (q (q (w 0x123a5c8cb910e8d 0xef41e289150096 0x2ecc2ea4c4f86fe 0x29fc5ec8a869767) (w 0x314650b856097b3 0x176a39cc7390b01 0x18dc62545db8b2a 0x3156135825698a7)) (q (w 0x315e2258b7b08a1 0x18ce145863309d5 0x31660af822d1401 0x14c262dc56f042d) (w 0x1c7c2b184e703ee 0x3176308872f1276 0x1142347c68f0409 0xcec53a8c5f982e))))))))) (q (q (q (q (q (q (q (q (w 0x318e058815298c3 0x114261dcc3b0785 0xd0a5d2c3c3174a 0x3196229844f06b2) (w 0x123a633c5131879 0x64414e4c698706 0x5440a7821a98d7 0xce402a8c2e98db)) (q (w 0x65a637c3c30782 0x31c627784f9036a 0xcec53a841d08a1 0x31d619c84f898e7) (w 0xa6a638c33918e1 0x66c0b081b304b2 0x317c2294c779746 0x5ec0b88a2498f3))) (q (q (w 0x31f6263858098f7 0x2f6263fc2250ef9 0x2cc42b14c81865e 0x17742ec84fb0b2a) (w 0x320e50488ea9663 0x2fce1798bf30655 0x212a642c5eb0f41 0x1612643c8550bd6)) (q (w 0x18dc0ff4c899456 0x13645c988dc83ff 0x17ac43a4c8b89ae 0x298c5d28ac0991b) (w 0x110c4a64ba58672 0xdf41e04c8f883a 0x324e11a8aca9923 0x21d264ac33909ed)))) (q (q (q (w 0xd6c2284c9782f2 0xbac2ec4c9986c6 0x18363068bce9937 0x327663b802b1745) (w 0x327e015802d09f1 0x2b0427c84070999 0x25946044ca18672 0xf1c2b24ca3861a)) (q (w 0x287650e85f8994b 0xf0a526c3331499 0xf6e1ed8aeb06b6 0xf4a653c51309e1) (w 0x2ef2654c66b0da2 0xcc44c24cab962a 0x29ee0b68a7a995b 0x1b2a657c3970709))) (q (q (w 0x14e42fc4cb186b6 0x189433a81829967 0xd661ac86ca8307 0x32d602b80591449) (w 0x32de08880bd0265 0x15c265cc4c70b05 0x13e42924cbb8a3a 0x1ac03a8774997b)) (q (w 0x1fa40338780997f 0x278407a4cc1997e 0x3316234898c9987 0xeca663c0cd140d) (w 0xf342b34cc98646 0xba417287e09997 0x333e03a8a06999b 0x2aca668c0db0875))))) (q (q (q (q (w 0xc8c1da4ab381b6 0x19fa669c8b311e6 0x1b0266ac1c50c56 0x335e473800f0012) (w 0x3366117822b0011 0x336e117822b0ed5 0x21cc00780091011 0xf342ba885e99bb)) (q (w 0x1cfc1d84cdf878e 0x338630a84810e7f 0x240a8814f0425 0x2cf2671c16b001e) (w 0x2cf610b82130096 0x3372672c2e71095 0x33345684ce78026 0xb3c2f4825695a3))) (q (q (w 0x339667287e299d3 0x1a8a671c01319c5 0x33ae3f88009001e 0x297c361c6c30761) (w 0x33aa676c3cd06da 0x2492675c7f10026 0x17a43fc89f91452 0x1a62492c7fb0c26)) (q (w 0x1854309836d1646 0x28b651685c49647 0x33be3098a1d0b89 0x33b2678c22d1679) (w 0xb3a676c6150c26 0x33ba679c213051e 0x286a677c53909fa 0x33d62b98577073a)))) (q (q (q (w 0x24e267bc2c70425 0x2e241a04cf985a6 0x6dc0d9821299f7 0x33fe2a58c5899fb) (w 0x2192680c5eb10a9 0x63c10d4d038bca 0x341e43980129a0b 0x149a684c4910985)) (q (w 0x2a442bb4d0b9932 0x343e26684f09a1b 0x1b0a688c9c10761 0xdb41d646c386da) (w 0x34561b683b09a27 0xa7a5b2cb650de5 0xafc0044d17831e 0x174c5c94d19857a))) (q (q (w 0xe645394d1b9832 0x347e52988b49a3b 0x1e3a690c59711f9 0x31e2691c7930b2e) (w 0x7441674c798bd2 0x185430988189a4b 0x18545ac481988b6 0x214c172883696b3)) (q (w 0x126c1f78b589a4f 0xb3c0588ce896b3 0x34ae263885a9a53 0x2d9630a8b650901) (w 0x1ccc1d9834d0acd 0x25432086451382 0xf3430a86130072 0xdbc1b383e68e67)))))) (q (q (q (q (q (w 0xb6412582ce86cf 0x82c115822f0026 0x201417386a286df 0x33ac1738bde87cf) (w 0xdb41e687189a5b 0xc3c25647198c26 0xb9c3fb4d2f861a 0x126c6804d3190be)) (q (w 0x34d629c87f49a67 0x34de2278ad501c5 0x34e664f81930431 0x1fd2687c5e91a1d) (w 0x86269dc61b14be 0x33aa69ec029005e 0x2c0a69fc231045a 0x35062eb85d906c6))) (q (q (w 0x10941878b030bb9 0x1dda6a1cd410b76 0x7840d48261071a 0x158c2fc85f70ac2) (w 0x82414c41e18c36 0x86402681d28eef 0x6cc0af8cfd1a8b 0x13f42b14d47836e)) (q (w 0x352e16e82f09a93 0xc3c1838a911739 0x35361ca8318973b 0xdb44a9897b0761) (w 0xafc6a54d4f8962 0x354e54884c29aa3 0x2bbe4c28aef0c1d 0x15da6aac5e50fc5)))) (q (q (q (w 0x26f45684d5785de 0x1fb26acc24504ce 0xdb42404d5b86da 0x1e403d8c629abb) (w 0x357e10c8299053a 0x24c26b0c4211315 0x1d4436f8761168e 0x14e44b34b478bee)) (q (w 0x1ce639c84e49ac7 0x103c5bc80070685 0x186c29c875e9acb 0x6ec1b185288ebf) (w 0x146c2784d678ba6 0x2cc14d8c3c9ad3 0xdc49c4d6b800e 0xae45654d6d8072))) (q (q (w 0x1b2c1cb89969adf 0xae414c4d71868a 0x131c49e86169ae7 0x27161f789c4927b) (w 0x35d643e845b0f41 0x35de431845b0f3d 0x14a26bcc03318ad 0x2e412c4d7b86c2)) (q (w 0x14922c6c26b0b1a 0xf8a62dc36118b6 0x130c6bec30f0626 0x24026bfcbb314fe) (w 0x9ac14c4d8186da 0x113c2c6829a9b07 0x17e22c6c2b9163e 0x63c0724d8592ee))))) (q (q (q (q (w 0x2b7a6c4c0b31b0f 0x139a6c5c44b06b6 0xb841784b5196a2 0x7c46714d8d8456) (w 0x1341094d8f8aea 0xa6405882589b23 0x15b43074d93853a 0x1e4637456d8986)) (q (w 0x36466c8821898df 0x365611b823519d5 0x33aa6cbc3dd1981 0x364a6ccc2bf057a) (w 0x33dc6724b7796ee 0x36765bb8ad11b37 0xfbc610873d0b0d 0x6e40da82188e7b))) (q (q (w 0x32c462d83c29b3f 0xf6e18683da98b7 0x368618683851231 0x1fd26d1c51f19e9) (w 0xd6c2ee4da585ce 0x7246794da78896 0xbc415b82b319c6 0x29a41cf8caa99e7)) (q (w 0x8dc11a8bde94d3 0x36a603a88509957 0x2dea266c3010999 0x11145974b7b85fe) (w 0x1836214860c888b 0x2c0a2abc4db0aad 0xbfc53e4b0389b2 0x297e30d8a5e94fb)))) (q (q (q (w 0x2fba3b5c0130ed5 0x186c34c4b2f8c32 0x2fbe25b8cd08d33 0x33fa610c4af1841) (w 0x38468b4cd182ce 0x33766838cdc99ff 0x2c7255ec4b11579 0x12e458c4b1d8966)) (q (w 0x2cb62588b2c9633 0x2eda5ccc35f1731 0xd7c5794bb78622 0x2fd625b8bf495e7) (w 0x2d6a683c46b1b4d 0xc5c5f04b5b895e 0x15f6258857c97c3 0x3352637c00518dd))) (q (q (w 0xbfc6474cd58292 0x345e5048d40991f 0x25026a0c15f1b45 0x186455349418c3a) (w 0x2be630d8af8954f 0x209a40dc30d1035 0x134c2a248278972 0x15162598ac489a7)) (q (w 0x313a562c0151941 0x2c5e24c4f8022 0x31ee0a38c7a978b 0x27723bfc4d10efd) (w 0x12d44d849dd896e 0x2aae25a8aaa9363 0x2cc2393c4b90e4d 0x1c0744b318c36))))))) (q (q (q (q (q (q (w 0x5ac3b540e781ce 0x10e6257843881d3 0x2fd2235c46b17d5 0x17ac63c476b85ce) (w 0x2e0e30e8b8297eb 0x3162448c5e31121 0x9a46ac4c5982ce 0x1db6258876c98f3)) (q (w 0x2dc24e2c4af1389 0x292462d4b71896a 0x2c862578b2098b7 0x2b2a2aac1eb0aa9) (w 0x2c6a650c1ef1426 0x63c5d14b1b8052 0x4826d1cce51ab3 0x1aba6d3c005000e))) (q (q (w 0x131c2734dab87d6 0x36be29d89389b5b 0x30f26d8ca1305e1 0x2cda6d9c03309da) (w 0x15d426c81f119c6 0xb7c1784db58aee 0x36e66718db78566 0x84c6c881eb03a5)) (q (w 0x36f615982f09b77 0x338a6dfccb10779 0x2c7a6e0c2b70566 0x39414d4dc394f2) (w 0x371e1868a1a9b8b 0x8626e4c32309d1 0xa6a6e5c06102da 0x370467182f104d2)))) (q (q (q (w 0x291c5cb8a009b9b 0x281410b816703d6 0x2cda6e7c2190322 0x66a6e8c2b70566) (w 0x2ddc6e9c259000e 0x136c2b94dd584d2 0xc8c47c4dd789b2 0x18242b94dd99172)) (q (w 0x13341dc84f89bb7 0xa7c0f582530aea 0x11426eec1910426 0x29cc1f08ddf8686) (w 0x378e2c88c9e9bc3 0x7c40f4898718b1 0x6440c28a00930f 0x379e014829c9bcb))) (q (q (w 0x149a6f4c3dd00fd 0x64468b4dc79b8e 0x37b66d086ca9bd7 0xa726f7c0550c45) (w 0x14459e4df19bd6 0x276e30a89da9be7 0x14a62788b890a51 0xc8c27e8c39087d)) (q (w 0x1dd25c4c6150c26 0x13f44864c39879a 0x184c49a4df591f2 0xc4c20f8b729bef) (w 0x126c34c4b73861e 0x41c04381369bf3 0x25e65a80969bf7 0x25233ac67502fd))))) (q (q (q (q (w 0x1c94287406580ca 0x37fe26684ee9bfb 0x4da700c5130bad 0x1e43514e03996a) (w 0x2bdc2b14e0580f6 0x28de03d8a369c0f 0xa6a704c2470531 0x1fea705c5d704d6)) (q (w 0x383627d84fd0bae 0xb7c26084bf0ad9 0x23d427e89088adb 0x3c0098c6c9c1f) (w 0x8ac117816b19b2 0x3c00986bc9c23 0x384e117822b19b2 0x2400780130db9))) (q (q (w 0xacc15c8e1591d6 0x13e270bc1b70456 0x165c4654cfb99f6 0x14d270dc8c71c33) (w 0x37a42bb4e1d86da 0x6443f9892509f6 0xac02585e502da 0x7246e78cf30426)) (q (w 0xa846e082eb0572 0x24963f182331bae 0x61410982c3052d 0x26f456582d919c6) (w 0x1f8c1198dd7124a 0x388667b89bc9c3f 0x33d2711c2330fc6 0x338c7118e25836a)))) (q (q (q (w 0x26f45658d4b05b2 0x1f8c711c2331bae 0x284c63382129c4f 0x33c46744c678392) (w 0x2c00381650392 0x38a6210844e99e3 0xbec1a08319133e 0x13bc5ce83dd0982)) (q (w 0x15cc2bb89ff099a 0x319c2f285e9033a 0x7245098cf10426 0x2d3a4ffcdd702be) (w 0x13043f4845106da 0x14dc2ba83c707ba 0x1d0c4e089a90bee 0x126c2e287eb0e82))) (q (q (w 0x1fe43f68a291032 0x185430985e90bd6 0x13ec3fe87fb0fc6 0x1e5c15087e119ea) (w 0x27fc6cc87bd0fea 0x8cc3f18e1f05d6 0x27fe3f185e51c4e 0xeb25a7c0af0245)) (q (w 0x13043f4836d16ea 0x14dc2ba83c707ba 0x270437689a90bee 0x126c2e287410e86) (w 0x17ac3fc87ed1452 0x1f8c30a86130bd2 0x33d427d87fd0ff6 0x39c1508d990bca)))))) (q (q (q (q (q (w 0x1ef411987f513fe 0x38a5bac7e3124a 0x7246788d29015e 0xbac4928b7502ca) (w 0x84a492c7e313fe 0x388a4ffc2c71c4a 0x4a492c7e3124a 0xb6c16e82d913fe)) (q (w 0x2dd61198dd719e6 0x26f270fc1850531 0x36ec2ba4e2385a2 0x286a715c2331c4f) (w 0x21ac5468e2d8732 0x7c46da832305be 0x21d465889bd13b6 0x5b40c281910526))) (q (q (w 0x15dc2ba84fb1c56 0x8cc69e80c503ea 0x9d44de4e2f90da 0x373c5028dc119ba) (w 0x1304548807f0856 0x8cc6eb83dd097e 0x176413a8db49c63 0xa4c22a8d75137a)) (q (w 0x38c47158e2f030a 0x7d406f8b7510da 0x3400a82331a7a 0x2ae05580b3015e) (w 0x2b2c6a589ff1881 0x28824ffc233137a 0x21944318d330b2e 0x34b443085e5057a)))) (q (q (q (w 0xa840dd8c670bd2 0x15d427d853713fe 0xb9c11986130aee 0x2d825bacce5124a) (w 0x21745b0c13d06da 0x17ac0348855021e 0x2dd41e383dd10a2 0x249417386150ef6)) (q (w 0x33941198d3d018a 0x249417387c30156 0x72440440ab8156 0x370414982131b22) (w 0x2dd61198d3d1bae 0x3946e184211b15 0x6441ef84c11522 0x84c2b9801100f2))) (q (q (w 0x7a40f88db51012 0x57c16d8dcf130e 0x34f46eb81f502ca 0x2ac5ba89bd0466) (w 0x2c744bf85fa98cf 0x21ec43785970936 0x21f41f283ff07fa 0x2a441a18dc30896)) (q (w 0xf841ef83dd0982 0x11a458f497f8c26 0x25fc2bb85751b8e 0x441688dd701ca) (w 0x21fc3e282750322 0x36440c28cdd05be 0x319c1198d3d1012 0x24940558b75137a))))) (q (q (q (q (w 0x84c161829892ff 0x25fc16c8ce3030a 0x375c5ba89bd18ce 0x2ac07180ab0466) (w 0x366a055c2331a7a 0x179467a497f8466 0x25fc4de81bb16eb 0x3394119815f030e)) (q (w 0x35dc5fa8852830f 0xdb4680497f800e 0x14dc66f4c6790ba 0x283463385331886) (w 0x25fc2e587411382 0x21743bd8b7509f6 0x84c10c81bf005a 0x218c15080ab0c26))) (q (q (w 0x8cc6eb8cf11a32 0x33940c38c41137a 0x286a4bfc92505ce 0x2804293830d0bca) (w 0x2dd4621c2331bae 0x34644bf81930466 0x26f41198dd719e2 0xb9c67281871882)) (q (w 0x2934293497f924a 0x1ec10c819316ea 0x33c468c897f10a2 0x375c0c38c41137a) (w 0x339449282e70466 0x86437d83c2830f 0x4241f280ba92ff 0x254436f813d0876)))) (q (q (q (w 0x33c2e5874b0e82 0x83c56288531aee 0x13ec621897f00c2 0x185430983dd0aee) (w 0x9bc63c879f0156 0x4c15e88630542 0x7341f382331bae 0x31044de81c9030e)) (q (w 0x25fe49282e719ca 0xf742bb81bb13fd 0x2494173823312fe 0x1d14596497f99ca) (w 0x17ac43288550b2e 0x218417386130bca 0x26f443182a10bd2 0x367c0ce8c410a26))) (q (q (w 0x3394119807f0432 0x24941738851030e 0x249417387c309f6 0x72442e823316ea) (w 0xb9c4bf8ce5039a 0x31e41674745924a 0x3394006804b19d2 0x17946508e2c92ff)) (q (w 0x36cc61e8513151a 0x8cc1ee85770aea 0x310416d8e2493ff 0x2494173897f0bca) (w 0x1d1410b821319ca 0x85c4ff807f0466 0x339411987450426 0xb646da4187830e)))))))) (q (q (q (q (q (q (q (w 0x265a3a2c23303ea 0x149c37d830d0bd6 0x6141198745172e 0x35bc6e6497f8322) (w 0x33cc025807e93ff 0x375c2b4874512fe 0x1d160c781850466 0x63c679804b1bd1)) (q (w 0x27fc6f287450aee 0x85c6eb80ab030a 0x1d1611981870426 0x25fe16d82d919c5) (w 0x375c10981850e8a 0xa5a3a2c1870466 0x26f4161897f030a 0x375c3a281c91b82))) (q (q (w 0x1d160c380ab0466 0x2ac1198dd71b99 0x280a4ffc187030a 0x130403f85d9001a) (w 0x261c6da829b07ba 0x26f44ff81651b9e 0x1d14055823303ea 0x261e0c3818f030a)) (q (w 0x27fe1de848914a9 0x1d3437d8a0b132e 0x29366eb83dd0aee 0xc8c6ba80cf13b5) (w 0x342c4364ac58f42 0x21d427d8ac516eb 0xecc4d2843c958b 0xf941918d75019e)))) (q (q (q (w 0x13c6f0848f10da 0x1fc25f80110096 0x18545628577078e 0x1843d088751bae) (w 0x2dd42bb443d90d6 0x33845b283c70646 0x21bc087849b06da 0x1f14526886b087a)) (q (w 0x21fc030887502da 0x131c43d443d90ee 0x31642a6843c934b 0x370415c8dcf19a2) (w 0x6140c78191130e 0x2ac49282331bae 0x316221ec745030e 0x375c6e08ddd03d6))) (q (q (w 0x1ec404829d0466 0x8cc6c882190426 0x61c21e829c924b 0x378c6d149878156) (w 0xa7c500807f000e 0x261c6e082b703d6 0x61c0558dd7124a 0x364410c82130e8a)) (q (w 0x10f45808233087a 0x35ba055c0ab030e 0x10945e74187846a 0x147c5cb87310bae) (w 0x94407482371aa2 0x61c15c8a0918f2 0x10f605589df15a2 0x1d1621285e90b75))))) (q (q (q (q (w 0xae46a587310bae 0x2cda492cb9705b2 0x61c4c3cd9505d2 0xbc5f38925046e) (w 0xae421e829b0532 0x293605589df15a2 0x2b1600680af1a49 0x2b1407284471bfd)) (q (w 0x66c52682d90b52 0x1cc42eb8925046e 0xa6c14c802f17ce 0x277c15c8187087a) (w 0x1a8a21ec0ab15a2 0x2f542da492585d2 0x9dc5ea80c28b6b 0x184c2dac2e90b6a))) (q (q (w 0x11741578938949b 0x13ec2e185c516eb 0x14fc1e383cb0ae2 0x14cc1d885370a82) (w 0x1a3438d892912f6 0xdb410086870d12 0x1fec3f68cc11452 0x1ff43cb87f50eea)) (q (w 0x1fbc3ef87f90fd2 0x298c52687e50fb6 0x184c0df892300aa 0x3940b6825b0c2a) (w 0x66c4ef8165158a 0x2b4414c829b005e 0x77c5ba468982c2 0x8042fb85c30b8a)))) (q (q (q (w 0x18dc494875109f6 0x1bc437683c909de 0x338418d83490dee 0xdb424d8b650902) (w 0x1fb43de8cc11452 0x1e5c3fa87750ff6 0x1f7c3fc87e90ffa 0x184c3f287db0fde)) (q (w 0x298c2da84cd0c2a 0xb3c084804b00a6 0x5b412d86130d12 0x2b1407281610336) (w 0xa6401789df02ca 0x20020cdcad10536 0x17ac0cd4201924a 0x87421e85e50bd2))) (q (q (w 0xa64017820105e2 0x2b44159829b158a 0x277c0b28c7905b2 0x8dc525419b8156) (w 0x8d411b89868403 0x33aa2dac19b0156 0x2b446e8868985d2 0x130a491c19b0156)) (q (w 0x153425683af1416 0x2f5454885750a96 0xba441981670c26 0x249649185b50156) (w 0x1fa43a0836d1a21 0xf746cb8a290b8a 0x15d43fc84fb078e 0x184c2f285e90ae6)))))) (q (q (q (q (q (w 0x1f7c15089df0c2a 0x261e3f687fb0fea 0xf746cb8d150fd1 0x171427d8aeb078e) (w 0x1d443ab89c11252 0x17a43fc8a290bee 0x1fec3fa86150c26 0x15343fe849b0ffa)) (q (w 0x1ef44c385370a96 0x248c15085b513be 0x1fb421e80ab0fbe 0x1a2459b443d924a) (w 0x2ac4ef843d1596 0x367221ec5b50336 0x57c2f48cf5036a 0x10f415b82f11a96))) (q (q (w 0x66c0558ad113be 0x2fc132419b8b6a 0xba441f443d855a 0xba442445b58fe6) (w 0x116c3cb46898ffa 0x277c2f5819a9247 0x13f45f140ab8156 0x2af42e2883509f6)) (q (w 0x1d443ab86ed1252 0x43c5ad85f7106e 0x133441c85390936 0x15ec30985eb1082) (w 0xdb40348ce08337 0x117c5b34925879a 0x261e30985c70b8a 0x1a24055819b1085)))) (q (q (q (w 0x30a43e089df0fbe 0x1214225419b93be 0x66e0cd879c9497 0x175c24d84fb1c0d) (w 0x21042dd88390a72 0x5943e085e90bd6 0xae43098bd51086 0x2cac5ab4a4d843a)) (q (w 0x8e40b081b10372 0xae43098bd5149a 0x20e40878b58949b 0x2d660da8b7696af) (w 0x184c5ea85bb0bae 0x2cdc3aa82d90572 0x29345cb8d6f05b2 0x2d962f489de949b))) (q (q (w 0x14e42638b510bf1 0xc8c4ed4b518c26 0x2d444204b6788b6 0x5b40c685b509fa) (w 0x211c56886891086 0x295a5bac84505a2 0x1cbc1d985610636 0x17e43a887591382)) (q (w 0x43c24d8b5a94af 0x2d945ba8b7697c7 0xbc456582d9166e 0x2934423819b0542) (w 0x2ac4ef8ad10d12 0x120459a856496cb 0x1d6441b86ed0e5e 0x126c2fb8b5b0ea2))))) (q (q (q (q (w 0x211441c8539021e 0x1f042f485eb1082 0x210c4ef86150c26 0x87442387df0156) (w 0xf442694b358f3a 0x310e16a815696eb 0x2bd657a81b11655 0x11d62c084751705)) (q (w 0x28343b089a90a5e 0x131c2b187290e56 0x17ac42088390a72 0x2bd442284fd0c26) (w 0x2d9410e8b350b6a 0x2934423819b0542 0x2ac4218ad113be 0x17ac5ab419b8d12))) (q (q (w 0x11542348837019e 0x16542cb8847163e 0x66c614879d0f82 0x277c56886890fbe) (w 0x239c2cb88ee8337 0x165c66b45b591d6 0x3c00986dd1302 0x3352395c5b50012)) (q (w 0x120429880cb06e6 0x254437a871b027a 0x1854386870b0e0a 0x2cd602f81f2949b) (w 0x1abc1c485518aa2 0x139c28084ff02ae 0x126c47b84c7149a 0x5b40c880610a72)))) (q (q (q (w 0x84c10b88ff11ae 0x93c16785eb0212 0x7240eb86dd0132 0x1f5c44f8825120a) (w 0xb6c1158cf296af 0x440068b3c96cb 0x158c0d7872c9853 0x6be3098229006e)) (q (w 0x1abc22f83d11421 0x168429c81af02ae 0x1e3c47e87b70b46 0x226c41089091c1e) (w 0x6be26a86131206 0x16742cf8b570f71 0xe240d78a290b2e 0x5b40c781910aa2))) (q (q (w 0x135415080ab0426 0x16d45b28c2903ae 0x1cac11582db0392 0xacc15c82b70bd2) (w 0x113c70d41af8336 0x4f42e580cf08aa 0x1c3448f89510e82 0x23e448084c709ce)) (q (w 0x64414980b71bea 0x1ec109898102da 0x42415086150c26 0x1eec485890d00c2) (w 0x1c0058b3c9423 0x241c5088b5780fe 0x30a410b81af0ffa 0x1cac11581c916ca))))))) (q (q (q (q (q (q (w 0xae415980ab0b6a 0x6be0cd85e9056e 0x2d946148b57042d 0x66c11581c902ce) (w 0x14e424d8a1e9423 0x242c3ea88d50b8a 0x240c4848e0f11fa 0x126c3e74a1f8c26)) (q (w 0xc6c6fb8b57919e 0x130c22a847108a6 0x2c342404c678922 0x2e0c47888d113de) (w 0x1d0448f86ed0c2a 0x2d5a63cc7431352 0x35c25abcc6709fa 0x31e2633c4c3089e))) (q (q (w 0x29ac47d4b5796ae 0x2d5c47c4a6b91e6 0x1d0448f8a6b13de 0x13aa535c6130b8e) (w 0x126c2638539149a 0x1f5c47b88ff11ae 0x241444f890d0f72 0x114c18d8a6b0ff6)) (q (w 0x287c633845508e2 0xf540918099016e 0x17ac18683130612 0x5b40c882930aa2) (w 0x184508807b0426 0x2d9410b81091852 0x75c11582db0392 0xae415080ab02ce)))) (q (q (q (w 0x28460d7819b0bd2 0xae44758e171b81 0x26a423a8ab8943f 0x1d043a18a0d0ec2) (w 0x237c27e84c70b8a 0x239c47788cd11ba 0x370223ac61311c6 0xa84055847505de)) (q (w 0x284450f81af0bd2 0x4c0aa41af8336 0x11d626b8009001e 0x14a20d7c5eb035d) (w 0x2ac0d78a1f8322 0x284423a82b90336 0x3a20cdc2b3056e 0x4c0a741af848a))) (q (q (w 0x29360b5800f1423 0x16ea535c22b1595 0x165c4814b578842 0x43c09e4b65920e) (w 0x1f5c24d88d69853 0x4d432d875c98cf 0x31e616a80590d32 0x1fea650cda510b9)) (q (w 0x1e5c3fe87f91032 0x158a40cc2e70fda 0x131c27e8583142e 0x76c33c4a178c26) (w 0x1ef417387c299bf 0x33ce2f587ec99e3 0x2152688c2d519e1 0x17ac699c7ed05ce))))) (q (q (q (q (w 0x33946cdc49b1b2b 0x218a6d2ccf11b3b 0x37064308db58b2e 0x37041738a290ff1) (w 0x8bc1784dc18bde 0x2f5c3f54dcd857e 0x17dc08789d91b82 0x1bd43a8848108fa)) (q (w 0x14cc1c28721141a 0x185430981bf039a 0xd946d28cf115a2 0x14e42f58d330bd2) (w 0x2ac6988ce51942 0x43c4ec87ea8e43 0x373e30a848108fa 0x1fe43f580d51841))) (q (q (w 0x30826e8c7970fc2 0x1e7c4308853019e 0x1bc43718dd105ce 0x17ac69985e91b9e) (w 0xaac4c34ddd99ca 0x1f843fc87fb07da 0xbdc0a484cf0f2e 0x11f42998ab9021e)) (q (w 0x1bb450689290902 0x37042fb87510eae 0x130c22a8ddd17ae 0x184c1c48395072e) (w 0x33c41698d110c2a 0x34cc2f483651b4a 0x339465085390bd6 0x17da6f0c0ab1a62)))) (q (q (q (w 0x11543a885d91b82 0x29746e78ddd0dda 0xbbc167816904d6 0x27ec02980e319d2) (w 0xe041c28005001a 0x34cc29c87211bc2 0xd942f485eb1942 0x2ac6988ad10c26)) (q (w 0x33946d28cf105a2 0x87465283c08703 0x1c8630989fb00f2 0x329642882e70fd1) (w 0x1faa6bbcd7710a5 0x2d6a40cc2e71032 0x21844318853021e 0x17a440c87e10f3e))) (q (q (w 0x2d6e67285eb1a66 0x4f415780631449 0xdac1b980c5130e 0xfd424083ed14b2) (w 0x2184428886307ca 0x215c3bd879f10b2 0x43c55e884d1006 0x254430a82e7163a)) (q (w 0x24a43a886ed0eba 0x184c29c85f70eae 0x16c1b583929bc3 0x171c22e8987079e) (w 0x1dd43f087fb0556 0x1f943ed87ef0f2e 0xe4e0558d310c26 0xc6c42d84c715e1)))))) (q (q (q (q (q (w 0x218c1ea83bd1306 0x2af46f0886110a2 0x24a45ad839305ce 0x1d643ab86ed123e) (w 0x184c6e085f70ea2 0x33c41698d110bde 0x34cc2f483811b4a 0x339465085390bd6)) (q (w 0xf9a1c9c0ab1a62 0x2b8c68d8a63193e 0x261e23480ab0bb2 0xb3c2d881c91a59) (w 0x5463180af17b2 0x2b6469b844f1626 0x1d443768b1d07ca 0x184c4c385950bee))) (q (q (w 0x14e426683810bde 0x216456882d11b9a 0x2494652846b08d2 0x33c408782e70ef6) (w 0x34c46d28ca11a66 0x17a42f583930156 0x298c6174ad999ca 0x2b6400281cd00f2)) (q (w 0x2494652838115a2 0x33c408782e70ef6 0x339465085eb1a66 0x2b660558d311b4a) (w 0x254437189570279 0xfbc23f86f70de2 0x329456c8853019e 0x1dec3cf8861124a)))) (q (q (q (w 0x34c430a82e7021e 0xe046d28cf10156 0x17ac6998ca10bd2 0x2bf42ea46f199ca) (w 0x2d1c37285950e5e 0xc6c1e384c10882 0x185430983c50782 0x3fc22c8a22924b)) (q (w 0xdbc17882a1151e 0x270c23f8109024e 0x1ba4370859d0ca2 0x11045a3836b06e6) (w 0xb4430a8613138a 0x1542093c09901aa 0x16761778d990392 0x29ac2ec85b11a59))) (q (q (w 0x13044c583d50b3a 0x54093831b077a 0x35449280791c0a 0x369467885ef13b2) (w 0x14e42f58d330702 0x37340558d311942 0x1fc456882d10726 0x1e5c3f787db0fca)) (q (w 0x1bc43fc87e10eea 0x2752093cce50bd2 0xf1c1ea8d3b0b3a 0x1bc41c982d10bde) (w 0xe0465085390e42 0x339456880ab1a62 0x1b862148bd88b3b 0x1cbc2ce898315ca))))) (q (q (q (q (w 0x184c2ca85f70eb2 0x14e41c08da50bde 0x1fc40558d311942 0x49c3f5846b08d2) (w 0x17a42f583930de2 0x1e4531459d99ca 0x11ac2ce8ae3130e 0x2ac56881270fd6)) (q (w 0x17a426685eb0702 0x1bc43f8839319ca 0xac05980e2824f 0x85c10984510896) (w 0x366454b81c90636 0x35fc2ec84fb05de 0x2b4430a861308d2 0x1dd43f483cd0fe2))) (q (q (w 0xe060558d3119ca 0x11543978afd1afd 0x184c6e78ddd0de6 0x34cc2f480ab1a62) (w 0x2be22cecce50bd6 0xe046bf859509f6 0xf341b6859d08d2 0x1fc43ba81270fd2)) (q (w 0x34cc29c83930de2 0x17bc2f485eb1942 0x369467880ab1a62 0xb9c3bd412799ca) (w 0x2ac6988c39079a 0x14941b08bfa8703 0x2ef417d83bc8727 0x216a378c4c10b3b)))) (q (q (q (w 0x1712379c7f305ce 0x2ad4430472189fa 0x14e46504925963a 0xec24abc0ab1a62) (w 0x21824c3c6150702 0x32844fc84c705ce 0x71434086b09447 0x4cc23f81dd082e)) (q (w 0x11c17a8615026a 0x3834173886283bb 0x1d4448f84e709fa 0x37042db849b0bee) (w 0x17ac6a18a231a66 0x58c61f86f30bd2 0xb6c16c8d2d19e2 0x33942f7861305d6))) (w 0x5b44ab80ab1a62 0x2dbcad10426 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(19,125730867955240634914242567),(50,82209907568657337390530567),(75,24846642980786600741089406530492738447876611440646),(84,127242468005662085500534803),(85,1974335),(115,14362787991),(116,1026919683100868776),(122,95663820357678),(147,100063947251773),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,14905419600110310195234),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(181,107214464712872),(186,13208413748962376736809),(191,10846928735012546469894),(192,10847144907794660253702),(193,2068969203979630533421375311396870),(195,1121528810917257389),(203,819750800968704134),(204,1035929631336022183),(205,9298001287997039304750),(206,1035927981128999046),(211,7302553858654636807934968194465862),(215,8412557571359201657000),(222,569517102945257209550647640198),(226,1342097980676988938),(227,1342130966025822218),(231,102266259734699),(232,95669055742090),(233,102266125508746),(234,102266259726474),(238,258933880825669236251485454218540582362764039155851290),(240,34714767393885933500583382057903757640672481845282),(242,130870204740245898366631948),(255,15975159617400802197542),(256,132503769112745),(273,13577348635934796931113),(288,1378131176279400466),(289,1378164161628233746),(298,837769598330101906),(299,1089971177462849682),(300,1089973376486105234),(306,130870499888155476302905364),(386,14794739153262386675778),(399,1121528813870399686),(405,12027664488512367419398),(406,12027736546106405347334),(414,1040455772629418119),(416,963883583378350214),(417,1035941177416278150),(418,69521130771167260737863874),(428,1035947225669755014),(430,113643491664804369251631160),(435,2028466291749516073564784185065478),(439,68915671597550781978534031),(442,12175256455500821782538),(443,12175328513094859710474),(444,12175328519691929477130),(448,100060994592831),(449,113263389532298),(450,119860459298954),(451,119860593516682),(455,132506990280785),(457,8855486620551492485288),(471,918844286824349742),(493,1135039611141693582),(499,819735405792378943),(507,12470404365078758055954),(508,12470512451469814947858),(509,31243321877580584061201579937868077580969868541986),(516,1089990970954121427),(517,981902380739747986),(518,1089988771796639890),(519,1089990970819895442),(525,124523639479311455545344020),(540,12618090910408166268998),(542,1072092648307097530813848461337),(546,119861331779735),(565,9187568539678377894089),(570,124806650757288),(612,194621209395299),(613,1884387),(614,1982691),(617,2535581007851665260734022372622370),(642,930969599633468175430514532391),(646,13282160193960348811304),(647,13282196222757367775272),(648,13282196226605859799080),(658,1080992019110232232),(659,1117020816129196200),(660,9150666051479267508390),(674,284753715345052500267926495246),(675,2332724719933924086383570313297926),(680,623994322876126891871718162570),(681,138554573168812),(682,131957301805227),(683,138554371711148),(685,28411823044005510452027406),(694,9335151494517224775852),(700,1085497268139327673),(702,316947410474810426097557692478),(710,9187451444436852465814),(718,8486479672687237652682),(730,1135043461781430389),(731,6973689011762824716351),(732,1117027414004367540),(733,1135041812513849524),(734,1135043461982617785),(749,1121523865061097589),(774,134706416558269),(779,233105055793214),(783,1819525176280154224),(784,14351864145614343323654),(785,8486466158039661658246),(786,14499438098204019736582),(787,14647012050793696149510),(788,127242025229758921382625287),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,255045269358192319330250965014),(794,750253926954998812306019893262),(795,3547439),(796,15237533085669964701778),(797,14315123789751604543522),(798,14499591230488700059682),(801,3481873),(802,3514641),(803,3547409),(804,14647165183078376472610),(806,3449113),(807,3514649),(808,3547417),(811,3416349),(812,3514653),(813,3547421),(814,3023135),(818,10588710347877613092878),(819,157788509290558),(820,14794739135668052885538),(821,14499591248083033849922),(822,237503102304318),(823,1801510777770672240),(824,3187043),(825,1139547611231617208),(826,14462490573459618586630),(828,247603725590029681966163705866),(829,3252579),(833,3252563),(834,3383599),(836,138550143057983),(837,936862535235518598),(839,2596428235151315378489095767769102),(842,1121529912375042229),(843,3121439),(844,14020088508102268911676),(846,3547447),(849,80273610948638),(850,14647165200672710262850),(851,2028448957264014187361744988487686),(852,3318087),(853,3318091),(854,3318097),(855,14942313105852063088706),(856,15052993570294320398402),(858,3318109),(860,3187019),(862,1035908187906162790),(864,1089951383434608754),(865,111527354886069713331937294),(868,136904768684201),(869,1035945575462789254),(874,1080944184179867760),(875,3187027),(876,80273610948636),(878,1116972981198831736),(879,3383639),(880,41875732793879927379801613684080050376),(881,3449175),(883,3514711),(886,3383643),(887,2842911),(888,1035947225669820618),(889,126456051843135),(890,3514715),(892,80273610948714),(893,136355079839911),(894,1288077325875011610),(895,4949472500775224442290482588057747),(896,190773858123838),(897,3023207),(899,3449191),(900,101167352037427),(905,114363102478407),(908,2292179712603247737977171568050193),(909,3416427),(911,3481963),(912,113643749955257346237980728),(914,13318999609771288756258),(915,2596373760651725951946609912168479),(917,76171477310752275358351477),(919,3481969),(920,136904768684215),(921,279798327856941718981478326286),(923,2454451367926602397904283508342822),(924,35063091988392191936053318),(925,3449203),(926,284755831186615783449415794710),(927,12802463769505168965646),(930,1135041810835923124),(931,623996742093014362358575358152),(934,623996742093014362358575366344),(935,837771247530205330),(937,209465555796030),(938,16308879406),(943,37783101309060161110409278),(944,3383667),(945,38690238436163497690366014),(946,230906032537662),(947,9335174027911947329752),(948,20771357884727134605769876034910633998),(949,1288077325875011598),(950,38689574245281106435366974),(951,1085489020191482032),(955,6789226075725338370219),(959,2454431560583041301546289728946210),(973,80273610948632),(991,1035943925054292115),(995,316950433158366405036788400176),(1006,15975159621799385546774),(1024,783706608773414958),(1026,819735405792378934),(1028,102264380407942),(1029,11326598117525976858630),(1031,927821796849270862),(1033,963869287847886934),(1034,981864992377716826),(1036,76171477310773168896991287),(1037,69521315265630145689002178),(1039,10551947485560401289245),(1041,626472622171585122908373622984),(1043,34155069322977379661070353),(1045,1135006073687965820),(1046,9187505488733436240066),(1094,232756606401022289577106423822),(1096,9187523509179930837204),(1159,1094495120471548102),(1160,196819561537603),(1161,196819561537571),(1162,1026942225639678146),(1163,113813010628689),(1164,113813011112078),(1165,1612398074985767010),(1166,91276186993368266130579473),(1167,3383655),(1168,3383583),(1169,66526426882078),(1170,7018312950526738617964276069163037),(1171,2941215),(1172,3449209),(1173,3088753),(1174,21270102391349383588470439963623866382),(1175,13872496542763753201752),(1176,227057741840446),(1177,38690090862203211029659704),(1178,316949223900487379383126261798),(1179,36574286196931022469922886),(1180,2028448957264014187371642338213922),(1181,3481959),(1182,316947410622438425180156444710),(1183,1697913690944749606),(1184,36574286196931022201487422),(1185,15200693644017212915768),(1186,100617260548153),(1187,74962256293719262832951494),(1188,972895730972352647),(1189,1026940026280878283),(1190,68916778559838786648817806),(1191,1117027414004408500),(1192,3547423),(1193,235304079048766),(1194,2482463),(1195,100063947628607),(1196,846813858651195502013163159567),(1197,8855198355534348337206),(1198,8043712770668483002454),(1199,8523377664984039940300),(1200,936862535705477259),(1201,132506722082992),(1202,118211527385238),(1203,316946806196426614562297086022),(1204,309521583996834513706021339174),(1205,2596457950851410648778954722705456),(1206,309521583996834513706558095408),(1207,837771247731761298),(1208,1121528814205984944),(1209,1044962122311065775),(1210,963850593868234838),(1211,3121523),(1212,3481935),(1213,3514703),(1214,14631485535),(1215,8412566580757278351528),(1216,1134987379708313724),(1217,1040449725382910154),(1218,1139536064882999490),(1219,12323244739805837778958),(1220,3481903),(1221,1026937277300465858),(1222,14362984543),(1223,2810167),(1224,10588710352276196474902),(1225,2810143),(1226,232759326963731768409197854742),(1227,981899081869263046),(1228,2596448045819238029366477877346326),(1229,11474298186299254947854),(1230,8486326530506415587462),(1231,9187577559523492823249),(1232,166584602312766),(1233,38689094494803559316766734),(1234,1089973371586535523),(1235,1040432131183337622),(1236,3416445),(1237,3514655),(1238,8412539553661888675987),(1239,1135006074023149614),(1240,255042247670909128711262617617),(1241,14315123807345938333762),(1242,986407080079573139),(1243,7932924192900087103622),(1244,14430003350),(1245,12550373400),(1246,132503769120943),(1247,1139543211574493391),(1248,3383631),(1249,3416411),(1250,34760011924705551143452694),(1251,138547123134494),(1252,1040449725382910094),(1253,15975159608053543911438),(1254,1139543211708653646),(1255,1135004421198839854),(1256,15369683039),(1257,2744607),(1258,12617973809),(1259,9187528005075795230806),(1260,102810176348190),(1261,257522661258232982507863982102),(1262,26599578080276728162492430),(1263,12483674175),(1264,113261375381550),(1265,14362894431),(1266,1040432130981970062),(1267,8929260079443331440723),(1268,15503745190),(1269,1085481321395232934),(1270,136354072559711),(1271,13208413754460270542886),(1272,136353267253343),(1273,136353804124255),(1274,13245338767805148430384),(1275,63228831621150),(1276,133047819984926),(1277,932347939015483531),(1278,28411527860064937010446350),(1279,8892317050607614156998),(1280,74962293209726508034556072),(1281,134702658117778),(1282,100617059377294),(1283,4722789855321559056398),(1284,16711983288),(1285,132505715417264),(1286,3383659),(1287,309521584070648513799190675530),(1288,564559297457987292910505246854),(1289,136351858475181),(1290,8486484158686758821927),(1291,20106926480521241346459497879342301232),(1292,15200693644016407478328),(1293,138554371571884),(1294,13909421561056567590972),(1295,74962256293718160435437736),(1296,316950433453554850310979813432),(1297,1089971172294811711),(1298,2028404384168011861222355525255174),(1299,2170465435547780508135207559380998),(1300,1135043453391888414),(1301,3416435),(1302,316949224343263289145656016946),(1303,132506990542897),(1304,14020376746725965987948),(1305,1630414672786972770),(1306,3121521),(1307,936862533691826311),(1308,13651153631026661179442),(1309,837765749099577482),(1310,9297996783847455719596),(1311,76171218804135863852040361),(1312,1135039609732268201),(1313,8892357580805304344770),(1314,13208332681418425950255),(1315,103915594293390),(1316,96218677321870),(1317,8154447287659701821638),(1318,8412526040113757872262),(1319,1044962122311188519),(1320,1666447872617250931),(1321,9298086821201158496334),(1322,132505916866767),(1323,21102950099141106661004828403865681041520475996174),(1324,8412683686994054316182),(1325,118211393167510),(1326,8412683685344585539734),(1327,13577366650333239574576),(1328,125908712800351),(1329,1040449725315760270),(1330,114363102093451),(1331,8412710713540291920066),(1332,338961285071564354922259188350926911504578),(1333,102816686661805),(1334,1085485721589465289),(1335,113812943978638),(1336,74962293209726508034818248),(1337,1026940026482163906),(1338,968389382498336903),(1339,132506990534832),(1340,1121521666105114818),(1341,100615380688935),(1342,1026942225236975816),(1343,76171514204269013838266580),(1344,1026942225773822146),(1345,113643749955257344492765209),(1346,257522660594037598166517596182),(1347,75264635363109006095352008),(1348,279805884750263087619675389990),(1349,1914089222441615402),(1350,132505044336838),(1351,3122240455364105195389349438561857214248787978),(1352,1085492868750647490),(1353,9298280542513307254996),(1354,118211594076231),(1356,977398780709625990),(1357,932353984919879819),(1358,136905573990569),(1359,819684822149750799),(1360,819750793317179407),(1361,10551929457416385806361),(1362,104575551798932479471247389),(1363,37783396492988639521259576),(1364,38689094629935189986885658),(1365,2170475350252355925755882562535503),(1366,84629271881429188815798289),(1367,86441664369585258934517785),(1368,136903627784342),(1369,28412966746644430125785102),(1371,132506990739625),(1372,13356005721448725102666),(1373,1121528813870252208),(1374,104576031414278396255133725),(1375,9298244508218461757648),(1376,1040449725517127830),(1377,936862535235518631),(1378,56826413405907541311021203),(1379,1035925232752582790),(1380,228707009282110),(1381,102816686669997),(1382,2596448045819939095722619451408464),(1383,38689094494807957900247062),(1384,12215238719),(1385,13577744960948678787176),(1386,118761685926023),(1387,114363102478471),(1389,132505044336775),(1390,15975159621249294188566),(1391,69521204589670402503540930),(1392,118211594469465),(1393,75264635363109006095343816),(1394,136903963369680),(1395,8486331036855090659496),(1396,1094473127419174958),(1397,1135039612819472588),(1398,15906570445),(1399,5132066197616804090710937719816380),(1400,13208413754460270772294),(1401,119861331747017),(1402,73450729886136926427553966),(1403,13614273655877214765148),(1404,37783212016548400826384464),(1405,70126220951341723301773506),(1407,1121530463808970968),(1408,136901479940246),(1409,1080992019110232231),(1410,75264118741673954950840514),(1411,1135041812513890484),(1412,12654889789973900476430),(1413,69521167687175055829696706),(1414,114363101438023),(1415,12349472829),(1416,114363102445643),(1417,1040450275608510671),(1418,1121528814205984976),(1419,1612380482799722594),(1420,10551893428619366842385),(1421,118211594018951),(1422,12765709898993713274909),(1423,136905573990583),(1424,1022601344229814078840305811543),(1425,2535581007247497584407427622076442),(1426,119858445148206),(1427,9187573055923462799573),(1428,8966158070098450620623),(1429,1094477526137757862),(1430,104576695564619044209549341),(1431,14020088512500852293692),(1432,616559428347343398083389521968),(1433,309520072839564486373655674928),(1434,71334150475618693384847498),(1435,810743601982406702),(1436,4722789855321559089174),(1437,86441553801714655652192281),(1438,7158129430352400441490),(1439,76171514199764864455123152),(1440,828762948696940713),(1441,1094492920239800467),(1442,1040449725516931207),(1444,102816014876718),(1445,100949106390483070995275783),(1446,76171514204269013099806900),(1447,119857170538634),(1448,20771540478413699246004402463181340710),(1449,20771357884727134605630263346749161486),(1450,114852675792886373922201692),(1451,1135041812513841332),(1452,73148609120704910645952681),(1453,76171477184652579934035997),(1454,170157800514327138535910292746713447022621),(1455,1139547609419415733),(1456,2170450587824128617940058913292302),(1457,4650209049288385189583074884517069763633700946),(1458,9298249016208954138736),(1459,2454429084703073424759330862997526),(1460,12617908281),(1461,113643491664796120766554137),(1462,118761685827607),(1463,114852675792886372512473117),(1464,284758853980834210783664201807),(1465,1080982672120635598),(1466,20771479616320842147974504603294384145),(1467,8929075413172348158118),(1468,8929206035155875692742),(1469,116009685147786),(1470,616566985868164851538708725954),(1471,118761685434451),(1472,132506990485703),(1473,114852565094406983399596124),(1474,1080992019110232241),(1475,12618253041644019048530),(1476,2454451367623817491130021256298518),(1477,1040450275608019079),(1478,1089975025887764626),(1479,68916704772860842610278535),(1480,5111781311225973656446397471883467),(1481,1044962122311327951),(1482,38689094607401245508575246),(1483,136901815623856),(1484,1089990971021205705),(1485,8929264583050610270409),(1486,1135039612752527561),(1487,118761684885527),(1488,8560329705972183711912),(1489,8929061901822569136274),(1490,8523422700980246069390),(1491,75264524651118265860980930),(1492,9187505488733838868674),(1493,1121523315976560841),(1494,1040450275608289415),(1495,70126220951343373106135234),(1496,1135041812513849523),(1497,76171514204269013838307544),(1498,623997044361412295409798979800),(1499,9298280542513911234761),(1500,76171514204260216671240372),(1501,389328223416177169592833102629515731017742),(1503,1139547610493149365),(1504,10883876259756947619846),(1505,76171514204266814009647305),(1506,8412683685340961161351),(1507,38689906390261073732845630),(1508,842273746773524627),(1509,1612416766616059942),(1510,13208386729564038815814),(1511,1135041812513849533),(1512,5719067175283471933462),(1513,1121523865061089449),(1514,117109666349102),(1515,136903627743435),(1516,5111783787408652626005325860470984),(1517,122407096840658888262115334),(1518,1121515068766748853),(1519,819754099772031030),(1520,9335174029561080512725),(1521,309521584070549423607439925273),(1522,9039931532844889342146),(1523,9187564044322335940742),(1524,13651153627726985224245),(1525,8929206035155875651785),(1526,8523364151436311453843),(1527,12617969311018801094687),(1528,118210788769875),(1529,247614002861602096447494873094),(1530,968382784086392978),(1531,114363101986891),(1532,819750800968704143),(1534,1094493471136735379),(1535,1135039612819472587),(1536,8006855317922267128010),(1537,73753441132041179422449815),(1538,623997044324460250020454170818),(1539,1085495067505270953),(1540,8043748804420351656137),(1541,113812742193227),(1542,12618469214426132832278),(1543,1801469541252227090),(1544,1135039611208826985),(1545,544759813907237043329574289551),(1546,13208332681419164295238),(1547,1089990971155439762),(1548,1040450275608486035),(1549,1040449725315375251),(1550,74962256293719262833090758),(1551,100067437764751),(1552,12618090910408166268950),(1553,13651153631026661310546),(1554,8966090515553747280019),(1555,1085463729074946190),(1556,86441664500176453854478350),(1557,932356186829086859),(1558,981904030141407378),(1559,8486322025257252274310),(1560,16980033590),(1561,6862981525173181923466),(1562,139099765039242),(1563,1044962122311000233),(1564,62127843434526),(1565,8043712772873949134986),(1566,1049465169229701254),(1567,1040428282691272873),(1568,851283146125410358),(1569,1000293334364073782189368819741),(1570,1121528813870170278),(1571,10551947471814895312910),(1572,7674777890848391643270),(1573,11142585555746422120462),(1574,1896072624640639014),(1575,68916852369334729495330955),(1576,13688060625574446301264),(1577,15975632503058324643854),(1578,1103514961828012178),(1579,7969961822627082592394),(1580,9150670557827942441133),(1581,576949579437753854169768378502),(1582,8620303888645783627377463232553007),(1583,73148055835491134084399250),(1584,73148055835488931839885447),(1585,873796744135131270),(1586,8486470663288824971398),(1587,1117012562744901725),(1588,66499000698578074529382538),(1589,1040432681274695830),(1590,7158124910807975280774),(1591,7933036814229268979851),(1592,69823804979453883109982342),(1593,968391031765778567),(1594,1040455773166624934),(1595,599232499111764944048062873734),(1596,309519165923766769679486631953),(1597,2089335797133173826439968242941962),(1598,13651113095330943262802),(1599,102262165086255),(1600,343046002986612181501834276447680315646151),(1601,15369437304),(1602,1794072),(1603,12214550582),(1604,1878064824006098994),(1605,125908511481958),(1606,15436832870),(1607,8412692696942356586638),(1608,936862535705018507),(1609,132503702012077),(1610,1044962121573064870),(1611,1035930172567969831),(1612,128107534688406),(1613,136905573990589),(1614,599232499111764944048062873743),(1615,127008760782983),(1616,12214681663),(1617,981902930159935638),(1618,113261912113215),(1619,1121528813870399654),(1620,277328795044833386145847509058),(1621,1085467577835462710),(1622,76473081513329574081519810),(1623,121510666264714),(1624,1049465171377447046),(1625,114852675792886373922201660),(1626,16616688715103144019930474951534026758),(1627,85837127803408787347546131),(1628,13651113095330943262770),(1629,1121528814205796553),(1630,72544146377539579370864806),(1631,5301985295),(1632,13824811023),(1633,113261375111214),(1634,136903761969247),(1635,38689094494807406533615630),(1636,100949106390486919353589774),(1637,111225898279992691517685777),(1638,12214329391),(1639,38689094571372449563402262),(1640,9335169526511208620205),(1641,6774919088359350094984720541106190),(1642,19948973322278186973741062),(1643,8929034874177625145458),(1644,1026919682966675591),(1645,68915929865480813361356946),(1646,102266662387880),(1647,247606445894493750965576155146),(1648,227808473242741080245412249614),(1649,8412526042313250930856),(1650,12483739711),(1651,1026922981702860968),(1652,56826413423925238221193362),(1653,98967590600734),(1654,2535581007247460636867287574519822),(1655,2535600817008984079946625629782072),(1656,12214329372),(1657,12550094878),(1658,1135039612819210412),(1659,851283145722814630),(1660,170157800514327138535910292742315400511517),(1661,8523413693231168536710),(1662,101716571013289),(1663,968374537145409671),(1664,102816551747638),(1665,102816552026166),(1666,824254950485901447),(1667,1121514518809747640),(1668,14497218653),(1669,9150634525731381903510),(1670,8892375604000108069040),(1671,1044962120163614886),(1673,100949253964441708053258310),(1674,100949253964441708053258254),(1675,9187577558973266985127),(1676,1121521663957368967),(1678,8744783630964809621698),(1679,9298248997517256466510),(1680,1089939837421527146),(1681,1135040155125456912),(1682,56826413405907541311045770),(1683,963870387493060671),(1684,56826413423925238221193367),(1685,8486321992267675230262),(1686,819754099772031039),(1687,138553297944777),(1688,131953610063935),(1689,119858981978175),(1690,68727060930590),(1691,972895731106365586),(1692,1040455770549117063),(1694,96768768532615),(1695,1085466478122491934),(1696,1135044011469701289),(1697,5111783787408652626005323712725159),(1698,6862981525173181964454),(1699,102266997956777),(1700,111225898316026438285582384),(1701,139100771778736),(1702,8412670175645147922626),(1703,38689574240771459292577806),(1704,1139547607473193129),(1705,8892357585203820658882),(1706,2072606),(1707,132506722107577),(1708,73146875099735434166681735),(1709,981843547941068830),(1710,104576031423286146071388186),(1711,62569069330520607659778214),(1712,9039931532845224943810),(1713,2596457948433337635110013647847494),(1714,4908912642396202648349303235002568),(1715,131957033476281),(1716,1121523315976249510),(1717,70428415445186744212054163),(1718,16617053857904990317674203731435069449),(1719,1121499123834814637),(1720,4665501444231601647912746288169094),(1721,136901480038566),(1722,136351924822103),(1723,1117010367546597430),(1724,7969961820426247159943),(1725,1117024664621293736),(1726,131955691233486),(1728,1134975281925840971),(1729,1103483076057931942),(1730,13688060632172052971580),(1731,7896030718497972740242),(1732,7896156823686122627223),(1733,70428415467721786926940354),(1734,139100570378413),(1735,596756015381968140324941717672),(1736,96768768655499),(1737,8929061902373466046630),(1738,102816551747647),(1739,132505177284623),(1741,6899902007425272111133),(1742,819723857899806749),(1743,128104850071694),(1744,981898531710288010),(1745,73146875063692892983844927),(1746,100063947497535),(1747,12483518599),(1748,7600878243190485016591),(1749,1002761658176755697778466242579),(1750,13208386729564038815782),(1751,153825742750172195952898288667683769876514),(1752,1116996073896149165),(1753,128106460790951),(1754,9150404784419448447030),(1755,139100503318704),(1756,76472970630178407433207976),(1757,1067455378080784550),(1758,103366375415984),(1759,70428415458710739180142726),(1761,9187577552374452469943),(1762,7896035226496384778374),(1763,76171477288263418171981992),(1764,13208337187767973437478),(1765,96768767614991),(1766,136901815558313),(1767,856719191616329197656876769309),(1768,103372086765052851783401502),(1769,599232499111751435999570624679),(1770,4908912633630383511871285630451880),(1771,16175112368),(1772,9298194954321929101383),(1773,1139543212446687408),(1775,69521204589668203077222534),(1777,1094501715057696903),(1778,614091105974070521880817033383),(1779,828762947891355783),(1781,75264635363083714307678375),(1782,569518312424582741825109966982),(1783,69521130766643865874161798),(1784,75264635363083714307678358),(1785,7158129430351393734795),(1786,9298276032309361516649),(1788,114852565058373786857340957),(1789,386607293668238145668766643469147292467217),(1790,2434149150677748454006948261855266),(1791,133056478109894),(1792,1121530463808970936),(1793,25942769225118331704216396750799578304220217090054),(1794,932341339932188702),(1796,828762948898177171),(1797,9187523484988258820246),(1799,9150675058121249792105),(1800,1026919682966675598),(1801,8486529193589360418918),(1802,1116991675178483832),(1803,833266548257185912),(1804,9298122849998177460310),(1805,9298249001915302977622),(1806,13355924648408021327914),(1807,828762948696924329),(1808,8892172917825204510886),(1809,132503500611645),(1810,9298244477428377657511),(1811,8892267494516890919078),(1812,1103500670391722134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2578002,get4 s2578002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2578002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11546e882e71249 0x59c2a8831314fe 0x2e4c5ad82bd1a5a 0x6742f484cd0bde) (w 0x1b7c10982f10366 0x126c34c87510dda 0x1ec2db85eb1a66 0x339456889fb042e)) (q (w 0x2ac69881271942 0xf1c5888dce8aa3 0x359c6d9856118ae 0x1bb4397855109f6) (w 0x126c34c87510eb2 0x49c0558d310c26 0x541098ca112ae 0x16dc2f58d3305e2))) (q (q (w 0x27ec10b807b07ce 0x15466788ce515a2 0x18bc5c985010de5 0xfb463c88530d62) (w 0x34cc58e810f07de 0x17a42f584cd10c2 0x215c401884d19ca 0x1a643a886ed05ce)) (q (w 0x2ac69881271942 0x158c1a883cf09f6 0x1a643ac872f0aca 0x87465081270c26) (w 0x8bc1158d2d04b6 0x255c2a88cf10ef6 0xb9c56880ab1a62 0x16de6788ce51b36)))) (q (q (q (w 0x86c1e1803307cd 0x1a0601983c287cf 0xf9e5688e0507cd 0x260c29889f90de5) (w 0x27641b281dd0fd6 0x333430a847f0902 0x34cc2f487ef1942 0x20620eecce50bd6)) (q (w 0x9ac1f385d718de 0x77408482cf0496 0xf3c27d85e90bd6 0x15942b183c706a2) (w 0x196c3768a0d0e5e 0x1a643ae87510eb2 0x16dc3f087751b4a 0x8bc1768d2d19e2))) (q (q (w 0x154410e82ef0456 0x339456885ef0c26 0x255c09380ab1a62 0x76466a43e79942) (w 0xeb429985650042 0x2704506872f130e 0x1d443ac81130222 0x184c24d86991646)) (q (w 0x2ac6988ccd0c2a 0xdb41c08957024e 0x33c465083e7194a 0x44667285eb1a66) (w 0x4cc05e80bf1969 0xc32a4113826a 0x100c56a43ad8236 0x15463f2811087cf))))) (q (q (q (q (w 0x16de086810b0c59 0x44240cc4690bb9 0x4462a882e7109a 0x4f435880cb0c59) (w 0x20c02b80bd0182 0x254432d81350266 0xf3c1e886990eba 0x24966cd8cf08aa3)) (q (w 0x36942a8810f1b29 0x49c0558d310c2a 0x200c42687e11942 0x1e7c3bd8cf110ae) (w 0xce4429455199ca 0x2c742778ca507de 0x288c699885b06da 0x13ec2f485eb10c2))) (q (q (w 0x14c42998561098a 0x1d643768a0d0e5e 0x34c430986990ea2 0x6fc4ab81270156) (w 0x33c43f081111942 0x33c46cd855119ca 0x344089455199ca 0x1f6c3f28cf10f2e)) (q (w 0x8a46d282e70fde 0x1d6432d872f0aca 0x2ac69886130eba 0x261e2a88957024e) (w 0x2ac69889250d31 0x24966728ca1024e 0x32946788d9d03b9 0xf1c61c83d1079e)))) (q (q (q (w 0x261c32d86ed141a 0x34c4492875d0ea2 0xb9c4ab81270156 0x154417387750aa2) (w 0x1bcc2f489f883bb 0x1fac67283c71306 0x1ac420c82648de7 0x158411483550c76)) (q (w 0x4dc02c86f30aca 0x2ac698861301de 0x196c3f787db0fca 0x41c0448a5e81df) (w 0x242083cdfb026e 0x30407686b107a2 0x32940778107024a 0x18fc1b6836b00ee))) (q (q (w 0x18b43108625075a 0x34c466680d501a2 0x1f6c3f281270156 0x27413f82830fde) (w 0x191c2a882e70eea 0x1cbc3ae865b0ca2 0x1141b285310eb2 0x24943a88a0d0a66)) (q (w 0x4446508957037e 0x195423c811903ba 0x1e5c0688003075a 0x1d445068533008a) (w 0x255c0ee809d124a 0x1f940888ca1037e 0x3462a882e70fb6 0x18ec23482271661)))))) (q (q (q (q (q (w 0xa8c15582a70ff6 0x10ec54787eb0542 0x49c0558d310c2a 0x1fbc3ed87e512ae) (w 0x1dd4373864f01a2 0x380a076c55105ce 0x3be15182a701f6 0x18ec65a822703c9)) (q (w 0x224043856481f7 0x193c30980ff026e 0x8a407d40878cb2 0x49405f80f9011e) (w 0x11ec07680ef010e 0x196432280d10fde 0x1dd43ac872f0eba 0xdb403b836b0c42))) (q (q (w 0x1a643a88a0d0a66 0x6fc0558d31024e 0x18fc0888ca112ae 0x33343ed87e50c4a) (w 0x158a03bc55105ce 0x30411486b10a16 0xdac03b81330226 0x1cbc32c87ef0c26)) (q (w 0x1d4450685330eb2 0x2ac69881270d32 0x4446508957037e 0x1f943ed862d0eea) (w 0x297a03bc55105ce 0x16c11483750702 0x1dc1d681350226 0x1f6c3f2862d0d7e)))) (q (q (q (w 0x1d6439786590fde 0x1a643a88a0d0a66 0x6fc0558d31024e 0x1dd40888ca112ae) (w 0x365203bc55105ce 0x49c32c8077196e 0x15c09a407799ca 0x9f454740ed808a)) (q (w 0x1abc1a68355004e 0x22c04081570ac2 0x1cbc4d486130452 0x22e02d80350eb2) (w 0x18bc18d8173004d 0x20c65286b1077a 0x297c1e38c3907a2 0x16c06080bf0116))) (q (q (w 0x1f9409a813318f2 0x193c06887ef0fb6 0xd943ac872f1352 0x14cc0768077006a) (w 0x34c434c8751141a 0x32844ab81bf0156 0x1dd409386590222 0x1ac2013c55105ce)) (q (w 0x34c41e886f308ae 0x20e3f787e50156 0xd546fe84e10c51 0x20c2b285610102) (w 0x194c08d836d194a 0x9f415386490c5e 0x21c08082a30556 0x184c092805900b6))))) (q (q (q (q (w 0x1f6c65080ab1a62 0xd9432782e70fde 0xd4000865901da 0x1fcc53187ea8103) (w 0x13fc1a68061087e 0xf442b0809106aa 0xdb41b58ca50d5e 0x19240ab86530236)) (q (w 0x18543098229044e 0x1f6c3f280ab1a62 0xd9437386450fde 0x1841e08ca48107) (w 0x297c04783c71872 0x4dc06080bf0106 0x401a80270102 0xb9c3ba80ed00ee))) (q (q (w 0x196432280d10aa2 0x14c43ac872f0eae 0x1d44506853306ca 0x2ac69881270d32) (w 0x4446508957037e 0x33c46728d9b19e2 0x1d6c6cd86988003 0x2ac6988cf10002)) (q (w 0x1e5c6728ca1024e 0x297a000c55105ce 0x1de34c8027946a 0x1fda040c72f14bd) (w 0xbc14d40839a6a 0xa6a043c2511656 0x22e017818b035e 0x33ac0d782b50531)))) (q (q (q (w 0x133427c40918fe2 0x1fd41b68cf281a3 0x1f8c30a8cc10762 0x30e43fb40ed8746) (w 0x2bc16740ef8156 0x2b1421380c281f3 0x1f8c67582d904ee 0x41e23480e481f7)) (q (w 0x35bc0f382cf015e 0x1f8c14d80fb05b6 0x6542eb81b5163e 0x3b207dc0ab1a2e) (w 0x130434587e901de 0x8742b187291382 0x65407d81af1ade 0x1fc468b84ed036a))) (q (q (w 0x2ac3fb87e30c26 0x1f7c2eb84fb163e 0x3be2f287fc81db 0xc407dc44701c9) (w 0x2ac29284cd09f2 0x1f8c1278b2b0372 0xa642ec8363053a 0x1f8c16d82b905e2)) (q (w 0x160420981e08223 0x1ca43a885c30b8a 0x1c7450689290e76 0x1f944fc84fd0a62) (w 0x14e430987ef0fb6 0x1f8a089c7f90fea 0x179451441198bd2 0x4963098a2c8237))))))) (q (q (q (q (q (q (w 0x26a45c1849b0f79 0x49e05587f70e86 0x113c05b8b73081d 0x14a41478293059e) (w 0x13f43f587f31726 0x171422a845b09f6 0x28a43f681270b8e 0x17ac3fa84cd0ffa)) (q (w 0x184c2f487f90bca 0x2ac3fb87970542 0x33ac16d82b90ff6 0x1fa209bc7e30566) (w 0x1dd419c82250e32 0x116c27d84ef0fd6 0x44c2e385c50fe6 0x1fb42cb8539024e))) (q (q (w 0x17ac26687fd0ff2 0x1f8c30985e50bd2 0x2ac3fb87970542 0x1f7c3fa81bf0ff6) (w 0x33ac15c81370392 0x44a093c7e30566 0x116c61041139452 0x49e15b8126826f)) (q (w 0x49c0b9c00101dd 0x5cc3f141278fc6 0x2c00886a282e7 0x7860158de683bb) (w 0x2c1a0f2c333077d 0x39414d8e0b04a2 0x16ea132c4690bae 0x99213ec251048a)))) (q (q (q (w 0x1f8c09381731aaa 0x594045829884cb 0x175c2128b0704fa 0x1f8c3f88265010e) (w 0x9966aa8173024e 0x9fe0ca80ab1a2d 0x33ac0dc8b7705e1 0xa6412280870222)) (q (w 0x5cc09385cd04fe 0xa72043c2650fc6 0x21c0b98127020e 0x1fdc69a80ec8223) (w 0x1ff40b9812717ce 0x44404385cd1aaa 0x15342ba40ed84ca 0x34fc53c846d1522))) (q (q (w 0x1fc414d8245035e 0x7740b981270fc6 0x6d40768deb020e 0x9942e680870222) (w 0x2e5a043c173024e 0x6e459580ed96ee 0x49c3f18161036a 0x44604381730e62)) (q (w 0x1ef42b1849b15ed 0x1fd43f6853903bb 0x244565821d0bd6 0x1ff409387e30c26) (w 0x165405587f71aaa 0x5cc39884fb163e 0x1612048c111010e 0x1ca43f5876113b2))))) (q (q (q (q (w 0x158c11d8295089a 0x874167842109da 0x2b2c16d85bb1a86 0x1f8c30987f102ca) (w 0x2ac3fb8d55024e 0x1cc427d8b1f0b2a 0x9963fc808702e6 0x33ac0d782d9059d)) (q (w 0x5cc3f187f104ca 0x8740ee41118222 0x14e408882c905e2 0x17a42f587f50fda) (w 0x1ff409387e30c26 0x165405587f71aaa 0x5cc39884fb163e 0x33aa043c091010e))) (q (q (w 0xb6c16c8d43031a 0x49c3f187f10156 0x17a4167809182e6 0x93c14c829b015e) (w 0x49c3f18d55010e 0x2bc14d408782e6 0x285a088c24f059e 0x13f45a841dd8a72)) (q (w 0x33ac0c687f304cb 0x2ac16d82d90fee 0x5b416881730fc6 0x165c132427f8b2e) (w 0x1ff413f87f884cb 0x17a416282990fea 0x5cc09387e30bca 0x1fda141c0870ff6)))) (q (q (q (w 0x21c3fd84fd0156 0x87439485628703 0x14e427382f1123e 0x1fd44fc87fd02da) (w 0x49c30985e50532 0x1f8c0b982830bd2 0x14e44ea8a16875b 0x49c2f287f50ffa)) (q (w 0x17a43fc80870ff6 0xeb411d87e30506 0xe061c080ab0fee 0x19d21d6c2250ee9) (w 0x248c59044198c7a 0xf343f48b930fd6 0x158c2b284fb078e 0x2e0c3a887590e5e))) (q (q (w 0x8743de87750936 0x1fec093861305e2 0xe043f987f9010e 0x1fb414185e9099a) (w 0x17943fe85390bd6 0x2ac3fb87f50fc6 0xe061f78aaa8507 0x17a43fc811b0505)) (q (w 0x33d2043c7e3010e 0x37c14d411b9b8e 0x109e0c882988507 0x2463f182dd0121) (w 0xbc40f3820903a1 0x21c0938091089b 0x49c22640918232 0x9fc3fa444d810e)))))) (q (q (q (q (q (w 0x1fec22682dd0ffa 0x4643fc87e30122 0x2460b981270532 0x172c2cd80f1012d) (w 0x1cb432389290b86 0x24204bc5670e6a 0x24604387e30596 0x13602680550781)) (q (w 0xa6c14e818d035d 0x1fcc08987fc84ff 0x49c0d8818d1a96 0x2ac3fb81bf02e6) (w 0x1fe42df80870fc6 0xb2c3f141138232 0x8e4178444d810e 0x113414c82c70226))) (q (q (w 0x7340558173024e 0x1f8c04380910396 0x2e5c0d882388227 0x49c16582c70532) (w 0x2440e581cd0156 0x1fec0b987e3010e 0x1d4c59740878226 0x13f427340918c32)) (q (w 0x8dc53b411393f2 0x11365a68730824f 0x165458f44798a3e 0x13861178c3e88f7) (w 0x1fa2285c11d1679 0xc8c1fd45518646 0x175c58385dc87f7 0x192615f851b0c7f)))) (q (q (q (w 0xed2327cd850b05 0xef2329c95312f6 0x1e8232ac44b090a 0x196e3db86598bd2) (w 0x1ebc00780130f35 0x1be233ac7af0012 0x237c009800f0012 0x4c00481508de7)) (q (w 0x3c004880e8e33 0x21423a9c8ad0026 0xbc23adc8af02f2 0x15ac2eb4925846e) (w 0x183c25e85d892af 0x2e824abc2f112ae 0x179440449878a26 0x16bc009800f0012))) (q (q (w 0x8d4492895709ba 0xb7466e492585e2 0x24944abc2df05c2 0x147c30285d693ab) (w 0x175a492c9d5124a 0x131c46745a58b4a 0x27ee172884a93ab 0x203a511c2eb1249)) (q (w 0x205426389750702 0x1b042258a8d0d7a 0x4400a82fd112a 0x124400582ff05f6) (w 0x174c2f1860f15de 0x13642e7851d0a26 0x15ca1c0c5e109f6 0x288c1c086c185de))))) (q (q (q (q (w 0x182c6a94381924a 0x152453c85d50b5a 0xe042a5816b09b6 0x182e49282bd057e) (w 0x173c28e82eb15dd 0x15240b58a790c16 0xaf41c084db0a96 0x33721c0c925057e)) (q (w 0x179443945cf8bca 0x24966c888088c17 0x1ea20eac1d51669 0x2a124bac0db019a) (w 0x27ec4258a2382f2 0x28b61598cdc93f7 0x28d6002800b1af1 0x1401581d3042d))) (q (q (w 0x12c425987e8950b 0x2a5c689886a952f 0x1a425c83b29557 0x2aac3c287ed1152) (w 0x214455787e89557 0x2a5c241836d0f4e 0x2b4608787c4956b 0x270c4378ab50fc6)) (q (w 0x2aac36686c512a2 0x10ac1f28aab90ee 0xbec160831904de 0x13c427781b30636) (w 0x2a140ce4ab5899a 0xa2a0ccc1b30332 0x6ce42587e31336 0x1e843f180cf10d9)))) (q (q (q (w 0x1e7c06788529337 0xc6c5554ad992ea 0x266c227845107ca 0x21bc54b81b3018a) (w 0x2aae06687b08367 0x2bbe3f1884b02f2 0x325c42e8d1510a1 0x2bbc0a1866312f2)) (q (w 0x21bc54b81b30fc6 0x6646dd8cc31b2e 0xf1c26d82a1156a 0x28b20ccc3e107ba) (w 0x13040558199056e 0x152430082ef0aee 0x17941c086c10a96 0x5a0ccc5e10bc6))) (q (q (w 0x181c36041b3801e 0x2435e41998332 0x180646e800f0026 0x1b060cc8ddb05e1) (w 0x335a516c4b31aa9 0x5e44fe4ab58026 0x21d43f180cd00ce 0x20bc577c7a10efa)) (q (w 0x1794360821d0466 0x2e844378a2d1096 0x178426685e30bca 0x28b63608233046e) (w 0xfd40bd8171144d 0x26242c382050406 0x311c32f86631456 0x1f14263825b00ce)))))))) (q (q (q (q (q (q (q (w 0x1df443a8cdd0fc6 0x21dc43d887110ce 0x8742f08ae70476 0x8dc119882f046a) (w 0x5c62f281990d82 0x1f140338665188d 0x13c40b6877d0fc6 0x8742f084cd02e2)) (q (w 0x17943608233105e 0x19c22d854482e3 0x2ac0b8886e8333 0x5c651685e30bca) (w 0x23da0ffc1ff0cd9 0x2232332c86302f2 0x36c14546c18972 0x28b628d86c8911b))) (q (q (w 0x50a57bc07513f9 0x1bbc58e4afd80ea 0x2c8617480869623 0x137626e84d90ba9) (w 0xec4191836d11e1 0x2c42274b238766 0x186c1e687c6965f 0x2cd600d8a249663)) (q (w 0x502325c9210c95 0x19c3f54b4780ce 0xcf60c9833c96a3 0x2d6e2788d9f0a51) (w 0x2fda5dece1b0b89 0x1c7c2984bf780c2 0x31be03c821697f7 0x2dea63cc07b1475)))) (q (q (q (w 0xdfc1e04b7b86fe 0x32860c48d68992f 0x33d2652c0c5140d 0x204a65bc97103d6) (w 0x24a666c231045a 0x351461f4cd7996a 0xf7455d4cf18312 0x344615e85d899e7)) (q (w 0x3643104d158b52 0x34b62f3897c9a37 0x34c613482671379 0x2c64699c6ef1579) (w 0x34ee0158c3c9a6b 0x85a69fc98b0985 0x14746864d4580c2 0x35a63338b189acf))) (q (q (w 0x1442688c5af1a21 0x35e627384eb069a 0xc626bfcbb50985 0x36162ba8a0b073e) (w 0x346a6cac5390ac5 0x1b43154d1b81ae 0x2b643f54d9980e2 0x108e2118d849b37)) (q (w 0x15da6c2c4550985 0x25541014d9d87ba 0x15dc2a68ba69b4b 0x34f46314ba78aea) (w 0x64463582991b22 0x345c1358d429b83 0x373e26385869b8f 0x2e12619cd911865))))) (q (q (q (q (w 0x2e1633985a506c6 0x16bc29283630bb1 0x1c5c6bc4dd1977e 0x9a413682989bb7) (w 0x378601c80949bbb 0x14ca6f3c1851b25 0x8cc5734bf797ee 0x28e26f4c2b90a26)) (q (w 0x202c1214df787de 0x50c4aa82069017 0xc8c49e88fe92ab 0x2f7c28f885e9bf7) (w 0xbcc17b84409bfb 0x52c051880a9c07 0x381e03c8a489017 0x25c2706c3231489))) (q (q (w 0x86a715c1f103da 0x43c3b94e2d80f6 0x5cc17388649c5f 0x147c0d740018002) (w 0xfbc58e4173830e 0x38ce0388bda9c63 0x176271ac42904f9 0x36a43f04e378c1a)) (q (w 0x2b6406a87969b53 0x3c38c4e39885a 0x16dc358471982d6 0x4c00781229c77) (w 0x38fe0bc89a29c7b 0x81255ac8e71569 0x53c14c4e418502 0x24246fd88f69c87)))) (q (q (q (w 0x1f4c08788d29bf7 0x391e6998c469c8b 0x311a629cc530539 0x3146294e4992a2) (w 0x364a629ca070cda 0x13442e14e4b831a 0x144c2ee4e4d89aa 0x22ec06d88549c9f)) (q (w 0x394e08a86a69ca3 0x13ba72ac9ab188d 0x2b9a180c30105f6 0x1c0914e57835e) (w 0x4c0d94e59800a 0x16b42ec41b38012 0x39760da8d929cb7 0x1762721c1531c85))) (q (q (w 0x5e43f94e5f84fa 0x12042a3847e9cc3 0x37260bc8dc88a8f 0x398e00880150d79) (w 0x399645885391165 0x3c00480130db1 0x2400986d48db3 0x225c49c4e67801e)) (q (w 0x33d249cc81d11c2 0x175a734c57303e2 0x7c42b94e6b8b52 0x45c1b984829cdb) (w 0x39c60f387189cdf 0x36b26fdcdfb116d 0x392437b4e7382f2 0x39d603a8c469c93)))))) (q (q (q (q (q (w 0x39de47d838111fd 0x209e1b6810f104d 0x21d443c872110f9 0xeb61d687f69cf3) (w 0x18dc4a882050282 0x39f6623886e9cf7 0x8e273fce491659 0x1ff2740c16102ca)) (q (w 0x31fc43c4e8394be 0x22cc112878098ff 0x39f673e87c48f03 0x1e0a742c6d707f1) (w 0x8d41784e8780d6 0x3c00488149d13 0x238c7334e8b8026 0x14240a381829ccf))) (q (q (w 0x60e1128567040a 0x2eea745c8cd1d15 0x2d7a5ddc9510c8e 0x1e1c0d94e8d856a) (w 0x3a3e033877c8367 0x3a4606780670285 0x50455180670ee1 0x1e0c5a387ea9d27)) (q (w 0x6e4595844c968f 0x3a5615b81610362 0x39d63ec8e751171 0x1eec4658b3b0fb1) (w 0x22a403587849d2f 0x3a6e73288b89d33 0x364a74ecaa71569 0x3a641d84e9f9bba)))) (q (q (q (w 0x17ea74cc4811152 0x3a8646588c91c36 0x2562751cc8301d1 0x25663b28a070dc6) (w 0x113a752c32313b9 0xcc6324ea7884a 0x3072754c29d08a6 0x2c4c06f8c4f02aa)) (q (w 0x313e5a28ac10672 0x39b611a8e6d05e1 0x3aae149844909f1 0x50a756cc7f0409) (w 0xe642ba4eaf9d1e 0x281a758c95f1306 0x30742284eb380c2 0x3ade2c789469d6b))) (q (q (w 0x2b0419c8c8b1946 0x3840aa4ca389be 0x19c5034eb981be 0x3a7470a4ebb8f06) (w 0x199c7574e9d9056 0xae4705844c8ccf 0x268e10e89a29d7b 0x3afe4838aa71205)) (q (w 0x3b0645a8aa71171 0x3ad619c8c8b1d69 0x2c4c5cd8b7b1305 0x2e4c60e89471af6) (w 0x14a426f83391916 0x2e6e26f8eb496f7 0x2e8c64e868118ed 0x2e8c0198c768d03))))) (q (q (q (q (w 0x113c3dfc4510f7e 0x32760b08e4a983b 0xae450481871cad 0x395e76088b69c97) (w 0x2ee275acebf1209 0x1134292830f06c6 0x2ee615c8ae7048a 0x6bc395894111b9)) (q (w 0x3afe1228e671c2a 0x584760c18d16ed 0x3b0e15b823705e2 0x11e615b816108f1) (w 0x2de2762c2c505e1 0x3b1e19c8b130842 0x3a22764c33908a1 0x244ce4e8985c2))) (q (q (w 0x245084ecb81d2 0x2862508c00f02d6 0x3b3627d8a199262 0xa6457381b105e1) (w 0x3b4617e894c9d9f 0x16e2769c33914c6 0x33d22dcc94f1c52 0x57c11b8e298a2e)) (q (w 0x3b5e5618c749dab 0x392a627c403189d 0x111c54c4ed988f2 0x162c2eb4a998062) (w 0x3b760f782389db7 0x3082768ced10789 0x43c4374edf8dce 0x144c3984ee18f8a)))) (q (q (q (w 0x3a0413a8b969dc7 0x6e41718b969dcb 0x350c6c94ee782be 0x374c6c94ee99412) (w 0x14e46a44dd395ce 0x3bae3c9878b0f1a 0x240c47d8b651971 0x348629c8d209ddb)) (q (w 0x23d447885971965 0x21ba777c8f311f2 0x19c6294ef18bc6 0x6340dc84f09de7) (w 0x1b663e686d89deb 0x390a51fc15f147d 0x175a77bc2fd06fe 0x2ba277cc44d1dca))) (q (q (w 0x9e471c4ae99642 0x224626e88909c73 0x384a5cec3111739 0x12d46644e1391ba) (w 0x344e2588d129993 0x206a737c4b31cdd 0xad4705481b8612 0x2b160588ac49c17)) (q (w 0x1922557c2e7155d 0x12e457b464982c2 0x37a628f8de895ef 0x5ca6a4c61d1a91) (w 0xe0423c417389b2 0x28066eb8a0088f3 0x66a5e1c3111785 0x1c6d1419b9642))))))) (q (q (q (q (q (q (w 0x2dce20e8b729b47 0x337a33cc1490cf1 0x12dc5594cdf8292 0x359e1878d669567) (w 0x15b271fc2e51c7d 0xb94511456d82ca 0x2c8e2578b229447 0x333a5d3c167174d)) (q (w 0xae42264ccf8972 0x350e5048d42889b 0x371a329c4b10ca5 0x12e46b44dc79412) (w 0x39ee5908e7a9ad3 0x3572446c2e71119 0xd7c5e14d5d8962 0x2f0e05c8d6a86bf))) (q (q (w 0x359a6b5cda313bd 0x12bc39e4d67860e 0x1cf630d87c6895f 0x333a211cdd70845) (w 0x12c42a347c785d2 0xfee25a83fa8963 0x23ca04bc61d012d 0x3b225ac9051dda)) (q (w 0x2ee40b08e95036a 0x2d9454140ed9df2 0x151e3da8905118a 0x317e58d802d18bd) (w 0x15d2667c1eb0e31 0x3a046de4da38a96 0xadc72e4e9585be 0x5c472ecd0b02c2)))) (q (q (q (w 0xabc5ba4eed8bca 0x158c2b385a30b42 0x2d8a5bac5c30b96 0x50a5b1c9c31456) (w 0x90406286931b32 0xfcc11d825d0536 0x254413c8bc70b06 0xa843b2873b0cda)) (q (w 0x906169824087e7 0x165c0338b950f75 0x3bee5908a291a46 0x1ed43c68e910fed) (w 0x12745ae4e919642 0x2e0c15685f9093e 0x1e5c3fe87bd0a72 0x2d763ed87e50fea))) (q (q (w 0x1e545cac0671729 0x4b42fc4efd8ee6 0x1eca096c5391706 0x236277fc78b172a) (w 0x4b443f8f018bd6 0x3a4c77e810f1dfe 0x6b4748850716ba 0x393477d89330b86)) (q (w 0x19b43a0875112a2 0x1ec25aecb211262 0x1eda781c789172a 0x3c163fc878f172a) (w 0x23a5aecb2116ba 0x31c15682af196a 0x2a9c32080f10196 0x19c11289311d76))))) (q (q (q (q (w 0x1fac4638783118a 0x204445e88850f96 0x2c845ae87a91196 0x1ee45ca88c896bb) (w 0x2c845cac7fb0f22 0x35d25aecb5d1e0f 0x311c784c7ab0bd6 0x1dc4033866d12a2)) (q (w 0x2c8422d87950f2e 0xf3c71d8b469e17 0x3aec5dd89510196 0x117c03382250cda) (w 0x1fac3c188c508ba 0x204445e88850f96 0x3c1c5ae8f0b0f52 0x27643f14b5d9642))) (q (q (w 0x2c843f989f9178e 0x3240698a269777 0x33d421f821d03fe 0x13bc736816d0636) (w 0x13343fa8bbb09e2 0xa8472687650dc6 0x1d042e181ad09f6 0x24cc15687e51262)) (q (w 0xfca064c7971642 0x2f1c2c182f70296 0x812069c7650e76 0x33d421f821d0272) (w 0x13bc736816d0636 0x3bfc2638f0309e2 0x1b8c30b8989099a 0x19b44a88e930eca)))) (q (q (q (w 0x13ec06482a101a6 0x3bec3a089330b86 0x3c145ae8b211262 0x2c7478440c99642) (w 0x281c4a984330dea 0x1eec22d877100ce 0x32422d87950f2e 0x43451240c99642)) (q (w 0x32d40478b47043e 0x31c07886451356 0x254c15682af0196 0x20445908aa7140e) (w 0x1e0c0338885117a 0x90475040d38fd6 0x1a4c1fb849f0b0a 0x16dc31586db0d62))) (q (q (w 0x117c5a38c47021a 0x26ac3a8873b08ba 0x1d9406980cb018e 0x19c50389531262) (w 0x1f2c3f588c70f06 0x204445e88851c36 0x9e406487a91196 0x3265908b951642)) (q (w 0x1df2069c5510fe5 0x26ac0a180670bd2 0x17a44cd40f192a6 0x3c608c8b2101e2) (w 0x9066aa80c98192 0x199a064c5e50191 0x2c8406483f39336 0x2c841f940c98482)))))) (q (q (q (q (q (w 0x14c40fd84e68483 0x3b6407641fb898e 0x3b606482b903ea 0x3b4120c2410fc5) (w 0x1fdc27d8d9481db 0xae40fa8ef9075a 0x11545c343f38ffa 0x61c771827f13b2)) (q (w 0xae450487f507e6 0x254c37386170e5e 0x17ac3c243f39642 0x13ec6ca82250867) (w 0xae40fa8ef91d22 0xbc4ac83408aa3 0x13c422a84c1018a 0x144c771827f063e))) (q (q (w 0x3c042a88b9d030e 0x3bf477f8e93021e 0x254c39789ab07e6 0xae450484cd0c2e) (w 0x9040768b210192 0x3b62f588ba8193 0x254c4d5886d188e 0x1f2c3f5878300ce)) (q (w 0x9042f28b210192 0x7ec49840c981e2 0x3524394891f141a 0x9c5c140f18a72) (w 0x7ee6ba886c804f 0x3522120c49b0121 0x126c3e243f38e5e 0x13c247455190de)))) (q (q (q (w 0x28645538df48c8b 0x1ff474b88d88d27 0x20460338c468db7 0x1ff43c988d90fb2) (w 0x20443ea49599642 0x2c843fc878f11aa 0x19d422d8812944b 0xb6470a4b479d3a)) (q (w 0x2d1c70a4b5d85b6 0x11325a3c2a10566 0x233a5c3c1610372 0x2e5621f8c210646) (w 0x13da5ddc5391a91 0x116c50c84fb181a 0x3322606c7650dc6 0x380c4424d95879a))) (q (q (w 0x230c22d87b29c07 0xc427a883e9c77 0x93c11d80e5142e 0x165c29c8299053a) (w 0x3d441788471082 0x6c40dc88451086 0x58410e822f135e 0x2dda27ac4cd056e)) (q (w 0x1c2432749af830a 0x165c29c84c702da 0x212441f864f84ca 0x210c07a88471082) (w 0x7840724709908a 0xa7416180b10422 0xb8c38481850532 0xbc4168815f02c2))))) (q (q (q (q (w 0x3b0415b80c909ea 0x58406484f505e2 0x24ac49744f5856e 0x2874497492b9a92) (w 0x2c260878b08943b 0x44414c8d870535 0x77446e47778eee 0x16d447788e711c6)) (q (w 0x24aa0eec23b035e 0x1dda6c3c5390b2e 0x77446f4e4d9d7e 0x17ac43e41dd835e) (w 0x1d2410e83f29d23 0x14e422d892f05e2 0x20fc3ce85970336 0x211c4208849106e))) (q (q (w 0xfce422884301ea 0x1dda001c003181d 0xbc4535821d03ba 0x303e06483f30336) (w 0x6bc25a8bbb11b9 0x8743bb86db0476 0xbbc7268e3b0bd6 0x28ac49887290456)) (q (w 0x1b6e4a989ab1592 0x1a4e50c86931c1d 0x38ee460845b0f61 0x116c3db85970f75) (w 0x38ec27e85c51c36 0xa842a3c5470d26 0x24c43a086db05e2 0x3241f984f5181e)))) (q (q (q (w 0x29ac0d787768db7 0x35123bbc8eb05e2 0x66c5a38a070392 0x1fec067877705de) (w 0xfcc36d88c90f72 0x361a1f9c4f50192 0x21ec43c887508b6 0x21dc3d0886d10fe)) (q (w 0x1cbc56983bc8db7 0x21ac1b287490636 0x2e24507892f1332 0x35d429c859709fa) (w 0x21ec43c88751336 0x1dde43b886d10fe 0x1ddc49887410a8d 0x1b6c10e82f10542))) (q (q (w 0x2d221f9c3f310fa 0x211442487c117c6 0x1e74423882f0fbe 0xfcc2668a1f106e) (w 0x2dda1f9c4f50192 0x18022a3c1911bba 0x17e43ab8929125e 0x399c33a853908b6)) (q (w 0x1bcc409872b1056 0x1b6e16882d905b6 0x14e46ba85971439 0x21fc43d887910ea) (w 0xb4436d887710da 0x1b6c5ae887c8db7 0xb6416d8b368db7 0x27a46e04777905e))))))))) (q (q (q (q (q (q (q (q (w 0x1b6c3bb89998322 0x13d41f982eb05da 0x376449e43f38192 0x232227ac90111f2) (w 0x46c50046db9bf6 0x2a3437d85768237 0x12c03f838507ba 0xa3c2f5854d059e)) (q (w 0x84c10b8de5031e 0x26f46de8ce30392 0x28761198dd70402 0x1fc54683dd0e8d) (w 0xb0c14b8d3d037a 0x33d41098d910a42 0x25fc2a38185140a 0x375c50e82eb05b6))) (q (q (w 0x133464f41bd8466 0x27ac0f5807f18b2 0x148610982191b22 0x282c54684891aa5) (w 0x1d3437d8307061e 0x2b4e6eb83dd0aee 0x23d259bcecd0aed 0x208444d88c707f6)) (q (w 0x2a9c72b86e312f2 0x2a4420887650c2e 0xfee6eb8b37078e 0x13d648584f51195) (w 0x13d436d81fb07f5 0x11cc569807f0022 0x7ac2a682170bda 0x5b46f2818f0322)))) (q (q (q (w 0x36f41508ce30a42 0x8cc6eb8201137a 0x32405580f5037a 0x1a44ee43fb87e6) (w 0x1e4c3dd88b91bb2 0x46a27ac8cb0ffa 0x14865208a0103e2 0x6f41fd82eb0a8e)) (q (w 0xfcc05580f50466 0x1a4c75a41bd8192 0xfee27e887887e7 0x188c1e185ab1a99) (w 0xc6c26585931b42 0x179c00680b310d6 0x63c0728b6713b6 0xa6414d816d041a))) (q (q (w 0x266c6ba824909fa 0x21a466e88750f42 0x151e439886d10f2 0x1d041fd81fb0b85) (w 0x132c2c989310b2a 0xa6c0c780e50166 0x151c66e82490532 0x8bc177887d10ea)) (q (w 0x6f42f4882f0456 0x164414c43fb8192 0x8bc1fd8a1f0322 0x6f42f4882f05de) (w 0x2342b043fb8192 0x21dc082896d0a72 0x1d2c3a486510e5e 0x1df46ba84fd0b96))))) (q (q (q (q (w 0x21e443a87a11336 0x151e43e886d10fe 0xfec2f482f10542 0x18461445ab837a) (w 0x24842f38a4710de 0xf3c2d086b08d27 0x1d042b0892f07a2 0x75c31786930e52)) (q (w 0x14e4403886710e2 0x164a349c4fd10ee 0x9246ee829b1b12 0xabc34982e304ea) (w 0x266c2a3877d055a 0x1e840fd87c5010e 0x21f443f887910ea 0x3242f4882f0996))) (q (q (w 0xab62d582eb037a 0x50a2a3c3d10d5d 0x1f8c3af8b75010a 0x1e8443b877d1336) (w 0x26ac49887410e52 0x13f4489891112a6 0x21f40fd87650e0e 0xab443a887910fe)) (q (w 0x2cd2042c1bd0bd2 0x2a0c21f811704c6 0x4f4081810516d6 0x254432889290dc6) (w 0x14e429887230e3a 0x1e840fd887710de 0x21e44388867100e 0x21c43e886d10fe)))) (q (q (q (w 0x1fec606879684c7 0x2641318a070fd6 0xa7c0628d3d01ca 0x75c50f84c50b22) (w 0x6fc0e982a1056e 0x84c6c880611b82 0x6442f3821913d2 0x17a441783fb010a)) (q (w 0x26f2042c1bd0192 0x10ea131c2330a42 0x164c1f2886d1336 0x1d9437189330b2a) (w 0x132c055887d03f6 0xadc5008dbb051e 0xab611982630542 0x46c1fdc1b51865))) (q (q (w 0xab4417452199ea 0x6f404280c90bd2 0x34f46f1829e855b 0x16ae11981910432) (w 0x74c2d589eb00fd 0x6441098d910432 0xab42f4882f0466 0x2160de80850192)) (q (w 0x6f62f48263105d 0xab662980670f15 0x2c843c88ef30ff5 0x1fdc779878c8d27) (w 0x3bcc3f946db9642 0x1fd238ecb210f12 0x3bcc3fc87fd01e2 0x1b6c38e84fd1dd6)))))) (q (q (q (q (q (w 0x2c8449887290d26 0x1a4e58b829881e3 0x1b6e394823b123e 0x131c29c8563142e) (w 0x211442084fd0b2e 0x3d44238849107e 0x87417780f11086 0x348c659878a8e47)) (q (w 0xa6a41fc2250f26 0x1e3411d8067194a 0x3c41d6883f096a 0x2b2451589310ea2) (w 0x8943c8483f9642 0xbc4168883f120a 0x4b40a040f181e2 0x1e243e787f300ce))) (q (q (w 0x383c27e85c111e2 0x158c69085c48b83 0x1d443a087290b82 0x17064a989ab1262) (w 0x20fe273802517e5 0x159c66583cf15e2 0x1e4c263845f08ba 0x240447c87bb1bea)) (q (w 0x1ca42e0890b11da 0x11763b287071262 0x19c5e38b9f140d 0x23cc3fb878d098e) (w 0x17064818b6511f6 0x8943c48d230e41 0x1d0422a85c108ba 0x10b40cd893107e6)))) (q (q (q (w 0x1afc1ba445d8542 0xf3c0e1817b0b6e 0x8140a08c471572 0x26244d5873d0406) (w 0x89459880670e36 0x1e44564861712a6 0x131c3eb819b0ff6 0x243448288f711fe)) (q (w 0x11744848825113e 0x1176391808501e2 0x66c2dbcb0f0e11 0x1176391845d01ea) (w 0x2542e280fd0b85 0x1cd439686471252 0x1a42e0c3cd1996 0x11762f4845c8d7f))) (q (q (w 0x9a384c06919d9 0x23d44ae87cf0936 0x27ba488c31b12d2 0x244447884fd13ea) (w 0xf041e283c70636 0x1e3c03488b49223 0x247c09e84e7098e 0x352439a872912a2)) (q (w 0x1c24467491389fa 0x14e448988af0f12 0x165c27e86be9227 0x23c43d988b10f16) (w 0x1afe488891311fa 0x332c2b389171171 0x131c273891f0e52 0x240447c8df50f26))))) (q (q (q (q (w 0xa35fc6bf1216 0x4f425a80a700c6 0x1c144a88a2b16c6 0x225c40e89030e1a) (w 0x2d4a488c8fb120e 0xc6c1e288b300d2 0x96c24d891109d6 0x1e3473388d3098e)) (q (w 0x2d9447d88f30fa6 0x14c35f8903120e 0xb3c08481230076 0x3140b6820d0412) (w 0x77414d82830532 0x874043842d04f2 0x297c38184ea83bb 0xf041e283c70636))) (q (q (w 0x1afc38488b68d7f 0x83410482cf00a6 0xa0c14c86dd02da 0x235c26381af19fe) (w 0x241447b88ff0f22 0x77448488eb121a 0x87411782ed0bd6 0x11745358087010a)) (q (w 0x99446e800e83bb 0x5ac3798ab51c86 0xa0c14c816d030a 0x99616882c519fe) (w 0x24c5a5810b1969 0x254432389c1027a 0x170439a87290b36 0x1afe03483cd0ace)))) (q (q (q (w 0x20aa381c10f16c1 0x399a132c265135e 0x2d72132c265135e 0xb641328709935e) (w 0x29ac04281dd05e2 0x17ac5bc41dd88ba 0x7760cd81dc84cb 0x384c3798bbb1ccd)) (q (w 0x1fca488c22f043a 0xb3a089c7f70226 0x82408982d917a2 0xa6c14c80c502da) (w 0x24c43948911048a 0x244e53587650e0e 0x1bcc733872b1965 0xb4416c8b77030a))) (q (q (w 0x24c43a8891305e2 0x3acc108491394d6 0x3140708153039a 0xa74127824519b6) (w 0x131c273816d0532 0x240447c8df50ffa 0x242c47788a5120e 0x2f4248bc7650e0e)) (q (w 0x2d7414d82cf018a 0x25a6475822f035e 0x25a417882d90e11 0x131c29c8531037e) (w 0x241447b88ff0ff6 0x29ac48b89131212 0x2b2438d845d010a 0x8ac488470983ba))))))) (q (q (q (q (q (q (w 0x171427e86009223 0x2cf2395ce670e56 0x26e422782cf016e 0x24441098293051e) (w 0xfcc22a8729010a 0xadc39581c905b6 0x1d0438482a10566 0x244622e81dd1262)) (q (w 0x50c489c31b16d9 0x1ff403084c709ca 0x241c48088f91bea 0x244411582171216) (w 0xfcc22a872b0392 0x19b44a8845d010a 0x1d9438389310e82 0xadc15982a103ba))) (q (q (w 0x32c31343f38e12 0x19f40a08143013a 0x85c02381c500c2 0x75c0e48ab90a62) (w 0x1fec70a84c70a72 0x23dc3dc88ff1c2e 0x209444f890d120a 0xacc15b83f31212)) (q (w 0x2b244a8871b0e12 0x11740fa81dd0cda 0x3c42db41dd8bd2 0x8bc66e40f18e46) (w 0x1b6c6a443f38456 0x131c27e8539142e 0x21e443b88750b2e 0x21da22ec87f10f6)))) (q (q (q (w 0x1ca443a8d490a72 0x16645f945b79262 0x139c29d83d1003e 0x159c503858315e2) (w 0x1e4c2638d491996 0x240447c8df50ffa 0x3142db890b11da 0x1c1c4988729085a)) (q (w 0x2b2451584b50eca 0x39941e38c968a77 0x13f46a48ccb0ace 0x24c439488751dd6) (w 0x23e46fa8dac8c4f 0x189c36dc90b1202 0x63c10681530bda 0x14ec5d189b902da))) (q (q (w 0x21411d8247096a 0x2b2451583f3043a 0x14ee0ee87650e0e 0x1b6a313c6b70655) (w 0xa640b688790b6e 0x1d9438380f10a76 0x21f40ee821d08ba 0x193c43a40f183ba)) (q (w 0x117643d887910ee 0xa5405c8a9509d1 0x9a46c9825902da 0xd242d08bf28a77) (w 0x1d7c2fc838d074e 0x21dc01085390d32 0x139c2748a07099e 0xa64062816d0226))))) (q (q (q (q (w 0x10b427e853b0536 0x1d9438389310ea2 0x3bbc43c82d108ba 0xb4422e89310ea2) (w 0x774178887f10fa 0x21ea078c0f1010a 0x171443f81138b2e 0x1d0443a887909fa)) (q (w 0xa840ee89df1262 0x11c33c43a781e2 0x14bc2988d490342 0x247c506872f09ce) (w 0x4943a0874904be 0x131c67781d71cf2 0x33742cb84fd0a72 0x21e4438887710ea))) (q (q (w 0x1712092c87f10f6 0x21fc49887410226 0xe9c0fa812509fa 0xa840ee82b3056e) (w 0x77443a887901e2 0x318a078c1dd10fa 0xa6414e80e11b22 0x21ba089c869030a)) (q (w 0x179c1e681258e06 0x318c030807910d6 0xa7410880c501c2 0x15420d0c8690532) (w 0x2a921d3c5fd0bce 0xef4437855106ca 0xf1c1e6886b0bce 0x1cbc27485610636)))) (q (q (q (w 0x1d443ac86ed123e 0x1df40d0816d074e 0x33740f487c5010e 0xfcc17882d10226) (w 0x21dc29c84fd01e2 0x2140ee89df10fe 0x1204605886a8227 0x1f142a8810f165a)) (q (w 0x247c274831b10de 0x8346a487290dda 0x5b429c84fd043a 0xf943768b1c8343) (w 0x1f141d385930ea2 0x68417882d104ea 0x179c14c886f010e 0x3c426581130492))) (q (q (w 0x277c43f88770a72 0xb441d3411383ba 0x14e46a4821d05e2 0x1d44394887f10ee) (w 0x3c40ee81131262 0x77443c81dd10ea 0xf94601844e8227 0x16542f3886f163a)) (q (w 0x1cb437689290b8a 0x25b46a484550e52 0x68629c84fd0542 0xfce2d0849d0bed) (w 0x12021e7c3cf0a8d 0x1ac4437810f06d6 0x172c2fa845f0bce 0x1cb437689290b8a)))))) (q (q (q (q (q (w 0x18bc1e785610e52 0x21c429c82d302ae 0x684114880710ce 0x1f141f983a70fc6) (w 0x14e427e82a10efa 0xacc66e81d70f42 0x3c42658085056e 0x55a078c1dd0226)) (q (w 0x168c3be8229079e 0x158c2b085c50b42 0x1d643ab872f1252 0x201c66e81d701e2) (w 0xa840ee887110ce 0x13f408982b70566 0x21fc0ee88770a72 0x21e40ee887503ba))) (q (q (w 0x19c3fd40f183ba 0x774078887c8227 0x277c63f8ef281e3 0x6863be87e3105e) (w 0x2dea0eec1611bcd 0x2e4c63a8b9b036a 0x1dd459887e8874f 0x281c1f9c7f5075a)) (q (w 0x894629445d9982 0xb144d182f088bf 0x31414d829d02da 0xe9c5908cc108ba) (w 0x14ee04280f1099a 0x127424f82d519f1 0x14e439980271666 0x295a013c3cd0b2e)))) (q (q (q (w 0x9c10e82f105a2 0x165c29c819f031a 0x14240134547879a 0x1ddc178821d0b82) (w 0x1f7c3bc80690a8e 0x20c441a85970f3a 0x1f04422883b0ffe 0xe9c29d884101ea)) (q (w 0x9e04280f1099a 0x2c8465f845f0f25 0x9c45c88490ffa 0x21407884cd074e) (w 0x348c0968772804f 0x14a2096c78f0f16 0x4b4112820502da 0x25443a883f30282))) (q (q (w 0x133433689310c6e 0x13341d38b211982 0x66c07a445f856e 0x32c08681828337) (w 0xf3431b8729018e 0x19b44988a071ad2 0x1eec65f87fd0f26 0x117c45187d91172)) (q (w 0x9e4013819b1642 0x3c426683a709be 0x17ac7224027810a 0x19b44a88b190307) (w 0x210c59087f70f1a 0x13341d380271166 0x3702013c08501e2 0x287c4f482b71dea))))) (q (q (q (q (w 0x3c426680270322 0x1eca0cdc1a1004f 0x2cc4553809501e6 0x21ac096887b079a) (w 0x191c3a8814118fe 0x19b449883f312a2 0xe9c43f845d1982 0x66c15089df099a)) (q (w 0x9c0788085105e 0x4b615b8c9c81e7 0x3cc0cdc4cd143d 0x21e40788027025a) (w 0x3adc5894027804e 0x38434584c107b2 0x137c19c8c8b1946 0x2cc443540f38bce))) (q (q (w 0x21dc63f877d01e6 0x9c2f4882f13be 0x17a443c808501e2 0x9c2f4887f004e) (w 0x1644117852881e7 0x6444f482991b82 0x164475c829e8343 0xadc1778a1f1b22)) (q (w 0x9c07981910342 0x1fb2013c0f1010a 0x1ff43fc87bd0482 0x21dc092886a81e7) (w 0x8bc6e041258f8a 0x364475c4241856e 0x16440d0829f05de 0x4ac09480768343)))) (q (q (q (w 0x25443238b190126 0x8941e68a5f0e6a 0x1fec5908cc10f22 0x23fc1d388b70fae) (w 0x24344238905099a 0x1de013808501e2 0x9c03b85e910f9 0x2284120819a80ef)) (q (w 0x6840788077004e 0x1dc0c882410a52 0x21407880271142 0xa6411b8e24804f) (w 0x3ca03bcc9315ce 0x31ec167825f023e 0x1a8c49e803b0396 0x112c56a80df0636))) (q (q (w 0x33ac22a81d7089e 0xacc15b82eb1266 0x29c1f280770542 0x27e42c185810476) (w 0x1fbc3fc87e51452 0x2b2451587f30fea 0x9c04280ab01ea 0xa6c5288ea880ef)) (q (w 0x28ac6608a07018a 0x2d642bb40f19592 0x4a60b082370402 0x8740d78ef30f0d) (w 0xf74094811b15ce 0x9c64980ab01ea 0x3c62cb80f08257 0x289a0cdc5a30879)))))))) (q (q (q (q (q (q (w 0x1e3c065819b0442 0x23943db87d511fa 0x5b410380f11136 0xa6c14e82d10476) (w 0x874062809d05e2 0x33046298a070282 0x18dc4a989ab0256 0x21405580f50cda)) (q (w 0x149a04ec077004e 0x46c2f5854d1812 0x3c61ee8a770aee 0x8ec4ce8a35053d) (w 0x115422783e50b0a 0x2892095c597154e 0x281c062812b0bd6 0xadc17780f11982))) (q (q (w 0x26ac03b809d0542 0x3d45648a2b12a6 0x1de01380850156 0x26ac03b85eb12b1) (w 0x9c05580f512a6 0x27e426382ac80ef 0x2b2451585970b06 0xbc410e871d10f6)) (q (w 0x2b9c6e9823b04d2 0x276055882f1482 0x3c60a18d970aed 0x1f8c07880c51839) (w 0x2a9c2e2845509f6 0x26ac49887410b2e 0xbbc43d882f12a6 0x21fc055809d0542)))) (q (q (q (w 0x1de03b8085004e 0x26ac6238e9111ad 0x1fec3c889530226 0x211c01387d70156) (w 0x2724660407780ee 0x312a04ec0611b2e 0xb446de8299043a 0x1fc40798ceb035e)) (q (w 0x8746eb827e81e3 0x3c45038c53018a 0x3c633686371926 0x3ce3e4849b1151) (w 0xf1c29b83b30ec6 0x13bc2bb85730636 0xbbc2e284fb1726 0x25642cb80f10542))) (q (q (w 0x1d044d5897b144a 0x2a32078c93112a6 0x3c2089c3650672 0x13342f58ec3013a) (w 0x21401380770156 0x3c601380ab01ea 0xb8c22984ed1cd9 0xbc42c2826907ca)) (q (w 0xa6c14e821d0476 0x3145648a2b18a6 0xff4686412b940e 0x115427d844f0337) (w 0xbbc49985c51bae 0x3144dc812b0542 0x2742cb87e3140e 0x21ec05589310e82))))) (q (q (q (q (w 0x3b5a095c87f0bda 0x2120d0c33907ba 0x20bc01380770256 0x44c45b40f181e2) (w 0x197c4e18b2d0902 0x235c633810f188e 0x21f43eb85eb11fe 0x211c05587fb013a)) (q (w 0x1dc04280f1121a 0x2e7418c4077804e 0x28fa078c4a3094a 0x1df2095c161056e) (w 0x72e43787c51022 0x9c05589531356 0x17a441785e70fc6 0x44c435407780ee))) (q (q (w 0x197c4e18b2d0902 0x1f1443b81cb021e 0x44e43f886f0aa2 0xbac4bf82c51c3d) (w 0x1dc1198dd7143a 0x66c6324221804e 0xa4c56989b91cba 0x98c6dd854d031e)) (q (w 0x28046eb85ed0a42 0x9c03b82330256 0x7720cdc221010a 0x3a9c2c94221856e) (w 0x15dc4b2831907fe 0xa4c14789b91a16 0xadc62c854d1b76 0x17a40de84cb0a42)))) (q (q (q (w 0x375c0fa80850336 0x66e01380770466 0x133463a8c9f00fd 0x1fc2038bec837b) (w 0x36440de85ab02a2 0x64410989e90432 0x9c03b82330336 0x1de2f28027810a)) (q (w 0x4417e807d0789 0x72c3f1408585f6 0x254c4d585e30337 0x1dc417802713be) (w 0x72e5a08ae6837b 0x1b9411d893b0d25 0x178c4378137095e 0x13f443b887b098e))) (q (q (w 0x6c20c424190f2 0x41421f84e7017e 0x1b7c48f8aad0206 0x1d2c3a081d70ca2) (w 0xacc15b85cb19ce 0x7ec3be82410542 0x13f43e287a11336 0x201c43a8877098e)) (q (w 0x21b443d887910e2 0x9c13c887d10e6 0x6e0de81f500ee 0x6a09bcb09026d) (w 0x13aa00dc0270bc2 0xf9418d858714f6 0x3a2120c44f08a2 0xec5e042ad9b1a)))))) (q (q (w 0x40c404817f017a 0x31407080df155a 0x2bc42738241004a 0x1d04328891f0ec2) (w 0x13f413c85cb0e96 0x262a0bfc80710ce 0x2614261856d0b66 0x32c04b424197d6)) (q (w 0x21ac1e686bf018e 0x36dc10e85e30482 0xa841578d8d19ba 0x13f411081f502fe) (w 0x219c438886910e6 0x21dc43d84c7100e 0x12f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16912924735),(1,163424407602926079720237907974),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(13,74962256289207963737915486),(19,1135043457821179998),(38,114363102224523),(50,82209907568657337390530567),(59,1116995524207050846),(64,15680295474736128458800),(65,131949784834078),(66,113812541128838),(67,516126),(69,68915671629080378624761991),(72,37783396492988639789695036),(75,104090317043763037180623236676262365742729561659138815243663384593),(78,1085494518218088463),(84,127242468005662085500534803),(85,1974335),(100,963870934161932335),(104,133056410730662),(105,1035941169831927838),(115,14362787991),(116,1026919683100868776),(118,117660294266966),(119,12550373406),(120,76171219006822039091372226),(121,981897976853798990),(122,95663820357678),(124,6936818042713054306451),(125,977390530680995974),(131,1121515614361501830),(136,6936818046012461760659),(137,41875570499933522588994450886813409311),(140,1990686),(141,76171477306276163790143656),(146,539804123670748131025987223566),(147,132506990534825),(148,8929309613547178090665),(149,1135039609732260009),(150,1089998115900416169),(155,20106906146111506177689656573904994318),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,14905419600110310195234),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(181,107214464712872),(184,16980517096),(185,9187564044323208487091),(186,13208413748962376736809),(192,10847144907794660253702),(193,1080966722422562843),(195,1121528810917257389),(203,819750800968704134),(204,2454456315757160167711500891529233),(205,1288149352678146095),(206,1035927981128999046),(208,8892371099301170503854),(211,7302553858654636807934968194465862),(215,8412557571359201657000),(217,98967590600720),(222,1116993324579815518),(226,1342097980676988938),(227,1342130966025822218),(229,8486331036855090684078),(231,102266259734699),(232,95669055742090),(233,102266125508746),(234,584369360696313373854480572554),(238,8929061902373466005673),(240,101167351849095),(242,7674777890850203615367),(253,136353804664921),(255,38689094494803559316799526),(256,132503769112745),(272,1089973376687399081),(273,13577348635934796931113),(288,42041744274388600526089723735084277937),(289,1378164161628233746),(298,837769598330101906),(299,1089971177462849682),(300,1089973376486105234),(305,76171477306276164461330607),(306,8929197027406663696571),(318,9298262511619103187123),(319,69823878640316744065187990),(321,968375087236792467),(342,76472970634684206352294056),(384,15571148995),(386,14794739153262386675778),(399,1121528813870399686),(405,12027664488512367419398),(406,12027736546106405347334),(414,1040455772629491847),(416,963883583378350214),(417,1035941177416278150),(418,69521130771167260737863874),(428,1035947225669755014),(430,113643491664804369251631160),(431,1135044011537080521),(435,2028466291749516073564784185065478),(439,68915671597550781978534031),(442,12175256455500821782538),(443,12175328513094859710474),(444,12175328519691929477130),(448,16980582641),(449,113263389532298),(450,119860459298954),(451,119860593516682),(455,132506990280785),(457,8855486620551492485288),(467,74962330121229603585056975),(470,131944684052510),(471,918844286824349742),(487,122407908650548009959440401),(493,1135039611141693582),(499,1094495120471548039),(507,12470404365078758055954),(508,12470512451469814947858),(509,8597020504648110669993),(516,1089990970954121427),(517,981902380739747986),(518,1089988771796639890),(519,1089990970819895442),(525,124523639479311455545344020),(529,8892326058356624605360),(531,1040432681274720431),(537,12550094864),(540,12618090910408166268998),(546,119861331779735),(550,9298280542513306984628),(565,9187568539678377894089),(570,124806650757288),(572,1121529364296949929),(573,136903694671989),(599,34760233285634986286137366),(600,57491443542417847953778846112267059206),(602,916151800548492188689950965810),(612,194621209395299),(613,1884387),(614,1982691),(617,2535581007851665260734022372622370),(622,16711983320),(624,127005338452137),(634,76170813101879122677399614),(642,930969599633468175430514532391),(645,66195846802871445708161179),(646,13282160193960348811304),(647,13282196222757367775272),(648,13282196226605859799080),(656,623996742093014339266683461804),(658,1080992019110232232),(659,1117020816129196200),(660,9150666051479267508390),(674,284753715345052500267926495246),(680,119859250700381),(681,138554573168812),(682,131957301805227),(683,138554371711148),(685,28411823044005510452027406),(700,1085497268139327673),(702,316947410474810426097557692478),(710,9187451444436852465814),(718,8486479672687237652682),(722,1139547611231748280),(730,1135043461781430389),(732,9150688575523980214422),(733,1135041812513849524),(734,1135043461982617785),(743,139100301918376),(749,1121523865061097589),(768,1035926881885814886),(773,2072805),(774,134706416558269),(779,233105055793214),(783,1819525176280154224),(784,14351864145614343323654),(785,8486466158039661658246),(786,14499438098204019736582),(787,15052930516600733884422),(788,127242025229758921382625287),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,255045269358192319330250965014),(794,750253926954998812306019893262),(795,3547439),(796,15237533085669964701778),(797,14315123789751604543522),(798,14499591230488700059682),(799,9298280542513306992820),(801,3481873),(802,8117553796209653702795),(804,1135044011537260713),(805,2351385),(806,3449113),(809,38688983890914605919617038),(810,66801232180508277658476742),(811,3416349),(812,1990680),(813,933912),(814,3023135),(818,9150620988537844391975),(819,56219773401935579256709142),(820,14794739135668052885538),(821,14499591248083033849922),(822,237503102304318),(823,1801510777770672240),(824,3187043),(825,1139547611231617208),(826,98967590600728),(829,3252579),(832,4908912639373555927299068930474130),(833,3252563),(834,3383599),(836,138550143057983),(837,936862535235518598),(839,2596428235151315378489095767769102),(842,1121529912375042229),(843,3121439),(844,14020088508102268911676),(846,3547447),(849,80273610948638),(850,14647165200672710262850),(851,2028448957264014187361744988487686),(852,3318087),(853,3318091),(854,3318097),(855,14942313105852063088706),(856,15052993570294320398402),(858,3318109),(860,3187019),(862,1035908187906162790),(864,23879015370797896071069710),(865,111527354886069713331937294),(868,136904768684201),(869,1035945575462789254),(874,1080944184179867760),(875,3187027),(876,98967590600732),(878,1116972981198831736),(880,41875732793879927379801613684080050376),(881,3449175),(883,3514711),(886,3383643),(887,2842911),(888,1035947225669820618),(889,98967590600810),(890,3514715),(892,80273610948714),(893,136355079839911),(894,1288077325875011610),(895,4949472500775224442290482588057747),(896,190773858123838),(897,2170450587824128617940059114618894),(899,3449191),(905,114363102478407),(908,1026919682631098536),(909,3416427),(911,3481963),(912,113643749955257346237980728),(914,13318999609771288756258),(915,2596373760651725951946609912168479),(920,136904768684215),(923,2454451367926602397904283508342822),(924,35063091988392191936053318),(925,3449203),(926,37783101309054662612598832),(927,12802463769505168965646),(930,1135041810835923124),(931,623996742093014362358575358152),(934,623996742093014362358575366344),(935,837771247530205330),(937,927840490828922958),(938,16308879406),(941,8486430115490425069607),(943,37783101309060161110409278),(944,3383667),(945,38690238436163497690366014),(946,230906032537662),(947,9335174027911947329752),(948,20771357884727134605769876034910633998),(949,1288077325875011598),(950,38689574245281106435366974),(951,1085489020191482032),(955,103915527143470),(959,2454431560583041301546289728946210),(960,1080977165501472815),(973,80273610948632),(991,4908912641791702827025147188592790),(995,576504186167091222),(1006,15975159621799385546774),(1024,783706608773414958),(1026,819735405792378934),(1028,102264380407942),(1029,34456821063449881121734662),(1031,927821796849270862),(1033,963869287847886934),(1034,981864992377716826),(1036,136904768676024),(1037,8486488679886492393677),(1039,10551947485560401289245),(1041,626472622171585122908373622984),(1043,279806791001833873330267201553),(1045,1135006073687965820),(1046,9187505488733436240066),(1055,487301631484064890391735115939970007236679),(1094,11437373169657520111647),(1096,1121523865262686420),(1159,1094495120471548102),(1161,118761684787223),(1162,1026942225639678146),(1164,113813011112078),(1165,1612398074985767010),(1166,91276186993368266130579473),(1167,3383655),(1168,3383583),(1169,66526426882078),(1170,6862981525172779106438),(1171,2941215),(1172,3449209),(1173,36574286196933771584536624),(1174,21270102391349383588470439963623866382),(1175,13872496542763753201752),(1176,227057741840446),(1177,38690090862203211029659704),(1178,316949223900487379383126261798),(1179,36574286196931022469922886),(1180,594245071879327059109264850984),(1181,3481959),(1182,316947410622438425180156444710),(1183,1697913690944749606),(1184,36574286196931022201487422),(1185,15200693644017212915768),(1186,100617260548153),(1187,74962256293719262832951494),(1188,972895730972352647),(1189,1026940026280878283),(1190,68916778559838786648817806),(1191,1117027414004408500),(1192,3547423),(1193,235304079048766),(1194,232751467470038633439092195342),(1195,16980091048),(1196,1288168046523809839),(1197,8855198355534348337206),(1198,8043712770668483002454),(1199,8523377664984039940300),(1200,936862535705477259),(1201,132506722082992),(1203,316946806196426614562297086022),(1205,2596457950851410648778954722705456),(1207,837771247731761298),(1208,1121528814205984944),(1209,1044962122311065775),(1210,117651435413527),(1211,3121523),(1212,3481935),(1213,3514703),(1214,14631485535),(1215,8412566580757278351528),(1216,1134987379708313724),(1217,1040449725382910154),(1218,1139536064882999490),(1219,75264524642109965081100456),(1220,3481903),(1221,1026937277300465858),(1222,14362984543),(1223,2810167),(1224,10588710352276196474902),(1225,2810143),(1226,232759326963731768409197854742),(1227,981899081869263046),(1228,1040432681274704047),(1229,14362820631),(1230,8486326530506415587462),(1231,9187577559523492823249),(1232,166584602312766),(1234,1089973371586535523),(1235,1040432131183337622),(1236,3416445),(1237,3514655),(1238,8412539553661888675987),(1240,255042247670909128711262617617),(1241,14315123807345938333762),(1242,986407080079573139),(1243,7932924192900087103622),(1244,14430003350),(1245,12550373400),(1246,132503769120943),(1247,1139543211574493391),(1248,3383631),(1249,3416411),(1250,34760011924705551143452694),(1251,138547123134494),(1253,15975159608053543911438),(1254,1139543211708653646),(1255,1135004421198839854),(1256,15369683039),(1257,2744607),(1258,8486484121854260568154),(1259,9187528005075795230806),(1260,102810176348190),(1262,26599578080276728162492430),(1263,12483674175),(1264,113261375381550),(1265,14362894431),(1266,1040432130981970062),(1267,8929260079443331440723),(1268,15503745190),(1269,1085481321395232934),(1270,136354072559711),(1272,136353267253343),(1273,136353804124255),(1275,63228831621150),(1276,133047819984926),(1277,460568704576340604469794693142),(1278,28411527860064937010446350),(1279,8892317050607614156998),(1280,9150670557827942449320),(1281,134702658117778),(1282,100617059377294),(1283,4722789855321559056398),(1284,16711983288),(1285,132505715417264),(1286,3383659),(1287,309521584070648513799190675530),(1288,1026919682631073959),(1289,136351858475181),(1290,8486484158686758821927),(1292,38690090808160015501213752),(1293,138554371571884),(1295,74962256293718160435437736),(1296,316950433453554850310979813432),(1297,31435871654542306642878486),(1299,2170465435547780508135207559380998),(1300,1135043453391888414),(1301,3416435),(1302,136904701575337),(1303,132506990542897),(1304,14020376746725965987948),(1305,1630414672786972770),(1307,936862533691826311),(1308,13651153631026661179442),(1309,837765749099577482),(1310,9297996783847455719596),(1312,1135039609732268201),(1313,8892357580805304344770),(1314,13208332681418425950255),(1315,103915594293390),(1316,96218677321870),(1317,8154447287659701821638),(1318,8412526040113757872262),(1319,1044962122311188519),(1321,9298086821201158496334),(1322,132505916866767),(1324,8412683686994054316182),(1325,118211393167510),(1326,8412683685344585539734),(1327,13577366650333239574576),(1328,125908712800351),(1329,1040449725315760270),(1330,114363102093451),(1331,8412710713540291920066),(1332,338961285071564354922259188350926911504578),(1333,102816686661805),(1334,1085485721589465289),(1335,113812943978638),(1336,74962293209726508034818248),(1337,1026940026482163906),(1338,968389382498336903),(1339,132506990534832),(1340,1121521666105114818),(1342,1026942225236975816),(1343,76171514204269013838266580),(1344,1026942225773822146),(1346,6862981525173181931655),(1347,75264635363109006095352008),(1348,279805884750263087619675389990),(1349,1914089222441615402),(1350,132505044336838),(1351,3122240455364105195389349438561857214248787978),(1352,1085492868750647490),(1353,9298280542513307254996),(1355,13825204315),(1356,119310837670039),(1357,932353984919879819),(1358,136905573990569),(1359,819684822149750799),(1360,819750793317179407),(1361,10551929457416385806361),(1363,37783396492988639521259576),(1364,38689094629935189986885658),(1365,1035883993079472151),(1367,10551960978765486702617),(1368,136903627784342),(1369,3209985700644520189966),(1370,1089970077414260850),(1371,132506990739625),(1372,13356005721448725102666),(1373,1121528813870252208),(1374,104576031414278396255133725),(1375,9298244508218461757648),(1376,1040449725517127830),(1377,936862535235518631),(1378,6936818040514165268627),(1379,1035925232752582790),(1380,228707009282110),(1381,102816686669997),(1382,2596448045819939095722619451408464),(1383,38689094494807957900247062),(1384,102260688543771),(1386,118761685926023),(1387,114363102478471),(1388,117659958239255),(1389,132505044336775),(1390,15975159621249294188566),(1391,69521204589670402503540930),(1392,118211594469465),(1393,75264635363109006095343816),(1394,136903963369680),(1395,8486331036855090659496),(1396,133602676686911),(1397,1135039612819472588),(1398,15906570445),(1399,8486339995117822541871),(1400,13208413754460270772294),(1401,119861331747017),(1402,73450729886136926427553966),(1403,2914801762269296582678),(1404,37783212016548400826384464),(1405,70126220951341723301773506),(1406,86441664446150301964296214),(1407,1121530463808970968),(1408,136901479940246),(1409,1080992019110232231),(1410,75264118741673954950840514),(1411,1135041812513890484),(1413,69521167687175055829696706),(1414,114363101438023),(1416,10588994098295986184221),(1417,1040450275608510671),(1418,1121528814205984976),(1420,10551893428619366842385),(1421,118211594018951),(1422,12765709898993713274909),(1423,136905573990583),(1424,516143),(1425,100953791849970842697588750),(1426,119858445148206),(1427,9187573055923462799573),(1428,8966158070098450620623),(1429,1094477526137757862),(1430,104576695564619044209549341),(1431,972895731106341011),(1432,309519165923775795572653817873),(1436,4722789855321559089174),(1437,86441553801714655652192281),(1438,7158129430352400441490),(1439,76171514199764864455123152),(1441,1094492920239800467),(1442,1040449725516931207),(1446,76171514204269013099806900),(1447,119857170538634),(1448,963817602411536399),(1450,114852675792886373922201692),(1451,1135041812513841332),(1452,73148609120704910645952681),(1453,74962256293718159898493070),(1454,1116996623987441784),(1455,1139547609419415733),(1457,69288605738238080202272175032671887442),(1458,9298249016208954138736),(1460,12617908281),(1463,114852675792886372512473117),(1464,284758853980834210783664201807),(1465,131955691249870),(1467,8929075413172348158118),(1468,8929206035155875692742),(1470,616566985868164851538708725954),(1471,118761685434451),(1472,132506990485703),(1473,114852565094406983399596124),(1474,76473745663680668939780273),(1475,9298280542510018601129),(1477,1040450275608019079),(1478,1089975025887764626),(1479,68916704772860842610278535),(1480,5111781311225973656446397471883467),(1481,1044962122311327951),(1482,6937153602757642903437406078885910),(1483,136901815623856),(1484,1089990971021205705),(1486,138554640228553),(1488,8560329705972183711912),(1489,8929061901822569136274),(1490,8523422700980246069390),(1491,75264524556531677361733805),(1492,9187505488733838868674),(1493,1121523315976560841),(1494,1040450275608289415),(1495,70126220951343373106135234),(1496,1135041812513849523),(1497,76171514204269013838307544),(1498,623997044361412295409798979800),(1499,9298280542513911234761),(1500,5111783787408652625982783657197736),(1501,111225787635561995961163824),(1502,7626810005900735780738608136896568),(1503,1139547610493149365),(1505,8597218682273772396691),(1506,8412683685340961161351),(1507,38689906390261073732845630),(1508,842273746773524627),(1509,1612416766616059942),(1510,13208386729564038815814),(1511,1135041812513849533),(1513,1121523865061089449),(1514,117109666349102),(1515,136903627743435),(1516,5111783787408652626005325860470984),(1517,122407096840658888262115334),(1518,1121515068766748853),(1519,819754099772031030),(1520,9335174029561080512725),(1522,9039931532844889342146),(1523,9187564044322335940742),(1524,13651153627726985224245),(1525,8929206035155875651785),(1527,12617969311018801094687),(1528,118210788769875),(1529,247614002861602096447494873094),(1530,968382784086392978),(1531,109415461452963107158966287),(1532,819750800968704143),(1533,1914089222441812010),(1534,1094493471136735379),(1535,1135039612819472587),(1536,8006855317922267128010),(1538,623997044324460250020454170818),(1539,1085495067505270953),(1544,1135039611208826985),(1545,544759813907237043329574289551),(1546,13208332681419164295238),(1547,1089990971155439762),(1548,1040450275608486035),(1549,1040449725315375251),(1551,100067437764751),(1552,12618090910408166268950),(1553,13651153631026661310546),(1554,8966090515553747280019),(1555,1085463729074946190),(1557,932356186829086859),(1558,981904030141407378),(1559,8486322025257252274310),(1560,16980033590),(1561,837766299459616934),(1562,139099765039242),(1563,1044962122311000233),(1564,62127843434526),(1565,8043712772873949134986),(1566,1049465169229701254),(1567,1040428282691272873),(1568,851283146125410358),(1569,1000293334364073782189368819741),(1570,1121528813870170278),(1571,10551947471814895312910),(1572,7674777890848391643270),(1574,1896072624640639014),(1575,5030639293108779559533449582338231),(1576,13688060625574446301264),(1578,1103514961828012178),(1579,7969961822627082592394),(1581,576949579437753854169768378502),(1582,8620303888645783627377463232553007),(1583,73148055835457595490033799),(1584,73148055835488931839885447),(1585,873796744135131270),(1586,8486470663288824971398),(1587,1117012562744901725),(1588,66499000698578074529382538),(1589,1040432681274695830),(1590,7158124910807975280774),(1591,932341891634380939),(1592,69823804979453883109982342),(1593,968391031765778567),(1594,1040455773166624934),(1595,599232499111764944048062873734),(1596,7637789812264853913735),(1597,2089335797133173826439968242941962),(1598,13651113095330943262802),(1599,131953877983279),(1600,343046002986612181501834276447680315646151),(1601,15369437304),(1602,1794072),(1603,12214550582),(1604,1878064824006098994),(1605,125908511481958),(1606,15436832870),(1607,8412692696942356586638),(1608,936862535705018507),(1609,132503702012077),(1610,1044962121573064870),(1612,128107534688406),(1613,136905573990589),(1615,127008760782983),(1616,1121523315976298665),(1619,1121528813870399654),(1620,277328795044833386145847509058),(1621,1085467577835462710),(1622,76473081513329574081519810),(1623,121510666264714),(1624,1049465171377447046),(1625,114852675792886373922201660),(1626,16616688715103144019930474951534026758),(1627,76171514199765414411894955),(1628,13651113095330943262770),(1629,1121528814205796553),(1630,72544146377539579370864806),(1631,5301985295),(1632,13824811023),(1633,113261375111214),(1634,136903761969247),(1635,38689094494807406533615630),(1636,12322888959833724805134),(1637,111225898279992691517685777),(1638,8892294512816187367510),(1639,1067478468093370536),(1640,9335169526511208620205),(1641,6774919088359350094984720541106190),(1642,19948973322278186973741062),(1643,24846642980786600741089406530492738447876611489798),(1644,1026919682966675591),(1645,68915929865480813361356946),(1646,102266662387880),(1647,30225396227355194209665034),(1648,227808473242741080245412249614),(1649,8412526042313250930856),(1650,12483739711),(1652,56826413423925238221193362),(1653,98967590600734),(1654,2535581007247460636867287574519822),(1656,8523233528353272463529),(1657,1121528813870244016),(1658,1135039612819210412),(1659,851283145722814630),(1661,8523413693231168536710),(1662,101716571013289),(1664,102816551747638),(1665,102816552026166),(1666,824254950485901447),(1667,1121514518809747640),(1668,14497218653),(1669,9150634525731381903510),(1670,8892375604000108069040),(1671,1044962120163614886),(1672,139104932790453),(1673,12322906976431257542726),(1674,136905506881717),(1675,9187577558973266985127),(1676,1121521663957368967),(1677,117570471175457090184601610),(1678,8744783630964809621698),(1679,9298248997517256466510),(1681,1135040155125456912),(1682,56826413405907541311045770),(1683,963870387493060671),(1684,56826413423925238221193367),(1685,8486321992267675230262),(1686,16309207135),(1687,138553297944777),(1688,132503299317935),(1689,86744375574962615928217629),(1690,2170445636063934506369618433753105),(1691,972895731106365586),(1692,1040455770549117063),(1693,1049465169229701263),(1694,96768768532615),(1695,8412706208291061620930),(1696,1135044011469701289),(1697,623997044361407791257462669479),(1699,102266997956777),(1701,139100771778736),(1703,38689574240771459292577806),(1704,1139547607473193129),(1705,8892357585203820658882),(1706,2072606),(1707,132506722107577),(1708,73146875099735434166681735),(1709,981843547941068830),(1710,12765628834750780792858),(1711,62569069330520607659778214),(1712,9039931532845224943810),(1713,2596457948433337635110013647847494),(1714,4908912642396202648349303235002568),(1715,1121528813668868272),(1716,4722722301327148531729),(1717,1089973374472478783),(1718,16617053857904990317674203731435069449),(1719,1121499123834814637),(1720,4665501444231601647912746288169094),(1721,136901480038566),(1723,1117010367546597430),(1724,891425031574052344718489354278),(1725,1117024664621293736),(1726,131955691233486),(1727,623997044361412295409798938832),(1728,1134975281925840971),(1729,1103483076057931942),(1730,14765654105),(1733,70428415467721786926940354),(1734,139100570378413),(1735,596756015381968140324941717672),(1736,96768768655499),(1737,8929061902373466046630),(1738,100949475365900790123339790),(1739,132505177284623),(1740,122406174417886809864421391),(1741,117659958689815),(1742,132506722099376),(1743,128104850071694),(1744,981898531710288010),(1745,1139543210835968173),(1746,10588710347877613125646),(1747,12483518599),(1748,927841582420713487),(1749,1002761658176755697778466242579),(1750,13208386729564038815782),(1751,153825742750172195952898288667683769876514),(1752,1116996073896149165),(1753,128106460790951),(1754,9150404784419448447030),(1755,139100503318704),(1756,76472970630178407433207976),(1757,1067455378080784550),(1758,103366375415984),(1759,70428415458710739180142726),(1760,8523269561548874842287),(1761,9187577552374452469943),(1762,7896035226496384778374),(1763,623997044361407791257462661287),(1764,108202698242195238399959087),(1765,96768767614991),(1766,136901815558313),(1767,13651108587333000773682),(1768,626472924366146514227314466984),(1769,599232499111769452597506064552),(1770,4908912633630383511871285630451880),(1771,16175112368),(1772,9298194954321929101383),(1773,1010267275345448851108805279782),(1775,69521204589668203077222534),(1776,82209907541635740163252238),(1780,9187564044322940010673),(1781,75264635363083714307678375),(1782,569518312424582741825109966982),(1783,69521130766643865874161798),(1784,75264635363083714307678358),(1785,7158129430351393734795),(1786,9298276032309361516649),(1787,111830250545370408986271794),(1788,114852565058373786857340957),(1790,75264229273503114548084790),(1791,133056478109894),(1792,1121530463808970936),(1793,1540348726613663766),(1794,932341339932188702),(1795,932341341543014539),(1796,828762948898177171),(1797,1121523862846480534),(1798,108202661326189092844003375),(1799,9150675058121249792105),(1800,1026919682966675598),(1802,1116991675178483832),(1804,9298122849998177460310),(1805,9298249001915302977622),(1806,13355924648408021327914),(1808,8892172917825204510886),(1809,132503500611645),(1810,9298244477428377657511),(1811,8892267494516890919078),(1812,9298244507665215881385),(1813,1121528813870096557),(1814,932341341542989959),(1815,50029859659792),(1816,104576695600647841765384221),(1817,1002758937318736161087940681743),(1818,9298262516566905512115),(1819,9187568541327712297144),(1820,5838921751),(1821,1035945570160394329),(1822,8412697181297912905883),(1823,38689426680315922522431502),(1824,747734524181750261565106610190),(1825,7158165463545855164550),(1826,1080983764852793371),(1827,264946977058585755172072562702),(1828,12802450248807460610062),(1829,75264524637584925044097192),(1831,1121528813870317752),(1832,8043744286519219970071),(1833,136128068440738034159215693611858126782470),(1834,15827716276895827075086),(1836,14631002247),(1837,1139547609419653304),(1839,623997043402050974995499638963),(1840,1035858154019414046),(1841,126456924520550),(1842,1080977168656080974),(1843,1080962878159519856),(1844,1135039612819316912),(1845,1121529913448792245),(1846,132506721910957),(1847,12765628834200420605963),(1848,1026919682966642856),(1849,108203104088588605979025455),(1850,708177872398490293634374950943),(1851,139096274894954),(1853,130875074833803194793148430),(1854,10552519497139372679182),(1855,309517351944682999927846182926),(1856,131953543487662),(1857,111230473072524620821037086),(1858,14352080346988189212690),(1859,963817604559265807),(1860,139104395657389),(1861,981883686357368922),(1862,1139547609419407541),(1863,102257735753743),(1864,16644792440),(1866,1139542659402473646),(1868,57495885682309351437549468006115303450),(1869,1135039061318017102),(1871,8929075414271926919334),(1873,6789212565475876470904),(1874,255042247670909145754028417038),(1877,69823804979456082334638231),(1878,91282754655763501980893198),(1879,86445058714613858932350998),(1880,72846304009446391815987376),(1884,1022435325195247754),(1886,9298280542513306984598),(1889,1090003616478453929),(1890,102816686694576),(1891,74055635715979087561023695),(1892,1040450275608486038),(1893,569521333595312034896233693334),(1895,8486349051803691532462),(1896,8412692695292820635790),(1897,69823878775441777262977166),(1898,138554640228521),(1901,1121529913448792243),(1902,1080994214576505000),(1903,15827824379233628250134),(1904,119859249930267),(1905,1121528813870317751),(1906,9187582062569740214446),(1907,76171514163711325404299433),(1908,5111783787408652625982233968566452),(1910,626472622208528151751675011222),(1912,16980066394),(1915,66196326490279354777616518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2578002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253c170854f0c1d 0x258472140c799ba 0x5fe07080df088e 0x26b44db820d1921) (w 0xabe0bf8d6b053a 0xf3403486c31995 0x1d940b68c4c87e7 0x21ac0bf82af053a)) (q (w 0x8742f1886f07e6 0x29cc06382b31b6e 0x131c04b84c1097a 0x1e843f187c50efa) (w 0x21cc43d886910ee 0x21d427e80270442 0x25e03b81bd0036 0x21f2063c16d1475))) (q (q (w 0x9c2f08077012e 0x37c1498924812f 0x14dc4b3417f81c2 0x16e4228860f0636) (w 0xb846c6822b02fe 0x21ec263822119ba 0x9046db417f90ee 0x261426183c702fe)) (q (w 0x21a443985e317d6 0x12446db817e8483 0xdb41f98ce1043a 0x21dc2f1886f021e) (w 0xf343f180690f8a 0x25c22a824110d6 0x1df401381bd0036 0x209c778417f80ee)))) (q (q (q (w 0x904435817f055f 0x21dc3f187c50efa 0x6f400d809708aa 0x21f427e8077004e) (w 0x9c2f0807710ea 0x1f8a00dc07710f2 0x32477680c50cce 0x9c2f080ab105e)) (q (w 0x338a04bc0770036 0x5fe6db85e10442 0x25c1198cd11bae 0x6e01380770036) (w 0x1f143be82af10d5 0xe9c43c88770fc6 0x277c013801b099a 0x178403b882f0192))) (q (q (w 0x88450f4077804e 0x1dc2f085e5099a 0x1fa03bc0270036 0x8646d1802d0772) (w 0x36dc67184f91b22 0x13640de82330322 0x17840b88ec3099a 0x6e013801b00ee)) (q (w 0x1c62013c24f0505 0x91466d40778392 0x64414c8dc1049e 0x3261298282812f) (w 0x2e8a0dec0df1369 0x21e2110c29f0172 0x37c5e442418bca 0xfce19188b4855f))))) (q (q (q (q (w 0x103c187841d1bbd 0x10f62f2890a8833 0x373a22ec5e51195 0xfcc47a445f87de) (w 0x31da1f9cc21087e 0x10646324509801a 0x14ee41183188833 0xc3418a839914e1)) (q (w 0x14ea2a3c997077a 0x183a2a7c31307ae 0x15b612c826b04d2 0x164611881850425) (w 0xef22d0c4c710e9 0x12c31145a39486 0x35743f445ab80a6 0x131c70e45b78fea))) (q (q (w 0x2e8c0148a3a8b73 0x1c00285e70bd6 0x17d62348bac8b83 0x21b22e0c18f0b81) (w 0x17ac2fec7e3096e 0x193e61d83c48c8f 0x12dc46146518066 0xdec53c46678fea)) (q (w 0x354c2f18bd88cf3 0xff419b8319094a 0x113c1f3845109ba 0x191c07084690bea) (w 0xf9e4be83378016 0x2a5c3f684b91151 0x11a4228833b0beb 0xcde19b83e701c2)))) (q (q (q (w 0xf9e21784350e71 0x2b5a217c5391255 0x31743a4443586f6 0x13f449784c70a72) (w 0x239c47188ef0b6a 0xebc47588dd11be 0x1a4e22a861114e6 0x2c34983d50869)) (q (w 0x114452d85e7066e 0x10d632380e10676 0x1421a818f18f1 0x1fc425c88ac886b) (w 0x11441fe8b8e8d27 0x1afe0058a7315aa 0x1b0e3f984b9115d 0x347c45c8781085d))) (q (q (w 0x1f8c25c88b11166 0x1efc56a442f88aa 0xcdc4f880e1085e 0x10d46ac89e10d86) (w 0x191c07080070bc6 0xeb44b5442f8bce 0x1fdc3fa87df0ffa 0x28a465c44358c22)) (q (w 0x22ca36dc7f90fea 0x1da36fc7f70972 0x1de10c821b036e 0x2b6a217c5eb085d) (w 0x191c0708a750916 0x1e5c25c87a68e13 0x1b6c25c886a8e3b 0x81411d86871456)))))) (q (q (q (q (q (w 0x18541778cc10536 0x62c6858963043a 0x1b0c0038ba302da 0x1afc19b85e70bc6) (w 0x2784323869301c2 0x17042f5842f0e12 0xcfc20180d08317 0x191c0c58195168a)) (q (w 0x2e3a201c97d0317 0x29cc56a845107fe 0x12cc437442f8016 0x1fca21ac4350b83) (w 0x10d2343c8cf0966 0x27b414e82a10bc2 0x11540c58687066e 0x100c070833b08a2))) (q (q (w 0x236425987fc886b 0x10d40158c8e8d7f 0x38419d845114ea 0x1ec64744358806) (w 0xcec53a8451086a 0x103c2f4840301c2 0x17d4639800714ea 0x10d620180e10316)) (q (w 0x1b6e3f884b31199 0x318221ac18b086a 0x1c62f4709800e 0x17d419d85468e47) (w 0xcdc070842f07be 0xcde21a84030316 0xc54530838515b5 0x1c242fa442f800a)))) (q (q (q (w 0x3840c5842f066e 0x13e219bc4350806 0xcfc231840f0b1e 0xcdc0ca8b45175a) (w 0x62e003818b0806 0xcde35184b9101d 0x100e3fe84b91171 0x10be35184b31029)) (q (w 0x10d646984b30fed 0x111c351c98b0779 0x13c1e1470988c6 0x17062e087e28e57) (w 0x1cbe3d584b30f2d 0x1cac1ff84490d45 0xffc4c584490022 0x17a42e046a38022))) (q (q (w 0x130a3a4c5e70e67 0x118c2de4759930a 0x2ff4064859308d2 0x1fda064c253080e) (w 0x16f63f987f9141e 0x1efe46084b70fe5 0x1f0646284b70fed 0x24dc3a084370c71)) (q (w 0x27e451483e7125e 0x27cc25b84fd0ff2 0xf9457043e78cce 0x2bc463e85c30636) (w 0x1d5c48f87611252 0x13f426386110ea2 0x16f425988d4886f 0x12de21a8687141e))))) (q (q (q (q (w 0x16f646884b30fe9 0x23ac31cc4371705 0x239c46f88ef0b6a 0x10dc2fb466791c6) (w 0x239c30885b511d6 0x22d221bc8ef0a72 0x12e445847df8972 0x1f7c3fc47e58fea)) (q (w 0x1fc61f28c7c8fbf 0x2f643ffc3fd15bd 0x18e62cb86389023 0x18442fb897718f9) (w 0x20ee2338bea9047 0x1fe23f8c7f10895 0x1d62423c8d50966 0x21b2424cbe11316))) (q (q (w 0x1d243df87c107ce 0x25121f3c5e30bd6 0x1d044db835d016a 0x2bc4247891f0096) (w 0x1c241de831b0886 0x29cc263837b0782 0x229448088ef1216 0x1efe22a85e30316)) (q (w 0xa7c150816d1269 0x12c4db80b50536 0xef418d8443091e 0x29cc1bd83c10e12) (w 0x1f0622a818b0c22 0x283c47ecb0d126d 0x239c46f85b5098e 0xbec17e83bc9223)))) (q (q (q (w 0x1efc48887c1122f 0x1efe27e84550bc6 0x23bc2da85391599 0x16d627e861111be) (w 0x42409d865d0ac1 0x123c062853900c2 0x22543f388a5078a 0x252c17f82fb1372)) (q (w 0x1efc1e385b51316 0x178c30a861109fa 0x17ac43e846308aa 0x23bc48888ea8cbb) (w 0x12ec1de82fb14ce 0x11542f1865d0912 0x24fc2e344bb88ce 0xa6c14f82a102da))) (q (q (w 0x304c02589b7016a 0xef4384831b0886 0x1844539837b0782 0x197648b84550316) (w 0x1efe00880150da9 0x1efc533898b0cb9 0x23ec5b28903098e 0x62c25d88e3120a)) (q (w 0x323423384630bc6 0x2f5225dc3e70e92 0x19c10e865d842e 0x2544394813b0ace) (w 0x131c578870d123e 0x18443fe890b0f26 0x259a3dfc4fd0c2a 0x18443df8539134a))))))) (q (q (q (q (q (q (w 0x89432e47bf89fa 0x2f5232ec611043a 0x254410d813b00ce 0x159c544873502da) (w 0x1efc3fa878b0cba 0x17ac30a861109fa 0x48402888790bc6 0xedc1dc848f0212)) (q (w 0x113c22580c50636 0x6f42f5874907fa 0x12ec26183c707ce 0x12ec26188731316) (w 0xbec22541218bd6 0x199c18c413b85fe 0x128c243844b065e 0x4ec2f18491094a))) (q (q (w 0x6f4090887c837b 0x12ec09d85eb0e92 0x21aa090cc8d07ce 0x115449b8a0f0752) (w 0x1fc20dec597098e 0x259c394831b0ec2 0x6f426183c70ac2 0x165c31c85390922)) (q (w 0x100c4f884fd098e 0x1b0c36f87e50fbe 0x1d2430883e70242 0x3ba2090c5e30bd6) (w 0x262c57185b10572 0x2b9426e813b07b2 0x17ac3a4864708d2 0x29fa0dec1210bc6)))) (q (q (q (w 0x27444c58a791b7e 0x137464043a993c6 0x12241d484690896 0x6f425284a3090e) (w 0x4842f187490316 0x4ec2f18810837b 0xf9e2438d8a8753 0xc3c1af8a7f0986)) (q (w 0x1a4c662813b0752 0x178c09081bd131a 0xa8439b41218e92 0x2e4110829b02da) (w 0x115427e8445081e 0x37c21741bd88c6 0x25f40c5896108a6 0x66c59242218bea))) (q (q (w 0x183c0df82ed042e 0xd941cc83bb0a6a 0xab21d4c5f50c2a 0x26dc123807d03ba) (w 0x1e428441dd8536 0xa841d483c103ba 0x254438d874106ba 0x16543868705123e)) (q (w 0xc6c223893715e2 0x62c539898b0442 0x118c22a86db0bea 0x211c2de84c7037a) (w 0x6f64be86870bca 0x7760088015085d 0xab61f28c7d0b79 0xc6c49b84c70b79))))) (q (q (q (q (w 0x1d043b082ad0442 0x6f435f85970b86 0x11542318a731316 0x1b6c2fa897d0c22) (w 0x13f40c581dd108e 0x4842e041bd8d0e 0x17942e042218bca 0x14e46288c7c855b)) (q (w 0x13f41f285bd0c22 0x6f426183c70d0e 0x88435f8597086a 0xd763a48121108e) (w 0xc6c2de84c71ac5 0x88435f835d0896 0x18440de84c3078e 0x13f43a4884712fa))) (q (q (w 0x6f60908687086a 0x261435f86390b79 0x10d434381bd0922 0x17d441d88470db6) (w 0x4840ee874912fa 0x13ec22641bd8316 0x16f4263853912ce 0x2b9422583c70636)) (q (w 0x2f6421484210b62 0x11a457188490d7e 0x20ec0ee81bd13da 0x17d421a86db108e) (w 0x1844090897d0d0e 0xf8a090c7490316 0x179443641bd86be 0x29e45c886f08443)))) (q (q (q (w 0xf7440d89d113c6 0x2bac65889ff12fa 0x62c4be881b0bc6 0x14ea1aec12107ba) (w 0x2ffa1d4c46308ce 0x292a1f1c74709b2 0x12ee18c8a6d065e 0x142657584d90e99)) (q (w 0x14ee1ee84690751 0x37c22586a3085d 0x1d6452d832f17d6 0xd7409083dd0a76) (w 0x19760c581dd0db6 0xcbc538839f0a11 0x83429046678a8e 0x26dc05a899d053e))) (q (q (w 0x110c2a68c130096 0x2a341e0870914e2 0xf8c18a8309094a 0x62c23484670a12) (w 0x17ac1ae812107ba 0x136418c429f8bc6 0x128c2448aeb14da 0xa7c52a813b094a)) (q (w 0xd7409083dd0bc6 0x9240958eca853f 0xadc09445098bd2 0x14242f681af0253) (w 0x3240944509933a 0x1e4119842f0236 0x132c2a6865d0a12 0x29c41cc87090782)))))) (q (q (q (q (q (w 0x29cc23483dd08ce 0xa7c0ee86db0242 0x370a064c35d0316 0x77452a84ad0852) (w 0x280a094c6db0316 0x142658f8d7302e6 0x2c7c6f4858b1761 0x4a41898aed0aea)) (q (w 0xd741ee8667157e 0x295414f865d0db6 0x15c2064c1210192 0x1f8a090c4d909b6) (w 0x324094c86b0972 0x32606485f50bd6 0xa7e1bf8a65091d 0xa7a1aec64712f9))) (q (q (w 0x25cc03e800d081a 0xbf433c440d899a 0x315c0aa8c748a43 0x2d0a32ec3391832) (w 0x19e626681551d72 0x251c63a81910341 0x197423484670cf2 0xce41e182fd009e)) (q (w 0x137c0c58c8b1306 0xcda0d0c35d0192 0x4a219bc011002a 0x19e62fa81298bd6) (w 0xf7433c41a18342 0xff44c546a38342 0x11a4589813b0de3 0x1a8c0d084cd074e)))) (q (q (q (w 0x19e406484df1916 0xe9c75585d88e13 0x3b1c22884cd1626 0xce438481dd14e6) (w 0x1a8c26f818b1916 0x68433c83d50192 0x11a4487435d86ba 0x322c1ae86a3189e)) (q (w 0x19e4064833909be 0x262c5398b288d47 0x62c64586a303ba 0x19e41ea80c909be) (w 0xd74696835d0342 0x1f8425c88508193 0x2bc634418b8192 0x2c19b41a1801a))) (q (q (w 0xd7627d8a4e866f 0x12e60c582ab0e39 0x19e617e837b14e5 0x98e150826300f9) (w 0x98c2cb80cd1259 0x21ec3f1887d0f42 0x32430a86111096 0x42403085eb0bc6)) (q (w 0x178c14f848f10fe 0x4a41e08adb0bd6 0x19e44c183bd0886 0x11a422a81290242) (w 0x18408489ca84c7 0x172c1e0848f0e96 0x242433c82ab019a 0x1edc3fc8e0f10c2))))) (q (q (q (q (w 0x1854308890311ce 0x11a422a81290192 0xef418d8936853f 0x21e433c84c70b2e) (w 0x21cc43a887710fa 0xe9c14f84550bd6 0x98c23484cd0252 0x98e2f585e310fe)) (q (w 0x4a4131848b1801 0x38a131c5eb0bfa 0x262c52c800b002a 0x262c17f83d50192) (w 0x238c2da88ea853f 0x118c1d3829f11ba 0xf1c22a84cd08d2 0x4a413185fd07ba))) (q (q (w 0x34da131c5eb0bc6 0xedc247829f815e 0x3241fe844f0896 0xede13181290986) (w 0x17ac1db88731315 0x4a4131813b0986 0x98e057848e8253 0x4a62f581290bf9)) (q (w 0x257c1cc8c1f0ae9 0xede4c18c751da6 0x3243f084b310a9 0x13440bc8cde8887) (w 0x13ac2fc852f008e 0x5d4298823d09ca 0x131c65c831b0a6e 0xedc343854714e2)))) (q (q (q (w 0x247c50687611352 0xaac2e387410e86 0x115423184670e5e 0x25f4064861114aa) (w 0x165c22186db0bea 0x4a42de884713da 0x23f425b4047899a 0x131c21a85970bea)) (q (w 0xe9c6c288470d0e 0x27b42fa897d008e 0x11e26681290b7a 0x24a427385051971) (w 0x1ca4396891f0ec2 0x1a1c27e84c70ac2 0xf7421a83a70a72 0x16f42668047078e))) (q (q (w 0x110c2fa897d0c22 0x4a442389ed0b2e 0x38a023c1290d7e 0x306463a8451005e) (w 0x11a42fa80c90672 0x1dc59243b792fa 0x110c36d816d02f2 0x12de30a86328967)) (q (w 0xa8425b84b30bd9 0xee44b384fb0bba 0x296422580c50636 0x2a1c26384210b62) (w 0x133429c83b70d0e 0x110c42386110b7a 0xf541e3835f0d7e 0x11a409d898b086a)))))))) (q (q (q (q (q (q (q (w 0x29542fa86db12fa 0x25f4023846915ca 0x772023c1290bea 0xab402341dd8016) (w 0x38e46cd40478252 0xab62f380468253 0x11e1568733008d 0x260c4af837d0cb9)) (q (w 0x14e441186c2855b 0x1b7c1f285950a32 0x2edc68385d90bba 0x11c24884b913e2) (w 0xdf615084030fbe 0x24a4145835d0b89 0x3143ae87570d3a 0xcd436f84511706))) (q (q (w 0x124430a8611173a 0x165c3f2818b008e 0x362c575418b8806 0xcdc3498a73094e) (w 0x171219ac047094a 0x31f43b087411822 0x18e436f833507ca 0x165c25284910c22)) (q (w 0x1b0c02384a70806 0xc64253818b0fca 0xcdc3498a730946 0xf9a0c5c047094a) (w 0x62c4f88a7f0a32 0x1f941be84cd0fbe 0x1a4c53984a30632 0x11c25384a5066e)))) (q (q (q (w 0x12f409d84ba8317 0xcd625184a50242 0xcde46f843711b9 0x119c47588a10631) (w 0xcbc32a435d88d2 0x12f4023437d8632 0xf5619c8654876f 0xdf447184dd066d)) (q (w 0x124419a813b07aa 0xedc25184a5094e 0x12fc2f380470316 0x257a0c5c647008e) (w 0xf743338983072e 0x1b6c2fa897d008e 0x18e434343358316 0x133419a8435074e))) (q (q (w 0x211c4f684910b7a 0x17d441d89850d7e 0x11c36d81dd12fa 0x10ba19ac7490316) (w 0x2c9403c820b01f2 0x32e413d85c1040a 0x87431b8a2b089e 0x1c3438283e500c2)) (q (w 0x139439c83c10aea 0xc6c1cb839f04d6 0x10a45bc83190b76 0xa842ec85950c1a) (w 0x17d44a484430c2a 0x2ecc27d8847098e 0x26144be833508d2 0x11c0c586db03ba))))) (q (q (q (q (w 0xe7c517820481f3 0x107c1e0831900c2 0xa2c062844f14fa 0x139c38686370d3a) (w 0x17d4023861502f2 0x11a40ee84430db6 0xcde0c5897d066a 0x27ac2ab82330ae9)) (q (w 0x77436d8047130a 0xcdc592818b0bea 0x1a1c42384c701f2 0x2ecc61e84fb0b7a) (w 0xab402386db130a 0x77419a84691292 0x3240c5897d0bea 0xcde3708a8681f3))) (q (q (w 0x11c36d898501f2 0xcd42348949055a 0x62c4be85f503ba 0x38a07cc18b0e66) (w 0x2fac6128a5b1292 0x11a42fa80c901f2 0x3260c5897d066a 0x107c2148b13150d)) (q (w 0xf741ec898b01f3 0x77419a84690192 0x62c4be85f50db6 0x116c3d34047808e) (w 0x62e2f4887e8193 0x5660a781590a51 0x40c08280bf1ad9 0xab65e78c9a83bb)))) (q (q (q (w 0x301219ac513175d 0x6c46a0437d922e 0x261c28984f1073f 0x2c9c1ff8b04876f) (w 0x10a42c943d588d2 0x137407c43d9883e 0x73461740f988d2 0xffe1c283c487cf)) (q (w 0x21fa201c5eb10ed 0xd5c225442f8bd6 0x10de2f58878886b 0x241a221c6190ed9) (w 0x315a251c61d0c32 0x2bb453844a59b66 0x107c2c784ad09f2 0x4842f08d2f0896))) (q (q (w 0xd0c08987e28967 0x12942598d2f0062 0x12fc2f08121157e 0x11c2f48ce51986) (w 0x260422186dc8227 0x2e2c40788150df2 0x107c2568aed14e2 0x124422783e5080e)) (q (w 0x101e09085e11a5e 0xc4089807f1475 0x17a467284b3080e 0x17840908abf094a) (w 0xbbc2ec4113897e 0x2b7c57685890aea 0x44c1ea8b3f095a 0x12fc2f08d2f0242)))))) (q (q (q (q (q (w 0x2cb430d87008227 0x21dc43f87c510f2 0x33943f1886f10d6 0xa42284407808e) (w 0x17842034443805a 0x1142089c1130bd2 0x178459f834301c6 0x186438044078242)) (q (w 0x21fc3e2887d165a 0x1f8c437886b10ee 0x12fc2f08d2f080e 0x3400285e919ca) (w 0x34da089c0470226 0x209c3be440787ca 0x21ac43b87c510f2 0x339408987e310de))) (q (q (w 0x162458f41138bd2 0x17840908b3f15be 0x186c48244a5897e 0x11c00d84b38c32) (w 0x21f430c801a896f 0x11c2f485e110fe 0x11ec25b44a5894a 0x21e429c861b0bee)) (q (w 0x2af43768751094a 0x21ac43b887f0f8a 0x124408987e310de 0x44e2f08d2f0bd2) (w 0x44a23dc0690f25 0x44e2f48869097a 0x81a252c6ef1ab9 0x12e602381791342)))) (q (q (q (w 0x1d3a1cdc39b0edd 0x3343e144bb8162 0x128e251890c8a0b 0x2e822dac36d1571) (w 0x135e26b816309b2 0x16f60238991027d 0x170647f861d11f5 0x34d2282c5050f29)) (q (w 0x34cc73a45c7821e 0x22e43ec89010ffa 0x17d620f8b0a8b97 0x128a2fece491639) (w 0x311c28244a38966 0x1f8c588819a8967 0x1836437887f0f8a 0x1846398851f1c95))) (q (q (w 0x18563e48b1d0fd1 0xdb43e88b1d0fe9 0x18ce023847d0c2a 0x23ec3fb8e450ed1) (w 0x186c2fb4639808e 0x18e2323ce651166 0x1d425c465580d2 0x1e240bc877a8ccf)) (q (w 0x1a1e5978d368cf3 0x2682349c15f1c51 0x12940a046a3808e 0x331c3d344a5808e) (w 0x1afe02387e910a2 0xcfe19f819309f1 0x1ff43fa85b50fed 0x5460e681508d87))))) (q (q (q (q (w 0x1b6e479817910bd 0x23cc42f86670fed 0x1b7e034877c8ccf 0x334023899115f9) (w 0x1fd447887b302f2 0x1c060238aa88dc3 0x2e12382cd5b0fe9 0x1cfc23e41b7836e)) (q (w 0xa6a23ec04706da 0x17d46b24445888a 0x4fa384c11315be 0x11c0a1413f808e) (w 0x50602381408287 0x51209ec0470279 0x11c2404145808e 0x11fe023847e8903))) (q (q (w 0x110221fc047087d 0x11c21d4441808e 0x120e02384828877 0xeca1d8c0470761) (w 0x11c1da43b3808e 0x18d60238634876b 0x27f2386c047140d 0x11c553471d808e)) (q (w 0x1cbe0238ace8e5b 0x24ca399c0471261 0x11c3364737808e 0x1cfe02387648cdb) (w 0x254a3a3c0471591 0x11c30b4749808e 0x1d360238b388c2f 0x334a07ac04701e9)))) (q (q (q (w 0x11c3af474f808e 0x1d7e023893c8eb3 0x25023b2c047178d 0x11c5574769808e) (w 0x1d8e02387628edf 0x2423dfc04715dd 0x11c5984091808e 0x1cf6023873c8f83)) (q (w 0x38fa0ffc04703fd 0x11c73d47df808e 0x156e023855a8fcb 0x4923f8c0471d31) (w 0x11c3814125808e 0x203e02389548e07 0x3aba408c0471729 0x11c50c4815808e))) (q (q (w 0x211e0238e029047 0x6a424c04716c5 0x11c1f9401b808e 0x4de023813687e7) (w 0x2bf246ec0471329 0xa46824047808e 0x243e72a874891fb 0x1c72488c10f0b79)) (q (w 0x1bbc240492582f2 0x231c1a28b3b06ca 0x24ae087889d0c26 0x31437b8951027d) (w 0xd945eb8a5d0902 0x27ac07a46f78c26 0xaf40bc8ab5125b 0x10a46e185d910c2))))))) (q (q (q (q (q (q (w 0x13a40b6851f0632 0x18462386610e0e 0x2ecc27d86130782 0x24ac37b83bd0636) (w 0x1fe43ea810f0f6e 0xf742488a8111aa 0x22744c28bb511ea 0x1424430492f91ce)) (q (w 0x211403e8179001a 0x5b4497839b0466 0x311c330870709d2 0xef41e0831b00c2) (w 0x43c49589490dee 0x23d427d87b70ff2 0xf743098bb51766 0x2a0446a87d50922))) (q (q (w 0x1426473889d130a 0x14242348a6914f1 0x14261ee889d11ce 0xc6c03089dd0ff1) (w 0x184c1cc83bd0782 0x126c49543bd87ba 0xe0448587f90faa 0xef458a881b11aa)) (q (w 0x29e422a88c70f6e 0x2b9444e88e714aa 0x21ea1dec3dd0a12 0x1d9c52a45098bca) (w 0x11bc65d851d176e 0x23721dec3dd077a 0x37fa37bc613019e 0x26c418d88f50a26)))) (q (q (q (w 0x1e3c034861313ba 0x1edc06783bd116a 0x35fc47a47678ff2 0x206e22a88e70646) (w 0x144c5db834109ed 0x69c31488f502da 0xd9c2648019006a 0x23942df8559165a)) (q (w 0x22d4034890b1042 0x33c2208707085a 0x17ac46a40198dc6 0x1c44338801906cf) (w 0xecc1e4866b1366 0x116422b881b076a 0x1a444d88e508aa 0x1edc1de88b50f1e))) (q (q (w 0xd9a00cc5090ff2 0x21ec00c8767021e 0x198433189c312f2 0x184c06781430cbe) (w 0x22d43c780690f6e 0x1c2200cc7f9077a 0x2edc5da83679502 0x239c463846915ca)) (q (w 0xef42848019113a 0x147c36440198faa 0x19c615e8bdc8793 0x19c455a82db10f5) (w 0x64548846d0792 0x38a364c89d11ce 0x2c1422884011a7a 0xc8c0bc88c701ea))))) (q (q (q (q (w 0x11b445a889d11ea 0xc6c622831b10c2 0x25e414583b302da 0x50c33086630c62) (w 0xa8443087f9019a 0x2ad411a82f1172e 0xf8430983c90ce2 0x239c548846d0f6e)) (q (w 0xef445a83c7113a 0x1fe200cc0190d92 0x22d43c7801900d2 0x2d341e44019877a) (w 0xe040b0851f057e 0x1c2c373843e877b 0x2b6409487e08d93 0x167409085208253))) (q (q (w 0x15e22cec46907ba 0xb6c12a457989b6 0x95617882691d46 0x1304388c1f10ae9) (w 0x3a8a3b3c235172e 0x11142c9478f8492 0x147c3b3878f088b 0x179c2df82b90bae)) (q (w 0x389c30687549037 0x20862f485e70c26 0x208411a82ed0dfd 0x175c5e18a910a3e) (w 0x30b405682ff1412 0x17842f384cb0b26 0x13046ab40ad88d2 0x2b4410c5d30dff)))) (q (q (q (w 0x17a440a8118815b 0x34c46c789bc8233 0x46407a88158466 0x4a421d86e912a2) (w 0x28242eb851f0982 0x184c43680ad1042 0x206c2f4846908aa 0x7c417140ad8996)) (q (w 0x9541788575049a 0x1efc42541198bd2 0x1d5408c821d049b 0x175c28f84c1102a) (w 0xf942c988211412 0x16fc265881b015a 0x3802056c5e90bc2 0x2b605685130dfe))) (q (q (w 0x46618f82fb0669 0x39b467a823719b9 0x17342d485e10bd2 0x2e9a056c0ad0ba2) (w 0x17a44344255846a 0x2b605684dd1aa6 0xc7e056846d0985 0x1f8c43586df0249)) (q (w 0x2c7c09485e70bd2 0xc3c1858a5507aa 0x11b42d3831f078e 0x3d2056c019015a) (w 0x1846cb816d0432 0x25e449d8cc909d2 0x49619183c70c26 0x35c41a28005195d)))))) (q (q (q (q (q (w 0xcd628e8abe863f 0x1fa21eac9930881 0x1bfe45388511566 0x23043f98ab310b5) (w 0x5e43ee86e88eab 0x1fcc06987e10882 0xf8419a47bf8c26 0x6426e80ad0bc2)) (q (w 0x1d5419189fa866b 0x85407a8cc10dfe 0x1c006819d00fe 0xa8418f823b12de) (w 0xc2c1ec886d0252 0x7c42568b9705e2 0x8d42ba839b199e 0x132c2f4861302ca))) (q (q (w 0x85655f84fb167e 0xbbc2ec85a919b9 0x137410a85570aea 0xcd405685e10792) (w 0x2a4469b80190bd2 0x4c007816b1c86 0x34541e484dd0012 0x642ec85890b4e)) (q (w 0x16261cd84ac863f 0x17642d3831f046a 0xc7e00c80ad0bc2 0x107c26586870b25) (w 0x8542568b3f0b4e 0xcd41e484dd097e 0x8d41cd831f0572 0x85605680190bc2)))) (q (q (q (w 0xf6418c82ef0735 0x85423a80e902d6 0xcd41e484dd063e 0x179c00c80ad1a2a) (w 0x391c3e240198032 0x5ae437886b10ee 0x6605684bd0031 0x2b67258dd515cd)) (q (w 0x198c3ad89790761 0x8563098143101e 0xc7e3ad871d0fd1 0x49419186e50881) (w 0xcd6015819c824b 0x9321e4c5eb10e5 0x130a126c21d0bd6 0x27e470644ad9502))) (q (q (w 0x254438381430fc2 0x21d466486cd0d8e 0x184c436812910d6 0x130c1e38cc10ffe) (w 0x21a45408d5314aa 0x1b2470645938af6 0x201406a84c70646 0x1e9444a88831cc6)) (q (w 0x1a1e0058011002a 0x50c364cdc90fc1 0x1ba437289511276 0x21d43098323087e) (w 0x13ec660812910d6 0x167443686871a1a 0x164c22a846d08d2 0x17ac1db824d1ace))))) (q (q (q (q (w 0x642bd84cd0702 0x93630980f50792 0x21b43f18ea50f41 0x330443a886b0c26) (w 0x13342f584550232 0x184c07a80190af6 0x2b9c1358dd28233 0x164e15c8ee3163e)) (q (w 0x3c40ca840d0781 0x148448b851309e2 0x11a408c83dd0b3a 0xe04126859308da) (w 0x15ec26683bd0bd6 0x2952078c3c90032 0x33cc48b859d1502 0x191208ccd6707ba))) (q (q (w 0x10840c7807f0096 0x2e5c58f8d93148e 0x1fc10c424d8572 0x14860ce8d91081b) (w 0x21b4435812510e9 0x175427d83fd0252 0xe0c24783e50842 0x93429080051b4e)) (q (w 0x130c189867119c6 0xef42f58a811aa6 0x4646b380190af6 0x4961e480f10466) (w 0x8641e380611991 0x2f3c58f424d9c4e 0x25ec126819d172e 0xc8c27d84e50e16)))) (q (q (q (w 0x220c7318a7f098e 0xc2c09d8887112a 0x17ac1c081250016 0x46400c857b077a) (w 0x4961e480f10466 0x3941cc8bc304c5 0x9a42ba829b1436 0x33d454284c1097a)) (q (w 0x2e5c3b38e9f19c6 0xe041de85eb0572 0x389a126c4690466 0x952131c2330982) (w 0x6740058a851522 0x494236824d04c6 0x642bd83bd0bd6 0x49607882330792))) (q (q (w 0xff422781a11a6d 0x2bec5408d0d14f2 0x13c40c8830112c6 0x359c08c81250a26) (w 0x13341e480f10466 0x34da078c0190af6 0x1fc57d8125801a 0x84c10b84cd0326)) (q (w 0x19c457f8ccf0842 0x15dc1ce8d0d14f2 0x19244b88cf30602 0x375c6b383810a26) (w 0xe040e485ec8343 0x9564bf89bc849b 0x85c1268a851a32 0x6846eb819d0056))))))))) (q (q (q (q (q (q (q (q (w 0x9520d0c3811a82 0x93467181d3057a 0x35040d08d910426 0x338a0d0cdd70702) (w 0x85a126c2bf057a 0x682131c2131a76 0xe0e07880190af6 0x17c006804919d1)) (q (w 0x17b40b282db03e6 0x3c41c0857507be 0x22e2024c0190af6 0x270c3f883b101e6) (w 0x17e33189790cbe 0x22e445483ef0c29 0x2c8c46140f3914e 0x332445d41f386da))) (q (q (w 0x17c07981f3119e 0x197c33189c312f2 0x1fac4ec87be80bf 0x1eac2ad88548a43) (w 0xb3c1d881f30476 0x270c4bc810901e6 0x50c32f866300be 0xc2c58281290a42)) (q (w 0x17b44cf8a7f0842 0xf742b484c11b2e 0x642bd8613078e 0x215202fc0f10702) (w 0x7ce46788bb1b92 0xfbc3e58b2d1185 0x148630985cb0c66 0x1b243f945939a12)))) (q (q (q (w 0x3cc0f985930fd6 0x197c33089c30e0e 0x1fb41f787be8b27 0x4a42c981430fd6) (w 0x4ec2fa45938c26 0x33042c98ae516f2 0xe121a1c57b0686 0xf0c1e086cb024a)) (q (w 0x1f40258d28824b 0x107c0928d7114b2 0x295448b837d0bda 0xe0400c857b0686) (w 0x49630980f501e2 0x1c72c8ce90bd9 0x15dc27d85d3024a 0x7c417882a100be))) (q (q (w 0x13344c380490a9a 0x642bd816502be 0x375c6b380f10702 0x126309838301ea) (w 0x50a02fce370985 0x204c19183ef07aa 0x18047458ceb0ea6 0x184c7258c930252)) (q (w 0x18321a1c57b077a 0x21bc1c0861307de 0x7d4660834310da 0x3412c8dc48687) (w 0xe0c52381e100fe 0x8cc67189bd14d6 0x2824309834301ea 0xd0e2bd83bd01e2))))) (q (q (q (q (w 0x15ec07883810bd9 0x2b4409f437d8032 0xc8c58e87ce8b27 0xfbc21680f31bb2) (w 0x29f44de8c488b97 0xab4003800d0e12 0x10842078a911aa6 0x4ec2ee85d90a26)) (q (w 0x11a41c08bb709ba 0x4ec2c48d52855b 0x81c1d9875a8b13 0x174e309898912f2) (w 0x2c7a2fac4cd130d 0x8cc1c185890852 0xe0452a83dd0242 0xe0c07a460181e2))) (q (q (w 0xa84177828b02f2 0x184c4678b05055a 0x642bd8bb70276 0x215406684690702) (w 0x183607887ab0fda 0xbbc26681a1076d 0x11a41c085130bba 0x1a6c4d581428343)) (q (w 0x184c454860d00d2 0x1e1400c857b0342 0x1eac3f68855019a 0x249c274460d81e2) (w 0x5e418d84fb0286 0x3d43458bb300ce 0xf744a4860114aa 0x215406688cf0c1a)))) (q (q (q (w 0x184c3d587850fda 0x68423484dd0702 0x183607880190af6 0x17c2278ac51a6d) (w 0x17e23482ad1926 0x29dc1cd8ccf0249 0xa8415e82ef05d6 0x29545d984fb00be)) (q (w 0xef41ee89490c02 0x11a41c08bb709ba 0x642bd837d0342 0x38c20c405f81e2) (w 0x1fd424d847c824b 0xe6e3de87fd0fd2 0x1d6c1b686e110b9 0x856309880f042a))) (q (q (w 0xc6c2e986630965 0xe6c10a80c508a2 0x49468c8049037e 0x10041c180f51982) (w 0x354c15082ef078e 0x1c241f282ad15ca 0x684306805f160a 0x137409d80f10c26)) (q (w 0xe0400c857b176e 0x37a412a405f88d2 0x3b8c39881730c22 0xef426e805f0572) (w 0xdf400c857b08d2 0xb644de8ac480bf 0x35cc04580e50026 0x11e450481af0536)))))) (q (q (q (q (q (w 0x7ca092c2b9030e 0x19844e187070a42 0x5ce30981430cbe 0x1fcc06989f90e71) (w 0x5ce0b987eb13b2 0x15ec1c383a10922 0xc7c2ca861301ea 0x17430980f51982)) (q (w 0x15bc2b583190786 0x176433886cb09f6 0x3c41c08bb70bba 0x87402f81250252) (w 0xef4009801505e2 0xdf464980190af6 0x686006807d1412 0x15ac1e183870741))) (q (q (w 0x1f2c24d852083e7 0x270c37188111176 0x184c0a1865f0cc2 0x1fcc5b887f484ab) (w 0x14dc12a87eb0fda 0x956660831f09ea 0xd640f983c30ae2 0x115426084bd14f2)) (q (w 0x4a407883810342 0x184c07a805f024a 0x15ec00a82f1043a 0x324c02e8a090032) (w 0x17d4006807d06fa 0xef41be805f024a 0x95202ec0190af6 0x3d409485710d16)))) (q (q (q (w 0xd6422a80190c26 0x9dc34583428343 0xd6406181a10b9a 0x3c41c0846d0982) (w 0x17d402e82f1043a 0xdf402f8125077a 0xc7a02ec0190af6 0x1a2c2488cc102e6)) (q (w 0x184c07a857b0986 0x1b2c27d856f0b2a 0x1745db85dd0bb2 0x4a407883810bea) (w 0x15ec1de805f024a 0xdf4178821d0032 0x1472c8d2480bb 0xdf464980f100ba))) (q (q (w 0x1fcc4fc84ae80bb 0x2302061c57b0fda 0x5ce3f58853124a 0x19843718c211429) (w 0x5cc06181430e3a 0x38bc3c241738c26 0x184c061806711ba 0x6865a887828187)) (q (w 0x33041e1831b0185 0x13040b980610342 0x9ac70085d908aa 0x87402e823b1d46) (w 0x4a407885bf05e2 0x184c07a805f024a 0x15ec1de837d1926 0xfbc588405d8032))))) (q (q (q (q (w 0x33ac36c80c3903e 0x31044098e8b1056 0xe041de805d05b2 0x15ec02f812501e2) (w 0x1761be8c930032 0x174c66485cb119d 0x198c3ad89c312f2 0x184c0a1880f0cbe)) (q (w 0x5e431a820682e7 0x5cc3f087f301a6 0x13042bc40d38c26 0x1faa0b9c4d909ba) (w 0x4a406988bb042a 0x25c453b8cc1071e 0xa8400c81bf199e 0x3a471e82ce81a7))) (q (q (w 0xbac0b980d30092 0x17415f82bd05de 0x3c41c0861301ea 0x15ec1be805f024a) (w 0x8cc1c140498032 0xdf402f81250092 0x20aa024c0190af6 0xaf402ece670c36)) (q (w 0x28244bf405f857e 0xfbc2fe40d385e2 0x234c3e987f7118a 0x350a078c6130c36) (w 0xb6406981738c92 0x124109805f05e2 0x244443240d38bca 0x3c446c87d90ffa)))) (q (q (q (w 0x34c56582a10bd6 0x84c030816d0bca 0x4a40248613042e 0x217c06188c481a7) (w 0x186c46987d30fee 0x17c16382f08187 0x12406981c90bca 0x240c30d843c81a7)) (q (w 0x50a069c04901a6 0x195446941f380d2 0x1f4c3fb878d1166 0x34a10ac6130c36) (w 0x186c4c040d38bd2 0x399c00780130bca 0x956117822b19b2 0x115426186711315))) (q (q (w 0x1b8c23f8c210922 0x197c33088b91386 0x240455183ef104e 0x1e4c3fe88cb11b2) (w 0x273c45287d90f76 0xbbc50486131216 0x186c061890284ef 0x236408782768187)) (q (w 0x17ac06187d90ffa 0x17a409481f50bca 0x34c1778a0904aa 0x19c0a140c38092) (w 0x956014872281a7 0xeca13bc16d0e39 0xe7c68742ad9226 0x370407a431f8a26))))))) (q (q (q (q (q (q (w 0x7ca1a1c21d044a 0x360c2ec4383818a 0xe0c14e4387856a 0x1a3c39a816d12a2) (w 0xa0a1c1c0751996 0x14745f2438f848e 0xeca1cdc5dd0bb2 0x9ac5ab439f80ea)) (q (w 0xeca1d0c29b089e 0x36940a143bd93a6 0x39221ec0670833 0x1a9a23ec005001a) (w 0x2b02052c415014a 0x7bc55d4405880a 0x254433641ef962a 0x12ce398801a895f))) (q (q (w 0x37ca27ac9a90e8d 0x18c4446451d801a 0x89448e45218cc2 0x274c6ca45719642) (w 0x172e03c81528af3 0x23f407245d39c5a 0x17f6107864e8beb 0xa6c0c7824f029d)) (q (w 0xfbc3804601853a 0x5161ea81448c1b 0x120a1eac4c711fd 0x24ec5e646118dde) (w 0xc6c03089dc8c2b 0x3d2319ca8d0782 0xef40f94635840a 0x30d21dec61300d2)))) (q (q (q (w 0x1e46f74645809a 0x19560e781d3000a 0x1a1e48b8cad132d 0x3d2353c3dd0241) (w 0xe5c26146c98426 0x184440f46e1870a 0x1bd46ae4611821e 0x1bfe28983008dcb)) (q (w 0x1022384c0cf0779 0x274c58c470b9aca 0x181c2ba47238762 0x144c1808afa8e6b) (w 0x4400a80168603 0x1ce61918708802f 0xec23aac5e510ed 0x12444bc84c3078e))) (q (q (w 0xdb40a084a50cc6 0x1efe2f287c48ecf 0x21aa3eec5e510dd 0x19c0a047f18bca) (w 0x21d43ef884a8fff 0x20561f7847e900b 0x206e43d89c510dd 0xcc1ffc00507fd)) (q (w 0xd5c277481f97ce 0x186c45c435795f6 0x211623785249043 0x17e244dc6e70881) (w 0x32243a344f589ea 0x120c7378e52913b 0xc744e184970926 0x1c9c3a3876d064a))))) (q (q (q (q (w 0x364403f48dd86da 0x1d92472ca05030a 0x14d2267c4d5099e 0x237226ac149029a) (w 0xfbc39384cf05e6 0xdb43a3871b09aa 0x1356087876e899f 0x39aa393ca8b0c2d)) (q (w 0xb6c409476f857a 0x1c7c30b48dd85b2 0x14e430d84f491cf 0x85c19a821289eb) (w 0x186c094870c866b 0x20dc0d087eb1a4e 0x95a47ac86d08ba 0xc6c3af48fd8172))) (q (q (w 0x244e0c98e2c9223 0x1fac3e584d501d9 0x214c3a489ab0f52 0x30c46447a990da) (w 0x23d643688f50c3a 0x23d43d482e70fd5 0x5043f547a990a6 0xee427948f58212)) (q (w 0x145c0c482190aee 0x3432279c813199a 0x14564c284a90a2a 0x2aec0e483b9042d) (w 0x144c2778ccd09e6 0x2ebc15e84f39192 0x144c44385d715fe 0x13cc5be491d9192)))) (q (q (q (w 0x221c2e88271176e 0x307c1e044f39192 0x5945218cf517fe 0x393c5d78b07084a) (w 0x221c436891d09e6 0x144c2788221117e 0x13ce3d488c51192 0xa1c11d88f5059d)) (q (w 0x84c0b6821700c2 0x1d2c4a8869d0156 0x23744de82a10b8a 0x21b4465861910a6) (w 0xd5a2e8c7a9118a 0x13ec2bb84ef0772 0x221c10b8c3f0ba2 0x231411987a9118a))) (q (q (w 0x8cc46243578f52 0x1ccc4a145d18f52 0x1d0405587328e97 0xb1c4de82a10b8a) (w 0x174467a84fb0c32 0x13cc70d83570392 0x232c3d488c510da 0x33dc17843578442)) (q (w 0x46c67a81bb036a 0x13ce11985bf0392 0xcd4131815f19e9 0x21b427985d18466) (w 0xd5c11087a9118a 0x23d64bd874889e7 0x350412688dd05e1 0x174411988bf0392)))))) (q (q (q (q (q (w 0x231443684f31192 0x13341ab82210f52 0x22ec1b688c286af 0x1e0c03583b10bd6) (w 0x229c1e3874912f6 0xd5c41b8d2710da 0x13ce3d488c507ba 0x174610e8e870405)) (q (w 0xaf445fcbbd1191 0x204c46e82f10542 0xbc470d8a30923b 0x247428f81bb1192) (w 0x14dc2b588cb09f6 0x28e41fa80ec923b 0x289c4c3823f1192 0x1f7c0b781771182))) (q (q (w 0x204c035825b040a 0x8d411b85d10f06 0x221445e886d043a 0x231c3d488c510a6) (w 0x1cec3368637099a 0xd5c41b8d270e7e 0x131c4eb88be81db 0x17ac45d836d0a5e)) (q (w 0x14dc48e8acb0542 0x3b42bb857509f6 0x231c3d488c51196 0x1d443a088c309e6) (w 0x349c30b871f0e66 0x17944368357114e 0x307c68740ed90da 0x2ffc18683c1068a)))) (q (q (q (w 0x3b4443886d15d6 0x13cc3d488c50aee 0x386c3a540ed8442 0x232427d83571a4e) (w 0x237417882a10a26 0x1ea446280ed0a2e 0x88643685e510da 0x1fac0d08e410285)) (q (w 0x1d0431b89510b8a 0x386c46487330cda 0x21b4110821d0bca 0xd5c41b8d2710a6) (w 0x3b428988c909f6 0x1cfa0d0c7a9118a 0x231c4618e730e0e 0x3b427d81a11182))) (q (q (w 0xd5c41b8d2710a6 0x186402488c881db 0x21b4076845d0343 0x1c9a076c7a9118a) (w 0x17a4076422186da 0x271c3fd40ed90da 0xfbc1b68482868b 0x1fa43f687f50ff2)) (q (w 0x13ce5c0898486af 0x1c8a1bac38b06e9 0x192c08145d180d2 0xfe4050809b027e) (w 0xfe62cb87628137 0x116c2538e450ded 0x21e2325c9050946 0x192c39887238186))))) (q (q (q (q (w 0x1ed41ad832f118a 0x1c8a325c4bd0636 0x10a42518b1f01f2 0xe5c3258319130a) (w 0x1fdc4718899097a 0xe5e0c1887881f3 0x904251464b8fee 0x1bdc46284690483)) (q (w 0x3e426184550c96 0x22cc1e083c30636 0x1ed403380691086 0x1841e387f70f1a) (w 0x234c722848081f3 0x4c2391c491094e 0x1abc393c0c1082a 0x10ec4ee83890692))) (q (q (w 0x231422a8a79019e 0x1c8c30f8ae50986 0x226447088970bde 0x16fc3da83c711c6) (w 0x195c3c680570482 0x1984371865f1386 0x184c3e9810d0282 0x23a3a5c7f701f2)) (q (w 0x24e40ee80370352 0x4c416982d50182 0x238440e8897026a 0x4d621b88d2811f) (w 0x126c09a47a98902 0x1f4c3fb810d0f52 0x4d43a58906826b 0x4340a0865f1386)))) (q (q (q (w 0x1f4c3fb80f90c26 0xd3c1a489dc826b 0xe2453c84c28e97 0x204e1e388e31132) (w 0x40421d80890e4d 0x204c35780c108ae 0x2b9446280cf0e96 0x225c483861f0e46)) (q (w 0x1f4c3c683c711c2 0x195c12085bf0f6a 0x1b8c326865f1386 0x3e430981410cc2) (w 0x33c08047238fee 0x2b9426188c508aa 0x33c22b81009027 0x1f4c24e87a8906f))) (q (q (w 0x184c0a0865f1386 0x23ca429c7f701f2 0x2f428c862d064e 0xa8454081010bba) (w 0x23c54788d30112 0x114424880c50902 0x23142308ae508d2 0xf1c4718899103a)) (q (w 0x16fc3da87d30f1a 0x197c4e18657026a 0x198c32186610c9a 0xc1437586b10282) (w 0x1b441e986c10636 0x90439188530cd6 0x1fdc30988e1112e 0x2a0440946b181f2)))))))) (q (q (q (q (q (w 0x2c742ee88d30a32 0x3fc22a84310542 0x33c47188990202 0x4c42f8812e81ff) (w 0x188405e80ff0112 0x1b0435883250e9e 0x26cc36883d30746 0x238440e88970cd6)) (q (w 0x1ed43e9878d078e 0x197c4e18657026a 0x198c4bc86610c9a 0x1fdc07c86130282) (w 0x3fe120872310a6 0x1244540848111a5 0xd1c3a588c515ca 0x270c1e388e31132))) (q (q (w 0x1ea209ac1410cbe 0x270c09a80ff071a 0x3e430981410cbe 0x3fe12087b50fee) (w 0x1a9401a80c1106d 0x4d636786d30c42 0xb4e16982d50c75 0x3fe3fb839701fd)) (q (w 0x234c6978abd1ced 0x240a16ac4910fa6 0x11cc2f38379098e 0x22cc1d284e505aa) (w 0x16fc27d85230726 0xb56479838b06ca 0x22442ea86031a5d 0x146416a4379861e)))) (q (q (q (w 0x197c4e180ff06f2 0x192c0a086610e0e 0x130c3fb80f90c26 0xb56120846f078e) (w 0xc1433784ad0429 0x225c37b845508ae 0x1fdc471889911c2 0x2b94234836686f3)) (q (w 0x22641bc88c5071b 0xf2c1d285bf11c6 0x1ed43c683c70746 0x192c07f838b0482) (w 0xfc458e437985aa 0xf4c35681350c3e 0x40209ac6130e96 0x30439384130112))) (q (q (w 0x17fc74282d2872f 0x40429581a3017a 0xd4c27484e5151e 0xe5c6548351069e) (w 0x112c227831b018a 0x241c19b83e50af6 0x12444c2859508fe 0x2314572846915c6)) (q (w 0xde41ba8377026a 0x238440e889711e6 0x1e341e388e31132 0x9042df87b50fa6) (w 0x270c32b80ff0716 0x1c1c326865f1352 0x184c32581410cc2 0xd4e16a87f701f2))))) (q (q (q (q (w 0x1d2c45989831189 0x23121bbc3c70796 0x22cc1ba8983026a 0xf1c470881d112e) (w 0x16fc3da87d30f1a 0x3fc1c583650482 0x1984326865f1386 0x3e4309864b0282)) (q (w 0x18e209ac3530fee 0x234a1bac7d308e6 0xc143378375095a 0x231437b845508ae) (w 0x238c44c88e1112e 0x24e21bac7f70c26 0x40402c81a3017e 0x1bac230808f151e))) (q (q (w 0x32c01a8629060a 0x11fc48184b107da 0x26144698113120e 0x10b457284911502) (w 0x4d41d183a506ea 0x225c16a835306ee 0x238c44c88e1103a 0x1ed43e9878d078e)) (q (w 0xe2c1b282410b7e 0x197c4e1865701fe 0x198c32186610c9a 0x3e4309864b0282) (w 0x17ac10a408f8fee 0xddc1e983a310f2 0xe2c1b287b50f1a 0x1fdc07c861301fe)))) (q (q (q (w 0x1aac30f86b90d9e 0x34ba05fc2410b7e 0x2314572838d0bd6 0x4c4044883710f2) (w 0xf2c35280c1093a 0x226447088970746 0x195c3e983c711c6 0x504330864d0cbe)) (q (w 0x2262f780f90c26 0x26c2ff81a305a5 0x234c264847f0a56 0xcdc54085950af6) (w 0x2b942348ae30922 0x1d2c27484e5118a 0xc0c1a8834f0692 0x23cc04483d3068e))) (q (w 0x187c36785ef017e 0x1aac35c867b0d06 0x2264470881d0d76 0x1f4c3c683c711c6) (w 0xe2c12085bf0f6a 0x197c4d489c301fe 0x192c0a086610e0e 0x2263fb80f90c26)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16912924735),(1,163424407602926079720237907974),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,13087326224),(12,136905371951218),(13,16644497536),(19,968376736571383955),(35,10551893428620440625174),(36,16712081537),(38,114363102224523),(46,9298239976027773534337),(47,9298280541410641150081),(50,82209907568657337390530567),(59,68915671633582329186009230),(64,15680295474736128458800),(65,131949784834078),(66,113812541128838),(67,516126),(68,1490823426712928337),(69,68915671629080378624761991),(71,12175932023484889833482),(72,4612231017210392854588),(75,69823878671843590791422127),(78,1085494518218088463),(82,16617236416925606785221221818539524102),(84,127242468005662085500534803),(85,1974335),(86,5050919227134547044952727841259688),(97,9187442421844166434945),(99,837765747488931879),(100,927808049665204302),(104,133056410730662),(105,10551816859179364302865),(115,14362787991),(116,1026919683100868776),(118,14362787926),(119,12550373406),(120,72543592921135134993702926),(121,104581381537580953562406990),(122,11677450286),(124,1080934836585766927),(125,977390530680995974),(127,1080934836585766986),(131,1121515614361501830),(136,6936818046012461760659),(137,1094496220117393614),(140,9187564041576577097904),(141,76171477306276163790143656),(144,16175112400),(146,9187568552322694340791),(147,132506990534825),(148,14362787863),(149,1135039609732260009),(150,1089998115900416169),(155,2454456315757160028090016435716110),(157,14497276099),(158,1288046537603203086),(159,1288063580369010710),(160,1288063580369010702),(161,1288063580368977934),(162,215426352397781678270938529806),(167,873790146729820294),(168,7158178969948368552070),(169,873796743799586950),(170,124804368777350),(171,14905419600110310195234),(172,614090803558139176332473483398),(173,873793445264703622),(174,873797843311214726),(181,65894058065275770743545870),(184,16980517096),(185,623997044361407765968426705063),(186,13208413748962376736809),(191,76472970643693054673150124),(192,10847144907794660253702),(193,1080966722422562843),(195,1121528810917257389),(197,16913424508),(203,819750800968704134),(204,2454456315757160167711500891529233),(205,1288149352678146095),(206,1035927981128999046),(208,1085485166598529110),(211,7302553858654636807934968194465862),(215,8412557571359201657000),(217,98967590600720),(219,76473745663680668939722921),(222,76171514204273410609627340),(226,1342097980676988938),(227,1342130966025822218),(229,8486331036855090684078),(231,102266259734699),(232,95669055742090),(233,102266125508746),(234,584369360696313373854480572554),(238,25577393810344079191474197003519500690074068238353),(240,101167351849095),(242,7674777890850203615367),(247,1121528813870252205),(249,10551893428619366809617),(253,136353804664921),(255,4722645732437975711782),(256,132503769112745),(272,38689611206323248063561770),(273,13577348635934796931113),(288,136355549028464),(289,1378164161628233746),(294,9187505471139035340972),(298,1089990971020664967),(299,1089971177462849682),(300,1089973376486105234),(305,8597218666330316988586),(306,8929197027406663696571),(315,6161428719241707831310),(318,9298262511619103187123),(319,69823878640316744065187990),(321,968375087236792467),(335,7969961829223346954391),(342,100953275899579284265820174),(343,968376736504135827),(384,75264524642109967228846280),(399,76171514199764862173143209),(405,12027664488512367419398),(406,12027736546106405347334),(410,8486322025807343861928),(411,5111783787408652626005326196048072),(414,1040455772629491847),(415,1040455773166362759),(416,963883583378350214),(417,571986937841323036501860556817),(418,138555109154846),(427,104581012602695073338212378),(428,1035947225669755014),(430,977399330868134008),(431,1135044011537080521),(435,569521334997426736627015286978),(439,68915671597550781978534031),(446,136905372418177),(448,16980582641),(449,2051917666227343558336117479131311293713342481),(450,119860459298954),(451,1121515066753458342),(454,616563661211430903971785015490),(455,968375087236817043),(457,8855486620551492485288),(461,616566985757439349450776002744),(463,12322785372643577421855),(464,623995835435480081990893887638),(467,74962330121229603585056975),(468,5132063720829625326870345192964290),(470,131944684052510),(471,918844286824349742),(472,1504246261309063182),(473,1504246261309030414),(474,1504245711217672206),(475,76171514199764864320585902),(478,38990809517446439962329105),(484,1876187),(487,122407908650548009959440401),(490,1116958686003912803),(492,1094498969097773234),(493,1135039611141693582),(497,76171477306276165937881288),(499,69520134529876093897367686),(505,846824135369716858559388114966),(507,12470404365078758055954),(508,38690238458685345057439806),(509,8597020504648110669993),(511,8043712773423704948871),(513,1794154),(514,8523382168583599734931),(515,972895729227022419),(516,1089990970954121427),(517,981902380739747986),(518,7600851288121161105542),(519,1089990970819895442),(524,18740121303150102636052494),(525,124523639479311455545344020),(529,8892326058356624605360),(531,1040432681274720431),(535,16913227900),(537,12550094864),(538,972895731106586825),(539,16107921520),(540,12618090910408166268998),(541,1540279456911474710),(542,18740121303150102636052497),(543,1540279456911376406),(544,1540278906820018198),(545,118761685377159),(546,604188189753717388217981264050),(550,9298280542513306984628),(558,117660294545494),(559,111829881547431942942285874),(565,9187568539678377894089),(570,124806650757288),(572,1121529364296949929),(573,1134975281120141327),(574,14362534027),(575,1558296054712647706),(576,1558296054712582170),(577,1558295504352788506),(593,138555110064257),(594,264946977058585755172072538126),(598,8412701704691165757634),(599,19261292606),(601,127557845835904),(602,916151800548492188689950965810),(603,136355549470845),(604,38689426536200734379425806),(605,102266997989527),(613,1884387),(614,1982691),(615,2596457949037800486361735711146015),(617,2535581007851665260734022372622370),(618,10551947467966604615705),(619,127008962429102),(622,16711983320),(624,127005338452137),(633,76473450484243694521737410),(634,4612208498113751007292),(642,100057638731799),(644,16980525170),(645,66195846802871445708161179),(646,13282160193960348811304),(647,13282196222757367775272),(648,13282196226605859799080),(650,76473450461725696384843952),(654,873795096478441611),(656,10588822942266880737311),(658,1080992019110232232),(659,1117020816129196200),(660,9150666051479267508390),(669,626470506145563414439608836290),(674,284753715345052500267926495246),(675,74962293182698311858643142),(679,5132063720829625326864846963671234),(680,119859250700381),(681,138554573168812),(682,131957301805227),(683,138554371711148),(685,2066283061724846432270),(694,76473487377727441545355410),(696,11142342353119804121105),(700,86744596985428897320542222),(702,316947410474810426097557692478),(708,623994625993160641048942903472),(710,9187451444436852465814),(712,1085468127255675049),(713,10552375329724494503958),(718,9187564042676088807631),(720,1035930176594993251),(721,72846193301955953345216706),(722,1139547611231748280),(725,8486466158036507517062),(730,109412398870107956041179215),(731,12766074691113890070554),(732,109412029908202684592807978),(733,1135041812513849524),(734,18740416487081879984619542),(736,136355549028458),(739,264946977058585755172072562705),(741,62569069307998209462886534),(743,139100301918376),(744,24181431311156688969744401),(745,512565815771121345115649622159),(749,1121523865061097589),(762,7896030718498174066834),(766,65894095012852750739628170),(768,58639802162356030840946826),(773,2072805),(774,38689869393186286123597850),(776,27506272499037494252396573),(778,15680250435441118732358),(779,28455206974),(783,1819525176280154224),(784,14351864145614343323654),(785,8486466158039661658246),(786,14499438098204019736582),(787,15052930516600733884422),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,4888575760105759336393084170919961),(794,11142617080943813640206),(795,3547439),(796,4868318084516593671047869936934926),(797,14315123789751604543522),(798,14499591230488700059682),(799,9298280542513306992820),(801,3481873),(802,1139525068826968235),(803,114856808228355402682302542),(804,1135044011537260713),(805,16107044891),(806,3449113),(807,981898531508961418),(808,8043712753078981705863),(809,38688983890914605919617038),(810,8486466158038588162219),(811,3416349),(812,1990680),(813,933912),(814,69823436044572409723961478),(818,9150620988537844391975),(819,4868347812305319840068884136058922),(820,14794739135668052885538),(822,28992077886),(824,136903694917813),(825,1139547611231617208),(826,98967590600728),(828,1035927973007777808),(832,4908912639373555927299068930474130),(834,3383599),(835,626467483757195876923728322764),(836,138550143057983),(837,936862535235518598),(839,2596428235151315378489095767769102),(841,1135039612752101545),(842,1121529912375042229),(843,3121439),(844,14020088508102268911676),(846,3547447),(849,20335034430),(850,14647165200672710262850),(851,16175112399),(852,3318087),(855,14942313105852063088706),(858,3318109),(862,1035908187906162790),(863,7600878283874495873038),(864,23879015370797896071069710),(865,109417084915054882671157278),(868,792727004046147630),(869,1035945575462789254),(874,1080944184179867760),(875,3187027),(876,98967590600732),(877,8855473083357954695207),(878,1116972981198831736),(879,102259883237391),(880,981903479982874762),(881,3449175),(882,15827788350986566361114),(883,3514711),(886,3383643),(887,2842911),(888,68916852360328080130695362),(889,98967590600810),(890,3514715),(892,80273610948714),(893,136355079839911),(894,1288077325875011610),(895,136905372786883),(896,4722780864068645797914),(897,264946674421302464850604245006),(898,119852069642270),(899,3449191),(900,319414827224039603757601988625),(901,599232500292505204447992463560),(902,576494839244439566),(904,1085481872090595501),(905,114363102478407),(908,1026919682631098536),(909,3416427),(910,1771099121151404851214),(911,3481963),(912,113643749955257346237980728),(914,13318999609771288756258),(915,85836869512945915763302412),(917,936862535571259531),(918,4612231017210124419128),(919,4722645736836559159318),(920,136904768684215),(921,27717009470),(922,1139543211708645552),(923,4722911482202137542712),(924,319419663185576987853664231441),(925,3449203),(926,4612194984014522073136),(927,28186771518),(930,1135041810835923124),(931,27918336062),(932,28723642430),(933,26297125277954985236307982),(934,576494839244472342),(937,927840490828922958),(938,2072682),(940,4612194984016132833342),(941,8486430115490425069607),(943,38689869460746876463071270),(944,3383667),(945,4722929496601989447742),(946,4722888963654916128830),(947,534822439094622209959486767118),(948,4464634545523806371902),(949,1288077325875011598),(950,38689574245281106435366974),(951,136905507012789),(955,103915527143470),(959,2454431560583041301546289728946210),(960,1080977165501472815),(967,73449032767664997121982584),(973,80273610948632),(991,2072604),(992,37783101309046415067316241),(995,576504186167091222),(1006,16980328538),(1007,4722830383871055749134),(1010,15975961257584114221070),(1016,16980230222),(1023,10551816859179364335633),(1024,783706608773414958),(1026,69520097636362101646024718),(1028,102264380407942),(1029,34456821063449881121734662),(1031,18740084387141758056841230),(1032,846820508149126327687409426454),(1034,12765664863547799822362),(1036,136904768676024),(1037,599228872333896224760591335446),(1039,5050916748836174194180938469269646),(1040,1135020364452995150),(1041,4722911475605067776056),(1043,279806791001833873330267201553),(1045,1135006073687965820),(1046,9187505488733436240066),(1053,1089990971021189321),(1055,487301631484064890391735115939970007236679),(1058,9187559540726467076264),(1059,188030850195478),(1060,8458081755156015649691427482067026),(1094,11437373169657520111647),(1101,1932092074401251350),(1102,4722888963653842223154),(1138,7600882813868912746630),(1139,24361566270),(1146,22482518078),(1150,1089987120515678387),(1159,4722776344522677002254),(1160,60148782410283459019259942),(1161,1040445325121503367),(1162,1026942225639678146),(1163,13960339651),(1164,113813011112078),(1165,1612398074985767010),(1167,3383655),(1168,3383583),(1169,66526426882078),(1170,31131869213123432016953358),(1172,3449209),(1174,8892262983769765953582),(1180,594245071879327059109264850984),(1181,3481959),(1187,74962256293719262832951494),(1188,972895730972352647),(1190,68916778559838786648817806),(1191,1117027414004408500),(1192,3547423),(1195,16980091048),(1196,1288168046523809839),(1197,8855198355534348337206),(1198,8043712770668483002454),(1208,1121528814205984944),(1210,117651435413527),(1212,3481935),(1213,3514703),(1215,8412566580757278351528),(1216,1134987379708313724),(1217,1040449725382910154),(1218,1139536064882999490),(1219,75264524642109965081100456),(1220,3481903),(1221,1026937277300465858),(1223,2810167),(1224,10588710352276196474902),(1227,981899081869263046),(1228,1040432681274704047),(1229,14362820631),(1235,1040432131183337622),(1236,3416445),(1237,3514655),(1241,14315123807345938333762),(1244,14430003350),(1245,12550373400),(1246,132503769120943),(1247,1139543211574493391),(1248,3383631),(1249,3416411),(1254,1139543211708653646),(1258,8486484121854260568154),(1260,102810176348190),(1262,26599578080276728162492430),(1263,12483674175),(1266,1040432130981970062),(1267,8929260079443331440723),(1268,15503745190),(1269,1085481321395232934),(1275,63228831621150),(1280,9150670557827942449320),(1281,134702658117778),(1282,100617059377294),(1284,16711983288),(1285,132505715417264),(1288,1026919682631073959),(1289,136351858475181),(1290,8486484158686758821927),(1293,138554371571884),(1296,316950433453554850310979813432),(1297,31435871654542306642878486),(1299,2170465435547780508135207559380998),(1300,1135043453391888414),(1301,3416435),(1302,136904701575337),(1305,1630414672786972770),(1307,936862533691826311),(1309,837765749099577482),(1310,9297996783847455719596),(1312,1135039609732268201),(1313,8892357580805304344770),(1314,13208332681418425950255),(1315,103915594293390),(1316,96218677321870),(1318,8412526040113757872262),(1321,9298086821201158496334),(1322,132505916866767),(1327,13577366650333239574576),(1329,1040449725315760270),(1333,102816686661805),(1334,1085485721589465289),(1335,113812943978638),(1336,74962293209726508034818248),(1337,1026940026482163906),(1339,132506990534832),(1340,1121521666105114818),(1342,1026942225236975816),(1344,1026942225773822146),(1346,6862981525173181931655),(1350,132505044336838),(1351,3122240455364105195389349438561857214248787978),(1352,1085492868750647490),(1353,9298280542513307254996),(1356,119310837670039),(1357,932353984919879819),(1358,136905573990569),(1359,819684822149750799),(1360,819750793317179407),(1365,1035883993079472151),(1368,136903627784342),(1369,3209985700644520189966),(1371,132506990739625),(1372,13356005721448725102666),(1373,1121528813870252208),(1376,1040449725517127830),(1377,936862535235518631),(1378,6936818040514165268627),(1379,1035925232752582790),(1381,102816686669997),(1384,102260688543771),(1387,114363102478471),(1388,117659958239255),(1390,15975159621249294188566),(1391,69521204589670402503540930),(1393,75264635363109006095343816),(1394,136903963369680),(1395,8486331036855090659496),(1396,133602676686911),(1398,15906570445),(1400,13208413754460270772294),(1401,119861331747017),(1402,73450729886136926427553966),(1403,2914801762269296582678),(1404,37783212016548400826384464),(1407,1121530463808970968),(1408,136901479940246),(1409,1080992019110232231),(1410,75264118741673954950840514),(1411,1135041812513890484),(1416,10588994098295986184221),(1417,1040450275608510671),(1421,118211594018951),(1423,136905573990583),(1424,516143),(1429,1094477526137757862),(1430,104576695564619044209549341),(1438,7158129430352400441490),(1447,119857170538634),(1450,114852675792886373922201692),(1451,1135041812513841332),(1452,73148609120704910645952681),(1453,74962256293718159898493070),(1454,1116996623987441784),(1455,1139547609419415733),(1460,12617908281),(1463,114852675792886372512473117),(1465,131955691249870),(1467,8929075413172348158118),(1468,8929206035155875692742),(1471,118761685434451),(1472,132506990485703),(1473,114852565094406983399596124),(1474,76473745663680668939780273),(1475,9298280542510018601129),(1478,1089975025887764626),(1481,1044962122311327951),(1483,136901815623856),(1484,1089990971021205705),(1486,138554640228553),(1488,8560329705972183711912),(1490,8523422700980246069390),(1492,9187505488733838868674),(1493,1121523315976560841),(1497,76171514204269013838307544),(1499,9298280542513911234761),(1500,5111783787408652625982783657197736),(1501,111225787635561995961163824),(1503,1139547610493149365),(1506,8412683685340961161351),(1509,1612416766616059942),(1513,1121523865061089449),(1514,117109666349102),(1515,136903627743435),(1516,5111783787408652626005325860470984),(1517,122407096840658888262115334),(1519,819754099772031030),(1523,9187564044322335940742),(1524,13651153627726985224245),(1527,12617969311018801094687),(1528,118210788769875),(1529,247614002861602096447494873094),(1530,968382784086392978),(1531,109415461452963107158966287),(1532,819750800968704143),(1533,1914089222441812010),(1535,1135039612819472587),(1539,1085495067505270953),(1546,13208332681419164295238),(1547,1089990971155439762),(1549,1040449725315375251),(1551,100067437764751),(1552,12618090910408166268950),(1553,13651153631026661310546),(1554,8966090515553747280019),(1555,1085463729074946190),(1557,932356186829086859),(1559,8486322025257252274310),(1560,16980033590),(1561,837766299459616934),(1563,1044962122311000233),(1564,62127843434526),(1566,1049465169229701254),(1567,1040428282691272873),(1569,1000293334364073782189368819741),(1571,10551947471814895312910),(1578,1103514961828012178),(1579,7969961822627082592394),(1581,576949579437753854169768378502),(1585,873796744135131270),(1587,1117012562744901725),(1589,1040432681274695830),(1590,7158124910807975280774),(1591,932341891634380939),(1592,69823804979453883109982342),(1594,1040455773166624934),(1597,2089335797133173826439968242941962),(1599,131953877983279),(1601,15369437304),(1602,1794072),(1603,12214550582),(1605,125908511481958),(1607,8412692696942356586638),(1608,936862535705018507),(1609,132503702012077),(1610,1044962121573064870),(1612,128107534688406),(1615,127008760782983),(1616,1121523315976298665),(1619,1121528813870399654),(1620,277328795044833386145847509058),(1621,1085467577835462710),(1625,114852675792886373922201660),(1626,16616688715103144019930474951534026758),(1627,76171514199765414411894955),(1628,13651113095330943262770),(1630,72544146377539579370864806),(1631,5301985295),(1632,13824811023),(1636,12322888959833724805134),(1637,111225898279992691517685777),(1640,9335169526511208620205),(1642,19948973322278186973741062),(1643,24846642980786600741089406530492738447876611489798),(1645,68915929865480813361356946),(1646,102266662387880),(1649,8412526042313250930856),(1650,12483739711),(1652,56826413423925238221193362),(1653,98967590600734),(1654,2535581007247460636867287574519822),(1656,8523233528353272463529),(1657,1121528813870244016),(1658,1135039612819210412),(1661,8523413693231168536710),(1662,101716571013289),(1664,102816551747638),(1665,102816552026166),(1667,1121514518809747640),(1671,1044962120163614886),(1672,139104932790453),(1673,12322906976431257542726),(1674,136905506881717),(1675,9187577558973266985127),(1677,117570471175457090184601610),(1678,8744783630964809621698),(1679,9298248997517256466510),(1681,1135040155125456912),(1684,56826413423925238221193367),(1685,8486321992267675230262),(1687,138553297944777),(1688,132503299317935),(1691,972895731106365586),(1692,1040455770549117063),(1695,8412706208291061620930),(1696,1135044011469701289),(1697,623997044361407791257462669479),(1699,102266997956777),(1701,139100771778736),(1703,38689574240771459292577806),(1704,1139547607473193129),(1705,8892357585203820658882),(1706,2072606),(1710,12765628834750780792858),(1711,62569069330520607659778214),(1712,9039931532845224943810),(1715,1121528813668868272),(1716,4722722301327148531729),(1719,1121499123834814637),(1721,136901480038566),(1723,1117010367546597430),(1724,891425031574052344718489354278),(1725,1117024664621293736),(1726,131955691233486),(1728,1134975281925840971),(1730,14765654105),(1733,70428415467721786926940354),(1734,139100570378413),(1736,96768768655499),(1737,8929061902373466046630),(1738,100949475365900790123339790),(1739,132505177284623),(1740,122406174417886809864421391),(1742,132506722099376),(1743,128104850071694),(1744,981898531710288010),(1745,1139543210835968173),(1748,927841582420713487),(1749,1002761658176755697778466242579),(1750,13208386729564038815782),(1751,153825742750172195952898288667683769876514),(1752,1116996073896149165),(1753,128106460790951),(1754,9150404784419448447030),(1755,139100503318704),(1756,76472970630178407433207976),(1757,1067455378080784550),(1758,103366375415984),(1763,623997044361407791257462661287),(1765,96768767614991),(1766,136901815558313),(1768,626472924366146514227314466984),(1769,599232499111769452597506064552),(1771,16175112368),(1773,1010267275345448851108805279782),(1776,82209907541635740163252238),(1780,9187564044322940010673),(1781,75264635363083714307678375),(1782,569518312424582741825109966982),(1784,75264635363083714307678358),(1786,9298276032309361516649),(1787,111830250545370408986271794),(1788,114852565058373786857340957),(1790,75264229273503114548084790),(1791,133056478109894),(1792,1121530463808970936),(1794,932341339932188702),(1795,932341341543014539),(1796,828762948898177171),(1797,1121523862846480534),(1800,1026919682966675598),(1802,1116991675178483832),(1804,9298122849998177460310),(1806,13355924648408021327914),(1808,8892172917825204510886),(1809,132503500611645),(1810,9298244477428377657511),(1811,8892267494516890919078),(1813,1121528813870096557),(1814,932341341542989959),(1816,104576695600647841765384221),(1817,1002758937318736161087940681743),(1818,9298262516566905512115),(1821,1035945570160394329),(1826,1080983764852793371),(1832,8043744286519219970071),(1837,1139547609419653304),(1839,623997043402050974995499638963),(1840,1035858154019414046),(1843,1080962878159519856),(1844,1135039612819316912),(1846,132506721910957),(1848,1026919682966642856),(1849,108203104088588605979025455),(1854,10552519497139372679182),(1855,309517351944682999927846182926),(1856,131953543487662),(1857,111230473072524620821037086),(1860,139104395657389),(1861,981883686357368922),(1862,1139547609419407541),(1863,102257735753743),(1864,16644792440),(1866,1139542659402473646),(1869,1135039061318017102),(1871,8929075414271926919334),(1873,6789212565475876470904),(1878,91282754655763501980893198),(1880,72846304009446391815987376),(1886,9298280542513306984598),(1890,102816686694576),(1891,74055635715979087561023695),(1892,1040450275608486038),(1895,8486349051803691532462),(1896,8412692695292820635790),(1897,69823878775441777262977166),(1898,138554640228521),(1901,1121529913448792243),(1902,1080994214576505000),(1903,15827824379233628250134),(1904,119859249930267),(1905,1121528813870317751),(1906,9187582062569740214446),(1907,76171514163711325404299433),(1908,5111783787408652625982233968566452),(1915,66196326490279354777616518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2578002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a04469837311f5 0x4c40608ca9068e 0x238444b8ae50922 0x9043da88e31132) (w 0x50432f86570716 0x1fdc07c86130c96 0x23c3c687d300ae 0x26e07f83c70112)) (q (w 0x32a439384570875 0x26c46280cf0e96 0xe2c3da88e1112e 0x1b8c32f865701fe) (w 0x184c32581410cc2 0x23c02b87f701f2 0x15e3c687d30112 0x3fc02b837111f5))) (q (q (w 0x21e202bc089011e 0x2dfc23f40898bd2 0x399c136829a811f 0xb6c0c288e3035e) (w 0xb3c1478a6a8137 0xa6a05fc09b0392 0x2fc0d78e670566 0x231205fc18511c6)) (q (w 0x1834380831b17e2 0xae425140c18ebe 0x23ec24d80c08197 0x44408e80cb11a6) (w 0x42448388f302da 0x64448180bf0fa6 0x179404d81c90bd2 0x72411582168137)))) (q (q (q (w 0x2fc04d86d50096 0x32c060409b831e 0x126c481829b11f6 0x23cc08f88d30bd2) (w 0x1802060c109120e 0x6bc73380c10566 0x5b447188990136 0x1f4c2f281850322)) (q (w 0x824178409b817e 0xae425b40bf8222 0x6c6e3829a8183 0x26c30985e90182) (w 0x26e0c885e5120e 0x84c67e81ed1ccd 0x179425140c184da 0x2c0407cc01b0197))) (q (q (w 0xadc733409b8136 0x12c5a740ff8566 0x17ac03b80c1059e 0x26c148829311c6) (w 0x1de07f81c902ca 0x37ac05f82751ccd 0x318c36a8299030a 0x3e4535809b1132)) (q (w 0xb0c10840bf80ee 0x9140d78cdb1b9a 0x1c01780290532 0x238c44c8a6b017e) (w 0x2fe07c80770136 0x238c44c8cdb0425 0x91405f81cd001a 0x30aa060c0770532))))) (q (q (q (q (w 0x2cb427588b30636 0x197c33089c30e0e 0x24642238bd881ff 0x1a445985ab1856) (w 0x1e3426380ff027a 0x23ec084805311a6 0x240c2f587d3041a 0x16c42d48dbd059e)) (q (w 0x37ac4838e6705b2 0x61447985e514d6 0x3040b682950322 0x2fc00281cd0fee) (w 0x26c062807701f2 0x345c25b407791c6 0x126c3e8409b8566 0x239c29a40bf9202))) (q (q (w 0x10fc72887ec8183 0x1a8c10240ff8872 0x19b2098c16d0203 0x152c500413595ba) (w 0x2c4426a41ed82be 0x8561188c3e8423 0xe12118c18512fd 0xd8c292428f8bc6)) (q (w 0xb0e77485d702c2 0x186448180191211 0xb9c04340198c36 0xb56033871c85a7) (w 0x397a181c9150845 0x18fc292830f06c6 0x9f2182c24504a2 0x93c0a9830b0bca)))) (q (q (q (w 0xd1e08385d88617 0xc2e12782910616 0x2be21a7c63911a5 0x1ff43de849b0106) (w 0x3b121a8c7ed0fee 0x34418243538522 0x4941a985e5170e 0xc4070829504a2)) (q (w 0x158a092c2910616 0xc2e3fb87fd0106 0xd4e25384ab0709 0x18fc28f8c9301d1) (w 0x9441488a09048a 0x32e446843738bca 0x13041e1437591aa 0x16141f7837486ef))) (q (q (w 0xde6210840e86eb 0xdcc07281bd15c9 0x176413e83131c6a 0x93c0928005020e) (w 0x6f62f2829104a2 0x9f660b83790bb1 0x31d21c5c46d1cb5 0x6e418280e5099a)) (q (w 0x94431f82c505e2 0x4940de8373000a 0x93c1228291052a 0x147c31f41258bca) (w 0x9fc6e341bd8576 0x3a415d81bd053a 0x3a6092824504a2 0x232a0dec0c50e19)))))) (q (q (q (q (q (w 0x33c0a14251819e 0x6c40db8d9284ff 0xa46660871c836f 0xd3a1cbc9171105) (w 0x241c3e987f700ea 0x634595434f9166 0x16a470042bb8576 0x111434a43a5856a)) (q (w 0xf4e15a82490b52 0x28ea211c5cd0889 0x64467d8005193e 0x111637f88988863) (w 0x2022230c0d5087d 0x11be1bf8a3b005e 0x11ce2f485e51a3d 0x2f541d7898b1921))) (q (q (w 0x16aa1d7c833107a 0x2fca258c05113ca 0xfbc1f6836b09fe 0x120427384eb0042) (w 0x1bb448f813d08fe 0x191c3ae875112a2 0x42426387c90936 0xb3c2ca88b51152)) (q (w 0x26c45885e90bd6 0x29ac457875305b2 0x22cc45c8191030a 0x2ac17488ab106a) (w 0x26e04385e502da 0x316a07dc0fb06ed 0x3ec2598bd908d6 0x6c0178191041a)))) (q (q (q (w 0x3a046f585b106d7 0x17a42f582f10036 0x2ac309816905b2 0xeba240c5e50526) (w 0x14640c888010096 0x17a400d844d1a86 0x184c05784810bca 0x26c04380ab05d2)) (q (w 0x31401782950526 0x6d40c887768137 0xb6400d844d1a86 0x179404d85e9059e) (w 0x21c05582e90c26 0xb1c04dc293052a 0x8240f38238875f 0x26c1d782f10362))) (q (q (w 0x6a04dc0ab0526 0x6a149c6131ae6 0xa4a1d7c613024a 0x28da04dc3af0136) (w 0x336c1c38107105a 0x21a41498d5f0162 0x26c4ef886b10e6 0xa4e309801b0572)) (q (w 0x16bc439846f06d5 0x83410485b10b52 0xae46f58275172e 0x277c309801b0156) (w 0x316c1ac84b2875f 0xf041e183af01be 0x8341048191005e 0xae46f58275172e))))) (q (q (q (q (w 0x277c309801b0156 0x21cc43485b11316 0x184c00d82b91bd6 0x4f21d7c0ab13be) (w 0x14e408785f70d2e 0x18443b886f0aa2 0x3ba43e28a470bce 0x8ac6c682f110fe)) (q (w 0x37ac2ca83af19ba 0xae41498191030a 0x2ac43c80c50036 0x184c04d89df10d6) (w 0x1794000409b810e 0xb9c04d813d9096 0xb9c09e409b810e 0x9ac6a14293810e))) (q (q (w 0x37c4635829d0536 0x17942f4801b0572 0x29ac0c281ae875f 0xeba0d7c29d0536) (w 0x184c149809b0156 0xa4c309801a875f 0x2ee4276844c88df 0x12060af85e51586)) (q (w 0x262c24085e501d1 0xa6c574824517aa 0x20cc23782b9053a 0xba41d78835107a) (w 0x21c149809b0156 0x363477443af8c26 0x9ac0c2858b19ba 0x37c4635829d0536)))) (q (q (q (w 0xebc4ef801b0572 0x184c055809b0526 0x36342c58dc68137 0x31ac0c2826b1d46) (w 0x16fc14e829b1be2 0x30ca1d7c01b0572 0x1fd2237cce3030a 0x1c343a887fd1966)) (q (w 0x37ac2ca80890e66 0x7a4523821300c2 0x179c26583d308de 0x26640628a090bc2) (w 0x6c15c82f105a2 0x181413a8ee88113 0xbc40448e9f1bd6 0x22600d82b91332))) (q (q (w 0xbf425983591299 0xae4504862318b6 0x3bdc1c943598036 0xa0c07d84b306d6) (w 0x83477485b106b2 0xa540c88deb0412 0x6c15c8a09005e 0xc407d4283845e)) (q (w 0xa42e540fb86ee 0x9ac16189e901f6 0x35cc6c980b1070e 0xa0e00d82b90506) (w 0x13e463a803101c9 0xe1c5df83630a4a 0xae46b98d930162 0x3842161c4cd0036))))))) (q (q (q (q (q (q (w 0xb0c6f5820d0b5e 0x6c15c8a090506 0x16a47084283845e 0x1e3c6b98deb041a) (w 0x224117822b0506 0x16fc04d83af10d6 0x22600d82b91412 0xa0e17d82fd0789)) (q (w 0xb0e1e283950785 0x3143f18e8f0e39 0xdda1acc0f502da 0x31fc1ac436b89da) (w 0x3584589435981ea 0x41c1a3847d1306 0x1f4008800d009e 0xdde01782b91412))) (q (q (w 0x2c0f080311299 0x280c58f834708da 0x2c41c3c2b91412 0xd661ac801b1ae6) (w 0xe1e05883870035 0xe5600d84690b19 0x1df43f1899b05a9 0x1f2c033827e85ab)) (q (w 0x9fe3de87730f2a 0x3d416acc7f05a9 0x6c15c829d02da 0x2244358359072a) (w 0xa443f440898136 0xd663028d168523 0xebe0d8818d05e2 0xeba148c7810521)))) (q (q (q (w 0x17846c943af856e 0xadc0b083af07a7 0x5840d88a3c875f 0x3b6a236c2b702be) (w 0x57c1718b970372 0x11b46b981611b26 0x22ca1d7c2b7075e 0x187443e446d9042)) (q (w 0x2241d7847d90f2 0x12ce23e8088875f 0x3ec63a820b0be9 0x37ac1b18e090a4a) (w 0x2efc6db8b5f1be2 0x133415c8e950b5e 0x12f430740fb8bc2 0x2144c544b78b9a))) (q (q (w 0x2c7c30185ad0986 0x364c0ca8a09096e 0x2162f082b91d2a 0x3b740428b9305a9) (w 0x65452682e1172e 0x364c6e984cd02da 0x3a5407a8a090bc2 0xebc04d886b0572)) (q (w 0x133465e40858966 0x37ac2f083631532 0x16bc5df8b5f1be2 0x12de15c8d8d0ea6) (w 0xae40c880fb1b25 0x29346c940fb8bc2 0x3ec6e884c98012 0x2146c684b70bc2))))) (q (q (q (q (w 0x12cc15c8a09075e 0x35cc1b18b02810b 0x3ee1248d150ede 0x21e430d808510fd) (w 0x2261be80858112 0xdf643f861910f9 0x38541d7c6191055 0x226044837c8967)) (q (w 0xae46b983870539 0x1a02044c0890036 0x9ac7058e010ade 0xae414a82470492) (w 0x394223868a848f 0xe1e5ff83c0852b 0x290c083800d00fa 0x11147718e010b62))) (q (q (w 0xa6c0e58de9005e 0xae45048559048e 0x9d47008ae6848f 0xae41238b9704d2) (w 0xbc7158a4c848f 0x207a222c29b15ce 0x15d40f085e707ae 0x38ac0f88be7015a)) (q (w 0x2e5c2228ea31cda 0x2b615c8a090b7e 0x282405682351421 0x6a056c2470572) (w 0x224056824786fa 0x644854089810a 0x2b64cd81428033 0x226042812b0111)))) (q (q (q (w 0x5c2095cc9f00f9 0x1116100816116b2 0x1a2a147c28f0781 0x4ac29343bb8776) (w 0xa3c1dd8a8d06b6 0x152c2a48009001e 0x13341c08d9d0aea 0xacc1ee81210bc2)) (q (w 0xa52004c2ef056e 0x11c414d838f01c2 0x183c212894f04d6 0x178417681710ad6) (w 0x18242ba412b8702 0x261452a812b05e2 0x4ae00483dd0242 0x18ca147c5e315e5))) (q (q (w 0x22ec3d587ed08b6 0x151214ac3dd11ae 0x1e843f1886d03f6 0x184027829510f6) (w 0x266c40d886c852b 0x54c14a83c106ca 0x54e1ee80e5052e 0x54c006807d1b41)) (q (w 0xccc1978577158e 0x265c18d835b0662 0xa3c52a89bf0922 0xe5c004812b061a) (w 0x2242f0838107ba 0x22da004c0850136 0x4ae00d80898c32 0x2952004c00910d5)))))) (q (q (q (q (q (w 0x149c2a384891416 0x27ac37d8191151a 0x338c15c83dd1b3a 0x8cc6eb82b3056e) (w 0xa3e6c68db882a7 0x8cc6eb816108dd 0x2c7c21185ec852b 0x9d4265811b0232)) (q (w 0xa541478ce31a62 0xf746ce857503e2 0x21ac0a989bd1332 0x21400482331bae) (w 0xc12042c5e50013 0x2e5c7678af5170e 0x2a6c0a741198572 0xddc08882cf09da))) (q (q (w 0x8e40b281e7089a 0xae414c829b032a 0x79e5cb8b870232 0x9f40728d0717b1) (w 0x8242f58111020e 0x36f407d85af0b62 0x63c0c88a4d05b2 0x49414c81851bd6)) (q (w 0xae45048a6b035e 0x6be00480f9031f 0x4a07cc0f90011 0x79c16d82d902e6) (w 0xa6c01780e5002a 0x179415c8a090532 0x1c7412887ba82e7 0x1d643c540f181e2)))) (q (q (q (w 0x79e033878d0f26 0x2c7c2ca835101e2 0x5b41e384c1043a 0xa742408b9709f6) (w 0x91416280e91d7a 0x282407a8173024a 0x179400c85eb0572 0x4645818b7681e3)) (q (w 0x177458f8b131dca 0x9c234846b04fa 0x6bc04d846d01e2 0x3e42f585e50572) (w 0x13b458140f18012 0x341c092829902e7 0x177458f83a10896 0xae4013846904fa))) (q (q (w 0x2312013c5eb0bca 0x1a3c38e87b5019e 0x2b2c1a8821d03ce 0x6542618a4d078e) (w 0x2c1c21484fb036a 0x3b942dd844d1a86 0xae450480f50b2a 0x33c453419582da)) (q (w 0x2b0c14887e90f4e 0x2c7c2eb84ed0982 0x3d40b681951a2e 0x17ac2f282b90136) (w 0x3e401380f1035e 0x49414e40278012 0x49615c80f19ae6 0x17a400480f9004e))))) (q (q (q (q (w 0x17a400440278012 0x2b140838ee281f3 0xb646de89bd0396 0xa6c07c8479149a) (w 0x4940c380e90116 0x2415c8a090702 0xebc5ae40f9804e 0x274072419585b2)) (q (w 0x22c0628ac50e3a 0xa6414d8ecf02da 0xbc40b48245043a 0xd1464981950966) (w 0x38945bb408b8036 0x22c0b08201046e 0x3e404d80f50bca 0x27601380091926))) (q (q (w 0x352c0ca82c70b21 0x324c04e8233137a 0x3e400d80270012 0x4ac2f288b8813b) (w 0x3e4013800902a6 0x23640cc88ca82a7 0x66648687930f76 0x19c1f7810f0289)) (q (w 0x1ee43eb88d7019e 0x66430c81a10f22 0xc6c1ad85271d62 0x29dc2a685eb132e) (w 0xd1417783dd1b3a 0x6c15b82b30966 0x51409588b8828b 0x54c07a80850032)))) (q (q (q (w 0x9c004809b013a 0x242f480f90036 0x1fdc74187f48013 0x21615089bc804f) (w 0x359a04ec46306b9 0xba402340f98622 0x4ae008851c808f 0xc7a0a2c13b18ad)) (q (w 0x375c18141538bca 0x65616e81948333 0x2b7a0d0c12114e1 0x13745d941af8276) (w 0x91609d8d8a83cf 0x203a128cced0135 0xb9c2de427d85d2 0xa46174843c851f))) (q (q (w 0xe6a14ac2e90831 0x12c258429785fe 0x66e590819a856f 0x29209bc0cf026d) (w 0x10b407f40a585ee 0xb1626e8bd881ff 0xd9a173c4dd066d 0x26c35f42e98276)) (q (w 0x17e02f84a28607 0x12e20a9c6ff02a5 0x18641fc430585ca 0xade00282b68623) (w 0x153a15ac2b51ba1 0x2c8413f431f8612 0xcc611788e484ff 0x33d2199cb210ccd)))))))) (q (q (q (q (q (q (q (w 0x186421743378a26 0x1e321a8c01b1d22 0xd421aec7910c3a 0x35541a243518bc6) (w 0x5fa1bbc01b06cf 0x23fa0bfc23319a2 0x24343eb88d7165a 0xe6e0c58018872f)) (q (w 0x235c63385c711fd 0xe8648687d70f22 0x1eec3ec81371195 0x186446c4137921a) (w 0x125435743af91ae 0x22c07a43bb8932 0xc9c47c8ed5012e 0xec54786210542))) (q (q (w 0x31407080df1302 0x26cc1f283f508a6 0x19341e5831b0906 0x126424a84551386) (w 0x197c33085d10d82 0x311c1b684a50ece 0x1f643c98901021e 0x23b447788a50f76)) (q (w 0xe8430c88a31052 0x184c1bb8009048e 0xd4400d83af0946 0xe8430c818a8117) (w 0xddc004808b0032 0x22e1a8801b0c26 0x37e3c986190f21 0xd4430986190741)))) (q (q (q (w 0x3861bb80090036 0x22c07081370735 0x6c1d780df00d2 0x22e1bb83510012) (w 0x22c070c5e10a11 0x62e0628276826f 0x11c20b5c61302d5 0x130c30783630b66)) (q (w 0xa620b5c16b0922 0x2de20c5c29b0316 0x12f4254813b09e6 0x5ac1c7818b0ada) (w 0xddc1a880090746 0x13642f281370af6 0x15bc10e861301ea 0x22c0b882f10ad6))) (q (q (w 0x4dc2bd8e890992 0x22c0b884d90bca 0x173c045413b8402 0x3140a1416b8566) (w 0x1b3467d844f12a2 0x2a4418d84210766 0x184c1d189e909f2 0x7ec2e4418b878e)) (q (w 0x112c05686611252 0x340c583790df6 0x183c0ea8595000a 0x368c26084bf07be) (w 0xbbc0b5854b03da 0xd44004813b0542 0x15ec266861306ee 0x136427d85e5026e))))) (q (q (q (q (w 0x4ee100808b02e2 0x864218825500fd 0x8cc0bf81911b22 0xd4400483a30276) (w 0x179409b857b099a 0x4ee045817109b2 0xbac5bb84451421 0x136409d82df05c2)) (q (w 0x4dc2bd808b02e2 0x170209bc61d0482 0x1e440048905104e 0x235c1bb87d70c26) (w 0x1c7209dc351026e 0x5ae06280f5044a 0x12942e883cb0775 0x187c47f810f06da))) (q (q (w 0x1e4446b813b0ab2 0x4dc44f88e90fae 0xddc1a880090c26 0x4de00d808b0bde) (w 0x338c10c819103d9 0xd741198a051b6e 0x1a43bc87870036 0x22c09b806100ea)) (q (w 0x33aa00dc00906ee 0x1ce2045c1b300d2 0x1eec3fe8793079a 0x374a09bc61b0012) (w 0x36341788b850bca 0x5940af813705c2 0x4ee26f801b0572 0x6e40da8d511b25)))) (q (q (q (w 0x3a342ee86730366 0x30e43b889dd08aa 0x184c15c8009079a 0x1ce40d9417f8036) (w 0x2415a8ceb0cea 0x6da0c5c4df0036 0x6ce0b0801b0572 0x3143398455087d)) (q (w 0x6c15c829d1b26 0x3d42af8204836f 0x6dc0b6818509d2 0x1c1c2f2818b02c2) (w 0x1b3436386370dc6 0xc8c309817f1992 0x4ec09b817f8012 0xac422b8102826f))) (q (q (w 0x55c05e869f0d5e 0x16402d8cb50c7a 0x192415d887e80b3 0xdc02c825b1056) (w 0xc9418e80950126 0x198c384864d0c86 0x50c1e683430cc2 0x1eec3fe8793019e)) (q (w 0x20a447688a511f2 0x16fc00482791146 0x186c309801b0572 0xae41e94037826e) (w 0x3d209dc01b00b3 0x28441028185830a 0x26241e9861302da 0x320c0a185e50cc6)))))) (q (q (q (q (q (w 0x184c00d82b90b7e 0x146c2d2812c8317 0x179467587f3025b 0x4b20dbc01b0572) (w 0x612096c01b0572 0x33c0c5813b044a 0x184c09687890f62 0xa6209dc1b70bca)) (q (w 0x16fc6418ea31422 0x4ec0c5c01b0572 0x2a6412480d08277 0x37c46f58427036f) (w 0x16bc5af82b51d2a 0x241d1813b02c2 0x6ca09dc01b0572 0x4ec01b41b3825a))) (q (q (w 0x5b416a4037826e 0x3d42f085e51b26 0x59421686131b1a 0xde00d82b9006e) (w 0x3c404b816d0c69 0x50c331898910fe 0x1ff43c980cf0686 0xdc45288f90f76)) (q (w 0xae42df8c83026e 0xde30d86130036 0x11a40c7816b08a1 0xae4078816d0c26) (w 0xd6c0b940978036 0x4dc04b80ee826f 0x186c22e84690bba 0x25e00d82b901e2)))) (q (q (q (w 0x186c04b85e50f25 0x4dc2f18b78812f 0x177474686731b26 0x6c15c838b08d2) (w 0xdc04b886d01df 0x6c6db8058826f 0x25c09b887e80b3 0x3d201bc0370c36)) (q (w 0xae40048d8d197e 0x33040c241378036 0x6cc00483a300b2 0x5ce23d87fc82d7) (w 0x31ac3c78a9901a1 0x2d7c15a8deb084e 0x330404580f50b5e 0x16fc00483a302d6))) (q (q (w 0x4dc0b5c01b0572 0x186c309800902e6 0x4dc2f28172826f 0xde004861b006e) (w 0x6d4462846917a5 0x60c0a041379992 0x243c6806910f2 0x4dc4ad41738fee)) (q (w 0x35bc5cb82d91cce 0x5b407a8205043a 0x2413c80f100ee 0x21e4309801b0572) (w 0x5cc331898912f2 0x15c3fb878d00d2 0xde01b86130012 0x1de3ec861b0fa5))))) (q (q (q (q (w 0xae42d78deb1d29 0x11a43e541378036 0x6d43e78bd302fe 0x1a400d818b031a) (w 0x4dc3de80090ee6 0x4de30d80370fb2 0x33c3e5809701dd 0xbc407a821d15ee)) (q (w 0x1a409b82e11b1a 0x1e543de87730fb2 0x184c00d82b90012 0x1f4c30d816d006e) (w 0x5941e94097806e 0x4de00d81250572 0x5845af81b70569 0xa746b980090746))) (q (q (w 0x4ea0bfc01b0572 0x3bc1de87cb0646 0x1dcc0b583cd0f7a 0x184c00481370fa6) (w 0xa740628125006e 0x1dc00d82b9012e 0x3ec7734037806e 0x35f41b082c50a4a)) (q (w 0xae42ee80090746 0x6f41ca40978036 0x9142438d2e81df 0x3ba07dcae5071a) (w 0x15e40f940ef806e 0x1a4077899b10da 0x243be88750fc6 0x8a45b784d281df)))) (q (q (q (w 0x130c66585610922 0x177404b859509f6 0x115422c8413163e 0x1b8c3948441087e) (w 0x1b1436389c11352 0xae406783231b2a 0x1e843e2887f006e 0x21d443388070036)) (q (w 0x243be8069079a 0x3ea067c0ef010e 0x21b423485dd012e 0x16fc6418869019e) (w 0x241d1801b0572 0x6f4635409790f2 0x198c0408876819f 0x13ec3988469015a))) (q (q (w 0xf3401b882f0706 0x21e4434834310fe 0x1a404b801b0572 0x1a406780090fc6) (w 0xdc00d82b90fc6 0x28ea040c009012e 0x280c1a3800503c2 0x6442138c6b0162)) (q (w 0x2b600d82b913be 0x25c05680810ef9 0x1e2c73f84328103 0x2c8466087930012) (w 0xe8c3b987750ef2 0x20407881910012 0x1d1204bc01b0572 0x6442eb87311dca))))))) (q (q (q (q (q (q (w 0x33e00d82b901e2 0x26ac3948ccb02e5 0xdc102868d0d0a 0x33c27d809702da) (w 0x3c40c880f51982 0xe8c00d82b90102 0xb640c540cf8012 0x3be00d8d6f172e)) (q (w 0x1a42f582511071 0x21c34488431082 0x3bc10e80cf1642 0x240c68191012e) (w 0x6c15c808101e2 0x6c0c78118812f 0x350a067c0970102 0x25c06782d90bd2))) (q (q (w 0x6c15c808101e2 0x352c1ac80588103 0x6c04082b9172e 0x62c6c68dd280b3) (w 0xae45c281b3056a 0x20402c85e50036 0x25e2f2808080b3 0xe8c0568cc10201)) (q (w 0x20bc10e8059006e 0xde0b68009012e 0x6cc01b81370471 0x62a01bc081012e) (w 0xdc6c6819102fe 0x6c15c80970366 0x62a01bc0590102 0x36dc6a582e1025a)))) (q (q (q (w 0x20402c8037172e 0x26f201bc01b0572 0x16fc64182330462 0x6c15c80f1006e) (w 0x206715833680b3 0x3b8c1d28a991bfd 0xe8c14d81cb1bd2 0x62c00d82b90012)) (q (w 0x25e01b8235046e 0x130454885a7163d 0x9640c581f10aea 0x26f42df8c831a62) (w 0xae401b823300b2 0xf7c14b40598036 0x41c072838d160a 0x4400680590536))) (q (q (w 0x3e44cc833100fe 0x320c00483a30466 0xae40f080370b7e 0x8cc04b40598036) (w 0x1f1c3f14097806e 0x12400480c506e6 0x2ac11980f50036 0xa7204bc097006e)) (q (w 0x3d466080970262 0x241d1821d0466 0x2ac00d80490572 0x1646134009806e) (w 0x245cb81e9006e 0x61c07440978036 0xe0415c85bf1906 0xb8a055c01b006e))))) (q (q (q (q (w 0xe0413480ab0e22 0x6c01b8009172e 0x13045018b1e815b 0x29046e98253015a) (w 0x2ac17180970572 0x6c5cb838104d2 0xb8c71580370012 0xdc1c082690156)) (q (w 0x2ae00d8009172e 0xdc39884c10aed 0x74a056c01b0012 0x9d410b8347001a) (w 0x2f9c077818b00b2 0x2e5c01b80ad0a3e 0xa6c14c802f0012 0x16600d82b90156))) (q (q (w 0x1640af809715cd 0x245cb80ab0102 0x6c15c80370702 0x28ac1ba89e68013) (w 0x24149401b913a 0x11fc3778140806f 0x1eac066885480b3 0x65c0d886928103)) (q (w 0x2ae1558736812f 0x2b661b81b9187d 0x9f2067c2ab11ad 0x3403f40e5819a) (w 0x360446c40e9800e 0x6004800081df 0x86a078c00919c9 0x98462140f98ba6)))) (q (q (q (w 0x4061ee804c81f7 0x41e0d084670985 0x466146898f0881 0x346c31580730285) (w 0x29b2092c10d0216 0x4b61978a430e56 0x1022098c59d0959 0x107c53e898b1306)) (q (w 0x14dc51041379502 0x4ee2bb857509f6 0x14920b5c6071701 0x21720b9c3610ade) (w 0x217c3e1877b104e 0x3a41bc8d3682ff 0x13e410d802d0682 0x227c6d788fe805b))) (q (q (w 0x13f428084ff104a 0x60e2b3856509a2 0x26120c2c36d0761 0x1c0a0c3c87310d2) (w 0x1c7c297418b80d2 0x311c3b587c2831b 0x65e49187fa831f 0x19720d8c04900ed)) (q (w 0x25244c183c3009e 0x6ce41f84e4809f 0xaac0dbc0090f85 0xca40be84ea8373) (w 0x44e2f3811282fb 0x139a0dcc1b90f29 0x2aea0d1c1ad0346 0x21da0dec971073a)))))) (q (q (q (q (q (w 0x34ac42e41cb8b42 0x78638b851083ab 0x246a0e3c67f038d 0x37dc3c941ed89f6) (w 0x1d1a0fdc7850f22 0x117c3fa401b8036 0x1fda100c7f30fda 0x1332114c78d00ce)) (q (w 0x1b9c21d42318bd2 0x1403c83e6846b 0x11e68d80468473 0x90664f819316b5) (w 0x91627881bb0a51 0x7cc0b68c950f91 0x1ef43b980cd0516 0x19b434e87491356))) (q (q (w 0x171427d87210f9e 0x165c30e87330e82 0x1cb43ca845b0f96 0x6de0db87d70372) (w 0x6e63fe87590fed 0x91e5088475194d 0x31c45fc802f1789 0xb0c18c424998ea)) (q (w 0x147c60385dc84a3 0x95621a81ae84a7 0x94619c8c8b04a1 0x25fa12cc5ef0001) (w 0xd4032426985da 0x1fe4514884880cb 0x17a42f787f513b2 0x31d419c85fc84ef)))) (q (q (q (w 0xa5e03c86dc8527 0x5360a4814d0a61 0x40e0ee84170205 0x21ec2f282591215) (w 0x1c3438f8bf683bb 0x28424142998c2e 0x1d2437a81150e9a 0xa6e1048cf4822b)) (q (w 0x1fe43ea84d50f6d 0x17ac46a800910c2 0x179400c87491356 0xaac145401983ba) (w 0xa7622d846083bb 0x193a158c15f07f5 0x32da02ac3c500aa 0x36cc1e142b38a26))) (q (q (w 0x13ba15ac5770432 0xae655d85130772 0x2bc200cc01910f5 0x187430b893b0e26) (w 0x1e943d3898b0136 0x11a43dc84630f5e 0x9840ed877e8577 0x1c7c2e185f90a62)) (q (w 0x185c20a87410ea2 0x1cb418887650e66 0x1eec29b85970c32 0x1e8c3cc831f0342) (w 0x131c3dc83890f5e 0x7dc36441db8f62 0x5b41a48183043a 0x2bc429781bf03be))))) (q (q (q (q (w 0x1c7c0d980c109ce 0x16641b287291276 0xaec39986170b36 0x1ed430e84fd0ed2) (w 0x196400c84c703b6 0x115421687ad0f62 0xe2423487b908ce 0x1e9c4c5809b14e6)) (q (w 0x1ecc23187af0f4a 0x3ac40048c1e8307 0x15ec26683a718ea 0x260c1bd8ed308d2) (w 0x1e9c231898b0306 0x196c3d787a514e6 0x76e2f087ba8307 0x1e842f282590f75))) (q (q (w 0xaee004879e84c3 0x194c3b880690f2d 0x170c27d84ef0636 0x18641b687330e82) (w 0x13343dd87ab0b2e 0x17a42f285eb0032 0x1ecc23487b908aa 0x6216ac2610306)) (q (w 0xb543d0431f8bce 0xc962cb84f485ab 0x1ecc3ac83cd0ee1 0x11a43dc84fd0306) (w 0x1ed40ed82d50f62 0x165c4dd41db84c2 0x1ed422a82610ed2 0x76c00c84690f72)))) (q (q (q (w 0x76e3d082d50f62 0x2a4423482d50751 0x1ebc3d2846303b6 0x131c1b6818c8653) (w 0x643d586170a6e 0x17a42f582610342 0x1eec30c87b30f62 0xb540c184670f72)) (q (w 0x1e9423181db1522 0x11a419487a10f5e 0x6362f480188307 0x18ea0edc7b90b2e) (w 0x87c0e18797008e 0x1e6403587df060a 0x243cf87ad0f46 0x122469740478ee2))) (q (q (w 0xf742ab81a114da 0x1e7402387a714aa 0xb4c33689510306 0x1ec43d987bb0c32) (w 0x1e7c3dc82a50552 0x11e1508c930012 0x55c18181250281 0x1e5c03081270c76)) (q (w 0x1e546cf85370a82 0xb646718e690bf2 0x11c4de823305a2 0xa8415482a51926) (w 0x1ebc3d687a30f32 0x1d44336895103b6 0x243cf82d30e66 0x1ee43d987bb0c32))))))))) (q (q (q (q (q (q (q (q (w 0x39a46d88cf4808f 0x62092c0090466 0x3142f484511222 0x4943ce81790516) (w 0x1d0402385c509f6 0xb4c33687330d3a 0x18640c180090f3e 0x76c3d887b30f72)) (q (w 0x4b43cd40478f76 0x8746ce4127984a 0x11e02387a0825b 0x1eca0d0c49b0f29) (w 0x1eac12c81a10eda 0x95402483fd07ca 0x1e943d78ae51aa6 0x1e9c02387bb0306))) (q (q (w 0xba40898bb68343 0x11c0c187af0342 0xc3c0938bb68227 0xaea093c7a50f5e) (w 0x18403c879d0fbe 0x684119807c8343 0x16245eb821d0782 0x1243d8807d8632)) (q (w 0x60c4a481270262 0x1ebc08987a507ba 0x132c1ec41a1808e 0x76c2f484ba83b7) (w 0x107c2148ab10bb2 0x60c0898a550342 0x288c49641a1808e 0x19c43cf819d0cea)))) (q (q (q (w 0x31418d82a10012 0x10a4558844b0bb2 0x26c4a487b1083e 0xf741298a550746) (w 0x79c27d807d0306 0x12409381310342 0x44c52a83dd1292 0x1e943d787b1008e)) (q (w 0xce402740478306 0x1d9c3d9404f87ba 0x1e9c3cb810f00d2 0x1e940c18047009e) (w 0x1e543dd82590ee2 0x13e47a8d12808f 0x11e0238c850f55 0x11e02385e50f41))) (q (q (w 0x16d203ec1371625 0x126c1884113898e 0x17a42f580190f56 0x9843ca87b30a72) (w 0x17943dd80470f6a 0x1f43d341278f72 0x34bc08782e71ad2 0x60c3d287af0f56)) (q (w 0x1eec30d812704c2 0x1dc43ca80470f6a 0x1e9a03ec5e50f2e 0x12140f9844303ca) (w 0x112c06280b301c6 0x1f4540835b1932 0x1ebc0f3866d12a2 0x98409380090f4a))))) (q (q (q (q (w 0x17943dd861b0306 0x1dc425f80470f6a 0x7ca03ec5e90f2e 0x19d2098c069055a) (w 0x3d415f83350392 0x87411285dd1726 0x13343ac873d09f6 0x1e9c4c586710f66)) (q (w 0x1d244a8897b0262 0x243d287af0cda 0x1ed43dd861b04c2 0xf1c09385e5008e) (w 0x1f43cb87710986 0x1e8403ec5e90306 0x1dec0348850824f 0x4de25386868263))) (q (q (w 0xfbc3d5845b11ad 0x1c320c1c43f0882 0x6a4102419d9d1e 0x1984318816f111a) (w 0x23fa0d0c6631312 0x179448086190092 0x24020d4c8fb10ee 0x6a60d4861b0eaa)) (q (w 0x22820edc3ef01d9 0x12ca0f2c8a50c32 0x106a10fc16902c6 0xe449c849d07d6) (w 0x19404a8a2701ee 0x225c47081c10c82 0x22445c406580d6 0x1e4c30d878c8113)))) (q (q (q (w 0x8fc11e8a2681ef 0xa2c144816f02ee 0x186c42f42538c26 0x2262130c00910ca) (w 0x34a2144c8a50c36 0x84404783e5053e 0x17ac4698e450936 0xbc2047c7f70f6a)) (q (w 0x632108c2bd1d02 0x1984318829f84a6 0xcb2156c6130286 0x3f402d843f00ca) (w 0x24c0bb81790072 0x1654354871d012a 0xbc42ec8157043a 0x68415682a10546))) (q (q (w 0x1b8c321808f01da 0x198433189211386 0x8a406681430cbe 0x225c3da80570fee) (w 0x24309861b11c2 0x7d410881c10292 0x16c2504065837e 0x4bc1f883eb0266)) (q (w 0x2f408580a905ae 0x19a451386b50d42 0xab4151827b02ae 0x5bc33081c10292) (w 0x50c32f865702ee 0x23e0338613019a 0x2f408584070151 0xa8c13d8a270132)))))) (q (q (q (q (q (w 0xa7c0bb816f019a 0x1984318808f01da 0x33403381430e3a 0x241c3fe87bb044a) (w 0x184c03288ed1146 0x19607b82610012 0x24e470861b11d9 0x55c51380391b55)) (q (w 0x1ed402b82a3012a 0x1eea04ac1c10292 0x5dc04a861b011e 0x87453c871d0712) (w 0xab415082f11906 0x1b8c32188470876 0x50c33086630342 0x9842df861300ce))) (q (q (w 0x3b422a80930512 0x1fda047c00908d2 0x23a07ec7fd0c36 0x2403284690252) (w 0x1f2032c0fd01ee 0x234a03ec129019a 0x14b42f385ff0936 0x23cc73984e70032)) (q (w 0x23e004861b0db6 0x241c47c82251249 0x13ec2ca808f0343 0x11a42ee85d9145a) (w 0x26a40d882610352 0x50c33087070cbe 0x3dc07e80670c26 0x68603381a0811f)))) (q (q (q (w 0x1c5c6bc84c70319 0x23cc14582a30c5e 0x68430d87b50db6 0x16fc0e08149145a) (w 0x1c1c318819f0126 0x19c30981430cc2 0x98407e807d01ee 0x19416c82db00ba)) (q (w 0x242f281a90362 0xc841f489388423 0x1a440538a270486 0x90e0a481c10cd2) (w 0xa340bb81f70129 0x1ed408182a30486 0x2560e081490c26 0x1c7428d816d1a1d))) (q (q (w 0x25430d82250342 0x29e421f8bef0712 0x3b4423821108aa 0x18c43718643011e) (w 0x50c33086630c9a 0x1740b1819f00fa 0xb4416d82eb05b2 0x24c07e806700ca)) (q (w 0x9840d880f70512 0x6a400486130bca 0x378435740658196 0x4cc02d8415079e) (w 0x42c05482d7025e 0x19a451386a1017a 0x5242ad82a302ae 0x5bc330861b0382))))) (q (q (q (q (w 0x197c32b871d02ee 0x3340a186630c86 0x38202dc0670c26 0x16c13d808f84a6) (w 0x50c38e86610c62 0x1f8c43f80cd00ce 0x1e843e2877d18fe 0x21c443388790c36)) (q (w 0x2430980651096 0x18c4047405b8352 0x19c15581430cc2 0x1e843be887d06fa) (w 0x184c43888670092 0x6a2032c05b0352 0x19843188065053e 0x23e30980670286))) (q (q (w 0x35e2049c5e900c9 0x2433288f7098e 0xfd42f583ae812b 0x289c05e810b0152) (w 0x87438e817704f6 0x25476a819505e2 0x15643eb80930032 0x19c0a186610e0e)) (q (w 0xa8464982ab0c26 0x18bc38b805b00ca 0xa9c0d481c10546 0x1942f28149011e) (w 0x228a047c05b0092 0x227c30c80938bca 0x23b204ac05b0092 0x23a2054c6190bca)))) (q (q (q (w 0x16c04780a90092 0x16a047c065012a 0x18643dc40958092 0x2542f280a98f76) (w 0x37a047c065011e 0x19404785e50092 0x1864681406580b6 0x212c004804910c6)) (q (w 0x1f4032408f8012 0x1e84004805b011e 0x16c0478065019a 0x16c024836680cb) (w 0x1524307405b80ca 0x186443140658956 0xa44066808f90ca 0x124054834501be))) (q (q (w 0x33409340958012 0x23e430d88f2817b 0x23e004808e8197 0xd140bc806701c9) (w 0x124054808f01be 0x23da081c05b01cb 0x3b54085c8f90c32 0x124097c2db032a)) (q (w 0x4cc024837c8267 0x39408541038206 0x4ce02d8ed50092 0xc6c046839f0111) (w 0x11c427c81050492 0x17a457684cd08aa 0x2450d831306fa 0x5b4085821f03ea))))))) (q (q (q (q (q (q (w 0x1984326805b04fa 0x3340a1866312f2 0x184c1a28067011e 0xdf42f480d0811b) (w 0x2241e383bd0636 0x5b40468a770aea 0x19c0668b9d04fa 0x39404783450216)) (q (w 0x2541508a1301be 0x2417880490152 0x236099810300b6 0x3963f180cd0f41) (w 0xf02081c6130516 0x186447f410b87ba 0x87404a41339202 0x220a046c05b011a))) (q (q (w 0x25617d82fd151a 0x2614253816b132d 0x1d6a0b5c08d0956 0xa5413e821d0a2a) (w 0x214466087e9019a 0x5ac04a87a70012 0x2344e6809500b6 0x48604689cd0242)) (q (w 0x2320b5c4d902e1 0x1fc4046417782e2 0x2c6c2c784cc832b 0x145c12882490d16) (w 0x14ec19c846309be 0xd8c1ee816b0012 0x25440cd416b94aa 0x6418d81830dd2)))) (q (q (q (w 0xe042f185e1132e 0x4a42388313011a 0xd8c0b580ed0bca 0x5dc0ca83dd14aa) (w 0x7d400480950242 0x23204ac08d0702 0xb0417841218bc2 0x3b20bbc00902d7)) (q (w 0x1e843f18a730a8a 0x24309886910de 0x15a42618cc108aa 0x17942f181710c0e) (w 0x48400c80950746 0x486046854909b6 0x65634689ab0335 0x1df410e806b0406))) (q (q (w 0x184c2f285e30aea 0x484046809500b6 0x16cc2b781768337 0x61c548860f02e2) (w 0x182c1f0838110d2 0x2342f281210336 0x21da090c08d12ae 0x61e3098ee10ece)) (q (w 0x28540c38e610fc1 0x130465f8195040e 0x5c430485750a2e 0x25402d80090c26) (w 0x23416e8121046e 0x5c204ac08d0bc6 0x8dc04682f10376 0x30c2046c0950242))))) (q (q (q (q (w 0x39442540958012 0x186c43c40e58012 0x186c47d412190fe 0x1f409041879202) (w 0x98402d800904fa 0x234a0cac08d01fa 0x19c07e419b8c36 0x39414841a181ee)) (q (w 0x16c3be87e318fe 0x6a62f280e5811a 0x92424d81db00b1 0xd3c46989071c8a) (w 0x89400c84cd0c92 0x1f414885e90bd6 0x5e406584d701ca 0x1dc07e81a1032a))) (q (q (w 0x7d4004861301ee 0x6a413084a300b6 0x59c02e4059811a 0x46202dc16902c6) (w 0x11a40d7407787de 0x236203ec2ff060e 0xf3402b408d8336 0x32e16c82f080af)) (q (w 0x396476861911d1 0x87a08cc0db01d9 0x351c0bb419582ce 0x184c02c80f505e2) (w 0x334023419b8bca 0x3b84425828f12ea 0x4a476f40478012 0x40c539869b01da)))) (q (q (q (w 0x11c3f087e70fda 0x5c42b484c308aa 0x640b6847d00ca 0x178c30785e11b76) (w 0x17940cd816904e2 0x3d417882a10012 0x1cd2023c61300b2 0x179423e8047097e)) (q (w 0x8cc2f2847c808f 0x184c02c80f5008e 0x19605e8974808f 0x11542348c2101d9) (w 0x33468885ce819b 0x43c09f86610dc6 0x641158dcd0012 0x3d402380650bc2))) (q (q (w 0x2543df861300b2 0x180c2d68d3e8207 0x4dc1a9839282e3 0x183c2ea84ab097e) (w 0x21ac6dd8d9102e2 0x21e43be80cd104e 0x21dc3e2860b10d2 0xa3c330816d0dc6)) (q (w 0xe046e680650b26 0x179456880190542 0x11c00482f10bc2 0x184c02c80f50206) (w 0x35542f187dd012a 0x2561f78610808f 0x5f42af855d19ad 0x1a46ca410389ce)))))) (q (q (q (q (q (w 0x381c542814e826f 0x16407a86550426 0x11c16e82e10c26 0xa3411e810282e3) (w 0x18400c816d098e 0x29242f082130132 0x4dc435865502e2 0x21a43e2887710ea)) (q (w 0x67c433880710e2 0x1f8c032877d10f2 0x184c02c80f5045e 0xe0416f82e119ba) (w 0x11c16e80091096 0x19843838631085a 0x40e33189790c86 0xb8466e822f19e1))) (q (q (w 0x3d402382dd05be 0x292209bc61300b2 0x1dac43580610caa 0x4dc216810303e6) (w 0x3d43f180650efa 0xb8466e861300b2 0xb74004884b05be 0x181454e4103808e)) (q (w 0x2408180ed08d2 0xb7416f82e119ba 0x26440a14103808e 0x1f8c034816d00ca) (w 0x15cc155886b1b76 0xac43be87a11b3a 0x8bc081847d10fa 0xb7c16e884b19ba)))) (q (q (q (w 0x3d4004804705c2 0xdf4023c61300b2 0x3d409284a28207 0x4de023861300b2) (w 0x4dc0dd81b51c41 0x11c25182330206 0x40e309805901ea 0x1a404483dd0569)) (q (w 0x128c119800900c2 0x184c02c80f5008e 0x3b468e8982826f 0x19dc354832d13ba) (w 0xe401a84df0302 0x282c0828527034a 0x6540f2800908aa 0xf7432680a90206))) (q (q (w 0x8cc0448a771b3a 0xa2c02c80f50946 0x4dc0a186610c62 0x11c047806501be) (w 0x155c26140358c26 0x8cc1ee8a77006a 0x184c02c80f50946 0x21f201ac0470112)) (q (w 0xd415082ab0196 0x8cc04780a902ca 0x184c02c80f50946 0x7c40bb4035808e) (w 0x29dc01a80398966 0x3d425182330112 0x11c081861300b2 0x128c1198038806b))))) (q (q (q (q (w 0x184c02c80f5008e 0xb641be40398206 0x131464f4089808e 0x1fc08d81330a62) (w 0x84c10c8d91037e 0x26f4150828b02da 0x14dc01c81650112 0x16407a84a30466)) (q (w 0x18c432f871b0206 0x37c09b81430cc2 0x184c023808f00ca 0x26ca01cc0350746) (w 0xff431080ed063a 0xebc0a5823f004a 0xda42ad828b0856 0x9c4137818506e2))) (q (q (w 0x26f409980190542 0x7244bf85e919c6 0x18c405480e50012 0x12fc26081030cc2) (w 0x50c33189790762 0x7945488411026e 0xf1c1de82f3032a 0x128c11980390aea)) (q (w 0x37c309805901ea 0xd4023808f00ca 0x212012c04706fa 0x5b41be828b025e) (w 0x280426f80250426 0x50c33086310072 0x23c03280df026e 0x3d402384a30466)))) (q (q (q (w 0xd14081861300b2 0x15c07b4025808e 0x184c02c80f50466 0x11c07e4035808e) (w 0x9201cc0250092 0xafc19a40578092 0x184c02c80f50012 0x20640614089804a)) (q (w 0x30f40b0815f05c6 0x84c10b83350056 0x3d4004808905e2 0x11c012861300b2) (w 0xbc413481208113 0x1984318828b0542 0x85c0b680610286 0x1940448c3f0426))) (q (q (w 0xe4309805901ea 0x11c02b805b04c2 0x22606181208073 0x9400485dd08d2) (w 0x15c023822b00be 0x184c02c80f50072 0x16404480f4811f 0x9400484690c26)) (q (w 0x482044c04700ae 0x99406140a98bd2 0x22468a86710242 0x174004808f1b66) (w 0x8bc02b80470456 0x184c02c80f50072 0x3b1c01640df804a 0x17742f584cd0a32)))))))) (q (q (q (q (q (w 0x2406184690bb2 0x15c023822b00be 0x184c02c80f50072 0x15c09080df004a) (w 0x11c02b80a9008e 0x1dbc4228d14805b 0x11c115805d004a 0x3d401c822f00ae)) (q (w 0x176016861300b2 0x2b94683848716f1 0x9400481210186 0x174023822b00be) (w 0xd6c18781730112 0x3d401c822f0a4a 0x15c016861300b2 0x32c090402d811e))) (q (q (w 0xb1c1714039808e 0x7a402f82ed0072 0x62a01cc047005a 0x149419c846d006a) (w 0x17ac0468d2f16f2 0x30c07b86710bba 0x345409081870012 0x1946e682f11ce2)) (q (w 0xe413081b101fa 0xb4012804700b6 0xd6309805901ea 0xf1c046818b08d9) (w 0xd426185eb1316 0x39c409081870ce2 0x6c46e6828905e2 0x16c07e806501ee)))) (q (q (q (w 0x3d40128039005a 0x11c130861300b2 0x17c0e48120806b 0x184c02c80f5006a) (w 0x94024802d008e 0xb625780258112 0xce436e80531855 0xb4c01640359836)) (q (w 0x193a016c00910c6 0x1ec1e28005091a 0x73436e40398676 0x23fa023c2af0436) (w 0x114c024c31b0ebe 0x30aa02bc025016e 0x15c36e80530092 0x17a400c804702da))) (q (q (w 0xd447b83a30136 0x193c6d086cb004a 0x26ac0a08061185e 0xe8c04d81090e92) (w 0x474057800d000e 0x11e01284df0ff6 0x218c024c0db0e99 0x23dc60d89a71192)) (q (w 0x2bc05a87fb008e 0x941d1809b0212 0x218c01686fc808f 0xd43fd82b71192) (w 0xb608489130dba 0x26c08480490ff5 0xd643180250746 0xe8c04d80610e19))))) (q (q (w 0x1dc4644049804a 0x193c0b68ac10636 0x1fec024821b185e 0x26c00680b90162) (w 0x6400488630746 0x235c167823b0bd2 0x4d2024cb5d0bd6 0x228402480f902da)) (q (w 0x2443183a30136 0x945ae82cf0476 0x1ec3288e2c8093 0x17ac024800500af) (w 0x232400480348093 0xb461780490072 0x11c59e8009041a 0x16c8a10092))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2064447),(1,163424407602926079720237907974),(4,183),(7,1026919682631073931),(9,1026919682631073939),(11,13087326224),(12,1982578),(13,4908912642392955575482632607612978),(18,129),(19,13577938677303091789854),(22,5030550145405617605686745654820886),(27,63),(35,614080828296584180380810240120),(36,5030550145405617605686744782405654),(38,114363102224523),(39,38689574240771459292643390),(42,981898531509198990),(43,8043712757478907265159),(50,3691241495),(62,1121522765482541251),(64,981884780364947479),(65,131949784834078),(66,132503769047097),(67,516126),(69,810742502201614351),(72,4612231017210392854588),(73,12550373443),(74,34759975013195857113899037),(75,76171219006796747169390726),(77,639039),(78,119311441690744),(82,2028471242300489109506482273075206),(85,38690090862199910749888537),(86,1040455770481967273),(94,118201191227415),(95,138545579401307),(96,4722848421910810181674),(99,837765747488931879),(100,927808049665204302),(102,103372345032980684209872918),(103,9150566894760553275417),(104,133056410730662),(105,10551816859179364302865),(112,2072690),(115,14362787991),(116,13825630351),(118,14362787926),(119,1135026961186938955),(120,1523775),(121,104581381537580953562406990),(122,11677450286),(125,1000293334364073784938147889181),(127,103371201177185291808202822),(128,132505044082827),(131,74962293209726507498004688),(133,132505044336782),(136,6936818046012461760659),(137,896306371617738378730550288463),(138,4722776351121827160083),(140,963870379506655255),(141,76171477306276163790143656),(146,1135043461714346159),(147,1761304),(148,14362787863),(149,96768768565387),(150,132506722099249),(152,927841582420582415),(157,4888575750733854282908680588066872),(158,12214329398),(159,1288063580369010710),(160,1288063580369010702),(161,1288063580368977934),(162,972895730300936330),(166,199018853261347),(167,873790146729820294),(168,7158178969948368552070),(169,1121528813870080169),(170,124804368777350),(171,14905419600110310195234),(172,614090803558139176332473483398),(173,873793445264703622),(174,873797843311214726),(181,9150431837357522419880),(186,13208413748962376736809),(191,72542264201591581720363039),(193,103372308143959300899389462),(194,12322906976431257542670),(198,1532018),(199,86444911127164215275806734),(203,136345415245854),(204,1085489020795371696),(206,6862765290260271456278),(209,1612345298024603689),(211,7302553858654636807934968194465862),(215,8486475169637500305608),(217,59485062437019639940397353020015870024),(219,9150148073742861320220),(220,76171181554819358693769246),(222,1121528813870227632),(226,1342097980676988938),(227,1819512526527094794),(229,126456320385123),(231,102266259734699),(232,95669055742090),(233,102266125508746),(234,1035927977571672118),(238,93696215411453014768295958),(240,15053083657681976754216),(243,9298280542513307295960),(246,1612416773058781282),(247,1121528813870252205),(249,10551893428619366809617),(253,916151800548384033569820262416),(255,4722645732437975711782),(256,111834124798475051578310686),(266,1085494515534741673),(272,38689611206323248063561770),(273,13577348635934796931113),(276,131948911910927),(280,1859771),(282,1932092624492707862),(284,8486434621845811880075),(288,9150666051479267565703),(290,9150666051479267647654),(291,75264524642111064458494120),(292,571997215260460429914624344232),(294,9187505471139035340972),(296,571993285735001815661434486886),(298,8486475169637500330190),(299,1089971177462849682),(300,1024063),(305,8597218666330316988586),(308,1026924631440089256),(315,8458378879504237111869674378420254),(319,157244524453916),(321,13893132430),(329,571996610502402717420214378634),(331,74961038556363733322481784),(332,4219253743425422801922139166597142),(333,76171219011296498371879079),(334,12618117929805699014681),(345,9298280541963484004523),(346,72845455409661261185933454),(348,75264524642109966758838415),(353,113813212414094),(354,623997044361407791259610415304),(361,516151),(384,75264524642109967228846280),(386,4722830383870988599310),(389,111230473644493319979794462),(392,4612231017211466842174),(399,1794162),(402,37783396492999086156791868),(405,12027664488512367419398),(409,594280738806801738289658585130),(410,8486322025807343861928),(414,1040455772629491847),(415,1040455773166362759),(427,104581012602695073338212378),(431,1135044011537080521),(437,8597223189173478154382),(439,68915671597550781978534031),(448,16980582641),(450,119860459298954),(451,9298244508217119465614),(454,616563661211430903971785015490),(459,104581381672691135635120159),(467,74962330121229603585056975),(470,131944684052510),(474,1504245711217672206),(475,76171514199764864320585902),(484,1876187),(490,1116958686003912803),(493,1135039611141693582),(497,76171477306276165937881288),(505,846824135369716858559388114966),(507,12470404365078758055954),(511,8043712773423704948871),(513,1794154),(514,8523382168583599734931),(516,1089990970954121427),(517,981902380739747986),(518,7600851288121161105542),(519,1089990970819895442),(539,16107921520),(540,12618090910408166268998),(541,1540279456911474710),(565,9187568539678377894089),(569,927844335696650318),(577,1558295504352788506),(602,916151800548492188689950965810),(614,1982691),(615,2596457949037800486361735711146015),(618,10551947467966604615705),(622,16711983320),(624,127005338452137),(634,4612208498113751007292),(642,100057638731799),(645,66195846802871445708161179),(646,13282160193960348811304),(647,13282196222757367775272),(648,13282196226605859799080),(656,10588822942266880737311),(660,9150666051479267508390),(681,138554573168812),(682,131957301805227),(683,138554371711148),(696,11142342353119804121105),(702,316947410474810426097557692478),(721,72846193301955953345216706),(731,12766074691113890070554),(732,109412029908202684592807978),(749,1121523865061097589),(773,2072805),(774,38689869393186286123597850),(778,15680250435441118732358),(779,28455206974),(784,14351864145614343323654),(786,14499438098204019736582),(787,15052930516600733884422),(789,14942159955973048975366),(790,15089733908562725388294),(792,3449143),(795,3547439),(797,14315123789751604543522),(802,1139525068826968235),(804,1135044011537260713),(807,981898531508961418),(808,8043712753078981705863),(822,28992077886),(828,1035927973007777808),(844,14020088508102268911676),(846,3547447),(850,14647165200672710262850),(851,16175112399),(855,14942313105852063088706),(862,1035908187906162790),(865,109417084915054882671157278),(869,1035945575462789254),(874,1080944184179867760),(875,3187027),(876,98967590600732),(877,8855473083357954695207),(878,1116972981198831736),(879,102259883237391),(880,981903479982874762),(881,3449175),(882,15827788350986566361114),(883,3514711),(888,68916852360328080130695362),(889,98967590600810),(890,3514715),(892,80273610948714),(894,1288077325875011610),(898,119852069642270),(899,3449191),(901,599232500292505204447992463560),(902,576494839244439566),(908,1026919682631098536),(909,3416427),(911,3481963),(914,13318999609771288756258),(918,4612231017210124419128),(919,4722645736836559159318),(921,27717009470),(925,3449203),(926,4612194984014522073136),(927,28186771518),(931,27918336062),(932,28723642430),(934,576494839244472342),(938,2072682),(940,4612194984016132833342),(943,38689869460746876463071270),(944,3383667),(945,4722929496601989447742),(946,4722888963654916128830),(949,1288077325875011598),(950,38689574245281106435366974),(992,37783101309046415067316241),(1007,4722830383871055749134),(1010,15975961257584114221070),(1023,10551816859179364335633),(1026,69520097636362101646024718),(1029,34456821063449881121734662),(1032,846820508149126327687409426454),(1034,12765664863547799822362),(1041,4722911475605067776056),(1045,1135006073687965820),(1053,1089990971021189321),(1094,11437373169657520111647),(1101,1932092074401251350),(1102,4722888963653842223154),(1150,1089987120515678387),(1159,4722776344522677002254),(1162,1026942225639678146),(1164,113813011112078),(1172,3449209),(1181,3481959),(1187,74962256293719262832951494),(1192,3547423),(1196,1288168046523809839),(1198,8043712770668483002454),(1212,3481935),(1213,3514703),(1215,8412566580757278351528),(1216,1134987379708313724),(1217,1040449725382910154),(1219,75264524642109965081100456),(1220,3481903),(1221,1026937277300465858),(1235,1040432131183337622),(1236,3416445),(1237,3514655),(1241,14315123807345938333762),(1244,14430003350),(1246,132503769120943),(1249,3416411),(1258,8486484121854260568154),(1275,63228831621150),(1288,1026919682631073959),(1289,136351858475181),(1293,138554371571884),(1299,2170465435547780508135207559380998),(1300,1135043453391888414),(1305,1630414672786972770),(1309,837765749099577482),(1313,8892357580805304344770),(1314,13208332681418425950255),(1315,103915594293390),(1316,96218677321870),(1321,9298086821201158496334),(1327,13577366650333239574576),(1329,1040449725315760270),(1333,102816686661805),(1335,113812943978638),(1339,132506990534832),(1342,1026942225236975816),(1344,1026942225773822146),(1352,1085492868750647490),(1353,9298280542513307254996),(1358,136905573990569),(1359,819684822149750799),(1360,819750793317179407),(1365,1035883993079472151),(1368,136903627784342),(1369,3209985700644520189966),(1371,132506990739625),(1372,13356005721448725102666),(1373,1121528813870252208),(1376,1040449725517127830),(1387,114363102478471),(1388,117659958239255),(1393,75264635363109006095343816),(1394,136903963369680),(1398,15906570445),(1407,1121530463808970968),(1417,1040450275608510671),(1430,104576695564619044209549341),(1438,7158129430352400441490),(1447,119857170538634),(1450,114852675792886373922201692),(1451,1135041812513841332),(1453,74962256293718159898493070),(1454,1116996623987441784),(1460,12617908281),(1465,131955691249870),(1468,8929206035155875692742),(1473,114852565094406983399596124),(1478,1089975025887764626),(1481,1044962122311327951),(1484,1089990971021205705),(1488,8560329705972183711912),(1490,8523422700980246069390),(1492,9187505488733838868674),(1493,1121523315976560841),(1501,111225787635561995961163824),(1509,1612416766616059942),(1517,122407096840658888262115334),(1519,819754099772031030),(1524,13651153627726985224245),(1530,968382784086392978),(1533,1914089222441812010),(1535,1135039612819472587),(1546,13208332681419164295238),(1547,1089990971155439762),(1549,1040449725315375251),(1552,12618090910408166268950),(1553,13651153631026661310546),(1555,1085463729074946190),(1557,932356186829086859),(1559,8486322025257252274310),(1564,62127843434526),(1571,10551947471814895312910),(1578,1103514961828012178),(1585,873796744135131270),(1590,7158124910807975280774),(1591,932341891634380939),(1592,69823804979453883109982342),(1594,1040455773166624934),(1597,2089335797133173826439968242941962),(1603,12214550582),(1607,8412692696942356586638),(1609,132503702012077),(1615,127008760782983),(1616,1121523315976298665),(1619,1121528813870399654),(1621,1085467577835462710),(1628,13651113095330943262770),(1631,5301985295),(1632,13824811023),(1637,111225898279992691517685777),(1642,19948973322278186973741062),(1652,56826413423925238221193362),(1653,98967590600734),(1657,1121528813870244016),(1658,1135039612819210412),(1661,8523413693231168536710),(1664,102816551747638),(1677,117570471175457090184601610),(1681,1135040155125456912),(1684,56826413423925238221193367),(1688,132503299317935),(1691,972895731106365586),(1692,1040455770549117063),(1695,8412706208291061620930),(1696,1135044011469701289),(1703,38689574240771459292577806),(1710,12765628834750780792858),(1723,1117010367546597430),(1724,891425031574052344718489354278),(1725,1117024664621293736),(1730,14765654105),(1739,132505177284623),(1740,122406174417886809864421391),(1742,132506722099376),(1748,927841582420713487),(1750,13208386729564038815782),(1754,9150404784419448447030),(1763,623997044361407791257462661287),(1765,96768767614991),(1766,136901815558313),(1773,1010267275345448851108805279782),(1782,569518312424582741825109966982),(1786,9298276032309361516649),(1788,114852565058373786857340957),(1790,75264229273503114548084790),(1794,932341339932188702),(1802,1116991675178483832),(1804,9298122849998177460310),(1806,13355924648408021327914),(1809,132503500611645),(1811,8892267494516890919078),(1813,1121528813870096557),(1814,932341341542989959),(1816,104576695600647841765384221),(1817,1002758937318736161087940681743),(1821,1035945570160394329),(1826,1080983764852793371),(1832,8043744286519219970071),(1843,1080962878159519856),(1849,108203104088588605979025455),(1854,10552519497139372679182),(1855,309517351944682999927846182926),(1856,131953543487662),(1861,981883686357368922),(1869,1135039061318017102),(1878,91282754655763501980893198),(1892,1040450275608486038),(1896,8412692695292820635790),(1898,138554640228521),(1904,119859249930267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2578002 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb471682970435 0x1f5a016c049008e 0x235c3a489ab188e 0x1843fd85eb006b) (w 0x941d1809b1492 0xcd41b78c2e8073 0x1c01c88eb0222 0xe45ae804709be)) (q (w 0x232406d802c8093 0x16e01c8b5c80b3 0x318c05c8ac100b1 0x16c08882cf10c6) (w 0xe4450804911ee 0x126023800d000e 0x1845608ab31191 0x38541158217066a))) (q (q (w 0x318c05c824b10c6 0x1c450823b049e 0xb3a006c2a1001a 0xe4024800d16ba) (w 0x1b72006c7fb008e 0x2ae4482404780ae 0x30ac1e183dd06ca 0x1d7c30b831b0e3e)) (q (w 0xe8c04d88f7098e 0x35ea024c02500f2 0x15e27783c30ade 0x218c01680db0ff5) (w 0x15c19c88c90322 0x12401c84cd18de 0x11c03c821b02da 0x17a400c88ff001a)))) (q (q (q (w 0x362f585e5121a 0x9447f8d4f11ad 0x1db42f98764805b 0x96430b871f0a5e) (w 0x13a01cc02506da 0x19f419386a5182a 0xdb406081c519aa 0x11e012873f0e0e)) (q (w 0xb424883c7020d 0x11c021803f1aba 0xfd41f783ed1192 0x14dc29f85410072) (w 0x1c7c089852f120a 0x1d2430b80c10dea 0x243446b825906da 0x23fc2f285eb098e))) (q (q (w 0x227c47b85e90032 0x3445b81f511d2 0x244314019804a 0x9401a402d85a6) (w 0x17ac3fd802d00c2 0xd6012870c805b 0x234a024c25910fd 0x1fdc47d8907099e)) (q (w 0x1d9202bc0250002 0x16601283ef0b2e 0x9424b85430ec5 0x1762bd84cc80b7) (w 0x103a02fc57b04ad 0x942e140778af6 0x23601285c48113 0x17da047c57b0811))))) (q (q (q (q (w 0x942b140a9804a 0x2d601285f88163 0x17b205cc0250bf5 0x942b340c38af6) (w 0x37e2bd8a928197 0x2de2072c0250e5d 0x9439940f78af6 0x3f6012866c81f3)) (q (w 0x1d1a081c0250e7d 0x943a44105804a 0x47601286168223 0xd7a090c0250e99) (w 0x15ec5cc412f8af6 0x4d6012857c8267 0xb1209bc57b08d5 0x15ec0f341618af6))) (q (q (w 0x5ce0128d4e82e3 0x1d920bbc0250ebd 0x94665417d804a 0x61e2bd8d228303) (w 0x371a0c5c57b0c91 0x940ff41918af6 0x66e01287de832b 0x12d20cfc57b074d)) (q (w 0x9441141a18af6 0x6a62bd883a834b 0xc120d8c57b07e5 0x15ec5c641bb804a) (w 0x76e0128332838b 0x20120f2c0250c19 0x15ec38541e7804a 0x7c62bd8c5483d3)))) (q (q (q (w 0x133a0ffc57b16ad 0x94487420d804a 0x30601280c08423 0xd5a10fc0250441) (w 0x9418542218af6 0x90e2bd8c16846f 0x4ea127c0251139 0x945aa413b804a)) (q (w 0x2ae01280aa84a7 0x6e2bd80250035 0x23f212bc02504ed 0x9414c42618af6) (w 0x456012811484cb 0x342027c025009d 0x940ce40d18af6 0x1de5b98076804b))) (q (q (w 0x1d420cec2591201 0x1b94088427781f2 0x2fea13dc2590936 0x22c413ec11d098e) (w 0x14c2144c09b115e 0x47438f821f13aa 0xa462f28000851f 0xa3a14ac45515d9)) (q (w 0x6fc29b828f806e 0x1c7c0e58530852f 0xa5c2f580f1023a 0x6fc14481bf0a6e) (w 0x7a40d742978a6e 0x67405f8310835f 0x17ac46885e51202 0x7a41c688fe83d3)))))) (q (q (q (q (q (w 0xa5c44a853709b6 0x179450d839d061a 0xa5409a429983d6 0x67446882991186) (w 0x7ac2f285eb1436 0x23c429b81bf0512 0x4d614b8877052e 0x1741db81e911fd)) (q (w 0x30c2a981cd0012 0x4d40f585370eaa 0x15ac69c840c8187 0x17942a9805d09e2) (w 0x30c0f581d103a6 0x214046419d826a 0x2fc05487571252 0x33d447f84fb0b2e))) (q (q (w 0x24040ce82090566 0x7442f282c70aa6 0x14dc46880c303a6 0x388a042c13503d6) (w 0x100c04240bf8542 0x329c10482b2810b 0x67614d84f08187 0x1d4404680bf0169)) (q (w 0x40c07c85971252 0x13ec43f80f110fa 0x14dc2a980c3033a 0x7ac0e7813500ba) (w 0x212c169821e817f 0x6fc29b886b10de 0x2405f85e3010a 0x21ac10f886e817f)))) (q (q (q (w 0x22dc1cb87fa81e3 0xa842618455034a 0xa4408886f505e2 0x25c27884fb0ad6) (w 0x1409a805d076e 0x155c0e682c70bd6 0x17942a98a1b073a 0x25e00481eb017e)) (q (w 0x234239859701dd 0x235a05fc5eb0bca 0x14cc05f88b7043e 0x40c08e89290e3e) (w 0x6fc29b82f10542 0x13ec06185eb010a 0x1740e8819d0ad6 0xb1c2f28553026a))) (q (q (w 0x40f5809703a6 0x7ac04b81d30bca 0x14dc07888768003 0x38418f8049037e) (w 0x472000c001031a 0x26c468895d0c2a 0x1fca024c31b0746 0x1f42042c7cf188e)) (q (w 0x139426389f70422 0x4744a8893b010a 0xc6c1d1809b01fa 0x1b2c216804900c2) (w 0x33d427d830d15ae 0x6340e883c10416 0xf5c02681d30bd6 0x136c18983990b46))))) (q (q (q (q (w 0x40f58a1b0612 0x3144d3818e8093 0x21662381430f96 0x2a204bcd850871) (w 0x1f2c4658e190936 0x19844d486e3012e 0x222042c0850cbe 0x126c12b87431b0a)) (q (w 0x1ff451487bd0fd6 0x3942042c18d010a 0x60a04bc0c5134e 0x25c0a186610dc6) (w 0xb4042895d0fda 0x12426f82930186 0xb2c67a805d09f6 0x18410585eb031a))) (q (q (w 0xf040e981d10636 0xf5c1cc804d0b46 0x155c50d83130612 0x26c0f5853709b6) (w 0x21d2024c0010746 0x74a026c87702ee 0x7ac02485e50202 0xe7432240498002)) (q (w 0x402485550aa6 0x13f46d6400183d6 0x21d4739884a8093 0x25e383808590ee) (w 0x127c24e86af01f5 0x6b412983250a0e 0x8cc6498cf48153 0x215c42e80a910be)))) (q (q (q (w 0xa84432884d1006 0x1d043a8808909f6 0x21946da872d01f2 0x4f43e184550bca) (w 0x3402054c46910c6 0x1f0c3f08aa10422 0x2a642580a9027a 0x4443738c21190d)) (q (w 0x2a4076813d08aa 0x6ba054c0a90252 0x19c0cd40bf8266 0x3c644687e281c3) (w 0x3ee0af81c90669 0x442047c41d011d 0x99c17841019136 0x4f624d8814826b))) (q (q (w 0x1a620afc2331575 0xb4c42c418f84ee 0x6be29c827c833b 0xc54475809d01bd) (w 0x23ba04ec4d9062e 0x89407040df8c16 0xc4424d87cc81c3 0x3320e7c009033a)) (q (w 0x23ac04e84dd0252 0x1b8c439818d039e 0x17bc004819d0206 0x238c29c83c9119a) (w 0x27606f88df0d4e 0x5a467580650069 0x67442c816702c6 0x58c0b4808b0012))))))) (q (q (q (q (q (q (w 0x22e04e88ad02ce 0xa4018848b0789 0x27600480b301d6 0x3363fa80d30f15) (w 0x3ac014803107fd 0x27420583130012 0x1bc41e140318166 0x276327808b05fe)) (q (w 0x2cc04e802901c5 0xa601884490012 0x24014800501c5 0x7dc2b840298166) (w 0x22c4c540318db6 0x2ce0458946813b 0x3b42069c08b1521 0x22c57140df8116))) (q (q (w 0x4e045801281d7 0x2ea2007c08b001d 0x22c48a41638116 0x5a60458ba482cf) (w 0x290a0cec08b191d 0x22c53e41cf8116 0x74e045836e83a3 0x1c620f4c08b12fd)) (q (w 0x22c54041eb8116 0x896045824c83ef 0x2842126c08b0719 0x22c12442538116) (w 0x91e04582468493 0x9a212bc08b1a7d 0x3540ee408b8116 0x13ec27b87f283bb)))) (q (q (q (w 0x6940b6831b09c6 0x1e5c15581dd053a 0x44437380fd0d3a 0x16fc3f58197010e) (w 0xbdc17c8c22810f 0x1cec433818d032f 0x4920d2c2e50206 0x1d04150808d09f6)) (q (w 0x1d8411981e9137a 0x6942cb81971062 0x6342f288a31daa 0x13c44041258b7e) (w 0x8cc12c83c719e6 0x17ac4c3888902be 0x9e4179818d00ba 0x227c1c088a31daa))) (q (q (w 0xa4764404f824a 0x13c43340299626 0x4960b18028809f 0x472027c04f1125) (w 0x57e0bc84eb1276 0x25e42758dcb0769 0xbcc081811d0e0e 0x223c16982f905ea)) (q (w 0x15ca0cbc233009e 0x14bc27d85370466 0x474383871f09ca 0xbcc0cb809b0206) (w 0x223c44982f905ea 0xb940af409b809e 0x13c447809b1062 0x24a027c2f905e6))))) (q (q (q (q (w 0x24e08e871f1572 0x224a04dc4690051 0x225c17c82f50126 0x13e43382d3009e) (w 0x24e01481671305 0xce4014846301bd 0x13c004884c81bf 0x1bc08b8140809f)) (q (w 0x45e15587fa80df 0x57e07680c502d1 0x13c0a18e33027d 0x13941a58088827f) (w 0xdc08840898a06 0x3f601b80fc8223 0x23ea082c0370209 0xdc07c4167898e))) (q (q (w 0x1fdc722812081f3 0x1fdc0328037086e 0x65c004885e832f 0x48601b8120832f) (w 0x80a0d2c0370409 0xdc1034203806e 0x50e01b8142840b 0xa2a0a0c0370281)) (q (w 0xdc1434207806e 0x9a601b828c84b3 0x289a01ac0370069 0xdc3964277809e) (w 0x39601b80e484f3 0x472081c0370205 0x13c315411d806e 0xa2e027862c850f)))) (q (q (q (w 0x1882146c04f1365 0x13c3124291809e 0x3d601b80f48527 0x311a14ac04f17b5) (w 0x13c66a4297806e 0xa6e0278c7a8533 0x1d620b9c03702e5 0xdc0bb429d806e)) (q (w 0x5f601b817c82ef 0x1f02048c0370121 0xdc39e429f806e 0xab60278d988547) (w 0x652157c04f1a35 0x13c4054195806e 0x79601b81e48563 0x3ab20f9c03703e5))) (q (q (w 0xdc18842b3806e 0x83601b820c856f 0x13d2108c0370421 0xdc06042bb806e) (w 0x87e01b821e8183 0x93a160c0371cfd 0xdc0bf424f806e 0x2ae01b80aa82ff)) (q (w 0x1ffa162c0371cf9 0xdc00d42d3806e 0x6e601b81b88037 0xa0dbc037036d) (w 0xdc1324003809e 0x45601b811484cb 0x16a012c0370049 0xdc023405b806e)))))) (q (q (q (q (q (w 0xdc02c4047809e 0x16601b8324809f 0x4020d7c037035d 0xdc0c74101806e) (w 0x9f601b827c831f 0x332026c0370099 0xdc0ee40cd806e 0x1be01b806e83bb)) (q (w 0x32aa01bc037027d 0x24094413f8012 0x1f603e824c85ab 0x90e01482431581) (w 0x42a126c3e50201 0xf1c15142d786fe 0x3140a187e28547 0xace03082b285bb))) (q (q (w 0x298c0028051185d 0x146004807906fe 0x7dc04e83fd091d 0x1e41e089190022) (w 0x9a028c05106fe 0x4a407c81210e52 0x178c095821d0466 0xf041e380090212)) (q (w 0x9e028837f00f2 0x7dc24781290499 0x9c615831b1232 0x3b4008807906fe) (w 0x3b2013c00900a2 0xff41f281290202 0x240fb809d091e 0xc6c1e089190022)))) (q (q (q (w 0x40a028c37f078a 0xc433c4097812e 0x25a018c2b3075a 0xc40e7857709f6) (w 0x3f431b81e7043a 0xff42f5805d18e2 0x3d40048011000a 0xc7c0288061004e)) (q (w 0x66416e844e800b 0x18dc0f3821d0062 0x24c08880fd1356 0x4400285eb091e) (w 0x9c07a800906fe 0x212a002c05100c2 0x4443f189ab0ed6 0x1407685eb00c2))) (q (q (w 0xb5a002c0510012 0x212a008c0050096 0x47c425403181b6 0x5da028c009000a) (w 0x5e414584ff0c4e 0x21e443a8807010a 0xc402880d710ee 0x26ac3838141003a)) (q (w 0xc7c08881030242 0x3d4084803b0746 0x1408f8011004e 0x8fc13440118012) (w 0x47c00887e2803b 0x47c3f14011800a 0x36c0904027800a 0x47c084884b0063))))) (q (q (q (q (w 0x4453180ed004e 0x24002804b06fe 0x14bc0ef8298800b 0x472008c36d1c3a) (w 0x8d2013cdad1276 0x2ac07281110afe 0x18ea01dc2ab01aa 0x58c57f404b8522)) (q (w 0x126c0db4051837a 0x55a042c5bf0122 0x165405a4093855a 0x35614986b2812f) (w 0x47e3ec81b70fa5 0x9a2095c16d04d1 0xd434e8061018e 0xae410b40c781fa))) (q (q (w 0x5da0ccc2330186 0x30200fc01f0042 0x9a2022c043008a 0x8b407a41b781b6) (w 0x7260e480f483cf 0x2ae20fbc24101e9 0x309c07a42358756 0x3ee11680fa8483)) (q (w 0x1ff43fa83ef0071 0xe63f589f70fda 0x8b642e820d10a9 0x93642a8e310f85) (w 0x51e0a481470409 0x1daa149c0610589 0x85c07a42b38a42 0x53e0a78c74842f)))) (q (q (q (w 0x50a16bc2af0c75 0xa3c14442dd81b2 0x86e10d80f4851f 0x42a16fc1cf0785) (w 0xb861ee83db07c6 0x15d2039c07305b9 0x7fc22742dd8002 0x1460de805102c6)) (q (w 0x19443586df0069 0xb8e00481bd9096 0x212a172c1f30ef9 0x26ac16242e78012) (w 0x3140b480610222 0xb1617180db10da 0x3420a7c155029d 0x14202814f0056))) (q (q (w 0xce44dc8169058a 0xb8c06280db10da 0x34677081208057 0x18406f414f8056) (w 0x1e820b4c2e3006a 0x28ec0b6887d03ba 0x40c01a863100c2 0x5a4171886d000a)) (q (w 0x920b4c02b029e 0x5a60b480f50056 0x137c014846504a1 0xf4428741dd8506) (w 0x18ec1138a5f0162 0x18c14582910e2e 0x21fc0788539054e 0x21c443b87a10efa)))))))) (q (q (q (q (q (q (q (w 0x8f411f816d10f2 0x31c51d81990296 0x137c01280f50bc6 0x18c407c87290b7e) (w 0x21b401e80050206 0x48402e8bab03ba 0xac01a8061029e 0x2442582e302d2)) (q (w 0x36c068402b863e 0xf601582e710da 0x4444d5829301bd 0xae171802b007a) (w 0xcaa01ec0c9116d 0x36c06c80d701aa 0x76414381c68193 0x4e40dd819b0086))) (q (q (w 0x212a068c0d701b2 0x37e00480d580ca 0x28ca078c9bd01e9 0xc6c0ab83c50a7a) (w 0xac40e5804d0346 0x9743be8063050e 0x18451d816d040e 0x48401a80a3021a)) (q (w 0x1a740028065018e 0x1c6c081870701fa 0x21d44038871020a 0x21dc004884b0056) (w 0x21ac03282e4800b 0x212c43c87c5000a 0x1600481111356 0x3d400480d50049)))) (q (q (q (w 0x98a002c005004b 0x389c6ce82b5041e 0xf7401580090466 0x240de8005004a) (w 0x3b8406f8120800b 0x1940904005800a 0x22dc5298cb8804b 0x143f1402b915e)) (q (w 0xee22d803a800b 0x1fa427e8c390371 0x1fdc3f987fb0fea 0x18e0aa8158809b) (w 0x3d203dc07b01e9 0x84c07a40c78326 0x37e10c80f481ab 0x3d2086c23301e9))) (q (q (w 0x8bc07a414f839a 0x56610780f482ab 0x3d203cc07901e9 0x62407a41698416) (w 0x64e10480f48313 0x3d20ccc22b01e9 0x7d45d041b9948e 0x71e61780f4837b)) (q (w 0x31c20e5cc6d01e9 0x2cf407a41cd83ea 0x74e0e980f483b3 0x3d2104cdcd01e9) (w 0x381407a420b94d6 0x7a60f480f4841f 0x3d2109c50b01e9 0x38b407a42199a62))))) (q (q (q (q (w 0x8ae0fa8e80844f 0x3d2117c1f5076d 0xcfc07a42339942 0x98e13180f484a3) (w 0x3d2112c22501e9 0x85407a4283866a 0x2b605680f4842b 0x3d20fac1f50491)) (q (w 0x34e407a408b8116 0x8e611c80f48493 0x3d200cc01901e9 0x54407a400d801a) (w 0xa4e5ad80f482a3 0x3d2153c33d01e9 0x30c07a40fb81f6 0x3d627080f48187))) (q (q (w 0x1ae1e6806b0309 0x176a0c2c49b031d 0xf94274824f09f6 0x314228844f0636) (w 0x1c1c07e869d04d2 0x10840b042b18206 0x23ca0b0cab101d6 0x1c94288416782ce)) (q (w 0xc6c5e58bfe856b 0x73e0e782df0782 0x496092830d03b9 0x2ca0eecded0c9d) (w 0xf40d840b394de 0x7cc3c5403d9152 0xc8c71d41b18fea 0xf601e81831022)))) (q (q (q (w 0x12162c5e50009 0x6bc3fe42df8bd6 0x92e125800485c7 0x1216cc2d90009) (w 0xb3400242c98592 0xb3e1678004859b 0x120c6c18d0009 0x72400242c7858e)) (q (w 0x53e0a780048393 0x1216dc2db0009 0x2fd400242cb8596 0xb9e694800485cb) (w 0x12174cce90009 0x82c00241d383a6 0x7a60f480048417 0x12118c2310009))) (q (q (w 0x324c00242138426 0x54e0a9800485d7 0x12045c08b0009 0x6400242398472) (w 0xb601680048033 0x12006c00d0009 0x3ec002415182a2 0x2840ea8586800b)) (q (w 0x160204fc0d7013e 0x2860ea88651b6a 0x219207dc3d511ed 0x22ca179c85b035e) (w 0xbd647988d30b72 0xabc064870f034d 0x4608a80108193 0x33d208ace9b0511)))))) (q (q (q (q (q (w 0x3c20d3c00504c6 0x4346a0822503d2 0x3bc263801083d3 0x47438f88f91202) (w 0x4607e895100de 0x131c1c381ed0785 0x1354067820680df 0x84404040cf80ca)) (q (w 0x20608889ab0286 0x3be3f982e30fe9 0x27412b81d10781 0x234204ec401033a) (w 0x67646788d9035e 0x31403280a9089d 0x43c0308121013a 0x2760d4811f0422))) (q (q (w 0xfbc030876b0141 0x4444d580ed03ba 0x6720d4c1030e76 0x6a40df8197013a) (w 0x5440cb80ef033a 0xb7c162814f037e 0x3b40948182813b 0x6a612688648307)) (q (w 0x15418d833b0305 0x444373809d00f6 0x5a416e409d85be 0xb1404e83dd05c2) (w 0x440898788813b 0x19403981b103e6 0x47438f81111356 0x46c0da80de8023)))) (q (q (q (w 0x674469407399ea 0x71409a805e8227 0x6c400882f48237 0x4444d5817f00ca) (w 0x44c08a811d0e3e 0x1412008c04d037e 0x4444d581430102 0x1fa42dc87ec8103)) (q (w 0x20209ac7f30fea 0x434039814380c2 0x47438f8011026a 0x6fc0e482c5013a) (w 0x1243fa401185be 0x5b40cb80810fe6 0x18408e893b01aa 0x2eec4c04073838e))) (q (q (w 0x74c35e86f90daa 0x1ca40e38073043a 0x1ce11c82c501f2 0x1ec04ec651044d) (w 0x71a039c23900e6 0x4a401e407b8286 0xbc01982e501da 0x1ec0a180070436)) (q (w 0x641628073009a 0xb7c08886e70022 0xb1408681a6800f 0x1e00880070033) (w 0x1fa43f68083043d 0x1f0a008c7f50ffa 0x5043b58e51021e 0x4444d580ed006a))))) (q (q (q (q (w 0x21945968850805f 0xce42a885d0f86 0x217a003c0070319 0x1fda01ec85d05e6) (w 0x6bc3c4407381de 0x1a041c78b00f7 0x16442f40ef859a 0x50e431885d10ca)) (q (w 0x27611c809d038d 0x22402784930365 0x27dc27e8b8300b6 0x1ff451487f70fda) (w 0x5043f787f30fea 0x1d444d5893b058a 0x3e4088811d0e82 0x274030800d0746))) (q (q (w 0x3bc00381090032 0x94019404f85be 0x1bd4003810901df 0xb1416f804f0222) (w 0x13602782c5009a 0x4840a080650261 0x4444d581318212 0x41c1e3817282ff)) (q (w 0x11c01f82c50072 0xfb41fa853703be 0x120c29784910722 0x1c1409a85b713ee) (w 0x1fcc3fa87e90fda 0x1c7c026817f0fde 0x13c088811d0dea 0x634003810905be)))) (q (q (q (w 0x1f3c0d787d0800f 0x484722810f0fb2 0x44c039803d00ca 0x6fc0e482c503d2) (w 0xb441044039800e 0x74c24d8283031e 0x83c3fe87f70f7a 0x18404087f50fda)) (q (w 0x11e00c82c5013a 0xbb41778191059d 0x20403082170436 0x27dc361404d858a) (w 0x13e3f987e90fda 0x47438f8047009a 0xb7c01c82c50032 0xf200cc18d000e))) (q (q (w 0xb140f48073004a 0x42400381bf0392 0xe040f440398032 0x3b2002c005008f) (w 0x1fb43fe87bd027a 0x18405b81411562 0x8e404e8123169e 0x1bd44d582c50212)) (q (w 0x1c00c80390222 0x1bd4077403985be 0x1c7c01c804f0222 0xb7c08482c5023a) (w 0x63400380050032 0x4dc0628160800b 0x1e017803508d2 0x95405f842101d5))))))) (q (q (q (q (q (q (w 0x3da00cc4690266 0x2b94187817106b6 0x66234801900fa 0x1201cc1fb0f05) (w 0xc6c0c140058012 0x13602e819f00aa 0x5640b4824505e1 0x1643fe404d809a)) (q (w 0x184016802f0fea 0x7ac0c4815501be 0xb140e482d105b2 0x67c08886e7009a) (w 0x65c00282df00ba 0x2da4103402d831a 0x184149816d0326 0x19407e869d006a))) (q (q (w 0xb1c16f80110066 0x44437a805d037e 0x63400282c5005a 0xb6416d8252805b) (w 0x8c405685290067 0xb6002802d059e 0x1b9c088404d8596 0x1e4059831b0306)) (q (w 0x67c0fb82df00c6 0x82a027c00500ba 0x15612580131426 0x13400280f5009e) (w 0x33c08b404f805a 0x49c69b80a904b2 0xa7c134886480c7 0xe416a80570362)))) (q (q (q (w 0x47c03180ed01e6 0x8ec08d821d00ee 0x1a7408886f51356 0x154081873b01fa) (w 0x5b401682df009e 0xb1407a805d0a52 0xb60c6804d000a 0x35da026c00114ed)) (q (w 0x1b9c34e843b040e 0xb54076811101fa 0x1304215814507ca 0x5b427680d3097e) (w 0x54402680e901be 0x9bc00085750492 0x33d417882a104e2 0x3b5408681eb0116))) (q (q (w 0x7240168005058a 0x2142000c05d029e 0x9ea026c865045a 0x214442a87c3021e) (w 0x13e3f0885d10ca 0xb410a808b059d 0x5aa02ac001000a 0x854086808b0432)) (q (w 0x1540008005005a 0x126c0f24001831a 0x4f2016c7ed0ffa 0xb3400040559386) (w 0x14e424d82b680af 0x217c42e886510aa 0xb1408f802d0062 0x14006819f01da))))) (q (q (q (q (w 0x17402b80010212 0x4c4000403185be 0x18e01881111356 0x1fa43fe827b0f79) (w 0xb1403187f50fda 0x408482df0062 0x18e03f81ca8063 0x1f0a03bc10d0425)) (q (w 0x197c432885500aa 0x4ea02ac1410566 0x28a43de849b07ba 0xa8402a87ed0ffa) (w 0x306c07682c901e2 0x85c0ec816d00c2 0x1dc002810901aa 0x15c018800d058a))) (q (q (w 0x36018810d0002 0x410b80e903b1 0xc4086800d00ae 0xbc2000c009031a) (w 0x7ac163800d857a 0x724002805d0466 0x1b841e040318002 0x3fc0658455078e)) (q (w 0x44407c86e70e52 0x8740a782df032e 0x13e418d84f109f6 0x494076805d0326) (w 0x1401881690002 0x1dcc26a878480ab 0x2c474d8181024e 0x4402789ab0e52)))) (q (q (q (w 0x65c10e811101f2 0x13ec02a8cfb05be 0xb14018819309e2 0xc6002805d037e) (w 0x236446985390161 0x36c08083ef11a2 0x3e40088729009a 0x3b410e84fb0636)) (q (w 0x92427884f905be 0xb1406382a704a2 0xc402e81bf000a 0x15607182428063) (w 0x15e0dc807902b5 0x20ac74581850db1 0xb4402b8e670de6 0x8c405682c505d2))) (q (q (w 0x15e00282df0062 0x7c42eb836b0bb1 0x86c16c82bd059e 0x402b815d00f2) (w 0x202bc031000a 0x1f8203bc0050136 0xa84094802f01ca 0xcc167823b0416)) (q (w 0x66406a821700c2 0x174056801300ee 0x15c16f8031000a 0x23c07380ba8067) (w 0x9b413a85d900ee 0xcc12582cf04e6 0xb7c018800100ae 0x1360db804c8067)))))) (q (q (q (q (q (w 0x3e16d800f00c5 0x2b400782db0025 0x2ac2007c00500ba 0x3c16782e704c2) (w 0x3e01980310002 0x33ec12982db059d 0x1740568033001e 0xa62009c031000a)) (q (w 0x37400882210086 0x17c134804d0132 0x94c0eb80130476 0x1a740768cfb02da) (w 0x44407e800f0dea 0xb1402e80ad009e 0xcc16f8031000a 0x33ec094812a801f))) (q (q (w 0x9ac13385d908d2 0x1a7416c82cf0476 0x8c4162804f01fa 0x416f8033001e) (w 0x152007c031000a 0x1bf40d440119836 0x4c01687bc8027 0x3b408889ab0dea)) (q (w 0x1416282df0022 0x16da008c00f0212 0x1ff43f687bd0936 0x42405e81208027) (w 0x1bd400986fd01da 0x42402781111356 0xb14007801105be 0x86c1188c9e801f)))) (q (q (q (w 0x14018800f018e 0x2bc0ec400f831a 0xae4180805105ce 0x38ac0f38241025e) (w 0x30c0a9824703de 0x14162818d00ba 0x140b28046800b 0x60048001001e)) (q (w 0x19408f810f0241 0xf403982df0226 0xa3a002c2c5037e 0x23c447c853905be) (w 0x4540ed80750376 0x8a4033807a801f 0x1940038959019a 0x6fc039803d05be))) (q (q (w 0x1e00081111356 0x4611480670105 0x3c16280070009 0x6fc162803d00e6) (w 0x21446840058002 0x3843c8400780b2 0x39ca007c7fb11ee 0x4e47c89011bea)) (q (w 0x4c4324007800e 0x1e003800e8027 0x1fdc114829711a5 0xb440a1811f000e) (w 0x47449d81111356 0x165c0078db4800f 0x11540558126801f 0x75407d80ed089e))))) (q (q (q (q (w 0x4c00785830036 0xb9c11d82610342 0xb1416f8007059e 0x1cec08e893b000a) (w 0x42003c0010206 0x934017826903fa 0x2ac409480ed0402 0x3a2c6fc86d8801f)) (q (w 0x23a008c6f31056 0x6e0ff8a9d08d2 0x4dc15d859501d5 0x31407380cd0032) (w 0x1e1200cc1111356 0x1fb4467885501c2 0x9fc066818f0936 0x6c00c8ab10252))) (q (q (w 0xb4407c87510022 0x4444d5895905b6 0x234c14b87d28023 0x26ac00887f70452) (w 0x1bd400740118222 0x2564081873b0c62 0x8ec13081111356 0xb7c00882cf05ce)) (q (w 0x400282c5000e 0xd40688140800b 0x262408889ab028e 0xa9412c4007823a) (w 0x13440ab400f847a 0x131c739828702ea 0x27c06c81c30382 0xd40a381bb000e)))) (q (q (q (w 0x1cec08e893b1312 0x40c3188179001e 0x78c40680928023 0x5d413b827d032a) (w 0xac45584c7047e 0x1c403a82e11162 0x24ec007801100c2 0x40c39d8631023a)) (q (w 0x376a00cc00102f2 0x3640d581c30516 0xd40cd81bb013e 0x5e427381030e76) (w 0x1e4200dc11d1276 0x3ec47f801b00ce 0x42ac8019104a 0x1b5c14a83f68033))) (q (q (w 0xd54286870f0e2a 0x9e4046824f0826 0x1d040b78281050a 0xae06c859701f2) (w 0x9dc15481ab0119 0xac00781a5040a 0x1dac0a0809f01b2 0x1d0408889ab006a)) (q (w 0x18c408e898901f2 0x236c40b81030e76 0x1e22015c59711e2 0x23e4015802d80ce) (w 0x1564000801911ee 0x1504020804a8033 0x6ec13e80c1003e 0x66c09687e8803f))))))))) (q (q (q (q (q (q (w 0x7c13b8021064e 0x160c00784fb047e 0x5e47398175148a 0x1fec3fa87fd13ee) (w 0x1f6c3f787f31452 0x18c408e893b0032 0x3e00081030e76 0x24405a83910149)) (q (w 0xe053800304be 0xc0bd802302ed 0x26ac01a8141008a 0x1cec2c187510222) (w 0x47449d80890206 0x36a2001c0f90e82 0x2174001806105c2 0x21940ea88631b6a))) (q (q (w 0x215c42d87e10142 0x40c39d800f1006 0x6616280050002 0x36c07681630561) (w 0x5e412c82690542 0x8600081030c62 0xd3419581ad1119 0x5e452284e71af2)) (q (w 0x1c263801a8057 0x1e08e8989028e 0x6e01584c70f15 0xab414587150d6e) (w 0xc4c010814b047e 0x24ec2df8559039e 0x5e40818631023a 0x1b403a807100c2)))) (q (q (q (w 0x7a010c00100ce 0x9740d1801f84ee 0x48410382690146 0x39cc0bb834d0192) (w 0x22e4455880d098e 0x1d403680211162 0x15640bc800700e2 0x18c408e893b0b7e)) (q (w 0xd2003c0010206 0x1c01680071556 0x70415a40078002 0x860cd81bb0356) (w 0x47449d8d9700dd 0x1843f987f50002 0x2fa4010802b9982 0x27dc7398a45069a))) (q (q (w 0x1fbc3f987f50ffa 0x24ec39d80070fb6 0x1564000811d0206 0x1400c85bf058a) (w 0x14dc1688096800f 0xafc55b82f10bbe 0x11dc643402f827e 0x160c0be825f0172)) (q (w 0x215c0eb829b0b3e 0x40c39d80f90ea2 0x2f7c6fe802e8063 0x782017c8650ab2) (w 0x8c1a681ab0516 0x9e0bb8027034a 0x1140138031005d 0x156401a8141013e))))) (q (q (q (q (w 0x2a443288030b7e 0x3e43a881111356 0x40c39d811d1312 0x2a7c42e81d510b6) (w 0xb1400c80070fc2 0x1e2a002c0050002 0x1941344007835e 0x1c0df82cf0476)) (q (w 0x47449d801301c2 0xb1416c81030c62 0x1c400f400782f2 0x6840088175047e) (w 0x2414483816711f6 0x96c003881d11c2 0x40c39d811d1276 0x15c43c44007858a))) (q (q (w 0x46479811d1312 0xb7c1578037119d 0x7040e181570c76 0x23dc29c82230022) (w 0x236c47988f111f2 0x26ac12d8007102e 0xb1407c87290222 0x46115800c800f)) (q (w 0x42003c2d9000e 0x5e402487fb05b2 0x1c3f987f70fea 0x36d2003c11d1276) (w 0x9ac13385830bb2 0xf40df82cf0476 0x1cec16c82c510ca 0x1c0ea80a90206)))) (q (q (q (w 0x652003c0050002 0x2624101401182f2 0x35c00e4013823a 0x3616c800c8033) (w 0x7040e1816f05ad 0x262400981a5006a 0x96c000802d023a 0x3200ec8db102e)) (q (w 0x3c00e800d843a 0x23c43f98007000a 0x1c5c00d401d858a 0x1d4033828b0d6e) (w 0x5e42ac801900e2 0xac01f81490b7e 0x47449d80110336 0x400e81030c62))) (q (q (w 0x3c0068007001e 0x1e1628007000a 0x70c0e0809f0535 0x262400981a5006a) (w 0x3e081873b023a 0xa008ca9f0fc1 0x3443180a11b6a 0x96c4328011001e)) (q (w 0x215c40181030e76 0x21740ea87e110b6 0x140008007058a 0xc08480248007) (w 0x160c11f8276800b 0x6ec010859702ea 0xd34081873b17d2 0x24ec739817902ee)))))) (q (q (q (q (q (w 0xa841754007823a 0x8740118cf5040e 0x40c318819b000e 0x39cc27d817902ee) (w 0x362ac811d1276 0xb0c02982df0709 0x1f6c0068061078a 0xc6c3fe89f70fde)) (q (w 0x360bc87f502ee 0x3f400181090fc9 0x400287f302f2 0x7e415183be801f) (w 0x2ae41b2800f00c2 0xc00687f700e6 0x1ff44fb811d0e3e 0x5e43fa81770636))) (q (q (w 0x3600080050fe6 0x1f6c2ac8cbf000d 0x5e40bb83270fde 0x8d400740078002) (w 0x343f480070fee 0x1ff44fb811d0e3e 0x1fcc0bc87f502ee 0x161628001000a)) (q (w 0x143f082d30ef5 0xc08480fd12a2 0x4940cf40038002 0x48437e815e800b) (w 0x732003c0fd12a2 0x160008005193e 0xd2006c03b0f2d 0x3e0008cc100ca)))) (q (q (q (w 0x43f6806b0ee9 0x4444bd82df0fea 0x4600787e90fee 0x13ec04682ab0f2d) (w 0x28a43fd8ed5037a 0x1740018011045e 0xb1400080f90e82 0x19c3c9400f801e)) (q (w 0x17400280ed0ed6 0x4600081111356 0x17400281190069 0xf1c0fc82648027) (w 0x1ca429c829d0162 0x13ec114801981f2 0xa3200dc18b037a 0x141c02d82910926))) (q (q (w 0x61c3c2823f1706 0x53416f80390f22 0x1b400c853909a2 0x1cec07c875100e2) (w 0x6c082871b0206 0x1c09c80670f16 0x4c02e800500c2 0xc162800f0022)) (q (w 0x400982290002 0x7d2002c003001e 0x1e63a8b93036a 0x1e12008c0db0069) (w 0x42c3b98365012a 0xb7c008806100ce 0x1402e800701da 0x16001800f0002))))) (q (q (q (q (w 0x6f427d83ad046d 0x1fea009c05d0316 0x1740038013010e 0x3e43948003001e) (w 0x4e00082c5000a 0x4c117800d0ff5 0x1402e80070fd6 0xb140018001001e)) (q (w 0x215416087c2800b 0x2174428886505be 0x143f080011b52 0x2b6401a4007858a) (w 0xa43f08001153e 0x140548003000e 0x2c000c18d0012 0x1617d80008007))) (q (q (w 0x2003c0150001 0xb14452400b85fa 0x314172400d841a 0x221c3f3800f806a) (w 0x4e0008005000e 0x44418069002d 0x340c640038006 0x1f9c0018012801b)) (q (w 0x3444540038002 0x22543f3800305be 0x141e280011106 0x1f9c00040038016) (w 0xe03080028017 0xc003800f110d 0x160058001000a 0x1400580030021)))) (q (w 0x2442780008007 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h29 h55 h59 h80 h96 h112 h117 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u96 (R u80 Z813 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2578002 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1152 u55 55),Z2094,(R u125 Z3208 125)⟩,⟨⟨Z356,Z4079,Z356,Z356⟩,Z1349,(R Z2300 u61 61),Z3525⟩,⟨⟨(R Z587 u16 16),(R Z4161 u117 117),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u98 (R u65 Z1695 65) 98),Z2654,Z3769⟩,⟨Z940,(R Z1899 u117 117),(R (R Z2933 u59 59) u61 61),(R Z3906 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4011,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1188,(R u98 Z2151 98),Z3317⟩,⟨⟨(R u1 Z421 1),Z4100,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,(R Z2350 u48 48),Z3602⟩,⟨(R (R Z665 u78 78) u79 79),Z1755,Z2692,Z3808⟩,⟨(R u18 Z971 18),Z1955,Z2977,(R (R Z3924 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4029 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1256 u29 29),(R Z2196 u59 59),Z3392⟩,⟨⟨Z472,Z4118,Z472,Z472⟩,(R Z1444 u76 76),(R u112 (R u80 Z2479 80) 112),Z3675⟩,⟨(R Z748 u16 16),Z1794,Z2762,Z3858⟩,⟨Z1027,(R (R Z2008 u111 111) u119 119),Z3085,(R Z3943 u78 78)⟩⟩,⟨⟨⟨Z300,Z4047,Z300,Z300⟩,(R u18 Z1299 18),(R Z2244 u48 48),Z3463⟩,⟨⟨Z558,Z4145,Z558,Z558⟩,(R u96 Z1541 96),Z2597,Z3718⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R Z2880 u55 55),Z3881⟩,⟨(R u18 Z1087 18),(R u112 Z2054 112),(R u127 (R u125 Z3151 125) 127),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3986 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1156,Z2111,(R u125 Z3212 125)⟩,⟨⟨Z366,Z4083,Z366,Z366⟩,(R Z1364 u59 59),(R u125 Z2310 125),Z3539⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,(R u98 Z1731 98),Z2665,Z3789⟩,⟨Z950,Z1905,(R u125 Z2944 125),(R Z3912 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4015,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1201,(R u98 Z2160 98),Z3323⟩,⟨⟨Z429,Z4104,Z429,Z429⟩,Z1403,(R u112 Z2367 112),Z3633⟩,⟨Z679,Z1766,Z2699,Z3826⟩,⟨(R u18 Z981 18),Z1969,Z2995,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4033,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1265,Z2211,Z3405⟩,⟨⟨Z516,Z4122,Z516,Z516⟩,(R u125 Z1483 125),Z2513,Z3684⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2793,Z3862⟩,⟨Z1051,Z2015,(R Z3095 u59 59),(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z309,(R Z4052 u29 29),Z309,Z309⟩,(R u82 Z1319 82),(R u112 Z2255 112),Z3488⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4149,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R u63 Z1573 63),(R (R Z2619 u55 55) u59 59),Z3724⟩,⟨(R u82 Z914 82),Z1855,Z2897,Z3885⟩,⟨(R u82 Z1107 82),Z2067,(R u127 (R u125 Z3163 125) 127),(R Z3969 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3995,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1176 u95 95),Z2117,(R u63 Z3235 63)⟩,⟨⟨(R Z375 u16 16),Z4092,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1370,Z2329,Z3559⟩,⟨Z625,(R u98 Z1737 98),Z2673,Z3794⟩,⟨Z961,(R u34 Z1922 34),(R u125 Z2956 125),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,Z2172,Z3333⟩,⟨⟨(R u65 Z446 65),(R Z4109 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1416 u32 32),(R u63 Z2396 63),Z3641⟩,⟨(R Z693 u16 16),Z1778,(R (R Z2722 u55 55) u61 61),Z3830⟩,⟨(R u82 Z997 82),(R Z1982 u55 55),Z3007,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4038,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1274,(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨⟨Z520,(R Z4128 u117 117),Z520,Z520⟩,Z1500,(R u34 (R u18 Z2557 18) 34),Z3690⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),(R Z2800 u117 117),Z3873⟩,⟨(R Z1072 u117 117),Z2030,Z3113,(R (R Z3956 u78 78) u117 117)⟩⟩,⟨⟨⟨Z317,(R Z4057 u29 29),Z317,Z317⟩,(R u82 Z1329 82),(R Z2273 u76 76),Z3495⟩,⟨⟨Z573,(R Z4153 u117 117),Z573,Z573⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2642 u119 119) u123 123),Z3737⟩,⟨Z924,Z1868,(R (R Z2906 u119 119) u128 128),(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z1120 82),Z2077,Z3193,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4006,Z88,Z88⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),(R u63 Z3265 63)⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,(R (R Z1389 u95 95) u123 123),Z2338,Z3577⟩,⟨(R Z639 u29 29),(R u98 (R Z1745 u66 66) 98),Z2681,Z3801⟩,⟨Z965,(R u98 Z1937 98),Z2968,(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z159,Z4024,Z159,Z159⟩,(R Z1231 u72 72),(R Z2191 u59 59),Z3341⟩,⟨⟨(R u65 Z452 65),Z4113,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1427 96),(R u63 Z2402 63),Z3661⟩,⟨Z735,Z1789,Z2755,Z3835⟩,⟨(R u82 Z1009 82),Z1991,Z3015,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z261,Z4043,Z261,Z261⟩,Z1286,Z2232,Z3456⟩,⟨⟨Z529,Z4132,Z529,Z529⟩,(R u96 Z1527 96),(R u98 (R u82 Z2583 82) 98),Z3701⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2859,Z3877⟩,⟨(R u18 Z1077 18),(R u112 Z2042 112),(R (R Z3120 u123 123) u128 128),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z342,(R Z4061 u29 29),Z342,Z342⟩,Z1341,Z2285,Z3510⟩,⟨⟨Z580,Z4157,Z580,Z580⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3747⟩,⟨Z935,Z1877,(R Z2911 u128 128),(R Z3900 u72 72)⟩,⟨Z1132,Z2088,(R Z3199 u61 61),(R Z3978 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3983,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1153 u55 55),Z2102,(R u125 Z3209 125)⟩,⟨⟨Z357,Z4080,Z357,Z357⟩,Z1353,(R Z2302 u61 61),Z3534⟩,⟨⟨(R Z588 u16 16),Z4162,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u34 Z1720 34),Z2655,Z3784⟩,⟨Z941,(R Z1901 u117 117),(R (R Z2934 u59 59) u61 61),(R Z3907 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1189,(R u98 Z2154 98),Z3318⟩,⟨⟨(R u1 Z423 1),Z4101,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1397,(R u112 Z2356 112),Z3613⟩,⟨(R (R Z666 u78 78) u79 79),Z1763,Z2693,Z3809⟩,⟨(R u18 Z972 18),Z1958,Z2978,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4030,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1260 u29 29),Z2198,Z3395⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R Z4119 u117 117),(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,Z1478,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3680⟩,⟨(R Z749 u16 16),Z1795,Z2767,Z3859⟩,⟨Z1039,(R (R Z2009 u111 111) u119 119),(R Z3092 u59 59),(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z305,Z4048,Z305,Z305⟩,(R u18 Z1308 18),(R u112 Z2250 112),Z3464⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4146,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R Z1551 u78 78),Z2604,Z3719⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R Z2881 u55 55),Z3882⟩,⟨(R u18 Z1089 18),(R Z2060 u72 72),(R u127 (R u125 Z3153 125) 127),(R (R Z3965 u29 29) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1158,Z2112,Z3220⟩,⟨⟨Z369,Z4084,Z369,Z369⟩,(R Z1366 u59 59),(R u125 Z2319 125),Z3540⟩,⟨⟨Z619,Z4166,Z619,Z619⟩,(R u98 Z1732 98),Z2666,Z3791⟩,⟨Z951,(R u34 Z1906 34),(R u125 Z2945 125),(R (R Z3913 u72 72) u117 117)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1210 96),Z2166,Z3325⟩,⟨⟨(R u65 Z434 65),Z4106,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1404,(R u112 Z2369 112),Z3635⟩,⟨Z680,Z1768,Z2706,Z3827⟩,⟨(R u18 Z983 18),Z1971,Z3001,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4034 u29 29),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1267,(R (R Z2217 u111 111) u123 123),Z3432⟩,⟨⟨Z517,Z4123,Z517,Z517⟩,(R u125 Z1491 125),(R Z2537 u117 117),Z3686⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2794,Z3864⟩,⟨Z1057,Z2018,(R Z3096 u59 59),(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z310,(R Z4053 u29 29),Z310,Z310⟩,(R u82 Z1323 82),Z2257,Z3489⟩,⟨⟨(R Z564 u79 79),Z4150,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u96 (R u80 Z1644 80) 96),(R (R Z2620 u55 55) u59 59),Z3729⟩,⟨(R u82 (R Z916 u66 66) 82),Z1860,Z2898,Z3886⟩,⟨(R u82 Z1109 82),Z2068,(R u127 (R u125 Z3166 125) 127),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),(R u63 Z3236 63)⟩,⟨⟨(R Z377 u16 16),(R Z4093 u117 117),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1375,Z2335,Z3560⟩,⟨Z627,(R u98 Z1739 98),Z2678,Z3795⟩,⟨Z962,Z1929,(R Z2962 u123 123),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4021,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1217 96),Z2174,Z3335⟩,⟨⟨(R u65 Z447 65),Z4110,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1421 96),(R u63 Z2398 63),Z3644⟩,⟨(R Z694 u16 16),Z1779,(R (R Z2724 u55 55) u61 61),Z3831⟩,⟨(R u82 Z998 82),(R Z1983 u55 55),Z3010,(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4039,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1277,(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨⟨Z521,Z4129,Z521,Z521⟩,Z1519,(R u34 (R u18 Z2560 18) 34),Z3691⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),(R Z2801 u117 117),Z3874⟩,⟨(R Z1074 u117 117),(R Z2032 u48 48),Z3117,(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z318,(R Z4058 u29 29),Z318,Z318⟩,(R u82 Z1331 82),Z2276,Z3496⟩,⟨⟨Z574,Z4154,Z574,Z574⟩,(R u34 (R u1 Z1663 1) 34),(R Z2643 u119 119),Z3738⟩,⟨Z925,Z1872,(R (R Z2907 u119 119) u128 128),(R (R Z3896 u72 72) u78 78)⟩,⟨Z1126,Z2080,Z3194,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4008 u117 117),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1181 u95 95) u119 119),Z2140,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z415 1),Z4097,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1390 u95 95) u123 123),Z2339,Z3578⟩,⟨(R Z644 u29 29),Z1746,Z2682,Z3803⟩,⟨Z966,(R u98 Z1942 98),Z2969,(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z194,Z4026,Z194,Z194⟩,Z1235,(R Z2193 u59 59),Z3342⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,Z1429,(R u112 Z2472 112),Z3665⟩,⟨(R Z745 u16 16),Z1790,Z2756,Z3837⟩,⟨(R u82 Z1011 82),Z1997,Z3016,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z262,Z4044,Z262,Z262⟩,Z1288,Z2233,Z3458⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,(R u96 Z1528 96),(R u98 (R u82 Z2586 82) 98),Z3706⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2871,Z3878⟩,⟨(R u18 Z1081 18),Z2043,(R Z3121 u123 123),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z345,(R Z4062 u29 29),Z345,Z345⟩,Z1343,Z2294,Z3517⟩,⟨⟨Z581,(R Z4158 u117 117),Z581,Z581⟩,(R u98 (R u65 Z1689 65) 98),Z2647,Z3756⟩,⟨Z936,Z1880,Z2912,(R Z3901 u72 72)⟩,⟨Z1140,Z2089,(R Z3200 u61 61),(R Z3979 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3984,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1154 u55 55),Z2103,(R u125 Z3210 125)⟩,⟨⟨Z363,Z4081,Z363,Z363⟩,Z1355,Z2307,Z3536⟩,⟨⟨(R Z590 u16 16),Z4163,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u34 (R Z1729 u2 2) 34),Z2656,Z3786⟩,⟨Z948,(R Z1903 u117 117),(R (R Z2935 u59 59) u61 61),(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,(R u98 Z2157 98),Z3319⟩,⟨⟨(R u1 Z424 1),Z4102,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1398,(R u112 Z2357 112),Z3620⟩,⟨Z676,Z1764,Z2696,Z3813⟩,⟨(R u18 Z973 18),Z1959,Z2992,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4031,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1262,Z2200,Z3397⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,(R u125 Z1480 125),Z2488,Z3682⟩,⟨Z750,Z1796,Z2768,Z3860⟩,⟨(R Z1044 u29 29),(R (R Z2010 u111 111) u119 119),(R Z3093 u59 59),(R (R Z3945 u29 29) u78 78)⟩⟩,⟨⟨⟨Z307,Z4049,Z307,Z307⟩,Z1311,Z2252,Z3465⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4147,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R u63 Z1571 63),(R (R Z2615 u55 55) u59 59),Z3721⟩,⟨(R u82 Z910 82),Z1852,(R Z2883 u55 55),Z3883⟩,⟨Z1100,Z2064,(R u127 (R u125 Z3154 125) 127),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3993,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1161,Z2114,Z3222⟩,⟨⟨Z372,Z4090,Z372,Z372⟩,(R Z1367 u59 59),(R u125 Z2322 125),Z3542⟩,⟨⟨Z620,Z4167,Z620,Z620⟩,(R u98 Z1735 98),Z2670,Z3792⟩,⟨Z952,(R u34 Z1916 34),Z2948,(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,Z2170,Z3327⟩,⟨⟨(R u65 Z441 65),Z4107,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1410,(R Z2380 u78 78),Z3637⟩,⟨Z681,Z1769,Z2707,Z3828⟩,⟨(R u18 Z985 18),(R Z1979 u55 55),Z3003,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1271,(R Z2218 u111 111),Z3434⟩,⟨⟨Z518,Z4126,Z518,Z518⟩,(R u125 Z1493 125),(R Z2539 u117 117),Z3688⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2795,Z3866⟩,⟨Z1063,Z2021,Z3111,(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z314,(R Z4054 u29 29),Z314,Z314⟩,(R u82 Z1325 82),(R u112 Z2261 112),Z3491⟩,⟨⟨Z567,Z4151,Z567,Z567⟩,(R u96 (R u80 Z1646 80) 96),Z2630,Z3733⟩,⟨Z917,Z1866,Z2901,Z3890⟩,⟨(R u82 Z1113 82),Z2070,(R u125 (R Z3175 u117 117) 125),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1178 u119 119),(R u34 Z2122 34),(R u63 Z3246 63)⟩,⟨⟨(R Z378 u16 16),(R Z4094 u117 117),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1381,Z2336,Z3570⟩,⟨Z631,(R u98 Z1740 98),Z2679,Z3799⟩,⟨Z963,(R u98 Z1932 98),Z2965,(R (R Z3918 u76 76) u78 78)⟩⟩,⟨⟨⟨Z146,Z4022,Z146,Z146⟩,(R u96 Z1223 96),Z2175,Z3337⟩,⟨⟨(R u65 Z449 65),Z4111,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1424,(R u63 Z2399 63),Z3649⟩,⟨(R Z695 u16 16),Z1780,(R (R Z2726 u55 55) u61 61),Z3832⟩,⟨(R u82 Z1000 82),(R Z1984 u55 55),Z3012,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4040,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1282,Z2223,Z3446⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,Z1520,(R u34 (R u18 Z2561 18) 34),Z3694⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),(R Z2802 u117 117),Z3875⟩,⟨(R Z1075 u117 117),(R u112 Z2039 112),(R (R Z3118 u123 123) u128 128),(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z320,(R Z4059 u29 29),Z320,Z320⟩,(R u82 Z1332 82),Z2281,Z3500⟩,⟨⟨Z575,Z4155,Z575,Z575⟩,(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3739⟩,⟨Z926,Z1874,(R (R Z2909 u119 119) u128 128),(R (R Z3897 u72 72) u79 79)⟩,⟨Z1129,Z2083,Z3196,(R (R Z3976 u79 79) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨⟨(R u1 Z417 1),Z4098,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1392 u95 95) u123 123),Z2348,Z3579⟩,⟨Z663,Z1751,Z2690,Z3805⟩,⟨Z967,(R u98 Z1943 98),Z2971,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4027,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1239,(R Z2194 u59 59),Z3343⟩,⟨⟨Z460,Z4116,Z460,Z460⟩,(R u96 Z1433 96),(R u112 (R u80 Z2474 80) 112),Z3668⟩,⟨(R Z746 u16 16),Z1791,Z2757,Z3840⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),Z3017,(R (R Z3940 u78 78) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R Z4045 u117 117),(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R u18 Z1290 18),Z2239,Z3460⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R u96 Z1530 96),(R u98 (R u82 Z2587 82) 98),Z3707⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),Z2876,Z3879⟩,⟨(R u18 Z1082 18),(R u112 Z2045 112),(R (R Z3122 u123 123) u128 128),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u79 79),(R Z4063 u29 29),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1346,(R Z2297 u61 61),Z3521⟩,⟨⟨Z585,(R Z4159 u117 117),Z585,Z585⟩,(R u98 (R u65 Z1692 65) 98),Z2652,Z3763⟩,⟨Z937,Z1882,Z2920,(R (R Z3902 u29 29) u72 72)⟩,⟨Z1141,Z2091,(R Z3201 u61 61),(R Z3980 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3985 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1155 u55 55),Z2106,(R u125 Z3211 125)⟩,⟨⟨Z365,Z4082,Z365,Z365⟩,(R Z1363 u59 59),(R u125 Z2308 125),Z3538⟩,⟨⟨(R Z591 u16 16),Z4164,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u98 Z1730 98),Z2664,Z3787⟩,⟨Z949,(R Z1904 u117 117),(R (R Z2938 u59 59) u61 61),(R Z3911 u72 72)⟩⟩,⟨⟨⟨Z113,Z4014,Z113,Z113⟩,Z1198,(R u98 Z2158 98),Z3321⟩,⟨⟨(R u1 Z426 1),Z4103,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1402,(R u112 Z2358 112),Z3632⟩,⟨Z677,Z1765,Z2697,Z3823⟩,⟨(R u18 Z974 18),Z1965,Z2994,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4032,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1264,Z2205,Z3399⟩,⟨⟨Z513,Z4121,Z513,Z513⟩,(R u125 Z1482 125),Z2499,Z3683⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2779,Z3861⟩,⟨(R Z1048 u29 29),Z2011,(R Z3094 u59 59),(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z308,(R Z4051 u29 29),Z308,Z308⟩,(R u82 Z1316 82),(R u112 Z2254 112),Z3467⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4148,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R u63 Z1572 63),(R (R Z2616 u55 55) u59 59),Z3722⟩,⟨(R u82 Z912 82),Z1854,(R Z2884 u55 55),Z3884⟩,⟨(R u82 Z1103 82),Z2065,(R u127 (R u125 Z3162 125) 127),(R Z3968 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1167,Z2115,(R Z3229 u128 128)⟩,⟨⟨(R Z374 u16 16),Z4091,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1369,(R Z2324 u111 111),Z3543⟩,⟨Z622,(R u98 Z1736 98),Z2671,Z3793⟩,⟨Z960,(R u34 Z1917 34),(R u125 Z2955 125),(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u29 29),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1213 96),Z2171,Z3328⟩,⟨⟨(R u65 Z443 65),Z4108,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1414,(R u63 Z2394 63),Z3639⟩,⟨(R Z692 u16 16),Z1777,(R (R Z2721 u55 55) u61 61),Z3829⟩,⟨Z995,Z1980,Z3004,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4037,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1273,(R (R Z2219 u111 111) u123 123),Z3437⟩,⟨⟨Z519,Z4127,Z519,Z519⟩,(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3689⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2799,Z3868⟩,⟨(R Z1071 u117 117),Z2027,Z3112,(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z315,(R Z4055 u29 29),Z315,Z315⟩,(R u82 Z1328 82),(R u112 Z2266 112),Z3493⟩,⟨⟨Z569,Z4152,Z569,Z569⟩,(R u96 (R u80 Z1649 80) 96),(R (R Z2641 u119 119) u123 123),Z3735⟩,⟨Z922,Z1867,Z2904,Z3891⟩,⟨(R u82 Z1115 82),Z2076,Z3177,(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4005,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2126 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z379 u16 16),Z4095,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1388 u95 95),Z2337,Z3575⟩,⟨Z633,(R u98 Z1742 98),Z2680,Z3800⟩,⟨Z964,(R u98 Z1936 98),Z2966,(R (R Z3919 u76 76) u79 79)⟩⟩,⟨⟨⟨Z158,Z4023,Z158,Z158⟩,(R u96 Z1226 96),Z2181,Z3339⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1425 96),(R u63 Z2401 63),Z3651⟩,⟨(R Z697 u16 16),Z1781,Z2753,Z3833⟩,⟨(R u82 Z1007 82),Z1985,Z3013,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z249,Z4042,Z249,Z249⟩,Z1285,Z2227,Z3452⟩,⟨⟨Z524,Z4131,Z524,Z524⟩,(R (R Z1522 u29 29) u32 32),(R u98 (R u82 Z2577 82) 98),Z3697⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R Z2804 u117 117),Z3876⟩,⟨Z1076,Z2040,(R (R Z3119 u123 123) u128 128),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z326,(R (R Z4060 u29 29) u117 117),Z326,Z326⟩,Z1337,Z2283,Z3505⟩,⟨⟨Z579,Z4156,Z579,Z579⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3741⟩,⟨Z934,Z1875,(R (R Z2910 u119 119) u128 128),(R Z3899 u72 72)⟩,⟨Z1130,Z2086,(R Z3198 u61 61),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4010,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1185,(R u98 Z2148 98),(R (R Z3290 u32 32) u48 48)⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1393 u95 95) u123 123),Z2349,Z3582⟩,⟨Z664,Z1752,Z2691,Z3806⟩,⟨Z970,(R u98 Z1948 98),Z2972,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4028,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1251,(R Z2195 u59 59),Z3384⟩,⟨⟨Z471,Z4117,Z471,Z471⟩,(R u96 Z1438 96),(R u112 (R u80 Z2476 80) 112),Z3670⟩,⟨(R Z747 u16 16),Z1792,Z2761,Z3854⟩,⟨Z1023,(R Z2006 u111 111),Z3071,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4046,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R u18 Z1293 18),Z2243,Z3462⟩,⟨⟨Z554,(R Z4144 u117 117),Z554,Z554⟩,(R u96 Z1539 96),Z2594,Z3716⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2877,Z3880⟩,⟨(R u18 Z1083 18),(R u112 Z2051 112),(R Z3123 u128 128),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u79 79),(R Z4064 u29 29),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,Z1347,(R Z2299 u61 61),Z3524⟩,⟨⟨(R Z586 u16 16),(R Z4160 u117 117),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u98 (R u65 Z1694 65) 98),Z2653,Z3765⟩,⟨Z938,Z1893,Z2922,(R Z3905 u72 72)⟩,⟨(R Z1151 u55 55),Z2093,(R Z3202 u61 61),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
