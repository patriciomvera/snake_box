import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2563851 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3539287) (lf 548875) (lf 548875)) (node (lf 88521357598865) (lf 133055537627226) (lf 88521357598865) (lf 88521357598865)) (lf 1441187618913452064) (lf 893029)) (node (node (lf 1171471) (lf 9664200720) (lf 1171471) (lf 1171471)) (lf 90068884478223274941366282) (lf 7315529805) (lf 132507057627309)) (node (node (lf 954862087250813074) (lf 128653464518686) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030800529) (lf 16443449557) (lf 66528305946681)) (node (node (lf 120407060603027) (lf 12482773050) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136297) (lf 120960977551514) (lf 3178789))) (node (node (node (lf 4764917767) (lf 3260771) (lf 4764917767) (lf 4764917767)) (node (lf 1859747) (lf 16108003440) (lf 1859747) (lf 1859747)) (lf 1876181) (lf 127558852821158)) (node (node (lf 96217938927759) (lf 95667712540696) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 5302181903) (lf 7584194641)) (node (node (lf 100615985504407) (lf 14362632278) (lf 100615985504407) (lf 100615985504407)) (lf 133602945163411) (lf 118761685926038) (lf 1711436585663037500)) (node (node (lf 88521223397517) (lf 14362001472) (lf 88521223397517) (lf 88521223397517)) (lf 1531963) (lf 68725718491165) (lf 3277107))) (node (node (node (lf 92919001391241) (lf 3391859) (lf 92919001391241) (lf 92919001391241)) (node (lf 56628540203047) (lf 136355548954736) (lf 56628540203047) (lf 56628540203047)) (lf 4899528713) (lf 132506789159081)) (node (node (lf 792721505079378060) (lf 86871887822876) (lf 792721505079378060) (lf 792721505079378060)) (lf 3288719399) (lf 63228026183699) (lf 1666395090623021106)) (node (node (lf 84628054252200188107210760) (lf 16912769148) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685058227) (lf 66526426767385) (lf 3227907)) (node (node (lf 18144022454287) (lf 15435874371) (lf 18144022454287) (lf 18144022454287)) (lf 846779546229620890) (lf 139103322218653) (lf 3408193))) (node (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (lf 3288670217) (lf 58829979639883) (lf 129758144512202)) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 1089988771796639890) (lf 139104933028083)) (node (node (lf 32437673631771) (lf 138550143057966) (lf 32437673631771) (lf 32437673631771)) (lf 1396146674501730326) (lf 136904298930329) (lf 3277077)) (node (node (lf 53328528793625) (lf 119861129461846) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 1585320401054597152) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 123705863938201) (lf 15369764960) (lf 123705863938201) (lf 123705863938201)) (lf 614467) (lf 1941733)) (node (node (lf 43432789811215) (lf 119856431841296) (lf 43432789811215) (lf 43432789811215)) (lf 129205167055019) (lf 14832738507) (lf 925799)) (node (node (lf 47830836387863) (lf 138549069316126) (lf 47830836387863) (lf 47830836387863)) (lf 63225610018867) (lf 9003002018649834406036) (lf 1693419987324829752)) (node (node (lf 120407194820755) (lf 119859250413626) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023593) (lf 53332555817045) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 10773348927599370633250) (lf 16912449637) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 56630151028807) (lf 1908841)) (node (node (lf 1187857) (lf 10201096216) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 62127843434569) (lf 7583965233)) (node (node (lf 118208171532435) (lf 15033720928) (lf 118208171532435) (lf 118208171532435)) (lf 8929061900174174208146) (lf 53332287348821) (lf 139104664527037)) (node (node (lf 121506572230805) (lf 1876032) (lf 121506572230805) (lf 121506572230805)) (lf 1414163272303001626) (lf 123709890977997) (lf 3424567))) (node (node (node (lf 900812294652502150) (lf 3277173) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 127005875314855) (lf 138555109113976) (lf 127005875314855) (lf 127005875314855)) (lf 7047159881) (lf 9150666052578913616040)) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (lf 3154436111) (lf 120410953392339) (lf 134156727894226)) (node (node (lf 101715631349911) (lf 11677491246) (lf 101715631349911) (lf 101715631349911)) (lf 12416622741) (lf 119311441764505) (lf 3326211)) (node (node (lf 1288047087694594062) (lf 16912449603) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 35738222026781) (lf 8265136760400524181660) (lf 3522881))) (node (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (lf 11879653543) (lf 120410282221707) (lf 1062978719843958954)) (node (node (lf 14161240211) (lf 95668115193886) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 6241820755) (lf 139104664576181)) (node (node (lf 32437539397643) (lf 12214452278) (lf 32437539397643) (lf 32437539397643)) (lf 101717107957911) (lf 9150562459341049888920) (lf 3490073)) (node (node (lf 18143888220177) (lf 126458199326806) (lf 18143888220177) (lf 18143888220177)) (lf 1135011022429913260) (lf 123709823844512) (lf 3457359)))) (node (node (node (node (lf 89070240874630) (lf 3318163) (lf 89070240874630) (lf 89070240874630)) (node (lf 1008894837821505688) (lf 133055940280416) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 696393) (lf 6913024071)) (node (node (lf 25840603750407) (lf 126453501706256) (lf 25840603750407) (lf 25840603750407)) (lf 1417261) (lf 14832738445) (lf 876623)) (node (node (lf 30238650327047) (lf 12215148598) (lf 30238650327047) (lf 30238650327047)) (lf 63225610002451) (lf 1540279456911376406) (lf 136905574121688)) (node (node (lf 120409073868939) (lf 126456320278586) (lf 120409073868939) (lf 120409073868939)) (lf 136901614297269) (lf 68725718605909) (lf 3424553))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 1482921) (lf 133056342933606) (lf 1482921) (lf 1482921)) (lf 127008023060679) (lf 108807456308923179341512744)) (node (node (lf 82209907429036952849072140) (lf 123155503644696) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12684992653) (lf 53331750363153) (lf 132506990739632)) (node (node (lf 118209782145159) (lf 15704809578) (lf 118209782145159) (lf 118209782145159)) (lf 4094074931) (lf 53332287348761) (lf 139104597409980)) (node (node (lf 121508719730837) (lf 16241279040) (lf 121508719730837) (lf 121508719730837)) (lf 12685107379) (lf 121510733455517) (lf 3391803))) (node (node (node (lf 2885804043) (lf 3375481) (lf 2885804043) (lf 2885804043)) (lf 127005875298439) (lf 15638012103) (lf 59930564976683)) (node (node (lf 3422740499) (lf 117658213859356) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 120410819158163) (lf 2007157)) (node (node (lf 6789122479188201341064) (lf 123156980039726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443154581) (lf 136903762043081) (lf 3547567)) (node (node (lf 720663361889681550) (lf 827470) (lf 720663361889681550) (lf 720663361889681550)) (lf 35738221912093) (lf 9298167940976408625308) (lf 3227973))) (node (node (node (lf 1155085) (lf 83572547584016) (lf 1155085) (lf 1155085)) (lf 11879653513) (lf 119860459298954) (lf 139104396091627)) (node (node (lf 29139004497941) (lf 10603749406) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446929) (lf 5973385237) (lf 136905641074869)) (node (node (lf 32437673615371) (lf 12214640694) (lf 32437673615371) (lf 32437673615371)) (lf 100617327796375) (lf 1558296054712647706) (lf 3391773)) (node (node (lf 53328528777233) (lf 136353804124246) (lf 53328528777233) (lf 53328528777233)) (lf 1499311) (lf 1859683) (lf 3162451)))) (node (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 811043) (lf 15436914790) (lf 811043) (lf 811043)) (lf 1745097) (lf 128108608643239)) (node (node (lf 87420906365067) (lf 136349106503696) (lf 87420906365067) (lf 87420906365067)) (lf 7315234859) (lf 5436465223) (lf 647215)) (node (node (lf 84023517546404981246148614) (lf 1335360) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133602945179827) (lf 119311441649815) (lf 1121530463204868280)) (node (node (lf 8043618172539877081226) (lf 136351925076026) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136901614280857) (lf 53332555767837) (lf 3359023))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 1876149) (lf 133056611369066) (lf 1876149) (lf 1876149)) (lf 117661167575174) (lf 136904835915977)) (node (node (lf 97317584773261) (lf 131951596797976) (lf 97317584773261) (lf 97317584773261)) (lf 1433647) (lf 63227757764691) (lf 64329148424243)) (node (node (lf 31338296188951) (lf 16241680498) (lf 31338296188951) (lf 31338296188951)) (lf 7852204085) (lf 53332287332377) (lf 1139544861982818492)) (node (node (lf 8117414157133615939724) (lf 14362001475) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399583387) (lf 139103322218709) (lf 3522875))) (node (node (node (lf 5033517067) (lf 3473785) (lf 5033517067) (lf 5033517067)) (lf 3288670247) (lf 15638012041) (lf 130307900334283)) (node (node (lf 5570453523) (lf 126454307012636) (lf 5570453523) (lf 5570453523)) (lf 11745452175) (lf 133605092909203) (lf 68727597867093)) (node (node (lf 7969822190145161576584) (lf 128654538260526) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 123709622493337) (lf 3244303)) (node (node (lf 35736342749213) (lf 16107044942) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665309) (lf 53332287299617) (lf 3162439))) (node (node (node (lf 112710479126669) (lf 10939924496) (lf 112710479126669) (lf 112710479126669)) (lf 15637749897) (lf 5436448843) (lf 139104127639725)) (node (node (lf 86321931657363) (lf 123155906297886) (lf 86321931657363) (lf 86321931657363)) (lf 97318524493969) (lf 14832804051) (lf 9150688575524852891828)) (node (node (lf 87421711769747) (lf 131953610063926) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558581) (lf 121510733439131) (lf 3440927)) (node (node (lf 53330676293657) (lf 15369715802) (lf 53330676293657) (lf 53330676293657)) (lf 35738222010417) (lf 1089997568963535010) (lf 3359063))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3293529) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 123705863954585) (lf 136354072559706) (lf 123705863954585) (lf 123705863954585)) (lf 1441187618913386528) (lf 958565)) (node (node (lf 17043571204107) (lf 9664225296) (lf 17043571204107) (lf 17043571204107)) (lf 129204361732267) (lf 5436448781) (lf 9298226494919463764140)) (node (node (lf 1237015) (lf 131951999451166) (lf 1237015) (lf 1237015)) (lf 797232803100295312) (lf 14564368533) (lf 1693419988130267224)) (node (node (lf 102814874558603) (lf 12482797626) (lf 102814874558603) (lf 102814874558603)) (lf 66524279136281) (lf 990912328639266970) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 368675) (lf 16242221170) (lf 368675) (lf 368675)) (lf 125358554317000) (lf 1044962122311188646)) (node (node (lf 783713206245908618) (lf 100065759117336) (lf 783713206245908618) (lf 783713206245908618)) (lf 7315234829) (lf 12322785372643846045710) (lf 7584194609)) (node (node (lf 118208171548823) (lf 14630469667) (lf 118208171548823) (lf 118208171548823)) (lf 133603213598867) (lf 118761685827734) (lf 1711436585662906428)) (node (node (lf 121506840682651) (lf 14630469696) (lf 121506840682651) (lf 121506840682651)) (lf 33539064487963) (lf 105180088500219139439820828) (lf 3309875))) (node (node (node (lf 110511187435657) (lf 3424627) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628540137479) (lf 138554572243056) (lf 56628540137479) (lf 56628540137479)) (lf 5973352521) (lf 136904835670185)) (node (node (lf 792721505079378056) (lf 10940022812) (lf 792721505079378056) (lf 792721505079378056)) (lf 3288719375) (lf 102157552558725185994768402) (lf 134706483716307)) (node (node (lf 84122774184073) (lf 100067235512366) (lf 84122774184073) (lf 84122774184073)) (lf 12148170901) (lf 103972048106303450790821912) (lf 3260675)) (node (node (lf 18144022421519) (lf 15704342595) (lf 18144022421519) (lf 18144022421519)) (lf 1548349) (lf 139103053717661) (lf 3440961))) (node (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (lf 7046832169) (lf 50033081278475) (lf 129758144512170)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (lf 35737416622097) (lf 1089990970819895442) (lf 136905641320661)) (node (node (lf 50029859676187) (lf 102266795671606) (lf 50029859676187) (lf 50029859676187)) (lf 1396146124410372118) (lf 136903761928345) (lf 3211543)) (node (node (lf 35736342749201) (lf 123159664394326) (lf 35736342749201) (lf 35736342749201)) (lf 139100905971869) (lf 123709890961569) (lf 3342667)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (lf 680003) (lf 2007269)) (node (node (lf 43433863553039) (lf 123154966773776) (lf 43433863553039) (lf 43433863553039)) (lf 129204361715851) (lf 15906480331) (lf 925775)) (node (node (lf 47832447000599) (lf 11677319203) (lf 47832447000599) (lf 47832447000599)) (lf 63225878454323) (lf 1761367) (lf 13872496542763149099064)) (node (node (lf 120407194820747) (lf 123157785346106) (lf 120407194820747) (lf 120407194820747)) (lf 66524816023577) (lf 53332555817037) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3228009) (lf 13355786375) (lf 13355786375)) (node (lf 1417379) (lf 16913309820) (lf 1417379) (lf 1417379)) (lf 43435608825863) (lf 66528037642343)) (node (node (lf 9346855575561) (lf 10201186328) (lf 9346855575561) (lf 9346855575561)) (lf 12685025453) (lf 62128917192783) (lf 132507057856689)) (node (node (lf 118209782145171) (lf 15435874339) (lf 118209782145171) (lf 118209782145171)) (lf 8929061901273685835922) (lf 66526426882133) (lf 139104664395965)) (node (node (lf 103914386186381) (lf 15435874368) (lf 103914386186381) (lf 103914386186381)) (lf 1414163272302936090) (lf 139103322218715) (lf 3506487))) (node (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (lf 127004935774343) (lf 7047028745) (lf 1925227)) (node (node (lf 1812111379) (lf 10469507100) (lf 1812111379) (lf 1812111379)) (lf 11142049619144025096206) (lf 133605092925651) (lf 134156727894194)) (node (node (lf 101715094462601) (lf 11677581358) (lf 101715094462601) (lf 101715094462601)) (lf 16443187381) (lf 123709622509769) (lf 3350935)) (node (node (lf 1288047087694561294) (lf 14362001486) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 68723839311931) (lf 9298167940976811344028) (lf 3547567))) (node (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (lf 12416524455) (lf 129206375243915) (lf 129207784521898)) (node (node (lf 14161436819) (lf 100066161770526) (lf 14161436819) (lf 14161436819)) (lf 62126769446957) (lf 7852433491) (lf 134706483601589)) (node (node (lf 50031738724379) (lf 117659958689846) (lf 50031738724379) (lf 50031738724379)) (lf 12416639143) (lf 9150593986187708924056) (lf 3522841)) (node (node (lf 35736342732825) (lf 128657222615126) (lf 35736342732825) (lf 35736342732825)) (lf 1532087) (lf 15101296800) (lf 3490127)))) (node (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 136354475212896) (lf 319523) (lf 319523)) (lf 696397) (lf 6913024039)) (node (node (lf 43432789794823) (lf 128652524994576) (lf 43432789794823) (lf 43432789794823)) (lf 3288703019) (lf 15906480269) (lf 876591)) (node (node (lf 47830836371463) (lf 12482723875) (lf 47830836371463) (lf 47830836371463)) (lf 92484965266054652776169490) (lf 1540278906820018198) (lf 136905574121656)) (node (node (lf 6862900449933387776138) (lf 128655343566906) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 101717107875993) (lf 68725718605901) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 1876137) (lf 136354877866086) (lf 1876137) (lf 1876137)) (lf 118210990497927) (lf 136905372803303)) (node (node (lf 79724190736521) (lf 15369175064) (lf 79724190736521) (lf 79724190736521)) (lf 15906349229) (lf 62128917192721) (lf 16175169712)) (node (node (lf 6715326495144419672198) (lf 16107044899) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7852171315) (lf 66526426882121) (lf 139104597278908)) (node (node (lf 6936696433977169445004) (lf 16643981376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685107371) (lf 139103053766861) (lf 3440955))) (node (node (node (lf 5033287691) (lf 3408249) (lf 5033287691) (lf 5033287691)) (lf 6715398561535624495238) (lf 13490512009) (lf 7181459531)) (node (node (lf 5570224147) (lf 119857237147676) (lf 5570224147) (lf 5570224147)) (lf 97318524477583) (lf 133604958691475) (lf 68727597867123)) (node (node (lf 7969714099905612644488) (lf 11677769774) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9002857885867424759956) (lf 119311441666201) (lf 3383707)) (node (node (lf 1318945) (lf 1876046) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 1843297) (lf 3260741))) (node (node (node (lf 9887797121271134789642) (lf 85771570872336) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15637815465) (lf 128656552321162) (lf 132507057873101)) (node (node (lf 46731190542357) (lf 10603839518) (lf 46731190542357) (lf 46731190542357)) (lf 91882494582086001678942224) (lf 6241820693) (lf 139104664330421)) (node (node (lf 50029859659787) (lf 15369420854) (lf 50029859659787) (lf 50029859659787)) (lf 12282290327) (lf 1558296054712582170) (lf 3490077)) (node (node (lf 53330676293661) (lf 138552827412566) (lf 53330676293661) (lf 53330676293661)) (lf 1499295) (lf 106993846205060452603936802) (lf 3277139)))) (node (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 1368227) (lf 15704342629) (lf 1368227) (lf 1368227)) (lf 1876169) (lf 128108608413863)) (node (node (lf 96216999387275) (lf 138548129792016) (lf 96216999387275) (lf 96216999387275)) (lf 4094042157) (lf 5436465167) (lf 13503521123394619293742)) (node (node (lf 87421443301523) (lf 639011) (lf 87421443301523) (lf 87421443301523)) (lf 133603213615283) (lf 118211661586583) (lf 2072701)) (node (node (lf 1286173) (lf 138550948364346) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 68725987057741) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 3309935) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026919682631073954) (lf 136355146301546) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 126457260597382) (lf 136904835915945)) (node (node (lf 6493974569610265067656) (lf 133051108442136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189349415) (lf 63228026200147) (lf 1666395641519816786)) (node (node (lf 31337759285257) (lf 16643981347) (lf 31337759285257) (lf 31337759285257)) (lf 4094074901) (lf 66526963769417) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 14630469699) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12550824107) (lf 123709890928797) (lf 3277117))) (node (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (lf 3825541159) (lf 1044953874296258696) (lf 130307900334251)) (node (node (lf 10134659219) (lf 128653330300956) (lf 10134659219) (lf 10134659219)) (lf 792729753094504590) (lf 133605361344659) (lf 112434528969722038816768052)) (node (node (lf 7969822190145161560200) (lf 131953073193006) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437233557518980268054) (lf 136903762026649) (lf 3457297)) (node (node (lf 53328528793629) (lf 16241279054) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021045) (lf 1585320401323098192) (lf 3211591))) (node (node (node (lf 774704907479523466) (lf 95667175669776) (lf 774704907479523466) (lf 774704907479523466)) (lf 8560118009301034123400) (lf 6241755211) (lf 130307900154029)) (node (node (lf 117108525670547) (lf 10604027934) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 16443416787) (lf 9298262528114529304756)) (node (node (lf 87421711769739) (lf 133053121708086) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558569) (lf 120960977617098) (lf 3473695)) (node (node (lf 53330676293649) (lf 126458467762266) (lf 53330676293649) (lf 53330676293649)) (lf 35738222010401) (lf 1089999767986790562) (lf 3408215))))) (node (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 123705863954577) (lf 138553095848026) (lf 123705863954577) (lf 123705863954577)) (lf 1441187618644951072) (lf 1876195)) (node (node (lf 17043571204103) (lf 9664315408) (lf 17043571204103) (lf 17043571204103)) (lf 129205167038635) (lf 7315628109) (lf 9298240007367613317292)) (node (node (lf 17044108140563) (lf 133051511095326) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 16443482325) (lf 1693419988130267192)) (node (node (lf 120407060603019) (lf 12482887738) (lf 120407060603019) (lf 120407060603019)) (lf 35737953542169) (lf 120410617757850) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 368681) (lf 16643981413) (lf 368681) (lf 368681)) (lf 1630279) (lf 127558852591782)) (node (node (lf 783713206245908614) (lf 102264782405656) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879686315) (lf 53331750412365) (lf 7584161873)) (node (node (lf 118207768879239) (lf 14631067738) (lf 118207768879239) (lf 118207768879239)) (lf 6863008549520194945170) (lf 118211594469526) (lf 1711436585126035516)) (node (node (lf 86322065875085) (lf 15033172032) (lf 86322065875085) (lf 86322065875085)) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3359031))) (node (node (node (lf 110512261243017) (lf 3506547) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 136355683172466) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7047094345) (lf 8855486620552901755048)) (node (node (lf 792721505079361672) (lf 95667980976156) (lf 792721505079361672) (lf 792721505079361672)) (lf 3154468903) (lf 102158438002440724053245970) (lf 134706483716275)) (node (node (lf 101715094462613) (lf 102266258800686) (lf 101715094462613) (lf 101715094462613)) (lf 16443154611) (lf 123709622509781) (lf 3285391)) (node (node (lf 17044242358287) (lf 16107044931) (lf 17044242358287) (lf 17044242358287)) (lf 35738222026805) (lf 139103053652125) (lf 3473729))) (node (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (lf 7046897705) (lf 99740291179273090748661770) (lf 1062978719843958954)) (node (node (lf 14161207443) (lf 10603487262) (lf 14161207443) (lf 14161207443)) (lf 62126769446959) (lf 1744981) (lf 136905641320629)) (node (node (lf 32437539397651) (lf 12214337590) (lf 32437539397651) (lf 32437539397651)) (lf 12416639155) (lf 9150593986187843240136) (lf 3375385)) (node (node (lf 53328528793617) (lf 14362124374) (lf 53328528793617) (lf 53328528793617)) (lf 139100905906333) (lf 15101296856) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 123705863905425) (lf 128657893703776) (lf 123705863905425) (lf 123705863905425)) (lf 811075) (lf 1892455)) (node (node (lf 25840603750411) (lf 9664503824) (lf 25840603750411) (lf 25840603750411)) (lf 129205167022219) (lf 13758980237) (lf 925743)) (node (node (lf 30238650327059) (lf 11678277678) (lf 30238650327059) (lf 30238650327059)) (lf 32439284424723) (lf 1540279456911474758) (lf 136905641238745)) (node (node (lf 120409073901723) (lf 12483076154) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 68725987057755) (lf 3162407))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 1482915) (lf 128658296356966) (lf 1482915) (lf 1482915)) (lf 56630687948871) (lf 62129454243913)) (node (node (lf 44533509398543) (lf 117657945423896) (lf 44533509398543) (lf 44533509398543)) (lf 11879686285) (lf 53331750412305) (lf 16175169768)) (node (node (lf 118208171532423) (lf 15436374118) (lf 118208171532423) (lf 118208171532423)) (lf 1482805) (lf 53332287348809) (lf 139104127525053)) (node (node (lf 121506572230797) (lf 15704342592) (lf 121506572230797) (lf 121506572230797)) (lf 11584825526706189451290) (lf 123709890977949) (lf 3522871))) (node (node (node (lf 1006739467) (lf 3342709) (lf 1006739467) (lf 1006739467)) (lf 127005875364007) (lf 99135754527527676485877768) (lf 7315742795)) (node (node (lf 3422724115) (lf 10469531676) (lf 3422724115) (lf 3422724115)) (lf 97318524510375) (lf 118211795902611) (lf 134156727763122)) (node (node (lf 119307280507017) (lf 117659421818926) (lf 119307280507017) (lf 119307280507017)) (lf 12685058197) (lf 136904298930391) (lf 3449251)) (node (node (lf 1288046537603203086) (lf 14630469710) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 68723570860061) (lf 9298167940976811278492) (lf 3178821))) (node (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (lf 15637749927) (lf 129207314768011) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 102265185058846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 6241853525) (lf 139104933028053)) (node (node (lf 32437673615379) (lf 119858981978166) (lf 32437673615379) (lf 32437673615379)) (lf 12282388647) (lf 1794139) (lf 3244315)) (node (node (lf 53328528777241) (lf 131955757547606) (lf 53328528777241) (lf 53328528777241)) (lf 1532079) (lf 15101264032) (lf 3211601)))) (node (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 352291) (lf 138553498501216) (lf 352291) (lf 352291)) (lf 11953940565911115726914) (lf 6912794663)) (node (node (lf 43433863667727) (lf 131951059927056) (lf 43433863667727) (lf 43433863667727)) (lf 4094009387) (lf 1062970472097464460) (lf 843855)) (node (node (lf 47832447049751) (lf 12483584058) (lf 47832447049751) (lf 47832447049751)) (lf 92487031301390908245950482) (lf 119311441748167) (lf 136905573990584)) (node (node (lf 8043618172539944263826) (lf 131953878499386) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 136901614297257) (lf 68725718605853) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (node (lf 1482925) (lf 138553901154406) (lf 1482925) (lf 1482925)) (lf 127007083520135) (lf 132506789404873)) (node (node (lf 97316511015053) (lf 126454038577176) (lf 97316511015053) (lf 97316511015053)) (lf 15906218125) (lf 101553901283135817486237712) (lf 16175136944)) (node (node (lf 7896026205551422750854) (lf 16107462768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094107701) (lf 66526426882073) (lf 139104060407996)) (node (node (lf 8117288054694580748428) (lf 16912449600) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399648939) (lf 121510733389981) (lf 3473723))) (node (node (node (lf 2885902347) (lf 3424633) (lf 2885902347) (lf 2885902347)) (lf 8486322021408760414342) (lf 15638143177) (lf 7181459499)) (node (node (lf 3422773267) (lf 123155772080156) (lf 3422773267) (lf 3422773267)) (lf 11879702671) (lf 133605361377491) (lf 66528306159701)) (node (node (lf 7969822190145161576596) (lf 15369355310) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 136903762043033) (lf 3178765)) (node (node (lf 18144022470681) (lf 15435874382) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311901) (lf 53332555800609) (lf 3293509))) (node (node (node (lf 86321394720907) (lf 86871082516496) (lf 86321394720907) (lf 86321394720907)) (lf 12416524425) (lf 128657491845258) (lf 132507057873069)) (node (node (lf 10182981059645284720658) (lf 117658348077086) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 97318524526737) (lf 7852433429) (lf 9298276040563618513108)) (node (node (lf 50031738740763) (lf 126456051843126) (lf 50031738740763) (lf 50031738740763)) (lf 828762948696850582) (lf 1558295504352788506) (lf 3359007)) (node (node (lf 35736342700049) (lf 123159932829786) (lf 35736342700049) (lf 35736342700049)) (lf 1433759) (lf 133606435250403) (lf 3293523)))) (node (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 1400995) (lf 15705350250) (lf 1400995) (lf 1400995)) (lf 1745101) (lf 127008828350631)) (node (node (lf 87420906365063) (lf 85772107743256) (lf 87420906365063) (lf 87420906365063)) (lf 3288702989) (lf 5302214727) (lf 1974385)) (node (node (lf 118207768879251) (lf 1335374) (lf 118207768879251) (lf 118207768879251)) (lf 133602810945683) (lf 118761685926086) (lf 68727329235005)) (node (node (lf 85837127663781805736280084) (lf 548928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 833265998702641304) (lf 53332555702301) (lf 3244337))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368103) (lf 138554169589866) (lf 1368103) (lf 1368103)) (lf 1646665) (lf 136905372803273)) (node (node (lf 720655664502898824) (lf 136349643374616) (lf 720655664502898824) (lf 720655664502898824)) (lf 26941189349391) (lf 63228026216531) (lf 1666395641519816754)) (node (node (lf 84628054252200188107210772) (lf 16644333688) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852236853) (lf 53332287234073) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 15033172035) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12550824091) (lf 139103322218701) (lf 3350935))) (node (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (lf 7046766631) (lf 1663051) (lf 130307900137643)) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 1089990970954121427) (lf 112434676543674628493180980)) (node (node (lf 1269787) (lf 133052584837166) (lf 1269787) (lf 1269787)) (lf 1396146674501828646) (lf 136904298930377) (lf 3178773)) (node (node (lf 18144022437905) (lf 16643981390) (lf 18144022437905) (lf 18144022437905)) (lf 103916399599773) (lf 1585320401323098144) (lf 3342663))) (node (node (node (lf 918828891648401546) (lf 100065222246416) (lf 918828891648401546) (lf 918828891648401546)) (lf 1400875) (lf 7315497035) (lf 139104396091597)) (node (node (lf 99516339658901) (lf 15369224222) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849681) (lf 14295916693) (lf 9298276040562678857908)) (node (node (lf 120407194837147) (lf 136351656640566) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558553) (lf 990912328639266970) (lf 3490079)) (node (node (lf 88521357631633) (lf 128657491050586) (lf 88521357631633) (lf 88521357631633)) (lf 11806208974138999439392) (lf 827491) (lf 3424599))))) (node (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 15033213024) (lf 88521223381137) (lf 88521223381137)) (lf 581699) (lf 1908965)) (node (node (lf 25840603766799) (lf 117657408552976) (lf 25840603766799) (lf 25840603766799)) (lf 129204227498123) (lf 6241755149) (lf 925803)) (node (node (lf 30238650343447) (lf 136350046027806) (lf 30238650343447) (lf 30238650343447)) (lf 32439284441139) (lf 16443416725) (lf 1693419988130136120)) (node (node (lf 120409073885339) (lf 117660227125306) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023605) (lf 1810525) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 434221) (lf 16644874360) (lf 434221) (lf 434221)) (lf 47834058006599) (lf 127008761233574)) (node (node (lf 783713206178758790) (lf 10201071640) (lf 783713206178758790) (lf 783713206178758790)) (lf 12684992683) (lf 53331750412361) (lf 7584161841)) (node (node (lf 118209782161559) (lf 15033172003) (lf 118209782161559) (lf 118209782161559)) (lf 8929061901273753084066) (lf 1777753) (lf 139104664527069)) (node (node (lf 103914386186389) (lf 827456) (lf 103914386186389) (lf 103914386186389)) (lf 1414163272303001642) (lf 123709890978005) (lf 3408183))) (node (node (node (lf 900812294115631238) (lf 3539315) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 127005338443943) (lf 138554706460786) (lf 127005338443943) (lf 127005338443943)) (lf 5436416009) (lf 9150634525732254580904)) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (lf 3154468879) (lf 102158438020455122562727954) (lf 134706483585203)) (node (node (lf 88520954929289) (lf 11677466670) (lf 88520954929289) (lf 88520954929289)) (lf 12685090997) (lf 136903762043093) (lf 3293443)) (node (node (lf 1288047087694594070) (lf 16643981379) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 35738222026797) (lf 9298167940976811344076) (lf 3506497))) (node (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (lf 89464347826477860678582280) (lf 129207314784459) (lf 129758144315562)) (node (node (lf 12013756563) (lf 10940039198) (lf 12013756563) (lf 12013756563)) (lf 62125695688721) (lf 5973385299) (lf 139104664576213)) (node (node (lf 50029725442067) (lf 12214362166) (lf 50029725442067) (lf 50029725442067)) (lf 101717107957927) (lf 8265118743802991411352) (lf 3424537)) (node (node (lf 53330676293663) (lf 15369683030) (lf 53330676293663) (lf 53330676293663)) (lf 851282596235411612) (lf 123709823844512) (lf 3440975)))) (node (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (node (lf 725166411895472272) (lf 131956428636256) (lf 725166411895472272) (lf 725166411895472272)) (lf 630857) (lf 7047274535)) (node (node (lf 43432789794827) (lf 15369109520) (lf 43432789794827) (lf 43432789794827)) (lf 6862972516324592599178) (lf 15906611405) (lf 876647)) (node (node (lf 47830836371475) (lf 12214255651) (lf 47830836371475) (lf 47830836371475)) (lf 63225878470707) (lf 1540279456911474710) (lf 136905641107641)) (node (node (lf 120409073868947) (lf 15369453626) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 53332555816989) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 1417385) (lf 131956831289446) (lf 1417385) (lf 1417385)) (lf 98531217785703672605851654) (lf 108807751488355205487820872)) (node (node (lf 44533509398537) (lf 119856968712216) (lf 44533509398537) (lf 44533509398537)) (lf 15906250925) (lf 62127843434513) (lf 132506990739632)) (node (node (lf 118209782210711) (lf 15704342563) (lf 118209782210711) (lf 118209782210711)) (lf 3825639475) (lf 66526963769431) (lf 139104597410012)) (node (node (lf 121506572181645) (lf 16107044928) (lf 121506572181645) (lf 121506572181645)) (lf 1414162721943142426) (lf 139103053766869) (lf 3359035))) (node (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (lf 127005338427527) (lf 14564270279) (lf 7315742763)) (node (node (lf 1812127763) (lf 10469621788) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 133605361361107) (lf 133605831098546)) (node (node (lf 119307280490633) (lf 119858445107246) (lf 119307280490633) (lf 119307280490633)) (lf 16443220149) (lf 123709622509721) (lf 3514795)) (node (node (lf 10805829783) (lf 15033172046) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 9298154428528259072156) (lf 3195205))) (node (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416589993) (lf 128657491853515) (lf 110016382146554406048989228)) (node (node (lf 15944596496403) (lf 10603724830) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446953) (lf 7852466261) (lf 139104933028021)) (node (node (lf 50029859659795) (lf 123157516910646) (lf 50029859659795) (lf 50029859659795)) (lf 12282388631) (lf 1558296054712647754) (lf 3375389)) (node (node (lf 35736342732817) (lf 133055269191766) (lf 35736342732817) (lf 35736342732817)) (lf 1532063) (lf 123709823844512) (lf 3244369)))) (node (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 15435874405) (lf 417827) (lf 417827)) (lf 1679561) (lf 128108608643271)) (node (node (lf 81605370723237347941498886) (lf 133050571571216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3020251149) (lf 5436465227) (lf 843823)) (node (node (lf 47832446984199) (lf 524323) (lf 47832446984199) (lf 47832446984199)) (lf 92487031319405306755432466) (lf 119311441748119) (lf 136904768684216)) (node (node (lf 8043618172539944263818) (lf 133053390143546) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 136901614297241) (lf 68725987057749) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 1876141) (lf 131957099724906) (lf 1876141) (lf 1876141)) (lf 127008023044231) (lf 132506789404841)) (node (node (lf 97316511015049) (lf 128653061865496) (lf 97316511015049) (lf 97316511015049)) (lf 8707709976289488486540) (lf 1728595) (lf 1990771)) (node (node (lf 1253401) (lf 16241279011) (lf 1253401) (lf 1253401)) (lf 3825639445) (lf 66526963769429) (lf 1139544861982818492)) (node (node (lf 8117414157133615939732) (lf 639043) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 139103053766813) (lf 3506491))) (node (node (node (lf 5033385995) (lf 3449251) (lf 5033385995) (lf 5033385995)) (lf 1384489) (lf 14564270217) (lf 7181262891)) (node (node (lf 5570256915) (lf 15369207836) (lf 5570256915) (lf 5570256915)) (lf 11745452199) (lf 120410953375891) (lf 66528306159669)) (node (node (lf 7969822186296669536392) (lf 126455514972206) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772796951) (lf 136904298930389) (lf 3211535)) (node (node (lf 18144022470673) (lf 15704342606) (lf 18144022470673) (lf 18144022470673)) (lf 95509714816837451367415836) (lf 53332555735073) (lf 3342661))) (node (node (node (lf 95118293082253) (lf 9663963152) (lf 95118293082253) (lf 95118293082253)) (lf 15637881001) (lf 1679437) (lf 139104127639757)) (node (node (lf 10182981059645553156114) (lf 119857371365406) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030849709) (lf 14564368595) (lf 9298276040563618513076)) (node (node (lf 85232590957988797898440714) (lf 128655075131446) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1515577) (lf 121510733439179) (lf 3408159)) (node (node (lf 53328528744465) (lf 14630559834) (lf 53328528744465) (lf 53328528744465)) (lf 102266796621982) (lf 1053968771944571042) (lf 3342675)))) (node (node (node (node (lf 2617434119) (lf 3162467) (lf 2617434119) (lf 2617434119)) (node (lf 1466531) (lf 16107044965) (lf 1466531) (lf 1466531)) (lf 1876173) (lf 127558852821190)) (node (node (lf 96216999387271) (lf 86871619387416) (lf 96216999387271) (lf 96216999387271)) (lf 7315267629) (lf 5302214671) (lf 7584194665)) (node (node (lf 87421443301511) (lf 14362001443) (lf 87421443301511) (lf 87421443301511)) (lf 133603213631667) (lf 972895731106496662) (lf 1711436585663037532)) (node (node (lf 85837127663781805736280076) (lf 639040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1116994424628740264) (lf 68725987057693) (lf 3162419))) (node (node (node (lf 110511187370119) (lf 3359091) (lf 110511187370119) (lf 110511187370119)) (node (lf 30239724216359) (lf 133057014022256) (lf 30239724216359) (lf 30239724216359)) (lf 5436416071) (lf 136905372803241)) (node (node (lf 792713258540826760) (lf 138548666662936) (lf 792713258540826760) (lf 792713258540826760)) (lf 3288719403) (lf 63227757748243) (lf 1666395641519685682)) (node (node (lf 84628054252196339615170568) (lf 16912449571) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12416622771) (lf 66526963769369) (lf 3195139)) (node (node (lf 1302559) (lf 827459) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 123709890863261) (lf 3375425))) (node (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (lf 3825606697) (lf 50033081294923) (lf 129207851638955)) (node (node (lf 14161191059) (lf 133051376877596) (lf 14161191059) (lf 14161191059)) (lf 35737416622125) (lf 981902380739747986) (lf 112434676557187076642734132)) (node (node (lf 17044376608779) (lf 136351119769646) (lf 17044376608779) (lf 17044376608779)) (lf 1396146674501828630) (lf 123709622395033) (lf 3227925)) (node (node (lf 35736342749209) (lf 16912449614) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021037) (lf 1585320401323032608) (lf 3375433))) (node (node (node (lf 918828892453707914) (lf 102264245534736) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827831894059) (lf 6241787981) (lf 139104396091565)) (node (node (lf 117108525703317) (lf 126454441230366) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 14832836821) (lf 2039929)) (node (node (lf 102814874558611) (lf 138550679928886) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023607) (lf 120960977617050) (lf 3522847)) (node (node (lf 123705863954589) (lf 131956025983066) (lf 123705863954589) (lf 123705863954589)) (lf 1441187618913452080) (lf 860261) (lf 3490135))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251a525c4d50a39 0x2202173c2e705e2 0xb9e173887b05ca 0x2936520868b13b9) (w 0x293e344868b13a9 0x2946517868d12ad 0x2944344869712b5 0x1dd6437877494a3)) (q (w 0x29560e38a538f7e 0x100a52bc86f0f7d 0x14fc45c4a5994a6 0x71a52dca41141e) (w 0x1d443e44a5d82ea 0x1f1a52fc4050f93 0x29863be84050e9e 0x1f0c531c85710a9))) (q (q (w 0x299e202870514cb 0x108a534c5f50c3d 0x21bc3cc4a6b8aa6 0x215442b88168f33) (w 0x1c1c537c5e114db 0x29ce0f385e094e3 0x204a53ac68911fd 0x21bc4284a778eea)) (q (w 0x29ee43787ae94f3 0x8a43ea88110f11 0x101253fc41514fb 0x1a244f44a8194ca) (w 0x29e653c87a49507 0x1922542c5f51505 0x1a245194a8784da 0x1d443bf4a899482)))) (q (q (q (w 0x1982545c1c90eff 0xb942024a8d8d86 0x27fc2c788dc951f 0x2a4e08a8a5c9523) (w 0xf2446e4a9583ce 0x23a414488ec952f 0x264434489948513 0x2a6e09285229533)) (q (w 0x2a76343868f145d 0x222a54fc1750391 0x42550c1e703c6 0x1e7a551c21f0646) (w 0xc543c0879f90be 0xdfc1ae4aa58452 0x2aa61e583fe954f 0x72a555c34b0df9))) (q (q (w 0xc92556c1e1020e 0xaa43984aaf867e 0x29ec3df4ab1854e 0xf2c20083a71567) (w 0x16ac4da4ab583ce 0x1ab255bc9a3134a 0x213c3af4ab98ce2 0x203c42787d08ebf)) (q (w 0x188255dc5a3082a 0x155438b4abd849a 0x2b0637086cc957f 0x2b0e2018a530395) (w 0x1c42562c55f0bd9 0x82447c4ac78c7a 0x2b2e3a988629593 0x1f1c566c81b1031))))) (q (q (q (q (w 0x1fa2568c5df159f 0x206c3f547e9907a 0x1d363a687a88fd7 0x1f023d4ca770bbd) (w 0x100c569c86510ce 0x6040c2801095ab 0x2b66437880495af 0x1d3c3db4adb9026)) (q (w 0x1ec643387b095bb 0x2b744054adf8eee 0x245456b898895bb 0x2496492801095af) (w 0x2b5c0c3817f0306 0x2b8656c886295af 0x42571c9410021 0x24a400849199232))) (q (q (w 0x245648a80109253 0x156421185bd0bd5 0x108a572c5ed0abe 0x29aa573c5bd0b72) (w 0x2b3c2014a6b8a92 0x182c1f3873095d3 0x2bae11b82390c12 0x6560cb800b0329)) (q (w 0xd820cbc86f0f49 0x29943834aed94f2 0x2bc60cb87be95df 0xc141d44af386c2) (w 0x2bde3a787aa95eb 0x1cba57cc77d06c2 0x1ff257dc6090c16 0x2bf63bc87fd90ae)))) (q (q (q (w 0x21bc3fc4aff8a22 0x1de2581c8511603 0x24440084b058e9a 0x25ac1bf89f09223) (w 0x16cc2114b079342 0x25ac297897c9613 0x2c044094b0b92de 0x2c3e4338864961b)) (q (w 0x1c523a7c74f0ef9 0x295c3fc477d8aaa 0x26941bf8a128ff3 0x1d143d04b1192de) (w 0x8ea3a2c787062e 0x1052490c9e71242 0x182c3984b138f9a 0x250411d4b158c12))) (q (q (w 0x1a2c47949419456 0x1a5c3184b179206 0x1a2c4cf4b198d1a 0x1e2a58ec9af1637) (w 0x29f23a5c2290e96 0x15fa19bc415066e 0x1b8438a478b81ca 0x2c7e073801094fb)) (q (w 0x198a590c6e10d95 0x21bc3f24b238bea 0x2c9643388068fcb 0x12f42b84b278ff6) (w 0x2cae37087109653 0x2cb64f6863313d1 0x1892597c67d0d65 0x256a598c2470c6e)))))) (q (q (q (q (q (w 0x72a599c9570c66 0x2cd6474894d15fe 0x252c59bc69112b1 0x240c34389009673) (w 0x23fc34a88f29677 0x23cc3488900967b 0xf2c1e488e2967f 0x23141ea89609683)) (q (w 0x236c1ea8a3c9687 0x2d1e34c899e968b 0x29840e54b49928e 0x2cf43198b169697) (w 0x2d3e4868010969b 0x267c5a8c6951355 0x272c34a89e896a7 0x247648e801096ab))) (q (q (w 0x2d5e302860b0d91 0x2d662a484cd0a41 0x2d6e134826d0d69 0x264447f816111b1) (w 0x181c305871296bb 0x2d8622a86b496bf 0x2d8e51b869312b5 0x2d8c346868712b1)) (q (w 0x1ac33385fa96c7 0x2534297895e96cb 0x25443498a0c96cf 0x2dae31a845a96d3) (w 0x2db615382b30ccd 0x2dbe1e6827f0755 0x1ecc421c8571085 0x2dce437883e96e3)))) (q (q (q (w 0x2dde35e8b758f7e 0x2de61178235073d 0x1c8c5bdcad30801 0x2dfe264842296fb) (w 0x2e0642088670f4d 0x116a565cacb107d 0x18243414b8384ee 0x2e1e0cb8862970b)) (q (w 0xea25c4c7bf0801 0x217c39d4b8b9566 0x8a40018781171b 0x2e463148704971f) (w 0x1c1a36ac6d50e0d 0x1b4c4834b938a7e 0x21064338840972b 0x1af25cbc2dd0d65))) (q (q (w 0x26b241fc753107e 0x24225ccca3b06fe 0x1cec0014b95972a 0x1e941af473b8e7a) (w 0x1b4c35f473d8ea6 0x2e6e0c489288f4b 0x29e61b08a790e11 0x2e761be837f1179)) (q (w 0x10045cfcab30755 0x266413f895e9743 0x250c1bf89469747 0x2e9e1be8962974b) (w 0x1c923a8c7510f71 0x1b4c39147b98cda 0x2e4e1c18b929753 0x17e611086050bf1))))) (q (q (q (q (w 0xea45d5ca7b10c5 0x1a4035866a975b 0x2eb65d68722975f 0x267a5d8c37f0809) (w 0x18ac3844bb38792 0x2ede3388662976b 0x23ba5dcc6710e5d 0xc3c3604bbb86fe)) (q (w 0x2c262d78b08977b 0xd7a5dfc5010df1 0x2f0e2008bc195e2 0x2f16535811d0a3d) (w 0x1cba5e3c6d10e65 0xea25e4c735069e 0x5f41f34bcb861e 0x2f3e31a86ac979b))) (q (q (w 0x1cd25e8c66d0d59 0x217c3f84bd38a0a 0x277a5eac7cd0fe3 0x18a43844bd78da6) (w 0x256c171889497b3 0xe0c4d94bdb85ce 0x2f7e227843a97bb 0x17925f0c5250a42)) (q (w 0x2f8e21184f709f2 0x108a5f2c4d50b09 0xf344654be78b52 0x2bb6576870497d3) (w 0x2fae01980370a49 0x191a5f6c4ff0845 0x2fbe35686b304e6 0x2fc62a2854b0845)))) (q (q (q (w 0x17aa5f9c2ab07cd 0x15742114bf583fe 0x2fe6227842297ef 0x108a5fdc66d172d) (w 0xd2c37d4bfd89f2 0x2f9a5ffc7110e2e 0x219c3fd4c018b4e 0x301619f839c9807)) (q (w 0x1c4438a82770c89 0x1d4c4318724980f 0xc5c687cc8ea7 0xd3c37e47cd882a) (w 0x182c5ff4b8d8e56 0x14043974c098e22 0x250c1be88a09817 0x17de30285f6981b))) (q (q (w 0x1772607c44f0871 0x10742e64ae995d2 0x12cc2f045cb8b96 0x304626a85208b9b) (w 0x1b22609ca6b1535 0x133c2bf8c158a0a 0x30662d58732982f 0x190e32185510e21)) (q (w 0x306e38882770e29 0x3076292844f0a41 0x1cc23a2c7450451 0x2bf42874c1f8766) (w 0x308e53b85dc9843 0x30962c284890afd 0x1dda613c109038d 0x2b7c0e44c2990ce))))))) (q (q (q (q (q (q (w 0x30ae1e581e30752 0x118e22f84630f99 0xeaa616c5f50d91 0x15342904c2f95be) (w 0x30ce159872e9863 0x15fc2bd806b08e5 0xd7c58281ca986b 0x30e61ea8400986f)) (q (w 0x1a0a61dcaef0801 0x1d4c4024683891e 0x146428447538ade 0x1b4438145198a36) (w 0x114c0244c3d8c52 0x18cc35a4c3f8056 0x144458685e09883 0x201e61488069887))) (q (q (w 0x30a60ba857314ba 0x31162af85590845 0xb74623c6290d69 0x1014625c7091893) (w 0x155c5fb4c4d8716 0x1ab4157868297ef 0x29dc2f046838d6a 0x22425681c9189f)) (q (w 0x314e0b081c698a3 0x18ac29f8a6f0e11 0x108c264847094df 0x21c40eb889c98ab) (w 0x304012804898af 0x16342b94025818a 0x15c456d85dc98b3 0x1aec40d884498b7)))) (q (q (q (w 0x1ef43f14c5d9016 0x317e00184650e92 0x1922630c6770cc1 0x1bac371823b0cea) (w 0x3196345895a98c7 0x251a633c1d30801 0x2bdc3ff4c6983ce 0x31ae34a895695ef)) (q (w 0x71c636cb0506bd 0x31c634a894a98df 0x72a639c1f3128d 0x71a63ac50f15fa) (w 0x2bfc0e34c4f989e 0x18dc3104aff822a 0x178263cc24918ef 0x6ec4624c7b894e))) (q (q (w 0x1c7c39085950786 0x31fe40a85dc98fb 0x2584640c3e11189 0x251a641c58d0b1e) (w 0x31a44744c8583f2 0x1f5e3eb8414990f 0x74c644c1551141 0x177428883770272)) (q (w 0x214c40a87fb0e0e 0x163438f886510ce 0x1404373850712c2 0x300c28841398da2) (w 0x4e438f810310ca 0x1b4437389610b1a 0x1a141258c768273 0xdc3104c038476))))) (q (q (q (q (w 0x300c1178c630c3e 0x17d436486eb0dce 0xe2c4a34c77883a 0x323609388a09917) (w 0x1004647cad30e49 0xd7a648c3cb03f2 0xf2c4a24c93974a 0x325647483ef128e)) (q (w 0x1ffa64bc3cb128d 0xa3455147ff9036 0xc94005828e9933 0x31c663889569937) (w 0x30e264ec43b0a39 0x1eb264fc81d0f92 0xd429047ad8f96 0x21ac3924ca18a3a))) (q (q (w 0xea240cc8191036 0x31e41924ca3879a 0xaa464c86850476 0xd8c4a14ca58bea) (w 0x18841b88252994f 0x329a654c5f518c6 0x18dc310836f047a 0x1e9c654822f0d0a)) (q (w 0x1ac63e886510ce 0x44652866b00c2 0x19b4290810301c6 0x24344aa8c77083a) (w 0x141c28086eb0da2 0x258436783050a0a 0x31c42fa86c90dce 0x318c21c861e90cb)))) (q (q (q (w 0xd8a631c5f5045e 0x2d9c09c4c7d8f5a 0x187c21285e512a2 0x318c342823b0c6e) (w 0x19b44a78865129a 0x24344aa8c77083a 0x257c28285010dd6 0x17d436486e70dc6)) (q (w 0x1ac58f413998e2 0x141409c8c170af6 0x17d463b86c90d9e 0x4e64aa890d18e2) (w 0x722432cca11939 0x177253bc5df14ee 0x15342f24b1f8a4e 0x108c3398a5098c7))) (q (q (w 0x326a63bc9550272 0x188401b82491932 0x8ec37e863b0c3e 0x1b24367866b068a) (w 0x19dc33d8c770bea 0x243409c84230916 0x4540e3413992aa 0x326e24785e498ef)) (q (w 0x212a3a9c45d0ea5 0x105436e87d51022 0x205c3fe850e8dbb 0x18841358716993b) (w 0xa3c3354ca58c76 0xd961b286ca994f 0x32a631d82490c41 0x32ae37283190d95)))))) (q (q (q (q (q (w 0x32b64ad868b1295 0x10e23e8c7d10829 0x187c657c621006e 0x187c54386269963) (w 0x32ce29385e4950f 0x329a65ac6330e21 0x94c3134ca788e2 0xc6c65380050872)) (q (w 0x32c431b823b0632 0x132c27d86cb0bea 0x19d43398423099e 0x4e44aa890d195a) (w 0x325209ccc710bea 0x325c1d34ca782ea 0x32e6370872e996f 0x251a65dcb6d07cd))) (q (q (w 0xfbc4a24cbd9872 0x119c2d4857a997f 0x330e36887229983 0x1052662c1750ae5) (w 0xd1437e47d58faa 0x1002663c6c90d9e 0x1c0a664c38b03d6 0x1b442ed8ccb94da)) (q (w 0x333639a87310b0e 0x2282667c54d10c9 0x149c29f8521023a 0x58c640894499a3) (w 0x2f5420a4c8182ea 0x334e2a3886497ab 0x251a66ac3eb1285 0x32dc4a24cd78806)))) (q (q (q (w 0x32de182827d0776 0x202a66cc55b0e29 0x6442c24cdb9036 0x25141f788e899bb) (w 0x201652b880499bf 0x337a52bc11506bd 0x1cba66fc16302d6 0x15144324ce18b5e)) (q (w 0x327e64f85dc99c7 0x198c330806d08e1 0x2e941c58c8c99cb 0x29942004c8d928e) (w 0x1cba674c70919cf 0x2582675c6e70b72 0x161c2c68ced8e5e 0x17ac27f85ec99df))) (q (q (w 0x2e940f98ce899e3 0x18a43574ce9928e 0x1cba67ac2dd19e7 0xa9c1474cf795ce) (w 0x14142f24cf9876a 0x32c267dc6c90a02 0x33f663185e50e1a 0x108c2448735198e)) (q (w 0x33e4364895519f6 0x17d4367866100da 0x243409c8c711646 0x33fe314870299f7) (w 0x34064af8cb116ce 0x215c3d98c970759 0x25146508d0110aa 0x57407383bf0022))))) (q (q (q (q (w 0x1b4413e890d182e 0x1b8c28086cf060a 0x11c436486e712c2 0xeb64a8841d00da) (w 0x202c3918ca718b1 0x1edc437881b10c6 0xeec65b89450f5e 0xeb459143bf8b1a)) (q (w 0x31c409c85f50cc2 0xefc4b043ad99f6 0x119c244894f0e6a 0x33ec4a883ad0846) (w 0x117436486d112aa 0x1b3c330806d19f2 0x4e46388b230bea 0x18cc35643ad921a))) (q (q (w 0x1ebe04481c8877f 0x202e2b88cdf1189 0xca22fbc2210bed 0x86c1294329843e) (w 0x1bd630586f484a7 0x1bea37cc60b0df1 0x8842fd46fb8c16 0xa3e10e828e8bf7)) (q (w 0xcaa12ac21b04a9 0x182c37b432b843e 0xc9e10f83268def 0x2aaa192c21f0649) (w 0x182c37e48558c16 0x191630386448dfb 0x1a12324c6070c91 0x181c32346858c12)))) (q (q (q (w 0x21be10f8aae8c8f 0x2e32486c60b177d 0x87c67c4aab8a0a 0xa0610a8280955f) (w 0x18c2317c5ff0c5d 0x102423246318bfe 0x1b7e30186de88cb 0xc5a36dc6030db5)) (q (w 0x85c18a4317842e 0xc4e10b8312862b 0x131a337c6010cdd 0x102c26144c78816) (w 0x131620584c48987 0x10ba122c2130489 0x8642f9442f880e 0x2c662ff8b188be7))) (q (q (w 0x2a925acc11d16b1 0x102462f4aa5842e 0x2d961108b64971b 0x300a231c40908c5) (w 0x1d1c0014bbf8012 0x1d263a480028e8f 0xa39fc73f0005 0x1d0c00147418e82)) (q (w 0x1d0e3c082288007 0x8a23c0c7830451 0x1e1c11447838f0a 0x8a63c482288f0b) (w 0x1052133c79104cd 0x1f4c20a47878f9e 0x1e263f0844c882b 0x1a6a226c7df0899)))))))) (q (q (q (q (q (q (q (w 0x219c3b8469b9076 0x1d9e42b87668ee3 0x1d6a133c85704cd 0x20f43c4475b907a) (w 0x1da640d87688f13 0x1daa3b9c81b0ee5 0x217c40f476b8f96 0x1f2e42f87d88f23)) (q (w 0x1cfa3c6c85f0f19 0x21843c0473f90c2 0x1e1e43087868f03 0x1d023e7c84f1055) (w 0x213c3c14741909e 0x1f4642787d08f07 0xa3e9c8391041 0x20e43c240039072))) (q (q (w 0x105641c84148f0b 0x200a3ecc8110fe9 0x20443a347df9022 0x1f5640887d48e8f) (w 0x1d223cbc7bd0f2d 0x86c00847498f7a 0x8b611680108437 0x42110c2210021)) (q (w 0x87c008421d843a 0x8ae1158010843f 0x423dec8e70021 0x24e400847e1925a) (w 0x200e49a80108feb 0x42408c8c30021 0x24c4008481b927a 0x4643c8010903f)))) (q (q (q (w 0x8ea004c0090475 0x3c11d400d801a 0x17f420685f2801f 0x17ce30285fa8477) (w 0x2d922fdc60b1555 0x794628482180d2 0x20e63048bbe9057 0x14ae299852b0fa9)) (q (w 0x202e2c385bf1015 0x189c11a82510649 0xeec26f8437051e 0x2a2a41dc0eb043e) (w 0x231442e808919be 0x824381887b11d2 0x15a4314820d0406 0x74c293894b1962))) (q (q (w 0x2a044a3483d92be 0x1acc5d282dd0e0a 0x189c543862904a2 0x136428a821d0c3e) (w 0x1b4467e895f107a 0x17ac0e9883b0d96 0x122420e806d0bca 0x2c8c5f18467129e)) (q (w 0x17d43308955075a 0x137a41ecc710272 0x213e075821f086e 0x1ad242bc7b10751) (w 0x2e14157822f0c8e 0x217e0b58ca28c8f 0x21ba097c12f1285 0x2410f486186d2))))) (q (q (q (q (w 0xf242004867801a 0x230e1c58c3890f3 0x1012473c48f0d65 0xf544a3492d8716) (w 0xfcc47449318e46 0x24e640381c8926b 0x143a49ec7470f45 0x32f2540c7071606)) (q (w 0x215c3bb4a8b974a 0x2aae33e8bee90af 0x1b3a5b2c4f91829 0x2cda5dfc6cb09f6) (w 0xabc5c2483d907a 0x252a5f1c6ad0d6a 0x201c2ba483d907a 0x44c08787489807))) (q (q (w 0xf4c3a54c158396 0x1c94570857298a3 0x317e1e6859502d6 0x23a2638c6e31969) (w 0xe2c200412f825e 0x323c2014ca38796 0x32de07284de994f 0x17aa65ec0eb09bd)) (q (w 0x1c2267cc5bf0416 0x18a467dc40514ca 0x33f635986ad05ba 0x340078009169d) (w 0x341625b86cc9a07 0x19f45b14d07860a 0x30f661e86ac9a13 0x329a685c6330d05)))) (q (q (q (w 0x1ab435a866d05ba 0x61c4a24ca78c66 0x30e420088c50796 0x23140be88e89a1b) (w 0xe2c68681eb03be 0x344636886c89a1f 0x31c2689c4370a49 0x2b842b84d158aae)) (q (w 0x346666f85709a2f 0x346425e88651299 0x2d0c391886315b2 0x257436984f9128e) (w 0x25842dd88c5107a 0x161c2d3894f0b72 0x255421184ff12be 0x17c43368ce49a33))) (q (q (w 0x210c43186bb0e3e 0x346e2b8880915b2 0x24c2540c10b1501 0x12f42b88ad910c6) (w 0x185c672493199be 0x2c3c38f866d0d5a 0x71c348877712b2 0x252c08181cf11d2)) (q (w 0x24c44a6851d0a42 0x253c2f681d319be 0x257c3698d19195a 0x258427c84ff0b0e) (w 0x169c2dd88c50b72 0x20f44ae89550846 0x30e440285709263 0x17b40e9894719be)))))) (q (q (q (q (q (w 0x253268cc4bd06ee 0x257438a8d19199e 0x253c27c8587107a 0x23142dc89610b4e) (w 0x13fc6568cb50b76 0x24c44aa84230a0a 0x346640385709263 0xf340b58d170e45)) (q (w 0xc3c0e6812e9a2f 0x2b642b9885f093e 0x21b4431877f0ea2 0x25141e6816b0e46) (w 0x15c2097c1030da6 0x3476391885f0d72 0x251268fca530801 0x1fe42024d2187d6))) (q (q (w 0x14d41c581090a1e 0xb9c4a388a111d2 0x74c105820903fe 0x348e1f989428ff3) (w 0x24c42f24d2591d2 0x34a621285129a4f 0x1c8a695c30f18dd 0x1b4c2ca83d515aa)) (q (w 0x34b61f0873295ab 0x19ac697c2a90d09 0x32341c58c889a63 0x2282644c94706ee) (w 0x21b410687c91186 0xf5456a872305ce 0x74c36989470b2a 0x4240858d2485cf)))) (q (q (q (w 0x230e3df8b010a1e 0x2a02692c9310bd5 0x230c2004a818706 0x25841c587330786) (w 0x23140e982e7128e 0x34944ad84bd0ff2 0x1564280894d1142 0x108c69385270a8a)) (q (w 0x25744af893112aa 0x77463a47f9907a 0x3482461c5350212 0x2a0461d89430796) (w 0x2cda690c38b0da6 0x25843978d338ce2 0x19c46724d359a42 0x34e6084850e9a6f))) (q (q (w 0x34ee33787d51069 0x2240e54d3d8542 0x350641486309a7f 0x184435d4d438f02) (w 0x34d44a546118a1a 0x253445084bd128e 0x149c2a285590a02 0x1fe469281d31a4e)) (q (w 0x257c49889550846 0x2d3a3fcc83d12ba 0x34962908ca101c2 0x35162bd857f00d6) (w 0x2244614d478992 0xe2c5778d0e9187 0x2ee44b086d3128e 0x3132577c57f186a))))) (q (q (q (q (w 0x1de43ba8a630f7e 0x22845778cac9a1f 0x149c27b85590a02 0x108c3fc894f1a4e) (w 0x25744af893112aa 0x4945a74559907a 0x165409747f9978a 0x2f162ca8d16825f)) (q (w 0x345e0c58189169d 0x349a6a4cb0f0e41 0x15644aa84230aae 0x349e376872e8aaf) (w 0x14826a5c6331961 0x5d43d74d4d896e 0xddc36887149a9f 0x16540b58d1c9aa3))) (q (q (w 0x58c2ca85709a3b 0x1b443698cec9aa7 0xb7456a894699db 0xb9c4ad81d30d66) (w 0x16fc57388c512c2 0x253c2ab8955091e 0x1cd2173c83d12ba 0x230c4504d55869e)) (q (w 0x230e105820910f6 0x17926abc34f0df1 0xb9e2f6895f05ce 0x1ab262ecc5d0add) (w 0x298c6acc7030c52 0x202c6aec8091ab7 0x202e24786d318ca 0x1dfc1f781cd11d1)))) (q (q (q (w 0x149442e8103025e 0x18a430b849f0e06 0x357435686610ae6 0x255c4ad895919be) (w 0x253434a868b0d22 0x231440584b7097a 0x161c24784890b7e 0x252c2f586d30a4e)) (q (w 0x4be41e895d0aae 0x15bc41185910fa9 0x1aec24e84270476 0x21445808b730a1a) (w 0x2fbc314860d0e06 0x192c3398d5d0d5a 0x202e25e86d308ee 0x15ba097c12f12bd))) (q (q (w 0x19dc6844d5f9aba 0x355c39a4d098aae 0x10746848d578e5e 0x25842ab85bd107a) (w 0x4be173894f025e 0x198a684c4890cc1 0x1b0c64183e5051e 0x163c6778735118a)) (q (w 0x11746af4c838b0e 0x35862fa8c6a9abf 0x19842358c831abd 0xeb425b8d6119ca) (w 0x252c4af8b390272 0x339259cc95d129e 0x4e46b08bb91a12 0x2ce4368869112b2))))))) (q (q (q (q (q (q (w 0x2ce64ae89611296 0x1ab2641c9551a05 0xf946418d038c6e 0x33bc39a86e91abf) (w 0x163c46285870cfa 0x35960f98ae89ac7 0x32b2262cbd50989 0x1ba46414b399672)) (q (w 0x2fbc3568bb90c6e 0x19843318489050a 0x359e09c895519ca 0x320c34a8d0312ad) (w 0x1cd446286f307ca 0x161c2c78cef1aae 0x25444a58d330d6e 0x143424c85da9a07))) (q (q (w 0x202459287fd102a 0x176c586850c9ad3 0x35a42b78497093a 0x12f46568d03161b) (w 0x340e4a58951129a 0x355c39a86f31abd 0x255c4ac86711772 0x256c6afc6950d22)) (q (w 0x161c2c788c50d16 0x35a635b894b12a2 0x32226b5c2650c61 0x1cc46418709069a) (w 0x1b4418082ff0c52 0x357435986ad10f6 0x298c40a85db095a 0x1a2c4ad8809164a)))) (q (q (q (w 0x251418789429adb 0x32044748c1f07e6 0x1aec36086d10e62 0x176c2f8881316e6) (w 0x117424b86610cce 0x1a444ac856f0ae2 0x19c46ac895e9adf 0x250c646835e9ae3)) (q (w 0x23a429083f30206 0x1b4435c87311902 0x205c3d68a631ae2 0x12dc338895f103a) (w 0x148409188a0991b 0x31a4474894703f2 0x307c4a24d738bba 0x1ae4333827d075e))) (q (q (w 0x15cc6b8845d0da2 0x205c646875114c6 0x35bc25b8d73103a 0x1a444ac86711ada) (w 0x340c6b4868b12b6 0x257c4b0894b12a2 0x323625e8b0c983f 0x253c4a88c1f1671)) (q (w 0x322420089469673 0x355c39a85070786 0x307e2c3895f19de 0x298c12b86310e09) (w 0xf943e18c831912 0x1cd460f85070de6 0x19c45dc8d5719da 0x1a2c348895b12b2))))) (q (q (q (q (w 0x1e1c46288290d2a 0x161c2c585d50b1e 0x14ec5b3894912a6 0x17564af86b70a6e) (w 0x108a60fc1230a41 0x1cd4677c5c30b8a 0x32241a887309a07 0x251c20184050786)) (q (w 0xb7418082ff1906 0x177c25686b310f6 0x35a630b86ac9913 0x35b62b7845d0cc2) (w 0x17c467685c519c9 0x202442186c10d7e 0x7cc18788c51ada 0xfbc4a18947128a))) (q (q (w 0x307c29184b707e6 0x253c63488e90246 0x340c4624ced8ce2 0x32064aa81631902) (w 0x32042b9849f0391 0x256c34889590ce2 0x2b6440e877f0d16 0x17c43604d6d9026)) (q (w 0x117418786611ae3 0xfbc2b78943128a 0x23a460f84b707e6 0x204c56c8b731ada) (w 0x256c34889590ce2 0x307c4744d738d16 0x15bc2b984b71902 0x177c3df849715b2)))) (q (q (q (w 0x19c46768d731912 0x1a444ab895b12b2 0x252c2ea86950d16 0x14fc4508b67129e) (w 0x11742b745d592be 0xeb42fa84b70cc2 0x1acc15587349903 0x11ac244828f1913)) (q (w 0x33946b386630cc2 0x256c4ac85f50272 0x1a54345869112ae 0x359e4ae8ced9296) (w 0x25844a88b390baa 0x2ce669989608bab 0xdd2605c4ff1815 0xd1c1a08ce9024e))) (q (q (w 0x337c2b94ce98786 0x333436884971aba 0x333635686290e62 0x320c6668ce90ac9) (w 0x186415286290c6e 0x198433386b30d5a 0x15ac2e28489118a 0x256460584231aae)) (q (w 0x2ce434a869112ae 0x257c4a889550d6e 0x320a59cc52712c2 0x2ce46b34ccd85fe) (w 0x175465689611296 0x302c6ab4b39929e 0x161c6b386b71a66 0x252c2ea8cad1672)))))) (q (q (q (q (q (w 0x7e420045d592c2 0x147407284e29673 0x337e2188cad8a46 0x33a63918c691929) (w 0x1c7c39182a10cdd 0x359e419866e9a67 0x10c46bac6350c3d 0x1c7c3148bd09aef)) (q (w 0x106466f4d798e06 0x15b42e985d519bf 0x35ca6bdcb670a4e 0x35ec0e985df179e) (w 0x255c5b385270d6e 0x257c29f88a10d2a 0x1a444ac89610ce2 0x58c49c85729af7))) (q (q (w 0x81c10088c511d2 0x1ab443d86350baa 0x176424b849b095a 0x174c4b086711af6) (w 0x255c345895b0ada 0x228434889590d2a 0x321a49cc95f0a7e 0x321e35d84b7183e)) (q (w 0x23a421281c10945 0x15bc25b8c1f0a3a 0x208c3ea845f18b2 0x25244a98c870476) (w 0x218c5b98cdb0fd6 0x7063698ce90da6 0x1b4c0e0886b19d1 0x117e25b85708383)))) (q (q (q (w 0x2e943828cf50809 0x251c1e5894507d6 0x1c8c33687eb8da6 0x1f245878a630e3e) (w 0x177c40e8815102e 0x1b4c34a86910382 0x72c08185208383 0x23a4699886d0efe)) (q (w 0x8ec62e84b7183e 0x1f443ea88331046 0x176424b849b094a 0x149c348894912a6) (w 0x24e436981c10d2a 0x14ec293868b12b6 0x14fc4508b670a6e 0x49c12941c192be))) (q (q (w 0x1a4455c89588bb3 0x18d46348d729273 0x255c60f88e91272 0x80418149398d2a) (w 0x199c4748273054a 0x12246b686b30d5a 0x15242ea8d5703a6 0x255449c855314d6)) (q (w 0x12dc35b856d0ba6 0x19c44098ad91ade 0x25640e0868b12b6 0x255a49cc9610d22) (w 0x148262ec69519be 0x17546b688e9039e 0x321e4b0856d18ba 0x321c6058bcf0ad5))))) (q (q (q (q (w 0x12dc49c88a1190a 0x174c4098ad91ade 0x258433881c10d6e 0x1a444ac868b12b6) (w 0x175249cc69512ae 0x17740e986ad0c6a 0x258449c86710ba6 0x255c345895b0ada)) (q (w 0x253434889590d2a 0x35022eac1c1191a 0x1c1c25d82650f0e 0x2b64531856f0e06) (w 0x15ba49cc86310d2 0x20cc6ae87d10976 0x24e438f8d330cda 0x1a5424b84a7094a))) (q (q (w 0x34ca49cc6d30d22 0x20bc41b8631081e 0xa8413283350e96 0x1c7c39187030e0e) (w 0x205440b8b0f14c6 0x1b4c49c88378bb6 0x242c4a489530baa 0x1a54345895b12be)) (q (w 0x23120e0c1c10d22 0x16342c789611abe 0x1a2c4ad81c10b0e 0x10c430f41c18d6e) (w 0x24e62fa8d768bab 0x257409c8c8798d6 0x1ab267ac69112b2 0x24e44ab4d4188a2)))) (q (q (q (w 0x15b44b0869519da 0x2d9c348895918ca 0x55a676c1c112ba 0xc6c365885506a2) (w 0x189c1478c830052 0x10dc09282a50c6e 0x13645a786b30d5a 0x33941d6846b083a)) (q (w 0x2c8c2fa89390cc2 0x33b438d869512ae 0x15b4348895919ea 0x7044ae8b670a4e) (w 0x31944af853f1142 0x3576202894699db 0x2a6a6afc2dd0809 0xa405e4a9b886e))) (q (q (w 0x74c313887b005e 0x176c2ee8437095a 0x11ac2468815169e 0x17d46408661164a) (w 0x1364211869512ae 0x33d44aa83ad0996 0x256c0e0895d19da 0x256c4ae8c870d16)) (q (w 0x320659b81c10d16 0x31ac643c5f5198d 0x255433881390832 0x1a2c4ad81c112ba) (w 0x32044a68b0d096e 0x339267acb3719da 0x15b41d684171ac2 0x2cdc58684b712ba))))))))) (q (q (q (q (q (q (q (q (w 0x704640894d19ea 0x17d43304b0d99da 0x33b626586c89903 0x33b267ac93912b1) (w 0x17d469b4ced8dce 0x255c6b1869112b2 0x1a2c4ad895d0ada 0x2c342c689610382)) (q (w 0x49c29141c18d2a 0x35862188624961b 0x1cba6b1c6e90d95 0x8a261ec95f187a) (w 0x101419683d10712 0xc044a38c830806 0xf46485895305ba 0x143428880d3098d))) (q (q (w 0x23a40be81d09adb 0x18d453441c38386 0xfec4a34d6f8272 0x74c04081c287f7) (w 0x5f42c041c38206 0x18dc6a08a689ae7 0x1b9c2338c830846 0x2c8c64082a7069e)) (q (w 0x255433887350e5e 0x35f623685809af7 0x136c5a78d7f830a 0x35bc20c8435198e) (w 0x35ec2fa89550272 0x35b26c0c69112b2 0x2f5624c84a717aa 0x255421184cf0759)))) (q (q (q (w 0x136c21a8b4e9b07 0x106431a8cc714d2 0x320403684671b06 0x167c4628d811646) (w 0x25542fa8d7b12c2 0x361634889590b0e 0x1acc43d82ff07a1 0x17821e8c4ad0bae)) (q (w 0x203c2d283d118e6 0x25244a987d10faa 0x18a415586ae87a3 0xe413a87891906) (w 0x1444081815302aa 0x74c64288a1084e 0x15fa01cc4a70bc2 0x1e2663488e902fa))) (q (q (w 0x11fc4628c738bc2 0x2b3401c83d10b3a 0x216442d87c91602 0x141c27d885d10a2) (w 0x355c61e834f0a02 0x258433887350e5e 0x2d9c4a6858712be 0x35ac3834039929e)) (q (w 0xd5c18943d18e06 0xb744a383cb080a 0x325c18948598662 0x15fa64bc33106ae) (w 0x12fc64b89471a1a 0x175c2868511096e 0x1e2264bc5870932 0x1e2635d85e1096e))))) (q (q (q (q (w 0x2b3435e8721192e 0x1f245808b73161e 0x2174428885310b6 0x208c3d1823b07a2) (w 0x254c3c387d51052 0x166c34e85871292 0x19b42cf88c50da6 0x19642c14c978d22)) (q (w 0xf2c4a28d01030e 0x2c3c5318721128e 0x31cc3368815102e 0x253428684b716ce) (w 0xfec3834c7396ce 0x205c42887210bc2 0x1fec3fe8b01161e 0x10f4253842718e6))) (q (q (w 0x25342c3866d192e 0x257c4ae86d316ce 0x361401c859f118a 0x255c3488959129e) (w 0x1af21fdc1c10d2a 0x1f245b9840310b2 0x8ec4a3885d10a2 0x12fc41187a30e06)) (q (w 0x14443ea862905ba 0x175c35686b30a1a 0x25244a98499094e 0x175e369859b0d22) (w 0x70e28881c30945 0x216c5b98acd0f11 0x208c1e8823b10a2 0x254c3c387d51052)))) (q (q (q (w 0x1b4c348869d1292 0x1fac4af4789918a 0x18a435782dd19ae 0x205c3e48a630e06) (w 0x1b4c5b385e1103a 0x356c3f347a392be 0x1e8c2bd845d0386 0x1e24213850d096e)) (q (w 0x2d9c4a685870bae 0x257c4ae86d30b36 0x361401c859f118a 0x255c3488959129e) (w 0x70e1fd81c10d2a 0x175e3c3882907a1 0x70c58088511ab1 0x257401c86d307f6))) (q (q (w 0x255c5b3895f1b0a 0x253c34889590d2a 0x35ec6ab40398382 0x13942cb89610ce2) (w 0x255c34889590072 0x161c0e0894f0d2a 0x1f4440785a48073 0xe601c8c648387)) (q (w 0x1af435d80d90985 0x175c4288b7301b3 0xfee58987f10da6 0x169626a89390759) (w 0x1f541fd88230475 0x119c5358d2487f7 0x25542bd857f08da 0x19cc23386608f13)))))) (q (q (q (q (q (w 0x1aec21185f10f47 0x22843c484b70992 0x2dcc56685e1190a 0x1f9e4aa885110b6) (w 0x2d3c21b8beb0c49 0x15ec2bf846d0302 0xa3c15286b08fd7 0x199c2c08069030e)) (q (w 0x1324211867308ce 0x1f9c38186290fd6 0x23141fd843d094e 0x25542cf859b0da6) (w 0x142c2c3894912a6 0x1a444ac85a512ba 0x1a544ab868b12b6 0x14046a343fb929e))) (q (q (w 0x1f9e3388bb91aae 0x1f9c4b0859707f5 0x255c4ad89590b4a 0x257c34a868b0d22) (w 0xe42c381c1129e 0x135c0c28b4e87f7 0x2f242cc57b0b02 0x10c46094c73891a)) (q (w 0x119c2368423169e 0x2a6c42c4c9792aa 0x1e246a384d7192e 0x1a54348895712b2) (w 0x161c4a7859f118a 0x216629f88a10a4e 0x1a444ad87e712b1 0x21644b08c978d16)))) (q (q (q (w 0x253c01c85870d6e 0x21664af83fb0382 0x257266bc4d51a89 0xfec2938cd710b2) (w 0x7044a785870072 0x214c5878d328073 0x1b4c3e885d71066 0xf443e7883287f7)) (q (w 0x2c3c42887cf9a66 0x12e428687fb1602 0x126425384a507f6 0x20dc36986910d2a) (w 0xfee34886950da6 0x1acc43d86371999 0x2b342ed84ad1572 0x30f46ab86f310b6))) (q (q (w 0xfec4b086711772 0x1a54348895712b2 0x257c485894912a6 0x1a2c4a686b712b6) (w 0x18d455c44b98072 0x258442ccb09106f 0x1a441fd895712b2 0x25244a989550d2a)) (q (w 0x7044a7895f1216 0xe4345895b129a 0x2c0c5ea43fb8972 0x129425386950bae) (w 0x9943a5882e8973 0x1c1c1e882a1066a 0x214438f87230e06 0x14343fd8b01161e))))) (q (q (q (q (w 0x12e42728c87096e 0x12e625384990d2a 0x1b41dd82ff051d 0x175e5918c810d66) (w 0x1c9446281db1929 0xe42eb866d1b02 0x1a444ac8d7b12c2 0x7044a7869512ae)) (q (w 0x1ff458788170bba 0x1b643658bd50ff6 0x12b443d84b90da2 0x25244a98955094a) (w 0x17d44a6895f1216 0x1a444ac8d7b12c2 0x257401c868b12b6 0x253c34a895707f6))) (q (q (w 0x10f46a144b98382 0x3404150833504ca 0x1c7c39187030e0e 0x255c4af890b12a6) (w 0x32042338d828baf 0x2c0e5348d6f0c6a 0x14342eb84b71a21 0x205c5808b0f14c6)) (q (w 0x25842ed8813102a 0x17d44a68d7b0972 0x1a444ac8b03084a 0xfec4ae869512ae) (w 0x253c01c868b12b6 0x2f443d44b98382 0x12b40e9805f00ca 0x10d42ed85dd169e)))) (q (q (q (w 0x1ff409c881708a6 0x15dc2868c810cd6 0x10942fa84b709b6 0xeb43388d4080bf) (w 0x12e45b2805f190e 0x255c4ac85f51606 0x25344aa86950d22 0x257401c868b12b6)) (q (w 0x17e0e0894f07f6 0x205c5878a630f9d 0x2e92032c6d3102a 0x4e63838c69126a) (w 0x4e44298b0f19d1 0x129c25280650bba 0x104c06c40658da6 0x1e44419823b1a66))) (q (q (w 0x8a43a187830fb2 0x1c1c1508265066a 0x298c391871f0e06 0x205440b8b73161e) (w 0x1b4c03285db1026 0x2574285890b12a6 0x255c34889590b4a 0x1964a7895b0d2a)) (q (w 0x1944b08859192d 0x1a444ab89590b4a 0x253c4af89550d2a 0x6142e8406592b6) (w 0x10c428e413997ca 0xe4345806484cb 0x177202fc1c100be 0xeb2032c401159e))))))) (q (q (q (q (q (q (w 0xfee4aa8c870832 0x25141e6830f1759 0x5740c28191118a 0x49c23689430b0a) (w 0x33442908ca1169e 0x1b4c29f88a10a4e 0x34cc56580d88827 0x208c41a87f10476)) (q (w 0x116a25cc7d51626 0x18940938253008a 0x10c431a8c130a46 0x132425c84770846) (w 0x254c4aa864b0826 0x14bc29d85271292 0x14fc450894f0a6e 0x2cdc30686d30d3a))) (q (q (w 0x20d4699404592ba 0x11463544138faa 0x105c20c8138808b 0x2cdc26a83ad08da) (w 0x335c6688ca1169e 0x174c38d804509aa 0x253c5b385270072 0xe64af805f0382)) (q (w 0x148c31282690bb1 0x10c431a86b31826 0x25543f38b090b66 0xa9c14740458ce2) (w 0x4e62bf87350772 0x2c246a087f90a3d 0x355a09cc9550272 0x11b409c84c90aee)))) (q (q (q (w 0x17e4330866308ce 0x149c59b8671008a 0x17c29f88a116ce 0x25840e0894f12be) (w 0x10c463540458072 0x135466b851d1612 0x255401c8961008a 0x7044a78b670a4e)) (q (w 0x6145f2403980be 0xe601c8c64808b 0x74202fc04104f5 0x21ec08f817d013a) (w 0x7cc0fd88a1118a 0x251c47481d3190a 0x189c22886208273 0x9ee64e85dc8383))) (q (q (w 0x33921dcc3c91ac9 0x12e62fa8c810912 0x147228fc4370a45 0x1ea40e345a59a82) (w 0x176622a8ab88baf 0x1cc22d2c6710b4a 0x13823e7cce50d86 0x33043ecc58101d2)) (q (w 0x1f9e20e85a908ce 0x149c2af8aef1141 0x257c63287f98bca 0x216601c89510ab2) (w 0x251c47481d90805 0x45c649487b87e6 0x8ec02a88230e8e 0x1af41d383a9097e))))) (q (q (q (q (w 0x21ec4a1830f0d7e 0x256c31a86b505ba 0x2dcc34a868b12ae 0x218c3e487ad0ea2) (w 0x23141e6872310da 0x242c4a485870b5a 0x25444af86d3129a 0x34844a341178072)) (q (w 0x74c293855f1142 0x25344af85eb0bca 0x12fe25b803912a2 0x106437a811710b2) (w 0xe44a887e70ab2 0x45e325896112ba 0x255417385271015 0x253c4af894912a6))) (q (q (w 0x156601c89510aae 0x202e0ff88c311d1 0x25344a784bd0bd6 0x23144af803912a2) (w 0x12f44b086d3178a 0x21664af894d129e 0x22844748a811a45 0x346c293855f02ea)) (q (w 0x253c25e86d30bda 0x21642c385bf1262 0x12f45e288c51016 0xe44a88117129e) (w 0x25844ae86d3129a 0x45e4a28b3712be 0x17942278b0318d5 0x216601c8951107a)))) (q (q (q (w 0x15fc366815d15e9 0x2cdc42c8c649187 0x1c94569887a90b3 0x2d6c129866d05ba) (w 0x7046a084350d6a 0xf342fa8b030c6a 0x161c59b883d18d6 0x45c42c85ad118a)) (q (w 0x25144b0803912a2 0x35bc635485998ca 0x179422784550d5a 0x202c2f6487b907a) (w 0x18d453484b7089e 0x20f44a6895f07f6 0x105c43d85cf18d6 0x20f420c885907f7))) (q (q (w 0x2cdc08b803912a2 0x11c400584de822f 0x45e08b8c6490b3 0x25744a687e70ab1) (w 0x2cdc01c89510aae 0x257c25f87f88ab3 0x105c4ae803912a2 0x1c1c64588a0897f)) (q (w 0x2a2a3fcc5270abe 0x1fe42f681d307d6 0x21b443487c914c6 0x18d4356866d0e3e) (w 0x161c2d688c518d6 0x1b4c01c8951097e 0x106437a895f12ba 0x12fe08b89610ab2)))))) (q (q (q (q (q (w 0x157c4a38d351141 0x17ac2f281d30a4e 0x12f401c895112be 0x22845408cd48ff3) (w 0x202c2f685270abe 0x253c25e87f90b9e 0x2574369894d097e 0xe44a8841712be)) (q (w 0x45c2ac84190dea 0x2d6c12944bf92c2 0x2c0c0e084350ab3 0x20f41f58c6b0bea) (w 0x45c59b803912a2 0x10641fd4117897e 0xe44a884bf107a 0x332208bcb37022e))) (q (q (w 0x31921fdc8c51686 0xa9403d4117822e 0x198441081a10172 0x160424a86670d66) (w 0x179203dc4670ce6 0x25542f5807b17e2 0xe44a8811718ca 0x51c2f6407b966e)) (q (w 0x18d4218852308b6 0x1a2c450895712b6 0x21b43e483fb0d2a 0x16b45f88b430e46) (w 0x1ec2c385a91262 0xe44a8811712aa 0x25844ae86d3128e 0x19cc67e407b92be)))) (q (q (q (w 0x2284348838b12b2 0x74c2938bf10a9e 0x45c4aa85eb0bca 0x31944af803912a2) (w 0x152c2f64147928e 0xb9a097c12f0343 0x45c09785e318ba 0x1ec0a3803912a2)) (q (w 0x1a4467a895680f7 0x18d45f1412f8d2a 0x40c6a64147882e 0x1ec097883c85cf) (w 0x319401c8951022e 0x45e25b86be80f7 0x4be5878a631af1 0x355a1fdc5d90bd9))) (q (q (w 0x107403d84bf8cfa 0xe44a8855718ca 0x3a423985808bc7 0x11ce61a84e10016) (w 0x1ec2f285d9166d 0x178c632803912a2 0x339431a85f88bc7 0x319437ac6711572)) (q (w 0x16f42d5869112b2 0x1ec4aa85e315ce 0x25622f1c03912a2 0x1a543488957106e) (w 0x25442f1883d0ff3 0xe6632807b0072 0x1ee34587f912b5 0x167c32c8d731189))))) (q (q (q (q (w 0x18cc6538cb10d5a 0x156c27d8cb48bc7 0x15fc2c084670846 0x251c64a85e28ff3) (w 0x142c34a895711d2 0x42c39e45e38072 0x303445087bf061e 0xfcc2b184031286)) (q (w 0x25545ff8947192a 0x10644ae896111d2 0xe431e86b505ba 0x23a465f89610bc6) (w 0x2ffa2f1cc6512a2 0x345c3fc85630832 0x18cc64281391142 0xe44aa869512ae))) (q (q (w 0x25442f18c6511d2 0x251c64a8ca68bc7 0x1fe6632803918d6 0x16c4211856317fd) (w 0x7cc45088c50b6a 0x25543198947190a 0x16d42d884229017 0xe44058c6a9043)) (q (w 0x25842c387f91017 0x242e31c8bfe90f7 0x1984335848f1a5d 0x178c43d8c649263) (w 0x154421145e392a2 0x16045ff846710f7 0x25543f5817d0992 0x167c65347eb8c66)))) (q (q (q (w 0x1fae4b087eb118a 0x24d63c187930501 0x251c64a87eb18d5 0x1fae01c896111d2) (w 0x31924a2c12d0a3d 0x11445ff47eb8fd6 0x148c233846d18aa 0x48c3c485811a8e)) (q (w 0x4e44508d170aaa 0x1fac4748955190a 0x1fe44b041398072 0x178c4a681390b0e) (w 0x202c632478992a2 0x178c4a681390f12 0x19c41df413992a2 0x1e2601c8c650bc7))) (q (q (w 0x253c09c87eb98d6 0x1fe640c85de8273 0x1cba405c03704a5 0x202c30f48198cfa) (w 0x1544291480b8c42 0x4e459b49538862 0x13446078bfe8273 0x188401b8b4f09ae)) (q (w 0x2ffa4afc9550c3e 0x2a2e3198cb509f6 0x257c569c6590d59 0x18cc2bf858108da) (w 0x1c5c1b5880a92bf 0x108a1b5c621194a 0x14542a3857b08ce 0xdc1b58c0f089e)))))))) (q (q (q (q (q (q (q (w 0x15ea577c61f0c42 0x18cc5778a8b15a6 0x19cc3564a8b92aa 0x13dc43d84e09607) (w 0x2c0c569857b01d2 0x18cc4af8aef1516 0x1a54345895712b6 0x108a43dc03912aa)) (q (w 0x151c211495f8c7a 0x21ec4a745478aa2 0x19ec034828e90f7 0x1752545c6610cd6) (w 0x4c428f45d58c72 0x187c2278cb095a7 0x158c2ad842295df 0x126424d8b348ab7))) (q (q (w 0x151c450894d0212 0x20845ff85630a4e 0x251c6538b430b62 0x2554356848f18d2) (w 0x18cc2c38961037e 0x14145ff4b358072 0x2d3e3198cb51687 0x1c4c16e83771ab9)) (q (w 0x1c7c21186d116c2 0x161c4aa866d091e 0x2c3c3568c6909fe 0x176c40e88150f92) (w 0x18cc59a8b4f0a4e 0xe42c3896112aa 0x106431e8bfe966b 0x2e965fe886496cf)))) (q (q (q (w 0x100259acb3518d5 0x2eb61e587231aa2 0x21ec4a88b3518c9 0x15ea09cc94f0272) (w 0x2db439a47d98fb2 0x19dc211487b8cf2 0x4e63f58138966b 0x15fa5eac3cb0801)) (q (w 0xf2c2014c0d8302 0x1bbc1c88712987b 0x4e609c8b3698bb 0x1cca630c46718c1) (w 0x32163778c6987b6 0x322e0f081091885 0x31aa649c5e50271 0x169c2d485571216))) (q (q (w 0xe409c894f1926 0x16ac2f2455792aa 0x253c09c85571217 0x15343f38b368aaf) (w 0x253c09c855717ee 0x1ad209cc03912aa 0x19d4641855784de 0x2ffc38b86f10d5a)) (q (w 0x255c4ad8633196a 0xe44aa86950d16 0x2ffe1a786fa929f 0x19e4641c3e50e69) (w 0x1e263c4894e9927 0x1c5a1cac3950e2d 0x19c431f86af04de 0x32563148ab8929f))))) (q (q (q (q (w 0xc0a3c4c78918d5 0x1a2c5994c97854a 0x12246314b338d2a 0x32fe5998038993b) (w 0x25623c4c789166d 0x256c31986911606 0x25344aa85470d16 0x4e42c68527191a)) (q (w 0x4e63c4803912ba 0x25824adc3cb15d1 0x254459b81390fd6 0x2c0c632413998d6) (w 0xe409c895517ee 0x4e659b8cbf0f12 0x113c57785150759 0x202a1d6ca690bea))) (q (q (w 0x136c3674789994a 0x25465848cb88fd7 0x71a4aac3cb194d 0x122c2bd4961820e) (w 0x16cc65c4c65891e 0x13546328546997f 0x33362c387249993 0x2cdc59983ad18d5)) (q (w 0x1b321d6c1390072 0x32fa59bc6e50636 0x1c7a635c5471992 0x2f462c6886317a2) (w 0x25641b5c5f506d5 0x1a543488b3312ae 0xe601c8139075a 0x1cc209cc0770175)))) (q (q (q (w 0x19f465c43ad8cfe 0x32f436549578846 0x17d42ea49598d92 0x32f61e68d1c9667) (w 0x10ba65fc6730845 0x1d245c687dd081e 0x15c40108057019e 0x15e287850d0ade)) (q (w 0x29fa207c2a9051d 0x1e043cd47dd84b2 0x13ec211479b85e6 0x33461a383e69993) (w 0x1aec36083330dbd 0x335e17f86b299ab 0x33a65848d270845 0x10ba67ac8210b01))) (q (q (w 0x10be287850d0042 0x340621186771aad 0x2f4202bc4bd00ad 0x4bc40b4bd199fe) (w 0x34362ee812f902a 0x18425e8c85117a1 0x1b4c5e88b0116e6 0x1a9c2024611897a)) (q (w 0x29b42ee4d118e12 0x1f6e3c387da9a2f 0x1d2a68dc4190b91 0xd7a68ec2eb05de) (w 0x4540e54d218d72 0x2a961978aa49a47 0x1b6a692c02f04a5 0x2fb2693c7d51096)))))) (q (q (q (q (q (w 0x13bc6934d2f8912 0x1b8c3644d35867a 0x34d438f4d458996 0x122c3564d358e4a) (w 0x353626c85209a8f 0x108a1b5c63306d5 0x354633885d91816 0x1c4a52fca5f1039)) (q (w 0xaac3984d598aae 0xe9a6adc67f0d66 0x35761e587250c9e 0x30f2323c48b0c8d) (w 0xd041924d6585ba 0x351e6a38be29ad7 0x2ff2323c64717dd 0x14bc2f04bfd8912))) (q (q (w 0xf2c1878bc29adf 0x303626d8c0c9787 0x17826b9c4f709c5 0x1ffc4224ccb9996) (w 0x12fe20e84be9af3 0x35ee31d839b0e2d 0x94a6c0cb5b0c41 0x2bd43664d8384d2)) (q (w 0x361e25e850e9b0b 0x14326c4c17903a1 0x1b4c61d4d8b897a 0x363e2128d8a9b1b) (w 0x364608484bd18e9 0x34026c9cadd0755 0xe44a54d0195ce 0x365637787148073)))) (q (q (q (w 0x2b9a6cbc1071851 0x36662f685eb0aba 0x1cc26cdc107186d 0x123c3564d9d8dd2) (w 0x140437d4d9f8846 0x123403e4da18e26 0x36960b585709b47 0x86a543c5f5150d)) (q (w 0x1c926d3c03301ca 0x25e2350c5df0d42 0x1a244ba4da98d16 0x25dc34889689b57) (w 0x36be34c89689b5b 0x256a6d8c3cb12c5 0x297c2f0495b8b1a 0x120c27883369b67))) (q (q (w 0x67c0ce825f053a 0x36d60bc8910866f 0x250a6dbc54f0a45 0x36ee4b48db98d32) (w 0x2ba264fc59f193d 0x25f26dec3d50b3e 0x48c4514dbf8716 0x16345688c3c9b83)) (q (w 0x2c2c29f8dc09b87 0x19aa6e0c5d312fa 0x1a2c4b44dc58bea 0x37261e687249b8f) (w 0x25a46e5c69512e9 0x36d60bd8db49b9b 0x2592647cc8f1879 0x25da6e7c8c703de))))) (q (q (q (q (w 0x5c43a44dd18d22 0xf3c2004dd382da 0xce43914dd5870e 0x1d0a19cc3cf0802) (w 0x30f26ebc2df05c2 0x1d1a6ecc3cb173e 0x108a0b7c16f02e6 0x17942ddc5bf0b76)) (q (w 0xee62c783b89bb7 0xe161e283850801 0x377616f82e10451 0x377e4bb868f12e9) (w 0x25cc007800d1221 0x164c2c887da9bc3 0x2b645808057085e 0xb445b04057897a))) (q (q (w 0x1a544ba844f0c4a 0x1a2c4bc86991286 0xb44312459188aa 0xbc1698d828fb7) (w 0x16462c8896885a7 0x3436369858d1a19 0x2ee26c1c0091bc1 0x18cc38685f91a12)) (q (w 0x378655c86711aa2 0x198c6f1c2cf1285 0x18cc4ba85f90d2e 0x25a26f2c6ad0d66) (w 0x25bc4b5858d191a 0x37943398bf70a8e 0x149c4b98de112fe 0x15a6f0c97b1b5a)))) (q (q (q (w 0x2f442c68611191a 0x7e44b240578da6 0x25ac53588a30c23 0x298c381844500ae) (w 0x4bc38f85db10d2 0x259c4b9858d1a1a 0x1b4c2938971121e 0x15bc24e896880af)) (q (w 0x218c5808ad91b16 0x25a2097c4bd0e3e 0x23ac6c88bd18112 0x231c10581ff10fa) (w 0x25ac0e9812f0b2a 0x31145f885eb1146 0x13fc369805712de 0x19cc338842312fe))) (q (q (w 0x164429389730cda 0x15e4bd8dad0c96 0x25bc4638bf511d5 0x161c2c6859502e6) (w 0x11743a3856f0aea 0x8ec06886611046 0x1aec35f80210be2 0x259c25e8d8b0a1e)) (q (w 0x2592010c64b121e 0x153c0e988a3125a 0x161c2c6896f0bd6 0xec07b813e825f) (w 0x1e0c0818cbd071a 0xcc429284130626 0x1af425b84c10976 0x1e7c3af823b0d76))))))) (q (q (q (q (q (w 0x34cc41888330f22 0x2fc42a784771146 0x25c4487896712e6 0x1c8c38f82a10a4e) (w 0xf2c4b2403b8da6 0x1af426083310626 0x1e443cf823b0d76 0x176c2408d331062)) (q (w 0x1c7c391803b12de 0x2b34010896b025e 0x2c0456c8b73161e 0x216c3e4876b0ea2) (w 0x1c0c42e885110a6 0x36b432585270da6 0x1ab4314897b0d3a 0x2fbc30686b305ba))) (q (q (w 0x25cc6f0897d00ae 0x1a646f140218b22 0x12fc244866712d2 0x1acc010897f1aa2) (w 0x25cc6f0897d00ae 0x78c61e40219b5a 0xfd41f688eb12c6 0xbf44b2887d0077)) (q (w 0x1a644a186b305ba 0xfb46d8896480af 0x2c3c02b866d0e42 0x1c0c42e88530f92) (w 0x1a644a185270da6 0x2c2425f40578c52 0x1f6c35a412f9aa2 0x4fa1c6c633027f)))) (q (q (q (w 0x25f4097897f00ae 0x1a644ba8943071a 0x844b689690d2a 0x36b42c8897312f6) (w 0x140427b86c88043 0x25a41668db8825f 0x108c33986b31646 0x37342fa8627025e)) (q (w 0x36b42c889730042 0x4fe6e389788043 0xf2c5d440218042 0x104e2c68c8c871b) (w 0x4ba3afc6d319fd 0x308452e48318bea 0xd043994833897a 0x30860fd8964925b))) (q (q (w 0x25f44518ca312c9 0x328e2a68bee991b 0x199c65ec2cf0d65 0x1c945fd840299ff) (w 0x3436327872097f7 0x5425f3c4ff17cd 0x3a42bd4d33868e 0xf8c3994db18b02)) (q (w 0x37865818bf69b8f 0x25d46f1c673077d 0x25dc34589790d2a 0x322a6f2c9690d22) (w 0xfd443e88eb095a 0x228c4b586b505fa 0x25bc6f2855b0a8e 0x149c4b986331bc2))))) (q (q (q (q (w 0x1a444bb8021084a 0x1a2c4bc869512ea 0x322e4b486991286 0x178440e87c90075) (w 0x259443e84ad03f6 0x1ad401dc2dd05fa 0x25dc2938ab912fe 0x250c34589790d22)) (q (w 0x18826f2c9690d32 0x15c4bd4de7848e 0x25f434a8975185a 0x25fc6f284f71916) (w 0x108c27f85011772 0x1a2c4bc89730b22 0x15e4b4869112ee 0x1aca280c3cb1b19))) (q (q (w 0x1a2c4bc8de58ce6 0x198a6f4c69112ee 0x25fc55c8617059e 0x1a544ba8de90076) (w 0x25e433986991286 0x8434889770d16 0xee293896900ae 0x841678d690cc5)) (q (w 0x1a544ba869112ee 0x1a644a1868b12f2 0x1a2c4bc86b312d2 0xe2c280402192d2) (w 0x23ac4b2896303be 0x228c4bd83f507da 0x108c622897f1062 0x25bc01086730ce2)))) (q (q (w 0x250c645897d0076 0x1a644bb897512f2 0x25a434886950d16 0x8629389730b22) (w 0x32da01dc66d0d65 0x2b6c2b7405789ee 0x25cc6c145918bba 0x322e67c8c449287)) (w 0x32de172862b19f5 0x31413c84590049 0x1ad3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,14564114486),(18,60452784991338113027678348),(28,1425454),(29,16174678125),(34,8966104026352293486731),(43,981904030141407383),(47,70124486732194071539032209),(50,29319845722916825407619104),(61,1139521218320916526),(108,916177787583101432530488442964),(139,1666447868389384242),(151,133605831155925),(156,53199119357155448965939336),(159,16107618358),(163,1135039612953878729),(183,122407096840658888262115334),(202,981886983952629915),(203,3383607),(208,123709488177312),(224,127008761258150),(225,2515266406971510306941989988876316),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(276,14905419600110310195234),(277,95117554827398),(278,99515601338502),(285,194620672491619),(290,10847144907794660253702),(297,819750800968704134),(298,1035927981128999046),(306,1040450275608510665),(307,127243279689435022388150280),(317,29319845722928921511723030),(320,10994736874783114616842),(324,8670739917045080899614),(327,837765199746654346),(361,100067437764751),(371,118761684885527),(393,11289668611578937106450),(394,11289920813158069854226),(395,11289920815357093109778),(402,837769598330101906),(403,1089973376620331187),(404,1089973376486105234),(405,1089973376620322962),(411,212523165492200682788326650029407069528578917757329434),(412,114859759342597481028821024),(434,1099011914909294775),(437,75264598474127207284015278),(450,11806208973589042167833),(454,114852565094406981989965883),(458,1121523865061089449),(470,1139544862318100653),(476,29319808829428677921341469),(479,136905372827879),(488,931039717331005828323848421448),(509,9335137998014946812064),(519,1067455377946534026),(521,37783175050993312446734415),(522,14794739153262386675778),(535,846849518089030855946956030024),(550,124523196739434889154707464),(559,1558361475721682970),(561,2028466290842674116885172300431366),(562,12175328513094859710474),(569,73148646153823890047664332),(604,8966180598543021744346),(607,9335169527061703000269),(609,12470404365078758055954),(610,2312442308819152052944432278290450),(611,12470512453668838203410),(640,309521584070535900715809177632),(652,73752592532275843088703636),(655,1040450275608019079),(661,122408203798455938494070850),(675,1121521666105204940),(683,132506721919145),(684,1085467577432727686),(685,1121521666105114777),(712,29319845736440270149992480),(722,9335137998014275797193),(733,1026944424931295389),(741,1135030266232520860),(742,12987016787981636993041),(746,1121523315976626377),(747,29319845686869884500394006),(748,1139543212648243401),(753,1139547611097555175),(761,16242262243),(763,15705358563),(764,16242229475),(765,136355885326525),(776,819708462119526425),(791,13282196226605860044872),(792,13282160193960348811304),(801,1121530462063894697),(802,1080992019110232232),(803,623996742093032377857938645192),(804,1117024664621220008),(823,13429734148749316948012),(833,9298244509318241878237),(834,1135039063399170220),(845,14905473672996545216558),(848,940940819941210074808477777952),(874,13872496542212319518776),(877,13724918087124272185396),(878,2515308503280075497729613917339700),(879,13724936103172250435636),(890,76473487400253688167104713),(891,1135043461982863540),(892,1117027414004367540),(893,1135041812513849524),(894,1135043461982617780),(925,14351864145614343323654),(926,1860017436120989718),(927,14499438098204019736582),(928,14647012050793696149510),(929,14315123789751604543522),(930,2312442300355490579888528234397714),(931,14942159955973048975366),(932,15089733908562725388294),(933,15089887040847405711394),(934,3449143),(935,3514655),(936,3547451),(937,61357597517900201402712124),(941,3481873),(943,13873000950870357991512),(947,3449113),(948,3514649),(949,3547417),(952,3416349),(953,3514653),(954,3383583),(958,1121530462063755417),(959,3547423),(960,14499591230488700059682),(961,14647165183078376472610),(962,14794739135668052885538),(963,14499591248083033849922),(964,75264192600716640590938286),(965,990912324880752787),(966,3186983),(968,3187043),(971,3350827),(972,3383599),(973,2271877479334687806636249575604240),(975,3186995),(977,1085496717980950733),(978,13651153631026661179442),(980,1292586425543950368),(982,3547447),(983,10551893412126692425745),(984,3416379),(988,1711498158918041660),(990,711649014735487006),(996,3547457),(997,3187015),(998,2028448957264014187361744988487686),(999,626471110829865676385589756092),(1000,14647165200672710262850),(1001,3285347),(1002,14942313105852063088706),(1003,15052993570294320398402),(1004,8929215044004330766538),(1005,1044962120431968431),(1006,16617053857906804222948496783695994914),(1007,3318105),(1008,1035908187906162790),(1010,3383631),(1011,8929282601297611768013),(1012,3481935),(1013,1094498968963268755),(1016,3187027),(1018,1089951383434608754),(1020,37782916796576829731733536),(1022,3449175),(1023,3514711),(1025,1080944184179867760),(1026,2842945),(1027,2842911),(1029,8560329705972183711912),(1032,702641815480746012),(1036,1139544862318362829),(1037,1116972981198831736),(1039,1053922586415644778),(1040,1026942225773822109),(1045,3579064710499651502097),(1048,1094503917571219669),(1049,284753715345052498618726211606),(1051,1139543212648358089),(1052,623993417178057513059625566343),(1053,4685796233235572398658551666794634),(1054,1094498417932353582),(1055,1860050425496748082),(1056,3416435),(1057,3449203),(1063,69823509818040105039192202),(1066,1135043461982617785),(1067,1292566082363998234),(1068,8043744303020015976651),(1071,11585118278274758623261),(1072,837771247530205330),(1074,1035946675981140168),(1075,8412526043962317013138),(1079,837771247731761298),(1084,11806208973589243494429),(1085,1139539913106604205),(1121,777500098112323837167787278395),(1139,132505983885488),(1157,139103322202328),(1158,1117027414004408500),(1160,819735405792378934),(1162,837749804301860922),(1164,80273610948672),(1166,80273610948686),(1168,963869287847886934),(1170,981864992377716826),(1172,1008886590141939808),(1174,1139544860908757171),(1176,9298240006267967611082),(1178,2150183021712667094620374800023562),(1180,8966203116541158547657),(1182,11326598117525976858630),(1184,1135006073687965820),(1185,819754099772031030),(1186,1040450275608092807),(1191,9335174030111171870889),(1192,76473745663678469782593736),(1193,1121523315238314134),(1194,616566985867709920896671506464),(1195,626472924476876542457211945160),(1196,9003105606939157643476),(1197,309514329630174497402702397472),(1199,9187564044325960188108),(1200,10551785325735635533849),(1317,1094495120471548102),(1318,16644964472),(1319,1884273),(1320,16108011694),(1321,2629919),(1322,1445673074652561430),(1323,11437373169657520209951),(1324,1292568831210160160),(1325,9150666047626010296409),(1326,10551947470165694996502),(1327,1589806406348177440),(1328,1292568830941724704),(1329,3449209),(1330,3088705),(1331,36574286156377732283760672),(1332,1094503917638443206),(1333,1026940026482163865),(1334,3088737),(1335,299615645461932312132019552281),(1336,36574286124865180886564896),(1337,12986944725439260139551),(1338,126454441320478),(1339,29319845686869884500393998),(1340,36573843362457421347078166),(1341,3383611),(1342,1139547611231617208),(1343,2028448957264014187371642338213922),(1344,36574286084332234618626073),(1345,126458199416918),(1346,8966176090544206127190),(1347,614091710584585833374241325254),(1348,136355549855864),(1349,71032730754029767500349595),(1350,9039999100585275711690),(1351,11806425149669892284448),(1352,8855419025868775497821),(1353,86441553801713007995387935),(1354,708131022280062442320593084447),(1355,8855139778499468304443),(1356,131956831895610),(1357,1040450275608043655),(1358,16108011627),(1359,10551947470165694996494),(1360,1008885485730537503),(1361,1094477525801844870),(1362,282280554205729115229634494482),(1363,11437526296992653131814),(1364,11806479192865622130736),(1365,76473708761179824573751496),(1366,10551974489564368805902),(1367,851278747542053002),(1368,139104596893867),(1369,2629947),(1370,309514328670813196232205615135),(1371,995363693812990016),(1372,139104396075240),(1373,2028478672963555933725056765018140),(1374,1044962122311065775),(1375,1121523864993988761),(1376,1139547611231568050),(1377,19647258394216945615552526),(1378,123708548317337),(1379,1121530463808848073),(1380,5940563246797531381790),(1381,3121523),(1382,3514721),(1383,2892097),(1384,1445708812874547232),(1385,1040450275608289415),(1386,309521584070549411513952895005),(1387,707150362641645626),(1388,3383643),(1389,2892123),(1390,2842939),(1391,2580767),(1392,3121499),(1393,1134987379708313724),(1394,1139536065151107225),(1395,1139536065151606984),(1396,29319845722916825407553568),(1397,139103590367388),(1398,36574286156372784414244886),(1399,1044962122311344342),(1400,2629943),(1401,1445686270402805782),(1402,1414228693312036890),(1403,2810167),(1404,1292563883072208918),(1405,16980418780),(1406,2810143),(1407,26599578080272879938953242),(1408,3383639),(1409,132506923630797),(1410,2547999),(1411,1117010367546572857),(1412,1139536064883155144),(1413,9150593984536427307062),(1414,972895730301067417),(1415,3416445),(1416,1117015865104793657),(1417,14315123807345938333762),(1418,16980418748),(1419,16107421726),(1420,1621353595046060072),(1421,925760),(1422,1966144),(1423,1585386372356341792),(1424,1139547611231699122),(1425,1094504467595583658),(1426,3416411),(1427,2842967),(1428,12765664863547799822362),(1429,1139547611231748312),(1430,9187528005075795230806),(1431,139104395829424),(1432,1085494517078286505),(1433,9187573052624927908041),(1434,9335119983616638746824),(1435,1121529911972421813),(1436,11806353092076122865689),(1437,131957100101662),(1438,15436333086),(1439,15704768542),(1440,1134992872366907451),(1441,623997044472097264001439473880),(1442,9298212941231439749181),(1443,524335),(1444,1425472),(1445,19647110820264355939139598),(1446,136904835317790),(1447,623997044361412295409798979800),(1448,15435685952),(1449,1884224),(1450,15436791894),(1451,16309330130),(1452,118211795427475),(1453,16174620839),(1454,8486340030308973068315),(1455,16711983288),(1456,132505715417264),(1457,16108044462),(1458,133605831188693),(1459,76171514204273961640591561),(1460,128657894260832),(1461,8892371093802672767112),(1462,129206173802669),(1463,94905289007684416478355482),(1464,3039547),(1465,3383667),(1466,3039553),(1467,1445719259778662450),(1468,136351858475181),(1469,1715907196183052320),(1470,37783211921949166198521888),(1471,8412701704141611303112),(1472,3039543),(1473,7969898772231695442056),(1474,1135037413930401964),(1475,3121463),(1476,1855518784631537696),(1477,1445688469694595098),(1478,262466865186225991416331452422),(1479,2028404384168011861222355525255174),(1480,1693481561117065272),(1481,13872496542762679066649),(1482,9298275992726473170974),(1483,16175169585),(1484,1117021357562339383),(1485,67707926288481080732336224),(1486,1116976274834137143),(1487,1445688469694529562),(1488,19647258443769736394440730),(1489,9150422825756194070571),(1490,69521647338553068435898568),(1491,6863008486290155315225),(1492,14020088512500852293692),(1493,3121467),(1494,7708108006276379231926934898696224),(1495,129207784136843),(1496,11806461178466844147744),(1497,42885047607325),(1498,13872496541113814548536),(1499,1139543212648317098),(1500,1139544862318485724),(1501,711635265403674654),(1502,13651108582383788974135),(1503,133605831123122),(1504,1445686270402904086),(1505,309519768837001462063827255318),(1506,4612208486017445355549),(1507,139102986403957),(1508,139104060407989),(1509,11585073225236054728730),(1510,66195662330929307807113371),(1511,132506990731465),(1512,819684821075894287),(1513,1139545411738575036),(1514,11806479192865622130720),(1515,1134973634403524686),(1516,1693481561116835896),(1517,1080959577744744497),(1518,1116927895785627673),(1519,126458401448070),(1520,1035946125889290374),(1521,1135039612953886924),(1522,1094495120404332698),(1523,8412728729038447386824),(1524,702630265642000443),(1525,118211594215559),(1526,1026942225639637192),(1527,9150670557827942875336),(1528,1026944424662982860),(1529,851282596235452572),(1530,123709823377565),(1531,1121521666642092236),(1532,1026940026280837319),(1533,940931152814351823320633540640),(1534,1026942225236975816),(1535,1135041812513849533),(1536,1026944424931451080),(1537,1292583126337929242),(1538,833265998635532440),(1539,75264635363109006095352008),(1540,9298280542513307254996),(1541,139104060383445),(1542,1094495670428213395),(1543,119311374540934),(1544,1094495120471548054),(1545,8412683683694915035271),(1546,8296213655892576140887563882840074),(1547,1094498968963555482),(1548,1139544861244612796),(1549,136905573990569),(1550,118211594494102),(1551,972895731106177177),(1552,819708462119526417),(1553,1292586425544015904),(1554,120410617782426),(1555,10551929440923711389721),(1556,27808651491856696322809878),(1557,309504657042854804172140847118),(1558,1099011915513651410),(1559,1292566082363932698),(1560,1121520016703504534),(1561,1139544860908822701),(1562,1053963273782313164),(1563,16926990841650492131688462),(1564,11806479192865420607517),(1565,36574286084320138514333728),(1566,11806479192865622065184),(1567,109412682498185),(1568,136905372786864),(1569,29319698144468883111936022),(1570,1026944424662892697),(1571,16174678121),(1572,16174096433),(1573,13873036977466138624049),(1574,931027632500050764523907579929),(1575,29319698112917294823981078),(1576,1012672734756945604285477224482),(1577,10551803340134145040406),(1578,68916704768357243251392650),(1579,5756068777307792465944),(1580,12765709902292852490266),(1581,29319845736440270149648410),(1582,1139547610493149365),(1583,4612172457219889520669),(1584,1139539913509396685),(1585,136904298954967),(1586,130306826453197),(1587,1441240395807162424),(1588,1139544860908806325),(1589,76473745663674071132086487),(1590,1292563883072307222),(1591,16926990841650492131721238),(1592,9187573055923462799573),(1593,7564079388915934544008),(1594,26599578134303431016497166),(1595,10551929453568162258970),(1596,1085494518957400233),(1597,12986944725439193096224),(1598,1950088878576943126),(1599,1873550777474809888),(1600,1094504467595583690),(1601,1139540462862180509),(1602,1139547609687875765),(1603,623996742166823858302160109778),(1604,1139543212715376813),(1605,8412728726835262857361),(1606,792356585258758941641344991264),(1607,309517654212968340240143351840),(1608,309517654397557380915957006361),(1609,1139539913106366621),(1610,139104396075113),(1611,797232803033186448),(1612,8966176068551625236614),(1613,130307229155533),(1614,1121520016703463627),(1615,37782510927659966457446429),(1616,118761685926023),(1617,596758434045439773953742266568),(1618,1121523315976634537),(1619,616566985867709920896671514656),(1620,1121523315976364201),(1621,1121529913046130869),(1622,8929206035155875692742),(1623,8560329705974331408583),(1624,1044962122311319752),(1625,15101296729),(1626,1121530463808970968),(1627,299615645461891771489036132384),(1628,1139547611231781084),(1629,8670879545684550647964),(1630,132506990272683),(1631,8892398125847609508040),(1632,1058469622188753101),(1633,1711502556964552764),(1634,12765561280205473407007),(1635,76171477315282266889027794),(1636,1103507267192979656),(1637,36574286156395326617550880),(1638,1711489362825150524),(1639,9187514500331140169928),(1640,851282596570955932),(1641,9187514494833447813320),(1642,921139219441970303187357958226),(1643,132506990256273),(1644,1121530461929537689),(1645,3514715),(1646,986403780672577675),(1647,8929264583050610270409),(1648,1139544861982810325),(1649,8486515702034347999432),(1650,1062978719844090060),(1651,1697892797673570336),(1652,76473745632148873740386504),(1653,1139544312227045589),(1654,1139544311555875029),(1655,1139536064882999453),(1656,15101239456),(1657,132506990280809),(1658,8412701696994047139994),(1659,9335151509363786260680),(1660,123708816728209),(1661,36573843362462369216593952),(1662,72846488039968136470396960),(1663,1085497268340605103),(1664,626472622208501129055070486728),(1665,9335115476166841434269),(1666,134156727500883),(1667,134156726722611),(1668,1062978719844114637),(1669,76171514199766513923948765),(1670,14020088509751536091179),(1671,86749319432977109074837529),(1672,931027628072796158036596424736),(1673,1040449725516660871),(1674,9187573055923462873301),(1675,1697910392007360544),(1676,1292583676697788442),(1677,8265136760399987286172),(1678,123616834470152191827386402),(1679,1292568831210225696),(1680,93696068076206599713513494),(1681,10551929453568162258958),(1682,819750800968704143),(1683,2434178864865468816033824912195636),(1684,1540340479806816278),(1685,284744042757759830836367278102),(1686,1139544860908806301),(1687,1026942225639629000),(1688,76171182140359338062610634),(1689,57128423418805974448898184),(1690,517249969341432039186687935647780430217282),(1691,9335137998015014060236),(1692,12617969311018800898073),(1693,2271899778577775247328590166507564),(1694,2271899778577775247328590166507581),(1695,10551893412126692392977),(1696,132506990485703),(1697,2271889873848535090615370251567138),(1698,1121529913046393045),(1699,1135039612953886923),(1700,1878069771875745852),(1701,9187564043226314358984),(1702,1094493471136465043),(1703,86441553765684209432911889),(1704,9335137998015148269772),(1705,12765709898993713274909),(1706,1139545411738632373),(1707,9335169527061367455956),(1708,1121530463808979113),(1709,139104597450925),(1710,940929335145896711482962829362),(1711,1441249191900151840),(1712,1044962121573015718),(1713,1139544311555596466),(1714,11806713413031996907552),(1715,14610325769466728251436),(1716,8596975459854200217740),(1717,851282596369686674),(1718,846853145309220565352855535686),(1719,12987052816778589241376),(1720,1666456664415027250),(1721,1089990971155439762),(1722,1085494518957547718),(1723,1085494518957662409),(1724,3039575),(1725,1121523315305160857),(1726,1058466873409224843),(1727,1058466873409249419),(1728,1085495069049110697),(1730,94909679945346522674585626),(1731,12618090910408166268950),(1732,5903674262249538740366),(1733,12618090910408166268998),(1734,309521584070535900715876286496),(1735,12618469225971206258775),(1736,284753715345052483775252078606),(1737,1562782060006162458),(1738,1139547609419415733),(1739,227808473021290068920909422617),(1740,1139547610225057952),(1741,16926990841650492131713038),(1742,1139544312226742453),(1743,8892375604000712196296),(1744,76171514204269013099806900),(1745,914325292021031050),(1746,12765561280206010277917),(1747,116009685147786),(1748,131953609793590),(1749,126456051933238),(1750,15704965174),(1751,12214255663),(1752,120960977551507),(1753,29319698112935438443741216),(1754,6715331001493094449206),(1755,1013428126947156118),(1756,100067235717174),(1757,12215238710),(1758,37782510927659965920575517),(1759,9150404751430072582169),(1760,74960116147105199498666038),(1761,309514329630138468605683433504),(1762,1094503917571096746),(1763,1139544860908757149),(1764,14020088505352482938909),(1765,126456051654710),(1766,15436529718),(1767,819740897712545809),(1768,128655074910262),(1769,123615100291544634567647238),(1770,11806479223652350337056),(1771,117269494144196338226946082),(1772,37781330205425513064038426),(1773,1026944424595751069),(1774,122105197422654854925770786),(1775,128658296979510),(1776,75264524660127665212891353),(1777,1121528814138876109),(1778,132506923409584),(1779,1044962122311000233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563851,get4 s2563851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c212ac26d04a9 0x108a698cc810bea 0x20c45778d8388aa 0x2a8c3f54de98bea) (w 0x1b943654deb9222 0xaac3594ded8636 0x2dbe0b58b6e9bdf 0x15fa6f8c1630391)) (q (w 0x2d0c3884df39612 0x37d618786bc9687 0xddc35d8b8106c1 0x37de38887170da2) (w 0x37e628e8da70a45 0x189c314823d14f1 0xbdc3594dfb8c3e 0x108c27f857e9bfb))) (q (q (w 0x38065cf84029bff 0x87a579caf30809 0xd141924e0381c6 0x381e36786c91c0b) (w 0x1b3a704c4d50d9d 0x382e26a86c9068a 0x135470583250d9d 0x37fe6128dfe9c17)) (q (w 0x94a579c37d15e5 0x383630f862704da 0x383e1e481ef0805 0x38325cdc18b1735) (w 0x103c3304e118862 0x1154312440f8cd6 0x148460e8dfe9c27 0x385e21884229c2b)))) (q (q (q (w 0x1ccc398848f0b91 0x386e5b886be9c33 0xd7270ec30f0d7d 0x17f45c74e1f861e) (w 0x11442914e21881a 0xd1c1ce4e2388aa 0x2ffa712c7151836 0xc45ef472b8e56)) (q (w 0x189a5efc5250a42 0x37fa017c02f0062 0x2ffe29285210862 0x30f26ffc4310a45) (w 0x13e42704e2785c6 0x38a61208a0a89c3 0x268a715c6330c41 0x3bc0ce4e2d86fa))) (q (q (w 0x18f435640ef82ce 0x198c33c886682cf 0x21bc19f86070776 0x38be38a8c1b0e22) (w 0x18242bb854712b1 0xec4331866b0e66 0x1b8436486cb0776 0x8e46c187128763)) (q (w 0xec46c1c32510de 0x1b2c36480eb1c5e 0xed419243b18dc2 0x1cc424483410cd2) (w 0x1cc21dac6770e5e 0x181c433867907be 0x306c388886f067e 0x4bc1d846698e2a))))) (q (q (q (q (w 0x1b2407583b50cd2 0x1a121d8c6e10d96 0xe74117826f0d6a 0x156c21184550e26) (w 0xeec6f686630c12 0x1b2407583b11b06 0x19aa1dac12f0d96 0x30aa334c6630916)) (q (w 0x240c4d78a430112 0x360e4ec8895132a 0x22144ef82f11bb1 0x1a2c4c24e2f8d16) (w 0x38c47178b1a9c63 0x5746c1c1d31b06 0x159c2c080bf0bd6 0x189c21b884f187e))) (q (q (w 0xa3c017824f07ea 0x8c413e8305043a 0x3ac1dd8325046a 0x383428a8438987f) (w 0x542717c0050516 0x9f41828c3f1b06 0x2fc01a834310de 0x57401782cf0056)) (q (w 0x93c313884f0b02 0x8d414783f5043a 0x38bc07583bb064a 0x122c24986730c8a) (w 0xc941188417091e 0x30fe07586690776 0xb5c35986270c89 0x25641478515059e)))) (q (q (q (w 0x30fc330846708d6 0x21bc11882350e26 0x105c33483bb064a 0x1b2407583b1076a) (w 0x21d21dac12f0d96 0x2212045c08b012a 0x22e04588f3010e 0x143a322ce2912dd)) (q (w 0x7944404c3f822a 0x16026c1c9a511de 0x233a714c4670b52 0x38be4c288f302c2) (w 0x2654481816111b9 0x283c34589ce9c67 0x38de2cf85dc9c6b 0x383271cc6750cc5))) (q (q (w 0xfb423880050872 0x301c2118d45099e 0xa1433586691c72 0x1c5419f886710de) (w 0xed438886071836 0x351636586c901d6 0x74c0628aa11b05 0x38f608a8c369c77)) (q (w 0x3ac43783ed14a1 0x351431c86cb0d92 0x219c43782851c72 0x181c60d8715067e) (w 0x1b2407583b50e22 0x25447743b58d96 0x243fa4d45933e 0x24523faca23001a)))))) (q (q (q (q (q (w 0x3c4c7800d0012 0x15e427c84e29c7f 0x2400687bc9c83 0x390e47e800f11fa) (w 0x24006800f1231 0x2efc42a4e459352 0x345c3834e478d96 0xcfc1b3839e9a2f)) (q (w 0x70421c4e4984d6 0x39362fa86269c97 0x137a727c5f50c41 0x2f4c37c4e5189f2) (w 0xfe01f815297a7 0x198a729c67f1bf9 0x395e1418e558cf2 0x276237bcbd30ded))) (q (q (w 0x23225e9c4ad0966 0x1aba72cc98b0b1e 0x16fc2f54e5b8ce2 0x397e26c8be09cbb) (w 0x1cc25ebcbd713b5 0x2c3c3dc4e618dc2 0x34163688d048f73 0x398e20b84190b9d)) (q (w 0x149c2f44e658bd6 0x1ef2733c7070b0e 0x390a734c09f0136 0xbdc7214e6b8552) (w 0xa0c71c4e6d85f6 0x39c60c285809cdf 0x177a739c26f0d5d 0x2d942f24e758956)))) (q (q (q (w 0x19046c04e77825e 0xbfc1808e429b03 0x39ee02181529cf3 0x35563388d551771) (w 0x23a273ec6330d5d 0x1a644794e7f8d32 0x3a0e03581929d03 0x3a1637783db0e61)) (q (w 0x32d4743c68f11fd 0x24042b685c909fe 0x23e2744c19b0ba6 0x23dc4608e8915ce) (w 0x1ad431e8b0919de 0x321424786ef11fa 0x1772744ce850ce2 0x227c47781f914be))) (q (q (w 0x1c4c293855b06ee 0x161c37788fd0e22 0x2b9c2ae871094bf 0xb743558a5f11f2) (w 0x3214742848f1d12 0x155a2aec8fd0dde 0x1c9c3564c858c7e 0x321631f8c850e26)) (q (w 0x396c742c68f1201 0x356631f8d589d13 0x3a2e47e8b610845 0x3a2c736869311d1) (w 0x1ab4338867d1202 0x356631f8d590dda 0x35642abc5570e2d 0x15746acce430c7e))))) (q (q (q (q (w 0x9ac3108e868abb 0x253c38b89010be6 0x3a22736c6e10c7e 0x32d438c88ff04de) (w 0x1c42736c63f1cda 0x2b9c3994e878dde 0x3a2e5dc8e849d13 0x3cc22185310989)) (q (w 0x177c2ee830f0906 0x3694077819f033a 0x2b643b88acd0752 0x1efc3e087c714f6) (w 0x23041e4816b0802 0x161c5848cef11ee 0x3a2447c81f91d16 0xe44477889f11d6))) (q (q (w 0x23f41bb83470732 0x32d447f88fb11e2 0x1cc2077c63d0dde 0x3bc38a48fb8ce2) (w 0x39b472186ef1d0e 0x3a2a077c55d11da 0x3a2a736c8fd15ce 0x3a1e31988ff0e1a)) (q (w 0x19f44778b970771 0x13fc47b88c10846 0x23e47438b0919de 0x18cc38688ff1cda) (w 0x157447688fd0c7a 0x297a2aec0ef0a4e 0x2fdc47c86b505ba 0x297e35688fd0cfa)))) (q (q (q (w 0x3bc52f8c851c85 0x1bbc39740ef8aba 0x1ccc1a3871294bf 0x15740778d590dde) (w 0x157632b857281df 0x1fea642c4610ae5 0x61c2bf4d59961e 0x32b4003843a9cdb)) (q (w 0xd941da443b89c6 0x1a3447443658bea 0x3a262c688f69d0f 0x3a2e22a844f14d1) (w 0x91c192800b081d 0x32647218e8d8492 0x17d436486cf0dca 0x3a4631d86209d1f))) (q (q (w 0x1882749c68d1205 0x326472186371d1a 0x32043358d310552 0x6ec4604e8d8bea) (w 0x1a1462f82b50566 0x202a74ac9090cda 0x3a5e11782830c92 0x91c3108637162d)) (q (w 0x1b42fa8e43051e 0x1cd420e8cc69d33 0x10e45ff84b908e2 0xa9c141880b08a2) (w 0x39c0718e99045e 0x1c075831d0642 0x1b432e85f511fa 0x1acc1558e429d33))))))) (q (q (q (q (q (q (w 0xa3a74dc6370e6a 0x192474ec22f07e2 0x256437483251d36 0x11c420e884f198e) (w 0x32c432e88fd0972 0x3a643de8435086e 0x39fa427c5f500da 0xc9474e8e430506)) (q (w 0x108c26786c90dd6 0x1ef421a884f08ce 0x23cc2fa88fd1d32 0x1a64144484f80da) (w 0x213e479884f0742 0x3a6621c800709bd 0x3a6e21b84d90f79 0x3a7621184671d31))) (q (q (w 0x10d467284db0f79 0x2efc74d8e9d082e 0x1974036884f0d9e 0x1ef2427c5f511fa) (w 0x216474fc4db08da 0x3a863388b1690b3 0x10c421a8859198e 0x19a433188fd0832)) (q (w 0x10e2751c5f5109e 0x1c07380e317fe 0x8bc71c86489d4b 0x1ef421b88391962) (w 0x1b2437586e71d4a 0x2efc331846d099e 0x213c3348ea30846 0x202a752c5f511fa)))) (q (q (q (w 0x3a5447683ed063e 0x198c7218e390c92 0x19a42118bbf16ca 0x39fa18fc5f511fa) (w 0x1a1431b8621048e 0x1bac283831f045e 0x10e42658ced0d92 0x23dc238800500d6)) (q (w 0x19a475184231d4a 0x23f422e884f0cc6 0x3a3218fc8f30bea 0x132c67686c90dd6) (w 0x213e2fa841d177e 0x19ac479828b1cfd 0x331a73fc5f5063e 0x10dc74d884f166a))) (q (q (w 0xc7c64085f511fa 0x3a6433b8cc6909f 0x324259ac5f50846 0xe0c47c88ef0b1a) (w 0x23ac0ab889f1cee 0xc6419f834311da 0x19b448488390636 0x10743358c810552)) (q (w 0x3a842fa8bbf1062 0x10e40158035166a 0x23f447b8e7f109e 0x2cd618f8c81120e) (w 0x1b2437586e71071 0x2c5a41cc41d099e 0x10e441c84230f46 0x19ac64082a911fa))))) (q (q (q (q (w 0x20e659a85f5063e 0x20e45f28069109d 0x17d418f866b166a 0x39c39385829073) (w 0x136c36486cf198e 0x2cd629a8a80909f 0x369c06f8157113e 0x103c19186cf096e)) (q (w 0x9ac124824711d6 0x320415486e91c86 0x324636885f50cd6 0x23ac12683eb081d) (w 0x55c44f85351502 0x215425b8da701be 0x25643688c91198e 0x23d473f87bd109e))) (q (q (w 0x10c421a84530382 0x320441c8419089e 0x17d447e8907063e 0x114e6528e42863f) (w 0x2164640866b0552 0x17d420b844f086a 0x20e618f86e50dc6 0x19a4640863b1cd5)) (q (w 0x20e42118e9d1962 0x1b8c2fa88fd1d36 0x3a3a41cc31f0dca 0x390c31d8621006e) (w 0xc7c2fa8c810552 0xdc19087bc909f 0x2c5a42ac6211016 0x19a4427848b077e)))) (q (q (q (w 0x1b9437188fd0846 0x2c5a427c5f5063e 0x17d411788551cde 0x213c227863908a6) (w 0x17d437288390d9e 0x2d346584453863e 0x3a6c07587bd086a 0x17d422986c90d96)) (q (w 0x38e458b4453863e 0xc646548e43050e 0x20e62fa831f08a6 0x18e43c4c3ed0f11) (w 0x32643348423089e 0x23f437186e5064a 0x114c00580050bea 0x20e41da8839063e))) (q (q (w 0x216241cc31f0bea 0x19ac33484230862 0x1b3c229800511fa 0x213e2fa8839177e) (w 0x19cc2118b611949 0x18ec3108269162e 0x1b41438c811c86 0x1b2c5df86e5109e)) (q (w 0x23f418f84531072 0x18d4211431f8bea 0x105c69844538ce6 0x20e637484530c92) (w 0xc643658bbf0dca 0xa1c6408e0d1c86 0x23f4002806d0516 0x29a42fa862704da)))))) (q (q (q (q (q (w 0x93c3de4287863e 0x1b24365828f01d6 0xa3a427c6e51bda 0x3ac18d87bd049e) (w 0x20e242ac6c90d96 0x390c42788550dd6 0x9b447e82a90cba 0xc7c53485f50c4e)) (q (w 0xfac1474839850e 0x3a044744859849a 0x230456481b69503 0x15bc0b585870b1a) (w 0x2eec3824ac98aea 0x227c564880914c6 0x3a447b88f5166a 0xa243de8e9f09b2))) (q (q (w 0x23ac54082b9049e 0x331c48484b710b2 0x1bac1a783510dd2 0x213c42a89070da2) (w 0x17d431388fd046a 0xa1c18f8a690c52 0xa1e41c8c8108ba 0xa0c47486b31d25)) (q (w 0x20e41438e43054a 0x29a42fa862704da 0x3a843314287863e 0xc92144c5f5050e) (w 0x3a1c11a824d07da 0x106437e86cb1073 0x29a4313826d0c92 0x1a1411a8903063e)))) (q (q (q (w 0xa1c33182890cd2 0x20e45df484f8bea 0x1a1442786390846 0x189c53488fd1206) (w 0xa1c3348663063e 0x37ea41cc2890bea 0x227c29783830216 0xa42f2815711f2)) (q (w 0x23ac3138e0d0066 0x1ac0dd484f91ea 0x213c12787bd00c2 0x133c47b8c5f1182) (w 0xd0c36488ed0996 0xc6418d8341067e 0x2d944188bbf0dd6 0x38e422989071c86))) (q (q (w 0xa2448488390c66 0x29a4313826d11fa 0x19b4335845d063e 0xa262fa82870cc6) (w 0x114c721831d177d 0x189c13688fd1c72 0xa1c331831f14d2 0x2a1a41cc2890bea)) (q (w 0x108a427c4190dc6 0x19e44278cc70c72 0x3ac18e86c91c86 0x29a4313826d11fa) (w 0xa1c3348663063e 0xa2641c82890bea 0x213e72186790df9 0x213c11a86e90d09))))) (q (q (q (q (w 0x1b2c5df84230c72 0x198c33488390512 0x29a4313826d050e 0xa1e47e85f5063e) (w 0x1ce2144c3730a45 0x229218fccef07ca 0x228a41cc9990a6a 0x22c2427c97d0a6a)) (q (w 0x284a42ac52f0a6a 0x215642a88bd0a62 0x23a64f1853f1159 0xca2540c53f113d) (w 0xca61a286c701d6 0x1b1e42a88e913e1 0x215645585311395 0x23a628e845110c9))) (q (q (w 0x2b2625b8cdb1b49 0x381203ec49300f9 0x148436480e306de 0xdbe5df812f0996) (w 0x1b025a6c2871209 0x317e25e8d871af2 0x2582648c63f0d69 0x1e5c3f1496183aa)) (q (w 0x21d40fd88f88f2f 0x19dc39a47e39542 0x32662d685ea9543 0x56a654cbf10bd9) (w 0x2544b44cb181fa 0x1bce37984229bdb 0x24425f3c54b17cd 0x17aa6fdc11b023e)))) (q (q (q (w 0x10742b34e05840a 0x145c02b4e6b882e 0x145e282872a80af 0x368a395c0e91c81) (w 0x1f8c6c14da380c2 0x4860908dfa8fc7 0x1ea670c6e719c1 0x3c433407b8d32)) (q (w 0x2d9e20d8b6690cf 0x114a10cc2191c41 0x2d5c66344538c12 0x131620584c4998f) (w 0x38ea693c6031a4d 0x7cc6de4d83837e 0xc7e11b831e9b7b 0x2921bac85906e9))) (q (q (w 0x1bd2051c0a3000a 0x1d6404b40a5882e 0x263c71f46f58e82 0x2efc37e86ca8eb3) (w 0x1400381928dfb 0x37ee17e86b490b3 0x32ba710c5870afd 0x952657ca690bea)) (q (w 0x226a12ac0370c36 0x233a71dc9df095a 0x339271fc873095a 0x181420f8e418c12) (w 0x181c30486ae9cff 0x3a360f688ca9d0f 0x3a3e31081c10c91 0xa3a749cae11751)))))))) (q (q (q (q (q (q (q (w 0x3a56331866100da 0x320403682a5051d 0xd3c3894e9b9646 0x222c25789ce9d3b) (w 0x3a7e1e68ba8895f 0x3a8633186690d09 0x24006800f1035 0x392c313481b944e)) (q (w 0x27bc36989f29c97 0x3a9627d85209d47 0x1c8a753c0e10265 0x1fa570cd5315c2) (w 0x13442c1407f8926 0x19fc37b83ac8927 0x160e2df8bf0875b 0x24006800f0441))) (q (q (w 0x3c10d46f78c0a 0x1bee27d86fa9d53 0x3aae52186d3147d 0x3ab647085951405) (w 0x25f23ddc7850f75 0x213c4b54eaf8da6 0x3ac626a86c8909f 0x1602759c4d51941)) (q (w 0xf544774eb5830e 0x33762368cdc9d6f 0x1484292844f17d9 0x3aee21b86249d73) (w 0x388275ec8410d79 0x2b2c5d44e21896e 0x15c468287229597 0x3afe14389009a0b)))) (q (q (q (w 0x42c53c4ec1920a 0xd7a53cc3830a6a 0x1b45f24ec3861e 0x30cc3994ec580d2) (w 0x12dc70d83ae9867 0x386e2c0857b02ba 0x3c0068009103d 0x2410e4ec7943a)) (q (w 0x2448e4ec9801e 0x3b2e4e9800f001a 0x3b3634b86931459 0x2a7c767c16111a5) (w 0x18cc4054ed18392 0x9fc0b088da9da7 0x1ddc3d883a70752 0x1b843894ed59da2))) (q (q (w 0x273c23089f49daf 0x3b3e0ba8ece9db3 0x22b276dc4611851 0x24a276ec115020e) (w 0x3b7e006800f0012 0x3b860b581751181 0x25aa771c1631191 0x3b9676e88a30212)) (q (w 0x3b7a008c00d0021 0x243f04edf9412 0x1f8650c800d001e 0x38523fac00f0fe9) (w 0x11545254ee789aa 0x185c4744ee988a2 0x108c6978b651496 0x15fc6128be51dd2))))) (q (q (q (q (w 0x4541b04be589aa 0x3bae0b089609a5f 0x358a776ce030a41 0xa1472a4eef8636) (w 0xdf40ef84009cab 0xea402a82809de3 0xe440994ef3874e 0x3bd600580050732)) (q (w 0x354a77bc699139d 0x1a5c5054ef9900e 0x3bf622486309df7 0x3bfe17180871695) (w 0x1c4270ec4bd1c39 0x275a780c60b0c0e 0xc92781c6990d26 0x16545704f058016))) (q (q (w 0xe6c7654ae187aa 0x80c5624f078732 0x3c2e6c985729e13 0x3c364b58ee51a55) (w 0x3c3e4f5868713d9 0x722788cc930cfe 0x19ba789c175010e 0x1f2459c4f15906a)) (q (w 0x3c662cb87d49e2f 0x314278dc38b1671 0x29941ff4c51879e 0x165c3eb4f1d8e12) (w 0x11b43354f1f8b36 0x31ee29d8c7a9e43 0x91278cc59b1e31 0x8941224f2384b2)))) (q (q (q (w 0xc3c70f801f1de6 0x3c9653d81971d86 0x6ca793c01f0489 0x12dc35d4f2980ea) (w 0x3cb608181c69e57 0x3cbe4f78ea31be9 0x912798c5f513d1 0x7c799c7430f1a)) (q (w 0x3cde1418b229e6b 0x27aa79cc2350df9 0x1a444e54f3b8d1e 0x3cfe0b8873a9e7b) (w 0x27b27a0c6330e25 0x156c53986a91bca 0x2c1c16e87150a4e 0x279c0f38ab50806))) (q (q (w 0x3bc445687b7159a 0xf2c1d38a7b0f7e 0x2ea26f2c96b1342 0x27c45838ea31cce) (w 0x1c52733c9ef0e36 0x8247338f438ac2 0x1ecc5318de513c6 0x1efc77888ad10c6)) (q (w 0x27bc18783a714f6 0x27ac4b589a10796 0x1b2c2fa8b549e8b 0x6c0e54f4793d6) (w 0xeac6e9811106c2 0x3c7c3ba819714f6 0x10045be853b0f7e 0x26e44f88b071876)))))) (q (q (q (q (q (w 0xf2c4b5891f13ca 0x3a427a4c9a103ce 0x3d2e2fa8e91848e 0x3d24372892116aa) (w 0xa0c13e8f470da2 0x1e0c6b34f4993d6 0xa7c351859b1acf 0x100c36887210e46)) (q (w 0xde43df88631bca 0x2ad453d837706f6 0x3d244f7830f074e 0x25ac48f89e503ce) (w 0x27ac13e89a10796 0x3a3c22986b29e93 0x17d416b82cf0c42 0x1b9437589eb16aa))) (q (q (w 0x3d2c37e4f4d8462 0x3d344908b550bea 0x27ac7a382830e36 0x2c1c6338e669e8f) (w 0xe647a14c679342 0x218c3d98a6318ce 0x29ec3df8ef1115a 0xf2c4f7830f074e)) (q (w 0x306a733c96b1342 0x1ecc5318c670ac2 0x1efc77888ad10c6 0x27bc18783a714f6) (w 0x3d364b589a10796 0x399e7a68e671241 0x17a435181d30805 0x319c3108561165a)))) (q (q (q (w 0x1c8c2f8858705ae 0x399c36886bd0e42 0x3bc44568b550c1a 0x298c42187bf10c6) (w 0xc3c1d387b314f6 0x3d244f18f4713de 0x23d44d083cb12d6 0x319e4f5828304fa)) (q (w 0x17b42c381d317f5 0xf2c34489ed0bca 0x3cf46334e6793d2 0x5d462c4c67930e) (w 0x1ad416e8aa89e8f 0x114c390886d0f92 0x19b43658bbf0da2 0x2d541e58b230bea))) (q (q (w 0x2a1479c8ea09e93 0x1c6c5838f4913da 0x1a2c4f64a859342 0x19d47a4c9cb1e73) (w 0x3d2c1da86e51242 0x2a145aa8b230bea 0x374c4124a8593d6 0xea4797801f0476)) (q (w 0x29ec5b98aa71d86 0x1c6c48f89b9032e 0x3cbe4f7830f0796 0x112424286a31a75) (w 0x2ea4390829f09da 0x218c55487070e0a 0x3a8c79787bf10a2 0x27944dc89f1160e))))) (q (q (q (q (w 0x27bc4d083cb0e36 0x130c3604ea392d6 0x374c2f887f70987 0x8f400f810d0c42) (w 0x2dcc1ae8ec30752 0x16343df819714f6 0x79c65384010b2e 0x3cbe319830f0796)) (q (w 0x278c6f08b4f0bc9 0x279c4dc86331e5e 0x27bc4f5871b123e 0x1e3c3ca8f249e5f) (w 0x7c08680550e8e 0xd747618f258752 0x10043df819714f6 0xc3c1e581e7156a))) (q (q (w 0x3b0c79283a69e9b 0xc3c0cb8a7b06ba 0x1a8c66685ea9e4b 0x218c2008aa903a6) (w 0x3d344f18f250f7e 0x247c4dc8f2f13da 0x2d5430689ef0796 0x19cc2338666999b)) (q (w 0x16342ad89e11e4b 0x279c3198ca70e2e 0x3cbe34589ca994f 0xf2c0f38ca71e91) (w 0x1c5c7978b2c994f 0x22b465389e30ac2 0x3a8c666837706fa 0x27ac4d08b550c1a)))) (q (q (q (w 0x2a1447a8ca792d6 0x322c2f64a858572 0x333644388d11917 0x1ad2542cf3d1509) (w 0x161c2f24ea385a2 0x2a12797cb7d0a4e 0x278a542c98718ce 0x79c0f181d9199a)) (q (w 0x77c45689e703a6 0x1b3c5df84de98cf 0x1c943288572999b 0x2a161fa8a848ca3) (w 0x34165878b251a09 0x120422184f51a4d 0x1c942ef819d0e46 0x2e327a4c59f0bba))) (q (q (w 0x127c02984790c9a 0x177c392810d0222 0x218c52e8a9f18b2 0x29ec3a78cdb159a) (w 0x16340ba83a90f6e 0x27ac5918b54971b 0xf2c3928d5d0cda 0x6ec05c8da29abb)) (q (w 0x8d41a08343036e 0x161c6068581064a 0x1f0458782cf1aba 0x23440ba89e102ba) (w 0x1efc53d83a902c2 0xf2c16e8c670806 0x261c54283051342 0x9f479e8ca68173))))))) (q (q (q (q (q (q (w 0x1efc53d83a70172 0xae416e8c670806 0x26841e58a85060a 0x1ad205cc8f5130e) (w 0x3d362118d5d8c6a 0x17d40ae87a3182e 0x2244f589ed1856 0x272c5aa86910d16)) (q (w 0x278c4438b8d13c2 0x247c4f38209040e 0x26841e5830512d6 0x18345964f4f930e) (w 0x221c733871705e2 0x3d244f1820d0ac2 0xddc583837f06f2 0x1efc43184010806))) (q (q (w 0x1edc53d8773159a 0x3d3c46881610752 0xf2c182896b1372 0x399e35b89871342) (w 0x3b941be8bc11de1 0x26825e0c96b115a 0x9c09a4f4f98ce 0xd0c19f81551962)) (q (w 0x91c7254027863a 0x9c1928921000e 0x17d43d18e6f1bd2 0x1a4434589eb13da) (w 0x399c4f389cb16aa 0xf2c5c689e11782 0x23d405c8f4f1342 0x261c4b58a85060a)))) (q (q (q (w 0xdfc7a44027923e 0x1efc43184010672 0x1edc53d8773159a 0x23440b0859f0752) (w 0xf2c4b589b9004e 0x23d47a786b71342 0x9e4c38a85060a 0xdec1bc82e9171d)) (q (w 0x71c2008403021a 0x214041874f0f7e 0xea461587b714f6 0x32644f043398796) (w 0x322c443833902ea 0x247c4f389e51372 0x2c1c2b085ec8687 0xea453d87bf0802))) (q (q (w 0x278c1a188d102c2 0x25ac7a78e67004e 0xf2c47a8bc10172 0x261c54283051342) (w 0x2e66f289ea804f 0x278c106856102a9 0xce458388870172 0x1efc0b081d90802)) (q (w 0xe9c7a28a7b11a2 0xd1419f8ca704fa 0xc9c79e80e301ba 0x26e45e080270656) (w 0xae44b5891f13ca 0x26841e58a85060a 0x1cea013c8f5130e 0x9f416d40b98222))))) (q (q (q (q (w 0x9e1fa80268673 0x32400c84430f99 0x1c8c241804d09ea 0x7240e385dd0bbe) (w 0x2b34431819f033a 0x1edc53d87730e9e 0xf340b0859f0752 0xd0e04489ca8193)) (q (w 0x1a244f58e4f13d1 0x9cc13489ed0d0e 0xf94490448385f6 0x18fc4f64a8587c6) (w 0x329e31b8e5a971b 0x12ce2598ad10809 0x3cda6f2c67f0d65 0x1a244f589e90cf2))) (q (q (w 0x399e6f289ed0d0e 0x27c458386d11721 0x2e4665c872f0d5e 0x1efc56c845f0d99) (w 0xddc4f0840502ea 0x1ccc1a985870b6e 0xbdc49086e901fa 0xd4e2418a8505ba)) (q (w 0x117e27384790989 0x27a412385f50381 0xbf479c80969e6f 0x1aca04bc2b90152) (w 0x18cc2fb8f398ce2 0xddc5838ed71642 0x3d262418a849e8b 0x2e4c4f84f4f93e6)))) (q (q (q (w 0x3d3c39986d10dc2 0x298c52e89e10b6e 0x10143df87c30eea 0xb741be89f313c6) (w 0x1ba424189209e9f 0x3d2439a8733055e 0x3d264f98f4f0b82 0x1dd44b04f4f92d6)) (q (w 0xf240b083fd0f7e 0x23d416e8f4f11a2 0x3bc21fec96b06fa 0x5844b087750f7e) (w 0x2c847474f4f8792 0x1a244f589e90bea 0x120c1a989ed0d0e 0x9c4f9898705a2))) (q (q (w 0x27aa1a9c8f51342 0x1cbc36586591e7a 0x18ac6f389e88907 0x2e4438289ed0c52) (w 0x1b8439486c313e2 0x16042bf84830da2 0x120e0ae817513c2 0x1a244f68e5b1e75)) (q (w 0x2e46123826d13d2 0xeac19cc0810671 0x3cee53d87750392 0x5d424185b713c1) (w 0x1efc3e18a631e76 0x2a145c889a10802 0x27b431d8a828907 0xddc5838f451dae)))))) (q (q (q (q (q (w 0x2d52241ca850906 0x27842bf86c30c42 0x18a479d815d02ea 0x27c449087051722) (w 0x1ccc36886e10dd2 0x3314086845e9507 0x10f40ba8a5d0ae2 0x33bc2ee85df13c2)) (q (w 0x2b3454185870b6e 0x1f1c3ba8ad914c6 0x279420087bf0f86 0x117e73386b713ce) (w 0x1c54399856319dd 0x117c1bb8b070dc2 0x26844b589e70906 0x120e32086b488bf))) (q (q (w 0x2a0e4f3867d0846 0x27ac79b8aa10845 0x2a0c4f686870d12 0x1cd437386e91242) (w 0x30a79ec9e70e66 0x3d4644382070086 0x7242ef80ad0102 0x1f243bf8813080a)) (q (w 0x27aa7a9c80d15b2 0x27b434386891e6e 0x1ba439389210d66 0xddc38a8b069e6f) (w 0x316c2b885271ea6 0x5d479b86cd096e 0x161c2db8cef13c2 0x117c1e18e671e7a)))) (q (q (q (w 0x17aa22fc9a113ce 0x278c79bc5c10412 0x23d44c3835308be 0x23d21a9c02713e6) (w 0x2d5222fc96b1e92 0x1e3c1228f498c1a 0xd840b8801b0e8e 0x1dd40cb8f3b155a)) (q (w 0x95c5c887bf061a 0xf0c5428ef11782 0xae44c3891f1372 0xdf4772802713e6) (w 0x3cf27a9c96b115a 0xd0c4434e679cce 0x72c2f5820b0687 0x3bc44f187bf0eea))) (q (q (w 0x25ac73383c31ea6 0x3b94456802713e6 0x22b447a8ee508be 0x1b1a22fc987004e) (w 0x15c42ee84b71582 0x1ddc3ba8b251026 0x27844f1817514ba 0x117c2c385b70b82)) (q (w 0x26844c383531dca 0xd4e01389f311ea 0x1cfc3ab80970685 0xeac086811100a2) (w 0x1dd453d8c530392 0x247c4dc84030f7e 0x23440b089a10792 0xd4c4b582dd11ea))))) (q (q (q (q (w 0x163c6d24343930e 0x19f47a685f688bf 0x27aa79ec9e71772 0x3cc634386891e62) (w 0x1efc4f08ad908bd 0x3d1479e8401099e 0x1cbc25b8f3113da 0x26841e486cd0d96)) (q (w 0x3d42ce819c88bf 0x14439d875d1626 0xeac0868111060e 0x1dc462981c90752) (w 0x1efc3e0877514f6 0x30ec200853b0a6e 0x1b4437089f1160e 0x247c4f289b908be))) (q (q (w 0x5844d083c912d6 0x31142f2445f826e 0x1cbc79889ed0cfa 0x30ea79ec9e70d96) (w 0x1b844f88b071966 0x117c4f18f3d0da2 0x27cc46889a10792 0xd4c1a18987004e)) (q (w 0x18bc133434391ea 0x1a3c4438c3b0156 0x104427884f50d0e 0x1d5c07a8281012e) (w 0x1d7441387430f2a 0xa5c39d87470e7e 0xd64028830706ae 0x67c0ce810d0222)))) (q (q (q (w 0x314c0e483a90756 0x1f0c3ba8a7b0ee2 0x26e420187bf0f82 0xf2415c891f13ca) (w 0x26844b582dd02c2 0x177204bc58711ea 0x1d744f180f509e2 0xc1c4f0873b0b56)) (q (w 0x6740868111009a 0x7241d48da5033e 0x2b643b88acd18a6 0x1f043e3877514f6) (w 0x27b47a284010f7e 0x1b3436584b71e62 0xf244b5891f1372 0x161c09b81611342))) (q (q (w 0x248403882b68157 0x1dc416b8b91033e 0x10043df87c11e76 0x1ba42fd8727160e) (w 0x26841e480ab0dc2 0xd0c04b858702c2 0x23d401389f3026e 0x1c64c3835311a2)) (q (w 0x23d44688f4f1159 0x261c1a980711342 0x13ac36f407192d6 0xf0c39989f2812f) (w 0x3d63c687428157 0x3b0c307825d1e69 0x27c45838705154e 0x27bc187891f13ca))))))))) (q (q (q (q (q (q (q (q (w 0x26841e283c712d6 0x1a1c64989ea84cf 0x18841398b2d1242 0x17c411e861313d2) (w 0xebc02881c8860f 0x434088821902e2 0x387c1b1837b0687 0x1af413386ef060e)) (q (w 0x2dcc53180ab0da2 0x1f0c3ba819714f6 0x27bc18789f30f7e 0x26841e283c712d6) (w 0xc1c1a183628157 0x65c53d8b730d7a 0xc1e4f7830f0eea 0x1c5c44385270b99))) (q (q (w 0xbec13982f913da 0x324c787434393c6 0xd0c490435385ee 0x1bbc183881306a6) (w 0x2c1c1bd87330da2 0x25ac055840506ee 0xf0c16e89f30572 0x2ae4d083c5078e)) (q (w 0x27ac17d8d551241 0xd4c345869113da 0xd0e1048ae4860f 0xc1e4f983071395) (w 0x2a14394863f0d5d 0x149c6bd892086a7 0x27ac4f48a731926 0xd6634386890d52)))) (q (q (q (w 0x1d1c4118f490475 0x72c36081110caa 0xb6c2bf8081096e 0x5d40b8827d13c2) (w 0x3cec1d3815d02da 0x26e43ba8a7b16e6 0x10464f7830f123e 0x2c1c38983591719)) (q (w 0x204c200840306ee 0x2a145c884110f7e 0x26844b58dc70e66 0x12dc2bf89e08823) (w 0xea435f815d02ea 0x248222fca7b16e6 0xd4c39a8de51506 0x1bbc376835913da))) (q (q (w 0x204c2008403160e 0x1044368845f0f7e 0xc3c4d0802713e6 0xd4e4c3896b13de) (w 0x279c1a9834313c5 0x20fa1a1c02713e6 0x1c1441288510476 0x2c1c20286a71a3a)) (q (w 0x268448f89e513e2 0x177a1a9c6890d0e 0x1a2411d43598b16 0x2a0c3c889ed0d0e) (w 0x1bb449082570e86 0x298c35e82670dde 0x1efc3e1819716e6 0xc3c15c891f13ca))))) (q (q (q (q (w 0xf141e3896b13de 0x3cca133c6d11342 0x2a9c761801f04b2 0x10461e283c7061e) (w 0x65c4288c470e09 0x19c44f5868f0822 0x2c1c1a9840513da 0xc3c48f89e513e2)) (q (w 0x26841e2896b13de 0xf0c39986d10e6a 0x2a842ad8d7a86a7 0x1a1c34489eb13d2) (w 0x1bb44908a8313da 0x3c4413383530dde 0xd0c1e187330e6a 0x27cc15c898713ce))) (q (q (w 0x156c38b4267804e 0xd4e1cd867d0c7e 0x23d4013830704cd 0x1aa44f6426780e2) (w 0x149c2ad8a730cfa 0x1cbc7a1871513c6 0x1a1c179441193ce 0x198c3ce808313d6)) (q (w 0xa4415387830432 0x247c4f2873507ce 0x19fc49042198be2 0x8ea179c9e706a6) (w 0x1a1c3448d1d104a 0x1af410c82f313da 0x44420886d10dde 0x2c1c1bd8379021a)))) (q (q (q (w 0x100c62981c906ee 0xae448f89e50802 0x210c566802713e6 0x1d3c53d87bf0f66) (w 0x27bc18783a90f6e 0x23441e4816112d6 0x99c10cc9871342 0x2342133c07111ea)) (q (w 0x29ec1d48161060e 0x268416e84030f7e 0xf8c192430791ea 0x5d44f08e67181a) (w 0x10043df8a7b0752 0x9c4f98987160e 0x1b221a9c3051342 0xbcc07589ed1e62))) (q (q (w 0x32e439983e3064a 0x27cc1a183530dc2 0x1b8420840eb804e 0x10042018377160e) (w 0x1edc53d8acd0f7e 0x234410c81610752 0x27cc4c3830701d6 0xc1447a89a1004e)) (q (w 0x81c03e40eb84ce 0xd140db81bb0e72 0x2c07380dd046a 0x1f210cc32b064e) (w 0x6dc0dd8207056a 0x381c00580e701ba 0x1ccc39a86c50652 0xf0c1e488d10432)))))) (q (q (q (q (q (w 0x27cc4c3826701d6 0x27ba03ec9a1004e 0x261c182830f00e2 0x2f0447a407192d6) (w 0x58442b8eea81d7 0x15fc36881168377 0x5d442089e11832 0x3b0c78687a702ba)) (q (w 0x27cc1fe89ef0156 0x22b41be88f51dca 0xf2446883c312d6 0x27ca055c9a101d6) (w 0x268407583c31cce 0x9c038807d0156 0x5742bf40ab930e 0x29744f08f0d022f))) (q (q (w 0x1afc25b87ab0e9e 0x3b0c3d388410da2 0x1ccc4c3896b1dca 0x3ac1e180ab13de) (w 0x25ac03e88ad06fa 0x23d44d0802713e6 0x11e43e6407d80e2 0x44402980ab89ce)) (q (w 0x15c42ee85df021a 0x2b3452e8a9f198a 0xea43db874f19b6 0x278421e89e302ea) (w 0x26e42db8cef0b82 0x23d448f89e713ca 0x5845c540eb8b0e 0x444026873a8433)))) (q (q (q (w 0x58462981c9021a 0x1d3c0cf829d0e86 0xde41d487b70ee6 0x26e4201840106f6) (w 0x26844b5891f13ca 0x1ad2026c1610b0e 0x86402642678c7a 0x23d44b580eb11a2)) (q (w 0x44402880aa809b 0x15c42ee85df021a 0x71c0e483af198a 0x1dd453d8ad9159a) (w 0x2ae0ba87bf0f8e 0x14c1d78add1989 0x434088873b00a2 0x3ae0ba81c70392))) (q (q (w 0x15c42ee84bb0a85 0x1ddc3ba8b251026 0x1f7c53e89ef01d6 0xdec2b187430452) (w 0x26e41bb8b0706fe 0x4dc4b5891f13ca 0x8664d08175087a 0x2043a182ed1ea1)) (q (w 0x27944dc81c901d6 0x3ae16e8175123e 0xa0417684610969 0x1e541148d1d0fda) (w 0x11e43ea87d70f0e 0x17742ef805909ce 0x204c1d78cc50ae2 0x1ddc3ba87b1164a))))) (q (q (q (q (w 0x2ac10c840501d6 0x278421e89e302ea 0x23442db8cef0b82 0x1341e383c9078a) (w 0x247c4f389e51372 0x23d44d082b912d6 0x139c3ee404d8b0e 0x15c41ad85dd078e)) (q (w 0x3bc41c2840508f2 0x175c592874d1026 0x1ddc3bc87750156 0x278c0ba8a5d1852) (w 0x33bc2e089e1087a 0x279c4f289b90b6e 0x2ae1be8587123e 0x2ac46883c90375))) (q (q (w 0x1f402688ad1dca 0x27cc4b5898700e2 0x319c47a89a1004e 0x9e1fa89a111ea) (w 0xf9a026c5030379 0x1b8439940719aaa 0x1efc53d8bca80fb 0x1b442938cb48157)) (q (w 0x253434c89ca81d7 0x108a013c0270377 0x8663598b61091e 0x202a14ec6d11be9) (w 0x8fc1ae42f38d56 0x5b479f423f8702 0x2e608680b8860f 0x17b2194c53b0bb5)))) (q (q (q (w 0xd0e2df832b97ee 0x1e4411d43538bd6 0x19f4211435b8e86 0x1af404b86c08703) (w 0x1e4404bc84d0476 0xec21c2c7430e96 0x1b5c35e43fd8bea 0x104641182290476)) (q (w 0x10f6048808d0e8d 0x25a22fc6e70e65 0x3b9447a4097904a 0x86627f82188977) (w 0x3412278c5ab0bd5 0x9a281c58d02ea 0x392a2a1c1bb07e2 0x2bd428145fb8bea))) (q (q (w 0x19441d5450382ea 0xa9415786668c5f 0x1ad4340895e8d13 0x1dc06046818d66) (w 0xd2c1a387308d8b 0x1ca63d18ce88dbf 0x17d439cc3191ac5 0x1dce07e81b68eaf)) (q (w 0x1c5a3c1cbcf1a05 0x1e1e1cb86390ac6 0x2a7a3ceccbf0d65 0x190421147dd812a) (w 0x1fb610685ea8fbf 0x2772413c38f1961 0x1002426ca3b0d22 0x1a444ed485786fe))))))) (q (q (q (q (q (q (w 0x1a2c4d748879472 0x267c34889ac915b 0x247e1bf88c691a3 0x277a490c4bd0f49) (w 0x1a644ee494d8d32 0x24f649e831692bf 0x25ae524858d1405 0x1c1a4f1c0891a45)) (q (w 0x1c7642884010e3a 0xf661ec83dd1285 0x34ba1eec6990071 0x18dc35a49e5960a) (w 0x1d043b6817693cf 0x1db634c88ce82ef 0x1dda4f8c6971465 0x1a3c51d4a399a0a))) (q (q (w 0x2a1652981c89507 0x2c16203840b0a25 0x24f610b80d51279 0xdec583c2ed0809) (w 0x240c1438a74965b 0x1a4c01c4a759676 0x4546368c769677 0x1efc08a873c9717)) (q (w 0xf5e3dd83d68e7b 0x199a3ddc0871585 0xf54467467b8cf6 0x2cfc1438b3c971b) (w 0x2f0624d85e09723 0x30a615982ab1cf9 0x109c29684a71885 0x311e59d89ac884f)))) (q (q (q (w 0x27623ddc2e30f75 0x2252343c6910d0e 0x2f4e5e988850956 0x2752636c4bd1aa5) (w 0x286265fc6990d2e 0x18ec3124a198d2a 0x340e65f8038998b 0x1c4c27f84550acd)) (q (w 0x3c0c01c45678e2a 0x37b66f688ea9ac7 0x36fe5ce8dbf1145 0x2e765ce8bdd114d) (w 0x22ac5eec691116d 0x3b94085889e9beb 0xa1471c4e678a16 0x3bae1f880389c73))) (q (q (w 0x3b22786c0950395 0xe6438a4ec9801a 0xc044334f0f8dde 0x19c44d64f1185fe) (w 0x3cc63468693135e 0x1a4c48186711201 0x19c45074f338d1a 0x3cee57e8d229e6b)) (q (w 0x27623faca230fe9 0x21f279ec6990d1a 0xe279fc89906fe 0x11b43334f439e7a) (w 0x3d2634c891c9e8b 0x27547a6c301194d 0x3c0c34b8f3d1d96 0x3a244844f4f8d32))))) (q (q (q (q (w 0x23740b189fe9d13 0x70e4fb81c29ea3 0x1efc1d582bf0805 0x3d4e3bb87750f62) (w 0x38727aac6991309 0x1927abcbcb16e2 0x722032c52f06fe 0x3b0447f4f599ea6)) (q (w 0x27340b588ce9eb7 0xb0c1638dd89ebb 0xf2c0ba8f53153e 0xb0c1638e009ebf) (w 0x180c2ff87029ec3 0x325664a89ae9ec7 0x1edc20182bd0755 0x163458f42bd8f8e))) (q (q (w 0x3d963198716963f 0x27864f0811512d9 0x1c7c39184811a79 0x2bc65788d2e8903) (w 0x1b1269ecc7d1001 0x2bc420246c585fe 0x3d9e03b81b895e3 0x427b4cc511e3d)) (q (w 0x219a008c009001e 0x17d45b14f6b868a 0xf0c15b4b6394a2 0x3dbe03c81b49edb) (w 0x6d27b3c3e51ecd 0x5427b8c5b101fe 0xf8c0db4f7381fa 0x60448e4f7581fa)))) (q (q (q (w 0x161c6aa4f77830a 0x2e8e5d18a3a9ef3 0x357a08cc7630231 0xc044f347638f7e) (w 0x3dee18084829abf 0x5fe0c1817f1251 0x60e0f981fb10e5 0x1c22194c4a70651)) (q (w 0x23827bec37f0a5e 0xdfc4ee491f923e 0xdfc40d4f7f92d2 0x3c4084f819286) (w 0x200a7c1c00d0012 0x3e160068009001e 0x1b027c3c1f3119d 0x29fa7c4c30f097a))) (q (q (w 0x29fe4998a1f138a 0x27f215bc077056d 0x6d27c5ca3d0b1a 0x1bda7c6c3e90562) (w 0x1a5c4d54f8f8736 0x211c3bf81cc9f23 0x3e560ed88ca9f27 0xefa6c7c5271b1d)) (q (w 0xa947644f978cfa 0x22127cdc2731f33 0x3332789c8f31e26 0x13dc2b24f9d90ce) (w 0x3e7e0ed8c528acb 0x26ba3dcc7b90d65 0x229a7d0c8b903f2 0x227a7d1c1e703c2)))))) (q (q (q (q (q (w 0x3e727d2c1e703f2 0x24927cec00f0dee 0x2496007800d0012 0x27727c2ca211f09) (w 0x24927d3c8ab0a7e 0x14fc438492593f2 0x177c7d384ad1132 0x223c0084fa98bba)) (q (w 0x22fc29f8a488023 0x233c2cf89de9f57 0x3ebe29888b49f5b 0x27342c68c2314b9) (w 0x219c5904c23930a 0x3ece3388e949f63 0x308e4ef8fa71845 0x3ed64cd81751409))) (q (q (w 0x3aa27dbc41d0ad5 0x2622754c00d0012 0x3a9437c4fb99cb2 0x58c4c44ea5921a) (w 0x314c52e88d29f77 0x3e0e46b8f829f7b 0x107423389310fb1 0x22e429889ec9f7f)) (q (w 0x229429889869f83 0x207e349881e9f87 0x2f9203fc2b500fd 0xd5473342b58c0e) (w 0xeb611a83ac97cb 0x359a69dc6011a75 0x81c6454d678c02 0x70e4dd81c29917)))) (q (q (q (w 0x3bfa3ddc1e30f75 0x76c0644e6783c6 0x1a0611b86808193 0x1a0210cce870431) (w 0x7cc64f468185fe 0x3a1e3d18fbe993f 0xe9a77fc2a91d91 0x33c42b44fbf8532)) (q (w 0x5ac47145698bda 0x26242ca88c89f8b 0x3f260ee88729f8f 0x3f2262bcc57113d) (w 0x27ea7e4cc5703aa 0x262a7e5c8d902d6 0x27624c3c9870a5e 0x293e5278a2f0d2a))) (q (q (w 0x3f364f485351169 0x3f3e51e868f1469 0x3f465058695139d 0x22427e9c69513bd) (w 0x27ca7eac0890d2a 0x26424f9ca150a5e 0x27f27ebc9930d1e 0x27ea7ecc9fb0d1e)) (q (w 0x341c6d24fdb8b1a 0x3f7653d8ad90752 0xea27efc4d50af5 0x3f8e1e68fe182c2) (w 0x108a7f2cdff0845 0x12dc432426584ca 0x3a7e2ca8e9e9fcf 0x28d27f4c69113a9))))) (q (q (q (q (w 0x7a443a4fd39fa6 0x315e7e48c571182 0x29044f6852f141d 0x261e4c389989f93) (w 0x163c73a8adb1909 0x3b3c47b4adb82d6 0x7942e64feb9dc2 0x3fb610e8ea08b9b)) (q (w 0x23ba65bc38b196d 0x22027f7cfa31f4a 0x81c79441f783ee 0x12dc2c3827a9e53) (w 0x229a13dc5850b02 0x81c0a841f783ee 0xf8c0074ff181f2 0x10c6778f67036e))) (q (q (w 0x23ba7f9c0f90082 0xa2c7904f959f2a 0x3fd626586cc9e43 0x34427fbc2070365) (w 0x207440b87c914c6 0x1aa43528cfa9a23 0x230267dcd110bc2 0x34467ca81f303ce)) (q (w 0x3e564cf81e711e5 0x23fa7fcc5b70afd 0x1ef27fdc9ab03ce 0x2f27fec91903ce) (w 0x16dc4704fff8086 0x1fae19087eaa003 0x2c1a801cecd0071 0x2aac2114b078712)))) (q (q (q (w 0x40161f890029557 0x401e4c886951309 0x22da804c6951155 0xa9c1d6500b8d26) (w 0x1bf2806cfb3176e 0x874116821f176e 0x300c54f422d8442 0x404633a8dfca01f)) (q (w 0x3eca809c6971dd5 0x1aca80acbb7054e 0xd14496472d8e5a 0x28b67f48a2c925b) (w 0x275a7f4cad5114d 0x28b6516868f0d2a 0x1b3a742ce8511fd 0x21c2073c0e701d2))) (q (q (w 0x23ca80bc1fb03f2 0x391280cc901190a 0x388c55c501b83ce 0x7cc408501d9556) (w 0x407e5b285c69023 0x60c46581f11101 0x23f40f389a88307 0x277434a8a3283e3)) (q (w 0x1ec41e58502a043 0x40960ef88aaa047 0x33de20b867719ed 0x1b3a7fac6e71fe9) (w 0x15ea190c32109b2 0x152c555502788d2 0x181c6a350298a8a 0x153481446478c8e)))))))) (q (q (q (q (q (q (q (w 0x181c30486ac9a8f 0x409e8138c34a053 0x40ae61a846d0af5 0x1aea5bdcb7b0e41) (w 0x2dc43604b7596ea 0x40c6894b719796 0x12ee5f284ba9a27 0x2d6c168802904a5)) (q (w 0x18d435a862508b6 0x52453e8e6297cb 0x7bc438502d8412 0x2fc426a8cc0a05f) (w 0x33062a28afb1a02 0x40c620e84cf1869 0x40ce0f581f510e5 0x22726a6c1291a99))) (q (q (w 0x8ac7f6502fa05e 0x40d63e488789fdb 0x2df281bc1cf1c45 0x40ee1ea90398da6) (w 0x35f27f6c2211fd9 0x385c5254d7d8316 0x306c60286caa07b 0x1a2c4ca4c058e2a)) (q (w 0x3242820c985207f 0x3b4c319862104d2 0x411610185e8a087 0x381a823cc012061) (w 0x3d0a824c8650bea 0xf2c785504b87e2 0x40be819902ea09b 0x2614819c6911325)))) (q (q (q (w 0x2e765ce8964a09f 0x11ba7e2cfc51409 0x1a2c51b446f8912 0x3c0c41e50518d0e) (w 0x41566858a2ca0a7 0x415e018802d0a45 0x1dd44fe87dd13ad 0x100c6ec87bf04fe)) (q (w 0x28f434889de9bb3 0x416e3458a42a0b3 0x2d045fd505d93be 0x1dd43df8777161e) (w 0x78c0ec887297f7 0x233c34888da90e7 0x16ec0a38a2ca0bf 0x1a4450e5061a052))) (q (q (w 0x5d42b8506393a6 0x419e044889aa0cb 0x201e52e880720c9 0x27f2834c103096e) (w 0x12dc474506b8d22 0x161c61188071a16 0x365c47c4c23939a 0x25bc50688b11db2)) (q (w 0x24046a788929b2f 0x3ea440e877f0d22 0x273a6a7d06b1b2e 0x79c4d64f959f2a) (w 0x79c4d14fa9941a 0x41be3488fa8a0db 0x2212343c68713ad 0x41c64e7899f03f6))))) (q (q (q (q (w 0x1a1a839c1fb1125 0x41b447b4687a0a2 0x41b67d48900a0a3 0x1f0456c8b0f0ca1) (w 0x3d745d08bd50f7e 0x277445585bb0716 0x15342a7854b0796 0x277c4e989cd133e)) (q (w 0x19462c389cf13ae 0x1ebc01c82fd1101 0x30f446588ef16de 0x100a5b7cee105ba) (w 0x2dbc47189b50792 0x20343e4877f0ea2 0x2dbe16e8ee1190a 0x1ebc01c82fd1111))) (q (q (w 0x3b3c1e58bfb1bb2 0xb7447b8a051346 0xe417e88929113 0xf2c5fd8dd90f5e) (w 0x2dbc4808a3d135a 0x16ec16e88891dc2 0x161c2a590290432 0x22ac0f588ce9113)) (q (w 0x267c2a7854b0b76 0x28325b7c9cf13a6 0x3b847854bfb8d22 0x7644694dd988c2) (w 0x2d046ec907591ee 0x229c0ea88eea0ef 0x9fc83b41d59196 0x24040ec88daa0ef)))) (q (q (q (w 0xbf401c81d520ee 0x40a410c85bb18ae 0x315e2c3854f0a96 0x3c2c17e827f0071) (w 0x1f8c1e581750432 0x28344d28ed911f2 0x161c62b8a1513ea 0x77c44e4c5796de)) (q (w 0x267c7ca895aa0ef 0x41e62e989df139a 0x17b283dc3f51ac5 0x2d942e7507d83fe) (w 0x41fe25c85f5091e 0x199c359863f192d 0x326c2448b0317de 0x17b42e78205083e))) (q (q (w 0x398c83f886509f2 0x420683d907d07ea 0x2df43df86d11fb9 0x3baa841c3cd17aa) (w 0x7647bf90859ebe 0x18cc7f38ae0a10f 0x421c38a87170da2 0x267c0ec908306ee)) (q (w 0x273447988cf1eba 0xdfc8414ae193be 0x236c51d897703b2 0x3b841f886911202) (w 0x420e13f8dd89fcf 0x3b543ee83051471 0x240446d809503b2 0x1f761e58ee12106)))))) (q (q (q (q (q (w 0xe47f38f0120a9 0x161c7318ae10fba 0x2b8483588d12102 0x1f762c390811cc6) (w 0xbf4341825505b5 0x40c44d83f10a46 0x1ebc13e80390102 0x37648418a9f1db6)) (q (w 0x24245158b4103b2 0x3214406877f11c6 0x3f144da8587147a 0x161c57087dd140a) (w 0xfda12ace632102 0xb3c38a86f70722 0x1acc31f86c3054a 0x2c0c5f786610cce))) (q (q (w 0x173c20f8c9b0912 0x95483f886509f2 0x95684083a11cc6 0x1b0e778810714a9) (w 0xe47898a531c4d 0x2214361896907e2 0x74c104820b1156 0x267c0ba83cb0bda)) (q (w 0x1f764ef89cd11e6 0x36fc5ea8fd51509 0x1b941ce4a2b82ea 0x99c388871705f6) (w 0x16ec49c8a2b0c7a 0xfc4104820b2052 0x28e63028e409457 0x2d440e98a2b1721)))) (q (q (q (w 0x28ae2dd85ed1272 0x28ac4fdc69513f5 0x16fc51c85bb1272 0x2b8657a8d049457) (w 0x28d2515ca2b07b9 0x1f745158a358d2a 0x418451c85bb1272 0x95612a85bf2102)) (q (w 0x1f7620b84190b8d 0x32d2515d0731419 0x7d44454af58dca 0x41226ecd0171162) (w 0x12e465f4e419a9a 0x390427c85c7091e 0xe841fa803907e6 0x390683d82550fba))) (q (q (w 0xf7276dc3f51691 0x4747034f1387ea 0x3f1628e85210c2e 0x40c6cb8d4f1845) (w 0xe842c385211f8a 0x308e12a8d0b1c82 0x123c3e48d650d65 0x13e483285c7101a)) (q (w 0x1a0c2c38c23096e 0x2732341c2552052 0x1a0c611c9fd0d22 0xfc45c88a2d11a2) (w 0x390478180390fc6 0x1f045ea468384aa 0x273c7bf90231a9f 0x1dfc15e8a9e9acb))))) (q (q (q (q (w 0x5d4832880d19b6 0x1c9417e803a857b 0x2b6413f88630072 0x5d42308c851e16) (w 0x27d201dc5871f52 0xdfc6a74c85a0a2 0x28344bb8a3b2046 0xe41f88d650d22)) (q (w 0xec7ca4d4f9e06 0x23441e58b911a9e 0xe417e8c411846 0x9543418f03145a) (w 0x123c80f403b9c82 0x2052341c4b90bea 0x370c2ef82dd0f72 0x23e44798875095a))) (q (q (w 0x1d446c247b98796 0x171c43684f90a0a 0x161c336848f0e4a 0x1f0453d8ae0902b) (w 0x1acc16e8c3d0f7e 0x161c3dc8175102a 0x1ea43d747b98796 0x20543594ae1895a)) (q (w 0x1ee417e81750796 0x27ec4e647b983ce 0xe45a987b9102b 0x1a0c59e8cbf1fa2) (w 0xee12a8e410076 0x1ee60ba8d9320c9 0x23446a7906f1f29 0x123c5f74d4f9722)))) (q (q (q (w 0x122434488e69acb 0x361631f83948d13 0x28d682c86831469 0xee01d89df04aa) (w 0x1a1a12acb5704c9 0x12dc3a942658076 0x19b45b28cc71262 0x161c52784b90bea)) (q (w 0x365e4cf83cb0ea7 0x1d4c34583cb135d 0x1d4e132803b1b2e 0x365e4ff868b1399) (w 0x16ea3a9c03b0ea6 0x2ccc83f86830c12 0x293c3a982650972 0x38c43042658076))) (q (q (w 0x1be051806e8ea7 0x140a051cf01180d 0x12446b445038f62 0x1c4430b86c8980f) (w 0x416a6e1c51d1ad3 0xee13289df0076 0x3c4c132cb6f0ca1 0x194601d85d320fe)) (q (w 0x174c1328c571111 0xec83f86510d0e 0x2d5c28a861e84cb 0x9942c186050c0e) (w 0x152c65142658076 0x19460ec90768c0f 0x107c2478607149d 0x99401d84ff0b9e))))))) (q (q (q (q (w 0x1a4451c8a1c84cb 0x9942c185bf13a6 0x2fbc52742658076 0xb7483d90788c0f) (w 0x273c34385270432 0x222613286830076 0x353c5b7c3f50071 0x222413286830d32)) (q (w 0x222613286831846 0x1a0c4448d0b0d0d 0xec27f85c7083e 0x107c303488984ca) (w 0x408c63f4607891e 0x199a62bc8f31f2a 0x1a2c5204c7f851e 0x171c3ee86069947))) (q (q (w 0x2224132803b09fe 0x273462b899e9a9f 0x22245164c57939e 0xdf41f989689c83) (w 0x177440e87c91672 0x267c45583cb03f2 0xb3c01c4fc5939e 0x1a6433382191fcf)) (q (w 0x161c7e29017949e 0x171c244848f0a4e 0x1554444826509fe 0x353e720803b1a9e) (w 0x39046a7901718ad 0x123c29385871112 0x13fc13285c70912 0x28d44ef403b8076)))) (q (q (w 0x2e8201dc2650076 0xf240f5838b04fe 0x3d7446788ab13ae 0x25a2132c99f13ba) (w 0xf2401c86c307e2 0x233c45588f304ca 0x2f92132c99f1eba 0x10c4444c6250512)) (w 0x2b9c5168a358c6a 0xec1d085c115d6 0x1743 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(16,14564114486),(18,60452784991338113027678348),(19,117660227911766),(23,127008760782983),(28,1425454),(29,9298253509369731407931),(31,65289410570967669760229511),(34,8966104026352293486731),(38,66498926925102680015872140),(43,119861331779735),(47,70124486732194071539032209),(50,299610809352780439751368302624),(55,500180370417051505902778155147),(56,626470506329994810984576155804),(61,139101711220815),(62,1139547611231649980),(63,130302598029450),(69,86871082655759),(75,8276139231400080858977336694308914),(81,9187577558973267247304),(82,9335142504913780293833),(85,11843327642267988451354),(92,117570471175457090184601610),(100,2535548817783202240660741470543901),(108,916177787583101432530488442964),(115,133605830647955),(117,1121528813869506649),(119,9335174030106943537182),(122,10884029392041627942946),(139,120960977616923),(140,118477903405421912725274630),(144,716156463526002742),(151,133605831155925),(156,53199119357155448965939336),(159,16107618358),(163,1135039612953878729),(179,136905372827849),(183,122407096840658888262115334),(187,1825580289944514897476308764278790),(191,8264983604474263158880),(193,85771571437601),(202,981886983952629915),(203,3383607),(208,123709488177312),(221,14362722390),(224,127008761258150),(225,539779337260333621221463228444),(234,711654513232576545),(248,125904685375521),(251,684626314707599393),(268,132505983983792),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(276,14905419600110310195234),(277,95117554827398),(278,74962367019223544285446278),(285,194620672491619),(287,11437526291494759424041),(290,10847144907794660253702),(297,819750800968704134),(298,73450766910246507417059532),(306,5030617003536286865877263337349152),(307,136905372541104),(317,542278793642921171429886263318),(320,10994736874783114616842),(323,1094503917570736158),(324,972895730301067431),(327,837765199746654346),(334,13651694059682269716535),(346,1094502817254269082),(347,71333560125763489681875089),(350,1866207013408481267291075471736863),(361,100067437764751),(371,118761684885527),(377,596758736313779134917015617704),(387,117570471193471488694116358),(393,11289668611578937106450),(394,11289920813158069854226),(395,11289920815357093109778),(399,9335151509361906786461),(400,1094498968694874259),(402,837769598330101906),(403,1089973376620331187),(404,12987052816778924777545),(405,1121521666641985696),(411,212523165492200682788326650029407069528578917757329434),(412,792729752825061391),(417,9187505493132287672477),(425,1121521666641625245),(428,12986944727088527679520),(429,262474119626695491017844785186),(434,9187577560622870356153),(437,75264598474127207284015278),(439,1094498968695120058),(442,571983915489858026226276548746),(448,9335137999114659856584),(450,4125806661722910743014263376384913609589063714),(454,114852565094406981989965883),(458,1121523865061089449),(470,9335169527061702738093),(472,9335174031210683580598),(474,9187577560622870315190),(476,29319808829428677921341469),(479,136905372827879),(488,931039717331005828323848421448),(491,2515266397298923014271456770277404),(492,6973711533059362496566),(494,1425487),(509,9335137998014946812064),(510,9335174031210683621558),(519,8670987639222433071242),(520,549957784193497929607120731413282958934050),(521,37783175050993312446734415),(522,14794739153262386675778),(531,3579060206902842753046),(535,846849518089030855946956030024),(541,599232500292505206097327055048),(542,122406174417886809864421391),(550,124523196739434889154707464),(553,8892398125847945208020),(559,1139544311153205436),(561,2028466290842674116885172300431366),(562,12175328513094859710474),(567,128657693294795),(569,73148646153823890047664332),(576,517249969260297448407461202620828797698114),(577,132504641470633),(585,8117553797862142460051),(599,1008885488952279121),(601,279803768724115271212572344337),(604,8966180598543021744346),(605,7896026205551489114135),(607,9335169527061703000269),(609,7505328435577908255056601729613842),(610,282280555275775397087943393298),(611,12470512453668838203410),(624,1089992620221554834),(632,139103322202272),(640,309521584070535900715809177632),(641,1032515439619671655611281924127),(651,134706416558269),(652,73752592532275843088703636),(655,1040450275608019079),(661,122408203798455938494070850),(673,14362820694),(675,1121521666105204940),(683,1121528813937426601),(684,1085467577432727686),(685,1121521666105114777),(686,12765628834750780497946),(690,9150593986187843231944),(691,75264635291046463315312792),(692,9150598488137263218840),(705,8412728729038313152669),(712,29319845736440270149992480),(722,9335137998014275797193),(733,1026944424931295389),(741,1135030266232520860),(742,12987016787981636984849),(746,1121523315976626377),(747,29319845686869884500394006),(748,1139543212648243401),(753,1139547611097555175),(761,16242262243),(763,15705358563),(764,16242229475),(765,8966176092743229816966),(771,1117019166257815752),(776,819708462119526425),(791,63145348290970494991996903881989120026),(792,13282160193960348811304),(801,1121530462063894697),(802,8486511180284925698087),(803,76171477306278366437531848),(804,1117024664621220008),(808,702645109115854879),(820,129207784546474),(823,13429734148749316948012),(829,1058458625931321514),(832,1121528812594897041),(833,76171292811814381907845338),(834,1135039063399170220),(835,1966314),(836,1085496717645291693),(845,14905473672996545216558),(848,940940819941210074808477777952),(865,19647258425742143007178777),(866,8892109854235006476430),(867,1117015867252736089),(874,13872496542212319518776),(877,13724918087124272185396),(878,2515308503280075497729613917339700),(879,139104060121269),(889,9335156008563756302517),(890,1582191371073917348503010435743750),(891,124806650757288),(892,1117027414004367540),(893,1135041812513841332),(894,9298276039463032750258),(910,8357145076113027251948350610014240),(916,5132066196709925290091024949665992),(917,133055739748507),(918,1139543211708489904),(924,1139544311555612853),(925,14351864145614343323654),(926,11843201539279130345503),(927,14499438098204019736582),(928,14647012050793696149510),(929,14315123789751604543522),(930,2312442300355490579888528234397714),(931,14942159955973048975366),(932,15089733908562725388294),(933,15089887040847405711394),(934,3449143),(935,3514655),(936,3547451),(937,102266997989527),(939,9335147005214604058805),(940,837768498281513018),(941,3481873),(943,13873000950870357991512),(945,1855580357618237472),(947,3449113),(948,3514649),(949,3547417),(950,10469367836),(952,3416349),(953,66497856869815823421882521),(954,3383583),(958,1121530462063755417),(959,3547423),(960,14499591230488700059682),(961,76473450484245344258850973),(962,14794739135668052885538),(963,1121523314298642585),(964,75264192600716640590979254),(965,990912324880752787),(966,3186983),(968,3187043),(971,2711851),(972,3383599),(973,2271877479334687806636249575604240),(974,8892389114798990229680),(975,3186995),(977,1085496717980950733),(978,13651153631026661179442),(980,1292586425543950368),(982,3547447),(983,10551893412126692425745),(984,3416379),(988,27808651527886044909617183),(989,2398346971400487747601),(990,711649014735487006),(996,3547457),(997,3187015),(998,2028448957264014187361744988487686),(999,626471110829865676385589756092),(1000,14647165200672710262850),(1001,3285347),(1002,14942313105852063088706),(1003,15052993570294320398402),(1004,8929215044004330766538),(1005,1044962120431968431),(1006,1135030266232520905),(1007,8892380107599735521449),(1008,1035926881885814886),(1009,123155906691105),(1010,3383631),(1011,8929282601297611768013),(1012,3481935),(1013,1094498968963309715),(1014,123709823328401),(1016,3187027),(1018,1089970077414260850),(1020,37782916796576829731733536),(1022,3449175),(1023,3514711),(1025,1080944184179867760),(1026,2842945),(1027,27808651527885493341773846),(1029,8560329705972183711912),(1032,47153494035810483368894497),(1034,15436824666),(1036,1139544862318362829),(1037,1116991675178483832),(1039,1053922586415644719),(1040,1026942225773822109),(1043,65288746582760457151651976),(1045,3579064710499651502097),(1048,1094503917571219669),(1049,284753715345052498618726211606),(1051,1139543212648358089),(1052,9150422813659485626426),(1053,4685796233235572398658551666794634),(1054,1094498417932353582),(1055,1860050425496748082),(1056,3416435),(1057,3449203),(1062,16644915320),(1063,9150548930945954291766),(1066,963853889651286094),(1067,11806461178467179749408),(1068,837756402579759239),(1071,11585118278274758623261),(1072,837771247530205330),(1074,1035946675981140168),(1075,1026919683100868776),(1079,837771247731761298),(1081,702640711069343775),(1084,11806208973589243494429),(1085,1139539913106604205),(1091,16242262130),(1092,72846340961481884616433862),(1110,16106774592),(1121,777500098112323837167787278395),(1128,1916992),(1139,132505983885488),(1140,1049465171511795922),(1149,1139544862318485692),(1157,139103322202328),(1158,1117027414004408500),(1160,819735405792378934),(1162,837749804301860922),(1164,80273610948672),(1166,80273610948686),(1167,9150404801458388541468),(1168,111830250545370408986271794),(1170,981883686357368922),(1172,1008886590141939808),(1174,139102986346675),(1176,9298240006267967611082),(1178,2150183021712667094620374800023562),(1180,8966203116541158547657),(1182,282270278373146871828672757766),(1184,1135006073687965820),(1185,819754099772031030),(1186,1040450275608092807),(1190,16912449583),(1191,9335174030111171870889),(1192,76473745663678469782593736),(1193,1121523315238314134),(1194,616566985867709920896671506464),(1195,626472924476876542457211945160),(1196,9003105606939157643476),(1197,309514329630174497402702397472),(1199,16643981359),(1200,10551785325185745502233),(1205,9298276025712023183453),(1219,9150593984536695742522),(1264,8043744286519219970071),(1265,86441406191729420733243409),(1266,10588822942266880737311),(1267,132506654736553),(1272,136354877866031),(1273,9298167937122211668057),(1277,126458467663951),(1292,15436914767),(1301,8634085111984552419361),(1302,1917158),(1306,1085494518286573769),(1308,129207985979596),(1317,1094495120471548102),(1318,16644964472),(1319,1966310),(1320,16108011694),(1321,2629919),(1322,1445673074652561430),(1323,11437373169657520209951),(1324,1292568831210160160),(1325,9150666047626010296409),(1326,10551947470165694996502),(1327,1139547610761887925),(1328,1292568830941724704),(1329,3449209),(1330,3088705),(1331,36574286156377732283760672),(1332,1094503917638443206),(1333,1026940026482163865),(1334,3088737),(1335,299615645461932312132019552281),(1336,36574286124865180886564896),(1337,12986944725439260139551),(1338,133606770196510),(1339,29319845686869884500393998),(1340,4464580488031405129753),(1341,3383611),(1342,1139547611231617208),(1343,594245071879327059109264850984),(1344,5829855740962542395422),(1345,136355146301543),(1346,1445673074652561422),(1347,614091710584585833374241325254),(1348,136355549855864),(1349,71032730754029767500349595),(1350,9039999100585275711690),(1351,11806425149669892284448),(1352,8855419025868775497821),(1353,86441553801713007995387935),(1354,708131022280062442320593084447),(1355,8855139778499468304443),(1356,131956831895610),(1357,1040450275608043655),(1358,16108011627),(1359,10551947470165694996494),(1360,1139539913106628796),(1361,1094477525801844870),(1362,282280554205729115229634494482),(1363,11437526296992653131814),(1364,11806479192865622130736),(1365,76473708761179824573808840),(1366,10551974489564368805902),(1367,851278747542053002),(1368,139104596893867),(1369,2629947),(1370,309514328670813196232205615135),(1371,995363693812990016),(1372,139104396075240),(1373,2028478672963555933725056765018140),(1374,1044962122311065775),(1375,1121523864993988761),(1376,1139547611231568050),(1377,19647258394216945615552526),(1378,123708548317337),(1379,1121530463808848073),(1380,15828256725347812728861),(1381,13688047119174080364604),(1382,3514721),(1383,2892097),(1384,1445708812874547232),(1385,1040450275608289415),(1386,309521584070549411513952895005),(1387,707150362641645626),(1388,3383643),(1389,279806791223248854758038175773),(1390,2842939),(1391,2580767),(1392,29319845682366284873023505),(1393,1134987379708313724),(1394,1139536065151107225),(1395,1139536065151606984),(1396,29319845722916825407553568),(1397,139103590367388),(1398,36574286156372784414244886),(1399,1044962122311344342),(1400,215421213946507966182341214239),(1401,19647073926779507122053142),(1402,9187573055923462799541),(1403,2810167),(1404,1292563883072208918),(1405,16980418780),(1406,2810143),(1407,26599578080272879938953242),(1408,3383639),(1409,132506923630797),(1410,188022327369750),(1411,11806461178465904492561),(1412,1139536064883155144),(1413,9150593984536427307062),(1414,972895730301067417),(1415,3416445),(1416,1117015865104793657),(1417,14315123807345938333762),(1418,16980418748),(1419,16107421726),(1420,1621353595046060072),(1421,925760),(1422,1966144),(1423,12987485177736650776608),(1424,1139547611231699122),(1425,1094504467595583658),(1426,3416411),(1427,2842967),(1428,12765664863547799822362),(1429,1139547611231748312),(1430,11806208971389213605905),(1431,139104395829424),(1432,1085494517078286505),(1433,9187573052624927908041),(1434,4464634531228745654297),(1435,1121529911972421813),(1436,11806353092076122865689),(1437,1425515),(1438,15436333086),(1439,15704768542),(1440,1134992872366907451),(1441,76171514204269013838307544),(1442,9298212941231439749181),(1443,524335),(1444,1425472),(1445,19647110820264355939139598),(1446,1058472916629209118),(1447,623997044361412295409798979800),(1448,15435685952),(1449,1884224),(1450,15436791894),(1451,16309330130),(1452,118211795427475),(1453,16174620839),(1454,8486340030308973068315),(1455,16711983288),(1456,132505715417264),(1457,133606770761902),(1458,133605831188693),(1459,9298280542513911234761),(1460,128657894260832),(1461,8892371093802672767112),(1462,129206173802669),(1463,1302574),(1464,284755830743754298146871984154),(1465,3383667),(1466,1445719259778662482),(1467,1445719259778662450),(1468,136351858475181),(1469,37783211994006760236449824),(1470,37783211921949166198521888),(1471,8412701704141611303112),(1472,3039543),(1473,7969898772231695442056),(1474,1135037413930401964),(1475,3121463),(1476,1855518784631537696),(1477,26296202859679909463449626),(1478,702630266581557309),(1479,2028404384168011861222355525255174),(1480,16308748318),(1481,13872496542762679066649),(1482,9298275992726473170974),(1483,16175169585),(1484,1117021357562339383),(1485,8265127720761850642528),(1486,1116992773347082297),(1487,1445688469694529562),(1488,4929222291516753944016038372499515),(1489,9150639005139001606187),(1490,69521647338553068435898568),(1491,6863008486290155315225),(1492,14020088512500852293692),(1493,3121467),(1494,7708108006276379231926934898696224),(1495,129207784136843),(1496,11806461178466844147744),(1497,42885047607325),(1498,13872496541113814548536),(1499,1139543212648317098),(1500,1139544862318485724),(1501,711635265403674654),(1502,13651108582383788974135),(1503,133605831123122),(1504,12986944725439192760335),(1505,309519768837001462063827255318),(1506,4612208486017445355549),(1507,139102986403957),(1508,139104060407989),(1509,11585073225236054728730),(1510,66195662330929307807113371),(1511,132506990731465),(1512,819684821075894287),(1513,131951059804241),(1514,11806479192865622130720),(1515,1135040155125456974),(1516,1693481561116835896),(1517,1080959577744744497),(1518,128653061644312),(1519,1035946125889290383),(1520,1035946125889290374),(1521,1135039612953886924),(1522,8892371093802672767158),(1523,8412728729038447386839),(1524,702630265642000443),(1525,118211594215559),(1526,1026942225639637192),(1527,9150670557827942875336),(1528,1026944424662982860),(1529,851282596235452572),(1530,123709823377565),(1531,1121521666642092236),(1532,1026940026280837319),(1533,128657893621839),(1534,1026942225236975816),(1535,69823878784448976383066262),(1536,1026944424931451080),(1537,1292583126337929242),(1538,75264635376617605148623000),(1539,70428083376767420421308561),(1540,9298280542513307254996),(1541,139104060383445),(1542,1094495670428213395),(1543,119311374540934),(1544,1094495120471548054),(1545,8412683683694915035271),(1546,8296213655892576140887563882840074),(1547,1094498968963555482),(1548,1139544861244612796),(1549,136905573990569),(1550,118211594494102),(1551,972895731106177177),(1552,819708462119526417),(1553,15705260122),(1554,120410617782426),(1555,10551929440923711389721),(1556,1121528813870096557),(1557,309504657042854804172140847118),(1558,1099011915513651410),(1559,1292566082363932698),(1560,1121520016703504534),(1561,139104597278893),(1562,1053963273782313164),(1563,16926990841650492131688462),(1564,11806479192865420607517),(1565,36574286084320138514333728),(1566,11806479192865622065184),(1567,12617969311018801094687),(1568,136905372786864),(1569,29319698144468883111936022),(1570,1026944424662892697),(1571,15704899648),(1572,16174096433),(1573,13873036977466138624049),(1574,931027632500050764523907579929),(1575,29319698112917294823981078),(1576,123617277192009961460531234),(1577,10551803340134145040406),(1578,68916704768357243251392650),(1580,12765709902292852490266),(1581,29319845736440270149648410),(1582,1139547610493149365),(1583,34760233285634986286137366),(1584,1139539913509396685),(1585,136904298954967),(1586,130306826453197),(1587,963817603619627039),(1588,1139544860908806325),(1589,76473745663674071132086487),(1590,104576695600647841765384221),(1591,16926990841650492131721238),(1592,9187573055923462799573),(1593,7564079388915934544008),(1594,26599578134303431016497166),(1595,10551929453568162258970),(1596,1085494518957400233),(1597,12987052816778052313120),(1598,1950088878576943126),(1599,71335294236807155785498762),(1600,1094504467595583690),(1601,1139540462862180509),(1602,1008926173902356513),(1603,623996742166823858302160109778),(1604,1139543212715376813),(1605,1026944420635943057),(1606,792356585258758941641344991264),(1607,309517654212968340240143351840),(1608,136905372336297),(1609,1139539913106366621),(1610,1139539905858052160),(1611,797232803033186448),(1612,123709756276893),(1613,130307229155533),(1614,1121520016703463627),(1615,4612122915974116999197),(1616,118761685926023),(1617,136355548954703),(1618,1121523315976634537),(1619,9335137998015349260457),(1620,1026944424528674976),(1621,1121529913046130869),(1622,8929206035155875692742),(1623,8966176093294126874824),(1624,65288783476248604570755208),(1625,15101296729),(1626,1121530463808970968),(1627,299615645461891771488432029721),(1628,1139547611231781084),(1629,8670879545684550647964),(1630,132506990272683),(1631,1884207),(1632,5132063719016052093979966962327752),(1633,1711502556964552764),(1634,1121523314097201318),(1635,9298276039463033012434),(1636,1103507267192979656),(1637,36574286156395326617550880),(1638,8966135553199758000274),(1639,9187514500331140169928),(1640,851282596570955932),(1641,9187514494833447813320),(1642,921139219441970303187357958226),(1643,132506990256273),(1644,1121530461929537689),(1645,3514715),(1646,1058466323049701515),(1647,8929264583050610270409),(1648,1139544312226996437),(1649,8486515702034347999432),(1650,1062978719844090060),(1651,1697892797673570336),(1652,76473745632148873740386504),(1653,1139544312227045589),(1654,1139544311555875029),(1655,1139536064882999453),(1656,15101239456),(1657,132506990280809),(1658,8412701696994047139994),(1659,9335151508814030446797),(1660,123708816728209),(1661,36574175444400737622622240),(1662,72846488039968136470396960),(1663,1085497268340605103),(1664,626472622208501129055070486728),(1665,1884334),(1666,1032515441575152628765896966170),(1667,134156726722611),(1668,1062978719844114637),(1669,76171514199766513923948765),(1670,14020088509751536091179),(1671,86749319432977109074837529),(1672,86871888371745),(1673,1040449725516537879),(1674,9187573055923462873301),(1675,36574286124867380446691360),(1676,1292583676697788442),(1677,8265136760399987286172),(1678,123616834470152191827386402),(1679,1292568831210225696),(1680,93696068076206599713513494),(1681,10551929453568162258958),(1682,819750800968704143),(1683,297140974714950986839901093940),(1684,1540340479806816278),(1685,284744042757759830836367278102),(1686,1139544860908806301),(1687,11437373169657520111647),(1688,76171292834334579537576138),(1689,57128423418805974448898184),(1690,517249969341432039186687935647780430217282),(1691,9335137998015014060236),(1692,12617969311018800898073),(1693,277331515939597768003812868140),(1694,1544764912113598486),(1695,10551893412126692392977),(1696,132506990485703),(1697,2271889873848535090615370251567138),(1698,86865713946639),(1699,76473450457222097026097367),(1700,1878069771875745852),(1701,9187564043226314358984),(1702,1094493471136538771),(1704,9335137998015148269772),(1705,12765709898993713274909),(1706,1139543212648267957),(1707,9335169527061367455956),(1708,3121495),(1709,139104597450925),(1710,132506654941360),(1711,132506654679185),(1712,1044962121573015718),(1713,1917102),(1714,74962293182703810289180872),(1715,277331515939561726010775109666),(1716,75264635376620353927921863),(1717,851282596369686674),(1718,846853145309220565352855535686),(1719,12987052816778589241376),(1720,1666456664415027250),(1721,1089990971155439762),(1722,1085494518957547718),(1723,1085494518957662409),(1724,3039575),(1725,1121523315305160857),(1726,1058466873409265803),(1727,1058466873409249419),(1728,1085494518957547689),(1729,8264934055531237351455),(1730,1121528812863414441),(1731,12618090910408166268950),(1732,5903674262249538740366),(1733,12618090910408166268998),(1734,309521584070535900715876286496),(1735,12618550336945597931607),(1736,284753715345052483775252078606),(1737,1562782060006162458),(1738,1139547609419415733),(1739,16107913306),(1740,1139547610225057952),(1741,16926990841650492131713038),(1742,1139544312226742453),(1743,8892375604000712196296),(1744,76171514204269013099806900),(1745,111611974123661),(1746,12765561280206010277917),(1747,116009685147786),(1748,131953609793590),(1749,126456051933238),(1750,15704965174),(1751,12214255663),(1752,120960977551507),(1753,29319698112935438443741216),(1754,6715331001493094449206),(1755,1013428126947156118),(1756,100067235717174),(1757,12215238710),(1758,4612122915974116933661),(1759,1116992773347090489),(1760,74960116147105199498666038),(1761,75264635376620353927962834),(1762,1094503917571096746),(1763,1139544860908757149),(1764,14020088505352482938909),(1765,126456051654710),(1766,15436529718),(1767,819740897712545809),(1768,128655074910262),(1769,123615100291544634567647238),(1770,11806479223652350337056),(1771,117269494144196338226946082),(1772,1008889889078911009),(1773,1026944424595751069),(1774,122105197422654854925770786),(1775,128658296979510),(1776,75264524660127665212891353),(1777,1121528814138876109),(1778,139104395591853),(1779,1044962122311000233),(1780,73450914551760238665187532),(1781,601707171482019217629267410998),(1782,819741997224288271),(1783,132506990387373),(1784,10551947455322220896270),(1785,9335079442422691332250),(1786,15704719384),(1787,5050894460773731803735194545209366),(1788,972895730300936330),(1789,132506721837201),(1790,132506990272685),(1791,1040450275608436886),(1792,19647258443765338347929626),(1793,98416425255046),(1794,123709823377553),(1795,8966135548799832473746),(1796,1094498968963571890),(1797,73450582456316567458594962),(1798,8523413684433464967302),(1799,11806208973588706598929),(1800,69823804979450584575099014),(1801,1040450824424702118),(1802,8412701704141543784598),(1803,8523422700980582056135),(1804,76473561110659443088392348),(1805,544759813427198308464242081834),(1806,111829918476942290041921591),(1807,11437499272096421175334),(1808,120406858768467),(1809,128107534688406),(1810,9187577545776375971992),(1811,96718677547955175890878481),(1812,1058469622188712090),(1813,1121528813870399654),(1814,981834200615673881),(1815,837756402579128347),(1816,12483174458),(1817,8855274911783164182555),(1818,16107962464),(1819,12987070831177165439005),(1820,1085496717980688557),(1821,1134986279256858705),(1822,26296202859679909463449614),(1823,702640713217220636),(1825,810742502202261534),(1826,98967590600768),(1827,9298276039463032791218),(1828,136351858450599),(1829,1040455773099180166),(1830,1094503917571063974),(1831,1094503917638443174),(1832,995415378779332754),(1833,139104395583661),(1834,1139539913509134509),(1835,1139539913509036205),(1836,8264979100320718872634),(1837,1139543212648366256),(1838,123708816752797),(1839,8966153565944704819334),(1840,1139547611231781052),(1841,1135028616763613340),(1842,9298172442926029996188),(1843,2398328957001978265617),(1844,6457072074813548388382),(1845,1008925627905581208),(1846,990912328639144093),(1847,1085496717980590253),(1848,990912328102027403),(1849,1085497268139139241),(1850,12987016787981905813536),(1851,133605831221461),(1852,8892141388778314014750),(1853,65289410570967669760229521),(1854,1121528814205984944),(1855,15772459226),(1856,10603585566),(1857,7490215850328657715346),(1858,128658296782878),(1859,76171255918323485374070989),(1860,9298140884736309698590),(1861,1094503917571219657),(1862,702614872478982169),(1863,9150666051479267508390),(1864,1121523315976298665),(1865,12802603403636021887036),(1866,8707921672960638042284),(1867,5030631863957386563715866889134251),(1868,8043744303020015943879),(1869,73450951463264431780536494),(1870,1121523863249158325),(1871,114852565094406981922807837),(1872,9298240006267967209642),(1873,132506721837223),(1874,9150688575523980214422),(1875,6715326496793754263686),(1876,1026919682631073959),(1877,9298249016208954138736),(1878,9150566931049000927325),(1879,9150404784419448447030),(1880,1099011914909573335),(1881,1094495120471548039),(1882,990912328102273181),(1883,711637464695160861),(1884,8412710711340798935190),(1885,1044962121572728967),(1886,1878064824006230066),(1887,1094501713648107550),(1888,1040418382992457758),(1889,11437499272096421175318),(1890,1094495120404078731),(1891,1053941280395296874),(1892,1026919682631098536),(1893,98967590600782),(1894,15705358383),(1895,981870484633411611),(1896,86446239585456102966550542),(1897,75264524642109965081100456),(1898,38884340828257813667862648739894386702),(1899,1139547611231748280),(1900,1008926170479853643),(1901,1302592),(1902,963853886832238615),(1903,1008905284121591904),(1904,711654509138894875),(1905,6862891406993494630427),(1906,963870386016215063),(1907,8966144560948835467414),(1908,1094502817254269129),(1909,1499182),(1910,7969961829223145488518),(1911,1139544311555645621),(1912,11806208974138932191257),(1913,777516413555760094553181634604),(1914,9187311814154826997899),(1915,15033172015),(1916,10588994098295986184221),(1917,126458870366255),(1918,13282160193960348950568),(1919,1067478468093370536),(1920,16711983320),(1921,1916975),(1922,837769598330101899),(1923,1121498023584800846),(1924,123708548309145),(1925,27808651491857247890653210),(1926,10551893420373096783894),(1927,1139547609419391129),(1928,8892357563211104788625),(1929,1302607),(1930,14905473674646081077292),(1931,15975317252734481530905),(1932,122408351372412926619615298),(1933,11806461196059701379097),(1934,36573843362462369485094960),(1935,123315045737123898500644930),(1936,1058470171944280203),(1937,10847144909444330348550),(1938,1085496717511073962),(1939,10847144907794660253719),(1940,56825306493165181198278795),(1941,1666447868389384290),(1942,1288112508703596570),(1943,557110800890329562071922311200),(1944,139104126238767),(1945,1139541008456212510),(1946,9335119983616369492064),(1947,139103321694361),(1948,139104396075184),(1949,12654858277971051143182),(1950,1966127),(1951,9150404794861318774800),(1952,1121530463808970936),(1953,1966254),(1954,1062978719373934731),(1955,104576695519583047600529439),(1956,80273610948655),(1957,9187573052624927580329),(1958,9335137998015349203089),(1959,1139509673315147823),(1960,8855419025868774957083),(1961,86742825904327641916506138),(1962,12482723887),(1963,287236849089221411937397956634),(1964,160950341171321142648986877966),(1965,711631420401696798),(1967,37782289463144991374442527),(1968,19647258443764787920977935),(1969,206716307021912),(1970,1121528813870317752),(1971,76472675437228434505547921),(1972,20771215915288153484462613428554760226),(1973,1103507265045233832),(1974,8707655931444491026493),(1975,66498483964537087903039633),(1976,66196547657538609962229900),(1977,55617266144289887205113992),(1978,76472675473257231524511897),(1979,986374640459890766),(1980,1139543212647948381),(1981,132504641413265),(1982,113643491624268673533354039),(1983,1116992768381034553),(1984,74960116241692341310070841),(1985,810742502202245148),(1986,1080962878159519856),(1987,702614873418768417),(1988,111829881506892948957519927),(1989,9298212975316300472413),(1990,5111711970866114490478215791067284),(1991,9187500967539676381337),(1992,15435563055),(1993,1670852505929695246),(1994,123155906150433),(1995,1139547611097522381),(1996,1026919682966642856),(1997,1049464069583937707),(1998,73450656238788712510881960),(1999,10551974491763392094230),(2000,1080947480969617441),(2001,83569393541151),(2002,711652310518341665),(2003,1116976276981882958),(2004,1053965465220816927),(2005,9298275989428407902297),(2006,1134992874514653262),(2007,8486186877131357364311),(2008,626472924476817994559859818664),(2009,76473450479738993033724076),(2010,9298140900131283918875),(2011,9150593986187239162008),(2012,8265123232005697019962),(2013,8043618117555973234715),(2014,86446239585456102966550550),(2015,11585046203638290464813),(2016,8855401009271242760281),(2017,7896044216647773003834),(2019,8043618171438351753274),(2020,9150666047630171045977),(2021,8486484144393913065499),(2022,8486466127797655748697),(2023,138554170458236),(2024,15436873824),(2025,16913318012),(2026,1035907084434268175),(2027,128658297012282),(2028,128658297274458),(2029,8486484127351483146333),(2030,8377239354492949303023205873852442),(2031,1094495670428688586),(2032,11584825526706189361181),(2033,11585118260681968443421),(2034,69823878770938177635582102),(2035,11879669806),(2036,3083235781339124453842149225766936),(2037,981871590654828571),(2038,9298240006262598221958),(2039,86871619936289),(2040,55616380669045303061651592),(2041,5132014178744612506526785484234889),(2042,1139544310817661106),(2043,56825306493165181198278796),(2044,1139531116342124698),(2045,1035914782559707169),(2046,5829828728713110102049),(2047,7416311777693990502540),(2048,9335169515515353694236),(2049,15705358510),(2050,15705358519),(2051,15436562490),(2052,10201391128),(2053,128653061382168),(2054,626472622208528154501192302766),(2055,225329872859625162811017216014),(2056,132506923163821),(2057,1499239),(2058,76473450479738993235148974),(2060,104580717184511244448808986),(2061,6641602578036832870431),(2062,5132063720829809803324328857206934),(2064,16644882552),(2066,684590028676145183),(2067,1053963273782313099),(2068,1974501),(2069,990912328639283339),(2070,41377150551479012773752150068397547671),(2071,702645114417717281),(2072,1094503367077224661),(2073,128655343345722),(2074,15975173134247602159645),(2075,1049456924167512223),(2076,309521584070553915114385768480),(2077,309521584070553915114117136413),(2078,601708682971479263127449272524),(2079,131953878229050),(2080,16107651130),(2081,9187564043226314096814),(2082,1013430876934234265),(2083,73450877644759643230740680),(2085,1966263),(2086,309512818472836928721450778650),(2087,15704997946),(2088,981871586695659553),(2089,1094503367412613294),(2091,118761685377159),(2092,16913350780),(2093,138554572243023),(2094,16913399932),(2095,15704752156),(2097,1917157),(2098,12765561280206010277919),(2099,9297807599670978142223),(2100,63776408315763146707173407),(2102,1053965468711075873),(2103,1053965463408877599),(2104,123154966626337),(2106,8043492070646436339745),(2109,1917087),(2110,123709554942109),(2111,76171292811814381706494108),(2113,3205006987011381251101328037863471),(2114,55312968343251016309014559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x315e4e6880711e5 0x22126a7c20d0bd9 0x39064cf88f303c6 0x23a25d0cba10d0d) (w 0x304a7aece2320d2 0xf247854fc58866 0x235476c827f02d6 0x12dc15e427f941a)) (q (w 0xfc409380390a42 0x2b642ae83aa824f 0x3dfc20087bf14f6 0x3e541e48265024e) (w 0x267c46789d711e6 0x14147ee41279dc2 0x100459787bf0b92 0x25dc449837f05fa))) (q (q (w 0x3ea41f883c915c2 0xe450688db1476 0x23447818b910d22 0x308c2c38ee1024e) (w 0x49e83d8ba10076 0x269446a81d911f1 0x49c34342659a22 0x28d48148cee824f)) (q (w 0x381c07186ce857b 0xaf4516455d8a42 0x49e343803b024e 0x71a15ecbfb139d) (w 0xbf46ae489395f2 0x3e408e815295c3 0x108c1f98e1095f3 0x18242478ced07ea)))) (q (q (q (w 0x2cbe25c85f5128a 0x2e861fd90371571 0x2cbc5fdc3f51a05 0x201a708c03b024e) (w 0x10c425b85230206 0x2e4212ac28704aa 0x293c2118ab91eba 0x16e4575842304aa)) (q (w 0xec1d085870b7a 0x1a2c79a84b89db3 0xec76c89cf1fa2 0x108a76cce11024e) (w 0x18242478ced04aa 0xec2c384b90bea 0x49c5978fd084ab 0x3f4279ac03b0b82))) (q (q (w 0x3b642e08f3504aa 0x172276cc1270076 0x12e42fa848f19da 0x3d763458a0e9e6b) (w 0x33bc7e889cf1272 0x2cbc5d08a4ea02f 0x2e8601d89f915ce 0x40c4b6837f1125)) (q (w 0x704291823d0512 0x27ec50185f50862 0x17045d088f71d9e 0x27344d189f515ce) (w 0x49c01d8ed913f2 0x2e8620b8d1a93f7 0x219427c86070b91 0x49c01d8f351742))))) (q (q (q (q (w 0x1b2a303c9fb0ba6 0x8e4302860b064a 0x25b268dc3f319de 0xa2440e810318fa) (w 0x39d41828523047a 0x27fc36584310382 0x19c439389cd19de 0x12e42fa82550c12)) (q (w 0x274a12ac03b0b0e 0xf8c37b4a199432 0x404417d87cf19ca 0xe433885a51e72) (w 0x1d0a63eccbf149e 0x31f46774e75870e 0xec2e28a1918fb 0x27ec3038e1104aa))) (q (q (w 0x13e42e44255824e 0x181e57388651aca 0x12e430383fb1741 0x3cd2303c67115d6) (w 0xe843038a4f0bda 0x9540e981270076 0x170450490168c0f 0x27ee093803b0c0e)) (q (w 0xc040ad8dd903ed 0xf9437b826f04e2 0x3ce43e783e30362 0x339451c84230b4a) (w 0x17142e981d30ce2 0x353468d41b18b86 0x32c250cccef03e2 0x9b472488670086)))) (q (q (q (w 0x1b2c3f18fef14d2 0x10c431386790e4e 0x74c25c85f5165e 0x3ff2597c41b0ba6) (w 0x2cbc5274d1b8136 0x181c0d883a11432 0xec093825513f6 0xfd41328400824f)) (q (w 0xf2401c8fdd0f7e 0x269446a827f02d6 0x30120d8c6e113ea 0x366481686cb06d2) (w 0x2b9c31c8e230bee 0x1b843888f0114fa 0xd1c091839c84ab 0x3fd430b8e190a46))) (q (q (w 0x29f41f9886f1642 0x35343708c1b0e22 0xfcc43786ca84ff 0x1b846a6827f0bee) (w 0x1bc115427f94fa 0xe7456983f1180e 0x240a037c4910422 0x201c460890115b6)) (q (w 0x23dc76785d686d3 0x315c0628bd306d2 0x148c081814b0292 0xe5c4378b210c2e) (w 0xf9c1558ab100de 0x172470c8491068e 0x370c25b84d909f2 0x6c42378c1b0c66)))))) (q (q (q (q (q (w 0x1b843888a7d06ee 0x95413f81950b0e 0x1be1d0803b024e 0x23dc47990831201) (w 0xaac012808b1daa 0xfc41f382110072 0xcfc24883c3072e 0x172470c830510de)) (q (w 0x219467686cb09b2 0x29f42c3806f0bee 0x2e8413f86e11836 0xe8401d812704aa) (w 0x9541d0827f04ca 0x2182012c03b024e 0x17dc47486cb09b2 0x9467786391c46))) (q (q (w 0x1c447808a7d0742 0x9601d81270dc2 0x2032037c6e106c9 0x15c446088ef206a) (w 0x314a0a4cee1100e 0x23dc0d8c3c91a3e 0x73c0a489a311a6 0x388c6cc810303a6)) (q (w 0x1c44780858715ce 0x52653e83770dc2 0x38645fe83471975 0x1b841d081491742) (w 0x13e425b8a7d1e02 0x37640fb89a48293 0x33bc31e8a4e83ef 0x9403788e90292)))) (q (q (q (w 0x1b843888f0114fa 0x3832012c03b024e 0x10c40e085230066 0x1694211406f8bea) (w 0x49e3388a390f9e 0x2b9a0a4cee10751 0xee446742558a96 0x15cc76888d1093e)) (q (w 0x204c3bf8ad92032 0x99415e85dd103a 0xdfc67e427f9dc2 0x9fc50189a312da) (w 0xb741328aab0972 0x161c1fa83f10432 0x2e841d08aeb0a4e 0x9fe27f85c9091e))) (q (q (w 0x35921b2cf87133d 0x3c0c1b4cba11e6a 0x9542e4827f0072 0x9427f83a115d6) (w 0xb4401c427f8076 0x28b478182190c4a 0x418c6778455089e 0x11be13f80250076)) (q (w 0x17142378a391aa1 0x9fe012803b04fe 0x26ba237caeb04a9 0x9fc3434607952e) (w 0x1f3c79a8a4e8f9f 0xe8401d846f04fe 0x3a2c527446f804a 0x1a2c510456b8ad6))))) (q (q (q (q (w 0x15ac535886193a6 0x9fc01284ff0f9e 0xec23785c50b82 0x11be6df840484ff) (w 0xd041f382ab0431 0xe841df85f71642 0x123c01d86e11c32 0x9fc2a684ff0b92)) (q (w 0x12ac7d0456b804a 0x1f3e2ee85db06ca 0x3b840a48d070ae1 0x204c56c881d0ea2) (w 0x15ae2b586868293 0x862437c16b1fb9 0x234c0f68ae905ba 0xf0c4fa85870a4e))) (q (q (w 0xec37084ff1c32 0x9fc2aa88af0a9a 0x20324fdc9a3004a 0xf0c2b789a91e2e) (w 0x2c5425b837708c2 0x2d5c5af8a1d1166 0x33bc50489f913a6 0x153401d85870ad6)) (q (w 0x9413f85510aaa 0x1b3456487b68ad7 0x3b7c13e83410756 0x2ae431f866716da) (w 0x27e60b583c30dc2 0x12a4214862d0899 0x100468e813b0fae 0x3cc4fc8a0f0806)))) (q (q (q (w 0x1efc3b7819d01e2 0x26940b581eb1fba 0x273c45888d51416 0x149c50389bd124e) (w 0xf0c2aa86e10a9a 0x5ac6c98da481e3 0x7440e98ae91196 0xc0c147809900d2)) (q (w 0x15c3dc80ef059e 0x9f41a086cd096e 0x199c5b682dd0dee 0x2ae479c863f0cc2) (w 0xf0c37085270742 0xb940fc8ae880af 0x21bc44e88cb11ba 0x204c0a483f50072))) (q (q (w 0x149c07880570f9e 0x15e1e185550dc2 0x2ce41be83f112d9 0x207417287c90072) (w 0x27ec3e78ae913fe 0x7b41e185271346 0x27d42aa88af11a6 0x11dc247848900ae)) (q (w 0x1b8427f8e190b92 0x161c01d856b1e6a 0x15e012827f0a9a 0x15c2e28a3919dd) (w 0x9413f85510ad6 0xfb482940258076 0x172c7318025209e 0x227c0f588c08077))))))) (q (q (q (q (q (q (w 0x277a02bc1d50ca2 0x2fc45d24069971a 0x338a078ce7f1aca 0x3c452740f389f2) (w 0x398c2e5803b20fe 0x238c0ec89b481e3 0xb3c65f883c8277 0x333c5fe866711ce)) (q (w 0x3cc2e7848f1e02 0x1534731803b20fe 0x28a0a4c5cb01e2 0x173c2478149151a) (w 0x41fc66780f317fa 0x3c42a68f010076 0x413a01dce630b96 0x3c66b1802507da))) (q (q (w 0x342a079c025209d 0xc043ac4149a052 0x91c662419d85fe 0x10dc127862683ab) (w 0x16ec51a900683db 0x401a13fc98f0b06 0x3c401d827f0d06 0x944c2903f004a)) (q (w 0x340a214c3ed04ff 0xfac2c185bb00de 0x10a413f80f11472 0x219201dc03b0b7e) (w 0x340a13fc4f909fe 0x3c401d86830852 0x28bc12089788077 0x8f4081889281e3)))) (q (q (q (w 0x17d421881c10a46 0x2b0c044887e8483 0xf0c16e82fd0206 0x263c0938f39203a) (w 0x41041fa88ed130a 0x23b40b181d90482 0x26641bf898907ea 0x23244b1898507ba)) (q (w 0x1dd43b141279302 0x58c4b0807f017e 0x23b47308ef520ae 0x38941ce8133041e) (w 0x74c81688a5039e 0x11644748d9909b2 0x190c38883771c46 0x49c3708b3314fa))) (q (q (w 0x16f44b189891302 0x263c12a8ae70b72 0x261481985c11192 0x3c5a03fc0250076) (w 0x229440e83c306fa 0x13fc2aa85dd1c32 0x23240f985870a4e 0xda481f41279316)) (q (w 0x9401d8985131e 0x73c13f85c8839f 0x1fc01d8ba11e6a 0x24e481f41cf81e6) (w 0x944c78cef130a 0x263c63e42418076 0x73c120803b0b8a 0x1ba0e7c02501e6))))) (q (q (q (q (w 0xaac79c406f9d16 0x19c473086df07ce 0x2e840938a7d0146 0x40fa051c9810dc2) (w 0x33bc2a387110c7a 0x258c4c780a30b8a 0x3cc0e783fd0dc2 0xec012898500fe)) (q (w 0x1fc1f68d6280ff 0x3ce10285ec8147 0x18241f6806f0845 0x3cd425c8ced0b7a) (w 0x49e03f803b0bea 0x73e46081ef10e9 0x49c03f83ed1a05 0xd944e741278146))) (q (q (w 0xe40378cbe840b 0x2c5467780a307da 0xec093807f07c2 0x284c0f389068077) (w 0x25bc0f388ea80df 0x28e37b8fb080ff 0x49e4cf8b4b11e5 0xec120c3f107b9)) (q (w 0xec1f58025130a 0xee43981ce804b 0x10ea0e7c1d30bd9 0x956012886504fe) (w 0x217a1b2cbd713b9 0x337a1b4ce9f1756 0x2ea2214c5bb0b06 0x29da21dc3a91756)))) (q (q (q (w 0x177a226c49f092e 0x1dfc40981c90936 0x11342b9880d15b2 0x20411e82da889b) (w 0x10140e5836105ba 0x125e3e4877f0f5a 0x255a12acc0104a9 0x12ec47544a995f6)) (q (w 0x9bc7ce44bb9dca 0xabc38887170dca 0x3c0413381670c7a 0x15ae57e851284cf) (w 0x18145738bf704cd 0x16e42de85ab12b2 0x18f457342678dc2 0x99c2a68f010e22))) (q (q (w 0x38f447942678dc2 0x36922dfc9cb12d2 0x297477145cb95ba 0xd2c37d45cf838e) (w 0x6d2302ccb51eca 0xb9c2ba462d80ea 0x10a62d6842885cf 0x2f52321c34b0739)) (q (w 0x383a328ca9f14a6 0x17b2341c161150a 0x1d8e10686fb8a9e 0x1c5c38a863d1991) (w 0x108c37887f48edf 0xd6625283588f9f 0x225a3fac1610391 0x35c3e6486585fa)))))) (q (q (q (q (q (w 0x32c3e640d789d2 0xacc0dc44f389e6 0x21be33f8dee8f9b 0x92431b839300bd) (w 0xe4e3768cb480bf 0xabe1df82af1881 0xbfc439c6751cf9 0x4f406581c691cf)) (q (w 0x1a644ed40cb820a 0x255e1fa810592ba 0x272e0f3898f920a 0x2f20d6c1ad0179) (w 0x3ffc67749f98286 0x2866346895c93f7 0x17aa4e5c9cb1361 0x353c44b4a1d8b82))) (q (q (w 0x2b9c46f855f03de 0x272c5088a230b82 0x1a2c4ed4a219362 0x78c7848904945f) (w 0x288c0f788df0b76 0x225c4d889cb1422 0x24141fa8a18946b 0x288c64588df03b2)) (q (w 0x28d44d889cb1422 0x18a41bf8f1c9433 0x1acc356897b05ba 0x2914622848f07e6) (w 0x17b429383d50ac2 0x24145108a4703a6 0x28fc64588df03b2 0x288c4e58a111432)))) (q (q (q (w 0x17aa50cca351362 0x272c5088a2183a6 0x77c4c749cb9432 0x263e4d889cb1176) (w 0x272e03a817b0369 0x309a2f7cc450bdd 0x229a50cc5351a1e 0x4a448c4a3583ba)) (q (w 0x15ac0e64a39825a 0xc3c0b08b8a94ef 0x1f7e3ef8ab8950b 0x1cca546c7ff1b15) (w 0x1bbc38a8a97868e 0x2b266bc85129563 0xe2077c0ef120d 0x18cc5774ad385f6))) (q (q (w 0x2b76244847095b7 0x2e2a575c30f1329 0x259258ac30f02ea 0xeaa590c8a70216) (w 0x2e72150c2a10532 0x161c2b74b2f9b7e 0x2ce62de84be9667 0x17a25abcebd0ff5)) (q (w 0x17a25afc5c10416 0x1c425c6c5c103fe 0x2e8665a8b9d91d2 0x2e962d580a515cd) (w 0x320a394c6710e51 0x253c2f94bab8cfe 0x2f5e31f8b2b194a 0x19fc18f86ed0d01))))) (q (q (q (q (w 0x30160ba900e863f 0x1bbc5eb82af1d95 0x2c243994c07996a 0x282c3478a0c98af) (w 0x320e3768c1a98fb 0x173e7de85cf1311 0x32ee31f8e730e31 0x28b465f8e6f1295)) (q (w 0x1a241538734998b 0x1bda664c67f176e 0x29f473086df10de 0x28b433885f9129e) (w 0x18f438c494f980e 0x2b7476587290dbe 0x19844e98bb91976 0xbec72d47198ce2))) (q (q (w 0x1c643778ecb0c7e 0x253c6628bb70516 0x301c5168cbf1296 0x41c0ef8af28e33) (w 0x1b0e0ef86c28e53 0x34e24a5cf7f133d 0x1e5c140494f8a6a 0xa5402c847b08ca)) (q (w 0xebc1d490650aea 0x211c422875119b6 0x293a02cc1750d82 0x3412232c6870bea) (w 0x77c613447b8b2a 0x274e0ec88ce8f2f 0xe24b0c16312c1 0xf40614af387da)))) (q (q (q (w 0xfbc47a4c07813e 0x26864d08c670a86 0x319e56285bb0bd5 0x2bca65dc58d0bb9) (w 0xd2c1cf4cc58582 0x301c01c4ccf8e1e 0x3416016815299c7 0x312530ca610391)) (q (w 0x1e40624d0784de 0x347e07c81b49a17 0x9a69cc03508b5 0xb241b0402787da) (w 0x35961a38e9c9a9b 0x1c5a6bcc6170e21 0x353a321c7110c86 0x1fb4573855f8abe))) (q (q (w 0x364e25585e09a9f 0x319a6a1c2631a85 0x18a45334c678412 0x299e35986ad05ba) (w 0x137a013c0270375 0x6ee27c857901d2 0x13dc3578b610701 0x3b5c59586cd04de)) (q (w 0x1e821c0c6e10c7e 0x19342b945798fa6 0x1c0470e46af8e4a 0x1eb408a8c3f1d86) (w 0x202442187fd101a 0x14b43eb4701897a 0x2ed44ba47d38a52 0x21446264bb592fa)))))))) (q (q (q (q (q (q (q (w 0x36ac4bc4c4d8f7e 0x2ed65978bb49b7f 0x2f126e1c2190bd5 0x842f44bc58da6) (w 0x386634789769c23 0x5414d833b171d 0x1014065813d04c2 0x39d2130c1cb0282)) (q (w 0x100c20082e905da 0x2e3e2a58cc08677 0x33062bd8e830afd 0x3896631854d04a9) (w 0x283c724c1e7135d 0x39ce0ec88789cc7 0x1002130c2610801 0x368438b4a5594aa))) (q (q (w 0x4ac09888029b43 0x4c683a89a28257 0x362c28889e111ed 0x26641bf89809b17) (w 0x24144c78d229ceb 0x5d44ca4e8392f6 0x3e8c4d24e9d93fe 0x359e2428d669d7b)) (q (w 0x1ec45878d0d074d 0x258677c89609a1b 0x3b0a768cadf1fc5 0x42c76ac51115ee) (w 0x1c62771c5351db3 0x5d41734ee59aa2 0x139c26342e794ba 0x33d2263c5110a26)))) (q (q (q (w 0x221c46f8a0108ce 0x1b0c64f815d02ea 0x151c50888bb06fa 0x288c2a685550aa2) (w 0x25ec78989050a4e 0x25744d883cb07e2 0x128428844e78d32 0x1dd45808e831deb)) (q (w 0x3be6482897b022a 0x17842558c41147d 0xb7445d85611422 0x1efc4098c3d1de2) (w 0x27bc34a8a311df2 0x26c44bd83cb09ce 0x241434c895d07e2 0x139e293898f1e26))) (q (q (w 0x198a4aec52f19f9 0x3d92331c735054e 0xdfc45d8a450ab6 0x3be6511837706fa) (w 0x18fc73786690f9d 0x3d9438b87150bf2 0xdfc52284e716ce 0xfc44bd8a2306ee)) (q (w 0x13247f247cf948e 0x28c470a88bb14d6 0x574081810713de 0x7240e58e830d2a) (w 0x1efc50087751e4a 0x291c3e78bd50ca2 0x255c482898f1446 0xb6404083f112f6))))) (q (q (q (q (w 0xb564ed82d51e72 0x57472d87af10c9 0x13ec3828df30c52 0x288c5848bb90da2) (w 0x1dd44ab8905131e 0x21963e18a630f7e 0x280454982e713dd 0x3be41c98a4510ca)) (q (w 0x24144c7841d1816 0x17e41f8897b12ae 0x19c4333845d176e 0xb9e3df8ad90eea) (w 0x108c24483bf1aad 0x19c43338a2305ce 0x1f6a173cbb70bf2 0x19c46a08f390c6a))) (q (q (w 0x291416e8bb08727 0x2ae430c863305b6 0x2edc2fc839305ce 0xb9e1f8897b131e) (w 0x276c17382cf1e71 0x45428942e785aa 0x189c4f784250727 0x197c23384b718aa)) (q (w 0x237c4108cf50afe 0x5d40b08a311402 0x2c041d5869502ba 0x255c4828a2314f6) (w 0x359a32fc27d13b6 0x1b443908723053e 0xdfc52284e70e2a 0x2f541bb825f06f2)))) (q (q (q (w 0x24dc3df8863187a 0x197a273c3cb131e 0xfc44bd828b05ae 0x38547928b7e8cbf) (w 0x40c0ae8a0113de 0x34fc3d78a9f1d06 0x24144c78a230112 0x3d1c50847db92ae)) (q (w 0x19ac3f68a0108ba 0x148430e84f90992 0x41c45d8a6b0a46 0x34bc1b089ef0206) (w 0x1e7416d841d047a 0x1f3c3ed889705fa 0x255c4828a230cbe 0xf2c16a83f112f6))) (q (q (w 0x65c3ba82e7148e 0x276c34a8a3115b2 0x10c45358be485ab 0x3a0c08389ef1176) (w 0x2b8444b80891a7e 0x1a5451882d5082e 0xb9c52384e70eea 0x263c51183f112f6)) (q (w 0x276c51f8957120a 0x221c4ed83dd0c96 0xb564d88997145e 0x39ea173c0e10f15) (w 0x9cc55c44e7840e 0x41c5a5461d9e72 0x77c6cd465f86fa 0x115c5f6479d86fa)))))) (q (q (q (q (q (w 0x29ba3e7c15102aa 0x68c0d647db8956 0x1bb45fc87168347 0x3fc0ab41ad8e26) (w 0x4542b58d2290cb 0x221e0ef8ebc8ad7 0x225e7f788b111f2 0x23e245dcfc1141d)) (q (w 0x7c450448df9d12 0x2f4c2578a0e83e3 0xe443728f40895f 0xe5c2b087168723) (w 0x14c40858510926f 0x25ee580851292af 0x314a4c7ccdb0ae1 0x409447949979da2))) (q (q (w 0x108c5b085e49363 0x10643768c5693b7 0x280629785dc93df 0x284620c84c91be5) (w 0x1b32304c6091dfd 0x992511c6e7099e 0x75c4404a2f9ff2 0x28c601d88cb11de)) (q (w 0x28fe4da81e71429 0x12fa443c137110d 0xc0402f44bf8b66 0x29162e08bf480bf) (w 0x27ba4e5c1fd1395 0x107c67b49ef8842 0x29be20b8fc4883f 0x284232fc1df0cbd)))) (q (q (q (w 0x40a45f744218842 0x2d0e7808b429423 0x9fa5bfcc611d0d 0x8cc3ef427f8832) (w 0x24d610a89348fbf 0x350a341c1d90d05 0xe0c7714bd38bfe 0x35e20580d697db)) (q (w 0x27e25f7c50b1b15 0x81c4fd49f9840e 0x106e20d8a6e93f7 0xe02537c54d171d) (w 0x29640e443818466 0x3aca043c08705c6 0x14bc68b4a598aaa 0xf7c1ed86f6971f))) (q (q (w 0x2eee5dd88ea97eb 0x248647b8921120d 0x24225fccecf1f75 0x2b5c4644c0ba0ce) (w 0x15b42c3859f0b02 0x2b5e34c89cc8b3f 0x35a23a9c7530d99 0x58c2264cf78dc6)) (q (w 0x24b649688669a87 0x264a6b4cffb1415 0x308c226817507da 0x362e34c80390d22) (w 0x3ea46c58de51f15 0x1a1c34c803905ee 0x22aa6c5c2bd0d22 0x3e6c3564df382ae))))) (q (q (q (q (w 0x39ee33486730d66 0x6640ca805d0379 0x6567c681b680bb 0x23cc4e681751309) (w 0x3a1e782828e9d07 0x3a2626c83230d9d 0x24f2031c0630331 0x398c4814199865e)) (q (w 0x1be03789b2865f 0x258a75ecbbb120d 0xdfc5204e759cea 0x34da768c979135e) (w 0x1f6c4d74ee39cf6 0x267c4d589b3114e 0xacc65c47db934a 0xdfc5ea42b380fa))) (q (q (w 0x3bfe08e8ff09df3 0x32da782ca6b15f1 0x276445589dd1f4e 0x16344ef4cb793aa) (w 0x240c04a89d89e2f 0x3cd608e80ec9e3b 0x2d0446483d51335 0x3d1e3748dc69683)) (q (w 0x273202ec05d036d 0x13842c24f179e2e 0xf2c64744e18b02 0x1984304866a8b0b) (w 0xf2c1878a468cd7 0x23fa523c3ab075e 0x367a47fc975022a 0x7bc4454c8f89fe)))) (q (q (q (w 0x60e0c188d5134a 0x12ae4d784ab133d 0x1c5a022c46d0089 0x15542904d9f97ee) (w 0x3e365a089809f0f 0xed2648c2fb1921 0x1b3a7cdc6e51956 0x15fc70180e10442)) (q (w 0x1354650846d0a42 0x8040a94fa19fbe 0x3e6c3354201807a 0x17842538f1e9f47) (w 0xa4c49a4fa98bba 0x3ec61d483a700aa 0x1cd219bc443066d 0x3eee67784230cfa))) (q (q (w 0x3ef617a82f91c85 0x17aa55dc4851575 0x33e46544fc59802 0x18be1e6862e9fbb) (w 0x23bc46080571871 0x323c1ca8e429fbf 0x29d41c88633055e 0x323c5a7439591fa)) (q (w 0x1a347754fe58c66 0xe547f289031feb 0x3f7a1cac8fd15ce 0x3f7e477889f0716) (w 0x21d401c82e315a9 0x1bec3b183f103a6 0x15e41894ad591de 0x1aec06a86530476))))))) (q (q (q (q (q (q (w 0x24845e285710ade 0x35648388f7097a 0xe1c06a8ad511e9 0x2b641aa860d11ee) (w 0x241c5d4886316e6 0x240a06ac8ef07aa 0x18a416e86a70d6a 0x354189c70507fe)) (q (w 0x21a43e48a631fbe 0xf545ca8ba910da 0x241c48488c111de 0x3afc1f88b3a81ab) (w 0x16ec1ca80d5120a 0x161c47e8c0115ce 0xa1e1438b3e81ab 0x23ba1b4c30f06d1))) (q (q (w 0x21b43e48b950626 0x24145d4886914c6 0xa1c7f289070b0e 0x23f45738909162e) (w 0xe5625e8b348627 0x3f9475e8eb70625 0x242406a8287162e 0x23f42dd88c115ce)) (q (w 0xfb47eb40d5967a 0x3f540818df2850f 0x1efc3ba81c90b9e 0xec7678a190806) (w 0x3f3201dd007167a 0x2cbc67e85352012 0x3c241fd83f103a6 0xf0c1ed834d0076)))) (q (q (q (w 0x2d4c36f86e90e62 0x2d5416e82fd0dee 0x3ce422c90212022 0x2ae43ef8267004a) (w 0x39fc2fc8ae71aa2 0x28b401c86711a6e 0x16f42dc85c1197e 0x20142b9403b8b56)) (q (w 0xee01d8a4e8627 0x23f446b81d91351 0x25dc5d88a3a87ff 0xdfc533456f935a) (w 0x5641a481528ae3 0x3b1c3488eca8693 0x58c77088c88af3 0x194e4d48ae68b9f))) (q (q (w 0x7642e088d715cd 0x2622329c0d50ca6 0x71a2e7cecf0b9e 0x19fc5e746a79a32) (w 0x20163708c1a8fbf 0x22f247acbb3119d 0x22ba47ec9b31de2 0x78c43e49059c5a)) (q (w 0xbec653492192ca 0x20f634c883c9433 0x2b566f88d23118d 0x2d5648181d911b9) (w 0x267a5d8cb0317e1 0xd2c54b49b19362 0x144424c8a72952f 0x1dd440987790ffa))))) (q (q (q (q (w 0x177c19b85dc94e7 0x1efc40984030802 0xf243bb87750ee2 0x361c5938da4866f) (w 0x353c5094b27897a 0x7bc0f988bd1132 0x397a513ca2703d6 0x1adc5b34bb3800e)) (q (w 0x198e33c866296cf 0x23e44d286831315 0xd1c0514d1991aa 0x1f453e88051e02) (w 0x37ce2fa80e69b4b 0x2e7e1e48b9f1ce5 0x10c47458df90381 0x4bc7764df98bea))) (q (q (w 0x117a716c4cb177e 0x7ac46a445f8b86 0x39fe25f8d509cbf 0x297475bc3ed1301) (w 0x1a943844ebd8efe 0x3af440e885d0bc2 0x1a3401c89b3165e 0x3afc64a89b49d7f)) (q (w 0x207442e8cbb0e12 0x2cbc4d9853f1d7a 0x259408385d3110e 0x13c0bb4c95914e) (w 0x32c1b08ec30036 0x1dac3d68aad038e 0x38dc383885d0efe 0x267455c89b50da6)))) (q (q (q (w 0x174c443853f122e 0x3b0c75b40cb820e 0x12aa71bc1070f5a 0x178438486290196) (w 0x325471b881d10ba 0x2cbc4b289b30a7e 0x32e45385d3110e 0x26d455c86a5135d)) (q (w 0x2e4c38486d30c52 0x13ca255c53f10ba 0x6c04686a5888e 0x71c0a0813d06c2) (w 0x1dfc3b587ad155a 0x17842ee847f0956 0x14fc48b899d134e 0x12ae08385d3110e))) (q (q (w 0x1dfc3d68d4d1559 0x32c01c84ab103a 0x25944d988a7020e 0xfd43f140cb965e) (w 0x47409289188957 0x3ce430e8302910f 0x35362af8c00992b 0x34da6d2c2b31b49)) (q (w 0x2242684c6711a12 0x78c4814d378d2e 0x23aa71bc9af112a 0x319c51a49219242) (w 0x319a51ac9a91102 0x77c0f18871111e 0x1b4c70e488f946a 0x20c47458422946b)))))) (q (q (q (q (q (w 0x11862308f0a9c3b 0x3ade04e811f03a1 0x1d4080834d0371 0x5d42ba41018016) (w 0x223c51841b9897a 0x22dc34788b4869b 0x223e57d892c8d1f 0x2972496c2b914a1)) (q (w 0x3db257dcbd514a6 0x3af6202840105ba 0x31fa1c7c38f1ee5 0x153c0e74c7f96da) (w 0x3b3e13280571d7f 0x2362776c68b119d 0x233a780c8cf0d2a 0x1f2438e4f0b8d2a))) (q (q (w 0x364a38ec8011602 0x2312547ca8f159e 0x1fe2462c8cf0d32 0x742351c6a30d52) (w 0x1182354c17b0132 0x11864cc8a3b1746 0x1fe6706851b1c0d 0x2b3e75486f71c55)) (q (w 0x1b8c29087530e29 0x18fc2ab47538996 0x2e8e0fe86a88aaf 0x1f246c9cbd5135d) (w 0x35e428e4f6d86ee 0x108c67b851c9af3 0x185c2ae4cf78a8e 0x38c2924f738a3a)))) (q (q (q (w 0x3f3636486cd0c2e 0x14747b986171d11 0x282a7b9cfcd0e1a 0x29e45094faf9f5e) (w 0xc1a53cc96f1162 0x2160e581c7010a 0x3f362c38d5512d5 0xb527eec20b1fb9)) (q (w 0x2b147e242d587da 0x17ac2d4832a9f8b 0x2be05781409fbf 0x403e1ef867f0e69) (w 0x56a6e1cdc30bd9 0x21bc1d65011835e 0xb540824c95992a 0x3f8c56f87f4820b))) (q (q (w 0x3de67bc85de85ab 0x284280bc49915fd 0x251a80cc4170cfa 0x77469f494787e2) (w 0x407e5a38946a03b 0x232a811cc2907d1 0x1a2c45c502582d6 0x2292819c8ab205b)) (q (w 0xe445383cb07da 0x22aa81ac8ab0d32 0x402445a50378d16 0x2c8c167883ca013) (w 0x11bc453483d8ce6 0x11be0e982dd07d6 0x11bc4528c3d114d 0x1b4c381885d0f92))))) (q (q (q (q (w 0x20f40828d01117e 0x152c29385eb03a6 0x18a4455854d117a 0x19cc35982dd1606) (w 0x4024459854517e2 0x2c3c81a8ba888df 0x414369870310a6 0x2b9c60088bf004a)) (q (w 0x2c0c314846f0b0e 0x22cc5f8854b0a4e 0x22ac816854d117a 0x1b4426a88c288df) (w 0x11bc5ee454b820a 0xedc39a446f9156 0x20f680988b4876f 0x2222429ca4b0049))) (q (q (w 0x214c6568c010c6a 0x214e2f2851d09f2 0x1ad4444c2dd1fd1 0x22260e988889187) (w 0x298c38283f1165d 0x1c7c34c88690072 0x18a444486b30cda 0x2d3c45e86d31186)) (q (w 0x22744578025020a 0x214c21885bb1802 0x17942f6858703a6 0x402445588bf1166) (w 0x16ac012485388de 0x11bc42988898bca 0x230e01d85e4913b 0x242a5eec46f10a6)))) (q (q (q (w 0x1792485c85308de 0x214c4598cdf15ce 0x22744858bdd08de 0x22762e085e890a7) (w 0xeaa429c8532065 0x1e8c6f4490b926a 0x1a644554bdd8bea 0x412450c3f51142)) (q (w 0x39362128d019c9a 0x2c4a7f4c58d2099 0x3e92809c5890b16 0x272a450c8b11142) (w 0x1d4c21141018202 0xec408247538a8e 0x387c15d83a68763 0x382408242bb861e))) (q (q (w 0x3e8670e8fa09c13 0x4127d2c8a1114d 0x2f4443e45038a06 0x226404489dc97a3) (w 0x283c3158a78a05b 0x18ae50986451416 0x214a322c5270bd9 0x182c7b54a0b820e)) (q (w 0x29e62d5857e8c17 0x412367c6cf0209 0x12e40824f6ba08e 0x40d608a80268973) (w 0x4540ba8f931f11 0x411e22786249f27 0x32e2560cac10209 0x18e48235049804a))))))))) (q (q (q (q (q (q (q (q (w 0x282e5058edca08f 0x412519ca831465 0xbf46e14a839766 0x26bc826cb491767) (w 0x99451881d31636 0xabc57a8ace9637 0x415613b815aa0a7 0x2d524e9c9d3133d)) (q (w 0x29d458e81d91dda 0x2b1406a87ec94eb 0x15c51881d320c3 0xbf4462506384ca) (w 0x73c622848f0d66 0xffc83181d90fda 0x28c41328a7500ae 0x29d40e9904c87ff))) (q (q (w 0xffe1ff82651462 0x1dfc5808ef51a45 0x231608a881d1026 0x1abe5928b0f0d5d) (w 0x277c4e68f5f1309 0x324401c4a758d32 0xbe480d8fbc9923 0x77c4384ef585ea)) (q (w 0x78c44f487190ea 0x29da0fac87103ea 0x3bb446e449d893a 0x21d65c8810490e3) (w 0x29de0ba83cb0751 0x1bae64386eb1859 0x97c18783791f61 0x128424d8c429723)))) (q (q (q (w 0x14c4621ca730396 0x1ea469f4f5f8212 0x2c8c08247a9895a 0x3e6e2fa8f9a9647) (w 0x3ec61b28f171a2d 0x412540ca81120d 0xc6408244d589aa 0xc6e18d81048633)) (q (w 0x41218ec31d0209 0x1ba408246e58dca 0x1b2e36581048dd3 0x412364c6c90209) (w 0x17d408246cd8d9a 0x1be635b86f88beb 0x17ca551caa30209 0x1adc27145f38d6e))) (q (q (w 0x1b86370810489c7 0x412373c6e70209 0x133c08244cb8996 0x134e2698104899f) (w 0x41226ec6b709b9 0x136408244db89b6 0xc9e35b832689b3 0x412371c6e30209)) (q (w 0x1adc2fc43238646 0x243635b890c8bf3 0x412604c6b71811 0x331c0824c17982e) (w 0x32e665c8104998f 0x412675cceb0209 0x1adc6ab4c87990e 0x32b635b8cac9aaf))))) (q (q (q (q (w 0x412638cc710209 0x33b40824d159a2a 0x24e649c810499db 0x412534ca690209) (w 0x2efc0824b6596ca 0x33866708104977f 0x4125a7c6b7169d 0x3204082436b86d6)) (q (w 0x337e35b8cde9903 0x11ca525ca4b0209 0x31ac08244738d6e 0x1f6635b87d898d7) (w 0x2924acc9590209 0x1adc3f340a58d6e 0x2a1e54381048fcf 0x412097c12f0209))) (q (q (w 0x303408248319062 0x382e7058104981b 0x4121dac3b50209 0x37ac0824d319a62) (w 0x2d0e35b8b429bd7 0x41228bc6b70a2d 0x1adc3954de99bd2 0x39de73b81048e57)) (q (w 0x412745ce8b0209 0x1bf40824e479c8e 0x32be65781048dfb 0x412759ceb30209) (w 0x1adc1d64eb19d62 0x3aae35b8eaa875b 0x412730ce610209 0x3b5c082436f86de)))) (q (q (q (w 0x2cde59b81049daf 0x412703ce070209 0x25440824ec59d8a 0xad615a810492a3) (w 0x412773cee70209 0x3ba40824eef9dde 0x1f603e81049dd3 0x41253eca7d0209)) (q (w 0x1d5c0824e9b9d36 0x1ce639c81048eaf 0x412655ccab0209 0xff40824ccd999a) (w 0x37166e2810487fb 0x4127a5cf4b0209 0x1adc7524b6396c6 0x30b661681049d4b))) (q (q (w 0x4125bfc6b716fd 0x1fac08243218642 0x3ef635b900c8fd7 0x41225fc6b7097d) (w 0x39c082422d845a 0x96012810481cf 0x4122aec55d0209 0x2bd4082500da062)) (q (w 0x406e81e810495eb 0x18121b2c6b706c9 0x1adc59c46058d6e 0x3e767ce81049673) (w 0x412595cb2b0209 0x12a4082426784ce 0x2e9635b8ba48953 0x4121c0c3810209)))))) (q (q (q (q (q (w 0xe440824e4f9c9e 0x368635b8da08723 0x35ca23dc47b0209 0x29640824d738d6e) (w 0x288e511810494b3 0x412270c6b709c1 0x28c08242b38566 0x3d1e7a381048147)) (q (w 0x412523c6b7148d 0x1140824805900a 0x3a267448104808b 0x4127d1cfa30209) (w 0x37e4082445f88be 0x3f9635b8fe49bf3 0x4126f9cdf30209 0x33dc0824e1d9c3a))) (q (q (w 0x325635b8c9499ef 0x4123fcc7f90209 0x38b40824da59b4a 0x304660881049c5b) (w 0x41273fc6b71cfd 0x1adc2144f739ee6 0x17ee2fd81048853 0x412444c8890209)) (q (w 0x1d4c0824bdd97ba 0x3e867d081048ea7 0x4126cecd9d0209 0x414c0825031a092) (w 0xffe1ff8104a07b 0x412232c4650209 0x3e6c08246eb8dd6 0x1ade35b8fb0820b)))) (q (q (q (w 0x1fb279fcf3f1101 0x181c4ca4d4d9a9a 0x3ec61bf903a9f37 0x18be0b585950c5d) (w 0xbd617c82f50019 0x3b0a17cc5cb10bd 0x413c2e5c7bf032e 0x1ccc33e86f290bf)) (q (w 0x2282379c2390e6a 0x7ac4b248a183f2 0x3ede20b8fb6a077 0x107423385b30fb1) (w 0x41366a7887ca093 0x414e2bd84f70fb1 0x1b4c5d48abb0e41 0x1c8414f874a9577))) (q (q (w 0x40ee81d88c68e97 0x228c308896f0b82 0x7bc826896ea0c7 0x41364b2897303e6) (w 0x30844b75065a0c6 0x308683288c70b82 0x1aa427380f91221 0x26403a89fa8d53)) (q (w 0x25cc67786a90242 0x47c0d484e68d53 0x25cc67786a91d6e 0x2f403a81208353) (w 0x840d446a983a2 0x419e03f89648353 0x1704610887d0352 0x74c8319065118e))))) (q (q (q (q (w 0x25cc6a790668353 0x1ccc1378cce9843 0x6ac090820102a2 0x1aa403a8db5034a) (w 0x372a0d5c0c3017a 0x1e45358c0f0c4a 0x6d40a9826b04ee 0x3dd407c8ff11286)) (q (w 0x4846da89111ece 0x6ac04c809d12d2 0x3dd44a141ab92e6 0xf40208db51ece) (w 0x6a40e98c210356 0x6a482688c68353 0x6a481d88a28353 0x25bc0108b5e8357))) (q (q (w 0x6a4451896503f2 0x6ae49081a98356 0x7ec4b780211719 0x6a443e81ab12ca) (w 0x6a60d4887d1b9e 0x6ae0e980210bd9 0x231c4b281f312de 0x311480885e68403)) (q (w 0x1aa6354906696bf 0x74c0a8812120cd 0x2e340d286a8971b 0x2f403c807516be) (w 0x1aa610081d312e6 0x2d7e04c809d1221 0x2e360e9802102b5 0xb4488809b1b71)))) (q (q (q (w 0x8045c680f912d2 0x840ac46a98d52 0x250a354c1d30d52 0x2442137c26f068e) (w 0x54c07c81a51d6e 0x1d401081d30242 0x6bc2f341a58402 0x694645807e971b)) (q (w 0x696100897312ca 0x3fdc5bc826f0189 0x244403f80e106a6 0x8040e989730242) (w 0x1aa40d28965028a 0x51404d8dba828b 0x6940e980bd005a 0x74c0d280bc828b))) (q (q (w 0xd4c683839e84df 0x25cc1378b5f00fe 0x3e41a481a50d52 0x840e9814502a6) (w 0x36ea0a2c9650402 0x2864b2807f0142 0x25cc05085bb1c21 0x514021820103a6)) (q (w 0x6961a3839e8143 0x9be4b98c8b0401 0x10c2dd80790bdd 0x250c15580c0873f) (w 0xd3e6b586cd069e 0x37045d48d591b0d 0xd3c28b871512fa 0x161c410896d1ca2))))))) (q (q (q (q (q (q (w 0x46c01389cb00ea 0x52c0a181230242 0x36d40e88103029a 0xf0c1ec896500fe) (w 0x6a44bf81d312e6 0x10401e80430402 0x9bc4b780a1028a 0x50c794812080ff)) (q (w 0x8040e98db503a2 0x1fc0508145007a 0x25ba03fc26f20ce 0x74c4b281fb0bd6) (w 0x16ea050c07f10fa 0x24840fd896f1e12 0x21f4100897312ca 0x54a03fc0a100fe))) (q (q (w 0x28603c8c45171a 0x228c0d5861112dd 0x82c2f6407f80fe 0x32320a1c0210243) (w 0x399c579414b80fe 0x6a601085e4829b 0x17920d5c02120f9 0x25cc6e680210852)) (q (w 0x25b44278d908403 0x6a42e085ad169e 0x319c4518201004e 0x3734010807f12e6) (w 0x1a2c4bc814317a2 0x8060d588eb12d2 0x376c2ab863d0c85 0x25cc09f802118ce)))) (q (q (q (w 0xd3e0a18bd084df 0x6ac475807f153e 0x50c43e43d992c6 0x13542bf815d0f5e) (w 0x6ac475807f004e 0x23aa0a1c2010b5a 0x12ea1a7c1ab069e 0x142c1a781cb18ce)) (q (w 0x25cc1ec896d0286 0x25a40d588eb00fe 0x6ae4b98c668287 0x52a1a7c54f0bd1) (w 0x50c3ba87bf0356 0x6a20a1c96304de 0x50e0a1897f0b82 0x36e20a5c209069d))) (q (q (w 0x6ae0a1896907da 0x9be611858f20bd 0xacc73082ab0e59 0xf6677486ac869f) (w 0x332c4a584ad1e7d 0x299a214c52f171e 0x18a421489a51622 0x2f3c81084298d5a)) (q (w 0x1cc436883d9004e 0x1acc17f82ab0306 0x16dc2c3867f06aa 0x322411b8b090b56) (w 0xd3e33f834f0cfe 0x2c221ecc2ff0d61 0x17be33f823702ce 0xa9c2fc8bb71459))))) (q (q (q (q (w 0x19fc2f787351852 0x21bc1d645ef869e 0x17be1a785ef0c23 0x2382102c6990409) (w 0xeb2354c9b3144e 0xbdc1ee43ad87ca 0x108c5e78f908e5b 0x213e39886e703f6)) (q (w 0x228e2118bcf1df5 0x213c2118bcf1a6d 0x1cc437382371146 0xbdc01c86110cfe) (w 0x1acc33f87350b8a 0x335a427c1830cfe 0x213e42788a38cfe 0x28b2490c5bd0845))) (q (q (w 0x213c49083fb0fbe 0x8dc39a87310dce 0x37bc30881d30cfe 0x228c0c143fb8cfe) (w 0x228e0e98d98909f 0x19fc18f863d07b1 0xf663498b6e863f 0xc7c3f18c931456)) (q (w 0x39f479c8a2c9397 0x17142ad87190e5a 0x7e47d2872d9396 0xfec427867f046e) (w 0x289e0b38cee9397 0xfec33f884f046e 0x324c1ec89ac9457 0xc7c3f189cb1456)))) (q (q (q (w 0x37621ecc3fb109e 0xc7c1ec89a50e5a 0xfec33f8237109e 0xc7e11b83fb1146) (w 0x8bc73e82f71da5 0xd5464985f3145a 0x289c1f2867f1cc2 0x35d21ecc67f046e)) (q (w 0x394c80143fb9a82 0xeb61ec83ac8e5b 0x3eea427c2f70071 0x117c11b872d179e) (w 0x1cb633f83e5075a 0x2c8c34b85711355 0x3e6401c8b2313e2 0x8d43968f3905ee))) (q (q (w 0xf6418f8237045e 0xf941d687310da2 0xf2405543ad8cfe 0x26b44c9816b10f2) (w 0x2cea1ecc9fd11b6 0x3b34579457185ee 0xa1a396c9911caa 0x1cb434b80391cde)) (q (w 0x37f401c42878bf2 0x100a396c67f0d2e 0x29ec451c7bf172e 0x23644d583c91796) (w 0xc7c33f872d1f96 0xa1e14385ef075a 0xefa396d0251345 0x5ac50149ab8cfe)))))) (q (q (q (q (q (w 0x272e673870482d7 0x27c64a589dd133e 0xa1e14389ab0c21 0x2382308c37f1395) (w 0x1c620b5c61102d6 0xace15982190d2a 0x27c456b842908c1 0x1ab431480390742)) (q (w 0x161c17b82ff063e 0x398401280270d12 0x1cc428285c9050e 0x379415587350bde) (w 0x10a61aa83ad0cfe 0x18a4214816b0e59 0xa1c730831f0d5a 0x379415583ad0bde))) (q (q (w 0x33cc308416b8cfe 0x403c39a89990556 0x33ca214c31f0cfe 0x26644c986110ae2) (w 0x2cec3088a3a88c3 0x11841f686ad0c52 0x11860b5831f0cfe 0x1724373886f11f5)) (q (w 0x17bc21484610d12 0x10a60b58287075a 0x14142e48689188d 0xf7c39a83ed0e62) (w 0x17bc33f84291302 0x2642214c16b075a 0x30a41ef82ab0566 0x19fc0b584291cc2)))) (q (q (q (w 0x1b446ad416b850e 0xaae01d816b82d6 0xaac11b87df15cd 0x5ae33f8c8902d6) (w 0x8dc5738bcf0075 0x19fc0b583c30e6a 0x1a2459d8b988557 0x14142e486b305ee)) (q (w 0x1cd42f782ab0e62 0x5ac1e18e61075a 0x28ea159c2870cfe 0x9c5b48b3b171e) (w 0xacc2c38355004a 0x172434486b305ee 0x398436885050556 0x5ac1e187350e62))) (q (q (w 0x17bc18f83ad050e 0x3c9c1ae416b8cfe 0x294516428786be 0x2cfa052c3e31b3a) (w 0xace7ca82aba0de 0x16dc052831f8ce2 0x1e0a052c1f119de 0x7c41f180a5063e)) (q (w 0xbfc03b80c4814b 0xc7c7bd800e863f 0x225c6778043014a 0x9940e987e303e2) (w 0x35745a88f94814b 0x176478143ad83ce 0x56c79886de87bf 0xe472280fd07be))))) (q (q (q (q (w 0x79c1d682fd0602 0x1f8c44b8043063e 0x24a21d6c1d304ca 0x6bc03a8153024a) (w 0x4940bf806287bf 0xf8c07e83490366 0x360c4fd83011dbe 0x10c18f85b707be)) (q (w 0x1f8c1d681d3112e 0x170c2e280a50846 0x1aac69c417f84ca 0xd2465886df026a) (w 0x2941808edf104e 0x74c1328043063e 0x54c0168928863f 0x360c06181af00ea))) (q (q (w 0x10c0e9817f063e 0x108c3f183ad112e 0x9942e185c5014a 0x2d8417e8b68805b) (w 0x108c1d6802d0bb2 0x9942e285c30fc6 0x1f8c17e8b3a805b 0x108c5b085d91202)) (q (w 0xb413285c30b8a 0x39a468280a682ff 0x31406181af00ea 0x32c479986de863f) (w 0xc7c17e8e790072 0x1f8c44b804302fe 0xb421180a503a6 0x7c413285c30b8a)))) (q (q (q (w 0x1470b8e0c805b 0x5fe2278e12814b 0x7c62e08edb112d 0x108c4e783f500f5) (w 0x3e940f881f91412 0x17042e185c5112e 0x7c60fc8e5e80f7 0x3e940f88e8d1349)) (q (w 0x26041f68b4883e3 0x26841f98b21164e 0x2204079852717e2 0x232c4538ab703d2) (w 0x15c2c3871b1352 0x1ec0f885bd0ba6 0xeb655c8f02863f 0x11541fa80391e7a))) (q (q (w 0xf7e2f686ff0ad2 0x10a645981eb11ad 0x74c19583df0d51 0x2fc421481f100ae) (w 0xc7c817842901e6 0x1ec02b81f10b7a 0x440f78f8280f7 0xfd47a141ef9c8a)) (q (w 0xf7e5628920863f 0x1ec0e981ef0466 0x2b920f7c1830b72 0x1ec0c181ef0472) (w 0x8dc1ef41ef83a6 0x16e403d81d303de 0x157c32941ef8306 0x7be13281ef00f6)))))))) (q (q (q (q (q (q (q (w 0x36aa119ca79145d 0x2ed211bc9732036 0x25e411b8e1d14d6 0x16bc2d984d50b4a) (w 0x205c53189731612 0x8de03f85870bba 0x382407380e31dcd 0xedc61240e79c16)) (q (w 0x2fc466385a918ca 0x4bc70484d50a9a 0x244466e8dde825f 0x30942a38eb32036) (w 0x39c704832309aa 0x84405e423992e6 0x204292802b17a2 0x1fc0e381c90206))) (q (q (w 0x204c0c6877511d6 0x3acc52c85270bba 0x6442e88deb0922 0x331c11c815d030e) (w 0x25cc07384d500fe 0x8465b285870ba6 0x207475c877f1e59 0x25bc10885dd0b66)) (q (w 0x23ac7598527025e 0x1fc0c8818d1bd6 0x161c4b980e709aa 0x188c11b8dde825f) (w 0x3acc5f580350a4e 0x25bc4b98ee7056a 0x2d9411c8cc70b56 0x2946ef403589aa)))) (q (q (q (w 0xd448883ed19ba 0x382419184d5184a 0xd65b2897301ce 0xd601a815d025d) (w 0x6446f580211d65 0x25cc07380350afe 0x17d46e5403589aa 0x25a46e88969006a)) (q (w 0x3d941358942806b 0x29657a8e2b055e 0x23c6b68afd0391 0x2c4c6e987490fe2) (w 0x4be08781130fae 0x165c211883712fd 0x178423f812f09ca 0x243c4b88a0118f6))) (q (q (w 0x15b44b9807f12ce 0x17d43d18035004e 0x33841fd8422825f 0x6362fa87a30ce2) (w 0x331c3148419195d 0x30b4368818d0e06 0x2c04531850d096e 0x2c2c0978813102e)) (q (w 0x17d45ee80a512fa 0x174c01a802712e6 0x4be1bb8bd4814b 0x1a2c4bc80a51b95) (w 0x176456340a592c6 0x64633889510dc2 0x16ac39a8de500e1 0x2a947f140718ce2))))) (q (q (q (q (w 0x1efc739807112fe 0xb7417482ed0f62 0x1ebc34187770eea 0x353443e8bd112ca) (w 0x12ec4b9807f12e2 0xd4013810f037e 0x258c0d588c702c2 0x1c6052896f1b52)) (q (w 0x182c0038e6f1c19 0x133c5df8c2d1c0e 0x36a43d186350846 0x17d46808a6904da) (w 0x1c4212842d12ea 0x1c601a802712e6 0x3c64757882d07a1 0x2964be896712e2))) (q (q (w 0x2432087c2fd1881 0x13dc26e42118e1e 0x8e61a08326846f 0x401c4c28f65207d) (w 0xd8418783771cea 0x1a2c42a432386c6 0xede3698b34864f 0x22fc5248bed1335)) (q (w 0x2b2c51a43d192fe 0xfee408891887bf 0x846c3830f1a79 0x14bc42644298a4e) (w 0x21544e7442d857a 0x32d41a58ace88c3 0x124617d82f71eca 0x284a272cbd70c85)))) (q (q (q (w 0xbec2bc450d92d6 0x2b6c5b3455f8d0e 0x2fa44da45719a96 0x40a443045799682) (w 0x16be17e83dc8b53 0x16e61bf852f19f5 0x24a22e1c5a91a9d 0x5d460145c99ffa)) (q (w 0x1ac0da45d994ba 0x81c316406180c2 0x188e22e85d880d7 0x2922316cbdb0805) (w 0x15e47c6465393e6 0x32e06588ee8af3 0x1860e9806104c9 0x3832344c5771ca1))) (q (q (w 0x138c01246a987ea 0x1c2436986528d57 0x16a473d46538e0a 0x107423387d88dbf) (w 0x108e2d484228dcf 0x29aa387c5a915cd 0x16a458447198b52 0x1f662d48c128e5b)) (q (w 0x31523efc5a917e1 0x16a45fb48118b52 0x21562d48c44906f 0x3a430c5a9190d) (w 0x16a4006400f8b52 0x262d48008801b 0x33a2459c5a9169d 0x16a42a348d78b52)))))) (q (q (q (q (q (w 0x24362d48d508a8f 0x2082490c5a918d5 0x16a42ad48218b52 0x25462d48de08ab7) (w 0x38524b5c5a9150d 0x16a467749738b52 0x219e2d488669323 0x37a24d4c5a917fd)) (q (w 0x16a45fe49ab8b52 0x27f62d48eb89397 0x1e0a504c5a91dcd 0x16a41a147838b52) (w 0xd4e2d483528687 0x3b22513c5a91915 0x16a467a4a2b8b52 0x28d62d48aaa945f))) (q (q (w 0x3c42535c5a91a8d 0x16a480d4a878b52 0x2aae2d48c00954b 0x16ea2c1c5a90b05) (w 0x16a462b45bb8b52 0x2b1e2d48f9c958b 0x9524fdc5a913f5 0x16a45d242558b52)) (q (w 0x1dbe2d4876e9597 0x32a256bc5a918cd 0x16a47cc4ae58b52 0x2bd62d48e2495cf) (w 0x3b923e7c5a90f9d 0x16a47544afd8b52 0x6b62d481ac9613 0x3eea051c5a90145)))) (q (q (q (w 0x16a46474b218b52 0x2cd62d48d9e964f 0x3f725a0c5a91761 0x16a47714b4f8b52) (w 0x2d7e2d48fe496a3 0x33da5bcc5a91c39 0x16a45674b8d8b52 0x2e5e2d48fc4959f)) (q (w 0x39fa5d2c5a91fbd 0x16a46a64bb18b52 0x2f6e2d48f6a976b 0x3e824edc5a913b5) (w 0x16a43a94be98b52 0xcae2d4832a8ea7 0x40f2375c5a90dd5 0x16a45ee4beb8b52))) (q (q (w 0xbd62d482f497bb 0xe7a5f6c5a91fe5 0x16a4050439f8b52 0x2fc62d48f048143) (w 0x2f9a073c5a901cd 0x16a40c64be78b52 0x6462d48190831b 0x391a248c5a90921)) (q (w 0x4540d845a9867e 0x1a940a041b183b2 0x3d6a352c47f027a 0x2fde01c8b3b0d2e) (w 0x295a5fec691136d 0xdf477887970746 0x1e5e0f3899c8747 0x2ffe4108181036d))))) (q (q (q (q (w 0x1dfc62983ed1305 0x300608a8b051002 0x2ba601c20b1765 0x179432f837d0a4e) (w 0x30144dd85ad133a 0x1fa41f684a31306 0x40743bc877b0ece 0x300c441808903ba)) (q (w 0x101c56b88a91416 0x242a057c40b0812 0x39cc1e482e906f2 0x1efc4ce8e0f165a) (w 0x1fd43bb87750f62 0x75c1f6898302c2 0xae400089bf0112 0x1026264857e8003))) (q (q (w 0x26ec4dc815d1556 0xf544b08c010d86 0x114c4e4899d1152 0x1ad479c81d3041a) (w 0xbf45708dc30d66 0x2bc46680011106 0x65fe89c30816 0x19a42c6827d0f71)) (q (w 0x267421189bb0796 0x17d449c836f01ce 0x2be1f689830816 0xf2c5ea8b911879) (w 0x211c3e48751133a 0x1034057830f0d82 0xae41aa840b137e 0x44de83ed1306)))) (q (q (q (w 0x3ce2057cbfd1386 0xdbe1bf840505ba 0x3ce41678bbd1645 0x271c1b787bf16e6) (w 0x2724338899d0bc6 0x10341f68983015e 0x2be5fe89c30816 0x260c205840d1779)) (q (w 0x3be462089c6859f 0xb3c0c689c9133a 0xfb44c18a931376 0x1dfc420888305fa) (w 0x20043fd80890f92 0x26e408a8b050ad6 0x44de8797015e 0x2ff44e1840b080e))) (q (q (w 0x1a644db4001936e 0x108c2828be8815f 0x17d449c87a31d62 0x101e0578948859f) (w 0xfd420340018002 0x26da000c00111e2 0x600089c10d2a 0x44e2868b136d)) (q (w 0x17d41f680e68003 0x11b45d78580880f 0x10365ee836a8817 0x3ce22b5c3f11291) (w 0x31e43ab8bb715ce 0x391c1ba47578bea 0x176a1bac2350632 0x20642a345db8b0e))))))) (q (q (q (q (q (q (w 0x2eb23bdc6e11b4a 0xf247f04797963e 0x119c408857e8f73 0x259c057856a9107) (w 0x19a423840018002 0xd141dd866b015f 0x9b436486cf1c0e 0x17d4003800514d2)) (q (w 0x39da1a2cd0104a2 0x1a44f843bb8bea 0x82c36886991692 0xa940e983030d96) (w 0x17ac22986b31076 0x37e4211896b0cd2 0xd141dd84df004a 0x17d4534826d0c52))) (q (q (w 0x93c01c8005000e 0x17922b5cd0104a2 0x1b8c38684230912 0x15ac1da86391f46) (w 0x944534826d0bea 0x3554584456b9a02 0x946fc866312d6 0xff41a283bb09be)) (q (w 0x1400382510ad6 0x3404534826d0bea 0x2de401285e4868b 0x383468082d70cd2) (w 0x137a2b5c3450bea 0x11c40058e070776 0xfb416b8dc50cd2 0xd142fa8e0d1a02)))) (q (q (q (w 0xdb436743458ad6 0x2efa2b5cd010bea 0xd1468085f506da 0x20ec14484de9077) (w 0x17d43348b790ad6 0xa2600583451a02 0x114c32484171a61 0xc646558739177e)) (q (w 0xa240368c810cd6 0x3404534826d0bea 0x11c42074289868a 0x17d4324841707d6) (w 0xd141268a6904da 0x1792126c2891a02 0x1b2c367870d1396 0x17d431c8fa306da))) (q (q (w 0xdd437e426d84da 0x9341b9836d0eae 0x29a468085f504da 0x3712126c289068a) (w 0x17d4144824d015e 0x2cd433c8860815f 0x2c8c12483670c16 0x17d433484230382)) (q (w 0x93639385e48493 0x381c126878910c1 0x2c66684df0492 0x1144218847112b2) (w 0x2de46e28b230846 0x92605785f50cd2 0x1a141178649195d 0x9b65bc85e4849b))))) (q (q (q (q (w 0x17d41248b650cd2 0x1c9c01289588493 0x2de42fa85e516ca 0x145474c42898cee) (w 0x12e420b85e50633 0x2bc1448ceb19ca 0x1a2c74e43458bea 0x23f21b3c1c71d06)) (q (w 0x1dd453187bf0e16 0x2d3450583670ef2 0x50c79b8b2f0c52 0xf9c1f88de707ea) (w 0x2abc2938b5103a6 0x1b4430583c30766 0x198c5e485eb0d9e 0x107c39a8cb90bca))) (q (q (w 0x1b467284b9068a 0x9242fa82891902 0x318c3868cae8287 0x17d418c86c910c2) (w 0xa262f28143015e 0x17d467284b9082e 0xa2218cc5f51cee 0xeec18c8423091e)) (q (w 0xfac005828e8513 0xb34305880b199a 0x34c435a895904d2 0x105c0e084510862) (w 0x19740a180af0bea 0xeec12483190552 0x18e432140af8512 0x23c0b981c88287)))) (q (q (q (w 0x9a6012877a8493 0x1c2438386d717a5 0xa3e37884228513 0x369c40886350c49) (w 0xaa665084370a3e 0x25ca166c1e71369 0x1324211431989ae 0xd9e0ef89b4868b)) (q (w 0xdb62c08db10325 0x8721b9c41b0845 0xd144fe437589b2 0x114661781c68777) (w 0x66225ccf4b0071 0x348c1b18d2f009e 0x43bf87ad18ee 0x22040ee88ee8333))) (q (q (w 0x293a0eec1f5114e 0x114228accbf1922 0x2e9c452456b82ea 0x20743e4895b080a) (w 0x7ec259460b9976 0x162c2c486dc8967 0x17d437e46498002 0xd9e1b389088cbb)) (q (w 0x17d46088c6116f1 0x108c5bc8dfe8daf 0x148428f83748dbb 0x3c5c2c889cc86eb) (w 0x1aca2c8cef70d32 0x16440e98c73192e 0x25ac3398c8108ba 0xe405785f50cd2)))))) (q (q (w 0x1bf638683b48b23 0x19c439a83b32029 0x1aac37e896b0b22 0xa412584b709aa) (w 0x3404292866904a2 0x149c4188b7914d2 0x10dc01781ed1bf2 0x17d400280070a3e)) (w 0xb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,14794586003383372562438),(2,8671010164364979265650),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(16,14564114486),(18,121510666362994),(19,14362787926),(22,9335137991967364071457),(23,127008760782983),(26,986406528108871734),(28,1425454),(29,139103657795805),(31,65289410570967669760229511),(34,8670956121169920614514),(38,66498926925102680015872140),(43,86871888822305),(44,19109802617489906538005272892369387551),(46,4462669911486872350414054800654482),(47,8892371075658583056529),(48,67707963380129261694312481),(49,8043618172539877081231),(50,299610809352780439751368302624),(52,1134992873239355453),(53,66496713050082214595928203),(55,1117015863494377505),(56,4766908530817115286564888622915607),(61,1139532211961094177),(62,1139547609687883890),(63,12214255649),(66,7890565457472423925014783756255249),(67,19647258389713345988214801),(69,86871082655759),(75,8276139231400080858977336694308914),(80,557121380504172481232485064840),(81,9335173996571838972018),(82,4192877687674215211631825992392432482469347382),(85,11843327642267988451354),(87,1058472921126355058),(92,117570471175457090184601610),(100,2535548817783202240660741470543901),(101,614089290592777470955982954560),(106,1013431425616298014),(107,2028471242300489109506482273075206),(108,916177787583101432530488442964),(115,8338914727845095194738),(117,1121528813869506649),(119,9335137963375833579550),(120,8855473083357954695207),(121,123709554942097),(122,10884029392041627942946),(128,4462655047742924050855373231497355),(130,1121525515335147634),(135,1121528813869981841),(139,120960977616923),(140,118477903405421912725274630),(144,123709554925713),(147,47755447819081320650424334),(149,8855405529915917942896),(151,11806749441829015871520),(152,981871590655082529),(156,53199119357155448965939336),(157,1134992876326101023),(159,16107618358),(161,75264155639660752584114328),(162,6715303973296984735777),(163,1135039612953878729),(164,9298280541963685781725),(165,1013430876867109017),(166,6899375048331557519377),(179,136905372827849),(181,139104395567159),(183,122407096840658888262115334),(187,1825580289944514897476308764278790),(191,127008157278374),(193,123155772473377),(198,9335137998015349612658),(200,9335174030111171895410),(202,623988277582909994478114914452),(203,3383607),(204,71946777681972486200700469567958466566),(206,8892168412026620747834),(208,123709488177312),(209,8154168030943002083464),(210,1116996623853338792),(212,123709823565878),(213,123707273224246),(214,9335174025161289031864),(216,26296534919090934823247901),(220,104576326557677776622018591),(221,121510397894811),(224,127008761258150),(225,539779337260333621221463228444),(231,15101263905),(234,1121523314097250473),(238,86871620321313),(246,1040455773166362759),(247,9335047883686570516513),(248,123155772538913),(250,711652313672458273),(251,123155504037921),(256,1013409982253522998),(258,123155771678753),(264,1103501218133999731),(268,132505983983792),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(276,14905419600110310195234),(277,95117554827398),(278,74962293205176722878677106),(281,9335038905074752634913),(283,981904030141407347),(284,851282596369686643),(285,194620672491619),(287,11437526291494759424041),(288,1499215),(290,10847144907794660253702),(292,10551947481160811274251),(294,41875712499089411993539923866178617458),(297,819750800968704134),(298,8486515705333084250312),(304,239478555724302879372056982676053456799775627191435274),(306,123155906789409),(307,9335174030110500823154),(308,9335174030110031011954),(310,8671010169867235590258),(311,1053962170041901149),(317,542278793642921171429886263318),(319,126458670014677),(320,10994736874783114616842),(323,767611684168065468537604784168),(324,511804786755282129721090455014657052999714),(327,1121531011081502901),(334,13651694059682269716535),(336,1414190210337841178),(340,596756922371597863262438375559),(341,1053965468710854689),(343,136905372786861),(345,128657894129697),(346,1049459124130234482),(347,71333560125763489681875089),(349,6369444173129812637842476311650351),(350,15705309280),(358,1134975282328117279),(359,8892389116448727556210),(361,100067437764751),(362,37781108803955435071840270),(371,120960977133715),(377,596758736313779134917015617704),(378,810745251450986635),(380,37782326473739374294351901),(387,117570471193471488694116358),(393,1445706064028319770),(394,11289920813158069854226),(395,11289920815357093109778),(396,986406526230118547),(397,102816485367922),(398,99517816004722),(399,1966239),(400,1017931725567844466),(401,767588113214203474190635679766),(402,837769598330101906),(403,963853890725093465),(404,12987052816778924777545),(405,136904298823840),(407,1080987066475348001),(411,390660774542806199975480254115423709274138),(412,792729752825061391),(413,7870367244415686452791706793541649),(417,1121520017105748125),(418,986406530055766216),(420,7969808679346279465096),(422,1013396787240902687),(423,9335137989215363416119),(425,136904298463389),(428,12986944727088460570656),(429,262474119626695491017844785186),(434,1135043453391888462),(435,1134993975837728793),(436,37783396492986988307603485),(437,75264524660127114651353202),(438,66499000662538279307149450),(439,792358098593123057195991621664),(441,968390481808662663),(442,69823436044552615561871474),(448,9335174030107346280562),(450,4125806661722910743014263376384913609589063714),(454,114852565094406981989965883),(455,55315034689386229911437448),(456,9187564043223428407410),(457,12617964804669589348383),(458,36574286205931623916429337),(463,68007981018575742002372745),(465,6491138682434297600114784385359897),(470,139104396050479),(472,9335174026812032729202),(474,9187577556224219463794),(475,37783396492984790827851801),(476,29319808829428677921341469),(477,8154447287109207785622),(479,136905372827879),(488,5111781294601472406989464989786182),(491,2515266397298923014271456770277404),(492,4746623645332425819207001845456928),(494,1425487),(495,2535600816705977789725482202652727),(509,5756041752418271895585),(510,9335174026812368273522),(511,86871888511009),(515,71032915284528045936205938),(516,990912328974901402),(517,1058470172011749515),(518,616566986015761324875837718642),(519,8670987639222433071242),(520,549957784193497929607120731413282958934050),(521,37783175050993312446734415),(522,14794739153262386675778),(525,118210990121095),(527,1139544861915750605),(528,1139531116678127770),(529,14228750536),(531,3579060206902842753046),(532,537320987417808517285672173590),(534,1117021365481447511),(535,846849518089030855946956030024),(541,309521584070553912365539541018),(542,122406174417886809864421391),(550,29319845736435318991872026),(552,18136064199188913963876374),(553,8892398125847945208020),(559,1139527816330846322),(560,1008923974476439630),(561,2028466290842674116885172300431366),(562,16107987058),(567,1013429227599626264),(569,70730278001254219290083443),(573,1032495794575179479080858001434),(576,517249969260297448407461202620828797698114),(577,132504641470633),(584,9187564043225642967215),(585,8117553797862142460051),(587,8782716688776668839248514517295126),(590,215426352729881618392866275342),(596,76473745654662473360932978),(597,123157047541793),(599,131956428898385),(601,34155733486830477442940945),(604,9187537021624724111406),(605,963870386419859479),(607,9335169526510470668403),(609,7505328435577908255056601729613842),(610,282280555275775397087943393298),(611,846853145309220564801958363154),(613,118211795902578),(615,120410819158130),(617,117112149532786),(618,120410953375858),(620,118211661160562),(621,120410684416114),(622,981902380739747955),(624,8080637785666051260531),(625,981901281160478835),(626,626472924403049035414726164632),(627,65289410557456870878118033),(632,139103322202272),(633,16617236399593237087901235419493253126),(640,309521584070535900715809177632),(641,1032479775902164654429017956383),(646,9298276029017134923869),(650,16711991465),(651,134705007009907),(652,73752592532275843088703636),(655,1040450275608019079),(661,122408203798455938494070850),(673,14362820694),(675,136903762043084),(677,777492843671939859775008243771),(683,136905372663977),(684,1085467577432727686),(685,136903761952921),(686,68312278770055771986509938),(687,1053941280730898604),(690,9150593986187843231944),(691,75264635291046463315312792),(692,9150598488137263218840),(693,27505276271257128777539606),(695,96723216208173269390852128),(696,76171514199764864320847987),(700,138550948626493),(705,1013431426757615773),(706,37782916774043986778521632),(719,542278794823679445675146977338),(722,9335137998014275797193),(724,9298276030114432458866),(727,132503030603855),(732,36574175444400187866800160),(733,123709890822301),(735,529893348768457662137108791310),(737,139103321661585),(740,8264852994036614610977),(741,11843327641718031310870),(742,12987016787981636984849),(743,8043618172539943247899),(746,1121523315976626377),(747,29319845686869884500394006),(748,27506087995559712257204246),(749,1585388571379564624),(753,1139547611097555175),(759,1139543211574140983),(761,15705333875),(762,129208120270962),(763,15705358563),(764,15436898419),(765,8671010163816297185394),(770,76171514199764863649734771),(771,1080949679992578107),(772,130304208887976),(773,30908242676918713102727459530913218592),(776,36574286156377732552253472),(782,139104396075177),(785,61356343022191452939870230),(789,5030631862445970836595770831593519),(790,96722920790031218923503648),(791,940939013525403961419945697309),(792,13282160193960348811304),(801,9187523502580377649304),(802,15100805209),(803,76171477306278366437531848),(804,2515308503280075556285756197109812),(808,309512515282083774287235506190),(809,7626810007714493832351594782195768),(814,76171477279255116050219122),(815,2398324453952106733582),(817,1139539913509404845),(820,129207784546474),(821,1058470170803470504),(823,13429734148749316948012),(829,1058458625931321514),(832,1121528812594897041),(833,19647221500728248306376718),(834,1135039063399170220),(835,1966314),(836,995413179554685074),(839,128658296733720),(845,14905473672996545216558),(848,940940819941210074808477777952),(849,37783101264017565484982304),(850,209530010150096005081521412084636491548285924710367238),(851,27808651527870649867649046),(852,8523413684433464844422),(855,126035128862779262621941786),(859,41875712444584986988392238206501191712),(865,2398346975798534291481),(866,8892109854235006476430),(867,1117015867252736089),(868,134155586912370),(869,134155586650226),(870,134154512908402),(871,124258908258418),(874,13872496542212319518776),(875,76473229100791863664885874),(877,13724918087124272185396),(878,71032915266511999635472498),(879,1085496717980836020),(880,139104933027954),(881,136905641074802),(882,136905640812658),(883,8670960626972396986483),(884,139104664068210),(885,76171477279255118063509618),(889,9335137989766931775669),(890,1582191371073917348503010435743750),(891,124806650757288),(892,1117027411990839411),(893,123709487841433),(896,859166961513258265664530341919),(903,139103322218696),(908,119311441690777),(910,849264650346164774728439889952),(916,2398324453952576544793),(917,121510196109427),(918,139103053766856),(925,14351864145614343323654),(926,11843201539279130345503),(927,14499438098204019736582),(928,14647012050793696149510),(929,14315123789751604543522),(930,2312442300355490579888528234397714),(931,14942159955973048975366),(932,15089733908562725388294),(933,67964488909673283996701188193312374818),(934,3449143),(935,3514655),(936,3547451),(937,9187446934790850691186),(940,837768498281513018),(941,3481873),(943,13873000950870357991512),(945,123709487784081),(947,3449113),(948,3514649),(949,3547417),(950,10469367836),(951,9187564034978970435768),(952,3416349),(953,66497856869815823421882521),(954,3383583),(958,1121530462063755417),(959,3547423),(960,14499591230488700059682),(961,9335137998565105172637),(962,14794739135668052885538),(963,1121523314298642585),(965,990912324880752787),(966,3186983),(968,3187043),(971,517287690242628605853346771535619414253600),(972,3383599),(973,2271877479334687806636249575604240),(974,2398324455051618361358),(975,3186995),(977,1085496717980950733),(978,13651153631026661179442),(980,29319845682366284872990737),(982,3547447),(983,10551893412126692425745),(984,3416379),(988,11584848044704326213661),(989,2398346971400487747601),(990,711649014735487006),(996,3547457),(997,3187015),(998,71636972158769917806723212),(999,66800678634040638034854036),(1000,14647165200672710262850),(1001,123314123386405015691821122),(1002,14942313105852063088706),(1003,15052993570294320398402),(1004,968386083359498375),(1005,614090803521236657890551857184),(1006,1135030266232520905),(1007,123709622509772),(1008,1035926881885814886),(1009,123155906691105),(1010,3383631),(1011,8670983144970533838963),(1012,3481935),(1013,1017933924591100018),(1014,123709823328401),(1016,3187027),(1018,10551803340134145040398),(1020,38386042735230309766337391595998986354),(1022,3449175),(1023,3514711),(1025,1080944184179867760),(1026,1139547609419292786),(1027,27808651527885493341773846),(1029,8560329705972183711912),(1034,15436824666),(1036,1139544862318362829),(1037,1116991675178483832),(1039,1053922586415644719),(1040,121510733349021),(1043,65288746582760457151651976),(1045,3579064710499651502097),(1049,284753715345052498618726211606),(1051,136904298930380),(1052,9150422813659485626426),(1054,126456119361560),(1055,1860050425496748082),(1056,3416435),(1057,3449203),(1062,16644915320),(1063,132503030833198),(1065,123709487775768),(1066,123709622419609),(1067,11806461178467179749408),(1068,837756402579759239),(1071,97024930938033243708383254),(1072,76171477279255118197964914),(1074,65289853400914029070958728),(1075,98968060395688),(1079,139104395698349),(1080,16107405340),(1081,9187564045425672847533),(1082,10604134430),(1084,11806208973589243494429),(1085,1139539913106604205),(1089,581898317464849823625718743178),(1091,968358042658750528),(1092,1139534415280136306),(1095,1139531664017686696),(1097,16926990787607296603275286),(1099,123155906756641),(1102,1139534415279685789),(1104,1008889885924794401),(1105,15201202613993601466400),(1110,16106774592),(1113,76171514199764863985320051),(1117,8855446079355061403737),(1121,139103657795800),(1122,106690950599804599530684447),(1128,1916992),(1131,9335174027361318961352),(1135,9298167939323516395550),(1139,9187564045425672822929),(1140,1049465171511795922),(1146,85767141957691),(1149,1139544862318485692),(1151,8486322015906839584791),(1154,981868287690743863),(1158,1139543212648243404),(1160,819735405792378934),(1162,837749804301860922),(1164,80273610948672),(1166,80273610948686),(1167,9150404801458388541468),(1168,9335174018015335997554),(1170,981883686357368922),(1172,1008886590141939808),(1174,16108011567),(1176,9298240006267967611082),(1178,262473513392659557448776220682),(1179,1121523865665069209),(1182,282270278373146871828672757766),(1184,1135006073687965820),(1185,819754099772031030),(1186,1040450275608092807),(1187,12281446446),(1189,136351656296505),(1190,16912449583),(1191,12618117929806504124441),(1192,9187564045425740357849),(1193,1121523315238314134),(1194,616566985867709920896671506464),(1195,12618009843414642122777),(1196,9003029041347177382002),(1198,596758430023459518457370312736),(1199,16643981359),(1213,1860034480363323414),(1219,9150593984536695742522),(1223,1932094823784398874),(1224,139103053611165),(1227,37781108803955435071840278),(1232,14362001441),(1236,8523382168583801094294),(1237,8671010165468786425970),(1240,86871619780641),(1257,85767141728287),(1261,8892344074404670046384),(1264,8043744286519219970071),(1265,86441406191729420733243409),(1266,10588822942266880737311),(1267,132506654736553),(1271,1139547609620979900),(1272,74960115953424575723175968),(1273,9298167937122211668057),(1276,47455983803686217311174796),(1277,76472712258655138790621324),(1278,995413729243398294),(1280,12987052816778924843040),(1284,986406526230118514),(1285,1013393482733314071),(1288,1117025214578606280),(1292,9335137998015349252265),(1294,139103321718941),(1296,15101296673),(1297,1139531116543623282),(1299,123705595469969),(1301,98967590625448),(1302,1917158),(1303,986399382491603098),(1304,86871888756769),(1305,136355147202680),(1306,9335169526511208923336),(1308,968361341193633856),(1311,1135030259721445407),(1314,139103321710749),(1315,777502511240898437642916806682),(1317,986407080079966322),(1318,16644964472),(1319,1966310),(1320,16108011694),(1321,2629919),(1322,19647258430245742634549270),(1323,11437373169657520209951),(1324,9187464955233519591538),(1325,9150666047626010296409),(1326,10551947470165694996502),(1327,1139547610761887925),(1328,19647110820264355939172366),(1329,3449209),(1330,3088705),(1331,72846488039983529633185824),(1332,1058473471284658290),(1333,9335137995266167873751),(1334,3088737),(1335,76473229073770815925461207),(1336,36574286124865180886564896),(1337,710606902247952746125117874198),(1338,76170370253843043344187423),(1339,94905288935630121780789279),(1340,1139534415481421978),(1341,3383611),(1342,1139547609419415666),(1343,594245071879327059109264850984),(1344,9150296712870456139806),(1345,1035946121862733938),(1346,284752505349182113926925770781),(1347,1085466478256726161),(1348,136355549855864),(1349,71032730754029767500349595),(1350,15827824379233628250182),(1351,279803768576604373966018437152),(1352,8855419025868775497821),(1353,86441553801713007995387935),(1354,708131022280062442320593084447),(1355,139102986379445),(1356,131956831895610),(1357,1040450275608043655),(1358,16108011627),(1359,10551947470165694996494),(1360,1139539913106628796),(1361,842271545871089778),(1362,69823546729544850863652978),(1363,11437526296992653131814),(1364,11806479192865622130736),(1365,123709890977992),(1366,10551974489564368805902),(1368,1139547609688113333),(1369,2629947),(1370,309514328670813196232205615135),(1371,995363693812990016),(1372,139104396075240),(1373,4237311749011185027091816076414821594164592668),(1374,1044962122311065775),(1375,1121523864993988761),(1376,1139547609016713330),(1377,19647258394216945615552526),(1378,1139544860841803964),(1379,8043744285425212391538),(1380,1670883296013762582),(1381,9335137998014946975859),(1382,3514721),(1383,9187564043223227007144),(1384,1445708812874547232),(1385,132503030800430),(1386,708156714351824009264122552334),(1387,15100780697),(1388,3383643),(1389,9187564043226314383574),(1390,121510666264714),(1391,2580767),(1392,1085494517279613073),(1393,1134987379708313724),(1394,123709488201888),(1395,98967926169768),(1396,29319845722916825407553568),(1397,8855274888140710928435),(1398,36574286156372784414244886),(1399,1044962122311344342),(1400,215421213946507966182341214239),(1401,1531950),(1402,1121522766153703624),(1403,2810167),(1404,65289927079803932852248712),(1405,309512515282083774287235506198),(1406,9335174030111171772494),(1407,26599578080272879938953242),(1408,3383639),(1409,132506923630797),(1411,11806461178465904492561),(1412,98967590600871),(1413,9150593984536427307062),(1414,972895730301067417),(1415,3416445),(1416,1117015865104793657),(1417,14315123807345938333762),(1418,284753715308032908034016804895),(1419,16107421726),(1420,1621353595046060072),(1421,86871888101409),(1422,1966144),(1424,9335137985368885264541),(1425,1062978720179241074),(1426,3416411),(1427,1085495068377948360),(1428,12765664863547799822362),(1429,1139547610493419634),(1431,136351656902713),(1432,1085494517078286505),(1433,1558366973212639306),(1434,1121523865665241272),(1435,1121511768487010418),(1436,9335169526510873321587),(1437,1425515),(1438,15436333086),(1439,15704768542),(1440,8892389116998886039767),(1441,9298280537015010918515),(1442,9298212941231439749181),(1443,524335),(1444,1425472),(1445,19647110820264355939139598),(1446,1058472916629209118),(1447,123709487816849),(1448,9335137998015014060212),(1449,1884224),(1450,8855148809891133005857),(1451,1544798451580813362),(1452,118211795427475),(1453,16174620839),(1454,8486340030308973068315),(1455,76171514199764863985188979),(1456,132505715417264),(1457,131956630470770),(1459,9298280541962477576307),(1460,128657894260832),(1461,8892371093802672767112),(1462,129206173802669),(1463,1302574),(1464,284755830743754298146871984154),(1465,3383667),(1466,1445719259778662482),(1467,1445719259778662450),(1468,1058472920589369458),(1469,37783211994006760236449824),(1470,37783211921949166198521888),(1471,8670987648570161209459),(1472,3039543),(1473,7969898772231695442056),(1474,1135037413930401964),(1475,3121463),(1476,1855518784631537696),(1477,26296202859679909463449626),(1478,75264155635162102235725938),(1479,36574286124867380379582496),(1480,427413762655321143917864083924467887513646),(1481,13872496542762679066649),(1482,9298275992726473170974),(1483,123709756276889),(1484,1117021357562339383),(1485,8265127720761850642528),(1486,9187577553474769576146),(1487,19647221536763092773609498),(1488,9187577559522083528914),(1489,716158662482206859),(1490,136904298946720),(1492,14020088512500852293692),(1493,1139543211641249949),(1494,7708108006276379231926934898696224),(1495,129207784136843),(1496,76473708761182572748939379),(1497,1085491216999776401),(1498,123709756219537),(1499,1139543212648317098),(1500,1139544862318485724),(1501,819742001720664094),(1503,124259109585010),(1504,12986944725439192760335),(1505,309519768837001462063827255318),(1506,37783396492986989851140125),(1507,139102986403957),(1508,139104060407989),(1509,11585073225236054728730),(1510,66195662330929307807113371),(1511,132506990731465),(1512,819734300642762767),(1513,277330306866150144393750085666),(1514,11806479192865622130720),(1515,9335174030110903435433),(1516,1693481561116835896),(1517,8634089656823047585906),(1518,72846451641947976275509362),(1519,1035946125889290383),(1520,1035946125889290374),(1521,1135039612953886924),(1522,8892371093802672767158),(1523,1013431426891849943),(1525,9187564043225642893426),(1526,626446022704158281875865084041),(1527,846816880043695580120248672326),(1528,64987289796530653948436616),(1529,851282596235452572),(1530,1139535512979595432),(1531,95668115750942),(1532,8043618171432042995739),(1533,1884319),(1535,66196068168295132548989075),(1538,27506087995559712257204238),(1539,6494042131851751071879),(1540,9298280537014675341427),(1541,9297870661063897899023),(1542,990912325082046578),(1543,119311374540934),(1544,986407080079573106),(1546,8296213655892576140887563882840074),(1547,1017933926604423282),(1548,1139544861244612796),(1549,136905573990569),(1550,118211594494102),(1551,972895731106177177),(1553,15705260122),(1554,120410617782426),(1555,10551929440923711389721),(1556,1121528813870096557),(1557,309504657042854804172140847118),(1558,1099007517198532722),(1560,1121520016703504534),(1561,139104597278893),(1562,1053963273782313164),(1563,16926990841650492131688462),(1564,11806479192865420607517),(1565,36574286084320138514333728),(1566,11806479192865622065184),(1567,12617969311018801094687),(1568,136905372786864),(1569,240186967199484584104573526038),(1572,16174096433),(1573,13873036977466138624049),(1574,124528251295934270784405529),(1575,29319698112917294823981078),(1576,123617277192009961460531234),(1577,10551803340134145040406),(1580,12765709902292852490266),(1581,29319845736440270149648410),(1582,1139547610493149365),(1583,34760233285634986286137366),(1584,1139539913509396685),(1585,136904298954967),(1586,130306826453197),(1588,1139544860908806325),(1590,104576695600647841765384221),(1591,16926990841650492131721238),(1592,9187564043225643262066),(1594,26599578134303431016497166),(1595,10551929453568162258970),(1597,12987052816778052313120),(1598,128658297323616),(1599,71335294236808805858263178),(1600,1062978720179503218),(1601,1139547609419653289),(1602,1008926173902356513),(1608,136905372278830),(1609,1139539913106366621),(1610,76473708761182569728442483),(1612,123709756276893),(1613,130307229155533),(1614,1121520016703463627),(1615,4612122915974116999197),(1616,118761685926023),(1617,136355548954703),(1618,1121523315976634537),(1619,9335137998015349260457),(1622,8043753311868605218931),(1623,8671014676764995158130),(1625,15101296729),(1626,1121530463808970968),(1627,5030631862443314122602504318738464),(1628,1139547610761887858),(1629,12987070831177367224352),(1630,132506990272683),(1631,1884207),(1632,66499000698567076326113426),(1633,1711502556964552764),(1634,12549759015),(1635,9298276030116244635762),(1636,9335137998015013953709),(1640,851282596570955932),(1641,9187514494833447813320),(1642,921139219441970303187357958226),(1644,1121530461929537689),(1645,3514715),(1647,8523377665534265466995),(1649,6493974574008512864302),(1650,1062978719844090060),(1653,1139540463198052466),(1654,1139534964968824946),(1656,15101239456),(1660,123708816728209),(1661,36574175444400737622622240),(1662,72846488039968136470396960),(1663,1085497268340605103),(1664,1058472919313989746),(1665,1884334),(1668,9335137998015014084826),(1669,7563957791726800871560),(1670,126035128903319903525101618),(1671,86749319432977109074837529),(1672,86871888371745),(1673,1040449725516537879),(1674,9187564043226247241842),(1675,36574286124867380446691360),(1676,554653358480336185025299095566),(1677,433326771706860244160326934561),(1678,123616834470152191827386402),(1679,66496823744058005826723980),(1680,93696068076206599713513494),(1681,10551929453568162258958),(1682,819750800968704143),(1683,297140974714950986839901093940),(1684,1540340479806816278),(1685,284744042757759830836367278102),(1686,1139544860908806301),(1687,11437373169657520111647),(1689,57128423418805974448898184),(1690,517249969341432039186687935647780430217282),(1693,277331515939597768003812868140),(1695,10551893412126692392977),(1697,29319845736435318991872029),(1698,86865713946639),(1700,1878069771875745852),(1705,12765709898993713274909),(1706,1139543212648267957),(1707,9335169523761758765171),(1710,132506654941360),(1711,132506654679185),(1712,1044962121573015718),(1713,1917102),(1714,136904768463029),(1715,277331515939638287204440408098),(1716,1035951070201561121),(1719,12987052816778589241376),(1720,1666456664415027250),(1721,981904029939548275),(1723,1085494518957662409),(1724,75264635322574959376261330),(1725,1121523315305160857),(1726,1058466873409265803),(1727,1058466873409249419),(1728,1085494518957547689),(1730,1121528812863414441),(1731,12618090910408166268950),(1732,5903674262249538740366),(1733,8634085152670979055647),(1734,309521584070535900715876286496),(1735,12618550336945597931607),(1737,96722920569337244593618976),(1738,1139547609419415733),(1739,16107913306),(1741,16926990841650492131713038),(1744,9298280537012527595635),(1745,111611974123661),(1746,1139547609688113266),(1748,131953609793590),(1750,15704965174),(1751,12214255663),(1752,120960977551507),(1753,29319698112935438443741216),(1755,1013428126947156118),(1758,4612122915974116933661),(1759,131956831862838),(1761,132506252083360),(1763,1139544860908757149),(1764,14020088505352482938909),(1765,126456051654710),(1766,15436529718),(1769,123615100291544634567647238),(1770,11806479223652350337056),(1771,117269494144196338226946082),(1774,122105197422654854925770786),(1775,128658296979510),(1777,1121528814138876109),(1779,1044962122311000233),(1782,819741997224288271),(1784,10551947455322220896270),(1785,1058472916428152946),(1786,15704719384),(1787,5050894460773731803735194545209366),(1789,132506721837201),(1790,132506990272685),(1792,19647258443765338347929626),(1793,98416425255046),(1794,123709823377553),(1795,8338874179505261527154),(1796,1017933926738837618),(1798,8523413684433464967302),(1804,128655075106870),(1805,544759813427198308464242081834),(1807,11437499272096421175334),(1808,120406858768467),(1809,128107534688406),(1811,96718677547955175890878481),(1812,1058469622188712090),(1813,1121528813870399654),(1814,8338896712343852466290),(1815,837756402579128347),(1816,12483174458),(1817,8855274911783164182555),(1818,16107962464),(1819,1080950781652107297),(1820,1085496717980688557),(1821,1134986279256858705),(1822,26296202859679909463449614),(1823,702640713217220636),(1824,86871082909729),(1825,810742502202261534),(1826,98967590600768),(1828,1080925489729904671),(1829,1040455773099180166),(1830,1058472917166080071),(1831,1058473471284396146),(1834,1139539913509134509),(1835,1139539913509036205),(1836,8264979100320718872634),(1837,1139543212648366256),(1838,123708816752797),(1840,1139547610761625714),(1841,1080987063387693087),(1842,9298172442926029996188),(1845,1008925627905581208),(1846,990912328639144093),(1847,1085496717980590253),(1848,990912328102027403),(1849,11806208973589243486237),(1850,1116994974383554617),(1854,1121528814205984944),(1856,10603585566),(1857,981886983951990811),(1858,128658296782878),(1859,56221766037669437796352171),(1860,1017931725836279922),(1861,1058472920589344882),(1863,9150666051479267508390),(1864,1121523315976298665),(1865,12802603403636021887036),(1866,8707921672960638042284),(1867,5030631863957386563715866889134251),(1869,71335294367411545180586098),(1870,8855419042361449373723),(1871,114852565094406981922807837),(1872,9298240006267967209642),(1873,132506721837223),(1874,9150688560678224183411),(1875,6715326496793754263686),(1877,9298239943588489093232),(1878,9150566931049000927325),(1882,990912328102273181),(1883,5903674260600472608903),(1885,1044962121572728967),(1886,792352958149339777467081490464),(1887,123709487783969),(1888,1040418382992457758),(1889,11437499272096421175318),(1890,986406527370879090),(1891,1053941280395296874),(1893,98967590600782),(1894,15705358383),(1895,118208104464417),(1896,1117024661197946937),(1897,75264524642109965081100456),(1898,284752808613717738307371589654),(1899,1139547610493157490),(1900,284752808613717738307371589657),(1901,1302592),(1902,963853886832238615),(1903,1008905284121591904),(1904,711654509138894875),(1909,1499182),(1910,10469908508),(1911,1139534963089514610),(1912,11806208974138932191257),(1913,777516413555760094553181634604),(1914,54408192818277211983061025),(1915,15033172015),(1916,96718677800160054364004384),(1918,13282160193960348950568),(1919,64986551913254707258335368),(1920,15436316700),(1921,1916975),(1923,1121498023584800846),(1924,123708548309145),(1925,10469826588),(1926,10551893420373096783894),(1927,1139547609419391129),(1929,1302607),(1930,14905473674646081077292),(1931,1135026959375114318),(1932,122408351372412926619615298),(1933,11806461196059701379097),(1934,1080950779504091151),(1935,123315045737123898500644930),(1936,1058470171944280203),(1937,10847144909444330348550),(1938,1085496717511073962),(1941,1666447868389384290),(1943,557110800890329562071922311200),(1946,64987511238522682488291475),(1947,139103321694361),(1948,139104396075184),(1949,12654858277971051143182),(1950,1966127),(1952,1121530463808970936),(1953,1966254),(1954,1062978719373934731),(1955,1139531664151781490),(1956,80273610948655),(1958,9335137998015349203089),(1959,1139509673315147823),(1960,8855419025868774957083),(1961,86742825904327641916506138),(1962,12482723887),(1963,287236849089221411937397956634),(1964,160950341171321142648986877966),(1966,131956428505167),(1967,29319661214943689786515481),(1968,19647258443764787920977935),(1969,206716307021912),(1970,1121528813870317752),(1972,20771215915288153484462613428554760226),(1974,130875075243673646803673120),(1975,66498483964537087903039633),(1976,66196547657538609962229900),(1977,616564568016476080483823935602),(1979,986374640459890766),(1980,871586261107387427777032093728),(1982,113643491624268673533354039),(1983,1116992768381034553),(1984,74960116241692341310070841),(1985,810742502202245148),(1986,1080962878159519856),(1987,1121514518809354390),(1988,111829881506892948957519927),(1989,9298212975316300472413),(1991,9187500967539676381337),(1993,284755831075917288663582760974),(1994,123155906150433),(1995,1139547611097522381),(1997,1080966175620202557),(1999,10551974491763392094230),(2001,9187537018878160076914),(2002,123155503128600),(2003,1116976276981882958),(2004,8276094665860160089353458796740640),(2005,9298275989428407902297),(2006,1134992874514653262),(2007,8486511163792654278743),(2008,309521584070553915114050027549),(2009,76473450479738993033724076),(2010,9298140900131283918875),(2011,1117015867454496920),(2012,8265123232005697019962),(2014,626472622171607639805522198643),(2015,11585046203638290464813),(2016,8855401009271242760281),(2017,7896044216647773003834),(2019,8043618171438351753274),(2020,9150666047630171045977),(2022,614091105937131996633853861981),(2023,138554170458236),(2024,15436873824),(2025,16913318012),(2026,1035907084434268175),(2027,128658297012282),(2028,128658297274458),(2029,8486484127351483146333),(2035,11879669806),(2036,309514329630111447007919161370),(2037,981871590654828571),(2038,9298240006262598221958),(2039,86871619936289),(2042,1499249),(2043,56825306493165181198278796),(2044,1139531116342124698),(2045,1035914782559707169),(2046,5829828728713110102049),(2047,7416311777693990502540),(2048,9335169515515353694236),(2050,15705358519),(2051,15436562490),(2052,15436283928),(2053,128653061382168),(2054,1053963273782337650),(2057,117269494288334069109948482),(2059,217903744039531901117022855194),(2060,1139547061341700301),(2063,1499200),(2064,16644882552),(2065,76171514199764861837590708),(2067,1053963273782313099),(2069,990912328639283339),(2070,1116971880478400527),(2071,702645114417717281),(2072,9335174027361251942514),(2073,16107372568),(2074,963870379506655255),(2075,10201473048),(2076,309521584070553915114385768480),(2079,131953878229050),(2080,16107651130),(2081,9187564043226314096814),(2082,1013430876934234265),(2083,1121523315372531878),(2084,9335110967620351402099),(2085,1966263),(2087,15704997946),(2088,981871586695659553),(2089,8117553800061971415155),(2090,70427898747188300177637512),(2091,118761685377159),(2092,16913350780),(2093,138554572243023),(2094,16913399932),(2096,8301755495981364944926),(2102,1053965468711075873),(2104,123154966626337),(2109,1917087),(2114,55312968343251016309014559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563851 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a5c74a82471455 0x1c2a014c61b1572 0x298c1d38a4d1cea 0xece40e88170ea2) (w 0xf0c1d985e11c69 0x9f405f8aa1095e 0x332474b40bf8cd2 0xb6405f43b3882e)) (q (w 0x9cc13b815103a6 0x3a54515863704f2 0xa472786290766 0xc1418e80dd0da2) (w 0xc843678525185a 0x3edc29384d91d12 0x12248188375043a 0x19dc640848d08d6))) (q (q (w 0x1b7405784170cd2 0x142fa8ced0dae 0x136471688608053 0x265205fc5f50016) (w 0x26bc4bc8a411df2 0x132c29040dd9486 0x3cf2139cb790dba 0x320416cc0390ce6)) (q (w 0x2fc10e806d0516 0x17d41398669000a 0xa2c16c866086eb 0x17d4139866908d6) (w 0x94c1178e8685b3 0x1b3c727831d05ae 0x136474483211ee6 0x141ba82d9043a)))) (q (q (q (w 0xa42fa82730cd2 0x7f60fe8d888053 0x110c29486db0901 0x2c3c40985df1976) (w 0x42c687770eea 0xb666848d5484e7 0xc8637586e91859 0xdd618286d10d95)) (q (w 0x27a215bc3e5056d 0x231458b43b39f5e 0xb645a843e58bc2 0x110e31689ae85b3) (w 0x3402235ce231ac1 0x160028033086e 0x82457c827502a9 0x3c52019c0f90a9e))) (q (q (w 0x11f402982a30e8e 0x67c39280d30032 0x2c3c0e38d530ae6 0x1f043ba8ad90ee2) (w 0x34e00085950f7e 0x240c4d78f9b0d85 0x27b47c38ed0833f 0x1d3c3df8c771ce6)) (q (w 0x2d543dc87b714f6 0x5740cf88b9135e 0x62448180e901c2 0x2654187818111ba) (w 0x1fd2070c979031e 0x240c0ae8f531ec2 0x63c7cd88dd132a 0x6040c489af16aa))))) (q (q (q (q (w 0xcdc4d7418f8072 0x293c6f9868684eb 0x63c1f880e08547 0x2d544d740e18546) (w 0xe0c0f08d16831f 0x15445f38a41141e 0x293a151c5870a4e 0x141421182a3154a)) (q (w 0x240c45c86cd0da2 0x2824094811d01c6 0x136c070857f184a 0x1f241d189ae866f) (w 0xe8e40e87ad0efe 0x17741d1831f1205 0x15fc2c388b91f82 0x27b44ca84db01c2))) (q (q (w 0x27621d1c979066e 0x11f64818d230936 0x24cc46e8e3304e9 0x283c4ca8587143e) (w 0xddc6c942758002 0x81c521804302b6 0x9d47fc882101f2 0x26542bf87750f7e)) (q (w 0x136c0708c250ab6 0x10c7b6815a84eb 0x3e4103881d1486 0x38cc2ef8ff91042) (w 0x161c13a8c7708fa 0x283c481855b132a 0x30942bf833713da 0x276213ac4db01c2)))) (q (q (q (w 0x45413a88950f52 0x283c1d1831f1206 0x136c070857f0b0e 0x9d64bc833713da) (w 0xc145878cc30d99 0x45462989970eee 0x3c241ce43a3879a 0x1b3438a8c1b063a)) (q (w 0x1f241fa8442863b 0xc74368872310da 0xf341d1890301e6 0x20dc55588dd1486) (w 0x309413a85ad14f2 0x136c070857f0b0e 0x25e419b89ed132a 0x63c2d68e6281e7))) (q (q (w 0x15fc079831f1206 0x290a079c4db01c2 0x29e446e818f0746 0x240c4ca85870b5a) (w 0xf2c7fc8a4284eb 0x26bc0f380651f36 0x161c4818275141e 0x265426d80e10afe)) (q (w 0xc7c520833713da 0x2d8a079c97901e6 0x3ce07987eb07e2 0x2a8c36783ed16c5) (w 0x2c26d80f3000e 0x9d6417863081e7 0x22e218eced10e0d 0x283c0f389ed1ebe)))))) (q (q (q (q (q (w 0x23740c78996866f 0x1a6457943a39206 0x110e7248902879b 0x2f0a23eceab1481) (w 0x12061be810703be 0x27f20cfce33033d 0xfb47a144af823a 0x164612089d88997)) (q (w 0x1602050c39f0141 0x6d415880a11b46 0x3e410485ad036e 0x1ec43dc89ae8143) (w 0x23740c78c530eee 0x1e2c05042b19206 0x265407082b10b5a 0x2243ce40a18996))) (q (q (w 0x326410589af112a 0x67c4bc830f13b2 0xc3c08a80a11172 0x132c4ca859112f2) (w 0x2864f6890301e6 0x240c4ec8337135d 0x1b9c26884228563 0x3e1219bc8210afe)) (q (w 0x1c441a585b71926 0x106431c87171812 0x1a1c07980e1066e 0x2b7c3dc439f949e) (w 0x35ec1cf44d19f3e 0x26bc26888dd149e 0xc3c50785271f92 0x45407984cb132a)))) (q (q (q (w 0x126c1f2439f93da 0x45453981e70396 0x126c79d851087cb 0xf944d7461b8932) (w 0x27b448189d9073e 0x28605082b1141e 0x12dc24c85db0afd 0x25e21cfc50f0a22)) (q (w 0x28605083e5a096 0x14742a8847d0545 0x67c7fc88210862 0x12bc09588b912f2) (w 0x293c2bf8c251352 0x38400580a109ae 0x28648184cb01e6 0x282070c5cb10f1))) (q (q (w 0x4a401440a1863e 0x215c5298d2281e7 0x293c05786868257 0xc72151c0a1033f) (w 0x2c044288a1d1d56 0x27b452084bd187e 0x27fc293854f0ac2 0x25e418f89030142)) (q (w 0x17b410482a32096 0x684023431d8412 0x17aa019caf90066 0x6862f680478b06) (w 0x290c1db83431481 0x22e482589790b82 0x6844f684bd063a 0x17ac05089ff0546))))) (q (q (q (q (w 0x265474e8d2a8343 0x82c0a688948687 0x22e44d7837d0686 0xc7450581a103a6) (w 0x240c151904b12f2 0x2f2a0a6c0a1063e 0x3d441f689950c0e 0x28418f8903029a)) (q (w 0x71c0d0c7770f62 0x240c050814d1ea2 0x5340c78f43063e 0x1d8c505418f863e) (w 0x240c0c7811513da 0x68401c418f863e 0x22540eb86990f5e 0x3d4446e89d9031e))) (q (q (w 0xc7c48180a1029a 0x29520a6c2a307ca 0x26bc4bc8ed1022a 0xc1425b8ac0831f) (w 0x149c4ca83a9187e 0x1f46d28d2d0786 0x2a442c68a430dc2 0x1ddc3d889ff0b0e)) (q (w 0x1d120d0c7790ffa 0xcc412c84b7100e 0xc1420084051582 0x34bc5c589af0522) (w 0x29f478783771f0a 0x45450f8933100a 0x1dd43df87790e9a 0x89c13941d798ee)))) (q (q (q (w 0x193441a884b0cde 0x316423c8d350faa 0x14b429481d71486 0x17742eb85271176) (w 0x2c9458788130342 0x287c63b87770eea 0x27b408a8a0f13fe 0x31c72480010dfe)) (q (w 0x25e40a68a0f0142 0x68618f89030b22 0x177465d83330c91 0x10fc53188130e0e) (w 0x313c5c587790eea 0x79c08a8c7715fe 0x25e450f89af1da2 0x27b40d08fc91482))) (q (q (w 0xc7c48180a113fe 0x6862c8814d141e 0x32ec19984450c91 0x204c38387090bba) (w 0x31bc3bc877514c6 0x26520ebc1c7189e 0xc14551833d0752 0x1b4422286cd0c92)) (q (w 0x204c38387090bc2 0x1de43ba87b114c6 0x287c00580070eee 0x163452081a109b2) (w 0x2844ff814d141e 0x92404184b484e7 0x404c3e880b90fde 0x2762151c0010b12))))))) (q (q (q (q (q (q (w 0x24cc2f082a318f6 0xa8e23b89ff143e 0x1c1c36884650d91 0x724151881714c6) (w 0x40c290871904e6 0x75c08388b909b2 0x27fc0a68a0f1482 0xc7c4818a1f0142)) (q (w 0x9ce0d0859112f2 0x240c4ff844d13b1 0x2840a68a0f063e 0xa8c76882728547) (w 0xc7c4818e490b22 0x1482139c14d141e 0x149c52d82a3823a 0x68426c814d04e6))) (q (q (w 0x2c9423c857284e7 0x1a9c2eb8777098a 0x14e429e858d038e 0x2b0445c8a4303c2) (w 0x148408180e3023a 0x27fc50f80c70a4e 0x534507831f1206 0x2840d084d90a16)) (q (w 0x1b0c4d740c784e6 0x161c521807d0786 0x1dd440985dd1976 0x1f60f08107038e) (w 0x1f445c85550545 0x68426c8273018e 0x2844ff859112f2 0x534507831f1206)))) (q (q (q (w 0x31e000852a80fb 0xa071c0010e81 0x43a340038002 0x6860008748829b) (w 0x1f42139c0011829 0x420a431d8002 0xcf600087d48663 0x1f5a1f2c0011625)) (q (w 0x439d44158002 0x11f6000873e88f3 0x5ba257c0011a4d 0x46e9416f8002) (w 0x13160008d3a896b 0x3c7a265c0011e31 0x406444d98002 0x10f6000843c8193))) (q (q (w 0xc1a05cc0010171 0x40bb43078002 0x14ae000893c82ef 0x982279c00109e5) (w 0x43e942618002 0x14f600086f48a73 0x2122c8c0011f51 0x47b440858002)) (q (w 0x175e00090128b97 0x1a922edc0011575 0xd2c10840018002 0x66e0cd8bf88423) (w 0x22822e7c1bf0b9d 0x7943d4462d8ba6 0x19265f38a6e83cb 0x3d7a0edc1db1a85))))) (q (q (q (q (w 0xd343f1464d83c2 0x15ec8298604869b 0x264c77c8a3a8cdf 0x1a9651e8977135a) (w 0x1eb4200835f12c9 0x1aae28988010f92 0xd8a364c1d31931 0x23c0d046cb8622)) (q (w 0xb3616689088daf 0x13542bf46db942a 0xc4423c83e48dbb 0x179a188c35f0daa) (w 0x22fc2a7813b0b76 0x105c48481d306ce 0x2852375c909147e 0x26d409d81e70242))) (q (q (w 0xd9c45f87191212 0x78c4da41218dd6 0x48648481211136 0x4ee1bf8d210e0d) (w 0x2a471d81fb1b65 0x80e1018b9683c7 0x38ba1b3c4911881 0x3f4a375cb5d0d2a)) (q (w 0x1bd65a990070b0a 0x2d4c80386eb1c01 0x1bd633686f48dfb 0x1561d380550751) (w 0x77c5078a271171 0x240c5aa8e3703ce 0xf4401470b935e 0x81c0aa815901f2)))) (q (q (q (w 0x2ae05584028e1b 0x26bc7cd8e3316aa 0x41c1a14727932a 0x30c471a473986fa) (w 0x15d404b84b71fd2 0x1a54124849f0342 0x40c0e48019061e 0xa4c4ec81c7021a)) (q (w 0x210c66d89ff1266 0x31dc2a188570f66 0x10041bc83551da2 0x1edc3a78a7b0f7e) (w 0x3a744ca80ab1796 0x1e6c04180b8812f 0xdec1bc80970e86 0x7240e384010586))) (q (q (w 0x1edc53d874f0f7e 0x24cc50f8bcb0156 0x225204bce9d132a 0x155402580830e1a) (w 0x71c2a181030172 0x1c3649981c918ee 0x21041c2860d149d 0xdfc3a1870d0eee)) (q (w 0x287c1bb837b1da2 0x3a7418783551266 0xf1c1e287391172 0x192c04b83cb1f36) (w 0x38842ee470d932a 0x1f1c5808acd0a1e 0x162c279473b8f7e 0x17742f08447002a)))))) (q (q (q (q (q (w 0x1da45668141027a 0xd7c637804f0f56 0x13e08381e11b36 0x178400a81730001) (w 0x5040e38aad0bba 0x7843b4874f159a 0x1ae462d4001820e 0xcc418b81730b16)) (q (w 0x1d743b0879f08f2 0x5c06684f501ee 0x7840a0813d0896 0xc4429540158666) (w 0x5cc00d858b088a 0x71c55685dd0bc2 0x1d943b58775103a 0x1c241b08333002a))) (q (q (w 0x442d87ab1726 0x14fc0f08107009e 0x174c1fa88968003 0x7e45a44015826e) (w 0x1a2c4014015802a 0xbcc74d4017923a 0x12f4564404f8bea 0x3362f885f51f12)) (q (w 0x12ac01c86991109 0x3b6c3f140f78ba6 0x3de2e980f703f6 0x1aa46928d810871) (w 0x4f62fa80f30bf6 0x1acc0d280b71dfd 0x1e433986331fee 0x11ac5ac84231606)))) (q (q (q (w 0x8e407640b781f2 0x1e419b84dd1fee 0x78607c8417083a 0xd1c0d28afd2045) (w 0x6967fb81b50f9e 0xcfc19b823701d9 0x3c6ae815102a6 0x69403b80b50166)) (q (w 0x3e412980b703c2 0xfcc0fe813d1abe 0x1a641f788cf02f2 0x2ce08d83f50072) (w 0x2ea205bcf131239 0x252c4ee8ec3170e 0x3d046148f068237 0x161c1e185170236))) (q (q (w 0x46c2ac85fa8237 0x48c4fd898513be 0x6cc0da83ef0206 0x5ec03a8ba313f2) (w 0xe403f8699119e 0x2640e983f507e6 0x3e940e980b3016e 0x3c5c1e5843a8167)) (q (w 0x3c1c47d89dd13be 0xd240a88211068e 0x13c004830f01fa 0x261401e830105fe) (w 0x1a64467817d0186 0x51401c83ef02ba 0xf41f983f51d6e 0x7cc059809d023e))))) (q (q (q (q (w 0x174c00a8fa51db6 0x381a027c1d301ee 0x13c18f40b38bea 0x46e04f8d1a809f) (w 0x45406684a11f25 0x30208fc5f50be2 0x34440e98ffd00ea 0x1a2c22182fd0236)) (q (w 0x3e5434c803901ee 0xbf4603804f0ba6 0x1a6434580390886 0x3e9407b81d31f2a) (w 0x3de02785d3002a 0x4f64c081e711d9 0x5161cd855b02b5 0x30460380751ff9))) (q (q (w 0x46c6888fef03a6 0x19aa0a8c5d30fc6 0x2d6407b41a58dee 0x208424941e19fde) (w 0x3e5420990510302 0xb34727852f01ee 0x91c65386371342 0x514037841903c2)) (q (w 0x34440208d0b01fe 0x74c7f787e305f6 0x1a547ca41458ba6 0x5160a28ffb0ba6) (w 0x78648690551cb5 0x174c3f180410185 0x30e17d81d31fde 0x8c45ff83ed07d1)))) (q (q (q (w 0x5120f9c419045e 0x26c08d81f308e2 0x10468580ff03c2 0x3fbc3f182fb1a22) (w 0x30e06185d303a6 0x342c06184830845 0x1f8c7f78d110082 0x30e2e981d305f6)) (q (w 0x25e208dc28b1e89 0x11344cf414595d6 0x31ba0f0c3cb02ea 0x1a547ed41f3820e) (w 0x3c5a0fccf171fa6 0x7ee6cb858d20b6 0x846187838303e5 0x8de5e58ab310ad))) (q (q (w 0x31ec123c0b90bad 0x28a43a78acd0492 0x72a145c58d127e 0x177c1f2849b0172) (w 0xb363a78acd06b2 0x216c2028bd30e09 0x266a179c2cd0f8e 0xc062c3858d1aaa)) (q (w 0xc461f189910de5 0x260218bc7cb07c9 0x462199c9a302ea 0x2a7c52e809308fa) (w 0xf41a441198492 0xbf40a84359824a 0xd2c19f86cc82a3 0xe0e42988b0867f)))))))) (q (q (q (q (q (q (q (w 0xa41f4c51b1a01 0x10e62fa880a8827 0x10c408e872d1981 0x111e26a8a4b1822) (w 0x1af2225c5551e1d 0xfa11fc23f06b6 0x108a01fc553024a 0x319438c435b8862)) (q (w 0x41c223ecc1109aa 0xc46db84838d32 0xfd401c812d013a 0x148c6b985248063) (w 0x41144a282548927 0x3c0a12ac41b0a9e 0x106e1fa80390052 0x812255c12d17f6))) (q (q (w 0x10dc255849302fa 0xc40e8825517f6 0x1c0e983f50072 0x17ac0f84031825a) (w 0x74c0e8872b02fa 0x7dc5f385ea84ab 0xc40e98255013a 0x10dc2498525128a)) (q (w 0x4b420d8007025a 0x7a4465403197f6 0x17b204ed02f1102 0x1a647ca412d97ce) (w 0x2f404f81f78072 0x9940e9871900f2 0x2e0a04fc7e3007a 0x1dc21180090866)))) (q (q (q (w 0x415c05e425580f2 0x1f8a20dc1d3007a 0xc40e9841b0bda 0x10ce2f688968837) (w 0x106e01881d30836 0x10ce01881d30865 0x179c2dd81af007d 0x54c07f8254807f)) (q (w 0x1f8c01e835902b2 0x106c2198125007e 0x99201fc03103a6 0xc40e9803f0bda) (w 0x49609e898a807f 0xc401f854f013d 0x27e5a781dc807f 0xfc09ec057112e))) (q (q (w 0x27c02b40318062 0x27e333906c807f 0x54e7ca868b0e15 0x56626b81810af9) (w 0xc40ac8e710b91 0x10c422d41af84ca 0x1a2c7e88a0f0c6a 0x3e543f188970086)) (q (w 0x110c0a8803884ab 0x1f8c12a868b0d32 0x20842da87191f2a 0x54613281af112e) (w 0x3e4410871909cd 0x6bc2da8151023a 0x5463f18265112e 0x135c0c082330241))))) (q (q (q (q (w 0xbd41ee412184ca 0x3e5421180430176 0x19c23480fd01fe 0x17242db807500c2) (w 0xc40e981210db6 0x5443f18265112e 0x3dc47ff84228177 0x74c03a806708d2)) (q (w 0x3fe3f18265112e 0x16d4410804317e1 0x6dc1a081948243 0x3e426b8f350242) (w 0xc40e980ff0b92 0x1c6c3f18265112e 0x6140c085c881ff 0x9940a880bb01fe))) (q (q (w 0x3fe36480bb8062 0x48602b8bb51461 0xc6205dc0bb01fe 0x381207fc1290312) (w 0x1bec8178129825a 0x4a4440412d83a6 0x232c37d885303d2 0x74c64c81d3025a)) (q (w 0x3fc01880b68253 0x2e8c241412d8176 0x5461fa80390246 0xe47d280151ded) (w 0x4a4096815107ea 0xfec494412d8176 0x60c09181d10132 0x3fc018812d03e2)))) (q (q (q (w 0x4b605d812903a6 0x62c0be83fb1735 0x2ec07f8129025a 0x81401c40bb8062) (w 0x3bdc01c40ff87ea 0x18b451c412987ea 0x13347a4412d8246 0xfd42a48039183e)) (q (w 0x8e40db41518062 0x3b45ef89fd01e6 0x7f40bc84cd01f6 0x41ec0a8862d1232) (w 0xfcc01881d3025a 0x3b6094841d01fe 0x48c00ac0151f49 0x4a407f80ed1746))) (q (q (w 0x304138804881db 0x5ec0804049817a 0x1ec3ee804881f7 0x26403a80fb004a) (w 0xc40e98123025a 0x3d240bc8d1e8093 0xc45d181d300f2 0x207a04cc3f50072)) (q (w 0x3ee110821d0cca 0x3e47fb8c7f1e05 0x2b7424780fb02f2 0x541fa80390132) (w 0x3b40248ba30062 0x5607f80790176 0x6d405a86b51e79 0x3074711803901be)))))) (q (q (q (q (q (w 0x7f40bc842307ea 0xc47a4409983a6 0xc404c80b6816b 0x2ec07680491746) (w 0x2fc204cc01501fe 0xe405a817917da 0x942e3807b07ea 0x1245d180150132)) (q (w 0x3b407f80bb03a6 0x3c4c83840158252 0x397404e4015802a 0x74c2f6854f08de) (w 0x13e42114049802a 0x74c0248ae48133 0x7ac3b64049802a 0xe470285831692))) (q (q (w 0x3afc42981cf07ea 0x23b200ac049002a 0x3e52024c8c903b2 0x1a2c197409d8482) (w 0x2de07b88d0816b 0x37e75f80150279 0x3e54076c6951ad1 0x37e00a80df01f7)) (q (w 0x3dba07fc11d1505 0x2d64290842301d2 0x27a080c11d01f2 0xd1c00782a70d22) (w 0x55402080e90366 0x4740e98af90a42 0x3e00a8f9501f2 0x1a2c38582fd0431)))) (q (q (q (w 0x3c020c3dd1f2a 0x1e424784891f2a 0x2d6400a85bb0846 0x27e2a984e6801f) (w 0x3a67ca8df30555 0x1a4405a867320d9 0x1b6a094cf950247 0xbf479c86b10ebe)) (q (w 0x2f2c3d980b514c6 0x1a6401c83f100fe 0x3a4094849508ea 0xf0c092806f1f2a) (w 0x149c2a7855502ba 0x1e408081b5037a 0x74c04f8423001e 0x47400580150176))) (q (q (w 0x3e07c80df16b2 0x3c3f1854f0065 0x47400a803103a6 0x3d72007c0151d9e) (w 0xfc403f403396be 0x10ec34c830f0072 0x79c0ba803300de 0xf2c2c38f95190a)) (q (w 0x337c4c886db024a 0x99406f80bb004a 0x2cfa019c015039e 0x3c01988f901ee) (w 0xce00a81cf01be 0x3c01980b71349 0xe2019c0df039e 0x73c0a9409f9dea))))) (q (q (q (q (w 0x1a2c7ca40b5802a 0x1acc03187cc81d3 0x302094c2ff0d8a 0x18e0da80630b5e) (w 0x18c07e8d5f0019 0x3e540e980b50252 0xc400785c900ea 0x540e787e304ca)) (q (w 0xce06f80bb0066 0x7da031c2fd0071 0xc400785c90136 0x54019854f0fc6) (w 0x1d40308494816b 0x48c02087e304ca 0x2d405e8f95029e 0x1f8c2e4842300ea))) (q (q (w 0x153c2a4855304ca 0xc40e9800f0066 0x11c0e7400f802a 0x54007889700ae) (w 0xf347ca400f83a6 0x4dc01f4015801e 0x3afc4294031802a 0x3c1f780150062)) (q (w 0x5633b8cb8801f 0xb7417286b5146d 0xce83d906c8063 0x10fc2f0403f8ba6) (w 0x166c26c85390a22 0x348c00d83628083 0x6e08a8775032e 0x1f2439983c310ad)))) (q (q (q (w 0x1784538881d0da2 0x1b4c6968a3c808f 0x12c426540618da2 0x96411483d70f36) (w 0xd8414d83090582 0x1f243d6856f06be 0x30ec3838a7110ba 0x286c497899300c2)) (q (w 0x33ec37f858706aa 0x18646d89ad007e 0x1efc4288c4b0add 0xd547618197016b) (w 0xfc67d8a370dfe 0xfc05a40bb935a 0x33141b040b58dfe 0x2f61aa80b5032e))) (q (q (w 0x183c19e882d0c61 0x298c384844504ba 0xd8405e84050f86 0x28f402380b5032e) (w 0x18464f85990b3a 0xd5450d80bb1326 0xfc67d8a370b0e 0x2c6401c4047935a)) (q (w 0x18c2030c25705f6 0x264c70f825d0c1e 0x1ad40308ec718d2 0x28f419e816b105a) (w 0x1b4c314844508fe 0x1c2436a85e10da2 0x65c5318acd0e0e 0x286c3df87c30f8e))))))) (q (q (q (q (q (q (w 0xfc67d8a370b0e 0x65c05a4061935a 0x184c41f80b48177 0x1e3439982870da2) (w 0x387c16082590e86 0x2ec50d892f061e 0x26b401f8cfb146e 0x240205ac32d06aa)) (q (w 0xe41fa88b7020e 0x18d422c8ecd02ae 0x1bcc1a88b610d6a 0x2d44c98c69152e) (w 0x26b401f8cfb146e 0x160205ac2dd0206 0x61c67e8b850916 0x2d47c58b450d4a))) (q (q (w 0x33ec51b8587046a 0x215c14d83c3008e 0xd54030856f135a 0xf0205ac03f0dfe) (w 0x1a5c11f8609060a 0x214401c8b7319fa 0xf3c0c3870707da 0x3e2c5a286a50da6)) (q (w 0x24bc763816b147a 0x215c14d83c31436 0x2ec37f80610ade 0x26b401f8cfb146e) (w 0x3ad205ac0b506aa 0x3e2c5a286a50c8e 0x2ee2c389ad007e 0x1c64399850702ad)))) (q (q (q (w 0x27ac05d867d146a 0x24040838115116e 0x9dc766803907ea 0x33f44f3864104f2) (w 0xb7408185870d6a 0xf0c37f83550ade 0x2d44d6803f10ae 0x1840238cfb146e)) (q (w 0xeca023c9ad007e 0x18e439640618d2a 0x2ee0ea8038816b 0x30da05ec0cb1349) (w 0x30676c830f0942 0x9ba065c5f505b1 0x3d8a06fc5871e8e 0x5d43bc81d714c6))) (q (q (w 0x8f4726412394ba 0x4b634c89468253 0x29cc4628bc10395 0x1ff409d850e826f) (w 0x2d2209dca630e9a 0x98209ec03914ea 0x1dac1be8c2702e6 0x244c4c687c90efe)) (q (w 0x20cc40089631302 0x9820a7c1091b0e 0x5c43b4874f0f7e 0x3b0c63787ab032e) (w 0x25b44c4837d061e 0x53c49189f71346 0x12dc63a414f8212 0x31c427f804c82a3))))) (q (q (q (q (w 0x13603b86811852 0x3b2c567868b1f09 0x9140a6878e80ef 0xc3c25e898882a7) (w 0x2e420abc6bd0d76 0x5ee761817987f2 0x11e411483c70675 0x2c1c0e58113029a)) (q (w 0x5c440e87c90efe 0x12b441585e102da 0x243c4b88bd110fa 0x4dc4c0417d92d2) (w 0x60e08a8987130a 0x10146b780ad0a79 0x205c00e816d02e2 0x4ec76a8c6f0f86))) (q (q (w 0x246c4ee894b0b7e 0xc3c0138115026e 0x231430d8d6e815b 0x1efc00d84b4830b) (w 0xc3c68e8c3d0156 0x58c353401b8796 0x1d440bd8c3c82c7 0x390a0bdc7c90f5a)) (q (w 0x278c44841879aaa 0x454419418992ea 0x23fc08a8e188317 0x31b446341af9d0a) (w 0x58a0d9c1ab12da 0x25f44708ead022a 0x6cc250839282c7 0x1dfc3ff8cdb15aa)))) (q (q (q (w 0x1b4c35d8847108a 0x231a0d9c4bd02c6 0x16547e380c70316 0x3a4c59441b58b26) (w 0x17f411d8823036a 0x58c0d985cf0af2 0x6ac4634163897a 0x6ce1e58bc5046e)) (q (w 0x2fba0dac3cb1ead 0x396435341cf8a4e 0x140c3bb41d18b9e 0x8c06b41d58796) (w 0x30fc1b085e1087e 0x5c40cb8acd0a22 0x1efc3e3871d0b36 0xf2c77c806514aa))) (q (q (w 0x5f44be402386fe 0x150c4b289631616 0x241c615889880cb 0x51c410417d9332) (w 0x274448d802283d3 0x36b48278115026e 0x21d421688d1109a 0x208402180c483d7)) (q (w 0x1c44b440c5840e 0x14bc0114071822a 0x7de2978c428047 0x348a07ac0f5050d) (w 0x19c43c141fd93ca 0x2eac5e486f6840b 0x29241e58bca8467 0x282a11ac9b312fa)))))) (q (q (q (q (q (w 0x153c444423995ae 0x8fe5498a0b0a86 0x4c40ef8ad7115d 0x1132098c9a3037e) (w 0x1132122ca130a1a 0xb3212ac2bd1f16 0x177419482490a6e 0x1f1c1808775159a)) (q (w 0x28641b787590f7e 0x263434c803902d6 0x92634889931226 0x5cc29d853705e5) (w 0x113468b83cf07a6 0x266c369858d16fa 0x26644b18e750492 0x262c4c689131302))) (q (q (w 0x206a0b9c69d0c1a 0x113450c816b1f9a 0xe4509884d12fa 0x5ac46342498d32) (w 0x163c6aa82331f06 0x8ce338844d0b0e 0x2354188855319bd 0xf2445886f70a86)) (q (w 0x8dc108816b023e 0xb6450c823312de 0x47e0ba86990072 0x2e425b808f1809) (w 0x14ec23185d70a42 0x43408885430a4e 0x31bc5c580470206 0x1134187837f0b12)))) (q (q (q (w 0xaf44978a1b1b5a 0x11e0ba8691023e 0x286472285871791 0x23440b5844d0ce2) (w 0x9240238965134a 0x5cc0ba86990072 0x96407a40478482 0x1f1c3d584051c3e)) (q (w 0x31bc1e383c50516 0x25fc187837f046e 0x11342c6893f1452 0x8da07ac1750d32) (w 0x28544b7811f8796 0x113207ac17501ea 0x26944da82338b1a 0x11c12280f50493))) (q (q (w 0x1834120817302ea 0x15d424f849c808f 0xfc403f81150e02 0x49403784bd02ea) (w 0x6fc023800f1342 0x34fa023c6990072 0x5ce3df887f0eea 0x5ac37b8acb1aa9)) (q (w 0x3bf212ec2d91432 0x1e0438287071052 0xc2417482ed14c6 0x34fc3ce8b4b0ef2) (w 0x150c5a7887f0112 0x2b5c4528a0b072a 0x9c6489898d0d3a 0x9c44648fc71f61))))) (q (q (q (q (w 0x39d412e899b0da6 0x26044cc899312c6 0x1a6401c86910c1a 0x25f2138c241008e) (w 0xb6a13bc84d04ba 0x396c23880670c32 0x250c5f982a716da 0x6ac5658d550e6a)) (q (w 0xb6450c8b3904ba 0x2b5c45b40678ce2 0x36b45cc821107b2 0xe4348827700ce) (w 0x127c2b940678d32 0x336c56b8a9f1d5a 0x12043db88bd0e9e 0x26cc4be8a49046a))) (q (q (w 0x1dfc08c425d82ea 0x6cc74f84c110da 0x243c4bf88c702c6 0x1a441c5837f0356) (w 0x34c328411982ea 0x1004487897f118e 0x58e0ba8579046e 0x6ac187823918dd)) (q (w 0x1a4434e811902c6 0x232a08cc25d02ea 0x8441b488a715ae 0x97408c8965136a) (w 0x904138817500ce 0xd32033c0470c1a 0x11c03381d31766 0x11e34c8039037e)))) (q (q (q (w 0x19e4c581830a85 0x26c035807513f1 0x4740f2822d10fe 0x9401480050206) (w 0x173c00088a500ce 0x163422681db02ba 0x258c73a80cb1336 0x263448989991326)) (q (w 0x3bac01c86911316 0x279a000c699008e 0x37c035cec70abe 0x32c6c582bd089a) (w 0x1a6402380390d22 0x25fa03ac00102ea 0x157204dc96f0466 0x27cc11e802907d2))) (q (q (w 0x17d40eb88930a4e 0x150a06fca29142a 0x46608181150052 0x5d408c8afb01bd) (w 0x1a4412a40df86fe 0x47406f8248823b 0x5d403a82450136 0x1a640238eeb0002)) (q (w 0x1efc3ba823e8003 0x5d41e48e7314aa 0x17047a3806a80eb 0x413c0b5807511b6) (w 0x34c56b88da80d7 0xf2c57d86511416 0x5d403590590d4a 0x413c4978dad1732))))))))) (q (q (q (q (q (q (q (q (w 0x3bac00080af11a2 0x1a6401c86910d3a 0x370c5064001808e 0x1ae0e980cb007e) (w 0x379c58480e50691 0x704021886109be 0x39bc20c8e8b0c6a 0x39409a40758bea)) (q (w 0x15940ad8155007a 0x2b1c19080fd0b52 0x39bc03a8caf0c6e 0x74c44b906d0bea) (w 0x108a03ac3ff001e 0x2bc72e814719e2 0xbf41f8806b00ea 0x40e9834d07fe))) (q (q (w 0xe434881bf008e 0x11ac18840018d32 0x40c4f0823d11a6 0x29ec7618e1f0f72) (w 0xdbc37b87bf032e 0xc3c16c816b1432 0x176a023c96d06fe 0x2c3c0cd84b509b2)) (q (w 0x44411b844909da 0x184461d8b7d0f82 0x1b4c77c8bc30796 0x25b41bf8047140a) (w 0x26244fb892307e2 0x4c464240479406 0xfa4059406b837e 0xa400280bf047a)))) (q (q (q (w 0x8c0cb854306c2 0x215c1bf81190f7e 0x28141f883cb12da 0x11c05780cb13ea) (w 0x268c6118a0300d6 0x449189f71312 0x25a2000c6990072 0x8e4cf89dd06de)) (q (w 0x27744b48ef913bd 0x2ae2023c99f130a 0x149c7d38b0d0c2e 0x1e0c47a406b85b2) (w 0x267c54f8f530786 0x81203ac0390ce2 0xee470088cf0786 0x267c03a82c3058e))) (q (q (w 0x150a03ac039139e 0xfc403a852f00d6 0x27740df8e83130a 0x3baa035c001139e) (w 0x1ae03580759e06 0x2ce44868acb0bc9 0x1ac1f880391e06 0x1ccc1888ea480d7)) (q (w 0x8142f98d771322 0xf0c47a85430206 0xc3c11b8b8b18de 0x3a0c4ee89691296) (w 0x40df899f130a 0x2fe38785e48137 0x25a2035c06b0135 0x4f41e583f1046e))))) (q (q (q (q (w 0x261474189dd13be 0x403581bf133e 0x2eac7a386f680d7 0x37e2188be48137) (w 0x2e7c73986570625 0x4764eb826f119e 0x3d1c2af89e71d95 0x2cec4e7811d0263)) (q (w 0x940b580cb13ae 0x1f7c33e8cfc823b 0x277408e88890a4e 0x2c8416e8d5c823b) (w 0x1efc1e1840508be 0x6c43ba8a55119e 0x4742a18a93022a 0x3c0c77589691296))) (q (q (w 0x267c4c28e830196 0x4760358001037e 0x4d631b82fb0d69 0x56e4cf908513bd) (w 0x233c78b8ad7139d 0x2c3c4eb862f0d5e 0x22ac08c8a7b15b2 0x1b0c57d87bf0f82)) (q (w 0x56c4b4894b008e 0x261474189df0796 0x1ac00081bf133e 0x149c67e406b823a) (w 0x30f45328702823b 0x1acc35682dd0c52 0x3124381415b8da6 0x21a43e48a63187a)))) (q (q (q (w 0x56c336872110da 0x27320adc6d30796 0x274a035c00100d6 0x6fc4d88f9515ae) (w 0x6000806b02c7 0xbb453f406ba096 0x2244158a610a76 0x138c27e805c8307)) (q (w 0x81c2908cdf0202 0x6f41a886f880bb 0x152433b80790e6e 0x2254103805d0e32) (w 0x161c2c4858b0306 0xf140818543089a 0x22e41e18607078e 0x8dc34383431716))) (q (q (w 0x25e476881450e72 0x46518175037e 0x183465180f50d16 0x20c12340f58002) (w 0x22141788a610966 0x40c66f899100ba 0x150c4ef85270a76 0x31bc45583c311ea)) (q (w 0x8dc2dc811f19f6 0x25a44a5830f0422 0x27644e8891b13ba 0x41040ba81bf01ea) (w 0x471a800100d6 0x276202ec0011b2e 0x3cdc52140839fea 0x8dc08f88b90c0e)))))) (q (q (q (q (q (w 0x41040ba89790e72 0x1a2c000805d00d6 0x52a07ac0011946 0x22ac4ef85430b82) (w 0x84408f8b8b11ea 0x25a44a5830f046e 0x41040ba80f513ba 0x365c02e800100d6)) (q (w 0x6fc385405d8002 0x3a2035c05d0002 0x3a6035805d037e 0x277a07acff500d5) (w 0x39042e18365036a 0x38c40ba868b1362 0x365c00789a1037e 0x1ac07480f500fe))) (q (q (w 0x458e805d0002 0x3f2411e841280bb 0x46405981231126 0x9044bc8ed10d0e) (w 0x27fc4ca89d9141e 0x474e807d1482 0x174000819f00ba 0x340203ec68b00d7)) (q (w 0x1574449851b047a 0x1a1c23281190052 0x16e467d85430a4e 0x27744e789691296) (w 0x3fd40df807d1d06 0x67c000805d00d6 0x150a035c05d0002 0x1ac58e407d8b72)))) (q (q (q (w 0x3d747ca406b8002 0x1a1c0f381bf015e 0x176035805d0002 0x602e80011639) (w 0x176252859b0bbd 0x355a035c2070d89 0x3146bf40e98842 0x1c6202dc0a700b6)) (q (w 0x10c0aa8a2f08ce 0x9044c240a781fa 0x31ec25a84d8818b 0x177c43b888d038e) (w 0x24c0448775159a 0x2b0c3df87c70936 0x53207ac3cb187a 0x8ec1658823003e))) (q (q (w 0x12dc35f86bb074a 0x2ea42c381018afe 0x5b43cc8b73161e 0x1efc3e0815d02e2) (w 0xf2c71380870f76 0xb8c64a836513be 0x22c48d89dd110a 0x6fc1f880390d32)) (q (w 0x314000864b0c1a 0x1cd44378f4e810f 0x19c45e7872d1aaa 0x5c40b681008247) (w 0x192c0e48ac302ba 0x1efc5b987990eea 0x8ec06c41018806 0x20943fb80410297))))) (q (q (q (q (w 0xb1c1d581c5096a 0x161c2cb81010122 0x2dcc5878acd0e46 0x1f043e38a7b1602) (w 0x192c2b684030f7e 0x37546b340918796 0x2c3c3df87210e46 0xe3a080c7770eea)) (q (w 0x150c0358ecb014e 0x81c009811300b6 0xddc455814d00be 0x37545ea8f1b1bba) (w 0x246c4e88039037e 0x16e08182dd0796 0x1c84391830b1acd 0x1f0453d8b0f074e))) (q (q (w 0x5b4717805b0f7e 0x7240e5815d02e2 0xb7c16182bf0202 0x277c1e5809105c2) (w 0x27744e7812306ca 0xe434c89d11236 0x6fc062808707e2 0x1a74000864b0c1a)) (q (w 0x1d645668f7880b7 0xdbc50c85ef0f8e 0x128c22e859e810f 0x1f9456684250bbe) (w 0x1efc3e3851f0a46 0x29e5a584050206 0x2f4c2ef8a6d0e09 0x29c429d83cf0b96)))) (q (q (q (w 0x18c4265882c8247 0x48c3088b7d02ab 0x14ec05382e905da 0x1b4c53880670a4e) (w 0x2634000860d1336 0x39d44b189991226 0x262c4c284ad0112 0x29c04383dc814f)) (q (w 0x258c4c5887f095a 0x1a7400089851332 0x40046aa408780b6 0x2264816881b0d06) (w 0x38fc568836e814f 0x1cd42c385b7118e 0x48e33883c30792 0x38fc5e783110021))) (q (q (w 0x3a42a14011895a 0x442ef8d6f0b0e 0x460e487f502ba 0xdfc11b81c506bd) (w 0x532074cbd1061e 0x1a6c4b481838222 0x4406781711236 0x2b340748ac30392)) (q (w 0x1efc3e38775032e 0x192c30681230806 0x4605386710d3a 0x22468c85b71aa9) (w 0x444e7888b1dbe 0x6fc15c8a1905ee 0x1acc16e808700b6 0x6fc1fb80010ce2))))))) (q (q (q (q (q (q (w 0xa5c039401180b6 0xe9c058805d0eaa 0x29ec3ad8acd0172 0x1efc3e287c702e2) (w 0xf2c61e817d1586 0x292418784ad0d06 0x24ec4be8899205a 0x121c2ef4073837e)) (q (w 0x1d6c56684150162 0x1f1c29d8537096a 0x10140f181110f8a 0x38ec1bf8a611696) (w 0x25fc49f8a291136 0x9cc411814a8163 0x105419e82230fe6 0x165c30084c50662))) (q (q (w 0x1c8402e8c7b02e2 0x2c3c56681c91752 0x1f043e3877516e6 0xf2c3698c3d0f7e) (w 0x71407a40b18162 0x2c45e88c0b023e 0x60a039c1bf00e6 0x29ec02a80b182da)) (q (w 0x47c5e183cb0d36 0x252c4ef87bf061e 0x246c4ee804712d2 0x42b6860d00e6) (w 0x1d3c05c808480ab 0x5e41bc87b70e86 0x1e52039c2ed05d2 0x444042c281029a)))) (q (q (q (w 0x1cc5e18ab50173 0xba40be817102da 0x22648168a49061e 0x6fc512893b12fa) (w 0x10445c0828680e7 0x135c57140cf8f1e 0x20ac293851f0a42 0x33c0a6804b02e2)) (q (w 0x150c081810d0222 0xba41768e3d186e 0x28a444d830f06fe 0x3a6306897f127e) (w 0x135c4108d7f1221 0x148c28f85210862 0x2c2c1c38d8c81eb 0x40c46380f500ca))) (q (q (w 0xbb40808d3f0fea 0x243c010887d05d2 0x16c34e864b0002 0x19636980870796) (w 0x85414984cb019d 0x2df42ff82630892 0xdfc3088ab51b1a 0xf2c3698065061e)) (q (w 0x1cc000860d01d2 0x21c008869d00aa 0x2f0a032c64b00b6 0x302c1bf811f038a) (w 0x1cc0df806517a2 0x21c008869d00aa 0x2c2032c64b00b6 0x47c5e1869b02e2))))) (q (q (q (q (w 0x246c4b4894b13be 0x183402a807300ca 0x21c02d869d0c96 0x2c3c2ed40558022) (w 0x1963e084ed0892 0xb546c68b7d0c22 0xf2c369830f1df2 0x28544b78b110112)) (q (w 0x281c50989cf1116 0x277c171809080e7 0x274448d888506ca 0x4403980550d32) (w 0x42b6860d010e 0x329c3ac401180b6 0x2f3c3968d55033a 0x52a02ac6710bde))) (q (q (w 0xcf41f288230fe2 0x1c1c02e8c7b0a6e 0x142c5b98a63159a 0x19c3df87c30f8e) (w 0x42b6860d080a 0x1b4c4c58985131a 0x301c48a40739332 0x5dc02589a909ae)) (q (w 0x15b42bc83d5040e 0x12e0ae899b1226 0x184429d826302a9 0x21e3698d8d16fa) (w 0x684044c4d90bbd 0x12c0e4808f0936 0x4440838c7b114a 0x1de440b8103021a)))) (q (q (q (w 0x9643828a6315da 0x1a7401c879b04c6 0xb74489898d0152 0x1a644cd83d3079e) (w 0x1b4c0398067010e 0x39d44c580551336 0x26344c2899912c6 0x1a74000864b0c1a)) (q (w 0x206a025c01100b6 0x17bc01c80739432 0x2464ee897d0d32 0x1a6401c82fd1e71) (w 0x574048823712d2 0x1cd427d83c30afe 0x1cb42118bb91aaa 0x24625f8671179e))) (q (q (w 0x24c253842b0945 0x8ec411814d0996 0x160425b845d0d82 0x2c632585870afe) (w 0x13bc14c84a70989 0x2ba439185850bbe 0x2b341d3805d0162 0x29ec3f28b73161e)) (q (w 0x1f1c0ae817102da 0x30f405587bf0f82 0x3a61e5830f0c96 0x218c14f80b10e49) (w 0x29ec3cd87e91086 0x5e41bc87b50f66 0xf2c187864b04be 0x2c60b6817102ba)))))) (q (q (q (q (q (w 0x2ad45e182930171 0x192c0b8816d0162 0x130a058c0e9061e 0x20943fb85970476) (w 0x126c08681a10bbe 0x71c63b808f0126 0x1d3c56688430392 0x2c411a87b70f66)) (q (w 0x24ec512864b0ada 0x1a644be830f1492 0x1fcc0a540b193ba 0x132c198852f1046) (w 0x17463d8597014a 0x2c3c5318acd1752 0x1f043e187c716e6 0x2e636989710f7e))) (q (q (w 0x24c24d84b50111 0x2c2c0528a008113 0x72c08180f50a86 0x31ec0b088c70112) (w 0x1d445668a630756 0x21b443588690efe 0x1e6c14f82930e42 0x375461e8bd504be)) (q (w 0x25fc1e586d30172 0x18344b8890f0042 0x28ba052c64b0ada 0x291a05ccd7f1106) (w 0x2e40ae8a610672 0x150c471846b1042 0x295c3dc823d0206 0x65c53d8aa71d86)))) (q (q (q (w 0xdfc18784050f7e 0x25042c3877281eb 0x20424d806b0bbe 0x208405c406b840e) (w 0x30dc08185230862 0x194c2938fab00d6 0x2b344288c7b0512 0x96470f87ab032e)) (q (w 0xf143cd825704c6 0x1a7430683c3078e 0x24fc1bf830f0152 0x584471815d1452) (w 0xa4c0a680ce80d7 0x3b0c1d3801f04b2 0x1efc0cb8a7b154e 0x5c40b6806b10ae))) (q (q (w 0xdfc187864b0c1a 0x212035ca29127e 0x1ec40e48a47011e 0x387c3d587a70e9e) (w 0x434088879b04b2 0x8dc63783c7078a 0x24fc51480f500d6 0xbf4054869d0c96)) (q (w 0x1ae1bf830f0072 0x17fc040c1a109b1 0x5b410a81110a76 0x36343088b7d02e2) (w 0x1b4c08f8ab51786 0xdfc03580858796 0x2c434c80a5061e 0x44054804b0122))))) (q (q (q (q (w 0x1834000869d00b6 0x14ec2cd80d680d7 0x2df40b881110f4a 0x47c5e18b731b1a) (w 0x277c3df830f0796 0x11c4b4894b06ca 0x2c403589d11236 0x244054869d0c1a)) (q (w 0x402d80110096 0x2df40b0806480d7 0x47c77c8d8d0c22 0x25bc58883cb0da6) (w 0x1ac5038a13142a 0x16c008804b0122 0x4104008c0010ada 0x149c5ec86248097))) (q (q (w 0x40c2a1851f086e 0x298c1278ec314ae 0x1f0c4018039032e 0x16dc6bf8f3d0f7e) (w 0x2840df8727080a 0x2a9c79e8f2280b7 0x8ec36088470f5a 0x12d40a688250f1e)) (q (w 0x35fc25b88030026 0x5b47198ff90b6e 0x192c0df815d02e2 0x1f62009c0a11266) (w 0x35fc40184371542 0x181c45c85430b6e 0x8dc1088b8b0786 0x25e4768805b0026)))) (q (q (q (w 0x328c00080a1028a 0x44120868b0c1a 0x3ddc05c40658096 0x233c28f846b0b6e) (w 0x3b0c3dc823d0206 0xc3c0cb8a7b1c3e 0x21045e380d880d7 0x1fc411d82870f4e)) (q (w 0x1d0c2db87910f1a 0xbbc1e183c511ea 0x1efc202885705d6 0x150c293853700d6) (w 0x252c18785b919f6 0x3cf401c83f112d2 0x27644e8891b13ba 0x192c2b6860d00ca))) (q (q (w 0x19602580110002 0x290c07483cb010d 0x24cc50f89791da2 0x1834825868b1946) (w 0x19402580110002 0x1f0434f8d4880d7 0xe41f8804713e2 0xd944ef8f3d0796)) (q (w 0x44032806b13b2 0x460088e350096 0xb3c120806712c5 0x12e81f80110002) (w 0x305c089815110c1 0x1962fa815d060e 0x1dd4566808918ed 0x30f456187bf0f8e)))))))) (q (q (q (q (w 0x1d2a033c3cb084e 0x97c1bc8539095e 0x1efc409840100ba 0x14a43bb8775161e) (w 0x1fdc58084c680d7 0x22425a8813011f 0x31dc04984a102da 0x19c621806b0396)) (q (w 0x24ec4be8a490796 0x1c40fb8427144a 0x63416785430482 0x12c00880010ada) (w 0x328a035d04b00cf 0x39c2a1807103ee 0x17d4000806700d6 0x12d404740678022))) (q (q (w 0x1efc04984a102da 0x1c477c812b14aa 0xe41f8896f1622 0x28542a183cb0d32) (w 0x42b6818d059e 0x284c493804b0022 0x12e0338f5d00ce 0xb1c39d815d1c01)) (q (w 0x1142033cac30806 0xb0c15f8dd700ca 0x2194211406780ce 0x94468081c10056) (w 0x233c2c38d7f123a 0x1fac5bc8dbd15d2 0x1947ac402b8bea 0x40c01582c31bae)))) (q (q (q (w 0xe2c1c388ab00ce 0x277c29783cb06ee 0xae4e8891b13ba 0x111423f8317085d) (w 0x1c246b78a01096e 0x2c045318acd185a 0x1f0c3e386d10db2 0x18345ea8c3b0f7e)) (q (w 0x3baa033c52f0796 0x150c033894b0056 0x1e8c0c682cf13be 0x26144e885f50002) (w 0x2ebc15a402b93ba 0x38241b88e031c9e 0x19e2fa8029000a 0x12c4e7802b0105))) (q (q (w 0x39c03e406b8022 0xac4ec806b12d2 0x17d402589dd139e 0x2f0a008c0010022) (w 0x45409d402b822a 0x1ae3388cfe8097 0x8f442387ad0645 0x148c31286bd0206)) (q (w 0x154c6bb84310be2 0x32446588210c6a 0x245c03589b50da6 0x26044b2830f134e) (w 0xd7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019715812147231),(1,1805962143481282566),(2,1058472920454586482),(4,98967590600839),(6,98967590600843),(7,1761313),(8,614089292400855646443267162143),(9,12706325284009756500756886896540661353906386953828997626322971),(10,9335174026811630264434),(11,131951194357894),(13,37361029557394780168056576227783341733437218488351),(16,14564114486),(17,792358098851404558505704276000),(18,121510666362994),(19,14362787926),(20,1058472920454709362),(21,2535585952962029359547568032579615),(22,9335137991967364071457),(23,127008760782983),(24,8634121119888098861103),(25,128657893703713),(26,986406528108871734),(28,1425454),(29,139103657795805),(31,128649974784033),(32,67797768039999964398932169738355474454),(34,8670956121169920614514),(35,96723363845178457974226976),(36,6862900449927347257377),(37,1042382087327481035551121268767),(38,616566985867926131068355354738),(39,1058472916696178721),(42,5132046387855723455063256486854711),(43,86871888822305),(44,19109802617489906538005272892369387551),(45,104090216726616907735332087905205524723051712216784466572694781983),(46,12987070831176561827872),(47,8892371075658583056529),(48,8486511197880870182991),(49,132503030603822),(50,2384751653030474076670825830598333701107488950763785510926),(51,8671010166568364990578),(52,1134992873239355453),(53,12103692864508845532192717533928916567865166144271756940541983),(55,1117015863494377505),(56,581898014015761143380039688215),(57,5132063720829809807801537520828536),(58,1917111),(59,1121523312889266344),(61,1139532211961094177),(63,12214255649),(64,2535548817784198423378719775211526),(66,170161290366622763019049973095176048214047),(67,11419330893280690195792429581101360963097230450720),(68,3925101312742167678801309775330626084567998479),(69,86871082655759),(75,326707297479799010224456539914513796038687),(76,121510196510920),(77,76473450443706896271777906),(78,123157584527393),(79,54408192741708868270538785),(81,9335173996571838972018),(83,23112760260770772417799782882279324776116856946719),(85,284745856294081232413839851546),(86,22655661806117055712910504105113961100421974196255),(87,1058472921126355058),(89,71032915243979706371031154),(90,9335174025712856965339),(91,1040411784781496353),(93,1121523314097201198),(94,614089292142412062839660240960),(95,139103322177736),(96,156544512056350575145378800630730953269270),(97,72846451389718905391685665),(98,12483747898),(99,14942407690241203429452),(100,309515236545769524621889232925),(101,9335137998015349604466),(102,4766938253766190357717882698653718),(103,36904265694237312910972332772828237290134542024738),(105,3579439764158967585178246059538173872339894287),(106,1013431425616298014),(107,2028471242300489109506482273075206),(110,792357796619945124310748626976),(111,8892371093803612315830),(112,284745856257174233466464870422),(113,1787947744971800582),(115,8338914727845095194738),(116,11802293822167368935827891598122790287963871852444646073696287),(117,1121528813869506649),(118,1035951070201372705),(119,9335137963375833579550),(120,8855473083357954695207),(121,8671010164365583343730),(123,1058472915823763489),(125,126458870874145),(127,1035946122064060530),(130,1121525515335147634),(135,1121528813869981841),(139,120960977616923),(140,71032915135853724371771415),(141,1062978719373975691),(142,72846488472331842639822880),(143,309521584070432314625576140826),(144,1013430323286081569),(145,2821372338866350286621850630917256252188221472),(146,1008908581716049953),(147,47755447819081320650424334),(148,1058472913676066855),(149,299607786041985620508739362830),(150,12281569344),(151,11806749441829015871520),(152,42041724006838206502151399992084807758),(154,132506654728361),(155,1967611635298177712997310776205334),(156,53199119357155448965939336),(158,9298140900134639370271),(159,16107618358),(161,75264155639660752584114328),(163,1135039612953878729),(164,9298280541963685781725),(166,1823976541990764550),(167,4422025862301046253849942012715033),(169,252553672137058329290067755014),(171,916141522391061676920597569591),(172,8117553798961654112403),(173,596724882332046277840820723744),(177,5234761759),(179,136905372827849),(181,139104395567159),(183,14942272545964605792262),(185,794813725584844326228759666710),(189,589389831027239135962893374267281216110614),(191,127008157278374),(194,2454411749009051605876224420995094),(195,626470506329994801637519245342),(196,5801338654073886930349219314401311),(197,284753715345052498620269723679),(198,9335137998015349612658),(199,5030631847934728502655163365056538),(200,9335174030111171895410),(202,623988277582909994478114914452),(203,3383607),(204,71946777681972486200700469567958466566),(207,131956496613490),(209,8154168030943002083464),(210,1058456975187476648),(212,123709823565878),(213,123707273224246),(214,9335174025161289031864),(215,8634112154476527411223),(216,26296534919090934823247901),(220,104576326557677776622018591),(221,121510397894811),(224,127008761258150),(225,539779337260333621221463228444),(231,846816881335075775312286113862),(232,37222805907832086584262199461485469718),(234,710615365687965782955581202463),(238,86871620321313),(240,309514329667081494149980225567),(242,3579082724898160951313),(244,76171219020334487240925341),(245,337598992448167984469492909960825789931552),(246,1040455773166362759),(247,9335047883686570516513),(248,123155772538913),(249,16926990841650492131721241),(250,711652313672458273),(252,1135033564565086301),(253,1135039062123225181),(254,26296202859673312393682958),(256,1013409982253522998),(257,123709756268697),(258,9335137998015349358749),(268,132505983983792),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(276,14905419600110310195234),(277,95117554827398),(278,74962293205176722878677106),(281,37782510941178460310331418),(283,299616248522722925113529073690),(285,194620672491619),(294,41875712499089411993539923866178617458),(297,819750800968704134),(304,29233222134314316329594321042099601097795785900042),(306,123155906789409),(307,9335174030110500823154),(308,9335174030110031011954),(310,8671010169867235590258),(314,15053047625036465766440),(317,542278793642921171429886263318),(319,126458670014677),(320,10994736874783114616842),(323,767611684168065468537604784168),(327,1121531011081502901),(334,13651694059682269716535),(336,1414190210337841178),(337,972895731106128019),(340,596756922371597863262438375559),(343,136905372786861),(344,8855446079355464384624),(345,128657894129697),(347,76473265746556739791331473),(349,6369444173129812637842476311650351),(350,15705309280),(359,8892389116448727556210),(361,100067437764751),(362,37781108803955435071840270),(364,1139543212648317146),(371,120960977133715),(380,37782326473739374294351901),(394,11289920813158069854226),(397,102816485367922),(398,1787984033285242952),(399,1966239),(400,9150643533480057020530),(402,837769598330101906),(403,963853890725093465),(405,136904298823840),(409,981886977643372571),(411,581898015048859899945064489075),(415,115461137539186),(417,39881261899389527615064919489227513878),(418,986406530055766216),(422,86871082541087),(423,9335137989215363416119),(425,136904298463389),(429,1040449725651321031),(434,1135043453391888462),(435,1121528813870317743),(437,75264524660127114651353202),(438,66499000662538279307149450),(439,792358098593123057195991621664),(441,968390481808662663),(442,124252666609715),(448,9335174030107346280562),(449,118207701319704),(450,4125806661722910743014263376384913609589063714),(454,114852565094406981989965883),(456,9187564043223428407410),(463,7140254997666629847310661516386326),(465,594258977182804472331392925718),(470,139104396050479),(472,9335174026812032729202),(474,9187577556224219463794),(475,37783396492984790827851801),(477,8154447287109207785622),(479,136905372827879),(488,5111781294601472406989464989786182),(495,2535600816705977789725482202652727),(498,1747451636638908488),(510,9335174026812368273522),(511,86871888511009),(515,71032915284528045936205938),(516,990912328974901402),(517,1058470172011749515),(518,616566986015761324875837718642),(519,8670987639222433071242),(522,1837523629186318408),(527,1139544861915750605),(528,1139531116678127770),(529,14228750536),(531,3579060206902842753046),(532,537320987417808517285672173590),(534,1117021365481447511),(540,71032952232041246404968562),(542,14942074387581001416719),(545,1080950779504500769),(547,42041521145599435150644288575350448242),(549,1139547609352282265),(550,29319845736435318991872026),(553,8892398125847945208020),(560,1008923974476439630),(565,1040449724912812182),(569,70730278001254219290083443),(573,1032495794575179479080858001434),(574,8744743097464490475634),(576,37783174906860529969782809),(584,9187564043225642967215),(587,8782716688776668839248514517295126),(596,76473745654662473360932978),(599,36272091640008665385730100),(602,15089702383366206349318),(604,9187537021624724111406),(605,963870386419859479),(607,9335169526510470668403),(610,33853944816845430664527916),(611,846853145309220564801958363154),(613,14942425704640249831496),(615,120410819158130),(616,29318849468124207614500886),(617,117112149532786),(618,120410953375858),(621,120410684416114),(624,8080637785666051260531),(626,626472924403049035414726164632),(632,139103322202272),(640,309521584070535900715809177632),(641,1032479775902164654429017956383),(650,16711991465),(652,73752592532275843088703636),(655,1040450275608019079),(670,193132550029904561722414415878),(673,14362820694),(675,136903762043084),(677,777492843671939859775008243771),(683,136905372663977),(685,136903761952921),(687,1053941280730898604),(691,75264635291046463315312792),(692,9150598488137263218840),(693,27505276271257128777539606),(696,76171514199764864320847987),(700,138550948626493),(706,37782916774043986778521632),(712,1010265462141132823407404638240),(722,9335137998014275797193),(740,8264852994036614610977),(742,12987016787981636984849),(743,981886983817388059),(746,1121523315976626377),(748,27506087995559712257204246),(753,1139547611097555175),(759,1139543211574140983),(761,15705333875),(762,129208120270962),(763,15705358563),(764,15436898419),(765,8671010163816297185394),(770,76171514199764863649734771),(773,30908242676918713102727459530913218592),(776,36574286156377732552253472),(782,139104396075177),(785,61356343022191452939870230),(789,5030631862445970836595770831593519),(801,9187523502580377649304),(802,15100805209),(804,9335110970919221928151),(806,3579060206902305873945),(808,309512515282083774287235506190),(809,7626810007714493832351594782195768),(814,76171477279255116050219122),(815,2398324453952106733582),(817,1139539913509404845),(820,129207784546474),(823,5111783787106089084667397584535667),(829,1058458625931321514),(834,1135039063399170220),(835,1966314),(836,995413179554685074),(839,128658296733720),(848,940940819941210074808477777952),(849,37783101264017565484982304),(853,3691613974217001789843216923885590),(859,41875712444584986988392238206501191712),(865,2398346975798534291481),(867,1117015867252736089),(868,123709756252193),(869,11437499269896189689875),(870,134154512908402),(871,124258908258418),(875,123615579794298910191771654),(877,1135030262003892257),(878,990912328974418034),(879,1085496717980836020),(880,139104933027954),(881,136905641074802),(882,136905640812658),(883,8670960626972396986483),(884,139104664068210),(885,1035930179481075739),(890,76171071428342751384961056),(891,124806650757288),(894,569508638951760728532879491104),(902,326710122738502948880034163708071736770591),(903,139103322218696),(908,119311441690777),(916,2398324453952576544793),(918,139103053766856),(925,794823699591872109683300106262),(926,11843201539279130345503),(934,3449143),(935,3514655),(936,3547451),(937,9187446934790850691186),(940,837768498281513018),(947,3449113),(949,3547417),(951,9187564034978970435768),(954,3383583),(958,1121530462063755417),(959,3547423),(962,14794739135668052885538),(963,1121523314298642585),(971,517287690242628605853346771535619414253600),(973,2271877479334687806636249575604240),(974,2398324455051618361358),(977,1085496717980950733),(982,3547447),(984,3416379),(990,711649014735487006),(996,3547457),(1005,614090803521236657890551857184),(1007,123709622509772),(1008,1035926881885814886),(1009,123155906691105),(1011,8670983144970533838963),(1013,1017933924591100018),(1014,123709823328401),(1018,10551803340134145040398),(1020,38386042735230309766337391595998986354),(1022,3449175),(1023,3514711),(1026,1139547609419292786),(1029,8560329705972183711912),(1034,15436824666),(1036,1139544862318362829),(1037,1116991675178483832),(1040,121510733349021),(1043,65288746582760457151651976),(1045,3579064710499651502097),(1051,136904298930380),(1052,9150422813659485626426),(1054,126456119361560),(1056,3416435),(1057,3449203),(1062,16644915320),(1063,132503030833198),(1065,123709487775768),(1066,123709622419609),(1067,11806461178467179749408),(1068,837756402579759239),(1071,97024930938033243708383254),(1072,76171477279255118197964914),(1075,98968060395688),(1079,139104395698349),(1080,16107405340),(1081,9187564045425672847533),(1082,10604134430),(1084,11806208973589243494429),(1085,1139539913106604205),(1091,968358042658750528),(1095,1139531664017686696),(1099,123155906756641),(1102,1139534415279685789),(1105,15201202613993601466400),(1110,16106774592),(1113,76171514199764863985320051),(1121,139103657795800),(1122,106690950599804599530684447),(1128,1916992),(1131,9335174027361318961352),(1135,9298167939323516395550),(1139,9187564045425672822929),(1140,1049465171511795922),(1146,85767141957691),(1149,1139544862318485692),(1154,981868287690743863),(1158,1139543212648243404),(1164,80273610948672),(1167,9150404801458388541468),(1168,9335174018015335997554),(1170,981883686357368922),(1172,1008886590141939808),(1174,16108011567),(1176,9298240006267967611082),(1178,262473513392659557448776220682),(1179,1121523865665069209),(1185,819754099772031030),(1187,12281446446),(1189,136351656296505),(1190,16912449583),(1191,12618117929806504124441),(1192,9187564045425740357849),(1193,1121523315238314134),(1194,616566985867709920896671506464),(1195,12618009843414642122777),(1196,9003029041347177382002),(1198,596758430023459518457370312736),(1199,16643981359),(1213,1860034480363323414),(1223,1932094823784398874),(1224,139103053611165),(1227,37781108803955435071840278),(1232,14362001441),(1237,8671010165468786425970),(1261,8892344074404670046384),(1264,8043744286519219970071),(1271,1139547609620979900),(1272,74960115953424575723175968),(1280,12987052816778924843040),(1284,986406526230118514),(1285,1013393482733314071),(1288,1117025214578606280),(1292,9335137998015349252265),(1296,15101296673),(1297,1139531116543623282),(1301,98967590625448),(1302,1917158),(1303,986399382491603098),(1304,86871888756769),(1305,136355147202680),(1306,9335169526511208923336),(1314,139103321710749),(1318,16644964472),(1319,1966310),(1320,16108011694),(1322,19647258430245742634549270),(1323,11437373169657520209951),(1324,9187464955233519591538),(1326,10551947470165694996502),(1327,1139547610761887925),(1329,3449209),(1331,72846488039983529633185824),(1332,1058473471284658290),(1333,9335137995266167873751),(1339,94905288935630121780789279),(1340,1139534415481421978),(1341,3383611),(1342,1139547609419415666),(1344,9150296712870456139806),(1346,284752505349182113926925770781),(1347,1085466478256726161),(1348,136355549855864),(1349,71032730754029767500349595),(1350,15827824379233628250182),(1351,279803768576604373966018437152),(1353,86441553801713007995387935),(1354,708131022280062442320593084447),(1356,131956831895610),(1357,1040450275608043655),(1358,16108011627),(1360,1139539913106628796),(1362,69823546729544850863652978),(1363,11437526296992653131814),(1364,11806479192865622130736),(1365,123709890977992),(1368,1139547609688113333),(1370,309514328670813196232205615135),(1371,995363693812990016),(1372,139104396075240),(1374,1044962122311065775),(1375,1121523864993988761),(1376,1139547609016713330),(1378,1139544860841803964),(1382,3514721),(1383,9187564043223227007144),(1385,132503030800430),(1387,15100780697),(1389,9187564043226314383574),(1390,121510666264714),(1391,2580767),(1392,1085494517279613073),(1395,98967926169768),(1399,1044962122311344342),(1400,215421213946507966182341214239),(1401,1531950),(1402,1121522766153703624),(1403,2810167),(1405,309512515282083774287235506198),(1407,26599578080272879938953242),(1408,3383639),(1409,132506923630797),(1412,98967590600871),(1415,3416445),(1416,1117015865104793657),(1418,284753715308032908034016804895),(1419,16107421726),(1421,86871888101409),(1422,1966144),(1425,1062978720179241074),(1426,3416411),(1427,1085495068377948360),(1429,1139547610493419634),(1431,136351656902713),(1432,1085494517078286505),(1433,1558366973212639306),(1434,1121523865665241272),(1435,1121511768487010418),(1436,9335169526510873321587),(1437,1425515),(1438,15436333086),(1439,15704768542),(1440,8892389116998886039767),(1441,9298280537015010918515),(1443,524335),(1444,1425472),(1446,1058472916629209118),(1449,1884224),(1451,1544798451580813362),(1453,16174620839),(1455,76171514199764863985188979),(1459,9298280541962477576307),(1460,128657894260832),(1461,8892371093802672767112),(1463,1302574),(1464,284755830743754298146871984154),(1465,3383667),(1466,1445719259778662482),(1467,1445719259778662450),(1468,1058472920589369458),(1469,37783211994006760236449824),(1470,37783211921949166198521888),(1471,8670987648570161209459),(1476,1855518784631537696),(1477,26296202859679909463449626),(1478,75264155635162102235725938),(1479,36574286124867380379582496),(1482,9298275992726473170974),(1486,9187577553474769576146),(1487,19647221536763092773609498),(1488,9187577559522083528914),(1490,136904298946720),(1492,14020088512500852293692),(1493,1139543211641249949),(1494,7708108006276379231926934898696224),(1495,129207784136843),(1496,76473708761182572748939379),(1499,1139543212648317098),(1501,819742001720664094),(1503,124259109585010),(1504,12986944725439192760335),(1505,309519768837001462063827255318),(1508,139104060407989),(1509,11585073225236054728730),(1510,66195662330929307807113371),(1511,132506990731465),(1514,11806479192865622130720),(1515,9335174030110903435433),(1517,8634089656823047585906),(1518,72846451641947976275509362),(1520,1035946125889290374),(1521,1135039612953886924),(1523,1013431426891849943),(1525,9187564043225642893426),(1527,846816880043695580120248672326),(1530,1139535512979595432),(1531,95668115750942),(1533,1884319),(1540,9298280537014675341427),(1542,990912325082046578),(1543,119311374540934),(1544,986407080079573106),(1547,1017933926604423282),(1548,1139544861244612796),(1550,118211594494102),(1553,15705260122),(1555,10551929440923711389721),(1558,1099007517198532722),(1561,139104597278893),(1562,1053963273782313164),(1564,11806479192865420607517),(1565,36574286084320138514333728),(1566,11806479192865622065184),(1567,12617969311018801094687),(1568,136905372786864),(1569,240186967199484584104573526038),(1574,124528251295934270784405529),(1575,29319698112917294823981078),(1576,123617277192009961460531234),(1582,1139547610493149365),(1583,34760233285634986286137366),(1584,1139539913509396685),(1585,136904298954967),(1586,130306826453197),(1594,26599578134303431016497166),(1595,10551929453568162258970),(1597,12987052816778052313120),(1598,128658297323616),(1600,1062978720179503218),(1601,1139547609419653289),(1602,1008926173902356513),(1608,136905372278830),(1609,1139539913106366621),(1612,123709756276893),(1613,130307229155533),(1614,1121520016703463627),(1616,118761685926023),(1618,1121523315976634537),(1622,8043753311868605218931),(1623,8671014676764995158130),(1625,15101296729),(1626,1121530463808970968),(1627,5030631862443314122602504318738464),(1628,1139547610761887858),(1630,132506990272683),(1631,1884207),(1632,66499000698567076326113426),(1633,1711502556964552764),(1635,9298276030116244635762),(1640,851282596570955932),(1641,9187514494833447813320),(1642,921139219441970303187357958226),(1644,1121530461929537689),(1647,8523377665534265466995),(1649,6493974574008512864302),(1650,1062978719844090060),(1653,1139540463198052466),(1660,123708816728209),(1662,72846488039968136470396960),(1664,1058472919313989746),(1665,1884334),(1670,126035128903319903525101618),(1671,86749319432977109074837529),(1673,1040449725516537879),(1674,9187564043226247241842),(1681,10551929453568162258958),(1684,1540340479806816278),(1687,11437373169657520111647),(1689,57128423418805974448898184),(1698,86865713946639),(1706,1139543212648267957),(1707,9335169523761758765171),(1710,132506654941360),(1711,132506654679185),(1713,1917102),(1714,136904768463029),(1719,12987052816778589241376),(1720,1666456664415027250),(1723,1085494518957662409),(1724,75264635322574959376261330),(1725,1121523315305160857),(1726,1058466873409265803),(1727,1058466873409249419),(1728,1085494518957547689),(1730,1121528812863414441),(1731,12618090910408166268950),(1734,309521584070535900715876286496),(1735,12618550336945597931607),(1738,1139547609419415733),(1739,16107913306),(1744,9298280537012527595635),(1746,1139547609688113266),(1748,131953609793590),(1750,15704965174),(1751,12214255663),(1752,120960977551507),(1755,1013428126947156118),(1759,131956831862838),(1761,132506252083360),(1763,1139544860908757149),(1764,14020088505352482938909),(1765,126456051654710),(1766,15436529718),(1774,122105197422654854925770786),(1775,128658296979510),(1777,1121528814138876109),(1779,1044962122311000233),(1782,819741997224288271),(1784,10551947455322220896270),(1785,1058472916428152946),(1786,15704719384),(1787,5050894460773731803735194545209366),(1789,132506721837201),(1790,132506990272685),(1796,1017933926738837618),(1798,8523413684433464967302),(1805,544759813427198308464242081834),(1807,11437499272096421175334),(1812,1058469622188712090),(1813,1121528813870399654),(1815,837756402579128347),(1817,8855274911783164182555),(1818,16107962464),(1820,1085496717980688557),(1822,26296202859679909463449614),(1825,810742502202261534),(1826,98967590600768),(1829,1040455773099180166),(1831,1058473471284396146),(1834,1139539913509134509),(1835,1139539913509036205),(1840,1139547610761625714),(1842,9298172442926029996188),(1845,1008925627905581208),(1846,990912328639144093),(1847,1085496717980590253),(1850,1116994974383554617),(1854,1121528814205984944),(1856,10603585566),(1857,981886983951990811),(1860,1017931725836279922),(1863,9150666051479267508390),(1864,1121523315976298665),(1866,8707921672960638042284),(1872,9298240006267967209642),(1873,132506721837223),(1875,6715326496793754263686),(1885,1044962121572728967),(1886,792352958149339777467081490464),(1888,1040418382992457758),(1889,11437499272096421175318),(1890,986406527370879090),(1893,98967590600782),(1894,15705358383),(1897,75264524642109965081100456),(1898,284752808613717738307371589654),(1899,1139547610493157490),(1900,284752808613717738307371589657),(1901,1302592),(1902,963853886832238615),(1903,1008905284121591904),(1904,711654509138894875),(1909,1499182),(1910,10469908508),(1911,1139534963089514610),(1912,11806208974138932191257),(1913,777516413555760094553181634604),(1915,15033172015),(1916,96718677800160054364004384),(1920,15436316700),(1921,1916975),(1925,10469826588),(1926,10551893420373096783894),(1927,1139547609419391129),(1931,1135026959375114318),(1934,1080950779504091151),(1936,1058470171944280203),(1938,1085496717511073962),(1941,1666447868389384290),(1943,557110800890329562071922311200),(1948,139104396075184),(1950,1966127),(1952,1121530463808970936),(1958,9335137998015349203089),(1962,12482723887),(1963,287236849089221411937397956634),(1966,131956428505167),(1970,1121528813870317752),(1979,986374640459890766),(1982,113643491624268673533354039),(1983,1116992768381034553),(1984,74960116241692341310070841),(1988,111829881506892948957519927),(1991,9187500967539676381337),(1994,123155906150433),(1995,1139547611097522381),(2001,9187537018878160076914),(2006,1134992874514653262),(2009,76473450479738993033724076),(2010,9298140900131283918875),(2012,8265123232005697019962),(2014,626472622171607639805522198643),(2015,11585046203638290464813),(2017,7896044216647773003834),(2023,138554170458236),(2024,15436873824),(2025,16913318012),(2026,1035907084434268175),(2027,128658297012282),(2028,128658297274458),(2035,11879669806),(2037,981871590654828571),(2038,9298240006262598221958),(2050,15705358519),(2051,15436562490),(2052,15436283928),(2053,128653061382168),(2054,1053963273782337650),(2059,217903744039531901117022855194),(2060,1139547061341700301),(2063,1499200),(2064,16644882552),(2067,1053963273782313099),(2069,990912328639283339),(2070,1116971880478400527),(2073,16107372568),(2074,963870379506655255),(2075,10201473048),(2076,309521584070553915114385768480),(2080,16107651130),(2081,9187564043226314096814),(2083,1121523315372531878),(2084,9335110967620351402099),(2085,1966263),(2087,15704997946),(2089,8117553800061971415155),(2092,16913350780),(2093,138554572243023),(2094,16913399932),(2096,8301755495981364944926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563851 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246203ec6711aad 0x9f46bf8f2506e6 0x1b4c0648e1b1196 0x15ec264807d136a) (w 0x245c000806b1b62 0x259418789b3134e 0x405c627406b9302 0x14bc08a827b02ba)) (q (w 0x259405e806b0a86 0x6fc5a38039128e 0x267c4d289b30002 0x135c48c406b8022) (w 0x1c6444382a90a42 0x14bc08a818480fb 0x259405e807d0a86 0x119c2368b47128e))) (q (q (w 0x26cc00081bf00d6 0x1ae008899f134a 0x126c1f2806515fd 0x35bc02e85970932) (w 0x1c421388c51402 0x14bc5a3894712ca 0x63416789b50a86 0x269c48b800100d6)) (q (w 0x267c4d289b31302 0x444cf88ad0022 0xb742c2894c8023 0x2f3c31a866d0d6a) (w 0x1962c38aab0b56 0x149c5d8815b13bd 0x31403286990bca 0x41f8803912be)))) (q (q (q (w 0x37a035d04b0022 0x3c9203ecaab17ce 0x2d043ef8453197a 0x2b5c0c940838bca) (w 0x148481582e71d4e 0x1514264857f1942 0xfdc03e8083083a 0x292481682d480fb)) (q (w 0x16b42d58ae111c2 0x58411b40839556 0x2ea44cd897f11c6 0xb7420187c1161e) (w 0x16ac31a85790d6a 0x23e2c38aab0b5a 0x1ce2f78d5500e5 0x265c45e8ad711c1))) (q (q (w 0x20c0398a490902 0x257c08a830f0072 0x1ce2a1899912fa 0x14cc2d080d712f5) (w 0x57c04984a10f7e 0x215c52a8d8d16fa 0x26342bc88c90256 0x266c36981151226)) (q (w 0x12dc08b8c768107 0x229402583b70ef2 0x266c0418ad71072 0xdbc02a81728097) (w 0x258c73a81150096 0x1cc0478543130a 0x440df806b00fa 0x2ec42f2404b8002))))) (q (q (q (q (w 0x247c01588e280ab 0x8dc0d44083918e 0x20e2bc808302c2 0x38f44ef84a107a1) (w 0x2cbc76e830f1786 0x1540418ad70402 0x150c039808f0096 0x6fc000801100fa)) (q (w 0x19242f2404b80d6 0x20e025904080e7 0x15e40b08237027d 0x42d685ab10e2) (w 0x58411b8da8811f 0x416a048c8710af2 0x135c7f640a19786 0x36dc2a784370a42))) (q (q (w 0xdfc05081031416 0x4404882011afe 0x1a7c39040a58002 0x1f041e58b0f0c22) (w 0x25a4023836513be 0x23c03980a513b2 0x293400080110106 0x16a039c06b0096)) (q (w 0xc3c5c5868b0026 0x150c8208da906fe 0x12c3068a4d00e6 0x2212009c00100d6) (w 0x3264202820b05e2 0x3b0c46781970f7e 0x25a44a58115150a 0x150c820801313b2)))) (q (q (q (w 0x44035804b00e6 0xdfc05040138002 0x16e0488201022a 0x25a44a5802b13bd) (w 0x150c820801300b6 0x1ac0258a4d00e6 0x1942f240138022 0x2f741f880391eaa)) (q (w 0x4008801300ce 0x16ac630826c8057 0x1a24430404b8bea 0x16e2fa85a71262) (w 0x3a3c126822f1d29 0x3fb423382510382 0x17d43f58067081e 0x12c02d840b07e2))) (q (q (w 0x4403387eb0056 0xae00985f50002 0x2aac31a8ea30381 0x133c6f980b280cf) (w 0xfda035c5f5182e 0x39c5ee85e500ce 0x38cc0c740678bea 0x1ce0df85790d16)) (q (w 0x1efc6808b011a51 0x1a2c01c80dd049e 0x1cc6bf8fed1e7a 0x218425b84db00b6) (w 0x1c403580670096 0xac2fa80e70a86 0x440df80010026 0x34bc094851280e7)))))) (q (q (q (q (q (w 0x11c3df81971602 0x12dc03989691296 0x1c4035804b10c2 0x17d401580e70a86) (w 0x4e00080110026 0x1f4456402b968e 0x4c0df80010022 0x1f64cb88ca80e7)) (q (w 0x174c2b685ad156e 0x2cbc29a80c08107 0x259408a89b3114e 0x2b5c03e89b4811f) (w 0x2594187808300aa 0x45404788ad1302 0x251c4b280730a86 0x260400880010056))) (q (q (w 0x407a015c013133e 0x19c45640558026 0x444cf802b00aa 0x4600981bf0002) (w 0x161c016838d0db5 0x440df809c8027 0x2eac50c8ede8057 0x121406340559aaa)) (q (w 0x1c843838293019e 0x2aa41318ba9074e 0x1b6c32983cb0da6 0x1efc428801300aa) (w 0x283c01c87b1161e 0x1a2c34c87a7032e 0x1fc588830f14ae 0x192c3068f950056)))) (q (q (q (w 0x99403781251342 0x79c5038927001e 0x1722009c011037e 0x1a6421a80391e42) (w 0x3204498845314d2 0x16dc43084db0aee 0x17d413288210b62 0x3b7c54381388057)) (q (w 0xf402f88270cba 0x2daa017c5f5005e 0xbc0358423086a 0x17d40c68bdd0f46) (w 0x30344948f5d007a 0x47ca802b1afe 0x1f8c132889703a6 0x4400781e7037e))) (q (q (w 0x1b2409040138026 0xae0008011037e 0x2b341cf40138026 0x1c7c431886b1602) (w 0x60417e86b10cda 0x1fc08a80b71692 0x110c3698635025a 0x20842db868b136a)) (q (w 0x14bc0df87e30b0e 0x267c00789a1134a 0x2eac7a68e44805f 0x10c699403d9aaa) (w 0xcdc0ca81b701ca 0x2dc0c080f90afe 0x225c00781d3007a 0x2c6c01789a50fc6))))) (q (q (q (q (w 0x4400989b3037e 0x4c4cf88ad0002 0x218426d80b6805f 0x2da01ec5b10b6e) (w 0x2c6c000803d181a 0x4c00889a5037e 0x1d4008c02b005e 0x3c0c21680ac8027)) (q (w 0x150c015cdad057a 0xdfc81c402f837e 0x15e46d6884d20b2 0x413c0178d770e5a) (w 0x42c380110be6 0xbe00886870026 0x17cc31a8abd1ac5 0x150c015904e807b))) (q (q (w 0x17cc0df8d77007a 0xbc41086870022 0x6fc15980110002 0xd1461a402b8022) (w 0xbe2f98d77097e 0x6fc2a1852f0159 0x286c4978080807b 0xbc04290588087)) (q (w 0x36b4187837f007a 0xaf48278f0300ea 0x440008687109a 0x440df82b30056) (w 0x105429b85908057 0x234201ec05d18f6 0x2132015c0110056 0x2cc404d40558022)))) (q (q (q (w 0x413a02ec5b707ee 0x88470440678022 0x16dc6069027043e 0x149c5e0406f89aa) (w 0x1dd456684470fea 0x1b0c3df87c7116e 0x236c0b083c910f2 0x1ce348837f037e)) (q (w 0x39c037843700b9 0x111c23e811c80bb 0x1b0c52a88ab0206 0xdfc0df8e2f11ea) (w 0xd40df805d00e6 0x1be08881ca80bb 0x1b5a039c089096a 0x29540e48111021a))) (q (q (w 0x286c497803d00e6 0xf2c1bf869118f6 0x1f1c56687bf0eea 0x193c5cf403d9df2) (w 0x233c7178fad1b92 0x7a436e4073837e 0x3ddc6898a5480eb 0x275c039807502ba)) (q (w 0x3be43e08b0f007a 0xdfc02e90590796 0x4c201ec03509aa 0x6c462188cf0b6e) (w 0x36b41bf8115069e 0x19c01e85430a5e 0x4008802b0026 0x7ac82c405d80aa))))))) (q (q (q (q (q (q (w 0x19c01e854300ba 0xac0088001037e 0x446b1801300aa 0x443438011057a) (w 0xae00881bf0566 0x1ccc33f86e91f01 0x2064211403d8e6a 0x223c7c08a230dd2)) (q (w 0x1cb409a803d10de 0xac00888d0807b 0x1560a38aaa8057 0x16ac02a405d9442) (w 0x156008802b0002 0x45471784a10d55 0xc3c1bf82370256 0xf0c426904f1b5a))) (q (q (w 0x150c25b84fb1832 0x12fc0178c3508e6 0x4c0088001037e 0x236a033c0550056) (w 0x1b4c3e081611a1a 0x41641878857046e 0x15e4426904f1b5a 0x19e009801100ce)) (q (w 0x11ca039c85f0801 0xbc60c8c3509f6 0x2f0c82c402f897e 0x1cc1e1802f209e) (w 0x80456b8b2f1416 0x44015800100ce 0x4434380550026 0x108c168817e805f)))) (q (q (q (w 0x206a02ac5e513b6 0x2f2439a8cfd10de 0x15420b867d007a 0x40342f28527026a) (w 0x30fc2a1403d8b56 0x1efc25b84d51602 0xdfc67e8ef918ca 0x21348278dad20b2)) (q (w 0x2aac21185e50a4e 0xfdc01e814717b6 0xbc009802b0022 0x4434381bf0002) (w 0x1a1a009c01111a2 0x4c0e984f100ba 0x600080110056 0x42fc83f11f79))) (q (q (w 0x451680011b9a 0xae00090068027 0x29c7e881230df9 0x3ce416e82fb05fa) (w 0x4c0b58355037e 0x2edc13e82d91f7a 0xbe01580010bf2 0x355451582fb1e71)) (q (w 0x2edc16c802f0b6e 0x5ac00085f91f7a 0x4e0008a2d0026 0x26242e78fb90ae5) (w 0xf60008a32805f 0x4c02ac001149d 0xfc46e580468027 0x2df4436837f0f92))))) (q (q (q (q (w 0x1b4c65f80391752 0x401c7e983cb2042 0x19e65f8eea80bb 0x25d4074837f010d) (w 0xf2c34a8a171256 0x183c0cb8aa680e7 0x25a44f887bf061e 0x19c039804713aa)) (q (w 0x1b4c1e5805d03f2 0x401c7e990211fa2 0x15434e80130002 0x40098fcf00bb) (w 0x402e8a328027 0x444686804280e7 0x1f040b8816d0892 0x18442808bc316fa))) (q (q (w 0xc3c1bf8ef9023e 0x1cc36990051bbe 0x1747eb80130796 0x402e8c7d0002) (w 0x2ce448688c28027 0x40098a330087 0x1760008a891492 0x1ce46c8ad71169)) (q (w 0x3f4c00980010085 0x12dc53c40438002 0x5740ba850f1fb2 0x343c61381091602) (w 0xec2f28527189a 0x29ac42a85430d1e 0x3f5c01d85e52032 0x10c02e80130002)))) (q (q (q (w 0x293c00080431f9e 0x4810403b8002 0x1763368b7a8087 0x1d61c5883d165d) (w 0x1b4c03a8f2f0a01 0x32cc0ad40758796 0x1c8c040c58700fb 0x1b4c61e87c1161e)) (q (w 0x274449a40838796 0xeac7ea80510526 0x6fc65f86eb0392 0x834436877f0ea2) (w 0x149c33685ed0e42 0x1b4c325815b0d66 0xb741c483870796 0xec01580750106))) (q (q (w 0x20e02180010026 0x2b5c041808116f9 0x1b4c01583cb00ea 0xec00980010086) (w 0x377a01ec03d0087 0x161c5be837f07e2 0xf2c766803900fa 0x10c01e86d31fae)) (q (w 0xf601d80130002 0x2a241bf83f11b7d 0x5842d1404394a2 0xc74150880f02ea) (w 0x1c1434f8449098a 0x18042428a7b14c6 0x2dec27687bf0f86 0x10c2808bd516fa)))))) (q (q (q (q (q (w 0x1b4c54c83cb153a 0x174c01d803d1512 0x2d4a009c0010026 0x4e009803b8002) (w 0xf633885a51421 0x10e30186010e41 0x946aa861d0ded 0x252a03aca2d05b2)) (q (w 0x33f403ec37f1b96 0x37f403a85430a5e 0x32fc7e886710072 0x40098067145a) (w 0x2ae422a8a3480eb 0x2063388ceb1186 0x4c0008075145a 0x3f4c000902100aa))) (q (q (w 0x135401e40558002 0x1d60ae873a807b 0x3f4401e895d0a85 0x19c03e86710102) (w 0x1540009021145a 0x3f4c0008a4f0026 0x1f04023403d8002 0x4f41e583f10a06)) (q (w 0x20540ba844d0026 0x1c6c00081f90056 0x2b5c7854055807a 0xc543618a0b00e6) (w 0x1e4c3d08281044e 0x14406980e30006 0x29dc1d5821701a2 0x2bec3df801914f6)))) (q (q (q (w 0xfc403e8bd50ca2 0x20540ba80551fa2 0x408465f813d0c96 0x1c6c0098001145a) (w 0x1a74015803d0796 0x1742001c001149e 0x1146608f2504fe 0x2e26a800b1d8a)) (q (w 0x1b7436685871985 0x29541af815d060a 0x152c61d401989aa 0x2f8442c85271042) (w 0x40c5048c11183a 0x6fc26a80350032 0x1efc53d81970796 0x665ea87c1161e))) (q (q (w 0x14bc01ac07514a9 0x2f5400c854300e2 0xf2c7e883f100fa 0xac01e80032042) (w 0x468180010026 0x1460ae8a54808b 0x150c29781af0069 0x377c0738ef906fe)) (q (w 0x1142fb8c7d200a 0xf2c00081bf2042 0x4c001802b007a 0x12dc4a788aa806b) (w 0x16b4105857f1faa 0x5743758c9915ae 0x2c040388a550396 0x643df85430eea))))) (q (q (q (q (w 0xe41f8807d17aa 0xf2c0009021197e 0x4c001802b007a 0x45168035037e) (w 0x47e840038076 0x1ca009c00303ce 0x77c0ec81630d2a 0x2d4c00180010026)) (q (w 0x3ed441540018002 0xe50a89df1136 0x31045ad82d10605 0x31747694013855e) (w 0x31046af8acf05fa 0x2c2200cc633055e 0x2de46728ca50cea 0x4142fa8e4f0dbe))) (q (q (w 0x155c5f5402b8c66 0x1b941cc8712806b 0xf637684228077 0x1161bd82ef0809) (w 0x1d4a02ac09300dd 0x1acc35a86730c7a 0x542a38da480cf 0x1be3388cb8802b)) (q (w 0x1c65af85511165 0x160430284670a8d 0x3aea03ec0710afe 0x18cc03e8f7704a2) (w 0x20e49885808103 0x105c20c85511549 0x3ecc1528f38810b 0x13246694087976e)))) (q (q (q (w 0x2462a88b66811f 0x135437089211741 0x1b844908b9c8127 0x17cc00c409b89aa) (w 0x250a00cc6331572 0x190c1cc8e7d0cfe 0x845eb8f650922 0x17473e409d8c66)) (q (w 0x12441e583770da2 0x844bf8f65196a 0x1c5c3b788e880bb 0x8f425b8df68143) (w 0x254c312851d0206 0x3342052c6390862 0x142433c8715034e 0x1bb44f784210992))) (q (q (w 0x29e396842311ae 0x31842a38c610baa 0xb9c81582208153 0x35e42908ca10a0a) (w 0x18e421140ad8992 0xefa056c0ad1812 0x21426a8b8d18ca 0x2c652c8220810b)) (q (w 0x2ce12d821302a5 0x148429184c906b5 0x5b40598362816f 0x3362059c30f1d86) (w 0x2b342e640b98dc6 0x5c4059853d0f56 0x360421c40b382da 0x1c6405b40bd8c6a)))))))) (q (q (q (q (q (q (q (w 0x3160cf8e348183 0x3c0c01582cf0819 0x165417c40c78072 0x33e2db81ee8193) (w 0xcd414a86551269 0xebc0dc805304b6 0x2c940e68ec31796 0x17f43bf87ad0ea2)) (q (w 0x361c62f88010ff6 0x268408a85270852 0x5d403f830f001e 0x2cec01f8b6880a7) (w 0x2f62fa80bc807f 0x17d403587a30845 0x2862a380a081a3 0x2eba069c4d70545))) (q (q (w 0x15ec2c084b71ae2 0x35e06987bd08da 0x36626b82e70a41 0x3764ee8f171401) (w 0x118206bca9b01ad 0x399406a406180c2 0x3561a985eb174a 0xe206fc2b904a5)) (q (w 0x93c01c40e38506 0x3d615c830281cb 0xe207cc2b907ed 0xae41b5410185ae) (w 0x47615c880a8227 0x103a08fc2b91515 0xae470641218572 0x4a673780388247)))) (q (q (q (w 0x21a095c2b91d29 0x3c8401c40878572 0x4c615c9042825b 0xe209ac4970071) (w 0x3a4401c41399bf6 0x5160f680388277 0xe20a5cae10071 0x379c01c41519cae)) (q (w 0x55615c87f882a7 0xe20adc4910071 0x157c01c410f821e 0x58615c8bf682bf) (w 0xe20b8c4070071 0xae409e417386ce 0x46e08d8038827b 0xe2061c0c30071))) (q (q (w 0xae401f41779432 0x31e15c80c6807f 0xe205ec2b90179 0x17401c409d813a) (w 0x17600789a08073 0x1c520bcc63d0845 0x17d201ec639007a 0x2cf20bec5f11f12)) (q (w 0xf7c02e41838002 0xf2c47b88df16fa 0x2dbc0c141859212 0x7bc1ff4183997e) (w 0x63e0e9889d0bd2 0x64e4678ad71155 0x5600a809b0049 0x20dc0ee8cf900ad))))) (q (q (q (q (w 0x2aa012c18f0ac2 0xd4c02440578d46 0x1f9c195404983a6 0xd4a04dc00f03a6) (w 0x1244c0418f83fe 0x6561be81f28093 0x66e2628a7b1f7d 0x6765498adf14ed)) (q (w 0x2b343df88630f2d 0x1c5a0cfc7b714f6 0x2e62ad80b902f2 0x5e61e186ef11f5) (w 0x3ce41d38ad315ce 0x108a0d0cbb704fa 0x23e2a38b67011e 0x69e5db8fe71e71))) (q (q (w 0x108c31f86f11d95 0x156c38a8b670e2e 0x1bc43f041a99156 0x2d9c38b84230c7e) (w 0x1a5409b85270e2a 0x4545e183770352 0x23c7e980270902 0x3f445a98b3d034e)) (q (w 0xd540948183200e 0x3ec52785f90f46 0x3f4c0cf8a76811f 0x3f4459e881503f2) (w 0x60c803830f16a6 0x293c2fc808f05b2 0xf0c47d408f81f6 0x2b9c0bc84028253)))) (q (q (q (w 0x3ce43df82dd15a6 0x5e65db81a114f6 0x6861be810b1785 0x2c2047cb6f011d) (w 0x644073800b01fe 0x2c639e84008017 0x90c26384b50fed 0x65c5808d2f0c2a)) (q (w 0x4542008a550f7e 0x19cc7f386b281ff 0x2244ea41a79e4a 0x3fc69180430a5a) (w 0x1dd45878acd0e76 0x1f1c0ae816d042e 0x295405887bf0f82 0x69c05c83770802))) (q (q (w 0x3f440058027022a 0xf2c2b68b6f167a 0xd5452781911fa6 0x401c5a98183011e) (w 0x3c9419f80a08017 0x19c4278fe70dee 0x10e07384d50a2a 0x22ac77880750d85)) (q (w 0x9c03084bb1886 0x3f4c1e5800b0086 0x2d4c7e883550322 0x23c5b78b3d200e) (w 0x228a005c183149e 0x398454a83c30eea 0xd541348671004e 0x2f541ab81c68087)))))) (q (q (q (q (q (w 0x140c1d487c10eee 0x3f4c0fc83cb033e 0x2c40a81750086 0x3f445a99007167a) (w 0x60c527808f16de 0x2e65f8b6f01f6 0xc3c0bc809115e9 0x1a540c940438bf2)) (q (w 0x4544cb406180e6 0x1841018b3d00e7 0x3240304075a012 0x68403a8815097a) (w 0x5e47e98043004e 0xd545a99007061e 0x17e40058a4f0306 0x99c0374043997e))) (q (q (w 0x59c16e86f480df 0x179457a80670b0e 0x2c2033c06f0a9a 0x1d61e5807506fa) (w 0x23643ba820b0311 0x3fc0d887bf13aa 0x4022044c3550802 0x2241bb837d0172)) (q (w 0x69c03a8217061a 0x3f4c1e5856d174a 0x1d65b7887500de 0x1ddc361847b00c1) (w 0x6745498175060a 0x19c0138075102a 0x2d4c43a8fd30796 0x10c037835516de)))) (q (q (q (w 0x401c0c18a4f0016 0xd4c7804043997e 0x205418784bd0192 0x17e416c90071fa6) (w 0x10c0e98ba500ba 0x1860c18a4f0016 0x1841a98bfb07fd 0x60c005804303a6)) (q (w 0x2c0088b168017 0x2e540c2404396de 0xf8c7214061920e 0x19e0b58177040a) (w 0x2a045b9858701ad 0x14043df8b7d0a4e 0x2e540308ef90796 0x241c5dd80671212))) (q (q (w 0x23e418788ef06aa 0x2424338895c80cf 0x108a037c52f0a02 0x11ac79283bb0812) (w 0x2a9c1d3823d04fa 0x5747f5819714f6 0x38411b87bf0206 0x19c46083c910f2)) (q (w 0x241c5dd806f004e 0x23e418788ef06aa 0x5ac016818680cf 0x6046ae8336805b) (w 0x18c07b802d00c2 0x3c3f182650186 0x241c5dd88f900ce 0x61a016c8ef06aa))))) (q (q (q (q (w 0x1860b585c102ee 0x13b42a084850335 0x14045bd8b7d0f7e 0x24245ca8ef90796) (w 0x192c56b889f00c2 0x18618789070d3a 0x1e5414382251de5 0x2a9c00f814d0f1e)) (q (w 0x5a40b2819714f6 0x21e407082370f7e 0x192c03088c10792 0xc3c47289070c1a) (w 0x7d40a58568803f 0x28c2030c00f03a6 0x74c0308ad720c2 0x23b4477802d003e))) (q (q (w 0x441aa89071776 0x7e5b780430016 0xaec554402d9e7a 0xf2c3e487ad0ea2) (w 0x1865a3801e8087 0xb143688129074d 0x29ec5b98aa70d7a 0xc3c1b787bf032e)) (q (w 0x18404385f113ba 0x7c0168699130a 0xe9c1628aa680cf 0x1efc1e5819714f6) (w 0x1a641aa804713be 0x19c4ee801f061e 0x7c34c8061130a 0x1867aa801e808f)))) (q (q (q (w 0x273a033c58716f9 0x1be34c8f95009e 0x1d60058047003e 0x22659c890d0bd9) (w 0x10c42e86450e0d 0x2d1c1bf89df0da6 0x27740e980890d32 0x11c03a80610d32)) (q (w 0x2d3200fc01f005a 0x7c005801116de 0xa40798154805b 0x3cf2021c5f5000a) (w 0x7c01685f5010e 0xc7c5a6402d8016 0x11e0058011003e 0x47411883250cb9))) (q (q (w 0x344430863509b6 0x2d345b785f500d6 0x3b6c5a640618022 0x134c19240758022) (w 0x1b4408e8c2d0462 0xdfc7be87070c52 0x2d3402180270a5e 0x17d45df83550022)) (q (w 0xd72043c01f0016 0x1f243d684050582 0x2efc182808710ba 0x445a68b6f0bea) (w 0x21e1bf800b003e 0x25643688f17171d 0x10c01385f5010e 0xb45b7869900c2))))))) (q (q (q (q (q (q (w 0x7c0088b4d06aa 0x1d44e7837f0016 0x445a68b6f0d32 0x257c005801f008e) (w 0x7c0088b4d16de 0x26ac2f240478016 0x16c6be812108ce 0x1ac030886109b6)) (q (w 0x2dbc0218047015e 0x17d40088b4d005a 0x10e00f83550016 0x298c1ae83750e0d) (w 0x11e40e88170f5a 0x3bda03acaf706c1 0x445a68b6f009e 0x46005801f0086))) (q (q (w 0x218426d805b0bd5 0x44057806b00c2 0x10c0e9800f005a 0x460058355003e) (w 0x2afc37686171959 0x3c3a00fc5550efa 0x2d4321402d8ab6 0x7405940439562)) (q (w 0xc3c76a81950f3a 0x4104158891b1156 0x10c00ec5271886 0x183408a8077005a) (w 0x3e40a8813b163a 0x2c054802718c2 0x16e58b83550022 0x5d418781952065)))) (q (q (q (w 0x1dc6cb90410896 0x2492030c00b0022 0x4102043c759162a 0x3c3c2938d970316) (w 0x53c45240898022 0xe12047c0271f86 0x1efc4fb8923008a 0x65c1e381751082)) (q (w 0x3b0c0588b8b0f4e 0xcb4044808f061e 0x9c08a8343010e 0x1834325835500c2) (w 0x4409d871b0dfe 0x16c58b81510016 0x1161aa80f9163a 0xb42938c431155))) (q (q (w 0x4408a80771b2a 0xb444f405b8016 0x3184013805b1c86 0x3e40a8813b0152) (w 0x21e1aa80110016 0x24940d284bd0c45 0x62c04740918eb2 0x36540448527120a)) (q (w 0x18401381150122 0x2c008813b06aa 0x21c58b837702a2 0x3e4022837706fa) (w 0x29a022cb1d06aa 0x2c0088547014a 0x1bdc21b80ba80c3 0xdb40ac887b0442))))) (q (q (q (q (w 0x16cc233811b1792 0x2c07c80610cee 0x1862f883550022 0x211c388829d2081) (w 0x38c46b81350c72 0xb42ad80770cf2 0x72043c00b0022 0x9c08a800b0c1a)) (q (w 0x19e446b401d86aa 0x10c32180770c72 0x41242f88087003a 0x1140308027022a) (w 0x4400580f9163a 0xc9c76a401d86aa 0x6b41cd90410562 0x7431d80bb084a))) (q (q (w 0x18401381152092 0x4400580f9008a 0x4dc455401d86aa 0x18e438b85270ab6) (w 0x10e08a867911ae 0x16c31d81ad0175 0x741bb837d0086 0x2c74008800b01f2)) (q (w 0x1848248355004e 0x35e200ecb17008a 0x151c66f8ab10132 0x1b0c81b40438dde) (w 0x26441e185cf012e 0x105c33b8bc90e62 0x192c377844b0086 0x35e2021c00b0022)))) (q (q (q (w 0x108c3768c3309f2 0x2dda02dc54719be 0x30cc75e830f0da2 0x16c244848d2082) (w 0x4433c80e30cce 0x108a043c5f10016 0x35ea044c5471906 0xc3c0ca90330aaa)) (q (w 0x2c6cb904102ea 0x7c81940918022 0x1bdc043837706fa 0x2c00880430122) (w 0x10e7418b8a803f 0xb40e885c51b8d 0x9c4c4808f097a 0x1a2c02140878dde))) (q (q (w 0x371a021c1150686 0x18e40c588d31322 0xddc6ca87130a4e 0x21c18784d10086) (w 0x7c01381150dde 0x3e458e8045003a 0x21e1aa80110016 0xbc25e8b331925)) (q (w 0xc3c021402f9312 0x45409a880d005e 0x19e4333845d004e 0x74022801f01c6) (w 0x10e1aa80f9163a 0x33546c384ef0d75 0x202442487fd1086 0x26240178785097a)))))) (q (q (q (q (q (w 0xa4438d8913131a 0x156c01e8716805f 0x122464988ce807b 0x241425e85d8811f) (w 0xc3c268808f007a 0xde4386868b005e 0x1174021837706f6 0x1bfc33c80e30cce)) (q (w 0x7c01381150be2 0x3e458e8045003a 0xbe1aa80110016 0xf1c1e288410709) (w 0x2c43d389f71246 0x41041878ec3019a 0x1c6c37f860d0c96 0xd5400f8027022a))) (q (q (w 0x4405d842504ae 0xc3c5ab40438016 0x1b44293904117de 0x10c1bb87130e2e) (w 0x1bdc31d80bb084a 0x7c0138087005e 0xd54008800b01f2 0x7402285f1163a)) (q (w 0xb433b8730803b 0x35ea00fc6ef07c6 0x2c5a017c0bb1b1e 0x442f18e35003a) (w 0x2bbc652401d8016 0xc7c00e40438c76 0x187c13581ac803b 0x222022c63b0c42)))) (q (q (q (w 0x72043c54719be 0x7600580110bc6 0x390a044c04f01f1 0x99400f8e4503ce) (w 0x2dbc09d8151112e 0x2c1aa8088811f 0x740058011011e 0xf46498f8e811f)) (q (w 0x7c0079049019e 0x19e407182b6807b 0x21143ff802f0dee 0x27c01e8c8502fa) (w 0x1f8c44b8265003e 0x2c0088b6f024a 0x371a00fc01d00ba 0x1bbc01681f100f6))) (q (q (w 0x23c044801e805f 0x7e00e800b06aa 0x19e408e863911ad 0x1140178edf02a2) (w 0x2b7203dc00f16fe 0x19a43308bc900da 0x542017c02f0cee 0xbc0218edf0d1a)) (q (w 0x2c008835500f6 0x7c507801d001e 0x225c01e8264805f 0x740058011063e) (w 0x16447c403d805e 0x12f4346868b16de 0xbc2f8803d13ea 0x7c4c58a0f061e))))) (q (q (q (q (w 0x178c00e805d0c96 0x2fa00ec00b0022 0x1c3a00fcb090382 0x2ac4388802f8c72) (w 0x20dc022801f0dde 0x2f2409d8a2a803f 0x19dc2de86690256 0xbc08e401f803e)) (q (w 0x7c11781510cc6 0x2f2433b8836803f 0x20dc2f2402f9562 0x2a845e68060807b) (w 0x7c01e87e71c52 0x742d5802f06aa 0xf2021c0110016 0x16ac021887b08ce))) (q (q (w 0x50a021c011003a 0x16f43878837005a 0x332016c6f7005e 0x365c82090330216) (w 0x9c1358625084a 0x21c59a8bd71af6 0xd5400e801f106e 0x2c008863b0086)) (q (w 0x2c5c505856a805f 0x199c13e8d972082 0x153464e8a451af6 0x19dc31d8b030086) (w 0x16f455083e70786 0x7c016802f0462 0xd540058011003a 0x10940e785e4808b)))) (q (q (q (w 0x21143ff80f90176 0x1cbc368802702ae 0x10c01785bd0cee 0x2c00e801f0be2) (w 0xf9c0c7801106aa 0xbc2de82311542 0x2c008801f005a 0x112016c01d06aa)) (q (w 0x3d5a016c02d001e 0xf400e402f9dc2 0x3b844c740458022 0x41044228b6f097a) (w 0x1b440ab8f3d1b2e 0x170438786390e22 0x16c01380450b0e 0x7400f85f1106e))) (q (q (w 0x10c1aa800b0022 0xba00fc02d02d6 0x3cf46cb904116de 0xf0c3688c9d004e) (w 0x2a846498c3310f6 0xb40b5801f0b7a 0x441aa801d0086 0x225c6718e4a803b)) (q (w 0x7e0e9800f0fc6 0x265c4108ab51195 0x40c06d851906ee 0x51405b87151fda) (w 0xb6211812d0a8e 0xe6476a85312065 0x159c08b402f86ee 0x149c2ad84f715fe))))))))) (q (q (q (q (q (q (q (w 0x9c08a802f0e2a 0x410458b830f005a 0x1bc400f8e3520ba 0x189c0e084250846) (w 0x4ec0808fe71456 0x1a1413e812b16de 0x7400883551d42 0x2ebc10d401f8016)) (q (w 0x1c42a3807d01b2 0x38ac30f8571006e 0x74008801f0c66 0x51410e401f8016) (w 0x24c46d88baf023e 0x119c3348b7f0106 0x74005801f0f46 0x34c54d8220803f))) (q (q (w 0xbe2a380ac805b 0x1c5437b8639051d 0xddc2ad8d7b0e2e 0x79c24080b12066) (w 0x2c7458b830f0796 0x2dbc71a905d2082 0x7400f802f004e 0x3cf41aa800b0022)) (q (w 0x32d41a586f6806f 0x22942938d7b1eca 0x4943268115026e 0x26044c5898511da) (w 0x15ea021c0110016 0x411a022c6051166 0x414c593814b0026 0x18cc1df8659008a)))) (q (q (q (w 0xefc01b4013805e 0x138202cc00b0022 0x174406f81a3000e 0x115c5ad80f505a6) (w 0x2c9c10c84ff208e 0x16432c804520a6 0xdc319802f0026 0x2c00e801106aa)) (q (w 0x15540164007803e 0x2c7458b84812066 0x445b7905d2082 0xe8a009c01d0016) (w 0xb608a80731dda 0x41748208b17061e 0x1b9c2da8b6f04ca 0xd5408d8013004e))) (q (q (w 0x4e003801f003a 0x2c7418783cb16e1 0x16040ae905d2082 0x4c632848f096e) (w 0x119c00f85f1003a 0x1c6f18f3d000e 0x15a003c00b0022 0x7ec0f0809702ea)) (q (w 0x38d482e8b1d162e 0x74820864b1b2e 0x13c58b401396de 0x7e71a8b1d03ce) (w 0x3cf4003800b0026 0x1162a38172806f 0xb7429385550c15 0x11420e8c411812))))) (q (q (q (q (w 0x10c2b840458c66 0x2c1aa8045004e 0x262c4c080370022 0x1c4c4801d1336) (w 0xccc119404396de 0x26944da89a3133e 0x43c001404591de 0xdc48481730a4e)) (q (w 0x4400e80070016 0x9c4f081368007 0x22bc0b985270aaa 0x23dc4fa89cd0902) (w 0x16344aa404f86aa 0x1efc0978abe80af 0x67453d88b1004e 0x15c47c8a770902))) (q (q (w 0xd540228003009e 0xdc3198007003a 0x10c18780110016 0x43c3f1400396de) (w 0x2c01b800316de 0xe6456740038022 0x10e2ad8f651af6 0x2532022c6050a41)) (q (w 0x3022027c003003a 0x18cc0218555083a 0x273c78b895480b3 0x13c5a38f550d32) (w 0x1c00e80110016 0xc0378003006e 0x19ec01740038016 0x2a6c115812d08da)))) (q (q (q (w 0x1204819855501a6 0x2c740718b6f162e 0xc820905d1e7a 0x1e0058011003a) (w 0x207443680410d41 0x246c0bd801b1002 0xde408a868b13a2 0x6e18783cb0162)) (q (w 0x109c3cd84cb03c9 0x287c4ec80e90452 0xde41bd801b1266 0xc3c32581150162) (w 0x2dbc58b401b8796 0x1c01382910036 0x2c7471a905d06aa 0x74001860d2082))) (q (q (w 0x4a003cf3d0016 0x4415780071e7a 0x2a003c0030016 0xc1578007003e) (w 0x4172001c00b0022 0xdf428f81031786 0x153406c88531fda 0xd4c10485ad1afe)) (q (w 0x1c3f3803c800f 0x326c05640078b5a 0x2a6c00b812d0236 0x174c2a6838301a6) (w 0x4c01680268027 0x1c82e8b170902 0x2c1aa9041061e 0x2c74001801d0022)))))) (q (q (q (q (q (w 0x22142c387ec800f 0x1efc43182f1175a 0x40cc53d80ab0ac2 0x120453b81750d16) (w 0x417458b83cb012e 0x192c820830f1b2e 0x2c740088003003a 0x1e18f8f3d000e)) (q (w 0x254400e8b430bc9 0x1c008800b0c66 0x3cf402940078006 0x26c6cb8b170bda) (w 0x4400183550092 0x3cf45b7800703a6 0x25445a185ea8027 0x1c0e980130c66))) (q (q (w 0x2c008801d0006 0x1c5c1bb8b7a8007 0x108c59186390cda 0x1b4423380e31356) (w 0x4141da8fa300ee 0x41741e584b90bea 0x410458e806b02e2 0x2c001801107fa)) (q (w 0x75452e400786aa 0x1c0628d9720ba 0xd5400883fd163a 0x192c76090410232) (w 0x2dbc79e800b0006 0x79c71a40079e7a 0xc3258ec1163a 0x4e5b780070016)))) (q (q (q (w 0x2bc5b78c9907fd 0xc00381d30026 0xd2003cf3d0016 0x1c08286df16f2) (w 0x2c00880030bea 0x2cfa003c6870007 0x2e5b780030002 0x2e00580031e05)) (q (w 0x3d02008c09304d1 0x8f43778e1f06ee 0x17cc09d8621159e 0x28b2009c63302d6) (w 0x1d44ab40178006 0x6e4c588a50216 0x3b643d58a8d115d 0x151c013801b0026))) (q (q (w 0x2b145938a5f0cfa 0x149c22783770732 0x1bbc6b28cb51e82 0x54c11e8425159e) (w 0x17cc31081310c3e 0x18cc0b5800306aa 0x413a009c0070016 0xc468401b8006)) (q (w 0x13dc59384a8803b 0xc1411e8ac102fe 0xddc5958a571a5e 0x4401386331dae) (w 0x15fc0e1401f86aa 0x13a421f858708fe 0x17742f0815d096e 0x2a4c63b8c3f0a22))))) (q (q (q (q (w 0x1eac3a787ff159a 0x7408a81b1003e 0x5ac38d8b6f01de 0xddc59585270dfe) (w 0xd540088027057a 0x4c76b80030036 0x2c00380170c66 0x10c4ab900a8037)) (q (w 0x2c9c3df88191602 0x18940bf8405084a 0x1b840b5823d0582 0x18cc76b83771656) (w 0x761aa8011004e 0x22dc1c083990145 0xd841ae810b060a 0x101200fc37702d6))) (q (q (w 0x7c0cb87bf0062 0x6c34989ad003a 0xddc0088027057a 0x5c31980131dae) (w 0x2c003800306aa 0x20dc02184e48023 0x4400b86331f2e 0x2c003816b06aa)) (q (w 0x17b40728c0e8023 0x4c31081310c3e 0x74c00183550be6 0x5c3198011001e) (w 0x2062009c0070016 0x225a00dc417164e 0x10c41b803f16de 0x4c3708b2b0036)))) (q (q (q (w 0x2c00880170c66 0x46003800302d6 0x9d2009c0631b85 0xec735401b98a2) (w 0xd46488be3159e 0x5ca00ec633055e 0x12042b88df50aaa 0x1c00b800b0be6)) (q (w 0x234459f801120b2 0x7200fc003209e 0x15c611801f010a 0x416446882bd209e) (w 0x5c00880070006 0x3e5200ecb6f0016 0x74019869116de 0x760018f030006))) (q (q (w 0x17cc2b8854d02e5 0x13ac22084ae803f 0x143c39081410a22 0x1f0c5808b0f0ece) (w 0xf2c61e87bf0f82 0x37d41be810b03a6 0x1584196866d004e 0x17ac23b85270a9a)) (q (w 0x56c0af83bf0292 0x345435a842305ba 0x2344827801f055e 0x740a38f0320b2) (w 0x5c00586ff0c66 0xd5400180070022 0xc77588ea8007 0x3bac09f40078002))))))) (q (q (q (q (q (q (w 0x3732005cf3d0006 0x1a6400340118006 0x42000c00111e6 0xc6d740079dd6) (w 0x1e65f80068023 0x5e0018eeb12c5 0x76001894712c9 0x2c0018eeb0139)) (q (w 0x7c7758038803f 0x2c0018017003a 0x40038b47002f 0x2c31983ac803b) (w 0x7e0008007002e 0x15c43378659077d 0x25547d685870102 0x1a644b489cf13be))) (q (q (w 0x7400f8f03027a 0x400180171eaa 0x8200fc00b000e 0x2c001815b1dd6) (w 0x7c063800b1882 0x7e00380010016 0x3d943ba83771711 0x231c01083c90fea)) (q (w 0x25944b181ab1bda 0x8600b800b0006 0x36141df867f159d 0x18cc62e8f97106e) (w 0xb40388c62805b 0x4003801f0042 0xddc028402f8016 0x18141e581090afe)))) (q (q (q (w 0x261445580651eca 0x17cc34c813d12a2 0xbc2a18571129a 0x8449b802d003a) (w 0x1c0008633002e 0x6aa00ec01f0016 0x32441078acf0722 0xabc31980030272)) (q (w 0xefc24785eb0ac2 0x40058035106e 0x400f801d018e 0x5a00ec00b000e) (w 0x23cc00080070d32 0x4c0764007803a 0x1c0b1834d03a6 0x4e59e8cbf0016))) (q (q (w 0x6f200bc02501a9 0x156c6b280fd00f2 0x1e1c7b28da116be 0x74c44b8265072e) (w 0x18cc001800700fe 0x400580130032 0x17ac4a888b2803b 0x642b885f3003a)) (q (w 0x18cc003800f03a6 0x3e00580130002 0x74c3f1834d002d 0x13402f8ace8027) (w 0x3e5444b80ed0722 0x4c00783ff06a6 0x400381d300fe 0x2dbc000c00b0006))))) (q (q (q (q (w 0x600083f30022 0xc6c00040038742 0x2e1ed8000800f 0x2007c2850001) (w 0xf040004011851a 0x5e1f080008027 0x200cc3eb0001 0xfbc000401d95e6)) (q (w 0x861de8000803f 0x2012ce6d0001 0x3bbc000402d966e 0xc65fa8000805f) (w 0x2019ce550001 0x3a2400040359c72 0xe00181988003 0x34bc00180551295))) (q (q (w 0x6a001c1150f5a 0x215c38287070892 0x6e1bf87bf10a2 0x299a01bccbf0039) (w 0xe633888fb0da2 0xd8201dc10d0d95 0x41c1be865f0582 0xfe1318404807b)) (q (w 0x7200dc6d30035 0x3a0400e40419e06 0x1dd43df80228093 0x2da026c1cb0d32) (w 0x812027c4bf1762 0x1dd46f888cf002e 0x1a6401189cd0f7e 0x40c08a8027009e)))) (q (q (q (w 0x12401b801d009a 0x3d3476540178082 0x27744a580390016 0x5c04a8d450116) (w 0x5ac0248037003a 0x10433883bf0082 0x2e00e8f3d006e 0x7200bcf3d0039)) (q (w 0x2e00580239b5e 0x3af201cc5550089 0x3c33a8873055a 0x22ac55f805906ee) (w 0x1dd43a687bf007a 0x3e34c86330ef2 0x40c08380391155 0x7434c800f0396))) (q (q (w 0xddc61c88ce801f 0x22cc3028f65004a 0x119c829402593be 0x942ad8563164e) (w 0x3ac35d40258c66 0x944e684bd1b0e 0x1efc34c803d1156 0x1dd4420874d0ffa)) (q (w 0x348c2f887770ef2 0x3c0138571022a 0x72007c01d168e 0xb8400d4025968e) (w 0x27440e581270eea 0xfc38240399236 0x1dd453187bf0036 0x1a4033401b8ef2)))))) (q (q (q (q (q (w 0x105c2338a2f0b02 0x101201ec9df0182 0x14846ee84b716ea 0x1adc5be8527079e) (w 0x2b5c11d89cf0b1a 0x37c40b788cf1046 0x183400e803d139a 0x277c48d89d10c96)) (q (w 0x7240ae89dd06ca 0x444455801b206a 0x277401c8103020e 0x246c4ef8f7f06ca) (w 0x3c012869913a2 0x2c01b860d003a 0x7474080170d3a 0x22ac4738042801f))) (q (q (w 0x2c0c16482c30e52 0xdc4cf8f3d0c66 0x3c00e80950116 0x148411d8f2a8037) (w 0x10f408185271046 0x298c01d83610e0e 0x1efc3e1819716e6 0x18344cf894b080a)) (q (w 0x2544ee891b0c96 0x267c4a58af08073 0xb241618039004e 0xdc04a801b06ca) (w 0x3a0400e800f0016 0x640118041003a 0x7434c81628017 0x2e00f80490016)))) (q (q (q (w 0xb432d81bb0025 0xc41ce8731000e 0x1b8453e88051b4a 0x39ac486400f8762) (w 0xff400a800f002e 0x20da009c00b0032 0x540078013083e 0x2c370801907fa)) (q (w 0xa40008132801f 0x7449680138bea 0x1449640158016 0x56005801d002a) (w 0x1dfc0018ded0395 0x8f421285111002 0x17d45a685fb0246 0xe013800b003a))) (q (q (w 0x3c744bc80f103f9 0x18ac65b8a8f1206 0x6e44b8b2f0fb6 0x2144786870913b9) (w 0x14444008b010efe 0x393c6808629084a 0xbc01980090496 0x6c2fa8b4d0006)) (q (w 0x5401384bb0d8e 0x3c597800b003a 0x14009400f912e 0x2c0c680ca8027) (w 0x3e00e800f197e 0x32fc005804b015d 0x3e00c801d001e 0x7400b8adb0225))))) (q (q (q (q (w 0x5600580130bea 0x10640048637195d 0x17d401a8cc70642 0x246c13088aa8013) (w 0x1f243bf876b13a2 0x31d4400808d012a 0x9400484b70a1e 0x2cbc36380031e7a)) (q (w 0x3c00e8897002a 0x4c25d8027169a 0x1c433400f8016 0x32bc2118637177e) (w 0x5c01a87a3017a 0x17d4009800f015e 0x7465f800b003a 0x7c00e8f030032))) (q (q (w 0x305c0108bbe800f 0x1e8c05e8422801f 0x2c2fa800f003a 0xdc00c800f802e) (w 0x31d425b80088027 0x9c0058b4d0006 0xdc00580ca8007 0xaa004c0170026)) (q (w 0x4c00b8cbf0016 0x3c5c38f4015803a 0x2c3c34c89cf13be 0x393c11e83630f4e) (w 0x34182866d0c6e 0xc843678b230da2 0x8b428d8011185a 0x1400081030246)))) (q (q (w 0x17d401a801d0052 0xb2402340018016 0x277429780dd0006 0x45434c89cf1296) (w 0x4c00e8001004e 0x17d400a8009002e 0xdc00e8daf0016 0xda000c0190092)) (q (w 0x2bc01b4003801e 0x64000800b0006 0x79c77b801c8003 0x740b08001004a) (w 0x41ff8ad70016 0x7c02080070016 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2563851 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3724,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,Z4130,Z808,Z808⟩,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z300,(R Z3903 u96 96),Z300,Z300⟩,Z1046,(R u34 Z1917 34),Z2795⟩,⟨⟨(R Z509 u66 66),Z3976,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1227,(R u98 Z2157 98),Z3087⟩,⟨⟨Z651,(R Z4050 u96 96),Z651,Z651⟩,Z1403,(R (R Z2326 u111 111) u125 125),Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 (R u65 Z866 65) 82),Z4146,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1742 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z334,Z3922,Z334,Z334⟩,(R u18 Z1094 18),(R u55 Z1977 55),(R u55 Z2862 55)⟩,⟨⟨Z544,Z3996,Z544,Z544⟩,Z1277,(R (R Z2219 u111 111) u123 123),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z699,(R Z4068 u96 96),Z699,Z699⟩,Z1447,Z2349,Z3559⟩⟩,⟨⟨⟨Z184,Z3835,Z184,Z184⟩,⟨Z935,Z4163,Z935,Z935⟩,(R u34 Z1803 34),Z2692⟩,⟨⟨(R Z403 u104 104),Z3940,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u55 Z1136 55),Z2083,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z590,Z4016,Z590,Z590⟩,(R u82 Z1319 82),Z2243,Z3321⟩,⟨⟨Z726,Z4091,Z726,Z726⟩,(R Z1498 u125 125),Z2371,Z3615⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z982 18),Z1866,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z443 65),Z3959,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1187,(R Z2114 u97 97),Z2992⟩,⟨⟨Z621,Z4033,Z621,Z621⟩,(R (R Z1366 u31 31) u59 59),Z2268,Z3417⟩,⟨⟨Z784,Z4114,Z784,Z784⟩,Z1536,(R (R Z2460 u47 47) u64 64),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z816,Z4134,Z816,Z816⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z309,Z3908,Z309,Z309⟩,Z1064,(R u98 Z1936 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z519,Z3980,Z519,Z519⟩,Z1239,Z2166,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z657,Z4055,Z657,Z657⟩,Z1412,Z2330,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z4151,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1752,Z2647⟩,⟨⟨Z353,Z3926,Z353,Z353⟩,(R u82 Z1109 82),Z2017,(R u55 Z2869 55)⟩,⟨⟨Z551,Z4000,Z551,Z551⟩,Z1286,Z2224,Z3221⟩,⟨⟨Z704,(R Z4072 u96 96),Z704,Z704⟩,(R (R Z1470 u31 31) u61 61),Z2357,Z3575⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3847,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z952,Z4167,Z952,Z952⟩,(R u34 Z1813 34),Z2699⟩,⟨⟨(R u1 Z408 1),Z3945,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u55 Z1148 55),Z2091,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z597,Z4020,Z597,Z597⟩,(R u82 Z1328 82),Z2253,Z3327⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4101,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1503,Z2377,Z3619⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z997 82),Z1887,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z450 65),Z3963,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,(R u34 Z2122 34),Z2998⟩,⟨⟨Z626,(R Z4038 u103 103),Z626,Z626⟩,Z1370,Z2273,Z3437⟩,⟨⟨Z788,Z4118,Z788,Z788⟩,(R Z1548 u96 96),(R (R Z2484 u111 111) u128 128),Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3756,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z826 u96 96),Z4138,(R Z826 u96 96),(R Z826 u96 96)⟩,(R u34 Z1720 34),(R u55 Z2606 55)⟩,⟨⟨Z317,Z3912,Z317,Z317⟩,Z1076,(R u98 Z1949 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z529,Z3984,Z529,Z529⟩,Z1251,(R (R Z2195 u47 47) u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z664,Z4059,Z664,Z664⟩,Z1424,Z2335,Z3510⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z907 82),Z4155,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1780,Z2670⟩,⟨⟨Z377,Z3931,Z377,Z377⟩,(R u82 Z1119 82),Z2029,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z558,Z4008,Z558,Z558⟩,(R u18 Z1293 18),Z2230,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z716,(R Z4076 u96 96),Z716,Z716⟩,(R u95 Z1474 95),Z2362,Z3591⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3858,(R u1 Z206 1),(R u1 Z206 1)⟩,Z963,(R u98 Z1828 98),Z2710⟩,⟨⟨(R u1 Z420 1),Z3950,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1160 95),Z2097,Z2965⟩,⟨⟨Z612,Z4025,Z612,Z612⟩,(R u82 Z1334 82),Z2257,Z3339⟩,⟨⟨(R Z772 u111 111),(R Z4106 u103 103),(R Z772 u111 111),(R Z772 u111 111)⟩,Z1514,Z2381,Z3635⟩⟩,⟨⟨⟨Z247,Z3895,Z247,Z247⟩,(R u82 Z1008 82),(R (R Z1900 u97 97) u103 103),Z2781⟩,⟨⟨Z471,Z3967,Z471,Z471⟩,Z1202,(R u34 Z2132 34),Z3007⟩,⟨⟨Z632,Z4042,Z632,Z632⟩,Z1381,(R (R Z2299 u47 47) u61 61),Z3452⟩,⟨⟨Z792,Z4122,Z792,Z792⟩,(R u127 (R u95 Z1597 95) 127),Z2488,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 (R u1 Z840 1) 18),Z4142,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 Z1736 98),Z2624⟩,⟨⟨Z328,Z3916,Z328,Z328⟩,(R u18 Z1083 18),(R u55 Z1964 55),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z536,(R Z3988 u96 96),Z536,Z536⟩,Z1265,Z2205,(R Z3123 u128 128)⟩,⟨⟨Z670,Z4063,Z670,Z670⟩,Z1436,Z2342,Z3536⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u82 Z914 82),Z4159,(R u82 Z914 82),(R u82 Z914 82)⟩,(R (R Z1794 u97 97) u103 103),Z2681⟩,⟨⟨Z393,Z3936,Z393,Z393⟩,Z1129,Z2067,Z2922⟩,⟨⟨Z571,Z4012,Z571,Z571⟩,(R u18 Z1303 18),Z2236,(R Z3229 u128 128)⟩,⟨⟨Z721,Z4081,Z721,Z721⟩,Z1481,Z2367,Z3596⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3862,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z971 18),(R u98 Z1841 98),Z2732⟩,⟨⟨(R u1 Z426 1),Z3955,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1169 95),Z2106,Z2977⟩,⟨⟨Z616,Z4029,Z616,Z616⟩,Z1355,Z2262,Z3385⟩,⟨⟨Z780,(R Z4110 u103 103),Z780,Z780⟩,Z1532,Z2453,Z3642⟩⟩,⟨⟨⟨Z288,Z3899,Z288,Z288⟩,(R u82 Z1012 82),(R u34 Z1906 34),Z2788⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,Z1214,(R u98 Z2148 98),Z3015⟩,⟨⟨Z645,Z4046,Z645,Z645⟩,Z1395,Z2309,Z3463⟩,⟨⟨Z796,Z4126,Z796,Z796⟩,Z1617,(R Z2538 u97 97),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3730,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z810,Z4131,Z810,Z810⟩,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z302,Z3904,Z302,Z302⟩,Z1053,(R u34 Z1918 34),Z2804⟩,⟨⟨Z512,Z3977,Z512,Z512⟩,(R Z1229 u96 96),(R u98 Z2158 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z652,Z4051,Z652,Z652⟩,Z1404,(R Z2327 u125 125),Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z886 18),Z4148,(R u18 Z886 18),(R u18 Z886 18)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2644 u123 123)⟩,⟨⟨(R Z350 u103 103),Z3923,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u18 Z1095 18),(R Z1980 u47 47),(R u55 Z2863 55)⟩,⟨⟨Z545,Z3997,Z545,Z545⟩,Z1280,(R (R Z2221 u111 111) u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z701,(R Z4069 u96 96),Z701,Z701⟩,Z1453,Z2351,Z3560⟩⟩,⟨⟨⟨Z185,Z3837,Z185,Z185⟩,⟨Z937,Z4164,Z937,Z937⟩,(R u34 Z1810 34),Z2693⟩,⟨⟨(R Z404 u104 104),Z3942,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u55 Z1139 55),Z2086,Z2946⟩,⟨⟨Z593,Z4017,Z593,Z593⟩,(R u82 Z1322 82),Z2247,Z3323⟩,⟨⟨Z729,Z4093,Z729,Z729⟩,Z1500,Z2374,Z3616⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z983 18),Z1867,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z446 65),Z3960,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1190,(R Z2115 u97 97),Z2994⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,(R (R Z1367 u31 31) u59 59),Z2269,Z3424⟩,⟨⟨Z785,Z4115,Z785,Z785⟩,Z1545,Z2474,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z818,Z4135,Z818,Z818⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z310,Z3909,Z310,Z310⟩,Z1065,(R u98 Z1937 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z522,Z3981,Z522,Z522⟩,Z1242,Z2170,(R Z3097 u64 64)⟩,⟨⟨Z659,Z4056,Z659,Z659⟩,Z1413,Z2331,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z902 82),Z4152,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1753,Z2652⟩,⟨⟨Z354,(R Z3928 u103 103),Z354,Z354⟩,(R u82 Z1113 82),Z2019,Z2898⟩,⟨⟨Z554,Z4005,Z554,Z554⟩,Z1287,Z2226,Z3222⟩,⟨⟨Z705,(R Z4073 u96 96),Z705,Z705⟩,(R (R Z1471 u31 31) u61 61),Z2358,Z3578⟩⟩,⟨⟨⟨Z194,Z3848,Z194,Z194⟩,Z953,(R u34 Z1815 34),Z2700⟩,⟨⟨(R u1 Z411 1),(R Z3946 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1150 u31 31),Z2093,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z599,(R Z4022 u103 103),Z599,Z599⟩,(R u82 Z1329 82),Z2254,Z3328⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R Z4103 u103 103),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1504,Z2378,Z3620⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z998 82),Z1888,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u65 Z452 65),Z3964,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1197,(R u34 Z2125 34),Z3001⟩,⟨⟨Z628,Z4039,Z628,Z628⟩,(R u95 Z1372 95),Z2275,Z3439⟩,⟨⟨Z789,Z4119,Z789,Z789⟩,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3686⟩⟩⟩,⟨⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R u18 (R u1 Z833 1) 18),Z4139,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 Z1723 34),(R u55 Z2607 55)⟩,⟨⟨Z318,Z3913,Z318,Z318⟩,(R u18 Z1077 18),(R u98 Z1950 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z530,Z3985,Z530,Z530⟩,Z1256,(R (R Z2196 u47 47) u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z665,Z4060,Z665,Z665⟩,Z1428,Z2337,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z909 82),Z4156,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1781,Z2678⟩,⟨⟨Z380,Z3933,Z380,Z380⟩,(R u82 Z1120 82),Z2031,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z559,Z4009,Z559,Z559⟩,(R u18 Z1297 18),Z2231,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z718,(R Z4077 u96 96),Z718,Z718⟩,(R u95 Z1475 95),Z2363,Z3593⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3859,(R u1 Z207 1),(R u1 Z207 1)⟩,Z964,(R u98 Z1829 98),(R u55 Z2712 55)⟩,⟨⟨(R u1 Z421 1),Z3951,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1161,Z2100,Z2966⟩,⟨⟨Z613,Z4026,Z613,Z613⟩,Z1337,Z2258,Z3341⟩,⟨⟨Z777,(R Z4107 u103 103),Z777,Z777⟩,Z1515,Z2435,Z3637⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3896,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1009 82),(R (R Z1901 u97 97) u103 103),Z2782⟩,⟨⟨Z472,(R Z3969 u103 103),Z472,Z472⟩,Z1205,(R u34 Z2135 34),Z3010⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,(R u95 Z1384 95),(R (R Z2300 u47 47) u61 61),Z3456⟩,⟨⟨Z793,Z4123,Z793,Z793⟩,(R u127 (R u95 Z1598 95) 127),Z2511,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z4143,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1737 98),Z2630⟩,⟨⟨Z329,Z3917,Z329,Z329⟩,(R u18 Z1087 18),(R u55 Z1968 55),(R u55 Z2829 55)⟩,⟨⟨Z539,(R Z3993 u103 103),Z539,Z539⟩,Z1268,Z2211,Z3177⟩,⟨⟨Z671,Z4064,Z671,Z671⟩,Z1440,Z2343,Z3546⟩⟩,⟨⟨⟨Z161,Z3824,Z161,Z161⟩,⟨(R u82 (R Z916 u66 66) 82),Z4160,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R (R Z1795 u97 97) u103 103),Z2682⟩,⟨⟨Z400,Z3937,Z400,Z400⟩,Z1130,Z2070,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z579,Z4013,Z579,Z579⟩,(R u18 Z1305 18),Z2240,Z3317⟩,⟨⟨Z722,Z4083,Z722,Z722⟩,(R u95 Z1484 95),Z2368,Z3602⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z972 18),(R Z1850 u104 104),Z2733⟩,⟨⟨(R u65 Z434 65),Z3956,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1178 u119 119),Z2109,Z2989⟩,⟨⟨Z617,Z4030,Z617,Z617⟩,(R Z1362 u31 31),Z2265,Z3395⟩,⟨⟨Z781,(R Z4111 u103 103),Z781,Z781⟩,Z1533,(R (R Z2456 u47 47) u64 64),Z3644⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3900,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1021,(R u34 Z1910 34),Z2789⟩,⟨⟨Z492,Z3973,Z492,Z492⟩,Z1215,(R u98 Z2151 98),Z3016⟩,⟨⟨Z646,Z4047,Z646,Z646⟩,Z1399,(R (R Z2323 u111 111) u125 125),Z3464⟩,⟨⟨Z797,Z4127,Z797,Z797⟩,Z1618,(R Z2539 u97 97),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z812,Z4132,Z812,Z812⟩,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z305,(R Z3906 u103 103),Z305,Z305⟩,Z1058,(R u34 Z1922 34),Z2805⟩,⟨⟨Z513,Z3978,Z513,Z513⟩,Z1235,(R u98 Z2160 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z653,(R Z4053 u103 103),Z653,Z653⟩,Z1406,(R (R Z2328 u111 111) u125 125),Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z890 18),Z4149,(R u18 Z890 18),(R u18 Z890 18)⟩,Z1746,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R Z351 u103 103),Z3924,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u82 Z1103 82),Z2013,(R u55 Z2865 55)⟩,⟨⟨Z547,Z3998,Z547,Z547⟩,Z1282,(R (R Z2222 u111 111) u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z702,(R Z4070 u96 96),Z702,Z702⟩,Z1464,Z2354,Z3572⟩⟩,⟨⟨⟨Z187,Z3840,Z187,Z187⟩,⟨Z940,Z4165,Z940,Z940⟩,(R u34 Z1811 34),Z2696⟩,⟨⟨(R Z405 u104 104),Z3943,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u55 Z1142 55),Z2088,Z2947⟩,⟨⟨Z594,Z4018,Z594,Z594⟩,(R u82 Z1323 82),Z2250,Z3324⟩,⟨⟨Z735,Z4095,Z735,Z735⟩,Z1501,Z2375,Z3617⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z985 18),Z1875,(R Z2749 u119 119)⟩,⟨⟨(R u65 Z447 65),Z3961,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1191,Z2117,Z2995⟩,⟨⟨Z624,(R Z4035 u96 96),Z624,Z624⟩,(R u95 Z1368 95),Z2270,Z3432⟩,⟨⟨Z786,Z4116,Z786,Z786⟩,Z1546,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z821,Z4136,Z821,Z821⟩,(R u34 (R u1 Z1669 1) 34),Z2594⟩,⟨⟨Z314,Z3910,Z314,Z314⟩,Z1069,(R u98 Z1938 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z524,Z3982,Z524,Z524⟩,Z1247,(R (R Z2191 u47 47) u59 59),Z3111⟩,⟨⟨Z660,Z4057,Z660,Z660⟩,Z1414,Z2332,Z3498⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z903 82),Z4153,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1763,Z2653⟩,⟨⟨Z363,Z3929,Z363,Z363⟩,(R u82 Z1114 82),Z2020,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z556,Z4006,Z556,Z556⟩,Z1288,Z2228,Z3223⟩,⟨⟨Z706,(R Z4074 u96 96),Z706,Z706⟩,(R Z1472 u61 61),Z2359,Z3579⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3849,(R u1 Z195 1),(R u1 Z195 1)⟩,Z961,Z1824,(R u55 Z2703 55)⟩,⟨⟨(R u1 Z414 1),Z3947,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1156,Z2094,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z600,Z4023,Z600,Z600⟩,(R u82 Z1331 82),Z2255,Z3333⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R Z4104 u103 103),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1510,Z2379,Z3632⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1000 82),Z1898,Z2753⟩,⟨⟨Z455,Z3965,Z455,Z455⟩,Z1199,(R u34 Z2128 34),Z3003⟩,⟨⟨Z630,Z4040,Z630,Z630⟩,(R u95 Z1378 95),Z2276,Z3445⟩,⟨⟨Z790,Z4120,Z790,Z790⟩,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 (R u1 Z836 1) 18),Z4140,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R Z1729 u2 2) 34),(R u55 Z2613 55)⟩,⟨⟨Z320,Z3914,Z320,Z320⟩,(R u18 Z1081 18),(R Z1955 u104 104),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z531,Z3986,Z531,Z531⟩,Z1259,Z2198,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z667,Z4061,Z667,Z667⟩,Z1429,Z2339,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z910 82),Z4157,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1782,Z2679⟩,⟨⟨Z382,Z3934,Z382,Z382⟩,(R u82 Z1121 82),Z2034,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z564,Z4010,Z564,Z564⟩,(R u18 Z1299 18),Z2233,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z719,(R Z4078 u96 96),Z719,Z719⟩,Z1478,Z2364,Z3594⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3860,(R u1 Z211 1),(R u1 Z211 1)⟩,Z967,(R u98 Z1839 98),(R u55 Z2713 55)⟩,⟨⟨(R u1 Z423 1),Z3952,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1163 95),Z2102,Z2968⟩,⟨⟨Z614,Z4027,Z614,Z614⟩,Z1341,Z2259,Z3372⟩,⟨⟨Z778,(R Z4108 u103 103),Z778,Z778⟩,Z1516,Z2448,Z3639⟩⟩,⟨⟨⟨Z275,Z3897,Z275,Z275⟩,(R u82 Z1010 82),(R (R Z1904 u97 97) u103 103),Z2783⟩,⟨⟨(R Z483 u2 2),Z3970,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1211,(R u34 Z2137 34),Z3012⟩,⟨⟨Z634,Z4044,Z634,Z634⟩,(R Z1391 u123 123),(R (R Z2302 u47 47) u61 61),Z3460⟩,⟨⟨Z794,Z4124,Z794,Z794⟩,(R u127 (R u95 Z1599 95) 127),Z2525,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 (R u65 Z862 65) 82),Z4144,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1739 98),Z2636⟩,⟨⟨Z331,Z3918,Z331,Z331⟩,(R u18 Z1088 18),(R u55 Z1970 55),Z2859⟩,⟨⟨Z542,(R Z3994 u103 103),Z542,Z542⟩,Z1271,(R (R Z2217 u111 111) u123 123),Z3196⟩,⟨⟨Z694,(R Z4065 u96 96),Z694,Z694⟩,(R Z1441 u96 96),Z2344,Z3547⟩⟩,⟨⟨⟨Z172,Z3830,Z172,Z172⟩,⟨Z917,Z4161,Z917,Z917⟩,Z1799,Z2690⟩,⟨⟨(R Z401 u104 104),Z3938,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1132,Z2076,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z588,Z4014,Z588,Z588⟩,(R u18 Z1306 18),Z2241,Z3318⟩,⟨⟨Z723,Z4085,Z723,Z723⟩,(R u95 Z1485 95),Z2369,Z3613⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z974 18),Z1852,Z2736⟩,⟨⟨(R u65 Z440 65),Z3957,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1182,(R Z2111 u97 97),Z2990⟩,⟨⟨Z618,Z4031,Z618,Z618⟩,(R (R Z1363 u31 31) u59 59),Z2266,Z3412⟩,⟨⟨Z782,(R Z4112 u103 103),Z782,Z782⟩,Z1534,(R (R Z2458 u47 47) u64 64),Z3651⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3901,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1023,(R u34 Z1911 34),Z2793⟩,⟨⟨Z497,Z3974,Z497,Z497⟩,Z1218,(R u98 Z2152 98),Z3017⟩,⟨⟨Z648,Z4048,Z648,Z648⟩,Z1400,(R Z2324 u111 111),Z3465⟩,⟨⟨Z805,Z4128,Z805,Z805⟩,(R Z1627 u31 31),(R u34 (R u18 Z2551 18) 34),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z814,Z4133,Z814,Z814⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z308,Z3907,Z308,Z308⟩,Z1059,(R u34 Z1923 34),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z518,Z3979,Z518,Z518⟩,Z1236,(R u98 Z2163 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z654,Z4054,Z654,Z654⟩,Z1407,Z2329,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z894 18),Z4150,(R u18 Z894 18),(R u18 Z894 18)⟩,Z1751,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R Z352 u103 103),(R Z3925 u96 96),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1107 82),Z2016,(R u55 Z2866 55)⟩,⟨⟨Z548,Z3999,Z548,Z548⟩,Z1283,Z2223,Z3220⟩,⟨⟨Z703,(R Z4071 u96 96),Z703,Z703⟩,(R (R Z1469 u31 31) u61 61),Z2356,Z3574⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3841,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z950,Z4166,Z950,Z950⟩,(R u34 Z1812 34),Z2697⟩,⟨⟨Z406,Z3944,Z406,Z406⟩,(R u55 Z1145 55),Z2089,Z2948⟩,⟨⟨Z596,(R Z4019 u96 96),Z596,Z596⟩,(R u82 Z1325 82),Z2252,Z3325⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4099,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1502,Z2376,Z3618⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,Z995,Z1886,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z449 65),Z3962,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1192,(R u34 Z2119 34),Z2997⟩,⟨⟨Z625,Z4036,Z625,Z625⟩,Z1369,Z2271,Z3434⟩,⟨⟨Z787,Z4117,Z787,Z787⟩,(R Z1547 u96 96),(R (R Z2483 u104 104) u111 111),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z824 u96 96),Z4137,(R Z824 u96 96),(R Z824 u96 96)⟩,(R u34 Z1719 34),(R u55 Z2601 55)⟩,⟨⟨Z315,Z3911,Z315,Z315⟩,Z1070,(R u98 Z1948 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z525,Z3983,Z525,Z525⟩,Z1248,(R (R Z2193 u47 47) u59 59),Z3113⟩,⟨⟨Z663,Z4058,Z663,Z663⟩,Z1423,Z2333,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z906 82),Z4154,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1769,Z2668⟩,⟨⟨Z372,Z3930,Z372,Z372⟩,(R u82 Z1115 82),Z2021,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z557,Z4007,Z557,Z557⟩,(R u18 Z1290 18),Z2229,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z715,(R Z4075 u96 96),Z715,Z715⟩,(R (R Z1473 u31 31) u61 61),Z2361,Z3589⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3854,(R u1 Z205 1),(R u1 Z205 1)⟩,Z962,(R u98 Z1827 98),(R u55 Z2704 55)⟩,⟨⟨(R u1 Z417 1),(R Z3949 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u95 Z1157 95),Z2096,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z606,Z4024,Z606,Z606⟩,(R u82 Z1332 82),Z2256,Z3337⟩,⟨⟨(R u95 Z756 95),(R Z4105 u103 103),(R u95 Z756 95),(R u95 Z756 95)⟩,Z1513,Z2380,Z3633⟩⟩,⟨⟨⟨Z244,Z3881,Z244,Z244⟩,(R u82 Z1007 82),(R (R Z1899 u97 97) u103 103),Z2776⟩,⟨⟨Z460,(R Z3966 u96 96),Z460,Z460⟩,Z1200,(R u34 Z2131 34),Z3004⟩,⟨⟨Z631,Z4041,Z631,Z631⟩,(R u95 Z1379 95),(R (R Z2297 u47 47) u61 61),Z3451⟩,⟨⟨Z791,Z4121,Z791,Z791⟩,(R u127 (R u95 Z1595 95) 127),(R (R Z2487 u104 104) u128 128),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z4141,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u98 Z1735 98),Z2623⟩,⟨⟨Z323,Z3915,Z323,Z323⟩,(R u18 Z1082 18),(R u55 Z1961 55),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z532,(R Z3987 u96 96),Z532,Z532⟩,Z1260,Z2200,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z668,Z4062,Z668,Z668⟩,Z1430,Z2341,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z912 82),Z4158,(R u82 Z912 82),(R u82 Z912 82)⟩,Z1792,Z2680⟩,⟨⟨Z385,Z3935,Z385,Z385⟩,Z1126,Z2064,Z2912⟩,⟨⟨Z565,Z4011,Z565,Z565⟩,(R u18 Z1302 18),Z2235,(R Z3228 u125 125)⟩,⟨⟨Z720,(R Z4079 u103 103),Z720,Z720⟩,Z1479,Z2365,Z3595⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3861,(R u1 Z212 1),(R u1 Z212 1)⟩,Z970,(R u98 Z1840 98),(R u55 Z2716 55)⟩,⟨⟨(R u1 Z424 1),Z3954,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u95 Z1166 95),Z2103,Z2969⟩,⟨⟨Z615,Z4028,Z615,Z615⟩,Z1344,Z2261,Z3384⟩,⟨⟨Z779,(R Z4109 u103 103),Z779,Z779⟩,Z1525,Z2450,Z3641⟩⟩,⟨⟨⟨Z287,Z3898,Z287,Z287⟩,(R u82 Z1011 82),Z1905,Z2787⟩,⟨⟨(R Z484 u2 2),Z3971,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1212,(R u98 Z2145 98),Z3013⟩,⟨⟨Z643,Z4045,Z643,Z643⟩,Z1394,Z2307,Z3462⟩,⟨⟨Z795,Z4125,Z795,Z795⟩,(R (R u95 Z1600 95) u96 96),(R Z2537 u97 97),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3765,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u82 (R u65 Z864 65) 82),Z4145,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1740 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z332,Z3919,Z332,Z332⟩,(R u18 Z1089 18),(R u55 Z1974 55),(R u55 Z2860 55)⟩,⟨⟨Z543,Z3995,Z543,Z543⟩,Z1274,(R Z2218 u111 111),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z695,(R (R Z4067 u96 96) u103 103),Z695,Z695⟩,(R Z1442 u96 96),Z2345,Z3553⟩⟩,⟨⟨⟨Z176,Z3833,Z176,Z176⟩,⟨Z922,Z4162,Z922,Z922⟩,(R u34 Z1800 34),Z2691⟩,⟨⟨(R Z402 u104 104),Z3939,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u55 Z1133 55),Z2080,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z589,Z4015,Z589,Z589⟩,(R u82 Z1316 82),Z2242,Z3319⟩,⟨⟨Z724,Z4087,Z724,Z724⟩,Z1490,Z2370,Z3614⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z981 18),Z1854,Z2745⟩,⟨⟨(R u65 Z441 65),Z3958,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1184,(R Z2112 u97 97),Z2991⟩,⟨⟨Z620,Z4032,Z620,Z620⟩,(R (R Z1364 u31 31) u59 59),Z2267,Z3415⟩,⟨⟨Z783,(R Z4113 u103 103),Z783,Z783⟩,Z1535,(R (R Z2459 u47 47) u64 64),Z3652⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3902,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1038,(R u34 Z1916 34),Z2794⟩,⟨⟨Z498,Z3975,Z498,Z498⟩,Z1224,(R u98 Z2154 98),Z3071⟩,⟨⟨Z650,Z4049,Z650,Z650⟩,Z1401,(R (R Z2325 u111 111) u125 125),Z3467⟩,⟨⟨Z807,Z4129,Z807,Z807⟩,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3722⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
