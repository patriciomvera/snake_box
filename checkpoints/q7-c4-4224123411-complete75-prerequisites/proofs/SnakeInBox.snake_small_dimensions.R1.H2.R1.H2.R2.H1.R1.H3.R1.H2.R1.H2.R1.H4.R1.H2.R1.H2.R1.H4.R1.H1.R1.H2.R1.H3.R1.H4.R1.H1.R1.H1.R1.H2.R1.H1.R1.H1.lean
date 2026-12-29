import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2277850 : Store4 := (node (node (node (node (node (lf 155659) (lf 11879686285) (lf 1777753) (lf 3350935)) (node (lf 95667109314694) (lf 12685058197) (lf 860261) (lf 3391869)) (node (lf 119307280490633) (lf 103915929829532) (lf 16175194287) (lf 11677417518)) (node (lf 1400995) (lf 7315628109) (lf 1024059) (lf 1015904))) (node (node (lf 13355786375) (lf 1450033) (lf 977398781112287384) (lf 3457359)) (node (lf 5570224147) (lf 1515577) (lf 131407277777063) (lf 133051108442136)) (node (lf 85232590957988797898440714) (lf 581699) (lf 8892402629997261095088) (lf 548922)) (node (lf 56628540203047) (lf 1504245711217672206) (lf 1958111) (lf 16644014200))) (node (node (lf 1006739467) (lf 16174686383) (lf 999920078253867162) (lf 3514795)) (node (lf 117108525703317) (lf 136901614297257) (lf 108807751488355205353373736) (lf 10469998620)) (node (lf 121506840682645) (lf 118210990497927) (lf 2007157) (lf 128655746220096)) (node (lf 3825541159) (lf 133605092909203) (lf 3547567) (lf 3825541159))) (node (node (lf 10537246859) (lf 819754100241744018) (lf 121510263619740) (lf 3441009)) (node (lf 118207768879239) (lf 3959840795) (lf 1071986469458690250) (lf 12215148598)) (node (lf 53328528793629) (lf 15638143177) (lf 141303956283625) (lf 14362083414)) (node (lf 58827831894059) (lf 16443416725) (lf 3162407) (lf 58827831894059)))) (node (node (node (lf 1335431) (lf 15906218125) (lf 53332287348761) (lf 3506497)) (node (lf 11879424137) (lf 31339772698647) (lf 1908965) (lf 10200793112)) (node (lf 7969822190145161576596) (lf 1441187618913386528) (lf 1080995317913796782) (lf 12214362166)) (node (lf 1384611) (lf 13758980237) (lf 876603) (lf 1015909))) (node (node (lf 11208417415) (lf 62125695688745) (lf 6107586635) (lf 3342675)) (node (lf 10403094675) (lf 66524279136297) (lf 131407143297191) (lf 100066027552796)) (node (lf 119857237680274) (lf 696397) (lf 1990771) (lf 786490)) (node (lf 100617059377319) (lf 53331750412361) (lf 17248952513) (lf 100617059377319))) (node (node (lf 5033385995) (lf 12953460905) (lf 1810525) (lf 3359079)) (node (lf 30238650343447) (lf 136901614280857) (lf 136904835915945) (lf 12885426206)) (node (lf 8117288054694580748428) (lf 126457260597382) (lf 112434676543674628493180980) (lf 1015875)) (node (lf 7046832169) (lf 7852433491) (lf 3522845) (lf 7046832169))) (node (node (lf 112711552835723) (lf 4094107701) (lf 53332287299617) (lf 3178869)) (node (lf 819738705199775878) (lf 35738222026797) (lf 1071985919098699946) (lf 639011)) (node (lf 53328528777241) (lf 1663051) (lf 141303956185305) (lf 14362312790)) (node (lf 129204361715851) (lf 1540279456911474758) (lf 3359023) (lf 129204361715851)))) (node (node (node (lf 89070240874630) (lf 1360113478899417102) (lf 136903762043093) (lf 3227973)) (node (lf 936845489046913160) (lf 1396146124410372118) (lf 1612345848116297798) (lf 105563317338136)) (node (lf 1269787) (lf 141300197728433) (lf 1657386792527921200) (lf 12214599734)) (node (lf 1482921) (lf 15906611405) (lf 8389566525) (lf 15436054630))) (node (node (lf 1188989886728839174) (lf 106114751783085) (lf 122610379350219) (lf 3490135)) (node (lf 12013723795) (lf 66524816023577) (lf 1071984270166769830) (lf 117658213859356)) (node (lf 51131384569883) (lf 1876169) (lf 134706483716307) (lf 15704342586)) (node (lf 127005875314855) (lf 131955422757064) (lf 3227907) (lf 127005875314855))) (node (node (lf 13624254603) (lf 8855301943827497320616) (lf 68725987057749) (lf 3539303)) (node (lf 30238650327059) (lf 136901614182553) (lf 8855486620552901755048) (lf 786462)) (node (lf 8117414157133615890572) (lf 5436416009) (lf 136905641074869) (lf 827470)) (node (lf 15637749927) (lf 14564368595) (lf 3473695) (lf 15637749927))) (node (node (lf 1171471) (lf 7852236853) (lf 1585320401054597152) (lf 3252619)) (node (lf 84628054252200188107210772) (lf 35738221977629) (lf 132507057873069) (lf 1876131)) (node (lf 106113677893785) (lf 129207314768011) (lf 1153058410180968632) (lf 131956025983066)) (node (lf 3288703019) (lf 122610110882003) (lf 3522863) (lf 3288703019)))) (node (node (node (lf 2617434119) (lf 8781442908838841073806) (lf 136903762043033) (lf 3244363)) (node (lf 1204243) (lf 101167352135846) (lf 131407277777123) (lf 10201333784)) (node (lf 50029859676187) (lf 1153027620096901296) (lf 141303419314353) (lf 131953610063926)) (node (lf 1876149) (lf 44535523106831) (lf 68727329235005) (lf 15704490090))) (node (node (lf 110511187370119) (lf 11879702697) (lf 122610245066907) (lf 3375457)) (node (lf 14161436819) (lf 106115288719529) (lf 62129454243913) (lf 128653330300956)) (node (lf 121506840682651) (lf 47834058006599) (lf 134156727894226) (lf 1015866)) (node (lf 127005875298439) (lf 133605092925651) (lf 3350935) (lf 127005875298439))) (node (node (lf 11476885643) (lf 92487031319405306755432466) (lf 68725987057693) (lf 3342697)) (node (lf 47832447049751) (lf 4094124083) (lf 130307900334283) (lf 16107044894)) (node (lf 1288047087694561294) (lf 13490512009) (lf 1693419988130267224) (lf 16107044942)) (node (lf 15637881001) (lf 16443449557) (lf 3195173) (lf 15637881001))) (node (node (lf 43432789794823) (lf 16443154611) (lf 1053968771944571042) (lf 3506553)) (node (lf 119307817394327) (lf 68723839311901) (lf 1067481769849749676) (lf 16241680498)) (node (lf 352291) (lf 6241755211) (lf 9445854496202495295672) (lf 15435874400)) (node (lf 11879686315) (lf 999917878962176198) (lf 3424567) (lf 11879686315))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906250925) (lf 53332287348821) (lf 3375425)) (node (lf 10805698697) (lf 16443220149) (lf 893029) (lf 3416479)) (node (lf 119309428007061) (lf 1581121) (lf 16040943847) (lf 11677958190)) (node (lf 1466531) (lf 14027432139) (lf 942187) (lf 15705350250))) (node (node (lf 10134610055) (lf 35737416622125) (lf 1117012018828214424) (lf 3490127)) (node (lf 3422773267) (lf 35737953558581) (lf 131407143526599) (lf 136349643374616)) (node (lf 120407060603027) (lf 614467) (lf 9445818464107209818288) (lf 639034)) (node (lf 56628540137479) (lf 1712209) (lf 17181819102) (lf 56628540137479))) (node (node (lf 1812062219) (lf 12953460909) (lf 999920078253801626) (lf 3539297)) (node (lf 954862087519248530) (lf 136901614297241) (lf 136905372803303) (lf 1335326)) (node (lf 103914386137229) (lf 127007083520135) (lf 68727597867123) (lf 131954281152576)) (node (lf 7046766631) (lf 133605361344659) (lf 3326217) (lf 7046766631))) (node (node (lf 11610988683) (lf 1089970077883973778) (lf 14967070935) (lf 3457393)) (node (lf 118209782161559) (lf 3959775259) (lf 1071986469458690218) (lf 475171)) (node (lf 35736342749209) (lf 14564270217) (lf 141303956283577) (lf 126458199326806)) (node (lf 90068884532266470469812234) (lf 9003002018649834406036) (lf 3309863) (lf 90068884532266470469812234)))) (node (node (node (lf 1204363) (lf 1433647) (lf 66526426882073) (lf 3522881)) (node (lf 14027202697) (lf 1396146674501828646) (lf 1941733) (lf 10939990040)) (node (lf 7969822186296669536392) (lf 1441187618644951072) (lf 1974385) (lf 12214452278)) (node (lf 1417379) (lf 14832771277) (lf 745531) (lf 1876092))) (node (node (lf 13355901063) (lf 62126769446959) (lf 6107586587) (lf 3359063)) (node (lf 12013707411) (lf 66524279136281) (lf 1071984270166999238) (lf 10469457948)) (node (lf 119857237680266) (lf 11953940565911115726914) (lf 7852679251) (lf 827450)) (node (lf 96218610196615) (lf 62128917192783) (lf 141303889133760) (lf 96218610196615))) (node (node (lf 5033517067) (lf 132504104607913) (lf 68725987057755) (lf 3424615)) (node (lf 47830836387863) (lf 106115288604825) (lf 136905372803273) (lf 639006)) (node (lf 8117414157133615939732) (lf 1646665) (lf 136905641320661) (lf 14362001486)) (node (lf 7046897705) (lf 6241853525) (lf 3359007) (lf 7046897705))) (node (node (lf 11611119757) (lf 3825639445) (lf 1585320401323098192) (lf 3277173)) (node (lf 963853893275631750) (lf 35738222026781) (lf 1941613) (lf 1335374)) (node (lf 53330676293661) (lf 99740291233316286277107722) (lf 141303956054201) (lf 14630518874)) (node (lf 783720904639398026) (lf 1540279456911474710) (lf 3440943) (lf 783720904639398026)))) (node (node (node (lf 1105927) (lf 1360113478899384334) (lf 119311441764505) (lf 3293509)) (node (lf 936845490254889100) (lf 101717107957927) (lf 1612345848116297766) (lf 10201186328)) (node (lf 17044376608787) (lf 141300197695665) (lf 1657386792527724592) (lf 12214640694)) (node (lf 1876137) (lf 15906480269) (lf 8389501021) (lf 131957099724906))) (node (node (lf 10268778631) (lf 11879702701) (lf 122610379350171) (lf 3539287)) (node (lf 14161207443) (lf 106115288719541) (lf 1071983720075411622) (lf 119857237147676)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 134706483716275) (lf 16107044922)) (node (lf 100617059360903) (lf 1728595) (lf 3285391) (lf 100617059360903))) (node (node (lf 10403045515) (lf 1466419) (lf 53332555767837) (lf 3178857)) (node (lf 47830836371475) (lf 9150449853405433594024) (lf 9150634525732254580904) (lf 1875998)) (node (lf 17044242358287) (lf 14027399367) (lf 1103514964915290292) (lf 1876046)) (node (lf 12416589993) (lf 14832804051) (lf 3490079) (lf 12416589993))) (node (node (lf 25840603750411) (lf 12416622771) (lf 1859683) (lf 3375481)) (node (lf 84628054252200188107210760) (lf 68723839311925) (lf 130307900154029) (lf 15436374118)) (node (lf 12953329821) (lf 119860459298954) (lf 1153058410180837560) (lf 136354072559706)) (node (lf 4094009387) (lf 119311441748167) (lf 3162419) (lf 4094009387)))) (node (node (node (lf 4765048839) (lf 1071953480082866318) (lf 136903762026649) (lf 3342667)) (node (lf 1543675923) (lf 101167352135830) (lf 128108608643271) (lf 15369175064)) (node (lf 32437673615379) (lf 1153027620096901280) (lf 132506789224625) (lf 136351656640566)) (node (lf 1026919682631073954) (lf 1504246261309063238) (lf 14020088509751603462204) (lf 136355548954736))) (node (node (lf 11342651529) (lf 132503030849705) (lf 122610245001371) (lf 3440993)) (node (lf 7748434236364146507923) (lf 106115288719513) (lf 62129454243881) (lf 131951865233436)) (node (lf 86322065875085) (lf 56630151028807) (lf 134156727894194) (lf 12885540928)) (node (lf 6715398561535624495238) (lf 133605361361107) (lf 3449251) (lf 6715398561535624495238))) (node (node (lf 13624369291) (lf 100617462112403) (lf 105181121517887267174711324) (lf 3309933)) (node (lf 100615582834835) (lf 4094124075) (lf 131407411962059) (lf 16643981342)) (node (lf 1288046537603203086) (lf 14564335817) (lf 1693419988130267192) (lf 16241279054)) (node (lf 15637749897) (lf 14564368533) (lf 3260709) (lf 15637749897))) (node (node (lf 43433863667727) (lf 12685090997) (lf 1089997568963535010) (lf 3539321)) (node (lf 119307280507017) (lf 106115557138589) (lf 1080994217999302828) (lf 16644333688)) (node (lf 417827) (lf 7315497035) (lf 1024115) (lf 15704342624)) (node (lf 12684992683) (lf 999917878962176150) (lf 3473719) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 12684992653) (lf 53332287348809) (lf 3440961)) (node (lf 14026924169) (lf 16443154581) (lf 958565) (lf 3383707)) (node (lf 6789122479188201341064) (lf 35738222010417) (lf 16040943791) (lf 12214288438)) (node (lf 1859747) (lf 14832738507) (lf 942139) (lf 16242221170))) (node (node (lf 11208351879) (lf 62125695688749) (lf 1794139) (lf 3539279)) (node (lf 5570256915) (lf 66524279136309) (lf 131407143526567) (lf 10201563160)) (node (lf 120407060603019) (lf 680003) (lf 9445818464106941382832) (lf 14362001466)) (node (lf 88858040197222780681601030) (lf 53331750412365) (lf 17249018097) (lf 88858040197222780681601030))) (node (node (lf 5033287691) (lf 132504104607917) (lf 990912328639266970) (lf 3228003)) (node (lf 1237015) (lf 106115288703129) (lf 132506789404873) (lf 12214255646)) (node (lf 121508719730837) (lf 127008023044231) (lf 68727597867061) (lf 12885917760)) (node (lf 3825606697) (lf 981902380739747986) (lf 3522841) (lf 3825606697))) (node (node (lf 95118293049483) (lf 3825639475) (lf 14967062742) (lf 3482023)) (node (lf 118209782145171) (lf 1548349) (lf 1071986469458493610) (lf 1335354)) (node (lf 53328528793625) (lf 15638012041) (lf 136905641238745) (lf 131955757547606)) (node (lf 96218878664843) (lf 1761367) (lf 3162411) (lf 96218878664843)))) (node (node (node (lf 1335435) (lf 26941189316623) (lf 66526963769417) (lf 3547567)) (node (lf 792721504878035080) (lf 1396146674501828630) (lf 2007269) (lf 100065759117336)) (node (lf 7969822190145161576584) (lf 106115557171377) (lf 62129722499121) (lf 117659958689846)) (node (lf 1482915) (lf 15906513101) (lf 8389566573) (lf 131956831289446))) (node (node (lf 13356032135) (lf 62126769446957) (lf 6107521051) (lf 3424599)) (node (lf 14161191059) (lf 66524816023605) (lf 1071984270166999206) (lf 105563585773596)) (node (lf 119857170497674) (lf 1679561) (lf 7852679219) (lf 1876026)) (node (lf 127005338443943) (lf 16174948557) (lf 3162371) (lf 127005338443943))) (node (node (lf 10403029131) (lf 16174686377) (lf 53332555816989) (lf 3457383)) (node (lf 30238247673863) (lf 136902151184553) (lf 136905372803241) (lf 14362001438)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 136905641320629) (lf 14630469710)) (node (lf 11879653543) (lf 7852499029) (lf 3408159) (lf 11879653543))) (node (node (lf 13758603405) (lf 7852204085) (lf 1585320401323098144) (lf 3309941)) (node (lf 963870385950048390) (lf 68723839311931) (lf 110016382146554406048989228) (lf 14631067738)) (node (lf 53330676293657) (lf 129207314784459) (lf 136904835801273) (lf 126458467762266)) (node (lf 1053936882281627786) (lf 1540279456911376406) (lf 3457327) (lf 1053936882281627786)))) (node (node (node (lf 1006706695) (lf 1360112928808026126) (lf 136903762043081) (lf 3342661)) (node (lf 936845490254889096) (lf 101717107957911) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 17044376608779) (lf 141300197695649) (lf 1657386792259289136) (lf 15369420854)) (node (lf 1482925) (lf 8707854109071898132620) (lf 8389500989) (lf 133056611369066))) (node (node (lf 13490004103) (lf 132503030849709) (lf 121510733439179) (lf 3244381)) (node (lf 12013756563) (lf 101717107974297) (lf 1908841) (lf 10469769244)) (node (lf 85837127663781805736280076) (lf 125358554317000) (lf 134706483585203) (lf 16241279034)) (node (lf 127005875364007) (lf 47834460741651) (lf 3293443) (lf 127005875364007))) (node (node (lf 11476787339) (lf 32439284441139) (lf 68725987057741) (lf 3211625)) (node (lf 30238650327047) (lf 9150418326558640242840) (lf 9150666052578913616040) (lf 15435874334)) (node (lf 1288047087694594070) (lf 14564270279) (lf 1117027413064843444) (lf 15435874382)) (node (lf 11879653513) (lf 16443416787) (lf 3522847) (lf 11879653513))) (node (node (lf 43432789794827) (lf 12685058227) (lf 106994141370980030466244642) (lf 3424633)) (node (lf 101715094462613) (lf 35738221912093) (lf 132507057627309) (lf 15704809578)) (node (lf 12953329817) (lf 128656552321162) (lf 1121530463204868280) (lf 14630748250)) (node (lf 4094042157) (lf 122610110881943) (lf 3277107) (lf 4094042157)))) (node (node (node (lf 9597689991) (lf 1071953480082833550) (lf 136903761928345) (lf 3359055)) (node (lf 1812111379) (lf 101167352037526) (lf 128108608643239) (lf 126454038577176)) (node (lf 32437673615371) (lf 1153027620096835744) (lf 9445818464107210014928) (lf 12214829110)) (node (lf 1368103) (lf 1504246261309063182) (lf 2105583) (lf 16107143280))) (node (node (lf 13490135177) (lf 12953460911) (lf 120410684874907) (lf 3473761)) (node (lf 86321931657363) (lf 136902151184567) (lf 66527500754985) (lf 133051376877596)) (node (lf 103914386186389) (lf 56630687948871) (lf 134156727763122) (lf 119859653066816)) (node (lf 8486285992611741450374) (lf 133605361377491) (lf 3482023) (lf 8486285992611741450374))) (node (node (lf 13624500363) (lf 133602945179827) (lf 121510733455517) (lf 3285391)) (node (lf 118207768879251) (lf 4094124059) (lf 131407411962027) (lf 1015838)) (node (lf 1318945) (lf 15638077641) (lf 1693419988130136120) (lf 16643981390)) (node (lf 8560118009301034123400) (lf 16443482325) (lf 3309861) (lf 8560118009301034123400))) (node (node (lf 11745222795) (lf 12416622741) (lf 1089999767986790562) (lf 3187075)) (node (lf 119309428007063) (lf 106115557073053) (lf 16175194347) (lf 1015843)) (node (lf 811043) (lf 6241787981) (lf 1024107) (lf 16107044960)) (node (lf 15906218155) (lf 999917878962077846) (lf 3506487) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 15906349229) (lf 66526963769431) (lf 3473729)) (node (lf 14027071631) (lf 1499191) (lf 1876195) (lf 85772107743256)) (node (lf 7969714099905612644488) (lf 1441187618913452064) (lf 16040911023) (lf 105565330604086)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 876635) (lf 16644874360))) (node (node (lf 13355835527) (lf 35737416622121) (lf 6241869899) (lf 3162451)) (node (lf 5570453523) (lf 66524816023607) (lf 127008828350631) (lf 10469228572)) (node (lf 85772310036618) (lf 811075) (lf 9445818463007429755056) (lf 14630469690)) (node (lf 88859811120682653817520134) (lf 62127843434573) (lf 17249018049) (lf 88859811120682653817520134))) (node (node (lf 2885902347) (lf 16174686381) (lf 999919527894007962) (lf 3342691)) (node (lf 17044108140563) (lf 136902151184565) (lf 136904835915977) (lf 475166)) (node (lf 6936696433977169445004) (lf 117661167575174) (lf 66528305913909) (lf 639043)) (node (lf 3288670217) (lf 6241820755) (lf 3244315) (lf 3288670217))) (node (node (lf 112710479093899) (lf 7852171315) (lf 53332555800657) (lf 3506545)) (node (lf 118209782145159) (lf 35738222026805) (lf 1062978719843958954) (lf 12886237248)) (node (lf 53330676293663) (lf 8560262142083443769480) (lf 136905641107641) (lf 136353804124246)) (node (lf 129204361732267) (lf 48934106488855) (lf 3309867) (lf 129204361732267)))) (node (node (node (lf 1335443) (lf 1360113478899417126) (lf 66526963769369) (lf 3178821)) (node (lf 936836692953890952) (lf 1396146674501730326) (lf 1892455) (lf 10201022488)) (node (lf 7969822190145161560200) (lf 141300197728441) (lf 1657386792527921232) (lf 119858981978166)) (node (lf 1417385) (lf 14027432077) (lf 8389566557) (lf 136354877866086))) (node (node (lf 7305658333200028598407) (lf 62126769446953) (lf 122610379350227) (lf 3473751)) (node (lf 10403111059) (lf 66524816023593) (lf 1044962122311188646) (lf 10469621788)) (node (lf 1286173) (lf 1745097) (lf 7718199347) (lf 15435874362)) (node (lf 100616656707719) (lf 16174948553) (lf 3187075) (lf 100616656707719))) (node (node (lf 11476770955) (lf 16174817457) (lf 68725718605853) (lf 3506535)) (node (lf 47832447000599) (lf 136902151184537) (lf 136904835670185) (lf 14630469662)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 134706483601589) (lf 786510)) (node (lf 12416524455) (lf 6241820693) (lf 3440927) (lf 12416524455))) (node (node (lf 112711552966797) (lf 4094074901) (lf 1585320401323032608) (lf 3342709)) (node (lf 1253401) (lf 68723570860061) (lf 132507057873101) (lf 1335392)) (node (lf 10805813401) (lf 120410282221707) (lf 1153058410180968664) (lf 128657491050586)) (node (lf 1417261) (lf 1540278906820018198) (lf 3506479) (lf 1417261)))) (node (node (node (lf 1543626759) (lf 1071953480082866342) (lf 119311441666201) (lf 3162443)) (node (lf 936845490254872712) (lf 100617327796375) (lf 1612345298024710182) (lf 119856968712216)) (node (lf 32437673631771) (lf 869298094524989600) (lf 141303419347121) (lf 128655075131446)) (node (lf 1876141) (lf 44535523139655) (lf 8389369917) (lf 136355146301546))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 122610245066955) (lf 3318163)) (node (lf 14161240211) (lf 136901614297269) (lf 66528037642343) (lf 126454307012636)) (node (lf 88521223397525) (lf 1630279) (lf 133605898215603) (lf 16643981370)) (node (lf 127005338427527) (lf 102158438020455122562727954) (lf 3326211) (lf 127005338427527))) (node (node (lf 13624270987) (lf 32439284424723) (lf 53332555702301) (lf 3309929)) (node (lf 47830836371463) (lf 9150449853405299277976) (lf 1925227) (lf 15704342558)) (node (lf 1288047087694594062) (lf 15638012103) (lf 2039929) (lf 15704342606)) (node (lf 15637815465) (lf 14832836821) (lf 3178789) (lf 15637815465))) (node (node (lf 25840603750407) (lf 12148170901) (lf 133606435250403) (lf 3449251)) (node (lf 119307280507029) (lf 68723839311917) (lf 1080994218402152620) (lf 16107462768)) (node (lf 319523) (lf 1679437) (lf 1153058409375531192) (lf 1876064)) (node (lf 7315267629) (lf 119311441649815) (lf 3359031) (lf 7315267629)))) (node (node (node (lf 10134560903) (lf 1071952929991475342) (lf 1117012018962530504) (lf 3440975)) (node (lf 1812127763) (lf 100617260679318) (lf 131407277777095) (lf 131951596797976)) (node (lf 50031738740763) (lf 1153027619828400288) (lf 9445818464107210014896) (lf 12885426234)) (node (lf 56628540153895) (lf 1504246261309030414) (lf 2105567) (lf 16241361010))) (node (node (lf 900812294652502150) (lf 132504104607919) (lf 999920078253867210) (lf 3490145)) (node (lf 99516339658901) (lf 101717107875993) (lf 108807456308923179341512744) (lf 136349911810076)) (node (lf 121506572230805) (lf 127008023060679) (lf 133605831098546) (lf 12885688384)) (node (lf 8486322021408760414342) (lf 120410953375891) (lf 3514795) (lf 8486322021408760414342))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 121510733389981) (lf 3375473)) (node (lf 100615582834823) (lf 3959840811) (lf 129207851638955) (lf 12214255651)) (node (lf 35736342749213) (lf 14027399305) (lf 1693419987324829752) (lf 1015886)) (node (lf 1400875) (lf 14832803989) (lf 3326245) (lf 1400875))) (node (node (lf 11745222791) (lf 16443187381) (lf 827491) (lf 3219847)) (node (lf 101715094446217) (lf 105565801316524) (lf 16175194343) (lf 1335420)) (node (lf 1368227) (lf 7315529805) (lf 1024091) (lf 16643981408)) (node (lf 12685025453) (lf 999917328870719638) (lf 3522871) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcd23d1c3ab0735 0x1a1432447a586b6 0x172e34285ca8f4f 0x1eae0aa87a98c06) (w 0x192c2f5c6770bd5 0x1de425b877e8f5b 0x1ec634286028f5f 0x1e6c3be840f0d3d)) (q (w 0x182e2e0860a8f37 0x174c18585bf0c11 0x1ed633b86748f67 0x19dc33047b78c0a) (w 0xd6c21147b98cea 0x1ef623b84aa8f77 0x17a23dfc4170669 0x19dc31d47c18d0a))) (q (q (w 0x1f0e23886758cea 0x59c23847c58aba 0x1f2625b85588f8f 0x5643e5c5cb0c71) (w 0x1f3e34286728f9b 0x19323e8c6850c71 0x1ec42f447d38b7a 0x1ec63e785f68bd3)) (q (w 0x197a3e7c3830f49 0xe5419a47d58d0a 0x36c12f829a8faf 0x17562e085d48fb3) (w 0x68410747db82ae 0x37c0d9829c841f 0x1f7e3e0865e8fbb 0x17423f0c22b0615)))) (q (q (q (w 0xa6a3f1c5ed0cca 0x31414d47e581b6 0x1fa607083fc8fcf 0x161e2c385890e4d) (w 0x84208fc11f02ad 0x19f42f941e183c2 0xfec1ec85388be7 0x15523f5c59f0772)) (q (w 0xd6c1fe47ed84fe 0x1f5432447ef86a6 0x1fce02b84e48fe3 0x5623fac7e302ad) (w 0x9823fbc1650192 0x6d425647f984e6 0xc243d481588ff7 0x1ffe320863e8ffb))) (q (q (w 0xc2423788018c12 0x188633286209007 0x17bc311c6410c45 0x201e2dd85f8900b) (w 0x42404c7cb08dd 0x1ce2405c123024a 0x1c9a406c7270afe 0x42405c6e51016)) (q (w 0x1bfc00846ed8dda 0x1b9e3738010901f 0x42377c6ef0021 0x7fc18046e58dca) (w 0x1efa408c31b063e 0xef41fc47bf8826 0x17b62de85ec9027 0x4a6095800b0251))))) (q (q (q (q (w 0x17da095c6f10021 0x1edc2ae45f78d0a 0x20562fb86028de3 0xa3c40bc5bf0bf9) (w 0x19dc31648198ba6 0xfb440dc5cf0c5b 0x18ae342862a903b 0xa4240fc8070b9d)) (q (w 0x3b2410c5d3102e 0x1b840084823815e 0x17062e085f08dc3 0xc720f2c1e50435) (w 0x6d414f45f18462 0x1c34203871a904b 0x18ac31c48278e22 0x1a0634186809053))) (q (q (w 0x15ca2dfc5bf0ba5 0x7440cd45d38832 0x1cfc153877e8d07 0x16cc2fa482b8e22) (w 0xcaa2d9c5db04b2 0x1bfc0cd45f58c1e 0x16e42ef46ff8f16 0x153434145b9830e)) (q (w 0x5fc2b98577091a 0x1a0e40083088bbf 0xa7a416c3bf07f5 0x138a417c17f0306) (w 0x1a1430e483188ee 0xe7c419c6390d0b 0x1e44261879c906b 0x20e63258494906f)))) (q (q (q (w 0x20e241dc6210ba1 0x130c3b145bb8b76 0x1f4c31748398eca 0x17ae2f585f8907b) (w 0xa041ef81450185 0x17e640e815887bf 0x161c398858b0edd 0x1dbe33b861e8b0f)) (q (w 0x20fe0da85070961 0x1b74420c5810d8d 0xbb417586c09087 0x211e25b8494908b) (w 0x423d9c7b302b1 0x1bac008482f905e 0x212613b80c28dd7 0x14e2425c45f0291))) (q (q (w 0x562426c487091a 0x6f2427c2130fc6 0xd7426941bd82fe 0x15c2428c5230a3e) (w 0x1492429c489091a 0x198a42ac35b06c2 0x113c3b548578b7a 0x1392227c6b50f02)) (q (w 0x13ea42cc1fb040e 0xb5242dc48b071a 0x111a16ac18f032a 0x23242ec3690766) (w 0xb4a42fc04f00aa 0x1db2430c18f032a 0xd9a387c70f0342 0x9ec180486383b2)))))) (q (q (q (q (q (w 0x13e624584f890cb 0x852433c603060d 0x19f42d645eb8bd6 0x61c00185d710d3) (w 0x8442f4830890d7 0x16bc2d680028bd3 0xa3c3d8855e8b5b 0x1ec60fc81ec8b5f)) (q (w 0x11ea436c1a1092d 0x17ea23dc185090e 0x16c274486f8b7a 0x15c274487180b2) (w 0x1f5430e487380aa 0x198c2de86068c3b 0xc1c40a828c8b7b 0x7ec0ff821a8cc7))) (q (q (w 0x2056437864c8fab 0x189a3efc7df0421 0x185a313c60f0cfa 0x150c3af46178cfa) (w 0x21be1de84468a87 0x1ab233bc6770c95 0xb41ff42ef85de 0xf5c19a48758052)) (q (w 0x21e6057844090ef 0xd8e1ec83630669 0x21ee24a8815051d 0x134243ec4b50aed) (w 0x21fe2b7857303b2 0x8423efc7df0a25 0x1a2c00848818bda 0x220e403828c8d17)))) (q (q (q (w 0x221618f827b0639 0xcac00188690c1d 0x21a629e875a8c1f 0x95612a825710d5) (w 0x51a443c2830aa9 0x42032c06505fa 0x12d42b841898312 0xc7c0ff831a9113)) (q (w 0x121c23c488b8b3a 0x22361aa834688f3 0x199a341c68308d9 0xef41fd46678c82) (w 0x1fa63df87e8911f 0x1104448c3dd0a71 0x102423648938776 0x15bc0ec8572912b))) (q (q (w 0xffc1aa83fa912f 0x16ce2d981869133 0x20c2133c2670a5a 0x206c1f5452d8a06) (w 0x11b244dc1551063 0xe14220489d8f96 0x32c0aa489f888e 0x96e12d829a9143)) (q (w 0xdd2451c4770a71 0x2296220843f00b6 0x229e146881f02b1 0xc1a454c2f9060d) (w 0x130c29246f18de2 0x11c2455c5a10b3e 0xc6a456c3ed1052 0x12d429248af82e2))))) (q (q (q (q (w 0xac4185855f0442 0x22ce3e584709163 0x45c0aa48b582ae 0x103c3e1855e916f) (w 0x102440e47c3896e 0x18fa45cc8a10196 0x9e42aa463f8cce 0xe6a333c5390a7e)) (q (w 0x18c245dc4711066 0x17544504817902e 0x22cc0aa48bd8c86 0x23061d5850e917f) (w 0x36440ec81d02a9 0x23161d484709187 0x1c0638085810e05 0x6be0d782bf0539))) (q (q (w 0x41230ac6150655 0x11cc27447038066 0x23261d1846e918f 0x232e28787f10921) (w 0xfe2318c6410c61 0x182c45446418692 0x5d418f48cd8c86 0x17fe30685fe919f)) (q (w 0x23461fc802b07f5 0x18ba466c8cd08d9 0x143a332c3ed0cca 0x18761d587a30c3a) (w 0x6f2320c8d10c81 0xa6414d88d38052 0x1936332864c91ab 0xa6414d819111a5)))) (q (q (q (w 0x234e25a88ca8ccb 0xfaa46bc0d902a9 0xa6246cc63b0c5a 0x73c2bb48db8572) (w 0x14ea0e7c4c9095a 0xcaa46ec54d04ba 0x101420186118c22 0xb41a348df8ce2)) (q (w 0x238e25588e1895a 0x239626185a50add 0x239e2a6825d0a79 0x23a61f6882908d5) (w 0x10fa309c6130655 0x21d414e48eb86da 0x23be33a855891db 0x124424b81c30981))) (q (q (w 0x1306419846e8387 0x11c2195c6270655 0xf5c21f4627906a 0x32c0b288ac91e3) (w 0x23d60ce829891e7 0x192a47bc3d90c81 0x1f44324464b8ede 0x1dbe19e87a28c93)) (q (w 0x1f4614d80290531 0x212247cc2bd0ae5 0x61423c48498156 0x98e0c1826288f3) (w 0x154a0ddc17f0375 0x61423e4553891a 0x7ae0c081ea88fb 0x6fa0f6c18103d9))))))) (q (q (q (q (q (q (w 0x60c13041bf82fe 0x1fb624687ec84c3 0x13422aac48d0aa9 0x122426a44d18912) (w 0x13ee24584fa89ab 0x134a27bc48b09ed 0x60c3fc44d38912 0x21be231886e8ff3)) (q (w 0x1ec21b1c48d06c5 0xf7444347b18302 0x12fe24084be910f 0xdaa2a4c4850a91) (w 0x5e40f1436b8646 0x9660bd825883c7 0x13b20d2c1770349 0xc941db44ed8906))) (q (q (w 0x5de0bb81a6876f 0x6ba0d3c17d08e9 0x121413341af81be 0x11d62da800284cf) (w 0xa2dac5b70005 0x175c0c340038b62 0x16de2ec81868b63 0x61a2ebc5db030d)) (q (w 0x18342e241878bba 0x172630685c88b8b 0x17922ecc67d0bc1 0x19fc2db45db8cfa) (w 0x177633886448b6f 0x1842001c6710005 0x19742eb45e18ce2 0x11d631b84748baf)))) (q (q (q (w 0x170a2f2c6370c25 0x18042da45c38c02 0x5fe0bf80108b6b 0x420c6c18d0021) (w 0x6040084185830a 0x60e0c180108303 0x420c5c18b0021 0x1bcc00846018d86)) (q (w 0x184637c80108c1b 0x42309c6f70021 0x1bd400846378df6 0x26004819a8023) (w 0x66a006c00d0335 0xc9c0d3400f801e 0x121c23e419b88fe 0xc9e2468886834f))) (q (q (w 0x22e2133c17b04cd 0x20f4248447d82ca 0x191614a87f888ff 0x197600680090305) (w 0x148a338c2eb060d 0xf4c448467d8722 0x14ec1ea853e8cff 0x1bce41d81568d87)) (q (w 0x13fc2d146f58742 0x35c06985b48def 0x152c47246f982b2 0x20f617e831c8df7) (w 0x16f617685bd0611 0x14f21e2c0b90789 0x1edc2af48878aaa 0xecc29e47b78616))))) (q (q (q (q (w 0x22e61a283fe9123 0x13ea472c4eb09c1 0x23f627488fb83fa 0x196a47fc02502fd) (w 0x12fa276c4ed0bca 0x22c232dc5b70caa 0x173c2e587b50c06 0x240e15088a89203)) (q (w 0x24161d98369087d 0x1a0a483c02707fd 0x72c25f490982d6 0x13fc26284aa8397) (w 0x93c18e490b867e 0x242e23b890a921b 0x147a487c3ad0669 0x1ef2488c52306ba))) (q (q (w 0x93c29247bd8a06 0x11dc33349138b52 0x245e23b84e0922b 0x9b42a449198a06) (w 0xe6a136c5590abe 0x125a48dc37d06f2 0x5c2da41a5834a 0x24761cf839b008a)) (q (w 0xfa41f680a1076d 0xedc48e8628923f 0x2861f483ed0142 0x72e2ac81cb0ab9) (w 0x116e2f0863508b5 0x18d6277836d09c1 0xdaa490c2fb0019 0x248e1cf839b008a)))) (q (q (q (w 0x22e21c4c389011d 0xcdc1fe48b981ce 0xc1c400846c924b 0x24a6092886e924f) (w 0x12ca48ec91d0c35 0x12b2495c1b90686 0x11b2496c4b306ae 0x1fb433248d991b2)) (q (w 0x13f42d146658aaa 0x24261758908925f 0x552489c4b51225 0x2f405d48099012) (w 0x117c22e83349263 0x24d6127831e9267 0x1384274839111f5 0x248c30b85f491f7))) (q (q (w 0xaf42d383188beb 0x12ac01681ba8c2f 0x140c2d14937895a 0x24ee26583349273) (w 0x104620a84110669 0x13cc49ec05903d5 0x238a49fc4e109d2 0xcd24a0c4ab06aa)) (q (w 0x24ba4a1c41d0836 0xb3c18f49458b4a 0xf5c1c587a4928f 0x25260b9831a8f4b) (w 0x11024a5c2ed060d 0x16d430d494d8246 0x254615b8572929f 0x14922dec5bd0a29)))))) (q (q (q (q (q (w 0xe8c29149538746 0x25462a6895092ab 0x14fa4abc2470a45 0x93429249598786) (w 0x13d4123852692b7 0x25761c583348a4f 0xca41da894f06d5 0x2841f48045002e)) (q (w 0x1a1431587a3073e 0xeac23588e90c72 0x116035808c802f 0xf1629c83c50a75) (w 0x7aa4a7c4ef0669 0xf5419a495f83fa 0x133426181bc92c3 0x255e278895692c7))) (q (q (w 0x1be60ab81150df1 0x11b24b2c0c502b1 0x8bc2dc46758cea 0x3640ac4967845a) (w 0x25ae15e831a92d3 0xfea4b6c38510ed 0x14e24b7c3c101ca 0x25ce1dc89718a96)) (q (w 0x107e1968333083d 0x11c2336c5e50cd9 0x25324bac50f0c7e 0x23bc238494d8786) (w 0x1324168857691df 0x18fe31f851492ef 0xcd44bcc3910a39 0x25f6166857692f7)))) (q (q (q (w 0x5fa4bfc2430639 0x86a4c0c0290166 0x23324c1c4e50a2e 0x116434148cd88b2) (w 0x11dc274498585f2 0x103c1588926930f 0x46c08e85b4924f 0xab417983069313)) (q (w 0x88c11385b09317 0x88c1138186931b 0x3c00686e0931f 0x14e2370c0090e2a) (w 0x8724c8c3d907a2 0x7a402f499380fe 0x265e0a988ac932b 0x26424ccc2410435))) (q (q (w 0x8d410d499b88ee 0x8743d8821e933b 0x110c05b843e8f63 0x17e606585f8933f) (w 0x13a4271838706e5 0x20ce419839c9343 0x1b82336c66d04d9 0xb2c18f46e18e2a)) (q (w 0x90c41e49a38492 0x8ac25b87b6907b 0x53405481508f6f 0x269e3da87c8934b) (w 0x23f648b847711f9 0x250448bc3610669 0x26a623b85031336 0x55a4d5c63908d9))))) (q (q (q (q (w 0xdec28741198232 0x193c31183a70736 0x84a1bdc7a70cbe 0x6742d743a7833a) (w 0x143e25584b3096a 0x26b60c7823510a1 0x25724d7c0b10305 0xf4e223844307a6)) (q (w 0x14fc29c827904c1 0xfec1aa834892bb 0xefe1df89b187fe 0x14fa4d9c3bd0a7d) (w 0x9e61de853904f2 0x14fa0f9c1f310d5 0x9e61de827904c2 0x87a4dac1b50539))) (q (q (w 0x147a4dbc18102fe 0x7440dd49b983fa 0x1492255c4ab0966 0x257c27049bb8b52) (w 0xcfc19a495f89d2 0x26fe26d88f0937b 0x12ca492c4011249 0xff24e0c025004e)) (q (w 0x102c3e449c3867e 0x271e0d08778938b 0x253a4e4c0b30a79 0x245c2b8494f90aa) (w 0x245e13087f90332 0xe1e271838709d1 0x1cf639e857f0e89 0x1dae3c0857f0ed5)))) (q (q (q (w 0x9824e5c33d073d 0x2e41b084d10322 0x25d24e6c53b0a72 0x15fc3b849758756) (w 0x271c38849cf8f3a 0xeac4198470938f 0x274606c889a9067 0x15c24e9c0d907d5)) (q (w 0x14e405c89cd0ff2 0x15fc3c849cd8a76 0x2234255476d8eda 0x14424eac1eb000a) (w 0x1aba4ebc63d10ae 0x276639186cb022e 0x1ccc36c81170d75 0x1b4408b86b493b7))) (q (q (w 0x27644ed89750e52 0x1ca42c0878093b7 0x277e22c846c93bb 0x25d43af86af13ae) (w 0x20e44e886d893af 0x12d44ed89dd13ae 0x1c644ba87109073 0x4140ae88390e16)) (q (w 0x12cc110802b0042 0x60c4e081b7043a 0x9dc0a789d503d2 0x1324210865d04ea) (w 0x13cc19684b50ada 0x250424584eb0726 0x10bc48c88fd09d2 0xfc41e284370872)))))))) (q (q (q (q (q (q (q (w 0xecc24789390a06 0x100429d85390172 0x245a2b6c9cd1322 0x13f41f883c50c6a) (w 0x2e44c8856d128a 0x138a1f8c53b0a72 0x229a2b6c4fd09e2 0x1fe42b9483981b2)) (q (w 0x14ec29c80b907e2 0x245e1d5839c87e3 0x1d643c6833d0741 0x25d603880909283) (w 0xcf43b785bb0c3d 0x179e23a85e68b77 0x1e1400680090c21 0x8dc11880088c23))) (q (q (w 0x3400486e48f0b 0x5fc10b49cd8e5a 0x274600680090302 0x224eac6d30019) (w 0x275430049d78da6 0x14c47f49d593ae 0xc7247fc21b042e 0x3c4e649d782ea)) (q (w 0x274600789d0939b 0x1b4e369800f13a9 0x275629d86c30fd9 0x13e24edc501042d) (w 0x13e628f8525071a 0xd1a33ac6750ab9 0x11dc25949e1925a 0x279623b84ac93c7)))) (q (q (q (w 0x1ec610f81e70f61 0x1b024d6c5011359 0x1a5a225c44b089a 0x26c2226c773081e) (w 0x6cc14f46978782 0x27a628184b093cf 0x112c35984590ee9 0x150e2a1875a8897)) (q (w 0x113a3adc40911d1 0xb3418f444f8896 0x6dc10e49eb8b4e 0x6ac4c949ed9382) (w 0x8c014821c93df 0xa644d785a113e3 0x79c2b649f3853a 0xdc4092844293eb))) (q (q (w 0x138c02e84e093ef 0xeac23749f98b3a 0x87402a81ec93f7 0x144625b851083db) (w 0x27f60ba803d020d 0x1ef24ffc3af0669 0x12b2500c36106aa 0x15fc36e4a038992)) (q (w 0x20164028212940b 0x1b72502ca050d9d 0x1fc4d74a078b02 0x282610e829d0532) (w 0x15da505c35d09a9 0x102c34c4a0d857a 0x10243bf4a0f880e 0x1a523bfca0f0d46))))) (q (q (q (q (w 0x1dfc3b38761081e 0x1a4c204874a8ec3 0x283e1b280908eff 0x28461fc83570c81) (w 0x85a509c7d30925 0x2c4131405580aa 0xc7a131c29d0532 0xbec3694a15847a)) (q (w 0x15410e4a1785fa 0x15c41ec894e80ab 0x87227cc57709f2 0x15da4a7c1d703a2) (w 0x168a1fcc3f906ae 0x11042274a198a0e 0x160438e4a1b8892 0x56250fc705143b))) (q (q (w 0x154419a489d913a 0x288603d815a8aa3 0x288e12182490dc1 0x11c2512c0bf021d) (w 0x1ec4194a278756 0xbac0b588029453 0x250c1648a249007 0xcb419984209457)) (q (w 0x204e2318812945b 0x283231ac4fd0c69 0x16a437b4a0d8b4e 0x251e2d389468def) (w 0x1972293c3ad0a4d 0x39c4f3465d801e 0xfe620a83f893cf 0x23ca333c84d0ccd)))) (q (q (q (w 0x5ac4c248f38812 0x28ae0cc8a2a930b 0x23f247cc5a711f1 0x65c4d648fd8a06) (w 0x249e0b68926935b 0x28be3c081610d81 0x14ea4e6c72d1399 0x241a361c6c30aaa)) (q (w 0x1c09349078046 0x11dc4704a31800a 0x1ffc23648e18f7a 0x28d615983189467) (w 0x1da251bc33d0929 0x122c28f4a398b02 0xcf43c84a3b8912 0x9d414d4a3d8ebe))) (q (q (w 0x21e0438522947f 0x2906256892d09a9 0x1e8241fc337107d 0x7aa521c791096e) (w 0x291627184e100ba 0x291e271838709f5 0x344dbc00f136d 0x1e1611882370f0a)) (q (w 0x24006800f0c6d 0x278425946378f0e 0x276e0f389da8f0f 0xc624f0c33d0e45) (w 0x38c14d4a49849e 0x293623185a29497 0x24006800f0309 0x3c0bf4487890e)))))) (q (q (q (q (q (w 0xb3411b8318949f 0x294e1de853894a3 0xc6a52ac3bd11a1 0x14044cc4a5782ea) (w 0x296612483189333 0x264a528c5a714a1 0xd5443b4a5b8366 0x108a43bc3fb07fe)) (q (w 0x8cc10d4a5d86aa 0x94011829c94bf 0xd741ad857694c3 0x299628284e894c7) (w 0x299e523820309c5 0x111a534c2410439 0x39414d4a6b86d2 0x29be0da829894db))) (q (q (w 0x1b5a538c1b10f0d 0xe8c1cf4a738afa 0x28619e80a094eb 0xaac20580cf0b5d) (w 0xadc16084868b5f 0xb062318346856f 0x17602c805d10dd 0x1a6c006800f0d15)) (q (w 0x27b234dc69b0012 0x2400849ed8b42 0x463c1800f001a 0x1e0e15f81a90539) (w 0x29de00780090301 0xae453cc4870d85 0x118c3a64a7b857a 0x3400486ea94fb)))) (q (q (q (w 0x1c2a375c753001e 0x84a3a9c7550342 0x45c3594a7f8f5a 0x24da08fc157023e) (w 0x32434a49378986 0x68443d469581b2 0x3c00486ee90f7 0x32c3924a81801a)) (q (w 0x1c32541c68f0d8e 0x1a3634a868d0196 0x187a34ac7771501 0x3c308470d900e) (w 0x1c6c0d0878e8c23 0x2a0627f84ac8eef 0xef444f88770881 0xd844094a8588c6))) (q (q (w 0x126c508435786ae 0xcd44b6867f1026 0x110444f886f06ae 0x1f3224dc3bd08c6) (w 0xe8244fc9fb00f6 0x2a1e19e8a1180f6 0x24aa544c0d9051d 0x15f43c0492b8b3a)) (q (w 0x20542494a8b8ef6 0x1b4403d874e902b 0x2a3e1158308951b 0x299a548c36d09c9) (w 0x145e2ce84e30a2e 0x272612f89c90535 0xa62533c39309f5 0x13244be4a93857a))))) (q (q (q (q (w 0x1ec427497d8b4e 0x1234244856e952b 0x23c0ea8250952f 0x167c44741d58126) (w 0x1da42c087249533 0x2a7622885e49537 0x231254fc37109d1 0x115454e440d881a)) (q (w 0x6e406f829c918b 0x2a7644983348373 0x2a86256894f1481 0x2a8e15482a50b71) (w 0x26d414c8027135d 0x75c0ec894f00aa 0x1fec0da84b31482 0x1840a341d78b3a))) (q (q (w 0x1fee0f4821a83b3 0xd1a439c59d10e6 0x2a9649684b31382 0x2652504c59d1411) (w 0x26561b8807d00c2 0x28262ce80551411 0x7962ce807d03c9 0x238a553c4590d61)) (q (w 0x1ec0ab48e389aa 0x29840d9821c9553 0x90402a4aab8b3a 0x2abe08e85ac955b) (w 0x280a558c4c30ae1 0x141423b8a03835a 0x1ac608b86b09567 0x6fa548c4ef1521)))) (q (q (q (w 0x1c410e41cd839a 0xbec16288ae956b 0x15341638572915f 0x2ae606a85ac956f) (w 0xebc4a186fb0669 0x4d237dc8ab075a 0x172c0ab40418082 0x172c1708154826b)) (q (w 0x173c16c88829157 0x2aee16e888382aa 0x15e616884cd0af1 0x1f0a464c8c90a45) (w 0xe4419a47c38756 0x2aba42ac52310aa 0x34455c4aaf8236 0x2ae61e6854881a3))) (q (q (w 0xc5a55ec0b904c1 0x1a343664abf82ea 0x21561eb88549583 0x1392561c4770f0d) (w 0x24ea562c1f90406 0x13d6291852509ea 0x13d627a83ad13fd 0x3143e083a70539)) (q (w 0xe9e18487fd0c06 0x23523e0c25d0535 0x27c44d7493b84ba 0x6d44da829900aa) (w 0x27ce02a89f293e3 0x125243ec40110f9 0xebc29249ff833a 0x10742bb44c5898a))))))) (q (q (q (q (q (q (w 0xa62563c2c3098e 0xa72564c27504f6 0x2b2e0ac819d018a 0x147a566c0bf05fd) (w 0x15f43d044f989f2 0xa9c18347978f2e 0x2b463a2871d159f 0x19cc18385990ab9)) (q (w 0x2b4e3e684708b33 0xc1a56ac3370961 0x180c46b846d0262 0x17f42fb85bf0ffe) (w 0x34c08a847495af 0x2b660ac815701ae 0xe00185c70241 0x852090c57b0d79))) (q (q (w 0x1af60ac85c78fc6 0xce420683a91069 0x1dce2bf8772906b 0x55a2c1c5830f31) (w 0xc941f747a98f52 0x87438043218642 0x884038819d041a 0x14341bf84ec841b)) (q (w 0xdfe2cd846f03ee 0x1392276c4011355 0x15ec3ca450d89e6 0x120c1bf47958afa) (w 0xcf4436437f8b36 0x174418288808907 0x15cc2a0837e8b37 0x11b420084050806)))) (q (q (q (w 0x180c31c83210612 0x173c2e586810c5a 0x564190c59f0b9a 0x14d429b83f086ff) (w 0x1a0622c86a68b9b 0x1ec453859b12d1 0xea4456459b81b2 0x85219cc339080a)) (q (w 0x21b60ce8405808e 0x25a2440c24709e9 0x101c23648a780e2 0xda40ef88c695b7) (w 0xcf45438215092e 0x8344b448c78342 0x160e2c1879e95bb 0x15c41eb83610841))) (q (q (w 0x298c5074adf8ae6 0x29cc36e4a0f8b3e 0x1a34067868894e7 0x15ec3504ae187ca) (w 0x2b8e03d81588d43 0x1a843524ae58196 0x29de0068a768d43 0xc2a573c22b0e31)) (q (w 0x168430585d515ba 0x14bc2a0886895bb 0x19ec4e9855d0766 0xa3456e82530c66) (w 0xa9c2038ad7051e 0x1c2c3ae86af01b2 0x12d44a9452f8d96 0x145443e847090d3))))) (q (q (q (q (w 0x181c30488570ffe 0x181e11583ab0612 0x3443ec17f0531 0x18fc4fd49538012) (w 0x2b5e115863f8756 0x1f8256ec3e11091 0x1852574c9fb1002 0x1032575c45708a6)) (q (w 0x55c2f285cb0c72 0x1ec1788131131e 0x1e82098c45308ae 0xb6c10844578ee6) (w 0x29fe53f84948ee7 0x20160d088051395 0x172c19086031205 0x116417c81590afa))) (q (q (w 0x1ce435580d900f6 0xc8638287230d8e 0x2382481c5810ebd 0x231c41b8791098a) (w 0x19dc2f686210f3a 0x88411587990f3e 0x16242c285cf0ba2 0x1ec4b487fd0b02)) (q (w 0x231e2d0859f01b2 0x28744228903140e 0xb642cd43218642 0x574190459b85b6) (w 0x231a576c16f0e02 0x1b4439486b505d6 0x574576874f0e22 0x2bb654d816f0e02)))) (q (q (q (w 0x15744e980a704cd 0x88c11387b50c5a 0x25a43d988390b9e 0x1cdc03d8407054e) (w 0x2b42053c0d90e46 0x16042e587a10c06 0x2114297807b12d2 0x22ac4334267814e)) (q (w 0x1ca403d88391576 0x364133874f1056 0x14be2dc8aea84cf 0x11b415782ad0446) (w 0x180c31c83070612 0x45c41a81570b96 0x209c354807b05d6 0x1c4438587050e36))) (q (q (w 0x99c38986df0e12 0x233436e42679536 0x1b443628407054e 0x5bc13386a70db6) (w 0x2a6c380815d15da 0x1aa62c0874484cf 0x99e13386df8e3e 0x1c26303859715ad)) (q (w 0x235429986350669 0x1ccc26684c30996 0x15cc25a854b0e12 0x167c42987010aee) (w 0x15f4398857b0e6a 0x11c2f381e28e13 0x17042ea821502ae 0x34c1118643033a)))))) (q (q (q (q (q (w 0x2614236829d01ae 0x15f420080f906fe 0x57422c82f90e12 0x1ec39086e30586) (w 0xea457540f98e02 0x1ffc37c87c708da 0x3e439c437f8b7e 0x1194363816f0d56)) (q (w 0x3e61338a9b0e46 0xe9c2dfc07b1205 0x24ec37f45e7908a 0x14942788709899a) (w 0x123c4e583a30a46 0x2382385c5a10b3e 0x1c2c3c88837158e 0x45c0ab85d10c42))) (q (q (w 0x1b043ce879f0f32 0x1ec2c085850b12 0x179c110822b1206 0x5742d0859f02de) (w 0x99c54d87010586 0x277407c8a0701f2 0x1c2e2c0877481f3 0x17a430182e30269)) (q (w 0xd3448f47118612 0x1c4e2da862915d6 0x227238dc5d515b1 0x16e414e8aeb018a) (w 0xbd415082af033a 0xc24185821305e2 0xcf43428a74855f 0x12d425f86390a4a)))) (q (q (q (w 0x16dc2af846d0caa 0x167c17883050262 0xdfc33c88350b42 0x8ac110840700f6) (w 0x190a098c2270446 0x2bac178c46d0e36 0xc1c156898f0b72 0x88c11387330262)) (q (w 0x18242f782af0456 0x20d40b786ab06fe 0x1cac391840700f6 0x57439b86e30e42) (w 0x17b43b941319536 0xb740ab42af8ba2 0x1abc03d82af855e 0x161438942eb85d6))) (q (q (w 0x22dc3e3845301a6 0x1d4435784071212 0x1cc3ae87470dd2 0x1ffc388807700f6) (w 0x180c30485cb0c56 0x1e82175c2eb0612 0x14bc23642f58b02 0x172c1838639055a)) (q (w 0x45c1bf81570c12 0x1bf43af86c1106a 0xdfe20387490f12 0x114e24284810ab1) (w 0x16fc17a858106fd 0xbac1118227108a 0x1c040ae813102de 0x109407c82671536))))) (q (q (q (q (w 0x1b7c42189dd08ca 0x674150829c81f3 0x1c2a098c2130616 0x118c406858b08c6) (w 0x4c207cc0f904cf 0x17442e585ed0c06 0xdfe0b383a685d7 0x119c2bb84b50a29)) (q (w 0x23a1d3c59f0802 0x163c378446780da 0xf6c42444858b2e 0x37c3e8810d020a) (w 0x11c001452f8066 0x34c30185cb02ae 0x17a43fe830901ae 0x164433a45b982ce))) (q (q (w 0x2a1a2f7c3050b2e 0x5dc04f80030092 0x1a1410a815702b2 0x190c31c85c10baa) (w 0x263446285d908da 0x1c4e03d8167131e 0x151615685450de1 0x78c32180470fb5)) (q (w 0x1c4c46285db08da 0x1ec0b3898f131a 0x35c44e47138446 0x59c4c78713118a) (w 0x1ec1bf471380f6 0x160e3ca858286ff 0x1cca38dc4010219 0x18323a3c79d0b02)))) (q (q (q (w 0x3c243800d126e 0x28aa3b9c5a10012 0x119e0c6803308ce 0x250c01e85510ae5) (w 0x1c8a2a8c59f1456 0x8c07647759206 0x250a3cac10d011e 0x8c101810d072a)) (q (w 0x1ece019808f012e 0xe9c2cb851b0f39 0x8c04682210612 0x1f1c2008577021a) (w 0x167c3d983a308de 0x1e721d3c03302ce 0x30423784f50b2e 0xb9404b81510746))) (q (q (w 0x1f8418583070442 0x62c01983a70542 0x1ac0b385a10b3e 0x146e17688c6874f) (w 0x11b416d85970e71 0x88420082110612 0xcc0118097021a 0x1ec0b381d50102)) (q (w 0x7c41141d58e02 0x4ec4a18109021e 0x25dc23c413b80da 0x9842a9853f090e) (w 0xa0c0a845538b3e 0x10042b98553017e 0xec43e384e50666 0x7541d18a6310b6))))))))) (q (q (q (q (q (q (q (q (w 0x48c07c85a10b3e 0x17b421d84390866 0x172c31c86030ba2 0x1c0403d811102ae) (w 0x119409281eb02ce 0x132c2bb41d58eea 0x1ece2cf8943066a 0x154e2cf85530ae5)) (q (w 0x23c12680090101 0x13bc2a98101012e 0x54406087b3072a 0x8c082455385fe) (w 0x2fc233818d0066 0x13342bb44678aa6 0x15444a187730aa7 0x119c1d183ad1396))) (q (q (w 0x10e42cf813b03aa 0x180c31c83a70c42 0x55c2e888570b96 0x10cc21d807b0222) (w 0x59c23281250246 0x3e43808a9b0eea 0x1bfc17689cc8277 0xa8416482d1060e)) (q (w 0x10cc07c83a70276 0x180c2e888570876 0x4440ab85cb0c72 0x59c092812300f6) (w 0x4ee380877508ca 0x1c54396851b0f15 0x25a457341d582ce 0x59c30585d50612)))) (q (q (q (w 0x8c38d87c6874f 0xcc04b808d0746 0xf402b87d688cf 0x43238ac0970126) (w 0xe0c200805f010a 0xe8c53183b10f8e 0x119c076818b0e2a 0x7ec06083a70c86)) (q (w 0x524172820703fe 0x216035859f029a 0x250c01e8a630f29 0xe9e2cf845f1266) (w 0x2140ff80c109e9 0x167c1d3814d0292 0x21603584650b42 0x7fc4998a0f0aed))) (q (q (w 0x212c0a381491286 0x1c00580bd0102 0x1ac232859f010a 0x1f1c1f38158810b) (w 0x172c34287ff073e 0x25c30186090746 0xb940ff80ff060e 0x1ac0b3814d0292)) (q (w 0x22043a343a78542 0xe9c224845d15d2 0x16842cf80850542 0x754232807b02ce) (w 0x2b340a440858e02 0x16f44e643a7829a 0x133c1d5822b0dfe 0x3043d983350e8e))))) (q (q (q (q (w 0xbfc2bb814b096a 0xe9c03685511286 0x2b5a1f3c1670b3e 0x1ecc2bb8747096a) (w 0x112422f845d1286 0xf9e0b3859f07ce 0x1bfc4e6851b0dc1 0x2141f382c905a2)) (q (w 0x59c07c81d50276 0x2a6c3ba84650e02 0x4ee05a87e4810b 0x23520eaca610315) (w 0x214c56384cf0cba 0x52a1f3c59f0586 0xf9c19a80c107ba 0x250c17f85770ae6))) (q (q (w 0x167c16188530aa2 0x1174060814887cf 0x119e05f810488bb 0x37c0d780330012) (w 0x154632e89528a37 0x55c0c580df05d5 0x59c08881250246 0xcc530808c85d7)) (q (w 0x48c175818b0442 0x1e4a175c06b024a 0x2b5c2f6873303c2 0x5340ac84490ba2) (w 0x20402b80c509ca 0x80c0fc81ff14c2 0x25c047810d0442 0x1ecc19a803d14c6)))) (q (q (q (w 0x16844a18577096a 0x167c161885302ce 0x786035870100f6 0x7fc30384f50e8d) (w 0x78422f814d05ca 0x59c2d082eb08ba 0x1ec2cf82c310a6 0x21f20f0c06b0e02)) (q (w 0x49409182e58306 0x1b422f83a685d7 0x78428d82eb07ce 0x11942cf82c310a6) (w 0x21607c80850eea 0x2a6c0b383210e01 0x152c13141e1810a 0x106c2bb857312c6))) (q (q (w 0x214c2d0819509ea 0x1cd2131c59f0586 0x235412e83218af6 0x13e426684c3139a) (w 0xdfc399822104c6 0x1ce435582f90c0e 0x167c42981670b42 0x1c221bfc2c30e02)) (q (w 0x98c3cf84f90df6 0x8842c285810f3a 0xdfc42285e70c0e 0x59c38085a10eea) (w 0x14bc2cf82c310a6 0x3e404281e10586 0x3e62c5870a810b 0x29e0b380a70e09)))))) (q (q (q (q (q (w 0x1e843af859b15a1 0x25a42e585810c06 0x29c50e81670b7e 0x4c2053ca9b0e02) (w 0x182c2e085d512ca 0x16e42cb846d0c86 0x4c603d8167130a 0x78620381670bdd)) (q (w 0x1c4c4c7845905e1 0x1514113807b02ce 0xa1c09881e10afa 0x59c03d8835080e) (w 0x1b8c390872b0e72 0xa7443684748263 0x56406280d701a6 0x7862e085d502ae))) (q (q (w 0x179425a83cd0ab1 0x1f1c1d183a50a4a 0x784321867b08da 0x167c15082ad131e) (w 0x1ec41a84070b42 0x1f1a0f0c22102ce 0x1ed43ff855f10d2 0x78418386050c12)) (q (w 0x1c8c098873683c3 0x1c0417a8131884a 0x1c440b382ae84c7 0x59c380890300f6) (w 0x157455c846c855f 0x173c2e587b50c72 0x19ac2c282dd02ae 0x101c37e87890bae)))) (q (q (q (w 0x59c17382ed060a 0xbc603d82270446 0x1e243a481e10f39 0x59c2d0859f0dfa) (w 0x16041158221080e 0x98c157890305e2 0x21405384650262 0x852042c7011536)) (q (w 0x97452540a78f5a 0x99c0424131856a 0x16842cf8956810b 0x98e014810c83c3) (w 0x29c2157c5eb0521 0x2144ee42f188ee 0xc162d08aa4810b 0x154a1bfc5a11341))) (q (q (w 0x15ca1d3c59f05a2 0x2821f3c2c90a9a 0x28da050c6850c56 0x101c2af44f98342) (w 0x214363451b854e 0x14bc0428a068a5f 0x2841e383e8810b 0x5c28a865f0c56)) (q (w 0xcf420383ab096e 0x138c0fd8a44802f 0x2e43fc452f8b42 0x14ea05cc5390a76) (w 0x174a2a2c539157a 0x81c27145538b3e 0x166e2a685708af7 0x1b7a2dcc5810e3d))))) (q (q (q (q (w 0x14cc2b84085810a 0x16fe0b086ac8b7b 0x29da2e9c8e51181 0x58435541f983f2) (w 0x462c480108baf 0x45c0ab45e7939a 0x1ae403d81610bd7 0x17be39887570dae)) (q (w 0x1acc03d8161023d 0x181e393874d0d9e 0x168452080090375 0x1ab62cf89a28cd7) (w 0x14ea359c24f128d 0x24d2367c2750506 0x1972370c0850b3e 0x121c4ea80b9091a))) (q (q (w 0x11c42be8a2e8df7 0x19e42ea87ff0bde 0x29cc203855f0cf6 0x161c2318a9b0f2e) (w 0x148c28f83a3096a 0x91418e82fd040e 0xa8416582c50df6 0x16842cf86b30dc2)) (q (w 0x147e2c18701010a 0x147a359c5810e61 0x179a28fc08502ea 0xc6c4a381ff0d5a) (w 0x167c457859f059e 0x2241ca46e1810a 0x15f439c40898116 0x17542f7808b8b12)))) (q (q (q (w 0x3142bec3eb0c66 0x10dc2178089020a 0x10041d9894308ca 0x154c2b9853d1536) (w 0xc042a682750502 0x214c2c187010dc2 0xc6c4a381ff09ee 0x147c042859f059e)) (q (w 0xa0616286fa8113 0xc7c17e82cb0df5 0x13de2cf88af063a 0xc6c12482fd0bcd) (w 0x21427b859f115e 0x51c21981508aa7 0x10e4217814c8867 0x30405e8261110e))) (q (q (w 0x1bec18682010866 0x22bc27b85530596 0x80623280850b3e 0x1c5a186ca2f0db9) (w 0x2b52219c7050b12 0x18c404983ed1416 0x2c2fe81bb0102 0x94c3fc828d000e)) (q (w 0x3642be83b30a7a 0x1e5c53984070866 0x1c042d080b908f2 0x11e44ae40b98542) (w 0xd1c04084b10016 0x24c04b801d0376 0xcbc19984d50762 0x168405c87ed07aa))))))) (q (q (q (q (q (q (w 0x221418082051536 0x2e62cf831d063e 0x10cc20380d90af9 0x14f41d9879714e6) (w 0x1c0418082750506 0x6ec140831a8377 0x80435680b90486 0x160c042859f1536)) (q (w 0x161a044c51f0112 0x2140ba808908c6 0x2e632e8a788113 0x1542044c0891515) (w 0x5d449a41bb801e 0xaec140c59f0403 0x1ab445785e687ab 0x5d418f831b03fe))) (q (q (w 0x2a52219c2bb0b3e 0x1d5c36b86b902c2 0x1c8c03d86c689ef 0x154603d86dc8a3f) (w 0x28fc062808b09ed 0x10cc1808ac9033a 0xc6c18f81ff0442 0xaec380859f02ea)) (q (w 0x233a044c0850112 0x2a2a219c2bb0b3e 0xa0404240898112 0x3e607c880c8503) (w 0x14bc523848b14ed 0x1e4227bc5a1090e 0x1e7c40286cf08ee 0x16042c2807b0e3a)))) (q (q (q (w 0x16043ce45539086 0x227a2a9c5530756 0x1ccc06c845902c2 0x1c1435587390d8e) (w 0x2a6c2cf88af0aa6 0x154c35684f68aa7 0x88418d81ff0112 0x214380859f063e)) (q (w 0x22da140c2670502 0xa043ba455382c2 0xa06042817513ba 0x1bfa2bec48b1489) (w 0x1e7a2c1c9cd0b02 0x1ce22c3c5850b02 0x11dc190c5870642 0x7ec2b688510bcf))) (q (q (w 0x28ec18e858309e2 0x16842cf8175049e 0xa0416282cb059e 0xec22b6c0850112) (w 0x24c0468383007a 0x10dc19788868bdf 0x27a41b983b108f6 0x98404b8a0b0706)) (q (w 0x1c012801d004e 0x14bc2f780570102 0x13dc103820510b2 0x16842cf8175063a) (w 0x15b416282cb0112 0x2060428281059e 0x12dc23185bb1535 0x184c1bf83690342))))) (q (q (q (q (w 0x3433584e90c1a 0x122c53b8009001e 0x121c31b8695148a 0x16841218a230dd6) (w 0xb2c162856d0102 0x1c040448281059e 0x5d43564081810a 0xdce22c89fa8503)) (q (w 0xdfe0ef84eb0fbd 0x2021d8c84f1085 0x1aaa1eac08507aa 0x210c0b0856d8b02) (w 0x2a5448145fd861a 0x17f41d8851f1086 0xec606282210e02 0x45c10987e302b5))) (q (q (w 0x1ca436886b500f6 0xa6c06283b10e9e 0x22bc5648275033a 0x20415d859f09ee) (w 0x1c041ea80850112 0x5fa044c1ff0442 0xa6c14c87d101b6 0x167c04488ce8763)) (q (w 0x22604280810576 0x295a1eac6b10e49 0x20415d859f0112 0xdc40c44081810a) (w 0x21414080808113 0x216076810a8103 0x13de34f816d0e85 0x17f60b381650d21)))) (q (q (q (w 0x18de0b3816d0d11 0x19ae0b282430d35 0x1a460b281610d0d 0x1a4434481690d4d) (w 0x2b941d588b28d23 0xeac08b88b48d2b 0x1a7c349868f00f6 0xf5455446ad8d0e)) (q (w 0x1a4c207875c8d63 0x167c0b9897e8d73 0x1b8620787368d9f 0x17042ea8acb0425) (w 0x1b4e36786d28dd7 0x1bee4c381fd1231 0x1c26352840f0f41 0x1a3a385c42501f1))) (q (q (w 0x29f43a546e18dc2 0x1a9457286dc8e23 0xacc36785828e27 0x1d84231844c8e2b) (w 0x118c35886cc889b 0x1da2303c7110c0e 0x1ac62278463154e 0x11b432185d50c0d)) (q (w 0x2b9434746cd8d62 0x175438985810d8e 0x276445047138c86 0x1c4c36587178d26) (w 0x1b3438dc6430baa 0x1cc61058081089a 0x7863cc81e10f39 0x160c0f084590ad9)))))) (q (q (q (q (q (w 0x1cd61d183ab0116 0x1abe35784590ebd 0x1cd6238846d0e6a 0x1c2c22687150e62) (w 0xaf4159820b0102 0x5a436986a68e2b 0x57418e866b0d12 0x2042cf82b30e2a)) (q (w 0x167c4a4831d8416 0x1e7422c86ba8cd7 0x11b435686af0d2a 0x10244a886a08da7) (w 0x2042cf86d30802 0x1a044fd46a18416 0x1c5636e86cb0db2 0x1d8420486a10d35))) (q (q (w 0x82c04083e50da6 0x1c444fd87468d43 0x1a8638a86a10d62 0x1754375807b0e2d) (w 0x88410580811086 0x1a8432185d50c0e 0x19ac52482430e16 0xc7418d831902ba)) (q (w 0xae452c431d8b3e 0x1da218ec59f063a 0x1c42335c6a50812 0x55403d86930196) (w 0x29141ba46a182ae 0x2c05784fb088a 0x3ac56f833307a2 0x131c1fa842108ca)))) (q (q (q (w 0x23e42b8849d1562 0x2b2414d88d50fa2 0x167c0ca82750506 0x1abc23643d18b42) (w 0x255436943f58efe 0x16842cf86cd08e2 0x1a7a369c20b0102 0x27ea1b9c68706e6)) (q (w 0xdcc20487650d62 0x152c09043738cd6 0xeb4237833508b2 0xdcc29189110746) (w 0x167c23183f50cd6 0x3e410580810b42 0x214c369840111f2 0x1a0446441218b3e))) (q (q (w 0x167c09086dd0e2a 0x45c34741218b42 0x1a8438b8ae50d0e 0x190c2ea86071086) (w 0xbf410580810242 0x1c2c18e820703fe 0x167c42983d10376 0x48618e820b0102)) (q (w 0x161c39c84590d55 0xf9407580b30a7a 0x20422686cd08da 0x1cc21b9c70b0416) (w 0xa6c3e883730e16 0xc7417d82750506 0x122c297801086e7 0x82c0dd8487139a))))) (q (q (q (q (w 0x1cc422687348023 0x6ee385820b0102 0x4841b9801105fa 0xbf42c14011863a) (w 0x4415982bd0376 0x59434d4011863a 0x1a4417d8a1705fa 0xc7410580810022)) (q (w 0x9240b989ea8023 0x9240b9831e8243 0xae41b9c59f0377 0x63c0c883010022) (w 0x1e6a008c31d0022 0x11b423786b90756 0x2e605c8610863b 0xc5a008c0110dbd))) (q (q (w 0x1aca1d6c1730486 0x5cc49a43d18116 0x169c4b543f58b52 0x161e2d4890c8a5f) (w 0x17e43ce86f71479 0x5943af807b0d2a 0xc641fa83008c0f 0x1c8c34a873287eb)) (q (w 0x1a562d4892e8c23 0x44204860707a2 0x1604308469b8606 0xc0c00886070d36) (w 0x23ea303c40902ca 0x184622184470a6e 0x1a6e04583d10f31 0x190419a85650a4d)))) (q (q (q (w 0x149e24683f912e6 0x155419383331149 0x197412283190a4e 0x2a6c52983bd091a) (w 0x11e42d488d504ba 0xc72122c6950dee 0x24431c803f07f2 0x20240aa83a30b96)) (q (w 0x18c02989b1018a 0x4e40938a310486 0x111c21f81110892 0x62c07388ec807f) (w 0x1974445803f06e2 0x97c54d83bd109a 0xfe49c88d504ba 0x24543f582971365))) (q (q (w 0x21342ce84771482 0xb44d84063877a 0xc72016c29d07fe 0x44422481550f96) (w 0x4e63088091887e 0x39c09c8371135d 0x18c46a802d018a 0x1296252853e8273)) (q (w 0x12642de45279526 0x283424f88128933 0xa7425483fe893f 0xa5c1fb84ae8953) (w 0x1264529849f0aca 0xa6224cc3bd0a4e 0x244223449f894a 0x5cc1eb84608123)))))))) (q (q (q (q (q (q (q (w 0xcfc2518a9c894b 0x16c45284a51026 0x26bc445809106de 0x126424f825d0cba) (w 0x22e442684a9018a 0x168c2848a9b077a 0x128e18180110416 0xd8c3dd84a5011d)) (q (w 0x15c02883d9114a 0x5fc048881306de 0x14fc29e80c5094e 0x22e414d8a6d0532) (w 0x1461818011077a 0x5640aa807b13b1 0xcfc32189330baa 0x112414b84b1063a))) (q (q (w 0x16c4528a850936 0x60c426809106de 0x15e12f83bd1172 0x129c14bc9910ccd) (w 0x31414e8a9907fe 0xc0c008805100ae 0x1462d383bd0b3a 0x10fa02bc32f11ed)) (q (w 0x14f426d87ed07ba 0x136c21f436393aa 0xd0421189331322 0xffc1fd89b11462) (w 0x24e41b18295150a 0xd8e1de884d0b46 0x54202bc0570fd9 0x108c49983db00d6)))) (q (q (q (w 0xffc4d88a310682 0x121c14a8a99150a 0x213402b85390a7a 0xf74452436f877a) (w 0x128a1edc7ed0666 0x181c12285a3007e 0xc0c00880ef02ca 0x167409c403f8416)) (q (w 0x16c0484139877a 0x31407389af1126 0x2354016849b8cce 0xef409c805108f2) (w 0x91401f8a9b0b4e 0x3bc18180110416 0x1da201fc60702ca 0x15c529413987a2))) (q (q (w 0x1a5423c8139077a 0xaf418180110dee 0xc3c031836e80af 0xaf41598363062a) (w 0x16c478842280c7 0xffc1fd882f067e 0x97c14a88b9150a 0xf6c29c853d08f2)) (q (w 0x2a6c1de884d00c6 0x4401f82bd00ae 0xfe30380ef0606 0x64412585a907e9) (w 0x2a6a02bc2b9031e 0x13b440940638c0e 0xfe40aa83490b96 0x10fc04881110892))))) (q (q (q (q (w 0x39c072808910de 0xef449c802d018a 0x26bc02e8a468273 0x22e423b88db053a) (w 0xef415c818f0362 0x3940448090848b 0x91401680c501ce 0xae409c859d0b4e)) (q (w 0x6ec4ec4089877a 0x17540ac815500f6 0x1104224831d0c86 0x126404889af00b6) (w 0x22e4254849f018a 0xae410585a30a12 0xc0c0088089077a 0xb424d853e8273))) (q (q (w 0x4e42d3805108f2 0x15c03183bd0112 0xc0c008803f0572 0xb607c816501de) (w 0xfe159865d14f5 0x1d1a028c2fd0759 0x216c3f940578756 0x2260b9883c80c7)) (q (w 0x203a09cc2b314f5 0x1c220ddc6e50b02 0x2482122c6e10b02 0xbd439b424b85fa) (w 0x11c41d586ae852b 0x240c28f430f88da 0xb4190431580f6 0x1ec1d58ad2805b)))) (q (q (q (w 0x340048a4e863b 0xfec52e83fe867f 0xb6016884286c7 0x1a3c1b7c5810d49) (w 0x14ba1edc02d075b 0x5fc54943f582ea 0x3432e8009001e 0xfe62d388af05fa)) (q (w 0x2b242b884a10b45 0x5d44a344238a9a 0xfe4211830103fe 0x169c42983db07ea) (w 0x22321fac3030022 0x14cc257802b07ee 0x132414e8a930ae2 0xfd42d381b112fa))) (q (q (w 0x4449c869a87eb 0x4c447143f78606 0x11dc27d800d065a 0x90c55f41318916) (w 0x5fc4fc8131040e 0x16a42ce84771482 0xf6c34d81b90fb2 0xbc2098c3f507ee)) (q (w 0xc0418b42f18b3a 0x38c178869a87eb 0x6e409881b1053a 0x96a098c3f707b6) (w 0x4c419041b181b6 0x1d7c00b87908263 0x1bf43a4879d0f42 0x197200bc58b0b02)))))) (q (q (q (q (q (w 0x235412e84870afa 0x25c031808c84b7 0x924172885f00c2 0x1f6412d81af0076) (w 0x18e02881750b3a 0x22bc18f82490b05 0x1a540ba805100c6 0x18e10583030022)) (q (w 0x222c124893b0601 0xbc62d1831b063e 0x6440c7824907e9 0xdc40ea85ee8637) (w 0xc5c07c820510b2 0x1f6418d825b0486 0x1a5403182f10b3a 0x4c418180110416))) (q (q (w 0x1a6c19083db02ea 0x18e2d482008023 0xb400882bb0759 0xb63fa82108023) (w 0x4c634f84090ec9 0x75634784090e49 0x29541b189bf1321 0x62c01f4201877a)) (q (w 0x299a01fc12b0572 0x118c52a412b8412 0x82e2818986840b 0x2b820f2c23303c9) (w 0x140c37d425b850e 0xc0e17e86ce85e3 0x238218dc4ff0989 0x141c4f843db8a06)))) (q (q (q (w 0xfde2d089f287eb 0x9521fcca3b10a1 0x65c27a417b82f6 0x108e229866c84ab) (w 0x95224cca3b10a9 0x5ac4664255848e 0x127e0fe8a768937 0x8061de82011361)) (q (w 0x1cba008c01113b9 0x32c45b44a193c2 0x1d544e286928947 0x1f22252c7590eba) (w 0x1ca2253c5110f72 0x1aea254c725080e 0x12be34f86d90946 0x138a258c407134d))) (q (q (w 0x14142d144c58a0a 0x1b52276c69b0993 0x1cbc34e86b70946 0x12bc39944f58ec6) (w 0x128c36d44af8eca 0x1d9c35187370d7e 0x1e0420387688947 0x4427687008a13)) (q (w 0x149e17e85f08a23 0xfaa297c2bb1429 0x86a2bec7251506 0x8c418c45bd83ce) (w 0x160439b45ef85fa 0x181e1de843e8be3 0xc7a336c0110e01 0x81c43246958576))))) (q (q (q (q (w 0x7b60f682168d3b 0xc7a254c4a90e6d 0x13ac46546a1846e 0x1ace11e866c8d47) (w 0x9740c181e50b05 0x1f2425746b784be 0x17543da84f50946 0x286c23686430c76)) (q (w 0x272405980af0a82 0x5d42d4876101d6 0x28240d486b70536 0xc5c0ae832102e6) (w 0x144433686b31556 0x86c0f4869a8167 0x2cc53682e500fa 0xc8450481a90d6e))) (q (q (w 0x14442ce86b31556 0x97c53640b38cda 0x5ce03e87fa81d7 0xf0c19388790535) (w 0x5cc17289c904be 0x2aac2ce869b01f2 0x144405983110642 0xfd2059c9dd0cda)) (q (w 0x2ce059866d047a 0x15414981e50271 0xc4c01fc59d007e 0x1a4418784ae8273) (w 0x19e44a685d50ffe 0x1fb42ae83dd0cf6 0x3e41e1853d0a82 0x1d84190813904be)))) (q (q (q (w 0xaec150866d0b52 0x291a09cc5110166 0xfc33641e58302 0xc8428880b30626) (w 0x14f41ec8362807f 0xf044b7825f01ca 0x4e4190803f0623 0x20b201fc0b30576)) (q (w 0xfc14a413981ca 0xc4c336859d14b6 0xfe4ee85110166 0x184c34582b10f6d) (w 0x1b22059c60d0dce 0x1ab2189c5fd0c6e 0x494421830f117a 0x1c0454d876101f2))) (q (q (w 0x32c36e43278222 0xfac2be836f0b02 0x112423686390c56 0xdc422384430766) (w 0x1d8407c8a9b0d36 0x1292193c747064e 0x11b431d87b50e26 0x14f42a084410892)) (q (w 0xc3a1b1c25f0786 0x2cc1b181230e36 0x1c043a380f9064e 0x1d84190803f1536) (w 0xc4c01f85ab09da 0x2114493430f807e 0x112436386890d92 0x21bc21f8091024a))))))) (q (q (q (q (q (q (w 0x2cc1008371018a 0x1a6c52683bd0622 0xc8401f85ab01f2 0xfc1898701061e) (w 0x91401f85ab09da 0x2ce071882e8123 0x8062c8858f0d05 0x1a0a122c3bd1361)) (q (w 0x1cbc25385950b26 0x2a6a100c5810402 0x22c0718017802e 0x14a400b430f8e72) (w 0x1ce418782450116 0x1b7c11585290402 0xc8401f80f90e02 0x59c42140178122))) (q (q (w 0xfc36f80170403 0x1d1c01f85ab09da 0xfec1de80f8802f 0x10042038a9b01c6) (w 0x5e0488321002e 0x110c1d9844911b1 0x162c3764091888e 0x5bc08242458dca)) (q (w 0x16fc364430f817a 0x101c1fd8a9a8623 0x7a454f43278802 0x2ce059868a86c7) (w 0x6240c680ef05ad 0x1a9a059c0b305ca 0x3be188816b02ce 0xc4639d81670d95)))) (q (q (q (w 0xdbe37381670c01 0x2562251c1670e79 0x40c16b44a584be 0xa7c05d81a904fa) (w 0x97c1e080eb12de 0x14140b942d781ca 0x5e00b82948783 0x21ca253c07d1331)) (q (w 0x1b0a288c1e90a2e 0x145e0c2818d0306 0x26b2059c2d70165 0xdc434542d789e2) (w 0x103c193844701c6 0x10042038a9b0272 0xd541ac810a81c7 0x14f41ee86648273))) (q (q (w 0x111c1b8851704be 0x3e4190869b0882 0x28f42c084a086ab 0x18e431583e906b3) (w 0x110c224846d081f 0x145c54d8371080e 0x12861d983c3077a 0xfb41ee87ed0fcd)) (q (w 0x97c1ac862b0a7a 0x2cc28b8a9b0c72 0xd54224837108da 0x1284220844701c6) (w 0x1a6c19080f9007e 0x2d405b853e8167 0xecc224843e81c7 0x18e41f4846d06ab))))) (q (q (q (q (w 0x55c2e785cb0c5a 0x14c02c89828943 0x210a2bec4fd00b6 0x210c2508315862a) (w 0x128654d840706b2 0x118419783d70c81 0x13bc25083bd087e 0x16c02c812509ca)) (q (w 0x2cc08887010a2e 0xc8434d801709fa 0xdf4195405b81f2 0xd3c19283c7076e) (w 0x15641f4846d08e2 0x1ed4316863908a6 0xc540ab85cf0b96 0x1c0421283591086))) (q (q (w 0xc9c4d88a9b0a82 0x2d405780b70a7a 0x2cc088805b0132 0x16e07c83210a52) (w 0x13c43e283a30a41 0xcbc24384d3046a 0xa8413f87ed0352 0xa6c14f83270a82)) (q (w 0x2bc05b80e30a7a 0x13242be8517016a 0xc8434d84fd00b6 0x281200bc0170166) (w 0x80436f405b8946 0x243a00bc03f002e 0x217c22e8093007a 0x904253806100fa)))) (q (q (q (w 0x2ce07283be8127 0x79205bc25b1581 0xdc4072c1850316 0x96e4de881283cb) (w 0xff2095c12b09c9 0x1d3a13fc0270046 0x59c3a043118622 0x168a195c6d70ef6)) (q (w 0xe2c33e434f8a02 0xa3a1c2c385158a 0x19121dbc2a9033e 0x2a5c43f43bf8162) (w 0x594064889e88a7 0xa0445786fe88bb 0xeac3b844a18606 0xb2c35044a38e9a))) (q (q (w 0x134e1a087e8894f 0x1b42290c38b0a39 0x3bc39f86b502be 0x156640c815482bf) (w 0x1b622bec2410635 0x28922c9c6cb0756 0x13da130c2610ff2 0x59c36344f78756)) (q (w 0x18060db89928b7f 0x16fe38f85bf0e51 0x1c62306c5071405 0xe12309c78d0342) (w 0x29c249438589fa 0x18de40c8ae2814f 0x190627e84cd0a39 0x1b122a1c5430eb9)))))) (q (q (q (q (q (w 0xfa205bc68d016e 0x684157447f88fe 0x191603d85f8855f 0xd9a332c81b07dd) (w 0x11e200ec027003a 0x940df402789e2 0x13c61fa8700804b 0x2a3c18382a10442)) (q (w 0x79c0d346798612 0x8cc30082170f0e 0x132c4b041a78a0e 0x19f62d285770ae6) (w 0x53a344c83b122d 0x118c059414f8412 0x826280899c8167 0x1a2e1e380a50c1d))) (q (q (w 0xf3e1e7809d0c1d 0x11c00c81c103e5 0x55c1098211013e 0x9a42ea85c102b2) (w 0x66305830b0612 0x31c078809d02a9 0x5243d2810e808f 0x5240808096813b)) (q (w 0x4061d58626813f 0x29a20a4c43511f5 0x20a41f641c18a02 0x8460da84b283e7) (w 0x56a134c2b50535 0x244db460f8cca 0x79c1044627801a 0x26e410446278c4e)))) (q (q (q (w 0xb2453b4209846a 0x1bcc1ce466585a2 0x1a86224846e8d1b 0xfaa356c1a907ed) (w 0x12b2359c40b0196 0x16845208305129e 0x12b60f38a5e860b 0x1ad62d087850439)) (q (w 0xa0e14182750a79 0x15ee2d081e70af5 0x94235bca0107b5 0x166a128c191032a) (w 0x204210459b858e 0x86c01282168d73 0x7260e4865a804b 0x196e30186731161))) (q (q (w 0x14ac48f857f0a91 0x19bc31483e90792 0xed448e89228a93 0x18ac05083e90652) (w 0x18e42c585890d0a 0x21aa194c33d08e2 0x71c00a81f504de 0x3cc185804701e2)) (q (w 0xc1a0e3c30702b2 0x8f451a41f58f56 0x1cdc153871e84df 0x167c2d3803e876b) (w 0x17f62fe873e807f 0xb601682dd0bd1 0xb6c17187a90611 0x342016c07b005a))))) (q (q (q (q (w 0x8ac01642db80ea 0xe261c183888bd3 0x190a314c0390215 0x1ec11589fb0032) (w 0x42c04181088cdf 0x1aee0ba80968107 0x12622bcc5a50af1 0x8d432e44998f4a)) (q (w 0xcf40b286448d7f 0x1b440b185fc8c8b 0x1df20b1c3130d32 0x8ac3a241318262) (w 0x20ec50845fd8f3a 0x10bc1e2469995c6 0xfda1e2c67f0a72 0x8de11b81a90572))) (q (q (w 0x14ba15cc1750d29 0x14be348815d0b3e 0x10ca134c25d04d1 0x11e44ea44338462) (w 0x86c0da829303ce 0x65c0ca85a10d6a 0x224227467f8462 0x1e4452185ba889f)) (q (w 0x1da43af83690f3a 0x16ee34d858110b2 0x12a4399833d0201 0x16ec39787250e46) (w 0x81c3ea83f900e2 0x167c2f783190a5e 0x118c11882370b42 0xcf40f9846c8b77)))) (q (q (q (w 0x1c8c3478a8302ca 0x1a4639787250d8e 0x125c19084730d85 0x11b431c87a7067a) (w 0x1a5404484f48d2b 0x167c23686430baa 0x149c2974695832a 0x1a6a297c59f02ba)) (q (w 0x1684362c21703ce 0x150c44886b28d93 0x1a542a086cb0d26 0xa8414982bb0cea) (w 0x18ac364819d0b76 0x8c4203846d0c72 0xa5407c84630a5e 0xa4e07c84631472))) (q (q (w 0xaec1fb819d0b75 0x8c414984a90d22 0x1b12149c0f908c6 0x8c42d08293036a) (w 0x111419983748527 0xa7c29e80af0fda 0x118c0d383c304be 0x1fc0c580890896)) (q (w 0x79c1fb80550892 0x167c11885a1042e 0x6540cb81b50d6a 0x12bc41d894080ab) (w 0x17e434f41a79066 0x1f141d58593072e 0xda442c83190542 0xf0c29e8541034e)))))))))) (q (w 0x1ac435780e504be 0x14bc226808900fa 0x167c16b847b00e2 0x11e40f382170366) (w 0x15423182310b42 0x167c15c82950526 0x2b98462 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1825580289944514897476308764278790),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,12953509935),(11,74961887318280646809296993),(12,71946493676246668789299004826024402958),(14,8560262142083443318919),(18,71939572589096243238879400),(19,1085497817761079469),(22,23878683279857277890461727),(31,17248559287),(32,703177749821700552591606407179),(34,6494033124652764741768),(35,708186330525489717430808944659),(40,106115221528733),(42,5030609577408499821808900777975901),(43,131947905556559),(45,119859653124129),(46,1094495120404078731),(49,132504104665241),(50,58337054090517623562469515),(64,14966702233),(65,7969822186296669536399),(66,4381530368342877960578152063369350),(67,77380144857966260683808911),(68,140750441783453),(69,107),(72,4503237210804313755287719671758870),(73,4888625281333112410565649596883083),(78,37887237359087562859652910133361606792),(79,4462667441651053942844626727805068),(80,562165413741641321675455296180960576946210),(83,31435871780638147534438414),(89,8486488680434569994374),(91,117659959230487),(92,9150611980242568675442),(104,117570471175457090184601610),(113,133605830647955),(114,8855509141294314242182),(117,1094492919300546707),(119,105563586043937),(124,218),(128,34155733468823776454246414),(140,10551947455322220896270),(143,86446239585456102966550542),(144,136902151053469),(148,14631010459),(149,8855509141298072600717),(152,1080981568514555993),(154,1860004240370647054),(156,7416487435122425118868),(157,828762947153240211),(164,72544330885527008307798227),(167,71636972226331059042861204),(175,12886179873),(177,12886147105),(185,1071985915743035531),(187,10847144912192706764806),(189,2028404386284037923462673126735878),(191,91819019944070),(192,94018043199622),(193,98416089710726),(194,124804368777350),(195,14905419600110310195234),(196,92918531571846),(197,95117554827398),(198,99515601338502),(205,194621209395299),(210,7261830577983853547571568783458310),(211,2676402519161255359878433399019687144130347022),(215,100616656593031),(216,828762948898070675),(220,1040432681274515591),(221,9799024774),(222,1035923583082487942),(223,1035927981128999046),(224,132502896558222),(225,7302553858654636807934968194465862),(227,239478555724302879372056982676053456799775627191435274),(228,2271889873848535090615370587144226),(229,931039717331005828323848421448),(230,1035927981732978822),(231,77380440005868694613459113),(234,963853889651286074),(235,77682634576291403742503087),(236,6936696433977169445003),(240,8228184700713031303274),(241,10994736881380184383498),(242,72544330885523158808543366),(245,95669055742090),(246,8781704118167319969958),(249,1589819052812451862),(250,19647258430245742634549270),(252,1026919682966642856),(256,6510092321),(258,1094495120471548039),(260,77380144857964061593542798),(261,1094503917571096746),(262,130845172359183),(263,11142297321521979711530),(264,8781690634857772146863),(283,1004408832058056873),(290,119856566452358),(293,8412584596254762442891),(296,1080969475833340078),(298,9445854494553630474413),(300,11289920815357093109778),(301,601708682971479263127449272524),(304,534845109700731785034201186440),(305,65288783413198209518993543),(307,1827031),(308,1094475326912929942),(310,931043344219167655751412547668),(311,9445602263833748349103),(316,8966135553749580955794),(319,999917878961627271),(320,122608499892377),(321,133604757184693),(329,614085664221259599329029267548),(330,2031736),(331,1117026313419038930),(343,31131869222130632009891854),(347,1121521114201645228),(348,337597829353470970432513850160179892199514),(352,1004423126850265222),(362,1116994424628682904),(363,77380403125893545367822509),(365,963141229284181177200663519247),(370,828762946549137542),(373,8080502667232071082118),(375,7084252354570109820987),(376,1094503917571096749),(378,16643981371),(385,122608499925149),(386,614090803558139192279955792038),(390,10469998625),(391,6789108968389319221384),(392,12885540897),(393,105563317608481),(394,385039),(397,1153054011261788336),(398,279803768576604364068803043350),(400,242),(403,8191300207120281772121),(404,1271282688770091462077457424766480533688680471),(405,128655746220065),(412,3579060206902842753046),(415,1026919682631073959),(423,140753663410351),(426,999919527356244051),(427,1094502817254269129),(428,15435751495),(433,8781708649257690849419),(437,12175328519691929477130),(439,7084207325725359611937),(441,1004408832125116573),(445,13245271208861257801798),(447,71635164107590728847581198),(450,9445818462456935719085),(451,1071985919098724522),(452,923349534779752584),(467,9187564038827596390553),(470,1245208),(472,828762948696744074),(474,1116998264596930615),(475,11437526317883373985814),(479,12416606359),(480,129204428857483),(482,9003105606939493245142),(487,16617236399593237087901235419493253126),(488,1917053),(489,68916963058805820916039834),(490,963856087935868955),(493,8966176093294126874824),(495,121508719665298),(499,9445854495651665453209),(504,77380440032896890051510454),(506,1040432681274704047),(508,633900262407333437754310000808),(514,11142045110595588571147),(518,12987052816778052313120),(519,1589897118205272146),(520,1121521666105204940),(527,136354006221005),(529,62476231120297846563851675032787419202),(537,8228117152219601936537),(549,119857237205085),(550,9150589446846235230297),(551,1153041364327702621),(553,77380440032895240448442568),(555,16644784248),(557,2515266406971510306941989988876316),(558,279803768724178321057532600345),(563,55617266144289887205113992),(570,14942159955973048975366),(572,15705358563),(574,3579060201952221806617),(575,31435871780660690543067206),(577,108202661326189092844003375),(578,37783396393906147640672288),(579,124806650757288),(588,77380144857961865657655472),(589,4612122915974116999197),(591,1067478468093370536),(592,9445737374569603473532),(593,1080983763846643793),(594,1094498968963309715),(595,9445602256685983072409),(596,136353803870266),(597,71939609680754869359984774),(598,1071985915675910286),(600,127243907148985244444270679),(607,13282160193960348811304),(608,1508759207657734176),(610,1062978719843737770),(612,140753260757167),(616,1080992019110232232),(617,68916963040788673559994503),(618,1117024664621220008),(630,17181687983),(632,1040432681274703918),(634,86446682568575984750870560),(635,72542633411202530060918817),(636,108202698242195238399959087),(637,131957301805228),(644,117656066662489),(646,8781708637711677890730),(647,4827785482278861670450123736801302),(648,1157554312018518155),(651,1117026308049682566),(653,113643491624268673533354039),(655,3892699151),(656,77380144857966264442396877),(659,9445602256686251507869),(662,1094504467595583658),(663,67404735710982979063652385),(674,1099011914909270196),(676,123323051700608133906350132),(680,68175022907407),(681,10551974491763392094230),(682,136355885252788),(684,16926990787607296603275286),(694,10470006812),(700,9187577559522083152025),(701,8670987650767506497709),(702,1153054011261788335),(705,12081004712),(707,132504104698016),(716,8357145076113027251948350610014240),(717,9445854495652739293365),(726,14351864145614343323654),(727,4464580488031405129753),(728,14315123789751604543522),(729,2312442300355490579888528234397714),(730,15089733908562725388294),(731,14499591230488700059682),(732,12885925952),(734,8781708621766947348622),(735,12885377057),(736,3547439),(737,3350793),(738,3547417),(739,1292558934397468686),(740,3547421),(741,3383583),(742,77380440028388890766655667),(745,7464516064635245297493475303628879),(746,3547423),(747,702614872076328991),(748,3186983),(749,3186987),(750,3252579),(751,77380440028378443594170535),(752,14647165200672710262850),(754,14942313105852063088706),(755,15772475619),(756,34155069282443334821085215),(757,10551803340134145040398),(758,3481903),(759,9445602261634188157085),(760,16644022392),(761,3186995),(762,454634856505781752285016908601761049657410),(763,3383607),(764,26599578080260235488075790),(766,1080969472007086127),(767,3547447),(768,1071983716719779975),(771,8966117539901095993546),(773,3547457),(774,1121523315976298665),(775,26297162157915291007500302),(776,4929219816845970132255740383355034),(777,8855473083357954695207),(778,15052993570294320398402),(779,1121502422705299632),(782,34156139369260888311283782),(784,3481935),(785,3514703),(787,596759038692816997263594553486),(788,65289410679054060817121415),(789,3383639),(790,3449175),(792,3514711),(794,1085496717980950733),(795,195611453197918226425913270294),(799,34155991763780352463994912),(800,77380440019382242878554281),(802,255044967790932804961032200217),(804,2941281),(805,2941263),(806,1616840650576674838),(813,68460434676540739978385475638999121945),(814,1026919683100868776),(817,19647258430258388293386262),(818,9187505471138766872729),(819,1117026313418997970),(821,963853891463290969),(822,12953510062),(823,153824247165833033334017361607349995044895),(824,11806208973589243494429),(826,36574286124867380446691360),(827,3449191),(828,96722588789153246367678496),(830,75264524628593670587252920),(831,5030639287969442679947095793049742),(832,702630267856855070),(833,29319845722916825407553568),(834,3383631),(836,10588940058398791647246),(837,16617236416925606785221221818539524102),(838,24181431311140196295327758),(843,73450730043779953600913542),(844,23879015370789649801011222),(845,234),(846,130304812982428),(848,1585388571379499040),(849,71633024244758429632692294),(852,12885426235),(854,8228076619823022727337),(855,85768417288270),(856,1004388485320908886),(858,68916999835184433292689550),(859,8966176093294126899414),(860,8228225255655572308142),(861,7674714826158548025480),(862,14206428078128464511811598),(863,72846193157825370428661928),(865,1117026313418735794),(879,1572928),(880,1116976276981882938),(882,80273610948666),(887,80273610948704),(888,36574286084320138514333728),(890,23879015370781403396653070),(892,8296213655892576140887563882962958),(895,98967590600828),(896,1425454),(897,6789122479188201341063),(901,91),(902,2744631),(903,8486484158686758821927),(931,1966192),(937,1035927975088218151),(941,29319845718421472788291606),(944,136353804386393),(949,1785952),(950,15436824678),(951,100949475365906288218857546),(954,78),(955,9150620988537844391975),(959,963853889651286094),(961,824254950418882710),(963,8781690634858845749382),(977,12322934001327489499206),(978,125359158403281),(979,3383655),(983,1117019159009239136),(984,8781438404139433443466),(986,3449209),(990,1094503917638443206),(991,1026940026482163865),(992,1094475876803190934),(993,299615645461932311582263738393),(994,36574286124865180886564896),(995,12986944725439260139551),(996,13872496542763753201752),(998,1589788262728384526),(999,1026940026280878283),(1001,3481959),(1002,1071960626908471438),(1004,1094475876802961555),(1006,828762948495417479),(1015,999917328803635350),(1016,3023207),(1019,10551974489564368805902),(1020,101717040849042),(1023,3514721),(1024,2892097),(1025,29319845686888028321480733),(1027,3449143),(1028,29319845686869884500394006),(1029,707150362641645626),(1031,80273610948732),(1032,9445602261634523594908),(1033,1094495120471548102),(1034,1400676665629884454),(1035,2810167),(1038,26599578080260235488083990),(1039,2547999),(1040,1292563332980850710),(1042,1040432131183337622),(1044,2892119),(1048,1292581477406097430),(1055,1044962119425318983),(1056,1024030),(1057,30),(1058,85766269542459),(1059,13208413754460270542886),(1061,66196252509633430609363084),(1062,16309330130),(1067,3481969),(1068,1071985917487980717),(1070,999919524134936651),(1072,1116998273120780461),(1073,65289669010057027776749704),(1079,1094495120404332698),(1080,1071985919098314891),(1082,999917328870465671),(1083,68916963067816319242567830),(1085,31435871654542306642878486),(1089,151046518514938761147261861910),(1090,1153027619627073696),(1092,1153058410180575337),(1095,8966117539351138853014),(1097,8966135555399117086874),(1098,12986944727638752886809),(1099,1153058410180837545),(1100,999917328870744214),(1101,26599578134303431016529942),(1103,279803768724178316658479456278),(1104,10551929440923711389721),(1105,1099011915513651410),(1107,10552181672741024563231),(1108,11806479192865420607517),(1109,15237276345301798739990),(1110,29319698144468883111936022),(1111,1153027619626918041),(1113,1292586425275514912),(1114,29319698112917294823981070),(1117,29319698112943136233275424),(1119,29319698112917294823981078),(1120,13577312604388730871887),(1121,26599578080272879938953242),(1122,122408351372412926619615298),(1127,1153027619828400281),(1128,999917878962176135),(1129,70424098443158198967468102),(1131,10551929453568162258970),(1134,1121529913046130869),(1135,119989577382464785461379138),(1139,1121529911972389045),(1140,29319845722928921377816598),(1141,8670969634721743126733),(1143,36574286156395326617550880),(1145,3579060207452397232153),(1146,101167352135719),(1149,8855509141299683631306),(1150,8966198612941531087050),(1151,8781442908838840983698),(1152,47691247242401429464263490322118737945),(1154,999920078252826699),(1155,999917328870269063),(1157,8966203116541158547657),(1161,1085498366040219753),(1162,74962366992199753001500882),(1163,12322934001327489499150),(1164,1094504467595583690),(1165,1504253408134668358),(1168,68915893012521213693763723),(1169,827043686533867342118183862342),(1170,999917324843294791),(1171,4464548965583463874585),(1172,8966104026352293486731),(1173,9482666909658936434823),(1174,1071983720075436198),(1176,63475173277808086433841299),(1177,1026942225773822109),(1182,95669055742107),(1183,71939757254711308669272219),(1184,100954161410866409458188302),(1185,1121521666105114777),(1186,136905372819678),(1187,1121502421899804825),(1189,11806479192865622130720),(1190,8966117539901095518355),(1191,1071984816164249742),(1197,9445818464106941382825),(1198,1094498968359321746),(1199,8781708649256549990538),(1203,123616834470152191827386402),(1204,10551929453568162258958),(1206,1026942225639629000),(1208,1121529913046376658),(1210,936845488912662543),(1212,77380144857964064680837325),(1213,5192893617573409765085860138189000),(1216,116009685147786),(1220,123615100291544634567647238),(1221,11806479223652350337056),(1222,117269494144196338226946082),(1223,122105197422654854925770786),(1226,8670956099179688181899),(1227,1967611635298214628990811881299983),(1229,1094503917571219669),(1231,999920078253801619),(1234,8117414157133615882380),(1236,73450914551760238665187532),(1237,1855536378965327904),(1239,98416425255046),(1240,8486502191235264069766),(1241,1094498968963571890),(1242,1040432681274695830),(1245,8892402627796627103920),(1248,1071983720074961031),(1249,8523395679932774949014),(1251,1035927976296177703),(1252,1099011912090706067),(1253,12322888959833724805134),(1255,16107913328),(1256,71939498793112749145948328),(1257,12617969311018801094687),(1258,1117026313418776754),(1259,1153027620096835737),(1261,8892389086209204658342),(1262,96),(1263,12987070831177165439005),(1265,8966189605742276296870),(1266,8966189605742343676070),(1267,968374537145409671),(1270,8523413698176957669511),(1271,1071953480082858119),(1274,1085496717980590253),(1275,8670969634721742692491),(1277,12987016787981905813536),(1278,7969898769480768733332),(1279,1612380482799722566),(1280,1094503917571219657),(1289,1914087023150120998),(1292,140752992321711),(1295,1490998),(1296,10551893420373029634070),(1299,12987016787981637378080),(1300,279803768576604378913216659487),(1302,119311374590104),(1303,85770228736031),(1304,10470252679),(1305,1932097572630626336),(1309,1153054011731779760),(1310,126452159406151),(1313,1117019159747502185),(1318,140753462059223),(1320,1121502422705234089),(1321,1099011914909573335),(1330,1058470170803429546),(1333,999919527893614667),(1335,1040432681274720431),(1343,31435871654537908059422734),(1344,1085495069049110694),(1345,117657945194519),(1346,8966144560948835467414),(1347,100949106358957323512569887),(1348,11437373169657520111647),(1350,6442835983),(1352,8892402629446632841386),(1354,23878056036510077672480790),(1355,140754200338648),(1357,1753174),(1360,614090803816416128956676489358),(1361,123617129618052973334986786),(1365,9482455216835272237191),(1366,1085498363825406091),(1367,117570471193471488694116358),(1369,9187573052624927580329),(1370,1071953480082833423),(1371,9445854495651665551541),(1377,73451025250240728497700998),(1378,1071985917487882413),(1379,9445854489053589069977),(1380,103916131229862),(1383,11806461178467179749408),(1389,12987052816778924843040),(1390,134702188167317),(1391,77380440032884794013974680),(1393,10551893420373096783894),(1394,86441406191725022686732313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2277850,get4 s2277850 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2277850 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc2748369034d 0x1abc23182b9080e 0x14bc149844b0d62 0x22403882950e16) (w 0x79c10b81b505ae 0x27742cf82310b42 0x168434d81e70436 0x167c04341a78462)) (q (w 0x2502043c2070b42 0xae635886af122e 0x11bc09883ab0efd 0xda40ba82b908da) (w 0x3e434d846310b2 0x18e42e88621010e 0x167c18f85ef0b96 0x1f5403882bd0a5e))) (q (q (w 0x185c0fd8217036a 0x21e0d382310b42 0x1ce436085eb0db9 0x118c0ba8a828263) (w 0x1b1c08c81590e4e 0x4c4118831f0b02 0x17bc2d087d500e2 0x5d434341198b3e)) (q (w 0x47c23183d50196 0x1aac353815702b2 0x1c4118831f0232 0x167c2f785a10faa) (w 0xaf430b852f0233 0xc6208fc0870462 0x14bc118859f0232 0x69e2cf844e8233)))) (q (q (q (w 0x116434085f90d0d 0x13d409886af067a 0x69c23180890d62 0xaec226852f0b3e) (w 0x21c14980550232 0xc8202ac11f0e16 0x46402a80710cfe 0x1c8a02ac087023e)) (q (w 0x1544ee408793f6 0xa6c13a826e80ab 0x1e42044c2b30b3e 0x260208cc72f0b02) (w 0xc8434d828302e6 0x8f418c8ac90b42 0x22615980890b3e 0x22402a82370b05))) (q (q (w 0x27043d840558cda 0x6d42838787000a 0x102406783ec8113 0x5ce05a8180823f) (w 0x69e16189430c51 0x14920fdc4070f91 0x1ec00c42378a02 0x8de266823684df)) (q (w 0xc5a13ac48b093d 0xd8a149c2490596 0x118c30342b38a0a 0xaee2d38ab68573) (w 0xf1215ec50313c9 0x5d4149431984ce 0x6c615a81b08527 0xd3a059c0070165))))) (q (q (q (q (w 0x141c30043338b52 0xd8e2d28640869f 0x2a421bac5a70b35 0x169412a439789fa) (w 0xf1619684d284ab 0x7221eaca3b0931 0x13f431341c98902 0xc96192868a87ef)) (q (w 0x19ba049c16f0125 0x155c00b443382ce 0xf1619883c4802f 0x24a0d3c0df034d) (w 0x101c33a4093824a 0x113609b80c28897 0x2b6a227c68902b1 0x88455a44599002))) (q (q (w 0x4de09b810a88f7 0x1c02240c2ab0ce9 0x122e038807b0b7a 0x44380805509d9) (w 0xd642484011807e 0x102445d403f8f4e 0x4a4026815080ab 0x5c4293404d825a)) (q (w 0x126611c89748253 0x8262d0859f0411 0x15521dac3b50e09 0xa9c4a543d987b2) (w 0x12be11983c0893f 0x134e11c85a113dd 0x1d62187c0dd061d 0x1f0a276c6d900f6)))) (q (q (q (w 0xbe439c44f58556 0x52a17cc8450d56 0x8ec35f404d809a 0x150e19e83e88a5f) (w 0x9d6270827509d1 0x164e1cf864b108d 0xad40d887dd05c9 0x166e067875a8363)) (q (w 0x160a2ddc483143d 0x169412a83af12b6 0x1a6c27e84cb065e 0x16f64a2869a84ab) (w 0x1e941eb897908c1 0x6642a6856f1266 0x25b456245eb8b4a 0xf540e98583032e))) (q (q (w 0x13f42f585a50ae2 0xf5619080f90d36 0x12341eb87a512f5 0x1a6c27e85a507aa) (w 0x11841c8852087ab 0x2a5c2b789330a96 0x3e42d2832107aa 0x160a1eac69b09fa)) (q (w 0x152c2a68335070a 0x122434d85a50642 0x11fa1c2c3d5099a 0x11aa1eac11906b2) (w 0x21da23fc46d09ee 0x52429c4489877a 0x31408680b68293 0x50408580b689ef)))))) (q (q (q (q (q (w 0xfbc062829b09ee 0x7520a0c3b30a6e 0x11b40b786a50b02 0x13de54d815d112a) (w 0x47c44a816d0e0d 0x43c05582608a43 0x1842130c521075a 0x43409f80df03ca)) (q (w 0x11fc39d413f821e 0x22540b6840903cb 0x9844e4813f075a 0x18c40a0853d09ee) (w 0x124401f864f0c72 0x2774230814908e6 0x11242b9859d0b4e 0x12d4197832d0b7a))) (q (q (w 0xd6408c836506c2 0xc841ab8a9b0d36 0x79209fc4c701f2 0x102444a816d00a2) (w 0x52606588428283 0x5b631c862b07da 0x112420484610282 0xd64197832d0b7a)) (q (w 0x131c07c83571536 0xc8409f854d0b06 0x5064ee83ad099e 0x7e40c5837109cd) (w 0x43404b80df0406 0x11cc252816f00d6 0xc420f2c3310922 0x5641f684691396)))) (q (q (q (w 0x1ffc27b810d018a 0x193c2ea86230c62 0x210c18a81e50ca2 0x160c54d869b01f2) (w 0x1c0423089dd0022 0xcbc19684490992 0x133c1b28361096a 0x1a6c1ae83590232)) (q (w 0x131c07c83571536 0x4fc2b083210a9a 0x1cac2d941418282 0x5e417180a504ca) (w 0x8540ad829107de 0x17042ea85ff0c62 0x29fc328864f038a 0x68418a887b092a))) (q (q (w 0x1caa052c84301b2 0x1c020bcc7890b02 0x287c05281c58992 0x15842c181ef0282) (w 0x2a6c1ac813f0a9a 0x131c26783570232 0x3e41908529096a 0x124408c40a58d36)) (q (w 0x4fe34d847308ee 0xd6454d84151025 0x3e419083370f7a 0xdc449441418d36) (w 0x87c0e6821a83cb 0x167403883150e02 0x18e4100846e839b 0x80e1d5839f0d0a))))) (q (q (q (q (w 0x86e4ee879d0e8a 0x160439982030e3d 0x144a101c9dd0436 0x125c10683090b2a) (w 0x1e8c1b488fb08e6 0x182c34287a710ae 0x27ec32186390c7a 0x1ccc38f83ab0402)) (q (w 0x86e34d84490e72 0xc2c421828902a9 0x125c223820d0222 0xda447d84730a62) (w 0x175434287a70f46 0x27ec32186390c16 0x16043ce87450402 0x1a6c07c84490436))) (q (q (w 0x47c414889484c3 0x2ac09c83ad0626 0x10d4072853f135e 0x23f41a18a9b06e2) (w 0x4643de825b08ee 0x169c4ee820304c2 0xc842bb85750b3a 0x1a6c07c85bd0892)) (q (w 0x504198832f065a 0x166a09cc775014a 0xeb44ee8a9b00ae 0x112409c841d082a) (w 0x1dd405281410b7a 0xeb40b68a9a8273 0x100420e841508fe 0x23d424b416d8022)))) (q (q (q (w 0xda447d84730a66 0x18e434287a70f46 0x1d141d5820108de 0xc8410d85810f3a) (w 0x4434d85bd0892 0x12941b882e484b7 0x46423b88fd1256 0x15d42ce820304b6)) (q (w 0xc844ee816d0aee 0x1a6c07c85bd0892 0x1dd40528141065a 0x29609c8a1f0022) (w 0x21d424b83591535 0xfa209cc119033a 0x200a0b6c46b1052 0x4c2101c7450bfa))) (q (q (w 0x15444fd86430baa 0x84a12dc31f02ba 0x98632185c10aa2 0x57420082bb1021) (w 0x88413089fb08d6 0x4450f81a104b6 0x140c38081190406 0x1a6c190859d0a0a)) (q (w 0x160436087470756 0x16b413585b08407 0x1d403c81330136 0x210c098811702aa) (w 0x1b0437e874902f2 0x17542e483070b02 0x8bc11686430c16 0x5ac17c880313f6))))))) (q (q (q (q (q (q (w 0x80c2d185a70e8a 0x16043c589330d82 0xeac05280f90892 0x1dd44ee85bd0e8e) (w 0x12ec114863e8137 0x4445428a9a8263 0x227c0ab8969018a 0x13243808a1f0a3e)) (q (w 0x1a6c07c83210022 0x27ec32185d50e5a 0x4ce421877513ba 0x34423a807902b1) (w 0x55a089c1150226 0x16c4089880905b6 0x712089c2a3030e 0x1a6c099871f0866))) (q (q (w 0x277439086e302f2 0x22b208ac8430eea 0x2a6c0ea8a8306b2 0xfd407280eb0fb2) (w 0xf040898a1f1556 0x884117822d0e02 0xbe41848433060e 0x4542ce85a70e3e)) (q (w 0x190c30585d51086 0x5e434d832113f6 0x1dd44ee87470756 0x3ae35587210dc6) (w 0x1aac07581611085 0x277404d872d1266 0x29407c85bd0892 0x1ffc4fd875e8137)))) (q (q (q (w 0x5ac17c83070c12 0x228c22985a70e8a 0x11841dd83d707ba 0x1d1c34d84490642) (w 0x277449986c10b7a 0x1e2c07c809b0542 0x5ec020821481d7 0x33416f82e105b2)) (q (w 0x4c40f7828f0516 0x1c041d686ff0342 0xb1c16782cd143e 0x1d1400885a70992) (w 0x17042e485ff0ce2 0x1a6c4fd86430c16 0xa842c0874902f2 0x33616783ac8083))) (q (q (w 0x1040b581690e8a 0xe4448c81190eea 0x277404d80eb06da 0x112419089330d82) (w 0x16f43a3869b01f2 0x210a020c5810f16 0x44e1d680eb82ca 0x8043a24131859e)) (q (w 0x4c64ee813102d3 0x31c0b5c2c30759 0x1e40688475143e 0x210c0ab880900ea) (w 0xba411781870b62 0xc1c18582dd05ce 0x160437e874902f2 0x175430583ab0542))))) (q (q (q (q (w 0x210a063c9fb0c86 0x287c38083ad08ba 0x442d384c9059e 0x1a6c09880c70e8a) (w 0x11244ee85810e8e 0x1dd402080a50b7a 0xd644098a9a8083 0x1c7a052c0f9066e)) (q (w 0x190c2d3860b1152 0x594066871e818f 0x169c09940cd82ce 0x3464ee8843019a) (w 0x2a6c54187cd1129 0x202c535844e8263 0xef421288d10eea 0x31420a832101f2))) (q (q (w 0xc8409883bd10ee 0x3342de87470892 0x117c4ee809b1086 0x3e4020872d1266) (w 0xc4044131875a 0xeac03a80790132 0x23443ba86e5018a 0x10541de81e510ee)) (q (w 0x109434d84490642 0x1c8437185bd0e8e 0x277404d8843019a 0x1cb4499845f025e) (w 0x71a099c0f90082 0x17542e288a10086 0x75444a86430c16 0x4c40998a9b1506)))) (q (q (q (w 0x1c843718179075a 0x277442180cd0542 0x1d1c04d80d10e3e 0x4c602084490b7a) (w 0xbcc11780a30b65 0x17fc183830b051a 0x190c2ea81550c16 0x4cc54d80d9010e)) (q (w 0x1b8c0bc83210a52 0x210c06682a10e72 0x1d1c068871f13ba 0x287c02084490b7a) (w 0xb442c181ef0586 0x34604d81310592 0x56454d80c50911 0x18e4043413392d2))) (q (q (w 0x287c06881330b96 0xc8422f81310586 0x16f43a380f90892 0x26c42180cd0e5a) (w 0x452068c04113ba 0x3443558087018e 0x26c1508843019a 0x16f43a3844913ba)) (q (w 0xa020c0410e72 0xe7406980d70092 0x1754342815702b2 0x12623786430c72) (w 0x132c12a854d0add 0xaec2c140878642 0x26e19083030242 0x1c7c10d81670091)))))) (q (q (q (q (q (w 0xeac08c80a50136 0x167c043873311fa 0x4bc218869b0b42 0x2774196832f08c2) (w 0x3e421287751086 0x99c54d86e30e42 0x12622483210082 0x59404dc1f31129)) (q (w 0x28041d68a8306b2 0x11240248401083a 0x1a6c19082671536 0x12602089dd1086) (w 0x31406c829d143d 0x199424b83ed033a 0x79c239811906b2 0x1e9c27284e11232))) (q (q (w 0xcd431c83910c56 0xf5c21086b908da 0x2a6c2d084490802 0x10c434d832104ce) (w 0x12449986ab02c2 0x3e442189dd0e5a 0x14cc13a40c78082 0xa6c3c1857301a3)) (q (w 0x287c04082c311ce 0x167c06280d91506 0xc841338a9b0b42 0x27ea08ac8430d36) (w 0x1ccc47d813f0c92 0x15cc2bb8385096a 0x16842cf84490642 0x5843ba84310d36)))) (q (q (q (w 0x1cb402489330d56 0x10407c884313ba 0x2b140124121818e 0xb0c164858303ce) (w 0x1a6c2d0808105a2 0xeb40ea809a825f 0x11dc13a409b9536 0x26c16882c9025e)) (q (w 0x99c2d084490242 0x1aac0b0869b0642 0x277439680491266 0x10c406381151086) (w 0x26e02080f9085e 0xf6c23b84c311f5 0x10c4024809b06b2 0x2a6c2d080f90d36))) (q (q (w 0x126190804104ce 0x1e7204dc3ab0e65 0x23cc13983ab04aa 0x167c1d68adf0842) (w 0x210c3ba80490b02 0x228c1ac853d13ba 0x99c54d842f0d36 0xf5c02080f90642)) (q (w 0xc3401f89aa818f 0x250c2b8845f096a 0x112420080c7025e 0x1e2c1338a9b0b3e) (w 0x277421880490b02 0x228c08c831908e6 0x3e4217869b0642 0x5944d540c78082))))) (q (q (q (q (w 0x12d41d6866b007e 0x31c2b9856f025e 0xc6445184730232 0x99c54d859f0892) (w 0x1a6c02485810642 0x27744218431085e 0x1ef2063c04101f2 0xcdc1ac8933098e)) (q (w 0x18ac2a983ed0d82 0x11b432186390baa 0xeb433580cb02ca 0xc841338a9b0892) (w 0x1242c0878b0d36 0x10407c89dd1086 0x11dc0e78274822b 0x31c26583848243))) (q (q (w 0x11ac46f86188263 0xdec31c86231246 0x11cc09f803f0c9e 0x4c43a388fb0756) (w 0xd640978577096a 0x167c22481210232 0x16241338a9b0b42 0x1d240bc869b0b16)) (q (w 0x1dd421880490b02 0x153402080f913ba 0xfe08a8321018e 0x45c1d583291011) (w 0x1b0418687470232 0x159422f838507b6 0xfc4a1841d0802 0x210c4ee80c7022a)))) (q (q (q (w 0x1d2437e878b0eea 0x1242c080f90d36 0x112402082671536 0x15c201fc3210a52) (w 0xa6c3c1836901a2 0x287c3d182c311ce 0xecc06280d90d0a 0x11ac0b688e90c72)) (q (w 0x2042d0859f0d36 0x1dd41d588f3075a 0x277419082671536 0x1e0c06840419086) (w 0x31406c8a1f0536 0x99c54d85a10d36 0xc842a680811086 0x1ad422887448093))) (q (q (w 0x125c25c819d0bea 0x18642ee819b0922 0x1e8c49180710646 0x18bc31087d31396) (w 0x12445683ed02ce 0x159c4a1837706da 0x1a6c294848d0a9a 0x100421281790116)) (q (w 0xeac47983ad0102 0xc841338a9b0eea 0x12607c884313ba 0xdb421b884d1285) (w 0x1040248571025e 0x27741d588f3075a 0x2a6c3ba83591086 0x3e4190859f04ce)))))))) (q (q (q (q (q (q (q (w 0x10608c84010d36 0x6640c981970b05 0x3340b386a88093 0xb0c50f80d91136) (w 0x14418640c7859e 0x14435540cd8e8a 0x59c06685810e3e 0x11c2066c9dd02c2)) (q (w 0x1a409340d1881e 0x3441d1839500de 0xbc44ee80c7019a 0xecc4cf84f30642) (w 0xfc2218111087e 0x210c07c869b06da 0x250c20c8a9b0802 0x79c28640698092))) (q (q (w 0x106403485a10d72 0x250c1b6841b083a 0x1a607c869b0092 0x287c52880ef1185) (w 0x444091813b0602 0xb4401f83c3088a 0xc8455983591086 0x1be07c85830d36)) (q (w 0x1d1c02083ab11a5 0x11cc272839709d6 0x1bc0c482b303d2 0x2acc08c835909a6) (w 0xc842d086b90eea 0x2a6c20d841d0802 0x250c1b689dd0832 0x160c07c869b0092)))) (q (q (q (w 0xeac068404180d2 0xe5c528874701de 0x27dc0f483010eea 0xfc21f83b31536) (w 0xc8455980f906da 0x772037c5830d36 0x66c1ea84b50472 0x188449186190bba)) (q (w 0x1dd41ac85430c5e 0x46407c84250116 0xddc29480370356 0xdb421f83b305a2) (w 0xc8455980f9007e 0x8ec11b40c78d36 0xeac3a385a5019b 0x62406383a30eea))) (q (q (w 0x160c4ee8a9b00de 0x3e434d836d133e 0x13bc1b1406f807e 0x188418a89ca818f) (w 0x1dd42a183ab0c5e 0x7ac068c20b0232 0x1a6c1b68a9b000a 0x342077c70101f2)) (q (w 0x1d1c077818900b2 0x267c54d8321018e 0xdb421f83b30886 0x1c0407c803f0d36) (w 0x34644483d4818f 0x139c2ce84730a62 0x1a6c48c83b309ca 0x31c1c6893d0642))))) (q (q (q (q (w 0x10421f844300de 0xfc034858305a2 0x277420c8a9b0802 0x1a6c024894306da) (w 0x193409f404181f2 0xfc406c847706b2 0x1a634d8321143e 0xecc239847707a9)) (q (w 0x12d403488e711ba 0x1a6c2cf85711086 0x18d2034c3210a9a 0x3e425a84d1027e) (w 0x11440b4406f8d36 0x66c1ea84b90bea 0x248c19186190bba 0xeac3b78a2702da))) (q (q (w 0x15c41ba85a50e8e 0x18843e9863900de 0xd642a1862f0c56 0x5e404585290232) (w 0x15340c88377084a 0x1a421f83b30642 0x3e401f869b06da 0x15a42e640c78eea)) (q (w 0x11dc1ed853b11ba 0x15344ee841d018e 0xb24034843f0642 0x100420c8a9b0082) (w 0x1a6c024894306da 0xfc2020c0f9007e 0x28b2034c54d11ba 0x1962063c04107ca)))) (q (q (q (w 0xce401881c30b86 0xa841898a2701e6 0x67c0d1857106ea 0x18e409f8497096a) (w 0x18bc31585c50fa6 0x155c067811f0c66 0x15341d6840102f2 0x26a41ac81190eea)) (q (w 0x31c4ee804107ca 0x1a6c03484730092 0xecc06840318642 0xc450f88e7056e) (w 0x1534200806908e6 0x1a6c0ca80c71352 0xc61f280490642 0x31406787c1143d))) (q (q (w 0x1d1c18983ab115a 0xc42d285a70ad6 0x31c4d4835913ba 0x12434d83210eea) (w 0xf9402083ad0802 0x1dbc48285428063 0x31c35b8118818f 0x289c31c86850c56)) (q (w 0x3e401f83210eea 0x167c1f284010d36 0xc4c2d287470ad2 0x31e02085a713ba) (w 0x33e088847d1085 0x1c43a3836307ed 0x23cc2fc83a30756 0x111426c884302ca)))))) (q (q (q (q (q (w 0xc41d68401019e 0xeec4b889dd0eea 0xf94210899b06b2 0x3e434d80490082) (w 0x210a068c321007e 0x34438080ef8c8a 0x2774210899b0232 0xf943ba83ad0802)) (q (w 0x346190869b0082 0x1dd41d6840101dd 0x280408c804113ba 0x3be190869b01a2) (w 0xeac08ac8f31085 0x27743ba83ad0263 0x34402083610282 0x149411a85828083))) (q (q (w 0x14140208747019a 0xd841ad80ef0e02 0x1a6c01880c701a2 0xae41b684108063) (w 0xfc19080311536 0xc6024869b01f2 0x26bc05781850a7d 0x23441b883fb0882)) (q (w 0x10613382b9077a 0x87c14c85bb0e01 0x187c33b85a30ac6 0x2a6c1b383a30736) (w 0x137c23983690082 0xac0118031014a 0xdc40c28029003e 0x152c024836d066a)))) (q (q (q (w 0xc8423b81190a7a 0x1a6c3ba803f09b6 0x188c3b7401f81f2 0x12d409f864f13ba) (w 0x9543a3801f0047 0x1dd41b480411536 0x11dc0528119007e 0x152c19a854d0062)) (q (w 0x1a6c1b683210a7a 0x2a6a00fc04901f2 0xda401f80410046 0x11dc05281190eea) (w 0x3e434d83210062 0xb4411985828047 0x47c38083ad0432 0xc40208a9b0342))) (q (q (w 0xc8401f80f90d36 0x4541d6402993ba 0x125c0148a1f0586 0x187c31686770272) (w 0x744ee83ab0ede 0x1dd41b480411536 0x15340528119007e 0x1a6c1b6854b066a)) (q (w 0xc842bb804901f2 0x5ac50f401d8062 0x210c0ad80d90196 0x19dc09c802f00e2) (w 0xe6c312861f0baa 0x741d1835f06a6 0xda40208a9b0aee 0xfc22081110eea))))) (q (q (q (q (w 0x152c19a8031014a 0x3e434d836d0642 0x1134086401d8092 0xeb4314802f8072) (w 0x1dbc30f862d023e 0x158c14d89dd143e 0x10454d8023003a 0xfc220877506d2)) (q (w 0x61426f84db08e6 0x11dc052811906e2 0x152c19a854d0062 0x1a6c1b683210a7a) (w 0x7600f804901f2 0x7400fc2550e8d 0x14f42a5854d066a 0x3e434d836d0092))) (q (q (w 0xc4c02a401d8642 0xb0c1d58023875a 0x169c3fc874713ba 0x2a6c2b785750b4a) (w 0xc8401f80310082 0x3e434d877506d2 0x1d1c3d189dc8073 0x1563ba83690b4a)) (q (w 0x4fc32786230b46 0x742998039096a 0xc8423b84db014a 0x15a00ec69b0062) (w 0xe6c4ee8057810e 0x21e3ba83690062 0x27743ba83690045 0x37c161802e8047)))) (q (q (q (w 0x15c011402f834e 0xc40208a9b13ba 0x1a6c3ba8321007e 0x31e008805781f2) (w 0x2a6c1ac84c70281 0x3e434d80310082 0x8a066c321007e 0x8e3a389dd0756)) (q (w 0xbc06680c70b4a 0xcd42a681830022 0x25c429c853f12ba 0x10454d8049003a) (w 0xdc41b683210062 0xfc220869b0eea 0x11f44ee401d81f2 0x4440208a9b075a))) (q (q (w 0x38c23b80a51086 0x1a6c01f8441003a 0x31e190803101f2 0x7406382c30fb1) (w 0xa408440d18642 0x125c0ae8071033a 0x18b433b88d702b6 0x21c312861f0baa)) (q (w 0x11cc05480af0222 0x4642a684df09b6 0xcd40718477014a 0xdb405a853d0a96) (w 0x34450f80d90092 0x2a6c220801d1086 0x3e434d80310082 0x113a014c321007e))))))) (q (q (q (q (q (q (w 0x7343a389dd02be 0x1dd41b485a50b4e 0x2a6c4218a1f01b2 0x3e434d80310082) (w 0x31a054c321007e 0x137c06880a90052 0x1c4a680e308ee 0xc8401f8441003a)) (q (w 0xfba00ec0f90d36 0x21c30f862d0292 0xfc01880411536 0xeec19a80cd0766) (w 0x1241b68321003a 0x8a014c0f90d36 0xeb401485a50b4e 0xfc01880411536))) (q (q (w 0xeec19a80cd0eea 0x1241b68321003a 0xe2011c0f90d36 0x67429a8495096a) (w 0x6e414e829b0232 0x210c06c8a1f0586 0x18b433b83ef018a 0x169402a80e50c3e)) (q (w 0xc40208a9b0b3a 0xf0c1d98371007e 0x741dd8335019a 0x1a6c024836d0642) (w 0x27fa014c02301f2 0xa7408c8039896a 0xc41618ac70aee 0x2a606c884280ab)))) (q (q (q (w 0xfbc0628055143e 0x21c30f862d0cee 0xcd406680230052 0x12400e83b30776) (w 0xfc01880411536 0x3e434d836d0642 0x1a640b283ac803b 0x277442187010102)) (q (w 0x1d1c03882088047 0xb341d585f90b06 0x15c479840902ca 0xfc0208a9b075a) (w 0x3344ee88430eea 0x15342bb80f90d36 0xc400e859f0ade 0x1c3454440298642))) (q (q (w 0x85c245819d0742 0xb442c181e70466 0x2a6c06c80230052 0x1dd41b4803f0082) (w 0x1a6c06688430b42 0xa842b7854d01f2 0x167c01883210aee 0xb0c02b4023803a)) (q (w 0x15dc0118a1f0022 0x33400e859f0062 0x13140f385828047 0xeb409f808100d2) (w 0x187c47984eb0cee 0x1d1c3d183ab0c3a 0x8c25a84cb099e 0xc40208a9b019a))))) (q (q (q (q (w 0x1dd41b48321007e 0x2774421859f0d36 0xfb2011c0f9003a 0xeb431880cb0812) (w 0x1fe424882c30c9e 0x2ac08c80a5096a 0x11dc29e85730ade 0x25c42a583e308e6)) (q (w 0x210c4ee8023066a 0xdb400e859f086e 0xc40208a9b0092 0xc8401f80f90d36) (w 0xeec0378334803b 0x11143e984cd0986 0xeac088862f0e8e 0x32c479847d07da))) (q (q (w 0x7402487751086 0xc40208a9b0812 0xc8401f80f90d36 0xa606784428047) (w 0x8e1d6802313b9 0x132c3a381310ee9 0x10454d89dd0046 0xfc07c869b0062)) (q (w 0x1b02011c3ad0642 0xa202ac6ab0b02 0xc40208a9b003a 0xc8401f80f90d36) (w 0x23cc1d5801e8053 0x15bc3ba88430a9a 0x10454d80290b3e 0xfc07c869b0062)))) (q (q (q (w 0x152c19a401f8642 0x13f428e856f09de 0xe8c1d587470b4a 0xc4024869b0642) (w 0x8c00f81150eea 0xc40208a9b13ba 0xc8401f80f90d36 0x1a4090401f875a)) (q (w 0x6dc0c0402388ee 0x23f4438893f0966 0x11dc3de84c30416 0x267c05280298a06) (w 0xcdc00e80578886 0x3e434d8031003e 0xd62037c321007e 0x8e2cf85a10046))) (q (q (w 0x10454d801f00de 0xfc07c869b0062 0x2a6a00fc01d0642 0x1a6c01880410046) (w 0x74190803f01f2 0x1a6c018833700ae 0x74190803f01f2 0x153413b853a8047)) (q (w 0x84015810b0b06 0x257c0c086650c1a 0xbc4105802910e2 0x1a6c190850308ee) (w 0x110c00f80310092 0xfc00e80f9133e 0x199433e84fa8043 0x364307402983fa)))))) (q (q (q (q (q (w 0x287c015c843062a 0xcb4017c02f00af 0xc40208a9b0092 0x267c011801f0d36) (w 0xeec1d984430222 0xc8401f801d087e 0x15a037c70101f2 0x1bc26885770586)) (q (w 0x1a438081eb031e 0x2a6c2ce84fd0a0a 0x7c34d80310082 0xecc22181110046) (w 0xc8401f801d087e 0x15d202bc02101f2 0xc842c184d10a9a 0x4dc086406f8062))) (q (q (w 0x49c24c860f018a 0xe4c03780371086 0x1994196838d0c6a 0x13844af81fd0052) (w 0x10454d804900ae 0x7c190869b0062 0x110c088899f0046 0xfc00e843f0766)) (q (w 0xe7a014c02101f2 0xeac09f80710c96 0x15d44ee84b5129e 0x15e416881eb0e8e) (w 0x7c0188321031e 0xde34d84dd0046 0x188c2fa83230f45 0xd2c327837b0806)))) (q (q (q (w 0x1d1c1d5813f07aa 0x16944ee84b509a2 0x5e404585730aea 0xc40208a9b084a) (w 0x1dd41d980230d36 0x10fc29884730042 0xc8407c803f003a 0x79c015870080af)) (q (w 0x15c1618665143e 0x1240148531006e 0x1a6c01880411536 0x444011801f0642) (w 0x7421f83b30886 0xa63ba80f9007e 0x2a6c31880a907dd 0x8c34d80310082))) (q (q (w 0xfc00e843f0766 0xb0c50f80f90642 0x2b1447f4037803e 0x193c24187010a0a) (w 0xb0c2c18a1f006e 0x10454d80570592 0x110c00f869b0062 0x8408c8775133e)) (q (w 0x3e401f801d08e6 0xeac35140378642 0x16744ee84b509ca 0xb4444b87470aea) (w 0x11cc29880370af2 0x7c018869b0642 0xfc00e843f0046 0x8408c877501f2))))) (q (q (q (q (w 0x13e43f888c0806f 0x15dc50f84b513ba 0x10454d82d1035e 0xfc07c869b0062) (w 0x4643ba801f0642 0x1be3a384eb0042 0x160c279802f0669 0x13f4380806900de)) (q (w 0x13a453284e70b3a 0x2a6c0248029006e 0x7c34d80310082 0x110c088899f0046) (w 0x7421f83bb0766 0x6ec07c8321007e 0xfc00e80f9133e 0x15c2ce84e88053))) (q (q (w 0xc842a682c90ae6 0x16400f80310d36 0x3e401f84430052 0xb0c14e402f803a) (w 0xac3078a1f018a 0x299438081bd062a 0x1a6c01880411536 0x444011801f0642)) (q (w 0x14010843f0766 0x110c014884300b2 0xde07c801d007e 0x1c042828ac50431) (w 0xb0c50f81bf0056 0xbc006803700ae 0xc40208a9b0092 0x8c00f83210d36)))) (q (q (q (w 0x8421f83b30222 0xa40298059000a 0x7407c803f0886 0x76c14c80848043) (w 0x14c429b857503a2 0xa6450f402f85a2 0x225c2ef802b0a6a 0x13a4532859d0e02)) (q (w 0x63c16880c3005e 0x27dc02c80210322 0xecc1dd8029000a 0x110c21f899f0222) (w 0x1a6c01880411536 0x74190803f01f2 0x174a010c023003e 0x1a1433b865f027e))) (q (q (w 0xeac038839f0c3e 0x15dc3a384b5129e 0x1a6c19082d1074e 0x167c011801d0062) (w 0x1dd400f80810b42 0x9d2011c02113ba 0x4ec012402980d2 0x11140f38ac511fe)) (q (w 0x15cc2a685310b06 0x8c0148477025e 0x842cf85a10102 0x1a6c018801d003e) (w 0x7601f832101f2 0x7e51388290a85 0x1ab2010c01d08ad 0x81454d40238476))))))))) (q (q (q (q (q (q (q (q (w 0x112014c401080e 0x41a015c07f0066 0x196a017c10d04fa 0x10ac0ad40318816) (w 0x187c2ea862d07de 0x99c34b40378c4a 0x11dc0714007800e 0x15e1a883ce807f)) (q (w 0x278a02cc8930ccd 0xef448340698a06 0xdfc274406f88c6 0x280419a408589c2) (w 0xad423340879336 0x87428c8a80814b 0x2a62ce81b71382 0x38c2cf83c300b1))) (q (q (w 0x2ae14b88d080b3 0x2be4e081b71541 0x2d61b281db09a9 0x1662063c59f064d) (w 0x336319862b0c16 0x277a067c5070421 0x5bc04f40d1880e 0xcf420383ec813f)) (q (w 0x1124260839c81df 0x426223844106d2 0xda431c86a1087d 0x4440ab868d0b96) (w 0xf840a741098212 0x16a40b884a68217 0x6cc0da8016822b 0xfd412e852e8243)))) (q (q (q (w 0x140c561412794de 0x1a60348320825f 0x102098c9b30641 0x14fc1904133810e) (w 0x1e0038320826f 0x228a09cc23d128d 0x276a09dc9150a9e 0xafc011413f846a)) (q (w 0x52629683208283 0xc820a7c3bd0641 0x14ec190416b84ba 0x61e29c832082db) (w 0xc820c8c53d0641 0xeec19041938772 0x65e1e18320832b 0xc820ccc25f0641))) (q (q (w 0x224c19041a390de 0x6ae3338320834f 0xc820dbc9150641 0x1ef419041b99216) (w 0x6f613c83208377 0xc820dfc9a90641 0x1b0c19041c393aa 0x7361028320838b)) (q (w 0xc820e7ca530641 0x17419041d192ba 0x756542832080bb 0xc820edc20b0641) (w 0x14a419041eb8a8a 0x7ce28b832083df 0xc82071c0e30641 0xaf419041fd8572))))) (q (q (q (q (w 0x80e14183208403 0xc82020c0410641 0x79419040298052 0xfe01f832083cb) (w 0xc82043c0870641 0x2ac1904205911e 0x16602c83208157 0xc82037c06f0641)) (q (w 0x4bc1904127824e 0x4ce0998320825f 0xc82104c3e70641 0x4ec190420b84d2) (w 0x8460b7884a8277 0x4b64d2812d0299 0x22ea10cc82102b5 0x1024459421b8756))) (q (q (w 0x7fc17f422d95ca 0x8d613d82d2845f 0x25a11bc5410ab5 0x3211dc24700d6) (w 0x562123c2c50596 0x2b409b42559062 0xf841428add0186 0x2841e48542815b)) (q (w 0x752050c62b0756 0x6f409880e30162 0x38e32b81ca8187 0x6f617c82ef0e89) (w 0x164412dc459159d 0x97e1b786ee84bb 0x1c7a130c5090f41 0x1a3a0dec1bd05f2)))) (q (q (q (w 0x4aa134c6c702ca 0x2484026404f809e 0x23c046838b0492 0x494029806700a2) (w 0x1243df81710092 0x3412486ba809b 0x51c04e82fb05fa 0x3ec3df8067009a)) (q (w 0x5c407680f701fa 0x124008800501d2 0x1401d80e8809b 0x12412540678022) (w 0x5c403381d9013b 0x19e008800501d2 0x19c0878065048d 0x4400280e902e2))) (q (q (w 0x32026c049009a 0x2fc07a80510526 0x4400280e9009a 0x27dc07c40518092) (w 0x2740a283730d36 0x3a402680f500a2 0x3e2026c011000a 0x1360268051824a)) (q (w 0x16a4280812913a1 0x9c1fc40658092 0x19e22f80f8804f 0x1f3a04ec0490669) (w 0x1243df40e98092 0x3d602481b681db 0x32007c049001d 0x124004400d8092)))))) (q (q (q (q (q (w 0x3de02487a48013 0x250a07dc0491265 0x1241e940fd8092 0x4a6024865c821f) (w 0x2742095c049037d 0x1240ea41458092 0x2e602480b882e3 0x7e2049c0490125)) (q (w 0x12419f41b78092 0x756024852e837f 0x4ca043c049010d 0x12409d41338092) (w 0x49e02481268277 0x3ca024c0490185 0x15e1be80f100ae 0x167c08a88af00c9))) (q (q (w 0x48c0a54065847e 0x99c23240c381f6 0x4562c0872081e3 0x73c04e83dd0265) (w 0x4ce2f381b90c6a 0x8da08ac1150e91 0x179c024414b896a 0x73e1b6895e8373)) (q (w 0x1754185847b02b1 0x14ac47741d98c16 0x7e1d584b7003e 0x940a4820713ad) (w 0xb54040823103ce 0x1e02012c011031e 0x10b4307414982ca 0x1ec01b83a10852)))) (q (q (q (w 0x5260a486dc806f 0x179c100814b02d9 0xa3c129819d0d36 0x52e40387b5051a) (w 0x99c04e80871385 0x7e60a780f882db 0x806133834507fe 0x21c0b6819307f5)) (q (w 0x5cc098416d84ce 0xe1c07c805d02e2 0x179c281820102da 0x4c6203847080bb) (w 0x4e20b6c40908e1 0x207c0aa413982ea 0x9c40e44173851a 0x7262d384c88327))) (q (q (w 0x16d2100c11508e9 0x45422d4207822a 0x8de08a85e08463 0x1852123c1150bc9) (w 0x4542d6424b822a 0x9de08a898884d7 0x231213cc1150845 0x4540bd427b822a)) (q (w 0x9f608a8aae82f7 0x1be2001c1150005 0x45400c4283822a 0x71e08a81c68033) (w 0x9ba142c1150651 0x454050426f822a 0x15e08a80568143 0x13208ac4630409))))) (q (q (q (q (w 0x1414256404d8016 0x8b60b2822c840b 0x160a057c507015d 0x1e0c1d183ab03c2) (w 0xa1606282850416 0x45c2c2808b103a 0x1e0436e86fd0d82 0xa2604084631536)) (q (w 0x22c2c286fd0509 0x24c0d880b8850b 0xeac3a381e10046 0x1e0414288ad0746) (w 0x161404084631536 0x1a94144875f0116 0x1d142ab82b10a12 0x118c3af82a10022))) (q (q (w 0x18ac1cc83ec8047 0x1e84480803102b2 0x74018c3a30196 0x167c3af83ab0f3a) (w 0x443a281670b42 0x22e54d86a50cd6 0x71c158801d0f41 0x47430585d50b8a)) (q (w 0x22c3e388bf0c86 0x1e24352866b0196 0x1d140b38a9b0dfa 0xc43ce408b8022) (w 0x1a94065822d063a 0x16842cf87010102 0x1e040b382610ed2 0x190c0da81d88127)))) (q (q (q (w 0x59c479816d147a 0x2e606580110e8a 0x2e41d580310e65 0x167c352808b0562) (w 0x1e843af87690b42 0xc6008874502ce 0x12d4521883f0a91 0xc2c2af827112ce)) (q (w 0x1bf43c487c5060e 0x22e00887450f42 0x31445f82dd0e71 0x22c1508679136a) (w 0x18e4315863b0f6a 0xeac51386430c16 0x1d14049876902ce 0x74130875f0022))) (q (q (w 0x22e23186dd0f02 0x1e440fd801f0141 0x18e431d87b50116 0x1da437e8425144e) (w 0x7413087a10ebe 0x443a2816708c6 0x9a00fc7810dba 0x5ac0c3858303aa)) (q (w 0x9e1d985410322 0x59c3d080230e71 0x1e043b48a3d0f22 0x1b7400e80110e8a) (w 0x1d4103402388c6 0xea412582310506 0x112c3e2891b078e 0x34c3c180270046))))))) (q (q (q (q (q (q (w 0x3bc2a180c501ae 0x10942e586850c56 0x16842cf86fd0f12 0x24c01881670f42) (w 0x9843af80110e8a 0x1e7436e8781003a 0x1da451e8791003e 0x8c2af402788c6)) (q (w 0xe8c1208525096a 0x167c31c867308e2 0x24c0b387a10b42 0x9843af80110e8a) (w 0x1e7436e8781003a 0x8e0138463003e 0x36c06f8aad101d 0x1bfc09f869a804f))) (q (q (w 0x20944da878304e6 0x8c0da8027036a 0x24c018801f0f3a 0x1b742d080110e8a) (w 0x7413087810ebe 0x76433d401f88c6 0x12d4287851b093a 0x15f41a785250582)) (q (w 0x16842cf83a30482 0x118c3b480d904c2 0xa9c3c086dd02ce 0x743d0801f0e3a) (w 0x9e0a5863a8047 0xa9c011803188e2 0x9843d0878102ce 0x7c38e80d9003a)))) (q (q (q (w 0x8e23187690dba 0x1da438e80d90061 0x5d434e85868063 0x18e1d1852300c6) (w 0x18c45f81170e71 0x167c03286c1145e 0x1c7406c87810b42 0x702031c23f0ed2)) (q (w 0x19ec0ce85d5114e 0x26ec25a855f0b5e 0x59415580310746 0x1d1411f80630d4a) (w 0x1b743b485a10046 0x7413087a10f02 0x8e00f871d08c6 0x1fdc155814b0b9d))) (q (q (w 0x1c04040807b0d4a 0x1d12031c0d90f02 0x59c18686a50942 0x1e0436e859f02ca) (w 0x1a9411e88ce80cb 0xa8415382ab0e8a 0x8c3ce83ab0062 0x1b743b4859f00c6)) (q (w 0x9843d087810ebe 0x7c38e8463003a 0xe4292402380ca 0x1c0403882410382) (w 0x1f4c3ce8ae312d2 0x18bc1d183ab0baa 0x28f407788ad0c66 0x36403280230f22))))) (q (q (q (q (w 0x1e84130801f0e3a 0x1b743af8781003a 0x167c2d084630ed2 0x8e0a78440803f) (w 0x241c40781230619 0x53c0b8801f00a6 0xe601983888063 0x3ec09181fd101e)) (q (w 0x45444c80ed061a 0x5740a7803102e2 0x3e413381490d4a 0x11c00a80028063) (w 0x742001c04301e6 0x121c13a40158bce 0x11e1d581088087 0x1cdc37084810d1d))) (q (q (w 0x8844c784f080a7 0x384019802e80c7 0x1962eb86c6805f 0x622045c11313b9) (w 0x3e2049c0e1009a 0x105c0768383021e 0x4341ef8143013e 0xc3c0498105027a)) (q (w 0x924149803b0596 0xee0ae808b04ce 0x9fa018c0dd0061 0x1ac0c581510206) (w 0x121c024409384ce 0x27a05cc011013f 0xec00882fb05fa 0xb1401d80b8813f)))) (q (q (q (w 0x22c0ae809f062e 0x11407d80928197 0x99c0c58033078a 0x3fc3f78096808b) (w 0x4940a6814701f6 0x32c0358045009a 0x27c18b808b04ce 0x105c4fe404582ba)) (q (w 0x11406e80bd0186 0x3e40ae808b013e 0x24e0708702808b 0xc3c01e80c301f1) (w 0x1440a3409f817e 0x24c04f818d00c2 0x912028c2c5017e 0x34004800f0172))) (q (q (w 0xec0ae808b00a2 0x160a006c0450486 0x114121800d05f6 0x5844ee400d8076) (w 0x3c006856c801f 0x3e007800d0d82 0x3400788410619 0x3e0768114801b)) (q (w 0xee0c281830389 0x11604a838f0119 0x3b2028c05d0d35 0x5740fe81630072) (w 0xe603781cd001a 0xe407d841702c5 0xe6006815f039a 0x274004834110c5)))))) (q (q (q (q (q (w 0x23a030c06d00d6 0x574133803304fe 0x58a035c00d02c6 0x304030406f801a) (w 0xcc017810d020e 0x574035806f01c2 0x542030c00d02be 0x2fc0528093046a)) (q (w 0x38411d824d0012 0x57401980970832 0x1840af80ed00da 0x8bc096406b801a) (w 0x1fc04b8251000a 0x57c036815d011e 0xcc01c806700d6 0x184006815f01da))) (q (q (w 0x58a01cc00d02c6 0x6da019c00d0066 0x18610e821f03a6 0xe3c00281cd0259) (w 0x4340e9800903fe 0xf1404e8045005e 0x38408380c104fe 0xe40af81630066)) (q (w 0x19c0ae800d04ce 0x30413383c5013a 0xcc0ae80e1020e 0xbe006815f02c6) (w 0x3dc1f9843f01f1 0x58c017841301d2 0xbe133800d0072 0x340b180e107fd)))) (q (q (q (w 0xbe01781f904ce 0xc2019c05b0ed5 0x2e00681630016 0x1a018c1690f01) (w 0x79412f400781ba 0x16042c4800b0656 0x340af85bf0066 0x124122400b805e)) (q (w 0x743b0400d830a 0x15c236402f84ce 0x1cdc2c0801e8067 0x2a6a022c0f10073) (w 0x1644225405784ce 0x16e1588485124e 0x44017801f0b72 0x277402b804501e2))) (q (q (w 0xa32022c01102c6 0x143a02bc5ff1156 0x287a033c5a10bce 0x15c31c406b808a) (w 0x171400140578c86 0x230c2fc80d10c66 0xcdc2e7863b023e 0x160415580670296)) (q (w 0x171431c80328007 0x18cc315807500f2 0x47c46185f911e6 0x1604371800306b2) (w 0x7c421877502f2 0x2a6c01780390556 0x99c07880b7084a 0x277434d806b008a))))) (q (q (q (q (w 0x741d689dd01d6 0xbe1d982548007 0xce0ec819d051d 0x16840d881410289) (w 0x6fc3c340398006 0x2613385a10012 0x116253823d0289 0xca033c63b15b5)) (q (w 0x6c19240338bfe 0x274c1478471069a 0x4742fb87ff07da 0x180c30480cd08aa) (w 0xbb424f825b03ea 0x1684019401b854e 0x2bc12089ec8067 0x10dc0cb81db0302))) (q (q (w 0x2042f3813b0566 0x1ae34d80f10006 0x2c4041406f803a 0x2b41ec817f026e) (w 0x2bc21b820510c2 0x27d40f582b3060a 0x179c13a80090112 0xc04082670b42)) (q (w 0x121c004407581e2 0x1d603a869a8013 0x8e4269812f03d9 0x99c2d0818f035a) (w 0x1d403cc0030102 0x80a037c01d00de 0x1b410881510872 0x107407e80fb02de)))) (q (q (q (w 0x3c42cf806b0412 0x1ae001806f017e 0x10ec218810b0aa9 0x2240f5857b09c6) (w 0x16842f3827503ce 0x24001808104ce 0x1bc035869b01e2 0x4da004c079003a)) (q (w 0x121c0948043086e 0x60410b40438b42 0x2042d082390782 0xf0401c406b8006) (w 0xe62cf82d70482 0x210c1ac84a91039 0x7a402f85810222 0x3141b8807d009e))) (q (q (w 0x2a6c2d0820b0362 0x20401c801f04ce 0x210a01cc0f10006 0xc1c0888603026a) (w 0x15541f082a10176 0x66406d81910762 0x1c403f803b032e 0xe40218205095e)) (q (w 0x2040af86df037a 0xe600480f10006 0x6c43ee82eb1329 0x3c40018081056a) (w 0x36c0918930809f 0xac01d81970332 0x13c0218233095e 0xc040803902de)))))))) (q (q (q (q (w 0x36c035402b81e2 0xac3c181af0352 0x287a015c0030102 0x101c00d403981b2) (w 0x1d4437487230eba 0x18cc07781188037 0x2042f882a70066 0x7c1338a9b0006)) (q (w 0x99c54d801b01e2 0x287c2dc80f1003e 0x241338a9b0072 0x210c078801f0056) (w 0x242c085be8013 0x744ee80f1003e 0x9434d40098d36 0x5d4442831f028a))) (q (q (w 0x16842cf823d0502 0x4e400480030102 0xe00480030102 0x260cd82070c8d) (w 0x179c02e83bf0385 0x6c05483468037 0x49c26480cf125a 0xc2f384ff036a)) (q (w 0x36402e8a9a8037 0x75c264401f818a 0x38a012c0030bce 0x103456d858f04f6) (w 0x1012015c6430cf6 0x34c2ec826b02ee 0x55c113898d01ae 0x1754137898b15c6)))) (q (q (q (w 0x147c015860b0b82 0x123c143801b0e02 0x142c39b86e30e56 0x52c03340338e72) (w 0x1c141da8039090a 0x2a6c25487390066 0x1ca439b80f90266 0xda431289168067)) (q (w 0x147c11580850032 0x661d586e30e56 0x2a6c00f80270261 0x940dc8705076a) (w 0x1ccc1d580190e02 0x3e439b87290066 0x3d200cc5e70a06 0x9f40d380d7005e))) (q (q (w 0x7e00185e70222 0x91c0e583cd15b5 0xea41d287b50c72 0x55c45a85cf0b96) (w 0x26342db8655003e 0x123c15082ad00c6 0x88c113840700f6 0x1ed425f826c804f)) (q (w 0x27430285470696 0x1bc432986690b62 0xb7400f81a7060e 0x1bf42f3848f0222) (w 0xfc0030b02 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,223),(3,126458266853523),(4,34458297014635613919461382),(5,1761313),(6,968373985241809030),(7,986406529585586326),(8,1581239),(10,1058472920119427218),(11,8486502173637977514081),(12,5030619483346628382157368797167647),(13,9150670557278253801647),(14,249),(15,56093281644449576921712289943913082106755208642712583870131960241213696860174),(16,1785976),(17,999920078253908122),(18,9150666053678626431151),(19,6847324419488473616596581652987900082399849075071330916508467265649508383),(20,986362543549980761),(21,588028701681264695617175675991941230223392),(22,23878683279857277890461727),(24,12885917729),(27,27506272485524495810158614),(28,100061396852759),(31,129208119681171),(32,1058466873409732823),(34,633897238321635727787871699097),(35,4503237213220652761497982344617998),(36,124259512541366),(38,106113409409163),(40,15503909014),(41,614064202946775497104503005216),(42,1277980),(43,106689880549023540245159958),(44,1157561458844459155),(45,309521583406453126157295681561),(48,8781483443984602022030),(50,85768417001505),(52,129208120033446),(67,129208120189132),(72,4503237210804313755287719671758870),(77,1080917242319331386),(78,14228750536),(80,562165912425303196434723922727003249827874),(82,55315034689386229911437448),(83,31435871780638147534438414),(85,9150602996135944142983),(87,9150666051479267565703),(89,1035948325248360595),(90,136355549880457),(99,9482572292279950385241),(114,8855509141294314242182),(118,119311441690777),(119,103367622153040725921095702),(122,1117021915708031186),(124,218),(125,121510733349021),(128,34155733468823776454246414),(138,120411020517526),(140,1884262),(144,8191178623677325320289),(149,1058472920589451468),(152,12987052816778589241376),(153,1085496718316495063),(155,15168323762),(156,136902151102617),(159,1085496714558021798),(165,15533198908101577072662),(167,14698602707),(181,12282405043),(184,120410952908950),(185,16926990841650492131721238),(188,101),(189,247605841542286926641138581510),(201,2373319253934111589751169952874530),(202,14698586323),(205,194621209395299),(209,120410953302170),(210,7261830577983853547571568783458310),(211,1017935576275001498),(213,136354610184402),(215,100616656593031),(221,129208187412678),(222,12886179901),(224,132502896558222),(228,1121525514731266223),(230,120411020517511),(231,71939757254719005451993226),(241,10994736881380184383498),(242,1058466323385000075),(247,115),(249,136349240868998),(250,19647258430245742634549270),(253,113643491678320666228826199),(254,120960977658058),(256,1823976541990764550),(261,100617461899414),(262,130845172359183),(263,11142297321521979711530),(268,16624574865262352122691598),(269,34155733468823776722993184),(283,1787984033285242952),(285,8892267487368991449224),(300,11289920815357093109778),(302,2535600817310625171477133848404000),(304,136353804157017),(305,65288783413198209518993543),(308,83569393745953),(315,15089702383366206349318),(316,7626493056676983223126425174900808),(317,14942425704640249831496),(330,2031736),(343,31131869222130632009891854),(345,1058470171944280203),(378,16643981371),(394,385039),(397,1153054011261788336),(398,279803768576604364068803043350),(409,132506050896047),(423,127005405601927),(426,999919527356244051),(428,15435751495),(437,12175328519691929477130),(459,1085496717511073962),(470,1245208),(474,1116998272918437945),(475,11437526317883373985814),(480,129204428857483),(488,1917053),(490,8485970702149616328786),(518,12987052816778052313120),(527,136354006221005),(551,279803768244540444497489870862),(572,15705358563),(578,37783396393906147640672288),(589,4612122915974116999197),(593,1080983763846643793),(596,136353803870266),(597,71939609680754869359984774),(600,127243907148985244444270679),(612,140753260757167),(630,131948911910927),(634,299615645461932311582196629529),(647,4827785482278861670450123736801302),(648,1157554312018518155),(655,3892699151),(659,9445602256686251507869),(673,12618036865563303231567),(684,16926990787607296603275286),(705,12081004712),(713,299615645461855750389538013198),(728,14315123789751604543522),(729,2312442300355490579888528234397714),(736,3547439),(739,1292558934397468686),(741,3383583),(746,3547423),(749,3186987),(755,15772475619),(756,34155069282443334821085215),(758,3481903),(761,3186995),(767,3547447),(773,3547457),(777,8855473083357954695207),(784,3481935),(789,3383639),(790,3449175),(794,1085496717980950733),(795,195611453197918226425913270294),(817,19647258430258388293386262),(824,11806208973589243494429),(826,36574286124867380446691360),(827,3449191),(833,29319845722916825407553568),(834,3383631),(845,234),(862,14206428078128464511811598),(879,1572928),(882,80273610948666),(890,23879015370781403396653070),(895,98967590600828),(896,1425454),(903,8486484158686758821927),(931,1966192),(937,1035927975088218151),(949,1785952),(950,15436824678),(951,100949475365906288218857546),(954,78),(955,9150620988537844391975),(963,8781690634858845749382),(979,3383655),(983,1117019159009239136),(986,3449209),(1001,3481959),(1027,3449143),(1034,1400676665629884454),(1035,2810167),(1038,26599578080260235488083990),(1057,30),(1067,3481969),(1070,999919524134936651),(1080,1071985919098314891),(1089,151046518514938761147261861910),(1100,999917328870744214),(1103,279803768724178316658479456278),(1110,29319698144468883111936022),(1111,1153027619626918041),(1114,29319698112917294823981070),(1120,13577312604388730871887),(1131,10551929453568162258970),(1140,29319845722928921377816598),(1141,8670969634721743126733),(1149,8855509141299683631306),(1161,1085498366040219753),(1169,827043686533867342118183862342),(1170,999917324843294791),(1171,4464548965583463874585),(1174,1071983720075436198),(1199,8781708649256549990538),(1204,10551929453568162258958),(1216,116009685147786),(1221,11806479223652350337056),(1223,122105197422654854925770786),(1227,1967611635298214628990811881299983),(1240,8486502191235264069766),(1251,1035927976296177703),(1255,16107913328),(1257,12617969311018801094687),(1262,96),(1267,968374537145409671),(1277,12987016787981905813536),(1289,1914087023150120998),(1292,140752992321711),(1295,1490998),(1296,10551893420373029634070),(1299,12987016787981637378080),(1300,279803768576604378913216659487),(1304,10470252679),(1305,1932097572630626336),(1310,126452159406151),(1313,1117019159747502185),(1318,140753462059223),(1347,100949106358957323512569887),(1350,6442835983),(1354,23878056036510077672480790),(1357,1753174),(1361,123617129618052973334986786),(1383,11806461178467179749408),(1389,12987052816778924843040),(1393,10551893420373096783894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2277850 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x15742af8193060d 0x172c1d487b50c06 0x7c0ab88b50b9e 0x1bf41138223004e) (w 0x101c0bc8581005a 0xbd400d870100f6 0x18d42858019091e 0x3e40998a9b0bce)) (q (w 0xb7446b401b83de 0x52c30285cf159e 0xe417a8a1f054e 0x3e40998a9b0036) (w 0x17a43a3401b8032 0x6c00c80250e02 0xa9c02b8a26803f 0xbd42038a1f0e8e))) (q (q (w 0x7c0248a9b0072 0x642f380f90036 0x6636f877513ba 0x69c0ca803f0029) (w 0xc200dc0030bce 0x59c4ee401f8b02 0x6636f8019004b 0x9e39b8adb0e51)) (q (w 0x2a6a00cc0190d35 0x48414e402d82e2 0x39c00b402f8006 0x265c08040318006) (w 0x5c2019c4070756 0x77437f403b8062 0x29415084b5033a 0xc1c24884970476)))) (q (q (q (w 0x182c3d380df02de 0x190c31c82210d4a 0x1a0c49383af006a 0xd622480fb15b6) (w 0x18843e98a870349 0x150c1ea862f097a 0x110422183b306d2 0x191c2f1819b006a)) (q (w 0x2a6c13b820106b2 0x5c01d80130052 0x46c08e85890222 0x1bf43c8828705ba) (w 0xc3ba81170d82 0x1322009c7a10f02 0xd62f487010b56 0x4c3ce869b0eea))) (q (q (w 0x1ce407c81ef0032 0x36401640138006 0xa9c331802d818a 0xb7400987a1143e) (w 0x44407c873905c2 0xa740b580608027 0x39c28281b313ce 0xbc09080608087)) (q (w 0x5ac14f402f8006 0xbe0018121005e 0x11a027c88303e9 0xda437a40478006) (w 0xffc07d833703fa 0xec0188a311132 0xee001814f002e 0x150a02bc7750f02))))) (q (q (q (q (w 0x5c0148adb06aa 0xda43c080298006 0x15c54d833d0dea 0x173c2e5862d0c72) (w 0x15e3ba879102ae 0x1c040e0812113b9 0xc02b8071062a 0x15c01a879c80af)) (q (w 0x1ce43d0869b0eea 0xc07c80130032 0x10042248040806b 0x1e32020ca2713f6) (w 0x15e20380ef144e 0x154321860b0ce1 0x7f4224845f08da 0x1004076878106da))) (q (q (w 0x32454d86a5022a 0xa9c02780c501b2 0x1a6c39c87a10e3a 0x4e00980f9006a) (w 0x2ac380804308f1 0x22641ff83490a3e 0xd60018071029e 0x2cc07383710dc9)) (q (w 0xba021c1710346 0x2a1c1d0870100e2 0x24431783690c42 0x160a027c00301de) (w 0x48410581af027e 0xa202ec00301be 0x188431c83a106d2 0x173c2e885cb0c5a)))) (q (q (q (w 0x9ec4c783088053 0x262c013840d0b2e 0x1b8c39586030c72 0x150a02fc9dd0e6e) (w 0x1a1431583a110ba 0x54c02e870100be 0xeb427e80df009e 0x5c019805b0e66)) (q (w 0x1cbc39b89dd0952 0x10c54d83590e46 0x5e00183d10222 0x1cdc01880350075) (w 0x3e400b872313ba 0x55a018c0190026 0x141401740298052 0xa403883150e02))) (q (q (w 0x2774254881d018a 0xd64391872f0e6e 0xf4400b80311536 0x160407c80130032) (w 0x1c00640178026 0x1644493400781c2 0x1ca400383ad00a6 0xdc422487050e6e)) (q (w 0x5c40d1802308f2 0x3e400980190092 0x360018111002e 0x12a4242825d0ce9) (w 0x8e54d87370e52 0xed43828013001a 0x7340f9400d802e 0x16cc2ae80990802)))))) (q (q (q (q (q (w 0x16440cf87b503ca 0x173c0de82f305ee 0x5540fa855902e6 0x1cdc371872b0026) (w 0x341da87050e5e 0x5c0f7804908f2 0x1aaa006c01901f2 0xdb424d81fd08be)) (q (w 0x1a3c20080ed0e52 0x3406280c9022a 0x4c00c804908f2 0x5c1da870501f2) (w 0x4c38283b50046 0x1b7c0098581002e 0x12c2009c025001b 0x101c32f86610142))) (q (q (w 0x4c00f871e802f 0x26c391400d801a 0xe7c19d82368027 0x17441b586210c32) (w 0x110a00cc159089e 0xc475401f91f6 0x3640288a9a8047 0x1640724025818a)) (q (w 0x1a6c2f382b3015e 0xc2838a190666 0x85416f82908053 0x27400281ce805f) (w 0xbc0ce892d0f0e 0x140c2f3801b0092 0x1638080110d36 0x4402485e70d35)))) (q (q (q (w 0x13fc4898278805f 0xe8c00983c70056 0x4c41f58a2706fa 0xbc54d84a9004e) (w 0x1cac39b8729081a 0x18b42f68639000a 0x172c2ea87b5100e 0x2b8c03d85cf0ba2)) (q (w 0x7bc24780290e02 0x743ba802501f2 0x21a012c011143e 0x22bc0224027883e) (w 0x7a014c15d0a4e 0x2604086401f8006 0xa3c12982a1026e 0x24b401e819d0522))) (q (q (w 0xdc41b6812b013a 0x12015c5e70a06 0x274c31985c10bfe 0xc5413081ab0766) (w 0x2a6c0088a1f01b2 0x7438080250016 0xb7c2e340058b02 0x12017c21902b6)) (q (w 0x4434d85e70036 0x16407c400581f2 0x72428880af01ca 0x141c34d85e70992) (w 0x272018c003000a 0x3e42f3801b0c6a 0x16a450c80048067 0x274a002c0030062))))) (q (q (q (q (w 0x7c1d9802b102e 0x179c28180d901ea 0x257c21e8014803f 0x12a400f8871007e) (w 0x2a6c0ae801b003a 0x9a40088a1f0016 0x179c28180250e52 0x98a00ac0050d36)) (q (w 0x143c25580b50542 0x9c19b80690376 0x7401080370952 0x57400a87270e46) (w 0x2a6c0088a1f01b2 0x1439482690016 0x179c2818701004a 0xc6c01940158d36))) (q (q (w 0x1a6c00a85a9049e 0x15fc39340158022 0x179c1e086e500b2 0x8f41a787390d36) (w 0x9a400a8a190272 0xc01280050e52 0x8a4112817a800b 0x6e0208754802b)) (q (w 0xa5427a80070759 0x1d7c02681190e8e 0x14008817100aa 0x86c3af4007803a) (w 0x9840488369147a 0x140018a9b003a 0x2a6c06c879d0222 0x160407c8111000e)))) (q (q (q (w 0x444ee8a1f022e 0x193c2248a32800f 0xcdc07684910046 0x4541ff80c7075a) (w 0xa540a780c50192 0x1dd200fc003003a 0x5542e586390082 0x4643a38a43003e)) (q (w 0x44526804908e6 0x1dd2012c01d000a 0x7408c829501de 0x36446b85cf0c5a) (w 0x141400280251536 0x1c50f89dd01f2 0x1e34d80110b02 0x2200ac015041d))) (q (q (w 0x12dc053400982fa 0x1db44e780210e1e 0x3540a9802d0012 0x18e400d40258222) (w 0x56415785cb0f1a 0x18e402b401b862a 0x172c3c787550c5a 0x9e4b482af0b9e)) (q (w 0x2414884b71029 0x13b43aa87530eba 0x2a6c013807b00ee 0x94170801d0036) (w 0x162c08e811b05c6 0x284a00dc4d70b0a 0xa4403b85fb0012 0x8438782af096e))))))) (q (q (q (q (q (q (w 0xaba013c76d139e 0x9c00d8779151a 0x46c17082e3004a 0x162c2c284d7023a) (w 0x8c07686a48037 0x26c2011c14f01f6 0x8e44c80231462 0x14016814f022a)) (q (w 0x36454d80c50192 0x249445a40258006 0x1d34251807b0b26 0x1dac010870f0006) (w 0x2a6c012876d139e 0x16042c580c501b2 0x1a6c00387010036 0x1d4a012c011000a))) (q (q (w 0x52013c6130082 0x13b416f87550ea2 0xa4403d807700e6 0x201c0138015805e) (w 0x18e42e885ed0b9e 0x1d4a013c1550b96 0x201c00a877700ae 0x17442f685cf0c5a)) (q (w 0x2a6c0aa85cb0c72 0x5600e8701004e 0x1dc03982570011 0x2601782910926) (w 0x1de43be89c70f5e 0x12dc00440278b0a 0x1db44e780210e1e 0x201c33b8027002a)))) (q (q (q (w 0x6c01281550b9e 0x1c0434d84d70022 0x742c28005000e 0x1e0088a1f0b16) (w 0x186a004c01d0529 0x7dc491855f1546 0x23a41c086210ce6 0x2304317862b0a2a)) (q (w 0x1dd41f680170756 0x5e408c840706b2 0x243a386fd1486 0x2c54d80d909ae) (w 0x1400e8011143e 0xc54017400993ba 0x160400440158342 0x1a6c00385850b16))) (q (q (w 0x5e0018332800f 0x1e0018333000d 0x6e088817101f1 0x6c010c0391535) (w 0xaba012c0c50022 0x4408c8a1f062a 0xb8c0128701000a 0x324011402585c2)) (q (w 0x5c408a8a1f029e 0xc06280050022 0x44010858101f2 0x287c00a81188043) (w 0x8438080050022 0x1e34d8007004a 0x3e40248473003d 0x1c1406c8a9b0992))))) (q (q (q (q (w 0x1ccc25b87290022 0x7439b80050e5e 0x145200ac003000e 0x1e9c42b8493041a) (w 0x18e431e8473008e 0x3e40208049029e 0x1c8c28287290022 0x1cdc002872f096e)) (q (w 0x22b200fc007003a 0x7c54d84a9067a 0x1ca43918013002a 0x74002872f0e66) (w 0x1c9a00ac69b000e 0x53c51488b5085a 0xcdc1fe83ff0802 0x1c8c009851f0b26))) (q (q (w 0x1ca406280d91536 0x684399801d0e6e 0x4438280150e02 0xc00280070e5e) (w 0x12c2138018803f 0x1af422783cb06f2 0x4c28f889f063a 0x1cac26b801f0e46)) (q (w 0x1c040d087330e52 0x1cbc0088705002a 0x5634d8005000e 0x7ec2c684270011) (w 0x188433988c10ede 0x18bc31588e910ae 0x1c8c00980ef067a 0x143978733096e)))) (q (q (q (w 0x36400e84a90e6e 0x44382800b1536 0x1c394801503de 0xe5c00740098d36) (w 0x17b410a81df01f2 0x68428f81570ba2 0x1a3c00d83330e02 0x31406c80c91536)) (q (w 0x4438280050e5e 0xe00180070012 0x962007c0170011 0x17cc14881e30002) (w 0x173c2d888070bb6 0x1af40f882a50552 0x147c54a863715c6 0x7bc00787010342))) (q (q (w 0x1b8c39587230006 0x4438280050e5e 0x135c003801d0e6e 0x28c13285b28003) (w 0xedc148828f03e2 0x17fc10a82131442 0x3bc31985c10baa 0x1c040d087230a3e)) (q (w 0x9a401480d903de 0x40058a9b00ca 0x1cbc371872b09fa 0x1ca40088705000a) (w 0x16a4003801d0e6e 0x6421869b0012 0x74000800d1085 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h72 h79 h93 h95 h97 h103 h112 h123 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2277850 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1114 82),Z2223,Z3613⟩,⟨(R (R Z352 u79 79) u103 103),(R u82 Z1331 82),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨Z606,(R (R Z1551 u93 93) u126 126),(R u127 Z2841 127),(R Z4018 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),(R u63 (R u61 Z3128 61) 63),(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R Z2271 u112 112),Z3684⟩,⟨(R u1 Z421 1),Z1394,Z2627,Z3937⟩,⟨Z643,(R u34 (R u1 Z1663 1) 34),Z2908,(R Z4051 u93 93)⟩,⟨Z935,(R (R Z1984 u47 47) u55 55),(R u127 Z3260 127),(R Z4167 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R u72 Z1218 72),(R Z2325 u125 125),Z3763⟩,⟨Z498,Z1429,Z2673,(R Z3960 u126 126)⟩,⟨Z710,Z1781,Z2965,Z4074⟩,⟨(R u18 Z972 18),Z2106,Z3339,(R u18 Z972 18)⟩⟩,⟨⟨(R u72 Z275 72),(R Z1282 u93 93),(R (R Z2381 u112 112) u126 126),Z3828⟩,⟨Z547,(R u61 Z1466 61),(R Z2747 u125 125),Z3984⟩,⟨Z781,(R u98 Z1839 98),Z3108,(R Z4115 u112 112)⟩,⟨Z1038,(R u98 Z2163 98),Z3498,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1121 82),Z2230,Z3618⟩,⟨(R u72 Z391 72),Z1349,(R u98 (R u82 Z2583 82) 98),(R Z3919 u79 79)⟩,⟨Z614,(R (R Z1630 u31 31) u64 64),(R Z2855 u103 103),Z4036⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),(R u63 (R u61 Z3139 61) 63),(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),Z1189,(R u61 Z2293 61),Z3706⟩,⟨(R u65 Z437 65),Z1403,Z2639,Z3944⟩,⟨(R (R Z667 u79 79) u93 93),(R u34 Z1723 34),Z2912,(R (R Z4056 u93 93) u112 112)⟩,⟨Z948,Z2016,(R u127 Z3299 127),Z948⟩⟩,⟨⟨(R u1 Z212 1),(R u72 Z1225 72),Z2329,Z3784⟩,⟨Z518,Z1436,Z2682,(R Z3966 u79 79)⟩,⟨Z719,(R (R Z1795 u97 97) u103 103),Z2990,(R Z4101 u126 126)⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),Z3458,(R u18 Z983 18)⟩⟩,⟨⟨Z283,(R u18 Z1299 18),Z2453,Z3842⟩,⟨(R Z559 u79 79),Z1502,(R Z2752 u125 125),(R Z3993 u103 103)⟩,⟨Z790,Z1852,Z3114,(R Z4123 u126 126)⟩,⟨Z1065,(R (R Z2191 u47 47) u59 59),Z3536,Z1065⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1153 u31 31) u55 55),Z2252,Z3635⟩,⟨(R u72 Z402 72),(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3925⟩,⟨Z618,Z1647,(R (R Z2881 u55 55) u64 64),(R Z4041 u112 112)⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R u61 Z3184 61),(R Z4157 u126 126)⟩⟩,⟨⟨(R (R Z164 u2 2) u8 8),Z1210,Z2304,Z3722⟩,⟨(R u65 Z446 65),Z1413,(R Z2645 u123 123),Z3950⟩,⟨Z681,(R u98 Z1737 98),Z2946,(R Z4060 u93 93)⟩,⟨Z952,(R (R Z2058 u103 103) u112 112),Z3321,Z952⟩⟩,⟨⟨(R u65 Z227 65),Z1230,Z2341,Z3792⟩,⟨Z524,Z1440,Z2696,(R (R Z3972 u79 79) u112 112)⟩,⟨Z723,(R u34 Z1812 34),Z3007,(R Z4106 u103 103)⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3464,(R u82 Z1000 82)⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R (R Z2460 u47 47) u64 64),Z3854⟩,⟨Z588,Z1512,Z2783,Z4004⟩,⟨Z815,Z1898,(R Z3119 u123 123),Z4129⟩,⟨(R u18 Z1077 18),Z2197,Z3543,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1178,Z2259,Z3665⟩,⟨Z406,(R (R Z1389 u95 95) u123 123),Z2621,(R Z3931 u112 112)⟩,⟨Z622,(R Z1654 u95 95),Z2903,Z4046⟩,⟨(R u82 Z914 82),Z1965,Z3196,(R Z4161 u126 126)⟩⟩,⟨⟨Z176,(R u72 Z1214 72),Z2315,Z3758⟩,⟨(R u65 Z452 65),Z1425,Z2653,Z3956⟩,⟨Z701,Z1751,(R (R Z2959 u123 123) u125 125),(R (R Z4064 u93 93) u126 126)⟩,⟨Z963,Z2093,Z3328,Z963⟩⟩,⟨⟨(R u65 Z237 65),Z1260,Z2345,Z3800⟩,⟨Z531,(R u61 Z1454 61),Z2732,(R Z3977 u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1829 98),(R (R Z3092 u59 59) u64 64),(R Z4110 u103 103)⟩,⟨(R u82 Z1011 82),(R u98 Z2157 98),Z3489,(R u82 Z1011 82)⟩⟩,⟨⟨Z318,(R u82 Z1323 82),(R Z2537 u97 97),Z3863⟩,⟨Z598,Z1516,(R Z2804 u126 126),Z4012⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z3123,(R Z4135 u112 112)⟩,⟨(R u82 Z1103 82),(R Z2217 u123 123),Z3575,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1115 82),Z2224,Z3614⟩,⟨(R u72 Z384 72),(R u82 Z1332 82),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z607,Z1606,(R u127 Z2843 127),(R Z4033 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R u63 (R u61 Z3135 61) 63),Z4144⟩⟩,⟨⟨(R u65 Z125 65),Z1184,(R Z2275 u112 112),Z3686⟩,⟨(R u1 Z423 1),Z1395,Z2632,Z3938⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),Z2909,(R (R Z4053 u93 93) u103 103)⟩,⟨Z937,Z2011,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z937⟩⟩,⟨⟨(R u1 Z205 1),(R u72 Z1222 72),(R Z2326 u125 125),Z3764⟩,⟨(R Z510 u66 66),Z1430,Z2678,(R Z3962 u79 79)⟩,⟨Z714,Z1782,Z2966,Z4075⟩,⟨(R u18 Z974 18),Z2109,Z3359,(R u18 Z974 18)⟩⟩,⟨⟨(R u72 Z276 72),(R Z1286 u93 93),(R u127 Z2420 127),Z3829⟩,⟨Z548,(R u61 Z1467 61),(R Z2748 u125 125),(R Z3985 u93 93)⟩,⟨Z783,(R u98 Z1840 98),Z3110,Z4118⟩,⟨Z1048,Z2166,Z3505,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1129,Z2233,Z3619⟩,⟨(R u72 Z398 72),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨Z615,(R (R Z1631 u31 31) u64 64),Z2859,(R Z4038 u103 103)⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),(R u63 (R u61 Z3140 61) 63),(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1191,(R u61 Z2295 61),Z3716⟩,⟨(R u65 Z440 65),Z1404,(R Z2641 u123 123),(R Z3945 u93 93)⟩,⟨(R (R Z668 u79 79) u93 93),(R u34 (R Z1729 u2 2) 34),(R u61 Z2918 61),(R Z4057 u93 93)⟩,⟨Z949,Z2019,(R (R Z3316 u112 112) u126 126),Z949⟩⟩,⟨⟨(R u1 Z213 1),Z1226,Z2332,Z3787⟩,⟨Z519,Z1437,Z2690,(R (R Z3969 u79 79) u103 103)⟩,⟨Z720,Z1799,Z2994,(R Z4103 u103 103)⟩,⟨(R u18 Z985 18),(R u34 Z2128 34),Z3460,(R u18 Z985 18)⟩⟩,⟨⟨(R u72 Z287 72),(R u18 Z1302 18),(R (R Z2456 u47 47) u64 64),Z3847⟩,⟨(R Z560 u79 79),Z1503,Z2753,(R Z3994 u103 103)⟩,⟨Z793,Z1877,Z3116,(R Z4124 u112 112)⟩,⟨(R Z1070 u93 93),(R (R Z2193 u47 47) u59 59),Z3539,(R Z1070 u93 93)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1154 u31 31) u55 55),Z2253,Z3639⟩,⟨(R u72 Z403 72),Z1369,(R (R Z2616 u55 55) u59 59),(R Z3928 u103 103)⟩,⟨Z619,Z1650,(R (R Z2883 u55 55) u64 64),Z4042⟩,⟨(R u82 Z909 82),(R u98 Z1950 98),(R u61 Z3185 61),Z4158⟩⟩,⟨⟨(R u72 Z172 72),(R u72 Z1211 72),Z2306,Z3724⟩,⟨(R u65 Z447 65),Z1421,(R Z2646 u123 123),Z3951⟩,⟨Z694,(R u98 Z1739 98),Z2947,(R Z4061 u93 93)⟩,⟨Z960,Z2064,Z3324,Z960⟩⟩,⟨⟨(R u65 Z231 65),Z1235,Z2342,Z3793⟩,⟨Z525,Z1442,Z2697,(R Z3974 u79 79)⟩,⟨Z735,(R u98 Z1826 98),(R Z3016 u126 126),(R Z4107 u103 103)⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3465,(R u82 Z1007 82)⟩⟩,⟨⟨Z314,(R u82 Z1316 82),Z2488,Z3858⟩,⟨Z590,Z1513,Z2789,Z4006⟩,⟨(R u72 Z817 72),(R (R Z1900 u97 97) u103 103),(R Z3120 u123 123),Z4131⟩,⟨(R u18 Z1081 18),Z2198,Z3553,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1179 u95 95),Z2265,Z3670⟩,⟨(R u1 Z408 1),(R (R Z1390 u95 95) u123 123),Z2623,Z3933⟩,⟨Z630,(R Z1655 u95 95),Z2904,Z4048⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1979 u47 47) u55 55),(R Z3203 u64 64),Z4163⟩⟩,⟨⟨(R u72 Z184 72),Z1215,Z2317,Z3760⟩,⟨Z455,Z1426,Z2654,Z3957⟩,⟨Z702,Z1752,(R (R Z2960 u123 123) u125 125),(R Z4067 u103 103)⟩,⟨Z964,Z2096,Z3333,Z964⟩⟩,⟨⟨(R u65 Z238 65),Z1264,Z2354,Z3816⟩,⟨Z541,(R u61 Z1456 61),Z2738,(R Z3979 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1836 98),(R (R Z3093 u59 59) u64 64),(R Z4111 u103 103)⟩,⟨(R u82 Z1012 82),(R u98 Z2158 98),Z3493,(R u82 Z1012 82)⟩⟩,⟨⟨Z320,(R u82 Z1325 82),(R Z2538 u97 97),Z3864⟩,⟨Z600,Z1538,(R Z2805 u126 126),Z4014⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),(R u63 (R u61 Z3125 61) 63),(R Z4136 u112 112)⟩,⟨(R u82 Z1107 82),(R Z2219 u123 123),Z3577,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1119 82),Z2228,Z3616⟩,⟨(R u72 Z386 72),(R u82 Z1334 82),(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z612,Z1617,(R u127 Z2847 127),(R Z4034 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),(R u63 (R u61 Z3137 61) 63),Z4148⟩⟩,⟨⟨(R u65 Z126 65),Z1186,Z2276,Z3688⟩,⟨(R u1 Z424 1),Z1398,Z2633,(R Z3939 u126 126)⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),Z2910,(R Z4054 u93 93)⟩,⟨Z938,Z2013,(R u127 Z3295 127),Z938⟩⟩,⟨⟨(R u1 Z207 1),Z1223,(R Z2327 u125 125),Z3769⟩,⟨Z512,Z1432,Z2679,(R Z3964 u79 79)⟩,⟨Z716,Z1792,Z2978,(R Z4078 u126 126)⟩,⟨(R u18 Z981 18),(R Z2112 u97 97),Z3439,(R u18 Z981 18)⟩⟩,⟨⟨Z281,(R u18 Z1290 18),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3830⟩,⟨Z554,Z1500,(R Z2750 u125 125),(R Z3986 u93 93)⟩,⟨Z784,(R u98 Z1841 98),Z3111,Z4120⟩,⟨Z1052,Z2170,Z3517,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1135,Z2240,Z3620⟩,⟨(R u72 Z400 72),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨Z616,Z1643,Z2875,Z4039⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),(R u61 Z3182 61),Z4154⟩⟩,⟨⟨(R u65 Z130 65),Z1197,(R u61 Z2296 61),Z3719⟩,⟨(R u65 Z441 65),Z1407,(R Z2642 u123 123),Z3946⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1735 98),(R u61 Z2919 61),(R Z4058 u93 93)⟩,⟨Z950,(R u72 Z2053 72),Z3317,Z950⟩⟩,⟨⟨(R u65 Z225 65),(R u72 Z1227 72),Z2333,Z3789⟩,⟨Z520,Z1438,Z2691,(R Z3970 u79 79)⟩,⟨Z721,(R u34 Z1800 34),Z2995,(R Z4104 u103 103)⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3462,(R u82 Z997 82)⟩⟩,⟨⟨(R u72 Z288 72),(R u18 Z1303 18),(R (R Z2458 u47 47) u64 64),Z3848⟩,⟨(R Z564 u79 79),Z1504,Z2776,Z3998⟩,⟨Z796,Z1886,Z3117,Z4127⟩,⟨(R Z1074 u93 93),(R (R Z2195 u47 47) u59 59),Z3540,(R Z1074 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1155 u31 31) u55 55),Z2257,Z3641⟩,⟨(R u72 Z404 72),Z1370,(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨Z620,Z1651,(R (R Z2884 u55 55) u64 64),Z4043⟩,⟨(R u82 Z910 82),Z1955,(R u61 Z3186 61),Z4159⟩⟩,⟨⟨(R u72 Z174 72),Z1212,Z2307,Z3745⟩,⟨(R u65 Z449 65),Z1423,Z2647,(R Z3952 u112 112)⟩,⟨Z695,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2948,(R Z4062 u93 93)⟩,⟨Z961,Z2068,Z3325,Z961⟩⟩,⟨⟨(R u65 Z232 65),Z1236,Z2343,Z3794⟩,⟨Z529,Z1444,Z2699,(R Z3975 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1827 98),(R Z3017 u126 126),(R Z4108 u103 103)⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3467,(R u82 Z1008 82)⟩⟩,⟨⟨Z315,(R u82 Z1319 82),Z2513,Z3860⟩,⟨Z594,Z1514,Z2795,Z4008⟩,⟨(R u72 Z820 72),(R (R Z1901 u97 97) u103 103),(R Z3121 u123 123),(R Z4132 u126 126)⟩,⟨(R u18 Z1087 18),Z2203,Z3559,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1180 u95 95),Z2269,Z3680⟩,⟨(R u1 Z411 1),(R (R Z1392 u95 95) u123 123),Z2624,Z3934⟩,⟨Z632,(R Z1656 u95 95),Z2906,(R Z4049 u126 126)⟩,⟨Z917,(R (R Z1982 u47 47) u55 55),(R u127 Z3250 127),(R Z4164 u126 126)⟩⟩,⟨⟨(R u72 Z185 72),(R u72 Z1216 72),Z2320,Z3761⟩,⟨Z486,Z1427,Z2656,Z3958⟩,⟨Z703,Z1763,(R (R Z2961 u123 123) u125 125),Z4069⟩,⟨Z966,Z2102,Z3335,Z966⟩⟩,⟨⟨(R u65 Z239 65),Z1265,Z2362,Z3823⟩,⟨Z542,(R u61 Z1457 61),Z2739,(R (R Z3980 u79 79) u126 126)⟩,⟨Z777,(R u98 Z1837 98),(R (R Z3094 u59 59) u64 64),(R Z4112 u103 103)⟩,⟨Z1021,(R u98 Z2160 98),Z3495,Z1021⟩⟩,⟨⟨(R u72 Z329 72),(R u82 Z1328 82),(R Z2539 u97 97),Z3866⟩,⟨Z601,Z1540,(R u127 Z2834 127),(R Z4015 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),(R u63 (R u61 Z3126 61) 63),(R Z4137 u112 112)⟩,⟨(R u82 Z1109 82),(R Z2221 u123 123),Z3578,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1120 82),Z2229,Z3617⟩,⟨(R u72 Z388 72),Z1341,(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨Z613,(R (R Z1629 u31 31) u64 64),(R u127 Z2850 127),Z4035⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R u63 (R u61 Z3138 61) 63),Z4150⟩⟩,⟨⟨(R u65 Z127 65),Z1187,(R u61 Z2284 61),Z3697⟩,⟨(R u1 Z426 1),Z1401,Z2636,(R Z3940 u79 79)⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 (R u1 Z1669 1) 34),Z2911,(R Z4055 u93 93)⟩,⟨Z941,Z2014,(R u127 Z3297 127),Z941⟩⟩,⟨⟨(R u1 Z211 1),(R u72 Z1224 72),(R Z2328 u125 125),Z3774⟩,⟨Z513,Z1433,Z2681,(R (R Z3965 u79 79) u93 93)⟩,⟨Z718,(R (R Z1794 u97 97) u103 103),Z2981,(R Z4079 u103 103)⟩,⟨(R u18 Z982 18),(R u34 Z2122 34),Z3445,(R u18 Z982 18)⟩⟩,⟨⟨Z282,(R u18 Z1297 18),Z2446,Z3831⟩,⟨Z558,Z1501,(R Z2751 u125 125),Z3988⟩,⟨Z787,Z1850,Z3113,Z4122⟩,⟨Z1053,Z2179,Z3524,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1151 u31 31) u55 55),Z2242,Z3632⟩,⟨(R u72 Z401 72),(R (R Z1366 u31 31) u59 59),Z2594,(R Z3924 u93 93)⟩,⟨Z617,Z1645,(R (R Z2880 u55 55) u64 64),Z4040⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R u61 Z3183 61),Z4156⟩⟩,⟨⟨Z139,Z1200,Z2303,Z3721⟩,⟨(R u65 Z443 65),Z1412,(R Z2644 u123 123),(R Z3949 u103 103)⟩,⟨Z671,(R u98 Z1736 98),(R u61 Z2931 61),(R Z4059 u93 93)⟩,⟨Z951,(R u72 Z2056 72),Z3318,Z951⟩⟩,⟨⟨(R u65 Z226 65),(R u72 Z1228 72),Z2339,Z3791⟩,⟨Z522,Z1439,Z2693,(R Z3971 u79 79)⟩,⟨Z722,(R u34 Z1811 34),Z3001,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u82 Z998 82),(R u34 Z2135 34),Z3463,(R u82 Z998 82)⟩⟩,⟨⟨Z293,(R u18 Z1305 18),(R (R Z2459 u47 47) u64 64),Z3849⟩,⟨Z565,Z1510,Z2782,(R Z4000 u112 112)⟩,⟨(R u72 Z814 72),Z1887,(R Z3118 u123 123),Z4128⟩,⟨Z1076,(R (R Z2196 u47 47) u59 59),Z3542,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1177 u95 95),Z2258,Z3661⟩,⟨(R u72 Z405 72),Z1381,(R (R Z2620 u55 55) u59 59),Z3930⟩,⟨Z621,(R Z1653 u95 95),Z2900,Z4045⟩,⟨(R u82 Z912 82),Z1959,(R u61 Z3187 61),Z4160⟩⟩,⟨⟨Z175,Z1213,Z2313,Z3756⟩,⟨(R u65 Z450 65),Z1424,Z2652,Z3955⟩,⟨Z698,Z1746,Z2958,(R Z4063 u93 93)⟩,⟨Z962,Z2089,Z3327,Z962⟩⟩,⟨⟨(R u65 Z233 65),Z1247,Z2344,Z3799⟩,⟨Z530,Z1446,Z2700,(R Z3976 u79 79)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1828 98),Z3071,(R Z4109 u103 103)⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3488,(R u82 Z1009 82)⟩⟩,⟨⟨Z317,(R u82 Z1322 82),Z2525,Z3861⟩,⟨Z595,Z1515,(R Z2801 u126 126),Z4010⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,(R Z3122 u123 123),(R Z4134 u112 112)⟩,⟨(R u18 Z1089 18),Z2205,Z3572,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1181 u95 95),(R Z2270 u112 112),Z3683⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),Z2626,Z3936⟩,⟨Z634,(R Z1657 u95 95),Z2907,(R Z4050 u93 93)⟩,⟨Z926,(R (R Z1983 u47 47) u55 55),(R u127 Z3251 127),(R Z4166 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),Z1217,(R Z2323 u125 125),Z3762⟩,⟨Z497,Z1428,Z2670,Z3959⟩,⟨Z704,Z1780,(R (R Z2964 u123 123) u125 125),(R Z4070 u112 112)⟩,⟨Z967,Z2103,Z3337,Z967⟩⟩,⟨⟨Z244,Z1277,Z2364,Z3826⟩,⟨Z546,(R u61 Z1465 61),Z2745,Z3983⟩,⟨Z780,(R u98 Z1838 98),(R (R Z3096 u59 59) u64 64),(R (R Z4113 u103 103) u126 126)⟩,⟨Z1023,(R u98 Z2161 98),Z3496,Z1023⟩⟩,⟨⟨(R u72 Z332 72),(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨Z605,(R (R Z1548 u93 93) u126 126),(R u127 Z2837 127),(R Z4016 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),(R u63 (R u61 Z3127 61) 63),(R Z4139 u112 112)⟩,⟨(R u82 Z1113 82),(R Z2222 u123 123),Z3579,(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
