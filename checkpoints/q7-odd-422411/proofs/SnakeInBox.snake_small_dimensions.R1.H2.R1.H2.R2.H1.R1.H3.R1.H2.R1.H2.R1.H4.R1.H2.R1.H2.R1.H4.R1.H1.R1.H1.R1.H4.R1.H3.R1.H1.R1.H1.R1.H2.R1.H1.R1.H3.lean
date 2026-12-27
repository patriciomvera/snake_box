import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2538691 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133052584837166) (lf 141838208024582) (lf 141838208024582)) (lf 56628540137479) (lf 15638012041) (lf 1990771)) (node (node (lf 25840603766799) (lf 136355548954736) (lf 25840603766799) (lf 25840603766799)) (lf 97318524510375) (lf 8265082710607389065360) (lf 1139544861982818492)) (node (lf 17044108140563) (lf 31339772698647) (lf 123709622509721) (lf 3506497)) (node (lf 102815008776331) (lf 106115557187741) (lf 123709890961617) (lf 3539325))) (node (node (node (lf 13355786375) (lf 123157785346106) (lf 13355786375) (lf 13355786375)) (lf 3288670217) (lf 14027432139) (lf 13724936103172250435636)) (node (lf 113811198697611) (lf 97318524526737) (lf 1089988771796639890) (lf 3178773)) (node (lf 118208171548823) (lf 66524816023605) (lf 1558296054712582170) (lf 3408215)) (node (lf 121506572181645) (lf 1581121) (lf 15638257863) (lf 138548129792016))) (node (node (node (lf 1138699) (lf 119860592590926) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 114912858300615) (lf 1990887)) (node (lf 936845489248256136) (lf 1466419) (lf 16443482325) (lf 3178789)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 68725718605853) (lf 3539297)) (node (lf 10671571086) (lf 1745101) (lf 1117024664621220008) (lf 95667980976156))) (node (node (node (lf 11476885643) (lf 1785946) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 123709085573325) (lf 16712016089)) (node (lf 12013756563) (lf 4094107701) (lf 14430036119) (lf 3506487)) (node (lf 50031738724379) (lf 35738222026797) (lf 139103322218709) (lf 3309941)) (node (lf 35736342732817) (lf 1035945575462789254) (lf 1648379043114500142) (lf 113260301500446)))) (node (node (node (node (lf 9799024774) (lf 113261912113206) (lf 9799024774) (lf 9799024774)) (lf 127005338443943) (lf 120410416455883) (lf 1666395641519685682)) (node (lf 43433863667727) (lf 792729753094504590) (lf 63227757764691) (lf 3219847)) (node (lf 30238650327059) (lf 1396146124410372118) (lf 136904298930389) (lf 3195205)) (node (lf 120409073868939) (lf 103916399599773) (lf 15101296848) (lf 86871082516496))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 14832771277) (lf 134706483601589)) (node (lf 113811198828687) (lf 132503030849705) (lf 6241820755) (lf 3375385)) (node (lf 118208171532435) (lf 101717107974297) (lf 121510733373595) (lf 3359067)) (node (lf 990895282651873428) (lf 1441187618913386528) (lf 1044962122311188646) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 131955220676686) (lf 2885804043) (lf 2885804043)) (lf 102266125508746) (lf 114363102478534) (lf 1892535)) (node (lf 1812111379) (lf 63225610002451) (lf 1761367) (lf 3326245)) (node (lf 972861642219094152) (lf 1414162721943142426) (lf 53332555702301) (lf 3211625)) (node (lf 18144022470673) (lf 56630687948871) (lf 139104396091597) (lf 113260167282716))) (node (node (node (lf 24740957921293) (lf 126458870415456) (lf 24740957921293) (lf 24740957921293)) (lf 12684992653) (lf 132505178595529) (lf 2072701)) (node (lf 1220629) (lf 12416622771) (lf 53332287348809) (lf 3277113)) (node (lf 50031738740763) (lf 68723570860085) (lf 139103322218653) (lf 3408249)) (node (lf 53328528744465) (lf 7047094345) (lf 7584161873) (lf 1294366)))) (node (node (node (node (lf 1543626759) (lf 126456051843126) (lf 1543626759) (lf 1543626759)) (lf 127005338427527) (lf 113263389532298) (lf 16309313715)) (node (lf 87420906365063) (lf 96218677297294) (lf 12470512453668838203410) (lf 3293443)) (node (lf 47832447049751) (lf 1515577) (lf 123709622395033) (lf 3342661)) (node (lf 8043618172539877081226) (lf 139101174472885) (lf 1884387) (lf 113259361976336))) (node (node (node (lf 84122371432583) (lf 119859653066816) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 15906480269) (lf 139104664330421)) (node (lf 44533509398543) (lf 106114751766673) (lf 7852433429) (lf 3440925)) (node (lf 6715326495144419672198) (lf 136902151184565) (lf 120960977617050) (lf 3539291)) (node (lf 1302559) (lf 106115490054320) (lf 136905372803303) (lf 117657945423896))) (node (node (node (lf 5033517067) (lf 119861129461846) (lf 5033517067) (lf 5033517067)) (lf 3020251149) (lf 113813011087502) (lf 66528305946681)) (node (lf 5570256915) (lf 102816485367955) (lf 1540279456911376406) (lf 3162411)) (node (lf 972878684850651272) (lf 846779546229620890) (lf 123709890977997) (lf 3342701)) (node (lf 35736342749209) (lf 113812943986823) (lf 131957301805228) (lf 126454307012636))) (node (node (node (lf 112710479093899) (lf 138553498501216) (lf 112710479093899) (lf 112710479093899)) (lf 26941189349415) (lf 132505178595473) (lf 1711436585126035516)) (node (lf 117108257235091) (lf 12685090997) (lf 66526426882073) (lf 3440955)) (node (lf 120407194837147) (lf 35738221977629) (lf 8265136760400524181660) (lf 3539321)) (node (lf 1417385) (lf 14564270279) (lf 132507057856689) (lf 105564793733166)))) (node (node (node (node (lf 4764917767) (lf 105565599039546) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 6241787981) (lf 68727597867123)) (node (lf 113810124972175) (lf 35737416572945) (lf 120410819158163) (lf 3514795)) (node (lf 100615582834835) (lf 35737953558553) (lf 9150562459341049888920) (lf 3293515)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 7047274567) (lf 126453501706256))) (node (node (node (lf 110512261177481) (lf 131954281152576) (lf 110512261177481) (lf 110512261177481)) (lf 15637749897) (lf 5436465167) (lf 2040051)) (node (lf 792713258540826760) (lf 132504104607913) (lf 14295916693) (lf 3408159)) (node (lf 7896026205551489900678) (lf 136902151184537) (lf 53332555817045) (lf 3408225)) (node (lf 1288046537603203086) (lf 630857) (lf 136905372803241) (lf 1245208))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 62128917192781) (lf 1693419987324829752)) (node (lf 14161191059) (lf 837769598330101906) (lf 119311441649815) (lf 3309875)) (node (lf 32437673631771) (lf 846779546229620890) (lf 121510733455517) (lf 3391859)) (node (lf 53330676293663) (lf 118211393151111) (lf 925743) (lf 138548935098396))) (node (node (node (lf 918828892453707914) (lf 1966192) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719375) (lf 132506252353737) (lf 139104597410012)) (node (lf 117108525703317) (lf 16443220149) (lf 136903762043093) (lf 3350935)) (node (lf 120407060603019) (lf 68723570745373) (lf 1585320401323098192) (lf 3391869)) (node (lf 1368103) (lf 15638077641) (lf 132506990739632) (lf 123156980039726))))) (node (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (lf 10847144907794660253702) (lf 8560262142083443769480) (lf 64329148424243)) (node (node (lf 43432789811215) (lf 138555109113976) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510351) (lf 8855378520966094717072) (lf 3162371)) (node (lf 30238650343447) (lf 1396146674501828646) (lf 136903762043081) (lf 3522881)) (node (lf 120407194820747) (lf 139101174472891) (lf 123709823844560) (lf 3383707))) (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 14832738507) (lf 139104933028083)) (node (lf 96217938911367) (lf 132503030849709) (lf 1089990970819895442) (lf 3277077)) (node (lf 100615582834823) (lf 66524816023593) (lf 1558295504352788506) (lf 3424599)) (node (lf 121508719730837) (lf 35738222010417) (lf 15638257831) (lf 85772107743256))) (node (node (node (lf 1006739467) (lf 123159127523406) (lf 1006739467) (lf 1006739467)) (lf 102816082649227) (lf 114912858300559) (lf 1990871)) (node (lf 936845489248239752) (lf 63225610018867) (lf 14832803989) (lf 3195173)) (node (lf 84628054252200188107210760) (lf 1414163272303001642) (lf 68725987057749) (lf 3162467)) (node (lf 10671538318) (lf 14228750536) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 13624369291) (lf 131956025983066) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 132505178595533) (lf 16712016057)) (node (lf 14161240211) (lf 3825639445) (lf 972895731106496662) (lf 3522871)) (node (lf 32437673615379) (lf 35738222026781) (lf 123709890928797) (lf 3342709)) (node (lf 53328528777233) (lf 1646665) (lf 1974385) (lf 119857371365406)))) (node (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 113813212455051) (lf 1666395090623021106)) (node (lf 81605370723237347941498886) (lf 96768768688294) (lf 63228026200147) (lf 3227907)) (node (lf 47830836371475) (lf 12282388647) (lf 123709622493337) (lf 3227973)) (node (lf 6862900449933387776138) (lf 139100906021037) (lf 15101264080) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 138550948364346) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 15906513101) (lf 139104933028053)) (node (lf 7600770206283894702214) (lf 106114751783057) (lf 7852433491) (lf 3490073)) (node (lf 100615985488007) (lf 136901614297269) (lf 120410684874907) (lf 3391835)) (node (lf 990895282651873420) (lf 1441187618644951072) (lf 1908841) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 133054732320846) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 936862535504150670) (lf 1761463)) (node (lf 3422724115) (lf 11289920813158069854226) (lf 1540279456911474758) (lf 3162407)) (node (lf 972878684850667668) (lf 103916399648939) (lf 68725987057693) (lf 3309929)) (node (lf 35736342749213) (lf 12027736546106405347334) (lf 139104396091565) (lf 117658213859356))) (node (node (node (lf 42333143965709) (lf 1835104) (lf 42333143965709) (lf 42333143965709)) (lf 15906349229) (lf 114912858284177) (lf 1711436585663037532)) (node (lf 10182981059645284720658) (lf 12685058227) (lf 66526963769431) (lf 3326265)) (node (lf 87421711769747) (lf 33539064438813) (lf 139103053717661) (lf 3424633)) (node (lf 53330676293657) (lf 5436416009) (lf 7584161841) (lf 131951999451166)))) (node (node (node (node (lf 2617368583) (lf 1490998) (lf 2617368583) (lf 2617368583)) (lf 1035923583082487942) (lf 119860459298954) (lf 16309182643)) (node (lf 96216999387271) (lf 1450033) (lf 120410953392339) (lf 3326211)) (node (lf 47832446984199) (lf 35737953558581) (lf 136904298930329) (lf 3162439)) (node (lf 51129237069845) (lf 106115557073053) (lf 16242229475) (lf 117657408552976))) (node (node (node (lf 110511187370119) (lf 123158187999296) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 1695823) (lf 1135043461982863540)) (node (lf 114908697059469) (lf 132504104607917) (lf 14564368595) (lf 3490077)) (node (lf 7895918115861830975622) (lf 136901614280857) (lf 120960977551514) (lf 3244381)) (node (lf 1288047087694594070) (lf 12953551032) (lf 132506789404873) (lf 119856968712216))) (node (node (node (lf 9597722763) (lf 123159664394326) (lf 9597722763) (lf 9597722763)) (lf 7315234859) (lf 1712209) (lf 1693419988130267224)) (node (lf 10134659219) (lf 133603213615283) (lf 1540278906820018198) (lf 3326251)) (node (lf 1269787) (lf 103366643826858) (lf 139103322218715) (lf 3162479)) (node (lf 53328528793625) (lf 118210990497927) (lf 138554371571884) (lf 1277980))) (node (node (node (lf 95118293082253) (lf 1884262) (lf 95118293082253) (lf 95118293082253)) (lf 3288719403) (lf 132506252353741) (lf 139104664527069)) (node (lf 99516339626131) (lf 12416622741) (lf 66526963769417) (lf 3506491)) (node (lf 102814874558611) (lf 68723839311925) (lf 9298154428528259072156) (lf 3187075)) (node (lf 1482921) (lf 15638012103) (lf 132507057660081) (lf 113261375242286)))) (node (node (node (node (lf 4765048839) (lf 113262180548666) (lf 4765048839) (lf 4765048839)) (lf 3825541159) (lf 5436448781) (lf 66528306159701)) (node (lf 113811198713999) (lf 62126769446929) (lf 120410953375891) (lf 3547567)) (node (lf 118207768879251) (lf 66524816023607) (lf 1794139) (lf 3342667)) (node (lf 85837127663781805736230924) (lf 139100905906333) (lf 7047274535) (lf 1179664))) (node (node (node (lf 110512261243017) (lf 136352327729216) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 5302214727) (lf 2040039)) (node (lf 936828446616682632) (lf 132504104607889) (lf 14832836821) (lf 3440927)) (node (lf 7896026205551422750854) (lf 136901614182553) (lf 53332555817037) (lf 3440993)) (node (lf 87421510402190) (lf 178126521466952) (lf 132506789159081) (lf 131951596797976))) (node (node (node (lf 10403045515) (lf 136353804124246) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 53331750395921) (lf 16712114409)) (node (lf 10403111059) (lf 1089971177462849682) (lf 14430134471) (lf 3359031)) (node (lf 50029859676187) (lf 102816283967642) (lf 139103053766861) (lf 3424627)) (node (lf 18143888220177) (lf 127007486173319) (lf 843855) (lf 100066161770526))) (node (node (node (lf 1171471) (lf 1982578) (lf 1171471) (lf 1171471)) (lf 3154468903) (lf 123709085524113) (lf 139104597409980)) (node (lf 954862087250813074) (lf 16443154581) (lf 119311441764505) (lf 3375425)) (node (lf 120409073885339) (lf 95509714816837451367415836) (lf 1585320401323098144) (lf 3416479)) (node (lf 30239724216359) (lf 14027399305) (lf 132506990543024) (lf 126455514972206))))) (node (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 1663051) (lf 1666395641519816786)) (node (lf 43433863553039) (lf 97318524477583) (lf 8855446076609772716176) (lf 3187075)) (node (lf 47830836387863) (lf 1396146674501828630) (lf 119311441666201) (lf 3547567)) (node (lf 120409073901723) (lf 103916399665309) (lf 123709823844560) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 1523770) (lf 11208351879) (lf 11208351879)) (lf 7046766601) (lf 15906480331) (lf 139104664576213)) (node (lf 113810124955783) (lf 106114751783081) (lf 1089990970954113170) (lf 3326229)) (node (lf 118207768879239) (lf 66524816023577) (lf 121510733439179) (lf 3490135)) (node (lf 846763051944411276) (lf 1441187618913452080) (lf 128108608413863) (lf 86871619387416))) (node (node (node (lf 2885787659) (lf 126457662455886) (lf 2885787659) (lf 2885787659)) (lf 102266259734699) (lf 114912858267791) (lf 1990839)) (node (lf 1204243) (lf 63225878454323) (lf 16443416725) (lf 3260709)) (node (lf 101715094462601) (lf 1414163272303001626) (lf 53332555767837) (lf 3228003)) (node (lf 87421510402190) (lf 1630279) (lf 68726792233005) (lf 102265050841116))) (node (node (node (lf 13624500363) (lf 136354072559706) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 114912858316945) (lf 136905641238745)) (node (lf 14161436819) (lf 7852204085) (lf 1777753) (lf 3178809)) (node (lf 32437673615371) (lf 68723839311931) (lf 139103322218701) (lf 3252619)) (node (lf 53330676293661) (lf 5436416071) (lf 7584194665) (lf 123155906297886)))) (node (node (node (node (lf 1006706695) (lf 119858981978166) (lf 1006706695) (lf 1006706695)) (lf 100617059360903) (lf 120410282221707) (lf 16443662547)) (node (lf 87420906365067) (lf 96768768688270) (lf 63228026216531) (lf 3260675)) (node (lf 30238650327047) (lf 12282290327) (lf 136903762026649) (lf 3260741)) (node (lf 8043492070650799079562) (lf 139100906021021) (lf 123709823844560) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 113262583201856) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 14027432077) (lf 139104933028021)) (node (lf 7600842263877932630150) (lf 132504104607919) (lf 7852499029) (lf 3522841)) (node (lf 118208171532423) (lf 106115288719529) (lf 120960977617098) (lf 3440987)) (node (lf 8117414155484147122316) (lf 106115557171377) (lf 66528037642343) (lf 105563317338136))) (node (node (node (lf 2885902347) (lf 136353267253326) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 114363102478478) (lf 1117025763931635894)) (node (lf 1812127763) (lf 11289920815357093109778) (lf 12617969311018801217558) (lf 3211559)) (node (lf 7969822186296669536392) (lf 103916399583387) (lf 105181121517887267174711324) (lf 3244397)) (node (lf 53328528793629) (lf 118211393167559) (lf 139104127393965) (lf 119857237147676))) (node (node (node (lf 86321394720907) (lf 131956428636256) (lf 86321394720907) (lf 86321394720907)) (lf 15906218125) (lf 132506252353743) (lf 1711436585663037500)) (node (lf 10182981059645553156114) (lf 12148170901) (lf 53332287348761) (lf 3359035)) (node (lf 87421711769739) (lf 68723570860077) (lf 139103053652125) (lf 3449251)) (node (lf 53330676293649) (lf 7047028745) (lf 7583965233) (lf 136350046027806)))) (node (node (node (node (lf 4764852231) (lf 136351656640566) (lf 4764852231) (lf 4764852231)) (lf 1035927981128999046) (lf 5436448843) (lf 1099011914909499570)) (node (lf 113809185431687) (lf 35737416622097) (lf 118211795902611) (lf 3350935)) (node (lf 84022336846697872777953286) (lf 66524279136309) (lf 136903761928345) (lf 3211591)) (node (lf 51131384569877) (lf 139101174472877) (lf 1982691) (lf 119856431841296))) (node (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 5436465227) (lf 1117027414004367540)) (node (lf 97316511015049) (lf 132503030833297) (lf 14832804051) (lf 3522845)) (node (lf 7896026205551489900690) (lf 106115288604825) (lf 120410617757850) (lf 3318163)) (node (lf 1288047087694594062) (lf 12953551024) (lf 132506789404841) (lf 123155503644696))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (lf 4094042157) (lf 53331750412361) (lf 1693419988130267192)) (node (lf 10403094675) (lf 102816619585683) (lf 14564384979) (lf 3211569)) (node (lf 17044376608787) (lf 103366643826842) (lf 123709890977949) (lf 3285391)) (node (lf 35736342749201) (lf 127007083520135) (lf 925799) (lf 131951865233436))) (node (node (node (lf 112710479126669) (lf 131956831289446) (lf 112710479126669) (lf 112710479126669)) (lf 26941189316623) (lf 123709085556881) (lf 139104664395965)) (node (lf 117110136283283) (lf 16443187381) (lf 66526963769369) (lf 3522875)) (node (lf 120407060603027) (lf 68723839311917) (lf 9298167940976408625308) (lf 3219847)) (node (lf 1482925) (lf 13490512009) (lf 132506789224625) (lf 117659421818926)))) (node (node (node (node (lf 9597689991) (lf 117660227125306) (lf 9597689991) (lf 9597689991)) (lf 7046766631) (lf 7315628109) (lf 68727329415253)) (node (lf 96217938911371) (lf 91882494582086001678942224) (lf 133605361344659) (lf 3383707)) (node (lf 87421443301511) (lf 66524279136297) (lf 1558296054712647754) (lf 3277139)) (node (lf 121506572230805) (lf 7084401006900703232156) (lf 6913024071) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 138551351017536) (lf 900812294115631238) (lf 900812294115631238)) (lf 1342097980676988938) (lf 5302214671) (lf 2040023)) (node (lf 7674638247921714299016) (lf 7084346957107568115856) (lf 16443449557) (lf 3490079)) (node (lf 1253401) (lf 9150449853405433594024) (lf 68725987057755) (lf 3490145)) (node (lf 87421510402190) (lf 1679561) (lf 1117024664621465768) (lf 136349643374616))) (node (node (node (lf 11476787339) (lf 123159932829786) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 53331750363153) (lf 16712114393)) (node (lf 12013723795) (lf 1482805) (lf 118211661586583) (lf 3408183)) (node (lf 50029725442067) (lf 1548349) (lf 121510733389981) (lf 3506547)) (node (lf 35736342732825) (lf 963883583378350214) (lf 843823) (lf 102265185058846))) (node (node (node (lf 17043571204107) (lf 2031736) (lf 17043571204107) (lf 17043571204107)) (lf 3154468879) (lf 132505178546321) (lf 139104597278908)) (node (lf 954862087519248530) (lf 9002857885867424759956) (lf 123709622509769) (lf 3408193)) (node (lf 102815008776339) (lf 106115557187765) (lf 1585320401323032608) (lf 3441021)) (node (lf 56628540153895) (lf 15638143177) (lf 132506722107568) (lf 1425454))))) (node (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 1486230763086635018) (lf 1666395641519816754)) (node (lf 25840603750407) (lf 96218744414351) (lf 1728595) (lf 3195139)) (node (lf 47832447000599) (lf 1396146674501730326) (lf 136903762043033) (lf 3178821)) (node (lf 120409073868947) (lf 139100906021045) (lf 15101296856) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 13758980237) (lf 139104664576181)) (node (lf 113811198697607) (lf 97318524493969) (lf 1744981) (lf 3211543)) (node (lf 100615985488019) (lf 94300641436780481642561560) (lf 121510733439131) (lf 3539287)) (node (lf 990878240020267148) (lf 1441187618913452064) (lf 15503777959) (lf 95667712540696))) (node (node (node (lf 1812062219) (lf 1687630) (lf 1812062219) (lf 1812062219)) (lf 95669055742090) (lf 113813078204559) (lf 1892567)) (node (lf 1543675923) (lf 63225878470707) (lf 9003002018649834406036) (lf 3309861)) (node (lf 828746454143238280) (lf 1414163272302936090) (lf 68725987057741) (lf 3342691)) (node (lf 18144022470681) (lf 47834058006599) (lf 1639371844329504812) (lf 105563585773596))) (node (node (node (lf 15944059559947) (lf 138553095848026) (lf 15944059559947) (lf 15944059559947)) (lf 15906250925) (lf 123709085573321) (lf 1121530463204868280)) (node (lf 7748434236364146507923) (lf 4094074901) (lf 53332287348821) (lf 3211577)) (node (lf 50029859659787) (lf 33539064504349) (lf 123709890863261) (lf 3375481)) (node (lf 35736342700049) (lf 5973352521) (lf 7584194641) (lf 126454441230366)))) (node (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 120410416439435) (lf 16443662515)) (node (lf 113809185431691) (lf 96768768655502) (lf 63227757748243) (lf 3285391)) (node (lf 47830836371463) (lf 828762948696850582) (lf 136904298930377) (lf 3293509)) (node (lf 8043618171440365453450) (lf 106115557138589) (lf 23757373539) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 117660629778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416589993) (lf 15906611405) (lf 136905641074869)) (node (lf 1187857) (lf 132503030849681) (lf 6241820693) (lf 3391773)) (node (lf 118209782210711) (lf 106115288703129) (lf 990912328639266970) (lf 3490139)) (node (lf 990895282651824268) (lf 106115490054320) (lf 13282160193960348811304) (lf 113259898847256))) (node (node (node (lf 5033385995) (lf 138552290541646) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 114363102445710) (lf 2039929)) (node (lf 3422773267) (lf 102816619602099) (lf 1540279456911474710) (lf 3326247)) (node (lf 972878684850667656) (lf 102816351084699) (lf 123709890978005) (lf 3309933)) (node (lf 18144022437905) (lf 127007486189767) (lf 138554573168844) (lf 123155772080156))) (node (node (node (lf 112709673787531) (lf 136354475212896) (lf 112709673787531) (lf 112709673787531)) (lf 1433647) (lf 123709085573265) (lf 1711436585662906428)) (node (lf 86321931657363) (lf 16443154611) (lf 66526426882121) (lf 3391803)) (node (lf 102815008792731) (lf 68723570860061) (lf 9298167940976811344076) (lf 3506553)) (node (lf 160532187676712) (lf 14027399367) (lf 132507057856721) (lf 138549069316126)))) (node (node (node (node (lf 2617434119) (lf 138550679928886) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 7315497035) (lf 2007157)) (node (lf 96217938927759) (lf 35737416605713) (lf 133605361361107) (lf 3449251)) (node (lf 87421443301523) (lf 35737953558569) (lf 9150593986187843240136) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 1892455) (lf 123154966773776))) (node (node (node (lf 110511187435657) (lf 1572928) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 44535523106831) (lf 1135043461982617780)) (node (lf 114908697059465) (lf 106114751733905) (lf 16443416787) (lf 3359007)) (node (lf 7896026202252887867526) (lf 136902151184553) (lf 1810525) (lf 3375457)) (node (lf 1288047087694561294) (lf 12953518256) (lf 136905372803273) (lf 126454038577176))) (node (node (node (lf 11476770955) (lf 1753174) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 53331750412305) (lf 1693419988130136120)) (node (lf 12013707411) (lf 133603213598867) (lf 14564384967) (lf 3162419)) (node (lf 17044376608779) (lf 103366643761306) (lf 139103053766869) (lf 3359091)) (node (lf 53328528793617) (lf 127008023109831) (lf 925775) (lf 136349911810076))) (node (node (node (lf 918828891648401546) (lf 136354877866086) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288719399) (lf 132505178579089) (lf 139104127525053)) (node (lf 99516339658901) (lf 12685058197) (lf 123709622509781) (lf 3277117)) (node (lf 102814874558603) (lf 68723839311901) (lf 1843297) (lf 3375485)) (node (lf 12081004712) (lf 14564335817) (lf 132506990739664) (lf 119858445107246)))) (node (node (node (node (lf 11208302727) (lf 119859250413626) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 7315496973) (lf 13724936101522781667380)) (node (lf 113810124955787) (lf 106114751783085) (lf 981902380739747986) (lf 3244303)) (node (lf 100615985504407) (lf 66524279136281) (lf 1558296054712647706) (lf 3359063)) (node (lf 103914386186381) (lf 9298010295745849426076) (lf 6913024039) (lf 136349106503696))) (node (node (node (lf 900812294652502150) (lf 117661569302606) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 5302181903) (lf 2039991)) (node (lf 936845489248256140) (lf 8855301943827363070096) (lf 14564368533) (lf 3522847)) (node (lf 48932092911641) (lf 9150418326558640242840) (lf 53332555816989) (lf 3514795)) (node (lf 10671571094) (lf 1745097) (lf 1117020816129196200) (lf 86871887822876))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 62128917192721) (lf 16712114361)) (node (lf 14161207443) (lf 7852171315) (lf 14430134423) (lf 3424567)) (node (lf 50029725442059) (lf 35738222026805) (lf 139103053766813) (lf 3539315)) (node (lf 53328528777241) (lf 1035941177416278150) (lf 647215) (lf 105563719991326))) (node (node (node (lf 17043571204103) (lf 2064508) (lf 17043571204103) (lf 17043571204103)) (lf 3154436111) (lf 132506252353681) (lf 139104060407996)) (node (lf 1237015) (lf 1499191) (lf 136904298930391) (lf 3440961)) (node (lf 120407194820755) (lf 106115557187757) (lf 1585320401054597152) (lf 3506557)) (node (lf 56628540203047) (lf 14564270217) (lf 1085497268139327664) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22162ea85d71089 0x1132443c3f70785 0xfbc226488988a6 0x17643fd488b88a2) (w 0x17743ff488d90ea 0x1ada3ffc88d0baa 0x223637d86b78f06 0x1c0a447c4f50f6d)) (q (w 0x223c43447038d36 0x1a64380488f90ee 0x1daa448c6bd0756 0x225637f88938eda) (w 0xf0a44bc3ab0caa 0x1db439d48998a0a 0x15fc3b5c76b1137 0x7642bf489d8cae))) (q (q (w 0x16b62d68652913f 0x1d9a450c6b70e6d 0x1e0c39b48a38f06 0x1bb63c186ec914b) (w 0x117c3c448a78e6e 0x228c36d48a98fd6 0x22ae1fc85c09147 0x113c456c421110d)) (q (w 0x119423583c2915f 0x11ae3b5865688cb 0x70a35fc69b0d7d 0x7a42bf48b1823a) (w 0x5a40da48b388be 0x114245bc1d9116b 0x7543cb48af915e 0xf5c3cc48b983b2)))) (q (q (q (w 0xb5c00447938f26 0x1b5e3b986d69177 0xb2e0f782cb0d82 0x16fa45ec31b0605) (w 0x6da45fc3f30b4a 0x19ea460c1d30206 0x1bea461c25d04c2 0x1b140f748c58dda)) (q (w 0x12cc45646c58d1e 0x14cc29885870b12 0x1a14368823c918f 0x1a3c38683ba8da3) (w 0x1c3619781f68d1f 0x22464c5110b15 0xd5c16a88cb8486 0x1dec39c48cd86aa))) (q (q (w 0x11b42c548cf8ef2 0x234e1c6835491a3 0x6fa46ac1210385 0x2a40e048d78242) (w 0x1404090814891b3 0x237619a81f691b7 0x1c0439ec73f0e79 0xeda470c57d11bf)) (q (w 0x11e42c548e38572 0x239e1c881f691cb 0xedc1d982630572 0x1a5e34b86de91d3) (w 0x1bf236fc8a10af9 0xea4475c7790ef6 0x5cc0bb800891db 0x1ca63c1872891df))))) (q (q (q (q (w 0x1dec37748f18e6e 0x1dda479c6b90ddf 0x23841d448f58e52 0x23de0b6800891c3) (w 0x1b4436048f982d6 0x1a5438846d183de 0x23f623383c291f7 0x161c2c585650ac2)) (q (w 0x24061eb844891ff 0x162247ec55111f9 0x142c1e1856508c2 0xf0a481c8ff0a22) (w 0xed2482c5650ac2 0x241e1ca867f04ce 0x14ca484c3350e19 0x2262485c55b0812))) (q (q (w 0x27c004489989f6 0x243e23083c2921b 0x1624488c5110a16 0x60c00449138b0e) (w 0x1e0c36d491582fe 0x246644a8656922f 0xc1c48dc9170df5 0x247e34c86e0923b)) (q (w 0x1c8a490c6bd060e 0x249635d89238eda 0x1e0c38f492789a2 0x1aea494c7670e3f) (w 0x36c09d492b8d2e 0x24be14f83b4925b 0x156c1e14931872a 0x202c27588149267)))) (q (q (q (w 0x1c7c39b4935901e 0x1de63bd8778926f 0x21ba34cc6990d79 0x1af640788330636) (w 0x7bc37387750d85 0x24e615281f68dcf 0x70249dc54f0785 0x24fe0c0893d813e)) (q (w 0x7da4a0c37f1211 0x2a41464943853e 0x251e38383ba928b 0x16ba4a4c3950769) (w 0x1b224a5c5d90bba 0x2234ac1ef0d2a 0x14c2364c18102fa 0x2740e0494d81be))) (q (q (w 0x254608b81be929f 0xa944a1495382fa 0xec412d83529287 0xdf40fb495586fe) (w 0x1a2436181ee92af 0x1b0e37383268d13 0x1042373c8df0751 0x2740e249598846)) (q (w 0x257605481c492b7 0x1b724afc2ad0761 0xc241a289618dde 0x2596207800892c7) (w 0x224b3c2d10011 0xb54004496980c2 0x25b60bf81be92d7 0x1caa4b7c4791209)))))) (q (q (q (q (q (w 0x25ce39089718ef6 0x25260fb89431291 0xe544bac2b30769 0x22fa4bcc1f712ef) (w 0xa3c22788bf845a 0x130c0d180fc92f7 0x108c1e141a385ee 0x25f623085890892)) (q (w 0x14b20d1c0d30345 0x83c148497f881e 0x11341f080651303 0x1f624c1c0a1089e) (w 0x21fa4c2c36506c6 0x20b24c3c7d306ee 0x1fc63f889898bbe 0x3f24c5c891036d))) (q (q (w 0x67606a84c3033a 0x26363e7815b10b9 0x16fa4c7c2430519 0x26462fd85f907f2) (w 0x17f24c9c5d510f1 0x1ff24cac3f707fa 0x266643c89978bb2 0x200e3fa84eb1005)) (q (w 0x1f3c438854110b9 0x26761ed844e9337 0x267e0f881f5067d 0x17da4d0c2950755) (w 0x38416d49a38882 0x1d6a4d2c35306ae 0x1db6378875b8eda 0x11444d3c4210825)))) (q (q (q (w 0x1e0e3c187569353 0x17f42fc842b0ba5 0x17f24d6c2371357 0xef421589af8b7e) (w 0x113a4d8c9910ba6 0x7d419e49b387b2 0x256429a49b583e2 0x4a40df49598a62)) (q (w 0x23ae47583a6936f 0x1d644dcc77b0db9 0x2436052890c9377 0xe7a4dec2370805) (w 0x1d9c32c439f85e2 0x27060948008937f 0x190c43d49c3825a 0xba41788354938b))) (q (q (w 0x1da63bc8768938f 0x70c0e0812d0d91 0x25b6094896c9393 0x7da4e5c63d10ad) (w 0xa3c148823f045e 0xd6c12e8246939b 0x29436489cf86aa 0x1dcc34149d1813e)) (q (w 0x7bc00086c113a7 0x186e30d865693ab 0x1fb24ebc4f50cad 0x1dec3ac49d98c32) (w 0x276e24d89588eb3 0x181a4eec0a90ff9 0x274234ec69d0eae 0xffc01e475785aa))))) (q (q (q (q (w 0x277e18d883693a3 0x27643f749e190fa 0x1a14341800093b3 0x1a161f783e08d07) (w 0x278e09581270011 0x113a4f2c1710381 0x25340e249e78056 0x1864304494d82fe)) (q (w 0xc1c451865893d3 0x1144342844c93d7 0xa3c12d82488d0b 0xc6c3de49ed8522) (w 0x23141a349ef8632 0x27ce23483c293e3 0x275a34dc69b0de9 0x1bb43bb46f5863e))) (q (q (w 0x27d605281c293af 0x19624fbc31b0755 0x8ec14849f98ed6 0xd7433e49fb83f2) (w 0xc6c3ef49fd8c2e 0x1914324859293ff 0x24ce2ab89328b27 0x37c0df4a018a5a)) (q (w 0x281625e86349407 0x22503c1870a61 0x98c1464a0987b2 0x89c1464a0b84ba) (w 0x28360308290844f 0xbe431a4a0f93da 0xd12508c67f0cf2 0xa343fe4a13858e)))) (q (q (q (w 0x285e25b84a0942b 0x174250cc469089d 0x16cc2fb4a1b8be6 0x287e14985fc943b) (w 0x213a510c4c10cfd 0x153c47e4a238c32 0x28962c3858b11fb 0x22513c46d0b05)) (q (w 0x2944584a298146 0x28b61c1867c9457 0x712517c31f1075 0xf5c2284a318a56) (w 0x28d62a883c29467 0x113251bc4bb0785 0xf342244a398152 0x17ec11985be9477))) (q (q (w 0x13f41e14a3d8bee 0x143c1e14a3f89ee 0x290e1f883c29483 0x224dcc9b90e55) (w 0x153c51a4a4580ba 0x29262788656948f 0x243a525c26b0ba1 0x2a4228490f88ce)) (q (w 0x293e2368448949b 0x29461db82f10769 0x2fc15b803f0175 0x274c3834a53811a) (w 0x18da383c3bb0002 0x161a31bc67505f2 0x8bc19f49d3896a 0xf0a52ac3b50766))))))) (q (q (q (q (q (q (w 0x2340e0447988f2 0x162c214858694af 0x14661de83c10a32 0x70452cc0db0385) (w 0x29761bf835694b7 0x297e2c483f70b0d 0xf0a530c4bd0cf1 0x1b9c2bd40398072)) (q (w 0x298e22f857e8dcf 0x15ea532c5530cf9 0x29a60d98a679142 0x29ae29a84230a61) (w 0x1ae2536c1050365 0x11d42c44a6f8ef6 0x147c4dc830494e3 0x19e24dcc48d058e))) (q (q (w 0x18c2084a7384d6 0x6da53ac5310a5a 0xe9a53bc3051256 0x24641d34a7986ee) (w 0x29ee21785d29233 0x17e253ec18506a9 0x16c42fe4a7f8572 0x2a0e49b857e9503)) (q (w 0x5a40d94a8589a2 0x1cae537872a950f 0x29be288850b0785 0x2a2614985ab0bf9) (w 0xc941d58a8b8cb2 0x29062848a40951b 0x29ea23cc47308f1 0x2a3e2fe85f704ce)))) (q (q (q (w 0xd4a548c24103ed 0x15fa17cc2ef05f2 0x5640d94a939142 0x4142768926952b) (w 0x7243d14a9794da 0x14f42904a998f0a 0x89e11382909537 0x2a76031805b0899)) (q (w 0x2a7e28f88f10af5 0x101c34986f90e35 0x247c392471b8002 0xc12550c305123f) (w 0x226c2bd4aa39256 0x2a4c0d947238e46 0x44449381b29137 0x2a9615b83b6924f))) (q (q (w 0xeca553c3970765 0x1c441dd4aa98702 0x2aae0a280b88e23 0x1c9236dc8a50db5) (w 0x24241db47258e7e 0x1d043818a78914b 0x1b8e38286e294f3 0x2ab622680270891)) (q (w 0x2ab2557c36f0689 0x740a44ab188da 0xc22559c11d0386 0x2ab41f04ab58dc6) (w 0x22840da4ab78892 0x23c42be48a18afa 0x2ae608881b291e3 0x2aee217842b0b05))))) (q (q (q (q (w 0x187c38787350ec1 0x1c2c1dd461f8776 0x1d86012844e8e17 0x15e255ec1690a41) (w 0xeea55fc4d1126e 0x23ec367470f8e1e 0x1cfc39746cf8776 0x23ee0c485348e5f)) (q (w 0x19e2560c1110609 0x29e42bd4ac38aae 0x18942b0867894f3 0x2b1e1ae83b0958b) (w 0x2b262c484bb0b15 0x6fa565c38106a9 0x114c2bf4acd81ba 0x2b462d885f6959f))) (q (q (w 0x25f231bc4c10c6d 0x1a44000497d877a 0x1a4e34980008d23 0x2343c6870001) (w 0x1a34000468b8d16 0x1a3636081ee8003 0xeea0f7c6c703dd 0x1d4c2f043bb8e12)) (q (w 0x1abe3bd86ae8bc3 0x1aca355c73f0d55 0x1c1435646b38e7e 0x1ad638286b48d5b) (w 0x1c4a360c7730e85 0x1dcc36546c78ee6 0x17863b985e08d97 0xeea343c7750d0d)))) (q (q (q (w 0x1d943a243bb8eea 0x1a2e3b2868a8e0b 0x2384c7650e15 0x1cd438c40018eaa) (w 0x1a4639a86908e17 0x1a92387c7350e1d 0x1be436946a58df2 0x1bae37c86ea8da7)) (q (w 0x286a349c6f90d25 0xc4c146f98856 0x1c660e98a968e27 0x26ba39ac0a90ead) (w 0x1cfe2e9826703e2 0x5845574743947a 0x1d4e1b183a68e8b 0x91a3aac42f0bf5))) (q (q (w 0x1a4436c475780c2 0x195c49484ce8db3 0x1dce2048ab68ecb 0x2ae23bac8930cb1) (w 0x172451e477b82b6 0x26be02f84129307 0x174a50dc44f0892 0x2a5e2fb85fd04ce)) (q (w 0x1482557c3750d29 0x15040b0867111ea 0xac0e14ad386de 0x2b5e1c983b495ab) (w 0x6ac06982f701f5 0x29c207dc1bf034e 0x1741234ad98ace 0xeac44a865895b7)))))) (q (q (q (q (q (w 0x17dc14985ab15bb 0x140c74adf8bf6 0x2b1e1888ac695c3 0x7da3b2c1070ec9) (w 0x2b961988ae3866e 0x17c00183e1089d 0x2adc574c41315cf 0x2436093890c95d7)) (q (w 0x15041bb88ed0cdd 0xe3433e48ed8c32 0x2bbe08384ce95db 0x1d92578c0250011) (w 0xae40fb4765863e 0xe9c4fe865695e7 0x1c9c38f87030ece 0x1d263a485ae93fb))) (q (q (w 0x16743024af58d12 0x2be604881c295ef 0x1adc44986fb1519 0xe3c0fb4afb8d76) (w 0xacc1bf83b495fb 0x2c060a9853095ff 0x147a581c62b0cf1 0x1b9a582c15b0a82)) (q (w 0x15b41e14b0783ca 0x23741db4b098ad6 0x284425d8a6091bb 0x2c2e0f583a694c3) (w 0xed2586c16b0011 0xeec3a44b0f8576 0x2c462c786068e93 0x2c4e2fd83f90bf1)))) (q (q (q (w 0x2c561de85b3152d 0x2258bc4250821 0x1ccc2a64b1981be 0x233c2bd454d8e12) (w 0xe0c1ab47098cde 0x2c1e1b18b068e67 0xd6c1ab82eb05b5 0x2c7636f81b29637)) (q (w 0x2258fc17706ad 0x1282590c1250236 0x1622591c53301c6 0xf242654b2588f2) (w 0x53c0d18150964f 0x13dc2c341a38766 0x10442994b29964a 0x128400380e31657))) (q (q (w 0x34c07e4b2d94ea 0xf0a597c14f02a2 0xeda2acc55d0ab2 0x233c338455d8576) (w 0x233e2a5836f0afa 0xf0a598c5c90cf1 0xf0a27cc50309f2 0xeda281c5150a1a)) (q (w 0x10a4443450d8672 0x2c8c29645158976 0x2c8e1b283a6910f 0xea2599c1750a61) (w 0xe1c33e4b3586ca 0x19fa59cc62d166f 0x114c2fe4b3b8736 0x2c9e2468b26967b))))) (q (q (q (q (w 0x17fa475c8eb0cdd 0x40c0d94b3f856a 0x10bc212852c9683 0x2d1621483c29687) (w 0xec25a3c5cb0cf5 0x2640e04b4986fe 0x11241f88ab69697 0x2d3e28a8678969b)) (q (w 0xf2a5a8c409110d 0x1a4c38d87170772 0x147c00c804f019a 0x33626784cb0a3a) (w 0xa7614e86890da9 0x2bba1dcc08f0011 0x2c0c1e1468989da 0x3741aa46d59266))) (q (q (w 0x2c0e2ac853295df 0x186432985e50cd5 0x33624680cc96a7 0x2d4a5aac05d0899) (w 0x1ce439d87791126 0x17ac1d54b538af2 0x186433745eb8cb2 0x1dae3b5857a96af)) (q (w 0x239a1ddc3bb0e29 0xefc2b84715872a 0x19ac3b4865296b3 0x18645a985e70bd2) (w 0x2d4e30183048bcf 0x28da5adc111036d 0x10942fb4b5d8846 0x27ce23189f296bf)))) (q (q (q (w 0xf0c23485b7152d 0x28ee2348a3a96c3 0xf5c48089af089d 0xef41e08516935f) (w 0x2d9603181c096c7 0x4445434b6788a2 0x1cfe212873e96d3 0x28f25afcb5f152d)) (q (w 0xb5c1ad473f8e7e 0x1c7c39480cc96d7 0xf2066c57b0e6e 0x127459940b5816a) (w 0x1d76392875c9667 0x2db61e085c91421 0x19f433c842b1495 0x2dbe1e085d09497))) (q (q (w 0x132a5b8c48d099d 0xfc450d4b73891a 0x24625bbc3bd16eb 0x22ec1aa4b798c32) (w 0x2df609381be96f7 0x2dfe28e897309a5 0x162c2c4850f1209 0x2e060818a768a1f)) (q (w 0x2bca5c1c6270cf9 0x10bc2fb4b858566 0x41c4dc4b878786 0x2e262e58ae49373) (w 0x1c225c5c2670cf5 0x2640e14b8d8a96 0x2e460148008971f 0x147a5c9c42700ed)))))))) (q (q (q (q (q (q (q (w 0x23dc0e04b9582c2 0x2e660468008972f 0x1b9a53cc54b14f1 0x20525cdc3770a96) (w 0xdbc3384b9d864a 0xe241c281f6973f 0x58c0b286929743 0xd944f88b349747)) (q (w 0x159c2b183c293e3 0x2c1a5d3c583174b 0xbac1ad4ba98a7e 0x5ec1ab4bab86ae) (w 0x2ebe2d1828a975b 0xa3a5d8c093051d 0xa8c1464bb38bea 0x2ece2d18bb2976b))) (q (q (w 0x127a5dbc0a108a1 0x8541484bb98966 0xbac33e4bbb844e 0x2efe49b889e977b) (w 0x14b251ac4bb1469 0x702296c53301c6 0x12cc2984bc182de 0x2a42274bc38976)) (q (w 0x2a404e8410978b 0x37c4ac4bc7838a 0x164430a864c9793 0x26a64d48bc49797) (w 0x2f3629189730995 0x29125e7c2d306a5 0xd541ab80dd0046 0x1622522c1bf0382)))) (q (q (q (w 0xcd41db4bd188de 0x2bf25eac2b717a7 0xcbc1d94afd8726 0x2b5a5ecc38f17af) (w 0x108c5214ad78562 0x24d2521c44d089e 0xeca5edc63b0c8e 0x26c1474bdd871e)) (q (w 0x2adc31e85be97bf 0x8525f0c5a107e6 0x138409b4be38b4e 0x8b410a44e18056) (w 0x2f9e104828a97cb 0xd4a4abc37f12ad 0x17ea5f4c35701c2 0x19dc53d4beb84c6))) (q (q (w 0x6a4134807697db 0x56c0da4269834e 0x2fc61e783c297df 0x14c25f9c1e30f7d) (w 0xddc3df4bf59266 0x2fe6053800897ef 0x11a42244bfb8142 0x25fe4bf800897fb)) (q (w 0x2ffe0f882a31321 0x2248ec91d0755 0x12d45a24c0181ba 0x9225a2c5350a66) (w 0x27b45dd821503e2 0x113a601cbbb00c2 0x9840fb49a7934e 0x301e1218b1a980b))))) (q (q (q (q (w 0x11341eb80651775 0xc6448e4c09889e 0x2d9e04f8b66923b 0x114422683ef1689) (w 0x30360c181c09817 0xc0a607c2c70c11 0xacc5a44c11858e 0x30561d388369827)) (q (w 0x14ca60bc90b0785 0x306647d84a1096a 0x306e0018007026d 0x12823b4c7690cd9) (w 0xf4450c4c1d896a 0x2a5c1f9844e9433 0x158c4874c1f88d2 0x2672610c5870b16))) (q (q (w 0x2d742c44c23814a 0x17362e6867e984b 0x2412613c41308a1 0x108c2094c29879e) (w 0x30b630085949857 0xf82617c3f307c1 0x19045e54c3187e2 0x30ce2db85f69797)) (q (w 0x21604280890f11 0x2143f080810f21 0x22608884ce810b 0x20cc3ef81d70f1d) (w 0x1f840ac87c8986b 0x152c2bd4c379036 0x30ee0888a769873 0x47461ec0a30385)))) (q (q (q (w 0x31060bf8950987f 0x2bc2621c4eb153d 0x2bc6146828b00b6 0x123454f4c45847e) (w 0x8fc5f48c44988f 0x28a2622c23f06ae 0x8fc0fb4c49813a 0xd5c5f48af09897)) (q (w 0x1da63b48654989b 0xa2c14782411451 0x1dac32b4a298546 0x313e07285348ed7) (w 0xa2a628c2f106a5 0x310a629c22f0452 0xe2c4d24c43891a 0x315e25a849e98ab))) (q (q (w 0x522510ca210c69 0x172c5ff4c598066 0x8fc505835698b7 0x317e19d81f698bb) (w 0x18ca628c2e918a1 0x14fc3ec46339442 0x8fc3fe47d98a7a 0x1f040ef87a69443)) (q (w 0x318e23c85fc98c3 0x26da632c16b136d 0x31244e449b782fa 0xcc40fb49c9936e) (w 0x1f342a5886698cf 0x288c42547d98fb2 0x288e30c887a9097 0x6040e0805d06ad)))))) (q (q (q (q (q (w 0x31ae12d81f698d3 0x188c33d4c6d845e 0x31c61e4880898df 0x1742391c72316e1) (w 0x31ce33e867b085e 0x8c40a34c7585ea 0x31e6114828e98ef 0x256263dc64110f5)) (q (w 0x15ca501c0071406 0x266a2b9c3bd077e 0x15cc52f47d98fb2 0x266e19b83b68ae7) (w 0x31f61be8c750765 0x1854321852718ad 0x3206108828e98ff 0xf0a641c2071761))) (q (q (w 0xa3a642c47508f6 0x7da643c0230052 0x322e1548c898546 0x10a448289330ae1) (w 0x1202646c4c11612 0x8bc2fc44818782 0xa3c02e8248991f 0x8a40f88c531923)) (q (w 0xe0c1d84c93845e 0xefc23c8b14992b 0x19ec646867e992f 0x32662d885f8991b) (w 0x160a64dc757138d 0x17bc33c4c9d88f2 0x328623e83c2993f 0x19f2651c17b0a61)))) (q (q (q (w 0xff42e04ca58732 0x32a629e87e2994f 0x6423b2c4f10ec9 0x26c2264cab80c6) (w 0x108c50d4cad88de 0x2c241cd8680995f 0x200e40187f89963 0x7da659c64b10ad)) (q (w 0x1ed265acafd125e 0x21ba65bc4eb09e2 0x32de65b87bd09da 0x32e642984f50f61) (w 0x32ee1df83c10905 0x216e65b8cb910b5 0x10362a8840d0a5d 0x32e643584ed0f71))) (q (q (w 0xe541d84cbd90ae 0x1741454cbf853e 0xa2c10789909983 0x83e0f8825d04d6) (w 0x3022661c3fb0079 0x33041474c098142 0xef453788e49983 0x11b423f8084998b)) (q (w 0x8cc116828e810b 0x307e1de8c1e998f 0x33261de84131115 0x2d02665c5b91355) (w 0x2744c74b41838e 0x2aa619c8aa8931f 0x22e43c481ed0fc9 0x231e2aa88c69173))))) (q (q (q (q (w 0x33362c484f7121d 0x542667ca3f0b15 0x18c41e14cd181ee 0xd8c0f288e099a7) (w 0xff4200815091c3 0x99c37c4cd58b7e 0x2e4e02c8b928df3 0x2f8a61ac8b91869)) (q (w 0x19245ed4be3805a 0x2b0e3128ac297b7 0x2be2619c4691865 0xfdc5bb4cd7823a) (w 0x25f61e0897c96ef 0x290a604c0031811 0x7d463e4a438976 0x2e6e0f28b9a98fb))) (q (q (w 0x332a501c17f1405 0xc5294ccb83e2 0x1dce1de877294a7 0x4d609a80050271) (w 0x301a09cc5151485 0x2a44d44c07800e 0x336613085d09353 0x22e345869f0115)) (q (w 0x104a345c99f1691 0x23aa294c0630a52 0xa40e1469f86ee 0x336e29b85309693) (w 0x311e29f8161188d 0xec2570c00315c1 0x16945f24cdd933e 0x98412445a5805a)))) (q (q (q (w 0xa2a66fc28b1982 0x33241f04c919922 0x338e032868499c3 0x11341e284051799) (w 0x339e0ef87c699cb 0x1fa2674c06115e1 0x5b40e04ceb8146 0x162451b858a99db)) (q (w 0x120c2c14a378a32 0x120e1df83c1096a 0x19ea677c11f037d 0x29450c4cf1875a) (w 0x33d604b81c299e7 0x279a67bc0a10011 0xdbc5ab4cf9814e 0x33f609381c499f7))) (q (q (w 0x214e42e8b7110a5 0x6b267fc3bf07bd 0x337c2fd4d019612 0x2c1447a866e9a07) (w 0x3416218807891eb 0x2d1a683c1730011 0x28fa684c5cb0c66 0xde40f74d0b8ace)) (q (w 0x343616781f686f3 0xec2362c6c50ded 0x18c0c646f7854a 0xd52687cbe906ae) (w 0x1a4a627c187189e 0x14ca688c15702aa 0x19c0cc4d1382f6 0x1a9c08a404f809e))))))) (q (q (q (q (q (q (w 0xabc14640678d0e 0xe141678350822b 0x31d60fa8c748d4f 0x2dc2319c6330cf5) (w 0x2dbc31a4d1589e2 0x18225b7cc730c66 0x5dc353475d8eba 0x2dbc13386328d4f)) (q (w 0x346600382469a2f 0x2f9a66dc48719b5 0x61c5784d1b854a 0x347e1e487e09a3b) (w 0xedc2c382310345 0x13c408389ea9a43 0xb1c18249eb863e 0x34961c383549a47))) (q (q (w 0x19f24bdc0a912f5 0x8fc5f44a7394e6 0x172464685fa9a4f 0x34ae2ee88729a53) (w 0xeca696c1590f99 0x1d6c35d47158e2a 0x34c60ac87d29a5f 0x266a696c1691a59)) (q (w 0x2e2438ac7150572 0x266c67885f89337 0x1c5638a86630cbe 0x266e0fc823b0515) (w 0x1ec608881030f61 0x1e125c4c53f0fa5 0x33c63e981e303be 0x6bc0d4805500ed)))) (q (q (q (w 0x94124828c835f 0x5a43df4d338006 0x56c3e24d3582c2 0x1ea4082880a9a6f) (w 0x1e5a3d8c7e90f62 0x1fa2405c1cf03a6 0x4441834d39916a 0x34f609280089a77)) (q (w 0xf2607c48d181d 0x211a05bc3fb016e 0x159c5374d3f8bbe 0x1edc0e887e69a83) (w 0x351615583b49a87 0x23d61bb854111e9 0xed208ac0970229 0x89c3fe42b18562))) (q (q (w 0x3526103828e9a8f 0x2c2a6a5c5430e1d 0xdcc5574b0b864a 0x35361358c4c955f) (w 0x353e2a385430e21 0xd526a5c5471a95 0x5c1014d5185a2 0x25460b58950802f)) (q (w 0x7026a9c38703ed 0x1b2c1014d55812e 0x35663498d4e9aaf 0x295a6adc0a713d9) (w 0x357e0048d5d82da 0x23c6b0c40f0899 0x35960b286829ac7 0x359e64c82611355))))) (q (q (q (q (w 0x32126b4c46f0b15 0x162c6b5c5870ac6 0x6ea6b6cad914de 0xa3a6b7c11702d6) (w 0xbcc0d74d7180f6 0x118623087729ae7 0x2d426baca6f1449 0xa225a8c3c10aa2)) (q (w 0x3fc4b1428983f2 0x7e445e496383f2 0x35e608686829aef 0x1c1a6bdc2930751) (w 0x12c4063801107ce 0x15f4337841b0086 0x65c0da81b30af6 0x1a6439e87770332))) (q (q (w 0xd1437986ed0d66 0x10e1b781590a96 0x31e17582e912bd 0x172c33f8b131611) (w 0x10041fd85fc85d7 0x106e5f1844e87cf 0x52c0a3801f13a1 0x24ca359c2f105ee)) (q (w 0x945f24d7d9626 0x360629f8b949aff 0x199a310c4ab0c41 0x1b426c1c33b0b72) (w 0x14242c34d85849a 0x30fc5cb4509964a 0x32125cbc0a91ade 0x35be2c385890a16)))) (q (q (q (w 0x284a6c3c6230cf9 0x284a6c4c6fb0dda 0xf0a6c5c7410d36 0x36362fd8995085e) (w 0x7ee18e81fb0605 0x35e26b2c1631ac9 0x36342c44d798212 0x364615d8d8f9592)) (q (w 0x162a6c9ca4111c9 0x159c4878d959482 0x159c5204d978ac6 0x163a6ccc5890b16) (w 0x27ca6cdc68d0d82 0x18843054d9d8c56 0x1b043b1858f0c0e 0x19f2310c68d0d2a))) (q (q (w 0x11fc2c446c18c4a 0x367e25d8d8c8ec7 0x31fa6d0c4e50b05 0x17f263fc61501c6) (w 0x24142c34da388da 0x328623b8ca09b4b 0x19ea548ca910519 0x32326d3c2f505e2)) (q (w 0x226d4c5fb1626 0x11f42fe41198232 0x36342c54dab8b66 0x29bc2c14ac99592) (w 0x36b62dd83c29b1b 0x1f0a6d7c99310e5 0x13ac43e4db18636 0x1b6636c82cc9b67)))))) (q (q (q (q (q (w 0x36d6441853d10c9 0x18226dbc23f1355 0x17741e54db9891a 0x2c7e1218b1e9b77) (w 0x204a6dec1870011 0x2e6c3e94dbf8636 0x370e053828e9b83 0x9d46e2c28f0ff9)) (q (w 0x9d6149807b03f2 0x3202067c0cf0db1 0x44440946d9814e 0x371e57887fc9903) (w 0xeaa6e4c28b0ff9 0x2a8c55c4dcb8532 0x1b141bd4dcd8222 0xeee1dd83ca86f7))) (q (q (w 0x1ff2362c54b0fa5 0x31743fe4dcf9196 0x374e38f80889ba3 0x375613582631931) (w 0xf1c27484551509 0x11560538290878f 0x1f4a6ebc95f0ff9 0xa4c4d54dd98ef6)) (q (w 0x29a60ad8a689bb7 0x21f26eecb5b1025 0x2e743d44ddf8636 0x28bc3d647a993de) (w 0x41c3dc49ef93de 0x2e7668c82da945f 0x299e3bd853f14cd 0x2c241e185c90cfd)))) (q (q (q (w 0x1f4c29f80cc9a33 0x2dca6f0c4eb10f6 0x14fc5344de3878a 0x3796279870694d3) (w 0x379e2ef85d91091 0x37a63cf831b0f15 0xa561d483a7052a 0x2cf26f5c5bb0bf9)) (q (w 0x19458b4b3d8b56 0x200459387fa962f 0x1e523f9c7f70fe6 0x1fba3fbc7a10a7a) (w 0x16c0c647fb9952 0x32a60da87e89003 0xea26f6c0810f35 0x1bbc37d834704e6))) (q (q (w 0x21ea139c6b90d6e 0x9f44f84def8c72 0x5a413988b504f2 0x34fc3fe427386ca) (w 0x37c66f687fc93e3 0x1c9a6f9c91b1a75 0x56c3e94ab5956a 0x37ce6f983aa9beb)) (q (w 0xd40fb4df783b2 0xc002818c806b 0x21f46f08860831b 0x36f60c48dbc9bc3) (w 0x37e607b83990351 0x2ea175c39b05d5 0x7b43c34dfb80da 0x13ac32c4dfd83ca))))) (q (q (q (q (w 0xb4c1aa4dff8636 0x380e28a81a69c03 0x21326d8cdb10fad 0x26aa702c8090636) (w 0x2182703c5f904d6 0x1f1a704c87f0a7a 0x9ac2fc4e0b839a 0x211c59388729c1b)) (q (w 0x383e1ca8d08964f 0x21fc43c871510f9 0x32564848c949c23 0x23a419a832f12f1) (w 0x14fc36f8bee91d3 0x25e60eb879a8dbf 0x384e0e681d70f0d 0x237270ac1e30f35))) (q (q (w 0x36cc42b48dd95e6 0xed44a083b695e7 0x385e1c88bd69283 0x2fce7098bf30f11) (w 0x1f3a709c1cd1529 0x7345334e198392 0x386e3138c7294cf 0x215a70ec37f0561)) (q (w 0x74c3d64de19bc2 0x7ac3d24e1f83b2 0x7343d14e2183b2 0x77c3df4e2383a6) (w 0x2662711ce230f4a 0xe541584e2584de 0x75c0f487a48563 0x1e240e987849c4f)))) (q (q (q (w 0xcb44714e279c4e 0x1ebc0ef87c8865b 0x1eec0ef87d491c7 0x38ae47185d71c53) (w 0x239a716c6491a55 0x239e3118d8714e6 0x2a1a707c1f51c1d 0xeba717cb71124a)) (q (w 0x10942fd4e3195fa 0x38d656b81f69c67 0x31ca297c1790a5d 0x16d44d54b8b9716) (w 0x38e60f882b91c6f 0x1e6a71dcbd903ed 0x13ac42b4e3d8aba 0x390601682129c7f))) (q (q (w 0x390e54a8a870f99 0x2162722c381075d 0x24f2723c7bb09da 0x13b43e54e4982da) (w 0x23460647cb8f46 0x2d960468b649c97 0x38361598e0d0769 0x2e405f83fb007d)) (q (w 0x25d61c989749c9b 0x7126f0c5df1bc1 0x108c2944e4f813e 0x34161368d048a53) (w 0x31d205bc01d016d 0x1c547074c7585e2 0x348619a8d209c1f 0x3422359c1f30d65))))))))) (q (q (q (q (q (q (q (q (w 0x12cc2414d0983ea 0x10e0e680428907 0x29e2534c1cd14d1 0x73436f4a7983ca) (w 0x12061df84808dbf 0x128425a83c11655 0xd741d94b2b92b2 0x1f4c29f88609ca3)) (q (w 0x37862ee8de09ca7 0x24cc33e8b6d19a5 0x1e340f487aa9cab 0x396627887b89caf) (w 0x2a5268fcd1f0fcd 0xb041a84e5b820a 0x397609589f486a3 0x1f8c3ca81cf0f65))) (q (q (w 0x39860e787869cbf 0x1e922d6c5ad10f1 0x71c3ea4a999532 0x22b44434e638fd6) (w 0xe045d648878b12 0x2eb6537858a915b 0x35bc2a78551190a 0x2a640e38e609ccb)) (q (w 0x399e2858b249cc3 0x2dd451b4e698b0e 0x215a5bac5190b16 0x58442f4e599cb2) (w 0x154c2c44e6b8fa2 0x39be15287fc9cdb 0x207640e84eb1041 0x221443a85db1091)))) (q (q (q (w 0xf9e1f3803c9093 0x1f92442ccf110d5 0x2fce5f987971c32 0x1ff270cc6491b5d) (w 0x330c0a84e719c5a 0x29440fb4cc38b16 0xcb43fe82ad1ce7 0xed410787fc865b)) (q (w 0x38b470c832d0566 0x1f4472d87e6841f 0xcb642a88230f6e 0x24ba42ac4eb10d5) (w 0x8b4648492f8726 0x396e73187ba845b 0x1f4a731c1c70f9d 0xa0c2264e758726))) (q (q (w 0xdbc0ac83449cef 0x39ee0e387b89cf3 0x162a67dc54119f5 0x325c1e14d919b22) (w 0x1e2273ec54f0aa2 0x398454c87bf03b6 0x2164275886c9533 0x207441448599102)) (q (w 0x220615283b6903b 0x1f8a548c9431521 0x19fa696cd351a5a 0xe5c2c483b50df2) (w 0x24540e04d358ad2 0x39fe032828c9cc3 0x1dd2740c2051981 0x39323bac6bb0b32))))) (q (q (q (q (w 0x3a0e1468e4d84be 0x388670f8e210fbd 0x1eaa742c1e90f1d 0x32ca743c81903d6) (w 0x5e45814e8989d6 0x3a2e10788369607 0x305a746c1cd0fd1 0x25ac1aa4c17879a)) (q (w 0x3a1674287ac9d1f 0x1eb2748ccef14ae 0x70c3e3811f03be 0x1f7a749c05b02da) (w 0x47c3d14e0b9c16 0x1cdc5674e9582da 0x148c1e28729089e 0x1a142028bcd979a))) (q (q (w 0x1c0c44985ea9d2f 0x2b722f5c7410e76 0x17ac2bf85ed0bd2 0x7940ec87be8bd3) (w 0x76441b45eb9c16 0x1f8256ec7e90bdb 0x14c2705c82d03b2 0x7643f34e998abe)) (q (w 0xe347474e9b906a 0x52c4e881469d3b 0x3a7e0ec87e893a3 0x1c6653687750e31) (w 0x1fca093c12712b9 0x200c3fa857b126e 0x394c49e8de10aee 0x1ff23bac94f0c8a)))) (q (q (q (w 0x89c64447f39a56 0x90c04e898f0d4e 0x1fa46d787750fe6 0x310c42b46a78c96) (w 0x21ec3e9853f02b6 0x2edc42347758c8a 0x14741e284050876 0x1cdc38f872916e6)) (q (w 0x2c7a3fac48d0af6 0x1fd429e887f071a 0x1fcc43d885709d6 0x218435387750c8a) (w 0x1945aa46a78c96 0x200e14089b08eeb 0x2dcc302859d10e5 0x15ec39b871f0f06))) (q (q (w 0x21ec29e8619091a 0x24f671f885710fe 0x3a3c1ae8b0b00cd 0x57c0ad815d0032) (w 0x1c0c38f8a9f16e6 0x1d0439b8723091a 0x15ec42b887b0fa6 0x1a9c41b8b8905fe)) (q (w 0x1a9c49e8e9d041e 0x2184322864b1c7e 0x1fa467787b88033 0x2a1c2bf8453151a) (w 0x1c0c35f87370ece 0x13ac5b887270e3e 0x28438d8bcc80cf 0x211c087810b02d2)))))) (q (q (q (q (q (w 0x21cc02085db0fd2 0x14ec03380ff12b6 0x20dc43d87f5091a 0x10642b84eb104a) (w 0x102033c3231b95 0x83c6d780190c96 0xf0a020c6450fe6 0xaa40fb415d9306)) (q (w 0x1a9e1548e8082bf 0x28f238dc4950011 0x286c22483bd084a 0x2dcc1e28b27131f) (w 0x248c39b857f08a6 0x1ec45a86bb0d6e 0x49c3f481691d2e 0x36bc3f985db108e))) (q (q (w 0x104004882509d6 0x21cc00c8857091a 0x118c0ae401990f6 0x192c00c40418782) (w 0x2a361928a488033 0x6238cc3250e31 0x81414540198c8a 0x644304b0b8552)) (q (w 0x3174686835a8033 0x306402f80650d4e 0x8144014b27800e 0xd6c188823f061e) (w 0x21ec16a80df16f2 0x36bc74585310012 0xb5600c88cd06ba 0xb5429b8a230e11)))) (q (q (q (w 0x2c9c43f88cd06ba 0x192c00c8daf0fe6 0x1c2630c870885ab 0xb52401c87b10fe) (w 0x19dc6be42d59d12 0xf0c4f98dea9447 0x14cc5b684990822 0x1a9c0048a230a62)) (q (w 0x288a353c1f70552 0xd7429b86e70526 0x23341c386a68dcf 0x6416a87f318b6) (w 0xff40a642d59b5e 0xf0c4f98a970802 0x2406f849901b2 0x1ee44238409081e))) (q (q (w 0x14c429988730bb6 0x2de429b8311064a 0x21ec41283651006 0x6416a883710fe) (w 0x1a9e744820f1b5e 0x1aca401c2ef1779 0x27cc0fb844f0136 0x19f418784991616)) (q (w 0xc443dc80090492 0x41420786170582 0x211c302860b0cb2 0x176c2ce85990fd2) (w 0x3fc243864b10ae 0x2f1c439860b878a 0x224c26784cb01fe 0x1cdc39d871f0f06))))) (q (q (q (q (w 0x121c299864b10ae 0x5642a646b38a62 0x1ec25686bf036a 0x182c22786050ee2) (w 0x133c26583c50b3a 0x192c42b86690a36 0x176c4238825090e 0xfd40a6454d8fd2)) (q (w 0xf9c0a643f187e2 0x113c04d8285132a 0xc9418787b907e2 0x1e0c4df43e78622) (w 0x27f4265854d0b32 0x2c2c1e183e307ce 0x37c24c80d9024e 0x103c004824901ca))) (q (q (w 0x192c42b85db108e 0x20dc29884870a66 0x15fc229841910e6 0x13ac43d86b30af6) (w 0x83c5b6864b10ae 0x1fcc3538c5b05aa 0x2562093c0191b5e 0x256c4ae800901b2)) (q (w 0x3a40cb81590fd2 0xc2c18681f705fa 0x2c4c3398cdf040a 0xe9c14983111266) (w 0x1f4c3738363160e 0x1c0c2af8837104a 0x14dc2bd87410d6a 0x192c42b84eb024e)))) (q (q (q (w 0xb5435387f318b6 0x191400c8daf041e 0x3a615485fc8033 0x2182093c9f30891) (w 0x1f1a102c64b127a 0x20da16ac83d0a96 0x2bc4149887f1b82 0x1840bc8d2b0ffa)) (q (w 0x26145c6430b800e 0x209441b87d30c32 0x240ba887b10fe 0x8147448dbd0616) (w 0xb2a102c019041e 0x1fd442b424d849a 0x1f4c3fe853f0c96 0x5dc4308d2b10f6))) (q (q (w 0x215a165c0190012 0x14fc3258a9f091a 0x5cc430887b0fa6 0x3a2400c81530596) (w 0xc2e188830e8597 0xb2e00c8dbd0595 0x1ff45d4829315e1 0x218469588250fa6)) (q (w 0x83c0c78061106e 0x6447b82cb0032 0x21cc2ed884687cf 0x153432586848a9b) (w 0xf9c655819100b6 0x64674482cb0032 0x21ec4128c470fa5 0x5ac325885710c2))))))) (q (q (q (q (q (q (w 0xb2c00c81911d12 0x20d42ed882c87cf 0x1c0c18583aa8b3b 0x17f43938293050a) (w 0x263c1e28c2f0996 0x1d0435f8d388617 0x1ec18584530afe 0x15343fe848d1d2e)) (q (w 0x34ac43d8825106e 0x3a240a9885710c2 0x36c10782cb07ce 0x36bc00c819101c2) (w 0x1ec65441918c96 0x18c02d86848617 0x1afc185828c87cf 0x15ec58387410526))) (q (q (w 0xfc61f883e08617 0x113c1428cd50bf9 0xa16194830f07e2 0xcb21f8c7190f71) (w 0xa141f887b715f6 0x35406d80e110ae 0x83c41b817503ee 0x316c1248b0b02a6)) (q (w 0xb2c69587fd040a 0x240bf87e91b5e 0x64400c854d07ce 0x18c437c8678850b) (w 0xa1422189f3051a 0xc2c29b852d03ee 0x5fc0ba8b0b0fa6 0x316c1f380090492)))) (q (q (q (w 0x209441b854d0ffa 0x640a9820f1a56 0x8140c882cb1b5e 0x663228e890c96) (w 0x6460f681eb0f09 0x816748811f14ae 0xa163f481d90b39 0x2df40df82050011)) (q (w 0x7940f58e94840b 0xb2e02d8e930386 0x2b72185c5dd1069 0x83c00c8205041e) (w 0x1f1c0f1878e840b 0x70c04b832d9bfa 0xb2c00480db02d6 0x30401b83e082d7))) (q (q (w 0xa1404d8471089e 0x15dc61a82af1c42 0x83c102816b0c96 0x666d787f30032) (w 0x21f20b5c471089d 0xfd457342058032 0x23c342844f0176 0x11c46b1428588e2)) (q (w 0xfc62048a408597 0x1e6a2cec20d1ab5 0x7443d7460b83aa 0x1ace121835a8d4f) (w 0x31ca373c05f089d 0x62460c439d873a 0x10bc3a14719800e 0x1fd64c783cd147a))))) (q (q (q (q (w 0x281a47bc5531cf9 0x10ac530493d8936 0x284a215c4ff147e 0x54c509476d8eda) (w 0x29862048a3e937f 0x1fa454bc1030f71 0x2bc631e887c95bb 0x112a57dc31f0f71)) (q (w 0x108c4d74b078a4a 0x348a3fac7f51202 0xf3448249af9146 0x2d560f08784964f) (w 0x160a57cc12d15f1 0x13c43d74b7d948e 0x7740f387869713 0x2ea626b898e971b))) (q (q (w 0x1e8a5dec9b70011 0x79c3dd47a396aa 0xc2094b558f3a 0x2f3660d81c4978f) (w 0x23aa60cca470b11 0x138a621c3770c32 0x99403c4c4787a6 0x161a132c0bb0182)) (q (w 0x300c0e04c89974a 0x90c5dd4ca98152 0x335631c89a49957 0xedc1da899f073d) (w 0x1e8e5c687a29a73 0x21e25c6c9ef100d 0x2bec43e4d638bae 0x7540e5878695f7)))) (q (q (q (w 0x1f4c73d87e89afb 0x37060b4851e9b7b 0x1f926e5ca870e56 0x202e71387b51016) (w 0x21aa6f0ce0b1085 0x37ae3f485ed8bda 0x37f641981d10f69 0x1e42705c23703ed)) (q (w 0x389e421882d03da 0x20dc73dc1ed0f35 0x1ee40ee87d29cfb 0x1f32744c8371d03) (w 0x1f7a745c7e30396 0x3a3e3e387ad038e 0x1fa4748c1cb0fa5 0x1ee2747ce8f1d27))) (q (q (w 0x15ba74ac83703d6 0x21aa2b7c3bd077e 0x79c3cb4e7b9cf6 0x1d520c8c1910f6a) (w 0x358c42347558852 0x2e665cc81bc9d2f 0x23c60ec88f11579 0x7dc74ec3351101)) (q (w 0x162a750cbd9125e 0x7543c84ea388f6 0x21aa752c82d0fc2 0x17ac4354e959d2a) (w 0x3a9e157828e8bd7 0x36aa490c9210365 0x46c0a44dab855e 0xef45ac411b81de)))))) (q (q (q (q (q (w 0x3aa6190868c96b3 0x3a160c88e851065 0x202a755cbd503ed 0x13f44824ead9a8a) (w 0x3ac6587880a9d5f 0x20da5fbcbf70fdd 0x2c143e94eb39d26 0x1f2458287e09d6b)) (q (w 0x312e1698c4a960b 0x2dea71bc1f11c6d 0x312c1aa4b7b963e 0x8445d84c4b86ae) (w 0x3ade280858a9763 0x2c7e58f8d0716f5 0x31325bdc3351c89 0x341e1d3829306ba))) (q (q (w 0x39163e981e5106d 0x3ae63df81e10f11 0x1d32683cd070755 0x7643f647058e0a) (w 0x2e2c345474d90de 0x21aa345c38318e6 0x369c0fb4ebb8afa 0x3ae66be8eb89b4f)) (q (w 0x1d12425c84b1099 0x22823a2ccfb13ae 0x15f221ac43d086a 0x1afc39b81b50872) (w 0x10d429087310e52 0xa4c03d8288886b 0x1b8c1d581b7060e 0x2ba2144c7030d7e)))) (q (q (q (w 0x11b42fd8ab7084a 0x11b41f88b4c9143 0xab43fe43f189fe 0x2ba649284d293af) (w 0x100a67dc3c909a5 0x852201c027003a 0x198c2fc4025804a 0x1ae44b8851e9d7b)) (q (w 0x3b06246815b1d7f 0x35fe1458d7f0519 0x213c420848d1609 0x2a1c69b483f907e) (w 0x101428e4b058366 0x3b0e67a87fc9a6f 0x3b161d588df0afd 0x3b1e45a888d1645))) (q (q (w 0x4ca764c1590369 0x1c1a765c003000e 0x1c1a254c4a901a2 0x2faa257c4af0192) (w 0x99c5404beb8b96 0x3240d94ad195a2 0x1572064c1010282 0x2ed2080c2bb1556)) (q (w 0x6740a44aab813a 0x23c6fd4bb58b0e 0x33a60038ce8811f 0x37ee39386bf036d) (w 0xf7a766c0150951 0x34ea1efc4e30c8e 0x20c2767c6bb0d2e 0x115467b4ed196e2))))) (q (q (q (q (w 0x3b4e0e787ac99ef 0x2f224d3c9a708a1 0x24a45244bc9830e 0x7da76acd150c32) (w 0x31761218c5d044e 0x373276bcae90371 0x373276cc2c702b2 0xbc433e4edb858e)) (q (w 0x1db63b68c0e9dbb 0x148a76fc2a90ff9 0x2b9c615472b8e56 0x3412770cab715cf) (w 0x2f622680bd00b2 0x1dd42098e77048d 0x8bc6d34d0584b6 0x17cc4f9862b0cce))) (q (q (w 0x338a6d3c25b0bea 0x91412480030142 0x2b6c0018ce29cef 0x9743404ce3848e) (w 0x30a450d4ee38b96 0x3b9662889a49853 0x3b9e33385ef1919 0x3ba62dc822f0bf9)) (q (w 0x17f42e485b715d5 0x1dea575c5fb1502 0x199a3bdc15b0e56 0x199a774c5b91dd2) (w 0x100c50c4eeb8666 0x3bb649284ce8807 0x2d32777c3f31435 0x286c27c8c31178e)))) (q (q (q (w 0x91c032871889f3 0x18542c98bca8e33 0x96412983468b27 0x9663d48b8c84a7) (w 0x2db23d4c5531659 0x24940d94b8d8aca 0x14cc2438153099e 0x161a5a1c4251686)) (q (w 0x3a8c6d24bc78ad2 0x3bc607e81489797 0x1ff26d2c8e51b49 0x31e40fb4c8b9916) (w 0x3bce2db85fc98f3 0x2cea122c7190489 0x3b7433347198b96 0x17be2f781f70c5a))) (q (q (w 0x1cae0b4872b1169 0x147a59dcc9f0ccd 0x24cc33e4c9f891a 0x2adc57386789deb) (w 0x2bac2db865b0be2 0xa1415e465b8c7a 0x111c00180590522 0x262c41b42858826)) (q (w 0x388447f8dfc95cf 0x1ec142844c9bfb 0x1fa43d88dfd15ce 0x7cc5f185cb0526) (w 0x18fc19983111436 0x2bac2fb85c91a0a 0x18b432d86670c7a 0x14a45e68412850b)))))))) (q (q (q (q (q (q (q (w 0x26415e4bcd889a 0x19f41428bcd0152 0x18b433382f10666 0x18f4575863f03e6) (w 0x196c2fb85c90b96 0xaf605487f2850b 0x172c695815f0ff9 0x2bae31e8aeb179b)) (q (w 0x2baa77bca9d0381 0x18ec32d85f7050a 0x25343398ee8850b 0x18ac774465b83ee) (w 0x2450c81f70786 0x1dcc226840f0cb6 0xa1431d82bd0c7a 0x5fc15e81c08cb7))) (q (q (w 0xaf631d82850012 0x131a339c09f1ac1 0x113c17b802b1462 0x2941e189331dea) (w 0x18b415e8cf3155a 0x19cc31e87730cb6 0x1b5215ec63b050a 0x35fc3f944c79866)) (q (w 0x92433385f10cb7 0x19f40fb8b3905e2 0x103c2e5862b1dd2 0x18fc55b83c31266) (w 0x1b5631e8773098e 0x39a4a6cbcd0bf9 0x2b9a073c5250a52 0x39e073844d00f6)))) (q (q (q (w 0x128454e840f0a69 0x4d46fe80e70012 0xbc4199867d0f62 0x199c18882e905e6) (w 0x17f4149894d0c5a 0x1b541df85b70806 0x131c2e582bd0fd2 0x18fc31e82850ee6)) (q (w 0x3aea073c63b0c72 0xa1660a87010e7a 0xaf62e586770bdd 0x98c2fc863f0cb5) (w 0x39c15e81f704ba 0x1d4c3e742bd8c76 0x3232201c8331042 0x131e0fb84690b96))) (q (q (w 0x27cc584862b0cf9 0xaf4263452988d2 0x324c3f942bd81ce 0x21847608856898f) (w 0x1ec0db887b0fa6 0x131c4d28ce3051e 0x30d423485291dea 0x7c43f4847108da)) (q (w 0x1ec411782290c72 0x18f42dc86670676 0x131e31f89f30c56 0xc44263835d0509) (w 0x16e44f9862b0cce 0x11b461a8453057a 0xa1631d80e708e2 0xaf62fa8e770cb5))))) (q (q (q (q (w 0xaf2263cb05103d 0x199c31f82bd8c7a 0x7d431682f1070e 0x271c72184c68bdf) (w 0x1d0435f8b1d02a6 0x1ec2263c4530afa 0x131c435465b8c7a 0x3b9c199832b0cb6)) (q (w 0x1fa42f785291dea 0x30d423482850c5a 0x39c31d847108da 0x13b462f87b8850b) (w 0xe9c380873d113e 0x21ac188883710ae 0x114c53987e90c7a 0xd74238846d186a))) (q (q (w 0x367433e8b3b05e2 0xa1607382850a6e 0xcae2dc8c8f0ccd 0xbc41c382bd0ccd) (w 0x19d4195863f03ee 0x25143f942bd8cee 0xaf615e825d04c6 0xcae00183e70381)) (q (w 0x11a44a285f31919 0x269a199c2bd0fe6 0xa3c195822917c6 0x36744998da71dce) (w 0x11a431f80a90c7a 0x2d1c31e8ce28657 0xaf4199832b1b3a 0xcae6ce867c857b)))) (q (q (q (w 0x19e42e585f318f1 0x367459d82f10cbe 0xaf419587f30152 0xcae0018c26857b) (w 0x18ec07382bd0509 0xaf61518c4481cf 0x2472073c0e7108d 0x20b2199c10303a2)) (q (w 0x41426744699c0a 0x74453644c789e2 0x17be0e587c88a53 0x17ea32dc15b1681) (w 0x32ec07d467588e2 0x33145d28e688cef 0x227e29e857a8dab 0x38ea48ecd490ff9))) (q (q (w 0x2cc701494d95ae 0x28c62da85fc8167 0x3bc207ec4c301f9 0x31321fbc3bf07ee) (w 0xdfe11f837f053e 0xa2a1eec02707b9 0x2fc2012c28d004a 0x1194226844f0812)) (q (w 0x2b9e07282da95af 0x2414575c5111d45 0x31bc7724b399ade 0x148259dc25b04ce) (w 0x84422a4bcd8a7e 0x17f422285a897e3 0xbe433d4c15851e 0x16cc6314c27870e)))))) (q (q (q (q (q (w 0x2bd262fc9050ac2 0xfbc1ee42238446 0x824518828f0b52 0x35344d543dd8b6a) (w 0x16ac44b4af58bf2 0x225e2fd85f70526 0xd4a628cc9b18a1 0x2bd23abc3550eae)) (q (w 0xcbc4af4af59b6e 0x348c3288c0e98f3 0x1cc437181110112 0x1234396875b1246) (w 0x323e1de8eee8e5b 0x323c50d85a10e85 0x2ea63238ba89937 0x1fd265dc4b314e9))) (q (q (w 0x108c22447f58c7a 0x3b8431d85a11936 0x1fd65478c8f0fea 0x326e27384e90e21) (w 0x31b61da8c6d0765 0x16a2671ca3f144d 0x2f322cac6410b2a 0x10b40d3464182c2)) (q (w 0x27525e6c2690b12 0x884006825505ce 0x50c1d580c90282 0xa6475440c9836e) (w 0x8861d483a7052e 0xb9e22d845d128d 0xe9a679c1cb0ea5 0x3a2c41840c98192)))) (q (q (q (w 0x26c5218d689a9b 0x3586237858908de 0x367643f85410fa5 0x369e414831b1031) (w 0x309623785111849 0x11bc6128c2b0b09 0x30965378d688b0b 0x3092205c5850816)) (q (w 0x28d2205c40b0812 0x16166b48d6f15d6 0x240c23787f51331 0x16166b08d6f0b0a) (w 0x20ca3fac2bb1331 0x18dc2984a359c3e 0x18e4307860d06aa 0x18de1358bec8c1f))) (q (q (w 0x2bae0f885cb1321 0x2f9a1eac3d50b51 0x247c6914bed8552 0x164a615c4d1184b) (w 0x35be0c3849d0c1e 0x5646dbc8f30371 0x246c5914dfd9cf2 0x10fc2684e039a46)) (q (w 0x387e57481b29c0b 0x1e271dc35f03dd 0x304061807980a6 0x2bbe06d8aee9c87) (w 0x31b2745c2910ff9 0xe341ab8aa7138e 0x48c08c4ea982de 0x38607088008233))))) (q (q (q (q (w 0x31b2400c9090765 0x2d6a174c3b305d2 0x367a75dc11115d2 0x1d742674d9f8a2a) (w 0x1f940e88a348ebb 0x1e12710ce210f6a 0x12344304ec189da 0x20be768882e9dcb)) (q (w 0x17362b2838b0b99 0x21b2768c4d110ad 0x3b943044e479c8e 0x1fee3fd87e48c13) (w 0x1fe274dce9b10d5 0xaac1db47f998c2 0x3b9608384d098c3 0x8fc773cae50761))) (q (q (w 0x2362774c28d12ae 0x269a52cc0a914b2 0x18fc1074eef805a 0x3bc600183e6841f) (w 0x3be61558ce911b1 0xf9e030898107cd 0x32324c0c4d91861 0x10842274efb8df2)) (q (w 0x39043b0442188a2 0x2ddc48242138426 0x11b447f8e6d0b12 0x30d44f189f48ec3) (w 0x1a9c3f048ff8006 0x1fa46be88368d4f 0x31560fa8c549afb 0x3272631cdad18c5)))) (q (q (q (w 0x17426d6c553147e 0x37fa66cccd918aa 0x18ac77a4dff9126 0x13ac2bd462b877e) (w 0x3bd605281c49c83 0x2fd61df849317e9 0x2bca2dcc5b90bf9 0x2cba579c63b0c8e)) (q (w 0x4ac0e24efd8076 0x221a77fc1850146 0x161c73684bd0856 0x12f657781c48857) (w 0x22443c4871ba5 0x374e6208cd71c96 0x3c0615b8335075d 0x21aa63ec2ad18f9))) (q (q (w 0x1c540734f03839a 0x156e2ad8b6c81cf 0x323a555c2411555 0x1c5e44b6d87f2) (w 0x323e31f8cd49793 0x314266ac6431add 0xfec1fb4c5183ea 0x2ea631e8ba887ef)) (q (w 0xf9a59dc2631675 0x33642e743e780b6 0x336609083de8b9f 0xf7262ec18118b9) (w 0x7c474143dd8552 0x10be2178b429adf 0x2d0e23780990899 0x624c0c02b1301))))))) (q (q (q (q (q (q (w 0xb5c66a40198c9e 0xf9e00183e699ab 0x35ba62ec09d18b9 0x190c42b42a18542) (w 0x35be13585d28c87 0x3aea307c60f0c29 0x3522741c3c90106 0x2b6c0e04d49814e)) (q (w 0x3aee0b881be95b7 0x1ff2531ca6310f1 0x27f42674f05928a 0x3c1e275876a93fb) (w 0x1aca784c87d10d6 0x3c1c3f246b38312 0x1f6e4ff87da9e17 0xe9c46fc8df1c81))) (q (q (w 0x33ea4ffc7df0fca 0xf442274cfb8222 0xdc61b889d487a3 0x19fa6b8c2931ae1) (w 0x124c6d64f0d884a 0x3c3e0b087ce9b5b 0x32ea788c2611321 0x11ce7368b2508e6)) (q (w 0x2e0a322c64510f5 0x282c1da4b838722 0x12344f44cbb853e 0x3ad62468eb49e27) (w 0x1ed2743ce871041 0x10d23dace231cc6 0x7da6fac8611bea 0x24bc3e94e639006)))) (q (q (q (w 0x311278ac5ed039a 0x37d40b488250712 0x1ff41518861086a 0x1f4a622ce970bbe) (w 0x3114704853f05d6 0x177c3fe82a31e2a 0xbae43588611d2e 0xeda4fcc9f9113d)) (q (w 0x2c7a622c1f71926 0x5a440d4c93871a 0x20da3f0c7e11082 0x1fa24c2c825130a) (w 0x1d3441d4df59182 0x1f6e3ed87ec8e9b 0x2c8a6d3cda71009 0x2a4c0da4f158636))) (q (q (w 0x189e3138ca49527 0x1ee2652ccf70521 0x307429a45078a0e 0x2f645f94c1d8a66) (w 0xb841bc4cf79016 0x2c0e2078b0286f3 0x134a3bac46d0ee9 0x1f9a48fc309123e)) (q (w 0x3a2a408c8110222 0x2e1a0ffc1f903fe 0x1e5a5c3c4bb0a2a 0xcb43e7883303c2) (w 0x47400e81c2865b 0x3c5e74e8c34803b 0x20422dcc2a90b71 0x133c265808918e2))))) (q (q (q (q (w 0x3612265c4cb1a3e 0x20461a28343009a 0xf344f986e71475 0x190e27586428dcf) (w 0x231a638cf171015 0x102c6564d1f82f6 0x333c51f8d6a8817 0xfc45be4cad95b2)) (q (w 0x1d16163874496fb 0x36ba6b5c48d0ec9 0x24126c2c54d0ec2 0x7cc19a8a6f1dfa) (w 0x3bf62b285610ad2 0x21f278bc003134d 0x27de41b881313ee 0x3612637cc6f10f5))) (q (q (w 0xc6c44b4f198c76 0x53c17981489e37 0xd5c07083529e3b 0x3c7e0e487d281c3) (w 0x24942634f218f36 0x1e603c80c0898f 0xe615b80391c85 0x2872060cebf0365)) (q (w 0xae451849258b96 0x348c5638a129c87 0x1aec34b86b90dde 0x83c1cb8a54958f) (w 0x3c8e0e888369d7f 0x3c9641881d50f29 0x1eca793ccc70ff9 0x21444188865151a)))) (q (q (q (w 0x2a3649581b890a3 0x162a794c6491b09 0x20b2653cca71156 0xbd476e46a78d4e) (w 0x2dc44b98b949dbb 0x2ce44374b95891a 0x7840f287bd0f3e 0x275c5404f2b83ba)) (q (w 0xd5c1698c6c9503 0x2d4c2674f2d86aa 0x3bca797c71f122e 0x1b02779c3c313e6) (w 0x7743e746c18ad6 0x203c6e687e48f9f 0x2eec0168f169e63 0x12ba016c0a90522))) (q (q (w 0x2e942c44f1787d6 0x393e54e8e4e9e67 0x45461f811712d1 0x38024b4ccf51aaa) (w 0xdf45e74e0186fa 0x1e740ea87ea979f 0x1b5476948399072 0x1b543c24ed38f1e)) (q (w 0x3b4e76981d103aa 0x3706246872d1b81 0x20da79ac619181d 0x5a42914f37841e) (w 0x14a43dc4f39891a 0xeac3f486fb0d6e 0xca40a9817b1d72 0xa4c18889cd138e)))))) (q (q (q (q (q (w 0xc947624329851e 0x32dc43e87b910d6 0x33e4229846d1172 0xb3c15f830f0246) (w 0x115411f820f03e6 0x18fc053828f0526 0xaa46d74123841a 0x115411f812303ee)) (q (w 0x83432480a7051e 0x29c1068eff0652 0xafe79b8e7110ae 0x1924167c4711b5d) (w 0x386475387f2861f 0x84a04ac649012a 0xc3c04a820d0416 0x82e15f80958c92))) (q (q (w 0x16f42df83fd11a1 0x16fc66387f28427 0xc324863f1992 0x29c3f942bf8416) (w 0x1e8215fc649057e 0xc3e3ca879f1e26 0x1f8a192c20f11fd 0xac4d343299e4a)) (q (w 0x11b43b08b5e8a53 0x2ab2192c3251562 0x48c0fb45bd8e7e 0x1d0438183ab0622) (w 0xa4c15482bf064a 0x8fc70c80a7051e 0x39c479b820d08aa 0x21ac7048e408247)))) (q (q (q (w 0x16f4236812310fa 0xafc19286491432 0x82c7388e19014e 0x3232091c8571cba) (w 0x341215fc6f91aa6 0x192409182bf0082 0xaa422a823f1432 0x29c105820d051e)) (q (w 0x48e31f8e191ce2 0x48a105c5dd0f6d 0xc2ce4095812a 0x83601189e68247) (w 0x9ce3f3827310bd 0x82e42b84ed0415 0x32aa15fc9f3131d 0x3302192c0030142))) (q (q (w 0x9244d5800317ca 0xab4665802504ba 0x32bc224445592be 0x3a3c2c285ea8b3b) (w 0x1ff22dec20f1afa 0x8e42e047a1990e 0x6410a47e78802 0x147a42fc01f0456)) (q (w 0x102c2f548b992e6 0x20da47fcd7d1d1e 0x1f4a4b9c79b0536 0x2b840dd48cf919e) (w 0x70a4f3c0a3023a 0x2bc465e412d825a 0x13d45784aad89ea 0x2bc657f89aa9563))))) (q (q (q (q (w 0x382a4fcc4f513f1 0x321e1db8a5115fe 0x2eba578c66915e2 0x191c42b4c8d84ba) (w 0x35fa657c1111957 0x1fc6b24cb79e22 0x22663c1b70366 0x2be46ae8cf998ca)) (q (w 0x35962758c389a0b 0x40c5a0831f1545 0x2d0670787569547 0x2b2a705c381161d) (w 0x144c6904e1982f6 0x3976052812c9a43 0x39a66628a471cd1 0x14242a88d93148d))) (q (q (w 0x363e6c788d09b27 0x253a564cac90b11 0xaa460a4e7182da 0x2bc22dac5b50412) (w 0xc7c1834af1855a 0x39e44798ec8982b 0x171c36987509cf3 0x944022806b047a)) (q (w 0x3b92022c1990ce2 0x290c2c5406b89e2 0x8b60f8822c8333 0xeda11ec31b1bed) (w 0x1944d34251855a 0x16c46b344f188a2 0xa3c2d2844e8b63 0xf3c5fe46d38bfa)))) (q (q (q (w 0x290e2f885a88ea3 0x2ff66cf88e51749 0x260a6b3c5f11afd 0x5843e34983877a) (w 0x17ec3818d7a9d73 0x58429085c30e62 0x14861b2854115a6 0xab47038cdd1355)) (q (w 0xefc3734ad3841e 0x30444cd83428dcf 0x35ee16386e30d36 0x251a2b7c3990add) (w 0xd0a762c5390a76 0x9c61638c1104e2 0x2022772c3830769 0x213277fc78b0106))) (q (q (w 0x7da041c79f0106 0xab4152829f1c36 0x7da70dc3831dca 0x114263ec2a518fa) (w 0x31f41da4ee58b4e 0x8fc62a4c7d8706 0x31f61078e1b18fa 0x984319865f1185)) (q (w 0x315412d83b103ea 0x337232fc383041e 0x83c461825b0c46 0x2a8c3e9425b8706) (w 0x1ee440987e910fa 0x18e434548c38c46 0xb040a9820f1186 0x29741c18d3506a6)))))))))) (q (q (q (q (q (q (q (w 0x295212dc65f04b6 0x83c1d983b51676 0x2ed231cc1f50706 0x2eb44828a6f07f6) (w 0x154c5f4818d0276 0x3cb44838c6d0ad2 0x197c0fa8383041e 0x267c609468b8b9a)) (q (w 0x83c345825b0e2a 0x1a2e08e83f684b7 0x2eb40be88bb120a 0x3cb4636863906a6) (w 0x96c754890718d2 0x197c0fa83830b9a 0x145c55988ba84b7 0xd4c33d8b590c4a))) (q (q (w 0xce4133819d030a 0xed46348f2d18da 0xe0c75489070766 0x67612d865f03ea) (w 0x3c1c40a8dcd0fd9 0x75c43745179e62 0x2b022e6c7ed0f3e 0x13ac3c586571146)) (q (w 0x20454648a383ae 0x203c3cb8ac10222 0x11ac2bc48a39146 0x228c3f288a909d6) (w 0xb0430b85170b9a 0x54c29b83530cf6 0x31b4188833904ce 0x2bfc7968e1d120e)))) (q (q (q (w 0xe0c42b83b3076a 0x1ff412d865f03ea 0x18e40ce8c7d041e 0xe0c3118c72833b) (w 0x1d5a12dc715033a 0x83c31689a5173a 0x96c0ce8c7d0706 0x1c541c1819d18e6)) (q (w 0xecc6288a5484b7 0x11ae107881284cf 0x21ba28bc5531851 0x1cdc2d5857b0cb2) (w 0x1adc0fc85a91126 0x2ae449083c50d76 0x99a2bcc7b5124e 0x31f41c1820f04b6))) (q (q (w 0x6761c1819d1002 0x96e2b184791b31 0x99e6d28eaf1651 0x1d846d2855308e5) (w 0x36944828e6688e7 0xef46944563998a 0x188e2a985308b9b 0x1132316c46d1b1d)) (q (w 0x2b1c0d9463988da 0xefc1f982be8cbf 0x6645e842bf8b7e 0x63c0e043f388de) (w 0xb141a245bf94b6 0xae45e942c586ce 0x1d5e246877a86cf 0x293a3bdc9390ff9))))) (q (q (q (q (w 0x102c3cf48a3884a 0x7340e487bd10de 0x21ea205c7d7038e 0x159428b47bd96d6) (w 0x170411b81508a2f 0x17bc41647e78fce 0x1c7c7028b5a8bdf 0x4443a087370d7e)) (q (w 0x16e62dc87fc9153 0x6c451a892f0f69 0x241e0f588369187 0x20d2286c2ab0a19) (w 0x1e1249cc79903aa 0x1e923c2c78903a2 0x1e163c281e703aa 0x2bfc1568c871355))) (q (q (w 0x5a41b283448f13 0xb1c18988108f4b 0x15642974811843e 0x25841a4452f881e) (w 0xb4e169887a92c3 0x21ea314c62910f5 0x180431a46158c2a 0x22ee45d887a8c6b)) (q (w 0xb6a308c61110f5 0x180425142db8c02 0x1896312887a8947 0x128224bc49710f5) (w 0x180425244a18c02 0x127624e887a894b 0x1932309c61310f5 0x183443d464d8c02)))) (q (q (q (w 0xb5e16b887a8c1b 0x28124cfc601142d 0x2b1443d49a58c02 0x28463008a10940b) (w 0x2cb250bcac310f5 0x2ccc43d4a358c02 0x296e3008c06949f 0x342252ecc7f10f5)) (q (w 0x18043194a6f8c02 0x2a363008b6e8c67 0x21ea551c6011a2d 0x18045a84ab39b0e) (w 0x2b163008e549587 0x21ea563c6011c1d 0x18042ad48e791ce 0x2c7e58f887a8ab7))) (q (q (w 0x212a596cc4b10f5 0x18045c6484b8c02 0x91630082449667 0x1ea2595c6011655) (w 0x164c43d47a98c02 0x2cee66a887a8b27 0x2c6a2e7c6010b9d 0x18042154b1b8c02)) (q (w 0x183e307887a8857 0x30725a8c60118a9 0x324c43d4b6b8c02 0x2e0e5c1887a96df) (w 0x21ea313c62710f5 0x190c43d4b8d9e5a 0x1b06360887a8c87 0x21ea5cece0110f5)))))) (q (q (q (q (q (w 0x1804573487b979e 0x18063008b4095cf 0x4b25a0cde90f1d 0x120c251412d8146) (w 0x1de45ab887e8907 0x7c44d64bcf8e72 0x4b60968008935b 0x310a603c6470a99)) (q (w 0x5b44ad4c1d8636 0x1bec48b8d229853 0x334a625c8251887 0x314633f867d0b92) (w 0x315642e84eb10c9 0x2192079c0f30359 0x215443e4c69917a 0x31f674687d290ab))) (q (q (w 0x131e536848d098d 0x1ff25b1c56516c5 0x10b407d4c7f8146 0x2cc134442d8786) (w 0xf0427b84bf1836 0x16240e081bf085a 0x2ce0b8855514be 0xfec01e80b71161)) (q (w 0x144c19c858b0346 0xbc419e40b79a42 0x2f644ba88dc85e3 0x22c66668586897f) (w 0x2e942b38467199d 0x185c32b44679162 0x1bf43bc866c9163 0x2e361c08b8c91bb)))) (q (q (q (w 0x2f6641b8f1b10f9 0x21f443589df1e0d 0x98c196867b0c2e 0x14dc2e582b50566) (w 0x215c58985530abe 0x277e4e289330b96 0x98c643cc7b15d5 0x172c4ef867f1927)) (q (w 0x11f459f49df9bde 0x1ff42ef80e688fb 0x2c4c2fb82a30a2a 0x2cfe2e589330b6e) (w 0x17e4219866501cd 0x375413186658a9a 0x2cfc53985cb0cfe 0x29bc1318aea967f))) (q (q (w 0xe92575c9df167e 0x1ff443e831b04e2 0x9c634d86e30e06 0x98c2e58c8d0bf1) (w 0x277c59f8a6f15d6 0x29cc30b865495d7 0x1dc443e8a230636 0x16ac1ae8aeb04e2)) (q (w 0x29bc13185cb0bf2 0x2b1c41b89df167e 0x29bc1c5882513be 0x348a138c9df167e) (w 0x21844128c0f1376 0xcf442b814b01fe 0x277e0f882ff03ea 0x1c943b38b7110a1))))) (q (q (q (q (w 0x28bc69186e1122e 0x215c4ef8e8710b6 0x277e1cd8b5890a3 0x36944bb827110a1) (w 0x29bc4ef8a1090a3 0x9c44efc3bf0b96 0x11dc15a85fa945f 0x18d41e18cb1065a)) (q (w 0x11de4bb85cb03ea 0x2b1e41d8f2b0fad 0x4543fe86751a7d 0x98c575c32d0bd6) (w 0x13143408ee31962 0x214451784770986 0x11de6d289770b96 0x4545d880971c99))) (q (q (w 0x34fc3fe8bff12d2 0xcb42f582b50cea 0x25dc2e581f11962 0x277c23b86171b4a) (w 0x29ba23bc2711b4a 0x98c53746818736 0x2d8c1e183fd0bfe 0x17fe2e585150976)) (q (w 0x29ca428c7a3106d 0x7d423b89a50bfe 0x7d41c5863288ef 0x11de2e584770bff) (w 0xa8c319c5df0ff9 0x27cc50e830a934b 0x19ec31281ed0786 0x28742ee88688617)))) (q (q (q (w 0x1e624efc3c313e6 0xf0c4f98a1d0bba 0x269471389df0616 0x11dc2e5867b0c4a) (w 0x15b415982a30ffa 0x172c6d485cb0cfe 0x321a185c977065a 0xc2e23b830b056a)) (q (w 0x3a224d2c5650785 0xc2c2b489a5198a 0x19fc33d862512ee 0x11dc64984770b96) (w 0xe6c2e58aea8617 0x99c1ca825d04c6 0x11dc53789c488ef 0x5b40df430b8616))) (q (q (w 0x31ec15187f288ef 0x18962e58a6f1b52 0xc6c33a89690fe1 0x158c563832d0bd6) (w 0x27bc131839b0b96 0xc2e312830b072a 0xe6e284896f0a1d 0xad433a8c990a99)) (q (w 0x172c1858715065a 0x11f62db847c856b 0x172c23e8b090e31 0x20dc18582b51cf6) (w 0xc2c1cd830b0e2a 0x39c219854c856b 0x30cc2a6447d8c76 0x11f428a8ad11612))))))) (q (q (q (q (q (w 0x1a0423ec5cb0e32 0x11f462d87f28a2b 0x158e15187fc88fb 0x11f628a8c7b08f9) (w 0x14563b8865910f9 0x5843a983631b11 0x21843e98837104a 0x7c411f80248c4b)) (q (w 0x34ac15e87fc847f 0x2092340c8230716 0x17743fe82a3047e 0x39a340c2ff0d02) (w 0x2ffc33285fb169e 0x176c2ee87fd0546 0xc6c31046658b96 0x1bec3a98313062e))) (q (q (w 0x284c37886ed0eb6 0x39ac3e8883506c6 0xad412586690cca 0xb1c138897708fa) (w 0x3ae4418424b8d02 0x317c2be88208ccb 0x195430b86790a6e 0x1bfc38088930e7a)) (q (w 0x20a46d38819074e 0x217233cc5f90b56 0x1cf4509857d1e1e 0x1a0637d87010dda) (w 0x1f1c2be81611b15 0x1a041d384031062 0xc6c0b088648807 0x1a6c50986651b62)))) (q (q (q (w 0x100c35e857d0e82 0x19e429b8c5f05fe 0xd741318beb08a6 0x11f431d85ff14de) (w 0xad44bb824b04e2 0xe9a201c2ff0b96 0x20b4340c655112a 0x1ff235ec469109a)) (q (w 0x1af42ef8719975e 0x17e42d5825d08da 0x29bc1ae826317d6 0xad44bb824b0c76) (w 0x29cc30b82ff0b96 0xbac3f4475b8806 0x177c24087fd022a 0x29bc5f5825d0866))) (q (q (w 0x92c31d85cb1422 0x4563ad840304e2 0x21944188dff10b9 0xbae509876d0de2) (w 0xd0c6dc827b18d1 0x1bec48b86ed0f06 0x19944a287fd052a 0x19d442b82eb1a5a)) (q (w 0x1d6c08a86bd0c8e 0xb1c2018a730c2e 0x17e422985ab0cf2 0xd74131825d17d6) (w 0x92c31d8a6f0bfe 0xad413885cb05fe 0x1a0208ac97708fa 0x21f441b824b8636))))) (q (w 0x17e42d58977056a 0xa5608a8def0b96 0x31bc2148c7b1479 0x13042b8811516b2) (w 0x98c33f82710cf6 0x9c623e85cb052a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,10847144907794660253719),(12,1035928528602734689),(14,87421443186823),(18,8486322025807343861928),(22,69521278340602505079373983),(26,810742501195522185),(28,524949448326762068645235622033),(32,76473708761179823164465352),(33,4612122900030191558685),(34,4237528169261099874800303179665015762296455185),(39,703177750375228977241928114187),(51,11806461178465904492561),(53,12618117929805699014681),(60,515044718053547159299254493320),(65,9150512881256066441231),(66,8892344068353730928655),(68,12617969311018801094687),(69,23575750664013640577925126),(71,7674777866107433869448),(74,963884132261617799),(89,68010158004608361229951128),(90,7379494858986439647366),(91,75263934301245466616209552),(94,586846450401634976841080094856),(96,27808651527870649867649046),(99,1085473625216540847),(100,435608955238943130092068502454892681674762),(102,2332729673507802052770283804803104),(103,34456525915544701768908806),(112,65893393987035604224016527),(115,1139547611097399374),(116,1085495067505189033),(121,66497856869814173953056908),(125,66498742214450520209424524),(126,995394484165582994),(128,72844901764127625510502540),(138,1139543208486658103),(140,100615582834826),(141,7969961800084342595720),(145,932347389729431687),(147,1085484072322023622),(150,968370137823592586),(154,963870386419859607),(156,121510599188622),(174,76473708761179823500034248),(175,1085466478122492076),(181,1085481322938507406),(198,981871590655615111),(200,1008889889078911009),(204,1013431426153570446),(206,139102583791803),(209,8154433764214355206280),(215,66498447197157976588845200),(247,222104838832168),(253,11437526291494759424041),(255,765690008891220007),(258,1117019163707097185),(261,8486466127796045029423),(262,114363102060679),(263,1581239),(265,9150634525732053311656),(272,117277610963797497126060049),(273,33853797224871843798065196),(275,96218677321870),(278,1049440979571302569),(286,299610809168213914324107051039),(287,8486344547104082747565),(290,8080637770274096636019),(293,36574286156377732552253472),(294,282266651374322594358569009170),(296,132504104665263),(297,1414190210337841178),(300,1116998272919207993),(301,1121528813467705501),(306,62871669594184056575180936),(307,139104395993303),(308,66498447057536491931697290),(312,76473450430170255375958071),(313,4665493998454194643506903682244640),(314,3288653839),(322,76473745654660274002067614),(324,8782716688776668839248514517295126),(334,33851841631294956146851856),(336,6457139632106493821062),(344,139101174341777),(346,1139543208486166561),(350,1085470876840091821),(351,74962293196215708481609896),(354,11585073224685896048666),(357,1085487920612253835),(359,126457864642705),(361,102816485367922),(362,9298023790046486437952),(363,102816350888050),(365,819754100241612915),(371,1747449987371507729),(372,106115490013355),(376,9150449855604658192552),(380,134702725243050),(389,9335169526507382431777),(391,7505115550092362133623752429551632),(402,8486434621845811880075),(404,8043645194136902647841),(405,8043712773423704948871),(406,1008911880117420065),(409,2398324453952576544793),(424,846779545692618803),(435,132504104542361),(440,160950642849342197247462424582),(444,14905532195049669197853),(445,37478951172067865624117276),(447,106115422871725),(461,139104932995297),(462,626471413208700860254316232860),(463,9298010295746184970396),(476,932325396946477190),(477,30830707804499984368852998),(483,3579060206902842753046),(488,936862535436583047),(490,8560329705973458714759),(494,72846304045474638944657577),(495,65289927305010855409795206),(499,7896138809287613046923),(504,75264524637605818181296335),(505,123708950847630),(507,63173790476715710720688274),(517,74961038556369229336289311),(518,8302021236950171861131),(525,7674777879852872949902),(528,113813212414094),(533,9335156006915562758259),(534,544757698065646726459652522136),(535,586849774873455586068528357398),(538,29319845736435318991872026),(554,5111783787106052069563916271141039),(560,8486515704233438339277),(562,116562259992721),(563,123709488226461),(564,9150512907648506642489),(565,1581110),(569,139104395993307),(571,87421711728779),(572,132506252378321),(577,594279228978066643760893263987),(587,120410819158130),(590,120410684416114),(592,963886882650996851),(593,981901281160478835),(594,981902380672106611),(596,28110587807869520008265734),(599,28110329535413350150782982),(606,6936818032266620067982),(607,132504104444057),(611,299616249482075199291347124249),(613,846820507706706249576388157522),(624,896316391606640786),(632,981898531509198990),(636,75264118755188602257924300),(641,136903761952921),(643,136903762042904),(644,136905372737756),(646,1121502421832638609),(647,139104932864208),(650,1945691385445941304),(651,9335092956520846590159),(652,1117016417008984216),(656,4888575735318684794046332956573725),(660,8043712744282888683655),(662,120960977551507),(663,8080619774019407945867),(678,1884366),(684,121510733349021),(685,9335169526510470668403),(686,132504104665233),(689,132503030833198),(695,67708000341195045775777949),(697,1135030815786868892),(700,1520408451906820673887040109669524083173931992390272499734),(706,123708950913169),(713,9150684056530854494322),(714,127558852591782),(718,995415378376646854),(722,128106460790951),(726,13873032473868390686808),(728,9298280541963484004523),(730,8892371099300633370793),(732,1121528812326428718),(734,932345738784112673),(735,8043618173089699971210),(742,1139543210634739888),(743,8855504620655008465011),(752,1751961834544021550),(755,37783396492999085485949016),(756,36574175444400737622622240),(757,1008911880251736097),(758,123158187483167),(759,7600923335263932129311),(768,626470504780324192504849481843),(772,13651572463043227607090),(773,79169199546399),(774,16443400306),(775,68312389427989571186147442),(776,15235178610),(777,14161436786),(778,1099002567986659442),(781,13872496542212319518776),(783,37481017459623294560436276),(784,7504798598752878630140239046606888),(785,1139534415481421978),(786,539799892430658722243904200736),(787,1139531664151781490),(788,134704470073458),(789,1139547609620979900),(790,132506252337328),(793,1425487),(794,1117027411990839411),(795,15906611389),(796,1085491219147604110),(800,12765583798203610259485),(801,66528104685657),(802,1499250),(806,1117019165787865203),(813,10551947467966604615705),(815,3914940843157395123115444261830678),(825,986402681496264843),(826,1085497266461343889),(827,39881302521181481522378353767756202124),(833,213856219643910),(834,8486466158039661658246),(835,216055242899462),(836,12618009843415447429145),(837,517519691585268614672229220487),(838,213308745809960),(839,220457719136328),(840,222652312666118),(841,224851335921670),(842,224853617901608),(843,3449143),(844,3514655),(845,3547451),(846,1860050425496748082),(847,37783211921949165929889821),(850,3350805),(851,7600923336368410181665),(853,3514649),(854,3547417),(855,3416349),(857,986391134678147211),(858,3547421),(859,3383583),(863,3547423),(864,1139527816330846322),(865,36270136028414079079350296),(866,85770296369245),(867,3187015),(868,102815008776326),(869,3186983),(871,162183602864200),(872,1918668573440794230794),(873,72845455409661261185933454),(874,132506251927705),(875,3186995),(876,1040445325188653191),(877,2892087),(879,3579078221848289452046),(881,3547447),(883,1085485721589457035),(885,3350841),(886,3383611),(887,3416379),(890,13872496542762679066649),(891,869298094524981417),(892,15906513073),(897,3547457),(898,2990435),(899,3099395317538511470598),(900,309521584070576447957808676896),(901,3318091),(902,869296444452176025),(903,222656742391880),(904,224306009833544),(905,64685206127272410331078795),(906,139104932995265),(908,1049465718582886446),(909,968391032034115718),(911,3383639),(913,284755528881373903497283764246),(914,3514711),(916,3383643),(917,27506087995559712257204238),(918,859166961513258265664530341919),(919,3514715),(921,1139516821147566234),(922,7637794320262058107023),(926,3514721),(927,76171477306276165937881288),(929,76171477306276165937889480),(930,37783396492986988307603485),(932,33853797224878442478633000),(934,9150593972440189042721),(936,1085494517682487497),(937,11806208973589243494429),(938,132505983885488),(939,284753715308100461477128036381),(940,3416435),(942,35063091916325800731099158),(944,139104395993295),(945,132506252443793),(946,4464634531228745654297),(948,37783396497499936803749944),(949,36574286124867380446691360),(950,287236849089221411937397956634),(953,8486488679886492393677),(954,1085491219147350155),(956,3416445),(957,869293696008683566),(961,3383667),(962,711652313672458273),(964,1135039610202054831),(969,7637848342013284106256),(976,96767157788718),(977,702645114417717281),(978,94905288935630121780789279),(980,626465670036393533157133615219),(984,963870386419859479),(986,8264852999535111446559),(990,842266599142613106),(997,7895909108658951888924),(999,8264843959344669401113),(1004,1135030266030686301),(1005,9150449851754554531870),(1008,8043708259925788049435),(1011,74962256302719863272710292),(1016,113262583988288),(1017,1884334),(1018,106114751774865),(1019,9298140877039728304144),(1020,8264925057129149480993),(1021,9298167939323516395550),(1023,16108011694),(1024,106115489955993),(1025,139102986346675),(1029,1008893188151312417),(1032,6368961361402918594352950725189678),(1038,9150593984536695742522),(1047,846816881224440323224990384150),(1052,8855301933380123099169),(1055,7018337710537631101633530939990094),(1060,16108011726),(1061,9298276019114752237646),(1064,864776900563828769),(1065,846818694760842776950768074774),(1066,136354474958935),(1068,9150666047630171045977),(1069,1117015867252736089),(1071,1035919732711039073),(1085,869297544567799922),(1088,106115221545129),(1090,1008892088639684641),(1091,15237960912789815353375),(1092,113813010628689),(1093,113813011112078),(1094,2629919),(1095,9150621011629736509529),(1096,1292568830941724704),(1097,3449209),(1098,3088705),(1099,596758433233301089616807788576),(1100,119311441690777),(1101,29319698112917294823981078),(1102,36574286124865180886564896),(1103,12987070831177367224352),(1104,596756620472197869228625821872),(1105,8892398120348642025670),(1106,106114684649625),(1107,2892091),(1108,106690950599804599530684447),(1109,1117024664621293736),(1110,986394433816969373),(1111,977397681265098894),(1112,1693488158186602552),(1113,12987016787981636935697),(1114,10551947470165694996494),(1115,86441775180659589822799886),(1116,1544785255830536218),(1117,842271545871089778),(1118,11437526296992653131814),(1119,136355079839911),(1120,10551974489564368805902),(1121,67706303038051334840655903),(1122,2629947),(1123,123709756252314),(1124,123709018415257),(1125,842269349062525062),(1126,6936818045462168944774),(1127,47152719137431056640598048),(1128,132506252411087),(1129,1139513522008596634),(1130,118208171548814),(1131,118208171557017),(1132,113811198828698),(1133,8302003194510626160776),(1134,1445724207648178236),(1135,11843354684208932642848),(1136,29319845686888028321480733),(1137,7600761203479598972961),(1138,132506252411081),(1139,9335174018563480813682),(1140,139104395731097),(1141,37783211921949166198521888),(1142,309521584070549411513952895005),(1143,102814874558598),(1144,240188176272882659873069162527),(1145,2580767),(1146,37783211917454912755327005),(1147,1085494518890602715),(1148,87421711769734),(1149,986403780672577675),(1150,1013431426891784399),(1151,7637816833862081413153),(1152,1040449725382910154),(1153,139103322103961),(1154,139103322218696),(1155,105559626096665),(1156,106115288629401),(1157,1139531116141191322),(1158,932345738851180687),(1159,123709286916303),(1160,1013429227197423769),(1161,123709823770777),(1162,120407194820742),(1163,3383607),(1164,36574286084320138514333728),(1165,2629943),(1166,792726452680319022),(1167,26297162157928486757777430),(1168,16926990787607296603275286),(1169,3449175),(1170,9335137995814782705837),(1171,26599578080272879938953242),(1172,3088727),(1173,2547999),(1174,7896026205551691227270),(1175,106114617548957),(1176,139101174358189),(1177,139103053766856),(1178,9150593984536427307062),(1179,2892119),(1180,8486367044206531452959),(1181,1013431426891743432),(1182,990912328974688403),(1183,113812004135051),(1184,106115422879897),(1185,106114953126063),(1187,213310893555784),(1188,1139516820677845160),(1189,1621353595046060072),(1190,869287097596584081),(1191,96217939001483),(1192,87421711753363),(1193,102815008759955),(1194,869297544769192109),(1195,106115557187752),(1196,986403780940742794),(1197,788217356300238987),(1198,932341340804694166),(1199,1085473625686343855),(1200,1400651923061030938),(1201,50478224155869445255217178),(1202,986402131471908998),(1203,842272648134213766),(1205,842273747645841542),(1206,120410952949907),(1208,3416411),(1209,105562780868657),(1210,132504104575133),(1211,139104395731117),(1212,79171347030047),(1213,74961997935707891241967775),(1214,123708951339206),(1215,8117553796213210497158),(1216,126458401448087),(1217,9335169526511208890573),(1218,1135012671697158205),(1219,138548934615101),(1220,113262583087151),(1221,19647110820264355939139598),(1222,8265123215508995563547),(1223,74962293182698311858643142),(1224,9150670557827942449320),(1225,1966183),(1226,132505715417264),(1227,1425521),(1228,1966254),(1229,96768767647783),(1230,1040445877024571527),(1231,1103499570611110003),(1232,11806208971939372072977),(1233,8892393620597305336007),(1234,1139534415615656136),(1235,981898531508961418),(1236,8043712770123626700938),(1237,1135039612819210412),(1238,1135039609665093801),(1239,13909362977973501091862),(1240,76171477306276163790143656),(1241,968388282986643591),(1242,1116998273120780461),(1243,118210050646163),(1244,2332704912893443004169322554933273),(1245,3039543),(1246,65289669010057027776749704),(1247,11585253399457786454071),(1248,968361341193633926),(1249,118208171532426),(1250,1761394),(1251,102816753819802),(1252,118210050777247),(1253,2039894),(1254,6899915548466227757198),(1255,842270998531358858),(1256,55616786497414924738887814),(1257,123709555384531),(1258,1918659564040838266886),(1259,132504104607790),(1260,9298275992726473170974),(1261,8080642291464701894794),(1262,113810124955694),(1264,136352327213111),(1265,100615985488010),(1266,120407194837134),(1267,65893320146010066409169031),(1268,13651153631026661179442),(1269,4464580488031405129753),(1270,837765749099577482),(1272,1687726),(1273,132505379938511),(1274,113810125013127),(1275,11807033205447031390240),(1276,309521583664748077784295014425),(1277,96216797241383),(1278,42041297796418856933272514776873041942),(1279,37222278495847171376844260680000602142),(1280,1139531116342493384),(1281,120410348970131),(1282,1139540463198052466),(1283,990912328639144083),(1284,968387732693991562),(1285,103915594293390),(1286,788221204657979531),(1287,837765749099683982),(1288,9335169523761758765171),(1289,11585073225236054728730),(1290,96768432914478),(1291,1139540462795399282),(1292,1085481323139809415),(1293,981899081869263046),(1295,132506722107441),(1296,102815948431406),(1297,9335137990317962666160),(1298,123709756735695),(1299,1085491220020134095),(1300,8892118868581690892434),(1301,113810125037703),(1302,1139544860908855483),(1304,1085494517749383337),(1305,1040449725315760270),(1306,66499000716595771708375155),(1307,9150598488137800417432),(1308,936862535503962271),(1309,1085485721589465289),(1311,123709622509772),(1312,136904298930380),(1313,72846525428928118129041574),(1314,103366643671194),(1315,123709890977992),(1316,13872496542762007986201),(1317,1139544862251253969),(1318,932356186829086879),(1319,990912325082046578),(1320,12953493680),(1321,515043509754858294182025461899),(1322,9150454358654328406168),(1323,87421510361227),(1324,113811198828691),(1325,6899902034917157068915),(1326,9003029042994028437618),(1327,15101296841),(1328,8302021240799134081227),(1329,12987588745134313046033),(1330,1139544861244612796),(1331,29319808829440772280672285),(1332,3579078226246335963158),(1333,120410617782426),(1334,10551929440923711389721),(1336,123709823754385),(1337,139104597278893),(1338,990912328639299788),(1339,16926990841650492131688462),(1340,4612122915974116999197),(1341,138554371711148),(1342,986391685037965471),(1343,1085497268139204777),(1344,9187564043225106227246),(1345,1544788004408262688),(1346,29319698144468883111936022),(1347,10551947470165694996502),(1348,132505110650929),(1349,113647919311233919278841905),(1350,76473708756653131980701811),(1351,1135039612819579088),(1352,7121253956603356496011),(1353,29319698112917294823981070),(1354,10551803340134145040406),(1355,83566574952471),(1356,711654513233231905),(1357,12765709902292852490266),(1358,114363102093451),(1359,29319845736440270149648410),(1360,1544765462205054998),(1361,76473708756653131980742771),(1362,106115221495953),(1363,139101174431901),(1364,1121502422637977753),(1365,1085463729074856075),(1366,1008889885924991001),(1367,1842040971433844776),(1368,118204010274841),(1369,1139547609687883890),(1370,1544764912113598486),(1371,8486466158589753508040),(1372,10551929453568162258970),(1373,130307229155533),(1374,12765561280205473407007),(1375,29319845722928921377816598),(1376,11437373169657520209951),(1377,8302021239149329752179),(1378,626472622171535567917967384691),(1380,132506252345520),(1381,869297544366366874),(1382,98416962257043),(1383,1585381974309797920),(1385,76171477306277264442646680),(1386,109412078436487),(1387,8523382166934332252302),(1388,123708816728209),(1389,783720904639373466),(1390,86871619592215),(1391,596758433233301074223644999712),(1392,981886983818403975),(1393,1121502422503948460),(1394,136902151184556),(1395,950359589014364275),(1396,1292580927314640918),(1398,1139544860908806301),(1399,103366643605651),(1400,1085473625619161213),(1401,15502942297),(1402,9298244508215709925551),(1403,13651113095330674655303),(1404,118208171483271),(1405,136349642858551),(1406,106115557032093),(1407,132504104689837),(1408,120960977616923),(1409,986402131270672523),(1410,86445058993852977741291542),(1411,66801232157986431163744398),(1412,139103053611165),(1413,1085468127255675049),(1414,716158662817693830),(1415,132504104698001),(1416,13652184952592550117426),(1417,132506990485680),(1418,1135039612752363721),(1419,130305953980587),(1420,116008611299462),(1421,6899902032168378056819),(1422,29319845686869884500394006),(1423,6936818041062914310258),(1424,118207768879242),(1425,11806479192865622130720),(1426,132506252443860),(1427,9335065932723656450247),(1428,132506252443863),(1429,66196584758190690435940467),(1430,6936818041063652671602),(1431,65289816507438526236926088),(1432,1139544862318362829),(1433,9335169526510873321587),(1434,11806479192865622065184),(1435,1139544860908806325),(1436,139103321661585),(1437,1117013116661686386),(1438,132502963167313),(1440,9150449851753615007760),(1441,1013423729169129617),(1442,986403230916870298),(1443,1139544862318100653),(1444,91819892392071),(1445,113810125045905),(1446,8486479672687237652682),(1448,9334894774494520754291),(1449,93696068076206599713513494),(1450,8855121781696299016225),(1451,14020088512500852293692),(1453,10551929453568162258958),(1454,121510599155912),(1455,1135039612819472587),(1456,9298280541962209190092),(1458,111611101716619),(1459,113812742332555),(1460,86441553801713007995387935),(1461,8080637785666051260531),(1462,128107736064201),(1463,9334894770645156020338),(1464,12618090910408166268950),(1465,12618090910408166268998),(1466,74961702832842558601289880),(1467,119861331747017),(1468,309521584070535900715876286496),(1469,7121285482350571135129),(1470,616566985831266862540575596744),(1471,27808651550416138681237526),(1472,16926990841650492131713038),(1473,1139531664957284466),(1474,132504104632497),(1475,1085495068377948360),(1476,7600743172038122463310),(1477,1139544862250991793),(1478,869297542957056114),(1479,113810125013137),(1480,91819355553930),(1481,111611974123661),(1482,284754017687192385712879280150),(1483,932341340804718745),(1484,5866758252255423635590),(1485,4612122915974116933661),(1486,869297544567668850),(1487,14020088505352482938909),(1488,103916399558813),(1489,1842004685268148230),(1490,123709890822301),(1491,1013428677374443677),(1492,8892312547558212370639),(1493,102816485294234),(1494,123709018439833),(1496,1040428282691068039),(1497,8892380109248801398926),(1498,68010047157495888950247560),(1499,932356186829086859),(1500,981904030141407378),(1501,8486322025257252274310),(1502,968376734893293702),(1503,12654903332112488210463),(1504,102815008792718),(1505,120411087610010),(1506,936862535235526815),(1507,139103322177693),(1508,986401580642394259),(1509,139103322177681),(1510,68010194627865137105731722),(1511,13024536289673212559420),(1512,123709823770769),(1513,106114684625049),(1514,106114214731921),(1515,106115490029721),(1516,614091105973980454832044433440),(1517,127008626122806),(1518,106115221594269),(1519,932341891634348177),(1520,8597119600884155211944),(1521,109413622153383),(1522,1049465169229701254),(1523,1040428282691272873),(1524,103366643761299),(1526,1085494515534741673),(1527,10551947455322220896270),(1528,1040445325121503367),(1529,1008893188419747873),(1530,1139531116678127770),(1531,9297870667657008095262),(1532,932341339932188810),(1533,113811198722191),(1534,1085491220086915229),(1536,98416425255046),(1537,69520097636387947350704262),(1538,130304208887976),(1539,1761486),(1540,7933036814229268979851),(1541,986402131404865678),(1542,120407194714251),(1543,111829918476942290041921591),(1544,11437499272096421175334),(1545,1085473625619234989),(1546,11437526291493953937430),(1547,76472638732920062094139546),(1548,123709756670152),(1549,963870386017198219),(1550,309521584070553915114050027549),(1551,1135039611141693582),(1552,123709555335325),(1553,1040445877024710791),(1554,12654984380961251581974),(1555,1139540460647653546),(1556,788217356501565579),(1557,284752808613717738307371589654),(1558,1859699),(1559,1049465171377447046),(1560,1035947225669755014),(1561,1121528814205788361),(1562,1008911880251637793),(1563,7600896314770914394139),(1564,12987070831177165439005),(1565,26296202859679909463449614),(1566,96217938968711),(1567,96217938993287),(1568,120407194804371),(1569,11843327641718031310870),(1570,7121280980950436929708),(1571,7969961829224621981831),(1572,96217938935951),(1573,11843647428077900193814),(1574,846779546095444138),(1575,986399381686542483),(1576,9335137989766931775669),(1577,101716571013289),(1578,9150593986729276547159),(1579,995415378779332754),(1580,7969898747490334834823),(1581,9335169526511208620205),(1582,842272098110136459),(1584,106115221545105),(1585,8892344070006086434985),(1586,118208171581587),(1587,1121502422503882920),(1589,98967926169768),(1590,106115490021547),(1591,1139547610761625714),(1592,8264929567876005888033),(1593,1139544862250991788),(1594,139104328556725),(1595,6789199049178161004692),(1596,8892199941622327533721),(1597,1892466),(1598,86871888371745),(1599,87420772081710),(1600,100061396852759),(1601,792729753027223687),(1602,123709286916241),(1604,123709555277981),(1605,132503232192558),(1607,1121499673859096746),(1608,837766299459616934),(1609,9335169526508457140338),(1610,9334921798841265389721),(1611,1135039612752502985),(1612,1121528814205984944),(1613,1837521980254511180),(1614,1085491220020134100),(1615,12765664863547799822362),(1616,132505379938449),(1617,990912328639144093),(1618,932341341542989970),(1619,1117024664621424808),(1620,69520872417657291294367878),(1621,1892438),(1622,123709487816849),(1623,126997284249623),(1625,1499222),(1626,869293695874433181),(1627,5030634339232965133009376467329192),(1628,123155503587415),(1629,106114617548942),(1630,123159664853081),(1631,1139516820946280621),(1632,96768768655499),(1633,557138306461838821665126088838),(1634,132506252288153),(1635,117578587760862821385158673),(1636,981898531710288010),(1637,1135044011469701289),(1639,123709488234700),(1640,7969822201690302128264),(1643,87421443252359),(1644,534855084482648927517646463110),(1645,120406858768467),(1647,1067455378080784550),(1648,569518312424582741825109966982),(1649,8892344074404871397580),(1650,4219253764885110406635521900691482),(1651,7084252339176946802713),(1652,96768768565387),(1653,96216865103902),(1654,87421711663243),(1655,100615985512601),(1656,702645114417979425),(1657,11806208973589243486237),(1658,96217938968721),(1659,8265010639266368323617),(1660,968361341596287110),(1661,103366957998188231465033759),(1662,824246153319178382),(1663,1035945026109628550),(1664,76471937635017831065223308),(1665,8892267494516890919078),(1666,118208171581585),(1667,96720965439677298989531168),(1669,1013431426757615773),(1670,842273747646120104),(1671,65893947393870761792094364),(1672,1841989291971141638),(1673,990912328102273181),(1674,103367622207080622914215958),(1676,9335137985368885264541),(1677,1040437628540108969),(1678,8080516174183870578843),(1679,123709756498077),(1681,11437499272096421175318),(1682,1139513522210095258),(1683,846779546028318867),(1685,1884207),(1687,3039519),(1688,85765866643483),(1689,6862981525173181931655),(1691,1558357077675171922),(1692,623996740321928747607938793624),(1693,11437373169657520111647),(1694,968358042658816138),(1695,1687599),(1696,1013431426757140633),(1697,8486213926217247629345),(1698,106115489980561),(1699,93469830922286),(1700,932341891634372743),(1701,1824026575072108616),(1702,8043645194137707954209),(1703,1837537373954220104),(1704,846779546430816403),(1705,1139514622124327080),(1706,96217939001489),(1707,14352026281799475060742),(1708,37782510950181810334679046),(1709,7637789812264853913735),(1710,87421711687819),(1711,716158662213771398),(1712,123708951093393),(1713,1966159),(1714,106390084357094681826557981),(1715,72846525437937515333279914),(1716,123709555335313),(1717,36574286205931623916429337),(1718,123705595469969),(1719,138554371571901),(1720,96218407903247),(1721,544755279439176704206725947536),(1722,1013430326574809241),(1723,11437733493362508881970),(1724,1751930493697449994),(1725,1072109273214080734491128037431),(1726,864778000343892001),(1727,8597218666330316988586),(1728,12765583798204147130397),(1729,9187577559522083152025),(1730,16980426977),(1732,11843327642267988451354),(1734,1013430876397731993),(1736,1085491219214639249),(1737,136905372737755),(1738,136904298856652),(1739,1121520017106133149),(1741,459421591307386920),(1742,138548934844507),(1743,132505983983792),(1744,123709823778905),(1745,1085495068646301872),(1746,139104395993304),(1747,9150449853955188408377),(1749,1085494517279613073),(1750,76473450434699150415782092),(1751,1966310),(1753,136345952133207),(1754,9298276025712023183453),(1755,1418650926796947470),(1757,12027628456416746266630),(1758,86871888822305),(1759,100063678832697),(1760,299616249518986732075724759071),(1761,932341891634348167),(1762,96768164479022),(1763,792727003308638254),(1764,96768433111086),(1765,27808651527885493341773846),(1766,26296202859679909463449626),(1767,842267148361449518),(1768,842268248410013742),(1769,120407194804369),(1771,1085473625686343726),(1772,86443951896472381909368863),(1773,1135039612819177521),(1774,10552357313124948500494),(1775,136343804387383),(1776,8265069192108837552161),(1777,12618469225971206258775),(1778,299610809242086470554723893254),(1779,16107814959),(1781,123158188507169),(1782,79167991570447),(1783,2039922),(1784,95667175546895),(1785,215421213946507966182341214239),(1786,10552249232232993202190),(1787,240186664156269352916145717279),(1788,9335043392731394293913),(1789,1544752266454679566),(1790,37781108803954885181751310),(1793,309519768837001462063827255318),(1795,1135039612819316912),(1796,138553095626845),(1797,1085473625619013777),(1798,132506721984685),(1800,106111194562672),(1801,10551974491763392094230),(1802,79171347030045),(1803,139101174407321),(1804,986394433817034909),(1806,106115422855313),(1807,26297162157915841098891286),(1808,1008911880251703329),(1809,711654513232846881),(1810,1966127),(1812,8855139800492855271457),(1813,8855364982675931406369),(1814,1499183),(1815,284753715345052498618726211606),(1816,869295894964797597),(1817,1085481873164558512),(1818,869293695404581009),(1819,1135039612752101545),(1820,1135039612752240809),(1821,14905261979072161218600),(1822,132504104665104),(1823,117655865139289),(1824,12987052816778924843040),(1825,1085494517749522601),(1826,105563586043937),(1827,8855446079355061403737),(1828,113810125070475),(1829,120407194738827),(1831,936862532618076299),(1832,12953518141),(1833,119857237205085),(1835,6862873421734660751393),(1836,117657945710681),(1837,8855148809893817745441),(1838,118211392823431),(1839,8043492068451037167649),(1840,120407194714246),(1841,1139531664017686696),(1842,123709756219537),(1844,132506252435609),(1846,139103322202320),(1847,106114751733806),(1848,96217939026059),(1849,106114684649640),(1850,106115557072924),(1851,8486466158038588162219),(1852,37781108803955435071840270),(1853,123154966519841),(1854,105562780737569),(1855,914327493124669579),(1856,85772108046369),(1857,255041945254986797511415685137),(1858,1008911879848984609),(1861,93469629595694),(1862,86867928424477),(1863,864778000343957537),(1864,85766269313055),(1865,86871888109601),(1866,123158188458017),(1867,1966286),(1868,1139531116342124698),(1869,8486511185786645037089),(1870,106114617516185),(1871,86867928686625),(1872,106114617417881),(1873,123709555286161),(1874,7600923336367873310753),(1875,1085463728604979342),(1876,1139516821147476125),(1877,869293695672983697),(1878,67706967188404633487999009),(1879,1139534415615697111),(1880,72846045642424522435133473),(1881,105563720744993),(1882,104577839343829602439716895),(1883,123709488234649),(1885,120407194837142),(1886,1121528814205608112),(1887,9335169500119573962904),(1888,5608458770086332391440),(1889,87421241925678),(1890,1747449987975569480),(1891,309512515282083774287235506190),(1892,10551803340134145040398),(1893,963857191877664907),(1894,230281935322067132098109628426),(1895,10588822942266880737311),(1896,1540348726211035158),(1897,72846082531392026856136735),(1898,309521584070549423609117614102),(1899,26297162157915291007500302),(1900,284752505349182113926925770781),(1901,284752505349182113926925770778),(1902,139102986379445),(1903,132503030800430),(1904,69521389070624137638699208),(1906,1040445326933418126),(1907,1121502422705242284),(1908,75262753556493017099337870),(1909,9187577554574280925337),(1910,1292581477406097430),(1911,8043712753078981705863),(1912,1035945575932190859),(1913,9187564032779678744752),(1914,932332544376094855),(1915,936862532618010763),(1916,7637821337461775802507),(1917,1139525618113151153),(1918,9335065932722179743897),(1919,7600878292668978028559),(1920,869298093518168209),(1921,123147517157405),(1922,932341891298746414),(1923,36574286124867380379582496),(1924,74961665479920170859692064),(1925,4543650976844674457477683794411550),(1926,1139531665762771132),(1930,96718677800160054364004384),(1931,230281330858954635311359008774),(1932,16980582625),(1934,972877035583225992),(1935,85764121813009),(1936,85771570913311),(1937,105555331112985),(1939,128104447197230),(1940,16980385975),(1943,1022573837773095336522956595222),(1944,4543710409148386094868209466605594),(1945,123709018407069),(1946,916113412467674390415538610231),(1947,1499200),(1948,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538691,get4 s2538691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c430b8c93168d 0x9c608a8def022a 0x249448242959b0a 0x281423c8271052a) (w 0xa5608a82710b96 0x19fc13184790bf5 0x9c42e58a05052a 0xad45ec4271822a)) (q (w 0x19ec26084790c2e 0x9c41ae8c6f0cfe 0xa564bb81150b96 0xd74637897713c1) (w 0xbae08a85cb04e2 0x14dc4e28f0910ad 0x31bc30b829505d6 0x9c41ae867f0cf6))) (q (q (w 0x4562e582b5022a 0xc0a138c5c50ce1 0x30d200bc305002e 0xe44587429599ee) (w 0xf0c01b80c2856b 0x17ea175c2bb1942 0x100e15d85c90852 0xebc0a883910069)) (q (w 0xd625d84c31212 0xf0c175803700f1 0x1f9471180351942 0xc2c5f984030576) (w 0x17ac10788130e2a 0xd445287b4806b 0x1c5415d88130616 0xd62f58bf3041e)))) (q (q (q (w 0xc2c01a83971001 0xde10788130e2a 0xdc01a83971d61 0x265a01ac7e90bda) (w 0x388443683971d5a 0xd60d88569006a 0x1f343e28dc10fad 0x1eac5ca87b2806f)) (q (w 0x143c2728037038e 0x2a5c54c847b1d46 0x215c3da820f1026 0x24140d88e8f033a) (w 0x6c43da85530a6e 0xdc6428cce806f 0x2a643da85610aca 0x74c01a40378362))) (q (q (w 0x1e6a01ac7b9006e 0xe5c587886b03d2 0x2a8201bc5690f72 0x2a9c1638b710622) (w 0x67441388631c8e 0x2dc4459879480f3 0x546392873d10a6 0x216a175ce571041)) (q (w 0x348c370815118ce 0xecc117831105d6 0x1ff44978d45076a 0x6741cb80790bb2) (w 0x215c1078813020e 0x15a42af87b9006e 0x104a01bc5691d2a 0x264232844b16ca))))) (q (q (q (q (w 0x31d203cc3c3079a 0x83c52a87f3055a 0xed41cb863d0c8e 0x54601b8aa7072e) (w 0x22175ce710c65 0x210c1758c6515f2 0x20dc0c881eb00f2 0xdc0a88e210f72)) (q (w 0x15a42b5855f0ada 0x1e60f587ce806f 0x1ee403c8ce71065 0x25c60d826480f3) (w 0x1540de415199ea 0x6f613280bb1836 0x1ff40de80991a7d 0x177c3e0415182a2))) (q (q (w 0x6f604c80970f92 0x99405d80550381 0x1ebc2ef87a684cb 0x26404b81bd03ba) (w 0x2f2c1ff8c8504ca 0x24143d180791d1e 0x1e42b08565106e 0x28fc0a841bd806e)) (q (w 0x24145e58c8507fe 0x15840de820f006e 0x4fc5ca41518aca 0x4fe0b081071372) (w 0x1e543e681db0f65 0x67409f878c84cb 0x76c107881310ae 0xbae3238d84827f)))) (q (q (q (w 0x9940de8537027e 0x1f5a09fc0370aa6 0xffe18f830b8c76 0x1b843928d150615) (w 0x1f146c283ff1a46 0xbac42b819d020e 0x6f41078813027e 0xdc2a9815104ca)) (q (w 0x4fe01a87e90f72 0x1fe20a8ce230fc9 0xad46a28e290bb2 0x328471542658722) (w 0x9940fb803908ca 0x4fc15883bf077a 0x1fe201cc1bd006e 0x70c47180970bbe))) (q (q (w 0xeda15ac129171e 0x7dc15b80b9046a 0x2340e0805504ca 0xac457c82b50012) (w 0xad618883b6846b 0x1b8c0fb8d23056e 0x1f145b8872704ca 0x215c0ce87cb020e)) (q (w 0xe449987cd046a 0xac4107881303be 0xd401b813f02a2 0x1ee409f886b037a) (w 0xd601b813f110a 0x1f4a01bcd231049 0x4fe43580399c2a 0x25dc1ca8b8b0769)))))) (q (q (q (q (q (w 0x7dc77e803482a3 0x158470b863502a2 0x2de01a813f016e 0x60452d8adb1635) (w 0x2324345800882a3 0x5420dec561134a 0x254c0de818119de 0x6fa0a8c13f006a)) (q (w 0xe720dec117176a 0x2cbc0a8833b0c6a 0x26942888cc50076 0x4fc2b0803503ee) (w 0xbc4639403b816e 0xbdc639415183e6 0x5460f981511986 0x7cc17a82fb1985))) (q (q (w 0x47c6628150846b 0xfec78e811d046a 0x2dc4d285111192 0xd409f803b0ac2) (w 0x3c7408e82351dd6 0x144446483f907f6 0x4fc01d8561134a 0x6f4004403b806a)) (q (w 0x14345415183ea 0x47c78c89b4837b 0x6f40a8800707ee 0x144446483fb165e) (w 0x2dc01d81f5134a 0xee09f8561006a 0x240c05bcde70ff9 0x4fc01a89771262)))) (q (q (q (w 0x68a0a8c03b1afa 0xd477e83fb0e1a 0x16040a8803b1afa 0x15944828bad027e) (w 0x2dc201ac035027e 0x6da01dc48d1172 0x35c16d413f9dda 0x5461aa81a905da)) (q (w 0x25220d1c6190ec9 0x14fc54f41bd9d3a 0x9960c08a5a846b 0x140fb82111451) (w 0x69c2b7803c8563 0x7dc07b8cd1034a 0x2ad201ec0570482 0x13944098b71058e))) (q (q (w 0x28c1088290856f 0xbd6760879685d7 0x12f2185cdb510dd 0x354c0be8be9050e) (w 0x82410882650012 0x57c74b42878c92 0xe1c4b383548677 0x7dc1ee8e96872b)) (q (w 0xe540548c2d073b 0x192413280a30d92 0xffe18d83a687ef 0xa1c14783870675) (w 0x57e0af8aa28807 0xe5433d802b1485 0x30b40e2835505de 0x31442f883d485df))))) (q (q (q (q (w 0x1ca428f85370cfe 0xeac43086fb091a 0x61436488370636 0x30b40ce82ef02a6) (w 0x100c0af8e970526 0x204c1fb828f04ca 0x192442b82870c76 0x16a41578ca685df)) (q (w 0xac0f987a300f2 0x1b2441b815f023a 0x7040e1816f069a 0x4761478291185a) (w 0xfdc08e82ef10f9 0x4760ce82870c76 0x16a42fa82331155 0x232a0afcc2307b6))) (q (q (w 0xa3c08e815f14b2 0xa1c61683f70522 0x57a08ec7fd0c76 0x296400486d90422) (w 0x1924132863b185a 0x8ce1ae8a7c82bf 0x255a132c2ad0769 0x3a5a132c2651c72)) (q (w 0x99608e826502be 0xa1e05186c91489 0x1b241ad8acd1635 0x1952148c0a30c92) (w 0x21fc4d586190b56 0xbbe37f88931d2e 0x2f321cac31b074a 0x1e8c5aa819117fa)))) (q (q (q (w 0x34e0df895301a6 0x25cc06982ef07fd 0x312441b831b072a 0x192431d881310fa) (w 0xd741488283069a 0x99408e815f050e 0x22069c097013a 0x5f40c0834d05d6)) (q (w 0xcec14741918382 0xa1e0fb815f0412 0xb042468a7d10c1 0xe92148c6070c0a) (w 0x1e042d587031bb6 0x3a5c43e866d0ed2 0x161c42a42ef90fe 0x21f430c865709ca))) (q (q (w 0x163c38285c68677 0x1e0c1d2829104ae 0xcec3b887670e06 0x3a5c2f18537083a) (w 0x88a148c87d0c32 0x195c32a825709de 0x1df43818893074a 0xbbc1488b570f02)) (q (w 0x178c30c881313c2 0x21f474b887f106e 0x57c14382dd0b2e 0x261a0afc19110ae) (w 0x34c0af88371782 0x18ec069c11d04ca 0x327a08ec7fd0c92 0x2a0474b415f8a82))))))) (q (q (q (q (q (q (w 0xffa0c8cd3f10fa 0x1554651426591be 0xa460918018850f 0xbbe18d84eb0bd1) (w 0x2a6219dc3810769 0xee461a4395975a 0x133c4948658874b 0xfde2c58e208773)) (q (w 0x254201c1230fe5 0x46426f80df0266 0x4ce58385828233 0x244a08cc6490231) (w 0xe9422844298aaa 0x83c20785bd0852 0x18c22844298006 0xe9461a806d034e))) (q (q (w 0x161c1078eb30006 0x2ee462b849f0972 0x1294322406d8852 0xe9606f84df034f) (w 0x1ec43584eb027d 0x2664228887d144e 0x128425984b50c7e 0x1b424380ff0c8a)) (q (w 0x103c5db87e91d96 0x37c08c83a510ae 0x1ec6fd406d89be 0xf142438c0b09a6) (w 0x4662938857081e 0xfbc1fa808f1869 0x4642de8b030aaa 0x3acc70f408f841e)))) (q (q (q (w 0x23c299815302f2 0x103c1e2820f090e 0x19241f0408f90ae 0x3fc0474119877e) (w 0x23e03684dd0fd2 0xac0478119093d 0x2403684dd01be 0x1b606f806d0056)) (q (w 0x834487864d092d 0x23e03680df0276 0x112c29284091b19 0x23f448885868233) (w 0x8c09a808f133a 0x23e03680df0276 0x4641d2c8fd0b0d 0xac09a808f0a26))) (q (q (w 0x1b406f813b0046 0x3bac4e689ec811f 0x17d46e141198cce 0x121469587fd0232) (w 0x83404780290006 0x8c21081350a06 0x267c036813b0056 0xb3c06f84a1077e)) (q (w 0x1b406f813b041a 0x2a0c26741199bde 0x21f443584eb0853 0x215c24380ff08cb) (w 0x4ec1068453011e 0x46608c806d01be 0x1fa43cd81d710d5 0xb3c047811903af))))) (q (q (q (q (w 0x1b406f813b041a 0x114c23288568233 0x9a45f942cf8c76 0x12e416787e708e2) (w 0x31ec1fc84a10966 0x149408c85950c76 0x83422884210a56 0xc09a848701fe)) (q (w 0x4ec011802b0052 0x23e047806d01be 0x4ec011802b0655 0x23c24f83c100da) (w 0x1fdc2be406d81be 0x2efc267408f8f2e 0x1b626f806c8233 0x4ce249890f0265))) (q (q (w 0x4d648784b313a5 0x162c2c48a471771 0x83406f81371192 0x1912167c13509be) (w 0x37c2c184b50942 0xcae03682cf025e 0x26044b2890d0895 0x2ee425984a118f6)) (q (w 0x4bc09580df0656 0x215a167c06d059e 0xb3a195c06d025e 0x103c6054135826a) (w 0xf9c0e042cf893e 0x4ac06f80a90012 0x112e4cc806d025e 0x1332232c9e300d9)))) (q (q (q (w 0x69a23ec57f126e 0x18ec10544818ce6 0x7b4229857f10b6 0x121631d885a8417) (w 0x133a25ac09f1ded 0x82c39b871f197a 0x10a2105c487096a 0x114c2388e8505ea)) (q (w 0x37c07f8481090e 0x4bc08f820f026a 0x1b4232844b0656 0x8142528dee85eb) (w 0x10a62288649081e 0xf141f0848508f9 0xefc38984530852 0x82c3fe83e7059e))) (q (q (w 0x4d424380ff03da 0x27c195812b023e 0x37c036812f08ca 0x103c0d341ed85ea) (w 0x114c1e2847c834f 0x13b40d3844d08a2 0x2bc0f68e850f5a 0x3fc232809f05ea)) (q (w 0x83c09a80df090e 0xcac036812f023e 0x1ff2057c13510d6 0x1b6c2be411f91b2) (w 0xf04204849e826b 0x104c29581c0834f 0x29401584510842 0x2d9a0f6c06d1632)))))) (q (q (q (q (q (w 0x7b40578c1b09ba 0x31ec1f040af80da 0x129424f83bf16ce 0x4840f6800301be) (w 0x3032057c06d015e 0x7b4057806d013e 0x2be3238dae80db 0x330405c822b1c61)) (q (w 0x90448480570556 0x37c74e803c81bf 0x2eec03082411212 0x119c001820f0c8e) (w 0x13ec457403d8142 0x242471840df89b2 0x7b64ba82ad1d3a 0x194445852f0079))) (q (q (w 0x28406f86471776 0xf60368003041e 0x1fca06fcbd51299 0x4ec3238131007a) (w 0x271201ec20f0006 0x17c73f413b8946 0x90601e8e968417 0xf412081ed13e1)) (q (w 0x34f410780030262 0xef45d28b24807b 0x41c60a41318782 0xb3e5288c448483) (w 0x16c410a42f592ea 0xcae10787151996 0xab41da83830f11 0xf9e4d689b087c3)))) (q (q (q (w 0x444679888d1529 0x3c5c0a144218396 0x672214c4190282 0x145c2c1444b8c8e) (w 0xeac6b881b688cb 0x354223ec7030d7e 0x22341d34481870a 0x22440da44858366)) (q (w 0x14cc296818a893f 0xf0c2498a008317 0x129640182da8947 0x38847478cad0f09) (w 0x2f604c80bc896b 0x1eb43c781cf0fbd 0x32443fe44bb8f0a 0x13363238e3e897b))) (q (q (w 0x13662f18daf0bce 0x137629d85390c3d 0x2682276ca71147d 0x27243fe450f83ce) (w 0x149658b8a108a23 0x6ca293c4eb0afd 0x1e72295c3051256 0x7340e4886d1cca)) (q (w 0x7363ea87eb1cb6 0x1d4a296ccc705cd 0xfd4271452f9886 0xfd628088db19b2) (w 0x14ba287c3190a1d 0x22345ad452f8632 0x3504489456187fe 0x264c10145659842))))) (q (q (q (q (w 0x15a63ac8c0e8407 0x15ec44f82df09b9 0xf9444987370cae 0x226c6e686bb0d6e) (w 0x15ae0888ab9124e 0x227c16f83e909b9 0x1cdc32b86590af6 0x14ac35d86b71126)) (q (w 0xc1226ec1b31136 0x6c43da456d8582 0x15c66f78b3a8adf 0x142209dc13b18ad) (w 0x34cc648425b84b6 0xe0e1c186008b1f 0x34a1cec39d0a99 0x83c69c40d39392))) (q (q (w 0x115610784548b63 0x2daa2dec1b30fd1 0x103c00384c91de2 0x3b4c6be45c58c8a) (w 0x171465945cb986a 0x7c410a45c58c92 0xc946018c0a8bcf 0x171420780031466)) (q (w 0x283460545ff8142 0x17fc3428bb70b4e 0x169e20780030142 0x17fe0888ae91571) (w 0x27fc3f646019026 0x32043f446058fb6 0x209478a887c8c3f 0x18ce43f8813106e)))) (q (q (q (w 0x1f4c1638df11cf1 0x21fc40988250fd2 0xe9c18288068ccb 0x134c39387030dc6) (w 0x23f42a883948cf3 0x191c69543958aaa 0x169c33dc7fd0aa3 0x1a162d387f28d03)) (q (w 0x1a12345cddd0fd1 0x1c5b586bd98f6 0x2fca340c40f0d02 0x5e420782cb0c72) (w 0x1b66340818300b6 0x60c36c85d90399 0x1a042d387fd02f2 0x1a040c187e8839b))) (q (q (w 0x280424386008db3 0x11441e2888b02a6 0x28cc42b86d9039a 0x171402d840f0d0a) (w 0xb2c33246018d02 0x5e42d386011332 0x1af40e681830312 0x1c1a0e6c5c50d02)) (q (w 0xb2e182861b0592 0x195a2d3c6170b25 0x1ff22e2c31b16a6 0x24c753460193da) (w 0xd0c02683448127 0xd7c1b086d0809b 0x1ae43778a130692 0xea21a2c2c7036a)))))))) (q (q (q (q (q (q (q (w 0x12436846659b12 0x1a0603e8d788093 0x94e1b682530ce1 0x1cf42678cdb0af5) (w 0x1a1637d87010e3e 0xfac006853b095d 0x50c0a0857b0afe 0x11c37086ab0e7a)) (q (w 0x74c5c083050a56 0x59c21444af8206 0x23042bd857f001a 0x1a6439e81430366) (w 0x3608181d30d56 0x59c29d8603153d 0x1b5c341868f059a 0x12c407686a10d46))) (q (q (w 0x5041f6800f0196 0x32e16f81d30286 0x14ec1f482cb019d 0x15ec2bf81670026) (w 0x1adc3a081b31182 0xb7c06586a90d5a 0x1b8437a8659060e 0x40c257800d0ede)) (q (w 0x1eda065c4f503a6 0x1eba067c79903d2 0x1e42076c84d063e 0x22165c0970152) (w 0x296472482cd9692 0x39ca165c2cb0f22 0x1e7410482ad12ea 0xb2c2ed85d7019e)))) (q (q (q (w 0x4f42bb8e8519e2 0x2c3c6b140cf83d2 0x21d2165c837071e 0xb7e11482090aba) (w 0xb7c0fb89751ac5 0x33c0f582cb120e 0x77c3e985d70bb6 0xb7e5c88b8e8597)) (q (w 0x1f1c4718a591df2 0xfb60f581df027a 0xb7e52c8e4905bd 0x2e40dd819f161d) (w 0x84400f80291092 0x2e616f82ab012e 0x29441148ae5067d 0xaac05c82a1076e))) (q (q (w 0xfb441b8097041e 0x7ac09e80cf0596 0xa3c1558e948173 0x15dc05c879b012e) (w 0x74c3f481e9027a 0x2b8c71b833e8173 0x2c3c2ae8a51072e 0x83c09e82bb12ea)) (q (w 0x67c05f40cf9332 0x2c3c04c8b4b08e2 0x33c3ff88450576 0x1f4c3fe85dd0bbe) (w 0x74c05c87e903be 0x1e6c2bb813d1d2a 0x254400440b983d2 0x33e72480b90f72))))) (q (q (q (q (w 0x2e40678a2b0f71 0x67e0f68e96819f 0x67c3fe84bf1bcd 0x33e05c80cf0f72) (w 0xe406789790fd1 0x33e1e28abe8073 0x1f7201cc0391cf9 0x1c8a0cfc81903b2)) (q (w 0x36dc1a441bb8a7a 0x9242f389ec83a7 0x7ae4d7865683d3 0xa8642085d710c5) (w 0xb2e18f81030a55 0xb7e45e89fb0691 0x1ec0418eff058e 0x1adc48b86ed036a))) (q (q (w 0x10a637d83aa87db 0xfb6416846907da 0xffa165c2c70595 0xd22257ca13118a) (w 0x1b8437988bd1336 0x8ec4b08c108963 0x1ec147828d03f2 0x20b42588699036a)) (q (w 0x2024163884d08d2 0x12c2458de488d3 0x36042bd857d082a 0x1cbc39e81b5157a) (w 0xc0a20ac53f0d32 0xec4145831103f2 0x284c1a4835d0476 0xc0e16386e10de6)))) (q (q (q (w 0x3142111c2230ca9 0x20da1ccc3991612 0xa9c638448b87fe 0x4940188f1c897f) (w 0x2e605c87b88bcf 0x3abc27646a390d6 0xaec6f344ed9796 0x26431e84ed0b62)) (q (w 0x1a8c48a8cad0b7e 0x27040df45b195f2 0x2ef22d8caf90b62 0x379a2d8c5b115f2) (w 0x1542b98a5308fe 0x392c52b84ed1686 0x1a8c2d88b651aba 0x13dc68580fa8ae7))) (q (q (w 0x13de2338d3e81f7 0x1e4c236897d199d 0x1f4c0ed87910f3a 0x177c2ec85dd09ee) (w 0x240410945b18992 0x13fc5c38b5d0572 0x23445948ac909fa 0x76c3cd421388da)) (q (w 0x16c43dc44ff8fa6 0x4b22b9c5730d46 0x1f4a096ce7118ca 0x4b427f45b18e8a) (w 0x4b62b987fd0f72 0x13b41cf825d0519 0x35141558097195a 0x1ff44e4812d18c2)))))) (q (q (q (q (q (w 0x36f404bc6a30ae6 0x32421cfccad025b 0xedc1148381125e 0x1e72276cafd054a) (w 0x13b41da82ad0bae 0x1ee423381cf0f22 0x1fa404b839f1532 0xe7e05c886b012e)) (q (w 0x4b60968cad0d45 0x4b440584f71531 0x25e04b839f0ffa 0x46c241803d09c5) (w 0x2e944e283ef07f6 0x15542c584670daa 0x1fa201ec5010b0e 0xf604b803d1e42))) (q (q (w 0x11fc3238d691091 0x25c01e85010b16 0x37e06f8096807b 0x1f4a08dc03d1e05) (w 0x1f9208dc11b01be 0xf406f811b18fa 0x7ec6cd860681bf 0xf406f81d68237)) (q (w 0x14140928c58807b 0x2f4c19a8c7681bf 0x16c00480d503ee 0x7405a412d91aa) (w 0xbdc0a581470a0a 0x48446a8a510766 0x25c19781f3007a 0xedc131812c803b)))) (q (q (q (w 0x2d646b81210766 0x1ffa096cc490ff9 0x75e1da82b3053e 0x97414589910ffd) (w 0x7dc0eb83ad04d6 0xce419a8647042a 0x83c01e801d016a 0x28c3f9401d812e)) (q (w 0x74051c64711aa 0x1e6a00ec097007a 0x2be43dc883703ce 0x12ea01ec0a3003a) (w 0xf4c4de4097995a 0x1d403983c303ee 0x8bc325833c80e7 0x179c0a780c30c7a))) (q (q (w 0x1d6092801d0062 0x7403a858b1869 0xf400e83f7007a 0xf400e83f680eb) (w 0x2e940d080de8147 0x3e403940b58b1a 0xc42f3814f0292 0x28c09280b5186a)) (q (w 0x1ce01e801d00ea 0x74039858b0bd5 0x67c4104073807a 0x28e00e8dea80eb) (w 0xf403980b58a02 0x388404b8e8e80e7 0x1ce01e801d00e6 0x30d46be85011911))))) (q (q (q (q (w 0xfec01e801d0976 0x32b4747407380e6 0x1cc01880c39c42 0x1fa2018c03d003a) (w 0x1ee401e801d1e46 0x2e9409d8c4680e7 0x1407c85870aaa 0x1cc28081250292)) (q (w 0x3f42c340df8062 0x140478e814901be 0xc40028073024a 0x24018c03d0146) (w 0x15542808586807b 0x28c00e80970146 0x25e00e8eb280e7 0x2cc2c3407380e6))) (q (q (w 0x321442840df8aaa 0x742c3858b0a9e 0x28fc206800881fb 0x37c4b6803101fa) (w 0x24540df8121025e 0xc448a40df8062 0xf64b6803c81fb 0x1e3a092c8d71d01)) (q (w 0x235c3dc81db1c96 0x7409287c70012 0x3cca092c96d0062 0x235c2aa8a5f085a) (w 0x37c24980fd024a 0xf601e807281bf 0x3a1207ec1211d75 0x7401e80fd1c96)))) (q (q (q (w 0x2e6201ec07301be 0xf403c832d0242 0x37c4b68031003a 0xc4039891500e6) (w 0x21ac00e8e44807b 0x20da03ccd0500e7 0x8c401f40df803a 0x33e201fc0bb017e)) (q (w 0x48423b80bb8062 0x1cc03c801d1d0a 0x39c472480b680e7 0x1e663280310012) (w 0x14040b6807101f5 0x159c632858d0012 0x140442840718062 0x7442840b7803a))) (q (q (w 0x3f605b858a817f 0x1c607e8071199d 0x3f646b8b290ced 0x3f45d288e500f1) (w 0x33b446b805301f6 0x1c405d816d1c92 0x138c22283f480a7 0x16c0c780e301aa)) (q (w 0x2fc09088d5037e 0xc40388053016e 0x336201ec073007a 0x11bc23d8c850e36) (w 0x14042c585010062 0x1f4c0ee883680a7 0x1e63b18de680e3 0x1fc40ee85df0f91))))))) (q (q (q (q (q (q (w 0x1ff400e80791a16 0x1ee42c589c319ea 0x109c01f407980a6 0x162c01884fd147e) (w 0x14c03c80991686 0x4a424a83de80a7 0x11bc0188c850012 0x14c23a8a3f08f6)) (q (w 0x1c2029c03d00e6 0x14c6ae87b9003a 0x274c66c4071807a 0x11ec6428a3f00e2) (w 0xf4039803108ea 0x28fc037803e80e3 0xc475b858b09fa 0x11bc038403f811a))) (q (q (w 0x1cc01e8053007e 0x746568eb2807b 0x175c41c403f807a 0x3a9425d8d7d0daa) (w 0x37ac00e803d007e 0x1b0a01fc01d007a 0x175443640538436 0x191c74d80df1d3e)) (q (w 0xf400e8c3508e2 0x11bc305406f807e 0xf43f4806f007e 0x30d201fc01d106e) (w 0x1be00e84bb1d6e 0x21aa038c03f0b15 0x1c46f5407383b2 0xf405a801d007a)))) (q (q (q (w 0xf400e806f0186 0xabc3fe403d807e 0x14046b48d7c807f 0x28c00e84b50aca) (w 0x191c424406f81be 0x7425a80970daa 0x7603780df0146 0x1be5a081d50fb5)) (q (w 0xc401e8bbd0039 0x4bc58d89c48063 0x6040e081bf00ba 0xf400e89b70062) (w 0x6fc08b8d5e803b 0x1f4c018ccd711f2 0x37ac74a8e7b03ca 0x3aaa01ec577106e))) (q (q (w 0x1c601e8393071e 0x1c41d782ab0fe9 0xcbc71a4079807a 0xf40388f0100f2) (w 0x266201cc0390172 0x21e42eb88471df2 0xf463e81e30f36 0x15408080390fa6)) (q (w 0x31f404681c10386 0x1ee40f1879b007a 0xf601c87d303be 0x45c5c78cf513e1) (w 0x1ee466b803d0012 0x31f40f1879b03be 0x389201cc0390fa6 0x143419c87fd0aba))))) (q (q (q (q (w 0x2e3c0a280bc807b 0xaec2ae84710cea 0x1563fe89991a7e 0x25046748117031d) (w 0x1546aa82ab19ea 0x33a018c0311ba6 0x3fc1d983911c12 0x7dc7308063176e)) (q (w 0x240e188571212 0x2fec51586471976 0x211c6d788d914b2 0x1e6c43c845f0bae) (w 0x2202ace9d0062 0x35ea038ca2b039a 0x1d043e9831106de 0x15fc0f68251055a))) (q (q (w 0x153422b87fd18f6 0xe403888471a7e 0xc43cd820f1026 0x2404e8a9080e3) (w 0x7b412889e7065e 0x3fc768407986ce 0x2d9c0e188d5078a 0x34fc5158009013e)) (q (w 0x1cdc38f80790ffa 0xe40388861113e 0x1c2c3a740718682 0x13c20b84070b8e) (w 0xdbc5cf864104a6 0x25440df87d302a6 0x1e6c01c87fd0bbe 0x310443081170062)))) (q (q (q (w 0x5840228346809f 0x9bc0f687d306de 0x1a6c3948779009e 0x1d0439b87390d6a) (w 0x31044308e09113e 0x1e6c01c85e300e2 0x2662018c87f0062 0x23a4018404580aa)) (q (w 0x2bcc6954031808a 0x1ff45158ca8808b 0xc45798d2b0a9a 0x27c2018c341041e) (w 0x27c2027ca2b187e 0x2449f8181129e 0xc4412804f12a6 0x13e38a84548063))) (q (q (w 0x10a02acaf10ff9 0x21fc1f08825058e 0xc43f4820f1026 0x2182038c1ed0fa6) (w 0x105425c80f112fe 0xec40a6863713e6 0x17f407f810d0212 0xc0c32f833514fe)) (q (w 0x56442f821517ca 0xe44128c910b1e 0x18f443e80310fd2 0x4540f687d3055a) (w 0x153469587fd00e2 0x83c40986471b5e 0xab40388115192a 0x191c6958daf0ffa)))))) (q (q (q (q (q (w 0x49a038c20f1026 0x153402084630e7e 0x13ec32384d71b5e 0x18f403888990a0a) (w 0x4545c181f680e3 0x271203cc20f1026 0x54c5c6407180e2 0x227c3a086bf1572)) (q (w 0x1f4c01c819d10fe 0x215c088886114d2 0x1fa4107881300e2 0x37bc43e408d8062) (w 0x215c046809789d6 0xce4027408d80e2 0x1f4c53384eb10fa 0x34ac6d787fd03da))) (q (q (w 0x1c442b8c7b011a 0xc43f4820f1026 0x2aa43e9404f90c2 0x304275815b10fa) (w 0xe40ce8e090e46 0x1fa410788130222 0x2184027848d0062 0x1f4a046c07110ae)) (q (w 0x382429f8311154e 0xb1c0b48dcb1b9a 0x13c246808d104a 0x215c088803910c2) (w 0x1fa4107881300e2 0x10bc2e8404f8062 0x1b0c65f895f09d6 0x9ec10d867f0ffa)))) (q (q (q (w 0xc241ae82e1049e 0x1bbc34b8a130692 0x373435c86bb0622 0x4f41d080391572) (w 0x1fa403888570222 0x204c41282c70062 0x1742046c04f041e 0x9b421886350e2a)) (q (w 0x6ac33f867d01f2 0x1f4c1cb8df90352 0x1fa4046815302b2 0x14a046c8250062) (w 0xb141848e4106d6 0x1bbc34b87371426 0x3b6435c86bb0d6e 0x157c3e981591c26))) (q (q (w 0xe8401c808d0a6e 0x1c442b8111027a 0xb1c02780310fd2 0x2361078813104a) (w 0xc24720836900a5 0x1a5c39b8a1304a6 0x1aec35b86ef0ef2 0x44455c8dcd0d72)) (q (w 0x9c43474053858e 0xc9c36186e906da 0x276172866e8133 0x13a404cc09905c2) (w 0x39042bd821b09ce 0x1a5c39b8d230612 0x1ae435d86b70ef2 0x139c3ae409f858e))))) (q (q (q (q (w 0x1802051c4890c3a 0x1b8c18481f904fe 0x15ec4238741039a 0x44401c84e9078e) (w 0x83c409807110ae 0x1ec02780310fd2 0x10e4296808a816b 0xc242be827f0026)) (q (w 0x1e043bf86e30e7a 0x2de31d87f28117 0xf6296803d0f35 0xc24370873d0afa) (w 0x2d443e80990436 0x59404f8b5b0116 0xe8409e805302c6 0xb1c046887f0146))) (q (q (w 0x1c442b8111104a 0x83c40980310fd2 0x4c34840998072 0xdb437181ef0612) (w 0xc7418a8b570e82 0x2d6c04580991c82 0x14c0b18165013e 0x21fc05183a1027a)) (q (w 0x44441282c7011a 0xc43f4807110ae 0x14e01c820f1026 0x39042be803d10f9) (w 0x14c56086e10e7a 0x4f41d08039013e 0xb1c046887f0146 0x83c4098111104a)))) (q (q (q (w 0x1c442b80310fd2 0x1e6c28687fc807b 0x2e8c663808700a7 0xe42748c9b128e) (w 0x204c03888570222 0x22e01887e9041e 0x2662bf83e51d99 0x11c0888c2b0112)) (q (w 0x1cf43928dcd1876 0x27e1638ac10dc2 0x27c275808b10f9 0x30ec6e686e10d32) (w 0xb1c05180391582 0x83c4098111104a 0x1c442b80310fd2 0x23443f803d0a8e))) (q (q (w 0xe40458ab8816b 0xc43f4820f1026 0x1c442b84eb10fa 0xb744a183028117) (w 0x4c19387fd1746 0x1a5c184821b04fe 0x1bac04586bb0d32 0x4f41d084eb1936)) (q (w 0x44441282c70146 0xc43f4820f1026 0xf42a3807110ae 0x22e05a808d10fe) (w 0x10dc229844f108d 0x1cdc268857f078a 0xe435d86b71246 0x1b3410140a380f6))))))))) (q (q (q (q (q (q (q (q (w 0x4c3fe868703da 0x1b84184821b04fe 0x22404c84d08173 0x59405c87250e7a) (w 0x22c0518ab902c6 0x1c442b81110072 0xc43f480430fa6 0x83c4098825058e)) (q (w 0x23443f803d0a8e 0xf942bf4043816a 0x151c6a78c9b09a2 0x134457988728117) (w 0x215c088801b0402 0x1fa4107881300e2 0xda434a401b8062 0x6c5d18a1306da))) (q (q (w 0x1cdc184821b0116 0x1adc37786971246 0x10c5ad86b90d76 0x23443f803d016a) (w 0x44401c8825058e 0x83c409807110ae 0x390200dc0310fd2 0x5ec43e81510a6e)) (q (w 0x83c01c8aa90702 0x13c00d807110ae 0xb8c1708196807b 0x3734184821b064e) (w 0x1a5c35c86af0222 0x65a021cab90d76 0xb2416180eb1ca2 0xe8435286eb0086)))) (q (q (q (w 0x2ae435c86af027a 0x21f419c820f1026 0x116c71e88788087 0x10c64d408b88b2) (w 0x2c7427383390116 0x30e46b2854b10fa 0x1adc39b803d0fa6 0x215c08880391572)) (q (w 0xc43f4820f1026 0x1c400d819d10fe 0x34ec34b86b0807b 0x1e6c03482010336) (w 0x2a94193869510e6 0xdf40fb82170c76 0x25541aa80eb06ba 0x204c1d082c10586))) (q (q (w 0x1bac352813d041e 0x10e43e8aa90fa6 0x245c5ad80130611 0x272034c1110d6e) (w 0xc2410d832706f2 0x14a046c1111582 0x232029c08700fe 0x1aec04586970e1e)) (q (w 0x14c39b8b5b0afa 0x344402180690eee 0x21f455487d302aa 0xe427384eb09d2) (w 0x4f410788130742 0x21fc42b80310fd2 0x54c038801b033a 0x1a4a021c6eb007a))))) (q (q (q (q (w 0x1344023848f002a 0x1afc38f8b5b0112 0x4442bd87410e6e 0x10c19c887c80d3) (w 0x204c01c806909d6 0x215c01887e9041e 0x3c1a021c03d00e2 0xc4419c887d0c32)) (q (w 0x67443f88570072 0x912034c0710036 0xd5c43c8c1312be 0x13ac384835d09b2) (w 0x21fc02788570072 0x54c038801b033a 0x255a03fc069007a 0xb0426083551b06))) (q (q (w 0x23409c85751b5e 0x14c4535863b0dca 0x14c24386830d22 0x211c5ad808900f6) (w 0x1afc371871f0ef2 0x1d0439b87391152 0xe8401c85770af6 0x215c09e820f1026)) (q (w 0x1c40ce887f009e 0x1f4c0aa815702a6 0x6c03f887d1552 0x21e01e80310fd2) (w 0xd740cd841f0ce1 0xb04161835501d6 0x1a4435086e5011a 0x1de45ad80530d06)))) (q (q (q (w 0x1ce435f86b50dc6 0x326c045857d0e82 0x55c0aa808709ce 0x1fc43e8aa90fa6) (w 0xe8401c804300d2 0x1fa409e820f1026 0x67443f88570062 0xf40a980710036)) (q (w 0x1f4c1c081508087 0x54c02185370a96 0x6c0ce887f007a 0x2dea00dc071041e) (w 0x15c0fb8247054a 0xb4c1ab81ab04be 0xf670c838102f6 0x10e65a83350ded))) (q (q (w 0x2e8c3638dbb0bfd 0x2c1f18d4f128e 0x103c0d380090786 0x14c42998847090e) (w 0x3bc02187fd0bbe 0xe40d480f701f2 0x83c409807110ae 0x150c2a380310fd2)) (q (w 0x152c3e9803d104a 0x10e027801b0a6e 0x2e8c09f80a31571 0xf8c0a78d4f09ca) (w 0x241e1800b0066 0x125c036840f034e 0x14c42998847090e 0xe43fe85df149e)))))) (q (q (q (q (q (w 0x1f4c29b88570222 0x7dc19a88810a96 0x204c0218393071e 0x1c401887e9041e) (w 0x152c3e9803d104a 0xce027801b0a6e 0x36bc021c2111ab5 0xeea029c1ed1d2e)) (q (w 0x11444d892707ca 0x14c3fe85df0bba 0x5e40ba80090016 0x1f4c01e803302a6) (w 0xe42a585470a86 0x204c03888570222 0x13c01887e9041e 0x1e2019c5370036))) (q (q (w 0x266469584531c86 0x215c08880391136 0x1fa4107881300e2 0x21fc29b801b0062) (w 0x3a6201ec7fd0066 0x19f401e81530c1a 0x2acc43e84eb009e 0xcc43f801b072e)) (q (w 0x6f403888570a6e 0xcc43f801b1706 0xc4445840458a6e 0x21f465f8a7309d6) (w 0x6c5c188e703ee 0x384c35d88930a6e 0x67441280450fa6 0x215c088803310fe)))) (q (q (q (w 0x1fa4107881300e2 0x3a453140538062 0x2eec43e844309d6 0x62c116858f1bde) (w 0x176c42381cd1cee 0x2a943cd8c7b10e6 0x14c0f88335054a 0x14dc027801b0072)) (q (w 0x1f4c70986b70e6e 0x21fc0ce8825008a 0x1c442b81110066 0xc43f4820f1026) (w 0x1f4c0ac803c80a7 0x21fc0ce8825008a 0xc43f480710066 0x1c442b809700a6))) (q (q (w 0x27cc2d640338036 0x211c6f7844f10fa 0x21ca01ec3c50792 0x1cec449803d18f6) (w 0x124425584a700f6 0x5402380010e3a 0x34400d84d116b6 0x146c3a086bf1572)) (q (w 0x1cdc38f84cf009e 0x44401980390af6 0xc43f4820f1026 0x6c04b807110ae) (w 0x2ab2000c07110ae 0x5600087b90aee 0x31ec674820b16d5 0x176c43c8873055a))))) (q (q (q (q (w 0x73442380070bae 0x36ba00dc1cd180e 0x255c7734031855a 0x3af44af403386fe) (w 0x94124825d04c2 0x36bc38a8ccb0066 0x6c107863b0062 0x28b41818824804b)) (q (w 0x2fd439e861702a6 0x27cc2bf889d0aae 0x271456985fd08a6 0x21cc2ea88790a9a) (w 0x43dc831f0062 0x9443e820f1026 0x37d2019c039002a 0x114c369897b00f6))) (q (q (w 0x1dbc35f873d0afe 0xcc2d586590ee2 0xc42ea88790a9a 0x21f418f803910e6) (w 0x83c40980010f72 0xce3238015004a 0x185c371856d0b25 0xf62bd8f070e82)) (q (w 0x5fc41282cb0fd1 0x1162988a0702a6 0x21fc51686e3006d 0x1a240d186170e4e) (w 0x1ee4083831f0eca 0xde10788130002 0x209450782cb19d5 0x1b142bc404782a6)))) (q (q (q (w 0x6140bd887f0fd2 0x241088047033a 0x121c298804502a6 0x6c01c8577006e) (w 0xcc42b8107063e 0x9443e8c7b185a 0x204c00087b9002a 0x3cbc39b4037841e)) (q (w 0xdc29b857b1e0e 0xc7c00a803918f6 0x215c083802510fa 0x204c00087b90066) (w 0x32dc73b4037841e 0x27aa022cd7f045a 0x114c0fc8a850b32 0x1142fc85fd19be))) (q (q (w 0x35244d84045820e 0x6742b8837f0012 0x21e4423864d008a 0x21cc01885d50bb6) (w 0xe40198857006e 0x9443e801b002a 0x83c40980010f72 0x15ec36d8240802b)) (q (w 0xbd46488e5303f2 0x6e156819d022a 0x21fc56985ab13f1 0x2184327831f0036) (w 0x215c00a85d710f2 0x83c40980010f72 0xbd4467401b8072 0x2bc422985c3104a))))))) (q (q (q (q (q (q (w 0x21f470881911932 0x21cc43c82ad0036 0xe421985db0bae 0x38243918dee8037) (w 0x5443080390e2a 0x204c00087b9020e 0x256a012c87d041e 0x26a45268c1b00c6)) (q (w 0x9431d8dae8067 0x355a012c85710fa 0x3c1128ec50b36 0x904720865907d6) (w 0x1b8c39b87670286 0x2a14393871f0d5a 0x3e18f810700d6 0x1b8469181690ad5))) (q (q (w 0x1fa4533800d0196 0xc7c00783c50066 0x21841378039004a 0x1ee442b8107002a) (w 0x211c10788130002 0x8dc15f400d8036 0x1c542fe895f0b2e 0xb9c43c85e1055a)) (q (w 0xe5c6a2879b08be 0x21841378e090a72 0x3e2298847002a 0x204c03d80a91be9) (w 0x6e00087b9041e 0x104c0188e331b5d 0x6c227844d07ae 0x3c2bd87410d7e)))) (q (q (q (w 0x83c01c84531812 0x3e423800d002a 0x2b4c114839712bd 0xf5c2d2832b042a) (w 0xa3c14684f107b2 0x6c057820f055a 0x3c2bf87410d7e 0x3400a80010072)) (q (w 0xc0c4e2400f908e 0x19042028a330062 0x1fa44e4882502c2 0x1afc394865b0036) (w 0x15ec3a087370e7a 0x211c00787d30a7e 0x1ee410788130072 0x3400a88610002))) (q (q (w 0x3c2198c06801f 0x2ac43dc400d801a 0x15dc0068001197a 0x7da007c0b7001b) (w 0x266469589751c72 0x3c00687fd1d7e 0x34aa00ac7d30002 0x245c691801b98f6)) (q (w 0x1c3c3a5894a804b 0xfac20c84ad044a 0x15fc2bd86f50cb2 0x1aa439b87670286) (w 0xe401284f5063e 0x21f418f800d0ffa 0x204c00087b9001e 0x18643b54025841e))))) (q (q (q (q (w 0x5bc43f8e09173a 0x218406587e91d52 0x83c409831f0072 0x1ee4007887d09ea) (w 0x209400a87d30002 0x91c0e68d3e8063 0x2094018817b06ae 0x7d400687fd004a)) (q (w 0x563e98015071e 0x5b40048e5d1a7d 0x215c3f48c65037e 0x5407f81070206) (w 0x343fe88130fa6 0x5600087b9041e 0x41c42b800d0cf5 0x43dc820f1026))) (q (q (w 0x3400d87fc804b 0x1cdc7978caa8037 0x1ff42bd876b1a56 0x9427a831f001a) (w 0x43dc800f10fa 0x6c01c820f1026 0x64c0ca8a128063 0x1b7435586ef0282)) (q (w 0x2662019cd230dc2 0x67449e84a50706 0x218443f8033104a 0xc429b853f0a96) (w 0x13d400a80250036 0x34007887d063e 0x83c40980010f72 0xd741ff40018072)))) (q (q (q (w 0x1d0430b87030cfa 0x21fa006c57f113a 0x3e30b861915da 0xdec14e845d1a95) (w 0xb0c13b821903de 0x27dc182830704aa 0x22743b887030dc6 0x209400789190cae)) (q (w 0x17a4327853705fe 0x1f4c00088370072 0x19642298a88801f 0x1bec3b3857f13ee) (w 0x348c37089170e7a 0x17a443c864f05fe 0x5600088370072 0x1bec3b38a8b13ed))) (q (q (w 0x6e32780010072 0x1c0c3f4823307fd 0x196413a8771036e 0xe414985fd0b56) (w 0xc1c35b8001106e 0x6c48b83050582 0x166c3a4402585fe 0x224c32c83e9043a)) (q (w 0xc1c01283ab0dfe 0x34229801b122e 0x15142a4887f10c2 0x20940078a790a7e) (w 0x21e429b82ff002a 0x441b80390bd2 0xaa44a587fc801f 0x166c2d74025842e)))))) (q (q (q (q (q (w 0x2cdc4128c11043a 0x1d2c2fe802503ee 0x106443f870f022a 0x18642d583e908a6) (w 0x196430d857f0c2e 0x245c449873d0cae 0x14dc37d86ff0e02 0x20dc01c85e910f2)) (q (w 0x2b3c00d40258002 0xe437089170e7a 0x167c34e801a8063 0x19f400b84530c2e) (w 0x86434686cb001a 0xc41638c1104ee 0x20dc01c85e910f2 0x6e16e82ff0002))) (q (q (w 0x5343fe897b15b9 0x16cc2008d2b0a9a 0xbec22989950bfa 0x2cdc0068edd18a2) (w 0x21e4327801b104a 0x441b80390bd2 0x14ca00dc29301fe 0x114c56f85d3084a)) (q (w 0x18cc30c817b113a 0x6c43f8e09130e 0x17a443c853703ea 0xffc12a835d001e) (w 0xbfc01289f7106e 0x6e00080390c9e 0x177408d8c0506a1 0x114c3fe878315be)))) (q (q (q (w 0x195c44e82bd0ece 0x18cc30c837302f6 0x45443f8e09130e 0xffc12a835d03ee) (w 0xc4327802513ee 0x20dc01c85e910f2 0x6e00d82ff0002 0x261c319873f1a25)) (q (w 0x441b80391c12 0x13140a640318a6e 0x17240ae88990cfa 0x4443dc88570062) (w 0x1ff44bd87e90206 0x8e411b8d2b0a9a 0x17f456f8a310b76 0x27dc14980ff0a6e))) (q (q (w 0xffc1ae864f05fe 0xc600088370072 0x227430c800d10fd 0x14dc00d803108a6) (w 0x9400785e910f2 0x3600088370072 0x1ff2007c2c70611 0x34bc79a401b86fe)) (q (w 0x2dc4432402596d2 0xce1b28b788063 0xeaa01bcc2516e1 0x5a426e40458526) (w 0x13e68387fc808f 0x18640668af716e5 0x1e0c38f853d091a 0x133a029c89f0e6e))))) (q (q (q (q (w 0x224c34b89230b8a 0x207c0dd882a80af 0x29b40b380c880d3 0x1c0c35f86ad0632) (w 0x38bc39388051032 0x322035c10516e2 0x59435586990df6 0x348c29586e1122e)) (q (w 0x203440f8319058e 0x1ae082806b1062 0x2042034c0691041 0x2074034406d8746) (w 0x248c02b803080d3 0x1c6491882f0063 0x3a03cc1730901 0x13ac029400f8222))) (q (q (w 0x1fe0888e2e80a7 0xc1a043c2a3047d 0x12bc409408b84ea 0xd943b6408d86ca) (w 0xf44438736812f 0x36cc5338860807b 0x3b3c5ad40998fa6 0x1ec7538082813b)) (q (w 0x220c1b28a128107 0x32051c83b102a 0x204c21a831b15e6 0x21f441b816910d6) (w 0x12ba057c649104a 0x10ec76b40b586ca 0x4443968523087a 0x12340b486491026)))) (q (q (q (w 0x7442b80750e9a 0x1ee203ac1b1015e 0x278416586250daa 0x20940b4887d1026) (w 0x2b22057c0750c92 0x172c23f80b7855e 0x1ff40d88075015e 0x1d64308c7b0bbe)) (q (w 0x37c2057c7030751 0x112205cc07b02d6 0x101422989231bc6 0x22d43958a930d76) (w 0xfb205dc48d02d2 0x1ff42348293055e 0x6c440d87e11a7e 0x1b5458240bd80ea))) (q (q (w 0x16ac50f83aa817f 0x4641dc86ff08a6 0x20a4410881d00ae 0x1eaa061c8570222) (w 0x15c03586bb017e 0x30c236846509ca 0x191c42b848d0222 0x206441488051b4e)) (q (w 0x3cc2035c649017a 0x24d427582c70636 0x30e672844e817f 0x88403383611c75) (w 0x1f438186830d22 0x11c4293878b0e82 0x2ec03d80c308a6 0x38bc407810b021e)))))))) (q (q (q (q (q (w 0x5a40d880bf00fe 0x13ac03f40bb891a 0x2ec40388330193 0x1fc40940bb90fa) (w 0x2ec236846509ca 0x2f4035864710ae 0x1b54034406b8c92 0x44447a87ab0f8a)) (q (w 0x191c42b848d1ad6 0x20a4402882b0c32 0x1a6324806b1032 0x1bcc34c8b691955) (w 0x28e0b488150146 0x205c163831b1b99 0x20f2046c169011a 0x215c0468807004a))) (q (q (w 0x192403480a30c8e 0x964308c7b00d6 0x16ac59a88950ca5 0x18642fd85f70526) (w 0x2cd4544865280d3 0x1e043be87031126 0xd9403485c30cda 0x1b542f740698c32)) (q (w 0x1ae0d886a71bc2 0x37ac238858516e9 0x742e5807500d6 0x21e4012c0250362) (w 0x20341778caa80eb 0x236432886310ba 0x208205dc6471039 0x2ec4148da70bd2)))) (q (q (q (w 0x22d43408a868177 0x1a34310875f0d7e 0x373465540bd858e 0xd841af80bd062e) (w 0x5a42cb829b0cca 0x17a440740bd858e 0x191c42b80bf00fe 0x2ec0b4887d1b7e)) (q (w 0x23432481b100ea 0x20a2046c649004a 0x14aa05dc815017a 0x1e7c59c8259152e) (w 0x5a416386690176 0x36fc41488150146 0x215c76d88128147 0x20940b480a30c8e))) (q (q (w 0x2184046864900ea 0x206a051c5ed011b 0x35b43d940bb8bae 0x213a05ecd4d0652) (w 0x3a9459c884b012e 0x2ec0b485d70d4e 0xa8400e88570362 0x1d405186491026)) (q (w 0x1eaa03ac08d004a 0xc3a04bc78d1ada 0x1bc4818d231376 0xb1c00e88570976) (w 0xf3c5d3406f9026 0x26c061844f09ca 0x17643fe806f08de 0x21e43e9809702d2))))) (q (q (q (w 0x123432488130222 0x75442b80250362 0x23400e81d10396 0x28c05e80a300ea) (w 0x960d8808d03a2 0x373435c86510ad1 0x1be42b807f16d2 0x9663d8025106d)) (q (w 0x331a03ac2ef10d5 0x1bcc34686991af2 0xa6414b806d0626 0x4342798d5880ff) (w 0x2de4475816502c6 0x205a046c0b51c06 0x25e275870904ca 0x172a051c11100ad))) (w 0x5ac1b10ec6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581153),(6,36574249231379782783402039),(7,93695994163116321102151711),(10,299616249703440646620574048278),(11,767611684168065468537604784168),(12,1035928528602734689),(13,106115422855214),(14,1761313),(18,9150625511933514039327),(22,69521278340602505079373983),(24,8539508527287539113596986302324758),(25,309521584070535900715809177632),(26,9335047882586253582369),(27,284753715345052498620337020950),(28,794657),(29,34760011924706101771321366),(30,264168615586361150671526310875527566148277506960252950),(31,132503030603822),(32,76473708761179823164465352),(33,8523328109443005104263),(34,1441249191900151840),(35,164715609056293214607369159134857245483030),(36,1918668573440794230799),(38,1414163272303001611),(39,96720965417101575888158752),(41,309521584070576447407985901600),(42,1085473625618751534),(43,1042382087327481035551121268758),(51,11806461178465904492561),(52,4888575735319791783350985038454816),(53,8892258490609593229343),(54,777461103686875206525452165166),(55,35559303343562255727295358687598862362),(56,69955653855569445169670854628402978838),(57,123149664657439),(58,67704310519439662506237984),(60,102816485187731),(63,156540689957900754039084759018756294975498),(65,614091104867027177328385187855),(66,8892344068353730928655),(67,8892366574258851537069),(68,12617969311018801094687),(69,11437233557518913028111),(70,1393961290849892336728013644362018945597964319),(71,871585958248666644077842006032),(73,1085463728604979335),(74,963884132261617799),(75,41874373565388964303945757211415248928),(76,74961444299138020218953759),(78,26296202859673312393682958),(79,156546007559562582181571601895252325302303),(81,1042382087327481035551121268767),(87,1950094376806252576),(89,68010158004608361229951128),(90,8892344074403326468127),(91,1085491219214491793),(92,8892262997514197917711),(96,27808651527870649867649046),(99,1085473625216540847),(100,2454456317570696583682623694700575),(102,2332729673507802052770283804803104),(105,5030609566527761580877169369702446),(112,65893393987035604224016527),(115,1139547611097399374),(116,1085495067505189033),(118,9150512885651294593079),(121,66497856869814173953056908),(138,139104395567159),(142,69823362131476081516896302),(143,113810125045806),(145,932347389729431687),(150,87420973473838),(152,132506252320925),(153,557139214337006854426701906062),(154,1400672816600842272),(156,121510599188622),(159,26599578134303431016497166),(175,104576695600647841765367834),(198,981871590655615111),(204,1013431426153570446),(209,37783396492984790827851801),(215,66498447197157976588845200),(230,14698537099),(233,17833500702891379806879758),(244,569508639837290073493062369414),(245,299616552598978336931411582998),(255,765690008891220007),(258,1117019163707097185),(262,114363102060679),(263,1581239),(265,1085491219684516033),(273,62476170260689030679217743843805241388),(275,96218677321870),(278,1049440979571302569),(282,29319808829438021958082586),(286,299610809168213914324107051039),(293,36574286156377732552253472),(294,282266651374322594358569009170),(300,1116998272919207993),(301,136905372737693),(306,299610809352780439751368302624),(307,139104395993303),(308,66498447057536491931697290),(313,4665493998454194643506903682244640),(314,3288653839),(322,76473745654660274002067614),(323,1013430326775996573),(324,8782716688776668839248514517295126),(328,69520872417657841049870433),(330,1008905832937685025),(344,72846303838287613058605191),(346,12953452601),(347,537320987417808517285672173590),(351,74962293196215708481609896),(357,299616248301339463385859964953),(358,752188558744338570),(359,869296994476482732),(361,102816485367922),(362,9298023790046486437952),(363,102816350888050),(365,819754100241612915),(367,52178486814857015110190098567072727066),(372,106115490013355),(373,1040427732599824519),(376,9150449855604658192552),(380,134702725243050),(385,1059735010793124028277760385050),(389,9298276029017134923869),(402,8486434621845811880075),(409,2398324453952576544793),(413,106115422879901),(418,156540689957895799558512418920469408890890),(435,132504104542361),(440,160950642849342197247462424582),(458,68010231800605599151030305),(460,1139543210299138205),(461,139104932995297),(462,8338892204898753306796),(466,1013430327178830031),(488,936862535436583047),(490,8560329705973458714759),(494,72846304045474638944657577),(496,132504104689839),(499,76171477306276164394156204),(504,75264524637605818181296335),(505,123708950847630),(511,11806461178467179749408),(513,1035941726232436871),(517,74961038556369229336289311),(525,7674777879852872949902),(528,26296534919090934823247901),(532,1855518784363036704),(533,9335156006915562758259),(549,139103724642491),(560,8486515704233438339277),(562,9335092956520511045839),(563,123709488226461),(565,1581110),(569,139104395993307),(572,132506252378321),(574,1072108970650359255324858507286),(578,19647258430245742634549270),(581,11806780964827048632352),(587,120410819158130),(590,120410684416114),(591,19647110820264355939172366),(592,963886882650996851),(593,9335038907826619105480),(596,28110587807869520008265734),(599,299616248522722925113529073690),(600,8681307118151712408278467210526746),(605,864778000075456545),(606,837766299258241070),(607,8264938578374533824545),(611,299616249482075199291347124249),(613,846820507706706249576388157522),(614,127001713975385),(624,896316391606640786),(632,981898531509198990),(636,75264118755188602257924300),(641,136903761952921),(643,136903762042904),(644,136905372737756),(647,11806208971389616201745),(648,118210050646062),(650,1945691385445941304),(651,9335092956520846590159),(652,1117016417008984216),(656,4888575735318684794046332956573725),(658,626472621396740794924316057715),(659,12987052816778589241376),(660,8043712744282888683655),(661,16926990841650492131721238),(663,284745856257169717222252421142),(678,1884366),(680,1761327),(684,121510733349021),(685,9335169526510470668403),(688,299607786041985620508739362830),(689,132503030833198),(690,123708950945945),(695,1008892088638775327),(706,123708950913169),(713,9150684056530854494322),(714,127558852591782),(718,995415378376646854),(722,128106460790951),(723,9150548946340862140530),(728,47152719195987748139262007),(730,8892371099300633370793),(732,1121528812326428718),(734,1288116356994252822),(741,8892195421527541555231),(742,1139543210634739888),(743,8855504620655008465011),(757,1008911880251736097),(758,123158187483167),(767,26297162157928485549760538),(768,837760799686606894),(770,41210611604507597074156980532410581022),(772,13651572463043227607090),(775,68312389427989571186147442),(776,15235178610),(777,14161436786),(778,1099002567986659442),(781,13872496542212319518776),(783,100066162040855),(785,1139534415481421978),(786,539799892430658722243904200736),(787,1139531664151781490),(788,134704470073458),(789,1139547609620979900),(790,132506252337328),(796,1085491219147604110),(801,66528104685657),(802,1499250),(806,1117019165787865203),(825,986402681496264843),(828,31905163512812197951481212663652155414),(834,794823699591872109683300106262),(837,10552357352161302282254),(838,213308745809960),(842,224853617901608),(843,3449143),(844,3514655),(845,3547451),(847,37783211921949165929889821),(857,986391134678147211),(859,3383583),(863,3547423),(864,1139527816330846322),(868,102815008776326),(871,162183602864200),(872,1918668573440794230794),(873,72845455409661261185933454),(874,132506251927705),(879,3579078221848289452046),(881,3547447),(883,1085485721589457035),(886,3383611),(887,3416379),(892,15906513073),(897,3547457),(900,309521584070576447957808676896),(904,224306009833544),(906,139104932995265),(908,1049465718582886446),(911,3383639),(916,3383643),(919,3514715),(921,1139516821147566234),(922,7637794320262058107023),(926,3514721),(927,76171477306276165937881288),(929,76171477306276165937889480),(936,1085494517682487497),(937,11806208973589243494429),(938,132505983885488),(939,284753715308100461477128036381),(944,139104395993295),(945,132506252443793),(949,36574286124867380446691360),(953,8486488679886492393677),(954,1085491219147350155),(956,3416445),(957,869293696008683566),(961,3383667),(976,96767157788718),(977,702645114417717281),(978,94905288935630121780789279),(980,626465670036393533157133615219),(984,963870386419859479),(990,842266599142613106),(1004,1135030266030686301),(1005,9150449851754554531870),(1008,8043708259925788049435),(1017,1884334),(1021,9298167939323516395550),(1055,7018337710537631101633530939990094),(1060,16108011726),(1061,9298276019114752237646),(1066,136354474958935),(1068,9150666047630171045977),(1069,1117015867252736089),(1085,869297544567799922),(1092,113813010628689),(1095,9150621011629736509529),(1097,3449209),(1099,596758433233301089616807788576),(1103,12987070831177367224352),(1104,596756620472197869228625821872),(1105,8892398120348642025670),(1107,2892091),(1109,1117024664621293736),(1110,986394433816969373),(1114,10551947470165694996494),(1115,86441775180659589822799886),(1117,842271545871089778),(1118,11437526296992653131814),(1119,136355079839911),(1120,10551974489564368805902),(1121,67706303038051334840655903),(1123,123709756252314),(1126,6936818045462168944774),(1128,132506252411087),(1129,1139513522008596634),(1132,113811198828698),(1134,1445724207648178236),(1136,29319845686888028321480733),(1138,132506252411081),(1141,37783211921949166198521888),(1142,309521584070549411513952895005),(1143,102814874558598),(1144,240188176272882659873069162527),(1145,2580767),(1146,37783211917454912755327005),(1147,1085494518890602715),(1149,986403780672577675),(1150,1013431426891784399),(1151,7637816833862081413153),(1153,139103322103961),(1154,139103322218696),(1156,106115288629401),(1157,1139531116141191322),(1159,123709286916303),(1163,3383607),(1165,2629943),(1166,792726452680319022),(1167,26297162157928486757777430),(1168,16926990787607296603275286),(1171,26599578080272879938953242),(1174,7896026205551691227270),(1178,9150593984536427307062),(1180,8486367044206531452959),(1181,1013431426891743432),(1182,990912328974688403),(1183,113812004135051),(1184,106115422879897),(1193,102815008759955),(1195,106115557187752),(1196,986403780940742794),(1198,932341340804694166),(1201,50478224155869445255217178),(1205,842273747645841542),(1208,3416411),(1217,9335169526511208890573),(1218,1135012671697158205),(1219,138548934615101),(1220,113262583087151),(1221,19647110820264355939139598),(1222,8265123215508995563547),(1223,74962293182698311858643142),(1228,1966254),(1230,1040445877024571527),(1233,8892393620597305336007),(1235,981898531508961418),(1236,8043712770123626700938),(1237,1135039612819210412),(1240,76171477306276163790143656),(1241,968388282986643591),(1247,11585253399457786454071),(1250,1761394),(1251,102816753819802),(1253,2039894),(1255,842270998531358858),(1256,55616786497414924738887814),(1258,1918659564040838266886),(1259,132504104607790),(1260,9298275992726473170974),(1261,8080642291464701894794),(1262,113810124955694),(1264,136352327213111),(1265,100615985488010),(1266,120407194837134),(1268,13651153631026661179442),(1270,837765749099577482),(1273,132505379938511),(1274,113810125013127),(1278,42041297796418856933272514776873041942),(1281,120410348970131),(1283,990912328639144083),(1284,968387732693991562),(1285,103915594293390),(1287,837765749099683982),(1288,9335169523761758765171),(1289,11585073225236054728730),(1290,96768432914478),(1291,1139540462795399282),(1292,1085481323139809415),(1293,981899081869263046),(1295,132506722107441),(1296,102815948431406),(1297,9335137990317962666160),(1298,123709756735695),(1299,1085491220020134095),(1306,66499000716595771708375155),(1307,9150598488137800417432),(1308,936862535503962271),(1309,1085485721589465289),(1311,123709622509772),(1312,136904298930380),(1315,123709890977992),(1316,13872496542762007986201),(1317,1139544862251253969),(1319,990912325082046578),(1320,12953493680),(1324,113811198828691),(1325,6899902034917157068915),(1326,9003029042994028437618),(1328,8302021240799134081227),(1330,1139544861244612796),(1338,990912328639299788),(1339,16926990841650492131688462),(1340,4612122915974116999197),(1341,138554371711148),(1350,76473708756653131980701811),(1351,1135039612819579088),(1354,10551803340134145040406),(1355,83566574952471),(1356,711654513233231905),(1357,12765709902292852490266),(1358,114363102093451),(1365,1085463729074856075),(1367,1842040971433844776),(1371,8486466158589753508040),(1372,10551929453568162258970),(1373,130307229155533),(1376,11437373169657520209951),(1377,8302021239149329752179),(1378,626472622171535567917967384691),(1380,132506252345520),(1381,869297544366366874),(1386,109412078436487),(1387,8523382166934332252302),(1388,123708816728209),(1392,981886983818403975),(1394,136902151184556),(1395,950359589014364275),(1398,1139544860908806301),(1399,103366643605651),(1402,9298244508215709925551),(1405,136349642858551),(1407,132504104689837),(1408,120960977616923),(1412,139103053611165),(1413,1085468127255675049),(1414,716158662817693830),(1416,13652184952592550117426),(1417,132506990485680),(1418,1135039612752363721),(1421,6899902032168378056819),(1422,29319845686869884500394006),(1423,6936818041062914310258),(1424,118207768879242),(1425,11806479192865622130720),(1426,132506252443860),(1427,9335065932723656450247),(1429,66196584758190690435940467),(1430,6936818041063652671602),(1432,1139544862318362829),(1433,9335169526510873321587),(1434,11806479192865622065184),(1436,139103321661585),(1438,132502963167313),(1442,986403230916870298),(1445,113810125045905),(1446,8486479672687237652682),(1448,9334894774494520754291),(1451,14020088512500852293692),(1453,10551929453568162258958),(1455,1135039612819472587),(1456,9298280541962209190092),(1459,113812742332555),(1460,86441553801713007995387935),(1462,128107736064201),(1463,9334894770645156020338),(1464,12618090910408166268950),(1466,74961702832842558601289880),(1467,119861331747017),(1468,309521584070535900715876286496),(1470,616566985831266862540575596744),(1471,27808651550416138681237526),(1474,132504104632497),(1475,1085495068377948360),(1476,7600743172038122463310),(1478,869297542957056114),(1481,111611974123661),(1483,932341340804718745),(1485,4612122915974116933661),(1486,869297544567668850),(1488,103916399558813),(1489,1842004685268148230),(1490,123709890822301),(1492,8892312547558212370639),(1493,102816485294234),(1496,1040428282691068039),(1497,8892380109248801398926),(1500,981904030141407378),(1505,120411087610010),(1506,936862535235526815),(1507,139103322177693),(1508,986401580642394259),(1511,13024536289673212559420),(1512,123709823770769),(1514,106114214731921),(1515,106115490029721),(1517,127008626122806),(1518,106115221594269),(1519,932341891634348177),(1520,8597119600884155211944),(1521,109413622153383),(1523,1040428282691272873),(1524,103366643761299),(1526,1085494515534741673),(1527,10551947455322220896270),(1528,1040445325121503367),(1529,1008893188419747873),(1530,1139531116678127770),(1531,9297870667657008095262),(1532,932341339932188810),(1536,98416425255046),(1541,986402131404865678),(1544,11437499272096421175334),(1547,76472638732920062094139546),(1548,123709756670152),(1549,963870386017198219),(1550,309521584070553915114050027549),(1551,1135039611141693582),(1552,123709555335325),(1555,1139540460647653546),(1556,788217356501565579),(1558,1859699),(1559,1049465171377447046),(1560,1035947225669755014),(1561,1121528814205788361),(1562,1008911880251637793),(1563,7600896314770914394139),(1565,26296202859679909463449614),(1566,96217938968711),(1573,11843647428077900193814),(1574,846779546095444138),(1575,986399381686542483),(1576,9335137989766931775669),(1577,101716571013289),(1578,9150593986729276547159),(1581,9335169526511208620205),(1582,842272098110136459),(1585,8892344070006086434985),(1589,98967926169768),(1590,106115490021547),(1593,1139544862250991788),(1596,8892199941622327533721),(1597,1892466),(1599,87420772081710),(1601,792729753027223687),(1605,132503232192558),(1607,1121499673859096746),(1611,1135039612752502985),(1614,1085491220020134100),(1615,12765664863547799822362),(1618,932341341542989970),(1621,1892438),(1623,126997284249623),(1628,123155503587415),(1636,981898531710288010),(1637,1135044011469701289),(1648,569518312424582741825109966982),(1649,8892344074404871397580),(1655,100615985512601),(1661,103366957998188231465033759),(1662,824246153319178382),(1663,1035945026109628550),(1664,76471937635017831065223308),(1665,8892267494516890919078),(1670,842273747646120104),(1671,65893947393870761792094364),(1676,9335137985368885264541),(1677,1040437628540108969),(1678,8080516174183870578843),(1679,123709756498077),(1681,11437499272096421175318),(1682,1139513522210095258),(1683,846779546028318867),(1685,1884207),(1688,85765866643483),(1691,1558357077675171922),(1693,11437373169657520111647),(1695,1687599),(1697,8486213926217247629345),(1699,93469830922286),(1700,932341891634372743),(1706,96217939001489),(1712,123708951093393),(1714,106390084357094681826557981),(1715,72846525437937515333279914),(1717,36574286205931623916429337),(1718,123705595469969),(1719,138554371571901),(1721,544755279439176704206725947536),(1722,1013430326574809241),(1723,11437733493362508881970),(1724,1751930493697449994),(1726,864778000343892001),(1727,8597218666330316988586),(1730,16980426977),(1736,1085491219214639249),(1737,136905372737755),(1738,136904298856652),(1739,1121520017106133149),(1742,138548934844507),(1743,132505983983792),(1744,123709823778905),(1745,1085495068646301872),(1746,139104395993304),(1749,1085494517279613073),(1750,76473450434699150415782092),(1751,1966310),(1759,100063678832697),(1760,299616249518986732075724759071),(1761,932341891634348167),(1762,96768164479022),(1763,792727003308638254),(1764,96768433111086),(1766,26296202859679909463449626),(1767,842267148361449518),(1768,842268248410013742),(1771,1085473625686343726),(1772,86443951896472381909368863),(1775,136343804387383),(1782,79167991570447),(1783,2039922),(1785,215421213946507966182341214239),(1787,240186664156269352916145717279),(1790,37781108803954885181751310),(1793,309519768837001462063827255318),(1795,1135039612819316912),(1797,1085473625619013777),(1798,132506721984685),(1804,986394433817034909),(1806,106115422855313),(1810,1966127),(1814,1499183),(1819,1135039612752101545),(1820,1135039612752240809),(1824,12987052816778924843040),(1831,936862532618076299),(1833,119857237205085),(1836,117657945710681),(1839,8043492068451037167649),(1841,1139531664017686696),(1842,123709756219537),(1844,132506252435609),(1846,139103322202320),(1847,106114751733806),(1848,96217939026059),(1850,106115557072924),(1851,8486466158038588162219),(1857,255041945254986797511415685137),(1861,93469629595694),(1862,86867928424477),(1863,864778000343957537),(1864,85766269313055),(1865,86871888109601),(1867,1966286),(1868,1139531116342124698),(1870,106114617516185),(1872,106114617417881),(1881,105563720744993),(1882,104577839343829602439716895),(1889,87421241925678),(1890,1747449987975569480),(1891,309512515282083774287235506190),(1892,10551803340134145040398),(1898,309521584070549423609117614102),(1902,139102986379445),(1903,132503030800430),(1904,69521389070624137638699208),(1906,1040445326933418126),(1908,75262753556493017099337870),(1911,8043712753078981705863),(1913,9187564032779678744752),(1914,932332544376094855),(1917,1139525618113151153),(1919,7600878292668978028559),(1922,932341891298746414),(1923,36574286124867380379582496),(1925,4543650976844674457477683794411550),(1926,1139531665762771132),(1930,96718677800160054364004384),(1935,85764121813009),(1936,85771570913311),(1939,128104447197230),(1940,16980385975),(1945,123709018407069),(1947,1499200),(1948,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee43e86491b7d 0x204c27581110029 0x215c05d80bd90d6 0x21f432488250c8e) (w 0x390205dcc7b106e 0xf608884eb007a 0x11cc2158a4b1cd9 0x23dc01240bf8aa6)) (q (w 0x10fc33c40c38176 0x12bc2b08111186e 0x209440982c70636 0x12dc532835d10fa) (w 0x29d451a8857090e 0x940d8855b0c8e 0x32e06180bb0c92 0x20944098d31095d))) (q (q (w 0x1924065898510fa 0x33e62583a68197 0x299453a84b71469 0x21fa068c55b0c8e) (w 0xd7406888251c06 0x1b5412c8a97019e 0x2ec01280cb1026 0x92061c0c30c92)) (q (w 0x3a5a05fc0bb017e 0x30e41b8c7b0186 0x31ea065c09b15ad 0x192440940bf817e) (w 0x1214698882481a3 0x13bc1e540df930a 0x2e8c04484d30e2e 0x34ec2988013090e)))) (q (q (q (w 0x158448b871f02a6 0x3c541b286fb090a 0x1554412887d10fe 0x215c0888ddf01be) (w 0x165c05f80d10c8e 0x30c21980bb004a 0x2d474b4013906e 0x4c0d88eb30aaa)) (q (w 0x12ea05ac0250176 0x2d405fc56517a2 0x4c0d88eb30aaa 0x1534009c0250176) (w 0x2d651d84a2804b 0x21f400cc4030031 0x21ac40980250026 0x1a6414984b08177))) (q (q (w 0xc6c03d88b5093e 0xa6424f40c382d2 0x1c446bc869500fa 0x14ec00684f31d8a) (w 0x114c23888f10f36 0xf0c25380c3089a 0xc6c2958a3b0082 0x12bc1b0835f058e)) (q (w 0x7f402440df82d2 0x245c37688bd0692 0x18c07c81ac8093 0x2c2420983c300b2) (w 0x1b9c66440598082 0x1ee406f80c300b2 0x12bc1ae82cb058e 0x1f4c69587fd02d2))))) (q (q (q (q (w 0x21840b484af06c6 0xd14028834880b3 0x127c35c82990dde 0x1460b482c7116a) (w 0x1bec6bc80670d19 0x1e6c02880490096 0x21cc061844d08e2 0xd7c3fe831b058e)) (q (w 0x10140b484af06c2 0x324295885700b2 0xc6c4308d2b02d2 0xb1c012801310fa) (w 0x12643588250176 0x3a64227849b17f1 0x2fd43e989f3182e 0x1fcc0e6815302b2))) (q (q (w 0x110c50f849e80a3 0x17cc20d405980f6 0x16414689ed044e 0x1f4c2af867f1ace) (w 0x144257835d06c6 0x73405e8857016a 0xa44409831b0fe6 0x4c3f98c5b0492)) (q (w 0x12443e81cd0ab6 0x1264358025104a 0x16648b86ed05bd 0x21fc00980491b5d) (w 0x6600c854c8093 0x64409831b0119 0x1241b2887d0c32 0x1264358013104a)))) (q (q (q (w 0x18e3e886d50f6d 0x21fc02480131b09 0x23646e83a680cf 0x1f4a034cda100d1) (w 0x113c2aa807b1d92 0x340c11688bf057e 0x1c0c35f8b350526 0x14dc5478b570f02)) (q (w 0x34ac23687fd00d2 0x21f441283650a9a 0x19c33480490026 0x12641b80131b5e) (w 0x2712033c9f3089d 0x48c3fe40698092 0x2ee34c81b4816b 0x11b460f873f0c71))) (q (q (w 0x30e2b08856817b 0x187c275831b008d 0x215c43588611026 0x209432281b100d2) (w 0x21f40098d850092 0x54c342404790fe 0xb6424385a68193 0x293c31389fd0cae)) (q (w 0xa2429b87d30ee2 0x187c275803d0842 0x204c4e2831b10ae 0x21aa01ec1b10032) (w 0x316c124803d1b0a 0x21f401281cd0fe6 0x1240238013104a 0xf643f80131b5e)))))) (q (q (q (q (q (w 0x204a023c5dd04e5 0x21ac29e801904ca 0x1a442b887d10c2 0x209401e83650026) (w 0xd1c1268b3480d3 0x31437786fb0f4a 0x1adc191831b0642 0x22d476380090d72)) (q (w 0x5a403d80a1014e 0x1a443e8861017a 0xd943348049004a 0x209401e80470ffa) (w 0x4c6d781b10026 0x187c0648484804b 0x3c5418d885709d6 0x21ac00c8813138a))) (q (q (w 0xd9400981b110fa 0x1240128825007a 0x271406188128033 0x153405e807b0c8a) (w 0x124009801910fa 0x209401e83650cd2 0x6641b80131b5e 0x176c031402580e6)) (q (w 0x7440e5884900d6 0x24e42c28d42807b 0x2da023c03d0362 0x12625d87bb08de) (w 0x18e0d885850b95 0x1ff402486d510f1 0xf402385d50bba 0x4c0d88eb3004a)))) (q (q (q (w 0x1f4a00cc01903a2 0x6441b4025918e 0x21aa01ec63b0033 0x152c58e40478002) (w 0x2b0c6ba8afa8093 0x2a540a9802480d3 0x21ac23581111572 0x1a5c0348d22804b)) (q (w 0x11ac08880250d76 0x31ec000886b10ae 0xed2000c647104a 0x1bbc11d834306ba) (w 0x348c03d86dd051a 0x1ff415682b51876 0x204c69f82c70222 0x41078e97104a))) (q (q (w 0x965c4884c8003 0x1aec30188931491 0x4445ad813f14ee 0x442b4069863e) (w 0xd22000cc7b0c8e 0x1b545ba407384fa 0xb1c03740a188da 0x209443e81690c8e)) (q (w 0x31ec000846b10c2 0xe443540018c76 0x7da037c0010073 0xa94155829f052a) (w 0x5d446340b7876e 0x71c73287b88187 0x2406187d31e42 0x1bc0e689990086))))) (q (q (q (q (w 0x230c0fb40438002 0x30e19c83370662 0x397c3ca85651e3d 0x93c36840c98362) (w 0x3ce4025821b05c2 0x6e46918a130692 0x1afc371869b12e2 0xadc5b887270e42)) (q (w 0x7442b811109ca 0x12e0b48813058e 0x308429b8dc10815 0x7442b804b0b0e) (w 0x37e137820f1026 0x7243d585650f89 0x322075c78d039e 0x3584075804301be))) (q (q (w 0x18ec000806f1332 0x3a843e240439d2e 0x3260e781c90f56 0x1a6437780730371) (w 0x3062039c6e10dba 0x37e239846d162a 0x212c076802503d5 0x11cc6c98e69109a)) (q (w 0x346c73a81f6804b 0x284c1a181590476 0xc4469186dd0dde 0xed452883b706ba) (w 0xb1c2ef87fd055a 0x215c06f802481db 0x961078813003a 0x1f3206fc1690075)))) (q (q (q (w 0x219c72f8dfd0aca 0x14dc0cc807b01be 0x18b42c484e50576 0x6c423688d10ec2) (w 0xb1c00e88570222 0x74a06fc20f1026 0x1cc007827b04fe 0x20fa039c2c70222)) (q (w 0x36941818ba50e5e 0x12c15688e50b0e 0x21043f080730ffa 0x6c4076802501be) (w 0x215c10788130222 0x1bc0218001003a 0x3ac15d862c804b 0x2b2423f878c8097))) (q (q (w 0x177c3fe82ad0192 0x1bc012804b1036 0x663d80010086 0x6c405b83a10185) (w 0x11c404d86d2804b 0x12e23f8d908087 0xe3c28c81391ae5 0x742b28c2117ba)) (q (w 0x1ce0008dae80df 0x162451b83fd151d 0x84c5128d9308e6 0x1cc04dc46d1cd2) (w 0x2de000854d008e 0x30e12d84670141 0x16740cc84471699 0x11b410988d10b12))))))) (q (q (q (q (q (q (w 0x11c000854d0193 0x283a000c0b700e6 0x23640548a59059a 0x2364016806100e7) (w 0x600087e880c3 0x223a054c2ad059d 0x28e43fe40b78c8e 0x2de05b885a81bf)) (q (w 0x2a3a064c09b0191 0xfc45be85830b6e 0x3242a640eb88da 0x29e05387fc8193) (w 0x1ff2076c2110ff9 0x9bc05640f7840e 0x3e61378246815b 0x1ff207dc2430ff9))) (q (q (w 0x8243fe40fd8506 0x41615387fc8203 0x1ff2084c2810ff9 0x282c3fe410b941e) (w 0x43e5d987fc821b 0x1ff208bc9a90ff9 0x296c3fe411997be 0x4865f387fc8237)) (q (w 0x1ff2091cc4d0ff9 0x25743fe412598a6 0x4be5e287fc824f 0x1ff209ccd270ff9) (w 0x31c3fe413b9a3a 0x4f658587fc818f 0x1ff20a0c8cd0ff9 0x2cb43fe4143963e)))) (q (q (q (w 0x52613789ce828b 0x1ff20a8cbb10ff9 0x35fc3fe41599b56 0x5866aa87fc82bb) (w 0x1ff20b1cc5d0ff9 0x3a743fe41679556 0x5ae63c87fc82d3 0x1ff20b6c3dd0ff9)) (q (w 0x2fb43fe417595ea 0x62e5f887fc82f3 0x1ff20c8c6b30ff9 0x35243fe41939dd2) (w 0x65e65287fc832b 0x1ff20cdcc830ff9 0xb43fe419d8b6a 0x67e19287fc805b))) (q (q (w 0x1ff20d0ce710ff9 0x1b4c3fe41a79b86 0x6c65b787fc8357 0x1ff20dcc39d0ff9) (w 0xac43fe4087810e 0x6f617587fc8377 0x1ff2069c0d30ff9 0xf843fe41c79852)) (q (w 0x73e23e87fc8393 0x1ff2074c0e90ff9 0x346c3fe41d391fe 0x76e0f487fc83af) (w 0x1ff20eec4bf0ff9 0x30f43fe40938126 0x78e5cb87fc83bf 0x1ff2054c0a90ff9))))) (q (q (q (q (w 0x20c3fe40438086 0x2e613780b88107 0x1ff2039c0730ff9 0x1843fe4025804a) (w 0x7966b087fc80c3 0x1ff2065c0cb0ff9 0x7442b405980b2 0x1840e6807283d3)) (q (w 0x7ae0de800880c3 0x247a0f6c63b0191 0x7e443083c5091a 0x2d9c42b81ef81fe) (w 0x191c0e1810b0306 0x3a5c4ee811f00e6 0x36bc41282c71c4a 0x31ec6d740018002))) (q (q (w 0x21fa000c0010307 0x2184412887d0b62 0x43b0809b0186 0x97438c41fb808e) (w 0x275c05483b51c1a 0x406481fb1a7e 0x31ec06440a9808e 0x7b400080470152)) (q (w 0x83c40980470002 0x3fc0a981268003 0x3aca02ccd2300b2 0x6642c440a9978e) (w 0x66623689dd0193 0x290425d8ad91d1d 0x49a054c0a90a26 0x1bec07f86ed137e)))) (q (q (q (w 0x7b61b28b231c06 0x3acc0fdcd97017d 0x29041d28d9483fb 0x1014228420188c2) (w 0x134c28e807b078a 0x1afc38f8729036e 0x1e92101c7410e6e 0x10a103cb6911e6)) (q (w 0x2b8477a4043807e 0x246c5604209841a 0x36c0c7420b874e 0x1e8c76181611836) (w 0x229c03640db803a 0x2c320b0c8e10afa 0x68407f81bf03be 0x1d8c0ac893a831f))) (q (q (w 0x743d180db0a32 0x5660bf812681b7 0x74a0bfc001106d 0x643f441df83f6) (w 0x7ea106c00103f7 0x1d443c41df83be 0x36bc323885710fa 0x1f4c4f2886083f7)) (q (w 0x3964083852f006e 0x240c42b831b0f72 0x191c3f489dd03f6 0x36bc000801310fa) (w 0x18ec4128e9702fe 0x2a443540139b5e 0x43f4801903b2 0x7340f78b668153)))))) (q (q (q (q (q (w 0x47c03981c30216 0x209416380a913ba 0x5fc00981e91d2e 0x2a62b287b88027) (w 0x46d7803d0fd1 0x7b431d8dde807b 0x21fc4128837007a 0x4c6d780011d2e)) (q (w 0xe40ef8e96807b 0x258c08541d98002 0x277408f81c302a6 0x20dc1b282c703b2) (w 0xf474b887f104a 0x1282009c0010026 0x3a640d484b901de 0x3894009403d8abe))) (q (q (w 0x68403940138306 0x1e6c0f087d280e7 0x277408581268307 0x6866d68a748217) (w 0x13c20d4c5530ab6 0x1c0e681c709c2 0x45417f8f050492 0x162003c9dd0026)) (q (w 0x277418d82c7122e 0x1f4c0f1800680b3 0x1bec1d587530526 0x21f42a6831b00b2) (w 0x1e106882502fe 0x1cf428a8b3d0a4d 0x7e460886e10dc6 0x20940098115097a)))) (q (q (q (w 0x5a0e3c17f0636 0x8741f484190d9e 0x22f430d857b0a4e 0x245c449873d0a2a) (w 0x1bec37f87010e06 0x21540e382930756 0x21ac18d8597058e 0x32ac0bf8825000e)) (q (w 0x1e01c887d000e 0x1640d586fb0089 0xc6c17f846d13ba 0x215c0c78036802f) (w 0x2cc13384e510c2 0xde17f86d5178e 0xdc0008e690c49 0x1892022c0130636))) (q (q (w 0x33a02cc31b0002 0x31441ae87b9020e 0x1ea442b81b9077e 0x1642a9855b0352) (w 0xc6c00b8037008a 0x8346168013022a 0x21f40bf8825000e 0x142c01a8b24802f)) (q (w 0xc6c01b80db1672 0x66443e854d1b4a 0x2094003820d002e 0x1e009817f05fe) (w 0x4bc03386f9142d 0x351c745802d17c6 0xbfc4ee8e77142a 0x4c4e28c7b022a))))) (q (q (q (q (w 0x1c1068c7b0a9a 0x21840b8803c800f 0x99406687b906ba 0x343238857020e) (w 0x21f44f08c7b002a 0x15ec0068c7a802b 0x1f4c3a987010e7a 0x278443e84cd002a)) (q (w 0x177443585df104a 0x1c0bf80011a56 0x34fa006c039041a 0x4c003800d0ec2) (w 0x40c2838856800f 0x361638d231582 0x22dc42b805110c1 0x1064058809f036a))) (q (q (w 0x1bec2bd857f0756 0x1b8448b86990e7a 0x20940008837001a 0x34ac2a680430f36) (w 0x37bc2ed80e709ca 0xbfc009800710e6 0x7e407f810a801b 0x6aa00acc111a46)) (q (w 0x15fc1d584530526 0x1b8448b873d0df6 0x343f489dd002a 0x20946958001106e) (w 0x176c07384e50a9a 0x4c00388731bde 0x19842fb400d85fe 0x1ee428185c908c6)))) (q (q (q (w 0x176c073800d0632 0x20dc439886b0a9a 0x3600380130002 0x3614006863b000d) (w 0x361401c80070c76 0x2cc2003c0070c76 0x6aa006c3bd170e 0xc6c0f6401588a6)) (q (w 0x21fc00c887d0fd2 0x34ac0008837000e 0x272a00bc54d104a 0xbfc70181ed0c3e) (w 0x1c43f854d1a56 0x5c4128001106e 0x245c00789ca806b 0x2ea007cb350df6))) (q (q (w 0x1fc379816500fa 0x8ec0ff403780da 0x1bb40db834300f6 0x3c37d83010d6e) (w 0x21cc3cd8037166a 0x3e16383651a56 0x1484300867310c1 0x4bc2028b5f0b4a)) (q (w 0x152c0b0845301be 0xc643dc81e30fa6 0xd400787e913ba 0x5c00982ff0086) (w 0x21fc0008837104a 0x21ac2a68d2b000e 0x81c4e5400f8072 0x82403281da806b)))))))) (q (q (q (q (q (q (q (w 0x1cc4ee80df005a 0x3ac43080350fd2 0x1c43f82ff002e 0xb1c6958001106e) (w 0x3c2a6846d104a 0x172c3f440178026 0x153402180170332 0xbfc000800f1a56)) (q (w 0x2d82007cdef0026 0x2b2200bc9f30ee6 0x1fa201ac47f007e 0x1534695801900c2) (w 0x3e007800105fe 0x3a00cc6d51af9 0x13bc25440378c8e 0xcc4f4808d083a))) (q (q (w 0x13443e861916ae 0x1bb43c187791426 0x380c37d86fd0226 0x377c1b282c71646) (w 0x1c43f803710ae 0xe4019c82502fe 0x31ea01bc00f18f6 0x1ee2019c00f0066)) (q (w 0x60c36a879b03ce 0x40098035106e 0x60a01ec033006e 0x11b47998a370b0a) (w 0x7401e8d3f106e 0x401b8c970066 0x18ec009800f000e 0x1e4098001801e)))) (q (q (q (w 0x66d7800101a1 0x7344f181590011 0x1c31f820c801f 0xce1868e8a8027) (w 0x21aa01bcce1134d 0xf635b87370afe 0x2d4022c20510d5 0x1dd40198e4e809b)) (q (w 0x11b431c89830826 0x405a800f009a 0x3e00989dd000e 0x400780bd0099) (w 0x18fc00989dd000e 0x60038649000e 0x2007c46d0191 0x600386491a56))) (q (q (w 0x70a009cb5f0899 0xce09680090256 0x23b2000c0010a99 0x1924000404d8526) (w 0x1e4568001800e 0xd6c08d8ae712b1 0x2028c0011756 0xb4c000405985a2)) (q (w 0x1961be800080c3 0x2033c3870001 0x22ec000406d870a 0x1fe0c4800080e7) (w 0x204fc1870001 0x61400040b182f6 0x2d60c080008167 0x205dc34f0001))))) (q (q (q (q (w 0x5bc00040c982ee 0x33e0be8000819b 0x2068c3810001 0xd4c00040db82e6) (w 0x3fe1ab800081d7 0x2085c3590001 0xe34000411386aa 0x4be1ad8000822b)) (q (w 0x20acca210001 0xb5c00040fb81f6 0x5961a5800082c3 0x20b7c38b0001) (w 0xd3400041718712 0x5de4a9800082e7 0x20bdc6c90001 0x271c000417d8e6a))) (q (q (w 0x60617c800082ff 0x20c1caff0001 0x1ef40004185940e 0x6265f48000830f) (w 0x20c7c8fb0001 0x46c000419992ae 0x6a639980008237 0x2091c1230001)) (q (w 0x343400041c39ba2 0x7666878000838f 0x20edcc4f0001 0x4e400041df9a4a) (w 0x4ee09d80008273 0x20f0c8ef0001 0x387400041e39742 0x5060a0800083cf)))) (q (q (q (w 0x20a1c1430001 0x514000404f809e 0x5260a48000828b 0x20b1c1630001) (w 0x309c00041ed9792 0x7ee565800083df 0x20bac1750001 0x6c00041ff95de)) (q (w 0x81e64780008037 0x2104c5cf0001 0x644000420d927a 0x64e0c980008323) (w 0x2108cb1b0001 0x2d4400042138c1e 0x86e68f80008433 0x2070c0e10001))) (q (q (w 0x382c000421d95da 0x8965ce80008443 0x2113c87b0001 0x15400042299282) (w 0x67e0cf800080ab 0x2116ce190001 0x2eac0004095812a 0x6c60d88000845f)) (q (w 0x2119cdcf0001 0x21c000423b971a 0x8fe1438000810f 0x2120c5110001) (w 0x24fc00040d381a6 0x47608e80008487 0x2122c33b0001 0x112c00041c98392)))))) (q (q (q (q (q (w 0x9264b58000848f 0x203cc0790001 0x351c0fb400191a6 0x8bc0e1c1c3049b) (w 0x1cc24e8212849f 0x4140cd42518466 0x9601287e88337 0x288a04ac64b0129)) (q (w 0x19340fb820d1dbe 0x215a129c08700ce 0x23ac2758537041a 0x21fc18d861916f2) (w 0x94c409883710fa 0xd746d782330392 0x2fd432642538226 0x15f45e7887c84b7))) (q (q (w 0x113c29884530a6e 0x65212ec3d90926 0x97432641959dbe 0x302c20483c304b6) (w 0x36bc12980a71432 0x2132129c11306ba 0x13ac3f6887719f6 0x96e42b84cb126a)) (q (w 0x104476f8a230a65 0x3ec033855b03ee 0x21ac129854c84bf 0x9864eb89b084a7) (w 0x18642a5831b0d3d 0x21f443f87d3106e 0x21c0ca82611026 0x2b1443582619b5e)))) (q (q (q (w 0x29c0ca8a1903ee 0x242a68daf010e 0x2c407d809f04c7 0xf0a129c25302e6) (w 0x29c4f98a190ee6 0x125c004854d04cb 0x3ec6d78213093a 0x84e2c88253138a)) (q (w 0x7dc24b86290c29 0x99e4e2819504ca 0x9ae04f80090a9a 0x36bc04382530426) (w 0x6aa109c59101f6 0x367c27184470882 0x6144ac8c8b0c9a 0x3004072805903b6))) (q (q (w 0x2ec07d8daf0466 0x261a0c2c21302ca 0x124c12e85310ab2 0x193460584090786) (w 0x286456280c7106e 0x29c00282db02ca 0x36bc10980bb030a 0x1a2a0c2c86b0a9a)) (q (w 0x1e5a0d5c7270d7e 0x1f9443488431d06 0x215c0d5825b101e 0x25644e2807b090e) (w 0x322c0cd8195123a 0x6140398061028a 0x3ec10980bb02ca 0x110c07441459b5e))))) (q (q (q (q (w 0x7dc126853502ba 0x8bc09780e51916 0x3a6043821100a2 0x220c2c31b093d) (w 0x2c4645806704c2 0x3a409d809f00fe 0x6564358daf028a 0x15320cdc06703ed)) (q (w 0x1fc04f8263032a 0x5146d780e90162 0x4bc0c8826a832b 0x63a0c8c591010e) (w 0x3dc004805f0c26 0x322c0fb8dc9142a 0x6540c8806102c2 0xe46d78087028a))) (q (q (w 0x3f4618844e80bf 0x2f0c779826513e6 0x18f438a890b050a 0x87c12b89d481ef) (w 0x1de41d483a70ce2 0x55c3a087390e06 0x152c58e857d02aa 0x21ac41b87d310fe)) (q (w 0xbdc0a587b10fd2 0x51616e835d00da 0x21fc184854b0269 0x1ec40d288130fa6) (w 0xb04176886b029a 0x2c00f81450226 0x64c0fc82150052 0x2d1433184431b8a)))) (q (q (q (w 0x17ec2fc81f708a6 0x2e31e80871996 0x1f4c43f8cb91735 0x5344358029906e) (w 0xa209ac06d05ee 0xbb4435814d034a 0xac01081350226 0x199c2fa844f185e)) (q (w 0x3f4635817f0c5e 0x2c14989d71dbe 0xf045e185d300ee 0x3a407b8017077e) (w 0x37bc31e8857010e 0x36bc02f8043039a 0x1f4c024887e8017 0x53c3d887e910d6))) (q (q (w 0x114c3308663003e 0x17ec2fc87a1034e 0x1adc37d83a8802f 0x1f4c43f8ab906ee) (w 0x7e3f48813106e 0x174c00b829313ae 0x2413283c10c56 0x18f442b808702e6)) (q (w 0x54c0e6805f1b5e 0x5e005809f0162 0x114c00480a7089d 0x249c55c83c5007a) (w 0x1fa414284e51026 0x4ec14989d7003e 0x54c058809f002e 0x36bc31e88570016))))))) (q (q (q (q (q (q (w 0x30d2005c1cd00be 0x17c021800b004a 0x112005c54d1b5e 0x11200bc0950c7e) (w 0x5c005401f812a 0x10440ed8b2a8017 0x5e2ad80fb04be 0x2a32005c00b0a99)) (q (w 0x69a010c16500b2 0x70a012c0a71dde 0x61c1178009014e 0x65c0538eee8053) (w 0x116075818900e6 0x9d45f78d010fa5 0x1afc08982c1117a 0x1f41b840498dc6))) (q (q (w 0x6d40d987d30022 0x3c4024815301b6 0xd743cd87b90532 0x4635f80c504aa) (w 0x44081808b1181 0x4618d86bf0dc6 0x19f4261814d0f71 0x8dc11c86550c2e)) (q (w 0x13d42fe85ab057e 0x15f42bd845309ca 0x13140f081ac8093 0x14dc29f867d0fa6) (w 0x1d043b880498092 0x28ec0ff83c30022 0x9420980770466 0xeac1ae82930b9a)))) (q (q (q (w 0x52008c31b07fe 0x2fbc76f857d00f6 0x19c3e981f70a7e 0xf0a00ac087022a) (w 0x1dc0ff8a3b0092 0x942e682330826 0x104c444857c8093 0x332462880410a6e)) (q (w 0x12476f80fd03ee 0x1adc449873d002a 0x4437d86ff0e02 0x10c0cf88370636) (w 0x21f4430864d010e 0x93403d8bee8023 0x5608a80670fa6 0x6241608d77032d))) (q (q (w 0x1adc48b801501d6 0x20dc18d804f0df6 0x21c430801110fa 0x11c00587e91026) (w 0x286468c40119b5e 0x4540d886c1014e 0x215c40987e90132 0x36bc0058011138a)) (q (w 0xf46ec88608023 0x215c10e84f908a6 0x19743308b87001a 0x18f4272881316ee) (w 0x3621987e901ce 0x2c006801110d5 0x3bc0a6400d9b5e 0x26c41f382330472))))) (q (q (q (q (w 0x2822008c0251356 0x3f40fb89a700f2 0x4659080111dbe 0x56043815d1355) (w 0x15f42e18453112d 0x1c043bc873d0cd6 0x5414983ab0dfa 0x139427a87b90022)) (q (w 0x3c1c3b587d310ae 0x14f441b831b183a 0x218443f80550c32 0x36bc0cf808710fa) (w 0x46409800b001a 0x50a01ec64310f9 0xeac1ae8293004a 0x1d043e9870307fe))) (q (q (w 0xc6c430889f14f2 0x21fc02a88370c86 0x67c6d7800b10fa 0x464098011001a) (w 0x332c57281991bad 0x2f84224404193ae 0x26ac2fd85d3084a 0x1f4a024c5b9010e)) (q (w 0x371403d86df00f2 0x124004821508a6 0x67c665802503ee 0x2822027c861010e) (w 0x1f4c42b806d01e6 0x108c0a9815b091a 0x104c5c98a9b0a3a 0x3f44d3844d080a)))) (q (q (q (w 0x156430853d03ee 0x13242468d37156d 0x19c42e18c331396 0x17e229853d1bde) (w 0x2b040a982c10215 0xd7431e88571572 0x15f4229805500be 0x245c39487790e7a)) (q (w 0x1bec37e87010d6e 0x13c1498edf0756 0x204c6f78043033e 0x14f40438041106e) (w 0x1f4a027c86110fe 0x1ec17e86df03c6 0x27cc6e2862f01ea 0x2410a805908a6))) (q (q (w 0x332c01281f70092 0x126430819f010e 0x1563338181040d 0x215c088848d0405) (w 0x14f44098def0c7a 0x12345bf407390c2 0x101431e88570222 0x3f44d3844d078a)) (q (w 0x218429e8813033e 0x1ca43bc805e80ef 0x17e1d486fb0dfa 0x42c0d682ed1915) (w 0x2e4c060842302a6 0x2adc088848d0826 0x1f4c2db863d10ae 0x17c1ae837700aa)))))) (q (q (q (q (q (w 0x1cc2be845300ee 0x13c18880490526 0x37bc021819f09ca 0x21c02088371026) (w 0x106430887f0a7a 0x21fc0208073113d 0x36bc00887e910c2 0x2e435800b001a)) (q (w 0x10c00581c91869 0x7c005c54d1b5e 0x5bc09c400d8a9a 0x18fc006401183ee) (w 0x904326400b8016 0xda00fc00b001b 0x27740cf811715aa 0x280c09640418482))) (q (q (w 0x2cc08f80498382 0x3c34209404f8016 0x332412080df1dc2 0x946648efb13ba) (w 0x15612089dd006e 0x21fc4eb8b9b106d 0xa4c6d787d3007a 0x5cc02a80cd004a)) (q (w 0x277401b802b024e 0x67c01681170482 0x21ac005801f009e 0x31fc0e2401f8a9a) (w 0xca01ec2050256 0xf4019c0b5019e 0x7e00f800b10d6 0xf600580b3023d)))) (q (q (q (w 0x2cc0288a030465 0x7c6f7803d0016 0x145958dee809f 0x7c01e804f0006) (w 0xf600580b30482 0x49c08b802b006d 0x153412089dd033e 0x152015c03d0016)) (q (w 0x2ba027c00b016a 0x57c41b873106ee 0x218443f87d313ae 0xa4c12088571b5e) (w 0x940b9804f1bde 0x54c01e801f005a 0x2d40678009019a 0xe42a6800b0056))) (q (q (w 0x36ba005c01f0c7e 0xf3422780fd0bf6 0x188c47e8a4714f6 0x564005849b041a) (w 0x36ba00fc2330c9a 0x14c200fc01f01d2 0xf64227813311fa 0x29c3268c0b14c2)) (q (w 0x8ca00fc00b003e 0x193408d805113b6 0x14942994025803e 0x424017402b8aa6) (w 0x2a3c589840101fa 0x11e464e8a4714f6 0x137c26a84db1b5e 0x2564249802b02b2))))) (q (q (q (q (w 0x14108811b1656 0x7e005801f004a 0x9648783d10785 0xae2a784970a61) (w 0x94423080a70049 0x7340148591138a 0x1534012c00b0056 0x5746d1401f803e)) (q (w 0x338c5938a1a8057 0x36bc016c46d1666 0xbe005801f0c9a 0xf62718cff18c5) (w 0x2f5a017c02f0a99 0x2ea455d404f80ca 0x26ac2fd8c2f0ba6 0x2f44c780a701fa))) (q (q (w 0x2c00f8daf08da 0xbe2a6802f02b2 0x5202ac22f03ed 0xf202fc1a913ae) (w 0x3740088c8b005a 0x193451f800501ca 0x2ccc108822f025e 0x2a5c4c5403d8016)) (q (w 0x140412c87e9106e 0x2d7c5138813169a 0x2f415f8a8f00f6 0x3b7c2a6807388da) (w 0x17c01e80150526 0x7c005802f1b5e 0xf603081de805f 0x15346d185bb1141)))) (q (q (q (w 0xf40fb8edf00bf 0x36bc4e28159003e 0x26c201ec02f0016 0x153202fc00b00be) (w 0xf402f80fd017a 0x2c0ac8daf138a 0xa200fc02f003e 0x18440dc4029833e)) (q (w 0xa46d78087138a 0xbc00f822f025e 0xbe05389b2803f 0x289c07e87550e85) (w 0x263c5d480bd079a 0xbc119809f005a 0x2c6d7846d0c9a 0x682017c54d003e))) (q (q (w 0x36bc599864d19c6 0x2201ec00b0aa6 0x2c6d780bd014e 0xf400f809f00fe) (w 0x1de03281f6807b 0x193201ec03d0a99 0x1ca016c00b005a 0x5414989d71dbe)) (q (w 0xbc0058daf005a 0x372200ac54d007a 0x1dea016c2310456 0x63401b402f844e) (w 0x27c1338232807b 0x2a039c0bb02b2 0x3f402f407d8ec2 0x2714039807d017a))))))))) (q (q (q (q (q (q (q (q (w 0x7c00581591b5e 0x289a02fc591002a 0x164c52e80e31772 0x322c03081810322) (w 0x17c6d7802b138a 0x5400f800b0b22 0x6d455c8efe802b 0x5600a854c803f)) (q (w 0xae00a801d0c99 0x17e0fb81691531 0x564112823b03ca 0x15942c08b7480c3) (w 0x1ce00e80bf1842 0x94030807d9d66 0xac00580150052 0x2c46ba8a988053))) (q (q (w 0xf2030c01d08c2 0xed463680fd00de 0x794030801d02e6 0x8a454c403d8016) (w 0xf402280d1005e 0x2c0f2801b00c2 0x3acc0588072805f 0x67c0158029005e)) (q (w 0x12ea00ac0150016 0x153200cc0350032 0x364c6d74015802a 0x1f7a014c00b002a) (w 0xe6c00a402b97ee 0x52017cdaf0016 0x2db454740358c7a 0xa423685091dc2)))) (q (q (q (w 0x36bc0058015005e 0x3400ac54d006a 0x940598048801b 0x3600a80b3001a) (w 0x153400680410029 0x6e00d81f6801b 0x90400582010081 0x362a6800d002a)) (q (w 0x154c31184991421 0x126476f8c62802b 0x4631180670022 0x2f46b780fd0bf5) (w 0x4bc23082330022 0x7340a082490c96 0x2c236800d012a 0x96325800c8023))) (q (q (w 0xdc61780fd0bf9 0x3404a80fb004a 0x96005846d131e 0x17f42b181c7025d) (w 0x44012813d057e 0x46005846d001a 0x44014c63f0019 0x1532017c54d1b5e)) (q (w 0x2542a64025804a 0x34017809f0466 0x17f2012cdaf004a 0x218415f87d3009a) (w 0x16c004809f01b6 0x21fc04a80bd08da 0x3ca443e854d106e 0x4f41078019005e))))) (q (q (q (q (w 0x2c6d78645004a 0x22005c029001a 0x1532012c09f00fe 0x340198daf0022) (w 0x2e006863f0016 0x21f403a8047106d 0x2c32388571026 0x1ee2006c8790072)) (q (w 0x21f43f48e5900d2 0x4047378dc500f6 0x1946ba881303ee 0x215c0ac81131586) (w 0x46006800b0c8e 0x24240b480770765 0x21fc24681a30f72 0x44409887d10c2))) (q (q (w 0x191c42b8159048e 0x179412540118016 0x21fc18d8619011a 0x54409883710fa) (w 0x44c561835d0412 0x5643c800b0c8e 0x1f4c1ae815b0909 0x1f4a000c0010226)) (q (w 0x186447a8ed50152 0xc6c246800110fe 0x1fa430f8861106e 0x4400a881310fa) (w 0x34005864710ae 0x7ec032805e8003 0x460f281590226 0x9a200ac21b03a5)))) (q (q (q (w 0x8fc24c80d90196 0x20dc749800b0aaa 0x1f400586471586 0x74a008c0fb0022) (w 0x44000402980e6 0x3c9c2e04001801a 0x29c22785a907f2 0x8cc006c0ed07b6)) (q (w 0x31ec0058c2d0002 0x60978e970016 0x26740f988ab0b29 0xb6c07683db014e) (w 0xba2008c00b0466 0x42017c00102ca 0x860ac80010042 0x2abc3af87471621))) (q (q (w 0xc6c30c820b039e 0x1fa430f883710fe 0x404010881310fa 0x215c02c81f7042e) (w 0x2c2cb86470022 0xbc00081590582 0x77408c40219d2e 0x540144033986a)) (q (w 0xa60a384ba802b 0x7dc08080150065 0x564005801100b2 0xbc00080211d2e) (w 0x6a008c00b18f6 0x4400581d7045e 0x6e03886ba802b 0x1fa44098561106d)))))) (q (q (q (q (q (w 0x93c1ae802180f6 0x191c42b887d01fe 0xbe00a80110016 0x3a4a019c21900a9) (w 0x8bc0fb883702e2 0xbc00a801101fe 0x35c06e8028806b 0x49401682db020a)) (q (w 0xbc01a81f30242 0x44000800b002a 0x463d800a8003 0x66406381128003) (w 0x2c1238e3903ee 0x113a008c1590002 0xf6c05385a9021e 0x1cdc6b2401581da))) (q (q (w 0x1adc41e87c71066 0x92a014cb5b0ac2 0x21f401487df13b2 0x16ac2d18dc500f6) (w 0x1c22014c35d1c0e 0x20f441982d509d6 0x7dc03c8028805b 0xbe0ac8c2d033a)) (q (w 0x24d4407854b0e11 0xd640a88170f86 0x113a01bc9a30b51 0x35bc01b85f50b42) (w 0x3f40848c0b0812 0xbc01a40378016 0x30b40ce81f700f2 0xbe42b835d02b2)))) (q (q (q (w 0x11b45618d6f0bf5 0x443238037005e 0x461680150466 0x263424240378016) (w 0x1f6401680970636 0x56c2ff403d8222 0xf443287d7091a 0x181407e84f1078a)) (q (w 0x1e43ec8035005e 0xd740ac819d03ee 0xbe616864710ae 0x17ec2d088a31add) (w 0x4a020c46d1b46 0x10407e84f10b42 0x44c01b802f08da 0x77c00a82330022))) (q (q (w 0x30b4005819d03ee 0x8cc02c81590002 0x2c0ce81f7002a 0x4e61681590002) (w 0x2caa017cedf1c6d 0xde07d800b0c8e 0x20c39381cf0059 0x96442d813f0112)) (q (w 0xa4084803f13a2 0xd743f480350222 0x7dc17b806d05e2 0xa642b8159005e) (w 0x4fc381848b0105 0x22408885a30e4e 0x14cc272881316be 0x325c23c8a47193a))))) (q (q (q (q (w 0x126424d88570052 0x121c01b800503da 0x4005895904be 0xd743f480fb02b2) (w 0x7da002c0110026 0x5640ef864702da 0x21fc6ce8b568053 0xffc37e877910c2)) (q (w 0x204c43e802d906e 0x44c1ae800500da 0xa401781f70022 0x2c0008c2d0026) (w 0x261c016400582b2 0xf52016c8130053 0x39044c640458b66 0xc6c0e78dcd0e82))) (q (q (w 0x21f43f48111106e 0x11448283991026 0x16429b823301da 0x5b400b81f71cc6) (w 0x4005864710ae 0x4c0088c2d02b2 0x182200bc0050582 0x44418d81cf0ebe)) (q (w 0x186441b87e91026 0x3b4160801110fe 0x8cc323885710fa 0xbc0fb8059006e) (w 0x140ac800b0002 0xe2002c013002e 0x400281c90032 0x215c01e8034800b)))) (q (q (q (w 0x1efc2a088ea8023 0x1f6c3f187ef13b2 0x1c6470340138fbe 0xcc07f822f1916) (w 0x4005800502f2 0x204c014887c8003 0xc6c04e4005906e 0x2c0008c7a802f)) (q (w 0x28c03a88588003 0x204c55c86bb106e 0x6c55c402990ae 0x6e27288130222) (w 0x31cc318890f08ca 0x1fa432388570052 0x5cc0ac81530053 0x30b40068233013e))) (q (q (w 0xbe00582470002 0x21fc430897102bd 0x1fa44098ab90d72 0x27c01780338fa6) (w 0x21f4006823301b6 0x30b4005864710ae 0xca017c00102a6 0x27c06d802f151a)) (q (w 0x191c42b800d0466 0x5cc0ac81530016 0xbe74b8c2d0002 0x2a6201ac6470015) (w 0x21ac0f283b31212 0x1fa40e5883702b2 0x8cc06d87d31d1a 0x30b40b9800b001a))))))) (q (q (q (q (q (q (w 0x36000802f1d2e 0x19543b886bf0b79 0x16ac43e887f0c32 0x5ac0ba83110f62) (w 0x2b140a989d71bae 0x54323816d03ee 0x3b4022817302b2 0x30b4000809f0466)) (q (w 0x88a017c00b001a 0x18641ba83ab09de 0x1bec18d80a307fe 0x21f441b887f1126) (w 0x7c35d86b71026 0x2b1401780378fd2 0x215c0b681f705ba 0x191c00a80450126))) (q (q (w 0x165c04f823301da 0x5cc0ac81530016 0x342f18c2d0002 0x147c29b8edc805f) (w 0x2dc62a89d1091a 0x1ae435d807112e2 0x8d201ecab90222 0x1f0c5ed880f091a)) (q (w 0x215c2cb803d101a 0x145c3a88c50807b 0x126599846d0826 0x1f9424684eb0469) (w 0xf43f687e30f7e 0x3ec0a982470092 0x6740fb804302e6 0x191c42b892d02b2)))) (q (q (q (w 0x8cc06a80db005e 0x2c0068c2d002a 0x327c62a403d8002 0x1ae435d807112e2) (w 0x204c021cab90222 0x2a3a024c8570fb2 0x1624026c59d0b42 0xac302405588da)) (q (w 0x72402a87d90092 0x8cc42b80db007a 0x54c00580150c8e 0xbc0068c2d0002) (w 0x8cc0768044802b 0xae00580db0732 0x204c4358e530085 0x2ac087403d90ae))) (q (q (w 0x14dc59c85830b52 0x1ee427281f9078a 0xc449085ff0182 0xc6c24684c70d76) (w 0x21f44308ab90222 0x215c07d803d1026 0x6340a98247106e 0x191c0b681f70056)) (q (w 0x340ac800b002a 0x1fa40178001185a 0xae0e4800c802b 0x44435d88550061) (w 0x3c2a018c8131572 0x186401887db0ff6 0x1ee2018c87d10fe 0x1b543f48861098e))))) (q (q (q (q (w 0x20dc018802d10ae 0xd442b887d0056 0x40a9802f002a 0x5441194015801a) (w 0x17ac61a80db007e 0x3400a81c90032 0x2c63d80010016 0x560c58008801b)) (q (w 0x2c04f807f1d2e 0x932015c00d0002 0x91c10c80670042 0xd74323885710fa) (w 0x36c06480148043 0x215c0108032802b 0xa454640218c8e 0x8443e82470432))) (q (q (w 0x54c006802b002a 0x54019800b0002 0x54c005864710ae 0x3a5c015800d0002) (w 0x2c0c58024802b 0x960cd81228043 0x6242f98a9d0011 0x94645806703de)) (q (w 0x2c0c581790432 0x4c02080108053 0x5e4091835d0332 0x5443e80290042) (w 0x34323818b03c2 0x160a015c0010016 0x44236804d0036 0x215c0a9835d0026)))) (q (q (q (w 0x7647728e8a8023 0x191c0f0801101c2 0x84014802b13ae 0x54000818b10fa) (w 0xda008c00b001a 0x9c2ca85f103de 0x191c16e8e8b10ae 0x158c00481f701da)) (q (w 0x1fc09d89d7007e 0x40a98597013e 0x3400a81790bc6 0x10a2009c0110016) (w 0x204c43e86b70636 0x215c41b87e9003e 0x943238293007e 0x40a982470432))) (q (q (w 0x2c006801502f2 0x5c3f440118022 0xd442b81c9106e 0x7e403d887d1026) (w 0x540068dc9142a 0x21f40c28812802f 0x3b4745883700f6 0x1406d80c90012)) (q (w 0x5c14989d70fd2 0x2c00a80130022 0x16006800102a6 0x1fa443581e51e41) (w 0x62c0f087d31d1a 0x4002800d0016 0x6461a40119d2e 0xfc06d8dc68027)))))) (q (q (q (q (q (w 0x72400c80130bd6 0x3400080050022 0x2c324800b18f6 0x1631d800a8003) (w 0x6005863b0001 0x564006c0d318f5 0x3fa008c0010016 0x3a5c009c9dd021a)) (q (w 0x40088241023a 0x58c00440158016 0x440de8015030e 0x32008c0010016) (w 0x4005801103ea 0x2c0ac81ea8023 0x5600080cf016a 0x40058011001a))) (q (q (w 0x1ee2006c00b0c76 0x218430c8d6b02ee 0x215c028881310fe 0x56443e80130432) (w 0x6ec0048241023a 0x7c40b38015000a 0x904005811d03ea 0x2c63d800d0002)) (q (w 0x34ac000c00b0c92 0x214238808e800b 0x5fc1d9400b88a6 0x79c0fb400d80ca) (w 0x16146fb886a8023 0xf5c3dc89e110ae 0x37b441b83330c76 0x9e469f8e250172)))) (q (q (q (w 0x91c002800104fe 0x38940004013800a 0x9dc34b8306802b 0x5e0db898b0d76) (w 0x91c41b89e1195e 0x1400080130c76 0x2009c8130fd2 0x8f444140199a7e)) (q (w 0x20ea00dc83d10e2 0x7e418883300a6 0x8642e823d10c9 0x113c20283c516fd) (w 0x1ec101800b089a 0xc6c6f9400b8102 0x84246800b0616 0x444219801b003e))) (q (q (w 0x20dc4f080168017 0x20dc4f08df6802f 0x5c13f827910d6 0x18ec32388570222) (w 0x2c04493401b8002 0xf1451384e50966 0x2b0c2278a470786 0x1ec00d846d192e)) (q (w 0x191c42b8111002e 0x2a00dc0010c76 0x3c42b827f04f2 0x18ec00b807b0036) (w 0x215c0888013002a 0x400280190c8e 0x6404d80468017 0x2182007c0150016))))) (q (q (q (q (w 0x1ae44b8887f1d6a 0x1d5c3ca401796b6 0x18e41f98787080a 0x30c00b807b0102) (w 0x215c005800f008e 0x4c00080150c8e 0x204c3f480050032 0x2c71680008017)) (q (w 0x3e0088bf28017 0x3a008c9890001 0x15bc15d8bd514a2 0x344174400f97e6) (w 0x2a62003c22d000e 0x1c0078e690096 0x2e12003c00b0022 0x3c1108245052a))) (q (q (w 0x4602781f6801f 0x4e0c18a9906ce 0x139400681530075 0x6bc29b8ba511ca) (w 0xae419f8e5f05e6 0x91436a81310766 0x3c025801301a2 0x1c41b81830c76)) (q (w 0x2c0f488130222 0x177c03540079d2e 0x474b80070742 0x17b2003c0050016) (w 0x3cdc003400d841e 0x5e748800a8027 0x7543dc8d6d0f35 0x4c006801703a2)))) (q (q (q (w 0x2a003c00b000e 0x1554039400d8072 0x18c0fe85891d1e 0x2c2e58471001a) (w 0x2a62006c007002a 0x18ec05040118022 0xe540088005003a 0x11b402585890572)) (q (w 0x340c1800f0c5a 0x1fa40058007002a 0x6fc01180ac800f 0x7d407c400b8382) (w 0x360a4821105b6 0x522007c0910381 0x90c004401181ba 0x4e2a880008013))) (q (q (w 0x36006805d0421 0x21f437f8e5900ad 0x204c31d81070a1e 0x34ac41b87b90f36) (w 0x2d2c000801310ae 0x62009c0070032 0x33f2004c0070012 0x64009800902fa)) (q (w 0xc0054009800e 0x4c0958ef5001e 0xe00380010012 0x33bc0e081770019) (w 0xe0018001000e 0x7040df81290019 0x260038001041e 0x2409b8c1b0021)))))))) (q (q (w 0x704011820f0002 0x32004c007037e 0x7040048177041e 0x600180070002) (w 0x27d2001c00702f6 0x2d400180a50a52 0x1c00080b30032 0x518f6)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h55 h59 h61 h80 h95 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2538691 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4031,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z937,(R u98 Z1841 98),Z2912⟩,⟨⟨Z308,Z4163,Z308,Z308⟩,Z1156,Z2059,(R Z3229 u128 128)⟩,⟨Z513,Z1349,Z2256,Z3618⟩,⟨Z658,Z1529,Z2472,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z982 18),(R u98 Z1932 98),(R Z2991 u50 50)⟩,⟨Z342,Z1211,(R Z2114 u97 97),Z3412⟩,⟨Z545,Z1407,(R (R Z2300 u47 47) u61 61),Z3718⟩,⟨Z715,Z1606,(R u123 Z2628 123),Z3917⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,Z1052,Z1985,(R u127 (R u123 Z3055 123) 127)⟩,⟨(R Z404 u80 80),Z1235,(R u98 Z2160 98),Z3488⟩,⟨Z588,Z1447,Z2339,Z3764⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1739 98),(R Z2699 u114 114),Z3943⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4128 u53 53) u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z2039,(R u123 Z3105 123)⟩,⟨(R u65 Z449 65),(R u18 Z1299 18),(R u123 Z2216 123),Z3578⟩,⟨Z628,Z1502,Z2367,Z3848⟩,⟨Z791,(R Z1796 u97 97),(R u55 (R Z2829 u53 53) 55),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4038,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z950,Z1880,(R (R Z2935 u59 59) u61 61)⟩,⟨Z320,(R Z1176 u95 95),Z2067,Z3320⟩,⟨Z524,(R (R Z1367 u31 31) u59 59),Z2261,Z3633⟩,⟨Z664,Z1534,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3897⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),(R u98 Z1942 98),Z3001⟩,⟨Z346,Z1215,(R u34 Z2122 34),Z3432⟩,⟨Z551,Z1423,Z2311,Z3733⟩,⟨(R Z720 u80 80),(R (R Z1630 u31 31) u64 64),(R Z2643 u119 119),Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4110,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1074 u81 81) u117 117),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u1 Z411 1),Z1251,Z2170,Z3496⟩,⟨(R Z613 u80 80),(R (R Z1473 u31 31) u61 61),Z2344,Z3794⟩,⟨Z779,Z1763,Z2793,Z3949⟩⟩,⟨⟨⟨Z261,Z4135,Z261,Z261⟩,(R u82 Z1119 82),Z2043,Z3177⟩,⟨Z459,(R u82 Z1316 82),Z2228,Z3585⟩,⟨Z634,Z1507,Z2371,Z3859⟩,⟨Z795,(R u34 Z1811 34),(R u55 Z2865 55),(R (R Z3976 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4044,(R u1 Z99 1),(R u1 Z99 1)⟩,Z962,(R (R Z1901 u97 97) u117 117),(R u123 Z2953 123)⟩,⟨Z331,(R (R Z1181 u95 95) u119 119),(R Z2089 u33 33),Z3325⟩,⟨Z531,Z1394,Z2267,Z3641⟩,⟨Z670,Z1539,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3906⟩⟩,⟨⟨⟨Z172,Z4069,Z172,Z172⟩,(R u82 Z1008 82),(R u98 Z1950 98),Z3010⟩,⟨Z363,Z1222,(R u34 Z2137 34),Z3454⟩,⟨Z559,Z1433,(R (R Z2325 u111 111) u125 125),Z3741⟩,⟨Z724,(R (R Z1654 u95 95) u128 128),Z2678,Z3929⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4114,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1082 18),(R (R Z2010 u111 111) u119 119),Z3087⟩,⟨(R u1 Z424 1),Z1267,(R (R Z2195 u47 47) u59 59),Z3517⟩,⟨(R Z617 u80 80),(R Z1494 u95 95),Z2357,Z3817⟩,⟨Z783,Z1779,(R (R Z2802 u114 114) u117 117),Z3955⟩⟩,⟨⟨⟨Z282,Z4140,Z282,Z282⟩,Z1130,Z2047,(R (R Z3201 u61 61) u64 64)⟩,⟨Z489,(R u82 Z1325 82),Z2233,Z3593⟩,⟨Z648,Z1512,Z2377,Z3864⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2898,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),(R u34 Z1916 34),Z2966⟩,⟨Z335,Z1199,Z2097,Z3337⟩,⟨Z541,Z1400,Z2273,Z3668⟩,⟨Z695,Z1545,(R u55 Z2600 55),Z3912⟩⟩,⟨⟨⟨Z186,Z4075,Z186,Z186⟩,(R u82 Z1012 82),(R u55 Z1968 55),(R u127 (R u123 Z3045 123) 127)⟩,⟨(R Z400 u80 80),Z1226,(R u98 Z2152 98),Z3462⟩,⟨Z563,Z1439,Z2330,Z3759⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1719 34),Z2691,(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),Z2025,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u65 Z441 65),(R Z1282 u81 81),Z2205,Z3560⟩,⟨Z621,(R Z1498 u125 125),Z2362,Z3835⟩,⟨Z787,Z1790,(R u63 (R u55 Z2815 55) 63),Z3960⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4158 u53 53) u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u55 Z1139 55),Z2054,(R (R Z3224 u125 125) u128 128)⟩,⟨Z498,(R u82 Z1332 82),Z2252,Z3613⟩,⟨Z653,Z1520,(R (R Z2456 u47 47) u64 64),Z3874⟩,⟨Z917,(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z940 u17 17),Z1850,Z2922⟩,⟨⟨Z309,Z4167,Z309,Z309⟩,Z1158,Z2060,Z3317⟩,⟨Z518,(R (R Z1363 u31 31) u59 59),Z2257,Z3619⟩,⟨Z659,Z1530,(R (R Z2482 u111 111) u128 128),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),(R u98 Z1936 98),Z2992⟩,⟨Z343,Z1212,(R Z2115 u97 97),Z3417⟩,⟨Z546,Z1412,(R (R Z2302 u47 47) u61 61),Z3719⟩,⟨Z716,Z1617,(R u123 Z2629 123),Z3918⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4105,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1063,Z1988,(R u127 (R u123 Z3056 123) 127)⟩,⟨(R Z405 u80 80),Z1239,(R u98 Z2161 98),Z3489⟩,⟨Z590,(R (R Z1469 u31 31) u61 61),Z2341,Z3765⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,Z3944⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4129,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),Z2040,(R u123 Z3106 123)⟩,⟨(R u65 Z450 65),(R u18 Z1302 18),(R Z2218 u111 111),Z3579⟩,⟨Z630,Z1503,Z2368,Z3849⟩,⟨Z792,Z1799,Z2859,Z3971⟩⟩⟩,⟨⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z951,Z1882,(R (R Z2938 u59 59) u61 61)⟩,⟨Z323,(R (R Z1177 u95 95) u119 119),Z2070,Z3321⟩,⟨Z525,(R u123 Z1382 123),Z2262,Z3635⟩,⟨Z665,Z1535,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),(R u98 Z1943 98),Z3003⟩,⟨Z348,Z1216,(R u34 Z2125 34),Z3437⟩,⟨Z555,Z1424,Z2320,Z3735⟩,⟨(R Z721 u80 80),(R (R Z1631 u31 31) u64 64),Z2647,Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4111,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,(R Z2006 u111 111),(R u127 (R u123 Z3063 123) 127)⟩,⟨(R u1 Z414 1),(R Z1259 u17 17),(R (R Z2191 u47 47) u59 59),Z3498⟩,⟨(R Z614 u80 80),Z1478,Z2345,Z3799⟩,⟨Z780,(R Z1769 u33 33),Z2794,Z3950⟩⟩,⟨⟨⟨Z262,(R (R Z4136 u53 53) u117 117),Z262,Z262⟩,(R u82 Z1120 82),Z2044,(R (R Z3198 u61 61) u64 64)⟩,⟨(R Z483 u2 2),(R u82 Z1319 82),Z2229,Z3587⟩,⟨Z645,Z1508,Z2374,Z3860⟩,⟨Z796,(R u34 Z1812 34),(R u55 Z2866 55),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4045 u53 53) u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z966 u81 81),(R (R Z1903 u97 97) u117 117),(R u123 Z2954 123)⟩,⟨Z332,Z1182,Z2091,Z3327⟩,⟨Z532,Z1395,Z2268,Z3642⟩,⟨Z678,Z1540,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3907⟩⟩,⟨⟨⟨Z176,Z4070,Z176,Z176⟩,(R u82 Z1009 82),Z1958,(R Z3013 u114 114)⟩,⟨Z383,Z1223,(R u98 Z2145 98),Z3456⟩,⟨Z560,Z1436,(R (R Z2326 u111 111) u125 125),Z3745⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2679,Z3930⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4115,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1083 18),Z2011,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u65 Z434 65),Z1268,(R (R Z2196 u47 47) u59 59),Z3525⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),Z2358,Z3818⟩,⟨Z784,Z1781,(R (R Z2804 u114 114) u117 117),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨⟨Z287,(R (R Z4153 u53 53) u117 117),Z287,Z287⟩,(R u55 Z1133 55),Z2051,Z3220⟩,⟨Z491,(R u82 Z1328 82),Z2240,Z3595⟩,⟨Z650,Z1513,Z2380,Z3866⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2901,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4053,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z972 18),(R u34 Z1918 34),Z2968⟩,⟨Z336,Z1202,Z2103,Z3339⟩,⟨Z542,Z1401,Z2276,Z3670⟩,⟨Z697,Z1546,(R u55 Z2601 55),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨Z187,Z4077,Z187,Z187⟩,Z1023,(R u55 Z1970 55),(R u127 (R u123 Z3049 123) 127)⟩,⟨(R Z401 u80 80),Z1228,(R u98 Z2154 98),Z3463⟩,⟨Z564,Z1440,Z2331,Z3760⟩,⟨(R (R Z771 u80 80) u95 95),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2692,Z3936⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4122,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2026,(R u123 Z3099 123)⟩,⟨(R u65 Z443 65),(R Z1285 u81 81),(R u123 Z2210 123),Z3572⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),Z2363,Z3837⟩,⟨Z788,Z1791,(R u63 (R u55 Z2823 55) 63),Z3964⟩⟩,⟨⟨⟨Z300,(R (R Z4159 u53 53) u117 117),Z300,Z300⟩,(R u55 Z1142 55),Z2055,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z509 u66 66),(R u82 Z1334 82),Z2253,Z3614⟩,⟨Z654,Z1525,(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨Z922,(R u98 Z1838 98),(R (R Z2909 u119 119) u128 128),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,Z1852,(R (R Z2933 u59 59) u61 61)⟩,⟨Z310,Z1161,Z2063,Z3318⟩,⟨Z519,(R (R Z1364 u31 31) u59 59),Z2258,Z3620⟩,⟨Z660,Z1532,(R (R Z2483 u80 80) u111 111),Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4060 u53 53) u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z986 18),(R u98 Z1937 98),Z2997⟩,⟨Z344,Z1213,(R Z2116 u97 97),Z3420⟩,⟨Z547,Z1413,Z2307,Z3722⟩,⟨(R Z718 u80 80),(R (R Z1628 u31 31) u64 64),Z2630,Z3919⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4108,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1071 u81 81) u117 117),Z1991,(R u127 (R u123 Z3057 123) 127)⟩,⟨Z406,Z1242,(R u98 Z2163 98),Z3493⟩,⟨Z599,(R (R Z1470 u31 31) u61 61),Z2342,Z3769⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,Z2773,Z3945⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4131,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),Z2041,Z3111⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),Z2223,Z3581⟩,⟨Z632,Z1504,Z2369,Z3854⟩,⟨Z793,(R u34 Z1800 34),(R u55 Z2860 55),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4040,(R u1 Z89 1),(R u1 Z89 1)⟩,Z960,Z1887,(R u123 Z2941 123)⟩,⟨Z328,(R (R Z1179 u95 95) u119 119),Z2076,Z3323⟩,⟨Z529,(R u123 Z1387 123),Z2265,Z3637⟩,⟨Z666,Z1536,(R (R Z2487 u80 80) u128 128),Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4067,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),(R u98 Z1944 98),Z3004⟩,⟨Z349,Z1217,(R u34 Z2134 34),Z3439⟩,⟨Z556,Z1425,(R (R Z2323 u111 111) u125 125),Z3737⟩,⟨Z722,Z1643,Z2652,Z3925⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4112,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),(R u123 Z3068 123)⟩,⟨(R u1 Z417 1),(R Z1260 u17 17),(R Z2192 u47 47),Z3500⟩,⟨Z615,Z1481,Z2354,Z3813⟩,⟨Z781,Z1777,Z2799,Z3951⟩⟩,⟨⟨⟨Z275,Z4137,Z275,Z275⟩,(R u82 Z1121 82),Z2045,(R (R Z3199 u61 61) u64 64)⟩,⟨(R Z484 u2 2),(R u82 Z1322 82),Z2230,Z3589⟩,⟨Z646,Z1509,Z2375,Z3861⟩,⟨Z797,(R u34 Z1815 34),(R u55 Z2869 55),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z967 u81 81),(R u34 Z1906 34),(R Z2963 u125 125)⟩,⟨Z333,Z1190,Z2094,Z3328⟩,⟨Z533,Z1398,Z2269,Z3644⟩,⟨Z690,Z1541,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3908⟩⟩,⟨⟨⟨Z184,Z4073,Z184,Z184⟩,(R u82 Z1010 82),(R u55 Z1961 55),(R Z3015 u114 114)⟩,⟨Z385,Z1224,(R u98 Z2148 98),Z3458⟩,⟨Z561,Z1437,(R (R Z2328 u111 111) u125 125),Z3756⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2680,Z3931⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4118,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1087 18),Z2016,(R (R Z3093 u59 59) u64 64)⟩,⟨(R u65 Z437 65),Z1273,(R u123 Z2199 123),Z3546⟩,⟨Z619,(R (R Z1496 u95 95) u125 125),Z2359,Z3823⟩,⟨Z785,Z1782,(R u63 (R u55 Z2811 55) 63),Z3957⟩⟩,⟨⟨⟨Z288,Z4154,Z288,Z288⟩,Z1135,Z2052,Z3222⟩,⟨Z495,(R u82 Z1329 82),Z2242,Z3596⟩,⟨Z651,Z1515,Z2381,Z3868⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2904,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4054,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z974 18),(R u34 Z1922 34),Z2971⟩,⟨Z340,Z1205,Z2109,Z3341⟩,⟨Z543,Z1403,(R (R Z2297 u47 47) u61 61),Z3703⟩,⟨Z704,Z1547,(R u55 Z2606 55),Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4078,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1046 u17 17) u53 53),(R u55 Z1974 55),(R u127 (R u123 Z3050 123) 127)⟩,⟨Z402,Z1229,(R u98 Z2157 98),Z3465⟩,⟨Z565,Z1442,Z2332,Z3762⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1735 98),(R Z2695 u114 114),Z3938⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4124,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z2029,(R u123 Z3100 123)⟩,⟨(R u65 Z446 65),Z1288,Z2211,Z3574⟩,⟨Z625,Z1500,Z2364,Z3840⟩,⟨Z789,(R Z1794 u97 97),(R u63 (R u55 Z2824 55) 63),Z3965⟩⟩,⟨⟨⟨Z302,(R (R Z4160 u53 53) u117 117),Z302,Z302⟩,(R u55 Z1145 55),Z2056,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1337,Z2254,Z3615⟩,⟨Z656,Z1527,(R (R Z2459 u47 47) u64 64),Z3876⟩,⟨Z926,(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),(R (R Z4029 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4035,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,(R (R Z1875 u33 33) u53 53),(R (R Z2934 u59 59) u61 61)⟩,⟨Z317,Z1167,Z2064,Z3319⟩,⟨Z522,(R (R Z1366 u31 31) u59 59),Z2259,Z3632⟩,⟨Z663,Z1533,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),(R u98 Z1938 98),Z2998⟩,⟨Z345,Z1214,Z2117,Z3424⟩,⟨Z550,Z1420,Z2309,Z3724⟩,⟨(R Z719 u80 80),(R (R Z1629 u31 31) u64 64),(R u123 Z2640 123),Z3922⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4109 u53 53) u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1072 u81 81) u117 117),Z1997,(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u1 Z408 1),Z1248,Z2166,Z3495⟩,⟨(R Z612 u80 80),(R (R Z1471 u31 31) u61 61),Z2343,Z3774⟩,⟨Z778,Z1751,(R (R Z2776 u50 50) u53 53),Z3946⟩⟩,⟨⟨⟨Z249,Z4132,Z249,Z249⟩,(R u82 Z1115 82),Z2042,(R Z3123 u128 128)⟩,⟨Z455,(R u18 Z1305 18),Z2224,Z3582⟩,⟨Z633,Z1506,Z2370,Z3858⟩,⟨Z794,(R u34 Z1810 34),(R u55 Z2862 55),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,Z961,Z1893,(R u123 Z2942 123)⟩,⟨Z330,(R (R Z1180 u95 95) u119 119),Z2080,Z3324⟩,⟨Z530,(R Z1388 u95 95),Z2266,Z3639⟩,⟨Z669,Z1538,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3903⟩⟩,⟨⟨⟨Z139,Z4068,Z139,Z139⟩,(R u82 Z1007 82),(R u98 Z1948 98),Z3007⟩,⟨Z353,Z1218,(R u34 Z2135 34),Z3452⟩,⟨Z557,Z1432,(R Z2324 u111 111),Z3739⟩,⟨(R Z723 u80 80),(R (R Z1653 u80 80) u95 95),(R Z2670 u50 50),Z3928⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4113,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),Z3071⟩,⟨(R u1 Z423 1),Z1262,(R (R Z2193 u47 47) u59 59),Z3506⟩,⟨(R Z616 u80 80),Z1490,Z2356,Z3816⟩,⟨Z782,Z1778,(R (R Z2800 u114 114) u117 117),Z3952⟩⟩,⟨⟨⟨Z277,Z4139,Z277,Z277⟩,Z1129,Z2046,(R (R Z3200 u61 61) u64 64)⟩,⟨Z486,(R u82 Z1323 82),Z2231,Z3591⟩,⟨Z647,Z1510,Z2376,Z3863⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),Z2897,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u34 Z1911 34),Z2965⟩,⟨Z334,Z1196,Z2096,Z3333⟩,⟨Z539,Z1399,Z2270,Z3651⟩,⟨Z694,Z1542,Z2594,Z3909⟩⟩,⟨⟨⟨Z185,(R (R Z4074 u53 53) u117 117),Z185,Z185⟩,(R u82 Z1011 82),Z1965,(R Z3017 u114 114)⟩,⟨Z386,Z1225,(R u98 Z2151 98),Z3460⟩,⟨Z562,Z1438,Z2329,Z3758⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2690,Z3934⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4119 u53 53) u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),Z2020,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u65 Z440 65),Z1280,(R u123 Z2204 123),Z3553⟩,⟨Z620,(R (R Z1497 u95 95) u125 125),Z2361,Z3833⟩,⟨Z786,Z1789,(R u63 (R u55 Z2814 55) 63),Z3959⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4156,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u55 Z1136 55),Z2053,Z3223⟩,⟨Z497,(R u82 Z1331 82),Z2250,Z3602⟩,⟨Z652,Z1516,Z2435,Z3873⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),(R u34 Z1924 34),(R Z2990 u50 50)⟩,⟨Z341,Z1210,(R Z2112 u97 97),Z3385⟩,⟨Z544,Z1404,(R (R Z2299 u47 47) u61 61),Z3716⟩,⟨Z705,Z1551,(R u55 Z2607 55),Z3916⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4103,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,(R u55 Z1977 55),(R u127 (R u123 Z3051 123) 127)⟩,⟨(R Z403 u80 80),Z1234,(R u98 Z2158 98),Z3467⟩,⟨Z584,Z1444,Z2333,Z3763⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1736 98),(R Z2697 u114 114),Z3940⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),Z2031,(R u123 Z3101 123)⟩,⟨(R u65 Z447 65),(R u18 Z1297 18),(R u123 Z2212 123),Z3575⟩,⟨Z627,Z1501,Z2365,Z3841⟩,⟨Z790,(R Z1795 u97 97),(R u63 (R u55 Z2826 55) 63),Z3966⟩⟩,⟨⟨⟨Z305,(R (R Z4161 u53 53) u117 117),Z305,Z305⟩,(R u55 Z1148 55),Z2057,(R (R Z3227 u125 125) u128 128)⟩,⟨Z512,Z1341,Z2255,Z3616⟩,⟨Z657,Z1528,(R (R Z2460 u47 47) u64 64),Z3878⟩,⟨Z935,(R u98 Z1840 98),(R Z2911 u128 128),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
