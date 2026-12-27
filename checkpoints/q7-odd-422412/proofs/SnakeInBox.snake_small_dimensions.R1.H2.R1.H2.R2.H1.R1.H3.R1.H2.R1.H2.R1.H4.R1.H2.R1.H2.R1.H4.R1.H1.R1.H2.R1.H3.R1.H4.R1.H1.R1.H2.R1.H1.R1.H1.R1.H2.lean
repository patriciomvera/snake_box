import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2570490 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704342563) (lf 90119) (lf 90119)) (lf 7046832169) (lf 129206375243915) (lf 134705476960436)) (node (node (lf 25840603750407) (lf 14362001475) (lf 25840603750407) (lf 25840603750407)) (lf 96768768655502) (lf 14832804051) (lf 3408159)) (node (node (lf 118209782145159) (lf 15436054630) (lf 118209782145159) (lf 118209782145159)) (lf 12416639143) (lf 68725987057755) (lf 3277139)) (node (lf 8117288054694580748428) (lf 1441187618913452080) (lf 1080992018976014504) (lf 10200834072))) (node (node (node (lf 4765048839) (lf 128654538260526) (lf 4765048839) (lf 4765048839)) (lf 32438747488267) (lf 14832738507) (lf 8121032761)) (node (node (lf 14027071625) (lf 15704342606) (lf 14027071625) (lf 14027071625)) (lf 11879702697) (lf 122610110882003) (lf 3326251)) (node (lf 119309428007063) (lf 66524816023577) (lf 14967062742) (lf 3490145)) (node (lf 53328528793625) (lf 811075) (lf 68726792478765) (lf 10201530392))) (node (node (node (lf 13490266249) (lf 131953610063926) (lf 13490266249) (lf 13490266249)) (lf 1053937981860438154) (lf 62127843434573) (lf 3195139)) (node (node (lf 10403094675) (lf 14630559834) (lf 10403094675) (lf 10403094675)) (lf 12550840467) (lf 53332287348761) (lf 3359035)) (node (lf 50029859676187) (lf 172627352576026) (lf 1876069) (lf 3309933)) (node (lf 368681) (lf 127008023060679) (lf 62129454063665) (lf 128653330300956))) (node (node (node (lf 11476885643) (lf 12483231802) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 133605361377491) (lf 3293461)) (node (node (lf 17044108140563) (lf 15435874405) (lf 17044108140563) (lf 17044108140563)) (lf 7852236853) (lf 1558296054712647706) (lf 3195205)) (node (lf 837755303000948874) (lf 68723839311917) (lf 127558852821190) (lf 3309943)) (node (lf 127005338443943) (lf 14564335817) (lf 1990771) (lf 1875998)))) (node (node (node (node (lf 1204359) (lf 1015843) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 128656552321162) (lf 991287)) (node (node (lf 11745222791) (lf 15435874371) (lf 11745222791) (lf 11745222791)) (lf 62125695688749) (lf 14564368533) (lf 3522847)) (node (node (lf 1253401) (lf 15704490090) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 68725987057749) (lf 3277145)) (node (lf 8117414157133615890572) (lf 141300197728441) (lf 1630362445917470794) (lf 105563317338136))) (node (node (node (lf 10134610055) (lf 11677958190) (lf 10134610055) (lf 10134610055)) (lf 90068884532266470469812234) (lf 15906513101) (lf 13872496542763149099064)) (node (node (lf 936836692953890952) (lf 1015886) (lf 936836692953890952) (lf 936836692953890952)) (lf 16174686383) (lf 122609976631447) (lf 3440943)) (node (lf 119309428072601) (lf 106115288719529) (lf 1585320401323098144) (lf 3228003)) (node (lf 53330676293661) (lf 11953940565911115726914) (lf 110016824881924623227781164) (lf 95667980976156))) (node (node (node (lf 2885787659) (lf 105565599039546) (lf 2885787659) (lf 2885787659)) (lf 3288703019) (lf 62128917192781) (lf 3326211)) (node (node (lf 14161207443) (lf 131956025983066) (lf 14161207443) (lf 14161207443)) (lf 16308986039) (lf 66526963769417) (lf 3522875)) (node (lf 32437673615371) (lf 12685107355) (lf 958565) (lf 3408241)) (node (lf 1417385) (lf 117661167575174) (lf 1657386792259289136) (lf 10469998620))) (node (node (node (lf 1207006483456303114) (lf 117660629778496) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 15906349229) (lf 981902380739747986) (lf 3277079)) (node (node (lf 30238650327059) (lf 16107044965) (lf 30238650327059) (lf 30238650327059)) (lf 1482901) (lf 121510733439131) (lf 3342661)) (node (lf 981886983751221386) (lf 106115557187757) (lf 127008761233574) (lf 3449251)) (node (lf 100617059360903) (lf 14564270217) (lf 1666395641519816786) (lf 16241279006)))) (node (node (node (node (lf 1006706695) (lf 11677491246) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 6241755211) (lf 843863)) (node (node (lf 14027071631) (lf 983107) (lf 14027071631) (lf 14027071631)) (lf 62126769446957) (lf 9003002018649834406036) (lf 3260709)) (node (node (lf 84628054252200188107210772) (lf 16241328242) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023607) (lf 68725987057693) (lf 3473755)) (node (lf 1288047087694594062) (lf 869298094524989600) (lf 130307900334251) (lf 119856968712216))) (node (node (node (lf 13355901063) (lf 12214452278) (lf 13355901063) (lf 13355901063)) (lf 102815948431499) (lf 15906480269) (lf 1711436585126035516)) (node (node (lf 936845490254872712) (lf 15369683030) (lf 936845490254872712) (lf 936845490254872712)) (lf 12953460905) (lf 999917878962176150) (lf 3178801)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 1859683) (lf 3309929)) (node (lf 12953329821) (lf 1745101) (lf 132507057627309) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 119859250413626) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 131955422757064) (lf 3514795)) (node (node (lf 10182981059645284720658) (lf 827488) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133053122248850) (lf 119311441764505) (lf 3375425)) (node (lf 85232590957988797898440714) (lf 35738222026797) (lf 2007269) (lf 3539313)) (node (lf 1876141) (lf 7047028807) (lf 141303419347121) (lf 12482723870))) (node (node (node (lf 95118293049483) (lf 15369502784) (lf 95118293049483) (lf 95118293049483)) (lf 26941189349391) (lf 5973385299) (lf 3522841)) (node (node (lf 47832447049751) (lf 983141) (lf 47832447049751) (lf 47832447049751)) (lf 16443187381) (lf 8191345281055680184474) (lf 3162443)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 66528037642281) (lf 3391869)) (node (lf 819750800968704134) (lf 50033081294923) (lf 68727597867123) (lf 12214255651)))) (node (node (node (node (lf 2617368583) (lf 11677728814) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 5436448781) (lf 8121131113)) (node (node (lf 11879587981) (lf 786510) (lf 11879587981) (lf 11879587981)) (lf 106114751783085) (lf 48934106488855) (lf 3211559)) (node (lf 101715094462613) (lf 66524816023605) (lf 121510666338460) (lf 3375457)) (node (lf 18144022470681) (lf 1153027619828400288) (lf 129207784521898) (lf 126454038577176))) (node (node (node (lf 1188989886728839174) (lf 12214640694) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 129205167055019) (lf 1504246261309030414) (lf 17248952513)) (node (node (lf 5570224147) (lf 133055269191766) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497320616) (lf 1777753) (lf 3473717)) (node (lf 1269787) (lf 1531963) (lf 133606435250403) (lf 3457387)) (node (lf 352291) (lf 1630279) (lf 1080994217999302828) (lf 10469769244))) (node (node (node (lf 13624254603) (lf 126456320278586) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 102158438002440724053245970) (lf 3244301)) (node (node (lf 117108525703317) (lf 16107044960) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 1794139) (lf 3506497)) (node (lf 120407060603019) (lf 68723570860077) (lf 128108608643271) (lf 3309941)) (node (lf 25841275035655) (lf 14027399367) (lf 1153054011597586608) (lf 14362001438))) (node (node (node (lf 112711552966797) (lf 133053792796736) (lf 112711552966797) (lf 112711552966797)) (lf 1360112928808026126) (lf 5973385237) (lf 3391773)) (node (node (lf 100615582834823) (lf 128658296356966) (lf 100615582834823) (lf 100615582834823)) (lf 3825655847) (lf 999919527894007962) (lf 3457359)) (node (lf 121508719763613) (lf 864795044384964764) (lf 132506789404841) (lf 3539325)) (node (lf 3288670247) (lf 99739700883462732043010058) (lf 68727597867061) (lf 14362001443))))) (node (node (node (node (node (lf 286727) (lf 16107044899) (lf 286727) (lf 286727)) (lf 7046897705) (lf 129207314768011) (lf 991347)) (node (node (lf 43432789794823) (lf 14630469699) (lf 43432789794823) (lf 43432789794823)) (lf 96218677297294) (lf 14295916693) (lf 3440927)) (node (node (lf 819738705199775878) (lf 131957099724906) (lf 819738705199775878) (lf 819738705199775878)) (lf 12416639127) (lf 53332555816989) (lf 3293523)) (node (lf 8117414157133615939732) (lf 1441187618913452064) (lf 1925227) (lf 95667712540696))) (node (node (node (lf 9597689991) (lf 131953073193006) (lf 9597689991) (lf 9597689991)) (lf 58827831894059) (lf 15906480331) (lf 8120901689)) (node (node (lf 14027202697) (lf 16107044942) (lf 14027202697) (lf 14027202697)) (lf 132503030849705) (lf 122610110881991) (lf 3391789)) (node (lf 101715094446217) (lf 94300641405253634983526424) (lf 53332555800657) (lf 3514795)) (node (lf 53330676293663) (lf 630857) (lf 68727060930637) (lf 10201563160))) (node (node (node (lf 900812294652502150) (lf 133053121708086) (lf 900812294652502150) (lf 900812294652502150)) (lf 1053944578930204810) (lf 53331750412361) (lf 3227907)) (node (node (lf 1220755) (lf 15369715802) (lf 1220755) (lf 1220755)) (lf 16308986037) (lf 66526426882073) (lf 3391803)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 827491) (lf 3342701)) (node (lf 434217) (lf 118210990497927) (lf 1657386792527921232) (lf 131951865233436))) (node (node (node (lf 13624369291) (lf 12483264570) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 120410953375891) (lf 3326229)) (node (node (lf 17044108140551) (lf 15436914790) (lf 17044108140551) (lf 17044108140551)) (lf 11363716799950966136852) (lf 1558296054712582170) (lf 3227973)) (node (lf 981870491076804746) (lf 68723839311901) (lf 127558852821158) (lf 3342711)) (node (lf 100616656707719) (lf 15638077641) (lf 7852679267) (lf 15435874334)))) (node (node (node (node (lf 1204363) (lf 100067235512366) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 128657491845258) (lf 942183)) (node (node (lf 95667109314694) (lf 15704342595) (lf 95667109314694) (lf 95667109314694)) (lf 35737416622121) (lf 16443482325) (lf 3178789)) (node (node (lf 48932092846103) (lf 133057014022256) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558581) (lf 53332555767837) (lf 3293529)) (node (lf 18144022454287) (lf 141300197728433) (lf 1630362445917470762) (lf 10201096216))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 14027432077) (lf 1711436585663037532)) (node (node (lf 936845489046913160) (lf 119861129461846) (lf 936845489046913160) (lf 936845489046913160)) (lf 12953460909) (lf 118211661586583) (lf 3457327)) (node (lf 119309428007049) (lf 106115288719513) (lf 1585320401323032608) (lf 3309923)) (node (lf 53330676293657) (lf 1679561) (lf 132507057873101) (lf 100066027552796))) (node (node (node (lf 1812062219) (lf 12482797626) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 62128917192777) (lf 3350935)) (node (node (lf 1269907) (lf 133055537627226) (lf 1269907) (lf 1269907)) (lf 16308953235) (lf 53332287234073) (lf 3277117)) (node (lf 50029859659787) (lf 103366643761306) (lf 1876195) (lf 3457393)) (node (lf 1482921) (lf 126457260597382) (lf 141303419347177) (lf 286750))) (node (node (node (lf 1207006484530044938) (lf 119859653066816) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 15906218125) (lf 1089988771796639890) (lf 3293463)) (node (node (lf 47830836371475) (lf 16108003440) (lf 47830836371475) (lf 47830836371475)) (lf 2007221) (lf 121510733373595) (lf 3162439)) (node (lf 1286173) (lf 106115557187741) (lf 1908841) (lf 3187075)) (node (lf 127005875364007) (lf 15638012041) (lf 16309313747) (lf 983070)))) (node (node (node (node (lf 2617319431) (lf 11677581358) (lf 2617319431) (lf 2617319431)) (lf 12416524425) (lf 5167996941) (lf 843831)) (node (node (lf 14027202703) (lf 1015875) (lf 14027202703) (lf 14027202703)) (lf 62126769446953) (lf 1761367) (lf 3309861)) (node (node (lf 84628054252200188107210760) (lf 16241361010) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772715033) (lf 121510733455517) (lf 3490139)) (node (lf 1288047087694561294) (lf 1153027620096901296) (lf 129758144512202) (lf 10201333784))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 8707854109071898132620) (lf 14020088509751603462204)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 972895731106496662) (lf 3211569)) (node (lf 7969822186296669536392) (lf 864792845495992488) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 12953329817) (lf 1876173) (lf 1080994218402152652) (lf 10469621788))) (node (node (node (lf 9597722763) (lf 12483035194) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 1728595) (lf 3547567)) (node (node (lf 10182981059645553156114) (lf 1876064) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133053390684306) (lf 119311441666201) (lf 3408193)) (node (lf 102814874558611) (lf 35738222026781) (lf 1892455) (lf 3359091)) (node (lf 1876149) (lf 4899528713) (lf 141303419314353) (lf 12885426206))) (node (node (node (lf 112710479093899) (lf 126456722931776) (lf 112710479093899) (lf 112710479093899)) (lf 1360113478899417126) (lf 7852433491) (lf 3244315)) (node (node (lf 84023517546404981246148614) (lf 1876088) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685058197) (lf 999920078253867162) (lf 3342667)) (node (lf 85837127663781805736230924) (lf 106115557073053) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 1035923583082487942) (lf 58829174317131) (lf 68727329415253) (lf 12482723875)))) (node (node (node (node (lf 4764852231) (lf 11677769774) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 7315628109) (lf 8121131097)) (node (node (lf 14027071629) (lf 827470) (lf 14027071629) (lf 14027071629)) (lf 11879702701) (lf 5973401623) (lf 3326247)) (node (lf 119307280507029) (lf 66524279119897) (lf 121510666272924) (lf 3408225)) (node (lf 35736342749213) (lf 581699) (lf 1941613) (lf 128653061865496))) (node (node (node (lf 10268778631) (lf 15369420854) (lf 10268778631) (lf 10268778631)) (lf 129204361715851) (lf 1504245711217672206) (lf 17248944320)) (node (node (lf 5570256915) (lf 14362280022) (lf 5570256915) (lf 5570256915)) (lf 12550856885) (lf 53332287348821) (lf 3359031)) (node (lf 17044376608787) (lf 33539064422427) (lf 128658297356515) (lf 3506539)) (node (lf 811043) (lf 47834058006599) (lf 1974385) (lf 10469810204))) (node (node (node (lf 10403045515) (lf 128655343566906) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 120410953392339) (lf 3293453)) (node (node (lf 954862087250813074) (lf 16241279072) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639445) (lf 51133398278219) (lf 3522881)) (node (lf 120409073885339) (lf 68723570860061) (lf 128108608643239) (lf 3342709)) (node (lf 88859811120682653817520134) (lf 14564270279) (lf 1085497268139327664) (lf 14630469662))) (node (node (node (lf 1171471) (lf 12885884992) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 6241820693) (lf 3490077)) (node (node (lf 118207768879239) (lf 131956831289446) (lf 118207768879239) (lf 118207768879239)) (lf 3825655831) (lf 1810525) (lf 3490127)) (node (lf 103914386137229) (lf 1581121) (lf 132506789159081) (lf 3383707)) (node (lf 3825541159) (lf 99740291233316286277107722) (lf 112434528969722038816768052) (lf 14630469667))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 128657491853515) (lf 991335)) (node (node (lf 43433863667727) (lf 786499) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 14832836821) (lf 3473695)) (node (node (lf 963853893275631750) (lf 133056611369066) (lf 963853893275631750) (lf 963853893275631750)) (lf 12282290327) (lf 68725718605909) (lf 3342675)) (node (lf 8117414157133615939724) (lf 1441187618913386528) (lf 59930564976683) (lf 100065759117336))) (node (node (node (lf 11208302727) (lf 133052584837166) (lf 11208302727) (lf 11208302727)) (lf 58827026554891) (lf 13758980237) (lf 66528306077785)) (node (node (lf 14027202721) (lf 16241279054) (lf 14027202721) (lf 14027202721)) (lf 12953460911) (lf 119311441649815) (lf 3359023)) (node (lf 119307280490633) (lf 106115288719541) (lf 53332287299617) (lf 3539297)) (node (lf 35736342732825) (lf 696393) (lf 110016382146554406048989228) (lf 10469228572))) (node (node (node (lf 1138699) (lf 12214796342) (lf 1138699) (lf 1138699)) (lf 1053944579064422538) (lf 62127843434569) (lf 3260675)) (node (node (lf 10403111059) (lf 126458467762266) (lf 10403111059) (lf 10403111059)) (lf 16308936851) (lf 66526963769429) (lf 3473723)) (node (lf 32437673615379) (lf 172627285327898) (lf 860261) (lf 3285391)) (node (lf 434221) (lf 127007083520135) (lf 1657386792527921200) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 133605092909203) (lf 3162391)) (node (node (lf 30238650343447) (lf 15704342629) (lf 30238650343447) (lf 30238650343447)) (lf 1515701) (lf 1558295504352788506) (lf 3260741)) (node (lf 981886983818403986) (lf 95509714816837451367415836) (lf 1044962122311188646) (lf 3375481)) (node (lf 127005875314855) (lf 14027399305) (lf 7852679251) (lf 15704342558)))) (node (node (node (node (lf 9799024774) (lf 102266258800686) (lf 9799024774) (lf 9799024774)) (lf 12416589993) (lf 1679437) (lf 942167)) (node (node (lf 10805698697) (lf 16107044931) (lf 10805698697) (lf 10805698697)) (lf 62125695688745) (lf 14832803989) (lf 3195173)) (node (node (lf 48932092846101) (lf 16107110512) (lf 48932092846101) (lf 48932092846101)) (lf 31339772813337) (lf 68725987057741) (lf 3359067)) (node (lf 17044242358287) (lf 141300197695665) (lf 1630362445917274154) (lf 10201186328))) (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 96218878664843) (lf 15906611405) (lf 1711436585663037500)) (node (node (lf 936845490254889100) (lf 14362083414) (lf 936845490254889100) (lf 936845490254889100)) (lf 132504104607917) (lf 122609976533143) (lf 3506479)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 1585320401054597152) (lf 3342691)) (node (lf 10805813401) (lf 1745097) (lf 132507057873069) (lf 102265050841116))) (node (node (node (lf 2885804043) (lf 12482887738) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 16174948557) (lf 3449251)) (node (node (lf 14161240211) (lf 14630715482) (lf 14161240211) (lf 14161240211)) (lf 16308986003) (lf 66526963769369) (lf 3326269)) (node (lf 50031738740763) (lf 1548349) (lf 1908965) (lf 3482023)) (node (lf 1876137) (lf 1646665) (lf 132507057856721) (lf 11677319198))) (node (node (node (lf 10537246859) (lf 12885688384) (lf 10537246859) (lf 10537246859)) (lf 8707709976289488486540) (lf 1089990970819895442) (lf 3375385)) (node (node (lf 30238650327047) (lf 16241279077) (lf 30238650327047) (lf 30238650327047)) (lf 12685090997) (lf 122610245001371) (lf 3211591)) (node (lf 85837127537679366701088780) (lf 103916399665309) (lf 66528037642343) (lf 3219847)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 134156727894226) (lf 1015838)))) (node (node (node (node (lf 4764803079) (lf 117659421818926) (lf 4764803079) (lf 4764803079)) (lf 15637881001) (lf 6241787981) (lf 712759)) (node (node (lf 11879424137) (lf 14362001486) (lf 11879424137) (lf 11879424137)) (lf 11216124826914795126824) (lf 5973401683) (lf 3326245)) (node (node (lf 84628054252200188107194376) (lf 1015928) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136281) (lf 121510733389981) (lf 3539291)) (node (lf 1288046537603203086) (lf 1153027620096901280) (lf 129758144512170) (lf 10201374744))) (node (node (node (lf 7305658333200028598407) (lf 119858981978166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204227498123) (lf 1504246261309063238) (lf 2105567)) (node (node (lf 1812111379) (lf 128657222615126) (lf 1812111379) (lf 1812111379)) (lf 16174686377) (lf 999917878962077846) (lf 3244337)) (node (lf 7969822190145161576584) (lf 833265998702641304) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 105563922071704) (lf 1876181) (lf 1080994218402152620) (lf 117658213859356))) (node (node (node (lf 10403029131) (lf 12483076154) (lf 10403029131) (lf 10403029131)) (lf 7315234829) (lf 63228026200147) (lf 3383707)) (node (node (lf 86321931657363) (lf 15435874400) (lf 86321931657363) (lf 86321931657363)) (lf 133053390700690) (lf 119311374647496) (lf 3440961)) (node (lf 120407060603027) (lf 68723839311931) (lf 7047274567) (lf 3391859)) (node (lf 125356406571176) (lf 5973352521) (lf 132506789224625) (lf 548894))) (node (node (node (lf 11611119757) (lf 128655746220096) (lf 11611119757) (lf 11611119757)) (lf 1360113478899417102) (lf 5704933397) (lf 3293467)) (node (node (lf 100615582834835) (lf 1015909) (lf 100615582834835) (lf 100615582834835)) (lf 16443220149) (lf 999920078253801626) (lf 3359055)) (node (lf 121506840682651) (lf 864795044787683500) (lf 108807751456828358694338600) (lf 3473789)) (node (lf 1035927981128999046) (lf 58829979639883) (lf 68727329415221) (lf 12885426211)))) (node (node (node (node (lf 2617434119) (lf 15369355310) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 7315496973) (lf 8121131065)) (node (node (lf 14027202701) (lf 1876046) (lf 14027202701) (lf 14027202701)) (lf 132503030849709) (lf 5839151127) (lf 3162411)) (node (lf 101715094462601) (lf 35737953443865) (lf 121510263619740) (lf 3440993)) (node (lf 53328528793629) (lf 614467) (lf 68727060930667) (lf 131951596797976))) (node (node (node (lf 11342651529) (lf 126456051843126) (lf 11342651529) (lf 11342651529)) (lf 129205167022219) (lf 1712209) (lf 3162371)) (node (node (lf 10109185061857406386195) (lf 14362312790) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 12282405011) (lf 53332287348809) (lf 3424567)) (node (lf 17044376608779) (lf 1414163272302936090) (lf 133056343867619) (lf 3539307)) (node (lf 368675) (lf 56630687948871) (lf 62129722695761) (lf 15369207836))) (node (node (node (lf 11476787339) (lf 131953878499386) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 133605092925651) (lf 3424531)) (node (node (lf 954862087519248530) (lf 983136) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 51133398212635) (lf 3547567)) (node (lf 120409073868947) (lf 35738221977629) (lf 128108608413863) (lf 3252619)) (node (lf 100617059377319) (lf 15638012103) (lf 1153054011597390000) (lf 786462))) (node (node (node (lf 25840603750411) (lf 12885917760) (lf 25840603750411) (lf 25840603750411)) (lf 96768768688294) (lf 7852433429) (lf 3522845)) (node (node (lf 118209782161559) (lf 133056342933606) (lf 118209782161559) (lf 118209782161559)) (lf 3691307031) (lf 53332555817045) (lf 3539279)) (node (lf 121508719730837) (lf 35738222010417) (lf 1080992019110461640) (lf 85772107743256)) (node (lf 3825606697) (lf 129207314784459) (lf 112434676557187076642734132) (lf 786467))))) (node (node (node (node (node (lf 1138823) (lf 983075) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 119860459298954) (lf 991319)) (node (node (lf 11745222795) (lf 1876035) (lf 11745222795) (lf 11745222795)) (lf 35737416622125) (lf 16443449557) (lf 3490079)) (node (node (lf 963870385950048390) (lf 15704457322) (lf 963870385950048390) (lf 963870385950048390)) (lf 101167352037526) (lf 68725718605853) (lf 3211609)) (node (lf 8117414155484147122316) (lf 1441187618644951072) (lf 58830516477995) (lf 102264782405656))) (node (node (node (lf 13355786375) (lf 11677925422) (lf 13355786375) (lf 13355786375)) (lf 90067113590792198824411146) (lf 14832771277) (lf 66527500640313)) (node (node (lf 792721504878035080) (lf 983118) (lf 792721504878035080) (lf 792721504878035080)) (lf 132504104607919) (lf 122609976631495) (lf 3408175)) (node (lf 119309428007061) (lf 101717107974297) (lf 1585320401323098192) (lf 3162467)) (node (lf 53328528777241) (lf 696397) (lf 110016824868412175078228012) (lf 10469269532))) (node (node (node (lf 1006739467) (lf 12214829110) (lf 1006739467) (lf 1006739467)) (lf 1417261) (lf 62128917192783) (lf 3293443)) (node (node (lf 1237139) (lf 128657491050586) (lf 1237139) (lf 1237139)) (lf 12550856851) (lf 53332287332377) (lf 3506491)) (node (lf 50029859659795) (lf 12685107371) (lf 893029) (lf 3375473)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 1657386792527724592) (lf 10469965852))) (node (node (node (lf 7453250302387237781643) (lf 12885540928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 133605361344659) (lf 3211543)) (node (node (lf 47830836387863) (lf 15705350250) (lf 47830836387863) (lf 47830836387863)) (lf 1548469) (lf 121510733439179) (lf 3293509)) (node (lf 981886983818403978) (lf 106115557187765) (lf 127558852591782) (lf 3424633)) (node (lf 127004935774343) (lf 15638143177) (lf 7718330451) (lf 16107044894)))) (node (node (node (node (lf 1105927) (lf 105564793733166) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 5436448843) (lf 942135)) (node (node (lf 14026924169) (lf 16241279043) (lf 14026924169) (lf 14026924169)) (lf 62126769446959) (lf 16443416725) (lf 3227941)) (node (node (lf 84626873552489231146975240) (lf 16107143280) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953558553) (lf 53332555702301) (lf 3391835)) (node (lf 1288047087694594070) (lf 141300197695649) (lf 1630361895557480490) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 14832738445) (lf 1711436585662906428)) (node (node (lf 936845490254889096) (lf 14362124374) (lf 936845490254889096) (lf 936845490254889096)) (lf 16174686381) (lf 999917878962176198) (lf 3522863)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 12986944727638820388896) (lf 3211625)) (node (lf 106113677893785) (lf 1876169) (lf 130307900154029) (lf 105563585773596))) (node (node (node (lf 2885902347) (lf 117660227125306) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 16174948553) (lf 3482023)) (node (node (lf 1728659) (lf 14630748250) (lf 1728659) (lf 1728659)) (lf 102266796671122) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 50031738707987) (lf 35738222026805) (lf 1941733) (lf 3506545)) (node (lf 1482925) (lf 5973286983) (lf 132507057856689) (lf 12214255646))) (node (node (node (lf 11610988683) (lf 12885729344) (lf 11610988683) (lf 11610988683)) (lf 1433647) (lf 1744981) (lf 3424537)) (node (node (lf 47830836371463) (lf 16242221170) (lf 47830836371463) (lf 47830836371463)) (lf 12416622741) (lf 999920078253867210) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 66528037642313) (lf 3375485)) (node (lf 127005875298439) (lf 1663051) (lf 2007157) (lf 11677319203)))) (node (node (node (node (lf 1543626759) (lf 119858445107246) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 7315529805) (lf 13798705061769037660214)) (node (node (lf 14026907785) (lf 14630469710) (lf 14026907785) (lf 14026907785)) (lf 11216124835161333661736) (lf 5973401671) (lf 3162407)) (node (lf 84122774184073) (lf 35737953542169) (lf 121510666338508) (lf 3318163)) (node (lf 1318945) (lf 1153027620096835744) (lf 129758144315562) (lf 15369175064))) (node (node (node (lf 22541666164743) (lf 12214599734) (lf 22541666164743) (lf 22541666164743)) (lf 102816082649227) (lf 1504246261309063182) (lf 2097374)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 16174817457) (lf 999917328870719638) (lf 3326257)) (node (lf 7969822190145161560200) (lf 864792845361676440) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 319523) (lf 125358554317000) (lf 1067481769849749676) (lf 119857237147676))) (node (node (node (lf 11476770955) (lf 15369453626) (lf 11476770955) (lf 11476770955)) (lf 90673421238059478307651596) (lf 63228026183699) (lf 3178761)) (node (node (lf 99516339658901) (lf 15704342624) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 119311240331416) (lf 3473729)) (node (lf 102814874558603) (lf 68723570860085) (lf 6912794663) (lf 3277173)) (node (lf 1368103) (lf 7047159881) (lf 1153054011597586640) (lf 639006))) (node (node (node (lf 13758603405) (lf 131954281152576) (lf 13758603405) (lf 13758603405)) (lf 1360113478899384334) (lf 7852466261) (lf 3375389)) (node (node (lf 118207768879251) (lf 1876092) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 990912328639266970) (lf 3408207)) (node (lf 103914386186389) (lf 851282596235411612) (lf 132506789404873) (lf 3506557)) (node (lf 1384489) (lf 50033081278475) (lf 68727597867093) (lf 639011)))) (node (node (node (node (lf 4764917767) (lf 126455514972206) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 14027432139) (lf 8121032793)) (node (node (lf 11879587977) (lf 15435874382) (lf 11879587977) (lf 11879587977)) (lf 106114751783081) (lf 5839052823) (lf 3244331)) (node (lf 119307280507017) (lf 66524816023593) (lf 14967070935) (lf 3473761)) (node (lf 35736342749209) (lf 680003) (lf 68726792478797) (lf 133051108442136))) (node (node (node (lf 13490135177) (lf 128655075131446) (lf 13490135177) (lf 13490135177)) (lf 837765199746654346) (lf 53331750412365) (lf 3187075)) (node (node (lf 10134659219) (lf 14630518874) (lf 10134659219) (lf 10134659219)) (lf 16308953269) (lf 66526963769431) (lf 3211577)) (node (lf 32437673631771) (lf 172627352576042) (lf 133056612303075) (lf 3244397)) (node (lf 434211) (lf 98531217821732469624815622) (lf 62129722695729) (lf 126454307012636))) (node (node (node (lf 13624270987) (lf 133053390143546) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 133605361361107) (lf 3178773)) (node (node (lf 1237015) (lf 1015904) (lf 1237015) (lf 1237015)) (lf 4094074901) (lf 1558296054712647754) (lf 3178821)) (node (lf 120409073868939) (lf 68723839311925) (lf 127008828350631) (lf 3277175)) (node (lf 96218610196615) (lf 13490512009) (lf 1153054011328954544) (lf 827422))) (node (node (node (lf 43432789794827) (lf 639043) (lf 43432789794827) (lf 43432789794827)) (lf 96768768688270) (lf 14564368595) (lf 3359007)) (node (node (lf 118209782145171) (lf 15436021862) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501730326) (lf 53332555817037) (lf 3162451)) (node (lf 6936696433977169445004) (lf 35738221944865) (lf 1049465172316979368) (lf 10200793112)) (node (lf 3288670217) (lf 120410282221707) (lf 134706483601589) (lf 1876003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d248bc5470b4d 0xf841db4919888e 0x24763bd867e9237 0x24860c7891f8da2) (w 0x1b42491c4cd0f31 0x13343ce49258ef6 0x63a493c90d11b2 0x21840d18929829a)) (q (w 0x1b6a495c8cd0fd6 0x248c46a46db8ca6 0x194436c492391fe 0x1d9a496c687070e) (w 0x53442947678ed2 0x24c61f084d6925f 0xeda499c5390ac1 0x1dec352493589a6))) (q (q (w 0x24e60d1852c926f 0x64c49dc91d0e31 0x1b063bd86c0927b 0x1602492c9250d49) (w 0x107c48d493f8416 0x250e3bd87469283 0x1a224a2c433076d 0x1d7439f46898ca6)) (q (w 0x169e1d485a70dc6 0x4e44a3c21b0695 0x19fc352819104ea 0x24dc3a349498caa) (w 0x253614783869297 0x253e355874d0d09 0x22ca4a8c0fb0969 0x22ea4a9c6050c0e)))) (q (q (q (w 0x25564a988ff0c22 0x68c4abc14d0321 0x209c303881492b3 0x181c30a884492b7) (w 0x22ec304883292bb 0x182441e495f92ba 0x184c47f49618c0a 0x13d24b0c961108a)) (q (w 0x88c13a496380b6 0x14b431385c892cb 0x1b4438c8747070e 0x259e166800c8c4f) (w 0x181446585391189 0x121c2f649698c06 0x25ae31a845d0962 0x18024b6c3550701))) (q (q (w 0xd5c31642f185e2 0x15c42e2496f8bf2 0x940214971851a 0xf641f084b492e7) (w 0x232414e85d892eb 0x165a4bbc59b0b3a 0x3940c9497980be 0xb94167497b8342)) (q (w 0x25fe36086d092fb 0xd541c18981867e 0x7ac2b149838346 0xe1448f8192930b) (w 0x262619781d4930f 0x262e3b887730e35 0x1c824c6c6550edd 0x264636c898f8e46))))) (q (q (q (q (w 0xe6237cc74d0df1 0x1c8c37d49938566 0x10e44cac6ad0df7 0x193632686bc932f) (w 0x14aa35ec98d0cfd 0x1dcc369498d9276 0x56400649998ee2 0x1dec386499b82aa)) (q (w 0x1b1a4cfc719133b 0x1dcc36149a18ca2 0x1c4a4d2c6811347 0x266c42849a19342) (w 0x54c0ab800c934f 0x1dba4d3c9a71353 0x192c37449ab933a 0x1f924d6c6950752))) (q (q (w 0xcc44c449af8446 0x24d626889349313 0x12ba4d8c1eb04f9 0x193c35549b388c2) (w 0x26d636b82770d57 0x1a9632a86a504ed 0x5960b3800b02c9 0x59e368877b0d75)) (q (w 0x1aee45e86071229 0x20c233fc9430cfd 0x26e645389b78c12 0x20b24ddc0c5020d) (w 0x1aba4dec8690c2a 0x8b413f46af8ca6 0x270614c8396937f 0x21a441983111175)))) (q (q (q (w 0x20cc25f88449387 0x1dcc3b849c5906e 0x27263288686938f 0x71c35f876d0d19) (w 0x22b430388dc9397 0x273e14c81d4939b 0x1a1c13b86510d59 0x274645881d48d0f)) (q (w 0x7524e9c6df0751 0x181c43049d591ee 0x181c3f549d7909e 0x1faa4edc7d913b3) (w 0x277e3e789dd8c12 0x192e0e3864b0d29 0xb6e1d482db0dd2 0xe1234ac29f139d))) (q (q (w 0x8e413e49cf9322 0x21ec301887893c3 0x20b4304887a93c7 0x279e30488dc93cb) (w 0x1c8429589e9906e 0x32c00646518ca2 0x27b6153839293d7 0xe124f7c5390b29)) (q (w 0x7ac14049b5936a 0x1bd24f9c2a713e3 0x27de38c89f58ef6 0x1dcc38749f98872) (w 0x27f637c868493f7 0xab41cb49ff8872 0x12340be80dc9403 0x27fc0c942f385e6)))))) (q (q (q (q (q (w 0x280e173869493ff 0x281647986071161 0xa0a503c1eb0acd 0xd4c3e44a0983d6) (w 0xd8c4144a0b86aa 0xd8c4844a0d8f52 0x24b40c94a0f8f82 0x23c44e583229423)) (q (w 0x284e17480dc9397 0x28563dc8141117d 0x285e2a585510bd9 0x286613b894f0325) (w 0x15fa50dc20b0bbd 0x28762ee85d907c6 0x287e1f083e70bbd 0x209a510c64f0e95))) (q (q (w 0x22fa511c815097e 0x28963dc88df0a0e 0x289e12d82690b2d 0x28a62a784290b71) (w 0xd0a515c77b0e69 0x28be1ad8a2d8446 0x28c60e481cf0669 0x28ce02b805d014d)) (q (w 0xe0a3a9c77b0ea5 0x8541f64a359332 0x28e61768376946f 0xd022dbc54f0b6d) (w 0x18f251dc38312fe 0x143458a3d8ed6 0x87c1128a3f838e 0x1d563b987549483)))) (q (q (q (w 0xe12521c22304f1 0x12492c275124a 0x162a31ec63f0c7a 0x1d2231fc6550e6a) (w 0x9641214735938e 0x29163b986a68e93 0x120428e4a478d86 0xc3c18887a09493)) (q (w 0x29364bf83429497 0x293e4308223104d 0x29464058311101d 0x1b22529c34d128d) (w 0x152c29e46538ca6 0x1b26360876e8a7b 0x295603080630b31 0x18b410d859b0b29))) (q (q (w 0x17402f859894af 0x1bd64a186f494b3 0x193e3a5864f0dad 0x1ce24a1c15d09e5) (w 0x29763628a5b8e9a 0x98413f4a5f8b1e 0x88c2c64a6184b6 0x163452e834294c7)) (q (w 0x29963b9873694bb 0x1cda4a5c94b04e9 0x1dac37f4737948a 0x1dac37846ff8dbe) (w 0xea41fc86df0de3 0x29162ef887687f3 0x21ea533c59d0c61 0x118427c4315862a))))) (q (q (q (q (w 0x29ae2ce85c694d3 0x12da536c35b0f5d 0xeda537c02f0066 0x25d42588a71890a) (w 0x8442bf4a73884e 0xcda53ac5d70bba 0x12041db4a778392 0x1b0c3b986f694f3)) (q (w 0x29ee4a585c68d87 0x29f61cc82ed072d 0x195632a876f0c61 0xea40028a3d0dbd) (w 0x1c41b9817e8dbf 0xe541068334947b 0xda41a54a7f872e 0x26b64d681c69503))) (q (q (w 0xeda29dc54b0a75 0x14a2020c1cd0082 0xec428d49cf939e 0x1c8c3a745198a32) (w 0x1d3e23084b08a37 0x17b24a8c93512a1 0x117c2798a838916 0x12dc1ed84b0950b)) (q (w 0x109c21780aa950f 0x2a2e152827e9513 0x11f420e82551359 0x18bc3188319063e) (w 0x1dbc1c1816f02e2 0x14a233bc6d10cee 0x2a3e0c78a8d9276 0x2a4627c842109e5)))) (q (q (q (w 0x14f2549c0e7031d 0x1dcc340453d8abe 0xfc41fb86de952b 0xd8c0a0867687ef) (w 0x14e42f64a978336 0x2a6e4d283429533 0x13cc27780630811 0x2a7e1b18382953b)) (q (w 0x195626f86550e19 0x124625584a50921 0x2a8631c82b30bb1 0x111c21b89f70a4d) (w 0x2a962ce85889547 0x2a9e01383df0085 0x6bc1ca42138426 0x1c3e54a870e9553))) (q (q (w 0x2a560a684e31252 0x2aae1fa814109c5 0x13e41a580650811 0x2ab631a815b1522) (w 0x1ce43a6c74d0e21 0xfd42c784df0e73 0x3411681d4955f 0xeda558c1ed03c2)) (q (w 0x2ace50f85d90b62 0x64455ac93b0a59 0x2ae609f818e956f 0x2c405680230085) (w 0x2af628084e29577 0x138455fc99f0a51 0x146e28d87209583 0x15c62b882930b89))))))) (q (q (q (q (q (q (w 0x2b0e2f682eb0c01 0x14e41e483ad08d2 0x7542d68580958b 0x2b1a564c5ff158f) (w 0x1392563c20b057e 0x170c0a6874b0e9a 0x20641648447101a 0x2b0c40b84530f9a)) (q (w 0x2b1c1d685771046 0x15a42b5820b03e2 0x166c29c881d0ac2 0x29440cb83828e97) (w 0xdac0c0834d101e 0x20343d482c90696 0x1c3455e814d0282 0x1dbc3b9877b0da6))) (q (q (w 0x20a4280862b0ee2 0x17bc247848b104e 0x1f342f68819076e 0x1d2c56284a70782) (w 0x18c2cd8813102e 0xfbc201840100b2 0x14e440e85990b2a 0x17fc167470d8016)) (q (w 0x14e438685ed047a 0x27dc21a474b8016 0xadc407474d8a5a 0x1d2c309881e8ef7) (w 0x2ad40c7474b9016 0x294622385c28f53 0x207a562c06d00cd 0x158a563c8270c0a)))) (q (q (q (w 0x2b360f28acb8af2 0x8d42ff81d50b72 0x207429c870d0bda 0x110c296470d8762) (w 0x2b462668528959f 0x1c363a5870d158d 0x20a23a5c2b10731 0x1c6c2944ad38a02)) (q (w 0x2b5e12f823e95ab 0x202a56cc3cb0965 0x341658adb8c12 0xc1a386c70d104e) (w 0x2aa256ec1e3065a 0x1ba41d44adf86d6 0x2b8601d812c8dd3 0x7542dc81e71595))) (q (q (w 0x158401985629597 0x17fc56581c91592 0x2b8e1d885390bda 0x1c3640e870d158e) (w 0x6ac1c189990c61 0x10f4295499986aa 0x259a573c71915cb 0xf2c2574ae9847a)) (q (w 0x24ee49d818e95d7 0x2bb639286db153d 0x12c2577c1b30731 0x14a2578c4af0062) (w 0xd6c1a04aed95da 0x170c28d852695e7 0x75456682ce95eb 0x14e412f8ae90b72))))) (q (q (q (q (w 0x158c0f28ada95ef 0x208c2d681d50af2 0x1dc43b986f71232 0x166c40e85010c56) (w 0x2bdc2cc83ef1032 0x12c41dc80c71026 0x2b8c38683b1095e 0x121c2ff85ef103a)) (q (w 0x14e42f68829104e 0xf242b04771958e 0x14e40e48ac915b7 0x7542bc8ada9593) (w 0x205c3b88ac90b72 0x17fc40e8ae30762 0x1dc656385390bda 0x2a14277806313d5))) (q (q (w 0x2b8c2f6848b0ee2 0x1c3440e8ac70a72 0x1dc65788aea8e1b 0xc1a564c2850159) (w 0x111c2e34adb8062 0x2bae29c8ac295c7 0x1c3640e870d158e 0x1f3257bc99f0a55)) (q (w 0x8341834af98346 0x2bf611f859895f7 0x2c257fc1e50ac5 0x1b8c1d44b01832e) (w 0x2c0e30c862a8dc7 0x149c39087230eee 0x209c409844715ea 0x18aa390c8290a02)))) (q (q (q (w 0x187c30d85c30e6a 0xafc1e381f0960b 0x16040ea85610ac6 0x2c2657482ce960f) (w 0x15842b183c703ca 0x2c22585c1cb0a72 0x15a425583c7060e 0x18ec4c48b0b0416)) (q (w 0x1e0c58381cb0c6e 0x1c8451184cd08ca 0xedc21185af0b32 0x14e4386859b103a) (w 0x16be4138823158e 0x1c862b180330791 0x1c642934b078ac2 0x16bc22e895a9613))) (q (q (w 0x24fc2b445af8e1a 0x129c4ad493f8ac2 0x14e449f870d0b5e 0x256a2d7c81d158e) (w 0x1c342d7881708c2 0x101c57e45af9032 0xf240f8856895fb 0xafc1618afd000e)) (q (w 0x14e4583857903aa 0x16ac1db845f08ba 0x1c3440e85af0b5a 0x5343e645af958e) (w 0x2bf638c852a8e1b 0x138a585c14d0689 0x3f426b4b0d829a 0xea2587c4af096e)))))) (q (q (q (q (q (w 0x14c42f646e78dce 0x1bfc1d44b118bde 0x27e64fc852c8dff 0x1c4a3bdc1a30ef5) (w 0x57c27c47138e46 0x164c03284069627 0x121c3b84b158b2a 0xd1c12d823e962f)) (q (w 0x2c6e063800c9633 0x256c28f84b115e2 0xec42438065080e 0x14e42c989ef0bda) (w 0x20745618ac70b5e 0x25ca563cac70a72 0x30c50949738412 0xbc62a882f09427))) (q (q (w 0x15f2300c5510c01 0x15342c0457d8a9a 0x16e62a785b88b03 0x16d22d9c54f0b65) (w 0x15342bf45b58a9e 0x29a628f8a688aff 0xefa2b9c5450ae5 0xe741fd43bf8736)) (q (w 0x8a60dc822887f7 0x17f22bac5450ae9 0x15242fd45fd8a92 0x16a62a385a88bf7) (w 0x11622d2c5470b49 0x6e41134459873e 0x76e0db81da844f 0x14ca29ac1bb0a69)))) (q (q (q (w 0x6ec29b45338376 0x2b7607c8adc8a6f 0x29024e5c8071395 0xe741fb4a418372) (w 0x191e323800487ef 0x12324c6490009 0x190c00246418c82 0x1632280048c87)) (q (w 0x71a05ec65d0179 0x1a340e346458d16 0x1a2e34781c68cbb 0x71a346c691038d) (w 0x1a8c12b41c78d26 0xb8e35c82e284af 0xea2347c6e10751 0x1d7c30b43a98dca))) (q (q (w 0x1a4e3b086168d23 0x19e230bc7630c2d 0x1dcc12b46798ee6 0x19be3b4866e84af) (w 0x19ea05ec7690179 0x1b74338467b8e46 0x19f636e867c8ce3 0x1baa351c76b0e4d)) (q (w 0x1dac33246b98ed6 0x1a5e3b586968ccb 0x190234ec76b0d39 0x1db432e46418eda) (w 0x1a3e3b6868e8cbb 0x190a36ec75d0e51 0x1d7434546438eba 0x1b863ae86e28d17))))) (q (q (q (q (w 0x1a32002c7450009 0x1d141d4468d8e8a 0x196e38b865a8753 0x19aa330c7170cc1) (w 0x1c5c33a466b8e2e 0x1b8e38b87028ceb 0x191a372c7170e15 0x1c5c37346478e2e)) (q (w 0x198e36786628dcf 0x1a8234dc6cf0d35 0x1b3c35b46a18d9e 0x1b3636786cc8d6f) (w 0x14d2324c6cf0c91 0xe8429945358742 0x14de1d085368a67 0x14ca29ac5430a69))) (q (q (w 0x150c29b45338a86 0x14fe2a5853e8a6f 0xb3a367c54f1595 0xf1c23446eb83de) (w 0x1bda381c0cf001a 0x268c1a0470b93f6 0x7242bf85de8e2f 0x1c8e53a85b704ca)) (q (w 0x25f2393c14315e5 0x1b2431647298606 0x1d761a983828e8b 0x16323afc42d0bb9) (w 0x161431947618676 0x27ec4e3834309c6 0x75c18346339346 0x1da62408a828ec7)))) (q (q (q (w 0x10ec3b5c9fd0321 0x177c13285b68edb 0x3ac32447738bae 0x192a075c19301de) (w 0x26ac27140ef86c2 0xd6c28381430c62 0x2b2e1dc893e9507 0xe0a58ec373072d)) (q (w 0x141c5554b1f8642 0x14d4324872c9643 0x2c961e384b69647 0xfda593c9c70c5d) (w 0x1b6c1c14b2988ae 0x2c9e59386809657 0x19562ce83f50ca9 0x1772596c70f09c1))) (q (q (w 0x10ea597c6310b36 0x97c2dc4b318df2 0x12d259ac5991667 0xac0064b3781be) (w 0x2cee37387309673 0x1d062d286e70e81 0xda41cb4b3d84a6 0x16742e14b3f855a)) (q (w 0xfbc09c84f49683 0x2d1622984b09687 0x2d1e1c3864f0b91 0x2d260a0850709c1) (w 0x12da5a5c3b9096d 0xe9422c4b4d805a 0x19243778705077e 0x138c00d804b0176)))))))) (q (q (q (q (q (q (q (w 0x7525a7c91909be 0x1bfc22c4b51903a 0x2d4e1fa84de8dff 0x24645aac01b077d) (w 0x149a5abc447086e 0x1dec3e64b59931e 0x14a421e877b8bba 0xfbc26f4b5b8a4e)) (q (w 0x2b1c29c84530b26 0x2d7e18c81c696bb 0x6c37780bb0c91 0x137c2718b61809e) (w 0x16345518b571232 0x2bd4410856f07ea 0x1fbc408859b0b5e 0x6ac1c14b57888e))) (q (q (w 0x2d96253893e96c7 0x256c40f85390c6e 0x180c4128ac70c0a 0x2d9e413881d1042) (w 0x137c1dc8453095d 0x180c4134b699232 0x2db639f85a496d7 0x2dbe1e085770ac1)) (q (w 0xe5a5b8caf9101d 0xeac58a4b73856e 0x208429c8b6716eb 0x2c1440f859b0b3a) (w 0x136441388290c0a 0x208c2238b6b104a 0x164c2008b1496cf 0x12c429c845d0e06)))) (q (q (q (w 0x167407e8821096a 0x2c1440f880b0b36 0x18d441486050c12 0x1364411844716ce) (w 0x2dac4128a230972 0x1c0e41384cd0f06 0x11625b3c53916dd 0xf8c2ec4b778176)) (q (w 0x2d9c2d74b798bba 0x1164371872a8b5f 0x137c2c480bb0a6a 0x1dbc4ce8a2b157a) (w 0xfd441486e38c56 0x20942cd85af1042 0x7bc2b44b7b903e 0x11940068b7d878e))) (q (q (w 0x164c58a8ac70802 0x203a5bfc53916ce 0x2e0614282b7070e 0x2dde55e8b7709bd) (w 0x2d5621b8b550869 0x10f42928b810bb9 0x1c4436d86f916aa 0x1bb43808b770e2a)) (q (w 0x1b8c2cf868f0752 0x20a41fa88111036 0x202c5bd8b7f1042 0x1824311861b103e) (w 0x12fc26484d90c0a 0x2dac4128a23098a 0x89a292c703104e 0x14d41c1858f06aa))))) (q (q (q (q (w 0x1a7c39586db14b6 0x1b9c38a87110b42 0x103426f86e30dc2 0x341db83f5008a) (w 0x114c22e84651042 0x12c45bf83c70782 0x202c07e8b7b096a 0x1824311861b103e)) (q (w 0x203c4148af90c0a 0x1c0c29286350c72 0x12fc26284cd0f06 0x207425c8a230992) (w 0x136441388111036 0x2d52292cb6b104a 0x137c271891916c2 0x20841fa858d1546))) (q (q (w 0xf341e0856b1266 0x20442cd8b5715ea 0x167e40f84470fde 0x136429c8b7516b9) (w 0xfd45a78aa28d3f 0x28ac2cf869f1042 0x1c6440f89f5133a 0x149c302895b0c0e)) (q (w 0x209c3f78811088e 0x167e2928b6b104a 0x1a7e31c82b70bbd 0x2dfa370c63916e1) (w 0x2ec59145af8b5e 0x137c2c4804b0036 0x28ac21a843709c6 0x149c38c89f5133a)))) (q (q (q (w 0x1c3440646e387ea 0x1c0e41284e30592 0x1b9c386c5f70c55 0x162429a872b1052) (w 0x1c444ce8a5b0ede 0x209c408881b0e06 0x209440f85af1042 0x110c21f859b09b2)) (q (w 0x1fbc408859b0dc6 0x16bc41083f50a4a 0x181440f86091016 0x167c411895b104e) (w 0x1b8e26c8b6b104a 0x1bb422c83a516a9 0x2ec00286410e02 0x138c26f804b0036))) (q (q (w 0x27d44ce8435086e 0x2d6a00dc5270e32 0x2d421d2c5290dc2 0x17742bc82af057e) (w 0x251c40646ed8bae 0x18bc1aa858f069a 0x2b0c40788290a62 0x28ac4e386ed0c72)) (q (w 0x11cc1d287190e36 0x2ec22986ff08de 0x207427184df0272 0x20841fa88111036) (w 0x1364412880b0b5e 0xe96370877a8177 0x14a438c899d0175 0x10f4221843f074a)))))) (q (q (q (q (q (w 0x20841fa86e30036 0x181c40f880b0b5e 0x208c302860912b6 0x1fbc40885250b3e) (w 0x2dac41284d9104e 0x2ee29c85928037 0x12d21d2c1e50acd 0x794183452581fa)) (q (w 0x6e569801a8b3f 0x2b1a2d7c31f038d 0x164a371c46116ce 0x752376c5ab07fa) (w 0x1094054470386e2 0x1fbe0808b248ef7 0x13bc279806313d6 0x207c405882508c2))) (q (q (w 0x209c30286090c06 0x205c4ad851f09f6 0x192c399481b8036 0x18bc4c58528928f) (w 0x2834556880c95a7 0x271c317834d06aa 0x1b8440785290e36 0x118428f86370c72)) (q (w 0x264429446e38dc6 0x2cac3924a0d8706 0x203c2948aad86aa 0x203431b86390dc2) (w 0x147c371861d0592 0x18244058605103e 0x2b1a370c603104a 0x1b8e40e8aeb075a)))) (q (q (q (w 0x20842ce8b030b85 0x1c6c51089c70dc6 0x208c22385270e3e 0x181440f881b0dc2) (w 0x209c301882508c2 0x20a400d881712b6 0x209407e874e8dc3 0x1e0c30486031016)) (q (w 0x12e451184cd0a3e 0x209c00d88170dc2 0x57c20184f48037 0x1b8e01e82188dc3) (w 0x15a23c1c3ef086d 0x158a406c1ef078a 0x2c5240dc56907ba 0x207629c80bb0842))) (q (q (w 0x63a40fc3c70969 0x55c1a54821931a 0x1582413c23d1047 0xd02414c56b0772) (w 0x288e279895b8272 0x2b1e203800b08d1 0xd2a283c507152d 0x170a54bc3690466)) (q (w 0x102427a45a38b46 0x2a74235800b019a 0x2be6596818e88d7 0x20623adc64b0eb5) (w 0x144c1db401b8036 0xadc1cc48198a2a 0x16642168b329607 0x2cec2ba4b238b26))))) (q (q (q (q (w 0x2cb64c586309657 0x2cce288835b0a56 0x7c259dc2b70bb9 0x2d3e2b185610066) (w 0x2d5618382e505a5 0x149a5abc101103d 0x246a5adc5090976 0xe5248dc485084e)) (q (w 0xd541c14b5d8362 0x2dae0aa84f296c3 0xb425b8c3550709 0x15825bac34b0196) (w 0xf409a4b778ad6 0x115622a8b2896f7 0x138a594c355139d 0xabc2ee4b7f933e))) (q (q (w 0x18ba5c1c43d1703 0x167457a4a35946a 0x26745b44af5888e 0x2e1638c8b6993ea) (w 0x13ba5c3c0e5031d 0x12da5c4c42d0846 0x7bc1834b8b81be 0x263c39d4b8d81f2)) (q (w 0x2e4621383b6971f 0xd2a5c9c4471681 0x29a5cac233144e 0xda41c94b9780ea) (w 0x2e6e0c684e09733 0x14dc5cec6a30c89 0xa5432e86b28a6f 0x2e062d68b808d67)))) (q (q (q (w 0x18ba5cfc81909e9 0xa4c3254ba18be2 0x1d642fd4ba38522 0x108453847598dce) (w 0x2e9e3448928974b 0x1d622fdc75b0bf5 0x12c2170c2e108ee 0x18aa3adc46501fe)) (q (w 0x13e2170c63105c2 0x13525d4c46702ba 0x13525d5c3ab0762 0xb9c1674bad87ce) (w 0x29e62108a78975f 0x14b25d8c21b0b1d 0x2ed62e18bb38a36 0x11b25b5c46716d5))) (q (q (w 0x146c2e44bb788fe 0x2eee4d083429773 0x2a5200dc01b1025 0x1bec39d481381ca) (w 0x2efe1428392977b 0xe5a5e0cb2d0a51 0x50c2704bc38556 0x2f1e29c893e978b)) (q (w 0x2f2601780c90019 0x20aa5e5c4611085 0x211a5e6c34d0696 0x14045944bcf8a02) (w 0x106423c82da9653 0x5c40b781fd049e 0xb6e0d187ce849f 0x2f361c28b711799))))))) (q (q (q (q (q (q (w 0x1abc5e6821b04e9 0x13d441a4bcd8db6 0x2bb25e8c4fb0a02 0xc844224aed8a22) (w 0x12e41dc89f897a7 0x16625eac4b1096e 0x197c0684bd78a72 0x18d45e8465f8c7a)) (q (w 0x2f66042883097a3 0x14a44228623070d 0x2f3449b87250da2 0xb6c418808504ea) (w 0x8dc405821b0f9e 0xd341a5806517a2 0x20ac1b187ab02ae 0x15cc3144bdb86aa))) (q (q (w 0x1c7430287670ae7 0x1b9c26685f70a52 0x6b4221843f0f0a 0x20bc21e80ad1062) (w 0x20d238ec8451072 0x21421b8a6907ea 0x257c30188311086 0x1c74295871913ea)) (q (w 0x71c3258733108a 0xa14147837d0516 0x8dc4058bd117b6 0x20fc02e806500ae) (w 0x20ac0ab88270696 0xd7c1b083550f56 0x20e43f8834d06c6 0x2d7a38ec7cf05b6)))) (q (q (q (w 0x2dc00f88450c8e 0x21421c81910326 0x20e43f8882f050e 0x1cce0fe87cf05b6) (w 0x2112413c2510c61 0x20e43f886b30632 0x20fa359c73303fa 0x21c13f823b14ce)) (q (w 0x1ccc40588270d66 0x1c644fa8689008a 0xa141c1871b138e 0x14ac39286db070a) (w 0x20c4359c2db0e3a 0xd0c36086768e67 0x16dc2ed4677827e 0x6b44b983ab07d6))) (q (q (w 0x2ac41586770f56 0x8dc116823b015a 0xa04422821b00ae 0x210404382a904fe) (w 0x20bc41884470886 0xb6c3e788390fe2 0x25ce399843d0e3a 0x2d7e26683211419)) (q (w 0x1b9c26285f715a5 0x8c40ea82d7038e 0xf43d586771056 0xa2c05680ab035a) (w 0x15c4928285050e 0x20bc41d821b00ba 0x2d7c3c288390fe2 0x19de3e782db0e3a))))) (q (q (q (q (w 0xc6405b801d147d 0xe0c13c81910326 0xa1c36d86af0d12 0x18ba5edc9250516) (w 0x131437381c70bf2 0x2f6c39287790a52 0x2f6e49282870516 0x2f7618c85f91469)) (q (w 0x9dc05b81d90c91 0x1b4448e89370322 0x2141458385130e 0xb9c2f582d083b3) (w 0x166406f834b0962 0x87441f89871056 0x7640e3821f0492 0x131437386e917ba))) (q (q (w 0x19dc31a84b9138a 0x2144228bdb087a 0x202c3998443087e 0x11438e8bd112e6) (w 0x1fc441c87cf05b6 0x17dc31741d9905e 0xe0c18c81c70dce 0x1c9438d86db138e)) (q (w 0x273c29482870516 0x110c21f884503b2 0xb6c41c87f1105e 0x25cc40587330e3a) (w 0x26b20ecc83117a2 0x14a418c821f898a 0xb4636887190706 0x7c3238bdd038d)))) (q (q (q (w 0x6440c9843b0276 0x1eac168891d13ea 0x10f43c280ad035a 0x1fc441786b316be) (w 0x1c7402282db1072 0x21402c805f07de 0xa1c14287cf1062 0x2f2a33bc8450516)) (q (w 0x100c54e895f0c06 0x13ec280883507fe 0x19de31a88450cee 0x21142628509139d) (w 0x7c05b86490dd2 0x1bf448e843b0322 0xe145e689870da2 0x20bc41880850cee))) (q (q (w 0x1f3c16d88390fe2 0x19de1f7871d008a 0x1434418843f0d65 0x1ace22186b2938b) (w 0xeec3a64bcb9062 0x116c2218833097a 0x100c54e8831076e 0x13ec280883507fe)) (q (w 0x271433b83cd1796 0xfbc16d86351076 0x271615488408cef 0x27125e5c28514d6) (w 0x20c441f8bcb088e 0x19402f827f0806 0xdbc1b681d4938b 0x5343d5882b0696)))))) (q (q (q (q (q (w 0x271441a8abd0282 0x1b4436b899d1442 0xa0c1428205070a 0x19433b880b04fe) (w 0x20ec0ec83ef00be 0x76638e82db0f9e 0x14043d581591069 0xa2c16846778a22)) (q (w 0x1b444228385050e 0x2143598191123a 0x25cc4058831087e 0x76409c86770e66) (w 0x20e43f8882f0e3a 0x19220ecc7cf05b6 0xe0a168c1450292 0x1ace18c867786be))) (q (q (w 0xd7c1c182dd0c5d 0xa1c14586448e3b 0xd545268b708e67 0x51c0a5864692e7) (w 0xd3c18b8382938b 0xa1c14581c69797 0x2f4641d81d4979b 0x17725bbc53116ed)) (q (w 0x11fc2f64bdb8552 0x2c0ec4487890e 0x2f76044828083b3 0x149a5efc2a904fd) (w 0x121a5bfc14d16fe 0x17541404be18a72 0xa7413f4be38ab6 0xa043a4828297cb)))) (q (q (q (w 0x2fa60cb839697cf 0x14a25f5c1e10ac5 0x267c26f4bed89f6 0x108c2034bef8a52) (w 0x10da5f8c5990b2a 0x68441b4bf393ee 0xcc41cc4bf58f9e 0xcbc1ca4bf78562)) (q (w 0x2c761558b1c97f3 0x2a9a5fdc3710729 0x2ff605480ad041e 0x2ffe1b9837117a1) (w 0x3060c280c10311 0x2c410b83eb1575 0x300e22388309803 0x2cd605d85391669))) (q (q (w 0x9f2312c6250c55 0xd9c5e84c0583c2 0x32c1a54c0786d2 0x302e38c85289813) (w 0x2f42606c143145d 0x642607c32f0662 0x1b245334c118282 0x9da364c35b145e)) (q (w 0x2f2425a4c1383ae 0xa7450e4bc9895e 0x88c4a54c158392 0x1214279494b94d6) (w 0x29341c24c17876e 0x98417383789833 0x306e5db84b486f3 0x13e427a84811721))))) (q (q (q (q (w 0x30760e482429723 0x307e2f682eb059d 0xf2a610c5a10c59 0x12dc2588c2387b6) (w 0x118417585ec984b 0x30a61258a3e984f 0x305a615cc27059d 0x7ac1834c179522)) (q (w 0x30be12f85d8985b 0x15842b4820b03e1 0x30ce31c85de9863 0xcfa61ac38d014d) (w 0x2b5c2c94a47948e 0x1cdc2c64ad78b32 0x30de1f385668e6f 0x14ba61cc3c1076d))) (q (q (w 0x2e62297ca6b0a36 0x19640354c3b855a 0xb46114c3d8c86 0x16e2611c4b70962) (w 0x291c13c4c3f84d2 0x91602e82449883 0x310e015802d0ad1 0x12dc25883c1182d)) (q (w 0x31161e084b4982f 0x12c2623c5dd10b9 0xc42b44c4989ae 0x3136329833e9897) (w 0x752627c597118d 0x108c2cc4c5184da 0x184447d4c538b2a 0x184c4164c55916e)))) (q (q (q (w 0x184c44f4c5790e6 0x184c46a4c599062 0x184c47d4c5b906e 0x111c5da4c5d9082) (w 0x111c5f9852c976b 0x317e04287d897e7 0x318630886131065 0x318445986151079)) (q (w 0x318e0d087d898c3 0x21343eb813f0f65 0x1f9c09f87c298cb 0x14442944c6790ba) (w 0x31ae0728a1098d3 0x30c2636c5ad0b29 0x31be20380070792 0x10da638c05b0155))) (q (q (w 0x30fc1a54c73888e 0x1f4a61fcc530b2a 0x21e263ac867010a 0x23bc0ea4c77854a) (w 0x9f412d824298f3 0x31f642b81d498f7 0x75263fc70b086d 0xfd45514c818fc2)) (q (w 0x9f402d8b389547 0x6cc1cb4b3984fe 0xd2c6048b389907 0x754643c22b190b) (w 0x12042364c898fc2 0x21c40ea44e989d2 0x177c21485b69917 0xc041994c8d8bb2))))))))) (q (q (q (q (q (q (q (q (w 0xf22647c20705ca 0x14e42b44c919036 0x325629c85629927 0x325e106820704f9) (w 0x2f9a64cc3b90ad1 0x9ea64dc283045e 0x1f2264ec20d040e 0x1df264fc5010a06)) (q (w 0x1e42650c7c7099a 0x1eb2651c8cd099a 0x14d2652c8530a06 0x10d2653c64b0e5a) (w 0xfd421b443587ea 0x13e454884089953 0xee459887109957 0x11b46244b3189be))) (q (q (w 0x233a624c3ab0762 0x32b664f87b70a22 0x9fa657c05f14d1 0x32ce11b8cb1810e) (w 0x289265ac23917e1 0x16743f24a25995a 0x12c45788102996f 0x310c0f682809973)) (q (w 0x77e0ef8bdc9977 0x10a41f185cd08a1 0xa401782808b9b 0xc1c65fcb1b197b) (w 0x7240e78c889983 0x31b2644c26904ca 0x56427a4cc3845e 0x164a663c403198b)))) (q (q (q (w 0x9f2664c59500ca 0x14aa665c25f04ca 0xa145f44ccd888e 0xa0402e824297d3) (w 0x81c0e48c97199f 0xad46404c97841a 0xfc0974cd1855e 0x58266ac1b319a7)) (q (w 0xfd42714cd780c6 0x336e22783b699b3 0x160266ec15b09e5 0x338610a8cdf87ce) (w 0xe02671c6c1067d 0xd0a1c0c2231302 0x24dc36082750096 0x88c2c549818446))) (q (q (w 0x339e28087da99cb 0x33a61f383db1265 0x784167800b15ad 0x32042bc856303ca) (w 0x166459a825f15d2 0x1e92675c5390176 0x2a0c1358269030e 0x33b63f6859b0b72)) (q (w 0x277a60bc51f182d 0x8541834cef8596 0x341e389da99e3 0x11a2677c06519de) (w 0x32234c3c90012 0x32679c3c708ca 0x2b1c2338cf58806 0xeb41e083c51586))))) (q (q (q (q (w 0x14e46778c530fc2 0x31c60b83c8878b 0x1602563c0090196 0x1b3c58381c918da) (w 0x17fc563800d078e 0x1654201845f0bda 0x33bc62983c5076e 0x2d3a563c5390fc2)) (q (w 0x33b43e88c890592 0x16546408c6d0b02 0x1f8462983b70ed2 0x7944ef4ced8a72) (w 0x7242dc85790ac6 0x17b42ff848f19da 0x1c03183c908ba 0xedc56387db080e))) (q (q (w 0x33bc2ca8c53078a 0xf1629c87e107de 0x11742f685ff19d5 0x2d3a563c5390762) (w 0x33ae0e58581057e 0x844676c2170155 0x320416781e50ac6 0xedc2d5842919d6)) (q (w 0x8f402b83c9158e 0x1c0058a590476 0x166405d825f0fc2 0x2b0a675c539078a) (w 0x1f841e38cf3158e 0x2b0a563c3c50a72 0x8fa234c53908d2 0x1b3c2e782c30502)))) (q (q (q (w 0x166405d825f166a 0x11a429c83b11886 0x2b1c58383c90aba 0xf1429c87e119d6) (w 0x17b42ff86ce88d3 0x2aa2e7c3b108be 0x10c421485810422 0x9c2e783b70dda)) (q (w 0x1f8458383c91886 0xf142cc80bb04be 0x2b1a2e7c4690a72 0x11a42e78a6900c2) (w 0xf1629c83c50b32 0xf161e283c113b5 0x11a62d58577076d 0x30c42e7c2bf1901))) (q (q (w 0x82c003823b046a 0xf1449985390ad2 0x340f6823e8d9f 0xbac2f680cf0586) (w 0xf1429c8569039e 0x1bac0064ac78d9e 0x241658c308dd7 0x8cc375c5690dd6)) (q (w 0x1b3c5638c81045e 0x24cc29c85690416 0x322416746cf878a 0x2aa563c1cf03d6) (w 0x14e41e286eb14b2 0x30c462180aa8dd7 0xfac56386eb0592 0x15a4105858107c6)))))) (q (q (q (q (q (w 0x9940e783c51266 0x165462985b904d6 0x61a375c5390d9e 0x7b4006805900c6) (w 0x1f6c54187a518de 0x17b43e8845d08be 0xafc16182e705d2 0x11a464087690bfe)) (q (w 0x1fb4375857718da 0x24cc2b4820b0fc2 0x16641f78c53078a 0x14e436785950b36) (w 0x31b41628c808dd7 0xf1449985690416 0x1b3e37585390d9e 0x33c56183ad178d))) (q (q (w 0x1bac29c83c50fc2 0x18c0b443c58d9e 0x1bae1f185808d9f 0x130e25f84c30f25) (w 0x130c3d084c111b9 0x22b4266878e8987 0x31be1948398958f 0x2b1c45d4c89853e)) (q (w 0xfd448444c38986 0x12bc1ee8770958f 0x33be152839299d7 0xb4a679c05d04f9) (w 0xe6267bc307018e 0xdc46404cf9854a 0x33cc1404cfb86e6 0x33f61e287e899e7)))) (q (q (q (w 0x18143018cff8fc6 0x84410582809a03 0x2e1e0cc8b869a07 0x152c29d81e103a9) (w 0x13ec2798a249a0b 0xe6c1dd8b2a9a0f 0x257441943bb8a8a 0x300e60188409657)) (q (w 0x342615582b117a1 0x1c5a685c0d7026d 0x14e44b04d0d86b6 0x3446223852c9a1f) (w 0x13a2689c08517e5 0x147c4d944e9819a 0x303e1958c0e9367 0x18da59fc639167d))) (q (q (w 0x18e44f64d158c72 0x11a62a7846893db 0x1bfa561ca171585 0x15243ac46ff873e) (w 0x33c61058cf08eb3 0x2aca1ddc3bd0775 0x74460a43bd83a2 0x2d7e0d58b5e9567)) (q (w 0x305646f819d0f91 0x5825a6c0291699 0x28d268bc0070012 0x14e43904d1986c6) (w 0x263c29447219266 0x33cc12f82429a37 0xc941c94d1d84fa 0x348619281d49a3f))))) (q (q (q (q (w 0x107c2034d238652 0xecc2a78b149a4b 0x2d42694c54b1a4f 0x17625a8c329064a) (w 0x12d2695c54d0a9e 0x77450e4d2d8796 0x271c5334d2f83d6 0x8b40064d318e36)) (q (w 0x34ce15f82cb1916 0x2ce269ac59d0b15 0x206c2c04d3780c2 0x2240064d398ac6) (w 0x281a69ec2cb1a77 0x8fa69fc56b0772 0x35062ca859300ca 0x2ec0328259047d))) (q (q (w 0x251c2ba4d4393de 0x35160f4800c928f 0x351e2ca8c530b71 0x15a26a4c8f303a9) (w 0xfd42724c919922 0x35361fa858e9a97 0x10a6a7c22f04f9 0xadc1c94d5187d6)) (q (w 0x1ce639c858e9aa7 0x4126aac51f0c6d 0x152c69141058062 0x355e2a581d49a47) (w 0x2e626acc2bb03a9 0x1a343654d5b8532 0xd2c03181628d97 0x8e46424d5d9812)))) (q (q (q (w 0x358623085ec9abf 0x19226b1c46115e1 0x56c27a4d6581c6 0x35a60d983949acf) (w 0x29aa6b5c4031625 0x356239aca670e6a 0xa0a6b6c34b06de 0xac46ac4d6f8112)) (q (w 0x6c41cb4d718556 0x35d615883929ae7 0x2f726bbcba30dd1 0xf6c5384d7983d2) (w 0x9fa6bdc4b1096e 0xf1c2b34d7d8536 0xa41834d7f8a76 0x9942ca4d818056))) (q (q (w 0xaa41404d839a8e 0xc1c0f28d589b0b 0x36260f28c909b0f 0x362e3f186050fd5) (w 0x262e294898b1741 0x1fa46c6c6030fd5 0x30126c8c2c91b1f 0x166c3184d93853e)) (q (w 0x365e6c889de9b2b 0x36663e786130fc5 0x1fa46cdc3c50fc9 0x1840328a689b3b) (w 0x1e5e3cb81d49b3f 0x7526d0c49f0325 0x7741834da391ce 0x147c44b4da5865a))))))) (q (q (q (q (q (q (w 0x36a644e81d49b4f 0x255c6d5c13f0f6d 0x1cdc4b24dad8322 0x88c52e47378446) (w 0x22641fa88be94bb 0x36ae0a68daa9b5f 0x75254ac3f51529 0x86c13e4db19a56)) (q (w 0x36d6679800c9b67 0x36de0a1814d0f49 0x20c26dcc1410f59 0x23326ddc83f1952) (w 0x36fe4658dbd8c06 0x7526e0c8d303a9 0x265421b4dc391c6 0x35ec279499584ea))) (q (q (w 0x371628f84611522 0xf761ee83e71365 0xf9e1ec83e11365 0x1da44d9855919d5) (w 0x29a41ee83b7174a 0x118428f84f31522 0x3334042893c99d7 0x3726042843a9b8f)) (q (w 0x22626e5cb1b0961 0x373e3ee8dcd810a 0xe0a6e8c28f0709 0x360a6e9c30f033e) (w 0x16e26eac5950ba2 0x3ec0064dd78862 0x28660428a189bb3 0x60c0bf80770a2d)))) (q (q (q (w 0x1740298c509bb7 0x37762ce8ce498a3 0xae26efc00b059d 0x83e05680a9041e) (w 0x9f26f0c2a5072d 0x31c2584de38602 0x379e31a80cf1bcb 0x29da6f4c6350e9d)) (q (w 0x2eec2714a77839e 0x37b60f58cca9bd7 0x37be1a783190701 0x37c613582650159) (w 0x171c6f9c4471129 0x161c2cc88b49beb 0x37de1f785310436 0x1f626fccdf3116d))) (q (q (w 0x37f64568dfb8346 0x17e429b4dff90d2 0x18c412885378be2 0x142437342518c5e) (w 0x380e1908b629c03 0x18ea077c35f01dd 0x37e42e44e058b76 0x11242d14df98b76)) (q (w 0x168e2a989548893 0x2dc2026c04d0451 0x37cc5354e079bf6 0x1d62704c7471be7) (w 0x1ba216ec50905ba 0x1d62705c50d0a12 0x13413b475988ee 0x31343bc404d84e6))))) (q (q (q (q (w 0x13245674e0d8c5a 0x38062868e00959f 0x3322707c2bf13a1 0xb46484e118b36) (w 0x7ac2e985690502 0x205431d895f130a 0x384e2d188b30a62 0x14c42f18a57067d)) (q (w 0x1b4c4e386d10d82 0x14dc0fb89d08bc7 0xcfc10d821d18da 0x14c43fc88af057e) (w 0x91c11f421d916a 0x106c2ca8cc90b4a 0x874316862f0b36 0x22ec31d895f0b76))) (q (q (w 0x384c13785e31172 0x1b4436986c1138e 0x1b7439f88b50a62 0x87642785a30a66) (w 0x381a29bca4704e5 0xdec4278355043a 0xb2445c421d915a 0x22ec4af85e38c06)) (q (w 0x1aca10ec21d148f 0x169252bc7331bfa 0x22ec128896f0a1a 0xa2c1438733115a) (w 0x22bc1aa8e13051e 0x1cfc351837b0ff2 0x8742d185330dba 0x33da128c6d3138e)))) (q (q (q (w 0xb2c00645a58bc2 0x33cc140802d0dbb 0x22cc29881eb0ad2 0x295c40a4dfd8b46) (w 0x257c30188b91bfa 0x291c42782511176 0x14cc351821d050a 0x8762d187f9115e)) (q (w 0x9462f885f9194d 0x34e413e8cf31839 0x7ac65e8db494af 0x640ed4c1d985a) (w 0x2faa00cc27304ea 0x84452b4e078af2 0x257c4c281eb1a72 0x170c1eb852c94af))) (q (q (w 0x14c452b4e138896 0x8742c185a31166 0xe0430e8e0c94af 0x205414782231176) (w 0x1674427835514ae 0x295e523821d116e 0x14c44c285d31bf9 0x3082706c5a31166)) (q (w 0xc7c626864b0ef2 0xd546f783810c3a 0x260c3ec4c218446 0x308439983191bdf) (w 0x8743fc88af0446 0x14d4351872d115a 0x22e470688150b46 0x295c4af88bb0c06)))))) (q (q (q (q (q (w 0x295e164884e843b 0x257c30188b9043a 0x149a10ec8bd1176 0x308670086258c4a) (w 0x15ac58d8e110b89 0x15a42b183070062 0x384662f88949c1b 0x37f410d80191029)) (q (w 0x7240fb82111a8e 0x22cc29885631a72 0x22e4304895f0c72 0x180c29a872d0d36) (w 0x168c10e88691176 0x205470882769c2b 0x22cc70a81d703d6 0x3832708c95f0b46))) (q (q (w 0x38362b18d39042a 0x1b9c26285f70c51 0x38562e484490896 0x380429385bd0c55) (w 0x38542b7861f0c32 0x271c3b3898f0e8e 0x1a9c35486ad126e 0x22b445788811c22)) (q (w 0x1cac31c88b7117a 0x21a445d86030a6a 0x622dec5a3043a 0x37f442788150446) (w 0x34e40fb82110592 0x18e445985310ac6 0x1a6c45c860912be 0x22ec30185350e5a)))) (q (q (q (w 0x22d42d1821d10d2 0x9cc1118a568d53 0x1aa40eb81eb102a 0x22e44af85a31166) (w 0x1aa645a88bb0c06 0x112c30c8e010c55 0x271c3a38a6b0b8a 0x167435486a7126e)) (q (w 0x22b44578881116a 0x1cac31c88b7117a 0x21a445d86030a6a 0x37e22e2c5a3043a) (w 0x16f449b86210e8e 0x22dc45685c51c22 0x87443488bb0c72 0x9c463988948b7b))) (q (q (w 0x213c1ab833f1bee 0xa34144864b0592 0x14d46fe872d102a 0x22bc4af86031172) (w 0x22f445685a30ff2 0x21a445d8639116e 0x1b042de8285043a 0x132470045c593ea)) (q (w 0xd5c2df862f0c52 0x192c164884f12de 0x2054146828904a2 0x14d46fe872b0e5a) (w 0x22044af86031172 0x22b42d187f9115e 0x22ec31c88b7117a 0x16f4142821d10d2))))) (q (q (q (q (w 0x16fe2e2876f0eca 0xe442ca8cc91631 0x166c2ce81b3116a 0xb6418d862d0f1e) (w 0x1cb440a82890c96 0x187445c85351bfa 0xc240fe895f0c06 0xa142e2876f0b7e)) (q (w 0x22f445b88bb0b7a 0x22bc10e88690c72 0x8762d185310ff2 0xfe218dc4c50dcd) (w 0x14042868509088e 0x30b40168b1a87f3 0x84410a8d0319e6 0x26140f585691a72))) (q (q (w 0x29ac70983f88b47 0x271c510898f14ce 0xe1436986d70db2 0x11dc29443f98b3a) (w 0x16fe036817e8b7b 0x6632286970031 0x22ea2e2c21b0689 0x22e2314c8b90c06)) (q (w 0x22ec4aa86030a72 0x106e20d85a68d53 0x29642d3c23b04fd 0x15a462183c88ecb) (w 0x2dac3da48b39036 0x13ec28085111156 0x37e60f6800c9bef 0x26fa660ccf31981)))) (q (q (q (w 0x28ac70449bf810e 0x87413e821b0b16 0xa647074dfd8b3a 0x1aa445a8dfd053e) (w 0x180c0f585a31172 0x22b42dd895f12aa 0x37f670288bb117a 0xefa704c6491c15)) (q (w 0x10e2708c6490dde 0x22542238b931a7e 0x1cec51586fb0e8e 0x1ec45a859d0b16) (w 0x9f414086a90436 0x8744af81eb0b46 0xa1445e88ad0b76 0x192a69fc9551bfa))) (q (q (w 0x317c6394dfd92de 0x38561f78c5f915a 0x1b7270bc5110f69 0x166c6fa4e199992) (w 0x16ec70681ef1c32 0x324410a8ada9beb 0x2b6e2b18d390ad2 0x9cc10d8e150b31)) (q (w 0x27d444a8adb03ae 0x37d43a887470d5e 0x34fc40a88ad0b76 0x180c45c895512be) (w 0x1d32139c6a91176 0x16e41f7826b1602 0xeac1ec83df166a 0x187c49987210772)))))))) (q (q (q (q (q (q (q (w 0x160458343df8ad6 0x317c1f78b350756 0xf7c528874713ea 0x7bc0f28e190b36) (w 0xa1444a8adb088e 0x22b42dd86a904e6 0x25544af8d3f102a 0x9ce45d86031172)) (q (w 0x112c3738e010e19 0x1dbc3a385c30892 0x17042b78c2087bf 0x22b21efc76f07be) (w 0x22f413988b51be6 0x28ac6ee8a568893 0x15be45e821d0e8e 0x1dbc1ef896f038d))) (q (q (w 0x377439d8a2b131e 0x295c1efc2890b3a 0x16742b789710892 0x180c45c8273116a) (w 0x22ec69f881512be 0x22bc44088ad117a 0xcfa139c21d0ff2 0x21a41aa89ef0436)) (q (w 0x9cc45b88bd0c72 0x158c6fb8df88893 0x17442e586310eca 0x22b431a84490b36) (w 0x22f431c886906aa 0x642224c273116e 0x7a4140456f810a 0x1b044e384488b83)))) (q (q (q (w 0x112629c86d10da6 0x18ba2e0cd810b81 0x7522e8c9cf0c36 0x86c6c4870d98da) (w 0xafc1db833f101a 0x257c4588a2308be 0x13ec36886c112aa 0x1bb431a86031172)) (q (w 0x271c2e885011156 0x291c4278b710da6 0x18e443488bb1bf6 0x22dc35488bd115a) (w 0x2c1a390c8b504e6 0x16541e685cb8b96 0x14a45e6821b1c02 0x1b044c78815067e))) (q (q (w 0xe0c36886d90892 0x220430e85f90c36 0x255445e87f9115e 0x18e443488ad1bf6) (w 0x213c45d86031172 0x22dc45a86a9148e 0x383a224c72104e6 0x25544af8cc31c0e)) (q (w 0x1aa445d86031172 0x346a3b2c273116e 0x28d43bb880d8c46 0x2b3c3a04a238c5e) (w 0x1b644e3898f0c5a 0x172c70c4a478da6 0xc247008b8d079a 0x1acc1c1878f179a))))) (q (q (q (q (w 0x14342848a471c06 0x1d9440a82871446 0x1aa43908449112a 0x1fe44578881116a) (w 0x37ec4aa895f117a 0x22e431c8869115a 0x9cc45b88bb0c06 0x1f6416881908893)) (q (w 0x345f3800f00f6 0x22b46fd87f91102 0x7ac427863910d2 0x9cc45b895f12aa) (w 0x172c1548cf28b97 0x7ac44a8acf1c16 0x25544af88af1102 0x160c31c88691bf6))) (q (q (w 0x22ec30188b91bee 0x22dc45e88ad0c6a 0x88c19f45cb84e6 0x213c2e588150d53) (w 0x1b44360891d0892 0x271c2e886d9131e 0x22ec6fd83850da6 0x22b445e863910d2)) (q (w 0x257c1648273116e 0x172e45d86031172 0x288c30e861b1419 0xc2410d8dee8ba3) (w 0x257c0f58c1d04fa 0x37dc2e5828512aa 0x18e44348dfb0ba2 0x22f445d86031172)))) (q (q (q (w 0x18d413988b7115a 0x2d0c2c74721909e 0x1d963608a2b0686 0x71c7008acf1129) (w 0x1d9436887190d66 0x205414582870446 0x22bc440884f0e42 0x172c224821d0ff2)) (q (w 0x1404455863509f6 0x21a445d8dfb0ba2 0x22dc45e88ad0c72 0x22e44af82c904e6) (w 0x295a10ec8bb0c06 0x180c45c821d06aa 0x22f443488bb12be 0x87613988b70c72))) (q (q (w 0x2db2139c1490c79 0x4fc3da44498d16 0x1c8610d8a8a8b97 0xa023b2c37313a1) (w 0xcbc5544a0d80f6 0x333c6024a2386e2 0x295e1528d72948f 0x35ca3b2c3710ec9)) (q (w 0x3b431e4a8b854e 0x2d0e1ea86de95b7 0x11c23e80b3002e 0x14a4295862f0832) (w 0x5c40b78191031e 0x19ec4e4898f0ede 0x14441a086c70d82 0x208200bc35b027e)))))) (q (q (q (q (q (w 0x27b223ec14d0a02 0x2aaa5b6c2e705ca 0x140c5e24c1d8e1e 0x26864d08b0c978b) (w 0x1772610c05f0019 0x113458a4ae595ca 0x25b417c853698bf 0x14de1aa8ce30da2)) (q (w 0x177450f842d076d 0x338e0d88390943f 0x2b6a139c14504e5 0x14043174adb81d2) (w 0x34fe06782ce9a37 0x287a6f7c1b30721 0x86c4b94a1f890a 0x32ec5048273050a))) (q (q (w 0x22046488c43001e 0x257c0f5884f0ff2 0x13ec61084f692e7 0x4e41688a09001e) (w 0x17ac4c183410436 0x382c4e989730596 0x14244558895159e 0x25542e885010a1a)) (q (w 0x1b4436c86c1131e 0x22bc44081a30706 0x213c1aa88ad0ff2 0x25ce3ec895f1176) (w 0x9e421d822307f5 0xb44378801d003e 0x64c70589d30292 0x22540428acf0322)))) (q (q (q (w 0x1744280850d0a12 0x247449b89f5131e 0x68c1c186d10db2 0x22b43fc88af1102) (w 0x205445d884f06aa 0x1bc63ec88bd12e6 0x22ec37886031171 0x25ce10e86368de3)) (q (w 0x2822610c5391921 0x17ac27b806500be 0x3e458d8c9102b2 0x1ed44aa81eb185a) (w 0x13ec28085111156 0xc2442783550ba2 0x257c45d83210f1e 0x32ee45687d90346))) (q (q (w 0x2b3c6f9ce011799 0x37d6368871916e2 0x22d445b85ad13dd 0x274410d8223051e) (w 0x75c0f2833f04ee 0x64c06f8307057e 0x255448e89370d82 0x174444a80851bea)) (q (w 0x1f640d18cbb102a 0x22b43fc88af1102 0xc2442788bd06aa 0x257c45d86f10632) (w 0x5341a046f18c52 0x32ee36886c1102b 0x1a426fbc3f51619 0x1c1c2674df98752))))) (q (q (q (q (w 0x9942cb47078d1e 0xfe42c64dfb84b2 0x28ac111859d1302 0xd5414783850da2) (w 0x26062268cda87f3 0x37c49b8c13060d 0x304e1c289870da2 0x263c318859b15c9)) (q (w 0x2b9636986d9138e 0x18bc221843f0eb1 0x1d6629585290e3a 0x32fa66dc0750159) (w 0x32fe0f58c2d19e6 0xe1a378c6f110d1 0x7c13945af8b5e 0x2bfa706c1930322))) (q (q (w 0x113c2ef4aff842a 0x2144ab4e0f8aee 0x298e1fa8a629c2b 0xc1a70cc1dd19ed) (w 0x386e0c981d701be 0x107402482551879 0xd0c31880e101c6 0x194c4e38ab902e2)) (q (w 0x1c9438d86890cfa 0x2742024c13f06b6 0xc9419487651786 0x9564af86f1043a) (w 0xe541cc82b10ec9 0x956378821d04aa 0x10763e285f10f91 0x21f442383110705)))) (q (q (q (w 0x181c30689108be3 0x245428088cc8ecb 0xe145298274987b 0x24f649e852c94a7) (w 0x35b2411c2371045 0x19cc0a84e1d82ae 0x21445346738c86 0x64c4a782789c3f)) (q (w 0x9a412f834a929f 0x388e16487649c43 0x21ea712c60b11fd 0x388c4ae4e278c0e) (w 0x17dc023865e9c53 0x28d40b8816f0bf2 0x2a7c369867906c6 0x14a424e893a808f))) (q (q (w 0x126c57c449d9582 0x10e224ec49d092a 0x1c6434489f51b42 0x125c4ff45f78e4a) (w 0x197e2fb852d0936 0x1eca365c6cb06c9 0x8e46b749ff86c6 0x35be28887a495f3)) (q (w 0x18d45cc82591501 0x2a3e0a08a8e9c57 0x1f3a6bec22b1af9 0x2f4c3c24bd997b2) (w 0xc543c44bd39496 0x2140c943159496 0xa02716c0e71497 0x1e7a717c2a103ba))))))) (q (q (q (q (q (q (w 0x38ce3d08e318c06 0xa0271ac60311e5 0x199a71bc1dd15f6 0x75271cc0f30c82) (w 0x2f3271dc2af056a 0xcb46ac4e3d938a 0x2a3e2818a8e9c7f 0x2b8a720ca1711dd)) (q (w 0x38944884ae3851e 0x2b8c28d8ccc9c87 0x20c430788a48a37 0x111c5dc8ccc9c8b) (w 0x391e1fa8abc9773 0x1fb25dcc28f1771 0xd8c4874ce799ce 0x16c0b14e498f86))) (q (q (w 0x26444a64e4b8156 0x10fc36f4e4d999a 0x14ac09d813d01da 0x24744c781910326) (w 0x1b4436c84c50992 0x2a7c2888aed0277 0x22ec4e187b5010a 0x225441988bd0fb2)) (q (w 0x220445787f910d2 0x20407480468dbf 0x1b4448e8191031e 0x1ecc1888141153e) (w 0x219c453887f0fee 0x369c45487d71062 0x2bb409d8a9e808f 0x1fec44187b70622)))) (q (q (q (w 0x1d6209dc8cd1182 0x24744e386d10e32 0xd8c608860f0d02 0x182404288910f8e) (w 0x174209dc0850276 0x1eac42287f986c6 0x10fc10f413b8276 0x14a4143828b06ba)) (q (w 0xe1c2f88acf0a56 0x304448e86d10e32 0x233c42387c90622 0x224c47a8809122a) (w 0x1e9209dc0850276 0x87e3f687eb0ff2 0x289402389e50276 0x27a4023c6df0a3e))) (q (q (w 0x38a40cb8109035a 0x2524368413b8036 0x17c660e8c1086bb 0xd741c346df8a06) (w 0x143c28586e886bb 0x166c2c28c4e8a17 0x2b8c66683ef09ba 0x28844c7819118e6)) (q (w 0x1b6410d891d13ea 0xe1449286d10dae 0x1742287c085051e 0x22f41b186d78a22) (w 0x21a40d687b51176 0x20ce7148197115a 0x22a2457c6891821 0x229c4a4c7b30ff2))))) (q (q (q (q (w 0x270e28f8a251132 0x2d2431785e50eb1 0x27ec4e386d10e32 0xd8c6088681123a) (w 0x237448a88cd0f8e 0x1f123acca251122 0x17441b18ae38c06 0x3076301891295db)) (q (w 0x180c46d4aed95da 0x1d641648aed189f 0x2bb628f8a25010a 0x270c576821f0fb9) (w 0xc1a10fc51f144a 0x18d419682b51436 0x6c0cb821e9387 0x20ce0d6813b1066))) (q (q (w 0x21ec30182c910f1 0x127209dc13b1066 0x50c3d9449d829a 0x79467b4833912e) (w 0x2bb630387c69437 0x4fc5764cf786a6 0xe14368891d0322 0x394630388a69c9f)) (q (w 0x33de67b8e4f010a 0x201c3e380171229 0x181c727c89111e2 0x1bc40cb89d7035a) (w 0x394e4ed89cd0276 0xc1a72ace270de1 0xe1c72bc1d70612 0x141c4314e5984ee)))) (q (q (q (w 0x1c64295844310c2 0x2146528c11123a 0x215442688510f5a 0xd0a283c7f31096) (w 0x1b64363838504e2 0x2cc20c8b4284e3 0x24a4295852908f2 0x27244c7816f02e2)) (q (w 0xd4c28182710cf6 0x226c6d388330f66 0x21403e887f0fee 0xd02040c51f0102) (w 0x20cc3d9816f86a6 0x10fc03542718a3e 0xcf429581710442 0x2f34325865b0a16))) (q (q (w 0xe0c143828b0632 0x2b3c1a9813f070a 0x23043fd88830f6e 0x268c33c88cd1b4e) (w 0x247438c86d10d02 0x5c628f80811b5a 0x36b434089a304e1 0x1f1a110c51f0102)) (q (w 0xc6a138c7ab0c12 0x2c3418dc52907e2 0x13f4373433d959e 0xcf6567833d09fe) (w 0x2f3418c834f0705 0x1eec3d387c7067a 0x3f472c816f0f62 0x5c40a68221008e)))))) (q (q (q (q (q (w 0x27ec35586d10e32 0x1a04342891d1346 0x42428380811b5a 0x124c09d801b032e) (w 0x11e0d68e530a3e 0xd4c040c7170d01 0x22fc3dc8a151c2a 0x6b402388531132)) (q (w 0x147c09d801b032e 0x1b4472c40479ca6 0x5be342891d0d56 0x5c61a0880d0d8d) (w 0x1b041a18d01135d 0x1fac0b883830da2 0x1e946db83530a06 0x1f743e887db035a))) (q (q (w 0x4ec00d8197008e 0x2f5a023ce530a3e 0x18144f188730b8a 0x11c41d48709099e) (w 0x21bc29585290886 0xfc4281814d10ca 0x2aac586887507de 0x6b43d78503178a)) (q (w 0x24744d189fb0e32 0x31d443589570d02 0x21b442487d310ce 0x394c249851f008e) (w 0x4240cb813b0036 0x4ee0d18c12808f 0x18ac31784171679 0x8861578cda82e3)))) (q (q (q (w 0x61220bc2310695 0x8c4006441980ea 0x11e60e481d11ada 0x58a2d7cbcd0b5d) (w 0x29a0b1c0070012 0x2534724467b807a 0x96405347098706 0x2c23d3cd6d00ea)) (q (w 0x1e9c0ea47b1887a 0xaec01d8add1b02 0x1eee72888948f4f 0x4ea20bc36f082d) (w 0x105c006413b810a 0x23cc6a487a7101b 0x22ea3d3c2c70576 0x257c2f1ce230bc6))) (q (q (w 0x26be28887c49067 0x2cf6003800902d1 0x64a5a1c14d1055 0x263c21c89390932) (w 0x1b6421e891d13ea 0x48c1c180b10da2 0x6140c0834d04c2 0x126618480750346)) (q (w 0x24e621980c10d9d 0x2f1628980d90301 0x32609c0d70259 0x140424e4cdb82aa) (w 0x388e52789069b03 0x272a724c2d11c15 0x28440fd8351069e 0x2140d18a19130e))))) (q (q (q (w 0x394e1aa89149ca3 0xc9c27d84991a91 0x4e4729813b139e 0x126c0b789c30322) (w 0x111c4868e5101be 0x42467b865f087a 0x229c04282f70346 0x1af417044998036)) (q (w 0x183424d85230326 0x18b416e83828d7b 0x24744e386d10c62 0x382c5e042dd8d02) (w 0xb740c8814901d6 0x245430681a30d7a 0x110c2ee859b1ca6 0x243432f843d087e))) (w 0x21424c8285051e 0x22444788807114e 0x6c4eb81a30c6a 0x1d7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(11,2535548817783202240651945243303965),(12,411078048925814595148352666896638757109794),(13,1425454),(32,116561924137097),(35,1004408281698148505),(36,58654720843010786032086032583426809881),(38,747805852612901954708832616486),(64,157783945601050),(93,1094504467595583690),(94,15532527819528014561299),(96,8117414157133615882380),(117,2486824402250511817414215886106443074452856863),(119,123617277192009961460531234),(130,963879731866034322),(157,3732416482445651811172275261399071),(177,119857237680263),(178,119859250954395),(179,2629943),(183,710632896440371629556918124558),(184,517249969260297448407461202620828797698114),(227,14905419600110310195234),(236,77680199151151828942987318),(237,10847144912192706764806),(239,96768768680071),(263,594274090083935937877033205900),(265,109413823348873),(270,17248731222),(271,552186244183990416988600393760),(272,8892267487368991449230),(275,10994520702001000833034),(276,10994736881380184383498),(290,1053944579064422543),(295,212523165492200682788326650029407069528578917757329434),(296,2535600817310809674953263623241762),(298,963872585577373782),(299,126034501461787381667807244),(312,12215091228),(313,117570471193471488694116358),(360,123615100291544634567647238),(365,819708462857895969),(368,517249969341432039186687935647780430217282),(369,15643361425051582111764),(376,16443408569),(377,121508719665298),(394,105563317280823),(397,4516380040381677784912933399249190470139002912),(414,4516380077766641104394520402734461919988809759),(430,3813556014708317592197497857761294),(444,105565801291932),(448,32341164021669329658839087),(466,1044962120432017577),(468,14794739153262386675778),(477,297137346941367964621597106216),(478,77380144830934219975164077),(479,12027736550504451858438),(482,133606435250206),(494,1094502817254269129),(495,11419330890557600452357785333550205835935274565666),(499,1094495120404390089),(507,2028466290842674116885172300431366),(508,20771479611373918284407259527203119136),(509,12175328519691929477130),(523,842268248611438731),(524,8117414164280642871450),(525,2515288693821595332952751874785324),(526,1089956879851757596),(538,12322906976431257542726),(548,2271899778577775211286597128749090),(554,2332724719933924086383570313297926),(556,12470512451469814947858),(564,8892398125847945208020),(565,599233709365916789913845137612),(572,56524034354523949147242630),(574,309514329630138465305336471574),(579,133605831155925),(584,73752592532275843088703636),(590,29319845736439718850330655),(609,14362542169),(628,133055739748507),(643,4422025854442364239969465491783711),(645,123314123386407213708361757),(647,4421845097364308652347995860500511),(652,14832844956),(653,279807093454708262015361998880),(658,8191327264457341984921),(663,2535581007247682056356713288040480),(665,194620672491619),(666,194621209362531),(667,37781330205429361757511722),(669,15705358563),(670,133056142303399),(671,16242262243),(695,10551893420373096783898),(696,13577348635934797078569),(697,62481017768964913116192491671568973864),(698,13282196222757367775272),(702,131957033582792),(703,128108541313192),(704,131957033337000),(719,1040432681274646678),(721,1080990919330029743),(722,6863017558368784269427),(723,1058442681200525451),(724,13429788193594314162220),(727,67132504457823135167041254523865940000),(729,131957302051020),(730,131957302050988),(731,130307833036972),(732,131957301805228),(734,12987034802380415344672),(735,6936696433977169445003),(736,828762948562706567),(738,172634801659930),(741,7895909072372517560347),(742,15906709713),(743,1094475326309072926),(744,37783396411922745173442592),(753,14362828983),(760,264946977058585738679398146062),(763,106690913674791253176475662),(765,2434178864865468816020628893401122),(766,13724936103172250435636),(768,16443408564),(779,15053083658781287170102),(786,7708187196958688130282974519984208),(787,1020099166546597742856454406176),(788,16242098262),(793,8458074324795364698291946002014234),(798,14351864145614343323654),(799,1860046026913366058),(800,14499438098204019736582),(801,14647012050793696149510),(802,14315123789751604543522),(803,14942159955973048975366),(804,15089733908562725388294),(805,15089887040847405711394),(806,3449143),(807,3023169),(808,1932144301874741280),(809,3547451),(810,309519165923766794971811274812),(813,3318029),(814,14499591230488700059682),(816,3318037),(817,3350805),(818,3186967),(821,3318039),(823,3449113),(824,3547417),(825,1825580289944514897476308764278790),(826,3318043),(827,11806479192865420779552),(828,3416349),(829,6494015110253986824332),(830,3547421),(831,3023135),(835,1292559484488826894),(836,3547423),(837,14647165183078376472610),(838,14794739135668052885538),(839,14499591248083033849922),(840,14757935753601934344246),(841,14905509706191610757174),(842,1026926829993599151),(843,3186983),(845,3350823),(846,3186987),(847,132506722107585),(848,3350827),(849,3187043),(850,1860013037537509390),(852,1414189110893436975),(853,3481903),(855,3547439),(857,11806479223652350337056),(859,3350833),(860,3187015),(861,1753212),(864,3383611),(865,2744635),(868,309519165923766777377276010522),(869,2515266397298923014271456770277404),(870,3350845),(871,981896331680506002),(875,37783396411907901430693917),(877,3547457),(878,133602944827526),(879,264948488215860256965866528782),(880,8670969634721742938251),(881,8560118009301034123417),(882,3318105),(883,14942313105852063088706),(884,15052993570294320398402),(885,131957033410728),(886,1085496717980950733),(888,117660630597718),(890,3023183),(892,3481935),(893,3514703),(895,282280555275775397087943393298),(897,8412584596255030968477),(899,2434136767347830231678982132613144),(900,96722920708922994317451296),(901,2842959),(902,72846451628441023200706728),(903,2842911),(905,3514715),(907,229252201406490),(910,114859759342597481028821024),(912,106114617294891),(913,633898146528858661924778901704),(915,1414199008578461725),(916,102266997760146),(921,117269494144196338226946082),(922,37783101309053563100954672),(923,32644945066125572801159182),(924,1562807901146923050),(928,2271899778577775247328590166507564),(930,1418702609883955260),(932,1053944579265749130),(933,1153027619828342944),(934,29319698112943136233275424),(935,8966117539351138853014),(937,3383667),(938,3416435),(940,539789009662965168190961999886),(941,8966117537701804040339),(942,11806208973589243494429),(943,9445818454759481909424),(944,109411771653769707727052827),(945,101167351906343),(946,1982551),(947,3449209),(948,133605831188693),(949,1508723469435748366),(950,23879015370781403396653070),(952,8486502191785355919560),(953,9445818461907918127308),(957,7674768884197953224840),(961,1504313881341321230),(971,810742502202212376),(979,3793266213131874463259612398428280),(980,29319698112917294823981078),(984,792721504743784529),(989,1753166),(1015,8523395679382683443335),(1020,37783396411922745173213213),(1030,6899861492624906141830),(1033,227808473021290068920909422617),(1034,1414180314800414751),(1036,1026942225773822109),(1037,127008761258150),(1038,8966180598543021744346),(1039,8523395679932774531207),(1040,29319845686869884500394006),(1041,846779546028187787),(1043,14020088496554242351149),(1044,127008760471623),(1049,1753275),(1111,15975290212992829071374),(1113,1040455773099180175),(1163,13429788191944845393964),(1164,12322934001327489499206),(1165,125359158403281),(1166,3383583),(1167,2629919),(1168,1445673074652561430),(1169,126454038577241),(1170,19647258394225192691040270),(1171,131951596798041),(1172,10551947470165694996502),(1173,86446239720597631254667286),(1174,1292568830941724704),(1175,837722313356206107),(1176,119311240405144),(1177,1094503917638443206),(1178,1026940026482163865),(1179,3383599),(1180,321263112565330333312722423503567870713996),(1181,1589788262728417302),(1182,29319698112917294823948302),(1183,8855477612254001168582),(1184,1026940026280878283),(1185,8191345281055680061587),(1186,584376615431939793531317059724),(1187,2434149150677748454006948261855266),(1188,47152571513936122149871648),(1189,309519165923712734181814820878),(1190,11806425149669892284448),(1191,14206428078128464511811598),(1192,68916963040788673358667911),(1193,15436791929),(1194,1884374),(1195,10551947470165694996494),(1196,86441775180659589822799886),(1197,172633727926331),(1198,1491031),(1199,1753270),(1200,1884342),(1201,8191345281055142830219),(1202,11142315338119512449038),(1203,133603213262982),(1204,1058470721632542810),(1205,9482720952855404650646),(1206,11806479192865622130736),(1207,14020088512500382261301),(1208,13577348635934796931113),(1209,14899920982),(1210,999917328803635350),(1211,5192871328605970353592600214986842),(1212,1062978716085379211),(1213,10551974489564368805902),(1214,102266998014098),(1215,2629947),(1216,132506453704913),(1217,37782510824073876493123615),(1218,1044962122311065775),(1219,19647258394216945615552526),(1220,1026926830329102489),(1221,309521584070576447957808676896),(1222,1292586425543950368),(1223,3514721),(1224,2892097),(1225,9445818439364708212896),(1226,24181431311148993462222862),(1227,1364634672860545038),(1228,309517654397557380915957006361),(1229,120407060603014),(1230,3383643),(1231,2892123),(1232,11621863147635481206815),(1233,3416379),(1234,2580767),(1235,707150362641645626),(1236,102814874558598),(1237,3121499),(1238,2028448957264014187371642338213922),(1239,8928926761944420720733),(1240,1040432131049119914),(1241,1094495120471548102),(1242,19647258394225192422604814),(1243,12214804558),(1244,1491022),(1245,963870386218524806),(1246,117660630564928),(1247,96768768712843),(1248,9445602263833211412640),(1249,72846008816487621385724054),(1250,122407096840658888262115334),(1251,3416445),(1252,3514655),(1253,36269877760486248263516184),(1254,1753184),(1255,29319845722916825407553568),(1256,963869287847886934),(1257,14315123807345938333762),(1258,98967590600828),(1259,14362820666),(1260,712734),(1261,1753118),(1262,450590),(1263,1490974),(1264,1058448728581857446),(1265,16241918016),(1266,12886392896),(1267,786487),(1268,1491040),(1269,10403004550),(1270,1085473625686343855),(1271,1094504467595583658),(1272,1040432131049119886),(1273,8892371081157080899726),(1274,3383631),(1275,2892111),(1276,29319698112943135964528654),(1277,3416411),(1278,2744607),(1279,702630266581557309),(1280,9445818439364976681120),(1281,1026926830597578927),(1282,1876182),(1283,1044962120432017583),(1284,1040432130981970062),(1285,85766269542459),(1286,96768768655375),(1287,1053928081825734717),(1288,19647110820264355939139598),(1289,14228357269),(1290,981870487116439579),(1291,16309330130),(1292,23878056036510077672480790),(1293,73148535320217816925634729),(1294,77380144848955766383968424),(1295,77380144812922020824744112),(1296,3481969),(1297,1153027619626918041),(1298,14631010397),(1299,129206173802669),(1300,131957301846188),(1301,3383659),(1302,11585037196439035699226),(1303,94905289007684416478355482),(1304,101717040799896),(1305,792727553399939208),(1306,37783211921949166198521888),(1307,65289669010057027776749704),(1308,851282596570955932),(1309,2398346977999235317786),(1310,58337054090517623562469515),(1311,2028404384168011861222355525255174),(1312,2170465435547780508135207559380998),(1313,11142315338119445266446),(1314,77379812681440755834552384),(1315,579425760714622238660811366566),(1316,121510196510876),(1317,10551893420373096783894),(1318,1445688469694529562),(1319,837765196256469035),(1320,13577312604388730871887),(1321,6491118845475226862268143154495502),(1322,129207784136843),(1323,1153027620096827549),(1324,129207784038539),(1325,3481963),(1326,32644945066126123295170586),(1327,1418692713071067178),(1328,103915594293390),(1329,109411771653779054783848495),(1330,3416427),(1331,14020088508102268911676),(1332,1094495120404332698),(1333,13577366650333239574576),(1334,7084252354570109820987),(1335,999917328870465671),(1336,1026942225639637192),(1337,68916963067816319242608790),(1338,77380144848955766384230600),(1339,105565532823704),(1340,1026942225236975816),(1341,34156139261147557071765518),(1342,1153027619627073696),(1343,77378373745325516652806296),(1344,869297544030929050),(1345,4612172457219889520669),(1346,8966135555399117086874),(1347,999917328870744214),(1348,995408229403050120),(1349,9445818439364976697501),(1350,1292586425544015904),(1351,29319808829410534100279318),(1352,999919527894032538),(1353,10551929440923711389721),(1354,264946977058585753522872246294),(1355,1058452027854921882),(1356,1099011915513651410),(1357,1292566082363932698),(1358,8634076146574324023500),(1359,11806479192865420607517),(1360,1085497268139204777),(1361,279806791223253364956681854990),(1362,13356005721448725102666),(1363,109412682498185),(1364,9445602263833815261337),(1365,104576031414278396255133725),(1366,13023964301730452537376),(1367,32342381650910976496230442),(1368,69823878608786598065922194),(1369,9445818463007295266989),(1370,1292586425275514912),(1371,29319698112917294823981070),(1372,10551803340134145040406),(1373,62871522110316105037971596),(1374,12765709902292852490266),(1375,1562802403186245664),(1376,29319845736440270149648410),(1377,133605831114962),(1378,7453250304037310546059),(1379,1053910488633172043),(1380,936836692953890865),(1381,8855477612254001168455),(1382,1085494518957400233),(1383,12987052816778052313120),(1384,12987052816778924392473),(1385,37783211944482009621430304),(1386,1873550777474809888),(1387,8670987639222433071242),(1388,69521204589670402100478086),(1389,117570471175457090184601610),(1390,100616656593031),(1391,9445602263284059447449),(1392,6789122479188201341063),(1393,133051376934940),(1394,6511287380916574769486455462395936),(1395,1855597951952060448),(1396,1094503914618052742),(1397,8966176092744169717970),(1398,10469695516),(1399,1153027619828400281),(1400,999917878962176135),(1401,1414199006430732314),(1402,309519165923820841466545766479),(1403,1562802403186180128),(1404,1058448728514674823),(1405,824256049930616982),(1406,1855536378965262368),(1407,1040455771153162409),(1408,936845488912662561),(1409,1153054008711512224),(1410,37783396483989137116569680),(1411,1044962122311319752),(1412,1855536378965327952),(1413,1414180314733166623),(1414,12765561280205473407007),(1415,67103316043442197450244279),(1416,133604756594787),(1417,8191340772507713495179),(1418,1062978719844090060),(1419,74055192953587272416641224),(1420,103915527168138),(1421,10134569094),(1422,1153027619090071709),(1423,11806461178467179560985),(1424,104576695564619044209549341),(1425,1080993118353596618),(1426,8523395679382683172999),(1427,1292601820317450300),(1428,309514329630174497402702397472),(1429,14362787894),(1430,1589839395187032124),(1431,940911810001611834206425153596),(1432,60147454136610015368790030),(1433,37782916796570231252451357),(1434,8966198612941531087050),(1435,999917878962077719),(1436,792729753094414482),(1437,1153054011597390017),(1438,119859250946183),(1439,1085473625619144864),(1440,13577366650333239771216),(1441,6863008500583537827867),(1442,999917878961684563),(1443,34155991687204313848217632),(1444,12765709898993713274909),(1445,999917328870326343),(1446,999917328870269063),(1447,8560329705972183711912),(1448,7121276478999942758446),(1449,12765628834750780817487),(1450,8929061901822569136274),(1451,8523395679932774801543),(1452,1932097572630626384),(1453,12987070831177098764368),(1454,1153027620096901277),(1455,4464548965583463874585),(1456,11806479192865622130720),(1457,11806353092076122865689),(1458,594281042735798510523736809672),(1459,8966203116541158547657),(1460,68625898512183373512982781257176440906),(1461,8966117539901095518355),(1462,132504104640687),(1463,1085494518957662409),(1464,11806479192865622065184),(1465,1153054008711544992),(1466,8929070911221921120426),(1467,127006881423459),(1468,1153054011597332656),(1469,7969822195093433688214),(1470,1040455773166428295),(1471,240188176272918691969226989599),(1472,1153054011530281133),(1473,1153054011597103185),(1474,58656688543796504466204228305073856586),(1475,10551785325185745502233),(1476,1067475172176052429),(1477,999917328870719511),(1478,1040432681274515591),(1479,2974049),(1480,68916963058805820916039834),(1481,111225787599529900205940815),(1482,1058456975657246874),(1483,6494033124652764741768),(1484,9445602263284059603117),(1485,104575478007447634317598735),(1486,13097638680886774136866),(1487,68916963058801972490772634),(1488,14020088512500852293692),(1489,123616834470152191827386402),(1490,1026942225639629000),(1491,15975290227836303171606),(1492,8966117539350199099539),(1493,14564376781),(1494,128107669012692),(1495,103916332564626),(1496,1630397080533745738),(1497,1661881594719895584),(1498,34156139369260888915304480),(1499,1089990971155439762),(1500,279805884528888647386187292704),(1501,1562782060006162458),(1502,2974031),(1503,1153027620096901169),(1505,1153027620096811168),(1506,66196547657538609962229900),(1507,73451099037217024275710150),(1508,8191327264457341853834),(1509,11806208973589042167833),(1510,122105197422654854925770786),(1511,819708464737247286),(1512,819754099772031030),(1513,100065759207481),(1514,4503227309701703537517790568382478),(1515,1094503917571096746),(1516,100059182391311),(1517,1153054011597389999),(1518,96768768655495),(1519,132502896590990),(1520,1094503917571219669),(1521,72846377854976078946623630),(1522,1085463729074946190),(1523,8633913992245169733770),(1524,1153027620095795233),(1525,1044962122311000233),(1526,1585388571379564576),(1527,29319845736440270149992480),(1528,1058470171877130378),(1529,34155733468823776722681870),(1530,100059182276633),(1531,1153027618821636249),(1532,9445602263833613959321),(1533,9445602261634590703773),(1534,7674741838960152133772),(1535,7121294492848293650486),(1536,8597119583838906024076),(1537,1080963972637270070),(1538,1040428282691272873),(1539,7121294495598012334134),(1540,103366643761299),(1541,1855536378965327904),(1542,94905289007702009469853725),(1543,869296444452053046),(1544,10551947455322220896270),(1545,55617266144289887205113992),(1546,85770228736031),(1547,69823878784448976383066262),(1548,19647258443765338347929626),(1549,599230082440861471039386992786),(1550,16241361017),(1551,8966135548799832473746),(1552,8966176092743229816966),(1553,8486502191235264069775),(1554,8486502191235264069766),(1555,1094498968963571893),(1556,16616688737389691836617105506075492358),(1557,73450582456316567458594962),(1558,1040432681274695830),(1559,9445818460804648116395),(1560,8523413684433464967302),(1561,1085495067505336496),(1562,77680605186706277886165128),(1563,1040450824424702118),(1564,8523422700980582056135),(1565,9445818439364909662381),(1566,119854821285981),(1567,8855495625550381531290),(1568,2213875027064503189518),(1569,127008760782983),(1570,8523395679932774949014),(1571,77379960255390046976081978),(1572,599230082440861467737765101714),(1573,1040455769877831815),(1574,238048294428714),(1575,16241336416),(1576,584376614251204040031361687691),(1577,129207784546474),(1578,131956832125040),(1579,126456723587136),(1580,15436529742),(1581,15436529760),(1582,131956831862896),(1583,8892393622247847968977),(1584,15436791990),(1585,963823652342865945),(1586,102265051004955),(1587,1080966175620202523),(1588,12987070831177165439005),(1589,160949132097932079029763121166),(1590,1085496717980573866),(1591,9445602261084499419296),(1592,7674638253419138211976),(1593,12322934001327489499150),(1594,105557411618831),(1595,1089968428347703360),(1596,1089970077414260850),(1597,70729134154481968390389898),(1598,837768498281513018),(1599,1562793056464879630),(1600,98967590600734),(1601,1153027620096835737),(1602,846779546095444138),(1603,846779546095444141),(1604,9445602261084432310432),(1605,864790096045736000),(1606,9445818461907917865132),(1607,12886417575),(1608,1040455773099180166),(1609,1094503917571063974),(1610,1094503917638443174),(1611,1053944579802652841),(1612,127008760971335),(1613,6862977020473640075402),(1614,833262149740863630),(1615,85768417288283),(1616,702645111263797276),(1617,981868288160776281),(1618,837755298839748666),(1619,282281160255261575416230772770),(1620,12322906976431257542670),(1621,8634076146023963771018),(1622,119857237205085),(1623,8966104026349072146571),(1624,96768768688267),(1625,102816149790859),(1626,8670987648018593210506),(1627,1053911039865626654),(1628,67103352950441142543122578),(1629,1445705512192008223),(1630,96768768532615),(1631,1040432681274704047),(1632,828762948562706598),(1633,1085496717980590253),(1634,8191345281055142944907),(1635,8670969634721742692491),(1636,129758144512139),(1637,130303873360038),(1638,12987016787981905813536),(1639,70729023428980979902275750),(1640,132503232192542),(1641,7969898751338826875028),(1642,7969898769480768733332),(1643,914332989407846546),(1644,12765628834750780792858),(1645,986374640459923590),(1646,8191345281055680061597),(1647,131957033476264),(1648,131957033476281),(1649,869298094524989597),(1650,13355929156955920621615),(1651,119853277749278),(1652,1094503917571219657),(1653,8966167083895043580058),(1654,8597119583839509921932),(1655,1153027620096901295),(1656,128105386942614),(1657,96768768655499),(1658,1058466322579603590),(1660,1153027619828392096),(1661,869298643206905886),(1662,129208119345182),(1663,129200267509790),(1664,15771574302),(1665,128104850071694),(1666,8634098642579275219111),(1667,999914576467411037),(1668,869294795721678902),(1669,65288783476248604570755208),(1670,1878069768049893402),(1671,133606435217590),(1672,12987016787981637378080),(1673,279803768576604378913216659487),(1674,16175055041),(1675,102265051635847),(1676,37783211921949165929889821),(1677,14020088509750865256508),(1678,8744810635517526139046),(1679,9445602263833748349104),(1680,8412584594056745943208),(1681,1022423230701822124),(1682,119860794843274),(1683,129207986045146),(1684,15772459226),(1685,140753663467696),(1686,69521425955105635021537414),(1687,633898146602636606279203020967),(1688,13023964328121953124412),(1689,601696894284332870733365559360),(1690,13356005721448725102634),(1691,792729752087707787),(1692,1080990919329906854),(1693,96217066496138),(1694,1094475326510194826),(1695,116010960470196),(1696,8707921672960638042284),(1697,73450951463264431780536494),(1698,824254950284607626),(1699,1080993118353195178),(1700,98967590600824),(1701,12765628834200420999194),(1702,13355924648408021327914),(1703,1058442681200779430),(1704,1049431082355728518),(1705,1153054008711545016),(1706,17181663447),(1707,124806650757288),(1708,1026923531660001448),(1709,9445602263284059594925),(1710,8043694750228364476572),(1711,1058449279075877039),(1712,1099011914909573335),(1713,8966117539351138852999),(1714,1012654900665982928595003260938),(1715,8191345281055143190685),(1716,1153027620096901273),(1717,8670969634171383144587),(1718,68915671624569631903293594),(1719,702630267856855070),(1720,1026926830463410353),(1721,1153027620096835741),(1722,1153027620096901289),(1723,18777373889419200718953653516160606242),(1724,100617126535303),(1725,68916963067816319242567830),(1726,102816082665614),(1727,8634121186418619629703),(1728,37782510941182860168790047),(1729,1080993118353236138),(1730,132502896558222),(1731,69823878640316744065187990),(1732,8523413693229625057414),(1733,1884190),(1734,942110),(1735,1982494),(1736,12550856734),(1737,1040437628540108969),(1738,1711498158918041660),(1739,1531934),(1740,15436529694),(1741,133606165790750),(1742,127001244287006),(1743,1094495120404078731),(1744,10551929462364255281166),(1745,1053941280395296874),(1746,824254950418882710),(1747,122609975640142),(1748,98967590600782),(1749,981870484633411611),(1750,86446239585456102966550542),(1751,119853948862539),(1752,9445818432217345786024),(1753,96768768655403),(1754,792729752825905286),(1755,85768014356507),(1756,6862891406993494630427),(1757,100953939833753197487767566),(1758,14630674522),(1759,16242131034),(1760,98967590600800),(1761,1035926881885814886),(1762,8966144560948835467414),(1763,279803768724178316658479456278),(1764,12322780866295170981919),(1765,8191327264458146922630),(1766,52779712503823),(1767,6442835983),(1768,11806425149670160719904),(1769,11806208974138932191257),(1770,1157554312018534570),(1771,131957301543053),(1772,968358042658816138),(1773,65894279435249244284600468),(1774,109412398870107956040917039),(1775,102266796671115),(1776,1153027620096827552),(1777,833266548190077098),(1778,999917878962176147),(1779,141301741445267),(1780,9482720949007181078678),(1781,27808651491857247890653210),(1782,1067480117562171565),(1783,869298094524989593),(1784,1067467472507240590),(1785,170157800778040553344717729201773397532706),(1786,308306420716002846433253543688275952361873741141262368),(1787,104576031414278396255363103),(1788,19940732384038548716911702532657004598),(1789,129206173704365),(1790,67964488909674795449303759492183556130),(1791,117660629778465),(1792,122408351372412926619615298),(1793,11806461196059701379097),(1794,17248551025),(1795,1085494518957334697),(1796,20771215915288153484462596383238602758),(1797,123315045737123898500644930),(1798,7890565458983839566541192421433358),(1799,1153054011261788336),(1800,2069018727022511956627962493747206),(1801,111234162421339913628229664),(1802,86441553765684210439553055),(1803,7895909093815544946774),(1804,73146875104243433854066857),(1805,86444985328445285539766286),(1806,68915671624569631903293579),(1807,65973852037135),(1808,130304678666394),(1809,1053944579064004651),(1810,15436021875),(1811,12885614656),(1812,1531991),(1813,8228117154419229171866),(1814,86441406191725022686732313),(1815,100617059377294),(1816,133051108499480),(1817,16241590296),(1818,1876083),(1819,824254950418858126),(1820,1744450650320982378149293051691014),(1821,132506453442737),(1822,136128068075627420567365118791552516448262),(1823,8412557572458981720217),(1824,15369650290),(1825,16242229368),(1826,16241836110),(1827,104576695564622343550132250),(1828,170157800778040553344717702170278820536326),(1829,539804727765002321282685042824),(1830,279803768724178326555694850080),(1831,5755924636282938195999),(1833,65975060242491),(1834,117660630597696),(1835,100615380738087),(1836,6491118844266153468700924303376398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570490,get4 s2570490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aa16ec3551151 0x20cc378895f0c0e 0x4e452940eb808e 0xbec50c44998322) (w 0xbf435242f985f2 0xe1c32fca110da2 0x2140d186a585f2 0x11c45a984488d7b)) (q (w 0x10fc22186e905c2 0x271c38c85290a56 0x1404340891d13f6 0x6440a58ada9067) (w 0x1ccc30788330326 0x22440d1835f01de 0x229c042880711e2 0x294e1458287051e))) (q (q (w 0x183c17d88330325 0x2b941c1830b0c96 0x68c31a850114a6 0x21440388f11122) (w 0xa2c1438285114e 0x1af448a828f121a 0x3ac453851f119a 0x23fa35ec8450036)) (q (w 0x182c18387a703ca 0xb241ae89110612 0x30443e381910272 0x229c04280fd02de) (w 0x4ea3d3c51f119a 0x1e9c1a6836f1c7e 0x68c0b78c110f8e 0x21428f88cd11e6)))) (q (q (q (w 0x18aa3d3c0fd114e 0x1774374859b08ee 0x14a421e843f0886 0x24744e387190a56) (w 0x361a23bc6350d02 0xb1c23c81d5065a 0x4e44e282bb001e 0x87c5e684770322)) (q (w 0x2244280835f01de 0x233440388f111e6 0x229c042851f01fa 0x243414582850346) (w 0x182c47f8915051e 0x1af43d382c91222 0x11e600d804701d6 0x341188e1d043d))) (q (q (w 0xc1c5c68d8703ca 0x3f44798309058e 0x1e9e00e8e38843f 0x51c1a5821b04f2) (w 0x64c0c881390296 0xe0c368891d126e 0x244430588ff043e 0x224424981090592)) (q (w 0x21428f88cd100e 0x1d6210fc2f7114e 0x361c712475986de 0x3564164832d1222) (w 0x23cc23c821f0eb2 0x229c042851f01fa 0x6c07586bd0346 0x11e630188a4843f))))) (q (q (q (q (w 0x22a235ec32d16f5 0xb2445247598a02 0x20ce30488310c06 0x147c529c6091069) (w 0x2d4e075821f15cb 0x1b6c35786890931 0x2f3c29444998346 0xd341ae83110c46)) (q (w 0x6c04284990e4a 0x182410f44998346 0x10ec567831a96f7 0x1ab418dc6fb131e) (w 0xd2c00f821b04f2 0x64c09c89c5003a 0x3bc23b8bcd0322 0x2140d1850106be))) (q (q (w 0x2f061458285069a 0x20bc3f88839108e 0x12645bd828f1082 0x6c10f883316a6) (w 0x199e33380f28933 0x211c5bdc5010ba1 0x2d4c24c86090346 0x180c4654499843e)) (q (w 0x361c5c6880c96a7 0x23f43e28139058e 0x30440c8830911de 0x5bc1ae86030c0a) (w 0x2f04485435d8346 0xa3c301888f11da 0xb2428f8b5306ba 0x6c04280fd069a)))) (q (q (q (w 0x20121aec2c9183a 0xd76164835d0c06 0x203628f82c916a5 0x12625a9c2c91195) (w 0x2036075821f101a 0xd745bd82c91839 0x87c41984990346 0x233210fc80d01d6)) (q (w 0x35c098435d8a3e 0x23cc35e81d5064e 0x268c72983408933 0x53470a880d8d02) (w 0xd7443088a71067 0x87c07581a30036 0x2f0616e884c86bb 0x16ba5e7c6091055))) (q (q (w 0x20e43f8882f067a 0x27ec36887190c12 0xd441a78681123a 0x68c5e08bcf1c2a) (w 0x20470a45af95ca 0x1824415814d1783 0x68c57285af136e 0xd5446745af8036)) (q (w 0x25a43864ae58a3e 0x86c111832d118e 0x21446189250276 0x4ee0d1850f1192) (w 0x24744fa8e0d0871 0x17447058df50886 0x192c46780850346 0xa2c14383190e66)))))) (q (q (q (q (q (w 0x180c46582bf0276 0x2b9446087fb1106 0x37f2386c51f1b4e 0x14342848e0b0e82) (w 0x271c4c185d10446 0x233c0d183830da6 0xe0c36c898f159e 0x4ec143828b0e1a)) (q (w 0x143c30188cb057e 0x23043fd888315ca 0x147c0d188511b4e 0x6144c78bec8277) (w 0x31f413b80710d5a 0xb2c0eb81e5001a 0xc243118307171a 0xafc302885901fa))) (q (q (w 0x9da287c60310be 0xe1c36889370f4e 0x4e40a581470a1e 0x4240b781910326) (w 0x3f417b84930346 0x21442587f30276 0x2b9c2ee450f909a 0x162421d859b13ea)) (q (w 0x1cec13c822907ea 0x7418d86350d5a 0x271429a814b003e 0x1cb40c881930d3a) (w 0x3bc23b8733179a 0x2140d1850106be 0x218c1458287050a 0xa3c42e86050c06)))) (q (q (q (w 0x215442685070a1e 0x147c0d187f31096 0xd3400d85af0276 0x224c19e8bcc8637) (w 0x1a044fd880911ea 0x68c70a891d0e32 0xe6c1ce876c867b 0x385419e816e88ef)) (q (w 0xd3c1aa82dd010a 0x3f40d180470636 0x87c1ae85af0276 0x218a0b7c01b01d6) (w 0x16bc09d81a316f6 0x2dec454431b8036 0xc6c0a68bc10346 0x68c00d813b02de))) (q (q (w 0x3ac10f835d0b5e 0x167a09dc8dd01d7 0x18d45c0416f865a 0x22b4303813a843f) (w 0x1b4054413b81d6 0xcf61aa88de8637 0x88c13685ad11ad 0x14e46c4435d8436)) (q (w 0x143e07589e88a0f 0x32622cfc44d1269 0x36bc2c7843b0a62 0x16b413645af9132) (w 0x2372386c0750466 0x1e9e46d87418c06 0x143c42980eb0592 0x167c4e1450f81d6))))) (q (q (q (q (w 0x158a2cfc0fd0d7a 0x612103c215040e 0x395c4b649399272 0x1b0435586d104ee) (w 0xd5407e83410d8a 0x53444c808511be 0x27a400d851f117e 0x25b628780eb0276)) (q (w 0x16b410f853918bd 0x9e40eb85af11ae 0x235435586f914b6 0x16be1a186050d8a) (w 0x235c13589ef1439 0x16bc10d822306ba 0x234c31a82bf1b82 0x235a1aec8dd0a3e))) (q (q (w 0x16bc50e822313de 0xd741ba826904b6 0x237430188db057e 0x23644f388370b3e) (w 0xd544b68285051e 0x234c023863511be 0xce400d8899010a 0x147c45f850f029a)) (q (w 0x18a2023c0eb0276 0x11c4ed40eb8eca 0x184c3078cfe8277 0x138c22a84e086bb) (w 0x277c6c887d088ab 0x1404480450f808e 0x22842ce88a28b3f 0x20c418888a68b5f)))) (q (q (q (w 0x18a6666890c8623 0x23043fd88831359 0x242428088c692db 0xdd41338180935b) (w 0x165412d8d409387 0x17b4067897c93cf 0x2b9e69f85ec95cb 0x1dbc2c782510c5d)) (q (w 0xcfc36286c114b6 0xd5411182870516 0x31343bc862e9703 0xd545c083810c3a) (w 0x88c1fa87ed19ce 0x1fac68086050fca 0x1f2c3ef87d70fb6 0x1f34287813b0a3e))) (q (q (w 0x9a42ca413b808e 0x11c09d87dc8703 0x4ee31a8b82808f 0x2792287cae918a5) (w 0x181443d461d808e 0x21cc30588788f9b 0x1f363e6887295d3 0x6743d74b81808e)) (q (w 0x2c2e1118b0a9707 0x2d6c5c983f30775 0x263c3a38c730872 0xa3439d8a2b0df6) (w 0xeee223894b1bba 0x274a1f9c5030f5d 0x140c55546658cca 0x21ec303886896b7))))))) (q (q (q (q (q (q (w 0x26845854c1d808e 0x1f4c4f182c91092 0x2c324d0c51f10d6 0x212239cc2230e72) (w 0x14044d04c5f8592 0x307428f886b07ea 0x219c407861d10da 0x2686023887510fa)) (q (w 0x31ca64cc04713c5 0xfbc43b8abd0e16 0x33de29c8bd718da 0x1b1c1f787131579) (w 0x86c12f83450176 0xb24424814d19ee 0x21ac0b78c8b10fa 0x3f415f87d318ea))) (q (q (w 0x21b464c8c1d0a3e 0x26845c0861d101e 0x752023c04710ce 0x2686108861d84b2) (w 0x2b7a5c0c08504f1 0x4fc0c84adf8c6a 0x211264cc19d183b 0x31f267bc6030c1e)) (q (w 0x2aa41cc82610562 0x33fe0d786351446 0x33dc42186091221 0x22be45787149beb) (w 0x32626fecb5b033a 0x22843f287c1010a 0x6746d64c9990b6 0x225c3ed87b7010a)))) (q (q (q (w 0x18246a44e0d90a2 0xcbc1988c0f1c3b 0x140c4c68c109c4b 0x294e52988cc9c73) (w 0x38fe10882050ac5 0x23325fbc63517ed 0x241c48a87c7181a 0x15340ea4c0d90c2)) (q (w 0x752728cb4f05ce 0x2b966ab8ae50aa2 0x32646068aab136d 0x1a24329899d1c1a) (w 0x38324dbc7250e32 0xcc45724e579822 0x288c1cb839906e6 0x30543f64e5b8c6a))) (q (q (w 0xdcc70e8bfe982b 0x18d451183950562 0xaac5724e5d9cb6 0x288c72d8e5d0662) (w 0x26dc4ef4ae58c6a 0x18bc42349b784e2 0x271c60686090c36 0x1ec72b86811346)) (q (w 0xd341bb8267015a 0x14a431a839714fa 0x6744db852b087a 0xdda4dbc9df04e2) (w 0x38941ca8c0d85ce 0x2b9451289b70556 0x11c31a895f0a3e 0x1fb24dbcdf50036))))) (q (q (q (q (w 0x26da572c86312ae 0x24524dbc0470366 0x2fe272dc8470c12 0x38925fcc63506ce) (w 0x18d41cb839906d2 0xac46ab8e509cbb 0x18d4712839512c2 0x11c4db8e5d17f2)) (q (w 0x26dc0238e5d0556 0x39463a88a6a936f 0x27a402381b3136d 0x39761b48bc2936f) (w 0x2c0a457c8af1641 0x26dc19586350366 0x111c7284e5f808e 0x275411188eb189a))) (q (q (w 0x33fc0ea8da91b46 0x9841a68bf71446 0x6cc1cc8285072a 0x1f4267fc32b0c6a) (w 0x3032728c84d010a 0xe541cc826119fe 0xcac00d86350366 0x303672f8047136e)) (q (w 0x33fe34089a30d51 0x1cd2620c2231881 0x1ef44758511088e 0x7544ea8da31b52) (w 0xe641a68369050a 0x6cc5fb8bf9072a 0x39861958adf0c6a 0x3982731c51f1189)))) (q (q (q (w 0x11c4db8c0d1cbe 0xd345df8964981b 0x18d43428cff0d56 0xcac31a8aee977f) (w 0x397e1738dc099ff 0x6cc5fb82ab072a 0x11c67f832b0c6a 0x7524dbcc0d136e)) (q (w 0x355c4f38c0d8a9e 0x14440ce8dc69cc3 0x2fdc7304e6581e2 0x39a62238e389ccf) (w 0x399c31a82e70729 0xe641ca8261136e 0x2ae2733c0470c6a 0xd743e74e6b833a))) (q (q (w 0x39b672b87ac86bb 0x6cc7334e6f9b5a 0xdcc7124e67808e 0x395a738c635072e) (w 0x257c138851f033a 0x21421b86fd0d12 0xfbc29c89df1c8a 0x289c6368a1d087a)) (q (w 0x28e42d6821f04b6 0xe5c69583311ce2 0x6c0d98635056e 0x27a402389b71cce) (w 0x107c01f84509473 0xb3a722c0ad014e 0x391402f808b0012 0xe5c7308267144e)))))) (q (q (q (q (q (w 0xcc44db86350366 0x11c7338a39065e 0x355c6068d4084cf 0x218251cc2ab144f) (w 0x39164158c0d8c12 0xcc41978a3904cd 0x99e02389b71cce 0x2fdc5fc8b3f1b61)) (q (w 0x28e631a81b3056e 0x18d41b581af072d 0x355c69381d4967f 0x99c51c804697f3) (w 0x23ac73287bc9473 0x2fe428f81d513a2 0x301c6d48dc113aa 0x301e1b383691b2e))) (q (q (w 0x26dc31a8adf1ad2 0x28e413380470036 0x301e1b58c069a4f 0x349c59f82ab1c49) (w 0x320a59fc04704ce 0x18d46ae8c839bf6 0x13b46414e578466 0x2cfc7128a971cae)) (q (w 0x26dc31a8d27180e 0x28e413380470036 0x28e60d98bf684cf 0x29ee10d859b14f5) (w 0x99e0238a3904cd 0x9844db82e71cc1 0x99c195863515de 0x172c4274aef808e)))) (q (q (q (w 0x18d45778d688b97 0x2bbe02382670656 0x355c2a783470b29 0x2cfe1b3836903aa) (w 0x2fe41198d5d1bf5 0x38a44e84bf78576 0x13b46fd4c078576 0x2fdc6aa8c07152e)) (q (w 0x2bbc56f8b3f0726 0x99c19589b70c6a 0x11e0238a39008e 0x99e0d181a10f11) (w 0x6ae0d181ab0efd 0x1e443c38e150efd 0x182448644ed8f1a 0x184c3cc49b79082))) (q (q (w 0xc946a44adf8f0a 0xe5c1ca82ab0562 0x1e5a577c6350362 0x1f1a59fc1a10556) (w 0x5b25fbc8cd151e 0x11641d3847500d6 0x190c00286590e02 0x35c41c9416d80fa)) (q (w 0x6743be43a78c6a 0x69c3d244758342 0x412321c4750efe 0x23ac0ea4105818e) (w 0x38b42238ab48cb3 0x111c09f8ab6980f 0x1e743c68787010a 0x172c2b74c838efa))))) (q (q (q (q (w 0x1e3426688a68adf 0x19f40b68c109a4f 0x14a456087250d12 0x140c30180e101c6) (w 0x36a46d38247151e 0x21fc3d988a718ca 0x11c3c684930fee 0x214734416d84de)) (q (w 0x22ec603890c8cfb 0x2f0a6aec4c30f42 0x21825e1c6350362 0x7526b4c8cd029a) (w 0x13344304e579186 0x349c2768e151cc3 0x386c13b4e659946 0x21e270dc6af0d12))) (q (q (w 0x1a24301895718be 0x111c5224c5f8e4a 0x21a2522c635087a 0x1a244358e2d0a3e) (w 0x2914296872518be 0x83410a887b099a 0x9bc02382670f12 0x21ac4ab8848948b)) (q (w 0x38b4434851f0576 0x399e5e18c8098bf 0x39a65eb825f0175 0x399c70a8bc318f9) (w 0x2752738c7250d12 0x39ce29485011786 0x2f0c6d44e719ce2 0x2f0c3cb4e719ce2)))) (q (q (q (w 0x39de26689149ceb 0x13343cb4e798f46 0x39ee1928bc315de 0xc9413780471ce2) (w 0x1fac6808c989ce3 0x36dc70a8cd91cfb 0x1c644ce87250d12 0x1f447288e6c9cff)) (q (w 0x39fc0b687d69cdb 0x1a2426c85211cda 0x1220b6c5290e4a 0x5b2024c8a90fee) (w 0x39b20b6c4d9144a 0x13643928e7f0d12 0x1a247328e7c9cff 0x2a0c31883f50ef2))) (q (q (w 0x349c65084d906b6 0x398673087869ccb 0x166c21e8b3b124d 0x39fc732852b199a) (w 0x11c7308d270c6a 0x9bc0238e7904de 0x5b4732c4d9144a 0x39c61928e7102db)) (q (w 0x395a6d3cda71129 0x2f0c4e84e7d9786 0x1e8273ece7d0a3e 0x124c30389db1c5a) (w 0x39f43038aee9cff 0x328a577c3251ce2 0x1f62740c4c30a3e 0x369c706851f0ade)))))))) (q (q (q (q (q (q (q (w 0x147c70b88bc8adf 0x1a242b74e17944a 0x3a0e70b85290e4a 0x39fe39286891cfd) (w 0x2a4e3c68c651525 0x1c943448e7f0fae 0x9bc0238e811d06 0x3a1628887c69cff)) (q (w 0x3a1e24986070d76 0x3a26484821f121d 0x3a2e3d985111151 0x39fc746ce870a51) (w 0x39c47408aef1d06 0x1e92577c26f008e 0x2cfc3bf81a71cce 0xc945778197072e))) (q (q (w 0x2bbe13780470c6a 0x1f0a5aec63516ba 0x3a2c603890f0a22 0x3332641c5291906) (w 0x1fb43eb87e71ade 0x124c2618c829ce3 0x1f0a641c26f008e 0x243c633885d1a1a)) (q (w 0x15bc6d38ccd0d02 0x319e7388c831c2e 0x1a2470d80851525 0x1fa46a187e29527) (w 0x1834308859b1932 0x130422385c70a5e 0x1dfc3eb87e71ade 0x9bc0238a930fda)))) (q (q (q (w 0x28842b78689050a 0x319c392871f0d12 0x327c73285288adf 0x385402487b29527) (w 0x1e92024c7250d12 0xe7c02487ed1a1a 0x13b47368db709c2 0x1a2438d84d9193e)) (q (w 0x2a4c38c899d0e4a 0x65c5ae8d530ade 0x18d457783950726 0x35d2024c26f008e) (w 0x18d4024839f8652 0xe9c22388ea8093 0x6c429685291d16 0x18d41c982b7072a))) (q (q (w 0x12413780471d02 0x227466688ea89db 0x6c415b8c9f074e 0xe4c1ca804909da) (w 0xadc32c44ed8c6a 0xe5c6d48c070adf 0x2f0c73a8e671cfa 0x9bc02386350362)) (q (w 0x15be155856e9527 0x385a577ce851229 0x3a042948a931d0e 0x13b4192826f008e) (w 0x14a47398c9e9527 0x30246a88e4a96bb 0x388412f826b02c6 0x1a7c69585dd03aa))))) (q (q (q (q (w 0x14ac493856f087a 0x39ec6938c9f199a 0x18d454984d916ba 0xc94024826f008e) (w 0x21470d416389da 0xa141d387e1113a 0x27421d3c6350726 0x1e5c6d4851f1c5a)) (q (w 0x36fa276ce571902 0x15be16480eb0a3e 0xb2430188ef1ab1 0x11e44534a939a92) (w 0xc945e18a9296bb 0x1240b18725074e 0x15be2b78048874f 0x30443e382c915c5))) (q (q (w 0x30261648b5c980f 0x15bc6c88c07010a 0x58c3928689074e 0x12631a839f0092) (w 0xca459f82ab1901 0x65c1ca8397064a 0x9bc02386350092 0x3a047468e828093)) (q (w 0xe7e173804882c7 0x368c5df895709d9 0x36a42a7808513ce 0x7546408d5718fa) (w 0x39fc0b143a784de 0x58e0b6826f008e 0x11c1cf83a706e6 0x23ba0b6c04904de)))) (q (q (q (w 0xb2428884cd1316 0x27543cb87bd11e6 0xd9c1b5836903aa 0xd34137804702da) (w 0x181c4e8416d8092 0xe9e72b851f073f 0xe9c2808a8d1c29 0x31f46a48da9099a)) (q (w 0xdcc67d89d50f2e 0x58e0b1826f008e 0x2a4a1d3c60318f1 0x5b4192816306d2) (w 0x6843cb41638092 0x190c1b88cfb06e6 0x124137804702c6 0xac40d8839882c7))) (q (q (w 0xca4276c63502db 0x214608456f82c6 0x279e3e488a91317 0x15bc1bb851f0bc5) (w 0x1240b181c90396 0x39e421e8b2e8bc7 0x271c38c85290a56 0x2a4e31a8681123a)) (q (w 0x23344678ba116a5 0x2fdc547841c965f 0x82c18382c901be 0x18bc318859b1542) (w 0x14a438d89c70652 0x271c59789e7144a 0xddc6cb85290e36 0xacc54981c90396)))))) (q (q (q (q (q (w 0x15bc2f18a2502c6 0x9bc0238049069a 0x349c4c58ca0951f 0xacc5498a8f1d02) (w 0x365c1a6826f008e 0x58c0e481cb06ee 0x15bc2f18a250092 0x349c22389269317)) (q (w 0x1072547c5290a56 0x21460887c70592 0x2cbc4f3862f1812 0x1c9438d8689138e) (w 0x178c512898b151e 0x365c1a6826f008e 0x7240e5856f06ee 0x190a024c04902c6))) (q (q (w 0xca4024841d89da 0x126137804702c6 0x23120b1c3291325 0x22aa2b7c8ab0c22) (w 0x1ed22f1c8cd0c0e 0x34e24c5c7c70c0e 0x181c48649938602 0x16bc31849e7916e)) (q (w 0x147c72a45af9152 0x14a4280886b1527 0x31d462f891d0e32 0x99c43e878910ce) (w 0x9bc02380490fa6 0x2cbe266887a9543 0x11c02487891542 0x38544334aa184de)))) (q (q (q (w 0x140429487250d12 0x212443e8a9310d6 0x9bc02387d304ce 0x10f410f88769527) (w 0x33642958ccd10ea 0x1a0448e89fb0e32 0x219c0a685011c2a 0x1304434851f10d6)) (q (w 0x21f442487891526 0x9bc02387d304ce 0x2a4c5508c8a9527 0x39a443a4a938092) (w 0x38b2550c3ef07ea 0x21a443384c1151a 0x1f4c13387890a3e 0x14a259fc26f008e))) (q (q (w 0x2d4e48e8719165e 0x21ac28f8e2910d1 0x76a5d0c87d0a02 0x9d413c860b03f2) (w 0x1a64164821b10f2 0x52c320836f0696 0x2dc07187af0272 0x1a240c98c110322)) (q (w 0xbdc29487250d5e 0x2e8443588650fea 0x9bc023878904ce 0x1c3c66c41f98092) (w 0x21d409c8bbf8322 0x21dc09d821f1c42 0x4ee2958ccd087a 0xfdc374843f086d))))) (q (q (q (q (w 0x2dc071814b0c92 0x1a244fa81930322 0x132c09d87250e32 0x219c63a81f9098e) (w 0x322c5d08b3f10d6 0x1e243e982670576 0x21943fa826f008e 0x4ee549804910de)) (q (w 0x5fc0c2848d01b5 0x1fd60248e2683f3 0x2a4e2808a8d1251 0x219c2808b531c29) (w 0x1fd4434851f10d6 0x1e2443e87d304ce 0x124424826f008e 0x361c1648ae8967f))) (q (q (w 0x1c94344819301be 0x21ac28088710a52 0x31d45228b2f10fa 0x1fd4434851f10ce) (w 0x1243c487d304ce 0x4ec0e4826f008e 0x34546ae4049967e 0x124c3dd86070fd6)) (q (w 0x18e46b9413b8212 0xe423fac2ab06e6 0x2c0a522c1b10556 0x2762574c6390362) (w 0x2dca09dc13b0342 0xdc472b49d98c72 0x2a4c44b4b0386e6 0x6c44ec4a93909a)))) (q (q (q (w 0xe4c5748376965f 0xdec024813a967f 0xc1c08285688277 0x2c8a082c1e50a72) (w 0x2d4e27a84f90bd6 0x63c48e8719151d 0xdec024863696e7 0x2bac182896a9743)) (q (w 0x285c4b5c5391a72 0xcc6124bf788c2 0x2dca603c307096e 0x2dce277813909f6) (w 0x100c58d4b5396a6 0x301c06f810116a6 0x2e8410e846117ee 0x4240d0813b1a2a))) (q (q (w 0x13e25a9c37b0092 0x2146324b7396e6 0x20643448193031e 0x159c54783c10e4a) (w 0x371467584fb060a 0x2dcc1ff8063153a 0x11843f7800d142e 0x121c5614c098596)) (q (w 0x37a425b855f18bf 0x12460480df060e 0x2c5a604c46106f6 0x35845618b17875a) (w 0x1184633cc090a76 0x34545a98ba1043a 0x12408481a10276 0x121c26b4b5386f6))))))) (q (q (q (q (q (q (w 0x2c5e58b82f09907 0x206424480750311 0x309468b83c309ae 0xc0c6f48dc5096e) (w 0x285c58b85ed1aae 0x122c54e4b1788c2 0x35ea178c2f10762 0x154277826d085a)) (q (w 0x346e28d9f00c6 0x17b46ab82cb0606 0x2c5c3f78bf705e2 0xe341c48461142e) (w 0xc9431b821d071e 0xdec0248d1516a6 0x2cfa178c13b0212 0x7240e582b30c72))) (q (q (w 0x4ec4b94b178652 0x2dca4b9c37b0092 0x37c08080ff19ea 0x367c6a34b3f980e) (w 0x1fbc29c83071636 0x118419481c903ca 0x2cfe2308329167e 0x118459f8c671741)) (q (w 0xbc41948b1712e6 0x684084837b0092 0x9560d8825485e3 0x7240e583771ae9) (w 0x333468a88b692e7 0x140470a891d0e32 0x22ac45e884f112a 0x39b44948e0c912b)))) (q (q (q (w 0x61a455c7250d12 0x2c5e1b9839304c6 0x22ae51288ab151d 0x26747378b9b1c19) (w 0x2a3c39287190d12 0x238a5a9ca251156 0x7546a48b738c0a 0x2fde0d881889737)) (q (w 0x14040a684cd1581 0x395c4ea8c7d1a92 0x2b944674ac18342 0xaac0d88aba95cb) (w 0x2fdc28b84270756 0x22a46938a9297ef 0x340388bf69527 0x36c69c837303de))) (q (q (w 0x119415f85eb1582 0x12409d889508ba 0x18e42298b5306f6 0x4240d082f11742) (w 0x319e1828d3897ef 0x12da522c3731489 0x22aa64fc3070abe 0x320a67ac639148a)) (q (w 0x12dc2588c9f0782 0xafc0ea8cf501be 0x320e50b837b0092 0x16cc2288c51015d) (w 0xf0455384d70762 0x344b584b70962 0xe341c482cb0606 0x1fbc6418325071e))))) (q (q (q (q (w 0x22540848bf7142e 0x1240d0813b05e2 0x25ae5d0863906f6 0x4245a98a451581) (w 0x33d25fbc6390342 0x285c60381d501be 0x42415f8bf708a6 0x68409d82f1112a)) (q (w 0x25ac5d0837b0092 0x109c6f8826c97ef 0x5a4030805b0a2e 0x36c03a8ddb0312) (w 0x119422e8b531582 0xbc444a810908a6 0xdec02481a10276 0xe341c783250c72))) (q (q (w 0x2b065d08bf70712 0x135c1d88451015d 0x12dc2588aa70786 0x2b041818c251846) (w 0x25ac5fb838f071a 0x22540848ba10c72 0x1240d0813b05e2 0x12ac2b4496b86f6)) (q (w 0x10f46004ac18bd6 0x12e4252852d0ace 0x232440a885c894b 0x12bc1dc8439088e) (w 0x1be438c8ac1094a 0x1a1448e834d1346 0x6c40c983910d02 0x2c6c158806d010a)))) (q (q (q (w 0x12468a8a931156 0xc1c08080df06f6 0x25ca252c32903ca 0x28a44bc416d82da) (w 0x25ce03680b1014e 0xd044318501134d 0x12243b84bf78272 0x60406d83ad08ba)) (q (w 0x1b41c8834d17ee 0x2a3c45584fb0362 0x268c38c816d0c72 0x2140c98681123a) (w 0x3fc549800d0562 0xdec02480df0202 0x22ae25283290396 0x2c44ba89311a59))) (q (q (w 0x18e45a981b100da 0x114c22e800d02da 0xb2c10481e3040a 0x1244558307180e) (w 0x5b6252832906f6 0xdec024889512d6 0xbc409d81a10212 0x218c0a688ce85e3)) (q (w 0x22560d88b1c894b 0x22ae42c860510c1 0x10c10983e90969 0x24c61d884d68427) (w 0x25ae07f81010019 0x1b22178c2c905e1 0x3522549c511027e 0x181447e43a7874e)))))) (q (q (q (q (q (w 0xdcc38148fd8c06 0xdec0248d14963b 0x2fde727886096a7 0x3a2a641c6031215) (w 0x33d6294852d088e 0x343643182231211 0x14045778cc71199 0x229a696c91509f6)) (q (w 0x24340068d2d1b8e 0x320c22384789a5b 0x21423c4d438a5a 0x11e639286890326) (w 0x354e23c84cd1a85 0x253a696c1a11a5a 0x35761378e231c3e 0x357223cc4791a85))) (q (q (w 0x14fc69c81d71aa6 0x34b606f81a11a5a 0x4046968d531c85 0xdec02480df01fe) (w 0x87431c82f10342 0xefa696cba10276 0x1f1c3778819079a 0x4e409f82d109ea)) (q (w 0x64421c80e3119a 0x1a244fa81931c2a 0x14b41f787250e32 0x68404284471a26) (w 0x229c40388f31122 0x39226a1c553079b 0x64c0c88a8f01c6 0x1bf44fa86890e32)))) (q (q (q (w 0x349c04284470872 0x12e426584b50772 0x23c448a890d1a86 0x4244308891100e) (w 0x110c4e94d438342 0x23a445185090c7a 0x1054487888d1006 0x21fc70488a8882b)) (q (w 0x111c225889b0fee 0x1056294852d082a 0x1bcc1df83a307f5 0x344c70a84390dde) (w 0x22943248085088e 0x180c447885f100a 0x1c6434489f51906 0x321fdc4150e4a))) (q (q (w 0x2ba225cb5503de 0xe3e1c7838d0426 0x29140548dd71a81 0x12dc6838aa70362) (w 0xe3c06780cb193e 0x18e4294852d087a 0x2fcc426438f8012 0x320c0c8814900a2)) (q (w 0x22c1c787250d12 0x11403e844b0012 0x11e407080e307f6 0x154c0d0810904de) (w 0x34b46a184cd0b06 0xbc45d08639043a 0xe3e1bd80490276 0xf3643083cd1219))))) (q (q (q (q (w 0x217c45282231701 0xfec39286af0c06 0xe2c05743fb882a 0x341c55381b10306) (w 0x33c06580c3096e 0x14a429684fb087a 0x9e402781908187 0x30c39286af0d12)) (q (w 0x11403e844b0116 0x11e407080e307f6 0x34b40d08109079a 0xdec024813b043a) (w 0x7bc0eb826f0aa6 0xbc41c7853f1a72 0x9e203ecba10c72 0x21422383b9132e))) (q (q (w 0x249c69384b51c46 0x75c03e84b9099a 0x9bc1c7853f1a72 0xbc4084837b0092) (w 0x2e8409d821d0c72 0x23f4721407d9a5a 0x1f41c7c2f10187 0xf360e58a1a80fb)) (q (w 0xbc403e83290186 0xfee04286de80fb 0x24f220ac6391875 0x2e6223cc085088e) (w 0x33842b246df9ae2 0x8c400683c7103e 0x1bbe1a582c70602 0x57c0c78a251519)))) (q (q (q (w 0x355c5228a970272 0xaec63380df12d6 0x1bcc29f8c668de7 0x355c61f46f38606) (w 0x306c64f493d952e 0x57c03185990a7a 0x3415d823d127a 0x14f6163830703de)) (q (w 0x9b40af8c490b65 0xaac118806f1502 0x3429e83a706d2 0xc1c15d82c703de) (w 0x243249ec37b0092 0x14fc37749979906 0x1a240c88139152e 0x265c223852d0e4a))) (q (q (w 0xe241d38b5d010a 0x874379893d064a 0x2d4c1bd80491742 0x68409d82f100fa) (w 0x243209dc38f0212 0x1a24525438f8c06 0x265c67a872516ba 0x1bce30588fa8ddf)) (q (w 0x24f62888d310a51 0x1bbc50dc36b19c5 0x7246c380df0562 0x2d4c0618329039a) (w 0xbc40d0807d0276 0x1be43c184f48277 0x2bbc3428ca3134e 0x371c0c984fb0a02))))))))) (q (q (q (q (q (q (q (q (w 0x111c0428e790672 0x1e0e231800c8ddf 0x14043398ca3008a 0x1c640c88a8f0a22) (w 0x10e437e89f50d12 0x38c25884b50772 0x111c37780df01c2 0x24346938b57010a)) (q (w 0x39e42618891100e 0x684084837b0092 0x133425c807d0672 0xbc40618b530276) (w 0x4ee11e859880fb 0x229c178c0851881 0x227a339c861120e 0x1bbe42c88f905e2))) (q (q (w 0x225a54bc3f51a25 0x63c0428e51029a 0x19f43e34b818326 0x19f6453890d119a) (w 0x1fa261dcca510a1 0xa245ce4c498c06 0x29ac4b789710a6a 0x34043f2859d1bba)) (q (w 0x271c3f586050c06 0x1c7c38d8a2b1442 0x1f9c223852d0e32 0x1fb43ef87cb16a6) (w 0x2e7603e87d70fa2 0x2ba44ec832919f5 0x319e30c862c93b3 0x1b04510876f1726)))) (q (q (q (w 0xe441a686a90d8a 0x1f942ce85cf0562 0x27643f387ed078a 0x18143f18a450fd6) (w 0x173e03e87d10fd6 0x1d1c535897107bd 0x264c2988ce51456 0x1f942ce85cf0652)) (q (w 0x1f7c3e587d5078a 0x1fac30287e3088e 0x1fb43e889d90fce 0x190c3f58c4900fa) (w 0x1f5c0848b9d032e 0x13343f545cf80fa 0x32322e7c07d0b9e 0x72415989d98af2))) (q (q (w 0xd641284b9d8c72 0x37744b88a670c56 0x1c6c5158a21138e 0x167429487190e3e) (w 0x1f46c885ce9893 0x173e15f879680fb 0x2914641c0170ef9 0x1e2c3c087950b9e)) (q (w 0x173a652c7a30f0e 0x1f46524ce3948a 0x41459f816c994b 0x1e3a082c37b0092) (w 0x14043c886071812 0x3294082879b1892 0x1e843c087950aa6 0x1e8c5d086390f3a))))) (q (q (q (q (w 0x173a082c07d0f0e 0x5b63218a4500fa 0x8fc02b85cd1801 0x14e46a385631a82) (w 0x2b045884b3f83ca 0x1dbc3c78ddd0c5a 0x1b14360860714b6 0x2cfc3cd859d0d52)) (q (w 0xac41838391069a 0x190c522816d03ca 0x1e843ce8105032e 0x1f413787870f46) (w 0xe42082cba10c72 0x7520b6c1af163a 0x37ba560c54f057e 0x332456082690556))) (q (q (w 0x2e341658539001a 0x3f4303821c9623 0x23a400b87c29803 0xf22604c88d1006) (w 0x312428088c31ac2 0x15042a687ff0ac2 0x368c0ea83af0aa2 0x355c32c8c7d13aa)) (q (w 0x18e42a982bf1a92 0x241c54987c69893 0x2e346244ca5921a 0x31265d081051622) (w 0x1a2432986a91931 0x18e46048cf50e4a 0xd345d08a451622 0x6cc62482ab0722)))) (q (q (q (w 0x24f43d64c09820a 0x18e4604885d10b6 0xd345228ba11622 0x6cc62482ab0722) (w 0x263c67a493d820a 0x88c09f83430d8e 0x218c484890f0f92 0xaac1c8834d127a)) (q (w 0x2c440d98c49148a 0x24f65d081050c72 0x2b0413482650721 0xb2c29c800d1992) (w 0xafc6a44ac1971a 0xafc32c4c09948a 0x29945314c498c72 0x358413c8e570d4e))) (q (q (w 0x1544111859d010a 0x355c6d18da903ae 0x3f415f830703aa 0x3024624860704aa) (w 0x31f2624cac1148a 0x31265228c49057e 0x291462482bf13a9 0x1ecc0eb82f09893)) (q (w 0x181c10e80fd060e 0x7541558391069a 0x1f1c3d687bd057e 0x6745608c490f82) (w 0x2e84082893d032e 0x30042fb88a685e3 0x29c21e807b0a5a 0x8740d7806d0162)))))) (q (q (q (q (q (w 0xddc1c845f781fa 0xac42fb81b3127b 0x17de0e481cb007a 0x1eec48683bb120d) (w 0x14c430389d70d76 0x3006053807b1b12 0xe44600806d06ed 0x17dc0cb803d0562)) (q (w 0xc1c07e821d0a0e 0xbc40e581c903ca 0x4141658b8d001a 0x2142082cba10c72) (w 0xdde3d682f18282 0x1f1a2fbca23074d 0x180c3d04c0195c6 0x32661b983a69893))) (q (q (w 0x23b442f80170f89 0x33d6301888f100a 0x165a600c19d1801 0x6242008061085a) (w 0x24d404a844b02fe 0x3f424c812d057a 0x352406b88f301d6 0x13a464f444b879a)) (q (w 0x10040bf81891646 0x4b40068935012a 0x31e417482bd0262 0x3ac30180fd11de) (w 0xdc41b98a26857b 0x100422583908803 0xaf452281af079a 0xe445228b8d0092)))) (q (q (q (w 0x38cc0d7826f0802 0x2e8431c837b00fa 0x244a15ec105079a 0x10065fb860319ea) (w 0xaf615e81051802 0x1d1c21c88290b91 0x9dc35689370df6 0x265c5ae8085088e)) (q (w 0x34e40eb8391050a 0x112e0d783cd0a7e 0xf3422583711931 0xaf403e81051c66) (w 0x100415ecba10c72 0x41415e8c01020a 0x173c1588b3e820b 0x1f41378a450362))) (q (q (w 0xaf603e8e3316a6 0xaf4200c4751905 0x1e043c587870f46 0xc1a15ec07d0f2a) (w 0x112e0f2850701fa 0xb4a23acb8d1582 0x3f40988de701ae 0xb4e52285f701d6)) (q (w 0x12e40d78475079a 0x2e342258b108933 0x120c509444b857a 0x13a607e84b10262) (w 0x126422581b301d6 0x12e41bd8049057a 0x338c65042bd820a 0x1e6c3c3879d1526))))) (q (q (q (q (w 0x2d4c15e81050f46 0x186c3a2444b80fa 0xac41c8834d0d52 0x167465081b10896) (w 0x1e743cd87a11526 0x2d4c15e87870f46 0x18b2225c07d020a 0x31342ce87790c36)) (q (w 0x275432c8d490446 0xd341588da318fa 0x6cc5118aa90732 0x1b0c5854499948a) (w 0x395c04283f50876 0x368c63e8da90772 0x3f415f84b51bd2 0x12460484bf04aa))) (q (q (w 0x126452284b906f6 0x241c29883ba8933 0x229c48a8861121a 0x95403d84bf1b12) (w 0xf415880fd014e 0x3403684990d7a 0x6cc25c82cb171a 0x245465288608777)) (q (w 0x22f4549884e8933 0x12fc45a88b70f6a 0xeec274c4e90932 0xdec024844b0366) (w 0xaf45a981050972 0xf3425c82d28777 0x38cc0d984e90366 0x12e45a982bd0776)))) (q (q (q (w 0x1f41bd8049020a 0xaf607e8c06820b 0x1e84169c6050f31 0x289a1ddc10500fa) (w 0x28cc4b9444b857e 0x2b7401e82b1001a 0x29140d982cb0896 0x9bc1bd80491a2a)) (q (w 0x1f1c0ce8bf689d3 0x17ac15e89548a0f 0xe4412d82690b2a 0x4140d9844b0556) (w 0xeec137837b0092 0x724158893c857b 0x13a415e844b8396 0x41406183bb0366))) (q (q (w 0x13a615f8b9a857b 0x75c37786050ce5 0xd344aa80fd060e 0x291427482b10722) (w 0xeec15e8105035e 0x221c00b87bc8b9f 0x31f44ea85410ffe 0x98427445f783aa)) (q (w 0x18b60d983950732 0x240447c8a930f7d 0x126430288fb10b2 0x6cc225862d0c72) (w 0xeec15e81050b9e 0xaf408280c2857b 0xc1c0f281d4820b 0x276c15ec0fd057e))))))) (q (q (q (q (q (q (w 0x1f43bf87e1148a 0x194c35443bb820a 0x34543f38a670ef2 0xeec3d2851106b6) (w 0xdec02483c50fca 0x363c08287d10fda 0x4160828d8b020a 0xca419287f50f2d)) (q (w 0xeee03e81050656 0x25c44b783df0031 0x28ac35787470ede 0x88c2ce8ddd0e7a) (w 0x264c29885390f36 0x1e043ca82f70aa6 0x1e5c12387a10f16 0x1e1c3d18329064a))) (q (q (w 0x41419583bb0f3a 0xcac3d082d300fa 0x1e84718807d020a 0x100403e81050656) (w 0x1e2c3bf87870f46 0x41419587950f02 0x24a43db410580fa 0x1f43d042d39572)) (q (w 0x3f436f8d868777 0x41419588f301d6 0xf7e08283bb0592 0x2a040af81570cf9) (w 0x18e407e8d870462 0xb1c5c6800d11e6 0xf7c08283bb0656 0xeee08282c901d6)))) (q (q (q (w 0xeec1efc2c90185 0x35c450d43bb820a 0x1e8419588f30f8e 0x41403e83bb033a) (w 0x180c164879e8777 0x1f603e83bb020a 0x2a02200c2c90209 0x361c225c23102ae)) (q (w 0x3ac477800d01fa 0x126619582c70c06 0x173e0f282110ac5 0x57c46583fb16b9) (w 0x8c429e8a81120a 0x3f41838d8703ca 0x3ac47787c5001a 0x2e3416486390c06))) (q (q (w 0xb2424c832b058e 0x1f45d0832b171a 0xdec02481050776 0x14f60d9874a87f7) (w 0xfee1fd84010185 0x10061b581af0721 0x2b8c1958b8d0931 0xfec1dd82c9033a)) (q (w 0xb24061810500fa 0x1f60828d97020a 0x37c2082ca671191 0xeee2da85b30852) (w 0x241a1fdc5391325 0xf9402144998c0a 0x28021f2c0a7015a 0x3542316c63906e6))))) (q (q (q (q (w 0x9ac6eb4673842e 0x1aa628f8d628cfb 0x26fa36fc54d19d5 0x55c20b46ef8536) (w 0x1d161b98bc2882f 0x1c3212ac2550de1 0x34ac50e470d855e 0x1e2e2a289468e97)) (q (w 0x1122128c1bb04a1 0x151c20d44498a8e 0x5e0ce80168837 0x942386c36f0e19) (w 0x34ac50f42518a92 0x1fd60ce8e388f2b 0x1ffe5a6802d1835 0x3522414c25f03a9))) (q (q (w 0xac4637439f873e 0x24f63298340909f 0x27324a3c59d11ad 0xb2c66b497380fa) (w 0x35224c9c4f309de 0x150c65349bf86e6 0x16746ee897112de 0x25be46e87fd11ae)) (q (w 0x27824b8c2691a8d 0x7ac69c49e183ba 0x284e3028dc29403 0xe5250ec329074d) (w 0x152c6ab8a03064a 0x280e14c829f1402 0x6c1538a7d1b61 0xa9400d416382c6)))) (q (q (q (w 0x289e2808528943f 0x2702549c6051201 0x33cc63d49c186e6 0x280e50181eb072e) (w 0x1ee2560c32b19f1 0x181446e4add8332 0x6c03e8b1191aa 0x2cde1dc8b36967f)) (q (w 0x23725a9c60511f5 0x181446a4b8d97ee 0x6c03e88de9743 0x2fde117827e9787) (w 0xe4a600c1cb1c31 0x27046e14c078532 0x6c03e88dc9813 0x6c03e8c4e9837))) (q (q (w 0x31be23084ee989f 0x297427d8a2507de 0xd6c09f859d0d92 0x1ee442987dd11ae) (w 0x31ee09f83408d93 0x1b2446c4c8386b6 0xa7c65f46c991be 0x33cc4b54c998652)) (q (w 0x2d1625c8b44993f 0x2fea650cdcd0325 0x18b46e08bfb864a 0x306e6278c1a994b) (w 0x1e4c627c32b0731 0x338e3b48ac2994f 0x2c2a4c9c4611326 0x2ed2675c6811346)))))) (q (q (q (q (q (w 0x333c13e4cf58ada 0x33e614f8398999f 0x140c666899f19b1 0x36ac3ed499f8286) (w 0x33ac70a4d2d9b6e 0x350e1648c1a9a63 0x226464189a51c29 0x14e44c988bf1aa3)) (q (w 0x214c31c86c90f72 0x2cfc3ee81971786 0x1f431b89731836 0x354e0d88d430036) (w 0x1e4c45f81991aa1 0x1ee429c84751326 0x1f745e188530d92 0x18e459f8c1b1aa6))) (q (q (w 0x6c03e863712e6 0x196c0344d519a86 0xa2412b872b0826 0x16344b7853506b2) (w 0x29944e38a211bba 0x88c2ce86810d0a 0x37340ca406991ae 0x1cdc1f38ac884af)) (q (w 0x13cc1f7805f1032 0x53445f846114d2 0x328412b81390316 0x34022806d00d2) (w 0x6c06f810101fe 0x154c2f0885311a6 0x236446b859d02d6 0xafc52281d480d3)))) (q (q (q (w 0x1a40b5c30703ca 0x2ff45e3406991a6 0x29142dc8a290756 0x3452c8cc90cfa) (w 0x234c31c810101fe 0x11d40b5807d0a72 0x234c5e18d5100d2 0x2cfc60d8d530fba)) (q (w 0x1f431b89730c72 0x7e2034cd430036 0x3fc00683e500b6 0xca419583250202) (w 0x9b421485b282d7 0x84c1f280b1048a 0xf1c67085668317 0x5ac0c58b5703de))) (q (q (w 0xfec1c486c900ea 0xe3419583291a42 0x306c59f8d5300d2 0x6c03e897311a6) (w 0x1a631b86391a86 0x1a520b5c22b03a9 0x378a0c5ccbf0576 0xe3469182138456)) (q (w 0xf7c2d1854b0316 0x62e03486370c72 0x3202122c2a500d1 0xafc00686ef0bee) (w 0x6c466081dd0596 0xe442e081970186 0x62e0c58069048a 0x32ba122c1dd19e5))))) (q (q (q (q (w 0x95e6cf827f1672 0x13a2144c0870b4d 0x30c165800d0dde 0xe2c2e08cc103ba) (w 0x2c4403486370316 0x1a41528cbe8317 0xc04679418b8316 0x62c1c68069001a)) (q (w 0xe2606182cb0c6e 0xfee13f825d07c9 0xe340348d790711 0x14fa1c4c6370316) (w 0x9f4691822f0596 0xe24500838d03d6 0x18e40c5832900d2 0xa046798d3b0c6e))) (q (q (w 0x1a41c4838d03d6 0x1fba034c6370316 0x6ac3e9418b8bd6 0x18ec31b438984ce) (w 0x217a23ac0690827 0x33c5aa44e986aa 0x17062808a668b4f 0x25322fbc4470869)) (q (w 0x2ecc2e446c98db6 0x1c9431086c892df 0x1886147852d12de 0x188c2e4864f1299) (w 0x4b2327c28f0c3e 0x1f4a364c0d5035a 0x12c437849739706 0x5fa564c4b9097e)))) (q (q (q (w 0xfcc4354b3f835a 0x6a40d187a487e7 0x68c3eb41a992e6 0x68c3f1497390ce) (w 0x352c4334b8390e6 0xd0a5d9c87510d6 0x2a143004bc39c46 0x10d25fecc271ac2)) (q (w 0x30944aa470b8e16 0x1faa650c0cd018a 0x21c5ef4caf8346 0x338630288c49993) (w 0x14046a8c3550ba1 0x181443989011aa7 0xf7e1ef80691156 0x9f2122c2a30489))) (q (q (w 0x16b45594d5d83ba 0xf7e1ef8ce09567 0x25526b1c6b31be5 0xf7c06184f308c2) (w 0x21cc6a889009adf 0x35e64558d758c0a 0x1a46b784fb0592 0x1041f64d6f8186)) (q (w 0x167c46240418af6 0x264a2bdc6051af2 0x2554164800d02b2 0x30c29d83df0196) (w 0x12143b8459f9ade 0x1184277851d075a 0x5642cb85ab12aa 0x35bc006806300c2)))))))) (q (q (q (q (q (q (w 0xf7c061859f08ea 0x1f5a1efcd6f1942 0x2e0a28ec7e519b2 0xf7c034859f8c0a) (w 0x264e3b4851687bf 0x1f863f081a310e1 0x32864d183551029 0xd0207fc0ff1b89)) (q (w 0x8340b54d6f8d8e 0x1eb26bcc2810506 0x1ffa6c4c35506c6 0xa1467947ff8012) (w 0x36461ff84ee9b1f 0x1c8e3b9854d0e45 0x2a723b9c4631285 0x320c42649439b22))) (q (q (w 0xf326c8c7d70f66 0x29e459143cd95fe 0x2a7253cc7691586 0x26ca22fc3b108be) (w 0xd6c72d4c399872 0x1c2c66c4d9784e2 0xc5618a882c8e17 0x24244548cd9119d)) (q (w 0x41608288c69b4f 0x1a3268ecd1d0bb9 0x9242a4870103fa 0x11cc22c8b710e3a) (w 0x12d22a4c3830c5e 0x1382346c02d0052 0x181444f4701829a 0xd545af489f914e)))) (q (q (q (w 0x36bc40987dc9b63 0x204e41b88d70f26 0x1f4c3f58db10efd 0x2a526dfc7dd1b63) (w 0x184c47c4dcd81ca 0x184c4624dd7907e 0x18244834ddb906a 0x25cc44c4ddd907e)) (q (w 0x235c0d1887492e7 0x37be0d1886a9bd3 0x1e4a385c14d0e15 0x1de26f8c86d033e) (w 0xd542d7893d927a 0x1f5c44b8867029a 0x2c344d58a668b5f 0x235c6d787dd06aa))) (q (q (w 0x37ce43688d9117e 0x2cb2704c7131add 0x1f6a596c59d06aa 0x37a43f24def9bde) (w 0x1ec390801a9c1b 0x296c4ab8e150b1a 0x2c3438a87110d12 0x235c6d787dd0b3a)) (q (w 0x3362390c8d9117e 0x299c4db4e17933a 0x37aa70cc99d0ede 0x1f4a70dc3f51b6e) (w 0x389e3d787890332 0x1df2714c2230035 0xd6c6f54e31833e 0x14ba0a1c3f50286))))) (q (q (q (q (w 0x14be5948877088e 0x23a423985a10bf5 0x346c31881fd1006 0xd5438e8b6114ce) (w 0x299c2ce876083fb 0x137c29781fd10ee 0x1c9436d8cd907ea 0x271c38c8a2b133a)) (q (w 0x4120fec5290e36 0x1dda082c86b06aa 0x414223847396b2 0x16bc454452f9192) (w 0x2c346a987d28b43 0x1c644ce83f503fa 0x2e42a441fd8a52 0x24a438083550686))) (q (q (w 0x1f944008875029a 0x194c4ce89c703fa 0x1c6438d86db0d12 0x299a0fec5290e4a) (w 0x68c3f3844708e6 0x111c5bf447386aa 0xfd423988770fa6 0x7f629781fd1c1a)) (q (w 0x11ce4648df70fcd 0x26741fa876119b1 0x88c0a145499456 0x16be1118e1a8287) (w 0x17ee6e980e51241 0x1d861d583ad0a2d 0x229a400c6131201 0x277a594c8990ba2)))) (q (q (q (w 0x2d665b886d31942 0xc4465086d316c1 0x1dbc70b89068623 0x166c31889e90ba2) (w 0xc4414285dd029a 0xd5427d8b5913be 0xd0432886c68623 0xc4421e89df029a)) (q (w 0x1faa188c35509f6 0x1a02328c7dd1aa6 0x2ca470a8b599942 0x34725bfc3550ca2) (w 0x2dfc00d82a903d6 0x326a9c33909f6 0xa0467984b3005a 0xaa465f81eb0606))) (q (q (w 0x12045bf82cb0036 0x13ec6a984270a2e 0x109c2168a7496ff 0x1da428b83b314eb) (w 0xc445bf8d538a76 0x174446643118ec2 0xd5418888bf16ff 0x186c170431189f6)) (q (w 0xaa42ee859b0c56 0x6c21e843f0886 0x1dbc70a852b0a52 0x1c544ce86890e32) (w 0x1f4c43a814d19b2 0x21ac433886510da 0x178427d831110de 0xa046798d3c8623)))))) (q (q (q (q (w 0xaa44ef8dd383d6 0x386e02386369c2f 0xc443ee83891c2e 0x38267048cd89c2f) (w 0x38ce27d8de9029a 0x10b42ee82a91c35 0x14ec3b48517084e 0x38cc3ee8e170712)) (q (w 0x385e1aa831112e6 0x386e1548dd313c9 0x386c719cb0b0035 0x194c3e687d310ea) (w 0x1f4c0a68cd90e2a 0x385c27d887512e6 0x37bc45f4e178622 0xc461888e171c37))) (q (q (w 0x207429c842d1325 0x166c49e86309327 0x247470a493d89f6 0xaa45b8801b0da2) (w 0x2f0400d4e17850a 0x1d2c10a820b1982 0x227c4b08e170bb2 0x2d825e0c14d06aa)) (q (w 0x2f024bfc34112fe 0x264c328814d127a 0x362a49ec3550622 0x2c425e0c3111326) (w 0x264c49e8bc10346 0x264c3e6493d8622 0x1d7a188c93d0622 0xd545bf475f884e)))) (q (q (q (w 0x24f645f886b1bde 0x36d2188c4fb0622 0x235a5bfc1eb16ae 0x241a5e0c14d1c12) (w 0x2ca45e085d11c12 0x19461aa8651029a 0x10ec03d82211901 0x145c38884270df2)) (q (w 0x114c24083b909be 0xafc25884b50d7a 0x36fc1fa89df01fa 0x25cc0cb85190fca) (w 0x2dfa594c4fb0ca2 0x23546dfc01b0552 0x27a430282230eb6 0x68c1fa8deb11ba))) (w 0x25cc5948de9029a 0x194627d83550ca2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(11,309515236545801054767083151389),(12,411078048925814595148352666896638757109794),(13,1425454),(32,596752388752168830615831494825),(35,14966702233),(36,1004403328727646255),(38,747805852612901954708832616486),(52,14899749047),(62,106115153797167),(64,157783945601050),(93,1094504467595583690),(94,15532527819528014561299),(96,8117414157133615882380),(97,1982694),(117,1982678),(119,123617277192009961460531234),(127,73450656243292862095245459),(130,7707909931336695836263705259753531),(157,1058470170803527819),(161,309517351981630540618521763869),(177,77380144655275140125556782),(178,119859250954395),(179,2629943),(181,8412557569709665771688),(182,68915892990005414580166809),(183,1040432130579177622),(184,517249969260297448407461202620828797698114),(197,73450766959789951809937543),(212,105563586043937),(213,83569393803297),(227,14905419600110310195234),(236,77680199151151828942987318),(237,10847144912192706764806),(239,96768768680071),(252,465519862336850895076083253388),(254,2676407964344470192688414354987315286564790331),(259,127008761127081),(263,594274090083935937877033205900),(265,6899915550115562381485),(270,17248731222),(271,1085496717779533997),(272,8892267487368991449230),(275,10994520702001000833034),(276,10994736881380184383498),(290,1085468127255666827),(295,212523165492200682788326650029407069528578917757329434),(296,37783396502000237560561704),(298,117660227706966),(299,73450324183863695800156299),(307,864774697848676383),(312,12215091228),(313,117570471193471488694116358),(324,129204428857483),(350,601708682971461231134605934745),(360,123615100291544634567647238),(361,86446239585456102966550550),(365,819708462857895969),(366,42885316059195),(368,517249969341432039186687935647780430217282),(369,15643361425051582111764),(376,8043618117555973234715),(377,121508719665298),(380,23878388113937700028153887),(392,42540225087404895419675157741576364091),(394,864791194214334521),(397,7674566196924746129544),(414,52780920709179),(430,15772074014),(443,8043618171433854951451),(444,105565801291932),(448,1058470169930997930),(452,105563317608481),(455,16107069552),(463,117659825176744),(466,1044962120432017577),(467,133052987965608),(468,14794739153262386675778),(477,1080994218401595534),(478,77380144830934219975164077),(479,12027736550504451858438),(482,133606435250206),(486,8929264587446643253417),(494,1094502817254269129),(495,8486502173637977514081),(498,53198934889711962890010758),(499,1094495120404390089),(505,8043645193034236928064),(507,2028466290842674116885172300431366),(508,20771479611373918284407259527203119136),(509,435807790716392139002920157318),(512,7121285486749087408281),(521,16107946176),(522,1085473625619234989),(523,102815948316811),(524,8117414164280642871450),(525,307042076882487431396084695084),(526,67404735715483278746853409),(538,12322906976431257542726),(548,277331515939561726010775109666),(549,869297544030822539),(554,57491443542417847953778846112267059206),(556,12470512451469814947858),(559,8966171584196203208917),(564,8892398125847945208020),(565,599233709365916789913845137612),(569,856727050777944906106353082427),(570,16107946167),(571,2914887322415409610766),(572,279803768576604364068803043350),(574,309514329630138465305336471574),(579,133605831155925),(584,73752592532275843088703636),(588,15704342631),(590,29319845736439718850330655),(594,981886981669904411),(609,14362542169),(628,8929061869933241573437),(630,1004408832125116573),(643,837755300651737119),(645,123314123386407213708361757),(647,8966176089993846939782),(652,14832844956),(653,279807093454708262015361998880),(654,12766200791903456444442),(658,8191327264457341984921),(663,326709956585018334067782743625183737274427),(665,194620672491619),(666,194621209362531),(667,37781330205429361757511722),(669,15705358563),(670,1153027619828342937),(671,16242262243),(676,1022571117394871315027036971067),(695,126458468679770),(696,13577348635934797078569),(697,62481017768964913116192491671568973864),(698,13282196222757367775272),(701,69521278273050706067595296),(702,131957033582792),(703,128108541313192),(704,131957033337000),(719,1035933475532447777),(720,72544183234994524610215995),(721,1080990919330029743),(722,6863017558368784269427),(723,8929174493463661822102),(724,13429788193594314162220),(727,386269634417324117662334672943),(729,131957302051020),(730,131957302050988),(731,130307833036972),(732,131957301805228),(734,12987034802380415344672),(735,6936696433977169445003),(736,114852565058373787260248124),(738,172634801659930),(741,7896044218846057586715),(742,15906709713),(743,1040455771018895529),(744,37783396411922745173442592),(753,14631485530),(760,264946977058585738679398146062),(763,100949475383920686996774982),(765,19647258425742143007178777),(766,13724936103172250435636),(768,16443408564),(779,15053083658781287170102),(782,1026919682966642856),(784,299615645240530850851462701088),(786,7708187196958688130282974519984208),(787,1020099166546597742856454406176),(788,106394327103728035731988512),(790,1085473624679514269),(793,8458074324795364698291946002014234),(798,14351864145614343323654),(799,1860046026913366058),(800,14499438098204019736582),(801,85772108308513),(802,14315123789751604543522),(803,14942159955973048975366),(804,15089733908562725388294),(805,15089887040847405711394),(806,3449143),(807,36574175408367542557073440),(808,22199243675300697008140781222196929084366904631355),(809,3547451),(810,309519165923766794971811274812),(812,1080962878159519856),(813,3318029),(814,14499591230488700059682),(815,6510814431904284138174343830298638),(816,3318037),(817,3350805),(818,10293733599277256081474),(819,118477903405421912725274630),(821,3318039),(823,3449113),(824,3547417),(825,128103306305670),(826,3318043),(827,11806479192865420779552),(828,3416349),(829,6494015110253986824332),(830,16108069005),(831,3023135),(835,1292559484488826894),(836,3547423),(837,14647165183078376472610),(838,999917878961627271),(839,14499591248083033849922),(840,14757935753601934344246),(841,14905509706191610757174),(842,1026926829993599151),(843,3186983),(845,3350823),(846,3186987),(847,132506722107585),(848,3350827),(849,3187043),(850,195614173281016867888986054670),(852,1094495120471548039),(853,3481903),(855,3547439),(857,11806479223652350337056),(859,3350833),(860,3187015),(861,1753212),(862,7969817691493806317718),(864,3383611),(865,2744635),(868,6789108968389319221384),(869,2515266397298923014271456770277404),(870,3350845),(871,981896331680506002),(875,37783396411907901430693917),(877,3547457),(878,133602944827526),(879,1094502817254269082),(880,8670969634721742938251),(881,8560118009301034123417),(882,3318105),(883,14942313105852063088706),(884,15052993570294320398402),(885,131957033410728),(886,1085496717980950733),(887,11745468555),(888,117660630597718),(889,131956831314032),(890,3023183),(892,3481935),(893,3514703),(895,282280555275775397087943393298),(896,12765561280206010277919),(897,8412584596255030968477),(899,2434136767347830231678982132613144),(900,96722920708922994317451296),(901,264946977058590268120166260767),(902,1085496715363328157),(903,2842911),(905,3514715),(907,229252201406490),(910,114859759342597481028821024),(912,39881586497194923089334035753361432608),(913,77380144839948565787279560),(915,1414199008578461725),(916,102266997760146),(921,117269494144196338226946082),(922,37783101309053563100954672),(923,32644945066125572801159182),(924,264948790484262715057731133471),(928,942176),(930,122608499925149),(932,1053944579265749130),(933,9445818463007295275176),(934,29319698112943136233275424),(935,8966117539351138853014),(937,3383667),(938,3416435),(940,53332555817038),(941,8966117537701804040339),(942,11806208973589243494429),(943,1153054010590732464),(944,14832845001),(945,101167351906343),(946,1982551),(947,3449209),(948,133605831188693),(949,1508723469435748366),(950,23879015370781403396653070),(952,8486502191785355919560),(953,8191345281056015605907),(957,7674768884197953224840),(961,986406530055225478),(965,297137347494716228791800496162),(970,9445818454760085913776),(971,810742502202212376),(979,1982560),(980,29319698112917294823981078),(984,792721504743784529),(989,1753166),(998,15436611648),(1008,125906967076897),(1015,8523395679382683443335),(1018,3579078221848289452046),(1020,37783396411922745173213213),(1023,73148203422956718444896391),(1024,15436054583),(1030,1292599068115558426),(1033,4746623644123352340063695841746976),(1034,1414180314800414751),(1036,1026942225773822109),(1037,127008761258150),(1038,8966180598543021744346),(1039,8523395679932774531207),(1040,29319845686869884500394006),(1041,846779546028187787),(1043,14020088496554242351149),(1044,1067478468093370536),(1049,297133115405765828850150015007),(1063,1153027619761234080),(1098,140750441783453),(1103,1884238),(1109,15436562490),(1111,309517351944682983435171766286),(1113,1040455773099180175),(1150,16242229369),(1163,13429788191944845393964),(1164,12322934001327489499206),(1165,125359158403281),(1166,3383583),(1167,2629919),(1168,1445673074652561430),(1169,126454038577241),(1170,19647258394225192691040270),(1171,131951596798041),(1172,10551947470165694996502),(1173,86446239720597631254667286),(1174,1292568830941724704),(1175,837722313356206107),(1176,119310770569368),(1177,1094503917638443206),(1178,1026940026482163865),(1179,3383599),(1180,39216688545572550453213186462837874828),(1181,1589788262728417302),(1182,8043645175991471128635),(1183,8855477612254001168582),(1184,1026940026280878283),(1185,8634076146574324023435),(1186,584376615431939793531317059724),(1187,1053911039865626720),(1188,47152571513936122149871648),(1189,309519165923712734181814820878),(1190,11806425149669892284448),(1191,14206428078128464511811598),(1192,68916963040788673358667911),(1193,15436791929),(1194,1884374),(1195,10551947470165694996494),(1196,86441775180659589822799886),(1197,172633727926331),(1198,1491031),(1199,1753270),(1200,1884342),(1201,8191345281055142830219),(1202,11142315338119512449038),(1203,133603213262982),(1204,1058470721632542810),(1205,118209782145162),(1206,539769061058762446553242501160),(1207,34155991763778153507848224),(1208,8855504637700055998634),(1209,12885540897),(1210,999917328803635350),(1211,5192871328605970353592600214986842),(1212,1062978716085379211),(1213,10551974489564368805902),(1214,102266998014098),(1215,37781330209935160944885786),(1216,132506453704913),(1217,37782510824073876493123615),(1218,1044962122311065775),(1219,19647258394216945615552526),(1220,1026926830329102489),(1221,14362574876),(1222,1292586425543950368),(1223,3514721),(1224,2892097),(1225,1094503917571252442),(1226,24181431311148993462222862),(1227,16242311280),(1228,309517654397557380915957006361),(1229,120407060603014),(1230,3383643),(1231,279806791223248854758038175773),(1232,1049464069583937707),(1233,3416379),(1234,2580767),(1235,707150362641645626),(1236,102814874558598),(1237,3121499),(1238,1053962166686457949),(1239,8928926761944420720733),(1240,1040432131049119914),(1241,1094495120471548102),(1242,19647258394225192422604814),(1243,16107618416),(1244,1491022),(1245,963870386218524806),(1246,117660630564928),(1247,7121294491748782022776),(1248,9445602256686251507869),(1249,4462605538907061055616509398958228),(1250,122407096840658888262115334),(1251,3416445),(1252,3514655),(1253,36269877760486248263516184),(1254,1753184),(1255,29319845722916825407553568),(1256,963869287847886934),(1257,14315123807345938333762),(1258,98967590600828),(1259,14362820666),(1260,77380144839949113395347625),(1261,1753118),(1262,450590),(1263,1490974),(1264,8670811988390934077609),(1265,16241918016),(1266,12886392896),(1267,16107880560),(1268,1491040),(1269,10403004550),(1270,1085473625686343855),(1271,1094504467595583658),(1272,1040432131049119886),(1273,8892371081157080899726),(1274,3383631),(1275,2892111),(1276,29319698112943135964528654),(1277,3416411),(1278,2744607),(1279,702630266581557309),(1280,8855477611151603654824),(1281,5192891140484368323577303388250272),(1282,1876182),(1283,1044962120432017583),(1284,1040432130981970062),(1285,85766269542459),(1286,96768768655375),(1287,1053928081825734717),(1288,19647110820264355939139598),(1289,1035926881885814905),(1290,981870487116439579),(1291,16309330130),(1292,23878056036510077672480790),(1293,869297544769175709),(1294,8929093428120613453996),(1295,12953460782),(1296,3481969),(1297,1153027619626918041),(1298,14631010397),(1299,12987070831177367224352),(1300,131957301846188),(1301,3383659),(1302,11585037196439035699226),(1303,94905289007684416478355482),(1304,101717040799896),(1305,792727553399939208),(1306,37783211921949166198521888),(1307,65289669010057027776749704),(1308,122608499892377),(1309,2398346977999235317786),(1310,58337054090517623562469515),(1311,2028404384168011861222355525255174),(1312,2170465435547780508135207559380998),(1313,11142315338119445266446),(1314,106115221528733),(1315,579425760714622238660811366566),(1316,121510196510876),(1317,10551893420373096783894),(1318,1445688469694529562),(1319,837765196256469035),(1320,13577312604388730871887),(1321,14631223386),(1322,129207784136843),(1323,1153027620096827549),(1324,129207784038539),(1325,3481963),(1326,32644945066126123295170586),(1327,1418692713071067178),(1328,103915594293390),(1329,109411771653779054783848495),(1330,3416427),(1331,14020088508102268911676),(1332,1094495120404332698),(1333,13577366650333239574576),(1334,7084252354570109820987),(1335,999917328870465671),(1336,1026942225639637192),(1337,68916963067816319242608790),(1338,77380144821933068638593224),(1339,105565532823704),(1340,73451099037215374874222792),(1341,71635164107590728847581198),(1342,1153027619627073696),(1343,77378373745325516652806296),(1344,869297544030929050),(1345,4612172457219889520669),(1346,8966135555399117086874),(1347,999917328870744214),(1348,995408229403050120),(1349,9445818439364976697501),(1350,1292586425544015904),(1351,12987588775371487281184),(1352,999919527894032538),(1353,15436054649),(1354,264946977058585753522872246294),(1355,2292177233700854658721241505202207),(1356,1099011915513651410),(1357,1292566082363932698),(1358,8634076146574324023500),(1359,11806479192865420607517),(1360,601708681643106455508897849408),(1361,279806791223253364956681854990),(1362,13356005721448725102666),(1363,109412682498185),(1364,9445602263833815261337),(1365,104576031414278396255133725),(1366,13023964301730452537376),(1367,32342381650910976496230442),(1368,69823878608786598065922194),(1369,9445818462457539453101),(1370,1292586425275514912),(1371,29319698112917294823981070),(1372,10551803340134145040406),(1373,62871522110316105037971596),(1374,12765709902292852490266),(1375,1562802403186245664),(1376,9445602261084432236697),(1377,133605831114962),(1378,7453250304037310546059),(1379,1053910488633172043),(1380,549708853132626086393535012953),(1381,8855477612254001168455),(1382,1085494518957400233),(1383,12987052816778052313120),(1384,12987052816778924392473),(1385,37783211944482009621430304),(1386,1873550777474809888),(1387,8670987639222433071242),(1388,69521204589670402100478086),(1389,117570471175457090184601610),(1390,702614320642777113),(1391,126456052252696),(1392,6789122479188201341063),(1393,133051376934940),(1394,10552519497143533436942),(1395,9003105606937009897652),(1396,132504104665245),(1397,8966176092744169717970),(1398,10469695516),(1399,85769960824925),(1400,999917878962176135),(1401,1414199006430732314),(1402,309519165923820841466545766479),(1403,1562802403186180128),(1404,1058448728514674823),(1405,824256049930616982),(1406,1855536378965262368),(1407,1040455771153162409),(1408,936845488912662561),(1409,8043649714780571410522),(1410,37783396483989137116569680),(1411,1044962122311319752),(1412,1855536378965327952),(1413,11585037213481465929759),(1414,12765561280205473407007),(1415,67103316043442197450244279),(1416,1884256),(1417,8191340772507713495179),(1418,1062978719844090060),(1419,633891798155465475254576693396),(1420,103915527168138),(1421,10134569094),(1422,1026926830597505181),(1423,11806461178467179560985),(1424,104576695564619044209549341),(1425,1080993118353596618),(1426,8523395679382683172999),(1427,1292601820317450300),(1429,14362787894),(1430,106692315775975039995224123),(1431,132504104698013),(1432,60147454136610015368790030),(1433,37782916796570231252451357),(1434,8966198612941531087050),(1435,999917878961037335),(1436,792729753094414482),(1437,1153054011597390017),(1438,119859250946183),(1439,6936682921528952782988),(1440,13577366650333239771216),(1441,6863008500583537827867),(1442,999917324843294803),(1443,34155991687204313848217632),(1444,12765709898993713274909),(1445,999917328870326343),(1446,999917328870269063),(1447,8560329705972183711912),(1448,7121276478999942758446),(1449,131956831363184),(1450,8929061901822569136274),(1451,8523395679932774801543),(1452,10588994098294845562911),(1453,104576031436796394391986205),(1454,1982542),(1455,4464548965583463874585),(1456,11806479192865622130720),(1457,11806353092076122865689),(1458,594281042735798510523736809672),(1459,8966203116541158547657),(1460,68625898512183373512982781257176440906),(1461,8966117539901095518355),(1462,132504104640687),(1463,1085494518957662409),(1464,11806479192865622065184),(1465,15436914809),(1466,8929070911221921120426),(1467,127006881423459),(1468,1153054011597332656),(1469,37783396411922195417628704),(1470,1040455773166428295),(1471,571995401502796113302129074322),(1472,86446239720557494717898774),(1473,1035933474257379361),(1474,58656688543796504466204228305073856586),(1475,10551785325185745502233),(1476,1067475172176052429),(1477,999917328870719511),(1478,837755300651204639),(1479,2974049),(1480,68916963058805820916039834),(1481,111225787599529900205940815),(1482,1058456975657246874),(1483,6494033124652764741768),(1484,9445602263284059603117),(1485,126455918198952),(1486,1085496168560468137),(1487,68916963058801972490772634),(1488,15436030048),(1489,123616834470152191827386402),(1490,1026942225639629000),(1491,15975290227836303171606),(1492,8966117539350199099539),(1493,14564376781),(1494,128107669012692),(1495,103916332564626),(1496,1630397080533745738),(1497,104580717454782197068726298),(1498,34156139369260888915304480),(1499,1089990971155439762),(1500,279805884528888647386187292704),(1501,1562782060006162458),(1502,2974031),(1503,264946977058585738679398121486),(1504,579384955999839500316367609887),(1505,777497073694638756173210673178),(1506,66196547657538609962229900),(1507,73451099037217024275710150),(1508,8191327264457341853834),(1509,11806208973589042167833),(1510,122105197422654854925770786),(1511,102266796187706),(1512,819754099772031030),(1513,100065759207481),(1514,4503227309701703537517790568382478),(1515,1094503917571096746),(1516,100059182391311),(1517,1153054011597389999),(1518,96768768655495),(1519,132502896590990),(1520,1094503917571219669),(1521,72846377854976078946623630),(1522,1085463729074946190),(1523,8633913992245169733770),(1524,1153027620095795233),(1525,1044962122311000233),(1526,1585388571379564576),(1527,29319845736440270149992480),(1528,1058470171877130378),(1529,34155733468823776722681870),(1530,100059182276633),(1531,1058442681200779406),(1532,1058465771280498856),(1533,9445602261084834889885),(1534,8966135555399117103258),(1535,7121294492848293650486),(1536,8929061902373466005673),(1537,1080963972637270070),(1538,1040428282691272873),(1539,9445602263833815408813),(1540,5192866369290211315951647549792358),(1541,1855536378965327904),(1542,12482723895),(1543,869296444452053046),(1544,10551947455322220896270),(1545,55617266144289887205113992),(1546,10469998625),(1547,69823878784448976383066262),(1548,19647258443765338347929626),(1549,133053860470958),(1550,10551803340134145040398),(1551,8966135548799832473746),(1552,8966176092743229816966),(1553,8486502191235264069775),(1554,8486502191235264069766),(1555,1094498968963571893),(1556,16616688737389691836617105506075492358),(1557,73450582456316567458594962),(1558,1040432681274695830),(1559,9445818460804648116395),(1560,8523413684433464967302),(1561,1085495067505336496),(1562,77680605186706277886165128),(1563,1040450824424702118),(1564,601708682971479263127449272524),(1565,981886983817895994),(1566,119854821285981),(1567,8855495625550381531290),(1568,3947873480190233722894),(1569,127008760782983),(1570,8523395679932774949014),(1571,77379960255390046976081978),(1572,10201489432),(1573,1040455769877831815),(1574,238048294428714),(1575,9445602261084499345561),(1576,584376614251204040031361687691),(1577,129207784546474),(1578,131956832125040),(1579,126456723587136),(1580,15436529742),(1581,15436529760),(1582,131956831862896),(1583,133605831155922),(1584,15436791990),(1585,963823652342865945),(1586,102265051004955),(1587,14020088512500382638140),(1588,12987070831177165439005),(1589,160949132097932079029763121166),(1590,1085496717980573866),(1591,8966117539901095993546),(1592,7674638253419138211976),(1593,12322934001327489499150),(1594,105557411618831),(1595,1089968428347703360),(1596,1089970077414260850),(1597,1414163272302845981),(1598,837768498281513018),(1599,1562793056464879630),(1600,98967590600734),(1601,1414199006430748701),(1602,846779546095444138),(1603,846779546095444141),(1604,9445602261084432310432),(1605,864790096045736000),(1606,9445818461907917865132),(1607,12886417575),(1608,1040455773099180166),(1609,1094503917571063974),(1610,1094503917638443174),(1611,1053944579802652841),(1612,1040437629077020841),(1613,6862977020473640075402),(1614,833262149740863630),(1615,7932924207195684651159),(1616,15385147557459328983071),(1617,981868288160776281),(1618,633898145016013945709538812000),(1619,77378373722804218638368792),(1620,12322906976431257542670),(1621,8634076146023963771018),(1622,119857237205085),(1623,65977207758881),(1624,96768768688267),(1625,102816149790859),(1626,8670987648018593210506),(1627,1053911039865626654),(1628,67103352950441142543122578),(1629,1445705512192008223),(1630,96768768532615),(1631,1040432681274704047),(1632,828762948562706598),(1633,1085496717980590253),(1634,8191345281055142944907),(1635,8670969634721742692491),(1636,132502896590987),(1637,130303873360038),(1638,12987016787981905813536),(1639,8633913992795529773222),(1640,132503232192542),(1641,7969898751338826875028),(1642,7969898769480768733332),(1643,914332989407846546),(1644,12765628834750780792858),(1645,986374640459923590),(1646,8191345281055680061597),(1647,131957033476264),(1648,126458467917914),(1649,133605831188690),(1650,13355929156955920621615),(1651,119853277749278),(1652,1094503917571219657),(1653,10588913033501150142495),(1654,8597119583839509921932),(1655,1153027620096901295),(1656,128105386942614),(1657,96768768655499),(1658,299615645646426783814875996192),(1659,1491059),(1660,9445602261634188124320),(1661,869298643206905886),(1662,129208119345182),(1663,1004408832058065049),(1664,15771574302),(1665,128104850071694),(1666,8634098642579275219111),(1667,999914576467411037),(1668,869294795721678902),(1669,65288783476248604570755208),(1670,1053944575707963435),(1671,133606435217590),(1672,12987016787981637378080),(1673,279803768576604378913216659487),(1674,16175055041),(1675,102265051635847),(1676,37783211921949165929889821),(1677,14020088509750865256508),(1678,633898146528759559641084846246),(1679,9445602263833748349104),(1680,8412584594056745943208),(1681,1022423230701822124),(1682,119860794843274),(1683,83569393999950),(1684,15772459226),(1685,140753663467696),(1686,119857236893723),(1687,633898146602636606279203020967),(1688,32342123337929554871451679),(1689,601696894284332870733365559360),(1690,13356005721448725102634),(1691,792729752087707787),(1692,1080990919329906854),(1693,96217066496138),(1694,1094475326510194826),(1695,116010960470196),(1696,8707921672960638042284),(1697,106115422937262),(1698,824254950284607626),(1699,1080993118353195178),(1700,98967590600824),(1701,12765628834200420999194),(1702,13355924648408021327914),(1703,1058442681200779430),(1704,37783396411922745173434400),(1705,633898751250040901770193617096),(1706,17181663447),(1707,124806650757288),(1708,1026923531660001448),(1709,9445602263284059594925),(1710,824255500577489065),(1711,1058449279075877039),(1712,1099011914909573335),(1713,29231426707906249435325580566021436396928479019040),(1714,1012654900665982928595003260938),(1715,8191345281055143190685),(1716,981886981401468955),(1717,8670969634171383144587),(1718,68915671624569631903293594),(1719,235299515359258),(1720,1026926830463410353),(1721,1153027620096835741),(1722,69520318722554369413701664),(1723,18777373889419200718953653516160606242),(1724,68915671633582329186009230),(1725,68916963067816319242567830),(1726,102816082665614),(1727,8634121186418619629703),(1728,37782510941182860168790047),(1729,1080993118353236138),(1730,132502896558222),(1731,69823878640316744065187990),(1732,837755300987019325),(1733,1884190),(1734,942110),(1735,96218408640561),(1736,1414232548045725774),(1737,1040437628540108969),(1738,1711498158918041660),(1739,100066027610171),(1740,15436529694),(1741,133606165790750),(1742,127001244287006),(1743,1094495120404078731),(1744,10551929462364255281166),(1745,1053941280395296874),(1746,824254950418882710),(1747,12766200861174904094746),(1748,98967590600782),(1749,981870484633411611),(1750,86446239585456102966550542),(1751,119853948862539),(1752,58034047714703893999345694),(1753,96768768655403),(1754,792729752825905286),(1755,85768014356507),(1756,6862891406993494630427),(1757,100953939833753197487767566),(1758,14630674522),(1759,596756922592963301792552206382),(1760,98967590600800),(1761,1035926881885814886),(1762,8966144560948835467414),(1763,279803768724178316658479456278),(1764,12322780866295170981919),(1765,8191327264458146922630),(1766,2170445636063934492872013892542489),(1767,6442835983),(1768,11806425149670160719904),(1769,1094501715326402735),(1770,1157554312018534570),(1771,128658296979562),(1772,968358042658816138),(1773,126458468417626),(1774,15704965226),(1775,102266796671115),(1776,1153027620096827552),(1777,833266548190077098),(1778,999917878962176147),(1779,141301741445267),(1780,1053947873034772511),(1781,27808651491857247890653210),(1782,1067480117562171565),(1783,981890278393331745),(1784,864774697781567519),(1785,594281949061075163750039519291),(1786,1982646),(1787,104576031414278396255363103),(1788,19940732384038548716911702532657004598),(1789,129206173704365),(1790,32342344752912628957028366),(1791,117660629778465),(1792,122408351372412926619615298),(1793,11806461196059701379097),(1794,17248551025),(1795,1085494518957334697),(1797,123315045737123898500644930),(1798,128655746220065),(1799,1153054011261788336),(1800,2069018727022511956627962493747206),(1801,111234162421339913628229664),(1802,86441553765684210439553055),(1804,104883170108448320330104892),(1805,119859653066785),(1806,98967590600759),(1807,65973852037135),(1808,130304678666394),(1809,1053944579064004651),(1810,106115288629401),(1811,864776900563173409),(1812,95664692748331),(1813,8228117154419229171866),(1814,86441406191725022686732313),(1815,100617059377294),(1816,5756068733877083168796),(1817,11585338963454740357151),(1818,1876083),(1819,824254950418858126),(1821,132506453442737),(1822,136128068075627420567365118791552516448262),(1823,127008761061545),(1824,15369650290),(1826,12483739706),(1827,104576695564622343550132250),(1830,279803768724178326555694850080),(1832,102258474082319),(1833,65975060242491),(1834,117660630597696),(1835,981883686357368922),(1836,6491118844266153468700924303376398),(1837,1491068),(1838,1153027620029702304),(1839,103915392925792),(1840,837753100084912186),(1841,1035950524270952538),(1844,1094503917571096749),(1845,10551974491763392094230),(1851,68176231211033),(1852,83571206004825),(1856,1004386286297628761),(1860,8228184700713031303274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a594ce151b7d 0x1bbc21d8dbf810a 0x12d435e81d50772 0x65c1c480fd057e) (w 0x21cc5ab800d1652 0x1be44f286050eb6 0x336438a87110d12 0x21d443d814d07ea)) (q (w 0x21c4433886d0fa6 0x194631a84fb0ca2 0x362c0a68bbb0e01 0x165c10d87cd06aa) (w 0x120428b842d0842 0x19444c9877108a6 0xc4431a876109f6 0x35ca188c4fb127a))) (q (q (w 0x18e428c8b9d19f6 0x277c03e801b054e 0x338a328cd8b0fba 0x194418846bd8a62) (w 0x6c03d89f28ddf 0x1a2470a895713d2 0x226446b8cd90e2a 0x2443164701829a)) (q (w 0x32fc68e82811a42 0x21c65ff8b2e8ee3 0x22540d88a7d03a9 0x27ce31c88f3056e) (w 0xa9c0f58d2b0ee1 0x1824438807d0036 0xce427d870113e6 0x1c065ce86390a32)))) (q (q (q (w 0x1dc631c8ca513d1 0x1824438807d02c5 0x65c3b889f30c5a 0x18e428c8b9d0e02) (w 0x18b631c87611aa6 0x27b2377c3110dde 0x145c0bc87691a46 0xa9c559875f02c6)) (q (w 0x18e428c807d0036 0xc4458889610e03 0x2b62377c6ef1326 0x6a3b8c009018e) (w 0x18e428c807d1516 0x2e745818a5310e3 0x145a4f9c8bf0a32 0x27cc29d876914ea))) (q (q (w 0x27ce46186390ec2 0x12043b8897d15d1 0x14643808a750a2e 0x264c46186390ec2) (w 0xc4437788bf13e6 0x27c42bd43118672 0x6c15489151cb6 0x1a245728e1500f6)) (q (w 0x68c19c8da70e2a 0x1fb4467814d10fa 0x1bbe27d88df1152 0x1c0648086051229) (w 0xc4437789f39326 0x21c45ce8b1c8ddf 0x14643028e5b1202 0x21c648a88f711be))))) (q (q (q (q (w 0x21c447bc9931525 0xc463778311122a 0x12bc4fa83b90869 0x195453384530ede) (w 0x27a44db8ddd088e 0x377470c8df68ddf 0x111c582487193be 0x1f943f387eb0b3a)) (q (w 0x174438d86289517 0x7f45458ca10346 0x124c1aa85a11be6 0x7f22d0c4fb0bc2) (w 0x21d4223859d160a 0x219c436887710f6 0x178427d84930b42 0x288430f8b928b43))) (q (q (w 0x2334463852f0eea 0x22fc44b88c9020a 0x14be18884fb0b42 0x6c2d0c1b11405) (w 0x1a403e86298c6a 0x2a4e44c889f1372 0x80431288070f15 0x149c2e18a6b07ae)) (q (w 0x152438c87470ede 0xd6422385530b3a 0x25844db8ddd06ae 0x170e03486ef13d2) (w 0x1d1c2958be914d5 0x16741a685490e32 0x26dc6ee8871088e 0x6bc54746ef93d2)))) (q (q (q (w 0x6c38c8a03032e 0x11cc47d807d133a 0x298a239c33911b2 0x280c388801b14b6) (w 0x1f7446a8197161a 0x1c861fa83390e42 0x263c5868a8b0a4d 0x23ee3b78777133a)) (q (w 0x18ac30c861b15e9 0x1674390844711f6 0xfd4377860508e6 0x1e2a239c3391526) (w 0x29ac2aa820107a2 0x28841ab83591726 0x1c2c47d871114ce 0x201c4868447161a))) (q (q (w 0xfd423988dd0fd6 0x23e2100c3391526 0x1f4302801b0b42 0x1bbc10088d7120e) (w 0x146454985c30c6a 0x14bc188833909f6 0x1f431488c48403 0x22fc529860500d2)) (q (w 0x14bc10088cd0a32 0x15ea100c3110672 0xce430288d51706 0x68c38d8ccc86af) (w 0x243443d87eb1942 0x264c1ab88dd114e 0xd5e100831109f6 0x6c45fd8c891811)))))) (q (q (q (q (q (w 0xd6646a807d0036 0x2fec64489c103a9 0x23cc03e801b0362 0x18d41ac860511ba) (w 0x14644c9896100d2 0x2aa1abc20106ae 0xf8c203805f04ca 0xf042dc893307d6)) (q (w 0x29e4591842d0cfa 0x25a430288c5103a 0x33821acc8cd1186 0x8041ab88cd1326) (w 0x10fc22186fe8403 0xee45bb435788e2 0x288421a85891726 0x1dbc3ba89f51456))) (q (q (w 0xfd4533859d088e 0x14be063872888e7 0x15ee53389ab19b1 0x1a042d0c9a31029) (w 0x1c543298b0a8b87 0x371a30cc14d19b2 0x1f9a314c1a101ca 0x2bdc58646ef996e)) (q (w 0xfd43f687218346 0x237c4c984471212 0x21f446788a909f6 0x1c041888201121e) (w 0x3f472d47298402 0x6841dc87a3096a 0x1c6466687ed0e16 0x111c48483f516d2)))) (q (q (q (w 0x233c27d88df1326 0x8044548311121e 0x27523bac2010e02 0x1e8c4e08a391446) (w 0x2140cb81a10036 0x1be438c8437199a 0x369c1fa8711133a 0x111c31a88cf1212)) (q (w 0x1fb40a689f31152 0x1ca43ba851911be 0xc4410088cf121e 0x66c718420189f6) (w 0x7f60fe8df28623 0xd5444c89730ba1 0x310a394c8a710ce 0x1dd60068b4d0bd6))) (q (q (w 0xd542e88bc10fb9 0xb6e16d89e8902b 0x37ac0f582a91b65 0x53430c83f50036) (w 0x6a40ec7dd11ae 0xc1c61681d71882 0x2b4058807b0256 0x20740d187e519a2)) (q (w 0x65c16d80fd057e 0x182431d8355102a 0xaa40958b00902b 0x1c6400d8529185a) (w 0x3f4586899d0c32 0x21d43e9882d07ea 0x12e4304881510da 0x68c56a46198c76))))) (q (q (q (q (w 0x21ec46e87eb1942 0x1ca425c8619102b 0x10bc21384fb0c6e 0x121426b89930a2e) (w 0x13ec49e82010ec2 0x18664a388d8885f 0x2b52394cce11199 0x219c3eb89731942)) (q (w 0x2e842cf8d74903b 0x12e427d859f902a 0x10be21782010e52 0x205644c881d112d) (w 0x26e240ec06913d1 0x1942462c42f00d2 0x2c22316c42f0c5a 0x21c42ce84470a92))) (q (q (w 0x231431689b71bba 0x12e4217881d00d2 0x1a452984fb0402 0x111c4644549885e) (w 0x1a44b0462d912e 0x10be21785491326 0x20540fe82a90f29 0x12e42f084fb0926)) (q (w 0x11c50b891b0c6a 0x10bc250876109ae 0x33e20fec201090a 0x27046ab85498662) (w 0xd62328c1af1446 0x7f44c98a750b3e 0x135c56180470ca2 0x146431a84b909f6)))) (q (q (q (w 0x145c3b084a1142e 0x7f61008485085e 0x1f721acc3f51549 0x2c32217c8bf1c2a) (w 0x1fb42cfc1a3157e 0x233c454890907ea 0x245447b887d11be 0x7f410084b909f6)) (q (w 0x21c60348e5a902b 0x128402386511585 0x146426b88710c6a 0x80424281fd0ec2) (w 0x126447c41fd902a 0x12661e189508403 0x152c0e6854d169d 0x37744cf89e88ca3))) (q (q (w 0x333240ac9b704e2 0x37744f483f5170a 0x66c3ee4871936e 0x6a60d4886d0f72) (w 0x231625880c7183d 0x153450b84a70ac1 0x2d4c48648f78a96 0x35407b812e91f3)) (q (w 0x24f65b988f291f7 0xd024a3c223155d 0x6943d249ab9b6e 0x69671383110efe) (w 0xe0a4f9c9ff1151 0x2aac3f649ff97a6 0x280e45487c91212 0x1f5a400c801108d))))))) (q (q (q (q (q (q (w 0x1f9250bc7b31692 0x285c1fa87c11692 0x121426b4a1789be 0xb0c0b54a638ec2) (w 0x5ae0ba81790696 0x2762533cde51971 0xafc19b49d98392 0x27640b58e45197e)) (q (w 0x5ae0d682a91a56 0x259a53accbd103d 0x1d6c5bf48239046 0xaa453a88231c8a) (w 0x5e40fe816b0c6a 0x3ec40f416b8a32 0x2f3407189c48eb7 0x1a241c38b810322))) (q (q (w 0xd7c29487250db6 0x21842e88e610642 0x1f4472888530f0e 0x1fcc42a884b1092) (w 0x247457e89e894eb 0x37c4dc89df1496 0x284048855b006a 0x17742ec83c7087a)) (q (w 0x1da420b8e2112ce 0x1d7c4ec83b703aa 0x13ec32882c31c76 0xb2400d8175032e) (w 0x7f427d81ad14ea 0x6c28c8761032e 0x1c74399403582d6 0x1b6c3b7838714f3)))) (q (q (q (w 0x14d438a899d0d46 0x2abc26f81bb0a86 0x114c5e98ddd07ea 0xb2453389e51372) (w 0x6b453a834b0436 0x178427d80350c6a 0x5e40cb855303fa 0x5ac00d851902ea)) (q (w 0x21441648a52806b 0xd60fe803502d7 0x1ab44c7852913d1 0xd40d68a6282f3) (w 0xb2472d40358a32 0xd60fe803510c6 0x6ee72282a91ba5 0x6ea2a1c1a30fa1))) (q (q (w 0x7b45ee41bb83fa 0x2a2e1a38c0494c7 0x352464585d11b81 0xd3427d8a8b13aa) (w 0x298c411836f06da 0x2a4e28c81bb0552 0x2a2c0ea87e11b81 0x298c411836d06de)) (q (w 0x14640dd8a930552 0xabc15a8c7c8377 0x31f419682bc9527 0x1dd215ec2bf10ae) (w 0x109c216822118a2 0x5fc24680d50a2e 0x2a4c15e81c900ea 0x2efc09c8857057e))))) (q (q (q (q (w 0x1824023834d1056 0x1f447288a750ba2 0x6c01a84fb10c2 0x218c426885b0376) (w 0x7f428c88531092 0x1b403a8240857b 0x2c401189668eeb 0x18dc21381d9015a)) (q (w 0x7e424680470a2e 0xb0c71d877502fe 0x18241a682cd0696 0x37745df81390ba2) (w 0x8e27d801b010a 0x137c21b83570a51 0x24744fd86f90e32 0x2cc20ecc6810d0a))) (q (q (w 0xd5e25884b508a6 0x9dc36d89c714f1 0x14a40bc87250e36 0x1e8402383570972) (w 0x25ec06f82fd15b6 0x23c442281d91496 0x51c01188071122 0x37741fa8bbf0296)) (q (w 0x124c4dc89df010a 0x6c4f486510bc2 0x14640dd82bd006a 0xb2472d89e509f6) (w 0x8e0fe816b057a 0xd6424854310a5 0x27a44f281a313bd 0xd4164802302f3)))) (q (q (q (w 0x2584011c1fd0046 0x8c0fe88ab0592 0x6ee16489608047 0x7520ecc45317dd) (w 0x14ec5b68b9d0e8a 0x34ac3af85170ed2 0xaf631c8637054e 0x6c429807d179d)) (q (w 0x7f428c8023057a 0x75217ec1fd10c2 0xb2451845438586 0x23dc2a182ad1732) (w 0x18e45ce8637008e 0x109c2168b3a8ca3 0x194429d87690a2e 0x8c15e863905fa))) (q (q (w 0x15c412840238a32 0x296c3b783590c56 0xd84388899d1442 0x16741fa865509be) (w 0x1dbc3128b9284a3 0x1cec515898f0e8e 0xd6215ec4470b3a 0x114c42982bd0d7a)) (q (w 0x212442e886104a2 0x13ec426885b10c6 0x22468142518aa6 0x208c0f68d7f0b02) (w 0x7541508a8a85fb 0x23dc17e836d06de 0xbf6128863b0c6e 0xbf43b48b651585)))))) (q (q (q (q (q (w 0xbf631d863711ee 0x26da2b8c0230825 0x27941c48bd31c9a 0x6c02389b913d2) (w 0xbf427d85710592 0x146401182510ec2 0x111c481425183fa 0x33341bf8a6a85fb)) (q (w 0x1cec515898f0e8e 0xf409b437f888e 0xf1c0f685688ae3 0x10e41fa82fc8c4b) (w 0x1bbc28d42fd8876 0x186630c88de8c77 0x752328c15712cd 0x9440b54417882e))) (q (q (w 0x389453f416b83fa 0x259c1a582e50462 0x9461b583950ca2 0x1a840068045044d) (w 0x2b0c312872d08ca 0x14c429a824b0ed2 0x11cc15e8aa50b1a 0x218442983f50b3a)) (q (w 0x213442d886310ba 0x9bc2a985e109f6 0x18d42f58b4c844f 0xa7c68182150726) (w 0x7b431285670b02 0x89c1b58823078e 0x6c03e8e44844f 0xac4200458d90a6)))) (q (q (q (w 0x1cb653386bd8662 0x1cb424286bd09ad 0x65c43846bd8bd6 0xcc471f84008e5b) (w 0xd2c02b82cd03f2 0xdac32882c312ce 0x6bc26b872c83f3 0x1af43b489b903f2)) (q (w 0x2f420fcc2c909f6 0xb240fc8d490c12 0xb0c4b3834b0462 0x9420fcc36b0ca2) (w 0xb240fc86350362 0x8c3b082270b1a 0x7e628c816b03fa 0x1214128c0fb09ad))) (q (q (w 0x24fa242caf1096e 0x1d841e384850bd6 0x121424085170766 0x7e41e380230ec2) (w 0x83451885428903 0x121631a8397072a 0xd2c1208a311c55 0x11c47b848502ea)) (q (w 0x7e400382c90902 0x1d84113858d06d6 0x5ac011851903fa 0xa7c10d8c8482eb) (w 0x35fc29885810b16 0xdac41181ed0c4a 0x205c03e8a5283f3 0x1d8445f82bd03f2))))) (q (q (q (q (w 0x231c46488cd0b3a 0x5d444b88cf10a2 0x8c28c81fd09f6 0x2e4c429416b82d6) (w 0x15b426f87111442 0x2174430885907ea 0x13ec426885b10c6 0x8c56184530376)) (q (w 0x5ac29d876903fa 0x5d619884008047 0x8e0b580230e51 0x320b5c6131055) (w 0x264c45541f9846e 0x32120fec1fd0046 0x89e1c18285069a 0x6ea120c1a31999))) (q (q (w 0x8e0fe80231326 0x1f3a0fec1b114fd 0x20c442088370482 0x5ae0b588588483) (w 0x21d2240c085177d 0x259a242c7af0be2 0x89c1c3451799e6 0x146665788dc844f)) (q (w 0x137a2a1c3f506ad 0x24422c5c3f518fe 0x1faa2c6c6090c1e 0xc2451d4651971a) (w 0x83463c46bd985a 0x35241b482ce8e53 0x1cda396c39305ce 0x16bc3e8473787ea)))) (q (q (q (w 0x16be3eb87db0fca 0x213442d85f10f59 0xac0fa45f190a2 0x63c4948db883eb) (w 0x171c129878a8ebf 0xa43ff47618b92 0xa3c32f894c8fff 0xbe6042828f05f2)) (q (w 0x60232fcb370871 0x132c374481780da 0x88c4ca4871898e 0x247c5b0499387ea) (w 0x6a518c957123f 0xc241428a3b997e 0x299e1c28dd10706 0x9f4648822f0a7d))) (q (q (w 0x14fa535c29b14c6 0x35641068aff13c2 0x64a4f0cc2d14ee 0x24744fa865f8cbe) (w 0x29e604288a494eb 0x21e2545cb611225 0x1634421807d051e 0x1d40da4a9391b6)) (q (w 0x125437f4aab8156 0x2dc079449588e2 0x64c13b8191003a 0x2abe22388a48dff) (w 0x1bfc53a840f0cc9 0xee445280850876 0x12d448e893713ea 0xe1c07e80470da2)))))))) (q (q (q (q (q (q (q (w 0x244426686230f3e 0x22e425c888f11da 0x21e40d1826f0eca 0x1fa42c6884300fa) (w 0x21421c440f91b6 0x10fc27f852a8ccb 0x30c63b8cbe8dff 0x21e446d807d0036)) (q (w 0x353a559c58d1086 0x2acc1928c790532 0x7ac64c8d390a7e 0x1f400d85bb0186) (w 0x236c2c6884310f2 0x14040a68bbe9567 0x8ac489890510be 0x1e7c63c81a1045e))) (q (q (w 0x229446587e900f6 0x9f4140832b064a 0x7ac64c8cbf0a3e 0xa9c06180eb00d2) (w 0x1f400d8ab31216 0x21e446d858d1086 0xcfc1aa8912854f 0x2ace20f845090f3)) (q (w 0x31e255fc9fd18e5 0x3843244ad58536 0x2b960ad8d6c95b3 0x2842574c20d1801) (w 0x1fa41c4879f0642 0x236c61680df01fa 0x244407582a706f6 0x9f41428a0900f6)))) (q (q (q (w 0x163442180c303d6 0x1fa41c48a1095eb 0x163442180df01fa 0x2bde153837b11b6) (w 0x2bd410682e515a9 0x210c06181eb04fa 0x9643944ad58b1a 0x8ac43c885e8e53)) (q (w 0x21e656a821b054e 0x10f422385db1215 0x13342c8852d114a 0x2bfc10a879f0a7e) (w 0x263c43c8c79065a 0x236c36886d90d82 0xc1c17287291222 0x163442180c303d6))) (q (q (w 0x2a2c42f459195aa 0x23bc19689e10e53 0xc1c184859106f6 0x163442180c303d6) (w 0x8ac3944879854e 0xa9c2c8887918f2 0xc1c172830915aa 0x163442180c303d6)) (q (w 0x1ca60d187e88b23 0x164615388db0b22 0x2ba429f82a91401 0x25ac11b823b19e6) (w 0x3ac0f58ad50b22 0x16462c688430186 0x1fa42c88a791049 0xa9c39488da90f3))))) (q (q (q (q (w 0x2a2e3b288b893c3 0x236c26584c7081d 0x37e256ac591104a 0x13342658af5898e) (w 0x10dc296852b0822 0x2bd62668af48823 0x2bdc08882df1799 0x201434983211c06)) (q (w 0x19bc2c88825054e 0x10fc57a86d10d06 0x247438c84110886 0x37c0c986850df2) (w 0x22944f088790fd2 0x210c07e879f0aa6 0x163446d8a8b0926 0x244a57bc8ed111e))) (q (q (w 0x2bd42948af71c02 0x22942088443087e 0x236c44788ed0aa6 0x2a2c07e879f0926) (w 0x1a1437c858d1086 0x21e40c9891d0e32 0x30c3f489e101be 0x740fd8c288823)) (q (w 0x9dc13a80b7009e 0x1a2435781930322 0xe1453c887985b2 0x201444788ed070e) (w 0x1b6c2c88825054e 0x278646d852d0e4a 0xb7c08a83d30071 0x19a407983170706)))) (q (q (q (w 0x18f400286570e66 0x2dc6d0801f00a2 0x292c33284370322 0x278414588a5010a) (w 0x1b6c344867113ea 0x23b429687250e32 0x236c2c68805111e 0x162c88825054e)) (q (w 0xe6153835f1225 0x155c29489f70875 0x9e436581db1c16 0x191c027813d00a2) (w 0x2dc357808504e6 0x1a5c32586891496 0xcec1a5885e822b 0x45400e82790436))) (q (q (w 0xd3401c8bcd0e66 0x201444788ed0706 0x1422180850b1a 0xa9c143828b11b6) (w 0x1a2452586af0272 0xe64528591104a 0x244c08ace0b0ba1 0xa9c46d888f11da)) (q (w 0x13c3b18278827b 0x4f419180e30c8e 0x2f34325865d0d7e 0x210c402888f11da) (w 0xa1c14584110b1a 0xc2405b8591104a 0x244209ec2a706fa 0x292c01c813d0632)))))) (q (q (q (q (q (w 0x21415386af0d12 0x22942218591104a 0x244a01cc8db000a 0x1c9429489111ac6) (w 0x201444788ed0072 0x110c2c88825054e 0xe646d8005114a 0x1cc418c85f90ae5)) (q (w 0x244c7058e010c96 0x23b406189110aa6 0x16ec46d8805111e 0x164441282870516) (w 0x263c09ec529054e 0xe436a86d90ece 0x236c00288a50886 0x1d9c38c813c8073))) (q (q (w 0xe40c88683123a 0x110c2c88825010a 0xe646d8005114a 0x2dc00e804f0c91) (w 0x292c0c8827704ea 0x4f6042891d126e 0x23b4077831f1221 0xa9c1c38385100a)) (q (w 0x223c47689131c16 0x382c489432391b6 0x23b419186d1027a 0x16444128805111e) (w 0x236c00288a50886 0x21e41c340058072 0x14a44e787250db6 0x22940428039000a)))) (q (q (q (w 0x236c402888f11da 0x1fa42c88825054e 0xe655580ae800b 0x244426484c5081d) (w 0x4f62c8882511b6 0x116c46585010a85 0x16c42d683b7120a 0x104425888db11de)) (q (w 0x361c27481148647 0x31e416b83270c96 0x201444788ed11de 0xa9c46d858d1086) (w 0x26bc51a41158822 0x1bc136834d06de 0x169c6f3800d0462 0xc8c2ee85db0aba))) (q (q (w 0x2294042858d1086 0x188c15388250fd2 0xf0440f84b10c36 0x13343cf8047096a) (w 0x236c09e82851222 0x30c25c84110b22 0xc8e00287651172 0x7942bc832d0dc5)) (q (w 0xa2c08a891286fb 0x1e7c1be84c9050e 0x209446d8911099a 0x4f414282a70b22) (w 0x163442180c3000a 0x4541918912822b 0xe1443c86fc822b 0xee43688665070e))))) (q (q (q (q (w 0x1e7c02384b514ea 0x201444788ed15aa 0x22e425c8411054e 0x164441280850eca) (w 0x1404295413d8fd2 0x29d422d87191196 0x21420888db0962 0xfda191c591104a)) (q (w 0x292c21b80e301c2 0x1c9438c868913ea 0x232c26585010a56 0xc8c023851f0f3e) (w 0x10f44c0846f1226 0x22e44528085022a 0x1fa400284b90eca 0x236c40288ed11de))) (q (q (w 0x14aa002c591104a 0x2dc448b411593ee 0x193c31043238446 0x1342ce891287a7) (w 0x16444128a930672 0x1d0c191885f0ec6 0x191432583a30d3a 0x80c12980190ec2)) (q (w 0xe142e3830905b2 0x1b6c3578a21070e 0x25bc29687250e3e 0x1634421880511da) (w 0x2a4c20882a711b6 0x164441280051216 0x136101878a8033 0x242c46d8aaf0031)))) (q (q (q (w 0x188200cc553000a 0xa9c46d8019155e 0x164441280051216 0x236c223813c8033) (w 0x2094002890b1526 0x1645280190b22 0x1b6c1c388790709 0x44405a818e8033)) (q (w 0x1abc72c40b581c2 0x14061413d8db6 0x1646d82a70e52 0x80e0c0891b026d) (w 0xa9e097891b0161 0x34da191c09d0311 0x49405843a38016 0x103e03b83f78302))) (q (q (w 0x1db2208c1cb0b01 0x111c4fc446f810a 0x13a60438d7c898b 0x3260ae80c91955) (w 0x15a22a1c6f5086d 0x124436455d83d6 0x139638784e48093 0x15ce14e8c2f17c9)) (q (w 0xc522c6c2e516e9 0x1dac21b431597a6 0x17e609c81908b63 0x13960a684e512ad) (w 0x2142310c07b17cd 0x17ea169c2d30ebe 0x21b441b8793142a 0x164c20f8b148c8b))))))) (q (q (q (q (q (q (w 0x195e27d852a8c9f 0x15822fdc19f0bf5 0x158a32ecb0707b2 0x199669c88b31a06) (w 0xe02334c6950501 0x5045c34381845e 0x17542ad827c8d7f 0x1e3c0d388ac8bab)) (q (w 0x22b20d3c7b50662 0x9543ec87b5033a 0x1e3c63188ac84ab 0x8741b38395065e) (w 0x69a1cac255032e 0xac41cb839906d6 0x95472e839513a2 0x69e6ff8197043a))) (q (q (w 0x2c212ac5790bbd 0x6021cac077089a 0x30ec2f8444d81aa 0x1f6c4cf87e48d97) (w 0x1f5c3e887dd0fce 0x205452946d58f4a 0x1a9604286a48dc7 0xae60e581cf0571)) (q (w 0x8ac1b482991909 0x9a41328d5e8deb 0x9fc0fa827c8e1f 0x1ca62808ccc83eb) (w 0x1ba23a1c32f13d9 0x28fa25ec4bb097a 0x7fc008824d05be 0x44c1c380b50222)))) (q (q (q (w 0x14e45f840118326 0x13bc66b84f2816b 0x66e0cd875c8227 0xe0a008c0110705) (w 0xb244cb41ff9242 0x1d8e0d188d88ebf 0x1eb23b2c2a51a3d 0x1d9e3d287b7161a)) (q (w 0x2062133c26710d9 0x2694641478b96f2 0x356c14c82128f3f 0xd3c5d142138c6a) (w 0x150e2a185c68f6b 0x32aa3bdc41f0ef5 0x576005815d019e 0x334a3ecc9f70a59))) (q (q (w 0x398468847e9835a 0x20561878c6a900b 0x4b409883e914e1 0x4cc046813087d3) (w 0x209602f8d24811b 0xc8a421c15302fd 0x6cc05840a5814a 0x13d452484f88647)) (q (w 0x1e5648d879490bf 0x193a43cc29d03a9 0x67c133488f9452 0xe243c987dd04cf) (w 0x32442568568914b 0x1f745dc87d2915b 0x1f7467387e70fae 0x232e67387dc9173))))) (q (q (q (q (w 0x23b652589fd1b91 0x65c0d48157102d 0x24163f088d291df 0x18ea485c3e31565) (w 0x1f743e987ed1196 0x29a31dc7e70fae 0x295461f4911832e 0x1bc1f24913847a)) (q (w 0x84c6a1406f800e 0x1f44698d708427 0xe4c50f86350726 0xa7c6ae49178c6a) (w 0x306c15d82c9074e 0x84c1648917068e 0x245e11c8594874f 0xaec1648a1d074d))) (q (q (w 0x1f45a842138426 0xe9e19483251b82 0x248631a8d550045 0xa7c0ee83291981) (w 0x398467a884c8653 0x23f24b7c85910ba 0x6cc62748fd8596 0x32244e08d48932f)) (q (w 0x26be0d8863517f6 0x19424e7c1970ca1 0x6743f549d18426 0x26be4d787c713a2) (w 0x190c0cb86351581 0x355c5008a1293a3 0x27445fd89c102c6 0x6c31a81971912)))) (q (q (q (w 0x15344c2893c82c7 0x27461948d5703aa 0xc9431a82e719dd 0x274600d89d1064b) (w 0xa6431a89971cc1 0xa6467f49978426 0x37b42d6896e93c3 0xfbc11785970b36)) (q (w 0x5045ad84e310b6 0x25bc44a87ac92df 0x18d442687d113c2 0x265c2948719133a) (w 0x58c4e888630a02 0x25be109801b135e 0x7440e783010cd1 0x18d45308393132f))) (q (q (w 0x13343ec49e18532 0xfd43bf843d086e 0x1f9419585dd0fae 0x362c6808cbf1bda) (w 0x24023ecc2990c6a 0x17742cd8ded0c56 0x14ac294843d0c36 0x1a0448e89c70e32)) (q (w 0xa6431a87d912ae 0x6cc3cc47d98c0a 0x27b610d8d348f33 0x14c44938e790f36) (w 0x2804734832b04fa 0x13343cc8cbf03d6 0x1c64586852907de 0x1a0448e89fb14ca)))))) (q (q (q (q (q (w 0x181414c832912ae 0x1ec3ec86030b22 0x27b23ccc9af13c2 0x9f429887d7057a) (w 0x34040f58a010fca 0x1e643f68d8b0fce 0xa6419489af0fb2 0x289215ec9e100f6)) (q (w 0x136431a82bd112a 0xe5c12d8de2857b 0xa644b782bd0732 0x26bc31a816313a2) (w 0x398c4a941638036 0x1e2c27b42bd8c0a 0x163c69a83ef13ce 0x14c409c85cb0bd6))) (q (q (w 0x22f445a88b30322 0x13de31a851f13b6 0x36c24184890965 0x4e40068187078e) (w 0x36b40c8852f0596 0x13dc2f187db1242 0x37b465f81d1039e 0x97412d821b19e6)) (q (w 0x120e0f5827d045e 0x28ac24184f710a1 0x14a439287190d12 0x8bc1cb807b032e) (w 0x9f4740821b04b6 0x37b40f5832b132e 0x181c2c882bd197e 0xa640e886350c06)))) (q (q (q (w 0x29aa195c213135e 0x2254656851f0596 0xa646798089001a 0x7440f586690c6a) (w 0x26bc19582bd039e 0x329a195c26f02c6 0x120e31a81970332 0x86c1a1835b11bd)) (q (w 0x268c47e81eb04fa 0x4fc24181910d02 0x23743ee87b9001a 0x1ec14c821310a6) (w 0x21c0448635112a 0x22a4223890e8907 0x10e227bc52b0913 0x97c6974497892e))) (q (q (w 0x2e822c8c66904fe 0xa6412d827d03d6 0x22622e5c32b11ba 0x255c3408a651a9a) (w 0x22fc28f89cc8f17 0x8bc3ee88d70f16 0x9f4298807b0436 0x2c440f58a010cd2)) (q (w 0x18d42e58397032e 0xa640e881c9039e 0x172e109832b10a6 0x7440e786350b21) (w 0xcac24145918532 0x16c2195c5cb0b22 0x397a241c8d707ea 0x37043b2832b0652))))) (q (q (q (q (w 0x164619586350652 0x147c0b183291cad 0xc942c8832b04de 0xcac194839e82c7) (w 0x1f720b1c163064a 0x2894586432580fa 0x34c446b8e6907de 0x180c46d860511aa)) (q (w 0x27ec4e6851f117e 0x1ee40cc8c1d0d02 0x21446e879310a6 0x11c31a88951132) (w 0x65c42741998036 0x1a044d189aa8653 0x147c44c88bf085e 0x13b41c9834d139a))) (q (q (w 0xca41d388530562 0x1f419281991b82 0x18d40b182130036 0x22640a187b88333) (w 0x214c45f88d711be 0x31d42424143944a 0x6a109c8670fa6 0x33ac0c8432588de)) (q (w 0xa6c00d4329829a 0x2146be801a8657 0x360446a43a780f6 0x333a237c6110fc6) (w 0x2402276c1d503ba 0x11be308856f08de 0x233a2b7c79f1571 0xd04271876706b6)))) (q (q (q (w 0x36b434089a313f6 0x170c4ab45919b56 0x1d9612f85dc8b97 0xe423c5c54f1051) (w 0x31ba3ccc2b10662 0x147c3b9479f8a3e 0x99e08482668ee7 0x1e623ecc23318d9)) (q (w 0xad41be47998366 0x12661d5849886fb 0x2052064c00b0191 0x1c3c48b419f833e) (w 0x1e5669587948e1f 0x1dc2037c1c900dd 0xeb402040cf819e 0x103e0d6840e8083))) (q (q (w 0x22fa1fdc1c907f5 0x25e45f247719026 0x1262409c22f0b5a 0x2c12b43af875e) (w 0x106227804084af 0x11ca1fdc29b07f5 0x2afc0c9444f8a02 0x12661428a0c88e7)) (q (w 0x62415080d70c39 0x1e9a40ac1ad014e 0x58c00d807d057e 0x2a6a034c0690332) (w 0x6a03ecc1d027e 0x58e03d808517ee 0xe5a0ccc0df0325 0x138a3d3c29914c2))))))))) (q (q (q (q (q (q (q (q (w 0x36ac178482998fe 0x24042b787e285e3 0x1674599456f8f7e 0x101620f8404909f) (w 0x1772459c05b00dd 0x17c43e848b59302 0x369c2e88e228be3 0x1a044d189fb0686)) (q (w 0x282c2d78dab1b5a 0x6a451281430be2 0x1a400d80490a3e 0x219c1f98484917b) (w 0xd021f9c86b10da 0x1a044d183f31416 0x1b543658dab1b5a 0x121628f80690352))) (q (q (w 0x282c6d580811b59 0x1eda188c3110be2 0x1fec44188c1002e 0x1f045df87b291b7) (w 0x369c46d85a106b6 0x1a4340877113f6 0x36ac51283f31b5a 0x190c56e87928ee3)) (q (w 0x236c3b885f091b7 0xc46512831111fb 0x10f42cd8bdb0035 0xd6c4148a830b5e) (w 0x1e943e88db707ea 0x1f5c3ed87e50fda 0x1faa188ca250622 0x1f4a1adc7dd15a2)))) (q (q (q (w 0x1fac4ef80690ff2 0x1e9432187ed0a06 0x16be28f87db0fba 0x27bc13f84691b05) (w 0x24cc006823b14b2 0x1194253845d0c4a 0x2fe2234ca990a72 0x2d23fcccc31c0e)) (q (w 0x2804117870f1bbe 0x1c3e29c87f917f2 0xa742ee8d250b2d 0x204e2d6822f1026) (w 0x37a40ce89c10f81 0xa8c4ec4829832e 0x32ec5b849538c6a 0x1d9413f496f86aa))) (q (q (w 0x255c295807b087a 0xa7431a86810e36 0xd542e189588ecb 0x265e4898cb492f3) (w 0x9fa4d5c5b91629 0x274652c89af9b06 0x193c2ee89a10bad 0xa5a4d0cc530b56)) (q (w 0x8a434e86b113fe 0xd2c0cb8339069a 0x11452a80a7183e 0x2d441280590016) (w 0x9dc10d824917ae 0x1bf436d86af04f2 0x10f44dc80850872 0x82410283b904aa))))) (q (q (q (q (w 0x2b3464a893303ae 0x6c5fc81f70af2 0x16ec3fc85ad008e 0x2c542c1845d0c6a) (w 0x1161e283b10a3e 0x11c0348aa70071 0x2964489870f059e 0x101c0e482650016)) (q (w 0x24fc59a85b908a2 0x2c541da83ad008a 0xe2022c3b10a3e 0xb3c02380690086) (w 0x1c52c891304fe 0x724132825f17e2 0x147c58a85b908a2 0xeb402280cf0762))) (q (q (w 0x15bc4554039890e 0x194425980df0c0a 0x1c0fbc1870796 0x16645f880590d9e) (w 0x15c0fb42498a3e 0x92411f800714aa 0xc844cc41f784de 0x1fb446587eb0fa2)) (q (w 0x37c2124c77f0fba 0x11c12481f70346 0x1a428f826f0092 0xc0c01684b283ef) (w 0x9141408cc1001a 0x7dc00d82a303ba 0x248403482c906ea 0x166c22e85ed091e)))) (q (q (q (w 0x121c1d68045019e 0x2c5401c85ad17f2 0x69201cc51f0762 0x20d2067c1970306) (w 0x25820d2c79101ca 0x1c8a01cc0450072 0x1162958a8f087a 0x240428083f50b3d)) (q (w 0x7de30282bd1246 0xd5402286330e35 0x233448a8501029a 0x227c10088ab03ee) (w 0xe2431a8d8b0f9a 0xcc0038be6808b 0x3f425983cb005a 0xb245888045008e))) (q (q (w 0xec41d6896100d2 0x11742f685ef090e 0x34e2019c51f0072 0x340b78cf310f2) (w 0xed416580fd03d6 0x11601980470c4a 0x2f9c04682150665 0x36242e8408d8ac6)) (q (w 0x5be32889e51cb6 0x4c40cb81ad144a 0x2c063808d191e 0x121c0238045183e) (w 0xe422e85ed091e 0x26da046c0330a3e 0x27d44dc8ddd0bee 0x7de5298a8f0e32)))))) (q (q (q (q (q (w 0x294c122c5011cb5 0x9c403a81868607 0x396c51a8d19069a 0x38ec4ec81d513ca) (w 0xc0c18a83890c6a 0x12cc1dc830303ee 0x248460f80cb018e 0x123c2f78487076a)) (q (w 0x147c01c845d0bda 0xf1604683890066 0x101e3f684a51b4d 0x5a40b280550311) (w 0x6c04288bc82cb 0x37c6c88c2d08a3 0x194c4ce82d3080e 0x14a439287190d12))) (q (q (w 0x16bc28f83090c46 0x114622885ae8adf 0x30b40438d03066d 0x34643d945b9930a) (w 0x17de00d84510092 0x7ac00688ad0b71 0x17dc45445b98c4a 0xe24328856f08a2)) (q (w 0x17de4e181828adf 0x24244678d3110c5 0x311a319c8a90fda 0x1d404d8e4d0b6e) (w 0xd540c3884d0132 0x2182358ca35069a 0xca2367c7870642 0x1fac46689071c3e)))) (q (q (q (w 0x60a194c3550ba2 0x2efc1a681390d62 0x218472886cf0ba2 0x21343e8885110b6) (w 0x248431a856f0652 0xe2400d86330092 0x17bc1d885b90a3e 0xe422e85ed091e)) (q (w 0xf14165808d0066 0xc8411189828653 0x18cc280879110a2 0x26b446583890092) (w 0x15bc2dc801a8adf 0xf141658329187a 0xcc01c851f011a 0x96c19a8392811b))) (q (q (w 0x19a413f81e10486 0x16ba194c0690c6a 0xf161bd851f11fa 0x6c40ea8c970731) (w 0xca403d83c50e8a 0x6c61da8635054a 0x2e74103841d03ed 0x214693420780d2)) (q (w 0x396c188834d15a6 0x2c5c1c985af11b6 0xcd40f88d39055a 0x6c400d820703aa) (w 0xed449086350606 0xe42f6848f0bde 0x2c00480330a3e 0x31c25983b90196))))) (q (q (q (q (w 0x11740468069183e 0x6cc09841b1890e 0x36b45938e5a855b 0x294a194c5f10daa) (w 0x194c4fa8d9105fa 0x305431787790ede 0x23c03d85dd0652 0x4bc3d3834d04d2)) (q (w 0x18d403481b31bc2 0x23e02382a50772 0x23a17ec1af1381 0x11c31a82fd144a) (w 0x7541218c04811f 0x6c402382a5011e 0x307c00580c70966 0xed428f808d00d2))) (q (q (w 0x17b424785ef090e 0x236019803908ba 0x2c7a047c06913d1 0x114368879304ce) (w 0xd541a089e90d82 0x23740a6808f10da 0x1f7446f88bf10a6 0x27a2022c51f011a)) (q (w 0x9c2046c0450592 0x26744a98b21082e 0x346c227876f136e 0x6c66ee89df1372) (w 0x1a54138836313c9 0x6c41a68c851046 0x259c11b82c91cb6 0x17bc1da862514a6)))) (q (q (q (w 0x147c01c845d0bda 0x23402282c90066 0x190c1b58a7e8363 0x1e2217ec1970712) (w 0xca63d187a10ba2 0x21ea1cccb5f13c9 0xca41cc8915146a 0x2b2c1034329862a)) (q (w 0x2a040ea8207973a 0xd341a383490652 0x18d416482fd0606 0x2d3c20a85808693) (w 0x11c10381d5066a 0x2145df8a0e840f 0x84c1a589f30272 0x12ca109c4170462))) (q (q (w 0xe661e38569005e 0x10560f8820513b1 0x294c1a482130651 0x18d416482fd0606) (w 0x15e420b85af03aa 0xee40fb84150ac6 0x81c1cc89671862 0x11c00d830305fa)) (q (w 0x114164808d0362 0x17b42f780390066 0xeb41da845d090e 0x280a019c51f0c6a) (w 0x2a3c38c899d142e 0x105c5128a531992 0x30c40f08ab108d2 0x259c22984a70ad2))))))) (q (q (q (q (q (q (w 0xcc28f8ac30c02 0xb2417e82cd11ee 0x84428b40398c6a 0x1e12022c1e117d6) (w 0x259a046c7a10c12 0x6c60ea804709d2 0x7de0ea84e9008d 0x11401c88f70361)) (q (w 0x301201cc039008e 0x7dc022cbeb0422 0x3447b8047046e 0xc3c11341b1859a) (w 0x235a0fbc6f510da 0x10ec1db8daf0a1e 0x30c404283b90782 0x1be436881f70036))) (q (q (w 0x236c0c78685123a 0x75420b8231142a 0x226447b80330a3e 0x1e4c07282cd001a) (w 0x1f7416488370362 0x129c56140398072 0x1120d8c0331862 0x3401c81b1046e)) (q (w 0x99a01cc2cd0592 0x1afc52587b9112a 0x1163ee879301ca 0xc3c1428b9910d9) (w 0x1aac17f82770612 0x11434186850c9a 0x20dc3c9808501ca 0x1163ee88bf1132)))) (q (q (q (w 0x2a8435a8c73052d 0x1cb4435886f0d16 0xc24187830d0626 0x193437c82ff0c12) (w 0x1a0c34282850372 0x2145258a19129e 0x6c607281a1048e 0x4e403a836f030d)) (q (w 0x18d40d889b883ef 0x75c16682c90a3e 0x1d405541b18ad2 0x10f45ad87ab040f) (w 0x86c05a8dbb107e 0x1be413b8279050a 0x1a0434289fb0d56 0x1eaa109c8351062))) (q (q (w 0x84c608819103ee 0x6c44188835074e 0xb24490851f0342 0x6420d8c56903ae) (w 0x61c0c48139032e 0x1df20fbc36f00ea 0x7de0fb86431822 0x10dc3be843d040d)) (q (w 0x2d43cd83f516b6 0x9dc13c82850436 0x1a144fd86ab0df2 0x1e3404281f70d02) (w 0x1c49081b10f22 0xb3401980db1886 0x79c0ea8045004a 0xf1c2b481d711ee))))) (q (q (q (q (w 0xe431280470036 0x277c31a851f0592 0x53442640398592 0x190a022c7d7112e) (w 0x352a0d8c1970302 0x173405541e7829a 0x8d402c89ef04ca 0x61a0fbce6914b2)) (q (w 0x28942e8420798e2 0x50c228865113e6 0x17345808633040e 0x11c490826504d6) (w 0x147c034801b0092 0x16bc4a48506840f 0x28940a184510352 0x1a400d8049008e))) (q (q (w 0x25bc42641438a3e 0x1a1c0c84213912e 0xabc45c8213010a 0x65c1368633050a) (w 0x61c0c4813900c2 0x15ac490851f040e 0x1c4034801b0092 0x34c442e40718286)) (q (w 0xa3c45a88c91206 0x2d7a103c085136a 0x229c3c682278a02 0x18cc10388971132) (w 0x65c45985f6840f 0x1fac5af877e84cf 0x99c10387dd1196 0x1c41a6826104d2)))) (q (q (q (w 0x12431a81d70286 0xcc06d867303ee 0x7940ea81ef001a 0x7ac023801b11ee) (w 0x119416780690ad2 0x248401c84a70ac2 0xcc30040398a3e 0xe601c85ed00e3)) (q (w 0x7de03b867d1629 0x81e5fc822f03e9 0x232442e897910ed 0x10942c94267921e) (w 0x27dc66642978862 0x3162181cc5918e6 0x16bc181830d810a 0x6c40c38c5d144a))) (q (q (w 0x147c0048b3d01b6 0x11c01c80331242 0x10c05541b18036 0xfbc1d581b10116) (w 0x316c56b864f162a 0x96c11a825d04be 0x11c01c823304b2 0x2582021c51f17f2)) (q (w 0x6d410741b18072 0x295452c8187041f 0x26ac11f8375052e 0x36c0348921111e) (w 0x6c416582c9008e 0x2aea181c51f0066 0x193c58a81b50756 0x97c0b48313830e)))))) (q (q (q (q (q (w 0x96412d823504ba 0x1a449083030392 0xb2c164804701b6 0xc0e28f80330362) (w 0x9a40c381b507c9 0x1c52a8a5900b2 0x16642ca8d830392 0x36c1818d4717e2)) (q (w 0xcc490851f008e 0xc0e0d880690596 0x1c6431584f711bd 0xca6340891d138e) (w 0xd266d683770321 0x138c15ec2bd1199 0x164c1f7876705e2 0x1a0419489fb0b36))) (q (q (w 0x26ba178c51f132e 0x1ec71b8bf9045e 0xbc4169834901be 0x265c0d880390b5e) (w 0x5a2178c51f0606 0x2894178432994aa 0xe041ba42f18a3e 0x7de0fb81868703)) (q (w 0x36c0fb80cf05e1 0xb2c19480331242 0xc0c28f89970702 0x2fc2178c1b100d2) (w 0x2fe4117832993a2 0xbc407e83819b4a 0xbc628f81b10606 0x11c4cb838115cd)))) (q (q (q (w 0x340448e368607 0xca4117823b17f2 0x147c254899715ce 0xbc42f785ed08ca) (w 0xe060dd823e8653 0x1a41ba81f7041d 0x244c52a8a5915ce 0x223c4d582970702)) (q (w 0xc0c06d80391a8e 0x1194019851f0952 0xbc42f783290bda 0x6d4037420f9242) (w 0x360c034826903ee 0x296411a8ae70b2a 0xc0c06d891314aa 0x1194019851f0952))) (q (q (w 0x248417885ef0bda 0x1a4189406f841e 0x97c12c825d167a 0x2c6400682330086) (w 0x83c0e4806f17e2 0x119418180db0652 0xbc42f785ed0952 0x10e01989210a3e)) (q (w 0x2b0c25084a70081 0x16b45fc8033076e 0x18d469489a1162a 0x2bea020c0430a3e) (w 0x33c46464043840a 0x18d456184a90086 0x24dc4b2406f8392 0x253436882011156))))) (q (q (q (q (w 0x227a0fbc267051e 0xe2431d81f7010a 0x13b400d8b110092 0x1a4184832d0592) (w 0x228a0fbc1cd0392 0x2284454897307f2 0x394443f889b1132 0x1b40064201810a)) (q (w 0x27240c88139030e 0x2362102c2770d5a 0x594067420f84ce 0xa3c10240cf832e) (w 0x18ec10088bd041e 0x248428f8375019e 0x1a400d8049008e 0x77402380db0592))) (q (q (w 0x72416581d703c6 0x776019804100de 0x78e01984a91585 0x78c02181f7060d) (w 0xcc28f806f03ba 0x2512037c0410072 0x34ec14041dd87da 0x1a419b804719e6)) (q (w 0x7de183806f0596 0x320464587e112dd 0x275463e8e571b82 0x17e40c3420583aa) (w 0x80436888bd123a 0x6c024863b070e 0xa6c03489210a3e 0x248428f80db019e)))) (q (q (q (w 0x984131828500d2 0x16c0b440cf855e 0x33c14d804684b3 0xc240fb8285040a) (w 0x147c0208033060e 0xb2403782cb00d2 0xc4424240cf83c6 0xa0a0f1c51f0c6a)) (q (w 0x2e6a0fbcbe7045a 0x6d40a181e907f6 0xe40f1807b00d2 0x50e067806f0082) (w 0x395c6d48a0b0ca9 0x19646d189d518fa 0x32c4034822d1a66 0xfc050857f0bbe))) (q (q (w 0x12840988133013e 0x17b4006830108a6 0x50c02381e900e2 0x147c31a8a2501ba) (w 0xb2c02080390066 0x1c6067830500de 0x81204fc22d1735 0x28613f82850536)) (q (w 0x218c48483f509c9 0x37645487ed119e 0x231c42d897910e9 0x21c05041338fca) (w 0x147c01c800d013e 0x7a403780690596 0x5a204fc0cf008e 0x298413f8187045a)))))))) (q (q (q (q (q (w 0x50e043800c8143 0x50c03a829b0141 0xa3c4da40a183d2 0x1d2c31d8201041e) (w 0x61c1a6826104d2 0x6c0f98049167a 0x1a431a80750142 0xd5411340a183ae)) (q (w 0x31f472b8c8b1a92 0xe2405089d50f2e 0x1c404f80db1622 0x10401c80331242) (w 0x1bc03482cb0a3e 0x15ca019c2c9019e 0x18d460340398c6a 0x1be2808dda8083))) (q (q (w 0x233a038c30d1b31 0xcc0d8409f958e 0x2860a682bc8067 0x3692067c3210f25) (w 0x6a206dc04701fa 0x21ea0d8c197030a 0x1bfc6bb41b58a32 0x1b4438c85c71796)) (q (w 0x111c342891d1442 0x7ce22385b083c7 0x1f7445f84831131 0x89e14d8c86840b) (w 0x26e46ee85010901 0x277c131ca531cb6 0x11c00d89e905fa 0xd2c09c82c90c6a)))) (q (q (q (w 0x113c1bf8aa4852f 0x26e46ee850107ea 0x27944db8a531cb6 0x14e41138296857b) (w 0xcc6ab851f0376 0x35345c7852a8377 0x294c4dc8ddd0a02 0x27a421e82fd1cb6)) (q (w 0xaf2113c6350bba 0x89c19a89e90726 0x97c30e853b008e 0x6ec10d82330456) (w 0x355c2a585310a3e 0x6ee31a80330592 0x14c42d782bd0c89 0xcc29d851f0352))) (q (q (w 0xac274800c844f 0x89c0238a6104fa 0xd1c1a682c9059a 0x6ec1b4836f06f2) (w 0x9c2113c0331aae 0x191452982630282 0x1754023801b0b5e 0x14ec11385dd0bb2)) (q (w 0xde41a3834d0592 0x6a431a851f04d2 0x355c0dd836906de 0x1b6c38442278066) (w 0xc5454787cd0e4a 0x6c2d786450e96 0x89c29c8207008e 0xde41348a250352))))) (q (q (q (q (w 0x6ec1a6836906de 0x355c28f86350592 0x1b8c36541bb8066 0x81e29c8206844f) (w 0x88c3408a651a99 0x226442988d7085e 0x35344dc4233917e 0x2e02131c22300d2)) (q (w 0x1f5c418878d01ca 0x53c1ea8494852f 0x289c4a3852b0dfe 0x1f7c3f688cb0a3a) (w 0x1c4c4c782971c2a 0x98c39e873b0d12 0x1b2a0a7c23300d2 0x98e3e88e51112a))) (q (q (w 0x228404287450ee1 0x1784131814f0fca 0x1dc20a7c37b0c6a 0x1f6c4288085112a) (w 0x14c431a814f112e 0x1d143d9414f86f6 0x16ba131c899033a 0x2a8c3f3429791b6)) (q (w 0x1f5c3ed87dd1b36 0x1edc22787c285e3 0x98c4f4819d1052 0x176425984b905e2) (w 0x9f403d855b0abe 0x11c3d3820703ea 0xd3412d8269052e 0x289460a82ab072e)))) (q (q (q (w 0x147c31a81970e8a 0x31c01985eb1aae 0x7d603481bb059e 0x1a046d5834d0e2d) (w 0xf1436581b31bc2 0x289431a807b0692 0x4a419a42638a3e 0x19a4020855f0966)) (q (w 0x14ec13187a714c2 0x152c31a8299040e 0x31c01985eb1aae 0x7d403481bb059e) (w 0x333462c40418a3e 0x86c2cb85ad18ba 0xfbc4d18719068a 0xd242c88681123a))) (q (w 0xc3428f8dab144a 0x53c29c8c5b02d6 0x147c02080470036 0x1a40dd80331aae) (w 0x4183ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1982578),(8,239478555724302879372056982676053456799775627191435274),(11,309515236545801054767083151389),(12,71946493676246668789299004826024402958),(13,1425454),(17,133605495619799),(25,1094498969232007348),(26,105565598990369),(28,8892375601248845799566),(32,601706264640107574567976009759),(33,100617193595030),(34,119859250315291),(35,14966702233),(36,1004408282301333551),(38,297137347494716231541116469282),(52,1581239),(55,8486484158689108041821),(56,126456051392527),(62,18136064199188913963900942),(64,157783945601050),(70,12215058456),(71,1581152),(79,1053962167894270027),(80,8486506696474024468507),(82,8117508748120295710868),(90,8966176092743498285194),(93,1094504467595583690),(94,15532527819528014561299),(96,8117414157133615882380),(97,1982694),(100,8634076146022420242579),(103,684613670256779321),(109,1004420926685913241),(110,70730204065609649999839246),(117,1982678),(119,123617277192009961460531234),(127,73450656243292862095245459),(130,7707909931336695836263705259753531),(137,67103500542408130997485714),(138,1508759207657734176),(153,579421831927114428504561426446),(157,1058470170803527819),(158,1072111387911702669827462397966),(161,96217066496134),(174,1053964373293752467),(177,8670762443290964123663),(178,544759510679549847462451773586),(179,2629943),(181,126456320933946),(182,68915892990005414580166809),(183,58035302350038520937807904),(184,517249969260297448407461202620828797698114),(186,7121285482350571135129),(188,12886392865),(197,73450766959789951809937543),(204,1288112508703596558),(205,11806208973589243486237),(207,2398324453952106733582),(210,8043600154838469697559),(211,14362001441),(212,12886179873),(213,83569393803297),(216,8117432186925086769185),(218,12885884961),(221,8966122040749796524200),(227,14905419600110310195234),(236,63774416067403188022100000),(237,10847144912192706764806),(238,321265106610177820609422879338280969666696),(239,96768768680071),(241,1759389447419021047402819246284386220704290757961209610265),(243,104576031409769848825667615),(249,279803768244540444497489903630),(251,8633913992245639692430),(252,842269349062525062),(254,77378373745325516652781720),(255,19647258430245742634549270),(256,594281948101817417330740944911),(257,37887237359087562859652910133361606792),(258,70730203660261490925191182),(259,4929207434120403905048827720491176),(263,72543592822087278399840270),(265,539798076791075215048314191903),(270,17248731222),(271,1085496717779533997),(272,8892267487368991449230),(275,39881586497192809572348743382856884238),(276,10994736881380184383498),(281,70730204065595357288325152),(288,12987588791863825932342),(290,100062068449371),(292,8043618169238187417630),(295,212523165492200682788326650029407069528578917757329434),(296,8006855318471485612167),(298,9445818460257039810729),(299,8966104026350548803723),(300,981886983751221391),(307,594277112398538984655920816142),(312,12215091228),(313,117570471193471488694116358),(324,129204428857483),(339,4624936612328584705021965742735496),(342,7969862735735947444372),(348,1080969475833340078),(350,594281949540807640096210436193),(360,123615100291544634567647238),(361,86446239720617418101612566),(365,100059920646177),(366,42885316059195),(368,517249969341432039186687935647780430217282),(369,15643361425051582111764),(377,121508719665298),(380,34155069282441135797829663),(382,77378152357373932982771745),(392,633898146528804595636016185358),(394,105565331324985),(397,7674566196924746129544),(401,7674714826158548025480),(402,52591188072104872689000474),(405,11879686190),(414,52780920709179),(420,86446239720617418101612558),(427,4503229787092939360284676012457998),(428,109412398870107956041179215),(429,1585317648517021721),(430,15772074014),(443,8043618171433854951451),(446,1085494516071604377),(455,16107069552),(458,8892253978219376779400),(463,117659825176744),(465,96768768565387),(466,1044962120432017577),(468,14794739153262386675778),(471,999917328266371207),(477,1080994218401595534),(478,77380144830934219975164077),(479,12027736550504451858438),(486,8929264587446643253417),(489,36574175444396339576037408),(494,1094502817254269129),(495,8486502173637977514081),(499,1094495120404390089),(500,564567458592767445992035500180),(505,579421831926979286975669067790),(507,4462667441651053942844626727805068),(508,20771479611373918284407259527203119136),(512,7121285486749087408281),(514,128657491894475),(515,12766200861179065106524),(519,544759209186050283942687490201),(520,131957033337013),(521,16107946176),(524,8117414164280642871450),(525,307042076882487431396084695084),(535,86446239315251122252668960),(538,12322906976431257542726),(548,277331515939561726010775109666),(549,869297544030822539),(550,66496823744058005826723980),(551,571966081251154743316013768764),(554,57491443542417847953778846112267059206),(556,12470512451469814947858),(559,8966171584196203208917),(564,73753441172585123491274927),(565,599233709365916789913845137612),(567,8486484176278743638048),(569,279803768244540444497489870862),(570,16107946167),(571,2914887322415409610766),(572,279803768576604364068803043350),(574,309514329630138465305336471574),(579,133605831155925),(580,131949717626961),(584,73752592532275843088703636),(586,34458075608697675058839570),(587,12322825909438941618190),(588,96218407903247),(590,29319845736439718850330655),(594,981886981669904411),(606,123314123386405015691821122),(609,14362542169),(610,34155733468823776454246414),(630,579424854020289055635369484460),(645,123314123386407213708361757),(653,279807093454708262015361998880),(654,12766200791903456444442),(658,8191327264457341984921),(663,12483764375),(665,194620672491619),(666,194621209362531),(667,37781330205429361757511722),(669,15705358563),(670,1153027619828342937),(671,16242262243),(673,34156139261164601313984526),(676,9445602256685983072409),(686,1040455772025577647),(695,318541352090421625124628369648907048427567),(696,7969822195093433688212),(698,13282196222757367775272),(701,309519165923766794971609792538),(702,131957033582792),(704,131957033337000),(709,32342160285473544417697806),(710,8929070911222122463402),(719,240188176272918688670088126495),(720,1878051076419575839),(721,1080990919330029743),(722,6863017558368784269427),(723,8929174493463661822102),(724,13429788193594314162220),(727,1004420924873834526),(728,24181431311140196295327758),(729,131957302051020),(730,131957302050988),(731,130307833036972),(734,12987034802380415344672),(735,6936696433977169445003),(736,114852565058373787260248124),(737,1292583124861411359),(738,172634801659930),(741,3357577669830521380878),(743,1040455771018895529),(744,37783396411922745173442592),(746,72846377854976078946623658),(753,14631485530),(763,544751652587908354480348020884),(764,1288114707726852110),(765,2398346975798534291481),(766,13724936103172250435636),(768,16443408564),(779,15053083658781287170102),(780,131957099700320),(782,1026919682966642856),(784,8633913992245169700879),(786,1040455773166362759),(787,1020099166546597742856454406176),(788,279803768724178321057532600345),(790,1080983763846643793),(793,8634058113477740191776),(797,72544183234994521589940254),(798,14351864145614343323654),(799,1860046026913366058),(800,14499438098204019736582),(803,14942159955973048975366),(804,15089733908562725388294),(805,15089887040847405711394),(808,102265051349024),(809,3547451),(810,309519165923766794971811274812),(811,1585388571379499040),(813,3318029),(814,1044962122311319761),(815,55501070142877549440903508809371344910),(816,3318037),(817,3350805),(818,8855477611153684029606),(819,118477903405421912725274630),(821,3318039),(823,3449113),(824,3547417),(826,3318043),(827,11806479192865420779552),(828,3416349),(829,6494015110253986824332),(831,3023135),(836,3547423),(837,14647165183078376472610),(838,999917878961627271),(839,14499591248083033849922),(840,14757935753601934344246),(841,14905509706191610757174),(843,3186983),(845,3350823),(846,3186987),(847,132506722107585),(848,3350827),(849,3187043),(850,23878683261842879380979743),(852,1094495120471548039),(853,3481903),(855,3547439),(857,11806479223652350337056),(859,3350833),(860,3187015),(861,1753212),(862,4685689757393953241241532473016346),(864,3383611),(865,2744635),(868,6789108968389319221384),(869,579421831705618354792619565070),(870,3350845),(871,837753097937174585),(874,72544183234991230369923102),(875,37783396411907901430693917),(877,3547457),(878,133602944827526),(879,1094502817254269082),(880,8670969634721742938251),(882,3318105),(883,14942313105852063088706),(884,15052993570294320398402),(885,131957033410728),(886,1085496717980950733),(887,1080992561818869790),(888,117660630597718),(889,131956831314032),(890,106115422871725),(892,3481935),(893,3514703),(895,12986944727088460570656),(896,1884284),(897,8412584596255030968477),(899,2434136767347830231678982132613144),(901,264946977058590268120166260767),(902,1085496715363328157),(905,3514715),(910,114859759342597481028821024),(912,240188176272882659873069162527),(915,1414199008578461725),(916,106390084321065885076414496),(921,117269494144196338226946082),(922,37783101309053563100954672),(923,267427390608980068933149515790),(924,264948790484262715057731133471),(928,942176),(929,8892199941622327533721),(932,1053944579265749130),(933,9445818463007295275176),(934,29319698112943136233275424),(935,8966117539351138853014),(937,3383667),(938,3416435),(940,53332555817038),(941,8523395679932774555783),(942,11806208973589243494429),(943,131953946189936),(944,500915584819723041118006952914951292125218),(945,1080925487582421023),(946,566269906073225296711419742654813895393311),(947,104580127014836859749089308),(948,133605831188693),(949,1508723469435748366),(950,23879015370781403396653070),(953,990912328974688403),(954,1053937981793214605),(957,923349534779752584),(961,986406530055225478),(965,130304208887976),(970,1153054010590830768),(972,106115489931417),(975,1094495670428688586),(980,29319698112917294823981078),(984,792721504743784529),(986,1012669107979486760398422941730),(989,1753166),(998,15436611648),(1004,1085496717980688557),(1012,7969898749689559433364),(1015,8523395679382683443335),(1018,3579078221848289452046),(1023,8929224050653896237191),(1024,15436529788),(1026,871566008315838952282819870752),(1030,1292599068115558426),(1033,9445818462456734146733),(1034,37887460475501257330656515474070798472),(1035,8117288054694580748427),(1036,1026942225773822109),(1037,127008761258150),(1038,14899748960),(1039,8523395679932774531207),(1040,29319845686869884500394006),(1041,8965964399368870273158),(1043,14020088496554242351149),(1049,297133115405765828850150015007),(1057,56826413324833400558870668),(1063,309519165923789306921090285597),(1071,8191340769209178357914),(1080,123314123386405014953541657),(1084,8892357563210970554536),(1098,140750441783453),(1103,1884238),(1106,12886147105),(1109,15436562490),(1111,309517351944682983435171766286),(1116,72543592822042194061033502),(1122,601707171592830304607492587702),(1125,14630494238),(1142,23879015370789649801011222),(1143,8117432186374928293921),(1148,16108011632),(1149,65289927079803932852248712),(1154,15369502753),(1157,131957033410763),(1160,792711609139134497),(1163,1062978719843836079),(1164,12322934001327489499206),(1165,125359158403281),(1166,3383583),(1167,10588994084000791724064),(1168,133605629862103),(1170,19647258394225192691040270),(1171,131951596798041),(1172,10551947470165694996502),(1173,86446239720597631254667286),(1174,1292568830941724704),(1175,837722313356206107),(1176,119310770569368),(1177,1094503917638443206),(1178,1026940026482163865),(1179,3383599),(1180,39216688545572550453213186462837874828),(1181,1589788262728417302),(1182,1884389),(1184,1026940026280878283),(1185,8634076146574324023435),(1187,264948790484262719457119920175),(1189,309519165923712734181814820878),(1191,14206428078128464511811598),(1192,68916963040788673358667911),(1194,1884374),(1195,10551947470165694996494),(1196,86441775180659589822799886),(1197,172633727926331),(1198,1491031),(1199,1753270),(1200,1884342),(1201,8191345281055142830219),(1203,133603213262982),(1204,1058470721632542810),(1205,118209782145162),(1206,539769061058762446553242501160),(1207,37782289463144991441551391),(1208,8855504637700055998634),(1209,12885540897),(1210,999917328803635350),(1211,5192871328605970353592600214986842),(1212,37782510941170765540876302),(1213,10551974489564368805902),(1214,102266998014098),(1215,37781330209935160944885786),(1216,132506453704913),(1217,37782510824073876493123615),(1218,1044962122311065775),(1219,19647258394216945615552526),(1220,1026926830329102489),(1221,14362574876),(1222,1292586425543950368),(1223,3514721),(1224,2892097),(1225,264946674421302480245042307086),(1226,24181431311148993462222862),(1228,309517654397557380915957006361),(1229,120407060603014),(1230,3383643),(1231,279806791223248854758038175773),(1233,3416379),(1234,2580767),(1235,707150362641645626),(1236,102814874558598),(1238,1053962166686457949),(1240,1040432131049119914),(1241,1094495120471548102),(1242,19647258394225192422604814),(1243,16107618416),(1244,1491022),(1245,963870386218524806),(1246,117660630564928),(1247,7121294491748782022776),(1248,9445602256686251507869),(1250,122407096840658888262115334),(1251,3416445),(1252,3514655),(1253,36269877760486248263516184),(1254,1753184),(1255,102265387188344),(1257,14315123807345938333762),(1258,98967590600828),(1259,14362820666),(1260,9445818461907850756265),(1261,1753118),(1262,450590),(1263,1490974),(1265,16241918016),(1266,12886392896),(1267,16107880560),(1268,1491040),(1269,10403004550),(1271,1094504467595583658),(1272,1040432131049119886),(1274,3383631),(1276,29319698112943135964528654),(1277,3416411),(1280,8855477611151603654824),(1281,12766200827090043633755),(1282,1876182),(1283,1044962120432017583),(1284,1040432130981970062),(1285,85766269542459),(1286,96768768655375),(1288,19647110820264355939139598),(1292,23878056036510077672480790),(1293,869297544769175709),(1296,3481969),(1297,1153027619626918041),(1298,14631010397),(1299,12987070831177367224352),(1301,3383659),(1302,11585037196439035699226),(1303,94905289007684416478355482),(1304,309512515282083774287235506190),(1305,792727553399939208),(1306,37783211921949166198521888),(1307,65289669010057027776749704),(1308,122608499892377),(1309,1040432681274703918),(1310,58337054090517623562469515),(1312,2170465435547780508135207559380998),(1313,11142315338119445266446),(1314,106115221528733),(1315,579425760714622238660811366566),(1317,10551893420373096783894),(1318,1445688469694529562),(1319,837765196256469035),(1320,13577312604388730871887),(1321,14631223386),(1322,129207784136843),(1323,1153027620096827549),(1324,129207784038539),(1325,3481963),(1326,32644945066126123295170586),(1327,1418692713071067178),(1329,127005405601927),(1330,3416427),(1331,96722588789153246367678496),(1332,1094495120404332698),(1334,7084252354570109820987),(1335,999917328870465671),(1337,68916963067816319242608790),(1339,105565532823704),(1341,71635164107590728847581198),(1342,1153027619627073696),(1346,8966135555399117086874),(1347,999917328870744214),(1348,995408229403050120),(1350,1292586425544015904),(1351,12987588775371487281184),(1352,999919527894032538),(1354,264946977058585753522872246294),(1355,2292177233700854658721241505202207),(1356,1099011915513651410),(1357,1292566082363932698),(1358,8634076146574324023500),(1359,11806479192865420607517),(1362,13356005721448725102666),(1363,109412682498185),(1364,9445602263833815261337),(1366,13023964301730452537376),(1370,1292586425275514912),(1371,29319698112917294823981070),(1372,10551803340134145040406),(1374,12765709902292852490266),(1377,133605831114962),(1378,7453250304037310546059),(1380,549708853132626086393535012953),(1382,1085494518957400233),(1383,12987052816778052313120),(1385,37783211944482009621430304),(1388,1012654900665982928595003195398),(1389,117570471175457090184601610),(1391,126456052252696),(1392,6789122479188201341063),(1393,133051376934940),(1394,68916852234211894783967389),(1396,8929061901823307538601),(1397,8966176092744169717970),(1398,10469695516),(1399,85769960824925),(1400,999917878962176135),(1401,1414199006430732314),(1404,1058448728514674823),(1407,1040455771153162409),(1413,11585037213481465929759),(1415,67103316043442197450244279),(1416,1884256),(1417,8191340772507713495179),(1418,1062978719844090060),(1421,10134569094),(1422,1026926830597505181),(1424,104576695564619044209549341),(1426,8523395679382683172999),(1429,14362787894),(1430,106692315775975039995224123),(1436,792729753094414482),(1438,119859250946183),(1439,6936682921528952782988),(1440,13577366650333239771216),(1441,6863008500583537827867),(1442,999917324843294803),(1443,34155991687204313848217632),(1445,999917328870326343),(1446,999917328870269063),(1447,8560329705972183711912),(1450,8929061901822569136274),(1451,8523395679932774801543),(1452,10588994098294845562911),(1454,1982542),(1456,11806479192865622130720),(1457,11806353092076122865689),(1459,8966203116541158547657),(1461,8966117539901095518355),(1463,1085494518957662409),(1464,11806479192865622065184),(1469,37783396411922195417628704),(1470,1040455773166428295),(1472,86446239720557494717898774),(1473,1035933474257379361),(1476,1067475172176052429),(1477,999917328870719511),(1480,68916963058805820916039834),(1481,111225787599529900205940815),(1482,1058456975657246874),(1483,6494033124652764741768),(1487,68916963058801972490772634),(1488,15436030048),(1489,123616834470152191827386402),(1490,1026942225639629000),(1491,15975290227836303171606),(1492,8966117539350199099539),(1493,14564376781),(1494,128107669012692),(1495,103916332564626),(1496,1630397080533745738),(1497,104580717454782197068726298),(1498,34156139369260888915304480),(1499,1089990971155439762),(1502,2974031),(1503,264946977058585738679398121486),(1505,777497073694638756173210673178),(1506,66196547657538609962229900),(1507,73451099037217024275710150),(1508,8191327264457341853834),(1509,11806208973589042167833),(1510,122105197422654854925770786),(1512,819754099772031030),(1514,4503227309701703537517790568382478),(1515,1094503917571096746),(1516,100059182391311),(1519,132502896590990),(1520,1094503917571219669),(1521,72846377854976078946623630),(1523,8633913992245169733770),(1526,1585388571379564576),(1527,29319845736440270149992480),(1529,34155733468823776722681870),(1530,100059182276633),(1534,8966135555399117103258),(1535,7121294492848293650486),(1537,1080963972637270070),(1538,1040428282691272873),(1541,1855536378965327904),(1542,12482723895),(1543,869296444452053046),(1544,10551947455322220896270),(1545,55617266144289887205113992),(1547,69823878784448976383066262),(1548,19647258443765338347929626),(1550,10551803340134145040398),(1551,8966135548799832473746),(1552,8966176092743229816966),(1553,8486502191235264069775),(1554,8486502191235264069766),(1555,1094498968963571893),(1557,73450582456316567458594962),(1558,1040432681274695830),(1560,8523413684433464967302),(1561,1085495067505336496),(1562,77680605186706277886165128),(1563,1040450824424702118),(1564,601708682971479263127449272524),(1566,119854821285981),(1567,8855495625550381531290),(1569,127008760782983),(1570,8523395679932774949014),(1572,10201489432),(1573,1040455769877831815),(1574,238048294428714),(1577,129207784546474),(1578,131956832125040),(1579,126456723587136),(1580,15436529742),(1581,15436529760),(1582,131956831862896),(1583,133605831155922),(1584,15436791990),(1586,102265051004955),(1587,14020088512500382638140),(1588,12987070831177165439005),(1590,1085496717980573866),(1593,12322934001327489499150),(1594,105557411618831),(1597,1414163272302845981),(1600,98967590600734),(1605,864790096045736000),(1609,1094503917571063974),(1610,1094503917638443174),(1611,1053944579802652841),(1613,6862977020473640075402),(1614,833262149740863630),(1615,7932924207195684651159),(1616,15385147557459328983071),(1617,981868288160776281),(1620,12322906976431257542670),(1621,8634076146023963771018),(1622,119857237205085),(1625,102816149790859),(1631,1040432681274704047),(1633,1085496717980590253),(1634,8191345281055142944907),(1635,8670969634721742692491),(1637,130303873360038),(1638,12987016787981905813536),(1639,8633913992795529773222),(1640,132503232192542),(1642,7969898769480768733332),(1644,12765628834750780792858),(1645,986374640459923590),(1646,8191345281055680061597),(1647,131957033476264),(1648,126458467917914),(1650,13355929156955920621615),(1652,1094503917571219657),(1654,8597119583839509921932),(1656,128105386942614),(1657,96768768655499),(1659,1491059),(1662,129208119345182),(1666,8634098642579275219111),(1667,999914576467411037),(1668,869294795721678902),(1669,65288783476248604570755208),(1670,1053944575707963435),(1671,133606435217590),(1672,12987016787981637378080),(1673,279803768576604378913216659487),(1674,16175055041),(1675,102265051635847),(1676,37783211921949165929889821),(1686,119857236893723),(1688,32342123337929554871451679),(1692,1080990919329906854),(1693,96217066496138),(1694,1094475326510194826),(1695,116010960470196),(1696,8707921672960638042284),(1698,824254950284607626),(1700,98967590600824),(1702,13355924648408021327914),(1703,1058442681200779430),(1704,37783396411922745173434400),(1707,124806650757288),(1708,1026923531660001448),(1711,1058449279075877039),(1712,1099011914909573335),(1714,1012654900665982928595003260938),(1715,8191345281055143190685),(1716,981886981401468955),(1717,8670969634171383144587),(1718,68915671624569631903293594),(1719,235299515359258),(1724,68915671633582329186009230),(1725,68916963067816319242567830),(1726,102816082665614),(1729,1080993118353236138),(1730,132502896558222),(1731,69823878640316744065187990),(1733,1884190),(1734,942110),(1735,96218408640561),(1737,1040437628540108969),(1738,1711498158918041660),(1739,100066027610171),(1740,15436529694),(1741,133606165790750),(1742,127001244287006),(1743,1094495120404078731),(1749,981870484633411611),(1751,119853948862539),(1752,58034047714703893999345694),(1754,792729752825905286),(1755,85768014356507),(1758,14630674522),(1759,95662813470735),(1761,1035926881885814886),(1762,8966144560948835467414),(1764,12322780866295170981919),(1765,8191327264458146922630),(1766,2170445636063934492872013892542489),(1767,6442835983),(1770,1157554312018534570),(1771,128658296979562),(1772,968358042658816138),(1773,126458468417626),(1774,15704965226),(1783,981890278393331745),(1786,1982646),(1789,129206173704365),(1790,32342344752912628957028366),(1792,122408351372412926619615298),(1793,11806461196059701379097),(1794,17248551025),(1797,123315045737123898500644930),(1798,128655746220065),(1799,1153054011261788336),(1800,2069018727022511956627962493747206),(1801,111234162421339913628229664),(1802,86441553765684210439553055),(1805,119859653066785),(1806,98967590600759),(1809,1053944579064004651),(1810,106115288629401),(1812,95664692748331),(1814,86441406191725022686732313),(1815,100617059377294),(1817,11585338963454740357151),(1818,1876083),(1821,132506453442737),(1822,136128068075627420567365118791552516448262),(1824,15369650290),(1826,12483739706),(1827,104576695564622343550132250),(1832,102258474082319),(1833,65975060242491),(1834,117660630597696),(1837,1491068),(1838,1153027620029702304),(1840,837753100084912186),(1845,10551974491763392094230),(1851,68176231211033),(1852,83571206004825),(1856,1004386286297628761),(1860,8228184700713031303274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c36387130a39 0x36dc02387270532 0x1fb43e885af0f4a 0x147c51280410fb6) (w 0x1a40dd80331aae 0xcc6ab8635112a 0x22a410988668083 0x328443341298fae)) (q (w 0xc2c5d1414f909a 0x1b6c3748b7116c2 0x11042bd873d0a0a 0x186446c8589088a) (w 0x2214468843d0bba 0xd5446b83f50ffa 0x297c1a141f591be 0x81403d827f0436))) (q (q (w 0xfd41aa814d03ea 0x20dc42988d710da 0x7d645f889911be 0x1d9c09c81ad0831) (w 0x8165908cd907ea 0x81442d8ca110e9 0x1c6438d899d029e 0x32102c5010a56)) (q (w 0x1d406081850746 0x8145294213835a 0x14ac38c899d080e 0x200c00b87c2840b) (w 0x111c42e888d11d2 0x2ae417d8b6084c7 0x53c3d986d30d02 0x98c418884d10ce)))) (q (q (q (w 0x10f42ee862d0912 0x289414d81f5040a 0x14c4531821313be 0x84a102c29b0a76) (w 0x22a2131c1a914c6 0x89c3408897029e 0x13441de86d50692 0x84c23280f70966)) (q (w 0x7b42af855b0286 0xa6c13182051996 0x14ec31a851f1242 0x101a109c07b008e) (w 0x1a044fd89c70c62 0xfcc1a486cb1416 0xfd42c44227944a 0xa5e52989b91bba))) (q (q (w 0x8143c5821304fd 0x14ec490863504c6 0x6ec02080470536 0x81628f80331aae) (w 0x1764109c2bd13d1 0x96c134827d0ab6 0x18d429d829b040a 0xcc6ab85310a3e)) (q (w 0x1f9a102c0470082 0xa6c1034263841e 0x355c28f8047040a 0x135c25942058066) (w 0x61a05fc465017e 0xeac1d880bf0196 0x30404885df0b66 0x8144908635044e))))) (q (q (q (q (w 0x156c13582690b36 0x9fc0a18ccb0abe 0x298c0dd80410f16 0x355c14d82070a76) (w 0x266205fc51f0066 0x1f443e9877f061e 0x1f743e787ed1196 0x9ae0cf8792844f)) (q (w 0x6ec2cd80bf044d 0x2fe28f82050082 0x96c00680910181 0x156c2ea8be319e6) (w 0xc442ec85dd00ea 0x24614d853b14c6 0x89e3f686ef044d 0x22a4252809f03e5))) (q (q (w 0x16245de843683e7 0x64c187891e8533 0x21440d2879110d6 0xd640a742bd906a) (w 0xbc638c871b1456 0x3334426897910cd 0x4cc15e850105e2 0x98c11381f503e6)) (q (w 0x248431a80bf0122 0x81402081bb0a62 0xcc6ab829b040e 0xd542fd40918a3e) (w 0x11442688670f1a 0x25dc31f40459062 0x2d8c23e86d1118e 0x2fe1aa830f01ca)))) (q (q (q (w 0x7ce3cd844f0f21 0x2fc41a844f107d 0x2fe223835503e6 0x216c28082f11999) (w 0x39423e41f390a2 0x2fc416886b0f12 0x2fe022844703e6 0x35340728ba70e79)) (q (w 0x211c43189090f46 0x2a52178c8a9119e 0x232448180e50a02 0x2fc42e88410f3a) (w 0x89c0fa82f1008a 0x156c10d825f0072 0x24403d828104fe 0x81402085310c6a))) (q (q (w 0xa6c103853b0376 0xe6019851f1aae 0x14c4119853918b5 0x5ac4bc8c568123) (w 0x200402280851bb6 0x5ae68682f0817f 0x14041fa87391c89 0x11404282bd0266)) (q (w 0x14c405f853902d6 0x6c4ef88a50122 0x6ec019851f0072 0xe60208205114a) (w 0x37743048e231a99 0x25ec3408a6514a6 0x1e82022c01b010a 0x58a022c0450c12)))))) (q (q (q (q (q (w 0x1e8c4bc896f050a 0x1e343c487910f0e 0x21419540918f26 0x10f42238e8882d7) (w 0x5344b7816b0b62 0x10bc195416b850a 0x237c5b886d1123a 0xcaa0b5c28502d6)) (q (w 0x37ec1f7816b0092 0x3334133416b8b06 0x21f400d85011026 0x7d631a804910da) (w 0x132c263841b03c5 0x247438c8d11199a 0x1b9c5e6827683c7 0x10e426584c70aae))) (q (q (w 0x177400d843d0a5a 0x78c10788130b5a 0x25e440488f51202 0x11dc2c182470dfe) (w 0x1a1437c86ab029a 0x24743688bcb0e32 0x35ba0f1c16312ae 0x7d40f188df06aa)) (q (w 0x255c48e89c90e32 0x24431a816b02c6 0x53428f88a50a76 0xe0c085818e82d7) (w 0x1b4c340871b0a52 0x219c0a7850106aa 0x5340b588991152 0x147c452853b0122)))) (q (q (q (w 0x10f410f885c829f 0x620b5c52b199a 0x21407181911c7a 0x17220f1c6891702) (w 0x10e40e385550526 0x636071818d138a 0x64c0b1c29b02c5 0x6340b1819083eb)) (q (w 0x204c42e844703ea 0x271c38e81e30036 0x1b6c34489f51442 0x1c9438c871f0e36) (w 0x212442c850102d6 0x1fcc425885510c6 0x18d40a78853109a 0x229429d8091048e))) (q (q (w 0x25a446640918a3e 0x24628f853b0122 0x1fb44658db10fa1 0x147c048814f8fba) (w 0x34c43b2801a8123 0x233445389070b42 0x27c400d416386aa 0x25e4142807b0402)) (q (w 0x1b6c533416b92de 0x5ac08288c90ef2 0x2efa082c35502c6 0x5340f5829b141a) (w 0x21ac43388750036 0x260a082c1050092 0x4120b1c21b0612 0x14e4430851f187a))))) (q (q (q (q (w 0xa6c65f4105922a 0x111c4a581f282d7 0x4cc107828f0252 0x15bc2e841298402) (w 0x2294319804906aa 0x1c941af81e28267 0x39842808a270ba2 0x1fcc42588550f0e)) (q (w 0x4cc0c6c851109a 0x5ac00d80490c66 0x14e4452810514ee 0x327a082c51f029e) (w 0x6c35e81eb0536 0x21b4119814d06aa 0x41445f88df10a6 0x22940488539029e))) (q (q (w 0x34ea048c5310a3e 0x7dc165829b19e6 0x416023853903d6 0x9f2099c29b0511) (w 0xb2c14d81331a8a 0x11c082853b045e 0xe46ab80410122 0x38ba01cc1bb0066)) (q (w 0x77a020c0391a7a 0x3dc36440918542 0xcc0208d0e820b 0x10601c82a10512) (w 0xca099c93511f5 0x25e473c414f9a1e 0x28455b416b9d02 0x227c455808502d6)))) (q (q (q (w 0x166c1648b110492 0x229429c86350bb2 0x5ac29640a18092 0x22ac48e80850e32) (w 0x362c0ddcb81113e 0xc1c16480df1622 0x124050820b042a 0x14e401c851f029e)) (q (w 0x11c452801b0066 0x28601c82b50082 0x18144b489791201 0x2140b58529187a) (w 0x247438c889f1156 0x2c4412480df1702 0x82c10a82c9060e 0x147c2cd82b50bbe))) (q (q (w 0x12402388a50a72 0x28421e80410036 0x5ae31a80330072 0x18d42ee82110bad) (w 0x78c0b5814e83c7 0x28601c80a1087a 0x53e62b828f18b9 0x1be62e806f0a35)) (q (w 0x5ae423819f0f45 0x9020cfc26b106d 0x1fc428080190e4a 0x151c3528835105e) (w 0x53c0b5819f00de 0x31644528d9918ae 0xcc29c80710a3e 0x28402080470036))))))) (q (q (q (q (q (q (w 0x1f9c2b687ea80df 0x1c628f87e31172 0x6ec44f844711f1 0x53e02488a51622) (w 0x1c941e98c3d0a55 0x98c1478447027a 0x53c44f80df010a 0x12403882c91622)) (q (w 0x6c45280a100de 0x147c29c8041008e 0x4a431940418066 0x2764037c2330c76) (w 0xb24276801b0092 0x14c428f86350086 0x10429d81c90a96 0xe406d88a50066))) (q (q (w 0x6c03780488087 0x15e41088cf30592 0x10c256896b0ace 0x147c06d81e5114a) (w 0x10429d80390a62 0x34c441540438066 0x20c43e78835107e 0x3941fa847280df)) (q (w 0x84a038c8770f12 0x10429d85310a3e 0x21d2021c0430066 0x1f4c416886b00e2) (w 0x18d415a89d880e3 0x104019853b0086 0xe1c4f240418072 0x14ea021c7250db6)))) (q (q (q (w 0xe4159863513b2 0xcc68780410066 0x291a050c04100d2 0x4a60e4853b1a0a) (w 0x53e0208a390071 0x26e2094c29f0251 0x1a400d8233008a 0x147c03789df0a3e)) (q (w 0x6c034814f0a62 0x10401980390252 0x1f9c22787ec8253 0x1f5c3ed87dd1b36) (w 0x27a40d0808c82d7 0xac41cb834d02d6 0x28431a8129032e 0xe40208069029e))) (q (q (w 0xe628f80330a76 0xa5c4db859d1bb9 0x1c644ce8a2b1406 0x4a65128a8f14a6) (w 0xbf4094836b03f9 0x2842988635011e 0xcc0208069029e 0x258201cc0390a3e)) (q (w 0xe429c804100d2 0xafc4f440338066 0xa9453e40398066 0x28617580328083) (w 0xadc00d86291219 0xe4a094c7eb054a 0x170c430414f85ca 0xd341b3837105a6))))) (q (q (q (q (w 0x6840728129029e 0x21144538c3d0f42 0x1824094c7eb119a 0xd9c2d0882a829f) (w 0x295c00d416b869a 0x67e2d08e151b2e 0x5ac0cf82c31055 0x289c392871b0d12)) (q (w 0x20d43c281a1099a 0x277c4dc8129029e 0x147c01c8e5b0c6a 0xb9c3a141298066) (w 0x267438c8ccd136e 0x9c42348ddd1642 0x25844dc8a5313be 0x288c72d8a250072))) (q (q (w 0x28409480470c6a 0x102050c51f0066 0x4a402380a1032e 0x5ba020c0330c6a) (w 0x6a401c80330586 0x28628f8a250082 0x218a094c4cd0f11 0x53e50587ad06c6)) (q (w 0x2a640b5c4a70ad1 0x5ac2f6416f8a72 0x5ac298804482d7 0x2fc175816f00de) (w 0xe4020826f008e 0x11628f80330586 0x177403882f904cd 0x1dc04d806f0b6e)))) (q (q (q (w 0x60c0c380b50132 0x7c40038b3d047e 0x21402380bf008a 0x73c0e5851f04de) (w 0x248405080410072 0xb9c17482c30c6a 0x25e443040458066 0x1be3048e5b13ca)) (q (w 0x20aa038c2bd119d 0x1bc72d89e512f2 0x25bc415406f80e2 0x25bc6064071905a) (w 0x21246e688748133 0x140403880990f12 0x61c1d182851cb6 0x2484050803900da))) (q (q (w 0xcc17382e90586 0x1c602080450036 0xc3c17f816716c1 0x1e440d288cf10a2) (w 0x2f9a04cc83510d6 0x264038800d03da 0xe428f806f00f6 0x6c23482c50586)) (q (w 0xcc1758041008a 0x26e0d681828133 0xb0c04d81ad02c9 0x26e16282e705d2) (w 0x2484050851f0132 0x188204cc9610066 0xe428f806f00e2 0x11a404c81d70586)))))) (q (q (q (q (q (w 0x104022801b12c2 0x147c04d803305d6 0x294c01989210142 0x5940c140398a3e) (w 0x65c01c89b88083 0xba417382c50082 0x248405080330586 0x225a01cc9df0a3e)) (q (w 0xafc01c40458eb2 0xa8c43c40338066 0x6b403b81848073 0x164c3c5859880df) (w 0x2ac0d68aa680e3 0x1a44af4099815a 0x100c6e5409b8de2 0xcc3cf846115e2))) (q (q (w 0x14b42218e0a8143 0x166c2ed40b58a52 0x1b7c27984fb0c62 0x1faa05fc4610a3e) (w 0x93a0b2c77f0642 0x354421416787aa 0x4d4177812e82d7 0x61e6d5837682df)) (q (w 0x67e3d9835310cd 0x20d20d2c05f0865 0x2b344aa41bb9686 0x8542b341cf92be) (w 0x14ac0b3852883c7 0x1b4438c83850706 0xd4c340891d0cf2 0x7ce534802283e3)))) (q (q (q (w 0x34e20facaff1a71 0x15a40188c9519e2 0x2954006895f03de 0x255407580cb0a72) (w 0x3724361834483ef 0x31b41f7801b0436 0xafc0ea80711986 0x1eec4ed81f7039e)) (q (w 0x15a41dc82c913ae 0x2954065800d03de 0x3ac4aa895f0a72 0x66a0e7c139140a) (w 0x12c20cdc353149a 0x7de019845d09a2 0xf046748bc91035 0x372a0fec5390066))) (q (q (w 0x80622e8033090e 0x14da102c99114cd 0x11845a642078446 0x29ec2cc420b8a3e) (w 0x33a41db420f8b26 0x14042c5421397c2 0x8ce3b187e6844f 0x61211fc3271825)) (q (w 0x1e603c826d085a 0x18d465684611a0d 0x91e1bd8e048483 0x9c2124c37b0351) (w 0x91c3d7824f80d2 0x97e164814e848f 0x32b412080630f3d 0x92412f85d109f6))))) (q (q (q (q (w 0x180c138898b0f8a 0x1ebc3e487b90f8e 0x90612387c30c72 0x53a123c4b10439) (w 0x158a124c34d0696 0x7b462182810ba6 0x98e165827084bf 0x9c2133cc5f15e1)) (q (w 0x18e43d7814f0592 0x99c2308a250ba2 0x1ebc0d48aed043a 0x18d431c87b90f92) (w 0x904131800d0f8e 0x9ae0178c4a843b 0xc1a136c6050f8d 0x34e20fac1ef03ea))) (q (q (w 0x9c214bc563042a 0x9b43df826b03ea 0x904131800d043a 0xfac10b858083eb) (w 0x262c0c587be842f 0x7d43e386350c0a 0x62e13882410dba 0x18d425c84bf048d)) (q (w 0x1f1c0c58ae283eb 0x8764b885948317 0x90661884ab183d 0x81c123c2b713c9) (w 0x241c14282f71cb6 0x183c00285390036 0x18da103c2a90c12 0xcc10d8e231baa)))) (q (q (q (w 0x98c29b824684c7 0x1417b895f1cb6 0xa1430483390c1e 0x81e154801b040e) (w 0x3452123c3550101 0x183c002895f0066 0xbec4bf426385ee 0x21ec1aa82471252)) (q (w 0x1fac529814d04c6 0x9b617b8e5b0c12 0x1e843e38549137d 0x67431c8a7d072e) (w 0x65c4f481b50342 0xa7e30487eb05ee 0xace10382a384da 0xbdc4f4824712b1))) (q (q (w 0x182443d87eb029a 0x6c0428e5b04c6 0xbdc52988a70566 0x13ca123c6090fd6) (w 0x91c2308c2b0196 0x1417b895f0066 0x176a123c3390c1e 0x2a742ac89411712)) (q (w 0x3143a784b708be 0x118427784f30a72 0x117c26b42638066 0x159c25b83dd01f6) (w 0x341e386a914de 0xcc230894304c6 0x182447982f712be 0x98e30780050a72)))))))) (q (q (q (q (q (q (q (w 0x1e840d080e50f51 0x257c30484b909a2 0x30f438542b385ee 0x27a415984af0772) (w 0x257c019843d1302 0x229c3f5814d11e6 0x183c0028539120e 0x91c1318a530c12)) (q (w 0x9b2159c2f7040e 0x91c1318c33036a 0x36fa15bc609040e 0x5344948195053e) (w 0x81c123826314a6 0x65630487eb05ee 0x29946a682a3149d 0x12dc06f81950d02))) (q (q (w 0x229c15982b70ab2 0x14c419c895f0066 0x183c0028539120e 0x91c1318a530c12) (w 0x9b20cac2f7040e 0x9b6103824704c6 0x229c48a8501128d 0x14c414f801b13d2)) (q (w 0x294c3048539120e 0xbdc229820704c6 0x91c3078005032a 0x256c05f419584da) (w 0x1c9438d8653138e 0x27a472d83550a52 0x12e43ca863910f6 0x65401184fb040e)))) (q (q (q (w 0x1417b895f0c12 0x7c473540bf8c1e 0x9c44f4887b027e 0xf042ac88191866) (w 0x1d3c4d988c501be 0x1fac19c8033017e 0x81c403889111e2 0x654011846109f6)) (q (w 0xbdc4af860911e6 0x208205fc60f000a 0x27a406f8271027e 0x10f41f38a731032) (w 0x13ec3f58033017e 0x23cc0ca802308c2 0x1417b895f0c12 0x383c40c40bf8c1e))) (q (q (w 0x6d40ce86390f8e 0x65401180bf13d2 0x18243f588f3040e 0x183c00282f712be) (w 0x137a05fc2f712c2 0xa6c0ea41958e26 0x23cc13d8c9d040f 0x20544e7424785ca)) (q (w 0xedc01d8a89014e 0x97453b83af03ee 0x91c3a4824304b6 0x7a408083070592) (w 0x1a401988f3000e 0x11840f388cc848f 0x35bc612871308a6 0x229c042801b048e))))) (q (q (q (q (w 0x1ec48387eb0066 0x2040c8818f01be 0x2332123c0c30fd6 0xcc09c814d17fa) (w 0x974729824684bb 0x1a443d87eb0a76 0x8746c18d5e848f 0x6b41fb421d8472)) (q (w 0x13ec08a843684bb 0x45627c84f307de 0xfbc38c865709dd 0x4e40c885b1123a) (w 0x269460e4115822a 0x9b656c887084c7 0x9ee0f481eb07bd 0x29da14fc06913c5))) (q (q (w 0x1a4121800d01ea 0x32fc15f803881eb 0x322c15f829e8547 0x1a4407829b0542) (w 0x33cc53186dc8567 0x203c0f5829f0566 0x324c002429f80d2 0x13f427f89d28567)) (q (w 0x6ae0d58792856f 0x232050c2130141 0x2360d5878900d2 0x120d5c0890285) (w 0xb1c6fa42bd859a 0x21ca0d5c1ab059a 0x1844162c049053e 0xcc166c869137a)))) (q (q (q (w 0x81e150820685a7 0xbae57585ff1531 0x172a177c29d1a9d 0x21c56242f186aa) (w 0xbf60ce884e85f7 0x1217fc9ef0009 0xafc002430188c2 0xb0e1618004857f)) (q (w 0x12181c5390009 0x178429f430b92ce 0xc462f58004861b 0x12189c5e108d9) (w 0x119c002432988ba 0xcd62328004865b 0x1216ac5e105a9 0xb2c00242c98592))) (q (q (w 0xd162f089e28597 0x121a3ca690009 0x2b0c0024359950a 0xdde575800486cf) (w 0x121bccb670009 0x1da4002437b9266 0x2ee05d800486ff 0x11aa1c0c9b30009)) (q (w 0x2ea400243898bc2 0xe5e5e380048727 0x121ccc4870009 0x30ac00243a396d6) (w 0xed66138004874f 0x121dec5e116a9 0x358400243c58d52 0xf7660f800487ab)))))) (q (q (q (q (q (w 0x121f2cd9f0009 0xf9c00243eb8dbe 0xfb66e2800487cf 0x3aa1fbcbd70009) (w 0x178406140eb8bc2 0xfee2f08b5c8187 0x169a203c5e10ffd 0x95c00244158bc2)) (q (w 0x3fe07f800484af 0x121e6c5e10799 0x208c00240238046 0x106622f8004882f) (w 0x1220ec79f0009 0x1784574442d9872 0x10c62f0858c885f 0x2eda220cc950009))) (q (q (w 0x7cc00244458bc2 0xce019800483e7 0x120fec1fd0009 0x91c00242138426) (w 0x9061208004848f 0x12100c2010009 0x7dc00244518e9e 0x99e133800483ef)) (q (w 0x12105c20b0009 0x308400242a38546 0x286050800488bb 0x12169c2d30009) (w 0xcc4aa400585d6 0xc0465542eb8186 0x118622981e688bf 0x30606081690309)))) (q (q (q (w 0x1f3a232c4470e99 0xeac4984467833a 0x11ae09280a888d3 0x11b671684c11569) (w 0x119e3d58467106d 0x11ce1d8848d07d1 0x20ec09b893512bd 0xb6c4164477832e)) (q (w 0x35c241cd090903 0x2bc03b8477090b 0x11de23381970152 0x65c0bd83910901) (w 0x24d4595448788ce 0x65c41d8487026e 0x342204ec09d0856 0x246c052848106e2))) (q (q (w 0x119c0cb883b026e 0x11dc04e80a7090a 0x20fa052c467032e 0xe5c41a8453044e) (w 0x33dc2be841d096e 0x4d41f1890b175a 0xac01680290432 0x10f403d88471076)) (q (w 0x119c5ff8831106e 0x65c16d882d0722 0x20fc1fb89608433 0x14040a6857b0c06) (w 0x17402f84f5106a 0x20ac4228219001a 0x286c1a6817d02ee 0x1f3c16d882d0722))))) (q (q (q (q (w 0x3544c088311082 0x294049884701b2 0x20ec0cb8467106e 0x314014800c8127) (w 0x80c09680c580b6 0x65c41d809d0126 0x257a049c0a508ce 0xa4233800d020a)) (q (w 0x2760528197025a 0x41c0c08cf703e5 0x2c036805f00b6 0x65c0968029013a) (w 0x2c2014c0a508ce 0xa40498197090e 0x119c01480d70906 0x2ffc15381888053))) (q (q (w 0x20ec19783311a12 0x49c0908467032e 0x119c2408c0f00ea 0x303c24040938052) (w 0x276014846700ea 0x5fa052c26106e9 0x34245ff80a7018a 0x119c0cb832f0662)) (q (w 0xa404e84810232 0x29c346895e818b 0x5bc16d882d1a12 0x24c0cb80c5013a) (w 0xedc4ba895e82fb 0x3402e805b00f2 0x2ffc05880a702fa 0x20b41988c0f1a12)))) (q (q (q (w 0x5bc06c80d505b6 0x24c04e80c5025e 0x119c0cb883b0052 0x1e65ff84808053) (w 0x119a049c2ed0665 0x1e6014803d00f2 0x26ec04ec6030045 0x45c1c8809502fe)) (q (w 0xb6c416803b023a 0x206403c8197108a 0xa401f883b08ce 0x26a4065897c818b) (w 0x11cc26a417d88ce 0x5fc41d817d055a 0x33dc011819708ce 0xb6c41680790076))) (q (q (w 0xfc41d84671032 0xfa20bec0c50052 0x5f403b8075181e 0x20b423381971076) (w 0xe42062c0c505b6 0x65c06b81231a12 0x303c1c8417d88ce 0x3140c48075012a)) (q (w 0x1e416d882d02fa 0xa623381970052 0x1e62ce83f50a85 0x288c4e0854917a1) (w 0xa431a8467032e 0xa40238481018b 0xa45fa87848053 0x20b418a80108053))))))) (q (q (q (q (q (q (w 0x20b418a8b608023 0x33dc011417d8052 0xc0c10e421992be 0x89e05f8e44843b) (w 0xab615780750161 0xfb2157c3db186d 0x31e1d380cb018e 0x111c4208e3b0155)) (q (w 0x24ec63442db9076 0x1eac09c87cf108e 0x37c0148cdd09e6 0x12e41808033096e) (w 0x20ec0638381106e 0xdfc18083668667 0x109416d874c874f 0x25041db8831106e))) (q (q (w 0xf0c01384b90732 0xee4185820b078a 0x13cc19983ef02be 0xed406383a7083a) (w 0xc04019883b0052 0xcce1818a9c85b7 0xcc25b83c712c1 0xacc4b043998602)) (q (w 0xc041cc803114de 0x11a419940318066 0xe6407d80310a76 0xcc18082db078a) (w 0x1074279806313d6 0x20aa018c3010066 0x14ea199c84715e6 0x2f641e3880b15f2)))) (q (q (q (w 0x20c401483b9098a 0x1f3c53788211716 0xccc1c9815f001a 0x2e943d581f30272) (w 0xb6c18080331032 0x1c94329844709f6 0x20ec01888371a22 0xe6601484b91062)) (q (w 0x2a944b08303107d 0xb6c4208531108e 0x20dc68887191456 0x210401484b91062) (w 0x4e441087ce874f 0x37c1d383ef03e6 0x111c1cc83ab1af6 0xc0401980291082))) (q (q (w 0x20ec018883709f6 0xccc3d543999062 0x63c06f8d7b0a2a 0xc0401981390f9e) (w 0x14a439286530d12 0x12e4014883b106e 0x211a199c03109f6 0x2a4449a869f02fa)) (q (w 0xcc415833307d6 0x1c9436d891b0602 0xa441d88370a52 0xe6401884fb0972) (w 0x12c34f801082fb 0x37c3c2818f0326 0x10841f583ed126a 0x20bc3f8883909d6))))) (q (q (q (q (w 0x19c434486db1236 0x20ec41b85290e4a 0xc427d84b90052 0x202a008c3990f9e) (w 0x82c5378bd91b0a 0x2c4c09c800d0322 0x1f3c00881f30726 0xc04019839902fa)) (q (w 0x20dc29487250d12 0xc427d84b90052 0xb6c18189608023 0x20ac00b87ce8097) (w 0x1eac41787f11072 0xf0442388371032 0x441c082db0a76 0x5e02580311076))) (q (q (w 0x17c47682831015 0x3458983e507de 0x157c00b80c90f9e 0xc04014804b0a76) (w 0xe041dc83c505b6 0xcc008845101be 0x12414f40119062 0xc661e88dc802f)) (q (w 0x12603484310721 0x12e0a78a6d10f9 0x7340e8860b1b85 0x183c41d898503a6) (w 0x23ca064c54d0a96 0xb240bec83b0c12 0x181447942db9c6a 0xfd40ca86c68667)))) (q (q (q (w 0x230c44e833f0a02 0xe7c72083d508a6 0x350447382230c06 0x234c2a785510036) (w 0x322c16d885706aa 0x74c0e881cd13aa 0x39020cac54b11e6 0x20ea19fc1d31a7e)) (q (w 0x238c0ca8985017e 0x215c2a6854b0666 0x152c6a042db85b6 0x2c52199c1d10a9e) (w 0x370c30888b107aa 0xccc064833f130a 0x15440e6854b03a6 0x153c2a683b303a2))) (q (q (w 0x24f44c2833e8667 0xcfe2a6854b0192 0xcfc00d890507f1 0x215c4ea833311ce) (w 0x73464588870a82 0x23ac46981d103a6 0x105c3de433385b6 0x2754227834d06c6)) (q (w 0xf5431288c3113a 0x185430988b111c6 0x32447382c91076 0x15442a58195122e) (w 0x74c0e68c8b0a9e 0xb6c47588d303a2 0x1a40be40c98666 0x18c0c040c98192)))))) (q (q (q (q (q (w 0x6b440b417d80b2 0x7365e189d6832b 0x12e025814f1091 0x13820a7c92b10f5) (w 0x6a20e8ca25030e 0x5b20bec19702fa 0xa9467980a70412 0x8b44c48057035e)) (q (w 0x1a45d7416d8192 0x20ac23e884683a7 0x1f3c0148837106a 0xac43818040845b) (w 0x291405480a7084e 0x55c0ac805b00e6 0x32449a81af0192 0x754158832285b7))) (q (q (w 0x5fc101837106e6 0x47c49a807305b6 0x6bc083811b0242 0x32403480070206) (w 0x1c01e810280e7 0x32458e411b80d2 0x80e18980228243 0x6bc08d81210b7d)) (q (w 0x46e03480070206 0x46c09b8a3d1311 0x1a40038103035e 0x75208dc0c900e6) (w 0x35c08c8a450f32 0x1a400381030236 0xdac0e9411b8192 0x26242b8411b8236)))) (q (q (q (w 0x6bc1b9812102ee 0xb5401141378192 0x2a408b804103a7 0x4dc02a805b035e) (w 0x1cc08d815902ae 0x1a400381070206 0x28c68581d4820f 0x3240d78391148a)) (q (w 0x28c08e8c348147 0x15402d81af020e 0x1cc08d81370f32 0x15603480070206) (w 0x6bc08c82190081 0x46c09b815702b2 0x1a4003810300e6 0x28c02a8aa88147))) (q (q (w 0x40c039811b026e 0x376402ac069000e 0xec428a820280e7 0x41e06483b68147) (w 0x24d208cc0c91281 0x3244a8411b8192 0x4de0648376823b 0x246a0eac0c903a9)) (q (w 0x32440c42038192 0xb5606483968433 0x305a16dc0c91721 0x3246ac43238192) (w 0xcfe0648d6c8667 0x361a1bbc0c91af5 0x3241f643818192 0xe5e0648b9e8727))))) (q (q (q (q (w 0x35e207fc0c901fd 0x32471d43998192 0xece064842c874f 0xa9a1dbc0c91301) (w 0x32457242a78192 0xf8e064861c87b7 0xe20eec0c903b9 0x32410940398192)) (q (w 0x28606480a08427 0x12103c0c9040d 0x32415140058192 0x4ce06481328547) (w 0xe0a063c0c9018d 0x182444840c981de 0x8640aa818287d3 0x41c24580a087db))) (q (q (w 0xc0c1bc86ed07aa 0xde60d187d48143 0x1cec37d89191109 0x105e4458893154a) (w 0x876181821d018d 0x108644086071121 0x22341cd839d082d 0x100c1fb43a18742)) (q (w 0xe84165800d07ca 0x224430288890fde 0xc0401983e9105e 0x20421d0c87f0842) (w 0x1db4042841797be 0xe741cd813900b6 0x21943ea81a30742 0x22141f4882f00d2)))) (q (q (q (w 0x17c476841680b7 0x16c1c9834701be 0xe741cd87d50346 0xfa4417806910ca) (w 0x21fc1f283a1110a 0x2224302889080b7 0x2aa1cdc3a10142 0x9c20f8425074e)) (q (w 0x14ec25b8409076a 0x20bc10587ef0202 0x10741d0805b07d2 0x9e1cd80330602) (w 0x9c055c2cb0019 0x9e02d83e9105e 0xe6e1f482cb105d 0xb241bb851502c1))) (q (q (w 0x20bc00681010726 0x16c180803307d2 0x2202013c39b004e 0x9e44880270c0e) (w 0x16e1f482c9105d 0x220c28083790ba1 0x1a44328355004e 0x224c44283e9105e)) (q (w 0x9e448805b1096 0x224202dc35318f5 0x64a013c0270c06 0x1b6c34483870932) (w 0x72c15f8b4e82c3 0x79416741cb8606 0xc0c22081cb00e2 0xb4e30782d28397))))))))) (q (q (q (q (q (q (q (q (w 0xcc416860b0589 0x642162c2cd05a6 0x3592166c07f0296 0x3842070c02701c2) (w 0x2dc00f83d100a2 0x344c23c84c5156e 0x1460138447010a 0x642169c0330a41)) (q (w 0x1d7c42e4379925a 0xe5c1fe81068737 0x1fbc0f782af08b6 0x116c083439d96ae) (w 0x7d41dc84648743 0xd6c3bf41f5896e 0xe9e54d818e86b7 0xcc08382131889))) (q (q (w 0xfa6018852887a3 0x27a4529824517dd 0x9140cb877a848b 0xb542d580bb07de) (w 0x7bc01284530602 0x12e410982b3096e 0x207c1e38c4303fa 0x961818033000e)) (q (w 0x2c19a8201026d 0x10440e541378606 0x314c211823b059e 0xf7419483d10756) (w 0x9409b800d0606 0xf4419484b083fb 0x7f2100c0330426 0x16ac00684230276)))) (q (q (q (w 0x9409b82010606 0x72c2e78cec83fb 0xafc1818a5903aa 0x2ec214805703fa) (w 0x19411d8235047a 0x314c0128137001a 0x1d2a02bc3030402 0x18d4177829d03d6)) (q (w 0x14b20e5c5ad0392 0x7520fec6fd092e 0x21400d8d7d1c5e 0xf1c159420180f6) (w 0x26da012c025005e 0x8cc43b402f8592 0xc0c0318c3e8467 0x1022031c23d07ee))) (q (q (w 0x25ac19142358606 0x183411dc8b708c6 0x32c00588410596 0xd1c5488234848b) (w 0x22dc196851f018e 0x91417b86150c1e 0x3fa11ac0cb0016 0x32c62a8c5d0de6)) (q (w 0x183411d8840848b 0x8d4122423b8c1e 0x32c005823a846b 0x147c22f423b848a) (w 0x2411d830a848b 0xdda11ac2350016 0xb2442e423b81ee 0x243c034887706aa))))) (q (q (q (q (w 0x2324486890f16f6 0x1a443b81a3046a 0x8d64db88d90fce 0x191a14ec0271481) (w 0x9c32442b3804e 0xbbe01383a8859f 0x274a191c0270dcd 0x9c374432d804e)) (q (w 0xea6013868e86ef 0x19021e8c0270c79 0x9c17043dd804e 0xb4601382d085c3) (w 0x382a204c0271c01 0x9c1fc4411804e 0x105e0138ada87f3 0x106a139c02704e5))) (q (q (w 0x9c285441b804e 0x5c601381708843 0x21c200cc0270031 0x9c3834423804e) (w 0x10b601384bc884b 0x2d20b3c02702cd 0x9c0f840b5804e 0xade01382b683e3)) (q (w 0x26a013c02704d9 0x147c228426d8672 0x5e03480168863 0x89a02ac00b00a9) (w 0x684236422785ee 0x11460348ac8889f 0x9d2136c46f04d9 0x20b219dc3850676)))) (q (q (q (w 0x147c35d445f8c1e 0x11b618084f288cf 0x1dea237c2bd018d 0x1a472d44738076) (w 0x1fb446f81a310fa 0x11e6301891488ef 0xcc29d83110fdd 0xcc31287008067)) (q (w 0x9438044819cb6 0xc0406e44818902 0x12943b640dd88a6 0x2246c2409f813e) (w 0x1fb40d1887c8907 0x121e30181b4890b 0x452244cd5700e1 0x26344ab448b888e))) (q (q (w 0x3634169448d8a02 0xf5c026448f8a3e 0xe141c38d1105b2 0x32fa026c6d10e32) (w 0xaa400d43d785ca 0x12661728c2c892f 0xc24504807b06f1 0x10bc14285a507c6)) (q (w 0xfec169442f83d6 0x51c1e844a18a3e 0x352415a8254894f 0x147c23c82d284ab) (w 0x12a2255ca270953 0x20c22a44a98a02 0x12b60a08c1108ab 0x21842f38bb1067d)))))) (q (q (q (q (q (w 0x33642cf8bef0272 0xc344838acd07ea 0xaec430433f8c06 0x11540c844bd829a) (w 0x115425e825488ab 0x12b43e3833f043e 0x123c31a88070952 0x147c16986030942)) (q (w 0xb4a10fc069058a 0x87c12ac51f071e 0x1a244ce8a2b0186 0x110c25587250e32) (w 0x128428f82d3087a 0x12641038280843f 0x12a600d833f83d6 0x63c03d808501be))) (q (q (w 0x14b43928689156e 0x12242bc83a48957 0xee41f78907172a 0x80421c84371952) (w 0x4e425084bd10c2 0x180c061848f029a 0xbaa100c51f05a6 0x128424782010956)) (q (w 0x954296871913ea 0x7940f1421f843e 0x21845ca83330702 0x37c1f783b9120e) (w 0x64c5f984391952 0x111c28f82d30c06 0x1c94344871913ea 0x53409c84a11a22)))) (q (q (q (w 0x12f410341e3891e 0x21400d81eb0502 0x123c25581e300f6 0x111c28f82d30c06) (w 0x78e10f82eb0942 0x9c36681bf06c9 0x38c28084ff0846 0xfc435c832c837f)) (q (w 0x27d421c8437077e 0xa440df852b0e32 0x38c08583870706 0x1a2416689570326) (w 0x1fd426584c70db6 0x106c52841bf888e 0x79614982910aea 0x17242e382530099))) (q (q (w 0xc36881e5070a 0x1cbc0c883bf123a 0xea428084dd0d72 0x32a437f852b065a) (w 0x1c943a88439086e 0x132c26381bf0dfa 0x106c2e34003888e 0x6fe37e8751086a)) (q (w 0xc5c085892906c9 0x1b6c3448385070e 0x19fc0c7410b837e 0xb3c2ba81470b92) (w 0x42c0de81c101c2 0x1ae4366872f077e 0x13fc15b84230752 0x132c26385010a06))))) (q (q (q (q (w 0xc041807f088e 0xc7440387608217 0x28841c28387062e 0x14ac392871f0db6) (w 0x42e22384cb0216 0xa1414081eb0185 0x1ec042801b0216 0xe301860b0006)) (q (w 0xa141c3810d0179 0x1b4448081eb0502 0x63c22b8683123a 0x1fc00d802707a2) (w 0x13fc280807b010a 0x10e205ec4cb056e 0x129a05ec0bd0ed6 0x1ae41df80bd0296))) (q (q (w 0x17a205ec4cb056e 0x42e1bc83170bfa 0xc3411783d70911 0x157465f89b1042a) (w 0x43628f82d3140e 0x9e45e68bcb0451 0xa14086801b050e 0x137429989010216)) (q (w 0xee401083ef09b6 0x1b4421c84371952 0x24743aa86ab0df2 0x38c0c986810d0a) (w 0x182c05e80010106 0x128403482c50c06 0x124c28f82d3091e 0x1a7435183230a02)))) (q (q (q (w 0x13fc1778757056e 0x20240f184c70996 0x80412a40218a02 0x78c00184cb08aa) (w 0x123c2508069058a 0x1a24249851f05a6 0x1c644ce89f50e4a 0x180c40380210a56)) (q (w 0x63a010c51f05a6 0x39da05ec2cd01c2 0x138466c85e502e2 0x2f434089fb138e) (w 0x84291843f0846 0x124c03482c50006 0x12840f184c70996 0x2f628f82d3091e))) (q (q (w 0x8a41c382790529 0x42e0e281c3062e 0x43665f82a90735 0x3bc0e38827130d) (w 0x271c48e86d10e3a 0x43a077c1930d02 0x34c077831d006e 0x1a044e386630e3a)) (q (w 0x247436886830cde 0xfd408540378326 0x43c00a80130876 0xe0c126836505be) (w 0x2f3451d4013870e 0x43400d4015850a 0x541c2824b04ea 0xc2418b831d038e))))))) (q (q (q (q (q (q (w 0x1be436880370026 0x1a1448e866f0d56 0xb3c04181930d06 0x52c0a3814101c2) (w 0xc06180bd029a 0xb4c2478069058a 0xc8c29184930a3e 0x1adc35084cb098e)) (q (w 0x8421f84230d9a 0x180c40381e30942 0xb4c67b851f05a6 0xb4c30188cd0a3e) (w 0xb4c30188f10a3e 0x53442440038a3e 0x8bc04f401390d6 0x1af403d89b106aa))) (q (q (w 0x5341dc8c9b085e 0xef443084b30016 0x5c250848f082a 0x126406d81d503d6) (w 0x180c466804701fa 0xe6200bc51f05a6 0x30b424c80170356 0x3f402382eb03d6)) (q (w 0x337c0e5830c802f 0x1264503855d03aa 0x36c00b84a305d6 0x147c169804701fa) (w 0xc28f82d31892 0x5e1ee86668007 0xb344ab89290106 0xb4c0018cf68043)))) (q (q (q (w 0x1d0416940038a3e 0xa2001c0030a3e 0xec0b740378c1e 0x140424240bd81f6) (w 0x1a430780c481a7 0x18240da40c5808e 0xb4c062848681b7 0x33da062c0030a3e)) (q (w 0x147c169810b80d2 0xe0628003114a 0x1a401481a113b9 0xc40e408d811a) (w 0xba40bf408d811a 0x2d3a062c37100da 0x168438d410d8606 0x30f446688610a4e))) (q (q (w 0xb6c30488dd0fd6 0x134c08d843d083e 0xbcc0bd825d0972 0x1cc0968177026a) (w 0xcc40ba834d020a 0xc1588799007a 0x65c0348029011a 0x624093868c80e7)) (q (w 0x43e0018075001a 0xdcc6ab860f018d 0x1cc034802906e2 0x31c7128390818f) (w 0x43a093c08d032e 0xec1d78b970432 0x2c2096c003001a 0x5fc10c812312ea))))) (q (q (q (q (w 0x4b402a8159030a 0x234001812700ea 0x1560cb80c70722 0x3541f684d319a9) (w 0x234063805501ee 0x4ac2584055832e 0x30459f82a7019a 0x3dc06a81d500ea)) (q (w 0xcbc4be80030016 0x234005c0690722 0x48402a8073032e 0x101c5cb405580e6) (w 0x124118800d0076 0x43a024c36b0006 0x3401d8b970046 0xdac22584010092))) (q (q (w 0x1d4225816b025a 0x10041b5832f03aa 0x1cc0cb808d00aa 0x1a470e80288093) (w 0x2b82063c2ab00ab 0x55c062410f81f6 0xcbc06b810f001a 0x1240398197018e)) (q (w 0xb040ea40c5811a 0x1241558073018a 0x254065817e818b 0x74a04ac0d7020a) (w 0x1b40bf818902b2 0x35c0878095001a 0x31402a8069065e 0xaac0398197011a)))) (q (q (q (w 0x12603981210092 0x156001819d1039 0x277402a8049049d 0x41a024c0690052) (w 0xffc1cb40558782 0x2bc21580a680e7 0x25629d8366811b 0x107445284730235)) (q (w 0x82c1e28049032e 0x86426988a4818b 0x1240d483c5018a 0x28da062c049090e) (w 0x1d408381d50786 0x1a3405440c780ee 0x22940cb80030076 0x12445241058092))) (q (q (w 0x4bc06c80c68243 0x3ec01d80bd026a 0x6a40cb81050242 0x2e0c46a40bd8092) (w 0x43c0498188818f 0xad40ea80d7047e 0xec05880fb055a 0x6a408d8077032e)) (q (w 0x302049c049017a 0xae400382c9014a 0x65c05480890162 0x16d2044c1a900ee) (w 0x15c205843304ca 0x2240148613018e 0x2d3420380a30126 0x31400480070006)))))) (q (q (q (q (q (w 0xec05480b101f6 0x6a408d8077032e 0x12445280bd0092 0x12401d88a48113) (w 0xa0c10683e28127 0x18140da40a38502 0x207c062c0c7017b 0x12400188a501f6)) (q (w 0xf1c30280c6820b 0x12da087c049036a 0xc02488a501f6 0x2f602480bc8243) (w 0xa646d783f51bdd 0xac2c085650a62 0xdd404681c900f6 0x383406b859d014a))) (q (q (w 0xc4c0b480570302 0x6a4049843d032e 0x8cc4b9842b07c2 0x1c23b84d1076e) (w 0x22410180bd018e 0x46c08781210012 0x12445280fb020a 0x236301841c8057)) (q (w 0x4640da82030056 0x224452810509a2 0x1824014402b8092 0x6d405ec2c90127) (w 0x2c92087c0490056 0x181408780c7088a 0x6a4004802b1ace 0x4640da820301f6)))) (q (q (q (w 0x224452810509a2 0x2f2015c0030092 0x31c1e384b70626 0x3ec0048d670c0a) (w 0x13440018119036a 0x4140d480890406 0x302004c049114a 0x10ac0158009011a)) (q (w 0x134408d81b50232 0x22940d481050406 0x1240cb80070112 0x118c0aa84f0800f) (w 0x331400640098006 0x6a400380030012 0x121c0f940098092 0x6a4003800d02b2))) (q (q (w 0x1fa2015c0090092 0x3dc06a82190236 0x229400485150056 0x237a004c0490352) (w 0x35c052402b890a 0x2260368195030a 0xf6404484e7095d 0x41c01f80a9014e)) (q (w 0x17c1ff8bc50236 0x22940cb800300da 0x4ca046c0490352 0x29e28a8219007e) (w 0x29c0c182e70bed 0x65c046800d01aa 0x1240d488a5000e 0x1240d480091336))))) (q (q (q (q (w 0x232c26f4009800e 0xfd437b89fb03ce 0x1134189408d886a 0x29e1d884270856) (w 0x234706848700ad 0x2470d8035087a 0x1c1e583b912e6 0x12445280fd07b2)) (q (w 0x319c5a0408d88a6 0xac1aa82330b3a 0x27d44e38747036a 0xd421e84350dee) (w 0xee44b980091c36 0x23425884d1076e 0x12445280fd0006 0x38343018056811b))) (q (q (w 0x229407e81b5011a 0xf6400383cb0092 0x2f602480da811b 0x29e05380cd0625) (w 0x236024808d02f1 0x33ca060c003096d 0x6c24c81eb040e 0x1954465814d14ba)) (q (w 0x383400683f50b3a 0x386c0038057066a 0xa4024802b08a6 0x8cc30280c7017a) (w 0x1240da802b06aa 0x6a40cb80c1014e 0x229408d84d1076e 0x3f404940a78092)))) (q (q (q (w 0x25cc01a8009014e 0x12445281b5011a 0xc19484ae814f 0x36e0018524817b) (w 0x5e2082c2ff1c19 0x12405388a501b6 0x334258408d811a 0x25c08384270302)) (q (w 0x65c00188fb0fd2 0x1c2a04bc0d501ee 0x602053ce0d01a6 0x46c21582030196) (w 0x6a445280d5032e 0x6a445280970092 0x1241a240978092 0x264c08280c6819b))) (q (q (w 0x81c00d8c750c0a 0x9640308911050a 0x1040d880d7024a 0x386c01a88a5032e) (w 0x34e0d4806d12e6 0xd0c4f28223053d 0x38345d987150ca6 0x11d44b040f785aa)) (q (w 0x114c58789e4820b 0x34c1a6810501ee 0xd421e8003019a 0xedc3e980090026) (w 0x1c04b800d011a 0x10a40da820309a6 0x3de02488a50236 0x1bf414f86531459)))))))) (q (q (q (q (q (q (w 0xd34706843513ca 0x386c01a80d30176 0x6d43e9801312e6 0x3dc1dc83cb068a) (w 0x46408d82030852 0x24452843d09a6 0x1c04b800d011a 0x3f422f40d38092)) (q (w 0x2400183130962 0x2ec05340f78092 0x41c20f842901ee 0x10f41dc83d90796) (w 0x25cc70d8035114a 0x2343e9800910da 0x34c0248007012e 0x36c04689e4812f))) (q (q (w 0x25c0698049114a 0x7dc07e89e4812f 0x22940468097019a 0x124062408d8092) (w 0x2a412c8088812f 0x96405640898162 0x1b40208195014a 0x2260368088814f)) (q (w 0x2402484870045 0x180c16580928177 0x29a049c049036a 0x364098804105da) (w 0xc07e84b10626 0x6a40468009032e 0x1240038093001a 0x22201bc0370176)))) (q (q (q (w 0x124405e4089822e 0x2f652e8496814f 0x41c219859b0776 0xbd41768131014e) (w 0x98470681d507ea 0x2b41fb803d007e 0x964030834d0152 0x6040be80410272)) (q (w 0x386c01a808d032e 0x1b404b89730012 0x6a40038093001a 0xde01b80bb0092) (w 0x2404681970111 0x2ec0038093001a 0x10602481a9006e 0xf4058820d0269))) (q (q (w 0x9a40d280ac80c3 0x41c03081d5014a 0x65c02084b50782 0x1b404b8003011a) (w 0x2ec0038093001a 0x6a401b80d901ae 0x99449c40418092 0xf401f81d5020e)) (q (w 0x6c412c80a9015a 0xdc06b80d90082 0x6a4006806d0176 0x240038049032e) (w 0x11aa01bc093011a 0x65c0d8818904b2 0x24046809d0352 0x24c006806d036a))))) (q (q (q (q (w 0x12401b81a9000e 0x166c14287368083 0xfdc219840f1c1a 0x25cc00d86030046) (w 0x17c02e808704b2 0xd404b808d00f6 0x134c08380091c36 0x3403681b509a2)) (q (w 0xdc0d480070126 0x2f42da40618092 0x4e421983f50b36 0x15c0ca817d1c1a) (w 0x6a40368e1b0046 0x984301804912e6 0x2a4056811f024a 0x1b4020834d00c2))) (q (q (w 0xd40068107036a 0xdc26884d30352 0x1c02481970126 0x229404b808d0012) (w 0x17c18d40098092 0x864006803f07ce 0x11b41a38a910476 0x65c001815b0602)) (q (w 0x1240d488a5000e 0x8c0c240358012 0x65c0ab806d006f 0x1c18540418012) (w 0x184c06340078012 0x182043c3f700c3 0x17c05483b700c6 0xdb40ea803d010e)))) (q (q (q (w 0x22940cb804106de 0xa411e806d006a 0x1240d480070592 0x8c47740418012) (w 0xd4452804101b2 0x1240d480070012 0x7741e080c68083 0x84408d81070c26)) (q (w 0xa40cb80b10866 0xf447780d90592 0x6c41b7836d03aa 0x1b40ab80350046) (w 0x229400481a9000e 0x170443640618092 0x1e437b828f138e 0x16d4030843d1952))) (q (q (w 0x1047068e1b0466 0x25cc03d82fb0036 0x6c4015836f069a 0x55c01a80670046) (w 0x6a4004800700da 0xad405840618092 0x75401e8061076e 0x23bc1b7836d01b2)) (q (w 0x22940cb80230362 0x1b40048157006a 0x18602481a9000e 0x19e06b836d02fd) (w 0xd3446587350055 0xfd44ca81b1010a 0x10f411989730046 0x28cc0548285056a)))))) (q (q (w 0x17400d81d5007a 0x386c10d8231046e 0x19c0208e0d006a 0x6a4003815700da) (w 0x65c0048049114a 0xf420280a88057 0x7541b78036807b 0xac030805f007a)) (w 0x55c036804100ce 0x240cb8035000e 0x1e02481a9114a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1827031),(2,1058472920119418994),(3,14429339681),(5,36225824081105424186430086058024870041),(8,986406528108871734),(9,8043645209524696244251),(10,8194665463790764357961313002332194),(11,212942008510136900825406062598),(12,8782530966035846037480816169443342),(13,1425454),(16,389298149470488493894053819065873750753298),(17,121510666362994),(18,1058472920454586482),(19,16617317561419300461217300369379508230),(20,12214255649),(23,131953945624688),(24,14630715485),(25,8634098661821265272946),(28,132503232192687),(33,13024266107226715193376),(34,119853277749326),(35,14966702233),(36,14429986849),(37,105565599793213),(38,4594116865210905763658227894359473756846702624),(40,153825078034754829045910159355506726273055),(42,1040449725651321031),(43,1058472920454709362),(45,1414166021081915421),(49,8855495628299160346738),(52,1581239),(55,8117490733720444027033),(56,1058470170803470504),(57,67103463585864089290883211),(62,18136064199188913963900942),(64,157783945601050),(71,1581152),(72,11745435783),(74,1053968770870689906),(76,62871485216827957417459852),(77,14362820694),(79,4746623645331245065436905028706318),(80,8892389116448727556210),(81,833264898855452814),(85,100614576062578),(90,1010265462141132823407404638240),(95,16173719607),(96,118211594469526),(97,1884275),(100,8296297847301297351307029624668192),(103,684613670256779321),(110,579420925933725991784423882766),(112,15089589791725851959306),(117,1753203),(119,4561052310175672571901300630257953891300851726),(122,579412160262289608932135616646),(127,8080642278820318175346),(131,14228750536),(133,1581171),(134,71032952232041246404968562),(137,67103500542408130997485714),(138,4503237213220062389126429973667854),(141,119311441690777),(142,8191322754810400415879),(148,7084234337974791905344),(155,8671010164364777930866),(157,1058470170803527819),(158,1072111387911702669827462397966),(161,96217066496134),(167,86446239747655514446372886),(174,1053964373293752467),(176,1072108970650359255324858507286),(177,55919128506653092094631967),(178,83567246254110),(179,3166841946426044148029137236295895989476368410),(182,58337127927033514234593419),(195,981886983817388059),(197,17248256028),(198,296757131589196120772567925162057333473311),(204,1288112508703596558),(205,19647221536763092773609498),(207,864776895597092923),(211,14362001441),(212,12886179873),(218,12885884961),(221,8043618185727237677083),(229,8892389112048264798381),(230,777497074727710497187314499610),(231,15772336283),(232,104580127014836859682045983),(234,12081004712),(236,63774416067403188022100000),(237,10847144912192706764806),(239,96768768680071),(243,104576031409769848825667615),(248,47688082829932397421023843468236267546),(250,349847163632845816796614034524418431598624),(251,968391028141899890),(252,842269349062525062),(254,1069686582993754852333218693134),(255,19647258430245742634549270),(258,106696226800973937059004448),(261,986406525491798130),(263,581900130225930512271197724686),(265,1058472920589369458),(267,16108036233),(268,121510733349021),(270,594282251772267059997515833458),(272,8892267487368991449230),(275,16174759991),(276,10994736881380184383498),(278,8043618185728982695958),(282,131951261270128),(287,55315034689386229911437448),(288,38386042735230309766337391595998986354),(290,8634062633022300176498),(291,579425459553109986235600298016),(292,765697708895248445),(296,8006855318471485612167),(299,8080642274973436698738),(303,9482711948405666865287),(305,11621714496409299034126),(307,8338928238645587533938),(309,127008760848519),(310,1035947775424421920),(312,12215091228),(313,14351832620417824284678),(317,8191178623677325320289),(324,129204428857483),(331,1080990919330046118),(334,264949393471234821048244518918),(335,127005874454574),(337,8892371076209278574706),(342,8892267487368991449224),(343,127008157278374),(345,1823976541990764550),(347,14315123814493904920648),(350,12550561906),(351,12282404978),(353,12550840434),(356,12550856818),(357,12282126450),(359,1841990940500246534),(360,15089702383366206349318),(366,42885316059195),(368,63140865398124028221031242144504447048),(369,15643361425051582111764),(373,1884383),(375,1805998431794724936),(376,37782289463144990367801358),(380,34155069282441135797829663),(382,309519165923789306921090277405),(384,120410953375858),(385,129208120270962),(389,102813599318130),(390,15705333875),(392,15235440754),(394,105565331324985),(401,1824012830304206920),(402,52591188072104872689000474),(405,11879686190),(406,1747451636638908488),(409,102816619528360),(413,6491118808599484406086204083363854),(414,52780920709179),(415,1040432130981806222),(418,12885844032),(419,986406529451376754),(420,86446239720617418101612558),(427,4503229787092939360284676012457998),(428,8338928240844812271730),(429,1585350637892403230),(430,15772074014),(443,1837523629186318408),(444,19647110820264355939172366),(445,1058473471284658290),(446,1085494516071604377),(447,124259646742642),(448,8523238036351483216022),(452,579423041886100378984556101747),(455,16107069552),(457,986406526230118514),(458,8892253978219376779400),(459,8191340768109532520602),(462,4766938252259756026205347163357319),(463,117659825176744),(464,986406530055766216),(465,8191345281052122964082),(467,18136064199188913963876374),(473,69823546729544850863652978),(474,1017933926738862194),(475,16174973137),(486,8523413677836462268531),(489,36574175444396339576037408),(490,1099002568590942322),(493,8080516178031825715357),(494,1769933346462318598),(495,8486502173637977514081),(498,986406527370879090),(500,12987489678587499053088),(501,1049459124130234482),(505,579421831926979286975669067790),(508,2535581007247792759326507889188896),(509,942158),(516,14942425704640249831496),(519,544759209186050283942687490201),(520,15053106169082507141192),(521,16107946176),(523,14351814606019314769930),(524,8634076146574324047986),(525,37480722275694266527842348),(526,990912328974811250),(528,15052993577442286829597),(529,15052993577442018426905),(530,297135835857889432578000748568),(534,15052993577442018517068),(536,986407080079573106),(538,12322906976431257542726),(544,1058473471284396146),(548,277331515939561726010775109666),(551,29319661219454987001913369),(552,549708852911251646710138282073),(556,12470512451469814947858),(558,8671010163816297185394),(560,104579868404599722252656671),(562,34155733468823776722993184),(563,14967070844),(564,14564303000),(566,8191345281056015335538),(567,8338914727844826472562),(570,16107946167),(572,1015923),(574,309514329630138465305336471574),(576,968370136212799602),(577,132502896558215),(579,12885844001),(581,4503237213220652761497982344617998),(582,309514329630138465305336471566),(586,34458075608697675058839570),(587,16174686254),(588,1040432131384664214),(590,29319845736439718850330655),(594,981886981669904411),(596,1040432129304018990),(609,14362542169),(663,12483764375),(666,194621209362531),(670,1153027619828342937),(686,1040455772025577647),(698,13282196222757367775272),(721,1080990919330029743),(724,13429788193594314162220),(728,24181431311140196295327758),(734,12987034802380415344672),(738,172634801659930),(743,1040455771018895529),(744,37783396411922745173442592),(753,14631485530),(764,1288114707726852110),(768,16443408564),(779,15053083658781287170102),(787,1020099166546597742856454406176),(788,279803768724178321057532600345),(790,1080983763846643793),(793,8634058113477740191776),(805,15089887040847405711394),(808,102265051349024),(809,3547451),(813,3318029),(814,1044962122311319761),(815,55501070142877549440903508809371344910),(816,3318037),(818,8855477611153684029606),(821,3318039),(826,3318043),(827,11806479192865420779552),(828,3416349),(829,6494015110253986824332),(836,3547423),(837,14647165183078376472610),(840,14757935753601934344246),(841,14905509706191610757174),(843,3186983),(845,3350823),(846,3186987),(849,3187043),(850,23878683261842879380979743),(853,3481903),(855,3547439),(857,11806479223652350337056),(862,4685689757393953241241532473016346),(864,3383611),(869,579421831705618354792619565070),(871,837753097937174585),(875,37783396411907901430693917),(877,3547457),(880,8670969634721742938251),(882,3318105),(885,131957033410728),(886,1085496717980950733),(890,106115422871725),(892,3481935),(895,12986944727088460570656),(896,1884284),(902,1085496715363328157),(910,114859759342597481028821024),(912,240188176272882659873069162527),(916,106390084321065885076414496),(921,117269494144196338226946082),(928,942176),(937,3383667),(941,8523395679932774555783),(942,11806208973589243494429),(950,23879015370781403396653070),(953,990912328974688403),(954,1053937981793214605),(961,986406530055225478),(980,29319698112917294823981078),(984,792721504743784529),(986,1012669107979486760398422941730),(989,1753166),(998,15436611648),(1004,1085496717980688557),(1015,8523395679382683443335),(1024,15436529788),(1026,871566008315838952282819870752),(1030,1292599068115558426),(1037,127008761258150),(1038,14899748960),(1040,29319845686869884500394006),(1049,297133115405765828850150015007),(1063,309519165923789306921090285597),(1071,8191340769209178357914),(1103,1884238),(1106,12886147105),(1109,15436562490),(1111,309517351944682983435171766286),(1125,14630494238),(1142,23879015370789649801011222),(1164,12322934001327489499206),(1166,3383583),(1170,19647258394225192691040270),(1171,131951596798041),(1172,10551947470165694996502),(1175,837722313356206107),(1179,3383599),(1185,8634076146574324023435),(1191,14206428078128464511811598),(1194,1884374),(1195,10551947470165694996494),(1198,1491031),(1199,1753270),(1200,1884342),(1201,8191345281055142830219),(1206,539769061058762446553242501160),(1209,12885540897),(1212,37782510941170765540876302),(1213,10551974489564368805902),(1219,19647258394216945615552526),(1223,3514721),(1229,120407060603014),(1230,3383643),(1231,279806791223248854758038175773),(1233,3416379),(1234,2580767),(1235,707150362641645626),(1238,1053962166686457949),(1242,19647258394225192422604814),(1243,16107618416),(1244,1491022),(1251,3416445),(1253,36269877760486248263516184),(1254,1753184),(1259,14362820666),(1261,1753118),(1262,450590),(1263,1490974),(1266,12886392896),(1267,16107880560),(1268,1491040),(1274,3383631),(1276,29319698112943135964528654),(1277,3416411),(1280,8855477611151603654824),(1284,1040432130981970062),(1288,19647110820264355939139598),(1292,23878056036510077672480790),(1296,3481969),(1298,14631010397),(1299,12987070831177367224352),(1303,94905289007684416478355482),(1304,309512515282083774287235506190),(1306,37783211921949166198521888),(1309,1040432681274703918),(1313,11142315338119445266446),(1317,10551893420373096783894),(1320,13577312604388730871887),(1321,14631223386),(1322,129207784136843),(1324,129207784038539),(1325,3481963),(1329,127005405601927),(1331,96722588789153246367678496),(1339,105565532823704),(1347,999917328870744214),(1350,1292586425544015904),(1355,2292177233700854658721241505202207),(1358,8634076146574324023500),(1359,11806479192865420607517),(1366,13023964301730452537376),(1374,12765709902292852490266),(1382,1085494518957400233),(1383,12987052816778052313120),(1385,37783211944482009621430304),(1391,126456052252696),(1399,85769960824925),(1400,999917878962176135),(1413,11585037213481465929759),(1417,8191340772507713495179),(1421,10134569094),(1430,106692315775975039995224123),(1436,792729753094414482),(1442,999917324843294803),(1443,34155991687204313848217632),(1445,999917328870326343),(1447,8560329705972183711912),(1451,8523395679932774801543),(1452,10588994098294845562911),(1456,11806479192865622130720),(1463,1085494518957662409),(1469,37783396411922195417628704),(1470,1040455773166428295),(1472,86446239720557494717898774),(1481,111225787599529900205940815),(1483,6494033124652764741768),(1488,15436030048),(1489,123616834470152191827386402),(1493,14564376781),(1498,34156139369260888915304480),(1503,264946977058585738679398121486),(1506,66196547657538609962229900),(1509,11806208973589042167833),(1510,122105197422654854925770786),(1514,4503227309701703537517790568382478),(1516,100059182391311),(1526,1585388571379564576),(1537,1080963972637270070),(1538,1040428282691272873),(1541,1855536378965327904),(1548,19647258443765338347929626),(1550,10551803340134145040398),(1553,8486502191235264069775),(1554,8486502191235264069766),(1558,1040432681274695830),(1560,8523413684433464967302),(1569,127008760782983),(1574,238048294428714),(1580,15436529742),(1581,15436529760),(1584,15436791990),(1586,102265051004955),(1588,12987070831177165439005),(1593,12322934001327489499150),(1594,105557411618831),(1600,98967590600734),(1611,1053944579802652841),(1617,981868288160776281),(1625,102816149790859),(1631,1040432681274704047),(1635,8670969634721742692491),(1638,12987016787981905813536),(1639,8633913992795529773222),(1640,132503232192542),(1645,986374640459923590),(1648,126458467917914),(1650,13355929156955920621615),(1657,96768768655499),(1659,1491059),(1662,129208119345182),(1672,12987016787981637378080),(1674,16175055041),(1675,102265051635847),(1676,37783211921949165929889821),(1686,119857236893723),(1688,32342123337929554871451679),(1700,98967590600824),(1704,37783396411922745173434400),(1707,124806650757288),(1716,981886981401468955),(1717,8670969634171383144587),(1730,132502896558222),(1733,1884190),(1734,942110),(1735,96218408640561),(1737,1040437628540108969),(1738,1711498158918041660),(1742,127001244287006),(1754,792729752825905286),(1758,14630674522),(1759,95662813470735),(1764,12322780866295170981919),(1767,6442835983),(1771,128658296979562),(1773,126458468417626),(1774,15704965226),(1790,32342344752912628957028366),(1793,11806461196059701379097),(1801,111234162421339913628229664),(1802,86441553765684210439553055),(1805,119859653066785),(1809,1053944579064004651),(1812,95664692748331),(1814,86441406191725022686732313),(1817,11585338963454740357151),(1826,12483739706),(1827,104576695564622343550132250),(1832,102258474082319),(1834,117660630597696),(1837,1491068),(1838,1153027620029702304),(1840,837753100084912186),(1852,83571206004825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570490 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e0038049090d 0x3772004c3310a79 0xc290402b80d2 0xde37a801a806b) (w 0x130a01ec22b0035 0x292c00d40418006 0xc07540498d12 0x19e1a8838480c3)) (q (w 0x1bfc00a847b0645 0x2f2c1c381110a52 0x56368866d0e32 0x333a03ccaad144d) (w 0x7ac1518a770552 0x22ec30888ff00d2 0xafc0ea40878006 0x2261818acd0396))) (q (q (w 0x1c645e5864b0169 0x2474143828b0da2 0x39c0428e2d130e 0x224332408d86aa) (w 0x2260f580030606 0x21c48682051a21 0x23fc046801b0112 0x218423383550c22)) (q (w 0x201c47880610082 0x1fac453806910f6 0xb2400188bb006a 0xb2404d403580c2) (w 0xd430380610006 0xd400189cc806b 0xc4af8069114a 0x10603d8d84806b)))) (q (q (q (w 0xc3c786070f41 0x11fc0834035806a 0x22649788be810f 0x9e2049c3cd1401) (w 0xafa04bc1b9036e 0x140c24e409d80c2 0x273443088cd0f8e 0x26a052c09b0c0e)) (q (w 0x274053c00312ba 0x120c67980aa813b 0x2a60f580610552 0x2ae6798a630155) (w 0x2a45008d570536 0x11c053806103d6 0x333a04ec09d006a 0x784150809108ba))) (q (q (w 0x11c03080030392 0x1ec201ac09d006a 0x13ec10c852b007e 0xd41754047835a) (w 0x257c03082c8806b 0x27e2001c003006a 0xa201ac49b093e 0x1af400d40298c2a)) (q (w 0x7c40a78e1501be 0x21843e383530a06 0x23c440388cd11ba 0x6a4301834519ee) (w 0x1ec3654061830e 0x37c02b833f0d7a 0xa7c151830903fe 0x2112048c26f030e))))) (q (q (q (q (w 0x27a44f288470ba2 0x294512804b0122 0x24603082270352 0x1f0446b850303e1) (w 0x1b2c1f98b0b11ca 0x25c34089a3030e 0x6a41a486850d56 0xfbc0028070813b)) (q (w 0x9042718453159a 0x9409b8a2503a2 0x61c04e830300ae 0xd2434089fb0036) (w 0x16c3db40058352 0x268c002885110d6 0x6c04283490d02 0x1840d480a50122))) (q (q (w 0x1041788914800b 0x20cc00d405b83d6 0x23340da886100b6 0x16e301834519ee) (w 0x2aa030c52f00ad 0x6ec038c1eb0552 0x1045df4091844e 0x1404030885b013b)) (q (w 0x391443181eb0546 0xf22052c85313ae 0x157440d806104be 0xc0c0f582a30c6e) (w 0x2dec4f440a78006 0x27944228e5b06aa 0x241c018809c8153 0x9f407a8b4a813b)))) (q (q (q (w 0x120406e809f19e6 0xc241bc8a31050a 0x181c04d80410006 0xa7c15180a7013a) (w 0x24405280a903d6 0x106113805b04de 0xfd41ab806f0235 0xd3407e805710b6)) (q (w 0x14042e8818d0046 0x6ec252886113ae 0x4e40448013029a 0x632009c003010a) (w 0x3914431805701fa 0x214c424886113ae 0x21ec4bc891480df 0x1e8c19080148113))) (q (q (w 0x2b3c4bc88f51cf2 0x133451340158e32 0x3f400a878910fa 0x26c02b806101be) (w 0x5638c80890c0e 0x15c51880fd019d 0x21b44e688dd11be 0x21403780a9002a)) (q (w 0x214c723885a802b 0x241c4d68d5080c3 0x18469888d710ea 0x1aac04b80150c66) (w 0x1a04342891d13f6 0x6c04280130322 0x16c00282270082 0x69c30381b4800b)))))) (q (q (q (q (q (w 0x160028013800e 0x126416580391b69 0x3c041819301be 0xb441a0400f83d6) (w 0x263c5678411001e 0x1b4436c891d0d82 0x1fec15183090706 0x21441aa88cd1182)) (q (w 0x1b44701400f919e 0x3f45c08791123a 0x9cc1a1401581be 0x1b045c08a43003a) (w 0x1acc368891d126e 0x1c94567832d12da 0x24941458287189a 0x5402b88c70446))) (q (q (w 0x1434007801b010a 0x233c1aa85d10a12 0x23043fd85e314a6 0x386c43588cd10a2) (w 0x1602d8005117e 0x24a2007c0df0d79 0x5341aa800f16b2 0x3c402b809a802b)) (q (w 0x1142e8403981be 0xd5445388991152 0x1442688671152 0x2182002c00512e6) (w 0x5423c40418c06 0x2454223848c808b 0x16e0428603071e 0xfec02d80450035)))) (q (q (q (w 0x1046de8741000a 0x1c075404599ee 0x1161a2804500b7 0x1e741908079121d) (w 0x2364464885d124e 0x50a030c005121a 0xcfc14b806f8066 0x34c400d81eb185a)) (q (w 0x18407e80571206 0x217445189b713ce 0x11400282351192 0x1e60b0872480c3) (w 0x18da041c6cf100a 0xa5c18883f503ea 0x218402b8c2d10b6 0x20a048c00303d6))) (q (q (w 0x7ac04880df01fa 0x275c22383d30036 0x20e426886110a6 0x136223804d0b91) (w 0x1345d1842d0c2d 0x1b445338351069e 0x1a1448e84ff1442 0x154c49488210f52)) (q (w 0x246223814d05ee 0x16c400d807b067d 0x2760a683f51a62 0xd403d80850951) (w 0x27448380570136 0x2374223809101be 0xd64788807114e 0x33cc2c180f50139))))) (q (q (q (q (w 0x7ac65f841b04fa 0xa141488b5714a2 0x13f425c861f0036 0x2b3c1e9847d0c4e) (w 0x26c2238ccd1a22 0x1c643428a210c0e 0x2460018929123a 0x1b44048833d14cd)) (q (w 0x20c01a8929123a 0x6c00a89088123 0x15c22383d3013a 0x1ba00ac6070136) (w 0x30b419f82970596 0x235c698801b03d6 0x24406f8057002a 0x20c01a86070136))) (q (q (w 0x1b4416e8a66802b 0x228419f8e3280df 0x24a403d80df00ae 0x1bc48e86c112ae) (w 0xd4303809b002a 0xc441040158106 0x39140a689e9006b 0x10d41e78d1080df)) (q (w 0x1c444ce86f90e32 0xadc382845903ce 0x13f403f8417059e 0x241c1fa87210b62) (w 0x1bc01c80ed01d2 0x25744788807108a 0x5344dc89e9088e 0x1ed41bb406f9c8a)))) (q (q (q (w 0x188c264862703fe 0x1ea448e84fd09fe 0x1fe0a689291042 0x344456780b90929) (w 0x24744fd871903ce 0x1be417140838d02 0x2cc5d18919069e 0x2d1c01083770772)) (q (w 0x188c26684c9096a 0x182425c861f0c36 0x13fc27e807f01be 0x8600184470e42) (w 0xee44ce8461096d 0x8468884650e32 0xfd439084ff0106 0x1fc06f8057107e))) (q (q (w 0x1bc30488390fe2 0x257c4ae8e45088e 0xc00a89e91372 0x8618185a2802b) (w 0x328c19080791a21 0x2842037c8cd0f22 0xb2c019800d1b1e 0x30b403d8309052e)) (q (w 0x7ac03780fd067e 0xc445ea40338042 0xcfc616807b052e 0x6c0f5803301be) (w 0x178c529862d07a6 0x5444b88cd117e 0x18402280050006 0x344407e8128802b))))))) (q (q (q (q (q (q (w 0x26c38c805710da 0x38543038875123a 0x2124435829f1a62 0x21ec022886713ca) (w 0x16002801510ee 0x560d180071399 0x1c4af4033800a 0x1c30381a6808b)) (q (w 0xcc037c87b00c3 0x58c48a4005800a 0xaa40f58cbf04fa 0x1e66ca85968067) (w 0x174663840309f6 0x14aa02ec0030116 0x2d203fc43f0a1a 0xc5c32580838846))) (q (q (w 0x2f141db409180fe 0x1d60d680750442 0x272c1be82d71a92 0x2d8402e80910f42) (w 0xa2c143891506aa 0x1aac36887190676 0x1a04342891d138e 0x6c40388f105ee)) (q (w 0x2f344da409d8272 0x27e18e831703b6 0x263c03f80270169 0x1a6404f8b610db2) (w 0x38c07083dd0566 0x263c023402786aa 0x14c02e8cc70eee 0x46a023c0030116)))) (q (q (q (w 0xfc098839707fa 0x352411f832701ae 0x26d4142804700ea 0x5c1be81ad003a) (w 0x24541aa80270f42 0xe7404e819301be 0x4fc0a481450f8e 0xfec17b85530272)) (q (w 0x6c40388f10c1a 0xc30180eb0066 0x9e04889ca802f 0x180c00b880d0321) (w 0x2374019801b010a 0x1430183fb10c2 0x1d1c026401799ee 0xfe00184128067))) (q (q (w 0x13c13c4017802e 0x2844eb404783b6 0x31ca026c017000a 0x83c00c83ef0dfa) (w 0x1fcc42a8e51051e 0x8744af4019888e 0x217400c801b0042 0xc0c0028853009a)) (q (w 0x1b404c4019802e 0xa142018a5910be 0x75c0f789b5001a 0x15dc40d837b0cba) (w 0xb2c3768359020e 0xc0508303159a 0x6c1aa8085039e 0x181c05080a7122a))))) (q (q (q (q (w 0x14050809b0032 0x14050895f002e 0x181c04d4019802e 0xc00c84128043) (w 0x1b4403380328033 0x110452a83ea8067 0x15c01283051636 0x143dd804d8606)) (q (w 0x644dc80170032 0x395200cc345002f 0x6400b8005009a 0x5400bc01713ca) (w 0x194200bc01700de 0x2dbc07540198c06 0x6a026c017061a 0x24541e083f90aba))) (q (q (w 0xe3c47888dd120e 0x104186860301d6 0x6410c804d19ee 0x1062438017000a) (w 0x56427980730741 0x336c279404d8006 0x1343c180030fde 0x6418680eb16fa)) (q (w 0x6600280170082 0xeac1d68b6f0711 0x5c18680050032 0x6667b80030082) (w 0xa3c019893704e9 0x23744868e23010a 0x6c40388a710c2 0xc342a980930c06)))) (q (q (q (w 0x294200cc019002e 0x33da019c5450a8e 0x661a2805b0032 0x102431785bd05dd) (w 0x1c943bc86910d26 0x454221843f189a 0x1c400d8e23010a 0x26c180891506aa)) (q (w 0x237443088f10aa6 0x10600188a705ee 0xd4c60e89a50399 0x10ca026c861027e) (w 0x86420c810700ee 0x166c1f785db0aee 0x7f4672858f087a 0xa1462687250e7a))) (q (q (w 0x21402689250f8e 0xd54038801b1c46 0x241c46e8861122a 0x14c40208493114e) (w 0x5c00c81b50006 0xc8c077404f800a 0x126c25d8523085a 0xec4b1808a80a7)) (q (w 0x163c156822107de 0x1cac16b8535073e 0x13ec204864b035a 0x23429480b50f42) (w 0x1fc21e844300a6 0x3134392873d03fa 0x24943e382870516 0x6c7118085009a)))))) (q (q (q (q (q (w 0x154c48a807106aa 0x241c430880711e2 0xc5668493114e 0x1400c8041009e) (w 0x104c00b88dd036a 0x89c42240418006 0x213c72d404d8082 0x13e22388610f8e)) (q (w 0xf1c5788251096d 0x2a744a1800d0756 0xc18084190746 0x3334596891480a7) (w 0x257c027805309f6 0x229c48388dd10c2 0x64002804d121a 0x1060208017036a))) (q (q (w 0x1eb4431804b0dad 0x1c92026c8530082 0x39842948a090092 0x3f427d83e500be) (w 0xe4c236824501be 0xc043f789a7068e 0x275c001884d09b2 0x214c0028019009a)) (q (w 0x4fc0ff4049802e 0xa8c31b83090316 0xb2c089404d8006 0xe0c311852909f6) (w 0x292c48e86d10e32 0x104025804d0036 0x1400c83010092 0x134714404f8006)))) (q (q (q (w 0x2284632819f074e 0x12400c8017009e 0x1c645f6841c809f 0x6443b6891d07de) (w 0x12c35e801b010a 0x4e402084510092 0x37c25b83b90726 0x640028301009e)) (q (w 0x16a467240538006 0x1cfc6348535081a 0x296c4c786a30236 0xa1c399878d0d16) (w 0xc8418c86c50d8e 0x66c1a18c19063e 0x67c35e801b0446 0x226c3fb88a10f66))) (q (q (w 0xe4c228813900a6 0x154c02780df0862 0x16ec0248041002e 0xc00c80050602) (w 0x340ac8392809f 0xb9419b82cb01fa 0xc043f782a3192e 0x250c00640538006)) (q (w 0x292a02ec0030746 0xecc06f84b9151a 0x8642898515150e 0xc043f7805d09f6) (w 0x354445440678006 0x19c4cd846d09f6 0x5c02780530036 0xc043f780490082))))) (q (q (q (q (w 0x13e0018019000a 0x28ba007c00f0099 0x3c00d8dcf04c6 0x3e1aa87b9027e) (w 0x159c06f81d7129d 0x88c2bb83c1150e 0x17400d82191b9e 0x235c46f800f00a6)) (q (w 0x5c18087ef009e 0xc0248019000a 0x126038801a801f 0x3e020800f0041) (w 0xfa026c0030c6d 0x42007c015001e 0x3c4af40158c12 0x10400c8005002a))) (q (q (w 0x544af400f801e 0x12c03e87ae802b 0x21b4002801900ce 0x5c43a88490446) (w 0x3c14f8c7510ce 0x184007887b0042 0x3c4f2800f10f6 0x1c02007c0c3000b)) (q (w 0x4041ef4017800a 0x1061c980198006 0x7a418382bf0145 0xc23a404b8202) (w 0x14e001848a809f 0xee420e83ef0ed9 0x345c54384b70432 0xc041ef80410032)))) (q (q (q (w 0x14c46e40198006 0xa240064061921a 0x6c154804b0596 0x2374044807b010a) (w 0x3c430804f119a 0x9b40028961114e 0x2e82033c00510c2 0x1be670835516f6)) (q (w 0x1400b80671156 0x1c600288aa80cf 0x14038806f048d 0x25540078067002e) (w 0x19e0028961000a 0x3428984030129 0x1045d0406f8f8e 0xd1c236810100de))) (q (q (w 0x4e418080ff0726 0x1409f89550006 0x1060388067001e 0x1be1aa8081031d) (w 0x107402583ef0649 0x12dc68b82190772 0xe4c6128a871846 0xc180806f01be)) (q (w 0x12c6df406f914e 0xf7c105889f0032 0x1bc30288d50006 0x14038804112aa) (w 0x25840338017001e 0x2d14513400f800a 0x24744fd871909c2 0x5e00185010d02)))))))) (q (q (q (q (q (q (q (w 0x3e002800f0f99 0x14007800712a9 0x1c94344865e800b 0x3e001871913ea) (w 0x66001815900e5 0xc40e84470069 0x90c12d800a806b 0xa0413f81e102da)) (q (w 0x2140d7801b054a 0x267c2d8827100f6 0x39448387a107ea 0x35a422380350072) (w 0x257c7228a53136e 0x207411386091372 0x300a005c00300d2 0x1a441b822d1a2a))) (q (q (w 0x171413f40358006 0x1c5403d82a50ca6 0x211c2808abd177e 0x20fc69883f50036) (w 0xd406f895f00ae 0x6ec4188835106e 0x42c034800b1056 0x12d422d80548017)) (q (w 0x91201ac0030962 0x95c531827119b6 0x111c01582a505fa 0x257c4db8e5b043a) (w 0x2c0478d1500d2 0xe60348e450006 0x2fc4af830100c1 0x6c04280151c8a)))) (q (q (q (w 0x2c30780690072 0x257a01cc0691372 0xe408580418022 0xd2005c0690016) (w 0x2eac10940358236 0x69c03480288073 0x25840058029800e 0xc3ad400b80d2)) (q (w 0x1f3c00589dc8097 0x12d2005c00b00d2 0xc27a40558006 0x19e00184b080c3) (w 0x1fba037c0030239 0xc37040718006 0x1ee0018b5680e7 0x35aa03ec0031625))) (q (q (w 0xc1cb40818006 0x23600183de8113 0xd5a049c0031285 0xc0ae40958006) (w 0x26e0018d148133 0x45204ec00304cd 0xc13d409f8006 0x28e001839c8143)) (q (w 0x6a001c00308d9 0x7b400d40a58472 0x2a613e801a814f 0x22a055c1eb0035) (w 0xa8400d408b84de 0x2c61378b4e815b 0x6a059c26f1861 0x2ce400d40b9980a))))) (q (q (q (q (w 0x2f6500801a8177 0x6a05fc26f0ee9 0x77c00d40c59966 0x286050801a818f) (w 0x6a066c1f90035 0x120c00d40cf9b26 0x34e137810c8037 0x85c22082090161)) (q (w 0x144ee40b18606 0xb8429440d78016 0x36e005803e81b3 0x2ed2029c30100a5) (w 0x146c5405180a2 0x1c4ed40dd8016 0x6e050801a800f 0x28600580051b19))) (q (q (w 0x13ec465830100b9 0x1fb41aa89db0ba2 0x1f743e987d10fd6 0x28467e800b000a) (w 0x176005800501ba 0x2e5c016806f0041 0x8fc6688c81072a 0xdf402e80f90076)) (q (w 0x1f3c3f580db01ba 0x86005800501ae 0x21a016c6030091 0x1c40f78469055e) (w 0x3744ed805d00f6 0x35c3e780210077 0xea010c00b000a 0x35c3e78021035a)))) (q (q (q (w 0x232010c00b000a 0x35c3e787dd0036 0x2c00280db0fd6 0x1fac01680da8037) (w 0x1400d80d70f9e 0xe4c696401b8016 0x192c210402d8272 0xe0c31183190a52)) (q (w 0xa2c4c786d1159e 0x306436386c1050e 0x88c3ee802d0686 0x180c4ed8d9d01fa) (w 0x1f2c06b87cf0fd6 0x1e941a987d70fbe 0x2c00287d10fa6 0xc27d835a805b))) (q (q (w 0x88c1a181391a5a 0x276c360898f1b3a 0x1d7436886d90c06 0x6c06e802d02ca) (w 0x1fac01087a506a6 0x2c00287d30fa2 0x160058005000e 0x12003c07f0105)) (q (w 0xb0c002400b8672 0x8611e80048037 0x12016c0a50009 0x57c002403b8616) (w 0x1760ad80048093 0x12037c1570009 0x54c002407186d6 0x21e1a580048107)))))) (q (q (q (q (q (w 0x542046c00b0451 0xb24002400b8016 0xf601e80048143 0x12052c3690009) (w 0xb1c00240d7857a 0x376118800481b7 0x12039c0730009 0xccc002407d80fa)) (q (w 0x206040800481cf 0x12074c3810009 0x397400240ed8e1a 0x3c609d800481df) (w 0x1207ac3db0009 0xdc00240998132 0x3de3b98004806f 0x1207cc7d90009))) (q (q (w 0x31400240ff8576 0x3360668004818b 0x12031c0630009 0x2b40634005805e) (w 0x11bc04e800c805f 0xdfc049409d8602 0xf54180809d0c02 0x30c0504093876a)) (q (w 0xbe01781d4813b 0x226a04ec09d12c1 0xbc06640338066 0xcac073402f807a) (w 0x35c01740c7815a 0x2e2017ccf70036 0x31400640ad815a 0x35c04e80a9014e)))) (q (q (q (w 0x33dc017808704c2 0x29c05681d4814f 0x2740178cf70036 0x2b62808c0a814f) (w 0x75205cc4970151 0x274067801b006e 0xde67b802f007e 0x29c01780cb0175)) (q (w 0x28ea017c037092e 0x2ac05e82970b9e 0xb406380a8806f 0xbc01b80ab061a) (w 0xde01780a1013a 0xf41868acd01cd 0x2740178037005a 0xbc01b80ab0172))) (q (q (w 0xb601780a1013a 0x1ca2017c29d04f1 0x13c67b4037801e 0x1a240cc813c807b) (w 0x13e02f808a807f 0xa1c14580910191 0x1b4438c808b800e 0x76c11282788123)) (q (w 0x276071869b01c2 0x1ccc34b81db005d 0xc5c33b402f8516 0x1c39286db005e) (w 0x2dc071828b013a 0x24448e81911496 0x1e0488937010a 0x11a017c4430849))))) (q (q (q (q (w 0x2f3439982b30d2e 0x2a7a023c0970516 0x2bbc3e3871d1396 0x3fc6a480ed013b) (w 0xa2c04887a106fa 0x1a41a282f7050e 0x180c48a88f1100e 0x24743688681138e)) (q (w 0xd840fd8026814f 0xe1413b802785b2 0x1b4438c80a7070e 0xbdc342891d0d56) (w 0x23c44038069068a 0x9e2053c603122a 0x1a74000801d011a 0xa1c05b8733008e))) (q (q (w 0x1cc051800c803b 0x237427d8aef0062 0xc1c2af80f8808f 0x12e4184805501d2) (w 0x17d41af8ad3146a 0x18ac2f984ce80e7 0x14ac29484490886 0x271c4c7809100fe)) (q (w 0x1b9435386ad126e 0xa1c1458bcd003a 0xfbc1a68078803b 0xee40108dc9010e) (w 0x12e403d8055001a 0x1bf439287790a52 0x11c039801d007e 0x64406f813901b6)))) (q (q (q (w 0xbdc2c180a71496 0xb404285530b76 0x1a41a280eb0c1a 0x245446e88f1100e) (w 0x224466401d8c06 0xee447683ef07ea 0x2a7c25c87c700aa 0x201c32589cb016a)) (q (w 0x247438c86d111e2 0x182010c0850326 0x2bbc0188075009e 0xb5c38e8d4909f6) (w 0x271c48a88dd0042 0x64c48e86d10d02 0x863d0802d010a 0x233404c80490019))) (q (q (w 0x3f40108139002e 0xa1c14580070f42 0x1a41a2855305ee 0x245446e88f1100e) (w 0x2dbc5668603120e 0xf400e830d16fa 0x2140c98cf701d6 0x9c5084021805a)) (q (w 0x1c640108a19130e 0x21417b8193123a 0x201c0348345005a 0x180c48a88dd11e2) (w 0x1444005402199ee 0x3440b940278a02 0x1ac36985f30cf2 0x10341248a9f1a32))))))) (q (q (q (q (q (q (w 0x136401a80f50016 0x12e4056400b8272 0xfd46e4809513ea 0x3740ea4047810a) (w 0x264005800d01fe 0x7c0138047119a 0x19ac33a80f30002 0x2f344e5865b0cc2)) (q (w 0xa1c06f830d16fa 0x154c00387a10516 0x241c4788807122a 0x605b802d05ee) (w 0x18407a80650019 0x13ec577803101ee 0x161c6e4400b91ba 0x114c1dc82790bd2))) (q (q (w 0xc1c033805503ae 0x12e435789f50ea6 0x2b4c3bc876f0612 0xd7c005862f146a) (w 0x21409c80010bea 0x241c48a88dd005a 0x606f830d16fa 0xd400680190139)) (q (w 0x23344e386d10132 0x64400b8681123a 0xa2c00387a10002 0x2142a982f7050e) (w 0x23744788807005a 0xc345be8907122a 0x1614318400181be 0x2243e38363124a)))) (q (q (q (w 0x11c6e488cd07de 0x14a425c80550772 0x1bf448a88dd0016 0x21401f87790e4a) (w 0x64400b88cc8017 0x3400581390092 0x8406f800101b6 0x241c5668b6f16fa)) (q (w 0x237448a801d061a 0x180c30680eb068a 0x21467b803d00d2 0x363406183fb005a) (w 0x2e1f488dc8003 0x21a000c05b0001 0x35c0814017814a 0x28200cc02500ae))) (q (q (w 0x644af401d8002 0x22c42340198002 0x7e41c88370f0a 0x316c56f88e10121) (w 0x25c00f86131002 0x247435586d10e32 0x2145088a4b0d0a 0x7400c8960803f)) (q (w 0x24448e897a8033 0x1a9447887a1100e 0x289a010c0850c12 0x1c41a84cd0086) (w 0x20e43c28011108a 0x377472d80210fe2 0xb4000831513d2 0x229400c89b90aa6))))) (q (q (q (q (w 0x7a003c95f13ca 0x286200fc30f01ca 0x23b448e85570122 0x76406040219496) (w 0x11c04a83b90972 0x14041fa802101be 0x20e4008883d1bb6 0x316c56f801f0fe2)) (q (w 0xb40428dd71002 0x229400c8c590002 0x1c630800713ca 0x1e00080a113be) (w 0x171c398828d0ae9 0x111c5c98e130812 0x1a1451086290066 0x394525891d0e32))) (q (q (w 0x14c3c8401f8b3a 0x14425c800f0e52 0x2143c080010926 0x20d2007c447005a) (w 0x14400884b9006e 0xb4223844f12be 0x167441b87f10002 0x1e14423883f1082)) (q (w 0x7a008cbd91062 0x1a40478e5b0c12 0x1e4c2ce800e803f 0x154c002801f0f46) (w 0x1c01580010136 0x64034895f005a 0x1c03489b9000e 0xb400c80690022)))) (q (q (q (w 0x277c003809b0aa6 0x1a44b0800700d2 0x1e0038029000e 0xc0401280810075) (w 0xfbc476400f8002 0x2cc00683b901e2 0x15c01280d701be 0xc0c016895f1372)) (q (w 0x741ae89610002 0x257a008c01d008a 0x26e200cc0df0726 0xb44f289b705f2) (w 0x210460183d2803b 0x744168837108a 0x17e400c401d805a 0x13ec2cd80d88033))) (q (q (w 0x271c1f580030bb6 0xe48e87190d02 0xd8c6348167153d 0x4e402e827115de) (w 0x19e436887190006 0x23c472d8681123a 0x10f41428015100e 0xc00c8a4a8007)) (q (w 0x21404f843f0886 0x27944f489b90d4a 0x4180801d005a 0xe000804112be) (w 0x2c03f8471005d 0x1be438c84df086e 0x1a04342891d13f6 0x46a005c8f10a02)))))) (q (q (q (q (w 0x7dc04a83b7081e 0x4e40058a4b01be 0x37f45df82850f8e 0xb404286a507ea) (w 0x124c00381090002 0x396c4dc85010c12 0x27944f48ddd14a6 0xc00e80010046)) (q (w 0x12a005c95f0022 0x1dc06a800d0236 0x6b40c2818300da 0x2f644188bbf0272) (w 0x8c2808007005a 0x1eac4af88350002 0x14042e8834d06c6 0x20fc4228847106a))) (q (q (w 0xc005882d106e 0x2844ef89610022 0x302001c0130002 0x2ba005c0fb078e) (w 0xcc41c680d30dd6 0x13400381b3026a 0xb4000809b0162 0x9ac621800300d2)) (q (w 0x3c06b800d0072 0xc04d830300c6 0x6c6ab400f8002 0x6cc000800901de) (w 0x19ea004c0070006 0x17c02c81d50716 0x1f400d8087002e 0x2c006804907ca)))) (q (q (q (w 0x1a418080930012 0xc0d980990002 0x3c034895f000e 0xc03489610006) (w 0x26e44578a528013 0x2144dc400b9cb6 0xac01680690016 0x62c00480110006)) (q (w 0xc03489df009a 0x21c05f81848017 0x1c400381b3005a 0x2a5c529400f8006) (w 0x3402584b91372 0x8c007806f0106 0xc0348007000a 0xac4af8001005a))) (q (w 0x1a4004801113be 0xc047800b0006 0x6001806912c2 0x2002c09b0005) (w 0xc0348005008a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  intro h59 h72 h79 h89 h95 h97 h103 h112 h119 h124 h125 h126
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u25 := (R u89 Z1235 89)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u89 (R u82 (R u65 Z864 65) 82) 89)
  have good : Claims4 f s2570490 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4007,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z983 18),Z1888,(R (R Z3017 u124 124) u126 126)⟩,⟨⟨Z317,Z4081,Z317,Z317⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3462⟩,⟨⟨Z558,(R Z4157 u126 126),Z558,Z558⟩,(R u89 Z1369 89),Z2332,Z3703⟩,⟨Z719,(R (R Z1628 u31 31) u64 64),(R Z2699 u124 124),Z3920⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,(R u98 Z1936 98),(R u59 Z3080 59)⟩,⟨⟨(R u72 Z397 72),(R Z4109 u103 103),(R u72 Z397 72),(R u72 Z397 72)⟩,(R u72 Z1214 72),Z2197,Z3525⟩,⟨Z601,Z1413,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3762⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z2762,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4046,(R u72 Z186 72),(R u72 Z186 72)⟩,(R Z1072 u81 81),Z2014,Z3319⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u89 Z1267 89),Z2230,Z3589⟩,⟨Z622,(R (R (R Z1470 u25 25) u31 31) u61 61),Z2541,Z3816⟩,⟨(R u18 Z890 18),Z1780,Z2878,Z3956⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4063 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),Z2102,Z3418⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,(R u18 Z1306 18),(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨(R Z665 u79 79),Z1515,(R (R Z2641 u119 119) u123 123),Z3856⟩,⟨Z950,(R u98 Z1836 98),Z2912,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4015 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R (R Z1901 u97 97) u103 103),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u72 Z332 72),Z4091,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1186,(R u98 Z2158 98),Z3467⟩,⟨⟨Z565,(R Z4161 u126 126),Z565,Z565⟩,Z1394,Z2341,Z3729⟩,⟨Z723,Z1645,(R (R Z2721 u55 55) u61 61),Z3925⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4033 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1048,(R u98 Z1943 98),(R Z3097 u64 64)⟩,⟨⟨(R u72 Z401 72),(R (R Z4113 u103 103) u126 126),(R u72 Z401 72),(R u72 Z401 72)⟩,(R u72 Z1218 72),Z2209,Z3539⟩,⟨Z610,Z1425,(R (R Z2458 u47 47) u64 64),Z3769⟩,⟨Z793,(R u34 (R Z1729 u2 2) 34),Z2779,Z3943⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4050,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1077 18),Z2025,Z3327⟩,⟨⟨(R u65 Z447 65),Z4129,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u89 Z1274 89),Z2240,Z3596⟩,⟨Z632,(R u89 Z1479 89),(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u82 Z906 82),(R (R Z1794 u97 97) u103 103),(R (R Z2884 u55 55) u64 64),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),Z4068,(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,(R u82 Z1120 82),(R Z2112 u97 97),Z3427⟩,⟨⟨Z524,Z4145,Z524,Z524⟩,(R u89 (R u82 Z1322 82) 89),Z2309,Z3641⟩,⟨(R Z670 u79 79),Z1528,(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨Z960,(R u98 Z1840 98),(R (R Z2937 u25 25) u61 61),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4020,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R u34 Z1910 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u72 Z388 72),(R Z4099 u124 124),(R u72 Z388 72),(R u72 Z388 72)⟩,Z1197,Z2166,Z3493⟩,⟨⟨Z588,(R Z4165 u124 124),Z588,Z588⟩,Z1401,Z2345,Z3738⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1653 u95 95),Z2733,Z3930⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4038 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1057,(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u72 Z405 72),Z4117,(R u72 Z405 72),(R u72 Z405 72)⟩,(R u72 Z1225 72),(R Z2219 u123 123),Z3545⟩,⟨Z614,Z1437,Z2488,Z3799⟩,⟨(R u72 Z817 72),(R u98 Z1739 98),Z2795,Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4055,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),(R (R Z2058 u103 103) u112 112),Z3337⟩,⟨⟨(R Z483 u2 2),(R Z4133 u112 112),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u89 (R Z1285 u81 81) 89),Z2253,Z3614⟩,⟨Z643,Z1502,(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),Z2900,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z281,Z4072,Z281,Z281⟩,Z1132,(R u34 Z2119 34),Z3439⟩,⟨⟨Z531,(R Z4149 u124 124),Z531,Z531⟩,(R u82 Z1329 82),Z2324,Z3661⟩,⟨Z695,Z1538,Z2665,Z3874⟩,⟨(R Z964 u81 81),Z1854,Z2966,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4025 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,(R u34 Z1918 34),(R u59 Z3073 59)⟩,⟨⟨(R u72 Z393 72),(R (R Z4105 u103 103) u112 112),(R u72 Z393 72),(R u72 Z393 72)⟩,Z1210,Z2179,Z3500⟩,⟨Z594,Z1407,(R (R Z2378 u112 112) u126 126),Z3758⟩,⟨Z778,(R Z1657 u95 95),(R (R Z2752 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4042,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,Z1064,(R (R Z1983 u47 47) u55 55),(R u127 Z3299 127)⟩,⟨⟨(R u1 Z421 1),Z4121,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1230,Z2223,Z3568⟩,⟨Z618,Z1447,Z2525,Z3806⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,(R Z2805 u126 126),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4059,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z2088,Z3375⟩,⟨⟨Z498,(R Z4137 u112 112),Z498,Z498⟩,(R u18 Z1299 18),Z2276,Z3618⟩,⟨Z653,Z1509,Z2623,Z3848⟩,⟨Z923,(R u98 Z1826 98),(R Z2907 u119 119),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z293,Z4076,Z293,Z293⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2132 34),Z3452⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,(R u59 Z1350 59),(R Z2328 u125 125),Z3684⟩,⟨Z713,(R Z1552 u126 126),Z2680,Z3879⟩,⟨(R u18 Z971 18),Z1874,Z2978,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4009,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z985 18),Z1898,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z318,Z4083,Z318,Z318⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3463⟩,⟨⟨(R Z559 u79 79),Z4158,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u89 Z1370 89),Z2333,Z3704⟩,⟨Z720,(R (R Z1629 u31 31) u64 64),Z2700,Z3922⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R u98 Z1937 98),(R u59 Z3081 59)⟩,⟨⟨(R u72 Z398 72),(R Z4110 u103 103),(R u72 Z398 72),(R u72 Z398 72)⟩,Z1215,Z2201,Z3528⟩,⟨Z605,Z1418,Z2446,Z3763⟩,⟨Z787,(R u34 Z1719 34),Z2767,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4047,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1074 u81 81),Z2016,Z3321⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z4126,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,(R u89 Z1268 89),Z2233,Z3591⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R u18 Z891 18),Z1781,(R (R Z2880 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4064 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),Z2103,Z3420⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,(R Z1311 u25 25),(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨(R Z666 u79 79),Z1516,(R (R Z2642 u119 119) u123 123),Z3857⟩,⟨Z951,(R u98 Z1837 98),(R u59 Z2914 59),(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4017,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R (R Z1904 u97 97) u103 103),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4093,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1187,(R u98 Z2160 98),Z3488⟩,⟨⟨Z575,Z4162,Z575,Z575⟩,Z1395,Z2342,Z3730⟩,⟨Z726,Z1647,(R (R Z2722 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u72 Z402 72),Z4114,(R u72 Z402 72),(R u72 Z402 72)⟩,(R u72 Z1222 72),Z2211,Z3540⟩,⟨Z611,Z1426,(R (R Z2459 u47 47) u64 64),Z3773⟩,⟨Z796,(R u98 Z1735 98),Z2782,Z3944⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4051,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),Z2028,Z3328⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4130,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,(R u89 Z1277 89),Z2241,Z3602⟩,⟨Z633,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u82 Z907 82),(R (R Z1795 u97 97) u103 103),Z2896,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4069,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R u82 Z1121 82),(R Z2114 u97 97),Z3428⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,(R u89 (R u82 Z1323 82) 89),Z2311,Z3642⟩,⟨Z671,Z1529,Z2647,Z3866⟩,⟨Z961,(R u98 Z1841 98),(R u89 Z2958 89),(R (R Z3979 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4022 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1010 82),(R u34 Z1912 34),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u72 Z389 72),(R Z4101 u126 126),(R u72 Z389 72),(R u72 Z389 72)⟩,Z1200,Z2170,Z3495⟩,⟨⟨Z590,(R Z4166 u126 126),Z590,Z590⟩,Z1402,Z2362,Z3739⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1654 u95 95),(R (R Z2747 u119 119) u125 125),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,Z1955,(R Z3202 u61 61)⟩,⟨⟨(R u1 Z408 1),Z4118,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1226,(R Z2220 u123 123),Z3546⟩,⟨Z615,(R Z1442 u124 124),Z2511,Z3800⟩,⟨(R u72 Z820 72),(R u98 Z1740 98),(R Z2800 u126 126),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4056 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),Z2064,Z3339⟩,⟨⟨(R Z484 u2 2),(R Z4134 u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u89 (R Z1286 u81 81) 89),Z2258,Z3615⟩,⟨Z650,Z1503,Z2594,Z3833⟩,⟨(R u82 Z914 82),(R u34 Z1803 34),Z2903,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z282,Z4073,Z282,Z282⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3445⟩,⟨⟨Z536,(R Z4150 u124 124),Z536,Z536⟩,(R u82 Z1331 82),(R Z2325 u125 125),Z3670⟩,⟨Z697,Z1540,Z2670,Z3875⟩,⟨(R Z966 u81 81),Z1855,Z2971,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4026,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u34 Z1922 34),(R u59 Z3074 59)⟩,⟨⟨(R u72 Z394 72),(R Z4106 u103 103),(R u72 Z394 72),(R u72 Z394 72)⟩,(R u72 Z1211 72),(R u59 Z2180 59),Z3506⟩,⟨Z595,Z1410,(R (R Z2379 u112 112) u126 126),Z3759⟩,⟨Z780,(R u34 (R u1 Z1663 1) 34),Z2753,Z3935⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4043,(R u72 Z172 72),(R u72 Z172 72)⟩,Z1065,(R (R Z1984 u47 47) u55 55),(R (R (R Z3316 u112 112) u124 124) u126 126)⟩,⟨⟨(R u1 Z424 1),(R Z4122 u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u89 Z1262 89),Z2224,Z3572⟩,⟨Z619,Z1455,(R (R Z2537 u81 81) u97 97),Z3808⟩,⟨(R u18 (R u1 Z840 1) 18),Z1751,Z2859,Z3953⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4060,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2091,Z3378⟩,⟨⟨(R Z509 u66 66),(R Z4138 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1302 18),Z2281,Z3619⟩,⟨Z654,Z1510,Z2624,Z3849⟩,⟨Z941,(R u98 Z1827 98),(R Z2908 u119 119),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z300,(R Z4077 u124 124),Z300,Z300⟩,(R Z1176 u95 95),(R u34 Z2135 34),Z3456⟩,⟨⟨Z547,Z4154,Z547,Z547⟩,(R u59 Z1351 59),Z2329,Z3686⟩,⟨Z714,Z1606,Z2692,Z3881⟩,⟨(R u18 Z972 18),Z1877,Z2989,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4011,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R (R Z1899 u97 97) u103 103),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z320,(R Z4085 u112 112),Z320,Z320⟩,Z1182,(R u98 Z2154 98),Z3464⟩,⟨⟨(R Z560 u79 79),Z4159,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u89 Z1381 89),Z2335,Z3706⟩,⟨Z721,(R (R Z1630 u31 31) u64 64),Z2710,Z3923⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,(R u98 Z1938 98),Z3085⟩,⟨⟨(R u72 Z399 72),(R Z4111 u103 103),(R u72 Z399 72),(R u72 Z399 72)⟩,(R u72 Z1216 72),Z2205,Z3536⟩,⟨Z606,Z1421,Z2453,Z3764⟩,⟨Z789,(R u34 Z1720 34),Z2776,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4048 u124 124),Z194,Z194⟩,(R Z1075 u81 81),Z2017,Z3323⟩,⟨⟨(R u65 Z443 65),Z4127,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u89 Z1271 89),Z2235,Z3594⟩,⟨Z630,(R (R (R Z1473 u25 25) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u18 Z894 18),Z1782,(R (R Z2881 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4065,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),Z2106,Z3422⟩,⟨⟨Z518,Z4143,Z518,Z518⟩,(R u89 (R u82 Z1316 82) 89),(R (R Z2302 u47 47) u61 61),Z3637⟩,⟨(R Z667 u79 79),Z1525,(R Z2644 u123 123),Z3858⟩,⟨Z952,(R u98 Z1838 98),(R u59 Z2915 59),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4018,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1007 82),Z1905,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u72 Z384 72),Z4095,(R u72 Z384 72),(R u72 Z384 72)⟩,Z1189,(R u98 Z2161 98),Z3489⟩,⟨⟨Z581,(R Z4163 u124 124),Z581,Z581⟩,Z1397,Z2343,Z3733⟩,⟨Z735,Z1650,(R (R Z2724 u55 55) u61 61),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1052,(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u72 Z403 72),(R Z4115 u112 112),(R u72 Z403 72),(R u72 Z403 72)⟩,Z1223,Z2214,Z3542⟩,⟨Z612,Z1428,(R (R Z2460 u47 47) u64 64),Z3774⟩,⟨(R u72 Z814 72),(R u98 Z1736 98),Z2783,Z3945⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4053 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),(R u72 Z2053 72),Z3333⟩,⟨⟨(R u65 Z450 65),(R Z4131 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u89 Z1280 89),Z2242,Z3604⟩,⟨Z634,Z1500,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u82 Z909 82),Z1799,Z2897,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4070 u112 112),(R u72 Z275 72),(R u72 Z275 72)⟩,Z1126,(R Z2115 u97 97),Z3432⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,(R u82 Z1325 82),Z2317,Z3644⟩,⟨Z693,Z1532,Z2652,Z3868⟩,⟨Z962,Z1850,(R (R Z2959 u123 123) u125 125),(R (R Z3980 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1011 82),(R u34 Z1916 34),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u72 Z391 72),(R Z4103 u103 103),(R u72 Z391 72),(R u72 Z391 72)⟩,(R Z1205 u8 8),(R u59 Z2173 59),Z3496⟩,⟨⟨Z591,(R (R Z4167 u124 124) u126 126),Z591,Z591⟩,Z1404,Z2364,Z3741⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1655 u95 95),(R (R Z2748 u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,Z1059,(R (R Z1979 u47 47) u55 55),(R u127 Z3251 127)⟩,⟨⟨(R u1 Z411 1),Z4119,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u72 Z1227 72),(R Z2221 u123 123),Z3547⟩,⟨Z616,(R Z1444 u124 124),Z2512,Z3801⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1742 98),(R Z2801 u126 126),Z3950⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1095 18),Z2070,Z3341⟩,⟨⟨Z486,(R Z4135 u112 112),Z486,Z486⟩,(R u89 (R Z1287 u81 81) 89),(R (R Z2270 u112 112) u124 124),Z3616⟩,⟨Z651,Z1504,(R u59 Z2602 59),Z3835⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1810 34),Z2904,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4074,(R u72 Z287 72),(R u72 Z287 72)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2126 34),Z3447⟩,⟨⟨Z541,(R Z4151 u126 126),Z541,Z541⟩,(R u82 Z1332 82),(R Z2326 u125 125),Z3680⟩,⟨Z701,(R Z1548 u126 126),Z2671,Z3877⟩,⟨(R Z967 u81 81),Z1866,Z2972,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R u34 Z1924 34),(R u59 Z3075 59)⟩,⟨⟨(R u72 Z395 72),(R Z4107 u103 103),(R u72 Z395 72),(R u72 Z395 72)⟩,Z1212,(R u59 Z2186 59),Z3517⟩,⟨Z599,Z1411,(R (R Z2381 u112 112) u126 126),Z3760⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),Z2755,Z3936⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4044,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1069,Z2011,Z3317⟩,⟨⟨(R Z429 u25 25),(R Z4123 u126 126),(R Z429 u25 25),(R Z429 u25 25)⟩,(R u89 Z1264 89),Z2228,Z3575⟩,⟨Z620,(R (R Z1468 u25 25) u31 31),(R (R Z2538 u81 81) u97 97),Z3809⟩,⟨(R u18 Z886 18),Z1763,Z2871,Z3954⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4061,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),Z2093,Z3405⟩,⟨⟨(R Z510 u66 66),(R (R Z4139 u112 112) u124 124),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),Z2285,Z3620⟩,⟨Z663,Z1512,Z2630,Z3854⟩,⟨Z948,(R u98 Z1828 98),(R Z2909 u119 119),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z314,(R Z4078 u126 126),Z314,Z314⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3458⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,(R u59 Z1361 59),Z2330,Z3688⟩,⟨Z716,Z1617,(R Z2694 u124 124),Z3918⟩,⟨(R u18 Z981 18),Z1886,Z2991,(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4013 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R (R Z1900 u97 97) u103 103),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u72 Z329 72),Z4088,(R u72 Z329 72),(R u72 Z329 72)⟩,Z1184,(R u98 Z2157 98),Z3465⟩,⟨⟨(R Z564 u79 79),(R Z4160 u124 124),(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1392 u95 95) u123 123),Z2339,Z3726⟩,⟨Z722,(R (R Z1631 u31 31) u64 64),Z2719,Z3924⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1044,(R u98 Z1942 98),Z3091⟩,⟨⟨(R u72 Z400 72),(R (R Z4112 u103 103) u124 124),(R u72 Z400 72),(R u72 Z400 72)⟩,Z1217,Z2207,Z3538⟩,⟨Z607,Z1423,(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨Z790,(R u34 Z1723 34),Z2778,Z3941⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4049 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1076,Z2019,Z3325⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4128,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,(R u89 Z1273 89),Z2236,Z3595⟩,⟨Z631,(R u89 Z1478 89),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,(R (R Z2883 u55 55) u64 64),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z244,(R Z4067 u103 103),Z244,Z244⟩,(R u82 Z1119 82),Z2109,Z3424⟩,⟨⟨Z519,Z4144,Z519,Z519⟩,(R u89 (R u82 Z1319 82) 89),Z2307,Z3639⟩,⟨(R Z668 u79 79),Z1527,(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨Z953,(R u98 Z1839 98),(R u59 Z2926 59),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4019,Z88,Z88⟩,(R u82 Z1008 82),(R u34 Z1906 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u72 Z386 72),Z4097,(R u72 Z386 72),(R u72 Z386 72)⟩,Z1191,(R u98 Z2163 98),Z3491⟩,⟨⟨Z586,(R Z4164 u126 126),Z586,Z586⟩,Z1400,Z2344,Z3735⟩,⟨(R (R Z747 u31 31) u47 47),Z1651,(R (R Z2726 u55 55) u61 61),Z3929⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,(R u98 Z1949 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u72 Z404 72),Z4116,(R u72 Z404 72),(R u72 Z404 72)⟩,(R u72 Z1224 72),(R Z2217 u123 123),Z3543⟩,⟨Z613,Z1432,(R Z2461 u64 64),Z3794⟩,⟨Z815,(R u98 Z1737 98),Z2789,Z3946⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4054,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),(R u72 Z2056 72),Z3335⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R Z4132 u126 126),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,(R u89 (R Z1282 u81 81) 89),Z2247,Z3613⟩,⟨Z637,Z1501,(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z2898,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4071,(R u72 Z276 72),(R u72 Z276 72)⟩,Z1129,Z2117,Z3434⟩,⟨⟨Z530,Z4148,Z530,Z530⟩,(R u82 Z1328 82),(R Z2323 u125 125),Z3651⟩,⟨Z694,Z1534,Z2664,Z3873⟩,⟨Z963,Z1852,Z2965,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4024,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R u34 Z1917 34),(R u59 Z3042 59)⟩,⟨⟨(R u72 Z392 72),(R Z4104 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,(R Z1208 u8 8),(R u59 Z2178 59),Z3498⟩,⟨Z593,Z1406,(R (R Z2376 u112 112) u126 126),Z3756⟩,⟨Z777,(R Z1656 u95 95),(R (R Z2750 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨Z149,(R Z4041 u112 112),Z149,Z149⟩,Z1063,(R (R Z1982 u47 47) u55 55),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨⟨(R u1 Z417 1),Z4120,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u72 Z1228 72),(R Z2222 u123 123),Z3551⟩,⟨Z617,(R Z1446 u124 124),Z2513,Z3803⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2804 u126 126),Z3951⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4058,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1100,Z2083,Z3351⟩,⟨⟨Z497,(R Z4136 u112 112),Z497,Z497⟩,Z1288,(R (R Z2275 u112 112) u124 124),Z3617⟩,⟨Z652,Z1507,(R u59 Z2614 59),Z3847⟩,⟨Z917,(R u34 Z1813 34),(R Z2906 u119 119),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4075,(R u72 Z288 72),(R u72 Z288 72)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),Z3451⟩,⟨⟨Z542,(R Z4152 u126 126),Z542,Z542⟩,Z1341,(R Z2327 u125 125),Z3682⟩,⟨Z703,(R Z1551 u126 126),Z2679,Z3878⟩,⟨Z970,Z1867,Z2977,(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u98 Z1932 98),(R u59 Z3079 59)⟩,⟨⟨(R u72 Z396 72),(R Z4108 u103 103),(R u72 Z396 72),(R u72 Z396 72)⟩,Z1213,(R u59 Z2190 59),Z3521⟩,⟨Z600,Z1412,(R u127 Z2420 127),Z3761⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),Z2761,Z3937⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4045,(R u72 Z185 72),(R u72 Z185 72)⟩,(R Z1070 u81 81),Z2013,Z3318⟩,⟨⟨(R u65 Z434 65),(R Z4124 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u89 Z1265 89),Z2229,Z3582⟩,⟨Z621,(R (R (R Z1469 u25 25) u31 31) u61 61),(R (R Z2539 u81 81) u97 97),Z3813⟩,⟨(R u18 Z887 18),Z1770,Z2872,Z3955⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z2096,Z3412⟩,⟨⟨Z512,(R (R Z4140 u112 112) u126 126),Z512,Z512⟩,(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨Z664,Z1513,Z2636,Z3855⟩,⟨Z949,(R u98 Z1829 98),(R Z2910 u119 119),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z315,(R Z4079 u103 103),Z315,Z315⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3460⟩,⟨⟨Z554,(R Z4156 u124 124),Z554,Z554⟩,(R (R Z1362 u25 25) u31 31),Z2331,Z3697⟩,⟨Z718,Z1620,(R Z2697 u124 124),(R Z3919 u79 79)⟩,⟨(R u18 Z982 18),Z1887,Z3001,Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
